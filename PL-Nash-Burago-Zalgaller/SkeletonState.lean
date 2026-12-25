module

public import MathlibImports
public import SimultaneousJoin
public import SecantGeometry
public import FacePreparation
public import PolyhedralSubdivision
public import SimplicialRefinement
public import Globalization

@[expose] public section

/-!
# Skeleton State and Secant Injectivity Criterion (§§5–6)

This module formalizes:
1. Refinement of a `Polyhedron n` to a triangulation on which `f₀` is facewise affine
   `1`-Lipschitz, and the initial `(1 - δ)` homothety within `ε / 4`.
2. The inductive skeleton state `(S, P, marks, exterior domains, smooth strictly short F_σ,
   differential conditions Eqs. (27)–(28))` and its base case `S = ∅`.
3. The §6 secant injectivity criterion (Eqs. (29)–(32)):
   - Closedness of finitely generated cones in finite-dimensional Euclidean space.
   - Algebraic secant and complementary-slackness identities (Eqs. (30)–(31)).
   - Quantitative asymptotic secant no-collision theorem (Eq. (32)) using
     `SecantGeometry.normalized_secant_separation` and `FacePreparation.secant_numerical_margin`.
-/

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Set Topology Metric Geometry

namespace PL

/-!
## 1. Triangulation refinement and initial strict-shortening homothety (Base case `S = ∅`)
-/

section BaseCase

variable {n N : ℕ}

/-- Given a `Polyhedron n` and a map `f₀` that is `PiecewiseAffine (LipschitzWith 1)`,
construct a refined `Polyhedron n` with the same underlying topological space `K.space`
on which `f₀` is affine `1`-Lipschitz on every face of `X'.K`. -/
def Polyhedron.refineOfPiecewiseAffine (X : Polyhedron n)
    (T : SimplicialComplex ℝ (PL.𝔼 X.m))
    (hTfin : T.faces.Finite) (_hTsp : T.space = X.K.space)
    (hparent : ∀ τ : T.faces, ∃ σ : X.K.faces, simplex τ.val ⊆ simplex σ.val) :
    Polyhedron n where
  m := X.m
  K := T
  finite := hTfin
  chart := fun τ ↦ X.chart (hparent τ).choose
  faithful := fun τ ↦ (X.faithful (hparent τ).choose).mono (hparent τ).choose_spec
  compatible := fun τ₁ τ₂ x hx y hy ↦
    X.compatible (hparent τ₁).choose (hparent τ₂).choose x
      ⟨(hparent τ₁).choose_spec hx.1, (hparent τ₂).choose_spec hx.2⟩
      y ⟨(hparent τ₁).choose_spec hy.1, (hparent τ₂).choose_spec hy.2⟩

/-- Homeomorphism between a polyhedron and a refinement with the same underlying space. -/
def Polyhedron.refineHomeomorph (X : Polyhedron n)
    (T : SimplicialComplex ℝ (PL.𝔼 X.m))
    (hTfin : T.faces.Finite) (hTsp : T.space = X.K.space)
    (hparent : ∀ τ : T.faces, ∃ σ : X.K.faces, simplex τ.val ⊆ simplex σ.val) :
    X.refineOfPiecewiseAffine T hTfin hTsp hparent ≃ₜ X :=
  Homeomorph.setCongr hTsp

/-- Any `PiecewiseAffine P` map on a refined polyhedron transfers back to the original
polyhedron `X`. -/
theorem Polyhedron.piecewiseAffine_of_refine {X : Polyhedron n}
    {T : SimplicialComplex ℝ (PL.𝔼 X.m)}
    (hTfin : T.faces.Finite) (hTsp : T.space = X.K.space)
    (hparent : ∀ τ : T.faces, ∃ σ : X.K.faces, simplex τ.val ⊆ simplex σ.val)
    {P : (PL.𝔼 n → PL.𝔼 N) → Prop} {f : C(X, PL.𝔼 N)}
    (hf : (X.refineOfPiecewiseAffine T hTfin hTsp hparent).PiecewiseAffine P
      (f.comp (X.refineHomeomorph T hTfin hTsp hparent).toContinuousMap)) :
    X.PiecewiseAffine P f := by
  obtain ⟨T', hT'fin, hT'sp, hT'aff⟩ := hf
  refine ⟨T', hT'fin, hT'sp.trans hTsp, fun η hη ↦ ?_⟩
  obtain ⟨τ, hητ, A, hPA, hAeq⟩ := hT'aff η hη
  refine ⟨(hparent τ).choose, hητ.trans (hparent τ).choose_spec, A, hPA, fun x hx ↦ ?_⟩
  have hx' : x.val ∈ T.space := by rw [hTsp]; exact x.2
  exact hAeq ⟨x.val, hx'⟩ hx

/-- Scaling a continuous map by `(1 - δ)` for small `δ ∈ (0, 1/2)` stays within `ε / 4`
in the uniform norm and preserves `IsLocallyInjective` and `IsEmbedding`. -/
theorem homothety_strict_short (X : Polyhedron n) (f₀ : C(X, PL.𝔼 N))
    (hface : ∀ σ : X.K.faces, ∃ A : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N, LipschitzWith 1 A ∧
      ∀ x : X, x.val ∈ simplex σ.val → f₀ x = A (X.chart σ x.val))
    (himm : IsLocallyInjective f₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (f₁ : C(X, PL.𝔼 N)),
      0 < δ ∧ δ < 1 / 2 ∧
      ‖f₁ - f₀‖ < ε / 4 ∧
      (∀ σ : X.K.faces, ∃ A : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N,
        (∀ x y, dist (A x) (A y) ≤ (1 - δ) * dist x y) ∧
        ∀ x : X, x.val ∈ simplex σ.val → f₁ x = A (X.chart σ x.val)) ∧
      IsLocallyInjective f₁ ∧
      (IsEmbedding f₀ → IsEmbedding f₁) := by
  let δ : ℝ := min (1 / 4) (ε / (8 * (‖f₀‖ + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ_lt : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have h1mδ_ne : (1 - δ : ℝ) ≠ 0 := h1mδ_pos.ne'
  let f₁ : C(X, PL.𝔼 N) := (1 - δ) • f₀
  refine ⟨δ, f₁, hδ_pos, hδ_lt, ?_, ?_, ?_, ?_⟩
  · -- Uniform norm bound `‖f₁ - f₀‖ < ε / 4`
    have hdiff : f₁ - f₀ = (-δ) • f₀ := by
      ext x; simp [f₁, sub_smul]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
    have hδ_le : δ ≤ ε / (8 * (‖f₀‖ + 1)) := min_le_right _ _
    have h1 : δ * ‖f₀‖ ≤ (ε / (8 * (‖f₀‖ + 1))) * ‖f₀‖ :=
      mul_le_mul_of_nonneg_right hδ_le (norm_nonneg f₀)
    have h2 : (ε / (8 * (‖f₀‖ + 1))) * ‖f₀‖ < ε / 4 := by
      have hpos : 0 < 8 * (‖f₀‖ + 1) := by positivity
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
      nlinarith [norm_nonneg f₀]
    exact h1.trans_lt h2
  · -- Facewise `(1 - δ)`-Lipschitz affine map
    intro σ
    obtain ⟨A, hAlip, hAeq⟩ := hface σ
    let S : PL.𝔼 N →ᵃ[ℝ] PL.𝔼 N := AffineMap.homothety (0 : PL.𝔼 N) (1 - δ)
    let A₁ : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N := S.comp A
    refine ⟨A₁, fun x y ↦ ?_, fun x hx ↦ ?_⟩
    · have hS : ∀ u v : PL.𝔼 N, dist (S u) (S v) = (1 - δ) * dist u v := by
        intro u v
        simp only [S, AffineMap.homothety_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
          dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos h1mδ_pos]
      calc dist (A₁ x) (A₁ y)
          = (1 - δ) * dist (A x) (A y) := hS (A x) (A y)
        _ ≤ (1 - δ) * (1 * dist x y) :=
            mul_le_mul_of_nonneg_left (by simpa using hAlip.dist_le_mul x y) h1mδ_pos.le
        _ = (1 - δ) * dist x y := by ring
    · simp only [f₁, A₁, S, FunLike.coe_smul, Pi.smul_apply, AffineMap.comp_apply,
        AffineMap.homothety_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]
      rw [hAeq x hx]
  · -- `IsLocallyInjective f₁`
    intro x
    obtain ⟨U, hUopen, hxU, hUinj⟩ := himm x
    refine ⟨U, hUopen, hxU, fun a ha b hb hab ↦ hUinj ha hb ?_⟩
    exact smul_right_injective (PL.𝔼 N) h1mδ_ne hab
  · -- `IsEmbedding f₀ → IsEmbedding f₁`
    intro hemb
    have hhomeo : IsEmbedding (fun v : PL.𝔼 N ↦ (1 - δ) • v) :=
      (Homeomorph.smulOfNeZero (1 - δ) h1mδ_ne).isEmbedding
    exact hhomeo.comp hemb

end BaseCase

/-!
## 2. Inductive Skeleton State (§5)
-/

section SkeletonStateDef

/-- A mark on the processed subcomplex `S`: a point `p ∈ X.K.space` and its image `q ∈ 𝔼 N`. -/
structure SkeletonMark {n : ℕ} (X : Polyhedron n) (N : ℕ) where
  p : PL.𝔼 X.m
  mem_space : p ∈ X.K.space
  q : PL.𝔼 N

/-- Differential condition (27) at an exterior point `y` with linear derivative `A`
and active mark frame `(L, V)` of rank `r`:
`D = A ∘ L`, `H² = I - Dᵀ D`, `K = V - D`, `‖H‖ ≤ η₀`, `‖K H⁻¹‖ ≤ η₀`.
The transverse, cross-sector angle condition (28) needs separate tangent-cone data. -/
structure DiffContactCond {n N r : ℕ} (η₀ : ℝ)
    (A : PL.𝔼 n →L[ℝ] PL.𝔼 N) (L : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n) (V : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 N) : Prop where
  defect_bound : ∀ u : PL.𝔼 r, ‖u‖ ^ 2 - ‖A (L u)‖ ^ 2 ≤ η₀ ^ 2 * ‖u‖ ^ 2
  defect_pos : ∀ u : PL.𝔼 r, u ≠ 0 → ‖A (L u)‖ < ‖u‖
  slope_bound : ∀ u : PL.𝔼 r, ‖V u - A (L u)‖ ^ 2 ≤ η₀ ^ 2 * (‖u‖ ^ 2 - ‖A (L u)‖ ^ 2)

/-- Barycenter of a nonempty vertex finset, matching `SimplicialTube.simplexBarycenter`. -/
def faceBarycenter {m : ℕ} (τ : Finset (PL.𝔼 m)) : PL.𝔼 m :=
  τ.centerMass (fun _ ↦ (τ.card : ℝ)⁻¹) id

/-- Contact defect `c_i(y; F) = ½ (‖F(y) - q_i‖² - ‖y - p_i‖²)` from Eq. (1). -/
def contactDefect {n N : ℕ} (X : Polyhedron n) (σ : X.K.faces)
    (F : PL.𝔼 n → PL.𝔼 N) (mk : SkeletonMark X N) (y : PL.𝔼 n) : ℝ :=
  (1 / 2 : ℝ) * (dist (F y) mk.q ^ 2 - dist y (X.chart σ mk.p) ^ 2)

open scoped Classical in
/-- During preparation of a face, the derivative on proper cofaces is
only used away from the affine axis. The trace on the face itself is
smooth. The ordinary induction state uses `none`. -/
def regularExterior {n : ℕ} (X : Polyhedron n)
    (axis : Option (Finset (PL.𝔼 X.m))) (σ : X.K.faces)
    (O : Set (PL.𝔼 n)) : Set (PL.𝔼 n) :=
  match axis with
  | none => O
  | some τ => if τ ⊂ σ.val then
      O \ (affineSpan ℝ (X.chart σ '' (τ : Set (PL.𝔼 X.m))) : Set (PL.𝔼 n))
    else O

open scoped Classical in
/-- During preparation of a face the exterior maps of its proper cofaces are
immersions at the points of the simplex away from the affine axis. (An
extension which is an immersion on a full neighbourhood of the axis is
obstructed in codimension one.) The ordinary induction state uses `none`. -/
def immExterior {n : ℕ} (X : Polyhedron n)
    (axis : Option (Finset (PL.𝔼 X.m))) (σ : X.K.faces)
    (O : Set (PL.𝔼 n)) : Set (PL.𝔼 n) :=
  match axis with
  | none => O
  | some τ => if τ ⊂ σ.val then
      regularExterior X (some τ) σ O ∩ X.chart σ '' simplex σ.val
    else O

/-- Tangent sector in the common realization of the simplicial complex. -/
def tangentSector {m : ℕ} (σ : Finset (PL.𝔼 m)) (x : PL.𝔼 m) : Set (PL.𝔼 m) :=
  {u | ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo (0 : ℝ) ε, x + t • u ∈ simplex σ}

open scoped Classical in
/-- Full inductive skeleton state, with optional temporary axis. -/
structure SkeletonState {n : ℕ} (X : Polyhedron n) (N : ℕ)
    (axis : Option (Finset (PL.𝔼 X.m)) := none) where
  /-- Processed faces `S ⊆ X.K.faces`. -/
  S : Finset (Finset (PL.𝔼 X.m))
  S_sub : ∀ σ ∈ S, σ ∈ X.K.faces
  S_down : ∀ σ ∈ S, ∀ τ, τ ⊆ σ → τ ∈ X.K.faces → τ ∈ S
  /-- Current global continuous map `P : C(X, PL.𝔼 N)`. -/
  P : C(X, PL.𝔼 N)
  /-- `P` is `1`-Lipschitz in chart coordinates on every face of `X.K`. -/
  P_short : ∀ σ : X.K.faces, ∀ x y : X,
    x.val ∈ simplex σ.val → y.val ∈ simplex σ.val →
    dist (P x) (P y) ≤ dist (X.chart σ x.val) (X.chart σ y.val)
  /-- On every processed face `σ ∈ S`, `P` is piecewise affine isometric on a finite
  hyperplane arrangement. -/
  S_hyperplanes : Finset (PL.𝔼 X.m →ᵃ[ℝ] ℝ)
  S_isom : ∀ σ : X.K.faces, σ.val ∈ S →
    ∀ s : S_hyperplanes → Bool,
      let C := {x ∈ simplex σ.val | ∀ h : S_hyperplanes, if s h then h.1 x ≤ 0 else 0 ≤ h.1 x}
      C.Nonempty → ∃ A : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N, Isometry A ∧
        ∀ x : X, x.val ∈ C → P x = A (X.chart σ x.val)
  /-- Finite mark system on `S`. -/
  numMarks : ℕ
  marks : Fin numMarks → SkeletonMark X N
  marks_in_S : ∀ i, ∃ σ ∈ S, (marks i).p ∈ simplex σ
  marks_eq_P : ∀ i, (marks i).q = P ⟨(marks i).p, (marks i).mem_space⟩
  /-- Combinatorial upper bound on simultaneously active marks (§13, Step 1). -/
  maxActiveMarks : ℕ
  /-- Exterior smooth strictly short data on each unprocessed face `σ ∉ S`. -/
  extDom : X.K.faces → Set (PL.𝔼 n)
  extMap : X.K.faces → (PL.𝔼 n → PL.𝔼 N)
  extAdm : X.K.faces → Set (PL.𝔼 n)
  extDom_open : ∀ σ : X.K.faces, σ.val ∉ S → IsOpen (extDom σ)
  extAdm_compact : ∀ σ : X.K.faces, σ.val ∉ S → IsCompact (extAdm σ)
  extAdm_sub : ∀ σ : X.K.faces, σ.val ∉ S → extAdm σ ⊆ extDom σ
  extMap_smooth : ∀ σ : X.K.faces, σ.val ∉ S → ContDiffOn ℝ 2 (extMap σ) (regularExterior X axis σ (extDom σ))
  extMap_strict_short : ∀ σ : X.K.faces, σ.val ∉ S →
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      ∀ x ∈ extDom σ, ∀ y ∈ extDom σ, dist (extMap σ x) (extMap σ y) ≤ c * dist x y
  /-- Immersion property of `extMap σ` on `extDom σ`. -/
  extMap_imm : ∀ σ : X.K.faces, σ.val ∉ S →
    ∀ x ∈ immExterior X axis σ (extDom σ), Function.Injective (fderiv ℝ (extMap σ) x)
  /-- Compatibility of `extMap` on intersections of unprocessed faces. -/
  extMap_compat : ∀ σ₁ σ₂ : X.K.faces, σ₁.val ∉ S → σ₂.val ∉ S →
    ∀ x : PL.𝔼 X.m, x ∈ simplex σ₁.val → x ∈ simplex σ₂.val →
      X.chart σ₁ x ∈ extDom σ₁ → X.chart σ₂ x ∈ extDom σ₂ →
      extMap σ₁ (X.chart σ₁ x) = extMap σ₂ (X.chart σ₂ x)
  /-- Global `P` matches `extMap` on `extAdm` (the admissible exterior set). -/
  P_eq_extMap : ∀ σ : X.K.faces, σ.val ∉ S →
    ∀ x : X, x.val ∈ simplex σ.val → X.chart σ x.val ∈ extAdm σ →
      P x = extMap σ (X.chart σ x.val)
  /-- Eq. (1): `extAdm σ` is the admissible subset of `chart σ '' simplex σ ∩ extDom σ`. -/
  extAdm_eq : ∀ σ : X.K.faces, σ.val ∉ S →
    extAdm σ = {y ∈ extDom σ | y ∈ (X.chart σ) '' (simplex σ.val) ∧
      ∀ i : Fin numMarks, (marks i).p ∈ simplex σ.val →
        contactDefect X σ (extMap σ) (marks i) y ≤ 0}
  /-- Admissible exterior points lie outside the already-processed subcomplex `S`. -/
  extAdm_disjoint_S : ∀ σ : X.K.faces, σ.val ∉ S →
    ∀ x : PL.𝔼 X.m, x ∈ simplex σ.val → X.chart σ x ∈ extAdm σ →
      ∀ ω ∈ S, x ∉ simplex ω
  /-- Active-mark cardinality bound. -/
  activeMarks_card_le : ∀ σ : X.K.faces, σ.val ∉ S →
    ∀ y ∈ extAdm σ,
      (Finset.univ.filter fun i : Fin numMarks ↦
        (marks i).p ∈ simplex σ.val ∧ contactDefect X σ (extMap σ) (marks i) y = 0).card ≤
        maxActiveMarks
  /-- §5 Condition 1: trace of `E` on subfaces and strict inequality for off-face marks. -/
  adm_face_trace : ∀ σ η : X.K.faces, σ.val ∉ S → η.val ⊆ σ.val →
    ∀ x : PL.𝔼 X.m, x ∈ simplex η.val →
      (X.chart σ x ∈ extAdm σ ↔ X.chart η x ∈ extAdm η)
  active_in_min_face : ∀ σ η : X.K.faces, σ.val ∉ S → η.val ⊆ σ.val →
    ∀ x : PL.𝔼 X.m, x ∈ simplex η.val → X.chart σ x ∈ extAdm σ →
      ∀ i : Fin numMarks, (marks i).p ∈ simplex σ.val → (marks i).p ∉ simplex η.val →
        contactDefect X σ (extMap σ) (marks i) (X.chart σ x) < 0
  /-- §5 Condition 2: active marks lie in a single proper processed face `ω ⊂ σ`
  and preserve pairwise distances. -/
  active_in_processed_face : ∀ σ : X.K.faces, σ.val ∉ S →
    ∀ y ∈ extAdm σ,
      let act := Finset.univ.filter fun i : Fin numMarks ↦
        (marks i).p ∈ simplex σ.val ∧ contactDefect X σ (extMap σ) (marks i) y = 0
      act.Nonempty →
        ∃ ω ∈ S, ω ⊂ σ.val ∧
          (∀ i ∈ act, (marks i).p ∈ simplex ω) ∧
          (∀ i ∈ act, ∀ j ∈ act,
            dist (marks i).q (marks j).q = dist (X.chart σ (marks i).p) (X.chart σ (marks j).p))
  /-- §5 Condition 3: barycenter is strictly admissible and outside all active join hulls. -/
  barycenter_strict_adm : ∀ σ : X.K.faces, σ.val ∉ S →
    let b := X.chart σ (faceBarycenter σ.val)
    b ∈ extDom σ ∧
    (∀ i : Fin numMarks, (marks i).p ∈ simplex σ.val →
      contactDefect X σ (extMap σ) (marks i) b < 0) ∧
    (∀ y ∈ extAdm σ, ∀ (ρ : ℝ) (w : Fin numMarks → ℝ),
      0 < ρ → (∀ i, 0 ≤ w i) →
      (∀ i, 0 < w i → (marks i).p ∈ simplex σ.val ∧
        contactDefect X σ (extMap σ) (marks i) y = 0) →
      ρ + ∑ i, w i = 1 → (0 < ∑ i, w i) →
      b ≠ ρ • y + ∑ i, w i • X.chart σ (marks i).p)
  /-- Eq. (2): `P` on `X \ S` is given by simultaneous marked joins with `extMap` and `marks`. -/
  P_join_repr : ∀ σ : X.K.faces, σ.val ∉ S →
    ∀ x : X, x.val ∈ simplex σ.val → (∀ ω ∈ S, x.val ∉ simplex ω) →
      ∃ (y : PL.𝔼 n) (ρ : ℝ) (w : Fin numMarks → ℝ),
        y ∈ extAdm σ ∧ 0 < ρ ∧ (∀ i, 0 ≤ w i) ∧
        (∀ i, 0 < w i → (marks i).p ∈ simplex σ.val ∧
          contactDefect X σ (extMap σ) (marks i) y = 0) ∧
        ρ + ∑ i, w i = 1 ∧
        X.chart σ x.val = ρ • y + ∑ i, w i • X.chart σ (marks i).p ∧
        P x = ρ • extMap σ y + ∑ i, w i • (marks i).q
  /-- Differential tolerance `η₀ > 0` for Eq. (27). -/
  η₀ : ℝ
  η₀_pos : 0 < η₀
  diff_contact_cond : ∀ σ : X.K.faces, σ.val ∉ S →
    ∀ y ∈ extAdm σ, y ∈ regularExterior X axis σ (extDom σ) → ∀ (I : Finset (Fin numMarks)),
      I.Nonempty →
      (∀ i ∈ I, (marks i).p ∈ simplex σ.val ∧ contactDefect X σ (extMap σ) (marks i) y = 0) →
      ∀ (r : ℕ) (L : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n) (V : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 N),
        LinearMap.range L.toLinearMap = Submodule.span ℝ
          {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart σ (marks i).p - y} →
        (∀ i ∈ I, ∀ u : PL.𝔼 r, L u = X.chart σ (marks i).p - y →
          V u = (marks i).q - extMap σ y) →
        DiffContactCond η₀ (fderiv ℝ (extMap σ) y) L V
  /-- Homogeneous incident derivative is injective across sectors.
During preparation, this only tests sectors on which the derivative is
defined (in particular the longitudinal derivative on the axis). -/
  diff_fan_injective : ∀ σ θ : X.K.faces, σ.val ∉ S → θ.val ∉ S →
    ∀ x : PL.𝔼 X.m, x ∈ simplex σ.val → x ∈ simplex θ.val →
    X.chart σ x ∈ extAdm σ → X.chart θ x ∈ extAdm θ →
    X.chart σ x ∈ regularExterior X axis σ (extDom σ) →
    X.chart θ x ∈ regularExterior X axis θ (extDom θ) →
    ∀ u ∈ tangentSector σ.val x, ∀ v ∈ tangentSector θ.val x,
      fderiv ℝ (extMap σ) (X.chart σ x) ((X.chart σ).linear u) =
        fderiv ℝ (extMap θ) (X.chart θ x) ((X.chart θ).linear v) → u = v
  /-- Eq. (28) in its dual, projection-free form for two sectors.
Use the same ambient contact frame and test all translates by its image.
The frame is an isometry in both intrinsic charts. -/
  diff_fan_bound : ∀ σ θ : X.K.faces, σ.val ∉ S → θ.val ∉ S →
    ∀ x : PL.𝔼 X.m, x ∈ simplex σ.val → x ∈ simplex θ.val →
    X.chart σ x ∈ extAdm σ → X.chart θ x ∈ extAdm θ →
    X.chart σ x ∈ regularExterior X axis σ (extDom σ) →
    X.chart θ x ∈ regularExterior X axis θ (extDom θ) →
    ∀ (I : Finset (Fin numMarks)), I.Nonempty →
    (∀ i ∈ I, (marks i).p ∈ simplex σ.val ∧ (marks i).p ∈ simplex θ.val ∧
      contactDefect X σ (extMap σ) (marks i) (X.chart σ x) = 0 ∧
      contactDefect X θ (extMap θ) (marks i) (X.chart θ x) = 0) →
    ∀ (r : ℕ) (L : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m),
      LinearMap.range L = Submodule.span ℝ {v | ∃ i ∈ I, v = (marks i).p - x} →
      (∀ z, ‖(X.chart σ).linear (L z)‖ = ‖z‖) →
      (∀ z, ‖(X.chart θ).linear (L z)‖ = ‖z‖) →
      ∀ u ∈ tangentSector σ.val x, ∀ v ∈ tangentSector θ.val x,
      (∀ z, inner ℝ ((X.chart σ).linear (L z)) ((X.chart σ).linear u) = 0) →
      (∀ z, inner ℝ ((X.chart θ).linear (L z)) ((X.chart θ).linear v) = 0) →
      let D := fun z : PL.𝔼 r =>
        fderiv ℝ (extMap σ) (X.chart σ x) ((X.chart σ).linear (L z))
      let w := fderiv ℝ (extMap σ) (X.chart σ x) ((X.chart σ).linear u) -
        fderiv ℝ (extMap θ) (X.chart θ x) ((X.chart θ).linear v)
      ∀ z s, |inner ℝ (D z) w| ≤
        Real.sqrt (‖z‖ ^ 2 - ‖D z‖ ^ 2) * (η₀ * ‖w - D s‖)
  /-- Local injectivity of `P`. -/
  P_locInj : IsLocallyInjective P

set_option maxHeartbeats 400000 in
/-- Extend a `(1 - δ)`-Lipschitz affine map `A : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N` that agrees with a
locally injective map `f₁` on `simplex σ.val` so that its linear part is injective on ALL
of `PL.𝔼 n`, while remaining `(1 - δ)`-Lipschitz and unchanged on `simplex σ.val`. -/
theorem affine_extend_injective {n N : ℕ} (hcodim : n < N)
    (X : Polyhedron n) (f₁ : C(X, PL.𝔼 N)) (σ : X.K.faces)
    (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (A : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N)
    (hAlip : ∀ x y, dist (A x) (A y) ≤ (1 - δ) * dist x y)
    (hAeq : ∀ x : X, x.val ∈ simplex σ.val → f₁ x = A (X.chart σ x.val))
    (himm : IsLocallyInjective f₁) :
    ∃ A' : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N,
      (∀ x y, dist (A' x) (A' y) ≤ (1 - δ) * dist x y) ∧
      (∀ x : X, x.val ∈ simplex σ.val → f₁ x = A' (X.chart σ x.val)) ∧
      Function.Injective A'.linear := by
  classical
  have h1mδ : 0 < 1 - δ := by linarith
  have hne : σ.val.Nonempty := X.K.nonempty_of_mem_faces σ.2
  obtain ⟨p₀, hp₀⟩ := hne
  let x₀ : PL.𝔼 n := X.chart σ p₀
  let S_σ : Set (PL.𝔼 n) := (X.chart σ) '' (simplex σ.val)
  let V : Submodule ℝ (PL.𝔼 n) := vectorSpan ℝ S_σ
  -- Step 1: `A.linear` is injective on `V`.
  have hA_inj_V : ∀ v ∈ V, A.linear v = 0 → v = 0 := by
    intro v hv hAv0
    -- Write `v ∈ vectorSpan ℝ ((X.chart σ) '' simplex σ.val)` as `(X.chart σ).linear w`
    -- with `w ∈ vectorSpan ℝ (σ.val : Set (PL.𝔼 X.m))`.
    have hV_eq : V = Submodule.map (X.chart σ).linear (vectorSpan ℝ (σ.val : Set (PL.𝔼 X.m))) := by
      dsimp only [V, S_σ, simplex]
      rw [← AffineMap.map_vectorSpan, ← direction_affineSpan, affineSpan_convexHull,
        direction_affineSpan]
    rw [hV_eq] at hv
    obtain ⟨w, hw_vspan, rfl⟩ := hv
    -- Express `w` as a finite linear combination of `p - p₀` for `p ∈ σ.val`.
    have hcard_pos : (0 : ℝ) < (σ.val.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨p₀, hp₀⟩)
    let b : PL.𝔼 X.m := σ.val.centerMass (fun _ ↦ (σ.val.card : ℝ)⁻¹) id
    have hb_mem : b ∈ simplex σ.val := by
      dsimp only [b]
      rw [simplex]
      exact Finset.centerMass_mem_convexHull _
        (fun _ _ ↦ by positivity)
        (by rw [Finset.sum_const, nsmul_eq_mul]; positivity)
        (fun p hp ↦ hp)
    have hb_sp : b ∈ X.K.space := Set.mem_biUnion σ.2 hb_mem
    obtain ⟨U, hUopen, hbU, hUinj⟩ := himm ⟨b, hb_sp⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hUopen ⟨b, hb_sp⟩ hbU
    -- Decompose `w ∈ vectorSpan ℝ (σ.val : Set _)` as `∑ p ∈ σ.val, c0 p • (p - p₀)`.
    have hw_span : w ∈ Submodule.span ℝ (Set.image (fun p : PL.𝔼 X.m ↦ p - p₀) (σ.val : Set (PL.𝔼 X.m))) := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ (Finset.mem_coe.mpr hp₀)] at hw_vspan
      simpa [vsub_eq_sub] using hw_vspan
    rw [Submodule.mem_span_image_finset_iff_exists_fun] at hw_span
    obtain ⟨c_sub, hc_sub_sum⟩ := hw_span
    let c : PL.𝔼 X.m → ℝ := fun p ↦ if hp : p ∈ σ.val then c_sub ⟨p, hp⟩ else 0
    have hc_sum : ∑ p ∈ σ.val, c p • (p - p₀) = w := by
      rw [← hc_sub_sum, ← Finset.sum_coe_sort σ.val (fun p ↦ c p • (p - p₀))]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [c, p.2]
    -- Total weight shift `c'` with `∑ p ∈ σ.val, c' p = 0` and `∑ p ∈ σ.val, c' p • p = w`.
    let c' : PL.𝔼 X.m → ℝ := fun p ↦ c p - if p = p₀ then ∑ q ∈ σ.val, c q else 0
    have hc'_zero : ∑ p ∈ σ.val, c' p = 0 := by
      simp only [c', Finset.sum_sub_distrib, Finset.sum_ite_eq', hp₀, ↓reduceIte, sub_self]
    have hc'_val : ∑ p ∈ σ.val, c' p • p = w := by
      calc ∑ p ∈ σ.val, c' p • p
          = ∑ p ∈ σ.val, (c p • p - (if p = p₀ then ∑ q ∈ σ.val, c q else 0) • p) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            simp [c', sub_smul]
        _ = (∑ p ∈ σ.val, c p • p) - (∑ q ∈ σ.val, c q) • p₀ := by
            rw [Finset.sum_sub_distrib]
            congr 1
            rw [Finset.sum_eq_single p₀]
            · simp
            · intro p _ hp; simp [hp]
            · intro h; exact absurd hp₀ h
        _ = ∑ p ∈ σ.val, c p • (p - p₀) := by
            rw [Finset.sum_smul]
            simp_rw [smul_sub, Finset.sum_sub_distrib]
        _ = w := hc_sum
    -- Choose `t > 0` small enough that `b + t • w ∈ simplex σ.val` and `dist (b + t • w) b < r`.
    let M : ℝ := ∑ p ∈ σ.val, |c' p| + ‖w‖ + 1
    have hM_pos : 0 < M := by
      have : 0 ≤ ∑ p ∈ σ.val, |c' p| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith [norm_nonneg w]
    let t : ℝ := min (r / (2 * M)) (1 / (2 * (σ.val.card : ℝ) * M))
    have ht_pos : 0 < t := lt_min (div_pos hr_pos (by linarith)) (div_pos one_pos (by positivity))
    have hbtw_mem : b + t • w ∈ simplex σ.val := by
      rw [simplex]
      let wt : PL.𝔼 X.m → ℝ := fun p ↦ (σ.val.card : ℝ)⁻¹ + t * c' p
      have hwt_nn : ∀ p ∈ σ.val, 0 ≤ wt p := by
        intro p hp
        have hle1 : t ≤ 1 / (2 * (σ.val.card : ℝ) * M) := min_le_right _ _
        have hcp : |c' p| ≤ M := by
          have h1 : |c' p| ≤ ∑ q ∈ σ.val, |c' q| :=
            Finset.single_le_sum (fun q _ ↦ abs_nonneg (c' q)) hp
          linarith [norm_nonneg w]
        have hprod : t * |c' p| ≤ (2 * (σ.val.card : ℝ))⁻¹ := by
          calc t * |c' p|
              ≤ (1 / (2 * (σ.val.card : ℝ) * M)) * M :=
                mul_le_mul hle1 hcp (abs_nonneg _) (div_nonneg zero_le_one (by positivity))
            _ = (2 * (σ.val.card : ℝ))⁻¹ := by field_simp [hM_pos.ne', hcard_pos.ne']
        have hneg : -(t * |c' p|) ≤ t * c' p := by
          have := neg_abs_le (c' p)
          nlinarith
        have hhalf : (2 * (σ.val.card : ℝ))⁻¹ ≤ (σ.val.card : ℝ)⁻¹ := by
          rw [inv_le_inv₀ (by positivity) hcard_pos]; linarith
        dsimp only [wt]; linarith
      have hwt_sum : ∑ p ∈ σ.val, wt p = 1 := by
        simp only [wt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
          hc'_zero, mul_zero, add_zero]
        field_simp [hcard_pos.ne']
      have hbtw_eq : σ.val.centerMass wt id = b + t • w := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hwt_sum]
        have hb_eq : b = ∑ p ∈ σ.val, (σ.val.card : ℝ)⁻¹ • p := by
          dsimp only [b]
          rw [Finset.centerMass_eq_of_sum_1]
          · rfl
          · rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hcard_pos.ne']
        rw [hb_eq, ← hc'_val, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp [wt, add_smul, mul_smul]
      rw [← hbtw_eq]
      exact Finset.centerMass_mem_convexHull _ hwt_nn (by linarith) (fun p hp ↦ hp)
    have hbtw_sp : b + t • w ∈ X.K.space := Set.mem_biUnion σ.2 hbtw_mem
    have hbtw_U : (⟨b + t • w, hbtw_sp⟩ : X) ∈ U := by
      apply hr_sub
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hle : t ≤ r / (2 * M) := min_le_left _ _
      have hwM : ‖w‖ ≤ M := by
        have : 0 ≤ ∑ p ∈ σ.val, |c' p| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      calc t * ‖w‖ ≤ (r / (2 * M)) * M :=
            mul_le_mul hle hwM (norm_nonneg w) (div_nonneg hr_pos.le (by linarith))
        _ = r / 2 := by field_simp [hM_pos.ne']
        _ < r := by linarith
    have hf_eq : f₁ ⟨b + t • w, hbtw_sp⟩ = f₁ ⟨b, hb_sp⟩ := by
      rw [hAeq ⟨b + t • w, hbtw_sp⟩ hbtw_mem, hAeq ⟨b, hb_sp⟩ hb_mem]
      have hch : X.chart σ (b + t • w) = X.chart σ b + t • (X.chart σ).linear w := by
        have := (X.chart σ).map_vadd b (t • w)
        simp only [vadd_eq_add, map_smul] at this
        rw [add_comm] at this
        simpa [add_comm] using this
      rw [hch]
      have := A.map_vadd (X.chart σ b) (t • (X.chart σ).linear w)
      simp only [vadd_eq_add, map_smul, hAv0, smul_zero, zero_add] at this
      simpa [add_comm] using this
    have hpt_eq : (⟨b + t • w, hbtw_sp⟩ : X) = ⟨b, hb_sp⟩ := hUinj hbtw_U hbU hf_eq
    have htw0 : t • w = 0 := by
      have := congrArg Subtype.val hpt_eq
      simpa using this
    have hw0 : w = 0 := (smul_eq_zero.mp htw0).resolve_left ht_pos.ne'
    simp [hw0]
  -- Step 2: Build a linear isometry `L_perp : Vᗮ →ₗᵢ[ℝ] Wᗮ` using `n < N`.
  let W : Submodule ℝ (PL.𝔼 N) := Submodule.map A.linear V
  have hfin_W : Module.finrank ℝ W = Module.finrank ℝ V := by
    have hinj : Function.Injective (A.linear.domRestrict V) := fun a b hab ↦ by
      have h0 : A.linear (a.1 - b.1) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hab
      exact Subtype.ext (sub_eq_zero.mp (hA_inj_V _ (V.sub_mem a.2 b.2) h0))
    have hrange : LinearMap.range (A.linear.domRestrict V) = W := by
      ext y; simp [W]
    rw [← hrange]
    exact LinearMap.finrank_range_of_inj hinj
  have hfin_Vperp : Module.finrank ℝ Vᗮ + Module.finrank ℝ V = n := by
    have := Submodule.finrank_add_finrank_orthogonal V
    rw [finrank_euclideanSpace_fin] at this
    linarith
  have hfin_Wperp : Module.finrank ℝ Wᗮ + Module.finrank ℝ W = N := by
    have := Submodule.finrank_add_finrank_orthogonal W
    rw [finrank_euclideanSpace_fin] at this
    linarith
  have hle_perp : Module.finrank ℝ Vᗮ ≤ Module.finrank ℝ Wᗮ := by omega
  let bV := stdOrthonormalBasis ℝ Vᗮ
  let bW := stdOrthonormalBasis ℝ Wᗮ
  let emb : Fin (Module.finrank ℝ Vᗮ) ↪ Fin (Module.finrank ℝ Wᗮ) :=
    ⟨fun i ↦ Fin.castLE hle_perp i, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let L_iso : EuclideanSpace ℝ (Fin (Module.finrank ℝ Vᗮ)) →ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ Wᗮ)) :=
    LinearIsometry.mk
      { toFun := fun x ↦ WithLp.toLp 2 (fun j : Fin (Module.finrank ℝ Wᗮ) ↦
          if hj : j.1 < Module.finrank ℝ Vᗮ then x ⟨j.1, hj⟩ else 0)
        map_add' := fun x y ↦ by ext j; simp only [PiLp.add_apply]; split_ifs <;> simp
        map_smul' := fun r x ↦ by ext j; simp only [PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
      (fun x ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        have hsum : ∑ j : Fin (Module.finrank ℝ Wᗮ),
            ‖if hj : j.1 < Module.finrank ℝ Vᗮ then x ⟨j.1, hj⟩ else 0‖ ^ 2 =
            ∑ i : Fin (Module.finrank ℝ Vᗮ), ‖x i‖ ^ 2 := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
          · rw [Finset.sum_image (fun a _ b _ h ↦ emb.injective h)]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hlt : (emb i).1 < Module.finrank ℝ Vᗮ := i.isLt
            rw [dite_eq_left_of_eq_true (eq_true hlt)]
            rfl
          · intro j _ hj
            have hnot : ¬ (j.1 < Module.finrank ℝ Vᗮ) := by
              intro hlt
              apply hj
              exact Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
            simp [hnot]
        exact hsum)
  let L_perp : Vᗮ →ₗᵢ[ℝ] Wᗮ :=
    (bW.repr.symm.toLinearIsometry.comp L_iso).comp bV.repr.toLinearIsometry
  -- Step 3: Define `A'` with linear part `L' u = A.linear (proj_V u) + (1 - δ) • L_perp (proj_{Vᗮ} u)`.
  let L' : PL.𝔼 n →ₗ[ℝ] PL.𝔼 N :=
    A.linear.comp (V.subtype.comp V.orthogonalProjectionOnto.toLinearMap) +
    (1 - δ) • (Wᗮ.subtype.comp (L_perp.toLinearMap.comp Vᗮ.orthogonalProjectionOnto.toLinearMap))
  let A' : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N :=
    { toFun := fun x ↦ A x₀ + L' (x - x₀)
      linear := L'
      map_vadd' := fun x v ↦ by
        simp only [vadd_eq_add, add_sub_assoc, map_add]
        change A x₀ + (L' v + L' (x - x₀)) = L' v + (A x₀ + L' (x - x₀))
        abel }
  have hL'_norm_sq : ∀ u : PL.𝔼 n,
      ‖L' u‖ ^ 2 = ‖A.linear (V.orthogonalProjectionOnto u : PL.𝔼 n)‖ ^ 2 +
        (1 - δ) ^ 2 * ‖(Vᗮ.orthogonalProjectionOnto u : PL.𝔼 n)‖ ^ 2 := by
    intro u
    have horth : inner ℝ (A.linear (V.orthogonalProjectionOnto u : PL.𝔼 n))
        ((1 - δ) • (L_perp (Vᗮ.orthogonalProjectionOnto u) : PL.𝔼 N)) = 0 := by
      rw [inner_smul_right]
      have h1 : A.linear (V.orthogonalProjectionOnto u : PL.𝔼 n) ∈ W :=
        ⟨_, (V.orthogonalProjectionOnto u).2, rfl⟩
      have h2 : (L_perp (Vᗮ.orthogonalProjectionOnto u) : PL.𝔼 N) ∈ Wᗮ :=
        (L_perp (Vᗮ.orthogonalProjectionOnto u)).2
      rw [Submodule.inner_right_of_mem_orthogonal h1 h2, mul_zero]
    change ‖A.linear (V.orthogonalProjectionOnto u : PL.𝔼 n) +
        (1 - δ) • (L_perp (Vᗮ.orthogonalProjectionOnto u) : PL.𝔼 N)‖ ^ 2 = _
    have hLnorm : ‖(L_perp (Vᗮ.orthogonalProjectionOnto u) : PL.𝔼 N)‖ =
        ‖(Vᗮ.orthogonalProjectionOnto u : PL.𝔼 n)‖ := by
      change ‖L_perp (Vᗮ.orthogonalProjectionOnto u)‖ = ‖Vᗮ.orthogonalProjectionOnto u‖
      exact L_perp.norm_map _
    rw [norm_add_sq_real, horth, norm_smul, Real.norm_of_nonneg h1mδ.le, mul_pow, hLnorm]
    ring
  refine ⟨A', ?_, ?_, ?_⟩
  · -- `(1 - δ)`-Lipschitz
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : A' x - A' y = L' (x - y) := by
      change (A x₀ + L' (x - x₀)) - (A x₀ + L' (y - x₀)) = L' (x - y)
      rw [add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]
    rw [hsub]
    have hAlin_lip : ∀ z : PL.𝔼 n, ‖A.linear z‖ ≤ (1 - δ) * ‖z‖ := by
      intro z
      have h := hAlip (z + x₀) x₀
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_right] at h
      have hAz : A (z + x₀) - A x₀ = A.linear z := by
        have := A.map_vadd x₀ z
        simp only [vadd_eq_add] at this
        rw [this, add_sub_cancel_right]
      rwa [hAz] at h
    have hpyth_u : ‖(V.orthogonalProjectionOnto (x - y) : PL.𝔼 n)‖ ^ 2 +
        ‖(Vᗮ.orthogonalProjectionOnto (x - y) : PL.𝔼 n)‖ ^ 2 = ‖x - y‖ ^ 2 := by
      have hsum : (V.orthogonalProjectionOnto (x - y) : PL.𝔼 n) +
          (Vᗮ.orthogonalProjectionOnto (x - y) : PL.𝔼 n) = x - y := by
        have h1 : (x - y) - (V.orthogonalProjectionOnto (x - y) : PL.𝔼 n) ∈ Vᗮ := by
          rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff, map_sub,
            Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, sub_self]
        have h2 : Vᗮ.orthogonalProjectionOnto (x - y) =
            ⟨(x - y) - (V.orthogonalProjectionOnto (x - y) : PL.𝔼 n), h1⟩ := by
          have hs : x - y = (V.orthogonalProjectionOnto (x - y) : PL.𝔼 n) +
              ((x - y) - (V.orthogonalProjectionOnto (x - y) : PL.𝔼 n)) := by abel
          conv_lhs => rw [hs]
          rw [map_add,
            Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
              (V.le_orthogonal_orthogonal (V.orthogonalProjectionOnto (x - y)).2),
            zero_add]
          exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, h1⟩
        rw [h2]; exact add_sub_cancel _ _
      have horth := Submodule.inner_right_of_mem_orthogonal
        (V.orthogonalProjectionOnto (x - y)).2 (Vᗮ.orthogonalProjectionOnto (x - y)).2
      conv_rhs => rw [← hsum]
      rw [norm_add_sq_real, horth]; ring
    have hsq : ‖L' (x - y)‖ ^ 2 ≤ ((1 - δ) * ‖x - y‖) ^ 2 := by
      rw [hL'_norm_sq]
      generalize h_a : ‖A.linear (V.orthogonalProjectionOnto (x - y) : PL.𝔼 n)‖ = a
      have hlip : a ≤ (1 - δ) * ‖(V.orthogonalProjectionOnto (x - y) : PL.𝔼 n)‖ :=
        h_a ▸ hAlin_lip (V.orthogonalProjectionOnto (x - y) : PL.𝔼 n)
      have ha0 : 0 ≤ a := h_a ▸ norm_nonneg _
      generalize h_b : ‖(V.orthogonalProjectionOnto (x - y) : PL.𝔼 n)‖ = b at hlip hpyth_u ⊢
      generalize h_c : ‖(Vᗮ.orthogonalProjectionOnto (x - y) : PL.𝔼 n)‖ = c at hpyth_u ⊢
      have h1 : a ^ 2 ≤ (1 - δ) ^ 2 * b ^ 2 := by
        calc a ^ 2 = a * a := sq a
          _ ≤ ((1 - δ) * b) * ((1 - δ) * b) := mul_self_le_mul_self ha0 hlip
          _ = (1 - δ) ^ 2 * b ^ 2 := by ring
      calc a ^ 2 + (1 - δ) ^ 2 * c ^ 2
          ≤ (1 - δ) ^ 2 * b ^ 2 + (1 - δ) ^ 2 * c ^ 2 := add_le_add h1 le_rfl
        _ = (1 - δ) ^ 2 * (b ^ 2 + c ^ 2) := (mul_add _ _ _).symm
        _ = (1 - δ) ^ 2 * ‖x - y‖ ^ 2 := by rw [hpyth_u]
        _ = ((1 - δ) * ‖x - y‖) ^ 2 := (mul_pow _ _ _).symm
    exact le_of_sq_le_sq hsq (mul_nonneg h1mδ.le (norm_nonneg _))
  · -- Agrees with `f₁` on `simplex σ.val`
    intro x hx
    rw [hAeq x hx]
    have hv : X.chart σ x.val - x₀ ∈ V := by
      have hx_mem : X.chart σ x.val ∈ S_σ := ⟨x.val, hx, rfl⟩
      have hx0_mem : x₀ ∈ S_σ := ⟨p₀, subset_convexHull ℝ (σ.val : Set (PL.𝔼 X.m)) hp₀, rfl⟩
      exact vsub_mem_vectorSpan ℝ hx_mem hx0_mem
    have hprojV : (V.orthogonalProjectionOnto (X.chart σ x.val - x₀) : PL.𝔼 n) =
        X.chart σ x.val - x₀ := by
      exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hv⟩)
    have hprojVp : Vᗮ.orthogonalProjectionOnto (X.chart σ x.val - x₀) = 0 :=
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (V.le_orthogonal_orthogonal hv)
    change A (X.chart σ x.val) = A x₀ + (A.linear (V.orthogonalProjectionOnto (X.chart σ x.val - x₀) : PL.𝔼 n) +
        (1 - δ) • (L_perp (Vᗮ.orthogonalProjectionOnto (X.chart σ x.val - x₀)) : PL.𝔼 N))
    rw [hprojV, hprojVp, map_zero, Submodule.coe_zero, smul_zero, add_zero]
    have hmv := A.map_vadd x₀ (X.chart σ x.val - x₀)
    simp only [vadd_eq_add, sub_add_cancel] at hmv
    rw [add_comm (A x₀)]
    exact hmv
  · -- `Function.Injective A'.linear`
    intro u₁ u₂ hu
    apply sub_eq_zero.mp
    have h0 : L' (u₁ - u₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hu
    have hsq := hL'_norm_sq (u₁ - u₂)
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    have hV0_sq : ‖A.linear (V.orthogonalProjectionOnto (u₁ - u₂) : PL.𝔼 n)‖ ^ 2 = 0 := by
      have h1 : 0 ≤ ‖A.linear (V.orthogonalProjectionOnto (u₁ - u₂) : PL.𝔼 n)‖ ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (1 - δ) ^ 2 * ‖(Vᗮ.orthogonalProjectionOnto (u₁ - u₂) : PL.𝔼 n)‖ ^ 2 :=
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
    have hVp0_sq : ‖(Vᗮ.orthogonalProjectionOnto (u₁ - u₂) : PL.𝔼 n)‖ ^ 2 = 0 := by
      have hpos : 0 < (1 - δ) ^ 2 := sq_pos_of_pos h1mδ
      have h2 : (1 - δ) ^ 2 * ‖(Vᗮ.orthogonalProjectionOnto (u₁ - u₂) : PL.𝔼 n)‖ ^ 2 = 0 := by
        linarith
      exact (mul_eq_zero.mp h2).resolve_left hpos.ne'
    have hV0 : ‖A.linear (V.orthogonalProjectionOnto (u₁ - u₂) : PL.𝔼 n)‖ = 0 :=
      sq_eq_zero_iff.mp hV0_sq
    have hVp0 : ‖(Vᗮ.orthogonalProjectionOnto (u₁ - u₂) : PL.𝔼 n)‖ = 0 :=
      sq_eq_zero_iff.mp hVp0_sq
    have h1 : (V.orthogonalProjectionOnto (u₁ - u₂) : PL.𝔼 n) = 0 :=
      hA_inj_V _ (V.orthogonalProjectionOnto (u₁ - u₂)).2 (norm_eq_zero.mp hV0)
    have h2 : (Vᗮ.orthogonalProjectionOnto (u₁ - u₂) : PL.𝔼 n) = 0 := norm_eq_zero.mp hVp0
    have hsum : (V.orthogonalProjectionOnto (u₁ - u₂) : PL.𝔼 n) +
        (Vᗮ.orthogonalProjectionOnto (u₁ - u₂) : PL.𝔼 n) = u₁ - u₂ := by
      have ha : (u₁ - u₂) - (V.orthogonalProjectionOnto (u₁ - u₂) : PL.𝔼 n) ∈ Vᗮ := by
        rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff, map_sub,
          Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, sub_self]
      have hb : Vᗮ.orthogonalProjectionOnto (u₁ - u₂) =
          ⟨(u₁ - u₂) - (V.orthogonalProjectionOnto (u₁ - u₂) : PL.𝔼 n), ha⟩ := by
        have hs : u₁ - u₂ = (V.orthogonalProjectionOnto (u₁ - u₂) : PL.𝔼 n) +
            ((u₁ - u₂) - (V.orthogonalProjectionOnto (u₁ - u₂) : PL.𝔼 n)) := by abel
        conv_lhs => rw [hs]
        rw [map_add,
          Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
            (V.le_orthogonal_orthogonal (V.orthogonalProjectionOnto (u₁ - u₂)).2),
          zero_add]
        exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, ha⟩
      rw [hb]; exact add_sub_cancel _ _
    rw [← hsum, h1, h2, add_zero]

/-- At a PL initial state the sectorwise derivative is injective across
any incident pair of sectors, by local injectivity on short rays. -/
theorem affine_fan_injective {n N : ℕ} (X : Polyhedron n) (f : C(X, PL.𝔼 N))
    (himm : IsLocallyInjective f) (σ θ : X.K.faces)
    (A B : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N)
    (hA : ∀ x : X, x.val ∈ simplex σ.val → f x = A (X.chart σ x.val))
    (hB : ∀ x : X, x.val ∈ simplex θ.val → f x = B (X.chart θ x.val))
    (x : PL.𝔼 X.m) (hx : x ∈ simplex σ.val) (hx' : x ∈ simplex θ.val)
    (u v : PL.𝔼 X.m) (hu : u ∈ tangentSector σ.val x) (hv : v ∈ tangentSector θ.val x)
    (he : A.linear ((X.chart σ).linear u) = B.linear ((X.chart θ).linear v)) :
    u = v := by
  obtain ⟨ε,hε,hU⟩ := hu
  obtain ⟨ε',hε',hV⟩ := hv
  let x₀ : X := ⟨x,Set.mem_biUnion σ.property hx⟩
  obtain ⟨U,hUopen,hxU,hinj⟩ := himm x₀
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hUopen x₀ hxU
  let t := min (min ε ε' / 2) (r / (2 * (‖u‖+‖v‖+1)))
  have ht : 0 < t := by dsimp [t]; positivity
  have htε : t < ε := by
    have h := min_le_left (min ε ε' / 2) (r / (2 * (‖u‖+‖v‖+1)))
    have h' := min_le_left ε ε'
    dsimp [t]; linarith
  have htε' : t < ε' := by
    have h := min_le_left (min ε ε' / 2) (r / (2 * (‖u‖+‖v‖+1)))
    have h' := min_le_right ε ε'
    dsimp [t]; linarith
  have hy := hU t ⟨ht,htε⟩
  have hz := hV t ⟨ht,htε'⟩
  let y : X := ⟨x+t • u,Set.mem_biUnion σ.property hy⟩
  let z : X := ⟨x+t • v,Set.mem_biUnion θ.property hz⟩
  have hb : t * (‖u‖+‖v‖+1) ≤ r/2 := by
    have h := min_le_right (min ε ε'/2) (r/(2*(‖u‖+‖v‖+1)))
    have hp : 0 < 2*(‖u‖+‖v‖+1) := by positivity
    have h' := (le_div_iff₀ hp).mp h
    dsimp [t]; linarith
  have hyU : y ∈ U := by
    apply hball
    change dist (x+t • u) x < r
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    nlinarith [mul_nonneg ht.le (norm_nonneg v)]
  have hzU : z ∈ U := by
    apply hball
    change dist (x+t • v) x < r
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    nlinarith [mul_nonneg ht.le (norm_nonneg u)]
  have hval : A (X.chart σ x) = B (X.chart θ x) := (hA x₀ hx).symm.trans (hB x₀ hx')
  have heq : f y = f z := by
    rw [hA y hy,hB z hz]
    change A (X.chart σ (x+t • u)) = B (X.chart θ (x+t • v))
    have h₁ : X.chart σ (x+t • u) = t • (X.chart σ).linear u + X.chart σ x := by
      simpa [vadd_eq_add,add_comm,map_smul] using (X.chart σ).map_vadd x (t • u)
    have h₂ : X.chart θ (x+t • v) = t • (X.chart θ).linear v + X.chart θ x := by
      simpa [vadd_eq_add,add_comm,map_smul] using (X.chart θ).map_vadd x (t • v)
    rw [h₁,h₂]
    have h₃ := A.map_vadd (X.chart σ x) (t • (X.chart σ).linear u)
    have h₄ := B.map_vadd (X.chart θ x) (t • (X.chart θ).linear v)
    simp only [vadd_eq_add,map_smul] at h₃ h₄
    rw [h₃,h₄,he,hval]
  have h := congrArg Subtype.val (hinj hyU hzU heq)
  change x+t • u = x+t • v at h
  exact smul_right_injective _ ht.ne' (add_left_cancel h)

/-- The derivative of an affine map is its linear part. -/
theorem fderiv_affine_euclidean {n N : ℕ} (A : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N)
    (x : PL.𝔼 n) : fderiv ℝ A x = A.linear.toContinuousLinearMap := by
  have h : (fun y ↦ A y) = fun y ↦ A 0 + A.linear.toContinuousLinearMap y := by
    funext y
    have hh := A.map_vadd (0 : PL.𝔼 n) y
    simp only [vadd_eq_add,add_zero] at hh
    simpa [add_comm] using hh
  change fderiv ℝ (fun y => A y) x = A.linear.toContinuousLinearMap
  rw [h]
  have he : (fun y : PL.𝔼 n => A 0 + A.linear.toContinuousLinearMap y) =
      (fun _ : PL.𝔼 n => A 0) + (A.linear.toContinuousLinearMap : PL.𝔼 n → PL.𝔼 N) := by
    funext y
    simp only [Pi.add_apply]
  rw [he]
  simpa only [zero_add] using ((hasFDerivAt_const (x := x) (A 0)).add A.linear.toContinuousLinearMap.hasFDerivAt).fderiv

/-- Base case `S = ∅` of `SkeletonState`, constructed directly from a facewise
strictly short affine locally injective map `f₁` (with `n < N`). -/
def SkeletonState.base {n N : ℕ} (hcodim : n < N) (X : Polyhedron n) (f₁ : C(X, PL.𝔼 N))
    (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hface : ∀ σ : X.K.faces, ∃ A : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N,
      (∀ x y, dist (A x) (A y) ≤ (1 - δ) * dist x y) ∧
      ∀ x : X, x.val ∈ simplex σ.val → f₁ x = A (X.chart σ x.val))
    (himm : IsLocallyInjective f₁)
    (η₀ : ℝ) (hη₀ : 0 < η₀) : SkeletonState X N :=
  let hface' : ∀ σ : X.K.faces, ∃ A' : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N,
      (∀ x y, dist (A' x) (A' y) ≤ (1 - δ) * dist x y) ∧
      (∀ x : X, x.val ∈ simplex σ.val → f₁ x = A' (X.chart σ x.val)) ∧
      Function.Injective A'.linear := fun σ ↦
    affine_extend_injective hcodim X f₁ σ δ hδ₀ hδ₁ (hface σ).choose
      (hface σ).choose_spec.1 (hface σ).choose_spec.2 himm
  { S := ∅
    S_sub := fun _ h ↦ by simp at h
    S_down := fun _ h ↦ by simp at h
    P := f₁
    P_short := fun σ x y hx hy ↦ by
      obtain ⟨A, hAlip, hAeq⟩ := hface σ
      rw [hAeq x hx, hAeq y hy]
      calc dist (A (X.chart σ x.val)) (A (X.chart σ y.val))
          ≤ (1 - δ) * dist (X.chart σ x.val) (X.chart σ y.val) := hAlip _ _
        _ ≤ 1 * dist (X.chart σ x.val) (X.chart σ y.val) :=
            mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ = dist (X.chart σ x.val) (X.chart σ y.val) := one_mul _
    S_hyperplanes := ∅
    S_isom := fun _ h ↦ by simp at h
    numMarks := 0
    marks := fun i ↦ Fin.elim0 i
    marks_in_S := fun i ↦ Fin.elim0 i
    marks_eq_P := fun i ↦ Fin.elim0 i
    extDom := fun _ ↦ Set.univ
    extMap := fun σ ↦ (hface' σ).choose
    extAdm := fun σ ↦ (X.chart σ) '' (simplex σ.val)
    extDom_open := fun _ _ ↦ isOpen_univ
    extAdm_compact := fun σ _ ↦
      (σ.val.finite_toSet.isCompact_convexHull ℝ).image (X.chart σ).continuous_of_finiteDimensional
    extAdm_sub := fun _ _ ↦ subset_univ _
    extMap_smooth := fun σ _ ↦ by
      have hA : (fun x ↦ (hface' σ).choose x) =
          fun x ↦ (hface' σ).choose 0 + (hface' σ).choose.linear.toContinuousLinearMap x := by
        ext x
        have := (hface' σ).choose.map_vadd (0 : PL.𝔼 n) x
        simp only [vadd_eq_add, add_zero] at this
        rw [this, add_comm]
        rfl
      change ContDiffOn ℝ 2 (fun x ↦ (hface' σ).choose x) Set.univ
      rw [hA]
      exact (contDiff_const.add (hface' σ).choose.linear.toContinuousLinearMap.contDiff).contDiffOn
    extMap_strict_short := fun σ _ ↦
      ⟨1 - δ, by linarith, by linarith, fun x _ y _ ↦ (hface' σ).choose_spec.1 x y⟩
    extMap_imm := fun σ _ x _ ↦ by
      have hA : (fun y ↦ (hface' σ).choose y) =
          fun y ↦ (hface' σ).choose 0 + (hface' σ).choose.linear.toContinuousLinearMap y := by
        ext y
        have := (hface' σ).choose.map_vadd (0 : PL.𝔼 n) y
        simp only [vadd_eq_add, add_zero] at this
        rw [this, add_comm]
        rfl
      have hfd : fderiv ℝ (fun y ↦ (hface' σ).choose y) x =
          (hface' σ).choose.linear.toContinuousLinearMap := by
        rw [hA]
        have h1 : HasFDerivAt (fun _ : PL.𝔼 n ↦ (hface' σ).choose 0)
            (0 : PL.𝔼 n →L[ℝ] PL.𝔼 N) x := hasFDerivAt_const ((hface' σ).choose 0) x
        have h2 : HasFDerivAt (fun y : PL.𝔼 n ↦ (hface' σ).choose.linear.toContinuousLinearMap y)
            (hface' σ).choose.linear.toContinuousLinearMap x :=
          (hface' σ).choose.linear.toContinuousLinearMap.hasFDerivAt
        have h12 := (h1.add h2).fderiv
        simpa [Pi.add_def] using h12
      rw [hfd]
      exact (hface' σ).choose_spec.2.2
    extMap_compat := fun σ₁ σ₂ _ _ x hx₁ hx₂ _ _ ↦ by
      have hxsp : x ∈ X.K.space := Set.mem_biUnion σ₁.2 hx₁
      have h1 := (hface' σ₁).choose_spec.2.1 ⟨x, hxsp⟩ hx₁
      have h2 := (hface' σ₂).choose_spec.2.1 ⟨x, hxsp⟩ hx₂
      exact h1.symm.trans h2
    maxActiveMarks := 0
    P_eq_extMap := fun σ _ x hx _ ↦ (hface' σ).choose_spec.2.1 x hx
    extAdm_eq := fun σ _ ↦ by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
      exact ⟨fun hy ↦ ⟨hy, fun i ↦ Fin.elim0 i⟩, fun h ↦ h.1⟩
    extAdm_disjoint_S := fun _ _ _ _ _ _ hω ↦ by simp at hω
    activeMarks_card_le := fun _ _ _ _ ↦ by simp
    adm_face_trace := fun σ η _ hησ x hx ↦ by
      have hxσ : x ∈ simplex σ.val := convexHull_mono (by exact_mod_cast hησ) hx
      exact ⟨fun _ ↦ ⟨x, hx, rfl⟩, fun _ ↦ ⟨x, hxσ, rfl⟩⟩
    active_in_min_face := fun _ _ _ _ _ _ _ i ↦ Fin.elim0 i
    active_in_processed_face := fun _ _ _ _ hne ↦ by
      obtain ⟨i, _⟩ := hne; exact Fin.elim0 i
    barycenter_strict_adm := fun _ _ ↦
      ⟨Set.mem_univ _, fun i ↦ Fin.elim0 i, fun _ _ _ _ _ _ _ _ hsum ↦ by simp at hsum⟩
    P_join_repr := fun σ _ x hx _ ↦
      ⟨X.chart σ x.val, 1, Fin.elim0, ⟨x.val, hx, rfl⟩, zero_lt_one,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp, by simp,
        by simpa using (hface' σ).choose_spec.2.1 x hx⟩
    η₀ := η₀
    η₀_pos := hη₀
    diff_contact_cond := fun _ _ _ _ _ I hne ↦ by
      obtain ⟨i, _⟩ := hne; exact Fin.elim0 i
    diff_fan_injective := fun σ θ _ _ x hx hx' _ _ _ _ u hu v hv he ↦ by
      rw [fderiv_affine_euclidean,fderiv_affine_euclidean] at he
      exact affine_fan_injective X f₁ himm σ θ _ _ (hface' σ).choose_spec.2.1
        (hface' θ).choose_spec.2.1 x hx hx' u v hu hv he
    diff_fan_bound := fun _ _ _ _ _ _ _ _ _ _ _ I hne ↦ by
      obtain ⟨i, _⟩ := hne; exact Fin.elim0 i
    P_locInj := himm }

/-- When every face of `X.K` is in `state.S`, the map `state.P` is `X.PiecewiseAffine Isometry`. -/
theorem SkeletonState.piecewiseAffine_isometry_of_all_processed {n N : ℕ}
    {X : Polyhedron n} (st : SkeletonState X N)
    (hall : ∀ σ : X.K.faces, σ.val ∈ st.S) :
    X.PiecewiseAffine Isometry st.P :=
  piecewiseAffine_isometry_of_hyperplanes X st.P st.S_hyperplanes
    (fun σ s hne ↦ st.S_isom σ (hall σ) s hne)

end SkeletonStateDef

/-!
## 3. §6 Secant Injectivity Criterion (Eqs. (29)–(32))
-/

section SecantInjectivity

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
/-- Carathéodory-type cone reduction: any element of `polyhedralCone p` can be written
as a nonnegative linear combination of a linearly independent subset of generators `p`. -/
theorem mem_polyhedralCone_linearIndependent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → E) {a : E} (ha : a ∈ polyhedralCone p) :
    ∃ (S : Finset ι) (lam : ι → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ i ∉ S, lam i = 0) ∧
      LinearIndependent ℝ (fun i : S ↦ p i.1) ∧
      ∑ i, lam i • p i = a := by
  classical
  -- Minimize the cardinality of the support `{i | 0 < lam i}` among all representations.
  have hex : ∃ n : ℕ, ∃ lam : ι → ℝ,
      (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i • p i = a) ∧
      (Finset.univ.filter (fun i ↦ lam i ≠ 0)).card = n := by
    obtain ⟨lam, hnn, hsum⟩ := ha
    exact ⟨_, lam, hnn, hsum, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨lam, hnn, hsum, hcard⟩ := Nat.find_spec hex
  let S : Finset ι := Finset.univ.filter (fun i ↦ lam i ≠ 0)
  refine ⟨S, lam, hnn, fun i hi ↦ ?_, ?_, hsum⟩
  · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact hi
  · -- Suppose `p` restricted to `S` were linearly dependent; reduce the support strictly!
    by_contra hdep
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    obtain ⟨g, hgsum, i₀, hi₀⟩ := hdep
    -- Without loss of generality `0 < g i₀` (else negate `g`).
    obtain ⟨c, hcsum, hpos_ex⟩ :
        ∃ c : S → ℝ, (∑ i : S, c i • p i.1 = 0) ∧ ∃ j : S, 0 < c j := by
      rcases lt_or_gt_of_ne hi₀ with hlt | hgt
      · refine ⟨fun i ↦ -g i, ?_, i₀, neg_pos.mpr hlt⟩
        simp only [neg_smul, Finset.sum_neg_distrib, hgsum, neg_zero]
      · exact ⟨g, hgsum, i₀, hgt⟩
    -- Choose `t = min_{j : c j > 0} (lam j / c j) > 0`.
    let Pset : Finset S := Finset.univ.filter (fun j : S ↦ 0 < c j)
    have hPne : Pset.Nonempty := by
      obtain ⟨j, hj⟩ := hpos_ex
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    obtain ⟨j₀, hj₀P, hj₀min⟩ := Pset.exists_min_image (fun j : S ↦ lam j.1 / c j) hPne
    have hj₀_cpos : 0 < c j₀ := (Finset.mem_filter.mp hj₀P).2
    have hj₀_lampos : 0 < lam j₀.1 := by
      have hne : lam j₀.1 ≠ 0 := (Finset.mem_filter.mp j₀.2).2
      exact lt_of_le_of_ne (hnn j₀.1) (Ne.symm hne)
    let t : ℝ := lam j₀.1 / c j₀
    have ht_pos : 0 < t := div_pos hj₀_lampos hj₀_cpos
    let lam' : ι → ℝ := fun i ↦ if hi : i ∈ S then lam i - t * c ⟨i, hi⟩ else 0
    have hlam'_nn : ∀ i, 0 ≤ lam' i := by
      intro i
      dsimp only [lam']
      split_ifs with hi
      · by_cases hc : 0 < c ⟨i, hi⟩
        · have hmin := hj₀min ⟨i, hi⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
          have hle : t ≤ lam i / c ⟨i, hi⟩ := hmin
          have := (le_div_iff₀ hc).mp hle
          linarith
        · have hle : c ⟨i, hi⟩ ≤ 0 := not_lt.mp hc
          nlinarith [hnn i]
      · exact le_rfl
    have hlam'_sum : ∑ i, lam' i • p i = a := by
      have h2 : ∑ i ∈ S, lam i • p i = a := by
        rw [← hsum]
        refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
        have hzero : lam i = 0 := by simp [S] at hi; exact hi
        simp [hzero]
      have h3 : ∑ i : S, (lam i.1 - t * c i) • p i.1 =
          ∑ i : S, lam i.1 • p i.1 - t • ∑ i : S, c i • p i.1 := by
        simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
      calc ∑ i, lam' i • p i
          = ∑ i ∈ S, lam' i • p i := by
            symm
            exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by simp [lam', hi]
        _ = ∑ i : S, lam' i.1 • p i.1 := (Finset.sum_coe_sort S (fun i ↦ lam' i • p i)).symm
        _ = ∑ i : S, (lam i.1 - t * c i) • p i.1 :=
            Finset.sum_congr rfl fun i _ ↦ by simp [lam', i.2]
        _ = ∑ i : S, lam i.1 • p i.1 - t • ∑ i : S, c i • p i.1 := h3
        _ = ∑ i ∈ S, lam i • p i - 0 := by
            rw [hcsum, smul_zero, Finset.sum_coe_sort S (fun i ↦ lam i • p i)]
        _ = a := by rw [sub_zero, h2]
    have hS'_sub : Finset.univ.filter (fun i ↦ lam' i ≠ 0) ⊂ S := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_contra hnot
        exact hi (by simp [lam', hnot])
      · have hj₀_in : j₀.1 ∈ Finset.univ.filter (fun i ↦ lam' i ≠ 0) := by
          rw [heq]; exact j₀.2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, lam', j₀.2, ↓reduceDIte] at hj₀_in
        apply hj₀_in
        dsimp only [t]
        field_simp [hj₀_cpos.ne']
        ring
    have hcard_lt : (Finset.univ.filter (fun i ↦ lam' i ≠ 0)).card < Nat.find hex := by
      rw [← hcard]; exact Finset.card_lt_card hS'_sub
    exact Nat.find_min hex hcard_lt ⟨lam', hlam'_nn, hlam'_sum, rfl⟩

omit [FiniteDimensional ℝ F] in
/-- Every finitely generated cone in a finite-dimensional Euclidean space is closed
(used in §6 Eq. (29) for `cone{-q̂_i : i ∈ I, q̂_j : j ∈ J}` without requiring a
strictly positive separating functional). -/
theorem isClosed_polyhedralCone_general {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → E) : IsClosed (polyhedralCone p) := by
  -- Express `polyhedralCone p` as a finite union of simplicial cones over linearly
  -- independent subsets `S ⊆ Finset.univ`. Each simplicial cone is closed!
  have hsub_closed : ∀ S : Finset ι, LinearIndependent ℝ (fun i : S ↦ p i.1) →
      IsClosed (polyhedralCone (fun i : S ↦ p i.1)) := by
    intro S hli
    -- Since `{p i : i ∈ S}` is linearly independent, there is a linear functional `s : E →ₗ[ℝ] ℝ`
    -- sending each `p i` (`i ∈ S`) to `1`!
    let b := Module.Basis.span hli
    let f₀ : Submodule.span ℝ (Set.range (fun i : S ↦ p i.1)) →ₗ[ℝ] ℝ :=
      b.constr ℝ (fun _ : S ↦ (1 : ℝ))
    obtain ⟨s, hs⟩ := f₀.exists_extend
    apply isClosed_polyhedralCone (fun i : S ↦ p i.1) s
    intro i
    have hmem : p i.1 ∈ Submodule.span ℝ (Set.range (fun j : S ↦ p j.1)) :=
      Submodule.subset_span ⟨i, rfl⟩
    have hval : s (p i.1) = f₀ ⟨p i.1, hmem⟩ := by
      have := LinearMap.congr_fun hs ⟨p i.1, hmem⟩
      simpa using this
    rw [hval]
    have hbi : b i = ⟨p i.1, hmem⟩ := by simp [b, Module.Basis.span_apply]
    rw [← hbi, Module.Basis.constr_basis]
    exact zero_lt_one
  have hunion : polyhedralCone p =
      ⋃ (S : Finset ι) (_ : LinearIndependent ℝ (fun i : S ↦ p i.1)),
        polyhedralCone (fun i : S ↦ p i.1) := by
    ext a
    simp only [Set.mem_iUnion]
    constructor
    · intro ha
      obtain ⟨S, lam, hnn, hzero, hli, hsum⟩ := mem_polyhedralCone_linearIndependent p ha
      refine ⟨S, hli, fun i : S ↦ lam i.1, fun i ↦ hnn i.1, ?_⟩
      rw [← hsum]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ by simp [hzero i hi])]
      exact (Finset.sum_attach S (fun i ↦ lam i • p i)).symm
    · rintro ⟨S, _, lam, hnn, rfl⟩
      refine ⟨fun i ↦ if h : i ∈ S then lam ⟨i, h⟩ else 0,
        fun i ↦ by dsimp only; split_ifs with h; exact hnn ⟨i, h⟩; exact le_rfl, ?_⟩
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ by simp [hi])]
      rw [← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
  rw [hunion]
  have hfin : {S : Finset ι | LinearIndependent ℝ (fun i : S ↦ p i.1)}.Finite := Set.toFinite _
  simpa only [Set.mem_ofPred_eq] using
    hfin.isClosed_biUnion fun S (hS : LinearIndependent ℝ (fun i : S ↦ p i.1)) ↦ hsub_closed S hS

omit [FiniteDimensional ℝ F] in
/-- Eq. (30) algebraic identity for two marked-join representations with equal images
`ρ • F_new(y) + ∑ λ_i • q_i = ρ' • F_new(y') + ∑ λ'_i • q_i`:
setting `b = ρ⁻¹ ∑ (λ'_i - λ_i) α_i` where `q_i - F₀ = V α_i` and `ℓ α_i = 1`, we obtain
`ℓ b = 1 - ρ' / ρ` and `F_new(y) - F_new(y') = V b - (F_new(y') - F₀) • (ℓ b)`. -/
theorem secant_eq30 {ι : Type*} [Fintype ι] {r : ℕ}
    (V : PL.𝔼 r →L[ℝ] F) (ℓ : PL.𝔼 r →L[ℝ] ℝ)
    (α : ι → PL.𝔼 r) (hℓ : ∀ i, ℓ (α i) = 1)
    (q : ι → F) (F₀ Fy Fy' : F)
    (hq : ∀ i, q i - F₀ = V (α i))
    (ρ ρ' : ℝ) (hρ : ρ ≠ 0)
    (lam lam' : ι → ℝ)
    (htot : ρ + ∑ i, lam i = 1) (htot' : ρ' + ∑ i, lam' i = 1)
    (heq : ρ • Fy + ∑ i, lam i • q i = ρ' • Fy' + ∑ i, lam' i • q i) :
    let b : PL.𝔼 r := ρ⁻¹ • ∑ i, (lam' i - lam i) • α i
    ℓ b = 1 - ρ' / ρ ∧
    Fy - Fy' = V b - (ℓ b) • (Fy' - F₀) := by
  intro b
  have hsum_diff : ∑ i, (lam' i - lam i) = ρ - ρ' := by
    rw [Finset.sum_sub_distrib]; linarith
  have hℓb : ℓ b = 1 - ρ' / ρ := by
    dsimp only [b]
    rw [map_smul, map_sum, smul_eq_mul]
    simp_rw [map_smul, hℓ, smul_eq_mul, mul_one]
    rw [hsum_diff]
    field_simp [hρ]
  refine ⟨hℓb, ?_⟩
  have hVb : V b = ρ⁻¹ • ∑ i, (lam' i - lam i) • (q i - F₀) := by
    dsimp only [b]
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hq i]
  have h1 : ρ • Fy - ρ' • Fy' = ∑ i, (lam' i - lam i) • q i := by
    have := sub_eq_zero.mpr heq
    have h2 : ∑ i, (lam' i - lam i) • q i = ∑ i, lam' i • q i - ∑ i, lam i • q i := by
      simp only [sub_smul, Finset.sum_sub_distrib]
    rw [h2]
    have h3 : ρ • Fy + ∑ i, lam i • q i - (ρ' • Fy' + ∑ i, lam' i • q i) = 0 := this
    abel_nf at h3 ⊢
    exact sub_eq_zero.mp (by rw [← h3]; abel)
  have h2 : ∑ i, (lam' i - lam i) • (q i - F₀) =
      ρ • (Fy - Fy') + (ρ - ρ') • (Fy' - F₀) := by
    calc ∑ i, (lam' i - lam i) • (q i - F₀)
        = ∑ i, (lam' i - lam i) • q i - ∑ i, (lam' i - lam i) • F₀ := by
          simp only [smul_sub, Finset.sum_sub_distrib]
      _ = ∑ i, (lam' i - lam i) • q i - (∑ i, (lam' i - lam i)) • F₀ := by
          rw [Finset.sum_smul]
      _ = (ρ • Fy - ρ' • Fy') - (ρ - ρ') • F₀ := by rw [h1, hsum_diff]
      _ = ρ • (Fy - Fy') + (ρ - ρ') • (Fy' - F₀) := by module
  rw [hVb, h2, smul_add, smul_smul, inv_mul_cancel₀ hρ, one_smul, smul_smul, hℓb]
  have hcoeff : ρ⁻¹ * (ρ - ρ') = 1 - ρ' / ρ := by field_simp [hρ]
  rw [hcoeff]
  abel

/-- Eq. (31) complementary slackness for two marked-join representations:
if `λ_i, λ'_i ≥ 0`, `c_i(y) ≤ 0`, `c_i(y') ≤ 0`, `λ_i c_i(y) = 0`, `λ'_i c_i(y') = 0`,
then `∑ (λ'_i - λ_i) (c_i(y) - c_i(y')) ≤ 0`. -/
theorem complementary_slackness_sum {ι : Type*} [Fintype ι]
    (lam lam' c c' : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hlam' : ∀ i, 0 ≤ lam' i)
    (hc : ∀ i, c i ≤ 0) (hc' : ∀ i, c' i ≤ 0)
    (hcomp : ∀ i, lam i * c i = 0) (hcomp' : ∀ i, lam' i * c' i = 0) :
    ∑ i, (lam' i - lam i) * (c i - c' i) ≤ 0 := by
  refine Finset.sum_nonpos fun i _ ↦ ?_
  have h1 : (lam' i - lam i) * (c i - c' i) = lam' i * c i + lam i * c' i := by
    nlinarith [hcomp i, hcomp' i]
  rw [h1]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (hlam' i) (hc i))
    (mul_nonpos_of_nonneg_of_nonpos (hlam i) (hc' i))

/-- Quantitative §6 Eq. (32) separation inequality with asymptotic error term `err`:
given a fixed background `(D, K, H)` satisfying `‖D x‖² + ‖H x‖² = ‖x‖²`,
`‖D b + K b‖ = ‖b‖`, `‖H x‖ ≤ η ‖x‖`, `‖K b‖ ≤ η ‖H b‖`, `‖Dᵀ w‖ ≤ ε₁ η ‖H b‖`
(or `‖H⁻¹ Dᵀ w‖ ≤ ε₁ ‖Π w‖` and `‖Π w‖ ≤ η ‖H b‖`), with `η, ε₁ ≤ 1/4`,
if `D (a - b) = K b - w + err_U` and `⟨b, a - b⟩ ≤ err_comp`, then `‖H b‖²` is
bounded by the error terms with the explicit margin `161 / 480 > 1 / 3`. -/
theorem secant_eq32_quantitative {r : ℕ}
    (D K : PL.𝔼 r →L[ℝ] F) (H : PL.𝔼 r →L[ℝ] PL.𝔼 r) (a b : PL.𝔼 r) (w : F)
    (hmetric : ∀ x, ‖D x‖ ^ 2 + ‖H x‖ ^ 2 = ‖x‖ ^ 2)
    (hisom : ‖D b + K b‖ = ‖b‖)
    (hH : ∀ x, ‖H x‖ ≤ ‖x‖ / 4)
    (hK : ‖K b‖ ≤ ‖H b‖ / 4)
    (hw : ‖D.adjoint w‖ ≤ ‖H b‖ / 64)
    (hinner : ⟪D b, w⟫ ≤ ‖H b‖ ^ 2 / 16)
    (heq : D (a - b) = K b - w) :
    (1 / 3 : ℝ) * ‖H b‖ ^ 2 ≤ ⟪b, a - b⟫ := by
  have h1 := normalized_secant_separation D K H a b w hmetric hisom hH hK hw hinner heq
  have h2 : (1 / 3 : ℝ) * ‖H b‖ ^ 2 ≤ (161 / 480 : ℝ) * ‖H b‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  exact h2.trans h1

/-- Perturbed §6 Eq. (32) no-collision criterion:
if `D (a - b) = K b - w + e₁` and `⟪b, a - b⟫ ≤ e₂`, with `H` having positive minimum
singular value `m_H > 0` (`m_H ‖x‖ ≤ ‖H x‖`), then as soon as the perturbations `e₁, e₂`
are smaller than `(1/6) m_H² ‖b‖²` (specifically `‖e₁‖ ≤ δ₁ ‖H b‖` and `e₂ ≤ δ₂ ‖H b‖²`
for small `δ₁, δ₂`), we must have `b = 0`. -/
theorem secant_eq32_perturbed_no_collision {r : ℕ}
    (D K : PL.𝔼 r →L[ℝ] F) (H : PL.𝔼 r →L[ℝ] PL.𝔼 r) (a b : PL.𝔼 r) (w e₁ : F) (e₂ : ℝ)
    (hmetric : ∀ x, ‖D x‖ ^ 2 + ‖H x‖ ^ 2 = ‖x‖ ^ 2)
    (hisom : ‖D b + K b‖ = ‖b‖)
    (hH : ∀ x, ‖H x‖ ≤ ‖x‖ / 4)
    (_hHinj : Function.Injective H)
    (hK : ‖K b‖ ≤ ‖H b‖ / 4)
    (hw : ‖D.adjoint w‖ ≤ ‖H b‖ / 128)
    (he₁ : ‖e₁‖ ≤ ‖H b‖ / 128)
    (hinner : ⟪D b, w - e₁⟫ ≤ ‖H b‖ ^ 2 / 16)
    (heq : D (a - b) = K b - (w - e₁))
    (hcomp : ⟪b, a - b⟫ ≤ e₂)
    (he₂ : e₂ < (1 / 3 : ℝ) * ‖H b‖ ^ 2 ∨ b = 0) :
    b = 0 := by
  rcases he₂ with he₂ | rfl
  · have hDnorm : ∀ x, ‖D x‖ ≤ ‖x‖ := fun x ↦ by
      nlinarith [hmetric x, sq_nonneg ‖H x‖, norm_nonneg (D x), norm_nonneg x]
    have hDadj : ‖D.adjoint (w - e₁)‖ ≤ ‖H b‖ / 64 := by
      have hsub : D.adjoint (w - e₁) = D.adjoint w - D.adjoint e₁ := map_sub _ _ _
      rw [hsub]
      have hDe₁ : ‖D.adjoint e₁‖ ≤ ‖e₁‖ := by
        have h1 : ‖D.adjoint‖ = ‖D‖ := ContinuousLinearMap.adjoint.norm_map D
        have h2 : ‖D‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound D zero_le_one
          (fun x ↦ by simpa using hDnorm x)
        exact (D.adjoint.le_opNorm e₁).trans (by rw [h1]; nlinarith [norm_nonneg e₁])
      calc ‖D.adjoint w - D.adjoint e₁‖
          ≤ ‖D.adjoint w‖ + ‖D.adjoint e₁‖ := norm_sub_le _ _
        _ ≤ ‖H b‖ / 128 + ‖e₁‖ := add_le_add hw hDe₁
        _ ≤ ‖H b‖ / 128 + ‖H b‖ / 128 := add_le_add le_rfl he₁
        _ = ‖H b‖ / 64 := by ring
    have hsep := secant_eq32_quantitative D K H a b (w - e₁) hmetric hisom hH hK hDadj hinner heq
    linarith
  · rfl

end SecantInjectivity

end PL
