module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.SeparatedMap

/-!
# Isometric PL approximation in positive codimension

The same statement covers immersions and embeddings. The two piecewise
conditions may use different finite subdivisions of the same polyhedron.
-/

@[expose] public section

open Geometry Topology

namespace PL

abbrev 𝔼 (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The closed simplex spanned by the vertices of a face. -/
def simplex {m : ℕ} (σ : Finset (𝔼 m)) : Set (𝔼 m) :=
  convexHull ℝ (σ : Set (𝔼 m))

/-- A finite piecewise Euclidean polyhedron of dimension at most `n`.
The auxiliary realization in dimension `m` supplies the topology.
The charts give each face its own Euclidean metric, agreeing on overlaps. -/
structure Polyhedron (n : ℕ) where
  m : ℕ
  K : SimplicialComplex ℝ (𝔼 m)
  finite : K.faces.Finite
  chart : K.faces → (𝔼 m →ᵃ[ℝ] 𝔼 n)
  faithful : ∀ σ, Set.InjOn (chart σ) (simplex σ.val)
  compatible : ∀ σ τ,
    ∀ x ∈ simplex σ.val ∩ simplex τ.val, ∀ y ∈ simplex σ.val ∩ simplex τ.val,
      dist (chart σ x) (chart σ y) = dist (chart τ x) (chart τ y)

namespace Polyhedron

variable {n N : ℕ} (X : Polyhedron n)

instance : CoeSort (Polyhedron n) Type := ⟨fun X ↦ ↥X.K.space⟩

/-- The norm on `C(X, 𝔼 N)` is the uniform norm. -/
instance compactSpace : CompactSpace X := by
  apply isCompact_iff_compactSpace.mp
  exact X.finite.isCompact_biUnion fun σ _ ↦ σ.finite_toSet.isCompact_convexHull ℝ

/-- On each simplex of a finite subdivision, `f` is given in Euclidean
coordinates by an affine map satisfying `P`.

On a lower-dimensional simplex a short affine map extends by orthogonal
projection. An isometric one extends by completing orthonormal frames
when `n ≤ N`. Thus the use of whole-space affine maps loses no generality. -/
def PiecewiseAffine (P : (𝔼 n → 𝔼 N) → Prop) (f : C(X, 𝔼 N)) : Prop :=
  ∃ T : SimplicialComplex ℝ (𝔼 X.m),
    T.faces.Finite ∧ T.space = X.K.space ∧
    ∀ τ ∈ T.faces, ∃ σ : X.K.faces,
      simplex τ ⊆ simplex σ.val ∧
      ∃ A : 𝔼 n →ᵃ[ℝ] 𝔼 N, P A ∧
        ∀ x : X, x.val ∈ simplex τ → f x = A (X.chart σ x.val)

end Polyhedron

end PL

namespace PL

open scoped BigOperators RealInnerProductSpace

section Barycentric
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A weighted sum, used for the simultaneous joins in section 4 of the draft. -/
def barycenter (a : ι → ℝ) (p : ι → E) : E := ∑ i, a i • p i

/-- The squared distance between two weighted means differs from the
weighted mean of squared pairwise distances by the two variances. -/
theorem cross_energy (a : ι → ℝ) (b : κ → ℝ)
    (p : ι → E) (q : κ → E)
    (ha : ∑ i, a i = 1) (hb : ∑ j, b j = 1) :
    (∑ i, ∑ j, a i * b j * ‖p i - q j‖ ^ 2) =
      (∑ i, a i * ‖p i‖ ^ 2) + (∑ j, b j * ‖q j‖ ^ 2) -
        2 * ⟪barycenter a p, barycenter b q⟫ := by
  classical
  simp only [norm_sub_sq_real, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  have h₁ : (∑ i, ∑ j, a i * b j * ‖p i‖ ^ 2) =
      ∑ i, a i * ‖p i‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp_rw [show ∀ j, a i * b j * ‖p i‖ ^ 2 = (a i * ‖p i‖ ^ 2) * b j by
      intro j; ring, ← Finset.mul_sum, hb, mul_one]
  have h₂ : (∑ i, ∑ j, a i * b j * ‖q j‖ ^ 2) =
      ∑ j, b j * ‖q j‖ ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    simp_rw [show ∀ i, a i * b j * ‖q j‖ ^ 2 = (b j * ‖q j‖ ^ 2) * a i by
      intro i; ring, ← Finset.mul_sum, ha, mul_one]
  have h₃ : (∑ i, ∑ j, a i * b j * (2 * ⟪p i, q j⟫)) =
      2 * ⟪barycenter a p, barycenter b q⟫ := by
    simp only [barycenter, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [h₁, h₂, h₃]
  ring

/-- Two compatible finite weighted configurations satisfy the exact secant
identity (19) of the manuscript. -/
theorem join_secant_identity (a : ι → ℝ) (b : κ → ℝ)
    (p : ι → E) (q : κ → E) (P : ι → F) (Q : κ → F)
    (ha : ∑ i, a i = 1) (hb : ∑ j, b j = 1)
    (hp : ∀ i j, ‖p i - p j‖ = ‖P i - P j‖)
    (hq : ∀ i j, ‖q i - q j‖ = ‖Q i - Q j‖) :
    ‖barycenter a p - barycenter b q‖ ^ 2 -
      ‖barycenter a P - barycenter b Q‖ ^ 2 =
      ∑ i, ∑ j, a i * b j * (‖p i - q j‖ ^ 2 - ‖P i - Q j‖ ^ 2) := by
  classical
  have hp' : (∑ i, ∑ j, a i * a j * ‖p i - p j‖ ^ 2) =
      ∑ i, ∑ j, a i * a j * ‖P i - P j‖ ^ 2 := by simp_rw [hp]
  have hq' : (∑ i, ∑ j, b i * b j * ‖q i - q j‖ ^ 2) =
      ∑ i, ∑ j, b i * b j * ‖Q i - Q j‖ ^ 2 := by simp_rw [hq]
  rw [cross_energy a a p p ha ha, cross_energy a a P P ha ha] at hp'
  rw [cross_energy b b q q hb hb, cross_energy b b Q Q hb hb] at hq'
  simp only [real_inner_self_eq_norm_sq] at hp' hq'
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [cross_energy a b p q ha hb, cross_energy a b P Q ha hb,
    norm_sub_sq_real, norm_sub_sq_real]
  linarith

/-- Shortness of a simultaneous join follows from its cross distances. -/
theorem join_short (a : ι → ℝ) (b : κ → ℝ)
    (p : ι → E) (q : κ → E) (P : ι → F) (Q : κ → F)
    (ha : ∑ i, a i = 1) (hb : ∑ j, b j = 1)
    (ha₀ : ∀ i, 0 ≤ a i) (hb₀ : ∀ j, 0 ≤ b j)
    (hp : ∀ i j, ‖p i - p j‖ = ‖P i - P j‖)
    (hq : ∀ i j, ‖q i - q j‖ = ‖Q i - Q j‖)
    (hc : ∀ i j, ‖P i - Q j‖ ≤ ‖p i - q j‖) :
    ‖barycenter a P - barycenter b Q‖ ≤ ‖barycenter a p - barycenter b q‖ := by
  have h := join_secant_identity a b p q P Q ha hb hp hq
  have hs : 0 ≤ ∑ i, ∑ j, a i * b j * (‖p i - q j‖ ^ 2 - ‖P i - Q j‖ ^ 2) := by
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (mul_nonneg (ha₀ i) (hb₀ j))
      (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hc i j) 2))
  nlinarith [norm_nonneg (barycenter a P - barycenter b Q),
    norm_nonneg (barycenter a p - barycenter b q)]

end Barycentric
end PL

namespace PL
open scoped BigOperators RealInnerProductSpace

section BarycentricEstimates
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The strict defect of one cross pair gives a quantitative lower bound
on the defect of the joined secant, as in (26). -/
theorem join_defect_lower_bound (a : ι → ℝ) (b : κ → ℝ)
    (p : ι → E) (q : κ → E) (P : ι → F) (Q : κ → F)
    (ha : ∑ i, a i = 1) (hb : ∑ j, b j = 1)
    (ha₀ : ∀ i, 0 ≤ a i) (hb₀ : ∀ j, 0 ≤ b j)
    (hp : ∀ i j, ‖p i - p j‖ = ‖P i - P j‖)
    (hq : ∀ i j, ‖q i - q j‖ = ‖Q i - Q j‖)
    (hc : ∀ i j, ‖P i - Q j‖ ≤ ‖p i - q j‖)
    (i₀ : ι) (j₀ : κ) :
    a i₀ * b j₀ * (‖p i₀ - q j₀‖ ^ 2 - ‖P i₀ - Q j₀‖ ^ 2) ≤
      ‖barycenter a p - barycenter b q‖ ^ 2 -
        ‖barycenter a P - barycenter b Q‖ ^ 2 := by
  classical
  rw [join_secant_identity a b p q P Q ha hb hp hq]
  have hn : ∀ i j, 0 ≤ a i * b j * (‖p i - q j‖ ^ 2 - ‖P i - Q j‖ ^ 2) :=
    fun i j => mul_nonneg (mul_nonneg (ha₀ i) (hb₀ j))
      (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hc i j) 2))
  have hj : a i₀ * b j₀ * (‖p i₀ - q j₀‖ ^ 2 - ‖P i₀ - Q j₀‖ ^ 2) ≤
      ∑ j, a i₀ * b j * (‖p i₀ - q j‖ ^ 2 - ‖P i₀ - Q j‖ ^ 2) :=
    Finset.single_le_sum (fun j _ => hn i₀ j) (Finset.mem_univ j₀)
  exact hj.trans (Finset.single_le_sum
    (fun i _ => Finset.sum_nonneg (fun j _ => hn i j)) (Finset.mem_univ i₀))

/-- Under a strict contraction between the exterior points, two joins
with positive exterior weights and identical source points must have
identical exterior points. This is the strict part of the uniqueness
argument in section 4. -/
theorem strict_join_exterior_unique (a : ι → ℝ) (b : κ → ℝ)
    (p : ι → E) (q : κ → E) (P : ι → F) (Q : κ → F)
    (ha : ∑ i, a i = 1) (hb : ∑ j, b j = 1)
    (ha₀ : ∀ i, 0 ≤ a i) (hb₀ : ∀ j, 0 ≤ b j)
    (hp : ∀ i j, ‖p i - p j‖ = ‖P i - P j‖)
    (hq : ∀ i j, ‖q i - q j‖ = ‖Q i - Q j‖)
    (hc : ∀ i j, ‖P i - Q j‖ ≤ ‖p i - q j‖)
    (i₀ : ι) (j₀ : κ) (hai : 0 < a i₀) (hbj : 0 < b j₀)
    (c : ℝ) (_hc₀ : 0 ≤ c) (hc₁ : c < 1)
    (hcontract : ‖P i₀ - Q j₀‖ ≤ c * ‖p i₀ - q j₀‖)
    (heq : barycenter a p = barycenter b q) :
    p i₀ = q j₀ := by
  have h := join_defect_lower_bound a b p q P Q ha hb ha₀ hb₀ hp hq hc i₀ j₀
  rw [heq, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_sub] at h
  by_contra hneq
  have hpos : 0 < ‖p i₀ - q j₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hneq)
  have hlt : ‖P i₀ - Q j₀‖ < ‖p i₀ - q j₀‖ :=
    hcontract.trans_lt (by nlinarith)
  have hpos' : 0 < ‖p i₀ - q j₀‖ ^ 2 - ‖P i₀ - Q j₀‖ ^ 2 := by
    nlinarith [norm_nonneg (P i₀ - Q j₀)]
  have := mul_pos (mul_pos hai hbj) hpos'
  nlinarith [sq_nonneg ‖barycenter a P - barycenter b Q‖]

end BarycentricEstimates

/-- The elementary null quadratic-form calculation in section 2. -/
theorem null_coordinate_identity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) :
    ‖u + v‖ ^ 2 - ‖u - v‖ ^ 2 = 4 * ⟪u, v⟫ := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

end PL

namespace PL

/-- Already isometric immersions require no perturbation. -/
theorem approximation_of_piecewise_isometry {n N : ℕ}
    (X : Polyhedron n) (f₀ : C(X, 𝔼 N))
    (hiso : X.PiecewiseAffine Isometry f₀)
    (himm : IsLocallyInjective f₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C(X, 𝔼 N), ‖f - f₀‖ < ε ∧
      X.PiecewiseAffine Isometry f ∧ IsLocallyInjective f ∧
      (IsEmbedding f₀ → IsEmbedding f) := by
  exact ⟨f₀, by simpa using hε, hiso, himm, id⟩

/-- The full approximation conclusion in dimension zero. -/
theorem isometric_approximation_dim_zero {N : ℕ}
    (X : Polyhedron 0) (f₀ : C(X, 𝔼 N))
    (hshort : X.PiecewiseAffine (LipschitzWith 1) f₀)
    (himm : IsLocallyInjective f₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C(X, 𝔼 N), ‖f - f₀‖ < ε ∧
      X.PiecewiseAffine Isometry f ∧ IsLocallyInjective f ∧
      (IsEmbedding f₀ → IsEmbedding f) := by
  apply approximation_of_piecewise_isometry X f₀ _ himm hε
  obtain ⟨T, hf, hs, h⟩ := hshort
  refine ⟨T, hf, hs, ?_⟩
  intro τ hτ
  obtain ⟨σ, hsub, A, _, heq⟩ := h τ hτ
  refine ⟨σ, hsub, A, Isometry.of_dist_eq ?_, heq⟩
  intro x y
  rw [Subsingleton.elim x y, dist_self, dist_self]

/-- Rescaling the target makes a piecewise short affine map strictly short. -/
theorem Polyhedron.scale_short {n N : ℕ} (X : Polyhedron n)
    (f : C(X, 𝔼 N)) (hf : X.PiecewiseAffine (LipschitzWith 1) f)
    (c : NNReal) :
    X.PiecewiseAffine (LipschitzWith c) ((c : ℝ) • f) := by
  obtain ⟨T, hfinite, hspace, ht⟩ := hf
  refine ⟨T, hfinite, hspace, ?_⟩
  intro τ hτ
  obtain ⟨σ, hsub, A, hA, heq⟩ := ht τ hτ
  refine ⟨σ, hsub, (c : ℝ) • A, LipschitzWith.of_dist_le_mul ?_, ?_⟩
  · intro x y
    change dist ((c : ℝ) • A x) ((c : ℝ) • A y) ≤ (c : ℝ) * dist x y
    rw [dist_smul₀, Real.norm_of_nonneg c.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (by simpa using hA.dist_le_mul x y) c.coe_nonneg
  · intro x hx
    change (c : ℝ) • f x = (c : ℝ) • A (X.chart σ x.val)
    rw [heq x hx]

/-- It is sufficient to prove the approximation theorem for strictly short
PL maps. The hypothesis below is precisely the still-open strict version;
this result is a reduction and supplies no proof of that hypothesis. -/
theorem reduce_to_strict_short {n N : ℕ} (X : Polyhedron n)
    (hstrict : ∀ (g : C(X, 𝔼 N)) (c : NNReal), 0 < c → c < 1 →
      X.PiecewiseAffine (LipschitzWith c) g → IsLocallyInjective g →
      ∀ δ : ℝ, 0 < δ →
        ∃ f : C(X, 𝔼 N), ‖f - g‖ < δ ∧
          X.PiecewiseAffine Isometry f ∧ IsLocallyInjective f ∧
          (IsEmbedding g → IsEmbedding f))
    (f₀ : C(X, 𝔼 N)) (hshort : X.PiecewiseAffine (LipschitzWith 1) f₀)
    (himm : IsLocallyInjective f₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C(X, 𝔼 N), ‖f - f₀‖ < ε ∧
      X.PiecewiseAffine Isometry f ∧ IsLocallyInjective f ∧
      (IsEmbedding f₀ → IsEmbedding f) := by
  let d : ℝ := min (1 / 2) (ε / (2 * (‖f₀‖ + 1)))
  have hdpos : 0 < d := lt_min (by norm_num)
    (div_pos hε (by positivity))
  have hdle : d ≤ 1 / 2 := min_le_left _ _
  have hbound : d ≤ ε / (2 * (‖f₀‖ + 1)) := min_le_right _ _
  have hdsmall : d * ‖f₀‖ < ε / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (‖f₀‖ + 1))).mp hbound
    nlinarith
  let c : NNReal := ⟨1 - d, by linarith⟩
  have hcpos : 0 < c := by exact_mod_cast (show (0 : ℝ) < 1 - d by linarith)
  have hclt : c < 1 := by exact_mod_cast (show 1 - d < (1 : ℝ) by linarith)
  let g : C(X, 𝔼 N) := (c : ℝ) • f₀
  have hginj : IsLocallyInjective g := by
    exact himm.comp_left (smul_right_injective (𝔼 N) (show (c : ℝ) ≠ 0 by exact_mod_cast hcpos.ne'))
  have hgd : ‖g - f₀‖ < ε / 2 := by
    change ‖(1 - d) • f₀ - f₀‖ < ε / 2
    have he : (1 - d) • f₀ - f₀ = (-d) • f₀ := by
      apply ContinuousMap.ext
      intro x
      change (1 - d) • f₀ x - f₀ x = (-d) • f₀ x
      rw [sub_smul, one_smul, sub_sub_cancel_left, neg_smul]
    rw [he, norm_smul, norm_neg, Real.norm_of_nonneg hdpos.le]
    exact hdsmall
  obtain ⟨f, hf, hiso, hloc, hemb⟩ :=
    hstrict g c hcpos hclt (X.scale_short f₀ hshort c) hginj (ε / 2) (by linarith)
  refine ⟨f, ?_, hiso, hloc, ?_⟩
  · calc
      ‖f - f₀‖ = ‖(f - g) + (g - f₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖f - g‖ + ‖g - f₀‖ := norm_add_le _ _
      _ < ε := by linarith
  · intro h
    apply hemb
    exact (g.continuous.isClosedEmbedding
      ((smul_right_injective (𝔼 N) (show (c : ℝ) ≠ 0 by exact_mod_cast hcpos.ne')).comp
        h.injective)).isEmbedding

end PL

namespace PL
open scoped RealInnerProductSpace

section LocalAlgebra
variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

omit [InnerProductSpace ℝ G] in
/-- The secant defect of a partially joined derivative, equation (51).
The cross terms cancel because the contact projection is exact. -/
theorem partial_join_defect (L : G → E) (V : G → F)
    (A : E → F) (hL : Isometry L) (hV : Isometry V)
    (hL₀ : L 0 = 0) (hV₀ : V 0 = 0)
    (z₀ : E) (w : G)
    (hcontact : ⟪z₀, L w⟫ = ⟪A z₀, V w⟫) :
    ‖z₀ + L w‖ ^ 2 - ‖A z₀ + V w‖ ^ 2 =
    ‖z₀‖ ^ 2 - ‖A z₀‖ ^ 2 := by
  have hl : ‖L w‖ = ‖w‖ := by
    have h := hL.dist_eq w 0
    simpa [hL₀] using h
  have hv : ‖V w‖ = ‖w‖ := by
    have h := hV.dist_eq w 0
    simpa [hV₀] using h
  rw [norm_add_sq_real, norm_add_sq_real, hcontact, hl, hv]
  ring

omit [InnerProductSpace ℝ E] in
/-- The radial identity (47) for an affine isometric piece. The quantity
on the left is the directional derivative of its squared contact defect. -/
theorem radial_contact_identity (A : E → F) (hA : Isometry A)
    (hA₀ : A 0 = 0) (x : E) (v : F) :
    -2 * ⟪A x, v⟫ = ‖x‖ ^ 2 - ‖A x + v‖ ^ 2 + ‖v‖ ^ 2 := by
  have h : ‖A x‖ = ‖x‖ := by
    simpa [hA₀] using hA.dist_eq x 0
  rw [norm_add_sq_real, h]
  ring

/-- The scalar inequality used to compare two joins in (21). -/
theorem comparison_bound (s a c : ℝ) (hc : 0 ≤ c) (hc' : c < 1) :
    -(a ^ 2 / (1 - c ^ 2)) ≤ s ^ 2 - (c * s + a) ^ 2 := by
  have hpos : 0 < 1 - c ^ 2 := by nlinarith
  rw [← neg_div, div_le_iff₀ hpos]
  nlinarith [sq_nonneg ((1 - c ^ 2) * s - c * a)]

end LocalAlgebra
end PL
