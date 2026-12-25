module

public import MaximalExterior
public import FaceCoverageNoInverse
public import ExteriorReserve
public import ExteriorPLApprox

@[expose] public section

noncomputable section
open Set Metric Topology
namespace PL

/-- A fixed compact relative reserve, on which *every* sufficiently close
globally nonexpansive exterior formula has complete join coverage.
The reserve and its error threshold do not depend on the requested
piecewise-isometric approximation. -/
structure MaximalExteriorFamily {n N : ℕ} {X : Polyhedron n}
    (σ : X.K.faces) {axis : Option (Finset (PL.𝔼 X.m))}
    (st : SkeletonState X N axis) where
  D : Set (PL.𝔼 n)
  compact : IsCompact D
  located : ∀ y ∈ D, ∃ z ∈ simplex σ.val,
    X.chart σ z = y ∧ (∀ ω ∈ st.S, z ∉ simplex ω) ∧ y ∈ st.extDom σ
  c : ℝ
  c_nonneg : 0 ≤ c
  c_lt : c < 1
  old_short : ∀ y ∈ st.extDom σ, ∀ z ∈ st.extDom σ,
    dist (st.extMap σ y) (st.extMap σ z) ≤ c * dist y z
  κ : ℝ
  κ_pos : 0 < κ
  covered : ∀ U : PL.𝔼 n → PL.𝔼 N, LipschitzWith 1 U →
    (∀ y ∈ D, ‖U y-st.extMap σ y‖ < κ) →
    ∀ x ∈ X.chart σ '' simplex σ.val,
      ∃ J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
        (fun i : st.faceMarks σ => (st.marks i.val).q) U,
        J.y ∈ D ∧ J.point = x

/-- Existence of the fixed reserve is unconditional; this is the
geometric coverage part of the maximal-face construction. It does not
require prior longitudinal metric preparation or a bound on η₀. -/
theorem exists_maximal_exterior_family {n N : ℕ} {X : Polyhedron n}
    {axis : Option (Finset (PL.𝔼 X.m))} (st : SkeletonState X N axis)
    (σ : X.K.faces) (hσ : σ.val ∉ st.S)
    (hbdry : ∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S) :
    Nonempty (MaximalExteriorFamily σ st) := by
  obtain ⟨K,O,hK,hO,hKO,hAdm,hreturn,hloc⟩ :=
    st.exists_exterior_relative_reserve σ hσ hbdry
  obtain ⟨κ,hκ,hcov⟩ := st.coverage_of_short_exterior_approx σ hσ K hK O hO hKO hAdm hreturn
  obtain ⟨c,hc,hc1,hshort⟩ := st.extMap_strict_short σ hσ
  exact ⟨⟨K,hK,hloc,c,hc,hc1,hshort,κ,hκ,hcov⟩⟩

/-- The only free geometric choice remaining for D is a finite rigid
approximation on the fixed reserve. Coverage is automatic. -/
structure MaximalExteriorFamily.Approx {n N : ℕ} {X : Polyhedron n}
    {σ : X.K.faces} {axis : Option (Finset (PL.𝔼 X.m))}
    {st : SkeletonState X N axis} (f : MaximalExteriorFamily σ st) (δ : ℝ) where
  U : PL.𝔼 n → PL.𝔼 N
  short : LipschitzWith 1 U
  numPieces : ℕ
  Q : Fin numPieces → Set (PL.𝔼 n)
  rigid : ∀ a, ∀ y ∈ Q a, ∀ z ∈ Q a, ‖U y-U z‖ = ‖y-z‖
  pieces_cover : f.D ⊆ ⋃ a,Q a
  approxκ : ∀ y ∈ f.D, ‖U y-st.extMap σ y‖ < f.κ
  approxδ : ∀ y ∈ f.D, ‖U y-st.extMap σ y‖ ≤ δ/2*Real.sqrt (1-f.c^2)

/-- Arbitrarily close finite rigid approximations on every fixed reserve
exist by finite metric interpolation. These approximations are not
claimed to be locally injective. -/
theorem MaximalExteriorFamily.exists_approx {n N : ℕ} {X : Polyhedron n}
    {σ : X.K.faces} {axis : Option (Finset (PL.𝔼 X.m))}
    {st : SkeletonState X N axis} (f : MaximalExteriorFamily σ st)
    (hn : 0 < n) (hle : n ≤ N) (δ : ℝ) (hδ : 0 < δ) :
    Nonempty (f.Approx δ) := by
  let ε := min (f.κ/2) (δ/2*Real.sqrt (1-f.c^2))
  have hs : 0 < 1-f.c^2 := by nlinarith [f.c_nonneg,f.c_lt]
  have hε : 0 < ε := lt_min (half_pos f.κ_pos) (mul_pos (half_pos hδ) (Real.sqrt_pos.mpr hs))
  have hD : f.D ⊆ st.extDom σ := fun y hy => (f.located y hy).choose_spec.2.2.2
  have hshort : LipschitzOnWith 1 (st.extMap σ) f.D := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact (f.old_short x (hD hx) y (hD hy)).trans
      (by simpa only [NNReal.coe_one,one_mul] using mul_le_of_le_one_left dist_nonneg f.c_lt.le)
  obtain ⟨U,hU,hclose,C,hCcov,hCiso⟩ := finite_isometric_approx_on_compact hn hle
    f.D f.compact (st.extMap σ) hshort ε hε
  let e := Fintype.equivFin C
  let Q (i : Fin (Fintype.card C)) : Set (PL.𝔼 n) := (e.symm i).val
  refine ⟨⟨U,hU, Fintype.card C,Q,
    fun i y hy z hz => hCiso _ (e.symm i).property y hy z hz,?_,?_,?_⟩⟩
  · intro x hx
    obtain ⟨c,hc,hxc⟩ := hCcov x hx
    exact mem_iUnion.mpr ⟨e ⟨c,hc⟩,by simpa [Q] using hxc⟩
  · intro x hx
    exact ((hclose x hx).trans (min_le_left _ _)).trans_lt (half_lt_self f.κ_pos)
  · intro x hx
    exact (hclose x hx).trans (min_le_right _ _)

/-- Local separation is now the *only* additional condition needed of
the chosen exterior approximation. All other fields of the old
geometric candidate follow from the fixed reserve and interpolation. -/
def MaximalExteriorFamily.Approx.Separates {n N : ℕ} {X : Polyhedron n}
    {σ : X.K.faces} {axis : Option (Finset (PL.𝔼 X.m))}
    {st : SkeletonState X N axis} {f : MaximalExteriorFamily σ st} {δ : ℝ}
    (a : f.Approx δ) (O : X → Set X) : Prop :=
  ∀ W : PL.𝔼 n → PL.𝔼 N,
    (∀ J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
      (fun i : st.faceMarks σ => (st.marks i.val).q) a.U,
        J.y ∈ f.D → J.point ∈ X.chart σ '' simplex σ.val → W J.point = J.image) →
    ∀ i (x y : X), x ∈ O i → y ∈ O i →
      (x.val ∈ simplex σ.val ∨ y.val ∈ simplex σ.val) →
      faceReplacement st.P σ W x = faceReplacement st.P σ W y → x = y

def MaximalExteriorFamily.Approx.toCandidate {n N : ℕ} {X : Polyhedron n}
    {σ : X.K.faces} {axis : Option (Finset (PL.𝔼 X.m))}
    {st : SkeletonState X N axis} {f : MaximalExteriorFamily σ st} {δ : ℝ}
    (a : f.Approx δ) (O : X → Set X) (hsep : a.Separates O) :
    MaximalExteriorCandidate σ st O δ :=
  { U := a.U
    D := f.D
    numPieces := a.numPieces
    Q := a.Q
    short := a.short.lipschitzOnWith
    rigid := a.rigid
    pieces_cover := a.pieces_cover
    located := f.located
    c := f.c
    c_nonneg := f.c_nonneg
    c_lt := f.c_lt
    old_short := f.old_short
    approx := a.approxδ
    covered := f.covered a.U a.short a.approxκ
    separate := hsep }

end PL
