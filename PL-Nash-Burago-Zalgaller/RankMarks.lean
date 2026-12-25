module

public import MathlibImports

@[expose] public section

noncomputable section
open Set Filter Topology
namespace PL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- A full-rank point is determined by its active equations. This weaker
exponential bound suffices for the backward tolerance induction, and avoids
choosing an independent sublist or any triangulation. -/
theorem finite_full_rank_marks (a : ι → E →L[ℝ] ℝ) (b : ι → ℝ) :
    let S := {x : E | ∀ v : E, (∀ i, a i x = b i → a i v = 0) → v = 0}
    S.Finite ∧ S.ncard ≤ 2^Fintype.card ι := by
  classical
  intro S
  let active : S → Finset ι := fun x ↦ Finset.univ.filter fun i ↦ a i x.val = b i
  have hinj : Function.Injective active := by
    intro x y hxy
    apply Subtype.ext
    have hv : x.val-y.val = 0 := x.property _ fun i hi ↦ by
      have hm : i ∈ active x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
      rw [hxy] at hm
      have hj : a i y.val = b i := (Finset.mem_filter.mp hm).2
      rw [map_sub,hi,hj,sub_self]
    exact sub_eq_zero.mp hv
  letI : Finite S := Finite.of_injective active hinj
  have hf : S.Finite := Set.toFinite S
  letI : Fintype S := hf.fintype
  refine ⟨hf,?_⟩
  rw [Set.ncard_eq_toFinset_card S]
  calc
    _ = Fintype.card S := (Set.toFinset_card S)
    _ ≤ Fintype.card (Finset ι) := Fintype.card_le_of_injective active hinj
    _ = _ := Fintype.card_finset

/-- For an intersection of finitely many affine half spaces, every extreme
point has full-rank active equations. This avoids explicit face enumeration. -/
theorem extreme_point_full_rank (a : ι → E →L[ℝ] ℝ) (b : ι → ℝ)
    (C : Set E) (hC : C = {x | ∀ i, a i x ≤ b i})
    (hconv : Convex ℝ C) {x : E} (hx : x ∈ C.extremePoints ℝ) :
    ∀ v : E, (∀ i, a i x = b i → a i v = 0) → v = 0 := by
  intro v hv
  obtain ⟨hxC,hxext⟩ := (hconv.mem_extremePoints_iff_forall_add_sub).mp hx
  have hxi : ∀ i, a i x ≤ b i := by simpa [hC] using hxC
  have near : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, a i (x+t • v) ≤ b i ∧ a i (x-t • v) ≤ b i := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : a i x = b i
    · exact Filter.Eventually.of_forall fun t ↦ by simp [map_add,map_sub,map_smul,hi,hv i hi]
    · have hlt : a i x < b i := lt_of_le_of_ne (hxi i) hi
      have hp : Continuous (fun t : ℝ ↦ a i (x+t • v)) :=
        (a i).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
      have hm : Continuous (fun t : ℝ ↦ a i (x-t • v)) :=
        (a i).continuous.comp (continuous_const.sub (continuous_id.smul continuous_const))
      have hplus := hp.continuousAt.eventually_lt (continuousAt_const (x := (0:ℝ)) (y := b i))
        (show a i (x+(0:ℝ) • v) < b i by simpa using hlt)
      have hminus := hm.continuousAt.eventually_lt (continuousAt_const (x := (0:ℝ)) (y := b i))
        (show a i (x-(0:ℝ) • v) < b i by simpa using hlt)
      filter_upwards [hplus,hminus] with t ht₁ ht₂
      exact ⟨ht₁.le,ht₂.le⟩
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp near
  have hmem : ε/2 ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity : 0 < ε/2)]
    linarith
  have hh := hball hmem
  have hp : x+(ε/2) • v ∈ C := by rw [hC]; exact fun i ↦ (hh i).1
  have hm : x-(ε/2) • v ∈ C := by rw [hC]; exact fun i ↦ (hh i).2
  exact (smul_eq_zero.mp (hxext _ hp hm)).resolve_left (by positivity)

/-- A compact intersection of finitely many half spaces has finitely many
extreme points and equals their convex hull. The bound is uniform in the
coefficients (angles and minimal edge lengths never enter). -/
theorem compact_halfspace_vertices [FiniteDimensional ℝ E]
    (a : ι → E →L[ℝ] ℝ) (b : ι → ℝ)
    (C : Set E) (hC : C = {x | ∀ i, a i x ≤ b i})
    (hK : IsCompact C) (hconv : Convex ℝ C) :
    (C.extremePoints ℝ).Finite ∧ (C.extremePoints ℝ).ncard ≤ 2^Fintype.card ι ∧
      convexHull ℝ (C.extremePoints ℝ) = C := by
  obtain ⟨hf,hcard⟩ := finite_full_rank_marks a b
  have hs : C.extremePoints ℝ ⊆ {x : E | ∀ v : E, (∀ i, a i x = b i → a i v = 0) → v = 0} :=
    fun x hx ↦ extreme_point_full_rank a b C hC hconv hx
  have hfin := hf.subset hs
  refine ⟨hfin, (Set.ncard_le_ncard hs hf).trans hcard,?_⟩
  exact (hfin.isCompact_convexHull ℝ).isClosed.closure_eq.symm.trans
    (closure_convexHull_extremePoints hK hconv)

end PL
