module

public import BrehmExtension
public import SimultaneousJoin

@[expose] public section

noncomputable section
open Set Metric Topology
open scoped RealInnerProductSpace BigOperators
namespace PL

/-- Nonexpansive retraction onto a closed convex set in finite-dimensional
Euclidean space, extracted from the existing strongly monotone VI. -/
theorem exists_nonexpansive_retraction {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (C : Set E) (hne : C.Nonempty) (hc : Convex ℝ C) (hclosed : IsClosed C) :
    ∃ R : E → E, LipschitzWith 1 R ∧ (∀ x, R x ∈ C) ∧ ∀ x ∈ C, R x = x := by
  have hVI (x : E) : ∃! a ∈ C, ∀ u ∈ C, inner ℝ (a-x) (u-a) ≥ 0 := by
    apply vi_unique_solution_of_stronglyMonotone C hne hc hclosed (fun a => a-x) 1 1
      zero_lt_one le_rfl
    · intro a ha b hb
      rw [sub_sub_sub_cancel_right,real_inner_self_eq_norm_sq,one_mul]
    · intro a ha b hb
      rw [sub_sub_sub_cancel_right,one_mul]
  let R : E → E := fun x => (hVI x).choose
  have hRC (x : E) : R x ∈ C := (hVI x).choose_spec.1.1
  have hRV (x : E) (u : E) (hu : u ∈ C) : inner ℝ (x-R x) (u-R x) ≤ 0 := by
    have h := (hVI x).choose_spec.1.2 u hu
    change 0 ≤ inner ℝ (R x-x) (u-R x) at h
    rw [← neg_sub x (R x),inner_neg_left] at h
    linarith
  refine ⟨R,?_,hRC,fun x hx => ?_⟩
  · rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [NNReal.coe_one,one_mul,dist_eq_norm]
    have h1 := hRV x (R y) (hRC y)
    have h2 := hRV y (R x) (hRC x)
    have hsum : inner ℝ (R x - R y) (R x - R y) ≤ inner ℝ (x-y) (R x-R y) := by
      have he : inner ℝ (x-R x) (R y-R x) + inner ℝ (y-R y) (R x-R y) =
          inner ℝ (R x-R y) (R x-R y)-inner ℝ (x-y) (R x-R y) := by
        simp only [inner_sub_left,inner_sub_right]
        ring
      linarith
    rw [real_inner_self_eq_norm_sq] at hsum
    have hcs := real_inner_le_norm (x-y) (R x-R y)
    by_cases h0 : ‖R x-R y‖ = 0
    · rw [h0]; exact norm_nonneg _
    · have hp := lt_of_le_of_ne (norm_nonneg (R x-R y)) (Ne.symm h0)
      nlinarith
  · exact ((hVI x).choose_spec.2 x ⟨hx,fun u _ => by rw [sub_self,inner_zero_left]⟩).symm

/-- Finite piecewise-isometric approximation on an arbitrary compact set,
not necessarily convex. The exterior formula can be made nonexpansive
on the whole Euclidean space. Only the approximation on the compact
reserve needs a finite rigid cover. -/
theorem finite_isometric_approx_on_compact {n N : ℕ} (hn : 0 < n) (hle : n ≤ N)
    (K : Set (PL.𝔼 n)) (hK : IsCompact K)
    (f : PL.𝔼 n → PL.𝔼 N) (hf : LipschitzOnWith 1 f K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ U : PL.𝔼 n → PL.𝔼 N, LipschitzWith 1 U ∧
      (∀ x ∈ K, ‖U x-f x‖ ≤ ε) ∧
      ∃ C : Finset (Set (PL.𝔼 n)),
        (∀ x ∈ K, ∃ c ∈ C, x ∈ c) ∧
        (∀ c ∈ C, ∀ x ∈ c, ∀ y ∈ c, ‖U x-U y‖ = ‖x-y‖) := by
  classical
  obtain ⟨t,htK,htfin,htcov⟩ := hK.finite_cover_balls (half_pos hε)
  obtain ⟨r,hr,hKr⟩ := hK.isBounded.subset_closedBall_lt 0 (0:PL.𝔼 n)
  have hpq (i) (hi : i ∈ htfin.toFinset) (j) (hj : j ∈ htfin.toFinset) :
      ‖f i-f j‖ ≤ ‖id i-id j‖ := by
    simpa [dist_eq_norm] using hf.dist_le_mul i (htK (htfin.mem_toFinset.mp hi))
      j (htK (htfin.mem_toFinset.mp hj))
  obtain ⟨R,hR,W,hW,hWI,C,hCsub,hCcov,hCiso⟩ :=
    finite_short_interpolation hn hle htfin.toFinset id f hpq r hr
  have hRpos : 0 < R := hr.trans hR
  let D := closedBall (0:PL.𝔼 n) R
  have hKD : K ⊆ D := hKr.trans (closedBall_subset_closedBall hR.le)
  obtain ⟨T,hT,hTD,hTfix⟩ := exists_nonexpansive_retraction D
    ⟨0,mem_closedBall_self hRpos.le⟩ (convex_closedBall _ _) isClosed_closedBall
  let U := W ∘ T
  have hU : LipschitzWith 1 U := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    exact (hW.dist_le_mul _ (hTD x) _ (hTD y)).trans
      (by simpa using hT.dist_le_mul x y)
  have hfix (x : PL.𝔼 n) (hx : x ∈ D) : U x = W x := by simp [U,hTfix x hx]
  refine ⟨U,hU,?_,C,fun x hx => hCcov x (hKD hx),?_⟩
  · intro x hx
    obtain ⟨y,hy,hyx⟩ := mem_iUnion₂.mp (htcov hx)
    have hyK := htK hy
    have hyI := htfin.mem_toFinset.mpr hy
    have he : U y = f y := (hfix y (hKD hyK)).trans (hWI y hyI).1
    have h1 := hU.dist_le_mul x y
    have h2 := hf.dist_le_mul x hx y hyK
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,he] at h1
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm] at h2
    have ht := norm_sub_le (U x-f y) (f x-f y)
    rw [sub_sub_sub_cancel_right] at ht
    rw [mem_ball,dist_eq_norm] at hyx
    linarith
  · intro c hc x hx y hy
    rw [hfix x (hCsub c hc hx),hfix y (hCsub c hc hy)]
    exact hCiso c hc x hx y hy

end PL
