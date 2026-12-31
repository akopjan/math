module

public import BiLipschitzExtension.Geometry.Moving

@[expose] public section
noncomputable section
open Set ContractingWith
open scoped NNReal
namespace BiLipschitzExtension

/-- Quantitative inverse on a ball for a small Lipschitz perturbation of a
linear equivalence. The same hypotheses give both distance inequalities. -/
theorem inverseBall_of_remainder {n : ℕ} (A : E n ≃L[ℝ] E n) (P : E n → E n)
    (r M J : ℝ) (hr : 0 < r) (hM : 1 ≤ M) (hJ : 1 ≤ J)
    (hA : ‖(A : E n →L[ℝ] E n)‖ ≤ J) (hInv : ‖(A.symm : E n →L[ℝ] E n)‖ ≤ M)
    (hrem : ∀ x ∈ Metric.closedBall 0 r, ∀ y ∈ Metric.closedBall 0 r,
      ‖P x-P y-A (x-y)‖ ≤ ‖x-y‖/(2*M)) :
    BL (max (2*M) (J+1)) (Metric.closedBall 0 r) P ∧
      Metric.closedBall (P 0) (r/(2*M)) ⊆ P '' Metric.closedBall 0 r := by
  have hMp : 0 < M := by linarith
  have hM2p : 0 < 2*M := by positivity
  have hLOW : ∀ v, ‖v‖ ≤ M*‖A v‖ := by
    intro v
    have h := (A.symm : E n →L[ℝ] E n).le_opNorm (A v)
    simp only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right hInv (norm_nonneg _))
  have hUP : ∀ v, ‖A v‖ ≤ J*‖v‖ :=
    fun v => ((A : E n →L[ℝ] E n).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  refine ⟨?_,?_⟩
  · intro x hx y hy
    rw [Pair,dist_eq_norm,dist_eq_norm]
    have hh := hrem x hx y hy
    have hT := norm_sub_le (P x-P y) (P x-P y-A (x-y))
    rw [sub_sub_cancel] at hT
    have he : 1/(2*M) ≤ 1 := (div_le_iff₀ hM2p).mpr (by linarith)
    have hT' := norm_add_le (P x-P y-A (x-y)) (A (x-y))
    rw [sub_add_cancel] at hT'
    constructor
    · have hh' : M*(‖x-y‖/(2*M)) = ‖x-y‖/2 := by field_simp
      have h := mul_le_mul_of_nonneg_left (hT.trans (add_le_add le_rfl hh)) hMp.le
      rw [mul_add,hh'] at h
      exact (show ‖x-y‖ ≤ 2*M*‖P x-P y‖ by linarith [hLOW (x-y)]).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · have h : ‖x-y‖/(2*M) ≤ ‖x-y‖ := by
        rw [div_eq_mul_one_div]
        exact mul_le_of_le_one_right (norm_nonneg _) he
      exact (show ‖P x-P y‖ ≤ (J+1)*‖x-y‖ by nlinarith [hT',h,hUP (x-y)]).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · intro y hy
    let K := Metric.closedBall (0:E n) r
    have h0 : (0:E n) ∈ K := Metric.mem_closedBall.mpr (by simp [hr.le])
    let F := fun x => A.symm (y-P 0-(P x-P 0-A x))
    have hcon : ∀ x ∈ K, ∀ z ∈ K, dist (F x) (F z) ≤ dist x z / 2 := by
      intro x hx z hz
      rw [dist_eq_norm,dist_eq_norm]
      have hmap : F x-F z = A.symm (-(P x-P z - A (x-z))) := by
        unfold F
        rw [← A.symm.map_sub,A.map_sub]
        congr 1
        abel
      rw [hmap]
      have hnorm := (A.symm : E n →L[ℝ] E n).le_opNorm (-(P x-P z-A (x-z)))
      rw [norm_neg] at hnorm
      calc
        _ ≤ M * ‖P x-P z-A (x-z)‖ := hnorm.trans
          (mul_le_mul_of_nonneg_right hInv (norm_nonneg _))
        _ ≤ M*(‖x-z‖/(2*M)) := mul_le_mul_of_nonneg_left (hrem x hx z hz) hMp.le
        _ = _ := by field_simp
    have hy' : dist (F 0) 0 ≤ r/2 := by
      have he : F 0 = A.symm (y-P 0) := by simp [F]
      rw [he,dist_zero_right]
      have h := (A.symm : E n →L[ℝ] E n).le_opNorm (y-P 0)
      have hh : ‖y-P 0‖ ≤ r/(2*M) := Metric.mem_closedBall.mp hy
      calc
        _ ≤ M * ‖y-P 0‖ := h.trans (mul_le_mul_of_nonneg_right hInv (norm_nonneg _))
        _ ≤ M*(r/(2*M)) := mul_le_mul_of_nonneg_left hh hMp.le
        _ = _ := by field_simp
    have hF : MapsTo F K K := by
      intro x hx
      have h := dist_triangle (F x) (F 0) 0
      have h' := hcon x hx 0 h0
      exact Metric.mem_closedBall.mpr (by linarith [Metric.mem_closedBall.mp hx])
    let FF : K → K := fun x => ⟨F x.val,hF x.property⟩
    have hFF : ContractingWith (1/2 : ℝ≥0) FF := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
      intro x z
      change dist (F x.val) (F z.val) ≤ _ * dist x.val z.val
      simpa [div_eq_mul_inv,mul_comm] using hcon _ x.property _ z.property
    have : Nonempty K := ⟨⟨0,h0⟩⟩
    haveI : CompleteSpace K := (Metric.isClosed_closedBall : IsClosed K).isComplete.completeSpace_coe
    let z := fixedPoint FF hFF
    refine ⟨z.val,z.property,?_⟩
    have h := congrArg Subtype.val hFF.fixedPoint_isFixedPt.eq
    change A.symm (y-P 0-(P z.val-P 0-A z.val)) = z.val at h
    have he := congrArg A h
    rw [A.apply_symm_apply] at he
    rw [show y-P 0-(P z.val-P 0-A z.val) = (y-P z.val)+A z.val by abel] at he
    have he' : (y-P z.val)+A z.val = 0 + A z.val := he.trans (zero_add _).symm
    exact (sub_eq_zero.mp (add_right_cancel he')).symm

end BiLipschitzExtension
end
