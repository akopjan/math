module

public import BiLipschitzExtension.Charts.Scaled
public import BiLipschitzExtension.Charts.Inverse

@[expose] public section
noncomputable section
open Set
namespace BiLipschitzExtension

/-- A uniform scaled second derivative controls the first derivative on
a radius half-height ball. -/
theorem scaled_fderiv_variation {m : ℕ} (P : E (m+1) → E (m+1)) (hP : scaled P)
    (B : ℝ) (_hB : 0 ≤ B) (hb : ∀ u ∈ half m, height u ^ 2 * ‖iteratedFDeriv ℝ 2 P u‖ ≤ B)
    (u : E (m+1)) (hu : u ∈ half m)
    (x y : E (m+1)) (hx : x ∈ Metric.closedBall u (height u/2))
    (hy : y ∈ Metric.closedBall u (height u/2)) :
    ‖fderiv ℝ P x - fderiv ℝ P y‖ ≤ 4*B/(height u)^2 * ‖x-y‖ := by
  let S := Metric.closedBall u (height u/2)
  have ht : 0 < height u := hu
  have hlow : ∀ z ∈ S, height u / 2 ≤ height z := by
    intro z hz
    have hz' : dist z u ≤ height u/2 := Metric.mem_closedBall.mp hz
    have hg := (height_dist u z).trans (by simpa only [dist_comm u z] using hz')
    linarith [le_abs_self (height u-height z)]
  have hsub : S ⊆ half m := fun z hz => (half_pos ht).trans_le (hlow _ hz)
  have h2 : ContDiffOn ℝ 1 (fderiv ℝ P) (half m) :=
    (hP.1 2).fderiv_of_isOpen (isOpen_half m) (by norm_num)
  have hdiff (z : E (m+1)) (hz : z ∈ S) : DifferentiableAt ℝ (fderiv ℝ P) z :=
    (h2.contDiffAt ((isOpen_half m).mem_nhds (hsub hz))).differentiableAt (by norm_num)
  have hnorm (z : E (m+1)) (hz : z ∈ S) :
      ‖fderiv ℝ (fderiv ℝ P) z‖ ≤ 4*B/height u^2 := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    have hden := sq_pos_of_pos ht
    apply (le_div_iff₀ hden).mpr
    have hZ := hb z (hsub hz)
    have hsq : height u^2 ≤ 4 * height z ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (hlow z hz)) (by
        have h := hlow z hz
        linarith : 0 ≤ height z + height u/2)]
    have hmul := mul_le_mul_of_nonneg_right hsq (norm_nonneg (iteratedFDeriv ℝ 2 P z))
    nlinarith only [hmul,hZ]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hnorm (convex_closedBall ..) hy hx

/-- A regular field on the dyadic collar supplies the uniform charts used
by the lift. The derivative estimate is in units of the height. -/
theorem charts_of_regular (m : ℕ) (F : Fields m) (c b₀ : ℝ)
    (hc : 0 < c) (hc' : c < 1/8) (hb₀ : 0 < b₀)
    (heq : EqOn F.P invBall (Metric.ball (pole m) b₀))
    (hP : ∀ u ∈ half m, ‖F.P u‖ < 3/4) (hreg : halo m c ⊆ regular F) :
    Charts m := by
  obtain ⟨B,hB,hBound⟩ := scaled_bound F.pBound 2
  obtain ⟨μ,hμ,hLower⟩ := F.lower
  let M := max 1 μ⁻¹
  have hM : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  let b := min b₀ (min (1/8) (1/(8*M*B)))
  have hb : 0 < b := lt_min hb₀ (lt_min (by norm_num) (by positivity))
  have hb1 : b ≤ 1/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hb2 : b ≤ 1/(8*M*B) := (min_le_right _ _).trans (min_le_right _ _)
  let L := max (2*M) (B+1)
  have hL0 : 0 < L := (by positivity : 0 < 2*M).trans_le (le_max_left _ _)
  have hL : 1 ≤ L := (by linarith : 1 ≤ 2*M).trans (le_max_left _ _)
  refine ⟨F.P,c,b,L,hc,hc',hb,by linarith,hL,heq.mono (Metric.ball_subset_ball (min_le_left _ _)),hP,?_⟩
  intro u hu
  obtain ⟨hu',hA⟩ := interior_subset (hreg hu)
  have ht : 0 < height u := hu'
  let A₀ := jac F u
  have hlow (v : E (m+1)) : μ*‖v‖ ≤ ‖A₀ v‖ := by
    rw [show A₀ = F.A u from hA]
    exact hLower _ hu' v
  have hinj : Function.Injective A₀.toLinearMap := by
    intro x y he
    have hz : A₀ (x-y) = 0 := by
      change A₀ x = A₀ y at he
      rw [map_sub,he,sub_self]
    have hm := hlow (x-y)
    rw [hz,norm_zero] at hm
    by_contra! hne
    exact (not_le_of_gt (mul_pos hμ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))) hm
  let A := (LinearEquiv.ofInjectiveEndo A₀.toLinearMap hinj).toContinuousLinearEquiv
  have he : (A : E (m+1) →L[ℝ] E (m+1)) = A₀ := by rfl
  have hAupper : ‖(A : E (m+1) →L[ℝ] E (m+1))‖ ≤ B := by
    have hB' := hBound 1 (by norm_num) u hu'
    rw [norm_iteratedFDeriv_one,pow_one] at hB'
    rw [he]
    change ‖height u • fderiv ℝ F.P u‖ ≤ B
    simpa [norm_smul,Real.norm_eq_abs,abs_of_pos ht] using hB'
  have hAinv : ‖(A.symm : E (m+1) →L[ℝ] E (m+1))‖ ≤ M := by
    apply ContinuousLinearMap.opNorm_le_bound _ hM0.le
    intro y
    have h := hlow (A.symm y)
    rw [← he,ContinuousLinearEquiv.coe_coe,A.apply_symm_apply] at h
    have hh : ‖A.symm y‖ ≤ μ⁻¹ * ‖y‖ := by
      rw [inv_mul_eq_div,le_div_iff₀ hμ,mul_comm]
      exact h
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  let P := fun x : E (m+1) => F.P (u+height u • x)
  let S := Metric.closedBall (0 : E (m+1)) b
  have hdiff (x : E (m+1)) (hx : x ∈ S) :
      HasFDerivAt P (height u • fderiv ℝ F.P (u+height u • x)) x := by
    have hx' : ‖x‖ ≤ b := by simpa [S,Metric.mem_closedBall,dist_zero_right] using hx
    have huX : u+height u • x ∈ half m := by
      change 0 < height (u+height u • x)
      have hbound := PiLp.norm_apply_le (p:=2) x (Fin.last m)
      have hxlow : -b ≤ height x := by
        change |height x| ≤ ‖x‖ at hbound
        linarith [neg_abs_le (height x)]
      change 0 < height u + height u * height x
      nlinarith [mul_nonneg ht.le (show 0 ≤ height x + b by linarith)]
    have hf := ((F.pBound.1 1).contDiffAt ((isOpen_half m).mem_nhds huX)).differentiableAt
      (by norm_num)
    have hlin : HasFDerivAt (fun x : E (m+1) => u+height u • x)
        (height u • ContinuousLinearMap.id ℝ (E (m+1))) x :=
      ((hasFDerivAt_id (𝕜:=ℝ) x).const_smul (height u)).const_add u
    convert hf.hasFDerivAt.comp x hlin using 1
    · rfl
    apply ContinuousLinearMap.ext
    intro v
    simp
  have hrem : ∀ x ∈ S, ∀ y ∈ S, ‖P x-P y-A (x-y)‖ ≤ ‖x-y‖/(2*M) := by
    intro x hx y hy
    let Q := fun x => P x-A x
    have hQ (z : E (m+1)) (hz : z ∈ S) :
        HasFDerivAt Q (height u • (fderiv ℝ F.P (u+height u • z)-fderiv ℝ F.P u)) z := by
      convert (hdiff z hz).sub (A : E (m+1) →L[ℝ] E (m+1)).hasFDerivAt using 1
      · rfl
      rw [smul_sub,he]
      rfl
    have hQB (z : E (m+1)) (hz : z ∈ S) :
        ‖fderiv ℝ Q z‖ ≤ 1/(2*M) := by
      rw [(hQ z hz).fderiv, norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      have hz' : ‖z‖ ≤ b := by simpa [S,Metric.mem_closedBall,dist_zero_right] using hz
      have hx' : u+height u • z ∈ Metric.closedBall u (height u/2) := by
        rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
          Real.norm_eq_abs,abs_of_pos ht]
        exact (mul_le_mul_of_nonneg_left (hz'.trans (show b ≤ 1/2 by linarith)) ht.le).trans_eq (by ring)
      have hzero : u ∈ Metric.closedBall u (height u/2) := Metric.mem_closedBall.mpr (by rw [dist_self]; positivity)
      have hh := scaled_fderiv_variation F.P F.pBound B (by linarith) (hBound 2 le_rfl)
        u hu' _ _ hx' hzero
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hh
      calc
        _ ≤ height u * (4*B/height u^2*(height u*‖z‖)) := mul_le_mul_of_nonneg_left hh ht.le
        _ = 4*B*‖z‖ := by field_simp
        _ ≤ 4*B*b := mul_le_mul_of_nonneg_left hz' (by positivity)
        _ ≤ 1/(2*M) := by
          have hm := mul_le_mul_of_nonneg_left hb2 (show 0 ≤ 4*B by positivity)
          convert hm using 1
          field_simp; norm_num
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hQ z hz).differentiableAt) hQB (convex_closedBall ..) hy hx
    change ‖(P x-A x)-(P y-A y)‖ ≤ _ at h
    rw [show P x-P y-A (x-y) = (P x-A x)-(P y-A y) by rw [map_sub]; abel,
      div_eq_mul_inv, mul_comm]
    simpa [one_div] using h
  obtain ⟨h1,h2⟩ := inverseBall_of_remainder A P b M B hb hM hB hAupper hAinv hrem
  refine ⟨ht,h1,?_⟩
  have hP0 : P 0 = F.P u := by simp [P]
  rw [hP0] at h2
  intro y hy
  apply h2
  exact (Metric.mem_ball.mp hy).le.trans (div_le_div_of_nonneg_left hb.le (by positivity) (le_max_left _ _))

end BiLipschitzExtension
end
