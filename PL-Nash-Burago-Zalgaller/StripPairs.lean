module

public import StripParams

@[expose] public section

/-! Strict shortness of the blended strip map on pairs of points (§9). At both points
the jump between the two parts of the map is small, as is the case at admissible
points. The strict gain of the mollified part is of the second order in the change of
the height, and so is the loss of the interpolation. -/

noncomputable section
open Set Metric Topology Filter MeasureTheory
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL

theorem pair_scalar {D x a c om ε K B : ℝ} (hD : 0 < D) (hx1 : |x| ≤ D) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (hom : 0 < om) (hom1 : om ≤ 1/2) (hε : 0 < ε) (hε1 : ε ≤ 1/2)
    (hK : 0 ≤ K) (h1 : 8*K^2*ε^8 ≤ 1-c) (h2 : 8*K*ε^5 < 1-c) (hB0 : 0 ≤ B)
    (hB : B^2 ≤ D^2-ε^2/2*x^2) :
    (1-a^2)*((1-om)*B)+a^2*(c*D)+2*a*K*ε^5*|x| < D := by
  set u := |x| with hu
  have hu0 : 0 ≤ u := abs_nonneg x
  have hB' : B^2 ≤ D^2-ε^2/2*u^2 := by rw [hu,sq_abs]; exact hB
  set y := ε^2*u^2/(4*D) with hy
  have hy0 : 0 ≤ y := by positivity
  have hyD : y*(4*D) = ε^2*u^2 := by rw [hy]; field_simp
  have hε2 : ε^2 ≤ 1/4 := by nlinarith
  have hu2 : u^2 ≤ D^2 := pow_le_pow_left₀ hu0 hx1 2
  have hy1 : y ≤ D/2 := by
    have : y*(4*D) ≤ D/2*(4*D) := by
      rw [hyD]; nlinarith [mul_le_mul hε2 hu2 (sq_nonneg u) (by norm_num)]
    exact le_of_mul_le_mul_right this (by positivity)
  have hBy : B ≤ D-y := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    nlinarith [sq_nonneg y]
  have hB2 : (1-om)*B ≤ D-y-om*D/2 := by
    have e1 := mul_le_mul_of_nonneg_left hBy (by linarith : 0 ≤ 1-om)
    have e2 : om*(D/2) ≤ om*(D-y) := mul_le_mul_of_nonneg_left (by linarith) hom.le
    nlinarith
  have ha2 : a^2 ≤ 1 := pow_le_one₀ ha0 ha1
  have e1 := mul_le_mul_of_nonneg_left hB2 (by linarith : 0 ≤ 1-a^2)
  rcases le_or_gt (a^2) (1/2) with h | h
  · have e2 : (1-a^2)*(D-y-om*D/2) ≤ (1-a^2)*D-y/2-om*D/4 := by
      have q1 : 0 ≤ (1/2-a^2)*y := mul_nonneg (by linarith) hy0
      have q2 : 0 ≤ (1/2-a^2)*(om*D/2) := mul_nonneg (by linarith) (by positivity)
      nlinarith
    have e3 : 2*a*K*ε^5*u ≤ a^2*(8*K^2*ε^8)*D+y/2 := by
      have q : 0 ≤ (8*D*(a*K*ε^4)-ε*u)^2 := sq_nonneg _
      have q1 : (a^2*(8*K^2*ε^8)*D+y/2-2*a*K*ε^5*u)*(8*D) = (8*D*(a*K*ε^4)-ε*u)^2 := by
        have : y/2*(8*D) = ε^2*u^2 := by linarith
        linear_combination this
      by_contra hcon
      push_neg at hcon
      have := mul_neg_of_neg_of_pos (sub_neg.mpr hcon) (by positivity : 0 < 8*D)
      linarith
    have e4 : a^2*(8*K^2*ε^8)*D ≤ a^2*(1-c)*D :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (sq_nonneg a)) hD.le
    have e5 : 0 < om*D/4 := by positivity
    linarith
  · have e2 : (1-a^2)*(D-y-om*D/2) ≤ (1-a^2)*D :=
      mul_le_mul_of_nonneg_left (by have : 0 ≤ om*D/2 := by positivity
                                    linarith) (by linarith)
    have hc : 0 < 1-c := lt_of_le_of_lt (by positivity) h2
    have e3 : 2*a*K*ε^5*u ≤ 2*(K*ε^5)*D := by
      have q1 : a*(K*ε^5) ≤ 1*(K*ε^5) := mul_le_mul_of_nonneg_right ha1 (by positivity)
      have q2 : (a*(K*ε^5))*u ≤ (1*(K*ε^5))*D := mul_le_mul q1 hx1 hu0 (by positivity)
      linarith
    have e4 : 2*(K*ε^5)*D < (1-c)/4*D := mul_lt_mul_of_pos_right (by linarith) hD
    have e5 : (1/2)*((1-c)*D) ≤ a^2*((1-c)*D) := mul_le_mul_of_nonneg_right h.le (by positivity)
    have e6 : 0 < (1-c)*D := by positivity
    linarith

theorem cutUp_lip (s t : ℝ) : |cutUp s-cutUp t| ≤ cutC*|s-t| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := cutUp) (s := univ) (C := cutC)
    (x := t) (y := s) (fun x _ => (cutUp_smooth.differentiable (by simp)).differentiableAt)
    (fun x _ => cutUp_deriv x) convex_univ (mem_univ _) (mem_univ _)
  simpa [Real.norm_eq_abs] using h

/-- Averages of short maps, with the change of the radius. -/
theorem Kernel.blend_short {n N : ℕ} (k : Kernel n) {P U : PL.𝔼 n → PL.𝔼 N} (hP : LipschitzWith 1 P)
    (hU : LipschitzWith 1 U) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (Y Y' : PL.𝔼 n) (μ μ' : ℝ) :
    ‖k.blend P U β Y μ-k.blend P U β Y' μ'‖ ≤ Real.sqrt (‖Y-Y'‖^2+(μ-μ')^2) := by
  have h2 := Real.le_sqrt_of_sq_le (k.avg_short hP Y Y' μ μ')
  have h3 := Real.le_sqrt_of_sq_le (k.avg_short hU Y Y' μ μ')
  have h4 : k.blend P U β Y μ-k.blend P U β Y' μ' =
      (1-β) • (k.avg P Y μ-k.avg P Y' μ')+β • (k.avg U Y μ-k.avg U Y' μ') := by
    unfold Kernel.blend; module
  rw [h4]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg h0,Real.norm_of_nonneg (sub_nonneg.mpr h1)]
  have e1 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h1)
  have e2 := mul_le_mul_of_nonneg_left h3 h0
  linarith

namespace mkStep
variable {n N : ℕ} {ν : PL.𝔼 n} {hν : ‖ν‖ = 1} {ε R : ℝ} {hε : 0 < ε} {hε1 : ε ≤ 1/2} {hR : 0 < R}
  {hR1 : R ≤ 1/2}
local notation "𝒮" => mkStep ν hν ε R hε hε1 hR hR1

/-- The contraction of the centre is a small perturbation of the identity. -/
theorem ctr_lip {W W' : PL.𝔼 n} (hW : R ≤ 2*⟪ν,W⟫) (hW' : R ≤ 2*⟪ν,W'⟫) :
    ‖(𝒮).ctr W-(𝒮).ctr W'‖ ≤ (1+5*cutC*ε^2)*‖W-W'‖ := by
  let H : Set (PL.𝔼 n) := {Y | R/2 ≤ ⟪ν,Y⟫}
  have hH : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    change R/2 ≤ ⟪ν,a • x+b • y⟫
    rw [inner_add_right,inner_smul_right,inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left (show R/2 ≤ ⟪ν,x⟫ from hx) ha
    have h2 := mul_le_mul_of_nonneg_left (show R/2 ≤ ⟪ν,y⟫ from hy) hb
    have h3 : a*(R/2)+b*(R/2) = R/2 := by rw [← add_mul,hab,one_mul]
    linarith
  have h := hH.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (C := 5*cutC*ε^2)
    (f := fun Y => (𝒮).ctr Y-Y) (f' := fun Y => (𝒮).dctr Y-ContinuousLinearMap.id ℝ _)
    (fun Y _ => (((𝒮).hasFDerivAt_ctr Y).sub (hasFDerivAt_id Y)).hasFDerivWithinAt)
    (fun Y hY => by
      have hY' : R/2 ≤ ⟪ν,Y⟫ := hY
      refine ContinuousLinearMap.opNorm_le_bound _ (by have := cutC_ge; positivity) fun z => ?_
      exact dctr_sub (hν := hν) (hε := hε) (hε1 := hε1) (hR := hR) (hR1 := hR1)
        (show 0 < ⟪ν,Y⟫ by linarith) (show R ≤ 2*⟪ν,Y⟫ by linarith) z)
    (show W' ∈ H by change R/2 ≤ _; linarith) (show W ∈ H by change R/2 ≤ _; linarith)
  have h1 : (𝒮).ctr W-(𝒮).ctr W' = ((𝒮).ctr W-W-((𝒮).ctr W'-W'))+(W-W') := by abel
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  linarith

theorem ctr_low {W : PL.𝔼 n} (h : ⟪ν,W⟫ ≤ 2*ε^8) : (𝒮).ctr W = W+(ε^2*(R-⟪ν,W⟫)) • ν := by
  change W+((𝒮).σ ⟪ν,W⟫*(R-⟪ν,W⟫)) • ν = _
  rw [σ_low h]

/-- Shortness of the mollified part, with a gain in the height. -/
theorem core_pair (k : Kernel n) {P U : PL.𝔼 n → PL.𝔼 N} (hP : LipschitzWith 1 P)
    (hU : LipschitzWith 1 U) {W W' : PL.𝔼 n} (h : ⟪ν,W⟫ ≤ 2*ε^8) (h' : ⟪ν,W'⟫ ≤ 2*ε^8) :
    ∃ B : ℝ, 0 ≤ B ∧ B^2 ≤ ‖W-W'‖^2-ε^2/2*⟪ν,W-W'⟫^2 ∧
      ‖(𝒮).core k P U W-(𝒮).core k P U W'‖ ≤ (1-R^3)*B := by
  set x := ⟪ν,W-W'⟫ with hx
  have hxe : ⟪ν,W⟫-⟪ν,W'⟫ = x := by rw [hx,inner_sub_right]
  have h1 : (𝒮).ctr W-(𝒮).ctr W' = (W-W')-(ε^2*x) • ν := by
    rw [ctr_low h,ctr_low h',← hxe]; module
  have h2 : ‖(𝒮).ctr W-(𝒮).ctr W'‖^2 = ‖W-W'‖^2-2*ε^2*x^2+ε^4*x^2 := by
    rw [h1,norm_sub_sq_real,inner_smul_right,real_inner_comm,← hx,norm_smul,hν,mul_one,
      Real.norm_eq_abs,sq_abs]
    ring
  refine ⟨Real.sqrt (‖(𝒮).ctr W-(𝒮).ctr W'‖^2+(ε^6*⟪ν,W⟫-ε^6*⟪ν,W'⟫)^2),Real.sqrt_nonneg _,?_,?_⟩
  · rw [Real.sq_sqrt (by positivity),h2,← mul_sub,hxe]
    have e1 : ε^2 ≤ 1/4 := by nlinarith
    have e2 : ε^4 ≤ ε^2/4 := by nlinarith [sq_nonneg ε]
    have e3 : ε^12 ≤ ε^2/4 := by
      have : ε^12 ≤ ε^4 := pow_le_pow_of_le_one hε.le (by linarith) (by norm_num)
      linarith
    have e4 : 0 ≤ x^2 := sq_nonneg x
    have e5 := mul_le_mul_of_nonneg_right e2 e4
    have e6 := mul_le_mul_of_nonneg_right e3 e4
    have e7 : (ε^6*x)^2 = ε^12*x^2 := by ring
    rw [e7]
    have e8 : 0 ≤ ε^2*x^2 := by positivity
    linarith
  · have hom : R^3 ≤ 1 := pow_le_one₀ hR.le (by linarith)
    change ‖(1-R^3) • _-(1-R^3) • _‖ ≤ _
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left (k.blend_short hP hU (sq_nonneg ε)
      (pow_le_one₀ hε.le (by linarith)) _ _ _ _) (by linarith)

set_option maxHeartbeats 1000000 in
/-- Strict shortness on pairs, when the first point has the larger weight. -/
private theorem pair_strict_aux (k : Kernel n) {P U G : PL.𝔼 n → PL.𝔼 N} (hP : LipschitzWith 1 P)
    (hU : LipschitzWith 1 U) {c C₁ : ℝ} (hc0 : 0 ≤ c) (hC₁ : 0 ≤ C₁)
    (s1 : 8*(cutC*C₁)^2*ε^8 ≤ 1-c) (s2 : 8*(cutC*C₁)*ε^5 < 1-c)
    (s3 : c*(1+5*cutC*ε^2)+2*(cutC*C₁)*ε^5 < 1) {W W' : PL.𝔼 n}
    (hW : R ≤ 2*⟪ν,W⟫) (hW' : R ≤ 2*⟪ν,W'⟫)
    (hG : ‖G ((𝒮).ctr W)-G ((𝒮).ctr W')‖ ≤ c*‖(𝒮).ctr W-(𝒮).ctr W'‖)
    (hj' : ⟪ν,W'⟫ ≤ 2*ε^8 → ‖G ((𝒮).ctr W')-(𝒮).core k P U W'‖ ≤ C₁*ε^13) (hne : W ≠ W')
    (hle : ⟪ν,W'⟫ ≤ ⟪ν,W⟫) :
    ‖(𝒮).map k P U G W-(𝒮).map k P U G W'‖ < ‖W-W'‖ := by
  have hD : 0 < ‖W-W'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hC := cutC_ge
  set K := cutC*C₁ with hK
  have hK0 : 0 ≤ K := by positivity
  set x := ⟪ν,W-W'⟫ with hx
  have hxe : ⟪ν,W⟫-⟪ν,W'⟫ = x := by rw [hx,inner_sub_right]
  have hx0 : 0 ≤ x := by linarith
  have hxD : |x| ≤ ‖W-W'‖ := by
    have := abs_real_inner_le_norm ν (W-W')
    rwa [hν,one_mul] at this
  have hε8 : 0 < ε^8 := by positivity
  set g := G ((𝒮).ctr W) with hg
  set g' := G ((𝒮).ctr W') with hg'
  set a := cutUp (⟪ν,W⟫/ε^8) with ha
  set a' := cutUp (⟪ν,W'⟫/ε^8) with ha'
  have ha0 : 0 ≤ a := cutUp_nonneg _
  have ha1 : a ≤ 1 := cutUp_le _
  have ha0' : 0 ≤ a' := cutUp_nonneg _
  have haa : a' ≤ a := by
    refine Real.smoothTransition.monotone ?_
    have := (div_le_div_iff_of_pos_right hε8).mpr hle
    linarith
  have hda : a-a' ≤ cutC*(|x|/ε^8) := by
    have h := cutUp_lip (⟪ν,W⟫/ε^8) (⟪ν,W'⟫/ε^8)
    rw [← sub_div,hxe,abs_div,abs_of_pos hε8] at h
    exact (le_abs_self _).trans h
  have hm : (𝒮).map k P U G W = (1-a^2) • (𝒮).core k P U W+a^2 • g := rfl
  have hm' : (𝒮).map k P U G W' = (1-a'^2) • (𝒮).core k P U W'+a'^2 • g' := rfl
  -- the interpolation error
  have hjump : (a^2-a'^2)*‖g'-(𝒮).core k P U W'‖ ≤ 2*a*K*ε^5*|x| := by
    rcases le_or_gt ⟪ν,W'⟫ (2*ε^8) with h | h
    · have e1 := hj' h
      have e2 : a^2-a'^2 ≤ 2*a*(cutC*(|x|/ε^8)) := by
        have q1 : a^2-a'^2 = (a+a')*(a-a') := by ring
        rw [q1]
        exact mul_le_mul (by linarith) hda (by linarith) (by linarith)
      calc _ ≤ 2*a*(cutC*(|x|/ε^8))*(C₁*ε^13) :=
            mul_le_mul e2 e1 (norm_nonneg _) (by positivity)
        _ = _ := by rw [hK]; field_simp
    · have e1 : a' = 1 := cutUp_one (by rw [le_div_iff₀ hε8]; exact h.le)
      have e2 : a = 1 := le_antisymm ha1 (e1 ▸ haa)
      rw [e1,e2]; simp only [sub_self,zero_mul]; positivity
  have hdecomp : (𝒮).map k P U G W-(𝒮).map k P U G W' =
      (1-a^2) • ((𝒮).core k P U W-(𝒮).core k P U W')+a^2 • (g-g')+
        (a^2-a'^2) • (g'-(𝒮).core k P U W') := by rw [hm,hm']; module
  have ha2 : a^2 ≤ 1 := pow_le_one₀ ha0 ha1
  have ha3 : a'^2 ≤ a^2 := pow_le_pow_left₀ ha0' haa 2
  have hsum : ‖(𝒮).map k P U G W-(𝒮).map k P U G W'‖ ≤
      (1-a^2)*‖(𝒮).core k P U W-(𝒮).core k P U W'‖+a^2*‖g-g'‖+2*a*K*ε^5*|x| := by
    rw [hdecomp]
    refine (norm_add₃_le).trans ?_
    rw [norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (sq_nonneg a),Real.norm_of_nonneg (by linarith)]
    linarith
  refine hsum.trans_lt ?_
  rcases le_or_gt ⟪ν,W⟫ (2*ε^8) with h | h
  · obtain ⟨B,hB0,hB,hcore⟩ := core_pair (hν := hν) (hε := hε) (hε1 := hε1) (hR := hR) (hR1 := hR1)
      k hP hU h (hle.trans h)
    have hctr : ‖(𝒮).ctr W-(𝒮).ctr W'‖ ≤ ‖W-W'‖ := by
      have h1 : (𝒮).ctr W-(𝒮).ctr W' = (W-W')-(ε^2*x) • ν := by
        rw [ctr_low h,ctr_low (hle.trans h),← hxe]; module
      refine le_of_sq_le_sq ?_ hD.le
      rw [h1,norm_sub_sq_real,inner_smul_right,real_inner_comm,← hx,norm_smul,hν,mul_one,
        Real.norm_eq_abs,sq_abs]
      have e1 : ε^2 ≤ 1 := pow_le_one₀ hε.le (by linarith)
      have e2 : 0 ≤ ε^2*x^2*(2-ε^2) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    have hgg : ‖g-g'‖ ≤ c*‖W-W'‖ := hG.trans (mul_le_mul_of_nonneg_left hctr hc0)
    have hR3 : 0 < R^3 := by positivity
    have hR4 : R^3 ≤ 1/2 := by
      have : R^3 ≤ R := by
        calc R^3 ≤ R^1 := pow_le_pow_of_le_one hR.le (by linarith) (by norm_num)
          _ = R := pow_one R
      linarith
    refine lt_of_le_of_lt ?_ (pair_scalar (a := a) (c := c) (om := R^3) (ε := ε) (K := K) (B := B) hD hxD
      ha0 ha1 hR3 hR4 hε hε1 hK0 s1 s2 hB0 hB)
    have e1 := mul_le_mul_of_nonneg_left hcore (by linarith : 0 ≤ 1-a^2)
    have e2 := mul_le_mul_of_nonneg_left hgg (sq_nonneg a)
    linarith
  · have e1 : a = 1 := cutUp_one (by rw [le_div_iff₀ hε8]; exact h.le)
    rw [e1]
    have hctr := ctr_lip (hν := hν) (hε := hε) (hε1 := hε1) (hR := hR) (hR1 := hR1) hW hW'
    have hgg : ‖g-g'‖ ≤ c*((1+5*cutC*ε^2)*‖W-W'‖) := hG.trans (mul_le_mul_of_nonneg_left hctr hc0)
    have e2 : 2*1*K*ε^5*|x| ≤ 2*K*ε^5*‖W-W'‖ := by
      have : 0 ≤ 2*K*ε^5 := by positivity
      have := mul_le_mul_of_nonneg_left hxD this
      linarith
    have e3 := mul_lt_mul_of_pos_right s3 hD
    have e4 : (1-(1:ℝ)^2)*‖(𝒮).core k P U W-(𝒮).core k P U W'‖ = 0 := by ring
    rw [e4]
    linarith

/-- Strict shortness on pairs of points at which the jump is small. -/
theorem pair_strict (k : Kernel n) {P U G : PL.𝔼 n → PL.𝔼 N} (hP : LipschitzWith 1 P)
    (hU : LipschitzWith 1 U) {c C₁ : ℝ} (hc0 : 0 ≤ c) (hC₁ : 0 ≤ C₁)
    (s1 : 8*(cutC*C₁)^2*ε^8 ≤ 1-c) (s2 : 8*(cutC*C₁)*ε^5 < 1-c)
    (s3 : c*(1+5*cutC*ε^2)+2*(cutC*C₁)*ε^5 < 1) {W W' : PL.𝔼 n}
    (hW : R ≤ 2*⟪ν,W⟫) (hW' : R ≤ 2*⟪ν,W'⟫)
    (hG : ‖G ((𝒮).ctr W)-G ((𝒮).ctr W')‖ ≤ c*‖(𝒮).ctr W-(𝒮).ctr W'‖)
    (hj : ⟪ν,W⟫ ≤ 2*ε^8 → ‖G ((𝒮).ctr W)-(𝒮).core k P U W‖ ≤ C₁*ε^13)
    (hj' : ⟪ν,W'⟫ ≤ 2*ε^8 → ‖G ((𝒮).ctr W')-(𝒮).core k P U W'‖ ≤ C₁*ε^13) (hne : W ≠ W') :
    ‖(𝒮).map k P U G W-(𝒮).map k P U G W'‖ < ‖W-W'‖ := by
  rcases le_total ⟪ν,W'⟫ ⟪ν,W⟫ with h | h
  · exact pair_strict_aux k hP hU hc0 hC₁ s1 s2 s3 hW hW' hG hj' hne h
  · rw [norm_sub_rev,norm_sub_rev W]
    refine pair_strict_aux k hP hU hc0 hC₁ s1 s2 s3 hW' hW ?_ hj hne.symm h
    rwa [norm_sub_rev,norm_sub_rev ((𝒮).ctr W')]

end mkStep
end PL
