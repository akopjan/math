module

public import StripMixing

@[expose] public section

/-! Averages of random linear isometries (§10, (48)–(50)). -/

noncomputable section
open Set Metric Topology Filter MeasureTheory
open scoped BigOperators RealInnerProductSpace
namespace PL

/-- A random linear isometry on a probability space. -/
structure RandomIsom {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) {n N : ℕ}
    (A : Ω → (PL.𝔼 n →L[ℝ] PL.𝔼 N)) : Prop where
  meas : AEStronglyMeasurable A ℙ
  isom : ∀ᵐ ω ∂ℙ, ∀ v, ‖A ω v‖ = ‖v‖

namespace RandomIsom
variable {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {n N : ℕ}
  {A : Ω → (PL.𝔼 n →L[ℝ] PL.𝔼 N)} (h : RandomIsom ℙ A)

/-- Deficit of the mean. -/
def dev (_ : RandomIsom ℙ A) (v : PL.𝔼 n) : ℝ := ‖v‖^2-‖∫ ω, A ω v ∂ℙ‖^2

include h

theorem integrable_apply (v : PL.𝔼 n) : Integrable (fun ω => A ω v) ℙ :=
  Integrable.of_bound (h.meas.apply_continuousLinearMap v) ‖v‖
    (h.isom.mono fun ω hω => (hω v).le)

theorem mean_add (v w : PL.𝔼 n) : ∫ ω, A ω (v+w) ∂ℙ = (∫ ω, A ω v ∂ℙ)+∫ ω, A ω w ∂ℙ := by
  rw [← integral_add (h.integrable_apply v) (h.integrable_apply w)]
  simp only [map_add]

theorem mean_sub (v w : PL.𝔼 n) : ∫ ω, A ω (v-w) ∂ℙ = (∫ ω, A ω v ∂ℙ)-∫ ω, A ω w ∂ℙ := by
  rw [← integral_sub (h.integrable_apply v) (h.integrable_apply w)]
  simp only [map_sub]

omit [IsProbabilityMeasure ℙ] h in
theorem mean_smul (c : ℝ) (v : PL.𝔼 n) : ∫ ω, A ω (c • v) ∂ℙ = c • ∫ ω, A ω v ∂ℙ := by
  simp only [map_smul,integral_smul]

theorem integrable_sub_sq (v : PL.𝔼 n) (y : PL.𝔼 N) : Integrable (fun ω => ‖A ω v-y‖^2) ℙ := by
  refine Integrable.of_bound (((h.meas.apply_continuousLinearMap v).sub
    aestronglyMeasurable_const).norm.pow 2) ((‖v‖+‖y‖)^2) ?_
  filter_upwards [h.isom] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
  rw [hω v]

/-- Mean square distance to a fixed vector. -/
theorem mean_sq (v : PL.𝔼 n) (y : PL.𝔼 N) :
    ∫ ω, ‖A ω v-y‖^2 ∂ℙ = h.dev v+‖(∫ ω, A ω v ∂ℙ)-y‖^2 := by
  have h1 : ∫ ω, ‖A ω v-y‖^2 ∂ℙ = ∫ ω, ((‖v‖^2+‖y‖^2)-2*⟪y,A ω v⟫) ∂ℙ := by
    refine integral_congr_ae (h.isom.mono fun ω hω => ?_)
    change ‖A ω v-y‖^2 = _
    rw [norm_sub_sq_real,hω v,real_inner_comm]; ring
  have h2 : Integrable (fun ω => 2*⟪y,A ω v⟫) ℙ :=
    (Integrable.const_inner (𝕜 := ℝ) y (h.integrable_apply v)).const_mul 2
  have h3 : ∫ ω, ⟪y,A ω v⟫ ∂ℙ = ⟪y,∫ ω, A ω v ∂ℙ⟫ := integral_inner (h.integrable_apply v) y
  have h4 : ∫ _ω : Ω, (‖v‖^2+‖y‖^2) ∂ℙ = ‖v‖^2+‖y‖^2 := by simp
  rw [h1,integral_sub (integrable_const _) h2,integral_const_mul,h3,h4,dev,norm_sub_sq_real,
    real_inner_comm y]
  ring

theorem dev_nonneg (v : PL.𝔼 n) : 0 ≤ h.dev v := by
  have h1 := h.mean_sq v (∫ ω, A ω v ∂ℙ)
  rw [sub_self,norm_zero] at h1
  have h2 : 0 ≤ ∫ ω, ‖A ω v-∫ ω, A ω v ∂ℙ‖^2 ∂ℙ := integral_nonneg fun _ => sq_nonneg _
  nlinarith

theorem dev_eq (v : PL.𝔼 n) : h.dev v = ∫ ω, ‖A ω v-∫ ω, A ω v ∂ℙ‖^2 ∂ℙ := by
  rw [h.mean_sq,sub_self,norm_zero]; ring

omit [IsProbabilityMeasure ℙ] in
theorem dev_le (v : PL.𝔼 n) : h.dev v ≤ ‖v‖^2 := by
  unfold dev; linarith [sq_nonneg ‖∫ ω, A ω v ∂ℙ‖]

theorem mean_norm_le (v : PL.𝔼 n) : ‖∫ ω, A ω v ∂ℙ‖ ≤ ‖v‖ := by
  have h1 := h.dev_nonneg v
  unfold dev at h1
  exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

theorem dev_add_le (v w : PL.𝔼 n) : h.dev (v+w) ≤ 2*h.dev v+2*h.dev w := by
  have h1 := h.dev_nonneg (v-w)
  unfold dev at h1 ⊢
  rw [h.mean_sub] at h1
  rw [h.mean_add]
  have h2 := parallelogram_law_with_norm ℝ v w
  have h3 := parallelogram_law_with_norm ℝ (∫ ω, A ω v ∂ℙ) (∫ ω, A ω w ∂ℙ)
  nlinarith

/-- Off a small bad set all slopes nearly agree with `y`. -/
theorem slope_of_good (v : PL.𝔼 n) (y : PL.𝔼 N) {B : Set Ω} (hB : MeasurableSet B) {ε e : ℝ}
    (hε : ℙ.real B ≤ ε) (hε1 : ε ≤ 1/4) (he : 0 ≤ e)
    (hg : ∀ᵐ ω ∂ℙ, ω ∉ B → ‖A ω v-y‖ ≤ e) :
    ‖(∫ ω, A ω v ∂ℙ)-y‖ ≤ 2*e+2*Real.sqrt ε*Real.sqrt (h.dev v) := by
  have hε0 : 0 ≤ ε := measureReal_nonneg.trans hε
  have hint : Integrable (fun ω => A ω v-y) ℙ := (h.integrable_apply v).sub (integrable_const _)
  have h1 : (∫ ω, A ω v ∂ℙ)-y = ∫ ω, (A ω v-y) ∂ℙ := by
    rw [integral_sub (h.integrable_apply v) (integrable_const _)]; simp
  have hsq := h.integrable_sub_sq v y
  have h2 : ‖∫ ω, (A ω v-y) ∂ℙ‖ ≤ e+∫ ω in B, ‖A ω v-y‖ ∂ℙ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_add_compl hB hint.norm,add_comm]
    refine add_le_add ?_ le_rfl
    have h3 : ∫ ω in Bᶜ, ‖A ω v-y‖ ∂ℙ ≤ ∫ _ω in Bᶜ, e ∂ℙ := by
      refine setIntegral_mono_on_ae hint.norm.integrableOn (integrable_const _).integrableOn hB.compl ?_
      filter_upwards [hg] with ω hω hB using hω hB
    refine h3.trans ?_
    rw [setIntegral_const,smul_eq_mul]
    have := measureReal_le_one (μ := ℙ) (s := Bᶜ)
    nlinarith
  have h3 : ∫ ω in B, ‖A ω v-y‖ ∂ℙ ≤ Real.sqrt ε*Real.sqrt (h.dev v+‖(∫ ω, A ω v ∂ℙ)-y‖^2) := by
    rw [← Real.sqrt_mul hε0]
    refine Real.le_sqrt_of_sq_le ?_
    have h4 : (∫ ω in B, ‖A ω v-y‖ ∂ℙ)^2 ≤ ℙ.real B*∫ ω in B, ‖A ω v-y‖^2 ∂ℙ := by
      set m := ∫ ω in B, ‖A ω v-y‖ ∂ℙ
      set M := ℙ.real B
      set S := ∫ ω in B, ‖A ω v-y‖^2 ∂ℙ
      have hq (s : ℝ) : 0 ≤ S-2*s*m+s^2*M := by
        have h5 : 0 ≤ ∫ ω in B, (‖A ω v-y‖-s)^2 ∂ℙ := integral_nonneg fun _ => sq_nonneg _
        have h6 : ∫ ω in B, (‖A ω v-y‖-s)^2 ∂ℙ = S-2*s*m+s^2*M := by
          have h7 : (fun ω => (‖A ω v-y‖-s)^2) = fun ω => ‖A ω v-y‖^2-2*s*‖A ω v-y‖+s^2 := by
            ext ω; ring
          have h8 : Integrable (fun ω => ‖A ω v-y‖^2) (ℙ.restrict B) := hsq.restrict
          have h9 : Integrable (fun ω => 2*s*‖A ω v-y‖) (ℙ.restrict B) :=
            hint.norm.restrict.const_mul _
          have h10 : ∫ ω in B, (‖A ω v-y‖^2-2*s*‖A ω v-y‖+s^2) ∂ℙ =
              (∫ ω in B, (‖A ω v-y‖^2-2*s*‖A ω v-y‖) ∂ℙ)+∫ _ω in B, s^2 ∂ℙ :=
            integral_add (h8.sub h9) (integrable_const _)
          have h11 : ∫ ω in B, (‖A ω v-y‖^2-2*s*‖A ω v-y‖) ∂ℙ =
              S-∫ ω in B, 2*s*‖A ω v-y‖ ∂ℙ := integral_sub h8 h9
          rw [h7,h10,h11,integral_const_mul,setIntegral_const,smul_eq_mul]
          ring
        rwa [h6] at h5
      have hM : 0 ≤ M := measureReal_nonneg
      rcases hM.eq_or_lt with h0 | h0
      · have h5 := hq (S+1)
        have h6 := hq (-(S+1))
        have h7 : m = 0 := by
          have hS : 0 ≤ S := integral_nonneg fun _ => sq_nonneg _
          by_contra hne
          have hm : 0 ≤ m := integral_nonneg fun _ => norm_nonneg _
          have hmp : 0 < m := lt_of_le_of_ne hm (Ne.symm hne)
          have h8 := hq ((S+1)/(2*m))
          rw [← h0] at h8
          have h9 : 2*((S+1)/(2*m))*m = S+1 := by field_simp
          nlinarith
        rw [h7,← h0]; norm_num
      · have h5 := hq (m/M)
        have h6 : S-2*(m/M)*m+(m/M)^2*M = S-m^2/M := by field_simp; ring
        rw [h6] at h5
        have h7 : m^2/M ≤ S := by linarith
        rw [div_le_iff₀ h0] at h7
        linarith
    refine h4.trans (mul_le_mul hε ?_ (integral_nonneg fun _ => sq_nonneg _) hε0)
    rw [← h.mean_sq]
    exact setIntegral_le_integral hsq (Eventually.of_forall fun _ => sq_nonneg _)
  rw [← h1] at h2
  refine (eq50_bad_piece_absorb' ‖(∫ ω, A ω v ∂ℙ)-y‖ e (Real.sqrt (h.dev v)) ε (norm_nonneg _) he
    (Real.sqrt_nonneg _) hε0 hε1 ?_)
  rw [Real.sq_sqrt (h.dev_nonneg v)]
  linarith
where
  eq50_bad_piece_absorb' (x a m ε₃ : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hm : 0 ≤ m) (hε0 : 0 ≤ ε₃) (hε1 : ε₃ ≤ 1 / 4)
    (hbound : x ≤ a + Real.sqrt ε₃ * Real.sqrt (m ^ 2 + x ^ 2)) :
    x ≤ 2 * a + 2 * Real.sqrt ε₃ * m := by
    have hsqrt_le : Real.sqrt (m ^ 2 + x ^ 2) ≤ m + x := by
      rw [Real.sqrt_le_iff]
      exact ⟨add_nonneg hm hx, by nlinarith⟩
    have hε_le : Real.sqrt ε₃ ≤ 1 / 2 := by
      rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
    have h1 : x ≤ a + Real.sqrt ε₃ * (m + x) :=
      hbound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)))
    nlinarith

section Cross
variable {Z : Ω → PL.𝔼 n} (hZ : AEStronglyMeasurable Z ℙ) (hZ1 : ∀ᵐ ω ∂ℙ, ‖Z ω‖ ≤ 1)
include hZ hZ1

theorem integrable_cross : Integrable (fun ω => A ω (Z ω)) ℙ := by
  refine Integrable.of_bound
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (h.meas.prodMk hZ)) 1 ?_
  filter_upwards [h.isom,hZ1] with ω h1 h2
  rw [h1]; exact h2

theorem cross_norm_le : ‖∫ ω, A ω (Z ω) ∂ℙ‖ ≤ 1 := by
  have h1 := norm_integral_le_of_norm_le_const (μ := ℙ) (C := 1)
    (f := fun ω => A ω (Z ω)) (by
      filter_upwards [h.isom,hZ1] with ω h1 h2
      rw [h1]; exact h2)
  simpa using h1

/-- The second bound of (48). -/
theorem cross_le (hZ0 : ∫ ω, Z ω ∂ℙ = 0) (w : PL.𝔼 n) :
    |⟪∫ ω, A ω w ∂ℙ,∫ ω, A ω (Z ω) ∂ℙ⟫| ≤ Real.sqrt (h.dev w) := by
  set m := ∫ ω, A ω w ∂ℙ
  have hi := h.integrable_cross hZ hZ1
  have hZi : Integrable Z ℙ := Integrable.of_bound hZ 1 hZ1
  have h1 : ⟪m,∫ ω, A ω (Z ω) ∂ℙ⟫ = -∫ ω, ⟪A ω w-m,A ω (Z ω)⟫ ∂ℙ := by
    have h2 : ∫ ω, ⟪A ω w,A ω (Z ω)⟫ ∂ℙ = 0 := by
      have h3 : ∫ ω, ⟪A ω w,A ω (Z ω)⟫ ∂ℙ = ∫ ω, ⟪w,Z ω⟫ ∂ℙ := by
        refine integral_congr_ae (h.isom.mono fun ω hω => ?_)
        have h4 := norm_add_sq_real (A ω w) (A ω (Z ω))
        have h5 := norm_add_sq_real w (Z ω)
        rw [← map_add,hω,hω,hω] at h4
        change ⟪A ω w,A ω (Z ω)⟫ = ⟪w,Z ω⟫
        linarith
      rw [h3,integral_inner hZi,hZ0,inner_zero_right]
    have h3 : Integrable (fun ω => ⟪A ω w,A ω (Z ω)⟫) ℙ := by
      refine Integrable.of_bound ((h.meas.apply_continuousLinearMap w).inner hi.1) ‖w‖ ?_
      filter_upwards [h.isom,hZ1] with ω h1 h2
      refine (norm_inner_le_norm _ _).trans ?_
      rw [h1,h1]; nlinarith [norm_nonneg w]
    simp only [inner_sub_left]
    rw [integral_sub h3 (hi.const_inner m),h2,integral_inner hi]; ring
  rw [h1,abs_neg]
  refine Real.abs_le_sqrt ?_
  rw [h.dev_eq]
  have hsq := h.integrable_sub_sq w m
  have hin : Integrable (fun ω => ⟪A ω w-m,A ω (Z ω)⟫) ℙ := by
    refine Integrable.of_bound (((h.meas.apply_continuousLinearMap w).sub
      aestronglyMeasurable_const).inner hi.1) (‖w‖+‖m‖) ?_
    filter_upwards [h.isom,hZ1] with ω h1 h2
    refine (norm_inner_le_norm _ _).trans ?_
    rw [h1 (Z ω)]
    have := norm_sub_le (A ω w) m
    rw [h1] at this
    nlinarith [norm_nonneg (A ω w-m),norm_nonneg (Z ω)]
  set a := ∫ ω, ⟪A ω w-m,A ω (Z ω)⟫ ∂ℙ
  have h2 : 2*a*a ≤ (∫ ω, ‖A ω w-m‖^2 ∂ℙ)+a^2 := by
    have h3 : ∫ ω, 2*a*⟪A ω w-m,A ω (Z ω)⟫ ∂ℙ ≤ ∫ ω, (‖A ω w-m‖^2+a^2) ∂ℙ := by
      refine integral_mono_ae (hin.const_mul _) (hsq.add (integrable_const _)) ?_
      filter_upwards [h.isom,hZ1] with ω h1 h2
      have h4 := abs_real_inner_le_norm (A ω w-m) (A ω (Z ω))
      rw [h1 (Z ω)] at h4
      have h5 : |⟪A ω w-m,A ω (Z ω)⟫| ≤ ‖A ω w-m‖ := h4.trans (by nlinarith [norm_nonneg (A ω w-m)])
      have h6 : 2*a*⟪A ω w-m,A ω (Z ω)⟫ ≤ 2*(|a| * ‖A ω w-m‖) := by
        have := le_abs_self (a*⟪A ω w-m,A ω (Z ω)⟫)
        rw [abs_mul] at this
        nlinarith [mul_le_mul_of_nonneg_left h5 (abs_nonneg a)]
      have h7 := sq_nonneg (|a|-‖A ω w-m‖)
      change 2*a*⟪A ω w-m,A ω (Z ω)⟫ ≤ ‖A ω w-m‖^2+a^2
      rw [← sq_abs a]; linarith
    rw [integral_const_mul,integral_add hsq (integrable_const _)] at h3
    simpa using h3
  nlinarith

/-- Deficit of the derivative (49) of a mollified map. `z'` is `z` with the
contracted radial component. -/
theorem blend_defect (hZ0 : ∫ ω, Z ω ∂ℙ = 0) (z z' : PL.𝔼 n) (zr δ b ω₀ : ℝ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hb : b^2 ≤ δ/8) (hω0 : 0 ≤ ω₀) (hω1 : ω₀ ≤ 1/2) (hzr : zr^2 ≤ ‖z‖^2)
    (hz' : ‖z'‖^2 = ‖z‖^2-(2*δ-δ^2)*zr^2) :
    (1/8)*(h.dev z'+δ*zr^2+ω₀*‖z‖^2) ≤
      ‖z‖^2-‖(1-ω₀) • ((∫ ω, A ω z' ∂ℙ)+(b*zr) • ∫ ω, A ω (Z ω) ∂ℙ)‖^2 := by
  set Y := ∫ ω, A ω (Z ω) ∂ℙ
  have hY := h.cross_norm_le hZ hZ1
  have hc := h.cross_le hZ hZ1 hZ0 z'
  have hd := h.dev_nonneg z'
  have hd2 := h.dev_le z'
  have h1 : ‖(∫ ω, A ω z' ∂ℙ)+(b*zr) • Y‖^2 ≤ ‖z‖^2-(1/2)*h.dev z'-(2*δ-δ^2-3*b^2)*zr^2 := by
    rw [norm_add_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inner_smul_right]
    have h2 : ‖∫ ω, A ω z' ∂ℙ‖^2 = ‖z‖^2-(2*δ-δ^2)*zr^2-h.dev z' := by
      rw [← hz']; unfold dev; ring
    rw [h2]
    have h3 : 2*(b*zr*⟪∫ ω, A ω z' ∂ℙ,Y⟫) ≤ (1/2)*h.dev z'+2*(b*zr)^2 := by
      have h4 := abs_le.mp hc
      have h5 := Real.sq_sqrt hd
      set q := ⟪∫ ω, A ω z' ∂ℙ,Y⟫
      have h6 : q^2 ≤ h.dev z' := by
        rw [← h5,← sq_abs q]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
      nlinarith [sq_nonneg (q-2*(b*zr))]
    have h7 : (b*zr)^2*‖Y‖^2 ≤ (b*zr)^2 := by
      have : ‖Y‖^2 ≤ 1 := by nlinarith [norm_nonneg Y]
      nlinarith [sq_nonneg (b*zr)]
    nlinarith
  have h2 : (1/2)*h.dev z'+(5/8)*δ*zr^2 ≤ (1/2)*h.dev z'+(2*δ-δ^2-3*b^2)*zr^2 := by
    have : (5/8)*δ ≤ 2*δ-δ^2-3*b^2 := by nlinarith
    nlinarith [sq_nonneg zr]
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  set Q := ‖(∫ ω, A ω z' ∂ℙ)+(b*zr) • Y‖^2
  have hQ : 0 ≤ Q := sq_nonneg _
  have h3 : (1-ω₀)^2 ≤ 1-ω₀ := by nlinarith
  have h4 : (1-ω₀)^2*Q ≤ (1-ω₀)*Q := mul_le_mul_of_nonneg_right h3 hQ
  have h5 : (1-ω₀)*Q ≤ (1-ω₀)*(‖z‖^2-(1/2)*h.dev z'-(5/8)*δ*zr^2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h6 : 0 ≤ δ*zr^2 := by positivity
  nlinarith [mul_nonneg hω0 hd,mul_nonneg hω0 h6,sq_nonneg ‖z‖,mul_nonneg hω0 (sq_nonneg ‖z‖)]

end Cross
end RandomIsom
end PL
