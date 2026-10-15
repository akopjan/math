module

public import RequestProject.Waist.SinConcave

/-!
# Lemmas `compa` and `imp` of the paper

For a nonnegative `sin^κ`-concave function `f` on `[0, τ]` attaining its maximum at `0`:

* `compa`: with `h = c cos^κ` normalized by `f ε = h ε`, we have `f ≥ h` on `[0, ε]` and
  `f ≤ h` on `[ε, τ]`; moreover `τ ≤ π / 2`;
* `imp`: the integral inequality
  `∫₀^{min ε τ} f sin^α / ∫₀^τ f sin^α ≥ ∫₀^ε cos^κ sin^α / ∫₀^{π/2} cos^κ sin^α`.
-/

@[expose] public section

noncomputable section

namespace Waist

open Real Set MeasureTheory

variable {f : ℝ → ℝ} {κ τ : ℝ}

/-- Data extracted from a `sin^κ`-concave function: the `sin`-concave root `f ^ (1/κ)`. -/
private lemma root_facts (hκ : 0 < κ) (hf : SinPowConcaveOn κ (Icc 0 τ) f)
    (hmax : ∀ t ∈ Icc 0 τ, f t ≤ f 0) :
    (∀ t ∈ Icc 0 τ, (f t ^ (1 / κ)) ^ κ = f t) ∧
    (∀ t ∈ Icc 0 τ, f t ^ (1 / κ) ≤ f 0 ^ (1 / κ)) := by
  obtain ⟨hnn, -⟩ := hf
  exact ⟨fun t ht => rpow_one_div_rpow (hnn t ht) hκ,
    fun t ht => Real.rpow_le_rpow (hnn t ht) (hmax t ht) (by positivity)⟩

/-- Lemma `compa` (last assertion): a nonzero nonnegative `sin^κ`-concave function on `[0, τ]`
which attains its maximum at `0` forces `τ ≤ π / 2`. -/
theorem SinPowConcaveOn.le_pi_div_two (hκ : 0 < κ) (hf : SinPowConcaveOn κ (Icc 0 τ) f)
    (hne : ∃ t ∈ Icc 0 τ, f t ≠ 0) (hmax : ∀ t ∈ Icc 0 τ, f t ≤ f 0) : τ ≤ π / 2 := by
  have hτ0 : 0 ≤ τ := by obtain ⟨t, ht, -⟩ := hne; exact ht.1.trans ht.2
  obtain ⟨hpow, hmax'⟩ := root_facts hκ hf hmax
  obtain ⟨hnn, hg⟩ := hf
  have h0 : 0 < f 0 := by
    obtain ⟨t, ht, ht0⟩ := hne
    exact lt_of_lt_of_le (lt_of_le_of_ne (hnn t ht) (Ne.symm ht0)) (hmax t ht)
  exact hg.le_pi_div_two (fun t ht => Real.rpow_nonneg (hnn t ht) _)
    (Real.rpow_pos_of_pos h0 _) hmax'

/-- Lemma `compa`: comparison of a `sin^κ`-concave function with `c cos^κ`. -/
theorem SinPowConcaveOn.compa (hκ : 0 < κ) (hf : SinPowConcaveOn κ (Icc 0 τ) f)
    (hmax : ∀ t ∈ Icc 0 τ, f t ≤ f 0) {ε : ℝ} (hε : 0 < ε) (hετ : ε ≤ τ) (hεπ : ε < π / 2) :
    (∀ x ∈ Icc 0 ε, f ε / Real.cos ε ^ κ * Real.cos x ^ κ ≤ f x) ∧
    (∀ x ∈ Icc ε τ, x ≤ π / 2 → f x ≤ f ε / Real.cos ε ^ κ * Real.cos x ^ κ) := by
  obtain ⟨hpow, hmax'⟩ := root_facts hκ hf hmax
  obtain ⟨hnn, hg⟩ := hf
  set g : ℝ → ℝ := fun t => f t ^ (1 / κ)
  have hcε : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, hεπ⟩
  have hgε : 0 ≤ g ε := Real.rpow_nonneg (hnn ε ⟨hε.le, hετ⟩) _
  -- rewriting `c cos^κ` as `(g ε / cos ε * cos x) ^ κ`
  have hrw : ∀ x, 0 ≤ Real.cos x →
      f ε / Real.cos ε ^ κ * Real.cos x ^ κ = (g ε / Real.cos ε * Real.cos x) ^ κ := by
    intro x hx
    rw [Real.mul_rpow (div_nonneg hgε hcε.le) hx, Real.div_rpow hgε hcε.le,
      hpow ε ⟨hε.le, hετ⟩]
  constructor
  · intro x ⟨hx0, hxε⟩
    have hcx : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    rw [hrw x hcx, ← hpow x ⟨hx0, hxε.trans hετ⟩]
    exact Real.rpow_le_rpow (mul_nonneg (div_nonneg hgε hcε.le) hcx)
      (hg.ge_cos hmax' hε hετ hεπ hx0 hxε) hκ.le
  · intro x ⟨hεx, hxτ⟩ hxπ
    have hgx := hg.le_cos hmax' hε hεπ hεx hxτ (by linarith [Real.pi_pos])
    have hgx0 : 0 ≤ g x := Real.rpow_nonneg (hnn x ⟨by linarith, hxτ⟩) _
    have hcx : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hxπ⟩
    rw [hrw x hcx, ← hpow x ⟨by linarith, hxτ⟩]
    exact Real.rpow_le_rpow hgx0 hgx hκ.le

theorem continuous_sin_rpow {α : ℝ} (hα : 0 ≤ α) : Continuous fun t : ℝ => Real.sin t ^ α :=
  (Real.continuous_rpow_const hα).comp Real.continuous_sin

theorem continuous_cos_rpow {κ : ℝ} (hκ : 0 ≤ κ) : Continuous fun t : ℝ => Real.cos t ^ κ :=
  (Real.continuous_rpow_const hκ).comp Real.continuous_cos

/-- The model weight `cos^κ sin^α` is nonnegative on `[0, π/2]`. -/
theorem cos_rpow_mul_sin_rpow_nonneg {κ α t : ℝ} (ht : t ∈ Icc 0 (π / 2)) :
    0 ≤ Real.cos t ^ κ * Real.sin t ^ α :=
  mul_nonneg (Real.rpow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos],
    ht.2⟩) _) (Real.rpow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1
    (by linarith [ht.2, Real.pi_pos])) _)

/-- Lemma `imp` of the paper, in multiplied-out form (no division).  For a nonzero
nonnegative `sin^κ`-concave function `f` on `[0, τ]` with maximum at `0`, `τ ≤ π / 2` and
for all `α ≥ 0`, `0 < ε ≤ π / 2`,
`(∫₀^τ f sin^α) (∫₀^ε cos^κ sin^α) ≤ (∫₀^{min ε τ} f sin^α) (∫₀^{π/2} cos^κ sin^α)`. -/
theorem SinPowConcaveOn.imp_mul (hκ : 0 < κ) (hf : SinPowConcaveOn κ (Icc 0 τ) f)
    (hne : ∃ t ∈ Icc 0 τ, f t ≠ 0) (hmax : ∀ t ∈ Icc 0 τ, f t ≤ f 0)
    (hint : IntervalIntegrable f volume 0 τ) :
    τ ≤ π / 2 ∧ ∀ α ε : ℝ, 0 ≤ α → 0 < ε → ε ≤ π / 2 →
      (∫ t in (0 : ℝ)..τ, f t * Real.sin t ^ α) *
          (∫ t in (0 : ℝ)..ε, Real.cos t ^ κ * Real.sin t ^ α) ≤
        (∫ t in (0 : ℝ)..min ε τ, f t * Real.sin t ^ α) *
          (∫ t in (0 : ℝ)..π / 2, Real.cos t ^ κ * Real.sin t ^ α) := by
  have hτπ := hf.le_pi_div_two hκ hne hmax
  have hτ0 : 0 ≤ τ := by obtain ⟨t, ht, -⟩ := hne; exact ht.1.trans ht.2
  refine ⟨hτπ, ?_⟩
  intro α ε hα hε hεπ
  have hπ := Real.pi_pos
  set F : ℝ → ℝ := fun t => f t * Real.sin t ^ α with hF
  set H : ℝ → ℝ := fun t => Real.cos t ^ κ * Real.sin t ^ α with hH
  have hHc : Continuous H := (continuous_cos_rpow hκ.le).mul (continuous_sin_rpow hα)
  have hHi : ∀ a b : ℝ, IntervalIntegrable H volume a b := fun a b =>
    hHc.intervalIntegrable a b
  have hFi : IntervalIntegrable F volume 0 τ :=
    hint.mul_continuousOn (continuous_sin_rpow hα).continuousOn
  have hFi' : ∀ a b : ℝ, a ∈ Icc 0 τ → b ∈ Icc 0 τ → IntervalIntegrable F volume a b := by
    intro a b ha hb
    refine hFi.mono_set ?_
    rw [uIcc_of_le hτ0]
    exact uIcc_subset_Icc ha hb
  have hFnn : ∀ t ∈ Icc 0 τ, 0 ≤ F t := fun t ht =>
    mul_nonneg (hf.1 t ht) (Real.rpow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1
      (by linarith [ht.2])) _)
  have hHnn : ∀ t ∈ Icc 0 (π / 2), 0 ≤ H t := fun t ht => cos_rpow_mul_sin_rpow_nonneg ht
  have hsplitH : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ π / 2 →
      ∫ t in (0 : ℝ)..a, H t ≤ ∫ t in (0 : ℝ)..b, H t := by
    intro a b ha hab hb
    rw [← intervalIntegral.integral_add_adjacent_intervals (hHi 0 a) (hHi a b)]
    have : 0 ≤ ∫ t in a..b, H t :=
      intervalIntegral.integral_nonneg hab (fun t ht => hHnn t ⟨by linarith [ht.1], by
        linarith [ht.2]⟩)
    linarith
  rcases le_or_gt τ ε with hτε | hετ
  · -- the case `τ ≤ ε`
    rw [min_eq_right hτε]
    have hI : 0 ≤ ∫ t in (0 : ℝ)..τ, F t := intervalIntegral.integral_nonneg hτ0 hFnn
    exact mul_le_mul_of_nonneg_left (hsplitH ε (π / 2) hε.le hεπ le_rfl) hI
  · -- the main case `ε < τ`
    rw [min_eq_left hετ.le]
    have hεπ' : ε < π / 2 := lt_of_lt_of_le hετ hτπ
    obtain ⟨hlow, hup⟩ := hf.compa hκ hmax hε hετ.le hεπ'
    set c := f ε / Real.cos ε ^ κ with hc
    have hc0 : 0 ≤ c := div_nonneg (hf.1 ε ⟨hε.le, hετ.le⟩)
      (Real.rpow_nonneg (Real.cos_pos_of_mem_Ioo ⟨by linarith, hεπ'⟩).le _)
    set A := ∫ t in (0 : ℝ)..ε, H t
    set B := ∫ t in ε..π / 2, H t
    have hA : 0 ≤ A := intervalIntegral.integral_nonneg hε.le
      (fun t ht => hHnn t ⟨ht.1, by linarith [ht.2]⟩)
    have hB : 0 ≤ B := intervalIntegral.integral_nonneg hεπ'.le
      (fun t ht => hHnn t ⟨by linarith [ht.1], ht.2⟩)
    have hAB : ∫ t in (0 : ℝ)..π / 2, H t = A + B :=
      (intervalIntegral.integral_add_adjacent_intervals (hHi 0 ε) (hHi ε (π / 2))).symm
    set I₁ := ∫ t in (0 : ℝ)..ε, F t
    set I₂ := ∫ t in ε..τ, F t
    have hI : ∫ t in (0 : ℝ)..τ, F t = I₁ + I₂ :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hFi' 0 ε ⟨le_rfl, hτ0⟩ ⟨hε.le, hετ.le⟩) (hFi' ε τ ⟨hε.le, hετ.le⟩ ⟨hτ0, le_rfl⟩)).symm
    -- lower bound on `[0, ε]`
    have h1 : c * A ≤ I₁ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hε.le ((hHi 0 ε).const_mul c)
        (hFi' 0 ε ⟨le_rfl, hτ0⟩ ⟨hε.le, hετ.le⟩) ?_
      intro t ht
      have hs : 0 ≤ Real.sin t ^ α := Real.rpow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1
        (by linarith [ht.2])) _
      have := mul_le_mul_of_nonneg_right (hlow t ht) hs
      simp only [hH, hF]
      linarith
    -- upper bound on `[ε, τ]`
    have h2 : I₂ ≤ c * B := by
      have h2a : I₂ ≤ ∫ t in ε..τ, c * H t := by
        refine intervalIntegral.integral_mono_on hετ.le
          (hFi' ε τ ⟨hε.le, hετ.le⟩ ⟨hτ0, le_rfl⟩) ((hHi ε τ).const_mul c) ?_
        intro t ht
        have hs : 0 ≤ Real.sin t ^ α := Real.rpow_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])) _
        have := mul_le_mul_of_nonneg_right (hup t ht (ht.2.trans hτπ)) hs
        simp only [hH, hF]
        linarith
      have h2b : ∫ t in ε..τ, c * H t ≤ c * B := by
        rw [intervalIntegral.integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ hc0
        have hsum : (∫ t in ε..τ, H t) + (∫ t in τ..π / 2, H t) = B :=
          intervalIntegral.integral_add_adjacent_intervals (hHi ε τ) (hHi τ (π / 2))
        have : 0 ≤ ∫ t in τ..π / 2, H t := intervalIntegral.integral_nonneg hτπ
          (fun t ht => hHnn t ⟨by linarith [ht.1], ht.2⟩)
        linarith
      linarith
    rw [hI, hAB]
    nlinarith [mul_le_mul_of_nonneg_right h1 hB, mul_le_mul_of_nonneg_right h2 hA]

/-- Lemma `imp` of the paper, ratio form, exactly as stated there. -/
theorem SinPowConcaveOn.imp (hκ : 0 < κ) (hf : SinPowConcaveOn κ (Icc 0 τ) f)
    (hτ : 0 < τ) (hne : ∃ t ∈ Icc 0 τ, f t ≠ 0) (hmax : ∀ t ∈ Icc 0 τ, f t ≤ f 0)
    (hint : IntervalIntegrable f volume 0 τ) :
    τ ≤ π / 2 ∧ ∀ α ε : ℝ, 0 ≤ α → 0 < ε → ε ≤ π / 2 →
      (∫ t in (0 : ℝ)..ε, Real.cos t ^ κ * Real.sin t ^ α) /
          (∫ t in (0 : ℝ)..π / 2, Real.cos t ^ κ * Real.sin t ^ α) ≤
        (∫ t in (0 : ℝ)..min ε τ, f t * Real.sin t ^ α) /
          (∫ t in (0 : ℝ)..τ, f t * Real.sin t ^ α) := by
  obtain ⟨hτπ, hmul⟩ := hf.imp_mul hκ hne hmax hint
  refine ⟨hτπ, fun α ε hα hε hεπ => ?_⟩
  have hπ := Real.pi_pos
  have hden1 : 0 < ∫ t in (0 : ℝ)..π / 2, Real.cos t ^ κ * Real.sin t ^ α := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (((continuous_cos_rpow hκ.le).mul (continuous_sin_rpow hα)).intervalIntegrable _ _)
      (fun t ht => mul_pos (Real.rpow_pos_of_pos (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [ht.1], ht.2⟩) _) (Real.rpow_pos_of_pos
        (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])) _)) (by linarith)
  have h0 : 0 < f 0 := by
    obtain ⟨t, ht, ht0⟩ := hne
    exact lt_of_lt_of_le (lt_of_le_of_ne (hf.1 t ht) (Ne.symm ht0)) (hmax t ht)
  have hden2 : 0 < ∫ t in (0 : ℝ)..τ, f t * Real.sin t ^ α := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hint.mul_continuousOn (continuous_sin_rpow hα).continuousOn) (fun t ht => ?_) hτ
    have hroot : 0 < f t ^ (1 / κ) :=
      hf.2.pos_of_pos_zero (fun s hs => Real.rpow_nonneg (hf.1 s hs) _)
        (Real.rpow_pos_of_pos h0 _) ht.1.le ht.2 (by linarith [ht.2])
    have hft : 0 < f t := by
      rw [← rpow_one_div_rpow (hf.1 t ⟨ht.1.le, ht.2.le⟩) hκ]
      exact Real.rpow_pos_of_pos hroot _
    exact mul_pos hft (Real.rpow_pos_of_pos
      (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])) _)
  rw [div_le_div_iff₀ hden1 hden2]
  linarith [hmul α ε hα hε hεπ]

end Waist
