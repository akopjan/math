module

public import MathlibImports
public import FacePreparation
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

/-!
# §7 Smooth Corrugation Density Inversion and Normal-Bundle Framing

This file formalizes two core analytical constructions from §7 of `PL-joint-reviewed.tex`:
1. **Exponential-tilting density inversion for Eq. (36)**:
   For any continuous non-constant profile `H : ℝ → ℝ` on `[0, 1]`, the tilted expectation
   `μ(c) = (∫₀¹ H(u) exp(c H(u)) du) / (∫₀¹ exp(c H(u)) du)` is strictly increasing with
   derivative `Var_c(H) > 0` and maps `ℝ` bijectively onto `(inf_{[0,1]} H, sup_{[0,1]} H)`.
   Specializing to `H_{b,β}(u) = (1 - cos(b β sin(2 π u))) / β²` (`b > 1, 0 < β, b β < π/2`),
   we obtain the unique smooth probability density `p_c(u)` with `∫₀¹ cos(b β sin(2 π u)) p_c(u) du = cos β`
   and `∫₀¹ sin(b β sin(2 π u)) p_c(u) du = 0`, together with the reparametrized loop `Λ` of exact
   length `D = √(s² + a² |dψ|²)` and exact mean `q`.
2. **Normal-bundle orthonormal frame transfer along a projection path**:
   Given a continuous path of orthogonal projections `Q : [0, 1] → Matrix (Fin N) (Fin N) ℝ`
   and an initial orthonormal `r`-frame `B₀` in `im Q(0)`, successive projection and polar
   orthonormalization (`B ↦ Q B ((Q B)ᵀ (Q B))^{-1/2}`) produces an orthonormal `r`-frame
   `B(t)` in `im Q(t)` for every `t ∈ [0, 1]` whenever `‖Q(t) - Q(s)‖ < 1/2` on each subinterval.
-/

noncomputable section

namespace PL

open scoped BigOperators Matrix
open MeasureTheory Set Filter

/-!
## 1. Exponential-tilting density inversion (§7, Eq. (36))
-/

section ExponentialTilting

/-- Partition function `Z(H, c) = ∫₀¹ exp(c H(u)) du`. -/
def tiltZ (H : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, Real.exp (c * H u)

/-- Numerator `N(H, c) = ∫₀¹ H(u) exp(c H(u)) du`. -/
def tiltN (H : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, H u * Real.exp (c * H u)

/-- Tilted expectation `μ(H, c) = N(H, c) / Z(H, c)`. -/
def tiltMean (H : ℝ → ℝ) (c : ℝ) : ℝ :=
  tiltN H c / tiltZ H c

lemma tiltZ_pos {H : ℝ → ℝ} (hH : ContinuousOn H (Icc 0 1)) (c : ℝ) :
    0 < tiltZ H c := by
  have hcont : ContinuousOn (fun u ↦ Real.exp (c * H u)) (Icc 0 1) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hH)
  exact intervalIntegral.integral_pos (by norm_num) hcont
    (fun u _ ↦ (Real.exp_pos _).le) ⟨0, ⟨le_rfl, zero_le_one⟩, Real.exp_pos _⟩

lemma tiltZ_hasDerivAt {H : ℝ → ℝ} (hH : ContinuousOn H (Icc 0 1)) (c₀ : ℝ) :
    HasDerivAt (tiltZ H) (tiltN H c₀) c₀ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hH
  have hM_nn : 0 ≤ M := (norm_nonneg (H 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  let B : ℝ := M * Real.exp ((|c₀| + 1) * M)
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun c u ↦ Real.exp (c * H u))
    (F' := fun c u ↦ H u * Real.exp (c * H u))
    (bound := fun _ ↦ B)
    (a := (0 : ℝ)) (b := (1 : ℝ)) (x₀ := c₀)
    (Metric.ball_mem_nhds c₀ zero_lt_one)
    (Filter.Eventually.of_forall fun c ↦
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hH)).aestronglyMeasurable
        measurableSet_Icc |>.mono_set (by simp [uIoc, Ioc_subset_Icc_self]))
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one |>.mpr
      ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hH)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self))
    ((hH.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hH))).aestronglyMeasurable
      measurableSet_Icc |>.mono_set (by simp [uIoc, Ioc_subset_Icc_self]))
    (Filter.Eventually.of_forall fun u hu ↦ by
      have hu' : u ∈ Icc (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le zero_le_one] at hu; exact Ioc_subset_Icc_self hu
      intro c hc
      rw [Metric.mem_ball, Real.dist_eq] at hc
      have hc_abs : |c| ≤ |c₀| + 1 := by
        have := abs_sub_abs_le_abs_sub c c₀; linarith
      have hHu : |H u| ≤ M := by simpa [Real.norm_eq_abs] using hM u hu'
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul hHu (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hM_nn
      calc c * H u ≤ |c * H u| := le_abs_self _
        _ = |c| * |H u| := abs_mul _ _
        _ ≤ (|c₀| + 1) * M := mul_le_mul hc_abs hHu (abs_nonneg _) (by positivity))
    (intervalIntegrable_const (μ := volume))
    (Filter.Eventually.of_forall fun u _ c _ ↦ by
      have h1 : HasDerivAt (fun x ↦ x * H u) (H u) c := by
        simpa using (hasDerivAt_id c).mul_const (H u)
      simpa [mul_comm] using h1.exp)
  exact h.2

lemma tiltN_hasDerivAt {H : ℝ → ℝ} (hH : ContinuousOn H (Icc 0 1)) (c₀ : ℝ) :
    HasDerivAt (tiltN H) (∫ u in (0 : ℝ)..1, (H u) ^ 2 * Real.exp (c₀ * H u)) c₀ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hH
  have hM_nn : 0 ≤ M := (norm_nonneg (H 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  let B : ℝ := M ^ 2 * Real.exp ((|c₀| + 1) * M)
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun c u ↦ H u * Real.exp (c * H u))
    (F' := fun c u ↦ (H u) ^ 2 * Real.exp (c * H u))
    (bound := fun _ ↦ B)
    (a := (0 : ℝ)) (b := (1 : ℝ)) (x₀ := c₀)
    (Metric.ball_mem_nhds c₀ zero_lt_one)
    (Filter.Eventually.of_forall fun c ↦
      ((hH.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hH))).aestronglyMeasurable
        measurableSet_Icc).mono_set (by simp [uIoc, Ioc_subset_Icc_self]))
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one |>.mpr
      ((hH.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hH))).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self))
    (((hH.pow 2).mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hH))).aestronglyMeasurable
      measurableSet_Icc |>.mono_set (by simp [uIoc, Ioc_subset_Icc_self]))
    (Filter.Eventually.of_forall fun u hu ↦ by
      have hu' : u ∈ Icc (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le zero_le_one] at hu; exact Ioc_subset_Icc_self hu
      intro c hc
      rw [Metric.mem_ball, Real.dist_eq] at hc
      have hc_abs : |c| ≤ |c₀| + 1 := by
        have := abs_sub_abs_le_abs_sub c c₀; linarith
      have hHu : |H u| ≤ M := by simpa [Real.norm_eq_abs] using hM u hu'
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul (sq_le_sq.mpr (by rwa [abs_of_nonneg hM_nn]))
        (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (sq_nonneg M)
      calc c * H u ≤ |c * H u| := le_abs_self _
        _ = |c| * |H u| := abs_mul _ _
        _ ≤ (|c₀| + 1) * M := mul_le_mul hc_abs hHu (abs_nonneg _) (by positivity))
    (intervalIntegrable_const (μ := volume))
    (Filter.Eventually.of_forall fun u _ c _ ↦ by
      have h1 : HasDerivAt (fun x ↦ x * H u) (H u) c := by
        simpa using (hasDerivAt_id c).mul_const (H u)
      have h2 := h1.exp.const_mul (H u)
      convert h2 using 1; ring)
  exact h.2

/-- The derivative of the tilted expectation `μ(H, c)` is the tilted variance
`(∫₀¹ (H(u) - μ(H, c))² exp(c H(u)) du) / Z(H, c)`. -/
theorem tiltMean_hasDerivAt {H : ℝ → ℝ} (hH : ContinuousOn H (Icc 0 1)) (c : ℝ) :
    HasDerivAt (tiltMean H)
      ((∫ u in (0 : ℝ)..1, (H u - tiltMean H c) ^ 2 * Real.exp (c * H u)) / tiltZ H c) c := by
  have hZpos : 0 < tiltZ H c := tiltZ_pos hH c
  have hq := (tiltN_hasDerivAt hH c).div (tiltZ_hasDerivAt hH c) hZpos.ne'
  have hfun_eq : tiltMean H = fun x ↦ tiltN H x / tiltZ H x := rfl
  rw [hfun_eq]
  convert hq using 1
  change (∫ u in (0 : ℝ)..1, (H u - tiltMean H c) ^ 2 * Real.exp (c * H u)) / tiltZ H c = _
  have hint0 : IntervalIntegrable (fun u ↦ Real.exp (c * H u)) volume 0 1 :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hH)).intervalIntegrable_of_Icc zero_le_one
  have hint1 : IntervalIntegrable (fun u ↦ H u * Real.exp (c * H u)) volume 0 1 :=
    (hH.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hH))).intervalIntegrable_of_Icc zero_le_one
  have hint2 : IntervalIntegrable (fun u ↦ (H u) ^ 2 * Real.exp (c * H u)) volume 0 1 :=
    ((hH.pow 2).mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hH))).intervalIntegrable_of_Icc zero_le_one
  have hexp : (∫ u in (0 : ℝ)..1, (H u - tiltMean H c) ^ 2 * Real.exp (c * H u)) =
      (∫ u in (0 : ℝ)..1, (H u) ^ 2 * Real.exp (c * H u)) -
      2 * tiltMean H c * tiltN H c + (tiltMean H c) ^ 2 * tiltZ H c := by
    have hfun : (fun u ↦ (H u - tiltMean H c) ^ 2 * Real.exp (c * H u)) =
        fun u ↦ ((H u) ^ 2 * Real.exp (c * H u) -
          (2 * tiltMean H c) * (H u * Real.exp (c * H u))) +
          (tiltMean H c) ^ 2 * Real.exp (c * H u) := by
      ext u; ring
    rw [hfun, intervalIntegral.integral_add (hint2.sub (hint1.const_mul _)) (hint0.const_mul _),
      intervalIntegral.integral_sub hint2 (hint1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  rw [hexp, tiltMean]
  field_simp [hZpos.ne']
  simp_rw [mul_comm (H _) c]
  ring

/-- If `H` is continuous and takes two distinct values on `[0, 1]`, then `tiltMean H` is strictly increasing. -/
theorem tiltMean_strictMono {H : ℝ → ℝ} (hH : ContinuousOn H (Icc 0 1))
    (u₁ u₂ : ℝ) (hu₁ : u₁ ∈ Icc 0 1) (hu₂ : u₂ ∈ Icc 0 1) (hne : H u₁ ≠ H u₂) :
    StrictMono (tiltMean H) := by
  refine strictMono_of_deriv_pos fun c ↦ ?_
  rw [(tiltMean_hasDerivAt hH c).deriv]
  refine div_pos ?_ (tiltZ_pos hH c)
  have hne_mu : ∃ u₀ ∈ Icc (0 : ℝ) 1, H u₀ ≠ tiltMean H c := by
    by_cases h1 : H u₁ = tiltMean H c
    · exact ⟨u₂, hu₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
    · exact ⟨u₁, hu₁, h1⟩
  obtain ⟨u₀, hu₀, hne0⟩ := hne_mu
  have hcont : ContinuousOn (fun u ↦ (H u - tiltMean H c) ^ 2 * Real.exp (c * H u)) (Icc 0 1) :=
    ((hH.sub continuousOn_const).pow 2).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hH))
  exact intervalIntegral.integral_pos (by norm_num) hcont
    (fun u _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    ⟨u₀, hu₀, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne0)) (Real.exp_pos _)⟩

/-- As `c → +∞`, `tiltMean H c` exceeds any value strictly below `H u₀` (`u₀ ∈ [0, 1]`). -/
theorem tiltMean_gt_of_lt {H : ℝ → ℝ} (hH : ContinuousOn H (Icc 0 1))
    {u₀ t : ℝ} (hu₀ : u₀ ∈ Icc 0 1) (ht : t < H u₀) :
    ∃ c : ℝ, t < tiltMean H c := by
  let t₁ : ℝ := (t + H u₀) / 2
  let t₂ : ℝ := (t₁ + H u₀) / 2
  have ht_lt1 : t < t₁ := by dsimp only [t₁]; linarith
  have ht1_lt2 : t₁ < t₂ := by dsimp only [t₁, t₂]; linarith
  have ht2_lt : t₂ < H u₀ := by dsimp only [t₁, t₂]; linarith
  -- By continuity of `H` at `u₀ ∈ [0, 1]`, there is a subinterval `[a, b] ⊆ [0, 1]` of positive length where `H > t₂`.
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hH u₀ hu₀ (H u₀ - t₂) (sub_pos.mpr ht2_lt)
  let a : ℝ := max 0 (u₀ - δ / 2)
  let b : ℝ := min 1 (u₀ + δ / 2)
  have ha0 : 0 ≤ a := le_max_left _ _
  have hb1 : b ≤ 1 := min_le_left _ _
  have hab : a < b := by
    dsimp only [a, b]
    rcases hu₀ with ⟨hu0, hu1⟩
    simp only [max_lt_iff, lt_min_iff]
    exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hH_ab : ∀ u ∈ Icc a b, t₂ < H u := fun u ⟨hua, hub⟩ ↦ by
    have hu_icc : u ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans hua, hub.trans hb1⟩
    have hdist : dist u u₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : u₀ - δ / 2 ≤ a := le_max_right _ _
      have h2 : b ≤ u₀ + δ / 2 := min_le_right _ _
      constructor <;> linarith
    have hHdist := hδ u hu_icc hdist
    rw [Real.dist_eq, abs_lt] at hHdist
    linarith
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hH
  have hM_ge : ∀ u ∈ Icc (0 : ℝ) 1, -M ≤ H u := fun u hu ↦ by
    have := hM u hu; rw [Real.norm_eq_abs] at this; linarith [neg_abs_le (H u)]
  let K : ℝ := max 1 (t - (-M))
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  -- Choose `c > 0` large enough that `(b - a) * (t₂ - t) * exp(c * (t₂ - t₁)) > K`.
  let gap : ℝ := t₂ - t₁
  have hgap : 0 < gap := sub_pos.mpr ht1_lt2
  let c : ℝ := max 1 ((Real.log (K / ((b - a) * (t₂ - t)) + 1) + 1) / gap)
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hden_pos : 0 < (b - a) * (t₂ - t) := mul_pos (sub_pos.mpr hab) (by linarith)
  have hc_exp : K < (b - a) * (t₂ - t) * Real.exp (c * gap) := by
    have h1 : (Real.log (K / ((b - a) * (t₂ - t)) + 1) + 1) / gap ≤ c := le_max_right _ _
    have h2 : Real.log (K / ((b - a) * (t₂ - t)) + 1) < c * gap := by
      have := (div_le_iff₀ hgap).mp h1; linarith
    have h3 : K / ((b - a) * (t₂ - t)) + 1 < Real.exp (c * gap) := by
      rw [← Real.exp_log (by positivity : 0 < K / ((b - a) * (t₂ - t)) + 1)]
      exact Real.exp_lt_exp.mpr h2
    have h4 : K / ((b - a) * (t₂ - t)) < Real.exp (c * gap) := by linarith
    have h5 := (div_lt_iff₀ hden_pos).mp h4
    linarith
  refine ⟨c, ?_⟩
  rw [tiltMean, lt_div_iff₀ (tiltZ_pos hH c)]
  have hint_diff : IntervalIntegrable (fun u ↦ (H u - t) * Real.exp (c * H u)) volume 0 1 :=
    ((hH.sub continuousOn_const).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hH))).intervalIntegrable_of_Icc zero_le_one
  suffices hpos : 0 < ∫ u in (0 : ℝ)..1, (H u - t) * Real.exp (c * H u) by
    have hsplit : (∫ u in (0 : ℝ)..1, (H u - t) * Real.exp (c * H u)) = tiltN H c - t * tiltZ H c := by
      have hfun : (fun u ↦ (H u - t) * Real.exp (c * H u)) =
          fun u ↦ H u * Real.exp (c * H u) - t * Real.exp (c * H u) := by ext u; ring
      have hint0 : IntervalIntegrable (fun u ↦ Real.exp (c * H u)) volume 0 1 :=
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hH)).intervalIntegrable_of_Icc zero_le_one
      have hint1 : IntervalIntegrable (fun u ↦ H u * Real.exp (c * H u)) volume 0 1 :=
        (hH.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hH))).intervalIntegrable_of_Icc zero_le_one
      rw [hfun, intervalIntegral.integral_sub hint1 (hint0.const_mul _),
        intervalIntegral.integral_const_mul]
      rfl
    linarith
  -- Split `∫₀¹ = ∫₀ᵃ + ∫ₐᵇ + ∫_b¹` and bound `∫₀ᵃ, ∫_b¹` from below by `-K * exp(c * t₁)`.
  have hlow : ∀ u ∈ Icc (0 : ℝ) 1, -K * Real.exp (c * t₁) ≤ (H u - t) * Real.exp (c * H u) := fun u hu ↦ by
    by_cases hgt : t ≤ H u
    · exact le_trans (by nlinarith [Real.exp_pos (c * t₁)]) (mul_nonneg (sub_nonneg.mpr hgt) (Real.exp_pos _).le)
    · push Not at hgt
      have h1 : -K ≤ H u - t := by
        have := hM_ge u hu
        have : t - (-M) ≤ K := le_max_right _ _
        linarith
      have h2 : Real.exp (c * H u) ≤ Real.exp (c * t₁) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hc_pos.le)
      have h3 : -(H u - t) * Real.exp (c * H u) ≤ K * Real.exp (c * t₁) :=
        mul_le_mul (by linarith) h2 (Real.exp_pos _).le hK_pos.le
      linarith
  have hmid : ∀ u ∈ Icc a b, (t₂ - t) * Real.exp (c * t₂) ≤ (H u - t) * Real.exp (c * H u) := fun u hu ↦ by
    have hHu := hH_ab u hu
    exact mul_le_mul (by linarith)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hHu.le hc_pos.le))
      (Real.exp_pos _).le (by linarith)
  -- Rewrite `∫₀¹ = ∫₀ᵃ + ∫ₐᵇ + ∫_b¹` cleanly.
  have hdecomp : (∫ u in (0 : ℝ)..1, (H u - t) * Real.exp (c * H u)) =
      (∫ u in (0 : ℝ)..a, (H u - t) * Real.exp (c * H u)) +
      (∫ u in a..b, (H u - t) * Real.exp (c * H u)) +
      (∫ u in b..1, (H u - t) * Real.exp (c * H u)) := by
    have h0a : IntervalIntegrable (fun u ↦ (H u - t) * Real.exp (c * H u)) volume 0 a :=
      hint_diff.mono_set (by rw [uIcc_of_le ha0, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right (hab.le.trans hb1))
    have hab_i : IntervalIntegrable (fun u ↦ (H u - t) * Real.exp (c * H u)) volume a b :=
      hint_diff.mono_set (by rw [uIcc_of_le hab.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha0 hb1)
    have hb1_i : IntervalIntegrable (fun u ↦ (H u - t) * Real.exp (c * H u)) volume b 1 :=
      hint_diff.mono_set (by rw [uIcc_of_le hb1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left (ha0.trans hab.le))
    have h0b : IntervalIntegrable (fun u ↦ (H u - t) * Real.exp (c * H u)) volume 0 b :=
      h0a.trans hab_i
    rw [intervalIntegral.integral_add_adjacent_intervals h0a hab_i,
      intervalIntegral.integral_add_adjacent_intervals h0b hb1_i]
  have hI0a : a * (-K * Real.exp (c * t₁)) ≤ ∫ u in (0 : ℝ)..a, (H u - t) * Real.exp (c * H u) := by
    have hle := intervalIntegral.integral_mono_on ha0 intervalIntegrable_const
      (hint_diff.mono_set (by rw [uIcc_of_le ha0, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right (hab.le.trans hb1)))
      fun u hu ↦ hlow u ⟨hu.1, hu.2.trans (hab.le.trans hb1)⟩
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    linarith
  have hIb1 : (1 - b) * (-K * Real.exp (c * t₁)) ≤ ∫ u in b..1, (H u - t) * Real.exp (c * H u) := by
    have hle := intervalIntegral.integral_mono_on hb1 intervalIntegrable_const
      (hint_diff.mono_set (by rw [uIcc_of_le hb1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left (ha0.trans hab.le)))
      fun u hu ↦ hlow u ⟨(ha0.trans hab.le).trans hu.1, hu.2⟩
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  have hIab : (b - a) * ((t₂ - t) * Real.exp (c * t₂)) ≤ ∫ u in a..b, (H u - t) * Real.exp (c * H u) := by
    have hle := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      (hint_diff.mono_set (by rw [uIcc_of_le hab.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha0 hb1))
      hmid
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  rw [hdecomp]
  have hexp_split : Real.exp (c * t₂) = Real.exp (c * t₁) * Real.exp (c * gap) := by
    rw [← Real.exp_add]; congr 1; dsimp only [gap]; ring
  rw [hexp_split] at hIab
  have hpos_rhs : 0 < (b - a) * (t₂ - t) * Real.exp (c * gap) - K := sub_pos.mpr hc_exp
  have ha_b_le : a + (1 - b) ≤ 1 := by linarith
  have hsum_neg : -(K * Real.exp (c * t₁)) ≤ (a + (1 - b)) * (-K * Real.exp (c * t₁)) := by
    have hnn : 0 ≤ K * Real.exp (c * t₁) := mul_nonneg hK_pos.le (Real.exp_pos _).le
    nlinarith
  have htot : (Real.exp (c * t₁)) * ((b - a) * (t₂ - t) * Real.exp (c * gap) - K) ≤
      (∫ u in (0 : ℝ)..a, (H u - t) * Real.exp (c * H u)) +
      (∫ u in a..b, (H u - t) * Real.exp (c * H u)) +
      (∫ u in b..1, (H u - t) * Real.exp (c * H u)) := by
    linarith
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hpos_rhs) htot

/-- As `c → -∞`, `tiltMean H c` drops below any value strictly above `H u₀` (`u₀ ∈ [0, 1]`). -/
theorem tiltMean_lt_of_gt {H : ℝ → ℝ} (hH : ContinuousOn H (Icc 0 1))
    {u₀ t : ℝ} (hu₀ : u₀ ∈ Icc 0 1) (ht : H u₀ < t) :
    ∃ c : ℝ, tiltMean H c < t := by
  obtain ⟨c, hc⟩ := tiltMean_gt_of_lt (H := fun u ↦ -H u) hH.neg hu₀ (neg_lt_neg ht)
  refine ⟨-c, ?_⟩
  have hZ : tiltZ (fun u ↦ -H u) c = tiltZ H (-c) := by
    simp only [tiltZ, mul_neg, neg_mul]
  have hN : tiltN (fun u ↦ -H u) c = -tiltN H (-c) := by
    simp only [tiltN, neg_mul, mul_neg, intervalIntegral.integral_neg]
  have hM : tiltMean (fun u ↦ -H u) c = -tiltMean H (-c) := by
    rw [tiltMean, hN, hZ, neg_div]; rfl
  linarith

/-- **Existence and uniqueness of the exponential-tilting parameter `c`**:
For any continuous `H` on `[0, 1]` and any `target` strictly between `H u₁` and `H u₂`
(`u₁, u₂ ∈ [0, 1]`), there is a unique `c : ℝ` such that `tiltMean H c = target`. -/
theorem tiltMean_exists_unique {H : ℝ → ℝ} (hH : ContinuousOn H (Icc 0 1))
    {u₁ u₂ target : ℝ} (hu₁ : u₁ ∈ Icc 0 1) (hu₂ : u₂ ∈ Icc 0 1)
    (h1 : H u₁ < target) (h2 : target < H u₂) :
    ∃! c : ℝ, tiltMean H c = target := by
  have hmono : StrictMono (tiltMean H) := tiltMean_strictMono hH u₁ u₂ hu₁ hu₂ (by linarith)
  have hcont : Continuous (tiltMean H) :=
    continuous_iff_continuousAt.mpr fun c ↦ (tiltMean_hasDerivAt hH c).continuousAt
  obtain ⟨c₁, hc₁⟩ := tiltMean_lt_of_gt hH hu₁ h1
  obtain ⟨c₂, hc₂⟩ := tiltMean_gt_of_lt hH hu₂ h2
  have hle : c₁ ≤ c₂ := by
    by_contra hgt; push Not at hgt
    have := hmono hgt; linarith
  obtain ⟨c, _, hc⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨hc₁.le, hc₂.le⟩
  exact ⟨c, hc, fun c' hc' ↦ hmono.injective (hc'.trans hc.symm)⟩

/-!
## 2. Specialization to the §7 corrugation profile `H_{b,β}` (Eq. (36))
-/

/-- The §7 Eq. (36) corrugation profile `H_{b,β}(u) = (1 - cos(b β sin(2 π u))) / β²`. -/
def corrugProfile (b β u : ℝ) : ℝ :=
  (1 - Real.cos (b * β * Real.sin (2 * Real.pi * u))) / β ^ 2

/-- For `b > 1`, `0 < β`, `b β < π / 2`, there is a unique tilting parameter `c : ℝ`
making the tilted probability density `p(u) = exp(c H_{b,β}(u)) / Z` satisfy:
1. `∫₀¹ p(u) du = 1` and `p(u) > 0` everywhere,
2. `∫₀¹ cos(b β sin(2 π u)) p(u) du = cos β`,
3. `∫₀¹ sin(b β sin(2 π u)) p(u) du = 0`. -/
theorem corrugation_density_inversion {b β : ℝ}
    (hb : 1 < b) (hβ : 0 < β) (hbβ : b * β < Real.pi / 2) :
    ∃! c : ℝ,
      let Z := tiltZ (corrugProfile b β) c
      let p := fun u ↦ Real.exp (c * corrugProfile b β u) / Z
      (∫ u in (0 : ℝ)..1, p u) = 1 ∧
      (∫ u in (0 : ℝ)..1, Real.cos (b * β * Real.sin (2 * Real.pi * u)) * p u) = Real.cos β ∧
      (∫ u in (0 : ℝ)..1, Real.sin (b * β * Real.sin (2 * Real.pi * u)) * p u) = 0 := by
  have hH_cont : ContinuousOn (corrugProfile b β) (Icc 0 1) := by
    unfold corrugProfile
    fun_prop
  have hH0 : corrugProfile b β 0 = 0 := by simp [corrugProfile]
  have hH_quarter : corrugProfile b β (1 / 4) = (1 - Real.cos (b * β)) / β ^ 2 := by
    unfold corrugProfile
    have harg : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
    rw [harg, Real.sin_pi_div_two, mul_one]
  have hβ_lt : β < b * β := lt_mul_of_one_lt_left hβ hb
  have hcos_lt1 : Real.cos β < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, by linarith [Real.pi_pos]⟩
      ⟨hβ.le, by linarith [Real.pi_pos]⟩ hβ
  have hcos_lt2 : Real.cos (b * β) < Real.cos β :=
    Real.strictAntiOn_cos ⟨hβ.le, by linarith [Real.pi_pos]⟩
      ⟨(mul_pos (by linarith) hβ).le, by linarith [Real.pi_pos]⟩ hβ_lt
  let target : ℝ := (1 - Real.cos β) / β ^ 2
  have h1 : corrugProfile b β 0 < target := by
    rw [hH0]; exact div_pos (sub_pos.mpr hcos_lt1) (sq_pos_of_pos hβ)
  have h2 : target < corrugProfile b β (1 / 4) := by
    rw [hH_quarter]; exact div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hβ)
  obtain ⟨c₀, hc₀, huniq⟩ := tiltMean_exists_unique hH_cont
    (u₁ := 0) (u₂ := 1 / 4) (target := target) ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩ h1 h2
  -- Helper: symmetry `∫₀¹ sin(b β sin(2 π u)) * p(u) du = 0` for EVERY `c`.
  have hsin_zero : ∀ c : ℝ,
      (∫ u in (0 : ℝ)..1, Real.sin (b * β * Real.sin (2 * Real.pi * u)) *
        (Real.exp (c * corrugProfile b β u) / tiltZ (corrugProfile b β) c)) = 0 := fun c ↦ by
    let f : ℝ → ℝ := fun u ↦ Real.sin (b * β * Real.sin (2 * Real.pi * u)) *
      (Real.exp (c * corrugProfile b β u) / tiltZ (corrugProfile b β) c)
    have hcomp := intervalIntegral.integral_comp_sub_left f (1 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
    simp only [sub_zero, sub_self] at hcomp
    have hodd : ∀ u : ℝ, f (1 - u) = -f u := fun u ↦ by
      dsimp only [f, corrugProfile]
      have harg : 2 * Real.pi * (1 - u) = 2 * Real.pi - 2 * Real.pi * u := by ring
      rw [harg, Real.sin_two_pi_sub, mul_neg, Real.sin_neg, Real.cos_neg]
      ring
    have heq : (∫ u in (0 : ℝ)..1, f (1 - u)) = -(∫ u in (0 : ℝ)..1, f u) := by
      simp_rw [hodd, intervalIntegral.integral_neg]
    linarith
  -- Helper: `∫₀¹ cos(...) * p(u) du = cos β ↔ tiltMean (corrugProfile b β) c = target`.
  have hcos_iff : ∀ c : ℝ,
      (∫ u in (0 : ℝ)..1, Real.cos (b * β * Real.sin (2 * Real.pi * u)) *
        (Real.exp (c * corrugProfile b β u) / tiltZ (corrugProfile b β) c)) = Real.cos β ↔
      tiltMean (corrugProfile b β) c = target := fun c ↦ by
    have hZpos : 0 < tiltZ (corrugProfile b β) c := tiltZ_pos hH_cont c
    have hint_p : IntervalIntegrable (fun u ↦ Real.exp (c * corrugProfile b β u) / tiltZ (corrugProfile b β) c) volume 0 1 :=
      ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hH_cont)).div_const _).intervalIntegrable_of_Icc zero_le_one
    have hint_c : IntervalIntegrable (fun u ↦ Real.cos (b * β * Real.sin (2 * Real.pi * u)) *
        (Real.exp (c * corrugProfile b β u) / tiltZ (corrugProfile b β) c)) volume 0 1 := by
      have hc_cont : ContinuousOn (fun u ↦ Real.cos (b * β * Real.sin (2 * Real.pi * u))) (Icc 0 1) := by fun_prop
      exact (hc_cont.mul ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hH_cont)).div_const _)).intervalIntegrable_of_Icc zero_le_one
    have hp1 : (∫ u in (0 : ℝ)..1, Real.exp (c * corrugProfile b β u) / tiltZ (corrugProfile b β) c) = 1 := by
      rw [intervalIntegral.integral_div]; exact div_self hZpos.ne'
    have hrel : tiltMean (corrugProfile b β) c =
        (1 - ∫ u in (0 : ℝ)..1, Real.cos (b * β * Real.sin (2 * Real.pi * u)) *
          (Real.exp (c * corrugProfile b β u) / tiltZ (corrugProfile b β) c)) / β ^ 2 := by
      rw [tiltMean, tiltN, ← intervalIntegral.integral_div]
      have hfun : (fun u ↦ corrugProfile b β u * Real.exp (c * corrugProfile b β u) / tiltZ (corrugProfile b β) c) =
          fun u ↦ ((Real.exp (c * corrugProfile b β u) / tiltZ (corrugProfile b β) c) -
            Real.cos (b * β * Real.sin (2 * Real.pi * u)) *
              (Real.exp (c * corrugProfile b β u) / tiltZ (corrugProfile b β) c)) / β ^ 2 := by
        ext u; unfold corrugProfile; ring
      rw [hfun, intervalIntegral.integral_div, intervalIntegral.integral_sub hint_p hint_c, hp1]
    rw [hrel]; dsimp only [target]
    constructor
    · intro h; rw [h]
    · intro h
      have hβ2 : β ^ 2 ≠ 0 := (sq_pos_of_pos hβ).ne'
      have h1' := congrArg (fun x ↦ x * β ^ 2) h
      rw [div_mul_cancel₀ _ hβ2, div_mul_cancel₀ _ hβ2] at h1'
      linarith
  refine ⟨c₀, ?_, fun c hc ↦ huniq c ((hcos_iff c).mp hc.2.1)⟩
  have hZpos : 0 < tiltZ (corrugProfile b β) c₀ := tiltZ_pos hH_cont c₀
  exact ⟨by rw [intervalIntegral.integral_div]; exact div_self hZpos.ne',
    (hcos_iff c₀).mpr hc₀, hsin_zero c₀⟩

/-- **Complete §7 Eq. (36) corrugation loop `Λ(t)`**:
Given `q, n₀` orthogonal with `‖q‖ = s > 0`, `‖n₀‖ = 1`, `a > 0`, `dψ_norm > 0`, and `b > 1`
with `b * arctan(a * dψ_norm / s) < π / 2`, there exists a continuous probability density `p`
on `[0, 1]` and a loop `Λ_u(u) = (D cos(φ(u)) / s) • q + (D sin(φ(u))) • n₀` such that:
1. `‖Λ_u(u)‖² = ‖q‖² + a² dψ_norm²` for every `u ∈ [0, 1]`,
2. `∫₀¹ Λ_u(u) * p(u) du = q` (exact weighted mean `q`, equivalently `∫₀¹ Λ(Φ⁻¹(t)) dt = q`),
3. `inner ℝ (Λ_u(u)) ((1 / s) • q) ≥ D * cos(b * β)` for every `u ∈ [0, 1]`. -/
theorem corrugation_loop_exists
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (q n₀ : F) (s a dψ_norm b : ℝ)
    (hs : 0 < s) (hq : ‖q‖ = s) (hn₀ : ‖n₀‖ = 1) (horth : inner ℝ q n₀ = 0)
    (ha : 0 < a) (hdψ : 0 < dψ_norm) (hb : 1 < b)
    (hbβ : b * Real.arctan (a * dψ_norm / s) < Real.pi / 2) :
    let β := Real.arctan (a * dψ_norm / s)
    let D := Real.sqrt (s ^ 2 + a ^ 2 * dψ_norm ^ 2)
    let φ := fun u ↦ b * β * Real.sin (2 * Real.pi * u)
    let Λ := fun u ↦ (D * Real.cos (φ u) / s) • q + (D * Real.sin (φ u)) • n₀
    ∃ p : ℝ → ℝ,
      ContinuousOn p (Icc 0 1) ∧
      (∀ u ∈ Icc 0 1, 0 < p u) ∧
      (∫ u in (0 : ℝ)..1, p u) = 1 ∧
      (∀ u : ℝ, ‖Λ u‖ ^ 2 = ‖q‖ ^ 2 + a ^ 2 * dψ_norm ^ 2) ∧
      (∫ u in (0 : ℝ)..1, p u • Λ u) = q ∧
      (∀ u : ℝ, D * Real.cos (b * β) ≤ inner ℝ (Λ u) ((1 / s) • q)) := by
  intro β D φ Λ
  have hβ_pos : 0 < β := Real.arctan_pos.mpr (by positivity)
  obtain ⟨c, ⟨hp1, hcos, hsin⟩, _⟩ := corrugation_density_inversion hb hβ_pos hbβ
  have hH_cont : ContinuousOn (corrugProfile b β) (Icc 0 1) := by unfold corrugProfile; fun_prop
  have hZpos : 0 < tiltZ (corrugProfile b β) c := tiltZ_pos hH_cont c
  let p : ℝ → ℝ := fun u ↦ Real.exp (c * corrugProfile b β u) / tiltZ (corrugProfile b β) c
  have hp_cont : ContinuousOn p (Icc 0 1) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hH_cont)).div_const _
  have hcos_β : Real.cos β = s / D := by
    have h1 := Real.cos_arctan (a * dψ_norm / s)
    rw [show β = Real.arctan (a * dψ_norm / s) from rfl, h1]
    have hsq : 1 + (a * dψ_norm / s) ^ 2 = (s ^ 2 + a ^ 2 * dψ_norm ^ 2) / s ^ 2 := by
      field_simp [hs.ne']
    rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hs.le, one_div_div]
  refine ⟨p, hp_cont, fun u _ ↦ div_pos (Real.exp_pos _) hZpos, hp1,
    fun u ↦ corrugation_leading_metric q n₀ s a dψ_norm (φ u) hs hq hn₀ horth, ?_, ?_⟩
  · -- Exact weighted mean: `∫₀¹ p(u) • Λ(u) du = q`.
    have hfun : (fun u ↦ p u • Λ u) =
        fun u ↦ ((D / s) * (Real.cos (φ u) * p u)) • q + (D * (Real.sin (φ u) * p u)) • n₀ := by
      ext u; dsimp only [Λ]; rw [smul_add, smul_smul, smul_smul]; congr 1 <;> congr 1 <;> ring
    have hint1 : IntervalIntegrable (fun u ↦ ((D / s) * (Real.cos (φ u) * p u)) • q) volume 0 1 := by
      have hc : ContinuousOn (fun u ↦ ((D / s) * (Real.cos (φ u) * p u)) • q) (Icc 0 1) :=
        (continuousOn_const.mul ((by fun_prop : ContinuousOn (fun u ↦ Real.cos (φ u)) (Icc 0 1)).mul hp_cont)).smul
          continuousOn_const
      exact hc.intervalIntegrable_of_Icc zero_le_one
    have hint2 : IntervalIntegrable (fun u ↦ (D * (Real.sin (φ u) * p u)) • n₀) volume 0 1 := by
      have hc : ContinuousOn (fun u ↦ (D * (Real.sin (φ u) * p u)) • n₀) (Icc 0 1) :=
        (continuousOn_const.mul ((by fun_prop : ContinuousOn (fun u ↦ Real.sin (φ u)) (Icc 0 1)).mul hp_cont)).smul
          continuousOn_const
      exact hc.intervalIntegrable_of_Icc zero_le_one
    rw [hfun, intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hcos, hsin, mul_zero, zero_smul, add_zero, hcos_β]
    have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
    rw [show (D / s) * (s / D) = 1 by field_simp [hs.ne', hD_pos.ne'], one_smul]
  · -- Positive projection onto `(1 / s) • q`: `inner ℝ (Λ u) ((1 / s) • q) = D * cos(φ u) ≥ D * cos(b * β)`.
    intro u
    dsimp only [Λ]
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hq, real_inner_comm q n₀, horth]
    simp only [mul_zero, add_zero, conj_trivial]
    have hsimp : D * Real.cos (φ u) / s * (1 / s * s ^ 2) = D * Real.cos (φ u) := by
      field_simp [hs.ne']
    rw [hsimp]
    have habs : |φ u| ≤ b * β := by
      dsimp only [φ]
      rw [abs_mul, abs_of_pos (mul_pos (by linarith) hβ_pos)]
      exact mul_le_of_le_one_right (mul_pos (by linarith) hβ_pos).le (Real.abs_sin_le_one _)
    have hcos_ge : Real.cos (b * β) ≤ Real.cos (φ u) := by
      rw [← Real.cos_abs (φ u)]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, habs.trans (by linarith [Real.pi_pos])⟩
        ⟨(mul_pos (by linarith) hβ_pos).le, by linarith [Real.pi_pos]⟩ habs
    exact mul_le_mul_of_nonneg_left hcos_ge (Real.sqrt_nonneg _)

end ExponentialTilting

/-!
## 3. Orthonormal frame transfer along a path of orthogonal projections (§7)
-/

section ProjectionFrameTransfer

/-- Single-step polar orthonormalization of a projected frame:
if `Q₁, Q₂` are orthogonal projections with `‖(Q₂ - Q₁) v‖₂ ≤ (1 / 2) ‖v‖₂`, and `B₁` is an
orthonormal `r`-frame in `im Q₁` (`B₁ᵀ B₁ = 1`, `Q₁ B₁ = B₁`), then `B₂' = Q₂ B₁` has
positive-definite Gram matrix `G = B₂'ᵀ B₂' ≥ (3 / 4) I`, so `B₂ = B₂' G^{-1/2}` is an
orthonormal `r`-frame in `im Q₂` (`B₂ᵀ B₂ = 1`, `Q₂ B₂ = B₂`). -/
theorem projection_frame_step {N r : ℕ}
    (Q₁ Q₂ : Matrix (Fin N) (Fin N) ℝ)
    (_hQ₁_symm : Q₁ᵀ = Q₁) (_hQ₁_idem : Q₁ * Q₁ = Q₁)
    (_hQ₂_symm : Q₂ᵀ = Q₂) (hQ₂_idem : Q₂ * Q₂ = Q₂)
    (hclose : ∀ v : Fin N → ℝ,
      dotProduct ((Q₂ - Q₁).mulVec v) ((Q₂ - Q₁).mulVec v) ≤ (1 / 2 : ℝ) ^ 2 * dotProduct v v)
    (B₁ : Matrix (Fin N) (Fin r) ℝ)
    (hB₁_iso : B₁ᵀ * B₁ = 1) (hB₁_im : Q₁ * B₁ = B₁) :
    ∃ B₂ : Matrix (Fin N) (Fin r) ℝ,
      B₂ᵀ * B₂ = 1 ∧ Q₂ * B₂ = B₂ := by
  let B' : Matrix (Fin N) (Fin r) ℝ := Q₂ * B₁
  let G : Matrix (Fin r) (Fin r) ℝ := B'ᵀ * B'
  have hG_symm : Gᵀ = G := by
    simp only [G, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hG_herm : G.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hG_symm
  -- Lower bound `vᵀ G v ≥ (1/4) ‖v‖²` for all `v`:
  have hG_pos : ∀ v : Fin r → ℝ, v ≠ 0 → 0 < dotProduct v (G.mulVec v) := by
    intro v hv
    have hv_pos : 0 < dotProduct v v := by
      have hne : ∃ k, v k ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      obtain ⟨k, hk⟩ := hne
      exact lt_of_lt_of_le (mul_self_pos.mpr hk)
        (Finset.single_le_sum (f := fun i ↦ v i * v i) (fun i _ ↦ mul_self_nonneg _) (Finset.mem_univ k))
    have hB1v_norm : dotProduct (B₁.mulVec v) (B₁.mulVec v) = dotProduct v v := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hB₁_iso,
        Matrix.one_mulVec, dotProduct_comm]
    have hB'v : dotProduct v (G.mulVec v) = dotProduct (B'.mulVec v) (B'.mulVec v) := by
      dsimp only [G]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    -- `B₁ v = Q₁ (B₁ v)`, so `B' v = B₁ v + (Q₂ - Q₁) (B₁ v)`.
    have hdiff : (Q₂ - Q₁).mulVec (B₁.mulVec v) = B'.mulVec v - B₁.mulVec v := by
      rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hB₁_im]
    have hcl := hclose (B₁.mulVec v)
    rw [hdiff, hB1v_norm] at hcl
    -- Triangle inequality: `‖B₁ v‖ - ‖B' v - B₁ v‖ ≤ ‖B' v‖`, so `‖B' v‖ ≥ (1/2) ‖v‖`.
    have hnorm : ∀ {d : ℕ} (w : Fin d → ℝ), dotProduct w w = ‖WithLp.toLp 2 w‖ ^ 2 := fun w ↦ by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
    rw [hB'v, hnorm]
    rw [hnorm, hnorm] at hcl
    have hsub_le : ‖WithLp.toLp 2 (B₁.mulVec v)‖ - ‖WithLp.toLp 2 (B'.mulVec v - B₁.mulVec v)‖ ≤
        ‖WithLp.toLp 2 (B'.mulVec v)‖ := by
      have ht := norm_sub_le (WithLp.toLp 2 (B'.mulVec v)) (WithLp.toLp 2 (B'.mulVec v - B₁.mulVec v))
      have heq : WithLp.toLp 2 (B'.mulVec v) - WithLp.toLp 2 (B'.mulVec v - B₁.mulVec v) =
          WithLp.toLp 2 (B₁.mulVec v) := by ext k; simp
      rw [heq] at ht; linarith
    have h1 : ‖WithLp.toLp 2 (B₁.mulVec v)‖ = ‖WithLp.toLp 2 v‖ := by
      have hsq : ‖WithLp.toLp 2 (B₁.mulVec v)‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
        rw [← hnorm, ← hnorm, hB1v_norm]
      nlinarith [norm_nonneg (WithLp.toLp 2 (B₁.mulVec v)), norm_nonneg (WithLp.toLp 2 v)]
    have h2 : ‖WithLp.toLp 2 (B'.mulVec v - B₁.mulVec v)‖ ≤ (1 / 2 : ℝ) * ‖WithLp.toLp 2 v‖ := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (B'.mulVec v - B₁.mulVec v)), norm_nonneg (WithLp.toLp 2 v)]
    have hv_norm_pos : 0 < ‖WithLp.toLp 2 v‖ := by
      rw [hnorm] at hv_pos; nlinarith [norm_nonneg (WithLp.toLp 2 v)]
    nlinarith [norm_nonneg (WithLp.toLp 2 (B'.mulVec v))]
  -- Spectral decomposition of `G`: `G = U * diag(μ) * Uᵀ` with `μ k > 0`.
  let U : Matrix (Fin r) (Fin r) ℝ := hG_herm.eigenvectorUnitary
  let μ : Fin r → ℝ := hG_herm.eigenvalues
  have hU_left : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hG_herm.eigenvectorUnitary
  have hU_right : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hG_herm.eigenvectorUnitary
  have hG_spec : G = U * Matrix.diagonal μ * Uᵀ := by
    have h := hG_herm.spectral_theorem
    simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using h
  have hμ_pos : ∀ k : Fin r, 0 < μ k := fun k ↦ by
    let e_k : Fin r → ℝ := U.mulVec (Pi.single k 1)
    have hek_ne : e_k ≠ 0 := fun h0 ↦ by
      have := congrArg Uᵀ.mulVec h0
      rw [Matrix.mulVec_mulVec, hU_left, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      have h1 := congrFun this k; simp at h1
    have hval : dotProduct e_k (G.mulVec e_k) = μ k := by
      have h1 : G.mulVec e_k = U.mulVec ((Matrix.diagonal μ).mulVec (Pi.single k 1)) := by
        calc G.mulVec e_k
            = (U * Matrix.diagonal μ * Uᵀ * U).mulVec (Pi.single k 1) := by
              dsimp only [e_k]; rw [hG_spec, Matrix.mulVec_mulVec]
          _ = (U * Matrix.diagonal μ).mulVec (Pi.single k 1) := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, hU_left, Matrix.mul_one]
          _ = U.mulVec ((Matrix.diagonal μ).mulVec (Pi.single k 1)) := by
              symm; exact Matrix.mulVec_mulVec _ _ _
      dsimp only [e_k] at h1 ⊢
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hU_left, Matrix.one_mulVec]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply, ite_mul, one_mul, zero_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← hval]; exact hG_pos e_k hek_ne
  let G_inv_sqrt : Matrix (Fin r) (Fin r) ℝ := U * Matrix.diagonal (fun k ↦ (Real.sqrt (μ k))⁻¹) * Uᵀ
  have hGis_symm : G_inv_sqrtᵀ = G_inv_sqrt := by
    simp [G_inv_sqrt, Matrix.transpose_mul, Matrix.mul_assoc]
  have hGis_G_Gis : G_inv_sqrt * G * G_inv_sqrt = 1 := by
    calc G_inv_sqrt * G * G_inv_sqrt
        = U * (Matrix.diagonal (fun k ↦ (Real.sqrt (μ k))⁻¹) * (Uᵀ * U) * Matrix.diagonal μ *
            (Uᵀ * U) * Matrix.diagonal (fun k ↦ (Real.sqrt (μ k))⁻¹)) * Uᵀ := by
          dsimp only [G_inv_sqrt]; rw [hG_spec]; simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k ↦ (Real.sqrt (μ k))⁻¹ * μ k * (Real.sqrt (μ k))⁻¹)) * Uᵀ := by
          rw [hU_left, Matrix.mul_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      _ = U * (1 : Matrix (Fin r) (Fin r) ℝ) * Uᵀ := by
          congr 2; ext a b
          simp only [Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs with h
          · subst h
            have hsq : Real.sqrt (μ a) * Real.sqrt (μ a) = μ a := Real.mul_self_sqrt (hμ_pos a).le
            have hne : Real.sqrt (μ a) ≠ 0 := (Real.sqrt_pos.mpr (hμ_pos a)).ne'
            field_simp [hne]; linarith
          · rfl
      _ = 1 := by rw [Matrix.mul_one, hU_right]
  refine ⟨B' * G_inv_sqrt, ?_, ?_⟩
  · calc (B' * G_inv_sqrt)ᵀ * (B' * G_inv_sqrt)
        = G_inv_sqrtᵀ * (B'ᵀ * B') * G_inv_sqrt := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = G_inv_sqrt * G * G_inv_sqrt := by rw [hGis_symm]
      _ = 1 := hGis_G_Gis
  · calc Q₂ * (B' * G_inv_sqrt)
        = (Q₂ * Q₂) * (B₁ * G_inv_sqrt) := by dsimp only [B']; simp only [Matrix.mul_assoc]
      _ = B' * G_inv_sqrt := by rw [hQ₂_idem]; dsimp only [B']; simp only [Matrix.mul_assoc]

/-- Finite-chain frame transport along a sequence of orthogonal projections `Q 0, Q 1, ..., Q k`
with consecutive operator differences `≤ 1 / 2`. -/
theorem projection_frame_chain {N r : ℕ} (k : ℕ)
    (Q : Fin (k + 1) → Matrix (Fin N) (Fin N) ℝ)
    (hQ_symm : ∀ i, (Q i)ᵀ = Q i)
    (hQ_idem : ∀ i, Q i * Q i = Q i)
    (hclose : ∀ i : Fin k, ∀ v : Fin N → ℝ,
      dotProduct ((Q i.succ - Q i.castSucc).mulVec v) ((Q i.succ - Q i.castSucc).mulVec v) ≤
        (1 / 2 : ℝ) ^ 2 * dotProduct v v)
    (B₀ : Matrix (Fin N) (Fin r) ℝ)
    (hB₀_iso : B₀ᵀ * B₀ = 1) (hB₀_im : Q 0 * B₀ = B₀) :
    ∃ B_end : Matrix (Fin N) (Fin r) ℝ,
      B_endᵀ * B_end = 1 ∧ Q (Fin.last k) * B_end = B_end := by
  induction k with
  | zero => exact ⟨B₀, hB₀_iso, hB₀_im⟩
  | succ k ih =>
    obtain ⟨B_mid, hmid_iso, hmid_im⟩ := ih
      (fun i ↦ Q i.castSucc) (fun i ↦ hQ_symm _) (fun i ↦ hQ_idem _)
      (fun i v ↦ hclose i.castSucc v) (by simpa using hB₀_im)
    exact projection_frame_step (Q (Fin.last k).castSucc) (Q (Fin.last (k + 1)))
      (hQ_symm _) (hQ_idem _) (hQ_symm _) (hQ_idem _)
      (fun v ↦ hclose (Fin.last k) v) B_mid hmid_iso hmid_im

end ProjectionFrameTransfer

end PL
