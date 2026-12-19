module

public import RequestProject.Klartag.Radial

/-!
# The peak property of the Gaussian density (Klartag, Lemma 5.1 and Theorem 5.2)

* `gauss_peak_lemma` (**Lemma 5.1**): a measure on `ℝˡ` with density `e^{-|s|²/2} h(s)`, `h`
  log-concave, has a point `s₀` with `ν(B(s₀, r)) ≥ γ_ℓ(rB) ν(ℝˡ)` for all `r ≥ 0`.  Here `h` is
  upper semicontinuous with bounded support (so that the maximum of the density is attained).
* `peakProperty_gauss` : the Gaussian density has the `(B, ℓ, I)`-peak property with
  `I(r) = γ_ℓ(rB)`.
-/

@[expose] public section

noncomputable section

namespace Klartag

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

/-- `I(r) = γ_ℓ(r B^ℓ)`. -/
def gaussI (ℓ : ℕ) (r : ℝ) : ℝ := (gaussMeasure ℓ (closedBall 0 r)).toReal

theorem ofReal_gaussI (ℓ : ℕ) (r : ℝ) :
    ENNReal.ofReal (gaussI ℓ r) = gaussMeasure ℓ (closedBall 0 r) :=
  ENNReal.ofReal_toReal (measure_ne_top _ _)

theorem gaussI_nonneg (ℓ : ℕ) (r : ℝ) : 0 ≤ gaussI ℓ r := ENNReal.toReal_nonneg

theorem gaussI_le_one (ℓ : ℕ) (r : ℝ) : gaussI ℓ r ≤ 1 := by
  unfold gaussI
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

theorem continuous_gaussI {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : Continuous (gaussI ℓ) := by
  haveI : Nontrivial (EE ℓ) := by
    have : 0 < Module.finrank ℝ (EE ℓ) := by simp; omega
    exact Module.nontrivial_of_finrank_pos this
  have heq : gaussI ℓ = fun r =>
      ∫ x, (closedBall (0 : EE ℓ) r).indicator (fun _ => (1 : ℝ)) x ∂(gaussMeasure ℓ) := by
    funext r; simp [gaussI, integral_indicator measurableSet_closedBall, Measure.real]
  rw [heq, continuous_iff_continuousAt]
  intro r₀
  refine continuousAt_of_dominated (bound := fun _ => 1)
    (Eventually.of_forall fun r => ?_)
    (Eventually.of_forall fun r => Eventually.of_forall fun x => ?_) (integrable_const _) ?_
  · exact aestronglyMeasurable_const.indicator measurableSet_closedBall
  · by_cases h : x ∈ closedBall (0 : EE ℓ) r <;> simp [h]
  · have hs : gaussMeasure ℓ (sphere 0 r₀) = 0 :=
      withDensity_absolutelyContinuous _ _ (Measure.addHaar_sphere volume 0 r₀)
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hs
    by_contra hne
    apply hx
    simp only [mem_sphere_iff_norm, sub_zero] at hne
    rcases lt_or_gt_of_ne hne with h | h
    · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [lt_mem_nhds h] with r hr
      simp [mem_closedBall, hr.le]
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [gt_mem_nhds h] with r hr
      simp [mem_closedBall, not_le.2 hr]

theorem upperSemicontinuous_mul_of_continuous {X : Type*} [TopologicalSpace X] {g h : X → ℝ}
    (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) (hh : UpperSemicontinuous h)
    (hh0 : ∀ x, 0 ≤ h x) : UpperSemicontinuous fun x => g x * h x := by
  intro x y hy
  have hcont : Tendsto (fun η : ℝ => (g x + η) * (h x + η)) (𝓝 0) (𝓝 (g x * h x)) := by
    have : Continuous fun η : ℝ => (g x + η) * (h x + η) := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (gt_mem_nhds hy))
  have hηy : (g x + ε / 2) * (h x + ε / 2) < y :=
    hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  filter_upwards [hh x (h x + ε / 2) (by linarith),
    hg.continuousAt.eventually (gt_mem_nhds (show g x < g x + ε / 2 by linarith))] with x' h1 h2
  calc g x' * h x' ≤ (g x + ε / 2) * h x' := mul_le_mul_of_nonneg_right h2.le (hh0 x')
    _ ≤ (g x + ε / 2) * (h x + ε / 2) :=
        mul_le_mul_of_nonneg_left h1.le (by linarith [hg0 x])
    _ < y := hηy

theorem norm_smul_sphere {ℓ : ℕ} (θ : sphere (0 : EE ℓ) 1) (t : Ioi (0 : ℝ)) :
    ‖t.1 • (θ.1 : EE ℓ)‖ = t.1 := by
  rw [norm_smul, Real.norm_of_nonneg t.2.out.le]
  have : ‖(θ.1 : EE ℓ)‖ = 1 := mem_sphere_zero_iff_norm.1 θ.2
  rw [this, mul_one]

/-- The Gaussian measure of a ball, in polar coordinates. -/
theorem gaussMeasure_closedBall_polar {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (r : ℝ) :
    gaussMeasure ℓ (closedBall 0 r) =
      (∫⁻ t in {t : Ioi (0 : ℝ) | t.1 ≤ r}, ENNReal.ofReal (Real.exp (-t.1 ^ 2 / 2))
          ∂(Measure.volumeIoiPow (ℓ - 1))) /
        ∫⁻ t, ENNReal.ofReal (Real.exp (-t.1 ^ 2 / 2)) ∂(Measure.volumeIoiPow (ℓ - 1)) := by
  set ν := Measure.volumeIoiPow (ℓ - 1)
  set σ := (volume : Measure (EE ℓ)).toSphere
  set S : Set (Ioi (0 : ℝ)) := {t | t.1 ≤ r}
  have hS : MeasurableSet S := measurableSet_le measurable_subtype_coe measurable_const
  set B : Ioi (0 : ℝ) → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (-t.1 ^ 2 / 2))
  have hBm : Measurable B :=
    ENNReal.measurable_ofReal.comp ((by fun_prop : Continuous fun x : ℝ =>
      Real.exp (-x ^ 2 / 2)).measurable.comp measurable_subtype_coe)
  set K : ℝ≥0∞ := ENNReal.ofReal ((2 * Real.pi) ^ (-(ℓ : ℝ) / 2))
  have hgd : ∀ (θ : sphere (0 : EE ℓ) 1) (t : Ioi (0 : ℝ)),
      ENNReal.ofReal (gaussDens ℓ (t.1 • (θ.1 : EE ℓ))) = K * B t := by
    intro θ t
    rw [gaussDens, norm_smul_sphere, ENNReal.ofReal_mul (by positivity)]
  have hgm : Measurable fun x : EE ℓ => ENNReal.ofReal (gaussDens ℓ x) :=
    ENNReal.measurable_ofReal.comp (continuous_gaussDens ℓ).measurable
  -- total mass
  have htot : σ univ * (K * ∫⁻ t, B t ∂ν) = 1 := by
    rw [← lintegral_gaussDens ℓ, lintegral_polar hℓ hgm]
    simp_rw [hgd]
    rw [lintegral_const_mul _ hBm, lintegral_const, mul_comm]
  -- ball
  have hball : gaussMeasure ℓ (closedBall 0 r) = σ univ * (K * ∫⁻ t in S, B t ∂ν) := by
    rw [gaussMeasure, withDensity_apply _ measurableSet_closedBall,
      ← lintegral_indicator measurableSet_closedBall,
      lintegral_polar hℓ (hgm.indicator measurableSet_closedBall)]
    have : ∀ (θ : sphere (0 : EE ℓ) 1) (t : Ioi (0 : ℝ)),
        (closedBall (0 : EE ℓ) r).indicator (fun x => ENNReal.ofReal (gaussDens ℓ x))
          (t.1 • (θ.1 : EE ℓ)) = S.indicator (fun t => K * B t) t := by
      intro θ t
      by_cases ht : t ∈ S
      · have : t.1 • (θ.1 : EE ℓ) ∈ closedBall (0 : EE ℓ) r := by
          rw [mem_closedBall, dist_zero_right, norm_smul_sphere]; exact ht
        rw [indicator_of_mem this, indicator_of_mem ht, hgd]
      · have : t.1 • (θ.1 : EE ℓ) ∉ closedBall (0 : EE ℓ) r := by
          rw [mem_closedBall, dist_zero_right, norm_smul_sphere]; exact ht
        rw [indicator_of_notMem this, indicator_of_notMem ht]
    simp_rw [this]
    rw [lintegral_indicator hS, lintegral_const_mul _ hBm, lintegral_const, mul_comm]
  have hB0 : ∫⁻ t, B t ∂ν ≠ 0 := by
    intro h; rw [h, mul_zero, mul_zero] at htot; exact zero_ne_one htot
  have hBt : ∫⁻ t, B t ∂ν ≠ ⊤ := by
    intro h
    rw [h] at htot
    have hσK : σ univ * K ≠ 0 := by
      intro h0
      rw [← mul_assoc, h0, zero_mul] at htot
      exact zero_ne_one htot
    rw [← mul_assoc, ENNReal.mul_top hσK] at htot
    exact ENNReal.top_ne_one htot
  have hinv : σ univ * K = (∫⁻ t, B t ∂ν)⁻¹ := ENNReal.eq_inv_of_mul_eq_one_left (by
    rw [mul_assoc]; exact htot)
  rw [hball, ← mul_assoc, hinv, ENNReal.div_eq_inv_mul]

/-- Along rays from a maximum point, `t ↦ ρ(s₀ + tθ) e^{t²/2}` is non-increasing. -/
theorem ray_antitone {ℓ : ℕ} {h : EE ℓ → ℝ} (h0 : ∀ s, 0 ≤ h s) (hlc : LogConcave h)
    {s₀ : EE ℓ}
    (hs₀ : ∀ s, Real.exp (-‖s‖ ^ 2 / 2) * h s ≤ Real.exp (-‖s₀‖ ^ 2 / 2) * h s₀)
    {θ : EE ℓ} (hθ : ‖θ‖ = 1) {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) :
    Real.exp (-‖s₀ + u • θ‖ ^ 2 / 2) * h (s₀ + u • θ) * Real.exp (u ^ 2 / 2) ≤
      Real.exp (-‖s₀ + t • θ‖ ^ 2 / 2) * h (s₀ + t • θ) * Real.exp (t ^ 2 / 2) := by
  set c := inner ℝ s₀ θ
  have hnorm : ∀ x : ℝ, ‖s₀ + x • θ‖ ^ 2 = ‖s₀‖ ^ 2 + 2 * (x * c) + x ^ 2 := by
    intro x
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hθ, mul_one, Real.norm_eq_abs,
      sq_abs]
  set E : ℝ → ℝ := fun x => Real.exp (-‖s₀‖ ^ 2 / 2 - x * c) with hE
  set G : ℝ → ℝ := fun x =>
    Real.exp (-‖s₀ + x • θ‖ ^ 2 / 2) * h (s₀ + x • θ) * Real.exp (x ^ 2 / 2) with hG
  have hGE : ∀ x, G x = h (s₀ + x • θ) * E x := by
    intro x
    simp only [hG, hE]
    rw [mul_comm (Real.exp _) (h _), mul_assoc, ← Real.exp_add, hnorm]
    congr 2; ring
  have hE0 : ∀ x, 0 < E x := fun x => Real.exp_pos _
  refine antitone_of_logConcave_ray (G := G) (fun x _ => ?_) (fun a b l ha hb hl0 hl1 => ?_)
    (fun s hs => ?_) ht htu
  · rw [hGE]; exact mul_nonneg (h0 _) (hE0 x).le
  · rw [hGE, hGE, hGE, Real.mul_rpow (h0 _) (hE0 a).le, Real.mul_rpow (h0 _) (hE0 b).le]
    have hEc : E a ^ (1 - l) * E b ^ l = E ((1 - l) * a + l * b) := by
      simp only [hE, ← Real.exp_mul, ← Real.exp_add]
      congr 1; ring
    have hpt : s₀ + ((1 - l) * a + l * b) • θ = (1 - l) • (s₀ + a • θ) + l • (s₀ + b • θ) := by
      module
    calc h (s₀ + a • θ) ^ (1 - l) * E a ^ (1 - l) * (h (s₀ + b • θ) ^ l * E b ^ l)
        = (h (s₀ + a • θ) ^ (1 - l) * h (s₀ + b • θ) ^ l) * (E a ^ (1 - l) * E b ^ l) := by
          ring
      _ ≤ h (s₀ + ((1 - l) * a + l * b) • θ) * E ((1 - l) * a + l * b) := by
          rw [hEc, hpt]
          exact mul_le_mul_of_nonneg_right (hlc _ _ l hl0 hl1) (hE0 _).le
  · have h1 := hs₀ (s₀ + s • θ)
    simp only [hG, zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, Real.exp_zero, mul_one]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- **Klartag's Lemma 5.1.** -/
theorem gauss_peak_lemma {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {h : EE ℓ → ℝ} (h0 : ∀ s, 0 ≤ h s)
    (hlc : LogConcave h) (husc : UpperSemicontinuous h)
    (hb : Bornology.IsBounded (Function.support h)) :
    ∃ s₀ : EE ℓ, ∀ r : ℝ, 0 ≤ r →
      gaussMeasure ℓ (closedBall 0 r) * ∫⁻ s, ENNReal.ofReal (Real.exp (-‖s‖ ^ 2 / 2) * h s) ≤
        ∫⁻ s in closedBall s₀ r, ENNReal.ofReal (Real.exp (-‖s‖ ^ 2 / 2) * h s) := by
  set ρ : EE ℓ → ℝ := fun s => Real.exp (-‖s‖ ^ 2 / 2) * h s with hρ
  have hρ0 : ∀ s, 0 ≤ ρ s := fun s => mul_nonneg (Real.exp_pos _).le (h0 s)
  have hρusc : UpperSemicontinuous ρ :=
    upperSemicontinuous_mul_of_continuous (by fun_prop) (fun s => (Real.exp_pos _).le) husc h0
  have hρm : Measurable ρ := hρusc.measurable
  -- a maximum point of the density
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, ∀ s, ρ s ≤ ρ s₀ := by
    obtain ⟨K, hK⟩ := hb.subset_closedBall 0
    have hKne : (closedBall (0 : EE ℓ) (max K 0)).Nonempty := ⟨0, by simp⟩
    obtain ⟨s₀, -, hmax⟩ :=
      (hρusc.upperSemicontinuousOn _).exists_isMaxOn hKne (isCompact_closedBall _ _)
    refine ⟨s₀, fun s => ?_⟩
    by_cases hs : s ∈ closedBall (0 : EE ℓ) (max K 0)
    · exact hmax hs
    · have : h s = 0 := by
        by_contra hne
        exact hs (closedBall_subset_closedBall (le_max_left _ _) (hK hne))
      simp only [hρ, this, mul_zero]; exact hρ0 s₀
  refine ⟨s₀, fun r hr => ?_⟩
  set σ := (volume : Measure (EE ℓ)).toSphere
  set ν := Measure.volumeIoiPow (ℓ - 1)
  set S : Set (Ioi (0 : ℝ)) := {t | t.1 ≤ r}
  have hS : MeasurableSet S := measurableSet_le measurable_subtype_coe measurable_const
  set B : Ioi (0 : ℝ) → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (-t.1 ^ 2 / 2))
  have hBm : Measurable B :=
    ENNReal.measurable_ofReal.comp ((by fun_prop : Continuous fun x : ℝ =>
      Real.exp (-x ^ 2 / 2)).measurable.comp measurable_subtype_coe)
  set A : sphere (0 : EE ℓ) 1 → Ioi (0 : ℝ) → ℝ≥0∞ :=
    fun θ t => ENNReal.ofReal (ρ (s₀ + t.1 • θ.1))
  have hAm : ∀ θ, Measurable (A θ) := fun θ =>
    ENNReal.measurable_ofReal.comp (hρm.comp (measurable_const.add
      (measurable_subtype_coe.smul measurable_const)))
  set c := (∫⁻ t in S, B t ∂ν) / ∫⁻ t, B t ∂ν
  -- the inequality on each ray
  have hray : ∀ θ, c * ∫⁻ t, A θ t ∂ν ≤ ∫⁻ t in S, A θ t ∂ν := by
    intro θ
    have hθ : ‖(θ.1 : EE ℓ)‖ = 1 := mem_sphere_zero_iff_norm.1 θ.2
    have hAB : ∀ t ∈ S, ∀ u ∉ S, B t * A θ u ≤ A θ t * B u := by
      intro t ht u hu
      have htu : t.1 ≤ u.1 := le_trans ht (le_of_lt (not_le.1 hu))
      have hmono := ray_antitone h0 hlc hs₀ hθ t.2.out.le htu
      simp only [B, A, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (hρ0 _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 : Real.exp (-t.1 ^ 2 / 2) * ρ (s₀ + u.1 • θ.1) =
          Real.exp (-t.1 ^ 2 / 2) * Real.exp (-u.1 ^ 2 / 2) *
            (ρ (s₀ + u.1 • θ.1) * Real.exp (u.1 ^ 2 / 2)) := by
        rw [show Real.exp (-t.1 ^ 2 / 2) * Real.exp (-u.1 ^ 2 / 2) *
            (ρ (s₀ + u.1 • θ.1) * Real.exp (u.1 ^ 2 / 2)) =
            Real.exp (-t.1 ^ 2 / 2) * ρ (s₀ + u.1 • θ.1) *
              (Real.exp (-u.1 ^ 2 / 2) * Real.exp (u.1 ^ 2 / 2)) by ring,
          ← Real.exp_add, show -u.1 ^ 2 / 2 + u.1 ^ 2 / 2 = 0 by ring, Real.exp_zero, mul_one]
      have e2 : ρ (s₀ + t.1 • θ.1) * Real.exp (-u.1 ^ 2 / 2) =
          Real.exp (-t.1 ^ 2 / 2) * Real.exp (-u.1 ^ 2 / 2) *
            (ρ (s₀ + t.1 • θ.1) * Real.exp (t.1 ^ 2 / 2)) := by
        rw [show Real.exp (-t.1 ^ 2 / 2) * Real.exp (-u.1 ^ 2 / 2) *
            (ρ (s₀ + t.1 • θ.1) * Real.exp (t.1 ^ 2 / 2)) =
            ρ (s₀ + t.1 • θ.1) * Real.exp (-u.1 ^ 2 / 2) *
              (Real.exp (-t.1 ^ 2 / 2) * Real.exp (t.1 ^ 2 / 2)) by ring,
          ← Real.exp_add, show -t.1 ^ 2 / 2 + t.1 ^ 2 / 2 = 0 by ring, Real.exp_zero, mul_one]
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left hmono (by positivity)
    have key := radial_ineq (ν := ν) hS (hAm θ) hBm hAB
    rw [← ENNReal.mul_div_right_comm]
    exact ENNReal.div_le_of_le_mul key
  -- polar coordinates for the density, centered at `s₀`
  have hF : Measurable fun u : EE ℓ => ENNReal.ofReal (ρ (s₀ + u)) :=
    ENNReal.measurable_ofReal.comp (hρm.comp (measurable_const.add measurable_id))
  have hleft : ∫⁻ s, ENNReal.ofReal (ρ s) = ∫⁻ θ, ∫⁻ t, A θ t ∂ν ∂σ := by
    rw [← lintegral_add_left_eq_self (fun s => ENNReal.ofReal (ρ s)) s₀]
    exact lintegral_polar hℓ hF
  have hright : ∫⁻ s in closedBall s₀ r, ENNReal.ofReal (ρ s) =
      ∫⁻ θ, ∫⁻ t in S, A θ t ∂ν ∂σ := by
    rw [← lintegral_indicator measurableSet_closedBall,
      ← lintegral_add_left_eq_self _ s₀]
    have hind : ∀ u : EE ℓ, (closedBall s₀ r).indicator (fun s => ENNReal.ofReal (ρ s)) (s₀ + u)
        = (closedBall (0 : EE ℓ) r).indicator (fun u => ENNReal.ofReal (ρ (s₀ + u))) u := by
      intro u
      by_cases hu : u ∈ closedBall (0 : EE ℓ) r
      · have : s₀ + u ∈ closedBall s₀ r := by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; simpa using hu
        rw [indicator_of_mem this, indicator_of_mem hu]
      · have : s₀ + u ∉ closedBall s₀ r := by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; simpa using hu
        rw [indicator_of_notMem this, indicator_of_notMem hu]
    simp_rw [hind]
    rw [lintegral_polar hℓ (hF.indicator measurableSet_closedBall)]
    refine lintegral_congr fun θ => ?_
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ S
    · have : t.1 • (θ.1 : EE ℓ) ∈ closedBall (0 : EE ℓ) r := by
        rw [mem_closedBall, dist_zero_right, norm_smul_sphere]; exact ht
      rw [indicator_of_mem this, indicator_of_mem ht]
    · have : t.1 • (θ.1 : EE ℓ) ∉ closedBall (0 : EE ℓ) r := by
        rw [mem_closedBall, dist_zero_right, norm_smul_sphere]; exact ht
      rw [indicator_of_notMem this, indicator_of_notMem ht]
  change gaussMeasure ℓ (closedBall 0 r) * ∫⁻ s, ENNReal.ofReal (ρ s) ≤
    ∫⁻ s in closedBall s₀ r, ENNReal.ofReal (ρ s)
  rw [gaussMeasure_closedBall_polar hℓ r, hleft, hright]
  exact (lintegral_const_mul_le _ _).trans (lintegral_mono fun θ => hray θ)

/-- The product of two nonnegative log-concave functions is log-concave. -/
theorem LogConcave.mul' {V : Type*} [AddCommGroup V] [Module ℝ V] {g ψ : V → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hg : LogConcave g) (hψ0 : ∀ x, 0 ≤ ψ x) (hψ : LogConcave ψ) :
    LogConcave fun x => g x * ψ x := by
  intro x y l hl0 hl1
  simp only
  rw [Real.mul_rpow (hg0 x) (hψ0 x), Real.mul_rpow (hg0 y) (hψ0 y)]
  calc g x ^ (1 - l) * ψ x ^ (1 - l) * (g y ^ l * ψ y ^ l)
      = (g x ^ (1 - l) * g y ^ l) * (ψ x ^ (1 - l) * ψ y ^ l) := by ring
    _ ≤ g ((1 - l) • x + l • y) * ψ ((1 - l) • x + l • y) := by
        exact mul_le_mul (hg x y l hl0 hl1) (hψ x y l hl0 hl1)
          (mul_nonneg (Real.rpow_nonneg (hψ0 x) _) (Real.rpow_nonneg (hψ0 y) _)) (hg0 _)

/-- `x ↦ C e^{A(x)}` with `A` affine is log-concave. -/
theorem logConcave_const_mul_exp {V : Type*} [AddCommGroup V] [Module ℝ V] {C : ℝ} (hC : 0 < C)
    {A : V → ℝ} (hA : ∀ x y : V, ∀ l : ℝ, A ((1 - l) • x + l • y) = (1 - l) * A x + l * A y) :
    LogConcave fun x => C * Real.exp (A x) := by
  intro x y l hl0 hl1
  simp only
  rw [Real.mul_rpow hC.le (Real.exp_pos _).le, Real.mul_rpow hC.le (Real.exp_pos _).le, hA,
    ← Real.exp_mul, ← Real.exp_mul]
  calc C ^ (1 - l) * Real.exp (A x * (1 - l)) * (C ^ l * Real.exp (A y * l))
      = (C ^ (1 - l) * C ^ l) * Real.exp (A x * (1 - l) + A y * l) := by
        rw [Real.exp_add]; ring
    _ = C * Real.exp ((1 - l) * A x + l * A y) := by
        rw [← Real.rpow_add hC, sub_add_cancel, Real.rpow_one]; ring_nf
    _ ≤ _ := le_rfl

/-- **The Gaussian density has the peak property** (proof of Klartag's Theorem 5.2). -/
theorem peakProperty_gauss {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) : PeakProperty (gaussDens n) ℓ (gaussI ℓ) := by
  intro e ψ hψ0 hψl hψu hψb _ _
  set L := e.linearIsometry
  set a := e 0
  have he : ∀ s, e s = L s + a := fun s => by simpa using e.map_vadd 0 s
  set C : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) with hC_def
  have hC : 0 < C := by positivity
  set A : EE ℓ → ℝ := fun s => -‖a‖ ^ 2 / 2 - inner ℝ (L s) a with hA_def
  set g : EE ℓ → ℝ := fun s => C * Real.exp (A s) with hg_def
  set h : EE ℓ → ℝ := fun s => g s * ψ s with hh_def
  have hg0 : ∀ s, 0 ≤ g s := fun s => by positivity
  have hAaff : ∀ x y : EE ℓ, ∀ l : ℝ, A ((1 - l) • x + l • y) = (1 - l) * A x + l * A y := by
    intro x y l
    simp only [hA_def, map_add, map_smul, inner_add_left, real_inner_smul_left]
    ring
  have hgl : LogConcave g := logConcave_const_mul_exp hC hAaff
  have hh0 : ∀ s, 0 ≤ h s := fun s => mul_nonneg (hg0 s) (hψ0 s)
  have hhl : LogConcave h := LogConcave.mul' hg0 hgl hψ0 hψl
  have hgc : Continuous g := by
    have : Continuous fun s : EE ℓ => inner ℝ (L s) a := L.continuous.inner continuous_const
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.sub this))
  have hhu : UpperSemicontinuous h := upperSemicontinuous_mul_of_continuous hgc hg0 hψu hψ0
  have hhb : Bornology.IsBounded (Function.support h) :=
    hψb.subset fun s hs => fun h0 => hs (by simp [hh_def, h0])
  have hdens : ∀ s, gaussDens n (e s) * ψ s = Real.exp (-‖s‖ ^ 2 / 2) * h s := by
    intro s
    have hn : ‖e s‖ ^ 2 = ‖s‖ ^ 2 + 2 * inner ℝ (L s) a + ‖a‖ ^ 2 := by
      rw [he, norm_add_sq_real, L.norm_map]
    simp only [gaussDens, hh_def, hg_def, hA_def, hn]
    rw [show Real.exp (-‖s‖ ^ 2 / 2) * (C * Real.exp (-‖a‖ ^ 2 / 2 - inner ℝ (L s) a) * ψ s) =
      C * (Real.exp (-‖s‖ ^ 2 / 2) * Real.exp (-‖a‖ ^ 2 / 2 - inner ℝ (L s) a)) * ψ s by ring,
      ← Real.exp_add]
    congr 3
    ring
  obtain ⟨s₀, hs₀⟩ := gauss_peak_lemma hℓ hh0 hhl hhu hhb
  refine ⟨s₀, fun r hr => ?_⟩
  simp_rw [hdens]
  rw [ofReal_gaussI]
  exact hs₀ r hr

end Klartag

end
