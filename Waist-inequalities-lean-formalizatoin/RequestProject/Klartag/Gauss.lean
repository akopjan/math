module

public import RequestProject.Klartag.LogConcave

/-!
# The standard Gaussian measure

* `gaussMeasure_eq_map_pi` : `γ_n` is the product of one-dimensional Gaussian measures.
* `γ_n` is a probability measure; its density is continuous, positive and log-concave, and
  `∫ sup_{B(x,1)} φ dx < ∞`.
-/

@[expose] public section

noncomputable section

namespace Klartag

open MeasureTheory Metric Set Filter Topology ProbabilityTheory
open scoped ENNReal

variable {n : ℕ}

theorem continuous_gaussDens (n : ℕ) : Continuous (gaussDens n) := by
  unfold gaussDens; fun_prop

theorem gaussDens_pos (n : ℕ) (x : EE n) : 0 < gaussDens n x := by
  unfold gaussDens; positivity

theorem norm_comb_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y : V)
    (l : ℝ) : ‖(1 - l) • x + l • y‖ ^ 2 =
      (1 - l) * ‖x‖ ^ 2 + l * ‖y‖ ^ 2 - l * (1 - l) * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

theorem norm_comb_sq_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y : V)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    ‖(1 - l) • x + l • y‖ ^ 2 ≤ (1 - l) * ‖x‖ ^ 2 + l * ‖y‖ ^ 2 := by
  rw [norm_comb_sq]
  have : 0 ≤ l * (1 - l) * ‖x - y‖ ^ 2 := by
    have : 0 ≤ 1 - l := by linarith
    positivity
  linarith

theorem integrable_exp_neg_mul_sq_norm {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : EE n => Real.exp (-b * ‖x‖ ^ 2)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne'

theorem integral_gaussDens (n : ℕ) : ∫ x, gaussDens n x = 1 := by
  simp only [gaussDens]
  rw [integral_const_mul]
  have : (fun x : EE n => Real.exp (-‖x‖ ^ 2 / 2)) = fun x => Real.exp (-(1 / 2) * ‖x‖ ^ 2) := by
    funext x; ring_nf
  rw [this, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num : (0 : ℝ) < 1 / 2),
    finrank_euclideanSpace_fin, show Real.pi / (1 / 2) = 2 * Real.pi by ring,
    ← Real.rpow_add (by positivity), show -(n : ℝ) / 2 + n / 2 = 0 by ring, Real.rpow_zero]

theorem integrable_gaussDens (n : ℕ) : Integrable (gaussDens n) :=
  Integrable.of_integral_ne_zero (by rw [integral_gaussDens]; norm_num)

instance (n : ℕ) : IsProbabilityMeasure (gaussMeasure n) := by
  constructor
  rw [gaussMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussDens n)
      (ae_of_all _ fun x => (gaussDens_pos n x).le), integral_gaussDens, ENNReal.ofReal_one]

theorem lintegral_gaussDens (n : ℕ) : ∫⁻ x, ENNReal.ofReal (gaussDens n x) = 1 := by
  have := measure_univ (μ := gaussMeasure n)
  rwa [gaussMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this

theorem gaussDens_toLp (y : Fin n → ℝ) :
    gaussDens n (WithLp.toLp 2 y) = ∏ i, gaussianPDFReal 0 1 (y i) := by
  simp only [gaussDens, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, EuclideanSpace.norm_sq_eq]
  congr 1
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    ring_nf
  · congr 1
    simp only [Real.norm_eq_abs, sq_abs]
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    congr 1; funext i; ring

/-- The Gaussian measure on `ℝⁿ` is the product of one-dimensional Gaussian measures. -/
theorem map_ofLp_gaussMeasure (n : ℕ) :
    (gaussMeasure n).map (WithLp.ofLp (p := 2)) = Measure.pi fun _ : Fin n => gaussianReal 0 1 := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hmeas : Measurable (WithLp.ofLp (p := 2) (V := Fin n → ℝ)) := (PiLp.continuous_ofLp 2 _).measurable
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs), gaussMeasure,
    withDensity_apply _ (hmeas (MeasurableSet.univ_pi hs))]
  have e := PiLp.volume_preserving_toLp (Fin n)
  rw [← e.setLIntegral_comp_preimage_emb (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  have hpre : (WithLp.toLp 2) ⁻¹' (WithLp.ofLp ⁻¹' Set.univ.pi s) = Set.univ.pi s := by
    ext y; simp
  rw [hpre]
  simp_rw [gaussDens_toLp]
  have hint : Integrable (fun y : Fin n → ℝ => ∏ i, (s i).indicator (gaussianPDFReal 0 1) (y i)) := by
    have hI : Integrable (fun y : Fin n → ℝ => ∏ i, gaussianPDFReal 0 1 (y i)) := by
      refine Integrable.of_integral_ne_zero ?_
      rw [volume_pi, integral_fintype_prod_eq_prod]
      simp [integral_gaussianPDFReal_eq_one]
    refine hI.mono ?_ (ae_of_all _ fun y => ?_)
    · exact (Finset.measurable_prod _ fun i _ =>
        ((measurable_gaussianPDFReal 0 1).indicator (hs i)).comp (measurable_pi_apply i))
        |>.aestronglyMeasurable
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ =>
        indicator_nonneg (fun x _ => gaussianPDFReal_nonneg 0 1 x) _),
        abs_of_nonneg (Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 _)]
      exact Finset.prod_le_prod₀ (fun i _ => indicator_nonneg (fun x _ =>
        gaussianPDFReal_nonneg 0 1 x) _) fun i _ =>
        indicator_le_self' (fun x _ => gaussianPDFReal_nonneg 0 1 x) _
  have hind : ∀ y : Fin n → ℝ, (Set.univ.pi s).indicator (fun y => ∏ i, gaussianPDFReal 0 1 (y i)) y
      = ∏ i, (s i).indicator (gaussianPDFReal 0 1) (y i) := by
    intro y
    by_cases hy : y ∈ Set.univ.pi s
    · rw [indicator_of_mem hy]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hy i (mem_univ i)) _).symm
    · rw [indicator_of_notMem hy]
      simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hy
      obtain ⟨i, hi⟩ := hy
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have : (Set.univ.pi s).indicator (fun y : Fin n → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (y i)))
      = fun y => ENNReal.ofReal (∏ i, (s i).indicator (gaussianPDFReal 0 1) (y i)) := by
    funext y
    rw [← hind y]
    by_cases hy : y ∈ Set.univ.pi s
    · simp [indicator_of_mem hy]
    · simp [indicator_of_notMem hy]
  rw [this, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y =>
    Finset.prod_nonneg fun i _ => indicator_nonneg (fun x _ => gaussianPDFReal_nonneg 0 1 x) _),
    volume_pi, integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg (fun i _ =>
      integral_nonneg fun x => indicator_nonneg (fun x _ => gaussianPDFReal_nonneg 0 1 x) _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_apply_eq_integral _ one_ne_zero, integral_indicator (hs i)]

/-- The Gaussian measure on `ℝⁿ` is the product of one-dimensional Gaussian measures. -/
theorem gaussMeasure_eq_map_pi (n : ℕ) :
    gaussMeasure n = (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (WithLp.toLp 2) := by
  rw [← map_ofLp_gaussMeasure, Measure.map_map (PiLp.continuous_toLp 2 _).measurable
    (PiLp.continuous_ofLp 2 _).measurable]
  have : (WithLp.toLp 2 ∘ WithLp.ofLp : EE n → EE n) = id := funext fun x => by simp
  rw [this, Measure.map_id]

theorem logConcave_gaussDens (n : ℕ) : LogConcave (gaussDens n) := by
  intro x y l hl0 hl1
  set c := (2 * Real.pi) ^ (-(n : ℝ) / 2) with hc_def
  have hc : 0 < c := by positivity
  simp only [gaussDens, ← hc_def]
  rw [Real.mul_rpow hc.le (Real.exp_pos _).le, Real.mul_rpow hc.le (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul]
  calc c ^ (1 - l) * Real.exp (-‖x‖ ^ 2 / 2 * (1 - l)) * (c ^ l * Real.exp (-‖y‖ ^ 2 / 2 * l))
      = (c ^ (1 - l) * c ^ l) * Real.exp (-‖x‖ ^ 2 / 2 * (1 - l) + -‖y‖ ^ 2 / 2 * l) := by
        rw [Real.exp_add]; ring
    _ = c * Real.exp (-((1 - l) * ‖x‖ ^ 2 + l * ‖y‖ ^ 2) / 2) := by
        rw [← Real.rpow_add hc, sub_add_cancel, Real.rpow_one]
        ring_nf
    _ ≤ _ := by
        gcongr
        exact norm_comb_sq_le x y hl0.le hl1.le

theorem lintegral_supB_gaussDens_lt_top (n : ℕ) : ∫⁻ x, supB (gaussDens n) 1 x < ⊤ := by
  set c := (2 * Real.pi) ^ (-(n : ℝ) / 2)
  have hc : 0 < c := by positivity
  have hle : ∀ x : EE n, supB (gaussDens n) 1 x ≤
      ENNReal.ofReal (c * Real.exp (1 / 2) * Real.exp (-(1 / 4) * ‖x‖ ^ 2)) := by
    intro x
    refine iSup₂_le fun y hy => ENNReal.ofReal_le_ofReal ?_
    simp only [gaussDens]
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    have h1 : ‖x‖ ≤ ‖y‖ + 1 := by
      have := mem_closedBall.1 hy
      rw [dist_eq_norm] at this
      calc ‖x‖ = ‖y - (y - x)‖ := by abel_nf
        _ ≤ ‖y‖ + ‖y - x‖ := norm_sub_le _ _
        _ ≤ ‖y‖ + 1 := by linarith
    have h2 : ‖x‖ ^ 2 ≤ (‖y‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) h1 2
    nlinarith [sq_nonneg (‖y‖ - 1)]
  refine (lintegral_mono hle).trans_lt ?_
  have hI : Integrable (fun x : EE n => c * Real.exp (1 / 2) * Real.exp (-(1 / 4) * ‖x‖ ^ 2)) :=
    (integrable_exp_neg_mul_sq_norm (by norm_num)).const_mul _
  exact hI.lintegral_lt_top

end Klartag

end
