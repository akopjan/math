module

public import MathlibImports

@[expose] public section

noncomputable section
open Set Metric MeasureTheory ContinuousLinearMap
open scoped Convolution Topology ContDiff
namespace PL

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Convolution with a probability bump preserves the global Lipschitz
constant, with exact uniform error bounded by the convolution radius
times that constant. No regularity of the input other than Lipschitz
continuity is required. -/
theorem smooth_lipschitz_approximation (μ : Measure E) [μ.IsAddHaarMeasure]
    (U : E → F) (k : NNReal) (hU : LipschitzWith k U)
    (r : ℝ) (hr : 0 < r) :
    ∃ V : E → F, ContDiff ℝ ∞ V ∧ LipschitzWith k V ∧
      ∀ y, dist (V y) (U y) ≤ (k:ℝ)*r := by
  let φ : ContDiffBump (0:E) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let ψ := φ.normed μ
  let V : E → F := ψ ⋆[lsmul ℝ ℝ,μ] U
  have hψ : Continuous ψ := (φ.contDiff_normed (n := 1)).continuous
  have hcont : ContDiff ℝ ∞ V :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hU.continuous.locallyIntegrable
  have hi (x : E) : Integrable (fun z => ψ z • U (x-z)) μ := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact hψ.smul (hU.continuous.comp (continuous_const.sub continuous_id))
    · exact φ.hasCompactSupport_normed.smul_right
  refine ⟨V,hcont,?_,?_⟩
  · rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [dist_eq_norm]
    have hd : V x - V y = ∫ z, ψ z • (U (x-z)-U (y-z)) ∂μ := by
      dsimp [V]
      rw [convolution_def,convolution_def]
      change (∫ z, ψ z • U (x-z) ∂μ) - (∫ z, ψ z • U (y-z) ∂μ) = _
      rw [← integral_sub (hi x) (hi y)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => (smul_sub _ _ _).symm)
    rw [hd]
    have hpt (z : E) : ‖ψ z • (U (x-z)-U (y-z))‖ ≤
        ((k:ℝ)*dist x y) * ψ z := by
      rw [norm_smul, Real.norm_of_nonneg (φ.nonneg_normed z)]
      have hh := hU.dist_le_mul (x-z) (y-z)
      rw [dist_eq_norm,dist_eq_norm,sub_sub_sub_cancel_right] at hh
      rw [dist_eq_norm]
      nlinarith [mul_le_mul_of_nonneg_left hh (φ.nonneg_normed (μ := μ) z)]
    calc
      _ ≤ ∫ z, ‖ψ z • (U (x-z)-U (y-z))‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, ((k:ℝ)*dist x y)*ψ z ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (φ.integrable_normed.const_mul _) (Filter.Eventually.of_forall hpt)
      _ = _ := by rw [integral_const_mul,show (∫ z, ψ z ∂μ) = 1 from φ.integral_normed, mul_one]
  · intro y
    apply φ.dist_normed_convolution_le hU.continuous.aestronglyMeasurable
    intro x hx
    exact (hU.dist_le_mul x y).trans (mul_le_mul_of_nonneg_left (mem_ball.mp hx).le k.coe_nonneg)

/-- A nonexpansive map is approximable on any compact set by globally
smooth strictly short maps. Scaling after convolution loses arbitrarily
little on the prescribed compact set. -/
theorem smooth_strict_short_approximation (μ : Measure E) [μ.IsAddHaarMeasure]
    (U : E → F) (hU : LipschitzWith 1 U) (K : Set E) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (V : E → F) (c : NNReal), c < 1 ∧ ContDiff ℝ ∞ V ∧
      LipschitzWith c V ∧ ∀ y ∈ K, ‖V y-U y‖ < ε := by
  obtain ⟨W,hW,hWlip,herr⟩ := smooth_lipschitz_approximation μ U 1 hU (ε/2) (half_pos hε)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hW.continuous.continuousOn
  let t := min (1/2:ℝ) (ε/(4*(|M|+1)))
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1/2 := min_le_left _ _
  let c : NNReal := ⟨1-t,by linarith⟩
  let V : E → F := fun y => (c:ℝ) • W y
  have hc : c < 1 := by change 1-t < 1; linarith
  refine ⟨V,c,hc,hW.const_smul _,?_,?_⟩
  · rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [dist_eq_norm]
    change ‖(c:ℝ) • W x-(c:ℝ) • W y‖ ≤ _
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg c.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hWlip.dist_le_mul x y) c.coe_nonneg
  · intro y hy
    have hty : t*‖W y‖ ≤ ε/4 := by
      have ht' : t ≤ ε/(4*(|M|+1)) := min_le_right _ _
      have ht'' := (le_div_iff₀ (show 0 < 4*(|M|+1) by positivity)).mp ht'
      have hMW : ‖W y‖ ≤ |M|+1 := by linarith [hM y hy,le_abs_self M]
      nlinarith [mul_le_mul_of_nonneg_left hMW ht.le]
    have hVW : ‖V y-W y‖ = t*‖W y‖ := by
      change ‖(1-t) • W y-W y‖ = _
      rw [sub_smul,one_smul,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_of_nonneg ht.le]
    have hh : ‖W y-U y‖ ≤ ε/2 := by simpa [dist_eq_norm] using herr y
    calc
      ‖V y-U y‖ = ‖(V y-W y)+(W y-U y)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖V y-W y‖+‖W y-U y‖ := norm_add_le _ _
      _ < ε := by linarith

end PL
