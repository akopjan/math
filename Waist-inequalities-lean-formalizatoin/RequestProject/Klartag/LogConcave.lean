module

public import RequestProject.Klartag.Defs
public import RequestProject.Waist.BrunnMinkowski

/-!
# Log-concave densities: smoothing and the Prékopa step

* `supB φ δ`, `infB φ δ` : the functions `φ^δ(x) = sup_{B(x,δ)} φ` and `φ_δ(x) = inf_{B(x,δ)} φ`
  of Klartag's Lemma 4.1; they are log-concave when `φ` is (`logConcaveE_supB`,
  `logConcaveE_infB`).
* `exists_smoothing` : Klartag's Lemma 4.1 for a continuous density `φ` with `∫ φ^1 < ∞`.
* `prekopa_leindler_euclid` : the Prékopa–Leindler inequality on `ℝⁿ`.
* `measure_inter_closedBall_logConcave` : for a log-concave density and a convex set `S`, the
  function `x ↦ μ(S ∩ B(x, r))` is log-concave (the Prékopa step of Klartag's Lemma 4.3).
-/

@[expose] public section

noncomputable section

namespace Klartag

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

variable {n : ℕ}

/-- `φ^δ(x) = sup_{y ∈ B(x,δ)} φ(y)`. -/
def supB (φ : EE n → ℝ) (δ : ℝ) (x : EE n) : ℝ≥0∞ :=
  ⨆ y ∈ closedBall x δ, ENNReal.ofReal (φ y)

/-- `φ_δ(x) = inf_{y ∈ B(x,δ)} φ(y)`. -/
def infB (φ : EE n → ℝ) (δ : ℝ) (x : EE n) : ℝ≥0∞ :=
  ⨅ y ∈ closedBall x δ, ENNReal.ofReal (φ y)

theorem le_supB {φ : EE n → ℝ} {δ : ℝ} {x y : EE n} (h : dist y x ≤ δ) :
    ENNReal.ofReal (φ y) ≤ supB φ δ x :=
  le_iSup₂_of_le y (mem_closedBall.2 h) le_rfl

theorem infB_le {φ : EE n → ℝ} {δ : ℝ} {x y : EE n} (h : dist y x ≤ δ) :
    infB φ δ x ≤ ENNReal.ofReal (φ y) :=
  iInf₂_le_of_le y (mem_closedBall.2 h) le_rfl

theorem infB_le_supB {φ : EE n → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (x : EE n) :
    infB φ δ x ≤ supB φ δ x :=
  (infB_le (x := x) (y := x) (by simpa using hδ)).trans (le_supB (by simpa using hδ))

theorem supB_mono {φ : EE n → ℝ} {δ δ' : ℝ} (h : δ ≤ δ') (x : EE n) :
    supB φ δ x ≤ supB φ δ' x :=
  iSup₂_le fun _ hy => le_supB ((mem_closedBall.1 hy).trans h)

theorem supB_eq (φ : EE n → ℝ) (δ : ℝ) (x : EE n) :
    supB φ δ x = ⨆ v ∈ closedBall (0 : EE n) δ, ENNReal.ofReal (φ (x + v)) := by
  apply le_antisymm
  · refine iSup₂_le fun y hy => le_iSup₂_of_le (y - x) ?_ (by simp)
    simpa [dist_eq_norm] using hy
  · refine iSup₂_le fun v hv => le_supB ?_
    simpa [dist_eq_norm] using hv

theorem infB_eq (φ : EE n → ℝ) (δ : ℝ) (x : EE n) :
    infB φ δ x = ⨅ v ∈ closedBall (0 : EE n) δ, ENNReal.ofReal (φ (x + v)) := by
  apply le_antisymm
  · refine le_iInf₂ fun v hv => infB_le ?_
    simpa [dist_eq_norm] using hv
  · refine le_iInf₂ fun y hy => iInf₂_le_of_le (y - x) ?_ (by simp)
    simpa [dist_eq_norm] using hy

theorem lowerSemicontinuous_supB {φ : EE n → ℝ} (hφ : Continuous φ) (δ : ℝ) :
    LowerSemicontinuous (supB φ δ) := by
  have : supB φ δ = fun x => ⨆ v ∈ closedBall (0 : EE n) δ, ENNReal.ofReal (φ (x + v)) :=
    funext (supB_eq φ δ)
  rw [this]
  refine lowerSemicontinuous_iSup fun v => lowerSemicontinuous_iSup fun _ => ?_
  exact (ENNReal.continuous_ofReal.comp (hφ.comp (continuous_id.add continuous_const))).lowerSemicontinuous

theorem upperSemicontinuous_infB {φ : EE n → ℝ} (hφ : Continuous φ) (δ : ℝ) :
    UpperSemicontinuous (infB φ δ) := by
  have : infB φ δ = fun x => ⨅ v ∈ closedBall (0 : EE n) δ, ENNReal.ofReal (φ (x + v)) :=
    funext (infB_eq φ δ)
  rw [this]
  refine upperSemicontinuous_iInf fun v => upperSemicontinuous_iInf fun _ => ?_
  exact (ENNReal.continuous_ofReal.comp (hφ.comp (continuous_id.add continuous_const))).upperSemicontinuous

theorem measurable_supB {φ : EE n → ℝ} (hφ : Continuous φ) (δ : ℝ) :
    Measurable (supB φ δ) :=
  (lowerSemicontinuous_supB hφ δ).measurable

theorem measurable_infB {φ : EE n → ℝ} (hφ : Continuous φ) (δ : ℝ) :
    Measurable (infB φ δ) :=
  (upperSemicontinuous_infB hφ δ).measurable

theorem dist_convex_comb_le {x y a b : EE n} {l δ : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (ha : dist a x ≤ δ) (hb : dist b y ≤ δ) :
    dist ((1 - l) • a + l • b) ((1 - l) • x + l • y) ≤ δ := by
  rw [dist_eq_norm]
  have : (1 - l) • a + l • b - ((1 - l) • x + l • y) = (1 - l) • (a - x) + l • (b - y) := by
    simp only [smul_sub]; abel
  rw [this]
  calc ‖(1 - l) • (a - x) + l • (b - y)‖ ≤ ‖(1 - l) • (a - x)‖ + ‖l • (b - y)‖ := norm_add_le _ _
    _ = (1 - l) * dist a x + l * dist b y := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hl0,
          dist_eq_norm, dist_eq_norm]
    _ ≤ (1 - l) * δ + l * δ := by gcongr; linarith
    _ = δ := by ring

theorem ofReal_logConcave {V : Type*} [AddCommGroup V] [Module ℝ V] {φ : V → ℝ}
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ : LogConcave φ) (x y : V) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    ENNReal.ofReal (φ x) ^ (1 - l) * ENNReal.ofReal (φ y) ^ l ≤
      ENNReal.ofReal (φ ((1 - l) • x + l • y)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (hφ0 x) (by linarith),
    ENNReal.ofReal_rpow_of_nonneg (hφ0 y) hl0.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hφ0 x) _)]
  exact ENNReal.ofReal_le_ofReal (hφ x y l hl0 hl1)

theorem logConcaveE_ofReal {V : Type*} [AddCommGroup V] [Module ℝ V] {φ : V → ℝ}
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ : LogConcave φ) : LogConcaveE fun x => ENNReal.ofReal (φ x) :=
  fun x y _ hl0 hl1 => ofReal_logConcave hφ0 hφ x y hl0 hl1

theorem biSup_rpow {α : Type*} {p : ℝ} (hp : 0 < p) (s : Set α) (f : α → ℝ≥0∞) :
    (⨆ i ∈ s, f i) ^ p = ⨆ i ∈ s, f i ^ p := by
  apply le_antisymm
  · have h : (⨆ i ∈ s, f i) ≤ (⨆ i ∈ s, f i ^ p) ^ (1 / p) := by
      refine iSup₂_le fun i hi => ?_
      calc f i = (f i ^ p) ^ (1 / p) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
        _ ≤ (⨆ i ∈ s, f i ^ p) ^ (1 / p) := by
            gcongr
            exact le_iSup₂_of_le i hi le_rfl
    calc (⨆ i ∈ s, f i) ^ p ≤ ((⨆ i ∈ s, f i ^ p) ^ (1 / p)) ^ p := by gcongr
      _ = ⨆ i ∈ s, f i ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  · exact iSup₂_le fun i hi => by gcongr; exact le_iSup₂_of_le i hi le_rfl

theorem logConcaveE_supB {φ : EE n → ℝ} (hφ0 : ∀ x, 0 ≤ φ x) (hφ : LogConcave φ) (δ : ℝ) :
    LogConcaveE (supB φ δ) := by
  intro x y l hl0 hl1
  have hl1' : 0 < 1 - l := by linarith
  have key : ∀ a ∈ closedBall x δ, ∀ b ∈ closedBall y δ,
      ENNReal.ofReal (φ a) ^ (1 - l) * ENNReal.ofReal (φ b) ^ l ≤
        supB φ δ ((1 - l) • x + l • y) := fun a ha b hb =>
    (ofReal_logConcave hφ0 hφ a b hl0 hl1).trans
      (le_supB (dist_convex_comb_le hl0.le hl1.le ha hb))
  unfold supB
  rw [biSup_rpow hl1', biSup_rpow hl0]
  simp only [ENNReal.iSup_mul, ENNReal.mul_iSup]
  exact iSup₂_le fun b hb => iSup₂_le fun a ha => key a ha b hb

theorem logConcaveE_infB {φ : EE n → ℝ} (hφ0 : ∀ x, 0 ≤ φ x) (hφ : LogConcave φ) (δ : ℝ) :
    LogConcaveE (infB φ δ) := by
  intro x y l hl0 hl1
  refine le_iInf₂ fun c hc => ?_
  set w := c - ((1 - l) • x + l • y)
  have hw : ‖w‖ ≤ δ := by simpa [w, dist_eq_norm] using hc
  have hc' : c = (1 - l) • (x + w) + l • (y + w) := by
    simp only [w, smul_add, smul_sub]
    module
  have h1 : infB φ δ x ≤ ENNReal.ofReal (φ (x + w)) := infB_le (by simpa [dist_eq_norm] using hw)
  have h2 : infB φ δ y ≤ ENNReal.ofReal (φ (y + w)) := infB_le (by simpa [dist_eq_norm] using hw)
  calc infB φ δ x ^ (1 - l) * infB φ δ y ^ l
      ≤ ENNReal.ofReal (φ (x + w)) ^ (1 - l) * ENNReal.ofReal (φ (y + w)) ^ l := by
        gcongr
        · linarith
    _ ≤ ENNReal.ofReal (φ c) := by
        rw [hc']; exact ofReal_logConcave hφ0 hφ _ _ hl0 hl1

/-- **Klartag's Lemma 4.1** (for a continuous density): for every `ε > 0` there is
`δ ∈ (0, ε)` with `∫_A φ^δ ≤ ε + ∫_A φ_δ` for every set `A`. -/
theorem exists_smoothing {φ : EE n → ℝ} (hφc : Continuous φ)
    (hdom : ∫⁻ x, supB φ 1 x < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Ioo 0 ε, ∀ A : Set (EE n),
      ∫⁻ x in A, supB φ δ x ≤ ENNReal.ofReal ε + ∫⁻ x in A, infB φ δ x := by
  set δs : ℕ → ℝ := fun k => min (ε / 2) 1 / (k + 1) with hδs
  have hδpos : ∀ k, 0 < δs k := fun k => by
    have : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
    positivity
  have hδle : ∀ k, δs k ≤ min (ε / 2) 1 := fun k => by
    have : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
    exact div_le_self this.le (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
  set D : ℕ → EE n → ℝ≥0∞ := fun k x => supB φ (δs k) x - infB φ (δs k) x with hD
  have hDm : ∀ k, Measurable (D k) := fun k =>
    (measurable_supB hφc _).sub (measurable_infB hφc _)
  have hDle : ∀ k x, D k x ≤ supB φ 1 x := fun k x =>
    tsub_le_self.trans (supB_mono ((hδle k).trans (min_le_right _ _)) x)
  have hDlim : ∀ x, Tendsto (fun k => D k x) atTop (𝓝 0) := by
    intro x
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    rcases eq_or_ne η ⊤ with rfl | hηt
    · exact Eventually.of_forall fun _ => le_top
    have hη' : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηt
    obtain ⟨ρ, hρ, hball⟩ := Metric.continuous_iff.1 hφc x (η.toReal / 2) (by linarith)
    have hδt : Tendsto δs atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (min (ε / 2) 1)
      rw [mul_zero] at this
      refine this.congr fun k => ?_
      rw [hδs]
      ring
    filter_upwards [hδt.eventually (gt_mem_nhds hρ)] with k hk
    have hup : supB φ (δs k) x ≤ ENNReal.ofReal (φ x + η.toReal / 2) := by
      refine iSup₂_le fun y hy => ENNReal.ofReal_le_ofReal ?_
      have := hball y ((mem_closedBall.1 hy).trans_lt hk)
      rw [Real.dist_eq] at this
      linarith [abs_lt.1 this]
    have hlo : ENNReal.ofReal (φ x - η.toReal / 2) ≤ infB φ (δs k) x := by
      refine le_iInf₂ fun y hy => ENNReal.ofReal_le_ofReal ?_
      have := hball y ((mem_closedBall.1 hy).trans_lt hk)
      rw [Real.dist_eq] at this
      linarith [abs_lt.1 this]
    calc D k x ≤ ENNReal.ofReal (φ x + η.toReal / 2) - ENNReal.ofReal (φ x - η.toReal / 2) :=
          tsub_le_tsub hup hlo
      _ ≤ ENNReal.ofReal ((φ x + η.toReal / 2) - (φ x - η.toReal / 2)) := by
          rw [tsub_le_iff_right]
          calc ENNReal.ofReal (φ x + η.toReal / 2)
              = ENNReal.ofReal ((φ x + η.toReal / 2) - (φ x - η.toReal / 2) +
                  (φ x - η.toReal / 2)) := by ring_nf
            _ ≤ _ := ENNReal.ofReal_add_le
      _ = η := by
          rw [show (φ x + η.toReal / 2) - (φ x - η.toReal / 2) = η.toReal by ring,
            ENNReal.ofReal_toReal hηt]
  have hconv : Tendsto (fun k => ∫⁻ x, D k x) atTop (𝓝 (∫⁻ _x : EE n, 0)) :=
    tendsto_lintegral_of_dominated_convergence (supB φ 1) hDm (fun k => Eventually.of_forall
      (hDle k)) hdom.ne (Eventually.of_forall hDlim)
  rw [lintegral_zero] at hconv
  obtain ⟨k, hk⟩ := (hconv.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨δs k, ⟨hδpos k, (hδle k).trans_lt ((min_le_left _ _).trans_lt (by linarith))⟩,
    fun A => ?_⟩
  calc ∫⁻ x in A, supB φ (δs k) x ≤ ∫⁻ x in A, (infB φ (δs k) x + D k x) :=
        lintegral_mono fun x => le_add_tsub
    _ = (∫⁻ x in A, infB φ (δs k) x) + ∫⁻ x in A, D k x :=
        lintegral_add_left (measurable_infB hφc _) _
    _ ≤ (∫⁻ x in A, infB φ (δs k) x) + ∫⁻ x, D k x := by
        gcongr; exact Measure.restrict_le_self
    _ ≤ (∫⁻ x in A, infB φ (δs k) x) + ENNReal.ofReal ε := by gcongr
    _ = _ := by rw [add_comm]

/-- The Prékopa–Leindler inequality on `ℝⁿ`. -/
theorem prekopa_leindler_euclid {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    {f g h : EE n → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (H : ∀ x y, f x ^ (1 - l) * g y ^ l ≤ h ((1 - l) • x + l • y)) :
    (∫⁻ x, f x) ^ (1 - l) * (∫⁻ x, g x) ^ l ≤ ∫⁻ x, h x := by
  have e := PiLp.volume_preserving_toLp (Fin n)
  rw [← e.lintegral_comp hf, ← e.lintegral_comp hg, ← e.lintegral_comp hh]
  refine Waist.prekopa_leindler_pi hl0 hl1 n (hf.comp e.measurable) (hg.comp e.measurable)
    (hh.comp e.measurable) fun x y => ?_
  have := H (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  simpa using this

/-- **Prékopa step**: for a log-concave density `ρ` and a convex set `S`, the mass of closed balls
`x ↦ μ(S ∩ B(x, r))` is log-concave. -/
theorem measure_inter_closedBall_logConcave {ρ : EE n → ℝ≥0∞} (hρm : Measurable ρ)
    (hρ : LogConcaveE ρ) {S : Set (EE n)} (hSm : MeasurableSet S) (hSc : Convex ℝ S)
    (x y : EE n) (r : ℝ) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    (∫⁻ z in S ∩ closedBall x r, ρ z) ^ (1 - l) * (∫⁻ z in S ∩ closedBall y r, ρ z) ^ l ≤
      ∫⁻ z in S ∩ closedBall ((1 - l) • x + l • y) r, ρ z := by
  have hA : MeasurableSet (S ∩ closedBall x r) := hSm.inter measurableSet_closedBall
  have hB : MeasurableSet (S ∩ closedBall y r) := hSm.inter measurableSet_closedBall
  have hC : MeasurableSet (S ∩ closedBall ((1 - l) • x + l • y) r) :=
    hSm.inter measurableSet_closedBall
  rw [← lintegral_indicator hA, ← lintegral_indicator hB, ← lintegral_indicator hC]
  refine prekopa_leindler_euclid hl0 hl1 (hρm.indicator hA) (hρm.indicator hB)
    (hρm.indicator hC) fun u v => ?_
  by_cases hu : u ∈ S ∩ closedBall x r
  · by_cases hv : v ∈ S ∩ closedBall y r
    · have hw : (1 - l) • u + l • v ∈ S ∩ closedBall ((1 - l) • x + l • y) r :=
        ⟨hSc hu.1 hv.1 (by linarith) hl0.le (by ring),
          mem_closedBall.2 (dist_convex_comb_le hl0.le hl1.le hu.2 hv.2)⟩
      rw [indicator_of_mem hu, indicator_of_mem hv, indicator_of_mem hw]
      exact hρ u v l hl0 hl1
    · rw [indicator_of_notMem hv, ENNReal.zero_rpow_of_pos hl0, mul_zero]
      exact zero_le _
  · rw [indicator_of_notMem hu, ENNReal.zero_rpow_of_pos (by linarith), zero_mul]
    exact zero_le _

theorem min_le_measure_inter_closedBall {ρ : EE n → ℝ≥0∞} (hρm : Measurable ρ)
    (hρ : LogConcaveE ρ) {S : Set (EE n)} (hSm : MeasurableSet S) (hSc : Convex ℝ S)
    (x y : EE n) (r : ℝ) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    min (∫⁻ z in S ∩ closedBall x r, ρ z) (∫⁻ z in S ∩ closedBall y r, ρ z) ≤
      ∫⁻ z in S ∩ closedBall ((1 - l) • x + l • y) r, ρ z := by
  rcases hl0.eq_or_lt with rfl | hl0'
  · simp
  rcases hl1.eq_or_lt with rfl | hl1'
  · simp
  set a := ∫⁻ z in S ∩ closedBall x r, ρ z
  set b := ∫⁻ z in S ∩ closedBall y r, ρ z
  calc min a b = min a b ^ (1 - l) * min a b ^ l := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hl0, sub_add_cancel,
          ENNReal.rpow_one]
    _ ≤ a ^ (1 - l) * b ^ l := by
        gcongr
        · linarith
        · exact min_le_left _ _
        · exact min_le_right _ _
    _ ≤ _ := measure_inter_closedBall_logConcave hρm hρ hSm hSc x y r hl0' hl1' 

end Klartag

end
