module

public import RequestProject.BallWaist.Pieces
public import RequestProject.BallWaist.Defs
public import RequestProject.Waist.Levy
public import RequestProject.Waist.WaistProfile
public import RequestProject.BallWaist.RadialSphere

/-!
# Two facts about the round sphere used in the transfer argument

* `W_shift` — the waist profile `W(r) = vol(𝕊ᵏ + r)` (tube around a great `k`-sphere in `𝕊ⁿ`)
  is asymptotically `vol(𝕊ᵏ) v_{n-k} r^{n-k}`; we need a lower bound which is uniform on a range
  `[r₁, r₀]` of radii and robust under the shift `r ↦ r - ε` and the error term `+ ε`.
* `bad_bound` — in the output of the localization, the pieces whose centers lie close to the
  antipode `-e₀` of the base point have small total volume.
-/

@[expose] public section

noncomputable section

namespace BallWaist

open MeasureTheory Metric Set Filter Topology Waist
open scoped RealInnerProductSpace ENNReal

/-- The distance to the base point `e₀` of `𝕊ⁿ`. -/
def d0 {n : ℕ} (x : Sph n) : ℝ := geoDist x (basePoint n)

/-- The waist profile in polar coordinates around the equatorial `(n-m)`-sphere. -/
theorem waistProfile_formula {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) (r : ℝ) :
    waistProfile n m r = sphereMeasure (n - m) univ * ((m : ℝ≥0∞) * unitBallVol m) *
      ∫⁻ t in Ioo 0 (Real.pi / 2) ∩ Iic r,
        ENNReal.ofReal (Real.cos t ^ (n - m) * Real.sin t ^ (m - 1)) := by
  have h : (n - m + 1) + m = n + 1 := by omega
  have hT := isClosed_tube (isClosed_equator n m) r
  have htube := volume_cone_polar hm hmn h hT (P := Iic r) measurableSet_Iic
    (fun w hw u _ t ht ξ hξ => mem_tube_equator_iff h hw ht.1.le ht.2.le ξ hξ)
  rw [waistProfile, sphereMeasure_eq_volume_cone hT.measurableSet, htube, polarConst]
  have hs : ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ n) = ENNReal.ofReal (1 / (n + 1)) := by
    rw [setLIntegral_ofReal_eq_intervalIntegral zero_le_one
      (continuous_pow n).continuousOn (fun t ht => pow_nonneg ht.1 _) subset_rfl Ioo_subset_Ioc_self, integral_pow]
    simp
  have hB : (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere univ =
      (m : ℝ≥0∞) * unitBallVol m := by
    rw [Measure.toSphere_apply_univ]; simp [unitBallVol]
  rw [hs, hB, show (volume : Measure (EuclideanSpace ℝ (Fin (n - m + 1)))).toSphere =
    sphereMeasure (n - m) from rfl]
  have hn : (n + 1 : ℝ≥0∞) * ENNReal.ofReal (1 / (n + 1)) = 1 := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one]
    rw [show ENNReal.ofReal ((n : ℝ) + 1) = (n + 1 : ℝ≥0∞) by
      rw [ENNReal.ofReal_add (by positivity) zero_le_one]; simp]
    exact ENNReal.mul_div_cancel (by simp) (by simp)
  calc (n + 1 : ℝ≥0∞) * (sphereMeasure (n - m) univ * (↑m * unitBallVol m) *
        ENNReal.ofReal (1 / (↑n + 1)) * ∫⁻ t in Ioo 0 (Real.pi / 2) ∩ Iic r,
          ENNReal.ofReal (Real.cos t ^ (n - m) * Real.sin t ^ (m - 1)))
      = ((n + 1 : ℝ≥0∞) * ENNReal.ofReal (1 / (n + 1))) * (sphereMeasure (n - m) univ *
        (↑m * unitBallVol m) * ∫⁻ t in Ioo 0 (Real.pi / 2) ∩ Iic r,
          ENNReal.ofReal (Real.cos t ^ (n - m) * Real.sin t ^ (m - 1))) := by ring
    _ = _ := by rw [hn, one_mul]

theorem setLIntegral_Ioo_pow (m : ℕ) (hm : 0 < m) {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ t in Ioo 0 s, ENNReal.ofReal (t ^ (m - 1)) = ENNReal.ofReal (s ^ m / m) := by
  rw [setLIntegral_ofReal_eq_intervalIntegral hs (continuous_pow _).continuousOn
    (fun t ht => pow_nonneg ht.1 _) subset_rfl Ioo_subset_Ioc_self,
    Rad.integral_pow_sub_one m hm]

/-- Lower bound for the waist profile: `W(s) ≥ cos^k s · sinc^{n-k-1} s · s^{n-k} vol(𝕊ᵏ) v_{n-k}`
for `0 ≤ s ≤ π/2`. -/
theorem W_lower {n k : ℕ} (hkn : k < n) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ Real.pi / 2) :
    ENNReal.ofReal (Real.cos s ^ k * Real.sinc s ^ (n - k - 1) * s ^ (n - k)) *
      sphereMeasure k univ * unitBallVol (n - k) ≤ waistProfile n (n - k) s := by
  have hm : 0 < n - k := by omega
  rw [waistProfile_formula hm (Nat.sub_le n k), show n - (n - k) = k by omega]
  have hcs : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hs⟩
  have hsinc : 0 ≤ Real.sinc s := by
    rcases hs0.lt_or_eq with h | h
    · rw [Real.sinc_of_ne_zero h.ne']
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hs0 (by linarith [Real.pi_pos]))
        hs0
    · rw [← h, Real.sinc_zero]; exact zero_le_one
  have hJ : ENNReal.ofReal (Real.cos s ^ k * Real.sinc s ^ (n - k - 1)) *
      ENNReal.ofReal (s ^ (n - k) / (n - k : ℕ)) ≤
      ∫⁻ t in Ioo 0 (Real.pi / 2) ∩ Iic s,
        ENNReal.ofReal (Real.cos t ^ k * Real.sin t ^ (n - k - 1)) := by
    rw [← setLIntegral_Ioo_pow (n - k) hm hs0, ← lintegral_const_mul _ (by fun_prop)]
    calc ∫⁻ t in Ioo 0 s, ENNReal.ofReal (Real.cos s ^ k * Real.sinc s ^ (n - k - 1)) *
            ENNReal.ofReal (t ^ (n - k - 1))
          ≤ ∫⁻ t in Ioo 0 s, ENNReal.ofReal (Real.cos t ^ k * Real.sin t ^ (n - k - 1)) := by
            refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : Real.cos s ≤ Real.cos t :=
              Real.cos_le_cos_of_nonneg_of_le_pi ht.1.le (by linarith [Real.pi_pos]) ht.2.le
            have h2 : Real.sinc s * t ≤ Real.sin t :=
              Rad.sinc_mul_le_sin ht.1.le ht.2.le (by linarith [Real.pi_pos])
            have h3 : Real.cos s ^ k ≤ Real.cos t ^ k := pow_le_pow_left₀ hcs h1 k
            have h4 : (Real.sinc s * t) ^ (n - k - 1) ≤ Real.sin t ^ (n - k - 1) :=
              pow_le_pow_left₀ (mul_nonneg hsinc ht.1.le) h2 _
            rw [mul_pow] at h4
            calc Real.cos s ^ k * Real.sinc s ^ (n - k - 1) * t ^ (n - k - 1)
                = Real.cos s ^ k * (Real.sinc s ^ (n - k - 1) * t ^ (n - k - 1)) := by ring
              _ ≤ Real.cos t ^ k * Real.sin t ^ (n - k - 1) :=
                mul_le_mul h3 h4 (mul_nonneg (pow_nonneg hsinc _) (pow_nonneg ht.1.le _))
                  (pow_nonneg (hcs.trans h1) _)
        _ ≤ _ := lintegral_mono_set fun t (ht : t ∈ Ioo 0 s) =>
            show t ∈ Ioo 0 (Real.pi / 2) ∩ Iic s from ⟨⟨ht.1, ht.2.trans_le hs⟩, ht.2.le⟩
  calc ENNReal.ofReal (Real.cos s ^ k * Real.sinc s ^ (n - k - 1) * s ^ (n - k)) *
        sphereMeasure k univ * unitBallVol (n - k)
      = sphereMeasure k univ * ((n - k : ℕ) * unitBallVol (n - k)) *
        (ENNReal.ofReal (Real.cos s ^ k * Real.sinc s ^ (n - k - 1)) *
          ENNReal.ofReal (s ^ (n - k) / (n - k : ℕ))) := by
        have hmR : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        have e : Real.cos s ^ k * Real.sinc s ^ (n - k - 1) * s ^ (n - k) =
            ((n - k : ℕ) : ℝ) * (Real.cos s ^ k * Real.sinc s ^ (n - k - 1) *
              (s ^ (n - k) / ((n - k : ℕ) : ℝ))) := by field_simp
        rw [e, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
        ring
    _ ≤ _ := mul_le_mul' le_rfl hJ

/-- Upper bound for the measure of the neighbourhood of the two poles `±e₀`. -/
theorem W_top_upper {n : ℕ} (hn : 0 < n) {s : ℝ} (hs0 : 0 ≤ s) :
    waistProfile n n s ≤ sphereMeasure 0 univ * ((n : ℝ≥0∞) * unitBallVol n) *
      ENNReal.ofReal (s ^ n) := by
  rw [waistProfile_formula hn le_rfl, Nat.sub_self]
  refine mul_le_mul' le_rfl ?_
  calc ∫⁻ t in Ioo 0 (Real.pi / 2) ∩ Iic s,
        ENNReal.ofReal (Real.cos t ^ 0 * Real.sin t ^ (n - 1))
      ≤ ∫⁻ t in Ioo 0 s, ENNReal.ofReal (t ^ (n - 1)) := by
        calc ∫⁻ t in Ioo 0 (Real.pi / 2) ∩ Iic s,
              ENNReal.ofReal (Real.cos t ^ 0 * Real.sin t ^ (n - 1))
            ≤ ∫⁻ t in Ioo 0 (Real.pi / 2) ∩ Iic s, ENNReal.ofReal (t ^ (n - 1)) := by
              refine setLIntegral_mono' (measurableSet_Ioo.inter measurableSet_Iic)
                fun t ht => ENNReal.ofReal_le_ofReal ?_
              rw [pow_zero, one_mul]
              exact pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.1.le
                (by linarith [ht.1.2, Real.pi_pos])) (Real.sin_le ht.1.1.le) _
          _ ≤ ∫⁻ t in Ioc 0 s, ENNReal.ofReal (t ^ (n - 1)) :=
              lintegral_mono_set fun t ht => ⟨ht.1.1, ht.2⟩
          _ = _ := (setLIntegral_congr Ioo_ae_eq_Ioc).symm
    _ = ENNReal.ofReal (s ^ n / n) := setLIntegral_Ioo_pow n hn hs0
    _ ≤ ENNReal.ofReal (s ^ n) := ENNReal.ofReal_le_ofReal
        (div_le_self (pow_nonneg hs0 _) (by exact_mod_cast hn))

/-- Uniform asymptotic lower bound for the waist profile. -/
theorem W_shift {n k : ℕ} (hkn : k < n) {ω : ℝ} (hω : 0 < ω) :
    ∃ r₀ > 0, ∀ r₁ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ r, r₁ ≤ r → r ≤ r₀ →
      ENNReal.ofReal ((1 - ω) * r ^ (n - k)) * sphereMeasure k univ * unitBallVol (n - k) +
        ENNReal.ofReal ε ≤ waistProfile n (n - k) (r - ε) := by
  set ω' := min ω (1 / 2) with hω'_def
  have hω' : 0 < ω' := lt_min hω (by norm_num)
  have hω'1 : ω' ≤ 1 / 2 := min_le_right _ _
  have hω'ω : ω' ≤ ω := min_le_left _ _
  set c : ℝ → ℝ := fun s => Real.cos s ^ k * Real.sinc s ^ (n - k - 1) with hc_def
  have hcc : Continuous c := by
    simp only [hc_def]
    exact (Real.continuous_cos.pow _).mul (Real.continuous_sinc.pow _)
  have hc0 : c 0 = 1 := by simp [hc_def]
  obtain ⟨δ, hδ, hcδ⟩ : ∃ δ > 0, ∀ s : ℝ, |s| < δ → 1 - ω' / 3 < c s := by
    have := hcc.continuousAt.eventually
      (lt_mem_nhds (show 1 - ω' / 3 < c 0 by rw [hc0]; linarith))
    rcases Metric.eventually_nhds_iff.1 this with ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun s hs => h (by rwa [Real.dist_eq, sub_zero])⟩
  refine ⟨min (δ / 2) 1, lt_min (by positivity) one_pos, ?_⟩
  intro r₁ hr₁
  have hσk0 : sphereMeasure k univ ≠ 0 := sphereMeasure_univ_ne_zero
  have hv0 : unitBallVol (n - k) ≠ 0 :=
    (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin (n - k))) one_pos).ne'
  have hWt : sphereMeasure k univ * unitBallVol (n - k) ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) measure_ball_lt_top.ne
  set Wsr := (sphereMeasure k univ * unitBallVol (n - k)).toReal with hWsr_def
  have hWsr : 0 < Wsr := ENNReal.toReal_pos (mul_ne_zero hσk0 hv0) hWt
  have hpow : ∀ᶠ ε in 𝓝 (0 : ℝ), 1 - ω' / 3 < (1 - ε / r₁) ^ (n - k) := by
    have hcont : Continuous fun ε : ℝ => (1 - ε / r₁) ^ (n - k) := by fun_prop
    exact hcont.continuousAt.eventually (lt_mem_nhds (by simp; linarith))
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < min r₁ (ω' / 3 * Wsr * r₁ ^ (n - k)) :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT (lt_min hr₁ (by positivity))) fun ε h => h.2
  filter_upwards [hsmall, hpow.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with ε hε hεp hε0
  intro r hr₁r hrr₀
  have hε0' : 0 < ε := hε0
  have hεr₁ : ε < r₁ := hε.trans_le (min_le_left _ _)
  have hεW : ε ≤ ω' / 3 * Wsr * r₁ ^ (n - k) := (hε.trans_le (min_le_right _ _)).le
  have hrpos : 0 < r := hr₁.trans_le hr₁r
  have hs0 : 0 < r - ε := by linarith
  have hsr₀ : r - ε ≤ min (δ / 2) 1 := by linarith
  have hsπ : r - ε ≤ Real.pi / 2 :=
    hsr₀.trans ((min_le_right _ _).trans (by linarith [Real.pi_gt_three]))
  have hcs : 1 - ω' / 3 < c (r - ε) :=
    hcδ _ (by rw [abs_of_pos hs0]; linarith [min_le_left (δ / 2) 1])
  have hW := W_lower hkn hs0.le hsπ
  refine le_trans ?_ hW
  have hsm : (1 - ω' / 3) * r ^ (n - k) ≤ (r - ε) ^ (n - k) := by
    have hq : ε / r₁ < 1 := (div_lt_one hr₁).2 hεr₁
    have h1 : 1 - ε / r₁ ≤ (r - ε) / r := by
      rw [le_div_iff₀ hrpos]
      have : ε ≤ ε / r₁ * r := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hr₁]; nlinarith
      nlinarith
    have h2 : (1 - ε / r₁) ^ (n - k) ≤ ((r - ε) / r) ^ (n - k) :=
      pow_le_pow_left₀ (by linarith) h1 _
    rw [div_pow, le_div_iff₀ (pow_pos hrpos _)] at h2
    have h3 := mul_le_mul_of_nonneg_right hεp.le (pow_nonneg hrpos.le (n - k))
    linarith
  have hreal : (1 - ω') * r ^ (n - k) + ε / Wsr ≤ c (r - ε) * (r - ε) ^ (n - k) := by
    have hr1m : r₁ ^ (n - k) ≤ r ^ (n - k) := pow_le_pow_left₀ hr₁.le hr₁r _
    have h1 : ε / Wsr ≤ ω' / 3 * r ^ (n - k) := by
      rw [div_le_iff₀ hWsr]
      have h4 : ω' / 3 * Wsr * r₁ ^ (n - k) ≤ ω' / 3 * Wsr * r ^ (n - k) :=
        mul_le_mul_of_nonneg_left hr1m (by positivity)
      calc ε ≤ ω' / 3 * Wsr * r ^ (n - k) := hεW.trans h4
        _ = ω' / 3 * r ^ (n - k) * Wsr := by ring
    have hrm := pow_pos hrpos (n - k)
    have h2 : (1 - ω' / 3) * ((1 - ω' / 3) * r ^ (n - k)) ≤ c (r - ε) * (r - ε) ^ (n - k) :=
      mul_le_mul hcs.le hsm (by nlinarith) (by linarith)
    have h5 : (1 - ω') * r ^ (n - k) + ω' / 3 * r ^ (n - k) ≤
        (1 - ω' / 3) * ((1 - ω' / 3) * r ^ (n - k)) := by
      have : 0 ≤ ω' ^ 2 / 9 * r ^ (n - k) := by positivity
      nlinarith
    linarith
  have hrm := pow_pos hrpos (n - k)
  have hofε : ENNReal.ofReal ε = ENNReal.ofReal (ε / Wsr) *
      (sphereMeasure k univ * unitBallVol (n - k)) := by
    rw [← ENNReal.ofReal_toReal hWt, ← hWsr_def, ← ENNReal.ofReal_mul (by positivity),
      div_mul_cancel₀ _ hWsr.ne']
  calc ENNReal.ofReal ((1 - ω) * r ^ (n - k)) * sphereMeasure k univ * unitBallVol (n - k) +
        ENNReal.ofReal ε
      ≤ ENNReal.ofReal ((1 - ω') * r ^ (n - k)) * (sphereMeasure k univ * unitBallVol (n - k)) +
        ENNReal.ofReal (ε / Wsr) * (sphereMeasure k univ * unitBallVol (n - k)) := by
        rw [hofε, mul_assoc]
        gcongr
    _ = ENNReal.ofReal ((1 - ω') * r ^ (n - k) + ε / Wsr) *
        (sphereMeasure k univ * unitBallVol (n - k)) := by
        rw [ENNReal.ofReal_add (by nlinarith) (by positivity), add_mul]
    _ ≤ ENNReal.ofReal (c (r - ε) * (r - ε) ^ (n - k)) *
        (sphereMeasure k univ * unitBallVol (n - k)) := by gcongr
    _ = _ := by simp only [hc_def]; exact (mul_assoc _ _ _).symm

/-- The neighbourhood of `±e₀` is small compared with the waist profile. -/
theorem cap_le_W {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) {β : ℝ} (hβ : 0 < β) :
    ∃ θ₀ > 0, ∀ θ', 0 < θ' → θ' ≤ θ₀ →
      waistProfile n n (3 * θ') ≤ ENNReal.ofReal β * waistProfile n (n - k) θ' := by
  have hn : 0 < n := by omega
  set A := sphereMeasure 0 univ * ((n : ℝ≥0∞) * unitBallVol n) with hA_def
  have hAt : A ≠ ⊤ := ENNReal.mul_ne_top (measure_ne_top _ _)
    (ENNReal.mul_ne_top (by simp) measure_ball_lt_top.ne)
  set Ar := A.toReal with hAr_def
  have hAr : 0 ≤ Ar := ENNReal.toReal_nonneg
  have hσk0 : sphereMeasure k univ ≠ 0 := sphereMeasure_univ_ne_zero
  have hv0 : unitBallVol (n - k) ≠ 0 :=
    (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin (n - k))) one_pos).ne'
  have hWt : sphereMeasure k univ * unitBallVol (n - k) ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) measure_ball_lt_top.ne
  set Wsr := (sphereMeasure k univ * unitBallVol (n - k)).toReal with hWsr_def
  have hWsr : 0 < Wsr := ENNReal.toReal_pos (mul_ne_zero hσk0 hv0) hWt
  set c : ℝ → ℝ := fun s => Real.cos s ^ k * Real.sinc s ^ (n - k - 1) with hc_def
  have hcc : Continuous c := by
    simp only [hc_def]
    exact (Real.continuous_cos.pow _).mul (Real.continuous_sinc.pow _)
  have hc0 : c 0 = 1 := by simp [hc_def]
  obtain ⟨δ, hδ, hcδ⟩ : ∃ δ > 0, ∀ s : ℝ, |s| < δ → 1 / 2 < c s := by
    have := hcc.continuousAt.eventually
      (lt_mem_nhds (show (1 : ℝ) / 2 < c 0 by rw [hc0]; norm_num))
    rcases Metric.eventually_nhds_iff.1 this with ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun s hs => h (by rwa [Real.dist_eq, sub_zero])⟩
  set b : ℝ := β * Wsr / (2 * 3 ^ n * (Ar + 1)) with hb_def
  have hb : 0 < b := by positivity
  refine ⟨min (min (δ / 2) 1) b, lt_min (lt_min (by positivity) one_pos) hb, ?_⟩
  intro θ' hθ' hθ'le
  have hθ'1 : θ' ≤ 1 := hθ'le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hθ'δ : θ' < δ := by linarith [hθ'le.trans ((min_le_left _ _).trans (min_le_left _ _))]
  have hθ'b : θ' ≤ b := hθ'le.trans (min_le_right _ _)
  have hcθ : 1 / 2 < c θ' := hcδ θ' (by rwa [abs_of_pos hθ'])
  have hW := W_lower hkn hθ'.le (hθ'1.trans (by linarith [Real.pi_gt_three]))
  have hU := W_top_upper hn (show 0 ≤ 3 * θ' by positivity)
  rw [← hA_def, ← ENNReal.ofReal_toReal hAt, ← hAr_def,
    ← ENNReal.ofReal_mul hAr] at hU
  refine hU.trans ?_
  have hreal : Ar * (3 * θ') ^ n ≤ β * (c θ' * θ' ^ (n - k)) * Wsr := by
    have hsplit : θ' ^ n = θ' ^ (n - k) * θ' ^ k := by rw [← pow_add]; congr 1; omega
    have hk : θ' ^ k ≤ θ' := by
      calc θ' ^ k ≤ θ' ^ 1 := pow_le_pow_of_le_one hθ'.le hθ'1 hk0
        _ = θ' := pow_one _
    have hm := pow_pos hθ' (n - k)
    have h3 : (0 : ℝ) < 3 ^ n := by positivity
    have hb' : (Ar + 1) * 3 ^ n * θ' ≤ β * Wsr / 2 := by
      have := mul_le_mul_of_nonneg_left hθ'b (show 0 ≤ (Ar + 1) * 3 ^ n by positivity)
      calc (Ar + 1) * 3 ^ n * θ' ≤ (Ar + 1) * 3 ^ n * b := this
        _ = β * Wsr / 2 := by rw [hb_def]; field_simp
    calc Ar * (3 * θ') ^ n = Ar * 3 ^ n * θ' ^ k * θ' ^ (n - k) := by
          rw [mul_pow, hsplit]; ring
      _ ≤ (Ar + 1) * 3 ^ n * θ' * θ' ^ (n - k) := by
          gcongr
          · linarith
      _ ≤ β * Wsr / 2 * θ' ^ (n - k) := by gcongr
      _ ≤ β * (c θ' * θ' ^ (n - k)) * Wsr := by
          have : β * Wsr / 2 * θ' ^ (n - k) ≤ β * Wsr * θ' ^ (n - k) * c θ' := by
            have h0 : 0 ≤ β * Wsr * θ' ^ (n - k) := by positivity
            nlinarith
          linarith [show β * Wsr * θ' ^ (n - k) * c θ' = β * (c θ' * θ' ^ (n - k)) * Wsr by ring]
  calc ENNReal.ofReal (Ar * (3 * θ') ^ n)
      ≤ ENNReal.ofReal (β * (c θ' * θ' ^ (n - k)) * Wsr) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal β * (ENNReal.ofReal (c θ' * θ' ^ (n - k)) *
          (sphereMeasure k univ * unitBallVol (n - k))) := by
        have hcpos : 0 ≤ c θ' * θ' ^ (n - k) := by
          have := pow_pos hθ' (n - k); nlinarith
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hβ.le, hWsr_def,
          ENNReal.ofReal_toReal hWt, mul_assoc]
    _ ≤ ENNReal.ofReal β * waistProfile n (n - k) θ' := by
        refine mul_le_mul' le_rfl (le_trans (le_of_eq ?_) hW)
        simp only [hc_def]; ring

/-- Pieces with centers near `-e₀` have small total volume. -/
theorem bad_bound {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) {β : ℝ} (hβ : 0 < β) :
    ∃ θ₀ > 0, ∀ θ', 0 < θ' → θ' ≤ θ₀ → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ (ι : Finset (List Bool)) (P : List Bool → Set (Sph n)) (c : List Bool → Sph n),
        (∀ w, MeasurableSet (P w)) → (ι : Set (List Bool)).PairwiseDisjoint P →
        (∀ w ∈ ι, ∀ r : ℝ, waistProfile n (n - k) r * sphereMeasure n (P w) ≤
          sphereMeasure n univ * sphereMeasure n (P w ∩ tube {c w} (r + ε)) +
            ENNReal.ofReal ε * sphereMeasure n (P w)) →
        ∑ w ∈ ι.filter (fun w => Real.pi - θ' < d0 (c w)), sphereMeasure n (P w) ≤
          ENNReal.ofReal β * sphereMeasure n univ := by
  classical
  obtain ⟨θ₀, hθ₀, hcap⟩ := cap_le_W hk0 hkn (half_pos hβ)
  refine ⟨θ₀, hθ₀, fun θ' hθ' hθ'θ₀ => ?_⟩
  have hW0 : waistProfile n (n - k) θ' ≠ 0 := (waistProfile_pos hθ').ne'
  have hWt : waistProfile n (n - k) θ' ≠ ⊤ := measure_ne_top _ _
  have hWr : 0 < (waistProfile n (n - k) θ').toReal := ENNReal.toReal_pos hW0 hWt
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < min θ' (β / 2 * (waistProfile n (n - k) θ').toReal) :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT (lt_min hθ' (by positivity))) fun ε h => h.2
  filter_upwards [hsmall, self_mem_nhdsWithin] with ε hε hε0
  intro ι P c hPm hPd hloc
  have hε0' : 0 < ε := hε0
  have hεθ : ε < θ' := hε.trans_le (min_le_left _ _)
  have hεW : ENNReal.ofReal ε ≤ ENNReal.ofReal (β / 2) * waistProfile n (n - k) θ' := by
    rw [← ENNReal.ofReal_toReal hWt, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hε.trans_le (min_le_right _ _)).le
  set B := ι.filter (fun w => Real.pi - θ' < d0 (c w)) with hB_def
  set Q : List Bool → Set (Sph n) := fun w => P w ∩ tube {c w} (θ' + ε) with hQ_def
  have hQm : ∀ w, MeasurableSet (Q w) := fun w =>
    (hPm w).inter (isClosed_tube isClosed_singleton _).measurableSet
  have hBsub : (B : Set (List Bool)) ⊆ ι := Finset.coe_subset.2 (Finset.filter_subset _ _)
  have hdisjQ : (B : Set (List Bool)).PairwiseDisjoint Q :=
    (hPd.subset hBsub).mono fun w => inter_subset_left
  have hdisjP : (B : Set (List Bool)).PairwiseDisjoint P := hPd.subset hBsub
  -- the small balls around bad centers lie near `-e₀`
  have hQsub : (⋃ w ∈ B, Q w) ⊆ tube (equator n n) (3 * θ') := by
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨w, hw, hxP, y, hy, hxy⟩ := hx
    rw [mem_singleton_iff] at hy
    subst hy
    have hwB := (Finset.mem_filter.1 hw).2
    refine ⟨-basePoint n, ?_, ?_⟩
    · intro i hi
      have hi0 : i ≠ 0 := by
        intro h; rw [h] at hi; simp at hi
      simp [basePoint, hi0]
    · rw [geoDist_neg_right]
      have htri : d0 (c w) ≤ geoDist (c w) x + d0 x := geoDist_triangle _ _ _
      rw [geoDist_comm] at htri
      unfold d0 at htri hwB
      linarith
  have hsumQ : ∑ w ∈ B, sphereMeasure n (Q w) ≤
      ENNReal.ofReal (β / 2) * waistProfile n (n - k) θ' := by
    rw [← measure_biUnion_finset hdisjQ fun w _ => hQm w]
    exact (measure_mono hQsub).trans (hcap θ' hθ' hθ'θ₀)
  have hsumP : ∑ w ∈ B, sphereMeasure n (P w) ≤ sphereMeasure n univ := by
    rw [← measure_biUnion_finset hdisjP fun w _ => hPm w]
    exact measure_mono (subset_univ _)
  have hmain : waistProfile n (n - k) θ' * ∑ w ∈ B, sphereMeasure n (P w) ≤
      waistProfile n (n - k) θ' * (ENNReal.ofReal β * sphereMeasure n univ) := by
    calc waistProfile n (n - k) θ' * ∑ w ∈ B, sphereMeasure n (P w)
        = ∑ w ∈ B, waistProfile n (n - k) θ' * sphereMeasure n (P w) := Finset.mul_sum _ _ _
      _ ≤ ∑ w ∈ B, (sphereMeasure n univ * sphereMeasure n (Q w) +
            ENNReal.ofReal ε * sphereMeasure n (P w)) :=
          Finset.sum_le_sum fun w hw => hloc w (hBsub hw) θ'
      _ = sphereMeasure n univ * ∑ w ∈ B, sphereMeasure n (Q w) +
            ENNReal.ofReal ε * ∑ w ∈ B, sphereMeasure n (P w) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ sphereMeasure n univ * (ENNReal.ofReal (β / 2) * waistProfile n (n - k) θ') +
            ENNReal.ofReal (β / 2) * waistProfile n (n - k) θ' * sphereMeasure n univ := by
          gcongr
      _ = waistProfile n (n - k) θ' * (ENNReal.ofReal β * sphereMeasure n univ) := by
          have hβ2 : ENNReal.ofReal (β / 2) + ENNReal.ofReal (β / 2) = ENNReal.ofReal β := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
          rw [← hβ2]
          ring
  exact (ENNReal.mul_le_mul_iff_right hW0 hWt).1 hmain

end BallWaist
