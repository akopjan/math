module

public import Mathlib

/-!
# The radial profile for the spherical case

For `0 < k` and `0 < R ≤ π` let `G(r) = ∫₀^r sin^{k-1}` (so that `vol_k B^k(r) = vol(𝕊^{k-1}) G(r)`
in `𝕊ᵏ`) and `a = G(R) / G(π)`.  The radial profile `ρ : [0, π] → [0, R]` is defined by
`G(ρ(t)) = a G(t)`; the radial map with this profile sends `𝕊ⁿ ∖ {-e₀}` onto the ball of radius `R`
and multiplies `k`-volumes of `k`-spheres through `e₀` by `a`.

The function `κ(t) = sin ρ(t) / sin t` is the stretching factor orthogonally to the radial
direction, `ρ'(t) = a / κ(t)^{k-1}` the radial one; the key inequality `a ≤ κ^k` (`aR_le_kap_pow`)
says that the radial stretching is the smaller one (condition (3.1) of the paper).
-/

@[expose] public section

noncomputable section

namespace BallWaist

namespace Rad

open Real Set Filter Topology

/-- `G(r) = ∫₀^r sin^{k-1}`. -/
def Gs (k : ℕ) (r : ℝ) : ℝ := ∫ u in (0:ℝ)..r, Real.sin u ^ (k - 1)

theorem hasDerivAt_Gs (k : ℕ) (r : ℝ) : HasDerivAt (Gs k) (Real.sin r ^ (k - 1)) r := by
  unfold Gs
  have hc : Continuous fun u : ℝ => Real.sin u ^ (k - 1) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem continuous_Gs (k : ℕ) : Continuous (Gs k) :=
  continuous_iff_continuousAt.2 fun r => (hasDerivAt_Gs k r).continuousAt

theorem Gs_zero (k : ℕ) : Gs k 0 = 0 := by simp [Gs]

theorem strictMonoOn_Gs (k : ℕ) : StrictMonoOn (Gs k) (Icc 0 π) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 π) (continuous_Gs k).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_Gs k x).deriv]
  exact pow_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2) _

theorem Gs_pos (k : ℕ) {r : ℝ} (hr : 0 < r) (hrπ : r ≤ π) : 0 < Gs k r := by
  have := strictMonoOn_Gs k ⟨le_rfl, pi_pos.le⟩ ⟨hr.le, hrπ⟩ hr
  rwa [Gs_zero] at this

theorem Gs_nonneg (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (hrπ : r ≤ π) : 0 ≤ Gs k r := by
  rcases hr.lt_or_eq with h | h
  · exact (Gs_pos k h hrπ).le
  · rw [← h, Gs_zero]

/-- The clamp to `[0, π]`. -/
def clampPi (r : ℝ) : ℝ := max 0 (min r π)

theorem clampPi_mem (r : ℝ) : clampPi r ∈ Icc 0 π :=
  ⟨le_max_left _ _, max_le pi_pos.le (min_le_right _ _)⟩

theorem clampPi_eq {r : ℝ} (hr : r ∈ Icc 0 π) : clampPi r = r := by
  simp [clampPi, min_eq_left hr.2, max_eq_right hr.1]

theorem monotone_clampPi : Monotone clampPi := fun _ _ h =>
  max_le_max le_rfl (min_le_min h le_rfl)

theorem continuous_clampPi : Continuous clampPi := by unfold clampPi; fun_prop

theorem clampPi_sub_le {a b : ℝ} (h : a ≤ b) : clampPi b - clampPi a ≤ b - a := by
  have hp := pi_pos
  unfold clampPi
  rcases le_total b π with hb | hb <;> rcases le_total a π with ha | ha <;>
  rcases le_total 0 b with hb0 | hb0 <;> rcases le_total 0 a with ha0 | ha0 <;>
  simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hb, ha, hb0, ha0, hp.le] <;>
  linarith

/-- A strictly increasing homeomorphic extension of `G` from `[0, π]` to `ℝ`. -/
def Gext (k : ℕ) (r : ℝ) : ℝ := Gs k (clampPi r) + (r - clampPi r)

theorem Gext_eq {k : ℕ} {r : ℝ} (hr : r ∈ Icc 0 π) : Gext k r = Gs k r := by
  simp [Gext, clampPi_eq hr]

theorem continuous_Gext (k : ℕ) : Continuous (Gext k) := by
  unfold Gext
  exact ((continuous_Gs k).comp continuous_clampPi).add (continuous_id.sub continuous_clampPi)

theorem strictMono_Gext (k : ℕ) : StrictMono (Gext k) := by
  intro a b hab
  have h1 : Gs k (clampPi a) ≤ Gs k (clampPi b) :=
    (strictMonoOn_Gs k).monotoneOn (clampPi_mem a) (clampPi_mem b) (monotone_clampPi hab.le)
  have h2 := clampPi_sub_le hab.le
  unfold Gext
  rcases (monotone_clampPi hab.le).lt_or_eq with h | h
  · have := (strictMonoOn_Gs k) (clampPi_mem a) (clampPi_mem b) h
    linarith
  · rw [h]; linarith

theorem surjective_Gext (k : ℕ) : Function.Surjective (Gext k) := by
  refine (continuous_Gext k).surjective ?_ ?_
  · have h : ∀ r, π ≤ r → Gext k r = Gs k π + (r - π) := by
      intro r hr
      have : clampPi r = π := by simp [clampPi, min_eq_right hr, pi_pos.le]
      simp [Gext, this]
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_left atTop (Gs k π - π) tendsto_id)
    filter_upwards [eventually_ge_atTop π] with r hr
    rw [h r hr]; simp; linarith
  · have h : ∀ r, r ≤ 0 → Gext k r = r := by
      intro r hr
      have : clampPi r = 0 := by
        simp only [clampPi]
        exact max_eq_left (min_le_of_left_le hr)
      simp [Gext, this, Gs_zero]
    refine (tendsto_congr' ?_).2 tendsto_id
    filter_upwards [eventually_le_atBot 0] with r hr
    rw [h r hr]; rfl

/-- `G` extended to an order isomorphism of `ℝ`. -/
def GIso (k : ℕ) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (Gext k) (strictMono_Gext k) (surjective_Gext k)

/-- The inverse of `G`. -/
def Ginv (k : ℕ) (y : ℝ) : ℝ := (GIso k).symm y

theorem Gext_Ginv (k : ℕ) (y : ℝ) : Gext k (Ginv k y) = y :=
  (GIso k).apply_symm_apply y

theorem Ginv_Gext (k : ℕ) (r : ℝ) : Ginv k (Gext k r) = r :=
  (GIso k).symm_apply_apply r

theorem continuous_Ginv (k : ℕ) : Continuous (Ginv k) := (GIso k).symm.continuous

theorem Ginv_Gs {k : ℕ} {r : ℝ} (hr : r ∈ Icc 0 π) : Ginv k (Gs k r) = r := by
  rw [← Gext_eq hr, Ginv_Gext]

/-- The ratio `a = G(R) / G(π)`. -/
def aR (k : ℕ) (R : ℝ) : ℝ := Gs k R / Gs k π

theorem aR_pos (k : ℕ) {R : ℝ} (hR : 0 < R) (hRπ : R ≤ π) : 0 < aR k R :=
  div_pos (Gs_pos k hR hRπ) (Gs_pos k pi_pos le_rfl)

theorem aR_le_one (k : ℕ) {R : ℝ} (hR : 0 ≤ R) (hRπ : R ≤ π) : aR k R ≤ 1 := by
  rw [aR, div_le_one (Gs_pos k pi_pos le_rfl)]
  exact (strictMonoOn_Gs k).monotoneOn ⟨hR, hRπ⟩ ⟨pi_pos.le, le_rfl⟩ hRπ

/-- The radial profile `ρ(t) = G⁻¹(a G(t))`. -/
def rho (k : ℕ) (R t : ℝ) : ℝ := Ginv k (aR k R * Gs k t)

theorem continuous_rho (k : ℕ) (R : ℝ) : Continuous (rho k R) :=
  (continuous_Ginv k).comp (continuous_const.mul (continuous_Gs k))

variable {k : ℕ} {R : ℝ}

/-- `ρ(t) ∈ [0, R]` and `G(ρ(t)) = a G(t)` for `t ∈ [0, π]`. -/
theorem rho_spec (hR : 0 < R) (hRπ : R ≤ π) {t : ℝ} (ht : t ∈ Icc 0 π) :
    rho k R t ∈ Icc 0 R ∧ Gs k (rho k R t) = aR k R * Gs k t := by
  have hy0 : 0 ≤ aR k R * Gs k t := mul_nonneg (aR_pos k hR hRπ).le (Gs_nonneg k ht.1 ht.2)
  have hy1 : aR k R * Gs k t ≤ Gs k R := by
    have h1 : Gs k t ≤ Gs k π :=
      (strictMonoOn_Gs k).monotoneOn ht ⟨pi_pos.le, le_rfl⟩ ht.2
    calc aR k R * Gs k t ≤ aR k R * Gs k π :=
          mul_le_mul_of_nonneg_left h1 (aR_pos k hR hRπ).le
      _ = Gs k R := div_mul_cancel₀ _ (Gs_pos k pi_pos le_rfl).ne'
  obtain ⟨r, hr, hrG⟩ := intermediate_value_Icc hR.le (continuous_Gs k).continuousOn
    (show aR k R * Gs k t ∈ Icc (Gs k 0) (Gs k R) by rw [Gs_zero]; exact ⟨hy0, hy1⟩)
  have hrπ : r ∈ Icc 0 π := ⟨hr.1, hr.2.trans hRπ⟩
  have : rho k R t = r := by rw [rho, ← hrG, Ginv_Gs hrπ]
  rw [this]
  exact ⟨hr, hrG⟩

theorem rho_zero : rho k R 0 = 0 := by
  have := Ginv_Gs (k := k) (r := 0) ⟨le_rfl, pi_pos.le⟩
  rw [Gs_zero] at this
  rw [rho, Gs_zero, mul_zero, this]

theorem rho_pi (hR : 0 < R) (hRπ : R ≤ π) : rho k R π = R := by
  rw [rho, aR, div_mul_cancel₀ _ (Gs_pos k pi_pos le_rfl).ne', Ginv_Gs ⟨hR.le, hRπ⟩]

theorem rho_le (hR : 0 < R) (hRπ : R ≤ π) {t : ℝ} (ht : t ∈ Icc 0 π) : rho k R t ≤ t := by
  obtain ⟨h1, h2⟩ := rho_spec (k := k) hR hRπ ht
  by_contra hlt
  push_neg at hlt
  have := (strictMonoOn_Gs k) ht ⟨h1.1, h1.2.trans hRπ⟩ hlt
  rw [h2] at this
  have h3 : aR k R * Gs k t ≤ Gs k t := by
    have := aR_le_one k hR.le hRπ
    have := Gs_nonneg k ht.1 ht.2
    nlinarith
  linarith

theorem rho_pos (hR : 0 < R) (hRπ : R ≤ π) {t : ℝ} (ht : 0 < t) (htπ : t ≤ π) :
    0 < rho k R t := by
  obtain ⟨h1, h2⟩ := rho_spec (k := k) hR hRπ ⟨ht.le, htπ⟩
  rcases h1.1.lt_or_eq with h | h
  · exact h
  · exfalso
    rw [← h, Gs_zero] at h2
    have := mul_pos (aR_pos k hR hRπ) (Gs_pos k ht htπ)
    linarith

/-- The derivative of the radial profile. -/
theorem hasDerivAt_rho (hR : 0 < R) (hRπ : R ≤ π) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    HasDerivAt (rho k R) (aR k R * Real.sin t ^ (k - 1) / Real.sin (rho k R t) ^ (k - 1)) t := by
  have htc : t ∈ Icc 0 π := Ioo_subset_Icc_self ht
  obtain ⟨h1, h2⟩ := rho_spec (k := k) hR hRπ htc
  have hρpos := rho_pos (k := k) hR hRπ ht.1 ht.2.le
  have hρlt : rho k R t < π := by
    rcases lt_or_eq_of_le (h1.2.trans hRπ) with h | h
    · exact h
    · exfalso
      have := rho_le (k := k) hR hRπ htc
      linarith [ht.2]
  set y := aR k R * Gs k t with hy
  have hsin : Real.sin (rho k R t) ^ (k - 1) ≠ 0 :=
    pow_ne_zero _ (Real.sin_pos_of_pos_of_lt_pi hρpos hρlt).ne'
  -- derivative of `Ginv` at `y`
  have hGinv : HasDerivAt (Ginv k) (Real.sin (rho k R t) ^ (k - 1))⁻¹ y := by
    have hGd : HasDerivAt (Gext k) (Real.sin (rho k R t) ^ (k - 1)) (Ginv k y) := by
      have : Ginv k y = rho k R t := rfl
      rw [this]
      refine (hasDerivAt_Gs k _).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hρpos hρlt] with r hr
      exact Gext_eq (Ioo_subset_Icc_self hr)
    exact hGd.of_local_left_inverse (continuous_Ginv k).continuousAt hsin
      (Eventually.of_forall fun z => Gext_Ginv k z)
  have hin : HasDerivAt (fun s => aR k R * Gs k s) (aR k R * Real.sin t ^ (k - 1)) t :=
    (hasDerivAt_Gs k t).const_mul _
  have := hGinv.comp t hin
  convert this using 1
  · rfl
  · field_simp

/-! ### Bounds on `G` near `0` -/

/-- `sin u ≥ (sin r / r) u` for `0 ≤ u ≤ r ≤ π` (concavity of `sin`). -/
theorem sinc_mul_le_sin {r u : ℝ} (hu : 0 ≤ u) (hur : u ≤ r) (hrπ : r ≤ π) :
    Real.sinc r * u ≤ Real.sin u := by
  rcases hu.lt_or_eq with hu0 | hu0
  · have hr : 0 < r := hu0.trans_le hur
    rw [Real.sinc_of_ne_zero hr.ne']
    have hl0 : 0 ≤ u / r := by positivity
    have hl1 : u / r ≤ 1 := (div_le_one hr).2 hur
    have := (strictConcaveOn_sin_Icc.concaveOn).2 (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
      (show r ∈ Icc 0 π from ⟨hr.le, hrπ⟩) (show 0 ≤ 1 - u / r by linarith) hl0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero] at this
    calc Real.sin r / r * u = u / r * Real.sin r := by ring
      _ ≤ Real.sin (u / r * r) := this
      _ = Real.sin u := by rw [div_mul_cancel₀ _ hr.ne']
  · rw [← hu0]; simp

theorem integral_pow_sub_one (k : ℕ) (hk : 0 < k) (r : ℝ) :
    ∫ u in (0:ℝ)..r, u ^ (k - 1) = r ^ k / k := by
  rw [integral_pow]
  have : k - 1 + 1 = k := Nat.sub_add_cancel hk
  rw [this]
  have : (0:ℝ) ^ k = 0 := zero_pow hk.ne'
  rw [this, sub_zero]
  congr 1
  rw [Nat.cast_sub hk]; push_cast; ring

theorem Gs_le_pow (k : ℕ) (hk : 0 < k) {r : ℝ} (hr : 0 ≤ r) (hrπ : r ≤ π) :
    Gs k r ≤ r ^ k / k := by
  rw [← integral_pow_sub_one k hk r, Gs]
  refine intervalIntegral.integral_mono_on hr ((by fun_prop : Continuous fun u : ℝ =>
    Real.sin u ^ (k - 1)).intervalIntegrable _ _) ((by fun_prop : Continuous fun u : ℝ =>
    u ^ (k - 1)).intervalIntegrable _ _) fun u hu => ?_
  exact pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (hu.2.trans hrπ))
    (Real.sin_le hu.1) _

theorem pow_le_Gs (k : ℕ) (hk : 0 < k) {r : ℝ} (hr : 0 ≤ r) (hrπ : r ≤ π) :
    Real.sinc r ^ (k - 1) * (r ^ k / k) ≤ Gs k r := by
  rw [← integral_pow_sub_one k hk r, ← intervalIntegral.integral_const_mul, Gs]
  refine intervalIntegral.integral_mono_on hr ((by fun_prop : Continuous fun u : ℝ =>
    Real.sinc r ^ (k - 1) * u ^ (k - 1)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun u : ℝ => Real.sin u ^ (k - 1)).intervalIntegrable _ _)
    fun u hu => ?_
  rw [← mul_pow]
  have h0 : 0 ≤ Real.sinc r * u := by
    rcases hr.lt_or_eq with h | h
    · rw [Real.sinc_of_ne_zero h.ne']
      exact mul_nonneg (div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hr hrπ) hr) hu.1
    · have : u = 0 := le_antisymm (h ▸ hu.2) hu.1
      simp [this]
  exact pow_le_pow_left₀ h0 (sinc_mul_le_sin hu.1 hu.2 hrπ) _

/-! ### The limit of `ρ(t) / t` at `0` -/

theorem tendsto_rho_nhdsGT (hR : 0 < R) (hRπ : R ≤ π) :
    Tendsto (rho k R) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (continuous_rho k R).tendsto 0
    rw [rho_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT pi_pos] with t ht
    exact rho_pos hR hRπ ht.1 ht.2.le

theorem tendsto_rho_div_pow (hk : 0 < k) (hR : 0 < R) (hRπ : R ≤ π) :
    Tendsto (fun t => (rho k R t / t) ^ k) (𝓝[>] 0) (𝓝 (aR k R)) := by
  have hs1 : Tendsto (fun t => Real.sinc t ^ (k - 1)) (𝓝[>] 0) (𝓝 1) := by
    have h := (Real.continuous_sinc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa [Pi.pow_def] using h.pow (k - 1)
  have hs2 : Tendsto (fun t => Real.sinc (rho k R t) ^ (k - 1)) (𝓝[>] 0) (𝓝 1) :=
    hs1.comp (tendsto_rho_nhdsGT hR hRπ)
  have hlow : Tendsto (fun t => aR k R * Real.sinc t ^ (k - 1)) (𝓝[>] 0) (𝓝 (aR k R)) := by
    simpa using hs1.const_mul (aR k R)
  have hup : Tendsto (fun t => aR k R / Real.sinc (rho k R t) ^ (k - 1)) (𝓝[>] 0)
      (𝓝 (aR k R)) := by
    have := (tendsto_const_nhds (x := aR k R)).div hs2 one_ne_zero
    simpa [Pi.div_def] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT pi_pos] with t ht
    obtain ⟨h1, h2⟩ := rho_spec (k := k) hR hRπ ⟨ht.1.le, ht.2.le⟩
    have hρ := rho_pos (k := k) hR hRπ ht.1 ht.2.le
    have hb1 := pow_le_Gs k hk ht.1.le ht.2.le
    have hb2 := Gs_le_pow k hk h1.1 (h1.2.trans hRπ)
    have hapos := aR_pos k hR hRπ
    have hkpos : (0:ℝ) < k := by exact_mod_cast hk
    rw [div_pow, le_div_iff₀ (pow_pos ht.1 k)]
    have : aR k R * (Real.sinc t ^ (k - 1) * (t ^ k / k)) ≤ rho k R t ^ k / k := by
      rw [h2] at hb2
      exact (mul_le_mul_of_nonneg_left hb1 hapos.le).trans hb2
    have := (le_div_iff₀ hkpos).1 (by
      calc aR k R * Real.sinc t ^ (k - 1) * t ^ k / k
          = aR k R * (Real.sinc t ^ (k - 1) * (t ^ k / k)) := by ring
        _ ≤ rho k R t ^ k / k := this)
    have e : aR k R * Real.sinc t ^ (k - 1) * t ^ k / k * k =
        aR k R * Real.sinc t ^ (k - 1) * t ^ k := div_mul_cancel₀ _ hkpos.ne'
    linarith
  · filter_upwards [Ioo_mem_nhdsGT pi_pos] with t ht
    obtain ⟨h1, h2⟩ := rho_spec (k := k) hR hRπ ⟨ht.1.le, ht.2.le⟩
    have hρ := rho_pos (k := k) hR hRπ ht.1 ht.2.le
    have hb1 := pow_le_Gs k hk h1.1 (h1.2.trans hRπ)
    have hb2 := Gs_le_pow k hk ht.1.le ht.2.le
    have hapos := aR_pos k hR hRπ
    have hkpos : (0:ℝ) < k := by exact_mod_cast hk
    have hsincpos : 0 < Real.sinc (rho k R t) := by
      rw [Real.sinc_of_ne_zero hρ.ne']
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi hρ
        (lt_of_le_of_lt (rho_le hR hRπ ⟨ht.1.le, ht.2.le⟩) ht.2)) hρ
    rw [div_pow, div_le_div_iff₀ (pow_pos ht.1 k) (pow_pos hsincpos _)]
    rw [h2] at hb1
    have h3 : Real.sinc (rho k R t) ^ (k - 1) * rho k R t ^ k ≤ aR k R * t ^ k := by
      have := hb1.trans (mul_le_mul_of_nonneg_left hb2 hapos.le)
      have h4 : Real.sinc (rho k R t) ^ (k - 1) * (rho k R t ^ k / k) * k ≤
          aR k R * (t ^ k / k) * k := mul_le_mul_of_nonneg_right this hkpos.le
      field_simp at h4
      linarith
    linarith

/-- `ρ(t) / t → a^{1/k}` as `t → 0+`. -/
theorem tendsto_rho_div (hk : 0 < k) (hR : 0 < R) (hRπ : R ≤ π) :
    Tendsto (fun t => rho k R t / t) (𝓝[>] 0) (𝓝 (aR k R ^ ((k : ℝ)⁻¹))) := by
  have h := ((Real.continuousAt_rpow_const _ ((k : ℝ)⁻¹)
    (Or.inl (aR_pos k hR hRπ).ne')).tendsto).comp (tendsto_rho_div_pow hk hR hRπ)
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with t ht
  have hρ := rho_pos (k := k) hR hRπ ht.1 ht.2.le
  exact Real.pow_rpow_inv_natCast (div_pos hρ ht.1).le hk.ne'

/-! ### The transversal stretching factor `κ` -/

/-- `κ(t) = sin ρ(t) / sin t`, extended continuously by `a^{1/k}` at `0`. -/
def kap (k : ℕ) (R t : ℝ) : ℝ :=
  if t = 0 then aR k R ^ ((k : ℝ)⁻¹) else Real.sin (rho k R t) / Real.sin t

theorem kap_of_ne {t : ℝ} (ht : t ≠ 0) : kap k R t = Real.sin (rho k R t) / Real.sin t := by
  simp [kap, ht]

theorem sin_rho_eq (_hR : 0 < R) (_hRπ : R ≤ π) {t : ℝ} (ht : t ∈ Ico 0 π) :
    Real.sin (rho k R t) = kap k R t * Real.sin t := by
  rcases ht.1.lt_or_eq with h | h
  · rw [kap_of_ne h.ne', div_mul_cancel₀ _ (Real.sin_pos_of_pos_of_lt_pi h ht.2).ne']
  · rw [← h, rho_zero]; simp

theorem rho_lt_pi (hR : 0 < R) (hRπ : R ≤ π) {t : ℝ} (ht : t ∈ Ico 0 π) : rho k R t < π :=
  (rho_le hR hRπ ⟨ht.1, ht.2.le⟩).trans_lt ht.2

theorem kap_pos (hR : 0 < R) (hRπ : R ≤ π) {t : ℝ} (ht : t ∈ Ico 0 π) : 0 < kap k R t := by
  rcases ht.1.lt_or_eq with h | h
  · rw [kap_of_ne h.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (rho_pos hR hRπ h ht.2.le)
      (rho_lt_pi hR hRπ ht)) (Real.sin_pos_of_pos_of_lt_pi h ht.2)
  · rw [← h]; simp only [kap, if_true]
    exact Real.rpow_pos_of_pos (aR_pos k hR hRπ) _

theorem tendsto_kap (hk : 0 < k) (hR : 0 < R) (hRπ : R ≤ π) :
    Tendsto (fun t => Real.sin (rho k R t) / Real.sin t) (𝓝[>] 0)
      (𝓝 (aR k R ^ ((k : ℝ)⁻¹))) := by
  have h1 : Tendsto (fun t => Real.sinc (rho k R t)) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun t => Real.sinc (rho k R t)) (𝓝[>] 0) (𝓝 (Real.sinc 0)) :=
      ((Real.continuous_sinc.tendsto 0).comp
        ((tendsto_rho_nhdsGT (k := k) hR hRπ).mono_right nhdsWithin_le_nhds))
    simpa using this
  have h2 : Tendsto Real.sinc (𝓝[>] 0) (𝓝 1) := by
    have := (Real.continuous_sinc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa using this
  have h := (h1.mul (tendsto_rho_div hk hR hRπ)).div h2 one_ne_zero
  rw [one_mul, div_one] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with t ht
  have hρ := rho_pos (k := k) hR hRπ ht.1 ht.2.le
  simp only [Pi.div_apply]
  rw [Real.sinc_of_ne_zero hρ.ne', Real.sinc_of_ne_zero ht.1.ne']
  have hs : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  have ht0 : t ≠ 0 := ht.1.ne'
  field_simp

theorem continuousOn_kap (hk : 0 < k) (hR : 0 < R) (hRπ : R ≤ π) :
    ContinuousOn (kap k R) (Ico 0 π) := by
  intro t ht
  rcases ht.1.lt_or_eq with h | h
  · have hc : ContinuousAt (fun t => Real.sin (rho k R t) / Real.sin t) t :=
      ((Real.continuous_sin.comp (continuous_rho k R)).continuousAt).div
        Real.continuous_sin.continuousAt (Real.sin_pos_of_pos_of_lt_pi h ht.2).ne'
    refine (hc.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [lt_mem_nhds h] with s hs
    exact kap_of_ne hs.ne'
  · subst h
    have : ContinuousWithinAt (kap k R) (Ioi 0) 0 := by
      have h : Tendsto (kap k R) (𝓝[>] 0) (𝓝 (aR k R ^ ((k : ℝ)⁻¹))) := by
        refine (tendsto_kap hk hR hRπ).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (kap_of_ne (ne_of_gt hs)).symm
      have h0 : kap k R 0 = aR k R ^ ((k : ℝ)⁻¹) := by simp [kap]
      rw [ContinuousWithinAt, h0]
      exact h
    exact (continuousWithinAt_Ioi_iff_Ici.1 this).mono Ico_subset_Ici_self

/-- `k cos r G(r) ≤ sin^k r` on `[0, π]`. -/
theorem key_ineq (hk : 0 < k) {r : ℝ} (hr : r ∈ Icc 0 π) :
    k * Real.cos r * Gs k r ≤ Real.sin r ^ k := by
  set ψ : ℝ → ℝ := fun r => Real.sin r ^ k - k * Real.cos r * Gs k r with hψ
  have hd : ∀ x, HasDerivAt ψ (k * Real.sin x * Gs k x) x := by
    intro x
    have h1 : HasDerivAt (fun r => Real.sin r ^ k) (k * Real.sin x ^ (k - 1) * Real.cos x) x := by
      simpa [Pi.pow_def] using (Real.hasDerivAt_sin x).pow k
    have h2 : HasDerivAt (fun r => (k : ℝ) * Real.cos r * Gs k r)
        (k * (-Real.sin x) * Gs k x + k * Real.cos x * Real.sin x ^ (k - 1)) x :=
      (((Real.hasDerivAt_cos x).const_mul (k : ℝ)).mul (hasDerivAt_Gs k x))
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn ψ (Icc 0 π) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 π)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg k)
      (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le)) (Gs_nonneg k hx.1.le hx.2.le)
  have := hmono ⟨le_rfl, pi_pos.le⟩ hr hr.1
  simp only [hψ, Real.sin_zero, Gs_zero, mul_zero, sub_zero, zero_pow hk.ne'] at this
  linarith

/-- `sin^k r / G(r)` is antitone on `(0, π]`. -/
theorem antitoneOn_sin_pow_div_Gs (hk : 0 < k) :
    AntitoneOn (fun r => Real.sin r ^ k / Gs k r) (Ioc 0 π) := by
  have hd : ∀ x ∈ Ioo (0:ℝ) π, HasDerivAt (fun r => Real.sin r ^ k / Gs k r)
      ((k * Real.sin x ^ (k - 1) * Real.cos x * Gs k x - Real.sin x ^ k * Real.sin x ^ (k - 1))
        / Gs k x ^ 2) x := by
    intro x hx
    have h1 : HasDerivAt (fun r => Real.sin r ^ k) (k * Real.sin x ^ (k - 1) * Real.cos x) x := by
      simpa [Pi.pow_def] using (Real.hasDerivAt_sin x).pow k
    exact h1.div (hasDerivAt_Gs k x) (Gs_pos k hx.1 hx.2.le).ne'
  refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 π) ?_ ?_ ?_
  · intro x hx
    exact ((Real.continuous_sin.pow k).continuousAt.div (continuous_Gs k).continuousAt
      (Gs_pos k hx.1 hx.2).ne').continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    exact (hd x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(hd x hx).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hkey := key_ineq hk (Ioo_subset_Icc_self hx)
    have hs : 0 ≤ Real.sin x ^ (k - 1) :=
      pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le) _
    nlinarith [mul_le_mul_of_nonneg_left hkey hs]

/-- **The key inequality** `a ≤ κ^k` (the radial stretching is the smallest one). -/
theorem aR_le_kap_pow (hk : 0 < k) (hR : 0 < R) (hRπ : R ≤ π) {t : ℝ} (ht : t ∈ Ico 0 π) :
    aR k R ≤ kap k R t ^ k := by
  rcases ht.1.lt_or_eq with h | h
  · obtain ⟨h1, h2⟩ := rho_spec (k := k) hR hRπ ⟨ht.1, ht.2.le⟩
    have hρ := rho_pos (k := k) hR hRπ h ht.2.le
    have hle := rho_le (k := k) hR hRπ ⟨ht.1, ht.2.le⟩
    have hanti := antitoneOn_sin_pow_div_Gs hk ⟨hρ, (hle.trans ht.2.le)⟩ ⟨h, ht.2.le⟩ hle
    simp only at hanti
    rw [h2] at hanti
    have hG := Gs_pos k h ht.2.le
    have ha := aR_pos k hR hRπ
    have hst := Real.sin_pos_of_pos_of_lt_pi h ht.2
    rw [kap_of_ne h.ne', div_pow, le_div_iff₀ (pow_pos hst k)]
    rw [div_le_div_iff₀ hG (mul_pos ha hG)] at hanti
    nlinarith
  · rw [← h]; simp only [kap, if_true]
    rw [Real.rpow_inv_natCast_pow (aR_pos k hR hRπ).le hk.ne']

/-- The derivative of `ρ` is `a / κ^{k-1}`. -/
theorem hasDerivAt_rho' (hR : 0 < R) (hRπ : R ≤ π) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    HasDerivAt (rho k R) (aR k R / kap k R t ^ (k - 1)) t := by
  convert hasDerivAt_rho (k := k) hR hRπ ht using 1
  rw [kap_of_ne ht.1.ne', div_pow]
  have hs : Real.sin t ^ (k - 1) ≠ 0 := pow_ne_zero _ (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  field_simp

end Rad

end BallWaist