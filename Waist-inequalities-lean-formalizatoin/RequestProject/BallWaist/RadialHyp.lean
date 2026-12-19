module

public import RequestProject.BallWaist.RadialSphere

/-!
# The radial profile for the hyperbolic case

For `0 < k` and `0 < R` let `Gₕ(r) = ∫₀^r sinh^{k-1}` (so that `vol_k B^k(r) = vol(𝕊^{k-1}) Gₕ(r)`
in `ℍᵏ`), `G(t) = ∫₀^t sin^{k-1}` as in the spherical case, and `a = Gₕ(R) / G(π)`.  The radial
profile `ρ : [0, π] → [0, R]` is defined by `Gₕ(ρ(t)) = a G(t)`.

The function `κ(t) = sinh ρ(t) / sin t` is the stretching factor orthogonally to the radial
direction and `ρ'(t) = a / κ(t)^{k-1}` the radial one; the key inequality `a ≤ κ^k`
(`aH_le_kapH_pow`) says that the radial stretching is the smaller one.
-/

@[expose] public section

noncomputable section

namespace BallWaist

namespace HRad

open Real Set Filter Topology Rad

/-- `Gₕ(r) = ∫₀^r sinh^{k-1}`. -/
def Gh (k : ℕ) (r : ℝ) : ℝ := ∫ u in (0:ℝ)..r, Real.sinh u ^ (k - 1)

theorem hasDerivAt_Gh (k : ℕ) (r : ℝ) : HasDerivAt (Gh k) (Real.sinh r ^ (k - 1)) r := by
  unfold Gh
  have hc : Continuous fun u : ℝ => Real.sinh u ^ (k - 1) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem continuous_Gh (k : ℕ) : Continuous (Gh k) :=
  continuous_iff_continuousAt.2 fun r => (hasDerivAt_Gh k r).continuousAt

theorem Gh_zero (k : ℕ) : Gh k 0 = 0 := by simp [Gh]

theorem strictMonoOn_Gh (k : ℕ) : StrictMonoOn (Gh k) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_Gh k).continuousOn
  intro x hx
  rw [interior_Ici] at hx
  rw [(hasDerivAt_Gh k x).deriv]
  exact pow_pos (Real.sinh_pos_iff.2 hx) _

theorem Gh_pos (k : ℕ) {r : ℝ} (hr : 0 < r) : 0 < Gh k r := by
  have := strictMonoOn_Gh k (self_mem_Ici) (show r ∈ Ici 0 from hr.le) hr
  rwa [Gh_zero] at this

theorem Gh_nonneg (k : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ Gh k r := by
  rcases hr.lt_or_eq with h | h
  · exact (Gh_pos k h).le
  · rw [← h, Gh_zero]

/-! ### Inverting `Gₕ` -/

/-- An upper end of the interval on which we invert `Gₕ`. -/
def Mx (R : ℝ) : ℝ := max R 1

theorem Mx_pos (R : ℝ) : 0 < Mx R := lt_of_lt_of_le one_pos (le_max_right _ _)

theorem le_Mx (R : ℝ) : R ≤ Mx R := le_max_left _ _

/-- The clamp to `[0, Mx R]`. -/
def clampR (R r : ℝ) : ℝ := max 0 (min r (Mx R))

theorem clampR_mem (R r : ℝ) : clampR R r ∈ Icc 0 (Mx R) :=
  ⟨le_max_left _ _, max_le (Mx_pos R).le (min_le_right _ _)⟩

theorem clampR_eq {R r : ℝ} (hr : r ∈ Icc 0 (Mx R)) : clampR R r = r := by
  simp [clampR, min_eq_left hr.2, max_eq_right hr.1]

theorem monotone_clampR (R : ℝ) : Monotone (clampR R) := fun _ _ h =>
  max_le_max le_rfl (min_le_min h le_rfl)

theorem continuous_clampR (R : ℝ) : Continuous (clampR R) := by unfold clampR; fun_prop

theorem clampR_sub_le (R : ℝ) {a b : ℝ} (h : a ≤ b) : clampR R b - clampR R a ≤ b - a := by
  have hp := Mx_pos R
  unfold clampR
  rcases le_total b (Mx R) with hb | hb <;> rcases le_total a (Mx R) with ha | ha <;>
  rcases le_total 0 b with hb0 | hb0 <;> rcases le_total 0 a with ha0 | ha0 <;>
  simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hb, ha, hb0, ha0, hp.le] <;>
  linarith

/-- A strictly increasing extension of `Gₕ` from `[0, Mx R]` to `ℝ`. -/
def GhExt (k : ℕ) (R r : ℝ) : ℝ := Gh k (clampR R r) + (r - clampR R r)

theorem GhExt_eq {k : ℕ} {R r : ℝ} (hr : r ∈ Icc 0 (Mx R)) : GhExt k R r = Gh k r := by
  simp [GhExt, clampR_eq hr]

theorem continuous_GhExt (k : ℕ) (R : ℝ) : Continuous (GhExt k R) := by
  unfold GhExt
  exact ((continuous_Gh k).comp (continuous_clampR R)).add
    (continuous_id.sub (continuous_clampR R))

theorem strictMono_GhExt (k : ℕ) (R : ℝ) : StrictMono (GhExt k R) := by
  intro a b hab
  have hm : ∀ r, clampR R r ∈ Ici (0 : ℝ) := fun r => (clampR_mem R r).1
  have h1 : Gh k (clampR R a) ≤ Gh k (clampR R b) :=
    (strictMonoOn_Gh k).monotoneOn (hm a) (hm b) (monotone_clampR R hab.le)
  have h2 := clampR_sub_le R hab.le
  unfold GhExt
  rcases (monotone_clampR R hab.le).lt_or_eq with h | h
  · have := (strictMonoOn_Gh k) (hm a) (hm b) h
    linarith
  · rw [h]; linarith

theorem surjective_GhExt (k : ℕ) (R : ℝ) : Function.Surjective (GhExt k R) := by
  refine (continuous_GhExt k R).surjective ?_ ?_
  · have h : ∀ r, Mx R ≤ r → GhExt k R r = Gh k (Mx R) + (r - Mx R) := by
      intro r hr
      have : clampR R r = Mx R := by
        simp [clampR, min_eq_right hr, (Mx_pos R).le]
      simp [GhExt, this]
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_left atTop (Gh k (Mx R) - Mx R) tendsto_id)
    filter_upwards [eventually_ge_atTop (Mx R)] with r hr
    rw [h r hr]; simp; linarith
  · have h : ∀ r, r ≤ 0 → GhExt k R r = r := by
      intro r hr
      have : clampR R r = 0 := by
        simp only [clampR]
        exact max_eq_left (min_le_of_left_le hr)
      simp [GhExt, this, Gh_zero]
    refine (tendsto_congr' ?_).2 tendsto_id
    filter_upwards [eventually_le_atBot 0] with r hr
    rw [h r hr]; rfl

/-- `Gₕ` extended to an order isomorphism of `ℝ`. -/
def GhIso (k : ℕ) (R : ℝ) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (GhExt k R) (strictMono_GhExt k R) (surjective_GhExt k R)

/-- The inverse of `Gₕ`. -/
def GhInv (k : ℕ) (R y : ℝ) : ℝ := (GhIso k R).symm y

theorem GhExt_GhInv (k : ℕ) (R y : ℝ) : GhExt k R (GhInv k R y) = y :=
  (GhIso k R).apply_symm_apply y

theorem continuous_GhInv (k : ℕ) (R : ℝ) : Continuous (GhInv k R) := (GhIso k R).symm.continuous

theorem GhInv_Gh {k : ℕ} {R r : ℝ} (hr : r ∈ Icc 0 (Mx R)) : GhInv k R (Gh k r) = r := by
  rw [← GhExt_eq hr]
  exact (GhIso k R).symm_apply_apply r

/-! ### The radial profile -/

/-- The ratio `a = Gₕ(R) / G(π)`. -/
def aH (k : ℕ) (R : ℝ) : ℝ := Gh k R / Gs k π

theorem aH_pos (k : ℕ) {R : ℝ} (hR : 0 < R) : 0 < aH k R :=
  div_pos (Gh_pos k hR) (Gs_pos k pi_pos le_rfl)

/-- The radial profile: `Gₕ(ρ(t)) = a G(t)`. -/
def rhoH (k : ℕ) (R t : ℝ) : ℝ := GhInv k R (aH k R * Gs k t)

theorem continuous_rhoH (k : ℕ) (R : ℝ) : Continuous (rhoH k R) :=
  (continuous_GhInv k R).comp (continuous_const.mul (continuous_Gs k))

variable {k : ℕ} {R : ℝ}

/-- `ρ(t) ∈ [0, R]` and `Gₕ(ρ(t)) = a G(t)` for `t ∈ [0, π]`. -/
theorem rhoH_spec (hR : 0 < R) {t : ℝ} (ht : t ∈ Icc 0 π) :
    rhoH k R t ∈ Icc 0 R ∧ Gh k (rhoH k R t) = aH k R * Gs k t := by
  have hy0 : 0 ≤ aH k R * Gs k t := mul_nonneg (aH_pos k hR).le (Gs_nonneg k ht.1 ht.2)
  have hy1 : aH k R * Gs k t ≤ Gh k R := by
    have h1 : Gs k t ≤ Gs k π :=
      (strictMonoOn_Gs k).monotoneOn ht ⟨pi_pos.le, le_rfl⟩ ht.2
    calc aH k R * Gs k t ≤ aH k R * Gs k π :=
          mul_le_mul_of_nonneg_left h1 (aH_pos k hR).le
      _ = Gh k R := div_mul_cancel₀ _ (Gs_pos k pi_pos le_rfl).ne'
  obtain ⟨r, hr, hrG⟩ := intermediate_value_Icc hR.le (continuous_Gh k).continuousOn
    (show aH k R * Gs k t ∈ Icc (Gh k 0) (Gh k R) by rw [Gh_zero]; exact ⟨hy0, hy1⟩)
  have hrM : r ∈ Icc 0 (Mx R) := ⟨hr.1, hr.2.trans (le_Mx R)⟩
  have : rhoH k R t = r := by rw [rhoH, ← hrG, GhInv_Gh hrM]
  rw [this]
  exact ⟨hr, hrG⟩

theorem rhoH_zero : rhoH k R 0 = 0 := by
  have := GhInv_Gh (k := k) (R := R) (r := 0) ⟨le_rfl, (Mx_pos R).le⟩
  rw [Gh_zero] at this
  rw [rhoH, Gs_zero, mul_zero, this]

theorem rhoH_pos (hR : 0 < R) {t : ℝ} (ht : 0 < t) (htπ : t ≤ π) : 0 < rhoH k R t := by
  obtain ⟨h1, h2⟩ := rhoH_spec (k := k) hR ⟨ht.le, htπ⟩
  rcases h1.1.lt_or_eq with h | h
  · exact h
  · exfalso
    rw [← h, Gh_zero] at h2
    have := mul_pos (aH_pos k hR) (Gs_pos k ht htπ)
    linarith

theorem rhoH_lt (hR : 0 < R) {t : ℝ} (ht : t ∈ Ico 0 π) : rhoH k R t < R := by
  obtain ⟨h1, h2⟩ := rhoH_spec (k := k) hR ⟨ht.1, ht.2.le⟩
  rcases h1.2.lt_or_eq with h | h
  · exact h
  · exfalso
    rw [h] at h2
    have h3 : Gs k t < Gs k π :=
      strictMonoOn_Gs k ⟨ht.1, ht.2.le⟩ ⟨pi_pos.le, le_rfl⟩ ht.2
    have h4 : Gh k R = aH k R * Gs k π := (div_mul_cancel₀ _ (Gs_pos k pi_pos le_rfl).ne').symm
    have := mul_lt_mul_of_pos_left h3 (aH_pos k hR)
    linarith

/-- The derivative of the radial profile. -/
theorem hasDerivAt_rhoH (hR : 0 < R) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    HasDerivAt (rhoH k R)
      (aH k R * Real.sin t ^ (k - 1) / Real.sinh (rhoH k R t) ^ (k - 1)) t := by
  have hρpos := rhoH_pos (k := k) hR ht.1 ht.2.le
  have hρlt : rhoH k R t < Mx R := (rhoH_lt hR ⟨ht.1.le, ht.2⟩).trans_le (le_Mx R)
  set y := aH k R * Gs k t with hy
  have hsinh : Real.sinh (rhoH k R t) ^ (k - 1) ≠ 0 :=
    pow_ne_zero _ (Real.sinh_pos_iff.2 hρpos).ne'
  have hGinv : HasDerivAt (GhInv k R) (Real.sinh (rhoH k R t) ^ (k - 1))⁻¹ y := by
    have hGd : HasDerivAt (GhExt k R) (Real.sinh (rhoH k R t) ^ (k - 1)) (GhInv k R y) := by
      have : GhInv k R y = rhoH k R t := rfl
      rw [this]
      refine (hasDerivAt_Gh k _).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hρpos hρlt] with r hr
      exact GhExt_eq (Ioo_subset_Icc_self hr)
    exact hGd.of_local_left_inverse (continuous_GhInv k R).continuousAt hsinh
      (Eventually.of_forall fun z => GhExt_GhInv k R z)
  have hin : HasDerivAt (fun s => aH k R * Gs k s) (aH k R * Real.sin t ^ (k - 1)) t :=
    (hasDerivAt_Gs k t).const_mul _
  have := hGinv.comp t hin
  convert this using 1
  · rfl
  · field_simp

/-! ### Bounds on `Gₕ` -/

theorem sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) : Real.sinh u ≤ u * Real.cosh u := by
  set ψ : ℝ → ℝ := fun u => u * Real.cosh u - Real.sinh u with hψ
  have hd : ∀ x, HasDerivAt ψ (x * Real.sinh x) x := by
    intro x
    have := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
    convert this using 1
    · rfl
    · dsimp; ring
  have hmono : MonotoneOn ψ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    exact mul_nonneg (le_of_lt hx) (Real.sinh_nonneg_iff.2 (le_of_lt hx))
  have := hmono (self_mem_Ici) (show u ∈ Ici 0 from hu) hu
  simp only [hψ, zero_mul, Real.sinh_zero, sub_zero] at this
  linarith

theorem pow_le_Gh (k : ℕ) (hk : 0 < k) {r : ℝ} (hr : 0 ≤ r) : r ^ k / k ≤ Gh k r := by
  rw [← integral_pow_sub_one k hk r, Gh]
  refine intervalIntegral.integral_mono_on hr ((by fun_prop : Continuous fun u : ℝ =>
    u ^ (k - 1)).intervalIntegrable _ _) ((by fun_prop : Continuous fun u : ℝ =>
    Real.sinh u ^ (k - 1)).intervalIntegrable _ _) fun u hu => ?_
  exact pow_le_pow_left₀ hu.1 (Real.self_le_sinh_iff.2 hu.1) _

theorem Gh_le_pow (k : ℕ) (hk : 0 < k) {r : ℝ} (hr : 0 ≤ r) :
    Gh k r ≤ Real.cosh r ^ (k - 1) * (r ^ k / k) := by
  rw [← integral_pow_sub_one k hk r, ← intervalIntegral.integral_const_mul, Gh]
  refine intervalIntegral.integral_mono_on hr ((by fun_prop : Continuous fun u : ℝ =>
    Real.sinh u ^ (k - 1)).intervalIntegrable _ _) ((by fun_prop : Continuous fun u : ℝ =>
    Real.cosh r ^ (k - 1) * u ^ (k - 1)).intervalIntegrable _ _) fun u hu => ?_
  rw [← mul_pow]
  have h1 : Real.sinh u ≤ u * Real.cosh u := sinh_le_mul_cosh hu.1
  have h2 : Real.cosh u ≤ Real.cosh r := by
    rw [Real.cosh_le_cosh, abs_of_nonneg hu.1, abs_of_nonneg hr]; exact hu.2
  have h3 : u * Real.cosh u ≤ Real.cosh r * u := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right h2 hu.1
  exact pow_le_pow_left₀ (Real.sinh_nonneg_iff.2 hu.1) (h1.trans h3) _

/-! ### The limit of `ρ(t) / t` at `0` -/

theorem tendsto_rhoH_nhdsGT (hR : 0 < R) :
    Tendsto (rhoH k R) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (continuous_rhoH k R).tendsto 0
    rw [rhoH_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT pi_pos] with t ht
    exact rhoH_pos hR ht.1 ht.2.le

theorem tendsto_rhoH_div_pow (hk : 0 < k) (hR : 0 < R) :
    Tendsto (fun t => (rhoH k R t / t) ^ k) (𝓝[>] 0) (𝓝 (aH k R)) := by
  have hs1 : Tendsto (fun t => Real.sinc t ^ (k - 1)) (𝓝[>] 0) (𝓝 1) := by
    have this := (Real.continuous_sinc.pow (k - 1)).continuousAt (x := 0)
    dsimp only [ContinuousAt, Pi.pow_apply] at this
    rw [Real.sinc_zero, one_pow] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hc1 : Tendsto (fun t => Real.cosh (rhoH k R t) ^ (k - 1)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Tendsto (fun t => Real.cosh t ^ (k - 1)) (𝓝 0) (𝓝 1) := by
      have this := (Real.continuous_cosh.pow (k - 1)).continuousAt (x := 0)
      dsimp only [ContinuousAt, Pi.pow_apply] at this
      rw [Real.cosh_zero, one_pow] at this
      exact this
    exact hc.comp ((tendsto_rhoH_nhdsGT (k := k) hR).mono_right nhdsWithin_le_nhds)
  have hlow : Tendsto (fun t => aH k R * Real.sinc t ^ (k - 1) / Real.cosh (rhoH k R t) ^ (k - 1))
      (𝓝[>] 0) (𝓝 (aH k R)) := by
    have := (hs1.const_mul (aH k R)).div hc1 one_ne_zero
    rw [mul_one, div_one] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT pi_pos] with t ht
    obtain ⟨h1, h2⟩ := rhoH_spec (k := k) hR ⟨ht.1.le, ht.2.le⟩
    have hb1 := pow_le_Gs k hk ht.1.le ht.2.le
    have hb2 := Gh_le_pow k hk h1.1
    have hapos := aH_pos k hR
    have hkpos : (0:ℝ) < k := by exact_mod_cast hk
    have hcpos : 0 < Real.cosh (rhoH k R t) ^ (k - 1) := pow_pos (Real.cosh_pos _) _
    rw [div_le_iff₀ hcpos, div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos ht.1 k)]
    rw [h2] at hb2
    have h3 : aH k R * (Real.sinc t ^ (k - 1) * (t ^ k / k)) ≤
        Real.cosh (rhoH k R t) ^ (k - 1) * (rhoH k R t ^ k / k) :=
      (mul_le_mul_of_nonneg_left hb1 hapos.le).trans hb2
    have h4 := mul_le_mul_of_nonneg_right h3 hkpos.le
    have e1 : aH k R * (Real.sinc t ^ (k - 1) * (t ^ k / k)) * k =
        aH k R * Real.sinc t ^ (k - 1) * t ^ k := by field_simp
    have e2 : Real.cosh (rhoH k R t) ^ (k - 1) * (rhoH k R t ^ k / k) * k =
        rhoH k R t ^ k * Real.cosh (rhoH k R t) ^ (k - 1) := by field_simp
    linarith
  · filter_upwards [Ioo_mem_nhdsGT pi_pos] with t ht
    obtain ⟨h1, h2⟩ := rhoH_spec (k := k) hR ⟨ht.1.le, ht.2.le⟩
    have hb1 := pow_le_Gh k hk h1.1
    have hb2 := Gs_le_pow k hk ht.1.le ht.2.le
    have hapos := aH_pos k hR
    have hkpos : (0:ℝ) < k := by exact_mod_cast hk
    rw [div_pow, div_le_iff₀ (pow_pos ht.1 k)]
    rw [h2] at hb1
    have h3 := hb1.trans (mul_le_mul_of_nonneg_left hb2 hapos.le)
    have h4 := mul_le_mul_of_nonneg_right h3 hkpos.le
    have e1 : rhoH k R t ^ k / k * k = rhoH k R t ^ k := by field_simp
    have e2 : aH k R * (t ^ k / k) * k = aH k R * t ^ k := by field_simp
    linarith

/-- `ρ(t) / t → a^{1/k}` as `t → 0+`. -/
theorem tendsto_rhoH_div (hk : 0 < k) (hR : 0 < R) :
    Tendsto (fun t => rhoH k R t / t) (𝓝[>] 0) (𝓝 (aH k R ^ ((k : ℝ)⁻¹))) := by
  have h := ((Real.continuousAt_rpow_const _ ((k : ℝ)⁻¹)
    (Or.inl (aH_pos k hR).ne')).tendsto).comp (tendsto_rhoH_div_pow hk hR)
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with t ht
  have hρ := rhoH_pos (k := k) hR ht.1 ht.2.le
  exact Real.pow_rpow_inv_natCast (div_pos hρ ht.1).le hk.ne'

/-! ### The transversal stretching factor `κ` -/

/-- `κ(t) = sinh ρ(t) / sin t`, extended continuously by `a^{1/k}` at `0`. -/
def kapH (k : ℕ) (R t : ℝ) : ℝ :=
  if t = 0 then aH k R ^ ((k : ℝ)⁻¹) else Real.sinh (rhoH k R t) / Real.sin t

theorem kapH_of_ne {t : ℝ} (ht : t ≠ 0) : kapH k R t = Real.sinh (rhoH k R t) / Real.sin t := by
  simp [kapH, ht]

theorem sinh_rhoH_eq {t : ℝ} (ht : t ∈ Ico 0 π) :
    Real.sinh (rhoH k R t) = kapH k R t * Real.sin t := by
  rcases ht.1.lt_or_eq with h | h
  · rw [kapH_of_ne h.ne', div_mul_cancel₀ _ (Real.sin_pos_of_pos_of_lt_pi h ht.2).ne']
  · rw [← h, rhoH_zero]; simp

theorem kapH_pos (hR : 0 < R) {t : ℝ} (ht : t ∈ Ico 0 π) : 0 < kapH k R t := by
  rcases ht.1.lt_or_eq with h | h
  · rw [kapH_of_ne h.ne']
    exact div_pos (Real.sinh_pos_iff.2 (rhoH_pos hR h ht.2.le))
      (Real.sin_pos_of_pos_of_lt_pi h ht.2)
  · rw [← h]; simp only [kapH, if_true]
    exact Real.rpow_pos_of_pos (aH_pos k hR) _

theorem tendsto_sinh_div_self : Tendsto (fun x => Real.sinh x / x) (𝓝[>] 0) (𝓝 1) := by
  have hc : Tendsto Real.cosh (𝓝[>] 0) (𝓝 1) := by
    have := (Real.continuous_cosh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [le_div_iff₀ hx, one_mul]
    exact Real.self_le_sinh_iff.2 (le_of_lt hx)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [div_le_iff₀ hx, mul_comm]
    exact sinh_le_mul_cosh (le_of_lt hx)

theorem tendsto_kapH (hk : 0 < k) (hR : 0 < R) :
    Tendsto (fun t => Real.sinh (rhoH k R t) / Real.sin t) (𝓝[>] 0)
      (𝓝 (aH k R ^ ((k : ℝ)⁻¹))) := by
  have h1 : Tendsto (fun t => Real.sinh (rhoH k R t) / rhoH k R t) (𝓝[>] 0) (𝓝 1) :=
    tendsto_sinh_div_self.comp (tendsto_rhoH_nhdsGT hR)
  have h2 : Tendsto Real.sinc (𝓝[>] 0) (𝓝 1) := by
    have := (Real.continuous_sinc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa using this
  have h := (h1.mul (tendsto_rhoH_div hk hR)).div h2 one_ne_zero
  rw [one_mul, div_one] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with t ht
  have hρ := rhoH_pos (k := k) hR ht.1 ht.2.le
  simp only [Pi.div_apply]
  rw [Real.sinc_of_ne_zero ht.1.ne']
  have hs : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  have ht0 : t ≠ 0 := ht.1.ne'
  have hρ0 : rhoH k R t ≠ 0 := hρ.ne'
  field_simp

theorem continuousOn_kapH (hk : 0 < k) (hR : 0 < R) :
    ContinuousOn (kapH k R) (Ico 0 π) := by
  intro t ht
  rcases ht.1.lt_or_eq with h | h
  · have hc : ContinuousAt (fun t => Real.sinh (rhoH k R t) / Real.sin t) t :=
      ((Real.continuous_sinh.comp (continuous_rhoH k R)).continuousAt).div
        Real.continuous_sin.continuousAt (Real.sin_pos_of_pos_of_lt_pi h ht.2).ne'
    refine (hc.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [lt_mem_nhds h] with s hs
    exact kapH_of_ne hs.ne'
  · subst h
    have : ContinuousWithinAt (kapH k R) (Ioi 0) 0 := by
      have h : Tendsto (kapH k R) (𝓝[>] 0) (𝓝 (aH k R ^ ((k : ℝ)⁻¹))) := by
        refine (tendsto_kapH hk hR).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (kapH_of_ne (ne_of_gt hs)).symm
      have h0 : kapH k R 0 = aH k R ^ ((k : ℝ)⁻¹) := by simp [kapH]
      rw [ContinuousWithinAt, h0]
      exact h
    exact (continuousWithinAt_Ioi_iff_Ici.1 this).mono Ico_subset_Ici_self

/-! ### The key inequality `a ≤ κ^k` -/

/-- `k Gₕ(r) ≤ sinh^k r` for `r ≥ 0`. -/
theorem Gh_le_sinh_pow (hk : 0 < k) {r : ℝ} (hr : 0 ≤ r) : k * Gh k r ≤ Real.sinh r ^ k := by
  set ψ : ℝ → ℝ := fun r => Real.sinh r ^ k - k * Gh k r with hψ
  have hd : ∀ x, HasDerivAt ψ (k * Real.sinh x ^ (k - 1) * (Real.cosh x - 1)) x := by
    intro x
    have h1 : HasDerivAt (Real.sinh ^ k) (k * Real.sinh x ^ (k - 1) * Real.cosh x) x :=
      (Real.hasDerivAt_sinh x).pow k
    have h2 := (hasDerivAt_Gh k x).const_mul (k : ℝ)
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn ψ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg k)
      (pow_nonneg (Real.sinh_nonneg_iff.2 (le_of_lt hx)) _))
      (by linarith [Real.one_le_cosh x])
  have := hmono (self_mem_Ici) (show r ∈ Ici 0 from hr) hr
  simp only [hψ, Real.sinh_zero, Gh_zero, mul_zero, sub_zero, zero_pow hk.ne'] at this
  linarith

/-- `sin^k r ≤ k G(r)` for `r ∈ [0, π]`. -/
theorem sin_pow_le_Gs (hk : 0 < k) {r : ℝ} (hr : r ∈ Icc 0 π) : Real.sin r ^ k ≤ k * Gs k r := by
  set ψ : ℝ → ℝ := fun r => k * Gs k r - Real.sin r ^ k with hψ
  have hd : ∀ x, HasDerivAt ψ (k * Real.sin x ^ (k - 1) * (1 - Real.cos x)) x := by
    intro x
    have h1 : HasDerivAt (Real.sin ^ k) (k * Real.sin x ^ (k - 1) * Real.cos x) x :=
      (Real.hasDerivAt_sin x).pow k
    have h2 := (hasDerivAt_Gs k x).const_mul (k : ℝ)
    convert h2.sub h1 using 1
    ring
  have hmono : MonotoneOn ψ (Icc 0 π) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 π)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg k)
      (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le) _))
      (by linarith [Real.cos_le_one x])
  have := hmono ⟨le_rfl, pi_pos.le⟩ hr hr.1
  simp only [hψ, Real.sin_zero, Gs_zero, mul_zero, sub_zero, zero_pow hk.ne'] at this
  linarith

/-- **The key inequality** `a ≤ κ^k` (the radial stretching is the smallest one). -/
theorem aH_le_kapH_pow (hk : 0 < k) (hR : 0 < R) {t : ℝ} (ht : t ∈ Ico 0 π) :
    aH k R ≤ kapH k R t ^ k := by
  rcases ht.1.lt_or_eq with h | h
  · obtain ⟨h1, h2⟩ := rhoH_spec (k := k) hR ⟨ht.1, ht.2.le⟩
    have hA := Gh_le_sinh_pow hk h1.1 (k := k)
    have hB := sin_pow_le_Gs hk ⟨ht.1, ht.2.le⟩ (k := k)
    rw [h2, sinh_rhoH_eq ht, mul_pow] at hA
    have ha := aH_pos k hR
    have hst := pow_pos (Real.sin_pos_of_pos_of_lt_pi h ht.2) k
    have h3 : aH k R * Real.sin t ^ k ≤ kapH k R t ^ k * Real.sin t ^ k := by
      have := mul_le_mul_of_nonneg_left hB ha.le
      nlinarith
    exact le_of_mul_le_mul_right h3 hst
  · rw [← h]; simp only [kapH, if_true]
    rw [Real.rpow_inv_natCast_pow (aH_pos k hR).le hk.ne']

/-- The derivative of `ρ` is `a / κ^{k-1}`. -/
theorem hasDerivAt_rhoH' (hR : 0 < R) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    HasDerivAt (rhoH k R) (aH k R / kapH k R t ^ (k - 1)) t := by
  convert hasDerivAt_rhoH (k := k) hR ht using 1
  rw [kapH_of_ne ht.1.ne', div_pow]
  have hs : Real.sin t ^ (k - 1) ≠ 0 := pow_ne_zero _ (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  field_simp

theorem deriv_rhoH_le_kapH (hk : 0 < k) (hR : 0 < R) {u : ℝ} (hu : u ∈ Ico 0 π) :
    aH k R / kapH k R u ^ (k - 1) ≤ kapH k R u := by
  have hκ := kapH_pos (k := k) hR hu
  have h := aH_le_kapH_pow hk hR hu
  rw [div_le_iff₀ (pow_pos hκ _), ← pow_succ', Nat.sub_add_cancel hk]
  exact h

end HRad

end BallWaist
