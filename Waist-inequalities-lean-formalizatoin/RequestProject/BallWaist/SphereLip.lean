module

public import RequestProject.BallWaist.SphereMap
public import RequestProject.Waist.Levy

/-!
# The local Lipschitz estimate for the radial map `H`

We compare `1 - cos d(x, y)` and `1 - cos d(Hx, Hy)`: writing `tᵢ`, `ρᵢ = ρ(tᵢ)`, `κᵢ = κ(tᵢ)` and
`D = sin t₁ sin t₂ - ⟪u₁, u₂⟫ ≥ 0`,
`1 - cos d(x, y) = (1 - cos (t₁ - t₂)) + D` and `1 - cos d(Hx, Hy) = (1 - cos (ρ₁ - ρ₂)) + κ₁κ₂ D`.
Since `ρ' = a / κ^{k-1} ≤ κ` and `κ` is uniformly continuous, both terms are multiplied by at most
`(1 + o(1)) κ₁²`.
-/

@[expose] public section

noncomputable section

namespace BallWaist

namespace SphMap

open MeasureTheory Metric Set Filter Topology Waist Rad
open scoped RealInnerProductSpace ENNReal

variable {n k : ℕ} {R : ℝ}

/-- `sinc(r)² s² / 2 ≤ 1 - cos s` for `0 ≤ s ≤ 2r`, `r ≤ π`. -/
theorem sinc_sq_mul_le_one_sub_cos {r s : ℝ} (hs : 0 ≤ s) (hsr : s ≤ 2 * r) (hr : r ≤ Real.pi) :
    Real.sinc r ^ 2 * s ^ 2 / 2 ≤ 1 - Real.cos s := by
  have h1 := sinc_mul_le_sin (r := r) (u := s / 2) (by linarith) (by linarith) hr
  have hr0 : 0 ≤ r := by linarith
  have hsinc : 0 ≤ Real.sinc r := by
    rcases hr0.lt_or_eq with h | h
    · rw [Real.sinc_of_ne_zero h.ne']
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hr0 hr) hr0
    · rw [← h]; simp
  have h2 : 0 ≤ Real.sinc r * (s / 2) := mul_nonneg hsinc (by linarith)
  have hc : Real.cos s = 1 - 2 * Real.sin (s / 2) ^ 2 := by
    have := Real.cos_two_mul (s / 2)
    rw [show 2 * (s / 2) = s by ring, Real.cos_sq'] at this
    linarith
  rw [hc]
  nlinarith [mul_le_mul h1 h1 h2 (h2.trans h1)]

theorem abs_d0_sub_le (x y : Sph n) : |d0 x - d0 y| ≤ geoDist x y := by
  have h1 := geoDist_triangle x y (basePoint n)
  have h2 := geoDist_triangle y x (basePoint n)
  rw [geoDist_comm y x] at h2
  unfold d0
  rw [abs_le]; constructor <;> linarith

theorem cos_geoDist_eq (x y : Sph n) :
    Real.cos (geoDist x y) = Real.cos (d0 x) * Real.cos (d0 y) + ⟪uvec x, uvec y⟫ := by
  rw [geoDist, InnerProductGeometry.cos_angle, norm_coe_sph, norm_coe_sph, mul_one, div_one,
    coe_eq x, coe_eq y]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_e0, inner_uvec_e0]
  rw [real_inner_comm (uvec y) (e0 n), inner_uvec_e0]
  ring

theorem cos_geoDist_Hmap_eq (hR : 0 < R) (hRπ : R ≤ Real.pi) {x y : Sph n}
    (hx : d0 x < Real.pi) (hy : d0 y < Real.pi) :
    Real.cos (geoDist (Hmap k R x) (Hmap k R y)) =
      Real.cos (rho k R (d0 x)) * Real.cos (rho k R (d0 y)) +
        kap k R (d0 x) * kap k R (d0 y) * ⟪uvec x, uvec y⟫ := by
  rw [geoDist, InnerProductGeometry.cos_angle, coe_Hmap hR hRπ hx, coe_Hmap hR hRπ hy,
    norm_hvec hR hRπ hx, norm_hvec hR hRπ hy, mul_one, div_one, hvec, hvec]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_e0, inner_uvec_e0]
  rw [real_inner_comm (uvec y) (e0 n), inner_uvec_e0]
  ring

theorem deriv_rho_le_kap (hk : 0 < k) (hR : 0 < R) (hRπ : R ≤ Real.pi) {u : ℝ}
    (hu : u ∈ Ioo 0 Real.pi) : aR k R / kap k R u ^ (k - 1) ≤ kap k R u := by
  have hκ := kap_pos (k := k) hR hRπ ⟨hu.1.le, hu.2⟩
  have h := aR_le_kap_pow hk hR hRπ ⟨hu.1.le, hu.2⟩
  rw [div_le_iff₀ (pow_pos hκ _), ← pow_succ', Nat.sub_add_cancel hk]
  exact h

theorem rho_sub_le_of_le (hk : 0 < k) (hR : 0 < R) (hRπ : R ≤ Real.pi) {b L s t : ℝ}
    (hb : b < Real.pi) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ b)
    (hL : ∀ u ∈ Ioo s t, kap k R u ≤ L) :
    |rho k R s - rho k R t| ≤ L * |s - t| := by
  rcases hst.lt_or_eq with hlt | heq
  · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (rho k R)
      (fun u => aR k R / kap k R u ^ (k - 1)) hlt (continuous_rho k R).continuousOn
      (fun u hu => hasDerivAt_rho' hR hRπ ⟨hs.trans_lt hu.1, hu.2.trans_le (ht.trans hb.le)⟩)
    have hcI : c ∈ Ioo 0 Real.pi := ⟨hs.trans_lt hc.1, hc.2.trans_le (ht.trans hb.le)⟩
    have hd1 := deriv_rho_le_kap hk hR hRπ hcI
    have hd0 : 0 ≤ aR k R / kap k R c ^ (k - 1) :=
      div_nonneg (aR_pos k hR hRπ).le (pow_nonneg (kap_pos hR hRπ ⟨hcI.1.le, hcI.2⟩).le _)
    rw [hcd] at hd1 hd0
    have hts : 0 < t - s := by linarith
    rw [le_div_iff₀ hts, zero_mul] at hd0
    rw [div_le_iff₀ hts] at hd1
    rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_pos hts]
    nlinarith [hL c hc]
  · subst heq; simp

/-- Mean value estimate for `ρ`. -/
theorem abs_rho_sub_le (hk : 0 < k) (hR : 0 < R) (hRπ : R ≤ Real.pi) {b L s t : ℝ}
    (hb : b < Real.pi) (hs : s ∈ Icc 0 b) (ht : t ∈ Icc 0 b)
    (hL : ∀ u ∈ uIcc s t, kap k R u ≤ L) :
    |rho k R s - rho k R t| ≤ L * |s - t| := by
  rcases le_total s t with h | h
  · exact rho_sub_le_of_le hk hR hRπ hb hs.1 h ht.2 fun u hu =>
      hL u (Icc_subset_uIcc (Ioo_subset_Icc_self hu))
  · rw [abs_sub_comm, abs_sub_comm s]
    exact rho_sub_le_of_le hk hR hRπ hb ht.1 h hs.2 fun u hu =>
      hL u (Icc_subset_uIcc' (Ioo_subset_Icc_self hu))

theorem sinc_pi_div_two : Real.sinc (Real.pi / 2) = 2 / Real.pi := by
  rw [Real.sinc_of_ne_zero (by positivity), Real.sin_pi_div_two]
  field_simp

/-- The pointwise comparison underlying the Lipschitz estimate. -/
theorem lip_core (hR : 0 < R) (hRπ : R ≤ Real.pi) {q r0 : ℝ} (hq : 1 ≤ q) (hr0 : 0 < r0)
    (hr0π : r0 ≤ Real.pi / 2) (hsinc : 1 ≤ q * Real.sinc r0) {x y : Sph n}
    (hx : d0 x < Real.pi) (hy : d0 y < Real.pi) (hd : geoDist x y ≤ 2 * r0)
    (hρ : |rho k R (d0 x) - rho k R (d0 y)| ≤ q * kap k R (d0 x) * |d0 x - d0 y|)
    (hκ2 : kap k R (d0 y) ≤ q * kap k R (d0 x))
    (hsmall : Real.pi / 2 * q ^ 2 * kap k R (d0 x) * geoDist x y ≤ 2 * r0) :
    geoDist (Hmap k R x) (Hmap k R y) ≤ q ^ 3 * kap k R (d0 x) * geoDist x y := by
  set t1 := d0 x
  set t2 := d0 y
  set d := geoDist x y
  set d' := geoDist (Hmap k R x) (Hmap k R y)
  set κ1 := kap k R t1
  set κ2 := kap k R t2
  set P := ⟪uvec x, uvec y⟫
  have hcd : Real.cos d = Real.cos t1 * Real.cos t2 + P := cos_geoDist_eq x y
  have hcd' : Real.cos d' = Real.cos (rho k R t1) * Real.cos (rho k R t2) + κ1 * κ2 * P :=
    cos_geoDist_Hmap_eq hR hRπ hx hy
  have hP : P ≤ Real.sin t1 * Real.sin t2 := by
    have := real_inner_le_norm (uvec x) (uvec y)
    rwa [norm_uvec, norm_uvec] at this
  have hs1 : Real.sin (rho k R t1) = κ1 * Real.sin t1 := sin_rho_eq hR hRπ ⟨d0_nonneg x, hx⟩
  have hs2 : Real.sin (rho k R t2) = κ2 * Real.sin t2 := sin_rho_eq hR hRπ ⟨d0_nonneg y, hy⟩
  have hκ1 : 0 < κ1 := kap_pos hR hRπ ⟨d0_nonneg x, hx⟩
  have hκ2' : 0 < κ2 := kap_pos hR hRπ ⟨d0_nonneg y, hy⟩
  have hd0 : 0 ≤ d := geoDist_nonneg x y
  have hd'0 : 0 ≤ d' := geoDist_nonneg _ _
  have hd'π : d' ≤ Real.pi := geoDist_le_pi _ _
  have hDnn : 0 ≤ Real.sin t1 * Real.sin t2 - P := by linarith
  have E1 : 1 - Real.cos d = (1 - Real.cos (t1 - t2)) + (Real.sin t1 * Real.sin t2 - P) := by
    rw [hcd, Real.cos_sub]; ring
  have E2 : 1 - Real.cos d' = (1 - Real.cos (rho k R t1 - rho k R t2)) +
      κ1 * κ2 * (Real.sin t1 * Real.sin t2 - P) := by
    rw [hcd', Real.cos_sub, hs1, hs2]; ring
  have B1 : 1 - Real.cos (rho k R t1 - rho k R t2) ≤ (q * κ1) ^ 2 * (t1 - t2) ^ 2 / 2 := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := rho k R t1 - rho k R t2)
    have h2 : (rho k R t1 - rho k R t2) ^ 2 ≤ (q * κ1 * |t1 - t2|) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hρ 2
    rw [mul_pow (q * κ1), sq_abs] at h2
    linarith
  have hsq : 1 ≤ q ^ 2 * Real.sinc r0 ^ 2 := by
    have := mul_le_mul hsinc hsinc zero_le_one (by linarith)
    linarith [show (q * Real.sinc r0) * (q * Real.sinc r0) = q ^ 2 * Real.sinc r0 ^ 2 by ring]
  have B2 : (t1 - t2) ^ 2 / 2 ≤ q ^ 2 * (1 - Real.cos (t1 - t2)) := by
    have hs := sinc_sq_mul_le_one_sub_cos (r := r0) (s := |t1 - t2|) (abs_nonneg _)
      ((abs_d0_sub_le x y).trans hd) (by linarith [Real.pi_pos])
    rw [Real.cos_abs, sq_abs] at hs
    have h0 : 0 ≤ (t1 - t2) ^ 2 / 2 := by positivity
    have h5 := mul_le_mul_of_nonneg_right hsq h0
    have h6 := mul_le_mul_of_nonneg_left hs (sq_nonneg q)
    nlinarith only [h5, h6]
  have hq3 : 1 ≤ q ^ 3 := one_le_pow₀ hq
  have hq4 : q ≤ q ^ 4 := by
    have := mul_le_mul_of_nonneg_left hq3 (show 0 ≤ q by linarith)
    linarith [show q * q ^ 3 = q ^ 4 by ring]
  have B3 : κ1 * κ2 ≤ q ^ 4 * κ1 ^ 2 := by
    have h1 : κ1 * κ2 ≤ κ1 * (q * κ1) := mul_le_mul_of_nonneg_left hκ2 hκ1.le
    have h2 := mul_le_mul_of_nonneg_right hq4 (sq_nonneg κ1)
    linarith [show κ1 * (q * κ1) = q * κ1 ^ 2 by ring]
  have hmain : 1 - Real.cos d' ≤ q ^ 4 * κ1 ^ 2 * (1 - Real.cos d) := by
    rw [E1, E2]
    have h1 : (q * κ1) ^ 2 * (t1 - t2) ^ 2 / 2 ≤ q ^ 4 * κ1 ^ 2 * (1 - Real.cos (t1 - t2)) := by
      have := mul_le_mul_of_nonneg_left B2 (sq_nonneg (q * κ1))
      have e1 : (q * κ1) ^ 2 * ((t1 - t2) ^ 2 / 2) = (q * κ1) ^ 2 * (t1 - t2) ^ 2 / 2 := by ring
      have e2 : (q * κ1) ^ 2 * (q ^ 2 * (1 - Real.cos (t1 - t2))) =
        q ^ 4 * κ1 ^ 2 * (1 - Real.cos (t1 - t2)) := by ring
      linarith
    have h2 := mul_le_mul_of_nonneg_right B3 hDnn
    have e3 : q ^ 4 * κ1 ^ 2 * (1 - Real.cos (t1 - t2) + (Real.sin t1 * Real.sin t2 - P)) =
      q ^ 4 * κ1 ^ 2 * (1 - Real.cos (t1 - t2)) +
        q ^ 4 * κ1 ^ 2 * (Real.sin t1 * Real.sin t2 - P) := by ring
    linarith
  have hcosd := Real.one_sub_sq_div_two_le_cos (x := d)
  have hK : 0 ≤ q ^ 4 * κ1 ^ 2 := by positivity
  have hup : 1 - Real.cos d' ≤ q ^ 4 * κ1 ^ 2 * d ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_left (show 1 - Real.cos d ≤ d ^ 2 / 2 by linarith) hK
    linarith [show q ^ 4 * κ1 ^ 2 * (d ^ 2 / 2) = q ^ 4 * κ1 ^ 2 * d ^ 2 / 2 by ring]
  -- `d'` is small
  have hd'small : d' ≤ 2 * r0 := by
    have hs := sinc_sq_mul_le_one_sub_cos (r := Real.pi / 2) (s := d') hd'0 (by linarith) (by
      linarith [Real.pi_pos])
    rw [sinc_pi_div_two] at hs
    have hπ := Real.pi_pos
    have h1 : d' ^ 2 ≤ (Real.pi / 2 * q ^ 2 * κ1 * d) ^ 2 := by
      have h3 : (2 / Real.pi) ^ 2 * d' ^ 2 ≤ q ^ 4 * κ1 ^ 2 * d ^ 2 := by linarith
      have e : (Real.pi / 2 * q ^ 2 * κ1 * d) ^ 2 = (Real.pi / 2) ^ 2 * (q ^ 4 * κ1 ^ 2 * d ^ 2) := by
        ring
      rw [e]
      have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (Real.pi / 2))
      have e2 : (Real.pi / 2) ^ 2 * ((2 / Real.pi) ^ 2 * d' ^ 2) = d' ^ 2 := by
        field_simp
      linarith
    have h2 := (pow_le_pow_iff_left₀ hd'0 (by positivity) two_ne_zero).1 h1
    linarith
  have hs := sinc_sq_mul_le_one_sub_cos (r := r0) (s := d') hd'0 hd'small (by linarith [Real.pi_pos])
  have h1 : d' ^ 2 ≤ (q ^ 3 * κ1 * d) ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_right hsq (sq_nonneg d')
    have h5 : Real.sinc r0 ^ 2 * d' ^ 2 ≤ q ^ 4 * κ1 ^ 2 * d ^ 2 := by linarith
    have h4 := mul_le_mul_of_nonneg_left h5 (sq_nonneg q)
    have e1 : q ^ 2 * Real.sinc r0 ^ 2 * d' ^ 2 = q ^ 2 * (Real.sinc r0 ^ 2 * d' ^ 2) := by ring
    have e2 : q ^ 2 * (q ^ 4 * κ1 ^ 2 * d ^ 2) = (q ^ 3 * κ1 * d) ^ 2 := by ring
    linarith
  exact (pow_le_pow_iff_left₀ hd'0 (by positivity) two_ne_zero).1 h1

/-- **Local Lipschitz estimate**: near a point at distance `t < π` from `e₀`, `H` is
`(1 + ω) κ(t)`-Lipschitz. -/
theorem Hmap_lip (hk : 0 < k) (hR : 0 < R) (hRπ : R ≤ Real.pi) :
    ∀ θ > 0, ∀ ω > 0, ∃ δ > 0, ∀ x y : Sph n, d0 x ≤ Real.pi - θ → geoDist x y ≤ δ →
      geoDist (Hmap k R x) (Hmap k R y) ≤ (1 + ω) * kap k R (d0 x) * geoDist x y := by
  intro θ hθ ω hω
  have hπ := Real.pi_pos
  set θ' := min θ Real.pi with hθ'_def
  have hθ'0 : 0 < θ' := lt_min hθ hπ
  have hθ'π : θ' ≤ Real.pi := min_le_right _ _
  have hθ'θ : θ' ≤ θ := min_le_left _ _
  set b := Real.pi - θ' / 2 with hb_def
  have hb : b < Real.pi := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hsub : Icc 0 b ⊆ Ico 0 Real.pi := fun u hu => ⟨hu.1, hu.2.trans_lt hb⟩
  have hcont : ContinuousOn (kap k R) (Icc 0 b) := (continuousOn_kap hk hR hRπ).mono hsub
  have hcpt : IsCompact (Icc (0 : ℝ) b) := isCompact_Icc
  obtain ⟨tm, htm, hmin⟩ := hcpt.exists_isMinOn (nonempty_Icc.2 hb0) hcont
  obtain ⟨tM, htM, hmax⟩ := hcpt.exists_isMaxOn (nonempty_Icc.2 hb0) hcont
  set m := kap k R tm with hm_def
  set K := kap k R tM with hK_def
  have hm0 : 0 < m := kap_pos hR hRπ (hsub htm)
  have hK0 : 0 < K := kap_pos hR hRπ (hsub htM)
  set s := min (ω / 7) 1 with hs_def
  have hs0 : 0 < s := lt_min (by linarith) one_pos
  have hs1 : s ≤ 1 := min_le_right _ _
  have hsω : s ≤ ω / 7 := min_le_left _ _
  set q := 1 + s with hq_def
  have hq1 : 1 ≤ q := by linarith
  have hq3 : q ^ 3 ≤ 1 + ω := by
    have : q ^ 3 = 1 + s * (3 + 3 * s + s ^ 2) := by ring
    rw [this]; nlinarith
  obtain ⟨η, hη, hU⟩ := Metric.uniformContinuousOn_iff.1
    (hcpt.uniformContinuousOn_of_continuous hcont) (s * m) (mul_pos hs0 hm0)
  have hq_inv : 1 / q < Real.sinc 0 := by
    rw [Real.sinc_zero, div_lt_one (by linarith)]; linarith
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 1 / q < Real.sinc r ∧ r ∈ Ioo 0 (Real.pi / 2) :=
    (((Real.continuous_sinc.tendsto 0).eventually_const_lt hq_inv).filter_mono
      nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (by positivity))
  obtain ⟨r0, hr0s, hr0⟩ := hev.exists
  have hsinc : 1 ≤ q * Real.sinc r0 := by
    rw [div_lt_iff₀ (by linarith)] at hr0s; linarith
  have hC : 0 < Real.pi / 2 * q ^ 2 * K := by positivity
  refine ⟨min (min (2 * r0) (θ' / 2)) (min (η / 2) (2 * r0 / (Real.pi / 2 * q ^ 2 * K))),
    lt_min (lt_min (by linarith [hr0.1]) (by linarith)) (lt_min (by linarith)
      (div_pos (by linarith [hr0.1]) hC)), ?_⟩
  intro x y hx hxy
  have hδ1 : geoDist x y ≤ 2 * r0 := hxy.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ2 : geoDist x y ≤ θ' / 2 := hxy.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ3 : geoDist x y ≤ η / 2 := hxy.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ4 : geoDist x y ≤ 2 * r0 / (Real.pi / 2 * q ^ 2 * K) :=
    hxy.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hd0 := geoDist_nonneg x y
  have habs := abs_d0_sub_le x y
  have ht1 : d0 x ∈ Icc 0 b := ⟨d0_nonneg x, by linarith⟩
  have ht2 : d0 y ∈ Icc 0 b := ⟨d0_nonneg y, by
    have := abs_le.1 habs; linarith [this.1]⟩
  have hxπ : d0 x < Real.pi := ht1.2.trans_lt hb
  have hyπ : d0 y < Real.pi := ht2.2.trans_lt hb
  have hκ1m : m ≤ kap k R (d0 x) := hmin ht1
  have hκ1K : kap k R (d0 x) ≤ K := hmax ht1
  have hloc : ∀ u ∈ uIcc (d0 x) (d0 y), kap k R u ≤ q * kap k R (d0 x) := by
    intro u hu
    have huI : u ∈ Icc 0 b := by
      rcases le_total (d0 x) (d0 y) with h | h
      · rw [uIcc_of_le h] at hu; exact ⟨ht1.1.trans hu.1, hu.2.trans ht2.2⟩
      · rw [uIcc_of_ge h] at hu; exact ⟨ht2.1.trans hu.1, hu.2.trans ht1.2⟩
    have hdist : dist u (d0 x) < η := by
      rw [Real.dist_eq, abs_lt]
      have h2 := abs_le.1 habs
      rcases le_total (d0 x) (d0 y) with h | h
      · rw [uIcc_of_le h] at hu; constructor <;> linarith [hu.1, hu.2]
      · rw [uIcc_of_ge h] at hu; constructor <;> linarith [hu.1, hu.2]
    have h := hU u huI (d0 x) ht1 hdist
    rw [Real.dist_eq] at h
    have := (abs_lt.1 h).2
    nlinarith
  have hρ := abs_rho_sub_le hk hR hRπ hb ht1 ht2 hloc
  have hκ2 := hloc (d0 y) right_mem_uIcc
  have hsmall : Real.pi / 2 * q ^ 2 * kap k R (d0 x) * geoDist x y ≤ 2 * r0 := by
    rw [le_div_iff₀ hC] at hδ4
    have h1 : Real.pi / 2 * q ^ 2 * kap k R (d0 x) ≤ Real.pi / 2 * q ^ 2 * K := by
      gcongr
    calc Real.pi / 2 * q ^ 2 * kap k R (d0 x) * geoDist x y
        ≤ Real.pi / 2 * q ^ 2 * K * geoDist x y := mul_le_mul_of_nonneg_right h1 hd0
      _ = geoDist x y * (Real.pi / 2 * q ^ 2 * K) := mul_comm _ _
      _ ≤ 2 * r0 := hδ4
  have hcore := lip_core (k := k) hR hRπ hq1 hr0.1 hr0.2.le hsinc hxπ hyπ hδ1 hρ hκ2 hsmall
  have hκpos := kap_pos (k := k) hR hRπ ⟨d0_nonneg x, hxπ⟩
  calc geoDist (Hmap k R x) (Hmap k R y) ≤ q ^ 3 * kap k R (d0 x) * geoDist x y := hcore
    _ ≤ (1 + ω) * kap k R (d0 x) * geoDist x y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq3 hκpos.le) hd0

end SphMap

end BallWaist
