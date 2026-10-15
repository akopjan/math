module

public import RequestProject.BallWaist.HypJac

/-!
# Theorem 1.1, hyperbolic case (main part)

We feed the radial map `H : 𝕊ⁿ → ℍⁿ` of `HypMap.lean` into the abstract transfer argument
(`TransferData.waist`).
-/

@[expose] public section

noncomputable section

namespace BallWaist

namespace HypMap

open MeasureTheory Metric Set Filter Topology Waist Rad HRad SphMap
open scoped RealInnerProductSpace ENNReal

variable {n k : ℕ} {R : ℝ}

theorem hypDist_comm (x y : V n) : hypDist x y = hypDist y x := by
  unfold hypDist; rw [norm_sub_rev, mul_comm (1 - ‖x‖ ^ 2)]

theorem hypVolume_compl_ball (n : ℕ) : hypVolume n (ball (0 : V n) 1)ᶜ = 0 := by
  rw [hypVolume_apply n measurableSet_ball.compl]
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x => ?_)
  by_cases hx : ‖x‖ < 1
  · have : x ∉ (ball (0 : V n) 1)ᶜ := by simp [mem_ball, hx]
    simp [indicator, this]
  · simp [densH, indicator, hx]

theorem hypVolume_closedBall_ne_top {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    hypVolume n (closedBall (0 : V n) r) ≠ ⊤ := by
  rw [hypVolume_apply n measurableSet_closedBall]
  have h1 : 0 < 1 - r ^ 2 := by nlinarith
  refine ne_top_of_le_ne_top (b := ∫⁻ x, (closedBall (0 : V n) r).indicator
    (fun _ => ENNReal.ofReal ((2 / (1 - r ^ 2)) ^ n)) x) ?_ (lintegral_mono fun x => ?_)
  · rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  · by_cases hx : x ∈ closedBall (0 : V n) r
    · have hxr : ‖x‖ ≤ r := by simpa using hx
      have hx1 : ‖x‖ < 1 := hxr.trans_lt hr
      simp only [indicator, hx, if_true, Pi.one_apply, one_mul, densH, mem_Iio, hx1]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ?_ ?_ n)
      · have : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
        exact div_nonneg zero_le_two this.le
      · have h2 : 1 - r ^ 2 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
        exact div_le_div_of_nonneg_left zero_le_two h1 h2
    · simp [indicator, hx]

/-- Points at hyperbolic distance `≤ 1` from the closed ball `B(R)` stay in a compact part of the
Poincaré ball. -/
theorem nbhd_subset (R : ℝ) : ∃ r1, 0 ≤ r1 ∧ r1 < 1 ∧
    nbhd hypDist (hypClosedBall n R) 1 ⊆ closedBall (0 : V n) r1 ∪ (ball (0 : V n) 1)ᶜ := by
  set T := sig R with hT
  set c := Real.cosh 1 with hc
  have hT1 : T < 1 := sig_lt_one R
  have hc1 : 1 < c := by
    rw [hc]; exact Real.one_lt_cosh.2 one_ne_zero
  set r1 := max ((1 + |T|) / 2) (1 - (1 - |T|) ^ 2 / (4 * (c - 1))) with hr1
  have hT1' : |T| < 1 := abs_sig_lt_one R
  have hTa := abs_nonneg T
  have hpos : 0 < (1 - |T|) ^ 2 / (4 * (c - 1)) := by
    have : 0 < 1 - |T| := by linarith
    exact div_pos (pow_pos this 2) (by linarith)
  refine ⟨r1, le_max_of_le_left (by linarith), max_lt (by linarith) (by linarith), ?_⟩
  rintro x ⟨y, hy, hxy⟩
  by_cases hx : ‖x‖ < 1
  swap
  · right; simpa [mem_ball] using hx
  left
  rw [hypClosedBall_eq] at hy
  have hyT : ‖y‖ ≤ T := by simpa using hy
  have hyT' : ‖y‖ ≤ |T| := hyT.trans (le_abs_self T)
  have hy1 : ‖y‖ < 1 := hyT'.trans_lt hT1'
  rw [hypDist_le_iff hx hy1 zero_le_one, hypArg] at hxy
  have hx2 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hy2 : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hy2' : 1 - ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
  have hmain : 2 * ‖x - y‖ ^ 2 ≤ (c - 1) * ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) := by
    have hdiv : 2 * ‖x - y‖ ^ 2 / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) ≤ c - 1 := by
      rw [hc]; linarith
    exact (div_le_iff₀ (mul_pos hx2 hy2)).1 hdiv
  have h3 : (c - 1) * ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) ≤ 2 * (c - 1) * (1 - ‖x‖) := by
    have h4 : (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) ≤ 1 - ‖x‖ ^ 2 := by nlinarith
    have h5 : 1 - ‖x‖ ^ 2 ≤ 2 * (1 - ‖x‖) := by nlinarith [norm_nonneg x]
    nlinarith
  rw [mem_closedBall, dist_zero_right]
  by_contra hcon
  push_neg at hcon
  have ha : (1 + |T|) / 2 < ‖x‖ := (le_max_left _ _).trans_lt hcon
  have hb : 1 - (1 - |T|) ^ 2 / (4 * (c - 1)) < ‖x‖ := (le_max_right _ _).trans_lt hcon
  have hd : ‖x‖ - |T| ≤ ‖x - y‖ := by
    have := norm_sub_norm_le x y
    linarith
  have hd2 : ((1 - |T|) / 2) ^ 2 < ‖x - y‖ ^ 2 := by
    have h0 : 0 ≤ (1 - |T|) / 2 := by linarith
    exact pow_lt_pow_left₀ (by linarith) h0 two_ne_zero
  have h6 : (c - 1) * (1 - ‖x‖) < (1 - |T|) ^ 2 / 4 := by
    have h7 : 1 - ‖x‖ < (1 - |T|) ^ 2 / (4 * (c - 1)) := by linarith
    have := mul_lt_mul_of_pos_left h7 (show 0 < c - 1 by linarith)
    have hc0 : c - 1 ≠ 0 := by linarith
    have e : (c - 1) * ((1 - |T|) ^ 2 / (4 * (c - 1))) = (1 - |T|) ^ 2 / 4 := by
      field_simp
    linarith
  nlinarith

theorem fin_nbhd (R : ℝ) : ∃ τm > 0, hypVolume n (nbhd hypDist (hypClosedBall n R) τm) ≠ ⊤ := by
  obtain ⟨r1, hr0, hr1, hsub⟩ := nbhd_subset (n := n) R
  refine ⟨1, one_pos, ne_top_of_le_ne_top ?_ (measure_mono hsub)⟩
  refine ne_top_of_le_ne_top ?_ (measure_union_le _ _)
  rw [hypVolume_compl_ball, add_zero]
  exact hypVolume_closedBall_ne_top hr0 hr1

/-- The transfer data for the hyperbolic ball of radius `R` around the origin. -/
def transferData (hk : 0 < k) (hkn : k ≤ n) (hR : 0 < R) : TransferData n k (V n) where
  μ := hypVolume n
  d := hypDist
  S := ball 0 1
  C := hypClosedBall n R
  H := Hh k R
  L := kapH k R
  a := aH k R
  d_symm := hypDist_comm
  S_meas := measurableSet_ball
  μ_compl := hypVolume_compl_ball n
  C_compact := by rw [hypClosedBall_eq]; exact isCompact_closedBall _ _
  C_sub := by
    rw [hypClosedBall_eq]
    exact closedBall_subset_ball (sig_lt_one R)
  d_cont := by
    refine continuousOn_hypDist.mono ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [hypClosedBall_eq] at hy
    refine ⟨by simpa using hx, ?_⟩
    have : ‖y‖ ≤ sig R := by simpa using hy
    exact this.trans_lt (sig_lt_one R)
  fin := fin_nbhd R
  H_mem := fun x hx => ⟨norm_Hh_lt hR hx, by
    rw [hypDist_Hh_zero hR hx]; exact (rhoH_spec hR ⟨d0_nonneg x, hx.le⟩).1.2⟩
  H_cont := fun _ hθ => continuousOn_Hh hk hR hθ
  a_pos := aH_pos k hR
  L_cont := continuousOn_kapH hk hR
  L_pos := fun _ ht => kapH_pos hR ht
  lip := Hh_lip hk hR
  jac := Hh_jac hk hkn hR

/-- `vol(B_ℍᵏ(R)) ≤ a · vol(𝕊ᵏ)`. -/
theorem hypVolume_hypBall_le_aH (hk : 0 < k) (hR : 0 < R) :
    hypVolume k (hypBall k R) ≤ ENNReal.ofReal (aH k R) * sphereMeasure k univ := by
  refine (hypVolume_hypBall_le hk hR).trans (le_of_eq ?_)
  rw [sphereMeasure_univ_eq hk, mul_left_comm, ← ENNReal.ofReal_mul (aH_pos k hR).le, aH,
    div_mul_cancel₀ _ (Gs_pos k Real.pi_pos le_rfl).ne']

end HypMap

open MeasureTheory Metric Set Filter Topology Waist

/-- **Theorem 1.1, hyperbolic case, `0 < k < n`, `0 < R`.** -/
theorem waist_hyperbolic_ball_main {n k : ℕ} (hk : 0 < k) (hkn : k < n) {R : ℝ} (hR : 0 < R)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n - k)))
    (hf : ContinuousOn f (hypClosedBall n R)) :
    ∃ y, hypVolume k (hypBall k R) ≤
      lowerMink (hypVolume n) hypDist n k (hypClosedBall n R ∩ f ⁻¹' {y}) := by
  obtain ⟨y, hy⟩ := (HypMap.transferData hk hkn.le hR).waist hk hkn f hf
  exact ⟨y, (HypMap.hypVolume_hypBall_le_aH hk hR).trans hy⟩

end BallWaist
