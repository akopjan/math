module

public import RequestProject.BallWaist.HypMap
public import RequestProject.BallWaist.SphereJac

/-!
# The Jacobian estimate for the hyperbolic radial map, and volumes of hyperbolic balls

* `norm_eq_sig_hypDist` — a point `x` of the Poincaré ball has Euclidean norm `σ(d(x, 0))`;
  hence hyperbolic balls around the origin are Euclidean balls of radius `σ(R)`.
* `lintegral_hypVolume_polar` — polar coordinates for the hyperbolic volume.
* `Hh_jac` — `H` multiplies volumes by `a κ(t)^{n-k}`.
* `hypVolume_hypBall_le` — `vol(B_ℍᵏ(R)) ≤ vol(𝕊^{k-1}) Gₕ(R)`.
-/

@[expose] public section

noncomputable section

namespace BallWaist

namespace HypMap

open MeasureTheory Metric Set Filter Topology Waist Rad HRad SphMap
open scoped RealInnerProductSpace ENNReal

variable {n k : ℕ} {R : ℝ}

/-! ### Hyperbolic balls around the origin -/

theorem norm_eq_sig_hypDist {x : V n} (hx : ‖x‖ < 1) : ‖x‖ = sig (hypDist x 0) := by
  have hs0 : 0 ≤ ‖x‖ := norm_nonneg x
  have h1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith
  have hA : 1 ≤ hypArg x 0 := one_le_hypArg hx (by simp)
  rw [hypDist_eq, sig, Real.sinh_arcosh hA, Real.cosh_arcosh hA, hypArg_zero hx]
  have e : ((1 + ‖x‖ ^ 2) / (1 - ‖x‖ ^ 2)) ^ 2 - 1 = (2 * ‖x‖ / (1 - ‖x‖ ^ 2)) ^ 2 := by
    field_simp; ring
  have e2 : 1 + (1 + ‖x‖ ^ 2) / (1 - ‖x‖ ^ 2) = 2 / (1 - ‖x‖ ^ 2) := by
    field_simp; ring
  rw [e, Real.sqrt_sq (by positivity), e2]
  field_simp

theorem hypDist_le_iff_norm_le {x : V n} (hx : ‖x‖ < 1) {r : ℝ} :
    hypDist x 0 ≤ r ↔ ‖x‖ ≤ sig r := by
  rw [norm_eq_sig_hypDist hx]; exact strictMono_sig.le_iff_le.symm

theorem hypDist_lt_iff_norm_lt {x : V n} (hx : ‖x‖ < 1) {r : ℝ} :
    hypDist x 0 < r ↔ ‖x‖ < sig r := by
  rw [norm_eq_sig_hypDist hx]; exact strictMono_sig.lt_iff_lt.symm

theorem sig_lt_one (r : ℝ) : sig r < 1 := (le_abs_self _).trans_lt (abs_sig_lt_one r)

theorem hypClosedBall_eq (n : ℕ) (R : ℝ) : hypClosedBall n R = closedBall 0 (sig R) := by
  ext x
  simp only [hypClosedBall, mem_setOf_eq, mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨hx, h⟩; exact (hypDist_le_iff_norm_le hx).1 h
  · intro h
    have hx : ‖x‖ < 1 := h.trans_lt (sig_lt_one R)
    exact ⟨hx, (hypDist_le_iff_norm_le hx).2 h⟩

theorem hypBall_eq (n : ℕ) (R : ℝ) : hypBall n R = ball 0 (sig R) := by
  ext x
  simp only [hypBall, mem_setOf_eq, mem_ball, dist_zero_right]
  constructor
  · rintro ⟨hx, h⟩; exact (hypDist_lt_iff_norm_lt hx).1 h
  · intro h
    have hx : ‖x‖ < 1 := h.trans (sig_lt_one R)
    exact ⟨hx, (hypDist_lt_iff_norm_lt hx).2 h⟩

/-! ### Polar coordinates for the hyperbolic volume -/

/-- The radial density of the hyperbolic volume in the Poincaré model. -/
def densH (n : ℕ) (s : ℝ) : ℝ≥0∞ :=
  (Iio (1 : ℝ)).indicator (fun s => ENNReal.ofReal ((2 / (1 - s ^ 2)) ^ n)) s

theorem measurable_densH (n : ℕ) : Measurable (densH n) :=
  (Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_Iio

theorem hypVolume_apply (n : ℕ) {A : Set (V n)} (hA : MeasurableSet A) :
    hypVolume n A = ∫⁻ x, A.indicator 1 x * densH n ‖x‖ := by
  rw [hypVolume, withDensity_apply _ hA, Measure.restrict_restrict hA,
    ← lintegral_indicator (hA.inter measurableSet_ball)]
  refine lintegral_congr fun x => ?_
  by_cases hxA : x ∈ A <;> by_cases hxb : ‖x‖ < 1 <;>
    simp [indicator, hxA, hxb, densH, mem_ball, dist_zero_right]

theorem lintegral_hypVolume_polar (hn : 0 < n) {A : Set (V n)} (hA : MeasurableSet A) :
    hypVolume n A = ∫⁻ v : sphere (0 : V n) 1, (∫⁻ s in Ioi (0 : ℝ),
      A.indicator 1 (s • (v : V n)) * densH n s * ENNReal.ofReal (s ^ (n - 1)))
        ∂((volume : Measure (V n)).toSphere) := by
  rw [hypVolume_apply n hA, lintegral_euclid_polar hn _
    (show Measurable fun x : V n => A.indicator 1 x * densH n ‖x‖ from
      (measurable_one.indicator hA).mul ((measurable_densH n).comp measurable_norm))]
  refine lintegral_congr fun v => ?_
  have hv : ‖(v : V n)‖ = 1 := by simp
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : (0 : ℝ) < s := hs
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hs', hv, mul_one]

/-! ### The radial map in polar coordinates -/

theorem measurable_kapH (k : ℕ) (R : ℝ) : Measurable (kapH k R) := by
  unfold kapH
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact ((Real.continuous_sinh.comp (continuous_rhoH k R)).measurable).div
    Real.continuous_sin.measurable

theorem measurable_Hh (k : ℕ) (R : ℝ) : Measurable (Hh (n := n) k R) := by
  unfold Hh psi
  have h_scalar : Measurable (fun x : Sph n => kapH k R (d0 x) / (1 + Real.cosh (rhoH k R (d0 x)))) := by
    refine ((measurable_kapH k R).comp measurable_d0).div ?_
    exact (continuous_const.add (Real.continuous_cosh.comp (continuous_rhoH k R))).measurable.comp
      measurable_d0
  exact h_scalar.smul (continuous_tl.comp continuous_subtype_val).measurable

theorem strictMonoOn_rhoH (hR : 0 < R) : StrictMonoOn (rhoH k R) (Icc 0 Real.pi) := by
  intro s hs t ht hst
  exact (GhIso k R).symm.strictMono (mul_lt_mul_of_pos_left (strictMonoOn_Gs k hs ht hst)
    (aH_pos k hR))

theorem tl_polarPt (v : V n) (t : ℝ) : tl (polarPt v t) = Real.sin t • v := by
  rw [polarPt, tl_add, tl_smul, tl_smul, tl_eHead, tl_embTail, smul_zero, zero_add]

theorem Hh_proj_polarPt {v : V n} (hv : ‖v‖ = 1) {t : ℝ} (ht0 : 0 ≤ t)
    (htπ : t < Real.pi) : Hh k R (proj (polarPt v t)) = sig (rhoH k R t) • v := by
  have hd := d0_proj_polarPt hv ht0 htπ.le
  rw [Hh, hd, proj_of_norm_eq_one (norm_polarPt hv t)]
  simp only
  rw [tl_polarPt, smul_smul, psi_mul_sin ⟨ht0, htπ⟩]

/-- The one-dimensional estimate along a ray. -/
theorem ray_estimate (hk : 0 < k) (hkn : k ≤ n) (hR : 0 < R) (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioo 0 Real.pi, g (sig (rhoH k R t)) * ENNReal.ofReal (aH k R * kapH k R t ^ (n - k)) *
        ENNReal.ofReal (Real.sin t ^ (n - 1)) ≤
      ∫⁻ s in Ioi (0 : ℝ), g s * densH n s * ENNReal.ofReal (s ^ (n - 1)) := by
  have hderiv : ∀ t ∈ Ioo 0 Real.pi, HasDerivWithinAt (fun t => sig (rhoH k R t))
      (1 / (1 + Real.cosh (rhoH k R t)) * (aH k R / kapH k R t ^ (k - 1))) (Ioo 0 Real.pi) t :=
    fun t ht => ((hasDerivAt_sig _).comp t (hasDerivAt_rhoH' hR ht)).hasDerivWithinAt
  have hinj : InjOn (fun t => sig (rhoH k R t)) (Ioo 0 Real.pi) :=
    (strictMono_sig.comp_strictMonoOn ((strictMonoOn_rhoH (k := k) hR).mono
      Ioo_subset_Icc_self)).injOn
  have hcv := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj
    (fun s => g s * densH n s * ENNReal.ofReal (s ^ (n - 1)))
  have himg : (fun t => sig (rhoH k R t)) '' Ioo 0 Real.pi ⊆ Ioi 0 := by
    rintro _ ⟨t, ht, rfl⟩
    have hρ := rhoH_pos (k := k) hR ht.1 ht.2.le
    exact div_pos (Real.sinh_pos_iff.2 hρ) (one_add_cosh_pos _)
  calc _ = ∫⁻ t in Ioo 0 Real.pi,
        ENNReal.ofReal |1 / (1 + Real.cosh (rhoH k R t)) * (aH k R / kapH k R t ^ (k - 1))| *
          (g (sig (rhoH k R t)) * densH n (sig (rhoH k R t)) *
            ENNReal.ofReal (sig (rhoH k R t) ^ (n - 1))) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        have ht' : t ∈ Ico 0 Real.pi := ⟨ht.1.le, ht.2⟩
        have hκ := kapH_pos (k := k) hR ht'
        have ha := aH_pos k hR
        have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
        have hc := one_add_cosh_pos (rhoH k R t)
        have hρ := rhoH_pos (k := k) hR ht.1 ht.2.le
        have hft : sig (rhoH k R t) < 1 := sig_lt_one _
        have hf0 : 0 ≤ sig (rhoH k R t) := sig_nonneg hρ.le
        have hdens : densH n (sig (rhoH k R t)) =
            ENNReal.ofReal ((1 + Real.cosh (rhoH k R t)) ^ n) := by
          simp only [densH, indicator, mem_Iio, hft, if_true]
          rw [one_sub_sig_sq]
          congr 2
          field_simp
        rw [hdens, abs_of_pos (by positivity)]
        rw [show g (sig (rhoH k R t)) * ENNReal.ofReal ((1 + Real.cosh (rhoH k R t)) ^ n) *
            ENNReal.ofReal (sig (rhoH k R t) ^ (n - 1)) = g (sig (rhoH k R t)) * (ENNReal.ofReal
              ((1 + Real.cosh (rhoH k R t)) ^ n) * ENNReal.ofReal (sig (rhoH k R t) ^ (n - 1))) by
            ring, ← ENNReal.ofReal_mul (by positivity)]
        rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_left_comm,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have hfs : (1 + Real.cosh (rhoH k R t)) * sig (rhoH k R t) = kapH k R t * Real.sin t := by
          rw [sig, ← sinh_rhoH_eq ht']; field_simp
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        obtain ⟨m, rfl⟩ : ∃ m, n = j + 1 + m := ⟨n - (j + 1), by omega⟩
        have e1 : j + 1 + m - (j + 1) = m := by omega
        have e2 : j + 1 + m - 1 = j + m := by omega
        rw [e1, e2, Nat.add_sub_cancel]
        have e3 : (1 + Real.cosh (rhoH (j + 1) R t)) ^ (j + 1 + m) * sig (rhoH (j + 1) R t) ^ (j + m) =
            (1 + Real.cosh (rhoH (j + 1) R t)) * ((1 + Real.cosh (rhoH (j + 1) R t)) *
              sig (rhoH (j + 1) R t)) ^ (j + m) := by
          rw [mul_pow]; ring
        rw [e3, hfs, mul_pow, pow_add, pow_add]
        field_simp
    _ = ∫⁻ s in (fun t => sig (rhoH k R t)) '' Ioo 0 Real.pi,
          g s * densH n s * ENNReal.ofReal (s ^ (n - 1)) := hcv.symm
    _ ≤ _ := lintegral_mono_set himg

/-- **Jacobian estimate**: `H` multiplies volumes by `a κ(t)^{n-k}`. -/
theorem Hh_jac (hk : 0 < k) (hkn : k ≤ n) (hR : 0 < R) (A : Set (V n)) (hA : MeasurableSet A) :
    ∫⁻ x, A.indicator 1 (Hh k R x) * ENNReal.ofReal (aH k R * kapH k R (d0 x) ^ (n - k))
      ∂(sphereMeasure n) ≤ hypVolume n A := by
  have hn : 0 < n := hk.trans_le hkn
  have hF : Measurable fun x : Sph n => A.indicator 1 (Hh k R x) *
      ENNReal.ofReal (aH k R * kapH k R (d0 x) ^ (n - k)) :=
    ((measurable_one.indicator hA).comp (measurable_Hh k R)).mul
      (ENNReal.measurable_ofReal.comp
        (measurable_const.mul (((measurable_kapH k R).comp measurable_d0).pow_const _)))
  rw [lintegral_sphere_polar hn _ hF, lintegral_hypVolume_polar hn hA]
  refine lintegral_mono fun v => ?_
  have hv : ‖(v : V n)‖ = 1 := by simp
  set g : ℝ → ℝ≥0∞ := fun s => A.indicator 1 (s • (v : V n))
  calc _ = ∫⁻ t in Ioo 0 Real.pi, g (sig (rhoH k R t)) *
        ENNReal.ofReal (aH k R * kapH k R t ^ (n - k)) *
        ENNReal.ofReal (Real.sin t ^ (n - 1)) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        simp only [g]
        rw [Hh_proj_polarPt hv ht.1.le ht.2, d0_proj_polarPt hv ht.1.le ht.2.le]
    _ ≤ _ := ray_estimate hk hkn hR g

/-! ### The volume of a hyperbolic ball -/

theorem hypVolume_hypBall_le (hk : 0 < k) (hR : 0 < R) :
    hypVolume k (hypBall k R) ≤
      (volume : Measure (V k)).toSphere univ * ENNReal.ofReal (Gh k R) := by
  rw [hypBall_eq, lintegral_hypVolume_polar hk measurableSet_ball]
  have hint : ∀ v : sphere (0 : V k) 1, (∫⁻ s in Ioi (0 : ℝ),
      (ball (0 : V k) (sig R)).indicator 1 (s • (v : V k)) * densH k s *
        ENNReal.ofReal (s ^ (k - 1))) ≤ ENNReal.ofReal (Gh k R) := by
    intro v
    have hv : ‖(v : V k)‖ = 1 := by simp
    have hderiv : ∀ r ∈ Ioo 0 R, HasDerivWithinAt sig (1 / (1 + Real.cosh r)) (Ioo 0 R) r :=
      fun r _ => (hasDerivAt_sig r).hasDerivWithinAt
    have hcv := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv
      strictMono_sig.injective.injOn (fun s => densH k s * ENNReal.ofReal (s ^ (k - 1)))
    have hsub : Ioo 0 (sig R) ⊆ sig '' Ioo 0 R := by
      have h := intermediate_value_Ioo hR.le (f := sig)
        (fun r _ => (hasDerivAt_sig r).continuousAt.continuousWithinAt)
      have h0 : sig 0 = 0 := by simp [sig]
      rwa [h0] at h
    calc _ ≤ ∫⁻ s in Ioi (0 : ℝ), (Ioo 0 (sig R)).indicator
          (fun s => densH k s * ENNReal.ofReal (s ^ (k - 1))) s := by
          refine setLIntegral_mono_ae ?_ (Eventually.of_forall fun s hs => ?_) |>.trans le_rfl
          · exact ((measurable_densH k).mul (by fun_prop)).indicator measurableSet_Ioo
              |>.aemeasurable
          · have hs' : (0 : ℝ) < s := hs
            by_cases hsR : s < sig R
            · have : s • (v : V k) ∈ ball (0 : V k) (sig R) := by
                rw [mem_ball, dist_zero_right, norm_smul, hv, mul_one, Real.norm_eq_abs,
                  abs_of_pos hs']; exact hsR
              simp [indicator, this, hs', hsR]
            · have : s • (v : V k) ∉ ball (0 : V k) (sig R) := by
                rw [mem_ball, dist_zero_right, norm_smul, hv, mul_one, Real.norm_eq_abs,
                  abs_of_pos hs']; exact hsR
              simp [indicator, this]
      _ = ∫⁻ s in Ioo 0 (sig R), densH k s * ENNReal.ofReal (s ^ (k - 1)) := by
          rw [setLIntegral_indicator measurableSet_Ioo, Ioo_inter_Ioi, max_self]
      _ ≤ ∫⁻ s in sig '' Ioo 0 R, densH k s * ENNReal.ofReal (s ^ (k - 1)) :=
          lintegral_mono_set hsub
      _ = ∫⁻ r in Ioo 0 R, ENNReal.ofReal (Real.sinh r ^ (k - 1)) := by
          rw [hcv]
          refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
          have hc := one_add_cosh_pos r
          have hs0 := sig_nonneg hr.1.le
          simp only [densH, indicator, mem_Iio, sig_lt_one r, if_true]
          rw [one_sub_sig_sq, abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hs : (1 + Real.cosh r) * sig r = Real.sinh r := by rw [sig]; field_simp
          have e : 2 / (2 / (1 + Real.cosh r)) = 1 + Real.cosh r := by field_simp
          rw [e]
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          rw [Nat.add_sub_cancel, ← hs, mul_pow, pow_succ]
          field_simp
      _ = ENNReal.ofReal (Gh k R) := by
          rw [setLIntegral_ofReal_eq_intervalIntegral hR.le (by fun_prop : Continuous fun r : ℝ =>
            Real.sinh r ^ (k - 1)).continuousOn ?_ subset_rfl Ioo_subset_Ioc_self]
          · rfl
          · exact fun r hr => pow_nonneg (Real.sinh_nonneg_iff.2 hr.1) _
  calc _ ≤ ∫⁻ _v : sphere (0 : V k) 1, ENNReal.ofReal (Gh k R)
        ∂((volume : Measure (V k)).toSphere) := lintegral_mono hint
    _ = _ := by rw [lintegral_const, mul_comm]

end HypMap

end BallWaist
