module

public import StripHigh

@[expose] public section

/-! The parameters of one strip map as functions of the accuracy `ε` and of the
height `R` of the cut: `β = ε²`, `b = ε⁶`, `ω₀ = R³`; the short map is used below
the height `ε⁸`, the smooth strip above `2ε⁸`, and the contraction of the centre
ends between `2ε⁸` and `4ε⁸`. -/

noncomputable section
open Set Metric Topology Filter
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL

/-- Zero up to `1`, one from `2` on. -/
def cutUp (s : ℝ) : ℝ := Real.smoothTransition (s-1)

/-- One up to `2`, zero from `4` on. -/
def cutDown (s : ℝ) : ℝ := Real.smoothTransition ((4-s)/2)

theorem cutUp_smooth : ContDiff ℝ ∞ cutUp :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem cutDown_smooth : ContDiff ℝ ∞ cutDown :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 2)

theorem cutUp_nonneg (s : ℝ) : 0 ≤ cutUp s := Real.smoothTransition.nonneg _
theorem cutUp_le (s : ℝ) : cutUp s ≤ 1 := Real.smoothTransition.le_one _
theorem cutDown_nonneg (s : ℝ) : 0 ≤ cutDown s := Real.smoothTransition.nonneg _
theorem cutDown_le (s : ℝ) : cutDown s ≤ 1 := Real.smoothTransition.le_one _
theorem cutUp_zero {s : ℝ} (h : s ≤ 1) : cutUp s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem cutUp_one {s : ℝ} (h : 2 ≤ s) : cutUp s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem cutDown_one {s : ℝ} (h : s ≤ 2) : cutDown s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem cutDown_zero {s : ℝ} (h : 4 ≤ s) : cutDown s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- A smooth function which is constant outside a compact interval has a bounded
derivative. -/
theorem exists_deriv_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a b : ℝ} (h0 : ∀ s < a, f s = f (a-1))
    (h1 : ∀ s > b, f s = f (b+1)) : ∃ C ≥ 1, ∀ s, |deriv f s| ≤ C := by
  have hc : Continuous (deriv f) := hf.continuous_deriv (by simp)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 1,le_max_right _ _,fun s => ?_⟩
  by_cases h : s ∈ Icc a b
  · exact (hM s h).trans (le_max_left _ _)
  have h2 : deriv f s = 0 := by
    rcases lt_or_ge s a with h3 | h3
    · have : f =ᶠ[𝓝 s] fun _ => f (a-1) := by
        filter_upwards [Iio_mem_nhds h3] with x hx using h0 x hx
      rw [this.deriv_eq,deriv_const]
    · have h4 : b < s := by
        by_contra hh; exact h ⟨h3,not_lt.mp hh⟩
      have : f =ᶠ[𝓝 s] fun _ => f (b+1) := by
        filter_upwards [Ioi_mem_nhds h4] with x hx using h1 x hx
      rw [this.deriv_eq,deriv_const]
  rw [h2,abs_zero]
  exact zero_le_one.trans (le_max_right _ _)

theorem exists_cut_bound : ∃ C ≥ 1, (∀ s, |deriv cutUp s| ≤ C) ∧ ∀ s, |deriv cutDown s| ≤ C := by
  obtain ⟨C₁,h1,h2⟩ := exists_deriv_bound cutUp_smooth (a := 1) (b := 2)
    (fun s hs => by rw [cutUp_zero hs.le,cutUp_zero (by norm_num)])
    (fun s hs => by rw [cutUp_one (le_of_lt hs),cutUp_one (by norm_num)])
  obtain ⟨C₂,h3,h4⟩ := exists_deriv_bound cutDown_smooth (a := 2) (b := 4)
    (fun s hs => by rw [cutDown_one hs.le,cutDown_one (by norm_num)])
    (fun s hs => by rw [cutDown_zero (le_of_lt hs),cutDown_zero (by norm_num)])
  exact ⟨max C₁ C₂,h1.trans (le_max_left _ _),fun s => (h2 s).trans (le_max_left _ _),
    fun s => (h4 s).trans (le_max_right _ _)⟩

/-- A common bound for the derivatives of the cutoff functions. -/
def cutC : ℝ := exists_cut_bound.choose
theorem cutC_ge : 1 ≤ cutC := exists_cut_bound.choose_spec.1
theorem cutUp_deriv (s : ℝ) : |deriv cutUp s| ≤ cutC := exists_cut_bound.choose_spec.2.1 s
theorem cutDown_deriv (s : ℝ) : |deriv cutDown s| ≤ cutC := exists_cut_bound.choose_spec.2.2 s

/-- The strip step with accuracy `ε` and cut at the height `R`. -/
def mkStep {n : ℕ} (ν : PL.𝔼 n) (hν : ‖ν‖ = 1) (ε R : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1/2) (hR : 0 < R)
    (hR1 : R ≤ 1/2) : StripStep n where
  ν := ν
  unit := hν
  R := R
  b := ε^6
  β := ε^2
  ω₀ := R^3
  σ := fun r => ε^2*cutDown (r/ε^8)
  χ := fun r => cutUp (r/ε^8)^2
  σ_diff := (((cutDown_smooth.comp (contDiff_id.div_const _))).differentiable (by simp)).const_mul _
  χ_diff := (((cutUp_smooth.comp (contDiff_id.div_const _))).differentiable (by simp)).pow 2
  b_pos := by positivity
  β_nonneg := by positivity
  β_le := pow_le_one₀ hε.le (by linarith)
  ω_nonneg := by positivity
  ω_le := by
    calc R^3 ≤ (1/2:ℝ)^3 := pow_le_pow_left₀ hR.le hR1 3
      _ ≤ 1/2 := by norm_num
  χ_nonneg := fun r => sq_nonneg _
  χ_le := fun r => pow_le_one₀ (cutUp_nonneg _) (cutUp_le _)

namespace mkStep
variable {n : ℕ} {ν : PL.𝔼 n} {hν : ‖ν‖ = 1} {ε R : ℝ} {hε : 0 < ε} {hε1 : ε ≤ 1/2} {hR : 0 < R}
  {hR1 : R ≤ 1/2}

local notation "𝒮" => mkStep ν hν ε R hε hε1 hR hR1

theorem χ_low {r : ℝ} (h : r ≤ ε^8) : (𝒮).χ r = 0 := by
  change cutUp (r/ε^8)^2 = 0
  rw [cutUp_zero ((div_le_one (by positivity)).mpr h)]; norm_num

theorem χ_high {r : ℝ} (h : 2*ε^8 ≤ r) : (𝒮).χ r = 1 := by
  change cutUp (r/ε^8)^2 = 1
  rw [cutUp_one ((le_div_iff₀ (by positivity)).mpr h)]; norm_num

theorem σ_low {r : ℝ} (h : r ≤ 2*ε^8) : (𝒮).σ r = ε^2 := by
  change ε^2*cutDown (r/ε^8) = ε^2
  rw [cutDown_one ((div_le_iff₀ (by positivity)).mpr h),mul_one]

theorem σ_high {r : ℝ} (h : 4*ε^8 ≤ r) : (𝒮).σ r = 0 := by
  change ε^2*cutDown (r/ε^8) = 0
  rw [cutDown_zero ((le_div_iff₀ (by positivity)).mpr h),mul_zero]

theorem σ_nonneg (r : ℝ) : 0 ≤ (𝒮).σ r := mul_nonneg (by positivity) (cutDown_nonneg _)

theorem σ_le (r : ℝ) : (𝒮).σ r ≤ ε^2 :=
  mul_le_of_le_one_right (by positivity) (cutDown_le _)

theorem deriv_σ (r : ℝ) : deriv (𝒮).σ r = ε^2*(deriv cutDown (r/ε^8)/ε^8) := by
  have h1 : HasDerivAt (fun r : ℝ => r/ε^8) (1/ε^8) r := (hasDerivAt_id r).div_const _
  have h2 := ((cutDown_smooth.differentiable (by simp)) (r/ε^8)).hasDerivAt.comp r h1
  have h3 := (h2.const_mul (ε^2)).deriv
  refine h3.trans ?_
  ring

theorem deriv_χ (r : ℝ) : deriv (𝒮).χ r = 2*cutUp (r/ε^8)*(deriv cutUp (r/ε^8)/ε^8) := by
  have h1 : HasDerivAt (fun r : ℝ => r/ε^8) (1/ε^8) r := (hasDerivAt_id r).div_const _
  have h2 := ((cutUp_smooth.differentiable (by simp)) (r/ε^8)).hasDerivAt.comp r h1
  have h3 := (h2.pow 2).deriv
  refine h3.trans ?_
  simp only [Function.comp_apply]
  push_cast
  ring

theorem σ_deriv_low {r : ℝ} (h : r ≤ 2*ε^8) : deriv (𝒮).σ r = 0 := by
  refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s => ?_)
  rw [σ_low h]; exact σ_le s

theorem σ_deriv_high {r : ℝ} (h : 4*ε^8 ≤ r) : deriv (𝒮).σ r = 0 := by
  refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => ?_)
  rw [σ_high h]; exact σ_nonneg s

theorem χ_deriv_high {r : ℝ} (h : 2*ε^8 ≤ r) : deriv (𝒮).χ r = 0 := by
  refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s => ?_)
  rw [χ_high h]; exact (𝒮).χ_le s

theorem χ_deriv_sq (r : ℝ) : (deriv (𝒮).χ r)^2 ≤ (2*cutC)^2*(𝒮).χ r/ε^16 := by
  rw [deriv_χ]
  change _ ≤ (2*cutC)^2*cutUp (r/ε^8)^2/ε^16
  have h1 : (deriv cutUp (r/ε^8))^2 ≤ cutC^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (cutUp_deriv _) 2
  have h2 : (2*cutUp (r/ε^8)*(deriv cutUp (r/ε^8)/ε^8))^2 =
      4*cutUp (r/ε^8)^2*(deriv cutUp (r/ε^8))^2/ε^16 := by
    field_simp
    ring
  rw [h2]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4*cutUp (r/ε^8)^2)
  refine h3.trans (le_of_eq ?_)
  ring

variable {W : PL.𝔼 n}

theorem ctr_high (h : 4*ε^8 ≤ (𝒮).r W) : (𝒮).ctr W = W := by
  unfold StripStep.ctr
  rw [σ_high h,zero_mul,zero_smul,add_zero]

theorem ctr_sub (h : 0 < (𝒮).r W) (hRW : R ≤ 2*(𝒮).r W) : ‖(𝒮).ctr W-W‖ ≤ 4*ε^10 := by
  rcases le_or_gt (4*ε^8) ((𝒮).r W) with h1 | h1
  · rw [ctr_high h1,sub_self,norm_zero]; positivity
  unfold StripStep.ctr
  rw [add_sub_cancel_left,norm_smul,(𝒮).unit,mul_one,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (σ_nonneg _)]
  have h2 : |(𝒮).R-(𝒮).r W| ≤ 4*ε^8 := by
    change |R-(𝒮).r W| ≤ _
    rw [abs_le]; constructor <;> linarith
  calc _ ≤ ε^2*(4*ε^8) := mul_le_mul (σ_le _) h2 (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem dctr_sub (h : 0 < (𝒮).r W) (hRW : R ≤ 2*(𝒮).r W) (z : PL.𝔼 n) :
    ‖(𝒮).dctr W z-z‖ ≤ 5*cutC*ε^2*‖z‖ := by
  rw [StripStep.dctr_apply,add_sub_cancel_left,norm_smul,(𝒮).unit,mul_one,Real.norm_eq_abs,abs_mul]
  have hrz : |(𝒮).r z| ≤ ‖z‖ := by
    have h1 := abs_real_inner_le_norm (𝒮).ν z
    rwa [(𝒮).unit,one_mul] at h1
  refine mul_le_mul ?_ hrz (abs_nonneg _) (by have := cutC_ge; positivity)
  have hC := cutC_ge
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (σ_nonneg _)]
  have h1 := σ_le (hν := hν) (hε := hε) (hε1 := hε1) (hR := hR) (hR1 := hR1) ((𝒮).r W)
  have h2 : |deriv (𝒮).σ ((𝒮).r W)*((𝒮).R-(𝒮).r W)| ≤ 4*cutC*ε^2 := by
    rcases le_or_gt (4*ε^8) ((𝒮).r W) with h3 | h3
    · rw [σ_deriv_high h3,zero_mul,abs_zero]; positivity
    have h4 : |(𝒮).R-(𝒮).r W| ≤ 4*ε^8 := by
      change |R-(𝒮).r W| ≤ _
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul,deriv_σ,abs_mul,abs_div,abs_of_pos (by positivity : 0 < ε^2),
      abs_of_pos (by positivity : 0 < ε^8)]
    calc _ ≤ ε^2*(cutC/ε^8)*(4*ε^8) := by
          refine mul_le_mul ?_ h4 (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (cutDown_deriv _) (by positivity)) (by positivity)
      _ = _ := by field_simp
  have h3 : ε^2 ≤ cutC*ε^2 := le_mul_of_one_le_left (by positivity) hC
  linarith

/-- The strip map is the smooth strip above the layer. -/
theorem map_high {N : ℕ} (k : Kernel n) (P U G : PL.𝔼 n → PL.𝔼 N) (h : 2*ε^8 ≤ (𝒮).r W) :
    (𝒮).map k P U G W = G ((𝒮).ctr W) := by
  unfold StripStep.map
  rw [χ_high h,sub_self,zero_smul,zero_add,one_smul]

theorem map_top {N : ℕ} (k : Kernel n) (P U G : PL.𝔼 n → PL.𝔼 N) (h : 4*ε^8 ≤ (𝒮).r W) :
    (𝒮).map k P U G W = G W := by
  rw [map_high k P U G (by have : 0 < ε^8 := by positivity
                           linarith),ctr_high h]

theorem map_low {N : ℕ} (k : Kernel n) (P U G : PL.𝔼 n → PL.𝔼 N) (h : (𝒮).r W ≤ ε^8) :
    (𝒮).map k P U G W = (𝒮).core k P U W := by
  unfold StripStep.map
  rw [χ_low h,sub_zero,one_smul,zero_smul,add_zero]

/-- The bound for the regularization term. -/
theorem ω_small (h9 : R ≤ ε^9) (hRW : R ≤ 2*(𝒮).r W) :
    (𝒮).ω₀ ≤ (𝒮).β*((𝒮).b*(𝒮).r W) := by
  change R^3 ≤ ε^2*(ε^6*(𝒮).r W)
  have h1 : R^2 ≤ (ε^9)^2 := pow_le_pow_left₀ hR.le h9 2
  have h2 : 2*(ε^9)^2 ≤ ε^8 := by
    have h3 : (ε^9)^2 = ε^10*ε^8 := by ring
    have h4 : ε^10 ≤ (1/2:ℝ)^10 := pow_le_pow_left₀ hε.le hε1 10
    norm_num at h4
    have h5 : 0 < ε^8 := by positivity
    rw [h3]; nlinarith
  have h3 : R^3 = R^2*R := by ring
  have h4 : R^2*R ≤ R^2*(2*(𝒮).r W) := mul_le_mul_of_nonneg_left hRW (sq_nonneg _)
  have h5 : 0 ≤ 2*(𝒮).r W := hR.le.trans hRW
  have h6 := mul_le_mul_of_nonneg_right h1 h5
  have h7 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ (𝒮).r W)
  rw [h3]
  calc _ ≤ _ := h4
    _ ≤ _ := h6
    _ ≤ ε^8*(𝒮).r W := by linarith
    _ = _ := by ring

end mkStep
end PL
