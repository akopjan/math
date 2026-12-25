module

public import MathlibImports
public import Partial

@[expose] public section

/-! Mollification with a kernel which is the square of a smooth bump (§9).
The averages are smooth in the centre and the radius, and the derivative of the
kernel is controlled by the square root of the kernel. -/

noncomputable section
open Set Metric Topology Filter MeasureTheory
open scoped BigOperators RealInnerProductSpace ContDiff Convolution
namespace PL

structure Kernel (n : ℕ) where
  φ : PL.𝔼 n → ℝ
  smooth : ContDiff ℝ ∞ φ
  nonneg : ∀ z, 0 ≤ φ z
  supp : ∀ z, 1 ≤ ‖z‖ → φ z = 0
  even : ∀ z, φ (-z) = φ z
  mass : ∫ z, φ z = 1
  C : ℝ
  C_pos : 0 < C
  grad : ∀ z, ‖fderiv ℝ φ z‖ ≤ C*Real.sqrt (φ z)
  grad_lip : ∀ z w, ‖fderiv ℝ φ z-fderiv ℝ φ w‖ ≤ C*‖z-w‖

theorem exists_kernel (n : ℕ) : Nonempty (Kernel n) := by
  let ψ : ContDiffBump (0 : PL.𝔼 n) := ⟨1/2,1,by norm_num,by norm_num⟩
  have hψ : ContDiff ℝ ∞ ψ := ψ.contDiff
  have hψ2 : ContDiff ℝ ∞ (fun z => ψ z^2) := hψ.pow 2
  have hcs : HasCompactSupport (fun z => ψ z^2) := by
    have := ψ.hasCompactSupport
    exact this.comp_left (g := fun t : ℝ => t^2) (by norm_num)
  let I := ∫ z, ψ z^2
  have hI : 0 < I := by
    refine hψ2.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) hcs
      (fun z => sq_nonneg _) ?_
    have h1 : ψ 0 = 1 := ψ.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
    rw [h1]; norm_num
  let φ (z : PL.𝔼 n) := I⁻¹*ψ z^2
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.mul hψ2
  have hφc : HasCompactSupport φ := hcs.mul_left
  obtain ⟨M,hM⟩ := (hψ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (ψ.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (n := 1)
    (f := fderiv ℝ φ) (hφc.fderiv (𝕜 := ℝ)) (hφ.fderiv_right (m := 1) (by norm_num)) (by norm_num)
  have hgrad (z) : ‖fderiv ℝ φ z‖ ≤ (2*M*Real.sqrt I⁻¹)*Real.sqrt (φ z) := by
    have h1 : HasFDerivAt φ (I⁻¹ • ((2*ψ z) • fderiv ℝ ψ z)) z := by
      have h2 := ((hψ.differentiable (by simp) z).hasFDerivAt.pow 2).const_mul I⁻¹
      refine h2.congr_fderiv ?_
      simp
    rw [h1.fderiv,norm_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hI).le,
      Real.norm_of_nonneg (mul_nonneg zero_le_two ψ.nonneg)]
    have h2 : Real.sqrt (φ z) = Real.sqrt I⁻¹*ψ z := by
      rw [Real.sqrt_mul (inv_pos.mpr hI).le,Real.sqrt_sq ψ.nonneg]
    rw [h2]
    have h3 : (2*M*Real.sqrt I⁻¹)*(Real.sqrt I⁻¹*ψ z) = I⁻¹*(2*ψ z*M) := by
      have := Real.mul_self_sqrt (inv_pos.mpr hI).le
      calc _ = (Real.sqrt I⁻¹*Real.sqrt I⁻¹)*(2*ψ z*M) := by ring
        _ = _ := by rw [this]
    rw [h3]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM z)
      (mul_nonneg zero_le_two ψ.nonneg)) (inv_pos.mpr hI).le
  refine ⟨⟨φ,hφ,fun z => mul_nonneg (inv_pos.mpr hI).le (sq_nonneg _),?_,?_,?_,
    2*M*Real.sqrt I⁻¹+L+1,by positivity,?_,?_⟩⟩
  · intro z hz
    have h1 : ψ z = 0 := ψ.zero_of_le_dist (by simpa using hz)
    simp [φ,h1]
  · intro z; simp only [φ,ψ.neg]
  · simp only [φ]; rw [integral_const_mul]; exact inv_mul_cancel₀ hI.ne'
  · intro z
    refine (hgrad z).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    linarith [L.coe_nonneg]
  · intro z w
    have h1 := hL.dist_le_mul z w
    rw [dist_eq_norm,dist_eq_norm] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have : 0 ≤ 2*M*Real.sqrt I⁻¹ := by positivity
    linarith

namespace Kernel
variable {n N : ℕ} (k : Kernel n)

theorem compact : HasCompactSupport k.φ := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : PL.𝔼 n) 1) ?_
  intro z hz
  by_contra h
  rw [mem_closedBall,dist_zero_right,not_le] at h
  exact hz (k.supp z h.le)

theorem integrable : Integrable k.φ := k.smooth.continuous.integrable_of_hasCompactSupport k.compact

/-- The probability law of the random shift. -/
def law : Measure (PL.𝔼 n) := volume.withDensity fun z => ENNReal.ofReal (k.φ z)

instance : IsProbabilityMeasure k.law := by
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal k.integrable (Eventually.of_forall k.nonneg),k.mass,
    ENNReal.ofReal_one]

theorem law_ac : k.law ≪ (volume : Measure (PL.𝔼 n)) := withDensity_absolutelyContinuous _ _

theorem integral_law {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : PL.𝔼 n → F) :
    ∫ z, f z ∂k.law = ∫ z, k.φ z • f z := by
  have h := integral_withDensity_eq_integral_toReal_smul (μ := (volume : Measure (PL.𝔼 n)))
    (f := fun z => ENNReal.ofReal (k.φ z)) k.smooth.continuous.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f
  rw [law,h]
  simp only [ENNReal.toReal_ofReal (k.nonneg _)]

theorem law_ball : ∀ᵐ z ∂k.law, ‖z‖ < 1 := by
  rw [law,ae_withDensity_iff k.smooth.continuous.measurable.ennreal_ofReal]
  refine Eventually.of_forall fun z hz => ?_
  by_contra h
  exact hz (by rw [k.supp z (not_lt.mp h),ENNReal.ofReal_zero])

theorem law_mean : ∫ z, z ∂k.law = 0 := by
  rw [k.integral_law]
  have h : ∫ z, k.φ z • z = -∫ z, k.φ z • z := by
    conv_lhs => rw [← integral_neg_eq_self]
    simp only [k.even,smul_neg,integral_neg]
  have h2 : (2:ℝ) • ∫ z, k.φ z • z = 0 := by
    rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- A property holding almost everywhere holds at almost every shifted point. -/
theorem ae_shift {p : PL.𝔼 n → Prop} (h : ∀ᵐ y, p y) (X : PL.𝔼 n) {μ : ℝ} (hμ : 0 < μ) :
    ∀ᵐ z ∂k.law, p (X+μ • z) := by
  have h0 : QuasiMeasurePreserving (fun y : PL.𝔼 n => X+y) volume volume :=
    (measurePreserving_add_left volume X).quasiMeasurePreserving
  have h1 : ∀ᵐ y, p (X+y) := h0.ae h
  have h2 : QuasiMeasurePreserving (fun z : PL.𝔼 n => μ • z) volume volume := by
    refine ⟨(measurable_const_smul μ).aemeasurable,?_⟩
    rw [Measure.map_addHaar_smul _ hμ.ne']
    exact Measure.smul_absolutelyContinuous
  have h3 : ∀ᵐ z : PL.𝔼 n, p (X+μ • z) := h2.ae (p := fun y => p (X+y)) h1
  exact k.law_ac.ae_le h3

section Avg
variable {f : PL.𝔼 n → PL.𝔼 N}

/-- Average of `f` over the ball of radius `μ` around `X`. -/
def avg (f : PL.𝔼 n → PL.𝔼 N) (X : PL.𝔼 n) (μ : ℝ) : PL.𝔼 N := ∫ z, f (X+μ • z) ∂k.law

variable (hf : LipschitzWith 1 f)
include hf

theorem integrable_avg (X : PL.𝔼 n) (μ : ℝ) : Integrable (fun z => f (X+μ • z)) k.law := by
  refine Integrable.of_bound (hf.continuous.comp (by fun_prop)).aestronglyMeasurable
    (‖f X‖+|μ|) ?_
  filter_upwards [k.law_ball] with z hz
  have h := hf.dist_le_mul (X+μ • z) X
  rw [dist_eq_norm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,NNReal.coe_one,
    one_mul] at h
  have h2 := norm_le_norm_add_norm_sub' (f (X+μ • z)) (f X)
  nlinarith [abs_nonneg μ,norm_nonneg z]

theorem avg_sub_le (X : PL.𝔼 n) {μ : ℝ} (hμ : 0 ≤ μ) : ‖k.avg f X μ-f X‖ ≤ μ := by
  have h1 : k.avg f X μ-f X = ∫ z, (f (X+μ • z)-f X) ∂k.law := by
    rw [integral_sub (k.integrable_avg hf X μ) (integrable_const _)]; simp [avg]
  rw [h1]
  have h2 := norm_integral_le_of_norm_le_const (μ := k.law) (C := μ)
    (f := fun z => f (X+μ • z)-f X) (by
      filter_upwards [k.law_ball] with z hz
      have h := hf.dist_le_mul (X+μ • z) X
      rw [dist_eq_norm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hμ,
        NNReal.coe_one,one_mul] at h
      nlinarith [norm_nonneg z])
  simpa using h2

/-- Averages are short in the centre and the radius together. -/
theorem avg_short (X X' : PL.𝔼 n) (μ μ' : ℝ) :
    ‖k.avg f X μ-k.avg f X' μ'‖^2 ≤ ‖X-X'‖^2+(μ-μ')^2 := by
  have h1 : k.avg f X μ-k.avg f X' μ' = ∫ z, (f (X+μ • z)-f (X'+μ' • z)) ∂k.law :=
    (integral_sub (k.integrable_avg hf X μ) (k.integrable_avg hf X' μ')).symm
  set m := k.avg f X μ-k.avg f X' μ'
  have hi : Integrable (fun z => f (X+μ • z)-f (X'+μ' • z)) k.law :=
    (k.integrable_avg hf X μ).sub (k.integrable_avg hf X' μ')
  have hmi : Integrable (fun z => ⟪m,f (X+μ • z)-f (X'+μ' • z)⟫) k.law :=
    Integrable.const_inner (𝕜 := ℝ) m hi
  have hid : Integrable (fun z : PL.𝔼 n => z) k.law := by
    refine Integrable.of_bound continuous_id.aestronglyMeasurable 1 ?_
    filter_upwards [k.law_ball] with z hz using hz.le
  have h4 : ∫ z, ⟪m,f (X+μ • z)-f (X'+μ' • z)⟫ ∂k.law = ⟪m,m⟫ := by
    conv_rhs => rw [h1]
    rw [← h1]
    have h := integral_inner (𝕜 := ℝ) hi m
    rw [← h1] at h; exact h
  clear_value m
  have h2 : 2*‖m‖^2-‖m‖^2 ≤ ‖X-X'‖^2+(μ-μ')^2 := by
    have h3 : 2*‖m‖^2-‖m‖^2 = ∫ z, (2*⟪m,f (X+μ • z)-f (X'+μ' • z)⟫-‖m‖^2) ∂k.law := by
      have h5 : Integrable (fun z => 2*⟪m,f (X+μ • z)-f (X'+μ' • z)⟫) k.law :=
        hmi.const_mul 2
      have h13 : ∫ z, (2*⟪m,f (X+μ • z)-f (X'+μ' • z)⟫-‖m‖^2) ∂k.law =
          (∫ z, 2*⟪m,f (X+μ • z)-f (X'+μ' • z)⟫ ∂k.law)-∫ _z, ‖m‖^2 ∂k.law :=
        integral_sub h5 (integrable_const _)
      rw [h13,integral_const_mul,h4,real_inner_self_eq_norm_sq]
      simp
    have h6 : ∫ z, (‖X-X'‖^2+(μ-μ')^2+2*(μ-μ')*⟪X-X',z⟫) ∂k.law = ‖X-X'‖^2+(μ-μ')^2 := by
      have h7 : Integrable (fun z => 2*(μ-μ')*⟪X-X',z⟫) k.law :=
        (Integrable.const_inner (𝕜 := ℝ) (X-X') hid).const_mul _
      have h8 : ∫ z, ⟪X-X',z⟫ ∂k.law = 0 := by
        rw [integral_inner hid,k.law_mean,inner_zero_right]
      rw [integral_add (integrable_const _) h7,integral_const_mul,h8]; simp
    rw [h3,← h6]
    refine integral_mono_ae ?_ ?_ ?_
    · exact (hmi.const_mul 2).sub (integrable_const _)
    · exact (integrable_const _).add ((Integrable.const_inner (𝕜 := ℝ) (X-X') hid).const_mul _)
    · filter_upwards [k.law_ball] with z hz
      set D := f (X+μ • z)-f (X'+μ' • z)
      have h9 : ‖D‖ ≤ ‖(X-X')+(μ-μ') • z‖ := by
        have h := hf.dist_le_mul (X+μ • z) (X'+μ' • z)
        rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul] at h
        refine h.trans (le_of_eq ?_)
        congr 1; rw [sub_smul]; abel
      have h10 : ‖D‖^2 ≤ ‖X-X'‖^2+2*(μ-μ')*⟪X-X',z⟫+(μ-μ')^2 := by
        refine (pow_le_pow_left₀ (norm_nonneg _) h9 2).trans ?_
        rw [norm_add_sq_real,inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
        have : ‖z‖^2 ≤ 1 := by nlinarith [norm_nonneg z]
        nlinarith [sq_nonneg (μ-μ')]
      have h11 := norm_sub_sq_real m D
      have h12 := sq_nonneg ‖m-D‖
      change 2*⟪m,D⟫-‖m‖^2 ≤ ‖X-X'‖^2+(μ-μ')^2+2*(μ-μ')*⟪X-X',z⟫
      linarith
  linarith

theorem ae_diff (X : PL.𝔼 n) {μ : ℝ} (hμ : 0 < μ) :
    ∀ᵐ z ∂k.law, DifferentiableAt ℝ f (X+μ • z) := k.ae_shift hf.ae_differentiableAt X hμ

omit hf in
theorem meas_fderiv (X : PL.𝔼 n) (μ : ℝ) :
    AEStronglyMeasurable (fun z => fderiv ℝ f (X+μ • z)) k.law :=
  ((measurable_fderiv ℝ f).comp (by fun_prop : Measurable fun z : PL.𝔼 n => X+μ • z)).aestronglyMeasurable

/-- Derivative of the average in the centre and the radius. -/
theorem hasFDerivAt_avg (X : PL.𝔼 n) {μ : ℝ} (hμ : 0 < μ) :
    ∃ D : PL.𝔼 n × ℝ →L[ℝ] PL.𝔼 N, HasFDerivAt (fun q : PL.𝔼 n × ℝ => k.avg f q.1 q.2) D (X,μ) ∧
      ∀ ξ m, D (ξ,m) = ∫ z, fderiv ℝ f (X+μ • z) (ξ+m • z) ∂k.law := by
  let T (z : PL.𝔼 n) : PL.𝔼 n × ℝ →L[ℝ] PL.𝔼 n :=
    ContinuousLinearMap.fst ℝ _ _+(ContinuousLinearMap.snd ℝ _ _).smulRight z
  have hT : Continuous T := by
    refine continuous_clm_apply.mpr fun q => ?_
    change Continuous fun z => q.1+q.2 • z
    fun_prop
  have h := hasFDerivAt_integral_of_dominated_loc_of_lip (μ := k.law) (x₀ := (X,μ)) (s := univ)
    (F := fun (q : PL.𝔼 n × ℝ) z => f (q.1+q.2 • z)) (bound := fun _ => 2)
    (F' := fun z => (fderiv ℝ f (X+μ • z)).comp (T z)) univ_mem
    (Eventually.of_forall fun q => (k.integrable_avg hf q.1 q.2).1) (k.integrable_avg hf X μ)
    ((ContinuousLinearMap.compL ℝ (PL.𝔼 n × ℝ) (PL.𝔼 n) (PL.𝔼 N)).continuous₂.comp_aestronglyMeasurable
      ((k.meas_fderiv X μ).prodMk hT.aestronglyMeasurable))
    (by
      filter_upwards [k.law_ball] with z hz
      refine LipschitzOnWith.of_dist_le_mul fun q _ q' _ => ?_
      have h1 := hf.dist_le_mul (q.1+q.2 • z) (q'.1+q'.2 • z)
      rw [NNReal.coe_one,one_mul] at h1
      refine h1.trans ?_
      have h2 : (q.1+q.2 • z)-(q'.1+q'.2 • z) = (q-q').1+(q-q').2 • z := by
        simp only [Prod.fst_sub,Prod.snd_sub,sub_smul]; abel
      have h3 : ((Real.nnabs 2 : NNReal) : ℝ) = 2 := by simp
      rw [dist_eq_norm,dist_eq_norm,h2,h3]
      have h4 := norm_fst_le (q-q')
      have h5 := norm_snd_le (q-q')
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul]
      nlinarith [norm_nonneg z,norm_nonneg (q-q').2,norm_nonneg (q-q')])
    (integrable_const _)
    (by
      filter_upwards [k.ae_diff hf X hμ] with z hz
      have h1 : HasFDerivAt (fun q : PL.𝔼 n × ℝ => q.1+q.2 • z) (T z) (X,μ) := by
        exact hasFDerivAt_fst.add (hasFDerivAt_snd.smul_const z)
      exact (HasFDerivAt.comp (X,μ) (g := f) (f := fun q : PL.𝔼 n × ℝ => q.1+q.2 • z)
        hz.hasFDerivAt h1))
  refine ⟨_,h.2,fun ξ m => ?_⟩
  rw [ContinuousLinearMap.integral_apply h.1]
  rfl

/-- Averages are smooth for positive radius. -/
theorem contDiffOn_avg :
    ContDiffOn ℝ ∞ (fun q : PL.𝔼 n × ℝ => k.avg f q.1 q.2) {q | 0 < q.2} := by
  intro q₀ hq₀
  have hμ₀ : 0 < q₀.2 := hq₀
  let s := Ioo (q₀.2/2) (2*q₀.2)
  let g (μ : ℝ) (y : PL.𝔼 n) : ℝ := (μ^n)⁻¹*k.φ (μ⁻¹ • y)
  have hs0 (μ) (h : μ ∈ s) : 0 < μ := (half_pos hμ₀).trans h.1
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g) (s ×ˢ univ) := by
    have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × PL.𝔼 n => q.1⁻¹) (s ×ˢ univ) :=
      contDiffOn_fst.inv fun q hq => (hs0 _ hq.1).ne'
    have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × PL.𝔼 n => (q.1^n)⁻¹) (s ×ˢ univ) :=
      (contDiffOn_fst.pow n).inv fun q hq => pow_ne_zero _ (hs0 _ hq.1).ne'
    exact h2.mul (k.smooth.comp_contDiffOn (h1.smul contDiffOn_snd))
  have hconv := contDiffOn_convolution_right_with_param (𝕜 := ℝ) (μ := (volume : Measure (PL.𝔼 n)))
    (f := f) (n := ⊤) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] PL.𝔼 N →L[ℝ] PL.𝔼 N).flip
    (g := g) (s := s) (k := closedBall 0 (2*q₀.2)) isOpen_Ioo (isCompact_closedBall _ _)
    (by
      intro μ y hμ hy
      rw [mem_closedBall,dist_zero_right,not_le] at hy
      have h0 := hs0 μ hμ
      have h1 : 1 ≤ ‖μ⁻¹ • y‖ := by
        rw [norm_smul,norm_inv,Real.norm_of_nonneg h0.le,inv_mul_eq_div,le_div_iff₀ h0]
        linarith [hμ.2]
      simp only [g]; rw [k.supp _ h1,mul_zero])
    hf.continuous.locallyIntegrable hg
  have heq (μ : ℝ) (hμ : 0 < μ) (X : PL.𝔼 n) : k.avg f X μ =
      (f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] PL.𝔼 N →L[ℝ] PL.𝔼 N).flip,volume] g μ) X := by
    rw [avg,k.integral_law,convolution_def]
    let H (y : PL.𝔼 n) : PL.𝔼 N := k.φ (μ⁻¹ • y) • f (X+y)
    have h1 : ∫ z, k.φ z • f (X+μ • z) = ∫ z, H (μ • z) := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [H]; rw [inv_smul_smul₀ hμ.ne']
    rw [h1,Measure.integral_comp_smul,finrank_euclideanSpace_fin,abs_of_pos (by positivity),
      ← integral_smul]
    rw [← integral_sub_right_eq_self (fun y => (μ^n)⁻¹ • H y) X]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [H,ContinuousLinearMap.flip_apply,ContinuousLinearMap.lsmul_apply,g,smul_smul]
    rw [add_sub_cancel,← neg_sub X t,smul_neg,k.even]
  have hU : {q : PL.𝔼 n × ℝ | q.2 ∈ s} ∈ 𝓝 q₀ :=
    (isOpen_Ioo.preimage continuous_snd).mem_nhds ⟨by linarith,by linarith⟩
  have h1 : ContDiffOn ℝ ∞ (fun q : PL.𝔼 n × ℝ => k.avg f q.1 q.2) {q | q.2 ∈ s} := by
    have h2 := hconv.comp (t := s ×ˢ (univ : Set (PL.𝔼 n))) (s := {q : PL.𝔼 n × ℝ | q.2 ∈ s})
      (f := fun q : PL.𝔼 n × ℝ => (q.2,q.1)) (contDiffOn_snd.prodMk contDiffOn_fst)
      (fun q hq => ⟨hq,mem_univ _⟩)
    exact h2.congr fun q hq => heq q.2 (hs0 _ hq) q.1
  exact (h1.contDiffAt hU).contDiffWithinAt

end Avg

section Parts
variable {g : PL.𝔼 n → ℝ} {D : NNReal} (hg : LipschitzWith D g)

theorem lip : ∃ L, LipschitzWith L k.φ :=
  ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (n := 1) k.compact
    (k.smooth.of_le (by simp)) (by norm_num)

include hg

/-- Integration by parts against a smooth compactly supported weight. -/
theorem parts {w : PL.𝔼 n → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (d : PL.𝔼 n) :
    ∫ z, fderiv ℝ g z d*w z = -∫ z, fderiv ℝ w z d*g z := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (n := 1) hc
    (hw.of_le (by simp)) (by norm_num)
  have h := hg.integral_lineDeriv_mul_eq (μ := volume) hL hc d
  have h1 : ∫ z, fderiv ℝ g z d*w z = ∫ z, lineDeriv ℝ g z d*w z := by
    refine integral_congr_ae ?_
    filter_upwards [hg.ae_differentiableAt (μ := volume)] with z hz
    rw [hz.lineDeriv_eq_fderiv]
  rw [h1,h,← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change lineDeriv ℝ w z (-d)*g z = -(fderiv ℝ w z d*g z)
  rw [(hw.differentiable (by simp) z).lineDeriv_eq_fderiv,map_neg]; ring

theorem integrable_mul {w : PL.𝔼 n → ℝ} (hw : Continuous w) (hc : HasCompactSupport w) :
    Integrable (fun z => w z*g z) :=
  (hw.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_right

theorem parts_dilation : ∫ z, fderiv ℝ g z z*k.φ z =
    -(∫ z, fderiv ℝ k.φ z z*g z)-n*∫ z, k.φ z*g z := by
  let e (i : Fin n) : PL.𝔼 n := EuclideanSpace.single i 1
  have hz (z : PL.𝔼 n) : z = ∑ i, z i • e i := by
    ext j; simp [e,Pi.single_apply]
  let w (i : Fin n) (z : PL.𝔼 n) : ℝ := z i*k.φ z
  have hcoord (i : Fin n) : ContDiff ℝ ∞ (fun z : PL.𝔼 n => z i) :=
    (EuclideanSpace.proj i : PL.𝔼 n →L[ℝ] ℝ).contDiff
  have hw (i) : ContDiff ℝ ∞ (w i) := (hcoord i).mul k.smooth
  have hwc (i) : HasCompactSupport (w i) := k.compact.mul_left
  have hderiv (i) (z : PL.𝔼 n) : fderiv ℝ (w i) z (e i) = k.φ z+z i*fderiv ℝ k.φ z (e i) := by
    have h1 : HasFDerivAt (fun z : PL.𝔼 n => z i) (EuclideanSpace.proj i : PL.𝔼 n →L[ℝ] ℝ) z :=
      (EuclideanSpace.proj i : PL.𝔼 n →L[ℝ] ℝ).hasFDerivAt
    have h2 := h1.mul (k.smooth.differentiable (by simp) z).hasFDerivAt
    have h3 : fderiv ℝ (w i) z = _ := h2.fderiv
    rw [h3]
    simp [e]; ring
  have hint (i) : Integrable (fun z => fderiv ℝ g z (e i)*w i z) := by
    have h1 : ∀ z, ‖fderiv ℝ g z (e i)‖ ≤ D := fun z => by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have h2 : ‖e i‖ = 1 := by simp [e]
      rw [h2,mul_one]; exact norm_fderiv_le_of_lipschitz ℝ hg
    exact Integrable.bdd_mul ((hw i).continuous.integrable_of_hasCompactSupport (hwc i))
      ((measurable_fderiv_apply_const ℝ g (e i)).aestronglyMeasurable) (Eventually.of_forall h1)
  have hφg := integrable_mul hg k.smooth.continuous k.compact
  have hint2 (i) : Integrable (fun z : PL.𝔼 n => z i*fderiv ℝ k.φ z (e i)*g z) := by
    refine integrable_mul hg (w := fun z : PL.𝔼 n => z i*fderiv ℝ k.φ z (e i))
      ((hcoord i).continuous.mul ((k.smooth.continuous_fderiv (by simp)).clm_apply continuous_const)) ?_
    exact HasCompactSupport.mul_left ((k.compact.fderiv (𝕜 := ℝ)).comp_left
      (g := fun A : PL.𝔼 n →L[ℝ] ℝ => A (e i)) rfl)
  have h1 : ∫ z, fderiv ℝ g z z*k.φ z = ∑ i, ∫ z, fderiv ℝ g z (e i)*w i z := by
    rw [← integral_finsetSum _ fun i _ => hint i]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change fderiv ℝ g z z*k.φ z = _
    conv_lhs => rw [show fderiv ℝ g z z = fderiv ℝ g z (∑ i, z i • e i) by rw [← hz]]
    rw [map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul]; ring
  have h2 : ∫ z, fderiv ℝ k.φ z z*g z = ∑ i, ∫ z : PL.𝔼 n, z i*fderiv ℝ k.φ z (e i)*g z := by
    rw [← integral_finsetSum _ fun i _ => hint2 i]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change fderiv ℝ k.φ z z*g z = _
    conv_lhs => rw [show fderiv ℝ k.φ z z = fderiv ℝ k.φ z (∑ i, z i • e i) by rw [← hz]]
    rw [map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul]
  rw [h1,h2]
  have h3 (i) : ∫ z, fderiv ℝ g z (e i)*w i z =
      -(∫ z, k.φ z*g z)-∫ z : PL.𝔼 n, z i*fderiv ℝ k.φ z (e i)*g z := by
    rw [parts hg (hw i) (hwc i) (e i),← neg_add',← integral_add hφg (hint2 i)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change fderiv ℝ (w i) z (e i)*g z = _
    rw [hderiv]; ring
  simp only [h3,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  ring

end Parts
end Kernel
end PL
