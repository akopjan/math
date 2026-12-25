module

public import StripRadial
public import StripProb

@[expose] public section

/-! The random choice between the joined map and the short map (§§9–10): one
probability space for both branches, the derivative of the blend and the
comparison of squared distances with their means. -/

noncomputable section
open Set Metric Topology Filter MeasureTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace PL
namespace Kernel
variable {n N : ℕ} (k : Kernel n)

section Squares
variable {P : PL.𝔼 n → PL.𝔼 N} (hP : LipschitzWith 1 P)

theorem integrable_id : Integrable (fun z : PL.𝔼 n => z) k.law := by
  refine Integrable.of_bound continuous_id.aestronglyMeasurable 1 ?_
  filter_upwards [k.law_ball] with z hz using hz.le

theorem integral_inner_id (v : PL.𝔼 n) : ∫ z, ⟪v,z⟫ ∂k.law = 0 := by
  have h := integral_inner (𝕜 := ℝ) k.integrable_id v
  rw [h,k.law_mean,inner_zero_right]

include hP

theorem integrable_defect (p : PL.𝔼 n) (q : PL.𝔼 N) (X : PL.𝔼 n) (μ : ℝ) :
    Integrable (fun z => ‖X+μ • z-p‖^2-‖P (X+μ • z)-q‖^2) k.law := by
  have hPc := hP.continuous
  have h1 : Integrable (fun z => ‖X+μ • z-p‖^2) k.law := by
    refine Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable ((‖X-p‖+|μ|)^2) ?_
    filter_upwards [k.law_ball] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h2 : X+μ • z-p = (X-p)+μ • z := by abel
    rw [h2]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]; nlinarith [abs_nonneg μ,norm_nonneg z]
  have h2 : Integrable (fun z => ‖P (X+μ • z)-q‖^2) k.law := by
    refine Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable ((‖P X-q‖+|μ|)^2) ?_
    filter_upwards [k.law_ball] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h3 : P (X+μ • z)-q = (P X-q)+(P (X+μ • z)-P X) := by abel
    have h4 := hP.dist_le_mul (X+μ • z) X
    rw [dist_eq_norm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,NNReal.coe_one,
      one_mul] at h4
    rw [h3]; refine (norm_add_le _ _).trans ?_
    nlinarith [abs_nonneg μ,norm_nonneg z]
  exact h1.sub h2

theorem integral_inner_avg (X : PL.𝔼 n) (μ : ℝ) (w : PL.𝔼 N) :
    ∫ z, ⟪w,P (X+μ • z)⟫ ∂k.law = ⟪w,k.avg P X μ⟫ :=
  integral_inner (𝕜 := ℝ) (k.integrable_avg hP X μ) w

theorem mean_defect_le (p : PL.𝔼 n) (q : PL.𝔼 N) (X : PL.𝔼 n) (μ : ℝ) :
    ∫ z, (‖X+μ • z-p‖^2-‖P (X+μ • z)-q‖^2) ∂k.law ≤ ‖X-p‖^2-‖k.avg P X μ-q‖^2+μ^2 := by
  set m := k.avg P X μ with hm
  have hi1 : Integrable (fun z => ⟪X-p,z⟫) k.law := Integrable.const_inner (𝕜 := ℝ) _ k.integrable_id
  have hi2 : Integrable (fun z => ⟪m-q,P (X+μ • z)⟫) k.law :=
    Integrable.const_inner (𝕜 := ℝ) _ (k.integrable_avg hP X μ)
  have h1 : ∫ z, ((‖X-p‖^2+μ^2+‖m-q‖^2+2*⟪m-q,q⟫)+(2*μ)*⟪X-p,z⟫-2*⟪m-q,P (X+μ • z)⟫) ∂k.law =
      ‖X-p‖^2-‖m-q‖^2+μ^2 := by
    have h2 : Integrable (fun z => (‖X-p‖^2+μ^2+‖m-q‖^2+2*⟪m-q,q⟫)+(2*μ)*⟪X-p,z⟫) k.law :=
      (integrable_const _).add (hi1.const_mul _)
    rw [integral_sub h2 (hi2.const_mul _),integral_add (integrable_const _) (hi1.const_mul _),
      integral_const_mul,integral_const_mul,k.integral_inner_id,k.integral_inner_avg hP]
    have h3 : ⟪m-q,m⟫ = ‖m-q‖^2+⟪m-q,q⟫ := by
      rw [← real_inner_self_eq_norm_sq,← inner_add_right,sub_add_cancel]
    rw [← hm,h3]; simp; ring
  rw [← h1]
  refine integral_mono_ae (k.integrable_defect hP p q X μ)
    (((integrable_const _).add (hi1.const_mul _)).sub (hi2.const_mul _)) ?_
  filter_upwards [k.law_ball] with z hz
  change ‖X+μ • z-p‖^2-‖P (X+μ • z)-q‖^2 ≤
    (‖X-p‖^2+μ^2+‖m-q‖^2+2*⟪m-q,q⟫)+(2*μ)*⟪X-p,z⟫-2*⟪m-q,P (X+μ • z)⟫
  have h2 : X+μ • z-p = (X-p)+μ • z := by abel
  have h4 : ‖z‖^2 ≤ 1 := by nlinarith [norm_nonneg z]
  rw [h2,norm_add_sq_real,inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have h5 := norm_sub_sq_real (P (X+μ • z)-q) (m-q)
  have h6 := sq_nonneg ‖(P (X+μ • z)-q)-(m-q)‖
  rw [real_inner_comm,inner_sub_right] at h5
  nlinarith [sq_nonneg μ]

theorem mean_defect_ge (p : PL.𝔼 n) (q : PL.𝔼 N) (X : PL.𝔼 n) (μ : ℝ) :
    ‖X-p‖^2-‖k.avg P X μ-q‖^2 ≤ ∫ z, (‖X+μ • z-p‖^2-‖P (X+μ • z)-q‖^2) ∂k.law := by
  set m := k.avg P X μ with hm
  have hi1 : Integrable (fun z => ⟪X-p,z⟫) k.law := Integrable.const_inner (𝕜 := ℝ) _ k.integrable_id
  have hi2 : Integrable (fun z => ⟪P X-q,P (X+μ • z)⟫) k.law :=
    Integrable.const_inner (𝕜 := ℝ) _ (k.integrable_avg hP X μ)
  have h1 : ∫ z, ((‖X-p‖^2-‖P X-q‖^2+2*⟪P X-q,P X⟫)+(2*μ)*⟪X-p,z⟫-2*⟪P X-q,P (X+μ • z)⟫) ∂k.law =
      ‖X-p‖^2-‖P X-q‖^2-2*⟪P X-q,m-P X⟫ := by
    have h2 : Integrable (fun z => (‖X-p‖^2-‖P X-q‖^2+2*⟪P X-q,P X⟫)+(2*μ)*⟪X-p,z⟫) k.law :=
      (integrable_const _).add (hi1.const_mul _)
    rw [integral_sub h2 (hi2.const_mul _),integral_add (integrable_const _) (hi1.const_mul _),
      integral_const_mul,integral_const_mul,k.integral_inner_id,k.integral_inner_avg hP,← hm,
      inner_sub_right]
    simp; ring
  have h3 : ‖X-p‖^2-‖m-q‖^2 ≤ ‖X-p‖^2-‖P X-q‖^2-2*⟪P X-q,m-P X⟫ := by
    have h4 := norm_add_sq_real (P X-q) (m-P X)
    have h5 : (P X-q)+(m-P X) = m-q := by abel
    rw [h5] at h4
    nlinarith [sq_nonneg ‖m-P X‖]
  refine h3.trans ?_
  rw [← h1]
  refine integral_mono_ae (((integrable_const _).add (hi1.const_mul _)).sub (hi2.const_mul _))
    (k.integrable_defect hP p q X μ) (Eventually.of_forall fun z => ?_)
  change (‖X-p‖^2-‖P X-q‖^2+2*⟪P X-q,P X⟫)+(2*μ)*⟪X-p,z⟫-2*⟪P X-q,P (X+μ • z)⟫ ≤
    ‖X+μ • z-p‖^2-‖P (X+μ • z)-q‖^2
  have h2 : X+μ • z-p = (X-p)+μ • z := by abel
  have h4 : P (X+μ • z)-q = (P X-q)+(P (X+μ • z)-P X) := by abel
  have h5 := hP.dist_le_mul (X+μ • z) X
  rw [dist_eq_norm,dist_eq_norm,add_sub_cancel_left,NNReal.coe_one,one_mul] at h5
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
  rw [h2,h4,norm_add_sq_real,norm_add_sq_real (P X-q),inner_smul_right,inner_sub_right]
  linarith

end Squares

/-- Law of the shift together with the choice of the branch. -/
def mixLaw (β : ℝ) : Measure (PL.𝔼 n × Bool) :=
  ENNReal.ofReal (1-β) • k.law.map (fun z => (z,false))+
    ENNReal.ofReal β • k.law.map (fun z => (z,true))

theorem mixLaw_prob {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) : IsProbabilityMeasure (k.mixLaw β) := by
  constructor
  have h2 (b : Bool) : (k.law.map fun z => (z,b)) univ = 1 := by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,measure_univ]
  rw [mixLaw,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,h2,h2,smul_eq_mul,smul_eq_mul,
    mul_one,mul_one,← ENNReal.ofReal_add (by linarith) h0]
  simp

theorem mix_ae {β : ℝ} {p : PL.𝔼 n × Bool → Prop} (h : ∀ b, ∀ᵐ z ∂k.law, p (z,b)) :
    ∀ᵐ ω ∂k.mixLaw β, p ω := by
  have h1 (b : Bool) : ∀ᵐ ω ∂k.law.map (fun z => (z,b)), p ω := by
    have h2 : MeasurableEmbedding (fun z : PL.𝔼 n => (z,b)) := measurableEmbedding_prod_mk_right b
    exact h2.ae_map_iff.mpr (h b)
  rw [mixLaw,ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (h1 false) _,Measure.ae_smul_measure (h1 true) _⟩

theorem integral_mix {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {β : ℝ} (h0 : 0 ≤ β)
    (h1 : β ≤ 1) {f : PL.𝔼 n × Bool → F} (hf : ∀ b, Integrable (fun z => f (z,b)) k.law) :
    ∫ ω, f ω ∂k.mixLaw β = (1-β) • (∫ z, f (z,false) ∂k.law)+β • ∫ z, f (z,true) ∂k.law := by
  have h2 (b : Bool) : MeasurableEmbedding (fun z : PL.𝔼 n => (z,b)) :=
    measurableEmbedding_prod_mk_right b
  have h3 (b : Bool) : Integrable f (k.law.map fun z => (z,b)) := (h2 b).integrable_map_iff.mpr (hf b)
  rw [mixLaw,integral_add_measure ((h3 false).smul_measure ENNReal.ofReal_ne_top)
    ((h3 true).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    (h2 false).integral_map,(h2 true).integral_map,ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal h0]

theorem mix_real_le {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {S : Set (PL.𝔼 n)} :
    (k.mixLaw β).real {ω | ω.2 = true ∨ ω.1 ∈ S} ≤ β+k.law.real S := by
  have h2 (b : Bool) : MeasurableEmbedding (fun z : PL.𝔼 n => (z,b)) :=
    measurableEmbedding_prod_mk_right b
  have := k.mixLaw_prob h0 h1
  have h3 : (k.mixLaw β) {ω | ω.2 = true ∨ ω.1 ∈ S} ≤ ENNReal.ofReal β+k.law S := by
    rw [mixLaw,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,(h2 false).map_apply,
      (h2 true).map_apply,smul_eq_mul,smul_eq_mul,add_comm]
    refine add_le_add ((mul_le_mul_right prob_le_one _).trans (mul_one _).le) ?_
    have h4 : (fun z : PL.𝔼 n => (z,false)) ⁻¹' {ω | ω.2 = true ∨ ω.1 ∈ S} = S := by
      ext z; simp
    rw [h4]
    calc _ ≤ 1*k.law S := mul_le_mul_left (ENNReal.ofReal_le_one.mpr (by linarith)) _
      _ = _ := one_mul _
  have h5 := ENNReal.toReal_mono (by finiteness) h3
  rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top (by finiteness),ENNReal.toReal_ofReal h0] at h5

section Blend
variable (P U : PL.𝔼 n → PL.𝔼 N)

/-- The blend of both averages. -/
def blend (β : ℝ) (X : PL.𝔼 n) (μ : ℝ) : PL.𝔼 N := (1-β) • k.avg P X μ+β • k.avg U X μ

/-- Random slope. -/
def slope (X : PL.𝔼 n) (μ : ℝ) (ω : PL.𝔼 n × Bool) : PL.𝔼 n →L[ℝ] PL.𝔼 N :=
  if ω.2 then fderiv ℝ U (X+μ • ω.1) else fderiv ℝ P (X+μ • ω.1)

variable {P U} (hP : LipschitzWith 1 P) (hU : LipschitzWith 1 U)

omit k in
theorem measurable_slope (X : PL.𝔼 n) (μ : ℝ) : Measurable (slope P U X μ) := by
  unfold slope
  refine Measurable.ite (measurable_snd (measurableSet_singleton true)) ?_ ?_
  · exact (measurable_fderiv ℝ U).comp (by fun_prop)
  · exact (measurable_fderiv ℝ P).comp (by fun_prop)

theorem slope_isom (X : PL.𝔼 n) {μ β : ℝ} (hμ : 0 < μ)
    (hiP : ∀ᵐ Y, Y ∈ ball X μ → ∀ v, ‖fderiv ℝ P Y v‖ = ‖v‖)
    (hiU : ∀ᵐ Y, Y ∈ ball X μ → ∀ v, ‖fderiv ℝ U Y v‖ = ‖v‖) :
    RandomIsom (k.mixLaw β) (slope P U X μ) := by
  refine ⟨(measurable_slope X μ).aestronglyMeasurable,k.mix_ae fun b => ?_⟩
  have hb (z : PL.𝔼 n) (hz : ‖z‖ < 1) : X+μ • z ∈ ball X μ := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hμ.le]
    nlinarith
  cases b
  · filter_upwards [k.law_ball,k.ae_shift hiP X hμ] with z h1 h2 using h2 (hb z h1)
  · filter_upwards [k.law_ball,k.ae_shift hiU X hμ] with z h1 h2 using h2 (hb z h1)

include hP hU

set_option maxHeartbeats 1000000 in
/-- Derivative of the blend as a mean of random slopes. -/
theorem hasFDerivAt_blend (X : PL.𝔼 n) {μ β : ℝ} (hμ : 0 < μ) (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    ∃ D : PL.𝔼 n × ℝ →L[ℝ] PL.𝔼 N,
      HasFDerivAt (fun q : PL.𝔼 n × ℝ => k.blend P U β q.1 q.2) D (X,μ) ∧
      ∀ ξ m, D (ξ,m) = (∫ ω, slope P U X μ ω ξ ∂k.mixLaw β)+
        m • ∫ ω, slope P U X μ ω ω.1 ∂k.mixLaw β := by
  obtain ⟨D₁,h2,h3⟩ := k.hasFDerivAt_avg hP X hμ
  obtain ⟨D₂,h4,h5⟩ := k.hasFDerivAt_avg hU X hμ
  refine ⟨(1-β) • D₁+β • D₂,(h2.const_smul (1-β)).add (h4.const_smul β),fun ξ m => ?_⟩
  have hi {f : PL.𝔼 n → PL.𝔼 N} (hf : LipschitzWith 1 f) (w : PL.𝔼 n → PL.𝔼 n) (hw : Measurable w)
      (C : ℝ) (hb : ∀ z, ‖z‖ < 1 → ‖w z‖ ≤ C) :
      Integrable (fun z => fderiv ℝ f (X+μ • z) (w z)) k.law := by
    refine Integrable.of_bound (measurable_app f (by fun_prop) hw).aestronglyMeasurable C ?_
    filter_upwards [k.law_ball] with z hz
    have h6 := (fderiv ℝ f (X+μ • z)).le_opNorm (w z)
    have h7 : ‖fderiv ℝ f (X+μ • z)‖ ≤ 1 := by simpa using norm_fderiv_le_of_lipschitz ℝ hf
    exact h6.trans ((mul_le_of_le_one_left (norm_nonneg _) h7).trans (hb z hz))
  have h6 : ∀ b, Integrable (fun z => slope P U X μ (z,b) ξ) k.law := by
    intro b; cases b
    · exact hi hP (fun _ => ξ) measurable_const ‖ξ‖ fun _ _ => le_rfl
    · exact hi hU (fun _ => ξ) measurable_const ‖ξ‖ fun _ _ => le_rfl
  have h7 : ∀ b, Integrable (fun z => slope P U X μ (z,b) z) k.law := by
    intro b; cases b
    · exact hi hP (fun z => z) measurable_id 1 fun _ h => h.le
    · exact hi hU (fun z => z) measurable_id 1 fun _ h => h.le
  rw [k.integral_mix h0 h1 h6,k.integral_mix h0 h1 h7]
  change (1-β) • D₁ (ξ,m)+β • D₂ (ξ,m) = _
  rw [h3,h5]
  have h8 {f : PL.𝔼 n → PL.𝔼 N} (hf : LipschitzWith 1 f) :
      ∫ z, fderiv ℝ f (X+μ • z) (ξ+m • z) ∂k.law =
        (∫ z, fderiv ℝ f (X+μ • z) ξ ∂k.law)+m • ∫ z, fderiv ℝ f (X+μ • z) z ∂k.law := by
    have h9 := hi hf (fun _ => ξ) measurable_const ‖ξ‖ fun _ _ => le_rfl
    have h10 : Integrable (fun z => m • fderiv ℝ f (X+μ • z) z) k.law :=
      (hi hf (fun z => z) measurable_id 1 fun _ h => h.le).smul m
    have h11 : ∫ z, (fderiv ℝ f (X+μ • z) ξ+m • fderiv ℝ f (X+μ • z) z) ∂k.law =
        (∫ z, fderiv ℝ f (X+μ • z) ξ ∂k.law)+∫ z, m • fderiv ℝ f (X+μ • z) z ∂k.law :=
      integral_add h9 h10
    rw [← integral_smul,← h11]
    simp only [map_add,map_smul]
  rw [h8 hP,h8 hU]
  simp only [slope,Bool.false_eq_true,if_true,if_false]
  rw [smul_add,smul_add,smul_add,smul_comm m,smul_comm m]
  abel

omit hP hU in
theorem mix_mean {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    ∫ ω : PL.𝔼 n × Bool, ω.1 ∂k.mixLaw β = 0 := by
  rw [k.integral_mix h0 h1 (f := fun ω : PL.𝔼 n × Bool => ω.1) (fun _ => k.integrable_id)]
  simp only [k.law_mean,smul_zero,add_zero]

end Blend
end Kernel
end PL
