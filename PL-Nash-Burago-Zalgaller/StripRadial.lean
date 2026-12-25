module

public import StripKernel

@[expose] public section

/-! Share of the pieces on which a mark is not exact (§10). The radial
derivative of the squared contact defect is integrated by parts against the
kernel. Also the second-order remainder of an average in its centre. -/

noncomputable section
open Set Metric Topology Filter MeasureTheory
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL
namespace Kernel
variable {n N : ℕ} (k : Kernel n)

/-- Volume of the unit ball. -/
def vol (n : ℕ) : ℝ := (volume : Measure (PL.𝔼 n)).real (closedBall 0 1)

theorem vol_nonneg (n : ℕ) : 0 ≤ vol n := measureReal_nonneg

def radC : ℝ := k.C*(1+3*vol n)

theorem radC_pos : 0 < k.radC := mul_pos k.C_pos (by have := vol_nonneg n; positivity)

theorem fderiv_zero {z : PL.𝔼 n} (hz : 1 ≤ ‖z‖) : fderiv ℝ k.φ z = 0 := by
  have h := k.grad z
  rw [k.supp z hz,Real.sqrt_zero,mul_zero] at h
  exact norm_le_zero_iff.mp h

theorem measurable_app {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] (g : PL.𝔼 n → F) {w v : PL.𝔼 n → PL.𝔼 n} (hv : Measurable v)
    (hw : Measurable w) : Measurable fun z => fderiv ℝ g (v z) (w z) :=
  isBoundedBilinearMap_apply.continuous.measurable.comp
    (((measurable_fderiv ℝ g).comp hv).prodMk hw)

theorem radial_bound {g : PL.𝔼 n → ℝ} {D : NNReal} (hg : LipschitzWith D g)
    (h0 : ∀ z, ‖z‖ ≤ 1 → 0 ≤ g z) (d : PL.𝔼 n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hm : ∫ z, g z ∂k.law ≤ ε*D) :
    ∫ z, fderiv ℝ g z (z+d) ∂k.law ≤ (1+‖d‖)*k.radC*D*Real.sqrt ε := by
  have hφg := integrable_mul hg k.smooth.continuous k.compact
  have hmass : ∫ z, g z ∂k.law = ∫ z, k.φ z*g z := by rw [k.integral_law]; rfl
  have hD : (0:ℝ) ≤ D := D.coe_nonneg
  have hφg0 (z) : 0 ≤ k.φ z*g z := by
    by_cases hz : ‖z‖ ≤ 1
    · exact mul_nonneg (k.nonneg z) (h0 z hz)
    · rw [k.supp z (not_le.mp hz).le,zero_mul]
  have hint (w : PL.𝔼 n → PL.𝔼 n) (hw : Measurable w) (hb : ∀ z, ‖z‖ ≤ 1 → ‖w z‖ ≤ 1+‖d‖) :
      Integrable (fun z => fderiv ℝ g z (w z)*k.φ z) := by
    have h1 : Integrable (fun z => (D*(1+‖d‖))*k.φ z) := k.integrable.const_mul _
    refine h1.mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact (measurable_app g measurable_id hw).aestronglyMeasurable.mul
        k.smooth.continuous.aestronglyMeasurable
    · by_cases hz : ‖z‖ ≤ 1
      · rw [norm_mul,Real.norm_of_nonneg (k.nonneg z)]
        refine mul_le_mul_of_nonneg_right ?_ (k.nonneg z)
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
          (norm_fderiv_le_of_lipschitz ℝ hg) (hb z hz) (norm_nonneg _) hD)
      · rw [k.supp z (not_le.mp hz).le]; simp
  have h1 : ∫ z, fderiv ℝ g z (z+d) ∂k.law =
      (∫ z, fderiv ℝ g z z*k.φ z)+∫ z, fderiv ℝ g z d*k.φ z := by
    rw [k.integral_law,← integral_add (hint (fun z => z) measurable_id
      (fun z hz => by linarith [norm_nonneg d])) (hint (fun _ => d) measurable_const
      (fun z hz => by linarith))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change k.φ z • fderiv ℝ g z (z+d) = fderiv ℝ g z z*k.φ z+fderiv ℝ g z d*k.φ z
    rw [map_add,smul_eq_mul]; ring
  have hDφ (w : PL.𝔼 n → PL.𝔼 n) (hw : Continuous w) :
      Integrable (fun z => fderiv ℝ k.φ z (w z)*g z) := by
    refine integrable_mul hg (w := fun z => fderiv ℝ k.φ z (w z))
      ((k.smooth.continuous_fderiv (by simp)).clm_apply hw) ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : PL.𝔼 n) 1) ?_
    intro z hz
    by_contra h
    rw [mem_closedBall,dist_zero_right,not_le] at h
    exact hz (by change fderiv ℝ k.φ z (w z) = 0; rw [k.fderiv_zero h.le]; rfl)
  have h2 : ∫ z, fderiv ℝ g z (z+d) ∂k.law ≤ -∫ z, fderiv ℝ k.φ z (z+d)*g z := by
    rw [h1,parts_dilation k hg,parts hg k.smooth k.compact d]
    have h3 : ∫ z, fderiv ℝ k.φ z (z+d)*g z =
        (∫ z, fderiv ℝ k.φ z z*g z)+∫ z, fderiv ℝ k.φ z d*g z := by
      rw [← integral_add (hDφ (fun z => z) continuous_id) (hDφ (fun _ => d) continuous_const)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      change fderiv ℝ k.φ z (z+d)*g z = _
      rw [map_add]; ring
    have h4 : 0 ≤ ∫ z, k.φ z*g z := integral_nonneg hφg0
    rw [h3]
    have h5 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  refine h2.trans ?_
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hss : Real.sqrt ε*Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
  have hsup (z) (hz : ‖z‖ ≤ 1) : g z ≤ 3*D := by
    have h3 : ∫ _z', g z ∂k.law ≤ ∫ z', (g z'+2*D) ∂k.law := by
      have hgi : Integrable g k.law := by
        have : Integrable (fun z => k.φ z • g z) := hφg
        rw [law]
        refine (integrable_withDensity_iff_integrable_smul' (f := fun z => ENNReal.ofReal (k.φ z))
          k.smooth.continuous.measurable.ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr ?_
        simpa only [ENNReal.toReal_ofReal (k.nonneg _)] using this
      refine integral_mono_ae (integrable_const _) (hgi.add (integrable_const _)) ?_
      filter_upwards [k.law_ball] with z' hz'
      have h4 := hg.dist_le_mul z z'
      rw [Real.dist_eq,dist_eq_norm] at h4
      have h5 : ‖z-z'‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
      have h6 := (abs_le.mp h4).2
      change g z ≤ g z'+2*D
      nlinarith
    have h4 : ∫ z', (g z'+2*D) ∂k.law ≤ 3*D := by
      have hgi : Integrable g k.law := by
        have : Integrable (fun z => k.φ z • g z) := hφg
        rw [law]
        refine (integrable_withDensity_iff_integrable_smul' (f := fun z => ENNReal.ofReal (k.φ z))
          k.smooth.continuous.measurable.ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr ?_
        simpa only [ENNReal.toReal_ofReal (k.nonneg _)] using this
      rw [integral_add hgi (integrable_const _)]
      simp; nlinarith
    simpa using h3.trans h4
  -- pointwise bound of the integrand
  let b (z : PL.𝔼 n) : ℝ := (1+‖d‖)*k.C*((Real.sqrt ε)⁻¹*(k.φ z*g z)+
    (closedBall (0 : PL.𝔼 n) 1).indicator (fun _ => Real.sqrt ε*(3*D)) z)
  have hind : Integrable ((closedBall (0 : PL.𝔼 n) 1).indicator (fun _ => Real.sqrt ε*(3*(D:ℝ)))) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hbi : Integrable b := ((hφg.const_mul _).add hind).const_mul _
  have h3 : -∫ z, fderiv ℝ k.φ z (z+d)*g z ≤ ∫ z, b z := by
    rw [← integral_neg]
    refine integral_mono (hDφ (fun z => z+d) (by fun_prop)).neg hbi fun z => ?_
    change -(fderiv ℝ k.φ z (z+d)*g z) ≤ b z
    by_cases hz : ‖z‖ ≤ 1
    · have h4 : ‖fderiv ℝ k.φ z (z+d)‖ ≤ (k.C*Real.sqrt (k.φ z))*(1+‖d‖) :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (k.grad z)
          ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _)
          (mul_nonneg k.C_pos.le (Real.sqrt_nonneg _)))
      rw [Real.norm_eq_abs] at h4
      have h5 := (abs_le.mp h4).1
      have hgz := h0 z hz
      have h6 : -(fderiv ℝ k.φ z (z+d)*g z) ≤ (k.C*Real.sqrt (k.φ z))*(1+‖d‖)*g z := by nlinarith
      refine h6.trans ?_
      simp only [b]
      rw [indicator_of_mem (by simpa using hz)]
      have h7 : Real.sqrt (k.φ z) ≤ (Real.sqrt ε)⁻¹*k.φ z+Real.sqrt ε := by
        have h8 := Real.sq_sqrt (k.nonneg z)
        have h9 := Real.sqrt_nonneg (k.φ z)
        have h10 : (Real.sqrt ε)⁻¹*k.φ z+Real.sqrt ε = (k.φ z+ε)/Real.sqrt ε := by
          field_simp; nlinarith
        rw [h10,le_div_iff₀ hs]
        nlinarith [sq_nonneg (Real.sqrt (k.φ z)-Real.sqrt ε)]
      have h8 : Real.sqrt (k.φ z)*g z ≤ (Real.sqrt ε)⁻¹*(k.φ z*g z)+Real.sqrt ε*(3*D) := by
        have h9 := mul_le_mul_of_nonneg_right h7 hgz
        have h10 := mul_le_mul_of_nonneg_left (hsup z hz) hs.le
        nlinarith
      have h9 : 0 ≤ (1+‖d‖)*k.C := mul_nonneg (by positivity) k.C_pos.le
      nlinarith [mul_le_mul_of_nonneg_left h8 h9]
    · rw [k.fderiv_zero (not_le.mp hz).le]
      simp only [b]
      rw [k.supp z (not_le.mp hz).le,indicator_of_notMem (by simpa using hz)]
      simp
  refine h3.trans ?_
  simp only [b]
  rw [integral_const_mul,integral_add (hφg.const_mul _) hind,integral_const_mul,
    integral_indicator measurableSet_closedBall,setIntegral_const,← hmass,smul_eq_mul]
  have h4 : (Real.sqrt ε)⁻¹*∫ z, g z ∂k.law ≤ Real.sqrt ε*D := by
    rw [inv_mul_le_iff₀ hs]
    calc _ ≤ ε*D := hm
      _ = _ := by rw [← mul_assoc,hss]
  have h5 : 0 ≤ (1+‖d‖)*k.C := mul_nonneg (by positivity) k.C_pos.le
  have h6 := mul_le_mul_of_nonneg_left h4 h5
  have h7 : (1+‖d‖)*k.radC*D*Real.sqrt ε =
      (1+‖d‖)*k.C*(Real.sqrt ε*D)+(1+‖d‖)*k.C*(vol n*(Real.sqrt ε*(3*D))) := by
    unfold radC; ring
  rw [h7,mul_add]
  exact add_le_add h6 le_rfl

section Bad
variable {P : PL.𝔼 n → PL.𝔼 N} (hP : LipschitzWith 1 P)

/-- Difference between the affine formula at the mark and its image. -/
def miss (P : PL.𝔼 n → PL.𝔼 N) (p : PL.𝔼 n) (q : PL.𝔼 N) (Y : PL.𝔼 n) : PL.𝔼 N :=
  fderiv ℝ P Y (Y-p)-(P Y-q)

theorem measurable_miss (hP : Continuous P) (p : PL.𝔼 n) (q : PL.𝔼 N) :
    Measurable (miss P p q) := by
  unfold miss
  exact (measurable_app P measurable_id (by fun_prop : Measurable fun Y : PL.𝔼 n => Y-p)).sub
    (hP.measurable.sub_const q)

include hP

/-- The set of bad pieces has small probability when the mean contact defect
is small compared with the radius. -/
theorem bad_mass (p : PL.𝔼 n) (q : PL.𝔼 N) (X : PL.𝔼 n) {μ L c ε : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hc : 0 < c) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hiso : ∀ᵐ Y, Y ∈ ball X μ → ∀ v, ‖fderiv ℝ P Y v‖ = ‖v‖)
    (hgap : ∀ᵐ Y, Y ∈ ball X μ → miss P p q Y = 0 ∨ c ≤ ‖miss P p q Y‖)
    (hL : ∀ Y ∈ closedBall X (2*μ), ‖Y-p‖ ≤ L ∧ ‖P Y-q‖ ≤ L)
    (h0 : ∀ Y ∈ closedBall X μ, ‖P Y-q‖ ≤ ‖Y-p‖)
    (hm : ∫ z, (‖X+μ • z-p‖^2-‖P (X+μ • z)-q‖^2) ∂k.law ≤ ε*(4*L*μ)) :
    k.law.real {z | miss P p q (X+μ • z) ≠ 0} ≤ 8*k.radC*L^2/c^2*Real.sqrt ε := by
  have hL0 : 0 < L := hμ.trans_le hμL
  let g₀ (z : PL.𝔼 n) : ℝ := ‖X+μ • z-p‖^2-‖P (X+μ • z)-q‖^2
  let D : NNReal := ⟨4*L*μ,by positivity⟩
  have hYm (z : PL.𝔼 n) (r : ℝ) (hz : ‖z‖ ≤ r) : X+μ • z ∈ closedBall X (r*μ) := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hμ.le]
    nlinarith
  have hlip : LipschitzOnWith D g₀ (closedBall 0 2) := by
    refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
    rw [mem_closedBall,dist_zero_right] at hz hw
    have h1 := hL _ (hYm z 2 hz)
    have h2 := hL _ (hYm w 2 hw)
    have h3 := hP.dist_le_mul (X+μ • z) (X+μ • w)
    have h4 : dist (X+μ • z) (X+μ • w) = μ*‖z-w‖ := by
      rw [dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_of_nonneg hμ.le]
    rw [h4,NNReal.coe_one,one_mul,dist_eq_norm] at h3
    have h5 : |‖X+μ • z-p‖-‖X+μ • w-p‖| ≤ μ*‖z-w‖ := by
      have := abs_norm_sub_norm_le (X+μ • z-p) (X+μ • w-p)
      rw [dist_eq_norm] at h4
      rw [sub_sub_sub_cancel_right,h4] at this; exact this
    have h6 : |‖P (X+μ • z)-q‖-‖P (X+μ • w)-q‖| ≤ μ*‖z-w‖ := by
      have := abs_norm_sub_norm_le (P (X+μ • z)-q) (P (X+μ • w)-q)
      rw [sub_sub_sub_cancel_right] at this; exact this.trans h3
    have hsq (a b B : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (haL : a ≤ L) (hbL : b ≤ L) (hab : |a-b| ≤ B) :
        |a^2-b^2| ≤ 2*L*B := by
      have : a^2-b^2 = (a-b)*(a+b) := by ring
      rw [this,abs_mul,abs_of_nonneg (add_nonneg ha hb)]
      nlinarith [abs_nonneg (a-b)]
    have h7 := hsq _ _ _ (norm_nonneg _) (norm_nonneg _) h1.1 h2.1 h5
    have h8 := hsq _ _ _ (norm_nonneg _) (norm_nonneg _) h1.2 h2.2 h6
    rw [Real.dist_eq,dist_eq_norm]
    have h9 : g₀ z-g₀ w = (‖X+μ • z-p‖^2-‖X+μ • w-p‖^2)-(‖P (X+μ • z)-q‖^2-‖P (X+μ • w)-q‖^2) := by
      simp only [g₀]; ring
    rw [h9]
    refine (abs_sub _ _).trans ?_
    change _ ≤ (4*L*μ)*‖z-w‖
    linarith
  obtain ⟨g,hg,hgE⟩ := hlip.extend_real
  have hball (z : PL.𝔼 n) (hz : ‖z‖ ≤ 1) : g z = g₀ z :=
    (hgE (by rw [mem_closedBall,dist_zero_right]; linarith)).symm
  have hmg : ∫ z, g z ∂k.law ≤ ε*D := by
    refine le_trans (le_of_eq ?_) hm
    refine integral_congr_ae ?_
    filter_upwards [k.law_ball] with z hz using hball z hz.le
  have hrad := k.radial_bound hg (fun z hz => by
    rw [hball z hz]
    have h1 := h0 (X+μ • z) (by simpa using hYm z 1 hz)
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) h1 2)) (μ⁻¹ • (X-p)) hε hε1 hmg
  -- the radial derivative
  let S := {z | miss P p q (X+μ • z) ≠ 0}
  have hmm : Measurable fun z => miss P p q (X+μ • z) :=
    (measurable_miss hP.continuous p q).comp (by fun_prop)
  have hSm : MeasurableSet S := (hmm (measurableSet_singleton 0)).compl
  have hder : ∀ᵐ z ∂k.law, S.indicator (fun _ => c^2) z ≤ fderiv ℝ g z (z+μ⁻¹ • (X-p)) := by
    filter_upwards [k.law_ball,k.ae_diff hP X hμ,k.ae_shift hiso X hμ,k.ae_shift hgap X hμ]
      with z hz hd h1 h2
    have hYb : X+μ • z ∈ ball X μ := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hμ.le]
      nlinarith
    set Y := X+μ • z with hYdef
    have hev : g =ᶠ[𝓝 z] g₀ := by
      filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0 : PL.𝔼 n) 1 by simpa using hz)] with w hw
      exact hball w (by simpa using (mem_ball.mp hw).le)
    have hA : HasFDerivAt (fun w : PL.𝔼 n => X+μ • w) (μ • ContinuousLinearMap.id ℝ (PL.𝔼 n)) z :=
      ((hasFDerivAt_id z).const_smul μ).const_add X
    have hd1 := (hA.sub_const p).norm_sq
    have hd2 := ((HasFDerivAt.comp z (g := P) (f := fun w : PL.𝔼 n => X+μ • w) hd.hasFDerivAt hA).sub_const
      q).norm_sq
    have hgd := (hd1.sub hd2).congr_of_eventuallyEq hev
    have hw : μ • (z+μ⁻¹ • (X-p)) = Y-p := by
      rw [smul_add,smul_inv_smul₀ hμ.ne',hYdef]; abel
    have hval : fderiv ℝ g z (z+μ⁻¹ • (X-p)) =
        2*⟪Y-p,Y-p⟫-2*⟪P Y-q,fderiv ℝ P Y (Y-p)⟫ := by
      rw [hgd.fderiv]
      change 2 • ⟪X+μ • z-p,μ • (z+μ⁻¹ • (X-p))⟫-
        2 • ⟪P (X+μ • z)-q,fderiv ℝ P Y (μ • (z+μ⁻¹ • (X-p)))⟫ = _
      rw [hw,nsmul_eq_mul,nsmul_eq_mul]; rfl
    have hid : 2*⟪Y-p,Y-p⟫-2*⟪P Y-q,fderiv ℝ P Y (Y-p)⟫ =
        (‖Y-p‖^2-‖P Y-q‖^2)+‖miss P p q Y‖^2 := by
      unfold miss
      rw [norm_sub_sq_real (fderiv ℝ P Y (Y-p)),h1 hYb,real_inner_self_eq_norm_sq,
        real_inner_comm (P Y-q)]; ring
    rw [hval,hid]
    have hge : 0 ≤ ‖Y-p‖^2-‖P Y-q‖^2 :=
      sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (h0 Y (ball_subset_closedBall hYb)) 2)
    by_cases hS : z ∈ S
    · rw [indicator_of_mem hS]
      have h3 := (h2 hYb).resolve_left hS
      nlinarith
    · rw [indicator_of_notMem hS]; positivity
  have hDint : Integrable (fun z => fderiv ℝ g z (z+μ⁻¹ • (X-p))) k.law := by
    refine Integrable.of_bound (measurable_app g measurable_id
      (by fun_prop : Measurable fun z : PL.𝔼 n => z+μ⁻¹ • (X-p))).aestronglyMeasurable
      (D*(1+‖μ⁻¹ • (X-p)‖)) ?_
    filter_upwards [k.law_ball] with z hz
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      (norm_fderiv_le_of_lipschitz ℝ hg) ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _)
        D.coe_nonneg)
  have hlow : c^2*k.law.real S ≤ ∫ z, fderiv ℝ g z (z+μ⁻¹ • (X-p)) ∂k.law := by
    have h1 : ∫ z, S.indicator (fun _ => c^2) z ∂k.law = c^2*k.law.real S := by
      rw [integral_indicator hSm,setIntegral_const,smul_eq_mul,mul_comm]
    rw [← h1]
    exact integral_mono_ae ((integrable_const _).indicator hSm) hDint hder
  have h1 := hlow.trans hrad
  have h2 : (1+‖μ⁻¹ • (X-p)‖)*(4*L*μ) ≤ 8*L^2 := by
    have h3 : ‖X-p‖ ≤ L := (hL X (mem_closedBall_self (by positivity))).1
    have h4 : (1+‖μ⁻¹ • (X-p)‖)*(4*L*μ) = 4*L*(μ+‖X-p‖) := by
      rw [norm_smul,norm_inv,Real.norm_of_nonneg hμ.le]; field_simp
    rw [h4]; nlinarith
  have h3 : (1+‖μ⁻¹ • (X-p)‖)*k.radC*D*Real.sqrt ε ≤ 8*k.radC*L^2*Real.sqrt ε := by
    have h4 : (1+‖μ⁻¹ • (X-p)‖)*k.radC*D*Real.sqrt ε =
        ((1+‖μ⁻¹ • (X-p)‖)*(4*L*μ))*(k.radC*Real.sqrt ε) := by
      change (1+‖μ⁻¹ • (X-p)‖)*k.radC*(4*L*μ)*Real.sqrt ε = _; ring
    rw [h4]
    calc _ ≤ (8*L^2)*(k.radC*Real.sqrt ε) := mul_le_mul_of_nonneg_right h2
          (mul_nonneg k.radC_pos.le (Real.sqrt_nonneg _))
      _ = _ := by ring
  have h4 : 8*k.radC*L^2/c^2*Real.sqrt ε = (8*k.radC*L^2*Real.sqrt ε)/c^2 := by ring
  rw [h4,le_div_iff₀ (by positivity)]
  linarith

end Bad

section Second

/-- Averages have a derivative in the centre with Lipschitz constant `C/μ`. -/
theorem exists_second : ∃ C > 0, ∀ {f : PL.𝔼 n → PL.𝔼 N}, LipschitzWith 1 f → ∀ (X v : PL.𝔼 n) {μ : ℝ},
    0 < μ → ‖k.avg f (X+v) μ-k.avg f X μ-∫ z, fderiv ℝ f (X+μ • z) v ∂k.law‖ ≤ C*‖v‖^2/μ := by
  obtain ⟨L,hL⟩ := k.lip
  let V := (volume : Measure (PL.𝔼 n)).real (closedBall 0 2)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨L*V+2,by positivity,?_⟩
  intro f hf X v μ hμ
  let T (Y : PL.𝔼 n) : PL.𝔼 n →L[ℝ] PL.𝔼 N := ∫ z, fderiv ℝ f (Y+μ • z) ∂k.law
  have hTi (Y) : Integrable (fun z => fderiv ℝ f (Y+μ • z)) k.law :=
    Integrable.of_bound (k.meas_fderiv Y μ) 1
      (Eventually.of_forall fun z => by simpa using norm_fderiv_le_of_lipschitz ℝ hf)
  have hTa (Y v') : T Y v' = ∫ z, fderiv ℝ f (Y+μ • z) v' ∂k.law :=
    ContinuousLinearMap.integral_apply (hTi Y) v'
  have hTd (Y) : HasFDerivAt (fun Y => k.avg f Y μ) (T Y) Y := by
    obtain ⟨D,h1,h2⟩ := k.hasFDerivAt_avg hf Y hμ
    have h3 : HasFDerivAt (fun Y : PL.𝔼 n => (Y,μ)) (ContinuousLinearMap.inl ℝ (PL.𝔼 n) ℝ) Y :=
      hasFDerivAt_prodMk_left Y μ
    have h4 := HasFDerivAt.comp Y (g := fun q : PL.𝔼 n × ℝ => k.avg f q.1 q.2) h1 h3
    refine h4.congr_fderiv ?_
    ext1 v'
    rw [hTa]
    change D (v',0) = _
    rw [h2]; simp
  -- the slope changes slowly
  have hshift (Y w v' : PL.𝔼 n) : T (Y+μ • w) v'-T Y v' =
      ∫ z, (k.φ (z-w)-k.φ z) • fderiv ℝ f (Y+μ • z) v' := by
    have hi (w : PL.𝔼 n) : Integrable (fun z => k.φ (z-w) • fderiv ℝ f (Y+μ • z) v') := by
      refine ((k.integrable.comp_sub_right w).mul_const ‖v'‖).mono' ?_ (Eventually.of_forall fun z => ?_)
      · exact (k.smooth.continuous.comp (by fun_prop)).aestronglyMeasurable.smul
          (((measurable_fderiv ℝ f).comp (by fun_prop : Measurable fun z : PL.𝔼 n =>
            Y+μ • z)).aestronglyMeasurable.apply_continuousLinearMap v')
      · rw [norm_smul,Real.norm_of_nonneg (k.nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (k.nonneg _)
        have h1 := (fderiv ℝ f (Y+μ • z)).le_opNorm v'
        have h2 : ‖fderiv ℝ f (Y+μ • z)‖ ≤ 1 := by simpa using norm_fderiv_le_of_lipschitz ℝ hf
        nlinarith [norm_nonneg v']
    have h1 : T (Y+μ • w) v' = ∫ z, k.φ (z-w) • fderiv ℝ f (Y+μ • z) v' := by
      rw [hTa,k.integral_law,← integral_sub_right_eq_self _ w]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      change k.φ (z-w) • fderiv ℝ f (Y+μ • w+μ • (z-w)) v' = _
      congr 3; rw [smul_sub]; abel_nf
    have h2 := hi 0
    simp only [sub_zero] at h2
    rw [h1,hTa,k.integral_law,← integral_sub (hi w) h2]
    simp only [sub_smul]
  have hTb (Y : PL.𝔼 n) (hY : ‖Y-X‖ ≤ ‖v‖) : ‖T Y-T X‖ ≤ (L*V+2)*‖v‖/μ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v' => ?_
    change ‖T Y v'-T X v'‖ ≤ _
    let w := μ⁻¹ • (Y-X)
    have hYw : Y = X+μ • w := by simp only [w]; rw [smul_inv_smul₀ hμ.ne']; abel
    have hw : ‖w‖ ≤ ‖v‖/μ := by
      simp only [w]; rw [norm_smul,norm_inv,Real.norm_of_nonneg hμ.le,inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hY hμ.le
    have hvμ : 0 ≤ ‖v‖/μ := by positivity
    by_cases hw1 : ‖w‖ ≤ 1
    · rw [hYw,hshift]
      have h1 : ∫ z, ‖(k.φ (z-w)-k.φ z) • fderiv ℝ f (X+μ • z) v'‖ ≤
          ∫ z, (closedBall (0 : PL.𝔼 n) 2).indicator (fun _ => L*‖w‖*‖v'‖) z := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          ((integrable_indicator_iff measurableSet_closedBall).mpr
            (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne))
          (Eventually.of_forall fun z => ?_)
        change ‖(k.φ (z-w)-k.φ z) • fderiv ℝ f (X+μ • z) v'‖ ≤ _
        by_cases hz : ‖z‖ ≤ 2
        · rw [indicator_of_mem (by simpa using hz),norm_smul]
          have h2 := hL.dist_le_mul (z-w) z
          rw [dist_eq_norm,dist_eq_norm,sub_sub_cancel_left,norm_neg] at h2
          have h3 := (fderiv ℝ f (X+μ • z)).le_opNorm v'
          have h4 : ‖fderiv ℝ f (X+μ • z)‖ ≤ 1 := by simpa using norm_fderiv_le_of_lipschitz ℝ hf
          exact mul_le_mul h2 (h3.trans (by nlinarith [norm_nonneg v'])) (norm_nonneg _) (by positivity)
        · push_neg at hz
          have h2 : 1 ≤ ‖z-w‖ := by
            have := norm_sub_norm_le z w; linarith
          rw [indicator_of_notMem (by simpa using hz),k.supp _ h2,k.supp z (by linarith)]
          simp
      refine (norm_integral_le_integral_norm _).trans (h1.trans ?_)
      rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul]
      have h5 : V*(L*‖w‖*‖v'‖) ≤ V*(L*(‖v‖/μ)*‖v'‖) := by gcongr
      refine h5.trans ?_
      have h6 : (L*V+2)*‖v‖/μ*‖v'‖ = V*(L*(‖v‖/μ)*‖v'‖)+2*(‖v‖/μ)*‖v'‖ := by ring
      rw [h6]
      have : 0 ≤ 2*(‖v‖/μ)*‖v'‖ := by positivity
      linarith
    · have h1 (Y) : ‖T Y v'‖ ≤ ‖v'‖ := by
        rw [hTa]
        have h2 := norm_integral_le_of_norm_le_const (μ := k.law) (C := ‖v'‖)
          (f := fun z => fderiv ℝ f (Y+μ • z) v') (Eventually.of_forall fun z => by
            have h3 := (fderiv ℝ f (Y+μ • z)).le_opNorm v'
            have h4 : ‖fderiv ℝ f (Y+μ • z)‖ ≤ 1 := by simpa using norm_fderiv_le_of_lipschitz ℝ hf
            nlinarith [norm_nonneg v'])
        simpa using h2
      refine (norm_sub_le _ _).trans ((add_le_add (h1 _) (h1 _)).trans ?_)
      have h2 : 1 ≤ ‖v‖/μ := (not_le.mp hw1).le.trans hw
      have h6 : (L*V+2)*‖v‖/μ*‖v'‖ = (L*V)*(‖v‖/μ)*‖v'‖+2*(‖v‖/μ)*‖v'‖ := by ring
      rw [h6]
      have h7 : 0 ≤ (L*V)*(‖v‖/μ)*‖v'‖ := by positivity
      nlinarith [norm_nonneg v']
  have h := (convex_closedBall X ‖v‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun Y => k.avg f Y μ) (f' := T) (φ := T X) (C := (L*V+2)*‖v‖/μ) (x := X) (y := X+v)
    (fun Y _ => (hTd Y).hasFDerivWithinAt)
    (fun Y hY => hTb Y (by rw [← dist_eq_norm]; exact mem_closedBall.mp hY))
    (mem_closedBall_self (norm_nonneg _)) (by simp)
  rw [add_sub_cancel_left,hTa] at h
  refine h.trans (le_of_eq ?_)
  ring

end Second
end Kernel
end PL
