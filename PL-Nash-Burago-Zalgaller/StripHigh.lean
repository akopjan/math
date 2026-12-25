module

public import StripBlend

@[expose] public section

/-! Condition (27) for the blended map where the smooth strip has a definite
weight (§10): the slopes are compared with the tangent map at the centre. -/

noncomputable section
open Set Metric Topology Filter MeasureTheory
open scoped BigOperators RealInnerProductSpace Classical
namespace PL
namespace ContactCenter
variable {n N : ℕ} {ι : Type} [Fintype ι] {Z : ContactCenter n N ι}

/-- Contact vectors at a nearby point are almost contact vectors at the centre. -/
theorem near_vector {W : PL.𝔼 n} {F : PL.𝔼 N} (hW : ‖Z.ell‖*‖W-Z.t₀‖ ≤ 1/2) (I : Finset ι)
    (c : ι → ℝ) (hI : ∀ i ∈ I, Z.Act i) {z : PL.𝔼 n} (hz : z = ∑ i ∈ I, c i • (Z.p i-W)) :
    (∃ s ∈ Z.span, ‖z-s‖ ≤ 2*‖Z.ell‖*‖W-Z.t₀‖*‖z‖) ∧
    ‖∑ i ∈ I, c i • (Z.q i-F)-Z.V z‖ ≤ 2*‖Z.ell‖*(‖W-Z.t₀‖+‖F-Z.z₀‖)*‖z‖ := by
  set S := ∑ i ∈ I, c i with hS
  have h1 : z = (∑ i ∈ I, c i • (Z.p i-Z.t₀))-S • (W-Z.t₀) := by
    rw [hz,hS,Finset.sum_smul,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_sub]; congr 1; abel
  have h2 : ∑ i ∈ I, c i • (Z.q i-F) = (∑ i ∈ I, c i • (Z.q i-Z.z₀))-S • (F-Z.z₀) := by
    rw [hS,Finset.sum_smul,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_sub]; congr 1; abel
  have h3 : Z.V (∑ i ∈ I, c i • (Z.p i-Z.t₀)) = ∑ i ∈ I, c i • (Z.q i-Z.z₀) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [map_smul,Z.V_eq i (hI i hi)]
  have h4 : Z.ell z = S*(1-Z.ell (W-Z.t₀)) := by
    rw [h1,map_sub,map_smul,map_sum,smul_eq_mul]
    have h5 : ∑ i ∈ I, Z.ell (c i • (Z.p i-Z.t₀)) = S := by
      rw [hS]
      exact Finset.sum_congr rfl fun i hi => by
        rw [map_smul,smul_eq_mul,Z.ell_eq i (hI i hi),mul_one]
    rw [h5]; ring
  have h5 : |S| ≤ 2*‖Z.ell‖*‖z‖ := by
    have h6 := Z.ell.le_opNorm z
    have h7 := Z.ell.le_opNorm (W-Z.t₀)
    rw [Real.norm_eq_abs] at h6 h7
    have h8 : 1/2 ≤ 1-Z.ell (W-Z.t₀) := by have := (abs_le.mp (h7.trans hW)).2; linarith
    rw [h4,abs_mul,abs_of_pos (by linarith : 0 < 1-Z.ell (W-Z.t₀))] at h6
    have h9 := mul_le_mul_of_nonneg_left h8 (abs_nonneg S)
    linarith
  have h6 : 0 ≤ 2*‖Z.ell‖*‖z‖ := by positivity
  refine ⟨⟨∑ i ∈ I, c i • (Z.p i-Z.t₀),Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hI i hi,rfl⟩),?_⟩,?_⟩
  · have h7 : z-∑ i ∈ I, c i • (Z.p i-Z.t₀) = -(S • (W-Z.t₀)) := by rw [h1]; abel
    rw [h7,norm_neg,norm_smul,Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_right h5 (norm_nonneg (W-Z.t₀))
    linarith
  · have h7 : ∑ i ∈ I, c i • (Z.q i-F)-Z.V z = S • (Z.V (W-Z.t₀)-(F-Z.z₀)) := by
      conv_lhs => rw [h1]
      rw [map_sub,map_smul,h2,h3,sub_sub_sub_cancel_left,← smul_sub]
    rw [h7,norm_smul,Real.norm_eq_abs]
    have h8 : ‖Z.V (W-Z.t₀)-(F-Z.z₀)‖ ≤ ‖W-Z.t₀‖+‖F-Z.z₀‖ := by
      refine (norm_sub_le _ _).trans ?_; rw [Z.V.norm_map]
    have := mul_le_mul h5 h8 (norm_nonneg _) h6
    linarith

variable {A : PL.𝔼 n →L[ℝ] PL.𝔼 N} {η g₀ θ : ℝ}

/-- The tangent map in directions near the span. -/
theorem Tangent.near (hT : Z.Tangent A η g₀) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) {z s : PL.𝔼 n}
    (hs : s ∈ Z.span) (hz : ‖z-s‖ ≤ θ*‖z‖) :
    ‖Z.V z-A z‖^2+4*η^2*‖A z‖^2 ≤ (4*η^2+20*θ)*‖z‖^2 := by
  have h1 := hT.slope s hs
  have h2 := quad_diff hT.norm_le s z
  have hz0 := norm_nonneg z
  have h3 : ‖s‖ ≤ 2*‖z‖ := by
    have h4 : s = z-(z-s) := by abel
    rw [h4]; refine (norm_sub_le _ _).trans ?_; nlinarith
  have h4 : 2*‖z-s‖*(‖s‖+‖z‖) ≤ 6*(θ*‖z‖^2) := by
    have := mul_le_mul (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 2))
      (by linarith : ‖s‖+‖z‖ ≤ 3*‖z‖) (by positivity) (by positivity)
    linarith
  have hη : η^2 ≤ 1 := by nlinarith [hT.η_nonneg,hT.η_le]
  have h5 : ‖Z.V z-A z‖ ≤ ‖Z.V s-A s‖+2*(θ*‖z‖) := by
    have h6 : Z.V z-A z = (Z.V s-A s)+(Z.V (z-s)-A (z-s)) := by rw [map_sub,map_sub]; abel
    rw [h6]
    refine (norm_add_le _ _).trans ?_
    have h7 := norm_sub_le (Z.V (z-s)) (A (z-s))
    rw [Z.V.norm_map] at h7
    linarith [hT.norm_le (z-s)]
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
  have h7 : (‖Z.V s-A s‖+2*(θ*‖z‖))^2 ≤ 2*‖Z.V s-A s‖^2+8*(θ*‖z‖)^2 := by
    nlinarith [sq_nonneg (‖Z.V s-A s‖-2*(θ*‖z‖))]
  have h8 : (θ*‖z‖)^2 ≤ θ*‖z‖^2 := by
    have : (θ*‖z‖)^2 = θ*(θ*‖z‖^2) := by ring
    rw [this]; exact mul_le_of_le_one_left (by positivity) hθ1
  have h9 : 0 ≤ θ*‖z‖^2 := by positivity
  have hQ : 0 ≤ ‖z‖^2-‖A z‖^2 := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hT.norm_le z) 2)
  have h10 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add le_rfl h4)) (sq_nonneg η)
  have h11 := mul_le_mul_of_nonneg_right hη h9
  have h12 := mul_nonneg (sq_nonneg η) hQ
  nlinarith

/-- A quadratic functional of a convex combination. -/
theorem quad_combo {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (y a a' : F)
    {χ c K : ℝ} (h0 : 0 ≤ χ) (h1 : χ ≤ 1) (hc : 0 ≤ c) (ha : ‖y-a‖^2+c*‖a‖^2 ≤ K)
    (ha' : ‖y-a'‖^2+c*‖a'‖^2 ≤ K) :
    ‖y-((1-χ) • a+χ • a')‖^2+c*‖(1-χ) • a+χ • a'‖^2 ≤ K := by
  have h2 := RandomIsom.norm_combo_sq (y-a) (y-a') h0 h1
  have h3 := RandomIsom.norm_combo_sq a a' h0 h1
  have h4 : y-((1-χ) • a+χ • a') = (1-χ) • (y-a)+χ • (y-a') := by module
  rw [h4]
  have h5 := mul_le_mul_of_nonneg_left h3 hc
  have h6 := mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ 1-χ)
  have h7 := mul_le_mul_of_nonneg_left ha' h0
  linarith

/-- Perturbation of the functional. -/
theorem quad_perturb {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {y y' a a' : F}
    {t c e : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) (hc4 : c ≤ 4) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hy : ‖y‖ ≤ t) (ha : ‖a‖ ≤ t)
    (hy' : ‖y'-y‖ ≤ e*t) (ha' : ‖a'-a‖ ≤ e*t) :
    ‖y'-a'‖^2+c*‖a'‖^2 ≤ ‖y-a‖^2+c*‖a‖^2+24*(e*t^2) := by
  have h1 : ‖y'-a'‖ ≤ ‖y-a‖+2*(e*t) := by
    have h2 : y'-a' = (y-a)+((y'-y)-(a'-a)) := by abel
    rw [h2]; refine (norm_add_le _ _).trans ?_
    linarith [norm_sub_le (y'-y) (a'-a)]
  have h2 : ‖a'‖ ≤ ‖a‖+e*t := by
    have h3 : a' = a+(a'-a) := by abel
    conv_lhs => rw [h3]
    exact (norm_add_le _ _).trans (by linarith)
  have h3 : ‖y-a‖ ≤ 2*t := (norm_sub_le _ _).trans (by linarith)
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hs : 0 ≤ e*t^2 := by positivity
  have h6 : (e*t)^2 ≤ e*t^2 := by
    have : (e*t)^2 = e*(e*t^2) := by ring
    rw [this]; exact mul_le_of_le_one_left hs he1
  have h7 : ‖y-a‖*(e*t) ≤ 2*(e*t^2) := by
    have := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ e*t); linarith
  have h8 : ‖a‖*(e*t) ≤ e*t^2 := by
    have := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ e*t); linarith
  have h9 : ‖a'‖^2 ≤ ‖a‖^2+3*(e*t^2) := by nlinarith
  have h10 := mul_le_mul_of_nonneg_left h9 hc
  have h11 := mul_le_mul_of_nonneg_right hc4 (by positivity : 0 ≤ 3*(e*t^2))
  nlinarith

/-- Condition (27) at a point where the smooth strip has weight at least `θ₁`. -/
theorem exists_high_slope (k : Kernel n) (g₀ : ℝ) (Z : ContactCenter n N ι) : ∃ C > 0,
    ∀ {A : PL.𝔼 n →L[ℝ] PL.𝔼 N} {η θ e : ℝ} {U P G : PL.𝔼 n → PL.𝔼 N} {κ ρ₁ c₀ : ℝ} {S : StripStep n},
    Z.Tangent A η g₀ → 0 < θ → 12*θ ≤ g₀ → ‖Z.ell‖*θ ≤ 1/4 → ∀ {ρ ϑ : ℝ}, ϑ ≤ θ → ϑ < ρ → Z.StepLocal κ ρ ρ₁ ϑ c₀ U P →
    (∀ y ∈ ball Z.t₀ ρ, ∀ y' ∈ ball Z.t₀ ρ, ‖U y'-U y-A (y'-y)‖ ≤ θ*‖y'-y‖+e) →
    ∀ {W : PL.𝔼 n}, 0 < S.r W → closedBall (S.ctr W) (2*(S.b*S.r W)) ⊆ ball Z.t₀ ρ₁ →
    e ≤ θ^2*(S.b*S.r W) → S.b ≤ θ → S.β ≤ θ → S.ω₀ ≤ θ →
    ∀ {D G' : PL.𝔼 n →L[ℝ] PL.𝔼 N}, ‖G'-A‖ ≤ θ → (∀ z, ‖S.dctr W z-z‖ ≤ θ*‖z‖) →
    ∀ {w : PL.𝔼 N}, ‖w‖ ≤ θ →
    (∀ z, D z = RandomIsom.layerD (k.mixLaw S.β) (Kernel.slope P U (S.ctr W) (S.b*S.r W))
      (fun ω => ω.1) (S.χ (S.r W)) S.ω₀ S.b (S.r z) (S.dctr W z) (G' (S.dctr W z)) w) →
    (∀ z, ‖D z‖^2 ≤ (1-S.χ (S.r W)*g₀+C*θ)*‖z‖^2) ∧
    ∀ {F : PL.𝔼 N}, 2*‖Z.ell‖*(‖W-Z.t₀‖+‖F-Z.z₀‖) ≤ θ →
    ∀ (I : Finset ι) (c : ι → ℝ), (∀ i ∈ I, Z.Act i) → ∀ {z : PL.𝔼 n} {v : PL.𝔼 N},
      z = ∑ i ∈ I, c i • (Z.p i-W) → v = ∑ i ∈ I, c i • (Z.q i-F) →
      ‖v-D z‖^2+4*η^2*‖D z‖^2 ≤ (4*η^2+C*θ)*‖z‖^2 := by
  obtain ⟨C,hC,hfar⟩ := exists_far_slope (Z := Z) (N := N) k g₀
  refine ⟨C+400,by linarith,?_⟩
  intro A η θ e U P G κ ρ₁ c₀ S hT hθ hθ1 hθ2 ρ ϑ hϑ hρ h hdev W hW hX he hb hβ hω D G' hG' hz' w hw hD
  have hg := hT.g_pos
  have hg1 := hT.g_le
  have hθ12 : θ ≤ 1/12 := by linarith
  have hμ : 0 < S.b*S.r W := mul_pos S.b_pos hW
  set μ := S.b*S.r W
  set X := S.ctr W
  have := k.mixLaw_prob S.β_nonneg S.β_le
  have hsub : ball X μ ⊆ ball Z.t₀ ρ₁ :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hX)
  have hRI : RandomIsom (k.mixLaw S.β) (Kernel.slope P U X μ) := by
    refine k.slope_isom _ hμ ?_ ?_
    · filter_upwards [h.isoP] with Y hY hYb using hY (hsub hYb)
    · filter_upwards [h.isoU] with Y hY hYb using hY (hsub hYb)
  have hZ : AEStronglyMeasurable (fun ω : PL.𝔼 n × Bool => ω.1) (k.mixLaw S.β) :=
    measurable_fst.aestronglyMeasurable
  have hZ1 : ∀ᵐ ω ∂k.mixLaw S.β, ‖ω.1‖ ≤ 1 := k.mix_ae fun b => by
    filter_upwards [k.law_ball] with x hx using hx.le
  have hcr := hRI.cross_norm_le hZ hZ1
  have hχ0 := S.χ_nonneg (S.r W)
  have hχ1 := S.χ_le (S.r W)
  set χ := S.χ (S.r W)
  let DP (z : PL.𝔼 n) : PL.𝔼 N := ∫ x, fderiv ℝ P (X+μ • x) z ∂k.law
  let M (z : PL.𝔼 n) : PL.𝔼 N := (1-χ) • DP z+χ • A z
  have hmean {f : PL.𝔼 n → PL.𝔼 N} (hf : LipschitzWith 1 f) (z : PL.𝔼 n) :
      Integrable (fun x => fderiv ℝ f (X+μ • x) z) k.law ∧
      ‖∫ x, fderiv ℝ f (X+μ • x) z ∂k.law‖ ≤ ‖z‖ := by
    have h1 (x : PL.𝔼 n) : ‖fderiv ℝ f (X+μ • x) z‖ ≤ ‖z‖ := by
      refine ((fderiv ℝ f (X+μ • x)).le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
      simpa using norm_fderiv_le_of_lipschitz ℝ hf
    refine ⟨Integrable.of_bound (Kernel.measurable_app f (by fun_prop) measurable_const).aestronglyMeasurable
      ‖z‖ (Eventually.of_forall h1),?_⟩
    simpa using norm_integral_le_of_norm_le_const (μ := k.law) (Eventually.of_forall h1)
  have hAn := hT.norm_le
  have hMn (z : PL.𝔼 n) : ‖M z‖ ≤ ‖z‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ 1-χ),Real.norm_of_nonneg hχ0]
    have h1 := mul_le_mul_of_nonneg_left (hmean h.lipP z).2 (by linarith : 0 ≤ 1-χ)
    have h2 := mul_le_mul_of_nonneg_left (hAn z) hχ0
    change (1-χ)*‖DP z‖ ≤ (1-χ)*‖z‖ at h1
    linarith
  -- the derivative is close to the combination of both slopes
  have hDM (z : PL.𝔼 n) : ‖D z-M z‖ ≤ 12*θ*‖z‖ := by
    have hz0 := norm_nonneg z
    have hrz : |S.r z| ≤ ‖z‖ := by
      have h1 := abs_real_inner_le_norm S.ν z
      rwa [S.unit,one_mul] at h1
    set z' := S.dctr W z
    have hzz := hz' z
    change ‖z'-z‖ ≤ θ*‖z‖ at hzz
    have hz'n : ‖z'‖ ≤ 2*‖z‖ := by
      have h1 : z' = z+(z'-z) := by abel
      rw [h1]; refine (norm_add_le _ _).trans ?_; nlinarith
    set a := ∫ ω, Kernel.slope P U X μ ω z ∂k.mixLaw S.β with ha
    set a' := ∫ ω, Kernel.slope P U X μ ω z' ∂k.mixLaw S.β with ha'
    set c₁ := ∫ ω, Kernel.slope P U X μ ω ω.1 ∂k.mixLaw S.β
    have e1 : ‖a'-a‖ ≤ θ*‖z‖ := by
      rw [ha,ha',← hRI.mean_sub]
      exact (hRI.mean_norm_le _).trans hzz
    have e2 : ‖a-DP z‖ ≤ 2*(θ*‖z‖) := by
      have h1 : a = (1-S.β) • DP z+S.β • ∫ x, fderiv ℝ U (X+μ • x) z ∂k.law := by
        rw [ha,k.integral_mix S.β_nonneg S.β_le (f := fun ω => Kernel.slope P U X μ ω z)]
        · simp [Kernel.slope,DP]
        · intro b; cases b
          · simpa [Kernel.slope] using (hmean h.lipP z).1
          · simpa [Kernel.slope] using (hmean h.lipU z).1
      have h2 : a-DP z = S.β • ((∫ x, fderiv ℝ U (X+μ • x) z ∂k.law)-DP z) := by rw [h1]; module
      rw [h2,norm_smul,Real.norm_of_nonneg S.β_nonneg]
      have h3 := norm_sub_le (∫ x, fderiv ℝ U (X+μ • x) z ∂k.law) (DP z)
      have h4 := (hmean h.lipU z).2
      have h5 := (hmean h.lipP z).2
      change ‖DP z‖ ≤ ‖z‖ at h5
      have := mul_le_mul hβ (h3.trans (by linarith : _ ≤ 2*‖z‖)) (norm_nonneg _) hθ.le
      linarith
    have e3 : ‖(S.b*S.r z) • c₁‖ ≤ θ*‖z‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos S.b_pos]
      refine (mul_le_of_le_one_right (by have := S.b_pos; positivity) hcr).trans ?_
      exact mul_le_mul hb hrz (abs_nonneg _) hθ.le
    have e4 : ‖a'‖ ≤ 2*‖z‖ := (hRI.mean_norm_le _).trans hz'n
    have e5 : ‖S.ω₀ • (a'+(S.b*S.r z) • c₁)‖ ≤ 3*(θ*‖z‖) := by
      rw [norm_smul,Real.norm_of_nonneg S.ω_nonneg]
      have h1 : ‖a'+(S.b*S.r z) • c₁‖ ≤ 3*‖z‖ := by
        refine (norm_add_le _ _).trans ?_
        nlinarith
      have := mul_le_mul hω h1 (norm_nonneg _) hθ.le
      linarith
    have e6 : ‖G' z'-A z‖ ≤ 3*(θ*‖z‖) := by
      have h1 : G' z'-A z = (G'-A) z'+A (z'-z) := by
        change _ = (G' z'-A z')+A (z'-z)
        rw [map_sub]; abel
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      have h2 := ((G'-A).le_opNorm z').trans (mul_le_mul hG' hz'n (norm_nonneg _) hθ.le)
      linarith [hAn (z'-z)]
    have e7 : ‖S.r z • w‖ ≤ θ*‖z‖ := by
      rw [norm_smul,Real.norm_eq_abs,mul_comm]
      exact mul_le_mul hw hrz (abs_nonneg _) hθ.le
    have h1 : D z-M z = (1-χ) • (((a-DP z)+(a'-a))+(S.b*S.r z) • c₁-S.ω₀ • (a'+(S.b*S.r z) • c₁))+
        χ • (G' z'-A z)+S.r z • w := by
      rw [hD z]
      change ((1-χ) • ((1-S.ω₀) • (a'+(S.b*S.r z) • c₁))+χ • G' z'+S.r z • w)-
        ((1-χ) • DP z+χ • A z) = _
      module
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    have h2 := norm_add_le ((1-χ) • (((a-DP z)+(a'-a))+(S.b*S.r z) • c₁-
      S.ω₀ • (a'+(S.b*S.r z) • c₁))) (χ • (G' z'-A z))
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ 1-χ),
      Real.norm_of_nonneg hχ0] at h2
    have h3 : ‖((a-DP z)+(a'-a))+(S.b*S.r z) • c₁-S.ω₀ • (a'+(S.b*S.r z) • c₁)‖ ≤ 7*(θ*‖z‖) := by
      have q1 := norm_sub_le (((a-DP z)+(a'-a))+(S.b*S.r z) • c₁) (S.ω₀ • (a'+(S.b*S.r z) • c₁))
      have q2 := norm_add_le ((a-DP z)+(a'-a)) ((S.b*S.r z) • c₁)
      have q3 := norm_add_le (a-DP z) (a'-a)
      linarith
    have h4 := (mul_le_of_le_one_left (norm_nonneg
      (((a-DP z)+(a'-a))+(S.b*S.r z) • c₁-S.ω₀ • (a'+(S.b*S.r z) • c₁)))
      (by linarith : 1-χ ≤ 1)).trans h3
    have h5 := (mul_le_of_le_one_left (norm_nonneg (G' z'-A z)) hχ1).trans e6
    have h6 : 0 ≤ θ*‖z‖ := by positivity
    linarith
  have hη : η^2 ≤ 1 := by nlinarith [hT.η_nonneg,hT.η_le]
  constructor
  · intro z
    have hz0 := norm_nonneg z
    have h1 := RandomIsom.norm_combo_sq (DP z) (A z) hχ0 hχ1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hmean h.lipP z).2 2
    change ‖DP z‖^2 ≤ _ at h2
    have h3 : ‖M z‖^2 ≤ (1-χ*g₀)*‖z‖^2 := by
      have e1 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1-χ)
      have e2 := mul_le_mul_of_nonneg_left (hT.short z) hχ0
      change ‖M z‖^2 ≤ _ at h1
      linarith
    have h4 : ‖D z‖ ≤ ‖M z‖+12*θ*‖z‖ := by
      have e1 : D z = M z+(D z-M z) := by abel
      rw [e1]; exact (norm_add_le _ _).trans (add_le_add le_rfl (hDM z))
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    have h6 : ‖M z‖*(12*θ*‖z‖) ≤ ‖z‖*(12*θ*‖z‖) :=
      mul_le_mul_of_nonneg_right (hMn z) (by positivity)
    have h7 : (12*θ*‖z‖)^2 ≤ 12*(θ*‖z‖^2) := by
      have e1 : (12*θ*‖z‖)^2 = (12*θ)*(12*(θ*‖z‖^2)) := by ring
      rw [e1]; exact mul_le_of_le_one_left (by positivity) (by linarith)
    have h8 : 0 ≤ θ*‖z‖^2 := by positivity
    have h9 : 0 ≤ C*(θ*‖z‖^2) := by positivity
    linarith
  · intro F hF I c hI z v hz hv
    have hℓ := norm_nonneg Z.ell
    have hW1 : ‖Z.ell‖*‖W-Z.t₀‖ ≤ 1/2 := by
      have e1 : 0 ≤ ‖Z.ell‖*‖F-Z.z₀‖ := by positivity
      linarith
    obtain ⟨⟨s,hs,hzs⟩,hvV⟩ := near_vector (F := F) hW1 I c hI hz
    rw [← hv] at hvV
    have hz0 := norm_nonneg z
    have hzs' : ‖z-s‖ ≤ θ*‖z‖ := by
      refine hzs.trans (mul_le_mul_of_nonneg_right ?_ hz0)
      have e1 : 0 ≤ ‖Z.ell‖*‖F-Z.z₀‖ := by positivity
      linarith
    have hvV' : ‖v-Z.V z‖ ≤ θ*‖z‖ := hvV.trans (mul_le_mul_of_nonneg_right hF hz0)
    have h1 := hfar hT hθ hθ1 hθ2 hϑ hρ h hdev hμ hX he z s hs hzs'
    have h2 := hT.near hθ.le (by linarith) hs hzs'
    have hs0 : 0 ≤ θ*‖z‖^2 := by positivity
    have h3 := quad_combo (Z.V z) (DP z) (A z) (c := 4*η^2) (K := (4*η^2+(C+20)*θ)*‖z‖^2)
      hχ0 hχ1 (by positivity) (h1.trans (by linarith)) (h2.trans (by
        have : 0 ≤ C*(θ*‖z‖^2) := by positivity
        linarith))
    have h4 := quad_perturb (y := Z.V z) (y' := v) (a := M z) (a' := D z) (t := ‖z‖) (c := 4*η^2)
      (e := 12*θ) hz0 (by positivity) (by linarith) (by positivity) (by linarith)
      (by rw [Z.V.norm_map]) (hMn z) (hvV'.trans (by nlinarith)) (hDM z)
    change ‖Z.V z-M z‖^2+4*η^2*‖M z‖^2 ≤ _ at h3
    linarith

end ContactCenter
end PL
