module

public import StripNear
public import StripStart

@[expose] public section

/-! One strip map near one contact centre: at every admissible point its
derivative is strictly short, satisfies condition (27) with a prescribed constant
and stays close to a fixed isometry. All the constants of §§9–10 are chosen here:
first the constants of the centre, then the threshold `θ₁` of the layer, the size
`θ` of the neighbourhood, and last the accuracy `ε`. -/

noncomputable section
open Set Metric Topology Filter MeasureTheory
open scoped BigOperators RealInnerProductSpace Classical
namespace PL

/-- Combinations of vectors with equal Gram matrices have equal norms. -/
theorem norm_sum_of_rigid {E F J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (I : Finset J) (a : J → E) (b : J → F) (c : J → ℝ)
    (h1 : ∀ i ∈ I, ‖b i‖ = ‖a i‖) (h2 : ∀ i ∈ I, ∀ j ∈ I, ‖b i-b j‖ = ‖a i-a j‖) :
    ‖∑ i ∈ I, c i • b i‖ = ‖∑ i ∈ I, c i • a i‖ := by
  have h3 : ∀ i ∈ I, ∀ j ∈ I, ⟪b i,b j⟫ = ⟪a i,a j⟫ := by
    intro i hi j hj
    have e1 := norm_sub_sq_real (b i) (b j)
    have e2 := norm_sub_sq_real (a i) (a j)
    rw [h2 i hi j hj,h1 i hi,h1 j hj] at e1
    linarith
  have h4 : ‖∑ i ∈ I, c i • b i‖^2 = ‖∑ i ∈ I, c i • a i‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,sum_inner,sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum,inner_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right,h3 i hi j hj]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h4

namespace ContactCenter
variable {n N : ℕ} {ι : Type} [Fintype ι]

/-- What is known about the strip map at one admissible point near the centre. -/
structure PointOut (k : Kernel n) (Z : ContactCenter n N ι) (S : StripStep n)
    (P U G : PL.𝔼 n → PL.𝔼 N) (T m₀ C ε lam ρ₁ ϑ : ℝ) (Jok : (PL.𝔼 n →ₗᵢ[ℝ] PL.𝔼 N) → Prop)
    (W : PL.𝔼 n) : Prop where
  deriv : ∃ D : PL.𝔼 n →L[ℝ] PL.𝔼 N, HasFDerivAt (S.map k P U G) D W ∧
    (∀ z, z ≠ 0 → ‖D z‖ < ‖z‖) ∧
    (∀ (I : Finset ι) (c : ι → ℝ), (∀ i ∈ I, ‖S.map k P U G W-Z.q i‖ = ‖W-Z.p i‖) →
      ∀ z v, z = ∑ i ∈ I, c i • (Z.p i-W) → v = ∑ i ∈ I, c i • (Z.q i-S.map k P U G W) →
        ‖v‖ = ‖z‖ ∧ ‖v-D z‖^2 ≤ T*(‖z‖^2-‖D z‖^2)) ∧
    (S.r W ≤ ε^8 → ∀ (J : Type) (I : Finset J) (p : J → PL.𝔼 n) (q : J → PL.𝔼 N) (c : J → ℝ),
      (∀ i ∈ I, ⟪S.ν,p i⟫ = 0) →
      k.law.real {x | ∃ i ∈ I, Kernel.miss P (p i) (q i) (S.ctr W+(S.b*S.r W) • x) ≠ 0} ≤ m₀ →
      ∀ z v, z = ∑ i ∈ I, c i • (p i-W) → v = ∑ i ∈ I, c i • (q i-S.map k P U G W) →
        ‖v‖ = ‖z‖ → ‖v-D z‖^2 ≤ T*(‖z‖^2-‖D z‖^2)) ∧
    ∀ J₀, Jok J₀ → ∀ z, ‖D z-J₀ z‖ ≤ 2*lam*‖z‖
  act : ∀ i, ‖S.map k P U G W-Z.q i‖ = ‖W-Z.p i‖ → Z.Act i
  r_pos : 0 < S.r W
  rad : S.b*S.r W ≤ ϑ
  ball : closedBall (S.ctr W) (2*(S.b*S.r W)) ⊆ Metric.ball Z.t₀ ρ₁
  strip : ‖G (S.ctr W)-Z.z₀‖ ≤ ϑ
  share : S.r W ≤ ε^8 → ∀ I : Finset ι, (∀ i ∈ I, ‖S.map k P U G W-Z.q i‖ = ‖W-Z.p i‖) →
    k.law.real {x | ∃ i ∈ I, Kernel.miss P (Z.p i) (Z.q i) (S.ctr W+(S.b*S.r W) • x) ≠ 0} ≤ m₀/2
  jump : S.r W ≤ 2*ε^8 → ‖G (S.ctr W)-S.core k P U W‖ ≤ C*ε^13
  gap : S.r W ≤ ε^8 → ε*‖U (S.ctr W)-P (S.ctr W)‖ ≤ C*(S.b*S.r W)
  mean : S.r W ≤ ε^8 → ‖S.map k P U G W-k.avg P (S.ctr W) (S.b*S.r W)‖ ≤ C*(ε*(S.b*S.r W))

variable {Z : ContactCenter n N ι}

/-- The jump between the short map and the mollified part. -/
theorem BlendAt.jump_core {S : StripStep n} {U P G : PL.𝔼 n → PL.𝔼 N} {κ ρ ρ₁ L θ c₀ ε : ℝ}
    {W : PL.𝔼 n} (h : Z.BlendAt S U P G κ ρ ρ₁ L θ c₀ ε W) (k : Kernel n)
    {J : MarkedJoin Z.p Z.q U} (hJ : NearJoin Z θ U P (S.ctr W) J)
    (hadm : ∀ i, Z.Act i → -(2*(S.β*(S.b*S.r W))) ≤
      ‖S.ctr W-Z.p i‖^2-‖S.map k P U G W-Z.q i‖^2) :
    ε*‖U (S.ctr W)-P (S.ctr W)‖ ≤ Z.distK κ L*(S.b*S.r W) ∧
    ε*‖U (S.ctr W)-S.core k P U W‖ ≤ 3*Z.distK κ L*(S.b*S.r W) := by
  have h2 := h.core_near k
  have h3 := k.avg_sub_le h.loc.lipP (S.ctr W) h.μ_pos.le
  have h4 := jump_le h.scale h.loc hJ h.mem
  have h5 := h.cut k hJ hadm
  have hL := h.scale.L_one
  have hμ := h.μ_pos
  have hε := h.ε_pos
  have hε1 := h.ε_le
  have h6 : ε*(1-J.weight none) ≤ Z.cutK κ L*(S.b*S.r W) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (weight_le_one J))) h5
    refine Real.le_sqrt_of_sq_le ?_
    rw [← h.β_eq]; exact S.wt_ge W
  set μ := S.b*S.r W
  set X := S.ctr W
  have h7 : U X-S.core k P U W = (U X-P X)-(k.avg P X μ-P X)-S.β • (U X-P X)-
      (S.core k P U W-(k.avg P X μ+S.β • (U X-P X))) := by abel
  have h8 : ‖U X-S.core k P U W‖ ≤ 2*‖U X-P X‖+4*L*μ := by
    rw [h7]
    have e1 := norm_sub_le ((U X-P X)-(k.avg P X μ-P X)-S.β • (U X-P X))
      (S.core k P U W-(k.avg P X μ+S.β • (U X-P X)))
    have e2 := norm_sub_le ((U X-P X)-(k.avg P X μ-P X)) (S.β • (U X-P X))
    have e3 := norm_sub_le (U X-P X) (k.avg P X μ-P X)
    have e5 : ‖S.β • (U X-P X)‖ ≤ ‖U X-P X‖ := by
      rw [norm_smul,Real.norm_of_nonneg S.β_nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) S.β_le
    have e6 : 3*L*(S.β*μ) ≤ 3*L*μ :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hμ.le S.β_le) (by positivity)
    nlinarith
  have h9 := mul_le_mul_of_nonneg_left h8 hε.le
  have h10 : ε*‖U X-P X‖ ≤ 2*L*(Z.cutK κ L*μ) := by
    have e1 := mul_le_mul_of_nonneg_left h4 hε.le
    have e2 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 2*L)
    linarith
  have h11 : ε*(4*L*μ) ≤ 4*L*μ := mul_le_of_le_one_left (by positivity) hε1
  have h12 : 0 ≤ 2*L*(Z.cutK κ L*μ) := by have := h.scale.cutK_pos; positivity
  have h13 : 0 ≤ L*μ := by positivity
  unfold ContactCenter.distK
  constructor
  · linarith
  · linarith

theorem small_eventually (f : ℝ → ℝ) (hf : Continuous f) (h0 : f 0 = 0) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), f ε < a :=
  ((hf.tendsto 0).eventually_lt_const (by rw [h0]; exact ha)).filter_mono nhdsWithin_le_nhds

theorem exists_small {p : ℝ → Prop} (h : ∀ᶠ ε in 𝓝[>] (0:ℝ), p ε) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → p ε := by
  obtain ⟨u,hu,h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  refine ⟨u/2,half_pos hu,fun ε h2 h3 => h1 ⟨h2,?_⟩⟩
  have : (0:ℝ) < u := hu
  linarith

/-- Real arithmetic of the layer: the constant of the slope estimate. -/
theorem low_const {a ε m m₀ χ θ₁ g₀ T : ℝ} (hε : 512*((a^2+2)*ε) < T/4) (hm : m ≤ m₀)
    (hm₀ : m₀ = T/2048) (hg₀ : 0 < g₀) (hχ : χ ≤ θ₁) (hθ₁ : 512*(θ₁/g₀) < T/4) (hT : 0 < T) :
    512*((a^2+2)*ε+m+χ/g₀) ≤ T := by
  have h1 : χ/g₀ ≤ θ₁/g₀ := div_le_div_of_nonneg_right hχ hg₀.le
  rw [hm₀] at hm
  linarith

/-- Real arithmetic above the layer. -/
theorem high_const {x z d η Cθ χ θ₁ g₀ T : ℝ} (hz : 0 ≤ z) (h1 : d ≤ (1-χ*g₀+Cθ)*z)
    (h2 : x+4*η^2*d ≤ (4*η^2+Cθ)*z) (hχ : θ₁ ≤ χ) (hg₀ : 0 < g₀) (hC1 : Cθ ≤ θ₁*g₀/2)
    (hC2 : 2*Cθ ≤ (T-4*η^2)*(θ₁*g₀)) (hT : 4*η^2 < T) :
    θ₁*g₀/2*z ≤ z-d ∧ x ≤ T*(z-d) := by
  have h3 : θ₁*g₀*z ≤ χ*g₀*z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hχ hg₀.le) hz
  have h4 := mul_le_mul_of_nonneg_right hC1 hz
  have h5 : θ₁*g₀/2*z ≤ z-d := by linarith
  refine ⟨h5,?_⟩
  have h6 := mul_le_mul_of_nonneg_right hC2 hz
  have h7 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ T-4*η^2)
  linarith

set_option maxHeartbeats 4000000 in
/-- The strip map near one contact centre. -/
theorem exists_local_out (k : Kernel n) (hn : 0 < n) (hle : n ≤ N) (Z : ContactCenter n N ι)
    {ν : PL.𝔼 n} (hν : ‖ν‖ = 1) (haxis : ∀ i, ⟪ν,Z.p i⟫ = 0) (ht₀ : ⟪ν,Z.t₀⟫ = 0)
    {G : PL.𝔼 n → PL.𝔼 N} (hG0 : G Z.t₀ = Z.z₀) (hGd : ∀ᶠ y in 𝓝 Z.t₀, DifferentiableAt ℝ G y)
    (hGc : ContinuousAt (fderiv ℝ G) Z.t₀) {η g₀ : ℝ} (hT : Z.Tangent (fderiv ℝ G Z.t₀) η g₀)
    {κ : ℝ} (hκ : 0 < κ) {T lam : ℝ} (hT4 : 4*η^2 < T) (hT1 : T ≤ 1) (hlam : 0 < lam)
    (hlam1 : lam ≤ 1) {ρD : ℝ} (hρD : 0 < ρD) :
    ∃ ρ' > 0, ∃ ρs > 0, ∃ m₀ > 0, ∃ C > 0, ∃ κ₁ ρ₂ ρ₁ L ϑ c₀ : ℝ, Z.Scale κ₁ ρ₂ ρ₁ L ϑ ∧ ρs ≤ ρ₁/4 ∧
      (m₀ ≤ 1/2 ∧ ρ' ≤ ρD ∧ ϑ ≤ ρ') ∧ ∃ ε₀ > 0, ∀ (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1/2), ε ≤ ε₀ →
      ∀ U : PL.𝔼 n → PL.𝔼 N, LipschitzWith 1 U → ∀ m : Z.PieceMap κ ρ' U,
      (∀ y ∈ ball Z.t₀ ρ', ‖U y-G y‖ ≤ ε^20) → ∀ P : PL.𝔼 n → PL.𝔼 N, LipschitzWith 1 P →
      (∀ J : MarkedJoin Z.p Z.q U, P J.point = J.image) →
      Z.StepLocal κ₁ ρ₂ ρ₁ ϑ c₀ U P ∧
      (∀ (a : PL.𝔼 n) (b : PL.𝔼 N), ∃ g > 0, ∀ᵐ Y, Y ∈ ball Z.t₀ ρ₁ →
        Kernel.miss P a b Y = 0 ∨ g ≤ ‖Kernel.miss P a b Y‖) ∧
      ∀ (R : ℝ) (hR : 0 < R) (hR1 : R ≤ 1/2), R ≤ ε^9 → ∀ W ∈ ball Z.t₀ ρs, 17/20*R ≤ ⟪ν,W⟫ →
      Z.AdmAt ((mkStep ν hν ε R hε hε1 hR hR1).map k P U G) W →
      PointOut k Z (mkStep ν hν ε R hε hε1 hR hR1) P U G T m₀ C ε lam ρ₁ ϑ (fun J₀ =>
        m.Controlled J₀ lam ∧ ∀ z, ‖fderiv ℝ G Z.t₀ z-J₀ z‖ ≤ lam*‖z‖) W := by
  set A := fderiv ℝ G Z.t₀ with hAdef
  have hg := hT.g_pos
  have hg1 := hT.g_le
  have hTpos : 0 < T := by nlinarith [sq_nonneg η]
  have hG : HasFDerivAt G A Z.t₀ := hGd.self_of_nhds.hasFDerivAt
  -- the smooth strip is strictly short near the centre
  have hA : ‖A‖ < 1 := by
    have h1 : ‖A‖ ≤ Real.sqrt (1-g₀) := by
      refine A.opNorm_le_bound (Real.sqrt_nonneg _) fun v => ?_
      have h2 := Real.sqrt_le_sqrt (hT.short v)
      rwa [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul (by linarith),Real.sqrt_sq (norm_nonneg _)] at h2
    refine h1.trans_lt ?_
    rw [Real.sqrt_lt' one_pos]; linarith
  let c := (1+‖A‖)/2
  have hc0 : 0 ≤ c := by dsimp only [c]; positivity
  have hc1 : c < 1 := by dsimp only [c]; linarith
  obtain ⟨ρc,hρc,hρcD,hGcb⟩ : ∃ ρc > 0, ρc ≤ ρD ∧ ∀ y ∈ ball Z.t₀ ρc, ‖G y-Z.z₀‖ ≤ c*‖y-Z.t₀‖ := by
    have h1 : 0 < (1-‖A‖)/2 := by linarith
    have h2 := (hasFDerivAt_iff_isLittleO.mp hG).def h1
    obtain ⟨ρc,hρc,h3⟩ := Metric.eventually_nhds_iff_ball.mp h2
    refine ⟨min ρc ρD,lt_min hρc hρD,min_le_right _ _,fun y hy => ?_⟩
    have h4 := h3 y (ball_subset_ball (min_le_left _ _) hy)
    have h5 := A.le_opNorm (y-Z.t₀)
    rw [← hG0]
    have h6 : G y-G Z.t₀ = (G y-G Z.t₀-A (y-Z.t₀))+A (y-Z.t₀) := by abel
    rw [h6]
    refine (norm_add_le _ _).trans ?_
    dsimp only [c]; linarith
  obtain ⟨ρ',hρ',hρ'c,c₀,hc₀,L,θ₀,hθ₀,hstep⟩ := Z.exists_stepLocal hn hle hG0 hA hG hc0 hc1 hρc hGcb hκ
  obtain ⟨Ch,hCh,hhigh⟩ := exists_high_slope (N := N) k g₀ Z
  obtain ⟨ρR,eR,hRad⟩ := Z.exists_radius
  set κ' := κ^2/2 with hκ'
  set d := Z.distK κ' L with hd
  let m₀ := T/2048
  have hm₀ : 0 < m₀ := by dsimp only [m₀]; positivity
  have hΔ : 0 < T-4*η^2 := by linarith
  -- threshold of the layer
  obtain ⟨θ₁,hθ₁,⟨⟨hθ₁a,hθ₁b⟩,hθ₁c⟩,hθ₁d⟩ : ∃ θ₁ : ℝ, 0 < θ₁ ∧ ((512*(θ₁/(g₀/2)) < T/4 ∧
      (2+d)*Real.sqrt (2*θ₁) < 1) ∧ Fintype.card ι*(8*k.radC*L^2/c₀^2*
        Real.sqrt ((2+d)*Real.sqrt (2*θ₁))) < m₀/2) ∧ θ₁ < 1/2 := by
    have h1 := small_eventually (fun x => 512*(x/(g₀/2))) (by fun_prop) (by simp) (by positivity : 0 < T/4)
    have h2 := small_eventually (fun x => (2+d)*Real.sqrt (2*x)) (by fun_prop) (by simp) one_pos
    have h3 := small_eventually (fun x => Fintype.card ι*(8*k.radC*L^2/c₀^2*
      Real.sqrt ((2+d)*Real.sqrt (2*x)))) (by fun_prop) (by simp) (half_pos hm₀)
    have h4 := small_eventually (fun x => x) continuous_id rfl (by norm_num : (0:ℝ) < 1/2)
    obtain ⟨x,h5,h6⟩ := ((((h1.and h2).and h3).and h4).and self_mem_nhdsWithin).exists
    exact ⟨x,h6,h5⟩
  -- size of the neighbourhood
  obtain ⟨θ,hθ,⟨⟨⟨hθa,hθb⟩,hθc⟩,hθd⟩,hθe⟩ : ∃ θ : ℝ, 0 < θ ∧ (((12*θ < g₀ ∧ ‖Z.ell‖*θ < 1/4) ∧
      Ch*θ < θ₁*g₀/2) ∧ 2*(Ch*θ) < (T-4*η^2)*(θ₁*g₀)) ∧ 36*θ < lam := by
    have h1 := small_eventually (fun x => 12*x) (by fun_prop) (by simp) hg
    have h2 := small_eventually (fun x => ‖Z.ell‖*x) (by fun_prop) (by simp) (by norm_num : (0:ℝ) < 1/4)
    have h3 := small_eventually (fun x => Ch*x) (by fun_prop) (by simp) (by positivity : 0 < θ₁*g₀/2)
    have h4 := small_eventually (fun x => 2*(Ch*x)) (by fun_prop) (by simp)
      (by positivity : 0 < (T-4*η^2)*(θ₁*g₀))
    have h5 := small_eventually (fun x => 36*x) (by fun_prop) (by simp) hlam
    obtain ⟨x,h6,h7⟩ := (((((h1.and h2).and h3).and h4).and h5).and self_mem_nhdsWithin).exists
    exact ⟨x,h7,h6⟩
  have hθ1 : θ ≤ 1/12 := by linarith
  obtain ⟨ρd,hρd,hGb⟩ : ∃ ρd > 0, ∀ y ∈ ball Z.t₀ ρd, DifferentiableAt ℝ G y ∧ ‖fderiv ℝ G y-A‖ ≤ θ := by
    have h1 : ∀ᶠ y in 𝓝 Z.t₀, ‖fderiv ℝ G y-A‖ < θ := by
      have h2 := hGc.eventually (ball_mem_nhds _ hθ)
      filter_upwards [h2] with y hy
      rw [hAdef,← dist_eq_norm]; exact hy
    obtain ⟨ρd,hρd,h3⟩ := Metric.eventually_nhds_iff_ball.mp (hGd.and h1)
    exact ⟨ρd,hρd,fun y hy => ⟨(h3 y hy).1,(h3 y hy).2.le⟩⟩
  set ρ'' := min ρ' (min ρd ρc) with hρ''
  have hρ''0 : 0 < ρ'' := lt_min hρ' (lt_min hρd hρc)
  obtain ⟨ϑ,hϑ,⟨⟨⟨⟨hϑa,hϑb⟩,hϑc⟩,hϑd⟩,hϑe⟩,hϑf⟩ : ∃ ϑ : ℝ, 0 < ϑ ∧ ((((ϑ < θ ∧ ϑ < θ₀) ∧ ϑ < ρ'') ∧
      5*ϑ < eR) ∧ d*ϑ < 1/2) ∧ 2*‖Z.ell‖*(6*ϑ) < θ := by
    have h0 {a : ℝ} (ha : 0 < a) : ∀ᶠ x in 𝓝[>] (0:ℝ), x < a :=
      small_eventually (fun x => x) continuous_id rfl ha
    have h4 := small_eventually (fun x => 5*x) (by fun_prop) (by simp) hRad.epos
    have h5 := small_eventually (fun x => d*x) (by fun_prop) (by simp) (by norm_num : (0:ℝ) < 1/2)
    have h6 := small_eventually (fun x => 2*‖Z.ell‖*(6*x)) (by fun_prop) (by simp) hθ
    obtain ⟨x,h7,h8⟩ := ((((((h0 hθ).and (h0 hθ₀)).and (h0 hρ''0)).and h4).and h5).and h6 |>.and
      self_mem_nhdsWithin).exists
    exact ⟨x,h8,h7⟩
  obtain ⟨ρ₁,hρ₁,e₁,he₁,hS,hloc⟩ := hstep ϑ hϑ hϑb.le
  have hd3 : 3 ≤ d := hS.distK_ge
  have hρ₁ϑ := hS.ρ₁_le
  have hϑ16 := hS.θ_le
  have hL := hS.L_one
  set ρs := min (ρ₁/4) ρR with hρs
  have hρs0 : 0 < ρs := lt_min (by positivity) hRad.pos
  have hρs1 : ρs ≤ ρ₁/4 := min_le_left _ _
  have hcut := PL.cutC_ge
  -- the accuracy
  obtain ⟨ε₀,hε₀,hev⟩ := exists_small (p := fun ε => (((((((((ε^20 < e₁ ∧ 4*ε^10 < ρ₁/4) ∧ 2*ε^6 < θ^2) ∧
      ε^2 < θ) ∧ 5*PL.cutC*ε^2 < θ) ∧ 3456*(2*PL.cutC)^2*d^2*ε < g₀/2) ∧ ε^2 < θ₁) ∧
      512*(((11+2*d+6*(2*PL.cutC)*d)^2+2)*ε) < T/4) ∧ ε^2 < 1/8) ∧ 6*(2*PL.cutC)*d*ε^5 < θ) ∧ ε^2*L < 1) (by
    have q1 := small_eventually (fun x => x^20) (by fun_prop) (by simp) he₁
    have q2 := small_eventually (fun x => 4*x^10) (by fun_prop) (by simp) (by positivity : 0 < ρ₁/4)
    have q3 := small_eventually (fun x => 2*x^6) (by fun_prop) (by simp) (by positivity : 0 < θ^2)
    have q4 := small_eventually (fun x => x^2) (by fun_prop) (by simp) hθ
    have q5 := small_eventually (fun x => 5*PL.cutC*x^2) (by fun_prop) (by simp) hθ
    have q6 := small_eventually (fun x => 3456*(2*PL.cutC)^2*d^2*x) (by fun_prop) (by simp) (half_pos hg)
    have q7 := small_eventually (fun x => x^2) (by fun_prop) (by simp) hθ₁
    have q8 := small_eventually (fun x => 512*(((11+2*d+6*(2*PL.cutC)*d)^2+2)*x)) (by fun_prop) (by simp)
      (by positivity : 0 < T/4)
    have q9 := small_eventually (fun x => x^2) (by fun_prop) (by simp) (by norm_num : (0:ℝ) < 1/8)
    have q10 := small_eventually (fun x => 6*(2*PL.cutC)*d*x^5) (by fun_prop) (by simp) hθ
    have q11 := small_eventually (fun x => x^2*L) (by fun_prop) (by simp) one_pos
    exact (((((((((q1.and q2).and q3).and q4).and q5).and q6).and q7).and q8).and q9).and q10).and q11)
  refine ⟨ρ',hρ',ρs,hρs0,m₀,hm₀,6*d+1,by linarith,κ',ρ'',ρ₁,L,ϑ,c₀,hS.shrink hϑc,hρs1,
    ⟨by dsimp only [m₀]; linarith,hρ'c.trans hρcD,hϑc.le.trans (min_le_left _ _)⟩,ε₀,hε₀,?_⟩
  intro ε hε hε1 hεε U hU m hUG P hP hPJ
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v1,v2⟩,v3⟩,v4⟩,v5⟩,v6⟩,v7⟩,v8⟩,v9⟩,v10⟩,v11⟩ := hev ε hε hεε
  obtain ⟨hl₀,hmiss,hslopes⟩ := hloc U hU m (fun y hy => (hUG y hy).trans v1.le) P hP hPJ
  refine ⟨hl₀.shrink (min_le_left _ _),hmiss,?_⟩
  intro R hR hR1 hR9 W hW hRW hadm
  set S := mkStep ν hν ε R hε hε1 hR hR1 with hSdef
  change 17/20*R ≤ S.r W at hRW
  have hr : 0 < S.r W := by linarith
  have hR2 : R ≤ 2*S.r W := by linarith
  have hWn : ‖W-Z.t₀‖ < ρs := by rwa [mem_ball,dist_eq_norm] at hW
  have hrW : S.r W ≤ ‖W-Z.t₀‖ := by
    have h1 := abs_real_inner_le_norm ν (W-Z.t₀)
    rw [hν,one_mul,inner_sub_right,ht₀,sub_zero] at h1
    exact (le_abs_self _).trans h1
  have hb1 : S.b ≤ 1/64 := by
    change ε^6 ≤ _
    calc ε^6 ≤ (1/2:ℝ)^6 := pow_le_pow_left₀ hε.le hε1 6
      _ = 1/64 := by norm_num
  have hb0 := S.b_pos
  have hbr : S.b*S.r W ≤ 1/64*S.r W := mul_le_mul_of_nonneg_right hb1 hr.le
  have hbr0 : 0 < S.b*S.r W := mul_pos hb0 hr
  have hctr := mkStep.ctr_sub (hν := hν) (hε := hε) (hε1 := hε1) (hR := hR) (hR1 := hR1) hr hR2
  change ‖S.ctr W-W‖ ≤ _ at hctr
  have hball : closedBall (S.ctr W) (2*(S.b*S.r W)) ⊆ ball Z.t₀ ρ₁ := by
    intro y hy
    rw [mem_closedBall,dist_eq_norm] at hy
    rw [mem_ball,dist_eq_norm]
    have h1 := norm_sub_le_norm_sub_add_norm_sub y (S.ctr W) Z.t₀
    have h2 := norm_sub_le_norm_sub_add_norm_sub (S.ctr W) W Z.t₀
    linarith
  have hXb : S.ctr W ∈ ball Z.t₀ ρ₁ := hball (mem_closedBall_self (by positivity))
  have hXn : ‖S.ctr W-Z.t₀‖ < ρ₁ := by rwa [mem_ball,dist_eq_norm] at hXb
  have hρ₁'' : ρ₁ ≤ ρ'' := by linarith
  have hXd : S.ctr W ∈ ball Z.t₀ ρd :=
    ball_subset_ball (hρ₁''.trans ((min_le_right _ _).trans (min_le_left _ _))) hXb
  have hXc : S.ctr W ∈ ball Z.t₀ ρc :=
    ball_subset_ball (hρ₁''.trans ((min_le_right _ _).trans (min_le_right _ _))) hXb
  have hXU : ‖U (S.ctr W)-G (S.ctr W)‖ ≤ ε^20 :=
    hUG _ (ball_subset_ball (hρ₁''.trans (min_le_left _ _)) hXb)
  have hχlow {r : ℝ} (h : S.χ r ≠ 0) : ε^8 < r := by
    by_contra hh; exact h (mkStep.χ_low (not_lt.mp hh))
  have hB : Z.BlendAt S U P G κ' ρ'' ρ₁ L ϑ c₀ ε W :=
    { scale := hS.shrink hϑc
      loc := hl₀.shrink (min_le_left _ _)
      ε_pos := hε
      ε_le := by linarith
      β_eq := rfl
      b_eq := rfl
      r_pos := hr
      rad := by linarith
      ball := hball
      ω_small := mkStep.ω_small hR9 hR2
      close := fun h => by
        rw [norm_sub_rev]
        refine hXU.trans ?_
        have h1 := (hχlow h).le
        calc ε^20 ≤ ε^14 := pow_le_pow_of_le_one hε.le (by linarith) (by norm_num)
          _ = ε^6*ε^8 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 hb0.le }
  have hω2 : S.ω₀ ≤ ε^2 := by
    change R^3 ≤ ε^2
    calc R^3 ≤ (ε^9)^3 := pow_le_pow_left₀ hR.le hR9 3
      _ = ε^27 := by ring
      _ ≤ ε^2 := pow_le_pow_of_le_one hε.le (by linarith) (by norm_num)
  have hωL : S.ω₀*L ≤ ϑ := by
    have h1 := hB.ω_small
    have h2 : S.ω₀*L ≤ S.β*(S.b*S.r W)*L := mul_le_mul_of_nonneg_right h1 (by linarith)
    have h3 : S.β*(S.b*S.r W)*L = (ε^2*L)*(S.b*S.r W) := by change ε^2*(S.b*S.r W)*L = _; ring
    have h4 : (ε^2*L)*(S.b*S.r W) ≤ 1*(S.b*S.r W) := mul_le_mul_of_nonneg_right v11.le hbr0.le
    linarith
  have hGX : ‖G (S.ctr W)-Z.z₀‖ ≤ ϑ := by
    refine (hGcb _ hXc).trans ((mul_le_of_le_one_left (norm_nonneg _) hc1.le).trans ?_)
    linarith
  have hFz : ‖S.map k P U G W-Z.z₀‖ ≤ 5*ϑ := hB.map_value k hGX hωL
  have hact (i : ι) (hi : ‖S.map k P U G W-Z.q i‖ = ‖W-Z.p i‖) : Z.Act i := by
    by_contra hn
    refine (hRad.inactive i hn W (ball_subset_ball (min_le_right _ _) hW) _ ?_).ne hi
    have := norm_nonneg (W-Z.t₀); linarith
  -- points of the layer
  have hlow (h : S.r W ≤ 2*ε^8) : Z.LowAt S U P G κ' ρ'' ρ₁ L ϑ c₀ (2*PL.cutC) ε W :=
    { hB with
      small := h
      ε_half := hε1
      σ_eq := mkStep.σ_low h
      σ_deriv := mkStep.σ_deriv_low h
      R_nonneg := hR.le
      R_le := hR2
      χ_deriv := mkStep.χ_deriv_sq _
      D_small := hϑe.le
      axis := haxis }
  have hχr (h : S.χ (S.r W) < 1) : S.r W ≤ 2*ε^8 := by
    by_contra hh
    exact h.ne (mkStep.χ_high (not_le.mp hh).le)
  have hCχ0 : 0 ≤ 2*PL.cutC := by linarith
  have hshare (h : S.χ (S.r W) ≤ θ₁) (I : Finset ι)
      (hI : ∀ i ∈ I, ‖S.map k P U G W-Z.q i‖ = ‖W-Z.p i‖) :
      k.law.real {x | ∃ i ∈ I, Kernel.miss P (Z.p i) (Z.q i) (S.ctr W+(S.b*S.r W) • x) ≠ 0} ≤ m₀/2 := by
    have hlo := hlow (hχr (by linarith))
    have hwt : S.wt W ≤ 2*θ₁ := by
      refine (S.wt_le W).trans ?_
      change ε^2+_ ≤ _
      linarith
    have hs := Real.sqrt_le_sqrt hwt
    have h1 : (2+d)*Real.sqrt (S.wt W) ≤ (2+d)*Real.sqrt (2*θ₁) :=
      mul_le_mul_of_nonneg_left hs (by linarith)
    refine (hlo.old_bad k hc₀ (h1.trans hθ₁b.le) hadm I (fun i hi => hact i (hI i hi)) hI).trans ?_
    refine le_trans ?_ hθ₁c.le
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) ?_
    have := k.radC_pos; positivity
  obtain ⟨J,hJ⟩ := hB.loc.joins _ hB.mem
  obtain ⟨D,hD,hDz⟩ := S.hasFDerivAt_map k hP hU hr (hGb _ hXd).1.hasFDerivAt
  set G' := fderiv ℝ G (S.ctr W) with hG'
  have hG'A : ‖G'-A‖ ≤ θ := (hGb _ hXd).2
  set w := deriv S.χ (S.r W) • (G (S.ctr W)-S.core k P U W) with hw
  have hwn : ‖w‖ ≤ θ := by
    rcases le_or_gt (S.r W) (2*ε^8) with h | h
    · have h1 := (hlow h).weight_term k hadm hCχ0
      have h2 : ‖w‖^2 ≤ (6*(2*PL.cutC)*d*ε^5)^2 :=
        h1.trans (mul_le_of_le_one_right (sq_nonneg _) (S.χ_le _))
      exact (le_of_sq_le_sq h2 (by positivity)).trans v10.le
    · rw [hw,mkStep.χ_deriv_high h.le,zero_smul,norm_zero]; exact hθ.le
  have hdctr (z : PL.𝔼 n) : ‖S.dctr W z-z‖ ≤ θ*‖z‖ :=
    (mkStep.dctr_sub hr hR2 z).trans (mul_le_mul_of_nonneg_right v5.le (norm_nonneg _))
  have hbθ : S.b ≤ θ := by
    change ε^6 ≤ θ
    exact (pow_le_pow_of_le_one hε.le (by linarith) (by norm_num : 2 ≤ 6)).trans v4.le
  have hβθ : S.β ≤ θ := v4.le
  have hωθ : S.ω₀ ≤ θ := hω2.trans v4.le
  -- the slope above the threshold
  have hhi (h : θ₁ < S.χ (S.r W)) :=
    have hr8 : ε^8 < S.r W := hχlow (by linarith)
    hhigh (S := S) (G := G) (e := 2*ε^20) hT hθ hθa.le hθb.le (ρ := ρ'') (ϑ := ϑ) hϑa.le hϑc hB.loc (by
      intro y hy y' hy'
      have hy1 := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy
      have hy1' := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy'
      have h1 : ‖(G y'-A y')-(G y-A y)‖ ≤ θ*‖y'-y‖ := by
        refine (convex_ball Z.t₀ ρd).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (f := fun y => G y-A y) (f' := fun y => fderiv ℝ G y-A) (fun x hx => ?_)
          (fun x hx => (hGb x hx).2) hy1 hy1'
        exact ((hGb x hx).1.hasFDerivAt.sub A.hasFDerivAt).hasFDerivWithinAt
      have h2 := hUG y (ball_subset_ball (min_le_left _ _) hy)
      have h3 := hUG y' (ball_subset_ball (min_le_left _ _) hy')
      have h4 : U y'-U y-A (y'-y) = ((G y'-A y')-(G y-A y))+(U y'-G y')-(U y-G y) := by
        rw [map_sub]; abel
      rw [h4]
      have h5 := norm_sub_le (((G y'-A y')-(G y-A y))+(U y'-G y')) (U y-G y)
      have h6 := norm_add_le ((G y'-A y')-(G y-A y)) (U y'-G y')
      linarith) hr hball (by
      calc 2*ε^20 = 2*ε^6*(ε^6*ε^8) := by ring
        _ ≤ θ^2*(ε^6*S.r W) := by
          refine mul_le_mul v3.le (mul_le_mul_of_nonneg_left hr8.le (by positivity)) (by positivity)
            (by positivity)) hbθ hβθ hωθ hG'A hdctr hwn hDz
  have hG'g (v : PL.𝔼 n) : ‖G' v‖^2 ≤ (1-g₀/2)*‖v‖^2 := by
    have h1 : ‖G' v‖ ≤ ‖A v‖+θ*‖v‖ := by
      have e : G' v = A v+(G'-A) v := by change _ = A v+(G' v-A v); abel
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add le_rfl
        (((G'-A).le_opNorm v).trans (mul_le_mul_of_nonneg_right hG'A (norm_nonneg _))))
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 := hT.short v
    have h4 := hT.norm_le v
    have h5 := norm_nonneg v
    have h6 : ‖A v‖*(θ*‖v‖) ≤ ‖v‖*(θ*‖v‖) := mul_le_mul_of_nonneg_right h4 (by positivity)
    have h7 : (θ*‖v‖)^2 ≤ θ*‖v‖^2 := by
      have : (θ*‖v‖)^2 = θ*(θ*‖v‖^2) := by ring
      rw [this]; exact mul_le_of_le_one_left (by positivity) (by linarith)
    have h8 : 6*θ*‖v‖^2 ≤ g₀/2*‖v‖^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    nlinarith
  have hg2 : 0 < g₀/2 := by linarith
  have hstrict (h : S.χ (S.r W) ≤ θ₁) (z : PL.𝔼 n) : (1/32)*(S.ω₀*‖z‖^2) ≤ ‖z‖^2-‖D z‖^2 :=
    (hlow (hχr (by linarith))).defect k (g₀ := g₀/2) hg2 (by linarith) hCχ0 v6.le (by linarith)
      hadm hG'g hDz z
  have hm₀1 : ε^2+m₀ ≤ 1/4 := by dsimp only [m₀]; linarith
  have hlowslope (h : S.χ (S.r W) ≤ θ₁) {Jt : Type} (I : Finset Jt) (p : Jt → PL.𝔼 n)
      (q : Jt → PL.𝔼 N) (c : Jt → ℝ) (hp : ∀ i ∈ I, ⟪S.ν,p i⟫ = 0)
      (hm : k.law.real {x | ∃ i ∈ I, Kernel.miss P (p i) (q i) (S.ctr W+(S.b*S.r W) • x) ≠ 0} ≤ m₀)
      {z : PL.𝔼 n} {v : PL.𝔼 N} (hz : z = ∑ i ∈ I, c i • (p i-W))
      (hv : v = ∑ i ∈ I, c i • (q i-S.map k P U G W)) (hvz : ‖v‖ = ‖z‖) :
      ‖v-D z‖^2 ≤ T*(‖z‖^2-‖D z‖^2) := by
    have h1 := (hlow (hχr (by linarith))).slope k (g₀ := g₀/2) hg2 (by linarith) hCχ0 v6.le
      (by linarith) hadm hG'g hDz I p q hp hm hm₀1 c hz hv hvz
    refine h1.trans (mul_le_mul_of_nonneg_right (low_const v8 le_rfl rfl hg2 h hθ₁a hTpos) ?_)
    refine le_trans ?_ (hstrict h z)
    have := S.ω_nonneg
    positivity
  refine ⟨⟨D,hD,?_,?_,?_,?_⟩,hact,hr,hB.rad,hball,hGX,fun h => hshare (by rw [mkStep.χ_low h]; exact hθ₁.le),?_,?_,?_⟩
  · -- strict shortness
    intro z hz
    have hz0 : 0 < ‖z‖^2 := by have := norm_pos_iff.mpr hz; positivity
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rcases le_or_gt (S.χ (S.r W)) θ₁ with h | h
    · have h1 := hstrict h z
      have h2 : 0 < S.ω₀*‖z‖^2 := mul_pos (by change 0 < R^3; positivity) hz0
      linarith
    · have h1 := (hhi h).1 z
      have h2 : θ₁*g₀*‖z‖^2 < S.χ (S.r W)*g₀*‖z‖^2 := by gcongr
      have h3 := mul_le_mul_of_nonneg_right hθc.le hz0.le
      have h4 : 0 < θ₁*g₀*‖z‖^2 := by positivity
      linarith
  · -- old marks
    intro I c hI z v hz hv
    have hvz : ‖v‖ = ‖z‖ := by
      rw [hz,hv]
      refine norm_sum_of_rigid I _ _ c (fun i hi => ?_) (fun i hi j hj => ?_)
      · rw [norm_sub_rev,hI i hi,norm_sub_rev]
      · rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
        exact (Z.rigid (hact i (hI i hi)) (hact j (hI j hj))).symm
    refine ⟨hvz,?_⟩
    rcases le_or_gt (S.χ (S.r W)) θ₁ with h | h
    · exact hlowslope h I Z.p Z.q c (fun i _ => haxis i)
        ((hshare h I hI).trans (by linarith)) hz hv hvz
    · have h1 := (hhi h).1 z
      have h2 := (hhi h).2 (F := S.map k P U G W) (by
        have h3 : 2*‖Z.ell‖*(‖W-Z.t₀‖+‖S.map k P U G W-Z.z₀‖) ≤ 2*‖Z.ell‖*(6*ϑ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith) I c (fun i hi => hact i (hI i hi)) hz hv
      exact (high_const (sq_nonneg _) h1 h2 h.le hg hθc.le hθd.le hT4).2
  · -- new marks
    intro h Jt I p q c hp hm z v hz hv hvz
    exact hlowslope (by rw [mkStep.χ_low h]; exact hθ₁.le) I p q c hp hm hz hv hvz
  · -- distance to the isometry
    rintro J₀ ⟨hctl,hAJ⟩ z
    have := k.mixLaw_prob S.β_nonneg S.β_le
    have hsl := hB.slope_ae k (p := fun A => ∀ v, ‖A v-J₀ v‖ ≤ lam*‖v‖) (hslopes J₀ lam hctl).1
      (hslopes J₀ lam hctl).2
    have hz0 := norm_nonneg z
    rw [hDz z]
    refine (RandomIsom.layer_near (hB.randomIsom k) measurable_fst.aestronglyMeasurable
      (BlendAt.ball_ae k S.β) J₀ hlam.le hlam1 (s := 4*θ) (by positivity) (by linarith) hsl ?_ ?_
      hb0.le (by linarith) S.ω_nonneg (by linarith) ?_ (by linarith) (S.χ_nonneg _) (S.χ_le _)).trans ?_
    · exact (hdctr z).trans (mul_le_mul_of_nonneg_right (by linarith) hz0)
    · set z' := S.dctr W z
      have e1 := hdctr z
      have e2 : ‖z'‖ ≤ ‖z‖+θ*‖z‖ := by
        have : z' = z+(z'-z) := by abel
        rw [this]; exact (norm_add_le _ _).trans (by linarith)
      have e3 : ‖(G'-A) z'‖ ≤ θ*(‖z‖+θ*‖z‖) :=
        ((G'-A).le_opNorm z').trans (mul_le_mul hG'A e2 (norm_nonneg _) hθ.le)
      have e4 := (hAJ z').trans (mul_le_mul_of_nonneg_left e2 hlam.le)
      have e5 : ‖J₀ z'-J₀ z‖ ≤ θ*‖z‖ := by rw [← map_sub,J₀.norm_map]; exact e1
      have e6 : G' z'-J₀ z = (G'-A) z'+(A z'-J₀ z')+(J₀ z'-J₀ z) := by
        change _ = (G' z'-A z')+_+_; abel
      rw [e6]
      have e7 := norm_add_le ((G'-A) z'+(A z'-J₀ z')) (J₀ z'-J₀ z)
      have e8 := norm_add_le ((G'-A) z') (A z'-J₀ z')
      have e9 : 0 ≤ θ*‖z‖ := by positivity
      have e10 : θ*(θ*‖z‖) ≤ θ*‖z‖ := mul_le_of_le_one_left e9 (by linarith)
      have e11 : lam*(θ*‖z‖) ≤ θ*‖z‖ := mul_le_of_le_one_left e9 hlam1
      linarith
    · have h1 := abs_real_inner_le_norm S.ν z
      rwa [S.unit,one_mul] at h1
    · exact mul_le_mul_of_nonneg_right (by linarith) hz0
  · -- the jump
    intro h
    have hlo := hlow h
    have h1 := (hB.jump_core k hJ (hlo.adm_ctr k hadm)).2
    have h2 : S.b*S.r W ≤ 2*ε^14 := by
      change ε^6*S.r W ≤ _
      calc ε^6*S.r W ≤ ε^6*(2*ε^8) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring
    have h3 : ‖U (S.ctr W)-S.core k P U W‖ ≤ 6*d*ε^13 := by
      refine le_of_mul_le_mul_left ?_ hε
      calc _ ≤ _ := h1
        _ ≤ 3*d*(2*ε^14) := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = _ := by ring
    have h4 := norm_sub_le_norm_sub_add_norm_sub (G (S.ctr W)) (U (S.ctr W)) (S.core k P U W)
    rw [norm_sub_rev (G (S.ctr W)) (U (S.ctr W))] at h4
    have h5 : ε^20 ≤ ε^13 := pow_le_pow_of_le_one hε.le (by linarith) (by norm_num)
    linarith
  · intro h
    have hε8 : 0 < ε^8 := by positivity
    have h1 := (hB.jump_core k hJ ((hlow (by linarith)).adm_ctr k hadm)).1
    refine h1.trans (mul_le_mul_of_nonneg_right (by linarith) hbr0.le)
  · intro h
    have hε8 : 0 < ε^8 := by positivity
    have h1 := (hlow (by linarith)).dist k hadm
    have h2 : S.wt W = ε^2 := by
      unfold StripStep.wt; rw [mkStep.χ_low h]; change (1-0)*ε^2+0 = _; ring
    rw [h2,Real.sqrt_sq hε.le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end ContactCenter
end PL
