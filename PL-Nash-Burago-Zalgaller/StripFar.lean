module

public import StripSlope

@[expose] public section

/-! Slopes of the joined map over finite steps (§10). Near `t₀` the increments
of the joined map satisfy the contact condition of the short map up to a small
relative error. This is used where the short map has a large weight. -/

noncomputable section
open Set Metric Topology Filter MeasureTheory
open scoped BigOperators RealInnerProductSpace Classical
namespace PL

/-- Tangent-plane form of the convexity of a positive quadratic function. -/
theorem quad_mean {Ω F : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {f : Ω → F}
    (hf : Integrable f ℙ) (a : F) {c K : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ ω ∂ℙ, ‖a-f ω‖^2+c*‖f ω‖^2 ≤ K) :
    ‖a-∫ ω, f ω ∂ℙ‖^2+c*‖∫ ω, f ω ∂ℙ‖^2 ≤ K := by
  set m := ∫ ω, f ω ∂ℙ with hm
  let g := (1+c) • m-a
  have hi : Integrable (fun ω => ⟪g,f ω⟫) ℙ := Integrable.const_inner (𝕜 := ℝ) g hf
  have h1 : ∫ ω, (‖a-m‖^2+c*‖m‖^2-2*⟪g,m⟫+2*⟪g,f ω⟫) ∂ℙ = ‖a-m‖^2+c*‖m‖^2 := by
    rw [integral_add (integrable_const _) (hi.const_mul 2),integral_const_mul,
      integral_inner (𝕜 := ℝ) hf g]
    simp [← hm]
  rw [← h1]
  have h2 : ∫ _ω, K ∂ℙ = K := by simp
  rw [← h2]
  refine integral_mono_ae ((integrable_const _).add (hi.const_mul 2)) (integrable_const _) ?_
  filter_upwards [h] with ω hω
  refine le_trans ?_ hω
  have h3 : ‖a-f ω‖^2+c*‖f ω‖^2-(‖a-m‖^2+c*‖m‖^2-2*⟪g,m⟫+2*⟪g,f ω⟫) = (1+c)*‖f ω-m‖^2 := by
    simp only [g,norm_sub_sq_real,inner_sub_left,inner_smul_left,conj_trivial,
      real_inner_self_eq_norm_sq,real_inner_comm (f ω) m]
    ring
  have h4 : 0 ≤ (1+c)*‖f ω-m‖^2 := by positivity
  change ‖a-m‖^2+c*‖m‖^2-2*⟪g,m⟫+2*⟪g,f ω⟫ ≤ _
  linarith

namespace ContactCenter
variable {n N : ℕ} {ι : Type} [Fintype ι]

/-- The tangent map of the short strip at the contact centre. -/
structure Tangent (Z : ContactCenter n N ι) (A : PL.𝔼 n →L[ℝ] PL.𝔼 N) (η g₀ : ℝ) : Prop where
  η_nonneg : 0 ≤ η
  η_le : η ≤ 1
  g_pos : 0 < g₀
  g_le : g₀ ≤ 1
  short : ∀ v, ‖A v‖^2 ≤ (1-g₀)*‖v‖^2
  slope : ∀ s ∈ Z.span, ‖Z.V s-A s‖^2 ≤ η^2*(‖s‖^2-‖A s‖^2)

/-- The constant of the finite-step estimate. -/
def farK (Z : ContactCenter n N ι) (g₀ : ℝ) : ℝ := 2*(‖Z.ell‖+1)*(1+4/g₀)

variable {Z : ContactCenter n N ι} {A : PL.𝔼 n →L[ℝ] PL.𝔼 N} {η g₀ θ e : ℝ}
  {U P : PL.𝔼 n → PL.𝔼 N}

theorem Tangent.norm_le (hT : Z.Tangent A η g₀) (v : PL.𝔼 n) : ‖A v‖ ≤ ‖v‖ := by
  refine le_of_sq_le_sq ((hT.short v).trans ?_) (norm_nonneg _)
  nlinarith [sq_nonneg ‖v‖,hT.g_pos]

theorem quad_diff (hA : ∀ v, ‖A v‖ ≤ ‖v‖) (s u : PL.𝔼 n) :
    ‖s‖^2-‖A s‖^2 ≤ ‖u‖^2-‖A u‖^2+2*‖u-s‖*(‖s‖+‖u‖) := by
  have h1 : ‖s‖-‖u‖ ≤ ‖u-s‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
  have h2 : ‖A u‖-‖A s‖ ≤ ‖u-s‖ := by
    have := norm_sub_norm_le (A u) (A s)
    rw [← map_sub] at this; exact this.trans (hA _)
  have h3 : ‖s‖^2-‖u‖^2 ≤ ‖u-s‖*(‖s‖+‖u‖) := by
    nlinarith [norm_nonneg s,norm_nonneg u]
  have h4 : ‖A u‖^2-‖A s‖^2 ≤ ‖u-s‖*(‖s‖+‖u‖) := by
    have h5 : ‖A u‖^2-‖A s‖^2 = (‖A u‖-‖A s‖)*(‖A u‖+‖A s‖) := by ring
    rw [h5]
    calc _ ≤ ‖u-s‖*(‖A u‖+‖A s‖) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hA u,hA s]) (norm_nonneg _)
  linarith

theorem NearJoin.mono {ϑ : ℝ} {X : PL.𝔼 n} {J : MarkedJoin Z.p Z.q U} (hJ : NearJoin Z ϑ U P X J)
    (h : ϑ ≤ θ) : NearJoin Z θ U P X J :=
  ⟨hJ.point,hJ.image,hJ.act,hJ.near.trans h,hJ.value.trans h,hJ.half⟩

/-- The value of a near join seen from the contact centre. -/
theorem NearJoin.offset {X : PL.𝔼 n} {J : MarkedJoin Z.p Z.q U} (hJ : NearJoin Z θ U P X J) :
    Z.V (X-Z.t₀)-(P X-Z.z₀) = J.weight none • (Z.V (J.y-Z.t₀)-(U J.y-Z.z₀)) := by
  rw [← hJ.image,J.image_sub,← hJ.point,J.point_sub,map_add,map_smul,map_sum]
  have h1 : ∑ i, Z.V (J.weight (some i) • (Z.p i-Z.t₀)) = ∑ i, J.weight (some i) • (Z.q i-Z.z₀) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    rcases (J.nonneg (some i)).eq_or_lt with h | h
    · rw [← h,zero_smul,zero_smul]
    · rw [Z.V_eq i (hJ.act i h)]
  rw [h1,add_sub_add_right_eq_sub,← smul_sub]

theorem NearJoin.mass {X : PL.𝔼 n} {J : MarkedJoin Z.p Z.q U} (hJ : NearJoin Z θ U P X J) :
    J.weight none*(1-Z.ell (J.y-Z.t₀)) = 1-Z.ell (X-Z.t₀) := by
  have h1 : Z.ell (X-Z.t₀) = J.weight none*Z.ell (J.y-Z.t₀)+(1-J.weight none) := by
    rw [← hJ.point,J.point_sub,map_add,map_smul,map_sum,smul_eq_mul,← J.sum_some]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul]
    rcases (J.nonneg (some i)).eq_or_lt with h | h
    · rw [← h,zero_mul]
    · rw [Z.ell_eq i (hJ.act i h),mul_one]
  rw [h1]; ring

theorem NearJoin.step {X X' : PL.𝔼 n} {J J' : MarkedJoin Z.p Z.q U} (hJ : NearJoin Z θ U P X J)
    (hJ' : NearJoin Z θ U P X' J') : ∃ s ∈ Z.span, X'-X =
      J'.weight none • (J'.y-J.y)+(J'.weight none-J.weight none) • (J.y-Z.t₀)+s := by
  refine ⟨∑ i, (J'.weight (some i)-J.weight (some i)) • (Z.p i-Z.t₀),
    Submodule.sum_mem _ fun i _ => ?_,?_⟩
  · by_cases h : Z.Act i
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,h,rfl⟩)
    · have h1 : J.weight (some i) = 0 :=
        le_antisymm (not_lt.mp fun h' => h (hJ.act i h')) (J.nonneg _)
      have h2 : J'.weight (some i) = 0 :=
        le_antisymm (not_lt.mp fun h' => h (hJ'.act i h')) (J'.nonneg _)
      rw [h1,h2,sub_zero,zero_smul]; exact Submodule.zero_mem _
  · have h1 : X'-X = (X'-Z.t₀)-(X-Z.t₀) := by abel
    rw [h1,← hJ.point,← hJ'.point,J.point_sub,J'.point_sub]
    simp only [sub_smul,Finset.sum_sub_distrib]
    module

theorem weight_le_one (J : MarkedJoin Z.p Z.q U) : J.weight none ≤ 1 := by
  have h1 := J.sum_some
  have h2 : 0 ≤ ∑ i, J.weight (some i) := Finset.sum_nonneg fun i _ => J.nonneg _
  linarith

/-- The deficit of the increment controls the deficit of the exterior increment. -/
theorem NearJoin.defect {X X' : PL.𝔼 n} {J J' : MarkedJoin Z.p Z.q U} (hJ : NearJoin Z θ U P X J)
    (hJ' : NearJoin Z θ U P X' J') : J'.weight none*(J.weight none*
      (‖J'.y-J.y‖^2-‖U J'.y-U J.y‖^2)) ≤ ‖X'-X‖^2-‖P X'-P X‖^2 := by
  have h1 := J'.exterior_bound X (P X) (fun i => by
    rw [← hJ.image]; conv_rhs => rw [← hJ.point]
    exact J.short_mark Z.short i)
  rw [hJ'.point,hJ'.image] at h1
  have h2 := J.exterior_bound J'.y (U J'.y) J'.admissible
  rw [hJ.point,hJ.image,norm_sub_rev J.y,norm_sub_rev (U J.y),norm_sub_rev X,
    norm_sub_rev (P X)] at h2
  exact (mul_le_mul_of_nonneg_left h2 (J'.nonneg none)).trans h1

set_option maxHeartbeats 2000000 in
/-- The finite-step contact condition. -/
theorem far_step (hT : Z.Tangent A η g₀) (hθ0 : 0 ≤ θ) (hθ1 : 12*θ ≤ g₀) (hθ2 : ‖Z.ell‖*θ ≤ 1/4)
    (hU : LipschitzWith 1 U) {X X' : PL.𝔼 n} {J J' : MarkedJoin Z.p Z.q U}
    (hJ : NearJoin Z θ U P X J) (hJ' : NearJoin Z θ U P X' J')
    (hdev : ‖U J'.y-U J.y-A (J'.y-J.y)‖ ≤ θ*‖J'.y-J.y‖+e) (he : e ≤ θ*‖X'-X‖)
    {s : PL.𝔼 n} (hs : s ∈ Z.span) (hm : ‖X'-X-s‖ ≤ θ*‖X'-X‖) :
    ‖Z.V (X'-X)-(P X'-P X)‖^2 ≤ 4*η^2*(‖X'-X‖^2-‖P X'-P X‖^2)+
      166*Z.farK g₀^2*θ*‖X'-X‖^2 := by
  have hg := hT.g_pos
  have hg1 := hT.g_le
  have hθ12 : θ ≤ 1/12 := by linarith
  set h := ‖X'-X‖ with hh
  have hh0 : 0 ≤ h := norm_nonneg _
  set y := J.y
  set y' := J'.y
  set a := ‖y'-y‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg _
  set ρ := J.weight none
  set ρ' := J'.weight none
  have hρ1 : 1/2 ≤ ρ := hJ.half
  have hρ'1 : 1/2 ≤ ρ' := hJ'.half
  have hρ'2 : ρ' ≤ 1 := weight_le_one J'
  have hAn := hT.norm_le
  set dU := a^2-‖U y'-U y‖^2 with hdU
  have hdU0 : 0 ≤ dU := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (lip_norm hU _ _) 2)
  set dX := h^2-‖P X'-P X‖^2 with hdX
  have hdef : ρ'*(ρ*dU) ≤ dX := hJ.defect hJ'
  have hdX1 : dX ≤ h^2 := by have := sq_nonneg ‖P X'-P X‖; linarith
  have h2dU : ρ'*dU ≤ 2*dX := by
    have h1 : ρ'*dU ≤ 2*(ρ'*(ρ*dU)) := by
      have h2 : dU ≤ 2*(ρ*dU) := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ ρ')
      linarith
    linarith
  have h4dU : dU ≤ 4*h^2 := by
    have h1 : dU ≤ 2*(ρ'*dU) := by nlinarith
    linarith
  -- comparison with the tangent map
  have hQ : a^2-‖A (y'-y)‖^2 ≤ dU+3*θ*(a+h)^2 := by
    have h1 : ‖U y'-U y‖ ≤ ‖A (y'-y)‖+θ*(a+h) := by
      have h2 := norm_sub_norm_le (U y'-U y) (A (y'-y))
      linarith
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : ‖A (y'-y)‖ ≤ a := hAn _
    have h4 : ‖A (y'-y)‖*(θ*(a+h)) ≤ (a+h)*(θ*(a+h)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h5 : (θ*(a+h))^2 ≤ θ*(a+h)^2 := by
      have h6 : 0 ≤ θ*(a+h)^2 := by positivity
      have h7 : (θ*(a+h))^2 = θ*(θ*(a+h)^2) := by ring
      rw [h7]; nlinarith
    linarith
  have ha1 : a ≤ 4/g₀*h := by
    have h1 := hT.short (y'-y)
    have h2 : (a+h)^2 ≤ 2*a^2+2*h^2 := by nlinarith [sq_nonneg (a-h)]
    have h3 : 3*θ*(a+h)^2 ≤ 3*θ*(2*a^2+2*h^2) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : g₀*a^2 ≤ 9*h^2 := by
      have h5 : 12*θ*a^2 ≤ g₀*a^2 := mul_le_mul_of_nonneg_right hθ1 (sq_nonneg _)
      have h6 : 12*θ*h^2 ≤ 1*h^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      linarith
    refine le_of_sq_le_sq ?_ (by positivity)
    have h5 : (4/g₀*h)^2 = 16*h^2/g₀^2 := by ring
    rw [h5,le_div_iff₀ (by positivity)]
    have h6 := mul_le_mul_of_nonneg_left h4 hg.le
    have h7 : g₀*(9*h^2) ≤ 9*h^2 := mul_le_of_le_one_left (by positivity) hg1
    nlinarith [sq_nonneg h]
  set Λ := ‖Z.ell‖ with hΛ
  have hΛ0 : 0 ≤ Λ := norm_nonneg _
  have h4g : 4 ≤ 4/g₀ := by rw [le_div_iff₀ hg]; linarith
  set K := Z.farK g₀ with hK
  have hKdef : K = 2*(Λ+1)*(1+4/g₀) := rfl
  have hKg : 1+4/g₀ ≤ K := by rw [hKdef]; nlinarith
  have hK5 : 5 ≤ K := by linarith
  have haK : a+h ≤ K*h := by nlinarith
  have haK' : a ≤ K*h := by linarith
  -- the exterior masses
  have hΔρ : |ρ'-ρ| ≤ K*h := by
    have h1 := hJ.mass
    have h2 := hJ'.mass
    have h3 : (ρ'-ρ)*(1-Z.ell (y-Z.t₀)) = ρ'*Z.ell (y'-y)-Z.ell (X'-X) := by
      have h4 : Z.ell (y'-y) = Z.ell (y'-Z.t₀)-Z.ell (y-Z.t₀) := by rw [← map_sub]; congr 1; abel
      have h5 : Z.ell (X'-X) = Z.ell (X'-Z.t₀)-Z.ell (X-Z.t₀) := by rw [← map_sub]; congr 1; abel
      rw [h4,h5]; linarith
    have h4 : |Z.ell (y-Z.t₀)| ≤ 1/4 := by
      have := Z.ell.le_opNorm (y-Z.t₀)
      rw [Real.norm_eq_abs] at this
      exact this.trans ((mul_le_mul_of_nonneg_left hJ.near hΛ0).trans hθ2)
    have h5 : 3/4 ≤ 1-Z.ell (y-Z.t₀) := by have := (abs_le.mp h4).2; linarith
    have h6 : |ρ'-ρ| * (1-Z.ell (y-Z.t₀)) ≤ Λ*(a+h) := by
      have h7 : |ρ'-ρ| * (1-Z.ell (y-Z.t₀)) = |(ρ'-ρ)*(1-Z.ell (y-Z.t₀))| := by
        rw [abs_mul,abs_of_pos (by linarith : 0 < 1-Z.ell (y-Z.t₀))]
      rw [h7,h3]
      refine (abs_sub _ _).trans ?_
      have h8 := Z.ell.le_opNorm (y'-y)
      have h9 := Z.ell.le_opNorm (X'-X)
      rw [Real.norm_eq_abs] at h8 h9
      rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ ρ')]
      have h10 : ρ'*|Z.ell (y'-y)| ≤ |Z.ell (y'-y)| := mul_le_of_le_one_left (abs_nonneg _) hρ'2
      change |Z.ell (y'-y)| ≤ Λ*a at h8
      change |Z.ell (X'-X)| ≤ Λ*h at h9
      linarith
    have h7 : |ρ'-ρ| * (3/4) ≤ Λ*(a+h) :=
      (mul_le_mul_of_nonneg_left h5 (abs_nonneg _)).trans h6
    have h8 : Λ*(a+h) ≤ Λ*((1+4/g₀)*h) := mul_le_mul_of_nonneg_left (by linarith) hΛ0
    have h9 : K*h = 2*Λ*((1+4/g₀)*h)+2*((1+4/g₀)*h) := by rw [hKdef]; ring
    have h10 : 0 ≤ (1+4/g₀)*h := by positivity
    have h11 : 0 ≤ Λ*((1+4/g₀)*h) := by positivity
    linarith
  -- the exterior step near the span
  obtain ⟨s₁,hs₁,hstep⟩ := hJ.step hJ'
  set s₂ := s-s₁
  have hs₂ : s₂ ∈ Z.span := Z.span.sub_mem hs hs₁
  set m := ρ' • (y'-y)-s₂
  have hmb : ‖m‖ ≤ 2*K*(θ*h) := by
    have h1 : m = (X'-X-s)-(ρ'-ρ) • (y-Z.t₀) := by
      simp only [m,s₂]; rw [hstep]; abel
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    have h2 : |ρ'-ρ| * ‖y-Z.t₀‖ ≤ K*h*θ := mul_le_mul hΔρ hJ.near (norm_nonneg _) (by positivity)
    have h3 : 0 ≤ θ*h := by positivity
    nlinarith
  have hE : Z.V (X'-X)-(P X'-P X) = (Z.V s₂-A s₂)+((Z.V m-A m)+
      ((ρ'-ρ) • (Z.V (y-Z.t₀)-(U y-Z.z₀))-ρ' • (U y'-U y-A (y'-y)))) := by
    have h1 := hJ.offset
    have h2 := hJ'.offset
    have h3 : Z.V (X'-X)-(P X'-P X) = (Z.V (X'-Z.t₀)-(P X'-Z.z₀))-(Z.V (X-Z.t₀)-(P X-Z.z₀)) := by
      rw [show X'-X = (X'-Z.t₀)-(X-Z.t₀) by abel,map_sub]; abel
    have h4 : Z.V (y'-Z.t₀) = Z.V (y-Z.t₀)+Z.V (y'-y) := by rw [← map_add]; congr 1; abel
    have h5 : Z.V s₂+Z.V m = ρ' • Z.V (y'-y) := by rw [← map_add,← map_smul]; congr 1; simp only [m]; abel
    have h6 : A s₂+A m = ρ' • A (y'-y) := by rw [← map_add,← map_smul]; congr 1; simp only [m]; abel
    have h7 : (Z.V s₂-A s₂)+((Z.V m-A m)+
        ((ρ'-ρ) • (Z.V (y-Z.t₀)-(U y-Z.z₀))-ρ' • (U y'-U y-A (y'-y)))) =
        (Z.V s₂+Z.V m)-(A s₂+A m)+
        ((ρ'-ρ) • (Z.V (y-Z.t₀)-(U y-Z.z₀))-ρ' • (U y'-U y-A (y'-y))) := by abel
    rw [h3,h1,h2,h7,h5,h6]
    change ρ' • (Z.V (y'-Z.t₀)-(U y'-Z.z₀))-ρ • (Z.V (y-Z.t₀)-(U y-Z.z₀)) = _
    rw [h4]; module
  have hθh : 0 ≤ θ*h := by positivity
  have herr : ‖(Z.V m-A m)+((ρ'-ρ) • (Z.V (y-Z.t₀)-(U y-Z.z₀))-ρ' • (U y'-U y-A (y'-y)))‖ ≤
      8*K*(θ*h) := by
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖Z.V m-A m‖ ≤ 2*(2*K*(θ*h)) := by
      refine (norm_sub_le _ _).trans ?_
      rw [Z.V.norm_map]; linarith [hAn m]
    have h2 : ‖(ρ'-ρ) • (Z.V (y-Z.t₀)-(U y-Z.z₀))‖ ≤ K*h*(2*θ) := by
      rw [norm_smul,Real.norm_eq_abs]
      refine mul_le_mul hΔρ ?_ (norm_nonneg _) (by positivity)
      refine (norm_sub_le _ _).trans ?_
      rw [Z.V.norm_map]; linarith [hJ.near,hJ.value]
    have h3 : ‖ρ' • (U y'-U y-A (y'-y))‖ ≤ θ*(K*h) := by
      rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ ρ')]
      refine (mul_le_of_le_one_left (norm_nonneg _) hρ'2).trans (hdev.trans ?_)
      have := mul_le_mul_of_nonneg_left haK hθ0
      change θ*a+e ≤ _
      linarith
    have h4 := norm_sub_le ((ρ'-ρ) • (Z.V (y-Z.t₀)-(U y-Z.z₀))) (ρ' • (U y'-U y-A (y'-y)))
    have h5 : 0 ≤ K*(θ*h) := by positivity
    linarith
  -- the main term
  have hmain : ‖Z.V s₂-A s₂‖^2 ≤ η^2*(2*dX+19*K^2*(θ*h^2)) := by
    refine (hT.slope s₂ hs₂).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    have h1 := quad_diff hAn s₂ (ρ' • (y'-y))
    have h2 : ‖ρ' • (y'-y)‖ = ρ'*a := by rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ ρ')]
    have h3 : ‖ρ' • (y'-y)‖ ≤ K*h := by
      rw [h2]; exact (mul_le_of_le_one_left ha0 hρ'2).trans haK'
    have h4 : ‖s₂‖ ≤ 3*K*h := by
      have h5 : s₂ = ρ' • (y'-y)-m := by simp only [m]; abel
      rw [h5]
      refine (norm_sub_le _ _).trans ?_
      have h6 : 2*K*(θ*h) ≤ 2*K*h := by
        have h7 : θ*h ≤ 1*h := mul_le_mul_of_nonneg_right (by linarith) hh0
        have := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 2*K)
        linarith
      linarith
    have h5 : ‖ρ' • (y'-y)‖^2-‖A (ρ' • (y'-y))‖^2 = ρ'^2*(a^2-‖A (y'-y)‖^2) := by
      rw [map_smul,norm_smul,norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ ρ')]; ring
    have h6 : ρ'^2*(a^2-‖A (y'-y)‖^2) ≤ 2*dX+3*(K^2*(θ*h^2)) := by
      have h7 : 3*θ*(a+h)^2 ≤ 3*(K^2*(θ*h^2)) := by
        have h8 := pow_le_pow_left₀ (by positivity) haK 2
        have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 3*θ)
        have h10 : 3*θ*(K*h)^2 = 3*(K^2*(θ*h^2)) := by ring
        linarith
      have h8 : ρ'^2*(a^2-‖A (y'-y)‖^2) ≤ ρ'^2*(dU+3*(K^2*(θ*h^2))) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      have h9 : ρ'^2 ≤ ρ' := by nlinarith
      have h10 : 0 ≤ dU+3*(K^2*(θ*h^2)) := by positivity
      have h11 := mul_le_mul_of_nonneg_right h9 h10
      have h12 : 0 ≤ 3*(K^2*(θ*h^2)) := by positivity
      have h13 := mul_le_mul_of_nonneg_right hρ'2 h12
      linarith
    have h7 : 2*‖ρ' • (y'-y)-s₂‖*(‖s₂‖+‖ρ' • (y'-y)‖) ≤ 2*(2*K*(θ*h))*(4*K*h) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmb (by norm_num)) (by linarith) (by positivity)
        (by positivity)
    have h8 : 2*(2*K*(θ*h))*(4*K*h) = 16*(K^2*(θ*h^2)) := by ring
    rw [h5] at h1
    linarith
  rw [hE]
  set u := Z.V s₂-A s₂
  set v := (Z.V m-A m)+((ρ'-ρ) • (Z.V (y-Z.t₀)-(U y-Z.z₀))-ρ' • (U y'-U y-A (y'-y)))
  have h1 : ‖u+v‖^2 ≤ 2*‖u‖^2+2*‖v‖^2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
    nlinarith [sq_nonneg (‖u‖-‖v‖)]
  have h2 : ‖v‖^2 ≤ 64*(K^2*(θ*h^2)) := by
    have h3 := pow_le_pow_left₀ (norm_nonneg _) herr 2
    have h4 : (8*K*(θ*h))^2 = θ*(64*(K^2*(θ*h^2))) := by ring
    have h5 : θ*(64*(K^2*(θ*h^2))) ≤ 1*(64*(K^2*(θ*h^2))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hη : η^2 ≤ 1 := by nlinarith [hT.η_nonneg,hT.η_le]
  have h3 : η^2*(19*K^2*(θ*h^2)) ≤ 1*(19*K^2*(θ*h^2)) :=
    mul_le_mul_of_nonneg_right hη (by positivity)
  have h4 : 166*K^2*θ*h^2 = 166*(K^2*(θ*h^2)) := by ring
  rw [h4]
  linarith

section Mean
variable {κ ρ ρ₁ L c₀ : ℝ} (k : Kernel n)

/-- Slope of the average of the joined map, in directions near the span of
the contact vectors. -/
theorem exists_far_slope (g₀ : ℝ) : ∃ C > 0, ∀ {A : PL.𝔼 n →L[ℝ] PL.𝔼 N} {η θ e : ℝ}
    {U P : PL.𝔼 n → PL.𝔼 N} {κ ρ₁ c₀ : ℝ},
    Z.Tangent A η g₀ → 0 < θ → 12*θ ≤ g₀ → ‖Z.ell‖*θ ≤ 1/4 → ∀ {ρ ϑ : ℝ}, ϑ ≤ θ → ϑ < ρ → Z.StepLocal κ ρ ρ₁ ϑ c₀ U P →
    (∀ y ∈ ball Z.t₀ ρ, ∀ y' ∈ ball Z.t₀ ρ, ‖U y'-U y-A (y'-y)‖ ≤ θ*‖y'-y‖+e) →
    ∀ {X : PL.𝔼 n} {μ : ℝ}, 0 < μ → closedBall X (2*μ) ⊆ ball Z.t₀ ρ₁ → e ≤ θ^2*μ →
    ∀ (z s : PL.𝔼 n), s ∈ Z.span → ‖z-s‖ ≤ θ*‖z‖ →
      ‖Z.V z-∫ x, fderiv ℝ P (X+μ • x) z ∂k.law‖^2+
        4*η^2*‖∫ x, fderiv ℝ P (X+μ • x) z ∂k.law‖^2 ≤ (4*η^2+C*θ)*‖z‖^2 := by
  obtain ⟨C₂,hC₂,h2nd⟩ := k.exists_second (N := N)
  refine ⟨166*Z.farK g₀^2+20*C₂,by positivity,?_⟩
  intro A η θ e U P κ ρ₁ c₀ hT hθ hθ1 hθ2 ρ ϑ hϑ hρ h hdev X μ hμ hX he z s hs hzs
  have hθ12 : θ ≤ 1/12 := by linarith [hT.g_le]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  -- step of length `θ μ`
  let t := θ*μ/‖z‖
  have ht : 0 < t := by positivity
  have htz : ‖t • z‖ = θ*μ := by
    rw [norm_smul,Real.norm_of_nonneg ht.le]; simp only [t]; field_simp
  let f (x : PL.𝔼 n) : PL.𝔼 N := P (X+t • z+μ • x)-P (X+μ • x)
  have hf : Integrable f k.law := (k.integrable_avg h.lipP _ μ).sub (k.integrable_avg h.lipP X μ)
  have hfe : ∫ x, f x ∂k.law = k.avg P (X+t • z) μ-k.avg P X μ :=
    integral_sub (k.integrable_avg h.lipP _ μ) (k.integrable_avg h.lipP X μ)
  have hpt : ∀ᵐ x ∂k.law, ‖Z.V (t • z)-f x‖^2+4*η^2*‖f x‖^2 ≤
      (4*η^2+166*Z.farK g₀^2*θ)*(θ*μ)^2 := by
    filter_upwards [k.law_ball] with x hx
    have hxμ : ‖μ • x‖ ≤ μ := by rw [norm_smul,Real.norm_of_nonneg hμ.le]; nlinarith
    have h1 : X+μ • x ∈ ball Z.t₀ ρ₁ := hX (by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]; linarith)
    have h2 : X+t • z+μ • x ∈ ball Z.t₀ ρ₁ := hX (by
      rw [mem_closedBall,dist_eq_norm,show X+t • z+μ • x-X = t • z+μ • x by abel]
      refine (norm_add_le _ _).trans ?_
      rw [htz]; nlinarith)
    obtain ⟨J,hJ₀⟩ := h.joins _ h1
    obtain ⟨J',hJ₀'⟩ := h.joins _ h2
    have hJ := hJ₀.mono hϑ
    have hJ' := hJ₀'.mono hϑ
    have h3 : X+t • z+μ • x-(X+μ • x) = t • z := by abel
    have h4 := far_step (s := t • s) (e := e) hT hθ.le hθ1 hθ2 h.lipU hJ hJ'
      (hdev _ (by rw [mem_ball,dist_eq_norm]; exact hJ₀.near.trans_lt hρ) _
        (by rw [mem_ball,dist_eq_norm]; exact hJ₀'.near.trans_lt hρ))
      (by rw [h3,htz]; calc e ≤ θ^2*μ := he
            _ = _ := by ring)
      (Z.span.smul_mem t hs)
      (by
        rw [h3,← smul_sub,norm_smul,norm_smul,Real.norm_of_nonneg ht.le]
        have := mul_le_mul_of_nonneg_left hzs ht.le
        linarith)
    rw [h3,htz] at h4
    change ‖Z.V (t • z)-(P (X+t • z+μ • x)-P (X+μ • x))‖^2+
      4*η^2*‖P (X+t • z+μ • x)-P (X+μ • x)‖^2 ≤ _
    linarith
  have h1 := quad_mean hf (Z.V (t • z)) (by positivity : 0 ≤ 4*η^2) hpt
  rw [hfe] at h1
  have h2 := h2nd h.lipP X (t • z) hμ
  set D := ∫ x, fderiv ℝ P (X+μ • x) z ∂k.law with hD
  have hDt : ∫ x, fderiv ℝ P (X+μ • x) (t • z) ∂k.law = t • D := by
    simp only [map_smul]; exact integral_smul t _
  rw [hDt,htz] at h2
  set M := k.avg P (X+t • z) μ-k.avg P X μ
  have h3 : C₂*(θ*μ)^2/μ = C₂*θ*(θ*μ) := by field_simp
  rw [h3] at h2
  -- transfer to the derivative
  have hMb : ‖M‖ ≤ θ*μ := by
    have h4 := k.avg_short h.lipP (X+t • z) X μ μ
    rw [add_sub_cancel_left,htz,sub_self,zero_pow two_ne_zero,add_zero] at h4
    exact le_of_sq_le_sq h4 (by positivity)
  have hDb : ‖t • D‖ ≤ θ*μ := by
    rw [← hDt]
    have h5 := norm_integral_le_of_norm_le_const (μ := k.law) (C := θ*μ)
      (f := fun x => fderiv ℝ P (X+μ • x) (t • z)) (Eventually.of_forall fun x => by
        have h6 := (fderiv ℝ P (X+μ • x)).le_opNorm (t • z)
        have h7 : ‖fderiv ℝ P (X+μ • x)‖ ≤ 1 := by simpa using norm_fderiv_le_of_lipschitz ℝ h.lipP
        rw [htz] at h6
        exact h6.trans (mul_le_of_le_one_left (by positivity) h7))
    simpa using h5
  set ε := C₂*θ*(θ*μ) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hsq (a a' : PL.𝔼 N) {B : ℝ} (ha : ‖a‖ ≤ B) (ha' : ‖a'‖ ≤ B) (haa : ‖a'-a‖ ≤ ε) :
      ‖a‖^2 ≤ ‖a'‖^2+2*B*ε := by
    have h6 : ‖a‖ ≤ ‖a'‖+ε := by
      have := norm_sub_norm_le a a'
      rw [norm_sub_rev] at this; linarith
    nlinarith [norm_nonneg a,norm_nonneg a']
  have h4 : ‖t • D‖^2 ≤ ‖M‖^2+2*(θ*μ)*ε := hsq _ _ hDb hMb h2
  have h5 : ‖Z.V (t • z)-t • D‖^2 ≤ ‖Z.V (t • z)-M‖^2+2*(2*(θ*μ))*ε := by
    refine hsq _ _ ?_ ?_ ?_
    · refine (norm_sub_le _ _).trans ?_; rw [Z.V.norm_map,htz]; linarith
    · refine (norm_sub_le _ _).trans ?_; rw [Z.V.norm_map,htz]; linarith
    · rw [show Z.V (t • z)-M-(Z.V (t • z)-t • D) = -(M-t • D) by abel,norm_neg]; exact h2
  have hη : η^2 ≤ 1 := by nlinarith [hT.η_nonneg,hT.η_le]
  have h6 : ‖Z.V (t • z)-t • D‖^2+4*η^2*‖t • D‖^2 ≤
      (4*η^2+(166*Z.farK g₀^2+20*C₂)*θ)*(θ*μ)^2 := by
    have h7 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 4*η^2)
    have h8 : 0 ≤ 2*(θ*μ)*ε := by positivity
    have h9 := mul_le_mul_of_nonneg_right hη h8
    have h10 : (θ*μ)*ε = C₂*θ*(θ*μ)^2 := by rw [hε]; ring
    have h11 : 0 ≤ C₂*θ*(θ*μ)^2 := by positivity
    linarith
  rw [map_smul,← smul_sub,norm_smul,norm_smul,Real.norm_of_nonneg ht.le,mul_pow,mul_pow] at h6
  have h7 : (θ*μ)^2 = t^2*‖z‖^2 := by
    rw [← htz,norm_smul,Real.norm_of_nonneg ht.le,mul_pow]
  rw [h7] at h6
  have h8 : t^2*(‖Z.V z-D‖^2+4*η^2*‖D‖^2) ≤
      t^2*((4*η^2+(166*Z.farK g₀^2+20*C₂)*θ)*‖z‖^2) := by linarith
  exact le_of_mul_le_mul_left h8 (by positivity)

end Mean
end ContactCenter
end PL
