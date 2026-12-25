module

public import JoinSlope
public import SmoothJoinLocal

@[expose] public section

/-! Injectivity along a path of joins (§12). The points of the joins move along a
segment and the angular parameter moves along another segment. Testing the value
against one fixed vector shows that it moves with uniform speed. -/

noncomputable section
open Set Metric Topology Filter
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {E F H κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [Fintype κ]

/-- Comparison of two joins with different exterior maps. -/
theorem MarkedJoin.two_maps {p : κ → E} {q : κ → F} {U U' : E → F} (J : MarkedJoin p q U)
    (J' : MarkedJoin p q U') (hmarks : ∀ i j, ‖q i-q j‖ ≤ ‖p i-p j‖) :
    J.weight none*J'.weight none*(‖J.y-J'.y‖^2-‖U J.y-U' J'.y‖^2) ≤
      ‖J.point-J'.point‖^2-‖J.image-J'.image‖^2 := by
  have h := supported_join_identity J.weight J'.weight J.source J'.source J.target J'.target
    J.total J'.total J.nonneg J'.nonneg J.internal_exact J'.internal_exact
  change ‖J.point-J'.point‖^2-‖J.image-J'.image‖^2 = _ at h
  rw [h,Fintype.sum_option,Fintype.sum_option]
  have hsq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : 0 ≤ b^2-a^2 := sub_nonneg.mpr (pow_le_pow_left₀ ha hab 2)
  have h1 : 0 ≤ ∑ j, J.weight none*J'.weight (some j)*
      (‖J.source none-J'.source (some j)‖^2-‖J.target none-J'.target (some j)‖^2) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (J.nonneg _) (J'.nonneg _))
      (hsq (norm_nonneg _) (J.admissible j))
  have h2 : 0 ≤ ∑ i, ∑ j, J.weight (some i)*J'.weight j*
      (‖J.source (some i)-J'.source j‖^2-‖J.target (some i)-J'.target j‖^2) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (J.nonneg _) (J'.nonneg _)) (hsq (norm_nonneg _) ?_)
    rcases j with _ | j
    · change ‖q i-U' J'.y‖ ≤ ‖p i-J'.y‖
      rw [norm_sub_rev,norm_sub_rev (p i)]; exact J'.admissible i
    · exact hmarks i j
  change J.weight none*J'.weight none*(‖J.source none-J'.source none‖^2-‖J.target none-J'.target none‖^2) ≤ _
  linarith

private theorem move_bound {δ t x Y c₁ k ρm C ρρ : ℝ} (hδ : 0 ≤ δ) (ht : 0 ≤ t) (hx : 0 ≤ x) (hY : 0 ≤ Y)
    (hc0 : 0 ≤ c₁) (hc1 : c₁ < 1) (hk : 0 ≤ k) (hρm : 0 < ρm) (hρ : ρm ≤ ρρ)
    (hYb : Y ≤ c₁*(δ+k*t)) (h : ρρ*(δ^2-Y^2) ≤ x^2)
    (hC : C = 2/(1-c₁)*k+2/(Real.sqrt ρm*(1-c₁))) : δ ≤ C*(x+t) := by
  have h1 : 0 < 1-c₁ := by linarith
  have hs : 0 < Real.sqrt ρm := Real.sqrt_pos.mpr hρm
  have a1 : 0 ≤ 2/(1-c₁)*k := by positivity
  have a2 : 0 ≤ 2/(Real.sqrt ρm*(1-c₁)) := by positivity
  have a3 : C*(x+t) = 2/(1-c₁)*k*x+2/(1-c₁)*k*t+2/(Real.sqrt ρm*(1-c₁))*x+2/(Real.sqrt ρm*(1-c₁))*t := by
    rw [hC]; ring
  have a4 : 0 ≤ 2/(1-c₁)*k*x := mul_nonneg a1 hx
  have a5 : 0 ≤ 2/(1-c₁)*k*t := mul_nonneg a1 ht
  have a6 : 0 ≤ 2/(Real.sqrt ρm*(1-c₁))*x := mul_nonneg a2 hx
  have a7 : 0 ≤ 2/(Real.sqrt ρm*(1-c₁))*t := mul_nonneg a2 ht
  by_cases hcase : δ ≤ 2/(1-c₁)*k*t
  · linarith
  push_neg at hcase
  have b1 : 2*(k*t) ≤ (1-c₁)*δ := by
    have : 2/(1-c₁)*k*t = 2*(k*t)/(1-c₁) := by ring
    rw [this,div_lt_iff₀ h1] at hcase
    linarith
  have b2 : Y ≤ (1+c₁)/2*δ := by
    have := mul_le_mul_of_nonneg_left b1 hc0
    have q1 : c₁*((1-c₁)*δ) ≤ 1*((1-c₁)*δ) := mul_le_mul_of_nonneg_right hc1.le (mul_nonneg h1.le hδ)
    nlinarith
  have b3 : Y^2 ≤ ((1+c₁)/2)^2*δ^2 := by
    have := pow_le_pow_left₀ hY b2 2
    rwa [mul_pow] at this
  have b4 : (1-c₁)/2*δ^2 ≤ δ^2-Y^2 := by
    have : (1-c₁)/2 ≤ 1-((1+c₁)/2)^2 := by nlinarith
    have := mul_le_mul_of_nonneg_right this (sq_nonneg δ)
    linarith
  have b5 : ρm*((1-c₁)/2*δ^2) ≤ x^2 := by
    have q1 : 0 ≤ δ^2-Y^2 := le_trans (by positivity) b4
    exact ((mul_le_mul_of_nonneg_left b4 hρm.le).trans (mul_le_mul_of_nonneg_right hρ q1)).trans h
  have b6 : (Real.sqrt ρm*((1-c₁)/2)*δ)^2 ≤ x^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hρm.le]
    have : ((1-c₁)/2)^2 ≤ (1-c₁)/2 := by nlinarith
    calc _ = ρm*(((1-c₁)/2)^2*δ^2) := by ring
      _ ≤ ρm*((1-c₁)/2*δ^2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (sq_nonneg δ)) hρm.le
      _ ≤ _ := b5
  have b7 := abs_le_of_sq_le_sq' b6 hx |>.2
  have b8 : δ ≤ 2/(Real.sqrt ρm*(1-c₁))*x := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith
  linarith

/-- A path of joins: the points move along `X₀+s ξ` and the angles along `v₀+s w`. -/
structure JoinPath (p : κ → E) (q : κ → F) (U : E → H → F) (X₀ ξ : E) (v₀ w : H) (J : E →ₗᵢ[ℝ] F)
    (b₀ : H →L[ℝ] F) (c₁ k cm : ℝ) where
  join : ∀ s ∈ Icc (0:ℝ) 1, MarkedJoin p q (fun y => U y (v₀+s • w))
  point : ∀ s hs, (join s hs).point = X₀+s • ξ
  marks : ∀ i j, ‖q i-q j‖ ≤ ‖p i-p j‖
  c₁_nonneg : 0 ≤ c₁
  c₁_lt : c₁ < 1
  k_nonneg : 0 ≤ k
  cm_pos : 0 < cm
  T : ℝ
  T_nonneg : 0 ≤ T
  T_small : 4*Real.sqrt T ≤ 1/64
  /-- Shortness of the exterior maps, also for different angles. -/
  short : ∀ s hs s' hs', ‖U (join s hs).y (v₀+s • w)-U (join s' hs').y (v₀+s' • w)‖ ≤
    c₁*(‖(join s hs).y-(join s' hs').y‖+k*‖(s-s') • w‖)
  D : E → H → E →L[ℝ] F
  b : E → H →L[ℝ] F
  c : E → ℝ
  c_nonneg : ∀ y, 0 ≤ c y
  data : ∀ s hs, StripPoint p q (join s hs).y (U (join s hs).y (v₀+s • w)) (D (join s hs).y (v₀+s • w))
    (b (join s hs).y) T (1/64) J
  deriv : ∀ s hs, HasFDerivAt (fun z : E × H => U z.1 z.2)
    ((D (join s hs).y (v₀+s • w)).comp (ContinuousLinearMap.fst ℝ E H)+
      (c (join s hs).y • b (join s hs).y).comp (ContinuousLinearMap.snd ℝ E H)) ((join s hs).y,v₀+s • w)
  b_le : ∀ s hs h, ‖b (join s hs).y h‖ ≤ ‖h‖
  b₀_le : ∀ h, ‖b₀ h‖ ≤ ‖h‖
  b₀_J : ∀ z h, |⟪J z,b₀ h⟫| ≤ 1/64*(‖z‖*‖h‖)
  b_J : ∀ s hs z h, |⟪J z,b (join s hs).y h⟫| ≤ 1/64*(‖z‖*‖h‖)
  b_b₀ : ∀ s hs h, 1/8*‖h‖^2 ≤ ⟪b (join s hs).y h,b₀ h⟫
  /-- A linear functional vanishing on the marks controls the exterior weight. -/
  ν : E
  ν_p : ∀ i, ⟪ν,p i⟫ = 0
  hm : ℝ
  hm_pos : 0 < hm
  hm_le : ∀ s hs, hm ≤ ⟪ν,(join s hs).y⟫
  mass : ℝ
  mass_pos : 0 < mass
  mass_le : ∀ s hs, mass ≤ (join s hs).weight none
  speed : ∀ s hs, cm ≤ (join s hs).weight none*c (join s hs).y

namespace JoinPath
variable {p : κ → E} {q : κ → F} {U : E → H → F} {X₀ ξ : E} {v₀ w : H} {J : E →ₗᵢ[ℝ] F}
  {b₀ : H →L[ℝ] F} {c₁ k cm : ℝ} (P : JoinPath p q U X₀ ξ v₀ w J b₀ c₁ k cm)

/-- The exterior points move with bounded speed. -/
theorem move : ∃ C ≥ (0:ℝ), ∀ s hs s' hs', ‖(P.join s hs).y-(P.join s' hs').y‖ ≤ C*|s-s'| := by
  have h1 : 0 < 1-c₁ := by have := P.c₁_lt; linarith
  have hk := P.k_nonneg
  have hm := P.mass_pos
  have hms : 0 < P.mass*P.mass := mul_pos hm hm
  set C := 2/(1-c₁)*k+2/(Real.sqrt (P.mass*P.mass)*(1-c₁)) with hC
  have hC0 : 0 ≤ C := by
    have : 0 < Real.sqrt (P.mass*P.mass) := Real.sqrt_pos.mpr hms
    positivity
  refine ⟨C*(‖ξ‖+‖w‖),by positivity,fun s hs s' hs' => ?_⟩
  have h2 := (P.join s hs).two_maps (P.join s' hs') P.marks
  have h3 : ‖(P.join s hs).point-(P.join s' hs').point‖ = |s-s'| *‖ξ‖ := by
    rw [P.point,P.point,add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs]
  have h4 := P.short s hs s' hs'
  have h5 : ‖(s-s') • w‖ = |s-s'| *‖w‖ := by rw [norm_smul,Real.norm_eq_abs]
  have h6 := move_bound (norm_nonneg ((P.join s hs).y-(P.join s' hs').y)) (norm_nonneg ((s-s') • w))
    (norm_nonneg ((P.join s hs).point-(P.join s' hs').point)) (norm_nonneg _) P.c₁_nonneg P.c₁_lt hk hms
    (mul_le_mul (P.mass_le s hs) (P.mass_le s' hs') hm.le (hm.le.trans (P.mass_le s hs))) h4
    (h2.trans (by have := sq_nonneg ‖(P.join s hs).image-(P.join s' hs').image‖; linarith)) hC
  rw [h3,h5] at h6
  calc _ ≤ _ := h6
    _ = _ := by ring

/-- The values move with bounded speed. -/
theorem move_image : ∃ C ≥ (0:ℝ), ∀ s hs s' hs', ‖(P.join s hs).image-(P.join s' hs').image‖ ≤ C*|s-s'| := by
  obtain ⟨C,hC,h⟩ := P.move
  have hk := P.k_nonneg
  refine ⟨‖ξ‖+(C+k*‖w‖),by positivity,fun s hs s' hs' => ?_⟩
  have h2 := (P.join s hs).two_maps (P.join s' hs') P.marks
  have h3 : ‖(P.join s hs).point-(P.join s' hs').point‖ = |s-s'| *‖ξ‖ := by
    rw [P.point,P.point,add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs]
  have h4 := P.short s hs s' hs'
  have h5 : ‖(s-s') • w‖ = |s-s'| *‖w‖ := by rw [norm_smul,Real.norm_eq_abs]
  rw [h5] at h4
  rw [h3] at h2
  set δ := ‖(P.join s hs).y-(P.join s' hs').y‖
  set Y := ‖U (P.join s hs).y (v₀+s • w)-U (P.join s' hs').y (v₀+s' • w)‖
  have h6 : Y ≤ (C+k*‖w‖)*|s-s'| := by
    have q1 := h s hs s' hs'
    have q2 : c₁*(δ+k*(|s-s'| *‖w‖)) ≤ δ+k*(|s-s'| *‖w‖) :=
      mul_le_of_le_one_left (by positivity) P.c₁_lt.le
    linarith
  have h7 : 0 ≤ (P.join s hs).weight none*(P.join s' hs').weight none :=
    mul_nonneg ((P.join s hs).nonneg _) ((P.join s' hs').nonneg _)
  have h8 : (P.join s hs).weight none*(P.join s' hs').weight none ≤ 1 :=
    mul_le_one₀ (P.join s hs).weight_le ((P.join s' hs').nonneg _) (P.join s' hs').weight_le
  have h9 : ‖(P.join s hs).image-(P.join s' hs').image‖^2 ≤ (|s-s'| *‖ξ‖)^2+Y^2 := by
    have q1 : (P.join s hs).weight none*(P.join s' hs').weight none*Y^2 ≤ Y^2 :=
      mul_le_of_le_one_left (sq_nonneg _) h8
    have q2 := mul_nonneg h7 (sq_nonneg δ)
    linarith
  refine abs_le_of_sq_le_sq' (h9.trans ?_) (by positivity) |>.2
  have q1 : Y^2 ≤ ((C+k*‖w‖)*|s-s'|)^2 := pow_le_pow_left₀ (norm_nonneg _) h6 2
  have q2 : 0 ≤ (|s-s'| *‖ξ‖)*((C+k*‖w‖)*|s-s'|) := by positivity
  calc _ ≤ (|s-s'| *‖ξ‖)^2+((C+k*‖w‖)*|s-s'|)^2 := by linarith
    _ ≤ (|s-s'| *‖ξ‖+(C+k*‖w‖)*|s-s'|)^2 := by nlinarith
    _ = _ := by ring

/-- The test vector. -/
def test (_P : JoinPath p q U X₀ ξ v₀ w J b₀ c₁ k cm) (z : F) : ℝ :=
  ⟪z,J (‖ξ‖⁻¹ • ξ)⟫+⟪z,b₀ (‖w‖⁻¹ • w)⟫

private theorem unit_le {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] (z : G) :
    ‖‖z‖⁻¹ • z‖ ≤ 1 := by
  rw [norm_smul,norm_inv,norm_norm]
  by_cases h : ‖z‖ = 0
  · rw [h]; norm_num
  · rw [inv_mul_cancel₀ h]

private theorem unit_inner {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] (z : G) :
    ⟪z,‖z‖⁻¹ • z⟫ = ‖z‖ := by
  rw [inner_smul_right,real_inner_self_eq_norm_sq]
  by_cases h : ‖z‖ = 0
  · rw [h]; norm_num
  · field_simp

theorem test_le (z : F) : |P.test z| ≤ 2*‖z‖ := by
  have h1 := (abs_real_inner_le_norm z (J (‖ξ‖⁻¹ • ξ))).trans
    (mul_le_mul_of_nonneg_left ((J.norm_map _).le.trans (unit_le ξ)) (norm_nonneg z))
  have h2 := (abs_real_inner_le_norm z (b₀ (‖w‖⁻¹ • w))).trans
    (mul_le_mul_of_nonneg_left ((P.b₀_le _).trans (unit_le w)) (norm_nonneg z))
  unfold test
  exact (abs_add_le _ _).trans (by linarith)

theorem test_sub (z z' : F) : P.test (z-z') = P.test z-P.test z' := by
  unfold test; rw [inner_sub_left,inner_sub_left]; ring

theorem test_add (z z' : F) : P.test (z+z') = P.test z+P.test z' := by
  unfold test; rw [inner_add_left,inner_add_left]; ring

theorem test_smul (a : ℝ) (z : F) : P.test (a • z) = a*P.test z := by
  unfold test; rw [real_inner_smul_left,real_inner_smul_left]; ring

theorem test_D (s hs) : 61/64*‖ξ‖ ≤ P.test (P.D (P.join s hs).y (v₀+s • w) ξ) := by
  set D := P.D (P.join s hs).y (v₀+s • w)
  have hn := (P.data s hs).near ξ
  change ‖D ξ-J ξ‖ ≤ _ at hn
  have h0 : D ξ = J ξ+(D ξ-J ξ) := by abel
  rw [h0,P.test_add]
  have h1 : P.test (J ξ) = ‖ξ‖+⟪J ξ,b₀ (‖w‖⁻¹ • w)⟫ := by
    unfold test; rw [J.inner_map_map,unit_inner]
  have h2 := P.b₀_J ξ (‖w‖⁻¹ • w)
  have h3 : ‖ξ‖*‖‖w‖⁻¹ • w‖ ≤ ‖ξ‖ := mul_le_of_le_one_right (norm_nonneg _) (unit_le w)
  have h4 := P.test_le (D ξ-J ξ)
  have h5 := neg_abs_le (P.test (D ξ-J ξ))
  have h6 := neg_abs_le ⟪J ξ,b₀ (‖w‖⁻¹ • w)⟫
  rw [h1]
  linarith

theorem test_b (s hs) : 7/64*‖w‖ ≤ P.test (P.b (P.join s hs).y w) := by
  set b := P.b (P.join s hs).y
  have h1 := P.b_J s hs (‖ξ‖⁻¹ • ξ) w
  change |⟪J _,b w⟫| ≤ _ at h1
  have h2 : ‖‖ξ‖⁻¹ • ξ‖*‖w‖ ≤ ‖w‖ := mul_le_of_le_one_left (norm_nonneg _) (unit_le ξ)
  have h3 : 1/8*‖w‖ ≤ ⟪b w,b₀ (‖w‖⁻¹ • w)⟫ := by
    rw [map_smul,inner_smul_right]
    have h4 := P.b_b₀ s hs w
    by_cases h : ‖w‖ = 0
    · rw [h]; norm_num
    · have h5 : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
      rw [inv_mul_eq_div,le_div_iff₀ h5]
      calc _ = 1/8*‖w‖^2 := by ring
        _ ≤ _ := h4
  have h4 := neg_abs_le ⟪J (‖ξ‖⁻¹ • ξ),b w⟫
  unfold test
  rw [real_inner_comm]
  linarith

set_option maxHeartbeats 1000000 in
/-- **Lower bound along a path of joins.** The values of the end points are as far apart
as the points, up to a constant. -/
theorem gain : 1/8*‖ξ‖+1/256*cm*‖w‖ ≤ ‖(P.join 1 (right_mem_Icc.mpr zero_le_one)).image-
    (P.join 0 (left_mem_Icc.mpr zero_le_one)).image‖ := by
  classical
  by_cases hcon : ξ = 0 ∧ w = 0
  · have e1 : ‖ξ‖ = 0 := norm_eq_zero.mpr hcon.1
    have e2 : ‖w‖ = 0 := norm_eq_zero.mpr hcon.2
    rw [e1,e2,mul_zero,mul_zero,add_zero]; exact norm_nonneg _
  have hT0 := P.T_nonneg
  have hTs := P.T_small
  have hη0 := Real.sqrt_nonneg P.T
  have hη1 : Real.sqrt P.T ≤ 1 := by linarith
  have hT1 : P.T ≤ 1 := by
    rw [← Real.sq_sqrt hT0]; exact pow_le_one₀ hη0 hη1
  have hcm := P.cm_pos
  set v₁ := 1/2*‖ξ‖+1/64*cm*‖w‖ with hv₁
  have hv : 0 < v₁ := by
    have h1 := norm_nonneg ξ
    have h2 : 0 ≤ cm*‖w‖ := mul_nonneg hcm.le (norm_nonneg w)
    rcases not_and_or.mp hcon with h | h
    · have := norm_pos_iff.mpr h; rw [hv₁]; linarith
    · have := mul_pos hcm (norm_pos_iff.mpr h); rw [hv₁]; linarith
  obtain ⟨C,hC,hmove⟩ := P.move
  obtain ⟨C',hC',himg⟩ := P.move_image
  let φ : ℝ → ℝ := fun s => if hs : s ∈ Icc (0:ℝ) 1 then P.test (P.join s hs).image else 0
  have hφ {s} (hs : s ∈ Icc (0:ℝ) 1) : φ s = P.test (P.join s hs).image := dif_pos hs
  have hφc : ContinuousOn φ (Icc 0 1) := by
    have : LipschitzOnWith (2*C').toNNReal φ (Icc 0 1) := by
      refine LipschitzOnWith.of_dist_le_mul fun s hs s' hs' => ?_
      rw [Real.dist_eq,Real.dist_eq,hφ hs,hφ hs',← P.test_sub,Real.coe_toNNReal _ (by positivity)]
      have h1 := P.test_le ((P.join s hs).image-(P.join s' hs').image)
      have h2 := himg s hs s' hs'
      linarith
    exact this.continuousOn
  let S : Set ℝ := {s | φ 0+v₁/2*s ≤ φ s}
  have hclosed : IsClosed (S ∩ Icc 0 1) := by
    have h1 : S ∩ Icc 0 1 = {s ∈ Icc (0:ℝ) 1 | φ 0+v₁/2*s ≤ φ s} := by ext s; exact and_comm
    rw [h1]
    exact isClosed_Icc.isClosed_le (by fun_prop) hφc
  have hstep : ∀ s ∈ S ∩ Ico 0 1, S ∈ 𝓝[>] s := by
    rintro s ⟨hsS,hs0,hs1⟩
    have hs : s ∈ Icc (0:ℝ) 1 := ⟨hs0,hs1.le⟩
    set Js := P.join s hs with hJs
    set K := ‖ξ‖+C+‖w‖ with hK
    have hK0 : 0 ≤ K := by positivity
    set e := v₁/(8*(K+1)) with he
    have he0 : 0 < e := by positivity
    have heK : 2*(e*K) ≤ v₁/4 := by
      have h1 : e*(8*(K+1)) = v₁ := by rw [he]; field_simp
      nlinarith
    obtain ⟨ρ₀,hρ₀,hslope⟩ := join_slope (U := U) (y := Js.y) (v := v₀+s • w) (P.c_nonneg Js.y) hT0 hT1
      (P.data s hs) (P.b_le s hs) (P.deriv s hs) he0
    have hcy := P.c_nonneg Js.y
    -- the exterior weight is continuous along the path
    have hwt : ∀ᶠ s' in 𝓝[>] s, ∀ hs' : s' ∈ Icc (0:ℝ) 1,
        |(P.join s' hs').weight none-Js.weight none| < min ρ₀ (cm/(2*(P.c Js.y+1))) := by
      have hhm := P.hm_pos
      set C₂ := (‖P.ν‖*‖ξ‖+‖P.ν‖*C)/P.hm with hC₂
      have h1 (s') (hs' : s' ∈ Icc (0:ℝ) 1) : |(P.join s' hs').weight none-Js.weight none| ≤ C₂*|s'-s| := by
        have q1 := (P.join s' hs').height_point' P.ν_p
        have q2 := Js.height_point' P.ν_p
        rw [P.point] at q1
        rw [hJs,P.point,← hJs] at q2
        set r' := (P.join s' hs').weight none
        set r := Js.weight none
        have q3 : (r'-r)*⟪P.ν,Js.y⟫ = (s'-s)*⟪P.ν,ξ⟫-r'*⟪P.ν,(P.join s' hs').y-Js.y⟫ := by
          rw [inner_add_right,inner_smul_right] at q1 q2
          rw [inner_sub_right]
          linear_combination q2-q1
        have q4 := P.hm_le s hs
        have q5 : |r'-r| *P.hm ≤ (‖P.ν‖*‖ξ‖+‖P.ν‖*C)*|s'-s| := by
          have t1 : |r'-r| *P.hm ≤ |r'-r| *⟪P.ν,Js.y⟫ := mul_le_mul_of_nonneg_left q4 (abs_nonneg _)
          have t2 : |r'-r| *⟪P.ν,Js.y⟫ = |(r'-r)*⟪P.ν,Js.y⟫| := by
            rw [abs_mul,abs_of_nonneg (hhm.le.trans q4)]
          have t3 : |(s'-s)*⟪P.ν,ξ⟫| ≤ |s'-s| *(‖P.ν‖*‖ξ‖) := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
          have t4 : |r'*⟪P.ν,(P.join s' hs').y-Js.y⟫| ≤ ‖P.ν‖*(C*|s'-s|) := by
            rw [abs_mul,abs_of_nonneg ((P.join s' hs').nonneg none)]
            refine (mul_le_of_le_one_left (abs_nonneg _) (P.join s' hs').weight_le).trans ?_
            exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hmove s' hs' s hs) (norm_nonneg _))
          have t5 := abs_sub ((s'-s)*⟪P.ν,ξ⟫) (r'*⟪P.ν,(P.join s' hs').y-Js.y⟫)
          rw [t2,q3] at t1
          calc _ ≤ _ := t1.trans t5
            _ ≤ _ := by linarith
        rw [hC₂,div_mul_eq_mul_div,le_div_iff₀ hhm]
        exact q5
      have hpos : 0 < min ρ₀ (cm/(2*(P.c Js.y+1))) := lt_min hρ₀ (by positivity)
      have h2 : ∀ᶠ s' in 𝓝[>] s, C₂*|s'-s| < min ρ₀ (cm/(2*(P.c Js.y+1))) := by
        have h3 : Continuous fun s' : ℝ => C₂*|s'-s| := by fun_prop
        exact ((h3.tendsto s).eventually_lt_const (by simpa using hpos)).filter_mono nhdsWithin_le_nhds
      filter_upwards [h2] with s' h3 hs' using (h1 s' hs').trans_lt h3
    have hnear : ∀ᶠ s' in 𝓝[>] s, C*|s'-s| < ρ₀ ∧ |s'-s| *‖w‖ < ρ₀ := by
      have h3 : Continuous fun s' : ℝ => C*|s'-s| := by fun_prop
      have h4 : Continuous fun s' : ℝ => |s'-s| *‖w‖ := by fun_prop
      exact ((((h3.tendsto s).eventually_lt_const (by simpa using hρ₀)).and
        ((h4.tendsto s).eventually_lt_const (by simpa using hρ₀))).filter_mono nhdsWithin_le_nhds)
    filter_upwards [hwt,hnear,Ioo_mem_nhdsGT hs1] with s' h1 h2 h3
    have hs' : s' ∈ Icc (0:ℝ) 1 := ⟨hs0.trans h3.1.le,h3.2.le⟩
    set J' := P.join s' hs' with hJ'
    set h := s'-s with hh
    have hh0 : 0 < h := sub_pos.mpr h3.1
    have hdv : v₀+s' • w-(v₀+s • w) = h • w := by rw [add_sub_add_left_eq_sub,← sub_smul]
    have hdX : J'.point-Js.point = h • ξ := by
      rw [hJ',hJs,P.point,P.point,add_sub_add_left_eq_sub,← sub_smul]
    have hdy : ‖J'.y-Js.y‖ ≤ C*h := by
      have := hmove s' hs' s hs
      rwa [← hh,abs_of_pos hh0] at this
    rw [abs_of_pos hh0] at h2
    have h1' := h1 hs'
    have hsl := hslope (v₀+s' • w) Js J' rfl (hdy.trans_lt h2.1)
      (by rw [hdv,norm_smul,Real.norm_of_nonneg hh0.le]; exact h2.2) (h1'.trans_le (min_le_left _ _))
    rw [hdv,hdX] at hsl
    set r' := J'.weight none with hr'
    have hr0 : 0 ≤ r' := J'.nonneg none
    set c := P.c Js.y with hc
    have hrc : cm/2 ≤ r'*c := by
      have q1 := P.speed s hs
      have q2 := (abs_lt.mp (h1'.trans_le (min_le_right _ _))).1
      have q3 : cm/(2*(c+1))*c ≤ cm/2 := by
        rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
        have := mul_nonneg hcm.le hcy
        nlinarith
      have q4 := mul_le_mul_of_nonneg_right q2.le hcy
      change cm ≤ Js.weight none*c at q1
      linarith
    have hr'c : 0 ≤ r'*c := mul_nonneg hr0 hcy
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hh0.le,map_smul,map_smul] at hsl
    set A := P.D Js.y (v₀+s • w) ξ
    set B := P.b Js.y w
    have hA := P.test_D s hs
    have hB := P.test_b s hs
    change _ ≤ P.test A at hA
    change _ ≤ P.test B at hB
    set er := J'.image-Js.image-h • A-(r'*c) • h • B with her
    have hw0 := norm_nonneg w
    have hξ0 := norm_nonneg ξ
    have herr : ‖er‖ ≤ h*(1/64*(‖ξ‖+r'*c*‖w‖)+e*K) := by
      refine hsl.trans ?_
      have q1 : Real.sqrt P.T*(r'*(c*(h*‖w‖))) ≤ r'*(c*(h*‖w‖)) :=
        mul_le_of_le_one_left (by positivity) hη1
      have q2 : 0 ≤ h*‖ξ‖+Real.sqrt P.T*(r'*(c*(h*‖w‖))) := by positivity
      have q3 := mul_le_mul_of_nonneg_right hTs q2
      have q4 : e*(h*‖ξ‖+‖J'.y-Js.y‖+h*‖w‖) ≤ e*(h*K) := by
        refine mul_le_mul_of_nonneg_left ?_ he0.le
        rw [hK]; linarith
      calc _ ≤ 1/64*(h*‖ξ‖+Real.sqrt P.T*(r'*(c*(h*‖w‖))))+e*(h*K) := add_le_add q3 q4
        _ ≤ 1/64*(h*‖ξ‖+r'*(c*(h*‖w‖)))+e*(h*K) := by linarith
        _ = _ := by ring
    have hsplit : P.test J'.image-P.test Js.image = h*P.test A+(r'*c)*(h*P.test B)+P.test er := by
      rw [← P.test_sub,← P.test_smul,← P.test_smul,← P.test_smul,← P.test_add,← P.test_add,her]
      congr 1; abel
    have hte := P.test_le er
    have hte' := neg_abs_le (P.test er)
    have hgain : v₁/2*h ≤ P.test J'.image-P.test Js.image := by
      have q1 := mul_le_mul_of_nonneg_left hA hh0.le
      have q2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hh0.le) hr'c
      have q3 : h*(cm/2*‖w‖) ≤ h*(r'*c*‖w‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrc hw0) hh0.le
      have q4 := mul_le_mul_of_nonneg_left heK hh0.le
      have q5 : v₁*h = 1/2*(h*‖ξ‖)+1/64*(h*(cm*‖w‖)) := by rw [hv₁]; ring
      have q6 : 0 ≤ h*‖ξ‖ := by positivity
      have q7 : 0 ≤ h*(r'*c*‖w‖) := by positivity
      have q8 : 0 ≤ h*(cm*‖w‖) := by positivity
      rw [hsplit]
      nlinarith
    have hsS' : φ 0+v₁/2*s ≤ φ s := hsS
    change φ 0+v₁/2*s' ≤ φ s'
    rw [hφ hs']
    rw [hφ hs] at hsS'
    have : v₁/2*s' = v₁/2*s+v₁/2*h := by rw [hh]; ring
    linarith
  have hall := hclosed.Icc_subset_of_forall_mem_nhdsWithin (by change φ 0+v₁/2*0 ≤ φ 0; linarith) hstep
  have h1 := hall (right_mem_Icc.mpr zero_le_one)
  change φ 0+v₁/2*1 ≤ φ 1 at h1
  rw [hφ (left_mem_Icc.mpr zero_le_one),hφ (right_mem_Icc.mpr zero_le_one)] at h1
  have h2 := P.test_le ((P.join 1 (right_mem_Icc.mpr zero_le_one)).image-
    (P.join 0 (left_mem_Icc.mpr zero_le_one)).image)
  rw [P.test_sub] at h2
  have h3 := le_abs_self (P.test (P.join 1 (right_mem_Icc.mpr zero_le_one)).image-
    P.test (P.join 0 (left_mem_Icc.mpr zero_le_one)).image)
  rw [hv₁] at h1
  linarith

/-- **No collision along a path of joins.** -/
theorem no_collision (h01 : (P.join 0 (left_mem_Icc.mpr zero_le_one)).image =
    (P.join 1 (right_mem_Icc.mpr zero_le_one)).image) : ξ = 0 ∧ w = 0 := by
  have h := P.gain
  rw [h01,sub_self,norm_zero] at h
  have h1 := norm_nonneg ξ
  have h2 : 0 ≤ cm*‖w‖ := mul_nonneg P.cm_pos.le (norm_nonneg w)
  refine ⟨norm_eq_zero.mp (by linarith),norm_eq_zero.mp ?_⟩
  exact (mul_eq_zero.mp (le_antisymm (by linarith) h2)).resolve_left P.cm_pos.ne'

end JoinPath
end PL
