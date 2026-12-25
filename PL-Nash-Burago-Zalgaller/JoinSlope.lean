module

public import StripSoft
public import JoinGeometry

@[expose] public section

/-! First-order change of the value of a join when its point and the angular
parameter of the exterior map change (§12). The contact weights move so that the
displacement in the contact directions costs almost no length; therefore the value
moves almost like the derivative of the exterior map. -/

noncomputable section
open Set Metric Topology Filter
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {E F H κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [Fintype κ]

/-- Linear combinations of two families with equal norms and distances have equal norms. -/
theorem norm_sum_of_dist (c : κ → ℝ) (a : κ → E) (b : κ → F) (hn : ∀ s, c s ≠ 0 → ‖a s‖ = ‖b s‖)
    (hd : ∀ s s', c s ≠ 0 → c s' ≠ 0 → ‖a s-a s'‖ = ‖b s-b s'‖) :
    ‖∑ s, c s • a s‖ = ‖∑ s, c s • b s‖ := by
  have hin (s s') (h : c s ≠ 0) (h' : c s' ≠ 0) : ⟪a s,a s'⟫ = ⟪b s,b s'⟫ := by
    have h1 := norm_sub_sq_real (a s) (a s')
    have h2 := norm_sub_sq_real (b s) (b s')
    rw [hd s s' h h',hn s h,hn s' h'] at h1
    linarith
  have h1 : ‖∑ s, c s • a s‖^2 = ‖∑ s, c s • b s‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,sum_inner,sum_inner]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [inner_sum,inner_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right]
    by_cases h : c s = 0
    · simp [h]
    by_cases h' : c s' = 0
    · simp [h']
    rw [hin s s' h h']
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

/-- Cauchy–Schwarz for the defect form of a contraction. -/
theorem defect_cauchy (D : E →L[ℝ] F) (hD : ∀ z, ‖D z‖ ≤ ‖z‖) (a b : E) :
    ⟪a,b⟫-⟪D a,D b⟫ ≤ Real.sqrt (‖a‖^2-‖D a‖^2)*Real.sqrt (‖b‖^2-‖D b‖^2) := by
  have hq (z : E) : 0 ≤ ‖z‖^2-‖D z‖^2 := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hD z) 2)
  set B := ⟪a,b⟫-⟪D a,D b⟫ with hB
  have h1 (t : ℝ) : 0 ≤ (‖b‖^2-‖D b‖^2)*(t*t)+(2*B)*t+(‖a‖^2-‖D a‖^2) := by
    have h2 := hq (a+t • b)
    rw [map_add,map_smul,norm_add_sq_real,norm_add_sq_real,inner_smul_right,inner_smul_right,norm_smul,
      norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,sq_abs] at h2
    calc _ ≤ _ := h2
      _ = _ := by rw [hB]; ring
  have h2 := discrim_le_zero h1
  unfold discrim at h2
  rw [← Real.sqrt_mul (hq a)]
  exact Real.le_sqrt_of_sq_le (by linarith)

private theorem quad_bound {x B e : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e) (h : x^2/2 ≤ x*B+e^2/2) :
    x ≤ 2*B+e := by
  by_contra hcon
  push_neg at hcon
  have h1 : 0 < x-2*B-e := by linarith
  have h2 : 0 ≤ (x-2*B-e)*(x+e) := mul_nonneg h1.le (by linarith)
  nlinarith [mul_nonneg hB he,mul_pos h1 (by linarith : 0 < x-2*B-e)]

set_option maxHeartbeats 2000000 in
/-- Algebra of the slope estimate. -/
theorem slope_alg {D : E →L[ℝ] F} (hD : ∀ z, ‖D z‖ ≤ ‖z‖) {dX dy dz : E} {vz m dY : F}
    {ρ T M e K C : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (he : 0 ≤ e) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (h1 : ρ • dy = dX-dz) (h2 : ‖vz‖ = ‖dz‖) (h3 : ‖vz-D dz‖^2 ≤ T*(‖dz‖^2-‖D dz‖^2))
    (h4 : |⟪D dz,m⟫| ≤ T*(Real.sqrt (‖dz‖^2-‖D dz‖^2)*M)) (h4' : ‖m‖ ≤ M)
    (h5 : ‖dY-(D dy+m)‖ ≤ e*K) (h6 : ⟪dY,vz⟫ ≤ ⟪dy,dz⟫+|‖dy‖^2-‖dY‖^2|/2*e)
    (hK : ‖dX‖+‖dy‖ ≤ K) (hKY : ‖dY‖ ≤ C*K) :
    ‖vz-D dz‖ ≤ 4*Real.sqrt T*(‖dX‖+Real.sqrt T*(ρ*M))+Real.sqrt ((3+C^2)*e)*K := by
  set η := Real.sqrt T with hη
  have hη0 : 0 ≤ η := Real.sqrt_nonneg _
  have hη2 : η^2 = T := Real.sq_sqrt hT
  have hη1 : η ≤ 1 := by rw [hη]; exact Real.sqrt_le_one.mpr hT1
  have hdef : 0 ≤ ‖dz‖^2-‖D dz‖^2 := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hD dz) 2)
  set x := Real.sqrt (‖dz‖^2-‖D dz‖^2) with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x^2 = ‖dz‖^2-‖D dz‖^2 := Real.sq_sqrt hdef
  set y := ‖vz-D dz‖ with hy
  have hy0 : 0 ≤ y := norm_nonneg _
  have hyx : y ≤ η*x := by
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hη0 hx0) |>.2
    rw [mul_pow,hη2,hx2]; exact h3
  have hK0 : 0 ≤ K := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hK
  have hdX := norm_nonneg dX
  have hdy := norm_nonneg dy
  have hdz : ‖dz‖ ≤ K := by
    have q1 : dz = dX-ρ • dy := by rw [h1]; abel
    have q2 := norm_sub_le dX (ρ • dy)
    rw [← q1,norm_smul,Real.norm_of_nonneg hρ] at q2
    have q3 : ρ*‖dy‖ ≤ ‖dy‖ := mul_le_of_le_one_left hdy hρ1
    linarith
  -- the slackness inequality multiplied by the weight
  set ow := dY-(D dy+m) with how
  have e1 : ρ • dY = D dX-D dz+ρ • m+ρ • ow := by
    have q1 : ρ • D dy = D dX-D dz := by rw [← map_smul,h1,map_sub]
    rw [how,← q1]; module
  have e2 : ρ*⟪dY,vz⟫ = ⟪D dX,vz⟫-⟪D dz,vz⟫+ρ*⟪m,vz⟫+ρ*⟪ow,vz⟫ := by
    have := congrArg (fun u => ⟪u,vz⟫) e1
    simpa only [inner_add_left,inner_sub_left,real_inner_smul_left] using this
  have e3 : ρ*⟪dy,dz⟫ = ⟪dX,dz⟫-‖dz‖^2 := by
    have := congrArg (fun u => ⟪u,dz⟫) h1
    simpa only [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq] using this
  have e4 : y^2 = ‖dz‖^2-2*⟪D dz,vz⟫+‖D dz‖^2 := by
    rw [hy,norm_sub_sq_real,h2,real_inner_comm]
  have e5 : ⟪D dX,vz⟫ = ⟪D dX,D dz⟫+⟪D dX,vz-D dz⟫ := by rw [← inner_add_right]; congr 1; abel
  have e6 : ⟪m,vz⟫ = ⟪D dz,m⟫+⟪m,vz-D dz⟫ := by
    rw [real_inner_comm m (D dz),← inner_add_right]; congr 1; abel
  have b1 := defect_cauchy D hD dX dz
  have b2 : Real.sqrt (‖dX‖^2-‖D dX‖^2) ≤ ‖dX‖ := by
    refine (Real.sqrt_le_sqrt (?_ : _ ≤ ‖dX‖^2)).trans (Real.sqrt_sq hdX).le
    have := sq_nonneg ‖D dX‖
    linarith
  have b3 : ⟪dX,dz⟫-⟪D dX,D dz⟫ ≤ ‖dX‖*x := b1.trans (mul_le_mul_of_nonneg_right b2 hx0)
  have b4 : -⟪D dX,vz-D dz⟫ ≤ ‖dX‖*(η*x) := by
    have q1 := (abs_real_inner_le_norm (D dX) (vz-D dz)).trans
      (mul_le_mul (hD dX) hyx hy0 hdX)
    exact (neg_le_abs _).trans q1
  have b5 : -(ρ*⟪D dz,m⟫) ≤ ρ*(T*(x*M)) := by
    have q1 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans h4) hρ
    linarith
  have b6 : -(ρ*⟪m,vz-D dz⟫) ≤ ρ*(M*(η*x)) := by
    have q1 := (abs_real_inner_le_norm m (vz-D dz)).trans (mul_le_mul h4' hyx hy0 hM)
    have q2 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans q1) hρ
    linarith
  have b7 : -(ρ*⟪ow,vz⟫) ≤ e*K^2 := by
    have q1 := (abs_real_inner_le_norm ow vz).trans
      (mul_le_mul h5 (h2.le.trans hdz) (norm_nonneg _) (mul_nonneg he hK0))
    have q2 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans q1) hρ
    have q3 : ρ*(e*K*K) ≤ e*K*K := mul_le_of_le_one_left (by positivity) hρ1
    linarith
  have b8 : ρ*(|‖dy‖^2-‖dY‖^2|/2*e) ≤ (1+C^2)/2*e*K^2 := by
    have q1 : |‖dy‖^2-‖dY‖^2| ≤ (1+C^2)*K^2 := by
      have p1 : ‖dy‖^2 ≤ K^2 := pow_le_pow_left₀ hdy (by linarith) 2
      have p2 : ‖dY‖^2 ≤ (C*K)^2 := pow_le_pow_left₀ (norm_nonneg _) hKY 2
      rw [mul_pow] at p2
      have p3 := sq_nonneg ‖dy‖
      have p4 := sq_nonneg ‖dY‖
      have p5 := mul_nonneg (sq_nonneg C) (sq_nonneg K)
      rw [abs_le]; constructor <;> nlinarith
    have q2 := mul_le_mul_of_nonneg_right q1 he
    have q3 : 0 ≤ |‖dy‖^2-‖dY‖^2| *e := mul_nonneg (abs_nonneg _) he
    have q4 : ρ*(|‖dy‖^2-‖dY‖^2| *e) ≤ |‖dy‖^2-‖dY‖^2| *e := mul_le_of_le_one_left q3 hρ1
    linarith
  have h6' := mul_le_mul_of_nonneg_left h6 hρ
  rw [mul_add,e2,e3,e5,e6] at h6'
  have b9 : T ≤ η := by
    have q := mul_le_of_le_one_left hη0 hη1
    rwa [← pow_two,hη2] at q
  clear_value η x y ow
  have hρM : 0 ≤ ρ*M := mul_nonneg hρ hM
  have hmain : x^2/2 ≤ x*(2*‖dX‖+2*η*(ρ*M))+(Real.sqrt ((3+C^2)*e)*K)^2/2 := by
    have p1 : (Real.sqrt ((3+C^2)*e)*K)^2/2 = (3+C^2)/2*e*K^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]; ring
    rw [p1]
    have p2 : ‖dX‖*(η*x) ≤ ‖dX‖*x := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hx0 hη1) hdX
    have p3 : ρ*(T*(x*M)) ≤ η*(ρ*M)*x := by
      have := mul_le_mul_of_nonneg_right b9 (mul_nonneg hρM hx0)
      linarith
    have p4 : ρ*(M*(η*x)) = η*(ρ*M)*x := by ring
    have p5 := sq_nonneg y
    linarith
  have hfin := quad_bound (by positivity) (by positivity) hmain
  have q1 := mul_le_mul_of_nonneg_left hfin hη0
  have q2 : η*(Real.sqrt ((3+C^2)*e)*K) ≤ Real.sqrt ((3+C^2)*e)*K :=
    mul_le_of_le_one_left (by positivity) hη1
  linarith

/-- Difference of two convex combinations with the same points, in terms of the first exterior point. -/
theorem join_diff {G : Type*} [AddCommGroup G] [Module ℝ G] {ρ ρ' : ℝ} {w w' : κ → ℝ}
    (h : ρ+∑ s, w s = 1) (h' : ρ'+∑ s, w' s = 1) (y y' : G) (p : κ → G) :
    (ρ' • y'+∑ s, w' s • p s)-(ρ • y+∑ s, w s • p s) =
      ρ' • (y'-y)+∑ s, (w' s-w s) • (p s-y) := by
  have h1 : ∑ s, (w' s-w s) • (p s-y) =
      (∑ s, w' s • p s-∑ s, w s • p s)-(∑ s, w' s-∑ s, w s) • y := by
    simp only [smul_sub,sub_smul,Finset.sum_sub_distrib,Finset.sum_smul]
  have h2 : ∑ s, w' s-∑ s, w s = ρ-ρ' := by linarith
  rw [h1,h2]; module

theorem MarkedJoin.point_eq {p : κ → E} {q : κ → F} {U : E → F} (J : MarkedJoin p q U) :
    J.point = J.weight none • J.y+∑ s, J.weight (some s) • p s := by
  unfold MarkedJoin.point barycenter
  rw [Fintype.sum_option]; rfl

theorem MarkedJoin.image_eq {p : κ → E} {q : κ → F} {U : E → F} (J : MarkedJoin p q U) :
    J.image = J.weight none • U J.y+∑ s, J.weight (some s) • q s := by
  unfold MarkedJoin.image barycenter
  rw [Fintype.sum_option]; rfl

theorem MarkedJoin.total_eq {p : κ → E} {q : κ → F} {U : E → F} (J : MarkedJoin p q U) :
    J.weight none+∑ s, J.weight (some s) = 1 := by
  rw [← Fintype.sum_option]; exact J.total

theorem MarkedJoin.weight_le {p : κ → E} {q : κ → F} {U : E → F} (J : MarkedJoin p q U) :
    J.weight none ≤ 1 := by
  have h := J.total_eq
  have : 0 ≤ ∑ s, J.weight (some s) := Finset.sum_nonneg fun s _ => J.nonneg _
  linarith

/-- The height of the point of a join of marks in a hyperplane. -/
theorem MarkedJoin.height_point' {p : κ → E} {q : κ → F} {U : E → F} (J : MarkedJoin p q U) {ν : E}
    (hp : ∀ i, ⟪ν,p i⟫ = 0) : ⟪ν,J.point⟫ = J.weight none*⟪ν,J.y⟫ := by
  rw [J.point_eq,inner_add_right,inner_smul_right,inner_sum]
  have h : ∑ i, ⟪ν,J.weight (some i) • p i⟫ = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [inner_smul_right,hp,mul_zero]
  rw [h,add_zero]
set_option maxHeartbeats 1000000 in
/-- **Slope of a join.** The derivative of the exterior map in the point is `D`, and
`c • b` in the angular parameter. -/
theorem join_slope {p : κ → E} {q : κ → F} {U : E → H → F} {y : E} {v : H} {D : E →L[ℝ] F}
    {b : H →L[ℝ] F} {c T lam : ℝ} {J₀ : E →ₗᵢ[ℝ] F} (hc : 0 ≤ c) (hT : 0 ≤ T) (hT1 : T ≤ 1)
    (hP : StripPoint p q y (U y v) D b T lam J₀) (hb : ∀ h, ‖b h‖ ≤ ‖h‖)
    (hD : HasFDerivAt (fun z : E × H => U z.1 z.2)
      (D.comp (ContinuousLinearMap.fst ℝ E H)+(c • b).comp (ContinuousLinearMap.snd ℝ E H)) (y,v))
    {e : ℝ} (he : 0 < e) :
    ∃ ρ₀ > 0, ∀ (v' : H) (J : MarkedJoin p q (fun y => U y v)) (J' : MarkedJoin p q (fun y => U y v')),
      J.y = y → ‖J'.y-y‖ < ρ₀ → ‖v'-v‖ < ρ₀ → |J'.weight none-J.weight none| < ρ₀ →
      ‖J'.image-J.image-D (J'.point-J.point)-(J'.weight none*c) • b (v'-v)‖ ≤
        4*Real.sqrt T*(‖J'.point-J.point‖+Real.sqrt T*(J'.weight none*(c*‖v'-v‖)))+
          e*(‖J'.point-J.point‖+‖J'.y-y‖+‖v'-v‖) := by
  classical
  have hDz (z) : ‖D z‖ ≤ ‖z‖ := by
    by_cases h : z = 0
    · rw [h,map_zero,norm_zero,norm_zero]
    · exact (hP.short z h).le
  set C := 2+c with hC
  have hC0 : 0 ≤ C := by positivity
  -- choice of the accuracy
  obtain ⟨e₁,he₁,he₁1,hsmall⟩ : ∃ e₁ > 0, e₁ ≤ 1 ∧ e₁+Real.sqrt ((3+C^2)*e₁) ≤ e := by
    have h1 : Continuous fun x : ℝ => x+Real.sqrt ((3+C^2)*x) := by fun_prop
    have h2 : ∀ᶠ x in 𝓝[>] (0:ℝ), x+Real.sqrt ((3+C^2)*x) < e :=
      ((h1.tendsto 0).eventually_lt_const (by simpa using he)).filter_mono nhdsWithin_le_nhds
    obtain ⟨x,h3,h4⟩ := (h2.and (Ioc_mem_nhdsGT (one_pos (α := ℝ)))).exists
    exact ⟨x,h4.1,h4.2,h3.le⟩
  have hcont : ContinuousAt (fun z : E × H => U z.1 z.2) (y,v) := hD.continuousAt
  have hpers : ∀ᶠ z : E × H in 𝓝 (y,v), ∀ s, ‖U z.1 z.2-q s‖ = ‖z.1-p s‖ → ‖U y v-q s‖ = ‖y-p s‖ := by
    refine eventually_all.mpr fun s => ?_
    by_cases h : ‖U y v-q s‖ = ‖y-p s‖
    · exact Eventually.of_forall fun _ _ => h
    · have h1 : ContinuousAt (fun z : E × H => ‖U z.1 z.2-q s‖-‖z.1-p s‖) (y,v) :=
        (hcont.sub continuousAt_const).norm.sub (continuousAt_fst.sub continuousAt_const).norm
      filter_upwards [h1.eventually_ne (sub_ne_zero.mpr h)] with z hz hz'
      exact absurd (sub_eq_zero.mpr hz') hz
  obtain ⟨ρ₀,hρ₀,hball⟩ := Metric.eventually_nhds_iff_ball.mp (hpers.and (hD.isLittleO.def he₁))
  refine ⟨min ρ₀ e₁,lt_min hρ₀ he₁,fun v' J J' hJ hy' hv' hw => ?_⟩
  obtain ⟨hcon,hlin⟩ := hball (J'.y,v') (by
    rw [mem_ball,Prod.dist_eq,dist_eq_norm,dist_eq_norm]
    exact max_lt (hy'.trans_le (min_le_left _ _)) (hv'.trans_le (min_le_left _ _)))
  set ρ := J'.weight none with hρ
  set cs : κ → ℝ := fun s => J'.weight (some s)-J.weight (some s) with hcs
  set Y := U y v with hY
  set Y' := U J'.y v' with hY'
  have hct (s) (h : cs s ≠ 0) : ‖Y-q s‖ = ‖y-p s‖ := by
    by_cases h1 : 0 < J'.weight (some s)
    · exact hcon s (J'.contact s h1)
    · have h2 : J'.weight (some s) = 0 := le_antisymm (not_lt.mp h1) (J'.nonneg _)
      have h3 : 0 < J.weight (some s) := by
        refine lt_of_le_of_ne (J.nonneg _) fun h4 => h ?_
        change J'.weight (some s)-J.weight (some s) = 0
        rw [h2,← h4,sub_zero]
      have h4 := J.contact s h3
      rw [hJ] at h4; exact h4
  set dz := ∑ s, cs s • (p s-y) with hdz
  set vz := ∑ s, cs s • (q s-Y) with hvz
  set dX := J'.point-J.point with hdX
  have e1 : dX = ρ • (J'.y-y)+dz := by
    rw [hdX,J'.point_eq,J.point_eq,hJ]
    exact join_diff J.total_eq J'.total_eq y J'.y p
  have e2 : J'.image-J.image = ρ • (Y'-Y)+vz := by
    rw [J'.image_eq,J.image_eq,hJ]
    exact join_diff J.total_eq J'.total_eq Y Y' q
  have hnorm : ‖vz‖ = ‖dz‖ := by
    refine (norm_sum_of_dist cs (fun s => p s-y) (fun s => q s-Y) (fun s h => ?_) fun s s' h h' => ?_).symm
    · rw [norm_sub_rev,← hct s h,norm_sub_rev]
    · rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
      exact hP.rigid s s' (hct s h) (hct s' h')
  set K := ‖dX‖+‖J'.y-y‖+‖v'-v‖ with hK
  have hK0 : 0 ≤ K := by positivity
  have hlin' : ‖(Y'-Y)-(D (J'.y-y)+c • b (v'-v))‖ ≤ e₁*K := by
    have h1 : ‖((J'.y,v') : E × H)-(y,v)‖ ≤ K := by
      rw [Prod.mk_sub_mk,Prod.norm_mk]
      have := norm_nonneg dX
      have := norm_nonneg (J'.y-y)
      have := norm_nonneg (v'-v)
      exact max_le (by linarith) (by linarith)
    exact hlin.trans (mul_le_mul_of_nonneg_left h1 he₁.le)
  have hm : ‖c • b (v'-v)‖ ≤ c*‖v'-v‖ := by
    rw [norm_smul,Real.norm_of_nonneg hc]; exact mul_le_mul_of_nonneg_left (hb _) hc
  have hYn : ‖Y'-Y‖ ≤ C*K := by
    have h1 := norm_le_norm_add_norm_sub' (Y'-Y) (D (J'.y-y)+c • b (v'-v))
    have h2 := norm_add_le (D (J'.y-y)) (c • b (v'-v))
    have h3 := hDz (J'.y-y)
    have h4 : ‖J'.y-y‖ ≤ K := by
      have := norm_nonneg dX; have := norm_nonneg (v'-v); linarith
    have h5 : ‖v'-v‖ ≤ K := by
      have := norm_nonneg dX; have := norm_nonneg (J'.y-y); linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hc
    have h7 : e₁*K ≤ K := mul_le_of_le_one_left hK0 he₁1
    have h8 : C*K = 2*K+c*K := by rw [hC]; ring
    linarith
  have hsl : ⟪Y'-Y,vz⟫ ≤ ⟪J'.y-y,dz⟫+|‖J'.y-y‖^2-‖Y'-Y‖^2|/2*e₁ := by
    have h1 (s) : cs s*((‖J'.y-y‖^2-‖Y'-Y‖^2)-2*⟪J'.y-y,p s-y⟫+2*⟪Y'-Y,q s-Y⟫) ≤ 0 := by
      by_cases h : cs s = 0
      · rw [h,zero_mul]
      have q1 := hct s h
      have q2 := J'.admissible s
      have q3 : ‖J'.y-p s‖^2 = ‖J'.y-y‖^2-2*⟪J'.y-y,p s-y⟫+‖y-p s‖^2 := by
        rw [← sub_sub_sub_cancel_right J'.y (p s) y,norm_sub_sq_real,norm_sub_rev (p s) y]
      have q4 : ‖Y'-q s‖^2 = ‖Y'-Y‖^2-2*⟪Y'-Y,q s-Y⟫+‖Y-q s‖^2 := by
        rw [← sub_sub_sub_cancel_right Y' (q s) Y,norm_sub_sq_real,norm_sub_rev (q s) Y]
      have q5 : (‖J'.y-y‖^2-‖Y'-Y‖^2)-2*⟪J'.y-y,p s-y⟫+2*⟪Y'-Y,q s-Y⟫ = ‖J'.y-p s‖^2-‖Y'-q s‖^2 := by
        rw [q3,q4,q1]; ring
      rw [q5]
      have q6 : 0 ≤ ‖J'.y-p s‖^2-‖Y'-q s‖^2 := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) q2 2)
      have q7 : J'.weight (some s)*(‖J'.y-p s‖^2-‖Y'-q s‖^2) = 0 := by
        rcases (J'.nonneg (some s)).eq_or_lt with h3 | h3
        · rw [← h3,zero_mul]
        · have h4 := J'.contact s h3
          change ‖Y'-q s‖ = _ at h4
          rw [h4,sub_self,mul_zero]
      have q8 := mul_nonneg (J.nonneg (some s)) q6
      change (J'.weight (some s)-J.weight (some s))*_ ≤ 0
      rw [sub_mul,q7]; linarith
    have h2 := Finset.sum_nonpos fun s (_ : s ∈ Finset.univ) => h1 s
    have h3 : ∑ s, cs s*((‖J'.y-y‖^2-‖Y'-Y‖^2)-2*⟪J'.y-y,p s-y⟫+2*⟪Y'-Y,q s-Y⟫) =
        (∑ s, cs s)*(‖J'.y-y‖^2-‖Y'-Y‖^2)-2*⟪J'.y-y,dz⟫+2*⟪Y'-Y,vz⟫ := by
      rw [hdz,hvz,inner_sum,inner_sum,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [inner_smul_right,inner_smul_right]; ring
    have h4 : ∑ s, cs s = J.weight none-ρ := by
      have q1 := J.total_eq
      have q2 := J'.total_eq
      rw [hcs,Finset.sum_sub_distrib]; linarith
    rw [h3,h4] at h2
    have h5 : -((J.weight none-ρ)*(‖J'.y-y‖^2-‖Y'-Y‖^2)) ≤ e₁*|‖J'.y-y‖^2-‖Y'-Y‖^2| := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul,abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (hw.le.trans (min_le_right _ _)) (abs_nonneg _)
    linarith
  have halg := slope_alg hDz (dX := dX) (dy := J'.y-y) (dz := dz) (vz := vz) (m := c • b (v'-v)) (dY := Y'-Y)
    (ρ := ρ) (T := T) (M := c*‖v'-v‖) (e := e₁) (K := K) (C := C) hT hT1 (J'.nonneg none) J'.weight_le he₁.le hC0
    (by positivity) (by rw [e1]; abel) hnorm (hP.slope cs hct dz vz rfl rfl) (by
      rw [inner_smul_right,abs_mul,abs_of_nonneg hc]
      have := mul_le_mul_of_nonneg_left (hP.cross cs hct dz rfl (v'-v)) hc
      calc _ ≤ _ := this
        _ = _ := by ring) hm hlin' hsl (by have := norm_nonneg (v'-v); linarith) hYn
  have hfin : J'.image-J.image-D dX-(ρ*c) • b (v'-v) =
      ρ • ((Y'-Y)-(D (J'.y-y)+c • b (v'-v)))+(vz-D dz) := by
    rw [e2,e1,map_add,map_smul]; module
  rw [hfin]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (J'.nonneg none)]
  have h1 : ρ*‖(Y'-Y)-(D (J'.y-y)+c • b (v'-v))‖ ≤ e₁*K :=
    (mul_le_of_le_one_left (norm_nonneg _) J'.weight_le).trans hlin'
  have h2 := mul_le_mul_of_nonneg_right hsmall hK0
  rw [add_mul] at h2
  linarith

end PL
