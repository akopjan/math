module

public import SkeletonState

@[expose] public section

/-! Contact conditions at one point of a strip, with a transverse frame, and their
stability under small changes of the point, of the value and of the derivative
(§11). The derivative may also change by a small multiple of the height: contact
directions are almost horizontal. -/

noncomputable section
open Set Metric Topology Filter
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {E F H κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [Fintype κ]

/-- The contact conditions at a point `W` with value `Y`, derivative `D` and
transverse frame `b`. -/
structure StripPoint (p : κ → E) (q : κ → F) (W : E) (Y : F) (D : E →L[ℝ] F) (b : H →L[ℝ] F)
    (T lam : ℝ) (J : E →ₗᵢ[ℝ] F) : Prop where
  short : ∀ z, z ≠ 0 → ‖D z‖ < ‖z‖
  rigid : ∀ s s', ‖Y-q s‖ = ‖W-p s‖ → ‖Y-q s'‖ = ‖W-p s'‖ → ‖p s-p s'‖ = ‖q s-q s'‖
  slope : ∀ c : κ → ℝ, (∀ s, c s ≠ 0 → ‖Y-q s‖ = ‖W-p s‖) → ∀ z v, z = ∑ s, c s • (p s-W) →
    v = ∑ s, c s • (q s-Y) → ‖v-D z‖^2 ≤ T*(‖z‖^2-‖D z‖^2)
  cross : ∀ c : κ → ℝ, (∀ s, c s ≠ 0 → ‖Y-q s‖ = ‖W-p s‖) → ∀ z, z = ∑ s, c s • (p s-W) →
    ∀ h, |⟪D z,b h⟫| ≤ T*(Real.sqrt (‖z‖^2-‖D z‖^2)*‖h‖)
  near : ∀ z, ‖D z-J z‖ ≤ lam*‖z‖
  frame_near : ∀ z h, |⟪D z,b h⟫| ≤ lam*(‖z‖*‖h‖)
  frame_low : ∀ h, ‖h‖/2 ≤ ‖b h‖

private theorem soft_short {g e K a z : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hK : K ≤ g/8) (he : e ≤ g/8)
    (hz : 0 < z) (ha : a^2 ≤ (1-g)*z^2) : a+(e+K)*z ≤ (1-g/4)*z := by
  have h1 : a ≤ (1-g/2)*z := by
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (by linarith) hz.le) |>.2
    refine ha.trans ?_
    have : (1-g) ≤ (1-g/2)^2 := by nlinarith [sq_nonneg g]
    calc _ ≤ (1-g/2)^2*z^2 := mul_le_mul_of_nonneg_right this (sq_nonneg z)
      _ = _ := by ring
  have h2 : (e+K)*z ≤ (g/4)*z := mul_le_mul_of_nonneg_right (by linarith) hz.le
  linarith

private theorem soft_defect {g x z : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hx : 0 ≤ x)
    (h : x ≤ (1-g/4)*z) : g/4*z^2 ≤ z^2-x^2 := by
  have h1 : x^2 ≤ ((1-g/4)*z)^2 := pow_le_pow_left₀ hx h 2
  have h2 : 0 ≤ (g/4-(g/4)^2)*z^2 := mul_nonneg (by nlinarith) (sq_nonneg z)
  nlinarith

private theorem soft_slope {T g M e z z₀ a a₀ x x₀ : ℝ} (hT : 0 < T) (hg : 0 < g) (hM : 1 ≤ M)
    (he : 0 ≤ e) (hz : 0 ≤ z) (hz₀ : |z-z₀| ≤ M*e*z) (hz₀' : 0 ≤ z₀)
    (ha : 0 ≤ a) (haz : a ≤ z) (ha₀ : 0 ≤ a₀) (haa : |a-a₀| ≤ M*e*z) (hx : 0 ≤ x)
    (hxx : x ≤ x₀+2*(M*e*z)) (hMe : M*e ≤ 1) (hbase : x₀^2 ≤ T*(z₀^2-a₀^2))
    (hdef : g/4*z^2 ≤ z^2-a^2) (hsmall : 10*(M*e)*T+20*(M*e) ≤ T*g/8) :
    x^2 ≤ 2*T*(z^2-a^2) := by
  have hm0 : 0 ≤ M*e := by positivity
  have hmz : 0 ≤ M*e*z := by positivity
  have hmz1 : M*e*z ≤ z := mul_le_of_le_one_left hz hMe
  obtain ⟨h1,h2⟩ := abs_le.mp hz₀
  obtain ⟨h3,h4⟩ := abs_le.mp haa
  have e1 : z₀^2 ≤ z^2+3*(M*e)*z^2 := by
    have : z₀ ≤ z+M*e*z := by linarith
    have h5 := pow_le_pow_left₀ hz₀' this 2
    have h6 : (M*e*z)^2 ≤ M*e*z^2 := by
      calc (M*e*z)^2 = (M*e)*(M*e*z^2) := by ring
        _ ≤ 1*(M*e*z^2) := mul_le_mul_of_nonneg_right hMe (by positivity)
        _ = _ := one_mul _
    nlinarith
  have e2 : a^2-2*(M*e)*z^2 ≤ a₀^2 := by
    rcases le_total a (M*e*z) with h | h
    · have : a^2 ≤ M*e*z^2 := by
        calc a^2 = a*a := sq a
          _ ≤ (M*e*z)*z := mul_le_mul h haz ha hmz
          _ = _ := by ring
      nlinarith [sq_nonneg a₀,mul_nonneg hm0 (sq_nonneg z)]
    · have h5 : a-M*e*z ≤ a₀ := by linarith
      have h6 := pow_le_pow_left₀ (sub_nonneg.mpr h) h5 2
      have h7 : a*(M*e*z) ≤ z*(M*e*z) := mul_le_mul_of_nonneg_right haz hmz
      nlinarith [sq_nonneg (M*e*z)]
  have e3 : x^2 ≤ 5/4*x₀^2+20*(M*e)*z^2 := by
    have h5 := pow_le_pow_left₀ hx hxx 2
    have h6 : (M*e*z)^2 ≤ M*e*z^2 := by
      calc (M*e*z)^2 = (M*e)*(M*e*z^2) := by ring
        _ ≤ 1*(M*e*z^2) := mul_le_mul_of_nonneg_right hMe (by positivity)
        _ = _ := one_mul _
    nlinarith [sq_nonneg (x₀-8*(M*e*z))]
  have e4 := mul_le_mul_of_nonneg_left (show z₀^2-a₀^2 ≤ (z^2-a^2)+5*(M*e)*z^2 by linarith) hT.le
  have e5 : (10*(M*e)*T+20*(M*e))*z^2 ≤ T*g/8*z^2 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg z)
  have e6 := mul_le_mul_of_nonneg_left hdef hT.le
  have e7 : 0 ≤ (M*e)*T*z^2 := by positivity
  nlinarith

/-- The coefficients of a contact sum are bounded by its length. -/
private theorem coeff_bound (L : E →L[ℝ] ℝ) {p : κ → E} {W₀ W : E} {c : κ → ℝ}
    (h1 : ∀ s, c s ≠ 0 → L (p s-W₀) = 1) (h2 : ‖L‖*‖W-W₀‖ ≤ 1/2) {z : E}
    (hz : z = ∑ s, c s • (p s-W)) : |∑ s, c s| ≤ 2*‖L‖*‖z‖ := by
  have h3 : L z = (∑ s, c s)*(1-L (W-W₀)) := by
    rw [hz,map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul,smul_eq_mul]
    by_cases h : c s = 0
    · rw [h,zero_mul,zero_mul]
    · have h4 : p s-W = (p s-W₀)-(W-W₀) := by abel
      rw [h4,map_sub,h1 s h]
  have h4 := (L.le_opNorm (W-W₀)).trans h2
  have h5 := L.le_opNorm z
  rw [Real.norm_eq_abs] at h4 h5
  rw [h3,abs_mul] at h5
  have h6 : 1/2 ≤ |1-L (W-W₀)| := by
    refine le_trans ?_ (le_abs_self _)
    linarith [(abs_le.mp h4).2]
  have h7 := mul_le_mul_of_nonneg_left h6 (abs_nonneg (∑ s, c s))
  linarith

set_option maxHeartbeats 1000000 in
/-- Stability of the contact conditions. -/
theorem StripPoint.perturb {p : κ → E} {q : κ → F} {ν : E} (hp : ∀ s, ⟪ν,p s⟫ = 0)
    {W₀ : E} {Y₀ : F} {D₀ : E →L[ℝ] F} {b₀ : H →L[ℝ] F} {J : E →ₗᵢ[ℝ] F} (L : E →L[ℝ] ℝ)
    {g T lam : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hT : 0 < T) (hlam : 0 < lam)
    (hL : ∀ s, ‖Y₀-q s‖ = ‖W₀-p s‖ → L (p s-W₀) = 1)
    (hshort : ∀ z, ‖D₀ z‖^2 ≤ (1-g)*‖z‖^2)
    (hrigid : ∀ s s', ‖Y₀-q s‖ = ‖W₀-p s‖ → ‖Y₀-q s'‖ = ‖W₀-p s'‖ → ‖p s-p s'‖ = ‖q s-q s'‖)
    (hslope : ∀ c : κ → ℝ, (∀ s, c s ≠ 0 → ‖Y₀-q s‖ = ‖W₀-p s‖) → ∀ z v,
      z = ∑ s, c s • (p s-W₀) → v = ∑ s, c s • (q s-Y₀) → ‖v-D₀ z‖^2 ≤ T*(‖z‖^2-‖D₀ z‖^2))
    (hperp : ∀ z h, ⟪D₀ z,b₀ h⟫ = 0) (hb₀ : ∀ h, ‖b₀ h‖ ≤ ‖h‖)
    (hb₁ : ∀ h, 3/4*‖h‖ ≤ ‖b₀ h‖) (hnear : ∀ z, ‖D₀ z-J z‖ ≤ lam*‖z‖) :
    ∃ e > 0, ∀ K : ℝ, 0 ≤ K → K ≤ g/8 → K ≤ lam/16 →
      ∀ (W : E) (Y : F) (D : E →L[ℝ] F) (b : H →L[ℝ] F), ‖W-W₀‖ ≤ e → ‖Y-Y₀‖ ≤ e →
      0 ≤ ⟪ν,W⟫ → K*⟪ν,W⟫ ≤ e → (∀ z, ‖D z-D₀ z‖ ≤ e*‖z‖+K*|⟪ν,z⟫|) →
      ‖ν‖ ≤ 1 → (∀ h, ‖b h-b₀ h‖ ≤ e*‖h‖) →
      (∀ s, ‖Y-q s‖ = ‖W-p s‖ → ‖Y₀-q s‖ = ‖W₀-p s‖) ∧
      (∀ z, ‖D z‖ ≤ (1-g/4)*‖z‖) ∧ StripPoint p q W Y D b (2*T) (2*lam) J := by
  classical
  -- marks which are not in contact stay so
  have hact : ∃ e > 0, ∀ (W : E) (Y : F), ‖W-W₀‖ ≤ e → ‖Y-Y₀‖ ≤ e →
      ∀ s, ‖Y-q s‖ = ‖W-p s‖ → ‖Y₀-q s‖ = ‖W₀-p s‖ := by
    have h1 : ∀ᶠ z : E × F in 𝓝 (W₀,Y₀), ∀ s, ‖z.2-q s‖ = ‖z.1-p s‖ → ‖Y₀-q s‖ = ‖W₀-p s‖ := by
      refine eventually_all.mpr fun s => ?_
      by_cases h : ‖Y₀-q s‖ = ‖W₀-p s‖
      · exact Eventually.of_forall fun _ _ => h
      · have h2 : ContinuousAt (fun z : E × F => ‖z.2-q s‖-‖z.1-p s‖) (W₀,Y₀) := by fun_prop
        filter_upwards [h2.eventually_ne (sub_ne_zero.mpr h)] with z hz h3
        exact absurd (sub_eq_zero.mpr h3) hz
    obtain ⟨e,he,h2⟩ := Metric.eventually_nhds_iff_ball.mp h1
    refine ⟨e/2,half_pos he,fun W Y hW hY => h2 (W,Y) ?_⟩
    rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_eq_norm,dist_eq_norm]
    exact ⟨hW.trans_lt (half_lt_self he),hY.trans_lt (half_lt_self he)⟩
  obtain ⟨e₀,he₀,hact⟩ := hact
  set M : ℝ := 2+8*‖L‖ with hM
  have hL0 : 0 ≤ ‖L‖ := norm_nonneg _
  have hM1 : 1 ≤ M := by linarith
  have hMpos : 0 < M := by linarith
  set e₁ : ℝ := min (min (g/8) (lam/16)) (min 1 (min (T*g/8/(10*T+20)) (T*(g/4)/4))) with he₁
  have he₁pos : 0 < e₁ := by
    refine lt_min (lt_min (by positivity) (by positivity)) (lt_min one_pos (lt_min (by positivity) (by positivity)))
  have k1 : e₁ ≤ g/8 := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : e₁ ≤ lam/16 := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : e₁ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have k4 : e₁ ≤ T*g/8/(10*T+20) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k5 : e₁ ≤ T*(g/4)/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨min e₀ (e₁/M),lt_min he₀ (div_pos he₁pos hMpos),?_⟩
  intro K hK0 hK hK1 W Y D b hW hY hr hKr hD hν hb
  set e := min e₀ (e₁/M) with hedef
  have he : 0 < e := lt_min he₀ (div_pos he₁pos hMpos)
  have hMe : M*e ≤ e₁ := by
    have := mul_le_mul_of_nonneg_left (min_le_right e₀ (e₁/M)) hMpos.le
    rwa [mul_div_cancel₀ _ hMpos.ne'] at this
  have hee : e ≤ e₁ := (le_mul_of_one_le_left he.le hM1).trans hMe
  have hA := hact W Y (hW.trans (min_le_left _ _)) (hY.trans (min_le_left _ _))
  refine ⟨hA,?_⟩
  have hνz (z : E) : |⟪ν,z⟫| ≤ ‖z‖ :=
    (abs_real_inner_le_norm ν z).trans (mul_le_of_le_one_left (norm_nonneg _) hν)
  have hD' (z : E) : ‖D z-D₀ z‖ ≤ (e+K)*‖z‖ := by
    refine (hD z).trans ?_
    have := mul_le_mul_of_nonneg_left (hνz z) hK0
    linarith
  have hDn (z : E) : ‖D z‖ ≤ ‖D₀ z‖+(e+K)*‖z‖ := by
    have h1 : D z = D₀ z+(D z-D₀ z) := by abel
    calc ‖D z‖ = ‖D₀ z+(D z-D₀ z)‖ := by rw [← h1]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith [hD' z])
  have hDs (z : E) (hz : z ≠ 0) : ‖D z‖ ≤ (1-g/4)*‖z‖ :=
    (hDn z).trans (soft_short hg hg1 hK (hee.trans k1) (norm_pos_iff.mpr hz) (hshort z))
  have hD₀1 (z : E) : ‖D₀ z‖ ≤ ‖z‖ := by
    refine le_of_sq_le_sq ((hshort z).trans ?_) (norm_nonneg _)
    nlinarith [sq_nonneg ‖z‖]
  have hdefect (z : E) : g/4*‖z‖^2 ≤ ‖z‖^2-‖D z‖^2 := by
    by_cases hz : z = 0
    · rw [hz,map_zero]; simp
    · exact soft_defect hg hg1 (norm_nonneg _) (hDs z hz)
  have hbn (h : H) : ‖b h‖ ≤ 2*‖h‖ := by
    have h1 : b h = b₀ h+(b h-b₀ h) := by abel
    have h2 := norm_add_le (b₀ h) (b h-b₀ h)
    rw [← h1] at h2
    have h3 := hb₀ h
    have h4 := hb h
    have h5 : e*‖h‖ ≤ 1*‖h‖ := mul_le_mul_of_nonneg_right (hee.trans k3) (norm_nonneg _)
    linarith
  have hin (z : E) (h : H) {u : F} {x : ℝ} (hu : ‖D z-u‖ ≤ x) (hu1 : ‖u‖ ≤ 2*‖z‖)
      (hu2 : ⟪u,b₀ h⟫ = 0) : |⟪D z,b h⟫| ≤ 2*x*‖h‖+2*e*(‖z‖*‖h‖) := by
    have h1 : ⟪D z,b h⟫ = ⟪D z-u,b h⟫+⟪u,b h-b₀ h⟫ := by
      rw [inner_sub_left,inner_sub_right,hu2]; ring
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    have h2 := (abs_real_inner_le_norm (D z-u) (b h)).trans
      (mul_le_mul hu (hbn h) (norm_nonneg _) ((norm_nonneg _).trans hu))
    have h3 := (abs_real_inner_le_norm u (b h-b₀ h)).trans
      (mul_le_mul hu1 (hb h) (norm_nonneg _) (by positivity))
    linarith
  -- contact sums
  have hsum (c : κ → ℝ) (hc : ∀ s, c s ≠ 0 → ‖Y-q s‖ = ‖W-p s‖) :
      ‖(∑ s, c s • (p s-W))-∑ s, c s • (p s-W₀)‖ ≤ 2*‖L‖*e*‖∑ s, c s • (p s-W)‖ ∧
      ‖(∑ s, c s • (q s-Y))-∑ s, c s • (q s-Y₀)‖ ≤ 2*‖L‖*e*‖∑ s, c s • (p s-W)‖ ∧
      ‖D (∑ s, c s • (p s-W))-D₀ (∑ s, c s • (p s-W₀))‖ ≤ (1+4*‖L‖)*e*‖∑ s, c s • (p s-W)‖ := by
    set z := ∑ s, c s • (p s-W) with hz
    have hLW : ‖L‖*‖W-W₀‖ ≤ 1/2 := by
      have h1 := mul_le_mul_of_nonneg_left hW hL0
      have h2 : 8*‖L‖*e ≤ M*e := mul_le_mul_of_nonneg_right (by linarith) he.le
      have h3 := hMe.trans k3
      linarith
    have hC := coeff_bound L (fun s h => hL s (hA s (hc s h))) hLW hz
    have h1 : z-∑ s, c s • (p s-W₀) = -((∑ s, c s) • (W-W₀)) := by
      rw [hz,← Finset.sum_sub_distrib,Finset.sum_smul,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s _ => by module
    have h2 : (∑ s, c s • (q s-Y))-∑ s, c s • (q s-Y₀) = -((∑ s, c s) • (Y-Y₀)) := by
      rw [← Finset.sum_sub_distrib,Finset.sum_smul,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s _ => by module
    have h3 : ‖z-∑ s, c s • (p s-W₀)‖ ≤ 2*‖L‖*e*‖z‖ := by
      rw [h1,norm_neg,norm_smul,Real.norm_eq_abs]
      calc _ ≤ 2*‖L‖*‖z‖*e := mul_le_mul hC hW (norm_nonneg _) (by positivity)
        _ = _ := by ring
    refine ⟨h3,?_,?_⟩
    · rw [h2,norm_neg,norm_smul,Real.norm_eq_abs]
      calc _ ≤ 2*‖L‖*‖z‖*e := mul_le_mul hC hY (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · have h4 : ⟪ν,z⟫ = -((∑ s, c s)*⟪ν,W⟫) := by
        rw [hz,inner_sum,Finset.sum_mul,← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [inner_smul_right,inner_sub_right,hp]; ring
      have h5 : K*|⟪ν,z⟫| ≤ 2*‖L‖*e*‖z‖ := by
        rw [h4,abs_neg,abs_mul,abs_of_nonneg hr]
        calc K*(|∑ s, c s| *⟪ν,W⟫) = |∑ s, c s| *(K*⟪ν,W⟫) := by ring
          _ ≤ 2*‖L‖*‖z‖*e := mul_le_mul hC hKr (by positivity) (by positivity)
          _ = _ := by ring
      have h6 : D z-D₀ (∑ s, c s • (p s-W₀)) = (D z-D₀ z)+D₀ (z-∑ s, c s • (p s-W₀)) := by
        rw [map_sub]; abel
      rw [h6]
      refine (norm_add_le _ _).trans ?_
      have h7 := hD z
      have h8 := (hD₀1 (z-∑ s, c s • (p s-W₀))).trans h3
      linarith
  refine ⟨fun z => ?_,⟨fun z hz => ?_,fun s s' h h' => hrigid s s' (hA s h) (hA s' h'),?_,?_,?_,?_,?_⟩⟩
  · by_cases hz : z = 0
    · rw [hz,map_zero]; simp
    · exact hDs z hz
  · refine (hDs z hz).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hz) (by linarith))
  · intro c hc z v hz hv
    obtain ⟨h1,h2,h3⟩ := hsum c hc
    rw [← hz] at h1 h2 h3
    rw [← hv] at h2
    set z₀ := ∑ s, c s • (p s-W₀)
    set v₀ := ∑ s, c s • (q s-Y₀)
    have hb1 := hslope c (fun s h => hA s (hc s h)) z₀ v₀ rfl rfl
    have hez : 0 ≤ e*‖z‖ := by positivity
    have hLez : 0 ≤ ‖L‖*(e*‖z‖) := by positivity
    have g1 : 2*‖L‖*e*‖z‖ ≤ M*e*‖z‖ := by
      have : M*e*‖z‖-2*‖L‖*e*‖z‖ = 2*(e*‖z‖)+6*(‖L‖*(e*‖z‖)) := by rw [hM]; ring
      linarith
    have g2 : (1+4*‖L‖)*e*‖z‖ ≤ M*e*‖z‖ := by
      have : M*e*‖z‖-(1+4*‖L‖)*e*‖z‖ = (e*‖z‖)+4*(‖L‖*(e*‖z‖)) := by rw [hM]; ring
      linarith
    have hDz1 : ‖D z‖ ≤ ‖z‖ := by
      by_cases h0 : z = 0
      · rw [h0,map_zero]; simp
      · refine (hDs z h0).trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith))
    refine soft_slope (g := g) (M := M) (e := e) (z₀ := ‖z₀‖) (a₀ := ‖D₀ z₀‖) (x₀ := ‖v₀-D₀ z₀‖) hT hg hM1
      he.le (norm_nonneg _) ((abs_norm_sub_norm_le _ _).trans (h1.trans g1)) (norm_nonneg _) (norm_nonneg _)
      hDz1 (norm_nonneg _) ((abs_norm_sub_norm_le _ _).trans (h3.trans g2)) (norm_nonneg _) ?_
      (hMe.trans k3) hb1 (hdefect z) ?_
    · have h4 : v-D z = (v₀-D₀ z₀)+((v-v₀)-(D z-D₀ z₀)) := by abel
      rw [h4]
      refine (norm_add_le _ _).trans ?_
      have := norm_sub_le (v-v₀) (D z-D₀ z₀)
      have := h2.trans g1
      have := h3.trans g2
      linarith
    · have h4 := (le_div_iff₀ (by positivity : 0 < 10*T+20)).mp (hMe.trans k4)
      linarith
  · intro c hc z hz h
    obtain ⟨h1,_,h3⟩ := hsum c hc
    rw [← hz] at h1 h3
    set z₀ := ∑ s, c s • (p s-W₀)
    have hu1 : ‖D₀ z₀‖ ≤ 2*‖z‖ := by
      refine (hD₀1 z₀).trans ?_
      have h4 := norm_sub_norm_le z₀ z
      rw [norm_sub_rev] at h4
      have h5 : 2*‖L‖*e ≤ 1 := by
        have : 2*‖L‖*e ≤ M*e := mul_le_mul_of_nonneg_right (by linarith) he.le
        exact this.trans (hMe.trans k3)
      have h6 := mul_le_mul_of_nonneg_right h5 (norm_nonneg z)
      linarith
    refine (hin z h h3 hu1 (hperp _ _)).trans ?_
    have h4 : 2*((1+4*‖L‖)*e*‖z‖)*‖h‖+2*e*(‖z‖*‖h‖) ≤ 2*(M*e)*(‖z‖*‖h‖) := by
      rw [hM]
      have : 0 ≤ ‖L‖*e*(‖z‖*‖h‖) := by positivity
      nlinarith
    refine h4.trans ?_
    have h5 : g/4*‖z‖ ≤ Real.sqrt (‖z‖^2-‖D z‖^2) := by
      refine Real.le_sqrt_of_sq_le (le_trans ?_ (hdefect z))
      have : (g/4*‖z‖)^2 = (g/4)*((g/4)*‖z‖^2) := by ring
      rw [this]
      exact mul_le_of_le_one_left (by positivity) (by linarith)
    have h6 := mul_le_mul_of_nonneg_right h5 (norm_nonneg h)
    have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 2*T)
    have h8 : 2*(M*e)*(‖z‖*‖h‖) ≤ 2*(T*(g/4)/4)*(‖z‖*‖h‖) :=
      mul_le_mul_of_nonneg_right (by linarith [hMe.trans k5]) (by positivity)
    have h9 : 0 ≤ T*(g/4)*(‖z‖*‖h‖) := by positivity
    linarith
  · intro z
    have h1 : D z-J z = (D z-D₀ z)+(D₀ z-J z) := by abel
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    have h2 : (e+K)*‖z‖ ≤ lam*‖z‖ := mul_le_mul_of_nonneg_right (by linarith [hee.trans k2]) (norm_nonneg _)
    have := hD' z; have := hnear z
    linarith
  · intro z h
    refine (hin z h (hD' z) ((hD₀1 z).trans (by linarith [norm_nonneg z])) (hperp _ _)).trans ?_
    have h1 : 2*((e+K)*‖z‖)*‖h‖+2*e*(‖z‖*‖h‖) = (4*e+2*K)*(‖z‖*‖h‖) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (by linarith [hee.trans k2]) (by positivity)
  · intro h
    have h1 := hb₁ h
    have h2 := norm_sub_norm_le (b₀ h) (b h)
    rw [norm_sub_rev] at h2
    have h3 := hb h
    have h4 : e*‖h‖ ≤ 1/8*‖h‖ :=
      mul_le_mul_of_nonneg_right ((hee.trans k1).trans (by linarith)) (norm_nonneg h)
    have h5 := norm_nonneg h
    linarith

/-- Marks which are not in contact may be added. -/
theorem StripPoint.sum {κ' : Type*} [Fintype κ'] {p : κ → E} {q : κ → F} {p' : κ' → E} {q' : κ' → F}
    {W : E} {Y : F} {D : E →L[ℝ] F} {b : H →L[ℝ] F} {T lam : ℝ} {J : E →ₗᵢ[ℝ] F}
    (h : StripPoint p q W Y D b T lam J) (h' : ∀ s, ‖Y-q' s‖ < ‖W-p' s‖) :
    StripPoint (Sum.elim p p') (Sum.elim q q') W Y D b T lam J where
  short := h.short
  rigid := by
    rintro (s | s) (s' | s') h1 h2
    · exact h.rigid s s' h1 h2
    · exact absurd h2 (h' s').ne
    · exact absurd h1 (h' s).ne
    · exact absurd h1 (h' s).ne
  slope := by
    intro c hc z v hz hv
    have h0 (s) : c (Sum.inr s) = 0 := by
      by_contra h1; exact (h' s).ne (hc _ h1)
    refine h.slope (fun s => c (Sum.inl s)) (fun s hs => hc _ hs) z v ?_ ?_
    · rw [hz,Fintype.sum_sum_type]; simp [h0]
    · rw [hv,Fintype.sum_sum_type]; simp [h0]
  cross := by
    intro c hc z hz
    have h0 (s) : c (Sum.inr s) = 0 := by
      by_contra h1; exact (h' s).ne (hc _ h1)
    refine h.cross (fun s => c (Sum.inl s)) (fun s hs => hc _ hs) z ?_
    rw [hz,Fintype.sum_sum_type]; simp [h0]
  near := h.near
  frame_near := h.frame_near
  frame_low := h.frame_low

theorem StripPoint.mono {p : κ → E} {q : κ → F} {W : E} {Y : F} {D : E →L[ℝ] F} {b : H →L[ℝ] F}
    {T T' lam lam' : ℝ} {J : E →ₗᵢ[ℝ] F} (h : StripPoint p q W Y D b T lam J) (hT : T ≤ T')
    (hl : lam ≤ lam') : StripPoint p q W Y D b T' lam' J where
  short := h.short
  rigid := h.rigid
  slope := fun c hc z v hz hv => (h.slope c hc z v hz hv).trans
    (mul_le_mul_of_nonneg_right hT (by
      by_cases h0 : z = 0
      · rw [h0,map_zero]; simp
      · exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (h.short z h0).le 2)))
  cross := fun c hc z hz x => (h.cross c hc z hz x).trans
    (mul_le_mul_of_nonneg_right hT (by positivity))
  near := fun z => (h.near z).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  frame_near := fun z x => (h.frame_near z x).trans (mul_le_mul_of_nonneg_right hl (by positivity))
  frame_low := h.frame_low

end PL
