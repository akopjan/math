module

public import StripSeq
public import StripSoft
public import StripCoord
public import NormalProjection
public import NormalFrames

@[expose] public section

/-! The strip map with a small transverse angular term (§11). At points which are
admissible for all marks it satisfies the same contact conditions as the strip map,
together with the bounds for the transverse frame. Near the cut the amplitude is a
small constant which is chosen last; it is restored at heights where the map is
already the smooth strip. -/

noncomputable section
open Set Metric Topology Filter
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL

theorem finset_unif {J : Type*} (S : Finset J) {P : J → ℝ → Prop}
    (h : ∀ t ∈ S, ∃ e > 0, ∀ α, 0 ≤ α → α ≤ e → P t α) :
    ∃ e > 0, ∀ t ∈ S, ∀ α, 0 ≤ α → α ≤ e → P t α := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_pos,fun t ht => absurd ht (Finset.notMem_empty t)⟩
  | insert a S _ ih =>
    obtain ⟨e₁,h1,h2⟩ := ih fun t ht => h t (Finset.mem_insert_of_mem ht)
    obtain ⟨e₂,h3,h4⟩ := h a (Finset.mem_insert_self a S)
    refine ⟨min e₁ e₂,lt_min h1 h3,fun t ht α h5 h6 => ?_⟩
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact h4 α h5 (h6.trans (min_le_right _ _))
    · exact h2 t ht α h5 (h6.trans (min_le_left _ _))

theorem compact_unif {E : Type*} [PseudoMetricSpace E] {K : Set E} (hK : IsCompact K) {P : E → ℝ → Prop}
    (h : ∀ x ∈ K, ∃ e > 0, ∀ y ∈ ball x e, y ∈ K → ∀ α, 0 ≤ α → α ≤ e → P y α) :
    ∃ e > 0, ∀ y ∈ K, ∀ α, 0 ≤ α → α ≤ e → P y α := by
  classical
  choose! e he hP using h
  obtain ⟨t,ht,hcov⟩ := hK.elim_nhds_subcover (fun x => ball x (e x)) (fun x hx => ball_mem_nhds x (he x hx))
  obtain ⟨α₀,hα₀,h1⟩ := finset_unif t (P := fun x α => α ≤ e x) fun x hx => ⟨e x,he x (ht x hx),fun _ _ h => h⟩
  refine ⟨α₀,hα₀,fun y hy α h0 h2 => ?_⟩
  obtain ⟨x,hx,hyx⟩ := mem_iUnion₂.mp (hcov hy)
  exact hP x (ht x hx) y hyx hy α h0 (h1 x hx α h0 h2)

section Basic
variable {E F H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem gap_of_strict [FiniteDimensional ℝ E] (D : E →L[ℝ] F) (h : ∀ z, z ≠ 0 → ‖D z‖ < ‖z‖) :
    ∃ g : ℝ, 0 < g ∧ g ≤ 1 ∧ ∀ z, ‖D z‖^2 ≤ (1-g)*‖z‖^2 := by
  have h1 := opNorm_lt_one_of_strict D h
  have h0 := norm_nonneg D
  refine ⟨1-‖D‖^2,by nlinarith,by nlinarith [sq_nonneg ‖D‖],fun z => ?_⟩
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (D.le_opNorm z) 2
  rw [mul_pow] at h2
  exact h2.trans (le_of_eq (by ring))

theorem injective_of_near {D : E →L[ℝ] F} {J : E →ₗᵢ[ℝ] F} {l : ℝ} (hl : l < 1)
    (h : ∀ z, ‖D z-J z‖ ≤ l*‖z‖) : Function.Injective D := by
  refine (injective_iff_map_eq_zero D).mpr fun z hz => ?_
  have h1 := h z
  rw [hz,zero_sub,norm_neg,J.norm_map] at h1
  by_contra h2
  have h3 := norm_pos_iff.mpr h2
  nlinarith

theorem orthQ_norm_le' [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (B : E →L[ℝ] F) (w : F) :
    ‖orthQ B w‖ ≤ ‖w‖ := by
  by_cases h : IsUnit (gramOp B)
  · refine orthQ_norm_le ?_ w
    intro x y hxy
    obtain ⟨u,hu⟩ := h
    have h1 : gramOp B x = gramOp B y := by
      change ContinuousLinearMap.adjoint B (B x) = ContinuousLinearMap.adjoint B (B y)
      rw [hxy]
    have h2 := Ring.inverse_mul_cancel _ (⟨u,hu⟩ : IsUnit (gramOp B))
    have h3 (z : E) : Ring.inverse (gramOp B) (gramOp B z) = z := congrArg (fun T : E →L[ℝ] E => T z) h2
    rw [← h3 x,h1,h3]
  · have h1 : pseudoInv B = 0 := by
      unfold pseudoInv
      rw [Ring.inverse_non_unit _ h,ContinuousLinearMap.zero_comp]
    rw [orthQ_apply,h1]; simp

/-- The projection to the complement of a nearly orthogonal range keeps most of a vector. -/
theorem orthQ_low [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {B : E →L[ℝ] F}
    (hB : Function.Injective B) {w : F} {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1/8)
    (h1 : ∀ z, |⟪B z,w⟫| ≤ c*(‖z‖*‖w‖)) (h2 : ∀ z, ‖z‖/2 ≤ ‖B z‖) : 3/4*‖w‖ ≤ ‖orthQ B w‖ := by
  set z := pseudoInv B w with hz
  have e1 : orthQ B w = w-B z := orthQ_apply B w
  have e2 : ⟪B z,orthQ B w⟫ = 0 := by rw [real_inner_comm]; exact inner_orthQ hB w z
  have e3 : ‖B z‖^2 = ⟪B z,w⟫ := by
    rw [e1,inner_sub_right,real_inner_self_eq_norm_sq] at e2; linarith
  have e4 : ‖B z‖^2 ≤ 2*c*‖w‖*‖B z‖ := by
    rw [e3]
    refine (le_abs_self _).trans ((h1 z).trans ?_)
    have := mul_le_mul_of_nonneg_left (h2 z) (mul_nonneg hc0 (norm_nonneg w))
    linarith
  have e5 : ‖B z‖ ≤ 1/4*‖w‖ := by
    have q : 2*c*‖w‖ ≤ 1/4*‖w‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w)
    rcases (norm_nonneg (B z)).eq_or_lt with h | h
    · rw [← h]; positivity
    · refine le_trans (le_of_mul_le_mul_right ?_ h) q
      rw [← sq]; exact e4
  have e6 := norm_sub_norm_le w (B z)
  rw [← e1] at e6
  linarith

/-- A definite shortening persists after adding a small orthogonal increment. -/
theorem joint_of_gap {D : E →L[ℝ] F} {b : H →L[ℝ] F} {g a am : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (hD : ∀ z, ‖D z‖ ≤ (1-g)*‖z‖) (hb : ∀ h, ‖b h‖ ≤ ‖h‖) (ha : 0 ≤ a) (hs : (a*am)^2 < g)
    (z : E) (h : H) (r : ℝ) (hr : 0 ≤ r) (hh : ‖h‖ ≤ am*r) (hne : z ≠ 0 ∨ 0 < r) :
    ‖D z+a • b h‖^2 < ‖z‖^2+r^2 := by
  have h1 : ‖D z+a • b h‖ ≤ (1-g)*‖z‖+a*am*r := by
    refine (norm_add_le _ _).trans (add_le_add (hD z) ?_)
    rw [norm_smul,Real.norm_of_nonneg ha,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hb h).trans hh) ha
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : 0 < ‖z‖^2+r^2 := by
    rcases hne with h | h
    · have := norm_pos_iff.mpr h; positivity
    · positivity
  have h4 : ((1-g)*‖z‖+a*am*r)^2 ≤ ((1-g)^2+(a*am)^2)*(‖z‖^2+r^2) := by
    nlinarith [sq_nonneg ((1-g)*r-a*am*‖z‖)]
  have h5 : (1-g)^2+(a*am)^2 < 1 := by nlinarith
  exact (h2.trans h4).trans_lt (mul_lt_of_lt_one_left h3 h5)

/-- Derivative of the strip map with an angular term, whose value is `v₀` and whose
derivative is `L`; `ρ` is the radius times the amplitude and `κ` its derivative. -/
def angD (f : E → F) (B : E → H →L[ℝ] F) (ν : E) (ρ κ : ℝ) (v₀ : H) (L : E →L[ℝ] H) (W : E) :
    E →L[ℝ] F :=
  fderiv ℝ f W+(κ • innerSL ℝ ν).smulRight (B W v₀)+ρ • ((fderiv ℝ B W).flip v₀+(B W).comp L)

theorem angD_apply (f : E → F) (B : E → H →L[ℝ] F) (ν : E) (ρ κ : ℝ) (v₀ : H) (L : E →L[ℝ] H) (W z : E) :
    angD f B ν ρ κ v₀ L W z = fderiv ℝ f W z+(κ*⟪ν,z⟫) • B W v₀+ρ • (fderiv ℝ B W z v₀+B W (L z)) := rfl

theorem hasFDerivAt_ang {f : E → F} {B : E → H →L[ℝ] F} {ν : E} {a : ℝ → ℝ} {v : E → H} {W : E}
    (hf : DifferentiableAt ℝ f W) (hB : DifferentiableAt ℝ B W) (ha : DifferentiableAt ℝ a ⟪ν,W⟫)
    {L : E →L[ℝ] H} (hv : HasFDerivAt v L W) :
    HasFDerivAt (fun W => f W+(⟪ν,W⟫*a ⟪ν,W⟫) • B W (v W))
      (angD f B ν (⟪ν,W⟫*a ⟪ν,W⟫) (a ⟪ν,W⟫+⟪ν,W⟫*deriv a ⟪ν,W⟫) (v W) L W) W := by
  have h1 : HasFDerivAt (fun W : E => ⟪ν,W⟫) (innerSL ℝ ν) W := (innerSL ℝ ν).hasFDerivAt
  have h2 := h1.mul (ha.hasDerivAt.comp_hasFDerivAt W h1)
  have h3 := hB.hasFDerivAt.clm_apply hv
  refine (hf.hasFDerivAt.add (h2.smul h3)).congr_fderiv ?_
  ext1 z
  rw [angD_apply]
  change fderiv ℝ f W z+((⟪ν,W⟫*a ⟪ν,W⟫) • (B W (L z)+fderiv ℝ B W z (v W))+
    (⟪ν,W⟫*(deriv a ⟪ν,W⟫*⟪ν,z⟫)+a ⟪ν,W⟫*⟪ν,z⟫) • B W (v W)) = _
  module

variable {κ : Type*} [Fintype κ]

set_option maxHeartbeats 1000000 in
/-- Contact conditions near a point of a smooth map, after adding a small angular term. -/
theorem angle_local {p : κ → E} {q : κ → F} {ν : E} (hν : ‖ν‖ = 1) (hp : ∀ s, ⟪ν,p s⟫ = 0)
    {f : E → F} {B : E → H →L[ℝ] F} {W₀ : E} (hf : ContDiffAt ℝ 1 f W₀) (hB : ContDiffAt ℝ 1 B W₀)
    (hBn : ∀ᶠ W in 𝓝 W₀, ∀ h, ‖B W h‖ ≤ ‖h‖) {J : E →ₗᵢ[ℝ] F} (L : E →L[ℝ] ℝ)
    {g T lam : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hT : 0 < T) (hlam : 0 < lam)
    (hL : ∀ s, ‖f W₀-q s‖ = ‖W₀-p s‖ → L (p s-W₀) = 1)
    (hshort : ∀ z, ‖fderiv ℝ f W₀ z‖^2 ≤ (1-g)*‖z‖^2)
    (hrigid : ∀ s s', ‖f W₀-q s‖ = ‖W₀-p s‖ → ‖f W₀-q s'‖ = ‖W₀-p s'‖ → ‖p s-p s'‖ = ‖q s-q s'‖)
    (hslope : ∀ c : κ → ℝ, (∀ s, c s ≠ 0 → ‖f W₀-q s‖ = ‖W₀-p s‖) → ∀ z v,
      z = ∑ s, c s • (p s-W₀) → v = ∑ s, c s • (q s-f W₀) →
        ‖v-fderiv ℝ f W₀ z‖^2 ≤ T*(‖z‖^2-‖fderiv ℝ f W₀ z‖^2))
    (hperp : ∀ z h, ⟪fderiv ℝ f W₀ z,B W₀ h⟫ = 0) (hB₁ : ∀ h, 3/4*‖h‖ ≤ ‖B W₀ h‖)
    (hnear : ∀ z, ‖fderiv ℝ f W₀ z-J z‖ ≤ lam*‖z‖) :
    ∃ e > 0, ∀ K : ℝ, 0 ≤ K → K ≤ g/8 → K ≤ lam/16 → ∀ W ∈ ball W₀ e, 0 ≤ ⟪ν,W⟫ → K*⟪ν,W⟫ ≤ e →
      ∀ (v₀ : H) (Lv : E →L[ℝ] H) (ρ c : ℝ), ‖v₀‖ ≤ 1 → ‖Lv‖ ≤ 1 → |ρ| ≤ e → |c| *‖v₀‖ ≤ K →
      ∀ Y, Y = f W+ρ • B W v₀ →
      (∀ s, ‖Y-q s‖ = ‖W-p s‖ → ‖f W₀-q s‖ = ‖W₀-p s‖) ∧
      (∀ z, ‖angD f B ν ρ c v₀ Lv W z‖ ≤ (1-g/4)*‖z‖) ∧
      StripPoint p q W Y (angD f B ν ρ c v₀ Lv W) (B W) (2*T) (2*lam) J := by
  obtain ⟨e₀,he₀,hmain⟩ := StripPoint.perturb (H := H) hp L hg hg1 hT hlam hL hshort hrigid hslope hperp
    (hBn.self_of_nhds) hB₁ hnear
  have c1 : ContinuousAt (fderiv ℝ f) W₀ := (hf.fderiv_right (m := 0) (by norm_num)).continuousAt
  have c2 : ContinuousAt (fderiv ℝ B) W₀ := (hB.fderiv_right (m := 0) (by norm_num)).continuousAt
  set C := ‖fderiv ℝ B W₀‖+1 with hC
  have hC0 : 0 < C := by positivity
  have h1 := c1.eventually (ball_mem_nhds _ (half_pos he₀))
  have h2 := hf.continuousAt.eventually (ball_mem_nhds _ (half_pos he₀))
  have h3 := hB.continuousAt.eventually (ball_mem_nhds _ he₀)
  have h4 : ∀ᶠ W in 𝓝 W₀, ‖fderiv ℝ B W‖ < C := by
    have c4 := ball_mem_nhds (fderiv ℝ B W₀) (one_pos (α := ℝ))
    have c3 : ∀ᶠ W in 𝓝 W₀, fderiv ℝ B W ∈ ball (fderiv ℝ B W₀) 1 := c2 c4
    filter_upwards [c3] with W hW
    have hW' : ‖fderiv ℝ B W-fderiv ℝ B W₀‖ < 1 :=
      (dist_eq_norm (fderiv ℝ B W) (fderiv ℝ B W₀)).symm.trans_lt hW
    have := norm_sub_norm_le (fderiv ℝ B W) (fderiv ℝ B W₀)
    linarith
  obtain ⟨δ,hδ,h5⟩ := Metric.eventually_nhds_iff_ball.mp ((h1.and h2).and ((h3.and h4).and hBn))
  have hq : 0 < e₀/(2*(C+1)) := by positivity
  refine ⟨min (min δ e₀) (e₀/(2*(C+1))),lt_min (lt_min hδ he₀) hq,?_⟩
  intro K hK0 hK hK1 W hW hr hKr v₀ Lv ρ c hv₀ hLv hρ hc Y hY
  have m1 : min (min δ e₀) (e₀/(2*(C+1))) ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : min (min δ e₀) (e₀/(2*(C+1))) ≤ e₀ := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : min (min δ e₀) (e₀/(2*(C+1))) ≤ e₀/(2*(C+1)) := min_le_right _ _
  obtain ⟨⟨g1,g2⟩,⟨g3,g4⟩,g5⟩ := h5 W (ball_subset_ball m1 hW)
  simp only [mem_ball,dist_eq_norm] at g1 g2 g3 hW
  have hρ1 : |ρ| *(C+1) ≤ e₀/2 := by
    have := (le_div_iff₀ (by positivity : 0 < 2*(C+1))).mp (hρ.trans m3)
    linarith
  have hBv : ‖B W v₀‖ ≤ 1 := (g5 v₀).trans hv₀
  refine hmain K hK0 hK hK1 W Y _ (B W) (hW.le.trans m2) ?_ hr (hKr.trans m2) (fun z => ?_) hν.le
    (fun h => ?_)
  · have e1 : Y-f W₀ = (f W-f W₀)+ρ • B W v₀ := by rw [hY]; abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    have e2 : |ρ| *‖B W v₀‖ ≤ |ρ| *(C+1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith
  · rw [angD_apply]
    have e1 : fderiv ℝ f W z+(c*⟪ν,z⟫) • B W v₀+ρ • (fderiv ℝ B W z v₀+B W (Lv z))-fderiv ℝ f W₀ z =
        (fderiv ℝ f W-fderiv ℝ f W₀) z+(c*⟪ν,z⟫) • B W v₀+ρ • (fderiv ℝ B W z v₀+B W (Lv z)) := by
      change _ = (fderiv ℝ f W z-fderiv ℝ f W₀ z)+_+_
      abel
    rw [e1]
    refine (norm_add₃_le).trans ?_
    have e2 := ((fderiv ℝ f W-fderiv ℝ f W₀).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right g1.le (norm_nonneg z))
    have e3 : ‖(c*⟪ν,z⟫) • B W v₀‖ ≤ K*|⟪ν,z⟫| := by
      rw [norm_smul,Real.norm_eq_abs,abs_mul]
      calc |c| *|⟪ν,z⟫| *‖B W v₀‖ ≤ |c| *|⟪ν,z⟫| *‖v₀‖ := mul_le_mul_of_nonneg_left (g5 v₀) (by positivity)
        _ = (|c| *‖v₀‖)*|⟪ν,z⟫| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    have e4 : ‖ρ • (fderiv ℝ B W z v₀+B W (Lv z))‖ ≤ e₀/2*‖z‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      have q1 : ‖fderiv ℝ B W z v₀‖ ≤ C*‖z‖ := by
        refine ((fderiv ℝ B W z).le_opNorm v₀).trans ?_
        have q2 := ((fderiv ℝ B W).le_opNorm z).trans (mul_le_mul_of_nonneg_right g4.le (norm_nonneg z))
        exact (mul_le_of_le_one_right (norm_nonneg _) hv₀).trans q2
      have q3 : ‖B W (Lv z)‖ ≤ ‖z‖ := (g5 _).trans
        ((Lv.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) hLv))
      have q4 : ‖fderiv ℝ B W z v₀+B W (Lv z)‖ ≤ (C+1)*‖z‖ := (norm_add_le _ _).trans (by linarith)
      calc _ ≤ |ρ| *((C+1)*‖z‖) := mul_le_mul_of_nonneg_left q4 (abs_nonneg _)
        _ = (|ρ| *(C+1))*‖z‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hρ1 (norm_nonneg _)
    linarith
  · exact ((B W-B W₀).le_opNorm h).trans (mul_le_mul_of_nonneg_right g3.le (norm_nonneg h))

/-- A violated mark stays violated. -/
theorem violated_near {p : E} {q : F} {f : E → F} {W₀ : E} (hf : ContinuousAt f W₀)
    (h : ‖W₀-p‖ < ‖f W₀-q‖) : ∃ e > 0, ∀ W ∈ ball W₀ e, ∀ Y, ‖Y-f W‖ ≤ e → ‖W-p‖ < ‖Y-q‖ := by
  set δ := ‖f W₀-q‖-‖W₀-p‖ with hδ
  have hδ0 : 0 < δ := sub_pos.mpr h
  obtain ⟨r,hr,h1⟩ := Metric.eventually_nhds_iff_ball.mp
    (hf.eventually (ball_mem_nhds _ (by positivity : 0 < δ/4)))
  refine ⟨min r (δ/4),lt_min hr (by positivity),fun W hW Y hY => ?_⟩
  have h2 := h1 W (ball_subset_ball (min_le_left _ _) hW)
  have h3 := ball_subset_ball (min_le_right r (δ/4)) hW
  simp only [mem_ball,dist_eq_norm] at h2 h3
  have h4 := hY.trans (min_le_right _ _)
  have h5 := norm_sub_le_norm_sub_add_norm_sub W W₀ p
  have h6 := norm_sub_le_norm_sub_add_norm_sub (f W₀) Y q
  have h7 := norm_sub_le_norm_sub_add_norm_sub (f W₀) (f W) Y
  rw [norm_sub_rev (f W₀) (f W),norm_sub_rev (f W) Y] at h7
  linarith

end Basic

/-! ### The amplitude -/

/-- The amplitude: `α` below `r₁ exp (-Λ)`, one above `r₁`. Its logarithmic derivative is
at most a constant over `Λ`. -/
def ampl (α Λ r₁ r : ℝ) : ℝ := α+(1-α)*cutUp (2+Real.log (r/r₁)/Λ)

/-- Bound for the derivative of the radius times the amplitude. -/
def ampK : ℝ := 1+cutC

theorem ampK_ge : 1 ≤ ampK := by have := cutC_ge; unfold ampK; linarith

section Ampl
variable {α Λ r₁ r : ℝ}

theorem ampl_smooth (h1 : 0 < r₁) (hr : 0 < r) : ContDiffAt ℝ ∞ (ampl α Λ r₁) r := by
  have h2 : ContDiffAt ℝ ∞ (fun r : ℝ => 2+Real.log (r/r₁)/Λ) r :=
    contDiffAt_const.add (((contDiffAt_id.div_const r₁).log (div_pos hr h1).ne').div_const Λ)
  exact contDiffAt_const.add (contDiffAt_const.mul (cutUp_smooth.contDiffAt.comp r h2))

theorem ampl_low (h1 : 0 < r₁) (hΛ : 0 < Λ) (hr : 0 < r) (h : r ≤ r₁*Real.exp (-Λ)) :
    ampl α Λ r₁ r = α := by
  unfold ampl
  have h2 : Real.log (r/r₁) ≤ -Λ := by
    rw [Real.log_le_iff_le_exp (div_pos hr h1),div_le_iff₀ h1,mul_comm]; exact h
  have h3 : Real.log (r/r₁)/Λ ≤ -1 := by rw [div_le_iff₀ hΛ]; linarith
  rw [cutUp_zero (by linarith)]; ring

theorem ampl_high (h1 : 0 < r₁) (hΛ : 0 < Λ) (h : r₁ ≤ r) : ampl α Λ r₁ r = 1 := by
  unfold ampl
  have h2 : 0 ≤ Real.log (r/r₁) := Real.log_nonneg ((one_le_div h1).mpr h)
  rw [cutUp_one (by have := div_nonneg h2 hΛ.le; linarith)]; ring

theorem ampl_ge (h1 : α ≤ 1) : α ≤ ampl α Λ r₁ r := by
  unfold ampl
  have := mul_nonneg (sub_nonneg.mpr h1) (cutUp_nonneg (2+Real.log (r/r₁)/Λ))
  linarith

theorem ampl_le (h1 : α ≤ 1) : ampl α Λ r₁ r ≤ 1 := by
  unfold ampl
  have := mul_le_of_le_one_right (sub_nonneg.mpr h1) (cutUp_le (2+Real.log (r/r₁)/Λ))
  linarith

theorem ampl_deriv_low (h1 : 0 < r₁) (hΛ : 0 < Λ) (hα : α ≤ 1) (hr : 0 < r)
    (h : r ≤ r₁*Real.exp (-Λ)) : deriv (ampl α Λ r₁) r = 0 := by
  refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => ?_)
  rw [ampl_low h1 hΛ hr h]; exact ampl_ge hα

theorem ampl_alg {r r₁ Λ a x : ℝ} (hr : 0 < r) (h1 : 0 < r₁) (hΛ : 0 < Λ) :
    r*(a*(x*(1/r₁/(r/r₁)/Λ))) = a*x/Λ := by field_simp

theorem ampl_rderiv (h1 : 0 < r₁) (hΛ : 0 < Λ) (hα0 : 0 ≤ α) (hα : α ≤ 1) (hr : 0 < r) :
    |r*deriv (ampl α Λ r₁) r| ≤ cutC/Λ := by
  have hC := cutC_ge
  have h3 : HasDerivAt (fun r : ℝ => 2+Real.log (r/r₁)/Λ) (1/r₁/(r/r₁)/Λ) r :=
    ((((hasDerivAt_id r).div_const r₁).log (div_pos hr h1).ne').div_const Λ).const_add 2
  have h4 : HasDerivAt (fun r : ℝ => cutUp (2+Real.log (r/r₁)/Λ))
      (deriv cutUp (2+Real.log (r/r₁)/Λ)*(1/r₁/(r/r₁)/Λ)) r :=
    HasDerivAt.comp (h₂ := cutUp) (h := fun r : ℝ => 2+Real.log (r/r₁)/Λ) r
      ((cutUp_smooth.differentiable (by simp)) _).hasDerivAt h3
  have h5 : deriv (ampl α Λ r₁) r =
      (1-α)*(deriv cutUp (2+Real.log (r/r₁)/Λ)*(1/r₁/(r/r₁)/Λ)) := by
    have h := (h4.const_mul (1-α)).const_add α
    exact h.deriv
  have h6 := cutUp_deriv (2+Real.log (r/r₁)/Λ)
  obtain ⟨x,hx⟩ : ∃ x, x = deriv cutUp (2+Real.log (r/r₁)/Λ) := ⟨_,rfl⟩
  rw [← hx] at h5 h6
  have h7 : r*deriv (ampl α Λ r₁) r = (1-α)*x/Λ := by rw [h5]; exact ampl_alg hr h1 hΛ
  rw [h7,abs_div,abs_of_pos hΛ,abs_mul,abs_of_nonneg (sub_nonneg.mpr hα)]
  refine div_le_div_of_nonneg_right ?_ hΛ.le
  calc (1-α)*|x| ≤ 1*cutC := mul_le_mul (by linarith) h6 (abs_nonneg _) one_pos.le
    _ = cutC := one_mul _

theorem ampl_deriv_bound (h1 : 0 < r₁) (hΛ : 1 ≤ Λ) (hα0 : 0 ≤ α) (hα : α ≤ 1) (hr : 0 < r) :
    |ampl α Λ r₁ r+r*deriv (ampl α Λ r₁) r| ≤ ampK := by
  have hC := cutC_ge
  have h2 := ampl_rderiv (Λ := Λ) h1 (by linarith) hα0 hα hr
  have h4 : cutC/Λ ≤ cutC := div_le_self (by linarith) hΛ
  refine (abs_add_le _ _).trans ?_
  have h3 : |ampl α Λ r₁ r| ≤ 1 := by
    rw [abs_of_nonneg (hα0.trans (ampl_ge hα))]; exact ampl_le hα
  unfold ampK
  linarith

end Ampl

/-! ### Smoothness of the strip map -/

namespace mkStep
variable {n N : ℕ} {ν : PL.𝔼 n} {hν : ‖ν‖ = 1} {ε R : ℝ} {hε : 0 < ε} {hε1 : ε ≤ 1/2} {hR : 0 < R}
  {hR1 : R ≤ 1/2}
local notation "𝒮" => mkStep ν hν ε R hε hε1 hR hR1

theorem ctr_smooth : ContDiff ℝ ∞ (𝒮).ctr := by
  have hr : ContDiff ℝ ∞ (fun W : PL.𝔼 n => ⟪ν,W⟫) := contDiff_const.inner ℝ contDiff_id
  have hσ : ContDiff ℝ ∞ (𝒮).σ := contDiff_const.mul (cutDown_smooth.comp (contDiff_id.div_const _))
  exact contDiff_id.add (((hσ.comp hr).mul (contDiff_const.sub hr)).smul contDiff_const)

theorem contDiffAt_map (k : Kernel n) {P U G : PL.𝔼 n → PL.𝔼 N} (hP : LipschitzWith 1 P)
    (hU : LipschitzWith 1 U) {W : PL.𝔼 n} (hW : 0 < ⟪ν,W⟫) (hG : ContDiffAt ℝ ∞ G ((𝒮).ctr W)) :
    ContDiffAt ℝ ∞ ((𝒮).map k P U G) W := by
  have hr : ContDiff ℝ ∞ (fun W : PL.𝔼 n => ⟪ν,W⟫) := contDiff_const.inner ℝ contDiff_id
  have hχ : ContDiff ℝ ∞ (𝒮).χ := (cutUp_smooth.comp (contDiff_id.div_const _)).pow 2
  have hc : ContDiffAt ℝ ∞ (𝒮).ctr W := ctr_smooth.contDiffAt
  have hav {g : PL.𝔼 n → PL.𝔼 N} (hg : LipschitzWith 1 g) :
      ContDiffAt ℝ ∞ (fun W => k.avg g ((𝒮).ctr W) (ε^6*⟪ν,W⟫)) W := by
    have h1 : IsOpen {q : PL.𝔼 n × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
    have h2 : ContDiffAt ℝ ∞ (fun q : PL.𝔼 n × ℝ => k.avg g q.1 q.2) ((𝒮).ctr W,ε^6*⟪ν,W⟫) :=
      (k.contDiffOn_avg hg).contDiffAt (h1.mem_nhds (show 0 < ε^6*⟪ν,W⟫ by positivity))
    exact ContDiffAt.comp (g := fun q : PL.𝔼 n × ℝ => k.avg g q.1 q.2)
      (f := fun W : PL.𝔼 n => ((𝒮).ctr W,ε^6*⟪ν,W⟫)) W h2 (hc.prodMk (contDiff_const.mul hr).contDiffAt)
  have hcore : ContDiffAt ℝ ∞ ((𝒮).core k P U) W :=
    ((((hav hP).const_smul (1-ε^2)).add ((hav hU).const_smul (ε^2))).const_smul (1-R^3))
  exact ((contDiffAt_const.sub (hχ.comp hr).contDiffAt).smul hcore).add
    ((hχ.comp hr).contDiffAt.smul (hG.comp W hc))

end mkStep

/-! ### The strip with all marks -/

namespace StripSetup
variable {d N : ℕ} {ι : Type} [Fintype ι] {X : StripSetup d N ι}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An orthonormal frame normal to the smooth strip. -/
structure Frame (X : StripSetup d N ι) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  b : PL.𝔼 d → H →L[ℝ] PL.𝔼 N
  smooth : ContDiffOn ℝ ∞ b X.Ω
  norm : ∀ W ∈ X.Ω, ∀ h, ‖b W h‖ = ‖h‖
  perp : ∀ W ∈ X.Ω, ∀ z h, ⟪fderiv ℝ X.F W z,b W h⟫ = 0

variable {lam T : ℝ} {s : ℕ} {k : Kernel d} {f : X.Family lam T s} {ε : ℝ}

theorem Family.half_mem (f : X.Family lam T s) (t : X.A) {W : PL.𝔼 d} (hW : W ∈ closedBall t.1 (f.ρs t/2)) :
    W ∈ ball t.1 (f.ρs t) := closedBall_subset_ball (half_lt_self (f.ρs_pos t)) hW

theorem Family.half_Ω (f : X.Family lam T s) (t : X.A) {W : PL.𝔼 d} (hW : W ∈ closedBall t.1 (f.ρs t/2)) :
    W ∈ X.Ω := f.sub (f.ball_sub t (ball_subset_closedBall (f.half_mem t hW)))

namespace Stage
variable (S : Stage k f ε)

/-- The new marks. -/
def V : Finset (PL.𝔼 d) := S.run.verts_finite.toFinset

theorem mem_V {a : PL.𝔼 d} : a ∈ S.V ↔ a ∈ S.run.verts := S.run.verts_finite.mem_toFinset

/-- The strip map with the cut at the height `R`. -/
def fmap (R : ℝ) (hR : 0 < R) (hR1 : R ≤ 1/2) : PL.𝔼 d → PL.𝔼 N :=
  (mkStep X.ν X.unit ε R S.hε S.hε1 hR hR1).map k S.P S.U X.F

/-- Old and new marks. -/
def pts : ι ⊕ S.V → PL.𝔼 d := Sum.elim X.p (fun a => a.1)
def vals : ι ⊕ S.V → PL.𝔼 N := Sum.elim X.q (fun a => S.U a.1)

theorem V_plane {a : PL.𝔼 d} (ha : a ∈ S.V) : ⟪X.ν,a⟫ = 0 := (S.run_H a).mp (S.mem_V.mp ha).1.2.1

theorem V_D {a : PL.𝔼 d} (ha : a ∈ S.V) : a ∈ f.D := by
  rw [← S.run_D]; exact (S.mem_V.mp ha).1.1

theorem pts_plane (s : ι ⊕ S.V) : ⟪X.ν,S.pts s⟫ = 0 := by
  rcases s with i | a
  · exact X.plane i
  · exact S.V_plane a.2

/-- The transverse frame, made orthogonal to the derivative of the strip map. -/
def frame (fr : X.Frame H) (R : ℝ) (hR : 0 < R) (hR1 : R ≤ 1/2) (W : PL.𝔼 d) : H →L[ℝ] PL.𝔼 N :=
  (orthQ (fderiv ℝ (S.fmap R hR hR1) W)).comp (fr.b W)

theorem frame_norm (fr : X.Frame H) {R : ℝ} {hR : 0 < R} {hR1 : R ≤ 1/2} {W : PL.𝔼 d} (hW : W ∈ X.Ω) (h : H) :
    ‖S.frame fr R hR hR1 W h‖ ≤ ‖h‖ :=
  (orthQ_norm_le' _ _).trans (fr.norm W hW h).le

theorem fmap_smooth {R : ℝ} {hR : 0 < R} {hR1 : R ≤ 1/2} {t : X.A} (ht : 4*ε^10 ≤ f.ρs t/2) {W : PL.𝔼 d}
    (hW : W ∈ closedBall t.1 (f.ρs t/2)) (hr : R ≤ 2*⟪X.ν,W⟫) : ContDiffAt ℝ ∞ (S.fmap R hR hR1) W := by
  have hr0 : 0 < ⟪X.ν,W⟫ := by linarith
  refine mkStep.contDiffAt_map k S.lipP S.lipU hr0 ?_
  refine X.smooth_inf.contDiffAt (X.isOpen.mem_nhds (f.sub (f.ball_sub t ?_)))
  have h1 := mkStep.ctr_sub (hν := X.unit) (hε := S.hε) (hε1 := S.hε1) (hR := hR) (hR1 := hR1) (W := W) hr0 hr
  rw [mem_closedBall,dist_eq_norm] at hW ⊢
  have h2 := norm_sub_le_norm_sub_add_norm_sub ((mkStep X.ν X.unit ε R S.hε S.hε1 hR hR1).ctr W) W t.1
  linarith

/-- What is known at a point which is admissible for all marks; `a` is the amplitude and
`am` bounds the angular map. -/
structure AngleOut (R : ℝ) (t : X.A) (W : PL.𝔼 d) (Y : PL.𝔼 N) (D : PL.𝔼 d →L[ℝ] PL.𝔼 N)
    (b : H →L[ℝ] PL.𝔼 N) (T' lam' a am : ℝ) : Prop where
  high : 9/10*R ≤ ⟪X.ν,W⟫
  point : StripPoint S.pts S.vals W Y D b T' lam' (f.J t)
  act : ∃ t' ∈ X.A, ∀ i, ‖Y-X.q i‖ = ‖W-X.p i‖ → ‖X.F t'-X.q i‖ = ‖t'-X.p i‖
  common : ∃ y ∈ closedBall t.1 (f.ϑ t), ∀ a ∈ S.V, ‖Y-S.U a‖ = ‖W-a‖ → ‖S.U y-S.U a‖ = ‖y-a‖
  inactive : 23/20*R ≤ ⟪X.ν,W⟫ → ∀ a ∈ S.V, ‖Y-S.U a‖ < ‖W-a‖
  joint : ∀ (z : PL.𝔼 d) (h : H) (r : ℝ), 0 ≤ r → ‖h‖ ≤ am*r → (z ≠ 0 ∨ 0 < r) →
    ‖D z+a • b h‖^2 < ‖z‖^2+r^2
  base : ∀ (hR : 0 < R) (hR1 : R ≤ 1/2) (z : PL.𝔼 d),
    ‖fderiv ℝ (S.fmap R hR hR1) W z-f.J t z‖ ≤ 3*lam*‖z‖

/-- The contact estimate of `FullOut` for coefficients indexed by the marks. -/
theorem full_slope {R : ℝ} {g : PL.𝔼 d → PL.𝔼 N} {t : X.A} {W : PL.𝔼 d} {D : PL.𝔼 d →L[ℝ] PL.𝔼 N}
    (h : ∀ (I : Finset (ι ⊕ PL.𝔼 d)) (c : ι ⊕ PL.𝔼 d → ℝ), (∀ a, Sum.inr a ∈ I → a ∈ S.V) →
      (∀ s ∈ I, ‖g W-(X.center t).allQ S.U s‖ = ‖W-(X.center t).allP s‖) →
      ∀ z v, z = ∑ s ∈ I, c s • ((X.center t).allP s-W) → v = ∑ s ∈ I, c s • ((X.center t).allQ S.U s-g W) →
        ‖v‖ = ‖z‖ ∧ ‖v-D z‖^2 ≤ T*(‖z‖^2-‖D z‖^2))
    (c : ι ⊕ S.V → ℝ) (hc : ∀ s, c s ≠ 0 → ‖g W-S.vals s‖ = ‖W-S.pts s‖) (z : PL.𝔼 d) (v : PL.𝔼 N)
    (hz : z = ∑ s, c s • (S.pts s-W)) (hv : v = ∑ s, c s • (S.vals s-g W)) :
    ‖v-D z‖^2 ≤ T*(‖z‖^2-‖D z‖^2) := by
  classical
  let em : ι ⊕ S.V ↪ ι ⊕ PL.𝔼 d := (Function.Embedding.refl ι).sumMap (Function.Embedding.subtype _)
  have hP (s) : (X.center t).allP (em s) = S.pts s := by rcases s with i | a <;> rfl
  have hQ (s) : (X.center t).allQ S.U (em s) = S.vals s := by rcases s with i | a <;> rfl
  let I := (Finset.univ.filter fun s => c s ≠ 0).map em
  let c' := Function.extend em c 0
  have hc' (s) : c' (em s) = c s := em.injective.extend_apply _ _ _
  refine (h I c' ?_ ?_ z v ?_ ?_).2
  · intro a ha
    obtain ⟨s,_,hs⟩ := Finset.mem_map.mp ha
    rcases s with i | b
    · exact absurd hs (by intro h; cases h)
    · have : (b : PL.𝔼 d) = a := Sum.inr.inj hs
      rw [← this]; exact b.2
  · intro x hx
    obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp hx
    rw [hP,hQ]; exact hc s (Finset.mem_filter.mp hs).2
  · rw [hz,Finset.sum_map]
    simp only [hc',hP]
    refine (Finset.sum_filter_of_ne ?_).symm
    intro s _ h h0; exact h (by rw [h0,zero_smul])
  · rw [hv,Finset.sum_map]
    simp only [hc',hQ]
    refine (Finset.sum_filter_of_ne ?_).symm
    intro s _ h h0; exact h (by rw [h0,zero_smul])

set_option maxHeartbeats 2000000 in
/-- Near the cut a small constant amplitude is harmless. -/
theorem low_angle (fr : X.Frame H) (hT : 0 < T) (hlam : 0 < lam) (hlam2 : 32*lam ≤ 1)
    (hctr : ∀ t ∈ f.cen, 4*ε^10 ≤ f.ρs t/2) :
    ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ (hR : 0 < R) (hR1 : R ≤ 1/2), ∃ α₀ > 0, ∀ t ∈ f.cen, ∀ α, 0 ≤ α → α ≤ α₀ →
      ∀ W ∈ closedBall t.1 (f.ρs t/2), 17/20*R ≤ ⟪X.ν,W⟫ → ⟪X.ν,W⟫ ≤ 1 →
      ∀ (v₀ : H) (L : PL.𝔼 d →L[ℝ] H), ‖v₀‖ ≤ 1 → ‖L‖ ≤ 1 →
      ∀ Y, Y = S.fmap R hR hR1 W+(⟪X.ν,W⟫*α) • S.frame fr R hR hR1 W v₀ →
      (∀ s, ‖Y-S.vals s‖ ≤ ‖W-S.pts s‖) →
      S.AngleOut R t W Y (angD (S.fmap R hR hR1) (S.frame fr R hR hR1) X.ν (⟪X.ν,W⟫*α) α v₀ L W)
        (S.frame fr R hR hR1 W) (2*T) (4*lam) α 1 := by
  filter_upwards [S.full] with R hfull hR hR1
  refine finset_unif f.cen fun t ht => ?_
  let K := closedBall t.1 (f.ρs t/2) ∩ {W : PL.𝔼 d | 17/20*R ≤ ⟪X.ν,W⟫ ∧ ⟪X.ν,W⟫ ≤ 1}
  have hKc : Continuous fun W : PL.𝔼 d => ⟪X.ν,W⟫ := continuous_const.inner continuous_id
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    ((isClosed_le continuous_const hKc).inter (isClosed_le hKc continuous_const))
  suffices h : ∃ e > 0, ∀ W ∈ K, ∀ α, 0 ≤ α → α ≤ e → ∀ (v₀ : H) (L : PL.𝔼 d →L[ℝ] H), ‖v₀‖ ≤ 1 → ‖L‖ ≤ 1 →
      ∀ Y, Y = S.fmap R hR hR1 W+(⟪X.ν,W⟫*α) • S.frame fr R hR hR1 W v₀ →
      (∀ s, ‖Y-S.vals s‖ ≤ ‖W-S.pts s‖) →
      S.AngleOut R t W Y (angD (S.fmap R hR hR1) (S.frame fr R hR hR1) X.ν (⟪X.ν,W⟫*α) α v₀ L W)
        (S.frame fr R hR hR1 W) (2*T) (4*lam) α 1 by
    obtain ⟨e,he,h⟩ := h
    exact ⟨e,he,fun α h0 h1 W hW h2 h3 => h W ⟨hW,h2,h3⟩ α h0 h1⟩
  refine compact_unif hK fun W₀ hW₀ => ?_
  set r₀ := ⟪X.ν,W₀⟫ with hr₀
  have hr₀1 : 17/20*R ≤ r₀ := hW₀.2.1
  have hr₀0 : 0 < r₀ := by linarith
  have hsm := S.fmap_smooth (hR := hR) (hR1 := hR1) (hctr t ht) hW₀.1 (by linarith)
  have hWΩ := f.half_Ω t hW₀.1
  have hYf {W : PL.𝔼 d} (hW : W ∈ K) {α : ℝ} (h0 : 0 ≤ α) {v₀ : H} (hv₀ : ‖v₀‖ ≤ 1) :
      ‖(⟪X.ν,W⟫*α) • S.frame fr R hR hR1 W v₀‖ ≤ α := by
    have h1 : 0 ≤ ⟪X.ν,W⟫ := by have := hW.2.1; linarith
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg h1 h0)]
    have h2 := (S.frame_norm fr (hR := hR) (hR1 := hR1) (f.half_Ω t hW.1) v₀).trans hv₀
    calc _ ≤ (1*α)*1 := mul_le_mul (mul_le_mul_of_nonneg_right hW.2.2 h0) h2 (norm_nonneg _) (by linarith)
      _ = α := by ring
  by_cases hadm : ∀ s, ‖S.fmap R hR hR1 W₀-S.vals s‖ ≤ ‖W₀-S.pts s‖
  swap
  · push_neg at hadm
    obtain ⟨s,hs⟩ := hadm
    obtain ⟨e,he,h1⟩ := violated_near hsm.continuousAt hs
    refine ⟨e,he,fun W hW hWK α h0 h2 v₀ L hv₀ hL Y hY hYa => ?_⟩
    refine absurd (hYa s) (not_le.mpr (h1 W hW Y ?_))
    rw [hY,add_sub_cancel_left]; exact (hYf hWK h0 hv₀).trans h2
  have hO := (hfull hR hR1 t ht W₀ (f.half_mem t hW₀.1) hr₀1 (fun i => hadm (Sum.inl i))
    (fun a ha => hadm (Sum.inr ⟨a,S.mem_V.mpr ha⟩))).1
  obtain ⟨D,hD,hDs,hDc,hDJ⟩ := hO.deriv
  have hfd : fderiv ℝ (S.fmap R hR hR1) W₀ = D := hD.fderiv
  have hinj : Function.Injective (fderiv ℝ (S.fmap R hR hR1) W₀) := by
    rw [hfd]; exact injective_of_near (l := 2*lam) (by linarith) (hDJ _ rfl)
  obtain ⟨g,hg,hg1,hgD⟩ := gap_of_strict D hDs
  have hB : ContDiffAt ℝ 1 (S.frame fr R hR hR1) W₀ :=
    (contDiffAt_orthQ (hsm.fderiv_right (m := 1) (by simp)) hinj).clm_comp
      ((fr.smooth.contDiffAt (X.isOpen.mem_nhds hWΩ)).of_le (by simp))
  obtain ⟨e,he,hang⟩ := angle_local (H := H) (p := S.pts) (q := S.vals) (J := f.J t) X.unit S.pts_plane
    (hsm.of_le (by simp)) hB
    (by filter_upwards [X.isOpen.mem_nhds hWΩ] with W hW using S.frame_norm fr hW)
    (((-1)/r₀) • innerSL ℝ X.ν) (T := T) (lam := 2*lam) hg hg1 hT (by linarith)
    (fun s _ => by
      change (-1)/r₀*⟪X.ν,S.pts s-W₀⟫ = 1
      rw [inner_sub_right,S.pts_plane,← hr₀]; field_simp; ring)
    (by rw [hfd]; exact hgD)
    (fun s s' h h' => by
      have h1 := hO.rigid (Sum.map id Subtype.val s) (Sum.map id Subtype.val s')
        (by rintro a ha
            rcases s with i | b
            · cases ha
            · cases ha; exact b.2)
        (by rintro a ha
            rcases s' with i | b
            · cases ha
            · cases ha; exact b.2)
      rcases s with i | a <;> rcases s' with j | b <;> exact h1 h h')
    (fun c hc z v hz hv => by
      rw [hfd]
      exact S.full_slope (R := R) (g := S.fmap R hR hR1) (t := t) hDc c hc z v hz hv)
    (fun z h => by rw [real_inner_comm]; exact inner_orthQ hinj _ z)
    (fun h => by
      have q1 := fr.norm W₀ hWΩ h
      have q2 := orthQ_low hinj (w := fr.b W₀ h) (c := 4*lam) (by linarith) (by linarith) (fun z => by
        have p1 := fr.perp W₀ hWΩ z h
        have p2 : ⟪fderiv ℝ (S.fmap R hR hR1) W₀ z,fr.b W₀ h⟫ =
            ⟪fderiv ℝ (S.fmap R hR hR1) W₀ z-fderiv ℝ X.F W₀ z,fr.b W₀ h⟫ := by
          rw [inner_sub_left,p1,sub_zero]
        rw [p2]
        refine (abs_real_inner_le_norm _ _).trans ?_
        have p3 := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (S.fmap R hR hR1) W₀ z) (f.J t z)
          (fderiv ℝ X.F W₀ z)
        have p4 : ‖fderiv ℝ (S.fmap R hR hR1) W₀ z-f.J t z‖ ≤ 2*lam*‖z‖ := by
          rw [hfd]; exact hDJ _ rfl z
        have p5 := f.J_near t W₀ (f.half_mem t hW₀.1) z
        rw [norm_sub_rev] at p5
        have p6 := mul_le_mul_of_nonneg_right (p3.trans (add_le_add p4 p5)) (norm_nonneg (fr.b W₀ h))
        linarith) (fun z => by
        have p4 : ‖fderiv ℝ (S.fmap R hR hR1) W₀ z-f.J t z‖ ≤ 2*lam*‖z‖ := by
          rw [hfd]; exact hDJ _ rfl z
        have p5 := norm_sub_norm_le (f.J t z) (fderiv ℝ (S.fmap R hR hR1) W₀ z)
        rw [norm_sub_rev,(f.J t).norm_map] at p5
        have p6 : 2*lam*‖z‖ ≤ 1/2*‖z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
        linarith)
      rw [q1] at q2
      exact q2)
    (by rw [hfd]; exact hDJ _ rfl)
  obtain ⟨e₁,he₁,hinj₁⟩ := Metric.eventually_nhds_iff_ball.mp ((hsm.fderiv_right (m := 1)
    (by simp)).continuousAt.eventually (ball_mem_nhds _ hlam))
  refine ⟨min (min (min e e₁) (R/20)) (min (g/8) (2*lam/16)),lt_min (lt_min (lt_min he he₁) (by positivity))
    (lt_min (by positivity) (by positivity)),?_⟩
  intro W hW hWK α h0 hα v₀ L hv₀ hL Y hY hYa
  have m1 : α ≤ e := hα.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have m2 : α ≤ g/8 := hα.trans ((min_le_right _ _).trans (min_le_left _ _))
  have m3 : α ≤ 2*lam/16 := hα.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr0 : 0 ≤ ⟪X.ν,W⟫ := by have := hWK.2.1; linarith
  have hrα : ⟪X.ν,W⟫*α ≤ α := mul_le_of_le_one_left h0 hWK.2.2
  have hWr : |⟪X.ν,W⟫-r₀| < R/20 := by
    have h1 := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hW
    simp only [mem_ball,dist_eq_norm] at h1
    have h2 := abs_real_inner_le_norm X.ν (W-W₀)
    rw [X.unit,one_mul,inner_sub_right] at h2
    exact h2.trans_lt h1
  obtain ⟨hWr1,hWr2⟩ := abs_lt.mp hWr
  obtain ⟨hct,hgp,hpt⟩ := hang α h0 m2 m3 W (ball_subset_ball (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)) hW)
    hr0 (by rw [mul_comm]; exact hrα.trans m1) v₀ L (⟪X.ν,W⟫*α) α hv₀ hL
    (by rw [abs_of_nonneg (mul_nonneg hr0 h0)]; exact hrα.trans m1)
    (by rw [abs_of_nonneg h0]; exact mul_le_of_le_one_right h0 hv₀) Y hY
  have hh := hO.high
  change 19/20*R ≤ r₀ at hh
  have hα1 : α ≤ 1/8 := m2.trans (by linarith)
  refine ⟨by linarith,hpt.mono le_rfl (by linarith),⟨t.1,t.2,fun i hi => hO.act i (hct (Sum.inl i) hi)⟩,?_,?_,
    fun z h r hr hh hne => joint_of_gap (g := g/4) (am := 1) (by positivity) (by linarith) hgp
      (S.frame_norm fr (hR := hR) (hR1 := hR1) (f.half_Ω t hWK.1)) h0
      (by rw [mul_one]; nlinarith [mul_self_le_mul_self h0 m2,mul_nonneg hg.le (sub_nonneg.mpr hg1)])
      z h r hr hh hne,
    fun _ _ z => by
      have q1 := hinj₁ W (ball_subset_ball (((min_le_left _ _).trans (min_le_left _ _)).trans
        (min_le_right _ _)) hW)
      simp only [mem_ball,dist_eq_norm] at q1
      have q2 := ((fderiv ℝ (S.fmap R hR hR1) W-fderiv ℝ (S.fmap R hR hR1) W₀).le_opNorm z).trans
        (mul_le_mul_of_nonneg_right q1.le (norm_nonneg z))
      have q3 : ‖fderiv ℝ (S.fmap R hR hR1) W₀ z-f.J t z‖ ≤ 2*lam*‖z‖ := by rw [hfd]; exact hDJ _ rfl z
      have q4 := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (S.fmap R hR hR1) W z)
        (fderiv ℝ (S.fmap R hR hR1) W₀ z) (f.J t z)
      change ‖fderiv ℝ (S.fmap R hR hR1) W z-fderiv ℝ (S.fmap R hR hR1) W₀ z‖ ≤ _ at q2
      linarith⟩
  · obtain ⟨y,hy,h1⟩ := hO.common
    exact ⟨y,hy,fun a ha h => h1 a ((S.run.verts_finite.mem_toFinset).mpr (S.mem_V.mp ha))
      (hct (Sum.inr ⟨a,ha⟩) h)⟩
  · intro h a ha
    refine lt_of_le_of_ne (hYa (Sum.inr ⟨a,ha⟩)) fun h1 => ?_
    exact (hO.inactive (by change 11/10*R ≤ r₀; linarith) a
      ((S.run.verts_finite.mem_toFinset).mpr (S.mem_V.mp ha))).ne (hct (Sum.inr ⟨a,ha⟩) h1)

end Stage

set_option maxHeartbeats 2000000 in
/-- For the smooth strip an amplitude which is small relative to the metric gap is
harmless near the face plane. -/
theorem Family.high_angle (f : X.Family lam T s) (fr : X.Frame H) (hT : 0 < T) (hηT : X.η^2 ≤ T)
    (hlam : 0 < lam) {am : ℝ} (ham0 : 0 ≤ am) (ham1 : am ≤ 1) (hK1 : ampK*am ≤ X.gap/8)
    (hK2 : ampK*am ≤ 2*lam/16) :
    ∃ r₀ > 0, ∀ t ∈ f.cen, ∀ r, 0 ≤ r → r ≤ r₀ → ∀ W ∈ closedBall t.1 (f.ρs t/2), ⟪X.ν,W⟫ = r →
      ∀ (v₀ : H) (L : PL.𝔼 d →L[ℝ] H) (ρ κ : ℝ), ‖v₀‖ ≤ am → ‖L‖ ≤ 1 → |ρ| ≤ r → |κ| ≤ ampK →
      ∀ Y, Y = X.F W+ρ • fr.b W v₀ → (∀ i, ‖Y-X.q i‖ ≤ ‖W-X.p i‖) →
      (∃ t' ∈ X.A, ∀ i, ‖Y-X.q i‖ = ‖W-X.p i‖ → ‖X.F t'-X.q i‖ = ‖t'-X.p i‖) ∧
      (∀ z, ‖angD X.F fr.b X.ν ρ κ v₀ L W z‖ ≤ (1-X.gap/4)*‖z‖) ∧
      StripPoint X.p X.q W Y (angD X.F fr.b X.ν ρ κ v₀ L W) (fr.b W) (2*T) (4*lam) (f.J t) := by
  classical
  refine finset_unif f.cen fun t ht => ?_
  suffices h : ∃ e > 0, ∀ W ∈ closedBall t.1 (f.ρs t/2), ∀ r, 0 ≤ r → r ≤ e → ⟪X.ν,W⟫ = r →
      ∀ (v₀ : H) (L : PL.𝔼 d →L[ℝ] H) (ρ κ : ℝ), ‖v₀‖ ≤ am → ‖L‖ ≤ 1 → |ρ| ≤ r → |κ| ≤ ampK →
      ∀ Y, Y = X.F W+ρ • fr.b W v₀ → (∀ i, ‖Y-X.q i‖ ≤ ‖W-X.p i‖) →
      (∃ t' ∈ X.A, ∀ i, ‖Y-X.q i‖ = ‖W-X.p i‖ → ‖X.F t'-X.q i‖ = ‖t'-X.p i‖) ∧
      (∀ z, ‖angD X.F fr.b X.ν ρ κ v₀ L W z‖ ≤ (1-X.gap/4)*‖z‖) ∧
      StripPoint X.p X.q W Y (angD X.F fr.b X.ν ρ κ v₀ L W) (fr.b W) (2*T) (4*lam) (f.J t) by
    obtain ⟨e,he,h⟩ := h
    exact ⟨e,he,fun r h0 h1 W hW => h W hW r h0 h1⟩
  refine compact_unif (isCompact_closedBall _ _) fun W₀ hW₀ => ?_
  have hWΩ := f.half_Ω t hW₀
  have hsm : ContDiffAt ℝ ∞ X.F W₀ := X.smooth_inf.contDiffAt (X.isOpen.mem_nhds hWΩ)
  by_cases hν0 : ⟪X.ν,W₀⟫ = 0
  swap
  · refine ⟨|⟪X.ν,W₀⟫|/2,half_pos (abs_pos.mpr hν0),fun W hW _ r h0 h1 h2 => ?_⟩
    exfalso
    simp only [mem_ball,dist_eq_norm] at hW
    have h3 := abs_real_inner_le_norm X.ν (W-W₀)
    rw [X.unit,one_mul,inner_sub_right,h2] at h3
    have h4 := abs_sub_abs_le_abs_sub ⟪X.ν,W₀⟫ r
    rw [abs_sub_comm,abs_of_nonneg h0] at h4
    linarith
  have hYf {W : PL.𝔼 d} (hW : W ∈ closedBall t.1 (f.ρs t/2)) {v₀ : H} (hv₀ : ‖v₀‖ ≤ am) {ρ r : ℝ}
      (hρ : |ρ| ≤ r) : ‖ρ • fr.b W v₀‖ ≤ r := by
    rw [norm_smul,Real.norm_eq_abs,fr.norm W (f.half_Ω t hW)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hv₀.trans ham1)).trans hρ
  by_cases hadm : ∀ i, ‖X.F W₀-X.q i‖ ≤ ‖W₀-X.p i‖
  swap
  · push_neg at hadm
    obtain ⟨i,hi⟩ := hadm
    obtain ⟨e,he,h1⟩ := violated_near hsm.continuousAt hi
    refine ⟨e,he,fun W hW hWK r h0 h2 _ v₀ L ρ κ hv₀ hL hρ _ Y hY hYa => ?_⟩
    refine absurd (hYa i) (not_le.mpr (h1 W hW Y ?_))
    rw [hY,add_sub_cancel_left]; exact (hYf hWK hv₀ hρ).trans h2
  have hA : W₀ ∈ X.A := f.comp W₀ (f.ball_sub t (ball_subset_closedBall (f.half_mem t hW₀))) hν0 hadm
  let t₀ : X.A := ⟨W₀,hA⟩
  have htan := X.center_tangent t₀
  have hsp := X.strict W₀ hWΩ
  have hdef (z) : 0 ≤ ‖z‖^2-‖fderiv ℝ X.F W₀ z‖^2 := by
    have := hsp z
    have := mul_nonneg X.gap_pos.le (sq_nonneg ‖z‖)
    linarith
  obtain ⟨ell,hell⟩ := X.functional W₀ hA
  obtain ⟨e,he,hang⟩ := angle_local (H := H) (p := X.p) (q := X.q) (J := f.J t) X.unit X.plane
    (hsm.of_le (by simp)) ((fr.smooth.contDiffAt (X.isOpen.mem_nhds hWΩ)).of_le (by simp))
    (by filter_upwards [X.isOpen.mem_nhds hWΩ] with W hW h using (fr.norm W hW h).le)
    (LinearMap.toContinuousLinearMap ell) (T := T) (lam := 2*lam) X.gap_pos X.gap_le hT (by linarith)
    (fun i hi => hell i hi) hsp (fun i j hi hj => X.rigid W₀ hA i j hi hj)
    (fun c hc z v hz hv => by
      have h1 : v = (X.center t₀).V z := by
        rw [hz,hv,map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul]
        by_cases h0 : c i = 0
        · rw [h0,zero_smul,zero_smul]
        · have h9 : (X.center t₀).V (X.p i-W₀) = X.q i-X.F W₀ := (X.center t₀).V_eq i (hc i h0)
          rw [h9]
      have h2 : z ∈ (X.center t₀).span := by
        rw [hz]
        refine Submodule.sum_mem _ fun i _ => ?_
        by_cases h0 : c i = 0
        · rw [h0,zero_smul]; exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hc i h0,rfl⟩)
      rw [h1]
      exact (htan.slope z h2).trans (mul_le_mul_of_nonneg_right hηT (hdef z)))
    (fun z h => fr.perp W₀ hWΩ z h) (fun h => by rw [fr.norm W₀ hWΩ]; linarith [norm_nonneg h])
    (f.J_near t W₀ (f.half_mem t hW₀))
  have hK0 : 0 ≤ ampK*am := mul_nonneg (by linarith [ampK_ge]) ham0
  refine ⟨e,he,fun W hW hWK r h0 h1 hr v₀ L ρ κ hv₀ hL hρ hκ Y hY hYa => ?_⟩
  obtain ⟨hct,hgp,hpt⟩ := hang (ampK*am) hK0 hK1 hK2 W hW (by rw [hr]; exact h0) (by
      rw [hr]
      exact (mul_le_of_le_one_left h0 (by linarith [X.gap_le])).trans h1) v₀ L ρ κ (hv₀.trans ham1) hL
    (hρ.trans h1) (mul_le_mul hκ hv₀ (norm_nonneg _) (by linarith [ampK_ge])) Y hY
  exact ⟨⟨W₀,hA,hct⟩,hgp,hpt.mono le_rfl (by linarith)⟩

/-- Away from the plane the smooth strip is far from contact with points of the plane. -/
theorem Family.new_far (f : X.Family lam T s) : ∃ r₀ > 0, ∀ t ∈ f.cen, ∀ r, 0 ≤ r → r ≤ r₀ →
    ∀ W ∈ closedBall t.1 (f.ρs t/2), ⟪X.ν,W⟫ = r → ∀ a ∈ f.D, ⟪X.ν,a⟫ = 0 →
      ‖X.F W-X.F a‖+X.gap/4*r ≤ ‖W-a‖ := by
  refine finset_unif f.cen fun t _ => ?_
  have hc : 0 < 1-X.c := sub_pos.mpr X.c_lt
  have hρ := f.ρs_pos t
  have hg := X.gap_pos
  have hg1 := X.gap_le
  refine ⟨(1-X.c)*(f.ρs t/2),by positivity,fun r h0 h1 W hW hr a ha hνa => ?_⟩
  have h2 : r ≤ ‖W-a‖ := by
    have h := abs_real_inner_le_norm X.ν (W-a)
    rw [X.unit,one_mul,inner_sub_right,hr,hνa,sub_zero,abs_of_nonneg h0] at h
    exact h
  have h3 : X.gap/4*r ≤ X.gap/4*‖W-a‖ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hbΩ : ball t.1 (f.ρs t) ⊆ X.Ω := (ball_subset_closedBall.trans (f.ball_sub t)).trans f.sub
  by_cases hab : a ∈ ball t.1 (f.ρs t)
  · have h4 := (convex_ball t.1 (f.ρs t)).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
      (f := X.F) (f' := fderiv ℝ X.F) (C := 1-X.gap/2)
      (fun y hy => (((X.smooth.contDiffAt (X.isOpen.mem_nhds (hbΩ hy))).differentiableAt
        (by norm_num)).hasFDerivAt).hasFDerivWithinAt)
      (fun y hy => ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun z => by
        refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (by linarith) (norm_nonneg z)) |>.2
        refine (X.strict y (hbΩ hy) z).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg X.gap]) (sq_nonneg _)) hab (f.half_mem t hW)
    have h5 : X.gap/4*‖W-a‖ ≤ X.gap/2*‖W-a‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  · have h4 := X.short W (f.half_Ω t hW) a (f.sub ha)
    rw [dist_eq_norm,dist_eq_norm] at h4
    have h5 : f.ρs t/2 ≤ ‖W-a‖ := by
      rw [mem_ball,not_lt,dist_eq_norm] at hab
      rw [mem_closedBall,dist_eq_norm] at hW
      have h6 := norm_sub_le_norm_sub_add_norm_sub a W t.1
      rw [norm_sub_rev a W] at h6
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hc.le
    have h7 : X.gap/4*r ≤ r := mul_le_of_le_one_left h0 (by linarith)
    linarith

set_option maxHeartbeats 2000000 in
/-- The strip map with its angular term, for all marks. -/
theorem Family.exists_angle (f : X.Family lam T s) (k : Kernel d) (fr : X.Frame H) (hT : 0 < T) (hηT : X.η^2 ≤ T)
    (hlam : 0 < lam) (hlam2 : 32*lam ≤ 1) {am : ℝ} (ham0 : 0 ≤ am) (ham1 : am ≤ 1)
    (hK1 : ampK*am ≤ X.gap/8) (hK2 : ampK*am ≤ 2*lam/16) :
    ∃ r₀ > 0, r₀ ≤ 1 ∧ ∀ Λ, 1 ≤ Λ → ∀ r₁, 0 < r₁ → r₁ ≤ r₀ → ∃ ε₁ > 0, ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ S : Stage k f ε,
      ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ (hR : 0 < R) (hR1 : R ≤ 1/2), ∀ᶠ α in 𝓝[>] (0:ℝ), ∀ t ∈ f.cen,
      ∀ W ∈ closedBall t.1 (f.ρs t/2), 17/20*R ≤ ⟪X.ν,W⟫ → ⟪X.ν,W⟫ ≤ r₀ →
      ∀ (v₀ : H) (L : PL.𝔼 d →L[ℝ] H), ‖v₀‖ ≤ am → ‖L‖ ≤ 1 →
      ∀ Y, Y = S.fmap R hR hR1 W+(⟪X.ν,W⟫*ampl α Λ r₁ ⟪X.ν,W⟫) • S.frame fr R hR hR1 W v₀ →
      (∀ s, ‖Y-S.vals s‖ ≤ ‖W-S.pts s‖) →
      S.AngleOut R t W Y (angD (S.fmap R hR hR1) (S.frame fr R hR hR1) X.ν
          (⟪X.ν,W⟫*ampl α Λ r₁ ⟪X.ν,W⟫) (ampl α Λ r₁ ⟪X.ν,W⟫+⟪X.ν,W⟫*deriv (ampl α Λ r₁) ⟪X.ν,W⟫) v₀ L W)
        (S.frame fr R hR hR1 W) (2*T) (4*lam) (ampl α Λ r₁ ⟪X.ν,W⟫) am := by
  classical
  obtain ⟨r₂,hr₂,hhigh⟩ := f.high_angle fr hT hηT hlam ham0 ham1 hK1 hK2
  obtain ⟨r₃,hr₃,hfar⟩ := f.new_far
  have hg := X.gap_pos
  have hamg : am ≤ X.gap/8 := (le_mul_of_one_le_left ham0 ampK_ge).trans hK1
  refine ⟨min 1 (min r₂ r₃),lt_min one_pos (lt_min hr₂ hr₃),min_le_left _ _,fun Λ hΛ r₁ hr₁ hr₁0 => ?_⟩
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨r₄,hr₄,hr₄e⟩ : ∃ r₄ > 0, r₄ = r₁*Real.exp (-Λ) := ⟨_,mul_pos hr₁ (Real.exp_pos _),rfl⟩
  obtain ⟨ε₁,hε₁,hsmall⟩ := exists_small
    (p := fun ε => (4*ε^8 < r₄ ∧ ε^12 < X.gap/2) ∧ ∀ t ∈ f.cen, 4*ε^10 < f.ρs t/2) (by
      have q1 := small_eventually (fun x => 4*x^8) (by fun_prop) (by simp) hr₄
      have q2 := small_eventually (fun x => x^12) (by fun_prop) (by simp) (half_pos hg)
      exact (q1.and q2).and ((Finset.eventually_all f.cen).mpr fun t _ =>
        small_eventually (fun x => 4*x^10) (by fun_prop) (by simp) (half_pos (f.ρs_pos t))))
  refine ⟨ε₁,hε₁,fun ε hε hεε S => ?_⟩
  obtain ⟨⟨v1,v2⟩,v3⟩ := hsmall ε hε hεε
  have hε8 : 0 < ε^8 := by positivity
  have hRe : ∀ᶠ R in 𝓝[>] (0:ℝ), R < r₄ := small_eventually (fun R => R) continuous_id rfl hr₄
  filter_upwards [S.low_angle fr hT hlam hlam2 (fun t ht => (v3 t ht).le),hRe] with R hlow hRr hR hR1
  obtain ⟨α₀,hα₀,hlow⟩ := hlow hR hR1
  have hα1 : ∀ᶠ α in 𝓝[>] (0:ℝ), α < min α₀ 1 :=
    small_eventually (fun R => R) continuous_id rfl (lt_min hα₀ one_pos)
  filter_upwards [hα1,self_mem_nhdsWithin] with α hαm hαp t ht W hW hRW hWr v₀ L hv₀ hL Y hY hYa
  have hα0 : 0 ≤ α := le_of_lt hαp
  have hα1 : α ≤ 1 := hαm.le.trans (min_le_right _ _)
  have hr0 : 0 < ⟪X.ν,W⟫ := by linarith
  rcases le_or_gt ⟪X.ν,W⟫ r₄ with h | h
  · rw [hr₄e] at h
    rw [ampl_low hr₁ hΛ0 hr0 h] at hY
    rw [ampl_low hr₁ hΛ0 hr0 h,ampl_deriv_low hr₁ hΛ0 hα1 hr0 h,mul_zero,add_zero]
    have q := hlow t ht α hα0 (hαm.le.trans (min_le_left _ _)) W hW hRW (hWr.trans (min_le_left _ _)) v₀ L
      (hv₀.trans ham1) hL Y hY hYa
    have hj := q.joint
    exact { q with
      joint := fun z h' r hr hh hne => hj z h' r hr (hh.trans (mul_le_mul_of_nonneg_right ham1 hr)) hne }
  · have hWΩ := f.half_Ω t hW
    have h4 : 4*ε^8 < ⟪X.ν,W⟫ := v1.trans h
    have hO : IsOpen {W : PL.𝔼 d | 4*ε^8 < ⟪X.ν,W⟫} :=
      isOpen_lt continuous_const (continuous_const.inner continuous_id)
    have hfe {W : PL.𝔼 d} (h : 4*ε^8 < ⟪X.ν,W⟫) : S.fmap R hR hR1 =ᶠ[𝓝 W] X.F := by
      filter_upwards [hO.mem_nhds h] with W' h'
      exact mkStep.map_top (hν := X.unit) (hε := S.hε) (hε1 := S.hε1) (hR := hR) (hR1 := hR1) k S.P S.U X.F
        (le_of_lt h')
    have hBe {W : PL.𝔼 d} (h : 4*ε^8 < ⟪X.ν,W⟫) (hW : W ∈ X.Ω) : S.frame fr R hR hR1 W = fr.b W := by
      ext1 x
      change orthQ (fderiv ℝ (S.fmap R hR hR1) W) (fr.b W x) = _
      rw [(hfe h).fderiv_eq]
      exact orthQ_fix fun z => fr.perp W hW z x
    have hBe' : S.frame fr R hR hR1 =ᶠ[𝓝 W] fr.b := by
      filter_upwards [hO.mem_nhds h4,X.isOpen.mem_nhds hWΩ] with W' h1 h2 using hBe h1 h2
    have hD (ρ κ) : angD (S.fmap R hR hR1) (S.frame fr R hR hR1) X.ν ρ κ v₀ L W =
        angD X.F fr.b X.ν ρ κ v₀ L W := by
      unfold angD
      rw [(hfe h4).fderiv_eq,hBe'.fderiv_eq,hBe h4 hWΩ]
    rw [(hfe h4).self_of_nhds,hBe h4 hWΩ] at hY
    rw [hD,hBe h4 hWΩ]
    have ha0 : 0 ≤ ampl α Λ r₁ ⟪X.ν,W⟫ := hα0.trans (ampl_ge hα1)
    have ha1 : ampl α Λ r₁ ⟪X.ν,W⟫ ≤ 1 := ampl_le hα1
    have hρ : |⟪X.ν,W⟫*ampl α Λ r₁ ⟪X.ν,W⟫| ≤ ⟪X.ν,W⟫ := by
      rw [abs_of_nonneg (mul_nonneg hr0.le ha0)]; exact mul_le_of_le_one_right hr0.le ha1
    obtain ⟨hact,hgp,hpt⟩ := hhigh t ht ⟪X.ν,W⟫ hr0.le (hWr.trans ((min_le_right _ _).trans (min_le_left _ _)))
      W hW rfl v₀ L _ _ hv₀ hL hρ (ampl_deriv_bound hr₁ hΛ hα0 hα1 hr0) Y hY (fun i => hYa (Sum.inl i))
    have hnew (a) (ha : a ∈ S.V) : ‖Y-S.U a‖ < ‖W-a‖ := by
      have q1 := hfar t ht ⟪X.ν,W⟫ hr0.le (hWr.trans ((min_le_right _ _).trans (min_le_right _ _))) W hW rfl
        a (S.V_D ha) (S.V_plane ha)
      have q2 := S.close a (S.V_D ha)
      have q3 : ‖Y-X.F W‖ ≤ X.gap/8*⟪X.ν,W⟫ := by
        rw [hY,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,fr.norm W hWΩ]
        calc _ ≤ ⟪X.ν,W⟫*am := mul_le_mul hρ hv₀ (norm_nonneg _) hr0.le
          _ ≤ ⟪X.ν,W⟫*(X.gap/8) := mul_le_mul_of_nonneg_left hamg hr0.le
          _ = _ := mul_comm _ _
      have q4 : ε^20 < X.gap/8*⟪X.ν,W⟫ := by
        have e1 : ε^20 = ε^12*ε^8 := by ring
        rw [e1]
        calc _ < X.gap/2*ε^8 := mul_lt_mul_of_pos_right v2 hε8
          _ = X.gap/8*(4*ε^8) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h4.le (by positivity)
      have q5 := norm_sub_le_norm_sub_add_norm_sub Y (X.F W) (S.U a)
      have q6 := norm_sub_le_norm_sub_add_norm_sub (X.F W) (X.F a) (S.U a)
      rw [norm_sub_rev (X.F a)] at q6
      linarith
    exact ⟨by linarith,hpt.sum fun a => hnew a.1 a.2,hact,
      ⟨t.1,mem_closedBall_self (f.ϑ_pos t).le,fun a ha h => absurd h (hnew a ha).ne⟩,fun _ => hnew,
      fun z h' r hr hh hne => joint_of_gap (g := X.gap/4) (am := am) (by positivity) (by linarith [X.gap_le])
        hgp (fun h => (fr.norm W hWΩ h).le) ha0 (by
          have p1 : ampl α Λ r₁ ⟪X.ν,W⟫*am ≤ X.gap/8 := (mul_le_of_le_one_left ham0 ha1).trans hamg
          nlinarith [mul_self_le_mul_self (mul_nonneg ha0 ham0) p1,
            mul_nonneg hg.le (sub_nonneg.mpr X.gap_le)]) z h' r hr hh hne,
      fun _ _ z => by
        rw [(hfe h4).fderiv_eq]
        have q1 := f.J_near t W (f.half_mem t hW) z
        have q2 := mul_nonneg hlam.le (norm_nonneg z)
        linarith⟩

end StripSetup
end PL
