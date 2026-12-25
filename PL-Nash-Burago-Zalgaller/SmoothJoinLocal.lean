module

public import Lemma2Local
public import SkeletonState

@[expose] public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace PL
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Strict differentiability of a parameterized VI, with coercive vertical
derivative at the center, suffices for local solvability. The derivative
of the remainder vanishes at the center, so its local Lipschitz constant
can be chosen smaller than the coercivity constant. -/
theorem local_vi_of_strictDeriv
    (C : Set H) (hCconv : Convex ℝ C) (hCclosed : IsClosed C)
    (F : E → H → H) (x₀ : E) (a₀ : H) (ha₀ : a₀ ∈ C)
    (D : E × H →L[ℝ] H)
    (hD : HasStrictFDerivAt (fun z : E × H => F z.1 z.2) D (x₀,a₀))
    (hF0 : F x₀ a₀ = 0)
    (μ : ℝ) (hμ : 0 < μ)
    (hcoer : ∀ v : H, μ * ‖v‖^2 ≤ inner ℝ (D (0,v)) v)
    (r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃ δ > 0, ∃ sol : E → H, sol x₀ = a₀ ∧
      ContinuousOn sol (ball x₀ δ) ∧
      ∀ x ∈ ball x₀ δ, sol x ∈ C ∩ ball a₀ r₀ ∧
        ∀ u ∈ C, 0 ≤ inner ℝ (F x (sol x)) (u-sol x) := by
  let R : E × H → H := (fun z => F z.1 z.2) - (D : E × H → H)
  have hR : HasStrictFDerivAt R (0 : E × H →L[ℝ] H) (x₀,a₀) := by
    simpa only [sub_self] using hD.sub D.hasStrictFDerivAt
  let k : NNReal := ⟨μ/2,by positivity⟩
  have hk : 0 < k := by change 0 < μ/2; positivity
  obtain ⟨U,hU,hLip⟩ := hR.exists_lipschitzOnWith_of_nnNorm_lt k (by simpa only [nnNorm_zero] using hk)
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp hU
  let r := min (d/2) r₀
  have hr : 0 < r := lt_min (by positivity) hr₀
  have hrd : r < d := (min_le_left _ _).trans_lt (by linarith)
  have hmem (x : E) (hx : x ∈ ball x₀ r) (a : H) (ha : a ∈ closedBall a₀ r) :
      (x,a) ∈ U := by
    apply hball
    rw [mem_ball,Prod.dist_eq]
    exact max_lt ((mem_ball.mp hx).trans hrd) ((mem_closedBall.mp ha).trans_lt hrd)
  have hrem (x y : E) (hx : x ∈ ball x₀ r) (hy : y ∈ ball x₀ r)
      (a b : H) (ha : a ∈ closedBall a₀ r) (hb : b ∈ closedBall a₀ r) :
      ‖F x a-F y b-D (x-y,a-b)‖ ≤ (μ/2)*max ‖x-y‖ ‖a-b‖ := by
    have h := hLip.dist_le_mul (x,a) (hmem x hx a ha) (y,b) (hmem y hy b hb)
    rw [dist_eq_norm,Prod.dist_eq,dist_eq_norm,dist_eq_norm] at h
    simp only [R,Pi.sub_apply] at h
    have he : (F x a-D (x,a))-(F y b-D (y,b)) =
        F x a-F y b-D (x-y,a-b) := by
      rw [show (x-y,a-b) = (x,a)-(y,b) from rfl,map_sub]
      abel
    rw [he] at h
    exact h
  have hmono : ∀ x ∈ ball x₀ r, ∀ a ∈ C ∩ closedBall a₀ r,
      ∀ b ∈ C ∩ closedBall a₀ r,
        (μ/2)*‖a-b‖^2 ≤ inner ℝ (F x a-F x b) (a-b) := by
    intro x hx a ha b hb
    have h := hrem x x hx hx a b ha.2 hb.2
    rw [sub_self,norm_zero,max_eq_right (norm_nonneg _)] at h
    have hi := abs_real_inner_le_norm (F x a-F x b-D (0,a-b)) (a-b)
    have hl := neg_le_of_abs_le (hi.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
    rw [inner_sub_left] at hl
    nlinarith [hcoer (a-b)]
  let M := ‖D‖+μ/2
  have hm : μ/2 ≤ M := by dsimp [M]; linarith [norm_nonneg D]
  have hLipJoint (x y : E) (hx : x ∈ ball x₀ r) (hy : y ∈ ball x₀ r)
      (a b : H) (ha : a ∈ closedBall a₀ r) (hb : b ∈ closedBall a₀ r) :
      ‖F x a-F y b‖ ≤ M*max ‖x-y‖ ‖a-b‖ := by
    have h := hrem x y hx hy a b ha hb
    have hd := D.le_opNorm (x-y,a-b)
    rw [Prod.norm_def] at hd
    calc
      ‖F x a-F y b‖ = ‖(F x a-F y b-D (x-y,a-b))+D (x-y,a-b)‖ := by rw [sub_add_cancel]
      _ ≤ ‖F x a-F y b-D (x-y,a-b)‖ + ‖D (x-y,a-b)‖ := norm_add_le _ _
      _ ≤ M*max ‖x-y‖ ‖a-b‖ := by dsimp [M]; linarith
  have hLa : ∀ x ∈ ball x₀ r, ∀ a ∈ C ∩ closedBall a₀ r,
      ∀ b ∈ C ∩ closedBall a₀ r, ‖F x a-F x b‖ ≤ M*‖a-b‖ := by
    intro x hx a ha b hb
    simpa [max_eq_right (norm_nonneg (a-b))] using hLipJoint x x hx hx a b ha.2 hb.2
  have hLx : ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r,
      ∀ a ∈ C ∩ closedBall a₀ r, ‖F x a-F y a‖ ≤ M*‖x-y‖ := by
    intro x hx y hy a ha
    simpa [max_eq_left (norm_nonneg (x-y))] using hLipJoint x y hx hy a a ha.2 ha.2
  obtain ⟨hδ,sol,hsol₀,hsol,hLipSol⟩ :=
    smooth_local_vi_existence C hCconv hCclosed F x₀ a₀ ha₀ r r (μ/2) M M
      hr hr (by positivity) hm (by linarith) hF0 hmono hLa hLx
  refine ⟨_,hδ,sol,hsol₀,?_,?_⟩
  · have hM : 0 ≤ M/(μ/2) := by positivity
    exact (show LipschitzOnWith (⟨M/(μ/2),hM⟩ : NNReal) sol _ from
      lipschitzOnWith_iff_norm_sub_le.mpr hLipSol).continuousOn
  · intro x hx
    obtain ⟨ha,hb,hvi⟩ := hsol x hx
    exact ⟨⟨ha,ball_subset_ball (min_le_right _ _) hb⟩,hvi⟩

end PL

namespace PL
open scoped BigOperators
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- Construct an actual marked join from a solution of the smooth cone
variational inequality (18). This retains non-unique weights and uses
only their nonnegativity and their sum. -/
theorem markedJoin_of_smooth_vi {ι : Type*} [Fintype ι]
    (H : Submodule ℝ E) (V : H →ₗᵢ[ℝ] F) (s : H)
    (p : ι → H) (hp : ∀ i, inner ℝ s (p i) = 1)
    (U : E → F) (x : E) (a : H) (ha : a ∈ polyhedralCone p)
    (hρ : 0 < 1 - inner ℝ s a)
    (y : E) (hy : y = (1-inner ℝ s a)⁻¹ • (x-(a:E)))
    (hvi : ∀ b ∈ polyhedralCone p,
      0 ≤ inner ℝ (-(H.orthogonalProjectionOnto y - V.toLinearMap.adjoint (U y)) -
        ((‖U y‖^2-‖y‖^2)/2) • s) (b-a)) :
    ∃ J : MarkedJoin (fun i => (p i:E)) (fun i => V (p i)) U,
      J.y = y ∧ J.weight none = 1-inner ℝ s a ∧ J.point = x := by
  classical
  let Z : H := -(H.orthogonalProjectionOnto y - V.toLinearMap.adjoint (U y)) -
    ((‖U y‖^2-‖y‖^2)/2) • s
  obtain ⟨hgen,hzero⟩ := (vi_polyhedralCone_iff p ha Z).mp hvi
  obtain ⟨w,hw,he⟩ := ha
  have hm : ∑ i, w i = inner ℝ s a := by
    rw [← he,inner_sum]
    simp [inner_smul_right,hp]
  have hzsum : ∑ i, w i * inner ℝ Z (p i) = 0 := by
    rw [← hzero,← he,inner_sum]
    simp [inner_smul_right]
  have hcontact (i : ι) (hi : 0 < w i) : inner ℝ Z (p i) = 0 := by
    have h := Finset.single_le_sum (fun j _ => mul_nonneg (hw j) (hgen j)) (Finset.mem_univ i)
    rw [hzsum] at h
    exact le_antisymm (nonpos_of_mul_nonpos_right h hi) (hgen i)
  have hdef (i : ι) : (‖U y-V (p i)‖^2-‖y-(p i:E)‖^2)/2 = -inner ℝ Z (p i) := by
    have h := smooth_vi_contact_identity H V s (p i) (V (p i)) rfl (hp i) y (U y)
    change (1/2:ℝ) * (‖U y-V (p i)‖^2-‖y-(p i:E)‖^2) = -inner ℝ Z (p i) at h
    linarith only [h]
  let J : MarkedJoin (fun i => (p i:E)) (fun i => V (p i)) U := {
    y := y
    weight := fun i => i.elim (1-inner ℝ s a) w
    nonneg := fun i => by cases i with
      | none => exact hρ.le
      | some j => exact hw j
    total := by rw [Fintype.sum_option]; simp only [Option.elim_none,Option.elim_some,hm]; ring
    admissible := fun i => by
      have h := hdef i
      nlinarith [hgen i,norm_nonneg (U y-V (p i)),norm_nonneg (y-(p i:E))]
    contact := fun i hi => by
      have hh := hcontact i hi
      have h := hdef i
      rw [hh] at h
      nlinarith [norm_nonneg (U y-V (p i)),norm_nonneg (y-(p i:E))]
    rigid := fun i j _ _ => by
      rw [← map_sub,V.norm_map]
      rfl }
  refine ⟨J,rfl,rfl,?_⟩
  rw [← J.projection_eq]
  change (1-inner ℝ s a) • y + ∑ i, w i • (p i:E) = x
  have hh : (∑ i, w i • (p i:E)) = (a:E) := by
    exact_mod_cast congrArg (fun z : H => (z:E)) he
  rw [hh,hy,smul_smul,mul_inv_cancel₀ hρ.ne',one_smul,sub_add_cancel]

end PL

namespace PL
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- The exact smooth VI operator on shifted coordinates. -/
noncomputable def smoothJoinVI (H : Submodule ℝ E) (V : H →ₗᵢ[ℝ] F) (s : H)
    (U : E → F) (x : E) (a : H) : H :=
  let y := (1-inner ℝ s a)⁻¹ • (x-(a:E))
  V.toLinearMap.adjoint (U y) - H.orthogonalProjectionOnto y -
    ((‖U y‖^2-‖y‖^2)/2) • s

/-- The shifted operator has a coercive vertical derivative at the
base representation with exterior point zero. In particular, no
pointwise derivative calculation over moving active cones is needed. -/
theorem smoothJoinVI_strictDeriv (H : Submodule ℝ E) (V : H →ₗᵢ[ℝ] F) (s a₀ : H)
    (U : E → F) (A : E →L[ℝ] F)
    (hU : HasStrictFDerivAt U A 0) (hU₀ : U 0 = 0) (hA : ‖A‖ < 1)
    (hρ : 0 < 1-inner ℝ s a₀) :
    ∃ D : E × H →L[ℝ] H,
      HasStrictFDerivAt (fun z : E × H => smoothJoinVI H V s U z.1 z.2) D ((a₀:E),a₀) ∧
      ∀ v : H, ((1-‖A‖)/(1-inner ℝ s a₀))*‖v‖^2 ≤ inner ℝ (D (0,v)) v := by
  let z₀ : E × H := ((a₀:E),a₀)
  let T : E × H →L[ℝ] E := ContinuousLinearMap.fst ℝ E H -
    H.subtypeL.comp (ContinuousLinearMap.snd ℝ E H)
  let S : E × H →L[ℝ] ℝ := (innerSL ℝ s).comp (ContinuousLinearMap.snd ℝ E H)
  let r : E × H → ℝ := (fun _ => 1) - (S : E × H → ℝ)
  have r₀ : r z₀ = 1-inner ℝ s a₀ := rfl
  have hr : 0 < r z₀ := r₀ ▸ hρ
  have ht : T z₀ = 0 := by change (a₀:E)-(a₀:E) = 0; exact sub_self _
  let y : E × H → E := (fun z => (r z)⁻¹) • (T : E × H → E)
  have hy₀ : y z₀ = 0 := by simp [y,ht]
  let Y : E × H →L[ℝ] E := (r z₀)⁻¹ • T
  have hrD : HasStrictFDerivAt r (-S) z₀ := by
    have h := (hasStrictFDerivAt_const (x := z₀) (1:ℝ)).sub S.hasStrictFDerivAt
    simpa only [zero_sub,r] using h
  have hyD : HasStrictFDerivAt y Y z₀ := by
    have h := ((hasStrictFDerivAt_inv hr.ne').comp z₀ hrD).smul T.hasStrictFDerivAt
    simpa [y,Y,ht] using h
  have hUD : HasStrictFDerivAt (fun z => U (y z)) (A.comp Y) z₀ :=
    (hy₀ ▸ hU).comp z₀ hyD
  let W : F →L[ℝ] H := V.toLinearMap.adjoint.toContinuousLinearMap
  have hQ : HasStrictFDerivAt (fun z => W (U (y z)) - H.orthogonalProjectionOnto (y z))
      ((W.comp A - H.orthogonalProjectionOnto).comp Y) z₀ := by
    convert (W.hasStrictFDerivAt.comp z₀ hUD).sub
      (H.orthogonalProjectionOnto.hasStrictFDerivAt.comp z₀ hyD) using 1
    rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_assoc]
  have hnormU : HasStrictFDerivAt (fun z => ‖U (y z)‖^2) (0 : E × H →L[ℝ] ℝ) z₀ := by
    have h := (hasStrictFDerivAt_norm_sq (U (y z₀))).comp z₀ hUD
    simpa [hy₀,hU₀] using h
  have hnormy : HasStrictFDerivAt (fun z => ‖y z‖^2) (0 : E × H →L[ℝ] ℝ) z₀ := by
    have h := (hasStrictFDerivAt_norm_sq (y z₀)).comp z₀ hyD
    simpa [hy₀] using h
  let e : E × H → ℝ := fun z => (‖U (y z)‖^2-‖y z‖^2)/2
  have he : HasStrictFDerivAt e (0 : E × H →L[ℝ] ℝ) z₀ := by
    have h := (hnormU.sub hnormy).const_smul (1/2:ℝ)
    convert h using 1
    · funext z
      simp [e,div_eq_mul_inv,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,mul_comm]
    · simp
  let D : E × H →L[ℝ] H := (W.comp A - H.orthogonalProjectionOnto).comp Y
  refine ⟨D,?_,?_⟩
  · have h := hQ.sub (he.smul_const s)
    convert h using 1
    · funext z
      rfl
    · simp [D]
  · intro v
    have hproj : H.orthogonalProjectionOnto (v:E) = v :=
      H.orthogonalProjectionOnto_mem_subspace_eq_self v
    have hadj : inner ℝ (W (A (v:E))) v = inner ℝ (A (v:E)) (V v) := by
      exact LinearMap.adjoint_inner_left V.toLinearMap v (A (v:E))
    have hbound := (real_inner_le_norm (A (v:E)) (V v)).trans
      (mul_le_mul_of_nonneg_right (A.le_opNorm (v:E)) (norm_nonneg _))
    rw [V.norm_map] at hbound
    change inner ℝ (A (v:E)) (V v) ≤ ‖A‖ * ‖v‖ * ‖v‖ at hbound
    have hDval : D (0,v) = (r z₀)⁻¹ • (v - W (A (v:E))) := by
      simp [D,Y,T,hproj,map_smul,map_sub,map_neg,smul_neg,smul_sub]
    rw [hDval,inner_smul_left,conj_trivial,inner_sub_left,real_inner_self_eq_norm_sq,hadj,r₀]
    rw [div_eq_inv_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (inv_nonneg.mpr hρ.le)

end PL

namespace PL
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- Convert a local cone-VI solver into a local existence theorem for
actual marked joins. The geometric radius choice and exterior mass
estimate are independent of the analytic method used to solve the VI. -/
theorem local_coverage_from_joinVI {ι : Type*} [Fintype ι]
    (H : Submodule ℝ E) (V : H →ₗᵢ[ℝ] F) (s : H)
    (p : ι → H) (hp : ∀ i, inner ℝ s (p i) = 1)
    (U : E → F)
    (a₀ : H) (ha₀ : a₀ ∈ polyhedralCone p) (hρ : 0 < 1-inner ℝ s a₀)
    (hsolve : ∀ r > 0, ∃ δ > 0, ∃ sol : E → H,
      ∀ x ∈ ball (a₀:E) δ, sol x ∈ polyhedralCone p ∩ ball a₀ r ∧
        (0 < 1-inner ℝ s (sol x) →
          ∀ u ∈ polyhedralCone p, 0 ≤ inner ℝ (smoothJoinVI H V s U x (sol x)) (u-sol x)))
    (K : Set E) (R : ℝ) (hR : 0 < R)
    (hK : ∀ y ∈ ball (0:E) R, (∀ i, ‖U y-V (p i)‖ ≤ ‖y-(p i:E)‖) → y ∈ K) :
    ∃ δ > 0, ∀ x ∈ ball (a₀:E) δ,
      ∃ J : MarkedJoin (fun i => (p i:E)) (fun i => V (p i)) U,
        J.y ∈ K ∧ 0 < J.weight none ∧ J.point = x := by
  classical
  let ρ₀ := 1-inner ℝ s a₀
  let r := min (ρ₀/(2*(‖s‖+1))) (ρ₀*R/8)
  have hr : 0 < r := lt_min (div_pos hρ (by positivity)) (by positivity)
  obtain ⟨δ,hδ,sol,hsol⟩ := hsolve r hr
  refine ⟨min δ r,lt_min hδ hr,?_⟩
  intro x hx
  obtain ⟨ha,hvi⟩ := hsol x (ball_subset_ball (min_le_left _ _) hx)
  let a := sol x
  have ha₁ : ‖a-a₀‖ < r := by simpa [mem_ball,dist_eq_norm,a] using ha.2
  have hx₁ : ‖x-(a₀:E)‖ < r := by
    simpa [dist_eq_norm] using (mem_ball.mp (ball_subset_ball (min_le_right _ _) hx))
  let ρ := 1-inner ℝ s a
  have hρhalf : ρ₀/2 ≤ ρ := by
    have hh := real_inner_le_norm s (a-a₀)
    rw [inner_sub_right] at hh
    have hbd := mul_le_mul_of_nonneg_left (ha₁.le.trans (min_le_left _ _)) (norm_nonneg s)
    have he : ‖s‖ * (ρ₀/(2*(‖s‖+1))) ≤ ρ₀/2 := by
      calc
        ‖s‖ * (ρ₀/(2*(‖s‖+1))) ≤ (‖s‖+1) * (ρ₀/(2*(‖s‖+1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ρ₀/2 := by field_simp [show ‖s‖+1 ≠ 0 by positivity]
    dsimp [ρ,ρ₀] at *
    linarith
  have hρpos : 0 < ρ := (by positivity : 0 < ρ₀/2).trans_le hρhalf
  let y : E := ρ⁻¹ • (x-(a:E))
  have hy : y ∈ ball (0:E) R := by
    rw [mem_ball,dist_zero_right]
    have hn : ‖x-(a:E)‖ < 2*r := by
      calc
        ‖x-(a:E)‖ = ‖(x-(a₀:E))+((a₀:E)-(a:E))‖ := by congr 1; abel
        _ ≤ ‖x-(a₀:E)‖ + ‖(a₀:E)-(a:E)‖ := norm_add_le _ _
        _ < 2*r := by rw [norm_sub_rev (a₀:E) (a:E)]; change ‖x-(a₀:E)‖+‖a-a₀‖ < _; linarith
    have hh : 2*r < ρ*R := by
      have h := min_le_right (ρ₀/(2*(‖s‖+1))) (ρ₀*R/8)
      have h' := mul_le_mul_of_nonneg_right hρhalf hR.le
      change r ≤ ρ₀*R/8 at h
      have hpos := mul_pos (show 0 < ρ₀ from hρ) hR
      linarith only [h,h',hpos]
    dsimp [y]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hρpos.le),← div_eq_inv_mul]
    exact (div_lt_iff₀ hρpos).mpr (hn.trans (by simpa [mul_comm] using hh))
  obtain ⟨J,hJy,hJρ,hJx⟩ := markedJoin_of_smooth_vi H V s p hp U x a ha.1 hρpos y rfl (by
    intro b hb
    have hh := hvi hρpos b hb
    simpa [smoothJoinVI,neg_sub,a,y,ρ] using hh)
  exact ⟨J,hJy ▸ hK y hy (hJy ▸ J.admissible),hJρ ▸ hρpos,hJx⟩


/-- Local existence for the smooth marked join in shifted coordinates.
The active marks all lie in the plane H and satisfy their exact isometric
relations. The last assumption identifies the admissible exterior near
the base point; inactive constraints may be omitted there if strict. -/
theorem smoothJoin_local_coverage {ι : Type*} [Fintype ι]
    (H : Submodule ℝ E) (V : H →ₗᵢ[ℝ] F) (s : H)
    (p : ι → H) (hp : ∀ i, inner ℝ s (p i) = 1)
    (U : E → F) (A : E →L[ℝ] F) (hU : HasStrictFDerivAt U A 0)
    (hU₀ : U 0 = 0) (hA : ‖A‖ < 1)
    (a₀ : H) (ha₀ : a₀ ∈ polyhedralCone p) (hρ : 0 < 1-inner ℝ s a₀)
    (K : Set E) (R : ℝ) (hR : 0 < R)
    (hK : ∀ y ∈ ball (0:E) R, (∀ i, ‖U y-V (p i)‖ ≤ ‖y-(p i:E)‖) → y ∈ K) :
    ∃ δ > 0, ∀ x ∈ ball (a₀:E) δ,
      ∃ J : MarkedJoin (fun i => (p i:E)) (fun i => V (p i)) U,
        J.y ∈ K ∧ 0 < J.weight none ∧ J.point = x := by
  classical
  apply local_coverage_from_joinVI H V s p hp U a₀ ha₀ hρ _ K R hR hK
  intro r hr
  have hμ : 0 < (1-‖A‖)/(1-inner ℝ s a₀) := div_pos (sub_pos.mpr hA) hρ
  obtain ⟨D,hD,hcoer⟩ := smoothJoinVI_strictDeriv H V s a₀ U A hU hU₀ hA hρ
  have hF0 : smoothJoinVI H V s U (a₀:E) a₀ = 0 := by simp [smoothJoinVI,hU₀]
  obtain ⟨δ,hδ,sol,_,_,hsol⟩ := local_vi_of_strictDeriv
    (polyhedralCone p) (convex_polyhedralCone p) (isClosed_polyhedralCone_general p)
    (smoothJoinVI H V s U) (a₀:E) a₀ ha₀ D hD hF0 _ hμ hcoer r hr
  refine ⟨δ,hδ,sol,fun x hx => ?_⟩
  exact ⟨(hsol x hx).1,fun _ => (hsol x hx).2⟩

end PL

namespace PL
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*} [Fintype ι]

/-- Extend a finite weighted sum by zeros. -/
theorem sum_extend_weights {G : Type*} [AddCommMonoid G] [Module ℝ G]
    (I : Finset ι) (w : ι → ℝ) (v : I → ℝ)
    (hw : ∀ i : I, w i.val = v i) (hzero : ∀ i ∉ I, w i = 0) (g : ι → G) :
      ∑ i, w i • g i = ∑ i : I, v i • g i.val := by
  classical
  calc
    _ = ∑ i ∈ I, w i • g i := (Finset.sum_subset (Finset.subset_univ I) fun i _ hi => by simp [hzero i hi]).symm
    _ = ∑ i : I, w i.val • g i.val := (Finset.sum_coe_sort I _).symm
    _ = _ := by simp only [hw]

/-- Adding inactive marks with zero weights leaves the represented point
and its image unchanged. Only admissibility relative to the added marks
needs checking. -/
theorem MarkedJoin.extend_active {p : ι → E} {q : ι → F} {U : E → F}
    (I : Finset ι)
    (J : MarkedJoin (fun i : I => p i.val) (fun i : I => q i.val) U)
    (ha : ∀ i, ‖U J.y-q i‖ ≤ ‖J.y-p i‖) :
    ∃ L : MarkedJoin p q U, L.y = J.y ∧ L.weight none = J.weight none ∧
      L.point = J.point ∧ L.image = J.image := by
  classical
  let w (i : ι) : ℝ := if h : i ∈ I then J.weight (some ⟨i,h⟩) else 0
  have hw₀ : ∀ i, 0 ≤ w i := by
    intro i
    by_cases hi : i ∈ I
    · simpa [w,hi] using J.nonneg (some ⟨i,hi⟩)
    · simp [w,hi]
  have hw (i : I) : w i.val = J.weight (some i) := by simp [w,i.property]
  have hsumw : ∑ i, w i = ∑ i : I, J.weight (some i) := by
    simpa using sum_extend_weights I w (fun i => J.weight (some i)) hw (by intro i hi; simp [w,hi]) (fun _ => (1:ℝ))
  let L : MarkedJoin p q U := {
    y := J.y
    weight := fun i => i.elim (J.weight none) w
    nonneg := fun i => by cases i with
      | none => exact J.nonneg none
      | some j => exact hw₀ j
    total := by
      rw [Fintype.sum_option]
      simp only [Option.elim_none,Option.elim_some,hsumw]
      simpa [Fintype.sum_option] using J.total
    admissible := ha
    contact := fun i hi => by
      change 0 < w i at hi
      by_cases h : i ∈ I
      · exact J.contact ⟨i,h⟩ (by simpa [w,h] using hi)
      · simp [w,h] at hi
    rigid := fun i j hi hj => by
      change 0 < w i at hi
      change 0 < w j at hj
      by_cases h₁ : i ∈ I
      · by_cases h₂ : j ∈ I
        · exact J.rigid ⟨i,h₁⟩ ⟨j,h₂⟩ (by simpa [w,h₁] using hi) (by simpa [w,h₂] using hj)
        · simp [w,h₂] at hj
      · simp [w,h₁] at hi }
  refine ⟨L,rfl,rfl,?_,?_⟩
  · rw [← L.projection_eq,← J.projection_eq]
    change J.weight none • J.y + ∑ i, w i • p i =
      J.weight none • J.y + ∑ i : I, J.weight (some i) • p i.val
    rw [sum_extend_weights I w (fun i => J.weight (some i)) hw (by intro i hi; simp [w,hi])]
  · unfold MarkedJoin.image barycenter
    rw [Fintype.sum_option,Fintype.sum_option]
    change J.weight none • U J.y + ∑ i, w i • q i =
      J.weight none • U J.y + ∑ i : I, J.weight (some i) • q i.val
    rw [sum_extend_weights I w (fun i => J.weight (some i)) hw (by intro i hi; simp [w,hi])]

/-- Shifting both origins in a marked join. -/
theorem MarkedJoin.unshift {p : ι → E} {q : ι → F} {U : E → F}
    (e : E) (f : F)
    (J : MarkedJoin (fun i => p i-e) (fun i => q i-f) (fun y => U (y+e)-f)) :
    ∃ L : MarkedJoin p q U, L.y = J.y+e ∧ L.weight = J.weight ∧
      L.point = J.point+e ∧ L.image = J.image+f := by
  let L : MarkedJoin p q U := {
    y := J.y+e
    weight := J.weight
    nonneg := J.nonneg
    total := J.total
    admissible := fun i => by
      have h := J.admissible i
      convert h using 2 <;> abel
    contact := fun i hi => by
      have h := J.contact i hi
      convert h using 2 <;> abel
    rigid := fun i j hi hj => by
      have h := J.rigid i j hi hj
      convert h using 2 <;> abel }
  refine ⟨L,rfl,rfl,?_,?_⟩
  · have he (i : Option ι) : L.source i = J.source i+e := by
      cases i <;> simp [MarkedJoin.source,L]
    simp only [MarkedJoin.point,barycenter]
    change ∑ i, J.weight i • L.source i = ∑ i, J.weight i • J.source i + e
    simp [he,smul_add,Finset.sum_add_distrib,← Finset.sum_smul,J.total]
  · have he (i : Option ι) : L.target i = J.target i+f := by
      cases i <;> simp [MarkedJoin.target,L]
    simp only [MarkedJoin.image,barycenter]
    change ∑ i, J.weight i • L.target i = ∑ i, J.weight i • J.target i + f
    simp [he,smul_add,Finset.sum_add_distrib,← Finset.sum_smul,J.total]

end PL

namespace PL
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {ι : Type*} [Fintype ι]

/-- Local existence around an arbitrary positive-exterior-weight join.
The active frame is measured from the exterior point, and inactive
constraints are automatically preserved by continuity. -/
theorem MarkedJoin.local_exists_of_shifted
    {p : ι → E} {q : ι → F} {U : E → F} (J : MarkedJoin p q U)
    (hJ : 0 < J.weight none) (hU : ContinuousAt U J.y)
    (I : Finset ι)
    (hI : ∀ i, i ∈ I ↔ ‖U J.y-q i‖ = ‖J.y-p i‖)
    (H : Submodule ℝ E) (b : I → H) (V : H →ₗᵢ[ℝ] F) (s : H)
    (hb : ∀ i, (b i:E) = p i.val-J.y)
    (hV : ∀ i, V (b i) = q i.val-U J.y)
    (hs : ∀ i, inner ℝ s (b i) = 1)
    (hshift : ∀ (a₀ : H), a₀ ∈ polyhedralCone b → 0 < 1-inner ℝ s a₀ →
      ∀ (K' : Set E) (R' : ℝ), 0 < R' →
        (∀ y ∈ ball (0:E) R', (∀ i : I,
          ‖U (y+J.y)-U J.y-V (b i)‖ ≤ ‖y-(b i:E)‖) → y ∈ K') →
        ∃ δ > 0, ∀ x ∈ ball (a₀:E) δ,
          ∃ L : MarkedJoin (fun i : I => (b i:E)) (fun i => V (b i))
            (fun y => U (y+J.y)-U J.y),
            L.y ∈ K' ∧ 0 < L.weight none ∧ L.point = x)
    (K : Set E) (R : ℝ) (hR : 0 < R)
    (hK : ∀ y ∈ ball J.y R, (∀ i, ‖U y-q i‖ ≤ ‖y-p i‖) → y ∈ K) :
    ∃ δ > 0, ∀ x ∈ ball J.point δ,
      ∃ L : MarkedJoin p q U, L.y ∈ K ∧ 0 < L.weight none ∧ L.point = x := by
  classical
  let U' : E → F := fun y => U (y+J.y)-U J.y
  let w : I → ℝ := fun i => J.weight (some i.val)
  let a₀ : H := ∑ i, w i • b i
  have hzero (i : ι) (hi : i ∉ I) : J.weight (some i) = 0 := by
    by_contra h
    exact hi ((hI i).mpr (J.contact i (lt_of_le_of_ne (J.nonneg _) (Ne.symm h))))
  have hmass : ∑ i : I, w i = ∑ i, J.weight (some i) := by
    symm
    simpa using sum_extend_weights I (fun i => J.weight (some i)) w (fun _ => rfl)
      hzero (fun _ => (1:ℝ))
  have hρ : 1-inner ℝ s a₀ = J.weight none := by
    simp only [a₀,inner_sum,inner_smul_right,hs,mul_one,hmass]
    have h := J.total
    rw [Fintype.sum_option] at h
    linarith
  have ha : a₀ ∈ polyhedralCone b := ⟨w,fun i => J.nonneg (some i.val),rfl⟩
  have ha₀ : (a₀:E) = J.point-J.y := by
    have hsum : (a₀:E) = ∑ i : I, w i • (p i.val - J.y) := by simp [a₀,hb]
    rw [hsum,← sum_extend_weights I (fun i => J.weight (some i)) w (fun _ => rfl) hzero (fun i => p i-J.y)]
    rw [← J.projection_eq]
    simp only [joinProjection,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul]
    have h := J.total
    rw [Fintype.sum_option] at h
    have hsumw : ∑ i, J.weight (some i) = 1-J.weight none := by linarith
    rw [hsumw,sub_smul,one_smul]
    abel
  have hinactive : ∀ᶠ y : E in 𝓝 0, ∀ i, i ∉ I →
      ‖U (y+J.y)-q i‖ ≤ ‖y+J.y-p i‖ := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : i ∈ I
    · exact Filter.Eventually.of_forall (fun _ h => (h hi).elim)
    have hlt : ‖U J.y-q i‖ < ‖J.y-p i‖ :=
      lt_of_le_of_ne (J.admissible i) (fun h => hi ((hI i).mpr h))
    have hc : ContinuousAt (fun y : E => U (y+J.y)-q i) 0 := by
      have hcont : ContinuousAt (fun y : E => y+J.y) 0 := by fun_prop
      have hUcont : ContinuousAt U ((0:E)+J.y) := by simpa using hU
      exact (ContinuousAt.comp (f := fun y : E => y+J.y) (x := (0:E)) hUcont hcont).sub continuousAt_const
    have hd : ContinuousAt (fun y : E => y+J.y-p i) 0 := by fun_prop
    have hh := hc.norm.eventually_lt hd.norm (by simpa using hlt)
    exact hh.mono (fun y hy _ => hy.le)
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp hinactive
  let K' : Set E := {y | y+J.y ∈ K ∧ ∀ i, ‖U (y+J.y)-q i‖ ≤ ‖y+J.y-p i‖}
  let R' := min r R
  have hR' : 0 < R' := lt_min hr hR
  have hK' : ∀ y ∈ ball (0:E) R', (∀ i : I, ‖U' y-V (b i)‖ ≤ ‖y-(b i:E)‖) → y ∈ K' := by
    intro y hy h
    have hadm (i : ι) : ‖U (y+J.y)-q i‖ ≤ ‖y+J.y-p i‖ := by
      by_cases hi : i ∈ I
      · have hh := h ⟨i,hi⟩
        rw [hb,hV] at hh
        dsimp [U'] at hh
        convert hh using 2 <;> abel
      · exact hrsub (ball_subset_ball (min_le_left _ _) hy) i hi
    refine ⟨hK (y+J.y) ?_ hadm,hadm⟩
    simpa [mem_ball,dist_eq_norm] using ball_subset_ball (min_le_right r R) hy
  obtain ⟨δ,hδ,hex⟩ := hshift a₀ ha (hρ.symm ▸ hJ) K' R' hR' hK'
  refine ⟨δ,hδ,?_⟩
  intro x hx
  have hx' : x-J.y ∈ ball (a₀:E) δ := by
    rw [mem_ball,dist_eq_norm,ha₀]
    rw [mem_ball,dist_eq_norm] at hx
    convert hx using 1 <;> abel
  have hLexists := hex (x-J.y) hx'
  have hpEq : (fun i : I => (b i:E)) = (fun i : I => p i.val-J.y) := funext hb
  have hqEq : (fun i : I => V (b i)) = (fun i : I => q i.val-U J.y) := funext hV
  rw [hpEq,hqEq] at hLexists
  obtain ⟨L,hLK,hLρ,hLx⟩ := hLexists
  obtain ⟨M,hMy,hMw,hMx,_⟩ := L.unshift J.y (U J.y)
  have hM_adm : ∀ i, ‖U M.y-q i‖ ≤ ‖M.y-p i‖ := by
    rw [hMy]
    exact hLK.2
  obtain ⟨M',hM'y,hM'w,hM'x,_⟩ := M.extend_active I hM_adm
  refine ⟨M',?_,?_,?_⟩
  · rw [hM'y,hMy]; exact hLK.1
  · rw [hM'w,hMw]; exact hLρ
  · rw [hM'x,hMx,hLx,sub_add_cancel]


/-- Local existence around an arbitrary positive-exterior-weight join.
The active frame is measured from the exterior point, and inactive
constraints are automatically preserved by continuity. -/
theorem MarkedJoin.smooth_local_exists
    {p : ι → E} {q : ι → F} {U : E → F} (J : MarkedJoin p q U)
    (hJ : 0 < J.weight none) (A : E →L[ℝ] F)
    (hU : HasStrictFDerivAt U A J.y) (hA : ‖A‖ < 1)
    (I : Finset ι)
    (hI : ∀ i, i ∈ I ↔ ‖U J.y-q i‖ = ‖J.y-p i‖)
    (H : Submodule ℝ E) (b : I → H) (V : H →ₗᵢ[ℝ] F) (s : H)
    (hb : ∀ i, (b i:E) = p i.val-J.y)
    (hV : ∀ i, V (b i) = q i.val-U J.y)
    (hs : ∀ i, inner ℝ s (b i) = 1)
    (K : Set E) (R : ℝ) (hR : 0 < R)
    (hK : ∀ y ∈ ball J.y R, (∀ i, ‖U y-q i‖ ≤ ‖y-p i‖) → y ∈ K) :
    ∃ δ > 0, ∀ x ∈ ball J.point δ,
      ∃ L : MarkedJoin p q U, L.y ∈ K ∧ 0 < L.weight none ∧ L.point = x := by
  apply J.local_exists_of_shifted hJ hU.continuousAt I hI H b V s hb hV hs _ K R hR hK
  intro a₀ ha hρ K' R' hR' hK'
  let U' : E → F := fun y => U (y+J.y)-U J.y
  have hU' : HasStrictFDerivAt U' A 0 := by
    have h := (hasStrictFDerivAt_id (𝕜 := ℝ) (0:E)).add_const J.y
    rw [← show (0:E)+J.y = J.y from zero_add _] at hU
    simpa only [U',Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using
      (hU.comp (0:E) h).sub_const (U J.y)
  have hU₀ : U' 0 = 0 := by simp [U']
  exact smoothJoin_local_coverage H V s b hs U' A hU' hU₀ hA a₀ ha hρ K' R' hR' hK'

end PL
