module

public import JoinPath
public import StripFinal

@[expose] public section

/-! A lower bound for the strip map along a segment (§12). The joins over the points of
the segment have exterior points near one point of the axis; the angular parameter is
constant for each join and moves linearly with the point. -/

noncomputable section
open Set Metric Topology Filter
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL

/-- The derivative on a product from the two partial derivatives of a differentiable map. -/
theorem hasFDerivAt_of_partial {E H F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E × H → F}
    {y : E} {v : H} {L₁ : E →L[ℝ] F} {L₂ : H →L[ℝ] F} (h : DifferentiableAt ℝ g (y,v))
    (h1 : HasFDerivAt (fun y => g (y,v)) L₁ y) (h2 : HasFDerivAt (fun v => g (y,v)) L₂ v) :
    HasFDerivAt g (L₁.comp (ContinuousLinearMap.fst ℝ E H)+L₂.comp (ContinuousLinearMap.snd ℝ E H)) (y,v) := by
  have h3 := h.hasFDerivAt
  have h7 := h1.unique (HasFDerivAt.comp y (g := g) h3 (hasFDerivAt_prodMk_left y v))
  have h8 := h2.unique (HasFDerivAt.comp v (g := g) h3 (hasFDerivAt_prodMk_right y v))
  refine h3.congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
  rw [h7,h8]
  change fderiv ℝ g (y,v) z = fderiv ℝ g (y,v) (z.1,0)+fderiv ℝ g (y,v) (0,z.2)
  rw [← map_add]; simp
namespace StripSetup
variable {d N : ℕ} {ι : Type} [Fintype ι] {X : StripSetup d N ι}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {lam T : ℝ} {s : ℕ} {k : Kernel d} {f : X.Family lam T s}

namespace Final
variable {fr : X.Frame H} {O : Set (PL.𝔼 d)} {am Λ r₀ r₁ δ : ℝ} (Z : Final k f fr O am Λ r₀ r₁ δ)

/-- The strip map for a constant angular parameter. -/
def Cst (y : PL.𝔼 d) (v : H) : PL.𝔼 N := Z.Φ y (⟪X.ν,y⟫ • v)

/-- Its derivative in the strip point. -/
def CD (y : PL.𝔼 d) (v : H) : PL.𝔼 d →L[ℝ] PL.𝔼 N :=
  angD (Z.S.fmap Z.R Z.hR Z.hR1) (Z.S.frame fr Z.R Z.hR Z.hR1) X.ν (⟪X.ν,y⟫*Z.a ⟪X.ν,y⟫)
    (Z.a ⟪X.ν,y⟫+⟪X.ν,y⟫*deriv Z.a ⟪X.ν,y⟫) v 0 y

/-- The amplitude of the angular parameter. -/
def Cc (y : PL.𝔼 d) : ℝ := |⟪X.ν,y⟫| *Z.a ⟪X.ν,y⟫

theorem Cc_nonneg (y : PL.𝔼 d) : 0 ≤ Z.Cc y := mul_nonneg (abs_nonneg _) (Z.a_nonneg _)

set_option maxHeartbeats 2000000 in
theorem Cst_deriv (hr₁ : 0 < r₁) (hlam : 32*lam ≤ 1) {y : PL.𝔼 d} (hg : y ∈ Z.good) (v : H) :
    HasFDerivAt (fun z : PL.𝔼 d × H => Z.Cst z.1 z.2)
      ((Z.CD y v).comp (ContinuousLinearMap.fst ℝ (PL.𝔼 d) H)+
        (Z.Cc y • Z.S.frame fr Z.R Z.hR Z.hR1 y).comp (ContinuousLinearMap.snd ℝ (PL.𝔼 d) H)) (y,v) := by
  obtain ⟨g1,g2,_⟩ := Z.good_core hg
  have hh := Z.core_height g2
  have h1 : HasFDerivAt (fun z : PL.𝔼 d × H => (z.1,⟪X.ν,z.1⟫ • z.2))
      (fderiv ℝ (fun z : PL.𝔼 d × H => (z.1,⟪X.ν,z.1⟫ • z.2)) (y,v)) (y,v) := by
    have : ContDiff ℝ 1 (fun z : PL.𝔼 d × H => (z.1,⟪X.ν,z.1⟫ • z.2)) :=
      contDiff_fst.prodMk ((contDiff_const.inner ℝ contDiff_fst).smul contDiff_snd)
    exact (this.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have h2 := (Z.Φ_smooth hr₁ hlam hg (⟪X.ν,y⟫ • v)).differentiableAt (by simp)
  have h3 : DifferentiableAt ℝ (fun z : PL.𝔼 d × H => Z.Cst z.1 z.2) (y,v) :=
    DifferentiableAt.comp (g := fun z : PL.𝔼 d × H => Z.Φ z.1 z.2)
      (f := fun z : PL.𝔼 d × H => (z.1,⟪X.ν,z.1⟫ • z.2)) (y,v) h2 h1.differentiableAt
  -- the two partial derivatives
  have h4 : HasFDerivAt (fun y : PL.𝔼 d => Z.Cst y v) (Z.CD y v) y := by
    have := (Z.S.Phi_deriv fr (a := Z.a) (f.sub (Family.core_D g1)) (Z.fmap_smooth g1 g2) (Z.good_inj hlam hg)
      (ampl_smooth (α := Z.α) (Λ := Λ) hr₁ hh) (contDiffAt_const (c := v))).hasFDerivAt
    rw [fderiv_const_apply] at this
    exact this
  have h5 : HasFDerivAt (fun v : H => Z.Cst y v) (Z.Cc y • Z.S.frame fr Z.R Z.hR Z.hR1 y) v := by
    have h6 : (fun v : H => Z.Cst y v) = fun v => Z.S.fmap Z.R Z.hR Z.hR1 y+
        (Z.Cc y • Z.S.frame fr Z.R Z.hR Z.hR1 y) v := by
      ext1 v
      change Z.S.fmap Z.R Z.hR Z.hR1 y+Z.a ⟪X.ν,y⟫ • Z.S.frame fr Z.R Z.hR Z.hR1 y (⟪X.ν,y⟫ • v) =
        _+Z.Cc y • Z.S.frame fr Z.R Z.hR Z.hR1 y v
      unfold Cc
      rw [map_smul,smul_smul,abs_of_pos hh,mul_comm]
    rw [h6]
    exact (Z.Cc y • Z.S.frame fr Z.R Z.hR Z.hR1 y).hasFDerivAt.const_add _
  exact hasFDerivAt_of_partial h3 h4 h5

/-- A path of joins for the strip map. -/
structure Path (Z : Final k f fr O am Λ r₀ r₁ δ) (t : X.A) (b₀ : H →L[ℝ] PL.𝔼 N) (X₀ X₁ : PL.𝔼 d)
    (v₀ v₁ : H) where
  t_mem : t ∈ f.cen
  h₀ : 0 < ⟪X.ν,X₀⟫
  h₁ : 0 < ⟪X.ν,X₁⟫
  hv₀ : ‖v₀‖ ≤ am
  hv₁ : ‖v₁‖ ≤ am
  join : ∀ s ∈ Icc (0:ℝ) 1, MarkedJoin Z.S.pts Z.S.vals (fun y => Z.Cst y (v₀+s • (v₁-v₀)))
  point : ∀ s hs, (join s hs).point = X₀+s • (X₁-X₀)
  near : ∀ s hs, (join s hs).y ∈ closedBall t.1 (f.ρs t/2)
  low : ∀ s hs, 17/20*Z.R ≤ ⟪X.ν,(join s hs).y⟫
  high : ∀ s hs, ⟪X.ν,(join s hs).y⟫ ≤ r₀
  b₀_le : ∀ h, ‖b₀ h‖ ≤ ‖h‖
  b₀_J : ∀ z h, |⟪f.J t z,b₀ h⟫| ≤ 1/64*(‖z‖*‖h‖)
  b₀_near : ∀ s hs h, ‖fr.b (join s hs).y h-b₀ h‖ ≤ 1/8*‖h‖

variable {Z} in
theorem Path.angle_le {t : X.A} {b₀ : H →L[ℝ] PL.𝔼 N} {X₀ X₁ : PL.𝔼 d} {v₀ v₁ : H}
    (P : Z.Path t b₀ X₀ X₁ v₀ v₁) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : ‖v₀+s • (v₁-v₀)‖ ≤ am := by
  have h1 : v₀+s • (v₁-v₀) = (1-s) • v₀+s • v₁ := by module
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hs.1,Real.norm_of_nonneg (by linarith [hs.2])]
  have h2 := mul_le_mul_of_nonneg_left P.hv₀ (by linarith [hs.2] : 0 ≤ 1-s)
  have h3 := mul_le_mul_of_nonneg_left P.hv₁ hs.1
  linarith

variable {Z} in
set_option maxHeartbeats 2000000 in
/-- **The values at the ends of a path are as far apart as the ends.** -/
theorem Path.gain {t : X.A} {b₀ : H →L[ℝ] PL.𝔼 N} {X₀ X₁ : PL.𝔼 d} {v₀ v₁ : H}
    (P : Z.Path t b₀ X₀ X₁ v₀ v₁) (hr₁ : 0 < r₁) (hlam0 : 0 < lam) (hlam : 512*lam ≤ 1) (hT : 0 ≤ T)
    (hTs : 4*Real.sqrt (2*T) ≤ 1/64) (ham0 : 0 ≤ am) (hamg : am ≤ X.gap/8) :
    ∃ c > 0, 1/8*‖X₁-X₀‖+c*‖v₁-v₀‖ ≤ ‖(P.join 1 (right_mem_Icc.mpr zero_le_one)).image-
      (P.join 0 (left_mem_Icc.mpr zero_le_one)).image‖ := by
  classical
  have hg := X.gap_pos
  have hlam' : 32*lam ≤ 1 := by linarith
  have hheight (s hs) : 0 < ⟪X.ν,(P.join s hs).y⟫ := Z.core_height (P.low s hs)
  have hr₀ : 0 < r₀ := (hheight 0 (left_mem_Icc.mpr zero_le_one)).trans_le (P.high _ _)
  have hcore (s hs) : (P.join s hs).y ∈ f.core := Family.mem_core P.t_mem (P.near s hs)
  have hok (s hs) : Z.Ok (P.join s hs).y (⟪X.ν,(P.join s hs).y⟫ • (v₀+s • (v₁-v₀))) :=
    fun i => (P.join s hs).admissible i
  have hout (s hs) := Z.angle t P.t_mem _ (P.near s hs) (P.low s hs) (P.high s hs) (v₀+s • (v₁-v₀)) 0
    (P.angle_le hs) (by rw [norm_zero]; exact zero_le_one) (hok s hs)
  have hgood (s hs) : (P.join s hs).y ∈ Z.good :=
    Z.ok_good (hcore s hs) (P.low s hs) (P.high s hs) (P.angle_le hs) (hok s hs)
  have hΩ (s hs) : (P.join s hs).y ∈ X.Ω := f.sub (Family.core_D (hcore s hs))
  -- a lower bound for the heights along the path
  set hmin := min ⟪X.ν,X₀⟫ ⟪X.ν,X₁⟫ with hhmin
  have hmin0 : 0 < hmin := lt_min P.h₀ P.h₁
  have hhp (s hs) : hmin ≤ (P.join s hs).weight none*⟪X.ν,(P.join s hs).y⟫ := by
    have h1 := (P.join s hs).height_point' Z.S.pts_plane
    rw [P.point,inner_add_right,inner_smul_right,inner_sub_right] at h1
    rw [← h1]
    have q1 : hmin ≤ ⟪X.ν,X₀⟫ := min_le_left _ _
    have q2 : hmin ≤ ⟪X.ν,X₁⟫ := min_le_right _ _
    have q3 := mul_le_mul_of_nonneg_left q1 (by linarith [hs.2] : 0 ≤ 1-s)
    have q4 := mul_le_mul_of_nonneg_left q2 hs.1
    linarith
  have hα := Z.α_pos
  let D (y : PL.𝔼 d) (v : H) := Z.CD y v
  have hdata (s hs) : StripPoint Z.S.pts Z.S.vals (P.join s hs).y (Z.Cst (P.join s hs).y (v₀+s • (v₁-v₀)))
      (Z.CD (P.join s hs).y (v₀+s • (v₁-v₀))) (Z.S.frame fr Z.R Z.hR Z.hR1 (P.join s hs).y) (2*T) (1/64)
      (f.J t) := (hout s hs).point.mono le_rfl (by linarith)
  let Q : JoinPath Z.S.pts Z.S.vals Z.Cst X₀ (X₁-X₀) v₀ (v₁-v₀) (f.J t) b₀ Z.c₁ (8*r₀/X.gap)
      (hmin*Z.α) := {
    join := P.join
    point := P.point
    marks := Z.S.vals_short
    c₁_nonneg := Z.c₁_nonneg
    c₁_lt := Z.c₁_lt
    k_nonneg := by positivity
    cm_pos := mul_pos hmin0 hα
    T := 2*T
    T_nonneg := by linarith
    T_small := hTs
    short := fun s hs s' hs' => by
      set y := (P.join s hs).y with hy
      set y' := (P.join s' hs').y with hy'
      set v := v₀+s • (v₁-v₀) with hv
      set v' := v₀+s' • (v₁-v₀) with hv'
      have e1 : v-v' = (s-s') • (v₁-v₀) := by rw [hv,hv',add_sub_add_left_eq_sub,← sub_smul]
      have hg1 {y : PL.𝔼 d} {v : H} (h0 : 0 < ⟪X.ν,y⟫) (h1 : ‖v‖ ≤ am) :
          ‖⟪X.ν,y⟫ • v‖ ≤ am*⟪X.ν,y⟫ := by
        rw [norm_smul,Real.norm_of_nonneg h0.le,mul_comm]
        exact mul_le_mul_of_nonneg_right h1 h0.le
      have e2 : ⟪X.ν,y⟫ • v-⟪X.ν,y'⟫ • v' = ⟪X.ν,y-y'⟫ • v+⟪X.ν,y'⟫ • (v-v') := by
        rw [inner_sub_right]; module
      have e3 : |⟪X.ν,y-y'⟫| ≤ ‖y-y'‖ := by
        have := abs_real_inner_le_norm X.ν (y-y'); rwa [X.unit,one_mul] at this
      refine Z.pair y (hcore s hs) (P.low s hs) (P.high s hs) y' (hcore s' hs') (P.low s' hs')
        (P.high s' hs') _ _ (hg1 (hheight s hs) (P.angle_le hs)) (hg1 (hheight s' hs') (P.angle_le hs'))
        (hok s hs) (hok s' hs') _ (le_add_of_nonneg_right (by positivity)) ?_
      rw [e2,← e1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg (hheight s' hs').le]
      have q1 := mul_le_mul e3 ((P.angle_le hs).trans hamg) (norm_nonneg _) (norm_nonneg _)
      have q2 := mul_le_mul_of_nonneg_right (P.high s' hs') (norm_nonneg (v-v'))
      have q3 : X.gap/8*(‖y-y'‖+8*r₀/X.gap*‖v-v'‖) = ‖y-y'‖*(X.gap/8)+r₀*‖v-v'‖ := by
        field_simp
      rw [q3]
      exact add_le_add q1 q2
    D := Z.CD
    b := Z.S.frame fr Z.R Z.hR Z.hR1
    c := Z.Cc
    c_nonneg := Z.Cc_nonneg
    data := hdata
    deriv := fun s hs => Z.Cst_deriv hr₁ hlam' (hgood s hs) _
    b_le := fun s hs h => Z.S.frame_norm fr (hΩ s hs) h
    b₀_le := P.b₀_le
    b₀_J := P.b₀_J
    b_J := fun s hs z h => by
      have q1 := (hout s hs).point.near z
      have q2 := (hout s hs).point.frame_near z h
      have q3 := Z.S.frame_norm fr (R := Z.R) (hR := Z.hR) (hR1 := Z.hR1) (hΩ s hs) h
      set b := Z.S.frame fr Z.R Z.hR Z.hR1 (P.join s hs).y
      set A := angD (Z.S.fmap Z.R Z.hR Z.hR1) (Z.S.frame fr Z.R Z.hR Z.hR1) X.ν
        (⟪X.ν,(P.join s hs).y⟫*ampl Z.α Λ r₁ ⟪X.ν,(P.join s hs).y⟫)
        (ampl Z.α Λ r₁ ⟪X.ν,(P.join s hs).y⟫+⟪X.ν,(P.join s hs).y⟫*
          deriv (ampl Z.α Λ r₁) ⟪X.ν,(P.join s hs).y⟫) (v₀+s • (v₁-v₀)) 0 (P.join s hs).y
      have e1 : f.J t z = A z-(A z-f.J t z) := by abel
      rw [e1,inner_sub_left]
      have q4 := (abs_real_inner_le_norm (A z-f.J t z) (b h)).trans
        (mul_le_mul q1 q3 (norm_nonneg _) (by positivity))
      have q5 := abs_sub ⟪A z,b h⟫ ⟪A z-f.J t z,b h⟫
      have q6 : 0 ≤ ‖z‖*‖h‖ := by positivity
      have q7 : 8*lam*(‖z‖*‖h‖) ≤ 1/64*(‖z‖*‖h‖) := mul_le_mul_of_nonneg_right (by linarith) q6
      calc _ ≤ _ := q5
        _ ≤ 4*lam*(‖z‖*‖h‖)+4*lam*‖z‖*‖h‖ := add_le_add q2 q4
        _ = 8*lam*(‖z‖*‖h‖) := by ring
        _ ≤ _ := q7
    b_b₀ := fun s hs h => by
      have q1 := (hout s hs).point.frame_low h
      have q2 := P.b₀_near s hs h
      have q3 := Z.S.frame_norm fr (R := Z.R) (hR := Z.hR) (hR1 := Z.hR1) (hΩ s hs) h
      set B := fderiv ℝ (Z.S.fmap Z.R Z.hR Z.hR1) (P.join s hs).y with hB
      have hinj : Function.Injective B := Z.good_inj hlam' (hgood s hs)
      set w := fr.b (P.join s hs).y h with hw
      have e0 : Z.S.frame fr Z.R Z.hR Z.hR1 (P.join s hs).y h = orthQ B w := rfl
      rw [e0] at q1 q3 ⊢
      have e1 : ⟪orthQ B w,w⟫ = ‖orthQ B w‖^2 := by
        have h1 := inner_orthQ hinj w (pseudoInv B w)
        have h2 : w = orthQ B w+B (pseudoInv B w) := by rw [orthQ_apply]; abel
        conv_lhs => rw [h2]
        have h3 : orthQ B (orthQ B w+B (pseudoInv B w)) = orthQ B w := by rw [← h2]
        rw [h3,inner_add_right,h1,add_zero,real_inner_self_eq_norm_sq]
      have e2 : ⟪orthQ B w,b₀ h⟫ = ‖orthQ B w‖^2-⟪orthQ B w,w-b₀ h⟫ := by
        rw [inner_sub_right,e1]; ring
      have q4 := (abs_real_inner_le_norm (orthQ B w) (w-b₀ h)).trans
        (mul_le_mul q3 q2 (norm_nonneg _) (norm_nonneg _))
      have q5 := le_abs_self ⟪orthQ B w,w-b₀ h⟫
      have q6 := pow_le_pow_left₀ (by positivity) q1 2
      rw [e2]
      nlinarith
    ν := X.ν
    ν_p := Z.S.pts_plane
    hm := 17/20*Z.R
    hm_pos := by have := Z.hR; positivity
    hm_le := P.low
    mass := hmin/r₀
    mass_pos := div_pos hmin0 hr₀
    mass_le := fun s hs => by
      rw [div_le_iff₀ hr₀]
      exact (hhp s hs).trans (mul_le_mul_of_nonneg_left (P.high s hs) ((P.join s hs).nonneg _))
    speed := fun s hs => by
      unfold Cc
      rw [abs_of_pos (hheight s hs),← mul_assoc]
      exact mul_le_mul (hhp s hs) (Z.a_ge _) hα.le (hmin0.le.trans (hhp s hs)) }
  refine ⟨1/256*(hmin*Z.α),by positivity,?_⟩
  exact Q.gain

end Final
end StripSetup
end PL
