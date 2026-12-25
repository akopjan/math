module

public import MathlibImports

@[expose] public section

/-! Ambient algebra for the preparation at a vertex (§7, `k = 0`).

Fix a unit vector `e`. A vector `w` which is not a nonpositive multiple of `e`
has the stereographic coordinate `k = Qw/β`, where `Q` is the projection to the
complement of `e` and `β = ‖w‖ + ⟪e,w⟫`. The derivative `w` of the exterior map
is moved to `U = ν(βe + τQw)`, then to `V = λr(e + τk)`. This file proves the
Lipschitz bounds, and the lower bounds which are uniform along both linear paths. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace PL

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Projection to the complement of the unit vector `e`. -/
def perpPart (e : F) : F →L[ℝ] F := ContinuousLinearMap.id ℝ F - (innerSL ℝ e).smulRight e

/-- Positive homogeneous function vanishing only on the ray opposite to `e`. -/
def poleHeight (e w : F) : ℝ := ‖w‖+⟪e,w⟫

/-- Stereographic coordinate of the direction of `w`. -/
def poleCoord (e w : F) : F := (poleHeight e w)⁻¹ • perpPart e w

/-- The intermediate map. -/
def midCone (e : F) (ν τ : ℝ) (w : F) : F := ν • (poleHeight e w • e+τ • perpPart e w)

/-- The final cone, with `r` the distance to the vertex in the source. -/
def endCone (e : F) (lam τ r : ℝ) (w : F) : F := (lam*r) • (e+τ • poleCoord e w)

theorem perpPart_apply (e w : F) : perpPart e w = w-⟪e,w⟫ • e := rfl

section Basic
variable {e : F} (he : ‖e‖ = 1)
include he

theorem inner_perpPart (w : F) : ⟪e,perpPart e w⟫ = 0 := by
  rw [perpPart_apply,inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,he]
  ring

theorem norm_sq_axis (a : ℝ) (q : F) (hq : ⟪e,q⟫ = 0) : ‖a • e+q‖^2 = a^2+‖q‖^2 := by
  rw [norm_add_sq_real,inner_smul_left,hq,norm_smul,he,Real.norm_eq_abs,mul_one,sq_abs]
  simp

theorem abs_axis_le (a : ℝ) (q : F) (hq : ⟪e,q⟫ = 0) : |a| ≤ ‖a • e+q‖ := by
  apply abs_le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sq_axis he a q hq]
  linarith [sq_nonneg ‖q‖]

theorem norm_perp_le (a : ℝ) (q : F) (hq : ⟪e,q⟫ = 0) : ‖q‖ ≤ ‖a • e+q‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sq_axis he a q hq]
  linarith [sq_nonneg a]

omit he in
theorem axis_add_perp (w : F) : ⟪e,w⟫ • e+perpPart e w = w := by
  rw [perpPart_apply]; abel

theorem norm_perpPart_le (w : F) : ‖perpPart e w‖ ≤ ‖w‖ := by
  have := norm_perp_le he ⟪e,w⟫ (perpPart e w) (inner_perpPart he w)
  rwa [axis_add_perp] at this

theorem norm_sq_perpPart (w : F) : ‖w‖^2 = ⟪e,w⟫^2+‖perpPart e w‖^2 := by
  have := norm_sq_axis he ⟪e,w⟫ (perpPart e w) (inner_perpPart he w)
  rwa [axis_add_perp] at this

theorem abs_inner_axis_le (w : F) : |⟪e,w⟫| ≤ ‖w‖ := by
  have := abs_real_inner_le_norm e w
  rwa [he,one_mul] at this

theorem poleHeight_nonneg (w : F) : 0 ≤ poleHeight e w := by
  have := (abs_le.mp (abs_inner_axis_le he w)).1
  unfold poleHeight; linarith

theorem poleHeight_le (w : F) : poleHeight e w ≤ 2*‖w‖ := by
  have := (abs_le.mp (abs_inner_axis_le he w)).2
  unfold poleHeight; linarith

theorem poleHeight_lip (w w' : F) : |poleHeight e w-poleHeight e w'| ≤ 2*‖w-w'‖ := by
  have h1 := abs_norm_sub_norm_le w w'
  have h2 := abs_inner_axis_le he (w-w')
  rw [inner_sub_right] at h2
  have h3 : poleHeight e w-poleHeight e w' = (‖w‖-‖w'‖)+(⟪e,w⟫-⟪e,w'⟫) := by
    unfold poleHeight; ring
  rw [h3]
  linarith [abs_add_le (‖w‖-‖w'‖) (⟪e,w⟫-⟪e,w'⟫)]

theorem midCone_lip (ν τ : ℝ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (w w' : F) :
    ‖midCone e ν τ w-midCone e ν τ w'‖ ≤ ν*(2+τ)*‖w-w'‖ := by
  have h : midCone e ν τ w-midCone e ν τ w' =
      ν • ((poleHeight e w-poleHeight e w') • e+τ • perpPart e (w-w')) := by
    unfold midCone; rw [map_sub]; module
  rw [h,norm_smul,Real.norm_eq_abs,abs_of_nonneg hν,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hν
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,he,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hτ]
  have h1 := poleHeight_lip he w w'
  have h2 := mul_le_mul_of_nonneg_left (norm_perpPart_le he (w-w')) hτ
  linarith

/-- One-sided growth of the height along the axis. -/
theorem poleHeight_growth (κ : ℝ) (w w' : F) (hw : κ*‖w‖ ≤ poleHeight e w)
    (hw' : κ*‖w'‖ ≤ poleHeight e w') (hx : ⟪e,w'⟫ ≤ ⟪e,w⟫) :
    κ*(⟪e,w⟫-⟪e,w'⟫)-‖perpPart e (w-w')‖ ≤ poleHeight e w-poleHeight e w' := by
  by_cases h0 : ‖w‖+‖w'‖ = 0
  · have h1 : w = 0 := norm_eq_zero.mp (by linarith [norm_nonneg w,norm_nonneg w'])
    have h2 : w' = 0 := norm_eq_zero.mp (by linarith [norm_nonneg w,norm_nonneg w'])
    simp [h1,h2,poleHeight]
  have hpos : 0 < ‖w‖+‖w'‖ :=
    lt_of_le_of_ne (add_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm h0)
  have e1 := norm_sq_perpPart he w
  have e2 := norm_sq_perpPart he w'
  have e3 : ⟪perpPart e w+perpPart e w',perpPart e (w-w')⟫ =
      ‖perpPart e w‖^2-‖perpPart e w'‖^2 := by
    rw [map_sub,inner_add_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,real_inner_comm (perpPart e w) (perpPart e w')]
    ring
  have e4 : -((‖w‖+‖w'‖)*‖perpPart e (w-w')‖) ≤
      ⟪perpPart e w+perpPart e w',perpPart e (w-w')⟫ := by
    have h1 := (abs_le.mp (abs_real_inner_le_norm (perpPart e w+perpPart e w')
      (perpPart e (w-w')))).1
    have h2 : ‖perpPart e w+perpPart e w'‖ ≤ ‖w‖+‖w'‖ := (norm_add_le _ _).trans
      (add_le_add (norm_perpPart_le he w) (norm_perpPart_le he w'))
    have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (perpPart e (w-w')))
    linarith
  apply le_of_mul_le_mul_left _ hpos
  have h5 : κ*(‖w‖+‖w'‖) ≤ ‖w‖+‖w'‖+(⟪e,w⟫+⟪e,w'⟫) := by
    unfold poleHeight at hw hw'; linarith
  have h6 := mul_le_mul_of_nonneg_right h5 (sub_nonneg.mpr hx)
  have h7 : (‖w‖+‖w'‖)*(poleHeight e w-poleHeight e w') =
      (‖w‖+‖w'‖+(⟪e,w⟫+⟪e,w'⟫))*(⟪e,w⟫-⟪e,w'⟫)+(‖perpPart e w‖^2-‖perpPart e w'‖^2) := by
    unfold poleHeight; linear_combination e1-e2
  rw [h7,← e3]
  linarith

/-- The path from `w` to the intermediate map has a uniform lower bound. -/
theorem mid_path_lower (ν τ κ : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) : ∃ c : ℝ, 0 < c ∧ ∀ w w' : F,
      κ*‖w‖ ≤ poleHeight e w → κ*‖w'‖ ≤ poleHeight e w' → ∀ s ∈ Icc (0:ℝ) 1,
      c*‖w-w'‖ ≤ ‖(s • w+(1-s) • midCone e ν τ w)-(s • w'+(1-s) • midCone e ν τ w')‖ := by
  have hντ : 0 < ν*τ := mul_pos hν hτ
  have hνκ : 0 < ν*κ := mul_pos hν hκ
  let C := (1+ν/(ν*τ))/(ν*κ)+1/(ν*τ)
  have hC : 0 < C := by positivity
  have key : ∀ w w' : F, κ*‖w‖ ≤ poleHeight e w → κ*‖w'‖ ≤ poleHeight e w' →
      ⟪e,w'⟫ ≤ ⟪e,w⟫ → ∀ s ∈ Icc (0:ℝ) 1,
      ‖w-w'‖ ≤ C*‖(s • w+(1-s) • midCone e ν τ w)-(s • w'+(1-s) • midCone e ν τ w')‖ := by
    intro w w' hw hw' hx s hs
    set d := perpPart e (w-w') with hd
    set D := (s • w+(1-s) • midCone e ν τ w)-(s • w'+(1-s) • midCone e ν τ w') with hD
    let a := s*(⟪e,w⟫-⟪e,w'⟫)+(1-s)*ν*(poleHeight e w-poleHeight e w')
    let b := s+(1-s)*(ν*τ)
    have h1 : D = a • e+b • d := by
      rw [hD,hd]
      unfold midCone
      have e1 : s • w = s • (⟪e,w⟫ • e+perpPart e w) := by rw [axis_add_perp]
      have e2 : s • w' = s • (⟪e,w'⟫ • e+perpPart e w') := by rw [axis_add_perp]
      rw [e1,e2,map_sub]
      simp only [a,b]
      module
    have hs' : 0 ≤ 1-s := sub_nonneg.mpr hs.2
    have hb : ν*τ ≤ b := by
      have : ν*τ ≤ 1 := by nlinarith
      nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr this)]
    have horth : ⟪e,b • d⟫ = 0 := by rw [inner_smul_right,hd,inner_perpPart he,mul_zero]
    have h2 : ν*τ*‖d‖ ≤ ‖D‖ := by
      have := norm_perp_le he a (b • d) horth
      rw [← h1,norm_smul,Real.norm_eq_abs,abs_of_pos (hντ.trans_le hb)] at this
      exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans this
    have h3 : a ≤ ‖D‖ := by
      have := abs_axis_le he a (b • d) horth
      rw [← h1] at this
      exact (le_abs_self a).trans this
    have h4 := poleHeight_growth he κ w w' hw hw' hx
    have hx0 := sub_nonneg.mpr hx
    have h5 : ν*κ*(⟪e,w⟫-⟪e,w'⟫)-ν*‖d‖ ≤ a := by
      have h6 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hs' hν.le)
      have h7 : ν*κ ≤ 1 := by nlinarith
      have h8 := mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr h7)) hx0
      have h9 := mul_nonneg (mul_nonneg hs.1 hν.le) (norm_nonneg d)
      simp only [a]
      rw [← hd] at h6
      nlinarith
    have h10 : ‖d‖ ≤ ‖D‖/(ν*τ) := by
      rw [le_div_iff₀ hντ,mul_comm]; exact h2
    have h11 : ⟪e,w⟫-⟪e,w'⟫ ≤ (‖D‖+ν*(‖D‖/(ν*τ)))/(ν*κ) := by
      rw [le_div_iff₀ hνκ]
      have := mul_le_mul_of_nonneg_left h10 hν.le
      linarith
    have h12 : ‖w-w'‖ ≤ (⟪e,w⟫-⟪e,w'⟫)+‖d‖ := by
      have := axis_add_perp (e := e) (w-w')
      calc ‖w-w'‖ = ‖⟪e,w-w'⟫ • e+perpPart e (w-w')‖ := by rw [this]
        _ ≤ ‖⟪e,w-w'⟫ • e‖+‖perpPart e (w-w')‖ := norm_add_le _ _
        _ = _ := by rw [norm_smul,he,mul_one,inner_sub_right,Real.norm_eq_abs,abs_of_nonneg hx0]
    refine h12.trans ((add_le_add h11 h10).trans (le_of_eq ?_))
    simp only [C]; ring
  refine ⟨C⁻¹,inv_pos.mpr hC,fun w w' hw hw' s hs => ?_⟩
  rw [inv_mul_le_iff₀ hC]
  rcases le_total ⟪e,w'⟫ ⟪e,w⟫ with h | h
  · exact key w w' hw hw' h s hs
  · rw [norm_sub_rev w w',norm_sub_rev (s • w+(1-s) • midCone e ν τ w)]
    exact key w' w hw' hw h s hs

/-! ### Stereographic coordinate -/

omit he in
theorem poleHeight_pos {κ : ℝ} (hκ : 0 < κ) {w : F} (hw0 : w ≠ 0)
    (hw : κ*‖w‖ ≤ poleHeight e w) : 0 < poleHeight e w :=
  (mul_pos hκ (norm_pos_iff.mpr hw0)).trans_le hw

theorem norm_poleCoord_le {κ : ℝ} (hκ : 0 < κ) (w : F) (hw : κ*‖w‖ ≤ poleHeight e w) :
    ‖poleCoord e w‖ ≤ 1/κ := by
  by_cases h0 : w = 0
  · simp [h0,poleCoord,hκ.le]
  have hβ := poleHeight_pos hκ h0 hw
  rw [poleCoord,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hβ),inv_mul_le_iff₀ hβ,
    mul_one_div,le_div_iff₀ hκ]
  have := mul_le_mul_of_nonneg_right (norm_perpPart_le he w) hκ.le
  linarith

theorem inner_poleCoord (w : F) : ⟪e,poleCoord e w⟫ = 0 := by
  rw [poleCoord,inner_smul_right,inner_perpPart he,mul_zero]

/-- The direction is recovered from its stereographic coordinate. -/
theorem poleCoord_inverse (w : F) (hβ : 0 < poleHeight e w) :
    (poleHeight e w)⁻¹ • w = ((1-‖poleCoord e w‖^2)/2) • e+poleCoord e w := by
  have h1 := norm_sq_perpPart he w
  have h2 : ‖poleCoord e w‖^2 = ((poleHeight e w)⁻¹)^2*‖perpPart e w‖^2 := by
    rw [poleCoord,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have h3 : (1-‖poleCoord e w‖^2)/2 = (poleHeight e w)⁻¹*⟪e,w⟫ := by
    rw [h2]
    have h4 : ‖perpPart e w‖^2 = (‖w‖-⟪e,w⟫)*poleHeight e w := by
      unfold poleHeight; linear_combination -h1
    rw [h4]
    have h5 : poleHeight e w = ‖w‖+⟪e,w⟫ := rfl
    have h6 := hβ.ne'
    field_simp
    rw [h5]; ring
  rw [h3,poleCoord,← smul_smul,← smul_add,axis_add_perp]

theorem direction_lip {κ : ℝ} (hκ : 0 < κ) (w w' : F) (hw0 : w ≠ 0) (hw0' : w' ≠ 0)
    (hw : κ*‖w‖ ≤ poleHeight e w) (hw' : κ*‖w'‖ ≤ poleHeight e w') :
    ‖(poleHeight e w)⁻¹ • w-(poleHeight e w')⁻¹ • w'‖ ≤ (1+1/κ)*‖poleCoord e w-poleCoord e w'‖ := by
  rw [poleCoord_inverse he w (poleHeight_pos hκ hw0 hw),
    poleCoord_inverse he w' (poleHeight_pos hκ hw0' hw')]
  set k := poleCoord e w
  set k' := poleCoord e w'
  have hk : ‖k‖ ≤ 1/κ := norm_poleCoord_le he hκ w hw
  have hk' : ‖k'‖ ≤ 1/κ := norm_poleCoord_le he hκ w' hw'
  have h1 : ((1-‖k‖^2)/2) • e+k-(((1-‖k'‖^2)/2) • e+k') =
      ((‖k'‖^2-‖k‖^2)/2) • e+(k-k') := by module
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,he,mul_one,Real.norm_eq_abs]
  have h2 : |(‖k'‖^2-‖k‖^2)/2| ≤ 1/κ*‖k-k'‖ := by
    have h3 : (‖k'‖^2-‖k‖^2)/2 = ((‖k'‖+‖k‖)/2)*(‖k'‖-‖k‖) := by ring
    rw [h3,abs_mul,abs_of_nonneg (by positivity)]
    have h4 := abs_norm_sub_norm_le k' k
    rw [norm_sub_rev] at h4
    exact mul_le_mul (by linarith) h4 (abs_nonneg _) (by positivity)
  linarith

/-- The stereographic coordinate is Lipschitz away from the vertex. -/
theorem poleCoord_lip {κ : ℝ} (hκ : 0 < κ) (w w' : F) (hw0 : w ≠ 0) (hw0' : w' ≠ 0)
    (hw : κ*‖w‖ ≤ poleHeight e w) (hw' : κ*‖w'‖ ≤ poleHeight e w') :
    poleHeight e w'*‖poleCoord e w-poleCoord e w'‖ ≤ (1+2/κ)*‖w-w'‖ := by
  have hβ := poleHeight_pos hκ hw0 hw
  have hβ' := poleHeight_pos hκ hw0' hw'
  have h1 : poleHeight e w' • (poleCoord e w-poleCoord e w') =
      perpPart e (w-w')+(poleHeight e w'-poleHeight e w) • poleCoord e w := by
    have h2 : poleHeight e w' • poleCoord e w' = perpPart e w' := by
      rw [poleCoord,smul_smul,mul_inv_cancel₀ hβ'.ne',one_smul]
    have h3 : poleHeight e w • poleCoord e w = perpPart e w := by
      rw [poleCoord,smul_smul,mul_inv_cancel₀ hβ.ne',one_smul]
    rw [smul_sub,h2,sub_smul,h3,map_sub]; abel
  have h4 : ‖poleHeight e w' • (poleCoord e w-poleCoord e w')‖ =
      poleHeight e w'*‖poleCoord e w-poleCoord e w'‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hβ']
  rw [← h4,h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  have h5 := norm_perpPart_le he (w-w')
  have h6 := poleHeight_lip he w' w
  rw [norm_sub_rev] at h6
  have h7 := mul_le_mul h6 (norm_poleCoord_le he hκ w hw) (norm_nonneg _) (by positivity)
  have h8 : 2*‖w-w'‖*(1/κ) = 2/κ*‖w-w'‖ := by ring
  linarith

/-- The angular part of the final cone is Lipschitz. -/
theorem radial_poleCoord_lip {κ K : ℝ} (hκ : 0 < κ) (hK : 0 ≤ K) (r r' : ℝ) (w w' : F)
    (hw : κ*‖w‖ ≤ poleHeight e w) (hw' : κ*‖w'‖ ≤ poleHeight e w')
    (hr0 : 0 ≤ r) (hr0' : 0 ≤ r') (hr : r ≤ K*‖w‖) (hr' : r' ≤ K*‖w'‖) :
    ‖r • poleCoord e w-r' • poleCoord e w'‖ ≤ 1/κ*|r-r'|+K/κ*(1+2/κ)*‖w-w'‖ := by
  have hB : 0 ≤ K/κ*(1+2/κ)*‖w-w'‖ := by positivity
  by_cases h0 : w = 0
  · have : r = 0 := le_antisymm (by simpa [h0] using hr) hr0
    subst this
    have h1 := mul_le_mul_of_nonneg_left (norm_poleCoord_le he hκ w' hw') hr0'
    rw [zero_smul,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr0',zero_sub,
      abs_neg,abs_of_nonneg hr0']
    linarith
  by_cases h0' : w' = 0
  · have : r' = 0 := le_antisymm (by simpa [h0'] using hr') hr0'
    subst this
    have h1 := mul_le_mul_of_nonneg_left (norm_poleCoord_le he hκ w hw) hr0
    rw [zero_smul,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr0,sub_zero,
      abs_of_nonneg hr0]
    linarith
  have h1 : r • poleCoord e w-r' • poleCoord e w' =
      (r-r') • poleCoord e w+r' • (poleCoord e w-poleCoord e w') := by module
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr0']
  have h2 := mul_le_mul_of_nonneg_left (norm_poleCoord_le he hκ w hw) (abs_nonneg (r-r'))
  have h3 := poleCoord_lip he hκ w w' h0 h0' hw hw'
  have h4 : r' ≤ K/κ*poleHeight e w' := by
    refine hr'.trans ?_
    have := mul_le_mul_of_nonneg_left hw' (div_nonneg hK hκ.le)
    calc K*‖w'‖ = K/κ*(κ*‖w'‖) := by field_simp
      _ ≤ _ := this
  have h5 := mul_le_mul_of_nonneg_right h4 (norm_nonneg (poleCoord e w-poleCoord e w'))
  have h6 := mul_le_mul_of_nonneg_left h3 (div_nonneg hK hκ.le)
  linarith

theorem endCone_dist_sq (lam τ r r' : ℝ) (w w' : F) :
    ‖endCone e lam τ r w-endCone e lam τ r' w'‖^2 =
      lam^2*((r-r')^2+τ^2*‖r • poleCoord e w-r' • poleCoord e w'‖^2) := by
  have h1 : endCone e lam τ r w-endCone e lam τ r' w' =
      lam • ((r-r') • e+τ • (r • poleCoord e w-r' • poleCoord e w')) := by
    unfold endCone; module
  have h2 : ⟪e,τ • (r • poleCoord e w-r' • poleCoord e w')⟫ = 0 := by
    rw [inner_smul_right,inner_sub_right,inner_smul_right,inner_smul_right,inner_poleCoord he,
      inner_poleCoord he]; ring
  rw [h1,norm_smul,mul_pow,norm_sq_axis he _ _ h2,norm_smul,mul_pow,Real.norm_eq_abs,
    Real.norm_eq_abs,sq_abs,sq_abs]

/-! ### The second path -/

theorem second_path_eq (ν τ lam s r : ℝ) (w : F) (hβ : 0 < poleHeight e w) :
    s • midCone e ν τ w+(1-s) • endCone e lam τ r w =
      (s*ν*poleHeight e w+(1-s)*lam*r) • e+
        τ • ((s*ν*poleHeight e w+(1-s)*lam*r) • poleCoord e w) := by
  have h : perpPart e w = poleHeight e w • poleCoord e w := by
    rw [poleCoord,smul_smul,mul_inv_cancel₀ hβ.ne',one_smul]
  unfold midCone endCone
  rw [h]; module

/-- Lower bound from the vertex along the second path. -/
theorem second_path_lower_zero (ν τ lam κ : ℝ) (hν : 0 < ν) (hlam : 0 < lam) (hκ : 0 < κ)
    (r : ℝ) (w : F) (hw : κ*‖w‖ ≤ poleHeight e w) (hr : ‖w‖ ≤ r) (s : ℝ)
    (hs : s ∈ Icc (0:ℝ) 1) :
    min (ν*κ) lam*‖w‖ ≤ ‖s • midCone e ν τ w+(1-s) • endCone e lam τ r w‖ := by
  by_cases h0 : w = 0
  · simp [h0]
  have hβ := poleHeight_pos hκ h0 hw
  rw [second_path_eq he ν τ lam s r w hβ]
  have h1 := abs_axis_le he (s*ν*poleHeight e w+(1-s)*lam*r)
    (τ • ((s*ν*poleHeight e w+(1-s)*lam*r) • poleCoord e w))
    (by rw [inner_smul_right,inner_smul_right,inner_poleCoord he]; ring)
  refine le_trans ?_ ((le_abs_self _).trans h1)
  have hs' := sub_nonneg.mpr hs.2
  have h2 := mul_le_mul_of_nonneg_left hw (mul_nonneg hs.1 hν.le)
  have h3 := mul_le_mul_of_nonneg_left hr (mul_nonneg hs' hlam.le)
  have h4 := mul_le_mul_of_nonneg_right (min_le_left (ν*κ) lam) (mul_nonneg hs.1 (norm_nonneg w))
  have h5 := mul_le_mul_of_nonneg_right (min_le_right (ν*κ) lam) (mul_nonneg hs' (norm_nonneg w))
  nlinarith

/-- The path from the intermediate map to the final cone has a uniform
lower bound. Two points are compared; `hrr` says that the source radius is a
Lipschitz function of `w` on the cones considered. -/
theorem second_path_lower (ν τ lam κ K : ℝ) (hν : 0 < ν) (hτ : 0 < τ) (hlam : 0 < lam)
    (hκ : 0 < κ) (hK : 0 < K) : ∃ c : ℝ, 0 < c ∧ ∀ (r r' : ℝ) (w w' : F), w ≠ 0 → w' ≠ 0 →
      κ*‖w‖ ≤ poleHeight e w → κ*‖w'‖ ≤ poleHeight e w' → ‖w‖ ≤ r → ‖w'‖ ≤ r' →
      (∀ a a' : ℝ, 0 < a → 0 < a' → |a*r-a'*r'| ≤ K*‖a • w-a' • w'‖) →
      ∀ s ∈ Icc (0:ℝ) 1, c*‖w-w'‖ ≤
        ‖(s • midCone e ν τ w+(1-s) • endCone e lam τ r w)-
          (s • midCone e ν τ w'+(1-s) • endCone e lam τ r' w')‖ := by
  let m := min ν (lam/2)
  have hm : 0 < m := lt_min hν (half_pos hlam)
  let M := 1+1/κ
  have hM : 0 < M := by positivity
  let C₂ := 1/τ+1/κ
  have hC₂ : 0 < C₂ := by positivity
  -- bound for `β'‖Δk‖`
  let C₃ := C₂/m
  have hC₃ : 0 < C₃ := by positivity
  -- bound for `|Δβ|`
  let C₄ := (1+lam*(K*M*C₃))/m
  have hC₄ : 0 < C₄ := by positivity
  let C := C₄*(1/κ)+M*C₃
  have hC : 0 < C := by positivity
  refine ⟨C⁻¹,inv_pos.mpr hC,fun r r' w w' h0 h0' hw hw' hr hr' hrr s hs => ?_⟩
  rw [inv_mul_le_iff₀ hC]
  have hβ := poleHeight_pos hκ h0 hw
  have hβ' := poleHeight_pos hκ h0' hw'
  rw [second_path_eq he ν τ lam s r w hβ,second_path_eq he ν τ lam s r' w' hβ']
  set b := poleHeight e w
  set b' := poleHeight e w'
  set k := poleCoord e w
  set k' := poleCoord e w'
  set p := s*ν*b+(1-s)*lam*r
  set p' := s*ν*b'+(1-s)*lam*r'
  have hs' := sub_nonneg.mpr hs.2
  have hk : ‖k‖ ≤ 1/κ := norm_poleCoord_le he hκ w hw
  have h1 : p • e+τ • (p • k)-(p' • e+τ • (p' • k')) = (p-p') • e+τ • (p • k-p' • k') := by
    module
  rw [h1]
  set D := ‖(p-p') • e+τ • (p • k-p' • k')‖
  have horth : ⟪e,τ • (p • k-p' • k')⟫ = 0 := by
    rw [inner_smul_right,inner_sub_right,inner_smul_right,inner_smul_right,inner_poleCoord he,
      inner_poleCoord he]; ring
  have h2 : |p-p'| ≤ D := abs_axis_le he _ _ horth
  have h3 : ‖p • k-p' • k'‖ ≤ D/τ := by
    have := norm_perp_le he (p-p') _ horth
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hτ] at this
    rw [le_div_iff₀ hτ,mul_comm]; exact this
  have hrpos : 0 < r := (norm_pos_iff.mpr h0).trans_le hr
  have hrpos' : 0 < r' := (norm_pos_iff.mpr h0').trans_le hr'
  have hp' : m*b' ≤ p' := by
    have e1 : b' ≤ 2*r' := (poleHeight_le he w').trans (by linarith)
    have e2 := mul_le_mul_of_nonneg_right (min_le_left ν (lam/2)) (mul_nonneg hs.1 hβ'.le)
    have e3 := mul_le_mul_of_nonneg_right (min_le_right ν (lam/2)) (mul_nonneg hs' hβ'.le)
    have e4 := mul_le_mul_of_nonneg_left e1 (mul_nonneg hs' hlam.le)
    simp only [p',m]
    nlinarith
  have hp'0 : 0 < p' := (mul_pos hm hβ').trans_le hp'
  -- the angular coordinate
  have h4 : b'*‖k-k'‖ ≤ C₃*D := by
    have e1 : p' • (k-k') = (p • k-p' • k')-(p-p') • k := by module
    have e2 : p'*‖k-k'‖ ≤ D/τ+D*(1/κ) := by
      have e3 : ‖p' • (k-k')‖ = p'*‖k-k'‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp'0]
      rw [← e3,e1]
      refine (norm_sub_le _ _).trans (add_le_add h3 ?_)
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul h2 hk (norm_nonneg _) (norm_nonneg _)
    have e4 := mul_le_mul_of_nonneg_right hp' (norm_nonneg (k-k'))
    have e5 : C₃*D = (D/τ+D*(1/κ))/m := by simp only [C₃,C₂]; ring
    rw [e5,le_div_iff₀ hm]
    linarith
  -- the normalized radius
  have h5 : |b⁻¹*r-b'⁻¹*r'| ≤ K*(M*‖k-k'‖) :=
    (hrr _ _ (inv_pos.mpr hβ) (inv_pos.mpr hβ')).trans
      (mul_le_mul_of_nonneg_left (direction_lip he hκ w w' h0 h0' hw hw') hK.le)
  have h6 : |b-b'| ≤ C₄*D := by
    have e1 : (b-b')*(s*ν+(1-s)*lam*(b⁻¹*r)) =
        (p-p')-b'*((1-s)*lam*(b⁻¹*r-b'⁻¹*r')) := by
      simp only [p,p']
      field_simp
      ring
    have e2 : m ≤ s*ν+(1-s)*lam*(b⁻¹*r) := by
      have f1 : 1/2 ≤ b⁻¹*r := by
        rw [← div_eq_inv_mul,le_div_iff₀ hβ]
        linarith [poleHeight_le he w]
      have f2 := mul_le_mul_of_nonneg_left f1 (mul_nonneg hs' hlam.le)
      have f3 := mul_le_mul_of_nonneg_left (min_le_left ν (lam/2)) hs.1
      have f4 := mul_le_mul_of_nonneg_left (min_le_right ν (lam/2)) hs'
      simp only [m]
      nlinarith
    have e3 : m*|b-b'| ≤ |(b-b')*(s*ν+(1-s)*lam*(b⁻¹*r))| := by
      rw [abs_mul,abs_of_pos (hm.trans_le e2),mul_comm]
      exact mul_le_mul_of_nonneg_left e2 (abs_nonneg _)
    have e4 : |b'*((1-s)*lam*(b⁻¹*r-b'⁻¹*r'))| ≤ lam*(K*M*C₃)*D := by
      rw [abs_mul,abs_of_pos hβ',abs_mul,abs_of_nonneg (mul_nonneg hs' hlam.le)]
      have f1 : (1-s)*lam ≤ lam := by nlinarith [hs.1]
      have f2 := mul_le_mul f1 h5 (abs_nonneg _) hlam.le
      have f3 := mul_le_mul_of_nonneg_left f2 hβ'.le
      have f4 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hlam.le (mul_nonneg hK.le hM.le))
      calc _ ≤ b'*(lam*(K*(M*‖k-k'‖))) := f3
        _ = lam*(K*M)*(b'*‖k-k'‖) := by ring
        _ ≤ lam*(K*M)*(C₃*D) := f4
        _ = _ := by ring
    have e5 : C₄*D = (D+lam*(K*M*C₃)*D)/m := by simp only [C₄]; ring
    rw [e5,le_div_iff₀ hm,mul_comm]
    refine e3.trans ?_
    rw [e1]
    exact (abs_sub _ _).trans (add_le_add h2 e4)
  have h7 : w-w' = (b-b') • (b⁻¹ • w)+b' • (b⁻¹ • w-b'⁻¹ • w') := by
    rw [smul_sub,smul_smul b' b'⁻¹,mul_inv_cancel₀ hβ'.ne',one_smul,sub_smul,smul_smul b b⁻¹,
      mul_inv_cancel₀ hβ.ne',one_smul]
    abel
  have h8 : ‖b⁻¹ • w‖ ≤ 1/κ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hβ),inv_mul_le_iff₀ hβ,mul_one_div,
      le_div_iff₀ hκ,mul_comm]
    exact hw
  calc ‖w-w'‖ ≤ ‖(b-b') • (b⁻¹ • w)‖+‖b' • (b⁻¹ • w-b'⁻¹ • w')‖ := by
        conv_lhs => rw [h7]
        exact norm_add_le _ _
    _ = |b-b'| * ‖b⁻¹ • w‖+b'*‖b⁻¹ • w-b'⁻¹ • w'‖ := by
        rw [norm_smul,norm_smul b',Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hβ']
    _ ≤ C₄*D*(1/κ)+b'*(M*‖k-k'‖) := add_le_add
        (mul_le_mul h6 h8 (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left (direction_lip he hκ w w' h0 h0' hw hw') hβ'.le)
    _ ≤ C*D := by
        have := mul_le_mul_of_nonneg_left h4 hM.le
        simp only [C]
        nlinarith

end Basic
end PL
