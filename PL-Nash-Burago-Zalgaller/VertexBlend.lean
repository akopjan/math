module

public import VertexCone

@[expose] public section

/-! Blending of two maps by a cutoff with small logarithmic derivative (§7).
Both the Lipschitz constant and a uniform lower bound survive the blending. -/

noncomputable section
open Set
open scoped RealInnerProductSpace ContDiff
namespace PL

theorem smoothTransition_lipschitz : ∃ L : ℝ, 1 ≤ L ∧ ∀ x y : ℝ,
    |Real.smoothTransition x-Real.smoothTransition y| ≤ L*|x-y| := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) hc.continuousOn
  refine ⟨max C 1,le_max_right _ _,fun x y => ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (0:ℝ) 1)
    (f := Real.smoothTransition) (C := C)
    (fun z _ => (Real.smoothTransition.contDiffAt (n := 1)).differentiableAt (by norm_num))
    hC (convex_Icc 0 1) (projIcc (0:ℝ) 1 zero_le_one y).2 (projIcc (0:ℝ) 1 zero_le_one x).2
  rw [Real.smoothTransition.projIcc,Real.smoothTransition.projIcc,Real.norm_eq_abs,
    Real.norm_eq_abs] at h
  have h2 : |((projIcc (0:ℝ) 1 zero_le_one x : ℝ)-(projIcc (0:ℝ) 1 zero_le_one y : ℝ))| ≤ |x-y| :=
    abs_projIcc_sub_projIcc _
  exact h.trans (mul_le_mul (le_max_left _ _) h2 (abs_nonneg _) (by positivity))

/-- A smooth cutoff in the radius, with arbitrarily small logarithmic
derivative. It is zero near the vertex and one outside radius `ρ`. -/
theorem exists_log_cutoff (δ ρ : ℝ) (hδ : 0 < δ) (hρ : 0 < ρ) :
    ∃ (ρ₀ : ℝ) (χ : ℝ → ℝ), 0 < ρ₀ ∧ ρ₀ < ρ ∧ (∀ r, χ r ∈ Icc (0:ℝ) 1) ∧
      (∀ r, ρ ≤ r → χ r = 1) ∧ (∀ r, r ≤ ρ₀ → χ r = 0) ∧
      (∀ r r', 0 ≤ r' → r' ≤ r → r'*|χ r-χ r'| ≤ δ*(r-r')) ∧ ContDiffOn ℝ ∞ χ (Ioi 0) := by
  obtain ⟨L,hL1,hL⟩ := smoothTransition_lipschitz
  have hL0 : 0 < L := by linarith
  let T := L/δ
  have hT : 0 < T := div_pos hL0 hδ
  let χ : ℝ → ℝ := fun r => if 0 < r then Real.smoothTransition (1+Real.log (r/ρ)/T) else 0
  have hχ (r) (hr : 0 < r) : χ r = Real.smoothTransition (1+Real.log (r/ρ)/T) := if_pos hr
  refine ⟨ρ*Real.exp (-T),χ,by positivity,?_,?_,?_,?_,?_,?_⟩
  · exact mul_lt_of_lt_one_right hρ (by
      have := Real.exp_lt_exp.mpr (neg_lt_zero.mpr hT)
      rwa [Real.exp_zero] at this)
  · intro r
    by_cases hr : 0 < r
    · rw [hχ r hr]; exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
    · simp [χ,hr]
  · intro r hr
    have hr0 := hρ.trans_le hr
    rw [hχ r hr0]
    apply Real.smoothTransition.one_of_one_le
    have := Real.log_nonneg ((one_le_div hρ).mpr hr)
    linarith [div_nonneg this hT.le]
  · intro r hr
    by_cases hr0 : 0 < r
    · rw [hχ r hr0]
      apply Real.smoothTransition.zero_of_nonpos
      have h1 : Real.log (r/ρ) ≤ -T := by
        rw [Real.log_le_iff_le_exp (div_pos hr0 hρ),div_le_iff₀ hρ,mul_comm]
        exact hr
      have h2 : Real.log (r/ρ)/T ≤ -1 := by
        rw [div_le_iff₀ hT]; linarith
      linarith
    · simp [χ,hr0]
  · intro r r' hr' hrr
    rcases eq_or_lt_of_le hr' with h0 | h0
    · rw [← h0]; simp only [zero_mul,sub_zero]
      exact mul_nonneg hδ.le (h0 ▸ hrr)
    have hr0 := h0.trans_le hrr
    rw [hχ r hr0,hχ r' h0]
    have h1 := hL (1+Real.log (r/ρ)/T) (1+Real.log (r'/ρ)/T)
    have h2 : 1+Real.log (r/ρ)/T-(1+Real.log (r'/ρ)/T) = Real.log (r/r')/T := by
      rw [Real.log_div hr0.ne' hρ.ne',Real.log_div h0.ne' hρ.ne',Real.log_div hr0.ne' h0.ne']
      ring
    have h3 : 0 ≤ Real.log (r/r') := Real.log_nonneg ((one_le_div h0).mpr hrr)
    rw [h2,abs_of_nonneg (div_nonneg h3 hT.le)] at h1
    have h4 : L*(Real.log (r/r')/T) = δ*Real.log (r/r') := by
      simp only [T]; field_simp
    rw [h4] at h1
    have h5 := Real.log_le_sub_one_of_pos (div_pos hr0 h0)
    have h6 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h5 hδ.le)) h0.le
    refine h6.trans (le_of_eq ?_)
    field_simp
  · have h : ContDiffOn ℝ ∞ (fun r => Real.smoothTransition (1+Real.log (r/ρ)/T)) (Ioi 0) := by
      apply Real.smoothTransition.contDiff.comp_contDiffOn
      apply contDiffOn_const.add
      apply ContDiffOn.div_const
      apply ContDiffOn.log
      · exact contDiffOn_id.div_const _
      · intro r hr; exact (div_pos hr hρ).ne'
    exact h.congr fun r hr => hχ r hr

section Blend
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem blend_eq (a b a' b' : F) (s s' : ℝ) :
    (s • a+(1-s) • b)-(s' • a'+(1-s') • b') =
      ((s • a+(1-s) • b)-(s • a'+(1-s) • b'))+(s-s') • (a'-b') := by module

theorem blend_error {a' b' : F} {C δ r r' s s' : ℝ} (hC : 0 ≤ C) (hab : ‖a'-b'‖ ≤ C*r')
    (hslow : r'*|s-s'| ≤ δ*(r-r')) : ‖(s-s') • (a'-b')‖ ≤ C*δ*(r-r') := by
  rw [norm_smul,Real.norm_eq_abs]
  calc |s-s'| * ‖a'-b'‖ ≤ |s-s'| * (C*r') := mul_le_mul_of_nonneg_left hab (abs_nonneg _)
    _ = C*(r'*|s-s'|) := by ring
    _ ≤ C*(δ*(r-r')) := mul_le_mul_of_nonneg_left hslow hC
    _ = _ := by ring

theorem blend_lower {a b a' b' : F} {C δ K W c r r' s s' : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (h : c*W ≤ ‖(s • a+(1-s) • b)-(s • a'+(1-s) • b')‖) (hab : ‖a'-b'‖ ≤ C*r')
    (hslow : r'*|s-s'| ≤ δ*(r-r')) (hr : r-r' ≤ K*W) :
    (c-C*δ*K)*W ≤ ‖(s • a+(1-s) • b)-(s' • a'+(1-s') • b')‖ := by
  rw [blend_eq]
  have h1 := blend_error hC hab hslow
  have h2 := mul_le_mul_of_nonneg_left hr (mul_nonneg hC hδ)
  have h3 := norm_sub_le_norm_add ((s • a+(1-s) • b)-(s • a'+(1-s) • b')) ((s-s') • (a'-b'))
  nlinarith

theorem blend_short {a b a' b' : F} {C δ c d r r' s s' : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hs : s ∈ Icc (0:ℝ) 1) (ha : ‖a-a'‖ ≤ c*d) (hb : ‖b-b'‖ ≤ c*d) (hab : ‖a'-b'‖ ≤ C*r')
    (hslow : r'*|s-s'| ≤ δ*(r-r')) (hr : r-r' ≤ d) :
    ‖(s • a+(1-s) • b)-(s' • a'+(1-s') • b')‖ ≤ (c+C*δ)*d := by
  rw [blend_eq]
  refine (norm_add_le _ _).trans ?_
  have h1 := blend_error hC hab hslow
  have h2 := mul_le_mul_of_nonneg_left hr (mul_nonneg hC hδ)
  have h3 : (s • a+(1-s) • b)-(s • a'+(1-s) • b') = s • (a-a')+(1-s) • (b-b') := by module
  have hs' := sub_nonneg.mpr hs.2
  have h4 : ‖s • (a-a')+(1-s) • (b-b')‖ ≤ c*d := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs.1,
      abs_of_nonneg hs']
    have h5 := mul_le_mul_of_nonneg_left ha hs.1
    have h6 := mul_le_mul_of_nonneg_left hb hs'
    linarith
  rw [h3]
  linarith

end Blend

/-! ### The two stages for a pair of points -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Two values `(r,w)`, `(r',w')` of the source radius and of the derivative. -/
structure ConePair (e : F) (κ K r r' : ℝ) (w w' : F) : Prop where
  pole : κ*‖w‖ ≤ poleHeight e w
  pole' : κ*‖w'‖ ≤ poleHeight e w'
  le : ‖w‖ ≤ r
  le' : ‖w'‖ ≤ r'
  ge : r ≤ K*‖w‖
  ge' : r' ≤ K*‖w'‖
  rad : ∀ a a' : ℝ, 0 < a → 0 < a' → |a*r-a'*r'| ≤ K*‖a • w-a' • w'‖

theorem ConePair.radius {e : F} {κ K r r' : ℝ} {w w' : F} (H : ConePair e κ K r r' w w') :
    r-r' ≤ K*‖w-w'‖ := by
  have := H.rad 1 1 one_pos one_pos
  rw [one_mul,one_mul,one_smul,one_smul] at this
  exact (le_abs_self _).trans this

theorem ConePair.symm {e : F} {κ K r r' : ℝ} {w w' : F} (H : ConePair e κ K r r' w w') :
    ConePair e κ K r' r w' w where
  pole := H.pole'
  pole' := H.pole
  le := H.le'
  le' := H.le
  ge := H.ge'
  ge' := H.ge
  rad := fun a a' ha ha' => by
    rw [abs_sub_comm,norm_sub_rev]; exact H.rad a' a ha' ha

theorem midCone_zero (e : F) (ν τ : ℝ) : midCone e ν τ 0 = 0 := by
  simp [midCone,poleHeight]

theorem midCone_norm_le {e : F} (he : ‖e‖ = 1) (ν τ : ℝ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (w : F) :
    ‖midCone e ν τ w‖ ≤ ν*(2+τ)*‖w‖ := by
  have := midCone_lip he ν τ hν hτ w 0
  rwa [midCone_zero,sub_zero,sub_zero] at this

theorem endCone_norm_le {e : F} (he : ‖e‖ = 1) {lam τ κ r : ℝ} (hlam : 0 ≤ lam) (hτ : 0 ≤ τ)
    (hκ : 0 < κ) (hr : 0 ≤ r) (w : F) (hw : κ*‖w‖ ≤ poleHeight e w) :
    ‖endCone e lam τ r w‖ ≤ lam*(1+τ/κ)*r := by
  unfold endCone
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hlam hr)]
  have h1 : ‖e+τ • poleCoord e w‖ ≤ 1+τ/κ := by
    refine (norm_add_le _ _).trans ?_
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hτ]
    have := mul_le_mul_of_nonneg_left (norm_poleCoord_le he hκ w hw) hτ
    rw [mul_one_div] at this
    linarith
  calc lam*r*‖e+τ • poleCoord e w‖ ≤ lam*r*(1+τ/κ) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hlam hr)
    _ = _ := by ring

/-- First stage: the exterior map `w + R` is blended into the intermediate map. -/
theorem first_stage {e : F} (he : ‖e‖ = 1) (ν τ κ : ℝ) (hν : 0 < ν) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hν3 : ν*(2+τ) ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1) : ∃ c : ℝ, 0 < c ∧
    ∀ (K r r' : ℝ) (w w' R R' : F), ConePair e κ K r r' w w' → 0 ≤ r' →
      ∀ (ε δ s s' : ℝ), 0 ≤ δ → s ∈ Icc (0:ℝ) 1 → ‖R-R'‖ ≤ ε*‖w-w'‖ → ‖R'‖ ≤ r' →
        r'*|s-s'| ≤ δ*(r-r') →
        (c-ε-3*δ*K)*‖w-w'‖ ≤ ‖(s • (w+R)+(1-s) • midCone e ν τ w)-
          (s' • (w'+R')+(1-s') • midCone e ν τ w')‖ := by
  have hν1 : ν ≤ 1 := by nlinarith
  obtain ⟨c,hc,hl⟩ := mid_path_lower he ν τ κ hν hν1 hτ hτ1 hκ hκ1
  refine ⟨c,hc,fun K r r' w w' R R' H hr' ε δ s s' hδ hs hR hR' hslow => ?_⟩
  refine blend_lower (C := 3) (by norm_num) hδ ?_ ?_ hslow H.radius
  · have h1 := hl w w' H.pole H.pole' s hs
    have h2 : (s • (w+R)+(1-s) • midCone e ν τ w)-(s • (w'+R')+(1-s) • midCone e ν τ w') =
        ((s • w+(1-s) • midCone e ν τ w)-(s • w'+(1-s) • midCone e ν τ w'))+s • (R-R') := by
      module
    rw [h2]
    have h3 := norm_sub_le_norm_add
      ((s • w+(1-s) • midCone e ν τ w)-(s • w'+(1-s) • midCone e ν τ w')) (s • (R-R'))
    have h4 : ‖s • (R-R')‖ ≤ ε*‖w-w'‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hR
    linarith
  · refine (norm_sub_le _ _).trans ?_
    have h1 := norm_add_le w' R'
    have h2 := midCone_norm_le he ν τ hν.le hτ.le w'
    have h3 := mul_le_mul_of_nonneg_right hν3 (norm_nonneg w')
    linarith [H.le']

/-- Second stage: the intermediate map is blended into the final cone. -/
theorem second_stage {e : F} (he : ‖e‖ = 1) (ν τ lam κ K : ℝ) (hν : 0 < ν) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (hν3 : ν*(2+τ) ≤ 1) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hκ : 0 < κ)
    (hK : 0 < K) : ∃ c : ℝ, 0 < c ∧
    ∀ (r r' : ℝ) (w w' : F), ConePair e κ K r r' w w' → 0 ≤ r → 0 ≤ r' →
      ∀ (δ s s' : ℝ), 0 ≤ δ → s ∈ Icc (0:ℝ) 1 → r'*|s-s'| ≤ δ*(r-r') →
        (c-(2+1/κ)*δ*K)*‖w-w'‖ ≤ ‖(s • midCone e ν τ w+(1-s) • endCone e lam τ r w)-
          (s' • midCone e ν τ w'+(1-s') • endCone e lam τ r' w')‖ := by
  obtain ⟨c₁,hc₁,hl⟩ := second_path_lower he ν τ lam κ K hν hτ hlam hκ hK
  have hz := second_path_lower_zero he ν τ lam κ hν hlam hκ
  let c := min c₁ (min (ν*κ) lam)
  have hc : 0 < c := lt_min hc₁ (lt_min (mul_pos hν hκ) hlam)
  have hE0 : ∀ r, r = 0 → endCone e lam τ r 0 = 0 := by
    rintro _ rfl; simp [endCone]
  refine ⟨c,hc,fun r r' w w' H hr hr' δ s s' hδ hs hslow => ?_⟩
  refine blend_lower (C := 2+1/κ) (by positivity) hδ ?_ ?_ hslow H.radius
  · by_cases h0 : w = 0
    · subst h0
      have : r = 0 := le_antisymm (by simpa using H.ge) hr
      rw [midCone_zero,hE0 r this,smul_zero,smul_zero,add_zero,zero_sub,zero_sub,norm_neg,norm_neg]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans
        (hz r' w' H.pole' H.le' s hs)
    by_cases h0' : w' = 0
    · subst h0'
      have : r' = 0 := le_antisymm (by simpa using H.ge') hr'
      rw [midCone_zero,hE0 r' this,smul_zero,smul_zero,add_zero,sub_zero,sub_zero]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans
        (hz r w H.pole H.le s hs)
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans
      (hl r r' w w' h0 h0' H.pole H.pole' H.le H.le' H.rad s hs)
  · refine (norm_sub_le _ _).trans ?_
    have h2 := midCone_norm_le he ν τ hν.le hτ.le w'
    have h3 := mul_le_mul_of_nonneg_right hν3 (norm_nonneg w')
    have h4 := endCone_norm_le he hlam.le hτ.le hκ hr' w' H.pole'
    have h5 : lam*(1+τ/κ) ≤ 1+1/κ := by
      have h6 : 1+τ/κ ≤ 1+1/κ := by
        have := div_le_div_of_nonneg_right hτ1 hκ.le
        linarith
      have h7 : 0 ≤ 1+τ/κ := by positivity
      nlinarith
    have h8 := mul_le_mul_of_nonneg_right h5 hr'
    linarith [H.le']

/-- The first stage is short. -/
theorem first_stage_short {e : F} (he : ‖e‖ = 1) (ν τ : ℝ) (hν : 0 < ν) (hτ : 0 < τ)
    (hν3 : ν*(2+τ) ≤ 1) (M d r r' : ℝ) (hM : ν*(2+τ) ≤ M) (a a' w w' : F)
    (ha : ‖a-a'‖ ≤ M*d) (hw : ‖w-w'‖ ≤ d) (hw' : ‖w'‖ ≤ r') (ha' : ‖a'‖ ≤ 2*r')
    (δ s s' : ℝ) (hδ : 0 ≤ δ) (hs : s ∈ Icc (0:ℝ) 1) (hslow : r'*|s-s'| ≤ δ*(r-r'))
    (hr : r-r' ≤ d) :
    ‖(s • a+(1-s) • midCone e ν τ w)-(s' • a'+(1-s') • midCone e ν τ w')‖ ≤ (M+3*δ)*d := by
  have h0 : 0 ≤ ν*(2+τ) := by positivity
  refine blend_short (by norm_num) hδ hs ha ?_ ?_ hslow hr
  · refine (midCone_lip he ν τ hν.le hτ.le w w').trans ?_
    exact (mul_le_mul_of_nonneg_left hw h0).trans
      (mul_le_mul_of_nonneg_right hM ((norm_nonneg _).trans hw))
  · refine (norm_sub_le _ _).trans ?_
    have h2 := midCone_norm_le he ν τ hν.le hτ.le w'
    have h3 := mul_le_mul_of_nonneg_right hν3 (norm_nonneg w')
    linarith

/-- The second stage is short. -/
theorem second_stage_short {e : F} (he : ‖e‖ = 1) (ν τ lam κ : ℝ) (hν : 0 < ν) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (hν3 : ν*(2+τ) ≤ 1) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hκ : 0 < κ)
    (M d r r' : ℝ) (hM : ν*(2+τ) ≤ M) (w w' : F) (hw : ‖w-w'‖ ≤ d) (hw' : ‖w'‖ ≤ r')
    (hpole : κ*‖w'‖ ≤ poleHeight e w')
    (hE : ‖endCone e lam τ r w-endCone e lam τ r' w'‖ ≤ M*d)
    (δ s s' : ℝ) (hδ : 0 ≤ δ) (hs : s ∈ Icc (0:ℝ) 1) (hslow : r'*|s-s'| ≤ δ*(r-r'))
    (hr : r-r' ≤ d) :
    ‖(s • midCone e ν τ w+(1-s) • endCone e lam τ r w)-
      (s' • midCone e ν τ w'+(1-s') • endCone e lam τ r' w')‖ ≤ (M+(2+1/κ)*δ)*d := by
  have h0 : 0 ≤ ν*(2+τ) := by positivity
  have hr' : 0 ≤ r' := (norm_nonneg _).trans hw'
  refine blend_short (by positivity) hδ hs ?_ hE ?_ hslow hr
  · refine (midCone_lip he ν τ hν.le hτ.le w w').trans ?_
    exact (mul_le_mul_of_nonneg_left hw h0).trans
      (mul_le_mul_of_nonneg_right hM ((norm_nonneg _).trans hw))
  · refine (norm_sub_le _ _).trans ?_
    have h2 := midCone_norm_le he ν τ hν.le hτ.le w'
    have h3 := mul_le_mul_of_nonneg_right hν3 (norm_nonneg w')
    have h4 := endCone_norm_le he hlam.le hτ.le hκ hr' w' hpole
    have h5 : lam*(1+τ/κ) ≤ 1+1/κ := by
      have h6 : 1+τ/κ ≤ 1+1/κ := by
        have := div_le_div_of_nonneg_right hτ1 hκ.le
        linarith
      have h7 : 0 ≤ 1+τ/κ := by positivity
      nlinarith
    have h8 := mul_le_mul_of_nonneg_right h5 hr'
    linarith

/-- For small `τ` the final cone is short. -/
theorem endCone_short {e : F} (he : ‖e‖ = 1) (lam κ K : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1)
    (hκ : 0 < κ) (hK : 0 ≤ K) : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ, 0 < τ → τ ≤ τ₀ →
    ∀ (r r' d : ℝ) (w w' : F), κ*‖w‖ ≤ poleHeight e w → κ*‖w'‖ ≤ poleHeight e w' →
      0 ≤ r → 0 ≤ r' → r ≤ K*‖w‖ → r' ≤ K*‖w'‖ → |r-r'| ≤ d → ‖w-w'‖ ≤ d →
      ‖endCone e lam τ r w-endCone e lam τ r' w'‖ ≤ (1+lam)/2*d := by
  let C := 1/κ+K/κ*(1+2/κ)
  have hC : 0 < C := by positivity
  let t := (1-lam)/(2*C)
  have ht : 0 < t := div_pos (sub_pos.mpr hlam1) (by positivity)
  refine ⟨t,ht,fun τ hτ hτt r r' d w w' hw hw' hr hr' hrw hrw' hrd hwd => ?_⟩
  have h1 := radial_poleCoord_lip he hκ hK r r' w w' hw hw' hr hr' hrw hrw'
  have hd : 0 ≤ d := (abs_nonneg _).trans hrd
  have h2 : ‖r • poleCoord e w-r' • poleCoord e w'‖ ≤ C*d := by
    have e1 := mul_le_mul_of_nonneg_left hrd (one_div_nonneg.mpr hκ.le)
    have e2 := mul_le_mul_of_nonneg_left hwd (by positivity : 0 ≤ K/κ*(1+2/κ))
    simp only [C]; linarith
  have h3 : endCone e lam τ r w-endCone e lam τ r' w' =
      lam • ((r-r') • e+τ • (r • poleCoord e w-r' • poleCoord e w')) := by
    unfold endCone; module
  rw [h3,norm_smul,Real.norm_eq_abs,abs_of_pos hlam]
  have h4 : ‖(r-r') • e+τ • (r • poleCoord e w-r' • poleCoord e w')‖ ≤ d+τ*(C*d) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,he,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hτ]
    exact add_le_add hrd (mul_le_mul_of_nonneg_left h2 hτ.le)
  have h5 : τ*C ≤ (1-lam)/2 := by
    have := mul_le_mul_of_nonneg_right hτt hC.le
    have h6 : t*C = (1-lam)/2 := by simp only [t]; field_simp
    linarith
  have h7 := mul_le_mul_of_nonneg_right h5 hd
  have h8 : 0 ≤ (1-lam)/2*d := mul_nonneg (by linarith) hd
  calc lam*‖(r-r') • e+τ • (r • poleCoord e w-r' • poleCoord e w')‖ ≤ lam*(d+τ*(C*d)) :=
        mul_le_mul_of_nonneg_left h4 hlam.le
    _ ≤ (1+lam)/2*d := by nlinarith

end PL
