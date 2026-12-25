module

public import MixedGeometry

@[expose] public section

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap
namespace PL

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] [CompleteSpace F] in
/-- Polarization of the metric-defect identity, used in the numerical
separation argument in §6. -/
theorem defect_polarization (D : E →L[ℝ] F) (H : E →L[ℝ] E)
    (hmetric : ∀ x, ‖D x‖^2+‖H x‖^2 = ‖x‖^2) (a b : E) :
    ⟪D a,D b⟫+⟪H a,H b⟫ = ⟪a,b⟫ := by
  have h := hmetric (a+b)
  rw [map_add,map_add,norm_add_sq_real,norm_add_sq_real,norm_add_sq_real] at h
  linarith only [h,hmetric a,hmetric b]

/-- The exact version of the quantitative calculation following (32).
All estimates use the normalized defect scale ‖Hb‖; no division by its
smallest singular value is made. The assumption on w is a secant bound,
not merely a derivative bound. -/
theorem normalized_secant_separation
    (D K : E →L[ℝ] F) (H : E →L[ℝ] E) (a b : E) (w : F)
    (hmetric : ∀ x, ‖D x‖^2+‖H x‖^2 = ‖x‖^2)
    (hisom : ‖D b+K b‖ = ‖b‖)
    (hH : ∀ x, ‖H x‖ ≤ ‖x‖/4)
    (hK : ‖K b‖ ≤ ‖H b‖/4)
    (hw : ‖D.adjoint w‖ ≤ ‖H b‖/64)
    (hinner : ⟪D b,w⟫ ≤ ‖H b‖^2/16)
    (heq : D (a-b) = K b-w) :
    (161/480 : ℝ)*‖H b‖^2 ≤ ⟪b,a-b⟫ := by
  let z := a-b
  let t := ‖H b‖
  let e := ‖z‖
  have hz : D z = K b-w := heq
  have hD (x : E) : ‖D x‖ ≤ ‖x‖ := by
    nlinarith [hmetric x,sq_nonneg ‖H x‖,norm_nonneg (D x),norm_nonneg x]
  have h₁ : ‖D z‖^2 = ⟪D z,K b⟫-⟪z,D.adjoint w⟫ := by
    rw [adjoint_inner_right, ← inner_sub_right, ← hz,real_inner_self_eq_norm_sq]
  have h₂ : ⟪D z,K b⟫ ≤ e*(t/4) := by
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul (hD z) hK (norm_nonneg _) (norm_nonneg _))
  have h₃ : -⟪z,D.adjoint w⟫ ≤ e*(t/64) := by
    rw [← inner_neg_right]
    have h := real_inner_le_norm z (-(D.adjoint w))
    rw [norm_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_left hw (norm_nonneg z))
  have h₄ : ‖H z‖^2 ≤ (e/4)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hH z) 2
  have h₅ : e^2 ≤ e^2/16+17*e*t/64 := by
    change ‖z‖^2 ≤ ‖z‖^2/16+17*‖z‖*t/64
    nlinarith only [hmetric z,h₁,h₂,h₃,h₄]
  have hsmall : e ≤ 17*t/60 := by
    by_cases hzero : e = 0
    · rw [hzero]; positivity
    · have hp : 0 < e := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hzero)
      apply le_of_mul_le_mul_left _ hp
      nlinarith only [h₅]
  have hpolar := defect_polarization D H hmetric b z
  rw [hz,inner_sub_right] at hpolar
  have hi : 2*⟪D b,K b⟫ = t^2-‖K b‖^2 := by
    have hh := congrArg (fun r : ℝ => r^2) hisom
    rw [norm_add_sq_real] at hh
    dsimp [t]
    linarith only [hh,hmetric b]
  have hk2 : ‖K b‖^2 ≤ (t/4)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hK 2
  have hzinner : -(t*(e/4)) ≤ ⟪H b,H z⟫ := by
    have hn := real_inner_le_norm (H b) (-(H z))
    rw [inner_neg_right,norm_neg] at hn
    have hh := mul_le_mul_of_nonneg_left (hH z) (norm_nonneg (H b))
    change ‖H b‖*‖H z‖ ≤ t*(e/4) at hh
    linarith only [hn,hh]
  have hprod := mul_le_mul_of_nonneg_left hsmall (norm_nonneg (H b))
  change (161/480 : ℝ)*t^2 ≤ ⟪b,z⟫
  change t*e ≤ t*(17*t/60) at hprod
  change ⟪D b,w⟫ ≤ t^2/16 at hinner
  nlinarith only [hpolar,hi,hk2,hzinner,hprod,hinner]

/-- Contradiction with complementary slackness in the exact setting.
The remaining asymptotic step in the manuscript must justify the same
bounds with errors absorbed uniformly for each fixed background. -/
theorem normalized_secant_no_collision
    (D K : E →L[ℝ] F) (H : E →L[ℝ] E) (a b : E) (w : F)
    (hmetric : ∀ x, ‖D x‖^2+‖H x‖^2 = ‖x‖^2)
    (hisom : ‖D b+K b‖ = ‖b‖)
    (hH : ∀ x, ‖H x‖ ≤ ‖x‖/4)
    (hK : ‖K b‖ ≤ ‖H b‖/4)
    (hw : ‖D.adjoint w‖ ≤ ‖H b‖/64)
    (hinner : ⟪D b,w⟫ ≤ ‖H b‖^2/16)
    (heq : D (a-b) = K b-w)
    (hcomp : ⟪b,a-b⟫ ≤ 0) (hHinj : Function.Injective H) : b = 0 := by
  have h := normalized_secant_separation D K H a b w hmetric hisom
    hH hK hw hinner heq
  have hn : ‖H b‖ = 0 := by
    nlinarith [sq_nonneg ‖H b‖]
  apply hHinj
  rw [map_zero]
  exact norm_eq_zero.mp hn

end PL
