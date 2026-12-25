module

public import CompactShort

@[expose] public section

open Set
namespace PL
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A finite closed piecewise-affine cover of a convex set transports a
uniform bound on deviations from a fixed linear map to all secants.
In §13 apply this on the comparing segment after localization of the
actual exterior arguments. No bound on the number of pieces crossed
by the segment or on their angles is needed. -/
theorem piecewiseAffine_secant_deviation
    (D : Set E) (hD : Convex ℝ D) (P : E → F) (hP : ContinuousOn P D)
    {k : ℕ} (Q : Fin k → Set E) (hQ : ∀ i, IsClosed (Q i)) (hcov : D ⊆ ⋃ i,Q i)
    (A : Fin k → E →L[ℝ] F) (b : Fin k → F)
    (hPA : ∀ i, ∀ x ∈ Q i ∩ D, P x = A i x+b i)
    (J : E →L[ℝ] F) (ε : ℝ) (hε : 0 < ε)
    (hA : ∀ i, (Q i ∩ D).Nonempty → ‖A i-J‖ ≤ ε) :
    ∀ x ∈ D, ∀ y ∈ D, ‖P x-P y-J (x-y)‖ ≤ ε*‖x-y‖ := by
  let G : E → F := fun x => ε⁻¹ • (P x-J x)
  have hG : ContinuousOn G D := continuousOn_const.smul (hP.sub J.continuous.continuousOn)
  have hpiece (i : Fin k) (x : E) (hx : x ∈ Q i ∩ D) (y : E) (hy : y ∈ Q i ∩ D) :
      ‖G x-G y‖ ≤ ‖x-y‖ := by
    have he : G x-G y = ε⁻¹ • ((A i-J) (x-y)) := by
      dsimp [G]
      rw [hPA i x hx,hPA i y hy,← smul_sub]
      change ε⁻¹ • ((A i x+b i-J x)-(A i y+b i-J y)) =
        ε⁻¹ • (A i (x-y)-J (x-y))
      rw [map_sub,map_sub]
      congr 1
      abel
    rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le),← div_eq_inv_mul]
    apply (div_le_iff₀ hε).mpr
    exact ((A i-J).le_opNorm (x-y)).trans (by
      rw [mul_comm ‖x-y‖ ε]
      exact mul_le_mul_of_nonneg_right (hA i ⟨x,hx⟩) (norm_nonneg _))
  intro x hx y hy
  have h := lipschitzOn_of_finite_closed_cover hD hG hQ hcov hpiece x hx y hy
  have he : G x-G y = ε⁻¹ • (P x-P y-J (x-y)) := by
    dsimp [G]; rw [← smul_sub,map_sub]; congr 1; abel
  rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le),← div_eq_inv_mul] at h
  simpa [mul_comm] using (div_le_iff₀ hε).mp h

/-- The corresponding lower secant bound for a fixed isometric linear
map. In particular the threshold ε < 1 gives injectivity. -/
theorem piecewiseAffine_secant_lower
    (D : Set E) (hD : Convex ℝ D) (P : E → F) (hP : ContinuousOn P D)
    {k : ℕ} (Q : Fin k → Set E) (hQ : ∀ i, IsClosed (Q i)) (hcov : D ⊆ ⋃ i,Q i)
    (A : Fin k → E →L[ℝ] F) (b : Fin k → F)
    (hPA : ∀ i, ∀ x ∈ Q i ∩ D, P x = A i x+b i)
    (J : E →L[ℝ] F) (hJ : ∀ x, ‖J x‖ = ‖x‖)
    (ε : ℝ) (hε : 0 < ε)
    (hA : ∀ i, (Q i ∩ D).Nonempty → ‖A i-J‖ ≤ ε) :
    ∀ x ∈ D, ∀ y ∈ D, (1-ε)*‖x-y‖ ≤ ‖P x-P y‖ := by
  intro x hx y hy
  have h := piecewiseAffine_secant_deviation D hD P hP Q hQ hcov A b hPA J ε hε hA x hx y hy
  have ht := norm_sub_le (P x-P y) (P x-P y-J (x-y))
  rw [sub_sub_cancel,hJ] at ht
  rw [sub_mul,one_mul]
  linarith

end PL
