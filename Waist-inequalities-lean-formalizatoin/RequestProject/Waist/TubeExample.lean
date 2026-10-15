module

public import Mathlib

/-!
# The "rotating ellipse tube": why the projected-density center is not intrinsic

A model of the cross-sections of a thin tube around an arc of a great circle in `𝕊³`
(`n = 3`, `k = 2`).  At the arc parameter `t` the cross-section is an ellipse with semi-axes
`a > b > 0` whose major axis makes the angle `t` with a fixed reference direction.

A great `2`-sphere `S(F)` containing the arc is determined by one more direction `ℓ` in the
normal plane of the arc; the fibre of the projection onto `S(F)` through the core point is the
chord of the cross-section in the direction `θ` orthogonal to `ℓ`.  Its half-length is
`fiberLen a b t θ`.  So the density of the projected measure on `S(F)`, at the core point `t`, is
proportional to `fiberLen a b t θ`.

* `fiberLen_le` / `fiberLen_eq_iff`: the fibre is longest exactly when the major axis points in
  the direction `θ`.
* `tube_argmax_eq`: on one half-turn `t ∈ [0, π)` the projected density relative to the direction
  `θ` has its maximum at the single point `t = θ`.  Different admissible `S(F)` (different `θ`)
  therefore give centers at different places of the arc (`tube_centers_differ`).
* `ellipse_area` : the actual mass of each cross-section, `π a b`, does not depend on `t` at all.

So "the point where the projected density is largest" depends on an auxiliary choice of the
great sphere, not on the piece itself.  This is not a counterexample to the existence of a
continuous choice of good centers; it only shows that this particular recipe does not define a
function of the piece.
-/

public section

noncomputable section

namespace Waist.TubeExample

open Real

/-- Half-length of the chord through the center, in the direction of angle `θ`, of the ellipse
with semi-axes `a, b` whose major axis has angle `α`. -/
def fiberLen (a b α θ : ℝ) : ℝ :=
  a * b / √(b ^ 2 * cos (θ - α) ^ 2 + a ^ 2 * sin (θ - α) ^ 2)

/-- The point `ρ (cos θ, sin θ)` with `ρ = fiberLen a b α θ` lies on the ellipse: in the
coordinates of the ellipse axes it satisfies `x²/a² + y²/b² = 1`. -/
theorem fiberLen_on_ellipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α θ : ℝ) :
    (fiberLen a b α θ * cos (θ - α)) ^ 2 / a ^ 2 +
      (fiberLen a b α θ * sin (θ - α)) ^ 2 / b ^ 2 = 1 := by
  have hD : 0 < b ^ 2 * cos (θ - α) ^ 2 + a ^ 2 * sin (θ - α) ^ 2 := by
    have := sin_sq_add_cos_sq (θ - α)
    rcases eq_or_ne (sin (θ - α)) 0 with h | h
    · have hc : cos (θ - α) ^ 2 = 1 := by rw [h] at this; linarith
      rw [hc, h]; positivity
    · have : 0 < sin (θ - α) ^ 2 := by positivity
      positivity
  unfold fiberLen
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_pow, div_pow, Real.sq_sqrt hD.le]
  field_simp

theorem fiberLen_denom_eq (a b x : ℝ) :
    b ^ 2 * cos x ^ 2 + a ^ 2 * sin x ^ 2 = b ^ 2 + (a ^ 2 - b ^ 2) * sin x ^ 2 := by
  have := sin_sq_add_cos_sq x
  nlinarith

/-- The fibre is never longer than the major semi-axis. -/
theorem fiberLen_le {a b : ℝ} (hb : 0 < b) (hba : b < a) (α θ : ℝ) :
    fiberLen a b α θ ≤ a := by
  unfold fiberLen
  rw [fiberLen_denom_eq]
  have hb2 : b ≤ √(b ^ 2 + (a ^ 2 - b ^ 2) * sin (θ - α) ^ 2) :=
    Real.le_sqrt_of_sq_le (by
      have : 0 ≤ (a ^ 2 - b ^ 2) * sin (θ - α) ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg _)
      linarith)
  rw [div_le_iff₀ (hb.trans_le hb2)]
  nlinarith

/-- The fibre has length `a` exactly when the major axis points in the direction `θ`. -/
theorem fiberLen_eq_iff {a b : ℝ} (hb : 0 < b) (hba : b < a) (α θ : ℝ) :
    fiberLen a b α θ = a ↔ sin (θ - α) = 0 := by
  unfold fiberLen
  rw [fiberLen_denom_eq]
  have ha : 0 < a := hb.trans hba
  have hD : 0 ≤ (a ^ 2 - b ^ 2) * sin (θ - α) ^ 2 :=
    mul_nonneg (by nlinarith) (sq_nonneg _)
  constructor
  · intro h
    have hpos : 0 < √(b ^ 2 + (a ^ 2 - b ^ 2) * sin (θ - α) ^ 2) :=
      Real.sqrt_pos.2 (by positivity)
    rw [div_eq_iff hpos.ne'] at h
    have hs : √(b ^ 2 + (a ^ 2 - b ^ 2) * sin (θ - α) ^ 2) = b := by
      have h' : a * √(b ^ 2 + (a ^ 2 - b ^ 2) * sin (θ - α) ^ 2) = a * b := by linarith
      exact mul_left_cancel₀ ha.ne' h'
    have := congrArg (· ^ 2) hs
    simp only at this
    rw [Real.sq_sqrt (by positivity)] at this
    have h2 : (a ^ 2 - b ^ 2) * sin (θ - α) ^ 2 = 0 := by linarith
    have hab : a ^ 2 - b ^ 2 ≠ 0 := by nlinarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      ((mul_eq_zero.1 h2).resolve_left hab)
  · intro h
    rw [h]
    simp [Real.sqrt_sq hb.le, hb.ne']

/-- **The tube.**  Along a half-turn `t ∈ [0, π)` the projected density at the core point,
relative to the direction `θ ∈ [0, π)`, is maximal at exactly one parameter, namely `t = θ`. -/
theorem tube_argmax_eq {a b : ℝ} (hb : 0 < b) (hba : b < a) {θ : ℝ}
    (hθ : θ ∈ Set.Ico 0 π) :
    {t ∈ Set.Ico 0 π | ∀ s ∈ Set.Ico 0 π, fiberLen a b s θ ≤ fiberLen a b t θ} = {θ} := by
  ext t
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ht, hmax⟩
    have h1 : fiberLen a b θ θ = a := (fiberLen_eq_iff hb hba θ θ).2 (by simp)
    have h2 : fiberLen a b t θ = a :=
      le_antisymm (fiberLen_le hb hba t θ) (h1.symm.le.trans (hmax θ hθ))
    have hs := (fiberLen_eq_iff hb hba t θ).1 h2
    have := (Real.sin_eq_zero_iff_of_lt_of_lt (x := θ - t)
      (by linarith [ht.1, ht.2, hθ.1, hθ.2]) (by linarith [ht.1, ht.2, hθ.1, hθ.2])).1 hs
    linarith
  · rintro rfl
    refine ⟨hθ, fun s _ => ?_⟩
    rw [(fiberLen_eq_iff hb hba t t).2 (by simp)]
    exact fiberLen_le hb hba s t

/-- Two different admissible great spheres (directions `θ₁ ≠ θ₂` in `[0, π)`) put the center
of the same tube at two different points of the arc. -/
theorem tube_centers_differ {a b : ℝ} (hb : 0 < b) (hba : b < a) {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Set.Ico 0 π) (h₂ : θ₂ ∈ Set.Ico 0 π) (hne : θ₁ ≠ θ₂) :
    {t ∈ Set.Ico 0 π | ∀ s ∈ Set.Ico 0 π, fiberLen a b s θ₁ ≤ fiberLen a b t θ₁} ≠
      {t ∈ Set.Ico 0 π | ∀ s ∈ Set.Ico 0 π, fiberLen a b s θ₂ ≤ fiberLen a b t θ₂} := by
  rw [tube_argmax_eq hb hba h₁, tube_argmax_eq hb hba h₂]
  simpa using hne

/-- Rotating a cross-section does not change its mass: for every linear isometry `R` of the
plane, the ellipse `{x²/a² + y²/b² < 1}` and its image under `R` have the same area.  Hence the
mass of the cross-sections of the tube is the same at every `t`, although the projected densities
above depend on `t`. -/
theorem ellipse_rotate_volume (a b : ℝ)
    (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    MeasureTheory.volume
      (R '' {p : EuclideanSpace ℝ (Fin 2) | (p 0 / a) ^ 2 + (p 1 / b) ^ 2 < 1}) =
    MeasureTheory.volume
        {p : EuclideanSpace ℝ (Fin 2) | (p 0 / a) ^ 2 + (p 1 / b) ^ 2 < 1} := by
  rw [R.image_eq_preimage_symm]
  exact R.symm.measurePreserving.measure_preimage_emb
    R.symm.toHomeomorph.measurableEmbedding _

end Waist.TubeExample

end
