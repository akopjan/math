module

public import FlatDurer.Analysis.Plane
public import Mathlib.Analysis.SpecialFunctions.Sqrt

public section

/-!
# Analysis: the exact isometric flattening of a face

A face of the surface `z = s H` with gradient `G` (so that the squared length of an edge over the
plane vector `u` is `|u|² + t (G·u)²`, `t = s²`) is laid out isometrically by the linear map
`Φ(u) = u + k (G·u) G`, `k = t / (1 + √(1 + t|G|²))`.
-/

namespace FlatDurer
namespace Analysis

open Complex

/-- The coefficient of the flattening. -/
@[expose] noncomputable def flatK (t : ℝ) (G : ℂ) : ℝ := t / (1 + Real.sqrt (1 + t * normSq G))

/-- The flattening `Φ(p) = p + k (G·p) G`. -/
@[expose] noncomputable def flat (t : ℝ) (G p : ℂ) : ℂ := p + ((flatK t G * cdot G p : ℝ) : ℂ) * G

section
variable {t : ℝ} (ht : 0 ≤ t) (G : ℂ)
include ht

theorem one_le_sqrt_flat : 1 ≤ Real.sqrt (1 + t * normSq G) := by
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [normSq_nonneg G])

theorem flatK_nonneg : 0 ≤ flatK t G := by
  unfold flatK; have := one_le_sqrt_flat ht G; positivity

theorem flatK_le : flatK t G ≤ t / 2 := by
  unfold flatK
  have := one_le_sqrt_flat ht G
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

/-- The defining identity `2k + k²|G|² = t`. -/
theorem flatK_spec : 2 * flatK t G + flatK t G ^ 2 * normSq G = t := by
  unfold flatK
  set S := Real.sqrt (1 + t * normSq G)
  have hS : S ^ 2 = 1 + t * normSq G := Real.sq_sqrt (by nlinarith [normSq_nonneg G])
  have h1 : 1 ≤ S := one_le_sqrt_flat ht G
  have hne : (1 + S) ≠ 0 := by linarith
  field_simp
  nlinarith [hS]

/-- `k` is `t/2` up to `t²|G|²/8`. -/
theorem abs_flatK_sub_le : |flatK t G - t / 2| ≤ t ^ 2 * normSq G / 8 := by
  have hk0 := flatK_nonneg ht G
  have hk1 := flatK_le ht G
  have hs := flatK_spec ht G
  rw [abs_of_nonpos (by linarith)]
  -- t/2 - k = k² |G|² / 2 ≤ (t/2)² |G|² / 2
  have : t / 2 - flatK t G = flatK t G ^ 2 * normSq G / 2 := by linarith
  rw [neg_sub, this]
  have hn := normSq_nonneg G
  have : flatK t G ^ 2 ≤ (t / 2) ^ 2 := pow_le_pow_left₀ hk0 hk1 2
  nlinarith

end

theorem flat_add (t : ℝ) (G p q : ℂ) : flat t G (p + q) = flat t G p + flat t G q := by
  simp only [flat, cdot_add_right]; push_cast; ring

theorem flat_sub (t : ℝ) (G p q : ℂ) : flat t G p - flat t G q = flat t G (p - q) := by
  simp only [flat, cdot_sub_right]; push_cast; ring

theorem flat_smul (t : ℝ) (G : ℂ) (r : ℝ) (p : ℂ) : flat t G ((r : ℂ) * p) = (r : ℂ) * flat t G p := by
  simp only [flat, cdot_smul_right]; push_cast; ring

/-- The flattening is an isometry of the face: `|Φ u|² = |u|² + t (G·u)²`. -/
theorem normSq_flat {t : ℝ} (ht : 0 ≤ t) (G u : ℂ) :
    normSq (flat t G u) = normSq u + t * cdot G u ^ 2 := by
  have hs := flatK_spec ht G
  have e : normSq (flat t G u) = normSq u + cdot G u ^ 2 * (2 * flatK t G + flatK t G ^ 2 * normSq G) := by
    simp only [flat, normSq_apply, cdot, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
    ring
  rw [e, hs]; ring

/-- The flattening scales determinants by `1 + k|G|²`. -/
theorem cdet_flat (t : ℝ) (G u v : ℂ) :
    cdet (flat t G u) (flat t G v) = (1 + flatK t G * normSq G) * cdet u v := by
  simp only [flat, cdet, cdot, normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
  ring

/-- `|Φ u − u| ≤ (t/2) |G|² |u|`. -/
theorem norm_flat_sub_le {t : ℝ} (ht : 0 ≤ t) (G u : ℂ) :
    ‖flat t G u - u‖ ≤ t / 2 * ‖G‖ ^ 2 * ‖u‖ := by
  have e : flat t G u - u = ((flatK t G * cdot G u : ℝ) : ℂ) * G := by simp [flat]
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (flatK_nonneg ht G)]
  have h1 := abs_cdot_le G u
  have h2 := flatK_le ht G
  have h3 := flatK_nonneg ht G
  have hG := norm_nonneg G
  have hu := norm_nonneg u
  calc flatK t G * |cdot G u| * ‖G‖ ≤ (t / 2) * (‖G‖ * ‖u‖) * ‖G‖ := by gcongr
    _ = t / 2 * ‖G‖ ^ 2 * ‖u‖ := by ring

end Analysis
end FlatDurer
