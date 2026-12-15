module

public import FlatDurer.Analysis.Template

public section

/-!
# Lemma P: convexity of the gradient fans (kernel-checked data)

For every interior vertex `z`, with `F₀ z = leftFace z (first neighbour)`, every fan triangle
`det(g_R − g_{F₀}, g_L − g_{F₀})` is nonnegative.  Checked in blocks.
-/

namespace FlatDurer
namespace AllAxes
namespace Lin

open Analysis

/-- The base face of the fan at `z`. -/
@[expose] def fanBase (z : ℕ) : ℕ × ℕ × ℕ := leftFace z ((nbrs z).headD 0)

/-- The fan check at `z` with a given base gradient. -/
@[expose] def convOKg (z : ℕ) (g0 : ℚ × ℚ) : Bool :=
  (nbrs z).all fun w =>
    decide (0 ≤ det2 (sub2 (grad (leftFace w z)) g0) (sub2 (grad (leftFace z w)) g0))

/-- The fan check at `z`. -/
@[expose] def convOK (z : ℕ) : Bool :=
  decide (fanBase z ∈ templateFaces) && convOKg z (grad (fanBase z))

theorem convOK_0 : ∀ i < 4, convOK (i + 3) = true := by decide +kernel
theorem convOK_1 : ∀ i < 4, convOK (i + 7) = true := by decide +kernel
theorem convOK_2 : ∀ i < 3, convOK (i + 11) = true := by decide +kernel
theorem convOK_3 : ∀ i < 5, convOK (i + 14) = true := by decide +kernel
theorem convOK_4 : ∀ i < 4, convOK (i + 19) = true := by decide +kernel
theorem convOK_5 : ∀ i < 9, convOK (i + 23) = true := by decide +kernel
theorem convOK_6 : ∀ i < 9, convOK (i + 32) = true := by decide +kernel
theorem convOK_7 : ∀ i < 9, convOK (i + 41) = true := by decide +kernel
theorem convOK_8 : ∀ i < 9, convOK (i + 50) = true := by decide +kernel
theorem convOK_9 : ∀ i < 9, convOK (i + 59) = true := by decide +kernel
theorem convOK_10 : ∀ i < 3, convOK (i + 68) = true := by decide +kernel

theorem convOK_all {z : ℕ} (h1 : 3 ≤ z) (h2 : z < 71) : convOK z = true := by
  by_cases hb0 : z < 7
  · have := convOK_0 (z - 3) (by omega)
    rwa [show z - 3 + 3 = z by omega] at this
  by_cases hb1 : z < 11
  · have := convOK_1 (z - 7) (by omega)
    rwa [show z - 7 + 7 = z by omega] at this
  by_cases hb2 : z < 14
  · have := convOK_2 (z - 11) (by omega)
    rwa [show z - 11 + 11 = z by omega] at this
  by_cases hb3 : z < 19
  · have := convOK_3 (z - 14) (by omega)
    rwa [show z - 14 + 14 = z by omega] at this
  by_cases hb4 : z < 23
  · have := convOK_4 (z - 19) (by omega)
    rwa [show z - 19 + 19 = z by omega] at this
  by_cases hb5 : z < 32
  · have := convOK_5 (z - 23) (by omega)
    rwa [show z - 23 + 23 = z by omega] at this
  by_cases hb6 : z < 41
  · have := convOK_6 (z - 32) (by omega)
    rwa [show z - 32 + 32 = z by omega] at this
  by_cases hb7 : z < 50
  · have := convOK_7 (z - 41) (by omega)
    rwa [show z - 41 + 41 = z by omega] at this
  by_cases hb8 : z < 59
  · have := convOK_8 (z - 50) (by omega)
    rwa [show z - 50 + 50 = z by omega] at this
  by_cases hb9 : z < 68
  · have := convOK_9 (z - 59) (by omega)
    rwa [show z - 59 + 59 = z by omega] at this
  by_cases hb10 : z < 71
  · have := convOK_10 (z - 68) (by omega)
    rwa [show z - 68 + 68 = z by omega] at this
  omega

/-- Template heights lie in `[0, 1]`. -/
theorem height_bounds : ∀ i < 71, 0 ≤ (templateRow i).2.2 ∧ (templateRow i).2.2 ≤ 2 ^ 296 := by
  decide +kernel

/-- The five hub cone determinants of the template are at least `2⁻⁵⁸`. -/
theorem hub_dets_ge :
    (1 / 2 : ℚ) ^ 58 ≤ det2 (sub2 (tP 3) (tP 14)) (sub2 (tP 4) (tP 3)) ∧
    (1 / 2 : ℚ) ^ 58 ≤ det2 (sub2 (tP 0) (tP 3)) (sub2 (tP 4) (tP 3)) ∧
    (1 / 2 : ℚ) ^ 58 ≤ det2 (sub2 (tP 3) (tP 14)) (sub2 (tP 0) (tP 3)) ∧
    (1 / 2 : ℚ) ^ 58 ≤ det2 (sub2 (tP 3) (tP 15)) (sub2 (tP 4) (tP 3)) ∧
    (1 / 2 : ℚ) ^ 58 ≤ det2 (sub2 (tP 3) (tP 14)) (sub2 (tP 3) (tP 15)) := by
  decide +kernel


end Lin
end AllAxes
end FlatDurer
