module

public import FlatDurer.AllAxes.ConstructionDefs

public section

/-!
# `ax_isFace_cells`, part 1: linear algebra in `E3`

Coordinates of the inner product and of the cross product, the dual basis of `(a₁, a₂, a₁ × a₂)`
given by cross products, the bound `‖a × b‖ ≤ ‖a‖ ‖b‖`, and the proportionality of an affine
function vanishing on a triangle to the triangle's normal functional.
-/

namespace FlatDurer
namespace AllAxes
namespace AxC

theorem inner3 (u v : E3) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  ring

theorem cross0 (a b : E3) : crossE a b 0 = a 1 * b 2 - a 2 * b 1 := by simp [crossE]
theorem cross1 (a b : E3) : crossE a b 1 = a 2 * b 0 - a 0 * b 2 := by simp [crossE]
theorem cross2 (a b : E3) : crossE a b 2 = a 0 * b 1 - a 1 * b 0 := by simp [crossE]

theorem inner_cross_left (a b : E3) : inner ℝ (crossE a b) a = 0 := by
  rw [inner3, cross0, cross1, cross2]; ring

theorem inner_cross_right (a b : E3) : inner ℝ (crossE a b) b = 0 := by
  rw [inner3, cross0, cross1, cross2]; ring

/-- First dual vector: `⟪a₂ × n, a₁⟫ = ‖n‖²`. -/
theorem dual1_a1 (a1 a2 : E3) :
    inner ℝ (crossE a2 (crossE a1 a2)) a1 = inner ℝ (crossE a1 a2) (crossE a1 a2) := by
  simp only [inner3, cross0, cross1, cross2]; ring

theorem dual1_a2 (a1 a2 : E3) : inner ℝ (crossE a2 (crossE a1 a2)) a2 = 0 := by
  simp only [inner3, cross0, cross1, cross2]; ring

theorem dual1_n (a1 a2 : E3) : inner ℝ (crossE a2 (crossE a1 a2)) (crossE a1 a2) = 0 := by
  simp only [inner3, cross0, cross1, cross2]; ring

theorem dual2_a1 (a1 a2 : E3) : inner ℝ (crossE (crossE a1 a2) a1) a1 = 0 := by
  simp only [inner3, cross0, cross1, cross2]; ring

theorem dual2_a2 (a1 a2 : E3) :
    inner ℝ (crossE (crossE a1 a2) a1) a2 = inner ℝ (crossE a1 a2) (crossE a1 a2) := by
  simp only [inner3, cross0, cross1, cross2]; ring

theorem dual2_n (a1 a2 : E3) : inner ℝ (crossE (crossE a1 a2) a1) (crossE a1 a2) = 0 := by
  simp only [inner3, cross0, cross1, cross2]; ring

/-- Lagrange's identity. -/
theorem lagrange (a b : E3) :
    inner ℝ (crossE a b) (crossE a b) + (inner ℝ a b) ^ 2 = inner ℝ a a * inner ℝ b b := by
  simp only [inner3, cross0, cross1, cross2]; ring

theorem norm_cross_le (a b : E3) : ‖crossE a b‖ ≤ ‖a‖ * ‖b‖ := by
  have h := lagrange a b
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  have h2 : ‖crossE a b‖ ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by nlinarith [sq_nonneg (inner ℝ a b)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

/-- An affine function vanishing on a triangle is proportional to the normal functional: if
`g ⟂ a₁, a₂` then `⟪g, x⟫ ⟪n, v⟫ = ⟪g, v⟫ ⟪n, x⟫` for `n = a₁ × a₂`. -/
theorem prop_normal (g a1 a2 x v : E3) (h1 : inner ℝ g a1 = 0) (h2 : inner ℝ g a2 = 0) :
    inner ℝ g x * inner ℝ (crossE a1 a2) v = inner ℝ g v * inner ℝ (crossE a1 a2) x := by
  simp only [inner3, cross0, cross1, cross2] at h1 h2 ⊢
  linear_combination
    (a1 0 * (x 1 * v 2 - x 2 * v 1) + a1 1 * (x 2 * v 0 - x 0 * v 2) +
      a1 2 * (x 0 * v 1 - x 1 * v 0)) * h2 -
    (a2 0 * (x 1 * v 2 - x 2 * v 1) + a2 1 * (x 2 * v 0 - x 0 * v 2) +
      a2 2 * (x 0 * v 1 - x 1 * v 0)) * h1

/-- `det (p - c, p' - c, c) = det (p, p', c)`. -/
theorem det_shift (p p' c : E3) :
    inner ℝ (crossE (p - c) (p' - c)) c = inner ℝ (crossE p p') c := by
  simp only [inner3, cross0, cross1, cross2, PiLp.sub_apply]; ring

end AxC
end AllAxes
end FlatDurer
