module

public import FlatDurer.Analysis.Template

public section

/-!
# Analysis: heights of a cell in template coordinates

A cell, pulled back to template coordinates by a plane isometry, is the surface `z = s H̃` with
`H̃(P) = l0 + l1 x + l2 y + σ c h(P)` (`c = 2⁻¹⁶`, `σ = ±1`, `l1² + l2² ≤ 2`).  Its face gradients are
`G_f = (l1, l2) + σ c g_f`.
-/

namespace FlatDurer
namespace Analysis

open Complex

set_option exponentiation.threshold 2000

/-- The height scale of the template in the solid. -/
@[expose] noncomputable def cH : ℝ := (1 / 2) ^ 16

/-- Parameters of the affine part and orientation of a cell. -/
structure HParams where
  l0 : ℝ
  l1 : ℝ
  l2 : ℝ
  σ : ℝ
  hσ : σ = 1 ∨ σ = -1
  hl : l1 ^ 2 + l2 ^ 2 ≤ 2

/-- Height `H̃` of template row `i`. -/
@[expose] noncomputable def HParams.H (hp : HParams) (i : ℕ) : ℝ :=
  hp.l0 + hp.l1 * ((tP i).1 : ℝ) + hp.l2 * ((tP i).2 : ℝ) + hp.σ * cH * (tZ i : ℝ)

/-- Gradient of `H̃` on the face `f`. -/
@[expose] noncomputable def HParams.G (hp : HParams) (f : ℕ × ℕ × ℕ) : ℂ :=
  ⟨hp.l1 + hp.σ * cH * ((grad f).1 : ℝ), hp.l2 + hp.σ * cH * ((grad f).2 : ℝ)⟩

/-- Interpolation by the gradient formula. -/
theorem interp_aux (x0 y0 x1 y1 x2 y2 h1 h2 : ℚ)
    (hD : (x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0) ≠ 0) :
    ((h1 * (y2 - y0) - h2 * (y1 - y0)) / ((x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0))) *
        (x1 - x0) +
      ((h2 * (x1 - x0) - h1 * (x2 - x0)) / ((x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0))) *
        (y1 - y0) = h1 ∧
    ((h1 * (y2 - y0) - h2 * (y1 - y0)) / ((x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0))) *
        (x2 - x0) +
      ((h2 * (x1 - x0) - h1 * (x2 - x0)) / ((x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0))) *
        (y2 - y0) = h2 := by
  set D := (x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0) with hDdef
  constructor
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD, hDdef]; ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD, hDdef]; ring

theorem det2_face_ne {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) :
    det2 (sub2 (tP f.2.1) (tP f.1)) (sub2 (tP f.2.2) (tP f.1)) ≠ 0 := by
  have h := (face_facts f hf).1
  have e : det2 (sub2 (tP f.2.1) (tP f.1)) (sub2 (tP f.2.2) (tP f.1)) =
      (orient2 (templateRow f.1) (templateRow f.2.1) (templateRow f.2.2) : ℚ) / 2 ^ 336 := by
    simp only [det2, sub2, tP, orient2]; push_cast; ring
  have h' : (2 : ℚ) ^ 54 ≤ (orient2 (templateRow f.1) (templateRow f.2.1) (templateRow f.2.2) : ℚ) := by
    exact_mod_cast h
  rw [e]
  have : (0 : ℚ) < (orient2 (templateRow f.1) (templateRow f.2.1) (templateRow f.2.2) : ℚ) :=
    lt_of_lt_of_le (by positivity) h'
  positivity

theorem grad_dot_first {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) {i : ℕ} (hi : tmem i f) :
    dot2 (grad f) (sub2 (tP i) (tP f.1)) = tZ i - tZ f.1 := by
  have hD := det2_face_ne hf
  obtain ⟨a, b, c⟩ := f
  simp only [det2, sub2] at hD
  have key := interp_aux (tP a).1 (tP a).2 (tP b).1 (tP b).2 (tP c).1 (tP c).2
    (tZ b - tZ a) (tZ c - tZ a) hD
  rcases hi with rfl | rfl | rfl
  · simp [dot2, sub2]
  · simpa only [grad, dot2, sub2, det2] using key.1
  · simpa only [grad, dot2, sub2, det2] using key.2

theorem grad_dot {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) {i j : ℕ} (hi : tmem i f)
    (hj : tmem j f) : dot2 (grad f) (sub2 (tP j) (tP i)) = tZ j - tZ i := by
  have h1 := grad_dot_first hf hi
  have h2 := grad_dot_first hf hj
  simp only [dot2, sub2] at h1 h2 ⊢
  linear_combination h2 - h1

/-- The gradient interpolates the heights at the corners. -/
theorem HParams.cdot_G (hp : HParams) {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) {i j : ℕ}
    (hi : tmem i f) (hj : tmem j f) : cdot (hp.G f) (Pc j - Pc i) = hp.H j - hp.H i := by
  have hq := congrArg (fun q : ℚ => (q : ℝ)) (grad_dot hf hi hj)
  simp only [dot2, sub2] at hq
  push_cast at hq
  simp only [cdot, HParams.G, HParams.H, Pc, sub_re, sub_im]
  linear_combination hp.σ * cH * hq

/-- Gradients are below 2. -/
theorem HParams.norm_G_le (hp : HParams) {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) :
    ‖hp.G f‖ ≤ 2 := by
  have hg := grad_small f hf
  have hg' : (((grad f).1 : ℚ) : ℝ) ^ 2 + (((grad f).2 : ℚ) : ℝ) ^ 2 < 25 := by exact_mod_cast hg
  have hσ2 : hp.σ ^ 2 = 1 := by rcases hp.hσ with h | h <;> rw [h] <;> norm_num
  have hl := hp.hl
  have hc : cH ^ 2 = (1 / 2) ^ 32 := by rw [cH]; norm_num
  set a := hp.σ * cH * (((grad f).1 : ℚ) : ℝ)
  set b := hp.σ * cH * (((grad f).2 : ℚ) : ℝ)
  have hab : a ^ 2 + b ^ 2 ≤ 25 * (1 / 2) ^ 32 := by
    have : a ^ 2 + b ^ 2 = hp.σ ^ 2 * cH ^ 2 *
        ((((grad f).1 : ℚ) : ℝ) ^ 2 + (((grad f).2 : ℚ) : ℝ) ^ 2) := by
      simp only [a, b]; ring
    rw [this, hσ2, hc]; nlinarith
  have hn : normSq (hp.G f) ≤ 4 := by
    rw [normSq_apply]
    simp only [HParams.G]
    change (hp.l1 + a) * (hp.l1 + a) + (hp.l2 + b) * (hp.l2 + b) ≤ 4
    nlinarith [sq_nonneg (hp.l1 - 2 * a), sq_nonneg (hp.l2 - 2 * b)]
  rw [Complex.norm_def]
  calc Real.sqrt (normSq (hp.G f)) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hn
    _ = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Around an interior vertex, the faces left of the spokes and right of the spokes are the same,
so any function of the face has the same sum over both. -/
theorem sum_left_eq_sum_right {M : Type*} [AddCommMonoid M] (F : ℕ × ℕ × ℕ → M) {z : ℕ}
    (hz : 3 ≤ z) (hz' : z < 71) :
    ((nbrs z).map (fun w => F (leftFace z w))).sum = ((nbrs z).map (fun w => F (leftFace w z))).sum := by
  have h1 := ((fan_perm_left hz hz').map F).sum_eq
  have h2 := ((fan_perm_right hz hz').map F).sum_eq
  rw [List.map_map] at h1 h2
  exact h1.trans h2.symm

/-- The curvature of `H̃` at an interior vertex is `c² κ_z`:
`Σ_w cdet(G_{R(z,w)}, G_{L(z,w)}) = 2 c² κ_z`. -/
theorem HParams.kappa_sum (hp : HParams) {z : ℕ} (hz : 3 ≤ z) (hz' : z < 71) :
    ((nbrs z).map (fun w => cdet (hp.G (leftFace w z)) (hp.G (leftFace z w)))).sum =
      2 * cH ^ 2 * (kappa z : ℝ) := by
  have hk : kappa z = (1 / 2) *
      ((nbrs z).map (fun w => det2 (grad (leftFace w z)) (grad (leftFace z w)))).sum := by
    unfold kappa
    have e : (templateFaces.filter fun f => tmemB z f) = facesAt z := rfl
    rw [e, ← ((fan_perm_left hz hz').map _).sum_eq, List.map_map]
    congr 2
    apply List.map_congr_left
    intro w hw
    simp only [Function.comp_apply]
    rw [succIn_leftFace hz (mem_nbrs.mp hw)]
  have hσ2 : hp.σ ^ 2 = 1 := by rcases hp.hσ with h | h <;> rw [h] <;> norm_num
  let F : ℕ × ℕ × ℕ → ℝ := fun f => hp.l1 * (((grad f).2 : ℚ) : ℝ) - hp.l2 * (((grad f).1 : ℚ) : ℝ)
  have pt : ∀ w, cdet (hp.G (leftFace w z)) (hp.G (leftFace z w)) =
      hp.σ * cH * F (leftFace z w) + (-(hp.σ * cH) * F (leftFace w z) +
        cH ^ 2 * (((det2 (grad (leftFace w z)) (grad (leftFace z w)) : ℚ) : ℝ))) := by
    intro w
    simp only [cdet, HParams.G, F, det2]
    push_cast
    linear_combination (cH ^ 2 * ((((grad (leftFace w z)).1 : ℚ) : ℝ) * (((grad (leftFace z w)).2 : ℚ) : ℝ) -
      (((grad (leftFace w z)).2 : ℚ) : ℝ) * (((grad (leftFace z w)).1 : ℚ) : ℝ))) * hσ2
  rw [List.map_congr_left (fun w _ => pt w), List.sum_map_add, List.sum_map_add,
    List.sum_map_mul_left, List.sum_map_mul_left, List.sum_map_mul_left,
    sum_left_eq_sum_right F hz hz', hk]
  push_cast
  rw [List.map_map]
  simp only [Function.comp_def]
  ring

end Analysis
end FlatDurer
