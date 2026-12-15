module

public import FlatDurer.ConjectureDefs
public import FlatDurer.Geometry.Cap

public section

/-!
# Geometry: the face angles of the caps are bounded below

Every angle of every face of the cap below `ABD` is at least `2⁻³³⁸`, for every squeeze factor
`0 < s ≤ 1`.  The planar determinant of two edge vectors of a cap face does not depend on `s` and
is a nonzero integer over `2³³⁶`, and every edge vector has length at most `2`.
-/

namespace FlatDurer

open InnerProductGeometry

set_option exponentiation.threshold 400

/-- A row in the box `0 ≤ X, Y ≤ 2¹⁶⁸`, `-2³¹² ≤ Z ≤ 0`. -/
@[expose] def capRowOK (d : ℤ × ℤ × ℤ) : Bool :=
  decide (0 ≤ d.1) && decide (d.1 ≤ 2 ^ 168) && decide (0 ≤ d.2.1) && decide (d.2.1 ≤ 2 ^ 168) &&
    decide (-2 ^ 312 ≤ d.2.2) && decide (d.2.2 ≤ 0)

/-- The rows of every cap face lie in the box. -/
theorem cap_rows_ok : templateFaces.all (fun f =>
    capRowOK (solidRow (cellEntry 0 f).1) && capRowOK (solidRow (cellEntry 0 f).2.1) &&
      capRowOK (solidRow (cellEntry 0 f).2.2)) = true := by
  decide +kernel

/-- A point of the unit box `0 ≤ x, y ≤ 1`, `-1 ≤ z ≤ 0`. -/
@[expose] def InBox (x : E3) : Prop :=
  0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ -1 ≤ x 2 ∧ x 2 ≤ 0

theorem inBox_of {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {d : ℤ × ℤ × ℤ} (h : capRowOK d = true) :
    InBox (sqp s d) := by
  simp only [capRowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have e1 : (0 : ℝ) ≤ d.1 := by exact_mod_cast h1
  have e2 : (d.1 : ℝ) ≤ 2 ^ 168 := by exact_mod_cast h2
  have e3 : (0 : ℝ) ≤ d.2.1 := by exact_mod_cast h3
  have e4 : (d.2.1 : ℝ) ≤ 2 ^ 168 := by exact_mod_cast h4
  have e5 : -(2 : ℝ) ^ 312 ≤ d.2.2 := by exact_mod_cast h5
  have e6 : (d.2.2 : ℝ) ≤ 0 := by exact_mod_cast h6
  have hp1 : (0 : ℝ) < 2 ^ 168 := by positivity
  have hp2 : (0 : ℝ) < 2 ^ 312 := by positivity
  have hz1 : -1 ≤ (d.2.2 : ℝ) / 2 ^ 312 := by
    rw [le_div_iff₀ hp2]; linarith
  have hz2 : (d.2.2 : ℝ) / 2 ^ 312 ≤ 0 := div_nonpos_of_nonpos_of_nonneg e6 hp2.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sqp_apply0]; positivity
  · rw [sqp_apply0, div_le_one hp1]; exact e2
  · rw [sqp_apply1]; positivity
  · rw [sqp_apply1, div_le_one hp1]; exact e4
  · rw [sqp_apply2]; nlinarith
  · rw [sqp_apply2]; nlinarith

theorem norm_sub_le_two {p q : E3} (hp : InBox p) (hq : InBox q) : ‖q - p‖ ≤ 2 := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hq
  have h := real_inner_self_eq_norm_sq (q - p)
  rw [inner_eq3] at h
  simp only [PiLp.sub_apply] at h
  have h0 : (q 0 - p 0) * (q 0 - p 0) ≤ 1 := by nlinarith
  have h1 : (q 1 - p 1) * (q 1 - p 1) ≤ 1 := by nlinarith
  have h2 : (q 2 - p 2) * (q 2 - p 2) ≤ 1 := by nlinarith
  nlinarith [norm_nonneg (q - p)]

/-- Lagrange's identity, as an inequality for the third component of the cross product. -/
theorem lagrange_le (u v : E3) :
    (u 0 * v 1 - u 1 * v 0) ^ 2 ≤ inner ℝ u u * inner ℝ v v - inner ℝ u v * inner ℝ u v := by
  rw [inner_eq3, inner_eq3, inner_eq3]
  nlinarith [sq_nonneg (u 0 * v 2 - u 2 * v 0), sq_nonneg (u 1 * v 2 - u 2 * v 1)]

/-- An angle bound from the planar determinant and the lengths. -/
theorem angle_ge_of {u v : E3} (hD : (1 / 2 : ℝ) ^ 336 ≤ |u 0 * v 1 - u 1 * v 0|)
    (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 2) : (1 / 2 : ℝ) ^ 338 ≤ angle u v := by
  have hsin := sin_angle_mul_norm_mul_norm u v
  have hsq : |u 0 * v 1 - u 1 * v 0| ≤
      √(inner ℝ u u * inner ℝ v v - inner ℝ u v * inner ℝ u v) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (lagrange_le u v)
  have hs0 : 0 ≤ Real.sin (angle u v) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg u v) (angle_le_pi u v)
  have hprod : ‖u‖ * ‖v‖ ≤ 4 := by nlinarith [norm_nonneg u, norm_nonneg v]
  have h2 : Real.sin (angle u v) * (‖u‖ * ‖v‖) ≤ Real.sin (angle u v) * 4 :=
    mul_le_mul_of_nonneg_left hprod hs0
  have h3 : Real.sin (angle u v) ≤ angle u v := Real.sin_le (angle_nonneg u v)
  have h4 : (1 / 2 : ℝ) ^ 338 = (1 / 2 : ℝ) ^ 336 / 4 := by
    rw [show (338 : ℕ) = 336 + 2 by norm_num, pow_add]; ring
  rw [h4]
  generalize (1 / 2 : ℝ) ^ 336 = c at hD ⊢
  generalize √(inner ℝ u u * inner ℝ v v - inner ℝ u v * inner ℝ u v) = X at hsq hsin
  generalize Real.sin (angle u v) * (‖u‖ * ‖v‖) = Y at hsin h2
  linarith

/-- The planar determinant of the edge vectors `b - a`, `c - a`. -/
@[expose] noncomputable def det3 (a b c : E3) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- Relabelling the corners changes the planar determinant at most by its sign. -/
theorem abs_det3_perm {a b c p q r : E3} (hp : p = a ∨ p = b ∨ p = c) (hq : q = a ∨ q = b ∨ q = c)
    (hr : r = a ∨ r = b ∨ r = c) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    |det3 p q r| = |det3 a b c| := by
  have key : det3 p q r = det3 a b c ∨ det3 p q r = -det3 a b c := by
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      rcases hr with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hpq
        | exact absurd rfl hpr
        | exact absurd rfl hqr
        | (left; unfold det3; ring1)
        | (right; unfold det3; ring1)
  rcases key with h | h <;> simp [h, abs_neg]

theorem det3_face (s : ℝ) (F : ℕ × ℕ × ℕ) :
    det3 (solidPoint s F.1) (solidPoint s F.2.1) (solidPoint s F.2.2) = (nZ F : ℝ) / 2 ^ 336 := by
  simp only [det3, solidPoint_eq_sqp, sqp_apply0, sqp_apply1, nZ]
  push_cast
  field_simp

/-- **The face angles of the caps are bounded below**, uniformly in the squeeze factor. -/
theorem geom_cap_angles : ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
    CapAnglesGE (squeezed solid e₃ s) capAxis 0 θ₀ := by
  refine ⟨(1 / 2 : ℝ) ^ 338, by positivity, fun s hs hs1 => ?_⟩
  intro T hT p hp q hq r hr hpq hpr hqr
  rw [geom_capFaces_squeezed hs, mem_cellFaces] at hT
  obtain ⟨f, hf, rfl⟩ := hT
  have hok := List.all_eq_true.1 cap_rows_ok f hf
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨k1, k2⟩, k3⟩ := hok
  have hnz : nZ (cellEntry 0 f) < 0 := cell_nz_lower (by norm_num) hf
  set F := cellEntry 0 f with hF
  have b1 : InBox (solidPoint s F.1) := by rw [solidPoint_eq_sqp]; exact inBox_of hs hs1 k1
  have b2 : InBox (solidPoint s F.2.1) := by rw [solidPoint_eq_sqp]; exact inBox_of hs hs1 k2
  have b3 : InBox (solidPoint s F.2.2) := by rw [solidPoint_eq_sqp]; exact inBox_of hs hs1 k3
  simp only [faceSet, Finset.mem_insert, Finset.mem_singleton] at hp hq hr
  have box : ∀ x : E3, (x = solidPoint s F.1 ∨ x = solidPoint s F.2.1 ∨ x = solidPoint s F.2.2) →
      InBox x := by
    rintro x (rfl | rfl | rfl)
    · exact b1
    · exact b2
    · exact b3
  have hdet := abs_det3_perm hp hq hr hpq hpr hqr
  rw [det3_face] at hdet
  have hz : (nZ F : ℝ) ≤ -1 := by
    have : nZ F ≤ -1 := by omega
    exact_mod_cast this
  have hD : (1 / 2 : ℝ) ^ 336 ≤ |(q - p) 0 * (r - p) 1 - (q - p) 1 * (r - p) 0| := by
    have e : (q - p) 0 * (r - p) 1 - (q - p) 1 * (r - p) 0 = det3 p q r := by
      simp only [det3, PiLp.sub_apply]
    rw [e, hdet, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 336), abs_of_neg (by linarith),
      le_div_iff₀ (by positivity)]
    have : (1 / 2 : ℝ) ^ 336 * 2 ^ 336 = 1 := by
      rw [← mul_pow]; norm_num
    linarith
  exact angle_ge_of hD (norm_sub_le_two (box p hp) (box q hq)) (norm_sub_le_two (box p hp) (box r hr))

end FlatDurer
