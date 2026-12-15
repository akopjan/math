module

public import FlatDurer.AllAxes.Proof_ax_isFace_cells_Lin

public section

/-!
# `ax_isFace_cells`, part 2: template facts

Kernel-checked facts about the integer template table and their real-number form:

* strict convexity: for every template face `f = (a, b, c)` with lifted normal
  `ν_f = (tVec b - tVec a) × (tVec c - tVec a)` (vertical component `> 0`), every other row `t`
  satisfies `⟪ν_f, tVec t - tVec a⟫ < 0` (9,316 comparisons);
* crude bounds on `ν_f` and on the rows (all coordinates in `[0, 1]`, interior rows have all
  barycentric coordinates `≥ 1/8`).
-/

namespace FlatDurer
namespace AllAxes
namespace AxC

set_option exponentiation.threshold 2000

/-- Integer normal of the lifted template face, in table units. -/
@[expose] def tNx (f : ℕ × ℕ × ℕ) : ℤ :=
  ((templateRow f.2.1).2.1 - (templateRow f.1).2.1) * ((templateRow f.2.2).2.2 - (templateRow f.1).2.2) -
    ((templateRow f.2.1).2.2 - (templateRow f.1).2.2) * ((templateRow f.2.2).2.1 - (templateRow f.1).2.1)

@[expose] def tNy (f : ℕ × ℕ × ℕ) : ℤ :=
  ((templateRow f.2.1).2.2 - (templateRow f.1).2.2) * ((templateRow f.2.2).1 - (templateRow f.1).1) -
    ((templateRow f.2.1).1 - (templateRow f.1).1) * ((templateRow f.2.2).2.2 - (templateRow f.1).2.2)

@[expose] def tNz (f : ℕ × ℕ × ℕ) : ℤ :=
  ((templateRow f.2.1).1 - (templateRow f.1).1) * ((templateRow f.2.2).2.1 - (templateRow f.1).2.1) -
    ((templateRow f.2.1).2.1 - (templateRow f.1).2.1) * ((templateRow f.2.2).1 - (templateRow f.1).1)

/-- The value of the integer face functional at row `t`. -/
@[expose] def tVal (f : ℕ × ℕ × ℕ) (t : ℕ) : ℤ :=
  tNx f * ((templateRow t).1 - (templateRow f.1).1) +
    tNy f * ((templateRow t).2.1 - (templateRow f.1).2.1) +
    tNz f * ((templateRow t).2.2 - (templateRow f.1).2.2)

/-- Strict convexity at the face `f`, with bounds on its normal. -/
@[expose] def tBelow (f : ℕ × ℕ × ℕ) : Bool :=
  decide (0 < tNz f) && decide (tNz f ≤ 2 ^ 337) &&
  decide (-(2 ^ 465) ≤ tNx f) && decide (tNx f ≤ 2 ^ 465) &&
  decide (-(2 ^ 465) ≤ tNy f) && decide (tNy f ≤ 2 ^ 465) &&
  (List.range 71).all fun t => t == f.1 || t == f.2.1 || t == f.2.2 || decide (tVal f t < 0)

theorem tBelow_block0 : ((templateFaces.drop (0 * 35)).take 35).all tBelow = true := by decide +kernel
theorem tBelow_block1 : ((templateFaces.drop (1 * 35)).take 35).all tBelow = true := by decide +kernel
theorem tBelow_block2 : ((templateFaces.drop (2 * 35)).take 35).all tBelow = true := by decide +kernel
theorem tBelow_block3 : ((templateFaces.drop (3 * 35)).take 35).all tBelow = true := by decide +kernel

theorem tBelow_all : templateFaces.all tBelow = true := by
  apply all_of_blocks tBelow 35 4 templateFaces (by decide +kernel)
  intro i hi
  match i, hi with
  | 0, _ => exact tBelow_block0
  | 1, _ => exact tBelow_block1
  | 2, _ => exact tBelow_block2
  | 3, _ => exact tBelow_block3
  | n + 4, h => omega

/-- Row bounds. -/
@[expose] def rowOK (t : ℕ) : Bool :=
  decide (0 ≤ (templateRow t).1) && decide ((templateRow t).1 ≤ 2 ^ 168) &&
  decide (0 ≤ (templateRow t).2.1) && decide ((templateRow t).2.1 ≤ 2 ^ 168) &&
  decide (0 ≤ (templateRow t).2.2) && decide ((templateRow t).2.2 ≤ 2 ^ 296)

/-- Interior rows: all barycentric coordinates at least `1/8`. -/
@[expose] def intOK (t : ℕ) : Bool :=
  decide (2 ^ 165 ≤ (templateRow t).1) && decide (2 ^ 165 ≤ (templateRow t).2.1) &&
  decide ((templateRow t).1 + (templateRow t).2.1 + 2 ^ 165 ≤ 2 ^ 168)

theorem rows_ok : (List.range 71).all rowOK = true ∧
    ((List.range 68).all fun t => intOK (t + 3)) = true := by
  decide +kernel

theorem row012 : templateRow 0 = (0, 0, 0) ∧ templateRow 1 = (2 ^ 168, 0, 0) ∧
    templateRow 2 = (0, 2 ^ 168, 0) := by
  decide +kernel

/-! ## Real form -/

theorem tVec0 (t : ℕ) : tVec t 0 = ((templateRow t).1 : ℝ) / 2 ^ 168 := by
  simp [tVec, tP]

theorem tVec1 (t : ℕ) : tVec t 1 = ((templateRow t).2.1 : ℝ) / 2 ^ 168 := by
  simp [tVec, tP]

theorem tVec2 (t : ℕ) : tVec t 2 = ((templateRow t).2.2 : ℝ) / 2 ^ 296 := by
  simp [tVec, tZ]

/-- Lifted normal of the template face `f`. -/
@[expose] noncomputable def tnu (f : ℕ × ℕ × ℕ) : E3 :=
  crossE (tVec f.2.1 - tVec f.1) (tVec f.2.2 - tVec f.1)

theorem tnu0 (f : ℕ × ℕ × ℕ) : tnu f 0 = (tNx f : ℝ) / 2 ^ 464 := by
  rw [tnu, cross0]
  simp only [PiLp.sub_apply, tVec1, tVec2, tNx]
  push_cast
  ring

theorem tnu1 (f : ℕ × ℕ × ℕ) : tnu f 1 = (tNy f : ℝ) / 2 ^ 464 := by
  rw [tnu, cross1]
  simp only [PiLp.sub_apply, tVec0, tVec2, tNy]
  push_cast
  ring

theorem tnu2 (f : ℕ × ℕ × ℕ) : tnu f 2 = (tNz f : ℝ) / 2 ^ 336 := by
  rw [tnu, cross2]
  simp only [PiLp.sub_apply, tVec0, tVec1, tNz]
  push_cast
  ring

theorem tnu_val (f : ℕ × ℕ × ℕ) (t : ℕ) :
    inner ℝ (tnu f) (tVec t - tVec f.1) = (tVal f t : ℝ) / 2 ^ 632 := by
  rw [inner3, tnu0, tnu1, tnu2]
  simp only [PiLp.sub_apply, tVec0, tVec1, tVec2, tVal]
  push_cast
  ring

theorem tBelow_spec {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) :
    0 < tNz f ∧ tNz f ≤ 2 ^ 337 ∧ -(2 ^ 465) ≤ tNx f ∧ tNx f ≤ 2 ^ 465 ∧
      -(2 ^ 465) ≤ tNy f ∧ tNy f ≤ 2 ^ 465 ∧
      ∀ t, t < 71 → t ≠ f.1 → t ≠ f.2.1 → t ≠ f.2.2 → tVal f t < 0 := by
  have h := List.all_eq_true.1 tBelow_all f hf
  simp only [tBelow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
  intro t ht a b c
  rcases h7 t ht with ((h | h) | h) | h
  · exact absurd h a
  · exact absurd h b
  · exact absurd h c
  · exact h

/-- Template strict convexity, real form. -/
theorem tnu_below {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) {t : ℕ} (ht : t < 71)
    (h1 : t ≠ f.1) (h2 : t ≠ f.2.1) (h3 : t ≠ f.2.2) :
    inner ℝ (tnu f) (tVec t - tVec f.1) < 0 := by
  rw [tnu_val]
  have := (tBelow_spec hf).2.2.2.2.2.2 t ht h1 h2 h3
  have h' : (tVal f t : ℝ) < 0 := by exact_mod_cast this
  exact div_neg_of_neg_of_pos h' (by positivity)

theorem tnu_on (f : ℕ × ℕ × ℕ) :
    inner ℝ (tnu f) (tVec f.1 - tVec f.1) = 0 ∧
    inner ℝ (tnu f) (tVec f.2.1 - tVec f.1) = 0 ∧
    inner ℝ (tnu f) (tVec f.2.2 - tVec f.1) = 0 := by
  refine ⟨by simp, inner_cross_left _ _, inner_cross_right _ _⟩

theorem tnu_bounds {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) :
    |tnu f 0| ≤ 2 ∧ |tnu f 1| ≤ 2 ∧ (1 / 2 : ℝ) ^ 336 ≤ tnu f 2 ∧ tnu f 2 ≤ 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := tBelow_spec hf
  have r1 : (1 : ℝ) ≤ tNz f := by exact_mod_cast h1
  have r2 : (tNz f : ℝ) ≤ 2 ^ 337 := by exact_mod_cast h2
  have r3 : -(2 : ℝ) ^ 465 ≤ tNx f := by exact_mod_cast h3
  have r4 : (tNx f : ℝ) ≤ 2 ^ 465 := by exact_mod_cast h4
  have r5 : -(2 : ℝ) ^ 465 ≤ tNy f := by exact_mod_cast h5
  have r6 : (tNy f : ℝ) ≤ 2 ^ 465 := by exact_mod_cast h6
  rw [tnu0, tnu1, tnu2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_le_iff₀ (by positivity)]; linarith
  · rw [abs_le]; constructor
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_le_iff₀ (by positivity)]; linarith
  · rw [le_div_iff₀ (by positivity)]
    have : (1 / 2 : ℝ) ^ 336 * 2 ^ 336 = 1 := by rw [← mul_pow]; norm_num
    linarith
  · rw [div_le_iff₀ (by positivity)]; linarith

theorem row_bounds {t : ℕ} (ht : t < 71) :
    0 ≤ tVec t 0 ∧ tVec t 0 ≤ 1 ∧ 0 ≤ tVec t 1 ∧ tVec t 1 ≤ 1 ∧ 0 ≤ tVec t 2 ∧ tVec t 2 ≤ 1 := by
  have h := List.all_eq_true.1 rows_ok.1 t (List.mem_range.2 ht)
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have r1 : (0 : ℝ) ≤ (templateRow t).1 := by exact_mod_cast h1
  have r2 : ((templateRow t).1 : ℝ) ≤ 2 ^ 168 := by exact_mod_cast h2
  have r3 : (0 : ℝ) ≤ (templateRow t).2.1 := by exact_mod_cast h3
  have r4 : ((templateRow t).2.1 : ℝ) ≤ 2 ^ 168 := by exact_mod_cast h4
  have r5 : (0 : ℝ) ≤ (templateRow t).2.2 := by exact_mod_cast h5
  have r6 : ((templateRow t).2.2 : ℝ) ≤ 2 ^ 296 := by exact_mod_cast h6
  rw [tVec0, tVec1, tVec2]
  refine ⟨by positivity, ?_, by positivity, ?_, by positivity, ?_⟩
  · rw [div_le_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]; linarith

theorem row_interior {t : ℕ} (h3 : 3 ≤ t) (ht : t < 71) :
    1 / 8 ≤ tVec t 0 ∧ 1 / 8 ≤ tVec t 1 ∧ 1 / 8 ≤ 1 - tVec t 0 - tVec t 1 := by
  have h := List.all_eq_true.1 rows_ok.2 (t - 3) (List.mem_range.2 (by omega))
  rw [Nat.sub_add_cancel h3] at h
  simp only [intOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h4⟩ := h
  have r1 : (2 : ℝ) ^ 165 ≤ (templateRow t).1 := by exact_mod_cast h1
  have r2 : (2 : ℝ) ^ 165 ≤ (templateRow t).2.1 := by exact_mod_cast h2
  have r3 : ((templateRow t).1 : ℝ) + (templateRow t).2.1 + 2 ^ 165 ≤ 2 ^ 168 := by exact_mod_cast h4
  rw [tVec0, tVec1]
  have e : (2 : ℝ) ^ 168 = 8 * 2 ^ 165 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [le_div_iff₀ (by positivity)]; linarith
  · have : 1 - ((templateRow t).1 : ℝ) / 2 ^ 168 - ((templateRow t).2.1 : ℝ) / 2 ^ 168 =
        (2 ^ 168 - (templateRow t).1 - (templateRow t).2.1) / 2 ^ 168 := by field_simp
    rw [this, le_div_iff₀ (by positivity)]
    linarith

theorem tVec_012 : tVec 0 = 0 ∧ tVec 1 = EuclideanSpace.single 0 1 ∧ tVec 2 = EuclideanSpace.single 1 1 := by
  obtain ⟨h0, h1, h2⟩ := row012
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [tVec0, tVec1, tVec2, h0, h1, h2] <;> norm_num

end AxC
end AllAxes
end FlatDurer
