module

public import FlatDurer.AllAxes.PolarAux

public section

/-!
# AllAxes: helper facts on the cells of the explicit polyhedron

* template row bounds (kernel check);
* `cell_affine`: an affine functional at a cell point is the barycentric combination of its values
  at the centre and the two lattice corners, plus the small height term;
* `cell_le`: the resulting explicit upper bound;
* decoding of `axSolid` and `cellIdx` membership (never `simp`ing the huge ranges).
-/

namespace FlatDurer
namespace AllAxes

open Classical

/-! ## Template rows -/

theorem template_bounds_bool :
    (List.range 71).all (fun t => decide (0 ≤ (templateRow t).1) && decide (0 ≤ (templateRow t).2.1) &&
      decide (0 ≤ (templateRow t).2.2) && decide ((templateRow t).2.2 ≤ 2 ^ 297) &&
      decide ((templateRow t).1 + (templateRow t).2.1 ≤ 2 ^ 168) &&
      (decide (t = 1) || decide (t = 2) ||
        decide ((templateRow t).1 + (templateRow t).2.1 + 2 ^ 166 ≤ 2 ^ 168)) &&
      (decide (t = 0) || decide (2 ^ 167 ≤ (templateRow t).1 + (templateRow t).2.1))) = true := by
  decide +kernel

theorem template_rows012 :
    templateRow 0 = (0, 0, 0) ∧ templateRow 1 = (2 ^ 168, 0, 0) ∧ templateRow 2 = (0, 2 ^ 168, 0) := by
  decide +kernel

/-- Barycentric bounds of template row `t`, in real numbers. -/
theorem tvec_bounds {t : ℕ} (ht : t < 71) :
    0 ≤ tVec t 0 ∧ 0 ≤ tVec t 1 ∧ 0 ≤ tVec t 2 ∧ tVec t 2 ≤ 2 ∧ tVec t 0 + tVec t 1 ≤ 1 ∧
      (t ≠ 1 → t ≠ 2 → tVec t 0 + tVec t 1 ≤ 3 / 4) ∧ (t ≠ 0 → 1 / 2 ≤ tVec t 0 + tVec t 1) := by
  have h := List.all_eq_true.1 template_bounds_bool t (List.mem_range.2 ht)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have e0 : tVec t 0 = ((templateRow t).1 : ℝ) / 2 ^ 168 := by simp [tVec, tP]
  have e1 : tVec t 1 = ((templateRow t).2.1 : ℝ) / 2 ^ 168 := by simp [tVec, tP]
  have e2 : tVec t 2 = ((templateRow t).2.2 : ℝ) / 2 ^ 296 := by simp [tVec, tZ]
  have c1 : (0 : ℝ) ≤ (templateRow t).1 := by exact_mod_cast h1
  have c2 : (0 : ℝ) ≤ (templateRow t).2.1 := by exact_mod_cast h2
  have c3 : (0 : ℝ) ≤ (templateRow t).2.2 := by exact_mod_cast h3
  have c4 : ((templateRow t).2.2 : ℝ) ≤ 2 ^ 297 := by exact_mod_cast h4
  have c5 : ((templateRow t).1 : ℝ) + (templateRow t).2.1 ≤ 2 ^ 168 := by exact_mod_cast h5
  have p1 : (2 : ℝ) ^ 297 = 2 * 2 ^ 296 := by rw [pow_succ]; ring
  have p2 : (2 : ℝ) ^ 168 = 4 * 2 ^ 166 := by
    rw [show (168 : ℕ) = 166 + 2 from rfl, pow_add]; ring
  have p3 : (2 : ℝ) ^ 167 = 2 * 2 ^ 166 := by rw [pow_succ]; ring
  have h6' : (t = 1 ∨ t = 2) ∨
      ((templateRow t).1 : ℝ) + (templateRow t).2.1 + 2 ^ 166 ≤ 4 * 2 ^ 166 := by
    rcases h6 with h6 | h6
    · exact Or.inl h6
    · right; rw [← p2]; exact_mod_cast h6
  have h7' : t = 0 ∨ 2 * (2 : ℝ) ^ 166 ≤ (templateRow t).1 + (templateRow t).2.1 := by
    rcases h7 with h7 | h7
    · exact Or.inl h7
    · right; rw [← p3]; exact_mod_cast h7
  rw [p1] at c4
  rw [p2] at c5
  rw [e0, e1, e2, p2]
  have hA : (0 : ℝ) < 2 ^ 166 := by positivity
  have hB : (0 : ℝ) < 2 ^ 296 := by positivity
  generalize (2 : ℝ) ^ 166 = A at *
  generalize (2 : ℝ) ^ 296 = B at *
  refine ⟨by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hB]; linarith
  · rw [← add_div, div_le_iff₀ (by positivity)]; linarith
  · intro a b
    rcases h6' with (h6 | h6) | h6
    · exact absurd h6 a
    · exact absurd h6 b
    · rw [← add_div, div_le_iff₀ (by positivity)]; linarith
  · intro a
    rcases h7' with h7 | h7
    · exact absurd h7 a
    · rw [← add_div, le_div_iff₀ (by positivity)]; linarith

theorem tVec_012 : tVec 0 = !₂[0, 0, 0] ∧ tVec 1 = !₂[1, 0, 0] ∧ tVec 2 = !₂[0, 1, 0] := by
  obtain ⟨h0, h1, h2⟩ := template_rows012
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [tVec, tP, tZ, h0, h1, h2] <;> norm_num

/-! ## Cell points -/

/-- First corner of cell `x`. -/
@[expose] noncomputable def cP1 (x : CellIdx) : E3 :=
  latPt (sqCorner x.1.1 x.1.2 x.2).1 (sqCorner x.1.1 x.1.2 x.2).2
/-- Second corner of cell `x`. -/
@[expose] noncomputable def cP2 (x : CellIdx) : E3 :=
  latPt (sqCorner x.1.1 x.1.2 (x.2 + 1)).1 (sqCorner x.1.1 x.1.2 (x.2 + 1)).2

theorem cellPoint_eq (x : CellIdx) (t : ℕ) :
    cellPoint x t = cenPt x.1.1 x.1.2 + tVec t 0 • cellA1 x + tVec t 1 • cellA2 x +
      (tVec t 2 * gg) • crossE (cellA1 x) (cellA2 x) := by
  simp only [cellPoint, cellPt, cellL, colMap, LinearMap.coe_mk, AddHom.coe_mk, smul_smul]
  abel

theorem cellPoint_012 (x : CellIdx) :
    cellPoint x 0 = cenPt x.1.1 x.1.2 ∧ cellPoint x 1 = cP1 x ∧ cellPoint x 2 = cP2 x := by
  obtain ⟨h0, h1, h2⟩ := tVec_012
  refine ⟨?_, ?_, ?_⟩ <;> rw [cellPoint_eq] <;> simp [h0, h1, h2, cellA1, cellA2, cP1, cP2]

/-- An affine functional at a cell point. -/
theorem cell_affine (n : E3) (b : ℝ) (x : CellIdx) (t : ℕ) :
    inner ℝ n (cellPoint x t) - b =
      (1 - tVec t 0 - tVec t 1) * (inner ℝ n (cenPt x.1.1 x.1.2) - b) +
        tVec t 0 * (inner ℝ n (cP1 x) - b) + tVec t 1 * (inner ℝ n (cP2 x) - b) +
        tVec t 2 * gg * inner ℝ n (crossE (cellA1 x) (cellA2 x)) := by
  rw [cellPoint_eq]
  simp only [inner_add_right, inner_smul_right, cellA1, cellA2, inner_sub_right, cP1, cP2]
  ring

theorem norm_sq3 (v : E3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  simp [Fin.sum_univ_three]

theorem norm_crossE_le (a b : E3) : ‖crossE a b‖ ≤ ‖a‖ * ‖b‖ := by
  have h : ‖crossE a b‖ ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    rw [mul_pow, norm_sq3, norm_sq3, norm_sq3]
    simp only [crossE, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    nlinarith [sq_nonneg (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) two_ne_zero).1 h

theorem hh_pos : 0 < hh := by unfold hh; positivity
theorem dd_pos : 0 < dd := by unfold dd; exact pow_pos hh_pos 3
theorem dd_lt_one : dd < 1 := by
  unfold dd hh; rw [← pow_mul]; exact pow_lt_one₀ (by norm_num) (by norm_num) (by norm_num)
theorem gg_pos : 0 < gg := by unfold gg; positivity

theorem norm_latPt (i j : ℤ) : ‖latPt i j‖ = 1 := norm_sig _ _

theorem norm_cenPt (i j : ℤ) : ‖cenPt i j‖ = 1 - dd := by
  rw [cenPt, norm_smul, norm_sig, Real.norm_eq_abs, abs_of_pos (by linarith [dd_lt_one])]; ring

theorem norm_cellA_le (x : CellIdx) : ‖cellA1 x‖ ≤ 2 ∧ ‖cellA2 x‖ ≤ 2 := by
  have h := dd_pos
  constructor
  · calc ‖cellA1 x‖ ≤ ‖latPt _ _‖ + ‖cenPt x.1.1 x.1.2‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_latPt, norm_cenPt]; linarith
  · calc ‖cellA2 x‖ ≤ ‖latPt _ _‖ + ‖cenPt x.1.1 x.1.2‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_latPt, norm_cenPt]; linarith

theorem cross_term_le (n : E3) (x : CellIdx) :
    |inner ℝ n (crossE (cellA1 x) (cellA2 x))| ≤ 4 * ‖n‖ := by
  obtain ⟨h1, h2⟩ := norm_cellA_le x
  calc |inner ℝ n (crossE (cellA1 x) (cellA2 x))| ≤ ‖n‖ * ‖crossE (cellA1 x) (cellA2 x)‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖n‖ * (‖cellA1 x‖ * ‖cellA2 x‖) := by
        gcongr; exact norm_crossE_le _ _
    _ ≤ ‖n‖ * (2 * 2) := by gcongr
    _ = 4 * ‖n‖ := by ring

/-- The explicit bound at a cell point. -/
theorem cell_le (n : E3) (b : ℝ) (x : CellIdx) {t : ℕ} (ht : t < 71) {μ₀ μ₁ μ₂ : ℝ}
    (h0 : inner ℝ n (cenPt x.1.1 x.1.2) - b ≤ -μ₀) (h1 : inner ℝ n (cP1 x) - b ≤ -μ₁)
    (h2 : inner ℝ n (cP2 x) - b ≤ -μ₂) :
    inner ℝ n (cellPoint x t) - b ≤
      -((1 - tVec t 0 - tVec t 1) * μ₀ + tVec t 0 * μ₁ + tVec t 1 * μ₂) + 8 * gg * ‖n‖ := by
  obtain ⟨a0, a1, a2, a3, a4, -, -⟩ := tvec_bounds ht
  rw [cell_affine]
  have hc := cross_term_le n x
  have hg := gg_pos
  have k1 : (1 - tVec t 0 - tVec t 1) * (inner ℝ n (cenPt x.1.1 x.1.2) - b) ≤
      (1 - tVec t 0 - tVec t 1) * (-μ₀) := mul_le_mul_of_nonneg_left h0 (by linarith)
  have k2 : tVec t 0 * (inner ℝ n (cP1 x) - b) ≤ tVec t 0 * (-μ₁) := mul_le_mul_of_nonneg_left h1 a0
  have k3 : tVec t 1 * (inner ℝ n (cP2 x) - b) ≤ tVec t 1 * (-μ₂) := mul_le_mul_of_nonneg_left h2 a1
  have k4 : tVec t 2 * gg * inner ℝ n (crossE (cellA1 x) (cellA2 x)) ≤ 8 * gg * ‖n‖ := by
    have : inner ℝ n (crossE (cellA1 x) (cellA2 x)) ≤ 4 * ‖n‖ := le_trans (le_abs_self _) hc
    have hn := norm_nonneg n
    calc tVec t 2 * gg * inner ℝ n (crossE (cellA1 x) (cellA2 x)) ≤ tVec t 2 * gg * (4 * ‖n‖) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ 2 * gg * (4 * ‖n‖) := by gcongr
      _ = 8 * gg * ‖n‖ := by ring
  linarith

/-- `gg` is negligible against any of the polynomial margins used here. -/
theorem gg_small : gg * 2 ^ 400 ≤ hh ^ 3 := by
  unfold gg hh
  have : ((1 : ℝ) / 2) ^ 70000 ≤ (1 / 2) ^ 670 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
  calc (1 / 2 : ℝ) ^ 70000 * 2 ^ 400 ≤ (1 / 2) ^ 670 * 2 ^ 400 := by gcongr
    _ = ((1 / 2) ^ 90) ^ 3 := by
        rw [← pow_mul, show (670 : ℕ) = 90 * 3 + 400 from rfl, pow_add, mul_assoc, ← mul_pow]
        norm_num

/-! ## Membership -/

theorem mem_cellIdx {x : CellIdx} :
    x ∈ cellIdx ↔ (-NN ≤ x.1.1 ∧ x.1.1 < NN) ∧ (-NN ≤ x.1.2 ∧ x.1.2 < NN) ∧ x.2 < 4 := by
  unfold cellIdx squareIdx
  rw [Finset.mem_product, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico, Finset.mem_range]
  tauto

theorem mem_axSolid {p : E3} :
    p ∈ axSolid ↔ (p = southPole ∨ p = apexE ∨ p = apexN ∨ p = apexW ∨ p = apexS) ∨
      ∃ x ∈ cellIdx, ∃ t < 71, cellPoint x t = p := by
  unfold axSolid
  rw [Finset.mem_union, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image]
  constructor
  · rintro (h | ⟨⟨x, t⟩, hxt, rfl⟩)
    · exact Or.inl h
    · rw [Finset.mem_product, Finset.mem_range] at hxt
      exact Or.inr ⟨x, hxt.1, t, hxt.2, rfl⟩
  · rintro (h | ⟨x, hx, t, ht, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(x, t), Finset.mem_product.2 ⟨hx, Finset.mem_range.2 ht⟩, rfl⟩

theorem cellPoint_mem {x : CellIdx} (hx : x ∈ cellIdx) {t : ℕ} (ht : t < 71) :
    cellPoint x t ∈ axSolid := mem_axSolid.2 (Or.inr ⟨x, hx, t, ht, rfl⟩)

theorem sqCorner_range (i j : ℤ) (k : ℕ) (hi : -NN ≤ i ∧ i < NN) (hj : -NN ≤ j ∧ j < NN) :
    (-NN ≤ (sqCorner i j k).1 ∧ (sqCorner i j k).1 ≤ NN) ∧
      (-NN ≤ (sqCorner i j k).2 ∧ (sqCorner i j k).2 ≤ NN) := by
  unfold sqCorner
  split <;> simp only <;> omega

/-- Lattice points that are corners of cells are points of the solid. -/
theorem latPt_mem_of_corner {x : CellIdx} (hx : x ∈ cellIdx) : cP1 x ∈ axSolid ∧ cP2 x ∈ axSolid := by
  obtain ⟨-, h1, h2⟩ := cellPoint_012 x
  exact ⟨h1 ▸ cellPoint_mem hx (by norm_num), h2 ▸ cellPoint_mem hx (by norm_num)⟩

theorem cenPt_eq (i j : ℤ) :
    cenPt i j = (1 - dd) • sig (hh * (i + 1 / 2)) (hh * (j + 1 / 2)) := rfl

/-- Value of an affine functional at a centre point. -/
theorem inner_cenPt (n : E3) (b : ℝ) (i j : ℤ) :
    inner ℝ n (cenPt i j) - b =
      (1 - dd) * (inner ℝ n (sig (hh * (i + 1 / 2)) (hh * (j + 1 / 2))) - b) - dd * b := by
  rw [cenPt_eq, inner_smul_right]; ring

end AllAxes
end FlatDurer

namespace FlatDurer
namespace AllAxes

/-- `cell_le` with a numerical bound on the normal. -/
theorem cell_le' (n : E3) (b : ℝ) (x : CellIdx) {t : ℕ} (ht : t < 71) {μ₀ μ₁ μ₂ K : ℝ}
    (hK : ‖n‖ ≤ K)
    (h0 : inner ℝ n (cenPt x.1.1 x.1.2) - b ≤ -μ₀) (h1 : inner ℝ n (cP1 x) - b ≤ -μ₁)
    (h2 : inner ℝ n (cP2 x) - b ≤ -μ₂) :
    inner ℝ n (cellPoint x t) - b ≤
      -((1 - tVec t 0 - tVec t 1) * μ₀ + tVec t 0 * μ₁ + tVec t 1 * μ₂) + 8 * gg * K := by
  have := cell_le n b x ht h0 h1 h2
  have : 8 * gg * ‖n‖ ≤ 8 * gg * K := by have := gg_pos; gcongr
  linarith

end AllAxes
end FlatDurer
