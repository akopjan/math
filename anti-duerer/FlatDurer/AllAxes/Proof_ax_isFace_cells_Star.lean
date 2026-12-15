module

public import FlatDurer.AllAxes.Proof_ax_isFace_cells_Marg
public import FlatDurer.AllAxes.Proof_ax_isFace_cells_Tmpl

public section

/-!
# `ax_isFace_cells`, part 6: every point of the solid is a row of the cell or far below its plane

`cell_star`: for a cell `x` and every `y ∈ axSolid`, either `y` is a row of `x`, or
`⟪n_x, y - c_x⟫ ≤ -axM0/16` and `‖y - c_x‖ ≤ 3`.
-/

namespace FlatDurer
namespace AllAxes
namespace AxC

set_option exponentiation.threshold 2000

theorem mem_cellIdx (i j : ℤ) (k : ℕ) :
    ((i, j), k) ∈ cellIdx ↔ ((-NN ≤ i ∧ i < NN) ∧ (-NN ≤ j ∧ j < NN)) ∧ k < 4 := by
  unfold cellIdx squareIdx
  rw [Finset.mem_product, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico, Finset.mem_range]

theorem cellPoint_eq (x : CellIdx) (t : ℕ) :
    cellPoint x t = cenPt x.1.1 x.1.2 + (tVec t 0 • cellA1 x + tVec t 1 • cellA2 x +
      tVec t 2 • (gg • crossE (cellA1 x) (cellA2 x))) := rfl

theorem cellPoint_0 (x : CellIdx) : cellPoint x 0 = cenPt x.1.1 x.1.2 := by
  rw [cellPoint_eq, tVec_012.1]; simp

theorem cellPoint_1 (x : CellIdx) :
    cellPoint x 1 = latPt (sqCorner x.1.1 x.1.2 x.2).1 (sqCorner x.1.1 x.1.2 x.2).2 := by
  rw [cellPoint_eq, tVec_012.2.1]; simp [cellA1]

theorem cellPoint_2 (x : CellIdx) :
    cellPoint x 2 = latPt (sqCorner x.1.1 x.1.2 (x.2 + 1)).1 (sqCorner x.1.1 x.1.2 (x.2 + 1)).2 := by
  rw [cellPoint_eq, tVec_012.2.2]; simp [cellA2]

theorem norm_cen (i j : ℤ) : ‖cenPt i j‖ ≤ 1 := by
  rw [cenPt_eq, norm_smul, norm_sig, Real.norm_eq_abs, mul_one]
  have d3 : hh ^ 3 ≤ 1 / 1024 := (num_d hh hh_pos hh_le).2.2
  have : 0 < hh ^ 3 := by have := hh_pos; positivity
  rw [abs_of_pos (by linarith)]; linarith

theorem norm_lat (a b : ℤ) : ‖latPt a b‖ = 1 := norm_sig _ _

theorem norm_pole : ‖southPole‖ = 1 := by
  have h : ‖southPole‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner3]; simp [southPole]
  have := norm_nonneg southPole
  nlinarith [sq_nonneg (‖southPole‖ - 1)]

theorem norm_A1 (x : CellIdx) : ‖cellA1 x‖ ≤ 2 := by
  unfold cellA1
  calc _ ≤ ‖latPt _ _‖ + ‖cenPt x.1.1 x.1.2‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [norm_lat]; linarith [norm_cen x.1.1 x.1.2]

theorem norm_A2 (x : CellIdx) : ‖cellA2 x‖ ≤ 2 := by
  unfold cellA2
  calc _ ≤ ‖latPt _ _‖ + ‖cenPt x.1.1 x.1.2‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [norm_lat]; linarith [norm_cen x.1.1 x.1.2]

theorem norm_n (x : CellIdx) : ‖crossE (cellA1 x) (cellA2 x)‖ ≤ 4 := by
  calc _ ≤ ‖cellA1 x‖ * ‖cellA2 x‖ := norm_cross_le _ _
    _ ≤ 2 * 2 := mul_le_mul (norm_A1 x) (norm_A2 x) (norm_nonneg _) (by norm_num)
    _ = 4 := by norm_num

theorem gg_facts : 0 < gg ∧ 192 * gg < (1 / 2) ^ 336 * (axM0 / 16) ∧ 16 * gg ≤ axM0 / 16 ∧
    4 * gg ≤ 1 := by
  have h : gg ≤ (1 / 2) ^ 1000 := by
    unfold gg; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
  have h0 : 0 < gg := by unfold gg; positivity
  have e : axM0 = (1 / 2) ^ 450 / 1500 := by
    unfold axM0 hh; rw [← pow_mul]
  rw [e]
  refine ⟨h0, ?_, ?_, ?_⟩
  · have : 192 * (1 / 2 : ℝ) ^ 1000 < (1 / 2) ^ 336 * ((1 / 2) ^ 450 / 1500 / 16) := by norm_num
    linarith
  · have : 16 * (1 / 2 : ℝ) ^ 1000 ≤ (1 / 2) ^ 450 / 1500 / 16 := by norm_num
    linarith
  · have : 4 * (1 / 2 : ℝ) ^ 1000 ≤ 1 := by norm_num
    linarith

/-- Two different cells of the same square: one corner of the second is not a corner of the
first. -/
theorem corner_off (i j : ℤ) (k k' : ℕ) (hk : k < 4) (hk' : k' < 4) (hne : k' ≠ k) :
    (sqCorner i j k' ≠ sqCorner i j k ∧ sqCorner i j k' ≠ sqCorner i j (k + 1)) ∨
    (sqCorner i j (k' + 1) ≠ sqCorner i j k ∧ sqCorner i j (k' + 1) ≠ sqCorner i j (k + 1)) := by
  interval_cases k <;> interval_cases k' <;> simp [sqCorner] <;> omega

/-- Points of another cell. -/
theorem interior_bound (n c c' p1 p2 n' y : E3) (l1 l2 z γ M : ℝ)
    (hy : y = c' + (l1 • (p1 - c') + l2 • (p2 - c') + z • (γ • n')))
    (h1 : 1 / 8 ≤ l1) (h2 : 1 / 8 ≤ l2) (h3 : 1 / 8 ≤ 1 - l1 - l2) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hγ : 0 ≤ γ) (A0 : inner ℝ n (c' - c) ≤ 0) (A1 : inner ℝ n (p1 - c) ≤ 0)
    (A2 : inner ℝ n (p2 - c) ≤ 0)
    (hone : inner ℝ n (c' - c) ≤ -M ∨ inner ℝ n (p1 - c) ≤ -M ∨ inner ℝ n (p2 - c) ≤ -M)
    (hM : 0 ≤ M) (hn : ‖n‖ ≤ 4) (hn' : ‖n'‖ ≤ 4) (N0 : ‖c' - c‖ ≤ 2) (N1 : ‖p1 - c‖ ≤ 2)
    (N2 : ‖p2 - c‖ ≤ 2) :
    inner ℝ n (y - c) ≤ -(M / 8) + 16 * γ ∧ ‖y - c‖ ≤ 2 + 4 * γ := by
  have hyc : y - c = (1 - l1 - l2) • (c' - c) + l1 • (p1 - c) + l2 • (p2 - c) + (z * γ) • n' := by
    rw [hy]; module
  have hnn : inner ℝ n n' ≤ 16 := by
    calc inner ℝ n n' ≤ ‖n‖ * ‖n'‖ := real_inner_le_norm _ _
      _ ≤ 4 * 4 := mul_le_mul hn hn' (norm_nonneg _) (by norm_num)
      _ = 16 := by norm_num
  have hzγ : 0 ≤ z * γ := mul_nonneg hz0 hγ
  have hzγ' : z * γ ≤ γ := by nlinarith
  constructor
  · rw [hyc, inner_add_right, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    have e1 : (1 - l1 - l2) * inner ℝ n (c' - c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) A0
    have e2 : l1 * inner ℝ n (p1 - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) A1
    have e3 : l2 * inner ℝ n (p2 - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) A2
    have e4 : z * γ * inner ℝ n n' ≤ 16 * γ := by
      rcases le_or_gt (inner ℝ n n') 0 with h | h
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hzγ h]
      · nlinarith [mul_le_mul_of_nonneg_left hnn hzγ]
    rcases hone with h | h | h
    · nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ 1 - l1 - l2 - 1 / 8)]
    · nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ l1 - 1 / 8)]
    · nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ l2 - 1 / 8)]
  · rw [hyc]
    calc ‖(1 - l1 - l2) • (c' - c) + l1 • (p1 - c) + l2 • (p2 - c) + (z * γ) • n'‖
        ≤ ‖(1 - l1 - l2) • (c' - c)‖ + ‖l1 • (p1 - c)‖ + ‖l2 • (p2 - c)‖ + ‖(z * γ) • n'‖ :=
          norm_add₄_le
      _ = (1 - l1 - l2) * ‖c' - c‖ + l1 * ‖p1 - c‖ + l2 * ‖p2 - c‖ + (z * γ) * ‖n'‖ := by
          rw [norm_smul, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg hzγ]
      _ ≤ (1 - l1 - l2) * 2 + l1 * 2 + l2 * 2 + γ * 4 := by
          gcongr <;> linarith
      _ = 2 + 4 * γ := by ring

end AxC
end AllAxes
end FlatDurer
