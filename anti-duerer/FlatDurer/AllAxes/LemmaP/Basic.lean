module

public import FlatDurer.AllAxes.Proof_LinearSurf
public import FlatDurer.AllAxes.LemmaP.ConvData

public section

/-!
# Lemma P: elementary bounds for linear cells

Inverse entries `c₁₁ = a₁₁⁻¹`, `c₂₂ = a₂₂⁻¹`, `c₁₂ = −a₁₂ c₁₁ c₂₂` of `A'`, the vector
`b = A'⁻¹ w`, the template data in `[0, 1]`, and the perturbation of dot products and
determinants of footprint differences.
-/

namespace FlatDurer
namespace AllAxes
namespace Lin

open Analysis Complex

set_option exponentiation.threshold 600

/-! ## Small real inequalities -/

theorem abs_mul_le_of {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem abs_mul3_le_of {x y z X Y Z : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) :
    |x * y * z| ≤ X * Y * Z :=
  abs_mul_le_of (abs_mul_le_of hx hy) hz

theorem abs_mul4_le_of {x y z u X Y Z U : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z)
    (hu : |u| ≤ U) : |x * y * z * u| ≤ X * Y * Z * U :=
  abs_mul_le_of (abs_mul3_le_of hx hy hz) hu

theorem list_sum_le {α : Type*} (l : List α) (f g : α → ℝ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

/-- Comparison of one term: if `k` is `ρ κ` up to the factor `1 ± θ` and `X'` is `X` up to
`η L` with `|X| ≤ L`, then `k X'` is `ρ κ X` up to `ρ κ δ L`. -/
theorem term_bound {ρ k κ X X' L θ η δ : ℝ} (hρ : 0 < ρ) (hκ : 0 ≤ κ)
    (hk1 : ρ * κ * (1 - θ) ≤ k) (hk2 : k ≤ ρ * κ * (1 + θ)) (hX : |X| ≤ L)
    (hX' : |X' - X| ≤ η * L) (hθ : 0 ≤ θ) (hη : 0 ≤ η) (hδ : θ + (1 + θ) * η ≤ δ) :
    k * X' ≤ ρ * (κ * (X + δ * L)) ∧ ρ * (κ * (X - δ * L)) ≤ k * X' := by
  have hρκ : 0 ≤ ρ * κ := mul_nonneg hρ.le hκ
  have hL : 0 ≤ L := (abs_nonneg _).trans hX
  have hA : |k - ρ * κ| ≤ ρ * κ * θ := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hB : |X'| ≤ (1 + η) * L := by
    have := abs_sub_abs_le_abs_sub X' X
    nlinarith
  have hC : |k * X' - ρ * κ * X| ≤ ρ * κ * δ * L := by
    have e : k * X' - ρ * κ * X = (k - ρ * κ) * X' + ρ * κ * (X' - X) := by ring
    rw [e]
    have h1 := abs_mul_le_of hA hB
    have h2 : |ρ * κ * (X' - X)| ≤ ρ * κ * (η * L) := by
      rw [abs_mul, abs_of_nonneg hρκ]; exact mul_le_mul_of_nonneg_left hX' hρκ
    have h3 := abs_add_le ((k - ρ * κ) * X') (ρ * κ * (X' - X))
    have h4 : ρ * κ * θ * ((1 + η) * L) + ρ * κ * (η * L) ≤ ρ * κ * δ * L := by
      have : ρ * κ * θ * ((1 + η) * L) + ρ * κ * (η * L) = (ρ * κ * L) * (θ + (1 + θ) * η) := by
        ring
      rw [this]
      have := mul_le_mul_of_nonneg_left hδ (mul_nonneg hρκ hL)
      linarith
    linarith
  obtain ⟨c1, c2⟩ := abs_le.mp hC
  constructor <;> nlinarith

/-- `1/(xyz)` is within `6β` of `1` when `x, y, z` are within `β ≤ 1/10` of `1`. -/
theorem inv3_bounds {x y z β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 10) (hx : |x - 1| ≤ β)
    (hy : |y - 1| ≤ β) (hz : |z - 1| ≤ β) :
    1 - 6 * β ≤ 1 / (x * y * z) ∧ 1 / (x * y * z) ≤ 1 + 6 * β := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  obtain ⟨hy1, hy2⟩ := abs_le.mp hy
  obtain ⟨hz1, hz2⟩ := abs_le.mp hz
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hz0 : 0 < z := by linarith
  have hxy1 : (1 - β) * (1 - β) ≤ x * y := mul_le_mul (by linarith) (by linarith) (by linarith) hx0.le
  have hxy2 : x * y ≤ (1 + β) * (1 + β) := mul_le_mul (by linarith) (by linarith) hy0.le (by linarith)
  have hp1 : (1 - β) * (1 - β) * (1 - β) ≤ x * y * z :=
    mul_le_mul hxy1 (by linarith) (by nlinarith) (mul_pos hx0 hy0).le
  have hp2 : x * y * z ≤ (1 + β) * (1 + β) * (1 + β) :=
    mul_le_mul hxy2 (by linarith) hz0.le (by nlinarith)
  have hp0 : 0 < x * y * z := by positivity
  have hr1 : 0 ≤ β ^ 2 * (3 - β) := mul_nonneg (sq_nonneg _) (by linarith)
  have hr2 : 0 ≤ β * (1 - 3 * β - β ^ 2) := mul_nonneg hβ0 (by nlinarith)
  have hq1 : 1 - 3 * β ≤ x * y * z := by nlinarith
  have hq2 : x * y * z ≤ 1 + 4 * β := by nlinarith
  constructor
  · rw [le_div_iff₀ hp0]; nlinarith
  · rw [div_le_iff₀ hp0]; nlinarith

/-! ## Template data in `[0, 1]` -/

theorem templateRow_default {i : ℕ} (hi : 71 ≤ i) : templateRow i = (0, 0, 0) := by
  unfold templateRow
  have : templateTable.length = 71 := by decide
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

theorem tZ_bounds (i : ℕ) : 0 ≤ tZ i ∧ tZ i ≤ 1 := by
  unfold tZ
  by_cases hi : i < 71
  · obtain ⟨h1, h2⟩ := height_bounds i hi
    have h1' : (0 : ℚ) ≤ (templateRow i).2.2 := by exact_mod_cast h1
    have h2' : ((templateRow i).2.2 : ℚ) ≤ 2 ^ 296 := by exact_mod_cast h2
    constructor
    · positivity
    · rw [div_le_one (by positivity)]; exact h2'
  · rw [templateRow_default (by omega)]; norm_num

theorem tP_bounds (i : ℕ) : 0 ≤ (tP i).1 ∧ 0 ≤ (tP i).2 ∧ (tP i).1 + (tP i).2 ≤ 1 := by
  unfold tP
  by_cases hi : i < 71
  · obtain ⟨h1, h2, h3⟩ := row_in_triangle i hi
    have h1' : (0 : ℚ) ≤ (templateRow i).1 := by exact_mod_cast h1
    have h2' : (0 : ℚ) ≤ (templateRow i).2.1 := by exact_mod_cast h2
    have h3' : ((templateRow i).1 : ℚ) + (templateRow i).2.1 ≤ 2 ^ 168 := by exact_mod_cast h3
    refine ⟨by positivity, by positivity, ?_⟩
    rw [← add_div, div_le_one (by positivity)]; exact h3'
  · rw [templateRow_default (by omega)]; norm_num

/-- Real coordinates of template points. -/
theorem tPR_bounds (i : ℕ) : 0 ≤ (((tP i).1 : ℚ) : ℝ) ∧ 0 ≤ (((tP i).2 : ℚ) : ℝ) ∧
    (((tP i).1 : ℚ) : ℝ) + (((tP i).2 : ℚ) : ℝ) ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := tP_bounds i
  refine ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

theorem tZR_bounds (i : ℕ) : 0 ≤ ((tZ i : ℚ) : ℝ) ∧ ((tZ i : ℚ) : ℝ) ≤ 1 := by
  obtain ⟨h1, h2⟩ := tZ_bounds i
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem abs_diff_le_one {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    |x - y| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩

/-- Coordinate differences of template points are in `[-1, 1]`. -/
theorem tP_diff_bounds (i j : ℕ) :
    |(((tP i).1 : ℚ) : ℝ) - (((tP j).1 : ℚ) : ℝ)| ≤ 1 ∧
    |(((tP i).2 : ℚ) : ℝ) - (((tP j).2 : ℚ) : ℝ)| ≤ 1 ∧
    |((tZ i : ℚ) : ℝ) - ((tZ j : ℚ) : ℝ)| ≤ 1 := by
  obtain ⟨a1, a2, a3⟩ := tPR_bounds i
  obtain ⟨b1, b2, b3⟩ := tPR_bounds j
  obtain ⟨c1, c2⟩ := tZR_bounds i
  obtain ⟨d1, d2⟩ := tZR_bounds j
  exact ⟨abs_diff_le_one a1 (by linarith) b1 (by linarith),
    abs_diff_le_one a2 (by linarith) b2 (by linarith), abs_diff_le_one c1 c2 d1 d2⟩

/-- A nonzero template difference has `ℓ¹` norm at least `2⁻¹⁶⁸`. -/
theorem l1_ge {i j : ℕ} (h : sub2 (tP i) (tP j) ≠ 0) :
    (1 / 2 : ℚ) ^ 168 ≤ l1 (sub2 (tP i) (tP j)) := by
  have e1 : (sub2 (tP i) (tP j)).1 = (((templateRow i).1 - (templateRow j).1 : ℤ) : ℚ) / 2 ^ 168 := by
    simp only [sub2, tP]; push_cast; ring
  have e2 : (sub2 (tP i) (tP j)).2 =
      (((templateRow i).2.1 - (templateRow j).2.1 : ℤ) : ℚ) / 2 ^ 168 := by
    simp only [sub2, tP]; push_cast; ring
  have key : ∀ n : ℤ, n ≠ 0 → (1 / 2 : ℚ) ^ 168 ≤ |(n : ℚ) / 2 ^ 168| := by
    intro n hn
    rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ 168), one_div_pow,
      div_le_div_iff_of_pos_right (by positivity)]
    have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
    exact_mod_cast this
  unfold l1
  by_cases h1 : (templateRow i).1 - (templateRow j).1 = 0
  · have h2 : (templateRow i).2.1 - (templateRow j).2.1 ≠ 0 := by
      intro h2
      apply h
      apply Prod.ext
      · rw [e1, h1]; simp
      · rw [e2, h2]; simp
    rw [e2]
    have := key _ h2
    have := abs_nonneg (sub2 (tP i) (tP j)).1
    linarith
  · rw [e1]
    have := key _ h1
    have := abs_nonneg (sub2 (tP i) (tP j)).2
    linarith

theorem tP_sub_ne {i j : ℕ} (hi : i < 71) (hj : j < 71) (hij : i ≠ j) :
    sub2 (tP i) (tP j) ≠ 0 := by
  intro h
  apply hij
  apply Pc_inj hi hj
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [sub2, Prod.fst_zero, Prod.snd_zero, sub_eq_zero] at h1 h2
  apply Complex.ext
  · simp [Pc, h1]
  · simp [Pc, h2]

/-! ## Inverse of `A'` -/

section
variable (C : LinCell)

/-- The tolerance on `A'`. -/
@[expose] noncomputable def εL : ℝ := (1 / 2) ^ 78

@[expose] noncomputable def LinCell.c11 : ℝ := C.a11⁻¹
@[expose] noncomputable def LinCell.c22 : ℝ := C.a22⁻¹
@[expose] noncomputable def LinCell.c12 : ℝ := -C.a12 * C.c11 * C.c22

/-- `b = A'⁻¹ w`. -/
@[expose] noncomputable def LinCell.b : ℂ :=
  ⟨C.c11 * C.w.re + C.c12 * C.w.im, C.c22 * C.w.im⟩

/-- `ℓ¹` size of the shear. -/
@[expose] noncomputable def LinCell.W : ℝ := |C.w.re| + |C.w.im|

theorem LinCell.W_le : C.W ≤ (1 / 2) ^ 500 := by
  have h1 : ‖C.w‖ ≤ (1 / 2) ^ 501 :=
    C.hw.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num))
  have h2 := Complex.abs_re_le_norm C.w
  have h3 := Complex.abs_im_le_norm C.w
  unfold LinCell.W
  have : (2 : ℝ) * (1 / 2) ^ 501 = (1 / 2) ^ 500 := by norm_num
  linarith

theorem LinCell.W_nonneg : 0 ≤ C.W := by unfold LinCell.W; positivity

theorem LinCell.a11_bounds : |C.a11| ≤ 2 ∧ 1 / 2 ≤ C.a11 := by
  have h := abs_le.mp C.ha11
  have : (1 / 2 : ℝ) ^ 78 ≤ 1 / 4 := by norm_num
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩

theorem LinCell.a22_bounds : |C.a22| ≤ 2 ∧ 1 / 2 ≤ C.a22 := by
  have h := abs_le.mp C.ha22
  have : (1 / 2 : ℝ) ^ 78 ≤ 1 / 4 := by norm_num
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩

theorem LinCell.a12_le : |C.a12| ≤ 1 :=
  C.ha12.trans (by norm_num)

theorem LinCell.a11_c11 : C.a11 * C.c11 = 1 :=
  mul_inv_cancel₀ (by linarith [C.a11_bounds.2])

theorem LinCell.a22_c22 : C.a22 * C.c22 = 1 :=
  mul_inv_cancel₀ (by linarith [C.a22_bounds.2])

theorem LinCell.c11_bounds : 0 < C.c11 ∧ C.c11 ≤ 2 ∧ |C.c11 - 1| ≤ 2 * εL := by
  have ha := C.a11_bounds.2
  have hpos : 0 < C.c11 := inv_pos.mpr (by linarith)
  have hle : C.c11 ≤ 2 := by
    have := C.a11_c11; nlinarith
  refine ⟨hpos, hle, ?_⟩
  have e : C.c11 - 1 = C.c11 * (1 - C.a11) := by
    have := C.a11_c11; linear_combination this
  rw [e, abs_mul, abs_of_pos hpos, abs_sub_comm]
  have := C.ha11
  unfold εL
  nlinarith [abs_nonneg (C.a11 - 1)]

theorem LinCell.c22_bounds : 0 < C.c22 ∧ C.c22 ≤ 2 ∧ |C.c22 - 1| ≤ 2 * εL := by
  have ha := C.a22_bounds.2
  have hpos : 0 < C.c22 := inv_pos.mpr (by linarith)
  have hle : C.c22 ≤ 2 := by
    have := C.a22_c22; nlinarith
  refine ⟨hpos, hle, ?_⟩
  have e : C.c22 - 1 = C.c22 * (1 - C.a22) := by
    have := C.a22_c22; linear_combination this
  rw [e, abs_mul, abs_of_pos hpos, abs_sub_comm]
  have := C.ha22
  unfold εL
  nlinarith [abs_nonneg (C.a22 - 1)]

theorem LinCell.c12_le : |C.c12| ≤ 4 * εL := by
  obtain ⟨p1, q1, -⟩ := C.c11_bounds
  obtain ⟨p2, q2, -⟩ := C.c22_bounds
  have h : |C.c12| = |C.a12| * C.c11 * C.c22 := by
    unfold LinCell.c12
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos p1, abs_of_pos p2]
  rw [h]
  have := C.ha12
  have h1 : |C.a12| * C.c11 ≤ (1 / 2) ^ 78 * 2 :=
    mul_le_mul this q1 p1.le (by positivity)
  have h2 : |C.a12| * C.c11 * C.c22 ≤ (1 / 2) ^ 78 * 2 * 2 :=
    mul_le_mul h1 q2 p2.le (by positivity)
  unfold εL; linarith

theorem LinCell.rho_bounds : 1 / 2 ≤ C.c11 * C.c22 := by
  obtain ⟨p1, -, h1⟩ := C.c11_bounds
  obtain ⟨p2, -, h2⟩ := C.c22_bounds
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have : εL ≤ 1 / 16 := by unfold εL; norm_num
  nlinarith

theorem LinCell.a11a22_ge : 1 / 2 ≤ C.a11 * C.a22 := by
  have h1 := abs_le.mp C.ha11
  have h2 := abs_le.mp C.ha22
  have : (1 / 2 : ℝ) ^ 78 ≤ 1 / 16 := by norm_num
  nlinarith

theorem LinCell.b_bounds : |C.b.re| ≤ 3 * C.W ∧ |C.b.im| ≤ 2 * C.W := by
  obtain ⟨p1, q1, -⟩ := C.c11_bounds
  obtain ⟨p2, q2, -⟩ := C.c22_bounds
  have hc12 : |C.c12| ≤ 1 := C.c12_le.trans (by unfold εL; norm_num)
  have hw1 : |C.w.re| ≤ C.W := by unfold LinCell.W; linarith [abs_nonneg C.w.im]
  have hw2 : |C.w.im| ≤ C.W := by unfold LinCell.W; linarith [abs_nonneg C.w.re]
  constructor
  · show |C.c11 * C.w.re + C.c12 * C.w.im| ≤ 3 * C.W
    have a := abs_mul_le_of (show |C.c11| ≤ 2 by rw [abs_of_pos p1]; exact q1) hw1
    have b := abs_mul_le_of hc12 hw2
    have := abs_add_le (C.c11 * C.w.re) (C.c12 * C.w.im)
    linarith
  · show |C.c22 * C.w.im| ≤ 2 * C.W
    exact (abs_mul_le_of (show |C.c22| ≤ 2 by rw [abs_of_pos p2]; exact q2) hw2)

end

end Lin
end AllAxes
end FlatDurer
