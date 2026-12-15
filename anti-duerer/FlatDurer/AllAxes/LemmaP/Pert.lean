module

public import FlatDurer.AllAxes.LemmaP.Basic

public section

/-!
# Lemma P: perturbation of footprint dot products and determinants

`P'_i − P'_j = A'(P_i − P_j) + (h_i − h_j) w`.  Dot products move by at most
`4ε ‖e‖₁‖d‖₁ + 16 ‖w‖₁`, determinants are `det A'` times the template ones up to `16 ‖w‖₁`.
-/

namespace FlatDurer
namespace AllAxes
namespace Lin

open Analysis Complex

set_option exponentiation.threshold 600

theorem cdot_core {a11 a12 a22 w1 w2 e1 e2 d1 d2 he hd ε W : ℝ} (h11 : |a11 - 1| ≤ ε)
    (h12 : |a12| ≤ ε) (h22 : |a22 - 1| ≤ ε) (hε : ε ≤ 1 / 8) (hw1 : |w1| ≤ W) (hw2 : |w2| ≤ W)
    (hW : W ≤ 1) (he1 : |e1| ≤ 1) (he2 : |e2| ≤ 1) (hd1 : |d1| ≤ 1) (hd2 : |d2| ≤ 1)
    (hhe : |he| ≤ 1) (hhd : |hd| ≤ 1) :
    |(a11 * e1 + a12 * e2 + he * w1) * (a11 * d1 + a12 * d2 + hd * w1) +
        (a22 * e2 + he * w2) * (a22 * d2 + hd * w2) - (e1 * d1 + e2 * d2)| ≤
      4 * ε * ((|e1| + |e2|) * (|d1| + |d2|)) + 16 * W := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans h12
  obtain ⟨p1, p2⟩ := abs_le.mp h11
  obtain ⟨r1, r2⟩ := abs_le.mp h22
  have ha11 : |a11| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have ha22 : |a22| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have ha12 : |a12| ≤ 1 := h12.trans (by linarith)
  have hA : |a11 * a11 - 1| ≤ 4 * ε := by
    have e : a11 * a11 - 1 = (a11 - 1) * (a11 + 1) := by ring
    rw [e]
    have := abs_mul_le_of h11 (show |a11 + 1| ≤ 4 from abs_le.mpr ⟨by linarith, by linarith⟩)
    linarith
  have hB : |a11 * a12| ≤ 4 * ε := by
    have := abs_mul_le_of ha11 h12; linarith
  have hC : |a12 * a12 + a22 * a22 - 1| ≤ 4 * ε := by
    have e : a12 * a12 + a22 * a22 - 1 = a12 * a12 + (a22 - 1) * (a22 + 1) := by ring
    rw [e]
    have h1 := abs_mul_le_of h12 ha12
    have h2 := abs_mul_le_of h22 (show |a22 + 1| ≤ 3 from abs_le.mpr ⟨by linarith, by linarith⟩)
    have h3 := abs_add_le (a12 * a12) ((a22 - 1) * (a22 + 1))
    linarith
  have hq1 : |a11 * d1 + a12 * d2| ≤ 3 := by
    have h1 := abs_mul_le_of ha11 hd1
    have h2 := abs_mul_le_of ha12 hd2
    have := abs_add_le (a11 * d1) (a12 * d2)
    linarith
  have hq2 : |a11 * e1 + a12 * e2| ≤ 3 := by
    have h1 := abs_mul_le_of ha11 he1
    have h2 := abs_mul_le_of ha12 he2
    have := abs_add_le (a11 * e1) (a12 * e2)
    linarith
  have hE : (a11 * e1 + a12 * e2 + he * w1) * (a11 * d1 + a12 * d2 + hd * w1) +
        (a22 * e2 + he * w2) * (a22 * d2 + hd * w2) - (e1 * d1 + e2 * d2) =
      (a11 * a11 - 1) * e1 * d1 + (a11 * a12) * e1 * d2 + (a11 * a12) * e2 * d1 +
      (a12 * a12 + a22 * a22 - 1) * e2 * d2 + he * w1 * (a11 * d1 + a12 * d2) +
      hd * w1 * (a11 * e1 + a12 * e2) + he * hd * w1 * w1 + a22 * he * w2 * d2 +
      a22 * hd * w2 * e2 + he * hd * w2 * w2 := by ring
  rw [hE]
  have t1 := abs_le.mp (abs_mul3_le_of hA (le_refl |e1|) (le_refl |d1|))
  have t2 := abs_le.mp (abs_mul3_le_of hB (le_refl |e1|) (le_refl |d2|))
  have t3 := abs_le.mp (abs_mul3_le_of hB (le_refl |e2|) (le_refl |d1|))
  have t4 := abs_le.mp (abs_mul3_le_of hC (le_refl |e2|) (le_refl |d2|))
  have t5 := abs_le.mp (abs_mul3_le_of hhe hw1 hq1)
  have t6 := abs_le.mp (abs_mul3_le_of hhd hw1 hq2)
  have t7 := abs_le.mp (abs_mul4_le_of hhe hhd hw1 (hw1.trans hW))
  have t8 := abs_le.mp (abs_mul4_le_of ha22 hhe hw2 hd2)
  have t9 := abs_le.mp (abs_mul4_le_of ha22 hhd hw2 he2)
  have t10 := abs_le.mp (abs_mul4_le_of hhe hhd hw2 (hw2.trans hW))
  rw [abs_le]
  constructor <;> nlinarith

theorem cdet_core {a11 a12 a22 w1 w2 e1 e2 d1 d2 he hd W : ℝ} (ha11 : |a11| ≤ 2)
    (ha12 : |a12| ≤ 1) (ha22 : |a22| ≤ 2) (hw1 : |w1| ≤ W) (hw2 : |w2| ≤ W)
    (he1 : |e1| ≤ 1) (he2 : |e2| ≤ 1) (hd1 : |d1| ≤ 1) (hd2 : |d2| ≤ 1)
    (hhe : |he| ≤ 1) (hhd : |hd| ≤ 1) :
    |(a11 * e1 + a12 * e2 + he * w1) * (a22 * d2 + hd * w2) -
        (a22 * e2 + he * w2) * (a11 * d1 + a12 * d2 + hd * w1) -
        a11 * a22 * (e1 * d2 - e2 * d1)| ≤ 16 * W := by
  have hE : (a11 * e1 + a12 * e2 + he * w1) * (a22 * d2 + hd * w2) -
        (a22 * e2 + he * w2) * (a11 * d1 + a12 * d2 + hd * w1) -
        a11 * a22 * (e1 * d2 - e2 * d1) =
      a11 * e1 * hd * w2 + a12 * e2 * hd * w2 + a22 * he * w1 * d2 - a22 * e2 * hd * w1 -
        a11 * he * w2 * d1 - a12 * he * w2 * d2 := by ring
  rw [hE]
  have t1 := abs_le.mp (abs_mul4_le_of ha11 he1 hhd hw2)
  have t2 := abs_le.mp (abs_mul4_le_of ha12 he2 hhd hw2)
  have t3 := abs_le.mp (abs_mul4_le_of ha22 hhe hw1 hd2)
  have t4 := abs_le.mp (abs_mul4_le_of ha22 he2 hhd hw1)
  have t5 := abs_le.mp (abs_mul4_le_of ha11 hhe hw2 hd1)
  have t6 := abs_le.mp (abs_mul4_le_of ha12 hhe hw2 hd2)
  have hW : 0 ≤ W := (abs_nonneg _).trans hw1
  rw [abs_le]
  constructor <;> nlinarith

section
variable (C : LinCell)

theorem LinCell.P_sub_re (i j : ℕ) : (C.P i - C.P j).re =
    C.a11 * ((((tP i).1 : ℚ) : ℝ) - (((tP j).1 : ℚ) : ℝ)) +
      C.a12 * ((((tP i).2 : ℚ) : ℝ) - (((tP j).2 : ℚ) : ℝ)) +
      (((tZ i : ℚ) : ℝ) - ((tZ j : ℚ) : ℝ)) * C.w.re := by
  simp only [LinCell.P, LinCell.amap, Pc, sub_re, add_re, mul_re, ofReal_re, ofReal_im]
  ring

theorem LinCell.P_sub_im (i j : ℕ) : (C.P i - C.P j).im =
    C.a22 * ((((tP i).2 : ℚ) : ℝ) - (((tP j).2 : ℚ) : ℝ)) +
      (((tZ i : ℚ) : ℝ) - ((tZ j : ℚ) : ℝ)) * C.w.im := by
  simp only [LinCell.P, LinCell.amap, Pc, sub_im, add_im, mul_im, ofReal_re, ofReal_im]
  ring

theorem LinCell.hw12 : |C.w.re| ≤ C.W ∧ |C.w.im| ≤ C.W := by
  unfold LinCell.W
  exact ⟨by linarith [abs_nonneg C.w.im], by linarith [abs_nonneg C.w.re]⟩

theorem l1_cast (a : ℚ × ℚ) : ((l1 a : ℚ) : ℝ) = |((a.1 : ℚ) : ℝ)| + |((a.2 : ℚ) : ℝ)| := by
  unfold l1; push_cast; rfl

/-- Dot products of footprint differences. -/
theorem LinCell.cdot_err (i j k l : ℕ) :
    |cdot (C.P i - C.P j) (C.P k - C.P l) -
        ((dot2 (sub2 (tP i) (tP j)) (sub2 (tP k) (tP l)) : ℚ) : ℝ)| ≤
      4 * εL * ((l1 (sub2 (tP i) (tP j)) * l1 (sub2 (tP k) (tP l)) : ℚ) : ℝ) + 16 * C.W := by
  obtain ⟨e1, e2, he⟩ := tP_diff_bounds i j
  obtain ⟨d1, d2, hd⟩ := tP_diff_bounds k l
  have hWle : C.W ≤ 1 := C.W_le.trans (by norm_num)
  have key := cdot_core C.ha11 C.ha12 C.ha22 (by norm_num) C.hw12.1 C.hw12.2 hWle e1 e2 d1 d2
    he hd
  have ex : cdot (C.P i - C.P j) (C.P k - C.P l) =
      (C.P i - C.P j).re * (C.P k - C.P l).re + (C.P i - C.P j).im * (C.P k - C.P l).im := rfl
  rw [ex, C.P_sub_re, C.P_sub_im, C.P_sub_re, C.P_sub_im, Rat.cast_mul, l1_cast, l1_cast]
  simp only [dot2, sub2, Rat.cast_add, Rat.cast_mul, Rat.cast_sub]
  unfold εL
  exact key

/-- Determinants of footprint differences. -/
theorem LinCell.cdet_err (i j k l : ℕ) :
    |cdet (C.P i - C.P j) (C.P k - C.P l) -
        C.a11 * C.a22 * ((det2 (sub2 (tP i) (tP j)) (sub2 (tP k) (tP l)) : ℚ) : ℝ)| ≤
      16 * C.W := by
  obtain ⟨e1, e2, he⟩ := tP_diff_bounds i j
  obtain ⟨d1, d2, hd⟩ := tP_diff_bounds k l
  have key := cdet_core C.a11_bounds.1 C.a12_le C.a22_bounds.1 C.hw12.1 C.hw12.2 e1 e2 d1 d2
    he hd
  have ex : cdet (C.P i - C.P j) (C.P k - C.P l) =
      (C.P i - C.P j).re * (C.P k - C.P l).im - (C.P i - C.P j).im * (C.P k - C.P l).re := rfl
  rw [ex, C.P_sub_re, C.P_sub_im, C.P_sub_re, C.P_sub_im]
  simp only [det2, sub2, Rat.cast_mul, Rat.cast_sub]
  exact key

/-- Relative form of the dot product estimate, for nonzero template differences. -/
theorem LinCell.cdot_rel (i j k l : ℕ) (he : sub2 (tP i) (tP j) ≠ 0)
    (hd : sub2 (tP k) (tP l) ≠ 0) :
    |cdot (C.P i - C.P j) (C.P k - C.P l) -
        ((dot2 (sub2 (tP i) (tP j)) (sub2 (tP k) (tP l)) : ℚ) : ℝ)| ≤
      (1 / 2) ^ 75 * ((l1 (sub2 (tP i) (tP j)) * l1 (sub2 (tP k) (tP l)) : ℚ) : ℝ) := by
  have h := C.cdot_err i j k l
  have hL : (1 / 2 : ℚ) ^ 336 ≤ l1 (sub2 (tP i) (tP j)) * l1 (sub2 (tP k) (tP l)) := by
    have := mul_le_mul (l1_ge he) (l1_ge hd) (by positivity) ((by positivity : (0 : ℚ) ≤ (1 / 2) ^ 168).trans (l1_ge he))
    rw [← pow_add] at this
    exact this
  have hL' : (1 / 2 : ℝ) ^ 336 ≤ ((l1 (sub2 (tP i) (tP j)) * l1 (sub2 (tP k) (tP l)) : ℚ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hL
    rw [Rat.cast_pow] at this
    simpa using this
  generalize ((l1 (sub2 (tP i) (tP j)) * l1 (sub2 (tP k) (tP l)) : ℚ) : ℝ) = L at h hL' ⊢
  have hW := C.W_le
  have hW16 : 16 * C.W ≤ (1 / 2) ^ 76 * L := by
    have : (16 : ℝ) * (1 / 2) ^ 500 ≤ (1 / 2) ^ 76 * (1 / 2) ^ 336 := by norm_num
    have h2 := mul_le_mul_of_nonneg_left hL' (by positivity : (0 : ℝ) ≤ (1 / 2) ^ 76)
    linarith
  have : 4 * εL * L + (1 / 2) ^ 76 * L = (1 / 2) ^ 75 * L := by unfold εL; ring
  linarith

end

end Lin
end AllAxes
end FlatDurer
