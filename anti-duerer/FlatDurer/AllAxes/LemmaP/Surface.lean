module

public import FlatDurer.AllAxes.LemmaP.Pert

public section

/-!
# Lemma P: the footprint surface of a linear cell

Gradients `G'_f = A'⁻ᵀ g_f / (1 + b·g_f)` (`LinCell.G`), and the metric fields of `Surf`.
-/

namespace FlatDurer
namespace AllAxes
namespace Lin

open Analysis Complex

set_option exponentiation.threshold 600

/-- The template gradient as a complex number. -/
@[expose] noncomputable def gC (f : ℕ × ℕ × ℕ) : ℂ := ⟨((grad f).1 : ℝ), ((grad f).2 : ℝ)⟩

theorem gC_bounds {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) :
    |(gC f).re| ≤ 5 ∧ |(gC f).im| ≤ 5 ∧ (gC f).re ^ 2 + (gC f).im ^ 2 ≤ 25 := by
  have hg := grad_small f hf
  have hg' : (((grad f).1 : ℚ) : ℝ) ^ 2 + (((grad f).2 : ℚ) : ℝ) ^ 2 < 25 := by exact_mod_cast hg
  simp only [gC]
  refine ⟨?_, ?_, hg'.le⟩
  · apply abs_le_of_sq_le_sq' _ (by norm_num) |>.elim (fun h1 h2 => abs_le.mpr ⟨h1, h2⟩)
    nlinarith [sq_nonneg (((grad f).2 : ℚ) : ℝ)]
  · apply abs_le_of_sq_le_sq' _ (by norm_num) |>.elim (fun h1 h2 => abs_le.mpr ⟨h1, h2⟩)
    nlinarith [sq_nonneg (((grad f).1 : ℚ) : ℝ)]

section
variable (C : LinCell)

/-- The projective weight `1 + b · g_f`. -/
@[expose] noncomputable def LinCell.wt (f : ℕ × ℕ × ℕ) : ℝ := 1 + cdot C.b (gC f)

/-- `A'⁻ᵀ g / t`. -/
@[expose] noncomputable def LinCell.Mp (g : ℂ) (t : ℝ) : ℂ :=
  ⟨C.c11 * g.re / t, (C.c12 * g.re + C.c22 * g.im) / t⟩

/-- Gradients of the footprint surface. -/
@[expose] noncomputable def LinCell.G (f : ℕ × ℕ × ℕ) : ℂ := C.Mp (gC f) (C.wt f)

theorem LinCell.wt_bound {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) :
    |C.wt f - 1| ≤ 25 * C.W := by
  obtain ⟨g1, g2, -⟩ := gC_bounds hf
  obtain ⟨b1, b2⟩ := C.b_bounds
  have e : C.wt f - 1 = C.b.re * (gC f).re + C.b.im * (gC f).im := by
    simp only [LinCell.wt, cdot]; ring
  rw [e]
  have h1 := abs_mul_le_of b1 g1
  have h2 := abs_mul_le_of b2 g2
  have := abs_add_le (C.b.re * (gC f).re) (C.b.im * (gC f).im)
  linarith

theorem LinCell.W25 : 25 * C.W ≤ 1 / 100 := by
  have := C.W_le
  have h : (25 : ℝ) * (1 / 2) ^ 500 ≤ 1 / 100 := by norm_num
  linarith

theorem LinCell.wt_pos {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) : 99 / 100 ≤ C.wt f := by
  have := abs_le.mp (C.wt_bound hf)
  have := C.W25
  linarith

/-- The gradients are bounded by `6`. -/
theorem LinCell.norm_G_le {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) : ‖C.G f‖ ≤ 6 := by
  obtain ⟨g1, g2, g12⟩ := gC_bounds hf
  obtain ⟨p11, -, h11⟩ := C.c11_bounds
  obtain ⟨p22, -, h22⟩ := C.c22_bounds
  have h12 := C.c12_le
  have ht := C.wt_pos hf
  have hε : εL ≤ (1 / 2) ^ 78 := le_rfl
  have hε' : εL ≤ 1 / 10000 := hε.trans (by norm_num)
  have hε0 : 0 ≤ εL := by unfold εL; positivity
  set x := (gC f).re
  set y := (gC f).im
  set r1 := (C.c11 - 1) * x
  set r2 := C.c12 * x + (C.c22 - 1) * y
  have hr1 : |r1| ≤ 10 * εL := by
    have := abs_mul_le_of h11 g1; linarith
  have hr2 : |r2| ≤ 30 * εL := by
    have a := abs_mul_le_of h12 g1
    have b := abs_mul_le_of h22 g2
    have := abs_add_le (C.c12 * x) ((C.c22 - 1) * y)
    linarith
  have hy1 : C.c11 * x = x + r1 := by simp only [r1]; ring
  have hy2 : C.c12 * x + C.c22 * y = y + r2 := by simp only [r2]; ring
  have k1 := abs_le.mp (abs_mul_le_of g1 hr1)
  have k2 := abs_le.mp (abs_mul_le_of g2 hr2)
  have k3 : r1 * r1 ≤ (10 * εL) * (10 * εL) := by
    rw [← abs_mul_abs_self r1]; exact mul_self_le_mul_self (abs_nonneg _) hr1
  have k4 : r2 * r2 ≤ (30 * εL) * (30 * εL) := by
    rw [← abs_mul_abs_self r2]; exact mul_self_le_mul_self (abs_nonneg _) hr2
  have hsum : (x + r1) ^ 2 + (y + r2) ^ 2 ≤ 26 := by nlinarith
  have hn : normSq (C.G f) ≤ 36 := by
    have e : normSq (C.G f) = ((x + r1) ^ 2 + (y + r2) ^ 2) / (C.wt f * C.wt f) := by
      rw [normSq_apply]
      simp only [LinCell.G, LinCell.Mp]
      rw [hy1, hy2]
      ring
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith
  rw [Complex.norm_def]
  calc Real.sqrt (normSq (C.G f)) ≤ Real.sqrt 36 := Real.sqrt_le_sqrt hn
    _ = 6 := by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The gradients interpolate the heights. -/
theorem LinCell.cdot_G {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) {i j : ℕ} (hi : tmem i f)
    (hj : tmem j f) : cdot (C.G f) (C.P j - C.P i) = ((tZ j : ℚ) : ℝ) - ((tZ i : ℚ) : ℝ) := by
  have hq := congrArg (fun q : ℚ => (q : ℝ)) (grad_dot hf hi hj)
  simp only [dot2, sub2] at hq
  push_cast at hq
  have ht := C.wt_pos hf
  have h11 := C.a11_c11
  have h22 := C.a22_c22
  have ec : cdot (C.G f) (C.P j - C.P i) =
      (C.c11 * (gC f).re * (C.P j - C.P i).re +
        (C.c12 * (gC f).re + C.c22 * (gC f).im) * (C.P j - C.P i).im) / C.wt f := by
    simp only [cdot, LinCell.G, LinCell.Mp]; ring
  rw [ec, div_eq_iff (by linarith), C.P_sub_re, C.P_sub_im]
  simp only [LinCell.wt, cdot, LinCell.b, gC, LinCell.c12]
  linear_combination ((((grad f).1 : ℚ) : ℝ) * ((((tP j).1 : ℚ) : ℝ) - (((tP i).1 : ℚ) : ℝ))) * h11 +
    (((((grad f).2 : ℚ) : ℝ) * ((((tP j).2 : ℚ) : ℝ) - (((tP i).2 : ℚ) : ℝ))) -
      C.c11 * C.a12 * (((grad f).1 : ℚ) : ℝ) * ((((tP j).2 : ℚ) : ℝ) - (((tP i).2 : ℚ) : ℝ))) * h22 +
    hq

/-- Footprint points are bounded by `2`. -/
theorem LinCell.norm_P_le (i : ℕ) : ‖C.P i‖ ≤ 2 := by
  obtain ⟨x0, y0, xy⟩ := tPR_bounds i
  obtain ⟨h0, h1⟩ := tZR_bounds i
  have hre : (C.P i).re = C.a11 * (((tP i).1 : ℚ) : ℝ) + C.a12 * (((tP i).2 : ℚ) : ℝ) +
      ((tZ i : ℚ) : ℝ) * C.w.re := by
    simp only [LinCell.P, LinCell.amap, Pc, add_re, mul_re, ofReal_re, ofReal_im]; ring
  have him : (C.P i).im = C.a22 * (((tP i).2 : ℚ) : ℝ) + ((tZ i : ℚ) : ℝ) * C.w.im := by
    simp only [LinCell.P, LinCell.amap, Pc, add_im, mul_im, ofReal_re, ofReal_im]; ring
  have hW := C.W_le
  have hWs : C.W ≤ 1 / 100 := hW.trans (by norm_num)
  obtain ⟨w1, w2⟩ := C.hw12
  have ha11 := abs_le.mp C.ha11
  have ha22 := abs_le.mp C.ha22
  have ha12 := C.ha12
  have hs : (1 / 2 : ℝ) ^ 78 ≤ 1 / 100 := by norm_num
  have hx1 : |(((tP i).1 : ℚ) : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hy1 : |(((tP i).2 : ℚ) : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hz1 : |((tZ i : ℚ) : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have q1 := abs_mul_le_of (show |C.a11| ≤ 101 / 100 from abs_le.mpr ⟨by linarith, by linarith⟩) hx1
  have q2 := abs_mul_le_of (ha12.trans hs) hy1
  have q3 := abs_mul_le_of hz1 (w1.trans hWs)
  have q4 := abs_mul_le_of (show |C.a22| ≤ 101 / 100 from abs_le.mpr ⟨by linarith, by linarith⟩) hy1
  have q5 := abs_mul_le_of hz1 (w2.trans hWs)
  have hr : |(C.P i).re| ≤ 103 / 100 := by
    rw [hre]
    have := abs_add_le (C.a11 * (((tP i).1 : ℚ) : ℝ) + C.a12 * (((tP i).2 : ℚ) : ℝ))
      (((tZ i : ℚ) : ℝ) * C.w.re)
    have := abs_add_le (C.a11 * (((tP i).1 : ℚ) : ℝ)) (C.a12 * (((tP i).2 : ℚ) : ℝ))
    linarith
  have hi : |(C.P i).im| ≤ 103 / 100 := by
    rw [him]
    have := abs_add_le (C.a22 * (((tP i).2 : ℚ) : ℝ)) (((tZ i : ℚ) : ℝ) * C.w.im)
    linarith
  have hn : normSq (C.P i) ≤ 4 := by
    rw [normSq_apply]
    have a := mul_self_le_mul_self (abs_nonneg _) hr
    have b := mul_self_le_mul_self (abs_nonneg _) hi
    rw [abs_mul_abs_self] at a b
    nlinarith
  rw [Complex.norm_def]
  calc Real.sqrt (normSq (C.P i)) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hn
    _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Squared lengths of footprint differences are close to the template ones. -/
theorem LinCell.normSq_ge {i j : ℕ} (he : sub2 (tP i) (tP j) ≠ 0) :
    (1 - (1 / 2) ^ 74) * normSq (Pc i - Pc j) ≤ normSq (C.P i - C.P j) := by
  have h := C.cdot_rel i j i j he he
  rw [cdot_self] at h
  have eD : ((dot2 (sub2 (tP i) (tP j)) (sub2 (tP i) (tP j)) : ℚ) : ℝ) = normSq (Pc i - Pc j) := by
    simp only [dot2, sub2, normSq_apply, Pc, sub_re, sub_im]; push_cast; ring
  have eL : ((l1 (sub2 (tP i) (tP j)) * l1 (sub2 (tP i) (tP j)) : ℚ) : ℝ) ≤
      2 * normSq (Pc i - Pc j) := by
    rw [Rat.cast_mul, l1_cast, normSq_apply]
    simp only [sub2, Pc, sub_re, sub_im, Rat.cast_sub]
    set a := (((tP i).1 : ℚ) : ℝ) - (((tP j).1 : ℚ) : ℝ)
    set b := (((tP i).2 : ℚ) : ℝ) - (((tP j).2 : ℚ) : ℝ)
    nlinarith [abs_mul_abs_self a, abs_mul_abs_self b, sq_nonneg (|a| - |b|)]
  rw [eD] at h
  have := (abs_le.mp h).1
  have hp : (0 : ℝ) ≤ (1 / 2) ^ 75 := by positivity
  have := mul_le_mul_of_nonneg_left eL hp
  have e2 : (1 / 2 : ℝ) ^ 75 * (2 * normSq (Pc i - Pc j)) = (1 / 2) ^ 74 * normSq (Pc i - Pc j) := by
    ring
  nlinarith

theorem LinCell.P_inj {i j : ℕ} (hi : i < 71) (hj : j < 71) (h : C.P i = C.P j) : i = j := by
  by_contra hij
  have he := tP_sub_ne hi hj hij
  have h1 := C.normSq_ge he
  rw [h, sub_self, map_zero] at h1
  have hne : Pc i - Pc j ≠ 0 := fun h0 => hij (Pc_inj hi hj (sub_eq_zero.mp h0))
  have hpos : 0 < normSq (Pc i - Pc j) := Complex.normSq_pos.mpr hne
  have : (0 : ℝ) < 1 - (1 / 2) ^ 74 := by norm_num
  nlinarith

theorem LinCell.edge_ge {u v : ℕ} (h : tIntEdgeB u v = true) :
    (1 / 2 : ℝ) ^ 240 ≤ normSq (C.P u - C.P v) := by
  have hl := normSq_edge_ge h
  obtain ⟨hu, hv, huv⟩ := tEdgeB_lt (by simp only [tIntEdgeB, Bool.and_eq_true] at h; exact h.1)
  have h1 := C.normSq_ge (tP_sub_ne hu hv huv)
  have : (1 / 2 : ℝ) ^ 240 ≤ (1 - (1 / 2) ^ 74) * (1 / 2) ^ 232 := by norm_num
  have h2 := mul_le_mul_of_nonneg_left hl (by norm_num : (0 : ℝ) ≤ 1 - (1 / 2) ^ 74)
  linarith

/-- Lower bounds for determinants transfer from the template. -/
theorem LinCell.cdet_ge (i j k l : ℕ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : q ≤ ((det2 (sub2 (tP i) (tP j)) (sub2 (tP k) (tP l)) : ℚ) : ℝ)) :
    q / 2 - 16 * C.W ≤ cdet (C.P i - C.P j) (C.P k - C.P l) := by
  have h := (abs_le.mp (C.cdet_err i j k l)).1
  have ha := C.a11a22_ge
  have : q / 2 ≤ C.a11 * C.a22 * ((det2 (sub2 (tP i) (tP j)) (sub2 (tP k) (tP l)) : ℚ) : ℝ) := by
    nlinarith
  linarith

theorem LinCell.face_ge {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) :
    (1 / 2 : ℝ) ^ 290 ≤ cdet (C.P f.2.1 - C.P f.1) (C.P f.2.2 - C.P f.1) := by
  have h := face_cdet_ge hf
  have e : cdet (Pc f.2.1 - Pc f.1) (Pc f.2.2 - Pc f.1) =
      ((det2 (sub2 (tP f.2.1) (tP f.1)) (sub2 (tP f.2.2) (tP f.1)) : ℚ) : ℝ) := by
    simp only [cdet, det2, sub2, Pc, sub_re, sub_im]; push_cast; ring
  rw [e] at h
  have h1 := C.cdet_ge f.2.1 f.1 f.2.2 f.1 (by positivity) h
  have hW := C.W_le
  have : (1 / 2 : ℝ) ^ 290 + 16 * (1 / 2) ^ 500 ≤ (1 / 2) ^ 282 / 2 := by norm_num
  linarith

theorem LinCell.hub_ge (i j k l : ℕ)
    (h : (1 / 2 : ℚ) ^ 58 ≤ det2 (sub2 (tP i) (tP j)) (sub2 (tP k) (tP l))) :
    (1 / 2 : ℝ) ^ 60 ≤ cdet (C.P i - C.P j) (C.P k - C.P l) := by
  have h' : (1 / 2 : ℝ) ^ 58 ≤ ((det2 (sub2 (tP i) (tP j)) (sub2 (tP k) (tP l)) : ℚ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr h
    rw [Rat.cast_pow] at this
    simpa using this
  have h1 := C.cdet_ge i j k l (by positivity) h'
  have hW := C.W_le
  have : (1 / 2 : ℝ) ^ 60 + 16 * (1 / 2) ^ 500 ≤ (1 / 2) ^ 58 / 2 := by norm_num
  linarith

end

end Lin
end AllAxes
end FlatDurer
