module

public import FlatDurer.AllAxes.Proof_LinearSurf

public section

/-!
# Robust analysis: normal form of a good cell map (QR / Cholesky)

For `GoodCellMap L εA τA` with `a_i = L e_i` and scale `σ`: put `g_kl = ⟪a_k, a_l⟫ / σ²`;
`a11 = √g11`, `a12 = g12 / a11`, `a22 = √(g22 − a12²)` (Cholesky of the footprint Gram matrix),
`w` solves `A'ᵀ w = (⟪a1,a3⟫, ⟪a2,a3⟫)/σ²`, and `τ² = ⟪a3,a3⟫/σ² − |w|²` (positive because
`det3 > 0`, via `Gram det = det3²`).  Then `|L v|² = σ² (|A'v_xy + v_z w|² + τ² v_z²)`.
-/

namespace FlatDurer
namespace AllAxes
namespace Lin

open Analysis Complex

theorem lc_inner_coords (x y : E3) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  ring

theorem lc_det3_coords (a b c : E3) :
    det3 a b c = (a 1 * b 2 - a 2 * b 1) * c 0 + (a 2 * b 0 - a 0 * b 2) * c 1 +
      (a 0 * b 1 - a 1 * b 0) * c 2 := by
  rw [det3, crossE, lc_inner_coords]
  simp

theorem lc_vec_decomp (v : E3) : v = v 0 • ee 0 + v 1 • ee 1 + v 2 • ee 2 := by
  ext k; fin_cases k <;> simp [ee]

theorem lc_L_apply (L : E3 →ₗ[ℝ] E3) (v : E3) :
    L v = v 0 • L (ee 0) + v 1 • L (ee 1) + v 2 • L (ee 2) := by
  conv_lhs => rw [lc_vec_decomp v]
  simp only [map_add, map_smul]

theorem lc_norm_comb (a1 a2 a3 : E3) (x y z : ℝ) :
    ‖x • a1 + y • a2 + z • a3‖ ^ 2 =
      inner ℝ a1 a1 * x ^ 2 + 2 * inner ℝ a1 a2 * x * y + inner ℝ a2 a2 * y ^ 2 +
        2 * inner ℝ a1 a3 * x * z + 2 * inner ℝ a2 a3 * y * z + inner ℝ a3 a3 * z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm a1 a2, real_inner_comm a1 a3, real_inner_comm a2 a3]
  ring

theorem lc_det3_comb (a1 a2 a3 : E3) (x y : ℝ) :
    det3 a1 a2 (x • a1 + y • a2 + a3) = det3 a1 a2 a3 := by
  simp only [lc_det3_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem lc_sqrt_sub_one {g : ℝ} (hg : 0 ≤ g) : |Real.sqrt g - 1| ≤ |g - 1| := by
  have hs := Real.sq_sqrt hg
  have h0 := Real.sqrt_nonneg g
  have : g - 1 = (Real.sqrt g - 1) * (Real.sqrt g + 1) := by nlinarith
  rw [this, abs_mul]
  have : (1 : ℝ) ≤ |Real.sqrt g + 1| := by rw [abs_of_nonneg (by linarith)]; linarith
  nlinarith [abs_nonneg (Real.sqrt g - 1)]

/-- Relative bound from an absolute one. -/
theorem lc_rel {G σ ε : ℝ} (hσ : 0 < σ) (h : |G - σ ^ 2| ≤ ε * σ ^ 2) :
    |G / σ ^ 2 - 1| ≤ ε := by
  have hs : 0 < σ ^ 2 := by positivity
  have : G / σ ^ 2 - 1 = (G - σ ^ 2) / σ ^ 2 := by field_simp
  rw [this, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  exact h

theorem lc_rel0 {G σ ε : ℝ} (hσ : 0 < σ) (h : |G| ≤ ε * σ ^ 2) : |G / σ ^ 2| ≤ ε := by
  have hs : 0 < σ ^ 2 := by positivity
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
  exact h

theorem lc_tVec_sub (i j : ℕ) :
    (tVec i - tVec j) 0 = (Pc i).re - (Pc j).re ∧ (tVec i - tVec j) 1 = (Pc i).im - (Pc j).im ∧
      (tVec i - tVec j) 2 = ((tZ i : ℚ) : ℝ) - ((tZ j : ℚ) : ℝ) := by
  simp [tVec, Pc]

theorem lc_τA0 : 0 ≤ τA := by unfold τA; positivity

theorem lc_τA1 : τA ≤ (1 / 2 : ℝ) ^ 65530 := by
  unfold τA; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)

/-- Cholesky normal form of three vectors with a good Gram matrix. -/
theorem lc_chol (a1 a2 a3 : E3) (σ : ℝ) (hσ : 0 < σ)
    (h1 : |inner ℝ a1 a1 - σ ^ 2| ≤ εA * σ ^ 2) (h2 : |inner ℝ a2 a2 - σ ^ 2| ≤ εA * σ ^ 2)
    (h3 : |inner ℝ a1 a2| ≤ εA * σ ^ 2) (h4 : ‖a3‖ ≤ τA * σ) (hdet : 0 < det3 a1 a2 a3) :
    ∃ a11 a12 a22 wr wi T : ℝ, |a11 - 1| ≤ (1 / 2) ^ 78 ∧ |a12| ≤ (1 / 2) ^ 78 ∧
      |a22 - 1| ≤ (1 / 2) ^ 78 ∧ 0 < T ∧ T ≤ τA ^ 2 ∧ wr * wr + wi * wi ≤ τA ^ 2 ∧
      ∀ x y z : ℝ, ‖x • a1 + y • a2 + z • a3‖ ^ 2 =
        σ ^ 2 * ((a11 * x + a12 * y + z * wr) ^ 2 + (a22 * y + z * wi) ^ 2 + T * z ^ 2) := by
  have hε : εA = (1 / 2 : ℝ) ^ 80 := by unfold εA; rfl
  have hε0 : 0 ≤ εA := by rw [hε]; positivity
  have hε1 : εA ≤ 1 / 8 := by rw [hε]; norm_num
  have hε78 : 2 * εA ≤ (1 / 2 : ℝ) ^ 78 := by rw [hε]; norm_num
  have hτA0 : 0 ≤ τA := lc_τA0
  have hs2 : 0 < σ ^ 2 := by positivity
  set g11 := inner ℝ a1 a1 / σ ^ 2 with hg11
  clear_value g11
  set g12 := inner ℝ a1 a2 / σ ^ 2 with hg12
  clear_value g12
  set g22 := inner ℝ a2 a2 / σ ^ 2 with hg22
  clear_value g22
  set g13 := inner ℝ a1 a3 / σ ^ 2 with hg13
  clear_value g13
  set g23 := inner ℝ a2 a3 / σ ^ 2 with hg23
  clear_value g23
  set g33 := inner ℝ a3 a3 / σ ^ 2 with hg33
  clear_value g33
  have e11 : |g11 - 1| ≤ εA := by rw [hg11]; exact lc_rel hσ h1
  have e22 : |g22 - 1| ≤ εA := by rw [hg22]; exact lc_rel hσ h2
  have e12 : |g12| ≤ εA := by rw [hg12]; exact lc_rel0 hσ h3
  have e33 : g33 ≤ τA ^ 2 := by
    rw [hg33, div_le_iff₀ hs2, real_inner_self_eq_norm_sq]
    have := norm_nonneg a3
    calc ‖a3‖ ^ 2 ≤ (τA * σ) ^ 2 := by gcongr
      _ = τA ^ 2 * σ ^ 2 := by ring
  have hg11p : 0 ≤ g11 := by
    have := abs_le.1 e11; linarith
  set a11 := Real.sqrt g11 with ha11
  clear_value a11
  have ha11sq : a11 ^ 2 = g11 := by rw [ha11]; exact Real.sq_sqrt hg11p
  have ea11 : |a11 - 1| ≤ εA := by rw [ha11]; exact (lc_sqrt_sub_one hg11p).trans e11
  have ha11h : 1 / 2 ≤ a11 := by have := abs_le.1 ea11; linarith
  have ha11p : 0 < a11 := by linarith
  set a12 := g12 / a11 with ha12
  clear_value a12
  have ea12 : |a12| ≤ 2 * εA := by
    rw [ha12, abs_div, abs_of_pos ha11p, div_le_iff₀ ha11p]
    nlinarith [abs_nonneg g12]
  have ea12sq : a12 ^ 2 ≤ εA := by
    have : a12 ^ 2 = |a12| ^ 2 := (sq_abs a12).symm
    rw [this]
    calc |a12| ^ 2 ≤ (2 * εA) ^ 2 := by gcongr
      _ ≤ εA := by nlinarith
  have e22' : |(g22 - a12 ^ 2) - 1| ≤ 2 * εA := by
    calc |(g22 - a12 ^ 2) - 1| = |(g22 - 1) - a12 ^ 2| := by congr 1; ring
      _ ≤ |g22 - 1| + |a12 ^ 2| := abs_sub _ _
      _ ≤ εA + εA := by rw [abs_of_nonneg (sq_nonneg a12)]; exact add_le_add e22 ea12sq
      _ = 2 * εA := by ring
  have hg22p : 0 ≤ g22 - a12 ^ 2 := by have := abs_le.1 e22'; linarith
  set a22 := Real.sqrt (g22 - a12 ^ 2) with ha22
  clear_value a22
  have ha22sq : a22 ^ 2 = g22 - a12 ^ 2 := by rw [ha22]; exact Real.sq_sqrt hg22p
  have ea22 : |a22 - 1| ≤ 2 * εA := by rw [ha22]; exact (lc_sqrt_sub_one hg22p).trans e22'
  have ha22p : 0 < a22 := by have := abs_le.1 ea22; linarith
  set wr := g13 / a11 with hwr
  clear_value wr
  set wi := (g23 - a12 * wr) / a22 with hwi
  clear_value wi
  set T := g33 - wr ^ 2 - wi ^ 2 with hT
  clear_value T
  -- the quadratic identity
  have key : ∀ x y z : ℝ, ‖x • a1 + y • a2 + z • a3‖ ^ 2 =
      σ ^ 2 * ((a11 * x + a12 * y + z * wr) ^ 2 + (a22 * y + z * wi) ^ 2 + T * z ^ 2) := by
    intro x y z
    rw [lc_norm_comb]
    have r11 : inner ℝ a1 a1 = σ ^ 2 * a11 ^ 2 := by rw [ha11sq, hg11]; field_simp
    have r12 : inner ℝ a1 a2 = σ ^ 2 * (a11 * a12) := by
      rw [ha12, hg12]; field_simp
    have r22 : inner ℝ a2 a2 = σ ^ 2 * (a12 ^ 2 + a22 ^ 2) := by
      rw [ha22sq, hg22]; field_simp; ring
    have r13 : inner ℝ a1 a3 = σ ^ 2 * (a11 * wr) := by
      rw [hwr, hg13]; field_simp
    have r23 : inner ℝ a2 a3 = σ ^ 2 * (a12 * wr + a22 * wi) := by
      rw [hwi, hg23]; field_simp; ring
    have r33 : inner ℝ a3 a3 = σ ^ 2 * (wr ^ 2 + wi ^ 2 + T) := by
      rw [hT, hg33]; field_simp; ring
    rw [r11, r12, r22, r13, r23, r33]
    ring
  have hTp : 0 < T := by
    by_contra hneg
    push Not at hneg
    set y0 := -wi / a22 with hy0
    clear_value y0
    set x0 := -(a12 * y0 + wr) / a11 with hx0
    clear_value x0
    have k := key x0 y0 1
    have e1 : a11 * x0 + a12 * y0 + 1 * wr = 0 := by rw [hx0]; field_simp; ring
    have e2 : a22 * y0 + 1 * wi = 0 := by rw [hy0]; field_simp; ring
    rw [e1, e2] at k
    have hle : ‖x0 • a1 + y0 • a2 + (1 : ℝ) • a3‖ ^ 2 ≤ 0 := by
      rw [k]
      have : σ ^ 2 * (0 ^ 2 + 0 ^ 2 + T * 1 ^ 2) = σ ^ 2 * T := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos hs2.le hneg
    have h0 : x0 • a1 + y0 • a2 + (1 : ℝ) • a3 = 0 := by
      have h2 : ‖x0 • a1 + y0 • a2 + (1 : ℝ) • a3‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
      exact norm_eq_zero.1 ((pow_eq_zero_iff (n := 2) (by norm_num)).1 h2)
    have hd := lc_det3_comb a1 a2 a3 x0 y0
    rw [one_smul] at h0
    rw [h0] at hd
    rw [lc_det3_coords] at hd
    simp at hd
    linarith
  have hT33 : T ≤ g33 := by
    rw [hT]; have := sq_nonneg wr; have := sq_nonneg wi; linarith
  have hw2 : wr * wr + wi * wi ≤ τA ^ 2 := by
    have h := hT33.trans e33
    rw [hT] at hTp
    nlinarith
  exact ⟨a11, a12, a22, wr, wi, T, ea11.trans (by linarith), ea12.trans hε78, ea22.trans hε78,
    hTp, hT33.trans e33, hw2, key⟩

/-- Distances of a good cell in normal form. -/
theorem goodCell_normal (L : E3 →ₗ[ℝ] E3) (o : E3) (hL : GoodCellMap L εA τA) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ C : LinCell, ∀ i j : ℕ,
      dist (cellPt o L i) (cellPt o L j) ^ 2 =
        σ ^ 2 * (normSq (C.P i - C.P j) + C.τ ^ 2 * (((tZ i : ℚ) : ℝ) - ((tZ j : ℚ) : ℝ)) ^ 2) := by
  obtain ⟨σ, hσ, h1, h2, h3, h4, hdet⟩ := hL
  obtain ⟨a11, a12, a22, wr, wi, T, ea11, ea12, ea22, hTp, hT, hw2, key⟩ :=
    lc_chol _ _ _ σ hσ h1 h2 h3 h4 hdet
  have hτA0 : 0 ≤ τA := lc_τA0
  have hτle : Real.sqrt T ≤ τA := by
    calc Real.sqrt T ≤ Real.sqrt (τA ^ 2) := Real.sqrt_le_sqrt hT
      _ = τA := Real.sqrt_sq hτA0
  have hwle : ‖(⟨wr, wi⟩ : ℂ)‖ ≤ τA := by
    rw [Complex.norm_def, normSq_apply]
    calc Real.sqrt (wr * wr + wi * wi) ≤ Real.sqrt (τA ^ 2) := Real.sqrt_le_sqrt hw2
      _ = τA := Real.sqrt_sq hτA0
  refine ⟨σ, hσ, ⟨a11, a12, a22, ⟨wr, wi⟩, Real.sqrt T, ea11, ea12, ea22, hwle.trans lc_τA1,
    Real.sqrt_pos.2 hTp, hτle.trans lc_τA1⟩, fun i j => ?_⟩
  obtain ⟨t0, t1, t2⟩ := lc_tVec_sub i j
  have hd : dist (cellPt o L i) (cellPt o L j) = ‖L (tVec i - tVec j)‖ := by
    rw [dist_eq_norm, cellPt, cellPt, add_sub_add_left_eq_sub, map_sub]
  rw [hd, lc_L_apply, t0, t1, t2, key, Real.sq_sqrt hTp.le, normSq_apply]
  simp only [LinCell.P, LinCell.amap, sub_re, sub_im, add_re, add_im, mul_re, mul_im,
    ofReal_re, ofReal_im]
  ring

end Lin
end AllAxes
end FlatDurer
