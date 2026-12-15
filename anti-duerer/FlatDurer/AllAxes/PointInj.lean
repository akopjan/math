module

public import FlatDurer.AllAxes.PointInjBase

public section

/-!
# AllAxes: injectivity of the point indexing of `axSolid`

The points of `axSolid` are indexed by: the south pole, the four apexes, the lattice points
`latPt i j` (`|i|, |j| ≤ NN`), the centre points `cenPt i j` (`(i, j) ∈ squareIdx`) and the interior
rows `cellPoint x t` (`x ∈ cellIdx`, `3 ≤ t < 71`); the corner rows of a cell are its centre and two
lattice points (`cellPoint_zero`, `cellPoint_one`, `cellPoint_two`).  Distinct indices give distinct
points:

* `latPt_inj`, `cenPt_inj` (for all integer indices), `cenPt_ne_latPt`;
* `special_ne_latPt` (indices in range), `special_ne_cenPt`, the special points are distinct
  (`specials_ne`);
* an interior row is not a lattice point (`int_ne_latPt`, any indices), not a centre point
  (`int_ne_cenPt`, indices in `squareIdx`), not special (`int_ne_special`);
* an interior row determines its cell and row: `int_eq` (against any row of any cell);
* within one cell all 71 rows are distinct (`cellPoint_injOn`);
* every cell point lies strictly above the tangent plane at the south pole (`cellPoint_z`).

Proofs separate points by the functionals `lf` of `PointInjBase` (planes through the south pole).
-/

namespace FlatDurer
namespace AllAxes
namespace PtInj

/-! ## Stereographic points -/

theorem sig_inj {x y x' y' : ℝ} (h : sig x y = sig x' y') : x = x' ∧ y = y' := by
  have h' := congrArg proj h
  rw [proj_sig, proj_sig] at h'
  have h0 := congrArg (fun v : E3 => v 0) h'
  have h1 := congrArg (fun v : E3 => v 1) h'
  simp at h0 h1
  exact ⟨h0, h1⟩

theorem latPt_inj {i j i' j' : ℤ} (h : latPt i j = latPt i' j') : i = i' ∧ j = j' := by
  obtain ⟨h1, h2⟩ := sig_inj h
  have hp := hh_pos.ne'
  have e1 : (i : ℝ) = i' := mul_left_cancel₀ hp h1
  have e2 : (j : ℝ) = j' := mul_left_cancel₀ hp h2
  exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩

theorem one_sub_dd_pos : 0 < 1 - dd := by have := dd_small; have := hh_small; linarith

theorem cenPt_inj {i j i' j' : ℤ} (h : cenPt i j = cenPt i' j') : i = i' ∧ j = j' := by
  unfold cenPt at h
  have h' := smul_right_injective E3 one_sub_dd_pos.ne' h
  obtain ⟨h1, h2⟩ := sig_inj h'
  have hp := hh_pos.ne'
  have e1 : (i : ℝ) + 1 / 2 = i' + 1 / 2 := mul_left_cancel₀ hp h1
  have e2 : (j : ℝ) + 1 / 2 = j' + 1 / 2 := mul_left_cancel₀ hp h2
  exact ⟨by exact_mod_cast add_right_cancel e1, by exact_mod_cast add_right_cancel e2⟩

theorem norm_cenPt (i j : ℤ) : ‖cenPt i j‖ = 1 - dd := by
  rw [cenPt, norm_smul, norm_sig, Real.norm_eq_abs, abs_of_pos one_sub_dd_pos, mul_one]

theorem cenPt_ne_sig (i j : ℤ) (x y : ℝ) : cenPt i j ≠ sig x y := by
  intro h
  have := congrArg norm h
  rw [norm_cenPt, norm_sig] at this
  have := dd_pos
  linarith

theorem cenPt_ne_latPt (i j i' j' : ℤ) : cenPt i j ≠ latPt i' j' := cenPt_ne_sig _ _ _ _

theorem southPole_ne_sig (x y : ℝ) : southPole ≠ sig x y := by
  intro h
  have := congrArg (fun v : E3 => 1 + v 2) h
  simp only at this
  rw [sig_two] at this
  have e : southPole 2 = -1 := by simp [southPole]
  rw [e] at this
  have hA := one_add_sq_pos x y
  have : (0 : ℝ) < 2 / (1 + x ^ 2 + y ^ 2) := by positivity
  linarith

theorem southPole_ne_cenPt (i j : ℤ) : southPole ≠ cenPt i j := by
  intro h
  have := congrArg (fun v : E3 => v 2) h
  simp only [cenPt, PiLp.smul_apply, smul_eq_mul] at this
  have h1 := (abs_le.1 (sig_coord (hh * (i + 1 / 2)) (hh * (j + 1 / 2)) 2)).1
  have h2 := one_sub_dd_pos
  have h3 := dd_pos
  have : southPole 2 = -1 := by simp [southPole]
  nlinarith

theorem apexE_eq : apexE = sig 3 0 := rfl
theorem apexN_eq : apexN = sig 0 3 := rfl
theorem apexW_eq : apexW = sig (-3) 0 := rfl
theorem apexS_eq : apexS = sig 0 (-3) := rfl

/-- The five special points (south pole and apexes) are pairwise distinct. -/
theorem specials_ne : southPole ≠ apexE ∧ southPole ≠ apexN ∧ southPole ≠ apexW ∧ southPole ≠ apexS ∧
    apexE ≠ apexN ∧ apexE ≠ apexW ∧ apexE ≠ apexS ∧ apexN ≠ apexW ∧ apexN ≠ apexS ∧
    apexW ≠ apexS := by
  refine ⟨southPole_ne_sig _ _, southPole_ne_sig _ _, southPole_ne_sig _ _, southPole_ne_sig _ _,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  intro h <;> have := sig_inj h <;> norm_num at this

/-- Special points (south pole, apexes). -/
@[expose] def IsSpecial (p : E3) : Prop := p = southPole ∨ p = apexE ∨ p = apexN ∨ p = apexW ∨ p = apexS

theorem isSpecial_iff_mem {p : E3} [DecidableEq E3] :
    p ∈ ({southPole, apexE, apexN, apexW, apexS} : Finset E3) ↔ IsSpecial p := by
  simp only [Finset.mem_insert, Finset.mem_singleton, IsSpecial]

theorem special_ne_cenPt {p : E3} (hp : IsSpecial p) (i j : ℤ) : p ≠ cenPt i j := by
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact southPole_ne_cenPt i j
  all_goals exact fun h => cenPt_ne_sig i j _ _ h.symm

theorem special_ne_latPt {p : E3} (hp : IsSpecial p) {i j : ℤ} (hi : -NN ≤ i) (hi' : i ≤ NN)
    (hj : -NN ≤ j) (hj' : j ≤ NN) : p ≠ latPt i j := by
  obtain ⟨a1, a2⟩ := int_range' hi hi'
  obtain ⟨b1, b2⟩ := int_range' hj hj'
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact southPole_ne_sig _ _
  all_goals intro h; have := sig_inj h; obtain ⟨e1, e2⟩ := this; linarith

/-- Membership in `axSolid` without unfolding the index ranges. -/
theorem mem_axSolid {p : E3} :
    p ∈ axSolid ↔ IsSpecial p ∨ ∃ x ∈ cellIdx, ∃ t < 71, cellPoint x t = p := by
  classical
  unfold axSolid
  rw [Finset.mem_union, Finset.mem_image]
  simp only [Finset.mem_insert, Finset.mem_singleton, IsSpecial]
  constructor
  · rintro (h | ⟨⟨x, t⟩, hxt, rfl⟩)
    · exact Or.inl h
    · rw [Finset.mem_product, Finset.mem_range] at hxt
      exact Or.inr ⟨x, hxt.1, t, hxt.2, rfl⟩
  · rintro (h | ⟨x, hx, t, ht, rfl⟩)
    · exact Or.inl h
    · refine Or.inr ⟨(x, t), ?_, rfl⟩
      rw [Finset.mem_product, Finset.mem_range]
      exact ⟨hx, ht⟩

/-! ## Corner rows -/

theorem cellPoint_zero (x : CellIdx) : cellPoint x 0 = cenPt x.1.1 x.1.2 := by
  rw [cellPoint_expand, tP_zero.1, tP_zero.2]
  simp

theorem cellPoint_one (x : CellIdx) :
    cellPoint x 1 = latPt (sqCorner x.1.1 x.1.2 x.2).1 (sqCorner x.1.1 x.1.2 x.2).2 := by
  rw [cellPoint_expand, tP_one.1, tP_one.2]
  simp [cellA1]

theorem cellPoint_two (x : CellIdx) :
    cellPoint x 2 = latPt (sqCorner x.1.1 x.1.2 (x.2 + 1)).1 (sqCorner x.1.1 x.1.2 (x.2 + 1)).2 := by
  rw [cellPoint_expand, tP_two.1, tP_two.2]
  simp [cellA2]

theorem sqCorner_range {i j : ℤ} (h : (i, j) ∈ squareIdx) (k : ℕ) :
    -NN ≤ (sqCorner i j k).1 ∧ (sqCorner i j k).1 ≤ NN ∧ -NN ≤ (sqCorner i j k).2 ∧
      (sqCorner i j k).2 ≤ NN := by
  rw [mem_squareIdx] at h
  obtain ⟨⟨a, b⟩, c, d⟩ := h
  dsimp only at a b c d
  rw [sqCorner_off]
  obtain ⟨h1, h2⟩ := sqCorner_off01 k
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> simp <;> omega

/-! ## Interior rows against coarse and special points -/

theorem lf_pos_num {n A : ℝ} (hA : 0 < A) (h : 0 < n / A) : 0 < n := (div_pos_iff_of_pos_right hA).1 h

theorem int_ne_latPt {x : CellIdx} (hx : x ∈ cellIdx) {t : ℕ} (h3 : 3 ≤ t) (h71 : t < 71)
    (i j : ℤ) : cellPoint x t ≠ latPt i j := by
  intro h
  have h1 := int_sL hx h3 h71
  have h2 := int_sR hx h3 h71
  rw [h, sL, lf_latPt] at h1
  rw [h, sR, lf_latPt] at h2
  have hA := one_add_sq_pos (hh * i) (hh * j)
  have n1 := lf_pos_num hA h1
  have n2 := lf_pos_num hA h2
  have hp := hh_pos
  have a1 : (x.1.1 : ℝ) < i := lt_of_mul_lt_mul_left (show hh * (x.1.1 : ℝ) < hh * i by linarith) hp.le
  have a2 : (i : ℝ) < x.1.1 + 1 :=
    lt_of_mul_lt_mul_left (show hh * (i : ℝ) < hh * (x.1.1 + 1) by linarith) hp.le
  have b1 : x.1.1 < i := by exact_mod_cast a1
  have b2 : i < x.1.1 + 1 := by exact_mod_cast a2
  omega

theorem cen_ub {n A c : ℝ} (hA : 0 < A) (hA9 : A ≤ 9) (hn : n ≤ -hh) (hc : |c| ≤ 2) :
    (1 - dd) * (n / A) - dd * c ≤ -(hh / 10) := by
  have h1 : n / A ≤ -hh / 9 :=
    le_trans (frac_le hA hA9 (by linarith [hh_pos])) (div_le_div_of_nonneg_right hn (by norm_num))
  have h2 := one_sub_dd_pos
  have h3 : -(2 * dd) ≤ dd * c := by have := (abs_le.1 hc).1; nlinarith [dd_pos]
  have := mul_le_mul_of_nonneg_left h1 h2.le
  have := side_C_lb
  nlinarith

theorem int_ne_cenPt {x : CellIdx} (hx : x ∈ cellIdx) {t : ℕ} (h3 : 3 ≤ t) (h71 : t < 71)
    {q : ℤ × ℤ} (hq : q ∈ squareIdx) : cellPoint x t ≠ cenPt q.1 q.2 := by
  intro h
  have hx' := hx
  obtain ⟨⟨i, j⟩, k⟩ := x
  obtain ⟨i', j'⟩ := q
  rw [mem_cellIdx, mem_squareIdx] at hx'
  obtain ⟨⟨⟨hi1, hi2⟩, hj1, hj2⟩, hk⟩ := hx'
  rw [mem_squareIdx] at hq
  obtain ⟨⟨hi1', hi2'⟩, hj1', hj2'⟩ := hq
  dsimp only at hi1 hi2 hj1 hj2 hk hi1' hi2' hj1' hj2' h ⊢
  obtain ⟨rX1, rX2⟩ := int_range hi1 hi2
  obtain ⟨rY1, rY2⟩ := int_range hj1 hj2
  obtain ⟨rX1', rX2'⟩ := int_range hi1' hi2'
  obtain ⟨rY1', rY2'⟩ := int_range hj1' hj2'
  have hp := hh_pos
  have hs := hh_small
  have hA : 0 < 1 + (hh * i' + hh / 2) ^ 2 + (hh * j' + hh / 2) ^ 2 := by positivity
  have hA9 : 1 + (hh * i' + hh / 2) ^ 2 + (hh * j' + hh / 2) ^ 2 ≤ 9 :=
    den_le (by linarith) (by linarith) (by linarith) (by linarith)
  rcases lt_trichotomy i' i with hlt | rfl | hgt
  · have h1 := int_sL hx h3 h71
    simp only at h1
    rw [h, sL, lf_cenPt] at h1
    have e : hh * ((i' : ℝ) + 1) ≤ hh * i :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Int.add_one_le_iff.2 hlt) hp.le
    have := cen_ub (c := hh * i) hA hA9 (show 2 * (1 * (hh * i' + hh / 2) + 0 * (hh * j' + hh / 2) - hh * i) ≤ -hh by
      linarith) (abs_le.2 ⟨by linarith, by linarith⟩)
    linarith
  · rcases lt_trichotomy j' j with hlt' | rfl | hgt'
    · have h1 := int_sB hx h3 h71
      simp only at h1
      rw [h, sB, lf_cenPt] at h1
      have e : hh * ((j' : ℝ) + 1) ≤ hh * j :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast Int.add_one_le_iff.2 hlt') hp.le
      have := cen_ub (c := hh * j) hA hA9 (show 2 * (0 * (hh * i' + hh / 2) + 1 * (hh * j' + hh / 2) - hh * j) ≤ -hh by
        linarith) (abs_le.2 ⟨by linarith, by linarith⟩)
      linarith
    · obtain ⟨h0, h0'⟩ := int_psi0 hx h3 h71
      simp only at h0 h0'
      rw [h, psi0, lf_cenPt] at h0 h0'
      have := cen_small (c := -(hh * i' + hh * j' + hh)) (A := 1 + (hh * i' + hh / 2) ^ 2 + (hh * j' + hh / 2) ^ 2)
        (show 2 * (-1 * (hh * i' + hh / 2) + -1 * (hh * j' + hh / 2) - -(hh * i' + hh * j' + hh)) = 0 by
          ring) (abs_le.2 ⟨by linarith, by linarith⟩)
      rcases (show (k = 0 ∨ k = 3) ∨ (k = 1 ∨ k = 2) by omega) with hk' | hk'
      · have := h0 hk'; linarith
      · have := h0' hk'; linarith
    · have h1 := int_sT hx h3 h71
      simp only at h1
      rw [h, sT, lf_cenPt] at h1
      have e : hh * ((j : ℝ) + 1) ≤ hh * j' :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast Int.add_one_le_iff.2 hgt') hp.le
      have := cen_ub (c := -(hh * j + hh)) hA hA9
        (show 2 * (0 * (hh * i' + hh / 2) + -1 * (hh * j' + hh / 2) - -(hh * j + hh)) ≤ -hh by
        linarith) (abs_le.2 ⟨by linarith, by linarith⟩)
      linarith
  · have h1 := int_sR hx h3 h71
    simp only at h1
    rw [h, sR, lf_cenPt] at h1
    have e : hh * ((i : ℝ) + 1) ≤ hh * i' :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Int.add_one_le_iff.2 hgt) hp.le
    have := cen_ub (c := -(hh * i + hh)) hA hA9
      (show 2 * (-1 * (hh * i' + hh / 2) + 0 * (hh * j' + hh / 2) - -(hh * i + hh)) ≤ -hh by
      linarith) (abs_le.2 ⟨by linarith, by linarith⟩)
    linarith

theorem int_ne_special {x : CellIdx} (hx : x ∈ cellIdx) {t : ℕ} (h3 : 3 ≤ t) (h71 : t < 71)
    {p : E3} (hp : IsSpecial p) : cellPoint x t ≠ p := by
  intro h
  have hx' := hx
  rw [mem_cellIdx, mem_squareIdx] at hx'
  obtain ⟨⟨⟨hi1, hi2⟩, hj1, hj2⟩, -⟩ := hx'
  obtain ⟨rX1, rX2⟩ := int_range hi1 hi2
  obtain ⟨rY1, rY2⟩ := int_range hj1 hj2
  have hp' := hh_pos
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · have := int_sL hx h3 h71
    rw [h, sL, lf_southPole] at this
    exact lt_irrefl _ this
  · have := int_sR hx h3 h71
    rw [h, sR, apexE_eq, lf_sig] at this
    have := lf_pos_num (by norm_num) this
    linarith
  · have := int_sT hx h3 h71
    rw [h, sT, apexN_eq, lf_sig] at this
    have := lf_pos_num (by norm_num) this
    linarith
  · have := int_sL hx h3 h71
    rw [h, sL, apexW_eq, lf_sig] at this
    have := lf_pos_num (by norm_num) this
    linarith
  · have := int_sB hx h3 h71
    rw [h, sB, apexS_eq, lf_sig] at this
    have := lf_pos_num (by norm_num) this
    linarith

/-! ## Interior rows of different cells -/

theorem lf_z (y : E3) : lf 0 0 (-1) y = 1 + y 2 := by simp only [lf]; ring

theorem sR_add_sL (i i' : ℤ) (y : E3) : sR i y + sL i' y = (hh * i + hh - hh * i') * (1 + y 2) := by
  simp only [sR, sL, lf]; ring

theorem sT_add_sB (j j' : ℤ) (y : E3) : sT j y + sB j' y = (hh * j + hh - hh * j') * (1 + y 2) := by
  simp only [sT, sB, lf]; ring

theorem psi0_sign {x : CellIdx} (hx : x ∈ cellIdx) {t : ℕ} (h3 : 3 ≤ t) (h71 : t < 71) :
    (x.2 = 0 ∨ x.2 = 3) ↔ 0 < psi0 x.1.1 x.1.2 (cellPoint x t) := by
  have hk := (mem_cellIdx.1 hx).2
  obtain ⟨a, b⟩ := int_psi0 hx h3 h71
  have := dd_pos
  constructor
  · intro h; linarith [a h]
  · intro h; by_contra hn
    have := b (by omega)
    linarith

theorem psi1_sign {x : CellIdx} (hx : x ∈ cellIdx) {t : ℕ} (h3 : 3 ≤ t) (h71 : t < 71) :
    (x.2 = 0 ∨ x.2 = 1) ↔ 0 < psi1 x.1.1 x.1.2 (cellPoint x t) := by
  have hk := (mem_cellIdx.1 hx).2
  obtain ⟨a, b⟩ := int_psi1 hx h3 h71
  constructor
  · intro h; exact a h
  · intro h; by_contra hn
    have := b (by omega)
    linarith

/-- Interior rows of different cells are different. -/
theorem int_cell_eq {x y : CellIdx} (hx : x ∈ cellIdx) (hy : y ∈ cellIdx) {t t' : ℕ} (h3 : 3 ≤ t)
    (h71 : t < 71) (h3' : 3 ≤ t') (h71' : t' < 71) (h : cellPoint x t = cellPoint y t') : x = y := by
  have hz := int_z hx h3 h71
  rw [lf_z] at hz
  have hp := hh_pos
  have key : ∀ a b : ℤ, a < b → 0 < sR a (cellPoint x t) → 0 < sL b (cellPoint x t) → False := by
    intro a b hab h1 h2
    have := sR_add_sL a b (cellPoint x t)
    have e : hh * ((a : ℝ) + 1) ≤ hh * b :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Int.add_one_le_iff.2 hab) hp.le
    have : (hh * a + hh - hh * b) * (1 + cellPoint x t 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hz.le
    linarith
  have key' : ∀ a b : ℤ, a < b → 0 < sT a (cellPoint x t) → 0 < sB b (cellPoint x t) → False := by
    intro a b hab h1 h2
    have := sT_add_sB a b (cellPoint x t)
    have e : hh * ((a : ℝ) + 1) ≤ hh * b :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Int.add_one_le_iff.2 hab) hp.le
    have : (hh * a + hh - hh * b) * (1 + cellPoint x t 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hz.le
    linarith
  have yL := int_sL hy h3' h71'; have yR := int_sR hy h3' h71'
  have yB := int_sB hy h3' h71'; have yT := int_sT hy h3' h71'
  rw [← h] at yL yR yB yT
  have xL := int_sL hx h3 h71; have xR := int_sR hx h3 h71
  have xB := int_sB hx h3 h71; have xT := int_sT hx h3 h71
  have e1 : x.1.1 = y.1.1 := by
    rcases lt_trichotomy x.1.1 y.1.1 with hlt | heq | hgt
    · exact (key _ _ hlt xR yL).elim
    · exact heq
    · exact (key _ _ hgt yR xL).elim
  have e2 : x.1.2 = y.1.2 := by
    rcases lt_trichotomy x.1.2 y.1.2 with hlt | heq | hgt
    · exact (key' _ _ hlt xT yB).elim
    · exact heq
    · exact (key' _ _ hgt yT xB).elim
  have s0 := psi0_sign hx h3 h71
  have s0' := psi0_sign hy h3' h71'
  have s1 := psi1_sign hx h3 h71
  have s1' := psi1_sign hy h3' h71'
  rw [← h, ← e1, ← e2] at s0' s1'
  have hk := (mem_cellIdx.1 hx).2
  have hk' := (mem_cellIdx.1 hy).2
  have e3 : x.2 = y.2 := by
    have a := s0.trans s0'.symm
    have b := s1.trans s1'.symm
    omega
  exact Prod.ext (Prod.ext e1 e2) e3

/-! ## Rows within one cell -/

theorem crossE_apply (u v : E3) : crossE u v 0 = u 1 * v 2 - u 2 * v 1 ∧
    crossE u v 1 = u 2 * v 0 - u 0 * v 2 ∧ crossE u v 2 = u 0 * v 1 - u 1 * v 0 := by
  simp [crossE]

theorem lin_sub (a b c : ℝ) (p q : E3) : lin a b c (p - q) = lf a b c p - lf a b c q := by
  simp only [lin, lf, PiLp.sub_apply]; ring

/-- The Lagrange identity `(F·u)(G·v) - (F·v)(G·u) = (F × G)·(u × v)`. -/
theorem lagrange (a b c a' b' c' : ℝ) (u v : E3) :
    lin a b c u * lin a' b' c' v - lin a b c v * lin a' b' c' u =
      (c * b' - b * c') * crossE u v 0 + (a * c' - c * a') * crossE u v 1 +
        (a * b' - b * a') * crossE u v 2 := by
  obtain ⟨h0, h1, h2⟩ := crossE_apply u v
  rw [h0, h1, h2]; simp only [lin]; ring

theorem det_pos {p0 q0 p1 q1 m e : ℝ} (he : 0 ≤ e) (hm : e < m)
    (h : (m ≤ p0 ∧ m ≤ q1 ∧ |q0| ≤ e ∧ |p1| ≤ e) ∨ (p0 ≤ -m ∧ q1 ≤ -m ∧ |q0| ≤ e ∧ |p1| ≤ e) ∨
      (|p0| ≤ e ∧ |q1| ≤ e ∧ q0 ≤ -m ∧ m ≤ p1) ∨ (|p0| ≤ e ∧ |q1| ≤ e ∧ m ≤ q0 ∧ p1 ≤ -m)) :
    0 < p0 * q1 - q0 * p1 := by
  have hm0 : 0 < m := lt_of_le_of_lt he hm
  have sq : e * e < m * m := by nlinarith
  rcases h with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · have h1 : m * m ≤ p0 * q1 := by nlinarith
    have h2 : |q0 * p1| ≤ e * e := by rw [abs_mul]; exact mul_le_mul c d (abs_nonneg _) he
    have := le_abs_self (q0 * p1)
    linarith
  · have h1 : m * m ≤ p0 * q1 := by nlinarith
    have h2 : |q0 * p1| ≤ e * e := by rw [abs_mul]; exact mul_le_mul c d (abs_nonneg _) he
    have := le_abs_self (q0 * p1)
    linarith
  · have h1 : m * m ≤ -(q0 * p1) := by nlinarith
    have h2 : |p0 * q1| ≤ e * e := by rw [abs_mul]; exact mul_le_mul a b (abs_nonneg _) he
    have := neg_abs_le (p0 * q1)
    linarith
  · have h1 : m * m ≤ -(q0 * p1) := by nlinarith
    have h2 : |p0 * q1| ≤ e * e := by rw [abs_mul]; exact mul_le_mul a b (abs_nonneg _) he
    have := neg_abs_le (p0 * q1)
    linarith

theorem corner_zero {n A : ℝ} (hn : n = 0) : n / A = 0 := by rw [hn, zero_div]

set_option hygiene false in
macro "pinj_cv" : tactic => `(tactic| (
  simp only [F, G, P, P']
  rw [latPt_off, lf_sig]
  simp only [sc0, sc1, sc2, sc3, sc4, Int.cast_zero, Int.cast_one, mul_zero, mul_one, add_zero]
  first
  | exact corner_zero (by ring)
  | exact corner_lb (by positivity) (den_le (by linarith) (by linarith) (by linarith) (by linarith))
      (by linarith)
  | exact corner_ub (by positivity) (den_le (by linarith) (by linarith) (by linarith) (by linarith))
      (by linarith)))

/-- The two legs of a cell are linearly independent (checked with the two diagonal functionals). -/
theorem cell_det_pos {x : CellIdx} (hx : x ∈ cellIdx) :
    let F := lf (-1) (-1) (-(hh * x.1.1 + hh * x.1.2 + hh))
    let G := lf 1 (-1) (hh * x.1.1 - hh * x.1.2)
    let C := cenPt x.1.1 x.1.2
    let P := latPt (sqCorner x.1.1 x.1.2 x.2).1 (sqCorner x.1.1 x.1.2 x.2).2
    let P' := latPt (sqCorner x.1.1 x.1.2 (x.2 + 1)).1 (sqCorner x.1.1 x.1.2 (x.2 + 1)).2
    0 < (F P - F C) * (G P' - G C) - (F P' - F C) * (G P - G C) := by
  intro F G C P P'
  obtain ⟨⟨i, j⟩, k⟩ := x
  rw [mem_cellIdx, mem_squareIdx] at hx
  obtain ⟨⟨⟨hi1, hi2⟩, hj1, hj2⟩, hk⟩ := hx
  dsimp only at hi1 hi2 hj1 hj2 hk F G C P P'
  have hs := hh_small
  obtain ⟨rX1, rX2⟩ := int_range hi1 hi2
  obtain ⟨rY1, rY2⟩ := int_range hj1 hj2
  have hp := hh_pos
  have hdd := dd_pos
  have hsd := dd_small
  have cF := cen_small (c := -(hh * i + hh * j + hh))
    (A := 1 + (hh * i + hh / 2) ^ 2 + (hh * j + hh / 2) ^ 2)
    (show 2 * (-1 * (hh * i + hh / 2) + -1 * (hh * j + hh / 2) - -(hh * i + hh * j + hh)) = 0 by ring)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  have cG := cen_small (c := hh * i - hh * j)
    (A := 1 + (hh * i + hh / 2) ^ 2 + (hh * j + hh / 2) ^ 2)
    (show 2 * (1 * (hh * i + hh / 2) + -1 * (hh * j + hh / 2) - (hh * i - hh * j)) = 0 by ring)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  have eF : F C = (1 - dd) * (2 * (-1 * (hh * i + hh / 2) + -1 * (hh * j + hh / 2) -
      -(hh * i + hh * j + hh)) / (1 + (hh * i + hh / 2) ^ 2 + (hh * j + hh / 2) ^ 2)) -
      dd * -(hh * i + hh * j + hh) := lf_cenPt _ _ _ _ _
  have eG : G C = (1 - dd) * (2 * (1 * (hh * i + hh / 2) + -1 * (hh * j + hh / 2) -
      (hh * i - hh * j)) / (1 + (hh * i + hh / 2) ^ 2 + (hh * j + hh / 2) ^ 2)) -
      dd * (hh * i - hh * j) := lf_cenPt _ _ _ _ _
  rw [← eF] at cF
  rw [← eG] at cG
  have hm : 4 * dd < 2 * hh / 9 - 4 * dd := by linarith
  have h4 : (0 : ℝ) ≤ 4 * dd := by linarith
  obtain ⟨cF1, cF2⟩ := cF
  obtain ⟨cG1, cG2⟩ := cG
  apply det_pos h4 hm
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
  · have a1 : 2 * hh / 9 ≤ F P := by pinj_cv
    have a2 : F P' = 0 := by pinj_cv
    have a3 : G P = 0 := by pinj_cv
    have a4 : 2 * hh / 9 ≤ G P' := by pinj_cv
    exact Or.inl ⟨by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith⟩,
      abs_le.2 ⟨by linarith, by linarith⟩⟩
  · have a1 : F P = 0 := by pinj_cv
    have a2 : F P' ≤ -(2 * hh) / 9 := by pinj_cv
    have a3 : 2 * hh / 9 ≤ G P := by pinj_cv
    have a4 : G P' = 0 := by pinj_cv
    refine Or.inr (Or.inr (Or.inl ⟨abs_le.2 ⟨by linarith, by linarith⟩,
      abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩))
  · have a1 : F P ≤ -(2 * hh) / 9 := by pinj_cv
    have a2 : F P' = 0 := by pinj_cv
    have a3 : G P = 0 := by pinj_cv
    have a4 : G P' ≤ -(2 * hh) / 9 := by pinj_cv
    refine Or.inr (Or.inl ⟨by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith⟩,
      abs_le.2 ⟨by linarith, by linarith⟩⟩)
  · have a1 : F P = 0 := by pinj_cv
    have a2 : 2 * hh / 9 ≤ F P' := by pinj_cv
    have a3 : G P ≤ -(2 * hh) / 9 := by pinj_cv
    have a4 : G P' = 0 := by pinj_cv
    refine Or.inr (Or.inr (Or.inr ⟨abs_le.2 ⟨by linarith, by linarith⟩,
      abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩))

/-- The normal `cellA1 × cellA2` of a cell does not vanish. -/
theorem cross_sq_pos {x : CellIdx} (hx : x ∈ cellIdx) :
    0 < crossE (cellA1 x) (cellA2 x) 0 ^ 2 + crossE (cellA1 x) (cellA2 x) 1 ^ 2 +
      crossE (cellA1 x) (cellA2 x) 2 ^ 2 := by
  by_contra hn
  push Not at hn
  have z0 : crossE (cellA1 x) (cellA2 x) 0 = 0 := by
    nlinarith [sq_nonneg (crossE (cellA1 x) (cellA2 x) 0), sq_nonneg (crossE (cellA1 x) (cellA2 x) 1),
      sq_nonneg (crossE (cellA1 x) (cellA2 x) 2)]
  have z1 : crossE (cellA1 x) (cellA2 x) 1 = 0 := by
    nlinarith [sq_nonneg (crossE (cellA1 x) (cellA2 x) 0), sq_nonneg (crossE (cellA1 x) (cellA2 x) 1),
      sq_nonneg (crossE (cellA1 x) (cellA2 x) 2)]
  have z2 : crossE (cellA1 x) (cellA2 x) 2 = 0 := by
    nlinarith [sq_nonneg (crossE (cellA1 x) (cellA2 x) 0), sq_nonneg (crossE (cellA1 x) (cellA2 x) 1),
      sq_nonneg (crossE (cellA1 x) (cellA2 x) 2)]
  have hL := lagrange (-1) (-1) (-(hh * x.1.1 + hh * x.1.2 + hh)) 1 (-1) (hh * x.1.1 - hh * x.1.2)
    (cellA1 x) (cellA2 x)
  rw [z0, z1, z2, cellA1, cellA2, lin_sub, lin_sub, lin_sub, lin_sub] at hL
  have := cell_det_pos hx
  simp only at this
  linarith

theorem template_eq_of {i j : ℕ} (h1 : ((tP i).1 : ℝ) = (tP j).1) (h2 : ((tP i).2 : ℝ) = (tP j).2)
    (h3 : ((tZ i : ℚ) : ℝ) = (tZ j : ℚ)) : templateRow i = templateRow j := by
  have q1 : (tP i).1 = (tP j).1 := by exact_mod_cast h1
  have q2 : (tP i).2 = (tP j).2 := by exact_mod_cast h2
  have q3 : tZ i = tZ j := by exact_mod_cast h3
  simp only [tP, tZ] at q1 q2 q3
  rw [div_left_inj' (by positivity)] at q1 q2 q3
  have r1 : (templateRow i).1 = (templateRow j).1 := by exact_mod_cast q1
  have r2 : (templateRow i).2.1 = (templateRow j).2.1 := by exact_mod_cast q2
  have r3 : (templateRow i).2.2 = (templateRow j).2.2 := by exact_mod_cast q3
  exact Prod.ext r1 (Prod.ext r2 r3)

/-- **Within a cell, the 71 rows are distinct points.** -/
theorem cellPoint_injOn {x : CellIdx} (hx : x ∈ cellIdx) {i j : ℕ} (hi : i < 71) (hj : j < 71)
    (h : cellPoint x i = cellPoint x j) : i = j := by
  have hS := cross_sq_pos hx
  rw [cellPoint_expand, cellPoint_expand] at h
  have e0 := congrArg (fun v : E3 => v 0) h
  have e1 := congrArg (fun v : E3 => v 1) h
  have e2 := congrArg (fun v : E3 => v 2) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e0 e1 e2
  obtain ⟨n0, n1, n2⟩ := crossE_apply (cellA1 x) (cellA2 x)
  simp only [n0, n1, n2] at hS e0 e1 e2
  generalize cellA1 x = u at hS e0 e1 e2
  generalize cellA2 x = v at hS e0 e1 e2
  have hg := gg_pos
  set S := (u 1 * v 2 - u 2 * v 1) ^ 2 + (u 2 * v 0 - u 0 * v 2) ^ 2 + (u 0 * v 1 - u 1 * v 0) ^ 2
    with hSdef
  have hz : (((tZ i : ℚ) : ℝ) - (tZ j : ℚ)) * (gg * S) = 0 := by
    rw [hSdef]
    linear_combination (u 1 * v 2 - u 2 * v 1) * e0 + (u 2 * v 0 - u 0 * v 2) * e1 +
      (u 0 * v 1 - u 1 * v 0) * e2
  have ha : (((tP i).1 : ℝ) - (tP j).1) * S = 0 := by
    rw [hSdef]
    linear_combination (u 1 * v 2 - u 2 * v 1) * (v 2 * e1 - v 1 * e2) +
      (u 2 * v 0 - u 0 * v 2) * (v 0 * e2 - v 2 * e0) + (u 0 * v 1 - u 1 * v 0) * (v 1 * e0 - v 0 * e1)
  have hb : (((tP i).2 : ℝ) - (tP j).2) * S = 0 := by
    rw [hSdef]
    linear_combination (u 1 * v 2 - u 2 * v 1) * (u 1 * e2 - u 2 * e1) +
      (u 2 * v 0 - u 0 * v 2) * (u 2 * e0 - u 0 * e2) + (u 0 * v 1 - u 1 * v 0) * (u 0 * e1 - u 1 * e0)
  have hgS : gg * S ≠ 0 := (mul_pos hg hS).ne'
  have z := sub_eq_zero.1 ((mul_eq_zero.1 hz).resolve_right hgS)
  have a := sub_eq_zero.1 ((mul_eq_zero.1 ha).resolve_right hS.ne')
  have b := sub_eq_zero.1 ((mul_eq_zero.1 hb).resolve_right hS.ne')
  exact templateRow_inj hi hj (template_eq_of a b z)

/-! ## Summary statements -/

/-- Every cell point lies strictly above the tangent plane `z = -1` at the south pole. -/
theorem cellPoint_z {x : CellIdx} (hx : x ∈ cellIdx) {t : ℕ} (ht : t < 71) : -1 < cellPoint x t 2 := by
  have hl : ∀ a b : ℤ, -1 < latPt a b 2 := by
    intro a b
    have e := sig_two (hh * a) (hh * b)
    have hA := one_add_sq_pos (hh * a) (hh * b)
    have : (0 : ℝ) < 2 / (1 + (hh * a) ^ 2 + (hh * b) ^ 2) := by positivity
    rw [latPt]; linarith
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t by omega) with rfl | rfl | rfl | h3
  · rw [cellPoint_zero]
    simp only [cenPt, PiLp.smul_apply, smul_eq_mul]
    have h1 := (abs_le.1 (sig_coord (hh * (x.1.1 + 1 / 2)) (hh * (x.1.2 + 1 / 2)) 2)).1
    have h2 := one_sub_dd_pos
    have h3 := dd_pos
    nlinarith
  · rw [cellPoint_one]; exact hl _ _
  · rw [cellPoint_two]; exact hl _ _
  · have := int_z hx h3 ht
    rw [lf_z] at this
    linarith

/-- **An interior row determines its cell and its row**, even against corner rows. -/
theorem int_eq {x y : CellIdx} (hx : x ∈ cellIdx) (hy : y ∈ cellIdx) {t t' : ℕ} (h3 : 3 ≤ t)
    (h71 : t < 71) (h71' : t' < 71) (h : cellPoint x t = cellPoint y t') : x = y ∧ t = t' := by
  rcases (show t' = 0 ∨ t' = 1 ∨ t' = 2 ∨ 3 ≤ t' by omega) with rfl | rfl | rfl | h3'
  · rw [cellPoint_zero] at h
    exact absurd h (int_ne_cenPt hx h3 h71 (mem_cellIdx.1 hy).1)
  · rw [cellPoint_one] at h
    exact absurd h (int_ne_latPt hx h3 h71 _ _)
  · rw [cellPoint_two] at h
    exact absurd h (int_ne_latPt hx h3 h71 _ _)
  · have := int_cell_eq hx hy h3 h71 h3' h71' h
    subst this
    exact ⟨rfl, cellPoint_injOn hx h71 h71' h⟩

/-- A cell point is a centre point exactly for row `0` of a cell of that square. -/
theorem cellPoint_eq_cenPt_iff {x : CellIdx} (hx : x ∈ cellIdx) {t : ℕ} (ht : t < 71)
    {q : ℤ × ℤ} (hq : q ∈ squareIdx) : cellPoint x t = cenPt q.1 q.2 ↔ t = 0 ∧ x.1 = q := by
  constructor
  · intro h
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t by omega) with rfl | rfl | rfl | h3
    · rw [cellPoint_zero] at h
      obtain ⟨a, b⟩ := cenPt_inj h
      exact ⟨rfl, Prod.ext a b⟩
    · rw [cellPoint_one] at h; exact absurd h.symm (cenPt_ne_latPt _ _ _ _)
    · rw [cellPoint_two] at h; exact absurd h.symm (cenPt_ne_latPt _ _ _ _)
    · exact absurd h (int_ne_cenPt hx h3 ht hq)
  · rintro ⟨rfl, rfl⟩
    exact cellPoint_zero x

/-- A cell point is a lattice point exactly for rows `1, 2`, at the corresponding corner. -/
theorem cellPoint_eq_latPt_iff {x : CellIdx} (hx : x ∈ cellIdx) {t : ℕ} (ht : t < 71) (a b : ℤ) :
    cellPoint x t = latPt a b ↔
      (t = 1 ∧ sqCorner x.1.1 x.1.2 x.2 = (a, b)) ∨ (t = 2 ∧ sqCorner x.1.1 x.1.2 (x.2 + 1) = (a, b)) := by
  constructor
  · intro h
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t by omega) with rfl | rfl | rfl | h3
    · rw [cellPoint_zero] at h; exact absurd h (cenPt_ne_latPt _ _ _ _)
    · rw [cellPoint_one] at h
      obtain ⟨e1, e2⟩ := latPt_inj h
      exact Or.inl ⟨rfl, Prod.ext e1 e2⟩
    · rw [cellPoint_two] at h
      obtain ⟨e1, e2⟩ := latPt_inj h
      exact Or.inr ⟨rfl, Prod.ext e1 e2⟩
    · exact absurd h (int_ne_latPt hx h3 ht _ _)
  · rintro (⟨rfl, e⟩ | ⟨rfl, e⟩)
    · rw [cellPoint_one, e]
    · rw [cellPoint_two, e]

/-- No cell point is special. -/
theorem cellPoint_ne_special {x : CellIdx} (hx : x ∈ cellIdx) {t : ℕ} (ht : t < 71) {p : E3}
    (hp : IsSpecial p) : cellPoint x t ≠ p := by
  have hq : (x.1.1, x.1.2) ∈ squareIdx := (mem_cellIdx.1 hx).1
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t by omega) with rfl | rfl | rfl | h3
  · rw [cellPoint_zero]; exact fun h => special_ne_cenPt hp _ _ h.symm
  · rw [cellPoint_one]
    obtain ⟨a, b, c, d⟩ := sqCorner_range hq x.2
    exact fun h => special_ne_latPt hp a b c d h.symm
  · rw [cellPoint_two]
    obtain ⟨a, b, c, d⟩ := sqCorner_range hq (x.2 + 1)
    exact fun h => special_ne_latPt hp a b c d h.symm
  · exact int_ne_special hx h3 ht hp

end PtInj
end AllAxes
end FlatDurer
