module

public import FlatDurer.AllAxes.ExtremeAux

public section

/-!
# AllAxes: every point of `axSolid` is extreme (`ax_extreme`), given the cell faces

Sphere points and centre points are handled here unconditionally.  The interior template rows of
the cells are unique maximizers of the sum of three cell-face functionals whose faces meet only in
that row; this needs the cell faces (`ax_isFace_cells`) and the injectivity of the placement
(`ax_cell_inj`), which are taken as hypotheses of `ax_extreme_of`.
-/

namespace FlatDurer
namespace AllAxes

open Classical

theorem apex_cpow_pos {a b : ℤ} (ha0 : -NN ≤ a) (ha1 : a < NN) (hb0 : -NN ≤ b) (hb1 : b < NN)
    {q : ℝ × ℝ} (hq : q = (3, 0) ∨ q = (0, 3) ∨ q = (-3, 0) ∨ q = (0, -3)) :
    0 < cpow (qm1 a) (qm1 b) (hh ^ 2 / 2) q.1 q.2 := by
  obtain ⟨p0, p1⟩ := qm1_bound ha0 ha1
  obtain ⟨q0, q1⟩ := qm1_bound hb0 hb1
  have := hh_le
  have := hh_pos
  rcases hq with rfl | rfl | rfl | rfl <;> simp only [cpow] <;>
    nlinarith [sq_nonneg (qm1 a), sq_nonneg (qm1 b)]

theorem sq_le_off_of_cpow {a b : ℤ} {x y : ℝ} (h : 0 ≤ cpow (qm1 a) (qm1 b) (hh ^ 2 / 2) x y) :
    inner ℝ (sqNrm a b) (sig x y) - sqOff a b ≤ 0 := by
  rw [sq_val]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (one_add_sq_pos _ _).le

theorem sq_lt_off_of_cpow {a b : ℤ} {x y : ℝ} (h : 0 < cpow (qm1 a) (qm1 b) (hh ^ 2 / 2) x y) :
    inner ℝ (sqNrm a b) (sig x y) - sqOff a b < 0 := by
  rw [sq_val]
  exact div_neg_of_neg_of_pos (by linarith) (one_add_sq_pos _ _)

theorem centre_extreme {a b : ℤ} (ha0 : -NN ≤ a) (ha1 : a < NN) (hb0 : -NN ≤ b) (hb1 : b < NN) :
    cenPt a b ∈ (convexHull ℝ (axSolid : Set E3)).extremePoints ℝ := by
  have hx0 : (((a, b), 0) : CellIdx) ∈ cellIdx := mem_cellIdx.2 ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, by norm_num⟩
  have hmem : cenPt a b ∈ axSolid := by
    have := cellPoint_mem hx0 (t := 0) (by norm_num)
    rwa [(cellPoint_012 _).1] at this
  have hA := sq_centre_val ha0 ha1 hb0 hb1
  have hK := norm_sqNrm ha0 ha1 hb0 hb1
  obtain ⟨o0, -⟩ := sqOff_bounds ha0 ha1 hb0 hb1
  have hp := hh_pos
  obtain ⟨g1, g2⟩ := gg_le
  have hgg := gg_pos
  -- `40 gg` is far below the margin `hh² / 80`
  have hsmall : 40 * gg < hh ^ 2 / 80 := by
    have hl := hh_le'
    have h400 : (2 : ℝ) ^ 20 ≤ 2 ^ 400 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have g20 : gg * 2 ^ 20 ≤ hh ^ 3 := le_trans (mul_le_mul_of_nonneg_left h400 hgg.le) g2
    have h3 : hh ^ 3 ≤ hh ^ 2 / 1024 := by
      have : hh ^ 3 = hh ^ 2 * hh := by ring
      rw [this]; nlinarith [sq_nonneg hh]
    have e20 : (2 : ℝ) ^ 20 = 1048576 := by norm_num
    rw [e20] at g20
    have h2p : 0 < hh ^ 2 := by positivity
    linarith only [g20, h3, h2p, hgg]
  refine mem_extremePoints_of_functional hmem (sqNrm a b) _ rfl ?_
  intro q hq hne
  rcases mem_axSolid.1 hq with (rfl | rfl | rfl | rfl | rfl) | ⟨x, hx, t, ht, rfl⟩
  · have := circ_pole (qm1 a) (qm1 b) (hh ^ 2 / 2)
    rw [← sqNrm, ← sqOff] at this; linarith
  · have := sq_lt_off_of_cpow (apex_cpow_pos ha0 ha1 hb0 hb1 (q := (3, 0)) (Or.inl rfl))
    simp only at this; rw [apexE]; linarith
  · have := sq_lt_off_of_cpow (apex_cpow_pos ha0 ha1 hb0 hb1 (q := (0, 3)) (Or.inr (Or.inl rfl)))
    simp only at this; rw [apexN]; linarith
  · have := sq_lt_off_of_cpow (apex_cpow_pos ha0 ha1 hb0 hb1 (q := (-3, 0)) (Or.inr (Or.inr (Or.inl rfl))))
    simp only at this; rw [apexW]; linarith
  · have := sq_lt_off_of_cpow (apex_cpow_pos ha0 ha1 hb0 hb1 (q := (0, -3)) (Or.inr (Or.inr (Or.inr rfl))))
    simp only at this; rw [apexS]; linarith
  · obtain ⟨⟨hi0, hi1⟩, ⟨hj0, hj1⟩, -⟩ := mem_cellIdx.1 hx
    have L1 : inner ℝ (sqNrm a b) (cP1 x) - sqOff a b ≤ 0 := by
      unfold cP1 latPt; exact sq_le_off_of_cpow (sq_lat_nonneg a b _ _)
    have L2 : inner ℝ (sqNrm a b) (cP2 x) - sqOff a b ≤ 0 := by
      unfold cP2 latPt; exact sq_le_off_of_cpow (sq_lat_nonneg a b _ _)
    obtain ⟨-, -, -, -, -, -, h12⟩ := tvec_bounds ht
    by_cases hsq : (x.1.1, x.1.2) = (a, b)
    · obtain ⟨e1, e2⟩ := Prod.mk.inj hsq
      by_cases t0 : t = 0
      · subst t0
        exfalso; apply hne
        rw [(cellPoint_012 x).1, e1, e2]
      have h12 := h12 t0
      have key := cell_le' (sqNrm a b) (inner ℝ (sqNrm a b) (cenPt a b)) x ht hK
        (μ₀ := 0) (μ₁ := hh ^ 2 / 40) (μ₂ := hh ^ 2 / 40)
        (by rw [e1, e2]; simp) (by linarith) (by linarith)
      have hq2 : (1 / 2) * (hh ^ 2 / 40) ≤ (tVec t 0 + tVec t 1) * (hh ^ 2 / 40) :=
        mul_le_mul_of_nonneg_right h12 (by positivity)
      have : inner ℝ (sqNrm a b) (cellPoint x t) - inner ℝ (sqNrm a b) (cenPt a b) < 0 := by
        calc inner ℝ (sqNrm a b) (cellPoint x t) - inner ℝ (sqNrm a b) (cenPt a b)
            ≤ -((1 - tVec t 0 - tVec t 1) * 0 + tVec t 0 * (hh ^ 2 / 40) + tVec t 1 * (hh ^ 2 / 40)) +
              8 * gg * 5 := key
          _ = -((tVec t 0 + tVec t 1) * (hh ^ 2 / 40)) + 40 * gg := by ring
          _ < 0 := by linarith only [hq2, hsmall]
      exact sub_neg.1 this
    · have hc : inner ℝ (sqNrm a b) (cenPt x.1.1 x.1.2) - sqOff a b ≤ -0 := by
        rw [inner_cenPt]
        have hs := sq_le_off_of_cpow (sq_cen a b x.1.1 x.1.2 hsq).le
        have := dd_lt_one
        have := dd_pos
        simp only [qm1] at hs
        nlinarith
      have key := cell_le' (sqNrm a b) (sqOff a b) x ht hK hc (μ₁ := 0) (μ₂ := 0)
        (by linarith) (by linarith)
      have : inner ℝ (sqNrm a b) (cellPoint x t) - sqOff a b ≤ 40 * gg := by
        calc inner ℝ (sqNrm a b) (cellPoint x t) - sqOff a b
            ≤ -((1 - tVec t 0 - tVec t 1) * 0 + tVec t 0 * 0 + tVec t 1 * 0) + 8 * gg * 5 := key
          _ = 40 * gg := by ring
      linarith

/-! ## Interior template rows -/

@[expose] def rowCert : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [
  ((0, 3, 2), (1, 3, 5), (1, 3, 5)),
  ((0, 4, 3), (1, 4, 7), (1, 4, 7)),
  ((1, 3, 5), (4, 24, 5), (4, 24, 5)),
  ((1, 5, 6), (4, 6, 23), (4, 6, 23)),
  ((0, 7, 4), (1, 7, 39), (1, 7, 39)),
  ((0, 1, 8), (7, 8, 36), (7, 8, 36)),
  ((0, 8, 9), (7, 9, 32), (7, 9, 32)),
  ((1, 10, 8), (7, 10, 38), (7, 10, 38)),
  ((1, 11, 3), (2, 11, 45), (2, 11, 45)),
  ((1, 2, 12), (11, 12, 42), (11, 12, 42)),
  ((2, 13, 12), (11, 13, 44), (11, 13, 44)),
  ((2, 14, 19), (3, 14, 15), (3, 14, 15)),
  ((2, 15, 14), (3, 15, 48), (3, 15, 48)),
  ((2, 16, 15), (3, 16, 50), (3, 16, 50)),
  ((3, 11, 17), (14, 17, 54), (14, 17, 54)),
  ((11, 18, 17), (14, 18, 56), (14, 18, 56)),
  ((2, 14, 19), (11, 69, 19), (11, 69, 19)),
  ((2, 20, 11), (19, 20, 63), (19, 20, 63)),
  ((2, 21, 20), (19, 21, 59), (19, 21, 59)),
  ((11, 20, 22), (19, 22, 65), (19, 22, 65)),
  ((4, 6, 23), (5, 24, 23), (5, 24, 23)),
  ((4, 24, 5), (23, 24, 25), (23, 24, 25)),
  ((4, 23, 25), (4, 25, 24), (23, 24, 25)),
  ((1, 6, 26), (4, 28, 26), (4, 28, 26)),
  ((1, 26, 27), (4, 27, 28), (4, 27, 28)),
  ((4, 27, 28), (4, 28, 26), (26, 28, 27)),
  ((0, 9, 29), (7, 31, 29), (7, 31, 29)),
  ((0, 29, 30), (7, 30, 31), (7, 30, 31)),
  ((7, 30, 31), (7, 31, 29), (29, 31, 30)),
  ((7, 9, 32), (8, 33, 32), (8, 33, 32)),
  ((7, 33, 8), (32, 33, 34), (32, 33, 34)),
  ((7, 32, 34), (7, 34, 33), (32, 33, 34)),
  ((7, 35, 10), (8, 35, 36), (8, 35, 36)),
  ((7, 8, 36), (35, 37, 36), (35, 37, 36)),
  ((7, 36, 37), (7, 37, 35), (35, 37, 36)),
  ((1, 38, 10), (7, 38, 40), (7, 38, 40)),
  ((1, 7, 39), (38, 39, 40), (38, 39, 40)),
  ((7, 38, 40), (7, 40, 39), (38, 39, 40)),
  ((11, 41, 13), (12, 41, 42), (12, 41, 42)),
  ((11, 12, 42), (41, 43, 42), (41, 43, 42)),
  ((11, 42, 43), (11, 43, 41), (41, 43, 42)),
  ((2, 44, 13), (11, 44, 46), (11, 44, 46)),
  ((2, 11, 45), (44, 45, 46), (44, 45, 46)),
  ((11, 44, 46), (11, 46, 45), (44, 45, 46)),
  ((3, 47, 16), (15, 47, 48), (15, 47, 48)),
  ((3, 15, 48), (47, 49, 48), (47, 49, 48)),
  ((3, 48, 49), (3, 49, 47), (47, 49, 48)),
  ((2, 50, 16), (3, 50, 52), (3, 50, 52)),
  ((2, 3, 51), (50, 51, 52), (50, 51, 52)),
  ((3, 50, 52), (3, 52, 51), (50, 51, 52)),
  ((14, 53, 18), (17, 53, 54), (17, 53, 54)),
  ((14, 17, 54), (53, 55, 54), (53, 55, 54)),
  ((14, 54, 55), (14, 55, 53), (53, 55, 54)),
  ((11, 56, 18), (14, 56, 58), (14, 56, 58)),
  ((11, 14, 57), (56, 57, 58), (56, 57, 58)),
  ((14, 56, 58), (14, 58, 57), (56, 57, 58)),
  ((2, 59, 21), (19, 59, 61), (19, 59, 61)),
  ((2, 19, 60), (59, 60, 61), (59, 60, 61)),
  ((19, 59, 61), (19, 61, 60), (59, 60, 61)),
  ((19, 62, 21), (20, 62, 63), (20, 62, 63)),
  ((19, 20, 63), (62, 64, 63), (62, 64, 63)),
  ((19, 63, 64), (19, 64, 62), (62, 64, 63)),
  ((19, 22, 65), (20, 66, 65), (20, 66, 65)),
  ((19, 66, 20), (65, 66, 67), (65, 66, 67)),
  ((19, 65, 67), (19, 67, 66), (65, 66, 67)),
  ((11, 22, 68), (19, 70, 68), (19, 70, 68)),
  ((11, 68, 69), (19, 69, 70), (19, 69, 70)),
  ((19, 69, 70), (19, 70, 68), (68, 70, 69))]

@[expose] def rowOK (t : ℕ) (c : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Bool :=
  templateFaces.contains c.1 && templateFaces.contains c.2.1 && templateFaces.contains c.2.2 &&
  tmemB t c.1 && tmemB t c.2.1 && tmemB t c.2.2 &&
  [c.1.1, c.1.2.1, c.1.2.2].all fun u => !tmemB u c.2.1 || !tmemB u c.2.2 || u == t

theorem rowCert_ok :
    (List.range' 3 68).all (fun t => rowOK t (rowCert.getD (t - 3) ((0,0,0),(0,0,0),(0,0,0)))) = true := by
  decide +kernel

theorem mem_genCellFaceSet {q : ℕ → E3} {f : ℕ × ℕ × ℕ} {p : E3} :
    p ∈ genCellFaceSet q f ↔ p = q f.1 ∨ p = q f.2.1 ∨ p = q f.2.2 := by
  simp [genCellFaceSet]

theorem row_extreme
    (hcells : ∀ x ∈ cellIdx, ∀ f ∈ templateFaces, IsFace axSolid (genCellFaceSet (cellPoint x) f))
    (hinj : ∀ x : CellIdx, x ∈ cellIdx → ∀ i, i < 71 → ∀ j, j < 71 → cellPoint x i = cellPoint x j → i = j)
    {x : CellIdx} (hx : x ∈ cellIdx) {t : ℕ} (ht3 : 3 ≤ t) (ht : t < 71) :
    cellPoint x t ∈ (convexHull ℝ (axSolid : Set E3)).extremePoints ℝ := by
  have hc := List.all_eq_true.1 rowCert_ok t (List.mem_range'_1.2 ⟨ht3, by omega⟩)
  set c := rowCert.getD (t - 3) ((0,0,0),(0,0,0),(0,0,0))
  simp only [rowOK, Bool.and_eq_true, List.contains_iff_mem] at hc
  obtain ⟨⟨⟨⟨⟨⟨hF, hG⟩, hH⟩, tF⟩, tG⟩, tH⟩, hall⟩ := hc
  rw [tmemB_iff] at tF tG tH
  obtain ⟨-, -, nF, bF, onF, ltF⟩ := hcells x hx c.1 hF
  obtain ⟨-, -, nG, bG, onG, ltG⟩ := hcells x hx c.2.1 hG
  obtain ⟨-, -, nH, bH, onH, ltH⟩ := hcells x hx c.2.2 hH
  have memF : cellPoint x t ∈ genCellFaceSet (cellPoint x) c.1 := by
    rw [mem_genCellFaceSet]; rcases tF with h | h | h <;> rw [← h] <;> simp
  have memG : cellPoint x t ∈ genCellFaceSet (cellPoint x) c.2.1 := by
    rw [mem_genCellFaceSet]; rcases tG with h | h | h <;> rw [← h] <;> simp
  have memH : cellPoint x t ∈ genCellFaceSet (cellPoint x) c.2.2 := by
    rw [mem_genCellFaceSet]; rcases tH with h | h | h <;> rw [← h] <;> simp
  have leF : ∀ q ∈ axSolid, inner ℝ nF q ≤ bF := fun q hq => by
    by_cases h : q ∈ genCellFaceSet (cellPoint x) c.1
    · exact (onF q h).le
    · exact (ltF q hq h).le
  have leG : ∀ q ∈ axSolid, inner ℝ nG q ≤ bG := fun q hq => by
    by_cases h : q ∈ genCellFaceSet (cellPoint x) c.2.1
    · exact (onG q h).le
    · exact (ltG q hq h).le
  have leH : ∀ q ∈ axSolid, inner ℝ nH q ≤ bH := fun q hq => by
    by_cases h : q ∈ genCellFaceSet (cellPoint x) c.2.2
    · exact (onH q h).le
    · exact (ltH q hq h).le
  have rF := templateFaces_rows c.1 hF
  have rG := templateFaces_rows c.2.1 hG
  have rH := templateFaces_rows c.2.2 hH
  refine mem_extremePoints_of_functional (cellPoint_mem hx ht) (nF + nG + nH) (bF + bG + bH)
    (by rw [inner_add_left, inner_add_left, onF _ memF, onG _ memG, onH _ memH]) ?_
  intro q hq hne
  rw [inner_add_left, inner_add_left]
  have l1 := leF q hq; have l2 := leG q hq; have l3 := leH q hq
  by_cases qF : q ∈ genCellFaceSet (cellPoint x) c.1
  · by_cases qG : q ∈ genCellFaceSet (cellPoint x) c.2.1
    · by_cases qH : q ∈ genCellFaceSet (cellPoint x) c.2.2
      · exfalso
        apply hne
        -- the row of `q` in face `F` is also a row of `G` and `H`
        rw [mem_genCellFaceSet] at qF qG qH
        have key : ∀ u, tmem u c.1 → q = cellPoint x u → u = t := by
          intro u hu hqu
          have hu71 : u < 71 := by rcases hu with rfl | rfl | rfl <;> omega
          have hug : tmem u c.2.1 := by
            rcases qG with h | h | h <;> rw [hqu] at h
            · have := hinj x hx u hu71 _ rG.1 h; rw [this]; exact Or.inl rfl
            · have := hinj x hx u hu71 _ rG.2.1 h; rw [this]; exact Or.inr (Or.inl rfl)
            · have := hinj x hx u hu71 _ rG.2.2 h; rw [this]; exact Or.inr (Or.inr rfl)
          have huh : tmem u c.2.2 := by
            rcases qH with h | h | h <;> rw [hqu] at h
            · have := hinj x hx u hu71 _ rH.1 h; rw [this]; exact Or.inl rfl
            · have := hinj x hx u hu71 _ rH.2.1 h; rw [this]; exact Or.inr (Or.inl rfl)
            · have := hinj x hx u hu71 _ rH.2.2 h; rw [this]; exact Or.inr (Or.inr rfl)
          have hmem : u ∈ [c.1.1, c.1.2.1, c.1.2.2] := by
            rcases hu with rfl | rfl | rfl <;> simp
          have := List.all_eq_true.1 hall u hmem
          rw [← tmemB_iff] at hug huh
          simp only [hug, huh, Bool.not_true, Bool.false_or, beq_iff_eq] at this
          exact this
        rcases qF with h | h | h
        · rw [h, key _ (Or.inl rfl) h]
        · rw [h, key _ (Or.inr (Or.inl rfl)) h]
        · rw [h, key _ (Or.inr (Or.inr rfl)) h]
      · have := ltH q hq qH; linarith
    · have := ltG q hq qG; linarith
  · have := ltF q hq qF; linarith

/-- `ax_extreme`, given the cell faces and the injectivity of the placement. -/
theorem ax_extreme_of
    (hcells : ∀ x ∈ cellIdx, ∀ f ∈ templateFaces, IsFace axSolid (genCellFaceSet (cellPoint x) f))
    (hinj : ∀ x : CellIdx, x ∈ cellIdx → ∀ i, i < 71 → ∀ j, j < 71 → cellPoint x i = cellPoint x j → i = j) :
    ∀ p ∈ axSolid, p ∈ (convexHull ℝ (axSolid : Set E3)).extremePoints ℝ := by
  intro p hp
  rcases sphere_points hp with h | ⟨x, hx, t, ht, t1, t2, rfl⟩
  · exact sphere_extreme hp h
  · by_cases t0 : t = 0
    · subst t0
      obtain ⟨⟨hi0, hi1⟩, ⟨hj0, hj1⟩, -⟩ := mem_cellIdx.1 hx
      rw [(cellPoint_012 x).1]
      exact centre_extreme hi0 hi1 hj0 hj1
    · exact row_extreme hcells hinj hx (by omega) ht

end AllAxes
end FlatDurer
