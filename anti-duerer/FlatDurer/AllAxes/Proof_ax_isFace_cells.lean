module

public import FlatDurer.AllAxes.Proof_ax_isFace_cells_Star

public section

/-!
# Proof of `ax_isFace_cells`

Every template face of every cell is a strict face of `axSolid`.

For the cell `x` with coarse triangle `c, p, p'`, legs `a₁ = p - c`, `a₂ = p' - c`, normal
`n = a₁ × a₂`, `D = ‖n‖²` and the template face `f` with lifted normal `ν = ν_f` (`ν₂ > 0`), the
supporting functional is
`ψ(y) = ⟪N, y⟫ - C`, `N = γ ν₀ (a₂ × n) + γ ν₁ (n × a₁) + ν₂ n`, `C = ⟪N, c⟫ + γ D ⟪ν, tVec f.1⟫`.
Since `(a₂ × n, n × a₁, n)` is dual to `(a₁, a₂, n)` up to `D`, on the rows of `x` it equals
`γ D ⟪ν, tVec t - tVec f.1⟫` (zero on `f`, negative elsewhere by template convexity).  Every other
point `y` of the solid has `⟪n, y - c⟫ ≤ -axM0/16` and `‖y - c‖ ≤ 3` (`cell_star`), and the
`γ`-terms are far too small to compensate (`γ = 2⁻⁷⁰⁰⁰⁰`).
-/

namespace FlatDurer
namespace AllAxes
namespace AxC

set_option exponentiation.threshold 2000

theorem mem_axSolid {x : CellIdx} (hx : x ∈ cellIdx) {t : ℕ} (ht : t < 71) :
    cellPoint x t ∈ axSolid := by
  classical
  unfold axSolid
  exact Finset.mem_union_right _
    (Finset.mem_image.2 ⟨(x, t), Finset.mem_product.2 ⟨hx, Finset.mem_range.2 ht⟩, rfl⟩)

theorem dual_eval (a1 a2 : E3) (γ v0 v1 v2 : ℝ) :
    inner ℝ (crossE a2 (crossE a1 a2)) (v0 • a1 + v1 • a2 + v2 • (γ • crossE a1 a2)) =
        v0 * inner ℝ (crossE a1 a2) (crossE a1 a2) ∧
    inner ℝ (crossE (crossE a1 a2) a1) (v0 • a1 + v1 • a2 + v2 • (γ • crossE a1 a2)) =
        v1 * inner ℝ (crossE a1 a2) (crossE a1 a2) ∧
    inner ℝ (crossE a1 a2) (v0 • a1 + v1 • a2 + v2 • (γ • crossE a1 a2)) =
        v2 * γ * inner ℝ (crossE a1 a2) (crossE a1 a2) := by
  simp only [inner_add_right, real_inner_smul_right, dual1_a1, dual1_a2, dual1_n, dual2_a1,
    dual2_a2, dual2_n, inner_cross_left, inner_cross_right]
  refine ⟨by ring, by ring, by ring⟩

/-- Every point of the solid is a row of the cell or far below the coarse plane of the cell. -/
theorem cell_star (i j : ℤ) (k : ℕ) (hx : ((i, j), k) ∈ cellIdx) (y : E3) (hy : y ∈ axSolid) :
    (∃ t, t < 71 ∧ y = cellPoint ((i, j), k) t) ∨
      (inner ℝ (crossE (cellA1 ((i, j), k)) (cellA2 ((i, j), k))) (y - cenPt i j) ≤ -(axM0 / 16) ∧
        ‖y - cenPt i j‖ ≤ 3) := by
  classical
  obtain ⟨⟨⟨hi, hi'⟩, ⟨hj, hj'⟩⟩, hk⟩ := (mem_cellIdx i j k).1 hx
  obtain ⟨-, hcen, hlat, hpole, hE, hN, hW, hS⟩ := cell_margin i j k hi hi' hj hj' hk
  have hM := axM0_pos
  obtain ⟨g0, g1, g2, g3⟩ := gg_facts
  have hc1 := norm_cen i j
  have coarse : ∀ w : E3, ‖w‖ ≤ 1 →
      inner ℝ (crossE (cellA1 ((i, j), k)) (cellA2 ((i, j), k))) (w - cenPt i j) ≤ -axM0 →
      (inner ℝ (crossE (cellA1 ((i, j), k)) (cellA2 ((i, j), k))) (w - cenPt i j) ≤ -(axM0 / 16) ∧
        ‖w - cenPt i j‖ ≤ 3) := by
    intro w hw h
    refine ⟨by linarith, ?_⟩
    calc ‖w - cenPt i j‖ ≤ ‖w‖ + ‖cenPt i j‖ := norm_sub_le _ _
      _ ≤ 3 := by linarith
  unfold axSolid at hy
  rcases Finset.mem_union.1 hy with hy | hy
  · right
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact coarse _ norm_pole.le hpole
    · exact coarse _ (norm_sig _ _).le hE
    · exact coarse _ (norm_sig _ _).le hN
    · exact coarse _ (norm_sig _ _).le hW
    · exact coarse _ (norm_sig _ _).le hS
  · obtain ⟨⟨⟨⟨i', j'⟩, k'⟩, t⟩, hxt, rfl⟩ := Finset.mem_image.1 hy
    rw [Finset.mem_product, Finset.mem_range] at hxt
    obtain ⟨hx', ht⟩ := hxt
    obtain ⟨⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, hk'⟩ := (mem_cellIdx i' j' k').1 hx'
    by_cases hsame : ((i', j'), k') = ((i, j), k)
    · left; exact ⟨t, ht, by rw [hsame]⟩
    have hlat' : ∀ k'' : ℕ, ∀ a b : ℤ, (a, b) = sqCorner i' j' k'' →
        (∃ t, t < 71 ∧ latPt a b = cellPoint ((i, j), k) t) ∨
        (inner ℝ (crossE (cellA1 ((i, j), k)) (cellA2 ((i, j), k))) (latPt a b - cenPt i j) ≤
            -(axM0 / 16) ∧ ‖latPt a b - cenPt i j‖ ≤ 3) := by
      intro k'' a b hab
      obtain ⟨cb1, cb2, cb3, cb4⟩ := sqCorner_bounds i' j' k'' hi1 hi2 hj1 hj2
      rw [← hab] at cb1 cb2 cb3 cb4
      by_cases h1 : (a, b) = sqCorner i j k
      · left; refine ⟨1, by norm_num, ?_⟩
        rw [cellPoint_1]; dsimp only; rw [← h1]
      by_cases h2 : (a, b) = sqCorner i j (k + 1)
      · left; refine ⟨2, by norm_num, ?_⟩
        rw [cellPoint_2]; dsimp only; rw [← h2]
      right
      exact coarse _ (norm_lat _ _).le ((hlat a b cb1 cb2 cb3 cb4).2 h1 h2)
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t) with rfl | rfl | rfl | ht3
    · rw [cellPoint_0]; dsimp only
      by_cases hij : (i', j') = (i, j)
      · left; refine ⟨0, by norm_num, ?_⟩
        rw [cellPoint_0]; rw [Prod.mk.injEq] at hij; rw [hij.1, hij.2]
      · right; exact coarse _ (norm_cen _ _) ((hcen i' j' hi1 hi2 hj1 hj2).2 hij)
    · rw [cellPoint_1]; dsimp only
      exact hlat' k' _ _ (Prod.mk.eta)
    · rw [cellPoint_2]; dsimp only
      exact hlat' (k' + 1) _ _ (Prod.mk.eta)
    · right
      obtain ⟨l1b, l2b, l3b⟩ := row_interior ht3 ht
      obtain ⟨-, -, -, -, z0, z1⟩ := row_bounds ht
      obtain ⟨cb1, cb2, cb3, cb4⟩ := sqCorner_bounds i' j' k' hi1 hi2 hj1 hj2
      obtain ⟨cq1, cq2, cq3, cq4⟩ := sqCorner_bounds i' j' (k' + 1) hi1 hi2 hj1 hj2
      have hone :
          inner ℝ (crossE (cellA1 ((i, j), k)) (cellA2 ((i, j), k))) (cenPt i' j' - cenPt i j) ≤
              -axM0 ∨
          inner ℝ (crossE (cellA1 ((i, j), k)) (cellA2 ((i, j), k)))
              (latPt (sqCorner i' j' k').1 (sqCorner i' j' k').2 - cenPt i j) ≤ -axM0 ∨
          inner ℝ (crossE (cellA1 ((i, j), k)) (cellA2 ((i, j), k)))
              (latPt (sqCorner i' j' (k' + 1)).1 (sqCorner i' j' (k' + 1)).2 - cenPt i j) ≤
              -axM0 := by
        by_cases hij : (i', j') = (i, j)
        · rw [Prod.mk.injEq] at hij
          obtain ⟨rfl, rfl⟩ := hij
          have hkne : k' ≠ k := fun h => hsame (by rw [h])
          rcases corner_off i' j' k k' hk hk' hkne with h | h
          · exact Or.inr (Or.inl ((hlat _ _ cb1 cb2 cb3 cb4).2 (by rw [Prod.mk.eta]; exact h.1)
              (by rw [Prod.mk.eta]; exact h.2)))
          · exact Or.inr (Or.inr ((hlat _ _ cq1 cq2 cq3 cq4).2 (by rw [Prod.mk.eta]; exact h.1)
              (by rw [Prod.mk.eta]; exact h.2)))
        · exact Or.inl ((hcen i' j' hi1 hi2 hj1 hj2).2 hij)
      have hN0 : ‖cenPt i' j' - cenPt i j‖ ≤ 2 := by
        calc _ ≤ ‖cenPt i' j'‖ + ‖cenPt i j‖ := norm_sub_le _ _
          _ ≤ 2 := by linarith [norm_cen i' j']
      have hN1 : ∀ a b : ℤ, ‖latPt a b - cenPt i j‖ ≤ 2 := by
        intro a b
        calc _ ≤ ‖latPt a b‖ + ‖cenPt i j‖ := norm_sub_le _ _
          _ ≤ 2 := by rw [norm_lat]; linarith
      obtain ⟨r1, r2⟩ := interior_bound (crossE (cellA1 ((i, j), k)) (cellA2 ((i, j), k)))
        (cenPt i j) (cenPt i' j') (latPt (sqCorner i' j' k').1 (sqCorner i' j' k').2)
        (latPt (sqCorner i' j' (k' + 1)).1 (sqCorner i' j' (k' + 1)).2)
        (crossE (cellA1 ((i', j'), k')) (cellA2 ((i', j'), k'))) (cellPoint ((i', j'), k') t)
        (tVec t 0) (tVec t 1) (tVec t 2) gg axM0 (cellPoint_eq _ t) l1b l2b l3b z0 z1 g0.le
        (hcen i' j' hi1 hi2 hj1 hj2).1 (hlat _ _ cb1 cb2 cb3 cb4).1 (hlat _ _ cq1 cq2 cq3 cq4).1
        hone hM.le (norm_n _) (norm_n _) hN0 (hN1 _ _) (hN1 _ _)
      exact ⟨by linarith, by linarith⟩

end AxC

open AxC in
/-- Every template face of every cell is a strict face of `axSolid`. -/
theorem ax_isFace_cells_proof : ∀ x ∈ cellIdx, ∀ f ∈ templateFaces,
    IsFace axSolid (genCellFaceSet (cellPoint x) f) := by
  classical
  intro x hx f hf
  obtain ⟨⟨i, j⟩, k⟩ := x
  obtain ⟨hfa, hfb, hfc⟩ := templateFaces_rows f hf
  obtain ⟨⟨⟨hi, hi'⟩, ⟨hj, hj'⟩⟩, hk⟩ := (mem_cellIdx i j k).1 hx
  have hK := (cell_margin i j k hi hi' hj hj' hk).1
  obtain ⟨g0, g1, g2, g3⟩ := gg_facts
  obtain ⟨ν0, ν1, ν2, ν2'⟩ := tnu_bounds hf
  have hM := axM0_pos
  -- abbreviations
  obtain ⟨c, hc⟩ : ∃ c, c = cenPt i j := ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ a, a = cellA1 ((i, j), k) := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a, a = cellA2 ((i, j), k) := ⟨_, rfl⟩
  have hrow : ∀ t, cellPoint ((i, j), k) t - c =
      tVec t 0 • a1 + tVec t 1 • a2 + tVec t 2 • (gg • crossE a1 a2) := by
    intro t; rw [cellPoint_eq, hc, ha1, ha2]; dsimp only; abel
  rw [← ha1, ← ha2, ← hc] at hK
  have hstar := cell_star i j k hx
  rw [← ha1, ← ha2, ← hc] at hstar
  have hn1 : ‖crossE a1 a2‖ ≤ 4 := by rw [ha1, ha2]; exact norm_n _
  have na1 : ‖a1‖ ≤ 2 := by rw [ha1]; exact norm_A1 _
  have na2 : ‖a2‖ ≤ 2 := by rw [ha2]; exact norm_A2 _
  obtain ⟨n, hn⟩ : ∃ n, n = crossE a1 a2 := ⟨_, rfl⟩
  rw [← hn] at hK hstar hn1
  have hne : n ≠ 0 := by
    intro h; rw [h, inner_zero_left] at hK; have : 0 < hh ^ 2 / 1500 := by have := hh_pos; positivity
    linarith
  obtain ⟨D, hD⟩ : ∃ D, D = inner ℝ n n := ⟨_, rfl⟩
  have hD0 : 0 < D := by
    rw [hD, real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.2 hne) 2
  have hD1 : D ≤ 16 := by
    rw [hD, real_inner_self_eq_norm_sq]
    have := norm_nonneg n
    nlinarith
  have hev : ∀ t, inner ℝ (crossE a2 n) (cellPoint ((i, j), k) t - c) = tVec t 0 * D ∧
      inner ℝ (crossE n a1) (cellPoint ((i, j), k) t - c) = tVec t 1 * D ∧
      inner ℝ n (cellPoint ((i, j), k) t - c) = tVec t 2 * gg * D := by
    intro t; rw [hrow, hD, hn]; exact dual_eval a1 a2 gg _ _ _
  -- the face functional
  obtain ⟨N, hN⟩ : ∃ N : E3, N = (gg * tnu f 0) • crossE a2 n + (gg * tnu f 1) • crossE n a1 +
      tnu f 2 • n := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = inner ℝ N c + gg * D * inner ℝ (tnu f) (tVec f.1) := ⟨_, rfl⟩
  have hψ : ∀ y, inner ℝ N y - C = gg * tnu f 0 * inner ℝ (crossE a2 n) (y - c) +
      gg * tnu f 1 * inner ℝ (crossE n a1) (y - c) + tnu f 2 * inner ℝ n (y - c) -
      gg * D * inner ℝ (tnu f) (tVec f.1) := by
    intro y
    rw [hC, hN]
    simp only [inner_add_left, real_inner_smul_left, inner_sub_right]
    ring
  have hψrow : ∀ t, inner ℝ N (cellPoint ((i, j), k) t) - C =
      gg * D * inner ℝ (tnu f) (tVec t - tVec f.1) := by
    intro t
    obtain ⟨e1, e2, e3⟩ := hev t
    rw [hψ, e1, e2, e3, inner_sub_right, inner3 (tnu f) (tVec t)]
    ring
  -- points far below
  have hψfar : ∀ y, inner ℝ n (y - c) ≤ -(axM0 / 16) → ‖y - c‖ ≤ 3 → inner ℝ N y - C < 0 := by
    intro y h1 h2
    rw [hψ]
    have w1 : ‖crossE a2 n‖ ≤ 8 := by
      calc _ ≤ ‖a2‖ * ‖n‖ := norm_cross_le _ _
        _ ≤ 2 * 4 := mul_le_mul na2 hn1 (norm_nonneg _) (by norm_num)
        _ = 8 := by norm_num
    have w2 : ‖crossE n a1‖ ≤ 8 := by
      calc _ ≤ ‖n‖ * ‖a1‖ := norm_cross_le _ _
        _ ≤ 4 * 2 := mul_le_mul hn1 na1 (norm_nonneg _) (by norm_num)
        _ = 8 := by norm_num
    have i1 : |inner ℝ (crossE a2 n) (y - c)| ≤ 24 := by
      calc _ ≤ ‖crossE a2 n‖ * ‖y - c‖ := abs_real_inner_le_norm _ _
        _ ≤ 8 * 3 := mul_le_mul w1 h2 (norm_nonneg _) (by norm_num)
        _ = 24 := by norm_num
    have i2 : |inner ℝ (crossE n a1) (y - c)| ≤ 24 := by
      calc _ ≤ ‖crossE n a1‖ * ‖y - c‖ := abs_real_inner_le_norm _ _
        _ ≤ 8 * 3 := mul_le_mul w2 h2 (norm_nonneg _) (by norm_num)
        _ = 24 := by norm_num
    have i3 : |inner ℝ (tnu f) (tVec f.1)| ≤ 6 := by
      obtain ⟨b0, b1, b2, b3, b4, b5⟩ := row_bounds hfa
      rw [inner3]
      have q0 : |tnu f 0 * tVec f.1 0| ≤ 2 := by
        rw [abs_mul, abs_of_nonneg b0]; nlinarith [abs_nonneg (tnu f 0)]
      have q1 : |tnu f 1 * tVec f.1 1| ≤ 2 := by
        rw [abs_mul, abs_of_nonneg b2]; nlinarith [abs_nonneg (tnu f 1)]
      have q2 : |tnu f 2 * tVec f.1 2| ≤ 2 := by
        rw [abs_mul, abs_of_nonneg b4,
          abs_of_pos (lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2) ^ 336) ν2)]
        nlinarith
      calc _ ≤ |tnu f 0 * tVec f.1 0 + tnu f 1 * tVec f.1 1| + |tnu f 2 * tVec f.1 2| := abs_add_le _ _
        _ ≤ |tnu f 0 * tVec f.1 0| + |tnu f 1 * tVec f.1 1| + |tnu f 2 * tVec f.1 2| := by
            gcongr; exact abs_add_le _ _
        _ ≤ 6 := by linarith
    have t1 : gg * tnu f 0 * inner ℝ (crossE a2 n) (y - c) ≤ 48 * gg := by
      have : |gg * tnu f 0 * inner ℝ (crossE a2 n) (y - c)| ≤ gg * 2 * 24 := by
        rw [abs_mul, abs_mul, abs_of_pos g0]
        gcongr
      linarith [le_abs_self (gg * tnu f 0 * inner ℝ (crossE a2 n) (y - c))]
    have t2 : gg * tnu f 1 * inner ℝ (crossE n a1) (y - c) ≤ 48 * gg := by
      have : |gg * tnu f 1 * inner ℝ (crossE n a1) (y - c)| ≤ gg * 2 * 24 := by
        rw [abs_mul, abs_mul, abs_of_pos g0]
        gcongr
      linarith [le_abs_self (gg * tnu f 1 * inner ℝ (crossE n a1) (y - c))]
    have t3 : -(gg * D * inner ℝ (tnu f) (tVec f.1)) ≤ 96 * gg := by
      have : |gg * D * inner ℝ (tnu f) (tVec f.1)| ≤ gg * 16 * 6 := by
        rw [abs_mul, abs_mul, abs_of_pos g0, abs_of_pos hD0]
        gcongr
      linarith [neg_abs_le (gg * D * inner ℝ (tnu f) (tVec f.1))]
    have t4 : tnu f 2 * inner ℝ n (y - c) ≤ (1 / 2) ^ 336 * (-(axM0 / 16)) := by
      have hneg : inner ℝ n (y - c) ≤ 0 := by linarith
      calc tnu f 2 * inner ℝ n (y - c) ≤ (1 / 2) ^ 336 * inner ℝ n (y - c) :=
            mul_le_mul_of_nonpos_right ν2 hneg
        _ ≤ (1 / 2) ^ 336 * (-(axM0 / 16)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hgD : 0 < gg * D := mul_pos g0 hD0
  -- distinct corners
  have hplane : ∀ t t', cellPoint ((i, j), k) t = cellPoint ((i, j), k) t' →
      tVec t 0 = tVec t' 0 ∧ tVec t 1 = tVec t' 1 := by
    intro t t' h
    obtain ⟨e1, e2, -⟩ := hev t
    obtain ⟨e1', e2', -⟩ := hev t'
    rw [h] at e1 e2
    refine ⟨?_, ?_⟩
    · exact mul_right_cancel₀ hD0.ne' (e1.symm.trans e1')
    · exact mul_right_cancel₀ hD0.ne' (e2.symm.trans e2')
  have hν2 : tnu f 2 = (tVec f.2.1 0 - tVec f.1 0) * (tVec f.2.2 1 - tVec f.1 1) -
      (tVec f.2.1 1 - tVec f.1 1) * (tVec f.2.2 0 - tVec f.1 0) := by
    rw [tnu, cross2]; simp only [PiLp.sub_apply]
  have hν2pos : 0 < tnu f 2 := lt_of_lt_of_le (by positivity) ν2
  refine ⟨?_, ?_, N, C, ?_, ?_⟩
  · intro p hp
    simp only [genCellFaceSet, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact mem_axSolid hx hfa
    · exact mem_axSolid hx hfb
    · exact mem_axSolid hx hfc
  · rw [genCellFaceSet, Finset.card_eq_three]
    refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
    · intro h; obtain ⟨e0, e1⟩ := hplane _ _ h
      rw [hν2, ← e0, ← e1] at hν2pos; linarith
    · intro h; obtain ⟨e0, e1⟩ := hplane _ _ h
      rw [hν2, ← e0, ← e1] at hν2pos; linarith
    · intro h; obtain ⟨e0, e1⟩ := hplane _ _ h
      rw [hν2, ← e0, ← e1] at hν2pos; linarith
  · intro p hp
    simp only [genCellFaceSet, Finset.mem_insert, Finset.mem_singleton] at hp
    obtain ⟨o1, o2, o3⟩ := tnu_on f
    have key : ∀ t, inner ℝ (tnu f) (tVec t - tVec f.1) = 0 → inner ℝ N (cellPoint ((i, j), k) t) = C := by
      intro t ht
      have := hψrow t
      rw [ht, mul_zero] at this
      linarith
    rcases hp with rfl | rfl | rfl
    · exact key _ o1
    · exact key _ o2
    · exact key _ o3
  · intro p hp hpF
    rcases hstar p hp with ⟨t, ht, rfl⟩ | ⟨h1, h2⟩
    · have n1 : t ≠ f.1 := by
        rintro rfl; exact hpF (by simp [genCellFaceSet])
      have n2 : t ≠ f.2.1 := by
        rintro rfl; exact hpF (by simp [genCellFaceSet])
      have n3 : t ≠ f.2.2 := by
        rintro rfl; exact hpF (by simp [genCellFaceSet])
      have := hψrow t
      have hb := tnu_below hf ht n1 n2 n3
      have : gg * D * inner ℝ (tnu f) (tVec t - tVec f.1) < 0 := mul_neg_of_pos_of_neg hgD hb
      linarith
    · have := hψfar p h1 h2
      linarith

end AllAxes
end FlatDurer
