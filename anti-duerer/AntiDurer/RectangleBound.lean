module

public import AntiDurer.SubpatchBound
public import AntiDurer.RectangleCombinatorics

public section

/-! # Quantitative bounds from all useful rectangular patches -/

namespace AntiDurer

open Classical FlatDurer FlatDurer.AllAxes AntiDurerEmbedding

/-- A complete rectangle has `4*w*h` cells and `6*w*h+w+h` coarse interfaces. -/
theorem rectangle_geometric_witness (w h : Fin 5) (hw : 0 < w.val) (hh : 0 < h.val)
    (m n : ℕ) (hm : 0 < m)
    (hbudget : (6 * w.val * h.val + w.val + h.val) * m + n <
      8 * w.val * h.val * m + 1) :
    ∃ P : Polyhedron, n < P.K ∧
      P.vertices.card ≤ (274 * w.val * h.val + w.val + h.val + 1) * m + 1 ∧
      ∀ p ∈ P.vertices, ∀ j, ∃ q : ℚ, p j = (q : ℝ) := by
  apply subpatch_geometric_witness (rectangleCells w h)
    (rectangleCells_nonempty w h hw hh)
    (274 * w.val * h.val + w.val + h.val + 1)
    (6 * w.val * h.val + w.val + h.val) m n hm
    (rectangleCells_rows_card_le w h hw hh) (rectangleCells_edges_card_le w h hw hh)
  rw [rectangleCells_card]
  convert hbudget using 1
  ring

/-- The integer ceiling of `n/g`, multiplied by `g`, covers `n`. -/
theorem le_mul_ceil_div (n g : ℕ) (hg : 0 < g) :
    n ≤ g * ((n + (g - 1)) / g) := by
  have hmod := Nat.mod_lt (n + (g - 1)) hg
  have hdiv := Nat.mod_add_div (n + (g - 1)) g
  omega

/-- A rectangle with sheet gain `g` gives a rational witness at every positive target. -/
theorem rectangle_geometric_gain (w h : Fin 5) (hw : 0 < w.val) (hh : 0 < h.val)
    (g : ℕ) (hg : 0 < g)
    (hgain : 8 * w.val * h.val = 6 * w.val * h.val + w.val + h.val + g)
    (n : ℕ) (hn : 0 < n) :
    ∃ P : Polyhedron, n < P.K ∧
      P.vertices.card ≤ (274 * w.val * h.val + w.val + h.val + 1) *
        ((n + (g - 1)) / g) + 1 ∧
      ∀ p ∈ P.vertices, ∀ j, ∃ q : ℚ, p j = (q : ℝ) := by
  let m := (n + (g - 1)) / g
  have hnm : n ≤ g * m := le_mul_ceil_div n g hg
  have hm : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro hm0
    rw [hm0, mul_zero] at hnm
    omega
  apply rectangle_geometric_witness w h hw hh m n hm
  have hid : (6 * w.val * h.val + w.val + h.val) * m + g * m =
      8 * w.val * h.val * m := by
    rw [← Nat.add_mul, ← hgain]
  omega

/-- The least of the eight useful rectangle bounds. -/
@[expose] def rectangleVertexBudget (n : ℕ) : ℕ :=
  min (min (min (552 * n + 1) (827 * ((n + 1) / 2) + 1))
    (min (1101 * ((n + 3) / 4) + 1) (1650 * ((n + 6) / 7) + 1)))
    (min (min (2199 * ((n + 9) / 10) + 1) (2473 * ((n + 11) / 12) + 1))
      (min (3296 * ((n + 16) / 17) + 1) (4393 * ((n + 23) / 24) + 1)))

/-- Every positive target has a rational convex polyhedron satisfying the best rectangular bound. -/
theorem antiDurer_geometric_rectangles (n : ℕ) (hn : 0 < n) :
    ∃ P : Polyhedron, n < P.K ∧ P.vertices.card ≤ rectangleVertexBudget n ∧
      ∀ p ∈ P.vertices, ∀ j, ∃ q : ℚ, p j = (q : ℝ) := by
  have h13 : ∃ P : Polyhedron, n < P.K ∧
      P.vertices.card ≤ 827 * ((n + 1) / 2) + 1 ∧
      ∀ p ∈ P.vertices, ∀ j, ∃ q : ℚ, p j = (q : ℝ) := by
    simpa using rectangle_geometric_gain (1 : Fin 5) (3 : Fin 5)
      (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num) n hn
  have h23 : ∃ P : Polyhedron, n < P.K ∧
      P.vertices.card ≤ 1650 * ((n + 6) / 7) + 1 ∧
      ∀ p ∈ P.vertices, ∀ j, ∃ q : ℚ, p j = (q : ℝ) := by
    simpa using rectangle_geometric_gain (2 : Fin 5) (3 : Fin 5)
      (by norm_num) (by norm_num) 7 (by norm_num) (by norm_num) n hn
  have h24 : ∃ P : Polyhedron, n < P.K ∧
      P.vertices.card ≤ 2199 * ((n + 9) / 10) + 1 ∧
      ∀ p ∈ P.vertices, ∀ j, ∃ q : ℚ, p j = (q : ℝ) := by
    simpa using rectangle_geometric_gain (2 : Fin 5) (4 : Fin 5)
      (by norm_num) (by norm_num) 10 (by norm_num) (by norm_num) n hn
  have h33 : ∃ P : Polyhedron, n < P.K ∧
      P.vertices.card ≤ 2473 * ((n + 11) / 12) + 1 ∧
      ∀ p ∈ P.vertices, ∀ j, ∃ q : ℚ, p j = (q : ℝ) := by
    simpa using rectangle_geometric_gain (3 : Fin 5) (3 : Fin 5)
      (by norm_num) (by norm_num) 12 (by norm_num) (by norm_num) n hn
  have h34 : ∃ P : Polyhedron, n < P.K ∧
      P.vertices.card ≤ 3296 * ((n + 16) / 17) + 1 ∧
      ∀ p ∈ P.vertices, ∀ j, ∃ q : ℚ, p j = (q : ℝ) := by
    simpa using rectangle_geometric_gain (3 : Fin 5) (4 : Fin 5)
      (by norm_num) (by norm_num) 17 (by norm_num) (by norm_num) n hn
  exact geometric_witness_min
    (geometric_witness_min (geometric_witness_min (antiDurer_geometric_small n hn) h13)
      (geometric_witness_min (antiDurer_geometric_medium n hn) h23))
    (geometric_witness_min (geometric_witness_min h24 h33)
      (geometric_witness_min h34 (antiDurer_geometric_patch n hn)))

theorem antiDurer_strict_geometric_rectangles (n : ℕ) (hn : 0 < n) :
    ∃ P : Polyhedron, n < P.KStrict ∧ P.vertices.card ≤ rectangleVertexBudget n ∧
      ∀ p ∈ P.vertices, ∀ j, ∃ q : ℚ, p j = (q : ℝ) := by
  obtain ⟨P, hP, hcard, hrat⟩ := antiDurer_geometric_rectangles n hn
  exact ⟨P, hP.trans_le P.K_le_KStrict, hcard, hrat⟩

end AntiDurer
