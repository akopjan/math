module

public import AntiDurer.Assemble
public import AntiDurer.CompactGeometry
public import AntiDurer.Minimum
public import AntiDurer.FiniteHullAudit

public section

/-!
# Quantitative anti-Dürer theorem

For every natural number `n`, a finite generating set with at most
`715 * (n + 1)` points suffices to force more than `n` sheets.
-/

namespace AntiDurer

open Classical FlatDurer FlatDurer.AllAxes AntiDurerEmbedding

theorem antiDurer_K_card_le (n : ℕ) :
    ∃ S : Finset E3, IsPolyhedron S ∧ n < K S ∧ S.card ≤ 715 * (n + 1) := by
  obtain ⟨t, ht, ht1, hsep, hS, hfaces, hcard⟩ := compact_witness_geometry n
  let S : Finset E3 := copies (n + 1) finiteBlock t
  have hsub : ∀ i : Fin (n + 1) × Fin 10, replicatedCell t i ⊆ facets S :=
    replicatedCell_subset_facets ht ht1 S hS hfaces
  have hdisj : ∀ i j : Fin (n + 1) × Fin 10, i ≠ j →
      Disjoint (replicatedCell t i) (replicatedCell t j) :=
    replicatedCell_disjoint ht hsep
  have hbudget : (replicatedEdges (n + 1) t).card + n <
      2 * Nat.card (Fin (n + 1) × Fin 10) := by
    have hb := replicatedEdges_card (n + 1) t
    simp only [Nat.card_prod, Nat.card_fin]
    omega
  exact ⟨S, hS, not_hasAtMostSheets_iff_lt_K.mp
    (no_at_most_sheets_of_cells S (replicatedCell t) hsub hdisj
      (replicatedCell_no_net ht ht1) (replicatedEdges (n + 1) t)
      (replicatedEdges_cross ht S hsub) (replicatedEdges_two S (n + 1) t) n hbudget), hcard⟩

/-- The same linear bound holds for the genuine vertices of the convex hull. -/
theorem antiDurer_K_vertices_le (n : ℕ) :
    ∃ S : Finset E3, IsPolyhedron S ∧ n < K S ∧
      ((convexHull ℝ (S : Set E3)).extremePoints ℝ).ncard ≤ 715 * (n + 1) := by
  obtain ⟨S, hS, hK, hcard⟩ := antiDurer_K_card_le n
  exact ⟨S, hS, hK, (finiteHull_extremePoints_ncard_le S).trans hcard⟩

end AntiDurer
