module

public import AntiDurer.ReplicatedGeometry
public import AntiDurer.PlacedBlock
public import AntiDurer.Sheets
public import AntiDurer.ConvexBase

public section

/-!
# Assembly of the replicated obstruction

Every geometric hypothesis in the counting argument is supplied by a concrete
family of convex hulls. No geometric existence assumption is left in the theorem.
-/

namespace AntiDurer

open Classical FlatDurer FlatDurer.AllAxes AntiDurerEmbedding

theorem replicatedCell_no_net {m : ℕ} {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (i : Fin m × Fin 10) (φ : Finset E3 → E3 → E2) :
    ¬ IsNet (replicatedCell t i) φ :=
  placed_vertical_faces_no_net (i.1.val : ℝ) ht ht1 i.2 φ

/-- The anti-Dürer conjecture: no uniform finite bound on the number of sheets exists. -/
theorem antiDurer : AntiDurerConjecture := by
  intro n
  obtain ⟨normal, offset, hsub0, hcard0, hup, hon, hlt⟩ := exists_vertical_functionals
  obtain ⟨t, ht, ht1, hsep, hinterior, hfaces⟩ :=
    replicate_supporting_faces_full (n + 1) (by omega) axSolid verticalFaces normal offset
      axSolid_has_interior hsub0 hcard0 hon hlt hup
  let S : Finset E3 := copies (n + 1) axSolid t
  have hS : IsPolyhedron S := hinterior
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
  exact ⟨S, hS, no_at_most_sheets_of_cells S (replicatedCell t) hsub hdisj
    (replicatedCell_no_net ht ht1) (replicatedEdges (n + 1) t)
    (replicatedEdges_cross ht S hsub) (replicatedEdges_two S (n + 1) t) n hbudget⟩

end AntiDurer
