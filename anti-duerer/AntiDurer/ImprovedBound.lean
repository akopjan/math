module

public import AntiDurer.ImprovedGeometry
public import AntiDurer.ExteriorCounting
public import AntiDurer.StrictMinimum

public section

/-!
# A sharper linear bound on the number of vertices

Each protected block uses at most 690 distinct points.  Its first four
template rows already span affine three-space, so the lower auxiliary
points can be removed.  We retain a single placed `apexN` for the entire
construction.  A facet containing it supplies one extra exterior component.
Thus `n` blocks force more than `n` sheets using at most `690*n+1` vertices.
-/

namespace AntiDurer

open Classical FlatDurer FlatDurer.AllAxes AntiDurerEmbedding

theorem reducedCopies_rational {m : ℕ} (i₀ : Fin m) {t : ℝ} (ht : AntiDurerEmbedding.IsRat t) :
    ∀ p ∈ reducedCopies i₀ t, AntiDurerEmbedding.RVec p := by
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact rational_placed (AntiDurerEmbedding.isRat_nat i₀.val) ht
      (finiteBlock_rational _ (lowerPoints_subset_finiteBlock (by simp [lowerPoints])))
  · exact copies_rational m protectedBlock ht
      (fun p hp => finiteBlock_rational p (protectedBlock_subset_finiteBlock hp)) p hp

/-- For each positive `n`, `690*n+1` rational generating points suffice. -/
theorem antiDurer_rational_improved (n : ℕ) (hn : 0 < n) :
    ∃ S : Finset E3, IsPolyhedron S ∧ n < K S ∧
      S.card ≤ 690 * n + 1 ∧ (∀ p ∈ S, ∀ j, ∃ q : ℚ, p j = (q : ℝ)) := by
  obtain ⟨normal, offset, hsub0, hcard0, hup, hon, hlt⟩ := exists_vertical_functionals
  obtain ⟨t, ht, ht1, hsep, _, hfaces⟩ :=
    replicate_supporting_faces_rational n hn axSolid verticalFaces normal offset
      axSolid_has_interior hsub0 hcard0 hon hlt hup
  let i₀ : Fin n := ⟨0, hn⟩
  let S := reducedCopies i₀ t
  have hS : IsPolyhedron S := reducedCopies_has_interior i₀ ht
  have hsub : ∀ i : Fin n × Fin 10, replicatedCell t i ⊆ facets S :=
    replicatedCell_subset_facets ht ht1 S hS (reducedCopies_faces i₀ hfaces)
  have hdisj : ∀ i j : Fin n × Fin 10, i ≠ j →
      Disjoint (replicatedCell t i) (replicatedCell t j) :=
    replicatedCell_disjoint ht hsep
  have hbudget : (replicatedEdges n t).card + n <
      2 * Nat.card (Fin n × Fin 10) + 1 := by
    have hb := replicatedEdges_card n t
    simp only [Nat.card_prod, Nat.card_fin]
    omega
  have hno : ¬ HasAtMostSheets S n :=
    no_at_most_sheets_of_cells_with_exterior S (replicatedCell t) hsub hdisj
      (replicatedCell_no_net ht ht1) (replicatedEdges n t)
      (replicatedEdges_cross ht S hsub) (replicatedEdges_two S n t)
      (reducedCopies_exterior_facet i₀ ht) n hbudget
  exact ⟨S, hS, not_hasAtMostSheets_iff_lt_K.mp hno,
    reducedCopies_card i₀ t, reducedCopies_rational i₀ (AntiDurerEmbedding.isRat_rat t)⟩

/-- The sharper bound counts genuine vertices of a geometric polyhedron. -/
theorem antiDurer_geometric_improved (n : ℕ) (hn : 0 < n) :
    ∃ P : Polyhedron, n < P.K ∧ P.vertices.card ≤ 690 * n + 1 ∧
      ∀ p ∈ P.vertices, ∀ j, ∃ q : ℚ, p j = (q : ℝ) := by
  obtain ⟨S, hS, hK, hcard, hrat⟩ := antiDurer_rational_improved n hn
  let P := Polyhedron.ofGenerators S hS
  refine ⟨P, ?_, ?_, ?_⟩
  · simpa only [P, Polyhedron.ofGenerators_K] using hK
  · exact (P.vertices_card_le_generators S rfl).trans hcard
  · intro p hp j
    exact hrat p (P.vertices_subset_generators S rfl hp) j

/-- The same geometric witnesses satisfy the strict boundary-contact convention. -/
theorem antiDurer_strict_geometric_improved (n : ℕ) (hn : 0 < n) :
    ∃ P : Polyhedron, n < P.KStrict ∧ P.vertices.card ≤ 690 * n + 1 ∧
      ∀ p ∈ P.vertices, ∀ j, ∃ q : ℚ, p j = (q : ℝ) := by
  obtain ⟨P, hP, hcard, hrat⟩ := antiDurer_geometric_improved n hn
  exact ⟨P, hP.trans_le P.K_le_KStrict, hcard, hrat⟩

end AntiDurer
