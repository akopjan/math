module

public import AntiDurer

public section

/-!
# The Anti-Dürer Challenge: solution

Prepared by Arseniy Akopyan.

This module proves the standalone statements in Challenge.lean. It does not import
that file. Definitions appearing in the statements are fixed on both sides; the
Comparator checks their bodies as well as the three theorem types.
-/

namespace AntiDurer

open FlatDurer

private theorem canonical_vertices (P : Polyhedron) : IsVertexSet P.vertices := by
  refine ⟨P.vertices_isPolyhedron, ?_⟩
  intro p hp
  rw [P.vertices_hull, ← P.coe_vertices]
  exact hp

theorem unbounded_sheet_number :
    ∀ n : ℕ, ∃ S : Finset E3, IsVertexSet S ∧ ¬ HasAtMostSheets S n := by
  intro n
  obtain ⟨P, hP⟩ := antiDurer_geometric_unbounded n
  exact ⟨P.vertices, canonical_vertices P, not_hasAtMostSheets_iff_lt_K.mpr hP⟩

theorem rational_vertex_bound :
    ∀ n : ℕ, 0 < n → ∃ S : Finset E3,
      IsVertexSet S ∧ RationalVertices S ∧ S.card ≤ vertexBudget n ∧
        ¬ HasAtMostSheets S n := by
  intro n hn
  obtain ⟨P, hP, hcard, hrat⟩ := antiDurer_geometric_publication n hn
  exact ⟨P.vertices, canonical_vertices P, hrat, hcard,
    not_hasAtMostSheets_iff_lt_K.mpr hP⟩

theorem finite_sheet_number (S : Finset E3) : ∃ n : ℕ, HasAtMostSheets S n :=
  exists_sheet_bound S

end AntiDurer
