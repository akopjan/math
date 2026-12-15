module

public import AntiDurer.RectangleBound
public import AntiDurer.Demaine70

public section

/-!
# The vertex budget stated in the publication challenge

Prepared by Arseniy Akopyan.

The rectangle bounds come from the convex amplification in this development.
Demaine's checked seventy-vertex example improves the first positive target.
-/

namespace AntiDurer

/-- Demaine's 70-vertex example improves the case `n = 1`. -/
@[expose] def vertexBudget (n : ℕ) : ℕ :=
  if n = 1 then 70 else rectangleVertexBudget n

theorem antiDurer_geometric_publication (n : ℕ) (hn : 0 < n) :
    ∃ P : Polyhedron, n < P.K ∧ P.vertices.card ≤ vertexBudget n ∧
      RationalVertices P.vertices := by
  by_cases h : n = 1
  · subst n
    change ∃ P : Polyhedron, 1 < P.K ∧ P.vertices.card ≤ 70 ∧
      RationalVertices P.vertices
    exact antiDurer_geometric_seventy
  · obtain ⟨P, hK, hcard, hrat⟩ := antiDurer_geometric_rectangles n hn
    refine ⟨P, hK, ?_, ?_⟩
    · change P.vertices.card ≤ (if n = 1 then 70 else rectangleVertexBudget n)
      rw [ite_eq_right h]
      exact hcard
    · exact hrat

theorem antiDurer_strict_geometric_publication (n : ℕ) (hn : 0 < n) :
    ∃ P : Polyhedron, n < P.KStrict ∧ P.vertices.card ≤ vertexBudget n ∧
      RationalVertices P.vertices := by
  obtain ⟨P, hK, hcard, hrat⟩ := antiDurer_geometric_publication n hn
  exact ⟨P, hK.trans_le P.K_le_KStrict, hcard, hrat⟩

end AntiDurer
