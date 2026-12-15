module

public import FlatDurer.AllAxes.Robust
public import FlatDurer.Reduction.Develop

public section

/-!
# Proof of `exists_connected_development_of_adjacent`

A direct consequence of `Reduction.exists_connected_development_of_adj` (develop the triangles one
at a time, each new one sharing an edge with one already placed).
-/

namespace FlatDurer
namespace AllAxes

theorem exists_connected_development_of_adjacent_proof (F : Finset (Finset E3))
    (hF : ∀ T ∈ F, T.card = 3)
    (hadj : ∀ A ∈ F, ∀ B ∈ F,
      Relation.ReflTransGen (fun X Y => X ∈ F ∧ Y ∈ F ∧ ShareEdge X Y) A B) :
    ∃ φ, IsDevelopment F φ ∧ IsConnected F φ := by
  classical
  apply Reduction.exists_connected_development_of_adj F
  · intro T hT
    obtain ⟨x, y, z, hxy, -, -, rfl⟩ := Finset.card_eq_three.mp (hF T hT)
    exact ⟨x, y, z, hxy, fun w => by simp⟩
  · intro A hA B hB
    exact Relation.ReflTransGen.mono (fun X Y h => ⟨h.1, h.2.1, h.2.2⟩) A B (hadj A hA B hB)

end AllAxes
end FlatDurer
