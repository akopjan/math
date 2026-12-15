module

public import AntiDurer.DemaineCompatibility
public import AntiDurer.StrictMinimum
public import AntiDurer.PublicationDefs
public import Durer.Champions.Tet70ZeroDeg3

public section

/-!
# A seventy-vertex witness for more than one sheet

The cap templates and Lean proof are due to Erik D. Demaine,
`ununfoldable-convex`, commit `4b8b13921afae12db4207e5b34499f81e5137086`.
The two-strong/two-weak tetrahedral arrangement is due to Takumi Shiota and
Tonan Kamata, as acknowledged in Demaine's repository. This module only
transfers the resulting counterexample to the sheet minimum and geometric
polyhedron definitions used in this project.
-/

namespace AntiDurer

open FlatDurer

theorem antiDurer_vertices_seventy :
    ∃ S : Finset E3, IsVertexSet S ∧ S.card = 70 ∧
      RationalVertices S ∧ 1 < K S := by
  obtain ⟨S, hcard, hrat, htri, _, _, hno⟩ :=
    Durer.Champions.Tet70ZeroDeg3.tet70_zerodeg3_counterexample
  refine ⟨S, ⟨htri.2.1, htri.1⟩, hcard, hrat, ?_⟩
  exact K_gt_one_of_demaine_noNet htri hno

theorem antiDurer_geometric_seventy :
    ∃ P : Polyhedron, 1 < P.K ∧ P.vertices.card ≤ 70 ∧
      RationalVertices P.vertices := by
  obtain ⟨S, hS, hcard, hrat, hK⟩ := antiDurer_vertices_seventy
  let P := Polyhedron.ofGenerators S hS.1
  refine ⟨P, ?_, ?_, ?_⟩
  · simpa only [P, Polyhedron.ofGenerators_K] using hK
  · exact (P.vertices_card_le_generators S rfl).trans_eq hcard
  · intro p hp j
    exact hrat p (P.vertices_subset_generators S rfl hp) j

theorem antiDurer_strict_geometric_seventy :
    ∃ P : Polyhedron, 1 < P.KStrict ∧ P.vertices.card ≤ 70 ∧
      RationalVertices P.vertices := by
  obtain ⟨P, hP, hcard, hrat⟩ := antiDurer_geometric_seventy
  exact ⟨P, hP.trans_le P.K_le_KStrict, hcard, hrat⟩

end AntiDurer
