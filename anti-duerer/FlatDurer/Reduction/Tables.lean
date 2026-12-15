module

public import FlatDurer.Reduction.Orders

public section

/-!
# Combinatorial checks of the tables used by the reduction

All facts are Boolean tests evaluated in the kernel (`decide +kernel`); each test is kept small.

* `templateFaces_good`, `solidFaces_good`: corners are existing rows, the first two different.
* `tfOrder_ok`: `tfOrder` rearranges `templateFaces` so that every face shares an edge with an
  earlier one.
* `cellIndex_ok`: each `cellIndex k` (`k < 4`) is injective on the template rows `< 71`, with values
  `< 276`; `cellIndex_cross`: different cells share only rim rows, placed at the corners
  `0, 1, 2, 71` of the tetrahedron.
* `templateFaces_interior`, `templateFaces_distinct`, `templateEdge_le_two`: every template face has
  an interior corner, different template faces have different corner sets, and at most two
  template faces contain an edge of a template face.
* `tetraEdge_faces`: two different solid faces containing the same two corners of the tetrahedron
  form one of the six pairs of `interList`.
-/

namespace FlatDurer
namespace Reduction

theorem templateFaces_good : templateFaces.all (goodTri 71) = true := by decide +kernel

theorem solidFaces_good : solidFaces.all (goodTri 276) = true := by decide +kernel

theorem tfOrder_ok :
    templateFaces.all (fun f => tfOrder.contains f) = true ∧
    tfOrder.all (fun f => templateFaces.contains f) = true ∧ tfOrder ≠ [] ∧
    growOK adjB (tfOrder.take 1) (tfOrder.drop 1) = true := by decide +kernel

theorem cellIndex_ok :
    ((List.range 4).all fun k => (List.range 71).all fun u => decide (cellIndex k u < 276) &&
      (List.range 71).all fun v => u == v || cellIndex k u != cellIndex k v) = true := by
  decide +kernel

theorem cellIndex_cross :
    ((List.range 4).all fun k => (List.range 4).all fun k' => k == k' ||
      (List.range 71).all fun u => (List.range 71).all fun u' =>
        cellIndex k u != cellIndex k' u' ||
          (decide (u < 3) && tetraCorners.contains (cellIndex k u))) = true := by
  decide +kernel

theorem templateFaces_interior :
    templateFaces.all (fun f => decide (3 ≤ f.1) || decide (3 ≤ f.2.1) || decide (3 ≤ f.2.2)) =
      true := by decide +kernel

theorem templateFaces_distinct :
    (templateFaces.all fun b => templateFaces.all fun b' =>
      b == b' || !(tmemB b.1 b' && tmemB b.2.1 b' && tmemB b.2.2 b')) = true := by decide +kernel

/-- Each edge of the template face `a` lies in at most two template faces. -/
@[expose] def edgeLeTwo (a : ℕ × ℕ × ℕ) : Bool :=
  [(a.1, a.2.1), (a.2.1, a.2.2), (a.2.2, a.1)].all fun e =>
    decide ((templateFaces.filter fun g => tmemB e.1 g && tmemB e.2 g).length ≤ 2)

theorem templateEdge_le_two_0 : (templateFaces.take 70).all edgeLeTwo = true := by decide +kernel

theorem templateEdge_le_two_1 : (templateFaces.drop 70).all edgeLeTwo = true := by decide +kernel

theorem templateEdge_le_two : templateFaces.all edgeLeTwo = true := by
  rw [← List.take_append_drop 70 templateFaces, List.all_append, templateEdge_le_two_0,
    templateEdge_le_two_1]
  rfl

theorem tetraEdge_faces :
    (tetraCorners.all fun i => tetraCorners.all fun j => i == j ||
      (let L := solidFaces.filter fun f => tmemB i f && tmemB j f
       L.all fun f => L.all fun g =>
         f == g || interList.contains (f, g) || interList.contains (g, f))) = true := by
  decide +kernel

end Reduction
end FlatDurer
