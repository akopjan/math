module

public import FlatDurer.AllAxes.Counting
public import FlatDurer.Certificate.RobustMain
public import FlatDurer.AllAxes.Proof_cell_overlap_of_forest_linear
public import FlatDurer.AllAxes.Proof_facesConnected_of_isConnected_gen
public import FlatDurer.AllAxes.Proof_exists_connected_development_of_adjacent

public section

/-!
# AllAxes: the general statements used by the every-axis proof

Each theorem below is a strengthened or generalized form of a statement of the fixed-axis proof.

* **Certificate** — `template_witness_robust`: same LRAT refutation, robust inequality clauses.
* **Analysis** — `cell_overlap_of_forest_linear`: the template placed by any good linear map.
* **Reduction** — `facesConnected_of_isConnected_gen` (any injective placement),
  `exists_connected_development_of_adjacent` (develop along a spanning tree of the face adjacency).
  The edge-counting lemma `exists_clean_cell` is PROVED here (`Counting.lean`); it also covers the
  fixed-axis `exists_connected_cell` (4 cells, 6 coarse edges, add one outside face or adapt).
* **Forest** — `rimForest_of_connected` is used unchanged.
-/

namespace FlatDurer
namespace AllAxes

/-- **Certificate (robust).**  Every rim-rooted forest has a robust edge or hub witness. -/
theorem template_witness_robust (par : ℕ → ℕ) (hpar : IsRimForest par) :
    (∃ x, tInterior x ∧ edgeScoreR δR par x < 0) ∨ hubWitnessR δR par := by
  apply cert_template_witness_robust <;> assumption

/-- **Analysis (robust, general placement).**  A development of a well placed cell, hinged along
all non-parent interior edges of a rim forest with a robust witness, overlaps. -/
theorem cell_overlap_of_forest_linear (L : E3 →ₗ[ℝ] E3) (o : E3) (hL : GoodCellMap L εA τA)
    (φ : Finset E3 → E3 → E2) (hdev : IsDevelopment (genCellFaces (cellPt o L)) φ)
    (par : ℕ → ℕ) (hpar : IsRimForest par)
    (hhinge : ∀ u v, tIntEdgeB u v = true → ¬ IsParentEdge par u v → HingedGen (cellPt o L) φ u v)
    (hwit : (∃ x, tInterior x ∧ edgeScoreR δR par x < 0) ∨ hubWitnessR δR par) :
    Overlaps (genCellFaces (cellPt o L)) φ := by
  apply cell_overlap_of_forest_linear_proof <;> assumption

/-- **Reduction (general placement).**  A connected development of a cell placed injectively is
hinged along a connecting set of template edges. -/
theorem facesConnected_of_isConnected_gen (q : ℕ → E3)
    (hq : ∀ i, i < 71 → ∀ j, j < 71 → q i = q j → i = j)
    (φ : Finset E3 → E3 → E2) (hcon : IsConnected (genCellFaces q) φ) :
    FacesConnectedBy (fun u v => HingedGen q φ u v) := by
  apply facesConnected_of_isConnected_gen_proof <;> assumption

/-- **Reduction (general).**  If the triangles of `F` are connected through shared edges, a
connected development exists (develop along a spanning tree of the adjacency graph). -/
theorem exists_connected_development_of_adjacent (F : Finset (Finset E3))
    (hF : ∀ T ∈ F, T.card = 3)
    (hadj : ∀ A ∈ F, ∀ B ∈ F,
      Relation.ReflTransGen (fun X Y => X ∈ F ∧ Y ∈ F ∧ ShareEdge X Y) A B) :
    ∃ φ, IsDevelopment F φ ∧ IsConnected F φ := by
  apply exists_connected_development_of_adjacent_proof <;> assumption

open Classical in
/-- **Reduction (edge counting, general).**  In a connected development of `F`, a family of `C`
disjoint cells, touching the rest only along fewer than `2C` coarse edges each contained in at most
two faces, contains a cell that is connected by itself (some face lies outside all cells). -/
theorem exists_clean_cell {F : Finset (Finset E3)} {φ : Finset E3 → E3 → E2}
    (hcon : IsConnected F φ) {C : ℕ} (cell : Fin C → Finset (Finset E3))
    (hsub : ∀ k, cell k ⊆ F) (hdisj : ∀ k l, k ≠ l → Disjoint (cell k) (cell l))
    (hout : ∃ T ∈ F, ∀ k, T ∉ cell k)
    (E : Finset (Finset E3)) (hcard : E.card < 2 * C)
    (hcross : ∀ k, ∀ A ∈ cell k, ∀ B ∈ F, B ∉ cell k → ∀ p q, p ≠ q → p ∈ A → q ∈ A →
      p ∈ B → q ∈ B → ({p, q} : Finset E3) ∈ E)
    (htwo : ∀ e ∈ E, (F.filter fun T => e ⊆ T).card ≤ 2) :
    ∃ k, IsConnected (cell k) φ :=
  exists_clean_cell_proof hcon cell hsub hdisj hout E hcard hcross htwo

end AllAxes
end FlatDurer
