module

public import FlatDurer.Reduction.Cells
public import FlatDurer.Reduction.Simplex
public import FlatDurer.Reduction.Points
public import FlatDurer.Geometry
public import FlatDurer.Forest.Main
public import FlatDurer.Certificate.Main
public import FlatDurer.Analysis.Main
public import FlatDurer.Geometry.Counts

public section

/-!
# Final assembly

The main theorems from the proved parts: Geometry (`geom_*`), Forest
(`forest_rimForest_of_connected`), Reduction (`red_*`), Certificate (`template_witness`) and
Analysis (`cell_overlap_of_forest`).
-/

namespace FlatDurer
namespace Final
open Reduction

theorem hingedCellEdge_symm' {k : ℕ} {s : ℝ} {φ : Finset E3 → E3 → E2} {u v : ℕ}
    (h : HingedCellEdge k s φ v u) : HingedCellEdge k s φ u v :=
  fun f hf g hg hfg hu hv hu' hv' => h f hf g hg hfg hv hu hv' hu'

/-- A connected development of a cell overlaps, for every `0 < s ≤ 2⁻³²⁷⁶⁸`. -/
theorem cell_overlaps' {k : ℕ} (hk : k < 4) {s : ℝ} (hs0 : 0 < s) (hs : s ≤ (1 / 2 : ℝ) ^ 32768)
    (φ : Finset E3 → E3 → E2) (hdev : IsDevelopment (cellFaces k s) φ)
    (hcon : IsConnected (cellFaces k s) φ) : Overlaps (cellFaces k s) φ := by
  obtain ⟨par, hpar, hcut⟩ :=
    forest_rimForest_of_connected _ (red_facesConnected_of_isConnected k hk hs0 φ hcon)
  refine ana_cell_overlap_of_forest k hk hs0 hs φ hdev par hpar ?_ (cert_template_witness par hpar)
  intro u v huv hnp
  rcases hcut u v huv hnp with h | h
  · exact h
  · exact hingedCellEdge_symm' h

theorem cell_hasNoNet' {k : ℕ} (hk : k < 4) {s : ℝ} (hs0 : 0 < s) (hs : s ≤ (1 / 2 : ℝ) ^ 32768) :
    HasNoNet (cellFaces k s) :=
  ⟨red_exists_connected_development_cell hs0 k hk, fun φ ⟨hdev, hcon, hno⟩ =>
    hno (cell_overlaps' hk hs0 hs φ hdev hcon)⟩

theorem allFaces_hasNoNet' {s : ℝ} (hs0 : 0 < s) (hs : s ≤ (1 / 2 : ℝ) ^ 32768) :
    HasNoNet (allFaces s) := by
  refine ⟨red_exists_connected_development_all hs0, fun φ ⟨hdev, hcon, hno⟩ => ?_⟩
  obtain ⟨k, hk, hck⟩ := red_exists_connected_cell hs0 φ hcon
  have hsub : ∀ T ∈ cellFaces k s, T ∈ allFaces s := fun T hT => cell_subset_all hk hT
  obtain ⟨T, hT, T', hT', hne, hI⟩ :=
    cell_overlaps' hk hs0 hs φ (fun T hT => hdev T (hsub T hT)) hck
  exact hno ⟨T, hsub T hT, T', hsub T' hT', hne, hI⟩

theorem squeezed_one' : squeezed solid e₃ 1 = solid := by
  have : squeeze e₃ 1 = id := funext fun x => by simp [squeeze]
  simp [squeezed, this]

/-- **Fixed-axis flat Dürer** (statement of `Challenge.lean`). -/
theorem final_fixedAxisClosed :
    ∃ S : Finset E3, S.card = 276 ∧ (∀ p ∈ S, ∀ i, ∃ q : ℚ, p i = (q : ℝ)) ∧
      IsTriangulatedPolytope S ∧
      ∀ s : ℝ, 0 < s → s ≤ (1 / 2 : ℝ) ^ 32768 →
        IsTriangulatedPolytope (squeezed S e₃ s) ∧ (faces (squeezed S e₃ s)).card = 548 ∧
          HasNoNet (faces (squeezed S e₃ s)) := by
  refine ⟨solid, red_solid_card, red_solid_rational, ?_, fun s hs0 hs =>
    ⟨geom_squeezed_isTriangulatedPolytope hs0, geom_faces_squeezed_card hs0, ?_⟩⟩
  · have := geom_squeezed_isTriangulatedPolytope (s := 1) one_pos
    rwa [squeezed_one'] at this
  · rw [geom_faces_squeezed hs0]
    exact allFaces_hasNoNet' hs0 hs

/-- **Nearly flat convex caps need not unfold** (statement of `Challenge.lean`). -/
theorem final_arbitrarilyFlatOpenCap :
    ∀ δ : ℝ, 0 < δ → ∃ (S : Finset E3) (n : E3) (c : ℝ),
      IsTriangulatedPolytope S ∧ ‖n‖ = 1 ∧ IsCap S n c ∧ TiltLT S n c δ ∧
        (S.filter fun p => c ≤ inner ℝ n p).card = 71 ∧ (capFaces S n c).card = 137 ∧
        HasNoNet (capFaces S n c) := by
  intro δ hδ
  have hs0 : 0 < min δ ((1 / 2 : ℝ) ^ 32768) := lt_min hδ (by positivity)
  have hsδ : min δ ((1 / 2 : ℝ) ^ 32768) ≤ δ := min_le_left _ _
  have hs : min δ ((1 / 2 : ℝ) ^ 32768) ≤ (1 / 2 : ℝ) ^ 32768 := min_le_right _ _
  have hs1 : min δ ((1 / 2 : ℝ) ^ 32768) ≤ 1 :=
    hs.trans (pow_le_one₀ (by norm_num) (by norm_num))
  refine ⟨squeezed solid e₃ (min δ ((1 / 2 : ℝ) ^ 32768)), capAxis, 0,
    geom_squeezed_isTriangulatedPolytope hs0, geom_norm_capAxis, geom_squeezed_isCap hs0,
    geom_squeezed_tilt hs0 hs1 hsδ, geom_cap_vertices_card hs0, geom_capFaces_card hs0, ?_⟩
  rw [geom_capFaces_squeezed hs0]
  exact cell_hasNoNet' (by norm_num) hs0 hs

/-- **Sanity check** (statement of `Challenge.lean`). -/
theorem final_exists_polytope_with_net :
    ∃ S : Finset E3, IsTriangulatedPolytope S ∧ ∃ φ, IsNet (faces S) φ :=
  red_exists_polytope_with_net

end Final
end FlatDurer
