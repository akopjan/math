module

public import AntiDurer.SubpatchCombinatorics

public section

/-!
# Rectangular subsets of the four-by-four coarse patch

A positive `w` by `h` rectangle contains `4*w*h` cells. Its coarse vertices
number `2*w*h+w+h+1`, and its coarse edge labels number `6*w*h+w+h`.
The protected rows therefore number at most `274*w*h+w+h+1`.
-/

namespace AntiDurer

open Classical

/-- All four triangular cells in each square of the selected rectangle. -/
@[expose] def rectangleCells (w h : Fin 5) : Finset PatchIndex :=
  Finset.univ.filter (fun k => k.1.val < w.val ∧ k.2.1.val < h.val)

@[simp] theorem mem_rectangleCells {w h : Fin 5} {k : PatchIndex} :
    k ∈ rectangleCells w h ↔ k.1.val < w.val ∧ k.2.1.val < h.val := by
  simp [rectangleCells]

set_option maxRecDepth 8192 in
theorem rectangleCells_card (w h : Fin 5) :
    (rectangleCells w h).card = 4 * w.val * h.val := by
  revert w h
  decide +kernel

theorem rectangleCells_nonempty (w h : Fin 5) (hw : 0 < w.val) (hh : 0 < h.val) :
    (rectangleCells w h).Nonempty := by
  apply Finset.card_pos.mp
  rw [rectangleCells_card]
  positivity

set_option maxRecDepth 8192 in
theorem rectangleCoarseLabels_card (w h : Fin 5) (hw : 0 < w.val) (hh : 0 < h.val) :
    (subpatchCoarseLabels (rectangleCells w h)).card =
      w.val * h.val + (w.val + 1) * (h.val + 1) := by
  revert w h
  decide +kernel

set_option maxRecDepth 8192 in
theorem rectangleEdgeLabels_card (w h : Fin 5) (hw : 0 < w.val) (hh : 0 < h.val) :
    (subpatchEdgeLabels (rectangleCells w h)).card =
      6 * w.val * h.val + w.val + h.val := by
  revert w h
  decide +kernel

theorem rectangleCoarsePoints_card (w h : Fin 5) (hw : 0 < w.val) (hh : 0 < h.val) :
    (subpatchCoarsePoints (rectangleCells w h)).card =
      2 * w.val * h.val + w.val + h.val + 1 := by
  rw [subpatchCoarsePoints, Finset.card_image_of_injective _ subpatchLabelPoint_injective,
    rectangleCoarseLabels_card w h hw hh]
  ring

theorem rectangleCells_rows_card_le (w h : Fin 5) (hw : 0 < w.val) (hh : 0 < h.val) :
    (subpatchRows (rectangleCells w h)).card ≤
      274 * w.val * h.val + w.val + h.val + 1 := by
  calc
    _ ≤ 68 * (rectangleCells w h).card + (subpatchCoarseLabels (rectangleCells w h)).card :=
      subpatchRows_card_le _
    _ = 274 * w.val * h.val + w.val + h.val + 1 := by
      rw [rectangleCells_card, rectangleCoarseLabels_card w h hw hh]
      ring

theorem rectangleCells_edges_card_le (w h : Fin 5) (hw : 0 < w.val) (hh : 0 < h.val) :
    (subpatchEdges (rectangleCells w h)).card ≤ 6 * w.val * h.val + w.val + h.val :=
  (subpatchEdges_card_le _).trans_eq (rectangleEdgeLabels_card w h hw hh)

theorem rectangle_1_3_budgets :
    (rectangleCells 1 3).card = 12 ∧
    (subpatchEdges (rectangleCells 1 3)).card ≤ 22 ∧
    (subpatchRows (rectangleCells 1 3)).card ≤ 827 := by
  exact ⟨rectangleCells_card 1 3, rectangleCells_edges_card_le 1 3 (by decide) (by decide),
    rectangleCells_rows_card_le 1 3 (by decide) (by decide)⟩

theorem rectangle_1_4_budgets :
    (rectangleCells 1 4).card = 16 ∧
    (subpatchEdges (rectangleCells 1 4)).card ≤ 29 ∧
    (subpatchRows (rectangleCells 1 4)).card ≤ 1102 := by
  exact ⟨rectangleCells_card 1 4, rectangleCells_edges_card_le 1 4 (by decide) (by decide),
    rectangleCells_rows_card_le 1 4 (by decide) (by decide)⟩

theorem rectangle_2_3_budgets :
    (rectangleCells 2 3).card = 24 ∧
    (subpatchEdges (rectangleCells 2 3)).card ≤ 41 ∧
    (subpatchRows (rectangleCells 2 3)).card ≤ 1650 := by
  exact ⟨rectangleCells_card 2 3, rectangleCells_edges_card_le 2 3 (by decide) (by decide),
    rectangleCells_rows_card_le 2 3 (by decide) (by decide)⟩

theorem rectangle_2_4_budgets :
    (rectangleCells 2 4).card = 32 ∧
    (subpatchEdges (rectangleCells 2 4)).card ≤ 54 ∧
    (subpatchRows (rectangleCells 2 4)).card ≤ 2199 := by
  exact ⟨rectangleCells_card 2 4, rectangleCells_edges_card_le 2 4 (by decide) (by decide),
    rectangleCells_rows_card_le 2 4 (by decide) (by decide)⟩

theorem rectangle_3_3_budgets :
    (rectangleCells 3 3).card = 36 ∧
    (subpatchEdges (rectangleCells 3 3)).card ≤ 60 ∧
    (subpatchRows (rectangleCells 3 3)).card ≤ 2473 := by
  exact ⟨rectangleCells_card 3 3, rectangleCells_edges_card_le 3 3 (by decide) (by decide),
    rectangleCells_rows_card_le 3 3 (by decide) (by decide)⟩

theorem rectangle_3_4_budgets :
    (rectangleCells 3 4).card = 48 ∧
    (subpatchEdges (rectangleCells 3 4)).card ≤ 79 ∧
    (subpatchRows (rectangleCells 3 4)).card ≤ 3296 := by
  exact ⟨rectangleCells_card 3 4, rectangleCells_edges_card_le 3 4 (by decide) (by decide),
    rectangleCells_rows_card_le 3 4 (by decide) (by decide)⟩

end AntiDurer
