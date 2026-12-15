module

public import AntiDurer.VerticalBlock
public import AntiDurer.Similarity

public section

/-!
# The obstruction survives the placements used to replicate the block
-/

namespace AntiDurer

open Classical FlatDurer FlatDurer.AllAxes
open AntiDurerEmbedding

/-- Mapping every corner maps every template triangle.  Injectivity is not needed
for this set identity. -/
theorem genCellFaces_image_fun (f : E3 → E3) (q : ℕ → E3) :
    (genCellFaces q).image (fun T => T.image f) = genCellFaces (fun j => f (q j)) := by
  ext T
  simp only [genCellFaces, Finset.mem_image, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨T', ⟨g, hg, rfl⟩, rfl⟩
    refine ⟨g, hg, ?_⟩
    simp [genCellFaceSet, Finset.image_insert]
  · rintro ⟨g, hg, rfl⟩
    refine ⟨genCellFaceSet q g, ⟨g, hg, rfl⟩, ?_⟩
    simp [genCellFaceSet, Finset.image_insert]

/-- A translated, rotated, uniformly scaled copy of a vertically squeezed cell
of the concrete block is still a local no-net obstruction. -/
theorem placed_vertical_cell_no_net (a : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (k : Fin 10) (φ : Finset E3 → E3 → E2) :
    ¬ IsNet (genCellFaces (fun j => placed a t (cellPoint (verticalCells k) j))) φ := by
  let o : E3 := placed a t (cenPt (verticalCells k).1.1 (verticalCells k).1.2)
  let L : E3 →ₗ[ℝ] E3 :=
    (t • rotateLinear a).comp ((squeezeLin e₃ t).comp (cellL (verticalCells k)))
  have hq : (fun j => placed a t (cellPoint (verticalCells k) j)) = cellPt o L := by
    funext j
    exact placed_cellPt a t _ _ j
  have hinj : ∀ i, i < 71 → ∀ j, j < 71 →
      cellPt o L i = cellPt o L j → i = j := by
    intro i hi j hj h
    rw [← hq] at h
    exact ax_cell_inj_proof (verticalCells k) (verticalCells_mem k) i hi j hj
      (placed_injective a ht0 h)
  have hgood : GoodCellMap L εA τA :=
    goodCellMap_scale_rotate _ a ht0 (verticalCells_good t ht0 ht1 k)
  rw [hq]
  exact no_net_good_cell L o hgood hinj φ

/-- The same no-net statement, expressed as a family of images of faces. -/
theorem placed_vertical_faces_no_net (a : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (k : Fin 10) (φ : Finset E3 → E3 → E2) :
    ¬ IsNet ((genCellFaces (cellPoint (verticalCells k))).image
      (fun T => T.image (placed a t))) φ := by
  rw [genCellFaces_image_fun]
  exact placed_vertical_cell_no_net a ht0 ht1 k φ

end AntiDurer
