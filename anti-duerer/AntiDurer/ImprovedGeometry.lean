module

public import AntiDurer.CellInterior
public import AntiDurer.ExteriorFacet
public import AntiDurer.FiniteBlockCard

public section

/-! # The reduced replicated generating set -/

namespace AntiDurer

open Classical FlatDurer FlatDurer.AllAxes AntiDurerEmbedding

theorem protectedBlock_has_interior : IsPolyhedron protectedBlock := by
  let k : Fin 10 := 0
  let L : E3 →ₗ[ℝ] E3 := cellL (verticalCells k)
  have hcomp : Function.Injective ((squeezeLin e₃ 1).comp L) :=
    goodCellMap_injective (verticalCells_good 1 (by norm_num) (by norm_num) k)
  have hL : Function.Injective L := by
    intro x y hxy
    apply hcomp
    exact congrArg (squeezeLin e₃ 1) hxy
  apply interior_nonempty_of_four_cell_points protectedBlock
    (cenPt (verticalCells k).1.1 (verticalCells k).1.2) L
    (LinearMap.surjective_of_injective hL)
  intro r hr
  exact cellPoint_mem_protectedBlock k (by omega)

/-- All protected copies and a single auxiliary point in the first copy. -/
@[expose] noncomputable def reducedCopies {m : ℕ} (i₀ : Fin m) (t : ℝ) : Finset E3 :=
  insert (placed (i₀.val : ℝ) t apexN) (copies m protectedBlock t)

theorem reducedCopies_card {m : ℕ} (i₀ : Fin m) (t : ℝ) :
    (reducedCopies i₀ t).card ≤ 690 * m + 1 := by
  have hcopies := (copies_card_le m protectedBlock t).trans
    (Nat.mul_le_mul_right m protectedBlock_card_le)
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hcopies 1)

theorem reducedCopies_subset {m : ℕ} (i₀ : Fin m) (t : ℝ) :
    reducedCopies i₀ t ⊆ copies m finiteBlock t := by
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _,
      Finset.mem_image_of_mem _
        (lowerPoints_subset_finiteBlock (by simp [lowerPoints]))⟩
  · exact copies_mono m t protectedBlock_subset_finiteBlock hp

theorem reducedCopies_has_interior {m : ℕ} (i₀ : Fin m) {t : ℝ} (ht : 0 < t) :
    IsPolyhedron (reducedCopies i₀ t) := by
  obtain ⟨x, hx⟩ := copies_has_interior i₀ protectedBlock ht protectedBlock_has_interior
  refine ⟨x, interior_mono (convexHull_mono ?_) hx⟩
  exact Finset.subset_insert _ _

theorem reducedCopies_faces {m : ℕ} (i₀ : Fin m) {t : ℝ}
    (hfaces : ∀ i : Fin m, ∀ F ∈ verticalFaces,
      IsFace (copies m axSolid t) (F.image (placed (i.val : ℝ) t))) :
    ∀ i : Fin m, ∀ F ∈ verticalFaces,
      IsFace (reducedCopies i₀ t) (F.image (placed (i.val : ℝ) t)) := by
  intro i F hF
  apply isFace_restrict (hfaces i F hF)
    ((reducedCopies_subset i₀ t).trans (copies_mono m t finiteBlock_subset_axSolid))
  intro p hp
  apply Finset.mem_insert_of_mem
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
    Finset.image_mono _ (verticalFaces_subset_protectedBlock F hF) hp⟩

theorem reducedCopies_exterior_facet {m : ℕ} (i₀ : Fin m) {t : ℝ} (ht : 0 < t) :
    ∃ T ∈ facets (reducedCopies i₀ t),
      ∀ i : Fin m × Fin 10, T ∉ replicatedCell t i := by
  apply copies_subset_exterior_facet i₀ ht (reducedCopies i₀ t)
    (reducedCopies_subset i₀ t) (Finset.mem_insert_self _ _)
  let q := cellPoint (verticalCells (0 : Fin 10)) 0
  refine ⟨placed (i₀.val : ℝ) t q, ?_, ?_⟩
  · apply Finset.mem_insert_of_mem
    exact Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _,
      Finset.mem_image_of_mem _ (cellPoint_mem_protectedBlock 0 (by norm_num))⟩
  · rw [placed_coord_one]
    exact mul_le_mul_of_nonneg_left (vertical_point_coord_one_le 0 (by norm_num)) ht.le


end AntiDurer
