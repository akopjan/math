module

public import AntiDurer.FiniteBlock

public section

/-!
# Counting shared corners of the finite protected block

The ten cells have four distinct centre points and six distinct lattice
points as coarse corners. Separating these ten points from the 68 interior
rows of each cell improves the cardinal bound from 715 to 695.
-/

namespace AntiDurer

open Classical FlatDurer FlatDurer.AllAxes

/-- The ten distinct coarse corners of the protected region. -/
@[expose] noncomputable def finiteBlockCoarsePoints : List E3 :=
  [cenPt 0 0, cenPt (-1) 0, cenPt (-1) (-1), cenPt 0 (-1),
   latPt 0 0, latPt 1 0, latPt 1 1, latPt 0 1, latPt (-1) 0, latPt 0 (-1)]

theorem finiteBlockCoarsePoints_card : finiteBlockCoarsePoints.toFinset.card = 10 := by
  have hlat (a b c d : ℤ) : latPt a b = latPt c d ↔ a = c ∧ b = d := by
    exact ⟨prot_latPt_inj, fun h => by rw [h.1, h.2]⟩
  have hcen (a b c d : ℤ) : cenPt a b = cenPt c d ↔ a = c ∧ b = d := by
    exact ⟨prot_cenPt_inj, fun h => by rw [h.1, h.2]⟩
  have hcl (a b c d : ℤ) : cenPt a b ≠ latPt c d :=
    (prot_latPt_ne_cenPt c d a b).symm
  have hnodup : finiteBlockCoarsePoints.Nodup := by
    simp [finiteBlockCoarsePoints, hlat, hcen, hcl]
  exact (List.toFinset_card_of_nodup hnodup).trans rfl

theorem finiteBlock_corner_mem (k : Fin 10) {t : ℕ} (ht : t < 3) :
    cellPoint (verticalCells k) t ∈ finiteBlockCoarsePoints.toFinset := by
  interval_cases t <;> fin_cases k <;>
    norm_num [finiteBlockCoarsePoints, verticalCells, prot_regionCells,
      prot_cellPoint_zero, prot_cellPoint_one, prot_cellPoint_two, sqCorner]

/-- The noncorner rows of the ten cells. -/
@[expose] noncomputable def finiteBlockInteriorPoints : Finset E3 :=
  Finset.univ.biUnion (fun k : Fin 10 =>
    (Finset.Ico 3 71).image (cellPoint (verticalCells k)))

theorem finiteBlockInteriorPoints_card : finiteBlockInteriorPoints.card ≤ 680 := by
  calc
    _ ≤ ∑ k : Fin 10, ((Finset.Ico 3 71).image (cellPoint (verticalCells k))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin 10, 68 := Finset.sum_le_sum fun k _ =>
      Finset.card_image_le.trans_eq (by norm_num)
    _ = 680 := by norm_num

/-- The protected rows without the five lower points. -/
@[expose] noncomputable def protectedBlock : Finset E3 :=
  Finset.univ.biUnion (fun k : Fin 10 =>
    (Finset.range 71).image (cellPoint (verticalCells k)))

theorem protectedBlock_subset_coarse_and_interior :
    protectedBlock ⊆ finiteBlockCoarsePoints.toFinset ∪ finiteBlockInteriorPoints := by
  intro p hp
  obtain ⟨k, _, hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
  by_cases ht3 : t < 3
  · exact Finset.mem_union_left _ (finiteBlock_corner_mem k ht3)
  · apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨t, Finset.mem_Ico.mpr ⟨by omega, Finset.mem_range.mp ht⟩, rfl⟩⟩

/-- The protected rows comprise at most 680 interior rows and ten corners. -/
theorem protectedBlock_card_le : protectedBlock.card ≤ 690 := by
  have hsub := Finset.card_le_card protectedBlock_subset_coarse_and_interior
  have hunion := Finset.card_union_le finiteBlockCoarsePoints.toFinset
    finiteBlockInteriorPoints
  have hcoarse := finiteBlockCoarsePoints_card
  have hinterior := finiteBlockInteriorPoints_card
  omega

theorem protectedBlock_subset_finiteBlock : protectedBlock ⊆ finiteBlock :=
  Finset.subset_union_right

theorem cellPoint_mem_protectedBlock (k : Fin 10) {t : ℕ} (ht : t < 71) :
    cellPoint (verticalCells k) t ∈ protectedBlock :=
  Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
    Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩⟩

theorem vertical_face_subset_protectedBlock (k : Fin 10) {T : Finset E3}
    (hT : T ∈ genCellFaces (cellPoint (verticalCells k))) : T ⊆ protectedBlock := by
  obtain ⟨f, hf, rfl⟩ := prot_mem_genCellFaces.mp hT
  intro p hp
  obtain ⟨t, ht, rfl⟩ := prot_exists_row_of_mem hp
  exact cellPoint_mem_protectedBlock k (prot_tmem_lt hf ht)

theorem verticalFaces_subset_protectedBlock : ∀ T ∈ verticalFaces, T ⊆ protectedBlock := by
  intro T hT
  obtain ⟨k, hk⟩ := mem_verticalFaces.mp hT
  exact vertical_face_subset_protectedBlock k hk

theorem finiteBlock_subset_coarse_and_interior :
    finiteBlock ⊆ lowerPoints.toFinset ∪
      (finiteBlockCoarsePoints.toFinset ∪ finiteBlockInteriorPoints) := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · exact Finset.mem_union_left _ hp
  · exact Finset.mem_union_right _ (protectedBlock_subset_coarse_and_interior hp)

/-- A protected block with just the north apex among the lower points. -/
@[expose] noncomputable def slimBlock : Finset E3 := insert apexN protectedBlock

theorem slimBlock_card_le : slimBlock.card ≤ 691 := by
  have hinsert : slimBlock.card ≤ protectedBlock.card + 1 := Finset.card_insert_le _ _
  have hrows := protectedBlock_card_le
  omega

theorem slimBlock_subset_finiteBlock : slimBlock ⊆ finiteBlock := by
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hp
  · apply lowerPoints_subset_finiteBlock
    simp [lowerPoints]
  · exact protectedBlock_subset_finiteBlock hp

theorem cellPoint_mem_slimBlock (k : Fin 10) {t : ℕ} (ht : t < 71) :
    cellPoint (verticalCells k) t ∈ slimBlock :=
  Finset.mem_insert.mpr (Or.inr (cellPoint_mem_protectedBlock k ht))

theorem vertical_face_subset_slimBlock (k : Fin 10) {T : Finset E3}
    (hT : T ∈ genCellFaces (cellPoint (verticalCells k))) : T ⊆ slimBlock := by
  intro p hp
  exact Finset.mem_insert.mpr (Or.inr (vertical_face_subset_protectedBlock k hT hp))

theorem verticalFaces_subset_slimBlock : ∀ T ∈ verticalFaces, T ⊆ slimBlock := by
  intro T hT p hp
  exact Finset.mem_insert.mpr (Or.inr (verticalFaces_subset_protectedBlock T hT hp))

/-- Shared corners give a smaller cardinal bound for the finite base. -/
theorem finiteBlock_card_695 : finiteBlock.card ≤ 695 := by
  have hlow : lowerPoints.toFinset.card ≤ 5 :=
    (List.toFinset_card_le lowerPoints).trans_eq rfl
  have hcoarse := finiteBlockCoarsePoints_card
  have hinterior := finiteBlockInteriorPoints_card
  have hsub := Finset.card_le_card finiteBlock_subset_coarse_and_interior
  have houter := Finset.card_union_le lowerPoints.toFinset
    (finiteBlockCoarsePoints.toFinset ∪ finiteBlockInteriorPoints)
  have hinner := Finset.card_union_le finiteBlockCoarsePoints.toFinset
    finiteBlockInteriorPoints
  omega

end AntiDurer
