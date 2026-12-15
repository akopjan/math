module

public import AntiDurer.Patch64

public section

/-!
# Two smaller rectangular subpatches

All cells retain their indices and coordinates in the sixty-four-cell patch.
The two-by-one rectangle has 8 cells, 8 coarse vertices, and 15 coarse edges.
The two-by-two rectangle has 16 cells, 13 coarse vertices, and 28 coarse edges.
Finite labels count the shared corners before they are mapped into space.
-/

namespace AntiDurer

open Classical FlatDurer FlatDurer.AllAxes

@[expose] def smallCells : Finset PatchIndex :=
  Finset.univ.filter (fun z => z.1.val < 2 ∧ z.2.1.val < 1)

@[expose] def mediumCells : Finset PatchIndex :=
  Finset.univ.filter (fun z => z.1.val < 2 ∧ z.2.1.val < 2)

theorem smallCells_card : smallCells.card = 8 := by decide +kernel
theorem mediumCells_card : mediumCells.card = 16 := by decide +kernel

theorem smallCells_nonempty : smallCells.Nonempty := by
  exact Finset.card_pos.mp (by rw [smallCells_card]; decide)

theorem mediumCells_nonempty : mediumCells.Nonempty := by
  exact Finset.card_pos.mp (by rw [mediumCells_card]; decide)

@[expose] noncomputable def subpatchRows (A : Finset PatchIndex) : Finset E3 :=
  A.biUnion (fun k => (Finset.range 71).image (cellPoint (patchCell k)))

theorem mem_subpatchRows {A : Finset PatchIndex} {p : E3} :
    p ∈ subpatchRows A ↔
      ∃ k ∈ A, ∃ r : ℕ, r < 71 ∧ cellPoint (patchCell k) r = p := by
  simp only [subpatchRows, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]

theorem cellPoint_mem_subpatchRows {A : Finset PatchIndex} {k : PatchIndex}
    (hk : k ∈ A) {r : ℕ} (hr : r < 71) :
    cellPoint (patchCell k) r ∈ subpatchRows A :=
  mem_subpatchRows.mpr ⟨k, hk, r, hr, rfl⟩

set_option maxRecDepth 8192 in
theorem subpatchRows_subset_patchRows (A : Finset PatchIndex) :
    subpatchRows A ⊆ patchRows := by
  intro p hp
  obtain ⟨k, _, r, hr, hp⟩ := mem_subpatchRows.mp hp
  exact mem_patchRows.mpr ⟨k, r, hr, hp⟩

theorem subpatch_face_subset_rows {A : Finset PatchIndex} {k : PatchIndex}
    (hk : k ∈ A) {T : Finset E3}
    (hT : T ∈ genCellFaces (cellPoint (patchCell k))) : T ⊆ subpatchRows A := by
  obtain ⟨f, hf, rfl⟩ := prot_mem_genCellFaces.mp hT
  intro p hp
  obtain ⟨r, hrf, rfl⟩ := prot_exists_row_of_mem hp
  exact cellPoint_mem_subpatchRows hk (prot_tmem_lt hf hrf)

theorem subpatchRows_nonempty {A : Finset PatchIndex} (hA : A.Nonempty) :
    (subpatchRows A).Nonempty := by
  obtain ⟨k, hk⟩ := hA
  exact ⟨cellPoint (patchCell k) 0, cellPoint_mem_subpatchRows hk (by decide)⟩

abbrev SubpatchVertexLabel := Sum PatchSquareIndex PatchLatticeIndex

@[expose] def subpatchCornerLabel (k : PatchIndex) : Fin 3 → SubpatchVertexLabel :=
  ![Sum.inl (k.1, k.2.1), Sum.inr (patchCorner (k.1, k.2.1) k.2.2),
    Sum.inr (patchCorner (k.1, k.2.1) (patchNext k.2.2))]

@[expose] def subpatchCoarseLabels (A : Finset PatchIndex) : Finset SubpatchVertexLabel :=
  A.biUnion (fun k => Finset.univ.image (subpatchCornerLabel k))

@[expose] def subpatchCellEdgeLabels (k : PatchIndex) : Finset (Finset SubpatchVertexLabel) :=
  {{subpatchCornerLabel k 0, subpatchCornerLabel k 1},
    {subpatchCornerLabel k 0, subpatchCornerLabel k 2},
    {subpatchCornerLabel k 1, subpatchCornerLabel k 2}}

@[expose] def subpatchEdgeLabels (A : Finset PatchIndex) : Finset (Finset SubpatchVertexLabel) :=
  A.biUnion subpatchCellEdgeLabels

@[expose] noncomputable def subpatchLabelPoint : SubpatchVertexLabel → E3 :=
  Sum.elim patchCentre patchLatticePoint

theorem subpatchLabelPoint_injective : Function.Injective subpatchLabelPoint := by
  intro x y h
  cases x with
  | inl q =>
    cases y with
    | inl r => exact congrArg Sum.inl (patchCentre_injective h)
    | inr r => exact False.elim (prot_latPt_ne_cenPt _ _ _ _ h.symm)
  | inr q =>
    cases y with
    | inl r => exact False.elim (prot_latPt_ne_cenPt _ _ _ _ h)
    | inr r => exact congrArg Sum.inr (patchLatticePoint_injective h)

theorem subpatchCornerLabel_point (k : PatchIndex) (r : Fin 3) :
    subpatchLabelPoint (subpatchCornerLabel k r) = cellPoint (patchCell k) r.val := by
  obtain ⟨i, j, k⟩ := k
  fin_cases r <;> simp [subpatchCornerLabel, subpatchLabelPoint,
    patch_cellPoint_zero, patch_cellPoint_one, patch_cellPoint_two]

@[expose] noncomputable def subpatchCoarsePoints (A : Finset PatchIndex) : Finset E3 :=
  (subpatchCoarseLabels A).image subpatchLabelPoint

@[expose] noncomputable def subpatchEdges (A : Finset PatchIndex) : Finset (Finset E3) :=
  (subpatchEdgeLabels A).image (fun edge => edge.image subpatchLabelPoint)

theorem subpatch_corner_mem_coarse {A : Finset PatchIndex} {k : PatchIndex}
    (hk : k ∈ A) {r : ℕ} (hr : r < 3) :
    cellPoint (patchCell k) r ∈ subpatchCoarsePoints A := by
  apply Finset.mem_image.mpr
  refine ⟨subpatchCornerLabel k ⟨r, hr⟩, ?_, subpatchCornerLabel_point _ _⟩
  exact Finset.mem_biUnion.mpr ⟨k, hk,
    Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_univ _, rfl⟩⟩

theorem subpatch_cell_edge_label_mem (k : PatchIndex) (i j : Fin 3) (hij : i ≠ j) :
    ({subpatchCornerLabel k i, subpatchCornerLabel k j} : Finset SubpatchVertexLabel)
      ∈ subpatchCellEdgeLabels k := by
  fin_cases i <;> fin_cases j <;>
    simp_all [subpatchCellEdgeLabels, Finset.pair_comm]
  all_goals exact Or.inl (Finset.pair_comm _ _)

theorem subpatch_corner_pair_mem_edges {A : Finset PatchIndex} {k : PatchIndex}
    (hk : k ∈ A) {r r' : ℕ} (hr : r < 3) (hr' : r' < 3) (hne : r ≠ r') :
    ({cellPoint (patchCell k) r, cellPoint (patchCell k) r'} : Finset E3)
      ∈ subpatchEdges A := by
  have hij : (⟨r, hr⟩ : Fin 3) ≠ ⟨r', hr'⟩ := fun h => hne (congrArg Fin.val h)
  apply Finset.mem_image.mpr
  refine ⟨{subpatchCornerLabel k ⟨r, hr⟩, subpatchCornerLabel k ⟨r', hr'⟩}, ?_, ?_⟩
  · exact Finset.mem_biUnion.mpr ⟨k, hk, subpatch_cell_edge_label_mem k _ _ hij⟩
  · simp only [Finset.image_insert, Finset.image_singleton, subpatchCornerLabel_point]

@[expose] noncomputable def subpatchInteriorRows (A : Finset PatchIndex) : Finset E3 :=
  A.biUnion (fun k => (Finset.Ico 3 71).image (cellPoint (patchCell k)))

theorem subpatchInteriorRows_card_le (A : Finset PatchIndex) :
    (subpatchInteriorRows A).card ≤ 68 * A.card := by
  calc
    _ ≤ ∑ k ∈ A, ((Finset.Ico 3 71).image (cellPoint (patchCell k))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ A, 68 := Finset.sum_le_sum fun k _ =>
      Finset.card_image_le.trans_eq (by norm_num)
    _ = 68 * A.card := by simp [Nat.mul_comm]

theorem subpatchRows_card_le (A : Finset PatchIndex) :
    (subpatchRows A).card ≤ 68 * A.card + (subpatchCoarseLabels A).card := by
  have hsub : subpatchRows A ⊆ subpatchCoarsePoints A ∪ subpatchInteriorRows A := by
    intro p hp
    obtain ⟨k, hk, r, hr, rfl⟩ := mem_subpatchRows.mp hp
    by_cases hr3 : r < 3
    · exact Finset.mem_union_left _ (subpatch_corner_mem_coarse hk hr3)
    · apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨k, hk,
        Finset.mem_image.mpr ⟨r, Finset.mem_Ico.mpr ⟨by omega, hr⟩, rfl⟩⟩
  have hcoarse : (subpatchCoarsePoints A).card ≤ (subpatchCoarseLabels A).card :=
    Finset.card_image_le
  have hrows := Finset.card_le_card hsub
  have hunion := Finset.card_union_le (subpatchCoarsePoints A) (subpatchInteriorRows A)
  have hinterior := subpatchInteriorRows_card_le A
  omega

theorem subpatchEdges_card_le (A : Finset PatchIndex) :
    (subpatchEdges A).card ≤ (subpatchEdgeLabels A).card := Finset.card_image_le

set_option maxRecDepth 8192 in
theorem smallCells_coarseLabels_card : (subpatchCoarseLabels smallCells).card = 8 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem mediumCells_coarseLabels_card : (subpatchCoarseLabels mediumCells).card = 13 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem smallCells_edgeLabels_card : (subpatchEdgeLabels smallCells).card = 15 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem mediumCells_edgeLabels_card : (subpatchEdgeLabels mediumCells).card = 28 := by
  decide +kernel

theorem smallCells_coarsePoints_card : (subpatchCoarsePoints smallCells).card = 8 := by
  rw [subpatchCoarsePoints, Finset.card_image_of_injective _ subpatchLabelPoint_injective]
  exact smallCells_coarseLabels_card

theorem mediumCells_coarsePoints_card : (subpatchCoarsePoints mediumCells).card = 13 := by
  rw [subpatchCoarsePoints, Finset.card_image_of_injective _ subpatchLabelPoint_injective]
  exact mediumCells_coarseLabels_card

theorem smallCells_rows_card_le : (subpatchRows smallCells).card ≤ 552 := by
  have h := subpatchRows_card_le smallCells
  rw [smallCells_card, smallCells_coarseLabels_card] at h
  exact h

theorem mediumCells_rows_card_le : (subpatchRows mediumCells).card ≤ 1101 := by
  have h := subpatchRows_card_le mediumCells
  rw [mediumCells_card, mediumCells_coarseLabels_card] at h
  exact h

theorem smallCells_edges_card_le : (subpatchEdges smallCells).card ≤ 15 := by
  exact (subpatchEdges_card_le smallCells).trans_eq smallCells_edgeLabels_card

theorem mediumCells_edges_card_le : (subpatchEdges mediumCells).card ≤ 28 := by
  exact (subpatchEdges_card_le mediumCells).trans_eq mediumCells_edgeLabels_card

end AntiDurer
