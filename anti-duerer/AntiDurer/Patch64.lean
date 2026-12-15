module

public import AntiDurer.VerticalGeometry

public section

/-!
# A four-by-four patch of coarse squares

The patch has 64 triangular cells. Their coarse corners consist of 16
centres and 25 lattice points. The protected rows therefore number at most
4393. The coarse edge family has at most 104 members: 64 radial edges,
20 horizontal grid edges, and 20 vertical grid edges.
-/

namespace AntiDurer

open Classical FlatDurer FlatDurer.AllAxes

abbrev PatchIndex := Fin 4 × Fin 4 × Fin 4
abbrev PatchSquareIndex := Fin 4 × Fin 4
abbrev PatchLatticeIndex := Fin 5 × Fin 5

@[expose] def patchCoord {n : ℕ} (i : Fin n) : ℤ := (i.val : ℤ) - 2

theorem patchCoord_injective {n : ℕ} : Function.Injective (@patchCoord n) := by
  intro i j h
  apply Fin.ext
  simpa [patchCoord] using h

@[simp] theorem patchCoord_castSucc {n : ℕ} (i : Fin n) :
    patchCoord i.castSucc = patchCoord i := rfl

@[simp] theorem patchCoord_succ {n : ℕ} (i : Fin n) :
    patchCoord i.succ = patchCoord i + 1 := by
  dsimp [patchCoord]
  omega

/-- The 64 cells in the squares with lower-left coordinates in `[-2, 1]²`. -/
@[expose] def patchCell (z : PatchIndex) : CellIdx :=
  ((patchCoord z.1, patchCoord z.2.1), z.2.2.val)

theorem patchCell_indices (z : PatchIndex) :
    (-2 ≤ (patchCell z).1.1 ∧ (patchCell z).1.1 ≤ 1) ∧
    (-2 ≤ (patchCell z).1.2 ∧ (patchCell z).1.2 ≤ 1) ∧
    (patchCell z).2 < 4 := by
  have hi := z.1.isLt
  have hj := z.2.1.isLt
  have hk := z.2.2.isLt
  dsimp [patchCell, patchCoord]
  omega

theorem patchCell_mem (z : PatchIndex) : patchCell z ∈ cellIdx := by
  have h := patchCell_indices z
  have hN : (2 : ℤ) ≤ NN := by norm_num [NN]
  rw [prot_mem_cellIdx]
  omega

theorem patchCell_injective : Function.Injective patchCell := by
  intro z w h
  have hi := congrArg (fun x : CellIdx => x.1.1) h
  have hj := congrArg (fun x : CellIdx => x.1.2) h
  have hk := congrArg (fun x : CellIdx => x.2) h
  exact Prod.ext (patchCoord_injective hi)
    (Prod.ext (patchCoord_injective hj) (Fin.ext hk))

@[expose] noncomputable def patchCentre (q : PatchSquareIndex) : E3 :=
  cenPt (patchCoord q.1) (patchCoord q.2)

@[expose] noncomputable def patchLatticePoint (q : PatchLatticeIndex) : E3 :=
  latPt (patchCoord q.1) (patchCoord q.2)

theorem patchCentre_injective : Function.Injective patchCentre := by
  intro q r h
  obtain ⟨h1, h2⟩ := prot_cenPt_inj h
  exact Prod.ext (patchCoord_injective h1) (patchCoord_injective h2)

theorem patchLatticePoint_injective : Function.Injective patchLatticePoint := by
  intro q r h
  obtain ⟨h1, h2⟩ := prot_latPt_inj h
  exact Prod.ext (patchCoord_injective h1) (patchCoord_injective h2)

@[expose] noncomputable def patchCentres : Finset E3 := Finset.univ.image patchCentre
@[expose] noncomputable def patchLatticePoints : Finset E3 :=
  Finset.univ.image patchLatticePoint
@[expose] noncomputable def patchCoarsePoints : Finset E3 := patchCentres ∪ patchLatticePoints

theorem patchCentres_card : patchCentres.card = 16 := by
  rw [patchCentres, Finset.card_image_of_injective _ patchCentre_injective]
  norm_num

theorem patchLatticePoints_card : patchLatticePoints.card = 25 := by
  rw [patchLatticePoints, Finset.card_image_of_injective _ patchLatticePoint_injective]
  norm_num

theorem patchCentres_disjoint_lattice : Disjoint patchCentres patchLatticePoints := by
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨r, _, h⟩ := Finset.mem_image.mp hq
  exact prot_latPt_ne_cenPt _ _ _ _ h

theorem patchCoarsePoints_card : patchCoarsePoints.card = 41 := by
  rw [patchCoarsePoints, Finset.card_union_of_disjoint patchCentres_disjoint_lattice,
    patchCentres_card, patchLatticePoints_card]

theorem patchCentre_mem_coarse (q : PatchSquareIndex) : patchCentre q ∈ patchCoarsePoints :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩)

theorem patchLatticePoint_mem_coarse (q : PatchLatticeIndex) :
    patchLatticePoint q ∈ patchCoarsePoints :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩)

/-- Lattice indices for the four corners of a coarse square. -/
@[expose] def patchCorner (q : PatchSquareIndex) : Fin 4 → PatchLatticeIndex :=
  ![(q.1.castSucc, q.2.castSucc), (q.1.succ, q.2.castSucc),
    (q.1.succ, q.2.succ), (q.1.castSucc, q.2.succ)]

@[expose] def patchNext : Fin 4 → Fin 4 := ![1, 2, 3, 0]

theorem patch_cellPoint_zero (i j k : Fin 4) :
    cellPoint (patchCell (i, j, k)) 0 = patchCentre (i, j) := by
  simp [prot_cellPoint_zero, patchCell, patchCentre]

theorem patch_cellPoint_one (i j k : Fin 4) :
    cellPoint (patchCell (i, j, k)) 1 = patchLatticePoint (patchCorner (i, j) k) := by
  rw [prot_cellPoint_one]
  fin_cases k <;> simp [patchCell, patchLatticePoint, patchCorner, sqCorner]

theorem patch_cellPoint_two (i j k : Fin 4) :
    cellPoint (patchCell (i, j, k)) 2 =
      patchLatticePoint (patchCorner (i, j) (patchNext k)) := by
  rw [prot_cellPoint_two]
  fin_cases k <;> simp [patchCell, patchLatticePoint, patchCorner, patchNext, sqCorner]

theorem patch_corner_mem_coarse (z : PatchIndex) {r : ℕ} (hr : r < 3) :
    cellPoint (patchCell z) r ∈ patchCoarsePoints := by
  obtain ⟨i, j, k⟩ := z
  interval_cases r
  · rw [patch_cellPoint_zero]
    exact patchCentre_mem_coarse _
  · rw [patch_cellPoint_one]
    exact patchLatticePoint_mem_coarse _
  · rw [patch_cellPoint_two]
    exact patchLatticePoint_mem_coarse _

@[expose] noncomputable def patchInteriorRows : Finset E3 :=
  Finset.univ.biUnion (fun z : PatchIndex => (Finset.Ico 3 71).image (cellPoint (patchCell z)))

@[expose] noncomputable def patchRows : Finset E3 :=
  Finset.univ.biUnion (fun z : PatchIndex => (Finset.range 71).image (cellPoint (patchCell z)))

theorem mem_patchRows {p : E3} :
    p ∈ patchRows ↔ ∃ k : PatchIndex, ∃ r : ℕ, r < 71 ∧ cellPoint (patchCell k) r = p := by
  simp only [patchRows, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_range]

theorem cellPoint_mem_patchRows (z : PatchIndex) {t : ℕ} (ht : t < 71) :
    cellPoint (patchCell z) t ∈ patchRows := by
  simp only [patchRows, Finset.mem_biUnion]
  refine ⟨z, Finset.mem_univ _, ?_⟩
  exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩

set_option maxRecDepth 8192 in
theorem patchRows_subset_coarse_and_interior :
    patchRows ⊆ patchCoarsePoints ∪ patchInteriorRows := by
  rw [patchRows, Finset.biUnion_subset]
  intro z _
  rw [Finset.image_subset_iff]
  intro r hr
  by_cases hr3 : r < 3
  · exact Finset.mem_union_left _ (patch_corner_mem_coarse z hr3)
  · apply Finset.mem_union_right
    simp only [patchInteriorRows, Finset.mem_biUnion]
    exact ⟨z, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨r, Finset.mem_Ico.mpr ⟨by omega, Finset.mem_range.mp hr⟩, rfl⟩⟩

theorem patchInteriorRows_card_le : patchInteriorRows.card ≤ 4352 := by
  calc
    _ ≤ ∑ z : PatchIndex, ((Finset.Ico 3 71).image (cellPoint (patchCell z))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _z : PatchIndex, 68 := Finset.sum_le_sum fun z _ =>
      Finset.card_image_le.trans_eq (by norm_num)
    _ = 4352 := by norm_num [PatchIndex]

theorem patchRows_card_le : patchRows.card ≤ 4393 := by
  have hsub := Finset.card_le_card patchRows_subset_coarse_and_interior
  have hunion := Finset.card_union_le patchCoarsePoints patchInteriorRows
  have hcoarse := patchCoarsePoints_card
  have hinterior := patchInteriorRows_card_le
  omega

@[expose] noncomputable def patchRadialEdge (z : PatchIndex) : Finset E3 :=
  {patchCentre (z.1, z.2.1), patchLatticePoint (patchCorner (z.1, z.2.1) z.2.2)}

@[expose] noncomputable def patchHorizontalEdge (q : Fin 4 × Fin 5) : Finset E3 :=
  {patchLatticePoint (q.1.castSucc, q.2), patchLatticePoint (q.1.succ, q.2)}

@[expose] noncomputable def patchVerticalEdge (q : Fin 5 × Fin 4) : Finset E3 :=
  {patchLatticePoint (q.1, q.2.castSucc), patchLatticePoint (q.1, q.2.succ)}

/-- Radial edges and all horizontal and vertical edges of the coarse grid. -/
@[expose] noncomputable def patchEdges : Finset (Finset E3) :=
  Finset.univ.image patchRadialEdge ∪
    (Finset.univ.image patchHorizontalEdge ∪ Finset.univ.image patchVerticalEdge)

theorem patchEdges_card_le : patchEdges.card ≤ 104 := by
  have hr : (Finset.univ.image patchRadialEdge).card ≤ 64 :=
    Finset.card_image_le.trans_eq (by norm_num [PatchIndex])
  have hh : (Finset.univ.image patchHorizontalEdge).card ≤ 20 :=
    Finset.card_image_le.trans_eq (by norm_num)
  have hv : (Finset.univ.image patchVerticalEdge).card ≤ 20 :=
    Finset.card_image_le.trans_eq (by norm_num)
  have houter := Finset.card_union_le (Finset.univ.image patchRadialEdge)
    (Finset.univ.image patchHorizontalEdge ∪ Finset.univ.image patchVerticalEdge)
  have hinner := Finset.card_union_le (Finset.univ.image patchHorizontalEdge)
    (Finset.univ.image patchVerticalEdge)
  change patchEdges.card ≤ _ at houter
  omega

theorem patch_radial_edge_mem (z : PatchIndex) : patchRadialEdge z ∈ patchEdges :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩)

theorem patch_horizontal_edge_mem (q : Fin 4 × Fin 5) :
    patchHorizontalEdge q ∈ patchEdges :=
  Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩))

theorem patch_vertical_edge_mem (q : Fin 5 × Fin 4) :
    patchVerticalEdge q ∈ patchEdges :=
  Finset.mem_union_right _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩))

theorem patch_side_mem (i j k : Fin 4) :
    ({patchLatticePoint (patchCorner (i, j) k),
      patchLatticePoint (patchCorner (i, j) (patchNext k))} : Finset E3) ∈ patchEdges := by
  fin_cases k
  · simpa [patchCorner, patchNext, patchHorizontalEdge] using
      patch_horizontal_edge_mem (i, j.castSucc)
  · simpa [patchCorner, patchNext, patchVerticalEdge] using
      patch_vertical_edge_mem (i.succ, j)
  · simpa [patchCorner, patchNext, patchHorizontalEdge, Finset.pair_comm] using
      patch_horizontal_edge_mem (i, j.succ)
  · simpa [patchCorner, patchNext, patchVerticalEdge, Finset.pair_comm] using
      patch_vertical_edge_mem (i.castSucc, j)

/-- Every coarse corner pair of a cell is one of the 104 indexed edges. -/
theorem patch_corner_pair_mem_edges (z : PatchIndex) {r r' : ℕ}
    (hr : r < 3) (hr' : r' < 3) (hne : r ≠ r') :
    ({cellPoint (patchCell z) r, cellPoint (patchCell z) r'} : Finset E3) ∈ patchEdges := by
  obtain ⟨i, j, k⟩ := z
  interval_cases r <;> interval_cases r' <;> try omega
  · simpa only [patch_cellPoint_zero, patch_cellPoint_one, patchRadialEdge] using
      patch_radial_edge_mem (i, j, k)
  · simpa only [patch_cellPoint_zero, patch_cellPoint_two, patchRadialEdge] using
      patch_radial_edge_mem (i, j, patchNext k)
  · simpa [patch_cellPoint_zero, patch_cellPoint_one, patchRadialEdge, Finset.pair_comm] using
      patch_radial_edge_mem (i, j, k)
  · simpa only [patch_cellPoint_one, patch_cellPoint_two] using patch_side_mem i j k
  · simpa [patch_cellPoint_zero, patch_cellPoint_two, patchRadialEdge, Finset.pair_comm] using
      patch_radial_edge_mem (i, j, patchNext k)
  · simpa [patch_cellPoint_one, patch_cellPoint_two, Finset.pair_comm] using patch_side_mem i j k

end AntiDurer
