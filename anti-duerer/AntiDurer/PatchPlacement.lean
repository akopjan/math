module

public import AntiDurer.PatchGeometry
public import AntiDurer.PlacedBlock
public import AntiDurer.ReplicatedGeometry

public section

set_option maxRecDepth 8192

/-! # Placing and replicating the sixty-four-cell patch -/

namespace AntiDurer

open Classical FlatDurer FlatDurer.AllAxes AntiDurerEmbedding

theorem placed_patch_rows_injective (a : ℝ) {t : ℝ} (ht : 0 < t) (k : PatchIndex) :
    ∀ i, i < 71 → ∀ j, j < 71 →
      placed a t (cellPoint (patchCell k) i) =
        placed a t (cellPoint (patchCell k) j) → i = j := by
  intro i hi j hj h
  exact PtInj.cellPoint_injOn (patchCell_mem k) hi hj
    (placed_injective a ht h)

theorem placed_patch_triangle_isFacet
    (S : Finset E3) (hS : IsPolyhedron S) (a : ℝ) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (k : PatchIndex)
    {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces)
    (hface : IsFace S
      ((genCellFaceSet (cellPoint (patchCell k)) f).image (placed a t))) :
    IsFacet S ((genCellFaceSet (cellPoint (patchCell k)) f).image (placed a t)) := by
  let o : E3 := placed a t (cenPt (patchCell k).1.1 (patchCell k).1.2)
  let L : E3 →ₗ[ℝ] E3 :=
    (t • rotateLinear a).comp ((squeezeLin e₃ t).comp (cellL (patchCell k)))
  have hrow (j : ℕ) : placed a t (cellPoint (patchCell k) j) = cellPt o L j :=
    placed_cellPt a t _ _ j
  have hset : (genCellFaceSet (cellPoint (patchCell k)) f).image (placed a t) =
      genCellFaceSet (cellPt o L) f := by
    simp only [genCellFaceSet, Finset.image_insert, Finset.image_singleton, hrow]
  rw [hset] at hface ⊢
  have hgood : GoodCellMap L εA τA :=
    goodCellMap_scale_rotate _ a ht0 (patchCells_good t ht0 ht1 k)
  exact template_isFacet_of_goodCellMap S hS o L hgood hf hface

theorem placed_patch_faces_are_facets
    (S : Finset E3) (hS : IsPolyhedron S) (a : ℝ) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (k : PatchIndex)
    (hfaces : ∀ T ∈ ((genCellFaces (cellPoint (patchCell k))).image
      (fun T => T.image (placed a t))), IsFace S T) :
    ∀ T ∈ ((genCellFaces (cellPoint (patchCell k))).image
      (fun T => T.image (placed a t))), IsFacet S T := by
  intro T hT
  have hface := hfaces T hT
  obtain ⟨T0, hT0, rfl⟩ := Finset.mem_image.mp hT
  obtain ⟨f, hf, rfl⟩ := prot_mem_genCellFaces.mp hT0
  exact placed_patch_triangle_isFacet S hS a ht0 ht1 k hf hface

/-- Every shared pair between a placed cell and an outside facet comes from
one of the one hundred and four coarse interfaces of its block. -/
theorem placed_patch_cross_pair_edge
    (S : Finset E3) (a : ℝ) {t : ℝ} (ht0 : 0 < t) (k : PatchIndex)
    (hfacets : ∀ T ∈ ((genCellFaces (cellPoint (patchCell k))).image
      (fun T => T.image (placed a t))), IsFacet S T)
    {A B : Finset E3}
    (hA : A ∈ ((genCellFaces (cellPoint (patchCell k))).image
      (fun T => T.image (placed a t))))
    (hB : IsFacet S B)
    (hBnot : B ∉ ((genCellFaces (cellPoint (patchCell k))).image
      (fun T => T.image (placed a t))))
    {p q : E3} (hpq : p ≠ q) (hpA : p ∈ A) (hqA : q ∈ A)
    (hpB : p ∈ B) (hqB : q ∈ B) :
    ({p, q} : Finset E3) ∈ patchEdges.image (fun e => e.image (placed a t)) := by
  let qrow : ℕ → E3 := fun j => placed a t (cellPoint (patchCell k) j)
  have hcell : ((genCellFaces (cellPoint (patchCell k))).image
      (fun T => T.image (placed a t))) = genCellFaces qrow :=
    genCellFaces_image_fun _ _
  rw [hcell] at hfacets hA hBnot
  obtain ⟨r, s, hr, hs, hne, hp, hq⟩ := template_cross_pair_corners S qrow
    (placed_patch_rows_injective a ht0 k) hfacets hA hB hBnot hpq hpA hqA hpB hqB
  have he : ({cellPoint (patchCell k) r, cellPoint (patchCell k) s} : Finset E3) ∈
      patchEdges := patch_corner_pair_mem_edges k hr hs hne
  refine Finset.mem_image.mpr ⟨_, he, ?_⟩
  simp only [Finset.image_insert, Finset.image_singleton]
  change ({qrow r, qrow s} : Finset E3) = {p, q}
  rw [hp, hq]

theorem placed_patch_cell_no_net (a : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (k : PatchIndex) (φ : Finset E3 → E3 → E2) :
    ¬ IsNet (genCellFaces (fun j => placed a t (cellPoint (patchCell k) j))) φ := by
  let o : E3 := placed a t (cenPt (patchCell k).1.1 (patchCell k).1.2)
  let L : E3 →ₗ[ℝ] E3 :=
    (t • rotateLinear a).comp ((squeezeLin e₃ t).comp (cellL (patchCell k)))
  have hq : (fun j => placed a t (cellPoint (patchCell k) j)) = cellPt o L := by
    funext j
    exact placed_cellPt a t _ _ j
  have hinj : ∀ i, i < 71 → ∀ j, j < 71 →
      cellPt o L i = cellPt o L j → i = j := by
    intro i hi j hj h
    rw [← hq] at h
    exact ax_cell_inj_proof (patchCell k) (patchCell_mem k) i hi j hj
      (placed_injective a ht0 h)
  have hgood : GoodCellMap L εA τA :=
    goodCellMap_scale_rotate _ a ht0 (patchCells_good t ht0 ht1 k)
  rw [hq]
  exact no_net_good_cell L o hgood hinj φ

/-- The same no-net statement, expressed as a family of images of faces. -/
theorem placed_patch_faces_no_net (a : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (k : PatchIndex) (φ : Finset E3 → E3 → E2) :
    ¬ IsNet ((genCellFaces (cellPoint (patchCell k))).image
      (fun T => T.image (placed a t))) φ := by
  rw [genCellFaces_image_fun]
  exact placed_patch_cell_no_net a ht0 ht1 k φ

@[expose] noncomputable def replicatedPatchCell {m : ℕ} (t : ℝ) (i : Fin m × PatchIndex) :
    Finset (Finset E3) :=
  (genCellFaces (cellPoint (patchCell i.2))).image
    (fun F => F.image (placed (i.1.val : ℝ) t))

@[expose] noncomputable def replicatedPatchEdges (m : ℕ) (t : ℝ) : Finset (Finset E3) :=
  ((Finset.univ : Finset (Fin m)).biUnion fun i =>
    patchEdges.image (fun e => e.image (placed (i.val : ℝ) t))).filter
      (fun e => e.card = 2)

theorem replicatedPatchEdges_card (m : ℕ) (t : ℝ) : (replicatedPatchEdges m t).card ≤ 104 * m := by
  calc
    (replicatedPatchEdges m t).card ≤
        ((Finset.univ : Finset (Fin m)).biUnion fun i =>
          patchEdges.image (fun e => e.image (placed (i.val : ℝ) t))).card :=
      Finset.card_filter_le _ _
    _ ≤ ∑ i : Fin m, (patchEdges.image (fun e => e.image (placed (i.val : ℝ) t))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin m, 104 := Finset.sum_le_sum fun i _ =>
      Finset.card_image_le.trans patchEdges_card_le
    _ = 104 * m := by simp [mul_comm]

theorem replicatedPatchEdges_two (S : Finset E3) (m : ℕ) (t : ℝ)
    (e : Finset E3) (he : e ∈ replicatedPatchEdges m t) :
    ((facets S).filter fun T => e ⊆ T).card ≤ 2 := by
  have hcard := (Finset.mem_filter.mp he).2
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hcard
  simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
    facets_through_pair_card_le_two S hpq

theorem replicatedPatchCell_disjoint {m : ℕ} {t : ℝ} (ht : 0 < t)
    (hsep : ∀ i j : Fin m, i ≠ j →
      Disjoint (axSolid.image (placed (i.val : ℝ) t))
        (axSolid.image (placed (j.val : ℝ) t)))
    (i j : Fin m × PatchIndex) (hij : i ≠ j) :
    Disjoint (replicatedPatchCell t i) (replicatedPatchCell t j) := by
  by_cases hi : i.1 = j.1
  · have hk : i.2 ≠ j.2 := fun h => hij (Prod.ext hi h)
    unfold replicatedPatchCell
    rw [hi]
    exact (Finset.disjoint_image (image_face_injective _ ht)).mpr
      (patchCells_disjoint i.2 j.2 hk)
  · apply Finset.disjoint_left.mpr
    intro A hAi hAj
    obtain ⟨Fi, hFi, hAi'⟩ := Finset.mem_image.mp hAi
    obtain ⟨Fj, hFj, hAj'⟩ := Finset.mem_image.mp hAj
    have hFicard := (patch_face_support i.2 hFi).2.1
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < Fi.card)
    have hpi : placed (i.1.val : ℝ) t p ∈ axSolid.image (placed (i.1.val : ℝ) t) :=
      Finset.mem_image_of_mem _ ((patch_face_support i.2 hFi).1 hp)
    have hpA : placed (i.1.val : ℝ) t p ∈ A :=
      hAi' ▸ Finset.mem_image_of_mem _ hp
    rw [← hAj'] at hpA
    obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hpA
    have hpj : placed (i.1.val : ℝ) t p ∈ axSolid.image (placed (j.1.val : ℝ) t) :=
      heq ▸ Finset.mem_image_of_mem _ ((patch_face_support j.2 hFj).1 hq)
    exact Finset.disjoint_left.mp (hsep i.1 j.1 hi) hpi hpj

theorem replicatedPatchCell_subset_facets {m : ℕ} {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (S : Finset E3) (hS : IsPolyhedron S)
    (hfaces : ∀ i : Fin m, ∀ F ∈ patchFaces,
      IsFace S (F.image (placed (i.val : ℝ) t)))
    (i : Fin m × PatchIndex) : replicatedPatchCell t i ⊆ facets S := by
  have hc : ∀ T ∈ replicatedPatchCell t i, IsFace S T := by
    intro T hT
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hT
    exact hfaces i.1 F (mem_patchFaces.mpr ⟨i.2, hF⟩)
  intro A hA
  exact mem_facets.mpr
    (placed_patch_faces_are_facets S hS (i.1.val : ℝ) ht ht1 i.2 hc A hA)

theorem replicatedPatchEdges_cross {m : ℕ} {t : ℝ} (ht : 0 < t)
    (S : Finset E3)
    (hsub : ∀ i : Fin m × PatchIndex, replicatedPatchCell t i ⊆ facets S)
    (i : Fin m × PatchIndex) (A : Finset E3) (hA : A ∈ replicatedPatchCell t i)
    (B : Finset E3) (hB : B ∈ facets S) (hBk : B ∉ replicatedPatchCell t i)
    (p q : E3) (hpq : p ≠ q) (hpA : p ∈ A) (hqA : q ∈ A)
    (hpB : p ∈ B) (hqB : q ∈ B) : ({p, q} : Finset E3) ∈ replicatedPatchEdges m t := by
  have he := placed_patch_cross_pair_edge S (i.1.val : ℝ) ht i.2
    (fun T hT => mem_facets.mp (hsub i hT)) hA (mem_facets.mp hB) hBk
      hpq hpA hqA hpB hqB
  apply Finset.mem_filter.mpr
  constructor
  · exact Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, he⟩
  · simp [hpq]


theorem replicatedPatchCell_no_net {m : ℕ} {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (i : Fin m × PatchIndex) (φ : Finset E3 → E3 → E2) :
    ¬ IsNet (replicatedPatchCell t i) φ :=
  placed_patch_faces_no_net (i.1.val : ℝ) ht ht1 i.2 φ

end AntiDurer
