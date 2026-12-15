module

public import AntiDurer.TemplateBoundary
public import AntiDurer.VerticalGeometry

public section

/-! # Facets and coarse interfaces of a placed protected block -/

namespace AntiDurer

open Classical FlatDurer FlatDurer.AllAxes AntiDurerEmbedding

private theorem map_template_faces (f : E3 → E3) (q : ℕ → E3) :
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

theorem placed_vertical_rows_injective (a : ℝ) {t : ℝ} (ht : 0 < t) (k : Fin 10) :
    ∀ i, i < 71 → ∀ j, j < 71 →
      placed a t (cellPoint (verticalCells k) i) =
        placed a t (cellPoint (verticalCells k) j) → i = j := by
  intro i hi j hj h
  exact PtInj.cellPoint_injOn (verticalCells_mem k) hi hj
    (placed_injective a ht h)

theorem placed_vertical_triangle_isFacet
    (S : Finset E3) (hS : IsPolyhedron S) (a : ℝ) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (k : Fin 10)
    {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces)
    (hface : IsFace S
      ((genCellFaceSet (cellPoint (verticalCells k)) f).image (placed a t))) :
    IsFacet S ((genCellFaceSet (cellPoint (verticalCells k)) f).image (placed a t)) := by
  let o : E3 := placed a t (cenPt (verticalCells k).1.1 (verticalCells k).1.2)
  let L : E3 →ₗ[ℝ] E3 :=
    (t • rotateLinear a).comp ((squeezeLin e₃ t).comp (cellL (verticalCells k)))
  have hrow (j : ℕ) : placed a t (cellPoint (verticalCells k) j) = cellPt o L j :=
    placed_cellPt a t _ _ j
  have hset : (genCellFaceSet (cellPoint (verticalCells k)) f).image (placed a t) =
      genCellFaceSet (cellPt o L) f := by
    simp only [genCellFaceSet, Finset.image_insert, Finset.image_singleton, hrow]
  rw [hset] at hface ⊢
  have hgood : GoodCellMap L εA τA :=
    goodCellMap_scale_rotate _ a ht0 (verticalCells_good t ht0 ht1 k)
  exact template_isFacet_of_goodCellMap S hS o L hgood hf hface

theorem placed_vertical_faces_are_facets
    (S : Finset E3) (hS : IsPolyhedron S) (a : ℝ) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (k : Fin 10)
    (hfaces : ∀ T ∈ ((genCellFaces (cellPoint (verticalCells k))).image
      (fun T => T.image (placed a t))), IsFace S T) :
    ∀ T ∈ ((genCellFaces (cellPoint (verticalCells k))).image
      (fun T => T.image (placed a t))), IsFacet S T := by
  intro T hT
  have hface := hfaces T hT
  obtain ⟨T0, hT0, rfl⟩ := Finset.mem_image.mp hT
  obtain ⟨f, hf, rfl⟩ := prot_mem_genCellFaces.mp hT0
  exact placed_vertical_triangle_isFacet S hS a ht0 ht1 k hf hface

/-- Every shared pair between a placed cell and an outside facet comes from
one of the nineteen coarse interfaces of its block. -/
theorem placed_vertical_cross_pair_edge
    (S : Finset E3) (a : ℝ) {t : ℝ} (ht0 : 0 < t) (k : Fin 10)
    (hfacets : ∀ T ∈ ((genCellFaces (cellPoint (verticalCells k))).image
      (fun T => T.image (placed a t))), IsFacet S T)
    {A B : Finset E3}
    (hA : A ∈ ((genCellFaces (cellPoint (verticalCells k))).image
      (fun T => T.image (placed a t))))
    (hB : IsFacet S B)
    (hBnot : B ∉ ((genCellFaces (cellPoint (verticalCells k))).image
      (fun T => T.image (placed a t))))
    {p q : E3} (hpq : p ≠ q) (hpA : p ∈ A) (hqA : q ∈ A)
    (hpB : p ∈ B) (hqB : q ∈ B) :
    ({p, q} : Finset E3) ∈ verticalEdges.image (fun e => e.image (placed a t)) := by
  let qrow : ℕ → E3 := fun j => placed a t (cellPoint (verticalCells k) j)
  have hcell : ((genCellFaces (cellPoint (verticalCells k))).image
      (fun T => T.image (placed a t))) = genCellFaces qrow :=
    map_template_faces _ _
  rw [hcell] at hfacets hA hBnot
  obtain ⟨r, s, hr, hs, hne, hp, hq⟩ := template_cross_pair_corners S qrow
    (placed_vertical_rows_injective a ht0 k) hfacets hA hB hBnot hpq hpA hqA hpB hqB
  have he : ({cellPoint (verticalCells k) r, cellPoint (verticalCells k) s} : Finset E3) ∈
      verticalEdges := prot_region_edges_mem 0 0 k hr hs hne
  refine Finset.mem_image.mpr ⟨_, he, ?_⟩
  simp only [Finset.image_insert, Finset.image_singleton]
  change ({qrow r, qrow s} : Finset E3) = {p, q}
  rw [hp, hq]

end AntiDurer
