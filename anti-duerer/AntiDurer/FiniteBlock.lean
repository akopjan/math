module

public import AntiDurer.VerticalGeometry
public import AntiDurer.ConvexBase

public section

/-!
# A finite base containing only the protected region

The 71 rows of each of ten cells, together with five lower points, suffice
for the amplification construction.  Thus the base has at most 715 points.
Its protected faces and their strict upward supporting functionals are
inherited from the original all-axes polyhedron.
-/

namespace AntiDurer

open Classical FlatDurer FlatDurer.AllAxes

@[expose] noncomputable def lowerPoints : List E3 := [southPole, apexE, apexN, apexW, apexS]

@[expose] noncomputable def finiteBlock : Finset E3 :=
  lowerPoints.toFinset ∪
    Finset.univ.biUnion (fun k : Fin 10 => (Finset.range 71).image (cellPoint (verticalCells k)))

theorem lowerPoints_subset_finiteBlock : lowerPoints.toFinset ⊆ finiteBlock :=
  Finset.subset_union_left

theorem cellPoint_mem_finiteBlock (k : Fin 10) {t : ℕ} (ht : t < 71) :
    cellPoint (verticalCells k) t ∈ finiteBlock := by
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
    Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩⟩

theorem finiteBlock_subset_axSolid : finiteBlock ⊆ axSolid := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · have h : p = southPole ∨ p = apexE ∨ p = apexN ∨ p = apexW ∨ p = apexS := by
      simpa [lowerPoints] using hp
    exact mem_axSolid.mpr (Or.inl h)
  · obtain ⟨k, _, hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    exact cellPoint_mem (verticalCells_mem k) (Finset.mem_range.mp ht)

theorem vertical_face_subset_finiteBlock (k : Fin 10) {T : Finset E3}
    (hT : T ∈ genCellFaces (cellPoint (verticalCells k))) : T ⊆ finiteBlock := by
  obtain ⟨f, hf, rfl⟩ := prot_mem_genCellFaces.mp hT
  intro p hp
  obtain ⟨t, ht, rfl⟩ := prot_exists_row_of_mem hp
  exact cellPoint_mem_finiteBlock k (prot_tmem_lt hf ht)

theorem verticalFaces_subset_finiteBlock : ∀ T ∈ verticalFaces, T ⊆ finiteBlock := by
  intro T hT
  obtain ⟨k, hk⟩ := mem_verticalFaces.mp hT
  exact vertical_face_subset_finiteBlock k hk

theorem finiteBlock_card : finiteBlock.card ≤ 715 := by
  have hlow : lowerPoints.toFinset.card ≤ 5 := by
    exact (List.toFinset_card_le lowerPoints).trans_eq rfl
  have hrow :
      (Finset.univ.biUnion
        (fun k : Fin 10 => (Finset.range 71).image (cellPoint (verticalCells k)))).card ≤ 710 := by
    calc
      _ ≤ ∑ k : Fin 10, ((Finset.range 71).image (cellPoint (verticalCells k))).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _k : Fin 10, 71 := Finset.sum_le_sum fun k _ =>
        Finset.card_image_le.trans_eq (Finset.card_range 71)
      _ = 710 := by norm_num
  have h := Finset.card_union_le lowerPoints.toFinset
    (Finset.univ.biUnion (fun k : Fin 10 =>
      (Finset.range 71).image (cellPoint (verticalCells k))))
  change finiteBlock.card ≤ _ at h
  omega

theorem finiteBlock_has_interior :
    (interior (convexHull ℝ (finiteBlock : Set E3))).Nonempty := by
  apply interior_nonempty_of_lower_apexes finiteBlock
  all_goals apply lowerPoints_subset_finiteBlock; simp [lowerPoints]

/-- Total supporting functionals for the smaller finite base. -/
theorem exists_finiteBlock_functionals :
    ∃ (normal : Finset E3 → E3) (offset : Finset E3 → ℝ),
      (∀ T ∈ verticalFaces, T ⊆ finiteBlock) ∧
      (∀ T ∈ verticalFaces, T.card = 3) ∧
      (∀ T ∈ verticalFaces, 0 < normal T 2) ∧
      (∀ T ∈ verticalFaces, ∀ p ∈ T, inner ℝ (normal T) p = offset T) ∧
      (∀ T ∈ verticalFaces, ∀ p ∈ finiteBlock, p ∉ T →
        inner ℝ (normal T) p < offset T) := by
  obtain ⟨normal, offset, _, hcard, hup, hon, hlt⟩ := exists_vertical_functionals
  exact ⟨normal, offset, verticalFaces_subset_finiteBlock, hcard, hup, hon,
    fun T hT p hp hpT => hlt T hT p (finiteBlock_subset_axSolid hp) hpT⟩

end AntiDurer
