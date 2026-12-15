module

public import AntiDurer.PatchPlacement
public import AntiDurer.ImprovedBound

public section

set_option maxRecDepth 8192

/-!
# A stronger bound from sixty-four protected cells per block

The 64 cells have at most 104 coarse interfaces.  Their disconnected pieces,
together with an exterior facet, force at least `24*m+1` sheets for `m`
replicated blocks.  The generating set uses at most `4393*m+1` points.
-/

namespace AntiDurer

open Classical FlatDurer FlatDurer.AllAxes AntiDurerEmbedding

theorem patchRows_has_interior : IsPolyhedron patchRows := by
  let k : PatchIndex := (0, 0, 0)
  let L : E3 →ₗ[ℝ] E3 := cellL (patchCell k)
  have hcomp : Function.Injective ((squeezeLin e₃ 1).comp L) :=
    goodCellMap_injective (patchCells_good 1 (by norm_num) (by norm_num) k)
  have hL : Function.Injective L := by
    intro x y hxy
    apply hcomp
    exact congrArg (squeezeLin e₃ 1) hxy
  apply interior_nonempty_of_four_cell_points patchRows
    (cenPt (patchCell k).1.1 (patchCell k).1.2) L
    (LinearMap.surjective_of_injective hL)
  intro r hr
  exact cellPoint_mem_patchRows k (by omega)

theorem patch_point_coord_one_le (k : PatchIndex) {r : ℕ} (hr : r < 71) :
    cellPoint (patchCell k) r 1 ≤ (1 / 8 : ℝ) := by
  have h := (PiLp.norm_apply_le (cellPoint (patchCell k) r - e₃) 1).trans
    (patchCells_near_north k hr)
  have habs : |cellPoint (patchCell k) r 1| ≤ (1 / 8 : ℝ) := by
    simpa [e₃, Real.norm_eq_abs] using h
  exact (abs_le.mp habs).2

theorem patchRows_coord_one_le {p : E3} (hp : p ∈ patchRows) :
    p 1 ≤ (1 / 8 : ℝ) := by
  obtain ⟨k, r, hr, rfl⟩ := mem_patchRows.mp hp
  exact patch_point_coord_one_le k hr

theorem replicatedPatchCell_coord_one_le {m : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (i : Fin m × PatchIndex) {T : Finset E3} (hT : T ∈ replicatedPatchCell t i)
    {p : E3} (hp : p ∈ T) : p 1 ≤ t * (1 / 8 : ℝ) := by
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hT
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  rw [placed_coord_one]
  exact mul_le_mul_of_nonneg_left
    (patchRows_coord_one_le (patch_face_subset_patchRows i.2 hF hq)) ht

@[expose] noncomputable def reducedPatchCopies {m : ℕ} (i₀ : Fin m) (t : ℝ) : Finset E3 :=
  insert (placed (i₀.val : ℝ) t apexN) (copies m patchRows t)

theorem reducedPatchCopies_card {m : ℕ} (i₀ : Fin m) (t : ℝ) :
    (reducedPatchCopies i₀ t).card ≤ 4393 * m + 1 := by
  have hcopies := (copies_card_le m patchRows t).trans
    (Nat.mul_le_mul_right m patchRows_card_le)
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hcopies 1)

theorem reducedPatchCopies_subset {m : ℕ} (i₀ : Fin m) (t : ℝ) :
    reducedPatchCopies i₀ t ⊆ copies m axSolid t := by
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hp
  · have hN : apexN ∈ axSolid :=
      mem_axSolid.2 (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
    exact Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, Finset.mem_image_of_mem _ hN⟩
  · exact copies_mono m t patchRows_subset_axSolid hp

theorem reducedPatchCopies_has_interior {m : ℕ} (i₀ : Fin m) {t : ℝ} (ht : 0 < t) :
    IsPolyhedron (reducedPatchCopies i₀ t) := by
  obtain ⟨x, hx⟩ := copies_has_interior i₀ patchRows ht patchRows_has_interior
  refine ⟨x, interior_mono (convexHull_mono ?_) hx⟩
  exact Finset.subset_insert _ _

theorem reducedPatchCopies_faces {m : ℕ} (i₀ : Fin m) {t : ℝ}
    (hfaces : ∀ i : Fin m, ∀ F ∈ patchFaces,
      IsFace (copies m axSolid t) (F.image (placed (i.val : ℝ) t))) :
    ∀ i : Fin m, ∀ F ∈ patchFaces,
      IsFace (reducedPatchCopies i₀ t) (F.image (placed (i.val : ℝ) t)) := by
  intro i F hF
  apply isFace_restrict (hfaces i F hF) (reducedPatchCopies_subset i₀ t)
  intro p hp
  apply Finset.mem_insert_of_mem
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
    Finset.image_mono _ (patchFaces_subset_patchRows F hF) hp⟩

theorem reducedPatchCopies_exterior_facet {m : ℕ} (i₀ : Fin m) {t : ℝ} (ht : 0 < t) :
    ∃ T ∈ facets (reducedPatchCopies i₀ t),
      ∀ i : Fin m × PatchIndex, T ∉ replicatedPatchCell t i := by
  let S := reducedPatchCopies i₀ t
  let p₀ := placed (i₀.val : ℝ) t apexN
  let k₀ : PatchIndex := (0, 0, 0)
  let q₀ := placed (i₀.val : ℝ) t (cellPoint (patchCell k₀) 0)
  have hp₀ : p₀ ∈ S := Finset.mem_insert_self _ _
  have hq₀ : q₀ ∈ S := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨i₀, Finset.mem_univ _, Finset.mem_image_of_mem _
      (cellPoint_mem_patchRows k₀ (by norm_num))⟩)
  have hp₀coord : p₀ 1 = t * (3 / 5 : ℝ) := by
    rw [placed_coord_one]
    norm_num [apexN, sig]
  have hq₀coord : q₀ 1 ≤ t * (1 / 8 : ℝ) := by
    rw [placed_coord_one]
    exact mul_le_mul_of_nonneg_left (patch_point_coord_one_le k₀ (by norm_num)) ht.le
  have hmax : ∀ p ∈ S, p 1 ≤ t * (3 / 5 : ℝ) := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hp₀coord.le
    · obtain ⟨i, _, hp⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      rw [placed_coord_one]
      exact mul_le_mul_of_nonneg_left
        ((patchRows_coord_one_le hq).trans (by norm_num)) ht.le
  let F := S.filter fun p => p 1 = t * (3 / 5 : ℝ)
  have hpF : p₀ ∈ F := Finset.mem_filter.mpr ⟨hp₀, hp₀coord⟩
  have hF : Supported S F := by
    refine ⟨⟨p₀, hpF⟩, Finset.filter_subset _ _, !₂[0, 1, 0], t * (3 / 5 : ℝ), ?_, ?_⟩
    · intro p hp
      simpa [inner_three] using (Finset.mem_filter.mp hp).2
    · intro p hp hpF
      have hne : p 1 ≠ t * (3 / 5 : ℝ) :=
        fun heq => hpF (Finset.mem_filter.mpr ⟨hp, heq⟩)
      simpa [inner_three] using lt_of_le_of_ne (hmax p hp) hne
  have hproper : F ≠ S := by
    intro heq
    have hqF : q₀ ∈ F := heq.symm ▸ hq₀
    have hq := (Finset.mem_filter.mp hqF).2
    nlinarith
  obtain ⟨T, hT, hFT⟩ := exists_facet_superset hF hproper
  refine ⟨T, mem_facets.mpr hT, ?_⟩
  intro i hi
  have hbound := replicatedPatchCell_coord_one_le ht.le i hi (hFT hpF)
  rw [hp₀coord] at hbound
  nlinarith

theorem patchRows_rational : ∀ p ∈ patchRows, AntiDurerEmbedding.RVec p :=
  fun p hp => axSolid_rational p (patchRows_subset_axSolid hp)

theorem reducedPatchCopies_rational {m : ℕ} (i₀ : Fin m) {t : ℝ}
    (ht : AntiDurerEmbedding.IsRat t) :
    ∀ p ∈ reducedPatchCopies i₀ t, AntiDurerEmbedding.RVec p := by
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact rational_placed (AntiDurerEmbedding.isRat_nat i₀.val) ht
      (axSolid_rational _ (mem_axSolid.2 (Or.inl (Or.inr (Or.inr (Or.inl rfl))))))
  · exact copies_rational m patchRows ht patchRows_rational p hp

/-- Each replicated patch forces twenty-four additional sheets. -/
theorem antiDurer_rational_patch_blocks (m : ℕ) (hm : 0 < m) :
    ∃ S : Finset E3, IsPolyhedron S ∧ 24 * m < K S ∧
      S.card ≤ 4393 * m + 1 ∧ (∀ p ∈ S, ∀ j, ∃ q : ℚ, p j = (q : ℝ)) := by
  obtain ⟨normal, offset, hsub0, hcard0, hup, hon, hlt⟩ := exists_patch_functionals
  obtain ⟨t, ht, ht1, hsep, _, hfaces⟩ :=
    replicate_supporting_faces_rational m hm axSolid patchFaces normal offset
      axSolid_has_interior hsub0 hcard0 hon hlt hup
  let i₀ : Fin m := ⟨0, hm⟩
  let S := reducedPatchCopies i₀ t
  have hS : IsPolyhedron S := reducedPatchCopies_has_interior i₀ ht
  have hsub : ∀ i : Fin m × PatchIndex, replicatedPatchCell t i ⊆ facets S :=
    replicatedPatchCell_subset_facets ht ht1 S hS (reducedPatchCopies_faces i₀ hfaces)
  have hdisj : ∀ i j : Fin m × PatchIndex, i ≠ j →
      Disjoint (replicatedPatchCell t i) (replicatedPatchCell t j) :=
    replicatedPatchCell_disjoint ht hsep
  have hbudget : (replicatedPatchEdges m t).card + 24 * m <
      2 * Nat.card (Fin m × PatchIndex) + 1 := by
    have hb := replicatedPatchEdges_card m t
    simp only [PatchIndex, Nat.card_prod, Nat.card_fin]
    omega
  have hno : ¬ HasAtMostSheets S (24 * m) :=
    no_at_most_sheets_of_cells_with_exterior S (replicatedPatchCell t) hsub hdisj
      (replicatedPatchCell_no_net ht ht1) (replicatedPatchEdges m t)
      (replicatedPatchEdges_cross ht S hsub) (replicatedPatchEdges_two S m t)
      (reducedPatchCopies_exterior_facet i₀ ht) (24 * m) hbudget
  exact ⟨S, hS, not_hasAtMostSheets_iff_lt_K.mp hno,
    reducedPatchCopies_card i₀ t, reducedPatchCopies_rational i₀ (AntiDurerEmbedding.isRat_rat t)⟩

/-- A sharper rational geometric witness for every positive target. -/
theorem antiDurer_geometric_patch (n : ℕ) (hn : 0 < n) :
    ∃ P : Polyhedron, n < P.K ∧ P.vertices.card ≤ 4393 * ((n + 23) / 24) + 1 ∧
      ∀ p ∈ P.vertices, ∀ j, ∃ q : ℚ, p j = (q : ℝ) := by
  let m := (n + 23) / 24
  have hm : 0 < m := by dsimp [m]; omega
  have hnm : n ≤ 24 * m := by dsimp [m]; omega
  obtain ⟨S, hS, hK, hcard, hrat⟩ := antiDurer_rational_patch_blocks m hm
  let P := Polyhedron.ofGenerators S hS
  refine ⟨P, ?_, ?_, ?_⟩
  · rw [Polyhedron.ofGenerators_K]
    exact hnm.trans_lt hK
  · exact (P.vertices_card_le_generators S rfl).trans hcard
  · intro p hp j
    exact hrat p (P.vertices_subset_generators S rfl hp) j

/-- The better of the ten-cell and sixty-four-cell bounds. -/
theorem antiDurer_geometric_best (n : ℕ) (hn : 0 < n) :
    ∃ P : Polyhedron, n < P.K ∧
      P.vertices.card ≤ min (690 * n + 1) (4393 * ((n + 23) / 24) + 1) ∧
      ∀ p ∈ P.vertices, ∀ j, ∃ q : ℚ, p j = (q : ℝ) := by
  by_cases h : 690 * n + 1 ≤ 4393 * ((n + 23) / 24) + 1
  · obtain ⟨P, hP, hcard, hrat⟩ := antiDurer_geometric_improved n hn
    exact ⟨P, hP, by simpa only [min_eq_left h] using hcard, hrat⟩
  · obtain ⟨P, hP, hcard, hrat⟩ := antiDurer_geometric_patch n hn
    exact ⟨P, hP, by simpa only [min_eq_right (le_of_not_ge h)] using hcard, hrat⟩

theorem antiDurer_strict_geometric_best (n : ℕ) (hn : 0 < n) :
    ∃ P : Polyhedron, n < P.KStrict ∧
      P.vertices.card ≤ min (690 * n + 1) (4393 * ((n + 23) / 24) + 1) ∧
      ∀ p ∈ P.vertices, ∀ j, ∃ q : ℚ, p j = (q : ℝ) := by
  obtain ⟨P, hP, hcard, hrat⟩ := antiDurer_geometric_best n hn
  exact ⟨P, hP.trans_le P.K_le_KStrict, hcard, hrat⟩

end AntiDurer
