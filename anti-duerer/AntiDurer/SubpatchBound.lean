module

public import AntiDurer.PatchBound
public import AntiDurer.SubpatchCombinatorics

public section

set_option maxRecDepth 8192

/-! # Restricting the construction to smaller complete-square patches -/

namespace AntiDurer

open Classical FlatDurer FlatDurer.AllAxes AntiDurerEmbedding

theorem subpatchRows_has_interior {A : Finset PatchIndex} (hA : A.Nonempty) :
    IsPolyhedron (subpatchRows A) := by
  obtain ⟨k, hk⟩ := hA
  let L : E3 →ₗ[ℝ] E3 := cellL (patchCell k)
  have hcomp : Function.Injective ((squeezeLin e₃ 1).comp L) :=
    goodCellMap_injective (patchCells_good 1 (by norm_num) (by norm_num) k)
  have hL : Function.Injective L := by
    intro x y hxy
    apply hcomp
    exact congrArg (squeezeLin e₃ 1) hxy
  apply interior_nonempty_of_four_cell_points (subpatchRows A)
    (cenPt (patchCell k).1.1 (patchCell k).1.2) L
    (LinearMap.surjective_of_injective hL)
  intro r hr
  exact cellPoint_mem_subpatchRows hk (by omega)

@[expose] noncomputable def subpatchCopies {m : ℕ} (A : Finset PatchIndex)
    (i₀ : Fin m) (t : ℝ) : Finset E3 :=
  insert (placed (i₀.val : ℝ) t apexN) (copies m (subpatchRows A) t)

theorem subpatchCopies_card {m : ℕ} (A : Finset PatchIndex) (i₀ : Fin m) (t : ℝ) :
    (subpatchCopies A i₀ t).card ≤ (subpatchRows A).card * m + 1 :=
  (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (copies_card_le m (subpatchRows A) t) 1)

theorem subpatchCopies_subset {m : ℕ} (A : Finset PatchIndex) (i₀ : Fin m) (t : ℝ) :
    subpatchCopies A i₀ t ⊆ copies m axSolid t := by
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hp
  · have hN : apexN ∈ axSolid :=
      mem_axSolid.2 (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
    exact Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, Finset.mem_image_of_mem _ hN⟩
  · exact copies_mono m t ((subpatchRows_subset_patchRows A).trans patchRows_subset_axSolid) hp

theorem subpatchCopies_has_interior {m : ℕ} {A : Finset PatchIndex} (hA : A.Nonempty)
    (i₀ : Fin m) {t : ℝ} (ht : 0 < t) : IsPolyhedron (subpatchCopies A i₀ t) := by
  obtain ⟨x, hx⟩ := copies_has_interior i₀ (subpatchRows A) ht (subpatchRows_has_interior hA)
  refine ⟨x, interior_mono (convexHull_mono ?_) hx⟩
  exact Finset.subset_insert _ _

theorem subpatchCopies_selected_faces {m : ℕ} (A : Finset PatchIndex) (i₀ : Fin m) {t : ℝ}
    (hfaces : ∀ i : Fin m, ∀ F ∈ patchFaces,
      IsFace (copies m axSolid t) (F.image (placed (i.val : ℝ) t)))
    (i : Fin m) (k : PatchIndex) (hk : k ∈ A)
    {F : Finset E3} (hF : F ∈ genCellFaces (cellPoint (patchCell k))) :
    IsFace (subpatchCopies A i₀ t) (F.image (placed (i.val : ℝ) t)) := by
  apply isFace_restrict (hfaces i F (mem_patchFaces.mpr ⟨k, hF⟩))
    (subpatchCopies_subset A i₀ t)
  intro p hp
  apply Finset.mem_insert_of_mem
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
    Finset.image_mono _ (subpatch_face_subset_rows hk hF) hp⟩

theorem subpatchCopies_exterior_facet {m : ℕ} {A : Finset PatchIndex} (hA : A.Nonempty)
    (i₀ : Fin m) {t : ℝ} (ht : 0 < t) :
    ∃ T ∈ facets (subpatchCopies A i₀ t),
      ∀ i : Fin m × {k // k ∈ A}, T ∉ replicatedPatchCell t (i.1, i.2.val) := by
  let S := subpatchCopies A i₀ t
  let p₀ := placed (i₀.val : ℝ) t apexN
  obtain ⟨k₀, hk₀⟩ := hA
  let q₀ := placed (i₀.val : ℝ) t (cellPoint (patchCell k₀) 0)
  have hp₀ : p₀ ∈ S := Finset.mem_insert_self _ _
  have hq₀ : q₀ ∈ S := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨i₀, Finset.mem_univ _, Finset.mem_image_of_mem _
      (cellPoint_mem_subpatchRows hk₀ (by norm_num))⟩)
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
        ((patchRows_coord_one_le (subpatchRows_subset_patchRows A hq)).trans (by norm_num)) ht.le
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
  have hbound := replicatedPatchCell_coord_one_le ht.le (i.1, i.2.val) hi (hFT hpF)
  rw [hp₀coord] at hbound
  nlinarith

@[expose] noncomputable def replicatedSubpatchEdges (A : Finset PatchIndex) (m : ℕ)
    (t : ℝ) : Finset (Finset E3) :=
  ((Finset.univ : Finset (Fin m)).biUnion fun i =>
    (subpatchEdges A).image (fun e => e.image (placed (i.val : ℝ) t))).filter
      (fun e => e.card = 2)

theorem replicatedSubpatchEdges_card (A : Finset PatchIndex) (m : ℕ) (t : ℝ) :
    (replicatedSubpatchEdges A m t).card ≤ (subpatchEdges A).card * m := by
  calc
    _ ≤ ((Finset.univ : Finset (Fin m)).biUnion fun i =>
        (subpatchEdges A).image (fun e => e.image (placed (i.val : ℝ) t))).card :=
      Finset.card_filter_le _ _
    _ ≤ ∑ i : Fin m, ((subpatchEdges A).image
        (fun e => e.image (placed (i.val : ℝ) t))).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin m, (subpatchEdges A).card :=
      Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = (subpatchEdges A).card * m := by simp [mul_comm]

theorem replicatedSubpatchEdges_two (S : Finset E3) (A : Finset PatchIndex) (m : ℕ) (t : ℝ)
    (e : Finset E3) (he : e ∈ replicatedSubpatchEdges A m t) :
    ((facets S).filter fun T => e ⊆ T).card ≤ 2 := by
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp he).2
  simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
    facets_through_pair_card_le_two S hpq

theorem replicatedSubpatchEdges_cross {m : ℕ} {A : Finset PatchIndex} {t : ℝ}
    (ht : 0 < t) (S : Finset E3)
    (hsub : ∀ i : Fin m × {k // k ∈ A}, replicatedPatchCell t (i.1, i.2.val) ⊆ facets S)
    (i : Fin m × {k // k ∈ A}) (F : Finset E3)
    (hF : F ∈ replicatedPatchCell t (i.1, i.2.val)) (G : Finset E3) (hG : G ∈ facets S)
    (hGout : G ∉ replicatedPatchCell t (i.1, i.2.val))
    (p q : E3) (hpq : p ≠ q) (hpF : p ∈ F) (hqF : q ∈ F) (hpG : p ∈ G) (hqG : q ∈ G) :
    ({p, q} : Finset E3) ∈ replicatedSubpatchEdges A m t := by
  let qrow : ℕ → E3 := fun j => placed (i.1.val : ℝ) t (cellPoint (patchCell i.2.val) j)
  have hcell : replicatedPatchCell t (i.1, i.2.val) = genCellFaces qrow :=
    genCellFaces_image_fun _ _
  have hfacets : ∀ T ∈ genCellFaces qrow, IsFacet S T := by
    intro T hT
    exact mem_facets.mp (hsub i (hcell.symm ▸ hT))
  rw [hcell] at hF hGout
  obtain ⟨r, s, hr, hs, hne, hp, hq⟩ := template_cross_pair_corners S qrow
    (placed_patch_rows_injective _ ht i.2.val) hfacets hF (mem_facets.mp hG) hGout
    hpq hpF hqF hpG hqG
  have he := subpatch_corner_pair_mem_edges i.2.property hr hs hne
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, ?_⟩, by simp [hpq]⟩
  refine Finset.mem_image.mpr ⟨_, he, ?_⟩
  simp only [Finset.image_insert, Finset.image_singleton]
  change ({qrow r, qrow s} : Finset E3) = {p, q}
  rw [hp, hq]

/-- A generic finite subpatch obeys the same placement and component-counting argument. -/
theorem subpatch_rational_witness (A : Finset PatchIndex) (hA : A.Nonempty)
    (v e m n : ℕ) (hm : 0 < m)
    (hv : (subpatchRows A).card ≤ v) (he : (subpatchEdges A).card ≤ e)
    (hbudget : e * m + n < 2 * A.card * m + 1) :
    ∃ S : Finset E3, IsPolyhedron S ∧ n < K S ∧ S.card ≤ v * m + 1 ∧
      ∀ p ∈ S, ∀ j, ∃ q : ℚ, p j = (q : ℝ) := by
  obtain ⟨normal, offset, hsub0, hcard0, hup, hon, hlt⟩ := exists_patch_functionals
  obtain ⟨t, ht, ht1, hsep, _, hfaces⟩ :=
    replicate_supporting_faces_rational m hm axSolid patchFaces normal offset
      axSolid_has_interior hsub0 hcard0 hon hlt hup
  let i₀ : Fin m := ⟨0, hm⟩
  let S := subpatchCopies A i₀ t
  let I := Fin m × {k // k ∈ A}
  let cell : I → Finset (Finset E3) := fun i => replicatedPatchCell t (i.1, i.2.val)
  have hS : IsPolyhedron S := subpatchCopies_has_interior hA i₀ ht
  have hsub : ∀ i, cell i ⊆ facets S := by
    intro i T hT
    apply mem_facets.mpr
    apply placed_patch_faces_are_facets S hS (i.1.val : ℝ) ht ht1 i.2.val ?_ T hT
    intro U hU
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hU
    exact subpatchCopies_selected_faces A i₀ hfaces i.1 i.2.val i.2.property hF
  have hdisj : ∀ i j, i ≠ j → Disjoint (cell i) (cell j) := by
    intro i j hij
    apply replicatedPatchCell_disjoint ht hsep
    intro heq
    have hfst : i.1 = j.1 := congrArg (fun z : Fin m × PatchIndex => z.1) heq
    have hsnd : i.2.val = j.2.val := congrArg (fun z : Fin m × PatchIndex => z.2) heq
    exact hij (Prod.ext hfst (Subtype.ext hsnd))
  have hEcard : (replicatedSubpatchEdges A m t).card ≤ e * m :=
    (replicatedSubpatchEdges_card A m t).trans (Nat.mul_le_mul_right m he)
  have hIcard : Nat.card I = m * A.card := by
    simp only [I, Nat.card_prod, Nat.card_fin, Nat.card_eq_finsetCard]
  have hbudget' : (replicatedSubpatchEdges A m t).card + n < 2 * Nat.card I + 1 := by
    rw [hIcard]
    nlinarith
  have hno : ¬ HasAtMostSheets S n :=
    no_at_most_sheets_of_cells_with_exterior S cell hsub hdisj
      (fun i => replicatedPatchCell_no_net ht ht1 (i.1, i.2.val))
      (replicatedSubpatchEdges A m t) (replicatedSubpatchEdges_cross ht S hsub)
      (replicatedSubpatchEdges_two S A m t)
      (subpatchCopies_exterior_facet hA i₀ ht) n hbudget'
  refine ⟨S, hS, not_hasAtMostSheets_iff_lt_K.mp hno,
    (subpatchCopies_card A i₀ t).trans (Nat.add_le_add_right (Nat.mul_le_mul_right m hv) 1), ?_⟩
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact rational_placed (AntiDurerEmbedding.isRat_nat i₀.val) (AntiDurerEmbedding.isRat_rat t)
      (axSolid_rational _ (mem_axSolid.2 (Or.inl (Or.inr (Or.inr (Or.inl rfl))))))
  · exact copies_rational m (subpatchRows A) (AntiDurerEmbedding.isRat_rat t)
      (fun p hp => patchRows_rational p (subpatchRows_subset_patchRows A hp)) p hp

theorem subpatch_geometric_witness (A : Finset PatchIndex) (hA : A.Nonempty)
    (v e m n : ℕ) (hm : 0 < m)
    (hv : (subpatchRows A).card ≤ v) (he : (subpatchEdges A).card ≤ e)
    (hbudget : e * m + n < 2 * A.card * m + 1) :
    ∃ P : Polyhedron, n < P.K ∧ P.vertices.card ≤ v * m + 1 ∧
      ∀ p ∈ P.vertices, ∀ j, ∃ q : ℚ, p j = (q : ℝ) := by
  obtain ⟨S, hS, hK, hcard, hrat⟩ := subpatch_rational_witness A hA v e m n hm hv he hbudget
  let P := Polyhedron.ofGenerators S hS
  refine ⟨P, ?_, ?_, ?_⟩
  · simpa only [P, Polyhedron.ofGenerators_K] using hK
  · exact (P.vertices_card_le_generators S rfl).trans hcard
  · intro p hp j
    exact hrat p (P.vertices_subset_generators S rfl hp) j

theorem antiDurer_geometric_small (n : ℕ) (hn : 0 < n) :
    ∃ P : Polyhedron, n < P.K ∧ P.vertices.card ≤ 552 * n + 1 ∧
      ∀ p ∈ P.vertices, ∀ j, ∃ q : ℚ, p j = (q : ℝ) := by
  apply subpatch_geometric_witness smallCells smallCells_nonempty 552 15 n n hn
    smallCells_rows_card_le smallCells_edges_card_le
  rw [smallCells_card]
  omega

theorem antiDurer_geometric_medium (n : ℕ) (hn : 0 < n) :
    ∃ P : Polyhedron, n < P.K ∧ P.vertices.card ≤ 1101 * ((n + 3) / 4) + 1 ∧
      ∀ p ∈ P.vertices, ∀ j, ∃ q : ℚ, p j = (q : ℝ) := by
  let m := (n + 3) / 4
  have hm : 0 < m := by dsimp [m]; omega
  apply subpatch_geometric_witness mediumCells mediumCells_nonempty 1101 28 m n hm
    mediumCells_rows_card_le mediumCells_edges_card_le
  rw [mediumCells_card]
  dsimp [m]
  omega

theorem geometric_witness_min {n a b : ℕ}
    (ha : ∃ P : Polyhedron, n < P.K ∧ P.vertices.card ≤ a ∧
      ∀ p ∈ P.vertices, ∀ j, ∃ q : ℚ, p j = (q : ℝ))
    (hb : ∃ P : Polyhedron, n < P.K ∧ P.vertices.card ≤ b ∧
      ∀ p ∈ P.vertices, ∀ j, ∃ q : ℚ, p j = (q : ℝ)) :
    ∃ P : Polyhedron, n < P.K ∧ P.vertices.card ≤ min a b ∧
      ∀ p ∈ P.vertices, ∀ j, ∃ q : ℚ, p j = (q : ℝ) := by
  by_cases h : a ≤ b
  · simpa only [min_eq_left h] using ha
  · simpa only [min_eq_right (le_of_not_ge h)] using hb

/-- The smallest of the three rectangular-patch bounds. -/
theorem antiDurer_geometric_refined (n : ℕ) (hn : 0 < n) :
    ∃ P : Polyhedron, n < P.K ∧
      P.vertices.card ≤ min (min (552 * n + 1) (1101 * ((n + 3) / 4) + 1))
        (4393 * ((n + 23) / 24) + 1) ∧
      ∀ p ∈ P.vertices, ∀ j, ∃ q : ℚ, p j = (q : ℝ) :=
  geometric_witness_min (geometric_witness_min
    (antiDurer_geometric_small n hn) (antiDurer_geometric_medium n hn))
    (antiDurer_geometric_patch n hn)

theorem antiDurer_strict_geometric_refined (n : ℕ) (hn : 0 < n) :
    ∃ P : Polyhedron, n < P.KStrict ∧
      P.vertices.card ≤ min (min (552 * n + 1) (1101 * ((n + 3) / 4) + 1))
        (4393 * ((n + 23) / 24) + 1) ∧
      ∀ p ∈ P.vertices, ∀ j, ∃ q : ℚ, p j = (q : ℝ) := by
  obtain ⟨P, hP, hcard, hrat⟩ := antiDurer_geometric_refined n hn
  exact ⟨P, hP.trans_le P.K_le_KStrict, hcard, hrat⟩

end AntiDurer
