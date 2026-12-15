module

public import AntiDurer.EmbeddingFull
public import AntiDurer.PlacedFacets

public section

/-! # The concrete replicated cells, their facets, and their interface bound -/

namespace AntiDurer

open Classical FlatDurer FlatDurer.AllAxes AntiDurerEmbedding

@[expose] noncomputable def replicatedCell {m : ℕ} (t : ℝ) (i : Fin m × Fin 10) :
    Finset (Finset E3) :=
  (genCellFaces (cellPoint (verticalCells i.2))).image
    (fun F => F.image (placed (i.1.val : ℝ) t))

@[expose] noncomputable def replicatedEdges (m : ℕ) (t : ℝ) : Finset (Finset E3) :=
  ((Finset.univ : Finset (Fin m)).biUnion fun i =>
    verticalEdges.image (fun e => e.image (placed (i.val : ℝ) t))).filter
      (fun e => e.card = 2)

theorem replicatedEdges_card (m : ℕ) (t : ℝ) : (replicatedEdges m t).card ≤ 19 * m := by
  calc
    (replicatedEdges m t).card ≤
        ((Finset.univ : Finset (Fin m)).biUnion fun i =>
          verticalEdges.image (fun e => e.image (placed (i.val : ℝ) t))).card :=
      Finset.card_filter_le _ _
    _ ≤ ∑ i : Fin m, (verticalEdges.image (fun e => e.image (placed (i.val : ℝ) t))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin m, 19 := Finset.sum_le_sum fun i _ =>
      Finset.card_image_le.trans verticalEdges_card
    _ = 19 * m := by simp [mul_comm]

theorem replicatedEdges_two (S : Finset E3) (m : ℕ) (t : ℝ)
    (e : Finset E3) (he : e ∈ replicatedEdges m t) :
    ((facets S).filter fun T => e ⊆ T).card ≤ 2 := by
  have hcard := (Finset.mem_filter.mp he).2
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hcard
  simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
    facets_through_pair_card_le_two S hpq

theorem image_face_injective (a : ℝ) {t : ℝ} (ht : 0 < t) :
    Function.Injective (fun F : Finset E3 => F.image (placed a t)) := by
  intro F G h
  exact (Finset.image_injective (placed_injective a ht)) h

theorem replicatedCell_disjoint {m : ℕ} {t : ℝ} (ht : 0 < t)
    (hsep : ∀ i j : Fin m, i ≠ j →
      Disjoint (axSolid.image (placed (i.val : ℝ) t))
        (axSolid.image (placed (j.val : ℝ) t)))
    (i j : Fin m × Fin 10) (hij : i ≠ j) :
    Disjoint (replicatedCell t i) (replicatedCell t j) := by
  by_cases hi : i.1 = j.1
  · have hk : i.2 ≠ j.2 := fun h => hij (Prod.ext hi h)
    unfold replicatedCell
    rw [hi]
    exact (Finset.disjoint_image (image_face_injective _ ht)).mpr
      (verticalCells_disjoint i.2 j.2 hk)
  · apply Finset.disjoint_left.mpr
    intro A hAi hAj
    obtain ⟨Fi, hFi, hAi'⟩ := Finset.mem_image.mp hAi
    obtain ⟨Fj, hFj, hAj'⟩ := Finset.mem_image.mp hAj
    have hFicard := (vertical_face_support i.2 hFi).2.1
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < Fi.card)
    have hpi : placed (i.1.val : ℝ) t p ∈ axSolid.image (placed (i.1.val : ℝ) t) :=
      Finset.mem_image_of_mem _ ((vertical_face_support i.2 hFi).1 hp)
    have hpA : placed (i.1.val : ℝ) t p ∈ A :=
      hAi' ▸ Finset.mem_image_of_mem _ hp
    rw [← hAj'] at hpA
    obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hpA
    have hpj : placed (i.1.val : ℝ) t p ∈ axSolid.image (placed (j.1.val : ℝ) t) :=
      heq ▸ Finset.mem_image_of_mem _ ((vertical_face_support j.2 hFj).1 hq)
    exact Finset.disjoint_left.mp (hsep i.1 j.1 hi) hpi hpj

theorem replicatedCell_subset_facets {m : ℕ} {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (S : Finset E3) (hS : IsPolyhedron S)
    (hfaces : ∀ i : Fin m, ∀ F ∈ verticalFaces,
      IsFace S (F.image (placed (i.val : ℝ) t)))
    (i : Fin m × Fin 10) : replicatedCell t i ⊆ facets S := by
  have hc : ∀ T ∈ replicatedCell t i, IsFace S T := by
    intro T hT
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hT
    exact hfaces i.1 F (mem_verticalFaces.mpr ⟨i.2, hF⟩)
  intro A hA
  exact mem_facets.mpr
    (placed_vertical_faces_are_facets S hS (i.1.val : ℝ) ht ht1 i.2 hc A hA)

theorem replicatedEdges_cross {m : ℕ} {t : ℝ} (ht : 0 < t)
    (S : Finset E3)
    (hsub : ∀ i : Fin m × Fin 10, replicatedCell t i ⊆ facets S)
    (i : Fin m × Fin 10) (A : Finset E3) (hA : A ∈ replicatedCell t i)
    (B : Finset E3) (hB : B ∈ facets S) (hBk : B ∉ replicatedCell t i)
    (p q : E3) (hpq : p ≠ q) (hpA : p ∈ A) (hqA : q ∈ A)
    (hpB : p ∈ B) (hqB : q ∈ B) : ({p, q} : Finset E3) ∈ replicatedEdges m t := by
  have he := placed_vertical_cross_pair_edge S (i.1.val : ℝ) ht i.2
    (fun T hT => mem_facets.mp (hsub i hT)) hA (mem_facets.mp hB) hBk
      hpq hpA hqA hpB hqB
  apply Finset.mem_filter.mpr
  constructor
  · exact Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, he⟩
  · simp [hpq]

end AntiDurer
