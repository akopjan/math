module

public import AntiDurer.ReplicatedGeometry
public import AntiDurer.FiniteBlock

public section

/-! # A linear bound for the finite generating sets of the replicated hulls -/

namespace AntiDurer

open Classical FlatDurer FlatDurer.AllAxes AntiDurerEmbedding

theorem isFace_restrict {S T F : Finset E3} (hF : IsFace S F)
    (hTS : T ⊆ S) (hFT : F ⊆ T) : IsFace T F := by
  obtain ⟨_, hcard, n, b, hon, hlt⟩ := hF
  exact ⟨hFT, hcard, n, b, hon, fun p hp hpF => hlt p (hTS hp) hpF⟩

theorem copies_mono (m : ℕ) (t : ℝ) {V W : Finset E3} (hVW : V ⊆ W) :
    copies m V t ⊆ copies m W t := by
  intro p hp
  obtain ⟨i, hi, hp⟩ := Finset.mem_biUnion.mp hp
  exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.image_mono _ hVW hp⟩

theorem copies_card_le (m : ℕ) (V : Finset E3) (t : ℝ) :
    (copies m V t).card ≤ V.card * m := by
  calc
    (copies m V t).card ≤
        ∑ i : Fin m, (V.image (placed (i.val : ℝ) t)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin m, V.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = V.card * m := by simp [mul_comm]

theorem finiteBlock_copies_card (m : ℕ) (t : ℝ) :
    (copies m finiteBlock t).card ≤ 715 * m :=
  (copies_card_le m finiteBlock t).trans (Nat.mul_le_mul_right m finiteBlock_card)

theorem finiteBlock_copies_faces {m : ℕ} {t : ℝ}
    (hfaces : ∀ i : Fin m, ∀ F ∈ verticalFaces,
      IsFace (copies m axSolid t) (F.image (placed (i.val : ℝ) t))) :
    ∀ i : Fin m, ∀ F ∈ verticalFaces,
      IsFace (copies m finiteBlock t) (F.image (placed (i.val : ℝ) t)) := by
  intro i F hF
  apply isFace_restrict (hfaces i F hF)
    (copies_mono m t finiteBlock_subset_axSolid)
  intro p hp
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
    Finset.image_mono _ (verticalFaces_subset_finiteBlock F hF) hp⟩

/-- The same placement parameter used for the original base preserves every
protected triangular facet of the smaller base. -/
theorem compact_witness_geometry (n : ℕ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      (∀ i j : Fin (n + 1), i ≠ j →
        Disjoint (axSolid.image (placed (i.val : ℝ) t))
          (axSolid.image (placed (j.val : ℝ) t))) ∧
      IsPolyhedron (copies (n + 1) finiteBlock t) ∧
      (∀ i : Fin (n + 1), ∀ F ∈ verticalFaces,
        IsFace (copies (n + 1) finiteBlock t) (F.image (placed (i.val : ℝ) t))) ∧
      (copies (n + 1) finiteBlock t).card ≤ 715 * (n + 1) := by
  obtain ⟨normal, offset, hsub0, hcard0, hup, hon, hlt⟩ := exists_vertical_functionals
  obtain ⟨t, ht, ht1, hsep, _, hfaces⟩ :=
    replicate_supporting_faces_full (n + 1) (by omega) axSolid verticalFaces normal offset
      axSolid_has_interior hsub0 hcard0 hon hlt hup
  exact ⟨t, ht, ht1, hsep,
    copies_has_interior (0 : Fin (n + 1)) finiteBlock ht finiteBlock_has_interior,
    finiteBlock_copies_faces hfaces, finiteBlock_copies_card (n + 1) t⟩

end AntiDurer
