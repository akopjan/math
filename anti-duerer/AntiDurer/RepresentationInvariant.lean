module

public import AntiDurer.HingeTransport
public import AntiDurer.SheetPartition

public section

/-! # Rigid sheets and the minimum depend only on the convex hull -/

namespace AntiDurer

open FlatDurer

/-- Transport a rigid sheet to any other finite generating set of the same hull. -/
theorem rebase_affineSheet {S T : Finset E3}
    (hull_eq : convexHull ℝ (S : Set E3) = convexHull ℝ (T : Set E3))
    {C : Finset (Finset E3)} (hC : C ⊆ facets S) (layout : AffineSheet C) :
    Nonempty (AffineSheet (C.image (rebaseFace T))) := by
  classical
  let r : Finset E3 → Finset E3 := rebaseFace T
  let s : Finset E3 → Finset E3 := rebaseFace S
  let D : Finset (Finset E3) := C.image r
  have hInv : ∀ A ∈ C, s (r A) = A :=
    fun A hA => rebaseFace_twice hull_eq (mem_facets.mp (hC hA))
  have hInvMem : ∀ B ∈ D, s B ∈ C := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    simpa only [hInv A hA] using hA
  have hRight : ∀ B ∈ D, r (s B) = B := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    rw [hInv A hA]
  have hHull : ∀ B ∈ D,
      convexHull ℝ (B : Set E3) = convexHull ℝ (s B : Set E3) := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    rw [hInv A hA]
    exact (rebaseFace_isFacet hull_eq (mem_facets.mp (hC hA))).2
  have hInvNe : ∀ B ∈ D, ∀ B' ∈ D, B ≠ B' → s B ≠ s B' := by
    intro B hB B' hB' hne heq
    apply hne
    calc
      B = r (s B) := (hRight B hB).symm
      _ = r (s B') := congrArg r heq
      _ = B' := hRight B' hB'
  have lift_chain {A B : Finset E3}
      (h : Relation.ReflTransGen (fun X Y => X ∈ C ∧ Y ∈ C ∧ layout.uncut X Y) A B) :
      Relation.ReflTransGen
        (fun X Y => X ∈ D ∧ Y ∈ D ∧ X ≠ Y ∧ layout.uncut (s X) (s Y)) (r A) (r B) := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail B' B'' _ hstep ih =>
      by_cases heq : r B' = r B''
      · simpa only [heq] using ih
      · apply ih.tail
        refine ⟨Finset.mem_image_of_mem r hstep.1,
          Finset.mem_image_of_mem r hstep.2.1, heq, ?_⟩
        simpa only [hInv B' hstep.1, hInv B'' hstep.2.1] using hstep.2.2
  let newLayout : AffineSheet D :=
    { motion := fun B => layout.motion (s B)
      isometry_on_face := by
        intro B hB p hp q hq
        rw [hHull B hB] at hp hq
        exact layout.isometry_on_face (s B) (hInvMem B hB) p hp q hq
      uncut := fun B B' => B ≠ B' ∧ layout.uncut (s B) (s B')
      connected := by
        intro B hB B' hB'
        have hc := lift_chain (layout.connected (s B) (hInvMem B hB)
          (s B') (hInvMem B' hB'))
        simpa only [hRight B hB, hRight B' hB'] using hc
      shared_endpoints := by
        intro B hB B' hB' huncut
        have hpair := hinged_rebase_of_ne hull_eq
          (mem_facets.mp (hC (hInvMem B hB)))
          (mem_facets.mp (hC (hInvMem B' hB')))
          (hInvNe B hB B' hB' huncut.1)
          (layout.motion (s B)) (layout.motion (s B'))
          (layout.shared_endpoints (s B) (hInvMem B hB)
            (s B') (hInvMem B' hB') huncut.2)
        have hB_eq : rebaseFace T (s B) = B := hRight B hB
        have hB'_eq : rebaseFace T (s B') = B' := hRight B' hB'
        simpa only [hB_eq, hB'_eq] using hpair
      no_overlap := by
        intro B hB B' hB' hne hover
        apply layout.no_overlap (s B) (hInvMem B hB) (s B') (hInvMem B' hB')
          (hInvNe B hB B' hB' hne)
        simpa only [hHull B hB, hHull B' hB'] using hover }
  exact ⟨newLayout⟩

theorem hasAtMostSheets_of_hull_eq {S T : Finset E3} {n : ℕ}
    (hull_eq : convexHull ℝ (S : Set E3) = convexHull ℝ (T : Set E3))
    (hS : HasAtMostSheets S n) : HasAtMostSheets T n := by
  apply hasAtMostSheets_of_hull_eq_of_affineSheet_transport hull_eq ?_ hS
  intro C hC hLayout
  obtain ⟨layout⟩ := hLayout
  exact rebase_affineSheet hull_eq hC layout

theorem hasAtMostSheets_iff_of_hull_eq {S T : Finset E3} {n : ℕ}
    (hull_eq : convexHull ℝ (S : Set E3) = convexHull ℝ (T : Set E3)) :
    HasAtMostSheets S n ↔ HasAtMostSheets T n :=
  ⟨hasAtMostSheets_of_hull_eq hull_eq, hasAtMostSheets_of_hull_eq hull_eq.symm⟩

/-- The minimum is independent of the chosen finite generating set. -/
theorem K_eq_of_hull_eq {S T : Finset E3}
    (hull_eq : convexHull ℝ (S : Set E3) = convexHull ℝ (T : Set E3)) : K S = K T := by
  apply le_antisymm
  · exact K_le_of_hasAtMostSheets (hasAtMostSheets_of_hull_eq hull_eq.symm (K_spec T))
  · exact K_le_of_hasAtMostSheets (hasAtMostSheets_of_hull_eq hull_eq (K_spec S))

end AntiDurer
