module

public import AntiDurer.Representation
public import AntiDurer.RigidSheets

public section

namespace AntiDurer

open FlatDurer

/-- Transfer a partition into affine sheets along equality of convex hulls.
The geometric transfer of each individual sheet is an explicit premise. -/
theorem hasAtMostSheets_of_hull_eq_of_affineSheet_transport
    {S T : Finset E3} {n : ℕ}
    (hull_eq : convexHull ℝ (S : Set E3) = convexHull ℝ (T : Set E3))
    (htransport : ∀ C : Finset (Finset E3), C ⊆ facets S →
      Nonempty (AffineSheet C) → Nonempty (AffineSheet (C.image (rebaseFace T))))
    (hS : HasAtMostSheets S n) : HasAtMostSheets T n := by
  classical
  obtain ⟨k, hk, part, hne, hsub, hdisj, hcover, ⟨layout⟩⟩ :=
    hasAtMostSheets_iff_affineSheets.mp hS
  apply hasAtMostSheets_iff_affineSheets.mpr
  refine ⟨k, hk, fun i => (part i).image (rebaseFace T), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hne i).image (rebaseFace T)
  · intro i G hG
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hG
    exact mem_facets.mpr (rebaseFace_isFacet hull_eq (mem_facets.mp (hsub i hF))).1
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro G hGi hGj
    obtain ⟨F, hFi, hFG⟩ := Finset.mem_image.mp hGi
    obtain ⟨F', hF'j, hF'G⟩ := Finset.mem_image.mp hGj
    have hFF' : F = F' := by
      calc
        F = rebaseFace S (rebaseFace T F) :=
          (rebaseFace_twice hull_eq (mem_facets.mp (hsub i hFi))).symm
        _ = rebaseFace S (rebaseFace T F') :=
          congrArg (rebaseFace S) (hFG.trans hF'G.symm)
        _ = F' := rebaseFace_twice hull_eq (mem_facets.mp (hsub j hF'j))
    exact Finset.disjoint_left.mp (hdisj i j hij) hFi (hFF'.symm ▸ hF'j)
  · intro G hG
    have hF : rebaseFace S G ∈ facets S :=
      mem_facets.mpr (rebaseFace_isFacet hull_eq.symm (mem_facets.mp hG)).1
    obtain ⟨i, hi⟩ := hcover _ hF
    exact ⟨i, Finset.mem_image.mpr
      ⟨rebaseFace S G, hi, rebaseFace_twice hull_eq.symm (mem_facets.mp hG)⟩⟩
  · exact ⟨fun i => Classical.choice (htransport (part i) (hsub i) ⟨layout i⟩)⟩

end AntiDurer
