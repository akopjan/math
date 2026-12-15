module

public import FlatDurer.Nets.Layout
public import FlatDurer.Nets.Strict
public import FlatDurer.Nets.Pairs
public import FlatDurer.Final

public section

/-!
# The 276-vertex solid has a strict net; its squeezes by `0 < s ≤ 2⁻³²⁷⁶⁸` have no net

`final_solid_hasNet`: the development `netMap` of `Nets/Layout.lean` is a net of the faces of the
solid itself (`s = 1`).  `final_solid_hasStrictNet`: it is a strict net, that is, two tiles meet only
in a common hinge edge or a common corner of the cut surface (`net_strict`, from
`Nets/Strict.lean`).  `final_squeezingDestroysNets` combines it with the fixed-axis theorem.
-/

namespace FlatDurer
namespace Nets

theorem pairwise_of_tails' :
    ∀ l : List NRec, l.tails.all pairHead = true → l.Pairwise fun A B => pairOK (decR A) (decR B) = true
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    rw [List.tails_cons, List.all_cons, Bool.and_eq_true] at h
    exact List.pairwise_cons.2 ⟨fun B hB => List.all_eq_true.1 h.1 B hB, pairwise_of_tails' l h.2⟩

theorem recList_pairwise : recList.Pairwise fun A B => pairOK (decR A) (decR B) = true :=
  pairwise_of_tails' recList pairs_ok

theorem recList_len : recList.length = 548 := tables_length.2.2.2.2.2.2

theorem decR_recList {g : ℕ} (hg : g < 548) :
    decR (recList[g]'(by rw [recList_len]; exact hg)) = recOf g := by
  have h := List.all_eq_true.1 recOK_all g (List.mem_range.2 hg)
  rw [recOK, List.getElem?_eq_getElem (show g < recList.length by rw [recList_len]; exact hg)] at h
  simpa using h

theorem pairOK_faces {g g' : ℕ} (hgg : g < g') (hg' : g' < 548) :
    pairOK (recOf g) (recOf g') = true := by
  have hp := List.pairwise_iff_getElem.1 recList_pairwise g g'
    (by rw [recList_len]; omega) (by rw [recList_len]; exact hg') hgg
  rwa [decR_recList (by omega), decR_recList hg'] at hp

theorem net_noOverlap : ¬ Overlaps (allFaces 1) netMap := by
  rintro ⟨T, hT, T', hT', hne, hI⟩
  obtain ⟨g, hg, rfl⟩ := mem_allFaces_iff.1 hT
  obtain ⟨g', hg', rfl⟩ := mem_allFaces_iff.1 hT'
  rcases lt_trichotomy g g' with h | rfl | h
  · exact disjoint_of_pairOK hg hg' (pairOK_faces h hg') hI
  · exact hne rfl
  · rw [Set.inter_comm] at hI
    exact disjoint_of_pairOK hg' hg (pairOK_faces h hg) hI

/-- Two different tiles meet only within the images of the corners that their faces share as
corners of the cut surface. -/
theorem net_strict : ∀ T ∈ allFaces 1, ∀ T' ∈ allFaces 1, T ≠ T' →
    tile netMap T ∩ tile netMap T' ⊆
      convexHull ℝ (netMap T '' {p : E3 | p ∈ T ∧ p ∈ T' ∧ SameCorner (allFaces 1) netMap p T T'}) := by
  intro T hT T' hT' hne
  obtain ⟨g, hg, rfl⟩ := mem_allFaces_iff.1 hT
  obtain ⟨g', hg', rfl⟩ := mem_allFaces_iff.1 hT'
  have hgg : g ≠ g' := fun e => hne (by rw [e])
  have hm : tile netMap (faceSet 1 (faceAt g)) ∩ tile netMap (faceSet 1 (faceAt g')) ⊆
      convexHull ℝ (sharedPos g g') := by
    rcases lt_or_gt_of_ne hgg with h | h
    · exact meet_of_pairOK hg hg' (pairOK_faces h hg')
    · rw [Set.inter_comm, sharedPos_comm]
      exact meet_of_pairOK hg' hg (pairOK_faces h hg)
  refine hm.trans (convexHull_mono ?_)
  rintro x ⟨i, hi, hi', rfl⟩
  obtain ⟨a, ha, rfl⟩ := id_corner hg hi
  obtain ⟨b, hb, e⟩ := id_corner hg' hi'
  obtain ⟨rfl, hs⟩ := same_corner hg hg' ha hb e
  exact ⟨spt a, ⟨tmem_face ha, tmem_face hb, hs⟩, netMap_face hg (tmem_lt hg ha)⟩

theorem faces_solid : faces solid = allFaces 1 := by
  have := geom_faces_squeezed (s := 1) one_pos
  rwa [Final.squeezed_one'] at this

/-- **The solid has a net** (without squeeze). -/
theorem final_solid_hasNet : ∃ φ, IsNet (faces solid) φ := by
  rw [faces_solid]
  exact ⟨netMap, net_isDevelopment, net_isConnected, net_noOverlap⟩

/-- **The solid has a strict net** (without squeeze): the layout is one-to-one on the cut surface. -/
theorem final_solid_hasStrictNet : ∃ φ, IsStrictNet (faces solid) φ := by
  rw [faces_solid]
  exact ⟨netMap, ⟨net_isDevelopment, net_isConnected, net_noOverlap⟩, net_strict⟩

/-- **Squeezing can destroy nets** (statement of `Challenge.lean`). -/
theorem final_squeezingDestroysNets :
    ∃ S : Finset E3, S.card = 276 ∧ (∀ p ∈ S, ∀ i, ∃ q : ℚ, p i = (q : ℝ)) ∧
      IsTriangulatedPolytope S ∧ (faces S).card = 548 ∧ (∃ φ, IsStrictNet (faces S) φ) ∧
      ∀ s : ℝ, 0 < s → s ≤ (1 / 2 : ℝ) ^ 32768 →
        IsTriangulatedPolytope (squeezed S e₃ s) ∧ HasNoNet (faces (squeezed S e₃ s)) := by
  refine ⟨solid, Reduction.red_solid_card, Reduction.red_solid_rational, ?_, ?_, final_solid_hasStrictNet,
    fun s hs0 hs => ⟨geom_squeezed_isTriangulatedPolytope hs0, ?_⟩⟩
  · have := geom_squeezed_isTriangulatedPolytope (s := 1) one_pos
    rwa [Final.squeezed_one'] at this
  · have := geom_faces_squeezed_card (s := 1) one_pos
    rwa [Final.squeezed_one'] at this
  · rw [geom_faces_squeezed hs0]
    exact Final.allFaces_hasNoNet' hs0 hs

end Nets
end FlatDurer
