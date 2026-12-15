module

public import AntiDurer.Representation
public import AntiDurer.Incidence

public section

namespace AntiDurer

open Classical FlatDurer

theorem Supported.inter {S F G : Finset E3}
    (hF : Supported S F) (hG : Supported S G) (hne : (F ∩ G).Nonempty) :
    Supported S (F ∩ G) := by
  obtain ⟨_, hFS, n, b, honF, hltF⟩ := hF
  obtain ⟨_, hGS, m, c, honG, hltG⟩ := hG
  refine ⟨hne, Finset.inter_subset_left.trans hFS, n + m, b + c, ?_, ?_⟩
  · intro p hp
    rw [inner_add_left, honF p (Finset.mem_inter.mp hp).1,
      honG p (Finset.mem_inter.mp hp).2]
  · intro p hp hpFG
    rw [inner_add_left]
    by_cases hpF : p ∈ F
    · have hpG : p ∉ G := fun h => hpFG (Finset.mem_inter.mpr ⟨hpF, h⟩)
      rw [honF p hpF]
      linarith [hltG p hp hpG]
    · exact add_lt_add_of_lt_of_le (hltF p hp hpF) (supported_le honG hltG p hp)

/-- Distinct facets meet along a line whenever they have two common points. -/
theorem facet_inter_collinear {S F G : Finset E3}
    (hF : IsFacet S F) (hG : IsFacet S G) (hFG : F ≠ G)
    {p q : E3} (hpq : p ≠ q) (hp : p ∈ F ∩ G) (hq : q ∈ F ∩ G)
    {r : E3} (hr : r ∈ F ∩ G) :
    ∃ a : ℝ, r = AffineMap.lineMap p q a := by
  have hnot : ¬ LinearIndependent ℝ ![q - p, r - p] := by
    intro hind
    have hinter := hF.1.inter hG.1 ⟨p, hp⟩
    have hproper : F ∩ G ≠ S := by
      intro heq
      apply hF.2.1
      apply Finset.Subset.antisymm hF.1.2.1
      rw [← heq]
      exact Finset.inter_subset_left
    have hfac := isFacet_of_supported_independent hinter hproper hp hq hr hind
    have h1 := facet_eq_of_subset hfac hF Finset.inter_subset_left
    have h2 := facet_eq_of_subset hfac hG Finset.inter_subset_right
    exact hFG (h1.symm.trans h2)
  have hnot' : ¬ LinearIndependent ℝ ![r - p, q - p] := by
    intro h
    exact hnot (LinearIndependent.pair_symm_iff.mp h)
  have hqp : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hex : ∃ a : ℝ, a • (q - p) = r - p := by
    by_contra hn
    apply hnot'
    apply linearIndependent_fin2.mpr
    exact ⟨hqp, fun a ha => hn ⟨a, ha⟩⟩
  obtain ⟨a, ha⟩ := hex
  refine ⟨a, ?_⟩
  rw [AffineMap.lineMap_apply_module', ha, sub_add_cancel]

/-- Affine maps agreeing on two common facet points agree on the whole shared edge. -/
theorem affine_maps_agree_on_facet_inter {S F G : Finset E3}
    (hF : IsFacet S F) (hG : IsFacet S G) (hFG : F ≠ G)
    (f g : E3 →ᵃ[ℝ] E2) {p q : E3} (hpq : p ≠ q)
    (hp : p ∈ F ∩ G) (hq : q ∈ F ∩ G)
    (hfp : f p = g p) (hfq : f q = g q) :
    ∀ r ∈ convexHull ℝ (F : Set E3) ∩ convexHull ℝ (G : Set E3),
      f r = g r := by
  have heq : Set.EqOn f g (F ∩ G : Finset E3) := by
    intro r hr
    obtain ⟨a, rfl⟩ := facet_inter_collinear hF hG hFG hpq hp hq hr
    rw [f.apply_lineMap, g.apply_lineMap, hfp, hfq]
  intro r hr
  rw [← hF.1.convexHull_inter hG.1] at hr
  exact AffineMap.eqOn_affineSpan heq (convexHull_subset_affineSpan _ hr)

theorem exists_pair_of_convexHull_pair (C : Finset E3) {p q : E3}
    (hp : p ∈ convexHull ℝ (C : Set E3))
    (hq : q ∈ convexHull ℝ (C : Set E3)) (hpq : p ≠ q) :
    ∃ r s : E3, r ≠ s ∧ r ∈ C ∧ s ∈ C := by
  obtain ⟨r, hr⟩ := convexHull_nonempty_iff.mp ⟨p, hp⟩
  by_contra h
  have hC : (C : Set E3) ⊆ {r} := by
    intro s hs
    by_contra hsr
    exact h ⟨r, s, by simpa only [Set.mem_singleton_iff, ne_eq, eq_comm] using hsr,
      hr, hs⟩
  have hsub := convexHull_mono (𝕜 := ℝ) hC
  rw [convexHull_singleton] at hsub
  exact hpq ((hsub hp).trans (hsub hq).symm)

/-- A geometric hinge persists after changing the finite generating set. -/
theorem hinged_rebase_of_ne {S T A B : Finset E3}
    (hull_eq : convexHull ℝ (S : Set E3) = convexHull ℝ (T : Set E3))
    (hA : IsFacet S A) (hB : IsFacet S B) (hAB : A ≠ B)
    (f g : E3 →ᵃ[ℝ] E2)
    (hhinge : ∃ p q : E3, p ≠ q ∧ p ∈ A ∧ q ∈ A ∧ p ∈ B ∧ q ∈ B ∧
      f p = g p ∧ f q = g q) :
    ∃ p q : E3, p ≠ q ∧ p ∈ rebaseFace T A ∧ q ∈ rebaseFace T A ∧
      p ∈ rebaseFace T B ∧ q ∈ rebaseFace T B ∧ f p = g p ∧ f q = g q := by
  obtain ⟨p, q, hpq, hpA, hqA, hpB, hqB, hfp, hfq⟩ := hhinge
  obtain ⟨hA', hhA⟩ := rebaseFace_isFacet hull_eq hA
  obtain ⟨hB', hhB⟩ := rebaseFace_isFacet hull_eq hB
  have hh : convexHull ℝ ((rebaseFace T A ∩ rebaseFace T B : Finset E3) : Set E3) =
      convexHull ℝ (A : Set E3) ∩ convexHull ℝ (B : Set E3) := by
    rw [hA'.1.convexHull_inter hB'.1, hhA, hhB]
  have hp : p ∈ convexHull ℝ
      ((rebaseFace T A ∩ rebaseFace T B : Finset E3) : Set E3) := by
    rw [hh]
    exact ⟨subset_convexHull ℝ _ hpA, subset_convexHull ℝ _ hpB⟩
  have hq : q ∈ convexHull ℝ
      ((rebaseFace T A ∩ rebaseFace T B : Finset E3) : Set E3) := by
    rw [hh]
    exact ⟨subset_convexHull ℝ _ hqA, subset_convexHull ℝ _ hqB⟩
  obtain ⟨r, s, hrs, hr, hs⟩ := exists_pair_of_convexHull_pair _ hp hq hpq
  have heq := affine_maps_agree_on_facet_inter hA hB hAB f g hpq
    (Finset.mem_inter.mpr ⟨hpA, hpB⟩) (Finset.mem_inter.mpr ⟨hqA, hqB⟩) hfp hfq
  refine ⟨r, s, hrs, (Finset.mem_inter.mp hr).1, (Finset.mem_inter.mp hs).1,
    (Finset.mem_inter.mp hr).2, (Finset.mem_inter.mp hs).2, ?_, ?_⟩
  · apply heq r
    rw [← hh]
    exact subset_convexHull ℝ _ hr
  · apply heq s
    rw [← hh]
    exact subset_convexHull ℝ _ hs

end AntiDurer
