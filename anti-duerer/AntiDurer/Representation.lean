module

public import AntiDurer.FacetDimension
public import AntiDurer.GeometricBridge

public section

namespace AntiDurer

open Classical FlatDurer

theorem Supported.eq_of_hull_eq {S F G : Finset E3}
    (hF : Supported S F) (hG : Supported S G)
    (hull_eq : convexHull ℝ (F : Set E3) = convexHull ℝ (G : Set E3)) : F = G := by
  apply Finset.Subset.antisymm
  · intro p hp
    apply (hG.mem_hull_iff_of_mem (hF.2.1 hp)).mp
    rw [← hull_eq]
    exact subset_convexHull ℝ _ hp
  · intro p hp
    apply (hF.mem_hull_iff_of_mem (hG.2.1 hp)).mp
    rw [hull_eq]
    exact subset_convexHull ℝ _ hp

/-- All generators of a new representation on the given geometric face. -/
@[expose] noncomputable def rebaseFace (T F : Finset E3) : Finset E3 :=
  T.filter fun p => p ∈ convexHull ℝ (F : Set E3)

theorem rebaseFace_isFacet {S T F : Finset E3}
    (hull_eq : convexHull ℝ (S : Set E3) = convexHull ℝ (T : Set E3))
    (hF : IsFacet S F) :
    IsFacet T (rebaseFace T F) ∧
      convexHull ℝ (rebaseFace T F : Set E3) = convexHull ℝ (F : Set E3) := by
  obtain ⟨hexposed, hproper, hmax⟩ := hF.maximal_proper_exposed
  rw [hull_eq] at hexposed hproper hmax
  have hne : (convexHull ℝ (F : Set E3)).Nonempty := by
    obtain ⟨p, hp⟩ := hF.1.1
    exact ⟨p, subset_convexHull ℝ _ hp⟩
  obtain ⟨G, hG, hFG⟩ := exists_supported_of_isExposed hexposed hne
  have hGfacet : IsFacet T G := by
    apply isFacet_of_maximal_proper_exposed hG
    · simpa only [← hFG] using hproper
    · simpa only [← hFG] using hmax
  have heq : rebaseFace T F = G := by
    ext p
    simp only [rebaseFace, Finset.mem_filter]
    constructor
    · rintro ⟨hpT, hpF⟩
      exact (hG.mem_hull_iff_of_mem hpT).mp (hFG ▸ hpF)
    · intro hpG
      exact ⟨hG.2.1 hpG, hFG.symm ▸ subset_convexHull ℝ _ hpG⟩
  exact ⟨heq.symm ▸ hGfacet, by simpa only [heq] using hFG.symm⟩

theorem rebaseFace_twice {S T F : Finset E3}
    (hull_eq : convexHull ℝ (S : Set E3) = convexHull ℝ (T : Set E3))
    (hF : IsFacet S F) : rebaseFace S (rebaseFace T F) = F := by
  have hh := (rebaseFace_isFacet hull_eq hF).2
  ext p
  change p ∈ S.filter (fun q => q ∈ convexHull ℝ (rebaseFace T F : Set E3)) ↔ p ∈ F
  rw [Finset.mem_filter]
  rw [hh]
  constructor
  · rintro ⟨hpS, hpF⟩
    exact (hF.1.mem_hull_iff_of_mem hpS).mp hpF
  · intro hpF
    exact ⟨hF.1.2.1 hpF, subset_convexHull ℝ _ hpF⟩

/-- Facets depend on the convex hull, not on its finite generating set. -/
@[expose] noncomputable def facetsEquivOfHullEq {S T : Finset E3}
    (hull_eq : convexHull ℝ (S : Set E3) = convexHull ℝ (T : Set E3)) :
    {F // F ∈ facets S} ≃ {G // G ∈ facets T} where
  toFun F := ⟨rebaseFace T F.val,
    mem_facets.mpr (rebaseFace_isFacet hull_eq (mem_facets.mp F.property)).1⟩
  invFun G := ⟨rebaseFace S G.val,
    mem_facets.mpr (rebaseFace_isFacet hull_eq.symm (mem_facets.mp G.property)).1⟩
  left_inv F := Subtype.ext (rebaseFace_twice hull_eq (mem_facets.mp F.property))
  right_inv G := Subtype.ext (rebaseFace_twice hull_eq.symm (mem_facets.mp G.property))

theorem facetsEquivOfHullEq_hull {S T : Finset E3}
    (hull_eq : convexHull ℝ (S : Set E3) = convexHull ℝ (T : Set E3))
    (F : {F // F ∈ facets S}) :
    convexHull ℝ ((facetsEquivOfHullEq hull_eq F).val : Set E3) =
      convexHull ℝ (F.val : Set E3) :=
  (rebaseFace_isFacet hull_eq (mem_facets.mp F.property)).2

/-- Intersections of supported faces commute with taking the convex hull. -/
theorem Supported.convexHull_inter {S F G : Finset E3}
    (hF : Supported S F) (hG : Supported S G) :
    convexHull ℝ ((F ∩ G : Finset E3) : Set E3) =
      convexHull ℝ (F : Set E3) ∩ convexHull ℝ (G : Set E3) := by
  obtain ⟨_, hFS, n, b, honF, hltF⟩ := hF
  obtain ⟨_, hGS, m, c, honG, hltG⟩ := hG
  have hon : ∀ p ∈ F ∩ G, inner ℝ (n + m) p = b + c := by
    intro p hp
    rw [inner_add_left, honF p (Finset.mem_inter.mp hp).1,
      honG p (Finset.mem_inter.mp hp).2]
  have hlt : ∀ p ∈ S, p ∉ F ∩ G → inner ℝ (n + m) p < b + c := by
    intro p hp hpFG
    rw [inner_add_left]
    by_cases hpF : p ∈ F
    · have hpG : p ∉ G := fun h => hpFG (Finset.mem_inter.mpr ⟨hpF, h⟩)
      rw [honF p hpF]
      linarith [hltG p hp hpG]
    · exact add_lt_add_of_lt_of_le (hltF p hp hpF) (supported_le honG hltG p hp)
  rw [supported_hull_eq_inter (Finset.inter_subset_left.trans hFS) (n + m) (b + c) hon hlt,
    supported_hull_eq_inter hFS n b honF hltF,
    supported_hull_eq_inter hGS m c honG hltG]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, heq⟩
    rw [inner_add_left] at heq
    have hn := inner_le_on_convexHull S n b (supported_le honF hltF) x hx
    have hm := inner_le_on_convexHull S m c (supported_le honG hltG) x hx
    exact ⟨⟨hx, by linarith⟩, ⟨hx, by linarith⟩⟩
  · rintro ⟨⟨hx, hn⟩, ⟨_, hm⟩⟩
    exact ⟨hx, by rw [inner_add_left, hn, hm]⟩

end AntiDurer
