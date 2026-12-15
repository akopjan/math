module

public import AntiDurer.Minimum
public import AntiDurer.TriangleFacet
public import FlatDurer.AllAxes.FaceList
public import Mathlib.Topology.Connected.Clopen

public section

/-!
# Agreement with the original triangulated-polytope definitions

This module checks that the facet and sheet definitions used in the
amplification theorem specialize to the definitions in `FlatDurer.Defs`.
-/

namespace AntiDurer

open FlatDurer

theorem exists_facet_superset {S F : Finset E3}
    (hF : Supported S F) (hproper : F ≠ S) :
    ∃ G : Finset E3, IsFacet S G ∧ F ⊆ G := by
  classical
  let C := S.powerset.filter fun G => Supported S G ∧ G ≠ S ∧ F ⊆ G
  have hFC : F ∈ C := by
    simp only [C, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hF.2.1, hF, hproper, Finset.Subset.refl _⟩
  obtain ⟨G, hGC, hmax⟩ := Finset.exists_max_image C Finset.card ⟨F, hFC⟩
  have hG := (Finset.mem_filter.mp hGC).2
  refine ⟨G, ⟨hG.1, hG.2.1, ?_⟩, hG.2.2⟩
  intro H hH hHproper hGH
  apply Finset.eq_of_subset_of_card_le hGH
  apply hmax H
  simp only [C, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hH.2.1, hH, hHproper, hG.2.2.trans hGH⟩

theorem isFace_of_isFacet_triangulated {S F : Finset E3}
    (hS : IsTriangulatedPolytope S) (hF : IsFacet S F) : IsFace S F := by
  classical
  obtain ⟨hne, hFS, n, b, hon, hlt⟩ := hF.1
  have hcard : (0 : ℝ) < F.card := by
    exact_mod_cast Finset.card_pos.mpr hne
  have hn : n ≠ 0 := by
    intro hn
    have hnot : ¬ S ⊆ F := fun h => hF.2.1 (Finset.Subset.antisymm hFS h)
    obtain ⟨q, hqS, hqF⟩ := Finset.not_subset.mp hnot
    obtain ⟨p, hp⟩ := hne
    have h1 := hon p hp
    have h2 := hlt q hqS hqF
    simp only [hn, inner_zero_left] at h1 h2
    linarith
  let g : E3 := (F.card : ℝ)⁻¹ • ∑ p ∈ F, p
  have hgF : g ∈ convexHull ℝ (F : Set E3) := by
    rw [Finset.mem_convexHull']
    refine ⟨fun _ => (F.card : ℝ)⁻¹, fun _ _ => by positivity, ?_, ?_⟩
    · rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
    · simp only [g, Finset.smul_sum]
  have hgS : g ∈ convexHull ℝ (S : Set E3) := convexHull_mono hFS hgF
  have hgb : inner ℝ n g = b := by
    simp only [g, real_inner_smul_right, inner_sum]
    rw [Finset.sum_congr rfl hon, Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hgfront : g ∈ frontier (convexHull ℝ (S : Set E3)) := by
    refine ⟨subset_closure hgS, ?_⟩
    intro hint
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior g hint
    have hnpos : 0 < ‖n‖ := norm_pos_iff.mpr hn
    let y : E3 := g + (ε / (2 * ‖n‖)) • n
    have hy : y ∈ Metric.ball g ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [y, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity)]
      field_simp
      linarith
    have hyS := interior_subset (hball hy)
    have hle := AllAxes.hull_le (supported_le hon hlt) y hyS
    simp only [y, inner_add_right, real_inner_smul_right,
      hgb, real_inner_self_eq_norm_sq] at hle
    have hpos : 0 < ε / (2 * ‖n‖) * ‖n‖ ^ 2 := by positivity
    linarith
  obtain ⟨T, hT, hgT⟩ := hS.2.2 g hgfront
  obtain ⟨m, c, honT, hltT⟩ := hT.2.2
  have hgc : inner ℝ m g = c := by
    apply le_antisymm (AllAxes.hull_le (supported_le honT hltT) g hgS)
    have hge := AllAxes.hull_le (S := T) (n := -m) (b := -c)
      (fun q hq => by rw [inner_neg_left, honT q hq]) g hgT
    rw [inner_neg_left] at hge
    linarith
  have hFT : F ⊆ T := by
    intro p hp
    by_contra hpT
    have hsum : ∑ q ∈ F, inner ℝ m q = (F.card : ℝ) * c := by
      have hh := hgc
      simp only [g, real_inner_smul_right, inner_sum] at hh
      calc
        ∑ q ∈ F, inner ℝ m q =
            (F.card : ℝ) * ((F.card : ℝ)⁻¹ * ∑ q ∈ F, inner ℝ m q) := by
          rw [← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul]
        _ = (F.card : ℝ) * c := by rw [hh]
    have hstrict : ∑ q ∈ F, inner ℝ m q < ∑ q ∈ F, c :=
      Finset.sum_lt_sum (fun q hq => supported_le honT hltT q (hFS hq))
        ⟨p, hp, hltT p (hFS hp) hpT⟩
    rw [Finset.sum_const, nsmul_eq_mul, hsum] at hstrict
    exact (lt_irrefl _ hstrict)
  have hTne : T.Nonempty := Finset.card_pos.mp (by rw [hT.2.1]; omega)
  have heq := hF.2.2 T ⟨hTne, hT.1, m, c, honT, hltT⟩
    (three_points_ne_polyhedron hS.2.1 hT.2.1) hFT
  exact heq.symm ▸ hT

theorem isFacet_iff_isFace_triangulated {S F : Finset E3}
    (hS : IsTriangulatedPolytope S) : IsFacet S F ↔ IsFace S F := by
  constructor
  · exact isFace_of_isFacet_triangulated hS
  · intro hF
    have hne : F.Nonempty := Finset.card_pos.mp (by rw [hF.2.1]; omega)
    obtain ⟨G, hG, hFG⟩ := exists_facet_superset ⟨hne, hF.1, hF.2.2⟩
      (three_points_ne_polyhedron hS.2.1 hF.2.1)
    have hfaceG := isFace_of_isFacet_triangulated hS hG
    have heq : F = G := Finset.eq_of_subset_of_card_le hFG
      (by rw [hF.2.1, hfaceG.2.1])
    exact heq.symm ▸ hG

theorem facets_eq_faces_triangulated {S : Finset E3}
    (hS : IsTriangulatedPolytope S) : facets S = faces S := by
  classical
  ext F
  rw [mem_facets, AllAxes.mem_faces, isFacet_iff_isFace_triangulated hS]

theorem faces_nonempty_triangulated {S : Finset E3}
    (hS : IsTriangulatedPolytope S) : (faces S).Nonempty := by
  have hcompact := S.finite_toSet.isCompact_convexHull ℝ
  have hfront : (frontier (convexHull ℝ (S : Set E3))).Nonempty :=
    nonempty_frontier_iff.mpr ⟨hS.2.1.mono interior_subset, hcompact.ne_univ⟩
  obtain ⟨x, hx⟩ := hfront
  obtain ⟨T, hT, _⟩ := hS.2.2 x hx
  exact ⟨T, AllAxes.mem_faces.mpr hT⟩

theorem K_pos_of_facets_nonempty {S : Finset E3} (hne : (facets S).Nonempty) :
    0 < K S := by
  obtain ⟨F, hF⟩ := hne
  obtain ⟨k, hk, part, _, _, _, hcover, _⟩ := K_spec S
  obtain ⟨i, _⟩ := hcover F hF
  have hi := i.isLt
  omega

theorem net_facets_iff_K_eq_one {S : Finset E3} (hne : (facets S).Nonempty) :
    (∃ φ : Finset E3 → E3 → E2, IsNet (facets S) φ) ↔ K S = 1 := by
  constructor
  · rintro ⟨φ, hφ⟩
    have hle : K S ≤ 1 := K_le_of_hasAtMostSheets (by
      refine ⟨1, le_rfl, fun _ => facets S, (fun _ => hne), (fun _ => ?_), ?_, ?_, ?_⟩
      · exact Finset.Subset.refl _
      · intro i j hij
        exact (hij (Subsingleton.elim i j)).elim
      · intro F hF
        exact ⟨0, hF⟩
      · intro _
        exact ⟨φ, hφ⟩)
    have hpos := K_pos_of_facets_nonempty hne
    omega
  · intro hK
    obtain ⟨k, hk, part, _, hsub, _, hcover, hnets⟩ := K_spec S
    obtain ⟨F, hF⟩ := hne
    obtain ⟨i, _⟩ := hcover F hF
    have hk1 : k = 1 := by
      have hi := i.isLt
      omega
    have hpart : part i = facets S := by
      apply Finset.Subset.antisymm (hsub i)
      intro G hG
      obtain ⟨j, hj⟩ := hcover G hG
      have hji : j = i := by
        apply Fin.ext
        have hi := i.isLt
        have hj := j.isLt
        omega
      simpa only [hji] using hj
    simpa only [hpart] using hnets i

theorem net_faces_iff_K_eq_one_triangulated {S : Finset E3}
    (hS : IsTriangulatedPolytope S) :
    (∃ φ : Finset E3 → E3 → E2, IsNet (faces S) φ) ↔ K S = 1 := by
  rw [← facets_eq_faces_triangulated hS]
  apply net_facets_iff_K_eq_one
  rw [facets_eq_faces_triangulated hS]
  exact faces_nonempty_triangulated hS

end AntiDurer
