module

public import AntiDurer.TriangleFacet
public import AntiDurer.Similarity
public import FlatDurer.Analysis.Heights
public import FlatDurer.AllAxes.Proof_facesConnected_of_isConnected_gen

public section

/-!
# Template triangles and their boundary in an arbitrary convex hull

The finite template is a triangulated disk.  Every edge incident with an
interior template row has two template faces.  If all template triangles
survive as facets, an outside facet can therefore meet the template along
an edge only between its three corner rows.
-/

namespace AntiDurer

open Classical FlatDurer FlatDurer.AllAxes FlatDurer.Analysis

theorem template_pair_independent {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) :
    LinearIndependent ℝ ![tVec f.2.1 - tVec f.1, tVec f.2.2 - tVec f.1] := by
  have hDq := det2_face_ne hf
  simp only [det2, sub2] at hDq
  have hDr :
      (((tP f.2.1).1 : ℝ) - ((tP f.1).1 : ℝ)) *
          (((tP f.2.2).2 : ℝ) - ((tP f.1).2 : ℝ)) -
        (((tP f.2.1).2 : ℝ) - ((tP f.1).2 : ℝ)) *
          (((tP f.2.2).1 : ℝ) - ((tP f.1).1 : ℝ)) ≠ 0 := by
    exact_mod_cast hDq
  apply pair_independent_of_coordinate_minor
  simpa [tVec] using hDr

theorem cellPt_pair_independent (o : E3) (L : E3 →ₗ[ℝ] E3)
    (hL : Function.Injective L) {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) :
    LinearIndependent ℝ ![cellPt o L f.2.1 - cellPt o L f.1,
      cellPt o L f.2.2 - cellPt o L f.1] := by
  have h := (template_pair_independent hf).map_injOn L hL.injOn
  have he : ![cellPt o L f.2.1 - cellPt o L f.1,
        cellPt o L f.2.2 - cellPt o L f.1] =
      L ∘ ![tVec f.2.1 - tVec f.1, tVec f.2.2 - tVec f.1] := by
    funext i
    fin_cases i <;> simp [cellPt, map_sub]
  rw [he]
  exact h

/-- A nondegenerate affinely placed template triangle that is supported in a
three-dimensional hull is a genuine facet of that hull. -/
theorem template_isFacet_of_injective
    (S : Finset E3) (hS : IsPolyhedron S) (o : E3) (L : E3 →ₗ[ℝ] E3)
    (hL : Function.Injective L) {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces)
    (hface : IsFace S (genCellFaceSet (cellPt o L) f)) :
    IsFacet S (genCellFaceSet (cellPt o L) f) := by
  exact isFacet_of_isFace_independent hS hface
    (p := cellPt o L f.1) (q := cellPt o L f.2.1) (r := cellPt o L f.2.2)
    (by simp [genCellFaceSet]) (by simp [genCellFaceSet]) (by simp [genCellFaceSet])
    (cellPt_pair_independent o L hL hf)

theorem template_isFacet_of_goodCellMap
    (S : Finset E3) (hS : IsPolyhedron S) (o : E3) (L : E3 →ₗ[ℝ] E3)
    {ε τ : ℝ} (hL : GoodCellMap L ε τ) {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces)
    (hface : IsFace S (genCellFaceSet (cellPt o L) f)) :
    IsFacet S (genCellFaceSet (cellPt o L) f) :=
  template_isFacet_of_injective S hS o L (goodCellMap_injective hL) hf hface

theorem tEdgeB_of_same_face {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces)
    {u v : ℕ} (hu : tmem u f) (hv : tmem v f) (huv : u ≠ v) :
    tEdgeB u v = true := by
  unfold tEdgeB
  apply List.any_eq_true.mpr
  refine ⟨f, hf, ?_⟩
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp_all

theorem edgeFacts_faces_ne {u v : ℕ} (h : EdgeFacts u v) :
    leftFace u v ≠ leftFace v u := by
  intro heq
  have hthird : tmem (succIn v (leftFace u v)) (leftFace u v) := by
    unfold succIn
    split_ifs <;> simp [tmem]
  have htrue := (tmemB_iff _ _).mpr hthird
  have hfalse := h.thirdL
  rw [← heq, htrue] at hfalse
  contradiction

/-- An external facet can share an edge with a retained template only along
one of the three pairs of corner rows. -/
theorem template_cross_pair_corners
    (S : Finset E3) (qrow : ℕ → E3)
    (hrow : ∀ i, i < 71 → ∀ j, j < 71 → qrow i = qrow j → i = j)
    (hfacets : ∀ T ∈ genCellFaces qrow, IsFacet S T)
    {A B : Finset E3} (hA : A ∈ genCellFaces qrow) (hB : IsFacet S B)
    (hBnot : B ∉ genCellFaces qrow) {p q : E3} (hpq : p ≠ q)
    (hpA : p ∈ A) (hqA : q ∈ A) (hpB : p ∈ B) (hqB : q ∈ B) :
    ∃ r s : ℕ, r < 3 ∧ s < 3 ∧ r ≠ s ∧ p = qrow r ∧ q = qrow s := by
  obtain ⟨f, hf, rfl⟩ := axr_mem_genCellFaces.mp hA
  obtain ⟨u, hu, rfl⟩ := axr_point_of_mem hpA
  obtain ⟨v, hv, rfl⟩ := axr_point_of_mem hqA
  have huv : u ≠ v := fun h => hpq (by rw [h])
  have hsmall : u < 3 ∧ v < 3 := by
    by_contra hsmall
    have hlarge : 3 ≤ u ∨ 3 ≤ v := by omega
    have hedge : tEdgeB u v = true := tEdgeB_of_same_face hf hu hv huv
    have hint : tIntEdgeB u v = true := by
      simp only [tIntEdgeB, hedge, Bool.true_and, Bool.not_eq_true',
        Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
      exact hlarge
    have hE : EdgeFacts u v := edgeFacts_of_int hint
    let TL := genCellFaceSet qrow (leftFace u v)
    let TR := genCellFaceSet qrow (leftFace v u)
    have hTLmem : TL ∈ genCellFaces qrow := axr_genCellFaceSet_mem hE.memL
    have hTRmem : TR ∈ genCellFaces qrow := axr_genCellFaceSet_mem hE.memR
    have hTL : IsFacet S TL := hfacets _ hTLmem
    have hTR : IsFacet S TR := hfacets _ hTRmem
    have hLR : TL ≠ TR := by
      intro h
      exact edgeFacts_faces_ne hE (axr_genCellFaceSet_inj hrow hE.memL hE.memR h)
    have hLB : TL ≠ B := fun h => hBnot (h ▸ hTLmem)
    have hRB : TR ≠ B := fun h => hBnot (h ▸ hTRmem)
    have huL : qrow u ∈ TL := axr_point_mem (tmem_of_hasDEdge hE.dL).1
    have hvL : qrow v ∈ TL := axr_point_mem (tmem_of_hasDEdge hE.dL).2
    have huR : qrow u ∈ TR := axr_point_mem (tmem_of_hasDEdge hE.dR).2
    have hvR : qrow v ∈ TR := axr_point_mem (tmem_of_hasDEdge hE.dR).1
    exact no_three_facets_through_pair (S := S) ![TL, TR, B]
      (fun i => by fin_cases i <;> simp_all)
      (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
      hpq (fun i => by fin_cases i <;> simp_all)
      (fun i => by fin_cases i <;> simp_all)
  exact ⟨u, v, hsmall.1, hsmall.2, huv, rfl, rfl⟩

end AntiDurer
