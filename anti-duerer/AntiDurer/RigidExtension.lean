module

public import AntiDurer.GramExtension
public import AntiDurer.RigidAnchors
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

public section

/-!
# Distance-preserving finite configurations have rigid affine extensions

The affine extension is isometric on the affine span of the configuration.
No isometry from all of three-space into the plane is asserted.
-/

namespace AntiDurer

open FlatDurer

@[expose] noncomputable def affineAt (L : E3 →ₗ[ℝ] E2) (p : E3) (q : E2) : E3 →ᵃ[ℝ] E2 where
  toFun := fun x => q + L (x - p)
  linear := L
  map_vadd' x v := by
    change q + L (v + x - p) = L v + (q + L (x - p))
    have heq : v + x - p = v + (x - p) := by abel
    rw [heq, map_add]
    abel

@[simp] theorem affineAt_apply (L : E3 →ₗ[ℝ] E2) (p : E3) (q : E2) (x : E3) :
    affineAt L p q x = q + L (x - p) := rfl

/-- A distance-preserving map on a nonempty finite configuration extends affinely,
with its extension isometric on the whole affine span. -/
theorem finite_isometry_affine_extension
    (F : Finset E3) (hF : F.Nonempty) (ψ : E3 → E2)
    (hψ : ∀ p ∈ F, ∀ q ∈ F, dist (ψ p) (ψ q) = dist p q) :
    ∃ f : E3 →ᵃ[ℝ] E2, (∀ p ∈ F, f p = ψ p) ∧
      ∀ p ∈ affineSpan ℝ (F : Set E3), ∀ q ∈ affineSpan ℝ (F : Set E3),
        dist (f p) (f q) = dist p q := by
  classical
  obtain ⟨p, hp⟩ := hF
  let I : Type := {x : E3 // x ∈ F}
  let v : I → E3 := fun x => x.val - p
  let w : I → E2 := fun x => ψ x.val - ψ p
  have hGram : ∀ i j, inner ℝ (w i) (w j) = inner ℝ (v i) (v j) := by
    intro i j
    exact inner_sub_eq_of_dist_eq
      (hψ i.val i.property p hp) (hψ j.val j.property p hp)
      (hψ i.val i.property j.val j.property)
  obtain ⟨A, hA⟩ := AntiDurerGram.exists_span_linearIsometry_of_inner_eq v w hGram
  let U : Submodule ℝ E3 := Submodule.span ℝ (Set.range v)
  obtain ⟨L, hL⟩ := A.toLinearMap.exists_extend
  have hLA (x : U) : L (x : E3) = A x := LinearMap.congr_fun hL x
  have hU : U = vectorSpan ℝ (F : Set E3) := by
    have hrange : Set.range v = (fun x : E3 => x - p) '' (F : Set E3) := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.val, i.property, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    dsimp only [U]
    rw [hrange]
    simpa only [vsub_eq_sub] using (vectorSpan_eq_span_vsub_set_right ℝ hp).symm
  let f : E3 →ᵃ[ℝ] E2 := affineAt L p (ψ p)
  refine ⟨f, ?_, ?_⟩
  · intro x hx
    have hLx : L (x - p) = ψ x - ψ p :=
      (hLA ⟨v ⟨x, hx⟩, Submodule.subset_span (Set.mem_range_self (⟨x, hx⟩ : I))⟩).trans
        (hA ⟨x, hx⟩)
    change ψ p + L (x - p) = ψ x
    rw [hLx]
    abel
  · intro x hx y hy
    have hxy : x - y ∈ U := by
      rw [hU]
      simpa only [vsub_eq_sub] using
        vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hx hy
    have hdiff : f x - f y = L (x - y) := by
      change (ψ p + L (x - p)) - (ψ p + L (y - p)) = L (x - y)
      calc
        _ = L (x - p) - L (y - p) := by abel
        _ = L ((x - p) - (y - p)) := (map_sub L _ _).symm
        _ = L (x - y) := by rw [sub_sub_sub_cancel_right]
    calc
      dist (f x) (f y) = ‖L (x - y)‖ := by rw [dist_eq_norm, hdiff]
      _ = ‖A ⟨x - y, hxy⟩‖ := congrArg norm (hLA ⟨x - y, hxy⟩)
      _ = ‖x - y‖ := A.norm_map ⟨x - y, hxy⟩
      _ = dist x y := (dist_eq_norm x y).symm

theorem finite_isometry_convexHull_extension
    (F : Finset E3) (hF : F.Nonempty) (ψ : E3 → E2)
    (hψ : ∀ p ∈ F, ∀ q ∈ F, dist (ψ p) (ψ q) = dist p q) :
    ∃ f : E3 →ᵃ[ℝ] E2, (∀ p ∈ F, f p = ψ p) ∧
      ∀ p ∈ convexHull ℝ (F : Set E3), ∀ q ∈ convexHull ℝ (F : Set E3),
        dist (f p) (f q) = dist p q := by
  obtain ⟨f, hf, hiso⟩ := finite_isometry_affine_extension F hF ψ hψ
  refine ⟨f, hf, ?_⟩
  intro p hp q hq
  exact hiso p (convexHull_subset_affineSpan (F : Set E3) hp)
    q (convexHull_subset_affineSpan (F : Set E3) hq)

/-- A finite development of a genuine facet is a rigid placement of the entire polygon. -/
theorem facet_affine_extension {S F : Finset E3}
    (_hS : IsPolyhedron S) (hF : IsFacet S F) (ψ : E3 → E2)
    (hψ : ∀ p ∈ F, ∀ q ∈ F, dist (ψ p) (ψ q) = dist p q) :
    ∃ f : E3 →ᵃ[ℝ] E2, (∀ p ∈ F, f p = ψ p) ∧
      ∀ p ∈ convexHull ℝ (F : Set E3), ∀ q ∈ convexHull ℝ (F : Set E3),
        dist (f p) (f q) = dist p q :=
  finite_isometry_convexHull_extension F hF.1.1 ψ hψ

end AntiDurer
