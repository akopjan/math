module

public import AntiDurer.Minimum
public import AntiDurer.FacetGeometry
public import Mathlib.Analysis.Convex.Hull

public section

/-!
# From geometric faces and rigid planar layouts to the finite model

Extra generating points do not hide any vertex or edge endpoint. A strict
supporting subset is exactly the set of generators on its geometric exposed
face. Affine planar maps commute with taking convex hulls, so their polygonal
images agree with the `tile` sets used in the sheet definition.
-/

namespace AntiDurer

open Classical FlatDurer

theorem vertex_mem_generators (S : Finset E3) {p : E3}
    (hp : p ∈ (convexHull ℝ (S : Set E3)).extremePoints ℝ) : p ∈ S :=
  extremePoints_convexHull_subset hp

theorem generators_on_supported_hull {S T : Finset E3} {n : E3} {c : ℝ}
    (hTS : T ⊆ S) (hon : ∀ p ∈ T, inner ℝ n p = c)
    (hlt : ∀ p ∈ S, p ∉ T → inner ℝ n p < c) :
    (S : Set E3) ∩ convexHull ℝ (T : Set E3) = (T : Set E3) := by
  rw [supported_hull_eq_inter hTS n c hon hlt]
  ext p
  constructor
  · rintro ⟨hpS, _, hp⟩
    by_contra hpT
    exact (hlt p hpS hpT).ne hp
  · intro hpT
    exact ⟨hTS hpT, subset_convexHull ℝ _ (hTS hpT), hon p hpT⟩

theorem tile_affine (f : Finset E3 → E3 →ᵃ[ℝ] E2) (T : Finset E3) :
    tile (fun A => f A) T = (f T) '' convexHull ℝ (T : Set E3) := by
  exact (AffineMap.image_convexHull (f T) (T : Set E3)).symm

/-- A planar sheet described by affine maps and the uncut face adjacencies.
The maps are required to be isometries on the whole corresponding polygons. -/
structure AffineSheet (F : Finset (Finset E3)) where
  motion : Finset E3 → E3 →ᵃ[ℝ] E2
  isometry_on_face : ∀ T ∈ F, ∀ p ∈ convexHull ℝ (T : Set E3),
    ∀ q ∈ convexHull ℝ (T : Set E3),
      dist (motion T p) (motion T q) = dist p q
  uncut : Finset E3 → Finset E3 → Prop
  connected : ∀ A ∈ F, ∀ B ∈ F,
    Relation.ReflTransGen (fun T U => T ∈ F ∧ U ∈ F ∧ uncut T U) A B
  shared_endpoints : ∀ A ∈ F, ∀ B ∈ F, uncut A B →
    ∃ p q : E3, p ≠ q ∧ p ∈ A ∧ q ∈ A ∧ p ∈ B ∧ q ∈ B ∧
      motion A p = motion B p ∧ motion A q = motion B q
  no_overlap : ∀ A ∈ F, ∀ B ∈ F, A ≠ B →
    ¬ (interior ((motion A) '' convexHull ℝ (A : Set E3)) ∩
      interior ((motion B) '' convexHull ℝ (B : Set E3))).Nonempty

/-- Every ordinary rigid planar sheet yields a net in the finite model. -/
theorem AffineSheet.isNet {F : Finset (Finset E3)} (layout : AffineSheet F) :
    IsNet F (fun T => layout.motion T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T hT p hp q hq
    exact layout.isometry_on_face T hT p (subset_convexHull ℝ _ hp)
      q (subset_convexHull ℝ _ hq)
  · intro A hA B hB
    exact Relation.ReflTransGen.mono
      (fun T U h => ⟨h.1, h.2.1, layout.shared_endpoints T h.1 U h.2.1 h.2.2⟩)
      A B (layout.connected A hA B hB)
  · rintro ⟨A, hA, B, hB, hne, h⟩
    apply layout.no_overlap A hA B hB hne
    simpa only [tile_affine] using h

/-- A partition into geometric rigid sheets is an admissible partition for
`HasAtMostSheets`. Extra generators lying on a face cause no obstruction. -/
theorem hasAtMostSheets_of_affineSheets (S : Finset E3) {k : ℕ}
    (part : Fin k → Finset (Finset E3))
    (hne : ∀ i, (part i).Nonempty)
    (hsub : ∀ i, part i ⊆ facets S)
    (hdisj : ∀ i j, i ≠ j → Disjoint (part i) (part j))
    (hcover : ∀ F ∈ facets S, ∃ i, F ∈ part i)
    (layout : ∀ i, AffineSheet (part i)) : HasAtMostSheets S k := by
  refine ⟨k, le_rfl, part, hne, hsub, hdisj, hcover, ?_⟩
  intro i
  exact ⟨fun T => (layout i).motion T, (layout i).isNet⟩

/-- The formal minimum is no larger than the number of sheets in any
rigid polygonal edge unfolding represented by the given data. -/
theorem K_le_of_affineSheets (S : Finset E3) {k : ℕ}
    (part : Fin k → Finset (Finset E3))
    (hne : ∀ i, (part i).Nonempty)
    (hsub : ∀ i, part i ⊆ facets S)
    (hdisj : ∀ i j, i ≠ j → Disjoint (part i) (part j))
    (hcover : ∀ F ∈ facets S, ∃ i, F ∈ part i)
    (layout : ∀ i, AffineSheet (part i)) : K S ≤ k :=
  K_le_of_hasAtMostSheets
    (hasAtMostSheets_of_affineSheets S part hne hsub hdisj hcover layout)

end AntiDurer
