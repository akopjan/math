module

public import AntiDurer.FacetGeometry
public import Mathlib.Data.Set.Card

public section

/-!
# Vertices of a finite hull and its supported faces

The finite generating set is allowed to contain redundant points.  Genuine
vertices are still among its generators.  In particular, a strictly supported
triangle cannot acquire extra vertices along one of its sides.
-/

namespace AntiDurer

open FlatDurer Set

theorem finiteHull_extremePoints_finite (S : Finset E3) :
    ((convexHull ℝ (S : Set E3)).extremePoints ℝ).Finite :=
  S.finite_toSet.subset extremePoints_convexHull_subset

theorem finiteHull_extremePoints_ncard_le (S : Finset E3) :
    ((convexHull ℝ (S : Set E3)).extremePoints ℝ).ncard ≤ S.card := by
  simpa only [Set.ncard_coe_finset] using
    Set.ncard_le_ncard
      (extremePoints_convexHull_subset :
        (convexHull ℝ (S : Set E3)).extremePoints ℝ ⊆ (S : Set E3))
      S.finite_toSet

/-- The hull of a supported face has no additional ambient vertices. -/
theorem supported_no_extra_extremePoints {S F : Finset E3} (hF : Supported S F) :
    (convexHull ℝ (S : Set E3)).extremePoints ℝ ∩ convexHull ℝ (F : Set E3) ⊆
      (F : Set E3) := by
  rintro p ⟨hp, hpF⟩
  exact (hF.mem_hull_iff_of_mem (extremePoints_convexHull_subset hp)).mp hpF

end AntiDurer
