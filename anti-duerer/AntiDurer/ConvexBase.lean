module

public import FlatDurer.AllAxes.GeoAux
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

public section

/-!
# A direct full-dimensionality certificate

The south pole and three of the lower apexes already span affine three-space.
No global boundary or triangulation theorem is needed for this fact.
-/

namespace AntiDurer

open Classical FlatDurer FlatDurer.AllAxes

theorem interior_nonempty_of_lower_apexes (S : Finset E3)
    (hS : southPole ∈ S) (hE : apexE ∈ S) (hN : apexN ∈ S) (hW : apexW ∈ S) :
    (interior (convexHull ℝ (S : Set E3))).Nonempty := by
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  let A : AffineSubspace ℝ E3 := affineSpan ℝ (S : Set E3)
  change A = ⊤
  have hs : southPole ∈ A := subset_affineSpan ℝ _ hS
  have he : apexE ∈ A := subset_affineSpan ℝ _ hE
  have hn : apexN ∈ A := subset_affineSpan ℝ _ hN
  have hw : apexW ∈ A := subset_affineSpan ℝ _ hW
  have ve : apexE - southPole ∈ A.direction := AffineSubspace.vsub_mem_direction he hs
  have vn : apexN - southPole ∈ A.direction := AffineSubspace.vsub_mem_direction hn hs
  have vw : apexW - southPole ∈ A.direction := AffineSubspace.vsub_mem_direction hw hs
  apply top_unique
  intro x _
  let a : ℝ := (5 / 2) * (x 2 + 1) - (5 / 6) * x 1 + (5 / 6) * x 0
  let b : ℝ := (5 / 3) * x 1
  let c : ℝ := (5 / 2) * (x 2 + 1) - (5 / 6) * x 1 - (5 / 6) * x 0
  have hv : x - southPole ∈ A.direction := by
    have hc := A.direction.add_mem
      (A.direction.add_mem (A.direction.smul_mem a ve) (A.direction.smul_mem b vn))
      (A.direction.smul_mem c vw)
    convert hc using 1
    ext i
    fin_cases i <;> norm_num [a, b, c, apexE, apexN, apexW, sig, southPole, e₃] <;> ring
  have hx := AffineSubspace.vadd_mem_of_mem_direction hv hs
  simpa only [vadd_eq_add, sub_add_cancel] using hx

/-- A direct proof that the original finite hull has nonempty interior. -/
theorem axSolid_has_interior :
    (interior (convexHull ℝ (axSolid : Set E3))).Nonempty := by
  apply interior_nonempty_of_lower_apexes axSolid southPole_mem
  · exact mem_axSolid.2 (Or.inl (Or.inr (Or.inl rfl)))
  · exact mem_axSolid.2 (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
  · exact mem_axSolid.2 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

end AntiDurer
