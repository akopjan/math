module

public import FlatDurer.AllAxes.GeoAux
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

public section

/-! # Four template rows already span affine three-space -/

namespace AntiDurer

open Classical FlatDurer FlatDurer.AllAxes

set_option exponentiation.threshold 512 in
theorem tVec_three_height : tVec 3 2 = 1 := by
  have hrow : (templateRow 3).2.2 = 2 ^ 296 := by decide +kernel
  norm_num [tVec, tZ, hrow]

/-- Every nonsingular affine copy of the first four template rows has a
three-dimensional convex hull. -/
theorem interior_nonempty_of_four_cell_points
    (S : Finset E3) (o : E3) (L : E3 →ₗ[ℝ] E3)
    (hL : Function.Surjective L)
    (hmem : ∀ r : ℕ, r < 4 → cellPt o L r ∈ S) :
    (interior (convexHull ℝ (S : Set E3))).Nonempty := by
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  let A : AffineSubspace ℝ E3 := affineSpan ℝ (S : Set E3)
  change A = ⊤
  have ht0 : tVec 0 = 0 := by
    rw [tVec_012.1]
    ext j
    fin_cases j <;> simp
  have ho : o ∈ A := by
    have h := subset_affineSpan ℝ (S : Set E3) (hmem 0 (by omega))
    simpa [cellPt, ht0] using h
  have hv (r : ℕ) (hr : r < 4) : L (tVec r) ∈ A.direction := by
    have h := AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ (S : Set E3) (hmem r hr)) ho
    simpa [cellPt, vsub_eq_sub] using h
  apply top_unique
  intro x _
  obtain ⟨v, hvx⟩ := hL (x - o)
  let a : ℝ := v 0 - v 2 * tVec 3 0
  let b : ℝ := v 1 - v 2 * tVec 3 1
  have hvdec : a • tVec 1 + b • tVec 2 + v 2 • tVec 3 = v := by
    ext j
    fin_cases j <;> simp [a, b, tVec_012.2.1, tVec_012.2.2, tVec_three_height]
  have hd : x - o ∈ A.direction := by
    have h := A.direction.add_mem
      (A.direction.add_mem (A.direction.smul_mem a (hv 1 (by omega)))
        (A.direction.smul_mem b (hv 2 (by omega))))
      (A.direction.smul_mem (v 2) (hv 3 (by omega)))
    have heq : a • L (tVec 1) + b • L (tVec 2) + v 2 • L (tVec 3) = x - o := by
      rw [← map_smul, ← map_smul, ← map_add, ← map_smul, ← map_add, hvdec, hvx]
    exact heq ▸ h
  have hx := AffineSubspace.vadd_mem_of_mem_direction hd ho
  simpa only [vadd_eq_add, sub_add_cancel] using hx

end AntiDurer
