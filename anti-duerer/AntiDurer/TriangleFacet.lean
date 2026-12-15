module

public import AntiDurer.Incidence
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

public section

/-! # Noncollinear supported triangles are actual facets -/

namespace AntiDurer

open FlatDurer

theorem pair_independent_of_coordinate_minor {u v : E3}
    (hD : u 0 * v 1 - u 1 * v 0 ≠ 0) :
    LinearIndependent ℝ ![u, v] := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have h0 : a 0 * u 0 + a 1 * v 0 = 0 := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply] using congrArg (fun z : E3 => z 0) ha
  have h1 : a 0 * u 1 + a 1 * v 1 = 0 := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply] using congrArg (fun z : E3 => z 1) ha
  have hmul0 : a 0 * (u 0 * v 1 - u 1 * v 0) = 0 := by
    linear_combination v 1 * h0 - v 0 * h1
  have hmul1 : a 1 * (u 0 * v 1 - u 1 * v 0) = 0 := by
    linear_combination u 0 * h1 - u 1 * h0
  have ha0 : a 0 = 0 := (mul_eq_zero.mp hmul0).resolve_right hD
  have ha1 : a 1 = 0 := (mul_eq_zero.mp hmul1).resolve_right hD
  fin_cases i <;> assumption

theorem three_points_ne_polyhedron {S T : Finset E3}
    (hS : IsPolyhedron S) (hT : T.card = 3) : T ≠ S := by
  intro heq
  subst T
  have hspan : affineSpan ℝ (S : Set E3) = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior hS
  have hsmall : affineSpan ℝ (S : Set E3) ≠ ⊤ := by
    have hbound : (S : Set E3).encard ≤ Module.finrank ℝ E3 := by
      simp [hT, E3]
    simpa using affineSpan_image_ne_top_of_encard_le_finrank ℝ
      S.finite_toSet hbound (id : E3 → E3)
  exact hsmall hspan

theorem isFacet_of_isFace_independent {S T : Finset E3}
    (hS : IsPolyhedron S) (hT : IsFace S T) {p q r : E3}
    (hp : p ∈ T) (hq : q ∈ T) (hr : r ∈ T)
    (hind : LinearIndependent ℝ ![q - p, r - p]) : IsFacet S T := by
  refine isFacet_of_supported_independent
    ⟨⟨p, hp⟩, hT.1, hT.2.2⟩ (three_points_ne_polyhedron hS hT.2.1) hp hq hr hind

end AntiDurer
