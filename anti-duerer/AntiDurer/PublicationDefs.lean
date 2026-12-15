module

public import AntiDurer.Defs
public import Mathlib.Analysis.Convex.Extreme

public section

/-! # Definitions used by the standalone Palomar statement -/

namespace AntiDurer

open FlatDurer

/-- The points of `S` are precisely the vertices of a three-dimensional convex polyhedron. -/
@[expose] def IsVertexSet (S : Finset E3) : Prop :=
  IsPolyhedron S ∧ ∀ p ∈ S, p ∈ (convexHull ℝ (S : Set E3)).extremePoints ℝ

/-- Every coordinate of every vertex is rational. -/
@[expose] def RationalVertices (S : Finset E3) : Prop :=
  ∀ p ∈ S, ∀ j : Fin 3, ∃ q : ℚ, p j = (q : ℝ)

end AntiDurer
