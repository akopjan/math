module

public import FlatDurer

public section

/-!
# Solution

The statements below are, word for word, those of `Challenge.lean`.  The proofs are
assembled in `FlatDurer/Final.lean` (fixed axis, cap, sanity check),
`FlatDurer/AllAxes/Main.lean` (every axis) and `FlatDurer/Conjectures.lean` (the conjectures)
from the parts `Geometry`, `Forest`, `Reduction`, `Certificate`, `Analysis` and `AllAxes`; the strict net of the
unsqueezed polyhedron is in `FlatDurer/Nets/Net.lean`.
-/

namespace FlatDurer


/-- **Fixed-axis flat Dürer.**  There is a convex polyhedron with 276 vertices, rational
coordinates and triangular faces such that, after compressing it vertically by any factor
`0 < s ≤ 2⁻³²⁷⁶⁸`, the result is again a convex polyhedron with triangular faces, 548 of them, and
has no net.  The squeeze by a rational `s` has rational coordinates again, and is then an explicit
rational counterexample to Dürer's conjecture. -/
theorem fixedAxisClosed :
    ∃ S : Finset E3, S.card = 276 ∧ (∀ p ∈ S, ∀ i, ∃ q : ℚ, p i = (q : ℝ)) ∧
      IsTriangulatedPolytope S ∧
      ∀ s : ℝ, 0 < s → s ≤ (1 / 2 : ℝ) ^ 32768 →
        IsTriangulatedPolytope (squeezed S e₃ s) ∧ (faces (squeezed S e₃ s)).card = 548 ∧
          HasNoNet (faces (squeezed S e₃ s)) := by
  exact Final.final_fixedAxisClosed

/-- **Flat Dürer for every flattening vector.**  A single convex polyhedron with
`274·2¹⁸⁴ + 2⁹³ + 6` vertices, rational coordinates and `548·2¹⁸⁴ + 2⁹⁴ + 8` triangular faces has
no net after compression by any factor `0 < s ≤ 1` along any unit vector `u`.  The polyhedron does
not depend on `u` or `s`; for `s = 1` it is not compressed at all. -/
theorem oneSolidAllAxes :
    ∃ S : Finset E3, S.card = 274 * 2 ^ 184 + 2 ^ 93 + 6 ∧ (∀ p ∈ S, ∀ i, ∃ q : ℚ, p i = (q : ℝ)) ∧
      IsTriangulatedPolytope S ∧ (faces S).card = 548 * 2 ^ 184 + 2 ^ 94 + 8 ∧
      ∀ u : E3, ‖u‖ = 1 → ∀ s : ℝ, 0 < s → s ≤ 1 →
        IsTriangulatedPolytope (squeezed S u s) ∧ HasNoNet (faces (squeezed S u s)) := by
  exact axes_oneSolidAllAxes

/-- **Nearly flat convex caps need not unfold.**  For every `δ > 0` there is a convex cap with 71
vertices and 137 triangular faces, cut from a convex polyhedron with triangular faces by a closed
half-space, all of whose faces have normals within angle `δ` of the cap axis, and which has no
net. -/
theorem arbitrarilyFlatOpenCap :
    ∀ δ : ℝ, 0 < δ → ∃ (S : Finset E3) (n : E3) (c : ℝ),
      IsTriangulatedPolytope S ∧ ‖n‖ = 1 ∧ IsCap S n c ∧ TiltLT S n c δ ∧
        (S.filter fun p => c ≤ inner ℝ n p).card = 71 ∧ (capFaces S n c).card = 137 ∧
        HasNoNet (capFaces S n c) := by
  exact Final.final_arbitrarilyFlatOpenCap

/-- **The strong flat Dürer conjecture is false**, by the polyhedron of `fixedAxisClosed`. -/
theorem not_strongFlatDurer : ¬ StrongFlatDurer := by
  exact Conjectures.not_strongFlatDurer'

/-- **The weak flat Dürer conjecture is false**, by the polyhedron of `oneSolidAllAxes`. -/
theorem not_weakFlatDurer : ¬ WeakFlatDurer := by
  exact Conjectures.not_weakFlatDurer'

/-- **Dürer's conjecture is false** (for convex polyhedra with triangular faces). -/
theorem not_durerConjecture : ¬ DurerConjecture := by
  exact Conjectures.not_durerConjecture'

/-- **The strong flat Dürer conjecture is false even in its weakest form**: some polyhedron has an axis along which no squeeze by a factor `0 < s ≤ 2⁻³²⁷⁶⁸` has a net. -/
theorem not_strongFlatDurerArbitrarilyFlat : ¬ StrongFlatDurerArbitrarilyFlat := by
  exact Conjectures.not_strongFlatDurerArbitrarilyFlat'

/-- **The weak flat Dürer conjecture is false even in its weakest form**: some polyhedron has no net after any squeeze by `0 < s ≤ 1` along any axis. -/
theorem not_weakFlatDurerArbitrarilyFlat : ¬ WeakFlatDurerArbitrarilyFlat := by
  exact Conjectures.not_weakFlatDurerArbitrarilyFlat'

/-- **No single flatness threshold makes convex caps unfold.** -/
theorem not_flatCapUniform : ¬ FlatCapUniform := by
  exact Conjectures.not_flatCapUniform'

/-- **Flattening a convex cap along its axis need not produce a net.**  The cap and the squeezes without a net are exhibited by `squeezedOpenCap`. -/
theorem not_flatCapSqueeze : ¬ FlatCapSqueeze := by
  exact Conjectures.not_flatCapSqueeze'

/-- **Flattening a convex cap along its axis need not produce a net, even in the weakest form.**  The cap and the squeezes without a net are exhibited by `squeezedOpenCap`. -/
theorem not_flatCapSqueezeArbitrarilyFlat : ¬ FlatCapSqueezeArbitrarilyFlat := by
  exact Conjectures.not_flatCapSqueezeArbitrarilyFlat'

/-- **No flatness threshold depending on the numbers of vertices and faces and on a given positive lower bound on the face angles makes convex caps unfold.** -/
theorem not_flatCapShape : ¬ FlatCapShape := by
  exact Conjectures.not_flatCapShape'

/-- **Sanity check.**  Some convex polyhedron with triangular faces does have a net, so `IsNet`
is satisfiable and the statements above are not vacuous. -/
theorem exists_polytope_with_net :
    ∃ S : Finset E3, IsTriangulatedPolytope S ∧ ∃ φ, IsNet (faces S) φ := by
  exact Final.final_exists_polytope_with_net

/-- **Squeezing can destroy nets.**  There is a convex polyhedron with 276 vertices, rational
coordinates and 548 triangular faces that has a strict net, while every vertical squeeze of it by a
factor `0 < s ≤ 2⁻³²⁷⁶⁸` is again a convex polyhedron with triangular faces and has no net at all. -/
theorem squeezingDestroysNets :
    ∃ S : Finset E3, S.card = 276 ∧ (∀ p ∈ S, ∀ i, ∃ q : ℚ, p i = (q : ℝ)) ∧
      IsTriangulatedPolytope S ∧ (faces S).card = 548 ∧ (∃ φ, IsStrictNet (faces S) φ) ∧
      ∀ s : ℝ, 0 < s → s ≤ (1 / 2 : ℝ) ^ 32768 →
        IsTriangulatedPolytope (squeezed S e₃ s) ∧ HasNoNet (faces (squeezed S e₃ s)) := by
  exact Nets.final_squeezingDestroysNets

/-- **A convex cap whose squeezes have no net.**  The polyhedron of `fixedAxisClosed` has a convex
cap with 71 of its 276 vertices and 137 triangular faces such that, after squeezing along the axis
of the cap by any factor `0 < s ≤ 2⁻³²⁷⁶⁸`, the result is again a convex cap and has no net.  This
is the cap, and the range of squeezes, behind `not_flatCapSqueeze` and
`not_flatCapSqueezeArbitrarilyFlat`. -/
theorem squeezedOpenCap :
    ∃ (S : Finset E3) (n : E3) (c : ℝ), S.card = 276 ∧ IsTriangulatedPolytope S ∧ ‖n‖ = 1 ∧
      IsCap S n c ∧ (S.filter fun p => c ≤ inner ℝ n p).card = 71 ∧ (capFaces S n c).card = 137 ∧
      ∀ s : ℝ, 0 < s → s ≤ (1 / 2 : ℝ) ^ 32768 →
        IsCap (squeezed S n s) n (s * c) ∧ HasNoNet (capFaces (squeezed S n s) n (s * c)) := by
  exact Conjectures.squeezedOpenCap'

end FlatDurer
