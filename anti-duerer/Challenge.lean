module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Logic.Relation

public section

/-!
# The Anti-Dürer Challenge

**Prepared by Arseniy Akopyan.**

Let `P ⊂ ℝ³` be a bounded convex polyhedron with nonempty interior. Cut its
surface along edges into connected pieces and lay each piece flat without
self-overlap. Let `K(P) ∈ ℕ` be the least possible number of pieces under the
conventions below. Dürer's conjecture would imply `K(P) = 1` for every such
polyhedron.

The challenge is to prove the opposite extreme:

> For every natural number `n`, there is a convex polyhedron `P` with `K(P) > n`.

Dolbilin proposed this unboundedness question in 2006 [1]. Glazyrin and Tarasov proved
the corresponding assertion for nonconvex polyhedra with convex faces [2]. The present
challenge concerns convex polyhedra in ordinary Euclidean three-space.

The definitions below contain only the geometry of the question. A polyhedron is a
finite convex hull with nonempty interior. Its facets are the maximal proper exposed
faces. A sheet is a connected, congruent planar layout of whole facets with disjoint
interiors. Boundary contact is allowed; therefore excluding these sheets also excludes
the usual, more restrictive edge unfoldings. Sheets may be translated apart.

The witness sets in the first two statements consist of genuine vertices.
The quantitative statement also asks for rational coordinates. The last statement
records that the minimum defining `K(P)` exists: separate facets always suffice.

## Sources

[1] N. P. Dolbilin, Problem A.4, B. Point 1, p. 4, *Rigidity and Polyhedral
    Combinatorics*, AIM workshop problem list, 2007; proposal dated 2006.
    https://aimath.org/WWN/polyhedralcomb/polyhedralcomb.pdf
[2] A. A. Glazyrin and A. S. Tarasov, *Anti-Dürer conjecture for non-convex polyhedra*,
    Russian Math. Surveys 64 (2009), 573–574. doi:10.1070/RM2009v064n03ABEH004623.
[3] G. C. Shephard, *Convex polytopes with convex nets*, Math. Proc. Cambridge
    Philos. Soc. 78 (1975), 389–403. doi:10.1017/S0305004100051860.
[4] R. D. Barish, *Durer-Counterexample-Lean4*, commit
    132dd0d232c418237538c28371c514cc646e8d7a (2026).
    https://github.com/RBarish-UTokyo/Durer-Counterexample-Lean4

[5] E. D. Demaine, *Ununfoldable Convex Polyhedra: More Counterexamples to Dürer's
    Conjecture*, commit 4b8b13921afae12db4207e5b34499f81e5137086 (2026).
    https://github.com/edemaine/ununfoldable-convex

The solution uses Barish's certified local obstruction, a convex replication,
and a component count. Its local finite certificate is part of the checked proof.
The 70-vertex case uses Demaine's Lean theorem [5], based on the two-strong/two-weak
arrangement of Shiota and Kamata. The bound below is a construction bound;
no optimality is asserted. Full historical and technical references are in
REFERENCES.md.
-/

namespace FlatDurer

/-- Euclidean three-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The Euclidean plane. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-! ## 1. A sheet in the plane -/

/-- Each facet is laid out congruently: all distances between its vertices are preserved. -/
@[expose] def IsDevelopment (F : Finset (Finset E3)) (φ : Finset E3 → E3 → E2) : Prop :=
  ∀ T ∈ F, ∀ p ∈ T, ∀ q ∈ T, dist (φ T p) (φ T q) = dist p q

/-- Two facets retain a common edge when two distinct shared vertices have matching images. -/
@[expose] def Hinged (φ : Finset E3 → E3 → E2) (T T' : Finset E3) : Prop :=
  ∃ p q, p ≠ q ∧ p ∈ T ∧ q ∈ T ∧ p ∈ T' ∧ q ∈ T' ∧ φ T p = φ T' p ∧ φ T q = φ T' q

/-- Any two facets of the sheet are connected by a chain of retained edges. -/
@[expose] def IsConnected (F : Finset (Finset E3)) (φ : Finset E3 → E3 → E2) : Prop :=
  ∀ T ∈ F, ∀ T' ∈ F, Relation.ReflTransGen (fun A B => A ∈ F ∧ B ∈ F ∧ Hinged φ A B) T T'

/-- The whole planar facet, not just its vertices. -/
@[expose] def tile (φ : Finset E3 → E3 → E2) (T : Finset E3) : Set E2 :=
  convexHull ℝ (φ T '' (T : Set E3))

/-- Two distinct facets overlap when their planar interiors meet. -/
@[expose] def Overlaps (F : Finset (Finset E3)) (φ : Finset E3 → E3 → E2) : Prop :=
  ∃ T ∈ F, ∃ T' ∈ F, T ≠ T' ∧ (interior (tile φ T) ∩ interior (tile φ T')).Nonempty

/-- One connected, nonoverlapping sheet. -/
@[expose] def IsNet (F : Finset (Finset E3)) (φ : Finset E3 → E3 → E2) : Prop :=
  IsDevelopment F φ ∧ IsConnected F φ ∧ ¬ Overlaps F φ

end FlatDurer

namespace AntiDurer

open FlatDurer

/-! ## 2. A convex polyhedron and its facets -/

/-- A nonempty exposed face, represented by all of its points belonging to `S`. -/
@[expose] def Supported (S F : Finset E3) : Prop :=
  F.Nonempty ∧ F ⊆ S ∧
    ∃ (n : E3) (b : ℝ), (∀ p ∈ F, inner ℝ n p = b) ∧
      ∀ p ∈ S, p ∉ F → inner ℝ n p < b

/-- A facet is a maximal proper exposed face. -/
@[expose] def IsFacet (S F : Finset E3) : Prop :=
  Supported S F ∧ F ≠ S ∧
    ∀ G : Finset E3, Supported S G → G ≠ S → F ⊆ G → F = G

open Classical in
/-- All facets of the convex hull, including any polygonal facets. -/
@[expose] noncomputable def facets (S : Finset E3) : Finset (Finset E3) :=
  S.powerset.filter (IsFacet S)

/-- The finite convex hull is three-dimensional. -/
@[expose] def IsPolyhedron (S : Finset E3) : Prop :=
  (interior (convexHull ℝ (S : Set E3))).Nonempty

/-- The points of `S` are precisely the vertices of a three-dimensional convex polyhedron. -/
@[expose] def IsVertexSet (S : Finset E3) : Prop :=
  IsPolyhedron S ∧ ∀ p ∈ S, p ∈ (convexHull ℝ (S : Set E3)).extremePoints ℝ

/-- Every coordinate of every vertex is rational. -/
@[expose] def RationalVertices (S : Finset E3) : Prop :=
  ∀ p ∈ S, ∀ j : Fin 3, ∃ q : ℚ, p j = (q : ℝ)

/-! ## 3. Cutting the entire surface into sheets -/

/-- All facets are partitioned into at most `n` nonempty sheets, each with its own layout. -/
@[expose] def HasAtMostSheets (S : Finset E3) (n : ℕ) : Prop :=
  ∃ k : ℕ, k ≤ n ∧ ∃ part : Fin k → Finset (Finset E3),
    (∀ i, (part i).Nonempty) ∧
    (∀ i, part i ⊆ facets S) ∧
    (∀ i j, i ≠ j → Disjoint (part i) (part j)) ∧
    (∀ F ∈ facets S, ∃ i, F ∈ part i) ∧
    ∀ i, ∃ φ : Finset E3 → E3 → E2, IsNet (part i) φ

/-! ## 4. A concrete vertex budget

Let `g, v ∈ ℕ` be the positive sheet gain and point budget of a listed rectangular block.
Using `ceil(n/g)` copies and one exterior point gives `v*ceil(n/g)+1` vertices.
The eight pairs `(g,v)` are
`(1,552), (2,827), (4,1101), (7,1650), (10,2199), (12,2473), (17,3296), (24,4393)`.
The last pair gives the simple bound `4393*ceil(n/24)+1`.
-/

/-- The best of the eight rectangular construction bounds; division is natural division. -/
@[expose] def rectangleVertexBudget (n : ℕ) : ℕ :=
  min (min (min (552 * n + 1) (827 * ((n + 1) / 2) + 1))
    (min (1101 * ((n + 3) / 4) + 1) (1650 * ((n + 6) / 7) + 1)))
    (min (min (2199 * ((n + 9) / 10) + 1) (2473 * ((n + 11) / 12) + 1))
      (min (3296 * ((n + 16) / 17) + 1) (4393 * ((n + 23) / 24) + 1)))

/-- Demaine's 70-vertex example improves the case `n = 1`. -/
@[expose] def vertexBudget (n : ℕ) : ℕ :=
  if n = 1 then 70 else rectangleVertexBudget n

/-! ## 5. The challenge -/

/-- **Anti-Dürer.** The minimum number of sheets is unbounded, even for convex polyhedra. -/
theorem unbounded_sheet_number :
    ∀ n : ℕ, ∃ S : Finset E3, IsVertexSet S ∧ ¬ HasAtMostSheets S n := by
  sorry

/-- **A quantitative form.** The displayed budget suffices, with rational genuine vertices. -/
theorem rational_vertex_bound :
    ∀ n : ℕ, 0 < n → ∃ S : Finset E3,
      IsVertexSet S ∧ RationalVertices S ∧ S.card ≤ vertexBudget n ∧
        ¬ HasAtMostSheets S n := by
  sorry

/-- **Finiteness.** The set over which the minimum is taken is never empty. -/
theorem finite_sheet_number (S : Finset E3) : ∃ n : ℕ, HasAtMostSheets S n := by
  sorry

end AntiDurer
