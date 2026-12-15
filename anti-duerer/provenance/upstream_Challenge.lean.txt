module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Logic.Relation

public section

/-!
# Convex polyhedra with no edge unfolding, under flattening

*Dürer's problem* (Shephard 1975) asks whether every convex polyhedron can be cut along edges and
unfolded into the plane as one piece without overlap.  This file states that the answer is **no**.
It defines Dürer's conjecture (`DurerConjecture`) and two flat versions: the *strong flat Dürer
conjecture* (`StrongFlatDurer`), that sufficiently strong squeezes along every axis have a net, and
the *weak flat Dürer conjecture* (`WeakFlatDurer`), that this holds along some axis.  All three are
refuted (`not_durerConjecture`, `not_strongFlatDurer`, `not_weakFlatDurer`) by explicit polyhedra:

* `FlatDurer.fixedAxisClosed`, refuting the strong form: a convex polyhedron with 276 vertices,
  rational coordinates and only triangular faces such that *every* vertical squeeze by a factor
  `0 < s ≤ 2⁻³²⁷⁶⁸` is a convex polyhedron with 548 triangular faces and has no edge unfolding;
* `FlatDurer.oneSolidAllAxes`, refuting the weak form: a single convex polyhedron with
  `274·2¹⁸⁴ + 2⁹³ + 6` vertices, rational coordinates and `548·2¹⁸⁴ + 2⁹⁴ + 8` triangular faces
  that has no edge unfolding after squeezing it by any factor `0 < s ≤ 1` along any axis
  (`s = 1`: no squeeze);
* `FlatDurer.arbitrarilyFlatOpenCap`, refuting the folk conjecture that sufficiently flat convex
  caps unfold: convex caps with 71 vertices and 137 triangular faces, all of whose face normals
  are within any prescribed angle of the cap axis, with no edge unfolding.  O'Rourke proved that
  sufficiently flat caps *do* unfold when all triangles are acute; this is the case of
  unrestricted triangles.

The polyhedron of the first item has a net itself, without squeeze (`FlatDurer.squeezingDestroysNets`):
squeezing a convex polyhedron can destroy all of its nets.  That net is a *strict* net
(`IsStrictNet`): its tiles meet only where the faces are joined.

The flat conjectures are also refuted in their weakest forms, which only ask for arbitrarily
strong squeezes with a net (`not_strongFlatDurerArbitrarilyFlat`,
`not_weakFlatDurerArbitrarilyFlat`).  For caps, no flatness threshold guarantees a net: neither
one threshold for all caps (`not_flatCapUniform`), nor flattening a given cap along its axis
(`not_flatCapSqueeze`, `not_flatCapSqueezeArbitrarilyFlat`; the cap, a part of the polyhedron of
the first item, and the range of squeezes are exhibited by `squeezedOpenCap`), nor a threshold
that may depend on the numbers of vertices and faces of the cap and on a given positive lower
bound on its face angles (`not_flatCapShape`).

Everything is stated for a finite set `S` of points of Euclidean three-space, regarded as the
vertex set of its convex hull.  A *net* is a planar layout of the faces, each face congruent to
the original, connected along shared edges, with pairwise disjoint face interiors.  Layouts may
touch along boundaries, and a face may even be turned over; the theorems exclude all of them.
Where a theorem says that a net *exists* (`squeezingDestroysNets`), it is a *strict net*, the
stronger notion in which the layout is one-to-one on the cut surface.  So every statement is made
in its stronger form: no net of the weaker kind, or a net of the stronger kind.
The sanity statement `FlatDurer.exists_polytope_with_net` records that nets do exist for some
polyhedron, so that the notion is not empty.
-/

namespace FlatDurer

/-- Euclidean three-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The Euclidean plane, in which nets are laid out. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-! ## Convex polyhedra with triangular faces -/

/-- `T` is a *triangular face* of the convex hull of the finite set `S`: three points of `S` in a
plane `⟪n, x⟫ = c` that has every other point of `S` strictly on one side.  The unit vector in the
direction of `n` is the outward normal of the face. -/
@[expose] def IsFace (S T : Finset E3) : Prop :=
  T ⊆ S ∧ T.card = 3 ∧
    ∃ (n : E3) (c : ℝ), (∀ p ∈ T, inner ℝ n p = c) ∧ ∀ p ∈ S, p ∉ T → inner ℝ n p < c

open Classical in
/-- The set of all triangular faces of the convex hull of `S`. -/
@[expose] noncomputable def faces (S : Finset E3) : Finset (Finset E3) :=
  S.powerset.filter (IsFace S)

/-- `S` is the vertex set of a convex polyhedron all of whose faces are triangles: the points are
in convex position, they are not coplanar, and every boundary point of the convex hull lies on a
triangular face.  By the strict inequality in `IsFace`, the plane of a face contains no fourth
vertex; in particular two faces sharing an edge are never coplanar. -/
@[expose] def IsTriangulatedPolytope (S : Finset E3) : Prop :=
  (∀ p ∈ S, p ∈ (convexHull ℝ (S : Set E3)).extremePoints ℝ) ∧
  (interior (convexHull ℝ (S : Set E3))).Nonempty ∧
  ∀ x ∈ frontier (convexHull ℝ (S : Set E3)), ∃ T, IsFace S T ∧ x ∈ convexHull ℝ (T : Set E3)

/-! ## Edge unfoldings -/

/-- A *development* of a family `F` of triangles: each triangle `T ∈ F` is laid out in the plane
by `φ T`, which preserves the distances between its three corners.  The planar triangle is thus
congruent to `T`. -/
@[expose] def IsDevelopment (F : Finset (Finset E3)) (φ : Finset E3 → E3 → E2) : Prop :=
  ∀ T ∈ F, ∀ p ∈ T, ∀ q ∈ T, dist (φ T p) (φ T q) = dist p q

/-- Two triangles are *hinged* in a development when they share an edge `pq` whose endpoints are
laid out at the same two points of the plane in both. -/
@[expose] def Hinged (φ : Finset E3 → E3 → E2) (T T' : Finset E3) : Prop :=
  ∃ p q, p ≠ q ∧ p ∈ T ∧ q ∈ T ∧ p ∈ T' ∧ q ∈ T' ∧ φ T p = φ T' p ∧ φ T q = φ T' q

/-- The development is *in one piece*: any two triangles are joined by a chain of hinges. -/
@[expose] def IsConnected (F : Finset (Finset E3)) (φ : Finset E3 → E3 → E2) : Prop :=
  ∀ T ∈ F, ∀ T' ∈ F, Relation.ReflTransGen (fun A B => A ∈ F ∧ B ∈ F ∧ Hinged φ A B) T T'

/-- The planar copy of the triangle `T`. -/
@[expose] def tile (φ : Finset E3 → E3 → E2) (T : Finset E3) : Set E2 :=
  convexHull ℝ (φ T '' (T : Set E3))

/-- Two different triangles have a common interior point in the layout. -/
@[expose] def Overlaps (F : Finset (Finset E3)) (φ : Finset E3 → E3 → E2) : Prop :=
  ∃ T ∈ F, ∃ T' ∈ F, T ≠ T' ∧ (interior (tile φ T) ∩ interior (tile φ T')).Nonempty

/-- A *net* (edge unfolding) of the triangulated surface `F`: a development in one piece in which
no two triangles overlap. -/
@[expose] def IsNet (F : Finset (Finset E3)) (φ : Finset E3 → E3 → E2) : Prop :=
  IsDevelopment F φ ∧ IsConnected F φ ∧ ¬ Overlaps F φ

/-- The surface `F` can be developed in one piece, but every such development overlaps. -/
@[expose] def HasNoNet (F : Finset (Finset E3)) : Prop :=
  (∃ φ, IsDevelopment F φ ∧ IsConnected F φ) ∧ ∀ φ, ¬ IsNet F φ

/-! ## Strict nets -/

/-- The corner `p` of `T` and the corner `p` of `T'` are one corner of the cut surface: the two
triangles are joined by a chain of hinges between triangles of `F` that all have the corner `p`. -/
@[expose] def SameCorner (F : Finset (Finset E3)) (φ : Finset E3 → E3 → E2) (p : E3)
    (T T' : Finset E3) : Prop :=
  Relation.ReflTransGen (fun A B => A ∈ F ∧ B ∈ F ∧ p ∈ A ∧ p ∈ B ∧ Hinged φ A B) T T'

/-- A *strict net* of the triangulated surface `F`: a net in which two different tiles meet only
where their triangles are joined, that is, within the convex hull of the images of the corners
that the two triangles share as corners of the cut surface (a common hinge edge, one common
corner, or nothing).  The layout is then one-to-one on the cut surface, as for an edge unfolding
to a simple polygon; in a net, tiles may also touch along their boundaries. -/
@[expose] def IsStrictNet (F : Finset (Finset E3)) (φ : Finset E3 → E3 → E2) : Prop :=
  IsNet F φ ∧ ∀ T ∈ F, ∀ T' ∈ F, T ≠ T' →
    tile φ T ∩ tile φ T' ⊆
      convexHull ℝ (φ T '' {p : E3 | p ∈ T ∧ p ∈ T' ∧ SameCorner F φ p T T'})

/-! ## Flattening along an axis -/

/-- Compression by the factor `s` along the unit vector `u`: the component along `u` is multiplied
by `s`, the orthogonal components are kept. -/
@[expose] noncomputable def squeeze (u : E3) (s : ℝ) (x : E3) : E3 :=
  x - ((1 - s) * inner ℝ u x) • u

open Classical in
/-- The vertex set of the squeezed polyhedron. -/
@[expose] noncomputable def squeezed (S : Finset E3) (u : E3) (s : ℝ) : Finset E3 :=
  S.image (squeeze u s)

/-- The vertical unit vector. -/
@[expose] noncomputable def e₃ : E3 := EuclideanSpace.single 2 1

/-! ## Convex caps -/

open Classical in
/-- The faces of the polyhedron that lie in the closed half-space `c ≤ ⟪n, x⟫`. -/
@[expose] noncomputable def capFaces (S : Finset E3) (n : E3) (c : ℝ) : Finset (Finset E3) :=
  (faces S).filter fun T => ∀ p ∈ T, c ≤ inner ℝ n p

/-- The half-space `c ≤ ⟪n, x⟫` cuts the boundary of the polyhedron exactly in the union of the faces
it contains.  That part of the boundary is a *convex cap* whose rim runs along edges. -/
@[expose] def IsCap (S : Finset E3) (n : E3) (c : ℝ) : Prop :=
  frontier (convexHull ℝ (S : Set E3)) ∩ {x | c ≤ inner ℝ n x} =
    ⋃ T ∈ capFaces S n c, convexHull ℝ (T : Set E3)

/-- Every face of the cap has its outward unit normal `ν` at angle less than `δ` from the cap
axis `n`, the unit normal of the cutting plane that points into the retained half-space. -/
@[expose] def TiltLT (S : Finset E3) (n : E3) (c δ : ℝ) : Prop :=
  ∀ T ∈ capFaces S n c, ∃ (ν : E3) (b : ℝ), ‖ν‖ = 1 ∧ (∀ p ∈ T, inner ℝ ν p = b) ∧
    (∀ p ∈ S, p ∉ T → inner ℝ ν p < b) ∧ InnerProductGeometry.angle ν n < δ

/-! ## The conjectures -/

/-- **Dürer's conjecture**, for convex polyhedra with triangular faces: every such polyhedron has a
net. -/
@[expose] def DurerConjecture : Prop :=
  ∀ S : Finset E3, IsTriangulatedPolytope S → ∃ φ, IsNet (faces S) φ

/-- The **strong flat Dürer conjecture**: for every convex polyhedron with triangular faces and
every axis `u`, all sufficiently strong squeezes along `u` have a net. -/
@[expose] def StrongFlatDurer : Prop :=
  ∀ S : Finset E3, IsTriangulatedPolytope S → ∀ u : E3, ‖u‖ = 1 →
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → ∃ φ, IsNet (faces (squeezed S u s)) φ

/-- The **weak flat Dürer conjecture**: every convex polyhedron with triangular faces has some axis
`u` such that all sufficiently strong squeezes along `u` have a net. -/
@[expose] def WeakFlatDurer : Prop :=
  ∀ S : Finset E3, IsTriangulatedPolytope S → ∃ u : E3, ‖u‖ = 1 ∧
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → ∃ φ, IsNet (faces (squeezed S u s)) φ

/-! ## Arbitrarily flat squeezes -/

/-- The strong flat Dürer conjecture in its weakest form: for every convex polyhedron with
triangular faces and every axis `u`, there are arbitrarily strong squeezes along `u` that have a
net. -/
@[expose] def StrongFlatDurerArbitrarilyFlat : Prop :=
  ∀ S : Finset E3, IsTriangulatedPolytope S → ∀ u : E3, ‖u‖ = 1 →
    ∀ s₀ : ℝ, 0 < s₀ → ∃ s : ℝ, 0 < s ∧ s ≤ s₀ ∧ ∃ φ, IsNet (faces (squeezed S u s)) φ

/-- The weak flat Dürer conjecture in its weakest form: every convex polyhedron with triangular
faces has some axis `u` along which there are arbitrarily strong squeezes that have a net. -/
@[expose] def WeakFlatDurerArbitrarilyFlat : Prop :=
  ∀ S : Finset E3, IsTriangulatedPolytope S → ∃ u : E3, ‖u‖ = 1 ∧
    ∀ s₀ : ℝ, 0 < s₀ → ∃ s : ℝ, 0 < s ∧ s ≤ s₀ ∧ ∃ φ, IsNet (faces (squeezed S u s)) φ

/-! ## Nearly flat convex caps -/

/-- Sufficiently flat convex caps unfold, with one flatness threshold for all caps: there is an
angle `Φ > 0` such that every convex cap whose face normals are all within `Φ` of its axis has a
net. -/
@[expose] def FlatCapUniform : Prop :=
  ∃ Φ : ℝ, 0 < Φ ∧ ∀ (S : Finset E3) (n : E3) (c : ℝ), IsTriangulatedPolytope S → ‖n‖ = 1 →
    IsCap S n c → TiltLT S n c Φ → ∃ φ, IsNet (capFaces S n c) φ

/-- Every convex cap unfolds once flattened enough: all sufficiently strong squeezes of the cap
along its axis have a net.  Squeezing along `n` by `s` maps the half-space `c ≤ ⟪n, x⟫` to
`s * c ≤ ⟪n, x⟫`. -/
@[expose] def FlatCapSqueeze : Prop :=
  ∀ (S : Finset E3) (n : E3) (c : ℝ), IsTriangulatedPolytope S → ‖n‖ = 1 → IsCap S n c →
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ∃ φ, IsNet (capFaces (squeezed S n s) n (s * c)) φ

/-- The weakest form of `FlatCapSqueeze`: every convex cap has arbitrarily strong squeezes along
its axis that have a net. -/
@[expose] def FlatCapSqueezeArbitrarilyFlat : Prop :=
  ∀ (S : Finset E3) (n : E3) (c : ℝ), IsTriangulatedPolytope S → ‖n‖ = 1 → IsCap S n c →
    ∀ s₀ : ℝ, 0 < s₀ → ∃ s : ℝ, 0 < s ∧ s ≤ s₀ ∧
      ∃ φ, IsNet (capFaces (squeezed S n s) n (s * c)) φ

/-- Every angle of every face of the cap is at least `θ`. -/
@[expose] def CapAnglesGE (S : Finset E3) (n : E3) (c θ : ℝ) : Prop :=
  ∀ T ∈ capFaces S n c, ∀ p ∈ T, ∀ q ∈ T, ∀ r ∈ T, p ≠ q → p ≠ r → q ≠ r →
    θ ≤ InnerProductGeometry.angle (q - p) (r - p)

/-- Sufficiently flat convex caps unfold, with a flatness threshold that may depend on the shape
of the cap: there is a function `Φ`, positive for every positive angle, such that every convex cap
with `k` vertices, `m` faces and all face angles at least `θ > 0`, whose face normals are all
within `Φ k m θ` of its axis, has a net. -/
@[expose] def FlatCapShape : Prop :=
  ∃ Φ : ℕ → ℕ → ℝ → ℝ, (∀ k m θ, 0 < θ → 0 < Φ k m θ) ∧
    ∀ (S : Finset E3) (n : E3) (c θ : ℝ), IsTriangulatedPolytope S → ‖n‖ = 1 → IsCap S n c →
      0 < θ → CapAnglesGE S n c θ →
      TiltLT S n c (Φ (S.filter fun p => c ≤ inner ℝ n p).card (capFaces S n c).card θ) →
      ∃ φ, IsNet (capFaces S n c) φ

/-! ## The statements -/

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
  sorry

/-- **Flat Dürer for every flattening vector.**  A single convex polyhedron with
`274·2¹⁸⁴ + 2⁹³ + 6` vertices, rational coordinates and `548·2¹⁸⁴ + 2⁹⁴ + 8` triangular faces has
no net after compression by any factor `0 < s ≤ 1` along any unit vector `u`.  The polyhedron does
not depend on `u` or `s`; for `s = 1` it is not compressed at all. -/
theorem oneSolidAllAxes :
    ∃ S : Finset E3, S.card = 274 * 2 ^ 184 + 2 ^ 93 + 6 ∧ (∀ p ∈ S, ∀ i, ∃ q : ℚ, p i = (q : ℝ)) ∧
      IsTriangulatedPolytope S ∧ (faces S).card = 548 * 2 ^ 184 + 2 ^ 94 + 8 ∧
      ∀ u : E3, ‖u‖ = 1 → ∀ s : ℝ, 0 < s → s ≤ 1 →
        IsTriangulatedPolytope (squeezed S u s) ∧ HasNoNet (faces (squeezed S u s)) := by
  sorry

/-- **Nearly flat convex caps need not unfold.**  For every `δ > 0` there is a convex cap with 71
vertices and 137 triangular faces, cut from a convex polyhedron with triangular faces by a closed
half-space, all of whose faces have normals within angle `δ` of the cap axis, and which has no
net. -/
theorem arbitrarilyFlatOpenCap :
    ∀ δ : ℝ, 0 < δ → ∃ (S : Finset E3) (n : E3) (c : ℝ),
      IsTriangulatedPolytope S ∧ ‖n‖ = 1 ∧ IsCap S n c ∧ TiltLT S n c δ ∧
        (S.filter fun p => c ≤ inner ℝ n p).card = 71 ∧ (capFaces S n c).card = 137 ∧
        HasNoNet (capFaces S n c) := by
  sorry

/-- **The strong flat Dürer conjecture is false**, by the polyhedron of `fixedAxisClosed`. -/
theorem not_strongFlatDurer : ¬ StrongFlatDurer := by
  sorry

/-- **The weak flat Dürer conjecture is false**, by the polyhedron of `oneSolidAllAxes`. -/
theorem not_weakFlatDurer : ¬ WeakFlatDurer := by
  sorry

/-- **Dürer's conjecture is false** (for convex polyhedra with triangular faces). -/
theorem not_durerConjecture : ¬ DurerConjecture := by
  sorry

/-- **The strong flat Dürer conjecture is false even in its weakest form**: some polyhedron has an axis along which no squeeze by a factor `0 < s ≤ 2⁻³²⁷⁶⁸` has a net. -/
theorem not_strongFlatDurerArbitrarilyFlat : ¬ StrongFlatDurerArbitrarilyFlat := by
  sorry

/-- **The weak flat Dürer conjecture is false even in its weakest form**: some polyhedron has no net after any squeeze by `0 < s ≤ 1` along any axis. -/
theorem not_weakFlatDurerArbitrarilyFlat : ¬ WeakFlatDurerArbitrarilyFlat := by
  sorry

/-- **No single flatness threshold makes convex caps unfold.** -/
theorem not_flatCapUniform : ¬ FlatCapUniform := by
  sorry

/-- **Flattening a convex cap along its axis need not produce a net.**  The cap and the squeezes without a net are exhibited by `squeezedOpenCap`. -/
theorem not_flatCapSqueeze : ¬ FlatCapSqueeze := by
  sorry

/-- **Flattening a convex cap along its axis need not produce a net, even in the weakest form.**  The cap and the squeezes without a net are exhibited by `squeezedOpenCap`. -/
theorem not_flatCapSqueezeArbitrarilyFlat : ¬ FlatCapSqueezeArbitrarilyFlat := by
  sorry

/-- **No flatness threshold depending on the numbers of vertices and faces and on a given positive lower bound on the face angles makes convex caps unfold.** -/
theorem not_flatCapShape : ¬ FlatCapShape := by
  sorry

/-- **Sanity check.**  Some convex polyhedron with triangular faces does have a net, so `IsNet`
is satisfiable and the statements above are not vacuous. -/
theorem exists_polytope_with_net :
    ∃ S : Finset E3, IsTriangulatedPolytope S ∧ ∃ φ, IsNet (faces S) φ := by
  sorry

/-- **Squeezing can destroy nets.**  There is a convex polyhedron with 276 vertices, rational
coordinates and 548 triangular faces that has a strict net, while every vertical squeeze of it by a
factor `0 < s ≤ 2⁻³²⁷⁶⁸` is again a convex polyhedron with triangular faces and has no net at all. -/
theorem squeezingDestroysNets :
    ∃ S : Finset E3, S.card = 276 ∧ (∀ p ∈ S, ∀ i, ∃ q : ℚ, p i = (q : ℝ)) ∧
      IsTriangulatedPolytope S ∧ (faces S).card = 548 ∧ (∃ φ, IsStrictNet (faces S) φ) ∧
      ∀ s : ℝ, 0 < s → s ≤ (1 / 2 : ℝ) ^ 32768 →
        IsTriangulatedPolytope (squeezed S e₃ s) ∧ HasNoNet (faces (squeezed S e₃ s)) := by
  sorry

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
  sorry

end FlatDurer
