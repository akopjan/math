module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Logic.Relation

public section

/-!
# Definitions (library copy)

These are, word for word, the definitions of `Challenge.lean`.  `comparator.json` lists them under
`definition_names`, so the comparator checks that the two copies agree.  The proof development
imports this file; it never imports `Challenge`.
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

end FlatDurer
