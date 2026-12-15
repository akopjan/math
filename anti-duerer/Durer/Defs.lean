module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Logic.Relation

public section

/-!
# Dürer's Conjecture and Flat Variants — Formal Definitions

Verbatim match to the `FlatDurer` (`Challenge.lean`) specification for strictly convex
triangulated polyhedra and edge unfoldings, plus quantitative metric predicates for our
record-breaking counterexamples (zero degree-3 vertices, angle bounds, spread, finite height).
-/

namespace Durer

/-- Euclidean three-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The Euclidean plane, in which nets are laid out. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-! ## Convex polyhedra with triangular faces -/

/-- `T` is a triangular face of `conv(S)`: three points of `S` in a plane `⟪n, x⟫ = c`
with every other point of `S` strictly on one side. -/
@[expose] def IsFace (S T : Finset E3) : Prop :=
  T ⊆ S ∧ T.card = 3 ∧
    ∃ (n : E3) (c : ℝ), (∀ p ∈ T, inner ℝ n p = c) ∧ ∀ p ∈ S, p ∉ T → inner ℝ n p < c

open Classical in
/-- The set of all triangular faces of the convex hull of `S`. -/
@[expose] noncomputable def faces (S : Finset E3) : Finset (Finset E3) :=
  S.powerset.filter (IsFace S)

/-- `S` is the vertex set of a strictly convex polyhedron all of whose faces are triangles. -/
@[expose] def IsTriangulatedPolytope (S : Finset E3) : Prop :=
  (∀ p ∈ S, p ∈ (convexHull ℝ (S : Set E3)).extremePoints ℝ) ∧
  (interior (convexHull ℝ (S : Set E3))).Nonempty ∧
  ∀ x ∈ frontier (convexHull ℝ (S : Set E3)), ∃ T, IsFace S T ∧ x ∈ convexHull ℝ (T : Set E3)

/-! ## Edge unfoldings -/

/-- A development of a family `F` of triangles: each triangle is mapped isometrically to `E2`. -/
@[expose] def IsDevelopment (F : Finset (Finset E3)) (φ : Finset E3 → E3 → E2) : Prop :=
  ∀ T ∈ F, ∀ p ∈ T, ∀ q ∈ T, dist (φ T p) (φ T q) = dist p q

/-- Two triangles are hinged in `φ` when they share an edge whose endpoints match in `E2`. -/
@[expose] def Hinged (φ : Finset E3 → E3 → E2) (T T' : Finset E3) : Prop :=
  ∃ p q, p ≠ q ∧ p ∈ T ∧ q ∈ T ∧ p ∈ T' ∧ q ∈ T' ∧ φ T p = φ T' p ∧ φ T q = φ T' q

/-- The development is in one piece. -/
@[expose] def IsConnected (F : Finset (Finset E3)) (φ : Finset E3 → E3 → E2) : Prop :=
  ∀ T ∈ F, ∀ T' ∈ F, Relation.ReflTransGen (fun A B => A ∈ F ∧ B ∈ F ∧ Hinged φ A B) T T'

/-- The planar image of the triangle `T`. -/
@[expose] def tile (φ : Finset E3 → E3 → E2) (T : Finset E3) : Set E2 :=
  convexHull ℝ (φ T '' (T : Set E3))

/-- Two distinct triangles have intersecting interiors in the layout. -/
@[expose] def Overlaps (F : Finset (Finset E3)) (φ : Finset E3 → E3 → E2) : Prop :=
  ∃ T ∈ F, ∃ T' ∈ F, T ≠ T' ∧ (interior (tile φ T) ∩ interior (tile φ T')).Nonempty

/-- A net (nonoverlapping connected edge unfolding) of `F`. -/
@[expose] def IsNet (F : Finset (Finset E3)) (φ : Finset E3 → E3 → E2) : Prop :=
  IsDevelopment F φ ∧ IsConnected F φ ∧ ¬ Overlaps F φ

/-- `F` admits a connected development, and every connected development overlaps. -/
@[expose] def HasNoNet (F : Finset (Finset E3)) : Prop :=
  (∃ φ, IsDevelopment F φ ∧ IsConnected F φ) ∧ ∀ φ, ¬ IsNet F φ

/-! ## Flattening along an axis & Convex caps -/

/-- Compression by factor `s` along unit vector `u`. -/
@[expose] noncomputable def squeeze (u : E3) (s : ℝ) (x : E3) : E3 :=
  x - ((1 - s) * inner ℝ u x) • u

open Classical in
/-- The vertex set of the squeezed polyhedron. -/
@[expose] noncomputable def squeezed (S : Finset E3) (u : E3) (s : ℝ) : Finset E3 :=
  S.image (squeeze u s)

/-- The vertical unit vector. -/
@[expose] noncomputable def e₃ : E3 := EuclideanSpace.single 2 1

open Classical in
/-- The faces of the polyhedron contained in the closed half-space `c ≤ ⟪n, x⟫`. -/
@[expose] noncomputable def capFaces (S : Finset E3) (n : E3) (c : ℝ) : Finset (Finset E3) :=
  (faces S).filter fun T => ∀ p ∈ T, c ≤ inner ℝ n p

/-- The half-space `c ≤ ⟪n, x⟫` cuts the boundary cleanly along edges into a convex cap. -/
@[expose] def IsCap (S : Finset E3) (n : E3) (c : ℝ) : Prop :=
  frontier (convexHull ℝ (S : Set E3)) ∩ {x | c ≤ inner ℝ n x} =
    ⋃ T ∈ capFaces S n c, convexHull ℝ (T : Set E3)

/-- Every face of the cap has outward unit normal within angle `δ` of `n`. -/
@[expose] def TiltLT (S : Finset E3) (n : E3) (c δ : ℝ) : Prop :=
  ∀ T ∈ capFaces S n c, ∃ (ν : E3) (b : ℝ), ‖ν‖ = 1 ∧ (∀ p ∈ T, inner ℝ ν p = b) ∧
    (∀ p ∈ S, p ∉ T → inner ℝ ν p < b) ∧ InnerProductGeometry.angle ν n < δ

/-! ## Quantitative shape & quality predicates -/

/-- All coordinates of every vertex in `S` are rational numbers. -/
@[expose] def IsRationalPolytope (S : Finset E3) : Prop :=
  ∀ p ∈ S, ∀ i, ∃ q : ℚ, p i = (q : ℝ)

open Classical in
/-- Every vertex of `S` is incident to at least `d` triangular faces (equivalently degree `≥ d`). -/
@[expose] def MinVertexDegreeGE (S : Finset E3) (d : ℕ) : Prop :=
  ∀ p ∈ S, d ≤ ((faces S).filter fun T => p ∈ T).card

/-- Every corner angle of every triangle in `F` is strictly less than `θ`. -/
@[expose] def MaxFaceAngleLT (F : Finset (Finset E3)) (θ : ℝ) : Prop :=
  ∀ T ∈ F, ∀ p ∈ T, ∀ q ∈ T, ∀ r ∈ T, p ≠ q → p ≠ r → q ≠ r →
    InnerProductGeometry.angle (q - p) (r - p) < θ

/-- Every corner angle of every triangle in `F` is at least `θ`. -/
@[expose] def MinFaceAngleGE (F : Finset (Finset E3)) (θ : ℝ) : Prop :=
  ∀ T ∈ F, ∀ p ∈ T, ∀ q ∈ T, ∀ r ∈ T, p ≠ q → p ≠ r → q ≠ r →
    θ ≤ InnerProductGeometry.angle (q - p) (r - p)

/-- Minimum distinct vertex distance is at least `ρ` times the maximum distinct vertex distance. -/
@[expose] def MinEdgeRatioGE (S : Finset E3) (ρ : ℝ) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ a ∈ S, ∀ b ∈ S, ρ * dist a b ≤ dist p q

/-! ## The conjectures -/

/-- **Dürer's conjecture**, for strictly convex triangulated polyhedra. -/
@[expose] def DurerConjecture : Prop :=
  ∀ S : Finset E3, IsTriangulatedPolytope S → ∃ φ, IsNet (faces S) φ

/-- **Strong flat Dürer conjecture**. -/
@[expose] def StrongFlatDurer : Prop :=
  ∀ S : Finset E3, IsTriangulatedPolytope S → ∀ u : E3, ‖u‖ = 1 →
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → ∃ φ, IsNet (faces (squeezed S u s)) φ

/-- **Flat cap uniform conjecture**. -/
@[expose] def FlatCapUniform : Prop :=
  ∃ Φ : ℝ, 0 < Φ ∧ ∀ (S : Finset E3) (n : E3) (c : ℝ), IsTriangulatedPolytope S → ‖n‖ = 1 →
    IsCap S n c → TiltLT S n c Φ → ∃ φ, IsNet (capFaces S n c) φ

/-- **Flat cap squeeze conjecture**. -/
@[expose] def FlatCapSqueeze : Prop :=
  ∀ (S : Finset E3) (n : E3) (c : ℝ), IsTriangulatedPolytope S → ‖n‖ = 1 → IsCap S n c →
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ∃ φ, IsNet (capFaces (squeezed S n s) n (s * c)) φ

end Durer
