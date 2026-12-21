module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.SeparatedMap

/-!
# Isometric PL approximation in positive codimension

The same statement covers immersions and embeddings. The two piecewise
conditions may use different finite subdivisions of the same polyhedron.
-/

@[expose] public section

open Geometry Topology

namespace PL

abbrev 𝔼 (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The closed simplex spanned by the vertices of a face. -/
def simplex {m : ℕ} (σ : Finset (𝔼 m)) : Set (𝔼 m) :=
  convexHull ℝ (σ : Set (𝔼 m))

/-- A finite piecewise Euclidean polyhedron of dimension at most `n`.
The auxiliary realization in dimension `m` supplies the topology.
The charts give each face its own Euclidean metric, agreeing on overlaps. -/
structure Polyhedron (n : ℕ) where
  m : ℕ
  K : SimplicialComplex ℝ (𝔼 m)
  finite : K.faces.Finite
  chart : K.faces → (𝔼 m →ᵃ[ℝ] 𝔼 n)
  faithful : ∀ σ, Set.InjOn (chart σ) (simplex σ.val)
  compatible : ∀ σ τ,
    ∀ x ∈ simplex σ.val ∩ simplex τ.val, ∀ y ∈ simplex σ.val ∩ simplex τ.val,
      dist (chart σ x) (chart σ y) = dist (chart τ x) (chart τ y)

namespace Polyhedron

variable {n N : ℕ} (X : Polyhedron n)

instance : CoeSort (Polyhedron n) Type := ⟨fun X ↦ ↥X.K.space⟩

/-- The norm on `C(X, 𝔼 N)` is the uniform norm. -/
instance compactSpace : CompactSpace X := by
  apply isCompact_iff_compactSpace.mp
  exact X.finite.isCompact_biUnion fun σ _ ↦ σ.finite_toSet.isCompact_convexHull ℝ

/-- On each simplex of a finite subdivision, `f` is given in Euclidean
coordinates by an affine map satisfying `P`.

On a lower-dimensional simplex a short affine map extends by orthogonal
projection. An isometric one extends by completing orthonormal frames
when `n ≤ N`. Thus the use of whole-space affine maps loses no generality. -/
def PiecewiseAffine (P : (𝔼 n → 𝔼 N) → Prop) (f : C(X, 𝔼 N)) : Prop :=
  ∃ T : SimplicialComplex ℝ (𝔼 X.m),
    T.faces.Finite ∧ T.space = X.K.space ∧
    ∀ τ ∈ T.faces, ∃ σ : X.K.faces,
      simplex τ ⊆ simplex σ.val ∧
      ∃ A : 𝔼 n →ᵃ[ℝ] 𝔼 N, P A ∧
        ∀ x : X, x.val ∈ simplex τ → f x = A (X.chart σ x.val)

end Polyhedron

/-- Every short PL immersion can be uniformly approximated by piecewise
isometric PL immersions. For an embedding the approximant is an embedding. -/
theorem isometric_approximation {n N : ℕ} (hcodim : n < N)
    (X : Polyhedron n) (f₀ : C(X, 𝔼 N))
    (hshort : X.PiecewiseAffine (LipschitzWith 1) f₀)
    (himm : IsLocallyInjective f₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C(X, 𝔼 N), ‖f - f₀‖ < ε ∧
      X.PiecewiseAffine Isometry f ∧
      IsLocallyInjective f ∧
      (IsEmbedding f₀ → IsEmbedding f) := by
  sorry

end PL
