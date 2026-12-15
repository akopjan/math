module

public import FlatDurer.Defs

public section

/-!
# Further forms of the conjectures

The definitions below are, word for word, those of `Challenge.lean`.
-/

namespace FlatDurer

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

end FlatDurer
