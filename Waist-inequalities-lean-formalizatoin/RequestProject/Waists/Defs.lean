module

public import Mathlib

/-! Definitions of `Challenge.lean`, copied verbatim (the comparator checks that they agree). -/

@[expose] public section

noncomputable section

namespace Waists

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

/-- The Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Neighbourhoods and Minkowski content -/

/-- The closed `t`-neighbourhood `A + t` of `A` for a distance function `d`. -/
def nbhd {X : Type*} (d : X → X → ℝ) (A : Set X) (t : ℝ) : Set X :=
  {x | ∃ a ∈ A, d x a ≤ t}

/-- The lower Minkowski content of `A` in codimension `k`:
`liminf_{t → 0⁺} μ(A + t) / vol Bᵏ(t)`.  For a nice `(n-k)`-dimensional `A` in an
`n`-dimensional space this is its `(n-k)`-dimensional volume. -/
def minkowski {X : Type*} [MeasurableSpace X] (μ : Measure X) (d : X → X → ℝ) (k : ℕ)
    (A : Set X) : ℝ≥0∞ :=
  liminf (fun t => μ (nbhd d A t) / volume (closedBall (0 : E k) t)) (𝓝[>] 0)

/-! ### The round sphere -/

/-- The unit sphere `𝕊ⁿ ⊂ ℝⁿ⁺¹`. -/
abbrev S (n : ℕ) := sphere (0 : E (n + 1)) 1

/-- The Riemannian volume of `𝕊ⁿ`. -/
def sphereVol (n : ℕ) : Measure (S n) := volume.toSphere

/-- The geodesic distance on `𝕊ⁿ`. -/
def angle {n : ℕ} (x y : S n) : ℝ := InnerProductGeometry.angle (x : E (n + 1)) y

/-- The equatorial sphere `𝕊ⁿ⁻ᵏ ⊂ 𝕊ⁿ`: the last `k` coordinates vanish. -/
def equator (n k : ℕ) : Set (S n) := {x | ∀ i : Fin (n + 1), n - k < i → (x : E (n + 1)) i = 0}

/-- The closed ball (cap) of radius `R` about `c` in `𝕊ⁿ`. -/
def cap {n : ℕ} (c : S n) (R : ℝ) : Set (S n) := {x | angle x c ≤ R}

/-! ### Gaussian space and the cube -/

/-- The standard Gaussian measure `γₙ` on `ℝⁿ`. -/
def gauss (n : ℕ) : Measure (E n) :=
  volume.withDensity fun x => ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))

/-- The open unit cube `(0,1)ⁿ`. -/
def cube (n : ℕ) : Set (E n) := {x | ∀ i, 0 < x i ∧ x i < 1}

/-! ### Hyperbolic space (Poincaré ball model) -/

/-- The hyperbolic distance on the open unit ball of `ℝⁿ`. -/
def hypDist {n : ℕ} (x y : E n) : ℝ :=
  Real.arcosh (1 + 2 * ‖x - y‖ ^ 2 / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)))

/-- The hyperbolic volume: density `(2 / (1 - ‖x‖²))ⁿ` on the open unit ball. -/
def hypVol (n : ℕ) : Measure (E n) :=
  (volume.restrict (ball (0 : E n) 1)).withDensity fun x => ENNReal.ofReal ((2 / (1 - ‖x‖ ^ 2)) ^ n)

/-- The closed hyperbolic ball of radius `R` about the origin. -/
def hypBall (n : ℕ) (R : ℝ) : Set (E n) := {x | ‖x‖ < 1 ∧ hypDist x 0 ≤ R}

end Waists
