module

public import Mathlib

/-!
# Basic definitions for Klartag's waist theorems

B. Klartag, *Convex geometry and waist inequalities*, GAFA 27 (2017), arXiv:1608.04121.

* `EE n` : the Euclidean space `ℝⁿ`.
* `gaussDens n`, `gaussMeasure n` : the standard Gaussian density and measure `γ_n` on `ℝⁿ`.
* `LogConcave`, `LogConcaveE` : log-concave functions with real, resp. `ℝ≥0∞`, values.
* `openCube n` : the open unit cube `(0,1)ⁿ`.
* `lowerMinkowski ℓ A` : the lower Minkowski `(n-ℓ)`-volume
  `Vol*_{n-ℓ}(A) = liminf_{ε → 0⁺} Vol_n(A + εBⁿ) / (β_ℓ εˡ)`, where `β_ℓ εˡ` is the volume of
  the `ℓ`-dimensional ball of radius `ε`.
-/

@[expose] public section

noncomputable section

namespace Klartag

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal Pointwise

/-- The Euclidean space `ℝⁿ`. -/
abbrev EE (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The standard Gaussian density on `ℝⁿ`: `(2π)^{-n/2} exp(-|x|²/2)`. -/
def gaussDens (n : ℕ) (x : EE n) : ℝ :=
  (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)

/-- The standard Gaussian measure `γ_n` on `ℝⁿ`. -/
def gaussMeasure (n : ℕ) : Measure (EE n) :=
  volume.withDensity fun x => ENNReal.ofReal (gaussDens n x)

/-- A nonnegative real function is log-concave if
`φ((1-λ)x + λy) ≥ φ(x)^{1-λ} φ(y)^λ` for `0 < λ < 1`. -/
def LogConcave {V : Type*} [AddCommGroup V] [Module ℝ V] (φ : V → ℝ) : Prop :=
  ∀ x y : V, ∀ l : ℝ, 0 < l → l < 1 → φ x ^ (1 - l) * φ y ^ l ≤ φ ((1 - l) • x + l • y)

/-- Log-concavity for `ℝ≥0∞`-valued functions. -/
def LogConcaveE {V : Type*} [AddCommGroup V] [Module ℝ V] (φ : V → ℝ≥0∞) : Prop :=
  ∀ x y : V, ∀ l : ℝ, 0 < l → l < 1 → φ x ^ (1 - l) * φ y ^ l ≤ φ ((1 - l) • x + l • y)

/-- The open unit cube `(0,1)ⁿ`. -/
def openCube (n : ℕ) : Set (EE n) := {x | ∀ i, 0 < x i ∧ x i < 1}

/-- The lower Minkowski `(n-ℓ)`-dimensional volume of `A ⊆ ℝⁿ`:
`liminf_{ε → 0⁺} Vol_n(A + εBⁿ) / Vol_ℓ(εB^ℓ)`. -/
def lowerMinkowski {n : ℕ} (ℓ : ℕ) (A : Set (EE n)) : ℝ≥0∞ :=
  liminf (fun ε : ℝ => volume (A + closedBall (0 : EE n) ε) / volume (closedBall (0 : EE ℓ) ε))
    (𝓝[>] 0)

/-- `Q ⊆ ℝⁿ` is an `(ℓ, δ)`-pancake: it lies in the `δ`-neighbourhood of an affine `ℓ`-dimensional
subspace (the range of an affine isometric embedding of `ℝˡ`). -/
def IsPancake {n : ℕ} (ℓ : ℕ) (δ : ℝ) (Q : Set (EE n)) : Prop :=
  ∃ e : EE ℓ →ᵃⁱ[ℝ] EE n, ∀ x ∈ Q, ∃ s : EE ℓ, dist x (e s) ≤ δ

/-- **The `(B, ℓ, I)`-peak property** of a density `φ` (Klartag's Definition 4.1, with `V` the
unit ball): for every affine `ℓ`-dimensional subspace `E = e(ℝˡ)` and every log-concave weight
`ψ` on `E` (here: upper semicontinuous with bounded support, which is the case needed in the
proof), the measure `φ ψ` on `E` has a point `s₀` with
`∫_{B(s₀, r)} φ ψ ≥ I(r) ∫ φ ψ` for all `r ≥ 0`. -/
def PeakProperty {n : ℕ} (φ : EE n → ℝ) (ℓ : ℕ) (I : ℝ → ℝ) : Prop :=
  ∀ (e : EE ℓ →ᵃⁱ[ℝ] EE n) (ψ : EE ℓ → ℝ), (∀ s, 0 ≤ ψ s) → LogConcave ψ →
    UpperSemicontinuous ψ → Bornology.IsBounded (Function.support ψ) →
    0 < ∫⁻ s, ENNReal.ofReal (φ (e s) * ψ s) → ∫⁻ s, ENNReal.ofReal (φ (e s) * ψ s) < ⊤ →
    ∃ s₀ : EE ℓ, ∀ r : ℝ, 0 ≤ r →
      ENNReal.ofReal (I r) * ∫⁻ s, ENNReal.ofReal (φ (e s) * ψ s) ≤
        ∫⁻ s in closedBall s₀ r, ENNReal.ofReal (φ (e s) * ψ s)

end Klartag

end
