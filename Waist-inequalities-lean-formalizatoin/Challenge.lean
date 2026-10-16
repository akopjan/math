module

public import Mathlib

/-!
# Waist inequalities

A *waist inequality* says that every continuous map `f : X → ℝᵏ` has a large fibre.
This file states nine of them; `Solution.lean` proves them all.

| space `X`                         | size of the fibre `f⁻¹(y)`          | is at least                |
|-----------------------------------|-------------------------------------|----------------------------|
| round sphere `𝕊ⁿ`                 | volume of every `t`-neighbourhood   | same for `𝕊ⁿ⁻ᵏ ⊂ 𝕊ⁿ`       |
| round sphere `𝕊ⁿ` (Hausdorff)     | unnormalized `(n-k)`-dim `μH`       | `1 / (12 · 4ⁿ · 3ᵏ)`       |
| Gaussian space `(ℝⁿ, γₙ)`         | measure of every `t`-neighbourhood  | same for `ℝⁿ⁻ᵏ ⊂ ℝⁿ`       |
| open unit cube `(0,1)ⁿ`           | Minkowski content                   | `1`                        |
| ball of radius `R` in `ℝⁿ`        | Minkowski content                   | `vol B^{n-k}(R)` in `ℝⁿ⁻ᵏ` |
| ball of radius `R < π` in `𝕊ⁿ`    | Minkowski content                   | `vol B^{n-k}(R)` in `𝕊ⁿ⁻ᵏ` |
| ball of radius `R` in `ℍⁿ`        | Minkowski content                   | `vol B^{n-k}(R)` in `ℍⁿ⁻ᵏ` |
| ellipsoid with axes `a₁ ≤ … ≤ aₙ` | Minkowski content                   | `a₁ ⋯ a_{n-k} vol B^{n-k}` |
| box `(0, a₁) × ⋯ × (0, aₙ)`       | Minkowski content                   | `a₁ ⋯ a_{n-k}`             |

References: Gromov (2003) and Memarian (arXiv:0911.3972) based on Klartag for the sphere; Gromov (2003, §1.2)
for the Hausdorff waist problem on the sphere (where the sharp constant vol(𝕊ⁿ⁻ᵏ) was conjectured), for which
an explicit positive lower bound on the unnormalized Hausdorff measure `μH[n - k]` is proved via Akopyan's
modification of Klartag's argument (arXiv:1608.04121) combining localization with Frostman measures and
hemispherical projection;
Gromov and Klartag (arXiv:1608.04121) for the Gaussian space and the cube;
Akopyan–Karasev (arXiv:1608.06279) for the Euclidean ball, ellipsoid, and box;
Akopyan–Karasev (arXiv:1702.07513) for the spherical and hyperbolic balls.

The proofs below are intentionally `sorry`: this file is the *statement* side of the comparator
check (see `COMPARATOR.md`), so building it reports nine `declaration uses sorry` warnings.
It is not part of the default `lake build`.
-/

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

/-! ### The theorems -/

/-- **Waist of the sphere** (Gromov, Memarian based on Klartag). -/
theorem sphere_waist {n k : ℕ} (hk : k ≤ n) (f : S n → E k) (hf : Continuous f) :
    ∃ y, ∀ t > 0, sphereVol n (nbhd angle (equator n k) t) ≤ sphereVol n (nbhd angle (f ⁻¹' {y}) t) := by
  sorry

/-- **Explicit unnormalized Hausdorff-measure lower bound on spherical fibers**
(Akopyan modification of Klartag's argument).
For every continuous `f : 𝕊ⁿ → ℝᵏ` with `1 ≤ k ≤ n`, there exists a fibre whose
unnormalized `(n - k)`-dimensional Hausdorff measure `μH[n - k]` (in the chordal metric induced from
`ℝⁿ⁺¹`) is bounded below by the explicit positive constant `1 / (12 · 4ⁿ · 3ᵏ)`.

Here `μH[d]` (`MeasureTheory.Measure.hausdorffMeasure d`) is Mathlib's unnormalized Hausdorff measure,
defined directly from coverings via `∑ (ediam Sᵢ) ^ d` without the unit-ball normalization factor
`ω_d / 2^d = vol(B^d(1/2))` (for instance, in dimension `d = 2` the conventionally normalized
Hausdorff measure is `(π / 4) · μH[2]`). Multiplying by `ω_{n-k} / 2^{n-k}` yields the corresponding
explicit positive lower bound for conventionally normalized Hausdorff measure; moreover, since geodesic
distance on `𝕊ⁿ` is at least chordal distance, the geodesic Hausdorff measure is at least as large.

Gromov (2003, §1.2) conjectured the sharp lower bound `vol 𝕊ⁿ⁻ᵏ` for the Hausdorff measure of fibers.
While the sharp constant remains open for `1 < k < n`, this theorem establishes an explicit, positive
lower bound depending only on `n` and `k`, without claiming the sharp constant of Gromov's conjecture.

Unlike the tubular neighborhood estimate (`sphere_waist`), this provides an unconditional lower bound
on the Hausdorff measure itself, which does not follow from tubular limits because Hausdorff measure
lacks upper semicontinuity. The bound is obtained by proving a fiber bound on the Euclidean unit ball
`Bⁿ` via discrete Frostman center measures and Prokhorov weak convergence, then transferring to `𝕊ⁿ`
via the 1-Lipschitz coordinate projection of the upper hemisphere. -/
theorem sphere_hausdorff_waist {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (f : S n → E k)
    (hf : Continuous f) :
    ∃ y, ((12 : ℝ≥0∞) * 4 ^ n * 3 ^ k)⁻¹ ≤ μH[((n - k : ℕ) : ℝ)] (f ⁻¹' {y}) := by
  sorry

/-- **Gaussian waist** (Gromov, Klartag). -/
theorem gauss_waist {n k : ℕ} (hk : k ≤ n) (f : E n → E k) (hf : Continuous f) :
    ∃ y, ∀ t > 0, gauss k (closedBall 0 t) ≤ gauss n (nbhd dist (f ⁻¹' {y}) t) := by
  sorry

/-- **Waist of the cube** (Klartag). -/
theorem cube_waist {n k : ℕ} (hk : k ≤ n) (f : E n → E k) (hf : ContinuousOn f (cube n)) :
    ∃ y, 1 ≤ minkowski volume dist k (cube n ∩ f ⁻¹' {y}) := by
  sorry

/-- **Waist of the Euclidean ball** (Akopyan–Karasev). -/
theorem ball_waist {n k : ℕ} (hk : k ≤ n) (c : E n) (R : ℝ) (f : E n → E k)
    (hf : ContinuousOn f (closedBall c R)) :
    ∃ y, volume (closedBall (0 : E (n - k)) R) ≤ minkowski volume dist k (closedBall c R ∩ f ⁻¹' {y}) := by
  sorry

/-- **Waist of a spherical ball** (Akopyan–Karasev). -/
theorem sphere_ball_waist {n k : ℕ} (hk : k < n) (c : S n) (c' : S (n - k)) {R : ℝ} (hR : R < Real.pi)
    (f : S n → E k) (hf : ContinuousOn f (cap c R)) :
    ∃ y, sphereVol (n - k) (cap c' R) ≤ minkowski (sphereVol n) angle k (cap c R ∩ f ⁻¹' {y}) := by
  sorry

/-- **Waist of a hyperbolic ball** (Akopyan–Karasev). -/
theorem hyp_ball_waist {n k : ℕ} (hk : k < n) (R : ℝ) (f : E n → E k) (hf : ContinuousOn f (hypBall n R)) :
    ∃ y, hypVol (n - k) (hypBall (n - k) R) ≤ minkowski (hypVol n) hypDist k (hypBall n R ∩ f ⁻¹' {y}) := by
  sorry

/-- **Waist of an ellipsoid** (Akopyan–Karasev, Corollary 1).
For semi-axes `a₁ ≤ … ≤ aₙ`, every continuous map from the ellipsoid to `ℝᵏ` has a fibre
with Minkowski content bounded below by `a₁ ⋯ a_{n-k} vol B^{n-k}(1)`. -/
theorem ellipsoid_waist {n k : ℕ} (hk : k < n) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hmono : Monotone a) (f : E n → E k) (hf : ContinuousOn f {x | ∑ i, (x i / a i) ^ 2 ≤ 1}) :
    ∃ y, ENNReal.ofReal (∏ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < n - k), a i) *
        volume (closedBall (0 : E (n - k)) 1) ≤
      minkowski volume dist k ({x | ∑ i, (x i / a i) ^ 2 ≤ 1} ∩ f ⁻¹' {y}) := by
  sorry

/-- **Waist of a box / parallelotope** (Akopyan–Karasev, Corollary 2).
For side lengths `a₁ ≤ … ≤ aₙ`, every continuous map from the box `(0, a₁) × ⋯ × (0, aₙ)` to `ℝᵏ`
has a fibre with Minkowski content bounded below by `a₁ ⋯ a_{n-k}`. -/
theorem box_waist {n k : ℕ} (hk : k < n) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hmono : Monotone a) (f : E n → E k) (hf : ContinuousOn f {x | ∀ i, 0 < x i ∧ x i < a i}) :
    ∃ y, ENNReal.ofReal (∏ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < n - k), a i) ≤
      minkowski volume dist k ({x | ∀ i, 0 < x i ∧ x i < a i} ∩ f ⁻¹' {y}) := by
  sorry

end Waists
