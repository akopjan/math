module

public import RequestProject.Waist.Sphere

/-!
# Definitions for Akopyan–Karasev, *Waist of balls in hyperbolic and spherical spaces*
(arXiv:1702.07513)

* `BallWaist.unitBallVol m` — the volume `v_m` of the Euclidean unit ball in `ℝ^m`;
* `BallWaist.nbhd d A t` — the closed `t`-neighbourhood of `A` for a distance function `d`;
* `BallWaist.lowerMink`, `BallWaist.upperMink` — the lower and upper `k`-dimensional
  Minkowski contents (1.1) of a subset of an `n`-dimensional space with volume `μ`;
* `BallWaist.capOpen` — open metric balls (caps) on the round sphere `𝕊ⁿ`;
* `BallWaist.hypDist`, `BallWaist.hypVolume`, `BallWaist.hypBall` — the hyperbolic space `ℍⁿ`
  in the Poincaré ball model;
* `BallWaist.riemVol` — the Riemannian volume of an `n`-dimensional Riemannian manifold,
  as the normalized `n`-dimensional Hausdorff measure;
* `BallWaist.modelDist`, `BallWaist.IsCAT` — the comparison distance in the model plane
  `𝕄²_κ` and the `CAT(κ)` condition;
* `BallWaist.modelBallVol κ k R` — the volume of a ball of radius `R` in the model space `𝕄ᵏ_κ`.
-/

@[expose] public section

noncomputable section

namespace BallWaist

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

/-! ### Minkowski content -/

/-- The volume `v_m` of the unit ball of the Euclidean space `ℝ^m`. -/
def unitBallVol (m : ℕ) : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1)

/-- The closed `t`-neighbourhood `ν_t(A)` of a set `A` with respect to a distance function `d`. -/
def nbhd {α : Type*} (d : α → α → ℝ) (A : Set α) (t : ℝ) : Set α :=
  {x | ∃ y ∈ A, d x y ≤ t}

/-- The Minkowski ratio `vol ν_t(A) / (v_{n-k} t^{n-k})` for a subset `A` of an
`n`-dimensional space with distance `d` and volume `μ`. -/
def minkRatio {α : Type*} [MeasurableSpace α] (μ : Measure α) (d : α → α → ℝ) (n k : ℕ)
    (A : Set α) (t : ℝ) : ℝ≥0∞ :=
  μ (nbhd d A t) / (unitBallVol (n - k) * ENNReal.ofReal t ^ (n - k))

/-- The lower `k`-dimensional Minkowski content
`M̲_k(A) = liminf_{t → 0+} vol ν_t(A) / (v_{n-k} t^{n-k})` of a subset `A` of an
`n`-dimensional space with distance `d` and volume `μ` (formula (1.1) of the paper). -/
def lowerMink {α : Type*} [MeasurableSpace α] (μ : Measure α) (d : α → α → ℝ) (n k : ℕ)
    (A : Set α) : ℝ≥0∞ :=
  liminf (minkRatio μ d n k A) (𝓝[>] 0)

/-- The upper `k`-dimensional Minkowski content
`M̄_k(A) = limsup_{t → 0+} vol ν_t(A) / (v_{n-k} t^{n-k})` (formula (1.1) of the paper). -/
def upperMink {α : Type*} [MeasurableSpace α] (μ : Measure α) (d : α → α → ℝ) (n k : ℕ)
    (A : Set α) : ℝ≥0∞ :=
  limsup (minkRatio μ d n k A) (𝓝[>] 0)

/-! ### The round sphere -/

/-- The open ball (cap) of radius `R` around `c` in the round sphere `𝕊ⁿ`, for the geodesic
distance. -/
def capOpen {n : ℕ} (c : Waist.Sph n) (R : ℝ) : Set (Waist.Sph n) :=
  {x | Waist.geoDist x c < R}

/-- The closed ball (cap) of radius `R` around `c` in the round sphere `𝕊ⁿ`, for the geodesic
distance. -/
def capClosed {n : ℕ} (c : Waist.Sph n) (R : ℝ) : Set (Waist.Sph n) :=
  {x | Waist.geoDist x c ≤ R}

/-- A base point (the "north pole" `e₀`) of `𝕊ᵏ`. -/
def pole (k : ℕ) : Waist.Sph k :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-! ### The hyperbolic space (Poincaré ball model) -/

/-- The hyperbolic distance of the Poincaré ball model of `ℍⁿ` (the open unit ball of `ℝⁿ`):
`d(x, y) = arcosh (1 + 2‖x - y‖² / ((1 - ‖x‖²)(1 - ‖y‖²)))`. -/
def hypDist {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.arcosh (1 + 2 * ‖x - y‖ ^ 2 / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)))

/-- The Riemannian volume of `ℍⁿ` in the Poincaré ball model: the measure with density
`(2 / (1 - ‖x‖²))ⁿ` with respect to Lebesgue measure on the open unit ball. -/
def hypVolume (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).withDensity
    fun x => ENNReal.ofReal ((2 / (1 - ‖x‖ ^ 2)) ^ n)

/-- The open hyperbolic ball of radius `R` centred at the origin of the Poincaré ball model. -/
def hypBall (n : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖x‖ < 1 ∧ hypDist x 0 < R}

/-- The closed hyperbolic ball of radius `R` centred at the origin of the Poincaré ball model. -/
def hypClosedBall (n : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖x‖ < 1 ∧ hypDist x 0 ≤ R}

/-! ### Riemannian volume, `CAT(κ)` spaces and model balls -/

/-- The Riemannian volume of an `n`-dimensional Riemannian manifold `M`, realised as the
`n`-dimensional Hausdorff measure of the Riemannian distance, normalized by `v_n / 2ⁿ` (Mathlib's
`μH[n]` carries no normalization constant; with this factor it coincides with Lebesgue measure on
`ℝⁿ` and with the Riemannian volume on every Riemannian manifold). -/
def riemVol (n : ℕ) (M : Type*) [EMetricSpace M] [MeasurableSpace M] [BorelSpace M] :
    Measure M :=
  (unitBallVol n / 2 ^ n) • Measure.hausdorffMeasure (n : ℝ)

/-- The comparison distance in the model plane `𝕄²_κ` of constant curvature `κ`: given a triangle
`p q r` with `|qr| = a`, `|pr| = b`, `|pq| = c` and the point `x` of the side `[q, r]` with
`|qx| = s`, this is `|px|` (Stewart's formula and its spherical and hyperbolic analogues). -/
def modelDist (κ a b c s : ℝ) : ℝ :=
  if κ = 0 then
    Real.sqrt (((a - s) * c ^ 2 + s * b ^ 2) / a - s * (a - s))
  else if 0 < κ then
    Real.arccos ((Real.cos (√κ * c) * Real.sin (√κ * (a - s)) +
        Real.cos (√κ * b) * Real.sin (√κ * s)) / Real.sin (√κ * a)) / √κ
  else
    Real.arcosh ((Real.cosh (√(-κ) * c) * Real.sinh (√(-κ) * (a - s)) +
        Real.cosh (√(-κ) * b) * Real.sinh (√(-κ) * s)) / Real.sinh (√(-κ) * a)) / √(-κ)

/-- `r` is smaller than the diameter `D_κ` of the model space (`D_κ = π / √κ` for `κ > 0`,
`D_κ = ∞` otherwise). -/
def BelowDiam (κ r : ℝ) : Prop := κ ≤ 0 ∨ r < Real.pi / √κ

/-- `γ` parametrizes (by arc length, on `[0, dist x y]`) a geodesic segment from `x` to `y`. -/
def IsGeodesicSeg {M : Type*} [MetricSpace M] (γ : ℝ → M) (x y : M) : Prop :=
  γ 0 = x ∧ γ (dist x y) = y ∧
    ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), dist (γ s) (γ t) = |s - t|

/-- The `CAT(κ)` condition for a metric space (Gromov; Bridson–Haefliger, Prop. II.1.7):
points at distance `< D_κ` are joined by geodesic segments, and in every geodesic triangle of
perimeter `< 2 D_κ` the distance from a vertex to a point of the opposite side is at most the
corresponding distance in the comparison triangle in `𝕄²_κ`. -/
def IsCAT (κ : ℝ) (M : Type*) [MetricSpace M] : Prop :=
  (∀ x y : M, BelowDiam κ (dist x y) → ∃ γ : ℝ → M, IsGeodesicSeg γ x y) ∧
  ∀ (p q r : M) (γ : ℝ → M), BelowDiam κ ((dist p q + dist q r + dist r p) / 2) →
    IsGeodesicSeg γ q r → 0 < dist q r → ∀ s ∈ Icc 0 (dist q r),
      dist p (γ s) ≤ modelDist κ (dist q r) (dist p r) (dist p q) s

/-- The generalized sine `sn_κ`: `sin (√κ r) / √κ`, `r` or `sinh (√-κ r) / √-κ`. -/
def snK (κ r : ℝ) : ℝ :=
  if κ = 0 then r
  else if 0 < κ then Real.sin (√κ * r) / √κ
  else Real.sinh (√(-κ) * r) / √(-κ)

/-- The volume of a ball of radius `R` in the `k`-dimensional model space `𝕄ᵏ_κ` of constant
curvature `κ`: `k v_k ∫₀^R sn_κ(r)^{k-1} dr`. -/
def modelBallVol (κ : ℝ) (k : ℕ) (R : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (k * (unitBallVol k).toReal * ∫ r in (0 : ℝ)..R, snK κ r ^ (k - 1))

end BallWaist
