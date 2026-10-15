module

public import RequestProject.BallWaist.Statements

/-!
# Theorems 1.2 and 6.1 of Akopyan–Karasev (arXiv:1702.07513) — statements only

* `BallWaist.waist_CAT_ball` — Theorem 1.2 (balls in `CAT(κ)` Riemannian manifolds);
* `BallWaist.minkowski_monotone` — Theorem 6.1 (monotonicity of the Minkowski content under
  `1`-Lipschitz maps).

Both remain `sorry`: the paper's proof of Theorem 6.1 uses the Nash isometric embedding theorem
and Kneser–Poulsen-type volume estimates, and Theorem 1.2 is derived from Theorem 6.1 via the
Riemannian exponential map; none of this is available in Mathlib.  Nothing else in the project
depends on this file; it forms the separate library `OpenProblems`, which is not part of the
default build (`lake build OpenProblems` builds it and reports the two `sorry`s).

The Riemannian manifolds are Mathlib's `C^∞` Riemannian manifolds modelled on `ℝⁿ`
(`IsRiemannianManifold`), with their Riemannian distance and the Riemannian volume `riemVol`;
the target of `f` is `ℝ^{n-k}` (in the paper `k` is the dimension of the fibres).
-/

@[expose] public section

noncomputable section

namespace BallWaist

open MeasureTheory Metric Set Filter Topology Manifold Bundle
open scoped ENNReal ContDiff

/-- **Theorem 1.2.**  Let `M` be an `n`-dimensional complete Riemannian manifold which is
`CAT(κ)`, and let `B_M(R) ⊂ M` be a (closed) ball of radius `R`, with `R < π / √κ` if `κ > 0`.
Then for every map `f : B_M(R) → ℝ^{n-k}` continuous on the ball, with `0 < k ≤ n`, there is `y`
such that the upper `k`-dimensional Minkowski content of the fibre `f⁻¹(y)` is at least the volume
of the `k`-dimensional ball of radius `R` in the model space `𝕄ᵏ_κ`. -/
theorem waist_CAT_ball {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) {κ : ℝ}
    {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
    (hM : IsCAT κ M) (p : M) {R : ℝ} (hR : BelowDiam κ R)
    (f : M → EuclideanSpace ℝ (Fin (n - k))) (hf : ContinuousOn f (closedBall p R)) :
    ∃ y, modelBallVol κ k R ≤
      upperMink (riemVol n M) dist n k (closedBall p R ∩ f ⁻¹' {y}) := by
  sorry

/-- **Theorem 6.1 (monotonicity of the Minkowski content).**  Let `M` and `N` be complete
Riemannian manifolds (of dimensions `m` and `n`), `X ⊆ M` compact and `f : X → N` a `1`-Lipschitz
map.  Then `M̲_k(f(X), N) ≤ M̄_k(X, M)` (for `k ≤ m, n`). -/
theorem minkowski_monotone {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 m) x)]
    [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (fun x : M ↦ TangentSpace (𝓡 m) x)]
    [IsRiemannianManifold (𝓡 m) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
    {N : Type*} [MetricSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [RiemannianBundle (fun x : N ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : N ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) N] [CompleteSpace N] [MeasurableSpace N] [BorelSpace N]
    {X : Set M} (hX : IsCompact X) {f : M → N} (hf : LipschitzOnWith 1 f X) :
    lowerMink (riemVol n N) dist n k (f '' X) ≤ upperMink (riemVol m M) dist m k X := by
  sorry

end BallWaist
