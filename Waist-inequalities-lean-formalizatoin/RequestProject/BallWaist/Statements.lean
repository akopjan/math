module

public import RequestProject.BallWaist.SphereMain
public import RequestProject.BallWaist.HypMain
public import RequestProject.BallWaist.TopDim

/-!
# Main theorems of Akopyan–Karasev, *Waist of balls in hyperbolic and spherical spaces*
(arXiv:1702.07513)

* `BallWaist.waist_spherical_ball` — Theorem 1.1, spherical case;
* `BallWaist.waist_hyperbolic_ball` — Theorem 1.1, hyperbolic case.

Both are proved without `sorry`, from `SphereMain.lean` (spherical case) and `HypMain.lean`
(hyperbolic case), which transfer Gromov's waist theorem from `𝕊ⁿ` (proved in
`RequestProject/Waist`) through radial maps; the case `k = n` is `TopDim.lean`.  Theorems 1.2
and 6.1 of the paper are stated (unproved) in `OpenProblems.lean` (project root).

Conventions.  In the paper `k` is the dimension of the fibres and the target `Y` is an
`(n-k)`-dimensional manifold; here the target is `ℝ^{n-k}`.
-/

@[expose] public section

noncomputable section

namespace BallWaist

open MeasureTheory Metric Set Filter Topology Manifold Bundle
open scoped ENNReal ContDiff

/-- **Theorem 1.1 (spherical case).**  Let `B(R) ⊂ 𝕊ⁿ` be a (closed) ball of radius `R < π` and
`0 < k ≤ n`.  For every map `f : B(R) → ℝ^{n-k}` continuous on `B(R)` there is `y` such that the
lower `k`-dimensional Minkowski content (in `𝕊ⁿ`) of the fibre `f⁻¹(y)` is at least the volume of
the `k`-dimensional ball of radius `R` in `𝕊ᵏ`. -/
theorem waist_spherical_ball {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (c : Waist.Sph n) {R : ℝ}
    (hR : R < Real.pi) (f : Waist.Sph n → EuclideanSpace ℝ (Fin (n - k)))
    (hf : ContinuousOn f (capClosed c R)) :
    ∃ y, Waist.sphereMeasure k (capOpen (pole k) R) ≤
      lowerMink (Waist.sphereMeasure n) Waist.geoDist n k (capClosed c R ∩ f ⁻¹' {y}) := by
  rcases hkn.lt_or_eq with hlt | rfl
  · rcases le_or_gt R 0 with hR0 | hR0
    · refine ⟨0, ?_⟩
      have : capOpen (pole k) R = ∅ := by
        ext x
        simp only [capOpen, mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
        exact hR0.trans (Waist.geoDist_nonneg _ _)
      rw [this, measure_empty]
      exact zero_le _
    · exact waist_spherical_ball_main hk hlt c hR0 hR f hf
  · exact waist_spherical_ball_top c R f

/-- **Theorem 1.1 (hyperbolic case).**  Let `B(R) ⊂ ℍⁿ` be a (closed) ball of radius `R` and
`0 < k ≤ n`.  For every map `f : B(R) → ℝ^{n-k}` continuous on `B(R)` there is `y` such that the
lower `k`-dimensional Minkowski content (in `ℍⁿ`) of the fibre `f⁻¹(y)` is at least the volume of
the `k`-dimensional ball of radius `R` in `ℍᵏ`.  (`ℍⁿ` is homogeneous, so the ball is centred at
the origin of the Poincaré model.) -/
theorem waist_hyperbolic_ball {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (R : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n - k)))
    (hf : ContinuousOn f (hypClosedBall n R)) :
    ∃ y, hypVolume k (hypBall k R) ≤
      lowerMink (hypVolume n) hypDist n k (hypClosedBall n R ∩ f ⁻¹' {y}) := by
  rcases hkn.lt_or_eq with hlt | rfl
  · rcases le_or_gt R 0 with hR0 | hR0
    · refine ⟨0, ?_⟩
      have : hypBall k R = ∅ := by
        ext x
        simp only [hypBall, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
        exact fun hx => hR0.trans (HypMap.hypDist_nonneg hx (by simp))
      rw [this, measure_empty]
      exact zero_le _
    · exact waist_hyperbolic_ball_main hk hlt hR0 f hf
  · exact waist_hyperbolic_ball_top R f

end BallWaist
