module

public import Mathlib.Analysis.InnerProductSpace.PiL2

public section

/-!
# Bi-Lipschitz extension from a Delone set

The bound is uniform for all separation and covering radii with ratio at most D.
The source map takes the subtype S as its domain. No density or surjectivity
assumption is made on its image.
-/

/-- In dimension at least two, every H-bi-Lipschitz map from a separated,
relatively dense subset of Euclidean space extends to a bi-Lipschitz
homeomorphism of the whole space, with distortion bounded in terms of
the dimension, H and an upper bound D for the covering-to-separation ratio. -/
theorem BiLipschitzExtension.extension (n : ℕ) (hn : 2 ≤ n) (H D : ℝ) (hH : 1 ≤ H) (hD : 0 < D) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (r R : ℝ), 0 < r → 0 < R → R / r ≤ D →
      ∀ (S : Set (EuclideanSpace ℝ (Fin n))),
        (∀ x y : S, x ≠ y → r ≤ dist x y) →
        (∀ x : EuclideanSpace ℝ (Fin n), ∃ s : S, dist x s.val ≤ R) →
      ∀ (f : S → EuclideanSpace ℝ (Fin n)),
        (∀ x y : S, dist x y ≤ H * dist (f x) (f y) ∧
          dist (f x) (f y) ≤ H * dist x y) →
      ∃ F : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
        (∀ s : S, F s.val = f s) ∧
        ∀ x y, dist x y ≤ C * dist (F x) (F y) ∧
          dist (F x) (F y) ≤ C * dist x y := by
  sorry
