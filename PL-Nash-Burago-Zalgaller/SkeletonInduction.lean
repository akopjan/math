module

public import MathlibImports

@[expose] public section

noncomputable section

namespace PL

open scoped BigOperators

/-!
## 1. Independent-height separation (§12, Eq. (60))
-/

/-- The Cauchy–Schwarz separation bound from §12, Eq. (60):
for `a, b ≥ 0` and `0 ≤ γ₁ < 1 / 20`,
`√(a² / 4 + b²) - γ₁ (a + b) ≥ (1 / √5 - γ₁) (a + b) ≥ (1 / 4) (a + b)`. -/
theorem independent_height_separation (a b γ₁ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (_hγ0 : 0 ≤ γ₁) (hγ1 : γ₁ < 1 / 20) :
    Real.sqrt (a ^ 2 / 4 + b ^ 2) - γ₁ * (a + b) ≥ (1 / Real.sqrt 5 - γ₁) * (a + b) ∧
    (1 / Real.sqrt 5 - γ₁) * (a + b) ≥ (1 / 4) * (a + b) := by
  have hcs : a + b ≤ Real.sqrt 5 * Real.sqrt (a ^ 2 / 4 + b ^ 2) := by
    have hsq : (a + b) ^ 2 ≤ 5 * (a ^ 2 / 4 + b ^ 2) := by nlinarith [sq_nonneg (a / 2 - 2 * b)]
    have h := Real.le_sqrt_of_sq_le hsq
    rwa [Real.sqrt_mul (by norm_num)] at h
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : (1 / Real.sqrt 5) * (a + b) ≤ Real.sqrt (a ^ 2 / 4 + b ^ 2) := by
    rw [one_div_mul_eq_div, div_le_iff₀ hsqrt5_pos]
    linarith
  have hsqrt5_le : Real.sqrt 5 ≤ 10 / 3 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  have h2 : 1 / 4 ≤ 1 / Real.sqrt 5 - γ₁ := by
    have : 3 / 10 ≤ 1 / Real.sqrt 5 := by
      rw [div_le_div_iff₀ (by norm_num) hsqrt5_pos]
      linarith
    linarith
  constructor
  · linarith
  · exact mul_le_mul_of_nonneg_right h2 (add_nonneg ha hb)

/-!
## 2. Explicit constant hierarchy (§13)
-/

/-- The combinatorial mark-count recurrence from §13 step 1:
starting from `m₀ = 0`, at each step the bound grows finitely and depends
only on the dimension and previous bound (no dependence on mesh size or
minimum deficit). -/
def markBoundSeq (stepBound : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => markBoundSeq stepBound k + stepBound (markBoundSeq stepBound k)

theorem markBoundSeq_mono (stepBound : ℕ → ℕ) :
    Monotone (markBoundSeq stepBound) :=
  monotone_nat_of_le_succ fun _k ↦ Nat.le_add_right _ _

/-- Geometric error budget for the skeleton induction (§13):
for any `ε > 0` and any finite number of steps `k`, the sum of step budgets
`ε / 2^(j+1)` for `j < k` is strictly less than `ε`. -/
theorem geometric_error_budget (ε : ℝ) (hε : 0 < ε) (k : ℕ) :
    ∑ j ∈ Finset.range k, ε / (2 : ℝ) ^ (j + 1) < ε := by
  have hsum : ∑ j ∈ Finset.range k, ((1 / 2 : ℝ) ^ (j + 1)) = 1 - (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have heq : ∑ j ∈ Finset.range k, ε / (2 : ℝ) ^ (j + 1) =
      ε * ∑ j ∈ Finset.range k, ((1 / 2 : ℝ) ^ (j + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [div_eq_mul_inv]
  rw [heq, hsum]
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  nlinarith

end PL
