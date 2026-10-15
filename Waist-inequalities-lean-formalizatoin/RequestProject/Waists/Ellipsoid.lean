module

public import RequestProject.Waists.Linear
public import RequestProject.Waists.Main

/-!
# Theorem 2 and Corollaries 1–2 of Akopyan–Karasev, arXiv:1608.06279

* `minkowski_diag_bounds` — Theorem 2: for `L = diag(a₁, …, aₙ)`, `0 < a₁ ≤ … ≤ aₙ`, and a set
  `X` of codimension `m < n`, `a₁ ⋯ a_{n-m} M(X) ≤ M(L X) ≤ a_{m+1} ⋯ aₙ M(X)`;
* `ellipsoid_waist` — Corollary 1: a map from the ellipsoid with semi-axes `a₁ ≤ … ≤ aₙ` to `ℝᵏ`
  has a fibre of Minkowski content `≥ v_{n-k} a₁ ⋯ a_{n-k}`;
* `box_waist` — Corollary 2: a map from the box `(0, a₁) × ⋯ × (0, aₙ)` to `ℝᵏ` has a fibre of
  Minkowski content `≥ a₁ ⋯ a_{n-k}`.
-/

@[expose] public section

noncomputable section

namespace Waists

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

theorem card_filter_lt {n k : ℕ} (h : k ≤ n) :
    (Finset.univ.filter fun i : Fin n => (i : ℕ) < k).card = k := by
  rw [Fin.card_filter_val_lt, min_eq_right h]

theorem card_filter_ge {n k : ℕ} (h : k ≤ n) :
    (Finset.univ.filter fun i : Fin n => k ≤ (i : ℕ)).card = n - k := by
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin n => (i : ℕ) < k)
  simp only [not_lt, Finset.card_univ, Fintype.card_fin] at this
  rw [card_filter_lt h] at this
  omega

/-- **Theorem 2** (Akopyan–Karasev).  For `0 < a₁ ≤ … ≤ aₙ` and `X ⊆ ℝⁿ`, in codimension
`m < n`: `a₁ ⋯ a_{n-m} M(X) ≤ M(diag a X) ≤ a_{m+1} ⋯ aₙ M(X)`. -/
theorem minkowski_diag_bounds {n m : ℕ} (hm : m < n) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hmono : Monotone a) (X : Set (E n)) :
    ENNReal.ofReal (∏ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < n - m), a i) * minkowski volume dist m X ≤
        minkowski volume dist m (diag a '' X) ∧
      minkowski volume dist m (diag a '' X) ≤
        ENNReal.ofReal (∏ i ∈ Finset.univ.filter (fun i : Fin n => m ≤ (i : ℕ)), a i) * minkowski volume dist m X := by
  constructor
  · refine le_minkowski_diag hm ha (card_filter_lt (Nat.sub_le n m)) (fun i hi j hj => ?_) X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi hj
    exact hmono (Fin.le_iff_val_le_val.2 (by omega))
  · refine minkowski_diag_le hm ha (card_filter_ge hm.le) (fun i hi j hj => ?_) X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi hj
    exact hmono (Fin.le_iff_val_le_val.2 (by omega))

/-- The image of a set under an invertible diagonal map. -/
theorem image_diag {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0) (S : Set (E n)) :
    diag a '' S = {x | diag (fun i => (a i)⁻¹) x ∈ S} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_setOf_eq, diag_diag]
    convert hy
    ext i; simp [inv_mul_cancel₀ (ha i)]
  · intro hx
    refine ⟨_, hx, ?_⟩
    rw [diag_diag]; ext i; simp [mul_inv_cancel₀ (ha i)]

/-- Transporting a waist inequality through an invertible diagonal map, using the lower bound of
Theorem 2. -/
theorem waist_diag {n k : ℕ} (hk : k < n) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hmono : Monotone a) {S : Set (E n)} {V : ℝ≥0∞}
    (hS : ∀ g : E n → E k, ContinuousOn g S → ∃ y, V ≤ minkowski volume dist k (S ∩ g ⁻¹' {y}))
    (f : E n → E k) (hf : ContinuousOn f (diag a '' S)) :
    ∃ y, ENNReal.ofReal (∏ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < n - k), a i) * V ≤
      minkowski volume dist k (diag a '' S ∩ f ⁻¹' {y}) := by
  obtain ⟨y, hy⟩ := hS (f ∘ diag a)
    (hf.comp (diag a).continuous_of_finiteDimensional.continuousOn (mapsTo_image _ _))
  refine ⟨y, ?_⟩
  rw [← image_inter_preimage, ← preimage_comp]
  exact le_trans (by gcongr) (minkowski_diag_bounds hk ha hmono _).1

/-- **Corollary 1** (Akopyan–Karasev): waist of the ellipsoid with semi-axes `a₁ ≤ … ≤ aₙ`. -/
theorem ellipsoid_waist {n k : ℕ} (hk : k < n) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hmono : Monotone a) (f : E n → E k) (hf : ContinuousOn f {x | ∑ i, (x i / a i) ^ 2 ≤ 1}) :
    ∃ y, ENNReal.ofReal (∏ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < n - k), a i) *
        volume (closedBall (0 : E (n - k)) 1) ≤
      minkowski volume dist k ({x | ∑ i, (x i / a i) ^ 2 ≤ 1} ∩ f ⁻¹' {y}) := by
  have hE : {x : E n | ∑ i, (x i / a i) ^ 2 ≤ 1} = diag a '' closedBall 0 1 := by
    rw [image_diag fun i => (ha i).ne']
    ext x
    simp only [mem_setOf_eq, mem_closedBall_zero_iff, EuclideanSpace.norm_eq, diag_apply,
      Real.norm_eq_abs, sq_abs, Real.sqrt_le_one, div_eq_inv_mul]
  rw [hE] at hf ⊢
  exact waist_diag hk ha hmono (fun g hg => ball_waist hk.le 0 1 g hg) f hf

/-- **Corollary 2** (Akopyan–Karasev): waist of the box `(0, a₁) × ⋯ × (0, aₙ)`,
`a₁ ≤ … ≤ aₙ`. -/
theorem box_waist {n k : ℕ} (hk : k < n) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hmono : Monotone a) (f : E n → E k) (hf : ContinuousOn f {x | ∀ i, 0 < x i ∧ x i < a i}) :
    ∃ y, ENNReal.ofReal (∏ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < n - k), a i) ≤
      minkowski volume dist k ({x | ∀ i, 0 < x i ∧ x i < a i} ∩ f ⁻¹' {y}) := by
  have hB : {x : E n | ∀ i, 0 < x i ∧ x i < a i} = diag a '' cube n := by
    rw [image_diag fun i => (ha i).ne']
    ext x
    simp only [mem_setOf_eq, cube, diag_apply]
    refine forall_congr' fun i => ?_
    rw [← div_eq_inv_mul, div_pos_iff_of_pos_right (ha i), div_lt_one (ha i)]
  rw [hB] at hf ⊢
  simpa using waist_diag hk ha hmono (fun g hg => cube_waist hk.le g hg) f hf

end Waists
