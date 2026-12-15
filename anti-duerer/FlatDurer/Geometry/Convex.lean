module

public import FlatDurer.Geometry.Basic

public section

/-!
# Geometry: generic convexity lemmas in three-space
-/

namespace FlatDurer

open Classical

theorem convex_inner_le (n : E3) (c : ℝ) : Convex ℝ {x : E3 | inner ℝ n x ≤ c} :=
  convex_halfSpace_le ⟨fun x y => inner_add_right n x y, fun r x => by
    simp [inner_smul_right]⟩ c

theorem convex_inner_ge (n : E3) (c : ℝ) : Convex ℝ {x : E3 | c ≤ inner ℝ n x} :=
  convex_halfSpace_ge ⟨fun x y => inner_add_right n x y, fun r x => by
    simp [inner_smul_right]⟩ c

theorem inner_le_of_mem_convexHull {S : Set E3} {n : E3} {c : ℝ} (hS : ∀ p ∈ S, inner ℝ n p ≤ c)
    {x : E3} (hx : x ∈ convexHull ℝ S) : inner ℝ n x ≤ c :=
  convexHull_min (fun p hp => hS p hp) (convex_inner_le n c) hx

theorem inner_ge_of_mem_convexHull {S : Set E3} {n : E3} {c : ℝ} (hS : ∀ p ∈ S, c ≤ inner ℝ n p)
    {x : E3} (hx : x ∈ convexHull ℝ S) : c ≤ inner ℝ n x :=
  convexHull_min (fun p hp => hS p hp) (convex_inner_ge n c) hx

theorem inner_eq_of_mem_convexHull {S : Set E3} {n : E3} {c : ℝ} (hS : ∀ p ∈ S, inner ℝ n p = c)
    {x : E3} (hx : x ∈ convexHull ℝ S) : inner ℝ n x = c :=
  le_antisymm (inner_le_of_mem_convexHull (fun p hp => (hS p hp).le) hx)
    (inner_ge_of_mem_convexHull (fun p hp => (hS p hp).ge) hx)

/-- A point of the hull on a supporting plane is in the hull of the vertices on that plane. -/
theorem mem_convexHull_filter {S : Finset E3} {n : E3} {c : ℝ} (hS : ∀ p ∈ S, inner ℝ n p ≤ c)
    {x : E3} (hx : x ∈ convexHull ℝ (S : Set E3)) (hc : c ≤ inner ℝ n x) :
    x ∈ convexHull ℝ ((S.filter fun p => inner ℝ n p = c : Finset E3) : Set E3) := by
  rw [Finset.mem_convexHull'] at hx ⊢
  obtain ⟨w, hw0, hw1, hwx⟩ := hx
  have hinner : inner ℝ n x = ∑ y ∈ S, w y * inner ℝ n y := by
    rw [← hwx, inner_sum]
    simp [inner_smul_right]
  have hsum : ∑ y ∈ S, w y * (c - inner ℝ n y) = 0 := by
    have : ∑ y ∈ S, w y * (c - inner ℝ n y) = c - inner ℝ n x := by
      rw [hinner]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
    rw [this]
    have := inner_le_of_mem_convexHull (S := (S : Set E3)) (fun p hp => hS p hp)
      (Finset.mem_convexHull'.2 ⟨w, hw0, hw1, hwx⟩)
    linarith
  have hzero : ∀ y ∈ S, w y * (c - inner ℝ n y) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun y hy =>
      mul_nonneg (hw0 y hy) (sub_nonneg.2 (hS y hy))).1 hsum
  have hw : ∀ y ∈ S, ¬ inner ℝ n y = c → w y = 0 := by
    intro y hy hne
    have := hzero y hy
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd (by linarith) hne
  refine ⟨w, fun y hy => hw0 y (Finset.mem_filter.1 hy).1, ?_, ?_⟩
  · rw [Finset.sum_filter, ← hw1]
    apply Finset.sum_congr rfl
    intro y hy
    split_ifs with h
    · rfl
    · exact (hw y hy h).symm
  · rw [Finset.sum_filter, ← hwx]
    apply Finset.sum_congr rfl
    intro y hy
    split_ifs with h
    · rfl
    · rw [hw y hy h, zero_smul]

/-- Variant: the hull of the vertices on the plane is inside the hull of `T`. -/
theorem mem_convexHull_of_filter_subset {S T : Finset E3} {n : E3} {c : ℝ}
    (hS : ∀ p ∈ S, inner ℝ n p ≤ c) (hT : ∀ p ∈ S, inner ℝ n p = c → p ∈ T)
    {x : E3} (hx : x ∈ convexHull ℝ (S : Set E3)) (hc : c ≤ inner ℝ n x) :
    x ∈ convexHull ℝ (T : Set E3) := by
  refine convexHull_mono ?_ (mem_convexHull_filter hS hx hc)
  intro p hp
  have hp' := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
  exact Finset.mem_coe.2 (hT p hp'.1 hp'.2)

/-- A point on a supporting plane with nonzero normal is not interior. -/
theorem not_mem_interior_of_max {C : Set E3} {n : E3} {c : ℝ} (hn : n ≠ 0)
    (hC : ∀ y ∈ C, inner ℝ n y ≤ c) {x : E3} (hx : c ≤ inner ℝ n x) : x ∉ interior C := by
  intro hint
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
  have hn' : 0 < ‖n‖ := norm_pos_iff.2 hn
  obtain ⟨t, ht, htn⟩ : ∃ t : ℝ, 0 < t ∧ t * ‖n‖ = ε / 2 :=
    ⟨ε / (2 * ‖n‖), by positivity, by field_simp⟩
  have hmem : x + t • n ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    rw [htn]; linarith
  have h1 := hC _ (hball hmem)
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at h1
  have : 0 < t * ‖n‖ ^ 2 := by positivity
  linarith

theorem frontier_subset_convexHull (S : Finset E3) :
    frontier (convexHull ℝ (S : Set E3)) ⊆ convexHull ℝ (S : Set E3) := by
  have hc : IsClosed (convexHull ℝ (S : Set E3)) := (Set.Finite.isCompact_convexHull (𝕜 := ℝ) S.finite_toSet).isClosed
  intro x hx
  have := frontier_subset_closure hx
  rwa [hc.closure_eq] at this

/-- Points of the hull that are not interior are frontier points. -/
theorem mem_frontier_of_not_interior {S : Finset E3} {x : E3} (hx : x ∈ convexHull ℝ (S : Set E3))
    (hi : x ∉ interior (convexHull ℝ (S : Set E3))) : x ∈ frontier (convexHull ℝ (S : Set E3)) :=
  ⟨subset_closure hx, hi⟩

/-- A vertex that uniquely maximizes a linear functional is an extreme point. -/
theorem mem_extremePoints_of_max {S : Finset E3} {v : E3} (hv : v ∈ S) (n : E3)
    (hmax : ∀ p ∈ S, p ≠ v → inner ℝ n p < inner ℝ n v) :
    v ∈ (convexHull ℝ (S : Set E3)).extremePoints ℝ := by
  have hle : ∀ p ∈ S, inner ℝ n p ≤ inner ℝ n v := by
    intro p hp
    by_cases h : p = v
    · rw [h]
    · exact (hmax p hp h).le
  have key : ∀ x ∈ convexHull ℝ (S : Set E3), inner ℝ n v ≤ inner ℝ n x → x = v := by
    intro x hx hc
    have := mem_convexHull_of_filter_subset (T := {v}) hle (fun p hp he => by
      by_contra hne
      have := hmax p hp (by simpa using hne)
      linarith) hx hc
    simpa using this
  rw [mem_extremePoints]
  refine ⟨subset_convexHull ℝ _ (Finset.mem_coe.2 hv), ?_⟩
  intro x hx y hy hseg
  obtain ⟨a, b, ha, hb, hab, hxy⟩ := hseg
  have hx' := inner_le_of_mem_convexHull (S := (S : Set E3)) (fun p hp => hle p hp) hx
  have hy' := inner_le_of_mem_convexHull (S := (S : Set E3)) (fun p hp => hle p hp) hy
  have hsum : inner ℝ n v = a * inner ℝ n x + b * inner ℝ n y := by
    rw [← hxy, inner_add_right, inner_smul_right, inner_smul_right]
  have h0 : a * (inner ℝ n v - inner ℝ n x) + b * (inner ℝ n v - inner ℝ n y) = 0 := by
    linear_combination (inner ℝ n v) * hab + hsum
  have p1 := mul_nonneg ha.le (sub_nonneg.2 hx')
  have p2 := mul_nonneg hb.le (sub_nonneg.2 hy')
  have e1 : a * (inner ℝ n v - inner ℝ n x) = 0 := by linarith
  have e2 : b * (inner ℝ n v - inner ℝ n y) = 0 := by linarith
  have h1 : inner ℝ n v ≤ inner ℝ n x := by
    rcases mul_eq_zero.1 e1 with h | h
    · linarith
    · linarith
  have h2 : inner ℝ n v ≤ inner ℝ n y := by
    rcases mul_eq_zero.1 e2 with h | h
    · linarith
    · linarith
  exact ⟨key x hx h1, key y hy h2⟩

/-- Convex combinations of three points. -/
theorem combo3_mem {C : Set E3} (hC : Convex ℝ C) {a b c : E3} (ha : a ∈ C) (hb : b ∈ C)
    (hc : c ∈ C) {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h1 : α + β + γ = 1) :
    α • a + β • b + γ • c ∈ C := by
  have := hC.sum_mem (t := Finset.univ) (w := ![α, β, γ]) (z := ![a, b, c])
    (by intro i _; fin_cases i <;> simpa) (by simp [Fin.sum_univ_three, h1])
    (by intro i _; fin_cases i <;> simpa)
  simpa [Fin.sum_univ_three] using this

end FlatDurer
