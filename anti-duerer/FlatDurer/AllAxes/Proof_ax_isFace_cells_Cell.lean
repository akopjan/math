module

public import FlatDurer.AllAxes.Proof_ax_isFace_cells_Geom

public section

/-!
# `ax_isFace_cells`, part 4: coarse margins of a cell

For a cell `x = ((i, j), k)` with coarse triangle `c, p, p'` and normal `n = (p - c) × (p' - c)`:
`⟪n, c⟫ ≥ h²/1500`, every coarse vertex `w` (lattice points, centre points, south pole, apexes)
has `⟪n, w - c⟫ ≤ 0`, and `⟪n, w - c⟫ ≤ -m₀`, `m₀ = h⁵/1500`, unless `w` is a corner of the cell.
-/

namespace FlatDurer
namespace AllAxes
namespace AxC

/-! ## Parameters -/

theorem hh_pos : 0 < hh := by unfold hh; positivity

theorem hh_le : hh ≤ 1 / 1024 := by
  unfold hh
  calc (1 / 2 : ℝ) ^ 90 ≤ (1 / 2) ^ 10 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
    _ = 1 / 1024 := by norm_num

theorem dd_eq : dd = hh ^ 3 := by unfold dd; rfl

theorem NN_pos : (0 : ℤ) < NN := by unfold NN; norm_num

/-- The coarse margin. -/
@[expose] noncomputable def axM0 : ℝ := hh ^ 5 / 1500

theorem axM0_pos : 0 < axM0 := by unfold axM0; have := hh_pos; positivity

theorem abs_hh_mul {a : ℤ} (h1 : -NN ≤ a) (h2 : a ≤ NN) : |hh * a| ≤ 2 := by
  have e := hh_NN
  have p := hh_pos
  have r1 : (-NN : ℝ) ≤ a := by exact_mod_cast h1
  have r2 : (a : ℝ) ≤ NN := by exact_mod_cast h2
  rw [abs_le]; constructor <;> nlinarith

theorem abs_hh_half {a : ℤ} (h1 : -NN ≤ a) (h2 : a < NN) : |hh * (a + 1 / 2)| ≤ 2 - hh / 2 := by
  have e := hh_NN
  have p := hh_pos
  have r1 : (-NN : ℝ) ≤ a := by exact_mod_cast h1
  have r2 : (a : ℝ) ≤ NN - 1 := by
    have : a ≤ NN - 1 := by omega
    exact_mod_cast this
  rw [abs_le]; constructor <;> nlinarith

/-! ## Square corners -/

theorem sqc (i j : ℤ) (k : ℕ) (hk : k < 4) : ∃ s1 s2 : ℤ, (s1 = 1 ∨ s1 = -1) ∧ (s2 = 1 ∨ s2 = -1) ∧
    2 * (sqCorner i j k).1 = 2 * i + 1 + s1 ∧ 2 * (sqCorner i j k).2 = 2 * j + 1 + s2 ∧
    2 * (sqCorner i j (k + 1)).1 = 2 * i + 1 - s2 ∧ 2 * (sqCorner i j (k + 1)).2 = 2 * j + 1 + s1 ∧
    2 * (sqCorner i j (k + 2)).1 = 2 * i + 1 - s1 ∧ 2 * (sqCorner i j (k + 2)).2 = 2 * j + 1 - s2 := by
  interval_cases k
  · exact ⟨-1, -1, by norm_num, by norm_num, by simp [sqCorner]; omega⟩
  · exact ⟨1, -1, by norm_num, by norm_num, by simp [sqCorner]; omega⟩
  · exact ⟨1, 1, by norm_num, by norm_num, by simp [sqCorner]; omega⟩
  · exact ⟨-1, 1, by norm_num, by norm_num, by simp [sqCorner]; omega⟩

theorem sqCorner_bounds (i j : ℤ) (k : ℕ) (hi : -NN ≤ i) (hi' : i < NN) (hj : -NN ≤ j)
    (hj' : j < NN) : -NN ≤ (sqCorner i j k).1 ∧ (sqCorner i j k).1 ≤ NN ∧
      -NN ≤ (sqCorner i j k).2 ∧ (sqCorner i j k).2 ≤ NN := by
  unfold sqCorner
  have : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h <;>
    simp only [h] <;> omega

/-! ## Integer power facts -/

theorem int_ue (U e : ℤ) (he : e = 1 ∨ e = -1 ∨ e = 0) :
    0 ≤ U * (U - e) ∧ (U ≠ 0 → U ≠ e → 1 ≤ U * (U - e)) := by
  rcases he with rfl | rfl | rfl
  · refine ⟨?_, fun h1 h2 => ?_⟩
    · rcases le_or_gt U 0 with h | h <;> nlinarith
    · rcases (by omega : U ≤ -1 ∨ 2 ≤ U) with h | h <;> nlinarith
  · refine ⟨?_, fun h1 h2 => ?_⟩
    · rcases le_or_gt U (-1) with h | h <;> nlinarith
    · rcases (by omega : U ≤ -2 ∨ 1 ≤ U) with h | h <;> nlinarith
  · refine ⟨?_, fun h1 _ => ?_⟩
    · nlinarith [sq_nonneg U]
    · rcases (by omega : U ≤ -1 ∨ 1 ≤ U) with h | h <;> nlinarith

theorem latInt (i j P1 P2 Q1 Q2 R1 R2 s1 s2 a b : ℤ) (hs1 : s1 = 1 ∨ s1 = -1)
    (hs2 : s2 = 1 ∨ s2 = -1) (e1 : 2 * P1 = 2 * i + 1 + s1) (e2 : 2 * P2 = 2 * j + 1 + s2)
    (e3 : 2 * Q1 = 2 * i + 1 - s2) (e4 : 2 * Q2 = 2 * j + 1 + s1)
    (e5 : 2 * R1 = 2 * i + 1 - s1) (e6 : 2 * R2 = 2 * j + 1 - s2) :
    0 ≤ (a - P1) * (a - Q1) + (b - P2) * (b - Q2) ∧
    0 ≤ (a - P1) * (a - R1) + (b - P2) * (b - R2) ∧
    ((a, b) ≠ (P1, P2) → (a, b) ≠ (Q1, Q2) → 1 ≤ (a - P1) * (a - Q1) + (b - P2) * (b - Q2)) := by
  have r1 : (a - P1) * (a - Q1) = (a - P1) * ((a - P1) - (Q1 - P1)) := by ring
  have r2 : (b - P2) * (b - Q2) = (b - P2) * ((b - P2) - (Q2 - P2)) := by ring
  have r3 : (a - P1) * (a - R1) = (a - P1) * ((a - P1) - (R1 - P1)) := by ring
  have r4 : (b - P2) * (b - R2) = (b - P2) * ((b - P2) - (R2 - P2)) := by ring
  rw [r1, r2, r3, r4]
  have hQ1 : Q1 - P1 = 1 ∨ Q1 - P1 = -1 ∨ Q1 - P1 = 0 := by omega
  have hQ2 : Q2 - P2 = 1 ∨ Q2 - P2 = -1 ∨ Q2 - P2 = 0 := by omega
  have hR1 : R1 - P1 = 1 ∨ R1 - P1 = -1 ∨ R1 - P1 = 0 := by omega
  have hR2 : R2 - P2 = 1 ∨ R2 - P2 = -1 ∨ R2 - P2 = 0 := by omega
  obtain ⟨u1, u2⟩ := int_ue (a - P1) _ hQ1
  obtain ⟨w1, w2⟩ := int_ue (b - P2) _ hQ2
  obtain ⟨v1, -⟩ := int_ue (a - P1) _ hR1
  obtain ⟨z1, -⟩ := int_ue (b - P2) _ hR2
  refine ⟨by linarith, by linarith, fun h1 h2 => ?_⟩
  by_contra hlt
  have hA : (a - P1) * ((a - P1) - (Q1 - P1)) = 0 := by omega
  have hB : (b - P2) * ((b - P2) - (Q2 - P2)) = 0 := by omega
  have hA' : a - P1 = 0 ∨ a - P1 = Q1 - P1 := by
    by_contra hc; push Not at hc; have := u2 hc.1 hc.2; omega
  have hB' : b - P2 = 0 ∨ b - P2 = Q2 - P2 := by
    by_contra hc; push Not at hc; have := w2 hc.1 hc.2; omega
  rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;>
    rcases hA' with hA' | hA' <;> rcases hB' with hB' | hB' <;>
    first
      | exact h1 (by rw [Prod.mk.injEq]; omega)
      | exact h2 (by rw [Prod.mk.injEq]; omega)

theorem odd_sq (z : ℤ) : 1 ≤ (2 * z + 1) ^ 2 := by
  rcases le_or_gt 0 z with h | h <;> nlinarith

theorem cenInt (i j P1 P2 Q1 Q2 R1 R2 s1 s2 i' j' : ℤ) (hs1 : s1 = 1 ∨ s1 = -1)
    (hs2 : s2 = 1 ∨ s2 = -1) (e1 : 2 * P1 = 2 * i + 1 + s1) (e2 : 2 * P2 = 2 * j + 1 + s2)
    (e3 : 2 * Q1 = 2 * i + 1 - s2) (e4 : 2 * Q2 = 2 * j + 1 + s1)
    (e5 : 2 * R1 = 2 * i + 1 - s1) (e6 : 2 * R2 = 2 * j + 1 - s2) :
    0 ≤ (2 * i' + 1 - 2 * P1) * (2 * i' + 1 - 2 * Q1) + (2 * j' + 1 - 2 * P2) * (2 * j' + 1 - 2 * Q2) ∧
    ((i', j') ≠ (i, j) →
      0 ≤ (2 * i' + 1 - 2 * P1) * (2 * i' + 1 - 2 * R1) + (2 * j' + 1 - 2 * P2) * (2 * j' + 1 - 2 * R2)) := by
  have f1 : 2 * i' + 1 - 2 * P1 = 2 * (i' - i) - s1 := by omega
  have f2 : 2 * i' + 1 - 2 * Q1 = 2 * (i' - i) + s2 := by omega
  have f3 : 2 * j' + 1 - 2 * P2 = 2 * (j' - j) - s2 := by omega
  have f4 : 2 * j' + 1 - 2 * Q2 = 2 * (j' - j) - s1 := by omega
  have f5 : 2 * i' + 1 - 2 * R1 = 2 * (i' - i) + s1 := by omega
  have f6 : 2 * j' + 1 - 2 * R2 = 2 * (j' - j) + s2 := by omega
  rw [f1, f2, f3, f4, f5, f6]
  obtain ⟨u, hu⟩ : ∃ u, u = i' - i := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = j' - j := ⟨_, rfl⟩
  rw [← hu, ← hw]
  refine ⟨?_, fun hne => ?_⟩
  · rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;>
      nlinarith [odd_sq u, odd_sq (u - 1), odd_sq w, odd_sq (w - 1), sq_nonneg u, sq_nonneg w]
  · have hs1' : s1 * s1 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
    have hs2' : s2 * s2 = 1 := by rcases hs2 with rfl | rfl <;> norm_num
    have e : (2 * u - s1) * (2 * u + s1) + (2 * w - s2) * (2 * w + s2) =
        4 * (u * u + w * w) - 2 := by linear_combination (-1) * hs1' + (-1) * hs2'
    rw [e]
    have : u ≠ 0 ∨ w ≠ 0 := by
      by_contra hc; push Not at hc
      exact hne (by rw [Prod.mk.injEq]; omega)
    rcases this with h | h
    · rcases (by omega : u ≤ -1 ∨ 1 ≤ u) with h' | h' <;> nlinarith [sq_nonneg w]
    · rcases (by omega : w ≤ -1 ∨ 1 ≤ w) with h' | h' <;> nlinarith [sq_nonneg u]

/-! ## Apex powers -/

theorem apex_pow (x1 y1 x2 y2 h : ℝ) (b1 : |x1| ≤ 2) (b2 : |y1| ≤ 2) (b3 : |x2| ≤ 2)
    (b4 : |y2| ≤ 2) (hx : (x1 - x2) ^ 2 ≤ h ^ 2) (hy : (y1 - y2) ^ 2 ≤ h ^ 2) (h1 : h ^ 2 ≤ 1) :
    1 / 2 ≤ (3 - x1) * (3 - x2) + (0 - y1) * (0 - y2) ∧
    1 / 2 ≤ (-3 - x1) * (-3 - x2) + (0 - y1) * (0 - y2) ∧
    1 / 2 ≤ (0 - x1) * (0 - x2) + (3 - y1) * (3 - y2) ∧
    1 / 2 ≤ (0 - x1) * (0 - x2) + (-3 - y1) * (-3 - y2) := by
  obtain ⟨b1, b1'⟩ := abs_le.1 b1
  obtain ⟨b2, b2'⟩ := abs_le.1 b2
  obtain ⟨b3, b3'⟩ := abs_le.1 b3
  obtain ⟨b4, b4'⟩ := abs_le.1 b4
  have py : -(1 / 4) ≤ y1 * y2 := by nlinarith [sq_nonneg (y1 + y2)]
  have px : -(1 / 4) ≤ x1 * x2 := by nlinarith [sq_nonneg (x1 + x2)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - x1) (by linarith : (0 : ℝ) ≤ 2 - x2)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 + x1) (by linarith : (0 : ℝ) ≤ 2 + x2)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - y1) (by linarith : (0 : ℝ) ≤ 2 - y2)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 + y1) (by linarith : (0 : ℝ) ≤ 2 + y2)]

/-! ## Real margin helpers -/

theorem marg_lemma (b K α t m P : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 6) (hP : 0 ≤ P) (hK : P ≤ K)
    (e : b * t = α * K) (hα : α ≤ -m) (hm : 0 ≤ m) : t ≤ -(m * P / 6) := by
  have hK0 : 0 ≤ K := le_trans hP hK
  have h1 : b * t ≤ -(m * K) := by nlinarith [mul_le_mul_of_nonneg_right hα hK0]
  have h2 : m * P ≤ m * K := mul_le_mul_of_nonneg_left hK hm
  have h3 : 0 ≤ m * P := mul_nonneg hm hP
  by_contra hc
  push Not at hc
  have h4 : b * (-(m * P / 6)) < b * t := mul_lt_mul_of_pos_left hc hb0
  nlinarith

theorem marg_le0 (b K α t : ℝ) (hb0 : 0 < b) (hK : 0 ≤ K) (e : b * t = α * K) (hα : α ≤ 0) :
    t ≤ 0 := by
  by_contra hc; push Not at hc
  have : 0 < b * t := mul_pos hb0 hc
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hα hK]

theorem pow_alpha (θ N1 N2 D α : ℝ) (e : α = -(N1 + θ * N2) / D) (hD0 : 0 < D) (hD : D ≤ 9)
    (θ0 : 0 ≤ θ) (hN2 : 0 ≤ N2) (m : ℝ) (hm : m ≤ N1) (hm0 : 0 ≤ m) : α ≤ -(m / 9) := by
  rw [e, neg_div, neg_le_neg_iff, le_div_iff₀ hD0]
  have : 0 ≤ θ * N2 := mul_nonneg θ0 hN2
  have : m / 9 * D ≤ m / 9 * 9 := mul_le_mul_of_nonneg_left hD (by positivity)
  linarith

end AxC
end AllAxes
end FlatDurer
