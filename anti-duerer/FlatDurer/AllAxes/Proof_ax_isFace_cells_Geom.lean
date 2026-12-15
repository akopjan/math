module

public import FlatDurer.AllAxes.Proof_ax_isFace_cells_Lin

public section

/-!
# `ax_isFace_cells`, part 3: the coarse plane of one cell (generic, real parameters)

A cell has centre `m`, corners `v = m + r`, `v' = m + J r` (and opposite corner `v'' = m - r`),
`r = (s₁ h/2, s₂ h/2)`, `s₁, s₂ = ±1`.  Its coarse triangle is `c = (1-δ) σ(m)`, `p = σ(v)`,
`p' = σ(v')`.  The affine function `α = α_D + θ α_Q` (`D` = circle with diameter `v v'`,
`Q` = circle with diameter `v v''`, `θ = δ b_D / α_Q(c)`) vanishes at `c, p, p'`, and
`α(σ ξ) = -(pow_D ξ + θ pow_Q ξ) / (1 + |ξ|²)` with `pow_D ξ = ⟪ξ - v, ξ - v'⟫`.  Moreover
`⟪n, c⟫ ≥ h²/1500` for `n = (p - c) × (p' - c)`.
-/

namespace FlatDurer
namespace AllAxes
namespace AxC

/-- Normal of the plane of the circle with diameter `(x1, y1) (x2, y2)`. -/
@[expose] noncomputable def dN (x1 y1 x2 y2 : ℝ) : E3 :=
  circNrm ((x1 + x2) / 2) ((y1 + y2) / 2) (((x1 - x2) ^ 2 + (y1 - y2) ^ 2) / 4)

/-- Offset of the plane of the circle with diameter `(x1, y1) (x2, y2)`. -/
@[expose] noncomputable def dB (x1 y1 x2 y2 : ℝ) : ℝ :=
  circOff ((x1 + x2) / 2) ((y1 + y2) / 2) (((x1 - x2) ^ 2 + (y1 - y2) ^ 2) / 4)

theorem d_sig (x1 y1 x2 y2 u w : ℝ) :
    inner ℝ (dN x1 y1 x2 y2) (sig u w) - dB x1 y1 x2 y2 =
      -((u - x1) * (u - x2) + (w - y1) * (w - y2)) / (1 + u ^ 2 + w ^ 2) := by
  rw [dN, dB, circ_sig]
  congr 2
  simp only [cpow]
  ring

theorem d_pole (x1 y1 x2 y2 : ℝ) : inner ℝ (dN x1 y1 x2 y2) southPole - dB x1 y1 x2 y2 = -1 :=
  circ_pole _ _ _

theorem aff_smul (N y : E3) (B r : ℝ) :
    inner ℝ N (r • y) - B = r * (inner ℝ N y - B) - (1 - r) * B := by
  rw [real_inner_smul_right]; ring

/-- Unnormalized inverse stereographic image. -/
@[expose] noncomputable def tau (u w : ℝ) : E3 := !₂[2 * u, 2 * w, 1 - u ^ 2 - w ^ 2]

theorem sig_eq_smul (u w : ℝ) : sig u w = (1 / (1 + u ^ 2 + w ^ 2)) • tau u w := by
  ext i; fin_cases i <;> simp [sig, tau] <;> ring

theorem det_smul (a b c : ℝ) (A B C : E3) :
    inner ℝ (crossE (a • A) (b • B)) (c • C) = a * b * c * inner ℝ (crossE A B) C := by
  simp only [inner3, cross0, cross1, cross2, PiLp.smul_apply, smul_eq_mul]; ring

theorem det_tau (x1 y1 x2 y2 x3 y3 : ℝ) :
    inner ℝ (crossE (tau x1 y1) (tau x2 y2)) (tau x3 y3) =
      (2 * y1 * (1 - x2 ^ 2 - y2 ^ 2) - (1 - x1 ^ 2 - y1 ^ 2) * (2 * y2)) * (2 * x3) +
      ((1 - x1 ^ 2 - y1 ^ 2) * (2 * x2) - 2 * x1 * (1 - x2 ^ 2 - y2 ^ 2)) * (2 * y3) +
      (2 * x1 * (2 * y2) - 2 * y1 * (2 * x2)) * (1 - x3 ^ 2 - y3 ^ 2) := by
  simp only [inner3, cross0, cross1, cross2, tau]
  simp

theorem sq_le_four_of_abs {x : ℝ} (h : |x| ≤ 2) : x ^ 2 ≤ 4 := by
  have := abs_le.1 h; nlinarith

theorem s_cases {s : ℝ} (hs : s ^ 2 = 1) : s = 1 ∨ s = -1 := by
  have : (s - 1) * (s + 1) = 0 := by linear_combination hs
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

theorem num_d (h : ℝ) (h0 : 0 < h) (h1 : h ≤ 1 / 1024) :
    h ^ 3 ≤ h ^ 2 / 1024 ∧ h ^ 2 ≤ 1 / 1024 ∧ h ^ 3 ≤ 1 / 1024 := by
  have a : h ^ 2 * h ≤ h ^ 2 * (1 / 1024) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have b := pow_le_pow_left₀ h0.le h1 2
  have c : ((1 : ℝ) / 1024) ^ 2 ≤ 1 / 1024 := by norm_num
  refine ⟨by rw [pow_succ]; linarith, by linarith, ?_⟩
  rw [pow_succ]; linarith

theorem num_A (h M BQ : ℝ) (h0 : 0 < h) (h1 : h ≤ 1 / 1024) (M0 : 1 ≤ M) (M1 : M ≤ 9)
    (B1 : BQ ≤ 9 / 2) (B0 : 0 ≤ BQ) :
    h ^ 2 / 40 ≤ (1 - h ^ 3) * (h ^ 2 / 2 / M) - h ^ 3 * BQ := by
  obtain ⟨d1, d2, d3⟩ := num_d h h0 h1
  have e1 : h ^ 2 / 18 ≤ h ^ 2 / 2 / M := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    have := sq_nonneg h
    nlinarith
  have e2 : h ^ 3 * BQ ≤ h ^ 2 / 1024 * (9 / 2) := by
    calc h ^ 3 * BQ ≤ h ^ 2 / 1024 * BQ := by gcongr
      _ ≤ _ := by gcongr
  have e5 : 0 ≤ h ^ 2 / 2 / M := by positivity
  have e6 : (1 - h ^ 3) * (h ^ 2 / 2 / M) ≥ (1 - 1 / 1024) * (h ^ 2 / 18) := by
    have : (1 - 1 / 1024 : ℝ) ≤ 1 - h ^ 3 := by linarith
    calc (1 - 1 / 1024) * (h ^ 2 / 18) ≤ (1 - h ^ 3) * (h ^ 2 / 18) := by gcongr
      _ ≤ _ := by gcongr
  nlinarith [sq_nonneg h]

theorem num_θ (h A BD : ℝ) (h0 : 0 < h) (h1 : h ≤ 1 / 1024) (hA : h ^ 2 / 40 ≤ A)
    (B1 : BD ≤ 9 / 2) (B0 : 0 ≤ BD) : h ^ 3 * BD / A ≤ 1 / 5 := by
  obtain ⟨d1, d2, d3⟩ := num_d h h0 h1
  have hApos : 0 < A := lt_of_lt_of_le (by positivity) hA
  rw [div_le_iff₀ hApos]
  have : h ^ 3 * BD ≤ h ^ 2 / 1024 * (9 / 2) := by
    calc h ^ 3 * BD ≤ h ^ 2 / 1024 * BD := by gcongr
      _ ≤ _ := by gcongr
  nlinarith [sq_nonneg h]

theorem num_det (h d T A1 A2 M : ℝ) (h0 : 0 < h) (h1 : h ≤ 1 / 1024) (hd : d = h ^ 3)
    (T0 : h ^ 2 ≤ T) (pA1 : 0 < A1) (pA2 : 0 < A2) (pM : 0 < M) (qA1 : A1 ≤ 9) (qA2 : A2 ≤ 9)
    (qM : M ≤ 9) :
    h ^ 2 / 1500 ≤ 1 / A1 * (1 / A2) * ((1 - d) * (1 / M)) * T := by
  obtain ⟨d1, d2, d3⟩ := num_d h h0 h1
  have e : 1 / A1 * (1 / A2) * ((1 - d) * (1 / M)) * T = (1 - d) * T / (A1 * A2 * M) := by
    field_simp
  have hprod : A1 * A2 * M ≤ 729 := by
    calc A1 * A2 * M ≤ 9 * 9 * 9 := by gcongr
      _ = 729 := by norm_num
  rw [e, le_div_iff₀ (by positivity)]
  have : (1 / 2 : ℝ) ≤ 1 - d := by rw [hd]; linarith
  have hT0 : 0 ≤ T := le_trans (sq_nonneg h) T0
  calc h ^ 2 / 1500 * (A1 * A2 * M) ≤ h ^ 2 / 1500 * 729 := by gcongr
    _ ≤ 1 / 2 * h ^ 2 := by nlinarith [sq_nonneg h]
    _ ≤ (1 - d) * T := by nlinarith

theorem num_T (h a b : ℝ) (h2 : h ^ 2 ≤ 1 / 1024) :
    h ^ 2 ≤ 2 * h ^ 2 * (1 + a ^ 2 + b ^ 2 - h ^ 2 / 4) := by
  have ha := sq_nonneg a
  have hb := sq_nonneg b
  have hh := sq_nonneg h
  have : 1 / 2 ≤ 1 + a ^ 2 + b ^ 2 - h ^ 2 / 4 := by linarith
  nlinarith

/-- The coarse plane of a cell, generic form. -/
theorem cellGeom (h m1 m2 s1 s2 x1 y1 x2 y2 x3 y3 : ℝ) (h0 : 0 < h) (h1 : h ≤ 1 / 1024)
    (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1)
    (hm1 : |m1| ≤ 2 - h / 2) (hm2 : |m2| ≤ 2 - h / 2)
    (hx1 : x1 = m1 + s1 * h / 2) (hy1 : y1 = m2 + s2 * h / 2)
    (hx2 : x2 = m1 - s2 * h / 2) (hy2 : y2 = m2 + s1 * h / 2)
    (hx3 : x3 = m1 - s1 * h / 2) (hy3 : y3 = m2 - s2 * h / 2) :
    ∃ (g : E3) (b θ : ℝ), 0 ≤ θ ∧ 0 < b ∧ b ≤ 6 ∧
      inner ℝ g ((1 - h ^ 3) • sig m1 m2) = b ∧ inner ℝ g (sig x1 y1) = b ∧
      inner ℝ g (sig x2 y2) = b ∧
      (∀ u w, inner ℝ g (sig u w) - b =
        -(((u - x1) * (u - x2) + (w - y1) * (w - y2)) +
          θ * ((u - x1) * (u - x3) + (w - y1) * (w - y3))) / (1 + u ^ 2 + w ^ 2)) ∧
      inner ℝ g southPole - b = -1 - θ ∧
      h ^ 2 / 1500 ≤ inner ℝ (crossE (sig x1 y1 - (1 - h ^ 3) • sig m1 m2)
        (sig x2 y2 - (1 - h ^ 3) • sig m1 m2)) ((1 - h ^ 3) • sig m1 m2) := by
  obtain ⟨d, hd⟩ : ∃ d, d = h ^ 3 := ⟨_, rfl⟩
  rw [← hd]
  have hm1' := abs_le.1 hm1
  have hm2' := abs_le.1 hm2
  have habs : ∀ s : ℝ, s ^ 2 = 1 → |s * h / 2| = h / 2 := by
    intro s hs
    rcases s_cases hs with rfl | rfl
    · rw [abs_of_pos (by positivity)]; ring
    · rw [abs_of_neg (by linarith)]; ring
  have hb : ∀ m s : ℝ, |m| ≤ 2 - h / 2 → s ^ 2 = 1 → |m + s * h / 2| ≤ 2 ∧ |m - s * h / 2| ≤ 2 := by
    intro m s hm hs
    have := habs s hs
    constructor
    · calc |m + s * h / 2| ≤ |m| + |s * h / 2| := abs_add_le _ _
        _ ≤ 2 := by rw [this]; linarith
    · calc |m - s * h / 2| ≤ |m| + |s * h / 2| := abs_sub _ _
        _ ≤ 2 := by rw [this]; linarith
  have bx1 := sq_le_four_of_abs (hx1 ▸ (hb m1 s1 hm1 hs1).1)
  have by1 := sq_le_four_of_abs (hy1 ▸ (hb m2 s2 hm2 hs2).1)
  have bx2 := sq_le_four_of_abs (hx2 ▸ (hb m1 s2 hm1 hs2).2)
  have by2 := sq_le_four_of_abs (hy2 ▸ (hb m2 s1 hm2 hs1).1)
  have bm1 : m1 ^ 2 ≤ 4 := sq_le_four_of_abs (by rw [abs_le]; constructor <;> linarith)
  have bm2 : m2 ^ 2 ≤ 4 := sq_le_four_of_abs (by rw [abs_le]; constructor <;> linarith)
  obtain ⟨d1, d2, d3⟩ := num_d h h0 h1
  -- the two circles
  obtain ⟨BD, hBD⟩ : ∃ B, B = dB x1 y1 x2 y2 := ⟨_, rfl⟩
  obtain ⟨BQ, hBQ⟩ : ∃ B, B = dB x1 y1 x3 y3 := ⟨_, rfl⟩
  have eBD : BD = (1 - h ^ 2 / 4 + ((x1 + x2) / 2) ^ 2 + ((y1 + y2) / 2) ^ 2) / 2 := by
    rw [hBD, dB, circOff, hx1, hx2, hy1, hy2]
    linear_combination (-(h ^ 2) / 16) * hs1 + (-(h ^ 2) / 16) * hs2
  have eBQ : BQ = (1 - h ^ 2 / 2 + m1 ^ 2 + m2 ^ 2) / 2 := by
    rw [hBQ, dB, circOff, hx1, hx3, hy1, hy3]
    linear_combination (-(h ^ 2) / 8) * hs1 + (-(h ^ 2) / 8) * hs2
  have hmid1 : ((x1 + x2) / 2) ^ 2 ≤ 4 := by nlinarith [sq_nonneg (x1 - x2)]
  have hmid2 : ((y1 + y2) / 2) ^ 2 ≤ 4 := by nlinarith [sq_nonneg (y1 - y2)]
  have BD0 : 2 / 5 ≤ BD := by
    rw [eBD]; linarith [sq_nonneg ((x1 + x2) / 2), sq_nonneg ((y1 + y2) / 2)]
  have BD1 : BD ≤ 9 / 2 := by rw [eBD]; linarith [sq_nonneg h]
  have BQ0 : 2 / 5 ≤ BQ := by rw [eBQ]; linarith [sq_nonneg m1, sq_nonneg m2]
  have BQ1 : BQ ≤ 9 / 2 := by rw [eBQ]; linarith [sq_nonneg h]
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + m1 ^ 2 + m2 ^ 2 := ⟨_, rfl⟩
  have M0 : 1 ≤ M := by rw [hM]; linarith [sq_nonneg m1, sq_nonneg m2]
  have M1 : M ≤ 9 := by rw [hM]; linarith
  -- values at the centre point
  have aDm : inner ℝ (dN x1 y1 x2 y2) (sig m1 m2) - BD = 0 := by
    rw [hBD, d_sig, hx1, hx2, hy1, hy2]
    have : (m1 - (m1 + s1 * h / 2)) * (m1 - (m1 - s2 * h / 2)) +
        (m2 - (m2 + s2 * h / 2)) * (m2 - (m2 + s1 * h / 2)) = 0 := by ring
    rw [this]; simp
  have aQm : inner ℝ (dN x1 y1 x3 y3) (sig m1 m2) - BQ = h ^ 2 / 2 / M := by
    rw [hBQ, d_sig, hx1, hx3, hy1, hy3, hM]
    congr 1
    linear_combination (h ^ 2 / 4) * hs1 + (h ^ 2 / 4) * hs2
  have aDc : inner ℝ (dN x1 y1 x2 y2) ((1 - d) • sig m1 m2) - BD = -d * BD := by
    rw [aff_smul, aDm]; ring
  have aQc : inner ℝ (dN x1 y1 x3 y3) ((1 - d) • sig m1 m2) - BQ =
      (1 - d) * (h ^ 2 / 2 / M) - d * BQ := by
    rw [aff_smul, aQm]; ring
  obtain ⟨A, hA⟩ : ∃ A, A = inner ℝ (dN x1 y1 x3 y3) ((1 - d) • sig m1 m2) - BQ := ⟨_, rfl⟩
  have hA0 : h ^ 2 / 40 ≤ A := by
    rw [hA, aQc, hd]; exact num_A h M BQ h0 h1 M0 M1 BQ1 (by linarith)
  have hApos : 0 < A := lt_of_lt_of_le (by positivity) hA0
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = d * BD / A := ⟨_, rfl⟩
  have θ0 : 0 ≤ θ := by rw [hθ, hd]; positivity
  have θ1 : θ ≤ 1 / 5 := by rw [hθ, hd]; exact num_θ h A BD h0 h1 hA0 BD1 (by linarith)
  have θA : θ * A = d * BD := by rw [hθ]; field_simp
  obtain ⟨g, hg⟩ : ∃ g : E3, g = dN x1 y1 x2 y2 + θ • dN x1 y1 x3 y3 := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b, b = BD + θ * BQ := ⟨_, rfl⟩
  have hgy : ∀ y : E3, inner ℝ g y - b =
      (inner ℝ (dN x1 y1 x2 y2) y - BD) + θ * (inner ℝ (dN x1 y1 x3 y3) y - BQ) := by
    intro y
    rw [hg, hb', inner_add_left, real_inner_smul_left]; ring
  have hθB : θ * BQ ≤ 1 / 5 * (9 / 2) :=
    mul_le_mul θ1 BQ1 (by linarith) (by norm_num)
  have hθB0 : 0 ≤ θ * BQ := mul_nonneg θ0 (by linarith)
  have hb0 : 0 < b := by rw [hb']; linarith
  have hb1 : b ≤ 6 := by rw [hb']; linarith
  have gc : inner ℝ g ((1 - d) • sig m1 m2) = b := by
    have := hgy ((1 - d) • sig m1 m2)
    rw [aDc, ← hA, θA] at this
    linarith
  have gp : inner ℝ g (sig x1 y1) = b := by
    have := hgy (sig x1 y1)
    rw [hBD, hBQ, d_sig, d_sig] at this
    simp only [sub_self, zero_mul, add_zero, neg_zero, zero_div, mul_zero] at this
    linarith
  have gp' : inner ℝ g (sig x2 y2) = b := by
    have := hgy (sig x2 y2)
    rw [hBD, hBQ, d_sig, d_sig] at this
    have e : (x2 - x1) * (x2 - x3) + (y2 - y1) * (y2 - y3) = 0 := by
      rw [hx1, hx2, hx3, hy1, hy2, hy3]; ring
    rw [e] at this
    simp only [sub_self, zero_mul, mul_zero, add_zero, neg_zero, zero_div] at this
    linarith
  refine ⟨g, b, θ, θ0, hb0, hb1, gc, gp, gp', ?_, ?_, ?_⟩
  · intro u w
    rw [hgy, hBD, hBQ, d_sig, d_sig]; ring
  · rw [hgy, hBD, hBQ, d_pole, d_pole]; ring
  · -- the determinant
    rw [det_shift]
    have hc' : (1 - d) • sig m1 m2 = ((1 - d) * (1 / (1 + m1 ^ 2 + m2 ^ 2))) • tau m1 m2 := by
      rw [sig_eq_smul, smul_smul]
    rw [hc', sig_eq_smul x1 y1, sig_eq_smul x2 y2, det_smul, det_tau, ← hM]
    apply num_det h d _ _ _ M h0 h1 hd _ (by positivity) (by positivity) (by linarith)
      (by linarith) (by linarith) M1
    have eT : (2 * y1 * (1 - x2 ^ 2 - y2 ^ 2) - (1 - x1 ^ 2 - y1 ^ 2) * (2 * y2)) * (2 * m1) +
      ((1 - x1 ^ 2 - y1 ^ 2) * (2 * x2) - 2 * x1 * (1 - x2 ^ 2 - y2 ^ 2)) * (2 * m2) +
      (2 * x1 * (2 * y2) - 2 * y1 * (2 * x2)) * (1 - m1 ^ 2 - m2 ^ 2) =
        2 * h ^ 2 * (1 + ((x1 + x2) / 2) ^ 2 + ((y1 + y2) / 2) ^ 2 - h ^ 2 / 4) := by
      rw [hx1, hx2, hy1, hy2]
      linear_combination
        (-h ^ 4 / 4 + h ^ 3 * m1 * s1 / 2 - h ^ 3 * m1 * s2 / 2 + h ^ 3 * m2 * s1 / 2 +
          h ^ 3 * m2 * s2 / 2 + h ^ 2 * m1 ^ 2 + h ^ 2 * m2 ^ 2 + h ^ 2) * hs1 +
        (-h ^ 4 / 4 + h ^ 3 * m1 * s1 / 2 - h ^ 3 * m1 * s2 / 2 + h ^ 3 * m2 * s1 / 2 +
          h ^ 3 * m2 * s2 / 2 + h ^ 2 * m1 ^ 2 + h ^ 2 * m2 ^ 2 + h ^ 2) * hs2
    rw [eT]
    exact num_T h _ _ d2

end AxC
end AllAxes
end FlatDurer
