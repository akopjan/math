module

public import MathlibImports
public import Preparation
public import SecantGeometry

@[expose] public section

noncomputable section

namespace PL

open scoped BigOperators

/-!
## 1. Numerical margin in the secant condition (§6, Eq. (32))
-/

/-- The explicit numerical margin from §6: for `0 ≤ η ≤ 1/4` and `0 ≤ ε ≤ 1/4`,
`(1 - η²) / 2 - ε η - η² (1 + ε η) / (1 - η²) ≥ 161 / 480 > 1 / 3`. -/
theorem secant_numerical_margin (η ε : ℝ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 4) (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    (1 - η ^ 2) / 2 - ε * η - η ^ 2 * (1 + ε * η) / (1 - η ^ 2) ≥ 161 / 480 ∧
    (161 / 480 : ℝ) > 1 / 3 := by
  have hden : 0 < 1 - η ^ 2 := by nlinarith
  have h1 : ε * η ≤ 1 / 16 := by nlinarith
  have h2 : η ^ 2 ≤ 1 / 16 := by nlinarith
  have h3 : 1 - η ^ 2 ≥ 15 / 16 := by linarith
  have h4 : η ^ 2 * (1 + ε * η) / (1 - η ^ 2) ≤ (1 / 16) * (17 / 16) / (15 / 16) := by
    rw [div_le_div_iff₀ hden (by norm_num)]
    nlinarith
  constructor
  · linarith
  · norm_num

/-!
## 2. Cutoffs and metric preparation (§7, Eqs. (33)–(34))
-/

section PreparationBounds

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Orthogonality identity for the tubular model `G(t, r) = A(t) + λ r e(t)`:
when `e` is a unit normal to `dA`, the squared norm splits orthogonally. -/
theorem tubular_center_norm_sq (dAu e : F) (lam Δr : ℝ)
    (he_unit : ‖e‖ = 1) (horth : inner ℝ dAu e = 0) :
    ‖dAu + (lam * Δr) • e‖ ^ 2 = ‖dAu‖ ^ 2 + lam ^ 2 * Δr ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, horth, norm_smul, he_unit]
  simp only [mul_zero, mul_one, add_zero, Real.norm_eq_abs, sq_abs]
  ring

/-- When `b_G` is an orthonormal frame orthogonal to `dA` and `e`, the
differential `w = dA u + λ Δr e + b_G Δh` satisfies the exact orthogonal
splitting from §7 after Eq. (34). -/
theorem tubular_full_norm_sq (dAu e bGΔh : F) (lam Δr : ℝ)
    (he_unit : ‖e‖ = 1)
    (h1 : inner ℝ dAu e = 0)
    (h2 : inner ℝ dAu bGΔh = 0)
    (h3 : inner ℝ e bGΔh = 0) :
    ‖dAu + (lam * Δr) • e + bGΔh‖ ^ 2 = ‖dAu‖ ^ 2 + lam ^ 2 * Δr ^ 2 + ‖bGΔh‖ ^ 2 := by
  have horth_b : inner ℝ (dAu + (lam * Δr) • e) bGΔh = 0 := by
    rw [inner_add_left, inner_smul_left, h2, h3]; simp
  rw [norm_add_sq_real, horth_b, mul_zero, add_zero,
    tubular_center_norm_sq dAu e lam Δr he_unit h1]

/-!
## 3. Smooth corrugation waves (§7, Eqs. (36)–(37))
-/

/-- The corrugation profile `H(u) = (1 - cos(b β sin(2 π u))) / β²` from §7 Eq. (36)
is bounded between `0` and `(1 - cos(b β)) / β²` when `0 < β` and `b β < π / 2`. -/
theorem corrugation_H_bounds (b β u : ℝ) (hβ0 : 0 < β) (hb : 0 < b)
    (hbβ : b * β < Real.pi / 2) :
    let H := (1 - Real.cos (b * β * Real.sin (2 * Real.pi * u))) / β ^ 2
    0 ≤ H ∧ H ≤ (1 - Real.cos (b * β)) / β ^ 2 := by
  intro H
  have hsin : |Real.sin (2 * Real.pi * u)| ≤ 1 := Real.abs_sin_le_one _
  have habs : |b * β * Real.sin (2 * Real.pi * u)| ≤ b * β := by
    rw [abs_mul, abs_of_pos (mul_pos hb hβ0)]
    exact mul_le_of_le_one_right (mul_pos hb hβ0).le hsin
  have hcos_le1 : Real.cos (b * β * Real.sin (2 * Real.pi * u)) ≤ 1 := Real.cos_le_one _
  have hcos_ge : Real.cos (b * β) ≤ Real.cos (b * β * Real.sin (2 * Real.pi * u)) := by
    rw [← Real.cos_abs (b * β * Real.sin (2 * Real.pi * u))]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, habs.trans (by linarith [Real.pi_pos])⟩
      ⟨(mul_pos hb hβ0).le, by linarith [Real.pi_pos]⟩
      habs
  constructor
  · exact div_nonneg (sub_nonneg.mpr hcos_le1) (sq_nonneg β)
  · exact div_le_div_of_nonneg_right (sub_le_sub_left hcos_ge 1) (sq_nonneg β)

/-- Quadratic upper bound on the corrugation profile: for `0 < β` and any `b, u`,
`0 ≤ (1 - cos(b β sin(2 π u))) / β² ≤ b² / 2`. -/
theorem corrugation_H_quad_bound (b β u : ℝ) (hβ0 : 0 < β) :
    let H := (1 - Real.cos (b * β * Real.sin (2 * Real.pi * u))) / β ^ 2
    0 ≤ H ∧ H ≤ b ^ 2 / 2 := by
  intro H
  have hcos_le1 : Real.cos (b * β * Real.sin (2 * Real.pi * u)) ≤ 1 := Real.cos_le_one _
  have hquad : 1 - Real.cos (b * β * Real.sin (2 * Real.pi * u)) ≤
      (b * β * Real.sin (2 * Real.pi * u)) ^ 2 / 2 := by
    set x := b * β * Real.sin (2 * Real.pi * u)
    have htrig : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
      have := Real.cos_two_mul (x / 2)
      have hsq := Real.sin_sq_add_cos_sq (x / 2)
      have h2x : 2 * (x / 2) = x := by ring
      rw [h2x] at this
      linarith
    have hsin_le : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
      have h := Real.abs_sin_le_abs (x := x / 2)
      nlinarith [sq_abs (Real.sin (x / 2)), sq_abs (x / 2), abs_nonneg (Real.sin (x / 2))]
    linarith
  have hsin_sq : Real.sin (2 * Real.pi * u) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  constructor
  · exact div_nonneg (sub_nonneg.mpr hcos_le1) (sq_nonneg β)
  · rw [div_le_div_iff₀ (sq_pos_of_pos hβ0) (by norm_num : (0 : ℝ) < 2)]
    have hmul : b ^ 2 * β ^ 2 * Real.sin (2 * Real.pi * u) ^ 2 ≤ b ^ 2 * β ^ 2 :=
      mul_le_of_le_one_right (mul_nonneg (sq_nonneg b) (sq_nonneg β)) hsin_sq
    have : (b * β * Real.sin (2 * Real.pi * u)) ^ 2 =
        b ^ 2 * β ^ 2 * Real.sin (2 * Real.pi * u) ^ 2 := by ring
    linarith

/-- Exact derivative of the corrugation profile `H(u)`. -/
theorem corrugation_H_hasDerivAt (b β u : ℝ) :
    HasDerivAt (fun t ↦ (1 - Real.cos (b * β * Real.sin (2 * Real.pi * t))) / β ^ 2)
      ((2 * Real.pi * b * β * Real.sin (b * β * Real.sin (2 * Real.pi * u)) *
        Real.cos (2 * Real.pi * u)) / β ^ 2) u := by
  have h1 : HasDerivAt (fun t ↦ 2 * Real.pi * t) (2 * Real.pi) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (fun t ↦ Real.sin (2 * Real.pi * t))
      (Real.cos (2 * Real.pi * u) * (2 * Real.pi)) u :=
    h1.sin
  have h3 : HasDerivAt (fun t ↦ b * β * Real.sin (2 * Real.pi * t))
      (b * β * (Real.cos (2 * Real.pi * u) * (2 * Real.pi))) u :=
    h2.const_mul (b * β)
  have h4 : HasDerivAt (fun t ↦ Real.cos (b * β * Real.sin (2 * Real.pi * t)))
      (-Real.sin (b * β * Real.sin (2 * Real.pi * u)) *
        (b * β * (Real.cos (2 * Real.pi * u) * (2 * Real.pi)))) u :=
    h3.cos
  have h5 : HasDerivAt (fun t ↦ 1 - Real.cos (b * β * Real.sin (2 * Real.pi * t)))
      (0 - -Real.sin (b * β * Real.sin (2 * Real.pi * u)) *
        (b * β * (Real.cos (2 * Real.pi * u) * (2 * Real.pi)))) u :=
    (hasDerivAt_const u (1 : ℝ)).sub h4
  convert h5.div_const (β ^ 2) using 1
  ring

/-- Leading metric identity for Eq. (36): when `Λ` has length `√(s² + a² |dψ|²)`
and lies in the plane spanned by unit vectors `q/s` and `n₀`, replacing `q` by `Λ`
increases the squared norm by exactly `a² |dψ|²`. -/
theorem corrugation_leading_metric (q n₀ : F) (s a dψ_norm φ : ℝ)
    (hs : 0 < s) (hq : ‖q‖ = s) (hn₀ : ‖n₀‖ = 1) (horth : inner ℝ q n₀ = 0) :
    let D := Real.sqrt (s ^ 2 + a ^ 2 * dψ_norm ^ 2)
    let Λ := (D * Real.cos φ / s) • q + (D * Real.sin φ) • n₀
    ‖Λ‖ ^ 2 = ‖q‖ ^ 2 + a ^ 2 * dψ_norm ^ 2 := by
  intro D Λ
  have hsq : D ^ 2 = s ^ 2 + a ^ 2 * dψ_norm ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg s) (mul_nonneg (sq_nonneg a) (sq_nonneg dψ_norm)))
  dsimp [Λ]
  rw [norm_add_sq_real, inner_smul_left, inner_smul_right, horth,
    norm_smul, norm_smul, hq, hn₀]
  simp only [mul_zero, add_zero, mul_one, Real.norm_eq_abs, sq_abs]
  have h1 : (D * Real.cos φ / s) ^ 2 * s ^ 2 = D ^ 2 * Real.cos φ ^ 2 := by
    field_simp [hs.ne']
  have h2 : D ^ 2 * Real.cos φ ^ 2 + (D * Real.sin φ) ^ 2 = D ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by
    ring
  have htrig : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  rw [mul_pow, sq_abs, h1, h2, htrig, mul_one, hsq]

/-- `C⁰` displacement bound for a single Nash–Kuiper corrugation wave:
for `0 < β` and `0 ≤ b` and unit normal `n₀`, the normal displacement
`((b / β) * sin(2 π u)) • n₀` has norm at most `b / β`. -/
theorem corrugation_displacement_bound (n₀ : F) (b β u : ℝ)
    (hb : 0 ≤ b) (hβ : 0 < β) (hn₀ : ‖n₀‖ = 1) :
    ‖((b / β) * Real.sin (2 * Real.pi * u)) • n₀‖ ≤ b / β := by
  rw [norm_smul, hn₀, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (div_nonneg hb hβ.le)]
  exact mul_le_of_le_one_right (div_nonneg hb hβ.le) (Real.abs_sin_le_one _)

/-- Orthogonal norm-squared splitting for adding a normal corrugation component
`c • n₀` to any tangent vector `w`. -/
theorem corrugation_normal_orthogonal_split (w n₀ : F) (c : ℝ)
    (hn₀ : ‖n₀‖ = 1) (horth : inner ℝ w n₀ = 0) :
    ‖w + c • n₀‖ ^ 2 = ‖w‖ ^ 2 + c ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, horth, norm_smul, hn₀]
  simp [Real.norm_eq_abs, sq_abs]

end PreparationBounds

end PL
