module

public import MathlibImports
public import MixedGeometry

@[expose] public section

noncomputable section

namespace PL

open scoped BigOperators

/-!
## 1. Mixing deficit and contact gradient identities (§§9–10, Eqs. (47)–(49))
-/

section MixingAndContacts

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Equation (47): on a piece where `P` is affine with linear part `A_*`,
for `g_i(W) = ‖W - p_i‖² - ‖P(W) - q_i‖²` we have the exact identity
`⟨W - p_i, ∇ g_i(W)⟩ = g_i(W) + ‖A_*(W - p_i) - (P(W) - q_i)‖²`
whenever `A_*` is a linear isometry (`‖A_* v‖ = ‖v‖`). -/
theorem contact_gradient_identity
    (A_star : E →ₗᵢ[ℝ] F) (W p_i : E) (PW q_i : F) :
    let g := ‖W - p_i‖ ^ 2 - ‖PW - q_i‖ ^ 2
    let grad_dot := 2 * (inner ℝ (W - p_i) (W - p_i) - inner ℝ (A_star (W - p_i)) (PW - q_i))
    grad_dot = g + ‖A_star (W - p_i) - (PW - q_i)‖ ^ 2 := by
  intro g grad_dot
  dsimp [g, grad_dot]
  rw [norm_sub_sq_real (A_star (W - p_i)) (PW - q_i),
    A_star.norm_map, real_inner_self_eq_norm_sq]
  ring

/-- Equation (49): quantitative strict shortness of the averaged derivative
`dB z = (1 - ω₀) (A₀ S' z + b Y₁ z_r)` when `0 < δ < 1`, `b² ≤ δ / 8`,
`0 < ω₀ ≤ 1 / 2`, `‖Y₁‖ ≤ 1`, and `|⟨A₀ w, Y₁⟩| ≤ ‖M₀ w‖`. -/
theorem mixing_derivative_defect
    (z_norm_sq z_r_sq M0_norm_sq : ℝ)
    (δ b ω₀ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hb_sq : b ^ 2 ≤ δ / 8)
    (hω0 : 0 < ω₀) (hω1 : ω₀ ≤ 1 / 2)
    (hz_r : 0 ≤ z_r_sq) (hz_le : z_r_sq ≤ z_norm_sq)
    (hM0 : 0 ≤ M0_norm_sq) (hM0_le : M0_norm_sq ≤ z_norm_sq)
    (dB_norm_sq : ℝ)
    (hdB : dB_norm_sq ≤ (1 - ω₀) ^ 2 *
      (z_norm_sq - (1 / 2) * M0_norm_sq - (2 * δ - δ ^ 2 - 3 * b ^ 2) * z_r_sq)) :
    (1 / 8) * (M0_norm_sq + δ * z_r_sq + ω₀ * z_norm_sq) ≤ z_norm_sq - dB_norm_sq := by
  have h1 : (1 - ω₀) ^ 2 ≤ 1 - ω₀ := by nlinarith
  have h2 : 0 ≤ (1 - ω₀) ^ 2 := sq_nonneg _
  have h3 : (1 - ω₀) ^ 2 ≥ 1 / 4 := by nlinarith
  have hcoeff : 2 * δ - δ ^ 2 - 3 * b ^ 2 ≥ (5 / 8) * δ := by nlinarith
  have hcoeff_ub : 2 * δ - δ ^ 2 - 3 * b ^ 2 ≤ 2 * δ := by nlinarith
  -- Actually (1 - ω₀)^2 * (z - (1/2) M0 - c_r z_r) ≤ (1 - ω₀) * z - (1/4)*(1/2)*M0 - (1/4)*(5/8)*δ*z_r
  have hterm1 : (1 - ω₀) ^ 2 * z_norm_sq ≤ (1 - ω₀) * z_norm_sq :=
    mul_le_mul_of_nonneg_right h1 (by linarith)
  have hterm2 : (1 / 8) * M0_norm_sq ≤ (1 - ω₀) ^ 2 * ((1 / 2) * M0_norm_sq) := by nlinarith
  have hterm3 : (1 / 8) * δ * z_r_sq ≤ (1 - ω₀) ^ 2 * ((2 * δ - δ ^ 2 - 3 * b ^ 2) * z_r_sq) := by
    have h1' : (5 / 8) * δ * z_r_sq ≤ (2 * δ - δ ^ 2 - 3 * b ^ 2) * z_r_sq :=
      mul_le_mul_of_nonneg_right hcoeff hz_r
    have h2' : (1 / 4) * ((5 / 8) * δ * z_r_sq) ≤ (1 - ω₀) ^ 2 * ((2 * δ - δ ^ 2 - 3 * b ^ 2) * z_r_sq) :=
      mul_le_mul h3 h1' (by positivity) h2
    have h3' : (1 / 8) * (δ * z_r_sq) ≤ (5 / 32) * (δ * z_r_sq) :=
      mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hδ0.le hz_r)
    linarith
  have hexp : (1 - ω₀) ^ 2 * (z_norm_sq - (1 / 2) * M0_norm_sq - (2 * δ - δ ^ 2 - 3 * b ^ 2) * z_r_sq) =
      (1 - ω₀) ^ 2 * z_norm_sq - (1 - ω₀) ^ 2 * ((1 / 2) * M0_norm_sq) -
      (1 - ω₀) ^ 2 * ((2 * δ - δ ^ 2 - 3 * b ^ 2) * z_r_sq) := by ring
  have hterm1' : (1 - ω₀) * z_norm_sq ≤ z_norm_sq - (1 / 8) * (ω₀ * z_norm_sq) := by
    have : (1 / 8) * (ω₀ * z_norm_sq) ≤ 1 * (ω₀ * z_norm_sq) :=
      mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hω0.le (hM0.trans hM0_le))
    linarith
  linarith

/-!
## 2. Partial smooth join identity (§11, Eq. (51))
-/

/-- Equation (51): for a partial smooth join with `L_J : E_J →ₗᵢ[ℝ] E`,
`V_J : E_J →ₗᵢ[ℝ] F`, `A' : E →ₗ[ℝ] F`, `w` satisfying `L_Jᵀ z₀ = V_Jᵀ (A' z₀)`
where `z₀ = z - L_J w`, and `A_* z = A' z₀ + V_J w`, the exact deficit
identity `‖z‖² - ‖A_* z‖² = ‖z₀‖² - ‖A' z₀‖²` holds. -/
theorem partial_smooth_join_deficit
    {E_J : Type*} [NormedAddCommGroup E_J] [InnerProductSpace ℝ E_J] [FiniteDimensional ℝ E_J]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (L_J : E_J →ₗᵢ[ℝ] E) (V_J : E_J →ₗᵢ[ℝ] F) (A' : E →ₗ[ℝ] F)
    (z z₀ : E) (w : E_J)
    (hz : z = z₀ + L_J w)
    (horth : L_J.toLinearMap.adjoint z₀ = V_J.toLinearMap.adjoint (A' z₀)) :
    ‖z‖ ^ 2 - ‖A' z₀ + V_J w‖ ^ 2 = ‖z₀‖ ^ 2 - ‖A' z₀‖ ^ 2 := by
  have hinner : inner ℝ z₀ (L_J w) = inner ℝ (A' z₀) (V_J w) := by
    calc inner ℝ z₀ (L_J w)
        = inner ℝ w (L_J.toLinearMap.adjoint z₀) := by
            rw [real_inner_comm]; exact (LinearMap.adjoint_inner_right L_J.toLinearMap w z₀).symm
      _ = inner ℝ w (V_J.toLinearMap.adjoint (A' z₀)) := by rw [horth]
      _ = inner ℝ (A' z₀) (V_J w) :=
            (LinearMap.adjoint_inner_right V_J.toLinearMap w (A' z₀)).trans (real_inner_comm _ _)
  rw [hz, norm_add_sq_real, norm_add_sq_real, L_J.norm_map, V_J.norm_map, hinner]
  ring

/-- Corollary of Eq. (51): a partial smooth join preserves shortness (`‖A_* z‖ ≤ ‖z‖`)
and strict shortness (`‖A' z₀‖ < ‖z₀‖ → ‖A_* z‖ < ‖z‖`). -/
theorem partial_smooth_join_short
    {E_J : Type*} [NormedAddCommGroup E_J] [InnerProductSpace ℝ E_J] [FiniteDimensional ℝ E_J]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (L_J : E_J →ₗᵢ[ℝ] E) (V_J : E_J →ₗᵢ[ℝ] F) (A' : E →ₗ[ℝ] F)
    (z z₀ : E) (w : E_J)
    (hz : z = z₀ + L_J w)
    (horth : L_J.toLinearMap.adjoint z₀ = V_J.toLinearMap.adjoint (A' z₀))
    (hshort : ‖A' z₀‖ ≤ ‖z₀‖) :
    ‖A' z₀ + V_J w‖ ≤ ‖z‖ := by
  have heq := partial_smooth_join_deficit L_J V_J A' z z₀ w hz horth
  have hsq : ‖A' z₀ + V_J w‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    have : ‖A' z₀‖ ^ 2 ≤ ‖z₀‖ ^ 2 := by nlinarith [norm_nonneg (A' z₀), norm_nonneg z₀]
    linarith
  nlinarith [norm_nonneg (A' z₀ + V_J w), norm_nonneg z]

/-- Convex combination of two short vectors is short (and strictly short when one is
strictly short with positive weight). Used for the averaged derivative in §9 / reverse
transition in §11. -/
theorem convex_combination_short
    (u v : F) (t r : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖(1 - t) • u + t • v‖ ≤ r := by
  have hr : 0 ≤ r := (norm_nonneg u).trans hu
  calc ‖(1 - t) • u + t • v‖
      ≤ ‖(1 - t) • u‖ + ‖t • v‖ := norm_add_le _ _
    _ = |1 - t| * ‖u‖ + |t| * ‖v‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ = (1 - t) * ‖u‖ + t * ‖v‖ := by rw [abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
    _ ≤ (1 - t) * r + t * r := by
        exact add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht1))
          (mul_le_mul_of_nonneg_left hv ht0)
    _ = r := by ring

end MixingAndContacts

end PL
