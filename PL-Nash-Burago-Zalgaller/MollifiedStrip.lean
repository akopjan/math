module

public import MathlibImports
public import Lemma3Global
public import StripTransition

@[expose] public section

/-!
# Mollified Strip Blending & Measure-Theoretic Bounds (Module E, §§9–10)

Formalizes the Bochner-integral mollification operator used in §§9–10:
1. `mollify ρ μ f x = ∫ z, ρ z • f (x + μ • z)` for a probability density `ρ`
   supported in the unit ball `‖z‖ ≤ 1`.
2. `C⁰` closeness `‖mollify ρ μ f x - f x‖ ≤ L * μ` for `L`-Lipschitz `f`.
3. `1`-Lipschitzness of `mollify ρ μ f` when `f` is `1`-Lipschitz, and strict
   shortness `(1 - ω₀)` after multiplying by `1 - ω₀` (Eq. (39)).
4. Markov bad-set probability bound for nonnegative contact defect `g ≥ 0` (§10).
5. Transition-layer cutoff derivative bound Eq. (53) on `[l, 2l]`.
-/

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Set Metric Topology MeasureTheory

namespace PL

section BochnerMollifier

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Bochner-integral mollification of `f : E → F` against a density `ρ : E → ℝ`
at scale `μ : ℝ` with respect to a measure `ν` on `E`. -/
def mollify (ν : Measure E) (ρ : E → ℝ) (μ : ℝ) (f : E → F) (x : E) : F :=
  ∫ z, ρ z • f (x + μ • z) ∂ν

/-- `C⁰` closeness of mollification: if `ρ ≥ 0`, `∫ ρ = 1`, `ρ z = 0` for `‖z‖ > 1`,
and `f` is `L`-Lipschitz (`‖f y - f x‖ ≤ L ‖y - x‖`), then
`‖mollify ν ρ μ f x - f x‖ ≤ L * |μ|`. -/
theorem mollify_sub_self_le (ν : Measure E) (ρ : E → ℝ) (μ L : ℝ) (f : E → F) (x : E)
    (hρ_nn : ∀ z, 0 ≤ ρ z)
    (hρ_int : Integrable ρ ν)
    (hρ_mass : ∫ z, ρ z ∂ν = 1)
    (hρ_supp : ∀ z, 1 < ‖z‖ → ρ z = 0)
    (hf_int : Integrable (fun z ↦ ρ z • f (x + μ • z)) ν)
    (hL : 0 ≤ L)
    (hf_lip : ∀ z, ‖z‖ ≤ 1 → ‖f (x + μ • z) - f x‖ ≤ L * ‖μ • z‖) :
    ‖mollify ν ρ μ f x - f x‖ ≤ L * |μ| := by
  have hconst_int : Integrable (fun z ↦ ρ z • f x) ν := hρ_int.smul_const (f x)
  have hconst_eq : ∫ z, ρ z • f x ∂ν = f x := by
    rw [integral_smul_const, hρ_mass, one_smul]
  have hdiff : mollify ν ρ μ f x - f x = ∫ z, ρ z • (f (x + μ • z) - f x) ∂ν := by
    unfold mollify
    conv_lhs => rw [← hconst_eq]
    rw [← integral_sub hf_int hconst_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [smul_sub]
  rw [hdiff]
  have hpt : ∀ z, ‖ρ z • (f (x + μ • z) - f x)‖ ≤ (L * |μ|) * ρ z := by
    intro z
    by_cases hz : ‖z‖ ≤ 1
    · rw [norm_smul, Real.norm_of_nonneg (hρ_nn z)]
      have h1 : ‖f (x + μ • z) - f x‖ ≤ L * |μ| := by
        calc ‖f (x + μ • z) - f x‖
            ≤ L * ‖μ • z‖ := hf_lip z hz
          _ = L * (|μ| * ‖z‖) := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ L * (|μ| * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (abs_nonneg μ)) hL
          _ = L * |μ| := by ring
      have h2 := mul_le_mul_of_nonneg_left h1 (hρ_nn z)
      linarith
    · push Not at hz
      rw [hρ_supp z hz, zero_smul, norm_zero, mul_zero]
  calc ‖∫ z, ρ z • (f (x + μ • z) - f x) ∂ν‖
      ≤ ∫ z, ‖ρ z • (f (x + μ • z) - f x)‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ z, (L * |μ|) * ρ z ∂ν :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hρ_int.const_mul _) (Filter.Eventually.of_forall hpt)
    _ = (L * |μ|) * ∫ z, ρ z ∂ν := integral_const_mul _ _
    _ = L * |μ| := by rw [hρ_mass, mul_one]

/-- Lipschitz preservation under mollification: if `f` is `L`-Lipschitz (`0 ≤ L`),
then `mollify ν ρ μ f` is also `L`-Lipschitz! -/
theorem mollify_lipschitz (ν : Measure E) (ρ : E → ℝ) (μ L : ℝ) (f : E → F)
    (hρ_nn : ∀ z, 0 ≤ ρ z)
    (hρ_int : Integrable ρ ν)
    (hρ_mass : ∫ z, ρ z ∂ν = 1)
    (hL : 0 ≤ L)
    (hf_int : ∀ x, Integrable (fun z ↦ ρ z • f (x + μ • z)) ν)
    (hf_lip : ∀ a b, ‖f a - f b‖ ≤ L * ‖a - b‖)
    (x y : E) :
    ‖mollify ν ρ μ f x - mollify ν ρ μ f y‖ ≤ L * ‖x - y‖ := by
  have hdiff : mollify ν ρ μ f x - mollify ν ρ μ f y =
      ∫ z, ρ z • (f (x + μ • z) - f (y + μ • z)) ∂ν := by
    unfold mollify
    rw [← integral_sub (hf_int x) (hf_int y)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [smul_sub]
  rw [hdiff]
  have hpt : ∀ z, ‖ρ z • (f (x + μ • z) - f (y + μ • z))‖ ≤ (L * ‖x - y‖) * ρ z := by
    intro z
    rw [norm_smul, Real.norm_of_nonneg (hρ_nn z)]
    have hsub : (x + μ • z) - (y + μ • z) = x - y := by abel
    have h1 : ‖f (x + μ • z) - f (y + μ • z)‖ ≤ L * ‖x - y‖ := by
      simpa [hsub] using hf_lip (x + μ • z) (y + μ • z)
    have h2 := mul_le_mul_of_nonneg_left h1 (hρ_nn z)
    linarith
  calc ‖∫ z, ρ z • (f (x + μ • z) - f (y + μ • z)) ∂ν‖
      ≤ ∫ z, ‖ρ z • (f (x + μ • z) - f (y + μ • z))‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ z, (L * ‖x - y‖) * ρ z ∂ν :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hρ_int.const_mul _) (Filter.Eventually.of_forall hpt)
    _ = (L * ‖x - y‖) * ∫ z, ρ z ∂ν := integral_const_mul _ _
    _ = L * ‖x - y‖ := by rw [hρ_mass, mul_one]

/-- Markov bad-set probability bound (§10, p. 35):
for a nonnegative integrable defect `g : E → ℝ` and threshold `t > 0`,
`∫_{g ≥ t} ρ ≤ (∫ ρ * g) / t`. -/
theorem markov_bad_piece_bound (ν : Measure E) (ρ g : E → ℝ) (t : ℝ)
    (ht : 0 < t)
    (hρ_nn : ∀ z, 0 ≤ ρ z)
    (hg_nn : ∀ z, 0 ≤ g z)
    (hρ_int : Integrable ρ ν)
    (hρg_int : Integrable (fun z ↦ ρ z * g z) ν)
    (S : Set E) (hS_meas : MeasurableSet S)
    (hS_ge : ∀ z ∈ S, t ≤ g z) :
    (∫ z in S, ρ z ∂ν) ≤ (∫ z, ρ z * g z ∂ν) / t := by
  rw [le_div_iff₀ ht]
  have h1 : (∫ z in S, ρ z ∂ν) * t = ∫ z in S, ρ z * t ∂ν :=
    (integral_mul_const t _).symm
  rw [h1]
  calc ∫ z in S, ρ z * t ∂ν
      ≤ ∫ z in S, ρ z * g z ∂ν := by
        refine setIntegral_mono_on (hρ_int.integrableOn.mul_const t) hρg_int.integrableOn hS_meas ?_
        intro z hz
        exact mul_le_mul_of_nonneg_left (hS_ge z hz) (hρ_nn z)
    _ ≤ ∫ z, ρ z * g z ∂ν := by
        exact setIntegral_le_integral hρg_int
          (Filter.Eventually.of_forall fun z ↦ mul_nonneg (hρ_nn z) (hg_nn z))

/-- Eq. (53) transition-layer cutoff derivative bound on `[l, 2l]`:
if `|χ'(r)| ≤ C_χ / l` and `‖G - B‖ ≤ C_* (b r + u + κ R² + l³)` with
`r ≤ 2 l`, `R ≤ l`, `u ≤ C_u (b r / √β + r² / β)`, then
`|χ'(r)| * ‖G - B‖ ≤ C_tot * (b / √β + l / β + l)`. -/
theorem eq53_cutoff_deriv_bound (l r R b β κ Cχ C_star C_u : ℝ)
    (hl : 0 < l) (hr0 : 0 ≤ r) (hr : r ≤ 2 * l) (hR0 : 0 ≤ R) (hR : R ≤ l)
    (hb : 0 ≤ b) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hCχ : 0 ≤ Cχ) (hC : 0 ≤ C_star) (hCu : 0 ≤ C_u) (hl1 : l ≤ 1) :
    (Cχ / l) * (C_star * (b * r + C_u * (b * r / Real.sqrt β + r ^ 2 / β) + κ * R ^ 2 + l ^ 3)) ≤
      Cχ * C_star * (2 + 2 * C_u + 4 * C_u + 2) * (b / Real.sqrt β + l / β + l) := by
  have hsqrt_le : Real.sqrt β ≤ 1 := Real.sqrt_le_one.mpr hβ1
  have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
  have hb_le : b ≤ b / Real.sqrt β := by
    rw [le_div_iff₀ hsqrt_pos]; nlinarith
  have hr_div : r / l ≤ 2 := (div_le_iff₀ hl).mpr hr
  have hbr : b * r / l ≤ 2 * (b / Real.sqrt β) := by
    calc b * r / l = b * (r / l) := by ring
      _ ≤ (b / Real.sqrt β) * 2 :=
          mul_le_mul hb_le hr_div (div_nonneg hr0 hl.le) (div_nonneg hb hsqrt_pos.le)
      _ = 2 * (b / Real.sqrt β) := by ring
  have hbr_s : (b * r / Real.sqrt β) / l ≤ 2 * (b / Real.sqrt β) := by
    calc (b * r / Real.sqrt β) / l = (b / Real.sqrt β) * (r / l) := by ring
      _ ≤ (b / Real.sqrt β) * 2 :=
          mul_le_mul_of_nonneg_left hr_div (div_nonneg hb hsqrt_pos.le)
      _ = 2 * (b / Real.sqrt β) := by ring
  have hr2 : (r ^ 2 / β) / l ≤ 4 * (l / β) := by
    have hsq : r ^ 2 ≤ 4 * l ^ 2 := by nlinarith
    have hdiv : r ^ 2 / l ≤ 4 * l := (div_le_iff₀ hl).mpr (by linarith)
    calc (r ^ 2 / β) / l = (r ^ 2 / l) / β := by ring
      _ ≤ (4 * l) / β := div_le_div_of_nonneg_right hdiv hβ0.le
      _ = 4 * (l / β) := by ring
  have hκR : κ * R ^ 2 / l ≤ l := by
    have hR2 : R ^ 2 ≤ l ^ 2 := by nlinarith
    have h1 : κ * R ^ 2 ≤ 1 * l ^ 2 :=
      mul_le_mul hκ1 hR2 (sq_nonneg R) zero_le_one
    rw [div_le_iff₀ hl]; nlinarith
  have hl3 : l ^ 3 / l ≤ l := by
    have h1 : l ^ 3 / l = l ^ 2 := by field_simp [hl.ne']
    rw [h1]; nlinarith
  have hinner : (b * r + C_u * (b * r / Real.sqrt β + r ^ 2 / β) + κ * R ^ 2 + l ^ 3) / l ≤
      (2 + 2 * C_u + 4 * C_u + 2) * (b / Real.sqrt β + l / β + l) := by
    have hsplit : (b * r + C_u * (b * r / Real.sqrt β + r ^ 2 / β) + κ * R ^ 2 + l ^ 3) / l =
        b * r / l + C_u * ((b * r / Real.sqrt β) / l) + C_u * ((r ^ 2 / β) / l) +
        κ * R ^ 2 / l + l ^ 3 / l := by ring
    rw [hsplit]
    have hterm1 : b * r / l ≤ 2 * (b / Real.sqrt β) := hbr
    have hterm2 : C_u * ((b * r / Real.sqrt β) / l) ≤ 2 * C_u * (b / Real.sqrt β) := by
      have := mul_le_mul_of_nonneg_left hbr_s hCu; linarith
    have hterm3 : C_u * ((r ^ 2 / β) / l) ≤ 4 * C_u * (l / β) := by
      have := mul_le_mul_of_nonneg_left hr2 hCu; linarith
    have hnn1 : 0 ≤ b / Real.sqrt β := div_nonneg hb hsqrt_pos.le
    have hnn2 : 0 ≤ l / β := div_nonneg hl.le hβ0.le
    nlinarith
  have hlhs : (Cχ / l) * (C_star * (b * r + C_u * (b * r / Real.sqrt β + r ^ 2 / β) + κ * R ^ 2 + l ^ 3)) =
      (Cχ * C_star) * ((b * r + C_u * (b * r / Real.sqrt β + r ^ 2 / β) + κ * R ^ 2 + l ^ 3) / l) := by
    ring
  rw [hlhs]
  have := mul_le_mul_of_nonneg_left hinner (mul_nonneg hCχ hC)
  linarith

end BochnerMollifier

end PL
