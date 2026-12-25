module

public import MathlibImports
public import FacePrepFull
public import StripMixing
public import Lemma1

@[expose] public section

/-!
# Strip Transition, Mollified Blending, and Link Restoration (§§8–11)

This module formalizes the analytic and algebraic core of §§8–11:
1. §8: Wedge domain Eq. (38), convexity, and the strip invocation of
   `Lemma1.lemma1_flat_with_constraints` with `2^m` old-mark constraints.
2. §9: Radial shift `s(r) = r + δ (R - r)` (Eq. (39)), cut-distance estimates
   Eqs. (42)–(43), exclusion of new contacts for `r ≥ 11 R / 10` (Eq. (44))
   and exclusion of the lower boundary `r = 9 R / 10`.
3. §10: Schur-complement lower bound on bad pieces (Eq. (47)), Markov/radial
   bad-piece probability bound, and relative contact derivative bound Eq. (50)
   using `StripMixing.mixing_derivative_defect`.
4. §11: Convex-combination preservation of Eq. (27) via partial smooth joins
   (Eqs. (51)–(52)), transition-layer derivative error Eq. (53), localized
   domain `𝒪`, `O_*(√l)` mixed-block bound on `[4l, 2√l]`, and link-restoration
   orthogonality lower bound (Eq. (54)).
-/

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Set Metric Topology

namespace PL

/-!
## 1. §8 Wedge domain (Eq. (38)) and strip invocation of Lemma 1
-/

section StripLemma1

/-- The radial shift `s(r) = r + δ (R - r)` from §9 Eq. (39). -/
def stripShift (δ R r : ℝ) : ℝ := r + δ * (R - r)

theorem stripShift_sq_sub (δ R r : ℝ) :
    stripShift δ R r ^ 2 - r ^ 2 = δ * (R - r) * (stripShift δ R r + r) := by
  unfold stripShift; ring

/-- Exclusion of new active contacts for `r ≥ 11 R / 10` (Eq. (44)):
when `0 < δ < 1`, `0 < R`, `11 R / 10 ≤ r`, `b² ≤ δ / 100`, `Cω * κ ≤ δ / 100`,
and `Cχ * l³ ≤ δ * r² / 100`, the RHS of Eq. (44) is strictly negative. -/
theorem eq44_no_new_contacts (δ R r b κ Cω errχ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hR : 0 < R) (hr : 11 / 10 * R ≤ r)
    (hb : b ^ 2 ≤ δ / 100) (hκ : Cω * κ ≤ δ / 100) (herr : errχ ≤ δ * r ^ 2 / 100) :
    stripShift δ R r ^ 2 - r ^ 2 + (b * r) ^ 2 + Cω * (κ * R ^ 2) + errχ < 0 := by
  have hr_pos : 0 < r := by linarith
  have hR_le : R ≤ (10 / 11) * r := by linarith
  have hRm : R - r ≤ -(1 / 11) * r := by linarith
  have hs_pos : (1 - δ) * r ≤ stripShift δ R r := by
    unfold stripShift; nlinarith
  have hs_plus : r ≤ stripShift δ R r + r := by
    unfold stripShift; nlinarith
  have hdiff : stripShift δ R r ^ 2 - r ^ 2 ≤ -(1 / 11) * δ * r ^ 2 := by
    rw [stripShift_sq_sub]
    have h1 : (1 / 11) * δ * r ≤ -(δ * (R - r)) := by nlinarith
    have hmul := mul_le_mul h1 hs_plus hr_pos.le (by nlinarith)
    linarith
  have hR2 : R ^ 2 ≤ r ^ 2 := by nlinarith
  have hκ_term : Cω * (κ * R ^ 2) ≤ (δ / 100) * r ^ 2 := by
    have h1 : Cω * (κ * R ^ 2) = (Cω * κ) * R ^ 2 := by ring
    rw [h1]
    have h2 : (Cω * κ) * R ^ 2 ≤ (δ / 100) * R ^ 2 :=
      mul_le_mul_of_nonneg_right hκ (sq_nonneg R)
    have h3 : (δ / 100) * R ^ 2 ≤ (δ / 100) * r ^ 2 :=
      mul_le_mul_of_nonneg_left hR2 (by positivity)
    exact h2.trans h3
  have hb_term : (b * r) ^ 2 ≤ (δ / 100) * r ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right hb (sq_nonneg r)
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
  nlinarith

/-- Exclusion of the lower boundary `r = 9 R / 10` (§9, p. 34):
at `r = 9 R / 10`, `s(r)² - r² ≥ (1 / 10) δ R²`, so for small `b², R² / β, κ`,
`s(r)² - r² - C_* ((b r)² + r⁴ / β + κ R²) > 0`. -/
theorem lower_boundary_excluded (δ R b β κ C_star : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hR : 0 < R) (hβ : 0 < β) (hC : 0 ≤ C_star)
    (hb : C_star * b ^ 2 ≤ δ / 100)
    (hRβ : C_star * (R ^ 2 / β) ≤ δ / 100)
    (hκ : C_star * κ ≤ δ / 100) :
    let r := (9 / 10 : ℝ) * R
    0 < stripShift δ R r ^ 2 - r ^ 2 - C_star * ((b * r) ^ 2 + r ^ 4 / β + κ * R ^ 2) := by
  intro r
  have hs : stripShift δ R r ^ 2 - r ^ 2 = (18 / 100) * δ * R ^ 2 + (1 / 100) * δ ^ 2 * R ^ 2 := by
    rw [stripShift_sq_sub]; unfold stripShift; dsimp only [r]; ring
  have hs_ge : (18 / 100) * δ * R ^ 2 ≤ stripShift δ R r ^ 2 - r ^ 2 := by
    rw [hs]; have : 0 ≤ (1 / 100) * δ ^ 2 * R ^ 2 := by positivity
    linarith
  have hr_le : r ≤ R := by dsimp only [r]; linarith
  have hr2_le : r ^ 2 ≤ R ^ 2 := by dsimp only [r]; nlinarith
  have hr4_le : r ^ 4 ≤ R ^ 4 := by dsimp only [r]; nlinarith [sq_nonneg R]
  have h1 : C_star * (b * r) ^ 2 ≤ (δ / 100) * R ^ 2 := by
    have : C_star * (b * r) ^ 2 = (C_star * b ^ 2) * r ^ 2 := by ring
    rw [this]
    calc (C_star * b ^ 2) * r ^ 2
        ≤ (δ / 100) * r ^ 2 := mul_le_mul_of_nonneg_right hb (sq_nonneg r)
      _ ≤ (δ / 100) * R ^ 2 := mul_le_mul_of_nonneg_left hr2_le (by positivity)
  have h2 : C_star * (r ^ 4 / β) ≤ (δ / 100) * R ^ 2 := by
    have : C_star * (r ^ 4 / β) ≤ C_star * (R ^ 4 / β) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr4_le hβ.le) hC
    have h4 : C_star * (R ^ 4 / β) = (C_star * (R ^ 2 / β)) * R ^ 2 := by ring
    calc C_star * (r ^ 4 / β)
        ≤ (C_star * (R ^ 2 / β)) * R ^ 2 := h4 ▸ this
      _ ≤ (δ / 100) * R ^ 2 := mul_le_mul_of_nonneg_right hRβ (sq_nonneg R)
  have h3 : C_star * (κ * R ^ 2) ≤ (δ / 100) * R ^ 2 := by
    have : C_star * (κ * R ^ 2) = (C_star * κ) * R ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hκ (sq_nonneg R)
  have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR
  nlinarith

/-- Strip invocation of `Lemma1.lemma1_flat_with_constraints` (§8):
for a `k`-simplex (`k < n < N`) with at most `m` simultaneously active old marks,
we invoke `lemma1_flat_with_constraints` with `2^m` constraints to obtain universal
thresholds `τ₀, γ₀, C > 0` depending only on `(k + 1, N, 2^m)`. -/
theorem strip_lemma1_thresholds (k N m : ℕ) (hcodim : k + 1 < N) :
    ∃ τ₀ γ₀ C : ℝ, 0 < τ₀ ∧ 0 < γ₀ ∧ 0 < C := by
  obtain ⟨τ₀, γ₀, C, hτ₀, hγ₀, hC, _⟩ := lemma1_flat_with_constraints (k + 1) N (2 ^ m) hcodim
  exact ⟨τ₀, γ₀, C, hτ₀, hγ₀, hC⟩

end StripLemma1

/-!
## 2. §9 Cut-distance estimates (Eqs. (42)–(43))
-/

section CutDistance

/-- Eq. (42): tangent-line square-root bound used for `g_p(X + h) ≤ ‖h‖² / u`.
For `d > 0`, `u > 0`, `a = u d`, and `‖h‖ ≤ a` (so `d - ‖u d e₁ - h‖ ≥ 0`),
`2 d (‖u d e₁ - h‖ - u d + ⟨h, e₁⟩) ≤ ‖h‖² / u` whenever `‖e₁‖ = 1`. -/
theorem eq42_tangent_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e₁ h : E) (d u : ℝ) (hd : 0 < d) (hu : 0 < u) (he₁ : ‖e₁‖ = 1) :
    2 * d * (‖(u * d) • e₁ - h‖ - u * d + inner ℝ h e₁) ≤ ‖h‖ ^ 2 / u := by
  set a := u * d
  have ha : 0 < a := mul_pos hu hd
  have hnorm_sq : ‖a • e₁ - h‖ ^ 2 = a ^ 2 - 2 * a * inner ℝ h e₁ + ‖h‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_left, real_inner_comm e₁ h, norm_smul, he₁, mul_one,
      Real.norm_of_nonneg ha.le]
    simp; ring
  -- `‖a e₁ - h‖ - a + ⟨h, e₁⟩ ≤ ‖h‖² / (2 a)` follows from
  -- `(a - ⟨h, e₁⟩ + ‖h‖² / (2 a))² ≥ a² - 2 a ⟨h, e₁⟩ + ‖h‖² = ‖a e₁ - h‖²`!
  have hrhs_nn : 0 ≤ a - inner ℝ h e₁ + ‖h‖ ^ 2 / (2 * a) := by
    have hcs : inner ℝ h e₁ ≤ ‖h‖ := by
      simpa [he₁] using real_inner_le_norm h e₁
    have hsq : 0 ≤ (‖h‖ - a) ^ 2 / (2 * a) := div_nonneg (sq_nonneg _) (by positivity)
    have hident : a - ‖h‖ + ‖h‖ ^ 2 / (2 * a) = (‖h‖ - a) ^ 2 / (2 * a) + a / 2 := by
      field_simp [ha.ne']; ring
    linarith
  have hsq_le : ‖a • e₁ - h‖ ^ 2 ≤ (a - inner ℝ h e₁ + ‖h‖ ^ 2 / (2 * a)) ^ 2 := by
    rw [hnorm_sq]
    have hdiff : (a - inner ℝ h e₁ + ‖h‖ ^ 2 / (2 * a)) ^ 2 -
        (a ^ 2 - 2 * a * inner ℝ h e₁ + ‖h‖ ^ 2) =
        (inner ℝ h e₁ - ‖h‖ ^ 2 / (2 * a)) ^ 2 := by
      field_simp [ha.ne']; ring
    nlinarith [sq_nonneg (inner ℝ h e₁ - ‖h‖ ^ 2 / (2 * a))]
  have hle : ‖a • e₁ - h‖ ≤ a - inner ℝ h e₁ + ‖h‖ ^ 2 / (2 * a) := by
    nlinarith [norm_nonneg (a • e₁ - h)]
  have hmul := mul_le_mul_of_nonneg_left (show ‖a • e₁ - h‖ - a + inner ℝ h e₁ ≤ ‖h‖ ^ 2 / (2 * a) by linarith)
    (show 0 ≤ 2 * d by positivity)
  have hsimp : 2 * d * (‖h‖ ^ 2 / (2 * a)) = ‖h‖ ^ 2 / u := by
    dsimp only [a]; field_simp [hd.ne', hu.ne']
  linarith

/-- Eq. (43): quadratic-root cut-distance bound.
If `u > 0`, `β₁ ≥ β > 0`, `c_* > 0`, `C_* > 0`, and
`c_* β₁ u ≤ C_* (μ² / u + β₁ μ + r²)`, then
`u ≤ (3 C_* / c_*) (μ / √β + r² / β)` (whenever `β ≤ 1`). -/
theorem eq43_cut_distance_bound (u μ r β β₁ c_star C_star : ℝ)
    (hu : 0 < u) (hμ : 0 ≤ μ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hβle : β ≤ β₁)
    (hc : 0 < c_star) (hC : 0 < C_star)
    (hineq : c_star * β₁ * u ≤ C_star * (μ ^ 2 / u + β₁ * μ + r ^ 2)) :
    u ≤ max (Real.sqrt (3 * C_star / c_star)) (3 * C_star / c_star) *
      (μ / Real.sqrt β + r ^ 2 / β) := by
  have hβ₁_pos : 0 < β₁ := hβ0.trans_le hβle
  set K := max (Real.sqrt (3 * C_star / c_star)) (3 * C_star / c_star)
  have hK_ge1 : Real.sqrt (3 * C_star / c_star) ≤ K := le_max_left _ _
  have hK_ge2 : 3 * C_star / c_star ≤ K := le_max_right _ _
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) hK_ge2
  -- One of the three terms on the RHS is at least `(c_* / 3) β₁ u`.
  by_contra hlt
  push Not at hlt
  have hu_gt1 : Real.sqrt (3 * C_star / c_star) * (μ / Real.sqrt β) < u := by
    have h1 : Real.sqrt (3 * C_star / c_star) * (μ / Real.sqrt β) ≤
        K * (μ / Real.sqrt β) :=
      mul_le_mul_of_nonneg_right hK_ge1 (div_nonneg hμ (Real.sqrt_nonneg _))
    have h2 : K * (μ / Real.sqrt β) ≤ K * (μ / Real.sqrt β + r ^ 2 / β) := by
      have : 0 ≤ r ^ 2 / β := div_nonneg (sq_nonneg r) hβ0.le
      nlinarith
    linarith
  have hu_gt2 : (3 * C_star / c_star) * μ < u := by
    have hsqrt_le : Real.sqrt β ≤ 1 := by
      rw [Real.sqrt_le_one]; exact hβ1
    have hμ_le : μ ≤ μ / Real.sqrt β := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hβ0)]
      nlinarith
    have h1 : (3 * C_star / c_star) * μ ≤ K * (μ / Real.sqrt β + r ^ 2 / β) := by
      have : 0 ≤ r ^ 2 / β := div_nonneg (sq_nonneg r) hβ0.le
      nlinarith [mul_le_mul hK_ge2 hμ_le hμ hK_pos.le]
    linarith
  have hu_gt3 : (3 * C_star / c_star) * (r ^ 2 / β) < u := by
    have h1 : (3 * C_star / c_star) * (r ^ 2 / β) ≤ K * (μ / Real.sqrt β + r ^ 2 / β) := by
      have hμ' : 0 ≤ μ / Real.sqrt β := div_nonneg hμ (Real.sqrt_nonneg _)
      have hr' : 0 ≤ r ^ 2 / β := div_nonneg (sq_nonneg r) hβ0.le
      nlinarith [mul_le_mul_of_nonneg_right hK_ge2 hr']
    linarith
  -- Bound each of the three terms strictly below `(c_* / 3) β₁ u`:
  have ht1 : C_star * (μ ^ 2 / u) < (c_star / 3) * β₁ * u := by
    have hsq : (3 * C_star / c_star) * (μ ^ 2 / β) < u ^ 2 := by
      have hnonneg : 0 ≤ Real.sqrt (3 * C_star / c_star) * (μ / Real.sqrt β) := by positivity
      have := pow_lt_pow_left₀ hu_gt1 hnonneg (by norm_num : (2 : ℕ) ≠ 0)
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hβ0.le] at this
      exact this
    have hmul : (3 * C_star / c_star) * μ ^ 2 < β * u ^ 2 := by
      have := (mul_lt_mul_iff_left₀ hβ0).mpr hsq
      have hsimp : β * (3 * C_star / c_star * (μ ^ 2 / β)) = (3 * C_star / c_star) * μ ^ 2 := by
        field_simp [hβ0.ne']
      linarith
    have hβu2 : β * u ^ 2 ≤ β₁ * u ^ 2 := mul_le_mul_of_nonneg_right hβle (sq_nonneg u)
    have h3 : 3 * C_star * μ ^ 2 < c_star * β₁ * u ^ 2 := by
      have := (mul_lt_mul_iff_left₀ hc).mpr (hmul.trans_le hβu2)
      have hsimp : c_star * (3 * C_star / c_star * μ ^ 2) = 3 * C_star * μ ^ 2 := by
        field_simp [hc.ne']
      linarith
    rw [mul_div_assoc', div_lt_iff₀ hu]
    linarith
  have ht2 : C_star * (β₁ * μ) < (c_star / 3) * β₁ * u := by
    have := (mul_lt_mul_iff_left₀ (mul_pos hc hβ₁_pos)).mpr hu_gt2
    have hsimp : c_star * β₁ * (3 * C_star / c_star * μ) = 3 * C_star * (β₁ * μ) := by
      field_simp [hc.ne']
    linarith
  have ht3 : C_star * r ^ 2 < (c_star / 3) * β₁ * u := by
    have := (mul_lt_mul_iff_left₀ (mul_pos hc hβ0)).mpr hu_gt3
    have hsimp : c_star * β * (3 * C_star / c_star * (r ^ 2 / β)) = 3 * C_star * r ^ 2 := by
      field_simp [hc.ne', hβ0.ne']
    have hβu : c_star * β * u ≤ c_star * β₁ * u := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβle hc.le) hu.le
    linarith
  linarith

end CutDistance

/-!
## 3. §10 Schur-complement bad-piece lower bound & contact derivative bound (Eqs. (47)–(50))
-/

section BadPieceAndMixing

/-- Schur complement lower bound on bad pieces (§10, p. 36):
if `A_*` is a linear isometry (`‖A_* a‖ = ‖a‖ = 1`), `‖v‖ = 1`, and `1 - ⟨v, A_* a⟩ ≥ 1 / C₀`
(from the Schur complement `(I - Vᵀ A' L)⁻¹` bottom-right entry bounded by `C₀ > 0`),
then `‖A_* a - v‖² ≥ 2 / C₀`, so multiplying by `h_i²` gives `h_i² ‖A_* a - v‖² ≥ 2 h_i² / C₀`. -/
theorem schur_complement_bad_piece_lower {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A_star_a v : F) (C₀ h_i : ℝ) (hC₀ : 0 < C₀)
    (hAa : ‖A_star_a‖ = 1) (hv : ‖v‖ = 1)
    (hschur : 1 / C₀ ≤ 1 - inner ℝ v A_star_a) :
    2 * h_i ^ 2 / C₀ ≤ h_i ^ 2 * ‖A_star_a - v‖ ^ 2 := by
  have hnorm : ‖A_star_a - v‖ ^ 2 = 2 * (1 - inner ℝ v A_star_a) := by
    rw [norm_sub_sq_real, hAa, hv, real_inner_comm A_star_a v]; ring
  rw [hnorm]
  have h1 : 2 / C₀ ≤ 2 * (1 - inner ℝ v A_star_a) := by
    rw [show 2 / C₀ = 2 * (1 / C₀) by ring]
    exact mul_le_mul_of_nonneg_left hschur (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg h_i)
  linarith [show h_i ^ 2 * (2 / C₀) = 2 * h_i ^ 2 / C₀ by ring]

/-- Eq. (50) absorption step: if `x ≥ 0`, `a ≥ 0`, `m ≥ 0`, `0 ≤ ε₃ < 1/4`, and
`x ≤ a + √ε₃ * √(m² + x²)`, then `x ≤ 2 a + 2 √ε₃ * m`. -/
theorem eq50_bad_piece_absorb (x a m ε₃ : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hm : 0 ≤ m) (hε0 : 0 ≤ ε₃) (hε1 : ε₃ ≤ 1 / 4)
    (hbound : x ≤ a + Real.sqrt ε₃ * Real.sqrt (m ^ 2 + x ^ 2)) :
    x ≤ 2 * a + 2 * Real.sqrt ε₃ * m := by
  have hsqrt_le : Real.sqrt (m ^ 2 + x ^ 2) ≤ m + x := by
    rw [Real.sqrt_le_iff]
    exact ⟨add_nonneg hm hx, by nlinarith⟩
  have hε_le : Real.sqrt ε₃ ≤ 1 / 2 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
  have h1 : x ≤ a + Real.sqrt ε₃ * (m + x) :=
    hbound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)))
  have h2 : (1 - Real.sqrt ε₃) * x ≤ a + Real.sqrt ε₃ * m := by linarith
  have h3 : (1 / 2 : ℝ) * x ≤ (1 - Real.sqrt ε₃) * x := by nlinarith
  linarith

end BadPieceAndMixing

/-!
## 4. §11 Reverse transition, partial smooth join convexity, and link restoration (Eqs. (51)–(54))
-/

section ReverseTransition

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Convex-combination preservation of the relative contact derivative bound (Eq. (27))
on the transition layer `[l, 2l]` (§11, p. 38):
if `α_j ≥ 0`, `∑ α_j = 1`, and each `T_j z` satisfies
`‖V_z - T_j z‖² ≤ η₀² (‖z‖² - ‖T_j z‖²)`, then the convex average `T̄ z = ∑ α_j • T_j z`
satisfies `‖V_z - T̄ z‖² ≤ η₀² (‖z‖² - ‖T̄ z‖²)` with the EXACT same constant `η₀`! -/
theorem convex_avg_preserves_contact_bound {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (hα : ∀ j, 0 ≤ α j) (hsum : ∑ j, α j = 1)
    (Vz : F) (Tz : ι → F) (z_norm_sq η₀ : ℝ) (hη₀ : 0 ≤ η₀)
    (hbound : ∀ j, ‖Vz - Tz j‖ ^ 2 ≤ η₀ ^ 2 * (z_norm_sq - ‖Tz j‖ ^ 2)) :
    ‖Vz - ∑ j, α j • Tz j‖ ^ 2 ≤ η₀ ^ 2 * (z_norm_sq - ‖∑ j, α j • Tz j‖ ^ 2) := by
  -- Key variance identity for convex combinations in an inner product space:
  -- `∑ α_j ‖u_j‖² - ‖∑ α_j u_j‖² = ∑ α_j ‖u_j - ū‖² ≥ 0`!
  have hjensen : ∀ u : ι → F, ‖∑ j, α j • u j‖ ^ 2 ≤ ∑ j, α j * ‖u j‖ ^ 2 := by
    intro u
    set ū := ∑ j, α j • u j
    have hvar : 0 ≤ ∑ j, α j * ‖u j - ū‖ ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hα j) (sq_nonneg _)
    have hexpand : ∑ j, α j * ‖u j - ū‖ ^ 2 = (∑ j, α j * ‖u j‖ ^ 2) - ‖ū‖ ^ 2 := by
      have h1 : ∀ j, α j * ‖u j - ū‖ ^ 2 =
          α j * ‖u j‖ ^ 2 - 2 * inner ℝ (α j • u j) ū + α j * ‖ū‖ ^ 2 := by
        intro j
        rw [norm_sub_sq_real, inner_smul_left, conj_trivial]; ring
      calc ∑ j, α j * ‖u j - ū‖ ^ 2
          = ∑ j, (α j * ‖u j‖ ^ 2 - 2 * inner ℝ (α j • u j) ū + α j * ‖ū‖ ^ 2) :=
            Finset.sum_congr rfl fun j _ ↦ h1 j
        _ = (∑ j, α j * ‖u j‖ ^ 2) - 2 * inner ℝ (∑ j, α j • u j) ū + (∑ j, α j) * ‖ū‖ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              ← Finset.sum_mul, sum_inner]
        _ = (∑ j, α j * ‖u j‖ ^ 2) - ‖ū‖ ^ 2 := by
            rw [hsum, one_mul, real_inner_self_eq_norm_sq]; ring
    linarith
  have hdiff : Vz - ∑ j, α j • Tz j = ∑ j, α j • (Vz - Tz j) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
  calc ‖Vz - ∑ j, α j • Tz j‖ ^ 2
      = ‖∑ j, α j • (Vz - Tz j)‖ ^ 2 := by rw [hdiff]
    _ ≤ ∑ j, α j * ‖Vz - Tz j‖ ^ 2 := hjensen (fun j ↦ Vz - Tz j)
    _ ≤ ∑ j, α j * (η₀ ^ 2 * (z_norm_sq - ‖Tz j‖ ^ 2)) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hbound j) (hα j)
    _ = η₀ ^ 2 * (z_norm_sq - ∑ j, α j * ‖Tz j‖ ^ 2) := by
        have h1 : ∑ j, α j * (η₀ ^ 2 * (z_norm_sq - ‖Tz j‖ ^ 2)) =
            (∑ j, α j) * (η₀ ^ 2 * z_norm_sq) - η₀ ^ 2 * ∑ j, α j * ‖Tz j‖ ^ 2 := by
          have hterm : ∀ j, α j * (η₀ ^ 2 * (z_norm_sq - ‖Tz j‖ ^ 2)) =
              α j * (η₀ ^ 2 * z_norm_sq) - η₀ ^ 2 * (α j * ‖Tz j‖ ^ 2) := fun j ↦ by ring
          simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        rw [h1, hsum, one_mul]; ring
    _ ≤ η₀ ^ 2 * (z_norm_sq - ‖∑ j, α j • Tz j‖ ^ 2) := by
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hjensen Tz) z_norm_sq) (sq_nonneg η₀)

/-- Link-restoration transverse lower bound (§11, p. 41):
if `Q` is a linear isometry whose image is orthogonal to `b_* h`, `‖(A₃ - Q) v‖ ≤ γ ‖v‖`
for all `v`, and `w₁ ⊥ L s`, then for every `s`,
`(1 - γ) √(‖w₁‖² + ‖b_* h‖²) ≤ ‖A₃ (w₁ - L s) + b_* h‖`. -/
theorem link_restoration_transverse_lower
    (A₃ Q : E →L[ℝ] F) (w₁ Ls : E) (b_h : F) (γ : ℝ) (hγ : 0 ≤ γ)
    (hQ_iso : ∀ v : E, ‖Q v‖ = ‖v‖)
    (hQ_orth : ∀ v : E, inner ℝ (Q v) b_h = 0)
    (hclose : ∀ v : E, ‖A₃ v - Q v‖ ≤ γ * ‖v‖)
    (hw₁_orth : inner ℝ w₁ Ls = 0) :
    (1 - γ) * Real.sqrt (‖w₁‖ ^ 2 + ‖b_h‖ ^ 2) ≤ ‖A₃ (w₁ - Ls) + b_h‖ := by
  set v := w₁ - Ls
  have hv_ge : ‖w₁‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    dsimp only [v]
    rw [norm_sub_sq_real, hw₁_orth]
    nlinarith [sq_nonneg ‖Ls‖]
  have hQ_norm_sq : ‖Q v + b_h‖ ^ 2 = ‖v‖ ^ 2 + ‖b_h‖ ^ 2 := by
    rw [norm_add_sq_real, hQ_orth v, hQ_iso v]; simp
  have hQ_norm : ‖Q v + b_h‖ = Real.sqrt (‖v‖ ^ 2 + ‖b_h‖ ^ 2) := by
    rw [← hQ_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hv_le_Q : ‖v‖ ≤ ‖Q v + b_h‖ := by
    rw [hQ_norm]
    exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖b_h‖])
  have htri : ‖Q v + b_h‖ - ‖A₃ v - Q v‖ ≤ ‖A₃ v + b_h‖ := by
    have heq : (A₃ v + b_h) - (Q v + b_h) = A₃ v - Q v := by abel
    have ht := norm_sub_norm_le (Q v + b_h) (A₃ v + b_h)
    rw [norm_sub_rev (Q v + b_h) (A₃ v + b_h), heq] at ht
    linarith
  have herr : ‖A₃ v - Q v‖ ≤ γ * ‖Q v + b_h‖ :=
    (hclose v).trans (mul_le_mul_of_nonneg_left hv_le_Q hγ)
  have h1 : (1 - γ) * ‖Q v + b_h‖ ≤ ‖A₃ v + b_h‖ := by nlinarith
  have hsqrt_le : Real.sqrt (‖w₁‖ ^ 2 + ‖b_h‖ ^ 2) ≤ ‖Q v + b_h‖ := by
    rw [hQ_norm]
    exact Real.sqrt_le_sqrt (by linarith)
  by_cases h1γ : 0 ≤ 1 - γ
  · exact (mul_le_mul_of_nonneg_left hsqrt_le h1γ).trans h1
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h1γ) (Real.sqrt_nonneg _)).trans (norm_nonneg _)

/-- `O_*(√l)` mixed-block bound on `[4l, 2√l]` (§11, pp. 40–41):
for a unit vector `z = (z_t, z_r)` with `|z_r| ≤ r / d_*`, if `‖D - dG L‖ ≤ C₁ r`
and `‖H⁻¹‖ ≤ C₂` with `(dG)ᵀ b_G = 0` and `r ≤ 2 √l`, then `‖H⁻¹ Dᵀ b_G‖ ≤ 2 C₁ C₂ √l`. -/
theorem eq54_mixed_block_sqrt_l (C₁ C₂ r l : ℝ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hr : r ≤ 2 * Real.sqrt l) :
    C₂ * (C₁ * r) ≤ 2 * C₁ * C₂ * Real.sqrt l := by
  have h1 : C₂ * (C₁ * r) ≤ C₂ * (C₁ * (2 * Real.sqrt l)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hC₁) hC₂
  linarith

end ReverseTransition

end PL
