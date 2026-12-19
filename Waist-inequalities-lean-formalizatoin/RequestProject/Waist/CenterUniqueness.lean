module

public import Mathlib

/-!
# Quantitative uniqueness of the center for a fixed subspace

For the analytic step of the localization argument the center of a thin convex piece, relative
to a fixed `(k+1)`-dimensional subspace `F`, is the unit vector maximizing the (power of the)
section volume `ψ^{1/b}`, which is a nonnegative concave `1`-homogeneous function on a convex
cone (Brunn's principle, `brunn_concaveOn_cone`).

Here we prove that such a maximizer is *quantitatively unique*: if `c` maximizes a nonnegative
concave `1`-homogeneous function `g` on the unit vectors of a convex cone `C`, then
`g x ≤ g c * ⟪x, c⟫` on all of `C` (`concave_homog_le_mul_inner`).  Consequently every unit
vector at which `g` is at least `(1 - θ) g c` has `⟪x, c⟫ ≥ 1 - θ`, i.e. lies at angle at most
`arccos (1 - θ)` from `c` (`inner_ge_of_near_max`), and the maximizer is unique as soon as
`g c > 0` (`eq_of_max_of_max`).  In particular, for a *fixed* subspace the center of a thin piece
is well defined; the remaining difficulty for a continuous choice of centers comes only from the
choice of the subspace.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Waist

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem add_smul_mem_cone {C : Set V} (hC : Convex ℝ C)
    (hCcone : ∀ x ∈ C, ∀ t : ℝ, 0 < t → t • x ∈ C) {c x : V} (hc : c ∈ C) (hx : x ∈ C)
    {s : ℝ} (hs : 0 < s) : c + s • x ∈ C := by
  have hmid : (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • (s • x) ∈ C :=
    hC hc (hCcone x hx s hs) (by norm_num) (by norm_num) (by norm_num)
  have heq : c + s • x = (2 : ℝ) • ((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • (s • x)) := by
    rw [smul_add, smul_smul, smul_smul]; norm_num
  rw [heq]; exact hCcone _ hmid 2 two_pos

/-- **Supporting linear bound at the spherical maximum.**  Let `g ≥ 0` be concave and
`1`-homogeneous on a convex cone `C`, and let the unit vector `c ∈ C` maximize `g` among the unit
vectors of `C`.  Then `g x ≤ g c * ⟪x, c⟫` for every `x ∈ C`. -/
theorem concave_homog_le_mul_inner {C : Set V} (hC : Convex ℝ C)
    (hCcone : ∀ x ∈ C, ∀ t : ℝ, 0 < t → t • x ∈ C) {g : V → ℝ} (hg : ConcaveOn ℝ C g)
    (hg0 : ∀ x ∈ C, 0 ≤ g x) (hhom : ∀ x ∈ C, ∀ t : ℝ, 0 < t → g (t • x) = t * g x)
    {c : V} (hc : ‖c‖ = 1) (hcC : c ∈ C) (hmax : ∀ x ∈ C, ‖x‖ = 1 → g x ≤ g c) :
    ∀ x ∈ C, g x ≤ g c * ⟪x, c⟫ := by
  intro x hx
  have hgc0 : 0 ≤ g c := hg0 c hcC
  -- bound `g y ≤ ‖y‖ * g c` on `C`
  have hnorm : ∀ y ∈ C, g y ≤ ‖y‖ * g c := by
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0
      have h2 := hhom 0 hy 2 two_pos
      simp only [smul_zero] at h2
      have : g 0 = 0 := by linarith
      simp [this]
    · have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy0
      have hu : ‖(‖y‖⁻¹ • y)‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      have h1 := hmax _ (hCcone y hy _ (inv_pos.2 hpos)) hu
      rw [hhom y hy _ (inv_pos.2 hpos)] at h1
      have := mul_le_mul_of_nonneg_left h1 hpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this
  -- superadditivity along `c + s x`
  have hsup : ∀ s : ℝ, 0 < s → g c + s * g x ≤ g (c + s • x) := by
    intro s hs
    have hsx : s • x ∈ C := hCcone x hx s hs
    have hmid : (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • (s • x) ∈ C :=
      hC hcC hsx (by norm_num) (by norm_num) (by norm_num)
    have hconc := hg.2 hcC hsx (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have heq : c + s • x = (2 : ℝ) • ((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • (s • x)) := by
      rw [smul_add, smul_smul, smul_smul]; norm_num
    rw [heq, hhom _ hmid 2 two_pos]
    rw [hhom x hx s hs] at hconc
    simp only [smul_eq_mul] at hconc
    linarith
  -- norm estimate `‖c + s x‖ ≤ 1 + s ⟪x, c⟫ + s² ‖x‖² / 2`
  have hnc : ∀ s : ℝ, 0 < s → ‖c + s • x‖ ≤ 1 + s * ⟪x, c⟫ + s ^ 2 * ‖x‖ ^ 2 / 2 := by
    intro s hs
    have hsq : ‖c + s • x‖ ^ 2 = 1 + 2 * s * ⟪x, c⟫ + s ^ 2 * ‖x‖ ^ 2 := by
      rw [norm_add_sq_real, hc, norm_smul, inner_smul_right, real_inner_comm, Real.norm_eq_abs,
        abs_of_pos hs]
      ring
    have hrhs : (1 + s * ⟪x, c⟫ + s ^ 2 * ‖x‖ ^ 2 / 2) ^ 2 ≥ ‖c + s • x‖ ^ 2 := by
      rw [hsq]; nlinarith [sq_nonneg (s * ⟪x, c⟫ + s ^ 2 * ‖x‖ ^ 2 / 2)]
    by_contra hlt
    push_neg at hlt
    have h0 : 0 ≤ 1 + s * ⟪x, c⟫ + s ^ 2 * ‖x‖ ^ 2 / 2 := by
      by_contra hneg
      push_neg at hneg
      nlinarith [norm_nonneg (c + s • x)]
    nlinarith [norm_nonneg (c + s • x)]
  -- conclude by letting `s → 0`
  have key : ∀ s : ℝ, 0 < s → g x ≤ g c * ⟪x, c⟫ + s * (g c * ‖x‖ ^ 2 / 2) := by
    intro s hs
    have h1 := hsup s hs
    have h2 := hnorm _ (add_smul_mem_cone hC hCcone hcC hx hs)
    have h3 := mul_le_mul_of_nonneg_right (hnc s hs) hgc0
    have h4 : s * g x ≤ s * (g c * ⟪x, c⟫ + s * (g c * ‖x‖ ^ 2 / 2)) := by nlinarith
    exact le_of_mul_le_mul_left h4 hs
  refine le_of_forall_pos_lt_add fun e he => ?_
  set A := g c * ‖x‖ ^ 2 / 2 + 1 with hA
  have hApos : 0 < A := by rw [hA]; positivity
  have h := key (e / A) (div_pos he hApos)
  have : e / A * (g c * ‖x‖ ^ 2 / 2) < e := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hApos]; nlinarith
  linarith

/-- **Near-maximizers are close to the maximizer.**  Under the hypotheses of
`concave_homog_le_mul_inner`, if `g c > 0` and a vector `x ∈ C` satisfies
`(1 - θ) * g c ≤ g x`, then `1 - θ ≤ ⟪x, c⟫`. -/
theorem inner_ge_of_near_max {C : Set V} (hC : Convex ℝ C)
    (hCcone : ∀ x ∈ C, ∀ t : ℝ, 0 < t → t • x ∈ C) {g : V → ℝ} (hg : ConcaveOn ℝ C g)
    (hg0 : ∀ x ∈ C, 0 ≤ g x) (hhom : ∀ x ∈ C, ∀ t : ℝ, 0 < t → g (t • x) = t * g x)
    {c : V} (hc : ‖c‖ = 1) (hcC : c ∈ C) (hmax : ∀ x ∈ C, ‖x‖ = 1 → g x ≤ g c)
    (hpos : 0 < g c) {θ : ℝ} {x : V} (hx : x ∈ C) (hnear : (1 - θ) * g c ≤ g x) :
    1 - θ ≤ ⟪x, c⟫ := by
  have h := concave_homog_le_mul_inner hC hCcone hg hg0 hhom hc hcC hmax x hx
  have : (1 - θ) * g c ≤ ⟪x, c⟫ * g c := by linarith
  exact le_of_mul_le_mul_right this hpos

/-- **Uniqueness of the spherical maximizer** of a nonnegative concave `1`-homogeneous function
on a convex cone, provided the maximal value is positive. -/
theorem eq_of_max_of_max {C : Set V} (hC : Convex ℝ C)
    (hCcone : ∀ x ∈ C, ∀ t : ℝ, 0 < t → t • x ∈ C) {g : V → ℝ} (hg : ConcaveOn ℝ C g)
    (hg0 : ∀ x ∈ C, 0 ≤ g x) (hhom : ∀ x ∈ C, ∀ t : ℝ, 0 < t → g (t • x) = t * g x)
    {c c' : V} (hc : ‖c‖ = 1) (hcC : c ∈ C) (hmax : ∀ x ∈ C, ‖x‖ = 1 → g x ≤ g c)
    (hc' : ‖c'‖ = 1) (hc'C : c' ∈ C) (hmax' : ∀ x ∈ C, ‖x‖ = 1 → g x ≤ g c')
    (hpos : 0 < g c) : c' = c := by
  have hle : g c ≤ g c' := hmax' c hcC hc
  have h1 : 1 ≤ ⟪c', c⟫ := by
    have := inner_ge_of_near_max hC hCcone hg hg0 hhom hc hcC hmax hpos (θ := 0) (x := c') hc'C
      (by simpa using hle)
    simpa using this
  have h2 : ⟪c', c⟫ ≤ 1 := by
    have := real_inner_le_norm c' c
    rw [hc, hc'] at this; linarith
  have hsq : ‖c' - c‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hc, hc']
    nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq))

end Waist
