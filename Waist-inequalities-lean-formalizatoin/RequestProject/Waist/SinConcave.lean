module

public import Mathlib

/-!
# `sin`-concave functions (Section 4 of the paper)

A real function `g` on an interval is `sin`-concave if, transported to the unit circle by the
unit speed parametrization `t ↦ (cos t, sin t)`, it extends to a `1`-homogeneous concave function
on a convex cone of `ℝ²`.  A nonnegative function `f` is `sin^κ`-concave if `f ^ (1/κ)` is
`sin`-concave.

We prove the one-dimensional lemmas of Section 4.2 that are used in the waist estimate:
the chord inequality, uniqueness of the maximum, absence of (nonzero) interior local minima,
the comparison with `c cos^κ` (Lemma `compa`) and the integral estimate (Lemma `imp`).
-/

@[expose] public section

noncomputable section

namespace Waist

open Real Set

/-- Unit speed parametrization of the unit circle. -/
def circ (t : ℝ) : ℝ × ℝ := (Real.cos t, Real.sin t)

/-- `g` is `sin`-concave on `I`: there is a convex cone `C ⊆ ℝ²` and a `1`-homogeneous concave
function `G` on `C` such that `G (cos t, sin t) = g t` for `t ∈ I`. -/
def SinConcaveOn (I : Set ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ (C : Set (ℝ × ℝ)) (G : ℝ × ℝ → ℝ), Convex ℝ C ∧
    (∀ v ∈ C, ∀ r : ℝ, 0 < r → r • v ∈ C ∧ G (r • v) = r * G v) ∧
    ConcaveOn ℝ C G ∧ ∀ t ∈ I, circ t ∈ C ∧ G (circ t) = g t

/-- `f` is `sin^κ`-concave on `I`: `f` is nonnegative on `I` and `f ^ (1/κ)` is `sin`-concave. -/
def SinPowConcaveOn (κ : ℝ) (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ t ∈ I, 0 ≤ f t) ∧ SinConcaveOn I (fun t => f t ^ (1 / κ))

/-- The sine function is `sin`-concave on every set (it is the restriction of the linear
function `(x, y) ↦ y`). -/
theorem sinConcaveOn_sin (I : Set ℝ) : SinConcaveOn I Real.sin := by
  refine ⟨univ, fun v => v.2, convex_univ, ?_, ?_, ?_⟩
  · intro v _ r _; simp
  · exact (LinearMap.snd ℝ ℝ ℝ).concaveOn convex_univ
  · intro t _; simp [circ]

theorem sin_smul_circ (t₁ t t₂ : ℝ) :
    Real.sin (t₂ - t₁) • circ t =
      Real.sin (t₂ - t) • circ t₁ + Real.sin (t - t₁) • circ t₂ := by
  simp only [circ, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Real.sin_sub, Prod.mk.injEq]
  constructor <;> ring

/-- The chord inequality for `sin`-concave functions:
`g t sin (t₂ - t₁) ≥ g t₁ sin (t₂ - t) + g t₂ sin (t - t₁)` for `t₁ ≤ t ≤ t₂`, `t₂ - t₁ < π`. -/
theorem SinConcaveOn.chord {I : Set ℝ} {g : ℝ → ℝ} (hg : SinConcaveOn I g)
    {t₁ t t₂ : ℝ} (h₁ : t₁ ∈ I) (h₂ : t₂ ∈ I) (ht : t ∈ I) (h1t : t₁ ≤ t) (ht2 : t ≤ t₂)
    (hlt : t₁ < t₂) (hπ : t₂ - t₁ < π) :
    g t₁ * Real.sin (t₂ - t) + g t₂ * Real.sin (t - t₁) ≤ g t * Real.sin (t₂ - t₁) := by
  obtain ⟨C, G, hC, hhom, hconc, hcirc⟩ := hg
  set a := Real.sin (t₂ - t)
  set b := Real.sin (t - t₁)
  set s := Real.sin (t₂ - t₁)
  have ha : 0 ≤ a := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hb : 0 ≤ b := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by linarith) hπ
  have hab : 0 < a + b := by
    rcases eq_or_lt_of_le h1t with h | h
    · subst h; have : 0 < a := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      linarith
    · have : 0 < b := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      linarith
  have key := sin_smul_circ t₁ t t₂
  obtain ⟨hc1, hg1⟩ := hcirc t₁ h₁
  obtain ⟨hc2, hg2⟩ := hcirc t₂ h₂
  obtain ⟨hct, hgt⟩ := hcirc t ht
  have hconc' := hconc.2 hc1 hc2 (div_nonneg ha hab.le) (div_nonneg hb hab.le)
    (by field_simp)
  have hpt : (a / (a + b)) • circ t₁ + (b / (a + b)) • circ t₂ = (s / (a + b)) • circ t := by
    rw [div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, mul_smul, key,
      smul_add]
  rw [hpt, (hhom _ hct _ (div_pos hs hab)).2, hg1, hg2, hgt] at hconc'
  simp only [smul_eq_mul] at hconc'
  have := mul_le_mul_of_nonneg_left hconc' hab.le
  field_simp at this
  linarith

section OnInterval

variable {g : ℝ → ℝ} {τ : ℝ}

/-- A nonnegative `sin`-concave function on `[0, τ]` which is positive at `0` is positive on
`[0, τ) ∩ [0, π)`. -/
theorem SinConcaveOn.pos_of_pos_zero (hg : SinConcaveOn (Icc 0 τ) g)
    (hnn : ∀ t ∈ Icc 0 τ, 0 ≤ g t) (h0 : 0 < g 0) {t : ℝ} (ht0 : 0 ≤ t) (htτ : t < τ)
    (htπ : t < π) : 0 < g t := by
  rcases eq_or_lt_of_le ht0 with h | h
  · subst h; exact h0
  set x := min τ π / 2 + t / 2 with hx
  have hxτ : x ≤ τ := by have := min_le_left τ π; linarith
  have hxπ : x < π := by have := min_le_right τ π; linarith
  have htx : t < x := by
    have : t < min τ π := lt_min htτ htπ
    linarith
  have hch := hg.chord (t₁ := 0) (t := t) (t₂ := x) ⟨le_rfl, by linarith⟩ ⟨by linarith, hxτ⟩
    ⟨ht0, htτ.le⟩ ht0 htx.le (by linarith) (by linarith)
  have hsx : 0 < Real.sin (x - 0) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsxt : 0 < Real.sin (x - t) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hst : 0 ≤ Real.sin (t - 0) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith)
  have hgx := hnn x ⟨by linarith, hxτ⟩
  have : 0 < g t * Real.sin (x - 0) := by nlinarith [mul_pos h0 hsxt, mul_nonneg hgx hst]
  exact pos_of_mul_pos_left this hsx.le

theorem sin_sub_sin_sub (ε t : ℝ) :
    Real.sin ε - Real.sin (ε - t) = 2 * Real.cos (ε - t / 2) * Real.sin (t / 2) := by
  have h1 : Real.sin ε = Real.sin ((ε - t / 2) + t / 2) := by ring_nf
  have h2 : Real.sin (ε - t) = Real.sin ((ε - t / 2) - t / 2) := by ring_nf
  rw [h1, h2, Real.sin_add (ε - t / 2) (t / 2), Real.sin_sub (ε - t / 2) (t / 2)]; ring

/-- If a `sin`-concave function on `[0, τ]` attains its maximum at `0`, then
`g ε ≤ g 0 * cos ε` for `0 < ε ≤ τ`, `ε < π`. -/
theorem SinConcaveOn.le_mul_cos (hg : SinConcaveOn (Icc 0 τ) g)
    (hmax : ∀ t ∈ Icc 0 τ, g t ≤ g 0) {ε : ℝ} (hε : 0 < ε) (hετ : ε ≤ τ) (hεπ : ε < π) :
    g ε ≤ g 0 * Real.cos ε := by
  have hev : ∀ t ∈ Ioo 0 ε, g ε * Real.cos (t / 2) ≤ g 0 * Real.cos (ε - t / 2) := by
    intro t ⟨ht0, htε⟩
    have hch := hg.chord (t₁ := 0) (t := t) (t₂ := ε) ⟨le_rfl, by linarith⟩ ⟨hε.le, hετ⟩
      ⟨ht0.le, by linarith⟩ ht0.le htε.le hε (by linarith)
    have hgt := hmax t ⟨ht0.le, by linarith⟩
    have hsε : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε hεπ
    simp only [sub_zero] at hch
    have h1 : g ε * Real.sin t ≤ g 0 * (Real.sin ε - Real.sin (ε - t)) := by
      nlinarith [mul_le_mul_of_nonneg_right hgt hsε.le]
    rw [sin_sub_sin_sub] at h1
    have h2 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      rw [← Real.sin_two_mul]; ring_nf
    rw [h2] at h1
    have hs2 : 0 < Real.sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    nlinarith
  have hlim : Filter.Tendsto (fun t => g 0 * Real.cos (ε - t / 2) - g ε * Real.cos (t / 2))
      (nhdsWithin 0 (Ioi 0)) (nhds (g 0 * Real.cos ε - g ε)) := by
    have hc : Continuous (fun t => g 0 * Real.cos (ε - t / 2) - g ε * Real.cos (t / 2)) := by
      fun_prop
    have := hc.tendsto 0
    simp only [zero_div, sub_zero, Real.cos_zero, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev' : ∀ᶠ t in nhdsWithin 0 (Ioi 0),
      0 ≤ g 0 * Real.cos (ε - t / 2) - g ε * Real.cos (t / 2) := by
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    linarith [hev t ht]
  have := ge_of_tendsto hlim hev'
  linarith

/-- Lower comparison (first half of Lemma `compa`, for `κ = 1`). -/
theorem SinConcaveOn.ge_cos (hg : SinConcaveOn (Icc 0 τ) g)
    (hmax : ∀ t ∈ Icc 0 τ, g t ≤ g 0) {ε : ℝ} (hε : 0 < ε) (hετ : ε ≤ τ) (hεπ : ε < π / 2)
    {x : ℝ} (hx0 : 0 ≤ x) (hxε : x ≤ ε) :
    g ε / Real.cos ε * Real.cos x ≤ g x := by
  have hcε : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, hεπ⟩
  have hsε : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  have hc0 : g ε / Real.cos ε ≤ g 0 := by
    rw [div_le_iff₀ hcε]; exact hg.le_mul_cos hmax hε hετ (by linarith)
  rcases eq_or_lt_of_le hxε with h | h
  · subst h; rw [div_mul_cancel₀ _ hcε.ne']
  have hch := hg.chord (t₁ := 0) (t := x) (t₂ := ε) ⟨le_rfl, by linarith⟩ ⟨hε.le, hετ⟩
    ⟨hx0, by linarith⟩ hx0 hxε hε (by linarith)
  simp only [sub_zero] at hch
  have hsεx : 0 ≤ Real.sin (ε - x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hid : Real.sin ε * Real.cos x =
      Real.sin (ε - x) + Real.cos ε * Real.sin x := by
    rw [Real.sin_sub]; ring
  set c := g ε / Real.cos ε
  have hgε : g ε = c * Real.cos ε := by simp only [c]; field_simp
  rw [hgε] at hch
  have : c * (Real.sin ε * Real.cos x) ≤ g x * Real.sin ε := by
    rw [hid]; nlinarith [mul_le_mul_of_nonneg_right hc0 hsεx]
  nlinarith

/-- Upper comparison (second half of Lemma `compa`, for `κ = 1`). -/
theorem SinConcaveOn.le_cos (hg : SinConcaveOn (Icc 0 τ) g)
    (hmax : ∀ t ∈ Icc 0 τ, g t ≤ g 0) {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π / 2)
    {x : ℝ} (hεx : ε ≤ x) (hxτ : x ≤ τ) (hxπ : x < π) :
    g x ≤ g ε / Real.cos ε * Real.cos x := by
  have hcε : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, hεπ⟩
  have hsε : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  have hc0 : g ε / Real.cos ε ≤ g 0 := by
    rw [div_le_iff₀ hcε]; exact hg.le_mul_cos hmax hε (by linarith) (by linarith)
  rcases eq_or_lt_of_le hεx with h | h
  · subst h; rw [div_mul_cancel₀ _ hcε.ne']
  have hch := hg.chord (t₁ := 0) (t := ε) (t₂ := x) ⟨le_rfl, by linarith⟩ ⟨by linarith, hxτ⟩
    ⟨hε.le, by linarith⟩ hε.le hεx (by linarith) (by linarith)
  simp only [sub_zero] at hch
  have hsxε : 0 ≤ Real.sin (x - ε) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hid : Real.sin ε * Real.cos x =
      Real.cos ε * Real.sin x - Real.sin (x - ε) := by
    rw [Real.sin_sub]; ring
  set c := g ε / Real.cos ε
  have hgε : g ε = c * Real.cos ε := by simp only [c]; field_simp
  rw [hgε] at hch
  have : g x * Real.sin ε ≤ c * (Real.sin ε * Real.cos x) := by
    rw [hid]; nlinarith [mul_le_mul_of_nonneg_right hc0 hsxε]
  nlinarith

/-- A nonnegative `sin`-concave function on `[0, τ]`, positive at `0` and maximal at `0`,
lives on an interval of length at most `π / 2` (last assertion of Lemma `compa`). -/
theorem SinConcaveOn.le_pi_div_two (hg : SinConcaveOn (Icc 0 τ) g)
    (hnn : ∀ t ∈ Icc 0 τ, 0 ≤ g t) (h0 : 0 < g 0) (hmax : ∀ t ∈ Icc 0 τ, g t ≤ g 0) :
    τ ≤ π / 2 := by
  by_contra hτ
  push_neg at hτ
  have hπ := Real.pi_pos
  set x := min τ (3 * π / 4)
  have hxτ : x ≤ τ := min_le_left _ _
  have hx1 : π / 2 < x := lt_min hτ (by linarith)
  have hx2 : x ≤ 3 * π / 4 := min_le_right _ _
  have hpos : 0 < g (π / 4) :=
    hg.pos_of_pos_zero hnn h0 (by linarith) (by linarith) (by linarith)
  have hle := hg.le_cos hmax (ε := π / 4) (by linarith) (by linarith) (by linarith) hxτ
    (by linarith)
  have hcx : Real.cos x < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hx1 (by linarith)
  have hc : 0 < g (π / 4) / Real.cos (π / 4) :=
    div_pos hpos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have := hnn x ⟨by linarith, hxτ⟩
  nlinarith [mul_neg_of_pos_of_neg hc hcx]

end OnInterval

section Shape

variable {g : ℝ → ℝ} {a b : ℝ}

/-- A nonnegative `sin`-concave function on `[a, b]` (`b - a < π`) which does not vanish
identically has at most one maximum point (Lemma `minima`, first part; the hypothesis that
`g` is not identically zero is necessary, since `0` is `sin`-concave). -/
theorem SinConcaveOn.eq_of_isMax (hg : SinConcaveOn (Icc a b) g) (hab : b - a < π)
    (hnn : ∀ t ∈ Icc a b, 0 ≤ g t) (hne : ∃ t ∈ Icc a b, g t ≠ 0)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Icc a b) (hx₂ : x₂ ∈ Icc a b)
    (hm₁ : ∀ t ∈ Icc a b, g t ≤ g x₁) (hm₂ : ∀ t ∈ Icc a b, g t ≤ g x₂) : x₁ = x₂ := by
  have hM : g x₁ = g x₂ := le_antisymm (hm₂ _ hx₁) (hm₁ _ hx₂)
  have hpos : 0 < g x₁ := by
    obtain ⟨t, ht, ht0⟩ := hne
    exact lt_of_lt_of_le (lt_of_le_of_ne (hnn t ht) (Ne.symm ht0)) (hm₁ t ht)
  -- the key estimate, for an ordered pair of maximum points
  have key : ∀ y₁ y₂ : ℝ, y₁ ∈ Icc a b → y₂ ∈ Icc a b → y₁ < y₂ → g y₁ = g x₁ → g y₂ = g x₁ →
      False := by
    intro y₁ y₂ hy₁ hy₂ hlt hg1 hg2
    obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = (y₁ + y₂) / 2 := ⟨_, rfl⟩
    obtain ⟨d, hddef⟩ : ∃ d : ℝ, d = y₂ - y₁ := ⟨_, rfl⟩
    have hm : m ∈ Icc a b := ⟨by linarith [hy₁.1], by linarith [hy₂.2]⟩
    have hd : 0 < d := by linarith
    have hdπ : d < π := by linarith [hy₁.1, hy₂.2]
    have hch := hg.chord hy₁ hy₂ hm (by linarith) (by linarith) hlt (by linarith)
    have e1 : y₂ - m = d / 2 := by linarith
    have e2 : m - y₁ = d / 2 := by linarith
    have e3 : y₂ - y₁ = d := by linarith
    rw [e1, e2, e3, hg1, hg2] at hch
    have hsd : Real.sin d = 2 * Real.sin (d / 2) * Real.cos (d / 2) := by
      rw [← Real.sin_two_mul]; ring_nf
    rw [hsd] at hch
    have hs : 0 < Real.sin (d / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hc : Real.cos (d / 2) < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ)) (by linarith : d / 2 ≤ π)
        (by linarith : (0 : ℝ) < d / 2)
      simpa using this
    have hgm : g m ≤ g x₁ := hm₁ m hm
    have hgm0 : 0 ≤ g m := hnn m hm
    have h1 : g x₁ ≤ g m * Real.cos (d / 2) := by nlinarith
    have hc0 : 0 ≤ Real.cos (d / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    nlinarith [mul_le_mul_of_nonneg_right hgm hc0]
  rcases lt_trichotomy x₁ x₂ with h | h | h
  · exact (key x₁ x₂ hx₁ hx₂ h rfl hM.symm).elim
  · exact h
  · exact (key x₂ x₁ hx₂ hx₁ h hM.symm rfl).elim

/-- At an interior local minimum, a `sin`-concave function is nonpositive (Lemma `minima`,
second part: a nonnegative `sin`-concave function has no local minimum except at its zeros). -/
theorem SinConcaveOn.nonpos_of_isLocalMin (hg : SinConcaveOn (Icc a b) g) {y : ℝ}
    (hy : y ∈ Ioo a b) (hmin : IsLocalMin g y) : g y ≤ 0 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hmin
  set h := min (min (δ / 2) (π / 4)) (min (y - a) (b - y)) / 2
  have hm1 : 0 < min (min (δ / 2) (π / 4)) (min (y - a) (b - y)) :=
    lt_min (lt_min (by linarith) (by linarith [Real.pi_pos]))
      (lt_min (by linarith [hy.1]) (by linarith [hy.2]))
  have hh : 0 < h := by simp only [h]; linarith
  have hle1 : min (min (δ / 2) (π / 4)) (min (y - a) (b - y)) ≤ δ / 2 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hle2 : min (min (δ / 2) (π / 4)) (min (y - a) (b - y)) ≤ π / 4 :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hle3 : min (min (δ / 2) (π / 4)) (min (y - a) (b - y)) ≤ y - a :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hle4 : min (min (δ / 2) (π / 4)) (min (y - a) (b - y)) ≤ b - y :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hhδ : h < δ := by simp only [h]; linarith
  have hhπ : h < π / 4 := by simp only [h]; linarith
  have hya : a ≤ y - h := by simp only [h]; linarith
  have hyb : y + h ≤ b := by simp only [h]; linarith
  have g1 : g y ≤ g (y - h) := hball (by rw [Real.dist_eq]; simp [abs_of_pos hh, hhδ])
  have g2 : g y ≤ g (y + h) := hball (by rw [Real.dist_eq]; simp [abs_of_pos hh, hhδ])
  have hch := hg.chord (t₁ := y - h) (t := y) (t₂ := y + h) ⟨hya, by linarith⟩
    ⟨by linarith, hyb⟩ ⟨hy.1.le, hy.2.le⟩ (by linarith) (by linarith) (by linarith)
    (by linarith)
  have e1 : y + h - y = h := by ring
  have e2 : y - (y - h) = h := by ring
  have e3 : y + h - (y - h) = 2 * h := by ring
  rw [e1, e2, e3, Real.sin_two_mul] at hch
  have hs : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi hh (by linarith)
  have hc : Real.cos h < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ)) (by linarith : h ≤ π) hh
    simpa using this
  by_contra hpos
  push_neg at hpos
  have : 2 * g y * Real.sin h ≤ 2 * Real.sin h * Real.cos h * g y := by
    nlinarith [mul_le_mul_of_nonneg_right g1 hs.le, mul_le_mul_of_nonneg_right g2 hs.le]
  nlinarith [mul_pos (mul_pos hpos hs) (sub_pos.2 hc)]

end Shape

section Power

variable {f : ℝ → ℝ} {κ τ : ℝ}

theorem rpow_one_div_rpow {x κ : ℝ} (hx : 0 ≤ x) (hκ : 0 < κ) : (x ^ (1 / κ)) ^ κ = x := by
  rw [one_div, Real.rpow_inv_rpow hx hκ.ne']

/-- Lemma `minima` for `sin^κ`-concave functions: uniqueness of the maximum point. -/
theorem SinPowConcaveOn.eq_of_isMax (hκ : 0 < κ) {a b : ℝ}
    (hf : SinPowConcaveOn κ (Icc a b) f) (hab : b - a < π) (hne : ∃ t ∈ Icc a b, f t ≠ 0)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Icc a b) (hx₂ : x₂ ∈ Icc a b)
    (hm₁ : ∀ t ∈ Icc a b, f t ≤ f x₁) (hm₂ : ∀ t ∈ Icc a b, f t ≤ f x₂) : x₁ = x₂ := by
  obtain ⟨hnn, hg⟩ := hf
  have hk : 0 ≤ 1 / κ := by positivity
  refine hg.eq_of_isMax hab (fun t ht => Real.rpow_nonneg (hnn t ht) _) ?_ hx₁ hx₂
    (fun t ht => Real.rpow_le_rpow (hnn t ht) (hm₁ t ht) hk)
    (fun t ht => Real.rpow_le_rpow (hnn t ht) (hm₂ t ht) hk)
  obtain ⟨t, ht, ht0⟩ := hne
  refine ⟨t, ht, ?_⟩
  intro h
  apply ht0
  have := rpow_one_div_rpow (hnn t ht) hκ
  rw [h, Real.zero_rpow hκ.ne'] at this
  exact this.symm

/-- Lemma `minima` for `sin^κ`-concave functions: an interior local minimum is a zero. -/
theorem SinPowConcaveOn.eq_zero_of_isLocalMin (hκ : 0 < κ) {a b : ℝ}
    (hf : SinPowConcaveOn κ (Icc a b) f) {y : ℝ} (hy : y ∈ Ioo a b) (hmin : IsLocalMin f y) :
    f y = 0 := by
  obtain ⟨hnn, hg⟩ := hf
  have hk : 0 ≤ 1 / κ := by positivity
  have hmin' : IsLocalMin (fun t => f t ^ (1 / κ)) y := by
    have hIcc : Icc a b ∈ nhds y := Icc_mem_nhds hy.1 hy.2
    filter_upwards [hmin, hIcc] with t ht ht'
    exact Real.rpow_le_rpow (hnn y (Ioo_subset_Icc_self hy)) ht hk
  have h1 := hg.nonpos_of_isLocalMin hy hmin'
  have h2 : 0 ≤ f y ^ (1 / κ) := Real.rpow_nonneg (hnn y (Ioo_subset_Icc_self hy)) _
  have h3 : f y ^ (1 / κ) = 0 := le_antisymm h1 h2
  have := rpow_one_div_rpow (hnn y (Ioo_subset_Icc_self hy)) hκ
  rw [h3, Real.zero_rpow hκ.ne'] at this
  exact this.symm

end Power

section Raccord

/-- **Lemma `raccord`.**  A function which is concave on `[-a, 0]` and on `[0, a]`, and whose
left derivative at `0` is at least its right derivative at `0`, is concave on `[-a, a]`.
(The continuity assumption of the paper is not needed beyond the existence of the one-sided
derivatives.) -/
theorem concaveOn_Icc_of_glue {f : ℝ → ℝ} {a dl dr : ℝ} (hl : ConcaveOn ℝ (Icc (-a) 0) f)
    (hr : ConcaveOn ℝ (Icc 0 a) f) (hdl : HasDerivWithinAt f dl (Iio 0) 0)
    (hdr : HasDerivWithinAt f dr (Ioi 0) 0) (hd : dr ≤ dl) : ConcaveOn ℝ (Icc (-a) a) f := by
  rw [concaveOn_iff_slope_anti_adjacent]
  refine ⟨convex_Icc _ _, ?_⟩
  intro x y z hx hz hxy hyz
  -- tangent-line estimates at `0`
  have hL : ∀ u ∈ Icc (-a) 0, u < 0 → dl ≤ (f 0 - f u) / (0 - u) := by
    intro u hu hu0
    have := hl.le_slope_of_hasDerivWithinAt_Iio hu ⟨by linarith [hu.1], le_rfl⟩ hu0 hdl
    rwa [slope_def_field] at this
  have hR : ∀ u ∈ Icc 0 a, 0 < u → (f u - f 0) / (u - 0) ≤ dr := by
    intro u hu hu0
    have := hr.slope_le_of_hasDerivWithinAt_Ioi ⟨le_rfl, by linarith [hu.2]⟩ hu hu0 hdr
    rwa [slope_def_field] at this
  rcases le_or_gt z 0 with hz0 | hz0
  · exact (concaveOn_iff_slope_anti_adjacent.1 hl).2 ⟨hx.1, by linarith⟩ ⟨by linarith [hz.1], hz0⟩
      hxy hyz
  rcases le_or_gt 0 x with hx0 | hx0
  · exact (concaveOn_iff_slope_anti_adjacent.1 hr).2 ⟨hx0, by linarith [hx.2]⟩ ⟨by linarith, hz.2⟩
      hxy hyz
  have hRz := hR z ⟨hz0.le, hz.2⟩ hz0
  rw [div_le_iff₀ (by linarith)] at hRz
  rcases lt_trichotomy y 0 with hy0 | hy0 | hy0
  · have h1 := (concaveOn_iff_slope_anti_adjacent.1 hl).2 (x := x) (y := y) (z := 0)
      ⟨hx.1, hx0.le⟩ ⟨by linarith [hx.1], le_rfl⟩ hxy hy0
    have h2 := hL y ⟨by linarith [hx.1], hy0.le⟩ hy0
    set S := (f y - f x) / (y - x)
    have hA : (f 0 - f y) / (0 - y) ≤ S := h1
    rw [div_le_iff₀ (by linarith)] at hA
    rw [div_le_iff₀ (by linarith)]
    have hB : f z - f 0 ≤ S * (z - 0) := by nlinarith
    nlinarith
  · subst hy0
    have h2 := hL x ⟨hx.1, hx0.le⟩ hx0
    rw [div_le_iff₀ (by linarith)]
    have : dr ≤ (f 0 - f x) / (0 - x) := hd.trans h2
    nlinarith
  · have h1 := (concaveOn_iff_slope_anti_adjacent.1 hr).2 (x := 0) (y := y) (z := z)
      ⟨le_rfl, by linarith [hz.2]⟩ ⟨hz0.le, hz.2⟩ hy0 hyz
    have h2 := hL x ⟨hx.1, hx0.le⟩ hx0
    set S := (f z - f y) / (z - y)
    have hA : S * (y - 0) ≤ f y - f 0 := (le_div_iff₀ (by linarith)).1 h1
    have hR' := hR y ⟨hy0.le, by linarith [hz.2]⟩ hy0
    have hSd : S ≤ dl := by
      have : S ≤ dr := h1.trans hR'
      linarith
    rw [le_div_iff₀ (by linarith)] at h2
    rw [le_div_iff₀ (by linarith)]
    nlinarith

end Raccord

end Waist
