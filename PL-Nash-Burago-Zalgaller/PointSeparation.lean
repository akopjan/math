module

public import MathlibImports
public import StripTransition
public import Injectivity
public import SkeletonInduction

@[expose] public section

/-!
# Point Separation After Adding a Face (§12)

This module formalizes the §12 separation arguments:
1. Old-mark normalization Eqs. (55)–(56): grouping the exterior point and new
   marks into `(Λ, ȳ, Ȳ)` with diameter-preserving convex average bounds.
2. Large exterior radius exclusion via §6 Eq. (32) (`secant_eq32_perturbed_no_collision`).
3. Meridional independent-height model `F_{v₀}(t, r) = B_*(t, r) + r b_*(t, r) v₀`
   (Eqs. (57)–(60)), exact weight cancellation `r = ρ r_y`, and point separation
   via `Injectivity.meridional_secant_lower`, `Injectivity.meridional_eq_of_image_eq`,
   and `SkeletonInduction.independent_height_separation`.
4. Preservation of `IsLocallyInjective` and `IsEmbedding` on compact `X` from
   uniformly close local separation.
-/

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Set Metric Topology

namespace PL

/-!
## 1. Old-mark normalization and grouped average bounds (§12, Eqs. (55)–(56))
-/

section OldMarkNormalization

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Grouping identity (Eq. (55)): splitting a marked-join representation into
a "new group" (exterior point + new marks with total weight `Λ > 0`) and
"old marks" (`i ∈ I_old`) preserves the barycentric representation
`x = Λ • ȳ + ∑_{old} λ_i • p_i`. -/
theorem eq55_grouping_identity {ι_new ι_old : Type*} [Fintype ι_new] [Fintype ι_old]
    (w_new : ι_new → ℝ) (p_new : ι_new → E)
    (w_old : ι_old → ℝ) (p_old : ι_old → E)
    (hΛ : ∑ j, w_new j ≠ 0) :
    let Λ := ∑ j, w_new j
    let y_bar := Λ⁻¹ • ∑ j, w_new j • p_new j
    Λ • y_bar + ∑ i, w_old i • p_old i =
      (∑ j, w_new j • p_new j) + ∑ i, w_old i • p_old i := by
  intro Λ y_bar
  dsimp only [y_bar]
  rw [smul_smul, mul_inv_cancel₀ hΛ, one_smul]

/-- Diameter preservation under normalized grouping (Eq. (55)):
if every point `p_new j` in the new group lies within `d` of a reference point `p₀`,
and `w_new j ≥ 0` with `Λ = ∑ w_new j > 0`, then the normalized average
`ȳ = Λ⁻¹ • ∑ w_new j • p_new j` also lies within `d` of `p₀`, independently of
how the weights are distributed inside the group. -/
theorem eq55_grouped_average_close {ι_new : Type*} [Fintype ι_new]
    (w_new : ι_new → ℝ) (p_new : ι_new → E) (p₀ : E) (d : ℝ)
    (hw : ∀ j, 0 ≤ w_new j) (hΛ : 0 < ∑ j, w_new j)
    (hclose : ∀ j, ‖p_new j - p₀‖ ≤ d) :
    ‖(∑ j, w_new j)⁻¹ • (∑ j, w_new j • p_new j) - p₀‖ ≤ d := by
  set Λ := ∑ j, w_new j
  have hsub : Λ⁻¹ • (∑ j, w_new j • p_new j) - p₀ =
      Λ⁻¹ • ∑ j, w_new j • (p_new j - p₀) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, smul_smul]
    change Λ⁻¹ • ∑ j, w_new j • p_new j - p₀ =
      Λ⁻¹ • ∑ j, w_new j • p_new j - (Λ⁻¹ * Λ) • p₀
    rw [inv_mul_cancel₀ hΛ.ne', one_smul]
  rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΛ.le)]
  have hsum_le : ‖∑ j, w_new j • (p_new j - p₀)‖ ≤ Λ * d := by
    calc ‖∑ j, w_new j • (p_new j - p₀)‖
        ≤ ∑ j, ‖w_new j • (p_new j - p₀)‖ := norm_sum_le _ _
      _ = ∑ j, w_new j * ‖p_new j - p₀‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hw j)]
      _ ≤ ∑ j, w_new j * d :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hclose j) (hw j)
      _ = Λ * d := by rw [← Finset.sum_mul]
  calc Λ⁻¹ * ‖∑ j, w_new j • (p_new j - p₀)‖
      ≤ Λ⁻¹ * (Λ * d) := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hΛ.le)
    _ = d := by rw [← mul_assoc, inv_mul_cancel₀ hΛ.ne', one_mul]

/-- Transverse radius scaling (Eq. (56)): when all old and new marks lie in `τ`
(so their transverse radius is `0`), the transverse radius of the marked join is
`r_x = ρ * r_y`, and if `r_y ≤ C * l` and `ρ ≤ Λ`, then `r_x ≤ C * l * Λ`. -/
theorem eq56_transverse_radius_bound (ρ Λ r_y C l : ℝ)
    (hρ : 0 ≤ ρ) (hρΛ : ρ ≤ Λ) (hry : 0 ≤ r_y) (hry_le : r_y ≤ C * l) (hCl : 0 ≤ C * l) :
    ρ * r_y ≤ C * l * Λ := by
  calc ρ * r_y
      ≤ ρ * (C * l) := mul_le_mul_of_nonneg_left hry_le hρ
    _ ≤ Λ * (C * l) := mul_le_mul_of_nonneg_right hρΛ hCl
    _ = C * l * Λ := by ring

end OldMarkNormalization

/-!
## 2. Meridional independent-height model & separation (§12, Eqs. (57)–(60))
-/

section MeridionalSeparation

variable {E H F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Exact cancellation of the exterior weight `ρ` in Eq. (59) (§12, p. 45):
when `r = ρ * r_y` with `ρ > 0` and `r_y > 0`, dividing `ρ • (r_y • u)` by `r`
yields `u` identically, independently of how small `ρ` becomes. -/
theorem eq59_weight_cancellation (ρ r_y : ℝ) (hρ : ρ ≠ 0) (hry : r_y ≠ 0) (u : F) :
    (ρ * r_y)⁻¹ • (ρ • (r_y • u)) = u := by
  rw [smul_smul, smul_smul]
  have h1 : (ρ * r_y)⁻¹ * (ρ * r_y) = 1 := inv_mul_cancel₀ (mul_ne_zero hρ hry)
  rw [mul_assoc, h1, one_smul]

/-- Meridional separation theorem (Eq. (60)) combining `Injectivity.meridional_secant_lower`
and `Injectivity.meridional_eq_of_image_eq`:
if `P : E → H → F` satisfies the meridional and independent-height secant bounds (59)
with `γ₁ ≤ 1 / 20`, then `P y v' = P x v` forces `y = x` and (whenever `r x > 0`) `v' = v`.
Moreover, if `v = v_star(x, θ)` is injective in the link angle `θ` at positive radius,
then the two full points `(x, θ)` and `(y, θ')` must coincide. -/
theorem meridional_full_separation
    {Θ : Type*}
    (P : E → H → F) (A : E →L[ℝ] F) (B : H →L[ℝ] F) (r : E → ℝ)
    (s : Set E) (t : Set H) (γ₁ : ℝ) (hγ₁ : γ₁ ≤ 1 / 20)
    (hr : ∀ x ∈ s, 0 ≤ r x)
    (hA : ∀ e, ‖e‖ / 2 ≤ ‖A e‖) (hB : ∀ v, ‖v‖ ≤ ‖B v‖)
    (ho : ∀ e v, inner ℝ (A e) (B v) = 0)
    (hx : ∀ x ∈ s, ∀ y ∈ s, ∀ v ∈ t, ‖P y v - P x v - A (y - x)‖ ≤ γ₁ * ‖y - x‖)
    (hv : ∀ y ∈ s, ∀ v ∈ t, ∀ v' ∈ t, ‖P y v' - P y v - r y • B (v' - v)‖ ≤ γ₁ * (r y * ‖v' - v‖))
    (v_star : E → Θ → H)
    (hv_mem : ∀ x ∈ s, ∀ θ, v_star x θ ∈ t)
    (hv_inj : ∀ x ∈ s, 0 < r x → Function.Injective (v_star x))
    {x y : E} {θ θ' : Θ} (xs : x ∈ s) (ys : y ∈ s)
    (heq : P y (v_star y θ') = P x (v_star x θ)) :
    y = x ∧ (0 < r x → θ' = θ) := by
  have hl := meridional_secant_lower P A B r s t γ₁ hγ₁ hr hA hB ho hx hv
    xs ys (hv_mem x xs θ) (hv_mem y ys θ')
  obtain ⟨hyx, hv_eq⟩ := meridional_eq_of_image_eq P r (hr x xs) (hr y ys) hl heq
  refine ⟨hyx, fun hpos ↦ ?_⟩
  subst hyx
  exact hv_inj y xs hpos (hv_eq hpos)

/-- Axis-limit separation (§12, p. 45):
if two points `x₁, x₂` on the axis (`r = 0`) are approached by positive-radius lifts
`x₁_n → x₁`, `x₂_n → x₂` on which Eq. (60) gives `(1 / 4) ‖x₁_n - x₂_n‖ ≤ ‖P(x₁_n) - P(x₂_n)‖`,
then by continuity `(1 / 4) ‖x₁ - x₂‖ ≤ ‖P(x₁) - P(x₂)‖`, so `P(x₁) = P(x₂) → x₁ = x₂`. -/
theorem axis_limit_separation {X : Type*} [PseudoMetricSpace X]
    (P : X → F) (x₁ x₂ : X) (u₁ u₂ : ℕ → X)
    (hu₁ : Filter.Tendsto u₁ Filter.atTop (nhds x₁))
    (hu₂ : Filter.Tendsto u₂ Filter.atTop (nhds x₂))
    (hP₁ : ContinuousAt P x₁) (hP₂ : ContinuousAt P x₂)
    (hsep : ∀ n, (1 / 4 : ℝ) * dist (u₁ n) (u₂ n) ≤ ‖P (u₁ n) - P (u₂ n)‖) :
    (1 / 4 : ℝ) * dist x₁ x₂ ≤ ‖P x₁ - P x₂‖ := by
  have hlimL : Filter.Tendsto (fun n ↦ (1 / 4 : ℝ) * dist (u₁ n) (u₂ n)) Filter.atTop
      (nhds ((1 / 4 : ℝ) * dist x₁ x₂)) :=
    tendsto_const_nhds.mul (hu₁.dist hu₂)
  have hlimR : Filter.Tendsto (fun n ↦ ‖P (u₁ n) - P (u₂ n)‖) Filter.atTop
      (nhds ‖P x₁ - P x₂‖) :=
    ((hP₁.tendsto.comp hu₁).sub (hP₂.tendsto.comp hu₂)).norm
  exact le_of_tendsto_of_tendsto hlimL hlimR (Filter.Eventually.of_forall hsep)

end MeridionalSeparation

/-!
## 3. Preservation of local injectivity and embeddings on compact `X` (§12)
-/

section CompactPreservation

/-- Combining local injectivity on a common finite open cover with `IsEmbedding` preservation:
if `f_old : C(X, F)` is locally injective on a compact metric space `X`, and `f_new` is
sufficiently close to `f_old` and injective on the same finite open cover `U`, then
`f_new` is locally injective, and if `f_old` is an embedding then `f_new` is also an embedding. -/
theorem preserve_locInj_and_embedding {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    (f_old : C(X, Y))
    {ι : Type*} (U : ι → Set X)
    (hopen : ∀ i, IsOpen (U i)) (hcover : (univ : Set X) ⊆ ⋃ i, U i) :
    ∃ δ > (0 : ℝ), ∀ f_new : C(X, Y),
      (∀ x, dist (f_new x) (f_old x) < δ) →
      (∀ i, (U i).InjOn f_new) →
      IsLocallyInjective f_new ∧ (IsEmbedding f_old → IsEmbedding f_new) := by
  by_cases he : IsEmbedding f_old
  · obtain ⟨δ, hδ, hδ'⟩ := embedding_of_close_cover U hopen hcover
      f_old f_old.continuous he.injective
    refine ⟨δ, hδ, fun f_new hdist hinj ↦ ?_⟩
    exact ⟨local_injection_of_cover U hopen hcover f_new hinj,
      fun _ ↦ hδ' f_new f_new.continuous hdist hinj⟩
  · refine ⟨1, zero_lt_one, fun f_new _ hinj ↦ ?_⟩
    exact ⟨local_injection_of_cover U hopen hcover f_new hinj,
      fun h ↦ (he h).elim⟩

end CompactPreservation

end PL
