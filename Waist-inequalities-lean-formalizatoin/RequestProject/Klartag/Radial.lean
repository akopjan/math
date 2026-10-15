module

public import RequestProject.Klartag.Gauss

/-!
# Radial tools for Klartag's Lemma 5.1

* `antitone_of_logConcave_ray` : a log-concave function `G` on `[0, ∞)` with
  `G(s) ≤ G(0) e^{s²/2}` is non-increasing.
* `radial_ineq` : the single-crossing inequality for integrals on a ray.
* `lintegral_polar` : integration in polar coordinates on `ℝˡ`.
-/

@[expose] public section

noncomputable section

namespace Klartag

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

theorem le_zero_of_logConcave_ray {G : ℝ → ℝ} (h0 : ∀ t, 0 ≤ t → 0 ≤ G t)
    (hlc : ∀ b l : ℝ, 0 ≤ b → 0 < l → l < 1 → G 0 ^ (1 - l) * G b ^ l ≤ G (l * b))
    (hmax : ∀ s, 0 ≤ s → G s ≤ G 0 * Real.exp (s ^ 2 / 2)) {u : ℝ} (hu : 0 ≤ u) :
    G u ≤ G 0 := by
  by_contra hlt
  push_neg at hlt
  rcases hu.eq_or_lt with rfl | hu0
  · exact lt_irrefl _ hlt
  have hG0 : 0 < G 0 := by
    rcases (h0 0 le_rfl).eq_or_lt with h | h
    · have := hmax u hu; rw [← h, zero_mul] at this; linarith
    · exact h
  set q := G u / G 0 with hq
  have hq1 : 1 < q := by rw [hq, one_lt_div hG0]; exact hlt
  set L := Real.log q with hL
  have hL0 : 0 < L := Real.log_pos hq1
  set s := min (u / 2) (L / u) with hs
  have hs0 : 0 < s := lt_min (by linarith) (by positivity)
  have hsu : s < u := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsL : s ≤ L / u := min_le_right _ _
  set l := s / u with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l < 1 := by rw [hl, div_lt_one hu0]; exact hsu
  have hmain := (hlc u l hu hl0 hl1).trans (hmax (l * u) (by positivity))
  have hlu : l * u = s := by rw [hl]; field_simp
  rw [hlu] at hmain
  -- `G 0 ^ (1 - l) * G u ^ l = G 0 * q ^ l`
  have hGu : G u = G 0 * q := by rw [hq]; field_simp
  have hrw : G 0 ^ (1 - l) * G u ^ l = G 0 * q ^ l := by
    rw [hGu, Real.mul_rpow hG0.le (by linarith), ← mul_assoc, ← Real.rpow_add hG0,
      sub_add_cancel, Real.rpow_one]
  rw [hrw] at hmain
  have hql : q ^ l ≤ Real.exp (s ^ 2 / 2) := le_of_mul_le_mul_left hmain hG0
  have hlog := Real.log_le_log (by positivity) hql
  rw [Real.log_rpow (by linarith), Real.log_exp] at hlog
  -- `l * L ≤ s ^ 2 / 2` with `l = s / u`, so `L / u ≤ s / 2 ≤ L / (2u)`
  have h1 : s / u * L ≤ s ^ 2 / 2 := hlog
  have h2 : L / u ≤ s / 2 := by
    have : s * (L / u) ≤ s * (s / 2) := by
      calc s * (L / u) = s / u * L := by ring
        _ ≤ s ^ 2 / 2 := h1
        _ = s * (s / 2) := by ring
    exact le_of_mul_le_mul_left this hs0
  have h3 : 0 < L / u := by positivity
  linarith

/-- A log-concave function on `[0, ∞)` with `G(s) ≤ G(0) e^{s²/2}` is non-increasing. -/
theorem antitone_of_logConcave_ray {G : ℝ → ℝ} (h0 : ∀ t, 0 ≤ t → 0 ≤ G t)
    (hlc : ∀ a b l : ℝ, 0 ≤ a → 0 ≤ b → 0 < l → l < 1 →
      G a ^ (1 - l) * G b ^ l ≤ G ((1 - l) * a + l * b))
    (hmax : ∀ s, 0 ≤ s → G s ≤ G 0 * Real.exp (s ^ 2 / 2)) {t u : ℝ} (ht : 0 ≤ t)
    (htu : t ≤ u) : G u ≤ G t := by
  have hle : ∀ v, 0 ≤ v → G v ≤ G 0 := fun v hv =>
    le_zero_of_logConcave_ray h0 (fun b l hb hl0 hl1 => by
      simpa using hlc 0 b l le_rfl hb hl0 hl1) hmax hv
  rcases htu.eq_or_lt with rfl | htu'
  · exact le_rfl
  rcases ht.eq_or_lt with rfl | ht0
  · exact hle u (by linarith)
  have hu0 : 0 < u := by linarith
  set l := t / u with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l < 1 := by rw [hl, div_lt_one hu0]; exact htu'
  have h := hlc 0 u l le_rfl hu0.le hl0 hl1
  have hlu : (1 - l) * 0 + l * u = t := by rw [hl]; field_simp; ring
  rw [hlu] at h
  have hGu0 := h0 u hu0.le
  rcases hGu0.eq_or_lt with hz | hpos
  · rw [← hz]; exact h0 t ht
  calc G u = G u ^ (1 - l) * G u ^ l := by
        rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
    _ ≤ G 0 ^ (1 - l) * G u ^ l := by
        gcongr
        · linarith
        · exact hle u hu0.le
    _ ≤ G t := h

/-- **Single-crossing inequality** on a ray. -/
theorem radial_ineq {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν] {S : Set X}
    (hS : MeasurableSet S) {A B : X → ℝ≥0∞} (hA : Measurable A) (hB : Measurable B)
    (hAB : ∀ t ∈ S, ∀ u ∉ S, B t * A u ≤ A t * B u) :
    (∫⁻ t in S, B t ∂ν) * ∫⁻ t, A t ∂ν ≤ (∫⁻ t in S, A t ∂ν) * ∫⁻ t, B t ∂ν := by
  have hcross : (∫⁻ t in S, B t ∂ν) * (∫⁻ t in Sᶜ, A t ∂ν) ≤
      (∫⁻ t in S, A t ∂ν) * (∫⁻ t in Sᶜ, B t ∂ν) := by
    rw [← lintegral_indicator hS, ← lintegral_indicator hS.compl, ← lintegral_indicator hS,
      ← lintegral_indicator hS.compl, ← lintegral_lintegral_mul (hB.indicator hS).aemeasurable
        (hA.indicator hS.compl).aemeasurable, ← lintegral_lintegral_mul
        (hA.indicator hS).aemeasurable (hB.indicator hS.compl).aemeasurable]
    refine lintegral_mono fun t => lintegral_mono fun u => ?_
    by_cases ht : t ∈ S
    · by_cases hu : u ∈ Sᶜ
      · rw [indicator_of_mem ht, indicator_of_mem hu, indicator_of_mem ht, indicator_of_mem hu]
        exact hAB t ht u hu
      · rw [indicator_of_notMem hu, indicator_of_notMem hu, mul_zero, mul_zero]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, zero_mul, zero_mul]
  have hA' : ∫⁻ t, A t ∂ν = (∫⁻ t in S, A t ∂ν) + ∫⁻ t in Sᶜ, A t ∂ν :=
    (lintegral_add_compl _ hS).symm
  have hB' : ∫⁻ t, B t ∂ν = (∫⁻ t in S, B t ∂ν) + ∫⁻ t in Sᶜ, B t ∂ν :=
    (lintegral_add_compl _ hS).symm
  rw [hA', hB', mul_add, mul_add]
  calc (∫⁻ t in S, B t ∂ν) * (∫⁻ t in S, A t ∂ν) + (∫⁻ t in S, B t ∂ν) * (∫⁻ t in Sᶜ, A t ∂ν)
      ≤ (∫⁻ t in S, B t ∂ν) * (∫⁻ t in S, A t ∂ν) +
          (∫⁻ t in S, A t ∂ν) * (∫⁻ t in Sᶜ, B t ∂ν) := add_le_add le_rfl hcross
    _ = _ := by rw [mul_comm (∫⁻ t in S, B t ∂ν)]

/-- **Integration in polar coordinates** on `ℝˡ`, `ℓ ≥ 1`. -/
theorem lintegral_polar {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {F : EE ℓ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x = ∫⁻ θ : sphere (0 : EE ℓ) 1, ∫⁻ t : Ioi (0 : ℝ), F (t.1 • θ.1)
      ∂(Measure.volumeIoiPow (ℓ - 1)) ∂((volume : Measure (EE ℓ)).toSphere) := by
  haveI : Nontrivial (EE ℓ) := by
    have : 0 < Module.finrank ℝ (EE ℓ) := by simp; omega
    exact Module.nontrivial_of_finrank_pos this
  have h0 : ∫⁻ x in ({0} : Set (EE ℓ)), F x = 0 :=
    setLIntegral_measure_zero _ _ (measure_singleton 0)
  have h1 : ∫⁻ x, F x = ∫⁻ x in ({0}ᶜ : Set (EE ℓ)), F x := by
    rw [← lintegral_add_compl F (measurableSet_singleton (0 : EE ℓ)), h0, zero_add]
  rw [h1, ← lintegral_subtype_comap (measurableSet_singleton (0 : EE ℓ)).compl]
  set Φ := homeomorphUnitSphereProd (EE ℓ)
  have hΦ := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (EE ℓ))
  rw [finrank_euclideanSpace_fin] at hΦ
  have hrw : ∀ x : ({0}ᶜ : Set (EE ℓ)),
      F x = (fun p : sphere (0 : EE ℓ) 1 × Ioi (0 : ℝ) => F (p.2.1 • p.1.1)) (Φ x) := by
    intro x
    have hx : (x : EE ℓ) ≠ 0 := x.2
    simp only [Φ, homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe,
      smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]
  refine (lintegral_congr fun x => hrw x).trans
    ((hΦ.lintegral_comp_emb Φ.measurableEmbedding (fun p => F (p.2.1 • p.1.1))).trans ?_)
  exact lintegral_prod _ (hF.comp ((measurable_subtype_coe.comp measurable_snd).smul
    (measurable_subtype_coe.comp measurable_fst))).aemeasurable

end Klartag

end
