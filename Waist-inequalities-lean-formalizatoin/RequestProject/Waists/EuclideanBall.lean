module

public import RequestProject.Waists.Defs
public import RequestProject.Waist.Main
public import RequestProject.Waist.CapCyl
public import RequestProject.BallWaist.SphereFacts
public import RequestProject.Klartag.EuclidPartition

/-!
# Waist of the Euclidean ball (Akopyan–Karasev, arXiv:1608.06279)

**Theorem.**  For every map `f : B → ℝᵏ` continuous on a closed ball `B = B(c, R) ⊂ ℝⁿ`, some
fibre has lower Minkowski content (in codimension `k`) at least `vol B^{n-k}(R)`.

The proof is the one of the paper.  The orthogonal projection `P : 𝕊ⁿ⁺¹ → Bⁿ` is `1`-Lipschitz
and, by Archimedes' theorem, pushes the volume of `𝕊ⁿ⁺¹` forward to `2π` times the Lebesgue
measure of `Bⁿ`.  Gromov's waist theorem for `f ∘ P` gives a fibre whose `t`-neighbourhoods are
at least as large as those of `𝕊ⁿ⁺¹⁻ᵏ`, that is `≳ vol(𝕊ⁿ⁺¹⁻ᵏ) vₖ tᵏ = 2π v_{n-k} vₖ tᵏ`;
projecting down and letting `t → 0` gives the claim.
-/

@[expose] public section

noncomputable section

namespace Waists

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

/-! ### Archimedes' projection -/

/-- The orthogonal projection `ℝⁿ⁺² → ℝⁿ` along a coordinate plane; it pushes the volume of
`𝕊ⁿ⁺¹` forward to (at most) `2π` times Lebesgue measure. -/
theorem exists_archimedes_proj {n : ℕ} (hn : 0 < n) :
    ∃ P : Waist.E (n + 1) →L[ℝ] E n, (∀ u, ‖P u‖ ≤ ‖u‖) ∧
      ∀ A : Set (E n), Waist.sphereMeasure (n + 1) {u | P u ∈ A} ≤
        ENNReal.ofReal (2 * Real.pi) * volume A := by
  set e₁ : Waist.E (n + 1) := EuclideanSpace.single 0 1
  set e₂ : Waist.E (n + 1) := EuclideanSpace.single 1 1
  have hO : Waist.Hemi.Ortho e₁ e₂ :=
    ⟨by simp [e₁], by simp [e₂], by simp [e₁, e₂, EuclideanSpace.inner_single_left]⟩
  obtain ⟨ι, h1, h2, hσ⟩ := Waist.Cyl.exists_cyl_frame hn hO
  set P : Waist.E (n + 1) →L[ℝ] E n := ContinuousLinearMap.adjoint ι.toContinuousLinearMap
  have hPι : ∀ w, P (ι w) = w := fun w => ext_inner_right ℝ fun v => by
    rw [ContinuousLinearMap.adjoint_inner_left]; simp
  have hPe : ∀ e, (∀ w, ⟪ι w, e⟫ = 0) → P e = 0 := fun e he => ext_inner_right ℝ fun v => by
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]; simpa using he v
  refine ⟨P, fun u => ?_, fun A => ?_⟩
  · calc ‖P u‖ ≤ ‖P‖ * ‖u‖ := P.le_opNorm u
      _ ≤ 1 * ‖u‖ := by
        gcongr
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact ι.norm_toContinuousLinearMap_le
      _ = ‖u‖ := one_mul _
  set A' := toMeasurable volume A
  set T : Set (Waist.Sph (n + 1)) := {u | P u ∈ A'}
  have hT : MeasurableSet T :=
    (measurableSet_toMeasurable _ _).preimage (P.continuous.measurable.comp measurable_subtype_coe)
  have hpt : ∀ w ∈ ball (0 : E n) 1, ∀ φ : ℝ,
      (((↑) : Waist.Sph (n + 1) → Waist.E (n + 1)) '' T).indicator 1
        (√(1 - ‖w‖ ^ 2) • Waist.Hemi.ee e₁ e₂ φ + ι w) = A'.indicator (1 : E n → ℝ≥0∞) w := by
    intro w hw φ
    set p := √(1 - ‖w‖ ^ 2) • Waist.Hemi.ee e₁ e₂ φ + ι w with hp
    have hw1 : ‖w‖ ^ 2 ≤ 1 := by
      have := mem_ball_zero_iff.1 hw; nlinarith [norm_nonneg w]
    have hPp : P p = w := by
      rw [hp, map_add, map_smul, hPι, Waist.Hemi.ee, map_add, map_smul, map_smul, hPe e₁ h1,
        hPe e₂ h2]
      simp
    have hinner : ⟪Waist.Hemi.ee e₁ e₂ φ, ι w⟫ = 0 := by
      rw [real_inner_comm, Waist.Hemi.inner_ee, h1, h2]; ring
    have hpn : ‖p‖ = 1 := by
      have hsq : ‖p‖ ^ 2 = 1 := by
        rw [hp, norm_add_sq_real, real_inner_smul_left, hinner, norm_smul, Waist.Hemi.norm_ee hO,
          LinearIsometry.norm_map, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_one,
          Real.sq_sqrt (by linarith)]
        ring
      nlinarith [norm_nonneg p]
    by_cases hA : w ∈ A'
    · have hpT : p ∈ ((↑) : Waist.Sph (n + 1) → Waist.E (n + 1)) '' T :=
        ⟨⟨p, by simp [hpn]⟩, show P p ∈ A' by rw [hPp]; exact hA, rfl⟩
      rw [indicator_of_mem hA, indicator_of_mem hpT]; rfl
    · have hpT : p ∉ ((↑) : Waist.Sph (n + 1) → Waist.E (n + 1)) '' T := by
        rintro ⟨x, hx, hxp⟩
        exact hA (by rw [← hPp, ← hxp]; exact hx)
      rw [indicator_of_notMem hA, indicator_of_notMem hpT]
  calc Waist.sphereMeasure (n + 1) {u | P u ∈ A} ≤ Waist.sphereMeasure (n + 1) T :=
        measure_mono fun u hu => subset_toMeasurable _ _ hu
    _ = ∫⁻ w in ball (0 : E n) 1, ∫⁻ φ in Ioo (-Real.pi) Real.pi,
          (((↑) : Waist.Sph (n + 1) → Waist.E (n + 1)) '' T).indicator 1
            (√(1 - ‖w‖ ^ 2) • Waist.Hemi.ee e₁ e₂ φ + ι w) := hσ T hT
    _ = ∫⁻ w in ball (0 : E n) 1, ENNReal.ofReal (2 * Real.pi) * A'.indicator 1 w := by
        refine setLIntegral_congr_fun measurableSet_ball fun w hw => ?_
        rw [setLIntegral_congr_fun measurableSet_Ioo fun φ _ => hpt w hw φ, setLIntegral_const,
          Real.volume_Ioo, mul_comm]
        ring_nf
    _ ≤ ∫⁻ w, ENNReal.ofReal (2 * Real.pi) * A'.indicator 1 w := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (2 * Real.pi) * volume A := by
        rw [lintegral_const_mul _ (measurable_one.indicator (measurableSet_toMeasurable _ _)),
          lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]

/-- The volume of the unit ball: `vₘ = π^{m/2} / Γ(m/2 + 1)`. -/
theorem volume_unitBall_E (m : ℕ) :
    volume (ball (0 : E m) 1) = ENNReal.ofReal (√Real.pi ^ m / Real.Gamma (m / 2 + 1)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : ball (0 : E 0) 1 = univ := by
      ext x; simp [Subsingleton.elim x 0]
    rw [this, ← (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
      MeasurableSet.univ.nullMeasurableSet, preimage_univ, volume_pi, Measure.pi_univ]
    simp
  · haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    rw [EuclideanSpace.volume_ball]; simp

/-- The volume of the sphere: `vol 𝕊ᵐ⁺¹ = 2π vₘ`. -/
theorem sphereMeasure_univ_succ (m : ℕ) :
    Waist.sphereMeasure (m + 1) univ = ENNReal.ofReal (2 * Real.pi) * volume (ball (0 : E m) 1) := by
  rw [Waist.sphereMeasure, Measure.toSphere_apply_univ, finrank_euclideanSpace_fin,
    volume_unitBall_E, volume_unitBall_E]
  have hG : Real.Gamma (((m + 1 + 1 : ℕ) : ℝ) / 2 + 1) =
      ((m : ℝ) / 2 + 1) * Real.Gamma (m / 2 + 1) := by
    rw [show ((m + 1 + 1 : ℕ) : ℝ) / 2 + 1 = ((m : ℝ) / 2 + 1) + 1 by push_cast; ring]
    exact Real.Gamma_add_one (by positivity)
  have hGp : 0 < Real.Gamma ((m : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [hG, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hpi : √Real.pi ^ (m + 1 + 1) = Real.pi * √Real.pi ^ m := by
    rw [pow_add, pow_one, pow_succ, mul_assoc, Real.mul_self_sqrt Real.pi_pos.le]; ring
  rw [hpi]
  field_simp
  push_cast
  ring

/-- Lower bound for the neighbourhoods of the equator `𝕊ⁿ⁻ᵏ ⊂ 𝕊ⁿ` (`0 < k ≤ n`):
`vol(𝕊ⁿ⁻ᵏ + s) ≥ cos^{n-k} s · sinc^{k-1} s · vol(𝕊ⁿ⁻ᵏ) vₖ sᵏ` for `0 ≤ s ≤ π/2`. -/
theorem equator_tube_lower {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s ≤ Real.pi / 2) :
    ENNReal.ofReal (Real.cos s ^ (n - k) * Real.sinc s ^ (k - 1) * s ^ k) *
      Waist.sphereMeasure (n - k) univ * volume (ball (0 : E k) 1) ≤
        Waist.sphereMeasure n (Waist.tube (Waist.equator n k) s) := by
  have h := BallWaist.W_lower (n := n) (k := n - k) (by omega) hs0 hs
  rw [show n - (n - k) = k by omega] at h
  exact h

/-- The volume of a Euclidean ball. -/
theorem volume_closedBall_E {m : ℕ} (x : E m) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) = ENNReal.ofReal (r ^ m) * volume (ball (0 : E m) 1) := by
  rw [Measure.addHaar_closedBall _ _ hr, finrank_euclideanSpace_fin]

/-! ### The theorem -/

/-- **Waist of the Euclidean ball**, for a ball of positive radius and `0 < k`. -/
theorem ball_waist_of_pos {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (c : E n) {R : ℝ} (hR : 0 < R)
    (f : E n → E k) (hf : ContinuousOn f (closedBall c R)) :
    ∃ y, volume (closedBall (0 : E (n - k)) R) ≤
      minkowski volume dist k (closedBall c R ∩ f ⁻¹' {y}) := by
  have hn : 0 < n := lt_of_lt_of_le hk hkn
  obtain ⟨P, hPn, hPμ⟩ := exists_archimedes_proj hn
  -- the projection onto the ball `B(c, R)`
  set Q : Waist.Sph (n + 1) → E n := fun u => c + R • P u with hQ
  have hQc : Continuous Q := by fun_prop
  have hQmem : ∀ u, Q u ∈ closedBall c R := by
    intro u
    have := hPn u
    rw [mem_closedBall, dist_eq_norm]
    simp only [hQ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    have hu : ‖(u : Waist.E (n + 1))‖ = 1 := by simp
    nlinarith [norm_nonneg (P u)]
  have hQlip : ∀ u v, dist (Q u) (Q v) ≤ R * Waist.geoDist u v := by
    intro u v
    rw [dist_eq_norm]
    simp only [hQ, add_sub_add_left_eq_sub, ← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left ((hPn _).trans (Klartag.chord_le_geoDist u v)) hR.le
  have hQμ : ∀ A, Waist.sphereMeasure (n + 1) {u | Q u ∈ A} ≤
      ENNReal.ofReal (2 * Real.pi) * ((ENNReal.ofReal (R ^ n))⁻¹ * volume A) := by
    intro A
    have h := hPμ ((fun w => R • w) ⁻¹' ((fun w => c + w) ⁻¹' A))
    rw [Measure.addHaar_preimage_smul _ hR.ne', measure_preimage_add, finrank_euclideanSpace_fin,
      abs_of_pos (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)] at h
    exact h
  -- Gromov's waist theorem for `f ∘ Q`
  let g : C(Waist.Sph (n + 1), E k) := ⟨fun u => f (Q u), hf.comp_continuous hQc hQmem⟩
  obtain ⟨y, hy⟩ := Waist.gromov_waist (by omega : k ≤ n + 1) g
  refine ⟨y, ?_⟩
  set F := closedBall c R ∩ f ⁻¹' {y}
  set v : ℕ → ℝ≥0∞ := fun m => volume (ball (0 : E m) 1) with hv
  set cf : ℝ → ℝ := fun s => Real.cos s ^ (n + 1 - k) * Real.sinc s ^ (k - 1) with hcf
  -- the estimate at scale `t = R s`
  have key : ∀ s, 0 < s → s ≤ Real.pi / 2 →
      ENNReal.ofReal (cf s) * (ENNReal.ofReal (R ^ n * s ^ k) * (v (n - k) * v k)) ≤
        volume (nbhd dist F (R * s)) := by
    intro s hs0 hs
    have h1 := equator_tube_lower (n := n + 1) hk (by omega) hs0.le hs
    rw [show n + 1 - k = n - k + 1 by omega, sphereMeasure_univ_succ] at h1
    have h2 := hy s hs0
    have h3 : Waist.tube (g ⁻¹' {y}) s ⊆ {u | Q u ∈ nbhd dist F (R * s)} := by
      rintro u ⟨u', hu', hd⟩
      refine ⟨Q u', ⟨hQmem u', hu'⟩, ?_⟩
      exact (hQlip u u').trans (mul_le_mul_of_nonneg_left hd hR.le)
    have h4 := ((h1.trans h2).trans (measure_mono h3)).trans (hQμ _)
    have hc0 : 0 ≤ cf s := by
      have := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hs⟩
      have h' : 0 ≤ Real.sinc s := by
        rw [Real.sinc_of_ne_zero hs0.ne']
        exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hs0.le (by linarith)) hs0.le
      positivity
    have h5 : ENNReal.ofReal (cf s * s ^ k) * (v (n - k) * v k) ≤
        (ENNReal.ofReal (R ^ n))⁻¹ * volume (nbhd dist F (R * s)) := by
      have h4' : ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (cf s * s ^ k) * (v (n - k) * v k)) ≤
          ENNReal.ofReal (2 * Real.pi) * ((ENNReal.ofReal (R ^ n))⁻¹ *
            volume (nbhd dist F (R * s))) := by
        refine le_trans (le_of_eq ?_) h4
        simp only [hcf, hv, show n + 1 - k = n - k + 1 by omega]
        ring
      exact (ENNReal.mul_le_mul_iff_right (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top).1 h4'
    have hRn : ENNReal.ofReal (R ^ n) ≠ 0 := by simp [hR]
    calc ENNReal.ofReal (cf s) * (ENNReal.ofReal (R ^ n * s ^ k) * (v (n - k) * v k))
        = ENNReal.ofReal (R ^ n) * (ENNReal.ofReal (cf s * s ^ k) * (v (n - k) * v k)) := by
          rw [ENNReal.ofReal_mul (p := R ^ n) (by positivity), ENNReal.ofReal_mul hc0]; ring
      _ ≤ ENNReal.ofReal (R ^ n) * ((ENNReal.ofReal (R ^ n))⁻¹ *
            volume (nbhd dist F (R * s))) := by gcongr
      _ = volume (nbhd dist F (R * s)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hRn ENNReal.ofReal_ne_top, one_mul]
  -- the ratio at scale `t ∈ (0, Rπ/2]`
  have hvk : v k ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hvk' : v k ≠ ⊤ := measure_ball_lt_top.ne
  have hratio : ∀ t, 0 < t → t ≤ R * (Real.pi / 2) →
      ENNReal.ofReal (cf (t / R)) * volume (closedBall (0 : E (n - k)) R) ≤
        volume (nbhd dist F t) / volume (closedBall (0 : E k) t) := by
    intro t ht0 ht
    have hs0 : 0 < t / R := div_pos ht0 hR
    have hs : t / R ≤ Real.pi / 2 := by rw [div_le_iff₀ hR]; linarith
    have := key (t / R) hs0 hs
    rw [mul_div_cancel₀ _ hR.ne'] at this
    rw [volume_closedBall_E _ hR.le, volume_closedBall_E _ ht0.le,
      ENNReal.le_div_iff_mul_le (Or.inl (mul_ne_zero (by simp [ht0]) hvk))
        (Or.inl (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvk'))]
    refine le_trans (le_of_eq ?_) this
    have hRk : R ^ n * (t / R) ^ k = R ^ (n - k) * t ^ k := by
      have : R ^ n = R ^ (n - k) * R ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
      rw [this, div_pow]
      field_simp
    rw [hRk, ENNReal.ofReal_mul (p := R ^ (n - k)) (by positivity)]
    simp only [hv]
    ring
  -- passing to the limit `t → 0⁺`
  have hcf0 : Tendsto (fun t => ENNReal.ofReal (cf (t / R))) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun t => ENNReal.ofReal (cf (t / R)) := by
      refine ENNReal.continuous_ofReal.comp ?_
      simp only [hcf]
      have := Real.continuous_sinc
      fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [hcf] using this
  refine ENNReal.le_of_forall_lt_one_mul_le fun a ha => ?_
  refine le_liminf_of_le (by isBoundedDefault) ?_
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), a < ENNReal.ofReal (cf (t / R)) :=
    hcf0.eventually (lt_mem_nhds ha)
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 (R * (Real.pi / 2)) :=
    Ioc_mem_nhdsGT (by positivity)
  filter_upwards [hev1, hev2] with t h1 h2
  exact (mul_le_mul_left h1.le _).trans (hratio t h2.1 h2.2)

end Waists
