module

public import RequestProject.Waist.HemisphereCase
public import RequestProject.Waist.BorsukUlam

/-!
# Cylindrical coordinates on the sphere (Archimedes' formula)

For an orthonormal pair `e₁, e₂` in `ℝ^{q+2}` we complete it to an isometric splitting
`ℝ^{q+2} = span(e₁, e₂) ⊕ ι(ℝ^q)`.  Every unit vector is
`u = √(1 - |w|²) (cos φ e₁ + sin φ e₂) + ι w` with `|w| < 1`, `φ ∈ (-π, π)`, and the surface
measure is `dφ dw` (`sphereMeasure_eq_cyl`).
-/

@[expose] public section

noncomputable section

namespace Waist

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal Pointwise

namespace Cyl

variable {q : ℕ}

theorem lintegral_Ioo01_pow (m : ℕ) :
    ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ m) = ENNReal.ofReal (1 / (m + 1)) := by
  rw [setLIntegral_ofReal_eq_intervalIntegral zero_le_one (by fun_prop)
    (fun t ht => pow_nonneg ht.1 _) subset_rfl Ioo_subset_Ioc_self, integral_pow]
  norm_num

theorem sin_image_Ioo : Real.sin '' Ioo 0 (Real.pi / 2) = Ioo 0 1 := by
  apply Subset.antisymm
  · rintro _ ⟨β, hβ, rfl⟩
    refine ⟨Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, Real.pi_pos]), ?_⟩
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith [hβ.1, Real.pi_pos], hβ.2.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hβ.2
  · have := intermediate_value_Ioo (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi / 2)
      Real.continuous_sin.continuousOn
    simpa using this

theorem lintegral_Ioo01_sin {g : ℝ → ℝ≥0∞} :
    ∫⁻ t in Ioo (0 : ℝ) 1, g t =
      ∫⁻ β in Ioo 0 (Real.pi / 2), ENNReal.ofReal (Real.cos β) * g (Real.sin β) := by
  rw [← sin_image_Ioo, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun x _ => (Real.hasDerivAt_sin x).hasDerivWithinAt)
    (Real.strictMonoOn_sin.injOn.mono (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc (by linarith [Real.pi_pos]) le_rfl)))]
  refine setLIntegral_congr_fun measurableSet_Ioo fun β hβ => ?_
  rw [abs_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩)]

theorem cyl_core (hq : 0 < q) (F G : ℝ × EuclideanSpace ℝ (Fin q) → ℝ≥0∞) (hF : Measurable F)
    (hG : Measurable G)
    (hFG : ∀ s : ℝ, 0 < s → ∀ r : ℝ, 0 < r → ∀ w : EuclideanSpace ℝ (Fin q), r ^ 2 + ‖w‖ ^ 2 = 1 →
      F (s * r, s • w) = (Iio (1 : ℝ)).indicator (fun _ => G (r, w)) s) :
    ((q : ℝ≥0∞) + 2) * ∫⁻ w, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * F (r, w) =
      ∫⁻ w in ball (0 : EuclideanSpace ℝ (Fin q)) 1, G (√(1 - ‖w‖ ^ 2), w) := by
  set K : sphere (0 : EuclideanSpace ℝ (Fin q)) 1 → ℝ≥0∞ := fun v =>
    ∫⁻ β in Ioo 0 (Real.pi / 2), G (Real.cos β, Real.sin β • (v : EuclideanSpace ℝ (Fin q))) *
      ENNReal.ofReal (Real.cos β * Real.sin β ^ (q - 1)) with hK
  have hcos : ∀ β ∈ Ioo 0 (Real.pi / 2), 0 < Real.cos β := fun β hβ =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩
  have hsin : ∀ β ∈ Ioo 0 (Real.pi / 2), 0 < Real.sin β := fun β hβ =>
    Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, Real.pi_pos])
  -- left-hand side
  have hL : ∫⁻ w, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * F (r, w) =
      ∫⁻ v, ENNReal.ofReal (1 / ((q + 1 : ℕ) + 1)) * K v
        ∂((volume : Measure (EuclideanSpace ℝ (Fin q))).toSphere) := by
    have hm : Measurable fun w : EuclideanSpace ℝ (Fin q) =>
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * F (r, w) :=
      ((by fun_prop : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin q) =>
        ENNReal.ofReal p.1).mul hF).lintegral_prod_left'
    rw [lintegral_euclid_polar hq _ hm]
    refine lintegral_congr fun v => ?_
    have hv : ‖(v : EuclideanSpace ℝ (Fin q))‖ = 1 := by simp
    have hX : Measurable fun x : ℝ × ℝ => F (x.1, x.2 • (v : EuclideanSpace ℝ (Fin q))) :=
      hF.comp (by fun_prop)
    have e1 : ∫⁻ t in Ioi (0 : ℝ), (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
        F (r, t • (v : EuclideanSpace ℝ (Fin q)))) * ENNReal.ofReal (t ^ (q - 1)) =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ), F (r, t • (v : EuclideanSpace ℝ (Fin q))) *
          ENNReal.ofReal (r ^ 1 * t ^ (q - 1)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [pow_one, ENNReal.ofReal_mul (le_of_lt hr)]; ring
    rw [e1, lintegral_lintegral_swap (by
      refine Measurable.aemeasurable ?_
      exact (hX.comp measurable_swap).mul (by fun_prop)),
      lintegral_quadrant_polar 1 (q - 1) _ hX]
    have e2 : ∀ s ∈ Ioi (0 : ℝ), ∫⁻ t in Ioo 0 (Real.pi / 2),
        F (s * Real.cos t, (s * Real.sin t) • (v : EuclideanSpace ℝ (Fin q))) *
          ENNReal.ofReal (s ^ (1 + (q - 1) + 1) * (Real.cos t ^ 1 * Real.sin t ^ (q - 1))) =
        (Iio (1 : ℝ)).indicator (fun s => ENNReal.ofReal (s ^ (q + 1))) s * K v := by
      intro s hs
      rw [hK, ← lintegral_const_mul' _ _ (by
        by_cases h1 : s ∈ Iio (1 : ℝ) <;> simp [h1])]
      refine setLIntegral_congr_fun measurableSet_Ioo fun β hβ => ?_
      have hnorm : Real.cos β ^ 2 + ‖Real.sin β • (v : EuclideanSpace ℝ (Fin q))‖ ^ 2 = 1 := by
        rw [norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      have hq1 : 1 + (q - 1) + 1 = q + 1 := by omega
      rw [show (s * Real.sin β) • (v : EuclideanSpace ℝ (Fin q)) =
          s • (Real.sin β • (v : EuclideanSpace ℝ (Fin q))) from mul_smul _ _ _,
        hFG s hs _ (hcos β hβ) _ hnorm, hq1, pow_one]
      by_cases h1 : s ∈ Iio (1 : ℝ)
      · rw [indicator_of_mem h1, indicator_of_mem h1, ENNReal.ofReal_mul (pow_nonneg hs.le _)]
        ring
      · rw [indicator_of_notMem h1, indicator_of_notMem h1]; simp
    rw [setLIntegral_congr_fun measurableSet_Ioi e2, lintegral_mul_const _ ((by fun_prop :
      Measurable fun s : ℝ => ENNReal.ofReal (s ^ (q + 1))).indicator measurableSet_Iio),
      setLIntegral_indicator measurableSet_Iio, Iio_inter_Ioi, lintegral_Ioo01_pow, mul_comm]
  -- right-hand side
  have hR : ∫⁻ w in ball (0 : EuclideanSpace ℝ (Fin q)) 1, G (√(1 - ‖w‖ ^ 2), w) =
      ∫⁻ v, K v ∂((volume : Measure (EuclideanSpace ℝ (Fin q))).toSphere) := by
    have hmG : Measurable fun w : EuclideanSpace ℝ (Fin q) => G (√(1 - ‖w‖ ^ 2), w) :=
      hG.comp (by fun_prop)
    rw [← lintegral_indicator measurableSet_ball, lintegral_euclid_polar hq _
      (hmG.indicator measurableSet_ball)]
    refine lintegral_congr fun v => ?_
    have hv : ‖(v : EuclideanSpace ℝ (Fin q))‖ = 1 := by simp
    have e1 : ∫⁻ t in Ioi (0 : ℝ), (ball (0 : EuclideanSpace ℝ (Fin q)) 1).indicator
        (fun w => G (√(1 - ‖w‖ ^ 2), w)) (t • (v : EuclideanSpace ℝ (Fin q))) *
          ENNReal.ofReal (t ^ (q - 1)) =
        ∫⁻ t in Ioi (0 : ℝ), (Iio (1 : ℝ)).indicator (fun t =>
          G (√(1 - t ^ 2), t • (v : EuclideanSpace ℝ (Fin q))) * ENNReal.ofReal (t ^ (q - 1))) t := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have htn : ‖t • (v : EuclideanSpace ℝ (Fin q))‖ = t := by
        rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos ht]
      by_cases h1 : t ∈ Iio (1 : ℝ)
      · rw [indicator_of_mem h1, indicator_of_mem (by simpa [htn] using h1), htn]
      · rw [indicator_of_notMem h1, indicator_of_notMem (by simpa [htn] using h1), zero_mul]
    rw [e1, setLIntegral_indicator measurableSet_Iio, Iio_inter_Ioi, lintegral_Ioo01_sin, hK]
    refine setLIntegral_congr_fun measurableSet_Ioo fun β hβ => ?_
    have hc : √(1 - Real.sin β ^ 2) = Real.cos β := by
      rw [← Real.cos_sq', Real.sqrt_sq (hcos β hβ).le]
    rw [hc, ENNReal.ofReal_mul (hcos β hβ).le]; ring
  rw [hL, hR, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]
  have : ((q : ℝ≥0∞) + 2) * ENNReal.ofReal (1 / ((q + 1 : ℕ) + 1)) = 1 := by
    rw [show ((q : ℝ≥0∞) + 2) = ENNReal.ofReal ((q + 1 : ℕ) + 1) by
      rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]; push_cast; ring,
      ← ENNReal.ofReal_mul (by positivity), mul_one_div_cancel (by positivity), ENNReal.ofReal_one]
  rw [this, one_mul]

theorem exists_frameQ {e₁ e₂ : E (q + 1)} (h : Hemi.Ortho e₁ e₂) :
    ∃ Q : EuclideanSpace ℝ (Fin (q + 1 + 1)) ≃ₗᵢ[ℝ] E (q + 1),
      Q (EuclideanSpace.single 0 1) = e₁ ∧ Q (EuclideanSpace.single 1 1) = e₂ := by
  set v : Fin (q + 1 + 1) → E (q + 1) := fun i => if i = 0 then e₁ else if i = 1 then e₂ else 0
  have h10 : (1 : Fin (q + 1 + 1)) ≠ 0 := by simp
  have hv : Orthonormal ℝ (({0, 1} : Set (Fin (q + 1 + 1))).restrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    dsimp only [Set.restrict]
    simp only [mem_insert_iff, mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [v, h10, h.inner₁₂, h.norm₁, h.norm₂, real_inner_comm e₁ e₂]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨b.repr.symm, ?_, ?_⟩
  · rw [OrthonormalBasis.repr_symm_single, hb 0 (by simp)]; simp [v]
  · rw [OrthonormalBasis.repr_symm_single, hb 1 (by simp)]; simp [v, h10]

theorem splitPQ_add_split (hh : 2 + q = q + 1 + 1) (x : EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin q)) :
    splitPQ hh (x, w) = x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 +
      splitPQ hh (0, w) := by
  ext i
  rw [splitPQ_apply, PiLp.add_apply, splitPQ_apply]
  rcases hj : (sumFinEquiv hh).symm i with j | j
  · have hi : i = sumFinEquiv hh (Sum.inl j) := by rw [← hj]; simp
    subst hi
    fin_cases j <;> simp [Fin.ext_iff]
  · have hi : i = sumFinEquiv hh (Sum.inr j) := by rw [← hj]; simp
    subst hi
    simp [Fin.ext_iff, EuclideanSpace.single_apply]
    omega

theorem lintegral_polar2 (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p, f p = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ φ in Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal r * f (r * Real.cos φ, r * Real.sin φ) := by
  have hpol : (⇑polarCoord.symm) = fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2) :=
    funext polarCoord_symm_apply
  rw [← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod ℝ ℝ,
    ← Measure.prod_restrict, lintegral_prod _ (by
      refine Measurable.aemeasurable ?_
      exact (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1).smul
        (hf.comp (by rw [hpol]; fun_prop)))]
  simp only [hpol, smul_eq_mul]

/-- An isometric embedding of `ℝ^q` onto the orthogonal complement of `span(e₁, e₂)`, together with
Archimedes' formula for the sphere measure in the corresponding cylindrical coordinates. -/
theorem exists_cyl_frame (hq : 0 < q) {e₁ e₂ : E (q + 1)} (h : Hemi.Ortho e₁ e₂) :
    ∃ ι : EuclideanSpace ℝ (Fin q) →ₗᵢ[ℝ] E (q + 1),
      (∀ w, ⟪ι w, e₁⟫ = 0) ∧ (∀ w, ⟪ι w, e₂⟫ = 0) ∧
      ∀ T : Set (Sph (q + 1)), MeasurableSet T →
        sphereMeasure (q + 1) T =
          ∫⁻ w in ball (0 : EuclideanSpace ℝ (Fin q)) 1, ∫⁻ φ in Ioo (-Real.pi) Real.pi,
            (((↑) : Sph (q + 1) → E (q + 1)) '' T).indicator 1
              (√(1 - ‖w‖ ^ 2) • Hemi.ee e₁ e₂ φ + ι w) := by
  obtain ⟨Q, hQ1, hQ2⟩ := exists_frameQ h
  have hh : 2 + q = q + 1 + 1 := by omega
  have hsplit0 : ∀ u v : EuclideanSpace ℝ (Fin q),
      splitPQ hh (0, u + v) = splitPQ hh (0, u) + splitPQ hh (0, v) := by
    intro u v; ext i
    simp only [splitPQ_apply, PiLp.add_apply]
    rcases (sumFinEquiv hh).symm i with j | j <;> simp
  let ι : EuclideanSpace ℝ (Fin q) →ₗᵢ[ℝ] E (q + 1) :=
    { toFun := fun w => Q (splitPQ hh (0, w))
      map_add' := fun u v => by simp only [hsplit0, map_add]
      map_smul' := fun c w => by
        simp only [RingHom.id_apply]
        rw [show ((0 : EuclideanSpace ℝ (Fin 2)), c • w) = c • ((0 : EuclideanSpace ℝ (Fin 2)), w)
          by simp, splitPQ_smul, map_smul]
      norm_map' := fun w => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.norm_map]
        have h1 := norm_splitPQ_sq hh (0, w)
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_add] at h1
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1 }
  have hι : ∀ w, ι w = Q (splitPQ hh (0, w)) := fun _ => rfl
  have hΨ : ∀ (x : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin q)),
      Q (splitPQ hh (x, w)) = x 0 • e₁ + x 1 • e₂ + ι w := by
    intro x w
    rw [splitPQ_add_split, map_add, map_add, map_smul, map_smul, hQ1, hQ2, hι]
  have he1 : Q (splitPQ hh (EuclideanSpace.single 0 1, 0)) = e₁ := by rw [hΨ]; simp
  have he2 : Q (splitPQ hh (EuclideanSpace.single 1 1, 0)) = e₂ := by rw [hΨ]; simp
  have horth : ∀ (i : Fin 2) w, ⟪ι w, Q (splitPQ hh (EuclideanSpace.single i 1, 0))⟫ = 0 := by
    intro i w
    rw [hι, LinearIsometryEquiv.inner_map_map, inner_splitPQ]; simp
  have horth1 : ∀ w, ⟪ι w, e₁⟫ = 0 := fun w => by simpa [he1] using horth 0 w
  have horth2 : ∀ w, ⟪ι w, e₂⟫ = 0 := fun w => by simpa [he2] using horth 1 w
  refine ⟨ι, horth1, horth2, fun T hT => ?_⟩
  have hT'm : MeasurableSet (((↑) : Sph (q + 1) → E (q + 1)) '' T) :=
    MeasurableSet.subtype_image isClosed_sphere.measurableSet hT
  have hCm : MeasurableSet (Ioo (0 : ℝ) 1 • (((↑) : Sph (q + 1) → E (q + 1)) '' T) : Set (E (q + 1))) := by
    rw [cone_eq]
    exact ((measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)).inter
      ((by fun_prop : Measurable fun x : E (q + 1) => ‖x‖⁻¹ • x) hT'm)
  set T' : Set (E (q + 1)) := ((↑) : Sph (q + 1) → E (q + 1)) '' T with hT'
  set C : Set (E (q + 1)) := (Ioo (0 : ℝ) 1 • (((↑) : Sph (q + 1) → E (q + 1)) '' T) : Set (E (q + 1))) with hC
  have hιc : Continuous ι := ι.continuous
  have hcont : Continuous fun p : (ℝ × EuclideanSpace ℝ (Fin q)) × ℝ =>
      p.1.1 • Hemi.ee e₁ e₂ p.2 + ι p.1.2 := by
    unfold Hemi.ee; fun_prop
  set F : ℝ × EuclideanSpace ℝ (Fin q) → ℝ≥0∞ := fun p =>
    ∫⁻ φ in Ioo (-Real.pi) Real.pi, C.indicator 1 (p.1 • Hemi.ee e₁ e₂ φ + ι p.2) with hF
  set G : ℝ × EuclideanSpace ℝ (Fin q) → ℝ≥0∞ := fun p =>
    ∫⁻ φ in Ioo (-Real.pi) Real.pi, T'.indicator 1 (p.1 • Hemi.ee e₁ e₂ φ + ι p.2) with hG
  have hFm : Measurable F :=
    ((measurable_one.indicator hCm).comp hcont.measurable).lintegral_prod_right'
  have hGm : Measurable G :=
    ((measurable_one.indicator hT'm).comp hcont.measurable).lintegral_prod_right'
  have hFG : ∀ s : ℝ, 0 < s → ∀ r : ℝ, 0 < r → ∀ w : EuclideanSpace ℝ (Fin q),
      r ^ 2 + ‖w‖ ^ 2 = 1 → F (s * r, s • w) = (Iio (1 : ℝ)).indicator (fun _ => G (r, w)) s := by
    intro s hs r hr w hrw
    have hpt : ∀ φ : ℝ, C.indicator 1 ((s * r) • Hemi.ee e₁ e₂ φ + ι (s • w)) =
        (Iio (1 : ℝ)).indicator (fun _ => T'.indicator (1 : E (q + 1) → ℝ≥0∞)
          (r • Hemi.ee e₁ e₂ φ + ι w)) s := by
      intro φ
      set y := r • Hemi.ee e₁ e₂ φ + ι w with hy
      have hinner : ⟪r • Hemi.ee e₁ e₂ φ, ι w⟫ = 0 := by
        rw [real_inner_smul_left, Hemi.ee, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_comm, horth1, real_inner_comm, horth2]; ring
      have hyn : ‖y‖ = 1 := by
        have h2 : ‖y‖ ^ 2 = 1 := by
          rw [hy, norm_add_sq_real, hinner, norm_smul, Hemi.norm_ee h, LinearIsometry.norm_map,
            Real.norm_eq_abs, mul_one, sq_abs]; linarith
        nlinarith [norm_nonneg y]
      have hsy : (s * r) • Hemi.ee e₁ e₂ φ + ι (s • w) = s • y := by
        rw [hy, map_smul, smul_add, smul_smul]
      let ξ : Sph (q + 1) := ⟨y, by simp [hyn]⟩
      have hiff := smul_mem_cone_iff T ξ hs
      have hT'iff : y ∈ T' ↔ ξ ∈ T := by
        constructor
        · rintro ⟨x, hx, hxy⟩
          have : x = ξ := Subtype.ext hxy
          rwa [← this]
        · intro h; exact ⟨ξ, h, rfl⟩
      rw [hsy]
      by_cases h1 : s < 1
      · rw [indicator_of_mem (show s ∈ Iio (1 : ℝ) from h1)]
        by_cases h2 : ξ ∈ T
        · rw [indicator_of_mem (hiff.2 ⟨h1, h2⟩), indicator_of_mem (hT'iff.2 h2)]; rfl
        · rw [indicator_of_notMem (fun hm => h2 (hiff.1 hm).2),
            indicator_of_notMem (fun hm => h2 (hT'iff.1 hm))]
      · rw [indicator_of_notMem (show s ∉ Iio (1 : ℝ) from h1),
          indicator_of_notMem (fun hm => h1 (hiff.1 hm).1)]
    simp only [hF, hG]
    simp_rw [hpt]
    by_cases h1 : s < 1
    · simp [indicator_of_mem (show s ∈ Iio (1 : ℝ) from h1)]
    · simp [indicator_of_notMem (show s ∉ Iio (1 : ℝ) from h1)]
  have hvol : volume C = ∫⁻ w, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * F (r, w) := by
    have hmp := Q.measurePreserving.comp (measurePreserving_splitPQ hh)
    have hCi : Measurable (C.indicator (1 : E (q + 1) → ℝ≥0∞)) := measurable_one.indicator hCm
    rw [← lintegral_indicator_one hCm, ← hmp.lintegral_comp hCi,
      lintegral_prod_symm (fun z => C.indicator (1 : E (q + 1) → ℝ≥0∞) ((⇑Q ∘ splitPQ hh) z))
        (hCi.comp hmp.measurable).aemeasurable]
    refine lintegral_congr fun w => ?_
    have hm2 : MeasurePreserving (fun p : ℝ × ℝ => WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p))
        volume volume :=
      (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
    have hmx : Measurable fun x : EuclideanSpace ℝ (Fin 2) =>
        C.indicator (1 : E (q + 1) → ℝ≥0∞) ((⇑Q ∘ splitPQ hh) (x, w)) :=
      hCi.comp (hmp.measurable.comp (by fun_prop))
    simp only [Function.comp_apply] at hmx ⊢
    rw [← hm2.lintegral_comp hmx, lintegral_polar2 (fun p : ℝ × ℝ => C.indicator (1 : E (q + 1) → ℝ≥0∞)
      (Q (splitPQ hh (WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p), w))))
      (hmx.comp hm2.measurable)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    simp only [hF]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
    congr 2
    rw [hΨ]
    simp [Hemi.ee, smul_add, smul_smul]
  rw [sphereMeasure_eq_volume_cone hT, ← hC, hvol,
    show ((q + 1 : ℕ) : ℝ≥0∞) + 1 = (q : ℝ≥0∞) + 2 by push_cast; ring,
    cyl_core hq F G hFm hGm hFG]

end Cyl

end Waist
