module

public import RequestProject.Klartag.Gauss

/-!
# The waist of the cube from the Gaussian waist (Klartag's transportation trick)

The one-dimensional Gaussian distribution function `Φ` pushes `γ₁` forward to the uniform
measure on `(0,1)` and is `1/√(2π)`-Lipschitz.  Applying it coordinatewise gives a
`1/√(2π)`-Lipschitz map `G : ℝⁿ → (0,1)ⁿ` with `G_* γ_n = λ_n`.  Hence the Gaussian waist
inequality for `f ∘ G` gives the waist inequality for `f` on the cube.
-/

@[expose] public section

noncomputable section

namespace Klartag

open MeasureTheory Metric Set Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise NNReal

/-- The standard one-dimensional Gaussian distribution function. -/
def Phi (t : ℝ) : ℝ := (gaussianReal 0 1 (Iic t)).toReal

theorem Phi_sub {a b : ℝ} (hab : a ≤ b) :
    Phi b - Phi a = (gaussianReal 0 1 (Ioc a b)).toReal := by
  unfold Phi
  rw [← Iic_union_Ioc_eq_Iic hab, measure_union (Set.disjoint_left.2 fun x hx hx' =>
    not_lt.2 (mem_Iic.1 hx) (mem_Ioc.1 hx').1) measurableSet_Ioc,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  ring

theorem gaussianPDFReal_le (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 / √(2 * Real.pi) := by
  rw [gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one, one_div]
  calc (√(2 * Real.pi))⁻¹ * Real.exp (-(x - 0) ^ 2 / 2) ≤ (√(2 * Real.pi))⁻¹ * 1 := by
        gcongr
        rw [Real.exp_le_one_iff]
        have := sq_nonneg (x - 0)
        linarith
    _ = _ := mul_one _

theorem gaussianReal_Ioc_le (a b : ℝ) :
    gaussianReal 0 1 (Ioc a b) ≤ ENNReal.ofReal ((b - a) / √(2 * Real.pi)) := by
  rw [gaussianReal_apply _ one_ne_zero]
  calc ∫⁻ x in Ioc a b, gaussianPDF 0 1 x ≤ ∫⁻ _x in Ioc a b, ENNReal.ofReal (1 / √(2 * Real.pi)) :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (gaussianPDFReal_le x)
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

theorem Phi_sub_le {a b : ℝ} (hab : a ≤ b) : Phi b - Phi a ≤ (b - a) / √(2 * Real.pi) := by
  rw [Phi_sub hab]
  exact ENNReal.toReal_le_of_le_ofReal (by
    have : 0 ≤ b - a := by linarith
    positivity) (gaussianReal_Ioc_le a b)

theorem gaussianReal_Ioc_pos {a b : ℝ} (hab : a < b) : 0 < gaussianReal 0 1 (Ioc a b) := by
  refine pos_iff_ne_zero.2 fun h => ?_
  have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero) h
  rw [Real.volume_Ioc] at this
  simp at this
  linarith

theorem Phi_strictMono : StrictMono Phi := by
  intro a b hab
  have := Phi_sub hab.le
  have hpos := ENNReal.toReal_pos (gaussianReal_Ioc_pos hab).ne' (measure_ne_top _ _)
  linarith

theorem dist_Phi_le (a b : ℝ) : dist (Phi a) (Phi b) ≤ dist a b / √(2 * Real.pi) := by
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total a b with hab | hab
  · rw [abs_of_nonpos (by linarith [Phi_strictMono.monotone hab]), abs_of_nonpos (by linarith)]
    rw [neg_sub, neg_sub]
    exact Phi_sub_le hab
  · rw [abs_of_nonneg (by linarith [Phi_strictMono.monotone hab]), abs_of_nonneg (by linarith)]
    exact Phi_sub_le hab

theorem continuous_Phi : Continuous Phi := by
  rw [Metric.continuous_iff]
  intro b ε hε
  refine ⟨ε * √(2 * Real.pi), by positivity, fun a ha => ?_⟩
  calc dist (Phi a) (Phi b) ≤ dist a b / √(2 * Real.pi) := dist_Phi_le a b
    _ < ε * √(2 * Real.pi) / √(2 * Real.pi) := by gcongr
    _ = ε := by field_simp

theorem Phi_mem_Ioo (t : ℝ) : Phi t ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · have := Phi_sub (show t - 1 ≤ t by linarith)
    have h1 := ENNReal.toReal_pos (gaussianReal_Ioc_pos (show t - 1 < t by linarith)).ne'
      (measure_ne_top _ _)
    have h2 : 0 ≤ Phi (t - 1) := ENNReal.toReal_nonneg
    linarith
  · have := Phi_sub (show t ≤ t + 1 by linarith)
    have h1 := ENNReal.toReal_pos (gaussianReal_Ioc_pos (show t < t + 1 by linarith)).ne'
      (measure_ne_top _ _)
    have h2 : Phi (t + 1) ≤ 1 := by
      unfold Phi
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    linarith

theorem tendsto_Phi_atTop : Tendsto Phi atTop (𝓝 1) := by
  have := tendsto_measure_Iic_atTop (gaussianReal 0 1)
  rw [measure_univ] at this
  have h := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp this
  simpa [Function.comp_def] using h

theorem tendsto_Phi_atBot : Tendsto Phi atBot (𝓝 0) := by
  have := tendsto_measure_iInter_atBot (μ := gaussianReal 0 1) (s := Iic)
    (fun _ => measurableSet_Iic.nullMeasurableSet) (fun _ _ h => Iic_subset_Iic.2 h)
    ⟨0, measure_ne_top _ _⟩
  have hI : (⋂ t : ℝ, Iic t) = ∅ := by
    ext x
    simp only [mem_iInter, mem_Iic, mem_empty_iff_false, iff_false, not_forall, not_le]
    exact ⟨x - 1, by linarith⟩
  rw [hI, measure_empty] at this
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
  simpa [Function.comp_def, Phi] using h

theorem surjOn_Phi : SurjOn Phi univ (Ioo 0 1) := by
  intro c hc
  obtain ⟨a, ha⟩ := (tendsto_Phi_atBot.eventually (gt_mem_nhds hc.1)).exists
  obtain ⟨b, hb⟩ := (tendsto_Phi_atTop.eventually (lt_mem_nhds hc.2)).exists
  have hab : a ≤ b := (Phi_strictMono.lt_iff_lt.1 (ha.trans hb)).le
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hab continuous_Phi.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨x, mem_univ _, hx⟩

theorem map_gaussianReal_Phi : (gaussianReal 0 1).map Phi = volume.restrict (Ioo 0 1) := by
  haveI : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]; simp⟩
  refine Measure.ext_of_Iic _ _ fun c => ?_
  rw [Measure.map_apply continuous_Phi.measurable measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic]
  rcases le_or_gt c 0 with hc0 | hc0
  · have h1 : Phi ⁻¹' Iic c = ∅ := by
      ext x; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_le_of_lt hc0 (Phi_mem_Ioo x).1
    have h2 : Iic c ∩ Ioo (0 : ℝ) 1 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false]
      intro h; linarith [h.2.1]
    rw [h1, h2, measure_empty, measure_empty]
  rcases le_or_gt 1 c with hc1 | hc1
  · have h1 : Phi ⁻¹' Iic c = univ := by
      ext x; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact ((Phi_mem_Ioo x).2.le.trans hc1)
    have h2 : Iic c ∩ Ioo (0 : ℝ) 1 = Ioo 0 1 := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨by linarith [h.2], h⟩
    rw [h1, h2, measure_univ, Real.volume_Ioo]; simp
  obtain ⟨a, -, ha⟩ := surjOn_Phi ⟨hc0, hc1⟩
  have h1 : Phi ⁻¹' Iic c = Iic a := by
    ext x; simp only [mem_preimage, mem_Iic, ← ha]
    exact Phi_strictMono.le_iff_le
  have h2 : Iic c ∩ Ioo (0 : ℝ) 1 = Ioc 0 c := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
    constructor
    · exact fun h => ⟨h.2.1, h.1⟩
    · exact fun h => ⟨h.2, h.1, by linarith [h.2]⟩
  rw [h1, h2, Real.volume_Ioc, sub_zero, ← ha]
  unfold Phi
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The coordinatewise distribution function `G(x) = (Φ(x₁), …, Φ(xₙ))`. -/
def Gmap (n : ℕ) (x : EE n) : EE n := WithLp.toLp 2 fun i => Phi (x i)

theorem continuous_Gmap (n : ℕ) : Continuous (Gmap n) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    continuous_Phi.comp ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)))

theorem Gmap_mem_openCube {n : ℕ} (x : EE n) : Gmap n x ∈ openCube n :=
  fun i => Phi_mem_Ioo (x i)

theorem dist_Gmap_le {n : ℕ} (x y : EE n) :
    dist (Gmap n x) (Gmap n y) ≤ dist x y / √(2 * Real.pi) := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  have hs : 0 < √(2 * Real.pi) := by positivity
  rw [le_div_iff₀ hs, ← Real.sqrt_mul_self hs.le, ← Real.sqrt_mul
    (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := dist_Phi_le (x i) (y i)
  rw [le_div_iff₀ hs] at h
  simp only [Gmap]
  calc dist (Phi (x i)) (Phi (y i)) ^ 2 * (√(2 * Real.pi) * √(2 * Real.pi))
      = (dist (Phi (x i)) (Phi (y i)) * √(2 * Real.pi)) ^ 2 := by ring
    _ ≤ dist (x i) (y i) ^ 2 := by
        gcongr

theorem map_gaussMeasure_Gmap (n : ℕ) :
    (gaussMeasure n).map (Gmap n) = volume.restrict (openCube n) := by
  have hG : Gmap n = WithLp.toLp 2 ∘ (fun y : Fin n → ℝ => fun i => Phi (y i)) ∘ WithLp.ofLp :=
    rfl
  have hmPhi : Measurable (fun y : Fin n → ℝ => fun i => Phi (y i)) :=
    measurable_pi_lambda _ fun i => continuous_Phi.measurable.comp (measurable_pi_apply i)
  have hto : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EE n) := (PiLp.continuous_toLp 2 _).measurable
  have hof : Measurable (WithLp.ofLp : EE n → (Fin n → ℝ)) := (PiLp.continuous_ofLp 2 _).measurable
  rw [hG, ← Measure.map_map hto (hmPhi.comp hof), ← Measure.map_map hmPhi hof,
    map_ofLp_gaussMeasure, Measure.pi_map_pi (fun i => continuous_Phi.measurable.aemeasurable)]
  simp only [map_gaussianReal_Phi]
  rw [← Measure.restrict_pi_pi, ← volume_pi]
  have hcube : openCube n = WithLp.ofLp ⁻¹' (Set.univ.pi fun _ => Ioo (0 : ℝ) 1) := by
    ext x; simp [openCube]
  rw [hcube]
  conv_rhs => rw [← (PiLp.volume_preserving_toLp (Fin n)).map_eq]
  rw [Measure.restrict_map hto (hof (MeasurableSet.univ_pi fun _ => measurableSet_Ioo))]
  rfl

/-- Small Gaussian balls: `γ_ℓ(√(2π) ε B) ≥ e^{-π ε²} Vol_ℓ(εB)`. -/
theorem gaussMeasure_closedBall_ge {ℓ : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (Real.exp (-Real.pi * ε ^ 2)) * volume (closedBall (0 : EE ℓ) ε) ≤
      gaussMeasure ℓ (closedBall 0 (√(2 * Real.pi) * ε)) := by
  set R := √(2 * Real.pi) * ε
  have hR : 0 ≤ R := by positivity
  have hcont : Measurable fun x : EE ℓ => ENNReal.ofReal (gaussDens ℓ x) :=
    ENNReal.measurable_ofReal.comp (continuous_gaussDens ℓ).measurable
  rw [gaussMeasure, withDensity_apply _ measurableSet_closedBall]
  calc ENNReal.ofReal (Real.exp (-Real.pi * ε ^ 2)) * volume (closedBall (0 : EE ℓ) ε)
      = ∫⁻ _x in closedBall (0 : EE ℓ) R,
          ENNReal.ofReal ((2 * Real.pi) ^ (-(ℓ : ℝ) / 2) * Real.exp (-R ^ 2 / 2)) := by
        rw [setLIntegral_const, Measure.addHaar_closedBall _ _ hR,
          Measure.addHaar_closedBall _ _ hε.le, finrank_euclideanSpace_fin, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have hsq : √(2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
        have h1 : R ^ ℓ = (2 * Real.pi) ^ ((ℓ : ℝ) / 2) * ε ^ ℓ := by
          rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          ring_nf
        rw [h1]
        have h2 : -R ^ 2 / 2 = -Real.pi * ε ^ 2 := by
          simp only [R]; rw [mul_pow, hsq]; ring
        rw [h2]
        have h3 : (2 * Real.pi) ^ (-(ℓ : ℝ) / 2) * (2 * Real.pi) ^ ((ℓ : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add (by positivity), show -(ℓ : ℝ) / 2 + ℓ / 2 = 0 by ring,
            Real.rpow_zero]
        calc Real.exp (-Real.pi * ε ^ 2) * ε ^ ℓ
            = ((2 * Real.pi) ^ (-(ℓ : ℝ) / 2) * (2 * Real.pi) ^ ((ℓ : ℝ) / 2)) *
                (Real.exp (-Real.pi * ε ^ 2) * ε ^ ℓ) := by rw [h3, one_mul]
          _ = _ := by ring
    _ ≤ ∫⁻ x in closedBall (0 : EE ℓ) R, ENNReal.ofReal (gaussDens ℓ x) := by
        refine setLIntegral_mono hcont fun x hx => ENNReal.ofReal_le_ofReal ?_
        simp only [gaussDens]
        gcongr
        have : ‖x‖ ≤ R := by simpa using hx
        have := pow_le_pow_left₀ (norm_nonneg x) this 2
        linarith

/-- **Waist of the cube from the Gaussian waist** (Klartag's transportation trick). -/
theorem cube_waist_of_gaussian {n ℓ : ℕ}
    (H : ∀ g : EE n → EE ℓ, Continuous g → ∃ t : EE ℓ, ∀ r : ℝ, 0 < r →
      gaussMeasure ℓ (closedBall 0 r) ≤ gaussMeasure n (g ⁻¹' {t} + closedBall 0 r))
    (f : openCube n → EE ℓ) (hf : Continuous f) :
    ∃ t : EE ℓ, 1 ≤ lowerMinkowski ℓ (Subtype.val '' (f ⁻¹' {t})) := by
  set Gc : EE n → openCube n := fun x => ⟨Gmap n x, Gmap_mem_openCube x⟩
  have hGc : Continuous Gc := (continuous_Gmap n).subtype_mk _
  obtain ⟨t, ht⟩ := H (f ∘ Gc) (hf.comp hGc)
  refine ⟨t, ?_⟩
  set F := Subtype.val '' (f ⁻¹' {t})
  have hs : 0 < √(2 * Real.pi) := by positivity
  have key : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal (Real.exp (-Real.pi * ε ^ 2)) ≤
        volume (F + closedBall (0 : EE n) ε) / volume (closedBall (0 : EE ℓ) ε) := by
    intro ε hε
    have hsub : (f ∘ Gc) ⁻¹' {t} + closedBall (0 : EE n) (√(2 * Real.pi) * ε) ⊆
        Gmap n ⁻¹' (F + closedBall (0 : EE n) ε) := by
      rintro _ ⟨x, hx, b, hb, rfl⟩
      refine ⟨Gmap n x, ⟨Gc x, hx, rfl⟩, Gmap n (x + b) - Gmap n x, ?_, add_sub_cancel _ _⟩
      rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
      calc dist (Gmap n (x + b)) (Gmap n x) ≤ dist (x + b) x / √(2 * Real.pi) := dist_Gmap_le _ _
        _ ≤ √(2 * Real.pi) * ε / √(2 * Real.pi) := by
            gcongr
            rw [dist_eq_norm, add_sub_cancel_left]
            simpa using hb
        _ = ε := by field_simp
    have h1 := ht (√(2 * Real.pi) * ε) (by positivity)
    have h2 : gaussMeasure n ((f ∘ Gc) ⁻¹' {t} + closedBall 0 (√(2 * Real.pi) * ε)) ≤
        volume (F + closedBall (0 : EE n) ε) :=
      calc _ ≤ gaussMeasure n (Gmap n ⁻¹' (F + closedBall (0 : EE n) ε)) := measure_mono hsub
        _ ≤ (gaussMeasure n).map (Gmap n) (F + closedBall (0 : EE n) ε) :=
            Measure.le_map_apply (continuous_Gmap n).aemeasurable _
        _ = volume.restrict (openCube n) (F + closedBall (0 : EE n) ε) := by
            rw [map_gaussMeasure_Gmap]
        _ ≤ volume (F + closedBall (0 : EE n) ε) := Measure.restrict_le_self _
    have hB0 : volume (closedBall (0 : EE ℓ) ε) ≠ 0 :=
      (measure_closedBall_pos volume 0 hε).ne'
    rw [ENNReal.le_div_iff_mul_le (Or.inl hB0) (Or.inl measure_closedBall_lt_top.ne)]
    exact (gaussMeasure_closedBall_ge hε).trans (h1.trans h2)
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp (-Real.pi * ε ^ 2))) (𝓝[>] 0)
      (𝓝 1) := by
    have : Continuous fun ε : ℝ => ENNReal.ofReal (Real.exp (-Real.pi * ε ^ 2)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have h := this.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero,
      ENNReal.ofReal_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  unfold lowerMinkowski
  rw [← hlim.liminf_eq]
  exact Filter.liminf_le_liminf (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

end Klartag

end
