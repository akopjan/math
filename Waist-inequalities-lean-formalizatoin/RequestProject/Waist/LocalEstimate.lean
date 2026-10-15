module

public import RequestProject.Waist.IntegralEstimate
public import RequestProject.Waist.Sphere

/-!
# The `k`-dimensional local estimate for homogeneous concave densities

This is the exact (model) form of the local estimate of the analytic step of the waist
argument.  Let `C ⊆ ℝ^{k+1}` be a closed convex cone and `ψ` a nonnegative, `1`-homogeneous,
concave function on `C`; let `c` be a unit vector at which `ψ` attains its maximum over the unit
vectors of `C`.  Then, for every `r ≥ 0`, the measure with density `ψ^m` on the cone `C`
(truncated by the unit ball) gives to the angular cap of radius `r` around `c` at least the
fraction

`R(r) = ∫₀^{min r (π/2)} cos^m t sin^{k-1} t dt / ∫₀^{π/2} cos^m t sin^{k-1} t dt`

of its total mass (`local_estimate_cone`).  For `m = n - k` this fraction is exactly
`vol(𝕊^{n-k} + r) / vol(𝕊ⁿ)` (`sphereMeasure_tube_equator` in `WaistProfile.lean`).

The proof: polar coordinates around `c` (`lintegral_polar_head`) reduce the statement to the
one-dimensional lemma `imp` on every half great circle issuing from `c` (`dir_estimate`).
-/

@[expose] public section

noncomputable section

namespace Waist

open MeasureTheory Metric Set Filter Topology Real
open scoped RealInnerProductSpace ENNReal

/-- The model fraction `R(r) = ∫₀^{min r (π/2)} cos^m sin^{k-1} / ∫₀^{π/2} cos^m sin^{k-1}`. -/
def capFraction (m : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..min r (π / 2), Real.cos t ^ m * Real.sin t ^ ((k : ℝ) - 1)) /
    (∫ t in (0 : ℝ)..π / 2, Real.cos t ^ m * Real.sin t ^ ((k : ℝ) - 1))

/-- The first basis vector of `ℝ^{k+1}`. -/
def eHead (k : ℕ) : E k := EuclideanSpace.single 0 1

/-- The embedding of `ℝ^k` into `ℝ^{k+1}` as the last `k` coordinates. -/
def embTail (k : ℕ) (y : EuclideanSpace ℝ (Fin k)) : E k :=
  WithLp.toLp 2 (Fin.cons 0 (WithLp.ofLp y))

/-- The point at angle `t` from `eHead k` in the direction `v`. -/
def polarPt {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) (t : ℝ) : E k :=
  Real.cos t • eHead k + Real.sin t • embTail k v

theorem cone_comb {k : ℕ} {C : Set (E k)} (hCconv : Convex ℝ C)
    (hCcone : ∀ x ∈ C, ∀ s : ℝ, 0 < s → s • x ∈ C) {x y : E k} (hx : x ∈ C) (hy : y ∈ C)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : a • x + b • y ∈ C := by
  have hab : 0 < a + b := by linarith
  have h := hCconv hx hy (div_nonneg ha hab.le) (div_nonneg hb.le hab.le)
    (by field_simp)
  have := hCcone _ h (a + b) hab
  convert this using 1
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hab.ne', mul_div_cancel₀ _ hab.ne']

theorem norm_cos_smul_add_sin_smul {k : ℕ} {c v : E k} (hc : ‖c‖ = 1) (hv : ‖v‖ = 1)
    (hcv : ⟪c, v⟫ = 0) (t : ℝ) : ‖Real.cos t • c + Real.sin t • v‖ = 1 := by
  have h : ‖Real.cos t • c + Real.sin t • v‖ ^ 2 = 1 := by
    rw [@norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hcv, hc, hv]
    simp only [Real.norm_eq_abs, mul_one, mul_zero, add_zero, sq_abs, conj_trivial]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have h0 : 0 ≤ ‖Real.cos t • c + Real.sin t • v‖ := norm_nonneg _
  nlinarith

/-- Points of the half great circle between `c` and a point of `C` lie in `C`. -/
theorem cos_smul_add_sin_smul_mem {k : ℕ} {C : Set (E k)} (hCconv : Convex ℝ C)
    (hCcone : ∀ x ∈ C, ∀ s : ℝ, 0 < s → s • x ∈ C) {c v : E k} (hcC : c ∈ C) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (htπ : t < π) (ht : Real.cos t • c + Real.sin t • v ∈ C) :
    Real.cos s • c + Real.sin s • v ∈ C := by
  rcases hs.eq_or_lt with rfl | hs'
  · simpa using hcC
  rcases hst.eq_or_lt with rfl | hst'
  · exact ht
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi (by linarith) htπ
  have hsin1 : 0 ≤ Real.sin (t - s) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith)
  have hsin2 : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs' (by linarith)
  have key : Real.cos s • c + Real.sin s • v =
      (Real.sin (t - s) / Real.sin t) • c +
        (Real.sin s / Real.sin t) • (Real.cos t • c + Real.sin t • v) := by
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, Real.sin_sub]
    congr 2
    · field_simp; ring
    · field_simp
  rw [key]
  exact cone_comb hCconv hCcone hcC ht (div_nonneg hsin1 hsin.le) (div_pos hsin2 hsin)

@[simp] theorem norm_eHead (k : ℕ) : ‖eHead k‖ = 1 := by
  simp [eHead]

theorem embTail_apply_zero {k : ℕ} (y : EuclideanSpace ℝ (Fin k)) : embTail k y 0 = 0 := rfl

theorem embTail_apply_succ {k : ℕ} (y : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    embTail k y i.succ = y i := rfl

@[simp] theorem norm_embTail {k : ℕ} (y : EuclideanSpace ℝ (Fin k)) : ‖embTail k y‖ = ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
  simp [embTail]

theorem inner_eHead_embTail {k : ℕ} (y : EuclideanSpace ℝ (Fin k)) :
    ⟪eHead k, embTail k y⟫ = 0 := by
  simp [eHead, EuclideanSpace.inner_single_left, embTail]

theorem norm_polarPt {k : ℕ} {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1) (t : ℝ) :
    ‖polarPt v t‖ = 1 :=
  norm_cos_smul_add_sin_smul (norm_eHead k) (by rw [norm_embTail, hv]) (inner_eHead_embTail v) t

theorem angle_polarPt {k : ℕ} {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1) {t : ℝ}
    (ht0 : 0 ≤ t) (htπ : t ≤ π) : InnerProductGeometry.angle (polarPt v t) (eHead k) = t := by
  rw [InnerProductGeometry.angle, norm_polarPt hv, norm_eHead, polarPt, inner_add_left,
    inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, norm_eHead,
    real_inner_comm, inner_eHead_embTail]
  simp [Real.arccos_cos ht0 htπ]

theorem continuous_embTail (k : ℕ) : Continuous (embTail k) := by
  unfold embTail
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using continuous_const
  · simpa using (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)

theorem embTail_smul {k : ℕ} (a : ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    embTail k (a • y) = a • embTail k y := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [embTail]

/-- Splitting `ℝ^{k+1} = ℝ × ℝ^k` preserves Lebesgue measure. -/
theorem measurePreserving_splitHead (k : ℕ) :
    MeasurePreserving (fun p : ℝ × EuclideanSpace ℝ (Fin k) => p.1 • eHead k + embTail k p.2)
      (volume.prod volume) volume := by
  have h1 : MeasurePreserving (Prod.map id (WithLp.ofLp (p := 2) (V := Fin k → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin k))))
      ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp _)
  have h2 := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => (volume : Measure ℝ)) 0).symm
  have h3 := PiLp.volume_preserving_toLp (Fin (k+1))
  convert h3.comp (h2.comp h1) using 1
  funext p
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [eHead, embTail]
  · simp [eHead, embTail]


theorem lintegral_euclid_polar {k : ℕ} (hk : 0 < k) (h : EuclideanSpace ℝ (Fin k) → ℝ≥0∞)
    (hh : Measurable h) :
    ∫⁻ y, h y = ∫⁻ v : sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      (∫⁻ ρ in Ioi (0 : ℝ), h (ρ • (v : EuclideanSpace ℝ (Fin k))) * ENNReal.ofReal (ρ ^ (k - 1)))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere) := by
  haveI : Nontrivial (EuclideanSpace ℝ (Fin k)) := by
    haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    infer_instance
  have hmp := (volume : Measure (EuclideanSpace ℝ (Fin k))).measurePreserving_homeomorphUnitSphereProd
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  rw [hdim] at hmp
  -- remove the origin
  have h0 : ∫⁻ y, h y = ∫⁻ y in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin k))), h y := by
    rw [← setLIntegral_univ]
    refine setLIntegral_congr ?_
    exact (ae_eq_univ.2 (by simp)).symm
  rw [h0, ← lintegral_subtype_comap (measurableSet_singleton _).compl]
  have hG : Measurable fun p : sphere (0 : EuclideanSpace ℝ (Fin k)) 1 × Ioi (0 : ℝ) =>
      h ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin k))) := by
    refine hh.comp ?_
    fun_prop
  have := hmp.lintegral_comp hG
  have hinv : ∀ a : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin k))),
      ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin k)) a).2 : ℝ) •
        ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin k)) a).1 : EuclideanSpace ℝ (Fin k)) =
      (a : EuclideanSpace ℝ (Fin k)) := by
    intro a
    rw [← homeomorphUnitSphereProd_symm_apply_coe, Homeomorph.symm_apply_apply]
  simp only [hinv] at this
  rw [this, lintegral_prod _ hG.aemeasurable]
  refine lintegral_congr fun v => ?_
  dsimp only
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
    (g := fun y : Ioi (0 : ℝ) => h ((y : ℝ) • (v : EuclideanSpace ℝ (Fin k))))
    (hh.comp (by fun_prop))]
  rw [← lintegral_subtype_comap measurableSet_Ioi
    (fun ρ : ℝ => h (ρ • (v : EuclideanSpace ℝ (Fin k))) * ENNReal.ofReal (ρ ^ (k - 1)))]
  refine lintegral_congr fun ρ => ?_
  simp [mul_comm]


theorem lintegral_halfplane_polar (n : ℕ) (H : ℝ × ℝ → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ a : ℝ, ∫⁻ ρ in Ioi (0 : ℝ), H (a, ρ) * ENNReal.ofReal (ρ ^ n) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioo 0 π,
        H (s * Real.cos t, s * Real.sin t) * ENNReal.ofReal (s ^ (n + 1) * Real.sin t ^ n) := by
  set F : ℝ × ℝ → ℝ≥0∞ :=
    indicator {p : ℝ × ℝ | 0 < p.2} (fun p => H p * ENNReal.ofReal (p.2 ^ n)) with hF_def
  have hmeasS : MeasurableSet {p : ℝ × ℝ | 0 < p.2} := measurableSet_lt measurable_const measurable_snd
  have hFm : Measurable F := (hH.mul (by fun_prop)).indicator hmeasS
  have h1 : ∀ a : ℝ, ∫⁻ ρ in Ioi (0 : ℝ), H (a, ρ) * ENNReal.ofReal (ρ ^ n) =
      ∫⁻ ρ, F (a, ρ) := by
    intro a
    rw [← lintegral_indicator measurableSet_Ioi]
    rfl
  simp_rw [h1]
  rw [← lintegral_prod _ hFm.aemeasurable, ← Measure.volume_eq_prod,
    ← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod ℝ ℝ,
    ← Measure.prod_restrict, lintegral_prod _ (by
      refine (Measurable.aemeasurable ?_)
      exact (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1).smul
        (hFm.comp (by
        have : (⇑polarCoord.symm) = fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2) :=
          funext polarCoord_symm_apply
        rw [this]; fun_prop)))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : (0 : ℝ) < s := hs
  set G : ℝ → ℝ≥0∞ := fun t =>
    H (s * Real.cos t, s * Real.sin t) * ENNReal.ofReal (s ^ (n + 1) * Real.sin t ^ n) with hG_def
  have hpt : EqOn (fun y => ENNReal.ofReal (s, y).1 • F (polarCoord.symm (s, y)))
      (indicator (Ioo 0 π) G) (Ioo (-π) π) := by
    intro t ht
    simp only [polarCoord_symm_apply, smul_eq_mul, hF_def]
    by_cases h : t ∈ Ioo 0 π
    · have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi h.1 h.2
      have hpos : 0 < s * Real.sin t := mul_pos hs' hsin
      rw [indicator_of_mem (show (s * Real.cos t, s * Real.sin t) ∈ {p : ℝ × ℝ | 0 < p.2} from hpos),
        indicator_of_mem h]
      simp only [hG_def]
      rw [mul_left_comm, ← ENNReal.ofReal_mul hs'.le]
      congr 2
      ring
    · have hsin : Real.sin t ≤ 0 := by
        simp only [mem_Ioo, not_and_or, not_lt] at h
        rcases h with h | h
        · exact Real.sin_nonpos_of_nonpos_of_neg_pi_le h ht.1.le
        · exact absurd ht.2 (not_lt.2 h)
      have hnp : ¬ (0 < s * Real.sin t) := not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hs'.le hsin)
      rw [indicator_of_notMem (show (s * Real.cos t, s * Real.sin t) ∉ {p : ℝ × ℝ | 0 < p.2} from hnp),
        indicator_of_notMem h]
      simp
  rw [setLIntegral_congr_fun measurableSet_Ioo hpt, setLIntegral_indicator measurableSet_Ioo]
  congr 1
  rw [inter_eq_left.2 (Ioo_subset_Ioo_left (by linarith [Real.pi_pos]))]

/-- **Polar coordinates around `eHead k`.** -/
theorem lintegral_polar_head {k : ℕ} (hk : 0 < k) (g : E k → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, g x = ∫⁻ v : sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      (∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioo 0 π,
        g (s • polarPt (v : EuclideanSpace ℝ (Fin k)) t) *
          ENNReal.ofReal (s ^ k * Real.sin t ^ (k - 1)))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere) := by
  have hΦ := measurePreserving_splitHead k
  have hG : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin k) => g (p.1 • eHead k + embTail k p.2) :=
    hg.comp hΦ.measurable
  rw [← hΦ.lintegral_comp hg]
  rw [lintegral_prod_symm _ hG.aemeasurable]
  have hH : Measurable fun y : EuclideanSpace ℝ (Fin k) => ∫⁻ a : ℝ, g (a • eHead k + embTail k y) :=
    hG.lintegral_prod_left'
  rw [lintegral_euclid_polar hk _ hH]
  refine lintegral_congr fun v => ?_
  have hX : Measurable fun p : ℝ × ℝ =>
      g (p.1 • eHead k + embTail k (p.2 • (v : EuclideanSpace ℝ (Fin k)))) :=
    hg.comp (((continuous_fst.smul continuous_const).add ((continuous_embTail k).comp
      (continuous_snd.smul continuous_const)))).measurable
  have h1 : ∫⁻ ρ in Ioi (0 : ℝ),
      (∫⁻ a : ℝ, g (a • eHead k + embTail k (ρ • (v : EuclideanSpace ℝ (Fin k))))) *
        ENNReal.ofReal (ρ ^ (k - 1)) =
      ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ a : ℝ,
        g (a • eHead k + embTail k (ρ • (v : EuclideanSpace ℝ (Fin k)))) *
          ENNReal.ofReal (ρ ^ (k - 1)) := by
    refine lintegral_congr fun ρ => ?_
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  rw [h1, lintegral_lintegral_swap (by
    refine Measurable.aemeasurable ?_
    exact (hX.comp measurable_swap).mul (by fun_prop))]
  rw [lintegral_halfplane_polar (k - 1) _ hX]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  simp only [hk1, polarPt, smul_add, smul_smul, embTail_smul]


/-- **The estimate along one half great circle** issuing from the maximum point `c`. -/
theorem dir_estimate {k : ℕ} (hk : 0 < k) {m : ℝ} (hm : 0 < m) {C : Set (E k)}
    (hCconv : Convex ℝ C) (hCcl : IsClosed C) (hCcone : ∀ x ∈ C, ∀ s : ℝ, 0 < s → s • x ∈ C)
    {ψ : E k → ℝ} (hψm : Measurable ψ) (hψconc : ConcaveOn ℝ C ψ)
    (hψhom : ∀ x ∈ C, ∀ s : ℝ, 0 < s → ψ (s • x) = s * ψ x) (hψ0 : ∀ x ∈ C, 0 ≤ ψ x)
    {c v : E k} (hc : ‖c‖ = 1) (hv : ‖v‖ = 1) (hcv : ⟪c, v⟫ = 0) (hcC : c ∈ C) (hψc : 0 < ψ c)
    (hmax : ∀ x ∈ C, ‖x‖ = 1 → ψ x ≤ ψ c) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal (capFraction m k r) * ∫⁻ t in Ioo 0 π,
        indicator {t | Real.cos t • c + Real.sin t • v ∈ C}
          (fun t => ENNReal.ofReal (ψ (Real.cos t • c + Real.sin t • v) ^ m *
            Real.sin t ^ (k - 1))) t ≤
      ∫⁻ t in Ioo 0 π,
        indicator {t | Real.cos t • c + Real.sin t • v ∈ C ∧ t ≤ r}
          (fun t => ENNReal.ofReal (ψ (Real.cos t • c + Real.sin t • v) ^ m *
            Real.sin t ^ (k - 1))) t := by
  set u : ℝ → E k := fun t => Real.cos t • c + Real.sin t • v with hu_def
  have hu_cont : Continuous u := by
    simp only [hu_def]; fun_prop
  have hu0 : u 0 = c := by simp [hu_def]
  set f : ℝ → ℝ := fun t => ψ (u t) ^ m with hf_def
  have hf0 : 0 < f 0 := by
    simp only [hf_def, hu0]; exact Real.rpow_pos_of_pos hψc _
  have hfmax : ∀ t, u t ∈ C → f t ≤ f 0 := by
    intro t ht
    simp only [hf_def, hu0]
    exact Real.rpow_le_rpow (hψ0 _ ht)
      (hmax _ ht (norm_cos_smul_add_sin_smul hc hv hcv t)) hm.le
  have hfm : Measurable f := (hψm.comp hu_cont.measurable).pow_const _
  -- `sin^m`-concavity along the half circle
  let Lm : ℝ × ℝ →ₗ[ℝ] E k :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight c + (LinearMap.snd ℝ ℝ ℝ).smulRight v
  have hLm : ∀ p : ℝ × ℝ, Lm p = p.1 • c + p.2 • v := fun p => rfl
  have hsc : ∀ τ, 0 ≤ τ → τ < π → u τ ∈ C → SinPowConcaveOn m (Icc 0 τ) f := by
    intro τ hτ0 hτπ hτ
    have hmem : ∀ t ∈ Icc 0 τ, u t ∈ C := fun t ht =>
      cos_smul_add_sin_smul_mem hCconv hCcone hcC ht.1 ht.2 hτπ hτ
    refine ⟨fun t ht => Real.rpow_nonneg (hψ0 _ (hmem t ht)) _,
      Lm ⁻¹' C, ψ ∘ Lm, hCconv.linear_preimage Lm, ?_, hψconc.comp_linearMap Lm, ?_⟩
    · intro p hp s hs
      refine ⟨?_, ?_⟩
      · show Lm (s • p) ∈ C
        rw [map_smul]; exact hCcone _ hp s hs
      · show ψ (Lm (s • p)) = s * ψ (Lm p)
        rw [map_smul]; exact hψhom _ hp s hs
    · intro t ht
      have h1 : Lm (circ t) = u t := by simp [hLm, circ, hu_def]
      refine ⟨by show Lm (circ t) ∈ C; rw [h1]; exact hmem t ht, ?_⟩
      show ψ (Lm (circ t)) = (ψ (u t) ^ m) ^ (1 / m)
      rw [h1, one_div, Real.rpow_rpow_inv (hψ0 _ (hmem t ht)) hm.ne']
  have hint : ∀ τ, 0 ≤ τ → τ < π → u τ ∈ C → IntervalIntegrable f volume 0 τ := by
    intro τ hτ0 hτπ hτ
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ0]
    refine Measure.integrableOn_of_bounded (M := f 0) (by simp) hfm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hmt : u t ∈ C := cos_smul_add_sin_smul_mem hCconv hCcone hcC ht.1.le ht.2 hτπ hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hψ0 _ hmt) _)]
    exact hfmax t hmt
  have hle : ∀ τ, 0 ≤ τ → τ < π → u τ ∈ C → τ ≤ π / 2 := by
    intro τ hτ0 hτπ hτ
    exact SinPowConcaveOn.le_pi_div_two hm (hsc τ hτ0 hτπ hτ)
      ⟨0, ⟨le_rfl, hτ0⟩, hf0.ne'⟩ (fun t ht => hfmax t
        (cos_smul_add_sin_smul_mem hCconv hCcone hcC ht.1 ht.2 hτπ hτ))
  -- the support of the half circle in `C` is `[0, T]`
  set S : Set ℝ := {t | t ∈ Icc 0 (π / 2) ∧ u t ∈ C} with hS_def
  have hS_closed : IsClosed S := isClosed_Icc.inter (hCcl.preimage hu_cont)
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, by positivity⟩, by rw [hu0]; exact hcC⟩
  have hS_bdd : BddAbove S := ⟨π / 2, fun t ht => ht.1.2⟩
  set T := sSup S with hT_def
  have hTS : T ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hT0 : 0 ≤ T := hTS.1.1
  have hTπ : T ≤ π / 2 := hTS.1.2
  have hkey : ∀ t ∈ Ioo 0 π, u t ∈ C ↔ t ≤ T := by
    intro t ht
    constructor
    · intro hut
      have := hle t ht.1.le ht.2 hut
      exact le_csSup hS_bdd ⟨⟨ht.1.le, this⟩, hut⟩
    · intro htT
      exact cos_smul_add_sin_smul_mem hCconv hCcone hcC ht.1.le htT (by linarith [Real.pi_pos])
        hTS.2
  have hmeasA : MeasurableSet {t | u t ∈ C} := hCcl.measurableSet.preimage hu_cont.measurable
  have hmeasB : MeasurableSet {t | u t ∈ C ∧ t ≤ r} :=
    hmeasA.inter measurableSet_Iic
  have hsetA : {t | u t ∈ C} ∩ Ioo 0 π = Ioc 0 T := by
    ext t
    simp only [mem_inter_iff, mem_setOf_eq, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2.1, (hkey t h2).1 h1⟩
    · rintro ⟨h1, h2⟩
      have h3 : t < π := by linarith [Real.pi_pos]
      exact ⟨(hkey t ⟨h1, h3⟩).2 h2, h1, h3⟩
  have hsetB : {t | u t ∈ C ∧ t ≤ r} ∩ Ioo 0 π = Ioc 0 (min r T) := by
    ext t
    simp only [mem_inter_iff, mem_setOf_eq, mem_Ioo, mem_Ioc, le_min_iff]
    constructor
    · rintro ⟨⟨h1, h4⟩, h2⟩; exact ⟨h2.1, h4, (hkey t h2).1 h1⟩
    · rintro ⟨h1, h4, h2⟩
      have h3 : t < π := by linarith [Real.pi_pos]
      exact ⟨⟨(hkey t ⟨h1, h3⟩).2 h2, h4⟩, h1, h3⟩
  rw [setLIntegral_indicator hmeasA, setLIntegral_indicator hmeasB, hsetA, hsetB]
  -- conversion of the lintegrals into interval integrals
  set α : ℝ := (k : ℝ) - 1 with hα_def
  have hα : 0 ≤ α := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hpow : ∀ t, Real.sin t ^ (k - 1) = Real.sin t ^ α := by
    intro t
    rw [hα_def, ← Real.rpow_natCast]
    congr 1
    rw [Nat.cast_sub (by omega)]
    simp
  have hconv : ∀ a, 0 ≤ a → a ≤ T →
      ∫⁻ t in Ioc 0 a, ENNReal.ofReal (ψ (u t) ^ m * Real.sin t ^ (k - 1)) =
        ENNReal.ofReal (∫ t in (0 : ℝ)..a, f t * Real.sin t ^ α) := by
    intro a ha haT
    rw [intervalIntegral.integral_of_le ha, ofReal_integral_eq_lintegral_ofReal]
    · simp only [hf_def, hpow]
    · have := (hint T hT0 (by linarith [Real.pi_pos]) hTS.2).mul_continuousOn
        (continuous_sin_rpow hα).continuousOn
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT0] at this
      exact this.mono_set (Ioc_subset_Ioc le_rfl haT)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hmt : u t ∈ C := cos_smul_add_sin_smul_mem hCconv hCcone hcC ht.1.le
        (ht.2.trans haT) (by linarith [Real.pi_pos]) hTS.2
      exact mul_nonneg (Real.rpow_nonneg (hψ0 _ hmt) _)
        (Real.rpow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le
          (by linarith [Real.pi_pos, ht.2])) _)
  rw [hconv T hT0 le_rfl, hconv (min r T) (le_min hr hT0) (min_le_right _ _)]
  -- the one-dimensional lemma
  rcases hT0.eq_or_lt with hT | hT
  · rw [← hT]; simp
  rcases hr.eq_or_lt with hr0 | hr0
  · have : min (0 : ℝ) (π / 2) = 0 := min_eq_left (by positivity)
    simp [capFraction, ← hr0, this]
  set ε := min r (π / 2) with hε_def
  have hε0 : 0 < ε := lt_min hr0 (by positivity)
  have hεπ : ε ≤ π / 2 := min_le_right _ _
  obtain ⟨-, himp⟩ := SinPowConcaveOn.imp hm (hsc T hT0 (by linarith [Real.pi_pos]) hTS.2) hT
    ⟨0, ⟨le_rfl, hT0⟩, hf0.ne'⟩
    (fun t ht => hfmax t (cos_smul_add_sin_smul_mem hCconv hCcone hcC ht.1 ht.2
      (by linarith [Real.pi_pos]) hTS.2))
    (hint T hT0 (by linarith [Real.pi_pos]) hTS.2)
  have h1 := himp α ε hα hε0 hεπ
  have hmin : min ε T = min r T := by
    rw [hε_def, min_assoc, min_eq_right hTπ]
  rw [hmin] at h1
  set R := capFraction m k r with hR_def
  have hR : R = (∫ t in (0 : ℝ)..ε, Real.cos t ^ m * Real.sin t ^ α) /
      (∫ t in (0 : ℝ)..π / 2, Real.cos t ^ m * Real.sin t ^ α) := rfl
  rw [← hR] at h1
  set num := ∫ t in (0 : ℝ)..min r T, f t * Real.sin t ^ α with hnum_def
  set den := ∫ t in (0 : ℝ)..T, f t * Real.sin t ^ α with hden_def
  have hden : 0 ≤ den := by
    rw [hden_def, intervalIntegral.integral_of_le hT0]
    refine setIntegral_nonneg measurableSet_Ioc fun t ht => ?_
    have hmt : u t ∈ C := cos_smul_add_sin_smul_mem hCconv hCcone hcC ht.1.le ht.2
      (by linarith [Real.pi_pos]) hTS.2
    exact mul_nonneg (Real.rpow_nonneg (hψ0 _ hmt) _)
      (Real.rpow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le
        (by linarith [Real.pi_pos, ht.2])) _)
  have hnum : 0 ≤ num := by
    rw [hnum_def, intervalIntegral.integral_of_le (le_min hr hT0)]
    refine setIntegral_nonneg measurableSet_Ioc fun t ht => ?_
    have hmt : u t ∈ C := cos_smul_add_sin_smul_mem hCconv hCcone hcC ht.1.le
      (ht.2.trans (min_le_right _ _)) (by linarith [Real.pi_pos]) hTS.2
    exact mul_nonneg (Real.rpow_nonneg (hψ0 _ hmt) _)
      (Real.rpow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le
        (by linarith [Real.pi_pos, ht.2, min_le_right r T])) _)
  by_cases hR0 : 0 ≤ R
  · rw [← ENNReal.ofReal_mul hR0]
    apply ENNReal.ofReal_le_ofReal
    rcases hden.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact hnum
    · exact (le_div_iff₀ h0).1 h1
  · rw [ENNReal.ofReal_of_nonpos (not_le.1 hR0).le, zero_mul]
    exact zero_le _

/-- **The `k`-dimensional local estimate** (model case `c = eHead k`). -/
theorem local_estimate_cone_head {k : ℕ} (hk : 0 < k) {m : ℝ} (hm : 0 < m) {C : Set (E k)}
    (hCconv : Convex ℝ C) (hCcl : IsClosed C) (hCcone : ∀ x ∈ C, ∀ s : ℝ, 0 < s → s • x ∈ C)
    {ψ : E k → ℝ} (hψm : Measurable ψ) (hψconc : ConcaveOn ℝ C ψ)
    (hψhom : ∀ x ∈ C, ∀ s : ℝ, 0 < s → ψ (s • x) = s * ψ x) (hψ0 : ∀ x ∈ C, 0 ≤ ψ x)
    (hcC : eHead k ∈ C) (hψc : 0 < ψ (eHead k))
    (hmax : ∀ x ∈ C, ‖x‖ = 1 → ψ x ≤ ψ (eHead k)) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal (capFraction m k r) * ∫⁻ x in ball 0 1 ∩ C, ENNReal.ofReal (ψ x ^ m) ≤
      ∫⁻ x in ball 0 1 ∩ C ∩ {x | InnerProductGeometry.angle x (eHead k) ≤ r},
        ENNReal.ofReal (ψ x ^ m) := by
  set F : E k → ℝ≥0∞ := fun x => ENNReal.ofReal (ψ x ^ m) with hF_def
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp (hψm.pow_const _)
  have hang : Measurable fun x : E k => InnerProductGeometry.angle x (eHead k) := by
    unfold InnerProductGeometry.angle; fun_prop
  have hmeas : ∀ B : Set ℝ, MeasurableSet B →
      MeasurableSet (ball (0 : E k) 1 ∩ C ∩ {x | InnerProductGeometry.angle x (eHead k) ∈ B}) :=
    fun B hB => (measurableSet_ball.inter hCcl.measurableSet).inter (hang hB)
  set G : EuclideanSpace ℝ (Fin k) → ℝ → ℝ≥0∞ := fun v t =>
    ENNReal.ofReal (ψ (polarPt v t) ^ m * Real.sin t ^ (k - 1)) with hG_def
  -- pointwise identity in polar coordinates
  have hpt : ∀ (B : Set ℝ) (v : EuclideanSpace ℝ (Fin k)), ‖v‖ = 1 → ∀ s : ℝ, 0 < s →
      ∀ t ∈ Ioo 0 π,
      indicator (ball (0 : E k) 1 ∩ C ∩ {x | InnerProductGeometry.angle x (eHead k) ∈ B}) F
          (s • polarPt v t) * ENNReal.ofReal (s ^ k * Real.sin t ^ (k - 1)) =
        ENNReal.ofReal (indicator (Iio 1) (fun s : ℝ => s ^ m * s ^ k) s) *
          indicator {t | polarPt v t ∈ C ∧ t ∈ B} (G v) t := by
    intro B v hv s hs t ht
    have hnorm : ‖s • polarPt v t‖ = s := by
      rw [norm_smul, norm_polarPt hv, mul_one, Real.norm_eq_abs, abs_of_pos hs]
    have hball : s • polarPt v t ∈ ball (0 : E k) 1 ↔ s < 1 := by
      rw [mem_ball_zero_iff, hnorm]
    have hC : s • polarPt v t ∈ C ↔ polarPt v t ∈ C := by
      constructor
      · intro h
        have := hCcone _ h s⁻¹ (inv_pos.2 hs)
        rwa [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at this
      · intro h; exact hCcone _ h s hs
    have hA : InnerProductGeometry.angle (s • polarPt v t) (eHead k) = t := by
      rw [InnerProductGeometry.angle_smul_left_of_pos _ _ hs, angle_polarPt hv ht.1.le ht.2.le]
    by_cases h1 : s < 1
    · by_cases h2 : polarPt v t ∈ C ∧ t ∈ B
      · have hmem : s • polarPt v t ∈
            ball (0 : E k) 1 ∩ C ∩ {x | InnerProductGeometry.angle x (eHead k) ∈ B} :=
          ⟨⟨hball.2 h1, hC.2 h2.1⟩, by simp only [mem_setOf_eq, hA]; exact h2.2⟩
        rw [indicator_of_mem hmem, indicator_of_mem (show s ∈ Iio 1 from h1),
          indicator_of_mem (show t ∈ {t | polarPt v t ∈ C ∧ t ∈ B} from h2)]
        simp only [hF_def, hG_def]
        have hψ := hψ0 _ h2.1
        have hsin : 0 ≤ Real.sin t ^ (k - 1) :=
          pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2.le) _
        rw [hψhom _ h2.1 s hs, Real.mul_rpow hs.le hψ, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      · have hnot : s • polarPt v t ∉
            ball (0 : E k) 1 ∩ C ∩ {x | InnerProductGeometry.angle x (eHead k) ∈ B} := by
          rintro ⟨⟨-, hc⟩, hb⟩
          exact h2 ⟨hC.1 hc, by simpa [hA] using hb⟩
        rw [indicator_of_notMem hnot,
          indicator_of_notMem (show t ∉ {t | polarPt v t ∈ C ∧ t ∈ B} from h2)]
        simp
    · have hnot : s • polarPt v t ∉
          ball (0 : E k) 1 ∩ C ∩ {x | InnerProductGeometry.angle x (eHead k) ∈ B} := by
        rintro ⟨⟨hb, -⟩, -⟩
        exact h1 (hball.1 hb)
      rw [indicator_of_notMem hnot, indicator_of_notMem (show s ∉ Iio 1 from h1)]
      simp
  -- integrated identity
  have hrepr : ∀ B : Set ℝ, MeasurableSet B →
      ∫⁻ x in ball (0 : E k) 1 ∩ C ∩ {x | InnerProductGeometry.angle x (eHead k) ∈ B}, F x =
        ∫⁻ v : sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
          (∫⁻ s in Ioi (0 : ℝ),
            ENNReal.ofReal (indicator (Iio 1) (fun s : ℝ => s ^ m * s ^ k) s) *
              ∫⁻ t in Ioo 0 π, indicator {t | polarPt (v : EuclideanSpace ℝ (Fin k)) t ∈ C ∧ t ∈ B}
                (G v) t)
          ∂((volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere) := by
    intro B hB
    rw [← lintegral_indicator (hmeas B hB), lintegral_polar_head hk _ (hFm.indicator (hmeas B hB))]
    refine lintegral_congr fun v => ?_
    have hv : ‖(v : EuclideanSpace ℝ (Fin k))‖ = 1 := by simp
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_congr_fun measurableSet_Ioo fun t ht => hpt B v hv s hs t ht
  have huniv : ball (0 : E k) 1 ∩ C =
      ball (0 : E k) 1 ∩ C ∩ {x | InnerProductGeometry.angle x (eHead k) ∈ (univ : Set ℝ)} := by
    simp
  have hIic : ball (0 : E k) 1 ∩ C ∩ {x | InnerProductGeometry.angle x (eHead k) ≤ r} =
      ball (0 : E k) 1 ∩ C ∩ {x | InnerProductGeometry.angle x (eHead k) ∈ Iic r} := rfl
  rw [hIic, hrepr (Iic r) measurableSet_Iic, huniv, hrepr univ MeasurableSet.univ,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun v => ?_
  have hv : ‖(v : EuclideanSpace ℝ (Fin k))‖ = 1 := by simp
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun s _ => ?_
  rw [mul_left_comm]
  gcongr
  have hd := dir_estimate hk hm hCconv hCcl hCcone hψm hψconc hψhom hψ0 (norm_eHead k)
    (show ‖embTail k (v : EuclideanSpace ℝ (Fin k))‖ = 1 by rw [norm_embTail, hv])
    (inner_eHead_embTail _) hcC hψc hmax hr
  simpa [polarPt, G] using hd

/-- **The `k`-dimensional local estimate for homogeneous concave densities.**  Let `C` be a
closed convex cone in `ℝ^{k+1}`, `ψ ≥ 0` a measurable, concave, `1`-homogeneous function on `C`,
and `c` a unit vector of `C` at which `ψ` attains its (positive) maximum over the unit vectors of
`C`.  Then the measure `ψ^m dx` on `C ∩ B(0,1)` gives to the cone of angular radius `r` around
`c` at least the fraction `capFraction m k r` of its total mass. -/
theorem local_estimate_cone {k : ℕ} (hk : 0 < k) {m : ℝ} (hm : 0 < m) {C : Set (E k)}
    (hCconv : Convex ℝ C) (hCcl : IsClosed C) (hCcone : ∀ x ∈ C, ∀ s : ℝ, 0 < s → s • x ∈ C)
    {ψ : E k → ℝ} (hψm : Measurable ψ) (hψconc : ConcaveOn ℝ C ψ)
    (hψhom : ∀ x ∈ C, ∀ s : ℝ, 0 < s → ψ (s • x) = s * ψ x) (hψ0 : ∀ x ∈ C, 0 ≤ ψ x)
    {c : E k} (hc : ‖c‖ = 1) (hcC : c ∈ C) (hψc : 0 < ψ c)
    (hmax : ∀ x ∈ C, ‖x‖ = 1 → ψ x ≤ ψ c) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal (capFraction m k r) * ∫⁻ x in ball 0 1 ∩ C, ENNReal.ofReal (ψ x ^ m) ≤
      ∫⁻ x in ball 0 1 ∩ C ∩ {x | InnerProductGeometry.angle x c ≤ r},
        ENNReal.ofReal (ψ x ^ m) := by
  set L : E k ≃ₗᵢ[ℝ] E k := Submodule.reflection (ℝ ∙ (eHead k - c))ᗮ with hL_def
  have hLe : L (eHead k) = c := Submodule.reflection_sub (by rw [norm_eHead, hc])
  have hLmeas := L.measurePreserving
  have hLemb : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have h := local_estimate_cone_head hk hm (C := L ⁻¹' C) (ψ := ψ ∘ L)
    (hCconv.linear_preimage L.toLinearEquiv.toLinearMap) (hCcl.preimage L.continuous)
    (fun x hx s hs => by simpa [map_smul] using hCcone _ hx s hs)
    (hψm.comp L.continuous.measurable)
    (hψconc.comp_linearMap L.toLinearEquiv.toLinearMap)
    (fun x hx s hs => by simpa [map_smul] using hψhom _ hx s hs)
    (fun x hx => hψ0 _ hx) (by simpa [hLe] using hcC) (by simpa [hLe] using hψc)
    (fun x hx hx1 => by
      simpa [hLe] using hmax _ hx (by rw [LinearIsometryEquiv.norm_map, hx1])) hr
  have hset1 : ball (0 : E k) 1 ∩ L ⁻¹' C = L ⁻¹' (ball 0 1 ∩ C) := by
    ext x; simp
  have hset2 : ball (0 : E k) 1 ∩ L ⁻¹' C ∩
      {x | InnerProductGeometry.angle x (eHead k) ≤ r} =
      L ⁻¹' (ball 0 1 ∩ C ∩ {x | InnerProductGeometry.angle x c ≤ r}) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_ball_zero_iff, LinearIsometryEquiv.norm_map,
      mem_setOf_eq]
    rw [← hLe, ← L.toLinearIsometry.angle_map x (eHead k)]
    rfl
  rw [hset2, hset1] at h
  have e1 := hLmeas.setLIntegral_comp_preimage_emb hLemb (fun y => ENNReal.ofReal (ψ y ^ m))
    (ball 0 1 ∩ C)
  have e2 := hLmeas.setLIntegral_comp_preimage_emb hLemb (fun y => ENNReal.ofReal (ψ y ^ m))
    (ball 0 1 ∩ C ∩ {x | InnerProductGeometry.angle x c ≤ r})
  simp only [Function.comp_apply] at h e1 e2
  rw [e1, e2] at h
  exact h

end Waist
