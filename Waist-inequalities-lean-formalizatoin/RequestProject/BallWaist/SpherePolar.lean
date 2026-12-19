module

public import RequestProject.BallWaist.SphereFacts
public import RequestProject.Waist.LocalEstimate

/-!
# Polar coordinates on the sphere around the base point

`lintegral_sphere_polar`: for `F : 𝕊ⁿ → [0, ∞]` measurable,
`∫ F dσₙ = ∫_{v ∈ 𝕊^{n-1}} ∫₀^π F(cos t e₀ + sin t v) sin^{n-1} t dt dσ_{n-1}(v)`.
As a consequence, the volume of the cap of radius `R` is `vol(𝕊^{n-1}) ∫₀^R sin^{n-1}`.
-/

@[expose] public section

noncomputable section

namespace BallWaist

open MeasureTheory Metric Set Filter Topology Waist
open scoped RealInnerProductSpace ENNReal

/-- The radial projection `x ↦ x / ‖x‖` to the sphere (with an arbitrary value at `0`). -/
def proj {n : ℕ} (x : E n) : Sph n :=
  if h : x = 0 then basePoint n else ⟨‖x‖⁻¹ • x, by simp [norm_smul, h]⟩

theorem proj_of_norm_eq_one {n : ℕ} {x : E n} (hx : ‖x‖ = 1) :
    proj x = ⟨x, by simpa using hx⟩ := by
  have h : x ≠ 0 := by rintro rfl; simp at hx
  simp [proj, h, hx]

theorem proj_smul {n : ℕ} (x : E n) {s : ℝ} (hs : 0 < s) : proj (s • x) = proj x := by
  by_cases h : x = 0
  · simp [h]
  have h' : s • x ≠ 0 := smul_ne_zero hs.ne' h
  simp only [proj, h, h', dite_false]
  ext1
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hs, smul_smul]
  congr 1
  field_simp

theorem measurable_proj {n : ℕ} : Measurable (proj (n := n)) := by
  refine measurable_of_continuousOn_compl_singleton 0 ?_
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  have : ({0}ᶜ : Set (E n)).domRestrict proj = fun x : ({0}ᶜ : Set (E n)) =>
      (⟨‖(x : E n)‖⁻¹ • (x : E n), by
        have : (x : E n) ≠ 0 := Set.mem_compl_singleton_iff.1 x.2
        simp [norm_smul, this]⟩ : Sph n) := by
    funext x
    have : (x : E n) ≠ 0 := Set.mem_compl_singleton_iff.1 x.2
    simp [Set.domRestrict_apply, proj, this]
  rw [this]
  have h_norm : Continuous (fun x : ({0}ᶜ : Set (E n)) => ‖(x : E n)‖⁻¹) :=
    (continuous_subtype_val.norm).inv₀ fun x => norm_ne_zero_iff.2 (Set.mem_compl_singleton_iff.1 x.2)
  exact (h_norm.smul continuous_subtype_val).subtype_mk _

theorem natCast_mul_lintegral_pow (n : ℕ) :
    (n + 1 : ℝ≥0∞) * ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ n) = 1 := by
  have hs : ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ n) = ENNReal.ofReal (1 / (n + 1)) := by
    rw [setLIntegral_ofReal_eq_intervalIntegral zero_le_one
      (continuous_pow n).continuousOn (fun t ht => pow_nonneg ht.1 _) subset_rfl
      Ioo_subset_Ioc_self, integral_pow]
    simp
  rw [hs, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one]
  rw [show ENNReal.ofReal ((n : ℝ) + 1) = (n + 1 : ℝ≥0∞) by
    rw [ENNReal.ofReal_add (by positivity) zero_le_one]; simp]
  exact ENNReal.mul_div_cancel (by simp) (by simp)

/-- The radial weight used to pass from the sphere to the ball. -/
def phiW (n : ℕ) : ℝ → ℝ≥0∞ := indicator (Iio 1) fun _ => (n + 1 : ℝ≥0∞)

theorem measurable_phiW (n : ℕ) : Measurable (phiW n) :=
  measurable_const.indicator measurableSet_Iio

theorem lintegral_phiW (n : ℕ) :
    ∫⁻ s in Ioi (0 : ℝ), phiW n s * ENNReal.ofReal (s ^ n) = 1 := by
  have : ∫⁻ s in Ioi (0 : ℝ), phiW n s * ENNReal.ofReal (s ^ n) =
      ∫⁻ s in Ioi (0 : ℝ), indicator (Iio 1) (fun s => (n + 1 : ℝ≥0∞) * ENNReal.ofReal (s ^ n))
        s := by
    refine lintegral_congr fun s => ?_
    by_cases h : s ∈ Iio (1 : ℝ) <;> simp [phiW, h]
  rw [this, setLIntegral_indicator measurableSet_Iio, Iio_inter_Ioi,
    lintegral_const_mul _ (by fun_prop), natCast_mul_lintegral_pow]

/-- **Polar coordinates on `𝕊ⁿ` around the base point.** -/
theorem lintegral_sphere_polar {n : ℕ} (hn : 0 < n) (F : Sph n → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F x ∂(sphereMeasure n) = ∫⁻ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∫⁻ t in Ioo 0 Real.pi, F (proj (polarPt (v : EuclideanSpace ℝ (Fin n)) t)) *
        ENNReal.ofReal (Real.sin t ^ (n - 1)))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) := by
  set h : E n → ℝ≥0∞ := fun x => F (proj x) * phiW n ‖x‖ with hh_def
  have hh : Measurable h := (hF.comp measurable_proj).mul ((measurable_phiW n).comp measurable_norm)
  have h1 := lintegral_euclid_polar (Nat.succ_pos n) h hh
  have h2 := lintegral_polar_head hn h hh
  rw [h1] at h2
  have h_meas : Measurable (fun s : ℝ => phiW n s * ENNReal.ofReal (s ^ n)) :=
    (measurable_phiW n).mul (ENNReal.measurable_ofReal.comp (continuous_pow n).measurable)
  have e1 : ∫⁻ v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (∫⁻ ρ in Ioi (0 : ℝ), h (ρ • (v : EuclideanSpace ℝ (Fin (n + 1)))) *
        ENNReal.ofReal (ρ ^ (n + 1 - 1)))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) =
      ∫⁻ x, F x ∂(sphereMeasure n) := by
    refine lintegral_congr fun v => ?_
    have hv : ‖(v : E n)‖ = 1 := by simp
    rw [Nat.add_sub_cancel]
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun ρ => F v * (phiW n ρ *
      ENNReal.ofReal (ρ ^ n))) fun ρ hρ => ?_]
    · rw [lintegral_const_mul _ h_meas, lintegral_phiW, mul_one]
    · have hρ' : (0 : ℝ) < ρ := hρ
      simp only [hh_def, proj_smul _ hρ', proj_of_norm_eq_one hv, norm_smul, Real.norm_eq_abs,
        abs_of_pos hρ', hv, mul_one]
      ring
  rw [e1] at h2
  rw [h2]
  refine lintegral_congr fun v => ?_
  have hv : ‖(v : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  have hpp : ∀ t, ‖polarPt (v : EuclideanSpace ℝ (Fin n)) t‖ = 1 := fun t => norm_polarPt hv t
  rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun s => (phiW n s *
      ENNReal.ofReal (s ^ n)) * ∫⁻ t in Ioo 0 Real.pi,
        F (proj (polarPt (v : EuclideanSpace ℝ (Fin n)) t)) *
          ENNReal.ofReal (Real.sin t ^ (n - 1))) fun s hs => ?_]
  · rw [lintegral_mul_const _ h_meas, lintegral_phiW, one_mul]
  · have hs' : (0 : ℝ) < s := hs
    have hne : phiW n s * ENNReal.ofReal (s ^ n) ≠ ⊤ := by
      refine ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top
      unfold phiW; by_cases h : s ∈ Iio (1 : ℝ) <;> simp [h]
    show _ = phiW n s * ENNReal.ofReal (s ^ n) * ∫⁻ t in Ioo 0 Real.pi,
        F (proj (polarPt (v : EuclideanSpace ℝ (Fin n)) t)) * ENNReal.ofReal (Real.sin t ^ (n - 1))
    rw [← lintegral_const_mul' _ _ hne]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    simp only [hh_def, proj_smul _ hs', norm_smul, Real.norm_eq_abs, abs_of_pos hs', hpp, mul_one]
    rw [ENNReal.ofReal_mul (pow_nonneg hs'.le _)]
    ring

theorem d0_proj_polarPt {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) {t : ℝ}
    (ht0 : 0 ≤ t) (htπ : t ≤ Real.pi) : d0 (proj (polarPt v t)) = t := by
  rw [proj_of_norm_eq_one (norm_polarPt hv t)]
  exact angle_polarPt hv ht0 htπ

theorem measurable_d0 {n : ℕ} : Measurable (d0 (n := n)) := by
  have : Continuous (d0 (n := n)) := by
    unfold d0; simp only [geoDist_eq_arccos]; fun_prop
  exact this.measurable

/-- Integrals of radial functions on `𝕊ⁿ`. -/
theorem lintegral_radial {n : ℕ} (hn : 0 < n) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, g (d0 x) ∂(sphereMeasure n) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ *
        ∫⁻ t in Ioo 0 Real.pi, g t * ENNReal.ofReal (Real.sin t ^ (n - 1)) := by
  rw [lintegral_sphere_polar hn (fun x => g (d0 x)) (hg.comp measurable_d0)]
  calc _ = ∫⁻ _v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫⁻ t in Ioo 0 Real.pi, g t * ENNReal.ofReal (Real.sin t ^ (n - 1)))
          ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) := by
        refine lintegral_congr fun v => ?_
        have hv : ‖(v : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        rw [d0_proj_polarPt hv ht.1.le ht.2.le]
    _ = _ := by rw [lintegral_const, mul_comm]

theorem lintegral_sin_pow_Ioo {k : ℕ} {R : ℝ} (hR0 : 0 ≤ R) (hRπ : R ≤ Real.pi) :
    ∫⁻ t in Ioo 0 R, ENNReal.ofReal (Real.sin t ^ (k - 1)) = ENNReal.ofReal (Rad.Gs k R) := by
  rw [setLIntegral_ofReal_eq_intervalIntegral hR0 (by fun_prop : Continuous fun t : ℝ =>
    Real.sin t ^ (k - 1)).continuousOn ?_ subset_rfl Ioo_subset_Ioc_self]
  · rfl
  · exact fun t ht => pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hRπ)) _

/-- Volume of a cap in `𝕊ᵏ`: `vol(B(R)) = vol(𝕊^{k-1}) G(R)`. -/
theorem sphereMeasure_capOpen_pole {k : ℕ} (hk : 0 < k) {R : ℝ} (hR0 : 0 ≤ R)
    (hRπ : R ≤ Real.pi) :
    sphereMeasure k (capOpen (pole k) R) =
      (volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere univ *
        ENNReal.ofReal (Rad.Gs k R) := by
  have hcap : capOpen (pole k) R = d0 ⁻¹' Iio R := rfl
  have hm : MeasurableSet (capOpen (pole k) R) := by
    rw [hcap]; exact measurable_d0 measurableSet_Iio
  rw [← lintegral_indicator_one hm]
  have : ∀ x : Sph k, (capOpen (pole k) R).indicator (1 : Sph k → ℝ≥0∞) x =
      (Iio R).indicator (1 : ℝ → ℝ≥0∞) (d0 x) := by
    intro x; rw [hcap]; rfl
  simp_rw [this]
  rw [lintegral_radial hk _ (measurable_one.indicator measurableSet_Iio)]
  congr 1
  rw [← lintegral_sin_pow_Ioo hR0 hRπ]
  have : ∀ t, (Iio R).indicator (1 : ℝ → ℝ≥0∞) t * ENNReal.ofReal (Real.sin t ^ (k - 1)) =
      (Iio R).indicator (fun t => ENNReal.ofReal (Real.sin t ^ (k - 1))) t := by
    intro t; by_cases h : t ∈ Iio R <;> simp [h]
  simp_rw [this]
  rw [setLIntegral_indicator measurableSet_Iio]
  have hset : Ioo 0 Real.pi ∩ Iio R = Ioo 0 R := by
    ext t; simp only [mem_inter_iff, mem_Ioo, mem_Iio]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.trans_le hRπ⟩, h3⟩
  rw [inter_comm, hset]

theorem sphereMeasure_univ_eq {k : ℕ} (hk : 0 < k) :
    sphereMeasure k univ = (volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere univ *
      ENNReal.ofReal (Rad.Gs k Real.pi) := by
  rw [← lintegral_one, show (fun _ : Sph k => (1 : ℝ≥0∞)) = fun x => (fun _ : ℝ => 1) (d0 x)
    from rfl, lintegral_radial hk _ measurable_const]
  simp only [one_mul]
  rw [lintegral_sin_pow_Ioo Real.pi_pos.le le_rfl]

/-- `vol(B^k(R)) = a · vol(𝕊ᵏ)` with `a = G(R) / G(π)`. -/
theorem sphereMeasure_capOpen_eq_aR {k : ℕ} (hk : 0 < k) {R : ℝ} (hR0 : 0 < R)
    (hRπ : R ≤ Real.pi) :
    sphereMeasure k (capOpen (pole k) R) = ENNReal.ofReal (Rad.aR k R) * sphereMeasure k univ := by
  rw [sphereMeasure_capOpen_pole hk hR0.le hRπ, sphereMeasure_univ_eq hk, Rad.aR,
    mul_left_comm, ← ENNReal.ofReal_mul (div_nonneg (Rad.Gs_nonneg k hR0.le hRπ)
      (Rad.Gs_nonneg k Real.pi_pos.le le_rfl)),
    div_mul_cancel₀ _ (Rad.Gs_pos k Real.pi_pos le_rfl).ne']

end BallWaist
