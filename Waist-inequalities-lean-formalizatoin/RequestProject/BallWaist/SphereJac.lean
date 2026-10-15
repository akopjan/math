module

public import RequestProject.BallWaist.SphereMap

/-!
# The Jacobian estimate for the radial map `H`

In polar coordinates around `e₀`, `H` maps the point at distance `t` in direction `v` to the point
at distance `ρ(t)` in direction `v`.  By the one-dimensional change of variables formula and
`sin ρ(t) = κ(t) sin t`, `ρ'(t) = a / κ(t)^{k-1}`, the map `H` multiplies volumes by
`a κ(t)^{n-k}`.
-/

@[expose] public section

noncomputable section

namespace BallWaist

namespace SphMap

open MeasureTheory Metric Set Filter Topology Waist Rad
open scoped RealInnerProductSpace ENNReal

variable {n k : ℕ} {R : ℝ}

theorem measurable_kap (k : ℕ) (R : ℝ) : Measurable (kap k R) := by
  unfold kap
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact ((Real.continuous_sin.comp (continuous_rho k R)).measurable).div
    Real.continuous_sin.measurable

theorem measurable_Hmap (k : ℕ) (R : ℝ) : Measurable (Hmap (n := n) k R) := by
  unfold Hmap
  refine Measurable.ite (measurableSet_lt measurable_d0 measurable_const) ?_ measurable_const
  refine measurable_proj.comp ?_
  unfold hvec
  refine Measurable.add ?_ ?_
  · exact ((Real.continuous_cos.comp (continuous_rho k R)).measurable.comp measurable_d0).smul
      measurable_const
  · exact ((measurable_kap k R).comp measurable_d0).smul continuous_uvec.measurable

theorem strictMonoOn_rho (hR : 0 < R) (hRπ : R ≤ Real.pi) :
    StrictMonoOn (rho k R) (Icc 0 Real.pi) := by
  intro s hs t ht hst
  exact (GIso k).symm.strictMono (mul_lt_mul_of_pos_left (strictMonoOn_Gs k hs ht hst)
    (aR_pos k hR hRπ))

theorem uvec_proj_polarPt {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) {t : ℝ}
    (ht0 : 0 ≤ t) (htπ : t ≤ Real.pi) :
    uvec (proj (polarPt v t)) = Real.sin t • embTail n v := by
  rw [uvec, d0_proj_polarPt hv ht0 htπ, proj_of_norm_eq_one (norm_polarPt hv t)]
  simp [polarPt, e0, basePoint, eHead]

theorem Hmap_proj_polarPt (hR : 0 < R) (hRπ : R ≤ Real.pi) {v : EuclideanSpace ℝ (Fin n)}
    (hv : ‖v‖ = 1) {t : ℝ} (ht0 : 0 ≤ t) (htπ : t < Real.pi) :
    Hmap k R (proj (polarPt v t)) = proj (polarPt v (rho k R t)) := by
  have hd := d0_proj_polarPt hv ht0 htπ.le
  have hx : d0 (proj (polarPt v t)) < Real.pi := by rw [hd]; exact htπ
  ext1
  rw [coe_Hmap hR hRπ hx, hvec, uvec_proj_polarPt hv ht0 htπ.le, hd,
    proj_of_norm_eq_one (norm_polarPt hv _), smul_smul, ← sin_rho_eq hR hRπ ⟨ht0, htπ⟩]
  simp [polarPt, e0, basePoint, eHead]

/-- The one-dimensional estimate along a ray. -/
theorem ray_estimate (hk : 0 < k) (hkn : k ≤ n) (hR : 0 < R) (hRπ : R ≤ Real.pi)
    (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioo 0 Real.pi, g (rho k R t) * ENNReal.ofReal (aR k R * kap k R t ^ (n - k)) *
        ENNReal.ofReal (Real.sin t ^ (n - 1)) ≤
      ∫⁻ s in Ioo 0 Real.pi, g s * ENNReal.ofReal (Real.sin s ^ (n - 1)) := by
  have hcv := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo 0 Real.pi) (f := rho k R)
    (f' := fun t => aR k R / kap k R t ^ (k - 1)) measurableSet_Ioo
    (fun t ht => (hasDerivAt_rho' hR hRπ ht).hasDerivWithinAt)
    ((strictMonoOn_rho hR hRπ).injOn.mono Ioo_subset_Icc_self)
    (fun s => g s * ENNReal.ofReal (Real.sin s ^ (n - 1)))
  have himg : rho k R '' Ioo 0 Real.pi ⊆ Ioo 0 Real.pi := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨rho_pos hR hRπ ht.1 ht.2.le, rho_lt_pi hR hRπ ⟨ht.1.le, ht.2⟩⟩
  calc _ = ∫⁻ t in Ioo 0 Real.pi, ENNReal.ofReal (|aR k R / kap k R t ^ (k - 1)|) *
        (g (rho k R t) * ENNReal.ofReal (Real.sin (rho k R t) ^ (n - 1))) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        have ht' : t ∈ Ico 0 Real.pi := ⟨ht.1.le, ht.2⟩
        have hκ := kap_pos (k := k) hR hRπ ht'
        have ha := aR_pos k hR hRπ
        have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
        rw [abs_of_pos (div_pos ha (pow_pos hκ _)), sin_rho_eq hR hRπ ht', mul_left_comm,
          mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have hn1 : n - 1 = (k - 1) + (n - k) := by omega
        rw [mul_pow, hn1, pow_add, pow_add]
        field_simp
    _ = ∫⁻ s in rho k R '' Ioo 0 Real.pi, g s * ENNReal.ofReal (Real.sin s ^ (n - 1)) := hcv.symm
    _ ≤ _ := lintegral_mono_set himg

/-- **Jacobian estimate**: `H` multiplies volumes by `a κ(t)^{n-k}`. -/
theorem Hmap_jac (hk : 0 < k) (hkn : k ≤ n) (hR : 0 < R) (hRπ : R ≤ Real.pi)
    (A : Set (Sph n)) (hA : MeasurableSet A) :
    ∫⁻ x, A.indicator 1 (Hmap k R x) * ENNReal.ofReal (aR k R * kap k R (d0 x) ^ (n - k))
      ∂(sphereMeasure n) ≤ sphereMeasure n A := by
  have hn : 0 < n := hk.trans_le hkn
  have hF : Measurable fun x : Sph n => A.indicator 1 (Hmap k R x) *
      ENNReal.ofReal (aR k R * kap k R (d0 x) ^ (n - k)) :=
    ((measurable_one.indicator hA).comp (measurable_Hmap k R)).mul
      (ENNReal.measurable_ofReal.comp
        (measurable_const.mul (((measurable_kap k R).comp measurable_d0).pow_const _)))
  rw [lintegral_sphere_polar hn _ hF, ← lintegral_indicator_one hA,
    lintegral_sphere_polar hn _ (measurable_one.indicator hA)]
  refine lintegral_mono fun v => ?_
  have hv : ‖(v : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  set g : ℝ → ℝ≥0∞ := fun s => A.indicator 1 (proj (polarPt (v : EuclideanSpace ℝ (Fin n)) s))
  calc _ = ∫⁻ t in Ioo 0 Real.pi, g (rho k R t) * ENNReal.ofReal (aR k R * kap k R t ^ (n - k)) *
        ENNReal.ofReal (Real.sin t ^ (n - 1)) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        simp only [g]
        rw [Hmap_proj_polarPt hR hRπ hv ht.1.le ht.2, d0_proj_polarPt hv ht.1.le ht.2.le]
    _ ≤ _ := ray_estimate hk hkn hR hRπ g

end SphMap

end BallWaist
