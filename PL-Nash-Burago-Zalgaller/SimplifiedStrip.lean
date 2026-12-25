module

public import MathlibImports

@[expose] public section

noncomputable section
open scoped RealInnerProductSpace
open MeasureTheory Set Filter Topology
namespace PL

section Differentiation

variable {Ω E F : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 1000000 in
/-- First line of (C4), in a fixed direction: differentiating a Lipschitz
function averaged along bounded affine trajectories. The law includes the
fixed mollification density, so no derivatives of the density are needed
in this part. -/
theorem affine_trajectory_average_deriv (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : E → F) (X V : Ω → E) (D : Ω → E →L[ℝ] F)
    (K B : NNReal) (hf : LipschitzWith K f)
    (hV : ∀ᵐ z ∂μ, ‖V z‖ ≤ B)
    (hF : ∀ t : ℝ, AEStronglyMeasurable (fun z ↦ f (X z+t • V z)) μ)
    (h0 : Integrable (fun z ↦ f (X z)) μ)
    (hD : AEStronglyMeasurable (fun z ↦ D z (V z)) μ)
    (hdiff : ∀ᵐ z ∂μ, HasFDerivAt f (D z) (X z)) :
    HasDerivAt (fun t : ℝ ↦ ∫ z, f (X z+t • V z) ∂μ)
      (∫ z, D z (V z) ∂μ) 0 := by
  have hLip : ∀ᵐ z ∂μ, LipschitzOnWith
      (Real.nnabs ((K:ℝ)*(B:ℝ))) (fun t : ℝ ↦ f (X z+t • V z)) univ := by
    filter_upwards [hV] with z hz
    have hh : LipschitzWith (K*B) (fun t : ℝ ↦ f (X z+t • V z)) := by
      apply LipschitzWith.of_dist_le_mul
      intro a b
      calc
        _ ≤ (K:ℝ)*dist (X z+a • V z) (X z+b • V z) := hf.dist_le_mul _ _
        _ = (K:ℝ)*(‖a-b‖*‖V z‖) := by
          rw [dist_eq_norm,show X z+a • V z-(X z+b • V z) = (a-b) • V z by rw [sub_smul]; abel,
            norm_smul]
        _ ≤ _ := by
          rw [NNReal.coe_mul,dist_eq_norm]
          calc
            _ ≤ (K:ℝ)*(‖a-b‖*(B:ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (norm_nonneg _)) K.coe_nonneg
            _ = _ := by ring
    have hcoe : Real.nnabs ((K:ℝ)*(B:ℝ)) = K*B := by
      apply NNReal.eq
      rw [Real.coe_nnabs,abs_of_nonneg (mul_nonneg K.coe_nonneg B.coe_nonneg),NNReal.coe_mul]
    rw [hcoe]
    exact hh.lipschitzOnWith
  have hdiff' : ∀ᵐ z ∂μ, HasDerivAt (fun t : ℝ ↦ f (X z+t • V z)) (D z (V z)) 0 := by
    filter_upwards [hdiff] with z hz
    have hpath : HasDerivAt (fun t : ℝ ↦ X z+t • V z) (V z) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const (V z)).const_add (X z)
    have hz' : HasFDerivAt f (D z) (X z+(0:ℝ) • V z) := by simpa using hz
    exact HasFDerivAt.comp_hasDerivAt (l := f) (f := fun t : ℝ ↦ X z+t • V z) 0 hz' hpath
  have h := hasDerivAt_integral_of_dominated_loc_of_lip
    (μ := μ) (bound := fun _ : Ω ↦ (K:ℝ)*(B:ℝ))
    (show (univ : Set ℝ) ∈ 𝓝 (0:ℝ) from univ_mem)
    (Filter.Eventually.of_forall hF) (by simpa using h0) hD hLip
    (integrable_const _) hdiff'
  exact h.2

end Differentiation

section Variance

variable {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Variance identity in a real Hilbert space for a probability measure. -/
theorem norm_variance_identity (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Ω → F) (hH : Integrable H μ)
    (h2 : Integrable (fun x ↦ ‖H x‖^2) μ) :
    (∫ x, ‖H x-(∫ y, H y ∂μ)‖^2 ∂μ) =
      (∫ x, ‖H x‖^2 ∂μ) - ‖∫ y, H y ∂μ‖^2 := by
  let m := ∫ y, H y ∂μ
  change (∫ x, ‖H x-m‖^2 ∂μ) = _ - ‖m‖^2
  have hinner : Integrable (fun x ↦ inner ℝ m (H x)) μ :=
    ((innerSL ℝ m).integrable_comp hH)
  have hconst : Integrable (fun _ : Ω ↦ ‖m‖^2) μ := integrable_const _
  have heq (x : Ω) : ‖H x-m‖^2 = ‖H x‖^2 - 2*inner ℝ m (H x) + ‖m‖^2 := by
    rw [norm_sub_sq_real, real_inner_comm (H x) m]
  simp_rw [heq]
  calc
    _ = (∫ x, ‖H x‖^2 - 2*inner ℝ m (H x) ∂μ) +
          ∫ _ : Ω, ‖m‖^2 ∂μ := integral_add (h2.sub (hinner.const_mul 2)) hconst
    _ = ((∫ x, ‖H x‖^2 ∂μ) - 2*inner ℝ m m) + ‖m‖^2 := by
      have hi := integral_sub h2 (hinner.const_mul 2)
      change (∫ x, ‖H x‖^2 - 2*inner ℝ m (H x) ∂μ) =
        (∫ x, ‖H x‖^2 ∂μ) - (∫ x, 2*inner ℝ m (H x) ∂μ) at hi
      rw [hi, integral_const_mul, integral_inner hH]
      simp [m]
    _ = _ := by rw [real_inner_self_eq_norm_sq]; ring

/-- Centered noise: the second moment of the randomly rotated vector is
the deterministic squared norm plus the noise second moment. The rotation
may depend arbitrarily on the sample. -/
theorem centered_noise_energy (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z H : Ω → F) (v : F) (s : ℝ)
    (hZ : Integrable Z μ)
    (hZ2 : Integrable (fun x ↦ ‖Z x‖^2) μ)
    (hmean : (∫ x, Z x ∂μ) = 0)
    (hnorm : ∀ x, ‖H x‖ = ‖v+s • Z x‖) :
    (∫ x, ‖H x‖^2 ∂μ) = ‖v‖^2+s^2*(∫ x, ‖Z x‖^2 ∂μ) := by
  have hi : Integrable (fun x ↦ inner ℝ v (Z x)) μ :=
    (innerSL ℝ v).integrable_comp hZ
  have heq (x : Ω) : ‖H x‖^2 =
      (‖v‖^2+s^2*‖Z x‖^2)+2*s*inner ℝ v (Z x) := by
    rw [hnorm x, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, inner_smul_right]
    ring
  simp_rw [heq]
  have hA : Integrable (fun x ↦ ‖v‖^2+s^2*‖Z x‖^2) μ :=
    (integrable_const _).add (hZ2.const_mul _)
  have hB : Integrable (fun x ↦ 2*s*inner ℝ v (Z x)) μ := hi.const_mul _
  rw [integral_add hA hB, integral_add (integrable_const (‖v‖^2)) (hZ2.const_mul (s^2)),
    integral_const_mul, integral_const_mul, integral_inner hZ, hmean, inner_zero_right]
  simp

/-- Exact scalar deficit formula, with the second moment evaluated using
the centered noise and isometry of the random linear map. -/
theorem variance_strip_defect (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Ω → F) (hH : Integrable H μ)
    (h2 : Integrable (fun x ↦ ‖H x‖^2) μ)
    (z2 zr2 δ b moment ω : ℝ)
    (henergy : (∫ x, ‖H x‖^2 ∂μ) =
        z2 - (2*δ-δ^2-b^2*moment)*zr2) :
    z2 - ‖(1-ω) • (∫ x,H x ∂μ)‖^2 =
      (1-(1-ω)^2)*z2+(1-ω)^2*((2*δ-δ^2-b^2*moment)*zr2+
        ∫ x, ‖H x-(∫ y,H y ∂μ)‖^2 ∂μ) := by
  rw [norm_variance_identity μ H hH h2, henergy, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

theorem variance_strip_lower (δ b ω moment z2 zr2 var : ℝ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hb : b^2 ≤ δ/2)
    (hω : 0 ≤ ω) (hω' : ω ≤ 1/2) (hm : moment ≤ 1)
    (hz : 0 ≤ z2) (hr : 0 ≤ zr2) (hv : 0 ≤ var) :
    ω*z2+(δ*zr2+var)/4 ≤
      (1-(1-ω)^2)*z2+(1-ω)^2*((2*δ-δ^2-b^2*moment)*zr2+var) := by
  have h₁ : ω ≤ 1-(1-ω)^2 := by nlinarith
  have h₂ : 1/4 ≤ (1-ω)^2 := by nlinarith
  have h₃ : δ ≤ 2*δ-δ^2-b^2*moment := by
    nlinarith [mul_le_mul_of_nonneg_left hm (sq_nonneg b),
      mul_le_mul_of_nonneg_right hδ' hδ]
  have h₄ := mul_le_mul_of_nonneg_right h₁ hz
  have h₅ : δ*zr2+var ≤ (2*δ-δ^2-b^2*moment)*zr2+var :=
    by linarith [mul_le_mul_of_nonneg_right h₃ hr]
  have h₆ := mul_le_mul h₂ h₅ (by positivity : 0 ≤ δ*zr2+var) (sq_nonneg (1-ω))
  linarith

end Variance
end PL

namespace PL
open MeasureTheory
section BadPieces
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Weighted bad-set estimate. Once the integration-by-parts identity gives
the weighted defect bound, this proves the entire passage to probability
in (C3) for both old and new contacts. -/
theorem bad_probability_squared (μ : Measure Ω) [IsFiniteMeasure μ]
    (bad : Set Ω) (hbad : MeasurableSet bad)
    (ρ defect : Ω → ℝ) (c M : ℝ) (hc : 0 < c)
    (hρ : ∀ x, 0 ≤ ρ x)
    (hdef : ∀ x, 0 ≤ defect x)
    (hgap : ∀ x ∈ bad, c ≤ defect x)
    (hLp : MemLp ρ 2 μ)
    (hint : Integrable (fun x ↦ defect x * ρ x^2) μ)
    (hbound : (∫ x, defect x * ρ x^2 ∂μ) ≤ M) :
    (∫ x in bad, ρ x ∂μ)^2 ≤ μ.real bad * (M/c) := by
  let ν := μ.restrict bad
  have hρν : MemLp ρ 2 ν := hLp.mono_measure Measure.restrict_le_self
  have h1 : MemLp (fun _ : Ω ↦ (1:ℝ)) 2 ν := memLp_const _
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν)
    Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hρ) (Filter.Eventually.of_forall fun _ : Ω ↦ zero_le_one)
    (show MemLp ρ (ENNReal.ofReal (2:ℝ)) ν by simpa using hρν)
    (show MemLp (fun _ : Ω ↦ (1:ℝ)) (ENNReal.ofReal (2:ℝ)) ν by simpa using h1)
  have hρsq : Integrable (fun x ↦ ρ x^2) μ := by
    exact hLp.integrable_sq
  have hνsq : Integrable (fun x ↦ ρ x^2) ν := hρsq.integrableOn
  have hsqnn : 0 ≤ ∫ x, ρ x^2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have hvol : 0 ≤ μ.real bad := ENNReal.toReal_nonneg
  have hholder' : (∫ x, ρ x ∂ν) ≤
      Real.sqrt (∫ x, ρ x^2 ∂ν) * Real.sqrt (μ.real bad) := by
    simpa [ν, Real.sqrt_eq_rpow, Real.rpow_two, one_div, integral_const, hbad,
      Measure.restrict_apply, Measure.real, Set.univ_inter] using hholder
  have hmono : c*(∫ x, ρ x^2 ∂ν) ≤ ∫ x, defect x * ρ x^2 ∂ν := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hνsq.const_mul c) hint.integrableOn
    filter_upwards [ae_restrict_mem hbad] with x hx
    exact mul_le_mul_of_nonneg_right (hgap x hx) (sq_nonneg _)
  have hrest : (∫ x, defect x * ρ x^2 ∂ν) ≤ M :=
    (setIntegral_le_integral hint (Filter.Eventually.of_forall fun x ↦
      mul_nonneg (hdef x) (sq_nonneg _))).trans hbound
  have hsqbound : (∫ x, ρ x^2 ∂ν) ≤ M/c :=
    (le_div_iff₀ hc).mpr (by linarith)
  have hsq := pow_le_pow_left₀ (integral_nonneg hρ : 0 ≤ ∫ x, ρ x ∂ν) hholder' 2
  rw [mul_pow, Real.sq_sqrt hsqnn, Real.sq_sqrt hvol] at hsq
  exact hsq.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hsqbound hvol)

/-- The squared-density proof only uses this weighted integration identity.
The gradient factor may be any function bounded below by -D. -/
theorem bad_probability_from_weighted_identity (μ : Measure Ω) [IsFiniteMeasure μ]
    (bad : Set Ω) (hbad : MeasurableSet bad)
    (ρ g e grad : Ω → ℝ) (c D scale dim : ℝ)
    (hc : 0 < c) (hD : 0 ≤ D) (hs : 0 < scale) (hdim : 0 ≤ dim)
    (hρ : ∀ x, 0 ≤ ρ x) (hg : ∀ x, 0 ≤ g x) (he : ∀ x, 0 ≤ e x)
    (hgrad : ∀ x, -D ≤ grad x)
    (hgap : ∀ x ∈ bad, c ≤ g x+e x)
    (hLp : MemLp ρ 2 μ)
    (hmain : Integrable (fun x ↦ (g x+e x)*ρ x^2) μ)
    (_hweighted : Integrable (fun x ↦ g x*ρ x^2) μ)
    (hlinear : Integrable (fun x ↦ g x*ρ x) μ)
    (hgradint : Integrable (fun x ↦ g x*ρ x*grad x) μ)
    (hid : (∫ x, (g x+e x)*ρ x^2 ∂μ) =
      -dim*(∫ x, g x*ρ x^2 ∂μ)-2/scale*(∫ x, g x*ρ x*grad x ∂μ)) :
    (∫ x in bad, ρ x ∂μ)^2 ≤
      μ.real bad * (2*D*(∫ x, g x*ρ x ∂μ)/(scale*c)) := by
  have hnn : 0 ≤ ∫ x, g x*ρ x^2 ∂μ :=
    integral_nonneg fun x ↦ mul_nonneg (hg x) (sq_nonneg _)
  have hlower : -D*(∫ x, g x*ρ x ∂μ) ≤ ∫ x, g x*ρ x*grad x ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono (hlinear.const_mul (-D)) hgradint
    intro x
    have hh := mul_le_mul_of_nonneg_left (hgrad x) (mul_nonneg (hg x) (hρ x))
    linarith only [hh]
  have hu : (∫ x, (g x+e x)*ρ x^2 ∂μ) ≤ 2*D/scale*(∫ x, g x*ρ x ∂μ) := by
    rw [hid]
    have hh := mul_le_mul_of_nonneg_left hlower (show 0 ≤ 2/scale by positivity)
    have hterm := mul_nonneg hdim hnn
    ring_nf at hh ⊢
    linarith only [hh,hterm]
  have h := bad_probability_squared μ bad hbad ρ (fun x ↦ g x+e x)
    c _ hc hρ (fun x ↦ add_nonneg (hg x) (he x)) hgap hLp hmain hu
  convert h using 1
  ring

end BadPieces
end PL
