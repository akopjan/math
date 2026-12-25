module

public import MathlibImports

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Topology
namespace PL
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Changing variables in the mollification integral. The Jacobian factor
is exact, with no radial or angular estimate. -/
theorem affine_dilation_integral (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (f φ : E → ℝ) (r : ℝ) (hr : 0 < r) (d : E) :
    (∫ z, φ z * f (r • z+d) ∂μ) =
      (r ^ Module.finrank ℝ E)⁻¹ * ∫ y, φ (r⁻¹ • (y-d)) * f y ∂μ := by
  let H : E → ℝ := fun y => φ (r⁻¹ • (y-d))*f y
  have hH (z : E) : H (r • z+d) = φ z*f (r • z+d) := by
    dsimp [H]
    rw [add_sub_cancel_right,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  calc
    _ = ∫ z, H (r • z+d) ∂μ := integral_congr_ae (Eventually.of_forall fun z => (hH z).symm)
    _ = (r ^ Module.finrank ℝ E)⁻¹ * ∫ y, H (y+d) ∂μ := by
      simpa [smul_eq_mul] using Measure.integral_comp_smul_of_nonneg μ (fun y => H (y+d)) r (hR := hr.le)
    _ = _ := by rw [integral_add_right_eq_self]

/-- Inverse affine trajectory appearing after change of variables. -/
theorem inverse_affine_trajectory_deriv (z d : E) :
    HasDerivAt (fun t : ℝ => (1+t)⁻¹ • (z-t • d)) (-(z+d)) 0 := by
  have ha : HasDerivAt (fun t : ℝ => 1+t) 1 0 := (hasDerivAt_id 0).const_add 1
  have hi := ha.inv (by norm_num : (1+(0:ℝ)) ≠ 0)
  have hb : HasDerivAt (fun t : ℝ => z-t • d) (-d) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const d).const_sub z
  have h := hi.smul hb
  convert h using 1
  simp

/-- The changed-variable derivative implies the derivative of the original
integral, with the exact dimension term. No differentiability of the rough
function in the original integral is needed. -/
theorem affine_dilation_hasDerivAt (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (f φ : E → ℝ) (d : E) (b : ℝ)
    (hb : HasDerivAt (fun t : ℝ => ∫ y, φ ((1+t)⁻¹ • (y-t • d))*f y ∂μ) b 0) :
    HasDerivAt (fun t : ℝ => ∫ z, φ z * f ((1+t) • z+t • d) ∂μ)
      (b - (Module.finrank ℝ E : ℝ)*(∫ y, φ y*f y ∂μ)) 0 := by
  let n := Module.finrank ℝ E
  have hJ : HasDerivAt (fun t : ℝ => ((1+t)^n)⁻¹) (-(n:ℝ)) 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).const_add (1:ℝ)).pow n
    have hi := h.inv (by simp)
    convert hi using 1 <;> simp
    funext t
    rfl
  have h := hJ.mul hb
  have he : (fun t : ℝ => ((1+t)^n)⁻¹ *
      ∫ y, φ ((1+t)⁻¹ • (y-t • d))*f y ∂μ) =ᶠ[𝓝 (0:ℝ)]
      (fun t : ℝ => ∫ z, φ z * f ((1+t) • z+t • d) ∂μ) := by
    filter_upwards [eventually_gt_nhds (show (-1:ℝ) < 0 by norm_num)] with t ht
    exact (affine_dilation_integral μ f φ (1+t) (by linarith) (t • d)).symm
  have h' := h.congr_of_eventuallyEq he.symm
  simpa [n,sub_eq_add_neg,add_comm,mul_comm,neg_mul] using h'

/-- Equality of the two differentiated expressions whenever the original
integral has also been differentiated by a pointwise argument. -/
theorem affine_dilation_derivative_identity (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (f φ : E → ℝ) (d : E) (a b : ℝ)
    (ha : HasDerivAt (fun t : ℝ => ∫ z, φ z * f ((1+t) • z+t • d) ∂μ) a 0)
    (hb : HasDerivAt (fun t : ℝ => ∫ y, φ ((1+t)⁻¹ • (y-t • d))*f y ∂μ) b 0) :
    a = b - (Module.finrank ℝ E : ℝ)*(∫ y, φ y*f y ∂μ) :=
  ha.unique (affine_dilation_hasDerivAt μ f φ d b hb)

/-- Differentiate the transformed smooth kernel under the integral. The
domination premises are the ordinary local integrable Lipschitz bounds of
the parametric-integral theorem; they do not require smoothness of f. -/
theorem transformed_kernel_average_deriv (μ : Measure E)
    (f φ : E → ℝ) (D : E → E →L[ℝ] ℝ) (d : E)
    (hφ : ∀ z, HasFDerivAt φ (D z) z)
    (s : Set ℝ) (hs : s ∈ 𝓝 (0:ℝ)) (bound : E → ℝ)
    (hFmeas : ∀ᶠ t in 𝓝 (0:ℝ),
      AEStronglyMeasurable (fun y => φ ((1+t)⁻¹ • (y-t • d))*f y) μ)
    (hFint : Integrable (fun y => φ y*f y) μ)
    (hDmeas : AEStronglyMeasurable (fun y => -(D y (y+d))*f y) μ)
    (hLip : ∀ᵐ y ∂μ, LipschitzOnWith (Real.nnabs (bound y))
      (fun t : ℝ => φ ((1+t)⁻¹ • (y-t • d))*f y) s)
    (hbound : Integrable bound μ) :
    HasDerivAt (fun t : ℝ => ∫ y, φ ((1+t)⁻¹ • (y-t • d))*f y ∂μ)
      (∫ y, -(D y (y+d))*f y ∂μ) 0 := by
  have hdiff (y : E) : HasDerivAt (fun t : ℝ => φ ((1+t)⁻¹ • (y-t • d))*f y)
      (-(D y (y+d))*f y) 0 := by
    have hφ' : HasFDerivAt φ (D y) ((1+(0:ℝ))⁻¹ • (y-(0:ℝ) • d)) := by
      simpa using hφ y
    have h := (hφ'.comp_hasDerivAt 0 (inverse_affine_trajectory_deriv y d)).mul_const (f y)
    simpa [Function.comp_def] using h
  exact (hasDerivAt_integral_of_dominated_loc_of_lip hs hFmeas
    (by simpa using hFint) hDmeas hLip hbound (Eventually.of_forall hdiff)).2

end PL
