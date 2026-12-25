module

public import SecantGeometry
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section

namespace PL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The positive metric addition (35), expressed using the actual orthogonal
projection onto the complement of the image of the contact plane under M.
This formulation avoids matrix inversion. -/
noncomputable def metricAddition (M : E →L[ℝ] E) (S : Submodule ℝ E)
    [S.HasOrthogonalProjection] (ξ : ℝ) (x : E) : ℝ :=
  (1-ξ)*‖Sᗮ.orthogonalProjectionOnto (M x)‖^2

theorem metricAddition_bounds (M : E →L[ℝ] E) (S : Submodule ℝ E)
    [S.HasOrthogonalProjection] (ξ : ℝ) (_hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) (x : E) :
    0 ≤ metricAddition M S ξ x ∧
      ξ*‖M x‖^2 ≤ ‖M x‖^2-metricAddition M S ξ x := by
  have h := Submodule.norm_sq_eq_add_norm_sq_projection (M x) S
  unfold metricAddition
  constructor
  · exact mul_nonneg (sub_nonneg.mpr hξ') (sq_nonneg _)
  · have hpos := mul_nonneg (sub_nonneg.mpr hξ') (sq_nonneg ‖S.orthogonalProjectionOnto (M x)‖)
    nlinarith only [h, congrArg (fun r : ℝ => ξ*r) h, hpos]

theorem metricAddition_vanishes (M : E →L[ℝ] E) (S : Submodule ℝ E)
    [S.HasOrthogonalProjection] (ξ : ℝ) (x : E) (hx : M x ∈ S) :
    metricAddition M S ξ x = 0 := by
  unfold metricAddition
  rw [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (S.le_orthogonal_orthogonal hx)]
  simp

/-- The residual metric is strictly positive and its upper bound is
controlled by the size of the projection onto the contact subspace. -/
theorem metricAddition_residual (M : E →L[ℝ] E) (S : Submodule ℝ E)
    [S.HasOrthogonalProjection] (ξ c : ℝ) (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (_hc : 0 ≤ c) (hM : Function.Injective M)
    (hn : ∀ x, ‖M x‖ ≤ ‖x‖)
    (hp : ∀ x, ‖S.orthogonalProjectionOnto (M x)‖ ≤ c*‖x‖)
    (x : E) (hx : x ≠ 0) :
    0 < ‖M x‖^2-metricAddition M S ξ x ∧
      ‖M x‖^2-metricAddition M S ξ x ≤ (ξ+c^2)*‖x‖^2 := by
  have hb := (metricAddition_bounds M S ξ hξ.le hξ' x).2
  have hne : M x ≠ 0 := by
    intro he
    apply hx
    apply hM
    simpa using he
  refine ⟨(mul_pos hξ (sq_pos_of_pos (norm_pos_iff.mpr hne))).trans_le hb,?_⟩
  have h := Submodule.norm_sq_eq_add_norm_sq_projection (M x) S
  have h₁ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg (M x)) (hn x) 2) hξ.le
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (hp x) 2
  have h₃ := mul_nonneg hξ.le (sq_nonneg ‖S.orthogonalProjectionOnto (M x)‖)
  unfold metricAddition
  nlinarith only [h,congrArg (fun r : ℝ => ξ*r) h,h₁,h₂,h₃]

end PL
