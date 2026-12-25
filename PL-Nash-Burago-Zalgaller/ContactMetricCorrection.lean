module

public import MathlibImports

@[expose] public section

noncomputable section
open scoped BigOperators RealInnerProductSpace
open Set
namespace PL

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- The contact-defect estimate and the cross estimate on the Euclidean
orthogonal complement imply a bound on the full defect form. This is the
pointwise input to the metric correction in A. -/
theorem full_defect_cross_of_contact
    (S : Submodule ℝ E) (A : E →ₗ[ℝ] F) (M : E →ₗ[ℝ] G)
    (hmetric : ∀ a x, inner ℝ (M a) (M x) = inner ℝ a x-inner ℝ (A a) (A x))
    (η : ℝ) (hη : 0 ≤ η)
    (hcontact : ∀ a ∈ S, ‖M a‖ ≤ η*‖a‖)
    (hcross : ∀ a ∈ S, ∀ x ∈ Sᗮ, |inner ℝ (A a) (A x)| ≤ η*‖M a‖*‖x‖) :
    ∀ a ∈ S, ∀ x, |inner ℝ (M a) (M x)| ≤ (2*η)*‖M a‖*‖x‖ := by
  intro a ha x
  let u := S.starProjection x
  let v := Sᗮ.starProjection x
  have huv : u+v = x := S.starProjection_add_starProjection_orthogonal x
  have hu : u ∈ S := S.starProjection_apply_mem x
  have hv : v ∈ Sᗮ := Sᗮ.starProjection_apply_mem x
  have huv0 : inner ℝ a v = 0 := (S.mem_orthogonal v).mp hv a ha
  have hu' : ‖u‖ ≤ ‖x‖ := S.norm_starProjection_apply_le x
  have hv' : ‖v‖ ≤ ‖x‖ := Sᗮ.norm_starProjection_apply_le x
  have h1 : |inner ℝ (M a) (M u)| ≤ η*‖M a‖*‖x‖ := by
    calc
      _ ≤ ‖M a‖*‖M u‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖M a‖*(η*‖u‖) := mul_le_mul_of_nonneg_left (hcontact u hu) (norm_nonneg _)
      _ ≤ ‖M a‖*(η*‖x‖) := by gcongr
      _ = _ := by ring
  have h2 : |inner ℝ (M a) (M v)| ≤ η*‖M a‖*‖x‖ := by
    rw [hmetric,huv0,zero_sub,abs_neg]
    exact (hcross a ha v hv).trans (mul_le_mul_of_nonneg_left hv' (by positivity))
  calc
    _ = |inner ℝ (M a) (M u)+inner ℝ (M a) (M v)| := by rw [← inner_add_right,← map_add,huv]
    _ ≤ |inner ℝ (M a) (M u)|+|inner ℝ (M a) (M v)| := abs_add_le _ _
    _ ≤ _ := (add_le_add h1 h2).trans (by ring_nf; rfl)

/-- One-center metric correction: all the remaining defect except a
controlled part in the contact subspace can be added by a PSD form
annihilating every contact vector. Neither a lower eigenvalue bound nor
a choice of a contact basis is needed. -/
theorem contact_complement_metric_correction
    (S : Submodule ℝ E) (M : E →ₗ[ℝ] G)
    (hM : ∀ x, ‖M x‖ ≤ ‖x‖) (hMinj : Function.Injective M)
    (d ξ : ℝ) (hd : 0 ≤ d) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hcross : ∀ a ∈ S, ∀ x, |inner ℝ (M a) (M x)| ≤ d*‖M a‖*‖x‖) :
    ∃ (k : ℕ) (ell : Fin k → E →L[ℝ] ℝ),
      (∀ a ∈ S, ∀ j, ell j a = 0) ∧
      (∀ x, ξ*‖M x‖^2 ≤ ‖M x‖^2-∑ j,(ell j x)^2) ∧
      (∀ x, x ≠ 0 → 0 < ‖M x‖^2-∑ j,(ell j x)^2) ∧
      (∀ x, ‖M x‖^2-∑ j,(ell j x)^2 ≤ (ξ+d^2)*‖x‖^2) := by
  let W := S.map M
  let P := W.starProjection
  let Q := Wᗮ.starProjection
  have hP (x : E) : ‖P (M x)‖ ≤ d*‖x‖ := by
    have hw : P (M x) ∈ W := W.starProjection_apply_mem _
    obtain ⟨a,ha,he⟩ := Submodule.mem_map.mp hw
    have h := hcross a ha x
    rw [he] at h
    have hin : inner ℝ (P (M x)) (M x) = ‖P (M x)‖^2 := by
      have hh := W.inner_starProjection_left_eq_right (P (M x)) (M x)
      change inner ℝ (W.starProjection (P (M x))) (M x) = inner ℝ (P (M x)) (P (M x)) at hh
      rw [W.starProjection_eq_self_iff.mpr hw,real_inner_self_eq_norm_sq] at hh
      exact hh
    rw [hin,abs_of_nonneg (sq_nonneg _)] at h
    by_cases h0 : ‖P (M x)‖ = 0
    · rw [h0]; positivity
    · have hp : 0 < ‖P (M x)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      apply le_of_mul_le_mul_left _ hp
      nlinarith only [h]
  let k := Module.finrank ℝ G
  let b := stdOrthonormalBasis ℝ G
  let R : E →L[ℝ] G := Real.sqrt (1-ξ) • (Q.comp M.toContinuousLinearMap)
  let ell : Fin k → E →L[ℝ] ℝ := fun j => (innerSL ℝ (b j)).comp R
  have hR (x : E) : R x = Real.sqrt (1-ξ) • Q (M x) := rfl
  have hsum (x : E) : ∑ j, (ell j x)^2 = (1-ξ)*‖Q (M x)‖^2 := by
    have he : ∀ j, ell j x = b.repr (R x) j := by
      intro j
      exact (b.repr_apply_apply (R x) j).symm
    simp_rw [he]
    rw [← EuclideanSpace.real_norm_sq_eq]
    rw [b.repr.norm_map,hR,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,
      Real.sq_sqrt (sub_nonneg.mpr hξ1)]
  have hpy (x : E) : ‖M x‖^2 = ‖P (M x)‖^2+‖Q (M x)‖^2 := by
    exact Submodule.norm_sq_eq_add_norm_sq_starProjection (M x) W
  have hlow x : ξ*‖M x‖^2 ≤ ‖M x‖^2-∑ j,(ell j x)^2 := by
    rw [hsum]
    nlinarith [hpy x,mul_nonneg (sub_nonneg.mpr hξ1) (sq_nonneg ‖P (M x)‖)]
  refine ⟨k,ell,?_,hlow,?_,?_⟩
  · intro a ha j
    have haW : M a ∈ W := Submodule.mem_map.mpr ⟨a,ha,rfl⟩
    have hzero : Q (M a) = 0 := W.starProjection_orthogonal_apply_eq_zero haW
    simp [ell,hR,hzero]
  · intro x hx
    apply lt_of_lt_of_le _ (hlow x)
    exact mul_pos hξ (sq_pos_of_pos (norm_pos_iff.mpr (fun h => hx (hMinj (h.trans M.map_zero.symm)))))
  · intro x
    rw [hsum]
    have hP2 : ‖P (M x)‖^2 ≤ d^2*‖x‖^2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hP x) 2
    have hM2 := pow_le_pow_left₀ (norm_nonneg _) (hM x) 2
    have hQ : ‖Q (M x)‖^2 ≤ ‖M x‖^2 := by linarith [hpy x,sq_nonneg ‖P (M x)‖]
    calc
      _ = ‖P (M x)‖^2+ξ*‖Q (M x)‖^2 := by nlinarith [hpy x]
      _ ≤ d^2*‖x‖^2+ξ*‖x‖^2 :=
        add_le_add hP2 (mul_le_mul_of_nonneg_left (hQ.trans hM2) hξ.le)
      _ = _ := by ring

end PL
