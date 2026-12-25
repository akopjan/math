module

public import WaveFields
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

/-! Pointwise metric split: up to a small error on the face directions, the
defect of the exterior derivative is a finite sum of squares of covectors
annihilating all the contact directions. -/

noncomputable section
open Set
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem gramOp_inner (A : E →L[ℝ] F) (a x : E) : ⟪gramOp A a,x⟫ = ⟪A a,A x⟫ :=
  ContinuousLinearMap.adjoint_inner_left A x (A a)

theorem gramOp_self (A : E →L[ℝ] F) (x : E) : ⟪gramOp A x,x⟫ = ‖A x‖^2 := by
  rw [gramOp_inner,real_inner_self_eq_norm_sq]

theorem continuousOn_gramOp {Y : Type*} [TopologicalSpace Y] {K : Set Y} (A : Y → E →L[ℝ] F)
    (hA : ContinuousOn A K) : ContinuousOn (fun y => gramOp (A y)) K :=
  ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := F)).continuous.comp_continuousOn hA).clm_comp hA

/-- A square root of the metric defect. -/
theorem exists_defect_root (A : E →L[ℝ] F) (hA : ∀ x, ‖A x‖ ≤ ‖x‖) :
    ∃ (m : ℕ) (M : E →ₗ[ℝ] EuclideanSpace ℝ (Fin m)), ∀ a x, ⟪M a,M x⟫ = ⟪a,x⟫-⟪A a,A x⟫ := by
  let R : E →ₗ[ℝ] E := LinearMap.id-(gramOp A).toLinearMap
  have hR (a x) : ⟪R a,x⟫ = ⟪a,x⟫-⟪A a,A x⟫ := by
    change ⟪a-gramOp A a,x⟫ = _
    rw [inner_sub_left,gramOp_inner]
  have hs : R.IsSymmetric := by
    intro a x
    rw [hR,real_inner_comm (R x) a,hR,real_inner_comm a x,real_inner_comm (A a) (A x)]
  let b := hs.eigenvectorBasis (n := Module.finrank ℝ E) rfl
  let l := hs.eigenvalues (n := Module.finrank ℝ E) rfl
  have hb (i) : R (b i) = l i • b i := hs.apply_eigenvectorBasis rfl i
  have hl (i) : 0 ≤ l i := by
    have h1 : ⟪R (b i),b i⟫ = l i := by
      rw [hb,inner_smul_left,real_inner_self_eq_norm_sq,b.orthonormal.1 i]; simp
    rw [← h1,hR,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hA _) 2)
  let M : E →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → ℝ)).symm.toLinearMap ∘ₗ
      LinearMap.pi fun i => Real.sqrt (l i) • (innerSL ℝ (b i)).toLinearMap
  have hM (x i) : M x i = Real.sqrt (l i)*⟪b i,x⟫ := rfl
  refine ⟨_,M,fun a x => ?_⟩
  rw [← hR,PiLp.inner_apply,← b.sum_inner_mul_inner (R a) x]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ⟪R a,b i⟫ = l i*⟪b i,a⟫ := by
    rw [hs a (b i),hb,inner_smul_right,real_inner_comm]
  rw [h1]
  change M x i*M a i = _
  rw [hM,hM]
  have := Real.mul_self_sqrt (hl i)
  linear_combination ⟪b i,x⟫*⟪b i,a⟫*this

/-- The metric split at one point. -/
theorem contact_metric_split (S T : Submodule ℝ E) (hST : S ≤ T) (A : E →L[ℝ] F)
    (hA : ∀ x, x ≠ 0 → ‖A x‖ < ‖x‖) (η ξ : ℝ) (hη : 0 ≤ η) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hcontact : ∀ a ∈ S, ‖a‖^2-‖A a‖^2 ≤ η^2*‖a‖^2)
    (hcross : ∀ a ∈ S, ∀ x ∈ T, (∀ s ∈ S, ⟪s,x⟫ = 0) →
      |⟪A a,A x⟫| ≤ Real.sqrt (‖a‖^2-‖A a‖^2)*(η*‖x‖)) :
    ∃ (k : ℕ) (ell : Fin k → E →L[ℝ] ℝ), (∀ a ∈ S, ∀ j, ell j a = 0) ∧
      (∀ x, x ≠ 0 → ‖A x‖^2+∑ j,(ell j x)^2 < ‖x‖^2) ∧
      ∀ x ∈ T, ‖x‖^2-(‖A x‖^2+∑ j,(ell j x)^2) ≤ (ξ+(2*η)^2)*‖x‖^2 := by
  have hA' (x) : ‖A x‖ ≤ ‖x‖ := by
    by_cases h : x = 0
    · simp [h]
    · exact (hA x h).le
  obtain ⟨m,M,hM⟩ := exists_defect_root A hA'
  have hMn (x) : ‖M x‖^2 = ‖x‖^2-‖A x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,hM,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  have hMs (x) : Real.sqrt (‖x‖^2-‖A x‖^2) = ‖M x‖ := by rw [← hMn,Real.sqrt_sq (norm_nonneg _)]
  have hMle (x) : ‖M x‖ ≤ ‖x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hMn]; linarith [sq_nonneg ‖A x‖]
  have hMc (a) (ha : a ∈ S) : ‖M a‖ ≤ η*‖a‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [hMn,mul_pow]; exact hcontact a ha
  have hX (a) (ha : a ∈ S) (x) (hx : x ∈ T) : |⟪M a,M x⟫| ≤ (2*η)*‖M a‖*‖x‖ := by
    let u := S.starProjection x
    let v := Sᗮ.starProjection x
    have huv : u+v = x := S.starProjection_add_starProjection_orthogonal x
    have hu : u ∈ S := S.starProjection_apply_mem x
    have hv : v ∈ Sᗮ := Sᗮ.starProjection_apply_mem x
    have hvT : v ∈ T := by
      have : v = x-u := by rw [← huv]; abel
      rw [this]; exact T.sub_mem hx (hST hu)
    have hv0 (s) (hs : s ∈ S) : ⟪s,v⟫ = 0 := (S.mem_orthogonal v).mp hv s hs
    have hu' : ‖u‖ ≤ ‖x‖ := S.norm_starProjection_apply_le x
    have hv' : ‖v‖ ≤ ‖x‖ := Sᗮ.norm_starProjection_apply_le x
    have h1 : |⟪M a,M u⟫| ≤ η*‖M a‖*‖x‖ := by
      calc _ ≤ ‖M a‖*‖M u‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖M a‖*(η*‖x‖) := mul_le_mul_of_nonneg_left
          ((hMc u hu).trans (mul_le_mul_of_nonneg_left hu' hη)) (norm_nonneg _)
        _ = _ := by ring
    have h2 : |⟪M a,M v⟫| ≤ η*‖M a‖*‖x‖ := by
      rw [hM,hv0 a ha,zero_sub,abs_neg]
      refine (hcross a ha v hvT hv0).trans ?_
      rw [hMs]
      calc _ ≤ ‖M a‖*(η*‖x‖) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hv' hη) (norm_nonneg _)
        _ = _ := by ring
    calc _ = |⟪M a,M u⟫+⟪M a,M v⟫| := by rw [← inner_add_right,← map_add,huv]
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  let W := S.map M
  let Q := Wᗮ.starProjection
  let P := W.starProjection
  have hP (x) (hx : x ∈ T) : ‖P (M x)‖ ≤ (2*η)*‖x‖ := by
    have hw : P (M x) ∈ W := W.starProjection_apply_mem _
    obtain ⟨a,ha,he⟩ := Submodule.mem_map.mp hw
    have h := hX a ha x hx
    rw [he] at h
    have hin : ⟪P (M x),M x⟫ = ‖P (M x)‖^2 := by
      have hh := W.inner_starProjection_left_eq_right (P (M x)) (M x)
      change ⟪W.starProjection (P (M x)),M x⟫ = ⟪P (M x),P (M x)⟫ at hh
      rw [W.starProjection_eq_self_iff.mpr hw,real_inner_self_eq_norm_sq] at hh
      exact hh
    rw [hin,abs_of_nonneg (sq_nonneg _)] at h
    rcases (norm_nonneg (P (M x))).eq_or_lt with h0 | hp
    · rw [← h0]; positivity
    · apply le_of_mul_le_mul_left _ hp
      nlinarith only [h]
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin m))
  let R : E →L[ℝ] EuclideanSpace ℝ (Fin m) := Real.sqrt (1-ξ) • (Q.comp M.toContinuousLinearMap)
  let ell := fun j => (innerSL ℝ (b j)).comp R
  have hR (x) : R x = Real.sqrt (1-ξ) • Q (M x) := rfl
  have hsum (x) : ∑ j, (ell j x)^2 = (1-ξ)*‖Q (M x)‖^2 := by
    have he : ∀ j, ell j x = b.repr (R x) j := fun j => (b.repr_apply_apply (R x) j).symm
    simp_rw [he]
    rw [← EuclideanSpace.real_norm_sq_eq,b.repr.norm_map,hR,norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (sub_nonneg.mpr hξ1)]
  have hpy (x) : ‖M x‖^2 = ‖P (M x)‖^2+‖Q (M x)‖^2 :=
    Submodule.norm_sq_eq_add_norm_sq_starProjection (M x) W
  refine ⟨_,ell,?_,?_,?_⟩
  · intro a ha j
    have hzero : Q (M a) = 0 :=
      W.starProjection_orthogonal_apply_eq_zero (Submodule.mem_map.mpr ⟨a,ha,rfl⟩)
    change ⟪b j,R a⟫ = 0
    rw [hR,hzero,smul_zero,inner_zero_right]
  · intro x hx
    rw [hsum]
    have h1 : 0 < ‖M x‖^2 := by
      rw [hMn]; have := pow_lt_pow_left₀ (hA x hx) (norm_nonneg _) two_ne_zero; linarith
    have h2 := hpy x
    have h3 := hMn x
    have h4 : (1-ξ)*‖Q (M x)‖^2 ≤ (1-ξ)*‖M x‖^2 :=
      mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖P (M x)‖]) (by linarith)
    have h5 := mul_pos hξ h1
    linarith
  · intro x hx
    rw [hsum]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hP x hx) 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hMle x) 2
    have h3 := hpy x
    have h4 := hMn x
    have h5 : ξ*‖Q (M x)‖^2 ≤ ξ*‖x‖^2 :=
      mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖P (M x)‖]) hξ.le
    rw [mul_pow] at h1
    linarith

/-- A strict quadratic inequality has a uniform gap. -/
theorem quadratic_gap (G : E →L[ℝ] E) (h : ∀ x, x ≠ 0 → ⟪G x,x⟫ < ‖x‖^2) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x, ⟪G x,x⟫ ≤ c*‖x‖^2 := by
  by_cases hE : (Metric.sphere (0:E) 1).Nonempty
  · obtain ⟨u,hu,hmax⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn hE
      (f := fun x => ⟪G x,x⟫) ((G.continuous.inner continuous_id).continuousOn)
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu1
    have h1 := h u hu0
    rw [hu1,one_pow] at h1
    refine ⟨max ⟪G u,u⟫ 0,le_max_right _ _,max_lt h1 one_pos,fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    have hxn := norm_ne_zero_iff.mpr hx
    have h2 : ⟪G (‖x‖⁻¹ • x),‖x‖⁻¹ • x⟫ ≤ ⟪G u,u⟫ :=
      hmax (mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx))
    rw [map_smul,inner_smul_left,inner_smul_right,conj_trivial] at h2
    have h3 : ⟪G x,x⟫ = ‖x‖^2*(‖x‖⁻¹*(‖x‖⁻¹*⟪G x,x⟫)) := by field_simp
    rw [h3,mul_comm]
    exact mul_le_mul_of_nonneg_right (h2.trans (le_max_left _ _)) (sq_nonneg _)
  · refine ⟨0,le_rfl,one_pos,fun x => ?_⟩
    have hx : x = 0 := by
      by_contra hx
      exact hE ⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩
    simp [hx]

theorem quadratic_near (G G' : E →L[ℝ] E) (ε : ℝ) (h : ‖G-G'‖ ≤ ε) (x : E) :
    |⟪G x,x⟫-⟪G' x,x⟫| ≤ ε*‖x‖^2 := by
  rw [← inner_sub_left]
  have h1 : G x-G' x = (G-G') x := rfl
  rw [h1]
  calc _ ≤ ‖(G-G') x‖*‖x‖ := abs_real_inner_le_norm _ _
    _ ≤ (ε*‖x‖)*‖x‖ := mul_le_mul_of_nonneg_right (((G-G').le_opNorm x).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

end PL