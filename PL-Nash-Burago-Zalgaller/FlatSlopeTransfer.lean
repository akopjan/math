module

public import Lemma1
public import JoinedSlope

@[expose] public section

noncomputable section
open Matrix
open scoped RealInnerProductSpace
namespace PL

private theorem norm_sq_euclideanLin {n N : ℕ}
    (A : Matrix (Fin N) (Fin n) ℝ) (x : PL.𝔼 n) :
    ‖A.toEuclideanLin x‖^2 = dotProduct (A.mulVec x.ofLp) (A.mulVec x.ofLp) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct,pow_two,Matrix.toLpLin_apply]

private theorem norm_sq_euclidean {n : ℕ} (x : PL.𝔼 n) :
    ‖x‖^2 = dotProduct x.ofLp x.ofLp := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct,pow_two,Matrix.toLpLin_apply]

/-- Matrix columns with orthonormal Gram matrix define a linear isometry
on the Euclidean coordinate spaces used by the flat lemma. -/
def matrix_isometricLinear {n N : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    (hA : Aᵀ*A = 1) : PL.𝔼 n →ₗᵢ[ℝ] PL.𝔼 N where
  toLinearMap := A.toEuclideanLin
  norm_map' x := by
    have hsq : ‖A.toEuclideanLin x‖^2 = ‖x‖^2 := by
      rw [norm_sq_euclideanLin,norm_sq_euclidean]
      rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec,
        hA,Matrix.one_mulVec]
    nlinarith [norm_nonneg (A.toEuclideanLin x), norm_nonneg x]

private theorem euclideanLin_transpose {n N : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) :
    Aᵀ.toEuclideanLin = A.toEuclideanLin.adjoint := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint A

private theorem euclideanLin_inv_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsUnit A) (x : PL.𝔼 n) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin x) = x ∧
      A.toEuclideanLin (A⁻¹.toEuclideanLin x) = x := by
  constructor
  · change (A⁻¹.toEuclideanLin ∘ₗ A.toEuclideanLin) x = x
    rw [← Matrix.toLpLin_mul_same,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hA),Matrix.toLpLin_one]
    rfl
  · change (A.toEuclideanLin ∘ₗ A⁻¹.toEuclideanLin) x = x
    rw [← Matrix.toLpLin_mul_same,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA),Matrix.toLpLin_one]
    rfl

private theorem euclideanLin_bound_of_sq {n N : ℕ}
    (A : Matrix (Fin N) (Fin n) ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x, dotProduct (A.mulVec x) (A.mulVec x) ≤ c^2*dotProduct x x) :
    ∀ x : PL.𝔼 n, ‖A.toEuclideanLin x‖ ≤ c*‖x‖ := by
  intro x
  have hs := h x.ofLp
  rw [← norm_sq_euclideanLin,← norm_sq_euclidean] at hs
  exact le_of_sq_le_sq (by simpa [mul_pow] using hs) (mul_nonneg hc (norm_nonneg _))

/-- Eq. (22), directly with the matrix data and the actual two estimates
returned by the flat lemma. The result is the linear part of the affine
joined formula. No lower eigenvalue condition on H or T is introduced. -/
theorem flat_constraint_joinedSlope {n N j : ℕ}
    (P : PolarData n N) (R : ConstraintData P j)
    (A : Matrix (Fin N) (Fin n) ℝ) (hA : Aᵀ*A = 1)
    (C t : ℝ) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hT : ∀ v, dotProduct (P.T.mulVec v) (P.T.mulVec v) ≤ t^2*dotProduct v v)
    (h6 : ∀ v : Fin n → ℝ,
      Real.sqrt (dotProduct (((A-P.J)*P.T⁻¹).mulVec v) (((A-P.J)*P.T⁻¹).mulVec v)) +
      Real.sqrt (dotProduct ((P.T⁻¹*(1-P.Jᵀ*A)*P.T⁻¹).mulVec v)
        ((P.T⁻¹*(1-P.Jᵀ*A)*P.T⁻¹).mulVec v)) ≤ C*Real.sqrt (dotProduct v v))
    (hD : IsUnit (1-R.Vᵀ*A*R.L))
    (h6D : ∀ v, dotProduct ((R.H*(1-R.Vᵀ*A*R.L)⁻¹*R.H).mulVec v)
      ((R.H*(1-R.Vᵀ*A*R.L)⁻¹*R.H).mulVec v) ≤ C^2*dotProduct v v) :
    let L := matrix_isometricLinear R.L R.hL
    let V := matrix_isometricLinear R.V R.hV
    let a := matrix_isometricLinear A hA
    let J := matrix_isometricLinear P.J P.hJ
    let Dinv := (1-R.Vᵀ*A*R.L)⁻¹.toEuclideanLin
    let K := V.toLinearMap-a.toLinearMap ∘ₗ L.toLinearMap
    let B := (LinearMap.id-K ∘ₗ Dinv ∘ₗ K.adjoint) ∘ₗ a.toLinearMap
    (Dinv ∘ₗ (LinearMap.id-V.toLinearMap.adjoint ∘ₗ a.toLinearMap ∘ₗ L.toLinearMap) = LinearMap.id) ∧
    ((LinearMap.id-V.toLinearMap.adjoint ∘ₗ a.toLinearMap ∘ₗ L.toLinearMap) ∘ₗ Dinv = LinearMap.id) ∧
    ∀ x, ‖B x-J x‖ ≤ (C*t+(C+R.γ)*C*(R.γ+C*t))*‖x‖ := by
  intro L V a J Dinv K B
  have hHunit : IsUnit R.H := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv
    by_contra hne
    have he : R.H.mulVec (u-v) = 0 := by rw [Matrix.mulVec_sub,huv,sub_self]
    have hh := R.hH_pos (u-v) (sub_ne_zero.mpr hne)
    rw [he,dotProduct_zero] at hh
    exact (lt_irrefl _ hh)
  have hDmap : (1-R.Vᵀ*A*R.L).toEuclideanLin =
      LinearMap.id-V.toLinearMap.adjoint ∘ₗ a.toLinearMap ∘ₗ L.toLinearMap := by
    change _ = LinearMap.id-R.V.toEuclideanLin.adjoint ∘ₗ A.toEuclideanLin ∘ₗ R.L.toEuclideanLin
    simp only [map_sub,Matrix.toLpLin_one,Matrix.toLpLin_mul_same,
      euclideanLin_transpose,LinearMap.comp_assoc]
  have h1 : Dinv ∘ₗ (LinearMap.id-V.toLinearMap.adjoint ∘ₗ a.toLinearMap ∘ₗ L.toLinearMap) = LinearMap.id := by
    rw [← hDmap]
    ext x i
    exact congrArg (fun v : PL.𝔼 j => v.ofLp i) (euclideanLin_inv_apply _ hD x).1
  have h2 : (LinearMap.id-V.toLinearMap.adjoint ∘ₗ a.toLinearMap ∘ₗ L.toLinearMap) ∘ₗ Dinv = LinearMap.id := by
    rw [← hDmap]
    ext x i
    exact congrArg (fun v : PL.𝔼 j => v.ofLp i) (euclideanLin_inv_apply _ hD x).2
  refine ⟨h1,h2,?_⟩
  apply joinedSlope_from_eq6 L V a J P.T.toEuclideanLin P.T⁻¹.toEuclideanLin
    R.H.toEuclideanLin R.H⁻¹.toEuclideanLin Dinv
  · rw [← euclideanLin_transpose,P.hT_symm]
  · rw [← euclideanLin_transpose,R.hH_symm]
  · exact fun x => (euclideanLin_inv_apply _ P.T_isUnit x).1
  · exact fun x => (euclideanLin_inv_apply _ P.T_isUnit x).2
  · exact fun x => (euclideanLin_inv_apply _ hHunit x).1
  · exact fun x => (euclideanLin_inv_apply _ hHunit x).2
  · exact hC
  · exact R.hγ_nonneg
  · exact ht
  · exact euclideanLin_bound_of_sq P.T t ht hT
  · intro x
    change ‖P.T.toEuclideanLin (R.L.toEuclideanLin x)‖ = ‖R.H.toEuclideanLin x‖
    rw [← LinearMap.comp_apply,← Matrix.toLpLin_mul_same]
    have hs : ‖(P.T*R.L).toEuclideanLin x‖^2 = ‖R.H.toEuclideanLin x‖^2 := by
      rw [norm_sq_euclideanLin,norm_sq_euclideanLin]
      have hGram : (P.T*R.L)ᵀ*(P.T*R.L) = R.H*R.H := by
        rw [Matrix.transpose_mul,P.hT_symm,R.hH_sq]
        simp only [Matrix.mul_assoc]
      calc
        _ = dotProduct (((P.T*R.L)ᵀ*(P.T*R.L)).mulVec x.ofLp) x.ofLp := by
          rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec]
        _ = dotProduct ((R.H*R.H).mulVec x.ofLp) x.ofLp := by rw [hGram]
        _ = _ := by
          symm
          rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec,R.hH_symm]
    nlinarith [norm_nonneg ((P.T*R.L).toEuclideanLin x),norm_nonneg (R.H.toEuclideanLin x)]
  · intro x
    change ‖A.toEuclideanLin (P.T⁻¹.toEuclideanLin x)-
      P.J.toEuclideanLin (P.T⁻¹.toEuclideanLin x)‖ ≤ _
    have he := h6 x.ofLp
    rw [← norm_sq_euclideanLin ((A-P.J)*P.T⁻¹) x,
      ← norm_sq_euclideanLin (P.T⁻¹*(1-P.Jᵀ*A)*P.T⁻¹) x,
      ← norm_sq_euclidean x] at he
    simp only [Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)] at he
    have hn : ‖((A-P.J)*P.T⁻¹).toEuclideanLin x‖ ≤ C*‖x‖ :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans he
    simpa only [Matrix.toLpLin_mul_same,map_sub,LinearMap.comp_apply,LinearMap.sub_apply] using hn
  · intro x
    have hn := euclideanLin_bound_of_sq ((R.V-P.J*R.L)*R.H⁻¹) R.γ R.hγ_nonneg R.hbound x
    change ‖R.V.toEuclideanLin (R.H⁻¹.toEuclideanLin x)-
      P.J.toEuclideanLin (R.L.toEuclideanLin (R.H⁻¹.toEuclideanLin x))‖ ≤ _
    simpa only [Matrix.toLpLin_mul_same,map_sub,
      LinearMap.comp_apply,LinearMap.sub_apply] using hn
  · intro x
    have he := h6 x.ofLp
    rw [← norm_sq_euclideanLin ((A-P.J)*P.T⁻¹) x,
      ← norm_sq_euclideanLin (P.T⁻¹*(1-P.Jᵀ*A)*P.T⁻¹) x,
      ← norm_sq_euclidean x] at he
    simp only [Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)] at he
    have hn : ‖(P.T⁻¹*(1-P.Jᵀ*A)*P.T⁻¹).toEuclideanLin x‖ ≤ C*‖x‖ :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans he
    change ‖P.T⁻¹.toEuclideanLin (P.T⁻¹.toEuclideanLin x-
      P.J.toEuclideanLin.adjoint (A.toEuclideanLin (P.T⁻¹.toEuclideanLin x)))‖ ≤ _
    simpa only [Matrix.toLpLin_mul_same,map_sub,
      Matrix.toLpLin_one,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
      euclideanLin_transpose] using hn
  · intro x
    have hn := euclideanLin_bound_of_sq (R.H*(1-R.Vᵀ*A*R.L)⁻¹*R.H) C hC h6D x
    simpa only [Dinv,Matrix.toLpLin_mul_same,LinearMap.comp_apply] using hn

end PL
