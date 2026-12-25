module

public import FlatSlopeTransfer
public import SkeletonState

@[expose] public section

noncomputable section
open Matrix
open scoped RealInnerProductSpace
namespace PL

private theorem polar_bridge_norm_sq {n N : ℕ}
    (A : Matrix (Fin N) (Fin n) ℝ) (x : PL.𝔼 n) :
    ‖A.toEuclideanLin x‖^2 = dotProduct (A.mulVec x.ofLp) (A.mulVec x.ofLp) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct,pow_two]

private theorem polar_bridge_adjoint {n N : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) :
    Aᵀ.toEuclideanLin = A.toEuclideanLin.adjoint := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint A

/-- The Cayley defect T used by the flat lemma is uniformly comparable to
the metric defect M, with no lower bound on the stretching. -/
theorem polar_defect_comparison {n N : ℕ} (P : PolarData n N) :
    ∀ x : PL.𝔼 n,
      ‖P.T.toEuclideanLin x‖^2 ≤ 2 * ‖P.M.toEuclideanLin x‖^2 ∧
      ‖P.M.toEuclideanLin x‖^2 ≤ 2 * ‖P.T.toEuclideanLin x‖^2 ∧
      ‖P.M.toEuclideanLin x‖^2 = ‖x‖^2 - ‖P.S.toEuclideanLin x‖^2 := by
  let S := P.S.toEuclideanLin
  let T := P.T.toEuclideanLin
  let M := P.M.toEuclideanLin
  have hSadj : S.adjoint = S := by rw [← polar_bridge_adjoint,P.hS_symm]
  have hTadj : T.adjoint = T := by rw [← polar_bridge_adjoint,P.hT_symm]
  have hMadj : M.adjoint = M := by rw [← polar_bridge_adjoint,P.hM_symm]
  have hSpos (x : PL.𝔼 n) : 0 ≤ inner ℝ x (S x) := by
    by_cases hx : x = 0
    · simp [hx]
    have hne : x.ofLp ≠ 0 := by
      intro h; apply hx; exact WithLp.ofLp_injective 2 h
    have h := (P.hS_pos x.ofLp hne).le
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa [S, dotProduct, mul_comm] using h
  have hSshort (x : PL.𝔼 n) : ‖S x‖ ≤ ‖x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    have hne : x.ofLp ≠ 0 := by
      intro h; apply hx; exact WithLp.ofLp_injective 2 h
    have h := (P.hS_short x.ofLp hne).le
    rw [← polar_bridge_norm_sq] at h
    have hx' : ‖x‖^2 = dotProduct x.ofLp x.ofLp := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct,pow_two]
    rw [← hx'] at h
    exact le_of_sq_le_sq h (norm_nonneg _)
  have hu : IsUnit (1+P.S) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv
    have hz : (1+P.S).mulVec (u-v)=0 := by rw [Matrix.mulVec_sub,huv,sub_self]
    by_contra hne
    have hn := P.hS_pos (u-v) (sub_ne_zero.mpr hne)
    rw [Matrix.add_mulVec,Matrix.one_mulVec] at hz
    have he : P.S.mulVec (u-v) = -(u-v) := eq_neg_of_add_eq_zero_right hz
    rw [he,dotProduct_neg] at hn
    have hnon : 0 ≤ dotProduct (u-v) (u-v) := by
      unfold dotProduct
      exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    linarith
  have hTeq : P.T*P.T*(1+P.S) = (2:ℝ) • (1-P.S) := by
    rw [P.hT_sq,smul_mul_assoc,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),Matrix.mul_one]
  have hcomm : P.T*(1+P.S)=(1+P.S)*P.T := by
    simp [Matrix.mul_add,Matrix.add_mul,P.hST_comm]
  have hGram : ((1+P.S)*P.T)ᵀ*((1+P.S)*P.T) = (2:ℝ) • (P.M*P.M) := by
    rw [Matrix.transpose_mul,Matrix.transpose_add,Matrix.transpose_one,P.hS_symm,P.hT_symm,P.hM_sq]
    calc
      P.T*(1+P.S)*((1+P.S)*P.T)
          = P.T*P.T*(1+P.S)*(1+P.S) := by
            calc
              P.T*(1+P.S)*((1+P.S)*P.T) =
                P.T*(1+P.S)*(P.T*(1+P.S)) := congrArg (fun z => P.T*(1+P.S)*z) hcomm.symm
              _ = P.T*((1+P.S)*P.T)*(1+P.S) := by simp only [Matrix.mul_assoc]
              _ = P.T*P.T*(1+P.S)*(1+P.S) := by rw [← hcomm]; simp only [Matrix.mul_assoc]
      _ = (2:ℝ) • (1-P.S)*(1+P.S) := by rw [hTeq]
      _ = _ := by simp [smul_mul_assoc,sub_mul,Matrix.mul_add]; abel
  intro x
  have hMT : ‖(1+P.S).toEuclideanLin (T x)‖^2 = 2*‖M x‖^2 := by
    rw [← LinearMap.comp_apply,← Matrix.toLpLin_mul_same,polar_bridge_norm_sq,polar_bridge_norm_sq]
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec,hGram,Matrix.smul_mulVec,smul_dotProduct]
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec,P.hM_symm]
    rfl
  have hadd : (1+P.S).toEuclideanLin (T x) = T x + S (T x) := by simp [S,T,Matrix.toLpLin_one]
  have hlow : ‖T x‖^2 ≤ ‖(1+P.S).toEuclideanLin (T x)‖^2 := by
    rw [hadd,norm_add_sq_real]
    nlinarith [hSpos (T x),sq_nonneg ‖S (T x)‖]
  have hup : ‖(1+P.S).toEuclideanLin (T x)‖ ≤ 2*‖T x‖ := by
    rw [hadd]
    linarith [norm_add_le (T x) (S (T x)),hSshort (T x)]
  have hupsq := pow_le_pow_left₀ (norm_nonneg _) hup 2
  have hmetric : ‖M x‖^2 = ‖x‖^2-‖S x‖^2 := by
    rw [polar_bridge_norm_sq,polar_bridge_norm_sq]
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec,P.hM_symm,P.hM_sq,
      Matrix.sub_mulVec,Matrix.one_mulVec,sub_dotProduct]
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec,P.hS_symm]
    have hx' : ‖x‖^2 = dotProduct x.ofLp x.ofLp := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct,pow_two]
    rw [hx']
  exact ⟨by linarith,by nlinarith,hmetric⟩

/-- Relative difference between the derivative and its polar isometry,
in precisely the normalization used in the flat lemma. -/
theorem polar_longitudinal_difference {n N : ℕ} (P : PolarData n N)
    (t : ℝ) (ht : 0 ≤ t)
    (hT : ∀ x : PL.𝔼 n, ‖P.T.toEuclideanLin x‖ ≤ t*‖x‖) :
    ∀ x : PL.𝔼 n, ‖x-P.S.toEuclideanLin x‖ ≤ t*‖P.T.toEuclideanLin x‖ := by
  have hSshort (x : PL.𝔼 n) : ‖P.S.toEuclideanLin x‖ ≤ ‖x‖ := by
    have h := (polar_defect_comparison P x).2.2
    apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith [sq_nonneg ‖P.M.toEuclideanLin x‖]
  have hu : IsUnit (1+P.S) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv
    have hz : (1+P.S).mulVec (u-v)=0 := by rw [Matrix.mulVec_sub,huv,sub_self]
    by_contra hne
    have hn := P.hS_pos (u-v) (sub_ne_zero.mpr hne)
    rw [Matrix.add_mulVec,Matrix.one_mulVec] at hz
    rw [eq_neg_of_add_eq_zero_right hz,dotProduct_neg] at hn
    have hnon : 0 ≤ dotProduct (u-v) (u-v) := by
      unfold dotProduct
      exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    linarith
  have hTeq : P.T*P.T*(1+P.S) = (2:ℝ) • (1-P.S) := by
    rw [P.hT_sq,smul_mul_assoc,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),Matrix.mul_one]
  have hcomm : P.T*(1+P.S)=(1+P.S)*P.T := by
    simp [Matrix.mul_add,Matrix.add_mul,P.hST_comm]
  have heq : (1+P.S)*(P.T*P.T) = (2:ℝ) • (1-P.S) := by
    calc
      (1+P.S)*(P.T*P.T) = ((1+P.S)*P.T)*P.T := by rw [Matrix.mul_assoc]
      _ = (P.T*(1+P.S))*P.T := by rw [hcomm]
      _ = P.T*P.T*(1+P.S) := by rw [Matrix.mul_assoc,← hcomm,← Matrix.mul_assoc]
      _ = _ := hTeq
  intro x
  let y := P.T.toEuclideanLin (P.T.toEuclideanLin x)
  have hy : y+P.S.toEuclideanLin y = (2:ℝ) • (x-P.S.toEuclideanLin x) := by
    have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A.toEuclideanLin x) heq
    simpa only [Matrix.toLpLin_mul_same,LinearMap.comp_apply,map_add,Matrix.toLpLin_one,
      LinearMap.add_apply,LinearMap.id_apply,map_smul,LinearMap.smul_apply,map_sub,LinearMap.sub_apply,y] using h
  have hn := norm_add_le y (P.S.toEuclideanLin y)
  rw [hy,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at hn
  have h1 := hSshort y
  have h2 := hT (P.T.toEuclideanLin x)
  change ‖y‖ ≤ t*‖P.T.toEuclideanLin x‖ at h2
  linarith

/-- Actual inductive contact condition (27) implies the normalized
constraint estimate (5) for the polar frame. -/
theorem polar_contact_relative_bound {n N r : ℕ} (P : PolarData n N)
    (η t : ℝ) (hη : 0 ≤ η) (ht : 0 ≤ t)
    (hT : ∀ x : PL.𝔼 n, ‖P.T.toEuclideanLin x‖ ≤ t*‖x‖)
    (L : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n) (V : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 N)
    (A : PL.𝔼 n →L[ℝ] PL.𝔼 N)
    (hA : ∀ x, A x = P.J.toEuclideanLin (P.S.toEuclideanLin x))
    (hc : DiffContactCond η A L V) :
    ∀ u, ‖V u-P.J.toEuclideanLin (L u)‖ ≤
      (2*η+t)*‖P.T.toEuclideanLin (L u)‖ := by
  intro u
  let J := matrix_isometricLinear P.J P.hJ
  have hD := (polar_defect_comparison P (L u)).2
  have hmetric : ‖u‖^2-‖A (L u)‖^2 = ‖P.M.toEuclideanLin (L u)‖^2 := by
    rw [hA]
    change ‖u‖^2-‖J (P.S.toEuclideanLin (L u))‖^2 = _
    rw [J.norm_map,← L.norm_map u,← hD.2]
  have hM : ‖P.M.toEuclideanLin (L u)‖ ≤ 2*‖P.T.toEuclideanLin (L u)‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [hD.1,sq_nonneg ‖P.T.toEuclideanLin (L u)‖]
  have hV := hc.slope_bound u
  rw [hmetric,← mul_pow] at hV
  have hVo : ‖V u-A (L u)‖ ≤ η*‖P.M.toEuclideanLin (L u)‖ :=
    le_of_sq_le_sq hV (by positivity)
  have hS : ‖A (L u)-J (L u)‖ ≤ t*‖P.T.toEuclideanLin (L u)‖ := by
    rw [hA]
    change ‖J (P.S.toEuclideanLin (L u))-J (L u)‖ ≤ _
    rw [← map_sub,J.norm_map,norm_sub_rev]
    exact polar_longitudinal_difference P t ht hT (L u)
  change ‖V u-J (L u)‖ ≤ _
  calc
    _ ≤ ‖V u-A (L u)‖+‖A (L u)-J (L u)‖ := by
      rw [show V u-J (L u) = (V u-A (L u)) + (A (L u)-J (L u)) by abel]
      exact norm_add_le _ _
    _ ≤ η*(2*‖P.T.toEuclideanLin (L u)‖)+t*‖P.T.toEuclideanLin (L u)‖ :=
      add_le_add (hVo.trans (mul_le_mul_of_nonneg_left hM hη)) hS
    _ = _ := by ring

/-- Small total metric defect supplies a dimension-independent cutoff
for the Cayley defect of the flat lemma. -/
theorem polar_T_bound_of_metric {n N : ℕ} (P : PolarData n N)
    (ζ : ℝ) (hζ : 0 ≤ ζ)
    (hdef : ∀ x : PL.𝔼 n, ‖x‖^2-‖P.S.toEuclideanLin x‖^2 ≤ ζ^2*‖x‖^2) :
    ∀ x : PL.𝔼 n, ‖P.T.toEuclideanLin x‖ ≤ 2*ζ*‖x‖ := by
  intro x
  obtain ⟨h1,_,h2⟩ := polar_defect_comparison P x
  rw [h2] at h1
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow]
  nlinarith [hdef x, mul_nonneg (sq_nonneg ζ) (sq_nonneg ‖x‖)]

/-- Construct the precise ConstraintData structure from (27) and the
polar decomposition. The positive square root of the contact Gram
matrix is obtained by a second use of the checked polar lemma. -/
theorem constraint_of_diffContact {n N r : ℕ} (P : PolarData n N)
    (η t : ℝ) (hη : 0 ≤ η) (ht : 0 ≤ t) (ht1 : t < 1)
    (hT : ∀ x : PL.𝔼 n, ‖P.T.toEuclideanLin x‖ ≤ t*‖x‖)
    (L : Matrix (Fin n) (Fin r) ℝ) (hL : Lᵀ*L=1)
    (V : Matrix (Fin N) (Fin r) ℝ) (hV : Vᵀ*V=1)
    (A : PL.𝔼 n →L[ℝ] PL.𝔼 N)
    (hA : ∀ x, A x = P.J.toEuclideanLin (P.S.toEuclideanLin x))
    (hc : DiffContactCond η A (matrix_isometricLinear L hL) (matrix_isometricLinear V hV)) :
    ∃ R : ConstraintData P r, R.L=L ∧ R.V=V ∧ R.γ=2*η+t := by
  let l := matrix_isometricLinear L hL
  let v := matrix_isometricLinear V hV
  have hLi : Function.Injective L.mulVec := by
    intro a b he
    have h := congrArg Lᵀ.mulVec he
    simpa only [Matrix.mulVec_mulVec,hL,Matrix.one_mulVec] using h
  have hTi : Function.Injective P.T.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr P.T_isUnit
  have hi : Function.Injective (P.T*L).mulVec := by
    intro a b he
    apply hLi
    apply hTi
    simpa only [Matrix.mulVec_mulVec] using he
  have hs : ∀ w : Fin r → ℝ, w ≠ 0 →
      dotProduct ((P.T*L).mulVec w) ((P.T*L).mulVec w) < dotProduct w w := by
    intro w hw
    let x : PL.𝔼 r := WithLp.toLp 2 w
    have hx : x ≠ 0 := by
      intro h; apply hw; exact congrArg WithLp.ofLp h
    have h := hT (l x)
    rw [l.norm_map] at h
    have h' : ‖(P.T*L).toEuclideanLin x‖ < ‖x‖ := by
      rw [Matrix.toLpLin_mul_same,LinearMap.comp_apply]
      exact h.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hx) ht1)
    have hsq := pow_lt_pow_left₀ h' (norm_nonneg _) (by norm_num : 2 ≠ 0)
    rw [polar_bridge_norm_sq,EuclideanSpace.real_norm_sq_eq] at hsq
    simpa [x,dotProduct,pow_two] using hsq
  obtain ⟨Q,hQ⟩ := polar_decomposition_exists (P.T*L) hi hs
  have hGram : Q.S*Q.S = Lᵀ*(P.T*P.T)*L := by
    have hh := congrArg (fun B : Matrix (Fin n) (Fin r) ℝ => Bᵀ*B) hQ
    rw [Matrix.transpose_mul,P.hT_symm,Matrix.transpose_mul,Q.hS_symm] at hh
    simpa only [Matrix.mul_assoc,← Matrix.mul_assoc Q.Jᵀ Q.J Q.S,Q.hJ,Matrix.one_mul] using hh.symm
  have hHunit : IsUnit Q.S := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro a b hab
    by_contra hne
    have he : Q.S.mulVec (a-b)=0 := by rw [Matrix.mulVec_sub,hab,sub_self]
    have h := Q.hS_pos (a-b) (sub_ne_zero.mpr hne)
    rw [he,dotProduct_zero] at h
    exact (lt_irrefl _ h)
  have hn (x : PL.𝔼 r) : ‖Q.S.toEuclideanLin x‖ = ‖P.T.toEuclideanLin (l x)‖ := by
    have he : (P.T*L).toEuclideanLin x = (matrix_isometricLinear Q.J Q.hJ) (Q.S.toEuclideanLin x) := by
      rw [hQ,Matrix.toLpLin_mul_same]; rfl
    rw [← (matrix_isometricLinear Q.J Q.hJ).norm_map (Q.S.toEuclideanLin x),← he,Matrix.toLpLin_mul_same]
    rfl
  refine ⟨⟨L,V,Q.S,2*η+t,hL,hV,Q.hS_symm,Q.hS_pos,hGram,by positivity,?_⟩,rfl,rfl,rfl⟩
  intro w
  let x : PL.𝔼 r := Q.S⁻¹.toEuclideanLin (WithLp.toLp 2 w)
  have hx : Q.S.toEuclideanLin x = WithLp.toLp 2 w := by
    change (Q.S.toEuclideanLin ∘ₗ Q.S⁻¹.toEuclideanLin) _ = _
    rw [← Matrix.toLpLin_mul_same,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hHunit),Matrix.toLpLin_one]
    rfl
  have h := polar_contact_relative_bound P η t hη ht hT l v A hA hc x
  rw [← hn x,hx] at h
  have he : ((V-P.J*L)*Q.S⁻¹).toEuclideanLin (WithLp.toLp 2 w) =
      v x-P.J.toEuclideanLin (l x) := by
    simp only [Matrix.toLpLin_mul_same,map_sub,LinearMap.comp_apply,LinearMap.sub_apply,x]
    rfl
  rw [← he] at h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [polar_bridge_norm_sq,mul_pow,EuclideanSpace.real_norm_sq_eq] at hsq
  simpa [dotProduct,pow_two] using hsq

end PL
