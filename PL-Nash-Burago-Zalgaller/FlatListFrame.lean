module

public import FlatContactFrames
public import ActiveFrame

@[expose] public section

/-! Frames prescribed for one list of marks, and the passage of the
joined slope estimate to the limit of the exterior arguments. -/

noncomputable section
open Matrix Set Filter Topology Metric
open scoped RealInnerProductSpace
namespace PL

/-- The fixed part of a contact frame for one rigid list of marks. -/
structure ListFrame {k N : ℕ} {ι : Type*} (p : ι → PL.𝔼 k) (q : ι → PL.𝔼 N)
    (I : Finset ι) where
  i₀ : ι
  mem : i₀ ∈ I
  S : Submodule ℝ (PL.𝔼 k)
  T : S →ₗᵢ[ℝ] PL.𝔼 N
  span_eq : S = Submodule.span ℝ (range fun i : I => p i.val-p i₀)
  map_eq : ∀ i ∈ I, ∃ h : p i-p i₀ ∈ S, T ⟨p i-p i₀,h⟩ = q i-q i₀

namespace ListFrame
variable {k N : ℕ} {ι : Type*} {p : ι → PL.𝔼 k} {q : ι → PL.𝔼 N} {I : Finset ι}

theorem exists_of_rigid (hI : I.Nonempty)
    (hr : ∀ i ∈ I, ∀ j ∈ I, ‖p i-p j‖ = ‖q i-q j‖) : Nonempty (ListFrame p q I) := by
  obtain ⟨i₀,hi₀⟩ := hI
  obtain ⟨T,hT⟩ := exists_isometry_on_span_of_dist
    (fun i : I => p i.val-p i₀) (fun i : I => q i.val-q i₀)
    (fun i => hr _ i.property _ hi₀)
    (fun i j => by
      rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
      exact hr _ i.property _ j.property)
  exact ⟨⟨i₀,hi₀,_,T,rfl,fun i hi => ⟨Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩,hT ⟨i,hi⟩⟩⟩⟩

variable (f : ListFrame p q I)

def rank : ℕ := Module.finrank ℝ f.S+1

def L (y : PL.𝔼 k) : Matrix (Fin k) (Fin f.rank) ℝ :=
  frameMat f.S (stdOrthonormalBasis ℝ f.S) (p f.i₀-y)

def V (Y : PL.𝔼 N) : Matrix (Fin N) (Fin f.rank) ℝ :=
  frameMat (LinearMap.range f.T.toLinearMap)
    ((stdOrthonormalBasis ℝ f.S).map f.T.equivRange) (q f.i₀-Y)

theorem L_gram (y : PL.𝔼 k) (hy : p f.i₀-y ∉ f.S) : (f.L y)ᵀ*f.L y=1 :=
  frameMat_gram _ _ _ hy

theorem V_gram (Y : PL.𝔼 N) (hY : q f.i₀-Y ∉ LinearMap.range f.T.toLinearMap) :
    (f.V Y)ᵀ*f.V Y=1 := frameMat_gram _ _ _ hY

theorem L_continuousAt (y : PL.𝔼 k) (hy : p f.i₀-y ∉ f.S) : ContinuousAt f.L y := by
  have ho : IsOpen (f.S : Set (PL.𝔼 k))ᶜ := f.S.isClosed_of_finiteDimensional.isOpen_compl
  have h := (frameMat_continuousOn f.S (stdOrthonormalBasis ℝ f.S)).continuousAt (ho.mem_nhds hy)
  exact ContinuousAt.comp (f := fun y => p f.i₀-y) h (by fun_prop)

theorem V_continuousAt (Y : PL.𝔼 N) (hY : q f.i₀-Y ∉ LinearMap.range f.T.toLinearMap) :
    ContinuousAt f.V Y := by
  have ho : IsOpen (LinearMap.range f.T.toLinearMap : Set (PL.𝔼 N))ᶜ :=
    (LinearMap.range f.T.toLinearMap).isClosed_of_finiteDimensional.isOpen_compl
  have h := (frameMat_continuousOn (LinearMap.range f.T.toLinearMap)
    ((stdOrthonormalBasis ℝ f.S).map f.T.equivRange)).continuousAt (ho.mem_nhds hY)
  exact ContinuousAt.comp (f := fun Y => q f.i₀-Y) h (by fun_prop)

/-- A functional equal to one on all displacements puts the exterior
point outside the affine span of the marks. -/
theorem not_mem_of_functional (y : PL.𝔼 k) (ell : PL.𝔼 k →ₗ[ℝ] ℝ)
    (h : ∀ i ∈ I, ell (p i-y)=1) : p f.i₀-y ∉ f.S := by
  intro hm
  have hz : f.S ≤ LinearMap.ker ell := by
    conv_lhs => rw [f.span_eq]
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change ell (p i.val-p f.i₀)=0
    have h1 := h _ i.property
    have h2 := h _ f.mem
    rw [map_sub] at h1 h2 ⊢
    linarith
  have h0 : ell (p f.i₀-y)=0 := hz hm
  rw [h _ f.mem] at h0
  exact one_ne_zero h0

theorem contact_inner (y : PL.𝔼 k) (Y : PL.𝔼 N)
    (hc : ∀ i ∈ I, ‖Y-q i‖ = ‖y-p i‖) :
    ∀ s : f.S, inner ℝ (p f.i₀-y) (s : PL.𝔼 k) = inner ℝ (q f.i₀-Y) (f.T s) := by
  have hbase : ‖y-p f.i₀‖ = ‖Y-q f.i₀‖ := (hc _ f.mem).symm
  let a : I → f.S := fun i => ⟨p i.val-p f.i₀,(f.map_eq _ i.property).choose⟩
  have ha (i : I) : f.T (a i) = q i.val-q f.i₀ := (f.map_eq _ i.property).choose_spec
  have hs : Submodule.span ℝ (range a) = ⊤ := by
    apply Submodule.map_injective_of_injective f.S.injective_subtype
    rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype,← range_comp]
    exact f.span_eq.symm
  have h := contact_frame_inner_of_dist f.S f.T a hs (y-p f.i₀) (Y-q f.i₀) hbase (fun i => by
    rw [ha]
    change ‖y-p f.i₀-(p i.val-p f.i₀)‖ = _
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    exact (hc _ i.property).symm)
  intro s
  have hh := h s
  rw [← neg_sub y,← neg_sub Y,inner_neg_left,inner_neg_left,hh]

theorem target_not_mem (y : PL.𝔼 k) (Y : PL.𝔼 N) (hy : p f.i₀-y ∉ f.S)
    (hc : ∀ i ∈ I, ‖Y-q i‖ = ‖y-p i‖) :
    q f.i₀-Y ∉ LinearMap.range f.T.toLinearMap :=
  (frameMat_pair f.S f.T (stdOrthonormalBasis ℝ f.S) _ _ hy
    (by rw [norm_sub_rev,norm_sub_rev (q f.i₀)]; exact (hc _ f.mem).symm)
    (f.contact_inner y Y hc)).1

/-- Coordinates of all displacements in both frames at a contact. -/
theorem coords (y : PL.𝔼 k) (Y : PL.𝔼 N) (hy : p f.i₀-y ∉ f.S)
    (hc : ∀ i ∈ I, ‖Y-q i‖ = ‖y-p i‖) :
    ∃ v : I → PL.𝔼 f.rank,
      (∀ i, (f.L y).toEuclideanLin (v i) = p i.val-y) ∧
      (∀ i, (f.V Y).toEuclideanLin (v i) = q i.val-Y) ∧
      Submodule.span ℝ (range v) = ⊤ ∧
      LinearMap.range (f.L y).toEuclideanLin =
        Submodule.span ℝ {u : PL.𝔼 k | ∃ i ∈ I, u = p i-y} := by
  have hp := (frameMat_pair f.S f.T (stdOrthonormalBasis ℝ f.S) _ _ hy
    (by rw [norm_sub_rev,norm_sub_rev (q f.i₀)]; exact (hc _ f.mem).symm)
    (f.contact_inner y Y hc)).2
  have hex (i : I) : ∃ u : PL.𝔼 f.rank, (f.L y).toEuclideanLin u = p i.val-y ∧
      (f.V Y).toEuclideanLin u = q i.val-Y := by
    obtain ⟨h,ht⟩ := f.map_eq _ i.property
    obtain ⟨u,hu,hu'⟩ := hp 1 ⟨_,h⟩
    refine ⟨u,hu.trans ?_,hu'.trans ?_⟩
    · change (1:ℝ) • (p f.i₀-y)+(p i.val-p f.i₀) = _; module
    · rw [ht]; module
  choose v hv hv' using hex
  have hrange : LinearMap.range (f.L y).toEuclideanLin =
        Submodule.span ℝ {u : PL.𝔼 k | ∃ i ∈ I, u = p i-y} := by
    let W := Submodule.span ℝ {u : PL.𝔼 k | ∃ i ∈ I, u = p i-y}
    apply le_antisymm
    · have hd : p f.i₀-y ∈ W := Submodule.subset_span ⟨_,f.mem,rfl⟩
      have hS : f.S ≤ W := by
        conv_lhs => rw [f.span_eq]
        rw [Submodule.span_le]
        rintro _ ⟨i,rfl⟩
        have h := W.sub_mem (Submodule.subset_span ⟨i.val,i.property,rfl⟩) hd
        change p i.val-p f.i₀ ∈ W
        rwa [sub_sub_sub_cancel_right] at h
      rintro _ ⟨u,rfl⟩
      refine (congrArg (fun z => z ∈ W)
        (frameMat_apply f.S (stdOrthonormalBasis ℝ f.S) (p f.i₀-y) u)).mpr ?_
      apply W.add_mem
      · exact W.smul_mem _ (W.smul_mem _ (W.sub_mem hd (hS (f.S.starProjection_apply_mem _))))
      · exact W.sum_mem fun i _ => W.smul_mem _ (hS (Subtype.property _))
    · rw [Submodule.span_le]
      rintro _ ⟨i,hi,rfl⟩
      exact ⟨v ⟨i,hi⟩,hv ⟨i,hi⟩⟩
  refine ⟨v,hv,hv',?_,hrange⟩
  have hi : Function.Injective (f.L y).toEuclideanLin :=
    (matrix_isometricLinear _ (f.L_gram y hy)).injective
  apply Submodule.map_injective_of_injective hi
  rw [Submodule.map_span,Submodule.map_top,hrange,← range_comp]
  congr 1
  ext u
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,i.property,hv i⟩
  · rintro ⟨i,hi',rfl⟩
    exact ⟨⟨i,hi'⟩,hv ⟨i,hi'⟩⟩

theorem rank_le (y : PL.𝔼 k) (hy : p f.i₀-y ∉ f.S) : 1 ≤ f.rank ∧ f.rank ≤ k := by
  refine ⟨Nat.le_add_left _ _,?_⟩
  have h := LinearMap.finrank_le_finrank_of_injective
    (matrix_isometricLinear _ (f.L_gram y hy)).injective
  simpa using h

end ListFrame

private theorem flat_adjoint {n N : ℕ} (B : Matrix (Fin N) (Fin n) ℝ) :
    Bᵀ.toEuclideanLin = B.toEuclideanLin.adjoint := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint B

private theorem flat_norm_sq {n N : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) (x : PL.𝔼 n) :
    ‖A.toEuclideanLin x‖^2 = dotProduct (A.mulVec x.ofLp) (A.mulVec x.ofLp) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct,pow_two]

private theorem flat_vec_sq {n : ℕ} (x : PL.𝔼 n) : ‖x‖^2 = dotProduct x.ofLp x.ofLp := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct,pow_two]

/-- The slope conclusion of the flat lemma, for `joinedMatrix`. -/
theorem joinedMatrix_slope_of_flat {n N j : ℕ}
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
      ((R.H*(1-R.Vᵀ*A*R.L)⁻¹*R.H).mulVec v) ≤ C^2*dotProduct v v) (x : PL.𝔼 n) :
    ‖(joinedMatrix A R.L R.V).toEuclideanLin x-P.J.toEuclideanLin x‖ ≤
      (C*t+(C+R.γ)*C*(R.γ+C*t))*‖x‖ := by
  have h := (flat_constraint_joinedSlope P R A hA C t hC ht hT h6 hD h6D).2.2 x
  have hK : R.V.toEuclideanLin-A.toEuclideanLin ∘ₗ R.L.toEuclideanLin =
      (R.V-A*R.L).toEuclideanLin := by
    rw [map_sub,Matrix.toLpLin_mul_same]
  have hB : (joinedMatrix A R.L R.V).toEuclideanLin =
      (LinearMap.id-(R.V-A*R.L).toEuclideanLin ∘ₗ (1-R.Vᵀ*A*R.L)⁻¹.toEuclideanLin ∘ₗ
        (R.V-A*R.L).toEuclideanLin.adjoint) ∘ₗ A.toEuclideanLin := by
    rw [← flat_adjoint]
    change ((1-(R.V-A*R.L)*(1-R.Vᵀ*A*R.L)⁻¹*(R.V-A*R.L)ᵀ)*A).toEuclideanLin = _
    rw [Matrix.toLpLin_mul_same,map_sub,Matrix.toLpLin_mul_same,Matrix.toLpLin_mul_same,
      Matrix.toLpLin_one,LinearMap.comp_assoc]
  rw [hB,← hK]
  exact h

/-- The flat piece itself has a small slope error. -/
theorem flat_piece_slope {n N : ℕ} (P : PolarData n N) (A : Matrix (Fin N) (Fin n) ℝ)
    (C t : ℝ) (hC : 0 ≤ C)
    (hT : ∀ x : PL.𝔼 n, ‖P.T.toEuclideanLin x‖ ≤ t*‖x‖)
    (h6 : ∀ v : Fin n → ℝ,
      Real.sqrt (dotProduct (((A-P.J)*P.T⁻¹).mulVec v) (((A-P.J)*P.T⁻¹).mulVec v)) +
      Real.sqrt (dotProduct ((P.T⁻¹*(1-P.Jᵀ*A)*P.T⁻¹).mulVec v)
        ((P.T⁻¹*(1-P.Jᵀ*A)*P.T⁻¹).mulVec v)) ≤ C*Real.sqrt (dotProduct v v))
    (x : PL.𝔼 n) : ‖A.toEuclideanLin x-P.J.toEuclideanLin x‖ ≤ C*t*‖x‖ := by
  let w := P.T.toEuclideanLin x
  have h := h6 w.ofLp
  rw [← flat_norm_sq,← flat_norm_sq,← flat_vec_sq] at h
  simp only [Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)] at h
  have hw : ((A-P.J)*P.T⁻¹).toEuclideanLin w = A.toEuclideanLin x-P.J.toEuclideanLin x := by
    change (((A-P.J)*P.T⁻¹).toEuclideanLin ∘ₗ P.T.toEuclideanLin) x = _
    rw [← Matrix.toLpLin_mul_same,Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp P.T_isUnit),Matrix.mul_one,
      map_sub,LinearMap.sub_apply]
  rw [hw] at h
  calc
    _ ≤ C*‖w‖ := (le_add_of_nonneg_right (norm_nonneg _)).trans h
    _ ≤ C*(t*‖x‖) := mul_le_mul_of_nonneg_left (hT x) hC
    _ = _ := by ring

/-- Uniform invertibility of the correction denominator, in a form
which passes to limits. -/
theorem flat_denominator_lower {n N j : ℕ} (P : PolarData n N) (R : ConstraintData P j)
    (A : Matrix (Fin N) (Fin n) ℝ) (C h : ℝ) (hC : 0 ≤ C) (hh : 0 < h)
    (hT : ∀ x : PL.𝔼 n, h*‖x‖ ≤ ‖P.T.toEuclideanLin x‖)
    (hD : IsUnit (1-R.Vᵀ*A*R.L))
    (h6D : ∀ v, dotProduct ((R.H*(1-R.Vᵀ*A*R.L)⁻¹*R.H).mulVec v)
      ((R.H*(1-R.Vᵀ*A*R.L)⁻¹*R.H).mulVec v) ≤ C^2*dotProduct v v) (u : PL.𝔼 j) :
    h^2*‖u‖ ≤ C*‖(1-R.Vᵀ*A*R.L).toEuclideanLin u‖ := by
  let D := 1-R.Vᵀ*A*R.L
  have hHn (x : PL.𝔼 j) : h*‖x‖ ≤ ‖R.H.toEuclideanLin x‖ := by
    have hs : ‖(P.T*R.L).toEuclideanLin x‖^2 = ‖R.H.toEuclideanLin x‖^2 := by
      rw [flat_norm_sq,flat_norm_sq,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec,R.hH_symm,R.hH_sq,Matrix.transpose_mul,P.hT_symm]
      simp only [Matrix.mul_assoc]
    have he : ‖(P.T*R.L).toEuclideanLin x‖ = ‖R.H.toEuclideanLin x‖ := by
      nlinarith [norm_nonneg ((P.T*R.L).toEuclideanLin x),norm_nonneg (R.H.toEuclideanLin x)]
    rw [← he,Matrix.toLpLin_mul_same,LinearMap.comp_apply]
    have hl := hT (R.L.toEuclideanLin x)
    rwa [show ‖R.L.toEuclideanLin x‖=‖x‖ from (matrix_isometricLinear R.L R.hL).norm_map x] at hl
  have hHunit : IsUnit R.H := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro a b hab
    by_contra hne
    have he : R.H.mulVec (a-b)=0 := by rw [Matrix.mulVec_sub,hab,sub_self]
    have h := R.hH_pos (a-b) (sub_ne_zero.mpr hne)
    rw [he,dotProduct_zero] at h
    exact lt_irrefl _ h
  let w := D.toEuclideanLin u
  let v := R.H⁻¹.toEuclideanLin w
  have hv : R.H.toEuclideanLin v = w := by
    change (R.H.toEuclideanLin ∘ₗ R.H⁻¹.toEuclideanLin) w = w
    rw [← Matrix.toLpLin_mul_same,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hHunit),
      Matrix.toLpLin_one]; rfl
  have he : (R.H*D⁻¹*R.H).toEuclideanLin v = R.H.toEuclideanLin u := by
    rw [Matrix.toLpLin_mul_same,LinearMap.comp_apply,hv,Matrix.toLpLin_mul_same,LinearMap.comp_apply]
    congr 1
    change (D⁻¹.toEuclideanLin ∘ₗ D.toEuclideanLin) u = u
    rw [← Matrix.toLpLin_mul_same,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hD),
      Matrix.toLpLin_one]; rfl
  have hb : ‖R.H.toEuclideanLin u‖ ≤ C*‖v‖ := by
    have hs := h6D v.ofLp
    rw [← flat_norm_sq,← flat_vec_sq] at hs
    change ‖(R.H*D⁻¹*R.H).toEuclideanLin v‖^2 ≤ _ at hs
    rw [he,← mul_pow] at hs
    exact le_of_sq_le_sq hs (mul_nonneg hC (norm_nonneg _))
  have h1 := hHn u
  have h2 := hHn v
  rw [hv] at h2
  calc
    h^2*‖u‖ = h*(h*‖u‖) := by ring
    _ ≤ h*(C*‖v‖) := mul_le_mul_of_nonneg_left (h1.trans hb) hh.le
    _ = C*(h*‖v‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hC

theorem compact_orthonormal_matrices (n N : ℕ) :
    IsCompact {A : Matrix (Fin N) (Fin n) ℝ | Aᵀ*A=1} := by
  have hc : IsCompact (Set.univ.pi fun _ : Fin N => Set.univ.pi fun _ : Fin n => Icc (-1:ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  apply hc.of_isClosed_subset
  · apply isClosed_eq
    · exact continuous_id.matrix_transpose.matrix_mul continuous_id
    · exact continuous_const
  · rintro (A : Matrix (Fin N) (Fin n) ℝ) hA i _ j _
    have h := congrFun (congrFun (show Aᵀ*A=1 from hA) j) j
    rw [Matrix.one_apply_eq,Matrix.mul_apply] at h
    have hs := Finset.single_le_sum (f := fun r => Aᵀ j r*A r j)
      (fun r _ => mul_self_nonneg (A r j)) (Finset.mem_univ i)
    rw [h] at hs
    change A i j*A i j ≤ 1 at hs
    exact abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr hs)

theorem euclideanLin_apply_continuous {a b : ℕ} (u : PL.𝔼 b) :
    Continuous (fun B : Matrix (Fin a) (Fin b) ℝ => B.toEuclideanLin u) := by
  have h : (fun B : Matrix (Fin a) (Fin b) ℝ => B.toEuclideanLin u) =
      fun B => WithLp.toLp 2 (B.mulVec u.ofLp) := by
    funext B
    exact Matrix.toLpLin_apply _ _ _ _
  rw [h]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_id.matrix_mulVec continuous_const)

theorem denominator_tendsto {n N r : ℕ} (A : ℕ → Matrix (Fin N) (Fin n) ℝ)
    (L : ℕ → Matrix (Fin n) (Fin r) ℝ) (V : ℕ → Matrix (Fin N) (Fin r) ℝ)
    (A₀ : Matrix (Fin N) (Fin n) ℝ) (L₀ : Matrix (Fin n) (Fin r) ℝ) (V₀ : Matrix (Fin N) (Fin r) ℝ)
    (hA : Tendsto A atTop (𝓝 A₀)) (hL : Tendsto L atTop (𝓝 L₀)) (hV : Tendsto V atTop (𝓝 V₀)) :
    Tendsto (fun i => 1-(V i)ᵀ*A i*L i) atTop (𝓝 (1-V₀ᵀ*A₀*L₀)) := by
  have e {a b : ℕ} {B : ℕ → Matrix (Fin a) (Fin b) ℝ} {B₀ : Matrix (Fin a) (Fin b) ℝ}
      (hB : Tendsto B atTop (𝓝 B₀)) (i : Fin a) (j : Fin b) :
      Tendsto (fun k => B k i j) atTop (𝓝 (B₀ i j)) :=
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hB) i)) j
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply]
  exact tendsto_const_nhds.sub (tendsto_finsetSum _ fun b _ =>
    (tendsto_finsetSum _ fun a _ => (e hV a i).mul (e hA a b)).mul (e hL b j))

set_option maxHeartbeats 1000000 in
/-- For one fixed list of marks, flat pieces close to a limiting exact
contact admit joined affine extensions with a uniformly small slope
error. The prescribed frame uses the old target, the extension uses
the actual one. -/
theorem ListFrame.limit_extension {k N : ℕ} {ι : Type*} {p : ι → PL.𝔼 k} {q : ι → PL.𝔼 N}
    {I : Finset ι} (f : ListFrame p q I)
    (F : PL.𝔼 k → PL.𝔼 N) (y : ℕ → PL.𝔼 k) (y₀ : PL.𝔼 k)
    (hy : Tendsto y atTop (𝓝 y₀)) (hF : ContinuousAt F y₀)
    (hy₀ : p f.i₀-y₀ ∉ f.S) (hc₀ : ∀ i ∈ I, ‖F y₀-q i‖ = ‖y₀-p i‖)
    (A : ℕ → Matrix (Fin N) (Fin k) ℝ) (hA : ∀ n, (A n)ᵀ*A n=1) (c : ℕ → PL.𝔼 N)
    (hU : Tendsto (fun n => (A n).toEuclideanLin (y n)+c n-F (y n)) atTop (𝓝 0))
    (hc : ∀ n, ∀ i ∈ I, ‖(A n).toEuclideanLin (y n)+c n-q i‖ = ‖y n-p i‖)
    (P : ℕ → PolarData k N) (R : ∀ n, ConstraintData (P n) f.rank)
    (hRL : ∀ n, (R n).L = f.L (y n)) (hRV : ∀ n, (R n).V = f.V (F (y n)))
    (C t γ h : ℝ) (hC : 0 ≤ C) (ht : 0 ≤ t) (hh : 0 < h)
    (hγ : ∀ n, (R n).γ ≤ γ)
    (hT : ∀ n, ∀ x : PL.𝔼 k, ‖(P n).T.toEuclideanLin x‖ ≤ t*‖x‖)
    (hTl : ∀ n, ∀ x : PL.𝔼 k, h*‖x‖ ≤ ‖(P n).T.toEuclideanLin x‖)
    (h6 : ∀ n, ∀ v : Fin k → ℝ,
      Real.sqrt (dotProduct (((A n-(P n).J)*(P n).T⁻¹).mulVec v)
        (((A n-(P n).J)*(P n).T⁻¹).mulVec v)) +
      Real.sqrt (dotProduct (((P n).T⁻¹*(1-(P n).Jᵀ*A n)*(P n).T⁻¹).mulVec v)
        (((P n).T⁻¹*(1-(P n).Jᵀ*A n)*(P n).T⁻¹).mulVec v)) ≤ C*Real.sqrt (dotProduct v v))
    (hD : ∀ n, IsUnit (1-(R n).Vᵀ*A n*(R n).L))
    (h6D : ∀ n, ∀ v, dotProduct (((R n).H*(1-(R n).Vᵀ*A n*(R n).L)⁻¹*(R n).H).mulVec v)
      (((R n).H*(1-(R n).Vᵀ*A n*(R n).L)⁻¹*(R n).H).mulVec v) ≤ C^2*dotProduct v v)
    (J₀ : PL.𝔼 k →ₗᵢ[ℝ] PL.𝔼 N) (δ₀ ε : ℝ) (hδ₀ : 0 ≤ δ₀)
    (hJ : ∀ n, ∀ x, ‖(P n).J.toEuclideanLin x-J₀ x‖ ≤ δ₀*‖x‖)
    (hε : (C*t+(C+γ)*C*(γ+C*t))+δ₀ < ε) :
    ∃ n, ∃ B : PL.𝔼 k →ᵃ[ℝ] PL.𝔼 N, (∀ x, ‖B.linear x-J₀ x‖ ≤ ε*‖x‖) ∧
      (∀ i ∈ I, B (p i)=q i) ∧
      ∀ z, (∀ i ∈ I, ‖(A n).toEuclideanLin z+c n-q i‖ = ‖z-p i‖) →
        B z = (A n).toEuclideanLin z+c n := by
  have : FirstCountableTopology (Matrix (Fin N) (Fin k) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin N → Fin k → ℝ))
  obtain ⟨A₀,_,φ,hφ,hAφ⟩ := (compact_orthonormal_matrices k N).tendsto_subseq hA
  have hφ' := hφ.tendsto_atTop
  have hyφ : Tendsto (y ∘ φ) atTop (𝓝 y₀) := hy.comp hφ'
  have hFy : Tendsto (fun n => F (y n)) atTop (𝓝 (F y₀)) := hF.tendsto.comp hy
  have hY : Tendsto (fun n => (A n).toEuclideanLin (y n)+c n) atTop (𝓝 (F y₀)) := by
    have hh := hU.add hFy
    simpa using hh
  have hV₀ := f.target_not_mem y₀ (F y₀) hy₀ hc₀
  have hLt : Tendsto (fun n => f.L (y (φ n))) atTop (𝓝 (f.L y₀)) :=
    (f.L_continuousAt y₀ hy₀).tendsto.comp hyφ
  have hVt : Tendsto (fun n => f.V (F (y (φ n)))) atTop (𝓝 (f.V (F y₀))) :=
    (f.V_continuousAt _ hV₀).tendsto.comp (hFy.comp hφ')
  have hVt' : Tendsto (fun n => f.V ((A (φ n)).toEuclideanLin (y (φ n))+c (φ n))) atTop
      (𝓝 (f.V (F y₀))) := (f.V_continuousAt _ hV₀).tendsto.comp (hY.comp hφ')
  have hγ0 : 0 ≤ γ := (R 0).hγ_nonneg.trans (hγ 0)
  -- the limiting denominator is invertible
  have hDt : Tendsto (fun n => 1-(f.V (F (y (φ n))))ᵀ*A (φ n)*f.L (y (φ n))) atTop
      (𝓝 (1-(f.V (F y₀))ᵀ*A₀*f.L y₀)) :=
    denominator_tendsto _ _ _ _ _ _ hAφ hLt hVt
  have hD₀ : IsUnit (1-(f.V (F y₀))ᵀ*A₀*f.L y₀) := by
    have hlow (u : PL.𝔼 f.rank) :
        h^2*‖u‖ ≤ C*‖(1-(f.V (F y₀))ᵀ*A₀*f.L y₀).toEuclideanLin u‖ := by
      apply ge_of_tendsto ((((euclideanLin_apply_continuous u).continuousAt.tendsto.comp hDt).norm).const_mul C)
      apply Eventually.of_forall
      intro n
      have hl := flat_denominator_lower (P (φ n)) (R (φ n)) (A (φ n)) C h hC hh
        (hTl _) (hD _) (h6D _) u
      rw [hRL,hRV] at hl
      exact hl
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro a b hab
    have hl := hlow (WithLp.toLp 2 (a-b))
    have hz : (1-(f.V (F y₀))ᵀ*A₀*f.L y₀).toEuclideanLin (WithLp.toLp 2 (a-b)) = 0 := by
      apply WithLp.ofLp_injective 2
      rw [Matrix.toLpLin_apply]
      change (1-(f.V (F y₀))ᵀ*A₀*f.L y₀).mulVec (a-b) = 0
      rw [Matrix.mulVec_sub,hab,sub_self]
    rw [hz,norm_zero,mul_zero] at hl
    have hn : ‖(WithLp.toLp 2 (a-b) : PL.𝔼 f.rank)‖ = 0 := by
      apply le_antisymm _ (norm_nonneg _)
      by_contra hne
      push_neg at hne
      have := mul_pos (sq_pos_of_pos hh) hne
      linarith
    exact sub_eq_zero.mp (congrArg WithLp.ofLp (norm_eq_zero.mp hn))
  let ε₀ := (C*t+(C+γ)*C*(γ+C*t))+δ₀
  have hε₀ : 0 ≤ ε₀ := by positivity
  have hlim : ∀ x : PL.𝔼 k,
      ‖(joinedMatrix A₀ (f.L y₀) (f.V (F y₀))).toEuclideanLin x-J₀ x‖ ≤ ε₀*‖x‖ := by
    intro x
    have hconv := (joinedMatrix_tendsto (A ∘ φ) (fun n => f.L (y (φ n)))
      (fun n => f.V (F (y (φ n)))) A₀ _ _ hAφ hLt hVt hD₀).2
    apply le_of_tendsto (((euclideanLin_apply_continuous x).continuousAt.tendsto.comp hconv).sub_const (J₀ x)).norm
    apply Eventually.of_forall
    intro n
    have hs := joinedMatrix_slope_of_flat (P (φ n)) (R (φ n)) (A (φ n)) (hA _) C t hC ht
      (fun v => by
        have hv := pow_le_pow_left₀ (norm_nonneg _) (hT (φ n) (WithLp.toLp 2 v)) 2
        rw [mul_pow,flat_norm_sq,flat_vec_sq] at hv
        exact hv) (h6 _) (hD _) (h6D _) x
    rw [hRL,hRV] at hs
    have hj := hJ (φ n) x
    have hmono : C*t+(C+(R (φ n)).γ)*C*((R (φ n)).γ+C*t) ≤ C*t+(C+γ)*C*(γ+C*t) := by
      have h0 := (R (φ n)).hγ_nonneg
      have h1 := hγ (φ n)
      gcongr
    calc
      _ ≤ ‖(joinedMatrix (A (φ n)) (f.L (y (φ n))) (f.V (F (y (φ n))))).toEuclideanLin x-
          (P (φ n)).J.toEuclideanLin x‖+‖(P (φ n)).J.toEuclideanLin x-J₀ x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (C*t+(C+γ)*C*(γ+C*t))*‖x‖+δ₀*‖x‖ :=
        add_le_add (hs.trans (mul_le_mul_of_nonneg_right hmono (norm_nonneg _))) hj
      _ = ε₀*‖x‖ := by ring
  have hev := joinedMatrix_eventual_slope (A ∘ φ) (fun n => f.L (y (φ n)))
    (fun n => f.V ((A (φ n)).toEuclideanLin (y (φ n))+c (φ n))) A₀ _ _ hAφ hLt hVt' hD₀
    J₀ ε₀ ε hε hε₀ hlim
  have hout : ∀ᶠ n in atTop, p f.i₀-y (φ n) ∉ f.S := by
    have ho : IsOpen (f.S : Set (PL.𝔼 k))ᶜ := f.S.isClosed_of_finiteDimensional.isOpen_compl
    exact (tendsto_const_nhds.sub hyφ).eventually_mem (ho.mem_nhds hy₀)
  obtain ⟨n,⟨hu,hs⟩,ho⟩ := (hev.and hout).exists
  obtain ⟨v,hv,hv',hspan,_⟩ := f.coords (y (φ n)) _ ho (hc (φ n))
  obtain ⟨B,_,hBl,hBp,hBz⟩ := joinedMatrix_affine_extension (A (φ n)) (hA _)
    (f.L (y (φ n))) (f.L_gram _ ho)
    (f.V ((A (φ n)).toEuclideanLin (y (φ n))+c (φ n)))
    (f.V_gram _ (f.target_not_mem _ _ ho (hc (φ n)))) hu (y (φ n)) (c (φ n))
    (fun i : I => p i.val) (fun i : I => q i.val) v hv hv' hspan
    (fun i => hc _ _ i.property)
  refine ⟨φ n,B,?_,fun i hi => hBp ⟨i,hi⟩,fun z hz => hBz z fun i => hz _ i.property⟩
  intro x
  rw [hBl]
  exact hs x

end PL
