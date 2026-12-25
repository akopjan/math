module

public import JoinNormalization

@[expose] public section

noncomputable section
open Set Geometry
open scoped BigOperators
namespace PL

/-- A finite rigid representation in the common realization of a
simplex. The target and the weights refer to the very same points.
This is independent of the choice of exterior coordinate chart. -/
structure FaceRigidRepresentation {n N : ℕ} (X : Polyhedron n)
    (σ : X.K.faces) (x : X) (Y : PL.𝔼 N) where
  k : ℕ
  point : Fin k → PL.𝔼 X.m
  image : Fin k → PL.𝔼 N
  weight : Fin k → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i,weight i = 1
  located : ∀ i, point i ∈ simplex σ.val
  source_eq : x.val = ∑ i,weight i • point i
  target_eq : Y = ∑ i,weight i • image i
  rigid : ∀ i j, 0 < weight i → 0 < weight j →
    ‖image i-image j‖ = ‖X.chart σ (point i)-X.chart σ (point j)‖

/-- The comparison to a singleton by the variance identity gives a
barycentric rigidity principle on overlaps. No uniqueness of the
exterior point and no inverse contact matrix is required. -/
theorem FaceRigidRepresentation.agrees {n N : ℕ} {X : Polyhedron n}
    {σ : X.K.faces} {x : X} {Y : PL.𝔼 N}
    (R : FaceRigidRepresentation X σ x Y) (θ : X.K.faces)
    (hx : x.val ∈ simplex σ.val ∩ simplex θ.val)
    (f : PL.𝔼 X.m → PL.𝔼 N)
    (hf : ∀ a ∈ simplex θ.val, ∀ b ∈ simplex θ.val,
      dist (f a) (f b) ≤ dist (X.chart θ a) (X.chart θ b))
    (hagree : ∀ i, 0 < R.weight i → R.point i ∈ simplex θ.val → f (R.point i) = R.image i) :
    Y = f x.val := by
  have hloc (i) (hi : 0 < R.weight i) : R.point i ∈ simplex σ.val ∩ simplex θ.val :=
    positive_weight_mem_common_face X σ θ R.point R.weight R.nonneg R.total R.located
      (R.source_eq ▸ hx) i hi
  let p (i : Fin R.k) := X.chart σ (R.point i)
  have hp : X.chart σ x.val = ∑ i,R.weight i • p i := by
    rw [R.source_eq]
    have h := Finset.map_affineCombination (s := Finset.univ) R.point R.weight R.total (X.chart σ)
    rw [Finset.affineCombination_eq_linear_combination _ _ _ R.total,
      Finset.affineCombination_eq_linear_combination _ _ _ R.total] at h
    exact h
  have hshort (i : Fin R.k) (hi : 0 < R.weight i) :
      ‖R.image i-f x.val‖ ≤ ‖p i-X.chart σ x.val‖ := by
    have h := hf _ (hloc i hi).2 _ hx.2
    rw [hagree i hi (hloc i hi).2,← X.compatible σ θ _ (hloc i hi) _ hx] at h
    simpa [dist_eq_norm,p] using h
  -- The full variance identity is more convenient than choosing a
  -- particular positive summand.
  have hfull := supported_join_identity R.weight (fun _ : Unit => (1:ℝ))
    p (fun _ => X.chart σ x.val) R.image (fun _ => f x.val)
    R.total (by simp) R.nonneg (by simp)
    (fun i j hi hj => (R.rigid i j hi hj).symm) (by intro i j _ _; simp)
  have hnn : 0 ≤ ∑ i, ∑ j : Unit, R.weight i*1*
      (‖p i-X.chart σ x.val‖^2-‖R.image i-f x.val‖^2) := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    by_cases hi : 0 < R.weight i
    · exact mul_nonneg (mul_nonneg (R.nonneg _) zero_le_one)
        (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hshort i hi) 2))
    · simp [le_antisymm (le_of_not_gt hi) (R.nonneg i)]
  simp only [barycenter,Finset.univ_unique,Finset.sum_singleton,one_smul] at hfull
  rw [← hp,← R.target_eq,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_sub] at hfull
  have hn : 0 ≤ -(‖Y-f x.val‖^2) := by
    have hnn' := hnn
    simp only [Finset.univ_unique,Finset.sum_singleton] at hnn'
    exact hnn'.trans_eq hfull.symm
  have hzero : ‖Y-f x.val‖ = 0 := by nlinarith [sq_nonneg ‖Y-f x.val‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Once the simplex formulas agree on overlaps, all the global
continuity and shortness fields of a new state follow at once. -/
theorem Polyhedron.glue_short_faces {n N : ℕ} (X : Polyhedron n)
    (f : X.K.faces → PL.𝔼 X.m → PL.𝔼 N)
    (hshort : ∀ σ, ∀ x ∈ simplex σ.val, ∀ y ∈ simplex σ.val,
      dist (f σ x) (f σ y) ≤ dist (X.chart σ x) (X.chart σ y))
    (hagree : ∀ σ θ, ∀ x ∈ simplex σ.val ∩ simplex θ.val, f σ x = f θ x) :
    ∃ P : C(X, PL.𝔼 N),
      (∀ σ, ∀ x : X, x.val ∈ simplex σ.val → P x = f σ x.val) ∧
      ∀ σ, ∀ x y : X, x.val ∈ simplex σ.val → y.val ∈ simplex σ.val →
        dist (P x) (P y) ≤ dist (X.chart σ x.val) (X.chart σ y.val) := by
  classical
  have hface (x : X) : ∃ σ : X.K.faces, x.val ∈ simplex σ.val := by
    obtain ⟨σ,hσ,hx⟩ := mem_iUnion₂.mp x.property
    exact ⟨⟨σ,hσ⟩,hx⟩
  let P (x : X) := f (hface x).choose x.val
  have heq (σ : X.K.faces) (x : X) (hx : x.val ∈ simplex σ.val) :
      P x = f σ x.val := hagree _ _ _ ⟨(hface x).choose_spec,hx⟩
  have hclosed (σ : X.K.faces) : IsClosed {x : X | x.val ∈ simplex σ.val} :=
    (σ.val.finite_toSet.isCompact_convexHull ℝ).isClosed.preimage continuous_subtype_val
  have hfaceCont (σ : X.K.faces) : ContinuousOn P {x : X | x.val ∈ simplex σ.val} := by
    have hL : LipschitzWith (‖(X.chart σ).linear.toContinuousLinearMap‖₊)
        (X.chart σ : PL.𝔼 X.m → PL.𝔼 n) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      rw [dist_eq_norm,dist_eq_norm]
      have h := (X.chart σ).linear_apply_vsub x y
      change (X.chart σ).linear (x-y) = X.chart σ x-X.chart σ y at h
      rw [← h]
      exact (X.chart σ).linear.toContinuousLinearMap.le_opNorm _
    have hF : LipschitzOnWith (‖(X.chart σ).linear.toContinuousLinearMap‖₊) P
        {x : X | x.val ∈ simplex σ.val} := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro x hx y hy
      rw [heq σ x hx,heq σ y hy]
      exact (hshort σ _ hx _ hy).trans (hL.dist_le_mul _ _)
    exact hF.continuousOn
  haveI : Finite X.K.faces := X.finite.to_subtype
  have hcover : (⋃ σ : X.K.faces, {x : X | x.val ∈ simplex σ.val}) = univ := by
    ext x
    simp only [mem_iUnion,mem_setOf_eq,mem_univ,iff_true]
    exact hface x
  have hP : Continuous P := by
    rw [← continuousOn_univ,← hcover]
    exact (locallyFinite_of_finite _).continuousOn_iUnion hclosed hfaceCont
  exact ⟨⟨P,hP⟩,heq,fun σ x y hx hy => by
    change dist (P x) (P y) ≤ _
    rw [heq σ x hx,heq σ y hy]
    exact hshort σ _ hx _ hy⟩

end PL
