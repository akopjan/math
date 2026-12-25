module

public import SimplicialTube
public import BrehmExtension
public import ActiveGeometry

@[expose] public section

open Set Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL
noncomputable section

/-- The affine orthogonal projection commutes with an affine isometry
onto the image affine subspace. Surjectivity on the ambient target is
not required. -/
theorem affineOrthProj_map {n N : ℕ}
    (A : AffineSubspace ℝ (PL.𝔼 n)) (p x : PL.𝔼 n) (hp : p ∈ A)
    (L : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N) (hL : Isometry L) :
    L (affineOrthProj A p x) = affineOrthProj (A.map L) (L p) (L x) := by
  let y := affineOrthProj A p x
  let z := affineOrthProj (A.map L) (L p) (L x)
  have hyp : L p ∈ A.map L := AffineSubspace.mem_map_of_mem _ hp
  have hy : y ∈ A := affineOrthProj_mem hp x
  have hy' : L y ∈ A.map L := AffineSubspace.mem_map_of_mem _ hy
  have hz : z ∈ A.map L := affineOrthProj_mem hyp (L x)
  obtain ⟨w,hw,hwz⟩ := AffineSubspace.mem_map.mp hz
  have hdist (a b : PL.𝔼 n) : ‖L a-L b‖ = ‖a-b‖ := by
    simpa [dist_eq_norm] using hL.dist_eq a b
  have hmin : ‖L x-L y‖ ≤ ‖L x-z‖ := by
    rw [← hwz,hdist,hdist]
    exact affineOrthProj_min_dist hp x w hw
  have hpy := affineOrthProj_pythagoras hyp (L x) (L y) hy'
  change ‖L x-L y‖ ^ 2 = ‖L x-z‖ ^ 2+‖z-L y‖ ^ 2 at hpy
  have h0 : ‖z-L y‖ = 0 := by nlinarith [norm_nonneg (L x-L y),norm_nonneg (L x-z),norm_nonneg (z-L y)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm

/-- Two charts on overlapping simplices are related on the overlap
by a Euclidean affine isometry on the entire chart space. -/
theorem Polyhedron.chart_transition_isometry {n : ℕ} (X : Polyhedron n)
    (σ₁ σ₂ : X.K.faces) :
    ∃ L : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 n, Isometry L ∧
      ∀ x ∈ simplex σ₁.val ∩ simplex σ₂.val, L (X.chart σ₁ x) = X.chart σ₂ x := by
  classical
  let D := simplex σ₁.val ∩ simplex σ₂.val
  let C := X.chart σ₁ '' D
  let U (y : PL.𝔼 n) : PL.𝔼 n :=
    if h : y ∈ C then X.chart σ₂ h.choose else 0
  have hU (x : PL.𝔼 X.m) (hx : x ∈ D) : U (X.chart σ₁ x) = X.chart σ₂ x := by
    have h : X.chart σ₁ x ∈ C := mem_image_of_mem _ hx
    rw [show U (X.chart σ₁ x) = X.chart σ₂ h.choose from dif_pos h]
    have he : h.choose = x := X.faithful σ₁ h.choose_spec.1.1 hx.1 h.choose_spec.2
    rw [he]
  have hmetric (y : PL.𝔼 n) (hy : y ∈ C) (z : PL.𝔼 n) (hz : z ∈ C) :
      ‖U y-U z‖ = ‖y-z‖ := by
    obtain ⟨p,hp,rfl⟩ := hy
    obtain ⟨q,hq,rfl⟩ := hz
    rw [hU p hp,hU q hq,← dist_eq_norm,← dist_eq_norm]
    exact (X.compatible σ₁ σ₂ p hp q hq).symm
  obtain ⟨L,hL,hLU⟩ := affine_isometry_of_isometric_set le_rfl U C hmetric
  exact ⟨L,hL,fun x hx => (hLU _ (mem_image_of_mem _ hx)).symm.trans (hU x hx)⟩

/-- For a coface, the longitudinal coordinate is an actual point of the
affine span of the base face in the auxiliary realization. It is unique.
On all shared cofaces this point, as well as the transverse radius,
agrees. This is the common tubular coordinate required in §7. -/
theorem Polyhedron.tube_longitudinal_compatible {n : ℕ} (X : Polyhedron n)
    (τ : X.K.faces) (σ₁ σ₂ : X.K.faces) (h₁ : τ.val ⊆ σ₁.val) (h₂ : τ.val ⊆ σ₂.val)
    (x : PL.𝔼 X.m) (hx₁ : x ∈ simplex σ₁.val) (hx₂ : x ∈ simplex σ₂.val)
    (v : PL.𝔼 X.m) (hv : v ∈ τ.val) :
    let B := affineSpan ℝ (τ.val : Set (PL.𝔼 X.m))
    let A₁ := affineSpan ℝ (X.chart σ₁ '' (τ.val : Set (PL.𝔼 X.m)))
    let A₂ := affineSpan ℝ (X.chart σ₂ '' (τ.val : Set (PL.𝔼 X.m)))
    ∃! t : PL.𝔼 X.m, t ∈ B ∧
      X.chart σ₁ t = affineOrthProj A₁ (X.chart σ₁ v) (X.chart σ₁ x) ∧
      X.chart σ₂ t = affineOrthProj A₂ (X.chart σ₂ v) (X.chart σ₂ x) := by
  intro B A₁ A₂
  obtain ⟨L,hL,hLchart⟩ := X.chart_transition_isometry σ₁ σ₂
  have hτover : (τ.val : Set (PL.𝔼 X.m)) ⊆ simplex σ₁.val ∩ simplex σ₂.val :=
    fun u hu => ⟨subset_convexHull ℝ _ (h₁ hu),subset_convexHull ℝ _ (h₂ hu)⟩
  have hτagree : Set.EqOn (L.comp (X.chart σ₁)) (X.chart σ₂) (τ.val : Set (PL.𝔼 X.m)) :=
    fun u hu => hLchart u (hτover hu)
  have hBagree : Set.EqOn (L.comp (X.chart σ₁)) (X.chart σ₂) B := AffineMap.eqOn_affineSpan hτagree
  have hAmap : A₁.map L = A₂ := by
    dsimp [A₁,A₂]
    rw [AffineSubspace.map_span,Set.image_image]
    congr 1
    exact Set.image_congr (fun u hu => hτagree hu)
  have hBmap : B.map (X.chart σ₁) = A₁ := AffineSubspace.map_span _ _
  have hvA : X.chart σ₁ v ∈ A₁ := subset_affineSpan ℝ _ (mem_image_of_mem _ hv)
  let y := affineOrthProj A₁ (X.chart σ₁ v) (X.chart σ₁ x)
  have hy : y ∈ A₁ := affineOrthProj_mem hvA _
  rw [← hBmap] at hy
  obtain ⟨t,ht,hty⟩ := AffineSubspace.mem_map.mp hy
  have hcomm := affineOrthProj_map A₁ (X.chart σ₁ v) (X.chart σ₁ x) hvA L hL
  rw [hAmap,hLchart v (hτover hv),hLchart x ⟨hx₁,hx₂⟩] at hcomm
  have ht₂ : X.chart σ₂ t = affineOrthProj A₂ (X.chart σ₂ v) (X.chart σ₂ x) := by
    rw [← hBagree ht]
    change L (X.chart σ₁ t) = _
    rw [hty]
    exact hcomm
  refine ⟨t,⟨ht,hty,ht₂⟩,?_⟩
  intro u hu
  -- Faithfulness on the simplex extends to its affine span.
  let p : τ.val → PL.𝔼 X.m := fun i => i.val
  have hp : Set.range p = (τ.val : Set (PL.𝔼 X.m)) := by ext z; simp [p]
  have hInd : AffineIndependent ℝ ((X.chart σ₁) ∘ p) := by
    apply affineIndependent_chart_of_faithful p (X.K.indep τ.property)
    rw [hp]
    exact (X.faithful σ₁).mono (convexHull_mono (Finset.coe_subset.mpr h₁))
  have hrep (z : PL.𝔼 X.m) (hz : z ∈ B) :
      ∃ w : τ.val → ℝ, (∑ i, w i = 1) ∧ Finset.univ.affineCombination ℝ p w = z := by
    change z ∈ affineSpan ℝ (τ.val : Set (PL.𝔼 X.m)) at hz
    rw [← hp,mem_affineSpan_iff_eq_affineCombination] at hz
    obtain ⟨s,w,hs,rfl⟩ := hz
    refine ⟨(s : Set τ.val).indicator w,?_,?_⟩
    · rwa [Finset.sum_indicator_subset _ (Finset.subset_univ s)]
    · exact (Finset.affineCombination_indicator_subset w p (Finset.subset_univ s)).symm
  obtain ⟨a,ha,hea⟩ := hrep u hu.1
  obtain ⟨b,hb,heb⟩ := hrep t ht
  have hEq : X.chart σ₁ u = X.chart σ₁ t := hu.2.1.trans hty.symm
  rw [← hea,← heb,Finset.map_affineCombination (s := Finset.univ) p a ha (X.chart σ₁),Finset.map_affineCombination (s := Finset.univ) p b hb (X.chart σ₁)] at hEq
  have hab := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ _).mp hInd a b ha hb hEq
  rw [← hea,← heb,hab]

end
end PL

namespace PL
noncomputable section

/-- All marks outside a base face have a uniform strict contact reserve
along its compact admissible trace in each incident coface. The reserve
also excludes these marks after small displacements in source and target.
This supplies the inactive-mark part of the thin-tube argument in §7. -/
theorem SkeletonState.off_face_mark_gap {n N : ℕ} {X : Polyhedron n}
    (st : SkeletonState X N) (τ σ : X.K.faces)
    (hσ : σ.val ∉ st.S) (hsub : τ.val ⊆ σ.val)
    (i : Fin st.numMarks) (hi : (st.marks i).p ∈ simplex σ.val)
    (hioff : (st.marks i).p ∉ simplex τ.val) :
    ∃ δ > (0 : ℝ), ∀ x ∈ simplex τ.val, X.chart τ x ∈ st.extAdm τ →
      ∀ (y : PL.𝔼 n) (z : PL.𝔼 N),
        dist y (X.chart σ x) + dist z (st.extMap σ (X.chart σ x)) < δ →
        dist z (st.marks i).q < dist y (X.chart σ (st.marks i).p) := by
  let K : Set (PL.𝔼 X.m) := {x ∈ simplex τ.val | X.chart τ x ∈ st.extAdm τ}
  by_cases hτ : τ.val ∈ st.S
  · refine ⟨1,zero_lt_one,?_⟩
    intro x hx hxadm y z hδ
    have hxσ := convexHull_mono (Finset.coe_subset.mpr hsub) hx
    have hxtr := (st.adm_face_trace σ τ hσ hsub x hx).mpr hxadm
    exact ((st.extAdm_disjoint_S σ hσ x hxσ hxtr τ.val hτ) hx).elim
  have hτnot : τ.val ∉ st.S := hτ
  have hK : IsCompact K := (τ.val.finite_toSet.isCompact_convexHull ℝ).inter_right
    ((st.extAdm_compact τ hτnot).isClosed.preimage (X.chart τ).continuous_of_finiteDimensional)
  have htrace (x : PL.𝔼 X.m) (hx : x ∈ K) : X.chart σ x ∈ st.extAdm σ :=
    (st.adm_face_trace σ τ hσ hsub x hx.1).mpr hx.2
  let P (x : PL.𝔼 X.m) := X.chart σ x
  let Q (x : PL.𝔼 X.m) := st.extMap σ (P x)
  let g (x : PL.𝔼 X.m) := dist (P x) (X.chart σ (st.marks i).p) - dist (Q x) (st.marks i).q
  have hP : Continuous P := (X.chart σ).continuous_of_finiteDimensional
  have hQ : ContinuousOn Q K := by
    have hs : ContinuousOn (st.extMap σ) (st.extDom σ) := (st.extMap_smooth σ hσ).continuousOn
    exact hs.comp hP.continuousOn (fun x hx => st.extAdm_sub σ hσ (htrace x hx))
  have hg : ContinuousOn g K := by
    dsimp [g]
    simp only [dist_eq_norm]
    exact (hP.continuousOn.sub continuousOn_const).norm.sub (hQ.sub continuousOn_const).norm
  have hstrict (x : PL.𝔼 X.m) (hx : x ∈ K) : 0 < g x := by
    have hs := st.active_in_min_face σ τ hσ hsub x hx.1 (htrace x hx) i hi hioff
    change (1/2:ℝ) * (dist (Q x) (st.marks i).q ^ 2 - dist (P x) (X.chart σ (st.marks i).p) ^ 2) < 0 at hs
    change 0 < dist (P x) _ - dist (Q x) _
    by_contra! hn
    nlinarith [dist_nonneg (x := Q x) (y := (st.marks i).q),dist_nonneg (x := P x) (y := X.chart σ (st.marks i).p)]
  by_cases hne : K.Nonempty
  · obtain ⟨x₀,hx₀,hmin⟩ := hK.exists_isMinOn hne hg
    refine ⟨g x₀,hstrict x₀ hx₀,?_⟩
    intro x hx hxadm y z hδ
    have hxK : x ∈ K := ⟨hx,hxadm⟩
    have hmin' : g x₀ ≤ g x := hmin hxK
    have hq := dist_triangle z (Q x) (st.marks i).q
    have hp := dist_triangle (P x) y (X.chart σ (st.marks i).p)
    rw [dist_comm (P x) y] at hp
    change dist y (P x) + dist z (Q x) < g x₀ at hδ
    dsimp [g] at hmin'
    linarith
  · refine ⟨1,zero_lt_one,?_⟩
    intro x hx hxadm y z hδ
    exact (hne ⟨x,hx,hxadm⟩).elim

end
end PL

namespace PL
noncomputable section

/-- A single positive reserve works for every incident coface and all
its marks outside the base face. -/
theorem SkeletonState.uniform_off_face_mark_gap {n N : ℕ} {X : Polyhedron n}
    (st : SkeletonState X N) (τ : X.K.faces) :
    ∃ δ > (0 : ℝ), ∀ (σ : X.K.faces), σ.val ∉ st.S → τ.val ⊆ σ.val →
      ∀ (i : Fin st.numMarks), (st.marks i).p ∈ simplex σ.val →
        (st.marks i).p ∉ simplex τ.val →
      ∀ x ∈ simplex τ.val, X.chart τ x ∈ st.extAdm τ →
      ∀ (y : PL.𝔼 n) (z : PL.𝔼 N),
        dist y (X.chart σ x) + dist z (st.extMap σ (X.chart σ x)) < δ →
        dist z (st.marks i).q < dist y (X.chart σ (st.marks i).p) := by
  classical
  letI : Fintype X.K.faces := X.finite.fintype
  let I := {j : X.K.faces × Fin st.numMarks //
    j.1.val ∉ st.S ∧ τ.val ⊆ j.1.val ∧ (st.marks j.2).p ∈ simplex j.1.val ∧
      (st.marks j.2).p ∉ simplex τ.val}
  letI : Fintype I := Fintype.ofFinite I
  have h (j : I) := st.off_face_mark_gap τ j.val.1 j.property.1 j.property.2.1 j.val.2
    j.property.2.2.1 j.property.2.2.2
  choose δ hδ hgap using h
  by_cases hne : Nonempty I
  · letI := hne
    obtain ⟨j,_,hj⟩ := Finset.exists_min_image (Finset.univ : Finset I) δ Finset.univ_nonempty
    refine ⟨δ j,hδ j,?_⟩
    intro σ hσ hsub i hi hioff x hx hxadm y z hsmall
    let a : I := ⟨(σ,i),hσ,hsub,hi,hioff⟩
    exact hgap a x hx hxadm y z (hsmall.trans_le (hj a (Finset.mem_univ a)))
  · refine ⟨1,zero_lt_one,?_⟩
    intro σ hσ hsub i hi hioff x hx hxadm y z hsmall
    exact (hne ⟨⟨(σ,i),hσ,hsub,hi,hioff⟩⟩).elim

end
end PL
