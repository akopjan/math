module

public import SkeletonState
public import TangentGeometry
public import SimplicialTube
public import SmoothGlobal

@[expose] public section

open Set
open scoped BigOperators RealInnerProductSpace
namespace PL
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Faithfulness on the simplex, rather than on the entire ambient
space, is sufficient for the chart vertices to be affinely independent.
A signed affine relation is expressed as the difference of two convex
combinations by adding the same positive weights. -/
theorem affineIndependent_chart_of_faithful {ι : Type*} (p : ι → E)
    (hp : AffineIndependent ℝ p) (f : E →ᵃ[ℝ] F)
    (hf : InjOn f (convexHull ℝ (range p))) : AffineIndependent ℝ (f ∘ p) := by
  classical
  rw [affineIndependent_iff]
  intro s w hw hzero i hi
  let c (j : ι) : ℝ := |w j| + 1
  let d := ∑ j ∈ s,c j
  have hc (j : ι) : 0 < c j := by dsimp [c]; positivity
  have hd : 0 < d := Finset.sum_pos (fun j _ => hc j) ⟨i,hi⟩
  let a (j : ι) := (w j+c j)/d
  let b (j : ι) := c j/d
  have ha : ∑ j ∈ s,a j = 1 := by
    simp only [a,← Finset.sum_div,Finset.sum_add_distrib,hw,zero_add]
    exact div_self hd.ne'
  have hb : ∑ j ∈ s,b j = 1 := by
    simp only [b,← Finset.sum_div]
    exact div_self hd.ne'
  have ha' : ∀ j ∈ s, 0 ≤ a j := by
    intro j _
    apply div_nonneg _ hd.le
    dsimp [c]; linarith [neg_abs_le (w j)]
  have hb' : ∀ j ∈ s, 0 ≤ b j := fun j _ => div_nonneg (hc j).le hd.le
  have hrel : ∑ j ∈ s,a j • (f ∘ p) j = ∑ j ∈ s,b j • (f ∘ p) j := by
    calc
      _ = d⁻¹ • (∑ j ∈ s,w j • (f ∘ p) j + ∑ j ∈ s,c j • (f ∘ p) j) := by
        simp only [a,div_eq_inv_mul,mul_smul,add_smul]
        rw [← Finset.smul_sum,Finset.sum_add_distrib]
      _ = _ := by rw [hzero,zero_add]; simp only [b,div_eq_inv_mul,mul_smul,Finset.smul_sum]
  have hA : s.affineCombination ℝ p a ∈ convexHull ℝ (range p) :=
    affineCombination_mem_convexHull ha' ha
  have hB : s.affineCombination ℝ p b ∈ convexHull ℝ (range p) :=
    affineCombination_mem_convexHull hb' hb
  have he : f (s.affineCombination ℝ p a) = f (s.affineCombination ℝ p b) := by
    rw [Finset.map_affineCombination s p a ha f,Finset.map_affineCombination s p b hb f]
    rwa [Finset.affineCombination_eq_linear_combination _ _ _ ha,
      Finset.affineCombination_eq_linear_combination _ _ _ hb]
  have he' := hf hA hB he
  rw [Finset.affineCombination_eq_linear_combination _ _ _ ha,
    Finset.affineCombination_eq_linear_combination _ _ _ hb] at he'
  have h := hp.eq_of_sum_eq_sum (ha.trans hb.symm) he' i hi
  dsimp [a,b] at h
  have hh := (div_left_inj₀ hd.ne').mp h
  linarith

end PL

namespace PL
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A simplex meets the affine span of any subface precisely in that
subface. This uses uniqueness of affine coordinates, not an angle bound. -/
theorem convexHull_mem_affineSpan_subface {ι : Type*} (p : ι → E)
    (hp : AffineIndependent ℝ p) (S : Set ι) (y : E)
    (hy : y ∈ convexHull ℝ (range p)) (hy' : y ∈ affineSpan ℝ (p '' S)) :
    y ∈ convexHull ℝ (p '' S) := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hy
  obtain ⟨t,b,hb,hb1,hby⟩ := hy
  rw [Set.image_eq_range,mem_affineSpan_iff_eq_affineCombination,
    ← Finset.eq_affineCombination_subset_iff_eq_affineCombination_subtype] at hy'
  obtain ⟨s,hs,a,ha,hay⟩ := hy'
  have he := hp.indicator_eq_of_affineCombination_eq s t a b ha hb1 (hay.symm.trans hby.symm)
  have hnon (j : ι) (hj : j ∈ s) : 0 ≤ a j := by
    have h := congrFun he j
    rw [Set.indicator_of_mem (Finset.mem_coe.mpr hj)] at h
    rw [h]
    by_cases h' : j ∈ t
    · rw [Set.indicator_of_mem (Finset.mem_coe.mpr h')]
      exact hb j h'
    · rw [Set.indicator_of_notMem (show j ∉ (t : Set ι) from h')]
  rw [hay,affineCombination_eq_centerMass ha]
  exact s.centerMass_mem_convexHull hnon (ha.symm ▸ zero_lt_one)
    (fun j hj => ⟨j,hs hj,rfl⟩)

/-- If the exterior point is outside the affine hull of the active
marks, there is a linear functional taking value one on every mark
displacement. Its construction is the normal to that affine hull. -/
theorem exists_mark_mass_functional (A : AffineSubspace ℝ E) (p₀ : E)
    (hp₀ : p₀ ∈ A) (y : E) (hy : y ∉ A) :
    ∃ ell : E →ₗ[ℝ] ℝ, ∀ p ∈ A, ell (p-y) = 1 := by
  let q := affineOrthProj A p₀ y
  have hq : q ∈ A := affineOrthProj_mem hp₀ y
  have hneq : q-y ≠ 0 := sub_ne_zero.mpr (fun h => hy (h ▸ hq))
  have hn : 0 < ‖q-y‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hneq)
  let ell : E →ₗ[ℝ] ℝ := (‖q-y‖^2)⁻¹ • (innerSL ℝ (q-y)).toLinearMap
  refine ⟨ell,?_⟩
  intro p hp
  have hdir : p-q ∈ A.direction := AffineSubspace.vsub_mem_direction hp hq
  have horth := affineOrthProj_orth A p₀ y hdir
  have horth' : inner ℝ (q-y) (p-q) = 0 := by
    rw [← neg_sub y q,inner_neg_left,horth,neg_zero]
  change (‖q-y‖^2)⁻¹ * inner ℝ (q-y) (p-y) = 1
  rw [show p-y = (p-q)+(q-y) by abel,inner_add_right,horth',zero_add,real_inner_self_eq_norm_sq]
  exact inv_mul_cancel₀ hn.ne'

/-- The chart of a simplex is affinely independent, even though its
ambient affine map may have a nontrivial kernel. -/
theorem Polyhedron.chart_vertices_independent {n : ℕ} (X : Polyhedron n)
    (σ : X.K.faces) : AffineIndependent ℝ (fun i : σ.val => X.chart σ i.val) := by
  apply affineIndependent_chart_of_faithful (fun i : σ.val => (i.val : PL.𝔼 X.m))
      (X.K.indep σ.property) (X.chart σ)
  simpa [simplex] using X.faithful σ

/-- The actual exterior point in a simplex is not in the affine span
of a processed subface, in that simplex's chart. -/
theorem Polyhedron.chart_not_mem_subface_span {n : ℕ} (X : Polyhedron n)
    (σ : X.K.faces) (τ : Finset (PL.𝔼 X.m)) (hτ : τ ⊆ σ.val)
    (y : PL.𝔼 X.m) (hy : y ∈ simplex σ.val) (hy' : y ∉ simplex τ) :
    X.chart σ y ∉ affineSpan ℝ ((X.chart σ) '' (τ : Set (PL.𝔼 X.m))) := by
  let p : σ.val → PL.𝔼 n := fun i => X.chart σ i.val
  let S : Set σ.val := {i | i.val ∈ τ}
  have hS : p '' S = (X.chart σ) '' (τ : Set (PL.𝔼 X.m)) := by
    ext z
    constructor
    · rintro ⟨i,hi,rfl⟩; exact ⟨i.val,hi,rfl⟩
    · rintro ⟨v,hv,rfl⟩; exact ⟨⟨v,hτ hv⟩,hv,rfl⟩
  have hrange : range p = (X.chart σ) '' (σ.val : Set (PL.𝔼 X.m)) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨i.val,i.property,rfl⟩
    · rintro ⟨v,hv,rfl⟩; exact ⟨⟨v,hv⟩,rfl⟩
  have hconv : X.chart σ y ∈ convexHull ℝ (range p) := by
    rw [hrange,← AffineMap.image_convexHull]
    exact ⟨y,hy,rfl⟩
  intro h
  have hh := convexHull_mem_affineSpan_subface p (X.chart_vertices_independent σ) S _
    hconv (hS ▸ h)
  rw [hS,← AffineMap.image_convexHull] at hh
  obtain ⟨z,hz,hzy⟩ := hh
  have hz' : z ∈ simplex σ.val := convexHull_mono hτ hz
  exact hy' ((X.faithful σ hz' hy hzy) ▸ hz)

end PL

namespace PL

/-- The mass functional in Lemma 2 is supplied by the actual induction
state. Empty active sets need no separating hyperplane. -/
theorem SkeletonState.active_mass_functional {n N : ℕ} {X : Polyhedron n}
    {axis : Option (Finset (PL.𝔼 X.m))} (st : SkeletonState X N axis)
    (σ : X.K.faces) (hσ : σ.val ∉ st.S) (y : PL.𝔼 n) (hy : y ∈ st.extAdm σ) :
    ∃ ell : PL.𝔼 n →ₗ[ℝ] ℝ, ∀ i : Fin st.numMarks,
      (st.marks i).p ∈ simplex σ.val →
      contactDefect X σ (st.extMap σ) (st.marks i) y = 0 →
      ell (X.chart σ (st.marks i).p-y) = 1 := by
  classical
  let I := Finset.univ.filter (fun i : Fin st.numMarks =>
    (st.marks i).p ∈ simplex σ.val ∧ contactDefect X σ (st.extMap σ) (st.marks i) y = 0)
  have hI (i : Fin st.numMarks) : i ∈ I ↔
      (st.marks i).p ∈ simplex σ.val ∧ contactDefect X σ (st.extMap σ) (st.marks i) y = 0 := by simp [I]
  by_cases hne : I.Nonempty
  · obtain ⟨ω,hω,hωσ,hmarks,_⟩ := st.active_in_processed_face σ hσ y hy hne
    have hy' := hy
    rw [st.extAdm_eq σ hσ] at hy'
    obtain ⟨x,hx,rfl⟩ := hy'.2.1
    have hxnot : x ∉ simplex ω := st.extAdm_disjoint_S σ hσ x hx hy ω hω
    have hspan := X.chart_not_mem_subface_span σ ω hωσ.le x hx hxnot
    obtain ⟨v,hv⟩ := X.K.nonempty_of_mem_faces (st.S_sub ω hω)
    let A := affineSpan ℝ ((X.chart σ) '' (ω : Set (PL.𝔼 X.m)))
    have hvA : X.chart σ v ∈ A := subset_affineSpan ℝ _ ⟨v,hv,rfl⟩
    obtain ⟨ell,hell⟩ := exists_mark_mass_functional A _ hvA _ hspan
    refine ⟨ell,fun i hi he => hell _ ?_⟩
    have hm := hmarks i ((hI i).mpr ⟨hi,he⟩)
    exact convexHull_subset_affineSpan _ (by
      rw [← AffineMap.image_convexHull]
      exact ⟨(st.marks i).p,hm,rfl⟩)
  · exact ⟨0,fun i hi he => (hne ⟨i,(hI i).mpr ⟨hi,he⟩⟩).elim⟩

end PL

namespace PL
open Metric Topology

open scoped Classical in
/-- Smooth local marked-join coverage in the actual chart of an
unprocessed face. It applies at regular exterior points in the ambient
interior of the chart simplex. Lower dimensional faces require their
relative affine chart instead. -/
theorem SkeletonState.smooth_local_coverage_interior {n N : ℕ} {X : Polyhedron n}
    {axis : Option (Finset (PL.𝔼 X.m))} (st : SkeletonState X N axis)
    (σ : X.K.faces) (hσ : σ.val ∉ st.S)
    (J : MarkedJoin
      (fun i : {i : Fin st.numMarks // (st.marks i).p ∈ simplex σ.val} =>
        X.chart σ (st.marks i.val).p)
      (fun i : {i : Fin st.numMarks // (st.marks i).p ∈ simplex σ.val} =>
        (st.marks i.val).q)
      (st.extMap σ))
    (hρ : 0 < J.weight none) (hy : J.y ∈ st.extAdm σ)
    (hreg : J.y ∈ regularExterior X axis σ (st.extDom σ))
    (hint : J.y ∈ interior ((X.chart σ) '' (simplex σ.val))) :
    ∃ δ > 0, ∀ x ∈ ball J.point δ,
      ∃ L : MarkedJoin
        (fun i : {i : Fin st.numMarks // (st.marks i).p ∈ simplex σ.val} =>
          X.chart σ (st.marks i.val).p)
        (fun i : {i : Fin st.numMarks // (st.marks i).p ∈ simplex σ.val} =>
          (st.marks i.val).q) (st.extMap σ),
        L.y ∈ st.extAdm σ ∧ 0 < L.weight none ∧ L.point = x := by
  classical
  let U := st.extMap σ
  let A := fderiv ℝ U J.y
  have hregopen := regularExterior_isOpen X axis σ (st.extDom σ) (st.extDom_open σ hσ)
  have hD : HasStrictFDerivAt U A J.y :=
    ((st.extMap_smooth σ hσ).contDiffAt (hregopen.mem_nhds hreg)).hasStrictFDerivAt_fderiv (by norm_num)
  have hyD : J.y ∈ st.extDom σ := st.extAdm_sub σ hσ hy
  obtain ⟨c,hc,hc1,hshort⟩ := st.extMap_strict_short σ hσ
  have hA : ‖A‖ < 1 := by
    apply lt_of_le_of_lt _ hc1
    apply norm_fderiv_le_of_lip' ℝ hc
    filter_upwards [(st.extDom_open σ hσ).mem_nhds hyD] with z hz
    simpa [dist_eq_norm] using hshort z hz J.y hyD
  obtain ⟨ell,hell⟩ := st.active_mass_functional σ hσ J.y hy
  have hcontact (i : {i : Fin st.numMarks // (st.marks i).p ∈ simplex σ.val})
      (h : ‖U J.y-(st.marks i.val).q‖ = ‖J.y-X.chart σ (st.marks i.val).p‖) :
      contactDefect X σ U (st.marks i.val) J.y = 0 := by
    simp [contactDefect,dist_eq_norm,h]
  let I := Finset.univ.filter (fun i : Fin st.numMarks =>
    (st.marks i).p ∈ simplex σ.val ∧ contactDefect X σ U (st.marks i) J.y = 0)
  have hI (i : {i : Fin st.numMarks // (st.marks i).p ∈ simplex σ.val})
      (h : ‖U J.y-(st.marks i.val).q‖ = ‖J.y-X.chart σ (st.marks i.val).p‖) :
      i.val ∈ I := by simp [I,i.property,hcontact i h]
  have hRigid (i j : {i : Fin st.numMarks // (st.marks i).p ∈ simplex σ.val})
      (hi : ‖U J.y-(st.marks i.val).q‖ = ‖J.y-X.chart σ (st.marks i.val).p‖)
      (hj : ‖U J.y-(st.marks j.val).q‖ = ‖J.y-X.chart σ (st.marks j.val).p‖) :
      ‖X.chart σ (st.marks i.val).p-X.chart σ (st.marks j.val).p‖ =
        ‖(st.marks i.val).q-(st.marks j.val).q‖ := by
    obtain ⟨_,_,_,_,h⟩ := st.active_in_processed_face σ hσ J.y hy ⟨i.val,hI i hi⟩
    simpa [dist_eq_norm] using (h i.val (hI i hi) j.val (hI j hj)).symm
  have hO := (st.extDom_open σ hσ).inter
    (isOpen_interior (s := (X.chart σ) '' (simplex σ.val)))
  obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp hO J.y ⟨hyD,hint⟩
  apply J.smooth_local_exists_rigid hρ A hD hA hRigid ell
    (fun i hi => hell i.val i.property (hcontact i hi)) (st.extAdm σ) R hR
  intro z hz hzadm
  have hzb := hball hz
  rw [st.extAdm_eq σ hσ]
  refine ⟨hzb.1,interior_subset hzb.2,?_⟩
  intro i hi
  have h := hzadm ⟨i,hi⟩
  dsimp [contactDefect]
  rw [dist_eq_norm,dist_eq_norm]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2]

end PL
