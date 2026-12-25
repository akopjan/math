module

public import TransverseFan
public import ConeCancellation

@[expose] public section

open Set Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL
noncomputable section

/-- A single lower secant constant works on the entire compact
admissible trace of a base face lying in its relative interior.
This is the uniform version of the incident fan estimate required
before changing the transverse formula in §7. -/
theorem SkeletonState.uniform_incident_secant_lower_on_face {n N : ℕ} {X : Polyhedron n}
    (st : SkeletonState X N) (τ : X.K.faces) (hτ : τ.val ∉ st.S)
    (hrel : ∀ x ∈ simplex τ.val, X.chart τ x ∈ st.extAdm τ →
      x ∈ intrinsicInterior ℝ (simplex τ.val)) :
    ∃ c > (0 : ℝ), ∀ x ∈ simplex τ.val, X.chart τ x ∈ st.extAdm τ →
      ∀ σ θ : X.K.faces, σ.val ∉ st.S → θ.val ∉ st.S →
      τ.val ⊆ σ.val → τ.val ⊆ θ.val →
      ∀ u ∈ tangentSector σ.val x, ∀ v ∈ tangentSector θ.val x,
      c * ‖u-v‖ ≤
        ‖fderiv ℝ (st.extMap σ) (X.chart σ x) ((X.chart σ).linear u) -
          fderiv ℝ (st.extMap θ) (X.chart θ x) ((X.chart θ).linear v)‖ := by
  classical
  let K : Set (PL.𝔼 X.m) := {x ∈ simplex τ.val | X.chart τ x ∈ st.extAdm τ}
  have hK : IsCompact K := (τ.val.finite_toSet.isCompact_convexHull ℝ).inter_right
    ((st.extAdm_compact τ hτ).isClosed.preimage (X.chart τ).continuous_of_finiteDimensional)
  by_cases hne : K.Nonempty
  · obtain ⟨x₀,hx₀⟩ := hne
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    letI : Fintype X.K.faces := X.finite.fintype
    let I := {σ : X.K.faces // σ.val ∉ st.S ∧ τ.val ⊆ σ.val}
    letI : Fintype I := Fintype.ofFinite I
    let p (σ : I) (v : σ.val.val) : PL.𝔼 X.m := v.val-x₀
    let A (σ : I) (x : K) : PL.𝔼 X.m →L[ℝ] PL.𝔼 N :=
      (fderiv ℝ (st.extMap σ.val) (X.chart σ.val x.val)).comp
        (X.chart σ.val).linear.toContinuousLinearMap
    have hxσ (σ : I) (x : K) : x.val ∈ simplex σ.val.val :=
      convexHull_mono (Finset.coe_subset.mpr σ.property.2) x.property.1
    have hadm (σ : I) (x : K) : X.chart σ.val x.val ∈ st.extAdm σ.val :=
      (st.adm_face_trace σ.val τ σ.property.1 σ.property.2 x.val x.property.1).mpr x.property.2
    have hreg (σ : I) (x : K) : X.chart σ.val x.val ∈ regularExterior X none σ.val (st.extDom σ.val) :=
      st.extAdm_sub σ.val σ.property.1 (hadm σ x)
    have hcone (σ : I) (x : K) : tangentSector σ.val.val x.val = polyhedralCone (p σ) := by
      rw [tangentSector_eq_of_same_relative_face τ.val σ.val.val σ.property.2 x.val x₀
        (hrel x.val x.property.1 x.property.2) (hrel x₀ hx₀.1 hx₀.2)]
      exact tangentSector_eq_cone σ.val.val x₀ (hxσ σ ⟨x₀,hx₀⟩)
    have hA (σ : I) : Continuous (A σ) := by
      have hc : ContDiffOn ℝ 2 (st.extMap σ.val) (st.extDom σ.val) :=
        st.extMap_smooth σ.val σ.property.1
      have hF := hc.continuousOn_fderiv_of_isOpen (st.extDom_open σ.val σ.property.1) (by norm_num)
      have hchart : Continuous (fun x : K => X.chart σ.val x.val) :=
        (X.chart σ.val).continuous_of_finiteDimensional.comp continuous_subtypeVal
      exact (hF.comp_continuous hchart (fun x => st.extAdm_sub σ.val σ.property.1 (hadm σ x))).clm_comp continuous_const
    have hag (σ θ : I) (x : K) :
        Set.EqOn (A σ x) (A θ x) (polyhedralCone (p σ) ∩ polyhedralCone (p θ)) := by
      intro u hu
      exact st.incident_deriv_agree σ.val θ.val σ.property.1 θ.property.1 x.val
        (hxσ σ x) (hxσ θ x) (hreg σ x) (hreg θ x) u
        ((hcone σ x).symm ▸ hu.1) ((hcone θ x).symm ▸ hu.2)
    have hpoint (σ θ : I) (x : K) : ∃ c > (0 : ℝ),
        ∀ u ∈ polyhedralCone (p σ), ∀ v ∈ polyhedralCone (p θ),
          c*‖u-v‖ ≤ ‖A σ x u-A θ x v‖ := by
      obtain ⟨c,hc,hl⟩ := st.incident_secant_lower x.val
      exact ⟨c,hc,fun u hu v hv => hl σ.val θ.val σ.property.1 θ.property.1
        (hxσ σ x) (hxσ θ x) (hadm σ x) (hadm θ x) (hreg σ x) (hreg θ x)
        u ((hcone σ x).symm ▸ hu) v ((hcone θ x).symm ▸ hv)⟩
    have hpair (j : I × I) := compact_pair_secant_lower (p j.1) (p j.2) (A j.1) (A j.2)
      (hA j.1) (hA j.2) (hag j.1 j.2) (hpoint j.1 j.2)
    choose c hc hlow using hpair
    have hI : Nonempty I := ⟨⟨τ,hτ,Subset.rfl⟩⟩
    letI : Nonempty I := hI
    obtain ⟨j,_,hj⟩ := Finset.exists_min_image (Finset.univ : Finset (I × I)) c Finset.univ_nonempty
    refine ⟨c j,hc j,?_⟩
    intro x hx hxa σ θ hσ hθ hs ht u hu v hv
    let y : K := ⟨x,hx,hxa⟩
    let a : I := ⟨σ,hσ,hs⟩
    let b : I := ⟨θ,hθ,ht⟩
    exact (mul_le_mul_of_nonneg_right (hj (a,b) (Finset.mem_univ _)) (norm_nonneg _)).trans
      (hlow (a,b) y u ((hcone a y) ▸ hu) v ((hcone b y) ▸ hv))
  · refine ⟨1,zero_lt_one,?_⟩
    intro x hx hxa
    exact (hne ⟨x,hx,hxa⟩).elim

end
end PL

namespace PL
noncomputable section

/-- A convex combination using every vertex with positive weight lies
in the relative interior. No affine-independence assumption is needed. -/
theorem positive_weights_intrinsicInterior {m : ℕ} (τ : Finset (PL.𝔼 m))
    (hne : τ.Nonempty) (w : PL.𝔼 m → ℝ) (hw : ∀ v ∈ τ, 0 < w v)
    (hsum : ∑ v ∈ τ, w v = 1) :
    ∑ v ∈ τ, w v • v ∈ intrinsicInterior ℝ (simplex τ) := by
  classical
  have hconv : Convex ℝ (simplex τ) := convex_convexHull ℝ _
  obtain ⟨y,hy⟩ := Set.Nonempty.intrinsicInterior hconv (convexHull_nonempty_iff.mpr hne)
  obtain ⟨b,hb,hbs,hby⟩ := Finset.mem_convexHull'.mp (intrinsicInterior_subset hy)
  obtain ⟨v₀,hv₀,hmin⟩ := Finset.exists_min_image τ w hne
  let t := min 1 (w v₀)/2
  have ht : 0 < t := div_pos (lt_min zero_lt_one (hw _ hv₀)) (by norm_num)
  have ht1 : t < 1 := by dsimp [t]; linarith [min_le_left (1:ℝ) (w v₀)]
  have htw (v) (hv : v ∈ τ) : t ≤ w v := by
    have hm := hmin v hv
    dsimp [t]
    linarith [min_le_right (1:ℝ) (w v₀),hw v₀ hv₀]
  let a (v : PL.𝔼 m) := (w v-t*b v)/(1-t)
  have ha (v) (hv : v ∈ τ) : 0 ≤ a v := by
    have hbi : b v ≤ 1 := hbs ▸ Finset.single_le_sum (f := b) hb hv
    apply div_nonneg _ (sub_nonneg.mpr ht1.le)
    exact sub_nonneg.mpr ((mul_le_of_le_one_right ht.le hbi).trans (htw v hv))
  have has : ∑ v ∈ τ, a v = 1 := by
    dsimp [a]
    rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,hsum,hbs,mul_one]
    exact div_self (by linarith)
  let z := ∑ v ∈ τ, a v • v
  have hz : z ∈ simplex τ := Finset.mem_convexHull'.mpr ⟨a,ha,has,rfl⟩
  have hscale (v : PL.𝔼 m) : (1-t)*a v = w v-t*b v := by
    dsimp [a]
    field_simp [show 1-t ≠ 0 by linarith]
  have he : t • y + (1-t) • z = ∑ v ∈ τ, w v • v := by
    rw [← hby]
    dsimp [z]
    simp_rw [Finset.smul_sum,smul_smul,hscale,← Finset.sum_add_distrib,← add_smul]
    apply Finset.sum_congr rfl
    intro v _
    congr 1
    ring
  apply hconv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hy
    (subset_intrinsicClosure hz)
  exact ⟨t,1-t,ht,sub_pos.mpr ht1,by ring,he⟩

/-- If all proper faces are processed, the admissible trace avoids the
boundary of the current face, hence lies in its relative interior. -/
theorem SkeletonState.admissible_trace_relativeInterior {n N : ℕ} {X : Polyhedron n}
    (st : SkeletonState X N) (τ : X.K.faces) (hτ : τ.val ∉ st.S)
    (hbdry : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ st.S)
    (x : PL.𝔼 X.m) (hx : x ∈ simplex τ.val) (hxa : X.chart τ x ∈ st.extAdm τ) :
    x ∈ intrinsicInterior ℝ (simplex τ.val) := by
  classical
  obtain ⟨w,hw,hs,he⟩ := Finset.mem_convexHull'.mp hx
  have hpos (v) (hv : v ∈ τ.val) : 0 < w v := by
    by_contra! hn
    have hvw : w v = 0 := le_antisymm hn (hw v hv)
    let ω := τ.val.erase v
    have hsω : ∑ i ∈ ω, w i = 1 := by
      have h := Finset.sum_erase_add τ.val w hv
      change (∑ i ∈ ω, w i)+w v = ∑ i ∈ τ.val, w i at h
      rw [hvw,add_zero,hs] at h
      exact h
    have heω : ∑ i ∈ ω, w i • i = x := by
      have h := Finset.sum_erase_add τ.val (fun i => w i • i) hv
      change (∑ i ∈ ω, w i • i)+w v • v = ∑ i ∈ τ.val, w i • i at h
      rw [hvw,zero_smul,add_zero,he] at h
      exact h
    have hxω : x ∈ simplex ω := Finset.mem_convexHull'.mpr
      ⟨w,fun i hi => hw i (Finset.mem_of_mem_erase hi),hsω,heω⟩
    have hωne : ω.Nonempty := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x,hxω⟩)
    have hωface := X.K.down_closed τ.property (Finset.erase_subset v τ.val) hωne
    have hωS := hbdry ω (Finset.erase_ssubset hv) hωface
    exact st.extAdm_disjoint_S τ hτ x hx hxa ω hωS hxω
  rw [← he]
  exact positive_weights_intrinsicInterior τ.val (X.K.nonempty_of_mem_faces τ.property) w hpos hs

end
end PL

namespace PL

/-- Uniform incident secant reserve on the next face of the induction,
with just the original processed-boundary premise. -/
theorem SkeletonState.uniform_incident_secant_lower_next_face {n N : ℕ} {X : Polyhedron n}
    (st : SkeletonState X N) (τ : X.K.faces) (hτ : τ.val ∉ st.S)
    (hbdry : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ st.S) :
    ∃ c > (0 : ℝ), ∀ x ∈ simplex τ.val, X.chart τ x ∈ st.extAdm τ →
      ∀ σ θ : X.K.faces, σ.val ∉ st.S → θ.val ∉ st.S →
      τ.val ⊆ σ.val → τ.val ⊆ θ.val →
      ∀ u ∈ tangentSector σ.val x, ∀ v ∈ tangentSector θ.val x,
      c * ‖u-v‖ ≤
        ‖fderiv ℝ (st.extMap σ) (X.chart σ x) ((X.chart σ).linear u) -
          fderiv ℝ (st.extMap θ) (X.chart θ x) ((X.chart θ).linear v)‖ :=
    st.uniform_incident_secant_lower_on_face τ hτ
      (st.admissible_trace_relativeInterior τ hτ hbdry)

end PL

namespace PL

/-- Uniform transverse lower bound in the common source realization
and in the orthogonal complement of the longitudinal image.
This is the geometric lower bound for removing tangential displacement
on the entire admissible trace of the next face. -/
theorem SkeletonState.uniform_transverse_fan_lower_next_face {n N : ℕ} {X : Polyhedron n}
    (st : SkeletonState X N) (τ : X.K.faces) (hτ : τ.val ∉ st.S)
    (hbdry : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ st.S) :
    ∃ c > (0 : ℝ), ∀ x ∈ simplex τ.val, X.chart τ x ∈ st.extAdm τ →
      let H := (affineSpan ℝ (simplex τ.val)).direction
      let A (σ : X.K.faces) : PL.𝔼 X.m →L[ℝ] PL.𝔼 N :=
        (fderiv ℝ (st.extMap σ) (X.chart σ x)).comp (X.chart σ).linear.toContinuousLinearMap
      let D := H.map (A τ).toLinearMap
      ∀ σ θ : X.K.faces, σ.val ∉ st.S → θ.val ∉ st.S →
        τ.val ⊆ σ.val → τ.val ⊆ θ.val →
        ∀ u ∈ tangentSector σ.val x, ∀ v ∈ tangentSector θ.val x,
          u-v ∈ Hᗮ → c * ‖u-v‖ ≤ ‖Dᗮ.orthogonalProjectionOnto (A σ u-A θ v)‖ := by
  obtain ⟨c,hc,hl⟩ := st.uniform_incident_secant_lower_next_face τ hτ hbdry
  refine ⟨c,hc,?_⟩
  intro x hx hxa
  exact st.transverse_fan_lower_of_secant_lower τ hτ x
    (st.admissible_trace_relativeInterior τ hτ hbdry x hx hxa) hxa c hc
    (fun σ θ hσ hθ hs ht _ _ _ _ _ _ => hl x hx hxa σ θ hσ hθ hs ht)

end PL
