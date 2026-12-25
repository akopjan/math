module

public import ExteriorSequenceCommit
public import ActiveFrame

@[expose] public section

/-! Contact spans at an admissible point of a maximal face, their frames, and
the differential conditions of the old state read in the chart. -/

noncomputable section
open Set Filter Topology Metric Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {n N : ℕ} {X : Polyhedron n}

/-- The span of the active contact directions at a point. -/
def SkeletonState.contactSpan (st : SkeletonState X N) (σ : X.K.faces) (y : PL.𝔼 n) :
    Submodule ℝ (PL.𝔼 n) :=
  Submodule.span ℝ {v | ∃ i : Fin st.numMarks, (st.marks i).p ∈ simplex σ.val ∧
    contactDefect X σ (st.extMap σ) (st.marks i) y = 0 ∧ v = X.chart σ (st.marks i).p-y}

theorem SkeletonState.contactSpan_mem (st : SkeletonState X N) (σ : X.K.faces) (y : PL.𝔼 n)
    (i : Fin st.numMarks) (hi : (st.marks i).p ∈ simplex σ.val)
    (hc : contactDefect X σ (st.extMap σ) (st.marks i) y = 0) :
    X.chart σ (st.marks i).p-y ∈ st.contactSpan σ y :=
  Submodule.subset_span ⟨i,hi,hc,rfl⟩

theorem SkeletonState.contactSpan_le_faceDir (st : SkeletonState X N) (σ : X.K.faces)
    (hσ : σ.val ∉ st.S) (y : PL.𝔼 n) (hy : y ∈ st.extAdm σ) :
    st.contactSpan σ y ≤ X.faceDir σ := by
  rw [SkeletonState.contactSpan,Submodule.span_le]
  rintro v ⟨i,hi,_,rfl⟩
  rw [st.extAdm_eq σ hσ] at hy
  exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (mem_image_of_mem _ hi))
    (subset_affineSpan ℝ _ hy.2.1)

/-- A point of a simplex outside all its proper faces is relatively interior. -/
theorem mem_intrinsicInterior_of_not_face {m : ℕ} (τ : Finset (PL.𝔼 m)) (x : PL.𝔼 m)
    (hx : x ∈ simplex τ) (hn : ∀ ω, ω ⊂ τ → ω.Nonempty → x ∉ simplex ω) :
    x ∈ intrinsicInterior ℝ (simplex τ) := by
  classical
  obtain ⟨w,hw,hs,he⟩ := Finset.mem_convexHull'.mp hx
  have hpos (v) (hv : v ∈ τ) : 0 < w v := by
    by_contra! hneg
    have hz : w v = 0 := le_antisymm hneg (hw v hv)
    let ω := τ.erase v
    have hsω : ∑ i ∈ ω, w i = 1 := by
      have h := Finset.sum_erase_add τ w hv
      change (∑ i ∈ ω,w i)+w v = ∑ i ∈ τ,w i at h
      rw [hz,add_zero,hs] at h
      exact h
    have heω : ∑ i ∈ ω, w i • i = x := by
      have h := Finset.sum_erase_add τ (fun i => w i • i) hv
      change (∑ i ∈ ω,w i • i)+w v • v = ∑ i ∈ τ,w i • i at h
      rw [hz,zero_smul,add_zero,he] at h
      exact h
    have hxω : x ∈ simplex ω := Finset.mem_convexHull'.mpr
      ⟨w,fun i hi => hw i (Finset.mem_of_mem_erase hi),hsω,heω⟩
    exact hn ω (Finset.erase_ssubset hv)
      (Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x,hxω⟩)) hxω
  have hτne : τ.Nonempty := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x,hx⟩)
  have := positive_weights_intrinsicInterior τ hτne w hpos hs
  rwa [he] at this

theorem SkeletonState.old_contact (st : SkeletonState X N) (σ : X.K.faces) (hσ : σ.val ∉ st.S) :
    st.ContactOK σ (st.extMap σ) st.η₀ := by
  intro y hy I hI hact r L W hL hW
  have hy' : y ∈ st.extAdm σ := by rw [st.extAdm_eq σ hσ]; exact hy
  exact st.diff_contact_cond σ hσ y hy' hy.1 I hI hact r L W hL hW

set_option maxHeartbeats 1000000 in
/-- Condition (28) of the old state on a maximal face, in chart form. -/
theorem SkeletonState.old_fan (st : SkeletonState X N) (σ : X.K.faces) (hσ : σ.val ∉ st.S)
    (hbdry : ∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S) :
    st.FanOK σ (st.extMap σ) st.η₀ := by
  classical
  intro y hy I hI hact r L hL h hh hLh z s
  have hy' : y ∈ st.extAdm σ := by rw [st.extAdm_eq σ hσ]; exact hy
  obtain ⟨x,hx,rfl⟩ := hy.2.1
  have hint : x ∈ intrinsicInterior ℝ (simplex σ.val) :=
    mem_intrinsicInterior_of_not_face σ.val x hx fun ω hω hne hxω =>
      st.extAdm_disjoint_S σ hσ x hx hy' ω
        (hbdry ω hω (X.K.down_closed σ.property hω.subset hne)) hxω
  let Q := (affineSpan ℝ (simplex σ.val)).direction
  let c := (X.chart σ).linear
  have hts (u) (hu : u ∈ Q) : u ∈ tangentSector σ.val x :=
    longitudinal_mem_tangentSector σ.val x hint u hu
  have hcinj (u) (hu : u ∈ Q) (h0 : c u = 0) : u = 0 :=
    tangentSector_chart_injective σ x u 0 (hts u hu) (hts 0 Q.zero_mem) (by
      change c u = c 0; rw [h0,map_zero])
  have hdir : X.faceDir σ = Q.map c := by
    unfold Polyhedron.faceDir
    rw [← AffineSubspace.map_span,AffineSubspace.map_direction]
  rw [hdir] at hh
  obtain ⟨h',hh',rfl⟩ := hh
  let T := Submodule.span ℝ {v : PL.𝔼 X.m | ∃ i ∈ I, v = (st.marks i).p-x}
  have hTQ : T ≤ Q := by
    rw [Submodule.span_le]
    rintro v ⟨i,hi,rfl⟩
    exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (hact i hi).1)
      (subset_affineSpan ℝ _ hx)
  have hTmap : T.map c = LinearMap.range L.toLinearMap := by
    rw [hL,Submodule.map_span]
    congr 1
    ext w
    constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
      exact ⟨i,hi,by rw [← vsub_eq_sub,AffineMap.linearMap_vsub,vsub_eq_sub]⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨_,⟨i,hi,rfl⟩,by rw [← vsub_eq_sub,AffineMap.linearMap_vsub,vsub_eq_sub]⟩
  let cT : T →ₗ[ℝ] PL.𝔼 n := c.domRestrict T
  have hcT : Function.Injective cT := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    exact Subtype.ext (hcinj u.val (hTQ u.property) hu)
  let e := LinearEquiv.ofInjective cT hcT
  have hLr (z) : L z ∈ LinearMap.range cT := by
    have h1 : L z ∈ T.map c := by rw [hTmap]; exact ⟨z,rfl⟩
    obtain ⟨u,hu,he⟩ := h1
    exact ⟨⟨u,hu⟩,he⟩
  let L' : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m :=
    T.subtype ∘ₗ e.symm.toLinearMap ∘ₗ L.toLinearMap.codRestrict (LinearMap.range cT) hLr
  have hcL (z) : c (L' z) = L z := by
    have h1 := e.apply_symm_apply ⟨L z,hLr z⟩
    exact congrArg Subtype.val h1
  have hrange : LinearMap.range L' = T := by
    apply le_antisymm
    · rintro _ ⟨z,rfl⟩
      exact (e.symm ⟨L z,hLr z⟩).property
    · intro u hu
      have h1 : c u ∈ LinearMap.range L.toLinearMap := by rw [← hTmap]; exact ⟨u,hu,rfl⟩
      obtain ⟨z,hz⟩ := h1
      refine ⟨z,?_⟩
      have h2 : c (L' z-u) = 0 := by rw [map_sub,hcL,sub_eq_zero]; exact hz
      exact sub_eq_zero.mp (hcinj _ (Q.sub_mem (hTQ (e.symm ⟨L z,hLr z⟩).property) (hTQ hu)) h2)
  have hn (z) : ‖(X.chart σ).linear (L' z)‖ = ‖z‖ := by
    change ‖c (L' z)‖ = _; rw [hcL,L.norm_map]
  have hf := st.diff_fan_bound σ σ hσ hσ x hx hx hy' hy' hy.1 hy.1 I hI
    (fun i hi => ⟨(hact i hi).1,(hact i hi).1,(hact i hi).2,(hact i hi).2⟩)
    r L' hrange hn hn h' (hts h' hh') 0 (hts 0 Q.zero_mem)
    (fun z => by change ⟪c (L' z),c h'⟫ = 0; rw [hcL]; exact hLh z)
    (fun z => by rw [map_zero,inner_zero_right]) z s
  simp only [map_zero,sub_zero] at hf
  have h1 (z) : (X.chart σ).linear (L' z) = L z := hcL z
  simp only [h1] at hf
  exact hf

/-- Isometric frames of the contact span and of its image. -/
theorem SkeletonState.exists_contact_frame (st : SkeletonState X N) (σ : X.K.faces)
    (hσ : σ.val ∉ st.S) (y : PL.𝔼 n) (hy : y ∈ st.extAdm σ) :
    ∃ (r : ℕ) (L : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n) (V : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 N) (α : Fin st.numMarks → PL.𝔼 r),
      LinearMap.range L.toLinearMap = st.contactSpan σ y ∧
      ∀ i, (st.marks i).p ∈ simplex σ.val →
        contactDefect X σ (st.extMap σ) (st.marks i) y = 0 →
        L (α i) = X.chart σ (st.marks i).p-y ∧ V (α i) = (st.marks i).q-st.extMap σ y := by
  classical
  let act := Finset.univ.filter fun i : Fin st.numMarks =>
    (st.marks i).p ∈ simplex σ.val ∧ contactDefect X σ (st.extMap σ) (st.marks i) y = 0
  let p : act → PL.𝔼 n := fun i => X.chart σ (st.marks i.val).p-y
  let q : act → PL.𝔼 N := fun i => (st.marks i.val).q-st.extMap σ y
  have hact (i : act) := (Finset.mem_filter.mp i.property).2
  obtain ⟨V₀,hV₀⟩ := exists_isometry_on_span_of_dist p q
    (fun i => by
      have := contactDefect_zero_iff.mp (hact i).2
      rw [norm_sub_rev,norm_sub_rev (st.marks i.val).q]; exact this.symm)
    (fun i j => by
      obtain ⟨ω,_,_,_,h2⟩ := st.active_in_processed_face σ hσ y hy ⟨i.val,i.property⟩
      have := h2 _ i.property _ j.property
      rw [dist_eq_norm,dist_eq_norm] at this
      simp only [p,q,sub_sub_sub_cancel_right]
      exact this.symm)
  let H := Submodule.span ℝ (range p)
  have hH : H = st.contactSpan σ y := by
    unfold SkeletonState.contactSpan H
    congr 1
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,(hact i).1,(hact i).2,rfl⟩
    · rintro ⟨i,h1,h2,rfl⟩
      exact ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1,h2⟩⟩,rfl⟩
  let e := (stdOrthonormalBasis ℝ H).repr
  let α : Fin st.numMarks → PL.𝔼 (Module.finrank ℝ H) :=
    fun i => if h : i ∈ act then e ⟨p ⟨i,h⟩,Submodule.subset_span ⟨_,rfl⟩⟩ else 0
  refine ⟨Module.finrank ℝ H,H.subtypeₗᵢ.comp e.symm.toLinearIsometry,V₀.comp e.symm.toLinearIsometry,
    α,?_,?_⟩
  · rw [← hH]
    apply le_antisymm
    · rintro _ ⟨z,rfl⟩
      exact (e.symm z).property
    · intro v hv
      refine ⟨e ⟨v,hv⟩,?_⟩
      change ((e.symm (e ⟨v,hv⟩) : H) : PL.𝔼 n) = v
      rw [e.symm_apply_apply]
  · intro i h1 h2
    have hi : i ∈ act := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1,h2⟩
    have hα : α i = e ⟨p ⟨i,hi⟩,Submodule.subset_span ⟨_,rfl⟩⟩ := dif_pos hi
    rw [hα]
    constructor
    · change ((e.symm (e _) : H) : PL.𝔼 n) = _
      rw [e.symm_apply_apply]
    · change V₀ (e.symm (e _)) = _
      rw [e.symm_apply_apply]
      exact hV₀ ⟨i,hi⟩

end PL