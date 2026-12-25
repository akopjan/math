module

public import TubeUnique
public import ExteriorReserveInside

@[expose] public section

/-! Compactness facts which fix the sizes of the tube around a prepared face. -/

noncomputable section
open Set Metric Topology Filter Geometry
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL
open StripSetup ConicalFaceState
variable {n N : ℕ} {X : Polyhedron n} {τ : X.K.faces}

theorem small_lt {a : ℝ} (ha : 0 < a) : ∀ᶠ r in 𝓝[>] (0:ℝ), r < a :=
  small_eventually (fun x => x) continuous_id rfl ha

/-- A positive continuous function on a compact set has a positive lower bound. -/
theorem exists_pos_lower {α : Type*} [TopologicalSpace α] {K : Set α} (hK : IsCompact K) {f : α → ℝ}
    (hf : ContinuousOn f K) (h : ∀ x ∈ K, 0 < f x) : ∃ c > 0, ∀ x ∈ K, c ≤ f x := by
  rcases K.eq_empty_or_nonempty with h0 | h0
  · exact ⟨1,one_pos,fun x hx => by rw [h0] at hx; exact hx.elim⟩
  · obtain ⟨x,hx,hm⟩ := hK.exists_isMinOn h0 hf
    exact ⟨f x,h x hx,fun y hy => hm hy⟩

/-- A thin slab over a compact set. -/
theorem exists_thin {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] {f : E × ℝ → F} (hf : Continuous f)
    {B : Set E} (hB : IsCompact B) {U : Set F} (hU : IsOpen U) (h : ∀ s ∈ B, f (s,0) ∈ U) :
    ∃ ε > 0, ∀ s ∈ B, ∀ r : ℝ, |r| < ε → f (s,r) ∈ U := by
  have hV : IsOpen (f ⁻¹' U) := hU.preimage hf
  obtain ⟨u,v,_,hv,hBu,h0v,huv⟩ := generalized_tube_lemma hB (isCompact_singleton (x := (0:ℝ))) hV (by
    rintro ⟨s,r⟩ ⟨hs,hr⟩
    have hr' : r = 0 := hr
    change f (s,r) ∈ U
    rw [hr']; exact h s hs)
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hv 0 (h0v rfl)
  refine ⟨ε,hε,fun s hs r hr => huv (mk_mem_prod (hBu hs) (hball ?_))⟩
  rw [mem_ball,Real.dist_eq,sub_zero]; exact hr

/-- A slab over a compact subset of the axis. -/
theorem exists_height {d : ℕ} {W : Submodule ℝ (PL.𝔼 n)} (C : StripCoord d W) (o : PL.𝔼 n)
    {B : Set (PL.𝔼 n)} (hB : IsCompact B) {U : Set (PL.𝔼 d)} (hU : IsOpen U)
    (h : ∀ s ∈ B, C.pt o s 0 ∈ U) :
    ∃ h₀ > 0, ∀ w, C.ft o w ∈ B → |⟪C.ν,w⟫| ≤ h₀ → w ∈ U := by
  obtain ⟨ε,hε,h1⟩ := exists_thin (f := fun z : PL.𝔼 n × ℝ => C.pt o z.1 z.2) C.pt_continuous hB hU h
  refine ⟨ε/2,half_pos hε,fun w hw hh => ?_⟩
  have h2 : C.pt o (C.ft o w) ⟪C.ν,w⟫ ∈ U := h1 (C.ft o w) hw ⟪C.ν,w⟫ (hh.trans_lt (half_lt_self hε))
  have h3 := C.pt_ft (o := o) w
  rwa [h3] at h2

/-- Two nested neighbourhoods of a compact subset of a convex set. -/
theorem exists_nested {K U Pl : Set (PL.𝔼 n)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hKP : K ⊆ Pl) (hP : Convex ℝ Pl) : ∃ B₀ B₁ : Set (PL.𝔼 n), IsOpen B₀ ∧ IsOpen B₁ ∧ K ⊆ B₀ ∧
      closure B₀ ⊆ B₁ ∧ IsCompact (closure B₁) ∧ closure B₁ ⊆ U ∧
      ∀ s ∈ closure B₀, s ∈ Pl → s ∈ closure (B₀ ∩ Pl) := by
  obtain ⟨ρ,hρ,hρU⟩ := hK.exists_cthickening_subset_open hU hKU
  have h1 : closure (thickening (ρ/2) K) ⊆ cthickening (ρ/2) K := closure_thickening_subset_cthickening _ _
  have h2 : closure (thickening ρ K) ⊆ cthickening ρ K := closure_thickening_subset_cthickening _ _
  refine ⟨thickening (ρ/2) K,thickening ρ K,isOpen_thickening,isOpen_thickening,
    self_subset_thickening (half_pos hρ) K,
    h1.trans (cthickening_subset_thickening' hρ (half_lt_self hρ) K),
    hK.cthickening.of_isClosed_subset isClosed_closure h2,h2.trans hρU,fun s hs hsP => ?_⟩
  have h3 := h1 hs
  rw [hK.cthickening_eq_biUnion_closedBall (half_pos hρ).le] at h3
  obtain ⟨a,ha,hsa⟩ := mem_iUnion₂.mp h3
  have hsa : ‖s-a‖ ≤ ρ/2 := by rwa [mem_closedBall,dist_eq_norm] at hsa
  have hc : Continuous fun t : ℝ => (1-t) • a+t • s := by fun_prop
  have h4 : Tendsto (fun t : ℝ => (1-t) • a+t • s) (𝓝[<] 1) (𝓝 s) := by
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
    simpa using this
  refine mem_closure_of_tendsto h4 ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht
  refine ⟨mem_thickening_iff.mpr ⟨a,ha,?_⟩,hP (hKP ha) hsP (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)⟩
  have h5 : (1-t) • a+t • s-a = t • (s-a) := by rw [sub_smul,one_smul,smul_sub]; abel
  rw [dist_eq_norm,h5,norm_smul,Real.norm_of_nonneg ht.1.le]
  have h6 : t*‖s-a‖ ≤ t*(ρ/2) := mul_le_mul_of_nonneg_left hsa ht.1.le
  have h7 : t*(ρ/2) < 1*(ρ/2) := mul_lt_mul_of_pos_right ht.2 (half_pos hρ)
  linarith

theorem axPlane_convex : Convex ℝ (X.axPlane τ) := by
  intro a ha b hb u v _ _ huv
  change u • a+v • b-X.chart τ (X.ctr τ) ∈ X.axSub τ τ
  have h : u • a+v • b-X.chart τ (X.ctr τ) =
      u • (a-X.chart τ (X.ctr τ))+v • (b-X.chart τ (X.ctr τ)) := by
    have h1 : X.chart τ (X.ctr τ) = u • X.chart τ (X.ctr τ)+v • X.chart τ (X.ctr τ) := by
      rw [← add_smul,huv,one_smul]
    nth_rw 1 [h1]
    rw [smul_sub,smul_sub]; abel
  rw [h]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ hb)

/-- The barycenter of a face is not in a proper face. -/
theorem bary_not_mem {σ : X.K.faces} (h : τ.val ⊂ σ.val) : faceBarycenter σ.val ∉ simplex τ.val := by
  classical
  intro hb
  obtain ⟨a,ha,haτ⟩ := Finset.exists_of_ssubset h
  obtain ⟨c,g1,-,g3⟩ := exists_face_coords X σ
  have h0 : c ⟨a,ha⟩ (faceBarycenter σ.val) = 0 := (g1 τ.val h.subset _ hb).2 ⟨a,ha⟩ haτ
  have hv (v) (hv : v ∈ σ.val) : v ∈ simplex σ.val := subset_convexHull ℝ _ hv
  have hcard : 0 < (σ.val.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨a,ha⟩
  have hw : ∑ _v ∈ σ.val, ((σ.val.card : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ hcard.ne']
  have he : σ.val.affineCombination ℝ id (fun _ => (σ.val.card : ℝ)⁻¹) = faceBarycenter σ.val :=
    affineCombination_eq_centerMass hw
  have h1 := Finset.map_affineCombination σ.val id (fun _ => (σ.val.card : ℝ)⁻¹) hw (c ⟨a,ha⟩)
  rw [he,h0,Finset.affineCombination_eq_linear_combination _ _ _ hw] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun v hv' =>
    mul_nonneg (inv_nonneg.mpr hcard.le) ((g1 σ.val (Finset.Subset.refl _) v (hv v hv')).1 ⟨a,ha⟩))).mp h1.symm a ha
  have h3 : c ⟨a,ha⟩ a = 0 := (mul_eq_zero.mp h2).resolve_left (inv_ne_zero hcard.ne')
  have h4 : a ∈ simplex (σ.val.erase a) := g3 a (hv a ha) _ (Finset.erase_subset _ _) fun j hj => by
    have hji : j = ⟨a,ha⟩ := by
      by_contra hn
      exact hj (Finset.mem_erase.mpr ⟨fun e => hn (Subtype.ext e),j.property⟩)
    rw [hji]; exact h3
  obtain ⟨b,hbτ⟩ := X.K.nonempty_of_mem_faces τ.property
  have hne : (σ.val.erase a).Nonempty := ⟨b,Finset.mem_erase.mpr ⟨fun e => haτ (e ▸ hbτ),h.subset hbτ⟩⟩
  have hvert : a ∈ X.K.vertices := X.K.down_closed σ.property (Finset.singleton_subset_iff.mpr ha)
    (Finset.singleton_nonempty a)
  have h5 := (X.K.vertex_mem_convexHull_iff hvert
    (X.K.down_closed σ.property (Finset.erase_subset _ _) hne)).mp h4
  exact (Finset.mem_erase.mp h5).1 rfl
/-- Admissible points of a coface near the face have admissible feet. -/
theorem exists_near_foot {axis : Option (Finset (PL.𝔼 X.m))} (st : SkeletonState X N axis) {σ : X.K.faces} (h : τ.val ⊂ σ.val)
    (hσ : σ.val ∉ st.S) {B₀ : Set (PL.𝔼 n)} (hB : IsOpen B₀) (hA : st.extAdm τ ⊆ B₀) :
    ∃ r > 0, ∀ y ∈ st.extAdm σ, ‖X.perp τ σ y‖ < r → X.foot τ σ y ∈ B₀ := by
  have hK : IsCompact (st.extAdm σ ∩ (X.foot τ σ) ⁻¹' B₀ᶜ) :=
    (st.extAdm_compact σ hσ).inter_right (hB.isClosed_compl.preimage foot_continuous)
  obtain ⟨c,hc,h1⟩ := exists_pos_lower hK perp_continuous.norm.continuousOn (by
    rintro y ⟨hy,hyB⟩
    refine norm_pos_iff.mpr fun h0 => hyB ?_
    have h2 := hy
    rw [st.extAdm_eq σ hσ] at h2
    obtain ⟨x,hx,rfl⟩ := h2.2.1
    have h3 := mem_of_perp_zero h.subset hx h0
    have h4 := (st.adm_face_trace σ τ hσ h.subset x h3).mp hy
    rw [foot_axis h.subset h3]; exact hA h4)
  refine ⟨c,hc,fun y hy hr => ?_⟩
  by_contra hn
  exact absurd hr (not_lt.mpr (h1 y ⟨hy,hn⟩))

/-- Near the face, over a compact set off the processed faces, only cofaces are met. -/
theorem exists_avoid (Sf : Finset (Finset (PL.𝔼 X.m)))
    (hbdry : ∀ η, η ⊂ τ.val → η ∈ X.K.faces → η ∈ Sf) {σ : X.K.faces} (h : τ.val ⊂ σ.val)
    {B : Set (PL.𝔼 n)} (hB : IsCompact B) (hoff : ∀ s ∈ B, s ∈ X.axPlane τ → ∀ χ ∈ Sf, X.axPt τ s ∉ simplex χ)
    (θ : X.K.faces) : ∃ r > 0, ∀ x ∈ simplex σ.val, X.foot τ σ (X.chart σ x) ∈ B →
      ‖X.perp τ σ (X.chart σ x)‖ < r → x ∈ simplex θ.val → τ.val ⊆ θ.val := by
  by_cases hθ : τ.val ⊆ θ.val
  · exact ⟨1,one_pos,fun _ _ _ _ _ => hθ⟩
  have hcs (χ : X.K.faces) : IsCompact (simplex χ.val) := χ.val.finite_toSet.isCompact_convexHull ℝ
  have hcf : Continuous fun x => X.foot τ σ (X.chart σ x) := foot_continuous.comp (X.chart_continuous σ)
  have hcp : Continuous fun x => ‖X.perp τ σ (X.chart σ x)‖ :=
    (perp_continuous.comp (X.chart_continuous σ)).norm
  have hK : IsCompact ((simplex σ.val ∩ simplex θ.val) ∩ (fun x => X.foot τ σ (X.chart σ x)) ⁻¹' B) :=
    ((hcs σ).inter (hcs θ)).inter_right (hB.isClosed.preimage hcf)
  obtain ⟨c,hc,h1⟩ := exists_pos_lower hK hcp.continuousOn (by
    rintro x ⟨⟨hx,hxθ⟩,hxB⟩
    refine norm_pos_iff.mpr fun h0 => ?_
    have h3 := mem_of_perp_zero h.subset hx h0
    obtain ⟨ρ,hρ1,hρ2,hρ3⟩ := X.exists_inter_face τ θ x h3 hxθ
    have hρ : ρ.val ⊂ τ.val := Finset.ssubset_iff_subset_ne.mpr ⟨hρ1,fun e => hθ (e ▸ hρ2)⟩
    have h4 : X.foot τ σ (X.chart σ x) ∈ B := hxB
    rw [foot_axis h.subset h3] at h4
    refine hoff _ h4 (chart_mem_plane h3) ρ.val (hbdry _ hρ ρ.property) ?_
    rw [axPt_chart h3]; exact hρ3 x h3 hxθ)
  refine ⟨c,hc,fun x hx hxB hr hxθ => ?_⟩
  exact absurd hr (not_lt.mpr (h1 x ⟨⟨hx,hxθ⟩,hxB⟩))

namespace ConicalFaceState
variable {st₀ : SkeletonState X N} {ζ tol : ℝ} {amp : ℝ → ℝ}
  (P : ConicalFaceState X st₀ τ.val τ.property ζ amp tol)

/-- The point of the axis below a strip point, as an affine map. -/
def axA (X : Polyhedron n) {τ : X.K.faces} (C : StripCoord τ.val.card (X.axSub τ τ)) :
    PL.𝔼 τ.val.card →ᵃ[ℝ] PL.𝔼 X.m where
  toFun W := X.axPt τ (C.ft (org X τ) W)
  linear := (X.lift τ).toLinearMap ∘ₗ C.E.toLinearMap
  map_vadd' p v := by
    change X.ctr τ+X.lift τ (org X τ+C.E (v+p)-X.chart τ (X.ctr τ)) =
      X.lift τ (C.E v)+(X.ctr τ+X.lift τ (org X τ+C.E p-X.chart τ (X.ctr τ)))
    have h : org X τ+C.E (v+p)-X.chart τ (X.ctr τ) = C.E v+(org X τ+C.E p-X.chart τ (X.ctr τ)) := by
      rw [map_add]; abel
    rw [h,map_add]; abel

/-- Points of the axis over admissible points: they lie in the face and off the processed faces. -/
theorem adm_axPt (hτ : τ.val ∉ P.state.S) {s : PL.𝔼 n} (hs : s ∈ P.state.extAdm τ) :
    s ∈ X.axPlane τ ∧ X.axPt τ s ∈ simplex τ.val ∧ ∀ χ ∈ P.state.S, X.axPt τ s ∉ simplex χ := by
  have h := hs
  rw [P.state.extAdm_eq τ hτ] at h
  obtain ⟨x,hx,rfl⟩ := h.2.1
  rw [axPt_chart hx]
  exact ⟨chart_mem_plane hx,hx,P.state.extAdm_disjoint_S τ hτ x hx hs⟩

/-- Barycentric coordinates of the face along the strip. -/
theorem exists_beta (hτ : τ.val ∉ P.state.S) (hbdry : ∀ η, η ⊂ τ.val → η ∈ X.K.faces → η ∈ P.state.S)
    (C : StripCoord τ.val.card (X.axSub τ τ)) :
    ∃ (c : τ.val → (PL.𝔼 X.m →ᵃ[ℝ] ℝ)) (β : τ.val → (PL.𝔼 τ.val.card →ᵃ[ℝ] ℝ)),
      (∀ i W, β i W = c i (X.axPt τ (C.ft (org X τ) W))) ∧
      (∀ i, ∀ x ∈ simplex τ.val, 0 ≤ β i (C.pt (org X τ) (X.chart τ x) 0)) ∧
      (∀ i W (r : ℝ), β i (W+r • C.ν) = β i W) ∧
      (∀ t ∈ P.axis C, ∃ i, ∀ j, ‖P.G C t-P.mq j‖ = ‖t-P.mp C j‖ → β i (P.mp C j) = 0) ∧
      ∀ s ∈ P.state.extAdm τ, ∀ i, 0 < c i (X.axPt τ s) := by
  classical
  obtain ⟨c,h1,-,h3⟩ := exists_face_coords X τ
  have hpt (i) {x : PL.𝔼 X.m} (hx : x ∈ simplex τ.val) :
      ((c i).comp (axA X C)) (C.pt (org X τ) (X.chart τ x) 0) = c i x := by
    change c i (X.axPt τ (C.ft (org X τ) (C.pt (org X τ) (X.chart τ x) 0))) = _
    have h4 : C.ft (org X τ) (C.pt (org X τ) (X.chart τ x) 0) = X.chart τ x := C.ft_pt (chart_mem_plane hx) 0
    rw [h4,axPt_chart hx]
  refine ⟨c,fun i => (c i).comp (axA X C),fun i W => rfl,fun i x hx => ?_,fun i W r => ?_,?_,?_⟩
  · rw [hpt i hx]; exact (h1 τ.val (Finset.Subset.refl _) x hx).1 i
  · change c i (X.axPt τ (C.ft (org X τ) (W+r • C.ν))) = c i (X.axPt τ (C.ft (org X τ) W))
    have h4 : C.ft (org X τ) (W+r • C.ν) = C.ft (org X τ) W := by
      unfold StripCoord.ft; rw [map_add,map_smul,C.E_ν,smul_zero,add_zero]
    rw [h4]
  · intro t ht
    by_cases hne : ∃ j, ‖P.G C t-P.mq j‖ = ‖t-P.mp C j‖
    · obtain ⟨j₀,hj₀⟩ := hne
      obtain ⟨χ,_,hχτ,h4,_⟩ := P.state.active_in_processed_face τ hτ _ ht.2
        ⟨j₀.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,P.state.faceMarks_mem τ j₀,
          (P.axis_contact C ht.1 j₀).mp hj₀⟩⟩
      obtain ⟨a,ha,haχ⟩ := Finset.exists_of_ssubset hχτ
      refine ⟨⟨a,ha⟩,fun j hj => ?_⟩
      have h5 := h4 j.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _,P.state.faceMarks_mem τ j,
        (P.axis_contact C ht.1 j).mp hj⟩)
      rw [show P.mp C j = C.pt (org X τ) (X.chart τ (P.state.marks j.val).p) 0 from rfl,
        hpt _ (P.state.faceMarks_mem τ j)]
      exact (h1 χ hχτ.subset _ h5).2 ⟨a,ha⟩ haχ
    · obtain ⟨a,ha⟩ := X.K.nonempty_of_mem_faces τ.property
      exact ⟨⟨a,ha⟩,fun j hj => (hne ⟨j,hj⟩).elim⟩
  · intro s hs i
    obtain ⟨_,h4,h5⟩ := P.adm_axPt hτ hs
    refine lt_of_le_of_ne ((h1 τ.val (Finset.Subset.refl _) _ h4).1 i) fun h0 => ?_
    have h6 : X.axPt τ s ∈ simplex (τ.val.erase i.val) := by
      refine h3 _ h4 _ (Finset.erase_subset _ _) fun j hj => ?_
      have hji : j = i := by
        by_contra hn
        exact hj (Finset.mem_erase.mpr ⟨fun e => hn (Subtype.ext e),j.property⟩)
      rw [hji]; exact h0.symm
    have hne : (τ.val.erase i.val).Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty] at hn
      rw [hn] at h6
      simp [simplex] at h6
    have hss := Finset.erase_ssubset i.property
    exact h5 _ (hbdry _ hss (X.K.down_closed τ.property hss.subset hne)) h6

/-- The strict inactivity of the marks off the face, uniformly on the axis. -/
theorem exists_off_gap {B : Set (PL.𝔼 n)} (hB : IsCompact B) (hBb : B ⊆ P.base) {σ : X.K.faces}
    (h : τ.val ⊂ σ.val) (hin : ∀ s ∈ B, s ∈ X.axPlane τ → X.axPt τ s ∈ simplex τ.val)
    (i : Fin P.state.numMarks) (hi : (P.state.marks i).p ∈ simplex σ.val)
    (hi' : (P.state.marks i).p ∉ simplex τ.val) : ∃ c > 0, ∀ s ∈ B, s ∈ X.axPlane τ →
      ‖P.state.extMap τ s-(P.state.marks i).q‖+c ≤ ‖X.chart σ (X.axPt τ s)-X.chart σ (P.state.marks i).p‖ := by
  have hc1 : ContinuousOn (P.state.extMap τ) (B ∩ X.axPlane τ) :=
    P.axis_smooth.continuousOn.mono fun s hs => hBb hs.1
  have hc2 : Continuous fun s => X.chart σ (X.axPt τ s) := (X.chart_continuous σ).comp axPt_continuous
  obtain ⟨c,hc,h1⟩ := exists_pos_lower (hB.inter_right axPlane_closed)
    (f := fun s => ‖X.chart σ (X.axPt τ s)-X.chart σ (P.state.marks i).p‖-‖P.state.extMap τ s-(P.state.marks i).q‖)
    (((hc2.sub continuous_const).norm.continuousOn).sub ((hc1.sub continuousOn_const).norm)) (by
      rintro s ⟨hs,hsp⟩
      have h2 := hin s hs hsp
      have h3 : X.IsFoot σ τ.val (X.axPt τ s) (X.axPt τ s) :=
        ⟨h2,simplex_mono h.subset h2,fun w _ => by rw [sub_self,inner_zero_left]⟩
      have hc : X.chart ⟨τ.val,τ.property⟩ (X.axPt τ s) = s := chart_axPt hsp
      have hb : X.chart ⟨τ.val,τ.property⟩ (X.axPt τ s) ∈ P.base := by rw [hc]; exact hBb hs
      have h0 : ‖X.chart σ (X.axPt τ s)-X.chart σ (X.axPt τ s)‖ < P.radius := by
        rw [sub_self,norm_zero]; exact P.radius_pos
      obtain ⟨-,h4⟩ := P.conical σ h _ _ h3 hb h0
      rw [hc,sub_self,norm_zero,mul_zero,zero_smul,zero_smul,add_zero,add_zero] at h4
      have h5 := contactDefect_neg_iff.mp (P.off_axis_inactive σ h _ _ h3 hb h0 i hi hi')
      rw [h4] at h5
      exact sub_pos.mpr h5)
  exact ⟨c,hc,fun s hs hsp => by have := h1 s ⟨hs,hsp⟩; linarith⟩

end ConicalFaceState
end PL
