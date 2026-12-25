module

public import LocalPlan
public import Perturbation
public import StateShrink

@[expose] public section

/-! The exterior maps along an unprocessed face `τ` whose proper faces are
processed: thin tubes, common derivatives, and smooth cutoffs. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

open scoped ContDiff in
theorem smooth_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ κ : E → ℝ, ContDiff ℝ ∞ κ ∧ (∀ y, κ y ∈ Icc (0:ℝ) 1) ∧ HasCompactSupport κ ∧ tsupport κ ⊆ U ∧
      ∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ y ∈ O, κ y = 1 := by
  obtain ⟨L,hL,h1,h2⟩ := exists_compact_between hK hU hKU
  obtain ⟨L',hL',h3,h4⟩ := exists_compact_between hL hU h2
  obtain ⟨κ,a1,a2,a3,a4⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) (s := interior L') (t := L)
    isOpen_interior hL.isClosed h3
  have hs : tsupport κ ⊆ L' := by
    unfold tsupport; rw [a3]
    exact closure_minimal interior_subset hL'.isClosed
  exact ⟨κ,a1,fun y => a2 ⟨y,rfl⟩,HasCompactSupport.of_support_subset_isCompact hL'
    (by rw [a3]; exact interior_subset),hs.trans h4,interior L,isOpen_interior,h1,
    fun y hy => (a4 y).mp (interior_subset hy)⟩

variable {n N : ℕ} {X : Polyhedron n}

theorem exists_ambient_lift (X : Polyhedron n) (τ : X.K.faces) :
    ∃ ℓ : PL.𝔼 n →L[ℝ] PL.𝔼 X.m, (∀ z, ℓ z ∈ faceSpan τ.val) ∧
      ∀ w ∈ faceSpan τ.val, ℓ (X.lin τ w) = w := by
  let f : faceSpan τ.val →ₗ[ℝ] PL.𝔼 n := (X.lin τ).toLinearMap ∘ₗ (faceSpan τ.val).subtype
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    obtain ⟨c,hc,h⟩ := X.lin_lower τ
    have h1 := h w w.2
    have h2 : X.lin τ w = 0 := hw
    rw [h2,norm_zero] at h1
    have h3 : ‖(w:PL.𝔼 X.m)‖ ≤ 0 := by nlinarith [norm_nonneg (w:PL.𝔼 X.m)]
    exact Subtype.ext (norm_le_zero_iff.mp h3)
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective hf
  refine ⟨((faceSpan τ.val).subtype ∘ₗ g).toContinuousLinearMap,fun z => (g z).2,fun w hw => ?_⟩
  exact congrArg (fun T : faceSpan τ.val →ₗ[ℝ] faceSpan τ.val => ((T ⟨w,hw⟩ : faceSpan τ.val) : PL.𝔼 X.m)) hg

/-- Left inverse of the chart of `τ` on the directions of `τ`. -/
def Polyhedron.lift (X : Polyhedron n) (τ : X.K.faces) : PL.𝔼 n →L[ℝ] PL.𝔼 X.m :=
  (exists_ambient_lift X τ).choose

theorem lift_mem {τ : X.K.faces} (z : PL.𝔼 n) : X.lift τ z ∈ faceSpan τ.val :=
  (exists_ambient_lift X τ).choose_spec.1 z

theorem lift_lin {τ : X.K.faces} {w : PL.𝔼 X.m} (hw : w ∈ faceSpan τ.val) :
    X.lift τ (X.lin τ w) = w := (exists_ambient_lift X τ).choose_spec.2 w hw

/-- The point of the plane of `τ` with coordinate `s`. -/
def Polyhedron.axPt (X : Polyhedron n) (τ : X.K.faces) (s : PL.𝔼 n) : PL.𝔼 X.m :=
  X.ctr τ+X.lift τ (s-X.chart τ (X.ctr τ))

/-- The plane of `τ` in its own chart. -/
def Polyhedron.axPlane (X : Polyhedron n) (τ : X.K.faces) : Set (PL.𝔼 n) :=
  {s | s-X.chart τ (X.ctr τ) ∈ X.axSub τ τ}

variable {τ σ θ : X.K.faces}

theorem axPt_continuous : Continuous (X.axPt τ) := by unfold Polyhedron.axPt; fun_prop

theorem axPlane_closed : IsClosed (X.axPlane τ) :=
  (Submodule.closed_of_finiteDimensional _).preimage (continuous_id.sub continuous_const)

theorem chart_axPt {s : PL.𝔼 n} (hs : s ∈ X.axPlane τ) : X.chart τ (X.axPt τ s) = s := by
  obtain ⟨w,hw,h⟩ := hs
  have h' : X.lin τ w = s-X.chart τ (X.ctr τ) := h
  unfold Polyhedron.axPt
  rw [← h',lift_lin hw,X.chart_add,h']; abel

theorem chart_mem_plane {x : PL.𝔼 X.m} (hx : x ∈ simplex τ.val) : X.chart τ x ∈ X.axPlane τ := by
  change X.chart τ x-X.chart τ (X.ctr τ) ∈ X.axSub τ τ
  rw [← X.lin_sub]; exact lin_mem_axSub (sub_mem_faceSpan hx (X.ctr_mem τ))

theorem chart_axPt_mem (s : PL.𝔼 n) : X.chart τ (X.axPt τ s) ∈ X.axPlane τ := by
  change X.chart τ (X.axPt τ s)-X.chart τ (X.ctr τ) ∈ X.axSub τ τ
  unfold Polyhedron.axPt
  rw [X.chart_add,add_sub_cancel_left]; exact lin_mem_axSub (lift_mem _)

theorem axPt_chart {x : PL.𝔼 X.m} (hx : x ∈ simplex τ.val) : X.axPt τ (X.chart τ x) = x := by
  unfold Polyhedron.axPt
  rw [← X.lin_sub,lift_lin (sub_mem_faceSpan hx (X.ctr_mem τ))]; abel

theorem axPt_chart_axPt (s : PL.𝔼 n) : X.axPt τ (X.chart τ (X.axPt τ s)) = X.axPt τ s := by
  change X.ctr τ+X.lift τ (X.chart τ (X.axPt τ s)-X.chart τ (X.ctr τ)) = _
  have : X.chart τ (X.axPt τ s)-X.chart τ (X.ctr τ) = X.lin τ (X.lift τ (s-X.chart τ (X.ctr τ))) := by
    unfold Polyhedron.axPt; rw [X.chart_add,add_sub_cancel_left]
  rw [this,lift_lin (lift_mem _)]; rfl

theorem foot_mem_plane (h : τ.val ⊆ σ.val) (y : PL.𝔼 n) : X.foot τ σ y ∈ X.axPlane τ := by
  obtain ⟨w,hw,-,h2⟩ := exists_ax_lift (τ := τ) h (y-X.chart σ (X.ctr τ))
  change X.foot τ σ y-X.chart τ (X.ctr τ) ∈ X.axSub τ τ
  unfold Polyhedron.foot
  rw [add_sub_cancel_left,← h2]; exact lin_mem_axSub hw

/-- Reconstruction from tube coordinates. -/
theorem tube_point (h : τ.val ⊆ σ.val) (y : PL.𝔼 n) :
    X.chart σ (X.axPt τ (X.foot τ σ y))+X.perp τ σ y = y := by
  obtain ⟨w,hw,h1,h2⟩ := exists_ax_lift (τ := τ) h (y-X.chart σ (X.ctr τ))
  unfold Polyhedron.axPt Polyhedron.foot Polyhedron.perp
  rw [add_sub_cancel_left,← h2,lift_lin hw,X.chart_add,h1,perpLin_apply]; abel

/-- Every point of the exterior domain of `τ` in the plane of `τ` is an
interior point of `τ`, and lies in the exterior domains of the cofaces. -/
def SkeletonState.AxisReady (st : SkeletonState X N) (τ : X.K.faces) : Prop :=
  ∀ s ∈ st.extDom τ, s ∈ X.axPlane τ → X.axPt τ s ∈ simplex τ.val ∧
    (∀ ω ∈ st.S, X.axPt τ s ∉ simplex ω) ∧
    ∀ σ : X.K.faces, τ.val ⊆ σ.val → X.chart σ (X.axPt τ s) ∈ st.extDom σ

theorem SkeletonState.coface_not_mem (st : SkeletonState X N) (hτ : τ.val ∉ st.S)
    (h : τ.val ⊆ σ.val) : σ.val ∉ st.S := fun hs => hτ (st.S_down _ hs _ h τ.property)

/-- Faces through an unprocessed point of `τ` contain `τ`. -/
theorem SkeletonState.coface_of_mem (st : SkeletonState X N)
    (hbdry : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ st.S) {x : PL.𝔼 X.m} (hx : x ∈ simplex τ.val)
    (h : ∀ ω ∈ st.S, x ∉ simplex ω) (hσ : x ∈ simplex σ.val) : τ.val ⊆ σ.val := by
  obtain ⟨ρ,h1,h2,h3⟩ := X.exists_inter_face τ σ x hx hσ
  by_contra hn
  have h4 : ρ.val ⊂ τ.val := lt_of_le_of_ne h1 (by rintro h5; exact hn (h5 ▸ h2))
  exact h ρ.val (hbdry _ h4 ρ.property) (h3 x hx hσ)

theorem SkeletonState.adm_plane (st : SkeletonState X N) (hτ : τ.val ∉ st.S) {y : PL.𝔼 n}
    (hy : y ∈ st.extAdm τ) : y ∈ X.axPlane τ := by
  rw [st.extAdm_eq τ hτ] at hy
  obtain ⟨x,hx,rfl⟩ := hy.2.1
  exact chart_mem_plane hx

/-- After a restriction of the domain of `τ` the state is ready. -/
theorem SkeletonState.exists_ready (st : SkeletonState X N) (hτ : τ.val ∉ st.S)
    (hbdry : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ st.S) :
    ∃ st' : SkeletonState X N, st'.AxisReady τ ∧ st'.S = st.S ∧ st'.P = st.P ∧
      st'.maxActiveMarks = st.maxActiveMarks ∧ st'.η₀ = st.η₀ ∧ st'.extMap = st.extMap ∧
      st'.extAdm = st.extAdm ∧ st'.extDom τ ⊆ st.extDom τ := by
  classical
  haveI : Finite X.K.faces := X.finite.to_subtype
  let good : Set (PL.𝔼 n) := {s | X.axPt τ s ∈ simplex τ.val ∧ (∀ ω ∈ st.S, X.axPt τ s ∉ simplex ω) ∧
    ∀ σ : X.K.faces, τ.val ⊆ σ.val → X.chart σ (X.axPt τ s) ∈ st.extDom σ}
  let D₀ : Set (PL.𝔼 n) := {y ∈ st.extDom τ | y ∈ X.axPlane τ → y ∈ good}
  have hopen : IsOpen D₀ := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hy,hyg⟩
    have h0 := (st.extDom_open τ hτ).mem_nhds hy
    by_cases hp : y ∈ X.axPlane τ
    swap
    · filter_upwards [h0,axPlane_closed.isOpen_compl.mem_nhds hp] with z hz hz'
      exact ⟨hz,fun h => (hz' h).elim⟩
    obtain ⟨g1,g2,g3⟩ := hyg hp
    obtain ⟨ρ,hρ,hρm⟩ := X.exists_carrier τ _ g1
    have hτρ : τ.val ⊆ ρ.val := st.coface_of_mem hbdry g1 g2 (intrinsicInterior_subset hρ)
    have hρτ : ρ = τ := Subtype.ext ((hρm τ g1).antisymm hτρ)
    rw [hρτ] at hρ
    obtain ⟨q,hq,hq'⟩ := hρ
    rw [mem_interior_iff_mem_nhds,nhds_subtype_eq_comap] at hq
    obtain ⟨O,hO,hOs⟩ := hq
    rw [hq'] at hO
    have h1 : ∀ᶠ z in 𝓝 y, X.axPt τ z ∈ simplex τ.val := by
      filter_upwards [axPt_continuous.continuousAt.preimage_mem_nhds hO] with z hz
      have hz' : X.axPt τ z ∈ affineSpan ℝ (simplex τ.val) := by
        unfold Polyhedron.axPt
        rw [add_comm]
        exact AffineSubspace.vadd_mem_of_mem_direction (lift_mem (τ := τ) _)
          (subset_affineSpan ℝ _ (X.ctr_mem τ))
      exact hOs (a := ⟨_,hz'⟩) hz
    have h2 : ∀ᶠ z in 𝓝 y, ∀ ω ∈ st.S, X.axPt τ z ∉ simplex ω := by
      rw [st.S.eventually_all]
      intro ω hω
      have hc : IsClosed (simplex ω) := (ω.finite_toSet.isCompact_convexHull ℝ).isClosed
      exact axPt_continuous.continuousAt.preimage_mem_nhds (hc.isOpen_compl.mem_nhds (g2 ω hω))
    have h3 : ∀ᶠ z in 𝓝 y, ∀ σ : X.K.faces, τ.val ⊆ σ.val →
        X.chart σ (X.axPt τ z) ∈ st.extDom σ := by
      rw [eventually_all]
      intro σ
      by_cases hs : τ.val ⊆ σ.val
      · filter_upwards [((X.chart_continuous σ).comp axPt_continuous).continuousAt.preimage_mem_nhds
          ((st.extDom_open σ (st.coface_not_mem hτ hs)).mem_nhds (g3 σ hs))] with z hz _
        exact hz
      · exact Eventually.of_forall fun _ h => (hs h).elim
    filter_upwards [h0,h1,h2,h3] with z b0 b1 b2 b3
    exact ⟨b0,fun _ => ⟨b1,b2,b3⟩⟩
  have hadm : st.extAdm τ ⊆ D₀ := by
    intro y hy
    refine ⟨st.extAdm_sub τ hτ hy,fun _ => ?_⟩
    have hy' := hy
    rw [st.extAdm_eq τ hτ] at hy'
    obtain ⟨x,hx,rfl⟩ := hy'.2.1
    change X.axPt τ _ ∈ _ ∧ (∀ ω ∈ st.S, X.axPt τ _ ∉ _) ∧ ∀ σ : X.K.faces, _ → X.chart σ (X.axPt τ _) ∈ _
    rw [axPt_chart hx]
    refine ⟨hx,st.extAdm_disjoint_S τ hτ x hx hy,fun σ hs => ?_⟩
    exact st.extAdm_sub σ (st.coface_not_mem hτ hs)
      ((st.adm_face_trace σ τ (st.coface_not_mem hτ hs) hs x hx).mpr hy)
  let D : X.K.faces → Set (PL.𝔼 n) := fun σ => if σ = τ then D₀ else st.extDom σ
  have hDτ : D τ = D₀ := if_pos rfl
  have hDσ (σ) (h : σ ≠ τ) : D σ = st.extDom σ := if_neg h
  let st' := st.shrink D
    (fun σ hσ => by
      by_cases h : σ = τ
      · rw [h,hDτ]; exact hopen
      · rw [hDσ σ h]; exact st.extDom_open σ hσ)
    (fun σ hσ => by
      by_cases h : σ = τ
      · rw [h,hDτ]; exact hadm
      · rw [hDσ σ h]; exact st.extAdm_sub σ hσ)
    (fun σ hσ => by
      by_cases h : σ = τ
      · rw [h,hDτ]; exact fun y hy => hy.1
      · rw [hDσ σ h])
  refine ⟨st',?_,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  · intro s hs hp
    have hs' : s ∈ D τ := hs
    rw [hDτ] at hs'
    obtain ⟨g1,g2,g3⟩ := hs'.2 hp
    refine ⟨g1,g2,fun σ h => ?_⟩
    change _ ∈ D σ
    by_cases he : σ = τ
    · subst he
      rw [chart_axPt hp]; exact hs
    · rw [hDσ σ he]; exact g3 σ h
  · change D τ ⊆ _
    rw [hDτ]; exact fun y hy => hy.1

/-- Points of a tube around `τ` with foot in `C`. -/
def Polyhedron.tubeSet (X : Polyhedron n) (τ σ : X.K.faces) (C : Set (PL.𝔼 n)) (r : ℝ) :
    Set (PL.𝔼 n) := {y | ‖X.perp τ σ y‖ ≤ r ∧ X.foot τ σ y ∈ C}

theorem tubeSet_compact (h : τ.val ⊆ σ.val) {C : Set (PL.𝔼 n)} (hC : IsCompact C) (r : ℝ) :
    IsCompact (X.tubeSet τ σ C r) := by
  have h1 : IsCompact ((fun p : PL.𝔼 n × PL.𝔼 n => X.chart σ (X.axPt τ p.1)+p.2) ''
      (C ×ˢ closedBall 0 r)) := (hC.prod (isCompact_closedBall _ _)).image
    ((((X.chart_continuous σ).comp axPt_continuous).comp continuous_fst).add continuous_snd)
  refine h1.of_isClosed_subset ?_ ?_
  · exact (isClosed_le (perp_continuous (τ := τ) (σ := σ)).norm continuous_const).inter
      (hC.isClosed.preimage (foot_continuous (τ := τ) (σ := σ)))
  · rintro y ⟨h2,h3⟩
    exact ⟨(X.foot τ σ y,X.perp τ σ y),⟨h3,by simpa using h2⟩,tube_point h y⟩

/-- Thin tubes lie in the domains and meet only cofaces of `τ`. -/
theorem SkeletonState.AxisReady.tube_radius {st : SkeletonState X N} (R : st.AxisReady τ)
    (hτ : τ.val ∉ st.S) (hbdry : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ st.S)
    {C : Set (PL.𝔼 n)} (hC : IsCompact C) (hCD : ∀ s ∈ C, s ∈ X.axPlane τ → s ∈ st.extDom τ) :
    ∃ r₀ > 0, ∀ σ : X.K.faces, τ.val ⊆ σ.val → X.tubeSet τ σ C r₀ ⊆ st.extDom σ ∧
      ∀ x ∈ simplex σ.val, X.chart σ x ∈ X.tubeSet τ σ C r₀ →
        ∀ θ : X.K.faces, x ∈ simplex θ.val → τ.val ⊆ θ.val := by
  classical
  haveI : Finite X.K.faces := X.finite.to_subtype
  have key (σ : X.K.faces) (hs : τ.val ⊆ σ.val) (P : PL.𝔼 n → Prop)
      (h : ∀ s ∈ C, s ∈ X.axPlane τ → ∀ᶠ y in 𝓝 (X.chart σ (X.axPt τ s)), P y) :
      ∃ r₀ > 0, ∀ y ∈ X.tubeSet τ σ C r₀, P y := by
    by_contra hn
    have h1 (j : ℕ) : ∃ y ∈ X.tubeSet τ σ C (1/((j:ℝ)+1)), ¬P y := by
      by_contra h2; push_neg at h2
      exact hn ⟨_,by positivity,h2⟩
    choose y hy hbad using h1
    obtain ⟨s,hs',φ,hφ,hl⟩ := hC.tendsto_subseq fun j => (hy j).2
    have hsp : s ∈ X.axPlane τ := axPlane_closed.mem_of_tendsto hl
      (Eventually.of_forall fun j => foot_mem_plane hs _)
    have h2 : Tendsto (fun j => X.perp τ σ (y (φ j))) atTop (𝓝 0) :=
      squeeze_zero_norm (fun j => (hy (φ j)).1)
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
    have h3 := (((X.chart_continuous σ).comp (axPt_continuous (τ := τ))).tendsto s |>.comp hl).add h2
    rw [add_zero] at h3
    have h4 := h3.eventually (h s hs' hsp)
    obtain ⟨j,hj⟩ := h4.exists
    apply hbad (φ j)
    have := tube_point hs (y (φ j))
    simp only [Function.comp_apply] at hj
    rwa [this] at hj
  have h1 (σ : X.K.faces) : ∃ r₀ > 0, τ.val ⊆ σ.val → X.tubeSet τ σ C r₀ ⊆ st.extDom σ := by
    by_cases hs : τ.val ⊆ σ.val
    · obtain ⟨r₀,hr,h⟩ := key σ hs (· ∈ st.extDom σ) fun s hsC hsp =>
        (st.extDom_open σ (st.coface_not_mem hτ hs)).mem_nhds ((R s (hCD s hsC hsp) hsp).2.2 σ hs)
      exact ⟨r₀,hr,fun _ => h⟩
    · exact ⟨1,one_pos,fun h => (hs h).elim⟩
  have h2 (σ θ : X.K.faces) : ∃ r₀ > 0, τ.val ⊆ σ.val → ∀ x ∈ simplex σ.val,
      X.chart σ x ∈ X.tubeSet τ σ C r₀ → x ∈ simplex θ.val → τ.val ⊆ θ.val := by
    by_cases hs : τ.val ⊆ σ.val
    swap
    · exact ⟨1,one_pos,fun h => (hs h).elim⟩
    by_cases ht : τ.val ⊆ θ.val
    · exact ⟨1,one_pos,fun _ _ _ _ _ => ht⟩
    let Z : Set (PL.𝔼 n) := X.chart σ '' (simplex σ.val ∩ simplex θ.val)
    have hZ : IsClosed Z := (((σ.val.finite_toSet.isCompact_convexHull ℝ).inter
      (θ.val.finite_toSet.isCompact_convexHull ℝ)).image (X.chart_continuous σ)).isClosed
    obtain ⟨r₀,hr,h⟩ := key σ hs (· ∉ Z) fun s hsC hsp => by
      apply hZ.isOpen_compl.mem_nhds
      rintro ⟨x,⟨hx,hx'⟩,he⟩
      obtain ⟨g1,g2,-⟩ := R s (hCD s hsC hsp) hsp
      have : x = X.axPt τ s := X.faithful σ hx (simplex_mono hs g1) he
      rw [this] at hx'
      exact ht (st.coface_of_mem hbdry g1 g2 hx')
    exact ⟨r₀,hr,fun _ x hx hxt hxθ => (h _ hxt ⟨x,⟨hx,hxθ⟩,rfl⟩).elim⟩
  choose r₁ hr₁ h1 using h1
  choose r₂ hr₂ h2 using h2
  obtain ⟨a,ha,ha'⟩ := finite_pos_lower r₁ hr₁
  obtain ⟨b,hb,hb'⟩ := finite_pos_lower (fun p : X.K.faces × X.K.faces => r₂ p.1 p.2) (fun p => hr₂ _ _)
  have hsub {r r' : ℝ} (h : r ≤ r') (σ : X.K.faces) : X.tubeSet τ σ C r ⊆ X.tubeSet τ σ C r' :=
    fun y hy => ⟨hy.1.trans h,hy.2⟩
  refine ⟨min a b,lt_min ha hb,fun σ hs => ⟨?_,fun x hx hxt θ hxθ => ?_⟩⟩
  · exact (hsub ((min_le_left _ _).trans (ha' σ)) σ).trans (h1 σ hs)
  · exact h2 σ θ hs x hx (hsub ((min_le_right _ _).trans (hb' (σ,θ))) σ hxt) hxθ

/-- Derivatives of two exterior maps agree on common directions. -/
theorem SkeletonState.deriv_common (st : SkeletonState X N) (hσ : σ.val ∉ st.S) (hθ : θ.val ∉ st.S)
    {a y : PL.𝔼 X.m} (ha : a ∈ simplex σ.val) (ha' : a ∈ simplex θ.val) (hy : y ∈ simplex σ.val)
    (hy' : y ∈ simplex θ.val) (hd : X.chart σ a ∈ st.extDom σ) (hd' : X.chart θ a ∈ st.extDom θ) :
    fderiv ℝ (st.extMap σ) (X.chart σ a) (X.lin σ (y-a)) =
      fderiv ℝ (st.extMap θ) (X.chart θ a) (X.lin θ (y-a)) := by
  have hline (ω : X.K.faces) (hω : ω.val ∉ st.S) (hdω : X.chart ω a ∈ st.extDom ω) :
      HasDerivWithinAt (fun t : ℝ => st.extMap ω (X.chart ω (a+t • (y-a))))
        (fderiv ℝ (st.extMap ω) (X.chart ω a) (X.lin ω (y-a))) (Ici 0) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => X.chart ω a+t • X.lin ω (y-a)) (X.lin ω (y-a)) 0 := by
      have := ((hasDerivAt_id (0:ℝ)).smul_const (X.lin ω (y-a))).const_add (X.chart ω a)
      simpa using this
    have h2 : HasFDerivAt (st.extMap ω) (fderiv ℝ (st.extMap ω) (X.chart ω a))
        (X.chart ω a+(0:ℝ) • X.lin ω (y-a)) := by
      rw [zero_smul,add_zero]; exact (extMap_diff hω hdω).hasFDerivAt
    have h3 := h2.comp_hasDerivAt (0:ℝ) h1
    refine (h3.hasDerivWithinAt (s := Ici 0)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_) ?_
    · simp only [Function.comp_apply]; rw [X.chart_add,map_smul]
    · simp only [Function.comp_apply]; rw [X.chart_add,map_smul]
  have h1 := hline σ hσ hd
  have h2 := hline θ hθ hd'
  refine (uniqueDiffOn_Ici (0:ℝ) 0 self_mem_Ici).eq_deriv _ h1 (h2.congr_of_eventuallyEq ?_ ?_)
  · have hev (ω : X.K.faces) (hω : ω.val ∉ st.S) (hdω : X.chart ω a ∈ st.extDom ω) :
        ∀ᶠ t in 𝓝[Ici 0] (0:ℝ), X.chart ω (a+t • (y-a)) ∈ st.extDom ω := by
      have hc : ContinuousAt (fun t : ℝ => X.chart ω (a+t • (y-a))) 0 :=
        ((X.chart_continuous ω).comp (by fun_prop)).continuousAt
      apply nhdsWithin_le_nhds
      apply hc.preimage_mem_nhds
      rw [zero_smul,add_zero]; exact (st.extDom_open ω hω).mem_nhds hdω
    have h01 : ∀ᶠ t in 𝓝[Ici 0] (0:ℝ), t ∈ Icc (0:ℝ) 1 := Icc_mem_nhdsGE one_pos
    filter_upwards [hev σ hσ hd,hev θ hθ hd',h01] with t b1 b2 b3
    have hm (ω : X.K.faces) (c1 : a ∈ simplex ω.val) (c2 : y ∈ simplex ω.val) :
        a+t • (y-a) ∈ simplex ω.val := by
      have := (convex_convexHull ℝ (ω.val : Set (PL.𝔼 X.m))).add_smul_sub_mem c1 c2 b3
      exact this
    exact st.extMap_compat σ θ hσ hθ _ (hm σ ha hy) (hm θ ha' hy') b1 b2
  · rw [zero_smul,add_zero]
    exact st.extMap_compat σ θ hσ hθ _ ha ha' hd hd'

theorem SkeletonState.deriv_axis (st : SkeletonState X N) (hτ : τ.val ∉ st.S) (h : τ.val ⊆ σ.val)
    {a : PL.𝔼 X.m} (ha : a ∈ simplex τ.val) (hd : X.chart τ a ∈ st.extDom τ)
    (hd' : X.chart σ a ∈ st.extDom σ) {w : PL.𝔼 X.m} (hw : w ∈ faceSpan τ.val) :
    fderiv ℝ (st.extMap σ) (X.chart σ a) (X.lin σ w) =
      fderiv ℝ (st.extMap τ) (X.chart τ a) (X.lin τ w) := by
  rw [faceSpan_eq_span τ.val ha] at hw
  refine LinearMap.eqOn_span
    (f := (fderiv ℝ (st.extMap σ) (X.chart σ a)).toLinearMap ∘ₗ (X.lin σ).toLinearMap)
    (g := (fderiv ℝ (st.extMap τ) (X.chart τ a)).toLinearMap ∘ₗ (X.lin τ).toLinearMap) ?_ hw
  rintro _ ⟨x,hx,rfl⟩
  exact st.deriv_common (st.coface_not_mem hτ h) hτ (simplex_mono h ha) ha (simplex_mono h hx) hx hd' hd

/-- Splitting of the derivative of a coface map at a point of `τ`. -/
theorem SkeletonState.deriv_split (st : SkeletonState X N) (hτ : τ.val ∉ st.S) (h : τ.val ⊆ σ.val)
    {a : PL.𝔼 X.m} (ha : a ∈ simplex τ.val) (hd : X.chart τ a ∈ st.extDom τ)
    (hd' : X.chart σ a ∈ st.extDom σ) (z : PL.𝔼 n) :
    fderiv ℝ (st.extMap σ) (X.chart σ a) z =
      fderiv ℝ (st.extMap τ) (X.chart τ a) (X.footLin τ σ z)+
        fderiv ℝ (st.extMap σ) (X.chart σ a) (X.perpLin τ σ z) := by
  obtain ⟨w,hw,h1,h2⟩ := exists_ax_lift (τ := τ) h z
  conv_lhs => rw [← ax_add_perp (τ := τ) (σ := σ) z,map_add,← h1]
  rw [st.deriv_axis hτ h ha hd hd' hw,h2]

/-- Transverse derivatives agree on common faces. -/
theorem SkeletonState.deriv_perp_common (st : SkeletonState X N) (hτ : τ.val ∉ st.S)
    (h1 : τ.val ⊆ σ.val) (h2 : τ.val ⊆ θ.val) {a x : PL.𝔼 X.m} (ha : a ∈ simplex τ.val)
    (hd : X.chart τ a ∈ st.extDom τ) (hd₁ : X.chart σ a ∈ st.extDom σ)
    (hd₂ : X.chart θ a ∈ st.extDom θ) (hx : x ∈ simplex σ.val) (hx' : x ∈ simplex θ.val) :
    fderiv ℝ (st.extMap σ) (X.chart σ a) (X.perp τ σ (X.chart σ x)) =
      fderiv ℝ (st.extMap θ) (X.chart θ a) (X.perp τ θ (X.chart θ x)) := by
  have hσ := st.coface_not_mem hτ h1
  have hθ := st.coface_not_mem hτ h2
  have hb := X.ctr_mem τ
  obtain ⟨w,hw,h3,-⟩ := exists_ax_lift (τ := τ) h1 (X.chart σ x-X.chart σ (X.ctr τ))
  have h4 : X.lin θ w = X.axProj τ θ (X.chart θ x-X.chart θ (X.ctr τ)) := by
    rw [← trans_chart h1 h2 hx hx',← trans_axProj h1 h2,← h3,X.trans_lin h1 h2 hw]
  have hw' : a-X.ctr τ-w ∈ faceSpan τ.val := Submodule.sub_mem _ (sub_mem_faceSpan ha hb) hw
  have h5 : X.perp τ σ (X.chart σ x) = X.lin σ (x-a)+X.lin σ (a-X.ctr τ-w) := by
    unfold Polyhedron.perp
    rw [perpLin_apply,← h3,← X.lin_sub,← map_sub,← map_add]; congr 1; abel
  have h6 : X.perp τ θ (X.chart θ x) = X.lin θ (x-a)+X.lin θ (a-X.ctr τ-w) := by
    unfold Polyhedron.perp
    rw [perpLin_apply,← h4,← X.lin_sub,← map_sub,← map_add]; congr 1; abel
  rw [h5,h6,map_add,map_add,st.deriv_common hσ hθ (simplex_mono h1 ha) (simplex_mono h2 ha) hx hx'
    hd₁ hd₂,st.deriv_axis hτ h1 ha hd hd₁ hw',st.deriv_axis hτ h2 ha hd hd₂ hw']

end PL
