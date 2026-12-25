module

public import FaceStepBase
public import OldFaceCoverage
public import TransverseFan
public import JoinedFaceCommit
public import MaximalControlled

@[expose] public section

/-! Replacing the exterior map of one maximal unprocessed face. This is the
state-update part of §7 for a maximal face: all conditions on the new
exterior map are collected in the chart of the face. -/

noncomputable section
open Set Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {n N : ℕ} {X : Polyhedron n}

theorem contactDefect_nonpos_iff {σ : X.K.faces} {F : PL.𝔼 n → PL.𝔼 N}
    {mk : SkeletonMark X N} {y : PL.𝔼 n} :
    contactDefect X σ F mk y ≤ 0 ↔ ‖F y-mk.q‖ ≤ ‖y-X.chart σ mk.p‖ := by
  rw [contactDefect,dist_eq_norm,dist_eq_norm]
  constructor
  · intro h
    apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith
  · intro h
    have := pow_le_pow_left₀ (norm_nonneg _) h 2
    linarith

theorem contactDefect_neg_iff {σ : X.K.faces} {F : PL.𝔼 n → PL.𝔼 N}
    {mk : SkeletonMark X N} {y : PL.𝔼 n} :
    contactDefect X σ F mk y < 0 ↔ ‖F y-mk.q‖ < ‖y-X.chart σ mk.p‖ := by
  rw [contactDefect,dist_eq_norm,dist_eq_norm]
  constructor
  · intro h
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    linarith
  · intro h
    have := pow_lt_pow_left₀ h (norm_nonneg _) (two_ne_zero)
    linarith

theorem contactDefect_zero_iff {σ : X.K.faces} {F : PL.𝔼 n → PL.𝔼 N}
    {mk : SkeletonMark X N} {y : PL.𝔼 n} :
    contactDefect X σ F mk y = 0 ↔ ‖F y-mk.q‖ = ‖y-X.chart σ mk.p‖ := by
  rw [contactDefect,dist_eq_norm,dist_eq_norm]
  constructor
  · intro h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by linarith)
  · intro h
    rw [h]; ring

theorem DiffContactCond.mono {r : ℕ} {η η' : ℝ} {A : PL.𝔼 n →L[ℝ] PL.𝔼 N}
    {L : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n} {V : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 N} (hη : 0 ≤ η) (h : η ≤ η')
    (H : DiffContactCond η A L V) : DiffContactCond η' A L V where
  defect_bound := fun u => (H.defect_bound u).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη h 2) (sq_nonneg _))
  defect_pos := H.defect_pos
  slope_bound := fun u => (H.slope_bound u).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη h 2) (by
      by_cases hu : u = 0
      · simp [hu]
      · have := pow_le_pow_left₀ (norm_nonneg _) (H.defect_pos u hu).le 2
        linarith))

/-- The admissible set of a prospective exterior map. -/
def SkeletonState.adm (st : SkeletonState X N) (σ : X.K.faces) (V : PL.𝔼 n → PL.𝔼 N) :
    Set (PL.𝔼 n) :=
  {y ∈ st.extDom σ | y ∈ (X.chart σ) '' (simplex σ.val) ∧
    ∀ i : Fin st.numMarks, (st.marks i).p ∈ simplex σ.val →
      contactDefect X σ V (st.marks i) y ≤ 0}

/-- Tangent directions of a face, in its chart. -/
def Polyhedron.faceDir (X : Polyhedron n) (σ : X.K.faces) : Submodule ℝ (PL.𝔼 n) :=
  (affineSpan ℝ (X.chart σ '' simplex σ.val)).direction

/-- Chart-level conditions on a new exterior map of a maximal face. -/
structure SkeletonState.GoodExterior (st : SkeletonState X N) (σ : X.K.faces)
    (V : PL.𝔼 n → PL.𝔼 N) (η : ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 V (st.extDom σ)
  short : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x ∈ st.extDom σ, ∀ y ∈ st.extDom σ,
    dist (V x) (V y) ≤ c*dist x y
  imm : ∀ x ∈ st.extDom σ, Function.Injective (fderiv ℝ V x)
  compact : IsCompact (st.adm σ V)
  active : ∀ y ∈ st.adm σ V, ∃ z ∈ st.extAdm σ, ∀ i : Fin st.numMarks,
    (st.marks i).p ∈ simplex σ.val → contactDefect X σ V (st.marks i) y = 0 →
      contactDefect X σ (st.extMap σ) (st.marks i) z = 0
  avoid : ∀ x ∈ simplex σ.val, X.chart σ x ∈ st.adm σ V → ∀ ω ∈ st.S, x ∉ simplex ω
  bary : ∀ i : Fin st.numMarks, (st.marks i).p ∈ simplex σ.val →
    contactDefect X σ V (st.marks i) (X.chart σ (faceBarycenter σ.val)) < 0
  boundary : ∀ x ∈ simplex σ.val, ∀ ω ∈ st.S, x ∈ simplex ω →
    V (X.chart σ x) = st.extMap σ (X.chart σ x)
  contact : ∀ y ∈ st.adm σ V, ∀ I : Finset (Fin st.numMarks), I.Nonempty →
    (∀ i ∈ I, (st.marks i).p ∈ simplex σ.val ∧ contactDefect X σ V (st.marks i) y = 0) →
    ∀ (r : ℕ) (L : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n) (W : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 N),
      LinearMap.range L.toLinearMap = Submodule.span ℝ
        {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart σ (st.marks i).p-y} →
      (∀ i ∈ I, ∀ u : PL.𝔼 r, L u = X.chart σ (st.marks i).p-y → W u = (st.marks i).q-V y) →
      DiffContactCond η (fderiv ℝ V y) L W
  fan : ∀ y ∈ st.adm σ V, ∀ I : Finset (Fin st.numMarks), I.Nonempty →
    (∀ i ∈ I, (st.marks i).p ∈ simplex σ.val ∧ contactDefect X σ V (st.marks i) y = 0) →
    ∀ (r : ℕ) (L : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n),
      LinearMap.range L.toLinearMap = Submodule.span ℝ
        {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart σ (st.marks i).p-y} →
      ∀ h ∈ X.faceDir σ, (∀ z, ⟪L z,h⟫ = 0) → ∀ z s,
        |⟪fderiv ℝ V y (L z),fderiv ℝ V y h⟫| ≤
          Real.sqrt (‖z‖^2-‖fderiv ℝ V y (L z)‖^2)*(η*‖fderiv ℝ V y h-fderiv ℝ V y (L s)‖)

/-- Two different faces, one maximal with processed boundary, meet in the
processed subcomplex. -/
theorem SkeletonState.inter_processed (st : SkeletonState X N) (σ : X.K.faces)
    (hbdry : ∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S)
    (hmax : ∀ ω ∈ X.K.faces, σ.val ⊆ ω → ω = σ.val)
    (θ : X.K.faces) (h : θ ≠ σ) (x : PL.𝔼 X.m) (hx : x ∈ simplex σ.val)
    (hy : x ∈ simplex θ.val) : ∃ ω ∈ st.S, x ∈ simplex ω := by
  classical
  let ω := θ.val ∩ σ.val
  have hxω : x ∈ simplex ω := by
    unfold simplex ω
    rw [Finset.coe_inter]
    exact X.K.inter_subset_convexHull θ.property σ.property ⟨hy,hx⟩
  have hωne : ω.Nonempty := by
    by_contra h
    have hempty := Finset.not_nonempty_iff_eq_empty.mp h
    simp [simplex,hempty] at hxω
  have hsub : ω ⊆ σ.val := Finset.inter_subset_right
  have hproper : ω ⊂ σ.val := Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun he => by
    have hh : σ.val ⊆ θ.val := he ▸ Finset.inter_subset_left
    exact h (Subtype.ext (hmax θ.val θ.property hh))⟩
  exact ⟨ω,hbdry ω hproper ((X.K.isRelLowerSet_faces σ.property).2 hsub hωne),hxω⟩

theorem tangentSector_chart_mem (σ : X.K.faces) (x : PL.𝔼 X.m) (hx : x ∈ simplex σ.val)
    (u : PL.𝔼 X.m) (hu : u ∈ tangentSector σ.val x) : (X.chart σ).linear u ∈ X.faceDir σ := by
  obtain ⟨ε,hε,h⟩ := hu
  have h1 := h (ε/2) ⟨half_pos hε,half_lt_self hε⟩
  have h2 := AffineSubspace.vsub_mem_direction
    (subset_affineSpan ℝ _ (mem_image_of_mem (X.chart σ) h1))
    (subset_affineSpan ℝ _ (mem_image_of_mem (X.chart σ) hx))
  rw [← AffineMap.linearMap_vsub,vsub_eq_sub,add_sub_cancel_left,map_smul] at h2
  have h3 := (affineSpan ℝ (X.chart σ '' simplex σ.val)).direction.smul_mem (ε/2)⁻¹ h2
  rwa [smul_smul,inv_mul_cancel₀ (half_pos hε).ne',one_smul] at h3

/-- The chart is injective on tangent sectors of its own face. -/
theorem tangentSector_chart_injective (σ : X.K.faces) (x : PL.𝔼 X.m)
    (u v : PL.𝔼 X.m) (hu : u ∈ tangentSector σ.val x) (hv : v ∈ tangentSector σ.val x)
    (he : (X.chart σ).linear u = (X.chart σ).linear v) : u = v := by
  obtain ⟨ε,hε,h⟩ := hu
  obtain ⟨δ,hδ,h'⟩ := hv
  let t := min ε δ/2
  have ht : 0 < t := half_pos (lt_min hε hδ)
  have ht1 : t < ε := (half_lt_self (lt_min hε hδ)).trans_le (min_le_left _ _)
  have ht2 : t < δ := (half_lt_self (lt_min hε hδ)).trans_le (min_le_right _ _)
  have h1 := X.faithful σ (h t ⟨ht,ht1⟩) (h' t ⟨ht,ht2⟩) (by
    have e (w : PL.𝔼 X.m) : X.chart σ (x+t • w) = t • (X.chart σ).linear w+X.chart σ x := by
      rw [add_comm,← vadd_eq_add,AffineMap.map_vadd,map_smul,vadd_eq_add]
    rw [e,e,he])
  exact smul_right_injective _ ht.ne' (add_left_cancel h1)

set_option maxHeartbeats 1000000 in
open scoped Classical in
/-- Commit a new exterior map on a maximal unprocessed face, together with
the corresponding joined map. Marks and processed faces do not change. -/
theorem SkeletonState.replace_exterior (st : SkeletonState X N) (σ : X.K.faces)
    (hσ : σ.val ∉ st.S) (hbdry : ∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S)
    (hmax : ∀ ω ∈ X.K.faces, σ.val ⊆ ω → ω = σ.val)
    (V : PL.𝔼 n → PL.𝔼 N) (η : ℝ) (hη : st.η₀ ≤ η) (G : st.GoodExterior σ V η)
    (P : C(X, PL.𝔼 N))
    (hPold : ∀ x : X, (x.val ∉ simplex σ.val ∨ ∃ ω ∈ st.S, x.val ∈ simplex ω) → P x = st.P x)
    (hPshort : ∀ x y : X, x.val ∈ simplex σ.val → y.val ∈ simplex σ.val →
      dist (P x) (P y) ≤ dist (X.chart σ x.val) (X.chart σ y.val))
    (hPrep : ∀ x : X, x.val ∈ simplex σ.val → (∀ ω ∈ st.S, x.val ∉ simplex ω) →
      ∃ J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
        (fun i : st.faceMarks σ => (st.marks i.val).q) V,
        J.y ∈ st.adm σ V ∧ 0 < J.weight none ∧ J.point = X.chart σ x.val ∧ J.image = P x)
    (hPE : ∀ x : X, x.val ∈ simplex σ.val → X.chart σ x.val ∈ st.adm σ V →
      P x = V (X.chart σ x.val))
    (hloc : IsLocallyInjective P) :
    ∃ st' : SkeletonState X N, st'.S = st.S ∧ st'.P = P ∧
      st'.maxActiveMarks = st.maxActiveMarks ∧ st'.η₀ = η ∧
      st'.extDom σ = st.extDom σ ∧ st'.extMap σ = V ∧ st'.extAdm σ = st.adm σ V ∧
      ∀ p q, (∃ i, (st'.marks i).p = p ∧ (st'.marks i).q = q) ↔
        ∃ i, (st.marks i).p = p ∧ (st.marks i).q = q := by
  have hint := st.inter_processed σ hbdry hmax
  have hη0 := st.η₀_pos
  let F : X.K.faces → PL.𝔼 n → PL.𝔼 N := fun θ => if θ = σ then V else st.extMap θ
  let A : X.K.faces → Set (PL.𝔼 n) := fun θ => if θ = σ then st.adm σ V else st.extAdm θ
  have hF : F σ = V := if_pos rfl
  have hA : A σ = st.adm σ V := if_pos rfl
  have hF' (θ) (h : θ ≠ σ) : F θ = st.extMap θ := if_neg h
  have hA' (θ) (h : θ ≠ σ) : A θ = st.extAdm θ := if_neg h
  obtain ⟨c,hc0,hc1,hcs⟩ := G.short
  have hact (y) (hy : y ∈ st.adm σ V) : ∃ z ∈ st.extAdm σ,
      (Finset.univ.filter fun i : Fin st.numMarks =>
        (st.marks i).p ∈ simplex σ.val ∧ contactDefect X σ V (st.marks i) y = 0) ⊆
      (Finset.univ.filter fun i : Fin st.numMarks =>
        (st.marks i).p ∈ simplex σ.val ∧ contactDefect X σ (st.extMap σ) (st.marks i) z = 0) := by
    obtain ⟨z,hz,h⟩ := G.active y hy
    refine ⟨z,hz,fun i hi => ?_⟩
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _,hi.2.1,h i hi.2.1 hi.2.2⟩
  let b := X.chart σ (faceBarycenter σ.val)
  have hbdom : b ∈ st.extDom σ := (st.barycenter_strict_adm σ hσ).1
  let st' : SkeletonState X N :=
    { st with
      P := P
      P_short := fun θ x y hx hy => by
        by_cases h : θ = σ
        · subst h; exact hPshort x y hx hy
        · have hz (z : X) (hz : z.val ∈ simplex θ.val) : P z = st.P z := hPold z (by
            by_cases hh : z.val ∈ simplex σ.val
            · exact Or.inr (hint θ h z.val hh hz)
            · exact Or.inl hh)
          rw [hz x hx,hz y hy]
          exact st.P_short θ x y hx hy
      S_isom := fun θ hθ s => by
        intro C hC
        obtain ⟨B,hB,hBeq⟩ := st.S_isom θ hθ s hC
        exact ⟨B,hB,fun x hx => (hPold x (Or.inr ⟨θ.val,hθ,hx.1⟩)).trans (hBeq x hx)⟩
      marks_eq_P := fun i => by
        obtain ⟨ω,hω,hm⟩ := st.marks_in_S i
        rw [hPold _ (Or.inr ⟨ω,hω,hm⟩)]
        exact st.marks_eq_P i
      extMap := F
      extAdm := A
      extAdm_compact := fun θ hθ => by
        by_cases h : θ = σ
        · subst h; rw [hA]; exact G.compact
        · rw [hA' θ h]; exact st.extAdm_compact θ hθ
      extAdm_sub := fun θ hθ => by
        by_cases h : θ = σ
        · subst h; rw [hA]; exact fun y hy => hy.1
        · rw [hA' θ h]; exact st.extAdm_sub θ hθ
      extMap_smooth := fun θ hθ => by
        by_cases h : θ = σ
        · subst h; rw [hF]; exact G.smooth
        · rw [hF' θ h]; exact st.extMap_smooth θ hθ
      extMap_strict_short := fun θ hθ => by
        by_cases h : θ = σ
        · subst h; rw [hF]; exact G.short
        · rw [hF' θ h]; exact st.extMap_strict_short θ hθ
      extMap_imm := fun θ hθ => by
        by_cases h : θ = σ
        · subst h; rw [hF]; exact G.imm
        · rw [hF' θ h]; exact st.extMap_imm θ hθ
      extMap_compat := fun θ₁ θ₂ h₁ h₂ x hx₁ hx₂ hd₁ hd₂ => by
        by_cases h : θ₁ = σ
        · by_cases h' : θ₂ = σ
          · subst h; subst h'; rfl
          · obtain ⟨ω,hω,hxω⟩ := hint θ₂ h' x (h ▸ hx₁) hx₂
            rw [hF' θ₂ h']
            subst h
            rw [hF,G.boundary x hx₁ ω hω hxω]
            exact st.extMap_compat _ θ₂ h₁ h₂ x hx₁ hx₂ hd₁ hd₂
        · rw [hF' θ₁ h]
          by_cases h' : θ₂ = σ
          · obtain ⟨ω,hω,hxω⟩ := hint θ₁ h x (h' ▸ hx₂) hx₁
            subst h'
            rw [hF,G.boundary x hx₂ ω hω hxω]
            exact st.extMap_compat θ₁ _ h₁ h₂ x hx₁ hx₂ hd₁ hd₂
          · rw [hF' θ₂ h']
            exact st.extMap_compat θ₁ θ₂ h₁ h₂ x hx₁ hx₂ hd₁ hd₂
      P_eq_extMap := fun θ hθ x hx hy => by
        by_cases h : θ = σ
        · subst h; rw [hF]; rw [hA] at hy; exact hPE x hx hy
        · rw [hF' θ h]; rw [hA' θ h] at hy
          rw [hPold x (Or.inl fun hh => by
            obtain ⟨ω,hω,hxω⟩ := hint θ h x.val hh hx
            exact st.extAdm_disjoint_S θ hθ x.val hx hy ω hω hxω)]
          exact st.P_eq_extMap θ hθ x hx hy
      extAdm_eq := fun θ hθ => by
        by_cases h : θ = σ
        · subst h; rw [hA,hF]; rfl
        · rw [hA' θ h,hF' θ h]; exact st.extAdm_eq θ hθ
      extAdm_disjoint_S := fun θ hθ x hx hy => by
        by_cases h : θ = σ
        · subst h; rw [hA] at hy; exact G.avoid x hx hy
        · rw [hA' θ h] at hy; exact st.extAdm_disjoint_S θ hθ x hx hy
      activeMarks_card_le := fun θ hθ y hy => by
        by_cases h : θ = σ
        · subst h; rw [hA] at hy; rw [hF]
          obtain ⟨z,hz,hsub⟩ := hact y hy
          exact (Finset.card_le_card hsub).trans (st.activeMarks_card_le _ hθ z hz)
        · rw [hA' θ h] at hy; rw [hF' θ h]; exact st.activeMarks_card_le θ hθ y hy
      adm_face_trace := fun θ ω hθ hsub x hx => by
        by_cases h : θ = σ
        · subst h
          by_cases h' : ω = θ
          · subst h'; exact Iff.rfl
          · have hss : ω.val ⊂ θ.val := Finset.ssubset_iff_subset_ne.mpr
              ⟨hsub,fun he => h' (Subtype.ext he)⟩
            have hωS := hbdry ω.val hss ω.property
            have hxθ : x ∈ simplex θ.val := convexHull_mono (Finset.coe_subset.mpr hsub) hx
            rw [hA,hA' ω h']
            constructor
            · intro hy
              exact (G.avoid x hxθ hy ω.val hωS hx).elim
            · intro hy
              have := (st.adm_face_trace θ ω hθ hsub x hx).mpr hy
              exact (st.extAdm_disjoint_S θ hθ x hxθ this ω.val hωS hx).elim
        · have h' : ω ≠ σ := by
            rintro rfl
            exact h (Subtype.ext (hmax θ.val θ.property hsub))
          rw [hA' θ h,hA' ω h']
          exact st.adm_face_trace θ ω hθ hsub x hx
      active_in_min_face := fun θ ω hθ hsub x hx hy i hi hni => by
        by_cases h : θ = σ
        · subst h
          rw [hA] at hy
          by_cases h' : ω = θ
          · subst h'; exact (hni hi).elim
          · have hss : ω.val ⊂ θ.val := Finset.ssubset_iff_subset_ne.mpr
              ⟨hsub,fun he => h' (Subtype.ext he)⟩
            exact (G.avoid x (convexHull_mono (Finset.coe_subset.mpr hsub) hx) hy ω.val
              (hbdry ω.val hss ω.property) hx).elim
        · rw [hA' θ h] at hy; rw [hF' θ h]
          exact st.active_in_min_face θ ω hθ hsub x hx hy i hi hni
      active_in_processed_face := fun θ hθ y hy => by
        by_cases h : θ = σ
        · subst h; rw [hA] at hy; rw [hF]
          obtain ⟨z,hz,hsub⟩ := hact y hy
          intro act hne
          obtain ⟨ω,hω,hωσ,h1,h2⟩ := st.active_in_processed_face _ hθ z hz (hne.mono hsub)
          exact ⟨ω,hω,hωσ,fun i hi => h1 i (hsub hi),fun i hi j hj => h2 i (hsub hi) j (hsub hj)⟩
        · rw [hA' θ h] at hy; rw [hF' θ h]; exact st.active_in_processed_face θ hθ y hy
      barycenter_strict_adm := fun θ hθ => by
        by_cases h : θ = σ
        · subst h; rw [hA,hF]
          refine ⟨hbdom,G.bary,?_⟩
          intro y hy ρ w hρ hw hwa ht hwp he
          obtain ⟨z,hz,hsub⟩ := hact y hy
          have hwz (i) (hi : i ∉ st.faceMarks θ) : w i = 0 := by
            by_contra hn
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hwa i (lt_of_le_of_ne (hw i) (Ne.symm hn))).1⟩)
          have hsum (G' : Type) [AddCommMonoid G'] [Module ℝ G'] (g : Fin st.numMarks → G') :
              ∑ i, w i • g i = ∑ i : st.faceMarks θ, w i.val • g i.val :=
            sum_extend_weights (st.faceMarks θ) w (fun i => w i.val) (fun _ => rfl) hwz g
          have hsum1 : ∑ i, w i = ∑ i : st.faceMarks θ,w i.val := by
            simpa using hsum ℝ (fun _ => (1:ℝ))
          let J : MarkedJoin (fun i : st.faceMarks θ => X.chart θ (st.marks i.val).p)
              (fun i : st.faceMarks θ => (st.marks i.val).q) V :=
            { y := y
              weight := fun i => i.elim ρ (fun i => w i.val)
              nonneg := fun i => by cases i with
                | none => exact hρ.le
                | some i => exact hw _
              total := by rw [Fintype.sum_option]; change ρ+∑ i : st.faceMarks θ,w i.val = 1; rw [← hsum1]; exact ht
              admissible := fun i => contactDefect_nonpos_iff.mp (hy.2.2 i.val (st.faceMarks_mem θ i))
              contact := fun i hi => contactDefect_zero_iff.mp (hwa i.val hi).2
              rigid := fun i j hi hj => by
                have hi' := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hwa i.val hi⟩)
                have hj' := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hwa j.val hj⟩)
                obtain ⟨ω,_,_,_,h2⟩ := st.active_in_processed_face _ hθ z hz ⟨_,hi'⟩
                have := h2 _ hi' _ hj'
                rw [dist_eq_norm,dist_eq_norm] at this
                exact this.symm }
          let K : MarkedJoin (fun i : st.faceMarks θ => X.chart θ (st.marks i.val).p)
              (fun i : st.faceMarks θ => (st.marks i.val).q) V :=
            { y := b
              weight := fun i => i.elim 1 (fun _ => 0)
              nonneg := fun i => by cases i <;> norm_num
              total := by rw [Fintype.sum_option]; simp
              admissible := fun i => (contactDefect_neg_iff.mp (G.bary i.val (st.faceMarks_mem θ i))).le
              contact := fun i hi => (lt_irrefl _ hi).elim
              rigid := fun i j hi _ => (lt_irrefl _ hi).elim }
          have hJK : J.point = K.point := by
            have h1 : K.point = b := by
              simp [K,MarkedJoin.point,MarkedJoin.source,barycenter,Fintype.sum_option]
            have h2 : J.point = ρ • y+∑ i, w i • X.chart θ (st.marks i).p := by
              rw [hsum]
              simp [J,MarkedJoin.point,MarkedJoin.source,barycenter,Fintype.sum_option]
            rw [h1,h2]; exact he.symm
          have hyb : y = b := J.exterior_unique K (st.face_marks_short θ) c hc0 hc1
            (by simpa [dist_eq_norm] using hcs y hy.1 b hbdom) hρ one_pos hJK
          obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hwp.ne'
          have h3 := hwa i (lt_of_le_of_ne (hw i) (Ne.symm hi))
          have h4 := G.bary i h3.1
          rw [show X.chart θ (faceBarycenter θ.val) = y from hyb.symm,h3.2] at h4
          exact lt_irrefl _ h4
        · rw [hA' θ h,hF' θ h]; exact st.barycenter_strict_adm θ hθ
      P_join_repr := fun θ hθ x hx hn => by
        by_cases h : θ = σ
        · subst h; rw [hA,hF]
          obtain ⟨J,hJy,hJw,hJp,hJi⟩ := hPrep x hx hn
          let w : Fin st.numMarks → ℝ := fun i =>
            if h : i ∈ st.faceMarks θ then J.weight (some ⟨i,h⟩) else 0
          have hwf (i : st.faceMarks θ) : w i.val = J.weight (some i) := dif_pos i.property
          have hwz (i) (hi : i ∉ st.faceMarks θ) : w i = 0 := dif_neg hi
          have hsum (G' : Type) [AddCommMonoid G'] [Module ℝ G'] (g : Fin st.numMarks → G') :
              ∑ i, w i • g i = ∑ i : st.faceMarks θ, J.weight (some i) • g i.val :=
            sum_extend_weights (st.faceMarks θ) w (fun i => J.weight (some i)) hwf hwz g
          have hsum1 : ∑ i, w i = ∑ i : st.faceMarks θ,J.weight (some i) := by
            simpa using hsum ℝ (fun _ => (1:ℝ))
          refine ⟨J.y,J.weight none,w,hJy,hJw,fun i => ?_,fun i hi => ?_,?_,?_,?_⟩
          · by_cases hi : i ∈ st.faceMarks θ
            · rw [show w i = _ from hwf ⟨i,hi⟩]; exact J.nonneg _
            · rw [hwz i hi]
          · have hm : i ∈ st.faceMarks θ := by
              by_contra hh; rw [hwz i hh] at hi; exact lt_irrefl _ hi
            rw [show w i = _ from hwf ⟨i,hm⟩] at hi
            exact ⟨st.faceMarks_mem θ ⟨i,hm⟩,contactDefect_zero_iff.mpr (J.contact ⟨i,hm⟩ hi)⟩
          · have := J.total
            rw [Fintype.sum_option] at this
            rw [hsum1]; exact this
          · rw [hsum,← hJp]
            simp [MarkedJoin.point,MarkedJoin.source,barycenter,Fintype.sum_option]
          · rw [hsum,← hJi]
            simp [MarkedJoin.image,MarkedJoin.target,barycenter,Fintype.sum_option]
        · rw [hA' θ h,hF' θ h]
          rw [hPold x (Or.inl fun hh => by
            obtain ⟨ω,hω,hxω⟩ := hint θ h x.val hh hx
            exact hn ω hω hxω)]
          exact st.P_join_repr θ hθ x hx hn
      η₀ := η
      η₀_pos := hη0.trans_le hη
      diff_contact_cond := fun θ hθ y hy hr I hI hact' r L W hL hW => by
        by_cases h : θ = σ
        · subst h; rw [hA] at hy; rw [hF] at hact' hW ⊢
          exact G.contact y hy I hI hact' r L W hL hW
        · rw [hA' θ h] at hy; rw [hF' θ h] at hact' hW ⊢
          exact (st.diff_contact_cond θ hθ y hy hr I hI hact' r L W hL hW).mono hη0.le hη
      diff_fan_injective := fun θ₁ θ₂ h₁ h₂ x hx₁ hx₂ hy₁ hy₂ hr₁ hr₂ u hu v hv he => by
        by_cases h : θ₁ = σ
        · subst h
          rw [hA] at hy₁
          by_cases h' : θ₂ = θ₁
          · subst h'
            rw [hF] at he
            exact tangentSector_chart_injective _ x u v hu hv (G.imm _ hy₁.1 he)
          · obtain ⟨ω,hω,hxω⟩ := hint θ₂ h' x hx₁ hx₂
            exact (G.avoid x hx₁ hy₁ ω hω hxω).elim
        · by_cases h' : θ₂ = σ
          · subst h'
            rw [hA] at hy₂
            obtain ⟨ω,hω,hxω⟩ := hint θ₁ h x hx₂ hx₁
            exact (G.avoid x hx₂ hy₂ ω hω hxω).elim
          · rw [hA' _ h] at hy₁; rw [hA' _ h'] at hy₂; rw [hF' _ h,hF' _ h'] at he
            exact st.diff_fan_injective θ₁ θ₂ h₁ h₂ x hx₁ hx₂ hy₁ hy₂ hr₁ hr₂ u hu v hv he
      diff_fan_bound := fun θ₁ θ₂ h₁ h₂ x hx₁ hx₂ hy₁ hy₂ hr₁ hr₂ I hI hact' r L hL hn₁ hn₂ u hu v hv
          ho₁ ho₂ => by
        by_cases h : θ₁ = σ
        · subst h
          rw [hA] at hy₁
          by_cases h' : θ₂ = θ₁
          · subst h'
            rw [hF] at hact' ⊢
            let L' : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n := ⟨(X.chart θ₂).linear ∘ₗ L,hn₁⟩
            have hrange : LinearMap.range L'.toLinearMap = Submodule.span ℝ
                {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart θ₂ (st.marks i).p-X.chart θ₂ x} := by
              change LinearMap.range ((X.chart θ₂).linear ∘ₗ L) = _
              rw [LinearMap.range_comp,hL,Submodule.map_span]
              congr 1
              ext w
              constructor
              · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
                exact ⟨i,hi,by rw [← vsub_eq_sub,AffineMap.linearMap_vsub,vsub_eq_sub]⟩
              · rintro ⟨i,hi,rfl⟩
                exact ⟨_,⟨i,hi,rfl⟩,by rw [← vsub_eq_sub,AffineMap.linearMap_vsub,vsub_eq_sub]⟩
            intro D w z s
            have hf := G.fan (X.chart θ₂ x) hy₁ I hI (fun i hi => ⟨(hact' i hi).1,(hact' i hi).2.2.1⟩)
              r L' hrange ((X.chart θ₂).linear u-(X.chart θ₂).linear v)
              ((X.faceDir θ₂).sub_mem (tangentSector_chart_mem θ₂ x hx₁ u hu)
                (tangentSector_chart_mem θ₂ x hx₁ v hv))
              (fun z => by
                have a1 := ho₁ z
                have a2 := ho₂ z
                change ⟪(X.chart θ₂).linear (L z),_⟫ = 0
                rw [inner_sub_right,a1,a2,sub_zero]) z s
            rw [map_sub] at hf
            exact hf
          · obtain ⟨ω,hω,hxω⟩ := hint θ₂ h' x hx₁ hx₂
            exact (G.avoid x hx₁ hy₁ ω hω hxω).elim
        · by_cases h' : θ₂ = σ
          · subst h'
            rw [hA] at hy₂
            obtain ⟨ω,hω,hxω⟩ := hint θ₁ h x hx₂ hx₁
            exact (G.avoid x hx₂ hy₂ ω hω hxω).elim
          · rw [hA' _ h] at hy₁; rw [hA' _ h'] at hy₂; rw [hF' _ h,hF' _ h'] at hact' ⊢
            intro D w z s
            refine (st.diff_fan_bound θ₁ θ₂ h₁ h₂ x hx₁ hx₂ hy₁ hy₂ hr₁ hr₂ I hI hact' r L hL hn₁ hn₂
              u hu v hv ho₁ ho₂ z s).trans ?_
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hη (norm_nonneg _))
              (Real.sqrt_nonneg _)
      P_locInj := hloc }
  exact ⟨st',rfl,rfl,rfl,rfl,rfl,hF,hA,fun _ _ => Iff.rfl⟩

end PL
