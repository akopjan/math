module

public import StripCoord
public import ConicalAxis
public import ConicalState
public import StripFar

@[expose] public section

/-! The short strip `G(s,r) = A(s)+λ r e(s)` of a prepared face in strip coordinates,
its admissible axis and its contact data (§8). -/

noncomputable section
open Set Metric Topology Filter Geometry
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL
variable {n N : ℕ} {X : Polyhedron n} {τ : X.K.faces} {st₀ : SkeletonState X N} {ζ tol : ℝ}
  {amp : ℝ → ℝ}

section Cofaces
variable {axis : Option (Finset (PL.𝔼 X.m))} {σ : X.K.faces}

/-- Admissible points lie in the plane of their face, also for a state with an axis. -/
theorem SkeletonState.adm_plane_ax (st : SkeletonState X N axis) (hτ : τ.val ∉ st.S) {y : PL.𝔼 n}
    (hy : y ∈ st.extAdm τ) : y ∈ X.axPlane τ := by
  rw [st.extAdm_eq τ hτ] at hy
  obtain ⟨x,hx,rfl⟩ := hy.2.1
  exact chart_mem_plane hx

theorem SkeletonState.coface_not_mem_ax (st : SkeletonState X N axis) (hτ : τ.val ∉ st.S)
    (h : τ.val ⊆ σ.val) : σ.val ∉ st.S := fun hs => hτ (st.S_down _ hs _ h τ.property)

theorem SkeletonState.coface_of_mem_ax (st : SkeletonState X N axis)
    (hbdry : ∀ χ, χ ⊂ τ.val → χ ∈ X.K.faces → χ ∈ st.S) {x : PL.𝔼 X.m} (hx : x ∈ simplex τ.val)
    (h : ∀ χ ∈ st.S, x ∉ simplex χ) (hσ : x ∈ simplex σ.val) : τ.val ⊆ σ.val := by
  obtain ⟨ρ,h1,h2,h3⟩ := X.exists_inter_face τ σ x hx hσ
  by_contra hn
  have h4 : ρ.val ⊂ τ.val := lt_of_le_of_ne h1 (by rintro h5; exact hn (h5 ▸ h2))
  exact h ρ.val (hbdry _ h4 ρ.property) (h3 x hx hσ)

/-- Near the admissible set, the points of the plane of `τ` lie in `τ`. -/
theorem SkeletonState.exists_plane_nhds (st : SkeletonState X N axis) (hτ : τ.val ∉ st.S)
    (hbdry : ∀ χ, χ ⊂ τ.val → χ ∈ X.K.faces → χ ∈ st.S) :
    ∃ D₀ : Set (PL.𝔼 n), IsOpen D₀ ∧ st.extAdm τ ⊆ D₀ ∧ D₀ ⊆ st.extDom τ ∧
      ∀ y ∈ D₀, y ∈ X.axPlane τ → X.axPt τ y ∈ simplex τ.val := by
  classical
  let good : Set (PL.𝔼 n) := {s | X.axPt τ s ∈ simplex τ.val ∧ ∀ χ ∈ st.S, X.axPt τ s ∉ simplex χ}
  let D₀ : Set (PL.𝔼 n) := {y ∈ st.extDom τ | y ∈ X.axPlane τ → y ∈ good}
  refine ⟨D₀,?_,?_,fun y hy => hy.1,fun y hy hp => (hy.2 hp).1⟩
  · rw [isOpen_iff_mem_nhds]
    rintro y ⟨hy,hyg⟩
    have h0 := (st.extDom_open τ hτ).mem_nhds hy
    by_cases hp : y ∈ X.axPlane τ
    swap
    · filter_upwards [h0,axPlane_closed.isOpen_compl.mem_nhds hp] with z hz hz'
      exact ⟨hz,fun h => (hz' h).elim⟩
    obtain ⟨g1,g2⟩ := hyg hp
    obtain ⟨ρ,hρ,hρm⟩ := X.exists_carrier τ _ g1
    have hτρ : τ.val ⊆ ρ.val := st.coface_of_mem_ax hbdry g1 g2 (intrinsicInterior_subset hρ)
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
    have h2 : ∀ᶠ z in 𝓝 y, ∀ χ ∈ st.S, X.axPt τ z ∉ simplex χ := by
      rw [st.S.eventually_all]
      intro χ hχ
      have hc : IsClosed (simplex χ) := (χ.finite_toSet.isCompact_convexHull ℝ).isClosed
      exact axPt_continuous.continuousAt.preimage_mem_nhds (hc.isOpen_compl.mem_nhds (g2 χ hχ))
    filter_upwards [h0,h1,h2] with z b0 b1 b2
    exact ⟨b0,fun _ => ⟨b1,b2⟩⟩
  · intro y hy
    refine ⟨st.extAdm_sub τ hτ hy,fun _ => ?_⟩
    have hy' := hy
    rw [st.extAdm_eq τ hτ] at hy'
    obtain ⟨x,hx,rfl⟩ := hy'.2.1
    change X.axPt τ _ ∈ _ ∧ ∀ χ ∈ st.S, X.axPt τ _ ∉ _
    rw [axPt_chart hx]
    exact ⟨hx,st.extAdm_disjoint_S τ hτ x hx hy⟩

end Cofaces

namespace ConicalFaceState
variable (P : ConicalFaceState X st₀ τ.val τ.property ζ amp tol)
  (C : StripCoord τ.val.card (X.axSub τ τ))

/-- The origin of the plane of the face. -/
def org (X : Polyhedron n) (τ : X.K.faces) : PL.𝔼 n := X.chart τ (X.ctr τ)

/-- The longitudinal map. -/
def A : PL.𝔼 n → PL.𝔼 N := P.state.extMap τ

/-- The foot of a strip point. -/
def sft (W : PL.𝔼 τ.val.card) : PL.𝔼 n := C.ft (org X τ) W

/-- The strip map `G`. -/
def G (W : PL.𝔼 τ.val.card) : PL.𝔼 N := P.A (C.ft (org X τ) W)+(P.lam*⟪C.ν,W⟫) • P.normal (C.ft (org X τ) W)

/-- The domain of the strip. -/
def dom : Set (PL.𝔼 τ.val.card) := {W | C.ft (org X τ) W ∈ P.base ∧ ⟪C.ν,W⟫ ∈ Ioo (-P.radius) P.radius}

theorem ft_plane (W : PL.𝔼 τ.val.card) : C.ft (org X τ) W ∈ X.axPlane τ := C.ft_mem W

theorem dom_open : IsOpen (P.dom C) :=
  (P.base_open.preimage C.ft_continuous).inter
    (isOpen_Ioo.preimage (continuous_const.inner continuous_id))

/-- The derivative of the strip map. -/
theorem hasFDerivAt_G {W : PL.𝔼 τ.val.card} (hW : W ∈ P.dom C) :
    ∃ D : PL.𝔼 τ.val.card →L[ℝ] PL.𝔼 N, HasFDerivAt (P.G C) D W ∧
      ∀ z, D z = fderiv ℝ P.A (C.ft (org X τ) W) (C.E z)+
        (P.lam*⟪C.ν,W⟫) • fderiv ℝ P.normal (C.ft (org X τ) W) (C.E z)+
          (P.lam*⟪C.ν,z⟫) • P.normal (C.ft (org X τ) W) := by
  have hb := P.base_open.mem_nhds hW.1
  have h1 : HasFDerivAt P.A (fderiv ℝ P.A (C.ft (org X τ) W)) (C.ft (org X τ) W) :=
    ((P.axis_smooth.contDiffAt hb).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt P.normal (fderiv ℝ P.normal (C.ft (org X τ) W)) (C.ft (org X τ) W) :=
    ((P.normal_smooth.contDiffAt hb).differentiableAt (by simp)).hasFDerivAt
  have h3 := h1.comp W (C.hasFDerivAt_ft (o := org X τ) W)
  have h4 := h2.comp W (C.hasFDerivAt_ft (o := org X τ) W)
  have h5 : HasFDerivAt (fun W => P.lam*⟪C.ν,W⟫) (P.lam • innerSL ℝ C.ν) W :=
    (innerSL ℝ C.ν).hasFDerivAt.const_mul P.lam
  refine ⟨_,h3.add (h5.smul h4),fun z => ?_⟩
  change fderiv ℝ P.A (C.ft (org X τ) W) (C.E z)+((P.lam*⟪C.ν,W⟫) •
    fderiv ℝ P.normal (C.ft (org X τ) W) (C.E z)+(P.lam*⟪C.ν,z⟫) • P.normal (C.ft (org X τ) W)) = _
  abel

theorem G_smooth : ContDiffOn ℝ ∞ (P.G C) (P.dom C) := by
  have h1 : ContDiffOn ℝ ∞ (C.ft (org X τ)) (P.dom C) := C.ft_contDiff.contDiffOn
  have hm : MapsTo (C.ft (org X τ)) (P.dom C) P.base := fun W hW => hW.1
  have h2 := P.axis_smooth.comp h1 hm
  have h3 := P.normal_smooth.comp h1 hm
  have h4 : ContDiffOn ℝ ∞ (fun W : PL.𝔼 τ.val.card => P.lam*⟪C.ν,W⟫) (P.dom C) :=
    (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)).contDiffOn
  exact h2.add (h4.smul h3)

theorem fderiv_G {W : PL.𝔼 τ.val.card} (hW : W ∈ P.dom C) (z : PL.𝔼 τ.val.card) :
    fderiv ℝ (P.G C) W z = fderiv ℝ P.A (C.ft (org X τ) W) (C.E z)+
        (P.lam*⟪C.ν,W⟫) • fderiv ℝ P.normal (C.ft (org X τ) W) (C.E z)+
          (P.lam*⟪C.ν,z⟫) • P.normal (C.ft (org X τ) W) := by
  obtain ⟨D,h1,h2⟩ := P.hasFDerivAt_G C hW
  rw [h1.fderiv,h2]

theorem E_axis (z : PL.𝔼 τ.val.card) : C.E z ∈ X.axisDir τ τ.val := by
  rw [X.axisDir_eq]; exact C.E_mem z

/-- The strip shortens all vectors by a definite amount. -/
theorem fderiv_G_short {W : PL.𝔼 τ.val.card} (hW : W ∈ P.dom C) (z : PL.𝔼 τ.val.card) :
    ‖fderiv ℝ (P.G C) W z‖^2 ≤ (1-P.gap)*‖z‖^2 := by
  rw [P.fderiv_G C hW,C.norm_sq z]
  exact P.strip_short _ hW.1 _ hW.2 _ (E_axis C z) _

theorem gap_le : P.gap ≤ 1 ∨ P.dom C = ∅ := by
  by_cases h : (P.dom C).Nonempty
  · left
    obtain ⟨W,hW⟩ := h
    have h1 := P.fderiv_G_short C hW C.ν
    rw [C.unit] at h1
    nlinarith [sq_nonneg ‖fderiv ℝ (P.G C) W C.ν‖]
  · right; exact not_nonempty_iff_eq_empty.mp h

/-- The marks of the face in strip coordinates. -/
def mp (i : P.state.faceMarks τ) : PL.𝔼 τ.val.card :=
  C.pt (org X τ) (X.chart τ (P.state.marks i.val).p) 0

def mq (i : P.state.faceMarks τ) : PL.𝔼 N := (P.state.marks i.val).q

theorem mp_height (i) : ⟪C.ν,P.mp C i⟫ = 0 := C.height_pt _ _

theorem mark_plane (i : P.state.faceMarks τ) :
    X.chart τ (P.state.marks i.val).p-org X τ ∈ X.axSub τ τ :=
  chart_mem_plane (P.state.faceMarks_mem τ i)

theorem mp_ft (i) : C.ft (org X τ) (P.mp C i) = X.chart τ (P.state.marks i.val).p :=
  C.ft_pt (P.mark_plane i) _

theorem mp_dist (W : PL.𝔼 τ.val.card) (i) : ‖W-P.mp C i‖^2 =
    ‖C.ft (org X τ) W-X.chart τ (P.state.marks i.val).p‖^2+⟪C.ν,W⟫^2 := by
  rw [C.dist_sq (o := org X τ),P.mp_ft,P.mp_height,sub_zero]

theorem mp_dist' (i j) : ‖P.mp C i-P.mp C j‖ =
    ‖X.chart τ (P.state.marks i.val).p-X.chart τ (P.state.marks j.val).p‖ := by
  have h := P.mp_dist C (P.mp C i) j
  rw [P.mp_ft,P.mp_height] at h
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [h]; ring

theorem mq_short (i j) : ‖P.mq i-P.mq j‖ ≤ ‖P.mp C i-P.mp C j‖ := by
  rw [P.mp_dist' C]; exact P.state.face_marks_short τ i j

/-- The admissible axis in strip coordinates. -/
def axis : Set (PL.𝔼 τ.val.card) := {W | ⟪C.ν,W⟫ = 0 ∧ C.ft (org X τ) W ∈ P.state.extAdm τ}

variable (hτ : τ.val ∉ P.state.S)

include hτ in
theorem axis_compact : IsCompact (P.axis C) := by
  have h1 : P.axis C = (fun s => C.pt (org X τ) s 0) '' P.state.extAdm τ := by
    ext W
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨_,h2,by change C.pt _ _ 0 = W; rw [← h1,C.pt_ft]⟩
    · rintro ⟨s,hs,rfl⟩
      refine ⟨C.height_pt _ _,?_⟩
      change C.ft _ (C.pt _ _ _) ∈ _
      rwa [C.ft_pt (o := org X τ) (P.state.adm_plane_ax hτ hs)]
  rw [h1]
  exact (P.state.extAdm_compact τ hτ).image
    (C.pt_continuous.comp (continuous_id.prodMk continuous_const))

theorem axis_sub : P.axis C ⊆ P.dom C := fun W hW =>
  ⟨P.adm_sub_base hW.2,by rw [hW.1]; exact ⟨by linarith [P.radius_pos],P.radius_pos⟩⟩

theorem G_axis {W : PL.𝔼 τ.val.card} (hW : ⟪C.ν,W⟫ = 0) : P.G C W = P.A (C.ft (org X τ) W) := by
  unfold G; rw [hW,mul_zero,zero_smul,add_zero]

/-- Contact in the strip at the axis is contact in the chart of the face. -/
theorem axis_contact {W : PL.𝔼 τ.val.card} (hW : ⟪C.ν,W⟫ = 0) (i : P.state.faceMarks τ) :
    ‖P.G C W-P.mq i‖ = ‖W-P.mp C i‖ ↔
      contactDefect X τ (P.state.extMap τ) (P.state.marks i.val) (C.ft (org X τ) W) = 0 := by
  rw [contactDefect_eq_zero_iff,P.G_axis C hW]
  have h := P.mp_dist C W i
  rw [hW] at h
  have h1 : ‖W-P.mp C i‖ = ‖C.ft (org X τ) W-X.chart τ (P.state.marks i.val).p‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by rw [h]; ring)
  rw [h1]; rfl

include hτ in
theorem axis_adm {W : PL.𝔼 τ.val.card} (hW : W ∈ P.axis C) (i : P.state.faceMarks τ) :
    ‖P.G C W-P.mq i‖ ≤ ‖W-P.mp C i‖ := by
  have h1 := hW.2
  rw [P.state.extAdm_eq τ hτ] at h1
  have h2 := h1.2.2 i.val (P.state.faceMarks_mem τ i)
  unfold contactDefect at h2
  have h := P.mp_dist C W i
  rw [hW.1] at h
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [h,P.G_axis C hW.1,← dist_eq_norm,← dist_eq_norm]
  change dist (P.state.extMap τ _) (P.state.marks i.val).q^2 ≤ _
  change (1/2:ℝ)*(dist (P.state.extMap τ (C.ft (org X τ) W)) (P.state.marks i.val).q^2-_) ≤ 0 at h2
  linarith

theorem isom_E {W : PL.𝔼 τ.val.card} (hW : W ∈ P.axis C) (i : P.state.faceMarks τ) :
    C.E (P.mp C i-W) = X.chart τ (P.state.marks i.val).p-C.ft (org X τ) W := by
  rw [← C.ft_sub (o := org X τ),P.mp_ft]

include hτ in
theorem G_strict {x y : PL.𝔼 τ.val.card} (hx : x ∈ P.axis C) (hy : y ∈ P.axis C) (hxy : x ≠ y) :
    ‖P.G C x-P.G C y‖ < ‖x-y‖ := by
  obtain ⟨c,hc0,hc1,hs⟩ := P.state.extMap_strict_short τ hτ
  have h1 := hs _ (P.state.extAdm_sub τ hτ hx.2) _ (P.state.extAdm_sub τ hτ hy.2)
  rw [dist_eq_norm,dist_eq_norm] at h1
  have h2 := C.dist_sq (o := org X τ) x y
  rw [hx.1,hy.1,sub_self] at h2
  have h3 : ‖x-y‖ = ‖C.ft (org X τ) x-C.ft (org X τ) y‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by rw [h2]; ring)
  rw [P.G_axis C hx.1,P.G_axis C hy.1,h3]
  have h4 : 0 < ‖C.ft (org X τ) x-C.ft (org X τ) y‖ := by
    rw [← h3]; exact norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  exact h1.trans_lt (mul_lt_of_lt_one_left h4 hc1)

/-- The derivative on the axis splits orthogonally. -/
theorem fderiv_axis {W : PL.𝔼 τ.val.card} (hW : W ∈ P.axis C) (z : PL.𝔼 τ.val.card) :
    fderiv ℝ (P.G C) W z = fderiv ℝ P.A (C.ft (org X τ) W) (C.E z)+
      (P.lam*⟪C.ν,z⟫) • P.normal (C.ft (org X τ) W) ∧
    ‖fderiv ℝ (P.G C) W z‖^2 = ‖fderiv ℝ P.A (C.ft (org X τ) W) (C.E z)‖^2+(P.lam*⟪C.ν,z⟫)^2 := by
  have h1 := P.fderiv_G C (P.axis_sub C hW) z
  rw [hW.1,mul_zero,zero_smul,add_zero] at h1
  refine ⟨h1,?_⟩
  have hb := P.adm_sub_base hW.2
  have h2 := P.normal_perp _ hb _ (E_axis C z)
  change ⟪P.normal (C.ft (org X τ) W),fderiv ℝ P.A (C.ft (org X τ) W) (C.E z)⟫ = 0 at h2
  have h3 : ⟪fderiv ℝ P.A (C.ft (org X τ) W) (C.E z),P.normal (C.ft (org X τ) W)⟫ = 0 := by
    rw [real_inner_comm]; exact h2
  rw [h1,norm_add_sq_real,inner_smul_right,h3,norm_smul,P.normal_unit _ hb,mul_one,
    Real.norm_eq_abs,sq_abs]
  ring

include hτ in
theorem fderiv_inj {W : PL.𝔼 τ.val.card} (hW : W ∈ P.axis C) : Function.Injective (fderiv ℝ (P.G C) W) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  have h1 := (P.fderiv_axis C hW z).2
  rw [hz,norm_zero] at h1
  have h2 : ‖fderiv ℝ P.A (C.ft (org X τ) W) (C.E z)‖^2 = 0 := by
    nlinarith [sq_nonneg ‖fderiv ℝ P.A (C.ft (org X τ) W) (C.E z)‖,sq_nonneg (P.lam*⟪C.ν,z⟫)]
  have h3 : (P.lam*⟪C.ν,z⟫)^2 = 0 := by
    nlinarith [sq_nonneg ‖fderiv ℝ P.A (C.ft (org X τ) W) (C.E z)‖,sq_nonneg (P.lam*⟪C.ν,z⟫)]
  have h4 : ⟪C.ν,z⟫ = 0 := by
    rcases mul_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3) with h | h
    · exact absurd h P.lam_pos.ne'
    · exact h
  have h5 := P.state.extMap_imm τ hτ (C.ft (org X τ) W)
    ((immExterior_off (X := X) (τ := τ.val) (σ := τ) (fun h => h.ne rfl) _).symm.subset
      (P.state.extAdm_sub τ hτ hW.2))
  have h6 : C.E z = 0 := by
    apply h5
    rw [map_zero]
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)
  exact C.ext' (by rw [h6,map_zero]) (by rw [h4,inner_zero_right])

/-- The metric defect on the axis. -/
theorem defect_axis {W : PL.𝔼 τ.val.card} (hW : W ∈ P.axis C) (hζ : 0 ≤ ζ) (z : PL.𝔼 τ.val.card) :
    ‖z‖^2-‖fderiv ℝ (P.G C) W z‖^2 ≤ Real.sqrt (ζ^2+2*ζ)^2*‖z‖^2 := by
  rw [Real.sq_sqrt (by positivity),(P.fderiv_axis C hW z).2]
  have h1 := P.defect_bound _ hW.2 _ (E_axis C z)
  have h2 := C.norm_sq z
  have h3 : ‖C.E z‖^2-‖fderiv ℝ P.A (C.ft (org X τ) W) (C.E z)‖^2 ≤ ζ^2*‖C.E z‖^2 := h1
  have h4 : 1-P.lam^2 ≤ 2*ζ := by
    have := P.lam_near_one; have := P.lam_lt_one; have := P.lam_pos
    nlinarith
  have h5 : (1-P.lam^2)*⟪C.ν,z⟫^2 ≤ 2*ζ*⟪C.ν,z⟫^2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
  have h6 : 0 ≤ ζ*‖C.E z‖^2 := by positivity
  have h7 : 0 ≤ ζ^2*⟪C.ν,z⟫^2 := by positivity
  rw [h2]
  nlinarith

include hτ in
/-- The contact data of the strip along its axis. -/
theorem exists_flat (hζ : 0 ≤ ζ) : ∃ Y : FlatContactData τ.val.card N (P.state.faceMarks τ),
    Y.p = P.mp C ∧ Y.q = P.mq ∧ Y.F = P.G C ∧ Y.A = P.axis C ∧ Y.Ω ⊆ P.dom C ∧
      Y.η = P.state.η₀ ∧ Y.ζ = Real.sqrt (ζ^2+2*ζ) ∧ Y.m = P.state.maxActiveMarks := by
  classical
  have hreg : regularExterior X (some τ.val) τ (P.state.extDom τ) = P.state.extDom τ := by
    simp [regularExterior]
  have hK := P.axis_compact C hτ
  -- injectivity persists near the axis
  let Oi : Set (PL.𝔼 τ.val.card) := {W ∈ P.dom C | Function.Injective (fderiv ℝ (P.G C) W)}
  have hOi : IsOpen Oi := by
    have h1 : ContinuousOn (fderiv ℝ (P.G C)) (P.dom C) :=
      (P.G_smooth C).continuousOn_fderiv_of_isOpen (P.dom_open C) (by simp)
    exact h1.isOpen_inter_preimage (P.dom_open C) ContinuousLinearMap.isOpen_injective
  obtain ⟨Ω,hΩ,hKΩ,hΩi,c,hc0,hc1,hc⟩ := short_near_compact hK hOi
    (fun W hW => ⟨P.axis_sub C hW,P.fderiv_inj C hτ hW⟩)
    (((P.G_smooth C).of_le (by simp)).mono fun W hW => hW.1)
    (fun x hx y hy hxy => P.G_strict C hτ hx hy hxy) (fun x hx z hz => by
      have h1 := P.fderiv_G_short C (P.axis_sub C hx) z
      have h2 := norm_pos_iff.mpr hz
      have h3 := P.gap_pos
      refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (h1.trans_lt ?_)
      nlinarith [pow_pos h2 2])
  have hE {y : PL.𝔼 τ.val.card} (hy : y ∈ P.axis C) (i : P.state.faceMarks τ) :
      C.E (P.mp C i-y) = X.chart τ (P.state.marks i.val).p-C.ft (org X τ) y := P.isom_E C hy i
  have hperp {y : PL.𝔼 τ.val.card} (hy : y ∈ P.axis C) (i : P.state.faceMarks τ) :
      ⟪C.ν,P.mp C i-y⟫ = 0 := by rw [inner_sub_right,P.mp_height,hy.1,sub_zero]
  refine ⟨{
    p := P.mp C
    q := P.mq
    F := P.G C
    Ω := Ω
    A := P.axis C
    c := c
    η := P.state.η₀
    ζ := Real.sqrt (ζ^2+2*ζ)
    m := P.state.maxActiveMarks
    isOpen := hΩ
    compact := hK
    sub := hKΩ
    smooth := ((P.G_smooth C).of_le (by simp)).mono fun W hW => (hΩi hW).1
    c_nonneg := hc0
    c_lt := hc1
    short := fun x hx y hy => by rw [dist_eq_norm,dist_eq_norm]; exact hc x hx y hy
    imm := fun x hx => (hΩi hx).2
    ζ_nonneg := Real.sqrt_nonneg _
    η_nonneg := P.state.η₀_pos.le
    defect := fun y hy v => P.defect_axis C hy hζ v
    rigid := fun y hy i j hi hj => ?_
    functional := fun y hy => ?_
    card := fun y hy => ?_
    contact := fun y hy I hI hact r L V hrange hmap => ?_ },rfl,rfl,rfl,rfl,
      fun W hW => (hΩi hW).1,rfl,rfl,rfl⟩
  · have hi' := (P.axis_contact C hy.1 i).mp hi
    have hj' := (P.axis_contact C hy.1 j).mp hj
    let I := Finset.univ.filter (fun i : Fin P.state.numMarks =>
      (P.state.marks i).p ∈ simplex τ.val ∧
        contactDefect X τ (P.state.extMap τ) (P.state.marks i) (C.ft (org X τ) y) = 0)
    have hmi : i.val ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,P.state.faceMarks_mem τ i,hi'⟩
    have hmj : j.val ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,P.state.faceMarks_mem τ j,hj'⟩
    obtain ⟨_,_,_,_,h⟩ := P.state.active_in_processed_face τ hτ _ hy.2 ⟨i.val,hmi⟩
    have h1 := h _ hmi _ hmj
    rw [dist_eq_norm,dist_eq_norm] at h1
    rw [P.mp_dist' C]; exact h1.symm
  · obtain ⟨ell,hell⟩ := P.state.active_mass_functional τ hτ _ hy.2
    refine ⟨ell ∘ₗ C.E.toLinearMap,fun i hi => ?_⟩
    change ell (C.E (P.mp C i-y)) = 1
    rw [hE hy]
    exact hell i.val (P.state.faceMarks_mem τ i) ((P.axis_contact C hy.1 i).mp hi)
  · refine le_trans ?_ (P.state.activeMarks_card_le τ hτ _ hy.2)
    have hc := ncard_image_of_injective {i : P.state.faceMarks τ | ‖P.G C y-P.mq i‖ = ‖y-P.mp C i‖}
      (Subtype.val_injective : Function.Injective (fun i : P.state.faceMarks τ => i.val))
    refine hc.symm.le.trans ?_
    refine LE.le.trans ?_ (ncard_coe_finset _).le
    refine ncard_le_ncard ?_ (Finset.finite_toSet _)
    rintro _ ⟨i,hi,rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,P.state.faceMarks_mem τ i,(P.axis_contact C hy.1 i).mp hi⟩)
  · have hLperp (u : PL.𝔼 r) : ⟪C.ν,L u⟫ = 0 := by
      have h1 : L u ∈ Submodule.span ℝ {u : PL.𝔼 τ.val.card | ∃ i ∈ I, u = P.mp C i-y} := by
        rw [← hrange]; exact ⟨u,rfl⟩
      refine Submodule.span_induction (p := fun v _ => ⟪C.ν,v⟫ = 0) ?_ (inner_zero_right _) ?_ ?_ h1
      · rintro _ ⟨i,_,rfl⟩; exact hperp hy i
      · intro a b _ _ ha hb; rw [inner_add_right,ha,hb,add_zero]
      · intro a b _ hb; rw [inner_smul_right,hb,mul_zero]
    let L' : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n :=
      { toLinearMap := C.E.toLinearMap ∘ₗ L.toLinearMap
        norm_map' := fun u => by
          change ‖C.E (L u)‖ = _
          rw [C.E_norm _ (hLperp u),L.norm_map] }
    have hL' (u) : L' u = C.E (L u) := rfl
    have hyD := P.state.extAdm_sub τ hτ hy.2
    have h := P.state.diff_contact_cond τ hτ _ hy.2 (hreg.symm ▸ hyD)
      (I.map (Function.Embedding.subtype _)) hI.map (by
        intro i hi
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
        exact ⟨P.state.faceMarks_mem τ j,(P.axis_contact C hy.1 j).mp (hact j hj)⟩) r L' V (by
        change LinearMap.range (C.E.toLinearMap ∘ₗ L.toLinearMap) = _
        rw [LinearMap.range_comp,hrange,Submodule.map_span]
        congr 1
        ext u
        constructor
        · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
          exact ⟨i.val,Finset.mem_map_of_mem _ hi,hE hy i⟩
        · rintro ⟨_,hi,rfl⟩
          obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
          exact ⟨_,⟨j,hj,rfl⟩,hE hy j⟩) (by
        intro i hi u hu
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
        have h1 := hmap j hj u (by
          refine C.ext' ?_ (by rw [hLperp,hperp hy j])
          rw [← hL',hu]; exact (hE hy j).symm)
        rw [h1,P.G_axis C hy.1]; rfl)
    have hD (u : PL.𝔼 r) : fderiv ℝ (P.G C) y (L u) = fderiv ℝ (P.state.extMap τ) (C.ft (org X τ) y) (L' u) := by
      rw [(P.fderiv_axis C hy _).1,hLperp,mul_zero,zero_smul,add_zero]; rfl
    exact ⟨fun u => by rw [hD]; exact h.defect_bound u,fun u hu => by rw [hD]; exact h.defect_pos u hu,
      fun u => by rw [hD]; exact h.slope_bound u⟩

end ConicalFaceState
end PL
