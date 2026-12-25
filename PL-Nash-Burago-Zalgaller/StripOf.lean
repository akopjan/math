module

public import StripChart
public import StripAngle

@[expose] public section

/-! The strip data of a prepared face: `StripSetup` and its transverse frame,
from the conical form (34). -/

noncomputable section
open Set Metric Topology Filter Geometry
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL
variable {n N : ℕ} {X : Polyhedron n} {τ : X.K.faces} {st₀ : SkeletonState X N} {ζ tol : ℝ}
  {amp : ℝ → ℝ}

namespace ConicalFaceState
variable (P : ConicalFaceState X st₀ τ.val τ.property ζ amp tol)
  (C : StripCoord τ.val.card (X.axSub τ τ))

theorem axis_nonempty (hτ : τ.val ∉ P.state.S) : (P.axis C).Nonempty := by
  have h := (P.state.barycenter_admissible τ hτ).2
  refine ⟨C.pt (org X τ) (X.chart τ (faceBarycenter τ.val)) 0,C.height_pt _ _,?_⟩
  change C.ft _ (C.pt _ _ _) ∈ _
  rwa [C.ft_pt (o := org X τ) (P.state.adm_plane_ax hτ h)]

include C in
theorem gap_le_one (hτ : τ.val ∉ P.state.S) : P.gap ≤ 1 := by
  rcases P.gap_le C with h | h
  · exact h
  · obtain ⟨W,hW⟩ := P.axis_nonempty C hτ
    have := P.axis_sub C hW
    rw [h] at this
    exact this.elim

/-- Near the axis, points of the plane which are admissible for the old marks belong to the axis. -/
theorem axis_complete (hτ : τ.val ∉ P.state.S)
    (hbdry : ∀ η, η ⊂ τ.val → η ∈ X.K.faces → η ∈ P.state.S) :
    ∃ O, IsOpen O ∧ P.axis C ⊆ O ∧ ∀ x ∈ O, ⟪C.ν,x⟫ = 0 →
      (∀ i, ‖P.G C x-P.mq i‖ ≤ ‖x-P.mp C i‖) → x ∈ P.axis C := by
  classical
  obtain ⟨D₀,e1,e2,e3,e4⟩ := P.state.exists_plane_nhds hτ hbdry
  refine ⟨C.ft (org X τ) ⁻¹' D₀,e1.preimage C.ft_continuous,
    fun x hx => e2 hx.2,fun x hx hν hadm => ⟨hν,?_⟩⟩
  have hp : C.ft (org X τ) x ∈ X.axPlane τ := C.ft_mem x
  rw [P.state.extAdm_eq τ hτ]
  refine ⟨e3 hx,⟨_,e4 _ hx hp,chart_axPt hp⟩,fun i hi => ?_⟩
  have h1 := hadm ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have h2 := P.mp_dist C x ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  rw [hν] at h2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [h2,P.G_axis C hν] at h3
  unfold contactDefect
  rw [dist_eq_norm,dist_eq_norm]
  change ‖P.state.extMap τ (C.ft (org X τ) x)-(P.state.marks i).q‖^2 ≤
    ‖C.ft (org X τ) x-X.chart τ (P.state.marks i).p‖^2+0^2 at h3
  linarith

/-- The strip data of a prepared face. -/
theorem exists_setup (hτ : τ.val ∉ P.state.S) (hbdry : ∀ η, η ⊂ τ.val → η ∈ X.K.faces → η ∈ P.state.S)
    (hcodim : n < N) (hcard : τ.val.card ≤ n) (hζ : 0 ≤ ζ) (hη : P.state.η₀ ≤ 1) :
    ∃ Z : StripSetup τ.val.card N (P.state.faceMarks τ), Z.p = P.mp C ∧ Z.q = P.mq ∧ Z.F = P.G C ∧
      Z.A = P.axis C ∧ Z.Ω ⊆ P.dom C ∧ Z.η = P.state.η₀ ∧ Z.ζ = Real.sqrt (ζ^2+2*ζ) ∧
      Z.m = P.state.maxActiveMarks ∧ Z.ν = C.ν ∧ Z.gap = P.gap := by
  obtain ⟨Y,h1,h2,h3,h4,h5,h6,h7,h8⟩ := P.exists_flat C hτ hζ
  obtain ⟨O,hO,hAO,hcomp⟩ := P.axis_complete C hτ hbdry
  refine ⟨{
    toFlatContactData := Y
    pos := (X.K.nonempty_of_mem_faces τ.property).card_pos
    lt := hcard.trans_lt hcodim
    smooth_inf := by rw [h3]; exact (P.G_smooth C).mono h5
    ν := C.ν
    unit := C.unit
    plane := fun i => by rw [h1]; exact P.mp_height C i
    axis := fun t ht => by rw [h4] at ht; exact ht.1
    marks_short := fun i j => by rw [h1,h2]; exact P.mq_short C i j
    adm := fun t ht i => by rw [h4] at ht; rw [h1,h2,h3]; exact P.axis_adm C hτ ht i
    η_le := by rw [h6]; exact hη
    gap := P.gap
    gap_pos := P.gap_pos
    gap_le := P.gap_le_one C hτ
    strict := fun t ht v => by rw [h3]; exact P.fderiv_G_short C (h5 ht) v
    complete := ⟨O,hO,by rw [h4]; exact hAO,fun x hx hν hadm => by
      rw [h4]; rw [h1,h2,h3] at hadm; exact hcomp x hx hν hadm⟩ },
    h1,h2,h3,h4,h5,h6,h7,h8,rfl,rfl⟩

/-- The transverse frame along the strip. -/
def bW (W : PL.𝔼 τ.val.card) : PL.𝔼 (N-τ.val.card) →L[ℝ] PL.𝔼 N :=
  (P.frame (C.ft (org X τ) W) ⟪C.ν,W⟫).toContinuousLinearMap

theorem bW_smooth : ContDiffOn ℝ ∞ (P.bW C) (P.dom C) := by
  have h1 : ContDiffOn ℝ ∞ (fun W : PL.𝔼 τ.val.card => (C.ft (org X τ) W,⟪C.ν,W⟫)) (P.dom C) :=
    (C.ft_contDiff.prodMk (contDiff_const.inner ℝ contDiff_id)).contDiffOn
  exact P.frame_smooth.comp h1 fun W hW => ⟨hW.1,hW.2⟩

theorem bW_norm (W : PL.𝔼 τ.val.card) (h) : ‖P.bW C W h‖ = ‖h‖ :=
  (P.frame (C.ft (org X τ) W) ⟪C.ν,W⟫).norm_map h

theorem bW_perp {W : PL.𝔼 τ.val.card} (hW : W ∈ P.dom C) (z : PL.𝔼 τ.val.card) (h) :
    ⟪fderiv ℝ (P.G C) W z,P.bW C W h⟫ = 0 := by
  have h1 := P.frame_perp_axis _ hW.1 _ hW.2 h _ (E_axis C z)
  have h2 := P.frame_perp_normal _ hW.1 _ hW.2 h
  rw [P.fderiv_G C hW,real_inner_comm,inner_add_right,inner_smul_right]
  change ⟪P.frame (C.ft (org X τ) W) ⟪C.ν,W⟫ h,_⟫+
    P.lam*⟪C.ν,z⟫*⟪P.frame (C.ft (org X τ) W) ⟪C.ν,W⟫ h,P.normal (C.ft (org X τ) W)⟫ = 0
  rw [h2,mul_zero,add_zero]
  exact h1

/-- The frame of the conical form is a frame of the strip. -/
def stripFrame (Z : StripSetup τ.val.card N (P.state.faceMarks τ)) (h3 : Z.F = P.G C)
    (h5 : Z.Ω ⊆ P.dom C) : Z.Frame (PL.𝔼 (N-τ.val.card)) where
  b := P.bW C
  smooth := (P.bW_smooth C).mono h5
  norm := fun W _ h => P.bW_norm C W h
  perp := fun W hW z h => by rw [h3]; exact P.bW_perp C (h5 hW) z h

end ConicalFaceState
end PL
