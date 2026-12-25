module

public import AxisTube
public import NormalProjection
public import IncidentFan
public import UniformFan

@[expose] public section

/-! The linear model at a point of `τ`: the transverse derivatives of the
cofaces are turned into the orthogonal complement of the longitudinal
derivative. The path stays short, injective, and keeps the secant inequality
with the old constant. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {n N : ℕ} {X : Polyhedron n} {τ σ θ : X.K.faces}

/-- Ambient component of a direction of `σ` along `τ`. -/
def Polyhedron.axPart (X : Polyhedron n) (τ σ : X.K.faces) : PL.𝔼 X.m →L[ℝ] PL.𝔼 X.m :=
  (X.lift τ).comp ((X.footLin τ σ).comp (X.lin σ))

theorem axPart_mem (u : PL.𝔼 X.m) : X.axPart τ σ u ∈ faceSpan τ.val := lift_mem _

theorem lin_axPart (h : τ.val ⊆ σ.val) (u : PL.𝔼 X.m) :
    X.lin σ (X.axPart τ σ u) = X.axProj τ σ (X.lin σ u) ∧
      X.lin τ (X.axPart τ σ u) = X.footLin τ σ (X.lin σ u) := by
  obtain ⟨w,hw,h1,h2⟩ := exists_ax_lift (τ := τ) h (X.lin σ u)
  have h3 : X.axPart τ σ u = w := by
    change X.lift τ (X.footLin τ σ (X.lin σ u)) = w
    rw [← h2,lift_lin hw]
  rw [h3]; exact ⟨h1,h2⟩

theorem lin_trPart (h : τ.val ⊆ σ.val) (u : PL.𝔼 X.m) :
    X.lin σ (u-X.axPart τ σ u) = X.perpLin τ σ (X.lin σ u) := by
  rw [map_sub,(lin_axPart h u).1,perpLin_apply]

theorem sector_add_axis (h : τ.val ⊆ σ.val) {x : PL.𝔼 X.m}
    (hx : x ∈ intrinsicInterior ℝ (simplex τ.val)) {u w : PL.𝔼 X.m}
    (hu : u ∈ tangentSector σ.val x) (hw : w ∈ faceSpan τ.val) : u+w ∈ tangentSector σ.val x :=
  tangentSector_add σ.val x (simplex_mono h (intrinsicInterior_subset hx)) hu
    (tangentSector_mono h x (longitudinal_mem_tangentSector τ.val x hx w hw))

theorem axis_sector_smul {m : ℕ} {σ : Finset (PL.𝔼 m)} {v u : PL.𝔼 m}
    (hu : u ∈ tangentSector σ v) (a : ℝ) (ha : 0 < a) : a • u ∈ tangentSector σ v := by
  obtain ⟨ε,hε,h⟩ := hu
  refine ⟨ε/a,div_pos hε ha,fun t ht => ?_⟩
  rw [smul_smul]
  exact h (t*a) ⟨mul_pos ht.1 ha,(lt_div_iff₀ ha).mp ht.2⟩

theorem sector_scale (h : τ.val ⊆ σ.val) {x : PL.𝔼 X.m}
    (hx : x ∈ intrinsicInterior ℝ (simplex τ.val)) {u : PL.𝔼 X.m}
    (hu : u ∈ tangentSector σ.val x) {a : ℝ} (ha : 0 ≤ a) : a • u ∈ tangentSector σ.val x := by
  rcases ha.eq_or_lt with h0 | h0
  · rw [← h0,zero_smul]
    exact tangentSector_mono h x (longitudinal_mem_tangentSector τ.val x hx 0 (Submodule.zero_mem _))
  · exact axis_sector_smul hu a h0

/-- Longitudinal components are Lipschitz across two sectors. -/
theorem sector_foot_lip (h1 : τ.val ⊆ σ.val) (h2 : τ.val ⊆ θ.val) :
    ∃ C > 0, ∀ x ∈ simplex τ.val, ∀ u ∈ tangentSector σ.val x, ∀ v ∈ tangentSector θ.val x,
      ‖X.footLin τ σ (X.lin σ u)-X.footLin τ θ (X.lin θ v)‖ ≤ C*‖u-v‖ := by
  obtain ⟨C,hC,h⟩ := exists_tube_lip h1 h2
  refine ⟨C,hC,?_⟩
  rintro x hx u ⟨e₁,he₁,hu⟩ v ⟨e₂,he₂,hv⟩
  let e := min e₁ e₂/2
  have he : 0 < e := by have := lt_min he₁ he₂; simp only [e]; linarith
  have h3 : e < e₁ := by have := min_le_left e₁ e₂; have := lt_min he₁ he₂; simp only [e]; linarith
  have h4 : e < e₂ := by have := min_le_right e₁ e₂; have := lt_min he₁ he₂; simp only [e]; linarith
  have h5 := (h _ (hu e ⟨he,h3⟩) _ (hv e ⟨he,h4⟩)).1
  have hf (ω : X.K.faces) (ho : τ.val ⊆ ω.val) (a : PL.𝔼 X.m) :
      X.foot τ ω (X.chart ω (x+e • a)) = X.chart τ x+e • X.footLin τ ω (X.lin ω a) := by
    have := foot_sub (X := X) (τ := τ) (σ := ω) (X.chart ω (x+e • a)) (X.chart ω x)
    rw [foot_axis ho hx,X.chart_add,add_sub_cancel_left,map_smul,map_smul] at this
    rw [X.chart_add,map_smul]
    exact (sub_eq_iff_eq_add'.mp this)
  rw [hf σ h1,hf θ h2,add_sub_add_left_eq_sub,← smul_sub,add_sub_add_left_eq_sub,← smul_sub,
    norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos he] at h5
  nlinarith

namespace SkeletonState
variable (st : SkeletonState X N)

/-- Longitudinal derivative of the exterior map of `τ`. -/
def axB (τ : X.K.faces) (s : PL.𝔼 n) : X.axSub τ τ →L[ℝ] PL.𝔼 N :=
  (fderiv ℝ (st.extMap τ) s).comp (X.axSub τ τ).subtypeL

/-- Projection orthogonal to the longitudinal derivative. -/
def axQ (τ : X.K.faces) (s : PL.𝔼 n) : PL.𝔼 N →L[ℝ] PL.𝔼 N := orthQ (st.axB τ s)

variable {st}

theorem axB_inj (hτ : τ.val ∉ st.S) {s : PL.𝔼 n} (hs : s ∈ st.extDom τ) :
    Function.Injective (st.axB τ s) :=
  (st.extMap_imm τ hτ s hs).comp Subtype.val_injective

theorem axQ_axis (hτ : τ.val ∉ st.S) {s : PL.𝔼 n} (hs : s ∈ st.extDom τ) {w : PL.𝔼 n}
    (hw : w ∈ X.axSub τ τ) : st.axQ τ s (fderiv ℝ (st.extMap τ) s w) = 0 :=
  orthQ_range (axB_inj hτ hs) ⟨w,hw⟩

theorem inner_axQ (hτ : τ.val ∉ st.S) {s : PL.𝔼 n} (hs : s ∈ st.extDom τ) (a : PL.𝔼 N) {w : PL.𝔼 n}
    (hw : w ∈ X.axSub τ τ) : ⟪st.axQ τ s a,fderiv ℝ (st.extMap τ) s w⟫ = 0 :=
  inner_orthQ (axB_inj hτ hs) a ⟨w,hw⟩

theorem axQ_split (a : PL.𝔼 N) (s : PL.𝔼 n) : ∃ w ∈ X.axSub τ τ,
    a = st.axQ τ s a+fderiv ℝ (st.extMap τ) s w :=
  ⟨_,(pseudoInv (st.axB τ s) a).2,by
    change a = (a-st.axB τ s (pseudoInv (st.axB τ s) a))+st.axB τ s (pseudoInv (st.axB τ s) a)
    abel⟩

theorem footLin_mem (h : τ.val ⊆ σ.val) (z : PL.𝔼 n) : X.footLin τ σ z ∈ X.axSub τ τ := by
  obtain ⟨w,hw,-,h2⟩ := exists_ax_lift (τ := τ) h z
  rw [← h2]; exact lin_mem_axSub hw

/-- `a` is a point of `τ` at which all the exterior maps are defined. -/
structure AxPoint (st : SkeletonState X N) (τ : X.K.faces) (a : PL.𝔼 X.m) : Prop where
  mem : a ∈ simplex τ.val
  dom : ∀ σ : X.K.faces, τ.val ⊆ σ.val → X.chart σ a ∈ st.extDom σ

/-- The turning of the transverse derivative. -/
def turn (st : SkeletonState X N) (τ σ : X.K.faces) (a : PL.𝔼 X.m) (ν : ℝ) :
    PL.𝔼 n →L[ℝ] PL.𝔼 N :=
  (ν • (st.axQ τ (X.chart τ a)).comp (fderiv ℝ (st.extMap σ) (X.chart σ a))-
    fderiv ℝ (st.extMap σ) (X.chart σ a)).comp (X.perpLin τ σ)

theorem turn_apply (a : PL.𝔼 X.m) (ν : ℝ) (z : PL.𝔼 n) : st.turn τ σ a ν z =
    ν • st.axQ τ (X.chart τ a) (fderiv ℝ (st.extMap σ) (X.chart σ a) (X.perpLin τ σ z))-
      fderiv ℝ (st.extMap σ) (X.chart σ a) (X.perpLin τ σ z) := rfl

theorem turn_axis {a : PL.𝔼 X.m} {ν : ℝ} {z : PL.𝔼 n} (hz : z ∈ X.axSub τ σ) :
    st.turn τ σ a ν z = 0 := by
  rw [turn_apply,perpLin_of_mem hz,map_zero,map_zero,smul_zero,sub_zero]

section Single
variable (hτ : τ.val ∉ st.S) (h : τ.val ⊆ σ.val) {a : PL.𝔼 X.m} (ha : st.AxPoint τ a)
include hτ h ha

theorem AxPoint.split (z : PL.𝔼 n) : fderiv ℝ (st.extMap σ) (X.chart σ a) z =
    fderiv ℝ (st.extMap τ) (X.chart τ a) (X.footLin τ σ z)+
      fderiv ℝ (st.extMap σ) (X.chart σ a) (X.perpLin τ σ z) :=
  st.deriv_split hτ h ha.mem (ha.dom τ (Finset.Subset.refl _)) (ha.dom σ h) z

/-- The turned derivative as a convex combination. -/
theorem AxPoint.turn_eq (ν t : ℝ) (z : PL.𝔼 n) :
    (fderiv ℝ (st.extMap σ) (X.chart σ a)+t • st.turn τ σ a ν) z =
      (1-t) • fderiv ℝ (st.extMap σ) (X.chart σ a) z+
        t • (fderiv ℝ (st.extMap τ) (X.chart τ a) (X.footLin τ σ z)+
          ν • st.axQ τ (X.chart τ a) (fderiv ℝ (st.extMap σ) (X.chart σ a) (X.perpLin τ σ z))) := by
  change fderiv ℝ (st.extMap σ) (X.chart σ a) z+t • st.turn τ σ a ν z = _
  rw [turn_apply]
  have := ha.split hτ h z
  rw [this]
  module

theorem AxPoint.turn_short {c : ℝ} (hc : 0 ≤ c)
    (hl : ∀ v, ‖fderiv ℝ (st.extMap σ) (X.chart σ a) v‖ ≤ c*‖v‖) {ν t : ℝ} (hν : ν ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : ‖fderiv ℝ (st.extMap σ) (X.chart σ a)+t • st.turn τ σ a ν‖ ≤ c := by
  have hd := ha.dom τ (Finset.Subset.refl _)
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun z => ?_
  rw [ha.turn_eq hτ h]
  set A := fderiv ℝ (st.extMap τ) (X.chart τ a) (X.footLin τ σ z)
  set Y := fderiv ℝ (st.extMap σ) (X.chart σ a) (X.perpLin τ σ z)
  have h1 : ‖A‖ ≤ c*‖X.footLin τ σ z‖ := by
    have h2 := ha.split hτ h (X.axProj τ σ z)
    have h3 : X.footLin τ σ (X.axProj τ σ z) = X.footLin τ σ z := by
      rw [footLin_apply,footLin_apply,axProj_of_mem (axProj_mem z)]
    rw [h3,perpLin_of_mem (axProj_mem z),map_zero,add_zero] at h2
    change fderiv ℝ (st.extMap σ) (X.chart σ a) (X.axProj τ σ z) = A at h2
    rw [← h2,footLin_norm]; exact hl _
  have h2 : ‖ν • st.axQ τ (X.chart τ a) Y‖ ≤ c*‖X.perpLin τ σ z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hν.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hν.2).trans
      ((orthQ_norm_le (axB_inj hτ hd) Y).trans (hl _))
  have h3 : ‖A+ν • st.axQ τ (X.chart τ a) Y‖ ≤ c*‖z‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    have h4 : ⟪A,ν • st.axQ τ (X.chart τ a) Y⟫ = 0 := by
      rw [inner_smul_right,real_inner_comm,inner_axQ hτ hd Y (footLin_mem h z),mul_zero]
    rw [norm_add_sq_real,h4,mul_pow,tube_pythag (τ := τ) (σ := σ) z]
    have h5 := mul_self_le_mul_self (norm_nonneg _) h1
    have h6 := mul_self_le_mul_self (norm_nonneg _) h2
    nlinarith
  have h4 := norm_add_le ((1-t) • fderiv ℝ (st.extMap σ) (X.chart σ a) z)
    (t • (A+ν • st.axQ τ (X.chart τ a) Y))
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht.1,
    abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1-t)] at h4
  have h5 := mul_le_mul_of_nonneg_left (hl z) (by linarith [ht.2] : 0 ≤ 1-t)
  have h6 := mul_le_mul_of_nonneg_left h3 ht.1
  linarith

theorem AxPoint.turn_inj {ν t : ℝ} (hν : 0 < ν) (ht : t ∈ Icc (0:ℝ) 1) :
    Function.Injective (fderiv ℝ (st.extMap σ) (X.chart σ a)+t • st.turn τ σ a ν) := by
  have hd := ha.dom τ (Finset.Subset.refl _)
  have hB := axB_inj hτ hd
  rw [injective_iff_map_eq_zero]
  intro z hz
  rw [ha.turn_eq hτ h] at hz
  set Y := fderiv ℝ (st.extMap σ) (X.chart σ a) (X.perpLin τ σ z) with hY
  have h1 : st.axQ τ (X.chart τ a) (fderiv ℝ (st.extMap σ) (X.chart σ a) z) =
      st.axQ τ (X.chart τ a) Y := by
    rw [ha.split hτ h z,map_add,axQ_axis hτ hd (footLin_mem h z),zero_add]
  have h2 : (1-t+t*ν) • st.axQ τ (X.chart τ a) Y = 0 := by
    have h3 := congrArg (st.axQ τ (X.chart τ a)) hz
    rw [map_add,map_smul,map_smul,map_add,map_smul,h1,axQ_axis hτ hd (footLin_mem h z),zero_add,
      show st.axQ τ (X.chart τ a) (st.axQ τ (X.chart τ a) Y) = _ from orthQ_idem hB Y,map_zero] at h3
    change (1-t) • st.axQ τ (X.chart τ a) Y+t • ν • st.axQ τ (X.chart τ a) Y = 0 at h3
    rw [← h3]; module
  have h3 : 0 < 1-t+t*ν := by
    rcases ht.2.eq_or_lt with h4 | h4
    · rw [h4]; linarith
    · have := mul_nonneg ht.1 hν.le; linarith
  have h4 : st.axQ τ (X.chart τ a) Y = 0 := (smul_eq_zero.mp h2).resolve_left h3.ne'
  obtain ⟨v,hv,h5⟩ := axQ_split (st := st) (τ := τ) Y (X.chart τ a)
  rw [h4,zero_add] at h5
  obtain ⟨w,hw,h6⟩ := hv
  have h6' : X.lin τ w = v := h6
  have h7 : X.perpLin τ σ z = X.lin σ w := by
    apply st.extMap_imm σ (st.coface_not_mem hτ h) _ (ha.dom σ h)
    rw [st.deriv_axis hτ h ha.mem hd (ha.dom σ h) hw,h6',← h5]
  have h8 : X.perpLin τ σ z = 0 := by
    rw [← perpLin_perpLin,h7]; exact perpLin_of_mem (lin_mem_axSub hw)
  have h9 : Y = 0 := by rw [hY,h8,map_zero]
  have h10 := ha.split hτ h z
  rw [← hY,h9,add_zero] at h10
  rw [h9,map_zero,smul_zero,add_zero,h10] at hz
  have h11 : fderiv ℝ (st.extMap τ) (X.chart τ a) (X.footLin τ σ z) = 0 := by
    have : (1-t) • fderiv ℝ (st.extMap τ) (X.chart τ a) (X.footLin τ σ z)+
        t • fderiv ℝ (st.extMap τ) (X.chart τ a) (X.footLin τ σ z) =
        fderiv ℝ (st.extMap τ) (X.chart τ a) (X.footLin τ σ z) := by module
    rw [← this]; exact hz
  have h12 : X.footLin τ σ z = 0 := by
    apply st.extMap_imm τ hτ _ hd; rw [h11,map_zero]
  have h13 := tube_pythag (τ := τ) (σ := σ) z
  rw [h12,h8,norm_zero] at h13
  have : ‖z‖ = 0 := by
    have : ‖z‖^2 = 0 := by rw [h13]; ring
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  exact norm_eq_zero.mp this

end Single

/-- Contact components do not see the transverse part. -/
theorem comp_axis {ω : X.K.faces} (ho : τ.val ⊆ ω.val) {r : ℕ} {L : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m}
    (hLm : ∀ z, L z ∈ faceSpan τ.val) (t : ℝ) (u : PL.𝔼 X.m) :
    X.comp ω L (u-t • (u-X.axPart τ ω u)) = X.comp ω L u := by
  have h0 : X.comp ω L (u-X.axPart τ ω u) = 0 := by
    apply ext_of_inner_left
    intro z
    rw [← X.comp_inner,lin_trPart ho,inner_zero_right,real_inner_comm]
    exact inner_perpLin _ (lin_mem_axSub (hLm z))
  have h3 := X.comp_add ω L (u-t • (u-X.axPart τ ω u)) (t • (u-X.axPart τ ω u))
  rw [X.comp_smul,h0,smul_zero,add_zero,sub_add_cancel] at h3
  exact h3.symm

set_option maxHeartbeats 1000000 in
/-- The secants of the turned maps at an admissible point of `τ`. -/
theorem turn_pair (hτ : τ.val ∉ st.S) (hbdry : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ st.S)
    (h1 : τ.val ⊆ σ.val) (h2 : τ.val ⊆ θ.val) {x : PL.𝔼 X.m} (ha : st.AxPoint τ x)
    (had : X.chart τ x ∈ st.extAdm τ) {ν : ℝ} (hν : 0 < ν) :
    ∃ c > 0, ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ tangentSector σ.val x, ∀ v ∈ tangentSector θ.val x,
      c*‖u-v‖ ≤ ‖st.dext σ x u-st.dext θ x v+
        t • (st.turn τ σ x ν (X.lin σ u)-st.turn τ θ x ν (X.lin θ v))‖ ∧
      st.PairBound σ θ x st.η₀ u v (st.dext σ x u-st.dext θ x v+
        t • (st.turn τ σ x ν (X.lin σ u)-st.turn τ θ x ν (X.lin θ v))) := by
  have hσ := st.coface_not_mem hτ h1
  have hθ := st.coface_not_mem hτ h2
  have hx := ha.mem
  have hxσ := simplex_mono h1 hx
  have hxθ := simplex_mono h2 hx
  have hd := ha.dom τ (Finset.Subset.refl _)
  have hrel := st.admissible_trace_relativeInterior τ hτ hbdry x hx had
  have haσ := (st.adm_face_trace σ τ hσ h1 x hx).mpr had
  have haθ := (st.adm_face_trace θ τ hθ h2 x hx).mpr had
  obtain ⟨c,hc,hlow⟩ := st.incident_secant_lower x
  have hlow' (u) (hu : u ∈ tangentSector σ.val x) (v) (hv : v ∈ tangentSector θ.val x) :
      c*‖u-v‖ ≤ ‖st.dext σ x u-st.dext θ x v‖ :=
    hlow σ θ hσ hθ hxσ hxθ haσ haθ (ha.dom σ h1) (ha.dom θ h2) u hu v hv
  obtain ⟨C,hC,hfoot⟩ := sector_foot_lip (X := X) h1 h2
  obtain ⟨c₂,hc₂,hlin⟩ := X.lin_lower τ
  let Q := st.axQ τ (X.chart τ x)
  -- lower bound for the normal component
  let M := 1+C/c₂
  have hM : 0 < M := by positivity
  let a (u : PL.𝔼 X.m) := u-X.axPart τ σ u
  let b (v : PL.𝔼 X.m) := v-X.axPart τ θ v
  have haS (u) (hu : u ∈ tangentSector σ.val x) : a u ∈ tangentSector σ.val x := by
    simp only [a,sub_eq_add_neg]
    exact sector_add_axis h1 hrel hu (Submodule.neg_mem _ (axPart_mem u))
  have hbS (v) (hv : v ∈ tangentSector θ.val x) : b v ∈ tangentSector θ.val x := by
    simp only [b,sub_eq_add_neg]
    exact sector_add_axis h2 hrel hv (Submodule.neg_mem _ (axPart_mem v))
  have hfa (u) : X.footLin τ σ (X.lin σ (a u)) = 0 := by
    simp only [a]; rw [lin_trPart h1,footLin_perpLin]
  have hfb (v) : X.footLin τ θ (X.lin θ (b v)) = 0 := by
    simp only [b]; rw [lin_trPart h2,footLin_perpLin]
  have hQlow (u) (hu : u ∈ tangentSector σ.val x) (v) (hv : v ∈ tangentSector θ.val x) :
      c/M*‖a u-b v‖ ≤ ‖Q (st.dext σ x (a u)-st.dext θ x (b v))‖ := by
    obtain ⟨z,⟨w,hw,hwz⟩,h3⟩ := axQ_split (st := st) (τ := τ) (st.dext σ x (a u)-st.dext θ x (b v))
      (X.chart τ x)
    have hwz' : X.lin τ w = z := hwz
    have h4 : st.dext σ x w = fderiv ℝ (st.extMap τ) (X.chart τ x) z := by
      rw [← hwz']; exact st.deriv_axis hτ h1 hx hd (ha.dom σ h1) hw
    have h5 : Q (st.dext σ x (a u)-st.dext θ x (b v)) = st.dext σ x (a u-w)-st.dext θ x (b v) := by
      rw [map_sub (st.dext σ x) (a u) w,h4]
      have h6 : Q (st.dext σ x (a u)-st.dext θ x (b v)) =
        (st.dext σ x (a u)-st.dext θ x (b v))-fderiv ℝ (st.extMap τ) (X.chart τ x) z :=
          eq_sub_of_add_eq h3.symm
      rw [h6]; abel
    have hs : a u-w ∈ tangentSector σ.val x := by
      rw [sub_eq_add_neg]; exact sector_add_axis h1 hrel (haS u hu) (Submodule.neg_mem _ hw)
    have h6 := hlow' _ hs _ (hbS v hv)
    have h7 := hfoot x hx _ hs _ (hbS v hv)
    rw [map_sub (X.lin σ),map_sub,hfa,hfb,zero_sub,sub_zero,norm_neg,footLin_lin h1 hw] at h7
    have h8 := (hlin w hw).trans h7
    have h9 : ‖w‖ ≤ C/c₂*‖a u-w-b v‖ := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hc₂]; linarith
    have h10 : ‖a u-b v‖ ≤ M*‖a u-w-b v‖ := by
      have : a u-b v = (a u-w-b v)+w := by abel
      rw [this]
      refine (norm_add_le _ _).trans ?_
      simp only [M]; rw [add_mul,one_mul]; linarith
    rw [h5]
    refine le_trans ?_ h6
    rw [div_mul_eq_mul_div,div_le_iff₀ hM]
    calc c*‖a u-b v‖ ≤ c*(M*‖a u-w-b v‖) := mul_le_mul_of_nonneg_left h10 hc.le
      _ = _ := by ring
  -- decomposition of the vector
  have hturn (t : ℝ) (u v : PL.𝔼 X.m) : st.dext σ x u-st.dext θ x v+
      t • (st.turn τ σ x ν (X.lin σ u)-st.turn τ θ x ν (X.lin θ v)) =
      (st.dext σ x (u-t • a u)-st.dext θ x (v-t • b v))+
        (t*ν) • Q (st.dext σ x (a u)-st.dext θ x (b v)) := by
    have e1 : st.turn τ σ x ν (X.lin σ u) = ν • Q (st.dext σ x (a u))-st.dext σ x (a u) := by
      rw [turn_apply,← lin_trPart h1]; rfl
    have e2 : st.turn τ θ x ν (X.lin θ v) = ν • Q (st.dext θ x (b v))-st.dext θ x (b v) := by
      rw [turn_apply,← lin_trPart h2]; rfl
    rw [e1,e2]
    simp only [map_sub,map_smul]
    module
  have hutS (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (u) (hu : u ∈ tangentSector σ.val x) :
      u-t • a u ∈ tangentSector σ.val x := by
    have : u-t • a u = (1-t) • u+t • X.axPart τ σ u := by simp only [a]; module
    rw [this]
    exact sector_add_axis h1 hrel (sector_scale h1 hrel hu (by linarith [ht.2]))
      (Submodule.smul_mem _ _ (axPart_mem u))
  have hvtS (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (v) (hv : v ∈ tangentSector θ.val x) :
      v-t • b v ∈ tangentSector θ.val x := by
    have : v-t • b v = (1-t) • v+t • X.axPart τ θ v := by simp only [b]; module
    rw [this]
    exact sector_add_axis h2 hrel (sector_scale h2 hrel hv (by linarith [ht.2]))
      (Submodule.smul_mem _ _ (axPart_mem v))
  -- longitudinal and normal components
  have hsplit (ω : X.K.faces) (ho : τ.val ⊆ ω.val) (t : ℝ) (u : PL.𝔼 X.m) :
      st.dext ω x (u-t • (u-X.axPart τ ω u)) =
        fderiv ℝ (st.extMap τ) (X.chart τ x) (X.lin τ (X.axPart τ ω u))+
          (1-t) • st.dext ω x (u-X.axPart τ ω u) := by
    have e1 : u-t • (u-X.axPart τ ω u) = X.axPart τ ω u+(1-t) • (u-X.axPart τ ω u) := by module
    rw [e1,map_add,map_smul]
    congr 1
    exact st.deriv_axis hτ ho hx hd (ha.dom ω ho) (axPart_mem u)
  have hdec (t : ℝ) (u v : PL.𝔼 X.m) : ∃ p ∈ X.axSub τ τ,
      st.dext σ x (u-t • a u)-st.dext θ x (v-t • b v) =
        fderiv ℝ (st.extMap τ) (X.chart τ x) p+(1-t) • Q (st.dext σ x (a u)-st.dext θ x (b v)) := by
    obtain ⟨y,hy,h3⟩ := axQ_split (st := st) (τ := τ) (st.dext σ x (a u)-st.dext θ x (b v))
      (X.chart τ x)
    refine ⟨X.lin τ (X.axPart τ σ u)-X.lin τ (X.axPart τ θ v)+(1-t) • y,
      Submodule.add_mem _ (Submodule.sub_mem _ (lin_mem_axSub (axPart_mem u))
        (lin_mem_axSub (axPart_mem v))) (Submodule.smul_mem _ _ hy),?_⟩
    have e2 : (1-t) • (st.dext σ x (a u)-st.dext θ x (b v)) =
        (1-t) • (Q (st.dext σ x (a u)-st.dext θ x (b v))+
          fderiv ℝ (st.extMap τ) (X.chart τ x) y) := congrArg _ h3
    have e3 := hsplit σ h1 t u
    have e4 := hsplit θ h2 t v
    change st.dext σ x (u-t • a u) = _+(1-t) • st.dext σ x (a u) at e3
    change st.dext θ x (v-t • b v) = _+(1-t) • st.dext θ x (b v) at e4
    rw [smul_sub,smul_add,sub_eq_iff_eq_add] at e2
    rw [e3,e4,e2,map_add (fderiv ℝ (st.extMap τ) (X.chart τ x)),map_sub (fderiv ℝ (st.extMap τ) (X.chart τ x)),map_smul]
    abel
  have horth (p : PL.𝔼 n) (hp : p ∈ X.axSub τ τ) (e : PL.𝔼 N) :
      ⟪fderiv ℝ (st.extMap τ) (X.chart τ x) p,Q e⟫ = 0 := by
    rw [real_inner_comm]; exact inner_axQ hτ hd _ hp
  -- comparison of norms after subtraction of a longitudinal vector
  have hmono (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (u v : PL.𝔼 X.m) (z : PL.𝔼 n) (hz : z ∈ X.axSub τ τ) :
      ‖(st.dext σ x (u-t • a u)-st.dext θ x (v-t • b v))-fderiv ℝ (st.extMap τ) (X.chart τ x) z‖ ≤
        ‖((st.dext σ x (u-t • a u)-st.dext θ x (v-t • b v))+
          (t*ν) • Q (st.dext σ x (a u)-st.dext θ x (b v)))-
            fderiv ℝ (st.extMap τ) (X.chart τ x) z‖ := by
    obtain ⟨p,hp,h3⟩ := hdec t u v
    rw [h3]
    set q := Q (st.dext σ x (a u)-st.dext θ x (b v)) with hq
    have e1 : fderiv ℝ (st.extMap τ) (X.chart τ x) p+(1-t) • q-
        fderiv ℝ (st.extMap τ) (X.chart τ x) z =
        fderiv ℝ (st.extMap τ) (X.chart τ x) (p-z)+(1-t) • q := by rw [map_sub]; abel
    have e2 : fderiv ℝ (st.extMap τ) (X.chart τ x) p+(1-t) • q+(t*ν) • q-
        fderiv ℝ (st.extMap τ) (X.chart τ x) z =
        fderiv ℝ (st.extMap τ) (X.chart τ x) (p-z)+(1-t+t*ν) • q := by rw [map_sub]; module
    rw [e1,e2]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_add_sq_real,norm_add_sq_real,inner_smul_right,inner_smul_right,
      horth _ (Submodule.sub_mem _ hp hz),norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      mul_pow,mul_pow,sq_abs,sq_abs]
    have h4 : (1-t)^2 ≤ (1-t+t*ν)^2 := by
      have h5 : 0 ≤ t*ν := mul_nonneg ht.1 hν.le
      have h6 : 0 ≤ 1-t := by linarith [ht.2]
      exact pow_le_pow_left₀ h6 (by linarith) 2
    have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖q‖)
    linarith
  refine ⟨c/(1+M/ν),by positivity,fun t ht u hu v hv => ?_⟩
  rw [hturn]
  set W₀ := st.dext σ x (u-t • a u)-st.dext θ x (v-t • b v) with hW₀
  set q := Q (st.dext σ x (a u)-st.dext θ x (b v)) with hq
  constructor
  · have h3 : c*‖(u-t • a u)-(v-t • b v)‖ ≤ ‖W₀+(t*ν) • q‖ := by
      refine (hlow' _ (hutS t ht u hu) _ (hvtS t ht v hv)).trans ?_
      have := hmono t ht u v 0 (Submodule.zero_mem _)
      rwa [map_zero,sub_zero,sub_zero] at this
    have h4 : t*ν*(c/M*‖a u-b v‖) ≤ ‖W₀+(t*ν) • q‖ := by
      obtain ⟨p,hp,h5⟩ := hdec t u v
      have h6 : Q (W₀+(t*ν) • q) = (1-t+t*ν) • q := by
        rw [hW₀,h5,map_add,map_add,map_smul,map_smul]
        have e1 : Q (fderiv ℝ (st.extMap τ) (X.chart τ x) p) = 0 := axQ_axis hτ hd hp
        have e2 : Q q = q := orthQ_idem (axB_inj hτ hd) _
        change Q _+(1-t) • Q q+(t*ν) • Q q = _
        rw [e1,e2]; module
      have h7 : ‖Q (W₀+(t*ν) • q)‖ ≤ ‖W₀+(t*ν) • q‖ := orthQ_norm_le (axB_inj hτ hd) _
      have h8 : 0 ≤ t*ν := mul_nonneg ht.1 hν.le
      have h9 : 0 ≤ 1-t := by linarith [ht.2]
      rw [h6,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith)] at h7
      refine le_trans ?_ h7
      exact mul_le_mul (by linarith) (hQlow u hu v hv) (by positivity) (by linarith)
    have h5 : ‖u-v‖ ≤ ‖(u-t • a u)-(v-t • b v)‖+t*‖a u-b v‖ := by
      have : u-v = ((u-t • a u)-(v-t • b v))+t • (a u-b v) := by module
      conv_lhs => rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    have h6 : c*(t*‖a u-b v‖) ≤ M/ν*‖W₀+(t*ν) • q‖ := by
      have : c*(t*‖a u-b v‖) = M/ν*(t*ν*(c/M*‖a u-b v‖)) := by field_simp
      rw [this]; exact mul_le_mul_of_nonneg_left h4 (by positivity)
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have h7 := mul_le_mul_of_nonneg_left h5 hc.le
    linarith
  · intro I r L hL z s
    have hLm (z) : L z ∈ faceSpan τ.val := hL.mem_carrier hσ haσ τ hx h1 z
    have e1 (z) : st.dext σ x (L z) = fderiv ℝ (st.extMap τ) (X.chart τ x) (X.lin τ (L z)) :=
      st.deriv_axis hτ h1 hx hd (ha.dom σ h1) (hLm z)
    have h3 := st.pair_bound hσ hθ hxσ hxθ haσ (hutS t ht u hu) (hvtS t ht v hv) I r L hL z s
    have e2 : X.comp σ L (u-t • a u) = X.comp σ L u := comp_axis h1 hLm t u
    have e3 : X.comp θ L (v-t • b v) = X.comp θ L v := comp_axis h2 hLm t v
    rw [e2,e3] at h3
    have e4 : W₀+(t*ν) • q-st.dext σ x (L (X.comp σ L u-X.comp θ L v)) =
        (W₀-st.dext σ x (L (X.comp σ L u-X.comp θ L v)))+(t*ν) • q := by abel
    have e5 : ⟪st.dext σ x (L z),q⟫ = 0 := by
      rw [e1]; exact horth _ (lin_mem_axSub (hLm z)) _
    rw [e4,inner_add_right,inner_smul_right,e5,mul_zero,add_zero]
    refine h3.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ st.η₀_pos.le)
      (Real.sqrt_nonneg _))
    rw [e1 s]; exact hmono t ht u v _ (lin_mem_axSub (hLm s))
end SkeletonState
end PL
