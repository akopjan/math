module

public import StripCoord
public import ConicalAxis
public import JoinSlope

@[expose] public section

/-! Points of the tube around a face `τ` in the chart of a coface `σ`, and their strip
points `(foot, distance)`. A half-plane over the plane of `τ` in the direction `u` is an
isometric copy of the half-strip. -/

noncomputable section
open Set Metric Topology Filter Geometry
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL
variable {n N : ℕ} {X : Polyhedron n} {τ σ θ : X.K.faces}

/-- The strip point of a point of the chart of `σ`. -/
def stp (C : StripCoord τ.val.card (X.axSub τ τ)) (σ : X.K.faces) (y : PL.𝔼 n) : PL.𝔼 τ.val.card :=
  C.pt (X.chart τ (X.ctr τ)) (X.foot τ σ y) ‖X.perp τ σ y‖

/-- The unit direction of a point of the chart of `σ`. -/
def tdir (τ σ : X.K.faces) (y : PL.𝔼 n) : PL.𝔼 n := ‖X.perp τ σ y‖⁻¹ • X.perp τ σ y

/-- The half-plane in the direction `u`. -/
def lft (C : StripCoord τ.val.card (X.axSub τ τ)) (σ : X.K.faces) (u : PL.𝔼 n) (W : PL.𝔼 τ.val.card) : PL.𝔼 n :=
  X.chart σ (X.ctr τ)+(X.trans τ σ (C.E W)+⟪C.ν,W⟫ • u)

/-- The linear part of `lft`. -/
def lftD (C : StripCoord τ.val.card (X.axSub τ τ)) (σ : X.K.faces) (u : PL.𝔼 n) :
    PL.𝔼 τ.val.card →L[ℝ] PL.𝔼 n :=
  (X.trans τ σ).toContinuousLinearMap.comp C.E+(innerSL ℝ C.ν).smulRight u

variable (C : StripCoord τ.val.card (X.axSub τ τ))

theorem lftD_apply (u : PL.𝔼 n) (z : PL.𝔼 τ.val.card) :
    lftD C σ u z = X.trans τ σ (C.E z)+⟪C.ν,z⟫ • u := rfl

theorem lft_eq (u : PL.𝔼 n) (W : PL.𝔼 τ.val.card) : lft C σ u W = X.chart σ (X.ctr τ)+lftD C σ u W := rfl

theorem lft_sub (u : PL.𝔼 n) (W W' : PL.𝔼 τ.val.card) : lft C σ u W-lft C σ u W' = lftD C σ u (W-W') := by
  rw [lft_eq,lft_eq,map_sub]; abel

theorem hasFDerivAt_lft (u : PL.𝔼 n) (W : PL.𝔼 τ.val.card) : HasFDerivAt (lft C σ u) (lftD C σ u) W :=
  (lftD C σ u).hasFDerivAt.const_add _

theorem lft_contDiff {k : WithTop ℕ∞} (u : PL.𝔼 n) : ContDiff ℝ k (lft C σ u) :=
  contDiff_const.add (lftD C σ u).contDiff

theorem stp_height (y : PL.𝔼 n) : ⟪C.ν,stp C σ y⟫ = ‖X.perp τ σ y‖ := C.height_pt _ _

theorem stp_ft (h : τ.val ⊆ σ.val) (y : PL.𝔼 n) :
    C.ft (X.chart τ (X.ctr τ)) (stp C σ y) = X.foot τ σ y := C.ft_pt (foot_mem_plane h y) _

theorem stp_dist_sq (h : τ.val ⊆ σ.val) (h' : τ.val ⊆ θ.val) (y z : PL.𝔼 n) :
    ‖stp C σ y-stp C θ z‖^2 = ‖X.foot τ σ y-X.foot τ θ z‖^2+(‖X.perp τ σ y‖-‖X.perp τ θ z‖)^2 := by
  rw [C.dist_sq (o := X.chart τ (X.ctr τ)),stp_ft C h,stp_ft C h',stp_height,stp_height]

theorem stp_lip (h : τ.val ⊆ σ.val) (y z : PL.𝔼 n) : ‖stp C σ y-stp C σ z‖ ≤ ‖y-z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [stp_dist_sq C h h,tube_pythag (τ := τ) (σ := σ) (y-z),foot_sub]
  have h1 := abs_norm_sub_norm_le (X.perp τ σ y) (X.perp τ σ z)
  rw [perp_sub] at h1
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at h2
  linarith

theorem stp_common {x : PL.𝔼 X.m} (h1 : τ.val ⊆ σ.val) (h2 : τ.val ⊆ θ.val) (hx : x ∈ simplex σ.val)
    (hx' : x ∈ simplex θ.val) : stp C σ (X.chart σ x) = stp C θ (X.chart θ x) := by
  unfold stp
  rw [foot_common (σ := σ) (θ := θ) h1 h2 hx hx',perp_norm_common (σ := σ) (θ := θ) h1 h2 hx hx']

theorem stp_axis (h : τ.val ⊆ σ.val) {x : PL.𝔼 X.m} (hx : x ∈ simplex τ.val) :
    stp C σ (X.chart σ x) = C.pt (X.chart τ (X.ctr τ)) (X.chart τ x) 0 := by
  unfold stp; rw [foot_axis h hx,perp_axis hx,norm_zero]

/-- The point with given foot and transverse part. -/
theorem tube_data (h : τ.val ⊆ σ.val) {w p : PL.𝔼 n} (hw : w ∈ X.axSub τ τ) (hp : X.perpLin τ σ p = p) :
    X.foot τ σ (X.chart σ (X.ctr τ)+(X.trans τ σ w+p)) = X.chart τ (X.ctr τ)+w ∧
    X.perp τ σ (X.chart σ (X.ctr τ)+(X.trans τ σ w+p)) = p := by
  obtain ⟨w₀,h0,hw₀⟩ := hw
  have hw₀ : X.lin τ w₀ = w := hw₀
  have h1 : X.trans τ σ w = X.lin σ w₀ := by
    rw [← hw₀]; exact X.trans_lin (Finset.Subset.refl _) h h0
  constructor
  · unfold Polyhedron.foot
    rw [add_sub_cancel_left,map_add,h1,footLin_lin h h0,hw₀,← hp,footLin_perpLin,add_zero]
  · unfold Polyhedron.perp
    rw [add_sub_cancel_left,map_add,h1,perpLin_of_mem (lin_mem_axSub h0),zero_add,hp]

theorem lft_foot (h : τ.val ⊆ σ.val) {u : PL.𝔼 n} (hu : X.perpLin τ σ u = u) (W : PL.𝔼 τ.val.card) :
    X.foot τ σ (lft C σ u W) = C.ft (X.chart τ (X.ctr τ)) W :=
  (tube_data h (C.E_mem W) (by rw [map_smul,hu])).1

theorem lft_perp (h : τ.val ⊆ σ.val) {u : PL.𝔼 n} (hu : X.perpLin τ σ u = u) (W : PL.𝔼 τ.val.card) :
    X.perp τ σ (lft C σ u W) = ⟪C.ν,W⟫ • u :=
  (tube_data h (C.E_mem W) (by rw [map_smul,hu])).2

theorem stp_lft (h : τ.val ⊆ σ.val) {u : PL.𝔼 n} (hu : X.perpLin τ σ u = u) (hu1 : ‖u‖ = 1)
    {W : PL.𝔼 τ.val.card} (hW : 0 ≤ ⟪C.ν,W⟫) : stp C σ (lft C σ u W) = W := by
  unfold stp
  rw [lft_foot C h hu,lft_perp C h hu,norm_smul,hu1,mul_one,Real.norm_of_nonneg hW,C.pt_ft]

theorem tdir_lft (h : τ.val ⊆ σ.val) {u : PL.𝔼 n} (hu : X.perpLin τ σ u = u) (hu1 : ‖u‖ = 1)
    {W : PL.𝔼 τ.val.card} (hW : 0 < ⟪C.ν,W⟫) : tdir τ σ (lft C σ u W) = u := by
  unfold tdir
  rw [lft_perp C h hu,norm_smul,hu1,mul_one,Real.norm_of_nonneg hW.le,smul_smul,inv_mul_cancel₀ hW.ne',one_smul]

theorem tdir_unit {y : PL.𝔼 n} (hy : X.perp τ σ y ≠ 0) : ‖tdir τ σ y‖ = 1 := norm_smul_inv_norm hy

theorem perp_perpLin (y : PL.𝔼 n) : X.perpLin τ σ (X.perp τ σ y) = X.perp τ σ y := perpLin_perpLin _

theorem tdir_perp (y : PL.𝔼 n) : X.perpLin τ σ (tdir τ σ y) = tdir τ σ y := by
  unfold tdir; rw [map_smul,perp_perpLin]

theorem norm_smul_tdir {y : PL.𝔼 n} (hy : X.perp τ σ y ≠ 0) : ‖X.perp τ σ y‖ • tdir τ σ y = X.perp τ σ y := by
  unfold tdir; rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy),one_smul]

/-- The point is on the half-plane of its direction. -/
theorem lft_stp (h : τ.val ⊆ σ.val) {y : PL.𝔼 n} (hy : X.perp τ σ y ≠ 0) :
    lft C σ (tdir τ σ y) (stp C σ y) = y := by
  have h1 : C.E (stp C σ y) = X.footLin τ σ (y-X.chart σ (X.ctr τ)) := by
    have h2 := stp_ft C h y
    unfold StripCoord.ft Polyhedron.foot at h2
    exact add_left_cancel h2
  obtain ⟨w,hw,h3,h4⟩ := exists_ax_lift (τ := τ) h (y-X.chart σ (X.ctr τ))
  unfold lft
  rw [h1,stp_height,norm_smul_tdir hy,← h4,X.trans_lin (Finset.Subset.refl _) h hw,h3]
  unfold Polyhedron.perp
  rw [ax_add_perp]; abel

theorem lftD_norm (h : τ.val ⊆ σ.val) {u : PL.𝔼 n} (hu : X.perpLin τ σ u = u) (hu1 : ‖u‖ = 1)
    (z : PL.𝔼 τ.val.card) : ‖lftD C σ u z‖ = ‖z‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  obtain ⟨w,hw,hw'⟩ := C.E_mem z
  have hw' : X.lin τ w = C.E z := hw'
  have h1 : X.trans τ σ (C.E z) ∈ X.axSub τ σ := by
    rw [← hw',X.trans_lin (Finset.Subset.refl _) h hw]; exact lin_mem_axSub hw
  have h2 : ⟪u,X.trans τ σ (C.E z)⟫ = 0 := by rw [← hu]; exact inner_perpLin _ h1
  have h3 : ⟪X.trans τ σ (C.E z),u⟫ = 0 := by rw [real_inner_comm]; exact h2
  rw [lftD_apply,norm_add_sq_real,(X.trans τ σ).norm_map,inner_smul_right,h3,norm_smul,hu1,
    Real.norm_eq_abs,mul_one,sq_abs,C.norm_sq z]
  ring

theorem lftD_inner (h : τ.val ⊆ σ.val) {u : PL.𝔼 n} (hu : X.perpLin τ σ u = u) (hu1 : ‖u‖ = 1)
    (z z' : PL.𝔼 τ.val.card) : ⟪lftD C σ u z,lftD C σ u z'⟫ = ⟪z,z'⟫ := by
  have h1 := norm_add_sq_real (lftD C σ u z) (lftD C σ u z')
  have h2 := norm_add_sq_real z z'
  rw [← map_add,lftD_norm C h hu hu1,lftD_norm C h hu hu1,lftD_norm C h hu hu1] at h1
  linarith

/-- Axis points on every half-plane. -/
theorem lft_axis (h : τ.val ⊆ σ.val) (u : PL.𝔼 n) {x : PL.𝔼 X.m} (hx : x ∈ simplex τ.val) :
    lft C σ u (C.pt (X.chart τ (X.ctr τ)) (X.chart τ x) 0) = X.chart σ x := by
  have hs := sub_mem_faceSpan hx (X.ctr_mem τ)
  have h1 : C.E (C.pt (X.chart τ (X.ctr τ)) (X.chart τ x) 0) = X.lin τ (x-X.ctr τ) := by
    have h2 := C.ft_pt (o := X.chart τ (X.ctr τ)) (chart_mem_plane hx) 0
    unfold StripCoord.ft at h2
    rw [X.lin_sub]; exact eq_sub_of_add_eq' h2
  unfold lft
  rw [h1,C.height_pt,zero_smul,add_zero,X.trans_lin (Finset.Subset.refl _) h hs,X.lin_sub]; abel

/-- The half-plane map is affine. -/
theorem lft_comb {κ : Type*} [Fintype κ] (u : PL.𝔼 n) {ρ : ℝ} {w : κ → ℝ} (hw : ρ+∑ i, w i = 1)
    (W : PL.𝔼 τ.val.card) (p : κ → PL.𝔼 τ.val.card) :
    lft C σ u (ρ • W+∑ i, w i • p i) = ρ • lft C σ u W+∑ i, w i • lft C σ u (p i) := by
  simp only [lft_eq,map_add,map_sum,map_smul,smul_add,Finset.sum_add_distrib,← Finset.sum_smul]
  have h1 : (ρ+∑ i, w i) • X.chart σ (X.ctr τ) = X.chart σ (X.ctr τ) := by rw [hw,one_smul]
  rw [add_smul] at h1
  conv_lhs => rw [← h1]
  abel

/-- A join with marks in the face lies on the half-plane of its exterior point. -/
theorem stp_comb (h : τ.val ⊆ σ.val) {κ : Type*} [Fintype κ] {ρ : ℝ} {w : κ → ℝ} (hρ : 0 < ρ)
    (hw : ρ+∑ i, w i = 1) {y : PL.𝔼 n} (hy : X.perp τ σ y ≠ 0) {a : κ → PL.𝔼 X.m}
    (ha : ∀ i, w i ≠ 0 → a i ∈ simplex τ.val) :
    stp C σ (ρ • y+∑ i, w i • X.chart σ (a i)) =
      ρ • stp C σ y+∑ i, w i • C.pt (X.chart τ (X.ctr τ)) (X.chart τ (a i)) 0 ∧
    tdir τ σ (ρ • y+∑ i, w i • X.chart σ (a i)) = tdir τ σ y ∧
    X.perp τ σ (ρ • y+∑ i, w i • X.chart σ (a i)) ≠ 0 := by
  set u := tdir τ σ y with hu
  set W := ρ • stp C σ y+∑ i, w i • C.pt (X.chart τ (X.ctr τ)) (X.chart τ (a i)) 0 with hW
  have h1 : lft C σ u W = ρ • y+∑ i, w i • X.chart σ (a i) := by
    rw [hW,lft_comb C u hw,lft_stp C h hy]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : w i = 0
    · rw [h0,zero_smul,zero_smul]
    · rw [lft_axis C h u (ha i h0)]
  have h2 : 0 < ⟪C.ν,W⟫ := by
    rw [hW,inner_add_right,inner_smul_right,stp_height,inner_sum]
    have : ∑ i, ⟪C.ν,w i • C.pt (X.chart τ (X.ctr τ)) (X.chart τ (a i)) 0⟫ = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [inner_smul_right,C.height_pt,mul_zero]
    rw [this,add_zero]
    exact mul_pos hρ (norm_pos_iff.mpr hy)
  have hu1 := tdir_unit hy
  have hu2 := tdir_perp (τ := τ) (σ := σ) y
  rw [← h1]
  refine ⟨stp_lft C h hu2 hu1 h2.le,tdir_lft C h hu2 hu1 h2,?_⟩
  rw [lft_perp C h hu2]
  exact smul_ne_zero h2.ne' (by rw [← norm_ne_zero_iff,hu1]; exact one_ne_zero)

/-- Differentiability of the strip point. -/
theorem stp_contDiffAt {k : WithTop ℕ∞} {y : PL.𝔼 n} (hy : X.perp τ σ y ≠ 0) :
    ContDiffAt ℝ k (stp C σ) y := by
  unfold stp StripCoord.pt
  exact ((C.R.contDiff.contDiffAt.comp y (foot_contDiff.contDiffAt.sub contDiffAt_const))).add
    ((perp_contDiff.contDiffAt.norm ℝ hy).smul contDiffAt_const)

theorem tdir_contDiffAt {k : WithTop ℕ∞} {y : PL.𝔼 n} (hy : X.perp τ σ y ≠ 0) :
    ContDiffAt ℝ k (tdir τ σ) y := by
  unfold tdir
  exact ((perp_contDiff.contDiffAt.norm ℝ hy).inv (norm_ne_zero_iff.mpr hy)).smul perp_contDiff.contDiffAt

/-- Every vector is a strip vector plus a vector tangent to the link. -/
theorem split_tube (h : τ.val ⊆ σ.val) {u : PL.𝔼 n} (hu : X.perpLin τ σ u = u) (hu1 : ‖u‖ = 1) (h' : PL.𝔼 n) :
    ∃ z w, h' = lftD C σ u z+w ∧ X.perpLin τ σ w = w ∧ ⟪u,w⟫ = 0 ∧ ‖h'‖^2 = ‖z‖^2+‖w‖^2 := by
  set c := ⟪u,X.perpLin τ σ h'⟫ with hc
  set z := C.R (X.footLin τ σ h')+c • C.ν with hz
  set w := X.perpLin τ σ h'-c • u with hw
  obtain ⟨w₀,h0,h1,h2⟩ := exists_ax_lift (τ := τ) h h'
  have hE : C.E z = X.footLin τ σ h' := by
    rw [hz,map_add,map_smul,C.E_ν,smul_zero,add_zero]
    exact C.E_R _ (by rw [← h2]; exact lin_mem_axSub h0)
  have hνz : ⟪C.ν,z⟫ = c := by
    rw [hz,inner_add_right,C.R_perp,inner_smul_right,real_inner_self_eq_norm_sq,C.unit]; ring
  have h3 : lftD C σ u z = X.axProj τ σ h'+c • u := by
    rw [lftD_apply,hE,hνz,← h2,X.trans_lin (Finset.Subset.refl _) h h0,h1]
  have h4 : X.perpLin τ σ w = w := by rw [hw,map_sub,map_smul,hu,perpLin_perpLin]
  have h5 : ⟪u,w⟫ = 0 := by
    rw [hw,inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,hu1,← hc]; ring
  have h6 : h' = lftD C σ u z+w := by
    rw [h3,hw]
    have := ax_add_perp (τ := τ) (σ := σ) h'
    calc h' = _ := this.symm
      _ = _ := by abel
  refine ⟨z,w,h6,h4,h5,?_⟩
  have h7 : ⟪lftD C σ u z,w⟫ = 0 := by
    rw [h3,inner_add_left,real_inner_smul_left,h5,mul_zero,add_zero,real_inner_comm,← h4]
    exact inner_perpLin _ (axProj_mem _)
  rw [h6,norm_add_sq_real,h7,lftD_norm C h hu hu1]; ring

end PL
