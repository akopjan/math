module

public import PairGeometry
public import ConicalState
public import OpenFaceCoverage

@[expose] public section

/-! Tube coordinates around a face `τ` in the charts of its cofaces: the foot
in the chart of `τ` and the transverse component. They agree, up to a linear
isometry, on common faces. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {n N : ℕ} (X : Polyhedron n)

/-- A linear isometry between the chart spaces of two faces, equal to the
transition of the charts on the common face. -/
def Polyhedron.trans (σ θ : X.K.faces) : PL.𝔼 n →ₗᵢ[ℝ] PL.𝔼 n :=
  (X.exists_lin_transition σ θ).choose

theorem Polyhedron.trans_sub {σ θ : X.K.faces} {x y : PL.𝔼 X.m} (h1 : x ∈ simplex σ.val)
    (h2 : x ∈ simplex θ.val) (h3 : y ∈ simplex σ.val) (h4 : y ∈ simplex θ.val) :
    X.trans σ θ (X.lin σ (x-y)) = X.lin θ (x-y) :=
  (X.exists_lin_transition σ θ).choose_spec x y h1 h2 h3 h4

theorem faceSpan_eq_span {m : ℕ} (σ : Finset (PL.𝔼 m)) {b : PL.𝔼 m} (hb : b ∈ simplex σ) :
    faceSpan σ = Submodule.span ℝ ((fun x => x-b) '' simplex σ) := by
  unfold faceSpan
  rw [direction_affineSpan,vectorSpan_eq_span_vsub_set_right ℝ hb]
  rfl

theorem Polyhedron.trans_lin {τ σ θ : X.K.faces} (h1 : τ.val ⊆ σ.val) (h2 : τ.val ⊆ θ.val)
    {w : PL.𝔼 X.m} (hw : w ∈ faceSpan τ.val) : X.trans σ θ (X.lin σ w) = X.lin θ w := by
  have hb := simplexBarycenter_mem_simplex (X.K.nonempty_of_mem_faces τ.property)
  rw [faceSpan_eq_span τ.val hb] at hw
  refine LinearMap.eqOn_span (f := (X.trans σ θ).toLinearMap ∘ₗ (X.lin σ).toLinearMap)
    (g := (X.lin θ).toLinearMap) ?_ hw
  rintro _ ⟨x,hx,rfl⟩
  exact X.trans_sub (simplex_mono h1 hx) (simplex_mono h2 hx) (simplex_mono h1 hb)
    (simplex_mono h2 hb)

/-- Directions of `τ` in the chart of `σ`. -/
def Polyhedron.axSub (τ σ : X.K.faces) : Submodule ℝ (PL.𝔼 n) :=
  (faceSpan τ.val).map (X.lin σ).toLinearMap

/-- A centre of `τ`. -/
def Polyhedron.ctr (τ : X.K.faces) : PL.𝔼 X.m := simplexBarycenter τ.val

theorem Polyhedron.ctr_mem (τ : X.K.faces) : X.ctr τ ∈ simplex τ.val :=
  simplexBarycenter_mem_simplex (X.K.nonempty_of_mem_faces τ.property)

theorem Polyhedron.axisDir_eq (τ σ : X.K.faces) : X.axisDir σ τ.val = X.axSub τ σ := by
  unfold Polyhedron.axisDir Polyhedron.axSub faceSpan
  have h1 : affineSpan ℝ (simplex τ.val) = affineSpan ℝ (τ.val : Set (PL.𝔼 X.m)) :=
    affineSpan_convexHull _
  rw [h1,← AffineSubspace.map_span,AffineSubspace.map_direction]
  rfl

/-- Component along `τ`. -/
def Polyhedron.axProj (τ σ : X.K.faces) : PL.𝔼 n →L[ℝ] PL.𝔼 n := (X.axSub τ σ).starProjection

/-- Component transverse to `τ`. -/
def Polyhedron.perpLin (τ σ : X.K.faces) : PL.𝔼 n →L[ℝ] PL.𝔼 n :=
  ContinuousLinearMap.id ℝ _-X.axProj τ σ

/-- Component along `τ`, in the chart of `τ`. -/
def Polyhedron.footLin (τ σ : X.K.faces) : PL.𝔼 n →L[ℝ] PL.𝔼 n :=
  (X.trans σ τ).toContinuousLinearMap.comp (X.axProj τ σ)

/-- Foot in the chart of `τ`. -/
def Polyhedron.foot (τ σ : X.K.faces) (y : PL.𝔼 n) : PL.𝔼 n :=
  X.chart τ (X.ctr τ)+X.footLin τ σ (y-X.chart σ (X.ctr τ))

/-- Transverse component of a point. -/
def Polyhedron.perp (τ σ : X.K.faces) (y : PL.𝔼 n) : PL.𝔼 n :=
  X.perpLin τ σ (y-X.chart σ (X.ctr τ))

variable {X}
variable {τ σ θ : X.K.faces}

theorem perpLin_apply (z : PL.𝔼 n) : X.perpLin τ σ z = z-X.axProj τ σ z := rfl

theorem footLin_apply (z : PL.𝔼 n) : X.footLin τ σ z = X.trans σ τ (X.axProj τ σ z) := rfl

theorem ax_add_perp (z : PL.𝔼 n) : X.axProj τ σ z+X.perpLin τ σ z = z := by
  rw [perpLin_apply]; abel

theorem axProj_mem (z : PL.𝔼 n) : X.axProj τ σ z ∈ X.axSub τ σ :=
  Submodule.starProjection_apply_mem _ _

theorem axProj_of_mem {z : PL.𝔼 n} (hz : z ∈ X.axSub τ σ) : X.axProj τ σ z = z :=
  Submodule.starProjection_eq_self_iff.mpr hz

theorem inner_perpLin {w : PL.𝔼 n} (z : PL.𝔼 n) (hw : w ∈ X.axSub τ σ) :
    ⟪X.perpLin τ σ z,w⟫ = 0 := Submodule.starProjection_inner_eq_zero z w hw

theorem axProj_perpLin (z : PL.𝔼 n) : X.axProj τ σ (X.perpLin τ σ z) = 0 := by
  rw [perpLin_apply,map_sub,axProj_of_mem (axProj_mem z),sub_self]

theorem perpLin_perpLin (z : PL.𝔼 n) : X.perpLin τ σ (X.perpLin τ σ z) = X.perpLin τ σ z := by
  rw [perpLin_apply (X.perpLin τ σ z),axProj_perpLin,sub_zero]

theorem footLin_perpLin (z : PL.𝔼 n) : X.footLin τ σ (X.perpLin τ σ z) = 0 := by
  rw [footLin_apply,axProj_perpLin,map_zero]

theorem perpLin_of_mem {z : PL.𝔼 n} (hz : z ∈ X.axSub τ σ) : X.perpLin τ σ z = 0 := by
  rw [perpLin_apply,axProj_of_mem hz,sub_self]

theorem footLin_norm (z : PL.𝔼 n) : ‖X.footLin τ σ z‖ = ‖X.axProj τ σ z‖ :=
  (X.trans σ τ).norm_map _

theorem tube_pythag (z : PL.𝔼 n) : ‖z‖^2 = ‖X.footLin τ σ z‖^2+‖X.perpLin τ σ z‖^2 := by
  conv_lhs => rw [← ax_add_perp (τ := τ) (σ := σ) z]
  rw [footLin_norm,← real_inner_self_eq_norm_sq,inner_add_add_self,
    real_inner_comm,inner_perpLin z (axProj_mem z),real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  have h := inner_perpLin (τ := τ) (σ := σ) z (axProj_mem z)
  rw [real_inner_comm] at h
  rw [h]; ring

theorem footLin_le (z : PL.𝔼 n) : ‖X.footLin τ σ z‖ ≤ ‖z‖ := by
  have := tube_pythag (τ := τ) (σ := σ) z
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖X.perpLin τ σ z‖]) (norm_nonneg _)

theorem perpLin_le (z : PL.𝔼 n) : ‖X.perpLin τ σ z‖ ≤ ‖z‖ := by
  have := tube_pythag (τ := τ) (σ := σ) z
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖X.footLin τ σ z‖]) (norm_nonneg _)

theorem lin_mem_axSub {w : PL.𝔼 X.m} (hw : w ∈ faceSpan τ.val) : X.lin σ w ∈ X.axSub τ σ :=
  ⟨w,hw,rfl⟩

theorem footLin_lin (h : τ.val ⊆ σ.val) {w : PL.𝔼 X.m} (hw : w ∈ faceSpan τ.val) :
    X.footLin τ σ (X.lin σ w) = X.lin τ w := by
  rw [footLin_apply,axProj_of_mem (lin_mem_axSub hw),X.trans_lin h (Finset.Subset.refl _) hw]

/-- The longitudinal component comes from a common ambient direction. -/
theorem exists_ax_lift (h : τ.val ⊆ σ.val) (z : PL.𝔼 n) : ∃ w ∈ faceSpan τ.val,
    X.lin σ w = X.axProj τ σ z ∧ X.lin τ w = X.footLin τ σ z := by
  obtain ⟨w,hw,h1⟩ := axProj_mem (τ := τ) (σ := σ) z
  refine ⟨w,hw,h1,?_⟩
  have h2 : X.lin σ w = X.axProj τ σ z := h1
  rw [footLin_apply,← h2,X.trans_lin h (Finset.Subset.refl _) hw]

theorem trans_axProj (h1 : τ.val ⊆ σ.val) (h2 : τ.val ⊆ θ.val) (z : PL.𝔼 n) :
    X.trans σ θ (X.axProj τ σ z) = X.axProj τ θ (X.trans σ θ z) := by
  have h3 : (X.axSub τ σ).map (X.trans σ θ).toLinearMap = X.axSub τ θ := by
    unfold Polyhedron.axSub
    rw [← Submodule.map_comp]
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w,hw,(X.trans_lin h1 h2 hw).symm⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w,hw,X.trans_lin h1 h2 hw⟩
  unfold Polyhedron.axProj
  rw [LinearIsometry.map_starProjection]
  simp only [h3]

theorem trans_perpLin (h1 : τ.val ⊆ σ.val) (h2 : τ.val ⊆ θ.val) (z : PL.𝔼 n) :
    X.trans σ θ (X.perpLin τ σ z) = X.perpLin τ θ (X.trans σ θ z) := by
  rw [perpLin_apply,perpLin_apply,map_sub,trans_axProj h1 h2]

theorem footLin_trans (h1 : τ.val ⊆ σ.val) (h2 : τ.val ⊆ θ.val) (z : PL.𝔼 n) :
    X.footLin τ θ (X.trans σ θ z) = X.footLin τ σ z := by
  obtain ⟨w,hw,h3,h4⟩ := exists_ax_lift h1 z
  rw [← h4,footLin_apply,← trans_axProj h1 h2,← h3,X.trans_lin h1 h2 hw,
    X.trans_lin h2 (Finset.Subset.refl _) hw]

section Points
variable (h1 : τ.val ⊆ σ.val) (h2 : τ.val ⊆ θ.val) {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val)
  (hx' : x ∈ simplex θ.val)
include h1 h2 hx hx'

theorem trans_chart : X.trans σ θ (X.chart σ x-X.chart σ (X.ctr τ)) =
    X.chart θ x-X.chart θ (X.ctr τ) := by
  rw [← X.lin_sub,← X.lin_sub]
  exact X.trans_sub hx hx' (simplex_mono h1 (X.ctr_mem τ)) (simplex_mono h2 (X.ctr_mem τ))

theorem foot_common : X.foot τ σ (X.chart σ x) = X.foot τ θ (X.chart θ x) := by
  unfold Polyhedron.foot
  rw [← trans_chart h1 h2 hx hx',footLin_trans h1 h2]

theorem perp_common : X.trans σ θ (X.perp τ σ (X.chart σ x)) = X.perp τ θ (X.chart θ x) := by
  unfold Polyhedron.perp
  rw [trans_perpLin h1 h2,trans_chart h1 h2 hx hx']

theorem perp_norm_common : ‖X.perp τ σ (X.chart σ x)‖ = ‖X.perp τ θ (X.chart θ x)‖ := by
  rw [← perp_common h1 h2 hx hx',(X.trans σ θ).norm_map]

end Points

theorem foot_sub (y z : PL.𝔼 n) : X.foot τ σ y-X.foot τ σ z = X.footLin τ σ (y-z) := by
  unfold Polyhedron.foot
  rw [add_sub_add_left_eq_sub,← map_sub]; congr 1; abel

theorem perp_sub (y z : PL.𝔼 n) : X.perp τ σ y-X.perp τ σ z = X.perpLin τ σ (y-z) := by
  unfold Polyhedron.perp
  rw [← map_sub]; congr 1; abel

theorem foot_axis (h : τ.val ⊆ σ.val) {x : PL.𝔼 X.m} (hx : x ∈ simplex τ.val) :
    X.foot τ σ (X.chart σ x) = X.chart τ x := by
  unfold Polyhedron.foot
  rw [← X.lin_sub,footLin_lin h (sub_mem_faceSpan hx (X.ctr_mem τ)),X.lin_sub]; abel

theorem perp_axis {x : PL.𝔼 X.m} (hx : x ∈ simplex τ.val) : X.perp τ σ (X.chart σ x) = 0 := by
  unfold Polyhedron.perp
  rw [← X.lin_sub]
  exact perpLin_of_mem (lin_mem_axSub (sub_mem_faceSpan hx (X.ctr_mem τ)))

theorem foot_continuous : Continuous (X.foot τ σ) := by
  unfold Polyhedron.foot; fun_prop

theorem perp_continuous : Continuous (X.perp τ σ) := by
  unfold Polyhedron.perp; fun_prop

theorem hasFDerivAt_foot (y : PL.𝔼 n) : HasFDerivAt (X.foot τ σ) (X.footLin τ σ) y := by
  unfold Polyhedron.foot
  have h := (X.footLin τ σ).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const (X.chart σ (X.ctr τ)))
  exact h.const_add _

theorem hasFDerivAt_perp (y : PL.𝔼 n) : HasFDerivAt (X.perp τ σ) (X.perpLin τ σ) y := by
  have h : X.perp τ σ = fun y => X.perpLin τ σ y-X.perpLin τ σ (X.chart σ (X.ctr τ)) :=
    funext fun y => map_sub _ _ _
  rw [h]
  exact (X.perpLin τ σ).hasFDerivAt.sub_const _

theorem foot_contDiff {k : WithTop ℕ∞} : ContDiff ℝ k (X.foot τ σ) := by
  unfold Polyhedron.foot
  fun_prop

theorem perp_contDiff {k : WithTop ℕ∞} : ContDiff ℝ k (X.perp τ σ) := by
  unfold Polyhedron.perp
  fun_prop

set_option maxHeartbeats 1000000 in
/-- A point of `σ` without transverse component lies in `τ`. -/
theorem mem_of_perp_zero (h : τ.val ⊆ σ.val) {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val)
    (h0 : X.perp τ σ (X.chart σ x) = 0) : x ∈ simplex τ.val := by
  classical
  have hb := X.ctr_mem τ
  have hbσ := simplex_mono h hb
  obtain ⟨w,hw,h3,-⟩ := exists_ax_lift (τ := τ) h (X.chart σ x-X.chart σ (X.ctr τ))
  have h4 : X.lin σ w = X.lin σ (x-X.ctr τ) := by
    rw [h3,X.lin_sub]
    have := ax_add_perp (τ := τ) (σ := σ) (X.chart σ x-X.chart σ (X.ctr τ))
    unfold Polyhedron.perp at h0
    rwa [h0,add_zero] at this
  obtain ⟨c,hc,hcl⟩ := X.lin_lower σ
  have h5 : x-X.ctr τ = w := by
    have h6 := hcl (x-X.ctr τ-w) (Submodule.sub_mem _ (sub_mem_faceSpan hx hbσ) (faceSpan_mono h hw))
    rw [map_sub,h4,sub_self,norm_zero] at h6
    have h7 : ‖x-X.ctr τ-w‖ ≤ 0 := by nlinarith [norm_nonneg (x-X.ctr τ-w)]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h7)
  have hx' : x ∈ affineSpan ℝ (τ.val : Set (PL.𝔼 X.m)) := by
    have h6 : affineSpan ℝ (simplex τ.val) = affineSpan ℝ (τ.val : Set (PL.𝔼 X.m)) :=
      affineSpan_convexHull _
    rw [← h6]
    have : x = w +ᵥ X.ctr τ := by rw [← h5,vadd_eq_add]; abel
    rw [this]
    exact AffineSubspace.vadd_mem_of_mem_direction hw (subset_affineSpan ℝ _ hb)
  obtain ⟨d,hd,-⟩ := affine_coords (fun v : σ.val => (v:PL.𝔼 X.m)) (X.K.indep σ.property)
  unfold simplex at hx
  rw [Finset.mem_convexHull] at hx
  obtain ⟨a,ha,ha1,hax⟩ := hx
  rw [Finset.centerMass_eq_of_sum_1 _ _ ha1] at hax
  have hcoord (v : σ.val) : d v x = a v := by
    have h7 := hd (fun u => a u) (by rw [← Finset.sum_attach] at ha1; exact ha1) v
    rw [← h7]
    congr 1
    rw [← hax,← Finset.sum_attach]; rfl
  have hzero (v : σ.val) (hv : (v:PL.𝔼 X.m) ∉ τ.val) : a v = 0 := by
    rw [← hcoord v]
    have h9 : d v x ∈ affineSpan ℝ (d v '' (τ.val : Set (PL.𝔼 X.m))) := by
      rw [← AffineSubspace.map_span]; exact ⟨x,hx',rfl⟩
    have h10 : d v '' (τ.val : Set (PL.𝔼 X.m)) ⊆ {0} := by
      rintro _ ⟨u,hu,rfl⟩
      have h11 := hd (fun t => if t = ⟨u,h hu⟩ then 1 else 0) (by simp) v
      have h12 : (∑ j : σ.val,(if j = (⟨u,h hu⟩ : σ.val) then (1:ℝ) else 0) • (j:PL.𝔼 X.m)) = u := by
        simp
      rw [h12,if_neg (by rintro rfl; exact hv hu)] at h11
      exact h11
    exact (AffineSubspace.mem_affineSpan_singleton ℝ ℝ).mp (affineSpan_mono ℝ h10 h9)
  unfold simplex
  rw [Finset.mem_convexHull]
  have hs : ∑ v ∈ τ.val, a v = 1 := by
    rw [← ha1]
    exact Finset.sum_subset h fun v hv hv' => hzero ⟨v,hv⟩ hv'
  refine ⟨a,fun v hv => ha v (h hv),hs,?_⟩
  rw [Finset.centerMass_eq_of_sum_1 _ _ hs,← hax]
  exact Finset.sum_subset h fun v hv hv' => by rw [hzero ⟨v,hv⟩ hv',zero_smul]

/-- The tube coordinates are Lipschitz across two cofaces. -/
theorem exists_tube_lip (h1 : τ.val ⊆ σ.val) (h2 : τ.val ⊆ θ.val) :
    ∃ C > 0, ∀ y ∈ simplex σ.val, ∀ z ∈ simplex θ.val,
      ‖X.foot τ σ (X.chart σ y)-X.foot τ θ (X.chart θ z)‖ ≤ C*‖y-z‖ ∧
      |‖X.perp τ σ (X.chart σ y)‖-‖X.perp τ θ (X.chart θ z)‖| ≤ C*‖y-z‖ ∧
      ∃ p ∈ simplex σ.val, p ∈ simplex θ.val ∧ ‖y-p‖+‖p-z‖ ≤ C*‖y-z‖ ∧
        ‖X.chart σ y-X.chart σ p‖+‖X.chart θ p-X.chart θ z‖ ≤ C*‖y-z‖ := by
  obtain ⟨C,hC,h⟩ := X.exists_pair_point σ θ ⟨X.ctr τ,simplex_mono h1 (X.ctr_mem τ),
    simplex_mono h2 (X.ctr_mem τ)⟩
  let M := ‖X.lin σ‖+‖X.lin θ‖+1
  have hM : 1 ≤ M := by simp only [M]; linarith [norm_nonneg (X.lin σ),norm_nonneg (X.lin θ)]
  refine ⟨M*C,by positivity,fun y hy z hz => ?_⟩
  obtain ⟨p,hp,hp',hyz⟩ := h y hy z hz
  have a1 : ‖X.chart σ y-X.chart σ p‖ ≤ M*‖y-p‖ := by
    rw [← X.lin_sub]
    exact ((X.lin σ).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (by simp only [M]; linarith [norm_nonneg (X.lin θ)]) (norm_nonneg _))
  have a2 : ‖X.chart θ p-X.chart θ z‖ ≤ M*‖p-z‖ := by
    rw [← X.lin_sub]
    exact ((X.lin θ).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (by simp only [M]; linarith [norm_nonneg (X.lin σ)]) (norm_nonneg _))
  have a3 : M*‖y-p‖+M*‖p-z‖ ≤ M*C*‖y-z‖ := by
    rw [← mul_add,mul_assoc]; exact mul_le_mul_of_nonneg_left hyz (by linarith)
  refine ⟨?_,?_,p,hp,hp',?_,by linarith⟩
  · have e1 : X.foot τ σ (X.chart σ y)-X.foot τ θ (X.chart θ z) =
        X.footLin τ σ (X.chart σ y-X.chart σ p)+X.footLin τ θ (X.chart θ p-X.chart θ z) := by
      rw [← foot_sub,← foot_sub,foot_common h1 h2 hp hp']; abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    linarith [footLin_le (τ := τ) (σ := σ) (X.chart σ y-X.chart σ p),
      footLin_le (τ := τ) (σ := θ) (X.chart θ p-X.chart θ z)]
  · have e1 : ‖X.perp τ σ (X.chart σ y)‖-‖X.perp τ θ (X.chart θ z)‖ =
        (‖X.perp τ σ (X.chart σ y)‖-‖X.perp τ σ (X.chart σ p)‖)+
          (‖X.perp τ θ (X.chart θ p)‖-‖X.perp τ θ (X.chart θ z)‖) := by
      rw [perp_norm_common h1 h2 hp hp']; ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    have b1 := abs_norm_sub_norm_le (X.perp τ σ (X.chart σ y)) (X.perp τ σ (X.chart σ p))
    have b2 := abs_norm_sub_norm_le (X.perp τ θ (X.chart θ p)) (X.perp τ θ (X.chart θ z))
    rw [perp_sub] at b1 b2
    linarith [perpLin_le (τ := τ) (σ := σ) (X.chart σ y-X.chart σ p),
      perpLin_le (τ := τ) (σ := θ) (X.chart θ p-X.chart θ z)]
  · refine hyz.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact le_mul_of_one_le_left hC.le hM

end PL
