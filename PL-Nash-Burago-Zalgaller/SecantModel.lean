module

public import SecantCore
public import PairGeometry

@[expose] public section

/-! A local model of the secants of new exterior maps near a limiting
admissible point, for two points in two arbitrary faces, and the resulting
noncollision of joins. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {n N : ℕ} {X : Polyhedron n}

/-- Exterior maps on all unprocessed faces, compatible on common faces and
converging to the old ones. -/
structure SkeletonState.MultiSeq (st : SkeletonState X N)
    (V : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N) (G : X.K.faces → Set (PL.𝔼 n)) : Prop where
  face : ∀ σ : X.K.faces, σ.val ∉ st.S → st.FaceSeq σ (fun m => V m σ) (G σ)
  compat : ∀ m, ∀ σ θ : X.K.faces, σ.val ∉ st.S → θ.val ∉ st.S → ∀ x, x ∈ simplex σ.val →
    x ∈ simplex θ.val → X.chart σ x ∈ st.extDom σ → X.chart θ x ∈ st.extDom θ →
      V m σ (X.chart σ x) = V m θ (X.chart θ x)

/-- Derivative of the old exterior map in the common realization. -/
def SkeletonState.dext (st : SkeletonState X N) (σ : X.K.faces) (x : PL.𝔼 X.m) :
    PL.𝔼 X.m →L[ℝ] PL.𝔼 N :=
  (fderiv ℝ (st.extMap σ) (X.chart σ x)).comp (X.lin σ)

/-- A frame, in the common realization, of the contact directions at a point
of two faces. -/
structure SkeletonState.Frame (st : SkeletonState X N) (σ θ : X.K.faces) (x : PL.𝔼 X.m)
    (I : Finset (Fin st.numMarks)) {r : ℕ} (L : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m) : Prop where
  act : ∀ i ∈ I, (st.marks i).p ∈ simplex σ.val ∧ (st.marks i).p ∈ simplex θ.val ∧
    contactDefect X σ (st.extMap σ) (st.marks i) (X.chart σ x) = 0 ∧
    contactDefect X θ (st.extMap θ) (st.marks i) (X.chart θ x) = 0
  range : LinearMap.range L = Submodule.span ℝ {v | ∃ i ∈ I, v = (st.marks i).p-x}
  iso₁ : ∀ z, ‖X.lin σ (L z)‖ = ‖z‖
  iso₂ : ∀ z, ‖X.lin θ (L z)‖ = ‖z‖

/-- The contact component of a displacement `u` in the chart of `σ`. -/
def Polyhedron.comp (X : Polyhedron n) (σ : X.K.faces) {r : ℕ} (L : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m)
    (u : PL.𝔼 X.m) : PL.𝔼 r :=
  LinearMap.adjoint ((X.lin σ).toLinearMap ∘ₗ L) (X.lin σ u)

theorem Polyhedron.comp_inner (X : Polyhedron n) (σ : X.K.faces) {r : ℕ}
    (L : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m) (u : PL.𝔼 X.m) (z : PL.𝔼 r) :
    ⟪X.lin σ (L z),X.lin σ u⟫ = ⟪z,X.comp σ L u⟫ :=
  (LinearMap.adjoint_inner_right ((X.lin σ).toLinearMap ∘ₗ L) z (X.lin σ u)).symm

theorem Polyhedron.comp_add (X : Polyhedron n) (σ : X.K.faces) {r : ℕ}
    (L : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m) (u v : PL.𝔼 X.m) :
    X.comp σ L (u+v) = X.comp σ L u+X.comp σ L v := by
  simp only [Polyhedron.comp,map_add]

theorem Polyhedron.comp_smul (X : Polyhedron n) (σ : X.K.faces) {r : ℕ}
    (L : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m) (c : ℝ) (u : PL.𝔼 X.m) :
    X.comp σ L (c • u) = c • X.comp σ L u := by
  simp only [Polyhedron.comp,map_smul]

theorem Polyhedron.comp_norm_le (X : Polyhedron n) (σ : X.K.faces) {r : ℕ}
    (L : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m) (hL : ∀ z, ‖X.lin σ (L z)‖ = ‖z‖) (u : PL.𝔼 X.m) :
    ‖X.comp σ L u‖ ≤ ‖X.lin σ u‖ := by
  set a := X.comp σ L u with ha
  have h1 : ‖a‖*‖a‖ = ⟪X.lin σ (L a),X.lin σ u⟫ := by
    rw [X.comp_inner,← ha,real_inner_self_eq_norm_mul_norm]
  have h2 := real_inner_le_norm (X.lin σ (L a)) (X.lin σ u)
  rw [hL,← h1] at h2
  by_cases h0 : ‖a‖ = 0
  · rw [h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left h2 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

theorem ext_of_inner_left {r : ℕ} {a b : PL.𝔼 r} (h : ∀ z, ⟪z,a⟫ = ⟪z,b⟫) : a = b := by
  have h1 := h (a-b)
  rw [← sub_eq_zero,← inner_sub_right] at h1
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h1)

/-- The secant inequality for `W`, which represents the difference of the
values at displacements `u` and `v` from `x`. -/
def SkeletonState.PairBound (st : SkeletonState X N) (σ θ : X.K.faces) (x : PL.𝔼 X.m) (η : ℝ)
    (u v : PL.𝔼 X.m) (W : PL.𝔼 N) : Prop :=
  ∀ (I : Finset (Fin st.numMarks)) (r : ℕ) (L : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m), st.Frame σ θ x I L →
    ∀ z t, |⟪st.dext σ x (L z),W-st.dext σ x (L (X.comp σ L u-X.comp θ L v))⟫| ≤
      Real.sqrt (‖z‖^2-‖st.dext σ x (L z)‖^2)*(η*‖W-st.dext σ x (L t)‖)

/-- Near every old admissible point the secants of the new maps are, up to a
small relative error, vectors which satisfy the secant inequality and do not
degenerate. -/
def SkeletonState.SecantModel (st : SkeletonState X N)
    (V : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N) (η : ℝ) : Prop :=
  ∀ σ θ : X.K.faces, σ.val ∉ st.S → θ.val ∉ st.S → ∀ x, x ∈ simplex σ.val → x ∈ simplex θ.val →
    X.chart σ x ∈ st.extAdm σ → ∃ c > 0, ∀ ε > 0, ∃ δ > 0, ∀ᶠ m in atTop,
      ∀ y ∈ simplex σ.val, ∀ z ∈ simplex θ.val, ‖y-x‖ < δ → ‖z-x‖ < δ →
        ∃ W, ‖V m σ (X.chart σ y)-V m θ (X.chart θ z)-W‖ ≤ ε*‖y-z‖ ∧ c*‖y-z‖ ≤ ‖W‖ ∧
          st.PairBound σ θ x η (y-x) (z-x) W

namespace SkeletonState
variable (st : SkeletonState X N)

theorem adm_transfer {σ θ : X.K.faces} (hσ : σ.val ∉ st.S) (hθ : θ.val ∉ st.S)
    {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val) (hx' : x ∈ simplex θ.val)
    (h : X.chart σ x ∈ st.extAdm σ) : X.chart θ x ∈ st.extAdm θ := by
  obtain ⟨ρ,h1,h2,h3⟩ := X.exists_inter_face σ θ x hx hx'
  have hxρ := h3 x hx hx'
  exact (st.adm_face_trace θ ρ hθ h2 x hxρ).mpr ((st.adm_face_trace σ ρ hσ h1 x hxρ).mp h)

/-- A mark active at `x` in one face is active at `x` in every other face, and
lies in the carrier of `x`. -/
theorem contact_transfer {σ θ : X.K.faces} (hσ : σ.val ∉ st.S) (hθ : θ.val ∉ st.S)
    {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val) (hx' : x ∈ simplex θ.val)
    (h : X.chart σ x ∈ st.extAdm σ) (ρ : X.K.faces) (hxρ : x ∈ simplex ρ.val)
    (h1 : ρ.val ⊆ σ.val) (h2 : ρ.val ⊆ θ.val) (i : Fin st.numMarks)
    (hi : (st.marks i).p ∈ simplex σ.val)
    (hc : contactDefect X σ (st.extMap σ) (st.marks i) (X.chart σ x) = 0) :
    (st.marks i).p ∈ simplex ρ.val ∧
      contactDefect X θ (st.extMap θ) (st.marks i) (X.chart θ x) = 0 := by
  have hp : (st.marks i).p ∈ simplex ρ.val := by
    by_contra hn
    exact (st.active_in_min_face σ ρ hσ h1 x hxρ h i hi hn).ne hc
  have hρ : ρ.val ∉ st.S := fun hh => st.extAdm_disjoint_S σ hσ x hx h ρ.val hh hxρ
  have hρa := (st.adm_face_trace σ ρ hσ h1 x hxρ).mp h
  have e1 := st.contactDefect_restrict hρ hσ h1 hxρ (st.extAdm_sub ρ hρ hρa)
    (st.extAdm_sub σ hσ h) (st.marks i) hp
  have e2 := st.contactDefect_restrict hρ hθ h2 hxρ (st.extAdm_sub ρ hρ hρa)
    (st.extAdm_sub θ hθ (st.adm_transfer hσ hθ hx hx' h)) (st.marks i) hp
  exact ⟨hp,by rw [← e2,e1]; exact hc⟩

variable {st}

/-- Contact directions are tangent to every face containing the point. -/
theorem Frame.mem_carrier {σ θ : X.K.faces} (hσ : σ.val ∉ st.S)
    {x : PL.𝔼 X.m} (h : X.chart σ x ∈ st.extAdm σ) {I : Finset (Fin st.numMarks)} {r : ℕ}
    {L : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m} (hL : st.Frame σ θ x I L) (ρ : X.K.faces)
    (hxρ : x ∈ simplex ρ.val) (h1 : ρ.val ⊆ σ.val) (z : PL.𝔼 r) : L z ∈ faceSpan ρ.val := by
  have h3 : L z ∈ LinearMap.range L := ⟨z,rfl⟩
  rw [hL.range] at h3
  refine (Submodule.span_le.mpr ?_) h3
  rintro v ⟨i,hi,rfl⟩
  have hp : (st.marks i).p ∈ simplex ρ.val := by
    by_contra hn
    exact (st.active_in_min_face σ ρ hσ h1 x hxρ h i (hL.act i hi).1 hn).ne (hL.act i hi).2.2.1
  exact sub_mem_faceSpan hp hxρ

theorem Frame.eq_zero {σ θ : X.K.faces} {x : PL.𝔼 X.m} {r : ℕ} {L : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m}
    {I : Finset (Fin st.numMarks)} (hL : st.Frame σ θ x I L) (hI : ¬I.Nonempty) (z : PL.𝔼 r) :
    z = 0 := by
  have h3 : L z ∈ LinearMap.range L := ⟨z,rfl⟩
  rw [hL.range,Finset.not_nonempty_iff_eq_empty.mp hI] at h3
  have h4 : L z = 0 := by simpa using h3
  have h5 := hL.iso₁ z
  rw [h4,map_zero,norm_zero] at h5
  exact norm_eq_zero.mp h5.symm

/-- The transition of two charts is linear on contact directions. -/
theorem Frame.transition {σ θ : X.K.faces} {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val)
    (hx' : x ∈ simplex θ.val) {I : Finset (Fin st.numMarks)} {r : ℕ}
    {L : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m} (hL : st.Frame σ θ x I L) (Φ : PL.𝔼 n →ₗᵢ[ℝ] PL.𝔼 n)
    (hΦ : ∀ x y, x ∈ simplex σ.val → x ∈ simplex θ.val →
      y ∈ simplex σ.val → y ∈ simplex θ.val → Φ (X.lin σ (x-y)) = X.lin θ (x-y)) (z : PL.𝔼 r) :
    Φ (X.lin σ (L z)) = X.lin θ (L z) := by
  have h3 : L z ∈ LinearMap.range L := ⟨z,rfl⟩
  rw [hL.range] at h3
  have h := LinearMap.eqOn_span (f := Φ.toLinearMap ∘ₗ (X.lin σ).toLinearMap)
    (g := (X.lin θ).toLinearMap) (s := {v | ∃ i ∈ I, v = (st.marks i).p-x}) (by
      rintro v ⟨i,hi,rfl⟩
      exact hΦ _ _ (hL.act i hi).1 (hL.act i hi).2.1 hx hx') h3
  exact h

/-- Contact components agree for displacements in the common face. -/
theorem Frame.comp_common {σ θ : X.K.faces} {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val)
    (hx' : x ∈ simplex θ.val) {I : Finset (Fin st.numMarks)} {r : ℕ}
    {L : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m} (hL : st.Frame σ θ x I L) (p q : PL.𝔼 X.m)
    (hp : p ∈ simplex σ.val) (hp' : p ∈ simplex θ.val) (hq : q ∈ simplex σ.val)
    (hq' : q ∈ simplex θ.val) : X.comp σ L (p-q) = X.comp θ L (p-q) := by
  obtain ⟨Φ,hΦ⟩ := X.exists_lin_transition σ θ
  refine ext_of_inner_left fun z => ?_
  rw [← X.comp_inner,← X.comp_inner,← hL.transition hx hx' Φ hΦ z,← hΦ p q hp hp' hq hq',
    Φ.inner_map_map]

/-- Bounds for the contact components and for the difference of the squared
distances, through a common point. -/
theorem pair_comp_bounds (σ θ : X.K.faces) (x : PL.𝔼 X.m)
    (hx : x ∈ simplex σ.val) (hx' : x ∈ simplex θ.val) :
    ∃ C > 0, ∀ y ∈ simplex σ.val, ∀ z ∈ simplex θ.val,
      (∀ (I : Finset (Fin st.numMarks)) (r : ℕ) (L : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m), st.Frame σ θ x I L →
        ‖X.comp σ L (y-x)-X.comp θ L (z-x)‖ ≤ C*‖y-z‖) ∧
      |‖X.lin σ (y-x)‖^2-‖X.lin θ (z-x)‖^2| ≤ C*‖y-z‖*(‖y-x‖+‖z-x‖) := by
  obtain ⟨C₀,hC₀,hp⟩ := X.exists_pair_point σ θ ⟨x,hx,hx'⟩
  obtain ⟨Φ,hΦ⟩ := X.exists_lin_transition σ θ
  let B := ‖X.lin σ‖+‖X.lin θ‖
  have hB : 0 ≤ B := by positivity
  have hσB (u) : ‖X.lin σ u‖ ≤ B*‖u‖ := ((X.lin σ).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _))
  have hθB (u) : ‖X.lin θ u‖ ≤ B*‖u‖ := ((X.lin θ).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _))
  refine ⟨(B+1)*C₀*(2*(B+1)*(C₀+1)+1),by positivity,fun y hy z hz => ?_⟩
  obtain ⟨p,hpσ,hpθ,hb⟩ := hp y hy z hz
  have hyz := norm_nonneg (y-z)
  have hyx := norm_nonneg (y-x)
  have hzx := norm_nonneg (z-x)
  have hyp := norm_nonneg (y-p)
  have hpz := norm_nonneg (p-z)
  have h1 : ‖X.lin σ (y-p)‖+‖X.lin θ (p-z)‖ ≤ (B+1)*C₀*‖y-z‖ := by
    have e1 := hσB (y-p)
    have e2 := hθB (p-z)
    calc _ ≤ B*(‖y-p‖+‖p-z‖) := by linarith
      _ ≤ B*(C₀*‖y-z‖) := mul_le_mul_of_nonneg_left hb hB
      _ ≤ (B+1)*(C₀*‖y-z‖) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have hK : 1 ≤ 2*(B+1)*(C₀+1)+1 := by nlinarith [mul_nonneg hB hC₀.le]
  have hM : 0 ≤ (B+1)*C₀*‖y-z‖ := by positivity
  constructor
  · intro I r L hL
    have e1 : X.comp σ L (y-x) = X.comp σ L (y-p)+X.comp σ L (p-x) := by
      rw [← X.comp_add,sub_add_sub_cancel]
    have e2 : X.comp θ L (z-x) = -X.comp θ L (p-z)+X.comp θ L (p-x) := by
      have : p-x = (p-z)+(z-x) := by abel
      rw [this,X.comp_add]; abel
    have e3 := hL.comp_common hx hx' p x hpσ hpθ hx hx'
    rw [e1,e2,e3]
    have e4 : X.comp σ L (y-p)+X.comp θ L (p-x)-(-X.comp θ L (p-z)+X.comp θ L (p-x)) =
        X.comp σ L (y-p)+X.comp θ L (p-z) := by abel
    rw [e4]
    have e5 := X.comp_norm_le σ L hL.iso₁ (y-p)
    have e6 := X.comp_norm_le θ L hL.iso₂ (p-z)
    have e7 := norm_add_le (X.comp σ L (y-p)) (X.comp θ L (p-z))
    calc _ ≤ (B+1)*C₀*‖y-z‖ := by linarith
      _ ≤ (B+1)*C₀*‖y-z‖*(2*(B+1)*(C₀+1)+1) := le_mul_of_one_le_right hM hK
      _ = _ := by ring
  · have e0 : ‖X.lin σ (p-x)‖ = ‖X.lin θ (p-x)‖ := by
      rw [← hΦ p x hpσ hpθ hx hx',Φ.norm_map]
    have sq (a b : PL.𝔼 n) : |‖a‖^2-‖b‖^2| ≤ ‖a-b‖*(‖a‖+‖b‖) := by
      have : ‖a‖^2-‖b‖^2 = (‖a‖-‖b‖)*(‖a‖+‖b‖) := by ring
      rw [this,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖a‖+‖b‖)]
      exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le a b) (by positivity)
    have hdyz : ‖y-z‖ ≤ ‖y-x‖+‖z-x‖ := by
      have : y-z = (y-x)-(z-x) := by abel
      rw [this]; exact norm_sub_le _ _
    have hpx : ‖p-x‖ ≤ (C₀+1)*(‖y-x‖+‖z-x‖) := by
      have : p-x = (y-x)-(y-p) := by abel
      rw [this]
      have h3 := norm_sub_le (y-x) (y-p)
      have h4 := mul_le_mul_of_nonneg_left hdyz hC₀.le
      nlinarith
    have s1 := sq (X.lin σ (y-x)) (X.lin σ (p-x))
    have s2 := sq (X.lin θ (p-x)) (X.lin θ (z-x))
    rw [← map_sub,sub_sub_sub_cancel_right] at s1 s2
    have t1 := hσB (y-x)
    have t2 := hσB (p-x)
    have t3 := hθB (z-x)
    have t4 := hθB (p-x)
    let R := ‖y-x‖+‖z-x‖
    have hR : 0 ≤ R := by positivity
    have u1 : ‖X.lin σ (y-x)‖+‖X.lin σ (p-x)‖ ≤ 2*(B+1)*(C₀+1)*R := by
      have a1 : B*‖y-x‖ ≤ (B+1)*((C₀+1)*R) := mul_le_mul (by linarith)
        (by simp only [R]; nlinarith) hyx (by positivity)
      have a2 : B*‖p-x‖ ≤ (B+1)*((C₀+1)*R) := mul_le_mul (by linarith) hpx (norm_nonneg _) (by positivity)
      linarith
    have u2 : ‖X.lin θ (p-x)‖+‖X.lin θ (z-x)‖ ≤ 2*(B+1)*(C₀+1)*R := by
      have a1 : B*‖z-x‖ ≤ (B+1)*((C₀+1)*R) := mul_le_mul (by linarith)
        (by simp only [R]; nlinarith) hzx (by positivity)
      have a2 : B*‖p-x‖ ≤ (B+1)*((C₀+1)*R) := mul_le_mul (by linarith) hpx (norm_nonneg _) (by positivity)
      linarith
    have v1 := s1.trans (mul_le_mul_of_nonneg_left u1 (norm_nonneg _))
    have v2 := s2.trans (mul_le_mul_of_nonneg_left u2 (norm_nonneg _))
    have v3 : ‖X.lin σ (y-x)‖^2-‖X.lin θ (z-x)‖^2 =
        (‖X.lin σ (y-x)‖^2-‖X.lin σ (p-x)‖^2)+(‖X.lin θ (p-x)‖^2-‖X.lin θ (z-x)‖^2) := by
      rw [e0]; ring
    rw [v3]
    refine (abs_add_le _ _).trans ((add_le_add v1 v2).trans ?_)
    calc _ = (‖X.lin σ (y-p)‖+‖X.lin θ (p-z)‖)*(2*(B+1)*(C₀+1)*R) := by ring
      _ ≤ ((B+1)*C₀*‖y-z‖)*(2*(B+1)*(C₀+1)*R) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ ((B+1)*C₀*‖y-z‖)*((2*(B+1)*(C₀+1)+1)*R) := by
        apply mul_le_mul_of_nonneg_left _ hM
        exact mul_le_mul_of_nonneg_right (by linarith) hR
      _ = _ := by simp only [R]; ring

/-- Conditions (28) and the lower secant bound of the old state in the form
used by the secant model. -/
theorem pair_bound {σ θ : X.K.faces} (hσ : σ.val ∉ st.S) (hθ : θ.val ∉ st.S)
    {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val) (hx' : x ∈ simplex θ.val)
    (h : X.chart σ x ∈ st.extAdm σ) {u v : PL.𝔼 X.m} (hu : u ∈ tangentSector σ.val x)
    (hv : v ∈ tangentSector θ.val x) :
    st.PairBound σ θ x st.η₀ u v (st.dext σ x u-st.dext θ x v) := by
  intro I r L hL z t
  by_cases hI : I.Nonempty
  · have h' := st.adm_transfer hσ hθ hx hx' h
    obtain ⟨ρ,hρ,hρs⟩ := X.exists_carrier σ x hx
    have hxρ : x ∈ simplex ρ.val := intrinsicInterior_subset hρ
    have hsec (z) : L z ∈ tangentSector ρ.val x := longitudinal_mem_tangentSector ρ.val x hρ _
      (hL.mem_carrier hσ h ρ hxρ (hρs σ hx) z)
    have h1 (z) : L z ∈ tangentSector σ.val x := tangentSector_mono (hρs σ hx) x (hsec z)
    have h2 (z) : L z ∈ tangentSector θ.val x := tangentSector_mono (hρs θ hx') x (hsec z)
    have hrσ : X.chart σ x ∈ regularExterior X none σ (st.extDom σ) := st.extAdm_sub σ hσ h
    have hrθ : X.chart θ x ∈ regularExterior X none θ (st.extDom θ) := st.extAdm_sub θ hθ h'
    set a := X.comp σ L u with ha
    set b := X.comp θ L v with hb
    have hinn (ω : X.K.faces) (hiso : ∀ z, ‖X.lin ω (L z)‖ = ‖z‖) (z w) :
        ⟪X.lin ω (L z),X.lin ω (L w)⟫ = ⟪z,w⟫ :=
      (⟨(X.lin ω).toLinearMap ∘ₗ L,hiso⟩ : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n).inner_map_map z w
    have key := st.diff_fan_bound σ θ hσ hθ x hx hx' h h' hrσ hrθ I hI hL.act r L hL.range
      hL.iso₁ hL.iso₂ (u+L (-a)) (tangentSector_add _ x hx hu (h1 _))
      (v+L (-b)) (tangentSector_add _ x hx' hv (h2 _))
      (fun z => by
        change ⟪X.lin σ (L z),X.lin σ (u+L (-a))⟫ = 0
        rw [map_add,inner_add_right,hinn σ hL.iso₁,X.comp_inner,← ha,inner_neg_right,add_neg_cancel])
      (fun z => by
        change ⟪X.lin θ (L z),X.lin θ (v+L (-b))⟫ = 0
        rw [map_add,inner_add_right,hinn θ hL.iso₂,X.comp_inner,← hb,inner_neg_right,add_neg_cancel])
      z (t-(a-b))
    have hagree (w) : st.dext θ x (L w) = st.dext σ x (L w) :=
      (st.incident_deriv_agree σ θ hσ hθ x hx hx' hrσ hrθ (L w) (h1 w) (h2 w)).symm
    have e1 : st.dext σ x (u+L (-a))-st.dext θ x (v+L (-b)) =
        st.dext σ x u-st.dext θ x v-st.dext σ x (L (a-b)) := by
      rw [map_add,map_add,hagree]
      simp only [map_neg,map_sub]
      abel
    change |⟪st.dext σ x (L z),st.dext σ x (u+L (-a))-st.dext θ x (v+L (-b))⟫| ≤
      Real.sqrt (‖z‖^2-‖st.dext σ x (L z)‖^2)*(st.η₀*
        ‖st.dext σ x (u+L (-a))-st.dext θ x (v+L (-b))-st.dext σ x (L (t-(a-b)))‖) at key
    rw [e1] at key
    have e2 : st.dext σ x u-st.dext θ x v-st.dext σ x (L (a-b))-st.dext σ x (L (t-(a-b))) =
        st.dext σ x u-st.dext θ x v-st.dext σ x (L t) := by
      rw [sub_sub,← map_add,← map_add,add_sub_cancel]
    rwa [e2] at key
  · rw [hL.eq_zero hI z,map_zero,map_zero,inner_zero_left,abs_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg st.η₀_pos.le (norm_nonneg _))

theorem PairBound.mono {σ θ : X.K.faces} {x : PL.𝔼 X.m} {η η' : ℝ} (hη : η ≤ η')
    {u v : PL.𝔼 X.m} {W : PL.𝔼 N} (h : st.PairBound σ θ x η u v W) :
    st.PairBound σ θ x η' u v W := fun I r L hL z t => (h I r L hL z t).trans
  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hη (norm_nonneg _)) (Real.sqrt_nonneg _))

set_option maxHeartbeats 1000000 in
/-- Limits of normalized secants. -/
theorem SecantModel.limit {V : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N} {η : ℝ}
    (hM : st.SecantModel V η) {σ θ : X.K.faces} (hσ : σ.val ∉ st.S) (hθ : θ.val ∉ st.S)
    {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val) (hx' : x ∈ simplex θ.val)
    (h : X.chart σ x ∈ st.extAdm σ) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (y z : ℕ → PL.𝔼 X.m) (hy : ∀ j, y j ∈ simplex σ.val) (hz : ∀ j, z j ∈ simplex θ.val)
    (hyl : Tendsto y atTop (𝓝 x)) (hzl : Tendsto z atTop (𝓝 x)) (hd : ∀ j, 0 < ‖y j-z j‖)
    (u : PL.𝔼 N) (hu : Tendsto (fun j => ‖y j-z j‖⁻¹ •
      (V (k j) σ (X.chart σ (y j))-V (k j) θ (X.chart θ (z j)))) atTop (𝓝 u)) :
    u ≠ 0 ∧ ∀ (I : Finset (Fin st.numMarks)) (r : ℕ) (L : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m),
      st.Frame σ θ x I L → ∀ a₀ : PL.𝔼 r, Tendsto (fun j => ‖y j-z j‖⁻¹ •
        (X.comp σ L (y j-x)-X.comp θ L (z j-x))) atTop (𝓝 a₀) → ∀ ζ t,
        |⟪st.dext σ x (L ζ),u-st.dext σ x (L a₀)⟫| ≤
          Real.sqrt (‖ζ‖^2-‖st.dext σ x (L ζ)‖^2)*(η*‖u-st.dext σ x (L t)‖) := by
  obtain ⟨c,hc,hm⟩ := hM σ θ hσ hθ x hx hx' h
  have hev (i : ℕ) : ∀ᶠ j in atTop, ∃ W, ‖V (k j) σ (X.chart σ (y j))-V (k j) θ (X.chart θ (z j))-W‖ ≤
      1/((i:ℝ)+1)*‖y j-z j‖ ∧ c*‖y j-z j‖ ≤ ‖W‖ ∧ st.PairBound σ θ x η (y j-x) (z j-x) W := by
    obtain ⟨δ,hδ,hm⟩ := hm (1/((i:ℝ)+1)) (by positivity)
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp hyl).eventually_lt_const hδ
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp hzl).eventually_lt_const hδ
    filter_upwards [hk.eventually hm,h1,h2] with j e1 e2 e3
    exact e1 _ (hy j) _ (hz j) e2 e3
  obtain ⟨φ,hφ,hW⟩ := extraction_forall_of_eventually hev
  choose W hW1 hW2 hW3 using hW
  have hφ' := hφ.tendsto_atTop
  let d (i : ℕ) := ‖y (φ i)-z (φ i)‖
  have hd' (i) : 0 < d i := hd _
  have hWl : Tendsto (fun i => (d i)⁻¹ • W i) atTop (𝓝 u) := by
    have h1 : Tendsto (fun i => (d i)⁻¹ • (V (k (φ i)) σ (X.chart σ (y (φ i)))-
        V (k (φ i)) θ (X.chart θ (z (φ i)))-W i)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun i => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [norm_smul,norm_inv,Real.norm_of_nonneg (hd' i).le,inv_mul_le_iff₀ (hd' i)]
      rw [mul_comm]; exact hW1 i
    have h2 := (hu.comp hφ').sub h1
    rw [sub_zero] at h2
    refine h2.congr fun i => ?_
    simp only [Function.comp_apply]
    rw [← smul_sub,sub_sub_cancel]
  refine ⟨?_,?_⟩
  · intro h0
    have h1 : c ≤ ‖u‖ := ge_of_tendsto hWl.norm (Eventually.of_forall fun i => by
      rw [norm_smul,norm_inv,Real.norm_of_nonneg (hd' i).le,le_inv_mul_iff₀ (hd' i),mul_comm]
      exact hW2 i)
    rw [h0,norm_zero] at h1
    linarith
  · intro I r L hL a₀ ha ζ t
    let D : PL.𝔼 r →ₗ[ℝ] PL.𝔼 N := (st.dext σ x).toLinearMap ∘ₗ L
    have hD : Continuous D := D.continuous_of_finiteDimensional
    have h1 (i) : |⟪D ζ,(d i)⁻¹ • W i-D ((d i)⁻¹ • (X.comp σ L (y (φ i)-x)-X.comp θ L (z (φ i)-x)))⟫| ≤
        Real.sqrt (‖ζ‖^2-‖D ζ‖^2)*(η*‖(d i)⁻¹ • W i-D t‖) := by
      have h2 := hW3 i I r L hL ζ (d i • t)
      have h3 : (d i)⁻¹ • W i-D ((d i)⁻¹ • (X.comp σ L (y (φ i)-x)-X.comp θ L (z (φ i)-x))) =
          (d i)⁻¹ • (W i-D (X.comp σ L (y (φ i)-x)-X.comp θ L (z (φ i)-x))) := by
        rw [map_smul,smul_sub]
      have h4 : (d i)⁻¹ • W i-D t = (d i)⁻¹ • (W i-D (d i • t)) := by
        rw [map_smul,smul_sub,smul_smul,inv_mul_cancel₀ (hd' i).ne',one_smul]
      rw [h3,h4,inner_smul_right,abs_mul,norm_smul,norm_inv,Real.norm_of_nonneg (hd' i).le,
        abs_of_pos (inv_pos.mpr (hd' i))]
      calc _ ≤ (d i)⁻¹*(Real.sqrt (‖ζ‖^2-‖D ζ‖^2)*(η*‖W i-D (d i • t)‖)) :=
            mul_le_mul_of_nonneg_left h2 (inv_pos.mpr (hd' i)).le
        _ = _ := by ring
    exact le_of_tendsto_of_tendsto
      (Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := D ζ))
        (hWl.sub ((hD.tendsto a₀).comp (ha.comp hφ')))).abs
      (((hWl.sub_const (D t)).norm.const_mul η).const_mul _) (Eventually.of_forall h1)

/-- New values near a common point are uniformly Lipschitz across two faces. -/
theorem MultiSeq.value_lip {V : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N} {G : X.K.faces → Set (PL.𝔼 n)}
    (A : st.MultiSeq V G) {σ θ : X.K.faces} (hσ : σ.val ∉ st.S) (hθ : θ.val ∉ st.S)
    {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val) (hx' : x ∈ simplex θ.val)
    (h : X.chart σ x ∈ st.extAdm σ) :
    ∃ C > 0, ∃ δ > 0, ∀ m, ∀ y ∈ simplex σ.val, ∀ z ∈ simplex θ.val, ‖y-x‖ < δ → ‖z-x‖ < δ →
      ‖V m σ (X.chart σ y)-V m θ (X.chart θ z)‖ ≤ C*‖y-z‖ := by
  obtain ⟨C₀,hC₀,hp⟩ := X.exists_pair_point σ θ ⟨x,hx,hx'⟩
  have h' := st.adm_transfer hσ hθ hx hx' h
  have hop (ω : X.K.faces) (hω : ω.val ∉ st.S) (ha : X.chart ω x ∈ st.extAdm ω) :
      ∃ δ > 0, ∀ y, ‖y-x‖ < δ → X.chart ω y ∈ st.extDom ω := by
    obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp ((st.extDom_open ω hω).preimage (X.chart_continuous ω))
      x (st.extAdm_sub ω hω ha)
    exact ⟨δ,hδ,fun y hy => hb (by rwa [mem_ball,dist_eq_norm])⟩
  obtain ⟨δ₁,hδ₁,h1⟩ := hop σ hσ h
  obtain ⟨δ₂,hδ₂,h2⟩ := hop θ hθ h'
  let δ := min δ₁ δ₂/(2*C₀+2)
  have hδ : 0 < δ := div_pos (lt_min hδ₁ hδ₂) (by positivity)
  have hδe : (2*C₀+2)*δ = min δ₁ δ₂ := mul_div_cancel₀ _ (by positivity)
  let B := ‖X.lin σ‖+‖X.lin θ‖+1
  have hB : 0 < B := by positivity
  refine ⟨B*C₀,by positivity,δ,hδ,fun m y hy z hz hyx hzx => ?_⟩
  obtain ⟨p,hpσ,hpθ,hb⟩ := hp y hy z hz
  have hyz : ‖y-z‖ ≤ 2*δ := by
    have : y-z = (y-x)-(z-x) := by abel
    rw [this]; exact (norm_sub_le _ _).trans (by linarith)
  have hpx : ‖p-x‖ < min δ₁ δ₂ := by
    have : p-x = (y-x)-(y-p) := by abel
    rw [this]
    have h3 := norm_sub_le (y-x) (y-p)
    have h4 := norm_nonneg (p-z)
    have h5 := mul_le_mul_of_nonneg_left hyz hC₀.le
    nlinarith
  have hδ' : δ ≤ min δ₁ δ₂ := by rw [← hδe]; nlinarith [mul_pos hC₀ hδ]
  have hyd := h1 y (hyx.trans_le (hδ'.trans (min_le_left _ _)))
  have hzd := h2 z (hzx.trans_le (hδ'.trans (min_le_right _ _)))
  have hpd₁ := h1 p (hpx.trans_le (min_le_left _ _))
  have hpd₂ := h2 p (hpx.trans_le (min_le_right _ _))
  have hlip (ω : X.K.faces) (hω : ω.val ∉ st.S) (y z) (hy : X.chart ω y ∈ st.extDom ω)
      (hz : X.chart ω z ∈ st.extDom ω) :
      ‖V m ω (X.chart ω y)-V m ω (X.chart ω z)‖ ≤ ‖X.lin ω‖*‖y-z‖ := by
    obtain ⟨c,hc0,hc1,hs⟩ := (A.face ω hω).short m
    have h3 := hs _ hy _ hz
    rw [dist_eq_norm,dist_eq_norm,← X.lin_sub] at h3
    exact (h3.trans (mul_le_of_le_one_left (norm_nonneg _) hc1.le)).trans ((X.lin ω).le_opNorm _)
  have e1 := hlip σ hσ y p hyd hpd₁
  have e2 := hlip θ hθ p z hpd₂ hzd
  have e3 := A.compat m σ θ hσ hθ p hpσ hpθ hpd₁ hpd₂
  have e4 : V m σ (X.chart σ y)-V m θ (X.chart θ z) =
      (V m σ (X.chart σ y)-V m σ (X.chart σ p))+(V m θ (X.chart θ p)-V m θ (X.chart θ z)) := by
    rw [e3]; abel
  rw [e4]
  have n1 := norm_nonneg (y-p)
  have n2 := norm_nonneg (p-z)
  have m1 : ‖X.lin σ‖*‖y-p‖ ≤ B*‖y-p‖ := mul_le_mul_of_nonneg_right
    (by simp only [B]; linarith [norm_nonneg (X.lin θ)]) n1
  have m2 : ‖X.lin θ‖*‖p-z‖ ≤ B*‖p-z‖ := mul_le_mul_of_nonneg_right
    (by simp only [B]; linarith [norm_nonneg (X.lin σ)]) n2
  calc _ ≤ B*(‖y-p‖+‖p-z‖) := (norm_add_le _ _).trans (by linarith)
    _ ≤ B*(C₀*‖y-z‖) := mul_le_mul_of_nonneg_left hb hB.le
    _ = _ := by ring

end SkeletonState
end PL
