module

public import TubeFan
public import StripJoin
public import JoinCommit

@[expose] public section

/-! The new exterior maps around a prepared face. Inside the tube they are given by the
finished strip map, outside of it they are the old maps. -/

noncomputable section
open Set Metric Topology Filter Geometry
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL
open StripSetup ConicalFaceState
variable {n N : ℕ} {X : Polyhedron n} {τ : X.K.faces} {st₀ : SkeletonState X N} {ζ tol : ℝ}
  {amp : ℝ → ℝ}

/-- The choices around the prepared face which do not depend on the accuracy. -/
structure Tube (P : ConicalFaceState X st₀ τ.val τ.property ζ amp tol) (lam T : ℝ) (s : ℕ) where
  notS : τ.val ∉ P.state.S
  bdry : ∀ η, η ⊂ τ.val → η ∈ X.K.faces → η ∈ P.state.S
  C : StripCoord τ.val.card (X.axSub τ τ)
  S : StripSetup τ.val.card N (P.state.faceMarks τ)
  hp : S.p = P.mp C
  hq : S.q = P.mq
  hF : S.F = P.G C
  hA : S.A = P.axis C
  hΩ : S.Ω ⊆ P.dom C
  hν : S.ν = C.ν
  hgap : S.gap = P.gap
  hm : S.m = P.state.maxActiveMarks
  k : Kernel τ.val.card
  f : S.Family lam T s
  lam_pos : 0 < lam
  lam_le : 512*lam ≤ 1
  T_pos : 0 < T
  T_small : 4*Real.sqrt (2*T) ≤ 1/64
  am0 : 0 ≤ amp P.gap
  am1 : amp P.gap ≤ 1
  am8 : amp P.gap ≤ P.gap/8
  cof : ∀ σ : X.K.faces, τ.val ⊂ σ.val → P.Cof σ
  B₀ : Set (PL.𝔼 n)
  B₁ : Set (PL.𝔼 n)
  open₀ : IsOpen B₀
  open₁ : IsOpen B₁
  adm₀ : P.state.extAdm τ ⊆ B₀
  cl₀ : closure B₀ ⊆ B₁
  ax₀ : ∀ s ∈ closure B₀, s ∈ X.axPlane τ → s ∈ closure (B₀ ∩ X.axPlane τ)
  cpt₁ : IsCompact (closure B₁)
  base₁ : closure B₁ ⊆ P.base
  Q₁ : ∀ σ h, closure B₁ ⊆ (cof σ h).Q
  off₁ : ∀ s ∈ closure B₁, s ∈ X.axPlane τ → X.axPt τ s ∈ simplex τ.val ∧
    ∀ χ ∈ P.state.S, X.axPt τ s ∉ simplex χ
  r₀ : ℝ
  r₀_pos : 0 < r₀
  r₀_rad : r₀ < P.radius
  h₀ : ℝ
  r₀_h : r₀ < h₀
  ball₁ : ∀ W, C.ft (org X τ) W ∈ closure B₁ → |⟪C.ν,W⟫| ≤ h₀ → W ∈ ⋃ t ∈ f.cen, ball t.1 (f.ρs t/2)
  enter₁ : ∀ σ h, ∀ s ∈ closure B₁, s ∈ X.axPlane τ → ∀ p ∈ (cof σ h).K, ‖p‖ ≤ r₀ →
    ∃ x ∈ simplex σ.val, X.chart σ x = X.chart σ (X.axPt τ s)+p
  /-- Barycentric coordinates of the face, along the strip. -/
  β : τ.val → (PL.𝔼 τ.val.card →ᵃ[ℝ] ℝ)
  β_mark : ∀ i, ∀ x ∈ simplex τ.val, 0 ≤ β i (C.pt (org X τ) (X.chart τ x) 0)
  β_ν : ∀ i W (r : ℝ), β i (W+r • C.ν) = β i W
  /-- The marks which are active at one point lie in a proper face. -/
  β_face : ∀ t ∈ S.A, ∃ i, ∀ j, ‖S.F t-S.q j‖ = ‖t-S.p j‖ → β i (S.p j) = 0
  m₀ : ℝ
  m₀_pos : 0 < m₀
  β_low : ∀ i W, C.ft (org X τ) W ∈ closure B₁ → m₀ ≤ β i W
  near₀ : ∀ σ : X.K.faces, τ.val ⊂ σ.val → ∀ y ∈ P.state.extAdm σ, ‖X.perp τ σ y‖ ≤ r₀ →
    X.foot τ σ y ∈ B₀
  avoid : ∀ σ : X.K.faces, τ.val ⊂ σ.val → ∀ x ∈ simplex σ.val, X.foot τ σ (X.chart σ x) ∈ closure B₁ →
    ‖X.perp τ σ (X.chart σ x)‖ ≤ r₀ → ∀ θ : X.K.faces, x ∈ simplex θ.val → τ.val ⊆ θ.val
  ang_lip : ∀ σ h, ∀ y y', X.foot τ σ y ∈ closure B₁ → X.foot τ σ y' ∈ closure B₁ →
    X.perp τ σ y ∈ (cof σ h).K → X.perp τ σ y' ∈ (cof σ h).K → X.perp τ σ y ≠ 0 → X.perp τ σ y' ≠ 0 →
    ‖X.perp τ σ y'‖ ≤ r₀ → ‖(cof σ h).ang y-(cof σ h).ang y'‖ ≤ P.gap/8*‖y-y'‖
  bary₀ : ∀ σ : X.K.faces, τ.val ⊂ σ.val → r₀ < ‖X.perp τ σ (X.chart σ (faceBarycenter σ.val))‖
  c : X.K.faces → ℝ
  c0 : ∀ σ, 0 ≤ c σ
  c1 : ∀ σ, c σ < 1
  c_short : ∀ σ : X.K.faces, σ.val ∉ P.state.S → ∀ x ∈ P.state.extDom σ, ∀ y ∈ P.state.extDom σ,
    ‖P.state.extMap σ x-P.state.extMap σ y‖ ≤ c σ*‖x-y‖

namespace Tube

theorem mem_faceMarks {axis : Option (Finset (PL.𝔼 X.m))} {st : SkeletonState X N axis} {χ : X.K.faces}
    {i : Fin st.numMarks} (h : (st.marks i).p ∈ simplex χ.val) : i ∈ st.faceMarks χ := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩

theorem perp_lip {σ : X.K.faces} (y z : PL.𝔼 n) : ‖X.perp τ σ y-X.perp τ σ z‖ ≤ ‖y-z‖ := by
  rw [perp_sub]; exact perpLin_le _

variable {P : ConicalFaceState X st₀ τ.val τ.property ζ amp tol} {lam Tr : ℝ} {s : ℕ} (D : Tube P lam Tr s)

/-- The transverse frame. -/
def fr : D.S.Frame (PL.𝔼 (N-τ.val.card)) := P.stripFrame D.C D.S D.hF D.hΩ

/-- The strip points with admissible feet. -/
def O₀ : Set (PL.𝔼 τ.val.card) := {W | D.C.ft (org X τ) W ∈ D.B₀ ∧ |⟪D.C.ν,W⟫| < D.h₀}

theorem core₁ (W : PL.𝔼 τ.val.card) (h : D.C.ft (org X τ) W ∈ closure D.B₁) (h0 : 0 ≤ ⟪D.C.ν,W⟫)
    (h1 : ⟪D.C.ν,W⟫ ≤ D.r₀) : W ∈ D.f.core := by
  obtain ⟨t,ht,hW⟩ := mem_iUnion₂.mp (D.ball₁ W h (by rw [abs_of_nonneg h0]; exact h1.trans D.r₀_h.le))
  exact Family.mem_core ht (ball_subset_closedBall hW)

include D in
theorem lam32 : 32*lam ≤ 1 := by have := D.lam_le; have := D.lam_pos; linarith

include D in
theorem coface_notS {σ : X.K.faces} (h : τ.val ⊂ σ.val) : σ.val ∉ P.state.S :=
  P.state.coface_not_mem_ax D.notS h.subset

theorem B₁_cl {s : PL.𝔼 n} (h : s ∈ D.B₁) : s ∈ closure D.B₁ := subset_closure h
theorem B₀_B₁ {s : PL.𝔼 n} (h : s ∈ D.B₀) : s ∈ D.B₁ := D.cl₀ (subset_closure h)
theorem c₀_cl {s : PL.𝔼 n} (h : s ∈ closure D.B₀) : s ∈ closure D.B₁ := subset_closure (D.cl₀ h)

/-- The foot of a point of a coface near the axis. -/
theorem isFoot {σ : X.K.faces} (h : τ.val ⊂ σ.val) {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val)
    (hb : X.foot τ σ (X.chart σ x) ∈ closure D.B₁) :
    X.IsFoot σ τ.val (X.axPt τ (X.foot τ σ (X.chart σ x))) x :=
  (D.cof σ h).isFoot (D.Q₁ σ h hb) (foot_mem_plane h.subset _) ((D.cof σ h).cone.mem x hx) hx
    (tube_point h.subset _).symm

include D in
theorem sub_foot {σ : X.K.faces} (h : τ.val ⊂ σ.val) (y : PL.𝔼 n) :
    y-X.chart σ (X.axPt τ (X.foot τ σ y)) = X.perp τ σ y := by
  nth_rw 1 [← tube_point h.subset y]; rw [add_sub_cancel_left]

/-- The old maps on the axis. -/
theorem axis_val {σ : X.K.faces} (h : τ.val ⊂ σ.val) {s : PL.𝔼 n} (hs : s ∈ closure D.B₁)
    (hsp : s ∈ X.axPlane τ) : X.chart σ (X.axPt τ s) ∈ P.state.extDom σ ∧
      P.state.extMap σ (X.chart σ (X.axPt τ s)) = P.state.extMap τ s := by
  have h1 := (D.off₁ s hs hsp).1
  have h2 : X.IsFoot σ τ.val (X.axPt τ s) (X.axPt τ s) :=
    ⟨h1,simplex_mono h.subset h1,fun w _ => by rw [sub_self,inner_zero_left]⟩
  have hc : X.chart ⟨τ.val,τ.property⟩ (X.axPt τ s) = s := chart_axPt hsp
  obtain ⟨h3,h4⟩ := P.conical σ h _ _ h2 (by rw [hc]; exact D.base₁ hs)
    (by rw [sub_self,norm_zero]; exact P.radius_pos)
  refine ⟨h3,h4.trans ?_⟩
  rw [hc,sub_self,norm_zero,mul_zero,zero_smul,zero_smul,add_zero,add_zero]

/-- Formula (34) in terms of the strip. -/
theorem form {σ : X.K.faces} (h : τ.val ⊂ σ.val) {y : PL.𝔼 n} (hb : X.foot τ σ y ∈ closure D.B₁)
    (h0 : X.perp τ σ y ≠ 0) (hr : ‖X.perp τ σ y‖ ≤ D.r₀)
    (hO : (X.foot τ σ y,tdir τ σ y) ∈ (D.cof σ h).O) : y ∈ P.state.extDom σ ∧
      P.state.extMap σ y = D.S.F (stp D.C σ y)+D.fr.b (stp D.C σ y) ((D.cof σ h).ang y) := by
  obtain ⟨h1,h2⟩ := (D.cof σ h).openAt.form y (D.base₁ hb) h0 (hr.trans_lt D.r₀_rad) hO
  refine ⟨h1,h2.trans ?_⟩
  have hft : D.C.ft (org X τ) (stp D.C σ y) = X.foot τ σ y := stp_ft D.C h.subset y
  have hh := stp_height (σ := σ) D.C y
  rw [D.hF]
  change _ = (P.A (D.C.ft (org X τ) (stp D.C σ y))+(P.lam*⟪D.C.ν,stp D.C σ y⟫) •
    P.normal (D.C.ft (org X τ) (stp D.C σ y)))+
      P.frame (D.C.ft (org X τ) (stp D.C σ y)) ⟪D.C.ν,stp D.C σ y⟫ ((D.cof σ h).ang y)
  rw [hft,hh,(D.cof σ h).ang_eq,LinearIsometry.map_smul]
  rfl

theorem stp_core {σ : X.K.faces} (h : τ.val ⊂ σ.val) {y : PL.𝔼 n} (hb : X.foot τ σ y ∈ closure D.B₁)
    (hr : ‖X.perp τ σ y‖ ≤ D.r₀) : stp D.C σ y ∈ D.f.core := by
  refine D.core₁ _ ?_ ?_ ?_
  · have hft : D.C.ft (org X τ) (stp D.C σ y) = X.foot τ σ y := stp_ft D.C h.subset y
    rw [hft]; exact hb
  · rw [stp_height]; exact norm_nonneg _
  · rw [stp_height]; exact hr

/-- The choices which depend on the accuracy. -/
structure Step where
  Λ : ℝ
  r₁ : ℝ
  δ : ℝ
  Λ_one : 1 ≤ Λ
  r₁_pos : 0 < r₁
  r₁_lt : r₁ < D.r₀
  Z : Final D.k D.f D.fr D.O₀ (amp P.gap) Λ D.r₀ r₁ δ
  hR : Z.R ≤ r₁
  hε : 4*Z.ε^8 < r₁
  hV : ∀ a ∈ Z.S.V, D.C.ft (org X τ) a ∈ D.B₀
  e : ℝ
  hU : ∀ a, D.C.ft (org X τ) a ∈ D.B₀ → ⟪D.C.ν,a⟫ = 0 → ‖Z.S.U a-D.S.F a‖ ≤ e
  far : ∀ σ : X.K.faces, τ.val ⊂ σ.val → e < (1-D.c σ)*r₁
  near : ∀ σ h y, Z.At (D.cof σ h) D.C y → Z.Ok (stp D.C σ y) ((D.cof σ h).ang y) →
    ‖X.perp τ σ y‖ ≤ r₁ → ‖Z.Vt (D.cof σ h) D.C y-P.state.extMap τ (X.foot τ σ y)‖ ≤ 3*r₁
  off : ∀ σ : X.K.faces, τ.val ⊂ σ.val → ∀ i, (P.state.marks i).p ∈ simplex σ.val →
    (P.state.marks i).p ∉ simplex τ.val → ∀ s ∈ closure D.B₁, s ∈ X.axPlane τ →
      ‖P.state.extMap τ s-(P.state.marks i).q‖+4*r₁ <
        ‖X.chart σ (X.axPt τ s)-X.chart σ (P.state.marks i).p‖
  mix : ∀ σ : X.K.faces, τ.val ⊂ σ.val → 5*r₁ < (1-D.c σ)*(D.r₀-r₁)
  /-- The face itself is covered by joins of the fold. -/
  cov_ax : ∀ x ∈ simplex τ.val, ∃ J : MarkedJoin D.S.p D.S.q Z.S.U, D.C.ft (org X τ) J.y ∈ D.B₀ ∧
    ⟪D.C.ν,J.y⟫ = 0 ∧ J.point = D.C.pt (org X τ) (X.chart τ x) 0
  κb : ℝ
  κb0 : 0 ≤ κb
  κb_r₁ : κb*r₁ ≤ D.m₀
  /-- The wedge over the face is covered by joins of the strip map. -/
  cover : ∀ v : PL.𝔼 τ.val.card → PL.𝔼 (N-τ.val.card), Ang D.f D.O₀ (amp P.gap) D.r₀ v →
    ∀ x, 0 < ⟪D.C.ν,x⟫ → (∀ i, κb*⟪D.C.ν,x⟫ ≤ D.β i x) →
      ∃ J : MarkedJoin Z.S.pts Z.S.vals (Z.Ψ v), J.y ∈ Z.adm v ∧ 0 < J.weight none ∧ J.point = x

namespace Step
variable {D} (E : D.Step)

/-- All marks: the old ones, and the vertices of the strip fold. -/
abbrev Ix : Type := Fin P.state.numMarks ⊕ E.Z.S.V

/-- The points of the marks. -/
def pnt : E.Ix → PL.𝔼 X.m :=
  Sum.elim (fun i => (P.state.marks i).p) (fun a => X.axPt τ (D.C.ft (org X τ) a.1))

/-- The values of the marks. -/
def val : E.Ix → PL.𝔼 N := Sum.elim (fun i => (P.state.marks i).q) (fun a => E.Z.S.U a.1)

theorem new_plane (a : E.Z.S.V) : D.C.ft (org X τ) a.1 ∈ X.axPlane τ := D.C.ft_mem _

theorem new_cl (a : E.Z.S.V) : D.C.ft (org X τ) a.1 ∈ closure D.B₁ := D.B₁_cl (D.B₀_B₁ (E.hV _ a.2))

theorem new_mem (a : E.Z.S.V) : E.pnt (Sum.inr a) ∈ simplex τ.val ∧
    ∀ χ ∈ P.state.S, E.pnt (Sum.inr a) ∉ simplex χ := D.off₁ _ (E.new_cl a) (E.new_plane a)

theorem new_height (a : E.Z.S.V) : ⟪D.C.ν,a.1⟫ = 0 := by rw [← D.hν]; exact E.Z.S.V_plane a.2

/-- Every mark in the face is a mark of the strip. -/
theorem to_strip {j : E.Ix} (hj : E.pnt j ∈ simplex τ.val) : ∃ j', E.Z.S.pts j' =
    D.C.pt (org X τ) (X.chart τ (E.pnt j)) 0 ∧ E.Z.S.vals j' = E.val j := by
  rcases j with i | a
  · refine ⟨Sum.inl ⟨i,mem_faceMarks hj⟩,?_,?_⟩
    · change D.S.p _ = _
      rw [D.hp]; rfl
    · change D.S.q _ = _
      rw [D.hq]; rfl
  · refine ⟨Sum.inr a,?_,rfl⟩
    change a.1 = D.C.pt (org X τ) (X.chart τ (X.axPt τ (D.C.ft (org X τ) a.1))) 0
    rw [chart_axPt (E.new_plane a)]
    have := D.C.pt_ft (o := org X τ) a.1
    rw [E.new_height a] at this
    exact this.symm

/-- Every mark of the strip is a mark in the face. -/
theorem of_strip (j' : P.state.faceMarks τ ⊕ E.Z.S.V) : ∃ j, E.pnt j ∈ simplex τ.val ∧
    E.Z.S.pts j' = D.C.pt (org X τ) (X.chart τ (E.pnt j)) 0 ∧ E.Z.S.vals j' = E.val j := by
  rcases j' with i | a
  · refine ⟨Sum.inl i.val,P.state.faceMarks_mem τ i,?_,?_⟩
    · change D.S.p _ = _
      rw [D.hp]; rfl
    · change D.S.q _ = _
      rw [D.hq]; rfl
  · refine ⟨Sum.inr a,(E.new_mem a).1,?_,rfl⟩
    change a.1 = D.C.pt (org X τ) (X.chart τ (X.axPt τ (D.C.ft (org X τ) a.1))) 0
    rw [chart_axPt (E.new_plane a)]
    have := D.C.pt_ft (o := org X τ) a.1
    rw [E.new_height a] at this
    exact this.symm

/-- Admissibility for the strip marks, in the chart of the coface. -/
theorem ok_iff {σ : X.K.faces} (h : τ.val ⊂ σ.val) {y : PL.𝔼 n} (hy : X.perp τ σ y ≠ 0) :
    E.Z.Ok (stp D.C σ y) ((D.cof σ h).ang y) ↔ ∀ j, E.pnt j ∈ simplex τ.val →
      ‖E.Z.Vt (D.cof σ h) D.C y-E.val j‖ ≤ ‖y-X.chart σ (E.pnt j)‖ := by
  constructor
  · intro hok j hj
    obtain ⟨j',h1,h2⟩ := E.to_strip hj
    have := hok j'
    rw [stp_mark_dist D.C h.subset hy hj]
    rw [h1,h2] at this
    exact this
  · intro hall j'
    obtain ⟨j,hj,h1,h2⟩ := E.of_strip j'
    have := hall j hj
    rw [stp_mark_dist D.C h.subset hy hj] at this
    rw [h1,h2]; exact this

theorem r_low : 17/20*E.Z.R ≤ E.r₁ := by have := E.hR; have := E.Z.hR; linarith

/-- The points of a coface in the tube. -/
theorem at_of {σ : X.K.faces} (h : τ.val ⊂ σ.val) {y : PL.𝔼 n} (hy : y ∈ X.chart σ '' simplex σ.val)
    (hb : X.foot τ σ y ∈ closure D.B₁) (h1 : 17/20*E.Z.R ≤ ‖X.perp τ σ y‖) (h2 : ‖X.perp τ σ y‖ ≤ D.r₀) :
    E.Z.At (D.cof σ h) D.C y where
  base := D.base₁ hb
  inQ := D.Q₁ σ h hb
  inK := by obtain ⟨x,hx,rfl⟩ := hy; exact (D.cof σ h).cone.mem x hx
  pos := by
    rw [← norm_pos_iff]
    have := E.Z.hR
    exact lt_of_lt_of_le (by positivity) h1
  core := D.stp_core h hb h2
  low := h1
  high := h2

/-- Above the height `r₁` the new map is the old one. -/
theorem Vt_eq {σ : X.K.faces} (h : τ.val ⊂ σ.val) {y : PL.𝔼 n} (hb : X.foot τ σ y ∈ closure D.B₁)
    (h1 : E.r₁ ≤ ‖X.perp τ σ y‖) (h2 : ‖X.perp τ σ y‖ ≤ D.r₀)
    (hO : (X.foot τ σ y,tdir τ σ y) ∈ (D.cof σ h).O) : y ∈ P.state.extDom σ ∧
      E.Z.Vt (D.cof σ h) D.C y = P.state.extMap σ y := by
  have h0 : X.perp τ σ y ≠ 0 := by rw [← norm_pos_iff]; exact E.r₁_pos.trans_le h1
  obtain ⟨h3,h4⟩ := D.form h hb h0 h2 hO
  refine ⟨h3,?_⟩
  rw [h4]
  have hh : ⟪D.S.ν,stp D.C σ y⟫ = ‖X.perp τ σ y‖ := by rw [D.hν,stp_height]
  exact E.Z.Φ_high (zero_lt_one.trans_le E.Λ_one) E.r₁_pos (D.f.sub (Family.core_D (D.stp_core h hb h2)))
    (by rw [hh]; exact E.hε.trans_le h1) (by rw [hh]; exact h1) _

open scoped Classical in
/-- The new exterior maps. -/
def V (σ : X.K.faces) (y : PL.𝔼 n) : PL.𝔼 N :=
  if h : τ.val ⊂ σ.val then
    (if ‖X.perp τ σ y‖ < E.r₁ ∧ X.foot τ σ y ∈ D.B₁ then E.Z.Vt (D.cof σ h) D.C y else P.state.extMap σ y)
  else P.state.extMap σ y

/-- The admissible points in the tube. -/
def T (σ : X.K.faces) (h : τ.val ⊂ σ.val) : Set (PL.𝔼 n) :=
  {y | y ∈ X.chart σ '' simplex σ.val ∧ X.foot τ σ y ∈ closure D.B₀ ∧ 17/20*E.Z.R ≤ ‖X.perp τ σ y‖ ∧
    ‖X.perp τ σ y‖ ≤ D.r₀ ∧ E.Z.Ok (stp D.C σ y) ((D.cof σ h).ang y)}

open scoped Classical in
/-- The new admissible sets. -/
def Adm (σ : X.K.faces) : Set (PL.𝔼 n) :=
  if h : τ.val ⊂ σ.val then {y | y ∈ P.state.extAdm σ ∧ E.r₁ ≤ ‖X.perp τ σ y‖} ∪ E.T σ h
  else P.state.extAdm σ

theorem V_in {σ : X.K.faces} (h : τ.val ⊂ σ.val) {y : PL.𝔼 n}
    (hy : ‖X.perp τ σ y‖ < E.r₁ ∧ X.foot τ σ y ∈ D.B₁) : E.V σ y = E.Z.Vt (D.cof σ h) D.C y := by
  unfold V; rw [dif_pos h,if_pos hy]

theorem V_out {σ : X.K.faces} {y : PL.𝔼 n} (hy : ¬(‖X.perp τ σ y‖ < E.r₁ ∧ X.foot τ σ y ∈ D.B₁)) :
    E.V σ y = P.state.extMap σ y := by
  unfold V
  by_cases h : τ.val ⊂ σ.val
  · rw [dif_pos h,if_neg hy]
  · rw [dif_neg h]

theorem V_off {σ : X.K.faces} (h : ¬τ.val ⊂ σ.val) : E.V σ = P.state.extMap σ := by
  funext y; unfold V; rw [dif_neg h]

theorem Adm_off {σ : X.K.faces} (h : ¬τ.val ⊂ σ.val) : E.Adm σ = P.state.extAdm σ := by
  unfold Adm; rw [dif_neg h]

theorem mem_Adm {σ : X.K.faces} (h : τ.val ⊂ σ.val) {y : PL.𝔼 n} :
    y ∈ E.Adm σ ↔ (y ∈ P.state.extAdm σ ∧ E.r₁ ≤ ‖X.perp τ σ y‖) ∨ y ∈ E.T σ h := by
  unfold Adm; rw [dif_pos h]; rfl

/-- In the tube the new map is the strip map. -/
theorem V_tube {σ : X.K.faces} (h : τ.val ⊂ σ.val) {y : PL.𝔼 n} (hb : X.foot τ σ y ∈ D.B₁)
    (h2 : ‖X.perp τ σ y‖ ≤ D.r₀) (hO : (X.foot τ σ y,tdir τ σ y) ∈ (D.cof σ h).O) :
    E.V σ y = E.Z.Vt (D.cof σ h) D.C y := by
  by_cases h1 : ‖X.perp τ σ y‖ < E.r₁
  · exact E.V_in h ⟨h1,hb⟩
  · rw [E.V_out (fun h3 => h1 h3.1)]
    exact (E.Vt_eq h (D.B₁_cl hb) (not_lt.mp h1) h2 hO).2.symm

/-- New marks are strictly inactive away from the axis. -/
theorem new_strict {σ : X.K.faces} (h : τ.val ⊂ σ.val) {y : PL.𝔼 n} (hy : y ∈ P.state.extDom σ)
    (hr : E.r₁ ≤ ‖X.perp τ σ y‖) (a : E.Z.S.V) :
    ‖P.state.extMap σ y-E.val (Sum.inr a)‖ < ‖y-X.chart σ (E.pnt (Sum.inr a))‖ := by
  obtain ⟨h1,h2⟩ := D.axis_val h (E.new_cl a) (E.new_plane a)
  have h3 := D.c_short σ (D.coface_notS h) y hy _ h1
  have h4 : P.state.extMap τ (D.C.ft (org X τ) a.1) = D.S.F a.1 := by
    rw [D.hF]; exact (P.G_axis D.C (E.new_height a)).symm
  rw [h2,h4] at h3
  have h5 := E.hU a.1 (E.hV _ a.2) (E.new_height a)
  rw [norm_sub_rev] at h5
  have h6 := norm_sub_le_norm_sub_add_norm_sub (P.state.extMap σ y) (D.S.F a.1) (E.Z.S.U a.1)
  have h7 : ‖X.perp τ σ y‖ ≤ ‖y-X.chart σ (X.axPt τ (D.C.ft (org X τ) a.1))‖ := by
    have := perp_lip (τ := τ) (σ := σ) y (X.chart σ (X.axPt τ (D.C.ft (org X τ) a.1)))
    have h0 : X.perp τ σ (X.chart σ (X.axPt τ (D.C.ft (org X τ) a.1))) = 0 := perp_axis (E.new_mem a).1
    rwa [h0,sub_zero] at this
  have h8 := E.far σ h
  have h9 := mul_le_mul_of_nonneg_left (hr.trans h7) (sub_nonneg.mpr (D.c1 σ).le)
  change ‖P.state.extMap σ y-E.Z.S.U a.1‖ < ‖y-X.chart σ (X.axPt τ (D.C.ft (org X τ) a.1))‖
  linarith

theorem adm_iff {σ : X.K.faces} (hσ : σ.val ∉ P.state.S) {y : PL.𝔼 n} : y ∈ P.state.extAdm σ ↔
    y ∈ P.state.extDom σ ∧ y ∈ X.chart σ '' simplex σ.val ∧ ∀ i, (P.state.marks i).p ∈ simplex σ.val →
      ‖P.state.extMap σ y-(P.state.marks i).q‖ ≤ ‖y-X.chart σ (P.state.marks i).p‖ := by
  rw [P.state.extAdm_eq σ hσ]
  constructor
  · exact fun h => ⟨h.1,h.2.1,fun i hi => contactDefect_nonpos_iff.mp (h.2.2 i hi)⟩
  · exact fun h => ⟨h.1,h.2.1,fun i hi => contactDefect_nonpos_iff.mpr (h.2.2 i hi)⟩

/-- Old admissible points of the tube are new admissible points. -/
theorem old_T {σ : X.K.faces} (h : τ.val ⊂ σ.val) {y : PL.𝔼 n} (hy : y ∈ P.state.extAdm σ)
    (h1 : E.r₁ ≤ ‖X.perp τ σ y‖) (h2 : ‖X.perp τ σ y‖ ≤ D.r₀) : y ∈ E.T σ h := by
  obtain ⟨h3,h4,h5⟩ := (adm_iff (D.coface_notS h)).mp hy
  have hb := D.near₀ σ h y hy h2
  have hb1 := D.B₁_cl (D.B₀_B₁ hb)
  have hA := E.at_of h h4 hb1 (E.r_low.trans h1) h2
  refine ⟨h4,subset_closure hb,E.r_low.trans h1,h2,(E.ok_iff h hA.pos).mpr fun j hj => ?_⟩
  rw [(E.Vt_eq h hb1 h1 h2 hA.link.1).2]
  rcases j with i | a
  · exact h5 i (simplex_mono h.subset hj)
  · exact (E.new_strict h h3 h1 a).le

/-- Marks off the face are strictly inactive for the old map in the tube. -/
theorem old_off {σ : X.K.faces} (h : τ.val ⊂ σ.val) {y : PL.𝔼 n} (hy : y ∈ X.chart σ '' simplex σ.val)
    (hb : X.foot τ σ y ∈ closure D.B₁) (h2 : ‖X.perp τ σ y‖ ≤ D.r₀) (i : Fin P.state.numMarks)
    (hi : (P.state.marks i).p ∈ simplex σ.val) (hi' : (P.state.marks i).p ∉ simplex τ.val) :
    ‖P.state.extMap σ y-(P.state.marks i).q‖ < ‖y-X.chart σ (P.state.marks i).p‖ := by
  obtain ⟨x,hx,rfl⟩ := hy
  have hc : X.chart ⟨τ.val,τ.property⟩ (X.axPt τ (X.foot τ σ (X.chart σ x))) = X.foot τ σ (X.chart σ x) :=
    chart_axPt (foot_mem_plane h.subset _)
  exact contactDefect_neg_iff.mp (P.off_axis_inactive σ h _ x (D.isFoot h hx hb)
    (by rw [hc]; exact D.base₁ hb) (by rw [D.sub_foot h]; exact h2.trans_lt D.r₀_rad) i hi hi')

/-- New admissible points above the height `r₁` are old admissible points. -/
theorem T_old {σ : X.K.faces} (h : τ.val ⊂ σ.val) {y : PL.𝔼 n} (hy : y ∈ E.T σ h)
    (h1 : E.r₁ ≤ ‖X.perp τ σ y‖) : y ∈ P.state.extAdm σ := by
  obtain ⟨h4,hb,h3,h2,hok⟩ := hy
  have hb1 := D.c₀_cl hb
  have hA := E.at_of h h4 hb1 h3 h2
  obtain ⟨h5,h6⟩ := E.Vt_eq h hb1 h1 h2 hA.link.1
  refine (adm_iff (D.coface_notS h)).mpr ⟨h5,h4,fun i hi => ?_⟩
  by_cases hi' : (P.state.marks i).p ∈ simplex τ.val
  · rw [← h6]; exact (E.ok_iff h hA.pos).mp hok (Sum.inl i) hi'
  · exact (old_off h h4 hb1 h2 i hi hi').le

theorem T_at {σ : X.K.faces} (h : τ.val ⊂ σ.val) {y : PL.𝔼 n} (hy : y ∈ E.T σ h) :
    E.Z.At (D.cof σ h) D.C y := E.at_of h hy.1 (D.c₀_cl hy.2.1) hy.2.2.1 hy.2.2.2.1

theorem T_val {σ : X.K.faces} (h : τ.val ⊂ σ.val) {y : PL.𝔼 n} (hy : y ∈ E.T σ h) :
    E.V σ y = E.Z.Vt (D.cof σ h) D.C y := E.V_tube h (D.cl₀ hy.2.1) hy.2.2.2.1 (E.T_at h hy).link.1

/-- Marks off the face are strictly inactive for the new map in the tube. -/
theorem T_off {σ : X.K.faces} (h : τ.val ⊂ σ.val) {y : PL.𝔼 n} (hy : y ∈ E.T σ h)
    (i : Fin P.state.numMarks) (hi : (P.state.marks i).p ∈ simplex σ.val)
    (hi' : (P.state.marks i).p ∉ simplex τ.val) :
    ‖E.V σ y-(P.state.marks i).q‖ < ‖y-X.chart σ (P.state.marks i).p‖ := by
  have hA := E.T_at h hy
  have hb1 := D.c₀_cl hy.2.1
  rcases le_or_gt E.r₁ ‖X.perp τ σ y‖ with h1 | h1
  · rw [E.T_val h hy,(E.Vt_eq h hb1 h1 hy.2.2.2.1 hA.link.1).2]
    exact old_off h hy.1 hb1 hy.2.2.2.1 i hi hi'
  · rw [E.T_val h hy]
    have h2 := E.near σ h y hA hy.2.2.2.2 h1.le
    have h3 := E.off σ h i hi hi' _ hb1 (foot_mem_plane h.subset y)
    have h4 := norm_sub_le_norm_sub_add_norm_sub (E.Z.Vt (D.cof σ h) D.C y)
      (P.state.extMap τ (X.foot τ σ y)) (P.state.marks i).q
    have h5 := norm_sub_le_norm_sub_add_norm_sub (X.chart σ (X.axPt τ (X.foot τ σ y))) y
      (X.chart σ (P.state.marks i).p)
    rw [norm_sub_rev _ y,D.sub_foot h] at h5
    linarith

/-- All marks are admissible at new admissible points. -/
theorem T_marks {σ : X.K.faces} (h : τ.val ⊂ σ.val) {y : PL.𝔼 n} (hy : y ∈ E.T σ h) (j : E.Ix)
    (hj : E.pnt j ∈ simplex σ.val) : ‖E.V σ y-E.val j‖ ≤ ‖y-X.chart σ (E.pnt j)‖ := by
  by_cases hj' : E.pnt j ∈ simplex τ.val
  · rw [E.T_val h hy]; exact (E.ok_iff h (E.T_at h hy).pos).mp hy.2.2.2.2 j hj'
  · rcases j with i | a
    · exact (E.T_off h hy i hj hj').le
    · exact (hj' (E.new_mem a).1).elim

/-- Active marks in the tube belong to the face. -/
theorem T_active {σ : X.K.faces} (h : τ.val ⊂ σ.val) {y : PL.𝔼 n} (hy : y ∈ E.T σ h) (j : E.Ix)
    (hj : E.pnt j ∈ simplex σ.val) (ha : ‖E.V σ y-E.val j‖ = ‖y-X.chart σ (E.pnt j)‖) :
    E.pnt j ∈ simplex τ.val := by
  by_contra hj'
  rcases j with i | a
  · exact (E.T_off h hy i hj hj').ne ha
  · exact hj' (E.new_mem a).1

/-- Near a new admissible point the new map is the old one or the strip map. -/
theorem cases {σ : X.K.faces} (h : τ.val ⊂ σ.val) {y : PL.𝔼 n} (hy : y ∈ E.Adm σ) :
    (y ∈ P.state.extAdm σ ∧ D.r₀ ≤ ‖X.perp τ σ y‖ ∧ E.V σ =ᶠ[𝓝 y] P.state.extMap σ) ∨
    (y ∈ E.T σ h ∧ ‖X.perp τ σ y‖ < D.r₀ ∧ E.V σ =ᶠ[𝓝 y] E.Z.Vt (D.cof σ h) D.C ∧
      ∀ᶠ z in 𝓝 y, X.foot τ σ z ∈ D.B₁ ∧ 17/20*E.Z.R < ‖X.perp τ σ z‖ ∧ ‖X.perp τ σ z‖ < D.r₀ ∧
        (X.foot τ σ z,tdir τ σ z) ∈ (D.cof σ h).O) := by
  have hhigh : E.r₁ < ‖X.perp τ σ y‖ → E.V σ =ᶠ[𝓝 y] P.state.extMap σ := fun hr => by
    have hO : IsOpen {z | E.r₁ < ‖X.perp τ σ z‖} := isOpen_lt continuous_const perp_continuous.norm
    filter_upwards [hO.mem_nhds hr] with z hz
    exact E.V_out fun h' => absurd h'.1 (not_lt.mpr (le_of_lt hz))
  have key : (y ∈ P.state.extAdm σ ∧ D.r₀ ≤ ‖X.perp τ σ y‖) ∨ (y ∈ E.T σ h ∧ ‖X.perp τ σ y‖ < D.r₀) := by
    have hr := E.r₁_lt
    rcases (E.mem_Adm h).mp hy with ⟨h1,h2⟩ | h1
    · rcases lt_or_ge ‖X.perp τ σ y‖ D.r₀ with h3 | h3
      · exact Or.inr ⟨E.old_T h h1 h2 h3.le,h3⟩
      · exact Or.inl ⟨h1,h3⟩
    · rcases lt_or_ge ‖X.perp τ σ y‖ D.r₀ with h3 | h3
      · exact Or.inr ⟨h1,h3⟩
      · exact Or.inl ⟨E.T_old h h1 (hr.le.trans h3),h3⟩
  rcases key with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact Or.inl ⟨h1,h2,hhigh (E.r₁_lt.trans_le h2)⟩
  · have hA := E.T_at h h1
    have hlow : 17/20*E.Z.R < ‖X.perp τ σ y‖ := by
      obtain ⟨t,_,_,ho⟩ := hA.out D.hν D.am0 D.am1 h1.2.2.2.2
      have := ho.high
      rw [D.hν,stp_height] at this
      have := E.Z.hR
      linarith
    have he : ∀ᶠ z in 𝓝 y, X.foot τ σ z ∈ D.B₁ ∧ 17/20*E.Z.R < ‖X.perp τ σ z‖ ∧ ‖X.perp τ σ z‖ < D.r₀ ∧
        (X.foot τ σ z,tdir τ σ z) ∈ (D.cof σ h).O := by
      have e1 := foot_continuous.continuousAt.eventually (D.open₁.mem_nhds (D.cl₀ h1.2.1))
      have e2 := (isOpen_lt continuous_const perp_continuous.norm).mem_nhds hlow
      have e3 := (isOpen_lt perp_continuous.norm continuous_const).mem_nhds h2
      have hc : ContinuousAt (fun z => (X.foot τ σ z,tdir τ σ z)) y :=
        foot_continuous.continuousAt.prodMk (tdir_contDiffAt (k := 0) hA.pos).continuousAt
      have e4 := hc.eventually ((D.cof σ h).openAt.isOpen.mem_nhds hA.link.1)
      filter_upwards [e1,e2,e3,e4] with z z1 z2 z3 z4 using ⟨z1,z2,z3,z4⟩
    exact Or.inr ⟨h1,h2,he.mono fun z hz => E.V_tube h hz.1 hz.2.2.1.le hz.2.2.2,he⟩

end Step
end Tube
end PL
