module

public import TubeState
public import StripUnique
public import ExteriorNoncollision
public import FaceNormalization

@[expose] public section

/-! Points of the new joins near the prepared face, written in strip coordinates, and
their limits when the strip parameters tend to zero (§12). -/

noncomputable section
open Set Metric Topology Filter Geometry
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL

/-- An average of points near `c` is near `c`. -/
theorem avg_dist {V κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype κ] {m : ℝ} {w : κ → ℝ}
    (hm : 0 < m) (h0 : ∀ i, 0 ≤ w i) (y : V) (z : κ → V) (c : V) {ρ : ℝ} (hy : ‖y-c‖ ≤ ρ)
    (hz : ∀ i, 0 < w i → ‖z i-c‖ ≤ ρ) : ‖(m+∑ i, w i)⁻¹ • (m • y+∑ i, w i • z i)-c‖ ≤ ρ := by
  set M := m+∑ i, w i with hM
  have hM0 : 0 < M := add_pos_of_pos_of_nonneg hm (Finset.sum_nonneg fun i _ => h0 i)
  have h1 : M • (M⁻¹ • (m • y+∑ i, w i • z i)-c) = m • (y-c)+∑ i, w i • (z i-c) := by
    rw [smul_sub,smul_inv_smul₀ hM0.ne',hM,add_smul,Finset.sum_smul,smul_sub]
    simp only [smul_sub,Finset.sum_sub_distrib]
    abel
  have h2 : M*‖M⁻¹ • (m • y+∑ i, w i • z i)-c‖ ≤ M*ρ := by
    have e : M*‖M⁻¹ • (m • y+∑ i, w i • z i)-c‖ = ‖M • (M⁻¹ • (m • y+∑ i, w i • z i)-c)‖ := by
      rw [norm_smul,Real.norm_of_nonneg hM0.le]
    rw [e,h1,hM,add_mul,Finset.sum_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)))
    · rw [norm_smul,Real.norm_of_nonneg hm.le]; exact mul_le_mul_of_nonneg_left hy hm.le
    · rw [norm_smul,Real.norm_of_nonneg (h0 i)]
      rcases (h0 i).eq_or_lt with h | h
      · rw [← h,zero_mul,zero_mul]
      · exact mul_le_mul_of_nonneg_left (hz i h) h.le
  exact le_of_mul_le_mul_left h2 hM0

variable {n N : ℕ}

/-- The charts are bi-Lipschitz on the faces. -/
theorem Polyhedron.exists_chart_lower (X : Polyhedron n) : ∃ C > 0, ∀ σ : X.K.faces, ∀ x ∈ simplex σ.val,
    ∀ y ∈ simplex σ.val, ‖x-y‖ ≤ C*‖X.chart σ x-X.chart σ y‖ := by
  classical
  haveI : Finite X.K.faces := X.finite.to_subtype
  have := Fintype.ofFinite X.K.faces
  choose c hc h using X.lin_lower
  refine ⟨1+∑ σ, (c σ)⁻¹,by have : 0 ≤ ∑ σ, (c σ)⁻¹ := Finset.sum_nonneg fun σ _ => (inv_pos.mpr (hc σ)).le
                            linarith,fun σ x hx y hy => ?_⟩
  have h1 := h σ _ (sub_mem_faceSpan hx hy)
  rw [X.lin_sub] at h1
  have h2 : ‖x-y‖ ≤ (c σ)⁻¹*‖X.chart σ x-X.chart σ y‖ := by
    rw [inv_mul_eq_div,le_div_iff₀ (hc σ),mul_comm]; exact h1
  have h3 : (c σ)⁻¹ ≤ ∑ σ, (c σ)⁻¹ :=
    Finset.single_le_sum (f := fun σ => (c σ)⁻¹) (fun σ _ => (inv_pos.mpr (hc σ)).le) (Finset.mem_univ σ)
  exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

theorem Polyhedron.chart_sum (X : Polyhedron n) (σ : X.K.faces) {κ : Type*} [Fintype κ] {m : ℝ} {w : κ → ℝ}
    (h : m+∑ i, w i = 1) (y : PL.𝔼 X.m) (p : κ → PL.𝔼 X.m) :
    X.chart σ (m • y+∑ i, w i • p i) = m • X.chart σ y+∑ i, w i • X.chart σ (p i) := by
  have ht : ∑ i : Option κ, (fun i : Option κ => i.elim m w) i = 1 := by rw [Fintype.sum_option]; exact h
  have h1 := Finset.map_affineCombination (s := Finset.univ) (fun i : Option κ => i.elim y p)
    (fun i : Option κ => i.elim m w) ht (X.chart σ)
  rw [Finset.affineCombination_eq_linear_combination _ _ _ ht,
    Finset.affineCombination_eq_linear_combination _ _ _ ht,Fintype.sum_option,Fintype.sum_option] at h1
  exact h1

/-- A point of a face with known chart value is the combination itself. -/
theorem Polyhedron.of_chart_sum (X : Polyhedron n) (σ : X.K.faces) {κ : Type*} [Fintype κ] {m : ℝ} {w : κ → ℝ}
    (hm : 0 ≤ m) (hw : ∀ i, 0 ≤ w i) (h : m+∑ i, w i = 1) {x y : PL.𝔼 X.m} {p : κ → PL.𝔼 X.m}
    (hx : x ∈ simplex σ.val) (hy : y ∈ simplex σ.val) (hp : ∀ i, p i ∈ simplex σ.val)
    (he : X.chart σ x = m • X.chart σ y+∑ i, w i • X.chart σ (p i)) : m • y+∑ i, w i • p i = x := by
  have h1 := X.comb_eq σ (fun i : Option κ => i.elim y p) (fun i : Option κ => i.elim m w)
    (fun i => by cases i with
      | none => exact hm
      | some i => exact hw i) (by rw [Fintype.sum_option]; exact h) (fun i => by cases i with
      | none => exact hy
      | some i => exact hp i) x hx (by rw [Fintype.sum_option]; exact he.symm)
  rw [Fintype.sum_option] at h1
  exact h1.symm

theorem Polyhedron.sum_mem (X : Polyhedron n) (σ : X.K.faces) {κ : Type*} [Fintype κ] {m : ℝ} {w : κ → ℝ}
    (hm : 0 ≤ m) (hw : ∀ i, 0 ≤ w i) (h : m+∑ i, w i = 1) {y : PL.𝔼 X.m} {p : κ → PL.𝔼 X.m}
    (hy : y ∈ simplex σ.val) (hp : ∀ i, p i ∈ simplex σ.val) : m • y+∑ i, w i • p i ∈ simplex σ.val := by
  have h1 := (convex_convexHull ℝ (σ.val : Set (PL.𝔼 X.m))).sum_mem (t := Finset.univ)
    (w := fun i : Option κ => i.elim m w) (z := fun i : Option κ => i.elim y p) (fun i _ => by
      cases i with
      | none => exact hm
      | some i => exact hw i) (by rw [Fintype.sum_option]; exact h) (fun i _ => by
      cases i with
      | none => exact hy
      | some i => exact hp i)
  rw [Fintype.sum_option] at h1
  exact h1

open StripSetup ConicalFaceState
variable {X : Polyhedron n} {τ : X.K.faces} {st₀ : SkeletonState X N} {ζ tol : ℝ}
  {amp : ℝ → ℝ}

theorem StripCoord.pt_sub {n d : ℕ} {W : Submodule ℝ (PL.𝔼 n)} (C : StripCoord d W) (o a : PL.𝔼 n) (r r' : ℝ) :
    C.pt o a r-C.pt o a r' = (r-r') • C.ν := by
  unfold StripCoord.pt
  rw [sub_smul]; abel

namespace Tube
variable {P : ConicalFaceState X st₀ τ.val τ.property ζ amp tol} {lam T : ℝ} {s : ℕ} (D : Tube P lam T s)

/-- The strip point of a point of the axis. -/
def ax (s : PL.𝔼 n) : PL.𝔼 τ.val.card := D.C.pt (org X τ) s 0

theorem ax_height (s : PL.𝔼 n) : ⟪D.C.ν,D.ax s⟫ = 0 := D.C.height_pt _ _

theorem ax_ft {s : PL.𝔼 n} (hs : s ∈ X.axPlane τ) : D.C.ft (org X τ) (D.ax s) = s := D.C.ft_pt hs 0

theorem ax_dist {s s' : PL.𝔼 n} (hs : s ∈ X.axPlane τ) (hs' : s' ∈ X.axPlane τ) : ‖D.ax s-D.ax s'‖ = ‖s-s'‖ :=
  D.C.pt_dist hs hs' 0

theorem unitν : ‖D.C.ν‖ = 1 := by rw [← D.hν]; exact D.S.unit

theorem sub_ax (W : PL.𝔼 τ.val.card) : ‖W-D.ax (D.C.ft (org X τ) W)‖ = |⟪D.C.ν,W⟫| := by
  have h := D.C.pt_ft (o := org X τ) W
  have h1 := D.C.pt_sub (org X τ) (D.C.ft (org X τ) W) ⟪D.C.ν,W⟫ 0
  rw [h,sub_zero] at h1
  change ‖W-D.C.pt (org X τ) (D.C.ft (org X τ) W) 0‖ = _
  rw [h1,norm_smul,D.unitν,mul_one,Real.norm_eq_abs]

theorem F_ax {s : PL.𝔼 n} (hs : s ∈ X.axPlane τ) : D.S.F (D.ax s) = P.state.extMap τ s := by
  rw [D.hF]
  refine (P.G_axis D.C (D.ax_height s)).trans ?_
  rw [D.ax_ft hs]; rfl

theorem p_ax (i : P.state.faceMarks τ) : D.S.p i = D.ax (X.chart τ (P.state.marks i.val).p) := by
  rw [D.hp]; rfl

theorem q_eq (i : P.state.faceMarks τ) : D.S.q i = (P.state.marks i.val).q := by rw [D.hq]; rfl

theorem ax_Ω {s : PL.𝔼 n} (hs : s ∈ closure D.B₁) (hsp : s ∈ X.axPlane τ) : D.ax s ∈ D.S.Ω := by
  refine D.f.sub (Family.core_D (D.core₁ _ ?_ ?_ ?_))
  · rw [D.ax_ft hsp]; exact hs
  · rw [D.ax_height]
  · rw [D.ax_height]; exact D.r₀_pos.le

theorem F_strip {W : PL.𝔼 τ.val.card} (hW : D.C.ft (org X τ) W ∈ closure D.B₁) (h0 : 0 ≤ ⟪D.C.ν,W⟫)
    (h1 : ⟪D.C.ν,W⟫ ≤ D.r₀) : W ∈ D.S.Ω ∧
      ‖D.S.F W-P.state.extMap τ (D.C.ft (org X τ) W)‖ ≤ ⟪D.C.ν,W⟫ := by
  have hΩ : W ∈ D.S.Ω := D.f.sub (Family.core_D (D.core₁ W hW h0 h1))
  refine ⟨hΩ,?_⟩
  have h9 : D.S.F (D.ax (D.C.ft (org X τ) W)) = P.state.extMap τ (D.C.ft (org X τ) W) := D.F_ax (D.C.ft_mem W)
  rw [← h9]
  have h2 := D.S.short W hΩ _ (D.ax_Ω hW (D.C.ft_mem W))
  rw [dist_eq_norm,dist_eq_norm,D.sub_ax,abs_of_nonneg h0] at h2
  exact h2.trans (mul_le_of_le_one_left h0 D.S.c_lt.le)

/-- The foot map as an affine map. -/
def ftA : PL.𝔼 τ.val.card →ᵃ[ℝ] PL.𝔼 n :=
  D.C.E.toLinearMap.toAffineMap+AffineMap.const ℝ (PL.𝔼 τ.val.card) (org X τ)

theorem ftA_eq (W) : D.ftA W = D.C.ft (org X τ) W := by
  change D.C.E W+org X τ = org X τ+D.C.E W
  exact add_comm _ _

theorem ft_sum {κ : Type*} [Fintype κ] {m : ℝ} {w : κ → ℝ} (h : m+∑ i, w i = 1) (y : PL.𝔼 τ.val.card)
    (p : κ → PL.𝔼 τ.val.card) : D.C.ft (org X τ) (m • y+∑ i, w i • p i) =
      m • D.C.ft (org X τ) y+∑ i, w i • D.C.ft (org X τ) (p i) := by
  have ht : ∑ i : Option κ, (fun i : Option κ => i.elim m w) i = 1 := by rw [Fintype.sum_option]; exact h
  have h1 := Finset.map_affineCombination (s := Finset.univ) (fun i : Option κ => i.elim y p)
    (fun i : Option κ => i.elim m w) ht D.ftA
  rw [Finset.affineCombination_eq_linear_combination _ _ _ ht,
    Finset.affineCombination_eq_linear_combination _ _ _ ht,Fintype.sum_option,Fintype.sum_option] at h1
  simp only [Function.comp_apply,Option.elim,ftA_eq] at h1
  exact h1

/-- Limits of admissible strip points of small height. -/
theorem limit_point {W : ℕ → PL.𝔼 τ.val.card} {Y : ℕ → PL.𝔼 N}
    (hB : ∀ j, D.C.ft (org X τ) (W j) ∈ closure D.B₀)
    (hh : Tendsto (fun j => ⟪D.C.ν,W j⟫) atTop (𝓝 0))
    (hY : Tendsto (fun j => Y j-P.state.extMap τ (D.C.ft (org X τ) (W j))) atTop (𝓝 0))
    (hadm : ∀ j i, ‖Y j-D.S.q i‖ ≤ ‖W j-D.S.p i‖) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ s₀ ∈ P.state.extAdm τ, s₀ ∈ closure D.B₁ ∧ s₀ ∈ X.axPlane τ ∧
      Tendsto (fun j => D.C.ft (org X τ) (W (φ j))) atTop (𝓝 s₀) ∧
      Tendsto (fun j => W (φ j)) atTop (𝓝 (D.ax s₀)) ∧
      Tendsto (fun j => Y (φ j)) atTop (𝓝 (P.state.extMap τ s₀)) ∧
      ∀ i, (∃ᶠ j in atTop, ‖Y (φ j)-D.S.q i‖ = ‖W (φ j)-D.S.p i‖) →
        contactDefect X τ (P.state.extMap τ) (P.state.marks i.val) s₀ = 0 := by
  have hcpt : IsCompact (closure D.B₀) := D.cpt₁.of_isClosed_subset isClosed_closure fun s hs => D.c₀_cl hs
  obtain ⟨s₀,hs₀,φ,hφ,hs⟩ := hcpt.tendsto_subseq hB
  have hφ' := hφ.tendsto_atTop
  have hs₁ : s₀ ∈ closure D.B₁ := D.c₀_cl hs₀
  have hsp : s₀ ∈ X.axPlane τ := axPlane_closed.mem_of_tendsto hs (Eventually.of_forall fun j => D.C.ft_mem _)
  have hW : Tendsto (fun j => W (φ j)) atTop (𝓝 (D.ax s₀)) := by
    have h1 := (D.C.pt_continuous (o := org X τ)).tendsto (s₀,(0:ℝ))
    have h2 := h1.comp (hs.prodMk_nhds (hh.comp hφ'))
    refine h2.congr fun j => ?_
    exact D.C.pt_ft (o := org X τ) (W (φ j))
  have hbase : s₀ ∈ P.base := D.base₁ hs₁
  have hFc : ContinuousAt (P.state.extMap τ) s₀ :=
    P.axis_smooth.continuousOn.continuousAt (P.base_open.mem_nhds hbase)
  have hY' : Tendsto (fun j => Y (φ j)) atTop (𝓝 (P.state.extMap τ s₀)) := by
    have h1 := (hY.comp hφ').add (hFc.tendsto.comp hs)
    rw [zero_add] at h1
    exact h1.congr fun j => sub_add_cancel _ _
  have hd (i : P.state.faceMarks τ) : ‖D.ax s₀-D.S.p i‖ = ‖s₀-X.chart τ (P.state.marks i.val).p‖ := by
    rw [D.p_ax]; exact D.ax_dist hsp (chart_mem_plane (P.state.faceMarks_mem τ i))
  have hn (i : P.state.faceMarks τ) := (hY'.sub_const (D.S.q i)).norm
  have hm (i : P.state.faceMarks τ) := (hW.sub_const (D.S.p i)).norm
  refine ⟨φ,hφ,s₀,?_,hs₁,hsp,hs,hW,hY',fun i hf => ?_⟩
  · refine (Step.adm_iff D.notS).mpr ⟨P.base_sub_dom hbase,⟨X.axPt τ s₀,(D.off₁ s₀ hs₁ hsp).1,chart_axPt hsp⟩,
      fun i hi => ?_⟩
    have h1 := le_of_tendsto_of_tendsto' (hn ⟨i,mem_faceMarks hi⟩) (hm ⟨i,mem_faceMarks hi⟩) fun j => hadm _ _
    rw [hd,D.q_eq] at h1
    exact h1
  · have h1 : ‖P.state.extMap τ s₀-D.S.q i‖ = ‖D.ax s₀-D.S.p i‖ :=
      tendsto_nhds_unique_of_frequently_eq (hn i) (hm i) hf
    rw [hd,D.q_eq] at h1
    exact contactDefect_zero_iff.mpr h1

namespace Step
variable {D} (E : D.Step)

/-- A point `x` with the value `R` written by one point near the axis and by marks of
the face, with the strip coordinates `sx`. -/
structure Rep (Cx : ℝ) (x : PL.𝔼 X.m) (R : PL.𝔼 N) (sx : PL.𝔼 τ.val.card) where
  W : PL.𝔼 τ.val.card
  Y : PL.𝔼 N
  yx : PL.𝔼 X.m
  w₀ : ℝ
  w : P.state.faceMarks τ ⊕ E.Z.S.V → ℝ
  pos : 0 < w₀
  nonneg : ∀ l, 0 ≤ w l
  total : w₀+∑ l, w l = 1
  src : w₀ • yx+∑ l, w l • E.pnt (E.ixs l) = x
  tgt : w₀ • Y+∑ l, w l • E.Z.S.vals l = R
  str : w₀ • W+∑ l, w l • E.Z.S.pts l = sx
  adm : ∀ l, ‖Y-E.Z.S.vals l‖ ≤ ‖W-E.Z.S.pts l‖
  contact : ∀ l, 0 < w l → ‖Y-E.Z.S.vals l‖ = ‖W-E.Z.S.pts l‖
  foot : D.C.ft (org X τ) W ∈ closure D.B₀
  h0 : 0 ≤ ⟪D.C.ν,W⟫
  h1 : ⟪D.C.ν,W⟫ ≤ D.r₀
  val : ‖Y-P.state.extMap τ (D.C.ft (org X τ) W)‖ ≤ 3*E.r₁+⟪D.C.ν,W⟫
  near : ‖yx-X.axPt τ (D.C.ft (org X τ) W)‖ ≤ Cx*⟪D.C.ν,W⟫

/-- The point `x` is on a join of the tube. -/
structure TubeKind (x : PL.𝔼 X.m) (R : PL.𝔼 N) (sx : PL.𝔼 τ.val.card) where
  σ : X.K.faces
  h : τ.val ⊂ σ.val
  p : PL.𝔼 X.m
  hp : p ∈ simplex σ.val
  T : X.chart σ p ∈ E.T σ h
  w₀ : ℝ
  w : P.state.faceMarks τ ⊕ E.Z.S.V → ℝ
  hx : x ∈ simplex σ.val
  pos : 0 < w₀
  nonneg : ∀ l, 0 ≤ w l
  total : w₀+∑ l, w l = 1
  src : X.chart σ x = w₀ • X.chart σ p+∑ l, w l • X.chart σ (E.pnt (E.ixs l))
  tgt : w₀ • E.Z.Vt (D.cof σ h) D.C (X.chart σ p)+∑ l, w l • E.Z.S.vals l = R
  contact : ∀ l, 0 < w l → ‖E.Z.Vt (D.cof σ h) D.C (X.chart σ p)-E.Z.S.vals l‖ =
    ‖stp D.C σ (X.chart σ p)-E.Z.S.pts l‖
  hsx : sx = stp D.C σ (X.chart σ x)

/-- The point `x` is on a join of the fold. -/
structure AxKind (x : PL.𝔼 X.m) (R : PL.𝔼 N) (sx : PL.𝔼 τ.val.card) where
  hx : x ∈ simplex τ.val
  J : MarkedJoin D.S.p D.S.q E.Z.S.U
  foot : D.C.ft (org X τ) J.y ∈ D.B₀
  height : ⟪D.C.ν,J.y⟫ = 0
  point : J.point = D.ax (X.chart τ x)
  pos : 0 < J.weight none
  val : R = E.fold x
  hsx : sx = D.ax (X.chart τ x)

variable {E}
variable {x : PL.𝔼 X.m} {R : PL.𝔼 N} {sx : PL.𝔼 τ.val.card}

theorem ixs_face (l) : E.pnt (E.ixs l) ∈ simplex τ.val := (E.ixs_spec l).1

theorem TubeKind.src' (k : E.TubeKind x R sx) : k.w₀ • k.p+∑ l, k.w l • E.pnt (E.ixs l) = x :=
  X.of_chart_sum k.σ k.pos.le k.nonneg k.total k.hx k.hp (fun l => simplex_mono k.h.subset (ixs_face l)) k.src

theorem TubeKind.str (k : E.TubeKind x R sx) :
    k.w₀ • stp D.C k.σ (X.chart k.σ k.p)+∑ l, k.w l • E.Z.S.pts l = sx ∧
      tdir τ k.σ (X.chart k.σ x) = tdir τ k.σ (X.chart k.σ k.p) ∧ X.perp τ k.σ (X.chart k.σ x) ≠ 0 := by
  have h := stp_comb D.C k.h.subset k.pos k.total (E.T_at k.h k.T).pos (a := fun l => E.pnt (E.ixs l))
    fun l _ => ixs_face l
  rw [← k.src] at h
  refine ⟨?_,h.2⟩
  refine Eq.trans ?_ (h.1.symm.trans k.hsx.symm)
  congr 1
  exact Finset.sum_congr rfl fun l _ => by rw [(E.ixs_spec l).2.1]; rfl

theorem TubeKind.rep (k : E.TubeKind x R sx) {Cx : ℝ} (hCx : ∀ σ : X.K.faces, ∀ x ∈ simplex σ.val,
    ∀ y ∈ simplex σ.val, ‖x-y‖ ≤ Cx*‖X.chart σ x-X.chart σ y‖) :
    ∃ r : E.Rep Cx x R sx, ⟪D.C.ν,r.W⟫ = ‖X.perp τ k.σ (X.chart k.σ k.p)‖ := by
  have hA := E.T_at k.h k.T
  have hft : D.C.ft (org X τ) (stp D.C k.σ (X.chart k.σ k.p)) = X.foot τ k.σ (X.chart k.σ k.p) :=
    stp_ft D.C k.h.subset _
  have hhe : ⟪D.C.ν,stp D.C k.σ (X.chart k.σ k.p)⟫ = ‖X.perp τ k.σ (X.chart k.σ k.p)‖ := stp_height D.C _
  have hb := D.c₀_cl k.T.2.1
  have hsp := foot_mem_plane (X := X) k.h.subset (X.chart k.σ k.p)
  obtain ⟨hax1,hax2⟩ := D.axis_val k.h hb hsp
  have hsub := D.sub_foot k.h (X.chart k.σ k.p)
  refine ⟨{ W := stp D.C k.σ (X.chart k.σ k.p), Y := E.Z.Vt (D.cof k.σ k.h) D.C (X.chart k.σ k.p), yx := k.p,
            w₀ := k.w₀, w := k.w, pos := k.pos, nonneg := k.nonneg, total := k.total, src := k.src', tgt := k.tgt,
            str := k.str.1, adm := k.T.2.2.2.2, contact := k.contact, foot := by rw [hft]; exact k.T.2.1,
            h0 := by rw [hhe]; exact norm_nonneg _, h1 := by rw [hhe]; exact k.T.2.2.2.1, val := ?_, near := ?_ },hhe⟩
  · rw [hft,hhe]
    have hr := E.r₁_pos
    have hn := norm_nonneg (X.perp τ k.σ (X.chart k.σ k.p))
    rcases le_or_gt ‖X.perp τ k.σ (X.chart k.σ k.p)‖ E.r₁ with h1 | h1
    · have := E.near k.σ k.h _ hA k.T.2.2.2.2 h1
      linarith
    · obtain ⟨h2,h3⟩ := E.Vt_eq k.h hb h1.le k.T.2.2.2.1 hA.link.1
      have h4 := D.c_short k.σ (D.coface_notS k.h) _ h2 _ hax1
      rw [hax2,hsub] at h4
      rw [h3]
      have := mul_le_of_le_one_left hn (D.c1 k.σ).le
      linarith
  · rw [hft,hhe]
    have h1 := hCx k.σ _ k.hp _ (simplex_mono k.h.subset (D.off₁ _ hb hsp).1)
    rwa [hsub] at h1

theorem AxKind.rep (k : E.AxKind x R sx) (hcf : ∃ σ : X.K.faces, τ.val ⊂ σ.val) (Cx : ℝ) :
    ∃ r : E.Rep Cx x R sx, ⟪D.C.ν,r.W⟫ = 0 := by
  have hb := D.B₁_cl (D.B₀_B₁ k.foot)
  have hsp : D.C.ft (org X τ) k.J.y ∈ X.axPlane τ := D.C.ft_mem _
  have hpt := k.J.point_eq
  have htot : k.J.weight none+∑ i, k.J.weight (some i) = 1 := by rw [← Fintype.sum_option]; exact k.J.total
  let w : P.state.faceMarks τ ⊕ E.Z.S.V → ℝ := Sum.elim (fun i => k.J.weight (some i)) fun _ => 0
  have hw (G : Type) [AddCommGroup G] [Module ℝ G] (g : P.state.faceMarks τ ⊕ E.Z.S.V → G) :
      ∑ l, w l • g l = ∑ i, k.J.weight (some i) • g (Sum.inl i) := by
    rw [Fintype.sum_sum_type]
    have : ∑ a : E.Z.S.V, w (Sum.inr a) • g (Sum.inr a) = 0 :=
      Finset.sum_eq_zero fun a _ => by
        change (0:ℝ) • _ = 0
        rw [zero_smul]
    rw [this,add_zero]; rfl
  have hwt : k.J.weight none+∑ l, w l = 1 := by
    have h1 := hw ℝ fun _ => 1
    simp only [smul_eq_mul,mul_one] at h1
    rw [h1]; exact htot
  have hbar := k.J.point
  refine ⟨{ W := k.J.y, Y := E.Z.S.U k.J.y, yx := X.axPt τ (D.C.ft (org X τ) k.J.y), w₀ := k.J.weight none,
            w := w, pos := k.pos, nonneg := fun l => by
              rcases l with i | a
              · exact k.J.nonneg _
              · exact le_rfl
            total := hwt, src := ?_, tgt := ?_, str := ?_, adm := fun l => ?_, contact := fun l hl => ?_,
            foot := subset_closure k.foot, h0 := k.height.ge, h1 := by rw [k.height]; exact D.r₀_pos.le,
            val := ?_, near := by rw [k.height,sub_self,norm_zero,mul_zero] },k.height⟩
  · rw [hw]
    refine X.of_chart_sum τ (k.J.nonneg _) (fun i => k.J.nonneg _) htot k.hx (D.off₁ _ hb hsp).1
      (fun i => P.state.faceMarks_mem τ i) ?_
    have h1 := D.ft_sum htot k.J.y D.S.p
    rw [← hpt,k.point,D.ax_ft (chart_mem_plane k.hx)] at h1
    rw [h1,chart_axPt hsp]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [D.p_ax,D.ax_ft (chart_mem_plane (P.state.faceMarks_mem τ i))]
    rfl
  · rw [hw]
    refine Eq.trans ?_ k.val.symm
    unfold fold
    have h1 : D.C.pt (org X τ) (X.chart τ x) 0 = k.J.point := k.point.symm
    rw [h1,E.Z.S.joins k.J]
    simp only [MarkedJoin.image,barycenter,Fintype.sum_option]; rfl
  · rw [hw]
    exact Eq.trans (by rw [hpt]; rfl) (k.point.trans k.hsx.symm)
  · rcases l with i | a
    · exact k.J.admissible i
    · have := E.Z.S.lipU.dist_le_mul k.J.y a.1
      rwa [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm] at this
  · rcases l with i | a
    · exact k.J.contact i hl
    · exact absurd hl (lt_irrefl _)
  · obtain ⟨σ,hσ⟩ := hcf
    have h1 := E.hU k.J.y k.foot k.height
    have h2 := E.far σ hσ
    have h3 := D.c0 σ
    have h4 := E.r₁_pos
    have h5 : D.S.F k.J.y = P.state.extMap τ (D.C.ft (org X τ) k.J.y) := by
      rw [D.hF]; exact P.G_axis D.C k.height
    rw [h5] at h1
    rw [k.height]
    nlinarith

end Step

set_option maxHeartbeats 2000000 in
/-- **Limits of representations.** Along a subsequence they converge to a join of the old
state at one point of the face, and the strip coordinates are written by one point near it. -/
theorem exists_limit {E : ℕ → D.Step} (hr : Tendsto (fun j => (E j).r₁) atTop (𝓝 0))
    (hcf : ∃ σ : X.K.faces, τ.val ⊂ σ.val) {Cx : ℝ} (hC0 : 0 < Cx)
    (hCx : ∀ σ : X.K.faces, ∀ x ∈ simplex σ.val, ∀ y ∈ simplex σ.val, ‖x-y‖ ≤ Cx*‖X.chart σ x-X.chart σ y‖)
    {x : ℕ → X} {R : ℕ → PL.𝔼 N} {sx : ℕ → PL.𝔼 τ.val.card}
    (r : ∀ j, (E j).Rep Cx (x j).val (R j) (sx j)) (hh : Tendsto (fun j => ⟪D.C.ν,(r j).W⟫) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ s₁ : LimitSide P.state τ (x ∘ φ) (R ∘ φ),
      X.chart τ s₁.G.y.val ∈ closure D.B₁ ∧
      ∀ ρ > 0, ∀ᶠ j in atTop, Nonempty (Grp D.S (D.ax (X.chart τ s₁.G.y.val)) ρ (sx (φ j))) := by
  classical
  obtain ⟨σ₀,hσ₀⟩ := hcf
  have hY : Tendsto (fun j => (r j).Y-P.state.extMap τ (D.C.ft (org X τ) (r j).W)) atTop (𝓝 0) := by
    have h1 := (hr.const_mul 3).add hh
    rw [mul_zero,add_zero] at h1
    exact squeeze_zero_norm (fun j => (r j).val) h1
  obtain ⟨φ₁,hφ₁,s₀,hs₀,hs₁,hsp,hft,hW,hYl,hact⟩ := D.limit_point (fun j => (r j).foot) hh hY
    fun j i => (r j).adm (Sum.inl i)
  -- the old marks of positive weight are the same along a subsequence, and all weights converge
  obtain ⟨I,φ₂,hφ₂,hI⟩ := finite_const_subseq fun j =>
    Finset.univ.filter fun i : P.state.faceMarks τ => 0 < (r (φ₁ j)).w (Sum.inl i)
  let om (j : ℕ) : Option (P.state.faceMarks τ) → ℝ := fun i =>
    i.elim ((r j).w₀+∑ a : (E j).Z.S.V, (r j).w (Sum.inr a)) fun i => (r j).w (Sum.inl i)
  have hom0 (j i) : 0 ≤ om j i := by
    cases i with
    | none => exact add_nonneg (r j).pos.le (Finset.sum_nonneg fun a _ => (r j).nonneg _)
    | some i => exact (r j).nonneg _
  have hom (j) : om j none+∑ i, om j (some i) = 1 := by
    have h1 := (r j).total
    rw [Fintype.sum_sum_type] at h1
    change (r j).w₀+∑ a : (E j).Z.S.V, (r j).w (Sum.inr a)+∑ i, (r j).w (Sum.inl i) = 1
    linarith
  have hom1 (j i) : om j i ≤ 1 := by
    rw [← hom j,← Fintype.sum_option (om j)]
    exact Finset.single_le_sum (fun i _ => hom0 j i) (Finset.mem_univ i)
  obtain ⟨o₀,_,φ₃,hφ₃,ho⟩ := (isCompact_univ_pi fun _ : Option (P.state.faceMarks τ) =>
    isCompact_Icc (a := (0:ℝ)) (b := 1)).tendsto_subseq (x := fun j => om (φ₁ (φ₂ j)))
      fun j i _ => ⟨hom0 _ i,hom1 _ i⟩
  let χ := φ₂ ∘ φ₃
  have hχ : StrictMono χ := hφ₂.comp hφ₃
  have hχ' := hχ.tendsto_atTop
  let φ := φ₁ ∘ χ
  have hφ : StrictMono φ := hφ₁.comp hχ
  have hφ' := hφ.tendsto_atTop
  have hImem (j) (i : P.state.faceMarks τ) : i ∈ I ↔ 0 < (r (φ j)).w (Sum.inl i) := by
    rw [← hI (φ₃ j)]; simp [φ,χ]
  obtain ⟨ht₀,_⟩ := D.off₁ s₀ hs₁ hsp
  set t₀ := X.axPt τ s₀ with ht₀def
  have hct : X.chart τ t₀ = s₀ := chart_axPt hsp
  have hcon (i : P.state.faceMarks τ) (hi : i ∈ I) :
      contactDefect X τ (P.state.extMap τ) (P.state.marks i.val) s₀ = 0 := by
    refine hact i ?_
    have h1 : ∃ᶠ j in atTop, ‖(r (φ₁ (χ j))).Y-D.S.q i‖ = ‖(r (φ₁ (χ j))).W-D.S.p i‖ :=
      Frequently.of_forall fun j => (r (φ j)).contact (Sum.inl i) ((hImem j i).mp hi)
    exact hχ'.frequently h1
  have hconr (j) (a : (E j).Z.S.V) (ha : 0 < (r j).w (Sum.inr a)) :
      ‖(r j).Y-(E j).Z.S.U a.1‖ = ‖(r j).W-a.1‖ := (r j).contact (Sum.inr a) ha
  -- bounds for the exterior point and the active new marks
  have hc' : 0 < 1-D.S.c := by linarith [D.S.c_lt]
  let b (j : ℕ) : ℝ := ‖(r j).W-D.ax s₀‖+(4*(E j).r₁+2*⟪D.C.ν,(r j).W⟫)/(1-D.S.c)
  have hb0 : Tendsto (fun j => b (φ j)) atTop (𝓝 0) := by
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp hW).comp hχ'
    have h2 := ((((hr.const_mul 4).add (hh.const_mul 2)).div_const (1-D.S.c))).comp hφ'
    have h3 := h1.add h2
    simp only [mul_zero,add_zero,zero_div] at h3
    exact h3
  have hnew (j) (a : (E j).Z.S.V) (ha : 0 < (r j).w (Sum.inr a)) :
      ‖a.1-(r j).W‖ ≤ (4*(E j).r₁+2*⟪D.C.ν,(r j).W⟫)/(1-D.S.c) := by
    obtain ⟨g1,g2⟩ := D.F_strip (D.c₀_cl (r j).foot) (r j).h0 (r j).h1
    have haΩ : a.1 ∈ D.S.Ω := D.f.sub ((E j).Z.S.V_D a.2)
    have e1 : ‖(r j).Y-(E j).Z.S.U a.1‖ = ‖(r j).W-a.1‖ := hconr j a ha
    have e2 := (E j).hU a.1 ((E j).hV _ a.2) ((E j).new_height a)
    have e3 := D.S.short a.1 haΩ _ g1
    rw [dist_eq_norm,dist_eq_norm] at e3
    have e4 := (r j).val
    have e5 : (E j).e ≤ (E j).r₁ := by
      have h1 := (E j).far σ₀ hσ₀
      have h2 := D.c0 σ₀
      have h3 := (E j).r₁_pos
      nlinarith
    rw [norm_sub_rev] at e1 e4
    rw [norm_sub_rev (r j).W] at e1
    have e6 := norm_sub_le_norm_sub_add_norm_sub ((E j).Z.S.U a.1) (D.S.F a.1) (r j).Y
    have e7 := norm_sub_le_norm_sub_add_norm_sub (D.S.F a.1) (D.S.F (r j).W) (r j).Y
    have e8 := norm_sub_le_norm_sub_add_norm_sub (D.S.F (r j).W)
      (P.state.extMap τ (D.C.ft (org X τ) (r j).W)) (r j).Y
    rw [le_div_iff₀ hc']
    linarith
  have hnewb (j) (a : (E j).Z.S.V) (ha : 0 < (r j).w (Sum.inr a)) : ‖a.1-D.ax s₀‖ ≤ b j := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub a.1 (r j).W (D.ax s₀)
    have h2 := hnew j a ha
    change _ ≤ ‖(r j).W-D.ax s₀‖+_
    linarith
  have hWb (j) : ‖(r j).W-D.ax s₀‖ ≤ b j := by
    refine le_add_of_nonneg_right (div_nonneg ?_ hc'.le)
    have := (E j).r₁_pos; have := (r j).h0; linarith
  have hsum (j) (G : Type) [AddCommGroup G] [Module ℝ G] (g : P.state.faceMarks τ ⊕ (E (φ j)).Z.S.V → G) :
      ∑ l, (r (φ j)).w l • g l = ∑ i : I, (r (φ j)).w (Sum.inl i.val) • g (Sum.inl i.val)+
        ∑ a : (E (φ j)).Z.S.V, (r (φ j)).w (Sum.inr a) • g (Sum.inr a) := by
    rw [Fintype.sum_sum_type]
    congr 1
    refine (sum_restrict_support I (fun i => (r (φ j)).w (Sum.inl i) • g (Sum.inl i)) fun i hi => ?_).symm
    have h1 : (r (φ j)).w (Sum.inl i) = 0 :=
      le_antisymm (not_lt.mp fun h => hi ((hImem j i).mpr h)) ((r (φ j)).nonneg _)
    rw [h1,zero_smul]
  -- grouped points and values
  let m (j : ℕ) : ℝ := (r j).w₀+∑ a : (E j).Z.S.V, (r j).w (Sum.inr a)
  have hm (j) : 0 < m j := add_pos_of_pos_of_nonneg (r j).pos (Finset.sum_nonneg fun a _ => (r j).nonneg _)
  let y (j : ℕ) : PL.𝔼 X.m := (m j)⁻¹ • ((r j).w₀ • (r j).yx+
    ∑ a : (E j).Z.S.V, (r j).w (Sum.inr a) • (E j).pnt (Sum.inr a))
  let Y (j : ℕ) : PL.𝔼 N := (m j)⁻¹ • ((r j).w₀ • (r j).Y+
    ∑ a : (E j).Z.S.V, (r j).w (Sum.inr a) • (E j).Z.S.U a.1)
  let W (j : ℕ) : PL.𝔼 τ.val.card := (m j)⁻¹ • ((r j).w₀ • (r j).W+
    ∑ a : (E j).Z.S.V, (r j).w (Sum.inr a) • a.1)
  have hy : Tendsto (fun j => y (φ j)) atTop (𝓝 t₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun j => Cx*⟪D.C.ν,(r (φ j)).W⟫+Cx*‖D.C.ft (org X τ) (r (φ j)).W-s₀‖+Cx*b (φ j)) atTop (𝓝 0) := by
      have a1 := (hh.comp hφ').const_mul Cx
      have a2 := ((tendsto_iff_norm_sub_tendsto_zero.mp hft).comp hχ').const_mul Cx
      have a3 := (a1.add a2).add (hb0.const_mul Cx)
      simp only [mul_zero,add_zero] at a3
      exact a3
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h1
    have q0 : 0 ≤ Cx*⟪D.C.ν,(r (φ j)).W⟫ := mul_nonneg hC0.le (r (φ j)).h0
    have q1 : 0 ≤ Cx*‖D.C.ft (org X τ) (r (φ j)).W-s₀‖ := by positivity
    have q2 : 0 ≤ Cx*b (φ j) := mul_nonneg hC0.le ((norm_nonneg _).trans (hWb _))
    refine avg_dist (r (φ j)).pos (fun a => (r (φ j)).nonneg _) _ _ _ ?_ fun a ha => ?_
    · have h2 := (r (φ j)).near
      have hsj : D.C.ft (org X τ) (r (φ j)).W ∈ X.axPlane τ := D.C.ft_mem _
      have h3 := hCx τ _ (D.off₁ _ (D.c₀_cl (r (φ j)).foot) hsj).1 _ ht₀
      rw [chart_axPt hsj,hct] at h3
      have h4 := norm_sub_le_norm_sub_add_norm_sub (r (φ j)).yx (X.axPt τ (D.C.ft (org X τ) (r (φ j)).W)) t₀
      linarith
    · have h2 := hCx τ _ ((E (φ j)).new_mem a).1 _ ht₀
      have h3 : X.chart τ ((E (φ j)).pnt (Sum.inr a)) = D.C.ft (org X τ) a.1 := chart_axPt ((E (φ j)).new_plane a)
      have h4 : a.1 = D.ax (D.C.ft (org X τ) a.1) := by
        have := D.C.pt_ft (o := org X τ) a.1
        rw [(E (φ j)).new_height a] at this
        exact this.symm
      have h5 := hnewb _ a ha
      rw [h4,D.ax_dist ((E (φ j)).new_plane a) hsp] at h5
      rw [h3,hct] at h2
      have h6 := mul_le_mul_of_nonneg_left h5 hC0.le
      linarith
  have hYt : Tendsto (fun j => Y (φ j)) atTop (𝓝 (P.state.extMap τ s₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun j => ‖(r (φ j)).Y-P.state.extMap τ s₀‖+
        (4*(E (φ j)).r₁+2*⟪D.C.ν,(r (φ j)).W⟫)/(1-D.S.c)) atTop (𝓝 0) := by
      have a1 := (tendsto_iff_norm_sub_tendsto_zero.mp hYl).comp hχ'
      have a2 := ((((hr.const_mul 4).add (hh.const_mul 2)).div_const (1-D.S.c))).comp hφ'
      have a3 := a1.add a2
      simp only [mul_zero,add_zero,zero_div] at a3
      exact a3
    have hnn (j) : 0 ≤ (4*(E j).r₁+2*⟪D.C.ν,(r j).W⟫)/(1-D.S.c) := by
      refine div_nonneg ?_ hc'.le
      have := (E j).r₁_pos; have := (r j).h0; linarith
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h1
    refine avg_dist (r (φ j)).pos (fun a => (r (φ j)).nonneg _) _ _ _ (le_add_of_nonneg_right (hnn _)) fun a ha => ?_
    have h2 : ‖(r (φ j)).Y-(E (φ j)).Z.S.U a.1‖ = ‖(r (φ j)).W-a.1‖ := hconr (φ j) a ha
    rw [norm_sub_rev,norm_sub_rev (r (φ j)).W] at h2
    have h3 := norm_sub_le_norm_sub_add_norm_sub ((E (φ j)).Z.S.U a.1) (r (φ j)).Y (P.state.extMap τ s₀)
    have h4 := hnew _ a ha
    linarith
  let G : OldActiveConfig P.state τ I := {
    unprocessed := D.notS
    y := ⟨t₀,Step.in_space ht₀⟩
    y_face := ht₀
    y_adm := by change X.chart τ t₀ ∈ _; rw [hct]; exact hs₀
    idx := fun i => i.val.val
    mark_face := fun i => P.state.faceMarks_mem τ i.val
    mark_active := fun i => by change contactDefect _ _ _ _ (X.chart τ t₀) = 0; rw [hct]; exact hcon _ i.property }
  have hval (j) : JoinSide.Valid (m (φ j)) fun i : I => (r (φ j)).w (Sum.inl i.val) := by
    refine ⟨(hm _).le,fun i => (r (φ j)).nonneg _,?_⟩
    have h1 := hsum j ℝ fun _ => 1
    simp only [smul_eq_mul,mul_one] at h1
    have h2 := (r (φ j)).total
    rw [h1] at h2
    change (r (φ j)).w₀+_+_ = 1
    linarith
  let s₁ : LimitSide P.state τ (x ∘ φ) (R ∘ φ) := {
    I := I
    fintype := inferInstance
    G := G
    y := fun j => y (φ j)
    Y := fun j => Y (φ j)
    ρ := fun j => m (φ j)
    a := fun j i => (r (φ j)).w (Sum.inl i.val)
    r := o₀ none
    a₀ := fun i => o₀ (some i.val)
    hy := hy
    hY := by
      change Tendsto _ _ (𝓝 (P.state.extMap τ (X.chart τ t₀)))
      rw [hct]; exact hYt
    hρ := (tendsto_pi_nhds.mp ho) none
    ha := fun i => (tendsto_pi_nhds.mp ho) (some i.val)
    pos := fun j => hm _
    valid := hval
    src := fun j => by
      have h1 := (r (φ j)).src
      rw [hsum j _ fun l => (E (φ j)).pnt ((E (φ j)).ixs l)] at h1
      change m (φ j) • ((m (φ j))⁻¹ • _)+∑ i : I, _ • (P.state.marks i.val.val).p = (x (φ j)).val
      rw [smul_inv_smul₀ (hm _).ne',add_assoc]
      refine Eq.trans ?_ h1
      congr 1
      exact add_comm _ _
    tgt := fun j => by
      have h1 := (r (φ j)).tgt
      rw [hsum j _ (E (φ j)).Z.S.vals] at h1
      change m (φ j) • ((m (φ j))⁻¹ • _)+∑ i : I, _ • (P.state.marks i.val.val).q = R (φ j)
      have h2 : ∑ i : I, (r (φ j)).w (Sum.inl i.val) • (E (φ j)).Z.S.vals (Sum.inl i.val) =
          ∑ i : I, (r (φ j)).w (Sum.inl i.val) • (P.state.marks i.val.val).q :=
        Finset.sum_congr rfl fun i _ => by
          change (r (φ j)).w (Sum.inl i.val) • D.S.q i.val = _
          rw [D.q_eq]
      rw [h2] at h1
      rw [smul_inv_smul₀ (hm _).ne',add_assoc]
      refine Eq.trans ?_ h1
      congr 1
      exact add_comm _ _ }
  refine ⟨φ,hφ,s₁,?_,fun ρ hρ => ?_⟩
  · change X.chart τ t₀ ∈ _; rw [hct]; exact hs₁
  · filter_upwards [hb0.eventually_lt_const hρ] with j hj
    change Nonempty (Grp D.S (D.ax (X.chart τ t₀)) ρ (sx (φ j)))
    rw [hct]
    refine ⟨{ m := m (φ j), w := fun i => (r (φ j)).w (Sum.inl i), y := W (φ j), pos := hm _,
              nonneg := fun i => (r (φ j)).nonneg _, total := hom (φ j), act := fun i hi => ?_, near := ?_, eq := ?_ }⟩
    · have h1 := contactDefect_zero_iff.mp (hcon i ((hImem j i).mpr hi))
      rw [D.F_ax hsp,D.q_eq,D.p_ax,D.ax_dist hsp (chart_mem_plane (P.state.faceMarks_mem τ i))]
      exact h1
    · exact (avg_dist (r (φ j)).pos (fun a => (r (φ j)).nonneg _) _ _ _ (hWb _) fun a ha => hnewb _ a ha).trans hj.le
    · have h1 := (r (φ j)).str
      rw [Fintype.sum_sum_type] at h1
      change m (φ j) • ((m (φ j))⁻¹ • _)+_ = _
      rw [smul_inv_smul₀ (hm _).ne',add_assoc]
      refine Eq.trans ?_ h1
      congr 1
      exact add_comm _ _

end Tube
end PL
