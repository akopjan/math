module

public import TubeUnique

@[expose] public section

/-! Every point of the polyhedron has, for the new map, either a join of the old state, or a
join near the prepared face (§12). -/

noncomputable section
open Set Metric Topology Filter Geometry
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL

theorem sum_mem_pos {V κ : Type*} [AddCommGroup V] [Module ℝ V] [Fintype κ] {C : Set V} (hC : Convex ℝ C)
    {w : κ → ℝ} {p : κ → V} (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (hp : ∀ i, 0 < w i → p i ∈ C) :
    ∑ i, w i • p i ∈ C := by
  classical
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => 0 < w i), w i • p i = ∑ i, w i • p i :=
    Finset.sum_filter_of_ne fun i _ hi => lt_of_le_of_ne (h0 i) fun h => hi (by rw [← h,zero_smul])
  have h3 : ∑ i ∈ Finset.univ.filter (fun i => 0 < w i), w i = 1 := by
    rw [← h1]; exact Finset.sum_filter_of_ne fun i _ hi => lt_of_le_of_ne (h0 i) (Ne.symm hi)
  rw [← h2]
  exact hC.sum_mem (fun i _ => h0 i) h3 fun i hi => hp i (Finset.mem_filter.mp hi).2

variable {n N : ℕ} {X : Polyhedron n}

/-- The values of a limiting side converge to the value of the old map. -/
theorem LimitSide.value {axis : Option (Finset (PL.𝔼 X.m))} {st : SkeletonState X N axis} {σ : X.K.faces}
    {x : ℕ → X} {R : ℕ → PL.𝔼 N} (s : LimitSide st σ x R) {z : X} (hx : Tendsto x atTop (𝓝 z)) :
    Tendsto R atTop (𝓝 (st.P z)) := by
  have hv : JoinSide.Valid s.r s.a₀ := by
    refine ⟨ge_of_tendsto' s.hρ fun j => (s.pos j).le,fun i => ge_of_tendsto' (s.ha i) fun j => (s.valid j).2.1 i,?_⟩
    have h1 := s.hρ.add (tendsto_finsetSum Finset.univ fun i _ => s.ha i)
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun j => (s.valid j).2.2.symm)
  have h2 : Tendsto (fun j => (x j).val) atTop (𝓝 (s.G.point s.r s.a₀)) := by
    have h1 := (s.hρ.smul s.hy).add
      (tendsto_finsetSum Finset.univ fun i _ => (s.ha i).smul_const (s.G.p i))
    exact h1.congr s.src
  have h3 : z = s.G.pointX s.r s.a₀ hv :=
    Subtype.ext (tendsto_nhds_unique ((continuous_subtype_val.tendsto z).comp hx) h2)
  rw [h3,s.G.image_point]
  have h4 := (s.hρ.smul s.hY).add
    (tendsto_finsetSum Finset.univ fun i _ => (s.ha i).smul_const (s.G.q i))
  exact h4.congr s.tgt

open StripSetup ConicalFaceState
variable {τ : X.K.faces} {st₀ : SkeletonState X N} {ζ tol : ℝ} {amp : ℝ → ℝ}

namespace Tube
variable {P : ConicalFaceState X st₀ τ.val τ.property ζ amp tol} {lam T : ℝ} {s : ℕ} {D : Tube P lam T s}

namespace Step
variable (E : D.Step)

theorem e_le {σ : X.K.faces} (h : τ.val ⊂ σ.val) : E.e ≤ E.r₁ := by
  have h1 := E.far σ h
  have h2 := D.c0 σ
  have h3 := E.r₁_pos
  nlinarith

theorem ixs_surj {j : E.Ix} (hj : E.pnt j ∈ simplex τ.val) : ∃ l, E.ixs l = j := by
  rcases j with k | a
  · exact ⟨Sum.inl ⟨k,mem_faceMarks hj⟩,rfl⟩
  · exact ⟨Sum.inr a,rfl⟩

/-- The point is on a join of the old state which lies above the new layer. -/
structure OldKind (x : PL.𝔼 X.m) (R : PL.𝔼 N) where
  σ : X.K.faces
  hσ : σ.val ∉ P.state.S
  hne : σ.val ≠ τ.val
  hx : x ∈ simplex σ.val
  J : MarkedJoin (fun i : P.state.faceMarks σ => X.chart σ (P.state.marks i.val).p)
    (fun i : P.state.faceMarks σ => (P.state.marks i.val).q) (P.state.extMap σ)
  adm : J.y ∈ P.state.extAdm σ
  out : τ.val ⊂ σ.val → E.r₁ ≤ ‖X.perp τ σ J.y‖
  pos : 0 < J.weight none
  point : J.point = X.chart σ x
  image : J.image = R

variable {E}
variable {x : PL.𝔼 X.m} {R : PL.𝔼 N}

/-- On such joins the new value is the old one. -/
theorem OldKind.val (k : E.OldKind x R) (h : x ∈ X.K.space) : R = P.state.P ⟨x,h⟩ := by
  obtain ⟨K,hK,hKx,hKP⟩ := P.state.old_join_repr_closed k.σ k.hσ ⟨x,h⟩ k.hx
  obtain ⟨c,hc0,hc1,hs⟩ := P.state.extMap_strict_short k.σ k.hσ
  have h1 := hs _ (P.state.extAdm_sub _ k.hσ k.adm) _ (P.state.extAdm_sub _ k.hσ hK)
  rw [dist_eq_norm,dist_eq_norm] at h1
  have h2 := markedJoin_uniform_comparison k.J K (k.point.trans hKx.symm) (P.state.face_marks_short k.σ)
    c 0 hc0 hc1 le_rfl h1 (by rw [sub_self,norm_zero])
  rw [zero_div,k.image,hKP] at h2
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)

/-- An old join near the face is a join of the tube. -/
theorem OldKind.toTube (k : E.OldKind x R) (h : τ.val ⊂ k.σ.val) (h2 : ‖X.perp τ k.σ k.J.y‖ ≤ D.r₀) :
    ∃ (sx : PL.𝔼 τ.val.card) (k' : E.TubeKind x R sx),
      ‖X.perp τ k'.σ (X.chart k'.σ k'.p)‖ = ‖X.perp τ k.σ k.J.y‖ := by
  classical
  have hT := E.old_T h k.adm (k.out h) h2
  obtain ⟨p,hp,hpy⟩ := hT.1
  have hb1 := D.c₀_cl hT.2.1
  have hA := E.T_at h hT
  have hV := (E.Vt_eq h hb1 (k.out h) h2 hA.link.1).2
  have hact (i : P.state.faceMarks k.σ) (hi : 0 < k.J.weight (some i)) :
      (P.state.marks i.val).p ∈ simplex τ.val := by
    by_contra hn
    exact (old_off h hT.1 hb1 h2 i.val (P.state.faceMarks_mem _ i) hn).ne (k.J.contact i hi)
  let φ : P.state.faceMarks τ → P.state.faceMarks k.σ := fun i =>
    ⟨i.val,mem_faceMarks (simplex_mono h.subset (P.state.faceMarks_mem τ i))⟩
  have hφ : Function.Injective φ := fun a b e => Subtype.ext (congrArg (fun z => z.val) e)
  let w : P.state.faceMarks τ ⊕ E.Z.S.V → ℝ := Sum.elim (fun i => k.J.weight (some (φ i))) fun _ => 0
  have hw (G : Type) [AddCommGroup G] [Module ℝ G] (g : P.state.faceMarks τ ⊕ E.Z.S.V → G)
      (g' : P.state.faceMarks k.σ → G) (hg : ∀ i, g (Sum.inl i) = g' (φ i)) :
      ∑ l, w l • g l = ∑ i, k.J.weight (some i) • g' i := by
    rw [Fintype.sum_sum_type]
    have h0 : ∑ a : E.Z.S.V, w (Sum.inr a) • g (Sum.inr a) = 0 :=
      Finset.sum_eq_zero fun a _ => by
        change (0:ℝ) • _ = 0
        rw [zero_smul]
    rw [h0,add_zero]
    refine Fintype.sum_of_injective φ hφ _ _ (fun i hi => ?_) fun i => ?_
    · have h3 : ¬0 < k.J.weight (some i) := fun hp => hi ⟨⟨i.val,mem_faceMarks (hact i hp)⟩,rfl⟩
      rw [le_antisymm (not_lt.mp h3) (k.J.nonneg _),zero_smul]
    · rw [hg]; rfl
  refine ⟨stp D.C k.σ (X.chart k.σ x),{
    σ := k.σ, h := h, p := p, hp := hp, T := by rw [hpy]; exact hT, w₀ := k.J.weight none, w := w,
    hx := k.hx, pos := k.pos
    nonneg := fun l => by
      rcases l with i | a
      · exact k.J.nonneg _
      · exact le_rfl
    total := ?_, src := ?_, tgt := ?_, contact := fun l hl => ?_, hsx := rfl },congrArg (fun z => ‖X.perp τ k.σ z‖) hpy⟩
  · have h1 := hw ℝ (fun _ => 1) (fun _ => 1) fun _ => rfl
    simp only [smul_eq_mul,mul_one] at h1
    rw [h1,← Fintype.sum_option]; exact k.J.total
  · rw [hw _ (fun l => X.chart k.σ (E.pnt (E.ixs l))) (fun i => X.chart k.σ (P.state.marks i.val).p)
      fun _ => rfl,hpy,← k.point,MarkedJoin.point_eq]
  · rw [hpy,hV,hw _ E.Z.S.vals (fun i => (P.state.marks i.val).q) fun i => D.q_eq i]
    exact k.J.image_eq.symm.trans k.image
  · rcases l with i | a
    · have h3 := k.J.contact (φ i) hl
      rw [hpy,hV]
      change ‖P.state.extMap k.σ k.J.y-D.S.q i‖ = ‖stp D.C k.σ k.J.y-D.S.p i‖
      rw [D.q_eq,D.p_ax]
      exact h3.trans (stp_mark_dist D.C h.subset hA.pos (P.state.faceMarks_mem τ i))
    · exact absurd hl (lt_irrefl _)

set_option maxHeartbeats 1000000 in
/-- The joins of the new system are of the two kinds. -/
theorem classify {σ : X.K.faces} (hσ : σ.val ∉ E.S') (hx : x ∈ simplex σ.val) (J : E.sys.Jn σ)
    (hJx : J.point = X.chart σ x) (hJy : J.y ∈ E.Adm σ) (hw : 0 < J.weight none) (hR : J.image = R) :
    Nonempty (E.OldKind x R) ∨ ∃ (sx : PL.𝔼 τ.val.card) (k : E.TubeKind x R sx),
      ‖X.perp τ k.σ (X.chart k.σ k.p)‖ ≤ E.r₁ := by
  classical
  obtain ⟨hne,hσ'⟩ := E.ne_of hσ
  have hsum {κ : Type} [Fintype κ] (φ : κ → E.sys.Fm σ) (hφ : Function.Injective φ)
      (h0 : ∀ i, 0 < J.weight (some i) → i ∈ range φ) (G : Type) [AddCommGroup G] [Module ℝ G]
      (g : E.sys.Fm σ → G) :
      ∑ l, J.weight (some (φ l)) • g (φ l) = ∑ i, J.weight (some i) • g i :=
    Fintype.sum_of_injective φ hφ _ _ (fun i hi => by
      rw [le_antisymm (not_lt.mp fun h => hi (h0 i h)) (J.nonneg _),zero_smul]) fun l => rfl
  have hcon (i : E.sys.Fm σ) (hi : 0 < J.weight (some i)) :
      ‖E.V σ J.y-E.val (E.enum i.val)‖ = ‖J.y-X.chart σ (E.pnt (E.enum i.val))‖ := by
    rw [← E.g_pnt]; exact J.contact i hi
  have hpt : X.chart σ x = J.weight none • J.y+∑ i, J.weight (some i) • X.chart σ (E.pnt (E.enum i.val)) := by
    rw [← hJx,MarkedJoin.point_eq]; rfl
  have him : R = J.weight none • E.V σ J.y+∑ i, J.weight (some i) • E.val (E.enum i.val) := by
    rw [← hR,MarkedJoin.image_eq]
    change J.weight none • E.V σ J.y+∑ i, J.weight (some i) • E.g (E.pnt (E.enum i.val)) = _
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [E.g_pnt]
  have hone {κ : Type} [Fintype κ] (φ : κ → E.sys.Fm σ) (hφ : Function.Injective φ)
      (h0 : ∀ i, 0 < J.weight (some i) → i ∈ range φ) : J.weight none+∑ l, J.weight (some (φ l)) = 1 := by
    have h5 := hsum φ hφ h0 ℝ fun _ => 1
    simp only [smul_eq_mul,mul_one] at h5
    rw [h5,← Fintype.sum_option]; exact J.total
  -- joins of the old state
  have hold (h1 : J.y ∈ P.state.extAdm σ) (h2 : E.V σ J.y = P.state.extMap σ J.y)
      (h3 : τ.val ⊂ σ.val → E.r₁ ≤ ‖X.perp τ σ J.y‖)
      (h4 : ∀ a, E.pnt (Sum.inr a) ∈ simplex σ.val →
        ‖E.V σ J.y-E.val (Sum.inr a)‖ < ‖J.y-X.chart σ (E.pnt (Sum.inr a))‖) :
      Nonempty (E.OldKind x R) := by
    have hex (i : P.state.faceMarks σ) : ∃ j : E.sys.Fm σ, E.enum j.val = Sum.inl i.val :=
      ⟨⟨E.enum.symm (Sum.inl i.val),by
        change E.pnt (E.enum (E.enum.symm (Sum.inl i.val))) ∈ simplex σ.val
        rw [Equiv.apply_symm_apply]; exact P.state.faceMarks_mem σ i⟩,E.enum.apply_symm_apply _⟩
    choose φ hφe using hex
    have hφ : Function.Injective φ := fun a b h => by
      have h5 := (hφe a).symm.trans ((congrArg (fun z : E.sys.Fm σ => E.enum z.val) h).trans (hφe b))
      exact Subtype.ext (Sum.inl.inj h5)
    have h0 (i : E.sys.Fm σ) (hi : 0 < J.weight (some i)) : i ∈ range φ := by
      obtain ⟨m,hm,hm1,_⟩ := E.old_active h2 h4 (E.enum i.val) i.property (hcon i hi)
      exact ⟨⟨m,mem_faceMarks hm1⟩,Subtype.ext (E.enum.injective ((hφe _).trans hm.symm))⟩
    have hadm := ((adm_iff hσ').mp h1).2.2
    let K : MarkedJoin (fun i : P.state.faceMarks σ => X.chart σ (P.state.marks i.val).p)
        (fun i : P.state.faceMarks σ => (P.state.marks i.val).q) (P.state.extMap σ) :=
      { y := J.y
        weight := fun i => i.elim (J.weight none) fun i => J.weight (some (φ i))
        nonneg := fun i => by cases i with
          | none => exact J.nonneg _
          | some i => exact J.nonneg _
        total := by rw [Fintype.sum_option]; exact hone φ hφ h0
        admissible := fun i => hadm i.val (P.state.faceMarks_mem σ i)
        contact := fun i hi => by
          have h5 := hcon (φ i) hi
          rw [hφe,h2] at h5
          exact h5
        rigid := fun i j hi hj => by
          have h5 := J.rigid (φ i) (φ j) hi hj
          change ‖X.chart σ (E.pnt (E.enum (φ i).val))-X.chart σ (E.pnt (E.enum (φ j).val))‖ =
            ‖E.g (E.pnt (E.enum (φ i).val))-E.g (E.pnt (E.enum (φ j).val))‖ at h5
          rw [E.g_pnt,E.g_pnt,hφe,hφe] at h5
          exact h5 }
    refine ⟨{ σ := σ, hσ := hσ', hne := hne, hx := hx, J := K, adm := h1, out := h3, pos := hw,
              point := ?_, image := ?_ }⟩
    · rw [MarkedJoin.point_eq,hpt,← hsum φ hφ h0 _ fun i => X.chart σ (E.pnt (E.enum i.val))]
      change J.weight none • J.y+∑ i, J.weight (some (φ i)) • X.chart σ (P.state.marks i.val).p = _
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [hφe]; rfl
    · rw [MarkedJoin.image_eq,him,← hsum φ hφ h0 _ fun i => E.val (E.enum i.val),h2]
      change J.weight none • P.state.extMap σ J.y+∑ i, J.weight (some (φ i)) • (P.state.marks i.val).q = _
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [hφe]; rfl
  rcases E.kinds hσ' hne hJy with ⟨h1,h2,h3,h4⟩ | ⟨h,h1,_,_⟩
  · exact Or.inl (hold h1 h2.self_of_nhds (fun h => E.r₁_lt.le.trans (h3 h)) h4)
  rcases le_or_gt E.r₁ ‖X.perp τ σ J.y‖ with h4 | h4
  · have h5 := E.T_old h h1 h4
    have h6 := E.Vt_eq h (D.c₀_cl h1.2.1) h4 h1.2.2.2.1 (E.T_at h h1).link.1
    have h7 := (E.T_val h h1).trans h6.2
    exact Or.inl (hold h5 h7 (fun _ => h4) fun a _ => by rw [h7]; exact E.new_strict h h6.1 h4 a)
  right
  obtain ⟨p,hp,hpy⟩ := h1.1
  have hA := E.T_at h h1
  have hex (l : P.state.faceMarks τ ⊕ E.Z.S.V) : ∃ j : E.sys.Fm σ, E.enum j.val = E.ixs l :=
    ⟨⟨E.enum.symm (E.ixs l),by
      change E.pnt (E.enum (E.enum.symm (E.ixs l))) ∈ simplex σ.val
      rw [Equiv.apply_symm_apply]; exact simplex_mono h.subset (ixs_face l)⟩,E.enum.apply_symm_apply _⟩
  choose φ hφe using hex
  have hφ : Function.Injective φ := fun a b h => by
    have h5 := (hφe a).symm.trans ((congrArg (fun z : E.sys.Fm σ => E.enum z.val) h).trans (hφe b))
    exact E.ixs_inj h5
  have h0 (i : E.sys.Fm σ) (hi : 0 < J.weight (some i)) : i ∈ range φ := by
    obtain ⟨l,hl⟩ := E.ixs_surj (E.T_active h h1 (E.enum i.val) i.property (hcon i hi))
    exact ⟨l,Subtype.ext (E.enum.injective ((hφe l).trans hl))⟩
  refine ⟨stp D.C σ (X.chart σ x),{
    σ := σ, h := h, p := p, hp := hp, T := by rw [hpy]; exact h1, w₀ := J.weight none
    w := fun l => J.weight (some (φ l)), hx := hx, pos := hw, nonneg := fun l => J.nonneg _
    total := hone φ hφ h0, src := ?_, tgt := ?_, contact := fun l hl => ?_, hsx := rfl },
    (congrArg (fun z => ‖X.perp τ σ z‖) hpy).le.trans h4.le⟩
  · rw [hpt,hpy,← hsum φ hφ h0 _ fun i => X.chart σ (E.pnt (E.enum i.val))]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [hφe]
  · rw [him,hpy,← hsum φ hφ h0 _ fun i => E.val (E.enum i.val),E.T_val h h1]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [hφe,(E.ixs_spec l).2.2]
  · obtain ⟨a1,a2,a3⟩ := E.ixs_spec l
    have h5 := hcon (φ l) hl
    rw [hφe,E.T_val h h1,stp_mark_dist D.C h.subset hA.pos a1,← a3] at h5
    rw [hpy,a2]
    exact h5

/-- The kinds of points for the map `P'`. -/
def KindAt (E : D.Step) (P' : X → PL.𝔼 N) (x : X) : Prop :=
  (P' x = P.state.P x ∧ ∃ χ ∈ P.state.S, x.val ∈ simplex χ) ∨ Nonempty (E.OldKind x.val (P' x)) ∨
    ∃ (sx : PL.𝔼 τ.val.card) (k : E.Kd x.val (P' x) sx), hgt k ≤ E.r₁

/-- The face is covered by joins of positive exterior mass. -/
def AxPos (E : D.Step) : Prop := ∀ x ∈ simplex τ.val, (∀ χ ∈ P.state.S, x ∉ simplex χ) →
  ∃ J : MarkedJoin D.S.p D.S.q E.Z.S.U, D.C.ft (org X τ) J.y ∈ D.B₀ ∧ ⟪D.C.ν,J.y⟫ = 0 ∧
    J.point = D.ax (X.chart τ x) ∧ 0 < J.weight none

theorem kindAt_of (E : D.Step) (hax : E.AxPos) {P' : X → PL.𝔼 N}
    (hA : ∀ x : X, (∃ χ ∈ E.S', x.val ∈ simplex χ) → P' x = E.g x.val)
    (hB : ∀ σ : X.K.faces, σ.val ∉ E.S' → ∀ x : X, x.val ∈ simplex σ.val →
      (∀ χ ∈ E.S', x.val ∉ simplex χ) →
      ∃ J : E.sys.Jn σ, J.point = X.chart σ x.val ∧ J.y ∈ E.Adm σ ∧ 0 < J.weight none ∧ J.image = P' x) (x : X) :
    E.KindAt P' x := by
  by_cases hS : ∃ χ ∈ P.state.S, x.val ∈ simplex χ
  · obtain ⟨χ,hχ,hx⟩ := hS
    exact Or.inl ⟨(hA x ⟨χ,Finset.mem_insert_of_mem hχ,hx⟩).trans (E.g_old hχ hx),χ,hχ,hx⟩
  have hS : ∀ χ ∈ P.state.S, x.val ∉ simplex χ := fun χ hχ hx => hS ⟨χ,hχ,hx⟩
  by_cases hτ : x.val ∈ simplex τ.val
  · obtain ⟨J,h1,h2,h3,h4⟩ := hax x.val hτ hS
    refine Or.inr (Or.inr ⟨D.ax (X.chart τ x.val),Sum.inr ⟨hτ,J,h1,h2,h3,h4,?_,rfl⟩,E.r₁_pos.le⟩)
    exact (hA x ⟨τ.val,Finset.mem_insert_self _ _,hτ⟩).trans (E.g_face hτ)
  have hS' : ∀ χ ∈ E.S', x.val ∉ simplex χ := fun χ hχ hx => by
    rcases Finset.mem_insert.mp hχ with h | h
    · exact hτ (h ▸ hx)
    · exact hS χ h hx
  obtain ⟨σ,hσ,hx⟩ := mem_iUnion₂.mp x.property
  have hσ' : σ ∉ E.S' := fun h => hS' σ h hx
  obtain ⟨J,h1,h2,h3,h4⟩ := hB ⟨σ,hσ⟩ hσ' x hx hS'
  rcases E.classify (σ := ⟨σ,hσ⟩) hσ' hx J h1 h2 h3 h4 with h | ⟨sx,k,h⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨sx,Sum.inl k,h⟩)

end Step

set_option maxHeartbeats 1000000 in
/-- Late steps have positive exterior masses on the face. -/
theorem ax_eventually {E : ℕ → D.Step} (hr : Tendsto (fun j => (E j).r₁) atTop (𝓝 0))
    (hcf : ∃ σ : X.K.faces, τ.val ⊂ σ.val) : ∀ᶠ j in atTop, (E j).AxPos := by
  classical
  by_contra hn
  rw [not_eventually] at hn
  obtain ⟨φ,hφ,h⟩ := extraction_of_frequently_atTop hn
  have h' (j) : ∃ x ∈ simplex τ.val, (∀ χ ∈ P.state.S, x ∉ simplex χ) ∧
      ∃ J : MarkedJoin D.S.p D.S.q (E (φ j)).Z.S.U, D.C.ft (org X τ) J.y ∈ D.B₀ ∧ ⟪D.C.ν,J.y⟫ = 0 ∧
        J.point = D.ax (X.chart τ x) ∧ J.weight none = 0 := by
    have h1 := h j
    unfold Step.AxPos at h1
    push_neg at h1
    obtain ⟨x,hx,hxS,h2⟩ := h1
    obtain ⟨J,a1,a2,a3⟩ := (E (φ j)).cov_ax x hx
    exact ⟨x,hx,hxS,J,a1,a2,a3,le_antisymm (h2 J a1 a2 a3) (J.nonneg _)⟩
  choose x hx hxS J hf hh hp hw using h'
  obtain ⟨I,ψ,hψ,hI⟩ := finite_const_subseq fun j =>
    Finset.univ.filter fun i : P.state.faceMarks τ => 0 < (J j).weight (some i)
  have hImem (j) (i : P.state.faceMarks τ) : i ∈ I ↔ 0 < (J (ψ j)).weight (some i) := by
    rw [← hI j]; simp
  obtain ⟨σ₀,hσ₀⟩ := hcf
  have hY : Tendsto (fun j => (E (φ (ψ j))).Z.S.U (J (ψ j)).y-
      P.state.extMap τ (D.C.ft (org X τ) (J (ψ j)).y)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ?_) (hr.comp (hφ.comp hψ).tendsto_atTop)
    have h1 := (E (φ (ψ j))).hU _ (hf (ψ j)) (hh (ψ j))
    have h2 : D.S.F (J (ψ j)).y = P.state.extMap τ (D.C.ft (org X τ) (J (ψ j)).y) := by
      rw [D.hF]; exact P.G_axis D.C (hh _)
    rw [h2] at h1
    exact h1.trans ((E (φ (ψ j))).e_le hσ₀)
  have hhl : Tendsto (fun j => ⟪D.C.ν,(J (ψ j)).y⟫) atTop (𝓝 0) := by
    simp only [hh]; exact tendsto_const_nhds
  obtain ⟨χ,hχ,s₀,hs₀,_,hsp,_,_,_,hact⟩ := D.limit_point (fun j => subset_closure (hf (ψ j))) hhl hY
    fun j i => (J (ψ j)).admissible i
  have hcon (i : P.state.faceMarks τ) (hi : i ∈ I) :
      contactDefect X τ (P.state.extMap τ) (P.state.marks i.val) s₀ = 0 :=
    hact i (Frequently.of_forall fun j => (J (ψ (χ j))).contact i ((hImem _ i).mp hi))
  have htot (j) : ∑ i, (J j).weight (some i) = 1 := by
    have h1 := (J j).total
    rw [Fintype.sum_option,hw,zero_add] at h1
    exact h1
  have hne : I.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty] at hn
    have h0 : ∑ i, (J (ψ 0)).weight (some i) = 0 := Finset.sum_eq_zero fun i _ =>
      le_antisymm (not_lt.mp fun h => by
        have h1 := (hImem 0 i).mpr h
        rw [hn] at h1
        exact Finset.notMem_empty _ h1) ((J _).nonneg _)
    rw [htot] at h0
    exact one_ne_zero h0
  obtain ⟨i₀,hi₀⟩ := hne
  obtain ⟨χ₀,hχ₀,_,h1,_⟩ := P.state.active_in_processed_face τ D.notS s₀ hs₀
    ⟨i₀.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,P.state.faceMarks_mem τ i₀,hcon i₀ hi₀⟩⟩
  apply hxS (ψ 0) χ₀ hχ₀
  have h3 : ∑ i, (J (ψ 0)).weight (some i) • (P.state.marks i.val).p = x (ψ 0) := by
    have h5 := (J (ψ 0)).point_eq
    rw [hw,hp,zero_smul,zero_add] at h5
    have h6 := D.ft_sum (m := 0) (w := fun i => (J (ψ 0)).weight (some i))
      (by rw [zero_add]; exact htot _) 0 D.S.p
    simp only [zero_smul,zero_add] at h6
    rw [← h5,D.ax_ft (chart_mem_plane (hx _))] at h6
    have h4 := X.of_chart_sum τ (m := 0) le_rfl (fun i => (J (ψ 0)).nonneg (some i))
      (by rw [zero_add]; exact htot _) (hx (ψ 0)) (hx (ψ 0)) (fun i => P.state.faceMarks_mem τ i) (by
        rw [h6,zero_smul,zero_add]
        exact Finset.sum_congr rfl fun i _ => by
          rw [D.p_ax,D.ax_ft (chart_mem_plane (P.state.faceMarks_mem τ i))])
    rwa [zero_smul,zero_add] at h4
  rw [← h3]
  exact sum_mem_pos (convex_convexHull ℝ _) (fun i => (J _).nonneg _) (htot _) fun i hi =>
    h1 i.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _,P.state.faceMarks_mem τ i,hcon i ((hImem 0 i).mpr hi)⟩)

end Tube
end PL
