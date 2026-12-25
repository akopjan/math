module

public import TubeExt

@[expose] public section

/-! Values on the prepared face, the contact structure of the new exterior maps, and the
coverage of all remaining faces by joins. -/

noncomputable section
open Set Metric Topology Filter Geometry
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL

/-- A value which is short at the support of a join is short at the point of the join. -/
theorem defect_point {E F κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype κ] [Nonempty κ] {a : κ → ℝ} {p : κ → E}
    {q : κ → F} (ha : ∑ i, a i = 1) (h0 : ∀ i, 0 ≤ a i)
    (hr : ∀ i j, 0 < a i → 0 < a j → ‖p i-p j‖ = ‖q i-q j‖) {z : E} {v : F}
    (hs : ∀ i, 0 < a i → ‖q i-v‖ ≤ ‖p i-z‖) : ‖∑ i, a i • q i-v‖ ≤ ‖∑ i, a i • p i-z‖ := by
  classical
  have h := supported_join_defect a (fun _ : Unit => (1:ℝ)) p (fun _ => z) q (fun _ => v) ha (by simp) h0
    (by simp) hr (by intro i j _ _; simp) (fun i _ hi _ => hs i hi)
  have h1 : ∃ i, 0 ≤ a i*(1:ℝ)*(‖p i-z‖^2-‖q i-v‖^2) := by
    obtain ⟨i⟩ := (inferInstance : Nonempty κ)
    refine ⟨i,?_⟩
    rcases (h0 i).eq_or_lt with h1 | h1
    · rw [← h1]; simp
    · exact mul_nonneg (by linarith) (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hs i h1) 2))
  obtain ⟨i,h2⟩ := h1
  have h3 := h2.trans (h i ())
  simp only [barycenter,Finset.univ_unique,Finset.sum_singleton,one_smul] at h3
  exact le_of_sq_le_sq (sub_nonneg.mp h3) (norm_nonneg _)

/-- A join from weights on an auxiliary list. -/
theorem exists_join {E F κ κ₀ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype κ] [Fintype κ₀] (Q : κ → Prop)
    [Fintype {i // Q i}] (p : κ → E) (q : κ → F) (U : E → F) (y : E) {φ : κ₀ → κ}
    (hφ : Function.Injective φ) {ρ : ℝ} {w : κ₀ → ℝ} (h0 : 0 < ρ) (hw : ∀ i, 0 ≤ w i) (hsum : ρ+∑ i, w i = 1)
    (hQ : ∀ i, 0 < w i → Q (φ i) ∧ ‖U y-q (φ i)‖ = ‖y-p (φ i)‖)
    (hadm : ∀ i, Q i → ‖U y-q i‖ ≤ ‖y-p i‖)
    (hr : ∀ i j, Q i → Q j → ‖U y-q i‖ = ‖y-p i‖ → ‖U y-q j‖ = ‖y-p j‖ → ‖p i-p j‖ = ‖q i-q j‖) :
    ∃ J : MarkedJoin (fun i : {i // Q i} => p i.val) (fun i : {i // Q i} => q i.val) U,
      J.y = y ∧ 0 < J.weight none ∧ J.point = ρ • y+∑ i, w i • p (φ i) ∧
        J.image = ρ • U y+∑ i, w i • q (φ i) := by
  classical
  let W : κ → ℝ := Function.extend φ w 0
  have hWφ (i) : W (φ i) = w i := hφ.extend_apply _ _ _
  have hWo (i) (hi : i ∉ Set.range φ) : W i = 0 := Function.extend_apply' _ _ _ (by simpa using hi)
  have hW0 (i) : 0 ≤ W i := by
    by_cases h : i ∈ Set.range φ
    · obtain ⟨a,rfl⟩ := h; rw [hWφ]; exact hw a
    · rw [hWo i h]
  have hWp (i) (h : 0 < W i) : Q i ∧ ‖U y-q i‖ = ‖y-p i‖ := by
    by_cases h' : i ∈ Set.range φ
    · obtain ⟨a,rfl⟩ := h'; rw [hWφ] at h; exact hQ a h
    · rw [hWo i h'] at h; exact h.false.elim
  have hWQ (i) (h : ¬Q i) : W i = 0 := le_antisymm (not_lt.mp fun h' => h (hWp i h').1) (hW0 i)
  have h1 : ∑ i : {i // Q i}, W i.val = ∑ i, w i := by
    rw [← sum_sub_type Q W hWQ]
    exact (Fintype.sum_of_injective φ hφ _ _ (fun i hi => hWo i hi) (fun i => (hWφ i).symm)).symm
  have h2 (G : Type) [AddCommGroup G] [Module ℝ G] (p : κ → G) :
      ∑ i : {i // Q i}, W i.val • p i.val = ∑ i, w i • p (φ i) := by
    rw [← sum_sub_type Q (fun i => W i • p i) (fun i hi => by rw [hWQ i hi,zero_smul])]
    exact (Fintype.sum_of_injective φ hφ _ _ (fun i hi => by rw [hWo i hi,zero_smul])
      (fun i => by rw [hWφ i])).symm
  refine ⟨{ y := y, weight := fun i => i.elim ρ fun i => W i.val, nonneg := fun i => ?_, total := ?_,
            admissible := fun i => hadm i.val i.property, contact := fun i hi => (hWp i.val hi).2,
            rigid := fun i j hi hj => hr i.val j.val i.property j.property (hWp _ hi).2 (hWp _ hj).2 },rfl,h0,?_,?_⟩
  · cases i with
    | none => exact h0.le
    | some i => exact hW0 i.val
  · rw [Fintype.sum_option]
    change ρ+∑ i : {i // Q i}, W i.val = 1
    rw [h1,hsum]
  · simp only [MarkedJoin.point,barycenter,Fintype.sum_option]
    change ρ • y+∑ i : {i // Q i}, W i.val • p i.val = _
    rw [h2]
  · simp only [MarkedJoin.image,barycenter,Fintype.sum_option]
    change ρ • U y+∑ i : {i // Q i}, W i.val • q i.val = _
    rw [h2]

open StripSetup ConicalFaceState
variable {n N : ℕ} {X : Polyhedron n} {τ : X.K.faces} {st₀ : SkeletonState X N} {ζ tol : ℝ}
  {amp : ℝ → ℝ}

theorem StripCoord.pt_dist {n d : ℕ} {W : Submodule ℝ (PL.𝔼 n)} (C : StripCoord d W) {o a b : PL.𝔼 n}
    (ha : a-o ∈ W) (hb : b-o ∈ W) (r : ℝ) : ‖C.pt o a r-C.pt o b r‖ = ‖a-b‖ := by
  have h1 : C.pt o a r-C.pt o b r = C.R (a-b) := by
    unfold StripCoord.pt
    rw [add_sub_add_right_eq_sub,← map_sub]; congr 1; abel
  have h2 : a-b ∈ W := by
    have := W.sub_mem ha hb
    rwa [sub_sub_sub_cancel_right] at this
  rw [h1,C.norm_R h2]

theorem StripSetup.Stage.P_vals {d N : ℕ} {ι : Type} [Fintype ι] {X : StripSetup d N ι} {lam T : ℝ} {s : ℕ}
    {k : Kernel d} {f : X.Family lam T s} {ε : ℝ} (S : Stage k f ε) (j : ι ⊕ S.V) :
    S.P (S.pts j) = S.vals j := by
  rcases j with i | a
  · exact S.marks i
  · have h (i) : ‖S.U a.1-X.q i‖ ≤ ‖a.1-X.p i‖ := S.vals_short (Sum.inr a) (Sum.inl i)
    have := S.joins (MarkedJoin.single X.p X.q S.U a.1 h)
    rwa [MarkedJoin.single_point,MarkedJoin.single_image] at this

namespace Tube.Step
variable {P : ConicalFaceState X st₀ τ.val τ.property ζ amp tol} {lam T : ℝ} {s : ℕ} {D : Tube P lam T s}
  (E : D.Step)

/-- The new set of processed faces. -/
abbrev S' (_ : D.Step) : Finset (Finset (PL.𝔼 X.m)) := insert τ.val P.state.S

/-- The new map on the prepared face. -/
def fold (x : PL.𝔼 X.m) : PL.𝔼 N := E.Z.S.P (D.C.pt (org X τ) (X.chart τ x) 0)

open scoped Classical in
/-- The values on the processed faces. -/
def g (x : PL.𝔼 X.m) : PL.𝔼 N :=
  if x ∈ simplex τ.val then E.fold x else if h : x ∈ X.K.space then P.state.P ⟨x,h⟩ else 0

theorem in_space {σ : X.K.faces} {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val) : x ∈ X.K.space :=
  X.K.convexHull_subset_space σ.property hx

theorem fold_pnt {j : E.Ix} (hj : E.pnt j ∈ simplex τ.val) : E.fold (E.pnt j) = E.val j := by
  obtain ⟨j',h1,h2⟩ := E.to_strip hj
  unfold fold
  rw [← h1,E.Z.S.P_vals,h2]

theorem fold_short {x y : PL.𝔼 X.m} (hx : x ∈ simplex τ.val) (hy : y ∈ simplex τ.val) :
    ‖E.fold x-E.fold y‖ ≤ ‖X.chart τ x-X.chart τ y‖ := by
  have h := E.Z.S.lipP.dist_le_mul (D.C.pt (org X τ) (X.chart τ x) 0) (D.C.pt (org X τ) (X.chart τ y) 0)
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,
    D.C.pt_dist (o := org X τ) (chart_mem_plane hx) (chart_mem_plane hy)] at h
  exact h

/-- On processed faces of the boundary the new map is the old one. -/
theorem fold_old {x : PL.𝔼 X.m} (hx : x ∈ simplex τ.val) {χ : Finset (PL.𝔼 X.m)} (hχ : χ ∈ P.state.S)
    (hxχ : x ∈ simplex χ) : E.fold x = P.state.P ⟨x,in_space hx⟩ := by
  obtain ⟨J,h1,h2,h3⟩ := P.state.old_join_repr_closed τ D.notS ⟨x,in_space hx⟩ hx
  obtain ⟨_,⟨y',hy',he⟩,_⟩ := (adm_iff D.notS).mp h1
  have h4 := P.state.new_join_zero_mass_on_processed τ (P.state.extMap τ) J x y' hx hy' h2 he.symm χ hχ hxχ
    (P.state.extAdm_disjoint_S τ D.notS y' hy' (he ▸ h1) χ hχ)
  rw [← h3]
  refine (J.image_at_boundary h4 _ fun i _ => ?_).symm
  have h5 := E.fold_short (P.state.faceMarks_mem τ i) hx
  have h6 : E.fold (P.state.marks i.val).p = (P.state.marks i.val).q :=
    E.fold_pnt (j := Sum.inl i.val) (P.state.faceMarks_mem τ i)
  rw [h6] at h5
  rw [h2]; exact h5

theorem g_face {x : PL.𝔼 X.m} (hx : x ∈ simplex τ.val) : E.g x = E.fold x := by
  unfold g; rw [if_pos hx]

theorem g_old {x : PL.𝔼 X.m} {χ : Finset (PL.𝔼 X.m)} (hχ : χ ∈ P.state.S)
    (hxχ : x ∈ simplex χ) : E.g x = P.state.P ⟨x,in_space (σ := ⟨χ,P.state.S_sub χ hχ⟩) hxχ⟩ := by
  by_cases hx : x ∈ simplex τ.val
  · rw [E.g_face hx,E.fold_old hx hχ hxχ]
  · unfold g; rw [if_neg hx,dif_pos (in_space (σ := ⟨χ,P.state.S_sub χ hχ⟩) hxχ)]

theorem g_pnt (j : E.Ix) : E.g (E.pnt j) = E.val j := by
  by_cases h : E.pnt j ∈ simplex τ.val
  · rw [E.g_face h,E.fold_pnt h]
  · rcases j with i | a
    · obtain ⟨χ,hχ,hx⟩ := P.state.marks_in_S i
      exact (E.g_old hχ hx).trans (P.state.marks_eq_P i).symm
    · exact (h (E.new_mem a).1).elim

theorem pnt_mem (j : E.Ix) : ∃ χ ∈ E.S', E.pnt j ∈ simplex χ := by
  rcases j with i | a
  · obtain ⟨χ,hχ,hx⟩ := P.state.marks_in_S i
    exact ⟨χ,Finset.mem_insert_of_mem hχ,hx⟩
  · exact ⟨τ.val,Finset.mem_insert_self _ _,(E.new_mem a).1⟩

theorem old_short {σ : X.K.faces} {x y : PL.𝔼 X.m} (hx : x ∈ simplex σ.val) (hy : y ∈ simplex σ.val) :
    ‖P.state.P ⟨x,in_space hx⟩-P.state.P ⟨y,in_space hy⟩‖ ≤ ‖X.chart σ x-X.chart σ y‖ := by
  have := P.state.P_short σ ⟨x,in_space hx⟩ ⟨y,in_space hy⟩ hx hy
  rwa [dist_eq_norm,dist_eq_norm] at this

theorem g_short {σ : X.K.faces} (hσ : σ.val ∈ E.S') {x y : PL.𝔼 X.m} (hx : x ∈ simplex σ.val)
    (hy : y ∈ simplex σ.val) : ‖E.g x-E.g y‖ ≤ ‖X.chart σ x-X.chart σ y‖ := by
  rcases Finset.mem_insert.mp hσ with h | h
  · obtain rfl : σ = τ := Subtype.ext h
    rw [E.g_face hx,E.g_face hy]; exact E.fold_short hx hy
  · rw [E.g_old h hx,E.g_old h hy]; exact old_short hx hy

/-- Old marks off the face are short with respect to the fold. -/
theorem off_short {σ : X.K.faces} (h : τ.val ⊂ σ.val) (i : Fin P.state.numMarks)
    (hi : (P.state.marks i).p ∈ simplex σ.val) (hi' : (P.state.marks i).p ∉ simplex τ.val)
    {x : PL.𝔼 X.m} (hx : x ∈ simplex τ.val) :
    ‖E.fold x-(P.state.marks i).q‖ ≤ ‖X.chart σ x-X.chart σ (P.state.marks i).p‖ := by
  obtain ⟨J,h1,h2,h3⟩ := E.cov_ax x hx
  let φ : PL.𝔼 τ.val.card → PL.𝔼 n := lft D.C σ 0
  have hφ {W W' : PL.𝔼 τ.val.card} (hW : ⟪D.C.ν,W⟫ = 0) (hW' : ⟪D.C.ν,W'⟫ = 0) : ‖φ W-φ W'‖ = ‖W-W'‖ := by
    have h4 : φ W-φ W' = X.trans τ σ (D.C.E (W-W')) := by
      change lft D.C σ 0 W-lft D.C σ 0 W' = _
      rw [lft_sub,lftD_apply,smul_zero,add_zero]
    rw [h4,(X.trans τ σ).norm_map,D.C.E_norm _ (by rw [inner_sub_right,hW,hW',sub_zero])]
  have hsrc (k) : ⟪D.C.ν,J.source k⟫ = 0 := by
    cases k with
    | none => exact h2
    | some k =>
      change ⟪D.C.ν,D.S.p k⟫ = 0
      rw [D.hp]; exact P.mp_height D.C k
  have hpt : φ J.point = X.chart σ x := by
    rw [h3]; exact lft_axis D.C h.subset 0 hx
  have hsum : φ J.point = ∑ k, J.weight k • φ (J.source k) := by
    have h4 : J.weight none+∑ k, J.weight (some k) = 1 := by rw [← Fintype.sum_option]; exact J.total
    have h5 : J.point = J.weight none • J.y+∑ k, J.weight (some k) • D.S.p k := by
      simp only [MarkedJoin.point,barycenter,Fintype.sum_option]; rfl
    rw [h5,Fintype.sum_option]
    exact lft_comb D.C 0 h4 J.y D.S.p
  have hU : E.fold x = ∑ k, J.weight k • J.target k := by
    unfold fold
    rw [← h3,E.Z.S.joins J]; rfl
  rw [hU,← hpt,hsum]
  refine defect_point J.total J.nonneg (fun k k' hk hk' => ?_) fun k hk => ?_
  · rw [hφ (hsrc k) (hsrc k')]
    exact J.internal_exact k k' hk hk'
  · cases k with
    | none =>
      change ‖E.Z.S.U J.y-_‖ ≤ ‖φ J.y-_‖
      set s := D.C.ft (org X τ) J.y with hs
      have hb := D.B₁_cl (D.B₀_B₁ h1)
      have hsp : s ∈ X.axPlane τ := D.C.ft_mem _
      have k1 := E.off σ h i hi hi' s hb hsp
      have k2 := E.hU J.y h1 h2
      have k3 : D.S.F J.y = P.state.extMap τ s := by rw [D.hF]; exact P.G_axis D.C h2
      have k4 : φ J.y = X.chart σ (X.axPt τ s) := by
        have k5 := lft_axis D.C h.subset 0 (D.off₁ s hb hsp).1
        have k6 := D.C.pt_ft (o := org X τ) J.y
        rw [h2] at k6
        rw [chart_axPt hsp] at k5
        rw [← k5]
        exact congrArg φ k6.symm
      have k7 := E.far σ h
      have k8 := D.c0 σ
      have k9 := E.r₁_pos
      have k10 := norm_sub_le_norm_sub_add_norm_sub (E.Z.S.U J.y) (D.S.F J.y) (P.state.marks i).q
      rw [k3] at k10 k2
      rw [k4]
      have k11 := mul_nonneg k8 k9.le
      linarith
    | some k =>
      change ‖D.S.q k-_‖ ≤ ‖φ (D.S.p k)-_‖
      have k1 : φ (D.S.p k) = X.chart σ (P.state.marks k.val).p := by
        rw [D.hp]; exact lft_axis D.C h.subset 0 (P.state.faceMarks_mem τ k)
      have k2 : D.S.q k = (P.state.marks k.val).q := by rw [D.hq]; rfl
      rw [k1,k2,P.state.marks_eq_P,P.state.marks_eq_P]
      exact old_short (simplex_mono h.subset (P.state.faceMarks_mem τ k)) hi

/-- Marks are short with respect to the new values on processed faces. -/
theorem mark_near {σ : X.K.faces} (hσ : σ.val ∉ E.S') (j : E.Ix) (hj : E.pnt j ∈ simplex σ.val)
    {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val) (hω : ∃ χ ∈ E.S', x ∈ simplex χ) :
    ‖E.val j-E.g x‖ ≤ ‖X.chart σ (E.pnt j)-X.chart σ x‖ := by
  have hne : σ.val ≠ τ.val := fun h => hσ (h ▸ Finset.mem_insert_self _ _)
  have hσ' : σ.val ∉ P.state.S := fun h => hσ (Finset.mem_insert_of_mem h)
  have hface (j : E.Ix) (hj : E.pnt j ∈ simplex σ.val) {x} (hx : x ∈ simplex σ.val) (hxτ : x ∈ simplex τ.val) :
      ‖E.val j-E.g x‖ ≤ ‖X.chart σ (E.pnt j)-X.chart σ x‖ := by
    by_cases hjτ : E.pnt j ∈ simplex τ.val
    · rw [← E.g_pnt j,E.g_face hjτ,E.g_face hxτ]
      refine (E.fold_short hjτ hxτ).trans (le_of_eq ?_)
      obtain ⟨ρ,h1,h2,h3⟩ := X.exists_inter_face τ σ x hxτ hx
      exact (X.chart_dist_sub h1 (h3 _ hjτ hj) (h3 _ hxτ hx)).symm.trans
        (X.chart_dist_sub h2 (h3 _ hjτ hj) (h3 _ hxτ hx))
    · rcases j with i | a
      · by_cases h : τ.val ⊂ σ.val
        · rw [E.g_face hxτ,norm_sub_rev,norm_sub_rev (X.chart σ _)]
          exact E.off_short h i hj hjτ hxτ
        · obtain ⟨ρ,h1,h2,h3⟩ := X.exists_inter_face τ σ x hxτ hx
          have hρ : ρ.val ≠ τ.val := fun hh => h (ssub (hh ▸ h2) hne)
          have hρS := D.bdry _ (Finset.ssubset_iff_subset_ne.mpr ⟨h1,hρ⟩) ρ.property
          rw [E.g_old hρS (h3 x hxτ hx)]
          change ‖(P.state.marks i).q-_‖ ≤ _
          rw [P.state.marks_eq_P]
          exact old_short hj hx
      · exact (hjτ (E.new_mem a).1).elim
  by_cases hxτ : x ∈ simplex τ.val
  · exact hface j hj hx hxτ
  · obtain ⟨χ,hχ,hxχ⟩ := hω
    have hχ' : χ ∈ P.state.S := (Finset.mem_insert.mp hχ).resolve_left fun h => hxτ (h ▸ hxχ)
    rw [E.g_old hχ' hxχ]
    rcases j with i | a
    · change ‖(P.state.marks i).q-_‖ ≤ _
      rw [P.state.marks_eq_P]
      exact old_short hj hx
    · obtain ⟨J,h1,h2,h3⟩ := P.state.old_join_repr_closed σ hσ' ⟨x,in_space hx⟩ hx
      obtain ⟨_,⟨y',hy',he⟩,_⟩ := (adm_iff hσ').mp h1
      have h4 := P.state.new_join_zero_mass_on_processed σ (P.state.extMap σ) J x y' hx hy' h2 he.symm χ hχ' hxχ
        (P.state.extAdm_disjoint_S σ hσ' y' hy' (he ▸ h1) χ hχ')
      rw [norm_sub_rev,norm_sub_rev (X.chart σ _)]
      have h5 : X.chart σ x = ∑ k, J.weight k • J.source k := h2.symm
      have h6 : P.state.P ⟨x,in_space hx⟩ = ∑ k, J.weight k • J.target k := h3.symm
      rw [h5]
      refine (le_of_eq (by rw [h6])).trans (defect_point J.total J.nonneg (fun k k' hk hk' => J.internal_exact k k' hk hk') fun k hk => ?_)
      cases k with
      | none => rw [h4] at hk; exact hk.false.elim
      | some k =>
        have h7 := hface (Sum.inl k.val) (P.state.faceMarks_mem σ k) hj (E.new_mem a).1
        rw [E.g_pnt] at h7
        exact h7

/-- Active marks lie in one processed face and their distances are preserved. -/
theorem processed {σ : X.K.faces} (hσ : σ.val ∉ E.S') {y : PL.𝔼 n} (hy : y ∈ E.Adm σ)
    (h0 : ∃ j, E.pnt j ∈ simplex σ.val ∧ ‖E.V σ y-E.val j‖ = ‖y-X.chart σ (E.pnt j)‖) :
    ∃ χ ∈ E.S', χ ⊂ σ.val ∧ (∀ j, E.pnt j ∈ simplex σ.val →
      ‖E.V σ y-E.val j‖ = ‖y-X.chart σ (E.pnt j)‖ → E.pnt j ∈ simplex χ) ∧
      ∀ i j, E.pnt i ∈ simplex σ.val → ‖E.V σ y-E.val i‖ = ‖y-X.chart σ (E.pnt i)‖ →
        E.pnt j ∈ simplex σ.val → ‖E.V σ y-E.val j‖ = ‖y-X.chart σ (E.pnt j)‖ →
        ‖E.val i-E.val j‖ = ‖X.chart σ (E.pnt i)-X.chart σ (E.pnt j)‖ := by
  classical
  have hne : σ.val ≠ τ.val := fun h => hσ (h ▸ Finset.mem_insert_self _ _)
  have hσ' : σ.val ∉ P.state.S := fun h => hσ (Finset.mem_insert_of_mem h)
  rcases E.kinds hσ' hne hy with ⟨h1,h2,_,h3⟩ | ⟨h,h1,_,_⟩
  · have hact (j : E.Ix) (hj : E.pnt j ∈ simplex σ.val) (hc : ‖E.V σ y-E.val j‖ = ‖y-X.chart σ (E.pnt j)‖) :
        ∃ i, j = Sum.inl i ∧ (P.state.marks i).p ∈ simplex σ.val ∧
          contactDefect X σ (P.state.extMap σ) (P.state.marks i) y = 0 := by
      rcases j with i | a
      · exact ⟨i,rfl,hj,contactDefect_zero_iff.mpr (by rw [← h2.self_of_nhds]; exact hc)⟩
      · exact absurd hc (h3 a hj).ne
    have hmem (i) (hi : (P.state.marks i).p ∈ simplex σ.val)
        (hc : contactDefect X σ (P.state.extMap σ) (P.state.marks i) y = 0) :
        i ∈ Finset.univ.filter fun i : Fin P.state.numMarks => (P.state.marks i).p ∈ simplex σ.val ∧
          contactDefect X σ (P.state.extMap σ) (P.state.marks i) y = 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hc⟩
    obtain ⟨j₀,hj₀,hc₀⟩ := h0
    obtain ⟨i₀,_,e2,e3⟩ := hact j₀ hj₀ hc₀
    have h4 := P.state.active_in_processed_face σ hσ' y h1
    obtain ⟨χ,hχ,a1,a2,a3⟩ := h4 ⟨i₀,by convert hmem i₀ e2 e3⟩
    refine ⟨χ,Finset.mem_insert_of_mem hχ,a1,fun j hj hc => ?_,fun i j hi hc hj hc' => ?_⟩
    · obtain ⟨i,rfl,e2,e3⟩ := hact j hj hc
      exact a2 i (by convert hmem i e2 e3)
    · obtain ⟨i,rfl,e2,e3⟩ := hact i hi hc
      obtain ⟨j,rfl,e2',e3'⟩ := hact j hj hc'
      have := a3 i (by convert hmem i e2 e3) j (by convert hmem j e2' e3')
      rwa [dist_eq_norm,dist_eq_norm] at this
  · have hA := E.T_at h h1
    refine ⟨τ.val,Finset.mem_insert_self _ _,h,fun j hj hc => E.T_active h h1 j hj hc,fun i j hi hc hj hc' => ?_⟩
    have hi' := E.T_active h h1 i hi hc
    have hj' := E.T_active h h1 j hj hc'
    obtain ⟨t,_,_,ho⟩ := hA.out D.hν D.am0 D.am1 h1.2.2.2.2
    obtain ⟨i₁,b1,b2⟩ := E.to_strip hi'
    obtain ⟨j₁,c1,c2⟩ := E.to_strip hj'
    have hs (l : E.Ix) (l' : P.state.faceMarks τ ⊕ E.Z.S.V) (hl : E.pnt l ∈ simplex τ.val)
        (d1 : E.Z.S.pts l' = D.C.pt (org X τ) (X.chart τ (E.pnt l)) 0) (d2 : E.Z.S.vals l' = E.val l)
        (hc : ‖E.V σ y-E.val l‖ = ‖y-X.chart σ (E.pnt l)‖) :
        ‖E.Z.Vt (D.cof σ h) D.C y-E.Z.S.vals l'‖ = ‖stp D.C σ y-E.Z.S.pts l'‖ := by
      rw [E.T_val h h1,stp_mark_dist D.C h.subset hA.pos hl] at hc
      rw [d1,d2]; exact hc
    have h5 := ho.point.rigid i₁ j₁ (hs i i₁ hi' b1 b2 hc) (hs j j₁ hj' c1 c2 hc')
    rw [b2,c2,b1,c1,D.C.pt_dist (o := org X τ) (chart_mem_plane hi') (chart_mem_plane hj'),
      X.chart_dist_sub h.subset hi' hj'] at h5
    exact h5.symm

theorem rigid {σ : X.K.faces} (hσ : σ.val ∉ E.S') {y : PL.𝔼 n} (hy : y ∈ E.Adm σ) (i j : E.Ix)
    (hi : E.pnt i ∈ simplex σ.val) (hj : E.pnt j ∈ simplex σ.val)
    (hc : ‖E.V σ y-E.val i‖ = ‖y-X.chart σ (E.pnt i)‖) (hc' : ‖E.V σ y-E.val j‖ = ‖y-X.chart σ (E.pnt j)‖) :
    ‖X.chart σ (E.pnt i)-X.chart σ (E.pnt j)‖ = ‖E.val i-E.val j‖ := by
  obtain ⟨_,_,_,_,h⟩ := E.processed hσ hy ⟨i,hi,hc⟩
  exact (h i j hi hc hj hc').symm

/-- The angular term in a direction of the link. -/
theorem ang_dir {σ : X.K.faces} (h : τ.val ⊂ σ.val) {u : PL.𝔼 n} (hu : u ∈ (D.cof σ h).K) (hu1 : ‖u‖ = 1) :
    Ang D.f D.O₀ (amp P.gap) D.r₀ ((D.cof σ h).dirv D.C u) := by
  have hcl : closure D.O₀ ⊆ {W | D.C.ft (org X τ) W ∈ closure D.B₀} :=
    closure_minimal (fun W hW => subset_closure hW.1) (isClosed_closure.preimage D.C.ft_continuous)
  have hlk (W) (hW : W ∈ closure D.O₀) := (D.cof σ h).link (D.base₁ (D.c₀_cl (hcl hW)))
    (D.Q₁ σ h (D.c₀_cl (hcl hW))) (D.C.ft_mem W) hu hu1
  have hup : X.perpLin τ σ u = u := (D.cof σ h).cone.perp u hu
  refine ⟨fun W hW => ?_,fun W hW => (hlk W hW).2.1,fun W hW => ?_,?_⟩
  · exact ((D.cof σ h).dirv_deriv D.C (hlk W hW).1).1.of_le (by simp)
  · exact (((D.cof σ h).dirv_deriv D.C (hlk W hW).1).2.trans (hlk W hW).2.2.1).trans D.am1
  · intro W hW h1 h2 W' hW' h1' h2'
    rw [D.hν] at h1 h2 h1' h2' ⊢
    rw [← (D.cof σ h).ang_lft D.C hup hu1 h1,← (D.cof σ h).ang_lft D.C hup hu1 h1',D.hgap]
    have hn (W : PL.𝔼 τ.val.card) (h1 : 0 < ⟪D.C.ν,W⟫) : X.perp τ σ (lft D.C σ u W) ∈ (D.cof σ h).K ∧
        X.perp τ σ (lft D.C σ u W) ≠ 0 ∧ ‖X.perp τ σ (lft D.C σ u W)‖ = ⟪D.C.ν,W⟫ := by
      rw [lft_perp D.C h.subset hup]
      have hu0 : u ≠ 0 := by rw [← norm_ne_zero_iff,hu1]; exact one_ne_zero
      exact ⟨(D.cof σ h).cone.cone u hu _ h1.le,smul_ne_zero h1.ne' hu0,by
        rw [norm_smul,hu1,mul_one,Real.norm_of_nonneg h1.le]⟩
    obtain ⟨a1,a2,a3⟩ := hn W h1
    obtain ⟨b1,b2,b3⟩ := hn W' h1'
    refine (D.ang_lip σ h _ _ ?_ ?_ a1 b1 a2 b2 (by rw [b3]; exact h2')).trans (le_of_eq ?_)
    · rw [lft_foot D.C h.subset hup]; exact D.c₀_cl (hcl hW.2)
    · rw [lft_foot D.C h.subset hup]; exact D.c₀_cl (hcl hW'.2)
    · rw [lft_sub,lftD_norm D.C h.subset hup hu1]

/-- The index of a strip mark. -/
def ixs : P.state.faceMarks τ ⊕ E.Z.S.V → E.Ix := Sum.map (fun i => i.val) id

theorem ixs_inj : Function.Injective E.ixs :=
  Sum.map_injective.mpr ⟨Subtype.val_injective,Function.injective_id⟩

theorem ixs_spec (l) : E.pnt (E.ixs l) ∈ simplex τ.val ∧
    E.Z.S.pts l = D.C.pt (org X τ) (X.chart τ (E.pnt (E.ixs l))) 0 ∧ E.Z.S.vals l = E.val (E.ixs l) := by
  rcases l with i | a
  · refine ⟨P.state.faceMarks_mem τ i,?_,?_⟩
    · change D.S.p _ = _
      rw [D.hp]; rfl
    · change D.S.q _ = _
      rw [D.hq]; rfl
  · refine ⟨(E.new_mem a).1,?_,rfl⟩
    change a.1 = D.C.pt (org X τ) (X.chart τ (X.axPt τ (D.C.ft (org X τ) a.1))) 0
    rw [chart_axPt (E.new_plane a)]
    have := D.C.pt_ft (o := org X τ) a.1
    rw [E.new_height a] at this
    exact this.symm

set_option maxHeartbeats 1000000 in
/-- The wedge over the face in the coface is covered by joins of the tube. -/
theorem tube_cover {σ : X.K.faces} (h : τ.val ⊂ σ.val) {u : PL.𝔼 n} (hu : u ∈ (D.cof σ h).K) (hu1 : ‖u‖ = 1)
    {W₀ : PL.𝔼 τ.val.card} (h0 : 0 < ⟪D.C.ν,W₀⟫) (hβ : ∀ i, E.κb*⟪D.C.ν,W₀⟫ ≤ D.β i W₀) :
    ∃ y ∈ E.T σ h, ∃ (ρ : ℝ) (w : P.state.faceMarks τ ⊕ E.Z.S.V → ℝ), 0 < ρ ∧ (∀ l, 0 ≤ w l) ∧
      ρ+∑ l, w l = 1 ∧ (∀ l, 0 < w l → ‖E.V σ y-E.val (E.ixs l)‖ = ‖y-X.chart σ (E.pnt (E.ixs l))‖) ∧
      lft D.C σ u W₀ = ρ • y+∑ l, w l • X.chart σ (E.pnt (E.ixs l)) := by
  have hup : X.perpLin τ σ u = u := (D.cof σ h).cone.perp u hu
  obtain ⟨J,h1,h2,h3⟩ := E.cover _ (ang_dir (D := D) h hu hu1) W₀ h0 hβ
  set W := J.y with hW
  obtain ⟨⟨⟨hc,hO⟩,hl,hh⟩,hok⟩ := h1
  rw [D.hν] at hl hh
  have hR := E.Z.hR
  have hp : 0 < ⟪D.C.ν,W⟫ := lt_of_lt_of_le (by positivity) hl
  have hb : D.C.ft (org X τ) W ∈ closure D.B₀ :=
    closure_minimal (s := D.O₀) (t := D.C.ft (org X τ) ⁻¹' closure D.B₀)
      (fun W (hW : W ∈ D.O₀) => subset_closure (s := D.B₀) hW.1)
      (isClosed_closure.preimage D.C.ft_continuous) hO
  have hb1 := D.c₀_cl hb
  have hn : ‖⟪D.C.ν,W⟫ • u‖ = ⟪D.C.ν,W⟫ := by rw [norm_smul,hu1,mul_one,Real.norm_of_nonneg hp.le]
  obtain ⟨x,hx,hxe⟩ := D.enter₁ σ h _ hb1 (D.C.ft_mem W) (⟪D.C.ν,W⟫ • u)
    ((D.cof σ h).cone.cone u hu _ hp.le) (by rw [hn]; exact hh)
  set y := lft D.C σ u W with hy
  have hyf : X.foot τ σ y = D.C.ft (org X τ) W := lft_foot D.C h.subset hup W
  have hyp : X.perp τ σ y = ⟪D.C.ν,W⟫ • u := lft_perp D.C h.subset hup W
  have hys : stp D.C σ y = W := stp_lft D.C h.subset hup hu1 hp.le
  have hyx : X.chart σ x = y := by
    rw [hxe,← hyf,← hyp]; exact tube_point h.subset y
  have hya : (D.cof σ h).ang y = ⟪D.S.ν,W⟫ • (D.cof σ h).dirv D.C u W := by
    rw [D.hν]; exact (D.cof σ h).ang_lft D.C hup hu1 hp
  have hyT : y ∈ E.T σ h := by
    refine ⟨⟨x,hx,hyx⟩,by rw [hyf]; exact hb,by rw [hyp,hn]; exact hl,by rw [hyp,hn]; exact hh,?_⟩
    rw [hys,hya]; exact hok
  have hyv : E.V σ y = E.Z.Ψ ((D.cof σ h).dirv D.C u) W := by
    rw [E.T_val h hyT]
    change E.Z.Φ (stp D.C σ y) ((D.cof σ h).ang y) = E.Z.Φ W (⟪D.S.ν,W⟫ • (D.cof σ h).dirv D.C u W)
    rw [hys,hya]
  refine ⟨y,hyT,J.weight none,fun l => J.weight (some l),h2,fun l => J.nonneg _,?_,fun l hl' => ?_,?_⟩
  · rw [← Fintype.sum_option]; exact J.total
  · obtain ⟨a1,a2,a3⟩ := E.ixs_spec l
    have a4 := J.contact l hl'
    rw [hyv,stp_mark_dist D.C h.subset (E.T_at h hyT).pos a1,hys,← a3]
    rw [a2] at a4
    exact a4
  · have a1 : J.weight none+∑ l, J.weight (some l) = 1 := by rw [← Fintype.sum_option]; exact J.total
    have a2 : W₀ = J.weight none • W+∑ l, J.weight (some l) • E.Z.S.pts l := by
      rw [← h3]
      simp only [MarkedJoin.point,barycenter,Fintype.sum_option]; rfl
    rw [a2,lft_comb D.C u a1]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    obtain ⟨b1,b2,_⟩ := E.ixs_spec l
    rw [b2]
    congr 1
    exact lft_axis D.C h.subset u b1

set_option maxHeartbeats 1000000 in
/-- Every remaining point is on a join of the new maps. -/
theorem covered {σ : X.K.faces} (hσ : σ.val ∉ E.S') {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val)
    (hxS : ∀ χ ∈ E.S', x ∉ simplex χ) : ∃ y ∈ E.Adm σ, ∃ (κ₀ : Type) (_ : Fintype κ₀) (φ : κ₀ → E.Ix)
      (ρ : ℝ) (w : κ₀ → ℝ), Function.Injective φ ∧ 0 < ρ ∧ (∀ l, 0 ≤ w l) ∧ ρ+∑ l, w l = 1 ∧
      (∀ l, 0 < w l → E.pnt (φ l) ∈ simplex σ.val ∧ ‖E.V σ y-E.val (φ l)‖ = ‖y-X.chart σ (E.pnt (φ l))‖) ∧
      X.chart σ x = ρ • y+∑ l, w l • X.chart σ (E.pnt (φ l)) := by
  classical
  have hne : σ.val ≠ τ.val := fun h => hσ (h ▸ Finset.mem_insert_self _ _)
  have hσ' : σ.val ∉ P.state.S := fun h => hσ (Finset.mem_insert_of_mem h)
  obtain ⟨y₀,ρ,w,h1,h2,h3,h4,h5,h6,_⟩ := P.state.P_join_repr σ hσ' ⟨x,in_space hx⟩ hx
    (fun χ hχ => hxS χ (Finset.mem_insert_of_mem hχ))
  have hold (hy : y₀ ∈ E.Adm σ) (hv : E.V σ y₀ = P.state.extMap σ y₀) :
      ∃ y ∈ E.Adm σ, ∃ (κ₀ : Type) (_ : Fintype κ₀) (φ : κ₀ → E.Ix)
      (ρ : ℝ) (w : κ₀ → ℝ), Function.Injective φ ∧ 0 < ρ ∧ (∀ l, 0 ≤ w l) ∧ ρ+∑ l, w l = 1 ∧
      (∀ l, 0 < w l → E.pnt (φ l) ∈ simplex σ.val ∧ ‖E.V σ y-E.val (φ l)‖ = ‖y-X.chart σ (E.pnt (φ l))‖) ∧
      X.chart σ x = ρ • y+∑ l, w l • X.chart σ (E.pnt (φ l)) := by
    refine ⟨y₀,hy,Fin P.state.numMarks,inferInstance,Sum.inl,ρ,w,Sum.inl_injective,h2,h3,h5,fun l hl => ?_,h6⟩
    obtain ⟨a1,a2⟩ := h4 l hl
    refine ⟨a1,?_⟩
    rw [hv]; exact contactDefect_zero_iff.mp a2
  by_cases h : τ.val ⊂ σ.val
  · rcases le_or_gt E.r₁ ‖X.perp τ σ y₀‖ with h7 | h7
    · exact hold ((E.mem_Adm h).mpr (Or.inl ⟨h1,h7⟩)) (E.V_out fun hh => absurd hh.1 (not_lt.mpr h7))
    · have h7' := h7.le.trans E.r₁_lt.le
      have hb := D.B₁_cl (D.B₀_B₁ (D.near₀ σ h y₀ h1 h7'))
      obtain ⟨_,hyS,_⟩ := (adm_iff hσ').mp h1
      have hact (i) (hi : w i ≠ 0) : (P.state.marks i).p ∈ simplex τ.val := by
        obtain ⟨a1,a2⟩ := h4 i (lt_of_le_of_ne (h3 i) (Ne.symm hi))
        by_contra hn
        exact (old_off h hyS hb h7' i a1 hn).ne (contactDefect_zero_iff.mp a2)
      have hxτ : x ∉ simplex τ.val := hxS _ (Finset.mem_insert_self _ _)
      have hpos : X.perp τ σ y₀ ≠ 0 := by
        intro hz
        apply hxτ
        obtain ⟨y',hy',he⟩ := hyS
        have hy'τ := mem_of_perp_zero h.subset hy' (by rw [he]; exact hz)
        let p : Option (Fin P.state.numMarks) → PL.𝔼 X.m := fun i => i.elim y' fun i => (P.state.marks i).p
        let w' : Option (Fin P.state.numMarks) → ℝ := fun i => i.elim ρ w
        have hw' : ∑ i, w' i = 1 := by rw [Fintype.sum_option]; exact h5
        have hzz : X.perp τ σ (X.chart σ x) = 0 := by
          have e1 : X.perp τ σ (X.chart σ x) = X.perpLin τ σ (X.chart σ x-X.chart σ (X.ctr τ)) := rfl
          have e2 : X.chart σ x-X.chart σ (X.ctr τ) = ρ • (y₀-X.chart σ (X.ctr τ))+
              ∑ i, w i • (X.chart σ (P.state.marks i).p-X.chart σ (X.ctr τ)) := by
            rw [h6]
            simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul]
            have e3 : (ρ+∑ i, w i) • X.chart σ (X.ctr τ) = X.chart σ (X.ctr τ) := by rw [h5,one_smul]
            rw [add_smul] at e3
            conv_lhs => rw [← e3]
            abel
          rw [e1,e2,map_add,map_smul,map_sum]
          have e4 : X.perpLin τ σ (y₀-X.chart σ (X.ctr τ)) = 0 := hz
          rw [e4,smul_zero,zero_add]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [map_smul]
          by_cases hi : w i = 0
          · rw [hi,zero_smul]
          · have e5 : X.perpLin τ σ (X.chart σ (P.state.marks i).p-X.chart σ (X.ctr τ)) = 0 := perp_axis (hact i hi)
            rw [e5,smul_zero]
        exact mem_of_perp_zero h.subset hx hzz
      obtain ⟨b1,b2,b3⟩ := stp_comb D.C h.subset h2 h5 hpos hact
      rw [← h6] at b1 b2 b3
      set u := tdir τ σ y₀ with hu
      have huK : u ∈ (D.cof σ h).K := (D.cof σ h).tdir_mem (by
        obtain ⟨y',hy',he⟩ := hyS
        rw [← he]; exact (D.cof σ h).cone.mem y' hy')
      have hu1 : ‖u‖ = 1 := tdir_unit hpos
      have hW0 : ⟪D.C.ν,stp D.C σ (X.chart σ x)⟫ = ρ*‖X.perp τ σ y₀‖ := by
        rw [b1,inner_add_right,inner_smul_right,stp_height,inner_sum]
        have : ∑ i, ⟪D.C.ν,w i • D.C.pt (X.chart τ (X.ctr τ)) (X.chart τ (P.state.marks i).p) 0⟫ = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [inner_smul_right,D.C.height_pt,mul_zero]
        rw [this,add_zero]
      have hβ (i) : E.κb*⟪D.C.ν,stp D.C σ (X.chart σ x)⟫ ≤ D.β i (stp D.C σ (X.chart σ x)) := by
        have c1 : D.β i (stp D.C σ (X.chart σ x)) = ρ*D.β i (stp D.C σ y₀)+
            ∑ k, w k*D.β i (D.C.pt (X.chart τ (X.ctr τ)) (X.chart τ (P.state.marks k).p) 0) := by
          let p : Option (Fin P.state.numMarks) → PL.𝔼 τ.val.card := fun k => k.elim (stp D.C σ y₀)
            fun k => D.C.pt (X.chart τ (X.ctr τ)) (X.chart τ (P.state.marks k).p) 0
          let w' : Option (Fin P.state.numMarks) → ℝ := fun k => k.elim ρ w
          have hw' : ∑ k, w' k = 1 := by rw [Fintype.sum_option]; exact h5
          have e := Finset.map_affineCombination (s := Finset.univ) p w' hw' (D.β i)
          rw [Finset.affineCombination_eq_linear_combination _ _ _ hw',
            Finset.affineCombination_eq_linear_combination _ _ _ hw',Fintype.sum_option,
            Fintype.sum_option] at e
          rw [b1]; exact e
        have c2 : 0 ≤ ∑ k, w k*D.β i (D.C.pt (X.chart τ (X.ctr τ)) (X.chart τ (P.state.marks k).p) 0) := by
          refine Finset.sum_nonneg fun k _ => ?_
          by_cases hk : w k = 0
          · rw [hk,zero_mul]
          · exact mul_nonneg (h3 k) (D.β_mark i _ (hact k hk))
        have c3 : D.m₀ ≤ D.β i (stp D.C σ y₀) := D.β_low i _ (by
          have hft : D.C.ft (org X τ) (stp D.C σ y₀) = X.foot τ σ y₀ := stp_ft D.C h.subset y₀
          rw [hft]; exact hb)
        rw [c1,hW0]
        have c4 : E.κb*‖X.perp τ σ y₀‖ ≤ D.m₀ := by
          refine le_trans ?_ E.κb_r₁
          exact mul_le_mul_of_nonneg_left h7.le E.κb0
        have c5 := mul_le_mul_of_nonneg_left (c4.trans c3) h2.le
        have c6 : E.κb*(ρ*‖X.perp τ σ y₀‖) = ρ*(E.κb*‖X.perp τ σ y₀‖) := by ring
        rw [c6]; linarith
      obtain ⟨y,hy,ρ',w',d1,d2,d3,d4,d5⟩ := E.tube_cover h huK hu1
        (by rw [hW0]; exact mul_pos h2 (norm_pos_iff.mpr hpos)) hβ
      have hlx : lft D.C σ u (stp D.C σ (X.chart σ x)) = X.chart σ x := by
        rw [← b2]; exact lft_stp D.C h.subset b3
      refine ⟨y,(E.mem_Adm h).mpr (Or.inr hy),_,inferInstance,E.ixs,ρ',w',E.ixs_inj,d1,d2,d3,fun l hl => ?_,?_⟩
      · exact ⟨simplex_mono h.subset (E.ixs_spec l).1,d4 l hl⟩
      · rw [← hlx]; exact d5
  · exact hold (by rw [E.Adm_off h]; exact h1) (by rw [E.V_off h])

end Tube.Step
end PL
