module

public import TubeSystem

@[expose] public section

/-! The system of the new exterior maps satisfies all conditions of a skeleton state. -/

noncomputable section
open Set Metric Topology Filter Geometry
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL
open StripSetup ConicalFaceState
variable {n N : ℕ} {X : Polyhedron n} {τ : X.K.faces} {st₀ : SkeletonState X N} {ζ tol : ℝ}
  {amp : ℝ → ℝ}

namespace Tube.Step
variable {P : ConicalFaceState X st₀ τ.val τ.property ζ amp tol} {lam T : ℝ} {s : ℕ} {D : Tube P lam T s}
  (E : D.Step)

/-- New admissible points are off the axis. -/
theorem adm_regular {σ : X.K.faces} (hσ : σ.val ∉ P.state.S) {y : PL.𝔼 n} (hy : y ∈ E.Adm σ)
    (h1 : y ∈ P.state.extAdm σ) : y ∈ regularExterior X (some τ.val) σ (P.state.extDom σ) :=
  mem_regular (P.state.extAdm_sub σ hσ h1) fun h => by
    rcases (E.mem_Adm h).mp hy with ⟨_,h2⟩ | h2
    · exact norm_pos_iff.mp (E.r₁_pos.trans_le h2)
    · exact (E.T_at h h2).pos

/-- The contact condition at the points of the new admissible sets. -/
theorem sys_contact {η : ℝ} (h0 : P.state.η₀ ≤ η) (hT : 2*Real.sqrt (2*T) ≤ η) {σ : X.K.faces}
    (hσ : σ.val ∉ E.S') {y : PL.𝔼 n} (hy : y ∈ E.Adm σ) (I : Finset (Fin E.M)) (hI : I.Nonempty)
    (hc : ∀ i ∈ I, (E.sys.mark i).p ∈ simplex σ.val ∧ contactDefect X σ (E.sys.V σ) (E.sys.mark i) y = 0)
    (r : ℕ) (L : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n) (W : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 N)
    (hL : LinearMap.range L.toLinearMap = Submodule.span ℝ {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart σ (E.sys.mark i).p-y})
    (hW : ∀ i ∈ I, ∀ u : PL.𝔼 r, L u = X.chart σ (E.sys.mark i).p-y → W u = (E.sys.mark i).q-E.sys.V σ y) :
    DiffContactCond η (fderiv ℝ (E.sys.V σ) y) L W := by
  obtain ⟨hne,hσ'⟩ := E.ne_of hσ
  have hact (i) (hi : i ∈ I) : ‖E.V σ y-E.val (E.enum i)‖ = ‖y-X.chart σ (E.pnt (E.enum i))‖ :=
    E.sys_defect.mp (hc i hi).2
  have hq (i) : (E.sys.mark i).q = E.val (E.enum i) := E.g_pnt _
  change DiffContactCond η (fderiv ℝ (E.V σ) y) L W
  rcases E.kinds hσ' hne hy with ⟨h1,h2,_,h3⟩ | ⟨h,h1,_,h2⟩
  · have hold (i) (hi : i ∈ I) := E.old_active h2.self_of_nhds h3 _ (hc i hi).1 (hact i hi)
    have hold' (i) (hi : i ∈ I) : ∃ k, E.enum i = Sum.inl k := by
      obtain ⟨k,hk,_⟩ := hold i hi; exact ⟨k,hk⟩
    rw [h2.fderiv_eq]
    refine DiffContactCond.mono P.state.η₀_pos.le h0 (P.state.diff_contact_cond σ hσ' y h1
      (E.adm_regular hσ' hy h1) (E.oldI I) ?_ (fun k hk => ?_) r L W ?_ fun k hk u hu => ?_)
    · obtain ⟨i,hi⟩ := hI
      obtain ⟨k,hk⟩ := hold' i hi
      exact ⟨k,E.mem_oldI.mpr ⟨i,hi,hk⟩⟩
    · obtain ⟨i,hi,he⟩ := E.mem_oldI.mp hk
      obtain ⟨k',b1,b2,b3⟩ := hold i hi
      obtain rfl : k = k' := Sum.inl.inj (he.symm.trans b1)
      exact ⟨b2,b3⟩
    · rw [hL,E.oldI_set hold' (fun p => X.chart σ p-y)]
    · obtain ⟨i,hi,he⟩ := E.mem_oldI.mp hk
      have hp : (E.sys.mark i).p = (P.state.marks k).p := by
        change E.pnt (E.enum i) = _; rw [he]; rfl
      have h4 := hW i hi u (by rw [hp]; exact hu)
      rw [hq,he] at h4
      rw [h4]
      change (P.state.marks k).q-E.V σ y = _
      rw [h2.self_of_nhds]
  · have hA := E.T_at h h1
    rw [h2.fderiv_eq]
    refine Final.contact hA D.hν E.r₁_pos D.T_pos.le D.lam32 D.am0 D.am1 h1.2.2.2.2 I
      (fun i => (E.sys.mark i).p) (fun i => (E.sys.mark i).q) (fun i hi => ?_) L W hL (fun i hi u hu => ?_) hT
    · obtain ⟨b1,l,b2,b3,b4⟩ := E.T_strip h h1 _ (hc i hi).1 (hact i hi)
      exact ⟨b1,l,b2,b3.trans (hq i).symm,b4⟩
    · rw [hW i hi u hu]
      change _-E.V σ y = _
      rw [E.T_val h h1]

theorem sys_fan_inj {σ θ : X.K.faces} (hσ : σ.val ∉ E.S') (hθ : θ.val ∉ E.S') {x : PL.𝔼 X.m}
    (hx : x ∈ simplex σ.val) (hx' : x ∈ simplex θ.val) (h1 : X.chart σ x ∈ E.Adm σ)
    (h1' : X.chart θ x ∈ E.Adm θ) {u v : PL.𝔼 X.m} (hu : u ∈ tangentSector σ.val x)
    (hv : v ∈ tangentSector θ.val x)
    (he : fderiv ℝ (E.V σ) (X.chart σ x) ((X.chart σ).linear u) =
      fderiv ℝ (E.V θ) (X.chart θ x) ((X.chart θ).linear v)) : u = v := by
  obtain ⟨hne,hσ'⟩ := E.ne_of hσ
  obtain ⟨hne',hθ'⟩ := E.ne_of hθ
  rcases E.kinds₂ hσ' hne hθ' hne' hx hx' h1 h1' with ⟨⟨a1,a2,_⟩,b1,b2⟩ | ⟨h,h',a1,a2,b1,b2⟩
  · rw [a2.fderiv_eq,b2.fderiv_eq] at he
    exact P.state.diff_fan_injective σ θ hσ' hθ' x hx hx' a1 b1 (E.adm_regular hσ' h1 a1)
      (E.adm_regular hθ' h1' b1) u hu v hv he
  · rw [a2.fderiv_eq,b2.fderiv_eq] at he
    exact Final.fan_inj (E.T_at h a1) (E.T_at h' b1) hx hx' D.hν E.r₁_pos D.lam_pos D.lam32 D.am0 D.am1
      a1.2.2.2.2 hu hv he

theorem sys_fan_bound {η : ℝ} (h0 : P.state.η₀ ≤ η) (hlT : 2*Real.sqrt (8*lam)+6*T ≤ η) {σ θ : X.K.faces}
    (hσ : σ.val ∉ E.S') (hθ : θ.val ∉ E.S') {x : PL.𝔼 X.m}
    (hx : x ∈ simplex σ.val) (hx' : x ∈ simplex θ.val) (h1 : X.chart σ x ∈ E.Adm σ)
    (h1' : X.chart θ x ∈ E.Adm θ) (I : Finset (Fin E.M)) (hI : I.Nonempty)
    (hc : ∀ i ∈ I, (E.sys.mark i).p ∈ simplex σ.val ∧ (E.sys.mark i).p ∈ simplex θ.val ∧
      contactDefect X σ (E.sys.V σ) (E.sys.mark i) (X.chart σ x) = 0 ∧
      contactDefect X θ (E.sys.V θ) (E.sys.mark i) (X.chart θ x) = 0)
    (r : ℕ) (L : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m)
    (hL : LinearMap.range L = Submodule.span ℝ {v | ∃ i ∈ I, v = (E.sys.mark i).p - x})
    (hLσ : ∀ z, ‖(X.chart σ).linear (L z)‖ = ‖z‖) (hLθ : ∀ z, ‖(X.chart θ).linear (L z)‖ = ‖z‖)
    {u v : PL.𝔼 X.m} (hu : u ∈ tangentSector σ.val x) (hv : v ∈ tangentSector θ.val x)
    (hu0 : ∀ z, inner ℝ ((X.chart σ).linear (L z)) ((X.chart σ).linear u) = 0)
    (hv0 : ∀ z, inner ℝ ((X.chart θ).linear (L z)) ((X.chart θ).linear v) = 0) (z t : PL.𝔼 r) :
    |inner ℝ (fderiv ℝ (E.V σ) (X.chart σ x) ((X.chart σ).linear (L z)))
        (fderiv ℝ (E.V σ) (X.chart σ x) ((X.chart σ).linear u)-
          fderiv ℝ (E.V θ) (X.chart θ x) ((X.chart θ).linear v))| ≤
      Real.sqrt (‖z‖^2-‖fderiv ℝ (E.V σ) (X.chart σ x) ((X.chart σ).linear (L z))‖^2)*
        (η*‖fderiv ℝ (E.V σ) (X.chart σ x) ((X.chart σ).linear u)-
          fderiv ℝ (E.V θ) (X.chart θ x) ((X.chart θ).linear v)-
          fderiv ℝ (E.V σ) (X.chart σ x) ((X.chart σ).linear (L t))‖) := by
  obtain ⟨hne,hσ'⟩ := E.ne_of hσ
  obtain ⟨hne',hθ'⟩ := E.ne_of hθ
  have hact (i) (hi : i ∈ I) : ‖E.V σ (X.chart σ x)-E.val (E.enum i)‖ = ‖X.chart σ x-X.chart σ (E.pnt (E.enum i))‖ :=
    E.sys_defect.mp (hc i hi).2.2.1
  rcases E.kinds₂ hσ' hne hθ' hne' hx hx' h1 h1' with ⟨⟨a1,a2,a3⟩,b1,b2⟩ | ⟨h,h',a1,a2,b1,b2⟩
  · have hold (i) (hi : i ∈ I) := E.old_active a2.self_of_nhds a3 _ (hc i hi).1 (hact i hi)
    have hold' (i) (hi : i ∈ I) : ∃ k, E.enum i = Sum.inl k := by
      obtain ⟨k,hk,_⟩ := hold i hi; exact ⟨k,hk⟩
    rw [a2.fderiv_eq,b2.fderiv_eq]
    have key := P.state.diff_fan_bound σ θ hσ' hθ' x hx hx' a1 b1 (E.adm_regular hσ' h1 a1)
      (E.adm_regular hθ' h1' b1) (E.oldI I) (by
        obtain ⟨i,hi⟩ := hI
        obtain ⟨k,hk⟩ := hold' i hi
        exact ⟨k,E.mem_oldI.mpr ⟨i,hi,hk⟩⟩) (fun k hk => by
        obtain ⟨i,hi,he⟩ := E.mem_oldI.mp hk
        obtain ⟨k',c1,c2,c3⟩ := hold i hi
        obtain rfl : k = k' := Sum.inl.inj (he.symm.trans c1)
        have hp : E.pnt (E.enum i) = (P.state.marks k).p := by rw [he]; rfl
        have hv : E.val (E.enum i) = (P.state.marks k).q := by rw [he]; rfl
        have c4 : E.pnt (E.enum i) ∈ simplex θ.val := (hc i hi).2.1
        have c5 := E.sys_defect.mp (hc i hi).2.2.2
        rw [hp] at c4
        rw [hp,hv,b2.self_of_nhds] at c5
        exact ⟨c2,c4,c3,contactDefect_zero_iff.mpr c5⟩) r L (by
        rw [hL,E.oldI_set hold' (fun p => p-x)]) hLσ hLθ u hu v hv hu0 hv0 z t
    refine key.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h0 (norm_nonneg _))
      (Real.sqrt_nonneg _))
  · rw [a2.fderiv_eq,b2.fderiv_eq]
    exact Final.fan_bound (E.T_at h a1) (E.T_at h' b1) hx hx' D.hν E.r₁_pos D.T_pos.le D.lam_pos
      (by have := D.lam_le; have := D.lam_pos; linarith) D.am0 D.am1 a1.2.2.2.2 I
      (fun i => (E.sys.mark i).p) (fun i hi => by
        obtain ⟨c1,l,c2,c3,c4⟩ := E.T_strip h a1 _ (hc i hi).1 (hact i hi)
        exact ⟨c1,l,c2,c4⟩) L hL hLσ hu0 hv0 hlT z t

/-- **The new state.** Only local injectivity of the joined map is left. -/
theorem exists_state (hle : n ≤ N) {η : ℝ} (h0 : P.state.η₀ ≤ η) (hT : 2*Real.sqrt (2*T) ≤ η)
    (hlT : 2*Real.sqrt (8*lam)+6*T ≤ η) : ∃ P' : C(X,PL.𝔼 N),
      (∀ σ : X.K.faces, ∀ x y : X, x.val ∈ simplex σ.val → y.val ∈ simplex σ.val →
        dist (P' x) (P' y) ≤ dist (X.chart σ x.val) (X.chart σ y.val)) ∧
      (∀ x : X, (∃ χ ∈ E.S', x.val ∈ simplex χ) → P' x = E.g x.val) ∧
      (∀ σ : X.K.faces, σ.val ∉ E.S' → ∀ x : X, x.val ∈ simplex σ.val →
        (∀ χ ∈ E.S', x.val ∉ simplex χ) →
        ∃ J : E.sys.Jn σ, J.point = X.chart σ x.val ∧ J.y ∈ E.Adm σ ∧ 0 < J.weight none ∧ J.image = P' x) ∧
      (IsLocallyInjective P' → ∃ st' : SkeletonState X N, st'.S = E.S' ∧ st'.P = P' ∧
        st'.maxActiveMarks = P.state.maxActiveMarks+2^(s+P.state.maxActiveMarks) ∧ st'.η₀ = η) := by
  classical
  obtain ⟨P',h1,h2,h3,h4⟩ := E.sys.exists_map
  refine ⟨P',h1,h2,h4,fun hloc => ?_⟩
  obtain ⟨H,hH⟩ := E.fold_isom hle P' (fun x hx =>
    (h2 x ⟨τ.val,Finset.mem_insert_self _ _,hx⟩).trans (E.g_face hx))
  have hdom (σ : X.K.faces) : ∃ O : Set (PL.𝔼 n), σ.val ∉ E.S' → IsOpen O ∧ E.Adm σ ⊆ O ∧
      (∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x ∈ O, ∀ y ∈ O, ‖E.V σ x-E.V σ y‖ ≤ c*‖x-y‖) ∧
      ∀ y ∈ O, (ContDiffAt ℝ 2 (E.V σ) y ∧ Function.Injective (fderiv ℝ (E.V σ) y)) ∧ E.Zc σ y := by
    by_cases hσ : σ.val ∉ E.S'
    · obtain ⟨O,hO⟩ := E.exists_dom (E.ne_of hσ).2 (E.ne_of hσ).1
      exact ⟨O,fun _ => hO⟩
    · exact ⟨∅,fun h => (hσ h).elim⟩
  choose O hO using hdom
  have hinS {σ : X.K.faces} (hσ : σ.val ∈ E.S') {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val) :
      P' ⟨x,in_space hx⟩ = E.g x := h2 ⟨x,in_space hx⟩ ⟨σ.val,hσ,hx⟩
  have hdata : E.sys.StateData O (P.state.maxActiveMarks+2^(s+P.state.maxActiveMarks)) η
      (P.state.S_hyperplanes ∪ H) :=
    { S_down := fun σ hσ χ hχ hf => by
        rcases Finset.mem_insert.mp hσ with rfl | h
        · by_cases he : χ = τ.val
          · rw [he]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (D.bdry χ (Finset.ssubset_iff_subset_ne.mpr ⟨hχ,he⟩) hf)
        · exact Finset.mem_insert_of_mem (P.state.S_down σ h χ hχ hf)
      isom := fun σ hσ t => by
        intro C hC
        rcases Finset.mem_insert.mp hσ with h | h
        · obtain rfl : σ = τ := Subtype.ext h
          let t' : H → Bool := fun a => t ⟨a.1,Finset.mem_union_right _ a.2⟩
          have hsub : C ⊆ {x ∈ simplex σ.val | ∀ a : H, if t' a then a.1 x ≤ 0 else 0 ≤ a.1 x} :=
            fun x hx => ⟨hx.1,fun a => hx.2 ⟨a.1,Finset.mem_union_right _ a.2⟩⟩
          obtain ⟨B,hB,hB'⟩ := hH t' (hC.mono hsub)
          exact ⟨B,hB,fun x hx => (hinS hσ hx.1).symm.trans (hB' ⟨x,in_space hx.1⟩ (hsub hx))⟩
        · let t' : P.state.S_hyperplanes → Bool := fun a => t ⟨a.1,Finset.mem_union_left _ a.2⟩
          have hsub : C ⊆ {x ∈ simplex σ.val | ∀ a : P.state.S_hyperplanes,
              if t' a then a.1 x ≤ 0 else 0 ≤ a.1 x} :=
            fun x hx => ⟨hx.1,fun a => hx.2 ⟨a.1,Finset.mem_union_left _ a.2⟩⟩
          obtain ⟨B,hB,hB'⟩ := P.state.S_isom σ h t' (hC.mono hsub)
          exact ⟨B,hB,fun x hx => (E.g_old h hx.1).trans (hB' ⟨x,in_space hx.1⟩ (hsub hx))⟩
      dom_open := fun σ hσ => (hO σ hσ).1
      E_sub := fun σ hσ => (hO σ hσ).2.1
      E_of := fun σ hσ y hy hys hm => E.Adm_of (E.ne_of hσ).2 ((hO σ hσ).2.2.2 y hy).2 hys fun j hj => by
        have := hm (E.enum.symm j) (by change E.pnt (E.enum (E.enum.symm j)) ∈ _; rw [E.enum.apply_symm_apply]; exact hj)
        change ‖E.V σ y-E.g (E.pnt (E.enum (E.enum.symm j)))‖ ≤ ‖y-X.chart σ (E.pnt (E.enum (E.enum.symm j)))‖ at this
        rwa [E.enum.apply_symm_apply,E.g_pnt] at this
      smooth := fun σ hσ y hy => ((hO σ hσ).2.2.2 y hy).1.1.contDiffWithinAt
      dom_short := fun σ hσ => by
        obtain ⟨c,h5,h6,h7⟩ := (hO σ hσ).2.2.1
        exact ⟨c,h5,h6,fun x hx y hy => by rw [dist_eq_norm,dist_eq_norm]; exact h7 x hx y hy⟩
      imm := fun σ hσ y hy => ((hO σ hσ).2.2.2 y hy).1.2
      dom_compat := fun σ θ hσ hθ x hx hx' h5 h6 => E.compat (E.ne_of hσ).2 (E.ne_of hσ).1 (E.ne_of hθ).2
        (E.ne_of hθ).1 hx hx' ((hO σ hσ).2.2.2 _ h5).2 ((hO θ hθ).2.2.2 _ h6).2
      card := fun σ hσ y hy => by
        have h5 := E.card_active hσ hy ((Finset.univ.filter fun i : Fin E.M => (E.sys.mark i).p ∈ simplex σ.val ∧
          contactDefect X σ (E.sys.V σ) (E.sys.mark i) y = 0).map E.enum.toEmbedding) (fun j hj => by
            obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
            obtain ⟨_,h6,h7⟩ := Finset.mem_filter.mp hi
            exact ⟨h6,E.sys_defect.mp h7⟩)
        rw [Finset.card_map] at h5
        convert h5
      trace' := fun σ ρ hσ hρ hsub x hx h => (E.trace (E.ne_of hσ).2 (E.ne_of hρ).1 hsub hx).mpr h
      min_face := fun σ ρ hσ hρ hsub x hx hy i hi hi' => by
        change ‖E.V σ (X.chart σ x)-E.g (E.pnt (E.enum i))‖ < _
        rw [E.g_pnt]
        exact E.min_face (E.ne_of hσ).2 (E.ne_of hσ).1 hsub hx hy (E.enum i) hi hi'
      processed := fun σ hσ y hy h => by
        obtain ⟨i,hi,hc⟩ := h
        change ‖E.V σ y-E.g (E.pnt (E.enum i))‖ = _ at hc
        rw [E.g_pnt] at hc
        obtain ⟨χ,h5,h6,h7,h8⟩ := E.processed hσ hy ⟨E.enum i,hi,hc⟩
        refine ⟨χ,h5,h6,fun i hi hc => h7 (E.enum i) hi ?_,fun i j hi hc hj hc' => ?_⟩
        · change ‖E.V σ y-E.g (E.pnt (E.enum i))‖ = _ at hc
          rwa [E.g_pnt] at hc
        · change ‖E.V σ y-E.g (E.pnt (E.enum i))‖ = _ at hc
          change ‖E.V σ y-E.g (E.pnt (E.enum j))‖ = _ at hc'
          change ‖E.g (E.pnt (E.enum i))-E.g (E.pnt (E.enum j))‖ = _
          rw [E.g_pnt] at hc hc' ⊢
          rw [E.g_pnt]
          exact h8 _ _ hi hc hj hc'
      bary_dom := fun σ hσ => (hO σ hσ).2.1 (E.bary (E.ne_of hσ).2 (E.ne_of hσ).1).1
      bary := fun σ hσ i hi => by
        change ‖E.V σ _-E.g (E.pnt (E.enum i))‖ < _
        rw [E.g_pnt]
        exact (E.bary (E.ne_of hσ).2 (E.ne_of hσ).1).2 (E.enum i) hi
      η_pos := P.state.η₀_pos.trans_le h0
      contact := fun σ hσ y hy I hI hc r L W hL hW => E.sys_contact h0 hT hσ hy I hI hc r L W hL hW
      fan_inj := fun σ θ hσ hθ x hx hx' h5 h6 u hu v hv he => E.sys_fan_inj hσ hθ hx hx' h5 h6 hu hv he
      fan_bound := fun σ θ hσ hθ x hx hx' h5 h6 I hI hc r L hL hLσ hLθ u hu v hv hu0 hv0 =>
        fun z t => E.sys_fan_bound h0 hlT hσ hθ hx hx' h5 h6 I hI hc r L hL hLσ hLθ hu hv hu0 hv0 z t }
  exact hdata.commit P' h1 h2 h3 h4 hloc

end Tube.Step
end PL
