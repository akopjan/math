module

public import TangentGeometry
public import FaceStepBase

@[expose] public section

open Set Metric Topology
namespace PL

/-- The state-update part of §13. After the maximal face has been folded,
a new continuous short, locally injective map agreeing with the old map
on all other faces can be committed without new marks or loss of either
differential tolerance. This also removes the temporary axis parameter.
The geometric existence and separation of the actual fold are separate. -/
theorem SkeletonState.commit_maximal_fold {n N : ℕ} {X : Polyhedron n}
    (τ : Finset (PL.𝔼 X.m)) (hτ : τ ∈ X.K.faces)
    (st : SkeletonState X N (some τ)) (hτnot : τ ∉ st.S)
    (hmax : ∀ σ ∈ X.K.faces, τ ⊆ σ → σ = τ)
    (hbdry : ∀ ω, ω ⊂ τ → ω ∈ X.K.faces → ω ∈ st.S)
    (P : C(X, PL.𝔼 N))
    (hP : ∀ σ : X.K.faces, σ.val ≠ τ → ∀ x : X, x.val ∈ simplex σ.val → P x = st.P x)
    (hshort : ∀ x y : X, x.val ∈ simplex τ → y.val ∈ simplex τ →
      dist (P x) (P y) ≤ dist (X.chart ⟨τ,hτ⟩ x.val) (X.chart ⟨τ,hτ⟩ y.val))
    (hloc : IsLocallyInjective P)
    (H : Finset (PL.𝔼 X.m →ᵃ[ℝ] ℝ))
    (hfold : ∀ s : H → Bool,
      let C := {x ∈ simplex τ | ∀ h : H, if s h then h.1 x ≤ 0 else 0 ≤ h.1 x}
      C.Nonempty → ∃ A : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N, Isometry A ∧
        ∀ x : X, x.val ∈ C → P x = A (X.chart ⟨τ,hτ⟩ x.val)) :
    ∃ st' : SkeletonState X N, st'.S = insert τ st.S ∧ st'.P = P ∧
      st'.maxActiveMarks = st.maxActiveMarks ∧ st'.η₀ = st.η₀ := by
  classical
  have h_old (σ : X.K.faces) (h : σ.val ∉ insert τ st.S) : σ.val ∉ st.S :=
    fun h' => h (Finset.mem_insert_of_mem h')
  have h_ne (σ : X.K.faces) (h : σ.val ∉ insert τ st.S) : σ.val ≠ τ :=
    fun he => h (Finset.mem_insert.mpr (Or.inl he))
  have h_reg (σ : X.K.faces) (h : σ.val ∉ insert τ st.S) :
      regularExterior X (some τ) σ (st.extDom σ) =
        regularExterior X none σ (st.extDom σ) := by
    have hnot : ¬ τ ⊂ σ.val := fun hs => hs.ne (hmax σ.val σ.property hs.le).symm
    simp [regularExterior,hnot]
  have hinter (σ : X.K.faces) (hσ : σ.val ∉ insert τ st.S)
      (x : PL.𝔼 X.m) (hx : x ∈ simplex σ.val) (hy : x ∈ simplex τ) :
      ∃ ω ∈ st.S, x ∈ simplex ω := by
    let ω := σ.val ∩ τ
    have hxω : x ∈ simplex ω := by
      unfold simplex ω
      rw [Finset.coe_inter]
      exact X.K.inter_subset_convexHull σ.property hτ ⟨hx,hy⟩
    have hωne : ω.Nonempty := by
      by_contra h
      have hempty := Finset.not_nonempty_iff_eq_empty.mp h
      simp [simplex,hempty] at hxω
    have hsub : ω ⊆ τ := Finset.inter_subset_right
    have hproper : ω ⊂ τ := Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun he => by
      have hh : τ ⊆ σ.val := he ▸ Finset.inter_subset_left
      exact h_ne σ hσ (hmax σ.val σ.property hh)⟩
    have hf : ω ∈ X.K.faces := (X.K.isRelLowerSet_faces hτ).2 hsub hωne
    exact ⟨ω,hbdry ω hproper hf,hxω⟩
  let H' := st.S_hyperplanes ∪ H
  have hleft : st.S_hyperplanes ⊆ H' := Finset.subset_union_left
  have hright : H ⊆ H' := Finset.subset_union_right
  have hcell (σ : X.K.faces) (hσ : σ.val ∈ insert τ st.S) (s : H' → Bool)
      : let C := {x ∈ simplex σ.val | ∀ h : H', if s h then h.1 x ≤ 0 else 0 ≤ h.1 x}
      C.Nonempty → ∃ A : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N, Isometry A ∧
        ∀ x : X, x.val ∈ C → P x = A (X.chart σ x.val) := by
    intro C hC
    rcases Finset.mem_insert.mp hσ with he | hs
    · have hσeq : σ = ⟨τ,hτ⟩ := Subtype.ext he
      clear he
      subst σ
      let s₀ : H → Bool := fun h => s ⟨h.val,hright h.property⟩
      have hsub : C ⊆ {x ∈ simplex τ | ∀ h : H, if s₀ h then h.1 x ≤ 0 else 0 ≤ h.1 x} :=
        fun x hx => ⟨hx.1,fun h => hx.2 ⟨h.val,hright h.property⟩⟩
      obtain ⟨A,hA,hAeq⟩ := hfold s₀ (hC.mono hsub)
      exact ⟨A,hA,fun x hx => hAeq x (hsub hx)⟩
    · let s₀ : st.S_hyperplanes → Bool := fun h => s ⟨h.val,hleft h.property⟩
      have hsub : C ⊆ {x ∈ simplex σ.val | ∀ h : st.S_hyperplanes,
        if s₀ h then h.1 x ≤ 0 else 0 ≤ h.1 x} :=
        fun x hx => ⟨hx.1,fun h => hx.2 ⟨h.val,hleft h.property⟩⟩
      obtain ⟨A,hA,hAeq⟩ := st.S_isom σ hs s₀ (hC.mono hsub)
      exact ⟨A,hA,fun x hx => (hP σ (fun he => hτnot (by simpa only [he] using hs)) x hx.1).trans (hAeq x (hsub hx))⟩
  let st' : SkeletonState X N :=
    { st with
      S := insert τ st.S
      S_sub := fun σ hσ => by
        rcases Finset.mem_insert.mp hσ with he | hs
        · rw [he]; exact hτ
        · exact st.S_sub σ hs
      S_down := fun σ hσ ω hω hωf => by
        rcases Finset.mem_insert.mp hσ with heσ | hs
        · rw [heσ] at hω
          by_cases he : ω = τ
          · exact Finset.mem_insert.mpr (Or.inl he)
          · exact Finset.mem_insert_of_mem (hbdry ω (Finset.ssubset_iff_subset_ne.mpr ⟨hω,he⟩) hωf)
        · exact Finset.mem_insert_of_mem (st.S_down σ hs ω hω hωf)
      P := P
      P_short := fun σ x y hx hy => by
        by_cases he : σ.val = τ
        · have he' : σ = ⟨τ,hτ⟩ := Subtype.ext he
          clear he
          subst σ
          exact hshort x y hx hy
        · rw [hP σ he x hx,hP σ he y hy]
          exact st.P_short σ x y hx hy
      S_hyperplanes := H'
      S_isom := fun σ hσ s hC => hcell σ hσ s hC
      marks_in_S := fun i => by
        obtain ⟨σ,hσ,hm⟩ := st.marks_in_S i
        exact ⟨σ,Finset.mem_insert_of_mem hσ,hm⟩
      marks_eq_P := fun i => by
        obtain ⟨σ,hσ,hp⟩ := st.marks_in_S i
        have hn : (⟨σ,st.S_sub σ hσ⟩ : X.K.faces).val ≠ τ := by
          intro he
          change σ = τ at he
          have hh := hσ
          rw [he] at hh
          exact hτnot hh
        rw [hP ⟨σ,st.S_sub σ hσ⟩ hn _ hp]
        exact st.marks_eq_P i
      extDom_open := fun σ h => st.extDom_open σ (h_old σ h)
      extAdm_compact := fun σ h => st.extAdm_compact σ (h_old σ h)
      extAdm_sub := fun σ h => st.extAdm_sub σ (h_old σ h)
      extMap_smooth := fun σ h => by rw [← h_reg σ h]; exact st.extMap_smooth σ (h_old σ h)
      extMap_strict_short := fun σ h => st.extMap_strict_short σ (h_old σ h)
      extMap_imm := fun σ h x hx => st.extMap_imm σ (h_old σ h) x (by
        rw [immExterior_off fun hs => hs.ne (hmax σ.val σ.property hs.le).symm]; exact hx)
      extMap_compat := fun σ θ hσ hθ => st.extMap_compat σ θ (h_old σ hσ) (h_old θ hθ)
      P_eq_extMap := fun σ h x hx hy => (hP σ (h_ne σ h) x hx).trans (st.P_eq_extMap σ (h_old σ h) x hx hy)
      extAdm_eq := fun σ h => st.extAdm_eq σ (h_old σ h)
      extAdm_disjoint_S := fun σ h x hx hy ω hω => by
        rcases Finset.mem_insert.mp hω with he | hw
        · rw [he]
          intro hxt
          obtain ⟨ω,hw,hxω⟩ := hinter σ h x hx hxt
          exact st.extAdm_disjoint_S σ (h_old σ h) x hx hy ω hw hxω
        · exact st.extAdm_disjoint_S σ (h_old σ h) x hx hy ω hw
      activeMarks_card_le := fun σ h => st.activeMarks_card_le σ (h_old σ h)
      adm_face_trace := fun σ θ h => st.adm_face_trace σ θ (h_old σ h)
      active_in_min_face := fun σ θ h => st.active_in_min_face σ θ (h_old σ h)
      active_in_processed_face := fun σ h y hy hact => by
        obtain ⟨ω,hw,h⟩ := st.active_in_processed_face σ (h_old σ h) y hy hact
        exact ⟨ω,Finset.mem_insert_of_mem hw,h⟩
      barycenter_strict_adm := fun σ h => st.barycenter_strict_adm σ (h_old σ h)
      P_join_repr := fun σ h x hx hn => by
        rw [hP σ (h_ne σ h) x hx]
        exact st.P_join_repr σ (h_old σ h) x hx
          (fun ω hw => hn ω (Finset.mem_insert_of_mem hw))
      diff_contact_cond := fun σ h => by rw [← h_reg σ h]; exact st.diff_contact_cond σ (h_old σ h)
      diff_fan_injective := fun σ θ hσ hθ => by
        rw [← h_reg σ hσ,← h_reg θ hθ]
        exact st.diff_fan_injective σ θ (h_old σ hσ) (h_old θ hθ)
      diff_fan_bound := fun σ θ hσ hθ => by
        rw [← h_reg σ hσ,← h_reg θ hθ]
        exact st.diff_fan_bound σ θ (h_old σ hσ) (h_old θ hθ)
      P_locInj := hloc }
  exact ⟨st',rfl,rfl,rfl,rfl⟩

end PL
