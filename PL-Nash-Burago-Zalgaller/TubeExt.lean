module

public import TubeData

@[expose] public section

/-! The new exterior maps are strictly short immersions near the new admissible sets, they
are compatible on common faces, and their contacts satisfy the state conditions. -/

noncomputable section
open Set Metric Topology Filter Geometry
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL
open StripSetup ConicalFaceState
variable {n N : ℕ} {X : Polyhedron n} {τ : X.K.faces} {st₀ : SkeletonState X N} {ζ tol : ℝ}
  {amp : ℝ → ℝ}

theorem stp_continuous (C : StripCoord τ.val.card (X.axSub τ τ)) (σ : X.K.faces) : Continuous (stp C σ) :=
  Continuous.comp (g := fun z : PL.𝔼 n × ℝ => C.pt (X.chart τ (X.ctr τ)) z.1 z.2)
    (f := fun y => (X.foot τ σ y,‖X.perp τ σ y‖)) C.pt_continuous (foot_continuous.prodMk perp_continuous.norm)

theorem perp_of_plane {σ : X.K.faces} {y : PL.𝔼 n}
    (hy : y ∈ affineSpan ℝ (X.chart σ '' (τ.val : Set (PL.𝔼 X.m)))) : X.perp τ σ y = 0 := by
  have h2 : X.chart σ (X.ctr τ) ∈ affineSpan ℝ (X.chart σ '' (τ.val : Set (PL.𝔼 X.m))) := by
    have h3 : X.chart σ (X.ctr τ) ∈ X.chart σ '' convexHull ℝ (τ.val : Set (PL.𝔼 X.m)) :=
      mem_image_of_mem _ (X.ctr_mem τ)
    rw [AffineMap.image_convexHull] at h3
    exact convexHull_subset_affineSpan _ h3
  have h3 := AffineSubspace.vsub_mem_direction hy h2
  have h4 : y-X.chart σ (X.ctr τ) ∈ X.axSub τ σ := by rw [← X.axisDir_eq]; exact h3
  exact perpLin_of_mem h4

theorem mem_regular {σ : X.K.faces} {O : Set (PL.𝔼 n)} {y : PL.𝔼 n} (hy : y ∈ O)
    (h : τ.val ⊂ σ.val → X.perp τ σ y ≠ 0) : y ∈ regularExterior X (some τ.val) σ O := by
  classical
  unfold regularExterior
  by_cases hs : τ.val ⊂ σ.val
  · simp only [if_pos hs]
    exact ⟨hy,fun hh => h hs (perp_of_plane hh)⟩
  · simp only [if_neg hs]; exact hy

theorem mem_imm {σ : X.K.faces} {O : Set (PL.𝔼 n)} {y : PL.𝔼 n} (hy : y ∈ O)
    (h : τ.val ⊂ σ.val → X.perp τ σ y ≠ 0) (hi : y ∈ X.chart σ '' simplex σ.val) :
    y ∈ immExterior X (some τ.val) σ O := by
  classical
  have h1 := mem_regular (τ := τ) hy h
  unfold immExterior
  by_cases hs : τ.val ⊂ σ.val
  · simp only [if_pos hs]; exact ⟨h1,hi⟩
  · simp only [if_neg hs]; exact hy

namespace Tube.Step
variable {P : ConicalFaceState X st₀ τ.val τ.property ζ amp tol} {lam T : ℝ} {s : ℕ} {D : Tube P lam T s}
  (E : D.Step)

/-- Faces with a new mark contain the prepared face. -/
theorem new_face (a : E.Z.S.V) {σ : X.K.faces} (h : E.pnt (Sum.inr a) ∈ simplex σ.val) : τ.val ⊆ σ.val :=
  P.state.coface_of_mem_ax D.bdry (E.new_mem a).1 (E.new_mem a).2 h

theorem ssub {σ : X.K.faces} (h : τ.val ⊆ σ.val) (hne : σ.val ≠ τ.val) : τ.val ⊂ σ.val :=
  Finset.ssubset_iff_subset_ne.mpr ⟨h,hne.symm⟩

theorem T_compact {σ : X.K.faces} (h : τ.val ⊂ σ.val) : IsCompact (E.T σ h) := by
  have hI : IsCompact (X.chart σ '' simplex σ.val) :=
    (σ.val.finite_toSet.isCompact_convexHull ℝ).image (X.chart σ).continuous_of_finiteDimensional
  let G : Set (PL.𝔼 n) := (X.chart σ '' simplex σ.val) ∩
    ({y | X.foot τ σ y ∈ closure D.B₀} ∩ stp D.C σ ⁻¹' E.Z.good)
  have hG : IsCompact G := hI.inter_right ((isClosed_closure.preimage foot_continuous).inter
    (E.Z.good_compact.isClosed.preimage (stp_continuous D.C σ)))
  have hGA : ∀ y ∈ G, E.Z.At (D.cof σ h) D.C y := fun y hy => by
    obtain ⟨_,h1,h2⟩ := E.Z.good_core hy.2.2
    rw [D.hν,stp_height] at h1 h2
    exact E.at_of h hy.1 (D.c₀_cl hy.2.1) h1 h2
  have hc : ContinuousOn (E.Z.Vt (D.cof σ h) D.C) G := fun y hy =>
    ((hGA y hy).smooth E.r₁_pos D.lam32 hy.2.2).continuousAt.continuousWithinAt
  have he : E.T σ h = G ∩ ⋂ j, {y ∈ G |
      ‖E.Z.Vt (D.cof σ h) D.C y-E.Z.S.vals j‖ ≤ ‖stp D.C σ y-E.Z.S.pts j‖} := by
    ext y; constructor
    · intro hy
      have h1 : y ∈ G := ⟨hy.1,hy.2.1,(E.T_at h hy).good D.hν hy.2.2.2.2⟩
      exact ⟨h1,mem_iInter.mpr fun j => ⟨h1,hy.2.2.2.2 j⟩⟩
    · intro hy
      have hA := hGA y hy.1
      exact ⟨hy.1.1,hy.1.2.1,hA.low,hA.high,fun j => (mem_iInter.mp hy.2 j).2⟩
  rw [he]
  exact hG.inter_right (isClosed_iInter fun j => hG.isClosed.isClosed_le
    (hc.sub continuousOn_const).norm ((stp_continuous D.C σ).continuousOn.sub continuousOn_const).norm)

theorem Adm_compact {σ : X.K.faces} (hσ : σ.val ∉ P.state.S) : IsCompact (E.Adm σ) := by
  by_cases h : τ.val ⊂ σ.val
  · have h1 : E.Adm σ = (P.state.extAdm σ ∩ {y | E.r₁ ≤ ‖X.perp τ σ y‖}) ∪ E.T σ h := by
      ext y; exact E.mem_Adm h
    rw [h1]
    exact ((P.state.extAdm_compact σ hσ).inter_right
      (isClosed_le continuous_const perp_continuous.norm)).union (E.T_compact h)
  · rw [E.Adm_off h]; exact P.state.extAdm_compact σ hσ

/-- The tube avoids faces which do not contain the prepared face. -/
theorem T_avoid {σ : X.K.faces} (h : τ.val ⊂ σ.val) {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val)
    (hy : X.chart σ x ∈ E.T σ h) (θ : X.K.faces) (hθ : x ∈ simplex θ.val) : τ.val ⊆ θ.val :=
  D.avoid σ h x hx (D.c₀_cl hy.2.1) hy.2.2.2.1 θ hθ

/-- New admissible points lie off all processed faces, the prepared one included. -/
theorem Adm_image {σ : X.K.faces} (hσ : σ.val ∉ P.state.S) (hne : σ.val ≠ τ.val) {y : PL.𝔼 n}
    (hy : y ∈ E.Adm σ) : ∃ x ∈ simplex σ.val, X.chart σ x = y ∧
      ∀ χ ∈ insert τ.val P.state.S, x ∉ simplex χ := by
  have hold : y ∈ P.state.extAdm σ → (∀ x ∈ simplex σ.val, X.chart σ x = y → x ∉ simplex τ.val) →
      ∃ x ∈ simplex σ.val, X.chart σ x = y ∧ ∀ χ ∈ insert τ.val P.state.S, x ∉ simplex χ := by
    intro h1 h2
    obtain ⟨_,⟨x,hx,he⟩,_⟩ := (adm_iff hσ).mp h1
    refine ⟨x,hx,he,fun χ hχ => ?_⟩
    rcases Finset.mem_insert.mp hχ with rfl | hχ
    · exact h2 x hx he
    · exact P.state.extAdm_disjoint_S σ hσ x hx (he ▸ h1) χ hχ
  by_cases h : τ.val ⊂ σ.val
  · rcases (E.mem_Adm h).mp hy with ⟨h1,h2⟩ | h1
    · refine hold h1 fun x hx he hxτ => ?_
      rw [← he,perp_axis hxτ,norm_zero] at h2
      exact absurd h2 (not_le.mpr E.r₁_pos)
    · obtain ⟨x,hx,he⟩ := h1.1
      refine ⟨x,hx,he,fun χ hχ hxχ => ?_⟩
      rcases Finset.mem_insert.mp hχ with rfl | hχ
      · have := (E.T_at h h1).pos
        rw [← he,perp_axis hxχ] at this
        exact this rfl
      · have h3 := E.T_avoid h hx (he ▸ h1) ⟨χ,P.state.S_sub χ hχ⟩ hxχ
        exact D.notS (P.state.S_down χ hχ _ h3 τ.property)
  · rw [E.Adm_off h] at hy
    refine hold hy fun x hx he hxτ => ?_
    obtain ⟨ρ,h1,h2,h3⟩ := X.exists_inter_face τ σ x hxτ hx
    have hρ : ρ.val ≠ τ.val := fun hh => h (ssub (hh ▸ h2) hne)
    exact P.state.extAdm_disjoint_S σ hσ x hx (he ▸ hy) ρ.val
      (D.bdry _ (Finset.ssubset_iff_subset_ne.mpr ⟨h1,hρ⟩) ρ.property) (h3 x hxτ hx)

/-- The two kinds of new admissible points. -/
theorem kinds {σ : X.K.faces} (hσ : σ.val ∉ P.state.S) (hne : σ.val ≠ τ.val) {y : PL.𝔼 n}
    (hy : y ∈ E.Adm σ) :
    (y ∈ P.state.extAdm σ ∧ E.V σ =ᶠ[𝓝 y] P.state.extMap σ ∧ (τ.val ⊂ σ.val → D.r₀ ≤ ‖X.perp τ σ y‖) ∧
      ∀ a, E.pnt (Sum.inr a) ∈ simplex σ.val →
        ‖E.V σ y-E.val (Sum.inr a)‖ < ‖y-X.chart σ (E.pnt (Sum.inr a))‖) ∨
    (∃ h, y ∈ E.T σ h ∧ ‖X.perp τ σ y‖ < D.r₀ ∧ E.V σ =ᶠ[𝓝 y] E.Z.Vt (D.cof σ h) D.C) := by
  by_cases h : τ.val ⊂ σ.val
  · rcases E.cases h hy with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3,_⟩
    · refine Or.inl ⟨h1,h3,fun _ => h2,fun a _ => ?_⟩
      rw [h3.self_of_nhds]
      exact E.new_strict h (P.state.extAdm_sub σ hσ h1) (E.r₁_lt.le.trans h2) a
    · exact Or.inr ⟨h,h1,h2,h3⟩
  · rw [E.Adm_off h] at hy
    exact Or.inl ⟨hy,by rw [E.V_off h],fun h' => (h h').elim,fun a ha => (h (ssub (E.new_face a ha) hne)).elim⟩

/-- Two cofaces see a common point in the same way. -/
theorem kinds₂ {σ θ : X.K.faces} (hσ : σ.val ∉ P.state.S) (hne : σ.val ≠ τ.val) (hθ : θ.val ∉ P.state.S)
    (hne' : θ.val ≠ τ.val) {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val) (hx' : x ∈ simplex θ.val)
    (hy : X.chart σ x ∈ E.Adm σ) (hy' : X.chart θ x ∈ E.Adm θ) :
    ((X.chart σ x ∈ P.state.extAdm σ ∧ E.V σ =ᶠ[𝓝 (X.chart σ x)] P.state.extMap σ ∧
        ∀ a, E.pnt (Sum.inr a) ∈ simplex σ.val →
          ‖E.V σ (X.chart σ x)-E.val (Sum.inr a)‖ < ‖X.chart σ x-X.chart σ (E.pnt (Sum.inr a))‖) ∧
      (X.chart θ x ∈ P.state.extAdm θ ∧ E.V θ =ᶠ[𝓝 (X.chart θ x)] P.state.extMap θ)) ∨
    (∃ h h', X.chart σ x ∈ E.T σ h ∧ E.V σ =ᶠ[𝓝 (X.chart σ x)] E.Z.Vt (D.cof σ h) D.C ∧
      X.chart θ x ∈ E.T θ h' ∧ E.V θ =ᶠ[𝓝 (X.chart θ x)] E.Z.Vt (D.cof θ h') D.C) := by
  rcases E.kinds hσ hne hy with ⟨a1,a2,a3,a4⟩ | ⟨h,a1,a2,a3⟩
  · rcases E.kinds hθ hne' hy' with ⟨b1,b2,_,_⟩ | ⟨h',b1,b2,b3⟩
    · exact Or.inl ⟨⟨a1,a2,a4⟩,b1,b2⟩
    · have h := ssub (E.T_avoid h' hx' b1 σ hx) hne
      have h1 := a3 h
      rw [perp_norm_common h.subset h'.subset hx hx'] at h1
      exact absurd h1 (not_le.mpr b2)
  · have h' := ssub (E.T_avoid h hx a1 θ hx') hne'
    rcases E.kinds hθ hne' hy' with ⟨_,_,b3,_⟩ | ⟨h'',b1,_,b3⟩
    · have h1 := b3 h'
      rw [← perp_norm_common h.subset h'.subset hx hx'] at h1
      exact absurd h1 (not_le.mpr a2)
    · exact Or.inr ⟨h,h'',a1,a3,b1,b3⟩

theorem T_pair {σ : X.K.faces} (h : τ.val ⊂ σ.val) {y y' : PL.𝔼 n} (hy : y ∈ E.T σ h) (hy' : y' ∈ E.T σ h) :
    ‖E.V σ y-E.V σ y'‖ ≤ E.Z.c₁*‖y-y'‖ := by
  have hA := E.T_at h hy
  have hA' := E.T_at h hy'
  obtain ⟨h1,h2,_⟩ := hA.height D.hν
  obtain ⟨h1',h2',_⟩ := hA'.height D.hν
  have hn (z) (hz : E.Z.At (D.cof σ h) D.C z) : ‖(D.cof σ h).ang z‖ ≤ amp P.gap*⟪D.S.ν,stp D.C σ z⟫ := by
    rw [D.hν,stp_height]; exact (D.cof σ h).ang_le hz.base hz.inQ hz.inK hz.pos
  rw [E.T_val h hy,E.T_val h hy']
  refine E.Z.pair _ hA.core h1 h2 _ hA'.core h1' h2' _ _ (hn y hA) (hn y' hA') hy.2.2.2.2 hy'.2.2.2.2
    ‖y-y'‖ (stp_lip D.C h.subset y y') ?_
  rw [D.hgap]
  exact D.ang_lip σ h y y' (D.c₀_cl hy.2.1) (D.c₀_cl hy'.2.1) hA.inK hA'.inK hA.pos hA'.pos hy'.2.2.2.1

theorem mix_pair {σ : X.K.faces} (h : τ.val ⊂ σ.val) {y y' : PL.𝔼 n} (hy : y ∈ E.T σ h)
    (h1 : ‖X.perp τ σ y‖ ≤ E.r₁) (hy' : y' ∈ P.state.extAdm σ) (h2 : D.r₀ < ‖X.perp τ σ y'‖) :
    ‖E.V σ y-E.V σ y'‖ < ‖y-y'‖ := by
  have hσ := D.coface_notS h
  have hb := D.c₀_cl hy.2.1
  obtain ⟨h3,h4⟩ := D.axis_val h hb (foot_mem_plane h.subset y)
  have h5 := E.near σ h y (E.T_at h hy) hy.2.2.2.2 h1
  rw [← E.T_val h hy,← h4] at h5
  have h6 : E.V σ y' = P.state.extMap σ y' :=
    E.V_out fun hh => absurd (hh.1.trans E.r₁_lt) (not_lt.mpr h2.le)
  have h7 := D.c_short σ hσ _ h3 y' (P.state.extAdm_sub σ hσ hy')
  rw [h6]
  have h8 := norm_sub_le_norm_sub_add_norm_sub (E.V σ y)
    (P.state.extMap σ (X.chart σ (X.axPt τ (X.foot τ σ y)))) (P.state.extMap σ y')
  have h9 := norm_sub_le_norm_sub_add_norm_sub (X.chart σ (X.axPt τ (X.foot τ σ y))) y y'
  rw [norm_sub_rev _ y,D.sub_foot h] at h9
  have h10 : D.r₀-E.r₁ ≤ ‖y-y'‖ := by
    have e1 := perp_lip (τ := τ) (σ := σ) y' y
    have e2 := norm_sub_norm_le (X.perp τ σ y') (X.perp τ σ y)
    rw [norm_sub_rev y' y] at e1
    linarith
  have hc0 := D.c0 σ
  have hc1 := D.c1 σ
  have h11 := mul_le_mul_of_nonneg_left (h9.trans (add_le_add_left h1 _)) hc0
  have h12 := mul_le_mul_of_nonneg_left h10 (sub_nonneg.mpr hc1.le)
  have h13 := E.mix σ h
  have h14 := mul_le_mul_of_nonneg_right hc1.le E.r₁_pos.le
  have h15 := E.r₁_pos
  nlinarith

/-- The new maps are strictly short on the new admissible sets. -/
theorem pair {σ : X.K.faces} (hσ : σ.val ∉ P.state.S) {y y' : PL.𝔼 n} (hy : y ∈ E.Adm σ)
    (hy' : y' ∈ E.Adm σ) (hne : y ≠ y') : ‖E.V σ y-E.V σ y'‖ < ‖y-y'‖ := by
  have h0 : 0 < ‖y-y'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hold (z z') (h : z ∈ P.state.extAdm σ) (h' : z' ∈ P.state.extAdm σ) (h0 : 0 < ‖z-z'‖) :
      ‖P.state.extMap σ z-P.state.extMap σ z'‖ < ‖z-z'‖ :=
    (D.c_short σ hσ z (P.state.extAdm_sub σ hσ h) z' (P.state.extAdm_sub σ hσ h')).trans_lt
      (mul_lt_of_lt_one_left h0 (D.c1 σ))
  by_cases h : τ.val ⊂ σ.val
  · have kind (z) (hz : z ∈ E.Adm σ) : (z ∈ E.T σ h ∧ ‖X.perp τ σ z‖ < E.r₁) ∨
        (z ∈ E.T σ h ∧ z ∈ P.state.extAdm σ ∧ E.V σ z = P.state.extMap σ z) ∨
        (z ∈ P.state.extAdm σ ∧ D.r₀ < ‖X.perp τ σ z‖ ∧ E.V σ z = P.state.extMap σ z) := by
      rcases lt_or_ge ‖X.perp τ σ z‖ E.r₁ with h1 | h1
      · rcases (E.mem_Adm h).mp hz with ⟨_,h2⟩ | h2
        · exact absurd h1 (not_lt.mpr h2)
        · exact Or.inl ⟨h2,h1⟩
      · have hv : E.V σ z = P.state.extMap σ z := E.V_out fun hh => absurd hh.1 (not_lt.mpr h1)
        have hz' : z ∈ P.state.extAdm σ := by
          rcases (E.mem_Adm h).mp hz with ⟨h2,_⟩ | h2
          · exact h2
          · exact E.T_old h h2 h1
        rcases le_or_gt ‖X.perp τ σ z‖ D.r₀ with h3 | h3
        · exact Or.inr (Or.inl ⟨E.old_T h hz' h1 h3,hz',hv⟩)
        · exact Or.inr (Or.inr ⟨hz',h3,hv⟩)
    have hT (z z') (h1 : z ∈ E.T σ h) (h2 : z' ∈ E.T σ h) (h0 : 0 < ‖z-z'‖) :
        ‖E.V σ z-E.V σ z'‖ < ‖z-z'‖ :=
      (E.T_pair h h1 h2).trans_lt (mul_lt_of_lt_one_left h0 E.Z.c₁_lt)
    rcases kind y hy with ⟨a1,a2⟩ | ⟨a1,a2,a3⟩ | ⟨a1,a2,a3⟩
    · rcases kind y' hy' with ⟨b1,b2⟩ | ⟨b1,b2,b3⟩ | ⟨b1,b2,b3⟩
      · exact hT _ _ a1 b1 h0
      · exact hT _ _ a1 b1 h0
      · exact E.mix_pair h a1 a2.le b1 b2
    · rcases kind y' hy' with ⟨b1,b2⟩ | ⟨b1,b2,b3⟩ | ⟨b1,b2,b3⟩
      · exact hT _ _ a1 b1 h0
      · exact hT _ _ a1 b1 h0
      · rw [a3,b3]; exact hold _ _ a2 b1 h0
    · rcases kind y' hy' with ⟨b1,b2⟩ | ⟨b1,b2,b3⟩ | ⟨b1,b2,b3⟩
      · rw [norm_sub_rev,norm_sub_rev y y']; exact E.mix_pair h b1 b2.le a1 a2
      · rw [a3,b3]; exact hold _ _ a1 b2 h0
      · rw [a3,b3]; exact hold _ _ a1 b1 h0
  · rw [E.Adm_off h] at hy hy'
    rw [E.V_off h]
    exact hold _ _ hy hy' h0

include D in
theorem old_point {σ : X.K.faces} (hσ : σ.val ∉ P.state.S) {y : PL.𝔼 n} (hy : y ∈ P.state.extDom σ)
    (hp : τ.val ⊂ σ.val → X.perp τ σ y ≠ 0) (hi : y ∈ X.chart σ '' simplex σ.val) :
    (ContDiffAt ℝ 2 (P.state.extMap σ) y ∧ Function.Injective (fderiv ℝ (P.state.extMap σ) y)) ∧
      ∀ z, z ≠ 0 → ‖fderiv ℝ (P.state.extMap σ) y z‖ < ‖z‖ := by
  have hO := (P.state.extDom_open σ hσ).mem_nhds hy
  have hOr : regularExterior X (some τ.val) σ (P.state.extDom σ) ∈ 𝓝 y :=
    (regularExterior_isOpen X _ σ _ (P.state.extDom_open σ hσ)).mem_nhds (mem_regular hy hp)
  refine ⟨⟨(P.state.extMap_smooth σ hσ y (mem_regular hy hp)).contDiffAt hOr,
    P.state.extMap_imm σ hσ y (mem_imm hy hp hi)⟩,fun z hz => ?_⟩
  have hl : LipschitzOnWith ⟨D.c σ,D.c0 σ⟩ (P.state.extMap σ) (P.state.extDom σ) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [dist_eq_norm,dist_eq_norm]; exact D.c_short σ hσ x hx y hy
  have h1 := norm_fderiv_le_of_lipschitzOn ℝ hO hl
  exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg z))).trans_lt
    (mul_lt_of_lt_one_left (norm_pos_iff.mpr hz) (D.c1 σ))

/-- Regularity at new admissible points. -/
theorem point_data {σ : X.K.faces} (hσ : σ.val ∉ P.state.S) (hne : σ.val ≠ τ.val) {y : PL.𝔼 n}
    (hy : y ∈ E.Adm σ) : (ContDiffAt ℝ 2 (E.V σ) y ∧ Function.Injective (fderiv ℝ (E.V σ) y)) ∧
      ∀ z, z ≠ 0 → ‖fderiv ℝ (E.V σ) y z‖ < ‖z‖ := by
  rcases E.kinds hσ hne hy with ⟨h1,h2,h0,_⟩ | ⟨h,h1,_,h2⟩
  · obtain ⟨⟨h3,h4⟩,h5⟩ := old_point (D := D) hσ (P.state.extAdm_sub σ hσ h1)
      (fun hs => norm_pos_iff.mp (D.r₀_pos.trans_le (h0 hs))) ((adm_iff hσ).mp h1).2.1
    rw [h2.fderiv_eq]
    exact ⟨⟨h3.congr_of_eventuallyEq h2,h4⟩,h5⟩
  · have hA := E.T_at h h1
    have hg := hA.good D.hν h1.2.2.2.2
    obtain ⟨h3,h4⟩ := hA.short_inj D.hν E.r₁_pos D.lam_pos D.lam32 D.am0 D.am1 h1.2.2.2.2
    rw [h2.fderiv_eq]
    have h2le : (2 : WithTop ℕ∞) ≤ ∞ := by
      first | exact WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤) | simp | norm_num
    exact ⟨⟨((hA.smooth E.r₁_pos D.lam32 hg).of_le h2le).congr_of_eventuallyEq h2,h4⟩,h3⟩

/-- Points where the new map is under control. -/
def Zc (σ : X.K.faces) (y : PL.𝔼 n) : Prop :=
  (y ∈ P.state.extDom σ ∧ ¬(τ.val ⊂ σ.val ∧ ‖X.perp τ σ y‖ < E.r₁ ∧ X.foot τ σ y ∈ D.B₁)) ∨
  ∃ h, X.foot τ σ y ∈ D.B₁ ∧ 17/20*E.Z.R < ‖X.perp τ σ y‖ ∧ ‖X.perp τ σ y‖ < D.r₀ ∧
    (X.foot τ σ y,tdir τ σ y) ∈ (D.cof σ h).O

theorem zc_near {σ : X.K.faces} (hσ : σ.val ∉ P.state.S) {y : PL.𝔼 n} (hy : y ∈ E.Adm σ) :
    ∀ᶠ z in 𝓝 y, E.Zc σ z := by
  by_cases h : τ.val ⊂ σ.val
  · rcases E.cases h hy with ⟨h1,h2,_⟩ | ⟨_,_,_,h4⟩
    · have hO : IsOpen {z | E.r₁ < ‖X.perp τ σ z‖} := isOpen_lt continuous_const perp_continuous.norm
      filter_upwards [hO.mem_nhds (E.r₁_lt.trans_le h2),
        (P.state.extDom_open σ hσ).mem_nhds (P.state.extAdm_sub σ hσ h1)] with z hz hz'
      exact Or.inl ⟨hz',fun hh => absurd hh.2.1 (not_lt.mpr (le_of_lt hz))⟩
    · exact h4.mono fun z hz => Or.inr ⟨h,hz⟩
  · rw [E.Adm_off h] at hy
    filter_upwards [(P.state.extDom_open σ hσ).mem_nhds (P.state.extAdm_sub σ hσ hy)] with z hz
    exact Or.inl ⟨hz,fun hh => h hh.1⟩

/-- The new domains. -/
theorem exists_dom {σ : X.K.faces} (hσ : σ.val ∉ P.state.S) (hne : σ.val ≠ τ.val) :
    ∃ O : Set (PL.𝔼 n), IsOpen O ∧ E.Adm σ ⊆ O ∧
      (∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x ∈ O, ∀ y ∈ O, ‖E.V σ x-E.V σ y‖ ≤ c*‖x-y‖) ∧
      ∀ y ∈ O, (ContDiffAt ℝ 2 (E.V σ) y ∧ Function.Injective (fderiv ℝ (E.V σ) y)) ∧ E.Zc σ y := by
  let O : Set (PL.𝔼 n) := {y | ∀ᶠ z in 𝓝 y,
    (ContDiffAt ℝ 2 (E.V σ) z ∧ Function.Injective (fderiv ℝ (E.V σ) z)) ∧ E.Zc σ z}
  have hO : IsOpen O := isOpen_setOf_eventually_nhds
  have hsub : E.Adm σ ⊆ O := fun y hy => by
    obtain ⟨⟨h1,h2⟩,_⟩ := E.point_data hσ hne hy
    have e1 : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 (E.V σ) z := h1.eventually (by decide)
    have h3 : ContDiffAt ℝ 1 (fderiv ℝ (E.V σ)) y := h1.fderiv_right (by norm_num)
    have e2 : ∀ᶠ z in 𝓝 y, Function.Injective (fderiv ℝ (E.V σ) z) :=
      h3.continuousAt.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds h2)
    exact (e1.and e2).and (E.zc_near hσ hy)
  have hdiff : ContDiffOn ℝ 1 (E.V σ) O := fun y hy =>
    (hy.self_of_nhds.1.1.of_le (by norm_num)).contDiffWithinAt
  obtain ⟨O',h1,h2,h3,c,h4,h5,h6⟩ := short_near_compact (E.Adm_compact hσ) hO hsub hdiff
    (fun x hx y hy hxy => E.pair hσ hx hy hxy) (fun x hx => (E.point_data hσ hne hx).2)
  exact ⟨O',h1,h2,⟨c,h4,h5,h6⟩,fun y hy => (h3 hy).self_of_nhds⟩

theorem zc_out {σ : X.K.faces} {y : PL.𝔼 n} (hz : E.Zc σ y)
    (hn : ¬(τ.val ⊂ σ.val ∧ ‖X.perp τ σ y‖ < E.r₁ ∧ X.foot τ σ y ∈ D.B₁)) :
    y ∈ P.state.extDom σ ∧ E.V σ y = P.state.extMap σ y := by
  have hv : E.V σ y = P.state.extMap σ y := by
    by_cases h : τ.val ⊂ σ.val
    · exact E.V_out fun hh => hn ⟨h,hh⟩
    · rw [E.V_off h]
  rcases hz with h1 | ⟨h,h1,_,h3,h4⟩
  · exact ⟨h1.1,hv⟩
  · exact ⟨(E.Vt_eq h (D.B₁_cl h1) (not_lt.mp fun hh => hn ⟨h,hh,h1⟩) h3.le h4).1,hv⟩

theorem zc_in {σ : X.K.faces} {y : PL.𝔼 n} (hz : E.Zc σ y)
    (hn : τ.val ⊂ σ.val ∧ ‖X.perp τ σ y‖ < E.r₁ ∧ X.foot τ σ y ∈ D.B₁) :
    17/20*E.Z.R < ‖X.perp τ σ y‖ := by
  rcases hz with h1 | ⟨h,_,h2,_⟩
  · exact (h1.2 hn).elim
  · exact h2

/-- Being in the tube does not depend on the coface. -/
theorem tube_move {σ θ : X.K.faces} {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val) (hx' : x ∈ simplex θ.val)
    (hne : θ.val ≠ τ.val)
    (h : τ.val ⊂ σ.val ∧ ‖X.perp τ σ (X.chart σ x)‖ < E.r₁ ∧ X.foot τ σ (X.chart σ x) ∈ D.B₁) :
    τ.val ⊂ θ.val ∧ ‖X.perp τ θ (X.chart θ x)‖ < E.r₁ ∧ X.foot τ θ (X.chart θ x) ∈ D.B₁ := by
  have h1 := ssub (D.avoid σ h.1 x hx (D.B₁_cl h.2.2) (h.2.1.le.trans E.r₁_lt.le) θ hx') hne
  rw [← perp_norm_common h.1.subset h1.subset hx hx',← foot_common h.1.subset h1.subset hx hx']
  exact ⟨h1,h.2⟩

/-- The new maps agree on common faces. -/
theorem compat {σ θ : X.K.faces} (hσ : σ.val ∉ P.state.S) (hne : σ.val ≠ τ.val) (hθ : θ.val ∉ P.state.S)
    (hne' : θ.val ≠ τ.val) {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val) (hx' : x ∈ simplex θ.val)
    (h1 : E.Zc σ (X.chart σ x)) (h2 : E.Zc θ (X.chart θ x)) :
    E.V σ (X.chart σ x) = E.V θ (X.chart θ x) := by
  by_cases h : τ.val ⊂ σ.val ∧ ‖X.perp τ σ (X.chart σ x)‖ < E.r₁ ∧ X.foot τ σ (X.chart σ x) ∈ D.B₁
  · have h' := E.tube_move hx hx' hne' h
    rw [E.V_in h.1 h.2,E.V_in h'.1 h'.2]
    exact Final.Vt_common
      (E.at_of h.1 (mem_image_of_mem _ hx) (D.B₁_cl h.2.2) (E.zc_in h1 h).le (h.2.1.le.trans E.r₁_lt.le))
      (E.at_of h'.1 (mem_image_of_mem _ hx') (D.B₁_cl h'.2.2) (E.zc_in h2 h').le (h'.2.1.le.trans E.r₁_lt.le))
      hx hx'
  · have h' := fun hh => h (E.tube_move hx' hx hne hh)
    obtain ⟨a1,a2⟩ := E.zc_out h1 h
    obtain ⟨b1,b2⟩ := E.zc_out h2 h'
    rw [a2,b2]
    exact P.state.extMap_compat σ θ hσ hθ x hx hx' a1 b1

/-- Admissibility for all marks characterises the new admissible sets. -/
theorem Adm_of {σ : X.K.faces} (hσ : σ.val ∉ P.state.S) {y : PL.𝔼 n} (hz : E.Zc σ y)
    (hy : y ∈ X.chart σ '' simplex σ.val)
    (hm : ∀ j, E.pnt j ∈ simplex σ.val → ‖E.V σ y-E.val j‖ ≤ ‖y-X.chart σ (E.pnt j)‖) : y ∈ E.Adm σ := by
  by_cases h : τ.val ⊂ σ.val ∧ ‖X.perp τ σ y‖ < E.r₁ ∧ X.foot τ σ y ∈ D.B₁
  · obtain ⟨h1,h2,h3⟩ := h
    have hA := E.at_of h1 hy (D.B₁_cl h3) (E.zc_in hz ⟨h1,h2,h3⟩).le (h2.le.trans E.r₁_lt.le)
    have hok : E.Z.Ok (stp D.C σ y) ((D.cof σ h1).ang y) := (E.ok_iff h1 hA.pos).mpr fun j hj => by
      rw [← E.V_in h1 ⟨h2,h3⟩]; exact hm j (simplex_mono h1.subset hj)
    obtain ⟨g1,g2,_⟩ := hA.height D.hν
    have hn : ‖(D.cof σ h1).ang y‖ ≤ amp P.gap*⟪D.S.ν,stp D.C σ y⟫ := by
      rw [D.hν,stp_height]; exact (D.cof σ h1).ang_le hA.base hA.inQ hA.inK hA.pos
    have h4 := (E.Z.near _ hA.core g1 g2 _ hn hok).1
    have hft : D.C.ft (org X τ) (stp D.C σ y) = X.foot τ σ y := stp_ft D.C h1.subset y
    rw [hft] at h4
    exact (E.mem_Adm h1).mpr (Or.inr ⟨hy,subset_closure h4,hA.low,hA.high,hok⟩)
  · obtain ⟨h1,h2⟩ := E.zc_out hz h
    have h3 : y ∈ P.state.extAdm σ := (adm_iff hσ).mpr ⟨h1,hy,fun i hi => by
      rw [← h2]; exact hm (Sum.inl i) hi⟩
    by_cases hs : τ.val ⊂ σ.val
    · refine (E.mem_Adm hs).mpr (Or.inl ⟨h3,not_lt.mp fun hlt => h ⟨hs,hlt,?_⟩⟩)
      exact D.B₀_B₁ (D.near₀ σ hs y h3 (hlt.le.trans E.r₁_lt.le))
    · rw [E.Adm_off hs]; exact h3

/-- All marks are admissible. -/
theorem Adm_marks {σ : X.K.faces} (hσ : σ.val ∉ P.state.S) (hne : σ.val ≠ τ.val) {y : PL.𝔼 n}
    (hy : y ∈ E.Adm σ) (j : E.Ix) (hj : E.pnt j ∈ simplex σ.val) :
    ‖E.V σ y-E.val j‖ ≤ ‖y-X.chart σ (E.pnt j)‖ := by
  rcases E.kinds hσ hne hy with ⟨h1,h2,_,h3⟩ | ⟨h,h1,_,_⟩
  · rcases j with i | a
    · rw [h2.self_of_nhds]; exact ((adm_iff hσ).mp h1).2.2 i hj
    · exact (h3 a hj).le
  · exact E.T_marks h h1 j hj

/-- Traces on faces. -/
theorem trace {σ ρ : X.K.faces} (hσ : σ.val ∉ P.state.S) (hne : ρ.val ≠ τ.val)
    (hsub : ρ.val ⊆ σ.val) {x : PL.𝔼 X.m} (hx : x ∈ simplex ρ.val) :
    X.chart σ x ∈ E.Adm σ ↔ X.chart ρ x ∈ E.Adm ρ := by
  have hxs := simplex_mono hsub hx
  have hold := P.state.adm_face_trace σ ρ hσ hsub x hx
  by_cases h : τ.val ⊂ ρ.val
  · have hs : τ.val ⊂ σ.val := h.trans_subset hsub
    have e1 := foot_common hs.subset h.subset hxs hx
    have e2 := perp_norm_common hs.subset h.subset hxs hx
    have e3 := stp_common D.C hs.subset h.subset hxs hx
    rw [E.mem_Adm h,E.mem_Adm hs,hold,e2]
    refine or_congr Iff.rfl ?_
    have hT : (17/20*E.Z.R ≤ ‖X.perp τ ρ (X.chart ρ x)‖ ∧ X.foot τ ρ (X.chart ρ x) ∈ closure D.B₀) →
        (D.cof σ hs).ang (X.chart σ x) = (D.cof ρ h).ang (X.chart ρ x) := fun hh => by
      have hb := D.c₀_cl hh.2
      rw [← e1] at hb
      refine (D.cof σ hs).ang_common (D.cof ρ h) hxs hx (D.base₁ hb) (D.Q₁ σ hs hb) (D.Q₁ ρ h hb) ?_
      rw [← norm_pos_iff,e2]
      have := E.Z.hR
      exact lt_of_lt_of_le (by positivity) hh.1
    constructor
    · rintro ⟨_,h2,h3,h4,h5⟩
      rw [e1] at h2; rw [e2] at h3 h4
      rw [e3,hT ⟨h3,h2⟩] at h5
      exact ⟨mem_image_of_mem _ hx,h2,h3,h4,h5⟩
    · rintro ⟨_,h2,h3,h4,h5⟩
      refine ⟨mem_image_of_mem _ hxs,by rw [e1]; exact h2,by rw [e2]; exact h3,by rw [e2]; exact h4,?_⟩
      rw [e3,hT ⟨h3,h2⟩]; exact h5
  · have hns : ¬τ.val ⊆ ρ.val := fun hh => h (ssub hh hne)
    rw [E.Adm_off h]
    by_cases hs : τ.val ⊂ σ.val
    · rw [E.mem_Adm hs]
      constructor
      · rintro (h1 | h1)
        · exact hold.mp h1.1
        · exact (hns (E.T_avoid hs hxs h1 ρ hx)).elim
      · intro h1
        refine Or.inl ⟨hold.mpr h1,not_lt.mp fun hlt => hns ?_⟩
        exact D.avoid σ hs x hxs (D.B₁_cl (D.B₀_B₁ (D.near₀ σ hs _ (hold.mpr h1) (hlt.le.trans E.r₁_lt.le))))
          (hlt.le.trans E.r₁_lt.le) ρ hx
    · rw [E.Adm_off hs]; exact hold

/-- Marks off a face are strictly inactive at the points of the face. -/
theorem min_face {σ ρ : X.K.faces} (hσ : σ.val ∉ P.state.S) (hne : σ.val ≠ τ.val)
    (hsub : ρ.val ⊆ σ.val) {x : PL.𝔼 X.m} (hx : x ∈ simplex ρ.val) (hy : X.chart σ x ∈ E.Adm σ)
    (j : E.Ix) (hj : E.pnt j ∈ simplex σ.val) (hj' : E.pnt j ∉ simplex ρ.val) :
    ‖E.V σ (X.chart σ x)-E.val j‖ < ‖X.chart σ x-X.chart σ (E.pnt j)‖ := by
  have hxs := simplex_mono hsub hx
  rcases E.kinds hσ hne hy with ⟨h1,h2,_,h3⟩ | ⟨h,h1,_,_⟩
  · rcases j with i | a
    · rw [h2.self_of_nhds]
      exact contactDefect_neg_iff.mp (P.state.active_in_min_face σ ρ hσ hsub x hx h1 i hj hj')
    · exact h3 a hj
  · have h2 := E.T_avoid h hxs h1 ρ hx
    refine lt_of_le_of_ne (E.T_marks h h1 j hj) fun he => hj' ?_
    exact simplex_mono h2 (E.T_active h h1 j hj he)

/-- The barycentre stays strictly admissible. -/
theorem bary {σ : X.K.faces} (hσ : σ.val ∉ P.state.S) (hne : σ.val ≠ τ.val) :
    X.chart σ (faceBarycenter σ.val) ∈ E.Adm σ ∧ ∀ j, E.pnt j ∈ simplex σ.val →
      ‖E.V σ (X.chart σ (faceBarycenter σ.val))-E.val j‖ <
        ‖X.chart σ (faceBarycenter σ.val)-X.chart σ (E.pnt j)‖ := by
  obtain ⟨h1,h2,_⟩ := P.state.barycenter_strict_adm σ hσ
  have hb : faceBarycenter σ.val ∈ simplex σ.val := (P.state.barycenter_admissible σ hσ).1
  have h3 : X.chart σ (faceBarycenter σ.val) ∈ P.state.extAdm σ :=
    (adm_iff hσ).mpr ⟨h1,mem_image_of_mem _ hb,fun i hi => (contactDefect_neg_iff.mp (h2 i hi)).le⟩
  have h4 : X.chart σ (faceBarycenter σ.val) ∈ E.Adm σ := by
    by_cases h : τ.val ⊂ σ.val
    · exact (E.mem_Adm h).mpr (Or.inl ⟨h3,(E.r₁_lt.trans (D.bary₀ σ h)).le⟩)
    · rw [E.Adm_off h]; exact h3
  refine ⟨h4,fun j hj => ?_⟩
  rcases E.kinds hσ hne h4 with ⟨_,e2,_,e3⟩ | ⟨h,_,e2,_⟩
  · rcases j with i | a
    · rw [e2.self_of_nhds]; exact contactDefect_neg_iff.mp (h2 i hj)
    · exact e3 a hj
  · exact absurd (D.bary₀ σ h) (not_lt.mpr e2.le)

end Tube.Step
end PL
