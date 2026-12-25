module

public import TubeKinds
public import SeparationSequence

@[expose] public section

/-! For a sequence of steps with vanishing strip parameters the new maps do not identify
points which converge to one point, and they converge uniformly to the old map (§12). -/

noncomputable section
open Set Metric Topology Filter Geometry
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL
open StripSetup ConicalFaceState
variable {n N : ℕ} {X : Polyhedron n} {τ : X.K.faces} {st₀ : SkeletonState X N} {ζ tol : ℝ}
  {amp : ℝ → ℝ}

namespace Tube
variable {P : ConicalFaceState X st₀ τ.val τ.property ζ amp tol} {lam T : ℝ} {s : ℕ} {D : Tube P lam T s}

/-- A sequence of old joins has a limiting side. -/
theorem exists_old {E : ℕ → D.Step} {x : ℕ → X} {R : ℕ → PL.𝔼 N}
    (k : ∀ j, (E j).OldKind (x j).val (R j)) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ σ : X.K.faces,
      σ.val ∉ P.state.S ∧ σ.val ≠ τ.val ∧ (∀ j, (k (φ j)).σ = σ) ∧
      ∃ s : LimitSide P.state σ (x ∘ φ) (R ∘ φ), ∀ j, X.chart σ (s.y j) = (k (φ j)).J.y := by
  classical
  haveI : Finite X.K.faces := X.finite.to_subtype
  obtain ⟨σ₀,φ₁,hφ₁,hσ₀⟩ := finite_const_subseq fun j => (k j).σ
  have key (j) : ∃ J : MarkedJoin (fun i : P.state.faceMarks σ₀ => X.chart σ₀ (P.state.marks i.val).p)
      (fun i : P.state.faceMarks σ₀ => (P.state.marks i.val).q) (P.state.extMap σ₀),
      J.y = (k (φ₁ j)).J.y ∧ J.y ∈ P.state.extAdm σ₀ ∧ 0 < J.weight none ∧ (x (φ₁ j)).val ∈ simplex σ₀.val ∧
        J.point = X.chart σ₀ (x (φ₁ j)).val ∧ J.image = R (φ₁ j) := by
    have h1 : (k (φ₁ j)).σ = σ₀ := hσ₀ j
    obtain ⟨y₀,hy₀⟩ : ∃ y₀, y₀ = (k (φ₁ j)).J.y := ⟨_,rfl⟩
    have h2 : ∃ J : MarkedJoin (fun i : P.state.faceMarks (k (φ₁ j)).σ => X.chart (k (φ₁ j)).σ (P.state.marks i.val).p)
      (fun i : P.state.faceMarks (k (φ₁ j)).σ => (P.state.marks i.val).q) (P.state.extMap (k (φ₁ j)).σ),
      J.y = y₀ ∧ J.y ∈ P.state.extAdm (k (φ₁ j)).σ ∧ 0 < J.weight none ∧
        (x (φ₁ j)).val ∈ simplex (k (φ₁ j)).σ.val ∧
        J.point = X.chart (k (φ₁ j)).σ (x (φ₁ j)).val ∧ J.image = R (φ₁ j) :=
      ⟨(k (φ₁ j)).J,hy₀.symm,(k _).adm,(k _).pos,(k _).hx,(k _).point,(k _).image⟩
    rw [h1] at h2
    rw [← hy₀]; exact h2
  choose J hJy hJa hJw hJx hJp hJi using key
  have hσ : σ₀.val ∉ P.state.S := by rw [← hσ₀ 0]; exact (k _).hσ
  have hne : σ₀.val ≠ τ.val := by rw [← hσ₀ 0]; exact (k _).hne
  obtain ⟨φ₂,hφ₂,s,hs,_⟩ := exists_limitSide P.state σ₀ hσ (P.state.extAdm σ₀) (P.state.extAdm_compact σ₀ hσ)
    (fun y hy => ⟨((Step.adm_iff hσ).mp hy).2.1,((Step.adm_iff hσ).mp hy).1⟩)
    (fun _ => P.state.extMap σ₀) J hJa (by simp only [sub_self]; exact tendsto_const_nhds)
    (fun j => x (φ₁ j)) hJx hJp hJw
  exact ⟨φ₁ ∘ φ₂,hφ₁.comp hφ₂,σ₀,hσ,hne,fun j => hσ₀ _,s.congr fun j => hJi _,fun j => (hs j).trans (hJy _)⟩

/-- The heights vanish in the limit. -/
theorem heights {E : ℕ → D.Step} (hr : Tendsto (fun j => (E j).r₁) atTop (𝓝 0)) {x : ℕ → PL.𝔼 X.m}
    {R : ℕ → PL.𝔼 N} {sx : ℕ → PL.𝔼 τ.val.card} (k : ∀ j, (E j).Kd (x j) (R j) (sx j))
    (hk : ∀ j, Step.hgt (k j) ≤ (E j).r₁) : Tendsto (fun j => Step.hgt (k j)) atTop (𝓝 0) :=
  squeeze_zero (fun j => Step.hgt_nonneg (k j)) hk hr

variable {E : ℕ → D.Step} (hr : Tendsto (fun j => (E j).r₁) atTop (𝓝 0))
  (hcf : ∃ σ : X.K.faces, τ.val ⊂ σ.val)

include hr hcf in
/-- The limit of the joins near the face. -/
theorem kd_limit {x : ℕ → X} {R : ℕ → PL.𝔼 N} {sx : ℕ → PL.𝔼 τ.val.card}
    (k : ∀ j, (E j).Kd (x j).val (R j) (sx j)) (hk : Tendsto (fun j => Step.hgt (k j)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ s₁ : LimitSide P.state τ (x ∘ φ) (R ∘ φ),
      X.chart τ s₁.G.y.val ∈ closure D.B₁ ∧
      ∀ ρ > 0, ∀ᶠ j in atTop, Nonempty (Grp D.S (D.ax (X.chart τ s₁.G.y.val)) ρ (sx (φ j))) := by
  obtain ⟨Cx,hC0,hCx⟩ := X.exists_chart_lower
  choose r hr1 using fun j => Step.Kd.rep hcf hCx (k j)
  exact D.exists_limit hr hcf hC0 hCx r (hk.congr fun j => (hr1 j).symm)

include hr hcf in
/-- Two joins near the face with equal values. -/
theorem tube_tube (hδ : Tendsto (fun j => (E j).δ) atTop (𝓝 0)) {κm : ℝ} (hκ : ∀ j, (E j).κb ≤ κm)
    {x x' : ℕ → X} {R : ℕ → PL.𝔼 N} {sx sx' : ℕ → PL.𝔼 τ.val.card}
    (k : ∀ j, (E j).Kd (x j).val (R j) (sx j)) (k' : ∀ j, (E j).Kd (x' j).val (R j) (sx' j))
    (hk : Tendsto (fun j => Step.hgt (k j)) atTop (𝓝 0))
    (hk' : Tendsto (fun j => Step.hgt (k' j)) atTop (𝓝 0)) {z : X} (hx : Tendsto x atTop (𝓝 z))
    (hx' : Tendsto x' atTop (𝓝 z)) : ∃ j, x j = x' j := by
  obtain ⟨φ,hφ,s,hB,hG⟩ := kd_limit hr hcf k hk
  have hφ' := hφ.tendsto_atTop
  obtain ⟨ψ,hψ,s',_,hG'⟩ := kd_limit (E := fun j => E (φ j)) (hr.comp hφ') hcf (fun j => k' (φ j)) (hk'.comp hφ')
  have hψ' := hψ.tendsto_atTop
  obtain ⟨_,_,hyy,_⟩ := (s.comp ψ hψ').normalize_any s' z ((hx.comp hφ').comp hψ') ((hx'.comp hφ').comp hψ')
  have hyy : s.G.y = s'.G.y := hyy
  obtain ⟨ρ,hρ,H⟩ := D.exists_radius κm s.G.y_adm hB (chart_mem_plane s.G.y_face)
  rw [← hyy] at hG'
  have h1 := hψ'.eventually (hG ρ hρ)
  have h3 := (hδ.comp (hφ'.comp hψ')).eventually_lt_const hρ
  obtain ⟨j,a1,a2,a3⟩ := (h1.and ((hG' ρ hρ).and h3)).exists
  exact ⟨φ (ψ j),Subtype.ext (H (E (φ (ψ j))) (le_of_lt a3) (hκ _) _ _ _ _ _ (k _) (k' _) a1 a2)⟩

include hr hcf in
/-- A join near the face and an old join with equal values. -/
theorem tube_old (hδ : Tendsto (fun j => (E j).δ) atTop (𝓝 0)) {κm : ℝ} (hκ : ∀ j, (E j).κb ≤ κm)
    {x x' : ℕ → X} {R : ℕ → PL.𝔼 N} {sx : ℕ → PL.𝔼 τ.val.card}
    (k : ∀ j, (E j).Kd (x j).val (R j) (sx j)) (k' : ∀ j, (E j).OldKind (x' j).val (R j))
    (hk : Tendsto (fun j => Step.hgt (k j)) atTop (𝓝 0)) {z : X} (hx : Tendsto x atTop (𝓝 z))
    (hx' : Tendsto x' atTop (𝓝 z)) : ∃ j, x j = x' j := by
  obtain ⟨φ,hφ,σ,hσ,hne,hσj,s',hs'⟩ := exists_old k'
  have hφ' := hφ.tendsto_atTop
  obtain ⟨ψ,hψ,s,_,_⟩ := kd_limit (E := fun j => E (φ j)) (hr.comp hφ') hcf (fun j => k (φ j)) (hk.comp hφ')
  have hψ' := hψ.tendsto_atTop
  obtain ⟨_,_,hyy,_⟩ := s.normalize_any (s'.comp ψ hψ') z ((hx.comp hφ').comp hψ') ((hx'.comp hφ').comp hψ')
  have hyy : s.G.y.val = s'.G.y.val := congrArg Subtype.val hyy
  have h1 : s'.G.y.val ∈ simplex τ.val := by rw [← hyy]; exact s.G.y_face
  obtain ⟨ρ,hρ1,hρ2,hρ3⟩ := X.exists_inter_face τ σ _ h1 s'.G.y_face
  have h2 := hρ3 _ h1 s'.G.y_face
  have hτσ : τ.val ⊆ σ.val := by
    by_cases he : ρ.val = τ.val
    · rw [← he]; exact hρ2
    · have h3 := D.bdry ρ.val (Finset.ssubset_iff_subset_ne.mpr ⟨hρ1,he⟩) ρ.property
      exact (P.state.extAdm_disjoint_S σ hσ _ s'.G.y_face s'.G.y_adm _ h3 h2).elim
  have hss : τ.val ⊂ σ.val := Finset.ssubset_iff_subset_ne.mpr ⟨hτσ,hne.symm⟩
  have h4 : Tendsto (fun j => ‖X.perp τ σ (k' (φ j)).J.y‖) atTop (𝓝 0) := by
    have h5 := ((perp_continuous (X := X) (τ := τ) (σ := σ)).norm.tendsto _).comp
      (((X.chart_continuous σ).tendsto _).comp s'.hy)
    have h6 : ‖X.perp τ σ (X.chart σ s'.G.y.val)‖ = 0 := by rw [perp_axis h1,norm_zero]
    rw [← h6]
    exact h5.congr fun j => by
      change ‖X.perp τ σ (X.chart σ (s'.y j))‖ = _
      rw [hs' j]
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h4.eventually_lt_const D.r₀_pos)
  have key (j) : ∃ (sx' : PL.𝔼 τ.val.card) (k'' : (E (φ (j+M))).TubeKind (x' (φ (j+M))).val (R (φ (j+M))) sx'),
      ‖X.perp τ k''.σ (X.chart k''.σ k''.p)‖ = ‖X.perp τ σ (k' (φ (j+M))).J.y‖ := by
    have e : (k' (φ (j+M))).σ = σ := hσj (j+M)
    have e' (y : PL.𝔼 n) : ‖X.perp τ (k' (φ (j+M))).σ y‖ = ‖X.perp τ σ y‖ := by rw [e]
    have h6 := hM (j+M) (Nat.le_add_left _ _)
    obtain ⟨sx',k'',h7⟩ := (k' (φ (j+M))).toTube (by rw [e]; exact hss) (by rw [e']; exact h6.le)
    exact ⟨sx',k'',by rw [h7,e']⟩
  choose sx' k'' h7 using key
  have hT : Tendsto (fun j => φ (j+M)) atTop atTop := hφ'.comp (tendsto_add_atTop_nat M)
  obtain ⟨j,hj⟩ := tube_tube (E := fun j => E (φ (j+M))) (hr.comp hT) hcf (hδ.comp hT) (κm := κm)
    (fun j => hκ _) (x := fun j => x (φ (j+M))) (x' := fun j => x' (φ (j+M))) (fun j => k (φ (j+M)))
    (fun j => Sum.inl (k'' j)) (hk.comp hT)
    ((h4.comp (tendsto_add_atTop_nat M)).congr fun j => (h7 j).symm) (hx.comp hT) (hx'.comp hT)
  exact ⟨_,hj⟩

include hr hcf in
/-- A join near the face and a point of a processed face have different values. -/
theorem tube_proc {x v : ℕ → X} {R : ℕ → PL.𝔼 N} {sx : ℕ → PL.𝔼 τ.val.card}
    (k : ∀ j, (E j).Kd (x j).val (R j) (sx j)) (hk : Tendsto (fun j => Step.hgt (k j)) atTop (𝓝 0))
    (h : ∀ j, P.state.P (v j) = R j ∧ ∃ χ ∈ P.state.S, (v j).val ∈ simplex χ) {z : X}
    (hx : Tendsto x atTop (𝓝 z)) (hv : Tendsto v atTop (𝓝 z)) : False := by
  haveI : Finite X.K.faces := X.finite.to_subtype
  obtain ⟨φ,hφ,s,_,_⟩ := kd_limit hr hcf k hk
  have hφ' := hφ.tendsto_atTop
  choose hval χ hχ hvχ using h
  obtain ⟨χ₀,ψ,hψ,hc⟩ := finite_const_subseq fun j => (⟨χ (φ j),P.state.S_sub _ (hχ _)⟩ : X.K.faces)
  have hψ' := hψ.tendsto_atTop
  have hc' (j) : χ (φ (ψ j)) = χ₀.val := congrArg Subtype.val (hc j)
  exact (s.comp ψ hψ').no_processed χ₀ (by rw [← hc' 0]; exact hχ _) (fun j => v (φ (ψ j)))
    (fun j => by rw [← hc' j]; exact hvχ _) (fun j => hval _) z ((hx.comp hφ').comp hψ') ((hv.comp hφ').comp hψ')

set_option maxHeartbeats 1000000 in
include hr hcf in
/-- **Late maps do not identify close points.** -/
theorem noncollision (hδ : Tendsto (fun j => (E j).δ) atTop (𝓝 0)) {κm : ℝ} (hκ : ∀ j, (E j).κb ≤ κm)
    (P' : ℕ → X → PL.𝔼 N) (hP : ∀ᶠ j in atTop, ∀ x, (E j).KindAt (P' j) x) (k : ℕ → ℕ)
    (hk : Tendsto k atTop atTop) (u v : ℕ → X) (z : X) (hu : Tendsto u atTop (𝓝 z)) (hv : Tendsto v atTop (𝓝 z))
    (hcol : ∀ i, u i ≠ v i ∧ P' (k i) (u i) = P' (k i) (v i)) : False := by
  have hPk := hk.eventually hP
  let TK (i : ℕ) (x : X) : Prop := ∃ (sx : PL.𝔼 τ.val.card) (kk : (E (k i)).Kd x.val (P' (k i) x) sx),
    Step.hgt kk ≤ (E (k i)).r₁
  have hrare : ∀ (u v : ℕ → X), Tendsto u atTop (𝓝 z) → Tendsto v atTop (𝓝 z) →
      (∀ i, u i ≠ v i ∧ P' (k i) (u i) = P' (k i) (v i)) → ¬ ∃ᶠ i in atTop, TK i (u i) := by
    intro u v hu hv hcol hfr
    have h2 : ∃ᶠ i in atTop, (TK i (u i) ∧ P' (k i) (v i) = P.state.P (v i) ∧ ∃ χ ∈ P.state.S, (v i).val ∈ simplex χ) ∨
        (TK i (u i) ∧ Nonempty ((E (k i)).OldKind (v i).val (P' (k i) (v i)))) ∨ (TK i (u i) ∧ TK i (v i)) := by
      refine (hfr.and_eventually hPk).mono fun i hi => ?_
      rcases hi.2 (v i) with h | h | h
      · exact Or.inl ⟨hi.1,h⟩
      · exact Or.inr (Or.inl ⟨hi.1,h⟩)
      · exact Or.inr (Or.inr ⟨hi.1,h⟩)
    rw [frequently_or_distrib,frequently_or_distrib] at h2
    rcases h2 with h | h | h
    · obtain ⟨φ,hφ,h⟩ := extraction_of_frequently_atTop h
      have hφ' := hφ.tendsto_atTop
      choose sx kk hkk using fun i => (h i).1
      have hr' : Tendsto (fun i => (E (k (φ i))).r₁) atTop (𝓝 0) := hr.comp (hk.comp hφ')
      exact tube_proc (E := fun i => E (k (φ i))) hr' hcf (x := fun i => u (φ i)) (v := fun i => v (φ i))
        (R := fun i => P' (k (φ i)) (u (φ i))) kk (heights (E := fun i => E (k (φ i))) hr' kk hkk)
        (fun i => ⟨((hcol (φ i)).2.trans (h i).2.1).symm,(h i).2.2⟩) (hu.comp hφ') (hv.comp hφ')
    · obtain ⟨φ,hφ,h⟩ := extraction_of_frequently_atTop h
      have hφ' := hφ.tendsto_atTop
      choose sx kk hkk using fun i => (h i).1
      have h3 (i) : Nonempty ((E (k (φ i))).OldKind (v (φ i)).val (P' (k (φ i)) (u (φ i)))) := by
        rw [(hcol (φ i)).2]; exact (h i).2
      have hr' : Tendsto (fun i => (E (k (φ i))).r₁) atTop (𝓝 0) := hr.comp (hk.comp hφ')
      obtain ⟨j,hj⟩ := tube_old (E := fun i => E (k (φ i))) hr' hcf (hδ.comp (hk.comp hφ')) (κm := κm)
        (fun i => hκ _) (x := fun i => u (φ i)) (x' := fun i => v (φ i)) (R := fun i => P' (k (φ i)) (u (φ i)))
        kk (fun i => (h3 i).some) (heights (E := fun i => E (k (φ i))) hr' kk hkk) (hu.comp hφ') (hv.comp hφ')
      exact (hcol _).1 hj
    · obtain ⟨φ,hφ,h⟩ := extraction_of_frequently_atTop h
      have hφ' := hφ.tendsto_atTop
      choose sx kk hkk using fun i => (h i).1
      have h3 (i) : ∃ (sx : PL.𝔼 τ.val.card) (kk : (E (k (φ i))).Kd (v (φ i)).val (P' (k (φ i)) (u (φ i))) sx),
          Step.hgt kk ≤ (E (k (φ i))).r₁ := by
        rw [(hcol (φ i)).2]; exact (h i).2
      choose sx' kk' hkk' using h3
      have hr' : Tendsto (fun i => (E (k (φ i))).r₁) atTop (𝓝 0) := hr.comp (hk.comp hφ')
      obtain ⟨j,hj⟩ := tube_tube (E := fun i => E (k (φ i))) hr' hcf (hδ.comp (hk.comp hφ')) (κm := κm)
        (fun i => hκ _) (x := fun i => u (φ i)) (x' := fun i => v (φ i)) (R := fun i => P' (k (φ i)) (u (φ i)))
        kk kk' (heights (E := fun i => E (k (φ i))) hr' kk hkk) (heights (E := fun i => E (k (φ i))) hr' kk' hkk')
        (hu.comp hφ') (hv.comp hφ')
      exact (hcol _).1 hj
  have hu' := not_frequently.mp (hrare u v hu hv hcol)
  have hv' := not_frequently.mp (hrare v u hv hu fun i => ⟨(hcol i).1.symm,(hcol i).2.symm⟩)
  have hval (i) (x : X) (h : (E (k i)).KindAt (P' (k i)) x) (hn : ¬TK i x) : P' (k i) x = P.state.P x := by
    rcases h with h | h | h
    · exact h.1
    · exact h.some.val x.property
    · exact (hn h).elim
  obtain ⟨O,hO,hzO,hinj⟩ := P.state.P_locInj z
  obtain ⟨i,hc,h1,h2,h3,h4⟩ := (hPk.and (hu'.and (hv'.and
    ((hu.eventually (hO.mem_nhds hzO)).and (hv.eventually (hO.mem_nhds hzO)))))).exists
  have e1 := hval i (u i) (hc (u i)) h1
  have e2 := hval i (v i) (hc (v i)) h2
  exact (hcol i).1 (hinj h3 h4 (e1.symm.trans ((hcol i).2.trans e2)))

set_option maxHeartbeats 1000000 in
include hr hcf in
/-- Late maps are uniformly close to the old map. -/
theorem eventually_close (P' : ℕ → X → PL.𝔼 N) (hP : ∀ᶠ j in atTop, ∀ x, (E j).KindAt (P' j) x) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ x, dist (P' j x) (P.state.P x) < ε := by
  by_contra hn
  rw [not_eventually] at hn
  have h1 : ∃ᶠ j in atTop, ∃ x : X, (∃ (sx : PL.𝔼 τ.val.card) (k : (E j).Kd x.val (P' j x) sx),
      Step.hgt k ≤ (E j).r₁) ∧ ε ≤ dist (P' j x) (P.state.P x) := by
    refine (hn.and_eventually hP).mono fun j hj => ?_
    obtain ⟨x,hx⟩ := not_forall.mp hj.1
    refine ⟨x,?_,not_lt.mp hx⟩
    rcases hj.2 x with h | h | h
    · exact absurd (by rw [h.1,dist_self]; exact hε) hx
    · have e : P' j x = P.state.P x := h.some.val x.property
      exact absurd (by rw [e,dist_self]; exact hε) hx
    · exact h
  obtain ⟨φ,hφ,h⟩ := extraction_of_frequently_atTop h1
  have hφ' := hφ.tendsto_atTop
  choose x hx hd using h
  choose sx k hk using hx
  obtain ⟨z,_,ψ,hψ,hz⟩ := (isCompact_univ (X := X)).tendsto_subseq (x := x) fun _ => mem_univ _
  have hψ' := hψ.tendsto_atTop
  have hr' : Tendsto (fun i => (E (φ (ψ i))).r₁) atTop (𝓝 0) := hr.comp (hφ'.comp hψ')
  obtain ⟨χ,hχ,s,_,_⟩ := kd_limit (E := fun i => E (φ (ψ i))) hr' hcf (x := fun i => x (ψ i))
    (R := fun i => P' (φ (ψ i)) (x (ψ i))) (fun i => k (ψ i))
    (heights (E := fun i => E (φ (ψ i))) hr' (fun i => k (ψ i)) fun i => hk _)
  have hχ' := hχ.tendsto_atTop
  have hz' : Tendsto ((fun i => x (ψ i)) ∘ χ) atTop (𝓝 z) := hz.comp hχ'
  have h2 := s.value hz'
  have h3 := (P.state.P.continuous.tendsto z).comp hz'
  have h4 := h2.dist h3
  rw [dist_self] at h4
  obtain ⟨j,hj⟩ := (h4.eventually_lt_const hε).exists
  exact absurd hj (not_lt.mpr (hd _))

end Tube
end PL
