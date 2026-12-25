module

public import TubeSmall

@[expose] public section

/-! Existence of the tube around a prepared face and of arbitrarily fine steps in it. -/

noncomputable section
open Set Metric Topology Filter Geometry
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL
open StripSetup ConicalFaceState
variable {n N : ℕ} {X : Polyhedron n} {τ : X.K.faces} {st₀ : SkeletonState X N} {ζ tol : ℝ}
  {amp : ℝ → ℝ} {P : ConicalFaceState X st₀ τ.val τ.property ζ amp tol} {lam T : ℝ} {s : ℕ}

/-- The finished strip maps exist in the tube. -/
def Tube.Ready (D : Tube P lam T s) : Prop := ∀ Λ, 1 ≤ Λ → ∀ r₁, 0 < r₁ → r₁ ≤ D.r₀ → ∀ δ > 0,
  Nonempty (Final D.k D.f D.fr D.O₀ (amp P.gap) Λ D.r₀ r₁ δ)

theorem ev_pick {p : ℝ → Prop} (h : ∀ᶠ r in 𝓝[>] (0:ℝ), p r) : ∃ r, 0 < r ∧ p r := by
  obtain ⟨r,h1,h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨r,h2,h1⟩

/-- A statement about the cofaces which holds for small radii. -/
theorem ev_coface [Finite X.K.faces] {p : (σ : X.K.faces) → τ.val ⊂ σ.val → ℝ → Prop}
    (h : ∀ σ h, ∀ᶠ r in 𝓝[>] (0:ℝ), p σ h r) : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ σ h, p σ h r := by
  refine eventually_all.mpr fun σ => ?_
  by_cases hσ : τ.val ⊂ σ.val
  · filter_upwards [h σ hσ] with r hr _ using hr
  · exact Eventually.of_forall fun r h' => absurd h' hσ

set_option maxHeartbeats 2000000 in
/-- **The tube exists.** -/
theorem exists_tube (hP : P.OpenForm) (hτ : τ.val ∉ P.state.S)
    (hbdry : ∀ η, η ⊂ τ.val → η ∈ X.K.faces → η ∈ P.state.S) (hcf : ∃ σ : X.K.faces, τ.val ⊂ σ.val)
    (C : StripCoord τ.val.card (X.axSub τ τ)) (S : StripSetup τ.val.card N (P.state.faceMarks τ))
    (hp : S.p = P.mp C) (hq : S.q = P.mq) (hF : S.F = P.G C) (hA : S.A = P.axis C) (hΩ : S.Ω ⊆ P.dom C)
    (hν : S.ν = C.ν) (hgap : S.gap = P.gap) (hm : S.m = P.state.maxActiveMarks)
    (k : Kernel τ.val.card) (f : S.Family lam T s) (hlam : 0 < lam) (hlam' : 512*lam ≤ 1) (hT : 0 < T)
    (hT' : 4*Real.sqrt (2*T) ≤ 1/64) (hηT : S.η^2 ≤ T) (ham0 : 0 ≤ amp P.gap)
    (ham48 : 48*amp P.gap ≤ P.gap) (hK1 : ampK*amp P.gap ≤ P.gap/8) (hK2 : ampK*amp P.gap ≤ 2*lam/16)
    (hst : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ 1/2 → ε ≤ ε₀ → Nonempty (Stage k f ε)) :
    ∃ D : Tube P lam T s, D.Ready ∧ ∃ e : MaximalExteriorFamily τ P.state, e.D ⊆ D.B₀ := by
  classical
  haveI : Finite X.K.faces := X.finite.to_subtype
  have hg := P.gap_pos
  have hg1 : P.gap ≤ 1 := P.gap_le_one C hτ
  have hcof (σ : X.K.faces) (h : τ.val ⊂ σ.val) : Nonempty (P.Cof σ) := P.exists_cof hP h
  let cof : ∀ σ : X.K.faces, τ.val ⊂ σ.val → P.Cof σ := fun σ h => (hcof σ h).some
  obtain ⟨c,β,hβc,hβ0,hβν,hβface,hcpos⟩ := P.exists_beta hτ hbdry C
  -- the neighbourhoods of the admissible set
  have hballs : IsOpen (⋃ t ∈ f.cen, ball t.1 (f.ρs t/2)) := isOpen_biUnion fun t _ => isOpen_ball
  have hpt : Continuous fun s : PL.𝔼 n => C.pt (org X τ) s 0 :=
    C.pt_continuous.comp (continuous_id.prodMk continuous_const)
  have hU₁ : IsOpen (⋂ σ : X.K.faces, ⋂ h : τ.val ⊂ σ.val, (cof σ h).Q) :=
    isOpen_iInter_of_finite fun σ => isOpen_iInter_of_finite fun h => (cof σ h).cone.isOpen
  have hU₂ : IsOpen (⋂ i, {s : PL.𝔼 n | 0 < c i (X.axPt τ s)}) := isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const ((c i).continuous_of_finiteDimensional.comp axPt_continuous)
  have hU₃ : IsOpen {s : PL.𝔼 n | C.pt (org X τ) s 0 ∈ ⋃ t ∈ f.cen, ball t.1 (f.ρs t/2)} :=
    hballs.preimage hpt
  have hU₄ : IsOpen (⋂ χ ∈ P.state.S, {s : PL.𝔼 n | X.axPt τ s ∉ simplex χ}) :=
    isOpen_biInter_finset fun χ _ =>
      ((χ.finite_toSet.isCompact_convexHull ℝ).isClosed.preimage axPt_continuous).isOpen_compl
  obtain ⟨B₀,B₁,hB₀,hB₁,hKB,hcl,hcpt,hsub,hax⟩ := exists_nested (P.state.extAdm_compact τ hτ)
    ((((P.base_open.inter hU₁).inter hU₂).inter hU₃).inter hU₄) (fun s hs => by
      obtain ⟨h1,h2,h3⟩ := P.adm_axPt hτ hs
      refine ⟨⟨⟨⟨P.adm_sub_base hs,?_⟩,?_⟩,?_⟩,?_⟩
      · refine mem_iInter.mpr fun σ => mem_iInter.mpr fun h => ?_
        have h4 := (cof σ h).cone.inner _ h2 fun ρ hρ hρτ => h3 ρ (hbdry ρ hρτ hρ)
        rwa [chart_axPt h1] at h4
      · exact mem_iInter.mpr fun i => hcpos s hs i
      · refine f.cover ?_
        rw [hA]
        refine ⟨C.height_pt _ _,?_⟩
        have h4 : C.ft (org X τ) (C.pt (org X τ) s 0) = s := C.ft_pt h1 0
        rw [h4]; exact hs
      · exact mem_iInter₂.mpr h3) (fun s hs => (P.adm_axPt hτ hs).1) axPlane_convex
  have hbase : closure B₁ ⊆ P.base := fun s hs => (hsub hs).1.1.1.1
  have hQ (σ h) : closure B₁ ⊆ (cof σ h).Q := fun s hs =>
    mem_iInter.mp (mem_iInter.mp (hsub hs).1.1.1.2 σ) h
  have hoff : ∀ s ∈ closure B₁, s ∈ X.axPlane τ → ∀ χ ∈ P.state.S, X.axPt τ s ∉ simplex χ :=
    fun s hs _ χ hχ => mem_iInter₂.mp (hsub hs).2 χ hχ
  have hin : ∀ s ∈ closure B₁, s ∈ X.axPlane τ → X.axPt τ s ∈ simplex τ.val := fun s hs hsp => by
    obtain ⟨σ,h⟩ := hcf
    exact (cof σ h).cone.axis s (hQ σ h hs) hsp
  -- the slab
  obtain ⟨h₀,hh₀,hslab⟩ := exists_height C (org X τ) hcpt hballs fun s hs => (hsub hs).1.2
  let O₀ : Set (PL.𝔼 τ.val.card) := {W | C.ft (org X τ) W ∈ B₀ ∧ |⟪C.ν,W⟫| < h₀}
  have hcν : Continuous fun W : PL.𝔼 τ.val.card => |⟪C.ν,W⟫| := (continuous_const.inner continuous_id).abs
  have hcf : Continuous fun W : PL.𝔼 τ.val.card => C.ft (org X τ) W := C.ft_continuous
  have hO₀ : IsOpen O₀ := (hB₀.preimage hcf).inter (isOpen_lt hcν continuous_const)
  have hAO : S.A ⊆ O₀ := fun W hW => by
    rw [hA] at hW
    refine ⟨hKB hW.2,?_⟩
    rw [hW.1,abs_zero]; exact hh₀
  obtain ⟨rf,hrf,_,hfin⟩ := f.exists_final k (P.stripFrame C S hF hΩ) hT hηT hlam (by linarith) ham0
    (by linarith) (by rw [hgap]; exact hK1) hK2 hst hO₀ hAO
  -- the lower bound of the coordinates
  haveI : Nonempty τ.val := (X.K.nonempty_of_mem_faces τ.property).to_subtype
  have hlow (i) : ∃ m > 0, ∀ s ∈ closure B₁, m ≤ c i (X.axPt τ s) := exists_pos_lower hcpt
    ((c i).continuous_of_finiteDimensional.comp axPt_continuous).continuousOn
    fun s hs => mem_iInter.mp (hsub hs).1.1.2 i
  choose ml hml0 hml using hlow
  obtain ⟨i₀,hi₀⟩ := Finite.exists_min ml
  -- strict contraction of the old maps
  have hc (σ : X.K.faces) : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ (σ.val ∉ P.state.S → ∀ x ∈ P.state.extDom σ,
      ∀ y ∈ P.state.extDom σ, ‖P.state.extMap σ x-P.state.extMap σ y‖ ≤ c*‖x-y‖) := by
    by_cases h : σ.val ∈ P.state.S
    · exact ⟨0,le_rfl,one_pos,fun h' => absurd h h'⟩
    · obtain ⟨c,h1,h2,h3⟩ := P.state.extMap_strict_short σ h
      refine ⟨c,h1,h2,fun _ x hx y hy => ?_⟩
      have := h3 x hx y hy
      rwa [dist_eq_norm,dist_eq_norm] at this
  choose cs hcs0 hcs1 hcs using hc
  -- the radius
  have e1 : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ σ h, ∀ s ∈ closure B₁, s ∈ X.axPlane τ → ∀ p ∈ (cof σ h).K, ‖p‖ ≤ r →
      ∃ x ∈ simplex σ.val, X.chart σ x = X.chart σ (X.axPt τ s)+p := ev_coface fun σ h => by
    obtain ⟨ρ,hρ,h1⟩ := (cof σ h).cone.enter _ (hQ σ h) hcpt
    filter_upwards [small_lt hρ] with r hr s hs hsp p hp' hpr using h1 s hs hsp p hp' (hpr.trans hr.le)
  have e2 : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ σ (_ : τ.val ⊂ σ.val), ∀ y ∈ P.state.extAdm σ, ‖X.perp τ σ y‖ ≤ r →
      X.foot τ σ y ∈ B₀ := ev_coface fun σ h => by
    obtain ⟨ρ,hρ,h1⟩ := exists_near_foot P.state h (P.state.coface_not_mem_ax hτ h.subset) hB₀ hKB
    filter_upwards [small_lt hρ] with r hr y hy hyr using h1 y hy (hyr.trans_lt hr)
  have e3 : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ σ (_ : τ.val ⊂ σ.val), ∀ x ∈ simplex σ.val,
      X.foot τ σ (X.chart σ x) ∈ closure B₁ → ‖X.perp τ σ (X.chart σ x)‖ ≤ r →
        ∀ θ : X.K.faces, x ∈ simplex θ.val → τ.val ⊆ θ.val := ev_coface fun σ h => by
    choose ρ hρ h1 using exists_avoid P.state.S hbdry h hcpt hoff
    filter_upwards [eventually_all.mpr fun θ => small_lt (hρ θ)] with r hr x hx hxB hxr θ hxθ using
      h1 θ x hx hxB (hxr.trans_lt (hr θ)) hxθ
  have e4 : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ σ h, ∀ y y', X.foot τ σ y ∈ closure B₁ → X.foot τ σ y' ∈ closure B₁ →
      X.perp τ σ y ∈ (cof σ h).K → X.perp τ σ y' ∈ (cof σ h).K → X.perp τ σ y ≠ 0 → X.perp τ σ y' ≠ 0 →
      ‖X.perp τ σ y'‖ ≤ r → ‖(cof σ h).ang y-(cof σ h).ang y'‖ ≤ P.gap/8*‖y-y'‖ := ev_coface fun σ h => by
    obtain ⟨L,hL0,hL⟩ := (cof σ h).exists_lip hcpt hbase (hQ σ h)
    filter_upwards [small_eventually (fun x => L*x) (by fun_prop) (by simp)
      (show 0 < P.gap/16 by positivity)] with r hr y y' h1 h2 h3 h4 h5 h6 h7 using
      (cof σ h).ang_lip hbase (hQ σ h) hL hL0 hr.le (by linarith) h1 h2 h3 h4 h5 h6 h7
  have e5 : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ σ (_ : τ.val ⊂ σ.val),
      r < ‖X.perp τ σ (X.chart σ (faceBarycenter σ.val))‖ := ev_coface fun σ h => by
    have hσ := P.state.coface_not_mem_ax hτ h.subset
    obtain ⟨h1,h2⟩ := P.state.barycenter_admissible σ hσ
    exact small_lt (norm_pos_iff.mpr fun h0 => bary_not_mem h (mem_of_perp_zero h.subset h1 h0))
  obtain ⟨r₀,hr₀,⟨⟨⟨⟨⟨q1,q2⟩,q3⟩,q4⟩,q5⟩,q6⟩,q7,q8⟩ := ev_pick
    ((((((e1.and e2).and e3).and e4).and e5).and (small_lt P.radius_pos)).and
      ((small_lt hh₀).and (small_lt hrf)))
  let D : Tube P lam T s :=
    { notS := hτ
      bdry := hbdry
      C := C
      S := S
      hp := hp
      hq := hq
      hF := hF
      hA := hA
      hΩ := hΩ
      hν := hν
      hgap := hgap
      hm := hm
      k := k
      f := f
      lam_pos := hlam
      lam_le := hlam'
      T_pos := hT
      T_small := hT'
      am0 := ham0
      am1 := by linarith
      am8 := by linarith
      cof := cof
      B₀ := B₀
      B₁ := B₁
      open₀ := hB₀
      open₁ := hB₁
      adm₀ := hKB
      cl₀ := hcl
      ax₀ := hax
      cpt₁ := hcpt
      base₁ := hbase
      Q₁ := hQ
      off₁ := fun s hs hsp => ⟨hin s hs hsp,hoff s hs hsp⟩
      r₀ := r₀
      r₀_pos := hr₀
      r₀_rad := q6
      h₀ := h₀
      r₀_h := q7
      ball₁ := hslab
      enter₁ := q1
      β := β
      β_mark := hβ0
      β_ν := hβν
      β_face := fun t ht => by
        rw [hA] at ht
        obtain ⟨i,hi⟩ := hβface t ht
        refine ⟨i,fun j hj => ?_⟩
        rw [hF,hq,hp] at hj
        rw [hp]; exact hi j hj
      m₀ := ml i₀
      m₀_pos := hml0 i₀
      β_low := fun i W hW => by rw [hβc]; exact (hi₀ i).trans (hml i _ hW)
      near₀ := q2
      avoid := q3
      ang_lip := q4
      bary₀ := q5
      c := cs
      c0 := hcs0
      c1 := hcs1
      c_short := hcs }
  obtain ⟨e,he⟩ := exists_maximal_exterior_family_inside P.state τ hτ hbdry B₀ hB₀ hKB
  exact ⟨D,fun Λ hΛ r₁ h1 h2 δ hδ => hfin r₀ hr₀ q8.le Λ hΛ r₁ h1 h2 δ hδ,e,he⟩

namespace Tube
variable (D : Tube P lam T s)

/-- Almost admissible points of the plane lie over the small neighbourhood. -/
theorem exists_adm_near : ∃ v₀ > 0, ∀ a ∈ D.f.D, ⟪D.S.ν,a⟫ = 0 → ∀ Y, ‖Y-D.S.F a‖ < v₀ →
    (∀ i, ‖Y-D.S.q i‖ ≤ ‖a-D.S.p i‖) → D.C.ft (org X τ) a ∈ D.B₀ := by
  by_contra hn
  push_neg at hn
  choose a ha hν Y hY hadm hB using fun j : ℕ => hn (1/((j:ℝ)+1)) (by positivity)
  obtain ⟨a₀,ha₀,φ,hφ,hlim⟩ := D.f.compact.tendsto_subseq ha
  have hφ' := hφ.tendsto_atTop
  have h0 : Tendsto (fun j => Y (φ j)-D.S.F (a (φ j))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun j => (hY (φ j)).le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ')
  have hc : ContinuousAt D.S.F a₀ :=
    D.S.smooth_inf.continuousOn.continuousAt (D.S.isOpen.mem_nhds (D.f.sub ha₀))
  have hYl : Tendsto (fun j => Y (φ j)) atTop (𝓝 (D.S.F a₀)) := by
    have h1 := h0.add (hc.tendsto.comp hlim)
    rw [zero_add] at h1
    exact h1.congr fun j => sub_add_cancel _ _
  have h1 : a₀ ∈ D.S.A := by
    refine D.f.comp a₀ ha₀ ?_ fun i => ?_
    · have h2 : Tendsto (fun j => ⟪D.S.ν,a (φ j)⟫) atTop (𝓝 ⟪D.S.ν,a₀⟫) := tendsto_const_nhds.inner hlim
      simp only [hν] at h2
      exact (tendsto_nhds_unique h2 tendsto_const_nhds)
    · exact le_of_tendsto_of_tendsto' (hYl.sub_const _).norm (hlim.sub_const _).norm fun j => hadm (φ j) i
  rw [D.hA] at h1
  have hcft : Continuous fun W : PL.𝔼 τ.val.card => D.C.ft (org X τ) W := D.C.ft_continuous
  have h2 : Tendsto (fun j => D.C.ft (org X τ) (a (φ j))) atTop (𝓝 (D.C.ft (org X τ) a₀)) :=
    (hcft.tendsto a₀).comp hlim
  obtain ⟨j,hj⟩ := (h2.eventually (D.open₀.mem_nhds (D.adm₀ h1.2))).exists
  exact hB _ hj

theorem pow20_le {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1/2) {k : ℕ} (hk : k ≠ 0) : x^k ≤ x :=
  pow_le_of_le_one h0.le (by linarith) hk

/-- The face itself is covered by joins of a close fold. -/
theorem cov_axis (e : MaximalExteriorFamily τ P.state) (he : e.D ⊆ D.B₀) {U : PL.𝔼 τ.val.card → PL.𝔼 N}
    (hU : LipschitzWith 1 U) (hc : ∀ a, D.C.ft (org X τ) a ∈ D.B₀ → ⟪D.C.ν,a⟫ = 0 → ‖U a-D.S.F a‖ < e.κ)
    {x : PL.𝔼 X.m} (hx : x ∈ simplex τ.val) : ∃ J : MarkedJoin D.S.p D.S.q U,
      D.C.ft (org X τ) J.y ∈ D.B₀ ∧ ⟪D.C.ν,J.y⟫ = 0 ∧ J.point = D.C.pt (org X τ) (X.chart τ x) 0 := by
  have hfix (y) (hy : y ∈ e.D) : y ∈ X.axPlane τ ∧ X.foot τ τ y = y := by
    obtain ⟨z,hz,rfl,-,-⟩ := e.located y hy
    exact ⟨chart_mem_plane hz,foot_axis (Finset.Subset.refl _) hz⟩
  have hfp (y : PL.𝔼 n) : X.foot τ τ y ∈ X.axPlane τ := foot_mem_plane (Finset.Subset.refl _) y
  obtain ⟨J,hJ,hJx⟩ := e.covered (fun y => U (D.ax (X.foot τ τ y)))
    (LipschitzWith.of_dist_le_mul fun y y' => by
      have h1 := hU.dist_le_mul (D.ax (X.foot τ τ y)) (D.ax (X.foot τ τ y'))
      rw [NNReal.coe_one,one_mul,dist_eq_norm (D.ax _),D.ax_dist (hfp y) (hfp y'),foot_sub] at h1
      rw [NNReal.coe_one,one_mul,dist_eq_norm y y']
      exact h1.trans (footLin_le _))
    (fun y hy => by
      obtain ⟨h1,h2⟩ := hfix y hy
      have h3 := hc (D.ax y) (by rw [D.ax_ft h1]; exact he hy) (D.ax_height y)
      rw [D.F_ax h1] at h3
      change ‖U (D.ax (X.foot τ τ y))-P.state.extMap τ y‖ < e.κ
      rw [h2]; exact h3) (X.chart τ x) ⟨x,hx,rfl⟩
  obtain ⟨hyp,hyf⟩ := hfix J.y hJ
  have hUy : U (D.ax (X.foot τ τ J.y)) = U (D.ax J.y) := by rw [hyf]
  have hmp (i : P.state.faceMarks τ) : X.chart τ (P.state.marks i.val).p ∈ X.axPlane τ :=
    chart_mem_plane (P.state.faceMarks_mem τ i)
  have hdist (i : P.state.faceMarks τ) : ‖D.ax J.y-D.S.p i‖ = ‖J.y-X.chart τ (P.state.marks i.val).p‖ := by
    rw [D.p_ax]; exact D.ax_dist hyp (hmp i)
  let K : MarkedJoin D.S.p D.S.q U :=
    { y := D.ax J.y
      weight := J.weight
      nonneg := J.nonneg
      total := J.total
      admissible := fun i => by
        have h : ‖U (D.ax (X.foot τ τ J.y))-(P.state.marks i.val).q‖ ≤
          ‖J.y-X.chart τ (P.state.marks i.val).p‖ := J.admissible i
        rw [hUy] at h
        rw [hdist,D.q_eq]; exact h
      contact := fun i hi => by
        have h : ‖U (D.ax (X.foot τ τ J.y))-(P.state.marks i.val).q‖ =
          ‖J.y-X.chart τ (P.state.marks i.val).p‖ := J.contact i hi
        rw [hUy] at h
        rw [hdist,D.q_eq]; exact h
      rigid := fun i j hi hj => by
        have h := J.rigid i j hi hj
        rw [D.p_ax,D.p_ax,D.ax_dist (hmp i) (hmp j),D.q_eq,D.q_eq]; exact h }
  refine ⟨K,?_,D.ax_height _,?_⟩
  · change D.C.ft (org X τ) (D.ax J.y) ∈ D.B₀
    rw [D.ax_ft hyp]; exact he hJ
  have h1 : ⟪D.C.ν,K.point⟫ = 0 := by
    rw [K.height_point (fun i => by rw [← D.hν]; exact D.S.plane i)]
    change J.weight none*⟪D.C.ν,D.ax J.y⟫ = 0
    rw [D.ax_height,mul_zero]
  have ht : J.weight none+∑ i, J.weight (some i) = 1 := by rw [← Fintype.sum_option]; exact J.total
  have h2 : D.C.ft (org X τ) K.point = X.chart τ x := by
    rw [K.point_eq]
    change D.C.ft (org X τ) (J.weight none • D.ax J.y+∑ i, J.weight (some i) • D.S.p i) = _
    rw [D.ft_sum ht,D.ax_ft hyp,← hJx,J.point_eq]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [D.p_ax,D.ax_ft (hmp i)]
  have h3 := D.C.pt_ft (o := org X τ) K.point
  rw [h1,h2] at h3
  exact h3.symm

/-- The new maps are close to the old map of the face near the face. -/
theorem near_axis {Λ r₁ δ : ℝ} (Z : Final D.k D.f D.fr D.O₀ (amp P.gap) Λ D.r₀ r₁ δ)
    (hr : D.f.C*Z.ε^13+5*Z.ε^10 ≤ r₁) {σ : X.K.faces} (h : τ.val ⊂ σ.val) {y : PL.𝔼 n}
    (hA : Z.At (D.cof σ h) D.C y) (hok : Z.Ok (stp D.C σ y) ((D.cof σ h).ang y))
    (hy : ‖X.perp τ σ y‖ ≤ r₁) :
    ‖Z.Vt (D.cof σ h) D.C y-P.state.extMap τ (X.foot τ σ y)‖ ≤ 3*r₁ := by
  set W := stp D.C σ y with hW
  set g := (D.cof σ h).ang y with hgd
  have hh : ⟪D.C.ν,W⟫ = ‖X.perp τ σ y‖ := stp_height D.C y
  have hh' : ⟪D.S.ν,W⟫ = ‖X.perp τ σ y‖ := by rw [D.hν]; exact hh
  have hft : D.C.ft (org X τ) W = X.foot τ σ y := stp_ft D.C h.subset y
  have hg1 : ‖g‖ ≤ amp P.gap*‖X.perp τ σ y‖ := (D.cof σ h).ang_le hA.base hA.inQ hA.inK hA.pos
  have hg2 : ‖g‖ ≤ ‖X.perp τ σ y‖ := hg1.trans (mul_le_of_le_one_left (norm_nonneg _) D.am1)
  have hΩ : W ∈ D.S.Ω := D.f.sub (Family.core_D hA.core)
  have h1 := Z.close W hA.core (by rw [hh']; exact hA.low) (by rw [hh']; exact hA.high) g
    (by rw [hh']; exact hg1) hok
  have h2 : ‖D.S.F W-P.state.extMap τ (X.foot τ σ y)‖ ≤ ‖X.perp τ σ y‖ := by
    have h3 : D.S.F W-P.state.extMap τ (X.foot τ σ y) =
        (P.lam*‖X.perp τ σ y‖) • P.normal (X.foot τ σ y) := by
      rw [D.hF]
      change (P.state.extMap τ (D.C.ft (org X τ) W)+(P.lam*⟪D.C.ν,W⟫) • P.normal (D.C.ft (org X τ) W))-_ = _
      rw [hft,hh,add_sub_cancel_left]
    rw [h3,norm_smul,P.normal_unit _ hA.base,mul_one,
      Real.norm_of_nonneg (mul_nonneg P.lam_pos.le (norm_nonneg _))]
    exact mul_le_of_le_one_left (norm_nonneg _) P.lam_lt_one.le
  have h4 : ‖Z.a ⟪D.S.ν,W⟫ • Z.S.frame D.fr Z.R Z.hR Z.hR1 W g‖ ≤ ‖X.perp τ σ y‖ := by
    rw [norm_smul,Real.norm_of_nonneg (Z.a_nonneg _)]
    calc _ ≤ 1*‖g‖ := mul_le_mul (Z.a_le _) (Z.S.frame_norm D.fr hΩ g) (norm_nonneg _) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact hg2
  have h5 : Z.Vt (D.cof σ h) D.C y-P.state.extMap τ (X.foot τ σ y) =
      (Z.S.fmap Z.R Z.hR Z.hR1 W-D.S.F W)+(D.S.F W-P.state.extMap τ (X.foot τ σ y))+
        Z.a ⟪D.S.ν,W⟫ • Z.S.frame D.fr Z.R Z.hR Z.hR1 W g := by
    change (Z.S.fmap Z.R Z.hR Z.hR1 W+Z.a ⟪D.S.ν,W⟫ • Z.S.frame D.fr Z.R Z.hR Z.hR1 W g)-_ = _
    abel
  rw [h5]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith

set_option maxHeartbeats 2000000 in
/-- **Arbitrarily fine steps exist**, with one bound for the slope of the wedge. -/
theorem exists_step (hD : D.Ready) (e : MaximalExteriorFamily τ P.state) (he : e.D ⊆ D.B₀) :
    ∃ κm : ℝ, ∀ ε > 0, ∃ E : D.Step, E.r₁ ≤ ε ∧ E.δ ≤ ε ∧ E.κb ≤ κm := by
  classical
  haveI : Finite X.K.faces := X.finite.to_subtype
  haveI : Nonempty τ.val := (X.K.nonempty_of_mem_faces τ.property).to_subtype
  have hr₀ := D.r₀_pos
  have hm₀ := D.m₀_pos
  -- the slope of the wedge
  have hbd (i) : ∃ C, ∀ W ∈ D.f.D, ‖D.β i W‖ ≤ C := D.f.compact.exists_bound_of_continuousOn
    (D.β i).continuous_of_finiteDimensional.continuousOn
  choose Cb hCb using hbd
  obtain ⟨i₀,hi₀⟩ := Finite.exists_max Cb
  set Cβ := max (Cb i₀) 0 with hCβd
  set κb := Cβ/D.r₀ with hκbd
  have hCβ0 : 0 ≤ Cβ := le_max_right _ _
  have hκb : 0 ≤ κb := div_nonneg hCβ0 hr₀.le
  have hκ : Cβ ≤ κb*D.r₀ := le_of_eq (by rw [hκbd,div_mul_cancel₀ _ hr₀.ne'])
  have hCβ : ∀ i, ∀ W ∈ D.f.core, D.β i W ≤ Cβ := fun i W hW =>
    (le_abs_self _).trans ((hCb i W (Family.core_D hW)).trans ((hi₀ i).trans (le_max_left _ _)))
  -- the base point
  obtain ⟨hbm,hba⟩ := P.state.barycenter_admissible τ D.notS
  obtain ⟨-,hbs,-⟩ := P.state.barycenter_strict_adm τ D.notS
  set b := X.chart τ (faceBarycenter τ.val) with hb
  have hbp : b ∈ X.axPlane τ := chart_mem_plane hbm
  have hbA : D.ax b ∈ D.S.A := by
    rw [D.hA]; exact ⟨D.ax_height b,by rw [D.ax_ft hbp]; exact hba⟩
  have hbS : ∀ i, ‖D.S.F (D.ax b)-D.S.q i‖ < ‖D.ax b-D.S.p i‖ := fun i => by
    rw [D.F_ax hbp,D.q_eq,D.p_ax,D.ax_dist hbp (chart_mem_plane (P.state.faceMarks_mem τ i))]
    exact contactDefect_neg_iff.mp (hbs i.val (P.state.faceMarks_mem τ i))
  have hbβ : ∀ i, 0 < D.β i (D.ax b) := fun i => D.m₀_pos.trans_le (D.β_low i _ (by
    rw [D.ax_ft hbp]; exact D.B₁_cl (D.B₀_B₁ (D.adm₀ hba))))
  refine ⟨κb,fun ε hε => ?_⟩
  -- the height of the transition
  have hc (σ : X.K.faces) : 0 < 1-D.c σ := sub_pos.mpr (D.c1 σ)
  have e1 : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ σ (_ : τ.val ⊂ σ.val), 5*r < (1-D.c σ)*(D.r₀-r) := ev_coface fun σ _ => by
    have h1 := small_eventually (fun r => 5*r+(1-D.c σ)*r) (by fun_prop) (by simp) (mul_pos (hc σ) hr₀)
    filter_upwards [h1] with r hr
    have : (1-D.c σ)*(D.r₀-r) = (1-D.c σ)*D.r₀-(1-D.c σ)*r := by ring
    rw [this]; linarith
  have e2 : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ σ (_ : τ.val ⊂ σ.val), ∀ i, (P.state.marks i).p ∈ simplex σ.val →
      (P.state.marks i).p ∉ simplex τ.val → ∀ s ∈ closure D.B₁, s ∈ X.axPlane τ →
      ‖P.state.extMap τ s-(P.state.marks i).q‖+4*r <
        ‖X.chart σ (X.axPt τ s)-X.chart σ (P.state.marks i).p‖ := ev_coface fun σ h => by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : (P.state.marks i).p ∈ simplex σ.val
    · by_cases hi' : (P.state.marks i).p ∈ simplex τ.val
      · exact Eventually.of_forall fun r _ h' => absurd hi' h'
      · obtain ⟨c,hc,h1⟩ := P.exists_off_gap D.cpt₁ D.base₁ h (fun s hs hsp => (D.off₁ s hs hsp).1) i hi hi'
        filter_upwards [small_eventually (fun r => 4*r) (by fun_prop) (by simp) hc] with r hr _ _ s hs hsp
        have := h1 s hs hsp
        linarith
    · exact Eventually.of_forall fun r h' => absurd h' hi
  obtain ⟨r₁,hr₁,⟨⟨p1,p2⟩,p3,p4⟩,p5⟩ := ev_pick (((e1.and e2).and ((small_lt hr₀).and (small_lt hε))).and
    (small_eventually (fun r => κb*r) (by fun_prop) (by simp) hm₀))
  -- the accuracy
  have hcν : Continuous fun W : PL.𝔼 τ.val.card => |⟪D.C.ν,W⟫| := (continuous_const.inner continuous_id).abs
  have hcft : Continuous fun W : PL.𝔼 τ.val.card => D.C.ft (org X τ) W := D.C.ft_continuous
  have hO₀ : IsOpen D.O₀ := (D.open₀.preimage hcft).inter (isOpen_lt hcν continuous_const)
  have hAO : D.S.A ⊆ D.O₀ := fun W hW => by
    rw [D.hA] at hW
    refine ⟨D.adm₀ hW.2,?_⟩
    rw [hW.1,abs_zero]; exact hr₀.trans D.r₀_h
  obtain ⟨δ₀,hδ₀,hcov⟩ := D.f.exists_cover D.k D.fr D.lam_pos D.lam32 (Λ := 1) D.am0 D.am1
    (by rw [D.hgap]; exact D.am8) hr₀ hr₁ hO₀ hAO (fun W hW => D.ball₁ W (D.B₁_cl (D.B₀_B₁ hW.1)) hW.2.le)
    D.β (fun i j => by
      rw [D.p_ax]; exact D.β_mark i _ (P.state.faceMarks_mem τ j))
    (fun i W r => by rw [D.hν]; exact D.β_ν i W r) D.β_face hCβ hκb hκ hbA hbS hbβ
  obtain ⟨v₀,hv₀,hnear⟩ := D.exists_adm_near
  have hC := D.f.C_pos
  have e3 : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ σ (_ : τ.val ⊂ σ.val), δ < (1-D.c σ)*r₁ := ev_coface fun σ _ =>
    small_lt (mul_pos (hc σ) hr₁)
  obtain ⟨δ,hδ,⟨⟨⟨d1,d2⟩,d3,d4⟩,d5,d6⟩,d7,d8⟩ := ev_pick ((((e3.and (small_lt hδ₀)).and
    ((small_lt hr₁).and (small_lt hε))).and ((small_lt e.κ_pos).and (small_lt hv₀))).and
    ((small_eventually (fun x => 4*x) (by fun_prop) (by simp) hr₁).and
      (small_eventually (fun x => D.f.C*x+5*x) (by fun_prop) (by simp) hr₁)))
  obtain ⟨Z⟩ := hD 1 le_rfl r₁ hr₁ p3.le δ hδ
  have hε0 := Z.S.hε
  have hε1 := Z.S.hε1
  have hεδ := Z.ε_lt
  have hp20 : Z.ε^20 < δ := (pow20_le hε0 hε1 (by norm_num)).trans_lt hεδ
  have hp8 : Z.ε^8 ≤ Z.ε := pow20_le hε0 hε1 (by norm_num)
  have hp13 : Z.ε^13 ≤ Z.ε := pow20_le hε0 hε1 (by norm_num)
  have hp10 : Z.ε^10 ≤ Z.ε := pow20_le hε0 hε1 (by norm_num)
  have hUF (a) (ha : D.C.ft (org X τ) a ∈ D.B₀) (h0 : ⟪D.C.ν,a⟫ = 0) : ‖Z.S.U a-D.S.F a‖ ≤ Z.ε^20 := by
    refine Z.S.close a ?_
    obtain ⟨t,ht,hat⟩ := mem_iUnion₂.mp (D.ball₁ a (D.B₁_cl (D.B₀_B₁ ha)) (by
      rw [h0,abs_zero]; exact (hr₀.trans D.r₀_h).le))
    exact Family.core_D (Family.mem_core ht (ball_subset_closedBall hat))
  let E : D.Step :=
    { Λ := 1
      r₁ := r₁
      δ := δ
      Λ_one := le_rfl
      r₁_pos := hr₁
      r₁_lt := p3
      Z := Z
      hR := Z.R_lt.le.trans d3.le
      hε := by linarith
      hV := fun a ha => by
        have h1 := (Z.S.mem_V.mp ha).1
        have haD := Z.S.V_D ha
        refine hnear a haD (Z.S.V_plane ha) (Z.S.U a) ((Z.S.close a haD).trans_lt (hp20.trans d6)) fun i => ?_
        have h2 := h1.2.2
        rw [Z.S.run_U] at h2
        have h3 : ∀ i, ‖Z.S.U a-D.S.q i‖ ≤ ‖a-D.S.p i‖ := by
          rw [← Z.S.run_p,← Z.S.run_q]; exact h2
        exact h3 i
      e := Z.ε^20
      hU := hUF
      far := fun σ h => hp20.trans (d1 σ h)
      near := fun σ h y hA hok hy => D.near_axis Z (by
        have h1 := mul_le_mul_of_nonneg_left (hp13.trans hεδ.le) hC.le
        linarith) h hA hok hy
      off := p2
      mix := p1
      cov_ax := fun x hx => D.cov_axis e he Z.S.lipU (fun a ha h0 =>
        (hUF a ha h0).trans_lt (hp20.trans d5)) hx
      κb := κb
      κb0 := hκb
      κb_r₁ := p5.le
      cover := fun v hv x hx hxβ => hcov δ d2.le Z v hv x (by rw [D.hν]; exact hx)
        (fun i => by rw [D.hν]; exact hxβ i) }
  exact ⟨E,p4.le,d4.le,le_rfl⟩

end Tube
end PL
