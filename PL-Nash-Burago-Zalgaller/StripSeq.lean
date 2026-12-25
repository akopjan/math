module

public import StripVerts

@[expose] public section

/-! The strip map near the whole admissible axis (§§8–10). The local statement of
`StripFull` is applied at finitely many admissible points with one piecewise
isometric approximation of the strip. -/

noncomputable section
open Set Metric Topology Filter
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL
export ContactCenter (exists_small small_eventually)

/-- The contact data of a short strip along its admissible axis. -/
structure StripSetup (d N : ℕ) (ι : Type) [Fintype ι] extends FlatContactData d N ι where
  pos : 0 < d
  lt : d < N
  smooth_inf : ContDiffOn ℝ ∞ F Ω
  ν : PL.𝔼 d
  unit : ‖ν‖ = 1
  plane : ∀ i, ⟪ν,p i⟫ = 0
  axis : ∀ t ∈ A, ⟪ν,t⟫ = 0
  marks_short : ∀ i j, ‖q i-q j‖ ≤ ‖p i-p j‖
  adm : ∀ t ∈ A, ∀ i, ‖F t-q i‖ ≤ ‖t-p i‖
  η_le : η ≤ 1
  gap : ℝ
  gap_pos : 0 < gap
  gap_le : gap ≤ 1
  strict : ∀ t ∈ Ω, ∀ v, ‖fderiv ℝ F t v‖^2 ≤ (1-gap)*‖v‖^2
  complete : ∃ O, IsOpen O ∧ A ⊆ O ∧ ∀ x ∈ O, ⟪ν,x⟫ = 0 → (∀ i, ‖F x-q i‖ ≤ ‖x-p i‖) → x ∈ A

/-- The joined map takes the prescribed values at the marks. -/
theorem exists_joinMap_marks {n N : ℕ} {ι : Type} [Fintype ι] (hn : 0 < n) (hle : n ≤ N)
    (p : ι → PL.𝔼 n) (q : ι → PL.𝔼 N) (hm : ∀ i j, ‖q i-q j‖ ≤ ‖p i-p j‖) {U : PL.𝔼 n → PL.𝔼 N}
    (hU : LipschitzWith 1 U) : ∃ P : PL.𝔼 n → PL.𝔼 N, LipschitzWith 1 P ∧
      (∀ J : MarkedJoin p q U, P J.point = J.image) ∧ ∀ i, P (p i) = q i := by
  classical
  obtain ⟨W,hW,hWJ⟩ := exists_joinMap hn hle p q hm hU
  let W' : PL.𝔼 n → PL.𝔼 N := fun x => if h : ∃ i, p i = x then q h.choose else W x
  have h1 (i : ι) : W' (p i) = q i := by
    have h : ∃ j, p j = p i := ⟨i,rfl⟩
    have h2 : W' (p i) = q h.choose := dif_pos h
    rw [h2]
    have h3 := hm h.choose i
    rw [h.choose_spec,sub_self,norm_zero] at h3
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h3)
  have h2 (J : MarkedJoin p q U) (i : ι) : ‖J.image-q i‖ ≤ ‖J.point-p i‖ := by
    have h := supported_join_defect J.weight (fun _ : Unit => (1:ℝ)) J.source
      (fun _ => p i) J.target (fun _ => q i) J.total (by simp) J.nonneg (fun _ => zero_le_one)
      J.internal_exact (fun _ _ _ _ => by simp) (fun k _ _ _ => by
        cases k with
        | none => exact J.admissible i
        | some k => exact hm k i) none ()
    have h3 : barycenter (fun _ : Unit => (1:ℝ)) (fun _ => p i) = p i := by simp [barycenter]
    have h4 : barycenter (fun _ : Unit => (1:ℝ)) (fun _ => q i) = q i := by simp [barycenter]
    rw [h3,h4] at h
    have h5 : 0 ≤ J.weight none*1*(‖J.source none-p i‖^2-‖J.target none-q i‖^2) := by
      have h6 : ‖J.target none-q i‖ ≤ ‖J.source none-p i‖ := J.admissible i
      have h7 := pow_le_pow_left₀ (norm_nonneg _) h6 2
      exact mul_nonneg (mul_nonneg (J.nonneg none) zero_le_one) (by linarith)
    have h8 : ‖J.image-q i‖^2 ≤ ‖J.point-p i‖^2 := by
      have : 0 ≤ ‖J.point-p i‖^2-‖J.image-q i‖^2 := h5.trans h
      linarith
    exact le_of_sq_le_sq h8 (norm_nonneg _)
  have h3 (J : MarkedJoin p q U) : W' J.point = J.image := by
    by_cases h : ∃ i, p i = J.point
    · obtain ⟨i,hi⟩ := h
      have h4 := h2 J i
      rw [hi,sub_self,norm_zero] at h4
      rw [← hi,h1]
      exact (sub_eq_zero.mp (norm_le_zero_iff.mp h4)).symm
    · have : W' J.point = W J.point := dif_neg h
      rw [this,hWJ]
  let S : Set (PL.𝔼 n) := {x | ∃ J : MarkedJoin p q U, J.point = x} ∪ range p
  have h4 : LipschitzOnWith 1 W' S := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
    rcases hx with ⟨J,rfl⟩ | ⟨i,rfl⟩
    · rcases hy with ⟨K,rfl⟩ | ⟨j,rfl⟩
      · rw [h3,h3]
        refine J.short K hm ?_
        have := hU.dist_le_mul J.y K.y
        rwa [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm] at this
      · rw [h3,h1]; exact h2 J j
    · rcases hy with ⟨K,rfl⟩ | ⟨j,rfl⟩
      · rw [h3,h1,norm_sub_rev,norm_sub_rev (p i)]; exact h2 K i
      · rw [h1,h1]; exact hm i j
  obtain ⟨P,hP,hPW⟩ := extend_short_on_subset hn hle S W' h4
  exact ⟨P,hP,fun J => (hPW (Or.inl ⟨J,rfl⟩)).trans (h3 J),fun i => (hPW (Or.inr ⟨i,rfl⟩)).trans (h1 i)⟩

namespace StripSetup
variable {d N : ℕ} {ι : Type} [Fintype ι] (X : StripSetup d N ι)

theorem exists_V (t : X.A) : ∃ V : PL.𝔼 d →ₗᵢ[ℝ] PL.𝔼 N,
    ∀ i, ‖X.F t-X.q i‖ = ‖t.1-X.p i‖ → V (X.p i-t.1) = X.q i-X.F t := by
  classical
  let ι' := {i : ι // ‖X.F t-X.q i‖ = ‖t.1-X.p i‖}
  obtain ⟨V₀,h0⟩ := exists_isometry_on_span_of_dist (fun i : ι' => X.p i.1-t.1)
    (fun i : ι' => X.q i.1-X.F t) (fun i => by rw [norm_sub_rev,← i.2,norm_sub_rev]) (fun i j => by
      rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]; exact X.rigid t.1 t.2 i j i.2 j.2)
  obtain ⟨V,hV⟩ := linearIsometry_extend X.lt.le _ V₀
  exact ⟨V,fun i hi => (hV ⟨X.p i-t.1,Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩⟩).trans (h0 ⟨i,hi⟩)⟩

/-- The contact centre at an admissible point of the axis. -/
def center (t : X.A) : ContactCenter d N ι where
  p := X.p
  q := X.q
  t₀ := t.1
  z₀ := X.F t
  short := X.marks_short
  adm := X.adm t.1 t.2
  V := (X.exists_V t).choose
  V_eq := (X.exists_V t).choose_spec
  ell := LinearMap.toContinuousLinearMap (X.functional t.1 t.2).choose
  ell_eq := (X.functional t.1 t.2).choose_spec

theorem center_card (t : X.A) : {i | (X.center t).Act i}.ncard ≤ X.m := X.card t.1 t.2

theorem center_tangent (t : X.A) : (X.center t).Tangent (fderiv ℝ X.F t.1) X.η X.gap where
  η_nonneg := X.η_nonneg
  η_le := X.η_le
  g_pos := X.gap_pos
  g_le := X.gap_le
  short := X.strict t.1 (X.sub t.2)
  slope := by
    classical
    intro s hs
    let I : Finset ι := Finset.univ.filter fun i => ‖X.F t-X.q i‖ = ‖t.1-X.p i‖
    have hset : {v | ∃ i, (X.center t).Act i ∧ v = (X.center t).p i-(X.center t).t₀} =
        {u : PL.𝔼 d | ∃ i ∈ I, u = X.p i-t.1} := by
      ext u; constructor
      · rintro ⟨i,hi,rfl⟩; exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
      · rintro ⟨i,hi,rfl⟩; exact ⟨i,(Finset.mem_filter.mp hi).2,rfl⟩
    have hs' : s ∈ Submodule.span ℝ {u : PL.𝔼 d | ∃ i ∈ I, u = X.p i-t.1} := by
      rw [← hset]; exact hs
    set S := Submodule.span ℝ {u : PL.𝔼 d | ∃ i ∈ I, u = X.p i-t.1} with hS
    rcases I.eq_empty_or_nonempty with hE | hne
    · have h0 : s = 0 := by
        have h1 : {u : PL.𝔼 d | ∃ i ∈ I, u = X.p i-t.1} = ∅ := by
          ext u; simp [hE]
        rw [hS,h1,Submodule.span_empty,Submodule.mem_bot] at hs'
        exact hs'
      rw [h0]; simp
    let b := (stdOrthonormalBasis ℝ S).repr
    let L : PL.𝔼 (Module.finrank ℝ S) →ₗᵢ[ℝ] PL.𝔼 d := S.subtypeₗᵢ.comp b.symm.toLinearIsometry
    have hL (x) : L x = (b.symm x : PL.𝔼 d) := rfl
    have hLs : L (b ⟨s,hs'⟩) = s := by rw [hL,b.symm_apply_apply]
    have h := X.contact t.1 t.2 I hne (fun i hi => (Finset.mem_filter.mp hi).2) _ L
      ((X.center t).V.comp L) (by
        ext x; constructor
        · rintro ⟨u,rfl⟩; exact (b.symm u).2
        · intro hx; exact ⟨b ⟨x,hx⟩,by change L _ = x; rw [hL,b.symm_apply_apply]⟩)
      (fun i hi u hu => by
        change (X.center t).V (L u) = _
        rw [hu]; exact (X.center t).V_eq i (Finset.mem_filter.mp hi).2)
    have h1 := h.slope_bound (b ⟨s,hs'⟩)
    change ‖(X.center t).V (L (b ⟨s,hs'⟩))-_‖^2 ≤ _ at h1
    rw [hLs,b.norm_map] at h1
    exact h1

theorem F_cont {x : PL.𝔼 d} (hx : x ∈ X.Ω) : ContinuousAt X.F x :=
  X.F_continuousOn.continuousAt (X.isOpen.mem_nhds hx)

/-- Points of the plane which are nearly admissible for the strip are close to the axis. -/
theorem near_axis {D : Set (PL.𝔼 d)} (hD : IsCompact D) (hDΩ : D ⊆ X.Ω)
    (hDc : ∀ x ∈ D, ⟪X.ν,x⟫ = 0 → (∀ i, ‖X.F x-X.q i‖ ≤ ‖x-X.p i‖) → x ∈ X.A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ e > 0, ∀ x ∈ D, ∀ Y : PL.𝔼 N, ⟪X.ν,x⟫ = 0 → ‖Y-X.F x‖ ≤ e → (∀ i, ‖Y-X.q i‖ ≤ ‖x-X.p i‖) →
      x ∈ thickening δ X.A := by
  by_contra hcon
  push_neg at hcon
  have hj (j : ℕ) : (0:ℝ) < 1/((j:ℝ)+1) := by positivity
  choose x hxD Y hν hY hadm hfar using fun j : ℕ => hcon _ (hj j)
  obtain ⟨a,ha,φ,hφ,hx⟩ := hD.tendsto_subseq hxD
  have h0 : Tendsto (fun j => 1/((φ j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hF : Tendsto (fun j => X.F (x (φ j))) atTop (𝓝 (X.F a)) := (X.F_cont (hDΩ ha)).tendsto.comp hx
  have hYl : Tendsto (fun j => Y (φ j)) atTop (𝓝 (X.F a)) := by
    have h1 := (squeeze_zero_norm (fun j => hY (φ j)) h0).add hF
    simpa using h1
  have haA : a ∈ X.A := by
    refine hDc a ha ?_ fun i => ?_
    · exact tendsto_nhds_unique (tendsto_const_nhds.inner hx)
        (by simpa only [Function.comp_apply,hν] using tendsto_const_nhds)
    · exact le_of_tendsto_of_tendsto' (hYl.sub_const _).norm (hx.sub_const _).norm
        fun j => hadm (φ j) i
  obtain ⟨j,hj⟩ := (hx.eventually_mem (isOpen_thickening.mem_nhds (self_subset_thickening hδ _ haA))).exists
  exact hfar _ hj

/-- The finite family of centres, with all constants which do not depend on the accuracy. -/
structure Family (lam T : ℝ) (s : ℕ) where
  D : Set (PL.𝔼 d)
  compact : IsCompact D
  sub : D ⊆ X.Ω
  nhds : X.A ⊆ interior D
  δ : ℝ
  δ_pos : 0 < δ
  room : ∀ x ∈ thickening δ X.A, closedBall x δ ⊆ D
  comp : ∀ x ∈ D, ⟪X.ν,x⟫ = 0 → (∀ i, ‖X.F x-X.q i‖ ≤ ‖x-X.p i‖) → x ∈ X.A
  cen : Finset X.A
  ρs : X.A → ℝ
  ρs_pos : ∀ t, 0 < ρs t
  ball_sub : ∀ t, closedBall t.1 (ρs t) ⊆ D
  cover : X.A ⊆ ⋃ t ∈ cen, ball t.1 (ρs t/2)
  ϑ : X.A → ℝ
  ϑ_pos : ∀ t, 0 < ϑ t
  J : X.A → (PL.𝔼 d →ₗᵢ[ℝ] PL.𝔼 N)
  J_near : ∀ t, ∀ W ∈ ball t.1 (ρs t), ∀ v, ‖fderiv ℝ X.F W v-J t v‖ ≤ 2*lam*‖v‖
  C : ℝ
  C_pos : 0 < C

variable {X} {lam T : ℝ} {s : ℕ}

/-- The strip map for one accuracy, with its new marks. -/
structure Stage (k : Kernel d) (f : X.Family lam T s) (ε : ℝ) where
  hε : 0 < ε
  hε1 : ε ≤ 1/2
  U : PL.𝔼 d → PL.𝔼 N
  P : PL.𝔼 d → PL.𝔼 N
  lipU : LipschitzWith 1 U
  lipP : LipschitzWith 1 P
  joins : ∀ J : MarkedJoin X.p X.q U, P J.point = J.image
  marks : ∀ i, P (X.p i) = X.q i
  close : ∀ x ∈ f.D, ‖U x-X.F x‖ ≤ ε^20
  run : ExactRun d N ι
  run_U : run.U = U
  run_D : run.D = f.D
  run_p : run.p = X.p
  run_q : run.q = X.q
  run_H : ∀ x, x ∈ run.H ↔ ⟪X.ν,x⟫ = 0
  count : ∀ t ∈ f.cen, ∀ y ∈ closedBall t.1 (f.ϑ t), ∀ S : Finset (PL.𝔼 d), (∀ a ∈ S, a ∈ run.verts) →
    (∀ a ∈ S, ‖U y-U a‖ = ‖y-a‖) → S.card ≤ 2^(s+X.m)
  full : ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ (hR : 0 < R) (hR1 : R ≤ 1/2), ∀ t ∈ f.cen, ∀ W ∈ ball t.1 (f.ρs t),
    17/20*R ≤ ⟪X.ν,W⟫ →
    (∀ i, ‖(mkStep X.ν X.unit ε R hε hε1 hR hR1).map k P U X.F W-X.q i‖ ≤ ‖W-X.p i‖) →
    (∀ a ∈ run.verts, ‖(mkStep X.ν X.unit ε R hε hε1 hR hR1).map k P U X.F W-U a‖ ≤ ‖W-a‖) →
    ContactCenter.FullOut (X.center t) X.ν ((mkStep X.ν X.unit ε R hε hε1 hR hR1).map k P U X.F) U
      run.verts_finite.toFinset R T lam (f.ϑ t) (fun J₀ => J₀ = f.J t) W ∧
    (⟪X.ν,W⟫ ≤ 2*ε^8 → ‖X.F ((mkStep X.ν X.unit ε R hε hε1 hR hR1).ctr W)-
      (mkStep X.ν X.unit ε R hε hε1 hR hR1).core k P U W‖ ≤ f.C*ε^13)

theorem _root_.PL.ContactCenter.FullOut.mono {Z : ContactCenter d N ι} {ν : PL.𝔼 d}
    {f U : PL.𝔼 d → PL.𝔼 N} {V : Finset (PL.𝔼 d)} {R T lam ϑ : ℝ}
    {Jok Jok' : (PL.𝔼 d →ₗᵢ[ℝ] PL.𝔼 N) → Prop} {W : PL.𝔼 d}
    (h : ContactCenter.FullOut Z ν f U V R T lam ϑ Jok W) (hJ : ∀ J₀, Jok' J₀ → Jok J₀) :
    ContactCenter.FullOut Z ν f U V R T lam ϑ Jok' W where
  high := h.high
  deriv := by
    obtain ⟨D,h1,h2,h3,h4⟩ := h.deriv
    exact ⟨D,h1,h2,h3,fun J₀ h => h4 J₀ (hJ J₀ h)⟩
  act := h.act
  rigid := h.rigid
  common := h.common
  inactive := h.inactive

theorem exists_radius_le (Z : ContactCenter d N ι) {ρ₀ : ℝ} (h0 : 0 < ρ₀) :
    ∃ ρ e : ℝ, Z.Radius ρ e ∧ ρ ≤ ρ₀ := by
  obtain ⟨ρ,e,h⟩ := Z.exists_radius
  exact ⟨min ρ ρ₀,e,h.mono (lt_min h.pos h0) (min_le_left _ _) h.epos le_rfl,min_le_right _ _⟩

set_option maxHeartbeats 4000000 in
/-- The strip maps near the whole admissible axis, for every accuracy. -/
theorem exists_family (d N m : ℕ) (hd : 0 < d) (hcodim : d < N) :
    ∃ s : ℕ, ∀ (k : Kernel d) {lam T : ℝ}, 0 < lam → lam ≤ 1 → 0 < T → T ≤ 1 → ∃ θ : ℝ, 0 < θ ∧ ∀ {ι : Type} [Fintype ι] (X : StripSetup d N ι),
      X.m = m → X.ζ < θ → X.η < θ → 4*X.η^2 < T →
      ∃ f : X.Family lam T s, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ 1/2 → ε ≤ ε₀ → Nonempty (Stage k f ε) := by
  classical
  obtain ⟨s,hs⟩ := exists_strip_run d N m hd hcodim
  refine ⟨s,fun k lam T hlam hlam1 hT hT1 => ?_⟩
  obtain ⟨θ,hθ,hrun⟩ := hs hlam
  refine ⟨θ,hθ,?_⟩
  intro ι _ X hm hζ hη hηT
  obtain ⟨O,hO,hAO,hOΩ,κ,ρ,hκ,hρ,hseq⟩ := hrun X.toFlatContactData hm hζ hη
  obtain ⟨O₁,hO₁,hAO₁,hcomp⟩ := X.complete
  obtain ⟨δ₀,hδ₀,hthick⟩ := X.compact.exists_cthickening_subset_open (hO.inter hO₁)
    (fun x hx => ⟨hAO hx,hAO₁ hx⟩)
  set D := cthickening δ₀ X.A with hDdef
  have hD : IsCompact D := X.compact.cthickening
  have hDΩ : D ⊆ X.Ω := fun x hx => hOΩ (hthick hx).1
  set δ := δ₀/2 with hδdef
  have hδ : 0 < δ := half_pos hδ₀
  have hroom : ∀ x ∈ thickening δ X.A, closedBall x δ ⊆ D := by
    intro x hx y hy
    have h1 := closedBall_subset_cthickening (thickening_subset_cthickening δ X.A hx) δ hy
    have h2 := cthickening_cthickening_subset hδ.le hδ.le X.A h1
    rwa [hδdef,add_halves] at h2
  have hroomA (t : X.A) : closedBall t.1 δ ⊆ D := hroom _ (self_subset_thickening hδ _ t.2)
  have hint : X.A ⊆ interior D := fun x hx =>
    mem_interior_iff_mem_nhds.mpr (mem_of_superset (closedBall_mem_nhds x hδ) (hroomA ⟨x,hx⟩))
  let e : ℕ → ℝ := fun j => 1/((j:ℝ)+1)
  have he (j) : 0 < e j := by dsimp only [e]; positivity
  have helim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨u,hlow,hctl⟩ := hseq D hD (fun x hx => (hthick hx).1) e he helim
  have hc' : ∀ t : X.A, ∃ J₀ : PL.𝔼 d →ₗᵢ[ℝ] PL.𝔼 N, (∀ v, ‖fderiv ℝ X.F t.1 v-J₀ v‖ ≤ lam*‖v‖) ∧
      ∃ ρ' > 0, ∀ᶠ j in atTop, (u j).ControlledNear X.p X.q t.1 J₀ ρ' lam := fun t => hctl t.1 t.2
  choose J hJ ρc hρc hcon using hc'
  have hΩD (t : X.A) : interior D ∈ 𝓝 t.1 := isOpen_interior.mem_nhds (hint t.2)
  choose ρR eR hRad using fun t : X.A => (X.center t).exists_radius
  have hloc (t : X.A) := ContactCenter.exists_local_full k hd hcodim.le (X.center t) X.unit X.plane
    (X.axis t.1 t.2) (G := X.F) rfl
    (by filter_upwards [X.isOpen.mem_nhds (X.sub t.2)] with y hy
        exact (X.smooth.contDiffAt (X.isOpen.mem_nhds hy)).differentiableAt (by norm_num))
    (X.toFlatContactData.fderiv_continuousOn.continuousAt (X.isOpen.mem_nhds (X.sub t.2)))
    (X.center_tangent t) (hκ t.1) hηT hT1 hlam hlam1 (Ω := interior D) (hΩD t) X.c_nonneg X.c_lt
    (fun y hy y' hy' => by
      rw [← dist_eq_norm,← dist_eq_norm]
      exact X.short y (hDΩ (interior_subset hy)) y' (hDΩ (interior_subset hy')))
    (ρD := min (min (δ/2) (ρR t/2)) (min (ρ t.1) (ρc t)))
    (lt_min (lt_min (half_pos hδ) (half_pos (hRad t).pos)) (lt_min (hρ _) (hρc _)))
  choose ρ' hρ' ρl hρl ϑ hϑ C hC hle ε₁ hε₁ hfull using hloc
  have hnearJ (t : X.A) : ∃ r > 0, ∀ W ∈ ball t.1 r, ∀ v, ‖fderiv ℝ X.F W v-J t v‖ ≤ 2*lam*‖v‖ := by
    have h1 := (X.toFlatContactData.fderiv_continuousOn.continuousAt
      (X.isOpen.mem_nhds (X.sub t.2))).eventually (ball_mem_nhds _ hlam)
    obtain ⟨r,hr,h2⟩ := Metric.eventually_nhds_iff_ball.mp h1
    refine ⟨r,hr,fun W hW v => ?_⟩
    have h3 := h2 W hW
    have h3 : ‖fderiv ℝ X.F W-fderiv ℝ X.F t.1‖ < lam := by rw [← dist_eq_norm]; exact h3
    have h4 := ((fderiv ℝ X.F W-fderiv ℝ X.F t.1).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right h3.le (norm_nonneg v))
    have h5 := hJ t v
    have h6 := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ X.F W v) (fderiv ℝ X.F t.1 v) (J t v)
    change ‖fderiv ℝ X.F W v-fderiv ℝ X.F t.1 v‖ ≤ _ at h4
    linarith
  choose ρJ hρJ hJb using hnearJ
  let ρs : X.A → ℝ := fun t => min (ρl t) (ρJ t)
  have hρs (t) : 0 < ρs t := lt_min (hρl t) (hρJ t)
  have hρsl (t) : closedBall t.1 (ρs t) ⊆ closedBall t.1 (ρl t) := closedBall_subset_closedBall (min_le_left _ _)
  obtain ⟨cen,hcen⟩ := X.compact.elim_nhds_subcover' (fun x hx => ball x (ρs ⟨x,hx⟩/2))
    (fun x hx => ball_mem_nhds x (half_pos (hρs _)))
  have hC₀ : ∀ t ∈ cen, C t ≤ ∑ t ∈ cen, C t+1 := fun t ht => by
    have := Finset.single_le_sum (f := C) (fun t _ => (hC t).le) ht
    linarith
  let f : X.Family lam T s :=
    { D := D
      compact := hD
      sub := hDΩ
      nhds := hint
      δ := δ
      δ_pos := hδ
      room := hroom
      comp := fun x hx => hcomp x (hthick hx).2
      cen := cen
      ρs := ρs
      ρs_pos := hρs
      ball_sub := fun t => (hρsl t).trans ((hle t).2.2.trans interior_subset)
      cover := fun x hx => by
        obtain ⟨t,ht,hxt⟩ := mem_iUnion₂.mp (hcen hx)
        exact mem_iUnion₂.mpr ⟨t,ht,hxt⟩
      ϑ := ϑ
      ϑ_pos := hϑ
      J := J
      J_near := fun t W hW => hJb t W (ball_subset_ball (min_le_right _ _) hW)
      C := ∑ t ∈ cen, C t+1
      C_pos := by
        have : 0 ≤ ∑ t ∈ cen, C t := Finset.sum_nonneg fun t _ => (hC t).le
        linarith }
  obtain ⟨ε₂,hε₂,hsmall⟩ := exists_small (p := fun ε => ∀ t ∈ cen, ε ≤ ε₁ t)
    ((Finset.eventually_all cen).mpr fun t _ => by
      filter_upwards [Ioo_mem_nhdsGT (hε₁ t)] with x hx using hx.2.le)
  refine ⟨f,ε₂,hε₂,fun ε hε hε1 hεε => ?_⟩
  obtain ⟨eA,heA,hnear⟩ := X.near_axis hD hDΩ (fun x hx => hcomp x (hthick hx).2) hδ
  have h1c : 0 < 1-X.c := sub_pos.mpr X.c_lt
  obtain ⟨r,hr,hrδ,hrra⟩ : ∃ r > 0, r ≤ δ ∧ ∀ t ∈ cen, r ≤ ρR t/4 := by
    obtain ⟨r,hr,h⟩ := exists_small (p := fun r => ∀ t ∈ cen, r ≤ ρR t/4)
      ((Finset.eventually_all cen).mpr fun t _ => by
        have : 0 < ρR t/4 := by have := (hRad t).pos; positivity
        filter_upwards [Ioo_mem_nhdsGT this] with x hx using hx.2.le)
    exact ⟨min r δ,lt_min hr hδ,min_le_right _ _,h _ (lt_min hr hδ) (min_le_left _ _)⟩
  have hev : ∀ᶠ j in atTop, (((∀ t ∈ cen, (u j).ControlledNear X.p X.q t.1 (J t) (ρc t) lam) ∧
      e j < ε^20) ∧ e j < eA) ∧ (e j < (1-X.c)*r/2 ∧ ∀ t ∈ cen, e j < eR t) :=
    ((((Finset.eventually_all cen).mpr fun t _ => hcon t).and
      (helim.eventually_lt_const (by positivity))).and (helim.eventually_lt_const heA)).and
      ((helim.eventually_lt_const (by positivity)).and
        ((Finset.eventually_all cen).mpr fun t _ => helim.eventually_lt_const (hRad t).epos))
  obtain ⟨j,⟨⟨hj1,hj2⟩,hj3⟩,hj4,hj5⟩ := hev.exists
  have hclose (x) (hx : x ∈ D) : ‖(u j).U x-X.F x‖ ≤ e j := (u j).close x hx
  have hFD : ∀ x ∈ D, ∀ y ∈ D, ‖X.F x-X.F y‖ ≤ X.c*‖x-y‖ := fun x hx y hy => by
    rw [← dist_eq_norm,← dist_eq_norm]; exact X.short x (hDΩ hx) y (hDΩ hy)
  let H : Submodule ℝ (PL.𝔼 d) := LinearMap.ker (innerSL ℝ X.ν).toLinearMap
  have hH (x) : x ∈ H ↔ ⟪X.ν,x⟫ = 0 := Iff.rfl
  have hr2 : 2*e j < (1-X.c)*r := by linarith
  have hballr : ∀ x ∈ D, x ∈ H → (∀ i, ‖(u j).U x-X.q i‖ ≤ ‖x-X.p i‖) → closedBall x r ⊆ D :=
    fun x hx hxH hadm => (closedBall_subset_closedBall hrδ).trans
      (hroom x (hnear x hx _ ((hH x).mp hxH) ((hclose x hx).trans hj3.le) hadm))
  let run := (u j).exactRun hD X.p X.q H X.c_lt hr hFD hr2 hballr
  obtain ⟨P,hP,hPJ,hPm⟩ := exists_joinMap_marks hd hcodim.le X.p X.q X.marks_short (u j).lip
  have hverts (a) (ha : a ∈ run.verts) : closedBall a r ⊆ D := hballr a ha.1.1 ha.1.2.1 ha.1.2.2
  have hvD (a) (ha : a ∈ run.verts) : a ∈ interior D :=
    mem_interior_iff_mem_nhds.mpr (mem_of_superset (closedBall_mem_nhds a hr) (hverts a ha))
  refine ⟨{
    hε := hε
    hε1 := hε1
    U := (u j).U
    P := P
    lipU := (u j).lip
    lipP := hP
    joins := hPJ
    marks := hPm
    close := fun x hx => (hclose x hx).trans hj2.le
    run := run
    run_U := rfl
    run_D := rfl
    run_p := rfl
    run_q := rfl
    run_H := hH
    count := ?_
    full := ?_ }⟩
  · intro t ht y hy S hS hSy
    have b1 : ϑ t ≤ δ/2 := (hle t).2.1.trans ((hle t).1.trans ((min_le_left _ _).trans (min_le_left _ _)))
    have b2 : ϑ t ≤ ρR t/2 := (hle t).2.1.trans ((hle t).1.trans ((min_le_left _ _).trans (min_le_right _ _)))
    rw [mem_closedBall,dist_eq_norm] at hy
    have hyr : closedBall y δ ⊆ D := hroom y (mem_thickening_iff.mpr ⟨t.1,t.2,by
      rw [dist_eq_norm]; linarith⟩)
    have hyD : y ∈ D := hyr (mem_closedBall_self hδ.le)
    let I : Finset ι := Finset.univ.filter fun i => (X.center t).Act i
    have hIc : I.card ≤ X.m := by
      have h1 := X.center_card t
      rwa [show {i | (X.center t).Act i} = (I : Set ι) by ext i; simp [I],ncard_coe_finset] at h1
    obtain ⟨_,h2⟩ := (u j).vert_card run rfl X.c_lt hFD hr2 rfl hyD
      ((closedBall_subset_closedBall hrδ).trans hyr) (S : Set (PL.𝔼 d)) (fun a ha => hS a ha)
      (fun a ha => hSy a ha) I (fun a ha i hi => by
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩)
        by_contra hna
        have haD : a ∈ D := (hS a ha).1.1
        have h3 := (u j).chord_lt X.c_lt hFD hr2 hyD haD (by
          rw [dist_eq_norm,dist_eq_norm]; exact hSy a ha)
        rw [dist_eq_norm,norm_sub_rev] at h3
        have h4 := hrra t ht
        have h5 := norm_sub_le_norm_sub_add_norm_sub a y t.1
        have h6 := (hRad t).pos
        have h7 := norm_sub_le_norm_sub_add_norm_sub ((u j).U a) (X.F a) (X.F t)
        have h8 := hFD a haD t.1 (hroomA t (mem_closedBall_self hδ.le))
        have h9 : X.c*‖a-t.1‖ ≤ ‖a-t.1‖ := mul_le_of_le_one_left (norm_nonneg _) X.c_lt.le
        have h10 := (hRad t).inactive i hna a (by
          rw [mem_ball,dist_eq_norm]; change ‖a-t.1‖ < _; linarith) ((u j).U a) (by
          change ‖(u j).U a-X.F t‖ ≤ ‖a-t.1‖+_
          have := hclose a haD
          have := hj5 t ht
          linarith)
        exact h10.ne hi)
    rw [ncard_coe_finset] at h2
    exact h2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  · have hmain : ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ t ∈ cen, ∀ (hR : 0 < R) (hR1 : R ≤ 1/2), ∀ W ∈ ball t.1 (ρs t),
        17/20*R ≤ ⟪X.ν,W⟫ →
        (∀ i, ‖(mkStep X.ν X.unit ε R hε hε1 hR hR1).map k P (u j).U X.F W-X.q i‖ ≤ ‖W-X.p i‖) →
        (∀ a ∈ run.verts, ‖(mkStep X.ν X.unit ε R hε hε1 hR hR1).map k P (u j).U X.F W-(u j).U a‖ ≤
          ‖W-a‖) →
        ContactCenter.FullOut (X.center t) X.ν
          ((mkStep X.ν X.unit ε R hε hε1 hR hR1).map k P (u j).U X.F) (u j).U
          run.verts_finite.toFinset R T lam (ϑ t) (fun J₀ => J₀ = J t) W ∧
        (⟪X.ν,W⟫ ≤ 2*ε^8 → ‖X.F ((mkStep X.ν X.unit ε R hε hε1 hR hR1).ctr W)-
          (mkStep X.ν X.unit ε R hε hε1 hR hR1).core k P (u j).U W‖ ≤ f.C*ε^13) := by
      refine (Finset.eventually_all cen).mpr fun t ht => ?_
      have b0 := (hle t).1
      have b1 : ρ' t ≤ δ/2 := b0.trans ((min_le_left _ _).trans (min_le_left _ _))
      have b2 : ρ' t ≤ ρ t.1 := b0.trans ((min_le_right _ _).trans (min_le_left _ _))
      have b3 : ρ' t ≤ ρc t := b0.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hbD : ball t.1 (ρ' t) ⊆ D := fun y hy => by
        refine hroomA t (closedBall_subset_closedBall (by linarith : ρ' t ≤ δ) (ball_subset_closedBall hy))
      let mp : (X.center t).PieceMap (κ t.1) (ρ' t) (u j).U :=
        { num := (u j).num
          Q := (u j).Q
          B := (u j).B
          closed := (u j).closed
          convex := (u j).convex
          isom := (u j).isom
          formula := fun a y hy hyb => (u j).formula a y hy (hbD hyb)
          cover := fun y hy => (u j).cover (hbD hy)
          low := fun a ha z hz => by
            obtain ⟨y,hyQ,hyb⟩ := ha
            exact hlow j t.1 t.2 (X.center t).V (X.center t).V_eq a
              ⟨y,⟨hyQ,ball_subset_ball b2 hyb⟩,hbD hyb⟩ z hz }
      have hmc : mp.Controlled (J t) lam := by
        intro a y hy I hI
        obtain ⟨B,h1,h2,h3⟩ := hj1 t ht a y ⟨hy.1,hbD hy.2⟩ (lt_of_lt_of_le hy.2 b3) I hI
        exact ⟨B,h1,h2,fun z hz hzI => h3 z ⟨hz.1,hbD hz.2⟩ hzI⟩
      have h1 := hfull t ε hε hε1 (hsmall ε hε hεε t ht) (u j).U (u j).lip mp
        (fun y hy => (hclose y (hbD hy)).trans hj2.le) P hP hPJ run.verts_finite.toFinset
        (run.newMarks (Z := X.center t) rfl rfl hH ((hle t).2.2.trans interior_subset))
        (fun a ha => by
          have ha' := run.verts_finite.mem_toFinset.mp ha
          exact ⟨hvD a ha',(hclose a ha'.1.1).trans hj2.le⟩)
      filter_upwards [h1] with R h2 hR hR1 W hW hRW hold hnew
      obtain ⟨h3,h4⟩ := h2 hR hR1 W (ball_subset_ball (min_le_left _ _) hW) hRW hold
        (fun a ha => hnew a (run.verts_finite.mem_toFinset.mp ha))
      refine ⟨h3.mono fun J₀ h => ?_,fun h => (h4 h).trans ?_⟩
      · rw [h]; exact ⟨hmc,hJ t⟩
      · exact mul_le_mul_of_nonneg_right (hC₀ t ht) (by positivity)
    filter_upwards [hmain] with R h hR hR1 t ht using h t ht hR hR1

end StripSetup
end PL