module

public import StripAngle
public import StripPairs
public import LipCompact

@[expose] public section

/-! Strict shortness of the strip map with an angular term on pairs of points
which are admissible for all marks (§11). The angular terms of the two points are
arbitrary vectors of the frame, so that the same statement serves a map with
constant angle and the exterior maps of the cofaces. -/

noncomputable section
open Set Metric Topology Filter
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL

/-- Variation of the amplitude, weighted with the smaller radius. -/
theorem ampl_var {α Λ r₁ r r' : ℝ} (h1 : 0 < r₁) (hΛ : 0 < Λ) (hα0 : 0 ≤ α) (hα : α ≤ 1) (hr' : 0 < r')
    (h : r' ≤ r) : |ampl α Λ r₁ r-ampl α Λ r₁ r'| *r' ≤ cutC/Λ*(r-r') := by
  have hC := cutC_ge
  have h2 := (convex_Icc r' r).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := ampl α Λ r₁)
    (C := cutC/Λ/r') (fun x (hx : x ∈ Icc r' r) => (ampl_smooth h1 (hr'.trans_le hx.1)).differentiableAt (by simp))
    (fun x (hx : x ∈ Icc r' r) => by
      have hx0 : 0 < x := hr'.trans_le hx.1
      have h3 := ampl_rderiv h1 hΛ hα0 hα hx0
      rw [abs_mul,abs_of_pos hx0] at h3
      rw [Real.norm_eq_abs,le_div_iff₀ hr']
      calc _ ≤ |deriv (ampl α Λ r₁) x| *x := mul_le_mul_of_nonneg_left hx.1 (abs_nonneg _)
        _ = x*|deriv (ampl α Λ r₁) x| := mul_comm _ _
        _ ≤ _ := h3) (left_mem_Icc.mpr h) (right_mem_Icc.mpr h)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h)] at h2
  calc _ ≤ cutC/Λ/r'*(r-r')*r' := mul_le_mul_of_nonneg_right h2 hr'.le
    _ = _ := by field_simp

namespace StripSetup
variable {d N : ℕ} {ι : Type} [Fintype ι] {X : StripSetup d N ι}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {lam T : ℝ} {s : ℕ} {k : Kernel d} {f : X.Family lam T s} {ε : ℝ}

namespace Stage
variable (S : Stage k f ε)

/-- The strip map with the angular term `g`. -/
def Phi (fr : X.Frame H) (a : ℝ → ℝ) (R : ℝ) (hR : 0 < R) (hR1 : R ≤ 1/2) (W : PL.𝔼 d) (g : H) : PL.𝔼 N :=
  S.fmap R hR hR1 W+a ⟪X.ν,W⟫ • S.frame fr R hR hR1 W g

/-- Smooth strip above the layer. -/
theorem fmap_top {R : ℝ} {hR : 0 < R} {hR1 : R ≤ 1/2} {W : PL.𝔼 d} (h : 4*ε^8 ≤ ⟪X.ν,W⟫) :
    S.fmap R hR hR1 W = X.F W :=
  mkStep.map_top (hν := X.unit) (hε := S.hε) (hε1 := S.hε1) (hR := hR) (hR1 := hR1) k S.P S.U X.F h

theorem fmap_eventually {R : ℝ} {hR : 0 < R} {hR1 : R ≤ 1/2} {W : PL.𝔼 d} (h : 4*ε^8 < ⟪X.ν,W⟫) :
    S.fmap R hR hR1 =ᶠ[𝓝 W] X.F := by
  have hO : IsOpen {W : PL.𝔼 d | 4*ε^8 < ⟪X.ν,W⟫} :=
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  filter_upwards [hO.mem_nhds h] with W' h'
  exact S.fmap_top (le_of_lt h')

theorem frame_top (fr : X.Frame H) {R : ℝ} {hR : 0 < R} {hR1 : R ≤ 1/2} {W : PL.𝔼 d}
    (h : 4*ε^8 < ⟪X.ν,W⟫) (hW : W ∈ X.Ω) : S.frame fr R hR hR1 W = fr.b W := by
  ext1 x
  change orthQ (fderiv ℝ (S.fmap R hR hR1) W) (fr.b W x) = _
  rw [(S.fmap_eventually h).fderiv_eq]
  exact orthQ_fix fun z => fr.perp W hW z x

/-- Distance to the smooth strip at points where the jump is small. -/
theorem fmap_near {R : ℝ} {hR : 0 < R} {hR1 : R ≤ 1/2} {W : PL.𝔼 d} (hW : W ∈ X.Ω)
    (hc : (mkStep X.ν X.unit ε R S.hε S.hε1 hR hR1).ctr W ∈ X.Ω) (hr : 0 < ⟪X.ν,W⟫) (hRW : R ≤ 2*⟪X.ν,W⟫)
    {j : ℝ} (hj0 : 0 ≤ j) (hj : ⟪X.ν,W⟫ ≤ 2*ε^8 → ‖X.F ((mkStep X.ν X.unit ε R S.hε S.hε1 hR hR1).ctr W)-
      (mkStep X.ν X.unit ε R S.hε S.hε1 hR hR1).core k S.P S.U W‖ ≤ j) :
    ‖S.fmap R hR hR1 W-X.F W‖ ≤ j+4*ε^10 := by
  have h1 := mkStep.ctr_sub (hν := X.unit) (hε := S.hε) (hε1 := S.hε1) (hR := hR) (hR1 := hR1) (W := W) hr hRW
  have h2 : ‖X.F ((mkStep X.ν X.unit ε R S.hε S.hε1 hR hR1).ctr W)-X.F W‖ ≤ 4*ε^10 := by
    have h3 := X.short _ hc W hW
    rw [dist_eq_norm,dist_eq_norm] at h3
    exact (h3.trans (mul_le_of_le_one_left (norm_nonneg _) X.c_lt.le)).trans h1
  have h3 : ‖S.fmap R hR hR1 W-X.F ((mkStep X.ν X.unit ε R S.hε S.hε1 hR hR1).ctr W)‖ ≤ j := by
    rcases le_or_gt ⟪X.ν,W⟫ (2*ε^8) with h | h
    · set a := cutUp (⟪X.ν,W⟫/ε^8) with ha
      have e1 : S.fmap R hR hR1 W-X.F ((mkStep X.ν X.unit ε R S.hε S.hε1 hR hR1).ctr W) =
          -((1-a^2) • (X.F ((mkStep X.ν X.unit ε R S.hε S.hε1 hR hR1).ctr W)-
            (mkStep X.ν X.unit ε R S.hε S.hε1 hR hR1).core k S.P S.U W)) := by
        have e2 : S.fmap R hR hR1 W = (1-a^2) • (mkStep X.ν X.unit ε R S.hε S.hε1 hR hR1).core k S.P S.U W+
          a^2 • X.F ((mkStep X.ν X.unit ε R S.hε S.hε1 hR hR1).ctr W) := rfl
        rw [e2]; module
      have ha0 : 0 ≤ a^2 := sq_nonneg _
      have ha1 : a^2 ≤ 1 := pow_le_one₀ (cutUp_nonneg _) (cutUp_le _)
      rw [e1,norm_neg,norm_smul,Real.norm_of_nonneg (by linarith)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans (hj h)
    · have e2 : S.fmap R hR hR1 W = X.F ((mkStep X.ν X.unit ε R S.hε S.hε1 hR hR1).ctr W) :=
        mkStep.map_high (hν := X.unit) (hε := S.hε) (hε1 := S.hε1) (hR := hR) (hR1 := hR1) k S.P S.U X.F h.le
      rw [e2,sub_self,norm_zero]; exact hj0
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h3 h2)

/-- The compact set of strip points under consideration. -/
def box (f : X.Family lam T s) (R r₀ : ℝ) : Set (PL.𝔼 d) :=
  (⋃ t ∈ f.cen, closedBall t.1 (f.ρs t/2)) ∩ {W | 17/20*R ≤ ⟪X.ν,W⟫ ∧ ⟪X.ν,W⟫ ≤ r₀}

theorem slab_closed (ν : PL.𝔼 d) (a b : ℝ) : IsClosed {W : PL.𝔼 d | a ≤ ⟪ν,W⟫ ∧ ⟪ν,W⟫ ≤ b} := by
  have h : Continuous fun W : PL.𝔼 d => ⟪ν,W⟫ := continuous_const.inner continuous_id
  exact (isClosed_le continuous_const h).inter (isClosed_le h continuous_const)

theorem box_compact (R r₀ : ℝ) : IsCompact (box f R r₀) :=
  (f.cen.isCompact_biUnion fun _ _ => isCompact_closedBall _ _).inter_right (slab_closed _ _ _)

theorem box_mem {R r₀ : ℝ} {W : PL.𝔼 d} (h : W ∈ box f R r₀) :
    ∃ t ∈ f.cen, W ∈ closedBall t.1 (f.ρs t/2) := by
  obtain ⟨t,ht,h1⟩ := mem_iUnion₂.mp h.1
  exact ⟨t,ht,h1⟩

theorem box_Ω {R r₀ : ℝ} {W : PL.𝔼 d} (h : W ∈ box f R r₀) : W ∈ X.Ω := by
  obtain ⟨t,_,h1⟩ := box_mem h
  exact f.half_Ω t h1

theorem ctr_Ω (hctr : ∀ t ∈ f.cen, 4*ε^10 ≤ f.ρs t/2) {R r₀ : ℝ} (hR : 0 < R) (hR1 : R ≤ 1/2) {W : PL.𝔼 d}
    (h : W ∈ box f R r₀) : (mkStep X.ν X.unit ε R S.hε S.hε1 hR hR1).ctr W ∈ X.Ω := by
  obtain ⟨t,ht,h1⟩ := box_mem h
  refine f.sub (f.ball_sub t ?_)
  have hr : 0 < ⟪X.ν,W⟫ := by linarith [h.2.1]
  have h2 := mkStep.ctr_sub (hν := X.unit) (hε := S.hε) (hε1 := S.hε1) (hR := hR) (hR1 := hR1) (W := W) hr
    (show R ≤ 2*⟪X.ν,W⟫ by linarith [h.2.1])
  rw [mem_closedBall,dist_eq_norm] at h1 ⊢
  have h3 := norm_sub_le_norm_sub_add_norm_sub ((mkStep X.ν X.unit ε R S.hε S.hε1 hR hR1).ctr W) W t.1
  linarith [hctr t ht]

set_option maxHeartbeats 2000000 in
/-- Pairs of points near the cut, when the amplitude is small. -/
theorem low_pairs (fr : X.Frame H) (hlam : 0 < lam) (hlam2 : 32*lam ≤ 1)
    (hctr : ∀ t ∈ f.cen, 4*ε^10 ≤ f.ρs t/2) (s1 : 8*(cutC*f.C)^2*ε^8 ≤ 1-X.c) (s2 : 8*(cutC*f.C)*ε^5 < 1-X.c)
    (s3 : X.c*(1+5*cutC*ε^2)+2*(cutC*f.C)*ε^5 < 1) :
    ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ (hR : 0 < R) (hR1 : R ≤ 1/2), ∃ α₀ : ℝ, 0 < α₀ ∧ ∃ c₁ : ℝ, 0 ≤ c₁ ∧ c₁ < 1 ∧
      ∀ α : ℝ, 0 ≤ α → α ≤ α₀ →
      (∀ W ∈ box f R 1, ∀ g : H, ‖g‖ ≤ 1 →
        (∀ s, ‖S.fmap R hR hR1 W+α • S.frame fr R hR hR1 W g-S.vals s‖ ≤ ‖W-S.pts s‖) →
        ‖S.fmap R hR hR1 W-X.F W‖ ≤ f.C*ε^13+5*ε^10) ∧
      ∀ W ∈ box f R 1, ∀ W' ∈ box f R 1, ∀ g g' : H, ‖g‖ ≤ 1 → ‖g'‖ ≤ 1 →
        (∀ s, ‖S.fmap R hR hR1 W+α • S.frame fr R hR hR1 W g-S.vals s‖ ≤ ‖W-S.pts s‖) →
        (∀ s, ‖S.fmap R hR hR1 W'+α • S.frame fr R hR hR1 W' g'-S.vals s‖ ≤ ‖W'-S.pts s‖) →
        ∀ ℓ, ‖W-W'‖ ≤ ℓ → ‖g-g'‖ ≤ ℓ →
        ‖(S.fmap R hR hR1 W+α • S.frame fr R hR hR1 W g)-
          (S.fmap R hR hR1 W'+α • S.frame fr R hR hR1 W' g')‖ ≤ c₁*ℓ := by
  classical
  have hε := S.hε
  filter_upwards [S.full] with R hfull hR hR1
  set st := mkStep X.ν X.unit ε R S.hε S.hε1 hR hR1 with hst
  set φ := S.fmap R hR hR1 with hφ
  let K := box f R 1
  have hK : IsCompact K := box_compact R 1
  have hKr {W} (h : W ∈ K) : 0 < ⟪X.ν,W⟫ ∧ R ≤ 2*⟪X.ν,W⟫ :=
    ⟨by linarith [h.2.1],by linarith [h.2.1]⟩
  let U₀ : Set (PL.𝔼 d) := ({W | R < 2*⟪X.ν,W⟫} ∩ st.ctr ⁻¹' X.Ω) ∩ X.Ω
  have hU₀ : IsOpen U₀ := by
    refine (IsOpen.inter ?_ (X.isOpen.preimage mkStep.ctr_smooth.continuous)).inter X.isOpen
    exact isOpen_lt continuous_const (continuous_const.mul (continuous_const.inner continuous_id))
  have hKU : K ⊆ U₀ := fun W h => ⟨⟨show R < 2*⟪X.ν,W⟫ by linarith [h.2.1],S.ctr_Ω hctr hR hR1 h⟩,box_Ω h⟩
  have hsm : ContDiffOn ℝ ∞ φ U₀ := fun W h => by
    have h0 : 0 < ⟪X.ν,W⟫ := by
      have h1 : R < 2*⟪X.ν,W⟫ := h.1.1
      linarith
    exact (mkStep.contDiffAt_map k S.lipP S.lipU h0
      (X.smooth_inf.contDiffAt (X.isOpen.mem_nhds h.1.2))).contDiffWithinAt
  have hφc : ContinuousOn φ K := hsm.continuousOn.mono hKU
  let A : Set (PL.𝔼 d) := {W ∈ K | ∀ s, ‖φ W-S.vals s‖ ≤ ‖W-S.pts s‖}
  have hA : IsCompact A := by
    have h1 : IsCompact (K ∩ ⋂ s, {W ∈ K | ‖φ W-S.vals s‖ ≤ ‖W-S.pts s‖}) := by
      refine hK.inter_right (isClosed_iInter fun s => ?_)
      exact hK.isClosed.isClosed_le (hφc.sub continuousOn_const).norm
        (continuousOn_id.sub continuousOn_const).norm
    refine h1.of_isClosed_subset ?_ (fun W h => ⟨h.1,mem_iInter.mpr fun s => ⟨h.1,h.2 s⟩⟩)
    have h2 : A = K ∩ ⋂ s, {W ∈ K | ‖φ W-S.vals s‖ ≤ ‖W-S.pts s‖} := by
      ext W; constructor
      · exact fun h => ⟨h.1,mem_iInter.mpr fun s => ⟨h.1,h.2 s⟩⟩
      · exact fun h => ⟨h.1,fun s => (mem_iInter.mp h.2 s).2⟩
    rw [h2]; exact h1.isClosed
  -- information at the admissible points of the strip map
  have hinfo {W} (h : W ∈ A) (t) (ht : t ∈ f.cen) (hWt : W ∈ closedBall t.1 (f.ρs t/2)) :=
    hfull hR hR1 t ht W (f.half_mem t hWt) h.1.2.1 (fun i => h.2 (Sum.inl i))
      (fun a ha => h.2 (Sum.inr ⟨a,S.mem_V.mpr ha⟩))
  have hC0 : 0 ≤ f.C := f.C_pos.le
  have hjump {W} (h : W ∈ A) : ⟪X.ν,W⟫ ≤ 2*ε^8 → ‖X.F (st.ctr W)-st.core k S.P S.U W‖ ≤ f.C*ε^13 := by
    obtain ⟨t,ht,hWt⟩ := box_mem h.1
    exact (hinfo h t ht hWt).2
  have hder {W} (h : W ∈ A) : (∀ z, z ≠ 0 → ‖fderiv ℝ φ W z‖ < ‖z‖) ∧
      Function.Injective (fderiv ℝ φ W) := by
    obtain ⟨t,ht,hWt⟩ := box_mem h.1
    obtain ⟨h1,-⟩ := hinfo h t ht hWt
    obtain ⟨D,e1,e2,-,e4⟩ := h1.deriv
    have e5 : fderiv ℝ φ W = D := e1.fderiv
    rw [e5]
    exact ⟨e2,injective_of_near (J := f.J t) (l := 2*lam) (by linarith) (e4 _ rfl)⟩
  have hpair : ∀ W ∈ A, ∀ W' ∈ A, W ≠ W' → ‖φ W-φ W'‖ < ‖W-W'‖ := by
    intro W hW W' hW' hne
    refine mkStep.pair_strict (hν := X.unit) (hε := S.hε) (hε1 := S.hε1) (hR := hR) (hR1 := hR1) k
      S.lipP S.lipU X.c_nonneg hC0 s1 s2 s3 (hKr hW.1).2 (hKr hW'.1).2 ?_ (hjump hW) (hjump hW') hne
    have h1 := X.short _ (hKU hW.1).1.2 _ (hKU hW'.1).1.2
    rwa [dist_eq_norm,dist_eq_norm] at h1
  obtain ⟨O₁,hO₁,hAO₁,hO₁U,c₀,hc₀0,hc₀1,hc₀⟩ := short_near_compact hA hU₀ (fun W h => hKU h.1)
    (hsm.of_le (by simp)) hpair (fun W hW => (hder hW).1)
  -- a neighbourhood with injective derivative and small distance to the smooth strip
  have hε10 : 0 < ε^10 := by positivity
  have hdc : ContinuousOn (fderiv ℝ φ) U₀ := hsm.continuousOn_fderiv_of_isOpen hU₀ (by simp)
  let O₂ : Set (PL.𝔼 d) := (O₁ ∩ (U₀ ∩ fderiv ℝ φ ⁻¹' {L | Function.Injective L})) ∩
    (U₀ ∩ (fun W => ‖φ W-X.F W‖) ⁻¹' Iio (f.C*ε^13+5*ε^10))
  have hFc : ContinuousOn X.F U₀ := X.F_continuousOn.mono fun W h => h.2
  have hO₂ : IsOpen O₂ := (hO₁.inter (hdc.isOpen_inter_preimage hU₀ ContinuousLinearMap.isOpen_injective)).inter
    ((hsm.continuousOn.sub hFc).norm.isOpen_inter_preimage hU₀ isOpen_Iio)
  have hAO₂ : A ⊆ O₂ := by
    intro W hW
    refine ⟨⟨hAO₁ hW,hKU hW.1,(hder hW).2⟩,hKU hW.1,?_⟩
    have h1 := S.fmap_near (hKU hW.1).2 (hKU hW.1).1.2 (hKr hW.1).1 (hKr hW.1).2
      (by positivity : 0 ≤ f.C*ε^13) (hjump hW)
    change ‖φ W-X.F W‖ < f.C*ε^13+5*ε^10
    exact lt_of_le_of_lt h1 (by linarith)
  obtain ⟨K₂,hK₂,hAK₂,hK₂O⟩ := exists_compact_between hA hO₂ hAO₂
  -- Lipschitz bound for the frame
  have hfrs : ContDiffOn ℝ 1 (S.frame fr R hR hR1) O₂ := by
    intro W hW
    have h1 : ContDiffAt ℝ ∞ φ W := hsm.contDiffAt (hU₀.mem_nhds hW.1.2.1)
    have h2 : ContDiffAt ℝ 1 (fderiv ℝ φ) W := h1.fderiv_right (by simp)
    have h3 : ContDiffAt ℝ 1 fr.b W :=
      (fr.smooth.contDiffAt (X.isOpen.mem_nhds hW.1.2.1.2)).of_le (by simp)
    exact ((contDiffAt_orthQ h2 hW.1.2.2).clm_comp h3).contDiffWithinAt
  obtain ⟨LB,hLB,hLB'⟩ := lip_on_compact hK₂ hO₂ hK₂O hfrs
  -- points outside the neighbourhood violate a mark definitely
  have hout : ∃ e > 0, ∀ W ∈ K, W ∉ interior K₂ → ∃ s, ‖W-S.pts s‖+e < ‖φ W-S.vals s‖ := by
    by_contra hcon
    push_neg at hcon
    have hj (j : ℕ) : (0:ℝ) < 1/((j:ℝ)+1) := by positivity
    choose x hxK hxn hxs using fun j : ℕ => hcon _ (hj j)
    obtain ⟨a,ha,ψ,hψ,hx⟩ := hK.tendsto_subseq hxK
    have hxφ : Tendsto (fun j => φ (x (ψ j))) atTop (𝓝 (φ a)) :=
      (hsm.continuousOn.continuousAt (hU₀.mem_nhds (hKU ha))).tendsto.comp hx
    have h0 : Tendsto (fun j => 1/((ψ j:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop
    have haA : a ∈ A := by
      refine ⟨ha,fun s => ?_⟩
      have h1 := (hxφ.sub_const (S.vals s)).norm
      have h2 := ((hx.sub_const (S.pts s)).norm).add h0
      rw [add_zero] at h2
      exact le_of_tendsto_of_tendsto' h1 h2 fun j => hxs (ψ j) s
    obtain ⟨j,hj⟩ := (hx.eventually_mem (isOpen_interior.mem_nhds (hAK₂ haA))).exists
    exact hxn _ hj
  obtain ⟨e,he,hout⟩ := hout
  have hc1 : 0 < 1-c₀ := by linarith
  refine ⟨min e ((1-c₀)/(2*(1+LB))),lt_min he (by positivity),(1+c₀)/2,by linarith,by linarith,
    fun α hα0 hα => ?_⟩
  have hBn {W} (h : W ∈ K) (g : H) : ‖S.frame fr R hR hR1 W g‖ ≤ ‖g‖ := S.frame_norm fr (box_Ω h) g
  have hin (W) (hW : W ∈ K) (g : H) (hg : ‖g‖ ≤ 1)
      (had : ∀ s, ‖φ W+α • S.frame fr R hR hR1 W g-S.vals s‖ ≤ ‖W-S.pts s‖) : W ∈ K₂ := by
    by_contra hn
    obtain ⟨s,hs⟩ := hout W hW fun h => hn (interior_subset h)
    have h1 : ‖α • S.frame fr R hR hR1 W g‖ ≤ e := by
      rw [norm_smul,Real.norm_of_nonneg hα0]
      calc _ ≤ e*1 := mul_le_mul (hα.trans (min_le_left _ _)) ((hBn hW g).trans hg) (norm_nonneg _) he.le
        _ = e := mul_one e
    have h2 : φ W-S.vals s = (φ W+α • S.frame fr R hR hR1 W g-S.vals s)-α • S.frame fr R hR hR1 W g := by
      abel
    have h3 := norm_sub_le (φ W+α • S.frame fr R hR hR1 W g-S.vals s) (α • S.frame fr R hR hR1 W g)
    rw [← h2] at h3
    linarith [had s]
  refine ⟨fun W hW g hg had => le_of_lt (hK₂O (hin W hW g hg had)).2.2,?_⟩
  intro W hW W' hW' g g' hg hg' had had' ℓ hℓ hℓg
  have m1 := hin W hW g hg had
  have m2 := hin W' hW' g' hg' had'
  have b1 := hc₀ W (hK₂O m1).1.1 W' (hK₂O m2).1.1
  have b2 := hLB' W m1 W' m2
  have e1 : (φ W+α • S.frame fr R hR hR1 W g)-(φ W'+α • S.frame fr R hR hR1 W' g') =
      (φ W-φ W')+α • (S.frame fr R hR hR1 W (g-g')+
        (S.frame fr R hR hR1 W-S.frame fr R hR hR1 W') g') := by
    rw [map_sub,_root_.sub_apply]; module
  have hℓ0 : 0 ≤ ℓ := (norm_nonneg _).trans hℓ
  have b3 : ‖S.frame fr R hR hR1 W (g-g')+(S.frame fr R hR hR1 W-S.frame fr R hR hR1 W') g'‖ ≤
      (1+LB)*ℓ := by
    refine (norm_add_le _ _).trans ?_
    have q1 := (hBn hW (g-g')).trans hℓg
    have q2 := ((S.frame fr R hR hR1 W-S.frame fr R hR hR1 W').le_opNorm g').trans
      (mul_le_mul b2 hg' (norm_nonneg _) (by positivity))
    have q3 := mul_le_mul_of_nonneg_left hℓ hLB
    linarith
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg hα0]
  have b4 : α*‖S.frame fr R hR hR1 W (g-g')+(S.frame fr R hR hR1 W-S.frame fr R hR hR1 W') g'‖ ≤
      (1-c₀)/2*ℓ := by
    calc _ ≤ (1-c₀)/(2*(1+LB))*((1+LB)*ℓ) :=
          mul_le_mul (hα.trans (min_le_right _ _)) b3 (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  have b5 := b1.trans (mul_le_mul_of_nonneg_left hℓ hc₀0)
  linarith

end Stage

set_option maxHeartbeats 2000000 in
/-- Strict shortness on all pairs of points which are admissible for all marks. -/
theorem Family.exists_pairs (f : X.Family lam T s) (k : Kernel d) (fr : X.Frame H) (hlam : 0 < lam)
    (hlam2 : 32*lam ≤ 1) {am : ℝ} (ham0 : 0 ≤ am) (ham1 : am ≤ 1) (hK1 : ampK*am ≤ X.gap/8) :
    ∃ r₀ > 0, r₀ ≤ 1 ∧ ∀ Λ, 1 ≤ Λ → ∀ r₁, 0 < r₁ → r₁ ≤ r₀ → ∃ ε₁ > 0, ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ S : Stage k f ε,
      ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ (hR : 0 < R) (hR1 : R ≤ 1/2), ∀ᶠ α in 𝓝[>] (0:ℝ), ∃ c₁ : ℝ, 0 ≤ c₁ ∧ c₁ < 1 ∧
      (∀ W ∈ Stage.box f R r₀, ∀ g : H, ‖g‖ ≤ am*⟪X.ν,W⟫ →
        (∀ s, ‖S.Phi fr (ampl α Λ r₁) R hR hR1 W g-S.vals s‖ ≤ ‖W-S.pts s‖) →
        ‖S.fmap R hR hR1 W-X.F W‖ ≤ f.C*ε^13+5*ε^10) ∧
      ∀ W ∈ Stage.box f R r₀, ∀ W' ∈ Stage.box f R r₀, ∀ g g' : H, ‖g‖ ≤ am*⟪X.ν,W⟫ → ‖g'‖ ≤ am*⟪X.ν,W'⟫ →
        (∀ s, ‖S.Phi fr (ampl α Λ r₁) R hR hR1 W g-S.vals s‖ ≤ ‖W-S.pts s‖) →
        (∀ s, ‖S.Phi fr (ampl α Λ r₁) R hR hR1 W' g'-S.vals s‖ ≤ ‖W'-S.pts s‖) →
        ∀ ℓ, ‖W-W'‖ ≤ ℓ → ‖g-g'‖ ≤ X.gap/8*ℓ →
        ‖S.Phi fr (ampl α Λ r₁) R hR hR1 W g-S.Phi fr (ampl α Λ r₁) R hR hR1 W' g'‖ ≤ c₁*ℓ := by
  classical
  have hg := X.gap_pos
  have hg1 := X.gap_le
  have hC := cutC_ge
  have hCf := f.C_pos
  have hamg : am ≤ X.gap/8 := (le_mul_of_one_le_left ham0 ampK_ge).trans hK1
  have hCam : cutC*am ≤ X.gap/8 := (mul_le_mul_of_nonneg_right (by unfold ampK; linarith) ham0).trans hK1
  have hc : 0 < 1-X.c := sub_pos.mpr X.c_lt
  have hc0 := X.c_nonneg
  obtain ⟨Lb,hLb,hLb'⟩ := lip_on_compact f.compact X.isOpen f.sub (fr.smooth.of_le (by simp))
  obtain ⟨δ,hδ,hδt⟩ : ∃ δ > 0, ∀ t ∈ f.cen, δ ≤ f.ρs t/2 := by
    obtain ⟨δ,hδ,h⟩ := exists_small (p := fun r => ∀ t ∈ f.cen, r ≤ f.ρs t/2)
      ((Finset.eventually_all f.cen).mpr fun t _ => by
        filter_upwards [Ioo_mem_nhdsGT (half_pos (f.ρs_pos t))] with x hx using hx.2.le)
    exact ⟨δ,hδ,h δ hδ le_rfl⟩
  -- the smooth strip on near pairs
  have hnear (R r₀ : ℝ) (W) (hW : W ∈ Stage.box f R r₀) (W') (hd : ‖W-W'‖ < δ) :
      ‖X.F W-X.F W'‖ ≤ (1-X.gap/2)*‖W-W'‖ := by
    obtain ⟨t,ht,hWt⟩ := Stage.box_mem hW
    have hbΩ : ball t.1 (f.ρs t) ⊆ X.Ω := (ball_subset_closedBall.trans (f.ball_sub t)).trans f.sub
    have hW' : W' ∈ ball t.1 (f.ρs t) := by
      rw [mem_ball,dist_eq_norm]
      rw [mem_closedBall,dist_eq_norm] at hWt
      have h6 := norm_sub_le_norm_sub_add_norm_sub W' W t.1
      rw [norm_sub_rev W' W] at h6
      linarith [hδt t ht]
    exact (convex_ball t.1 (f.ρs t)).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
      (f := X.F) (f' := fderiv ℝ X.F) (C := 1-X.gap/2)
      (fun y hy => (((X.smooth.contDiffAt (X.isOpen.mem_nhds (hbΩ hy))).differentiableAt
        (by norm_num)).hasFDerivAt).hasFDerivWithinAt)
      (fun y hy => ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun z => by
        refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (by linarith) (norm_nonneg z)) |>.2
        refine (X.strict y (hbΩ hy) z).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg X.gap]) (sq_nonneg _)) hW' (f.half_mem t hWt)
  have hfar (W) (hW : W ∈ X.Ω) (W') (hW' : W' ∈ X.Ω) : ‖X.F W-X.F W'‖ ≤ X.c*‖W-W'‖ := by
    rw [← dist_eq_norm,← dist_eq_norm]; exact X.short W hW W' hW'
  let r₀ := min (min 1 (X.gap/(16*(Lb+1)))) ((1-X.c)*δ/8)
  have hr₀ : 0 < r₀ := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have r1 : r₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have r2 : Lb*r₀ ≤ X.gap/16 := by
    have h1 : r₀ ≤ X.gap/(16*(Lb+1)) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have r3 : r₀ ≤ (1-X.c)*δ/8 := min_le_right _ _
  refine ⟨r₀,hr₀,r1,fun Λ hΛ r₁ hr₁ hr₁0 => ?_⟩
  have hΛ0 : 0 < Λ := by linarith
  have hCΛ : am*(cutC/Λ) ≤ X.gap/8 := by
    have h1 : cutC/Λ ≤ cutC := div_le_self (by linarith) hΛ
    calc _ ≤ am*cutC := mul_le_mul_of_nonneg_left h1 ham0
      _ = cutC*am := mul_comm _ _
      _ ≤ _ := hCam
  obtain ⟨r₄,hr₄,hr₄e⟩ : ∃ r₄ > 0, r₄ = r₁*Real.exp (-Λ) := ⟨_,mul_pos hr₁ (Real.exp_pos _),rfl⟩
  have hr₄1 : r₄ ≤ r₀ := by
    rw [hr₄e]
    refine le_trans (mul_le_of_le_one_right hr₁.le ?_) hr₁0
    rw [Real.exp_le_one_iff]; linarith
  obtain ⟨ε₁,hε₁,hsmall⟩ := exists_small
    (p := fun ε => (((8*ε^8 < r₄ ∧ f.C*ε^13+5*ε^10+4*ε^8 < X.gap/32*r₄) ∧
      (8*(cutC*f.C)^2*ε^8 < 1-X.c ∧ 8*(cutC*f.C)*ε^5 < 1-X.c)) ∧
      5*(X.c*cutC)*ε^2+2*(cutC*f.C)*ε^5 < 1-X.c) ∧ ∀ t ∈ f.cen, 4*ε^10 < f.ρs t/2) (by
      have q1 := small_eventually (fun x => 8*x^8) (by fun_prop) (by simp) hr₄
      have q2 := small_eventually (fun x => f.C*x^13+5*x^10+4*x^8) (by fun_prop) (by simp)
        (by positivity : 0 < X.gap/32*r₄)
      have q3 := small_eventually (fun x => 8*(cutC*f.C)^2*x^8) (by fun_prop) (by simp) hc
      have q4 := small_eventually (fun x => 8*(cutC*f.C)*x^5) (by fun_prop) (by simp) hc
      have q5 := small_eventually (fun x => 5*(X.c*cutC)*x^2+2*(cutC*f.C)*x^5) (by fun_prop) (by simp) hc
      exact (((q1.and q2).and (q3.and q4)).and q5).and ((Finset.eventually_all f.cen).mpr fun t _ =>
        small_eventually (fun x => 4*x^10) (by fun_prop) (by simp) (half_pos (f.ρs_pos t))))
  refine ⟨ε₁,hε₁,fun ε hε hεε S => ?_⟩
  obtain ⟨⟨⟨⟨v1,v2⟩,v3,v4⟩,v5⟩,v6⟩ := hsmall ε hε hεε
  have hε8 : 0 < ε^8 := by positivity
  have hbox {R : ℝ} {W} (h : W ∈ Stage.box f R r₀) : W ∈ Stage.box f R 1 := ⟨h.1,h.2.1,h.2.2.trans r1⟩
  filter_upwards [S.low_pairs fr hlam hlam2 (fun t ht => (v6 t ht).le) v3.le v4 (by linarith)]
    with R hlow hR hR1
  obtain ⟨α₀,hα₀,cl,hcl0,hcl1,hlow⟩ := hlow hR hR1
  have hα1 : ∀ᶠ α in 𝓝[>] (0:ℝ), α < min α₀ 1 :=
    small_eventually (fun R => R) continuous_id rfl (lt_min hα₀ one_pos)
  filter_upwards [hα1,self_mem_nhdsWithin] with α hαm hαp
  have hα0 : 0 ≤ α := le_of_lt hαp
  have hα1 : α ≤ 1 := hαm.le.trans (min_le_right _ _)
  obtain ⟨hcloseL,hpairL⟩ := hlow α hα0 (hαm.le.trans (min_le_left _ _))
  have ha0 (r) : 0 ≤ ampl α Λ r₁ r := hα0.trans (ampl_ge hα1)
  have ha1 (r) : ampl α Λ r₁ r ≤ 1 := ampl_le hα1
  have hpos {W} (h : W ∈ Stage.box f R r₀) : 0 < ⟪X.ν,W⟫ := by linarith [h.2.1]
  have hgn {W} (h : W ∈ Stage.box f R r₀) {g : H} (hg : ‖g‖ ≤ am*⟪X.ν,W⟫) : ‖g‖ ≤ ⟪X.ν,W⟫ :=
    hg.trans (mul_le_of_le_one_left (hpos h).le ham1)
  have hPhiL {W} (h : W ∈ Stage.box f R r₀) (hr : ⟪X.ν,W⟫ ≤ r₄) (g : H) :
      S.Phi fr (ampl α Λ r₁) R hR hR1 W g = S.fmap R hR hR1 W+α • S.frame fr R hR hR1 W g := by
    unfold Stage.Phi
    rw [ampl_low hr₁ hΛ0 (hpos h) (by rw [← hr₄e]; exact hr)]
  have hPhiH {W} (h : W ∈ Stage.box f R r₀) (hr : 4*ε^8 < ⟪X.ν,W⟫) (g : H) :
      S.Phi fr (ampl α Λ r₁) R hR hR1 W g = X.F W+ampl α Λ r₁ ⟪X.ν,W⟫ • fr.b W g := by
    unfold Stage.Phi
    rw [S.fmap_top hr.le,S.frame_top fr hr (Stage.box_Ω h)]
  have hclose (W) (hW : W ∈ Stage.box f R r₀) (g : H) (hg : ‖g‖ ≤ am*⟪X.ν,W⟫)
      (had : ∀ s, ‖S.Phi fr (ampl α Λ r₁) R hR hR1 W g-S.vals s‖ ≤ ‖W-S.pts s‖) :
      ‖S.fmap R hR hR1 W-X.F W‖ ≤ f.C*ε^13+5*ε^10 := by
    rcases le_or_gt ⟪X.ν,W⟫ (4*ε^8) with h | h
    · refine hcloseL W (hbox hW) g ((hgn hW hg).trans (hW.2.2.trans r1)) fun s => ?_
      rw [← hPhiL hW (by linarith) g]; exact had s
    · rw [S.fmap_top h.le,sub_self,norm_zero]; positivity
  let c₁ := max (max (1-X.gap/16) ((1+X.c)/2)) cl
  have c1 : 1-X.gap/16 ≤ c₁ := (le_max_left _ _).trans (le_max_left _ _)
  have c2 : (1+X.c)/2 ≤ c₁ := (le_max_right _ _).trans (le_max_left _ _)
  have c3 : cl ≤ c₁ := le_max_right _ _
  refine ⟨c₁,hcl0.trans c3,max_lt (max_lt (by linarith) (by linarith)) hcl1,hclose,?_⟩
  -- two high points, the second one lower
  have hHH (W) (hW : W ∈ Stage.box f R r₀) (W') (hW' : W' ∈ Stage.box f R r₀) (g g' : H)
      (hg : ‖g‖ ≤ am*⟪X.ν,W⟫) (hg' : ‖g'‖ ≤ am*⟪X.ν,W'⟫) (h : 4*ε^8 < ⟪X.ν,W⟫) (h' : 4*ε^8 < ⟪X.ν,W'⟫)
      (hle : ⟪X.ν,W'⟫ ≤ ⟪X.ν,W⟫) (ℓ : ℝ) (hℓ : ‖W-W'‖ ≤ ℓ) (hℓg : ‖g-g'‖ ≤ X.gap/8*ℓ) :
      ‖S.Phi fr (ampl α Λ r₁) R hR hR1 W g-S.Phi fr (ampl α Λ r₁) R hR hR1 W' g'‖ ≤ c₁*ℓ := by
    have hℓ0 : 0 ≤ ℓ := (norm_nonneg _).trans hℓ
    rw [hPhiH hW h,hPhiH hW' h']
    set a := ampl α Λ r₁ ⟪X.ν,W⟫
    set a' := ampl α Λ r₁ ⟪X.ν,W'⟫
    have n1 (x : H) : ‖fr.b W x‖ = ‖x‖ := fr.norm W (Stage.box_Ω hW) x
    have n2 (x : H) : ‖fr.b W' x‖ = ‖x‖ := fr.norm W' (Stage.box_Ω hW') x
    rcases lt_or_ge ‖W-W'‖ δ with hd | hd
    · have e1 : (X.F W+a • fr.b W g)-(X.F W'+a' • fr.b W' g') =
          ((X.F W-X.F W')+a • fr.b W (g-g'))+((a-a') • fr.b W g'+a' • (fr.b W-fr.b W') g') := by
        rw [map_sub,_root_.sub_apply]; module
      have q1 := hnear R r₀ W hW W' hd
      have q2 : ‖a • fr.b W (g-g')‖ ≤ X.gap/8*ℓ := by
        rw [norm_smul,Real.norm_of_nonneg (ha0 _),n1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (ha1 _)).trans hℓg
      have q3 : ‖(a-a') • fr.b W g'‖ ≤ X.gap/8*ℓ := by
        rw [norm_smul,Real.norm_eq_abs,n1]
        have p1 := ampl_var hr₁ hΛ0 hα0 hα1 (hpos hW') hle
        have p2 : ⟪X.ν,W⟫-⟪X.ν,W'⟫ ≤ ℓ := by
          have := abs_real_inner_le_norm X.ν (W-W')
          rw [X.unit,one_mul,inner_sub_right] at this
          exact ((le_abs_self _).trans this).trans hℓ
        have p3 : 0 ≤ cutC/Λ := by positivity
        calc _ ≤ |a-a'| *(am*⟪X.ν,W'⟫) := mul_le_mul_of_nonneg_left hg' (abs_nonneg _)
          _ = am*(|a-a'| *⟪X.ν,W'⟫) := by ring
          _ ≤ am*(cutC/Λ*(⟪X.ν,W⟫-⟪X.ν,W'⟫)) := mul_le_mul_of_nonneg_left p1 ham0
          _ ≤ am*(cutC/Λ*ℓ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p2 p3) ham0
          _ = am*(cutC/Λ)*ℓ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hCΛ hℓ0
      have q4 : ‖a' • (fr.b W-fr.b W') g'‖ ≤ X.gap/16*ℓ := by
        rw [norm_smul,Real.norm_of_nonneg (ha0 _)]
        obtain ⟨t,-,hWt⟩ := Stage.box_mem hW
        obtain ⟨t',-,hWt'⟩ := Stage.box_mem hW'
        have p1 := hLb' W (f.ball_sub t (ball_subset_closedBall (f.half_mem t hWt))) W'
          (f.ball_sub t' (ball_subset_closedBall (f.half_mem t' hWt')))
        have p2 := ((fr.b W-fr.b W').le_opNorm g').trans
          (mul_le_mul (p1.trans (mul_le_mul_of_nonneg_left hℓ hLb)) ((hgn hW' hg').trans hW'.2.2)
            (norm_nonneg _) (by positivity))
        refine (mul_le_of_le_one_left (norm_nonneg _) (ha1 _)).trans (p2.trans ?_)
        calc _ = Lb*r₀*ℓ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right r2 hℓ0
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      have q5 := norm_add_le (X.F W-X.F W') (a • fr.b W (g-g'))
      have q6 := norm_add_le ((a-a') • fr.b W g') (a' • (fr.b W-fr.b W') g')
      have q7 : (1-X.gap/2)*‖W-W'‖ ≤ (1-X.gap/2)*ℓ := mul_le_mul_of_nonneg_left hℓ (by linarith)
      have q8 := mul_le_mul_of_nonneg_right c1 hℓ0
      have q9 := mul_nonneg X.gap_pos.le hℓ0
      linarith
    · have e1 : (X.F W+a • fr.b W g)-(X.F W'+a' • fr.b W' g') =
          (X.F W-X.F W')+(a • fr.b W g-a' • fr.b W' g') := by abel
      have q1 := hfar W (Stage.box_Ω hW) W' (Stage.box_Ω hW')
      have q2 : ‖a • fr.b W g‖ ≤ r₀ := by
        rw [norm_smul,Real.norm_of_nonneg (ha0 _),n1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (ha1 _)).trans ((hgn hW hg).trans hW.2.2)
      have q3 : ‖a' • fr.b W' g'‖ ≤ r₀ := by
        rw [norm_smul,Real.norm_of_nonneg (ha0 _),n2]
        exact (mul_le_of_le_one_left (norm_nonneg _) (ha1 _)).trans ((hgn hW' hg').trans hW'.2.2)
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      have q4 := norm_sub_le (a • fr.b W g) (a' • fr.b W' g')
      have q5 : X.c*‖W-W'‖ ≤ X.c*ℓ := mul_le_mul_of_nonneg_left hℓ hc0
      have q6 := mul_le_mul_of_nonneg_right c2 hℓ0
      have q7 := mul_le_mul_of_nonneg_left (hd.trans hℓ) hc.le
      linarith
  -- a low and a high point
  have hLH (W) (hW : W ∈ Stage.box f R r₀) (W') (hW' : W' ∈ Stage.box f R r₀) (g g' : H)
      (hg : ‖g‖ ≤ am*⟪X.ν,W⟫) (hg' : ‖g'‖ ≤ am*⟪X.ν,W'⟫) (h : ⟪X.ν,W⟫ ≤ 4*ε^8) (h' : r₄ < ⟪X.ν,W'⟫)
      (had : ∀ s, ‖S.Phi fr (ampl α Λ r₁) R hR hR1 W g-S.vals s‖ ≤ ‖W-S.pts s‖)
      (ℓ : ℝ) (hℓ : ‖W-W'‖ ≤ ℓ) :
      ‖S.Phi fr (ampl α Λ r₁) R hR hR1 W g-S.Phi fr (ampl α Λ r₁) R hR hR1 W' g'‖ ≤ c₁*ℓ := by
    have hℓ0 : 0 ≤ ℓ := (norm_nonneg _).trans hℓ
    have q0 := hclose W hW g hg had
    rw [hPhiH hW' (by linarith)]
    unfold Stage.Phi
    set a := ampl α Λ r₁ ⟪X.ν,W⟫
    set a' := ampl α Λ r₁ ⟪X.ν,W'⟫
    set φ := S.fmap R hR hR1 W
    have e1 : (φ+a • S.frame fr R hR hR1 W g)-(X.F W'+a' • fr.b W' g') =
        ((φ-X.F W)+(X.F W-X.F W'))+(a • S.frame fr R hR hR1 W g-a' • fr.b W' g') := by abel
    have q1 : ‖a • S.frame fr R hR hR1 W g‖ ≤ 4*ε^8 := by
      rw [norm_smul,Real.norm_of_nonneg (ha0 _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha1 _)).trans
        ((S.frame_norm fr (Stage.box_Ω hW) g).trans ((hgn hW hg).trans h))
    have q2 : ‖a' • fr.b W' g'‖ ≤ am*⟪X.ν,W'⟫ := by
      rw [norm_smul,Real.norm_of_nonneg (ha0 _),fr.norm W' (Stage.box_Ω hW')]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha1 _)).trans hg'
    have q3 : ⟪X.ν,W'⟫ ≤ 2*ℓ := by
      have := abs_real_inner_le_norm X.ν (W-W')
      rw [X.unit,one_mul,inner_sub_right,abs_sub_comm] at this
      have := (le_abs_self _).trans this
      linarith
    have q4 : am*⟪X.ν,W'⟫ ≤ X.gap/4*ℓ := by
      calc _ ≤ am*(2*ℓ) := mul_le_mul_of_nonneg_left q3 ham0
        _ ≤ X.gap/8*(2*ℓ) := mul_le_mul_of_nonneg_right hamg (by linarith)
        _ = _ := by ring
    have q5 : f.C*ε^13+5*ε^10+4*ε^8 ≤ X.gap/16*ℓ := by
      have : X.gap/32*r₄ ≤ X.gap/32*(2*ℓ) := mul_le_mul_of_nonneg_left (h'.le.trans q3) (by positivity)
      linarith
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have q6 := norm_add_le (φ-X.F W) (X.F W-X.F W')
    have q7 := norm_sub_le (a • S.frame fr R hR hR1 W g) (a' • fr.b W' g')
    have q9 := mul_nonneg X.gap_pos.le hℓ0
    rcases lt_or_ge ‖W-W'‖ δ with hd | hd
    · have p1 := hnear R r₀ W hW W' hd
      have p2 : (1-X.gap/2)*‖W-W'‖ ≤ (1-X.gap/2)*ℓ := mul_le_mul_of_nonneg_left hℓ (by linarith)
      have p3 := mul_le_mul_of_nonneg_right c1 hℓ0
      linarith
    · have p1 := hfar W (Stage.box_Ω hW) W' (Stage.box_Ω hW')
      have p2 : X.c*‖W-W'‖ ≤ X.c*ℓ := mul_le_mul_of_nonneg_left hℓ hc0
      have p3 := mul_le_mul_of_nonneg_right c2 hℓ0
      have p4 := mul_le_mul_of_nonneg_left (hd.trans hℓ) hc.le
      have p5 : am*⟪X.ν,W'⟫ ≤ r₀ := (mul_le_of_le_one_left (hpos hW').le ham1).trans hW'.2.2
      have p6 : X.gap/32*r₄ ≤ r₀ := by
        have : X.gap/32*r₄ ≤ 1*r₄ := mul_le_mul_of_nonneg_right (by linarith) hr₄.le
        linarith
      linarith
  intro W hW W' hW' g g' hg hg' had had' ℓ hℓ hℓg
  have hℓ0 : 0 ≤ ℓ := (norm_nonneg _).trans hℓ
  rcases le_or_gt ⟪X.ν,W⟫ (4*ε^8) with h | h
  · rcases le_or_gt ⟪X.ν,W'⟫ r₄ with h' | h'
    · rw [hPhiL hW (by linarith),hPhiL hW' h']
      refine (hpairL W (hbox hW) W' (hbox hW') g g' ((hgn hW hg).trans (hW.2.2.trans r1))
        ((hgn hW' hg').trans (hW'.2.2.trans r1)) (fun s => by rw [← hPhiL hW (by linarith) g]; exact had s)
        (fun s => by rw [← hPhiL hW' h' g']; exact had' s) ℓ hℓ
        (hℓg.trans (mul_le_of_le_one_left hℓ0 (by linarith)))).trans ?_
      exact mul_le_mul_of_nonneg_right c3 hℓ0
    · exact hLH W hW W' hW' g g' hg hg' h h' had ℓ hℓ
  · rcases le_or_gt ⟪X.ν,W'⟫ (4*ε^8) with h' | h'
    · rcases le_or_gt ⟪X.ν,W⟫ r₄ with h4 | h4
      · rw [hPhiL hW h4,hPhiL hW' (by linarith)]
        refine (hpairL W (hbox hW) W' (hbox hW') g g' ((hgn hW hg).trans (hW.2.2.trans r1))
          ((hgn hW' hg').trans (hW'.2.2.trans r1)) (fun s => by rw [← hPhiL hW h4 g]; exact had s)
          (fun s => by rw [← hPhiL hW' (by linarith) g']; exact had' s) ℓ hℓ
          (hℓg.trans (mul_le_of_le_one_left hℓ0 (by linarith)))).trans ?_
        exact mul_le_mul_of_nonneg_right c3 hℓ0
      · rw [norm_sub_rev]
        exact hLH W' hW' W hW g' g hg' hg h' h4 had' ℓ (by rwa [norm_sub_rev])
    · rcases le_total ⟪X.ν,W'⟫ ⟪X.ν,W⟫ with hle | hle
      · exact hHH W hW W' hW' g g' hg hg' h h' hle ℓ hℓ hℓg
      · rw [norm_sub_rev]
        exact hHH W' hW' W hW g' g hg' hg h' h hle ℓ (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev])

end StripSetup
end PL
