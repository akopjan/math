module

public import AxisPush

@[expose] public section

/-! Smooth transverse frames: smooth families of linear maps, orthogonal to
the longitudinal derivative, which approximate the turned transverse
derivatives of all cofaces and agree on common faces. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

local notation "∞ₛ" => ((⊤ : ℕ∞) : WithTop ℕ∞)

section Generic
variable {G E F V ι : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [Fintype ι]

theorem contDiffAt_scaled {k : WithTop ℕ∞} {κ : G → ℝ} {Q : G → F →L[ℝ] F} {P : G → E →L[ℝ] F} {s : G}
    (ν : ℝ) (hκ : ContDiffAt ℝ k κ s) (hQ : ContDiffAt ℝ k Q s) (hP : ContDiffAt ℝ k P s) :
    ContDiffAt ℝ k (fun s => κ s • (ν • (Q s).comp (P s))) s :=
  hκ.smul ((hQ.clm_comp hP).const_smul ν)

theorem continuousAt_scaled {κ : G → ℝ} {Q : G → F →L[ℝ] F} {P : G → E →L[ℝ] F} {s : G}
    (ν : ℝ) (hκ : ContinuousAt κ s) (hQ : ContinuousAt Q s) (hP : ContinuousAt P s) :
    ContinuousAt (fun s => κ s • (ν • (Q s).comp (P s))) s :=
  hκ.smul ((hQ.clm_comp hP).const_smul ν)

theorem contDiff_component {k : WithTop ℕ∞} {W : Submodule ℝ (ι → V)} {P : G → W}
    (hP : ContDiff ℝ k P) (i : ι) : ContDiff ℝ k (fun s => (P s : ι → V) i) :=
  contDiff_pi.mp (W.subtypeL.contDiff.comp hP) i

theorem continuous_component {W : Submodule ℝ (ι → V)} {P : G → W}
    (hP : Continuous P) (i : ι) : Continuous (fun s => (P s : ι → V) i) :=
  (continuous_apply i).comp (continuous_subtype_val.comp hP)

theorem component_norm {W : Submodule ℝ (ι → V)} (P : W) (i : ι) : ‖(P : ι → V) i‖ ≤ ‖P‖ :=
  norm_le_pi_norm (P : ι → V) i

theorem component_norm_sub {W : Submodule ℝ (ι → V)} (P P' : W) (i : ι) :
    ‖(P : ι → V) i-(P' : ι → V) i‖ ≤ ‖P-P'‖ := norm_le_pi_norm ((P : ι → V)-(P' : ι → V)) i

theorem norm_two {W : Submodule ℝ (ι → V)} (P P' : W) (h : ‖P-P'‖ ≤ 1) (h' : ‖P'‖ ≤ 1) : ‖P‖ ≤ 2 := by
  have e1 := norm_add_le (P-P') P'
  rw [sub_add_cancel] at e1
  linarith

theorem scaled_sub (c ν : ℝ) (Q : F →L[ℝ] F) (P P' : E →L[ℝ] F) :
    c • (ν • Q.comp P)-c • (ν • Q.comp P') = c • (ν • Q.comp (P-P')) := by
  rw [ContinuousLinearMap.comp_sub,smul_sub,smul_sub]

theorem scaled_norm {c ν b : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (hν : 0 ≤ ν) {T : E →L[ℝ] F} (hT : ‖T‖ ≤ b) :
    ‖c • (ν • T)‖ ≤ ν*b := by
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hc.1,abs_of_nonneg hν]
  have h1 := mul_le_mul_of_nonneg_left hT hν
  exact (mul_le_of_le_one_left (mul_nonneg hν (norm_nonneg _)) hc.2).trans h1

end Generic

variable {n N : ℕ} {X : Polyhedron n} {τ σ θ : X.K.faces}
/-- Families of transverse maps. -/
abbrev Polyhedron.Fam (X : Polyhedron n) (N : ℕ) := X.K.faces → PL.𝔼 n →L[ℝ] PL.𝔼 N

instance facesFintype (X : Polyhedron n) : Fintype X.K.faces := X.finite.fintype

/-- Families which agree on common faces. -/
def Polyhedron.coherent (X : Polyhedron n) (N : ℕ) (τ : X.K.faces) : Submodule ℝ (X.Fam N) where
  carrier := {T | ∀ σ θ : X.K.faces, τ.val ⊆ σ.val → τ.val ⊆ θ.val → ∀ x, x ∈ simplex σ.val →
    x ∈ simplex θ.val → T σ (X.perp τ σ (X.chart σ x)) = T θ (X.perp τ θ (X.chart θ x))}
  add_mem' := fun {T T'} h h' σ θ h1 h2 x hx hx' => by
    change T σ _+T' σ _ = T θ _+T' θ _
    rw [h σ θ h1 h2 x hx hx',h' σ θ h1 h2 x hx hx']
  zero_mem' := fun σ θ _ _ x _ _ => rfl
  smul_mem' := fun c T h σ θ h1 h2 x hx hx' => by
    change c • T σ _ = c • T θ _
    rw [h σ θ h1 h2 x hx hx']

theorem coherent_comp {T : X.Fam N} (hT : T ∈ X.coherent N τ) (Q : PL.𝔼 N →L[ℝ] PL.𝔼 N) :
    (fun σ => Q.comp (T σ)) ∈ X.coherent N τ := fun σ θ h1 h2 x hx hx' => by
  change Q (T σ _) = Q (T θ _)
  rw [hT σ θ h1 h2 x hx hx']

namespace SkeletonState
variable (st : SkeletonState X N)

theorem fderiv_short {σ : X.K.faces} (hσ : σ.val ∉ st.S) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ y ∈ st.extDom σ, ‖fderiv ℝ (st.extMap σ) y‖ ≤ c := by
  obtain ⟨c,h0,h1,h⟩ := st.extMap_strict_short σ hσ
  refine ⟨c,h0,h1,fun y hy => norm_fderiv_le_of_lip' ℝ h0 ?_⟩
  filter_upwards [(st.extDom_open σ hσ).mem_nhds hy] with z hz
  have := h z hz y hy
  rwa [dist_eq_norm,dist_eq_norm] at this

open Classical in
/-- Transverse derivatives of the cofaces at the point with coordinate `s`. -/
def trD (τ : X.K.faces) (s : PL.𝔼 n) : X.Fam N := fun σ =>
  if τ.val ⊆ σ.val then (fderiv ℝ (st.extMap σ) (X.chart σ (X.axPt τ s))).comp (X.perpLin τ σ) else 0

variable {st}

theorem trD_apply (h : τ.val ⊆ σ.val) (s : PL.𝔼 n) : st.trD τ s σ =
    (fderiv ℝ (st.extMap σ) (X.chart σ (X.axPt τ s))).comp (X.perpLin τ σ) := if_pos h

theorem AxisReady.point (R : st.AxisReady τ) {s : PL.𝔼 n}
    (hs : X.chart τ (X.axPt τ s) ∈ st.extDom τ) : st.AxPoint τ (X.axPt τ s) := by
  have h := R _ hs (chart_axPt_mem s)
  rw [axPt_chart_axPt] at h
  exact ⟨h.1,h.2.2⟩

theorem trD_coherent (R : st.AxisReady τ) (hτ : τ.val ∉ st.S) {s : PL.𝔼 n}
    (hs : X.chart τ (X.axPt τ s) ∈ st.extDom τ) : st.trD τ s ∈ X.coherent N τ := by
  have hp := R.point hs
  intro σ θ h1 h2 x hx hx'
  rw [trD_apply h1,trD_apply h2]
  change fderiv ℝ _ _ (X.perpLin τ σ (X.perpLin τ σ _)) = fderiv ℝ _ _ (X.perpLin τ θ (X.perpLin τ θ _))
  rw [perpLin_perpLin,perpLin_perpLin]
  exact st.deriv_perp_common hτ h1 h2 hp.mem hs (hp.dom σ h1) (hp.dom θ h2) hx hx'

theorem trD_norm (R : st.AxisReady τ) (hτ : τ.val ∉ st.S) {s : PL.𝔼 n}
    (hs : X.chart τ (X.axPt τ s) ∈ st.extDom τ) : ‖st.trD τ s‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro σ
  by_cases h : τ.val ⊆ σ.val
  · rw [trD_apply h]
    obtain ⟨c,-,hc,h1⟩ := st.fderiv_short (st.coface_not_mem hτ h)
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    have h2 := h1 _ ((R.point hs).dom σ h)
    calc _ ≤ ‖fderiv ℝ (st.extMap σ) (X.chart σ (X.axPt τ s))‖*‖X.perpLin τ σ z‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1*‖z‖ := mul_le_mul (h2.trans hc.le) (perpLin_le z) (norm_nonneg _) zero_le_one
  · unfold trD; rw [if_neg h,norm_zero]; exact zero_le_one

theorem trD_cont (R : st.AxisReady τ) (hτ : τ.val ∉ st.S) {s : PL.𝔼 n}
    (hs : X.chart τ (X.axPt τ s) ∈ st.extDom τ) : ContinuousAt (st.trD τ) s := by
  rw [continuousAt_pi]
  intro σ
  by_cases h : τ.val ⊆ σ.val
  · have h1 : (fun s => st.trD τ s σ) = fun s =>
        (fderiv ℝ (st.extMap σ) (X.chart σ (X.axPt τ s))).comp (X.perpLin τ σ) := by
      ext1 s; exact trD_apply h s
    rw [h1]
    have h2 : ContinuousAt (fun s => fderiv ℝ (st.extMap σ) (X.chart σ (X.axPt τ s))) s :=
      ContinuousAt.comp (f := fun s => X.chart σ (X.axPt τ s))
        (fderiv_cont (st.coface_not_mem hτ h) ((R.point hs).dom σ h))
        ((X.chart_continuous σ).comp axPt_continuous).continuousAt
    exact h2.clm_comp continuousAt_const
  · have h1 : (fun s => st.trD τ s σ) = fun s => 0 := by ext1 s; exact if_neg h
    rw [h1]; exact continuousAt_const

theorem axB_smooth {D₁ : Set (PL.𝔼 n)} (hD : IsOpen D₁) (hA : ContDiffOn ℝ ∞ₛ (st.extMap τ) D₁)
    {s : PL.𝔼 n} (hs : s ∈ D₁) : ContDiffAt ℝ ∞ₛ (st.axB τ) s :=
  ((hA.contDiffAt (hD.mem_nhds hs)).fderiv_right (m := ∞ₛ) (by simp)).clm_comp contDiffAt_const

/-- Smooth orthogonal transverse frames. -/
theorem exists_frames (R : st.AxisReady τ) (hτ : τ.val ∉ st.S) {D₁ C : Set (PL.𝔼 n)} (hD : IsOpen D₁)
    (hD₁ : D₁ ⊆ st.extDom τ) (hA : ContDiffOn ℝ ∞ₛ (st.extMap τ) D₁) (hC : IsCompact C) (hCD : C ⊆ D₁)
    {ν : ℝ} (hν : 0 ≤ ν) :
    ∃ T : ℕ → PL.𝔼 n → X.Fam N, (∀ m, ContDiff ℝ ∞ₛ (T m)) ∧ (∀ m s, T m s ∈ X.coherent N τ) ∧
      (∀ m s σ, ‖T m s σ‖ ≤ 2*ν) ∧ (∀ m, ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ s s', ‖T m s-T m s'‖ ≤ Λ*‖s-s'‖) ∧
      (∀ m s, s ∈ st.extDom τ → ∀ σ z, ∀ w ∈ X.axSub τ τ,
        ⟪T m s σ z,fderiv ℝ (st.extMap τ) s w⟫ = 0) ∧
      ∀ s₀ ∈ C, s₀ ∈ X.axPlane τ → ∀ ε > 0, ∃ δ > 0, ∀ᶠ m in atTop, ∀ s, dist s s₀ < δ →
        ∀ σ : X.K.faces, ‖T m s σ-ν • (st.axQ τ s₀).comp (st.trD τ s₀ σ)‖ ≤ ε := by
  classical
  let D₂ : Set (PL.𝔼 n) := {s | X.chart τ (X.axPt τ s) ∈ st.extDom τ}
  have hD₂ : IsOpen D₂ := (st.extDom_open τ hτ).preimage ((X.chart_continuous τ).comp axPt_continuous)
  have hC₂ : IsCompact (C ∩ X.axPlane τ) := hC.inter_right axPlane_closed
  obtain ⟨κ₁,a1,a2,a3,a4,O₁,a5,a6,a7⟩ := smooth_cutoff hC₂
    hD₂ (fun s (hs : s ∈ C ∩ X.axPlane τ) => by
      change X.chart τ (X.axPt τ s) ∈ st.extDom τ
      rw [chart_axPt hs.2]; exact hD₁ (hCD hs.1))
  obtain ⟨κ₂,b1,b2,b3,b4,O₂,b5,b6,b7⟩ := smooth_cutoff hC hD hCD
  have hzero {κ : PL.𝔼 n → ℝ} {D : Set (PL.𝔼 n)} (h : tsupport κ ⊆ D) {s} (hs : s ∉ D) : κ s = 0 := by
    by_contra h0; exact hs (h (subset_tsupport κ h0))
  have z1 {c : ℝ} (hc : c = 0) (T : X.Fam N) : c • T = 0 := by rw [hc]; exact zero_smul ℝ T
  have z2 {c : ℝ} (hc : c = 0) (T : PL.𝔼 n →L[ℝ] PL.𝔼 N) : c • T = 0 := by rw [hc]; exact zero_smul ℝ T
  let H : PL.𝔼 n → X.coherent N τ := fun s => ⟨κ₁ s • st.trD τ s,by
    by_cases hs : s ∈ D₂
    · exact Submodule.smul_mem _ _ (trD_coherent R hτ hs)
    · rw [z1 (hzero a4 hs)]; exact Submodule.zero_mem _⟩
  have hHc : Continuous H := by
    rw [continuous_induced_rng,continuous_iff_continuousAt]
    intro s
    by_cases hs : s ∈ tsupport κ₁
    · exact (a1.continuous.continuousAt).smul (trD_cont R hτ (a4 hs))
    · have : (Subtype.val ∘ H) =ᶠ[𝓝 s] fun _ => (0 : X.Fam N) := by
        filter_upwards [(isClosed_tsupport κ₁).isOpen_compl.mem_nhds hs] with z hz
        change κ₁ z • st.trD τ z = 0
        exact z1 (image_eq_zero_of_notMem_tsupport hz) _
      exact continuousAt_const.congr this.symm
  have hHn (s) : ‖H s‖ ≤ 1 := by
    change ‖κ₁ s • st.trD τ s‖ ≤ 1
    by_cases hs : s ∈ D₂
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (a2 s).1]
      exact mul_le_one₀ (a2 s).2 (norm_nonneg _) (trD_norm R hτ hs)
    · rw [z1 (hzero a4 hs),norm_zero]; exact zero_le_one
  have h1 (m : ℕ) := smooth_approx_infty H hHc (1/((m:ℝ)+1)) (by positivity)
  choose P hP hPH using h1
  have hm1 (m : ℕ) : 1/((m:ℝ)+1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have hPn (m s) : ‖P m s‖ ≤ 2 := norm_two _ _ ((hPH m s).trans (hm1 m)) (hHn s)
  let T : ℕ → PL.𝔼 n → X.Fam N := fun m s σ =>
    κ₂ s • (ν • (st.axQ τ s).comp ((P m s : X.Fam N) σ))
  have hT0 (m s) (hs : κ₂ s = 0) : T m s = 0 := by ext1 σ; exact z2 hs _
  have hQ {s} (hs : s ∈ st.extDom τ) (T : PL.𝔼 n →L[ℝ] PL.𝔼 N) : ‖(st.axQ τ s).comp T‖ ≤ ‖T‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z =>
      (orthQ_norm_le (axB_inj hτ hs) _).trans (T.le_opNorm z)
  have hQs {s} (hs : s ∈ D₁) : ContDiffAt ℝ ∞ₛ (st.axQ τ) s :=
    contDiffAt_orthQ (axB_smooth hD hA hs) (axB_inj hτ (hD₁ hs))
  have hTs (m) : ContDiff ℝ ∞ₛ (T m) := by
    rw [contDiff_iff_contDiffAt]
    intro s
    by_cases hs : s ∈ tsupport κ₂
    · rw [contDiffAt_pi]
      intro σ
      exact contDiffAt_scaled ν b1.contDiffAt (hQs (b4 hs)) (contDiff_component (hP m) σ).contDiffAt
    · have : T m =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport κ₂).isOpen_compl.mem_nhds hs] with z hz
        exact hT0 m z (image_eq_zero_of_notMem_tsupport hz)
      exact contDiffAt_const.congr_of_eventuallyEq this
  refine ⟨T,hTs,?_,?_,?_,?_,?_⟩
  · intro m s
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (coherent_comp (P m s).2 (st.axQ τ s)))
  · intro m s σ
    by_cases hs : s ∈ D₁
    · rw [mul_comm 2 ν]
      exact scaled_norm (b2 s) hν ((hQ (hD₁ hs) _).trans ((component_norm (P m s) σ).trans (hPn m s)))
    · rw [show T m s σ = 0 from z2 (hzero b4 hs) _,norm_zero]; positivity
  · intro m
    have hcs : HasCompactSupport (T m) := by
      refine HasCompactSupport.of_support_subset_isCompact b3 fun s hs => ?_
      by_contra h
      exact hs (hT0 m s (image_eq_zero_of_notMem_tsupport h))
    obtain ⟨Λ,hΛ⟩ := (hTs m).lipschitzWith_of_hasCompactSupport hcs (by simp)
    exact ⟨Λ,Λ.2,fun s s' => by rw [← dist_eq_norm,← dist_eq_norm]; exact hΛ.dist_le_mul s s'⟩
  · intro m s hs σ z w hw
    change ⟪κ₂ s • (ν • st.axQ τ s ((P m s : X.Fam N) σ z)),_⟫ = 0
    rw [inner_smul_left,inner_smul_left,inner_axQ hτ hs _ hw,mul_zero,mul_zero]
  · intro s₀ hs hp ε hε
    have hs1 := hCD hs
    have hG (σ : X.K.faces) : ∃ δ > 0, ∀ s, dist s s₀ < δ →
        ‖κ₂ s • (ν • (st.axQ τ s).comp ((H s : X.Fam N) σ))-
          ν • (st.axQ τ s₀).comp (st.trD τ s₀ σ)‖ < ε/2 := by
      have h2 := continuousAt_scaled ν b1.continuous.continuousAt (hQs hs1).continuousAt
        (continuous_component hHc σ).continuousAt
      have h3 : κ₂ s₀ • (ν • (st.axQ τ s₀).comp ((H s₀ : X.Fam N) σ)) =
          ν • (st.axQ τ s₀).comp (st.trD τ s₀ σ) := by
        have e1 : (H s₀ : X.Fam N) σ = st.trD τ s₀ σ := by
          change κ₁ s₀ • st.trD τ s₀ σ = _
          rw [a7 s₀ (a6 ⟨hs,hp⟩)]; exact one_smul ℝ _
        rw [e1,b7 s₀ (b6 hs)]; exact one_smul ℝ _
      obtain ⟨δ,hδ,h4⟩ := Metric.continuousAt_iff.mp h2 (ε/2) (half_pos hε)
      refine ⟨δ,hδ,fun s hs => ?_⟩
      have := h4 hs
      rwa [dist_eq_norm,h3] at this
    choose δ₀ hδ₀ h2 using hG
    obtain ⟨δ₁,hδ₁,h2'⟩ := finite_pos_lower δ₀ hδ₀
    obtain ⟨δ₂,hδ₂,h3⟩ := Metric.isOpen_iff.mp hD s₀ hs1
    have hlim : Tendsto (fun m : ℕ => ν*(1/((m:ℝ)+1))) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ν
      rwa [mul_zero] at this
    refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
    filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hε))] with m hm s hs' σ
    have h4 := (h2 σ s (hs'.trans_le ((min_le_left _ _).trans (h2' σ)))).le
    have h5 : ‖T m s σ-κ₂ s • (ν • (st.axQ τ s).comp ((H s : X.Fam N) σ))‖ ≤ ν*(1/((m:ℝ)+1)) := by
      change ‖κ₂ s • (ν • (st.axQ τ s).comp ((P m s : X.Fam N) σ))-_‖ ≤ _
      rw [scaled_sub]
      exact scaled_norm (b2 s) hν ((hQ (hD₁ (h3 (hs'.trans_le (min_le_right _ _)))) _).trans
        ((component_norm_sub (P m s) (H s) σ).trans (hPH m s)))
    have h6 := norm_sub_le_norm_sub_add_norm_sub (T m s σ)
      (κ₂ s • (ν • (st.axQ τ s).comp ((H s : X.Fam N) σ))) (ν • (st.axQ τ s₀).comp (st.trD τ s₀ σ))
    linarith
end SkeletonState
end PL
