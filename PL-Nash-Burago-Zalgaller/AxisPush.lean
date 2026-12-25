module

public import TubePerturbation

@[expose] public section

/-! Pushing a perturbation of the map of `τ` to all cofaces by a cutoff in the
distance from `τ`. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

local notation "∞ₛ" => ((⊤ : ℕ∞) : WithTop ℕ∞)

section Analysis
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem exists_radial_bump (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∃ (K : ℝ) (φ : ℝ → ℝ), 0 < K ∧ (∀ r, φ r ∈ Icc (0:ℝ) 1) ∧
    (∀ r, 1 ≤ |r| → φ r = 0) ∧ (∀ r, |r| ≤ 1/2 → φ r = 1) ∧ (∀ r r', |φ r-φ r'| ≤ K*|r-r'|) ∧
    ContDiff ℝ ∞ₛ (fun z : E => φ ‖z‖) := by
  let φ : ℝ → ℝ := fun r => Real.smoothTransition (2-2*r^2)
  have h0 (r : ℝ) (h : 1 ≤ |r|) : φ r = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    have : 1 ≤ r^2 := by rw [← sq_abs]; nlinarith
    linarith
  have hs : ContDiff ℝ 1 φ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hc : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1:ℝ)) (b := 1)) ?_
    intro r hr
    rw [mem_Icc,← abs_le]
    by_contra h
    exact hr (h0 r (not_le.mp h).le)
  obtain ⟨K,hK⟩ := hs.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  refine ⟨K+1,φ,by positivity,fun r => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,
    h0,fun r h => ?_,fun r r' => ?_,?_⟩
  · apply Real.smoothTransition.one_of_one_le
    have : r^2 ≤ (1/2)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    linarith
  · have := hK.dist_le_mul r r'
    rw [Real.dist_eq,Real.dist_eq] at this
    refine this.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  · exact Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))

/-- Differences are close to values of the limit derivatives, provided these
form a convex compact set. -/
theorem DerivLim.average {V : ℕ → E → F} {s₀ : E} {S : Set (E →L[ℝ] F)}
    (h : DerivLim V univ s₀ S) (hV : ∀ m, Differentiable ℝ (V m)) (hc : IsCompact S)
    (hconv : Convex ℝ S) (hne : S.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ m in atTop, ∀ s s', dist s s₀ < δ → dist s' s₀ < δ →
      ∃ B ∈ S, ‖V m s-V m s'-B (s-s')‖ ≤ ε*‖s-s'‖ := by
  obtain ⟨δ,hδ,hev⟩ := h.near (B := fun _ => 0) continuousAt_const (isOpen_thickening (δ := ε) (E := S))
    (fun C hC => by rw [zero_add]; exact self_subset_thickening hε S hC)
  refine ⟨δ,hδ,hev.mono fun m hm s s' hs hs' => ?_⟩
  let T : Set F := (fun B : E →L[ℝ] F => B (s-s')) '' S
  have hT : IsCompact T := hc.image (by fun_prop)
  have hTc : Convex ℝ T := by
    rintro _ ⟨B,hB,rfl⟩ _ ⟨B',hB',rfl⟩ a b ha hb hab
    exact ⟨a • B+b • B',hconv hB hB' ha hb hab,rfl⟩
  obtain ⟨p,hp,hmin⟩ := exists_norm_eq_iInf_of_complete_convex (hne.image _) hT.isComplete hTc
    (V m s-V m s')
  have hproj := (norm_eq_iInf_iff_real_inner_le_zero hTc hp).mp hmin
  set e := V m s-V m s'-p with he
  obtain ⟨B,hB,hBp⟩ := hp
  refine ⟨B,hB,?_⟩
  have hBp' : B (s-s') = p := hBp
  rw [hBp',← he]
  obtain ⟨ξ,hξ,hmv⟩ := domain_mvt (f := fun z => ⟪e,V m z⟫) (s := univ) (x := s') (y := s)
    (f' := fun z => (innerSL ℝ e).comp (fderiv ℝ (V m) z))
    (fun z _ => ((innerSL ℝ e).hasFDerivAt.comp z (hV m z).hasFDerivAt).hasFDerivWithinAt)
    convex_univ (mem_univ _) (mem_univ _)
  have hξ' : dist ξ s₀ < δ := (convex_ball s₀ δ).segment_subset hs' hs hξ
  have h1 := hm ξ (mem_univ _) hξ'
  rw [zero_add,mem_thickening_iff] at h1
  obtain ⟨B',hB',hd⟩ := h1
  have h2 := hproj (B' (s-s')) ⟨B',hB',rfl⟩
  have h3 : ⟪e,V m s-V m s'⟫ = ⟪e,fderiv ℝ (V m) ξ (s-s')⟫ := by
    rw [inner_sub_right]; exact hmv
  have h4 : ⟪e,fderiv ℝ (V m) ξ (s-s')-B' (s-s')⟫ ≤ ‖e‖*(ε*‖s-s'‖) := by
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine ((fderiv ℝ (V m) ξ-B').le_opNorm (s-s')).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [dist_eq_norm] at hd; exact hd.le
  have h5 : ‖e‖*‖e‖ ≤ ‖e‖*(ε*‖s-s'‖) := by
    rw [← real_inner_self_eq_norm_mul_norm]
    have e1 : ⟪e,e⟫ = ⟪e,V m s-V m s'⟫-⟪e,p⟫ := by rw [← inner_sub_right]
    rw [inner_sub_right] at h2 h4
    rw [e1,h3]; linarith
  by_cases h0 : ‖e‖ = 0
  · rw [h0]; positivity
  · exact le_of_mul_le_mul_left h5 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

end Analysis

variable {n N : ℕ} {X : Polyhedron n} {τ σ θ : X.K.faces}

/-- A sequence of small functions with controlled derivatives. -/
structure BasePert (τ : X.K.faces) (V : ℕ → PL.𝔼 n → PL.𝔼 N) (C : Set (PL.𝔼 n))
    (S : PL.𝔼 n → Set (PL.𝔼 n →L[ℝ] PL.𝔼 N)) : Prop where
  smooth : ∀ m, ContDiff ℝ 2 (V m)
  supp : ∀ m, ∀ s ∈ X.axPlane τ, s ∉ C → V m s = 0
  small : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ m s, ‖V m s‖ ≤ ε m
  lim : ∀ s₀ ∈ C, DerivLim V univ s₀ (S s₀)
  compact : ∀ s₀ ∈ C, IsCompact (S s₀)
  convex : ∀ s₀ ∈ C, Convex ℝ (S s₀)
  nonempty : ∀ s₀ ∈ C, (S s₀).Nonempty

open Classical in
/-- The perturbation `V` pushed to the cofaces, with cutoff radius `l`. -/
def pushMap (X : Polyhedron n) (τ : X.K.faces) (φ : ℝ → ℝ) (l : ℕ → ℝ) (V : ℕ → PL.𝔼 n → PL.𝔼 N)
    (m : ℕ) (σ : X.K.faces) (y : PL.𝔼 n) : PL.𝔼 N :=
  if τ.val ⊆ σ.val then φ (‖X.perp τ σ y‖/l m) • V m (X.foot τ σ y) else 0

namespace SkeletonState
variable {st : SkeletonState X N}

/-- Conditions on the limits of the derivatives at points of `τ`. -/
structure BaseLim (st : SkeletonState X N) (τ : X.K.faces) (C : Set (PL.𝔼 n))
    (S : PL.𝔼 n → Set (PL.𝔼 n →L[ℝ] PL.𝔼 N)) (η' : ℝ) : Prop where
  short : ∀ σ : X.K.faces, τ.val ⊆ σ.val → ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ s₀ ∈ C, s₀ ∈ X.axPlane τ →
    ∀ t ∈ Icc (0:ℝ) 1, ∀ B ∈ S s₀,
      ‖fderiv ℝ (st.extMap σ) (X.chart σ (X.axPt τ s₀))+t • B.comp (X.footLin τ σ)‖ ≤ c
  inj : ∀ σ : X.K.faces, τ.val ⊆ σ.val → ∀ s₀ ∈ C, s₀ ∈ X.axPlane τ → ∀ t ∈ Icc (0:ℝ) 1,
    ∀ B ∈ S s₀, Function.Injective
      (fderiv ℝ (st.extMap σ) (X.chart σ (X.axPt τ s₀))+t • B.comp (X.footLin τ σ))
  contact : ∀ x ∈ simplex τ.val, X.chart τ x ∈ st.extAdm τ → X.chart τ x ∈ C →
    ∀ B ∈ S (X.chart τ x), ∀ i : Fin st.numMarks, (st.marks i).p ∈ simplex τ.val →
      contactDefect X τ (st.extMap τ) (st.marks i) (X.chart τ x) = 0 →
        B (X.lin τ ((st.marks i).p-x)) = 0
  pair : ∀ σ θ : X.K.faces, τ.val ⊆ σ.val → τ.val ⊆ θ.val → ∀ x ∈ simplex τ.val,
    X.chart τ x ∈ st.extAdm τ → X.chart τ x ∈ C → ∃ c > 0, ∀ t ∈ Icc (0:ℝ) 1,
      ∀ B ∈ S (X.chart τ x), ∀ u ∈ tangentSector σ.val x, ∀ v ∈ tangentSector θ.val x,
        c*‖u-v‖ ≤ ‖st.dext σ x u-st.dext θ x v+
          t • B (X.footLin τ σ (X.lin σ u)-X.footLin τ θ (X.lin θ v))‖ ∧
        st.PairBound σ θ x η' u v (st.dext σ x u-st.dext θ x v+
          t • B (X.footLin τ σ (X.lin σ u)-X.footLin τ θ (X.lin θ v)))

section Push
variable {C : Set (PL.𝔼 n)} {r₀ η' : ℝ} {V : ℕ → PL.𝔼 n → PL.𝔼 N}
  {S : PL.𝔼 n → Set (PL.𝔼 n →L[ℝ] PL.𝔼 N)}

theorem exists_push (R : st.AxisReady τ) (hτ : τ.val ∉ st.S)
    (hCD : ∀ s ∈ C, s ∈ X.axPlane τ → s ∈ st.extDom τ) (hr₀ : 0 < r₀)
    (hr : ∀ σ : X.K.faces, τ.val ⊆ σ.val → X.tubeSet τ σ C r₀ ⊆ st.extDom σ)
    (P : BasePert τ V C S) (L : st.BaseLim τ C S η') :
    ∃ (φ : ℝ → ℝ) (l : ℕ → ℝ), (∀ r, φ r ∈ Icc (0:ℝ) 1) ∧ (∀ r, |r| ≤ 1/2 → φ r = 1) ∧
      (∀ m, 0 < l m) ∧ (∀ m σ, ContDiff ℝ 2 (pushMap X τ φ l V m σ)) ∧
      (∀ m, ContDiff ℝ ∞ₛ (V m) → ContDiff ℝ ∞ₛ (pushMap X τ φ l V m τ)) ∧
      st.TubePert τ C r₀ none (pushMap X τ φ l V)
        (fun σ s₀ => {D | ∃ t ∈ Icc (0:ℝ) 1, ∃ B ∈ S s₀, D = t • B.comp (X.footLin τ σ)}) η' := by
  classical
  obtain ⟨K,φ,hK,hφ,hφ0,hφ1,hφL,hφs⟩ := exists_radial_bump (PL.𝔼 n)
  obtain ⟨ε,hε,hVε⟩ := P.small
  have hε0 (m) : 0 ≤ ε m := (norm_nonneg _).trans (hVε m 0)
  let l : ℕ → ℝ := fun m => min r₀ (Real.sqrt (ε m)+1/((m:ℝ)+1))
  have hsq (m : ℕ) : 0 < Real.sqrt (ε m)+1/((m:ℝ)+1) := by positivity
  have hl (m) : 0 < l m := lt_min hr₀ (hsq m)
  have hl0 : Tendsto l atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => Real.sqrt (ε m)+1/((m:ℝ)+1)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0 |>.comp hε).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using this
    exact squeeze_zero (fun m => (hl m).le) (fun m => min_le_right _ _) h1
  have hεl : Tendsto (fun m => ε m/l m) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => ε m/r₀+Real.sqrt (ε m)) atTop (𝓝 0) := by
      have := (hε.div_const r₀).add (Real.continuous_sqrt.tendsto 0 |>.comp hε)
      simpa using this
    refine squeeze_zero (fun m => div_nonneg (hε0 m) (hl m).le) (fun m => ?_) h1
    rw [div_le_iff₀ (hl m)]
    rcases min_choice r₀ (Real.sqrt (ε m)+1/((m:ℝ)+1)) with h | h
    · have h2 : l m = r₀ := h
      rw [h2,add_mul,div_mul_cancel₀ _ hr₀.ne']
      have := Real.sqrt_nonneg (ε m); nlinarith
    · have h2 : l m = Real.sqrt (ε m)+1/((m:ℝ)+1) := h
      rw [h2]
      have e1 := Real.mul_self_sqrt (hε0 m)
      have e2 := Real.sqrt_nonneg (ε m)
      have e3 : 0 ≤ 1/((m:ℝ)+1) := by positivity
      have e4 : 0 ≤ ε m/r₀ := div_nonneg (hε0 m) hr₀.le
      have e5 := mul_nonneg e2 e3
      have e6 := mul_nonneg e4 (add_nonneg e2 e3)
      nlinarith
  let U := pushMap X τ φ l V
  have hU (m) {σ : X.K.faces} (h : τ.val ⊆ σ.val) (y) :
      U m σ y = φ (‖X.perp τ σ y‖/l m) • V m (X.foot τ σ y) := if_pos h
  have hU0 (m) {σ : X.K.faces} (h : ¬τ.val ⊆ σ.val) (y) : U m σ y = 0 := if_neg h
  let g (m : ℕ) (σ : X.K.faces) (y : PL.𝔼 n) : ℝ := φ (‖X.perp τ σ y‖/l m)
  have hgs' (m) (σ : X.K.faces) : ContDiff ℝ ∞ₛ (g m σ) := by
    have h1 : g m σ = (fun z => φ ‖z‖) ∘ fun y => (l m)⁻¹ • X.perp τ σ y := by
      ext y
      simp only [g,Function.comp_apply,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos (hl m)]
      rw [div_eq_inv_mul]
    rw [h1]
    have h2 : ContDiff ℝ ∞ₛ (fun y => (l m)⁻¹ • X.perp τ σ y) :=
      (contDiff_const_smul (l m)⁻¹).comp perp_contDiff
    exact hφs.comp h2
  have hgs (m) (σ : X.K.faces) : ContDiff ℝ 2 (g m σ) := (hgs' m σ).of_le
    (show ((2:ℕ∞):WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.mpr le_top)
  have hgL (m) (σ : X.K.faces) (y z) : |g m σ y-g m σ z| ≤ K/l m*‖y-z‖ := by
    refine (hφL _ _).trans ?_
    rw [← sub_div,abs_div,abs_of_pos (hl m),div_mul_eq_mul_div,mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (hl m).le) hK.le
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [perp_sub]; exact perpLin_le _
  have hgd (m) (σ : X.K.faces) (y) : ‖fderiv ℝ (g m σ) y‖ ≤ K/l m := by
    refine norm_fderiv_le_of_lip' ℝ (div_nonneg hK.le (hl m).le) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]; exact hgL m σ z y
  have hUs (m) (σ : X.K.faces) : ContDiff ℝ 2 (U m σ) := by
    by_cases h : τ.val ⊆ σ.val
    · have : U m σ = fun y => g m σ y • V m (X.foot τ σ y) := by ext1 y; exact hU m h y
      rw [this]; exact (hgs m σ).smul ((P.smooth m).comp foot_contDiff)
    · have : U m σ = fun _ => 0 := by ext1 y; exact hU0 m h y
      rw [this]; exact contDiff_const
  have hUd (m) {σ : X.K.faces} (h : τ.val ⊆ σ.val) (y) :
      ‖fderiv ℝ (U m σ) y-g m σ y • (fderiv ℝ (V m) (X.foot τ σ y)).comp (X.footLin τ σ)‖ ≤
        K*(ε m/l m) := by
    have h1 : HasFDerivAt (g m σ) (fderiv ℝ (g m σ) y) y :=
      ((hgs m σ).differentiable (by norm_num) y).hasFDerivAt
    have h2 : HasFDerivAt (fun y => V m (X.foot τ σ y))
        ((fderiv ℝ (V m) (X.foot τ σ y)).comp (X.footLin τ σ)) y :=
      (((P.smooth m).differentiable (by norm_num) _).hasFDerivAt).comp y (hasFDerivAt_foot y)
    have h3 : U m σ = fun y => g m σ y • V m (X.foot τ σ y) := by ext1 y; exact hU m h y
    rw [h3,(h1.fun_smul h2).fderiv,add_sub_cancel_left,ContinuousLinearMap.norm_smulRight_apply]
    calc _ ≤ K/l m*ε m := mul_le_mul (hgd m σ y) (hVε m _) (norm_nonneg _)
          (div_nonneg hK.le (hl m).le)
      _ = _ := by ring
  have hpt {s₀} (hs : s₀ ∈ C) (hp : s₀ ∈ X.axPlane τ) {σ : X.K.faces} (h : τ.val ⊆ σ.val) :
      X.foot τ σ (X.chart σ (X.axPt τ s₀)) = s₀ ∧ X.chart σ (X.axPt τ s₀) ∈ st.extDom σ := by
    obtain ⟨b1,-,b3⟩ := R s₀ (hCD s₀ hs hp) hp
    exact ⟨by rw [foot_axis h b1,chart_axPt hp],b3 σ h⟩
  have hlim : ∀ σ : X.K.faces, τ.val ⊆ σ.val → ∀ s₀ ∈ C, s₀ ∈ X.axPlane τ → ∀ D₁ : Set (PL.𝔼 n),
      DerivLim (fun m => U m σ) D₁ (X.chart σ (X.axPt τ s₀))
        {D | ∃ t ∈ Icc (0:ℝ) 1, ∃ B ∈ S s₀, D = t • B.comp (X.footLin τ σ)} := by
    intro σ h s₀ hs hp D₁ k hk y _ hy
    have h1 : Tendsto (fun j => X.foot τ σ (y j)) atTop (𝓝 s₀) := by
      have := (foot_continuous (X := X) (τ := τ) (σ := σ)).tendsto _ |>.comp hy
      rwa [(hpt hs hp h).1] at this
    obtain ⟨φ₁,hφ₁,B,hB,hBl⟩ := P.lim s₀ hs k hk _ (fun _ => mem_univ _) h1
    obtain ⟨t,ht,φ₂,hφ₂,htl⟩ := isCompact_Icc.tendsto_subseq
      (fun j => hφ (‖X.perp τ σ (y (φ₁ j))‖/l (k (φ₁ j))))
    refine ⟨φ₁ ∘ φ₂,hφ₁.comp hφ₂,t • B.comp (X.footLin τ σ),⟨t,ht,B,hB,rfl⟩,?_⟩
    have h2 : Tendsto (fun j => g (k (φ₁ (φ₂ j))) σ (y (φ₁ (φ₂ j))) •
        (fderiv ℝ (V (k (φ₁ (φ₂ j)))) (X.foot τ σ (y (φ₁ (φ₂ j))))).comp (X.footLin τ σ)) atTop
        (𝓝 (t • B.comp (X.footLin τ σ))) :=
      htl.smul (((continuous_id.clm_comp continuous_const).tendsto B).comp (hBl.comp hφ₂.tendsto_atTop))
    have h3 : Tendsto (fun j => fderiv ℝ (U (k (φ₁ (φ₂ j))) σ) (y (φ₁ (φ₂ j)))-
        g (k (φ₁ (φ₂ j))) σ (y (φ₁ (φ₂ j))) •
        (fderiv ℝ (V (k (φ₁ (φ₂ j)))) (X.foot τ σ (y (φ₁ (φ₂ j))))).comp (X.footLin τ σ)) atTop
        (𝓝 0) := by
      refine squeeze_zero_norm (fun j => hUd _ h _) ?_
      have := (hεl.const_mul K).comp (hk.comp (hφ₁.comp hφ₂).tendsto_atTop)
      rwa [mul_zero] at this
    have h4 := h3.add h2
    simpa using h4
  have hUinf (m) (hm : ContDiff ℝ ∞ₛ (V m)) : ContDiff ℝ ∞ₛ (U m τ) := by
    have : U m τ = fun y => g m τ y • V m (X.foot τ τ y) := by
      ext1 y; exact hU m (Finset.Subset.refl _) y
    rw [this]; exact (hgs' m τ).smul (hm.comp foot_contDiff)
  refine ⟨φ,l,hφ,hφ1,hl,hUs,hUinf,?_⟩
  refine ⟨fun σ h m y => hU0 m h y,⟨l,hl0,fun m => min_le_left _ _,fun σ h m y hy => ?_⟩,
    ⟨ε,hε,fun σ h m y => ?_⟩,fun m σ θ h1 h2 x hx hx' _ => ?_,fun σ h m => (hUs m σ).contDiffOn,
    ?_,fun σ h s₀ hs hp => hlim σ h s₀ hs hp _,?_,?_,?_⟩
  · have hy' : U m σ y ≠ 0 := hy
    rw [hU m h] at hy'
    constructor
    · by_contra hn
      have h1 : 1 ≤ |‖X.perp τ σ y‖/l m| := by
        rw [abs_of_nonneg (by have := hl m; positivity),le_div_iff₀ (hl m),one_mul]
        exact (not_le.mp hn).le
      exact hy' (by rw [hφ0 _ h1,zero_smul])
    · by_contra hn
      exact hy' (by rw [P.supp m _ (foot_mem_plane h y) hn,smul_zero])
  · change ‖U m σ y‖ ≤ _
    rw [hU m h,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hφ _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hφ _).2).trans (hVε m _)
  · change U m σ _ = U m θ _
    rw [hU m h1,hU m h2,foot_common h1 h2 hx hx',perp_norm_common h1 h2 hx hx']
  · intro σ h
    have hσ := st.coface_not_mem hτ h
    obtain ⟨c,hc0,hc1,hs⟩ := L.short σ h
    refine ⟨(c+1)/2,by linarith,fun s₀ hs₀ hp => ?_⟩
    have h1 := (hlim σ h s₀ hs₀ hp (st.extDom σ)).loc (st.extDom_open σ hσ) (st.extMap_smooth σ hσ)
      (fun m y _ => (hUs m σ).differentiable (by norm_num) y) (hpt hs₀ hp h).2 (c := c)
      (c' := (c+1)/2) (by linarith) (by linarith) (by
        rintro _ ⟨t,ht,B,hB,rfl⟩
        exact hs s₀ hs₀ hp t ht B hB)
    exact h1
  · rintro σ h s₀ hs hp _ ⟨t,ht,B,hB,rfl⟩
    exact L.inj σ h s₀ hs hp t ht B hB
  · rintro σ h x hx ha hC _ ⟨t,ht,B,hB,rfl⟩ i hi hc
    change t • B (X.footLin τ σ (X.lin σ ((st.marks i).p-x))) = 0
    rw [footLin_lin h (sub_mem_faceSpan hi hx),L.contact x hx ha hC B hB i hi hc,smul_zero]
  · intro σ θ h1 h2 x hx ha hC
    obtain ⟨c,hc,hp⟩ := L.pair σ θ h1 h2 x hx ha hC
    obtain ⟨C₁,hC₁,hlip⟩ := exists_tube_lip (X := X) h1 h2
    refine ⟨c,hc,fun e he => ?_⟩
    obtain ⟨δ,hδ,hav⟩ := (P.lim _ hC).average (fun m => (P.smooth m).differentiable (by norm_num))
      (P.compact _ hC) (P.convex _ hC) (P.nonempty _ hC) (ε := e/(2*C₁)) (by positivity)
    have hfc (ω : X.K.faces) (ho : τ.val ⊆ ω.val) : ∃ δ' > 0, ∀ y, ‖y-x‖ < δ' →
        dist (X.foot τ ω (X.chart ω y)) (X.chart τ x) < δ := by
      obtain ⟨δ',hδ',h3⟩ := Metric.continuous_iff.mp ((foot_continuous (X := X) (τ := τ)
        (σ := ω)).comp (X.chart_continuous ω)) x δ hδ
      refine ⟨δ',hδ',fun y hy => ?_⟩
      have := h3 y (by rw [dist_eq_norm]; exact hy)
      simp only [Function.comp_apply] at this
      rwa [foot_axis ho hx] at this
    obtain ⟨δ₁,hδ₁,k1⟩ := hfc σ h1
    obtain ⟨δ₂,hδ₂,k2⟩ := hfc θ h2
    have hsmall : ∀ᶠ m in atTop, K*(ε m/l m)*C₁ < e/2 := by
      have h3 := (hεl.const_mul K).mul_const C₁
      rw [mul_zero,zero_mul] at h3
      exact h3.eventually (gt_mem_nhds (half_pos he))
    refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
    filter_upwards [hav,hsmall] with m m1 m2 y hy z hz hyx hzx
    obtain ⟨B,hB,b1⟩ := m1 _ _ (k1 y (hyx.trans_le (min_le_left _ _)))
      (k2 z (hzx.trans_le (min_le_right _ _)))
    obtain ⟨b2,b3,-⟩ := hlip y hy z hz
    set s := X.foot τ σ (X.chart σ y)
    set s' := X.foot τ θ (X.chart θ z)
    set t := φ (‖X.perp τ θ (X.chart θ z)‖/l m)
    set t' := φ (‖X.perp τ σ (X.chart σ y)‖/l m)
    have hss : s-s' = X.footLin τ σ (X.lin σ (y-x))-X.footLin τ θ (X.lin θ (z-x)) := by
      rw [X.lin_sub,X.lin_sub,← foot_sub,← foot_sub,foot_axis h1 hx,foot_axis h2 hx]; abel
    have hpp := hp t (hφ _) B hB _ (sub_mem_sector (simplex_mono h1 hx) hy) _
      (sub_mem_sector (simplex_mono h2 hx) hz)
    rw [← hss,sub_sub_sub_cancel_right] at hpp
    refine ⟨t • B (s-s'),?_,hpp.1,hpp.2⟩
    change ‖U m σ _-U m θ _-_‖ ≤ _
    rw [hU m h1,hU m h2]
    have e1 : t' • V m s-t • V m s'-t • B (s-s') = t • (V m s-V m s'-B (s-s'))+(t'-t) • V m s := by
      module
    change ‖t' • V m s-t • V m s'-t • B (s-s')‖ ≤ _
    rw [e1]
    have a1 : ‖t • (V m s-V m s'-B (s-s'))‖ ≤ e/2*‖y-z‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hφ _).1]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hφ _).2).trans (b1.trans ?_)
      calc e/(2*C₁)*‖s-s'‖ ≤ e/(2*C₁)*(C₁*‖y-z‖) := mul_le_mul_of_nonneg_left b2 (by positivity)
        _ = _ := by field_simp
    have a2 : ‖(t'-t) • V m s‖ ≤ e/2*‖y-z‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      have a3 : |t'-t| ≤ K/l m*(C₁*‖y-z‖) := by
        refine (hφL _ _).trans ?_
        rw [← sub_div,abs_div,abs_of_pos (hl m),div_mul_eq_mul_div,mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right b3 (hl m).le) hK.le
      calc _ ≤ K/l m*(C₁*‖y-z‖)*ε m := mul_le_mul a3 (hVε m _) (norm_nonneg _)
            (by have := hl m; positivity)
        _ = K*(ε m/l m)*C₁*‖y-z‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right m2.le (norm_nonneg _)
    refine (norm_add_le _ _).trans ?_
    linarith

end Push
end SkeletonState
end PL
