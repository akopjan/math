module

public import OrthogonalPair

@[expose] public section

/-! The state with orthogonal transverse maps. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

local notation "∞ₛ" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {n N : ℕ} {X : Polyhedron n} {τ σ θ : X.K.faces}

namespace SkeletonState
variable {st : SkeletonState X N}
variable {κ : PL.𝔼 n → ℝ} {χ : ℕ → ℝ → ℝ} {L Λ : ℕ → ℝ} {T : ℕ → PL.𝔼 n → X.Fam N}

theorem turn_perp (a : PL.𝔼 X.m) (ν : ℝ) (y z : PL.𝔼 n) :
    st.turn τ σ a ν (X.perp τ σ y)-st.turn τ σ a ν (X.perp τ σ z) = st.turn τ σ a ν (y-z) := by
  rw [← map_sub,perp_sub,turn_apply,turn_apply,perpLin_perpLin]

theorem turn_chart (h : τ.val ⊆ σ.val) {x : PL.𝔼 X.m} (hx : x ∈ simplex τ.val) (a : PL.𝔼 X.m) (ν : ℝ)
    (y : PL.𝔼 X.m) :
    st.turn τ σ a ν (X.perp τ σ (X.chart σ y)) = st.turn τ σ a ν (X.lin σ (y-x)) := by
  rw [X.lin_sub,← turn_perp,perp_axis hx,map_zero,sub_zero]

/-- Limits of the derivatives of the orthogonalizing perturbation. -/
theorem orth_lim (R : st.AxisReady τ) (hτ : τ.val ∉ st.S) (O : OrthCut κ χ L Λ)
    (hκ : ContDiff ℝ ∞ₛ κ)
    {ν : ℝ} (hν : 0 ≤ ν) (hν1 : ν ≤ 1) (hTc : ∀ m s, T m s ∈ X.coherent N τ)
    (hTn : ∀ m s σ, ‖T m s σ‖ ≤ 2*ν) (hΛ : ∀ m s s', ‖T m s-T m s'‖ ≤ Λ m*‖s-s'‖)
    {s₀ : PL.𝔼 n} (hs₀ : s₀ ∈ st.extDom τ) (hp : s₀ ∈ X.axPlane τ)
    (hT : ∀ ε > 0, ∃ δ > 0, ∀ᶠ m in atTop, ∀ s, dist s s₀ < δ →
        ∀ σ : X.K.faces, ‖T m s σ-ν • (st.axQ τ s₀).comp (st.trD τ s₀ σ)‖ ≤ ε)
    (h : τ.val ⊆ σ.val)
    (hU : ∀ m, ∀ y ∈ st.extDom σ, DifferentiableAt ℝ (st.orthMap τ κ χ T m σ) y) :
    DerivLim (fun m => st.orthMap τ κ χ T m σ) (st.extDom σ) (X.chart σ (X.axPt τ s₀))
      {D | ∃ t ∈ Icc (0:ℝ) 1, D = t • st.turn τ σ (X.axPt τ s₀) ν} := by
  intro k hk y hyD hy
  let W := st.turn τ σ (X.axPt τ s₀) ν
  let w : ℕ → ℝ := fun j => orthWeight X τ κ χ (k j) σ (y j)
  have hclaim : Tendsto (fun j => fderiv ℝ (st.orthMap τ κ χ T (k j) σ) (y j)-w j • W) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ,hδ,hev⟩ := orth_pair R hτ O hν hν1 hTc hTn hΛ hs₀ hp hT one_pos (show 0 < ε/4 by positivity) h h
    filter_upwards [hk.eventually hev,(Metric.tendsto_nhds.mp hy) _ (half_pos hδ)] with j hj hj'
    rw [dist_zero_right]
    have hcw : ContinuousAt (fun z => orthWeight X τ κ χ (k j) σ z) (y j) :=
      (weight_smooth O hκ (k j) σ).continuous.continuousAt
    have hW : 0 < ‖W‖+1 := by positivity
    have h1 : ∀ᶠ z in 𝓝 (y j), |orthWeight X τ κ χ (k j) σ z-w j| < ε/4/(‖W‖+1) := by
      have := Metric.tendsto_nhds.mp hcw.tendsto (ε/4/(‖W‖+1)) (by positivity)
      filter_upwards [this] with z hz
      rwa [Real.dist_eq] at hz
    have h2 : ‖fderiv ℝ (st.orthMap τ κ χ T (k j) σ) (y j)-w j • W‖ ≤ ε/2 := by
      have h3 : HasFDerivAt (fun z => st.orthMap τ κ χ T (k j) σ z-(w j • W) z)
          (fderiv ℝ (st.orthMap τ κ χ T (k j) σ) (y j)-w j • W) (y j) :=
        (hU (k j) (y j) (hyD j)).hasFDerivAt.sub (w j • W).hasFDerivAt
      rw [← h3.fderiv]
      refine norm_fderiv_le_of_lip' ℝ (half_pos hε).le ?_
      filter_upwards [h1,ball_mem_nhds (y j) (half_pos hδ)] with z hz hz'
      have hzz : dist z (X.chart σ (X.axPt τ s₀)) < δ := by
        have := dist_triangle z (y j) (X.chart σ (X.axPt τ s₀))
        rw [mem_ball] at hz'; linarith
      obtain ⟨t,ht,hb⟩ := hj (y j) z ‖y j-z‖ (by linarith) hzz (norm_nonneg _)
        (by rw [← dist_eq_norm,dist_comm]; rw [mem_ball] at hz'; linarith) (link_self _ _)
      rw [turn_perp] at hb
      have ht' : |t-w j| ≤ ε/4/(‖W‖+1) := by
        rcases ht with rfl | rfl
        · rw [show orthWeight X τ κ χ (k j) σ (y j)-w j = 0 from sub_self _,abs_zero]; positivity
        · exact hz.le
      have e1 : (st.orthMap τ κ χ T (k j) σ z-(w j • W) z)-
          (st.orthMap τ κ χ T (k j) σ (y j)-(w j • W) (y j)) =
          -(st.orthMap τ κ χ T (k j) σ (y j)-st.orthMap τ κ χ T (k j) σ z-t • W (y j-z))-
            (t-w j) • W (y j-z) := by
        change (st.orthMap τ κ χ T (k j) σ z-w j • W z)-(st.orthMap τ κ χ T (k j) σ (y j)-w j • W (y j)) = _
        rw [map_sub]; module
      rw [e1]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_neg,norm_smul,Real.norm_eq_abs,norm_sub_rev z (y j)]
      have h4 : |t-w j| * ‖W (y j-z)‖ ≤ ε/4*‖y j-z‖ := by
        calc _ ≤ ε/4/(‖W‖+1)*(‖W‖*‖y j-z‖) := mul_le_mul ht' (W.le_opNorm _) (norm_nonneg _) (by positivity)
          _ ≤ ε/4/(‖W‖+1)*((‖W‖+1)*‖y j-z‖) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) (by positivity)
          _ = _ := by field_simp
      have h5 : ‖st.orthMap τ κ χ T (k j) σ (y j)-st.orthMap τ κ χ T (k j) σ z-t • W (y j-z)‖ ≤
        ε/4*‖y j-z‖ := hb
      linarith
    linarith
  obtain ⟨t,ht,φ,hφ,hl⟩ := isCompact_Icc.tendsto_subseq (fun j => weight_mem (τ := τ) O (k j) σ (y j))
  refine ⟨φ,hφ,t • W,⟨t,ht,rfl⟩,?_⟩
  have h1 : Tendsto (fun j => w (φ j) • W) atTop (𝓝 (t • W)) := hl.smul tendsto_const_nhds
  have h2 := (hclaim.comp hφ.tendsto_atTop).add h1
  have e : (fun j => fderiv ℝ (st.orthMap τ κ χ T (k (φ j)) σ) (y (φ j))) = fun j =>
      ((fun j => fderiv ℝ (st.orthMap τ κ χ T (k j) σ) (y j)-w j • W) ∘ φ) j+w (φ j) • W := by
    ext1 j; simp only [Function.comp_apply]; abel
  rw [zero_add] at h2
  rw [e]; exact h2

section Tube
variable {D₁ : Set (PL.𝔼 n)} {r₀ ν : ℝ}

theorem orth_tube (R : st.AxisReady τ) (hτ : τ.val ∉ st.S)
    (hbdry : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ st.S) (O : OrthCut κ χ L Λ)
    (hLr : ∀ m, L m ≤ r₀) (hκ : ContDiff ℝ ∞ₛ κ) (hD : IsOpen D₁) (hD₁ : D₁ ⊆ st.extDom τ)
    (hA : ContDiffOn ℝ ∞ₛ (st.extMap τ) D₁) (hκD : tsupport κ ⊆ D₁)
    (hr : ∀ σ : X.K.faces, τ.val ⊆ σ.val → X.tubeSet τ σ (tsupport κ) r₀ ⊆ st.extDom σ)
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hTs : ∀ m, ContDiff ℝ ∞ₛ (T m)) (hTc : ∀ m s, T m s ∈ X.coherent N τ)
    (hTn : ∀ m s σ, ‖T m s σ‖ ≤ 2*ν) (hΛ : ∀ m s s', ‖T m s-T m s'‖ ≤ Λ m*‖s-s'‖)
    (hT : ∀ s₀ ∈ tsupport κ, s₀ ∈ X.axPlane τ → ∀ ε > 0, ∃ δ > 0, ∀ᶠ m in atTop, ∀ s, dist s s₀ < δ →
        ∀ σ : X.K.faces, ‖T m s σ-ν • (st.axQ τ s₀).comp (st.trD τ s₀ σ)‖ ≤ ε) :
    st.TubePert τ (tsupport κ) r₀ none (st.orthMap τ κ χ T)
      (fun σ s₀ => {D | ∃ t ∈ Icc (0:ℝ) 1, D = t • st.turn τ σ (X.axPt τ s₀) ν}) st.η₀ := by
  have hsm (m) {σ : X.K.faces} (hσ : σ.val ∉ st.S) {y} (hy : y ∈ st.extDom σ) :
      ContDiffAt ℝ 2 (st.orthMap τ κ χ T m σ) y :=
    orth_smooth hD hA hκ hκD hTs O (show ((2:ℕ∞):WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.mpr le_top) m σ
      ((show ContDiffOn ℝ 2 (st.extMap σ) (st.extDom σ) from st.extMap_smooth σ hσ).contDiffAt
        ((st.extDom_open σ hσ).mem_nhds hy))
  have hsupp (m) {σ : X.K.faces} (h : τ.val ⊆ σ.val) {y} (hy : st.orthMap τ κ χ T m σ y ≠ 0) :
      ‖X.perp τ σ y‖ ≤ L m ∧ X.foot τ σ y ∈ tsupport κ := by
    rw [orthMap_apply h] at hy
    constructor
    · by_contra hn
      apply hy
      unfold orthWeight
      rw [O.χ_one m _ (not_le.mp hn).le,sub_self,mul_zero,zero_smul]
    · by_contra hn
      apply hy
      unfold orthWeight
      rw [image_eq_zero_of_notMem_tsupport hn,zero_mul,zero_smul]
  have hax {s₀} (hs : s₀ ∈ tsupport κ) (hp : s₀ ∈ X.axPlane τ) : st.AxPoint τ (X.axPt τ s₀) :=
    R.point (by rw [chart_axPt hp]; exact hD₁ (hκD hs))
  have hlim (σ : X.K.faces) (h : τ.val ⊆ σ.val) (s₀) (hs : s₀ ∈ tsupport κ) (hp : s₀ ∈ X.axPlane τ) :
      DerivLim (fun m => st.orthMap τ κ χ T m σ) (st.extDom σ) (X.chart σ (X.axPt τ s₀))
        {D | ∃ t ∈ Icc (0:ℝ) 1, D = t • st.turn τ σ (X.axPt τ s₀) ν} :=
    orth_lim R hτ O hκ hν.le hν1 hTc hTn hΛ (hD₁ (hκD hs)) hp (hT s₀ hs hp) h
      fun m y hy => (hsm m (st.coface_not_mem hτ h) hy).differentiableAt (by norm_num)
  refine ⟨fun σ h m y => if_neg h,⟨L,O.L_lim,hLr,fun σ h m y hy => hsupp m h hy⟩,
    ⟨fun m => 3*L m,by simpa using O.L_lim.const_mul 3,fun σ h m y => ?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · by_cases h0 : st.orthMap τ κ χ T m σ y = 0
    · rw [h0,norm_zero]; have := O.L_pos m; positivity
    · obtain ⟨h1,h2⟩ := hsupp m h h0
      have h3 := rest_le R hτ h (hTn m) (hr σ h ⟨h1.trans (hLr m),h2⟩) (hD₁ (hκD h2))
      rw [orthMap_apply h,norm_smul,Real.norm_eq_abs,abs_of_nonneg (weight_mem O m σ y).1]
      refine (mul_le_of_le_one_left (norm_nonneg _) (weight_mem O m σ y).2).trans (h3.trans ?_)
      exact mul_le_mul (by linarith) h1 (norm_nonneg _) (by norm_num)
  · intro m σ θ h1 h2 x hx hx' ht
    have hf := foot_common h1 h2 hx hx'
    have hn := perp_norm_common h1 h2 hx hx'
    have ht' : X.chart θ x ∈ X.tubeSet τ θ (tsupport κ) r₀ := ⟨by rw [← hn]; exact ht.1,by rw [← hf]; exact ht.2⟩
    rw [orthMap_apply h1,orthMap_apply h2]
    unfold orthWeight rest
    rw [hf,hn,st.extMap_compat σ θ (st.coface_not_mem hτ h1) (st.coface_not_mem hτ h2) x hx hx'
      (hr σ h1 ht) (hr θ h2 ht'),hTc m _ σ θ h1 h2 x hx hx']
  · intro σ h m y hy
    exact (hsm m (st.coface_not_mem hτ h) (regularExterior_sub none σ _ hy)).contDiffWithinAt
  · intro σ h
    have hσ := st.coface_not_mem hτ h
    obtain ⟨c,hc0,hc1,hs⟩ := st.fderiv_short hσ
    refine ⟨(c+1)/2,by linarith,fun s₀ hs₀ hp => ?_⟩
    have hp' := hax hs₀ hp
    exact (hlim σ h s₀ hs₀ hp).loc (st.extDom_open σ hσ) (st.extMap_smooth σ hσ)
      (fun m y hy => (hsm m hσ hy).differentiableAt (by norm_num)) (hp'.dom σ h) (c := c)
      (c' := (c+1)/2) (by linarith) (by linarith) (by
        rintro _ ⟨t,ht,rfl⟩
        exact hp'.turn_short hτ h hc0 (fun v => (ContinuousLinearMap.le_opNorm _ v).trans
          (mul_le_mul_of_nonneg_right (hs _ (hp'.dom σ h)) (norm_nonneg _))) ⟨hν.le,hν1⟩ ht)
  · intro σ h s₀ hs hp k hk y hy hyl
    exact hlim σ h s₀ hs hp k hk y (fun j => regularExterior_sub none σ _ (hy j)) hyl
  · rintro σ h s₀ hs hp _ ⟨t,ht,rfl⟩
    exact (hax hs hp).turn_inj hτ h hν ht
  · rintro σ h x hx ha hC _ ⟨t,ht,rfl⟩ i hi hc
    change t • st.turn τ σ _ ν (X.lin σ ((st.marks i).p-x)) = 0
    rw [turn_axis (lin_mem_axSub (sub_mem_faceSpan hi hx)),smul_zero]
  · intro σ θ h1 h2 x hx ha hC
    have hpl := chart_mem_plane (X := X) hx
    have hxe : X.axPt τ (X.chart τ x) = x := axPt_chart hx
    have hp' := hax hC hpl
    rw [hxe] at hp'
    obtain ⟨c,hc,hp⟩ := turn_pair hτ hbdry h1 h2 hp' ha hν
    obtain ⟨K,hK,hlink⟩ := link_faces (st := st) hτ h1 h2
    refine ⟨c,hc,fun ε hε => ?_⟩
    obtain ⟨δ,hδ,hev⟩ := orth_pair R hτ O hν.le hν1 hTc hTn hΛ (hD₁ (hκD hC)) hpl (hT _ hC hpl) hK hε h1 h2
    rw [hxe] at hev
    obtain ⟨δ₁,hδ₁,k1⟩ := Metric.continuous_iff.mp (X.chart_continuous σ) x δ hδ
    obtain ⟨δ₂,hδ₂,k2⟩ := Metric.continuous_iff.mp (X.chart_continuous θ) x δ hδ
    refine ⟨min (δ/2) (min δ₁ δ₂),lt_min (half_pos hδ) (lt_min hδ₁ hδ₂),?_⟩
    filter_upwards [hev] with m hm y hy z hz hyx hzx
    have hd : ‖y-z‖ < δ := by
      have e1 : y-z = (y-x)-(z-x) := by abel
      rw [e1]
      have := norm_sub_le (y-x) (z-x)
      have := hyx.trans_le (min_le_left _ _)
      have := hzx.trans_le (min_le_left _ _)
      linarith
    obtain ⟨t,ht,hb⟩ := hm _ _ ‖y-z‖
      (k1 y (by rw [dist_eq_norm]; exact hyx.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
      (k2 z (by rw [dist_eq_norm]; exact hzx.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
      (norm_nonneg _) hd (hlink y hy z hz)
    have ht' : t ∈ Icc (0:ℝ) 1 := by
      rcases ht with rfl | rfl
      · exact weight_mem O _ _ _
      · exact weight_mem O _ _ _
    rw [turn_chart h1 hx,turn_chart h2 hx] at hb
    have hpp := hp t ht' _ (sub_mem_sector (simplex_mono h1 hx) hy) _ (sub_mem_sector (simplex_mono h2 hx) hz)
    rw [sub_sub_sub_cancel_right] at hpp
    exact ⟨_,hb,hpp.1,hpp.2⟩

end Tube

/-- The maps of all cofaces can be made equal, near a compact part of `τ`, to
the map of `τ` plus a smooth small orthogonal transverse part. -/
theorem orthogonalize (hn : 0 < n) (hle : n ≤ N) (R : st.AxisReady τ) (hτ : τ.val ∉ st.S)
    (hbdry : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ st.S) {D₁ K : Set (PL.𝔼 n)} (hD : IsOpen D₁)
    (hD₁ : D₁ ⊆ st.extDom τ) (hA : ContDiffOn ℝ ∞ₛ (st.extMap τ) D₁) (hK : IsCompact K) (hKD : K ⊆ D₁)
    {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) (h4 : st.η₀ ≤ 1/4) {η : ℝ} (hη : st.η₀ < η) {tol : ℝ}
    (htol : 0 < tol) :
    ∃ (V : X.K.faces → PL.𝔼 n → PL.𝔼 N) (st' : SkeletonState X N) (T : PL.𝔼 n → X.Fam N),
      st.MultiReplaced st' V η tol ∧ ContDiff ℝ ∞ₛ T ∧ (∀ s, T s ∈ X.coherent N τ) ∧
      (∀ s σ, ‖T s σ‖ ≤ 2*ν) ∧
      (∀ s ∈ st.extDom τ, ∀ σ z, ∀ w ∈ X.axSub τ τ, ⟪T s σ z,fderiv ℝ (st.extMap τ) s w⟫ = 0) ∧
      (∀ y ∈ X.axPlane τ, V τ y = st.extMap τ y) ∧ ContDiffOn ℝ ∞ₛ (V τ) D₁ ∧
      ∃ O, IsOpen O ∧ K ⊆ O ∧ ∃ ρ > 0, ∀ σ : X.K.faces, τ.val ⊆ σ.val → ∀ y,
        X.foot τ σ y ∈ O → ‖X.perp τ σ y‖ ≤ ρ →
          V σ y = st.extMap τ (X.foot τ σ y)+T (X.foot τ σ y) σ (X.perp τ σ y) := by
  obtain ⟨κ,k1,k2,k3,k4,O₁,k5,k6,k7⟩ := smooth_cutoff hK hD hKD
  have hC : IsCompact (tsupport κ) := k3
  obtain ⟨T,t1,t2,t3,t4,t5,t6⟩ := exists_frames R hτ hD hD₁ hA hC k4 hν.le
  choose Λ hΛ0 hΛ using t4
  have hCD : ∀ s ∈ tsupport κ, s ∈ X.axPlane τ → s ∈ st.extDom τ := fun s hs _ => hD₁ (k4 hs)
  obtain ⟨r₀,hr₀,hr⟩ := R.tube_radius hτ hbdry hC hCD
  obtain ⟨χ,L,O,hL⟩ := exists_orthCut k1 k2 k3 hΛ0 hr₀
  have hT := orth_tube R hτ hbdry O hL k1 hD hD₁ hA k4 (fun σ h => (hr σ h).1) hν hν1 t1 t2 t3 hΛ t6
  obtain ⟨m,st',hst⟩ := (hT.replace hτ hbdry hC hCD hr hn hle le_rfl le_rfl h4 hη tol htol).exists
  obtain ⟨ρ,hρ,hχ⟩ := O.χ_zero m
  refine ⟨_,st',T m,hst,t1 m,t2 m,t3 m,t5 m,?_,?_,O₁,k5,k6,ρ,hρ,?_⟩
  · intro y hy
    have h1 : τ.val ⊆ τ.val := Finset.Subset.refl _
    have h2 : X.foot τ τ y = y ∧ X.perp τ τ y = 0 := by
      have e0 : X.perp τ τ y = 0 := perpLin_of_mem hy
      have := tube_point (X := X) h1 y
      rw [e0,add_zero,chart_axPt (foot_mem_plane h1 y)] at this
      exact ⟨this,e0⟩
    change st.extMap τ y+st.orthMap τ κ χ T m τ y = _
    rw [orthMap_apply h1]
    unfold rest
    rw [h2.1,h2.2,map_zero,add_zero,sub_self,smul_zero,add_zero]
  · intro y hy
    have h1 := hA.contDiffAt (hD.mem_nhds hy)
    exact (h1.add (orth_smooth hD hA k1 k4 t1 O le_rfl m τ h1)).contDiffWithinAt
  · intro σ h y hy hr
    change st.extMap σ y+st.orthMap τ κ χ T m σ y = _
    rw [orthMap_apply h]
    unfold orthWeight rest
    rw [k7 _ hy,hχ _ hr,sub_zero,mul_one,one_smul]; abel

end SkeletonState
end PL
