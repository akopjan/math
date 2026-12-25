module

public import AxisTransfer

@[expose] public section

/-! One wave along `τ` in the presence of cofaces, committed as a new state. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

local notation "∞ₛ" => ((⊤ : ℕ∞) : WithTop ℕ∞)

theorem two_le_inf : (2 : WithTop ℕ∞) ≤ ∞ₛ :=
  show ((2:ℕ∞):WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.mpr le_top

theorem eventually_unshift {p : ℕ → Prop} (M : ℕ) (h : ∀ᶠ m in atTop, p (m+M)) : ∀ᶠ m in atTop, p m := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨k+M,fun m hm => ?_⟩
  have := hk (m-M) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at this

theorem sq_error {F : Type*} [NormedAddCommGroup F] {b m : F} {ε r t : ℝ} (hr : 0 ≤ r)
    (h : ‖m-b‖ ≤ ε*r) (hb : ‖b‖ ≤ 2*r) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (ht : 5*ε ≤ t) :
    ‖b‖^2-t*r^2 ≤ ‖m‖^2 ∧ ‖m‖^2 ≤ ‖b‖^2+t*r^2 := by
  have h2 : ‖m‖ ≤ ‖b‖+ε*r := by have := norm_add_le b (m-b); rw [add_sub_cancel] at this; linarith
  have h3 : ‖b‖ ≤ ‖m‖+ε*r := by have := norm_sub_le m (m-b); rw [sub_sub_cancel] at this; linarith
  have h4 := norm_nonneg b
  have h5 := norm_nonneg m
  have h6 : 0 ≤ ε*r := mul_nonneg h0 hr
  have h7 : ε*r ≤ r := mul_le_of_le_one_left hr h1
  have h8 : 5*ε*r^2 ≤ t*r^2 := mul_le_mul_of_nonneg_right ht (sq_nonneg r)
  have h9 : ‖b‖*(ε*r) ≤ 2*r*(ε*r) := mul_le_mul_of_nonneg_right hb h6
  have h10 : ε*r*(ε*r) ≤ r*(ε*r) := mul_le_mul_of_nonneg_right h7 h6
  constructor
  · by_cases h11 : ‖b‖ ≤ ε*r
    · have : ‖b‖^2 ≤ (ε*r)^2 := pow_le_pow_left₀ h4 h11 2
      nlinarith [sq_nonneg ‖m‖]
    · have : (‖b‖-ε*r)^2 ≤ ‖m‖^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith [sq_nonneg (ε*r)]
  · have : ‖m‖^2 ≤ (‖b‖+ε*r)^2 := pow_le_pow_left₀ h5 h2 2
    nlinarith

variable {n N : ℕ} {X : Polyhedron n} {τ σ θ : X.K.faces}

theorem push_plane {φ : ℝ → ℝ} {l : ℕ → ℝ} (hφ : ∀ r, |r| ≤ 1/2 → φ r = 1)
    (V : ℕ → PL.𝔼 n → PL.𝔼 N) (m : ℕ) {y : PL.𝔼 n} (hy : y ∈ X.axPlane τ) :
    pushMap X τ φ l V m τ y = V m y := by
  unfold pushMap
  rw [if_pos (Finset.Subset.refl _),(foot_self hy).1,(foot_self hy).2,norm_zero,zero_div,
    hφ 0 (by rw [abs_zero]; norm_num),one_smul]

namespace SkeletonState
variable {st : SkeletonState X N}

theorem AxisReady.of_same {st' : SkeletonState X N} (R : st.AxisReady τ) (hS : st'.S = st.S)
    (hD : st'.extDom = st.extDom) : st'.AxisReady τ := by
  unfold AxisReady; rw [hS,hD]; exact R

/-- Metric data of a wave at a point of the plane of `τ`. -/
theorem push_deriv (hτ : τ.val ∉ st.S) {φ : ℝ → ℝ} {l : ℕ → ℝ} (hφ : ∀ r, |r| ≤ 1/2 → φ r = 1)
    {V : ℕ → PL.𝔼 n → PL.𝔼 N} {m : ℕ} (hV : ContDiff ℝ 2 (V m))
    (hU : ContDiff ℝ 2 (pushMap X τ φ l V m τ)) {y v : PL.𝔼 n} (hy : y ∈ X.axPlane τ)
    (hyD : y ∈ st.extDom τ) (hv : v ∈ X.axSub τ τ) :
    fderiv ℝ (st.newMap (pushMap X τ φ l V) m τ) y v =
      fderiv ℝ (st.extMap τ) y v+fderiv ℝ (V m) y v := by
  have h1 : DifferentiableAt ℝ (st.extMap τ) y :=
    ((st.extMap_smooth τ hτ).differentiableOn (by norm_num)).differentiableAt
      ((st.extDom_open τ hτ).mem_nhds hyD)
  have h2 := hV.differentiable (by norm_num) y
  have h3 := hU.differentiable (by norm_num) y
  have e : fderiv ℝ (fun y => st.extMap τ y+V m y) y = fderiv ℝ (st.extMap τ) y+fderiv ℝ (V m) y :=
    (h1.hasFDerivAt.add h2.hasFDerivAt).fderiv
  change _ = (fderiv ℝ (st.extMap τ) y+fderiv ℝ (V m) y) v
  rw [← e]
  refine fderiv_plane hy hv (Eventually.of_forall fun z hz => ?_) (h1.add h3) (h1.add h2)
  change st.extMap τ z+pushMap X τ φ l V m τ z = _
  rw [push_plane hφ V m hz]

set_option maxHeartbeats 1000000 in
/-- One wave along `τ`. -/
theorem axis_wave (hn : 0 < n) (hcodim : n < N) (R : st.AxisReady τ) (hτ : τ.val ∉ st.S)
    (hbdry : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ st.S) {D₁ K : Set (PL.𝔼 n)}
    (hD₁ : D₁ ⊆ st.extDom τ) (hA : ContDiffOn ℝ ∞ₛ (st.extMap τ) D₁) (hK : IsCompact K)
    (hKc : Convex ℝ K) (hKn : ∃ y ∈ K, y ∈ X.axPlane τ) (hKD : K ⊆ st.extDom τ) {η₁ : ℝ} (hη₁ : 0 ≤ η₁)
    (hCon : st.ContactOK τ (st.extMap τ) η₁) (hFan : st.FanOK τ (st.extMap τ) η₁) {ν c₁ δ : ℝ}
    (hν : 0 ≤ ν) (hO : ∀ s ∈ K, s ∈ X.axPlane τ → st.OrthAt τ ν s) (hc₁ : 0 ≤ c₁)
    (hAc : ∀ s ∈ K, s ∈ X.axPlane τ → ∀ v ∈ X.axSub τ τ, ‖fderiv ℝ (st.extMap τ) s v‖ ≤ c₁*‖v‖)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1/4) (hsh : ((1+2*δ)*c₁)^2+ν^2 < 1) (ψ a : PL.𝔼 n → ℝ)
    (hψ : ContDiff ℝ 2 ψ) (ha : Continuous a) (haK : tsupport a ⊆ interior K)
    (hδ : ∀ y ∈ K, y ∈ X.axPlane τ → ∀ v ∈ X.axSub τ τ,
      |a y*fderiv ℝ ψ y v| ≤ δ*‖fderiv ℝ (st.extMap τ) y v‖)
    (hkill : ∀ y ∈ st.extAdm τ, y ∈ K → ∀ z ∈ st.contactSpan τ y, a y*fderiv ℝ ψ y z = 0)
    {η' η η₂ : ℝ} (h1 : st.η₀ ≤ η') (h2 : η₁/(1-2*δ) ≤ η') (h3 : η' ≤ 1/4) (h4 : η' < η)
    (h5 : η₁ < η₂) {t : ℝ} (ht : 0 < t) :
    ∃ (V : X.K.faces → PL.𝔼 n → PL.𝔼 N) (st' : SkeletonState X N), st.MultiReplaced st' V η t ∧
      st'.ContactOK τ (st'.extMap τ) η₂ ∧ st'.FanOK τ (st'.extMap τ) η₂ ∧
      ContDiffOn ℝ ∞ₛ (st'.extMap τ) D₁ ∧
      (∀ y ∈ X.axPlane τ, y ∉ K → st'.extMap τ y = st.extMap τ y) ∧
      (∀ y ∈ X.axPlane τ, ‖st'.extMap τ y-st.extMap τ y‖ ≤ t) ∧
      ∀ y ∈ st.extDom τ, y ∈ X.axPlane τ → ∀ v ∈ X.axSub τ τ,
        ‖fderiv ℝ (st.extMap τ) y v‖^2+(a y*fderiv ℝ ψ y v)^2-t*‖v‖^2 ≤
          ‖fderiv ℝ (st'.extMap τ) y v‖^2 ∧
        ‖fderiv ℝ (st'.extMap τ) y v‖^2 ≤
          ‖fderiv ℝ (st.extMap τ) y v‖^2+(a y*fderiv ℝ ψ y v)^2+(δ^4+t)*‖v‖^2 := by
  have hrefl : τ.val ⊆ τ.val := Finset.Subset.refl _
  have hdim : Module.finrank ℝ (X.axSub τ τ) < Module.finrank ℝ (PL.𝔼 N) := by
    refine (Submodule.finrank_le _).trans_lt ?_
    rw [finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]; exact hcodim
  have hAcont : ContinuousOn (fun y => fderiv ℝ (st.extMap τ) y) (st.extDom τ) :=
    (st.extMap_smooth τ hτ).continuousOn_fderiv_of_isOpen (st.extDom_open τ hτ) (by norm_num)
  obtain ⟨V,ε,C,hC,hCK,hCp,hε,hVs,hV0,hVε,hVd,hVl⟩ := plane_wave (F := PL.𝔼 N) (X.axSub τ τ)
    (X.chart τ (X.ctr τ)) hdim K hK hKc hKn (fun y => fderiv ℝ (st.extMap τ) y) (hAcont.mono hKD)
    (fun y hy _ v _ h => by
      apply st.extMap_imm τ hτ y (hKD hy); rw [h,map_zero])
    ψ a hψ ha haK δ hδ0 (by linarith) hδ
  have hε0 (m) : 0 ≤ ε m := (norm_nonneg _).trans (hVε m 0)
  have hCD : ∀ s ∈ C, s ∈ X.axPlane τ → s ∈ st.extDom τ := fun s hs _ => hKD (hCK hs)
  have hproj (v : PL.𝔼 n) (hv : v ∈ X.axSub τ τ) : (X.axSub τ τ).starProjection v = v :=
    Submodule.starProjection_eq_self_iff.mpr hv
  let S : PL.𝔼 n → Set (PL.𝔼 n →L[ℝ] PL.𝔼 N) := fun s =>
    {D | WaveDiff ((fderiv ℝ (st.extMap τ) s).comp (X.axSub τ τ).starProjection)
      ((fderiv ℝ ψ s).comp (X.axSub τ τ).starProjection) (a s) D}
  have P : BasePert τ V C S :=
    ⟨fun m => (hVs m).of_le two_le_inf,fun m s hs hn => hV0 m s hs hn,⟨ε,hε,hVε⟩,hVl,
      fun s _ => WaveDiff.compact _ _ _,fun s _ => WaveDiff.convex _ _ _,
      fun s _ => ⟨0,WaveDiff.zero_mem _ _ _⟩⟩
  have hsize : ∀ s ∈ C, s ∈ X.axPlane τ → ∀ D ∈ S s, ∀ v ∈ X.axSub τ τ,
      ‖D v‖ ≤ 2*δ*‖fderiv ℝ (st.extMap τ) s v‖ := by
    intro s hs hsp D hD v hv
    have h6 := WaveDiff.small hD (δ := δ) (z := v) (by
      simp only [ContinuousLinearMap.comp_apply,hproj v hv]; exact hδ s (hCK hs) hsp v hv)
    simpa only [ContinuousLinearMap.comp_apply,hproj v hv] using h6
  have hcax (s) (hs : s ∈ st.extAdm τ) (z) (hz : z ∈ st.contactSpan τ s) : z ∈ X.axSub τ τ := by
    rw [← faceDir_eq_axSub]; exact st.contactSpan_le_faceDir τ hτ s hs hz
  have hlike : ∀ s ∈ C, s ∈ st.extAdm τ → s ∈ X.axPlane τ → ∀ D ∈ S s,
      WaveLike (fderiv ℝ (st.extMap τ) s) (X.axSub τ τ) (st.contactSpan τ s) (2*δ) D := by
    intro s hs hsa hsp D hD
    have hz0 (z) (hz : z ∈ st.contactSpan τ s) :
        a s*((fderiv ℝ ψ s).comp (X.axSub τ τ).starProjection) z = 0 := by
      rw [ContinuousLinearMap.comp_apply,hproj z (hcax s hsa z hz)]
      exact hkill s hsa (hCK hs) z hz
    refine ⟨hsize s hs hsp D hD,fun z hz => WaveDiff.kill hD (hz0 z hz),fun z hz v => ?_⟩
    have h6 := WaveDiff.perp hD (hz0 z hz) v
    simpa only [ContinuousLinearMap.comp_apply,hproj z (hcax s hsa z hz)] using h6
  have L : st.BaseLim τ C S (η₁/(1-2*δ)) := wave_base_lim R hτ hCD (by linarith) (by linarith) hη₁ hν
    hc₁ hFan (fun s hs v hv => hAc s (hCK hs) (hCp s hs) v hv) hsh
    (fun s hs => hO s (hCK hs) (hCp s hs)) hsize hlike
  obtain ⟨r₀,hr₀,hr⟩ := R.tube_radius hτ hbdry hC hCD
  obtain ⟨φ,l,hφ,hφ1,hl,hUs,hUinf,T⟩ := exists_push R hτ hCD hr₀ (fun σ h => (hr σ h).1) P L
  set U := pushMap X τ φ l V with hU
  have hrep := T.replace hτ hbdry hC hCD hr hn hcodim.le h1 h2 h3 h4 t ht
  -- derivatives of the new map along the plane
  have hder (m) (y) (hy : y ∈ st.extDom τ) (hyp : y ∈ X.axPlane τ) : ∃ D : PL.𝔼 n →L[ℝ] PL.𝔼 N,
      ∀ v ∈ X.axSub τ τ,
        ‖fderiv ℝ (st.newMap U m τ) y v-(fderiv ℝ (st.extMap τ) y v+D v)‖ ≤ ε m*‖v‖ ∧
        ‖fderiv ℝ (st.extMap τ) y v‖^2+(a y*fderiv ℝ ψ y v)^2 ≤ ‖fderiv ℝ (st.extMap τ) y v+D v‖^2 ∧
        ‖fderiv ℝ (st.extMap τ) y v+D v‖^2 ≤ ‖fderiv ℝ (st.extMap τ) y v‖^2+
          (a y*fderiv ℝ ψ y v)^2+δ^4*‖fderiv ℝ (st.extMap τ) y v‖^2 ∧
        (a y*fderiv ℝ ψ y v)^2 ≤ δ^2*‖fderiv ℝ (st.extMap τ) y v‖^2 := by
    by_cases hyK : y ∈ K
    · obtain ⟨D,-,d2,d3⟩ := hVd m y hyK hyp
      refine ⟨D,fun v hv => ⟨?_,(d3 v hv).1,(d3 v hv).2,?_⟩⟩
      · rw [push_deriv hτ hφ1 ((hVs m).of_le two_le_inf) (hUs m τ) hyp hy hv,add_sub_add_left_eq_sub]
        exact ((fderiv ℝ (V m) y-D).le_opNorm v).trans (mul_le_mul_of_nonneg_right d2 (norm_nonneg _))
      · rw [← mul_pow,← sq_abs (a y*fderiv ℝ ψ y v)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hδ y hyK hyp v hv) 2
    · have ha0 : a y = 0 := by
        by_contra h; exact hyK (interior_subset (haK (subset_tsupport a h)))
      refine ⟨0,fun v hv => ?_⟩
      have h6 : fderiv ℝ (V m) y v = 0 := by
        have h7 := fderiv_plane (g := fun _ => (0:PL.𝔼 N)) hyp hv (f := V m) (by
          filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hyK (hCK h)] with z hz hzp
          exact hV0 m z hzp hz) ((hVs m).differentiable (by simp) y) (differentiableAt_const _)
        rw [h7,fderiv_fun_const]; rfl
      rw [push_deriv hτ hφ1 ((hVs m).of_le two_le_inf) (hUs m τ) hyp hy hv,h6,ha0,zero_mul,zero_apply,
        add_zero,sub_self,norm_zero]
      refine ⟨mul_nonneg (hε0 m) (norm_nonneg _),by simp,?_,
        (zero_pow two_ne_zero).trans_le (by positivity)⟩
      have : 0 ≤ δ^4*‖fderiv ℝ (st.extMap τ) y v‖^2 := by positivity
      linarith
  have hdomreg (y) (h : y ∈ st.extDom τ) : y ∈ regularExterior X none τ (st.extDom τ) := h
  have hdE (y) (h : y ∈ st.extDom τ) : DifferentiableAt ℝ (st.extMap τ) y :=
    ((st.extMap_smooth τ hτ).differentiableOn (by norm_num)).differentiableAt
      ((st.extDom_open τ hτ).mem_nhds h)
  have hnew (m) (y) (h : y ∈ st.extDom τ) : fderiv ℝ (st.newMap U m τ) y =
      fderiv ℝ (st.extMap τ) y+fderiv ℝ (U m τ) y :=
    ((hdE y h).hasFDerivAt.add ((hUs m τ).differentiable (by norm_num) y).hasFDerivAt).fderiv
  -- persistence of the conditions on `τ`
  obtain ⟨M,hM⟩ := (T.pert hτ hC hr).seq
  have hF := (hM M le_rfl).face τ hτ
  have hLL : st.LongLim τ (fun m => st.newMap U (m+M) τ) := by
    intro y₀ hy₀ k hk y hy hyl
    have hy₀D := st.extAdm_sub τ hτ hy₀
    have hy₀p := st.adm_plane hτ hy₀
    have hyD (j) : y j ∈ st.extDom τ := (hy j).1
    have hyp (j) : y j ∈ X.axPlane τ := simplex_plane (hy j).2.1
    have hk' : Tendsto (fun j => k j+M) atTop atTop := 
      tendsto_atTop_mono (fun j => Nat.le_add_right _ _) hk
    have hAl : Tendsto (fun j => fderiv ℝ (st.extMap τ) (y j)) atTop (𝓝 (fderiv ℝ (st.extMap τ) y₀)) :=
      (hAcont.continuousAt ((st.extDom_open τ hτ).mem_nhds hy₀D)).tendsto.comp hyl
    -- any limit does not shorten longitudinal vectors
    have hlow (ϕ : ℕ → ℕ) (hϕ : StrictMono ϕ) (B : PL.𝔼 n →L[ℝ] PL.𝔼 N)
        (hB : Tendsto (fun j => fderiv ℝ (st.newMap U (k (ϕ j)+M) τ) (y (ϕ j))) atTop (𝓝 B))
        (v) (hv : v ∈ X.axSub τ τ) : ‖fderiv ℝ (st.extMap τ) y₀ v‖ ≤ ‖B v‖ := by
      have hϕ' := hϕ.tendsto_atTop
      have l1 := (tendsto_eval hB v).norm
      have l2 := (tendsto_eval (hAl.comp hϕ') v).norm
      have l3 : Tendsto (fun j => ε (k (ϕ j)+M)*‖v‖) atTop (𝓝 0) := by
        have := (hε.comp (hk'.comp hϕ')).mul_const ‖v‖; rwa [zero_mul] at this
      have l4 := l1.add l3
      rw [add_zero] at l4
      refine le_of_tendsto_of_tendsto' l2 l4 fun j => ?_
      obtain ⟨D,hD⟩ := hder (k (ϕ j)+M) _ (hyD (ϕ j)) (hyp (ϕ j))
      obtain ⟨d1,d2,-,-⟩ := hD v hv
      have d3 : ‖fderiv ℝ (st.extMap τ) (y (ϕ j)) v‖ ≤ ‖fderiv ℝ (st.extMap τ) (y (ϕ j)) v+D v‖ :=
        le_of_sq_le_sq (by nlinarith [sq_nonneg (a (y (ϕ j))*fderiv ℝ ψ (y (ϕ j)) v)]) (norm_nonneg _)
      have d4 := norm_sub_norm_le (fderiv ℝ (st.extMap τ) (y (ϕ j)) v+D v)
        (fderiv ℝ (st.newMap U (k (ϕ j)+M) τ) (y (ϕ j)) v)
      rw [norm_sub_rev] at d4
      change ‖fderiv ℝ (st.extMap τ) (y (ϕ j)) v‖ ≤ _
      linarith
    by_cases hyC : y₀ ∈ C
    · have hlim := T.lim τ hrefl y₀ hyC hy₀p
      rw [chart_axPt hy₀p] at hlim
      obtain ⟨ϕ,hϕ,D,⟨s,hs,B,hB,rfl⟩,hD⟩ := hlim _ hk' y (fun j => hdomreg _ (hyD j)) hyl
      have hW := hlike y₀ hyC hy₀ hy₀p B hB
      have hlim2 : Tendsto (fun j => fderiv ℝ (st.newMap U (k (ϕ j)+M) τ) (y (ϕ j))) atTop
          (𝓝 (fderiv ℝ (st.extMap τ) y₀+s • B.comp (X.footLin τ τ))) :=
        ((hAl.comp hϕ.tendsto_atTop).add hD).congr fun j => (hnew _ _ (hyD (ϕ j))).symm
      have e1 (z) : (fderiv ℝ (st.extMap τ) y₀+s • B.comp (X.footLin τ τ)) z =
        fderiv ℝ (st.extMap τ) y₀ z+s • B (X.footLin τ τ z) := rfl
      have e2 (z) (hz : z ∈ st.contactSpan τ y₀) :
          (fderiv ℝ (st.extMap τ) y₀+s • B.comp (X.footLin τ τ)) z = fderiv ℝ (st.extMap τ) y₀ z := by
        rw [e1,footLin_self (hcax y₀ hy₀ z hz),hW.kill z hz,smul_zero,add_zero]
      refine ⟨ϕ,hϕ,_,⟨e2,fun z hz h => ?_,fun v hv => ?_⟩,hlim2⟩
      · rw [e2 z hz,e1,inner_add_right,inner_smul_right,
          real_inner_comm (B (X.footLin τ τ h)),hW.perp z hz,mul_zero,add_zero]
      · exact hlow ϕ hϕ _ hlim2 v (by rw [← faceDir_eq_axSub]; exact hv)
    · obtain ⟨δ',hδ',hfar⟩ := T.far hC τ (y₀ := y₀) fun h => hyC (by
        have := h.2.2; rwa [(foot_self hy₀p).1] at this)
      have hlim2 : Tendsto (fun j => fderiv ℝ (st.newMap U (k j+M) τ) (y j)) atTop
          (𝓝 (fderiv ℝ (st.extMap τ) y₀)) := by
        refine hAl.congr' ?_
        filter_upwards [hyl.eventually (ball_mem_nhds y₀ hδ'),hk'.eventually hfar] with j b1 b2
        have h6 : U (k j+M) τ =ᶠ[𝓝 (y j)] fun _ => (0:PL.𝔼 N) := by
          filter_upwards [isOpen_ball.mem_nhds b1] with z hz
          exact b2 z hz
        rw [hnew _ _ (hyD j),h6.fderiv_eq,fderiv_fun_const]
        exact (add_zero _).symm
      exact ⟨id,strictMono_id,_,⟨fun z _ => rfl,fun z _ h => rfl,fun v _ => le_rfl⟩,hlim2⟩
  have hc2 := eventually_unshift (p := fun m => st.ContactOK τ (st.newMap U m τ) η₂) M (FaceSeq.long_contact hF hτ hη₁ hCon hLL η₂ h5)
  have hf2 := eventually_unshift (p := fun m => st.FanOK τ (st.newMap U m τ) η₂) M (FaceSeq.long_fan hF hτ hη₁ hFan hLL η₂ h5)
  have hsmall : 0 < min 1 (min t (t/5)) := lt_min one_pos (lt_min ht (by positivity))
  obtain ⟨m,⟨st',H⟩,m2,m3,m4⟩ := (hrep.and (hc2.and (hf2.and
    (hε.eventually (gt_mem_nhds hsmall))))).exists
  have m5 : ε m ≤ 1 := (m4.trans_le (min_le_left _ _)).le
  have m6 : ε m ≤ t := (m4.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have m7 : ε m ≤ t/5 := (m4.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have hmap : st'.extMap τ = st.newMap U m τ := by rw [H.map]
  have hval (y) (hy : y ∈ X.axPlane τ) : st'.extMap τ y = st.extMap τ y+V m y := by
    rw [hmap]; change st.extMap τ y+pushMap X τ φ l V m τ y = _; rw [push_plane hφ1 V m hy]
  refine ⟨_,st',H,?_,?_,?_,?_,?_,?_⟩
  · rw [hmap]
    exact ContactOK.transfer (st := st) H.marks (by rw [H.dom]) (fun _ _ => rfl) hτ (fun _ _ _ _ => rfl) m2
  · rw [hmap]
    exact FanOK.transfer (st := st) H.marks (by rw [H.dom]) (fun _ _ => rfl) hτ (fun _ _ _ _ => rfl) m3
  · rw [hmap]; exact hA.add (hUinf m (hVs m)).contDiffOn
  · intro y hy hyK
    rw [hval y hy,hV0 m y hy fun h => hyK (hCK h),add_zero]
  · intro y hy
    rw [hval y hy,add_sub_cancel_left]; exact (hVε m y).trans m6
  · intro y hy hyp v hv
    obtain ⟨D,hD⟩ := hder m y hy hyp
    obtain ⟨d1,d2,d3,d4⟩ := hD v hv
    obtain ⟨c,c0,c1,hc⟩ := st.fderiv_short hτ
    have e1 : ‖fderiv ℝ (st.extMap τ) y v‖ ≤ ‖v‖ := by
      refine ((fderiv ℝ (st.extMap τ) y).le_opNorm v).trans ?_
      exact mul_le_of_le_one_left (norm_nonneg _) ((hc y hy).trans c1.le)
    have e2 : ‖fderiv ℝ (st.extMap τ) y v‖^2 ≤ ‖v‖^2 := pow_le_pow_left₀ (norm_nonneg _) e1 2
    have q1 : δ^2 ≤ 1 := pow_le_one₀ hδ0 (by linarith)
    have q2 : δ^4 ≤ 1 := pow_le_one₀ hδ0 (by linarith)
    have q3 : 0 ≤ δ^4 := by positivity
    have q4 := sq_nonneg ‖fderiv ℝ (st.extMap τ) y v‖
    have e3 : ‖fderiv ℝ (st.extMap τ) y v+D v‖ ≤ 2*‖v‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      have q5 := mul_le_mul_of_nonneg_right q1 q4
      have q6 := mul_le_mul_of_nonneg_right q2 q4
      nlinarith
    obtain ⟨b1,b2⟩ := sq_error (norm_nonneg v) d1 e3 (hε0 m) m5 (by linarith : 5*ε m ≤ t)
    rw [hmap]
    have q7 := mul_le_mul_of_nonneg_left e2 q3
    exact ⟨by linarith,by linarith⟩

end SkeletonState
end PL