module

public import AxisOrth
public import MaximalPreparation

@[expose] public section

/-! The map of `τ` is made smooth near its admissible set. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

local notation "∞ₛ" => ((⊤ : ℕ∞) : WithTop ℕ∞)

theorem two_le_inf' : (2 : WithTop ℕ∞) ≤ ∞ₛ :=
  show ((2:ℕ∞):WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.mpr le_top

section Analysis
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem cutoff_deriv {g : E → ℝ} {W : E → F} {b : E → E} {b' : E →L[ℝ] E} {y : E} {K' : ℝ}
    (hK' : 0 ≤ K') (hg : DifferentiableAt ℝ g y) (hgL : ∀ z, |g z-g y| ≤ K'*‖z-y‖)
    (hg1 : |g y| ≤ 1) (hW : DifferentiableAt ℝ W (b y)) (hb : HasFDerivAt b b' y) (hb1 : ‖b'‖ ≤ 1) :
    ‖fderiv ℝ (fun y => g y • W (b y)) y‖ ≤ ‖fderiv ℝ W (b y)‖+K'*‖W (b y)‖ := by
  have h1 : HasFDerivAt (fun y => W (b y)) ((fderiv ℝ W (b y)).comp b') y :=
    hW.hasFDerivAt.comp y hb
  have h2 := hg.hasFDerivAt.fun_smul h1
  rw [h2.fderiv]
  have h3 : ‖fderiv ℝ g y‖ ≤ K' := by
    refine norm_fderiv_le_of_lip' ℝ hK' (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]; exact hgL z
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) hg1).trans ?_
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hb1)
  · rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)

end Analysis

variable {n N : ℕ} {X : Polyhedron n} {τ σ θ : X.K.faces}

theorem sub_foot (y : PL.𝔼 n) : y-X.foot τ τ y = X.perp τ τ y := by
  have h := tube_point (X := X) (τ := τ) (Finset.Subset.refl _) y
  rw [chart_axPt (foot_mem_plane (Finset.Subset.refl _) y)] at h
  rw [← h]
  have e1 : X.foot τ τ (X.foot τ τ y+X.perp τ τ y) = X.foot τ τ y := by rw [h]
  have e2 : X.perp τ τ (X.foot τ τ y+X.perp τ τ y) = X.perp τ τ y := by rw [h]
  rw [e1,e2]; abel

namespace SkeletonState
variable {st : SkeletonState X N}

open Classical in
/-- Base points of the smoothing perturbation. -/
def smBase (X : Polyhedron n) (τ σ : X.K.faces) (y : PL.𝔼 n) : PL.𝔼 n :=
  if σ = τ then y else X.foot τ σ y

theorem smBase_deriv (σ : X.K.faces) : ∃ b' : PL.𝔼 n →L[ℝ] PL.𝔼 n, ‖b'‖ ≤ 1 ∧
    (∀ y, HasFDerivAt (smBase X τ σ) b' y) ∧ ContDiff ℝ 2 (smBase X τ σ) := by
  by_cases h : σ = τ
  · have e : smBase X τ σ = id := by ext1 y; exact if_pos h
    rw [e]
    exact ⟨ContinuousLinearMap.id ℝ _,ContinuousLinearMap.norm_id_le,fun y => hasFDerivAt_id y,contDiff_id⟩
  · have e : smBase X τ σ = X.foot τ σ := by ext1 y; exact if_neg h
    rw [e]
    exact ⟨X.footLin τ σ,ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      rw [one_mul]; exact footLin_le z,hasFDerivAt_foot,foot_contDiff⟩

theorem smBase_chart (h : τ.val ⊆ σ.val) {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val) :
    smBase X τ σ (X.chart σ x) = X.foot τ σ (X.chart σ x) := by
  by_cases h1 : σ = τ
  · subst h1
    unfold smBase
    rw [if_pos rfl,foot_axis h hx]
  · exact if_neg h1

set_option maxHeartbeats 1000000 in
/-- The smoothing step. -/
theorem axis_smooth (hn : 0 < n) (hle : n ≤ N) (R : st.AxisReady τ) (hτ : τ.val ∉ st.S)
    (hbdry : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ st.S) (h4 : st.η₀ ≤ 1/4) {η : ℝ}
    (hη : st.η₀ < η) {tol : ℝ} (htol : 0 < tol) :
    ∃ (V : X.K.faces → PL.𝔼 n → PL.𝔼 N) (st' : SkeletonState X N) (D₁ : Set (PL.𝔼 n)),
      st.MultiReplaced st' V η tol ∧ IsOpen D₁ ∧ D₁ ⊆ st.extDom τ ∧
      ContDiffOn ℝ ∞ₛ (st'.extMap τ) D₁ ∧ st'.extAdm τ ⊆ D₁ := by
  classical
  have hrefl : τ.val ⊆ τ.val := Finset.Subset.refl _
  have hDo := st.extDom_open τ hτ
  have hE := st.extAdm_compact τ hτ
  obtain ⟨κ,k1,k2,k3,k4,O,k5,k6,k7⟩ := smooth_cutoff hE hDo (st.extAdm_sub τ hτ)
  let f : PL.𝔼 n → PL.𝔼 N := fun y => κ y • st.extMap τ y
  have hsm : ContDiffOn ℝ 2 (st.extMap τ) (st.extDom τ) := st.extMap_smooth τ hτ
  have hf2 : ContDiff ℝ 2 f := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport κ
    · exact ((k1.of_le two_le_inf').contDiffAt).smul (hsm.contDiffAt (hDo.mem_nhds (k4 hy)))
    · have : f =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport κ).isOpen_compl.mem_nhds hy] with z hz
        change κ z • _ = _
        rw [image_eq_zero_of_notMem_tsupport hz,zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hfs : tsupport f ⊆ tsupport κ := closure_mono fun y hy h0 => hy (by
    change κ y • _ = _; rw [h0,zero_smul])
  have hfc : HasCompactSupport f := k3.of_isClosed_subset (isClosed_tsupport _) hfs
  obtain ⟨ρ₁,hρ₁,hρ₁D⟩ := IsCompact.exists_cthickening_subset_open k3 hDo k4
  let C := cthickening ρ₁ (tsupport κ)
  have hC : IsCompact C := IsCompact.cthickening k3
  obtain ⟨ρ₂,hρ₂,hρ₂D⟩ := hC.exists_cthickening_subset_open hDo hρ₁D
  let C' := cthickening ρ₂ C
  have hC' : IsCompact C' := hC.cthickening
  have hCC' : C ⊆ C' := self_subset_cthickening _
  have hCD : ∀ s ∈ C', s ∈ X.axPlane τ → s ∈ st.extDom τ := fun s hs _ => hρ₂D hs
  obtain ⟨r₀,hr₀,hr⟩ := R.tube_radius hτ hbdry hC' hCD
  obtain ⟨K,φ,hK,hφ,hφ0,hφ1,hφL,hφs⟩ := exists_radial_bump (PL.𝔼 n)
  let r₁ := min r₀ ρ₂
  have hr₁ : 0 < r₁ := lt_min hr₀ hρ₂
  let u : ℕ → ℝ := fun m => 1/((m:ℝ)+1)
  have hu (m) : 0 < u m := by positivity
  have hul : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let l : ℕ → ℝ := fun m => min r₁ (u m)
  have hl (m) : 0 < l m := lt_min hr₁ (hu m)
  have hl0 : Tendsto l atTop (𝓝 0) := squeeze_zero (fun m => (hl m).le) (fun m => min_le_right _ _) hul
  choose g g1 g2 g3 g4 using fun m => exists_C1_approx f (hf2.of_le (by norm_num)) hfc
    (ε := (u m)^2) (by have := hu m; positivity) hρ₁
  let W : ℕ → PL.𝔼 n → PL.𝔼 N := fun m y => g m y-f y
  have hWs (m) : ContDiff ℝ 2 (W m) := ((g1 m).of_le two_le_inf').sub hf2
  have hWd (m y) : ‖fderiv ℝ (W m) y‖ ≤ (u m)^2 := by
    have : fderiv ℝ (W m) y = fderiv ℝ (g m) y-fderiv ℝ f y :=
      ((((g1 m).differentiable (by simp)) y).hasFDerivAt.sub
        ((hf2.differentiable (by norm_num)) y).hasFDerivAt).fderiv
    rw [this]; exact g3 m y
  have hWC (m y) (hy : y ∉ C) : W m y = 0 := by
    change g m y-f y = 0
    have h1 : f y = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hy (self_subset_cthickening _ (hfs h))
    rw [h1,g4 m y fun h => hy (cthickening_subset_of_subset ρ₁ hfs h),sub_zero]
  let c (m : ℕ) (σ : X.K.faces) (y : PL.𝔼 n) : ℝ := φ (‖X.perp τ σ y‖/l m)
  have hcs (m) (σ : X.K.faces) : ContDiff ℝ 2 (c m σ) := by
    have h1 : c m σ = (fun z => φ ‖z‖) ∘ fun y => (l m)⁻¹ • X.perp τ σ y := by
      ext y
      simp only [c,Function.comp_apply,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos (hl m)]
      rw [div_eq_inv_mul]
    rw [h1]
    exact (hφs.of_le two_le_inf').comp ((contDiff_const_smul (l m)⁻¹).comp perp_contDiff)
  have hcL (m) (σ : X.K.faces) (y z) : |c m σ z-c m σ y| ≤ K/l m*‖z-y‖ := by
    refine (hφL _ _).trans ?_
    rw [← sub_div,abs_div,abs_of_pos (hl m),div_mul_eq_mul_div,mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (hl m).le) hK.le
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [perp_sub]; exact perpLin_le _
  have hc1 (m) (σ : X.K.faces) (y) : |c m σ y| ≤ 1 := by
    rw [abs_of_nonneg (hφ _).1]; exact (hφ _).2
  let U : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N := fun m σ y =>
    if τ.val ⊆ σ.val then c m σ y • W m (smBase X τ σ y) else 0
  have hU (m) {σ : X.K.faces} (h : τ.val ⊆ σ.val) (y) : U m σ y = c m σ y • W m (smBase X τ σ y) :=
    if_pos h
  let ε : ℕ → ℝ := fun m => (u m)^2+K/l m*(u m)^2
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => (u m)^2+K*((u m)^2/r₁+u m)) atTop (𝓝 0) := by
      have := (hul.pow 2).add ((((hul.pow 2).div_const r₁).add hul).const_mul K)
      simpa using this
    refine squeeze_zero (fun m => by have := hl m; positivity) (fun m => ?_) h1
    have h2 : (u m)^2/l m ≤ (u m)^2/r₁+u m := by
      rw [div_le_iff₀ (hl m)]
      have h3 := hu m
      rcases min_choice r₁ (u m) with h | h
      · have h' : l m = r₁ := h
        rw [h',add_mul,div_mul_cancel₀ _ hr₁.ne']; nlinarith
      · have h' : l m = u m := h
        rw [h',add_mul]
        have : 0 ≤ (u m)^2/r₁*u m := by positivity
        nlinarith
    have h3 : K/l m*(u m)^2 = K*((u m)^2/l m) := by ring
    change (u m)^2+K/l m*(u m)^2 ≤ _
    rw [h3]
    linarith [mul_le_mul_of_nonneg_left h2 hK.le]
  have hεu (m) : (u m)^2 ≤ ε m := by
    have : 0 ≤ K/l m*(u m)^2 := by have := hl m; positivity
    change _ ≤ (u m)^2+K/l m*(u m)^2; linarith
  have hUn (σ : X.K.faces) (h : τ.val ⊆ σ.val) (m y) : ‖U m σ y‖ ≤ ε m := by
    rw [hU m h,norm_smul,Real.norm_eq_abs]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (hc1 m σ y)).trans (g2 m _)).trans (hεu m)
  have hUs (σ : X.K.faces) (h : τ.val ⊆ σ.val) (m) : ContDiff ℝ 2 (U m σ) := by
    have : U m σ = fun y => c m σ y • W m (smBase X τ σ y) := by ext1 y; exact hU m h y
    rw [this]
    obtain ⟨b',-,-,b3⟩ := smBase_deriv (X := X) (τ := τ) σ
    exact (hcs m σ).smul ((hWs m).comp b3)
  have hUd (σ : X.K.faces) (h : τ.val ⊆ σ.val) (m y) : ‖fderiv ℝ (U m σ) y‖ ≤ ε m := by
    have : U m σ = fun y => c m σ y • W m (smBase X τ σ y) := by ext1 y; exact hU m h y
    rw [this]
    obtain ⟨b',b1,b2,-⟩ := smBase_deriv (X := X) (τ := τ) σ
    have hKl : 0 ≤ K/l m := (div_pos hK (hl m)).le
    refine (cutoff_deriv hKl ((hcs m σ).differentiable (by norm_num) y) (hcL m σ y) (hc1 m σ y)
      ((hWs m).differentiable (by norm_num) _) (b2 y) b1).trans ?_
    exact add_le_add (hWd m _) (mul_le_mul_of_nonneg_left (g2 m _) hKl)
  have hsupp : ∀ σ : X.K.faces, τ.val ⊆ σ.val → ∀ m y, U m σ y ≠ 0 →
      ‖X.perp τ σ y‖ ≤ l m ∧ X.foot τ σ y ∈ C' := by
    intro σ h m y hy
    rw [hU m h] at hy
    have h1 : ‖X.perp τ σ y‖ ≤ l m := by
      by_contra h2
      push_neg at h2
      apply hy
      have : c m σ y = 0 := hφ0 _ (by
        rw [abs_of_nonneg (div_nonneg (norm_nonneg _) (hl m).le),le_div_iff₀ (hl m),one_mul]; exact h2.le)
      rw [this,zero_smul]
    have h2 : smBase X τ σ y ∈ C := by
      by_contra h3; exact hy (by rw [hWC m _ h3,smul_zero])
    refine ⟨h1,?_⟩
    by_cases h3 : σ = τ
    · subst h3
      have e : smBase X σ σ y = y := if_pos rfl
      rw [e] at h2
      refine mem_cthickening_of_dist_le _ y ρ₂ _ h2 ?_
      rw [dist_comm,dist_eq_norm,sub_foot]
      exact h1.trans ((min_le_left _ _).trans (min_le_right _ _))
    · have e : smBase X τ σ y = X.foot τ σ y := if_neg h3
      rw [e] at h2; exact hCC' h2
  have T := small_tube (C := C') (r₀ := r₀) (U := U) R hτ hCD (fun σ h m y => if_neg h)
    ⟨l,hl0,fun m => (min_le_left _ _).trans (min_le_left _ _),hsupp⟩ hUs
    (fun m σ θ a b x hx hx' => by
      rw [hU m a,hU m b,smBase_chart a hx,smBase_chart b hx',foot_common a b hx hx']
      simp only [c]
      rw [perp_norm_common a b hx hx'])
    hε hUn hUd
  have hrep := T.replace hτ hbdry hC' hCD hr hn hle le_rfl le_rfl h4 hη tol htol
  obtain ⟨ρ,hρ,hρO⟩ := hE.exists_cthickening_subset_open k5 k6
  obtain ⟨κ₀,hκ₀,hnear⟩ := st.adm_near τ hτ (X.tubeSet τ τ C' r₀) (tubeSet_compact hrefl hC' r₀)
    (hr τ hrefl).1 ρ hρ
  obtain ⟨m,⟨st',H⟩,hm⟩ := (hrep.and (hε.eventually (gt_mem_nhds hκ₀))).exists
  let D₁ : Set (PL.𝔼 n) := (O ∩ {y | ‖X.perp τ τ y‖ < l m/2}) ∩ st.extDom τ
  have hD₁ : IsOpen D₁ :=
    (k5.inter (isOpen_lt perp_continuous.norm continuous_const)).inter hDo
  refine ⟨_,st',D₁,H,hD₁,inter_subset_right,?_,?_⟩
  · refine ((g1 m).contDiffOn (s := D₁)).congr fun y hy => ?_
    have h1 : c m τ y = 1 := hφ1 _ (by
      rw [abs_of_nonneg (div_nonneg (norm_nonneg _) (hl m).le),div_le_iff₀ (hl m)]
      have : ‖X.perp τ τ y‖ < l m/2 := hy.1.2
      linarith)
    have h2 : smBase X τ τ y = y := if_pos rfl
    rw [H.map]
    change st.extMap τ y+U m τ y = g m y
    rw [hU m hrefl,h1,h2,one_smul]
    change st.extMap τ y+(g m y-κ y • st.extMap τ y) = _
    rw [k7 y hy.1.1,one_smul]; abel
  · intro y hy
    have hτ' : τ.val ∉ st'.S := by rw [H.same_S]; exact hτ
    have hp := st'.adm_plane hτ' hy
    have hyD : y ∈ st.extDom τ := by rw [← H.dom]; exact st'.extAdm_sub τ hτ' hy
    rw [H.adm τ hτ] at hy
    have h1 := hnear (st.newMap U m τ) (fun z => by
        change ‖st.extMap τ z+U m τ z-st.extMap τ z‖ ≤ _
        rw [add_sub_cancel_left]; exact (hUn τ hrefl m z).trans hm.le) (fun z hz => by
        change st.extMap τ z+U m τ z = _
        by_cases h2 : U m τ z = 0
        · rw [h2,add_zero]
        · have h3 := hsupp τ hrefl m z h2
          exact (hz ⟨h3.1.trans ((min_le_left _ _).trans (min_le_left _ _)),h3.2⟩).elim) hy
    refine ⟨⟨hρO (thickening_subset_cthickening _ _ h1),?_⟩,hyD⟩
    change ‖X.perp τ τ y‖ < _
    rw [(foot_self hp).2,norm_zero]; exact half_pos (hl m)

end SkeletonState
end PL