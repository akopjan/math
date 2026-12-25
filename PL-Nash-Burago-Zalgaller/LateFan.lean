module

public import LateConditions

@[expose] public section

/-! Late members of a sequence of new exterior maps with a secant model satisfy
the differential conditions of a state. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {n N : ℕ} {X : Polyhedron n}

namespace SkeletonState
variable {st : SkeletonState X N}

theorem Frame.chart_mem {σ θ : X.K.faces} {x : PL.𝔼 X.m} {I : Finset (Fin st.numMarks)} {r : ℕ}
    {L : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m} (hL : st.Frame σ θ x I L) (z : PL.𝔼 r) :
    X.lin σ (L z) ∈ Submodule.span ℝ
      {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart σ (st.marks i).p-X.chart σ x} := by
  have h3 : L z ∈ LinearMap.range L := ⟨z,rfl⟩
  rw [hL.range] at h3
  have h4 := Submodule.mem_map_of_mem (f := (X.lin σ).toLinearMap) h3
  rw [Submodule.map_span] at h4
  refine Submodule.span_mono ?_ h4
  rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
  exact ⟨i,hi,X.lin_sub σ _ _⟩

theorem face_isClosed (θ : X.K.faces) : IsClosed (simplex θ.val) :=
  (θ.val.finite_toSet.isCompact_convexHull ℝ).isClosed

/-- Common admissible points of two faces accumulate at common old admissible
points. -/
theorem MultiSeq.pair_limit {V : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N}
    {G : X.K.faces → Set (PL.𝔼 n)} (A : st.MultiSeq V G) {σ θ : X.K.faces} (hσ : σ.val ∉ st.S)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (x : ℕ → PL.𝔼 X.m) (hx : ∀ j, x j ∈ simplex σ.val)
    (hx' : ∀ j, x j ∈ simplex θ.val) (ha : ∀ j, X.chart σ (x j) ∈ st.adm σ (V (k j) σ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x₀, x₀ ∈ simplex σ.val ∧ x₀ ∈ simplex θ.val ∧
      X.chart σ x₀ ∈ st.extAdm σ ∧ Tendsto (x ∘ φ) atTop (𝓝 x₀) := by
  obtain ⟨φ,hφ,y₀,hy₀,hlim⟩ := (A.face σ hσ).adm_limit hσ k hk _ ha
  have h := hy₀
  rw [st.extAdm_eq σ hσ] at h
  obtain ⟨x₀,hx₀,rfl⟩ := h.2.1
  have hl := X.tendsto_of_chart σ (x ∘ φ) x₀ (fun j => hx _) hx₀ hlim
  exact ⟨φ,hφ,x₀,hx₀,(face_isClosed θ).mem_of_tendsto hl (Eventually.of_forall fun j => hx' _),hy₀,hl⟩

theorem regular_differentiable {axis : Option (Finset (PL.𝔼 X.m))}
    {V : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N}
    (hs : ∀ ω : X.K.faces, ω.val ∉ st.S → ∀ m,
      ContDiffOn ℝ 2 (V m ω) (regularExterior X axis ω (st.extDom ω)))
    {ω : X.K.faces} (hω : ω.val ∉ st.S) (m : ℕ) {y : PL.𝔼 n}
    (hy : y ∈ regularExterior X axis ω (st.extDom ω)) : DifferentiableAt ℝ (V m ω) y :=
  ((hs ω hω m).differentiableOn (by norm_num)).differentiableAt
    ((regularExterior_isOpen X axis ω _ (st.extDom_open ω hω)).mem_nhds hy)

/-- Late fans are injective. -/
theorem MultiSeq.fan_inj_late {axis : Option (Finset (PL.𝔼 X.m))}
    {V : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N}
    {G : X.K.faces → Set (PL.𝔼 n)} (A : st.MultiSeq V G) {η' : ℝ} (hη' : 0 ≤ η')
    (hM : st.SecantModel V η')
    (hs : ∀ ω : X.K.faces, ω.val ∉ st.S → ∀ m,
      ContDiffOn ℝ 2 (V m ω) (regularExterior X axis ω (st.extDom ω)))
    (σ θ : X.K.faces) (hσ : σ.val ∉ st.S) (hθ : θ.val ∉ st.S) :
    ∀ᶠ m in atTop, ∀ x : PL.𝔼 X.m, x ∈ simplex σ.val → x ∈ simplex θ.val →
      X.chart σ x ∈ st.adm σ (V m σ) → X.chart θ x ∈ st.adm θ (V m θ) →
      X.chart σ x ∈ regularExterior X axis σ (st.extDom σ) →
      X.chart θ x ∈ regularExterior X axis θ (st.extDom θ) →
      ∀ u ∈ tangentSector σ.val x, ∀ v ∈ tangentSector θ.val x,
        fderiv ℝ (V m σ) (X.chart σ x) ((X.chart σ).linear u) =
          fderiv ℝ (V m θ) (X.chart θ x) ((X.chart θ).linear v) → u = v := by
  by_contra hn
  obtain ⟨k,hk,h⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push_neg at h
  choose x hx hx' ha ha' hr hr' u hu v hv he hne using h
  obtain ⟨φ,hφ,x₀,hx₀,hx₀',hx₀a,hl⟩ := A.pair_limit hσ k hk.tendsto_atTop x hx hx' ha
  obtain ⟨c,hc,hm⟩ := hM σ θ hσ hθ x₀ hx₀ hx₀' hx₀a
  obtain ⟨δ,hδ,hm⟩ := hm (c/4) (by positivity)
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp hl).eventually_lt_const hδ
  obtain ⟨j,hj,hjx⟩ := (((hk.comp hφ).tendsto_atTop.eventually hm).and h1).exists
  obtain ⟨W,hW1,hW2,_⟩ := deriv_pair (st := st) (V (k (φ j))) hη' (by positivity : 0 < c/4)
    (regular_differentiable hs hσ _ (hr (φ j))) (regular_differentiable hs hθ _ (hr' (φ j)))
    (fun q h1 h2 h3 h4 => A.compat _ σ θ hσ hθ q h1 h2 h3 h4) (st.extDom_open σ hσ)
    (st.extDom_open θ hθ) (regularExterior_sub axis σ _ (hr (φ j)))
    (regularExterior_sub axis θ _ (hr' (φ j))) hx₀ hx₀' (hx _) (hx' _) hjx hj (hu (φ j)) (hv (φ j))
  have he' : fderiv ℝ (V (k (φ j)) σ) (X.chart σ (x (φ j))) (X.lin σ (u (φ j))) =
      fderiv ℝ (V (k (φ j)) θ) (X.chart θ (x (φ j))) (X.lin θ (v (φ j))) := he (φ j)
  rw [he',sub_self,zero_sub,norm_neg] at hW1
  have h2 : 0 < ‖u (φ j)-v (φ j)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne (φ j)))
  nlinarith

set_option maxHeartbeats 1000000 in
/-- Sequences of violations of (28) with convergent frames do not exist. -/
theorem MultiSeq.fan_core {axis : Option (Finset (PL.𝔼 X.m))}
    {V : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N}
    {G : X.K.faces → Set (PL.𝔼 n)} (A : st.MultiSeq V G) {η' : ℝ} (hη' : 0 ≤ η')
    (hM : st.SecantModel V η') (C : st.ContactLim axis V) (hη₀ : st.η₀ < 1)
    (hs : ∀ ω : X.K.faces, ω.val ∉ st.S → ∀ m,
      ContDiffOn ℝ 2 (V m ω) (regularExterior X axis ω (st.extDom ω)))
    {η : ℝ} (hη : η' < η) {σ θ : X.K.faces} (hσ : σ.val ∉ st.S) (hθ : θ.val ∉ st.S)
    {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val) (hx' : x ∈ simplex θ.val)
    (ha : X.chart σ x ∈ st.extAdm σ) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (p : ℕ → PL.𝔼 X.m) (hp : ∀ j, p j ∈ simplex σ.val) (hp' : ∀ j, p j ∈ simplex θ.val)
    (hpl : Tendsto p atTop (𝓝 x))
    (hr : ∀ j, X.chart σ (p j) ∈ regularExterior X axis σ (st.extDom σ))
    (hr' : ∀ j, X.chart θ (p j) ∈ regularExterior X axis θ (st.extDom θ))
    (I : Finset (Fin st.numMarks)) (r : ℕ) (L : ℕ → PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m)
    (Λ : ℕ → PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n) (hΛ : ∀ j z, Λ j z = X.lin σ (L j z))
    (hLr : ∀ j, LinearMap.range (L j) = Submodule.span ℝ {v | ∃ i ∈ I, v = (st.marks i).p-p j})
    (L₀ : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m) (hL₀ : st.Frame σ θ x I L₀)
    (Λ₀ : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n) (hΛ₀ : ∀ z, Λ₀ z = X.lin σ (L₀ z))
    (hΛl : Tendsto (fun j => (Λ j).toContinuousLinearMap) atTop (𝓝 Λ₀.toContinuousLinearMap))
    (u v : ℕ → PL.𝔼 X.m) (hu : ∀ j, u j ∈ tangentSector σ.val (p j))
    (hv : ∀ j, v j ∈ tangentSector θ.val (p j))
    (hou : ∀ j z, ⟪X.lin σ (L j z),X.lin σ (u j)⟫ = 0)
    (hov : ∀ j z, ⟪X.lin θ (L j z),X.lin θ (v j)⟫ = 0) (z s : ℕ → PL.𝔼 r) (w : ℕ → PL.𝔼 N)
    (hw : ∀ j, w j = fderiv ℝ (V (k j) σ) (X.chart σ (p j)) (X.lin σ (u j))-
      fderiv ℝ (V (k j) θ) (X.chart θ (p j)) (X.lin θ (v j)))
    (hbad : ∀ j, Real.sqrt (‖z j‖^2-‖fderiv ℝ (V (k j) σ) (X.chart σ (p j)) (Λ j (z j))‖^2)*
      (η*‖w j-fderiv ℝ (V (k j) σ) (X.chart σ (p j)) (Λ j (s j))‖) <
        |⟪fderiv ℝ (V (k j) σ) (X.chart σ (p j)) (Λ j (z j)),w j⟫|) : False := by
  have hηp : 0 ≤ η := hη'.trans hη.le
  let D (j : ℕ) : PL.𝔼 r →ₗ[ℝ] PL.𝔼 N :=
    (fderiv ℝ (V (k j) σ) (X.chart σ (p j))).toLinearMap ∘ₗ (Λ j).toLinearMap
  let D₀ : PL.𝔼 r →ₗ[ℝ] PL.𝔼 N := (st.dext σ x).toLinearMap ∘ₗ L₀
  have hD₀ : Continuous D₀ := D₀.continuous_of_finiteDimensional
  replace hbad (j) : Real.sqrt (‖z j‖^2-‖D j (z j)‖^2)*(η*‖w j-D j (s j)‖) <
      |⟪D j (z j),w j⟫| := hbad j
  -- normalization
  have hz0 (j) : z j ≠ 0 := by
    intro h0
    have := hbad j
    rw [h0,map_zero,inner_zero_left,abs_zero] at this
    exact absurd this (not_lt.mpr (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hηp (norm_nonneg _))))
  have hw0 (j) : w j ≠ 0 := by
    intro h0
    have := hbad j
    rw [h0,inner_zero_right,abs_zero] at this
    exact absurd this (not_lt.mpr (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hηp (norm_nonneg _))))
  let q (j : ℕ) := ‖w j‖+‖s j‖
  have hq (j) : 0 < q j := add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (hw0 j)) (norm_nonneg _)
  let z' (j) := ‖z j‖⁻¹ • z j
  let w' (j) := (q j)⁻¹ • w j
  let s' (j) := (q j)⁻¹ • s j
  have hz' (j) : ‖z' j‖ = 1 := norm_smul_inv_norm (hz0 j)
  have hsum (j) : ‖w' j‖+‖s' j‖ = 1 := by
    simp only [w',s',norm_smul,norm_inv,Real.norm_of_nonneg (hq j).le]
    rw [← mul_add,inv_mul_cancel₀ (hq j).ne']
  have hbad' (j) : Real.sqrt (1-‖D j (z' j)‖^2)*(η*‖w' j-D j (s' j)‖) ≤ |⟪D j (z' j),w' j⟫| := by
    have hzp := norm_pos_iff.mpr (hz0 j)
    have hb := mul_le_mul_of_nonneg_left (hbad j).le
      (mul_pos (inv_pos.mpr hzp) (inv_pos.mpr (hq j))).le
    have e1 : 1-‖D j (z' j)‖^2 = (‖z j‖⁻¹)^2*(‖z j‖^2-‖D j (z j)‖^2) := by
      simp only [z',map_smul,norm_smul,norm_inv,norm_norm]
      field_simp
    have e2 : ‖w' j-D j (s' j)‖ = (q j)⁻¹*‖w j-D j (s j)‖ := by
      simp only [w',s',map_smul]
      rw [← smul_sub,norm_smul,norm_inv,Real.norm_of_nonneg (hq j).le]
    have e3 : |⟪D j (z' j),w' j⟫| = ‖z j‖⁻¹*(q j)⁻¹*|⟪D j (z j),w j⟫| := by
      simp only [z',w',map_smul,inner_smul_left,inner_smul_right,conj_trivial]
      rw [← mul_assoc,abs_mul,abs_of_pos (mul_pos (inv_pos.mpr (hq j)) (inv_pos.mpr hzp))]
      ring
    rw [e1,e2,e3,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_pos.mpr hzp).le]
    calc _ = ‖z j‖⁻¹*(q j)⁻¹*(Real.sqrt (‖z j‖^2-‖D j (z j)‖^2)*(η*‖w j-D j (s j)‖)) := by ring
      _ ≤ _ := hb
  -- comparison vectors from the secant model
  obtain ⟨c,hc,hm⟩ := hM σ θ hσ hθ x hx hx' ha
  have hev (i : ℕ) : ∀ᶠ j in atTop, ∃ W, ‖w j-W‖ ≤ 2*(c/4*(1/((i:ℝ)+1)))*‖u j-v j‖ ∧
      c*‖u j-v j‖ ≤ ‖W‖ ∧ st.PairBound σ θ x η' (u j) (v j) W := by
    have hεp : 0 < c/4*(1/((i:ℝ)+1)) := by positivity
    obtain ⟨δ,hδ,hm⟩ := hm _ hεp
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp hpl).eventually_lt_const hδ
    filter_upwards [hk.eventually hm,h1] with j hj hjx
    rw [hw]
    exact deriv_pair (st := st) (V (k j)) hη' hεp
      (regular_differentiable hs hσ _ (hr j)) (regular_differentiable hs hθ _ (hr' j))
      (fun q h1 h2 h3 h4 => A.compat _ σ θ hσ hθ q h1 h2 h3 h4) (st.extDom_open σ hσ)
      (st.extDom_open θ hθ) (regularExterior_sub axis σ _ (hr j))
      (regularExterior_sub axis θ _ (hr' j)) hx hx' (hp _) (hp' _) hjx hj (hu j) (hv j)
  obtain ⟨φ,hφ,hW⟩ := extraction_forall_of_eventually hev
  choose W hW1 hW2 hW3 using hW
  have hφ' := hφ.tendsto_atTop
  have hdq (i) : ‖u (φ i)-v (φ i)‖ ≤ 2/c*q (φ i) := by
    have h1 : ‖W i‖ ≤ ‖w (φ i)‖+‖w (φ i)-W i‖ := by
      have := norm_sub_norm_le (W i) (w (φ i))
      rw [norm_sub_rev] at this; linarith
    have h2 : 1/((i:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)])
    have h3 : 2*(c/4*(1/((i:ℝ)+1)))*‖u (φ i)-v (φ i)‖ ≤ c/2*‖u (φ i)-v (φ i)‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      nlinarith
    have h4 := hW1 i
    have h5 := hW2 i
    have h6 : c*‖u (φ i)-v (φ i)‖ ≤ 2*q (φ i) := by
      simp only [q]; linarith [norm_nonneg (s (φ i))]
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith
  -- convergent normalized vectors
  have hcpt := (isCompact_closedBall (0 : PL.𝔼 r) 1).prod
    ((isCompact_closedBall (0 : PL.𝔼 N) 1).prod (isCompact_closedBall (0 : PL.𝔼 r) 1))
  obtain ⟨⟨z₀,w₀,s₀⟩,_,ψ,hψ,hlim⟩ := hcpt.tendsto_subseq
    (x := fun i => (z' (φ i),w' (φ i),s' (φ i))) (fun i => by
      refine ⟨?_,?_,?_⟩ <;> simp only [mem_closedBall_zero_iff]
      · exact (hz' _).le
      · linarith [hsum (φ i),norm_nonneg (s' (φ i))]
      · linarith [hsum (φ i),norm_nonneg (w' (φ i))])
  have hψ' := hψ.tendsto_atTop
  have hχ : Tendsto (fun i => φ (ψ i)) atTop atTop := hφ'.comp hψ'
  have hzl : Tendsto (fun i => z' (φ (ψ i))) atTop (𝓝 z₀) :=
    (continuous_fst.tendsto (z₀,w₀,s₀)).comp hlim
  have hwl : Tendsto (fun i => w' (φ (ψ i))) atTop (𝓝 w₀) :=
    ((continuous_fst.comp continuous_snd).tendsto (z₀,w₀,s₀)).comp hlim
  have hsl : Tendsto (fun i => s' (φ (ψ i))) atTop (𝓝 s₀) :=
    ((continuous_snd.comp continuous_snd).tendsto (z₀,w₀,s₀)).comp hlim
  have hz1 : ‖z₀‖ = 1 := tendsto_nhds_unique hzl.norm (tendsto_const_nhds.congr fun j => (hz' _).symm)
  have hsum0 : ‖w₀‖+‖s₀‖ = 1 := tendsto_nhds_unique (hwl.norm.add hsl.norm)
    (tendsto_const_nhds.congr fun j => (hsum _).symm)
  have hDl (a : ℕ → PL.𝔼 r) (a₀ : PL.𝔼 r) (hal : Tendsto (fun i => a (φ (ψ i))) atTop (𝓝 a₀)) :
      Tendsto (fun i => D (φ (ψ i)) (a (φ (ψ i)))) atTop (𝓝 (D₀ a₀)) := by
    have h1 := C.tendsto hσ (A.face σ hσ) hx ha (fun i => k (φ (ψ i))) (hk.comp hχ)
      (fun i => p (φ (ψ i))) (fun i => hp _) (hpl.comp hχ) (fun i => hr _) I
      (fun i hi => ⟨(hL₀.act i hi).1,(hL₀.act i hi).2.2.1⟩)
      (fun i => Λ (φ (ψ i)) (a (φ (ψ i)))) (Λ₀ a₀) (by rw [hΛ₀]; exact hL₀.chart_mem a₀)
      (ExteriorSequence.tendsto_apply (hΛl.comp hχ) hal)
    rw [hΛ₀] at h1
    exact h1
  have hW'l : Tendsto (fun i => (q (φ (ψ i)))⁻¹ • W (ψ i)) atTop (𝓝 w₀) := by
    have h1 : Tendsto (fun i => w' (φ (ψ i))-(q (φ (ψ i)))⁻¹ • W (ψ i)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun i => ?_)
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ')
      have hq' := hq (φ (ψ i))
      simp only [w']
      rw [← smul_sub,norm_smul,norm_inv,Real.norm_of_nonneg hq'.le,inv_mul_le_iff₀ hq']
      refine (hW1 (ψ i)).trans ((mul_le_mul_of_nonneg_left (hdq (ψ i)) (by positivity)).trans (le_of_eq ?_))
      simp only [Function.comp_apply]
      field_simp
      norm_num
    have h2 := hwl.sub h1
    rw [sub_zero] at h2
    exact h2.congr fun i => sub_sub_cancel _ _
  -- contact components
  obtain ⟨Φ,hΦ⟩ := X.exists_lin_transition σ θ
  obtain ⟨C₁,hC₁,hcomp⟩ := X.comp_fan_bound σ θ Φ hΦ
  have hΦ₀ := hL₀.transition hx hx' Φ hΦ
  have hΦL (j) (a) : Φ (X.lin σ (L j a)) = X.lin θ (L j a) := by
    have h3 : L j a ∈ LinearMap.range (L j) := ⟨a,rfl⟩
    rw [hLr] at h3
    exact LinearMap.eqOn_span (f := Φ.toLinearMap ∘ₗ (X.lin σ).toLinearMap)
      (g := (X.lin θ).toLinearMap) (by
        rintro v ⟨i,hi,rfl⟩
        exact hΦ _ _ (hL₀.act i hi).1 (hL₀.act i hi).2.1 (hp j) (hp' j)) h3
  let κ (j : ℕ) := ‖(Λ j).toContinuousLinearMap-Λ₀.toContinuousLinearMap‖
  have hκ : Tendsto κ atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hΛl
  let b (j : ℕ) : PL.𝔼 r := X.comp σ L₀ (u j)-X.comp θ L₀ (v j)
  have hb (j) : ‖b j‖ ≤ C₁*κ j*‖u j-v j‖ := by
    have h1 := hcomp (p j) (hp j) (hp' j) (u j) (hu j) (v j) (hv j) r (L j-L₀) (κ j) (norm_nonneg _)
      (fun a => by
        rw [LinearMap.sub_apply,map_sub,map_sub,map_sub,hΦL,hΦ₀])
      (fun a => by
        rw [LinearMap.sub_apply,map_sub,← hΛ,← hΛ₀]
        exact ((Λ j).toContinuousLinearMap-Λ₀.toContinuousLinearMap).le_opNorm a)
    have h2 (ω : X.K.faces) (g : PL.𝔼 X.m) (ho : ∀ a, ⟪X.lin ω (L j a),X.lin ω g⟫ = 0) :
        X.comp ω (L j-L₀) g = -X.comp ω L₀ g := by
      refine ext_of_inner_left fun a => ?_
      rw [← X.comp_inner,inner_neg_right,← X.comp_inner,LinearMap.sub_apply,map_sub,inner_sub_left,
        ho,zero_sub]
    rw [h2 σ (u j) (hou j),h2 θ (v j) (hov j),← neg_sub_neg,neg_neg,neg_neg,norm_sub_rev] at h1
    exact h1
  have hbl : Tendsto (fun i => (q (φ (ψ i)))⁻¹ • b (φ (ψ i))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i => C₁*κ (φ (ψ i))*(2/c)) atTop (𝓝 0) := by
      have := ((hκ.comp hχ).const_mul C₁).mul_const (2/c)
      simpa using this
    refine squeeze_zero_norm (fun i => ?_) h1
    have hq' := hq (φ (ψ i))
    rw [norm_smul,norm_inv,Real.norm_of_nonneg hq'.le,inv_mul_le_iff₀ hq']
    have h2 : 0 ≤ C₁*κ (φ (ψ i)) := mul_nonneg hC₁.le (norm_nonneg _)
    calc _ ≤ _ := hb _
      _ ≤ C₁*κ (φ (ψ i))*(2/c*q (φ (ψ i))) := mul_le_mul_of_nonneg_left (hdq _) h2
      _ = _ := by ring
  -- the limiting inequalities
  have hA (ζ t : PL.𝔼 r) : |⟪D₀ ζ,w₀⟫| ≤ Real.sqrt (‖ζ‖^2-‖D₀ ζ‖^2)*(η'*‖w₀-D₀ t‖) := by
    have h1 (i) : |⟪D₀ ζ,(q (φ (ψ i)))⁻¹ • W (ψ i)-D₀ ((q (φ (ψ i)))⁻¹ • b (φ (ψ i)))⟫| ≤
        Real.sqrt (‖ζ‖^2-‖D₀ ζ‖^2)*(η'*‖(q (φ (ψ i)))⁻¹ • W (ψ i)-D₀ t‖) := by
      have hq' := hq (φ (ψ i))
      have h2 := hW3 (ψ i) I r L₀ hL₀ ζ (q (φ (ψ i)) • t)
      have h4 : (q (φ (ψ i)))⁻¹ • W (ψ i)-D₀ t = (q (φ (ψ i)))⁻¹ • (W (ψ i)-D₀ (q (φ (ψ i)) • t)) := by
        rw [map_smul,smul_sub,smul_smul,inv_mul_cancel₀ hq'.ne',one_smul]
      rw [map_smul,← smul_sub,h4,inner_smul_right,abs_mul,norm_smul,norm_inv,
        Real.norm_of_nonneg hq'.le,abs_of_pos (inv_pos.mpr hq')]
      calc _ ≤ (q (φ (ψ i)))⁻¹*(Real.sqrt (‖ζ‖^2-‖D₀ ζ‖^2)*(η'*‖W (ψ i)-D₀ (q (φ (ψ i)) • t)‖)) :=
            mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hq').le
        _ = _ := by ring
    have h2 := le_of_tendsto_of_tendsto
      (Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := D₀ ζ))
        (hW'l.sub ((hD₀.tendsto 0).comp hbl))).abs
      (((hW'l.sub_const (D₀ t)).norm.const_mul η').const_mul _) (Eventually.of_forall h1)
    rwa [map_zero,sub_zero] at h2
  have hB : Real.sqrt (1-‖D₀ z₀‖^2)*(η*‖w₀-D₀ s₀‖) ≤ |⟪D₀ z₀,w₀⟫| :=
    le_of_tendsto_of_tendsto
      ((Real.continuous_sqrt.tendsto _).comp
        (tendsto_const_nhds.sub ((hDl z' z₀ hzl).norm.pow 2)) |>.mul
          ((hwl.sub (hDl s' s₀ hsl)).norm.const_mul η))
      (Filter.Tendsto.inner (𝕜 := ℝ) (hDl z' z₀ hzl) hwl).abs
      (Eventually.of_forall fun i => hbad' (φ (ψ i)))
  have hdef := fun a => hL₀.defect hσ hθ hx hx' ha a
  have hsq : 0 < Real.sqrt (1-‖D₀ z₀‖^2) := Real.sqrt_pos.mpr (by
    have h1 : ‖D₀ z₀‖ < ‖z₀‖ := (hdef z₀).2 (by rintro rfl; simp at hz1)
    rw [hz1] at h1
    nlinarith [norm_nonneg (D₀ z₀)])
  have h1 := hA z₀ s₀
  rw [hz1,one_pow] at h1
  have h2 := le_of_mul_le_mul_left (hB.trans h1) hsq
  have h3 : ‖w₀-D₀ s₀‖ = 0 := by
    have := norm_nonneg (w₀-D₀ s₀)
    nlinarith
  have h4 := hA s₀ s₀
  rw [h3,mul_zero,mul_zero,sub_eq_zero.mp (norm_eq_zero.mp h3)] at h4
  have h5 : D₀ s₀ = 0 := inner_self_eq_zero.mp (abs_nonpos_iff.mp h4)
  have h6 : w₀ = 0 := (sub_eq_zero.mp (norm_eq_zero.mp h3)).trans h5
  have h7 : ‖s₀‖^2-‖D₀ s₀‖^2 ≤ st.η₀^2*‖s₀‖^2 := (hdef s₀).1
  rw [h5,norm_zero] at h7
  rw [h6,norm_zero,zero_add] at hsum0
  rw [hsum0] at h7
  have := st.η₀_pos
  nlinarith

set_option maxHeartbeats 1000000 in
/-- Condition (28) for late members. -/
theorem MultiSeq.fan_bound_late {axis : Option (Finset (PL.𝔼 X.m))}
    {V : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N}
    {G : X.K.faces → Set (PL.𝔼 n)} (A : st.MultiSeq V G) {η' : ℝ} (hη' : 0 ≤ η')
    (hM : st.SecantModel V η') (C : st.ContactLim axis V) (hη₀ : st.η₀ < 1)
    (hs : ∀ ω : X.K.faces, ω.val ∉ st.S → ∀ m,
      ContDiffOn ℝ 2 (V m ω) (regularExterior X axis ω (st.extDom ω)))
    {η : ℝ} (hη : η' < η) (σ θ : X.K.faces) (hσ : σ.val ∉ st.S) (hθ : θ.val ∉ st.S) :
    ∀ᶠ m in atTop, ∀ x : PL.𝔼 X.m, x ∈ simplex σ.val → x ∈ simplex θ.val →
      X.chart σ x ∈ st.adm σ (V m σ) → X.chart θ x ∈ st.adm θ (V m θ) →
      X.chart σ x ∈ regularExterior X axis σ (st.extDom σ) →
      X.chart θ x ∈ regularExterior X axis θ (st.extDom θ) →
      ∀ (I : Finset (Fin st.numMarks)), I.Nonempty →
      (∀ i ∈ I, (st.marks i).p ∈ simplex σ.val ∧ (st.marks i).p ∈ simplex θ.val ∧
        contactDefect X σ (V m σ) (st.marks i) (X.chart σ x) = 0 ∧
        contactDefect X θ (V m θ) (st.marks i) (X.chart θ x) = 0) →
      ∀ (r : ℕ) (L : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m),
        LinearMap.range L = Submodule.span ℝ {v | ∃ i ∈ I, v = (st.marks i).p-x} →
        (∀ z, ‖X.lin σ (L z)‖ = ‖z‖) → (∀ z, ‖X.lin θ (L z)‖ = ‖z‖) →
        ∀ u ∈ tangentSector σ.val x, ∀ v ∈ tangentSector θ.val x,
        (∀ z, ⟪X.lin σ (L z),X.lin σ u⟫ = 0) → (∀ z, ⟪X.lin θ (L z),X.lin θ v⟫ = 0) →
        ∀ z s, |⟪fderiv ℝ (V m σ) (X.chart σ x) (X.lin σ (L z)),
            fderiv ℝ (V m σ) (X.chart σ x) (X.lin σ u)-
              fderiv ℝ (V m θ) (X.chart θ x) (X.lin θ v)⟫| ≤
          Real.sqrt (‖z‖^2-‖fderiv ℝ (V m σ) (X.chart σ x) (X.lin σ (L z))‖^2)*
            (η*‖fderiv ℝ (V m σ) (X.chart σ x) (X.lin σ u)-
              fderiv ℝ (V m θ) (X.chart θ x) (X.lin θ v)-
                fderiv ℝ (V m σ) (X.chart σ x) (X.lin σ (L s))‖) := by
  classical
  have hmain (I : Finset (Fin st.numMarks)) (r : Fin (n+1)) : ∀ᶠ m in atTop,
      ∀ x : PL.𝔼 X.m, x ∈ simplex σ.val → x ∈ simplex θ.val →
      X.chart σ x ∈ st.adm σ (V m σ) → X.chart θ x ∈ st.adm θ (V m θ) →
      X.chart σ x ∈ regularExterior X axis σ (st.extDom σ) →
      X.chart θ x ∈ regularExterior X axis θ (st.extDom θ) →
      (∀ i ∈ I, (st.marks i).p ∈ simplex σ.val ∧ (st.marks i).p ∈ simplex θ.val ∧
        contactDefect X σ (V m σ) (st.marks i) (X.chart σ x) = 0 ∧
        contactDefect X θ (V m θ) (st.marks i) (X.chart θ x) = 0) →
      ∀ (L : PL.𝔼 r →ₗ[ℝ] PL.𝔼 X.m),
        LinearMap.range L = Submodule.span ℝ {v | ∃ i ∈ I, v = (st.marks i).p-x} →
        (∀ z, ‖X.lin σ (L z)‖ = ‖z‖) → (∀ z, ‖X.lin θ (L z)‖ = ‖z‖) →
        ∀ u ∈ tangentSector σ.val x, ∀ v ∈ tangentSector θ.val x,
        (∀ z, ⟪X.lin σ (L z),X.lin σ u⟫ = 0) → (∀ z, ⟪X.lin θ (L z),X.lin θ v⟫ = 0) →
        ∀ z s, |⟪fderiv ℝ (V m σ) (X.chart σ x) (X.lin σ (L z)),
            fderiv ℝ (V m σ) (X.chart σ x) (X.lin σ u)-
              fderiv ℝ (V m θ) (X.chart θ x) (X.lin θ v)⟫| ≤
          Real.sqrt (‖z‖^2-‖fderiv ℝ (V m σ) (X.chart σ x) (X.lin σ (L z))‖^2)*
            (η*‖fderiv ℝ (V m σ) (X.chart σ x) (X.lin σ u)-
              fderiv ℝ (V m θ) (X.chart θ x) (X.lin θ v)-
                fderiv ℝ (V m σ) (X.chart σ x) (X.lin σ (L s))‖) := by
    by_contra hn
    obtain ⟨k,hk,h⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
    push_neg at h
    choose x hx hx' ha ha' hr hr' hact L hL h1 h2 u hu v hv hou hov z s hbad using h
    let Λ (j : ℕ) : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n := ⟨(X.lin σ).toLinearMap ∘ₗ L j,h1 j⟩
    have hΛr (j) : LinearMap.range (Λ j).toLinearMap = Submodule.span ℝ
        {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart σ (st.marks i).p-X.chart σ (x j)} := by
      change LinearMap.range ((X.lin σ).toLinearMap ∘ₗ L j) = _
      rw [LinearMap.range_comp,hL,Submodule.map_span]
      congr 1
      ext w
      constructor
      · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
        exact ⟨i,hi,X.lin_sub σ _ _⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨_,⟨i,hi,rfl⟩,X.lin_sub σ _ _⟩
    obtain ⟨φ,hφ,y₀,hy₀,Λ₀,hylim,_,hΛl,hI₀,hΛ₀r⟩ := (A.face σ hσ).frame_limit hσ k hk.tendsto_atTop
      I (fun j => X.chart σ (x j)) ha (fun j i hi => ⟨(hact j i hi).1,(hact j i hi).2.2.1⟩) r Λ hΛr
    have hy₀' := hy₀
    rw [st.extAdm_eq σ hσ] at hy₀'
    obtain ⟨x₀,hx₀,rfl⟩ := hy₀'.2.1
    have hxl := X.tendsto_of_chart σ (x ∘ φ) x₀ (fun j => hx _) hx₀ hylim
    have hx₀' : x₀ ∈ simplex θ.val := (face_isClosed θ).mem_of_tendsto hxl
      (Eventually.of_forall fun j => hx' _)
    obtain ⟨L₀,hL₀,hL₀r⟩ := X.exists_ambient_frame σ x₀ hx₀ (I : Set (Fin st.numMarks))
      (fun i => (st.marks i).p) (fun i hi => (hI₀ i hi).1) r Λ₀ hΛ₀r
    obtain ⟨Φ,hΦ⟩ := X.exists_lin_transition σ θ
    obtain ⟨ρ,h3,h4,h5⟩ := X.exists_inter_face σ θ x₀ hx₀ hx₀'
    have hiso (a) : ‖X.lin σ (L₀ a)‖ = ‖a‖ := by rw [hL₀,Λ₀.norm_map]
    have hF : st.Frame σ θ x₀ I L₀ := by
      refine ⟨fun i hi => ⟨(hI₀ i hi).1,(hact 0 i hi).2.1,(hI₀ i hi).2,
        (st.contact_transfer hσ hθ hx₀ hx₀' hy₀ ρ (h5 x₀ hx₀ hx₀') h3 h4 i (hI₀ i hi).1
          (hI₀ i hi).2).2⟩,hL₀r,hiso,fun a => ?_⟩
      have h6 : L₀ a ∈ LinearMap.range L₀ := ⟨a,rfl⟩
      rw [hL₀r] at h6
      have h7 : Φ (X.lin σ (L₀ a)) = X.lin θ (L₀ a) := LinearMap.eqOn_span
        (f := Φ.toLinearMap ∘ₗ (X.lin σ).toLinearMap) (g := (X.lin θ).toLinearMap) (by
          rintro v ⟨i,hi,rfl⟩
          exact hΦ _ _ (hI₀ i hi).1 (hact 0 i hi).2.1 hx₀ hx₀') h6
      rw [← h7,Φ.norm_map,hiso]
    exact A.fan_core hη' hM C hη₀ hs hη hσ hθ hx₀ hx₀' hy₀ (fun j => k (φ j))
      (hk.tendsto_atTop.comp hφ.tendsto_atTop) (fun j => x (φ j)) (fun j => hx _) (fun j => hx' _)
      hxl (fun j => hr _) (fun j => hr' _) I r (fun j => L (φ j)) (fun j => Λ (φ j))
      (fun _ _ => rfl) (fun j => hL _) L₀ hF Λ₀ (fun a => (hL₀ a).symm) hΛl (fun j => u (φ j))
      (fun j => v (φ j)) (fun j => hu _) (fun j => hv _) (fun j => hou _) (fun j => hov _)
      (fun j => z (φ j)) (fun j => s (φ j)) _ (fun _ => rfl) (fun j => hbad (φ j))
  filter_upwards [eventually_all.mpr fun I => eventually_all.mpr fun r => hmain I r] with m hm
  intro x hx hx' ha ha' hr hr' I _ hact r L hL h1
  have hr₁ : r < n+1 := by
    have := LinearMap.finrank_le_finrank_of_injective
      (f := ((⟨(X.lin σ).toLinearMap ∘ₗ L,h1⟩ : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n)).toLinearMap)
      (⟨(X.lin σ).toLinearMap ∘ₗ L,h1⟩ : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n).injective
    simp only [finrank_euclideanSpace_fin] at this
    omega
  exact hm I ⟨r,hr₁⟩ x hx hx' ha ha' hr hr' hact L hL h1

set_option maxHeartbeats 1000000 in
/-- Condition (27) for late members. -/
theorem MultiSeq.contact_late {axis : Option (Finset (PL.𝔼 X.m))}
    {V : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N}
    {G : X.K.faces → Set (PL.𝔼 n)} (A : st.MultiSeq V G) (C : st.ContactLim axis V)
    {η : ℝ} (hη : st.η₀ < η) (σ : X.K.faces) (hσ : σ.val ∉ st.S) :
    ∀ᶠ m in atTop, ∀ y ∈ st.adm σ (V m σ), y ∈ regularExterior X axis σ (st.extDom σ) →
      ∀ I : Finset (Fin st.numMarks), I.Nonempty →
      (∀ i ∈ I, (st.marks i).p ∈ simplex σ.val ∧ contactDefect X σ (V m σ) (st.marks i) y = 0) →
      ∀ (r : ℕ) (L : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n) (W : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 N),
        LinearMap.range L.toLinearMap = Submodule.span ℝ
          {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart σ (st.marks i).p-y} →
        (∀ i ∈ I, ∀ u : PL.𝔼 r, L u = X.chart σ (st.marks i).p-y → W u = (st.marks i).q-V m σ y) →
        DiffContactCond η (fderiv ℝ (V m σ) y) L W := by
  classical
  have hη0 := st.η₀_pos
  have hmain (I : Finset (Fin st.numMarks)) (r : Fin (n+1)) : ∀ᶠ m in atTop,
      ∀ y ∈ st.adm σ (V m σ), y ∈ regularExterior X axis σ (st.extDom σ) → I.Nonempty →
      (∀ i ∈ I, (st.marks i).p ∈ simplex σ.val ∧ contactDefect X σ (V m σ) (st.marks i) y = 0) →
      ∀ (L : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n) (W : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 N),
        LinearMap.range L.toLinearMap = Submodule.span ℝ
          {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart σ (st.marks i).p-y} →
        (∀ i ∈ I, ∀ u : PL.𝔼 r, L u = X.chart σ (st.marks i).p-y →
          W u = (st.marks i).q-V m σ y) →
        DiffContactCond η (fderiv ℝ (V m σ) y) L W := by
    by_contra hn
    obtain ⟨k,hk,h⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
    push_neg at h
    choose y hy hreg hI hact L W hL hW' hbad using h
    obtain ⟨φ₁,hφ₁,y₀,hy₀,L₀,hylim,hVlim,hLlim,hI₀,hL₀⟩ :=
      (A.face σ hσ).frame_limit hσ k hk.tendsto_atTop I y hy hact r L hL
    obtain ⟨φ₂,hφ₂,W₀,hWlim⟩ := isometry_subseq fun j => W (φ₁ j)
    have hφ₂' := hφ₂.tendsto_atTop
    let χ (j : ℕ) := φ₁ (φ₂ j)
    have hy3 : Tendsto (fun j => y (χ j)) atTop (𝓝 y₀) := hylim.comp hφ₂'
    have hV3 : Tendsto (fun j => V (k (χ j)) σ (y (χ j))) atTop (𝓝 (st.extMap σ y₀)) :=
      hVlim.comp hφ₂'
    have hL3 : Tendsto (fun j => (L (χ j)).toContinuousLinearMap) atTop
        (𝓝 L₀.toContinuousLinearMap) := hLlim.comp hφ₂'
    have hW3 : Tendsto (fun j => (W (χ j)).toContinuousLinearMap) atTop
        (𝓝 W₀.toContinuousLinearMap) := hWlim
    let D₀ := fderiv ℝ (st.extMap σ) y₀
    have hold := st.old_contact σ hσ y₀ (by have := hy₀; rwa [st.extAdm_eq σ hσ] at this) I (hI 0) hI₀
      r L₀ W₀ hL₀ (by
        intro i hi u hu
        have hmem (j) : ∃ z, L (χ j) z = X.chart σ (st.marks i).p-y (χ j) := by
          have : X.chart σ (st.marks i).p-y (χ j) ∈ LinearMap.range (L (χ j)).toLinearMap := by
            rw [hL]; exact Submodule.subset_span ⟨i,hi,rfl⟩
          exact this
        choose z hz using hmem
        have hzu : Tendsto z atTop (𝓝 u) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          have h1 : Tendsto (fun j => ‖(X.chart σ (st.marks i).p-y (χ j))-
              (L (χ j)).toContinuousLinearMap u‖) atTop
              (𝓝 ‖(X.chart σ (st.marks i).p-y₀)-L₀.toContinuousLinearMap u‖) :=
            ((tendsto_const_nhds.sub hy3).sub
              (ExteriorSequence.tendsto_apply hL3 tendsto_const_nhds)).norm
          have h2 : ‖(X.chart σ (st.marks i).p-y₀)-L₀.toContinuousLinearMap u‖ = 0 := by
            change ‖_-L₀ u‖ = 0
            rw [hu,sub_self,norm_zero]
          rw [h2] at h1
          refine h1.congr fun j => ?_
          rw [← hz j]
          change ‖L (χ j) (z j)-L (χ j) u‖ = _
          rw [← map_sub,(L (χ j)).norm_map]
        have h1 := ExteriorSequence.tendsto_apply hW3 hzu
        exact tendsto_nhds_unique h1 ((tendsto_const_nhds.sub hV3).congr fun j =>
          (hW' (χ j) i hi (z j) (hz j)).symm))
    -- a unit vector violating one of the two inequalities
    have hviol (j) : ∃ u : PL.𝔼 r, ‖u‖ = 1 ∧
        (η^2 ≤ 1-‖fderiv ℝ (V (k j) σ) (y j) (L j u)‖^2 ∨
          η^2*(1-‖fderiv ℝ (V (k j) σ) (y j) (L j u)‖^2) ≤
            ‖W j u-fderiv ℝ (V (k j) σ) (y j) (L j u)‖^2) := by
      by_contra hno
      push_neg at hno
      have hscale (u : PL.𝔼 r) (hu : u ≠ 0) : ∃ v : PL.𝔼 r, ‖v‖ = 1 ∧ u = ‖u‖ • v :=
        ⟨‖u‖⁻¹ • u,norm_smul_inv_norm hu,by
          rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu),one_smul]⟩
      apply hbad j
      refine ⟨fun u => ?_,fun u hu => ?_,fun u => ?_⟩
      · by_cases hu : u = 0
        · simp [hu]
        obtain ⟨v,hv,he⟩ := hscale u hu
        have h1 := (hno v hv).1.le
        have h2 : ‖fderiv ℝ (V (k j) σ) (y j) (L j u)‖ =
            ‖u‖*‖fderiv ℝ (V (k j) σ) (y j) (L j v)‖ := by
          conv_lhs => rw [he]
          rw [map_smul,map_smul,norm_smul,norm_norm]
        rw [h2,mul_pow]
        nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖u‖)]
      · obtain ⟨c,hc0,hc1,hc⟩ := (A.face σ hσ).deriv_lt hσ (k j) (y j) (hy j).1
        refine (hc _).trans_lt ?_
        rw [(L j).norm_map]
        exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hu) hc1
      · by_cases hu : u = 0
        · simp [hu]
        obtain ⟨v,hv,he⟩ := hscale u hu
        have h1 := (hno v hv).2.le
        have h2 : ‖fderiv ℝ (V (k j) σ) (y j) (L j u)‖ =
            ‖u‖*‖fderiv ℝ (V (k j) σ) (y j) (L j v)‖ := by
          conv_lhs => rw [he]
          rw [map_smul,map_smul,norm_smul,norm_norm]
        have h3 : ‖W j u-fderiv ℝ (V (k j) σ) (y j) (L j u)‖ =
            ‖u‖*‖W j v-fderiv ℝ (V (k j) σ) (y j) (L j v)‖ := by
          conv_lhs => rw [he]
          rw [map_smul,map_smul,map_smul,← smul_sub,norm_smul,norm_norm]
        rw [h2,h3,mul_pow,mul_pow]
        nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖u‖)]
    choose u hu hor using hviol
    obtain ⟨u₀,hu₀,ψ,hψ,hulim⟩ := (isCompact_sphere (0 : PL.𝔼 r) 1).tendsto_subseq
      (x := fun j => u (χ j)) (fun j => by rw [mem_sphere_zero_iff_norm]; exact hu _)
    have hψ' := hψ.tendsto_atTop
    have hu₀' : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀
    have hM : Tendsto (fun j => fderiv ℝ (V (k (χ (ψ j))) σ) (y (χ (ψ j))) (L (χ (ψ j)) (u (χ (ψ j)))))
        atTop (𝓝 (D₀ (L₀ u₀))) := by
      have hp (j) : ∃ x ∈ simplex σ.val, X.chart σ x = y j := (hy j).2.1
      choose p hp hpy using hp
      have hy₀' := hy₀
      rw [st.extAdm_eq σ hσ] at hy₀'
      obtain ⟨x₀,hx₀,hxy₀⟩ := hy₀'.2.1
      have hpl : Tendsto (fun j => p (χ (ψ j))) atTop (𝓝 x₀) :=
        X.tendsto_of_chart σ _ x₀ (fun j => hp _) hx₀ (by
          rw [hxy₀]; exact (hy3.comp hψ').congr fun j => (hpy _).symm)
      have h1 := C.tendsto hσ (A.face σ hσ) hx₀ (by rw [hxy₀]; exact hy₀) (fun j => k (χ (ψ j)))
        (hk.tendsto_atTop.comp (hφ₁.tendsto_atTop.comp (hφ₂'.comp hψ'))) (fun j => p (χ (ψ j)))
        (fun j => hp _) hpl (fun j => by rw [hpy]; exact hreg _) I (by rw [hxy₀]; exact hI₀)
        (fun j => L (χ (ψ j)) (u (χ (ψ j)))) (L₀ u₀) (by
          rw [hxy₀,← hL₀]; exact ⟨u₀,rfl⟩)
        (ExteriorSequence.tendsto_apply (hL3.comp hψ') hulim)
      rw [hxy₀] at h1
      simpa only [hpy] using h1
    have hWu : Tendsto (fun j => W (χ (ψ j)) (u (χ (ψ j)))) atTop (𝓝 (W₀ u₀)) :=
      ExteriorSequence.tendsto_apply (hW3.comp hψ') hulim
    have hu0ne : u₀ ≠ 0 := by rintro rfl; simp at hu₀'
    have hd0 := hold.defect_pos u₀ hu0ne
    have h1 := hold.defect_bound u₀
    have h2 := hold.slope_bound u₀
    rw [hu₀'] at hd0 h1 h2
    have hdpos : 0 < 1-‖D₀ (L₀ u₀)‖^2 := by nlinarith [norm_nonneg (D₀ (L₀ u₀))]
    have hηsq : st.η₀^2 < η^2 := pow_lt_pow_left₀ hη hη0.le two_ne_zero
    have hfr := (Eventually.of_forall fun j => hor (χ (ψ j))).frequently (f := atTop)
    rw [frequently_or_distrib] at hfr
    rcases hfr with hfr | hfr
    · have := le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds
        (tendsto_const_nhds.sub (hM.norm.pow 2)) hfr
      have h1' : 1^2-‖D₀ (L₀ u₀)‖^2 ≤ st.η₀^2*1^2 := h1
      linarith
    · have := le_of_tendsto_of_tendsto_of_frequently
        ((tendsto_const_nhds.sub (hM.norm.pow 2)).const_mul (η^2)) ((hWu.sub hM).norm.pow 2) hfr
      have h2' : ‖W₀ u₀-D₀ (L₀ u₀)‖^2 ≤ st.η₀^2*(1^2-‖D₀ (L₀ u₀)‖^2) := h2
      nlinarith
  filter_upwards [eventually_all.mpr fun I => eventually_all.mpr fun r => hmain I r] with m hm
  intro y hy hreg I hI hact r L W hL hW'
  have hr : r < n+1 := by
    have := LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) L.injective
    simp only [finrank_euclideanSpace_fin] at this
    omega
  exact hm I ⟨r,hr⟩ y hy hreg hI hact L W hL hW'

/-- All differential conditions for late members. -/
theorem MultiSeq.diffOK_late {axis : Option (Finset (PL.𝔼 X.m))}
    {V : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N}
    {G : X.K.faces → Set (PL.𝔼 n)} (A : st.MultiSeq V G) {η' : ℝ} (hη' : 0 ≤ η')
    (hM : st.SecantModel V η') (C : st.ContactLim axis V) (hη₀ : st.η₀ < 1)
    (hs : ∀ ω : X.K.faces, ω.val ∉ st.S → ∀ m,
      ContDiffOn ℝ 2 (V m ω) (regularExterior X axis ω (st.extDom ω)))
    (hi : ∀ ω : X.K.faces, ω.val ∉ st.S → ∀ m, ∀ y ∈ immExterior X axis ω (st.extDom ω),
      Function.Injective (fderiv ℝ (V m ω) y))
    {η : ℝ} (hη : η' < η) (hη₁ : st.η₀ < η) : ∀ᶠ m in atTop, st.DiffOK axis (V m) η := by
  haveI : Finite X.K.faces := X.finite.to_subtype
  have h1 : ∀ᶠ m in atTop, ∀ σ : X.K.faces, σ.val ∉ st.S → _ := eventually_all.mpr fun σ =>
    if h : σ.val ∉ st.S then (A.contact_late C hη₁ σ h).mono fun m hm _ => hm
    else Eventually.of_forall fun _ h' => (h h').elim
  have h2 : ∀ᶠ m in atTop, ∀ σ θ : X.K.faces, σ.val ∉ st.S → θ.val ∉ st.S → _ :=
    eventually_all.mpr fun σ => eventually_all.mpr fun θ =>
      if h : σ.val ∉ st.S ∧ θ.val ∉ st.S then
        (A.fan_inj_late (axis := axis) hη' hM hs σ θ h.1 h.2).mono fun m hm _ _ => hm
      else Eventually.of_forall fun _ h' h'' => (h ⟨h',h''⟩).elim
  have h3 : ∀ᶠ m in atTop, ∀ σ θ : X.K.faces, σ.val ∉ st.S → θ.val ∉ st.S → _ :=
    eventually_all.mpr fun σ => eventually_all.mpr fun θ =>
      if h : σ.val ∉ st.S ∧ θ.val ∉ st.S then
        (A.fan_bound_late hη' hM C hη₀ hs hη σ θ h.1 h.2).mono fun m hm _ _ => hm
      else Eventually.of_forall fun _ h' h'' => (h ⟨h',h''⟩).elim
  filter_upwards [h1,h2,h3] with m a1 a2 a3
  exact ⟨fun σ hσ => hs σ hσ m,fun σ hσ => hi σ hσ m,a1,a2,a3⟩

/-- Sequences with a secant model and converging contact derivatives give new
states. -/
theorem MultiSeq.replace {V : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N}
    {G : X.K.faces → Set (PL.𝔼 n)} (A : st.MultiSeq V G) (hn : 0 < n) (hle : n ≤ N)
    {η' : ℝ} (hη' : 0 ≤ η') (hM : st.SecantModel V η') (hη'₁ : η' ≤ 1/4) (hη₀ : st.η₀ ≤ 1/4)
    (axis : Option (Finset (PL.𝔼 X.m))) (C : st.ContactLim axis V)
    (hs : ∀ ω : X.K.faces, ω.val ∉ st.S → ∀ m,
      ContDiffOn ℝ 2 (V m ω) (regularExterior X axis ω (st.extDom ω)))
    (hi : ∀ ω : X.K.faces, ω.val ∉ st.S → ∀ m, ∀ y ∈ immExterior X axis ω (st.extDom ω),
      Function.Injective (fderiv ℝ (V m ω) y))
    {η : ℝ} (hη : η' < η) (hη₁ : st.η₀ < η) (tol : ℝ) (htol : 0 < tol) :
    ∀ᶠ m in atTop, ∃ st' : SkeletonState X N axis, st.MultiReplaced st' (V m) η tol :=
  A.commit hn hle hM hη'₁ hη₀ axis η (hη'.trans_lt hη)
    (A.diffOK_late hη' hM C (by linarith) hs hi hη hη₁) tol htol

end SkeletonState
end PL
