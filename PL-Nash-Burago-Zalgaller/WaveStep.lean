module

public import ContactPersistence
public import WaveTools
public import WaveAnalysis
public import WaveFields

@[expose] public section

/-! One harmonic wave (36) applied to the exterior map of a face. -/

noncomputable section
open Set Filter Topology Metric Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {n N : ℕ} {X : Polyhedron n}

set_option maxHeartbeats 1000000 in
/-- One wave with phase `ψ` and amplitude `a`. -/
theorem SkeletonState.wave_sequence (st : SkeletonState X N) (σ : X.K.faces)
    (hσ : σ.val ∉ st.S) (hcodim : n < N) (ψ a : PL.𝔼 n → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (ha : Continuous a) (K : Set (PL.𝔼 n)) (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKn : K.Nonempty) (hKD : K ⊆ st.extDom σ) (haK : tsupport a ⊆ interior K)
    (havoid : ∀ x ∈ simplex σ.val, X.chart σ x ∈ K → ∀ ω ∈ st.S, x ∉ simplex ω)
    (hcon : ∀ y ∈ st.extAdm σ, a y ≠ 0 → ∀ z ∈ st.contactSpan σ y, fderiv ℝ ψ y z = 0)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1/2)
    (hδ : ∀ y ∈ K, ∀ v, |a y*fderiv ℝ ψ y v| ≤ δ*‖fderiv ℝ (st.extMap σ) y v‖)
    (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hc : ∀ y ∈ K, ∀ v, ‖fderiv ℝ (st.extMap σ) y v‖^2+(a y*fderiv ℝ ψ y v)^2+
      δ^4*‖fderiv ℝ (st.extMap σ) y v‖^2 ≤ c*‖v‖^2)
    (e : ℝ) (he : 0 < e) :
    ∃ V : ℕ → PL.𝔼 n → PL.𝔼 N, st.ExteriorSequence σ V (tsupport a) ∧ st.WaveLimit σ V ∧
      ∀ m, ∀ y ∈ st.extDom σ, ∀ v,
        ‖fderiv ℝ (st.extMap σ) y v‖^2+(a y*fderiv ℝ ψ y v)^2-e*‖v‖^2 ≤ ‖fderiv ℝ (V m) y v‖^2 ∧
        ‖fderiv ℝ (V m) y v‖^2 ≤
          ‖fderiv ℝ (st.extMap σ) y v‖^2+(a y*fderiv ℝ ψ y v)^2+(δ^4+e)*‖v‖^2 := by
  classical
  let A : PL.𝔼 n → PL.𝔼 n →L[ℝ] PL.𝔼 N := fun y => fderiv ℝ (st.extMap σ) y
  let α : PL.𝔼 n → PL.𝔼 n →L[ℝ] ℝ := fun y => fderiv ℝ ψ y
  have hOo := st.extDom_open σ hσ
  have hsm : ContDiffOn ℝ 2 (st.extMap σ) (st.extDom σ) := st.extMap_smooth σ hσ
  have hAD : ContinuousOn A (st.extDom σ) := hsm.continuousOn_fderiv_of_isOpen hOo (by norm_num)
  have hA : ContinuousOn A K := hAD.mono hKD
  have hAi (y) (hy : y ∈ st.extDom σ) : Function.Injective (A y) := st.extMap_imm σ hσ y hy
  have hα : Continuous α := hψ.continuous_fderiv (by norm_num)
  have hdiff (y) (hy : y ∈ st.extDom σ) : DifferentiableAt ℝ (st.extMap σ) y :=
    (hsm.differentiableOn (by norm_num)).differentiableAt (hOo.mem_nhds hy)
  -- directions of the wave
  let g : PL.𝔼 n → PL.𝔼 N := fun y => phaseVec (A y) (α y)
  have hg : ContinuousOn g K :=
    continuousOn_phaseVec A hA (fun y hy => hAi y (hKD hy)) α hα.continuousOn
  obtain ⟨y₁,hy₁⟩ := hKn
  obtain ⟨e₀,he₀,he₀'⟩ := exists_unit_normal (by simpa using hcodim) K hK y₁ hy₁
    (hKc.starConvex hy₁) A hA (fun y hy => hAi y (hKD hy))
  let P : PL.𝔼 n → PL.𝔼 N := fun y => ((a y)^2/2) • g y
  let Q : PL.𝔼 n → PL.𝔼 N := fun y => (Real.sqrt 2*a y) • e₀ y
  have hsa : ∀ b : PL.𝔼 n → ℝ, (∀ y, a y = 0 → b y = 0) → tsupport b ⊆ tsupport a := fun b hb =>
    closure_mono fun y hy h0 => hy (hb y h0)
  have hP : Continuous P := continuous_cutoff _ ((ha.pow 2).div_const 2) g K hg
    ((hsa _ fun y h => by simp [h]).trans haK)
  have hQ : Continuous Q := continuous_cutoff _ (continuous_const.mul ha) e₀ K he₀
    ((hsa _ fun y h => by simp [h]).trans haK)
  have hP0 (y) (h : a y = 0) : P y = 0 := by simp [P,h]
  have hQ0 (y) (h : a y = 0) : Q y = 0 := by simp [Q,h]
  have hsP : Function.support P ⊆ tsupport a := fun y hy =>
    subset_tsupport a fun h => hy (hP0 y h)
  have hsQ : Function.support Q ⊆ tsupport a := fun y hy =>
    subset_tsupport a fun h => hy (hQ0 y h)
  have hGK : tsupport a ⊆ K := haK.trans interior_subset
  have hG : IsCompact (tsupport a) := hK.of_isClosed_subset (isClosed_tsupport _) hGK
  have hpt (y) (hy : y ∈ K) : WavePoint (A y) (α y) (a y) (g y) (e₀ y) :=
    { rep := phaseVec_rep (A y) (hAi y (hKD hy)) (α y)
      normal := (he₀' y hy).2
      perp := by rw [real_inner_comm]; exact (he₀' y hy).2 _
      unit := (he₀' y hy).1 }
  have hbg (y) (hy : y ∈ K) : |a y| * ‖g y‖ ≤ δ :=
    phaseVec_norm (A y) (hAi y (hKD hy)) (α y) (a y) δ hδ0 (hδ y hy)
  -- quantitative immersion on `K`
  obtain ⟨C₀,hC₀⟩ := hK.exists_bound_of_continuousOn
    (continuousOn_pseudoInv A hA (fun y hy => hAi y (hKD hy)))
  let C := max C₀ 0+1
  have hCpos : 0 < C := by have := le_max_right C₀ 0; simp only [C]; linarith
  let μ := C⁻¹
  have hμ : 0 < μ := inv_pos.mpr hCpos
  have hμA (y) (hy : y ∈ K) (v) : μ*‖v‖ ≤ ‖A y v‖ := by
    have h1 := (pseudoInv (A y)).le_opNorm (A y v)
    rw [pseudoInv_apply _ (hAi y (hKD hy))] at h1
    have h2 : ‖pseudoInv (A y)‖ ≤ C := (hC₀ y hy).trans (by
      have := le_max_left C₀ 0; simp only [C]; linarith)
    rw [inv_mul_le_iff₀ hCpos]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  -- the sequence
  let ε₀ := min (min (μ/2) (e/3)) (min 1 ((1-c)/6))
  have hε₀ : 0 < ε₀ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min one_pos (by linarith))
  let ε : ℕ → ℝ := fun m => ε₀*(1/((m:ℝ)+1))
  have hε (m) : 0 < ε m := by positivity
  have hεle (m) : ε m ≤ ε₀ := mul_le_of_le_one_right hε₀.le
    ((div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]))
  have hε1 (m) : ε m ≤ μ/2 := (hεle m).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 (m) : ε m ≤ e/3 := (hεle m).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 (m) : ε m ≤ 1 := (hεle m).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε4 (m) : ε m ≤ (1-c)/6 := (hεle m).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ε₀
    rwa [mul_zero] at this
  choose W d hW hW0 hWε hd hWd using fun m =>
    exists_wave ψ hψ P Q hP hQ (tsupport a) hG hsP hsQ (ε m) (hε m)
  let V : ℕ → PL.𝔼 n → PL.𝔼 N := fun m y => st.extMap σ y+W m y
  let B : ℕ → PL.𝔼 n → PL.𝔼 n →L[ℝ] PL.𝔼 N := fun m y =>
    waveDeriv (A y) (α y) (P y) (Q y) (1-2*(d m y)^2) (d m y)
  have hVd (m y) (hy : y ∈ st.extDom σ) : fderiv ℝ (V m) y = A y+fderiv ℝ (W m) y :=
    fderiv_fun_add (hdiff y hy) ((hW m).differentiable (by norm_num) y)
  have hVB (m y) (hy : y ∈ st.extDom σ) : ‖fderiv ℝ (V m) y-B m y‖ ≤ ε m := by
    rw [hVd m y hy]
    have : A y+fderiv ℝ (W m) y-B m y =
        fderiv ℝ (W m) y-(α y).smulRight ((1-2*(d m y)^2) • P y+d m y • Q y) := by
      simp only [B,waveDeriv]; abel
    rw [this]; exact hWd m y
  have hVout (m y) (hy : y ∉ K) : fderiv ℝ (V m) y = A y := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with z hz
    simp only [V,hW0 m z fun h => hz (hGK h),add_zero]
  have ha0 (y) (hy : y ∉ K) : a y = 0 := by
    by_contra h; exact hy (hGK (subset_tsupport a h))
  have hBm (m y) (hy : y ∈ K) (v) :
      ‖A y v‖^2+(a y*α y v)^2 ≤ ‖B m y v‖^2 ∧
      ‖B m y v‖^2 ≤ ‖A y v‖^2+(a y*α y v)^2+δ^4*‖A y v‖^2 :=
    (hpt y hy).metric (d m y) (hd m y) δ hδ0 (hbg y hy) v
  have hBle (m y) (hy : y ∈ K) (v) : ‖B m y v‖^2 ≤ c*‖v‖^2 := (hBm m y hy v).2.trans (hc y hy v)
  have hBn (m y) (hy : y ∈ K) (v) : ‖B m y v‖ ≤ ‖v‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    exact (hBle m y hy v).trans (mul_le_of_le_one_left (sq_nonneg _) hc1.le)
  have hper (m y) (hy : y ∈ K) (v) := norm_sq_perturb (B m y) (fderiv ℝ (V m) y) v (ε m) (hε3 m)
    (hBn m y hy v) (hVB m y (hKD hy))
  refine ⟨V,?_,?_,?_⟩
  · obtain ⟨c₁,hc₁0,hc₁1,hc₁⟩ := st.extMap_strict_short σ hσ
    let c' := (1+c)/2
    have hc'0 : 0 ≤ c' := by simp only [c']; linarith
    have hc'1 : c' < 1 := by simp only [c']; linarith
    refine ⟨hG,hGK.trans hKD,fun x hx hy => havoid x hx (hGK hy),?_,?_,?_,?_,?_⟩
    · intro m y hy
      simp only [V,hW0 m y hy,add_zero]
    · intro m
      exact hsm.add (hW m).contDiffOn
    · intro m
      let c₂ := max c₁ (Real.sqrt c')
      have hs1 : Real.sqrt c' < 1 := by
        rw [Real.sqrt_lt' one_pos]; simpa using hc'1
      refine ⟨c₂,hc₁0.trans (le_max_left _ _),max_lt hc₁1 hs1,?_⟩
      refine short_glue (st.extDom σ) K hK.isClosed (st.extMap σ) (V m) c₂ ?_ ?_ hKD ?_
      · exact fun x hx y hy => (hc₁ x hx y hy).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
      · intro x hx y hy
        have h1 := hKc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := V m) (C := Real.sqrt c')
          (fun z hz => (hdiff z (hKD hz)).add ((hW m).differentiable (by norm_num) z))
          (fun z hz => by
            apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
            intro v
            apply le_of_sq_le_sq _ (by positivity)
            rw [mul_pow,Real.sq_sqrt hc'0]
            have h2 := (hper m z hz v).2
            have h3 := hBle m z hz v
            have h4 := mul_le_mul_of_nonneg_right (hε4 m) (sq_nonneg ‖v‖)
            have h5 : c'*‖v‖^2 = c*‖v‖^2+3*((1-c)/6*‖v‖^2) := by simp only [c']; ring
            linarith) hy hx
        rw [dist_eq_norm,dist_eq_norm]
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      · intro x hx
        simp only [V,hW0 m x fun h => hx (haK h),add_zero]
    · intro m y hy
      by_cases hyK : y ∈ K
      · rw [injective_iff_map_eq_zero]
        intro v hv
        have h1 : ‖B m y v‖ ≤ ε m*‖v‖ := by
          have := (fderiv ℝ (V m) y-B m y).le_opNorm v
          have h2 : (fderiv ℝ (V m) y-B m y) v = -(B m y v) := by
            change fderiv ℝ (V m) y v-B m y v = _
            rw [hv,zero_sub]
          rw [h2,norm_neg] at this
          exact this.trans (mul_le_mul_of_nonneg_right (hVB m y hy) (norm_nonneg _))
        have h2 : ‖A y v‖ ≤ ‖B m y v‖ := by
          apply le_of_sq_le_sq _ (norm_nonneg _)
          have := (hBm m y hyK v).1
          have h3 := sq_nonneg (a y*α y v)
          linarith
        have h3 := hμA y hyK v
        have h4 := mul_le_mul_of_nonneg_right (hε1 m) (norm_nonneg v)
        have h5 : μ*‖v‖ ≤ μ/2*‖v‖ := h3.trans (h2.trans (h1.trans h4))
        have h6 : ‖v‖ ≤ 0 := by nlinarith [norm_nonneg v]
        exact norm_le_zero_iff.mp h6
      · rw [hVout m y hyK]; exact hAi y hy
    · refine ⟨ε,hεlim,fun m y => ?_⟩
      have : V m y-st.extMap σ y = W m y := by simp only [V]; abel
      rw [this]; exact hWε m y
  · intro y₀ hy₀
    have hd₀ := st.extAdm_sub σ hσ hy₀
    have hcase : a y₀ = 0 ∨ (y₀ ∈ K ∧ ∀ z ∈ st.contactSpan σ y₀, α y₀ z = 0) := by
      by_cases h : a y₀ = 0
      · exact Or.inl h
      · exact Or.inr ⟨by_contra fun h' => h (ha0 y₀ h'),hcon y₀ hy₀ h⟩
    have hzero (h : a y₀ = 0) (c d : ℝ) :
        waveDeriv (A y₀) (α y₀) (P y₀) (Q y₀) c d = A y₀ := by
      rw [hP0 y₀ h,hQ0 y₀ h,waveDeriv_zero]
    have h2 (c d : ℝ) (hc : |c| ≤ 1) : DerivCluster (A y₀) (st.contactSpan σ y₀) 2
        (waveDeriv (A y₀) (α y₀) (P y₀) (Q y₀) c d) := by
      rcases hcase with h | ⟨hy,hT⟩
      · rw [hzero h]; exact DerivCluster.refl _ _ _ (by norm_num)
      · exact (hpt y₀ hy).cluster_two _ hT ((hbg y₀ hy).trans hδ1) c d hc
    have h1 (d : ℝ) : DerivCluster (A y₀) (st.contactSpan σ y₀) 1
        (waveDeriv (A y₀) (α y₀) (P y₀) (Q y₀) (1-2*d^2) d) := by
      rcases hcase with h | ⟨hy,hT⟩
      · rw [hzero h]; exact DerivCluster.refl _ _ _ le_rfl
      · exact (hpt y₀ hy).cluster_one _ hT d
    refine ⟨waveSet (A y₀) (α y₀) (P y₀) (Q y₀),waveSet_convex _ _ _ _,waveSet_compact _ _ _ _,?_,?_⟩
    · rintro _ ⟨q,hq,rfl⟩
      exact h2 q.1 q.2 (_root_.abs_le.mpr hq.1)
    · intro k hk x hx
      obtain ⟨d₀,hd₀',φ,hφ,hlim⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).tendsto_subseq
        (x := fun j => d (k j) (x j)) (fun j => _root_.abs_le.mp (hd _ _))
      have hφ' := hφ.tendsto_atTop
      have hx' := hx.comp hφ'
      have hd2 : d₀^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (_root_.abs_le.mpr hd₀')
      refine ⟨φ,hφ,waveDeriv (A y₀) (α y₀) (P y₀) (Q y₀) (1-2*d₀^2) d₀,⟨(1-2*d₀^2,d₀),⟨⟨by linarith,by nlinarith [sq_nonneg d₀]⟩,hd₀'⟩,rfl⟩,h1 d₀,?_⟩
      have a1 : Tendsto (fun j => A (x (φ j))) atTop (𝓝 (A y₀)) :=
        (hAD.continuousAt (hOo.mem_nhds hd₀)).tendsto.comp hx'
      have a2 : Tendsto (fun j => α (x (φ j))) atTop (𝓝 (α y₀)) := (hα.tendsto y₀).comp hx'
      have a3 : Tendsto (fun j => P (x (φ j))) atTop (𝓝 (P y₀)) := (hP.tendsto y₀).comp hx'
      have a4 : Tendsto (fun j => Q (x (φ j))) atTop (𝓝 (Q y₀)) := (hQ.tendsto y₀).comp hx'
      have a6 : Tendsto (fun j => d (k (φ j)) (x (φ j))) atTop (𝓝 d₀) := hlim
      have a5 : Tendsto (fun j => 1-2*(d (k (φ j)) (x (φ j)))^2) atTop (𝓝 (1-2*d₀^2)) :=
        tendsto_const_nhds.sub ((a6.pow 2).const_mul 2)
      have hBl : Tendsto (fun j => B (k (φ j)) (x (φ j))) atTop
          (𝓝 (waveDeriv (A y₀) (α y₀) (P y₀) (Q y₀) (1-2*d₀^2) d₀)) :=
        tendsto_waveDeriv a1 a2 a3 a4 a5 a6
      have hR : Tendsto (fun j => fderiv ℝ (V (k (φ j))) (x (φ j))-B (k (φ j)) (x (φ j))) atTop
          (𝓝 0) := by
        apply squeeze_zero_norm' _ (hεlim.comp (hk.comp hφ'))
        filter_upwards [hx'.eventually (hOo.mem_nhds hd₀)] with j hj
        exact hVB _ _ hj
      have := hR.add hBl
      rw [zero_add] at this
      exact this.congr fun j => sub_add_cancel _ _
  · intro m y hy v
    by_cases hyK : y ∈ K
    · have h1 := hper m y hyK v
      have h2 := hBm m y hyK v
      have h3 := mul_le_mul_of_nonneg_right (hε2 m) (sq_nonneg ‖v‖)
      have h4 : δ^4*‖A y v‖^2 ≤ δ^4*‖v‖^2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h5 := hc y hyK v
        have h6 := mul_le_of_le_one_left (sq_nonneg ‖v‖) hc1.le
        have h7 : 0 ≤ δ^4*‖A y v‖^2 := by positivity
        have h8 := sq_nonneg (a y*α y v)
        change ‖A y v‖^2+(a y*α y v)^2+δ^4*‖A y v‖^2 ≤ c*‖v‖^2 at h5
        linarith
      constructor
      · change ‖A y v‖^2+(a y*α y v)^2-e*‖v‖^2 ≤ _
        linarith [h1.1,h2.1]
      · change _ ≤ ‖A y v‖^2+(a y*α y v)^2+(δ^4+e)*‖v‖^2
        linarith [h1.2,h2.2]
    · rw [hVout m y hyK,ha0 y hyK]
      have h1 : 0 ≤ e*‖v‖^2 := by positivity
      have h2 : 0 ≤ δ^4*‖v‖^2 := by positivity
      simp only [zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
      constructor
      · change ‖A y v‖^2-_ ≤ ‖A y v‖^2
        linarith
      · change ‖A y v‖^2 ≤ ‖A y v‖^2+_
        linarith

end PL