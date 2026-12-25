module

public import AxisPush
public import WaveTools
public import WaveAnalysis
public import WaveFields

@[expose] public section

/-! One harmonic wave (36) on a compact convex part of an affine subspace: a
sequence of smooth functions whose derivatives are controlled along the
subspace. -/

noncomputable section
open Set Filter Metric Topology MeasureTheory
open scoped BigOperators RealInnerProductSpace Convolution
namespace PL

local notation "∞ₛ" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- Smooth approximation together with the derivative. -/
theorem exists_C1_approx {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (f : E → F)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ g : E → F, ContDiff ℝ ∞ₛ g ∧ (∀ x, ‖g x-f x‖ ≤ ε) ∧ (∀ x, ‖fderiv ℝ g x-fderiv ℝ f x‖ ≤ ε) ∧
      ∀ x, x ∉ cthickening ρ (tsupport f) → g x = 0 := by
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hcd : HasCompactSupport (fderiv ℝ f) := hc.fderiv (𝕜 := ℝ)
  obtain ⟨δ₁,hδ₁,k1⟩ := Metric.uniformContinuous_iff.mp (hc.uniformContinuous_of_continuous hf.continuous) ε hε
  obtain ⟨δ₂,hδ₂,k2⟩ := Metric.uniformContinuous_iff.mp (hcd.uniformContinuous_of_continuous hfd) ε hε
  let δ := min ρ (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min hρ (lt_min hδ₁ hδ₂)
  let φ : ContDiffBump (0:E) := ⟨δ/2,δ,by positivity,by linarith⟩
  have hr : φ.rOut = δ := rfl
  let μ : Measure E := volume
  let g : E → F := (φ.normed μ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f
  have hli : LocallyIntegrable (φ.normed μ) μ := φ.continuous_normed.locallyIntegrable
  have hgd (x) : fderiv ℝ g x = ((φ.normed μ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fderiv ℝ f) x := by
    have h1 := (hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hli hf x).fderiv
    refine h1.trans ?_
    unfold MeasureTheory.convolution
    congr 1
  refine ⟨g,φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
    hf.continuous.locallyIntegrable,fun x => ?_,fun x => ?_,fun x hx => ?_⟩
  · rw [← dist_eq_norm]
    refine φ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable fun y hy => ?_
    rw [hr,mem_ball] at hy
    exact (k1 (hy.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le
  · rw [← dist_eq_norm,hgd]
    refine φ.dist_normed_convolution_le hfd.aestronglyMeasurable fun y hy => ?_
    rw [hr,mem_ball] at hy
    exact (k2 (hy.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).le
  · have hz (y) (hy : y ∈ ball x δ) : f y = 0 := by
      by_contra h0
      apply hx
      refine thickening_subset_cthickening _ _ (mem_thickening_iff.mpr ⟨y,subset_tsupport f h0,?_⟩)
      rw [dist_comm]; exact (mem_ball.mp hy).trans_le (min_le_left _ _)
    have h1 : g x = f x := φ.normed_convolution_eq_right fun y hy => by
      rw [hr] at hy
      rw [hz y hy,hz x (mem_ball_self hδ)]
    rw [h1,hz x (mem_ball_self hδ)]

section Diff
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Closed convex conditions on the derivative of a wave with phase covector
`α` and amplitude `b` over a map with derivative `A`. -/
structure WaveDiff (A : E →L[ℝ] F) (α : E →L[ℝ] ℝ) (b : ℝ) (D : E →L[ℝ] F) : Prop where
  size : ∀ z, ‖D z‖ ≤ 2*|b*α z|
  inner : ∀ h z, |⟪D h,A z⟫| ≤ |b*α h| * |b*α z|

namespace WaveDiff
variable {A : E →L[ℝ] F} {α : E →L[ℝ] ℝ} {b : ℝ} {D : E →L[ℝ] F}

theorem kill (h : WaveDiff A α b D) {z : E} (hz : b*α z = 0) : D z = 0 := by
  have := h.size z
  rw [hz,abs_zero,mul_zero] at this
  exact norm_le_zero_iff.mp this

theorem perp (h : WaveDiff A α b D) {z : E} (hz : b*α z = 0) (v : E) : ⟪D v,A z⟫ = 0 := by
  have := h.inner v z
  rw [hz,abs_zero,mul_zero] at this
  exact abs_nonpos_iff.mp this

theorem small (h : WaveDiff A α b D) {δ : ℝ} {z : E} (hb : |b*α z| ≤ δ*‖A z‖) :
    ‖D z‖ ≤ 2*δ*‖A z‖ := by linarith [h.size z]

theorem norm_le (h : WaveDiff A α b D) : ‖D‖ ≤ 2*(|b| * ‖α‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  have h1 := h.size z
  have h2 : |b*α z| ≤ |b| * (‖α‖*‖z‖) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (α.le_opNorm z) (abs_nonneg _)
  linarith

theorem zero_mem (A : E →L[ℝ] F) (α : E →L[ℝ] ℝ) (b : ℝ) : WaveDiff A α b 0 :=
  ⟨fun z => by rw [zero_apply,norm_zero]; positivity,fun h z => by
    rw [zero_apply,inner_zero_left,abs_zero]; positivity⟩

theorem convex (A : E →L[ℝ] F) (α : E →L[ℝ] ℝ) (b : ℝ) : Convex ℝ {D | WaveDiff A α b D} := by
  intro D₁ h₁ D₂ h₂ s t hs ht hst
  refine ⟨fun z => ?_,fun h z => ?_⟩
  · change ‖s • D₁ z+t • D₂ z‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hs,Real.norm_of_nonneg ht]
    have a1 := mul_le_mul_of_nonneg_left (h₁.size z) hs
    have a2 := mul_le_mul_of_nonneg_left (h₂.size z) ht
    calc _ ≤ _ := add_le_add a1 a2
      _ = (s+t)*(2*|b*α z|) := by ring
      _ = _ := by rw [hst,one_mul]
  · change |⟪s • D₁ h+t • D₂ h,A z⟫| ≤ _
    rw [inner_add_left,inner_smul_left,inner_smul_left,conj_trivial,conj_trivial]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hs,abs_of_nonneg ht]
    have a1 := mul_le_mul_of_nonneg_left (h₁.inner h z) hs
    have a2 := mul_le_mul_of_nonneg_left (h₂.inner h z) ht
    calc _ ≤ _ := add_le_add a1 a2
      _ = (s+t)*(|b*α h| * |b*α z|) := by ring
      _ = _ := by rw [hst,one_mul]

theorem _root_.PL.tendsto_eval {ι G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {l : Filter ι}
    {T : ι → E →L[ℝ] G} {T₀ : E →L[ℝ] G} (hT : Tendsto T l (𝓝 T₀)) (z : E) :
    Tendsto (fun i => T i z) l (𝓝 (T₀ z)) :=
  ((ContinuousLinearMap.apply ℝ G z).continuous.tendsto T₀).comp hT

/-- The conditions pass to the limit. -/
theorem limit {ι : Type*} {l : Filter ι} [l.NeBot] {A' : ι → E →L[ℝ] F} {α' : ι → E →L[ℝ] ℝ}
    {b' : ι → ℝ} {D' : ι → E →L[ℝ] F} (hA : Tendsto A' l (𝓝 A)) (hα : Tendsto α' l (𝓝 α))
    (hb : Tendsto b' l (𝓝 b)) (hD : Tendsto D' l (𝓝 D)) (h : ∀ᶠ i in l, WaveDiff (A' i) (α' i) (b' i) (D' i)) :
    WaveDiff A α b D := by
  have hm (z) : Tendsto (fun i => |b' i*α' i z|) l (𝓝 |b*α z|) := (hb.mul (tendsto_eval hα z)).abs
  exact ⟨fun z => le_of_tendsto_of_tendsto (tendsto_eval hD z).norm ((hm z).const_mul 2)
      (h.mono fun i hi => hi.size z),
    fun v z => le_of_tendsto_of_tendsto
      (Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_eval hD v) (tendsto_eval hA z)).abs
      ((hm v).mul (hm z)) (h.mono fun i hi => hi.inner v z)⟩

theorem compact [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (A : E →L[ℝ] F) (α : E →L[ℝ] ℝ)
    (b : ℝ) : IsCompact {D | WaveDiff A α b D} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · refine isClosed_iff_clusterPt.mpr fun D hD => ?_
    have : (𝓝 D ⊓ 𝓟 {D | WaveDiff A α b D}).NeBot := hD
    exact limit (l := 𝓝 D ⊓ 𝓟 {D | WaveDiff A α b D}) tendsto_const_nhds tendsto_const_nhds
      tendsto_const_nhds (tendsto_id.mono_left inf_le_left)
      (eventually_inf_principal.mpr (Eventually.of_forall fun D hD => hD))
  · exact (isBounded_closedBall (x := (0:E →L[ℝ] F)) (r := 2*(|b| * ‖α‖))).subset fun D hD => by
      rw [mem_closedBall_zero_iff]; exact hD.norm_le

theorem comp {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] (h : WaveDiff A α b D)
    (P : G →L[ℝ] E) : WaveDiff (A.comp P) (α.comp P) b (D.comp P) :=
  ⟨fun z => h.size (P z),fun v z => h.inner (P v) (P z)⟩

end WaveDiff

/-- The derivative of the wave is admissible. -/
theorem WavePoint.waveDiff {A : E →L[ℝ] F} {α : E →L[ℝ] ℝ} {b : ℝ} {g e : F} (h : WavePoint A α b g e)
    {c d : ℝ} (hc : |c| ≤ 1) (hd : |d| ≤ 1) (hb : |b| * ‖g‖ ≤ 1/2) :
    WaveDiff A α b (α.smulRight (c • (b^2/2) • g+d • (Real.sqrt 2*b) • e)) where
  size z := by
    have h2 : Real.sqrt 2 ≤ 3/2 := by rw [Real.sqrt_le_iff]; norm_num
    rw [ContinuousLinearMap.smulRight_apply,norm_smul,Real.norm_eq_abs,abs_mul]
    have h3 : ‖c • (b^2/2) • g+d • (Real.sqrt 2*b) • e‖ ≤ 2*|b| := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,norm_smul,norm_smul,h.unit,mul_one]
      simp only [Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity : 0 ≤ b^2/2),abs_mul,abs_of_nonneg (Real.sqrt_nonneg 2)]
      have a1 : |c| * (b^2/2*‖g‖) ≤ |b| * (1/2) := by
        have e1 : b^2/2*‖g‖ = |b| * (|b| * ‖g‖)/2 := by rw [← sq_abs]; ring
        have e2 := mul_le_mul_of_nonneg_left hb (abs_nonneg b)
        have e3 : 0 ≤ b^2/2*‖g‖ := by positivity
        have e4 := mul_le_mul_of_nonneg_right hc e3
        have := abs_nonneg b
        rw [e1] at e4 ⊢; linarith
      have a2 : |d| * (Real.sqrt 2*|b|) ≤ 3/2*|b| := by
        have e3 : 0 ≤ Real.sqrt 2*|b| := by positivity
        have e4 := mul_le_mul_of_nonneg_right hd e3
        have e5 := mul_le_mul_of_nonneg_right h2 (abs_nonneg b)
        linarith
      linarith
    calc _ ≤ |α z| * (2*|b|) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = _ := by ring
  inner v z := by
    rw [ContinuousLinearMap.smulRight_apply,inner_smul_left,inner_add_left,inner_smul_left,
      inner_smul_left,inner_smul_left,inner_smul_left,h.rep,h.normal]
    simp only [conj_trivial,mul_zero,add_zero]
    have e1 : α v*(c*(b^2/2*α z)) = c/2*((b*α v)*(b*α z)) := by ring
    rw [e1,abs_mul,← abs_mul (b*α v)]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rw [abs_div]; norm_num; linarith

end Diff

section Core
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Waves over a field of injective linear maps on a compact convex set. -/
theorem wave_core (hdim : Module.finrank ℝ E < Module.finrank ℝ F) (K : Set E) (hK : IsCompact K)
    (hKc : Convex ℝ K) (hKn : K.Nonempty) (A : E → E →L[ℝ] F) (hA : ContinuousOn A K)
    (hAi : ∀ y ∈ K, Function.Injective (A y)) (ψ a : E → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (ha : Continuous a) (haK : tsupport a ⊆ interior K) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1/2)
    (hδ : ∀ y ∈ K, ∀ v, |a y*fderiv ℝ ψ y v| ≤ δ*‖A y v‖) :
    ∃ (W : ℕ → E → F) (ε : ℕ → ℝ) (G : Set E), IsCompact G ∧ G ⊆ interior K ∧
      Tendsto ε atTop (𝓝 0) ∧ (∀ m, ContDiff ℝ ∞ₛ (W m)) ∧ (∀ m y, y ∉ G → W m y = 0) ∧
      (∀ m y, ‖W m y‖ ≤ ε m) ∧ ∀ m, ∀ y ∈ K, ∃ D, WaveDiff (A y) (fderiv ℝ ψ y) (a y) D ∧
        ‖fderiv ℝ (W m) y-D‖ ≤ ε m ∧ ∀ v,
          ‖A y v‖^2+(a y*fderiv ℝ ψ y v)^2 ≤ ‖A y v+D v‖^2 ∧
          ‖A y v+D v‖^2 ≤ ‖A y v‖^2+(a y*fderiv ℝ ψ y v)^2+δ^4*‖A y v‖^2 := by
  classical
  let α : E → E →L[ℝ] ℝ := fun y => fderiv ℝ ψ y
  have hα : Continuous α := hψ.continuous_fderiv (by norm_num)
  let g : E → F := fun y => phaseVec (A y) (α y)
  have hg : ContinuousOn g K := continuousOn_phaseVec A hA hAi α hα.continuousOn
  obtain ⟨y₁,hy₁⟩ := hKn
  obtain ⟨e₀,he₀,he₀'⟩ := exists_unit_normal hdim K hK y₁ hy₁ (hKc.starConvex hy₁) A hA hAi
  let P : E → F := fun y => ((a y)^2/2) • g y
  let Q : E → F := fun y => (Real.sqrt 2*a y) • e₀ y
  have hsa : ∀ b : E → ℝ, (∀ y, a y = 0 → b y = 0) → tsupport b ⊆ tsupport a := fun b hb =>
    closure_mono fun y hy h0 => hy (hb y h0)
  have hP : Continuous P := continuous_cutoff _ ((ha.pow 2).div_const 2) g K hg
    ((hsa _ fun y h => by simp [h]).trans haK)
  have hQ : Continuous Q := continuous_cutoff _ (continuous_const.mul ha) e₀ K he₀
    ((hsa _ fun y h => by simp [h]).trans haK)
  have hsP : Function.support P ⊆ tsupport a := fun y hy =>
    subset_tsupport a fun h => hy (by simp [P,h])
  have hsQ : Function.support Q ⊆ tsupport a := fun y hy =>
    subset_tsupport a fun h => hy (by simp [Q,h])
  have hG : IsCompact (tsupport a) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (haK.trans interior_subset)
  have hpt (y) (hy : y ∈ K) : WavePoint (A y) (α y) (a y) (g y) (e₀ y) :=
    { rep := phaseVec_rep (A y) (hAi y hy) (α y)
      normal := (he₀' y hy).2
      perp := by rw [real_inner_comm]; exact (he₀' y hy).2 _
      unit := (he₀' y hy).1 }
  have hbg (y) (hy : y ∈ K) : |a y| * ‖g y‖ ≤ δ :=
    phaseVec_norm (A y) (hAi y hy) (α y) (a y) δ hδ0 (hδ y hy)
  obtain ⟨ρ,hρ,hρK⟩ := hG.exists_cthickening_subset_open isOpen_interior haK
  let ε : ℕ → ℝ := fun m => 1/((m:ℝ)+1)
  have hε (m) : 0 < ε m := by positivity
  choose W₀ d hW hW0 hWε hd hWd using fun m =>
    exists_wave ψ hψ P Q hP hQ (tsupport a) hG hsP hsQ (ε m/2) (half_pos (hε m))
  have hcs (m) : HasCompactSupport (W₀ m) := HasCompactSupport.of_support_subset_isCompact hG
    fun y hy => by by_contra h; exact hy (hW0 m y h)
  choose W hWs hW1 hW2 hW3 using fun m =>
    exists_C1_approx (W₀ m) ((hW m).of_le (by norm_num)) (hcs m) (half_pos (hε m)) hρ
  refine ⟨W,ε,cthickening ρ (tsupport a),hG.cthickening,hρK,tendsto_one_div_add_atTop_nhds_zero_nat,
    hWs,fun m y hy => ?_,fun m y => ?_,fun m y hy => ?_⟩
  · apply hW3 m y
    refine fun h => hy (cthickening_subset_of_subset ρ ?_ h)
    exact closure_minimal (fun z hz => by by_contra h; exact hz (hW0 m z h)) (isClosed_tsupport _)
  · have h1 := norm_sub_norm_le (W m y) (W₀ m y)
    linarith [hW1 m y,hWε m y]
  · let D := (α y).smulRight ((1-2*(d m y)^2) • P y+d m y • Q y)
    have hd2 : (d m y)^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hd m y)
    refine ⟨D,(hpt y hy).waveDiff (_root_.abs_le.mpr ⟨by linarith,by nlinarith [sq_nonneg (d m y)]⟩)
      (hd m y) ((hbg y hy).trans hδ1),?_,fun v => ?_⟩
    · have h1 := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (W m) y) (fderiv ℝ (W₀ m) y) D
      linarith [hW2 m y,hWd m y]
    · exact (hpt y hy).metric (d m y) (hd m y) δ hδ0 (hbg y hy) v

/-- Waves on a compact convex part `K` of the affine subspace `c₀+E₀`. -/
theorem plane_wave (E₀ : Submodule ℝ E) (c₀ : E) (hdim : Module.finrank ℝ E₀ < Module.finrank ℝ F)
    (K : Set E) (hK : IsCompact K) (hKc : Convex ℝ K) (hKn : ∃ y ∈ K, y-c₀ ∈ E₀)
    (A : E → E →L[ℝ] F) (hA : ContinuousOn A K)
    (hAi : ∀ y ∈ K, y-c₀ ∈ E₀ → ∀ v ∈ E₀, A y v = 0 → v = 0) (ψ a : E → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (ha : Continuous a) (haK : tsupport a ⊆ interior K) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1/2)
    (hδ : ∀ y ∈ K, y-c₀ ∈ E₀ → ∀ v ∈ E₀, |a y*fderiv ℝ ψ y v| ≤ δ*‖A y v‖) :
    ∃ (V : ℕ → E → F) (ε : ℕ → ℝ) (C : Set E), IsCompact C ∧ C ⊆ K ∧
      (∀ s ∈ C, s-c₀ ∈ E₀) ∧ Tendsto ε atTop (𝓝 0) ∧ (∀ m, ContDiff ℝ ∞ₛ (V m)) ∧
      (∀ m s, s-c₀ ∈ E₀ → s ∉ C → V m s = 0) ∧ (∀ m s, ‖V m s‖ ≤ ε m) ∧
      (∀ m, ∀ y ∈ K, y-c₀ ∈ E₀ → ∃ D,
        WaveDiff ((A y).comp E₀.starProjection) ((fderiv ℝ ψ y).comp E₀.starProjection) (a y) D ∧
        ‖fderiv ℝ (V m) y-D‖ ≤ ε m ∧ ∀ v ∈ E₀,
          ‖A y v‖^2+(a y*fderiv ℝ ψ y v)^2 ≤ ‖A y v+D v‖^2 ∧
          ‖A y v+D v‖^2 ≤ ‖A y v‖^2+(a y*fderiv ℝ ψ y v)^2+δ^4*‖A y v‖^2) ∧
      ∀ s₀ ∈ C, DerivLim V univ s₀ {D | WaveDiff ((A s₀).comp E₀.starProjection)
        ((fderiv ℝ ψ s₀).comp E₀.starProjection) (a s₀) D} := by
  let ι : E₀ → E := fun p => c₀+p
  have hι : Continuous ι := continuous_const.add continuous_subtype_val
  let π : E →L[ℝ] E₀ := E₀.orthogonalProjectionOnto
  have hπ (v : E) (hv : v ∈ E₀) : ((π v : E₀) : E) = v := by
    change E₀.starProjection v = v
    exact Submodule.starProjection_eq_self_iff.mpr hv
  have hιπ (y : E) (hy : y-c₀ ∈ E₀) : ι (π (y-c₀)) = y := by
    change c₀+((π (y-c₀) : E₀) : E) = y
    rw [hπ _ hy]; abel
  let K₀ : Set E₀ := ι ⁻¹' K
  have hK₀ : IsCompact K₀ := by
    have h1 : K₀ = (fun y => π (y-c₀)) '' (K ∩ {y | y-c₀ ∈ E₀}) := by
      ext p
      constructor
      · intro hp
        refine ⟨ι p,⟨hp,?_⟩,?_⟩
        · change c₀+(p:E)-c₀ ∈ E₀; rw [add_sub_cancel_left]; exact p.2
        · apply Subtype.ext
          change ((π (c₀+(p:E)-c₀) : E₀) : E) = p
          rw [add_sub_cancel_left,hπ _ p.2]
      · rintro ⟨y,⟨hy,hy'⟩,rfl⟩
        change ι (π (y-c₀)) ∈ K
        rw [hιπ y hy']; exact hy
    rw [h1]
    refine (hK.inter_right ?_).image (by fun_prop)
    exact (Submodule.closed_of_finiteDimensional E₀).preimage (continuous_id.sub continuous_const)
  have hder (f : E → ℝ) (hf : ContDiff ℝ 2 f) (p : E₀) :
      fderiv ℝ (fun p => f (ι p)) p = (fderiv ℝ f (ι p)).comp E₀.subtypeL := by
    have h1 : HasFDerivAt ι E₀.subtypeL p := (E₀.subtypeL.hasFDerivAt).const_add c₀
    exact ((hf.differentiable (by norm_num) (ι p)).hasFDerivAt.comp p h1).fderiv
  obtain ⟨y₁,hy₁,hy₁'⟩ := hKn
  have hts : tsupport (fun p => a (ι p)) ⊆ ι ⁻¹' tsupport a :=
    closure_minimal (fun p hp => subset_tsupport a hp) ((isClosed_tsupport a).preimage hι)
  have hint : ι ⁻¹' interior K ⊆ interior K₀ :=
    interior_maximal (preimage_mono interior_subset) (isOpen_interior.preimage hι)
  obtain ⟨W,ε,G,hG,hGK,hε,hWs,hW0,hWε,hWd⟩ := wave_core hdim K₀ hK₀
    (by
      intro p hp q hq s t hs ht hst
      change c₀+((s • p+t • q : E₀) : E) ∈ K
      have := hKc hp hq hs ht hst
      have e : s • ι p+t • ι q = c₀+((s • p+t • q : E₀) : E) := by
        change s • (c₀+(p:E))+t • (c₀+(q:E)) = c₀+(s • (p:E)+t • (q:E))
        have : c₀ = (s+t) • c₀ := by rw [hst,one_smul]
        conv_rhs => rw [this]
        module
      rwa [e] at this)
    ⟨π (y₁-c₀),by change ι (π (y₁-c₀)) ∈ K; rw [hιπ y₁ hy₁']; exact hy₁⟩
    (fun p => (A (ι p)).comp E₀.subtypeL)
    ((hA.comp hι.continuousOn fun p hp => hp).clm_comp continuousOn_const)
    (by
      intro p hp
      rw [injective_iff_map_eq_zero]
      intro v hv
      apply Subtype.ext
      exact hAi (ι p) hp (by change c₀+(p:E)-c₀ ∈ E₀; rw [add_sub_cancel_left]; exact p.2) v v.2 hv)
    (fun p => ψ (ι p)) (fun p => a (ι p)) (hψ.comp (contDiff_const.add E₀.subtypeL.contDiff))
    (ha.comp hι) ((hts.trans (preimage_mono haK)).trans hint) δ hδ0 hδ1
    (by
      intro p hp v
      rw [hder ψ hψ p]
      exact hδ (ι p) hp (by change c₀+(p:E)-c₀ ∈ E₀; rw [add_sub_cancel_left]; exact p.2) v v.2)
  let V : ℕ → E → F := fun m y => W m (π (y-c₀))
  have hVd (m y) : fderiv ℝ (V m) y = (fderiv ℝ (W m) (π (y-c₀))).comp π := by
    have h1 : HasFDerivAt (fun y => π (y-c₀)) π y := by
      have := (π.hasFDerivAt (x := y-c₀)).comp y ((hasFDerivAt_id y).sub_const c₀)
      rwa [ContinuousLinearMap.comp_id] at this
    exact (((hWs m).differentiable (by simp) _).hasFDerivAt.comp y h1).fderiv
  have hπ1 : ‖π‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    change ‖E₀.starProjection v‖ ≤ ‖v‖
    exact Submodule.norm_starProjection_apply_le _ _
  have hD (m) (y) (hy : y ∈ K) (hy' : y-c₀ ∈ E₀) : ∃ D,
        WaveDiff ((A y).comp E₀.starProjection) ((fderiv ℝ ψ y).comp E₀.starProjection) (a y) D ∧
        ‖fderiv ℝ (V m) y-D‖ ≤ ε m ∧ ∀ v ∈ E₀,
          ‖A y v‖^2+(a y*fderiv ℝ ψ y v)^2 ≤ ‖A y v+D v‖^2 ∧
          ‖A y v+D v‖^2 ≤ ‖A y v‖^2+(a y*fderiv ℝ ψ y v)^2+δ^4*‖A y v‖^2 := by
    obtain ⟨D,h1,h2,h3⟩ := hWd m (π (y-c₀)) (by change ι (π (y-c₀)) ∈ K; rw [hιπ y hy']; exact hy)
    rw [hder ψ hψ] at h1
    simp only [hder ψ hψ,hιπ y hy'] at h1 h3
    refine ⟨D.comp π,h1.comp π,?_,fun v hv => ?_⟩
    · rw [hVd,← ContinuousLinearMap.sub_comp]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      exact (mul_le_of_le_one_right (norm_nonneg _) hπ1).trans h2
    · have h4 := h3 (π v)
      have e1 : (E₀.subtypeL (π v)) = v := hπ v hv
      simp only [ContinuousLinearMap.comp_apply,e1] at h4
      exact h4
  have hsub (s) (hs : s ∈ ι '' G) : s-c₀ ∈ E₀ := by
    obtain ⟨p,-,rfl⟩ := hs
    change c₀+(p:E)-c₀ ∈ E₀; rw [add_sub_cancel_left]; exact p.2
  have hCK : ι '' G ⊆ K := by
    rintro _ ⟨p,hp,rfl⟩
    exact (hGK.trans interior_subset) hp
  refine ⟨V,ε,ι '' G,hG.image hι,hCK,hsub,hε,?_,?_,fun m s => hWε m _,hD,?_⟩
  · intro m
    exact (hWs m).comp (π.contDiff.comp (contDiff_id.sub contDiff_const))
  · intro m s hs hsG
    exact hW0 m _ fun h => hsG ⟨_,h,hιπ s hs⟩
  · intro s₀ hs₀ k hk y _ hy
    have hsE := hsub s₀ hs₀
    let q : E → E := fun y => ι (π (y-c₀))
    have hq : Continuous q := hι.comp (π.continuous.comp (continuous_id.sub continuous_const))
    have hq0 : q s₀ = s₀ := hιπ s₀ hsE
    have hqE (y) : q y-c₀ ∈ E₀ := by
      change c₀+((π (y-c₀) : E₀) : E)-c₀ ∈ E₀; rw [add_sub_cancel_left]; exact (π (y-c₀)).2
    have hql : Tendsto (fun j => q (y j)) atTop (𝓝 s₀) := by
      have := (hq.tendsto s₀).comp hy
      rwa [hq0] at this
    have hqK : ∀ᶠ j in atTop, q (y j) ∈ K := by
      obtain ⟨p,hp,hps⟩ := hs₀
      have h1 : π (s₀-c₀) = p := by
        apply Subtype.ext
        rw [hπ _ hsE,← hps]; change c₀+(p:E)-c₀ = p; rw [add_sub_cancel_left]
      have h2 : Tendsto (fun j => π (y j-c₀)) atTop (𝓝 p) := by
        have hc : Continuous fun y => π (y-c₀) := π.continuous.comp (continuous_id.sub continuous_const)
        have := (hc.tendsto s₀).comp hy
        rwa [h1] at this
      filter_upwards [h2.eventually (isOpen_interior.mem_nhds (hGK hp))] with j hj
      have hj' : π (y j-c₀) ∈ K₀ := interior_subset hj
      exact hj'
    have hs₀K := hCK hs₀
    have hdq (m y) : fderiv ℝ (V m) y = fderiv ℝ (V m) (q y) := by
      rw [hVd,hVd]
      congr 2
      apply Subtype.ext
      rw [hπ _ (hqE y)]; change _ = c₀+((π (y-c₀) : E₀) : E)-c₀; rw [add_sub_cancel_left]
    have hex (j) : ∃ D, q (y j) ∈ K → WaveDiff ((A (q (y j))).comp E₀.starProjection)
        ((fderiv ℝ ψ (q (y j))).comp E₀.starProjection) (a (q (y j))) D ∧
          ‖fderiv ℝ (V (k j)) (y j)-D‖ ≤ ε (k j) := by
      by_cases h : q (y j) ∈ K
      · obtain ⟨D,h1,h2,-⟩ := hD (k j) _ h (hqE _)
        exact ⟨D,fun _ => ⟨h1,by rw [hdq]; exact h2⟩⟩
      · exact ⟨0,fun h' => (h h').elim⟩
    choose D hD' using hex
    have hαc : Continuous fun y => fderiv ℝ ψ y := hψ.continuous_fderiv (by norm_num)
    obtain ⟨Cα,hCα⟩ := hK.exists_bound_of_continuousOn hαc.continuousOn
    obtain ⟨Ca,hCa⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
    have hbd : ∀ᶠ j in atTop, D j ∈ closedBall (0 : E →L[ℝ] F) (2*(Ca*Cα)) := by
      filter_upwards [hqK] with j hj
      rw [mem_closedBall_zero_iff]
      refine (hD' j hj).1.norm_le.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have h1 : ‖(fderiv ℝ ψ (q (y j))).comp E₀.starProjection‖ ≤ Cα := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        exact (mul_le_of_le_one_right (norm_nonneg _) E₀.starProjection_norm_le).trans (hCα _ hj)
      have h2 := hCa _ hj
      rw [Real.norm_eq_abs] at h2
      exact mul_le_mul h2 h1 (norm_nonneg _) ((abs_nonneg _).trans h2)
    obtain ⟨D₀,-,φ,hφ,hφl⟩ := (isCompact_closedBall (0 : E →L[ℝ] F) _).tendsto_subseq'
      hbd.frequently
    have hφ' := hφ.tendsto_atTop
    refine ⟨φ,hφ,D₀,?_,?_⟩
    · have hin : ∀ᶠ j in atTop, q (y (φ j)) ∈ K := hφ'.eventually hqK
      have hl : Tendsto (fun j => q (y (φ j))) atTop (𝓝[K] s₀) :=
        tendsto_nhdsWithin_iff.mpr ⟨hql.comp hφ',hin⟩
      have l1 : Tendsto (fun j => A (q (y (φ j)))) atTop (𝓝 (A s₀)) := (hA s₀ hs₀K).tendsto.comp hl
      have l2 : Tendsto (fun j => fderiv ℝ ψ (q (y (φ j)))) atTop (𝓝 (fderiv ℝ ψ s₀)) :=
        (hαc.tendsto s₀).comp (hql.comp hφ')
      exact WaveDiff.limit
        (((continuous_id.clm_comp (continuous_const (y := E₀.starProjection))).tendsto (A s₀)).comp l1)
        (((continuous_id.clm_comp (continuous_const (y := E₀.starProjection))).tendsto _).comp l2)
        ((ha.tendsto s₀).comp (hql.comp hφ')) hφl (hin.mono fun j hj => (hD' _ hj).1)
    · have h1 : Tendsto (fun j => fderiv ℝ (V (k (φ j))) (y (φ j))-D (φ j)) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (hε.comp (hk.comp hφ'))
        filter_upwards [hφ'.eventually hqK] with j hj using (hD' _ hj).2
      have h2 := h1.add hφl
      rw [zero_add] at h2
      exact h2.congr fun j => sub_add_cancel _ _

end Core
end PL