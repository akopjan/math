module

public import RequestProject.BallWaist.SphereFacts
public import RequestProject.BallWaist.Defs
public import RequestProject.Waist.Levy
public import RequestProject.Waist.WaistProfile

/-!
# Transferring the waist of the sphere to a model ball

This file contains the abstract part of the proof of Theorem 1.1 of Akopyan–Karasev.  We are given
a target metric measure space `X` with a compact set `C` (the ball), and a map `H : 𝕊ⁿ → X`
sending `𝕊ⁿ ∖ {-e₀}` into `C`, which in polar coordinates around `e₀` is radial.  Its distortion is
controlled by a single function `L` of the distance to `e₀`: locally `H` is
`(1 + o(1)) L`-Lipschitz, and `H` multiplies volumes by at least `a · L^{n-k}` (this encodes the
two conditions `λ_∥ ≤ λ_⊥` and `λ_∥ λ_⊥^{k-1} = const` of the paper).

Running the localization of the waist proof (`exists_pieces`) for `f ∘ H` and transporting the
local estimates of the pieces through `H`, we get a fibre of `f` on `C` whose lower `k`-dimensional
Minkowski content is at least `a · vol(𝕊ᵏ)` (`TransferData.waist`).  The point `-e₀`, where
`H` is not continuous, is handled as in the proof of Theorem 5.2 of the paper: pieces whose centers
are close to `-e₀` have small total volume.
-/

@[expose] public section

noncomputable section

namespace BallWaist

open MeasureTheory Metric Set Filter Topology Waist
open scoped RealInnerProductSpace ENNReal

/-- Data for transferring the waist inequality from `𝕊ⁿ` to a ball `C` in a space `X`. -/
structure TransferData (n k : ℕ) (X : Type*) [MetricSpace X] [MeasurableSpace X] where
  μ : Measure X
  d : X → X → ℝ
  S : Set X
  C : Set X
  H : Sph n → X
  L : ℝ → ℝ
  a : ℝ
  d_symm : ∀ x y, d x y = d y x
  S_meas : MeasurableSet S
  μ_compl : μ Sᶜ = 0
  C_compact : IsCompact C
  C_sub : C ⊆ S
  d_cont : ContinuousOn (fun p : X × X => d p.1 p.2) (S ×ˢ C)
  fin : ∃ τm > 0, μ (nbhd d C τm) ≠ ⊤
  H_mem : ∀ x : Sph n, d0 x < Real.pi → H x ∈ C
  H_cont : ∀ θ > 0, ContinuousOn H {x | d0 x ≤ Real.pi - θ}
  a_pos : 0 < a
  L_cont : ContinuousOn L (Ico 0 Real.pi)
  L_pos : ∀ t ∈ Ico 0 Real.pi, 0 < L t
  lip : ∀ θ > 0, ∀ ω > 0, ∃ δ > 0, ∀ x y : Sph n, d0 x ≤ Real.pi - θ → geoDist x y ≤ δ →
    d (H x) (H y) ≤ (1 + ω) * L (d0 x) * geoDist x y
  jac : ∀ A : Set X, MeasurableSet A →
    ∫⁻ x, A.indicator 1 (H x) * ENNReal.ofReal (a * L (d0 x) ^ (n - k)) ∂(sphereMeasure n) ≤ μ A

namespace TransferData

variable {n k : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-! ### Measurability and the limit in the fibre -/

omit [BorelSpace X] in
theorem exists_lim (D : TransferData n k X) {x : ℕ → X} {y : ℕ → X} {τ : ℕ → ℝ} {x0 : X}
    {τ0 : ℝ} (hx : ∀ j, x j ∈ D.S) (hy : ∀ j, y j ∈ D.C) (hd : ∀ j, D.d (x j) (y j) ≤ τ j)
    (hx0 : x0 ∈ D.S) (hxt : Tendsto x atTop (𝓝 x0)) (hτ : Tendsto τ atTop (𝓝 τ0)) :
    ∃ y0 ∈ D.C, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 y0) ∧
      D.d x0 y0 ≤ τ0 := by
  obtain ⟨y0, hy0, φ, hφ, hyt⟩ := D.C_compact.tendsto_subseq hy
  refine ⟨y0, hy0, φ, hφ, hyt, ?_⟩
  have hc := D.d_cont (x0, y0) ⟨hx0, hy0⟩
  have hpair : Tendsto (fun j => (x (φ j), y (φ j))) atTop (𝓝[D.S ×ˢ D.C] (x0, y0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun j => ⟨hx _, hy _⟩⟩
    exact ((hxt.comp hφ.tendsto_atTop).prodMk_nhds hyt)
  have := hc.tendsto.comp hpair
  exact le_of_tendsto_of_tendsto this (hτ.comp hφ.tendsto_atTop)
    (Eventually.of_forall fun j => hd (φ j))

theorem measurableSet_nbhd (D : TransferData n k X) {K : Set X} (hK : IsCompact K)
    (hKC : K ⊆ D.C) (τ : ℝ) : MeasurableSet (D.S ∩ nbhd D.d K τ) := by
  have : D.S ∩ nbhd D.d K τ = D.S ∩ closure (D.S ∩ nbhd D.d K τ) := by
    refine Subset.antisymm (fun x hx => ⟨hx.1, subset_closure hx⟩) ?_
    rintro x ⟨hxS, hxc⟩
    refine ⟨hxS, ?_⟩
    obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 hxc
    choose y hyK hyd using fun j => (hu j).2
    obtain ⟨y0, hy0K, φ, hφ, hyt⟩ := hK.tendsto_subseq hyK
    have hc := D.d_cont (x, y0) ⟨hxS, hKC hy0K⟩
    have hpair : Tendsto (fun j => (u (φ j), y (φ j))) atTop (𝓝[D.S ×ˢ D.C] (x, y0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun j => ⟨(hu _).1, hKC (hyK _)⟩⟩
      exact ((hut.comp hφ.tendsto_atTop).prodMk_nhds hyt)
    exact ⟨y0, hy0K, le_of_tendsto (hc.tendsto.comp hpair)
      (Eventually.of_forall fun j => hyd (φ j))⟩
  rw [this]
  exact D.S_meas.inter measurableSet_closure

omit [BorelSpace X] in
theorem iInter_nbhd_subset (D : TransferData n k X) {m : ℕ}
    {f : X → EuclideanSpace ℝ (Fin m)} (hf : ContinuousOn f D.C) (y : EuclideanSpace ℝ (Fin m))
    (τ : ℝ) :
    (⋂ i : ℕ, D.S ∩ nbhd D.d (D.C ∩ f ⁻¹' closedBall y (1 / ((i : ℝ) + 1)))
      (τ + 1 / ((i : ℝ) + 1))) ⊆ nbhd D.d (D.C ∩ f ⁻¹' {y}) τ := by
  intro x hx
  rw [mem_iInter] at hx
  have hxS : x ∈ D.S := (hx 0).1
  choose z hz hzd using fun i => (hx i).2
  have hε : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨y0, hy0, φ, hφ, hzt, hd⟩ := D.exists_lim (x := fun _ => x) (y := z)
    (τ := fun i => τ + 1 / ((i : ℝ) + 1)) (fun _ => hxS) (fun i => (hz i).1) hzd hxS
    tendsto_const_nhds (by simpa using hε.const_add τ)
  refine ⟨y0, ⟨hy0, ?_⟩, hd⟩
  have hft : Tendsto (fun j => f (z (φ j))) atTop (𝓝 (f y0)) :=
    (hf y0 hy0).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hzt, Eventually.of_forall fun j => (hz (φ j)).1⟩)
  have hft2 : Tendsto (fun j => f (z (φ j))) atTop (𝓝 y) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun j => (mem_closedBall.1 (hz (φ j)).2)) (hε.comp hφ.tendsto_atTop))
  exact tendsto_nhds_unique hft hft2

theorem nbhd_mono {α : Type*} (d : α → α → ℝ) {A B : Set α} (h : A ⊆ B) {s t : ℝ}
    (hst : s ≤ t) : nbhd d A s ⊆ nbhd d B t := by
  rintro x ⟨y, hy, hd⟩
  exact ⟨y, h hy, hd.trans hst⟩

theorem le_measure_nbhd_of_tendsto (D : TransferData n k X) {m : ℕ}
    {f : X → EuclideanSpace ℝ (Fin m)} (hf : ContinuousOn f D.C) {τm : ℝ}
    (hfin : D.μ (nbhd D.d D.C τm) ≠ ⊤) {τ : ℝ} (hτ : τ < τm) {B : ℝ≥0∞}
    {z : ℕ → EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin m)}
    (hz : Tendsto z atTop (𝓝 y))
    (hB : ∀ᶠ j in atTop, B ≤ D.μ (nbhd D.d (D.C ∩ f ⁻¹' {z j}) τ)) :
    B ≤ D.μ (nbhd D.d (D.C ∩ f ⁻¹' {y}) τ) := by
  set A : ℕ → Set X := fun i => D.S ∩ nbhd D.d (D.C ∩ f ⁻¹' closedBall y (1 / ((i : ℝ) + 1)))
    (τ + 1 / ((i : ℝ) + 1)) with hA
  have hmeasS : ∀ U, D.μ (D.S ∩ U) = D.μ U := fun U =>
    measure_congr (((ae_eq_univ.2 D.μ_compl).inter (EventuallyEq.refl _ U)).trans
      (by rw [univ_inter]))
  have hBi : ∀ i, B ≤ D.μ (A i) := by
    intro i
    have hpos : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    obtain ⟨j, hj1, hj2⟩ := (hB.and (hz.eventually (closedBall_mem_nhds y hpos))).exists
    refine hj1.trans ?_
    rw [hA]; dsimp only; rw [hmeasS]
    refine measure_mono (nbhd_mono _ ?_ (by linarith))
    rintro x ⟨hxC, hx⟩
    refine ⟨hxC, ?_⟩
    simp only [mem_preimage, mem_singleton_iff] at hx ⊢
    rw [hx]; exact mem_closedBall.2 (by simpa [dist_comm] using mem_closedBall.1 hj2)
  have hanti : Antitone A := by
    intro i j hij
    have h1 : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    exact inter_subset_inter_right _ (nbhd_mono _ (inter_subset_inter_right _
      (preimage_mono (closedBall_subset_closedBall h1))) (by linarith))
  have hmeas : ∀ i, MeasurableSet (A i) := by
    intro i
    refine D.measurableSet_nbhd ?_ inter_subset_left _
    exact D.C_compact.of_isClosed_subset (hf.preimage_isClosed_of_isClosed
      D.C_compact.isClosed isClosed_closedBall) inter_subset_left
  obtain ⟨i0, hi0⟩ : ∃ i : ℕ, τ + 1 / ((i : ℝ) + 1) ≤ τm := by
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt (sub_pos.2 hτ)
    exact ⟨i, by linarith⟩
  have hfin' : D.μ (A i0) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hfin (measure_mono ?_)
    exact inter_subset_right.trans (nbhd_mono _ inter_subset_left hi0)
  have hinter : D.μ (⋂ i, A i) = ⨅ i, D.μ (A i) :=
    hanti.measure_iInter (fun i => (hmeas i).nullMeasurableSet) ⟨i0, hfin'⟩
  calc B ≤ ⨅ i, D.μ (A i) := le_iInf hBi
    _ = D.μ (⋂ i, A i) := hinter.symm
    _ ≤ _ := measure_mono (D.iInter_nbhd_subset hf y τ)

/-! ### The core estimate -/

set_option maxHeartbeats 1000000 in
/-- **The core estimate.**  For every `η > 0` there are `θ' > 0` and `τ₀ > 0` such that for every
`θ ∈ (0, θ']` and `τ₁ > 0`, for all small enough `ε > 0`: if `g` agrees with `f ∘ H` away from the
`θ`-neighbourhood of `-e₀` and `(P, c, z)` is the output of the localization for `g` at scale `ε`,
then for all `τ ∈ [τ₁, τ₀]` the `τ`-neighbourhood of the fibre `C ∩ f⁻¹(z)` has volume at least
`(1 - η) a vol(𝕊ᵏ) v_{n-k} τ^{n-k}`. -/
theorem core (D : TransferData n k X) (hk0 : 0 < k) (hkn : k < n)
    {f : X → EuclideanSpace ℝ (Fin (n - k))} (hf : ContinuousOn f D.C) {η : ℝ} (hη : 0 < η) :
    ∃ θ' > 0, ∃ τ₀ > 0, ∀ θ, 0 < θ → θ ≤ θ' → ∀ τ₁ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ g : C(Sph n, EuclideanSpace ℝ (Fin (n - k))),
        (∀ x, d0 x ≤ Real.pi - θ → g x = f (D.H x)) →
      ∀ (ι : Finset (List Bool)) (P : List Bool → Set (Sph n)) (c : List Bool → Sph n)
        (z : EuclideanSpace ℝ (Fin (n - k))),
        (∀ w ∈ ι, g (c w) = z) → (∀ w, MeasurableSet (P w)) →
        (ι : Set (List Bool)).PairwiseDisjoint P →
        sphereMeasure n univ ≤ ∑ w ∈ ι, sphereMeasure n (P w) + ENNReal.ofReal ε →
        (∀ w ∈ ι, ∀ r : ℝ, waistProfile n (n - k) r * sphereMeasure n (P w) ≤
          sphereMeasure n univ * sphereMeasure n (P w ∩ tube {c w} (r + ε)) +
            ENNReal.ofReal ε * sphereMeasure n (P w)) →
      ∀ τ, τ₁ ≤ τ → τ ≤ τ₀ →
        ENNReal.ofReal ((1 - η) * D.a * τ ^ (n - k)) * sphereMeasure k univ *
            unitBallVol (n - k) ≤ D.μ (nbhd D.d (D.C ∩ f ⁻¹' {z}) τ) := by
  classical
  have hσ0 : sphereMeasure n univ ≠ 0 := sphereMeasure_univ_ne_zero
  have hσt : sphereMeasure n univ ≠ ⊤ := measure_ne_top _ _
  have hσpos : 0 < (sphereMeasure n univ).toReal := ENNReal.toReal_pos hσ0 hσt
  set β : ℝ := η / 4 with hβ_def
  have hβ : 0 < β := by positivity
  -- the multiplicative error `ω`
  obtain ⟨ω, ⟨hω, hω1⟩, hωf⟩ : ∃ ω : ℝ, ω ∈ Ioo 0 1 ∧
      1 - η / 2 < (1 - ω) ^ (n - k + 1) / (1 + ω) ^ (n - k) := by
    have hc : ContinuousAt (fun ω : ℝ => (1 - ω) ^ (n - k + 1) / (1 + ω) ^ (n - k)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    have h1 : ∀ᶠ ω in 𝓝 (0 : ℝ), 1 - η / 2 < (1 - ω) ^ (n - k + 1) / (1 + ω) ^ (n - k) :=
      hc.eventually (lt_mem_nhds (by simp; linarith))
    have h2 : ∀ᶠ ω in 𝓝[>] (0 : ℝ), ω ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
    exact (h2.and (h1.filter_mono nhdsWithin_le_nhds)).exists
  -- the region away from `-e₀`
  obtain ⟨θ₀, hθ₀, hbad⟩ := bad_bound hk0 hkn hβ
  set θ' : ℝ := min θ₀ 1 with hθ'_def
  have hθ' : 0 < θ' := lt_min hθ₀ one_pos
  have hθ'π : θ' < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three])
  set K' : Set ℝ := Icc 0 (Real.pi - θ' / 2) with hK'_def
  have hK'sub : K' ⊆ Ico 0 Real.pi := fun s hs => ⟨hs.1, by linarith [hs.2]⟩
  have hK'ne : K'.Nonempty := nonempty_Icc.2 (by linarith)
  have hLc : ContinuousOn D.L K' := D.L_cont.mono hK'sub
  obtain ⟨s1, hs1, hmin⟩ := isCompact_Icc.exists_isMinOn hK'ne hLc
  obtain ⟨s2, hs2, hmax⟩ := isCompact_Icc.exists_isMaxOn hK'ne hLc
  set Lmin := D.L s1 with hLmin_def
  set Lmax := D.L s2 with hLmax_def
  have hLmin : 0 < Lmin := D.L_pos s1 (hK'sub hs1)
  have hLle : ∀ s ∈ K', Lmin ≤ D.L s ∧ D.L s ≤ Lmax := fun s hs => ⟨hmin hs, hmax hs⟩
  have hLmax : 0 < Lmax := hLmin.trans_le (hLle s1 hs1).2
  obtain ⟨δu, hδu, huc⟩ : ∃ δu > 0, ∀ s ∈ K', ∀ s' ∈ K', |s - s'| ≤ δu →
      |D.L s - D.L s'| ≤ ω * Lmin := by
    have := isCompact_Icc.uniformContinuousOn_of_continuous hLc
    rw [Metric.uniformContinuousOn_iff_le] at this
    obtain ⟨δ, hδ, h⟩ := this (ω * Lmin) (by positivity)
    refine ⟨δ, hδ, fun s hs s' hs' hss' => ?_⟩
    have := h s hs s' hs' (by rwa [Real.dist_eq])
    rwa [Real.dist_eq] at this
  obtain ⟨δl, hδl, hlip⟩ := D.lip (θ' / 2) (by positivity) ω hω
  obtain ⟨r₀, hr₀, hW⟩ := W_shift hkn hω
  set rmax : ℝ := min (min δl r₀) (min δu (θ' / 2)) with hrmax_def
  have hrmax : 0 < rmax := lt_min (lt_min hδl hr₀) (lt_min hδu (by positivity))
  refine ⟨θ', hθ', (1 + ω) * Lmin * rmax, by positivity, ?_⟩
  intro θ hθ hθθ' τ₁ hτ₁
  set r₁ : ℝ := τ₁ / ((1 + ω) * Lmax) with hr₁_def
  have hr₁ : 0 < r₁ := by positivity
  have hεσ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ β * (sphereMeasure n univ).toReal :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT (mul_pos hβ hσpos)) fun ε hε => hε.2.le
  filter_upwards [hW r₁ hr₁, hbad θ' hθ' (min_le_left _ _), hεσ, self_mem_nhdsWithin]
    with ε hεW hεbad hεσ' hεpos
  intro g hg ι P c z hcz hPm hPd hcover hloc τ hτ₁τ hττ₀
  have hεpos' : (0 : ℝ) < ε := hεpos
  rcases le_or_gt 1 η with hη1 | hη1
  · have : (1 - η) * D.a * τ ^ (n - k) ≤ 0 := by
      have := D.a_pos
      have := pow_pos (hτ₁.trans_le hτ₁τ) (n - k)
      have : 0 ≤ D.a * τ ^ (n - k) := by positivity
      nlinarith
    rw [ENNReal.ofReal_of_nonpos this]; simp
  have hτpos : 0 < τ := hτ₁.trans_le hτ₁τ
  -- notation for the good pieces
  set good := ι.filter (fun w => ¬ (Real.pi - θ' < d0 (c w))) with hgood_def
  set Lw : List Bool → ℝ := fun w => D.L (d0 (c w)) with hLw_def
  set rw : List Bool → ℝ := fun w => τ / ((1 + ω) * Lw w) with hrw_def
  set T : List Bool → Set (Sph n) := fun w => tube {c w} (rw w) with hT_def
  have hgood : ∀ w ∈ good, w ∈ ι ∧ d0 (c w) ≤ Real.pi - θ' := fun w hw => by
    rw [hgood_def, Finset.mem_filter] at hw; exact ⟨hw.1, not_lt.1 hw.2⟩
  have hd0nn : ∀ x : Sph n, 0 ≤ d0 x := fun x => InnerProductGeometry.angle_nonneg _ _
  have hcK : ∀ w ∈ good, d0 (c w) ∈ K' := fun w hw =>
    ⟨hd0nn _, (hgood w hw).2.trans (by linarith)⟩
  have hLwpos : ∀ w ∈ good, 0 < Lw w := fun w hw => hLmin.trans_le (hLle _ (hcK w hw)).1
  have hrw_ge : ∀ w ∈ good, r₁ ≤ rw w := by
    intro w hw
    have h1 := (hLle _ (hcK w hw)).2
    have h2 := hLwpos w hw
    simp only [hr₁_def, hrw_def]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : τ₁ * ((1 + ω) * Lw w) ≤ τ * ((1 + ω) * Lw w) :=
      mul_le_mul_of_nonneg_right hτ₁τ (by positivity)
    have : τ * ((1 + ω) * Lw w) ≤ τ * ((1 + ω) * Lmax) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by linarith)) hτpos.le
    linarith
  have hrw_le : ∀ w ∈ good, rw w ≤ rmax := by
    intro w hw
    have h1 := (hLle _ (hcK w hw)).1
    have h2 := hLwpos w hw
    simp only [hrw_def]
    rw [div_le_iff₀ (by positivity)]
    have : (1 + ω) * Lmin * rmax ≤ (1 + ω) * Lw w * rmax :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by linarith)) hrmax.le
    nlinarith
  have hrw_pos : ∀ w ∈ good, 0 < rw w := fun w hw => hr₁.trans_le (hrw_ge w hw)
  -- the fibre and its neighbourhood
  set N := nbhd D.d (D.C ∩ f ⁻¹' {z}) τ with hN_def
  have hKc : IsCompact (D.C ∩ f ⁻¹' {z}) :=
    D.C_compact.of_isClosed_subset (hf.preimage_isClosed_of_isClosed D.C_compact.isClosed
      isClosed_singleton) inter_subset_left
  have hA : MeasurableSet (D.S ∩ N) := D.measurableSet_nbhd hKc inter_subset_left τ
  -- Claim A: points of the small balls around good centers
  have claimA : ∀ w ∈ good, ∀ x ∈ T w, D.H x ∈ D.S ∩ N ∧
      (1 - ω) * Lw w ≤ D.L (d0 x) := by
    intro w hw x hx
    obtain ⟨y, hy, hxy⟩ := hx
    rw [mem_singleton_iff] at hy
    subst hy
    have hcw := hgood w hw
    have hrmaxle := hrw_le w hw
    have h1 : rmax ≤ δl := (min_le_left _ _).trans (min_le_left _ _)
    have h3 : rmax ≤ δu := (min_le_right _ _).trans (min_le_left _ _)
    have h4 : rmax ≤ θ' / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hd0c : d0 (c w) ≤ Real.pi - θ' / 2 := hcw.2.trans (by linarith)
    have hxy' : geoDist (c w) x ≤ rw w := by rwa [geoDist_comm]
    have hl := hlip (c w) x hd0c (hxy'.trans (hrmaxle.trans h1))
    have hdist : D.d (D.H x) (D.H (c w)) ≤ τ := by
      rw [D.d_symm]
      refine hl.trans ?_
      have := hLwpos w hw
      calc (1 + ω) * D.L (d0 (c w)) * geoDist (c w) x ≤ (1 + ω) * Lw w * rw w :=
            mul_le_mul_of_nonneg_left hxy' (by positivity)
        _ = τ := by simp only [hrw_def]; field_simp
    have htri1 : d0 x ≤ geoDist x (c w) + d0 (c w) := geoDist_triangle _ _ _
    have htri2 : d0 (c w) ≤ geoDist (c w) x + d0 x := geoDist_triangle _ _ _
    rw [geoDist_comm] at htri2
    have hd0x : d0 x ≤ Real.pi - θ' / 2 := by linarith
    have hHc : D.H (c w) ∈ D.C := D.H_mem (c w) (by linarith)
    have hfz : f (D.H (c w)) = z := by
      rw [← hg (c w) (hcw.2.trans (by linarith)), hcz w hcw.1]
    refine ⟨⟨D.C_sub (D.H_mem x (by linarith)), D.H (c w), ⟨hHc, hfz⟩, hdist⟩, ?_⟩
    have hxK : d0 x ∈ K' := ⟨hd0nn x, hd0x⟩
    have habs : |D.L (d0 x) - D.L (d0 (c w))| ≤ ω * Lmin :=
      huc _ hxK _ (hcK w hw) (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩)
    have h5 := (hLle _ (hcK w hw)).1
    have h6 := (abs_sub_le_iff.1 habs).2
    have h7 : ω * Lmin ≤ ω * D.L (d0 (c w)) := mul_le_mul_of_nonneg_left h5 hω.le
    show (1 - ω) * D.L (d0 (c w)) ≤ D.L (d0 x)
    linarith
  -- Claim B: the local estimate at radius `rw w`
  have claimB : ∀ w ∈ good, ENNReal.ofReal ((1 - ω) * rw w ^ (n - k)) * sphereMeasure k univ *
      unitBallVol (n - k) * sphereMeasure n (P w) ≤
        sphereMeasure n univ * sphereMeasure n (P w ∩ T w) := by
    intro w hw
    have h1 := hloc w (hgood w hw).1 (rw w - ε)
    rw [sub_add_cancel] at h1
    have h2 := hεW (rw w) (hrw_ge w hw) ((hrw_le w hw).trans
      ((min_le_left _ _).trans (min_le_right _ _)))
    have h3 := (mul_le_mul_left h2 (sphereMeasure n (P w))).trans h1
    rw [add_mul] at h3
    exact ENNReal.le_of_add_le_add_right
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h3
  -- the integral estimate
  have hmeasT : ∀ w, MeasurableSet (P w ∩ T w) := fun w =>
    (hPm w).inter (isClosed_tube isClosed_singleton _).measurableSet
  have hdisj : (good : Set (List Bool)).PairwiseDisjoint fun w => P w ∩ T w :=
    (hPd.subset (Finset.coe_subset.2 (Finset.filter_subset _ _))).mono fun w => inter_subset_left
  have hsum : ∑ w ∈ good, ENNReal.ofReal (D.a * ((1 - ω) * Lw w) ^ (n - k)) *
      sphereMeasure n (P w ∩ T w) ≤ D.μ N := by
    calc ∑ w ∈ good, ENNReal.ofReal (D.a * ((1 - ω) * Lw w) ^ (n - k)) *
          sphereMeasure n (P w ∩ T w)
        = ∑ w ∈ good, ∫⁻ _ in P w ∩ T w,
            ENNReal.ofReal (D.a * ((1 - ω) * Lw w) ^ (n - k)) ∂(sphereMeasure n) := by
          simp only [setLIntegral_const]
      _ ≤ ∑ w ∈ good, ∫⁻ x in P w ∩ T w, (D.S ∩ N).indicator 1 (D.H x) *
            ENNReal.ofReal (D.a * D.L (d0 x) ^ (n - k)) ∂(sphereMeasure n) := by
          refine Finset.sum_le_sum fun w hw => setLIntegral_mono' (hmeasT w) fun x hx => ?_
          obtain ⟨hHx, hL⟩ := claimA w hw x hx.2
          rw [indicator_of_mem hHx, Pi.one_apply, one_mul]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ D.a_pos.le)
          exact pow_le_pow_left₀ (mul_nonneg (by linarith) (hLwpos w hw).le) hL _
      _ = ∫⁻ x in ⋃ w ∈ good, P w ∩ T w, (D.S ∩ N).indicator 1 (D.H x) *
            ENNReal.ofReal (D.a * D.L (d0 x) ^ (n - k)) ∂(sphereMeasure n) :=
          (lintegral_biUnion_finset hdisj (fun w _ => hmeasT w) _).symm
      _ ≤ ∫⁻ x, (D.S ∩ N).indicator 1 (D.H x) *
            ENNReal.ofReal (D.a * D.L (d0 x) ^ (n - k)) ∂(sphereMeasure n) :=
          setLIntegral_le_lintegral _ _
      _ ≤ D.μ (D.S ∩ N) := D.jac _ hA
      _ ≤ D.μ N := measure_mono inter_subset_right
  -- the total volume of the good pieces
  set G := ∑ w ∈ good, sphereMeasure n (P w) with hG_def
  have hGt : G ≠ ⊤ := ENNReal.sum_ne_top.2 fun w _ => measure_ne_top _ _
  have hGlow : ENNReal.ofReal (1 - 2 * β) * sphereMeasure n univ ≤ G := by
    have hsplit := Finset.sum_filter_add_sum_filter_not ι
      (fun w => Real.pi - θ' < d0 (c w)) fun w => sphereMeasure n (P w)
    have hb := hεbad ι P c hPm hPd hloc
    have hεle : ENNReal.ofReal ε ≤ ENNReal.ofReal β * sphereMeasure n univ := by
      rw [← ENNReal.ofReal_toReal hσt, ← ENNReal.ofReal_mul hβ.le]
      exact ENNReal.ofReal_le_ofReal hεσ'
    have h1 : sphereMeasure n univ ≤ ENNReal.ofReal β * sphereMeasure n univ + G +
        ENNReal.ofReal β * sphereMeasure n univ := by
      calc sphereMeasure n univ ≤ ∑ w ∈ ι, sphereMeasure n (P w) + ENNReal.ofReal ε := hcover
        _ = _ + G + ENNReal.ofReal ε := by rw [← hsplit]
        _ ≤ _ := add_le_add (add_le_add hb le_rfl) hεle
    have hbt : ENNReal.ofReal β * sphereMeasure n univ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hσt
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hbt, hGt⟩, hbt⟩) h1
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hbt, hGt⟩) hbt, ENNReal.toReal_add hbt hGt,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ.le] at h2
    rw [← ENNReal.ofReal_toReal hσt, ← ENNReal.ofReal_mul (by linarith),
      ENNReal.ofReal_le_iff_le_toReal hGt]
    linarith
  -- combine
  set K : ℝ := D.a * ((1 - ω) ^ (n - k + 1) / (1 + ω) ^ (n - k)) * τ ^ (n - k) with hK_def
  have hKnn : 0 ≤ K := mul_nonneg (mul_nonneg D.a_pos.le (div_nonneg (pow_nonneg (by linarith) _)
    (pow_nonneg (by linarith) _))) (pow_nonneg hτpos.le _)
  have hpiece : ∀ w ∈ good, ENNReal.ofReal K * sphereMeasure k univ * unitBallVol (n - k) *
      sphereMeasure n (P w) ≤ ENNReal.ofReal (D.a * ((1 - ω) * Lw w) ^ (n - k)) *
        (sphereMeasure n univ * sphereMeasure n (P w ∩ T w)) := by
    intro w hw
    have hLw := hLwpos w hw
    have heq : K = D.a * ((1 - ω) * Lw w) ^ (n - k) * ((1 - ω) * rw w ^ (n - k)) := by
      have h1 : (1 + ω) ≠ 0 := by linarith
      have h2 : Lw w ≠ 0 := hLw.ne'
      simp only [hK_def, hrw_def]
      rw [div_pow, mul_pow, mul_pow, pow_succ]
      field_simp
    have hnn : 0 ≤ D.a * ((1 - ω) * Lw w) ^ (n - k) :=
      mul_nonneg D.a_pos.le (pow_nonneg (mul_nonneg (by linarith) hLw.le) _)
    rw [heq, ENNReal.ofReal_mul hnn]
    calc ENNReal.ofReal (D.a * ((1 - ω) * Lw w) ^ (n - k)) *
          ENNReal.ofReal ((1 - ω) * rw w ^ (n - k)) * sphereMeasure k univ *
          unitBallVol (n - k) * sphereMeasure n (P w)
        = ENNReal.ofReal (D.a * ((1 - ω) * Lw w) ^ (n - k)) *
          (ENNReal.ofReal ((1 - ω) * rw w ^ (n - k)) * sphereMeasure k univ *
          unitBallVol (n - k) * sphereMeasure n (P w)) := by ring
      _ ≤ _ := mul_le_mul' le_rfl (claimB w hw)
  have htot : ENNReal.ofReal K * sphereMeasure k univ * unitBallVol (n - k) * G ≤
      sphereMeasure n univ * D.μ N := by
    calc ENNReal.ofReal K * sphereMeasure k univ * unitBallVol (n - k) * G
        = ∑ w ∈ good, ENNReal.ofReal K * sphereMeasure k univ * unitBallVol (n - k) *
            sphereMeasure n (P w) := by rw [hG_def, Finset.mul_sum]
      _ ≤ ∑ w ∈ good, ENNReal.ofReal (D.a * ((1 - ω) * Lw w) ^ (n - k)) *
            (sphereMeasure n univ * sphereMeasure n (P w ∩ T w)) := Finset.sum_le_sum hpiece
      _ = sphereMeasure n univ * ∑ w ∈ good, ENNReal.ofReal (D.a * ((1 - ω) * Lw w) ^ (n - k)) *
            sphereMeasure n (P w ∩ T w) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by ring
      _ ≤ _ := mul_le_mul' le_rfl hsum
  have hfin : (1 - η) * D.a * τ ^ (n - k) ≤ K * (1 - 2 * β) := by
    have ha := D.a_pos
    have hτm := pow_pos hτpos (n - k)
    have h1 : (1 - η) ≤ ((1 - ω) ^ (n - k + 1) / (1 + ω) ^ (n - k)) * (1 - 2 * β) := by
      have : 0 ≤ 1 - 2 * β := by rw [hβ_def]; linarith
      nlinarith
    calc (1 - η) * D.a * τ ^ (n - k) = D.a * τ ^ (n - k) * (1 - η) := by ring
      _ ≤ D.a * τ ^ (n - k) * (((1 - ω) ^ (n - k + 1) / (1 + ω) ^ (n - k)) * (1 - 2 * β)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = K * (1 - 2 * β) := by rw [hK_def]; ring
  rw [← ENNReal.mul_le_mul_iff_right hσ0 hσt]
  calc sphereMeasure n univ * (ENNReal.ofReal ((1 - η) * D.a * τ ^ (n - k)) *
        sphereMeasure k univ * unitBallVol (n - k))
      ≤ sphereMeasure n univ * (ENNReal.ofReal (K * (1 - 2 * β)) * sphereMeasure k univ *
        unitBallVol (n - k)) := by gcongr
    _ = ENNReal.ofReal K * sphereMeasure k univ * unitBallVol (n - k) *
        (ENNReal.ofReal (1 - 2 * β) * sphereMeasure n univ) := by
        rw [ENNReal.ofReal_mul hKnn]; ring
    _ ≤ ENNReal.ofReal K * sphereMeasure k univ * unitBallVol (n - k) * G := by gcongr
    _ ≤ _ := htot

/-! ### The main theorem -/

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem continuous_d0 : Continuous (d0 (n := n)) := by
  unfold d0
  simp only [geoDist_eq_arccos]
  fun_prop

omit [BorelSpace X] in
theorem exists_extension (D : TransferData n k X) {m : ℕ} {f : X → EuclideanSpace ℝ (Fin m)}
    (hf : ContinuousOn f D.C) {θ : ℝ} (hθ : 0 < θ) :
    ∃ g : C(Sph n, EuclideanSpace ℝ (Fin m)), ∀ x, d0 x ≤ Real.pi - θ → g x = f (D.H x) := by
  set K : Set (Sph n) := {x | d0 x ≤ Real.pi - θ}
  have hK : IsClosed K := isClosed_le continuous_d0 continuous_const
  have hc : ContinuousOn (f ∘ D.H) K :=
    hf.comp (D.H_cont θ hθ) fun x hx => D.H_mem x (by have : d0 x ≤ _ := hx; linarith)
  let F : C(K, EuclideanSpace ℝ (Fin m)) := ⟨fun x => f (D.H x.1), hc.restrict⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hK F
  refine ⟨g, fun x hx => ?_⟩
  have h1 : g.restrict K ⟨x, hx⟩ = F ⟨x, hx⟩ := by rw [hg]
  exact h1

/-- **The transferred waist inequality.**  For every `f : X → ℝ^{n-k}` continuous on `C`
(`0 < k < n`) some fibre `C ∩ f⁻¹(y)` has lower `k`-dimensional Minkowski content at least
`a · vol(𝕊ᵏ)`. -/
theorem waist (D : TransferData n k X) (hk0 : 0 < k) (hkn : k < n)
    (f : X → EuclideanSpace ℝ (Fin (n - k))) (hf : ContinuousOn f D.C) :
    ∃ y, ENNReal.ofReal D.a * sphereMeasure k univ ≤
      lowerMink D.μ D.d n k (D.C ∩ f ⁻¹' {y}) := by
  obtain ⟨τm, hτm, hfin⟩ := D.fin
  have hm0 : 0 < n - k := by omega
  have hmn : n - k < n := by omega
  have hσk0 : sphereMeasure k univ ≠ 0 := sphereMeasure_univ_ne_zero
  have hσkt : sphereMeasure k univ ≠ ⊤ := measure_ne_top _ _
  have hv0 : unitBallVol (n - k) ≠ 0 :=
    (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin (n - k))) one_pos).ne'
  have hvt : unitBallVol (n - k) ≠ ⊤ := measure_ball_lt_top.ne
  choose θ' hθ' τ₀ hτ₀ hC using fun j : ℕ =>
    D.core hk0 hkn hf (η := 1 / ((j : ℝ) + 2)) (by positivity)
  set θs : ℕ → ℝ := fun j => (Finset.range (j + 1)).inf' (by simp) θ' with hθs_def
  have hθs_pos : ∀ j, 0 < θs j := fun j => by
    simp only [hθs_def]; rw [Finset.lt_inf'_iff]; intro i _; exact hθ' i
  have hθs_le : ∀ j, ∀ i ≤ j, θs j ≤ θ' i := fun j i hi =>
    Finset.inf'_le _ (Finset.mem_range.2 (by omega))
  set τ₁ : ℕ → ℝ := fun j => τ₀ 0 / ((j : ℝ) + 1) with hτ₁_def
  have hτ₁pos : ∀ j, 0 < τ₁ j := fun j => div_pos (hτ₀ 0) (by positivity)
  have hτ₁le : ∀ j, τ₁ j ≤ τ₀ 0 := fun j =>
    div_le_self (hτ₀ 0).le (by have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith)
  have hτ₁t : Tendsto τ₁ atTop (𝓝 0) := by
    have h0 : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have := h0.const_mul (τ₀ 0)
    rw [mul_zero] at this
    refine this.congr fun j => ?_
    show _ = τ₀ 0 / ((j : ℝ) + 1)
    ring
  have step : ∀ j, ∃ z : EuclideanSpace ℝ (Fin (n - k)), ∀ i ≤ j, ∀ τ, τ₁ j ≤ τ → τ ≤ τ₀ i →
      ENNReal.ofReal ((1 - 1 / ((i : ℝ) + 2)) * D.a * τ ^ (n - k)) * sphereMeasure k univ *
        unitBallVol (n - k) ≤ D.μ (nbhd D.d (D.C ∩ f ⁻¹' {z}) τ) := by
    intro j
    have hev := (Filter.eventually_all_finset (Finset.range (j + 1))).2 fun i hi =>
      hC i (θs j) (hθs_pos j) (hθs_le j i (by simpa [Nat.lt_succ_iff] using hi)) (τ₁ j)
        (hτ₁pos j)
    obtain ⟨ε, hε, hεpos⟩ := (hev.and self_mem_nhdsWithin).exists
    obtain ⟨g, hg⟩ := D.exists_extension hf (hθs_pos j)
    obtain ⟨ι, P, c, z, h1, h2, h3, h4, h5⟩ := exists_pieces hm0 hmn g hεpos
    exact ⟨z, fun i hi τ hτ1 hτ2 =>
      hε i (Finset.mem_range.2 (by omega)) g hg ι P c z h1 h2 h3 h4 h5 τ hτ1 hτ2⟩
  choose z hz using step
  have hzmem : ∀ j, z j ∈ f '' D.C := by
    intro j
    have h := hz j 0 (Nat.zero_le j) (τ₀ 0) (hτ₁le j) le_rfl
    have hpos : 0 < ENNReal.ofReal ((1 - 1 / (((0 : ℕ) : ℝ) + 2)) * D.a * τ₀ 0 ^ (n - k)) *
        sphereMeasure k univ * unitBallVol (n - k) := by
      refine ENNReal.mul_pos (ENNReal.mul_pos ?_ hσk0).ne' hv0
      refine (ENNReal.ofReal_pos.2 ?_).ne'
      have := D.a_pos
      have := pow_pos (hτ₀ 0) (n - k)
      norm_num; positivity
    by_contra hne
    have hempty : D.C ∩ f ⁻¹' {z j} = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false,
        not_and]
      exact fun hx hfx => hne ⟨x, hx, hfx⟩
    have : nbhd D.d (D.C ∩ f ⁻¹' {z j}) (τ₀ 0) = ∅ := by
      rw [hempty]; ext x; simp [nbhd]
    rw [this, measure_empty] at h
    exact absurd (lt_of_lt_of_le hpos h) (lt_irrefl _)
  obtain ⟨y, -, φ, hφ, hzt⟩ := (D.C_compact.image_of_continuousOn hf).tendsto_subseq hzmem
  refine ⟨y, ?_⟩
  have key : ∀ i, ∀ τ, 0 < τ → τ < min (τ₀ i) τm →
      ENNReal.ofReal ((1 - 1 / ((i : ℝ) + 2)) * D.a * τ ^ (n - k)) * sphereMeasure k univ *
        unitBallVol (n - k) ≤ D.μ (nbhd D.d (D.C ∩ f ⁻¹' {y}) τ) := by
    intro i τ hτ hτ'
    refine D.le_measure_nbhd_of_tendsto hf hfin (lt_of_lt_of_le hτ' (min_le_right _ _)) hzt ?_
    have h1 : ∀ᶠ j in atTop, i ≤ φ j := hφ.tendsto_atTop.eventually_ge_atTop i
    have h2 : ∀ᶠ j in atTop, τ₁ (φ j) ≤ τ := (hτ₁t.comp hφ.tendsto_atTop).eventually (ge_mem_nhds hτ)
    filter_upwards [h1, h2] with j hj1 hj2
    exact hz (φ j) i hj1 τ hj2 (hτ'.le.trans (min_le_left _ _))
  have hmink : ∀ i : ℕ, ENNReal.ofReal ((1 - 1 / ((i : ℝ) + 2)) * D.a) * sphereMeasure k univ ≤
      lowerMink D.μ D.d n k (D.C ∩ f ⁻¹' {y}) := by
    intro i
    unfold lowerMink
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min (hτ₀ i) hτm)] with τ hτ
    unfold minkRatio
    have hc0 : unitBallVol (n - k) * ENNReal.ofReal τ ^ (n - k) ≠ 0 :=
      mul_ne_zero hv0 (pow_ne_zero _ (ENNReal.ofReal_pos.2 hτ.1).ne')
    have hct : unitBallVol (n - k) * ENNReal.ofReal τ ^ (n - k) ≠ ⊤ :=
      ENNReal.mul_ne_top hvt (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hct)]
    have hnn : 0 ≤ (1 - 1 / ((i : ℝ) + 2)) * D.a := by
      have := D.a_pos
      have : 1 / ((i : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ i := i.cast_nonneg; linarith
      nlinarith
    calc ENNReal.ofReal ((1 - 1 / ((i : ℝ) + 2)) * D.a) * sphereMeasure k univ *
          (unitBallVol (n - k) * ENNReal.ofReal τ ^ (n - k))
        = ENNReal.ofReal ((1 - 1 / ((i : ℝ) + 2)) * D.a * τ ^ (n - k)) * sphereMeasure k univ *
            unitBallVol (n - k) := by
          rw [ENNReal.ofReal_mul hnn, ENNReal.ofReal_pow hτ.1.le]; ring
      _ ≤ _ := key i τ hτ.1 hτ.2
  have hlim : Tendsto (fun i : ℕ => ENNReal.ofReal ((1 - 1 / ((i : ℝ) + 2)) * D.a) *
      sphereMeasure k univ) atTop (𝓝 (ENNReal.ofReal D.a * sphereMeasure k univ)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inr hσkt)
    refine ENNReal.tendsto_ofReal ?_
    have h1 : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have := h0.comp (tendsto_add_atTop_nat 1)
      refine this.congr fun i => ?_
      simp only [Function.comp, Nat.cast_add, Nat.cast_one]; ring_nf
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).mul_const D.a
  exact le_of_tendsto' hlim hmink

end TransferData

end BallWaist
