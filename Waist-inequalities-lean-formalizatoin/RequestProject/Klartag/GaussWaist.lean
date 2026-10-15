module

public import RequestProject.Klartag.Prop42
public import RequestProject.Klartag.GaussPeak

/-!
# Klartag's Theorem 4.1 and the Gaussian waist inequality

* `waist_of_peak` (**Theorem 4.1**, `V` the unit ball): a continuous log-concave probability
  density with the `(B, ℓ, I)`-peak property satisfies the waist inequality
  `μ(f⁻¹(t) + rB) ≥ I(r)`.
* `gaussian_waist'` : the Gaussian waist inequality (Theorem 1.1, via Theorem 5.2).
-/

@[expose] public section

noncomputable section

namespace Klartag

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal Pointwise

variable {n : ℕ}

theorem add_closedBall_eq_infDist {A : Set (EE n)} (hA : IsClosed A) (hne : A.Nonempty) {r : ℝ} :
    A + closedBall 0 r = {x | infDist x A ≤ r} := by
  ext x; constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    calc infDist (a + b) A ≤ dist (a + b) a := infDist_le_dist_of_mem ha
      _ = ‖b‖ := by simp [dist_eq_norm]
      _ ≤ r := by simpa using hb
  · intro hx
    obtain ⟨y, hy, hxy⟩ := hA.exists_infDist_eq_dist hne x
    refine ⟨y, hy, x - y, ?_, add_sub_cancel y x⟩
    simp only [mem_closedBall, dist_zero_right, ← dist_eq_norm]
    rw [← hxy]; exact hx

theorem le_measure_add_closedBall {μ : Measure (EE n)} [IsFiniteMeasure μ] {A : Set (EE n)}
    (hA : IsClosed A) {r : ℝ} {c : ℝ≥0∞}
    (h : ∀ δ : ℝ, 0 < δ → c ≤ μ (A + closedBall 0 (r + δ))) : c ≤ μ (A + closedBall 0 r) := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simpa using h 1 one_pos
  have hs : ∀ k : ℕ, A + closedBall 0 (r + 1 / ((k : ℝ) + 1)) =
      {x | infDist x A ≤ r + 1 / ((k : ℝ) + 1)} := fun k => add_closedBall_eq_infDist hA hne
  have hI : {x | infDist x A ≤ r} = ⋂ k : ℕ, {x | infDist x A ≤ r + 1 / ((k : ℝ) + 1)} := by
    ext x; simp only [mem_setOf_eq, mem_iInter]; constructor
    · intro hx k
      have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · intro hx
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      linarith [hx k]
  rw [add_closedBall_eq_infDist hA hne, hI]
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (s := fun k : ℕ => {x | infDist x A ≤ r + 1 / ((k : ℝ) + 1)})
    (fun k => (isClosed_le (continuous_infDist_pt A) continuous_const).measurableSet.nullMeasurableSet)
    ?_ ⟨0, measure_ne_top _ _⟩
  · refine ge_of_tendsto' ht fun k => ?_
    simp only [Function.comp]; rw [← hs k]; exact h _ (by positivity)
  · intro i j hij x hx
    simp only [mem_setOf_eq] at hx ⊢
    have : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by
      gcongr
    linarith

theorem exists_eps_approx {I : ℝ → ℝ} (hIc : Continuous I) (k : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ε < 1 / ((k : ℝ) + 2) ∧
      ∀ r ∈ Icc (1 / ((k : ℝ) + 1)) ((k : ℝ) + 1), I r - 1 / ((k : ℝ) + 1) ≤ I (r - ε) - 4 * ε := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have huc := (isCompact_Icc (a := (-1 : ℝ)) (b := (k : ℝ) + 2)).uniformContinuousOn_of_continuous
    hIc.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨d, hd, hdI⟩ := huc (1 / (2 * ((k : ℝ) + 1))) (by positivity)
  refine ⟨min (d / 2) (1 / (8 * ((k : ℝ) + 2))), by positivity, ?_, ?_, ?_⟩
  · have : 1 / (8 * ((k : ℝ) + 2)) ≤ 1 / 8 := by
      gcongr; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    linarith [min_le_right (d / 2) (1 / (8 * ((k : ℝ) + 2)))]
  · have : 1 / (8 * ((k : ℝ) + 2)) < 1 / ((k : ℝ) + 2) := by
      gcongr; linarith
    linarith [min_le_right (d / 2) (1 / (8 * ((k : ℝ) + 2)))]
  · intro r hr
    set ε := min (d / 2) (1 / (8 * ((k : ℝ) + 2)))
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 / (8 * ((k : ℝ) + 2)) := min_le_right _ _
    have hε2 : ε ≤ d / 2 := min_le_left _ _
    have h8 : 1 / (8 * ((k : ℝ) + 2)) ≤ 1 / (8 * ((k : ℝ) + 1)) := by gcongr; linarith
    have hr0 : 0 ≤ r := le_trans (by positivity) hr.1
    have hεle : ε ≤ 1 := by
      have : 1 / (8 * ((k : ℝ) + 1)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      linarith
    have := hdI r ⟨by linarith, by linarith [hr.2]⟩ (r - ε) ⟨by linarith, by linarith [hr.2]⟩
      (by rw [Real.dist_eq, show r - (r - ε) = ε by ring, abs_of_pos hε0]; linarith)
    rw [Real.dist_eq] at this
    have h4 : 4 * ε ≤ 1 / (2 * ((k : ℝ) + 1)) := by
      have : 1 / (2 * ((k : ℝ) + 1)) = 4 * (1 / (8 * ((k : ℝ) + 1))) := by field_simp; ring
      linarith
    have hsplit : 1 / ((k : ℝ) + 1) = 2 * (1 / (2 * ((k : ℝ) + 1))) := by field_simp
    linarith [abs_lt.1 this]

/-- Theorem 4.1 for bounded `f`. -/
theorem waist_of_peak_bdd {ℓ : ℕ} (hℓn : ℓ < n) {φ : EE n → ℝ} (hφc : Continuous φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφl : LogConcave φ) (hφ1 : ∫⁻ x, ENNReal.ofReal (φ x) = 1)
    (hdom : ∫⁻ x, supB φ 1 x < ⊤) {I : ℝ → ℝ} (hIc : Continuous I)
    (hI1 : ∀ r, I r ≤ 1) (hpeak : PeakProperty φ ℓ I) (f : EE n → EE ℓ) (hf : Continuous f)
    {M : ℝ} (hfb : ∀ x, ‖f x‖ ≤ M) :
    ∃ t : EE ℓ, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (I r) ≤
        volume.withDensity (fun x => ENNReal.ofReal (φ x)) (f ⁻¹' {t} + closedBall 0 r) := by
  set μ := volume.withDensity (fun x => ENNReal.ofReal (φ x)) with hμ
  haveI : IsFiniteMeasure μ := ⟨by
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hφ1]
    exact ENNReal.one_lt_top⟩
  -- Step 1: approximate centers `t_k`.
  have hstep : ∀ k : ℕ, ∃ t : EE ℓ, t ∈ closedBall (0 : EE ℓ) M ∧
      ∀ r ∈ Ioo (1 / ((k : ℝ) + 1)) ((k : ℝ) + 1),
        ENNReal.ofReal (I r - 1 / ((k : ℝ) + 1)) ≤ μ (f ⁻¹' {t} + closedBall 0 r) := by
    intro k
    obtain ⟨ε, hε0, hε2, hεk, hεI⟩ := exists_eps_approx hIc k
    obtain ⟨t₀, ht₀⟩ := prop42 hℓn hφc hφ0 hφl hφ1 hdom hI1 hpeak f hf ⟨M, hfb⟩ hε0 hε2
    have hk1 : 1 / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) := by gcongr; linarith
    have hin : ∀ r ∈ Ioo (1 / ((k : ℝ) + 1)) ((k : ℝ) + 1), r ∈ Ioo ε (1 / ε) := by
      intro r hr
      refine ⟨by linarith [hr.1], lt_trans hr.2 ?_⟩
      rw [lt_one_div (by positivity) hε0]
      calc ε < 1 / ((k : ℝ) + 2) := hεk
        _ < 1 / ((k : ℝ) + 1) := hk1
    have hbound : ∀ r ∈ Ioo (1 / ((k : ℝ) + 1)) ((k : ℝ) + 1),
        ENNReal.ofReal (I r - 1 / ((k : ℝ) + 1)) ≤ μ (f ⁻¹' {t₀} + closedBall 0 r) := fun r hr =>
      (ENNReal.ofReal_le_ofReal (hεI r ⟨hr.1.le, hr.2.le⟩)).trans (ht₀ r (hin r hr))
    by_cases hex : ∃ x, f x = t₀
    · obtain ⟨x, rfl⟩ := hex
      exact ⟨f x, by simpa using hfb x, hbound⟩
    · have hempty : f ⁻¹' {t₀} = ∅ := by
        ext x; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        exact fun h => hex ⟨x, h⟩
      refine ⟨f 0, by simpa using hfb 0, fun r hr => ?_⟩
      have := hbound r hr
      rw [hempty, Set.empty_add, measure_empty] at this
      exact this.trans (zero_le _)
  choose tk htkM htk using hstep
  obtain ⟨t, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_bounded isBounded_closedBall htkM
  refine ⟨t, fun r hr => ?_⟩
  have hA : IsClosed (f ⁻¹' {t}) := isClosed_singleton.preimage hf
  refine le_measure_add_closedBall hA fun δ hδ => ?_
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  set e : ℝ := (η : ℝ) / 2 with he
  have he0 : 0 < e := by positivity
  have hηe : ENNReal.ofReal e + ENNReal.ofReal e = (η : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_add he0.le he0.le, show e + e = (η : ℝ) by rw [he]; ring,
      ENNReal.ofReal_coe_nnreal]
  -- a large ball carrying almost all the mass
  have hR : ∃ R0 : ℝ, μ (closedBall (0 : EE n) R0)ᶜ < ENNReal.ofReal e := by
    have ht := tendsto_measure_iInter_atTop (μ := μ)
      (s := fun k : ℕ => (closedBall (0 : EE n) k)ᶜ)
      (fun k => measurableSet_closedBall.compl.nullMeasurableSet)
      (fun i j hij => compl_subset_compl.2 (closedBall_subset_closedBall (by exact_mod_cast hij)))
      ⟨0, measure_ne_top _ _⟩
    have hempty : ⋂ k : ℕ, (closedBall (0 : EE n) k)ᶜ = ∅ := by
      ext x
      simp only [mem_iInter, mem_compl_iff, mem_closedBall, dist_zero_right, not_le,
        mem_empty_iff_false, iff_false, not_forall, not_lt]
      obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
      exact ⟨k, hk⟩
    rw [hempty, measure_empty] at ht
    obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 he0))).exists
    exact ⟨k, hk⟩
  obtain ⟨R0, hR0⟩ := hR
  set R := R0 + r
  -- the preimages `f⁻¹(t_m)` inside `RBⁿ` are close to `f⁻¹(t)`
  have h825 : ∃ ρ > 0, ∀ x ∈ closedBall (0 : EE n) R, dist (f x) t < ρ →
      x ∈ f ⁻¹' {t} + closedBall 0 δ := by
    set K := closedBall (0 : EE n) R \ (f ⁻¹' {t} + ball 0 δ)
    have hKc : IsCompact K :=
      (isCompact_closedBall _ _).diff (isOpen_ball.add_left)
    have hsub : f ⁻¹' {t} + ball (0 : EE n) δ ⊆ f ⁻¹' {t} + closedBall 0 δ :=
      Set.add_subset_add_left ball_subset_closedBall
    rcases K.eq_empty_or_nonempty with hK | hK
    · refine ⟨1, one_pos, fun x hx _ => hsub ?_⟩
      by_contra hn
      have : x ∈ K := ⟨hx, hn⟩
      rw [hK] at this; exact this
    · obtain ⟨x₀, hx₀, hmin⟩ := hKc.exists_isMinOn hK
        (hf.dist continuous_const).continuousOn
      have hpos : 0 < dist (f x₀) t := by
        refine dist_pos.2 fun h => hx₀.2 ⟨x₀, h, 0, by simpa using hδ, add_zero _⟩
      refine ⟨dist (f x₀) t, hpos, fun x hx hd => hsub ?_⟩
      by_contra hn
      exact absurd (hmin ⟨hx, hn⟩) (not_le.2 hd)
  obtain ⟨ρ, hρ, hρx⟩ := h825
  -- choose a good index
  have hev1 : ∀ᶠ m : ℕ in Filter.atTop, r ∈ Ioo (1 / ((m : ℝ) + 1)) ((m : ℝ) + 1) ∧
      1 / ((m : ℝ) + 1) < e := by
    obtain ⟨m₁, hm₁⟩ := exists_nat_one_div_lt hr
    obtain ⟨m₂, hm₂⟩ := exists_nat_one_div_lt he0
    obtain ⟨m₃, hm₃⟩ := exists_nat_ge r
    filter_upwards [Filter.eventually_ge_atTop (max m₁ (max m₂ m₃))] with m hm
    have h1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
    have h2 : m₂ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
    have h3 : m₃ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
    have hm1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) := by gcongr
    have hm2 : 1 / ((m : ℝ) + 1) ≤ 1 / ((m₂ : ℝ) + 1) := by gcongr
    have hm3 : (m₃ : ℝ) ≤ m := by exact_mod_cast h3
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have hev2 : ∀ᶠ k : ℕ in Filter.atTop, dist (tk (ψ k)) t < ρ :=
    (Metric.tendsto_nhds.1 hlim) ρ hρ
  obtain ⟨k, ⟨hkr, hke⟩, hkd⟩ := ((hψ.tendsto_atTop.eventually hev1).and hev2).exists
  set m := ψ k
  -- the estimate
  have hcover : f ⁻¹' {tk m} + closedBall 0 r ⊆
      (f ⁻¹' {t} + closedBall 0 (r + δ)) ∪ (closedBall (0 : EE n) R0)ᶜ := by
    rintro y ⟨a, ha, b, hb, rfl⟩
    by_cases hy : a + b ∈ closedBall (0 : EE n) R0
    · left
      have hbr : ‖b‖ ≤ r := by simpa using hb
      have haR : a ∈ closedBall (0 : EE n) R := by
        simp only [mem_closedBall, dist_zero_right] at hy ⊢
        calc ‖a‖ = ‖(a + b) - b‖ := by rw [add_sub_cancel_right]
          _ ≤ ‖a + b‖ + ‖b‖ := norm_sub_le _ _
          _ ≤ R0 + r := add_le_add hy hbr
      have hfa : f a = tk m := ha
      obtain ⟨a', ha', b', hb', rfl⟩ := hρx a haR (by rw [hfa]; exact hkd)
      refine ⟨a', ha', b' + b, ?_, (add_assoc _ _ _).symm⟩
      simp only [mem_closedBall, dist_zero_right] at hb' ⊢
      calc ‖b' + b‖ ≤ ‖b'‖ + ‖b‖ := norm_add_le _ _
        _ ≤ δ + r := add_le_add hb' hbr
        _ = r + δ := add_comm _ _
    · right; exact hy
  have h1 := htk m r hkr
  have h2 : μ (f ⁻¹' {tk m} + closedBall 0 r) ≤
      μ (f ⁻¹' {t} + closedBall 0 (r + δ)) + ENNReal.ofReal e :=
    (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add le_rfl hR0.le))
  calc ENNReal.ofReal (I r) = ENNReal.ofReal ((I r - 1 / ((m : ℝ) + 1)) + 1 / ((m : ℝ) + 1)) := by
        rw [sub_add_cancel]
    _ ≤ ENNReal.ofReal (I r - 1 / ((m : ℝ) + 1)) + ENNReal.ofReal (1 / ((m : ℝ) + 1)) :=
        ENNReal.ofReal_add_le
    _ ≤ (μ (f ⁻¹' {t} + closedBall 0 (r + δ)) + ENNReal.ofReal e) + ENNReal.ofReal e :=
        add_le_add (h1.trans h2) (ENNReal.ofReal_le_ofReal hke.le)
    _ = μ (f ⁻¹' {t} + closedBall 0 (r + δ)) + η := by rw [add_assoc, hηe]

/-- The bounded injective map `y ↦ y / (1 + |y|)`. -/
def squash (y : EE ℓ) : EE ℓ := (1 + ‖y‖)⁻¹ • y

theorem continuous_squash {ℓ : ℕ} : Continuous (squash (ℓ := ℓ)) :=
  ((continuous_const.add continuous_norm).inv₀ fun y =>
    (by positivity : (0 : ℝ) < 1 + ‖y‖).ne').smul continuous_id

theorem norm_squash_le {ℓ : ℕ} (y : EE ℓ) : ‖squash y‖ ≤ 1 := by
  rw [squash, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
  linarith

theorem squash_injective {ℓ : ℕ} : Function.Injective (squash (ℓ := ℓ)) := by
  intro y z h
  have hn : ‖y‖ / (1 + ‖y‖) = ‖z‖ / (1 + ‖z‖) := by
    have := congrArg norm h
    simp only [squash, norm_smul, Real.norm_eq_abs] at this
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)] at this
    rw [div_eq_inv_mul, div_eq_inv_mul]; exact this
  have hyz : ‖y‖ = ‖z‖ := by
    rw [div_eq_div_iff (by positivity) (by positivity)] at hn
    linarith
  have h2 := congrArg (fun v => (1 + ‖y‖) • v) h
  simp only [squash, smul_smul] at h2
  rw [hyz, mul_inv_cancel₀ (by positivity), one_smul, one_smul] at h2
  exact h2

/-- **Klartag's Theorem 4.1** (with `V = Bⁿ`, for `1 ≤ ℓ < n`). -/
theorem waist_of_peak {ℓ : ℕ} (hℓn : ℓ < n) {φ : EE n → ℝ} (hφc : Continuous φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφl : LogConcave φ) (hφ1 : ∫⁻ x, ENNReal.ofReal (φ x) = 1)
    (hdom : ∫⁻ x, supB φ 1 x < ⊤) {I : ℝ → ℝ} (hIc : Continuous I)
    (hI1 : ∀ r, I r ≤ 1) (hpeak : PeakProperty φ ℓ I) (f : EE n → EE ℓ) (hf : Continuous f) :
    ∃ t : EE ℓ, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (I r) ≤
        volume.withDensity (fun x => ENNReal.ofReal (φ x)) (f ⁻¹' {t} + closedBall 0 r) := by
  obtain ⟨t', ht'⟩ := waist_of_peak_bdd hℓn hφc hφ0 hφl hφ1 hdom hIc hI1 hpeak
    (squash ∘ f) (continuous_squash.comp hf) (fun x => norm_squash_le (f x))
  by_cases hex : ∃ s, squash s = t'
  · obtain ⟨s, rfl⟩ := hex
    refine ⟨s, fun r hr => ?_⟩
    have hpre : (squash ∘ f) ⁻¹' {squash s} = f ⁻¹' {s} := by
      ext x; simp [squash_injective.eq_iff]
    simpa [hpre] using ht' r hr
  · have hempty : (squash ∘ f) ⁻¹' {t'} = ∅ := by
      ext x; simp only [mem_preimage, Function.comp, mem_singleton_iff, mem_empty_iff_false,
        iff_false]
      exact fun h => hex ⟨f x, h⟩
    refine ⟨0, fun r hr => ?_⟩
    have := ht' r hr
    rw [hempty, Set.empty_add, measure_empty] at this
    exact this.trans (zero_le _)

/-- **The Gaussian waist inequality.** -/
theorem gaussian_waist' {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n) (f : EE n → EE ℓ)
    (hf : Continuous f) :
    ∃ t : EE ℓ, ∀ r : ℝ, 0 < r →
      gaussMeasure ℓ (closedBall 0 r) ≤ gaussMeasure n (f ⁻¹' {t} + closedBall 0 r) := by
  rcases lt_or_eq_of_le hℓn with hlt | heq
  · obtain ⟨t, ht⟩ := waist_of_peak hlt (continuous_gaussDens n)
      (fun x => (gaussDens_pos n x).le) (logConcave_gaussDens n) (lintegral_gaussDens n)
      (lintegral_supB_gaussDens_lt_top n) (continuous_gaussI hℓ)
      (gaussI_le_one ℓ) (peakProperty_gauss hℓ) f hf
    exact ⟨t, fun r hr => by rw [← ofReal_gaussI]; exact ht r hr⟩
  · subst heq
    refine ⟨f 0, fun r _ => measure_mono ?_⟩
    intro x hx
    exact ⟨0, rfl, x, hx, zero_add x⟩

end Klartag
