module

public import RequestProject.Klartag.GaussPeak

/-!
# The flat density of a convex body

The uniform probability density `flatDens K = vol(K)⁻¹ · 𝟙_K` of a convex body `K ⊂ ℝⁿ` is not
continuous, but it has all the properties used by the localization step `prop42_pieces`:

* it is measurable and log-concave (`measurable_flatDens`, `logConcave_flatDens`), and
  `∫ flatDens K = 1` (`lintegral_flatDens`);
* `φ^δ = supB (flatDens K) δ` is measurable and integrable (`measurable_supB_flatDens`,
  `lintegral_supB_flatDens_lt_top`);
* Klartag's smoothing estimate `∫_A φ^δ ≤ ε + ∫_A φ_δ` holds for small `δ` (`flatDens_smoothing`),
  because the boundary of a convex body is Lebesgue-null;
* **the local mass lower bound** (`peakProperty_flat`): it has the peak property with the profile
  `flatI ℓ D r = min(1, r/D)^ℓ / 2`, `D ≥ diam K`.  For a log-concave weight `g` on an
  `ℓ`-dimensional affine subspace, supported in a set of diameter `≤ D`, a point `s₀` where `g` is
  at least half of its supremum satisfies `∫_{B(s₀, r)} g ≥ (r/D)^ℓ/2 · ∫ g` (`peak_of_bdd`):
  this is the homothety `s ↦ s₀ + (r/D)(s - s₀)` argument (`lintegral_comp_homothety`,
  `half_le_logConcave_homothety`).
-/

@[expose] public section

noncomputable section

namespace Klartag

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

variable {n : ℕ}

/-- The flat (uniform) probability density of `K`: `vol(K)⁻¹` on `K`, `0` outside. -/
def flatDens (K : Set (EE n)) : EE n → ℝ := K.indicator fun _ => (volume K).toReal⁻¹

/-- The peak profile of flat densities: `flatI ℓ D r = min(1, r/D)^ℓ / 2` for `r ≥ 0`
(and `0` for `r ≤ 0`). -/
def flatI (ℓ : ℕ) (D r : ℝ) : ℝ := min 1 (max 0 (r / D)) ^ ℓ / 2

theorem flatI_le_one (ℓ : ℕ) (D r : ℝ) : flatI ℓ D r ≤ 1 := by
  have h0 : 0 ≤ min 1 (max 0 (r / D)) := le_min zero_le_one (le_max_left _ _)
  have : min 1 (max 0 (r / D)) ^ ℓ ≤ 1 := pow_le_one₀ h0 (min_le_left _ _)
  unfold flatI; linarith

theorem flatI_nonneg (ℓ : ℕ) (D r : ℝ) : 0 ≤ flatI ℓ D r := by
  have h0 : 0 ≤ min 1 (max 0 (r / D)) := le_min zero_le_one (le_max_left _ _)
  unfold flatI; positivity

theorem flatI_mono (ℓ : ℕ) {D : ℝ} (hD : 0 < D) {a b : ℝ} (hab : a ≤ b) :
    flatI ℓ D a ≤ flatI ℓ D b := by
  have h0 : 0 ≤ min 1 (max 0 (a / D)) := le_min zero_le_one (le_max_left _ _)
  have h1 : min 1 (max 0 (a / D)) ≤ min 1 (max 0 (b / D)) :=
    min_le_min le_rfl (max_le_max le_rfl (div_le_div_of_nonneg_right hab hD.le))
  unfold flatI
  gcongr

theorem flatI_of_le {ℓ : ℕ} {D r : ℝ} (hD : 0 < D) (hr : 0 ≤ r) (hrD : r ≤ D) :
    flatI ℓ D r = (r / D) ^ ℓ / 2 := by
  rw [flatI, max_eq_right (div_nonneg hr hD.le), min_eq_right ((div_le_one hD).2 hrD)]

theorem flatI_pos (ℓ : ℕ) {D r : ℝ} (hD : 0 < D) (hr : 0 < r) : 0 < flatI ℓ D r := by
  have : 0 < min 1 (max 0 (r / D)) :=
    lt_min one_pos (lt_max_of_lt_right (div_pos hr hD))
  unfold flatI; positivity

/-! ### Change of variables under a homothety and the peak lemma -/

/-- `∫ F(s₀ + t(u - s₀)) du = t^{-ℓ} ∫ F` on `ℝˡ`. -/
theorem lintegral_comp_homothety {ℓ : ℕ} (s₀ : EE ℓ) {t : ℝ} (ht : 0 < t) (F : EE ℓ → ℝ≥0∞) :
    ∫⁻ u, F ((1 - t) • s₀ + t • u) = ENNReal.ofReal (t ^ ℓ)⁻¹ * ∫⁻ s, F s := by
  have h1 : ∫⁻ u, F ((1 - t) • s₀ + t • u) =
      ∫⁻ u, (fun w => F (w + (1 - t) • s₀)) (MeasurableEquiv.smul₀ t ht.ne' u) := by
    congr 1; funext u; rw [add_comm]; rfl
  rw [h1, ← lintegral_map_equiv (fun w => F (w + (1 - t) • s₀)) (MeasurableEquiv.smul₀ t ht.ne')]
  have h2 : Measure.map (MeasurableEquiv.smul₀ t ht.ne' : EE ℓ → EE ℓ) volume =
      ENNReal.ofReal (|t ^ ℓ|⁻¹) • (volume : Measure (EE ℓ)) := by
    have := Measure.map_addHaar_smul (volume : Measure (EE ℓ)) ht.ne'
    simpa [finrank_euclideanSpace] using this
  rw [h2, lintegral_smul_measure, lintegral_add_right_eq_self, abs_of_pos (pow_pos ht ℓ),
    smul_eq_mul]

/-- If `g` is log-concave and `g(s₀) > M/2 ≥ sup g / 2`, then `g(s₀ + t(s - s₀)) ≥ g(s)/2` for
`0 < t ≤ 1`. -/
theorem half_le_logConcave_homothety {V : Type*} [AddCommGroup V] [Module ℝ V] {g : V → ℝ}
    (hg0 : ∀ s, 0 ≤ g s) (hgl : LogConcave g) {M : ℝ} (hM : ∀ s, g s ≤ M) {s₀ : V}
    (hs₀ : M / 2 < g s₀) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (s : V) :
    g s / 2 ≤ g ((1 - t) • s₀ + t • s) := by
  rcases ht1.lt_or_eq with ht1 | rfl
  · have h1 := hgl s₀ s t ht0 ht1
    have hs : g s / 2 ≤ g s₀ := by linarith [hM s]
    have h2 : (g s / 2) ^ (1 - t) ≤ g s₀ ^ (1 - t) :=
      Real.rpow_le_rpow (by linarith [hg0 s]) hs (by linarith)
    have h3 : (g s / 2) ^ (1 - t) * g s ^ t = (1 / 2) ^ (1 - t) * g s := by
      rw [Real.div_rpow (hg0 s) (by norm_num), Real.div_rpow (by norm_num) (by norm_num),
        Real.one_rpow]
      rw [div_mul_eq_mul_div, ← Real.rpow_add' (hg0 s) (by norm_num), sub_add_cancel,
        Real.rpow_one]
      ring
    have h4 : (1 / 2 : ℝ) ≤ (1 / 2) ^ (1 - t) := by
      calc (1 / 2 : ℝ) = (1 / 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 2) ^ (1 - t) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    calc g s / 2 = (1 / 2) * g s := by ring
      _ ≤ (1 / 2) ^ (1 - t) * g s := mul_le_mul_of_nonneg_right h4 (hg0 s)
      _ = (g s / 2) ^ (1 - t) * g s ^ t := h3.symm
      _ ≤ g s₀ ^ (1 - t) * g s ^ t :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (hg0 s) _)
      _ ≤ _ := h1
  · simp only [sub_self, zero_smul, one_smul, zero_add]
    linarith [hg0 s]

/-- **The peak lemma for weights of bounded support.**  A bounded log-concave weight `g ≥ 0` on
`ℝˡ` whose support has diameter `≤ D` has a point `s₀` with
`∫_{B(s₀, r)} g ≥ min(1, r/D)^ℓ / 2 · ∫ g` for all `r ≥ 0`. -/
theorem peak_of_bdd {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {D : ℝ} (hD : 0 < D) {g : EE ℓ → ℝ}
    (hg0 : ∀ s, 0 ≤ g s) (hgl : LogConcave g) (hgB : BddAbove (range g))
    (hgD : ∀ s s', 0 < g s → 0 < g s' → dist s s' ≤ D)
    (hpos : 0 < ∫⁻ s, ENNReal.ofReal (g s)) :
    ∃ s₀ : EE ℓ, ∀ r : ℝ, 0 ≤ r →
      ENNReal.ofReal (flatI ℓ D r) * ∫⁻ s, ENNReal.ofReal (g s) ≤
        ∫⁻ s in closedBall s₀ r, ENNReal.ofReal (g s) := by
  obtain ⟨s₁, hs₁⟩ : ∃ s, 0 < g s := by
    by_contra h
    push_neg at h
    have : (fun s => ENNReal.ofReal (g s)) = 0 := funext fun s => ENNReal.ofReal_of_nonpos (h s)
    rw [this, lintegral_zero_fun] at hpos
    exact lt_irrefl _ hpos
  set G : EE ℓ → ℝ≥0∞ := fun s => ENNReal.ofReal (g s) with hG
  set M := sSup (range g)
  have hM : ∀ s, g s ≤ M := fun s => le_csSup hgB ⟨s, rfl⟩
  have hM0 : 0 < M := hs₁.trans_le (hM s₁)
  obtain ⟨_, ⟨s₀, rfl⟩, hs₀⟩ := exists_lt_of_lt_csSup (range_nonempty g) (half_lt_self hM0)
  have hs₀p : 0 < g s₀ := by linarith
  have hsupp : ∀ s, s ∉ closedBall s₀ D → G s = 0 := by
    intro s hs
    rw [mem_closedBall, not_le] at hs
    refine ENNReal.ofReal_of_nonpos (not_lt.1 fun h => ?_)
    exact absurd (hgD s s₀ h hs₀p) (not_le.2 hs)
  refine ⟨s₀, fun r hr => ?_⟩
  rcases le_or_gt D r with hDr | hrD
  · have hsub : Function.support G ⊆ closedBall s₀ r := by
      intro s hs
      by_contra h
      exact hs (hsupp s fun h' => h (closedBall_subset_closedBall hDr h'))
    rw [setLIntegral_eq_of_support_subset hsub]
    calc ENNReal.ofReal (flatI ℓ D r) * ∫⁻ s, G s ≤ 1 * ∫⁻ s, G s := by
          gcongr; exact ENNReal.ofReal_le_one.2 (flatI_le_one ℓ D r)
      _ = _ := one_mul _
  rcases hr.eq_or_lt with rfl | hr0
  · simp [flatI, zero_pow (by omega : ℓ ≠ 0)]
  set t := r / D with ht
  have ht0 : 0 < t := div_pos hr0 hD
  have ht1 : t < 1 := (div_lt_one hD).2 hrD
  have hI : flatI ℓ D r = t ^ ℓ / 2 := flatI_of_le hD hr hrD.le
  have hcv := lintegral_comp_homothety s₀ ht0 ((closedBall s₀ r).indicator G)
  have hpow : 0 < t ^ ℓ := pow_pos ht0 ℓ
  have hkey : ∀ u, ENNReal.ofReal (1 / 2) * G u ≤
      (closedBall s₀ r).indicator G ((1 - t) • s₀ + t • u) := by
    intro u
    by_cases hu : u ∈ closedBall s₀ D
    · have hmem : (1 - t) • s₀ + t • u ∈ closedBall s₀ r := by
        rw [mem_closedBall, dist_eq_norm]
        have : (1 - t) • s₀ + t • u - s₀ = t • (u - s₀) := by
          simp only [sub_smul, one_smul, smul_sub]; abel
        rw [this, norm_smul, Real.norm_of_nonneg ht0.le, ← dist_eq_norm]
        calc t * dist u s₀ ≤ t * D := by gcongr; exact mem_closedBall.1 hu
          _ = r := by rw [ht]; field_simp
      rw [indicator_of_mem hmem, hG, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := half_le_logConcave_homothety hg0 hgl hM hs₀ ht0 ht1.le u
      linarith
    · rw [hsupp u hu, mul_zero]; exact zero_le _
  calc ENNReal.ofReal (flatI ℓ D r) * ∫⁻ s, G s
      = ENNReal.ofReal (t ^ ℓ) * (ENNReal.ofReal (1 / 2) * ∫⁻ s, G s) := by
        rw [hI, ← mul_assoc, ← ENNReal.ofReal_mul hpow.le]; ring_nf
    _ = ENNReal.ofReal (t ^ ℓ) * ∫⁻ u, ENNReal.ofReal (1 / 2) * G u := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (t ^ ℓ) * ∫⁻ u, (closedBall s₀ r).indicator G ((1 - t) • s₀ + t • u) := by
        gcongr with u; exact hkey u
    _ = ∫⁻ s, (closedBall s₀ r).indicator G s := by
        rw [hcv, ← mul_assoc, ← ENNReal.ofReal_mul hpow.le, mul_inv_cancel₀ hpow.ne',
          ENNReal.ofReal_one, one_mul]
    _ = ∫⁻ s in closedBall s₀ r, G s := lintegral_indicator measurableSet_closedBall _

/-! ### Basic properties of the flat density -/

theorem flatDens_nonneg (K : Set (EE n)) (x : EE n) : 0 ≤ flatDens K x :=
  indicator_nonneg (fun _ _ => inv_nonneg.2 ENNReal.toReal_nonneg) x

theorem flatDens_le (K : Set (EE n)) (x : EE n) : flatDens K x ≤ (volume K).toReal⁻¹ :=
  indicator_le_self' (fun _ _ => inv_nonneg.2 ENNReal.toReal_nonneg) x

theorem measurable_flatDens {K : Set (EE n)} (hK : MeasurableSet K) : Measurable (flatDens K) :=
  measurable_const.indicator hK

theorem logConcave_flatDens {K : Set (EE n)} (hKv : Convex ℝ K) : LogConcave (flatDens K) := by
  intro x y l hl0 hl1
  by_cases hx : x ∈ K
  · by_cases hy : y ∈ K
    · have hxy : (1 - l) • x + l • y ∈ K := hKv hx hy (by linarith) hl0.le (by ring)
      simp only [flatDens, indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hxy]
      rw [← Real.rpow_add' (inv_nonneg.2 ENNReal.toReal_nonneg) (by norm_num), sub_add_cancel,
        Real.rpow_one]
    · simp only [flatDens, indicator_of_notMem hy, Real.zero_rpow hl0.ne', mul_zero]
      exact flatDens_nonneg K _
  · simp only [flatDens, indicator_of_notMem hx, Real.zero_rpow (by linarith : (1 - l) ≠ 0),
      zero_mul]
    exact flatDens_nonneg K _

theorem lintegral_flatDens {K : Set (EE n)} (hKm : MeasurableSet K) (h0 : volume K ≠ 0)
    (htop : volume K ≠ ⊤) : ∫⁻ x, ENNReal.ofReal (flatDens K x) = 1 := by
  have : (fun x => ENNReal.ofReal (flatDens K x)) =
      K.indicator fun _ => ENNReal.ofReal (volume K).toReal⁻¹ := by
    funext x; by_cases hx : x ∈ K <;> simp [flatDens, hx]
  rw [this, lintegral_indicator hKm, setLIntegral_const,
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos h0 htop), ENNReal.ofReal_toReal htop,
    ENNReal.inv_mul_cancel h0 htop]

theorem supB_flatDens_le (K : Set (EE n)) (δ : ℝ) (x : EE n) :
    supB (flatDens K) δ x ≤
      (cthickening δ K).indicator (fun _ => ENNReal.ofReal (volume K).toReal⁻¹) x := by
  refine iSup₂_le fun y hy => ?_
  by_cases hyK : y ∈ K
  · have hx : x ∈ cthickening δ K :=
      mem_cthickening_of_dist_le x y δ K hyK (by rw [dist_comm]; exact mem_closedBall.1 hy)
    rw [indicator_of_mem hx]; exact ENNReal.ofReal_le_ofReal (flatDens_le K y)
  · simp [flatDens, hyK]

theorem supB_flatDens_le_const (K : Set (EE n)) (δ : ℝ) (x : EE n) :
    supB (flatDens K) δ x ≤ ENNReal.ofReal (volume K).toReal⁻¹ :=
  iSup₂_le fun y _ => ENNReal.ofReal_le_ofReal (flatDens_le K y)

theorem supB_flatDens_eq {K : Set (EE n)} (hKc : IsCompact K) {δ : ℝ} (hδ : 0 ≤ δ) :
    supB (flatDens K) δ =
      (cthickening δ K).indicator (fun _ => ENNReal.ofReal (volume K).toReal⁻¹) := by
  funext x
  refine le_antisymm (supB_flatDens_le K δ x) ?_
  by_cases hx : x ∈ cthickening δ K
  · rw [indicator_of_mem hx]
    rw [hKc.cthickening_eq_biUnion_closedBall hδ, mem_iUnion₂] at hx
    obtain ⟨y, hyK, hxy⟩ := hx
    calc ENNReal.ofReal (volume K).toReal⁻¹ = ENNReal.ofReal (flatDens K y) := by
          simp [flatDens, hyK]
      _ ≤ _ := le_supB (by rw [dist_comm]; exact mem_closedBall.1 hxy)
  · rw [indicator_of_notMem hx]; exact zero_le _

theorem measurable_supB_flatDens {K : Set (EE n)} (hKc : IsCompact K) (δ : ℝ) :
    Measurable (supB (flatDens K) δ) := by
  rcases lt_or_ge δ 0 with hδ | hδ
  · have : supB (flatDens K) δ = fun _ => 0 := by
      funext x
      refine le_antisymm (iSup₂_le fun y hy => ?_) (zero_le _)
      rw [closedBall_eq_empty.2 hδ] at hy
      exact absurd hy (notMem_empty y)
    rw [this]; exact measurable_const
  · rw [supB_flatDens_eq hKc hδ]
    exact measurable_const.indicator isClosed_cthickening.measurableSet

theorem lintegral_supB_flatDens_lt_top {K : Set (EE n)} (hKc : IsCompact K) (δ : ℝ) :
    ∫⁻ x, supB (flatDens K) δ x < ⊤ := by
  calc ∫⁻ x, supB (flatDens K) δ x ≤ ∫⁻ x, (cthickening δ K).indicator
        (fun _ => ENNReal.ofReal (volume K).toReal⁻¹) x :=
        lintegral_mono fun x => supB_flatDens_le K δ x
    _ = ENNReal.ofReal (volume K).toReal⁻¹ * volume (cthickening δ K) := by
        rw [lintegral_indicator isClosed_cthickening.measurableSet, setLIntegral_const]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKc.cthickening.measure_lt_top

/-! ### Smoothing -/

/-- The set of points `x` with `B(x, δ) ⊆ K`. -/
theorem isClosed_setOf_closedBall_add_mem {K : Set (EE n)} (hK : IsClosed K) (δ : ℝ) :
    IsClosed {x : EE n | ∀ v ∈ closedBall (0 : EE n) δ, x + v ∈ K} := by
  have : {x : EE n | ∀ v ∈ closedBall (0 : EE n) δ, x + v ∈ K} =
      ⋂ v ∈ closedBall (0 : EE n) δ, (fun x => x + v) ⁻¹' K := by
    ext x; simp
  rw [this]
  exact isClosed_biInter fun v _ => hK.preimage (continuous_id.add continuous_const)

theorem supB_le_infB_add_flatDens (K : Set (EE n)) {δ : ℝ} (x : EE n) :
    supB (flatDens K) δ x ≤ infB (flatDens K) δ x +
      (cthickening δ K \ {x | ∀ v ∈ closedBall (0 : EE n) δ, x + v ∈ K}).indicator
        (fun _ => ENNReal.ofReal (volume K).toReal⁻¹) x := by
  by_cases hin : ∀ v ∈ closedBall (0 : EE n) δ, x + v ∈ K
  · refine le_add_right ((supB_flatDens_le_const K δ x).trans ?_)
    rw [infB_eq]
    exact le_iInf₂ fun v hv => by simp [flatDens, hin v hv]
  · by_cases hx : x ∈ cthickening δ K
    · rw [indicator_of_mem
        (s := cthickening δ K \ {x | ∀ v ∈ closedBall (0 : EE n) δ, x + v ∈ K}) ⟨hx, hin⟩]
      exact le_add_left (supB_flatDens_le_const K δ x)
    · have h := supB_flatDens_le K δ x
      rw [indicator_of_notMem hx] at h
      rw [nonpos_iff_eq_zero.1 h]; exact zero_le _

/-- **Klartag's smoothing lemma for the flat density** of a compact convex set. -/
theorem flatDens_smoothing {K : Set (EE n)} (hKc : IsCompact K) (hKv : Convex ℝ K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ ∈ Ioo 0 ε, ∀ A : Set (EE n),
      ∫⁻ x in A, supB (flatDens K) δ x ≤ ENNReal.ofReal ε + ∫⁻ x in A, infB (flatDens K) δ x := by
  set C := ENNReal.ofReal (volume K).toReal⁻¹ with hC_def
  set S : ℝ → Set (EE n) := fun δ =>
    cthickening δ K \ {x | ∀ v ∈ closedBall (0 : EE n) δ, x + v ∈ K} with hS_def
  have hSm : ∀ δ, MeasurableSet (S δ) := fun δ =>
    isClosed_cthickening.measurableSet.diff
      (isClosed_setOf_closedBall_add_mem hKc.isClosed δ).measurableSet
  have hSmono : ∀ δ δ', δ ≤ δ' → S δ ⊆ S δ' := by
    intro δ δ' h x ⟨hx1, hx2⟩
    refine ⟨cthickening_mono h K hx1, fun hx => hx2 fun v hv => hx v ?_⟩
    exact closedBall_subset_closedBall h hv
  set u : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hu
  have hu0 : ∀ k, 0 < u k := fun k => by positivity
  have hlim : Tendsto (fun k : ℕ => volume (S (u k))) atTop (𝓝 0) := by
    have hanti : Antitone fun k => S (u k) := by
      intro i j hij
      refine hSmono _ _ ?_
      simp only [hu]
      gcongr
    have hfin : volume (S (u 0)) ≠ ⊤ :=
      ne_top_of_le_ne_top (hKc.cthickening (r := u 0)).measure_lt_top.ne
        (measure_mono diff_subset)
    have h := tendsto_measure_iInter_atTop (μ := volume) (fun k => (hSm (u k)).nullMeasurableSet)
      hanti ⟨0, hfin⟩
    have hsub : ⋂ k, S (u k) ⊆ frontier K := by
      intro x hx
      rw [mem_iInter] at hx
      refine ⟨?_, fun hxi => ?_⟩
      · rw [closure_eq_iInter_cthickening, mem_iInter₂]
        intro δ hδ
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
        exact cthickening_mono hk.le K (hx k).1
      · obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hxi
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hρ
        refine (hx k).2 fun v hv => interior_subset (hball ?_)
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        rw [mem_closedBall, dist_zero_right] at hv
        exact hv.trans_lt hk
    rwa [measure_mono_null hsub (Convex.addHaar_frontier volume hKv)] at h
  have hCt : C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hlim' : Tendsto (fun k : ℕ => C * volume (S (u k))) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hlim (Or.inr hCt)
  obtain ⟨k, hk⟩ := (hlim'.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  set δ := min (u k) (ε / 2) with hδ_def
  have hδ0 : 0 < δ := lt_min (hu0 k) (half_pos hε)
  refine ⟨δ, ⟨hδ0, (min_le_right _ _).trans_lt (half_lt_self hε)⟩, fun A => ?_⟩
  calc ∫⁻ x in A, supB (flatDens K) δ x
      ≤ ∫⁻ x in A, (infB (flatDens K) δ x + (S δ).indicator (fun _ => C) x) :=
        lintegral_mono fun x => supB_le_infB_add_flatDens K x
    _ = (∫⁻ x in A, infB (flatDens K) δ x) + ∫⁻ x in A, (S δ).indicator (fun _ => C) x :=
        lintegral_add_right _ (measurable_const.indicator (hSm δ))
    _ ≤ (∫⁻ x in A, infB (flatDens K) δ x) + C * volume (S (u k)) := by
        rw [lintegral_indicator (hSm δ), setLIntegral_const]
        gcongr
        · exact Measure.restrict_le_self
        · exact hSmono _ _ (min_le_left _ _)
    _ ≤ (∫⁻ x in A, infB (flatDens K) δ x) + ENNReal.ofReal ε := by gcongr
    _ = ENNReal.ofReal ε + ∫⁻ x in A, infB (flatDens K) δ x := add_comm _ _

/-! ### The peak property (local mass lower bound) -/

theorem LogConcave.comp_affineIsometry {ℓ : ℕ} {φ : EE n → ℝ} (hφ : LogConcave φ)
    (e : EE ℓ →ᵃⁱ[ℝ] EE n) : LogConcave fun s => φ (e s) := by
  intro x y l hl0 hl1
  have h : e ((1 - l) • x + l • y) = (1 - l) • e x + l • e y := by
    have := e.toAffineMap.apply_lineMap x y l
    simpa [AffineMap.lineMap_apply_module] using this
  simp only [h]
  exact hφ (e x) (e y) l hl0 hl1

/-- **Local mass lower bound for flat measures.**  The flat density of a compact convex set of
diameter `≤ D` has the peak property with profile `flatI ℓ D r = min(1, r/D)^ℓ / 2`: every
log-concave weight `ψ` on an affine `ℓ`-plane `E` has a point `s₀ ∈ E` with
`∫_{B(s₀, r)} 𝟙_K ψ ≥ min(1, r/D)^ℓ / 2 · ∫ 𝟙_K ψ`. -/
theorem peakProperty_flat {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {K : Set (EE n)} (hKc : IsCompact K)
    (hKv : Convex ℝ K) {D : ℝ} (hD : 0 < D) (hKD : diam K ≤ D) :
    PeakProperty (flatDens K) ℓ (flatI ℓ D) := by
  intro e ψ hψ0 hψl hψu hψb hpos _
  obtain ⟨B, hB⟩ : ∃ B, ∀ s, ψ s ≤ B := by
    rcases (Function.support ψ).eq_empty_or_nonempty with h | h
    · refine ⟨0, fun s => ?_⟩
      have : s ∉ Function.support ψ := by rw [h]; exact notMem_empty s
      rw [Function.notMem_support.1 this]
    · obtain ⟨s₁, -, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn (f := ψ) h.closure
        hψb.isCompact_closure (hψu.upperSemicontinuousOn _)
      refine ⟨ψ s₁, fun s => ?_⟩
      by_cases hs : s ∈ Function.support ψ
      · exact hmax (subset_closure hs)
      · rw [Function.notMem_support.1 hs]; exact hψ0 s₁
  have hg0 : ∀ s, 0 ≤ flatDens K (e s) * ψ s := fun s => mul_nonneg (flatDens_nonneg K _) (hψ0 s)
  have hgl : LogConcave fun s => flatDens K (e s) * ψ s :=
    LogConcave.mul' (fun s => flatDens_nonneg K _)
      ((logConcave_flatDens hKv).comp_affineIsometry e) hψ0 hψl
  have hgB : BddAbove (range fun s => flatDens K (e s) * ψ s) := by
    refine ⟨(volume K).toReal⁻¹ * max B 0, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact mul_le_mul (flatDens_le K _) ((hB s).trans (le_max_left _ _)) (hψ0 s)
      (inv_nonneg.2 ENNReal.toReal_nonneg)
  have hmem : ∀ s, 0 < flatDens K (e s) * ψ s → e s ∈ K := by
    intro s hs
    by_contra h
    simp [flatDens, h] at hs
  have hgD : ∀ s s', 0 < flatDens K (e s) * ψ s → 0 < flatDens K (e s') * ψ s' →
      dist s s' ≤ D := by
    intro s s' hs hs'
    rw [← e.dist_map]
    exact (dist_le_diam_of_mem hKc.isBounded (hmem s hs) (hmem s' hs')).trans hKD
  exact peak_of_bdd hℓ hD hg0 hgl hgB hgD hpos

end Klartag
