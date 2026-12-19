module

public import RequestProject.Klartag.Prop42
public import RequestProject.Klartag.FlatDensity
public import RequestProject.Klartag.GaussWaist

/-!
# A lower bound for the unnormalized Hausdorff measure of a fibre (flat measure on a convex body)

Let `K ⊂ ℝⁿ` be a convex body and `f : K → ℝˡ` continuous, `1 ≤ ℓ < n`.  We prove that some fibre
satisfies `μH[n - ℓ] (K ∩ f⁻¹(y)) ≥ c(n, ℓ, K) > 0` (`hausdorffMeasure_fiber_lower_bound`), where
`μH[d]` (`MeasureTheory.Measure.hausdorffMeasure d`) denotes Mathlib's unnormalized `d`-dimensional
Hausdorff measure (defined via `∑ (ediam Sᵢ) ^ d` without the unit-ball normalization factor
`ω_d / 2^d`).

The proof reuses the localization step of the waist inequality (`prop42_pieces`, i.e. Klartag's
corrected form of the pancake localization of Gromov–Memarian) for the flat density
`flatDens K` (`FlatDensity.lean`), and replaces the neighbourhood (tube) estimate of `prop42` by a
Frostman-type argument:

1. **center measures** (`centerMeasure`): the localization gives pieces `T w` with centers
   `c w`, all in one fibre `f⁻¹(z)`; put an atom of mass `∫_{T w} φ_δ` at each center;
2. **local mass lower bound**: by the peak property of the flat density (`peakProperty_flat`)
   every center satisfies `(r/D)^ℓ/2 · mass(T w) ≲ vol(T w ∩ B(c w, r))`;
3. **Frostman bound at a finite stage** (`centerMeasure_closedBall_le`): if `c w ∈ B(x, r)` then
   `B(c w, r) ⊆ B(x, 2r)`, and the pieces are disjoint, so
   `(r/D)^ℓ · ν_j(B(x,r)) ≲ vol(B(x, 2r)) ≲ rⁿ`;
4. **limit** (`exists_fiber_measure_flat`): the normalized center measures are supported in a fixed
   compact set, hence (Prokhorov, `isCompact_closure_of_isTightMeasureSet`) a subsequence converges
   weakly to a probability measure `ν`; by the portmanteau theorem for open sets
   (`ProbabilityMeasure.le_liminf_measure_open_of_tendsto`) `ν` is carried by one fibre
   `K ∩ f⁻¹(y)` and satisfies `ν(B(x, r)) ≤ C r^{n-ℓ}`;
5. **diameter bound and mass distribution principle** (`fiber_measure_ediam_le`,
   `le_hausdorffMeasure`): `ν(A) ≤ C' (diam A)^{n-ℓ}`, hence `C'⁻¹ ν ≤ μH[n-ℓ]` and
   `μH[n-ℓ](K ∩ f⁻¹(y)) ≥ C'⁻¹`.

The measures `μ` of the localization are not exact needle measures: they are restrictions of the
(smoothed) density to the pieces of finite constrained partitions, and the centers are chosen by
the continuous selection of `euclid_centers`.  There is no measure on a space of "derived measures"
in the formalization, so the push-forward approach `ν = c_♯ Π` is replaced by weak limits of the
finite atomic center measures.
-/

@[expose] public section

noncomputable section

namespace Klartag

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

variable {n : ℕ}

/-! ### Center measures of a localization -/

/-- The atomic measure with an atom of mass `wt w` at each center `c w`, `w ∈ H`. -/
def centerMeasure (H : Finset (List Bool)) (c : List Bool → EE n) (wt : List Bool → ℝ≥0∞) :
    Measure (EE n) :=
  ∑ w ∈ H, wt w • Measure.dirac (c w)

theorem centerMeasure_apply (H : Finset (List Bool)) (c : List Bool → EE n)
    (wt : List Bool → ℝ≥0∞) {S : Set (EE n)} (hS : MeasurableSet S) :
    centerMeasure H c wt S = ∑ w ∈ H, wt w * S.indicator 1 (c w) := by
  simp [centerMeasure, Measure.coe_finset_sum, Measure.dirac_apply' _ hS]

theorem centerMeasure_univ (H : Finset (List Bool)) (c : List Bool → EE n)
    (wt : List Bool → ℝ≥0∞) : centerMeasure H c wt univ = ∑ w ∈ H, wt w := by
  rw [centerMeasure_apply H c wt MeasurableSet.univ]
  simp

theorem centerMeasure_eq_zero (H : Finset (List Bool)) (c : List Bool → EE n)
    (wt : List Bool → ℝ≥0∞) {S : Set (EE n)} (hS : MeasurableSet S) (h : ∀ w ∈ H, c w ∉ S) :
    centerMeasure H c wt S = 0 := by
  rw [centerMeasure_apply H c wt hS]
  exact Finset.sum_eq_zero fun w hw => by rw [indicator_of_notMem (h w hw), mul_zero]

/-- **Frostman bound for the center measure of a localization (finite stage).**  If every
`c w` is a center of the piece `T w` and the pieces are disjoint, then for `r ∈ [ε, 1/ε]`
`(I(r - ε) - ε) · ν(B(x, r)) ≤ ∫_{B(x, 2r)} φ^δ`, where `ν` has atoms `∫_{T w} φ_δ` at `c w`:
if `c w ∈ B(x, r)` then `B(c w, r) ⊆ B(x, 2r)`. -/
theorem centerMeasure_closedBall_le {φ : EE n → ℝ} {I : ℝ → ℝ} {δ ε : ℝ}
    {H : Finset (List Bool)} {T : List Bool → Set (EE n)} {c : List Bool → EE n}
    (hTm : ∀ w ∈ H, MeasurableSet (T w)) (hTd : (H : Set (List Bool)).PairwiseDisjoint T)
    (hcen : ∀ w ∈ H, c w ∈ centerSet φ I δ ε (T w)) (x : EE n) {r : ℝ}
    (hr : r ∈ Icc ε (1 / ε)) :
    ENNReal.ofReal (I (r - ε) - ε) *
        centerMeasure H c (fun w => ∫⁻ y in T w, infB φ δ y) (closedBall x r) ≤
      ∫⁻ y in closedBall x (2 * r), supB φ δ y := by
  rw [centerMeasure_apply _ _ _ measurableSet_closedBall, Finset.mul_sum]
  calc ∑ w ∈ H, ENNReal.ofReal (I (r - ε) - ε) *
        ((∫⁻ y in T w, infB φ δ y) * (closedBall x r).indicator 1 (c w))
      ≤ ∑ w ∈ H, ∫⁻ y in T w ∩ closedBall x (2 * r), supB φ δ y := by
        refine Finset.sum_le_sum fun w hw => ?_
        by_cases hcw : c w ∈ closedBall x r
        · rw [indicator_of_mem hcw, Pi.one_apply, mul_one]
          refine (hcen w hw r hr).trans (lintegral_mono_set (inter_subset_inter_right _ ?_))
          refine closedBall_subset_closedBall' ?_
          rw [mem_closedBall] at hcw
          linarith
        · rw [indicator_of_notMem hcw, mul_zero, mul_zero]; exact zero_le
    _ = ∫⁻ y in ⋃ w ∈ H, T w ∩ closedBall x (2 * r), supB φ δ y :=
        (lintegral_biUnion_finset (hTd.mono fun w => inter_subset_left)
          (fun w hw => (hTm w hw).inter measurableSet_closedBall) _).symm
    _ ≤ ∫⁻ y in closedBall x (2 * r), supB φ δ y :=
        lintegral_mono_set (iUnion₂_subset fun _ _ => inter_subset_right)

/-- The total mass of the center measure is at most `∫ φ = 1`. -/
theorem sum_lintegral_infB_le_one {φ : EE n → ℝ} (hφ1 : ∫⁻ x, ENNReal.ofReal (φ x) = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) {H : Finset (List Bool)} {T : List Bool → Set (EE n)}
    (hTm : ∀ w ∈ H, MeasurableSet (T w)) (hTd : (H : Set (List Bool)).PairwiseDisjoint T) :
    ∑ w ∈ H, ∫⁻ y in T w, infB φ δ y ≤ 1 := by
  calc ∑ w ∈ H, ∫⁻ y in T w, infB φ δ y ≤ ∑ w ∈ H, ∫⁻ y in T w, ENNReal.ofReal (φ y) :=
        Finset.sum_le_sum fun w _ => lintegral_mono fun y => infB_le (by simpa using hδ)
    _ = ∫⁻ y in ⋃ w ∈ H, T w, ENNReal.ofReal (φ y) := (lintegral_biUnion_finset hTd hTm _).symm
    _ ≤ ∫⁻ y, ENNReal.ofReal (φ y) := setLIntegral_le_lintegral _ _
    _ = 1 := hφ1

/-! ### The localization for the flat density -/

/-- **Localization for the flat measure of a convex body, at scale `ε`.**  The output of
`prop42_pieces` for `φ = flatDens K`, `I = flatI ℓ D`, expressed through the center measure:
all centers lie in one fibre `F⁻¹(z)`, the masses add up to `≥ 1/3` and `≤ 1`, the Frostman bound
`(I(r-ε) - ε) ν(B(x,r)) ≤ vol(K)⁻¹ vol(B(x, 2r))` holds, and the centers lie near `K`. -/
theorem flat_centers {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ < n) {K : Set (EE n)} (hKc : IsCompact K)
    (hKv : Convex ℝ K) (hK0 : volume K ≠ 0) {D : ℝ} (hD : 0 < D) (hKD : diam K ≤ D)
    (F : EE n → EE ℓ) (hF : Continuous F) (hFb : ∃ M, ∀ x, ‖F x‖ ≤ M) {ε : ℝ} (hε : 0 < ε)
    (hε3 : ε ≤ 1 / 3) :
    ∃ (z : EE ℓ) (H : Finset (List Bool)) (c : List Bool → EE n) (wt : List Bool → ℝ≥0∞),
      (∀ w ∈ H, F (c w) = z) ∧ 1 ≤ 3 * ∑ w ∈ H, wt w ∧ ∑ w ∈ H, wt w ≤ 1 ∧
      (∀ x : EE n, ∀ r ∈ Icc ε (1 / ε),
        ENNReal.ofReal (flatI ℓ D (r - ε) - ε) * centerMeasure H c wt (closedBall x r) ≤
          ENNReal.ofReal (volume K).toReal⁻¹ * volume (closedBall x (2 * r))) ∧
      (∀ w ∈ H, ∀ r ∈ Icc ε (1 / ε), ε < flatI ℓ D (r - ε) → c w ∈ cthickening (r + ε) K) := by
  have hKt : volume K ≠ ⊤ := hKc.measure_lt_top.ne
  have hφ1 := lintegral_flatDens hKc.measurableSet hK0 hKt
  obtain ⟨δ, ⟨hδ0, hδε⟩, hsmooth⟩ := flatDens_smoothing hKc hKv hε
  obtain ⟨z, H, T, c, hTm, hTd, hpos, hcz, hcen, hmass⟩ := prop42_pieces hℓn
    (measurable_flatDens hKc.measurableSet) (flatDens_nonneg K) (logConcave_flatDens hKv) hφ1
    (flatI_le_one ℓ D) (peakProperty_flat hℓ hKc hKv hD hKD) F hF hFb hε hδ0 hδε
    (measurable_supB_flatDens hKc δ) (lintegral_supB_flatDens_lt_top hKc δ) hsmooth
  set C := ENNReal.ofReal (volume K).toReal⁻¹ with hC_def
  set wt : List Bool → ℝ≥0∞ := fun w => ∫⁻ y in T w, infB (flatDens K) δ y with hwt
  have hsum1 : ∑ w ∈ H, wt w ≤ 1 := sum_lintegral_infB_le_one hφ1 hδ0.le hTm hTd
  have hSt : ∑ w ∈ H, wt w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hsum1
  have hsum3 : 1 ≤ 3 * ∑ w ∈ H, wt w := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hSt⟩) hmass
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hSt, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_one] at h
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (3 * (∑ w ∈ H, wt w).toReal) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = 3 * ∑ w ∈ H, wt w := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hSt, ENNReal.ofReal_ofNat]
  refine ⟨z, H, c, wt, hcz, hsum3, hsum1, fun x r hr => ?_, fun w hw r hr hlt => ?_⟩
  · calc ENNReal.ofReal (flatI ℓ D (r - ε) - ε) * centerMeasure H c wt (closedBall x r)
        ≤ ∫⁻ y in closedBall x (2 * r), supB (flatDens K) δ y :=
          centerMeasure_closedBall_le hTm hTd hcen x hr
      _ ≤ ∫⁻ _ in closedBall x (2 * r), C :=
          lintegral_mono fun y => supB_flatDens_le_const K δ y
      _ = C * volume (closedBall x (2 * r)) := setLIntegral_const _ _
  · have hr0 : 0 ≤ r := hε.le.trans hr.1
    by_contra hc
    have h1 := hcen w hw r hr
    have h2 : ∫⁻ y in T w ∩ closedBall (c w) r, supB (flatDens K) δ y = 0 := by
      refine le_antisymm ?_ zero_le
      have hempty : cthickening δ K ∩ (T w ∩ closedBall (c w) r) = ∅ := by
        ext y
        simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro hy _ hyb
        apply hc
        have h3 : c w ∈ cthickening r (cthickening δ K) :=
          mem_cthickening_of_dist_le (c w) y r _ hy (by rw [dist_comm]; exact mem_closedBall.1 hyb)
        exact cthickening_mono (by linarith) K (cthickening_cthickening_subset hr0 hδ0.le K h3)
      calc ∫⁻ y in T w ∩ closedBall (c w) r, supB (flatDens K) δ y
          ≤ ∫⁻ y in T w ∩ closedBall (c w) r, (cthickening δ K).indicator (fun _ => C) y :=
            lintegral_mono fun y => supB_flatDens_le K δ y
        _ = C * volume (cthickening δ K ∩ (T w ∩ closedBall (c w) r)) := by
            rw [lintegral_indicator isClosed_cthickening.measurableSet, setLIntegral_const,
              Measure.restrict_apply isClosed_cthickening.measurableSet]
        _ = 0 := by rw [hempty, measure_empty, mul_zero]
    rw [h2] at h1
    have h4 : 0 < ENNReal.ofReal (flatI ℓ D (r - ε) - ε) * wt w :=
      ENNReal.mul_pos (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith)
        (hpos w hw).ne'
    exact absurd h1 (not_le.2 h4)

/-! ### Frostman bound and the limit center measure -/

/-- The Frostman constant: the limit center measure satisfies
`ν(B(x, r)) ≤ frostConst n ℓ K D · r^{n-ℓ}` for `0 < r ≤ 2D`. -/
def frostConst (n ℓ : ℕ) (K : Set (EE n)) (D : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (12 * 2 ^ n * (2 * D) ^ ℓ * (volume K).toReal⁻¹) * volume (ball (0 : EE n) 1)

theorem frostConst_ne_top (n ℓ : ℕ) (K : Set (EE n)) (D : ℝ) : frostConst n ℓ K D ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne

/-- The finite-stage Frostman inequality, rewritten as a bound `≲ r^{n-ℓ}` once `ε` is small
compared to `r`. -/
theorem three_mul_le_frostConst {ℓ : ℕ} (hℓn : ℓ ≤ n) {K : Set (EE n)} {D : ℝ} (hD : 0 < D)
    {A : Measure (EE n)} {ε r : ℝ} (x : EE n) (hr0 : 0 < r) (hrD : r ≤ 2 * D)
    (hεr : ε ≤ r / 2) (hεI : ε ≤ flatI ℓ D (r / 2) / 2)
    (h : ENNReal.ofReal (flatI ℓ D (r - ε) - ε) * A (closedBall x r) ≤
      ENNReal.ofReal (volume K).toReal⁻¹ * volume (closedBall x (2 * r))) :
    3 * A (closedBall x r) ≤ frostConst n ℓ K D * ENNReal.ofReal (r ^ (n - ℓ)) := by
  set a : ℝ := flatI ℓ D (r / 2) / 2 with ha_def
  have hIr : flatI ℓ D (r / 2) = (r / 2 / D) ^ ℓ / 2 :=
    flatI_of_le hD (by positivity) (by linarith)
  have ha : 0 < a := by rw [ha_def, hIr]; positivity
  have hβ : a ≤ flatI ℓ D (r - ε) - ε := by
    have := flatI_mono ℓ hD (show r / 2 ≤ r - ε by linarith)
    linarith
  set c : ℝ := (volume K).toReal⁻¹
  have hc : 0 ≤ c := inv_nonneg.2 ENNReal.toReal_nonneg
  have hvol : volume (closedBall x (2 * r)) =
      ENNReal.ofReal ((2 * r) ^ n) * volume (ball (0 : EE n) 1) := by
    rw [Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace, Fintype.card_fin]
  have h' : ENNReal.ofReal a * A (closedBall x r) ≤
      ENNReal.ofReal (c * (2 * r) ^ n) * volume (ball (0 : EE n) 1) := by
    calc ENNReal.ofReal a * A (closedBall x r)
        ≤ ENNReal.ofReal (flatI ℓ D (r - ε) - ε) * A (closedBall x r) := by
          gcongr
      _ ≤ _ := h
      _ = _ := by rw [hvol, ← mul_assoc, ← ENNReal.ofReal_mul hc]
  have hid : 3 / a * (c * (2 * r) ^ n) = 12 * 2 ^ n * (2 * D) ^ ℓ * c * r ^ (n - ℓ) := by
    have : r ^ n = r ^ (n - ℓ) * r ^ ℓ := by rw [← pow_add, Nat.sub_add_cancel hℓn]
    rw [ha_def, hIr, mul_pow, this, div_div, div_pow, div_pow, mul_pow]
    field_simp
    ring
  calc 3 * A (closedBall x r) = ENNReal.ofReal (3 / a) * (ENNReal.ofReal a * A (closedBall x r)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ ha.ne',
          ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal (3 / a) * (ENNReal.ofReal (c * (2 * r) ^ n) * volume (ball (0 : EE n) 1)) := by
        gcongr
    _ = frostConst n ℓ K D * ENNReal.ofReal (r ^ (n - ℓ)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hid, frostConst,
          mul_right_comm (ENNReal.ofReal _) (volume (ball (0 : EE n) 1)),
          ← ENNReal.ofReal_mul (by positivity)]

/-- **The limit center measure** (steps 3–5 of the scheme).  For the flat measure of a convex body
`K` (with `diam K ≤ D`) and a bounded continuous `F : ℝⁿ → ℝˡ` there is a probability measure `ν`
carried by one fibre `K ∩ F⁻¹(y)` and satisfying the Frostman bound
`ν(B(x, r)) ≤ frostConst n ℓ K D · r^{n-ℓ}` for `0 < r ≤ 2D`.

It is a weak limit of the normalized center measures of the localizations at scales `ε → 0`. -/
theorem exists_fiber_measure_flat {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ < n) {K : Set (EE n)}
    (hKc : IsCompact K) (hKv : Convex ℝ K) (hK0 : volume K ≠ 0) {D : ℝ} (hD : 0 < D)
    (hKD : diam K ≤ D) (F : EE n → EE ℓ) (hF : Continuous F) (hFb : ∃ M, ∀ x, ‖F x‖ ≤ M) :
    ∃ (y : EE ℓ) (ν : ProbabilityMeasure (EE n)),
      (ν : Measure (EE n)) (K ∩ F ⁻¹' {y})ᶜ = 0 ∧
      ∀ x : EE n, ∀ r : ℝ, 0 < r → r ≤ 2 * D →
        (ν : Measure (EE n)) (ball x r) ≤ frostConst n ℓ K D * ENNReal.ofReal (r ^ (n - ℓ)) := by
  obtain ⟨M, hM⟩ := hFb
  -- the scales `ε_j → 0`
  set N₀ : ℕ := ⌈D⌉₊ + 3 with hN₀
  set εs : ℕ → ℝ := fun j => 1 / ((j : ℝ) + N₀) with hεs
  have hN₀3 : (3 : ℝ) ≤ N₀ := by rw [hN₀]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈D⌉₊]
  have hεpos : ∀ j, 0 < εs j := fun j => by
    simp only [hεs]; have := Nat.cast_nonneg (α := ℝ) j; positivity
  have hε3 : ∀ j, εs j ≤ 1 / 3 := fun j => by
    simp only [hεs]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hεinv : ∀ j, 1 / εs j = (j : ℝ) + N₀ := fun j => by simp [hεs]
  have hεlim : Tendsto εs atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => (j : ℝ) + N₀) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 := h1.inv_tendsto_atTop
    simp_rw [hεs, one_div]
    exact h2
  -- the localizations
  choose z H c wt hz h3 h1 hfr hnear using fun j =>
    flat_centers hℓ hℓn hKc hKv hK0 hD hKD F hF ⟨M, hM⟩ (hεpos j) (hε3 j)
  set A : ℕ → Measure (EE n) := fun j => centerMeasure (H j) (c j) (wt j) with hA
  have hAu : ∀ j, A j univ = ∑ w ∈ H j, wt j w := fun j => centerMeasure_univ _ _ _
  have hS0 : ∀ j, A j univ ≠ 0 := fun j h => by
    have := h3 j
    rw [← hAu j, h, mul_zero] at this
    exact absurd this (by simp)
  have hSt : ∀ j, A j univ ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((hAu j).trans_le (h1 j))
  have hprob : ∀ j, IsProbabilityMeasure ((A j univ)⁻¹ • A j) := fun j =>
    ⟨by rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel (hS0 j) (hSt j)]⟩
  set P : ℕ → ProbabilityMeasure (EE n) := fun j => ⟨(A j univ)⁻¹ • A j, hprob j⟩ with hP
  have hPle : ∀ j G, (P j : Measure (EE n)) G ≤ 3 * A j G := by
    intro j G
    rw [hP, ProbabilityMeasure.coe_mk, Measure.smul_apply, smul_eq_mul]
    gcongr
    rw [ENNReal.inv_le_iff_le_mul (fun _ => hS0 j) (fun h => absurd h (hSt j)), mul_comm,
      hAu j]
    exact h3 j
  have hPzero : ∀ j G, MeasurableSet G → (∀ w ∈ H j, c j w ∉ G) →
      (P j : Measure (EE n)) G = 0 := fun j G hG h =>
    le_antisymm ((hPle j G).trans (by rw [centerMeasure_eq_zero _ _ _ hG h, mul_zero]))
      zero_le
  -- all centers lie in a fixed compact set
  set Ccpt := cthickening (D + 1) K with hCcpt
  have hCc : IsCompact Ccpt := hKc.cthickening
  have hcC : ∀ j, ∀ w ∈ H j, c j w ∈ Ccpt := by
    intro j w hw
    have hD1 : D ≤ (j : ℝ) + N₀ - 3 := by
      rw [hN₀]; push_cast; linarith [Nat.le_ceil D, Nat.cast_nonneg (α := ℝ) j]
    have hmem := hnear j w hw (D + εs j)
      ⟨by linarith [hεpos j], by rw [hεinv]; linarith [hε3 j]⟩
      (by rw [add_sub_cancel_right, flatI_of_le hD hD.le le_rfl, div_self hD.ne', one_pow]
          linarith [hε3 j])
    exact cthickening_mono (by linarith [hε3 j]) K hmem
  have hPC : ∀ j, (P j : Measure (EE n)) Ccptᶜ = 0 := fun j =>
    hPzero j _ hCc.isClosed.measurableSet.compl fun w hw hc => hc (hcC j w hw)
  -- tightness and compactness (Prokhorov)
  have htight : IsTightMeasureSet {μ | ∃ ν ∈ range P, (ν : Measure (EE n)) = μ} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro η _
    refine ⟨Ccpt, hCc, ?_⟩
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    rw [hPC j]; exact zero_le
  have hcomp := isCompact_closure_of_isTightMeasureSet htight
  have hzM : ∀ j, z j ∈ closedBall (0 : EE ℓ) M := by
    intro j
    obtain ⟨w, hw⟩ : (H j).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      have := h3 j
      rw [h, Finset.sum_empty, mul_zero] at this
      exact absurd this (by simp)
    rw [mem_closedBall, dist_zero_right, ← hz j w hw]; exact hM _
  obtain ⟨⟨ν, y⟩, -, φ', hφ', hlim⟩ :=
    (hcomp.prod (isCompact_closedBall (0 : EE ℓ) M)).tendsto_subseq
      (x := fun j => (P j, z j)) (fun j => ⟨subset_closure ⟨j, rfl⟩, hzM j⟩)
  have hlimP : Tendsto (fun k => P (φ' k)) atTop (𝓝 ν) := (continuous_fst.tendsto _).comp hlim
  have hlimz : Tendsto (fun k => z (φ' k)) atTop (𝓝 y) := (continuous_snd.tendsto _).comp hlim
  have hεφ : Tendsto (fun k => εs (φ' k)) atTop (𝓝 0) := hεlim.comp hφ'.tendsto_atTop
  -- the portmanteau theorem for open sets
  have key : ∀ G : Set (EE n), IsOpen G → ∀ b : ℝ≥0∞,
      (∀ᶠ k in atTop, (P (φ' k) : Measure (EE n)) G ≤ b) → (ν : Measure (EE n)) G ≤ b :=
    fun G hG b hb => (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlimP hG).trans
      (liminf_le_of_frequently_le' hb.frequently)
  -- smallness of `ε` along the subsequence
  have hev : ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop, εs (φ' k) ≤ r / 2 ∧
      εs (φ' k) ≤ flatI ℓ D (r / 2) / 2 ∧ r ≤ 1 / εs (φ' k) := by
    intro r hr
    have ht : 0 < min (r / 2) (min (flatI ℓ D (r / 2) / 2) (1 / r)) :=
      lt_min (half_pos hr) (lt_min (half_pos (flatI_pos ℓ hD (half_pos hr))) (one_div_pos.2 hr))
    filter_upwards [hεφ.eventually (gt_mem_nhds ht)] with k hk
    refine ⟨hk.le.trans (min_le_left _ _),
      hk.le.trans ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
    have h1r : εs (φ' k) < 1 / r := hk.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (hεpos _)]
    rw [lt_div_iff₀ hr] at h1r
    linarith
  refine ⟨y, ν, ?_, fun x r hr hrD => ?_⟩
  · -- `ν` is carried by the fibre `K ∩ F⁻¹(y)`
    set G : ℕ → Set (EE n) := fun m =>
      (cthickening (1 / ((m : ℝ) + 1)) K)ᶜ ∪ {x | 1 / ((m : ℝ) + 1) < dist (F x) y} with hG
    have hGo : ∀ m, IsOpen (G m) := fun m =>
      isClosed_cthickening.isOpen_compl.union
        (isOpen_lt continuous_const (hF.dist continuous_const))
    have hsub : (K ∩ F ⁻¹' {y})ᶜ ⊆ ⋃ m, G m := by
      intro x hx
      rw [mem_iUnion]
      by_cases hxK : x ∈ K
      · have hFx : F x ≠ y := fun h => hx ⟨hxK, h⟩
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (dist_pos.2 hFx)
        exact ⟨m, Or.inr hm⟩
      · have : x ∉ closure K := by rwa [hKc.isClosed.closure_eq]
        rw [closure_eq_iInter_cthickening, mem_iInter₂] at this
        push_neg at this
        obtain ⟨δ, hδ, hxδ⟩ := this
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
        exact ⟨m, Or.inl fun h => hxδ (cthickening_mono hm.le K h)⟩
    refine measure_mono_null hsub (measure_iUnion_null fun m => ?_)
    set ρ : ℝ := 1 / ((m : ℝ) + 1) with hρ_def
    have hρ : 0 < ρ := by positivity
    refine nonpos_iff_eq_zero.1 (key _ (hGo m) 0 ?_)
    filter_upwards [hev (ρ / 2) (half_pos hρ), hlimz.eventually (Metric.ball_mem_nhds y hρ)]
      with k hk hkz
    obtain ⟨hk1, hk2, hk3⟩ := hk
    refine (hPzero _ _ (hGo m).measurableSet fun w hw hwG => ?_).le
    have hε0 := hεpos (φ' k)
    have hlt : εs (φ' k) < flatI ℓ D (ρ / 2 - εs (φ' k)) := by
      have := flatI_mono ℓ hD (show ρ / 2 / 2 ≤ ρ / 2 - εs (φ' k) by linarith)
      linarith
    have hmem := hnear (φ' k) w hw (ρ / 2) ⟨by linarith, hk3⟩ hlt
    rcases hwG with h | h
    · exact h (cthickening_mono (by linarith) K hmem)
    · rw [mem_setOf_eq, hz (φ' k) w hw] at h
      have : dist (z (φ' k)) y < ρ := hkz
      linarith
  · -- the Frostman bound
    refine key _ isOpen_ball _ ?_
    filter_upwards [hev r hr] with k hk
    obtain ⟨hk1, hk2, hk3⟩ := hk
    have hεr : εs (φ' k) ≤ r := by linarith [hεpos (φ' k)]
    calc (P (φ' k) : Measure (EE n)) (ball x r) ≤ 3 * A (φ' k) (ball x r) := hPle _ _
      _ ≤ 3 * A (φ' k) (closedBall x r) := by gcongr; exact ball_subset_closedBall
      _ ≤ _ := three_mul_le_frostConst hℓn.le hD x hr hrD hk1 hk2 (hfr (φ' k) x r ⟨hεr, hk3⟩)

/-! ### From balls to diameters, and the mass distribution principle -/

theorem frostConst_ne_zero (n ℓ : ℕ) {K : Set (EE n)} (hK0 : volume K ≠ 0)
    (hKt : volume K ≠ ⊤) {D : ℝ} (hD : 0 < D) : frostConst n ℓ K D ≠ 0 := by
  have hv : 0 < (volume K).toReal := ENNReal.toReal_pos hK0 hKt
  refine mul_ne_zero ?_ (measure_ball_pos volume (0 : EE n) one_pos).ne'
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  positivity

/-- **Diameter bound** (step 6 of the scheme).  If `ν(B(x, r)) ≤ C r^{n-ℓ}` for `0 < r ≤ 2D`,
then `ν(A) ≤ C 2^{n-ℓ} (diam A)^{n-ℓ}` for every `A` with `diam A ≤ D`: `A ⊆ B(x, 2 diam A)` for
`x ∈ A`, and sets of diameter `0` are null because `n - ℓ > 0`. -/
theorem measure_le_ediam_pow_of_frostman {ℓ : ℕ} (hℓn : ℓ < n) {D : ℝ} (hD : 0 < D)
    {ν : Measure (EE n)} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hfr : ∀ x : EE n, ∀ r : ℝ, 0 < r → r ≤ 2 * D →
      ν (ball x r) ≤ C * ENNReal.ofReal (r ^ (n - ℓ)))
    (s : Set (EE n)) (hs : ediam s ≤ ENNReal.ofReal D) :
    ν s ≤ C * 2 ^ (n - ℓ) * ediam s ^ (n - ℓ) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  have hdt : ediam s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs
  rcases eq_or_ne (ediam s) 0 with hd0 | hd0
  · have hsx : s ⊆ {x} := fun y hy => (ediam_eq_zero_iff.1 hd0) hy hx
    have hlim : Tendsto (fun r : ℝ => C * ENNReal.ofReal (r ^ (n - ℓ))) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ (n - ℓ))) (𝓝 0)
          (𝓝 (ENNReal.ofReal (0 ^ (n - ℓ)))) :=
        ENNReal.tendsto_ofReal ((continuous_pow _).tendsto 0)
      rw [zero_pow (by omega), ENNReal.ofReal_zero] at h1
      simpa using ENNReal.Tendsto.const_mul (h1.mono_left nhdsWithin_le_nhds) (Or.inr hC)
    have hle : ν s ≤ 0 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < 2 * D)] with r hr
      exact (measure_mono (hsx.trans (singleton_subset_iff.2 (mem_ball_self hr.1)))).trans
        (hfr x r hr.1 hr.2.le)
    exact hle.trans zero_le
  · set d := (ediam s).toReal with hd
    have hd0' : 0 < d := ENNReal.toReal_pos hd0 hdt
    have hdD : d ≤ D := ENNReal.toReal_le_of_le_ofReal hD.le hs
    have hsub : s ⊆ ball x (2 * d) := by
      intro y hy
      rw [mem_ball, dist_edist]
      have : (edist y x).toReal ≤ d := ENNReal.toReal_mono hdt (edist_le_ediam_of_mem hy hx)
      linarith
    calc ν s ≤ ν (ball x (2 * d)) := measure_mono hsub
      _ ≤ C * ENNReal.ofReal ((2 * d) ^ (n - ℓ)) := hfr x _ (by positivity) (by linarith)
      _ = C * 2 ^ (n - ℓ) * ediam s ^ (n - ℓ) := by
        rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_pow hd0'.le, hd, ENNReal.ofReal_toReal hdt, ENNReal.ofReal_ofNat,
          mul_assoc]

/-- **Mass distribution principle** (step 7 of the scheme), via `le_hausdorffMeasure`:
a measure with the Frostman bound, scaled by `(C 2^{n-ℓ})⁻¹`, is below `μH[n - ℓ]`. -/
theorem smul_le_hausdorffMeasure_of_frostman {ℓ : ℕ} (hℓn : ℓ < n) {D : ℝ} (hD : 0 < D)
    {ν : Measure (EE n)} {C : ℝ≥0∞} (hC : C ≠ ⊤) (hC0 : C ≠ 0)
    (hfr : ∀ x : EE n, ∀ r : ℝ, 0 < r → r ≤ 2 * D →
      ν (ball x r) ≤ C * ENNReal.ofReal (r ^ (n - ℓ))) :
    (C * 2 ^ (n - ℓ))⁻¹ • ν ≤ μH[((n - ℓ : ℕ) : ℝ)] := by
  have h0 : C * 2 ^ (n - ℓ) ≠ 0 := mul_ne_zero hC0 (pow_ne_zero _ two_ne_zero)
  have ht : C * 2 ^ (n - ℓ) ≠ ⊤ := ENNReal.mul_ne_top hC (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  refine Measure.le_hausdorffMeasure _ _ (ENNReal.ofReal D) (ENNReal.ofReal_pos.2 hD) fun s hs => ?_
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.rpow_natCast]
  calc (C * 2 ^ (n - ℓ))⁻¹ * ν s
      ≤ (C * 2 ^ (n - ℓ))⁻¹ * (C * 2 ^ (n - ℓ) * ediam s ^ (n - ℓ)) := by
        gcongr; exact measure_le_ediam_pow_of_frostman hℓn hD hC hfr s hs
    _ = ediam s ^ (n - ℓ) := ENNReal.inv_mul_cancel_left h0 ht

/-! ### The Hausdorff measure of a fibre -/

/-- The lower bound for a bounded continuous `F : ℝⁿ → ℝˡ` and an explicit constant. -/
theorem hausdorffMeasure_fiber_ge_of_bdd {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ < n) {K : Set (EE n)}
    (hKc : IsCompact K) (hKv : Convex ℝ K) (hK0 : volume K ≠ 0) {D : ℝ} (hD : 0 < D)
    (hKD : diam K ≤ D) (F : EE n → EE ℓ) (hF : Continuous F) (hFb : ∃ M, ∀ x, ‖F x‖ ≤ M) :
    ∃ y : EE ℓ,
      (frostConst n ℓ K D * 2 ^ (n - ℓ))⁻¹ ≤ μH[((n - ℓ : ℕ) : ℝ)] (K ∩ F ⁻¹' {y}) := by
  obtain ⟨y, ν, hsupp, hfr⟩ := exists_fiber_measure_flat hℓ hℓn hKc hKv hK0 hD hKD F hF hFb
  refine ⟨y, ?_⟩
  have hY : MeasurableSet (K ∩ F ⁻¹' {y}) :=
    (hKc.isClosed.inter (isClosed_singleton.preimage hF)).measurableSet
  have h1 : (ν : Measure (EE n)) (K ∩ F ⁻¹' {y}) = 1 := (prob_compl_eq_zero_iff hY).1 hsupp
  have hle := smul_le_hausdorffMeasure_of_frostman hℓn hD (frostConst_ne_top n ℓ K D)
    (frostConst_ne_zero n ℓ hK0 hKc.measure_lt_top.ne hD) hfr
  calc (frostConst n ℓ K D * 2 ^ (n - ℓ))⁻¹
      = ((frostConst n ℓ K D * 2 ^ (n - ℓ))⁻¹ • (ν : Measure (EE n))) (K ∩ F ⁻¹' {y}) := by
        rw [Measure.smul_apply, h1, smul_eq_mul, mul_one]
    _ ≤ _ := Measure.le_iff'.1 hle _

/-- The explicit constant of `hausdorffMeasure_fiber_lower_bound`:
`c(n, ℓ, K) = (frostConst n ℓ K (diam K + 1) · 2^{n-ℓ})⁻¹`. -/
def fiberConst (n ℓ : ℕ) (K : Set (EE n)) : ℝ≥0∞ :=
  (frostConst n ℓ K (diam K + 1) * 2 ^ (n - ℓ))⁻¹

theorem fiberConst_pos (n ℓ : ℕ) (K : Set (EE n)) : 0 < fiberConst n ℓ K :=
  ENNReal.inv_pos.2 (ENNReal.mul_ne_top (frostConst_ne_top n ℓ K _)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))

/-- **Hausdorff measure of a fibre, flat measure on a convex body.**  Let `K ⊂ ℝⁿ` be a convex
body (compact, convex, with nonempty interior) and `1 ≤ ℓ < n`.  For every map `f : K → ℝˡ`
continuous on `K` there is `y` with `μH[n - ℓ] (K ∩ f⁻¹(y)) ≥ fiberConst n ℓ K > 0`; the constant
depends only on `n`, `ℓ`, `vol K` and `diam K`. -/
theorem hausdorffMeasure_fiber_ge {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ < n) {K : Set (EE n)}
    (hKc : IsCompact K) (hKv : Convex ℝ K) (hKi : (interior K).Nonempty)
    (f : EE n → EE ℓ) (hf : ContinuousOn f K) :
    ∃ y : EE ℓ, fiberConst n ℓ K ≤ μH[((n - ℓ : ℕ) : ℝ)] (K ∩ f ⁻¹' {y}) := by
  have hK0 : volume K ≠ 0 := (Measure.measure_pos_of_nonempty_interior _ hKi).ne'
  have hD : 0 < diam K + 1 := by linarith [diam_nonneg (s := K)]
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hKc.isClosed ⟨K.domRestrict f, hf.domRestrict⟩
  have hgf : ∀ x ∈ K, g x = f x := fun x hx => by
    have := congrArg (fun h : C(K, EE ℓ) => h ⟨x, hx⟩) hg
    simpa using this
  obtain ⟨y', hy'⟩ := hausdorffMeasure_fiber_ge_of_bdd hℓ hℓn hKc hKv hK0 hD (by linarith)
    (fun x => squash (g x)) (continuous_squash.comp g.continuous)
    ⟨1, fun x => norm_squash_le _⟩
  by_cases hne : (K ∩ (fun x => squash (g x)) ⁻¹' {y'}).Nonempty
  · obtain ⟨x₀, hx₀K, hx₀⟩ := hne
    simp only [mem_preimage, mem_singleton_iff] at hx₀
    refine ⟨f x₀, ?_⟩
    have hset : K ∩ (fun x => squash (g x)) ⁻¹' {y'} = K ∩ f ⁻¹' {f x₀} := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨hx, h⟩
        refine ⟨hx, ?_⟩
        rw [← hgf x hx, ← hgf x₀ hx₀K]
        exact squash_injective (h.trans hx₀.symm)
      · rintro ⟨hx, h⟩
        refine ⟨hx, ?_⟩
        rw [← hx₀, hgf x hx, hgf x₀ hx₀K, h]
    rw [← hset]
    exact hy'
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, measure_empty] at hy'
    exact absurd hy' (not_le.2 (fiberConst_pos n ℓ K))

/-- **Hausdorff measure of a fibre** (the main theorem): for a convex body `K ⊂ ℝⁿ` and
`1 ≤ ℓ < n` there is `c = c(n, ℓ, K) > 0` such that every map `f : K → ℝˡ` continuous on `K` has a
fibre with `μH[n - ℓ] (K ∩ f⁻¹(y)) ≥ c`. -/
theorem hausdorffMeasure_fiber_lower_bound {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ < n) {K : Set (EE n)}
    (hKc : IsCompact K) (hKv : Convex ℝ K) (hKi : (interior K).Nonempty) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ f : EE n → EE ℓ, ContinuousOn f K →
      ∃ y : EE ℓ, c ≤ μH[((n - ℓ : ℕ) : ℝ)] (K ∩ f ⁻¹' {y}) :=
  ⟨fiberConst n ℓ K, fiberConst_pos n ℓ K,
    fun f hf => hausdorffMeasure_fiber_ge hℓ hℓn hKc hKv hKi f hf⟩

end Klartag
