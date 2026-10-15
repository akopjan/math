module

public import RequestProject.Klartag.Marginal

/-!
# Centers of thin pieces (Klartag, Lemma 4.3) and their continuous selection

* `core_center` : the main estimate of Klartag's Lemma 4.3.  For a compact convex `(ℓ, δ)`-pancake
  `Q` there is `x₀` with `μ^δ(Q ∩ B(x₀, r + δ)) ≥ I(r) μ_δ(Q)` for all `r ≥ 0`.
* `centerSet` : Klartag's center set `C(Q)`; it is convex (`convex_centerSet`).
* `mem_centerSet_of_symmDiff` : the point `x₀` lies in `C(T)` for every `T` close to `Q`
  in measure, which gives the local constancy needed for the continuous selection.
-/

@[expose] public section

noncomputable section

namespace Klartag

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

variable {n : ℕ}

/-- **Klartag's Lemma 4.3 (main estimate).** -/
theorem core_center {ℓ : ℕ} (hℓn : ℓ ≤ n) {φ : EE n → ℝ} (hφm : Measurable φ)
    (hφ0 : ∀ x, 0 ≤ φ x) {I : ℝ → ℝ} (hpeak : PeakProperty φ ℓ I) {δ : ℝ}
    {Q : Set (EE n)} (hQc : IsCompact Q) (hQv : Convex ℝ Q) (hQp : IsPancake ℓ δ Q)
    (hfin : ∫⁻ x in Q, supB φ δ x < ⊤) :
    ∃ x₀ : EE n, ∀ r : ℝ, 0 ≤ r →
      ENNReal.ofReal (I r) * ∫⁻ x in Q, infB φ δ x ≤
        ∫⁻ x in Q ∩ closedBall x₀ (r + δ), supB φ δ x := by
  obtain ⟨e, he⟩ := hQp
  obtain ⟨proj, ψ, hpm, hpd, hψ0, hψl, hψu, hψb, hmarg⟩ := exists_marginal hℓn e hQc hQv
  have hQm : MeasurableSet Q := hQc.isClosed.measurableSet
  set G : EE ℓ → ℝ≥0∞ := fun s => ENNReal.ofReal (φ (e s)) with hG
  have hGm : Measurable G :=
    ENNReal.measurable_ofReal.comp (hφm.comp e.continuous.measurable)
  have hclose : ∀ x ∈ Q, dist (e (proj x)) x ≤ δ := by
    intro x hx
    obtain ⟨s, hs⟩ := he x hx
    rw [dist_comm]; exact (hpd x s).trans hs
  set Z := ∫⁻ s, ENNReal.ofReal (φ (e s) * ψ s) with hZ
  have hZeq : ∫⁻ x in Q, G (proj x) = Z := by
    rw [hmarg G hGm, hZ]
    congr 1; funext s
    rw [hG, ENNReal.ofReal_mul (hφ0 _)]
  have hinf : ∫⁻ x in Q, infB φ δ x ≤ Z := by
    rw [← hZeq]
    exact setLIntegral_mono' hQm fun x hx => infB_le (hclose x hx)
  have hsup : Z ≤ ∫⁻ x in Q, supB φ δ x := by
    rw [← hZeq]
    exact setLIntegral_mono' hQm fun x hx => le_supB (hclose x hx)
  rcases eq_or_ne Z 0 with hZ0 | hZ0
  · refine ⟨0, fun r _ => ?_⟩
    rw [nonpos_iff_eq_zero.1 (hinf.trans hZ0.le), mul_zero]
    exact zero_le _
  obtain ⟨s₀, hs₀⟩ := hpeak e ψ hψ0 hψl hψu hψb (pos_iff_ne_zero.2 hZ0)
    (hsup.trans_lt hfin)
  refine ⟨e s₀, fun r hr => ?_⟩
  have hBm : MeasurableSet (closedBall s₀ r) := measurableSet_closedBall
  calc ENNReal.ofReal (I r) * ∫⁻ x in Q, infB φ δ x ≤ ENNReal.ofReal (I r) * Z := by gcongr
    _ ≤ ∫⁻ s in closedBall s₀ r, ENNReal.ofReal (φ (e s) * ψ s) := hs₀ r hr
    _ = ∫⁻ x in Q, (closedBall s₀ r).indicator G (proj x) := by
        rw [hmarg _ (hGm.indicator hBm), ← lintegral_indicator hBm]
        congr 1; funext s
        by_cases hs : s ∈ closedBall s₀ r
        · rw [indicator_of_mem hs, indicator_of_mem hs, hG, ENNReal.ofReal_mul (hφ0 _)]
        · rw [indicator_of_notMem hs, indicator_of_notMem hs, zero_mul]
    _ ≤ ∫⁻ x in Q, (closedBall (e s₀) (r + δ)).indicator (supB φ δ) x := by
        refine setLIntegral_mono' hQm fun x hx => ?_
        by_cases hs : proj x ∈ closedBall s₀ r
        · have hxB : x ∈ closedBall (e s₀) (r + δ) := by
            rw [mem_closedBall] at hs ⊢
            calc dist x (e s₀) ≤ dist x (e (proj x)) + dist (e (proj x)) (e s₀) :=
                  dist_triangle _ _ _
              _ ≤ δ + r := by
                  rw [e.dist_map, dist_comm]
                  exact add_le_add (hclose x hx) hs
              _ = r + δ := add_comm _ _
          rw [indicator_of_mem hs, indicator_of_mem hxB]
          exact le_supB (hclose x hx)
        · rw [indicator_of_notMem hs]; exact zero_le _
    _ = ∫⁻ x in Q ∩ closedBall (e s₀) (r + δ), supB φ δ x := by
        rw [lintegral_indicator measurableSet_closedBall,
          Measure.restrict_restrict measurableSet_closedBall, inter_comm]

/-- Klartag's center set `C(Q)`. -/
def centerSet (φ : EE n → ℝ) (I : ℝ → ℝ) (δ ε : ℝ) (Q : Set (EE n)) : Set (EE n) :=
  {x | ∀ r ∈ Icc ε (1 / ε),
    ENNReal.ofReal (I (r - ε) - ε) * ∫⁻ y in Q, infB φ δ y ≤ ∫⁻ y in Q ∩ closedBall x r, supB φ δ y}

theorem convex_centerSet {φ : EE n → ℝ} {δ : ℝ} (hsupm : Measurable (supB φ δ))
    (hφ0 : ∀ x, 0 ≤ φ x) (hφl : LogConcave φ) (I : ℝ → ℝ) (ε : ℝ) {Q : Set (EE n)}
    (hQm : MeasurableSet Q)
    (hQv : Convex ℝ Q) : Convex ℝ (centerSet φ I δ ε Q) := by
  intro x hx y hy a b ha hb hab r hr
  have hmin := min_le_measure_inter_closedBall hsupm
    (logConcaveE_supB hφ0 hφl δ) hQm hQv x y r hb (by linarith)
  rw [show 1 - b = a by linarith] at hmin
  exact (le_min (hx r hr) (hy r hr)).trans hmin

/-- A point satisfying the estimate of `core_center` for `Q` is a center of every `T` close to
`Q` in measure. -/
theorem mem_centerSet_of_symmDiff {φ : EE n → ℝ} {I : ℝ → ℝ}
    (hI1 : ∀ r, I r ≤ 1) {δ ε : ℝ} (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hε : 0 < ε) {Q T : Set (EE n)}
    {x₀ : EE n}
    (hx₀ : ∀ r : ℝ, 0 ≤ r → ENNReal.ofReal (I r) * ∫⁻ x in Q, infB φ δ x ≤
        ∫⁻ x in Q ∩ closedBall x₀ (r + δ), supB φ δ x)
    (hQT : 2 * ∫⁻ x in symmDiff Q T, supB φ δ x ≤ ENNReal.ofReal ε * ∫⁻ x in T, infB φ δ x)
    (hTfin : ∫⁻ x in T, infB φ δ x ≠ ⊤) :
    x₀ ∈ centerSet φ I δ ε T := by
  intro r hr
  set a := ∫⁻ x in T, infB φ δ x
  set s := ∫⁻ x in symmDiff Q T, supB φ δ x
  set b := ∫⁻ y in T ∩ closedBall x₀ r, supB φ δ y
  have h1 := hx₀ (r - ε) (by linarith [hr.1])
  have hball : Q ∩ closedBall x₀ (r - ε + δ) ⊆ (T ∩ closedBall x₀ r) ∪ symmDiff Q T := by
    intro x ⟨hxQ, hxB⟩
    have hxB' : x ∈ closedBall x₀ r := closedBall_subset_closedBall (by linarith) hxB
    by_cases hxT : x ∈ T
    · exact Or.inl ⟨hxT, hxB'⟩
    · exact Or.inr (Set.mem_symmDiff.2 (Or.inl ⟨hxQ, hxT⟩))
  have h2 : ∫⁻ x in Q ∩ closedBall x₀ (r - ε + δ), supB φ δ x ≤ b + s :=
    (lintegral_mono_set hball).trans (lintegral_union_le _ _ _)
  have hTQ : T ⊆ Q ∪ symmDiff Q T := by
    intro x hxT
    by_cases hxQ : x ∈ Q
    · exact Or.inl hxQ
    · exact Or.inr (Set.mem_symmDiff.2 (Or.inr ⟨hxT, hxQ⟩))
  have h3 : a ≤ (∫⁻ x in Q, infB φ δ x) + s :=
    (lintegral_mono_set hTQ).trans ((lintegral_union_le _ _ _).trans
      (add_le_add le_rfl (lintegral_mono fun x => infB_le_supB hδ x)))
  have hI : ENNReal.ofReal (I (r - ε)) ≤ 1 := ENNReal.ofReal_le_one.2 (hI1 _)
  have h4 : ENNReal.ofReal (I (r - ε)) * a ≤ b + ENNReal.ofReal ε * a :=
    calc ENNReal.ofReal (I (r - ε)) * a
        ≤ ENNReal.ofReal (I (r - ε)) * ((∫⁻ x in Q, infB φ δ x) + s) := by gcongr
      _ = ENNReal.ofReal (I (r - ε)) * (∫⁻ x in Q, infB φ δ x) +
            ENNReal.ofReal (I (r - ε)) * s := mul_add _ _ _
      _ ≤ (b + s) + 1 * s := add_le_add (h1.trans h2) (by gcongr)
      _ = b + 2 * s := by rw [one_mul, add_assoc, two_mul]
      _ ≤ b + ENNReal.ofReal ε * a := by gcongr
  rw [ENNReal.ofReal_sub _ hε.le, ENNReal.sub_mul fun _ _ => hTfin, tsub_le_iff_right]
  exact h4

end Klartag

end
