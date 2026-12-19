module

public import RequestProject.Waist.KlartagWaist

/-!
# The localization output of the waist proof, as a reusable statement

The proof of Gromov's waist theorem in `RequestProject/Waist` (Klartag's scheme on the sphere)
produces, for every `ε > 0`, a finite family of disjoint pieces of `𝕊ⁿ` covering all of the
sphere up to measure `ε`, together with centers that are all mapped by `g` to the same point,
and the local waist estimate on every piece.  `exists_pieces` records this output (it is the
first half of `Waist.waist_approx_sphere`), so that it can be combined with other metrics.
-/

@[expose] public section

noncomputable section

namespace BallWaist

open MeasureTheory Metric Set Filter Topology Waist
open scoped RealInnerProductSpace ENNReal

/-- **Localization.**  For a continuous `g : 𝕊ⁿ → ℝᵐ` (`0 < m < n`) and `ε > 0` there are finitely
many disjoint measurable pieces `P w` covering `𝕊ⁿ` up to measure `ε` and centers `c w`, all mapped
by `g` to the same point `z`, such that every piece satisfies the local waist estimate
`W(r) · vol(P) ≤ vol(𝕊ⁿ) · vol(P ∩ (c + (r + ε))) + ε · vol(P)`. -/
theorem exists_pieces {n m : ℕ} (hm0 : 0 < m) (hm : m < n)
    (g : C(Sph n, EuclideanSpace ℝ (Fin m))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Finset (List Bool)) (P : List Bool → Set (Sph n)) (c : List Bool → Sph n)
      (z : EuclideanSpace ℝ (Fin m)),
      (∀ w ∈ ι, g (c w) = z) ∧ (∀ w, MeasurableSet (P w)) ∧
      (ι : Set (List Bool)).PairwiseDisjoint P ∧
      sphereMeasure n univ ≤ ∑ w ∈ ι, sphereMeasure n (P w) + ENNReal.ofReal ε ∧
      ∀ w ∈ ι, ∀ r : ℝ, waistProfile n m r * sphereMeasure n (P w) ≤
        sphereMeasure n univ * sphereMeasure n (P w ∩ tube {c w} (r + ε)) +
          ENNReal.ofReal ε * sphereMeasure n (P w) := by
  obtain ⟨δ, hδ, hC⟩ := klartag_centers_sphere hm0 hm hε
  obtain ⟨N, V, hV, hpan⟩ := klartag_pancake_net hm hδ
  set η : ℝ≥0∞ := ENNReal.ofReal ε / 2 ^ N with hη_def
  have h2N0 : (2 : ℝ≥0∞) ^ N ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2Nt : (2 : ℝ≥0∞) ^ N ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hη : 0 < η := ENNReal.div_pos (by simp [hε]) h2Nt
  have hηt : η ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofReal_ne_top h2N0
  obtain ⟨c, hcont, hloc⟩ := hC N V hV hpan η hη
  set a : ℝ := (η / 2).toReal with ha_def
  have ha : 0 < a := ENNReal.toReal_pos (by simp [hη.ne']) (ENNReal.div_ne_top hηt two_ne_zero)
  set J : Set (Sph n) → EuclideanSpace ℝ (Fin m) := fun P =>
    cutoff a (sphereMeasure n P).toReal • g (c P) with hJ_def
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuous.continuousOn
  have hJ : ∀ w ∈ leaves N,
      Continuous fun p : {p : PartitionSpace n N // IsConstrained V p} => J (piece p.1 w) := by
    intro w hw
    have hs : Continuous fun p : {p : PartitionSpace n N // IsConstrained V p} =>
        sphereMeasure n (piece p.1 w) :=
      (continuous_sphereMeasure_piece (mem_leaves.1 hw)).comp continuous_subtype_val
    have ht : Continuous fun p : {p : PartitionSpace n N // IsConstrained V p} =>
        (sphereMeasure n (piece p.1 w)).toReal :=
      ENNReal.continuousOn_toReal.comp_continuous hs fun p => measure_ne_top _ _
    have hα : Continuous fun p : {p : PartitionSpace n N // IsConstrained V p} =>
        cutoff a (sphereMeasure n (piece p.1 w)).toReal := (continuous_cutoff a).comp ht
    rw [continuous_iff_continuousAt]
    intro p₀
    by_cases h : η / 2 < sphereMeasure n (piece p₀.1 w)
    · have hU : {p : {p : PartitionSpace n N // IsConstrained V p} |
          η / 2 < sphereMeasure n (piece p.1 w)} ∈ 𝓝 p₀ :=
        (isOpen_lt continuous_const hs).mem_nhds h
      have hc := (hcont w hw).continuousAt hU
      exact hα.continuousAt.smul (g.continuous.continuousAt.comp hc)
    · push_neg at h
      have h0 : cutoff a (sphereMeasure n (piece p₀.1 w)).toReal = 0 :=
        cutoff_eq_zero ha.le ((ENNReal.toReal_le_toReal (measure_ne_top _ _)
          (ENNReal.div_ne_top hηt two_ne_zero)).2 h)
      show Tendsto _ _ _
      simp only [hJ_def, h0, zero_smul]
      refine squeeze_zero_norm (a := fun p => cutoff a (sphereMeasure n (piece p.1 w)).toReal * M)
        (fun p => ?_) ?_
      · rw [norm_smul, Real.norm_of_nonneg (cutoff_nonneg _ _)]
        exact mul_le_mul_of_nonneg_left (hM _ trivial) (cutoff_nonneg _ _)
      · simpa [h0] using (hα.tendsto p₀).mul_const M
  obtain ⟨p, hpV, z, hz⟩ := klartag_partition_sphere V hV J hJ
  set H := (leaves N).filter fun w => η ≤ sphereMeasure n (piece p w) with hH_def
  have hcz : ∀ w ∈ H, g (c (piece p w)) = z := by
    intro w hw
    rw [Finset.mem_filter] at hw
    have h1 : cutoff a (sphereMeasure n (piece p w)).toReal = 1 := by
      refine cutoff_eq_one ha ?_
      have : 2 * a = η.toReal := by
        rw [ha_def, ENNReal.toReal_div]; simp; ring
      rw [this]
      exact (ENNReal.toReal_le_toReal hηt (measure_ne_top _ _)).2 hw.2
    have := hz w hw.1
    simpa [hJ_def, h1] using this
  refine ⟨H, fun w => piece p w, fun w => c (piece p w), z, hcz,
    fun w => (isOpen_piece p w).measurableSet, ?_, ?_, ?_⟩
  · intro w hw w' hw' hne
    have h1 := (Finset.mem_filter.1 hw).1
    have h2 := (Finset.mem_filter.1 hw').1
    exact disjoint_piece p ((mem_leaves.1 h1).trans (mem_leaves.1 h2).symm) hne
  · have hsplit := Finset.sum_filter_add_sum_filter_not (leaves N)
      (fun w => η ≤ sphereMeasure n (piece p w)) fun w => sphereMeasure n (piece p w)
    rw [sum_sphereMeasure_piece] at hsplit
    have hlight : ∑ w ∈ (leaves N).filter (fun w => ¬ η ≤ sphereMeasure n (piece p w)),
        sphereMeasure n (piece p w) ≤ ENNReal.ofReal ε := by
      calc _ ≤ ∑ w ∈ (leaves N).filter (fun w => ¬ η ≤ sphereMeasure n (piece p w)), η :=
            Finset.sum_le_sum fun w hw => (not_le.1 (Finset.mem_filter.1 hw).2).le
        _ ≤ ∑ w ∈ leaves N, η := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = 2 ^ N * η := by rw [Finset.sum_const, card_leaves, nsmul_eq_mul]; norm_cast
        _ = ENNReal.ofReal ε := ENNReal.mul_div_cancel h2N0 h2Nt
    rw [← hsplit]
    exact add_le_add le_rfl hlight
  · intro w hw r
    exact hloc p hpV w (Finset.mem_filter.1 hw).1 (Finset.mem_filter.1 hw).2 r

end BallWaist
