module

public import RequestProject.Waist.CenterSelection

/-!
# Gromov's waist inequality for `0 < k < n`, following Klartag

The localization argument on the sphere: the pancake net (`klartag_pancake_net`), the
topological step (`klartag_partition_sphere`) and the continuous choice of centers
(`klartag_centers_sphere`) give the waist inequality up to an error `ε`
(`waist_approx_sphere`, Klartag's Proposition 4.2); the limit `ε → 0`
(`waist_of_waist_approx`) gives Gromov's theorem (`gromov_waist_klartag`).
-/

@[expose] public section

noncomputable section

namespace Waist

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

/-- **Klartag's Proposition 4.2 on the sphere.**  For every `ε > 0` some fibre of `f` satisfies
the waist inequality up to an error `ε` in the radius and in the volume. -/
theorem waist_approx_sphere {k : ℕ} (hk0 : 0 < k) (hk : k < n)
    (f : C(Sph n, EuclideanSpace ℝ (Fin k))) {ε : ℝ} (hε : 0 < ε) :
    ∃ z, ∀ r : ℝ, waistProfile n k r ≤
      sphereMeasure n (tube (f ⁻¹' {z}) (r + ε)) + ENNReal.ofReal ε := by
  set σu := sphereMeasure n univ with hσu
  have hσ0 : σu ≠ 0 := sphereMeasure_univ_ne_zero
  have hσt : σu ≠ ⊤ := measure_ne_top _ _
  obtain ⟨δ, hδ, hC⟩ := klartag_centers_sphere hk0 hk (half_pos hε)
  obtain ⟨N, V, hV, hpan⟩ := klartag_pancake_net hk hδ
  set η : ℝ≥0∞ := ENNReal.ofReal (ε / 2) / 2 ^ N with hη_def
  have h2N0 : (2 : ℝ≥0∞) ^ N ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2Nt : (2 : ℝ≥0∞) ^ N ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hη : 0 < η := ENNReal.div_pos (by simp [hε]) h2Nt
  have hηt : η ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofReal_ne_top h2N0
  obtain ⟨c, hcont, hloc⟩ := hC N V hV hpan η hη
  set a : ℝ := (η / 2).toReal with ha_def
  have ha : 0 < a := ENNReal.toReal_pos (by simp [hη.ne']) (ENNReal.div_ne_top hηt two_ne_zero)
  set J : Set (Sph n) → EuclideanSpace ℝ (Fin k) := fun P =>
    cutoff a (sphereMeasure n P).toReal • f (c P) with hJ_def
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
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
      exact hα.continuousAt.smul (f.continuous.continuousAt.comp hc)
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
  refine ⟨z, fun r => ?_⟩
  set T := tube (f ⁻¹' {z}) (r + ε) with hT_def
  have hTm : MeasurableSet T :=
    (isClosed_tube ((isClosed_singleton).preimage f.continuous) _).measurableSet
  set H := (leaves N).filter fun w => η ≤ sphereMeasure n (piece p w) with hH_def
  -- on heavy pieces the center lies in the fibre over `z`
  have hcz : ∀ w ∈ H, f (c (piece p w)) = z := by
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
  have hlocH : ∀ w ∈ H, waistProfile n k r * sphereMeasure n (piece p w) ≤
      σu * sphereMeasure n (piece p w ∩ T) +
        ENNReal.ofReal (ε / 2) * sphereMeasure n (piece p w) := by
    intro w hw
    have hw' := Finset.mem_filter.1 hw
    have hsub : piece p w ∩ tube {c (piece p w)} (r + ε / 2) ⊆ piece p w ∩ T := by
      refine inter_subset_inter_right _ ((tube_mono ?_ _).trans (tube_mono_radius (by linarith)))
      rintro _ rfl
      exact hcz w hw
    exact (hloc p hpV w hw'.1 hw'.2 r).trans
      (add_le_add (mul_le_mul' le_rfl (measure_mono hsub)) le_rfl)
  have hdisj : (H : Set (List Bool)).PairwiseDisjoint fun w => piece p w ∩ T := by
    intro w hw w' hw' hne
    have h1 := (Finset.mem_filter.1 hw).1
    have h2 := (Finset.mem_filter.1 hw').1
    exact (disjoint_piece p ((mem_leaves.1 h1).trans (mem_leaves.1 h2).symm) hne).mono
      inter_subset_left inter_subset_left
  have hsumT : ∑ w ∈ H, sphereMeasure n (piece p w ∩ T) ≤ sphereMeasure n T := by
    rw [← measure_biUnion_finset hdisj fun w _ => (isOpen_piece p w).measurableSet.inter hTm]
    exact measure_mono (iUnion₂_subset fun _ _ => inter_subset_right)
  have hsplit := Finset.sum_filter_add_sum_filter_not (leaves N)
    (fun w => η ≤ sphereMeasure n (piece p w)) fun w => sphereMeasure n (piece p w)
  rw [sum_sphereMeasure_piece] at hsplit
  have hH_le : ∑ w ∈ H, sphereMeasure n (piece p w) ≤ σu := by
    rw [hσu, ← hsplit]; exact le_self_add
  have hlight : ∑ w ∈ (leaves N).filter (fun w => ¬ η ≤ sphereMeasure n (piece p w)),
      sphereMeasure n (piece p w) ≤ ENNReal.ofReal (ε / 2) := by
    calc _ ≤ ∑ w ∈ (leaves N).filter (fun w => ¬ η ≤ sphereMeasure n (piece p w)), η :=
          Finset.sum_le_sum fun w hw => (not_le.1 (Finset.mem_filter.1 hw).2).le
      _ ≤ ∑ w ∈ leaves N, η := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = 2 ^ N * η := by rw [Finset.sum_const, card_leaves, nsmul_eq_mul]; norm_cast
      _ = ENNReal.ofReal (ε / 2) := ENNReal.mul_div_cancel h2N0 h2Nt
  have hW : waistProfile n k r ≤ σu := measure_mono (subset_univ _)
  have hmain : σu * waistProfile n k r ≤ σu * (sphereMeasure n T + ENNReal.ofReal ε) := by
    calc σu * waistProfile n k r = waistProfile n k r * ∑ w ∈ H, sphereMeasure n (piece p w) +
          waistProfile n k r * ∑ w ∈ (leaves N).filter
            (fun w => ¬ η ≤ sphereMeasure n (piece p w)), sphereMeasure n (piece p w) := by
          rw [← mul_add, hsplit, mul_comm]
      _ ≤ (σu * sphereMeasure n T + ENNReal.ofReal (ε / 2) * σu) +
          σu * ENNReal.ofReal (ε / 2) := by
          refine add_le_add ?_ (mul_le_mul' hW hlight)
          rw [Finset.mul_sum]
          calc _ ≤ ∑ w ∈ H, (σu * sphereMeasure n (piece p w ∩ T) +
                ENNReal.ofReal (ε / 2) * sphereMeasure n (piece p w)) :=
                Finset.sum_le_sum hlocH
            _ = σu * ∑ w ∈ H, sphereMeasure n (piece p w ∩ T) +
                ENNReal.ofReal (ε / 2) * ∑ w ∈ H, sphereMeasure n (piece p w) := by
                rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            _ ≤ _ := by gcongr
      _ = σu * (sphereMeasure n T + ENNReal.ofReal ε) := by
          have : ENNReal.ofReal ε = ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
          rw [this]; ring
  exact (ENNReal.mul_le_mul_iff_right hσ0 hσt).1 hmain

/-- **Gromov's waist inequality for `0 < k < n`, following Klartag.** -/
theorem gromov_waist_klartag {k : ℕ} (hk0 : 0 < k) (hk : k < n)
    (f : C(Sph n, EuclideanSpace ℝ (Fin k))) :
    ∃ z, ∀ ε > 0,
      sphereMeasure n (tube (equator n k) ε) ≤ sphereMeasure n (tube (f ⁻¹' {z}) ε) := by
  obtain ⟨z, hz⟩ := waist_of_waist_approx f fun ε hε => waist_approx_sphere hk0 hk f hε
  exact ⟨z, fun ε _ => hz ε⟩

end Waist
