module

public import RequestProject.Klartag.EuclidCenters

/-!
# Klartag's Proposition 4.2

For a continuous log-concave probability density `φ` with the `(B, ℓ, I)`-peak property, a
bounded continuous `f : ℝⁿ → ℝˡ` (`1 ≤ ℓ < n`) and `0 < ε < 1/2` there is `t` with
`μ(f⁻¹(t) + rB) ≥ I(r - ε) - 4ε` for `ε < r < 1/ε`.

The proof: partition `ℝⁿ` by Theorem 3.1 into pieces that are pancakes inside `RBⁿ`
(Proposition 3.2), choose centers continuously (Lemma 4.3 and the selection theorem), and equalize
the values of `f` at the centers of all heavy pieces.
-/

@[expose] public section

noncomputable section

namespace Klartag

open MeasureTheory Metric Set Filter Topology Waist
open scoped ENNReal Pointwise

variable {n : ℕ}

theorem exists_measure_compl_closedBall_lt {μ : Measure (EE n)} [IsFiniteMeasure μ] {e : ℝ≥0∞}
    (he : 0 < e) : ∃ R : ℝ, μ (closedBall (0 : EE n) R)ᶜ < e := by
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
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds he)).exists
  exact ⟨k, hk⟩

/-- **The localization step of Klartag's Proposition 4.2**, isolated from the final estimate.

For a log-concave probability density `φ` with the `(B, ℓ, I)`-peak property and a bounded
continuous `f`, at smoothing scale `δ < ε` there are a value `z`, finitely many pairwise disjoint
measurable pieces `T w` (`w ∈ H`, the "heavy" leaves of a constrained partition) and points
`c w` such that

* `f (c w) = z` for every `w ∈ H`;
* `c w` is a Klartag center of `T w`, i.e. `c w ∈ centerSet φ I δ ε (T w)`: for `r ∈ [ε, 1/ε]`,
  `(I(r - ε) - ε) · ∫_{T w} φ_δ ≤ ∫_{T w ∩ B(c w, r)} φ^δ`;
* the pieces carry almost all the mass: `1 ≤ 2ε + ∑_{w ∈ H} ∫_{T w} φ_δ`.

Only measurability of `φ` and of `φ^δ = supB φ δ` is used (not continuity); this is what allows
the flat density of a convex body (`FlatHausdorff.lean`).  `prop42` (the neighbourhood estimate)
and the Hausdorff-measure bound for fibres both start from this statement. -/
theorem prop42_pieces {ℓ : ℕ} (hℓn : ℓ < n) {φ : EE n → ℝ} (hφm : Measurable φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφl : LogConcave φ) (hφ1 : ∫⁻ x, ENNReal.ofReal (φ x) = 1)
    {I : ℝ → ℝ} (hI1 : ∀ r, I r ≤ 1) (hpeak : PeakProperty φ ℓ I) (f : EE n → EE ℓ)
    (hf : Continuous f) (hfb : ∃ M, ∀ x, ‖f x‖ ≤ M) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδε : δ < ε) (hsupm : Measurable (supB φ δ)) (hfin : ∫⁻ x, supB φ δ x < ⊤)
    (hsmooth : ∀ A : Set (EE n),
      ∫⁻ x in A, supB φ δ x ≤ ENNReal.ofReal ε + ∫⁻ x in A, infB φ δ x) :
    ∃ (z : EE ℓ) (H : Finset (List Bool)) (T : List Bool → Set (EE n)) (c : List Bool → EE n),
      (∀ w ∈ H, MeasurableSet (T w)) ∧ (H : Set (List Bool)).PairwiseDisjoint T ∧
      (∀ w ∈ H, 0 < ∫⁻ x in T w, infB φ δ x) ∧ (∀ w ∈ H, f (c w) = z) ∧
      (∀ w ∈ H, c w ∈ centerSet φ I δ ε (T w)) ∧
      1 ≤ ENNReal.ofReal (2 * ε) + ∑ w ∈ H, ∫⁻ x in T w, infB φ δ x := by
  set m : Measure (EE n) := volume.withDensity (infB φ δ) with hm_def
  set ν : Measure (EE n) := volume.withDensity (supB φ δ) with hν_def
  set μ : Measure (EE n) := volume.withDensity (fun x => ENNReal.ofReal (φ x)) with hμ_def
  have hmS : ∀ S, m S = ∫⁻ x in S, infB φ δ x := fun S => withDensity_apply' _ S
  have hνS : ∀ S, ν S = ∫⁻ x in S, supB φ δ x := fun S => withDensity_apply' _ S
  have hμS : ∀ S, μ S = ∫⁻ x in S, ENNReal.ofReal (φ x) := fun S => withDensity_apply' _ S
  have hνfin : ν univ < ⊤ := by rw [hνS, Measure.restrict_univ]; exact hfin
  haveI : IsFiniteMeasure ν := ⟨hνfin⟩
  have hmν : ∀ S, m S ≤ ν S := fun S => by
    rw [hmS, hνS]; exact lintegral_mono fun x => infB_le_supB hδ0.le x
  haveI : IsFiniteMeasure m := ⟨(hmν univ).trans_lt hνfin⟩
  have hmac : m ≪ volume := withDensity_absolutelyContinuous _ _
  have hνac : ν ≪ volume := withDensity_absolutelyContinuous _ _
  have hself : ∀ x : EE n, dist x x ≤ δ := fun x => by rw [dist_self]; exact hδ0.le
  have hmμ : ∀ S, m S ≤ μ S := fun S => by
    rw [hmS, hμS]; exact lintegral_mono fun x => infB_le (hself x)
  have hμν : ∀ S, μ S ≤ ν S := fun S => by
    rw [hνS, hμS]; exact lintegral_mono fun x => le_supB (hself x)
  have hμ1 : μ univ = 1 := by rw [hμS, Measure.restrict_univ, hφ1]
  haveI : IsFiniteMeasure μ := ⟨by rw [hμ1]; exact ENNReal.one_lt_top⟩
  have hνsm : ∀ S, ν S ≤ ENNReal.ofReal ε + m S := fun S => by
    rw [hνS, hmS]; exact hsmooth S
  -- a large ball
  obtain ⟨R, hR⟩ := exists_measure_compl_closedBall_lt (μ := m)
    (ENNReal.ofReal_pos.2 (half_pos hε))
  -- pancake net (Proposition 3.2)
  obtain ⟨N, V, hV, hpan⟩ := euclid_pancake_net hℓn hδ0 R
  set η : ℝ≥0∞ := ENNReal.ofReal (ε / 8) / 2 ^ N with hη_def
  have h2N0 : (2 : ℝ≥0∞) ^ N ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2Nt : (2 : ℝ≥0∞) ^ N ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hη : 0 < η := ENNReal.div_pos (by simp [hε]) h2Nt
  have hηt : η ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofReal_ne_top h2N0
  -- continuous centers
  obtain ⟨c, hcont, hcen⟩ := euclid_centers hℓn.le hφm hφ0 hφl hI1 hpeak hsupm hδ0.le hδε.le hε hfin
    V R hpan (θ := η / 2) (ENNReal.half_pos hη.ne')
  set a : ℝ := (η / 2).toReal with ha_def
  have ha : 0 < a := ENNReal.toReal_pos (by simp [hη.ne']) (ENNReal.div_ne_top hηt two_ne_zero)
  obtain ⟨M, hM⟩ := hfb
  set J : Set (Sph n) → EE ℓ := fun P =>
    cutoff a (∫⁻ x in eucl P ∩ closedBall 0 R, infB φ δ x).toReal •
      f (c (eucl P ∩ closedBall 0 R)) with hJ_def
  have hJ : ∀ w ∈ leaves N,
      Continuous fun p : {p : PartitionSpace n N // IsConstrained V p} => J (piece p.1 w) := by
    intro w hw
    have hs : Continuous fun p : {p : PartitionSpace n N // IsConstrained V p} =>
        ∫⁻ x in tpiece R p.1 w, infB φ δ x := by
      have : (fun p : {p : PartitionSpace n N // IsConstrained V p} =>
          ∫⁻ x in tpiece R p.1 w, infB φ δ x) = fun p => m (tpiece R p.1 w) := by
        funext p; rw [hmS]
      rw [this, continuous_iff_continuousAt]
      intro p₀
      exact (tendsto_measure_eucl_piece_inter (mem_leaves.1 hw) hmac measurableSet_closedBall
        p₀.1).comp continuous_subtype_val.continuousAt
    have hfint : ∀ p : {p : PartitionSpace n N // IsConstrained V p},
        ∫⁻ x in tpiece R p.1 w, infB φ δ x ≠ ⊤ := fun p => by
      rw [← hmS]; exact measure_ne_top _ _
    have ht : Continuous fun p : {p : PartitionSpace n N // IsConstrained V p} =>
        (∫⁻ x in tpiece R p.1 w, infB φ δ x).toReal :=
      ENNReal.continuousOn_toReal.comp_continuous hs hfint
    have hα : Continuous fun p : {p : PartitionSpace n N // IsConstrained V p} =>
        cutoff a (∫⁻ x in tpiece R p.1 w, infB φ δ x).toReal := (continuous_cutoff a).comp ht
    rw [continuous_iff_continuousAt]
    intro p₀
    by_cases h : η / 2 < ∫⁻ x in tpiece R p₀.1 w, infB φ δ x
    · have hU : {p : {p : PartitionSpace n N // IsConstrained V p} |
          η / 2 < ∫⁻ x in tpiece R p.1 w, infB φ δ x} ∈ 𝓝 p₀ :=
        (isOpen_lt continuous_const hs).mem_nhds h
      have hc := (hcont w hw).continuousAt hU
      exact hα.continuousAt.smul (hf.continuousAt.comp hc)
    · push_neg at h
      have h0 : cutoff a (∫⁻ x in tpiece R p₀.1 w, infB φ δ x).toReal = 0 :=
        cutoff_eq_zero ha.le ((ENNReal.toReal_le_toReal (hfint p₀)
          (ENNReal.div_ne_top hηt two_ne_zero)).2 h)
      show Tendsto _ _ _
      simp only [hJ_def]
      change Tendsto (fun p : {p : PartitionSpace n N // IsConstrained V p} =>
        cutoff a (∫⁻ x in tpiece R p.1 w, infB φ δ x).toReal • f (c (tpiece R p.1 w))) _
        (𝓝 (cutoff a (∫⁻ x in tpiece R p₀.1 w, infB φ δ x).toReal • f (c (tpiece R p₀.1 w))))
      rw [h0, zero_smul]
      refine squeeze_zero_norm
        (a := fun p => cutoff a (∫⁻ x in tpiece R p.1 w, infB φ δ x).toReal * M)
        (fun p => ?_) ?_
      · rw [norm_smul, Real.norm_of_nonneg (cutoff_nonneg _ _)]
        exact mul_le_mul_of_nonneg_left (hM _) (cutoff_nonneg _ _)
      · simpa [h0] using (hα.tendsto p₀).mul_const M
  -- the topological step (Theorem 3.1)
  obtain ⟨p, hpV, z, hz⟩ := klartag_partition_sphere V hV J hJ
  obtain ⟨p, hpV, z, hz⟩ := klartag_partition_sphere V hV J hJ
  set T : List Bool → Set (EE n) := fun w => tpiece R p w with hT_def
  set H := (leaves N).filter fun w => η ≤ m (T w) with hH_def
  have hcz : ∀ w ∈ H, f (c (T w)) = z := by
    intro w hw
    rw [Finset.mem_filter] at hw
    have h1 : cutoff a (∫⁻ x in T w, infB φ δ x).toReal = 1 := by
      refine cutoff_eq_one ha ?_
      have : 2 * a = η.toReal := by
        rw [ha_def, ENNReal.toReal_div]; simp; ring
      rw [this, ← hmS]
      exact (ENNReal.toReal_le_toReal hηt (measure_ne_top _ _)).2 hw.2
    have := hz w hw.1
    simp only [hJ_def] at this
    change cutoff a (∫⁻ x in T w, infB φ δ x).toReal • f (c (T w)) = z at this
    rwa [h1, one_smul] at this
  have hsplit := Finset.sum_filter_add_sum_filter_not (leaves N)
    (fun w => η ≤ m (T w)) fun w => m (T w)
  have hsumall : ∑ w ∈ leaves N, m (T w) = m (closedBall 0 R) :=
    sum_measure_eucl_piece_inter p hmac _
  rw [hsumall] at hsplit
  have hlight : ∑ w ∈ (leaves N).filter (fun w => ¬ η ≤ m (T w)), m (T w) ≤
      ENNReal.ofReal (ε / 8) := by
    calc _ ≤ ∑ w ∈ (leaves N).filter (fun w => ¬ η ≤ m (T w)), η :=
          Finset.sum_le_sum fun w hw => (not_le.1 (Finset.mem_filter.1 hw).2).le
      _ ≤ ∑ w ∈ leaves N, η := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = 2 ^ N * η := by rw [Finset.sum_const, card_leaves, nsmul_eq_mul]; norm_cast
      _ = ENNReal.ofReal (ε / 8) := ENNReal.mul_div_cancel h2N0 h2Nt
  refine ⟨z, H, T, fun w => c (T w), fun w _ => measurableSet_tpiece R p w, ?_, ?_, hcz, ?_, ?_⟩
  · intro w hw w' hw' hne
    have hl : w.length = w'.length := (mem_leaves.1 (Finset.mem_filter.1 hw).1).trans
      (mem_leaves.1 (Finset.mem_filter.1 hw').1).symm
    exact ((disjoint_piece p hl hne).preimage normLift).mono inter_subset_left inter_subset_left
  · intro w hw
    rw [← hmS]; exact hη.trans_le (Finset.mem_filter.1 hw).2
  · intro w hw
    have hw' := Finset.mem_filter.1 hw
    exact hcen p hpV w hw'.1 (by rw [← hmS]; exact (ENNReal.half_lt_self hη.ne' hηt).trans_le hw'.2)
  · have hmB : m univ = m (closedBall 0 R) + m (closedBall (0 : EE n) R)ᶜ :=
      (measure_add_measure_compl measurableSet_closedBall).symm
    have hsum : ∑ w ∈ H, ∫⁻ x in T w, infB φ δ x = ∑ w ∈ H, m (T w) :=
      Finset.sum_congr rfl fun w _ => (hmS _).symm
    have hε3 : ENNReal.ofReal ε + ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 2) ≤
        ENNReal.ofReal (2 * ε) := by
      rw [← ENNReal.ofReal_add hε.le (by positivity), ← ENNReal.ofReal_add (by positivity)
        (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    rw [hsum]
    calc (1 : ℝ≥0∞) = μ univ := hμ1.symm
      _ ≤ ν univ := hμν univ
      _ ≤ ENNReal.ofReal ε + m univ := hνsm univ
      _ = ENNReal.ofReal ε + ((∑ w ∈ H, m (T w) +
            ∑ w ∈ (leaves N).filter (fun w => ¬ η ≤ m (T w)), m (T w)) +
            m (closedBall (0 : EE n) R)ᶜ) := by rw [hsplit, hmB]
      _ ≤ ENNReal.ofReal ε + ((∑ w ∈ H, m (T w) + ENNReal.ofReal (ε / 8)) +
            ENNReal.ofReal (ε / 2)) := by gcongr
      _ = (ENNReal.ofReal ε + ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 2)) +
            ∑ w ∈ H, m (T w) := by ring
      _ ≤ ENNReal.ofReal (2 * ε) + ∑ w ∈ H, m (T w) := by gcongr

/-- **Klartag's Proposition 4.2.** -/
theorem prop42 {ℓ : ℕ} (hℓn : ℓ < n) {φ : EE n → ℝ} (hφc : Continuous φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφl : LogConcave φ) (hφ1 : ∫⁻ x, ENNReal.ofReal (φ x) = 1)
    (hdom : ∫⁻ x, supB φ 1 x < ⊤) {I : ℝ → ℝ} (hI1 : ∀ r, I r ≤ 1)
    (hpeak : PeakProperty φ ℓ I) (f : EE n → EE ℓ) (hf : Continuous f)
    (hfb : ∃ M, ∀ x, ‖f x‖ ≤ M) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∃ t : EE ℓ, ∀ r ∈ Ioo ε (1 / ε),
      ENNReal.ofReal (I (r - ε) - 4 * ε) ≤
        volume.withDensity (fun x => ENNReal.ofReal (φ x)) (f ⁻¹' {t} + closedBall 0 r) := by
  -- smoothing (Lemma 4.1)
  obtain ⟨δ, ⟨hδ0, hδε⟩, hsmooth⟩ := exists_smoothing hφc hdom hε
  have hfin : ∫⁻ x, supB φ δ x < ⊤ :=
    (lintegral_mono fun x => supB_mono (by linarith : δ ≤ 1) x).trans_lt hdom
  -- localization
  obtain ⟨z, H, T, c, hTm, hTd, -, hcz, hcen, hmass⟩ := prop42_pieces hℓn hφc.measurable hφ0
    hφl hφ1 hI1 hpeak f hf hfb hε hδ0 hδε (measurable_supB hφc δ) hfin hsmooth
  set m : Measure (EE n) := volume.withDensity (infB φ δ) with hm_def
  set ν : Measure (EE n) := volume.withDensity (supB φ δ) with hν_def
  set μ : Measure (EE n) := volume.withDensity (fun x => ENNReal.ofReal (φ x)) with hμ_def
  have hmS : ∀ S, m S = ∫⁻ x in S, infB φ δ x := fun S => withDensity_apply' _ S
  have hνS : ∀ S, ν S = ∫⁻ x in S, supB φ δ x := fun S => withDensity_apply' _ S
  have hμS : ∀ S, μ S = ∫⁻ x in S, ENNReal.ofReal (φ x) := fun S => withDensity_apply' _ S
  haveI : IsFiniteMeasure ν := ⟨by rw [hνS, Measure.restrict_univ]; exact hfin⟩
  have hself : ∀ x : EE n, dist x x ≤ δ := fun x => by rw [dist_self]; exact hδ0.le
  have hmμ : ∀ S, m S ≤ μ S := fun S => by
    rw [hmS, hμS]; exact lintegral_mono fun x => infB_le (hself x)
  have hmν : ∀ S, m S ≤ ν S := fun S => by
    rw [hmS, hνS]; exact lintegral_mono fun x => infB_le_supB hδ0.le x
  have hμ1 : μ univ = 1 := by rw [hμS, Measure.restrict_univ, hφ1]
  haveI : IsFiniteMeasure μ := ⟨by rw [hμ1]; exact ENNReal.one_lt_top⟩
  have hνsm : ∀ S, ν S ≤ ENNReal.ofReal ε + m S := fun S => by
    rw [hνS, hmS]; exact hsmooth S
  refine ⟨z, fun r hr => ?_⟩
  set F := f ⁻¹' {z} + closedBall (0 : EE n) r with hF_def
  set β : ℝ := I (r - ε) - ε with hβ_def
  by_cases hβ : β ≤ 0
  · rw [ENNReal.ofReal_of_nonpos (by linarith)]; exact zero_le _
  push_neg at hβ
  -- the local estimates at the centers, which all lie in `f⁻¹(z)`
  have hloc : ∀ w ∈ H, ENNReal.ofReal β * m (T w) ≤ ν (T w ∩ F) := by
    intro w hw
    have hc := hcen w hw r ⟨hr.1.le, hr.2.le⟩
    rw [← hmS, ← hνS] at hc
    refine hc.trans (measure_mono (inter_subset_inter_right _ ?_))
    intro x hx
    refine ⟨c w, by simp [hcz w hw], x - c w, ?_, add_sub_cancel _ _⟩
    simpa [dist_eq_norm] using hx
  have hsumν : ∑ w ∈ H, ν (T w ∩ F) ≤ ν F := by
    calc ∑ w ∈ H, ν (T w ∩ F) = ∑ w ∈ H, ν.restrict F (T w) :=
          Finset.sum_congr rfl fun w hw => (Measure.restrict_apply (hTm w hw)).symm
      _ = ν.restrict F (⋃ w ∈ H, T w) := (measure_biUnion_finset hTd hTm).symm
      _ ≤ ν.restrict F univ := measure_mono (subset_univ _)
      _ = ν F := by rw [Measure.restrict_apply_univ]
  have hmain : ENNReal.ofReal β * ∑ w ∈ H, m (T w) ≤ ν F := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hloc).trans hsumν
  -- pass to real numbers
  have hSt : ∑ w ∈ H, m (T w) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun w _ => ne_top_of_le_ne_top (measure_ne_top ν _) (hmν _)
  set S := (∑ w ∈ H, m (T w)).toReal
  have r1 : 1 ≤ 2 * ε + S := by
    have h : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * ε) + ∑ w ∈ H, m (T w) := by
      simpa only [← hmS] using hmass
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hSt⟩) h
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top hSt, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_one] at this
  have r2 : β * S ≤ (ν F).toReal := by
    have := ENNReal.toReal_mono (measure_ne_top _ _) hmain
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ.le] at this
  have r3 : (ν F).toReal ≤ ε + (μ F).toReal := by
    have h := (hνsm F).trans (add_le_add le_rfl (hmμ F))
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
      measure_ne_top _ _⟩) h
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
      ENNReal.toReal_ofReal hε.le] at this
  have hβ1 : β ≤ 1 := by have := hI1 (r - ε); rw [hβ_def]; linarith
  have h8 : β * (1 - 2 * ε) ≤ β * S := mul_le_mul_of_nonneg_left (by linarith) hβ.le
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  nlinarith

end Klartag
