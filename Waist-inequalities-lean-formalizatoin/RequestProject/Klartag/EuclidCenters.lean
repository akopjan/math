module

public import RequestProject.Klartag.EuclidPartition
public import RequestProject.Klartag.Centers

/-!
# Continuous choice of centers for the pieces of Klartag's partitions of `ℝⁿ`

The pieces `tpiece R p w = eucl (piece p w) ∩ R Bⁿ` of constrained partitions are (up to null
sets) compact convex `(ℓ, δ)`-pancakes.  Their center sets `centerSet φ I δ ε` are convex, and a
point given by `core_center` for one piece is a center of all pieces close to it in measure.  The
selection theorem for convex-valued maps with locally constant selections then gives a center map
which is continuous in the configuration (`euclid_centers`).
-/

@[expose] public section

noncomputable section

namespace Klartag

open MeasureTheory Metric Set Filter Topology Waist
open scoped ENNReal

variable {n : ℕ}

/-- Subsets of `ℝⁿ`, with the pseudometric `ν(S ∆ T)`. -/
structure MSets (ν : Measure (EE n)) where
  /-- A set, as an element of `MSets ν`. -/
  ofSet ::
  /-- The underlying set. -/
  toSet : Set (EE n)

instance {ν : Measure (EE n)} [IsFiniteMeasure ν] : PseudoMetricSpace (MSets ν) where
  dist S T := (ν (symmDiff S.toSet T.toSet)).toReal
  dist_self S := by simp
  dist_comm S T := by simp only [symmDiff_comm]
  dist_triangle S T U := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (measure_symmDiff_le _ _ _)

theorem normalSpace_of_pmetric (Y : Type*) [PseudoMetricSpace Y] : NormalSpace Y :=
  inferInstance

theorem MSets.dist_def {ν : Measure (EE n)} [IsFiniteMeasure ν] (S T : MSets ν) :
    dist S T = (ν (symmDiff S.toSet T.toSet)).toReal := rfl

/-- The piece `w` of the partition `p`, cut off by the ball `R Bⁿ`. -/
def tpiece {N : ℕ} (R : ℝ) (p : PartitionSpace n N) (w : List Bool) : Set (EE n) :=
  eucl (piece p w) ∩ closedBall 0 R

theorem measurableSet_tpiece {N : ℕ} (R : ℝ) (p : PartitionSpace n N) (w : List Bool) :
    MeasurableSet (tpiece R p w) :=
  (isOpen_eucl_piece p w).measurableSet.inter measurableSet_closedBall

theorem convex_tpiece {N : ℕ} (R : ℝ) (p : PartitionSpace n N) (w : List Bool) :
    Convex ℝ (tpiece R p w) :=
  (convex_eucl_piece p w).inter (convex_closedBall _ _)

theorem measure_symmDiff_closure_tpiece {ν : Measure (EE n)} (hν : ν ≪ volume) {N : ℕ} (R : ℝ)
    (p : PartitionSpace n N) (w : List Bool) :
    ν (symmDiff (closure (eucl (piece p w)) ∩ closedBall 0 R) (tpiece R p w)) = 0 := by
  refine hν (measure_mono_null ?_ (Convex.addHaar_frontier volume (convex_eucl_piece p w)))
  intro x hx
  rcases Set.mem_symmDiff.1 hx with ⟨⟨hxc, hxB⟩, hxT⟩ | ⟨⟨hxA, hxB⟩, hxQ⟩
  · refine ⟨hxc, fun hxi => hxT ⟨?_, hxB⟩⟩
    rwa [(isOpen_eucl_piece p w).interior_eq] at hxi
  · exact absurd ⟨subset_closure hxA, hxB⟩ hxQ

theorem tendsto_measure_symmDiff_tpiece {N : ℕ} {w : List Bool} (hw : w.length = N)
    {ν : Measure (EE n)} [IsFiniteMeasure ν] (hν : ν ≪ volume) (R : ℝ) (p₀ : PartitionSpace n N) :
    Tendsto (fun p => ν (symmDiff (tpiece R p w) (tpiece R p₀ w))) (𝓝 p₀) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measure_symmDiff_eucl_piece hw hν p₀) (fun _ => zero_le) (fun p => ?_)
  refine measure_mono ?_
  rw [tpiece, tpiece, ← Set.inter_symmDiff_distrib_right]
  exact inter_subset_left

/-- **Continuous choice of centers.** -/
theorem euclid_centers {ℓ : ℕ} (hℓn : ℓ ≤ n) {φ : EE n → ℝ} (hφm : Measurable φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφl : LogConcave φ) {I : ℝ → ℝ} (hI1 : ∀ r, I r ≤ 1)
    (hpeak : PeakProperty φ ℓ I) {δ ε : ℝ} (hsupm : Measurable (supB φ δ)) (hδ : 0 ≤ δ)
    (hδε : δ ≤ ε) (hε : 0 < ε)
    (hfin : ∫⁻ x, supB φ δ x < ⊤) {N : ℕ} (V : ℕ → Submodule ℝ (Waist.E n)) (R : ℝ)
    (hpan : ∀ p : PartitionSpace n N, IsConstrained V p → ∀ w ∈ leaves N,
      IsPancake ℓ δ (closure (eucl (piece p w)) ∩ closedBall 0 R))
    {θ : ℝ≥0∞} (hθ : 0 < θ) :
    ∃ c : Set (EE n) → EE n,
      (∀ w ∈ leaves N, ContinuousOn
        (fun p : {p : PartitionSpace n N // IsConstrained V p} => c (tpiece R p.1 w))
        {p | θ < ∫⁻ x in tpiece R p.1 w, infB φ δ x}) ∧
      ∀ p : PartitionSpace n N, IsConstrained V p → ∀ w ∈ leaves N,
        θ < ∫⁻ x in tpiece R p w, infB φ δ x →
          c (tpiece R p w) ∈ centerSet φ I δ ε (tpiece R p w) := by
  set ν : Measure (EE n) := volume.withDensity (supB φ δ) with hν_def
  haveI : IsFiniteMeasure ν := ⟨by
    rw [hν_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hfin⟩
  have hνac : ν ≪ volume := withDensity_absolutelyContinuous _ _
  have hνS : ∀ S, ν S = ∫⁻ x in S, supB φ δ x := fun S => withDensity_apply' _ S
  have hinf_fin : ∀ S : Set (EE n), ∫⁻ x in S, infB φ δ x ≠ ⊤ := fun S =>
    ne_top_of_le_ne_top hfin.ne ((lintegral_mono fun x => infB_le_supB hδ x).trans
      (setLIntegral_le_lintegral _ _))
  set X : Set (MSets ν) := {S | MeasurableSet S.toSet ∧ Convex ℝ S.toSet ∧
      (∃ Q : Set (EE n), IsCompact Q ∧ Convex ℝ Q ∧ IsPancake ℓ δ Q ∧
        ν (symmDiff Q S.toSet) = 0) ∧
      θ < ∫⁻ x in S.toSet, infB φ δ x} with hX_def
  set t : X → Set (EE n) := fun S => centerSet φ I δ ε S.1.toSet with ht_def
  have ht : ∀ S, Convex ℝ (t S) := fun S => convex_centerSet hsupm hφ0 hφl I ε S.2.1 S.2.2.1
  have hloc : ∀ S : X, ∃ v, ∀ᶠ T in 𝓝 S, v ∈ t T := by
    rintro ⟨S, hSm, hSc, ⟨Q, hQc, hQv, hQp, hQS⟩, hSθ⟩
    have hQfin : ∫⁻ x in Q, supB φ δ x < ⊤ := (setLIntegral_le_lintegral _ _).trans_lt hfin
    obtain ⟨x₀, hx₀⟩ := core_center hℓn hφm hφ0 hpeak hQc hQv hQp hQfin
    have hθt : θ ≠ ⊤ := ne_top_of_lt hSθ
    set ρ : ℝ := ε * θ.toReal / 4 with hρ_def
    have hθr : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθt
    have hρ : 0 < ρ := by positivity
    have hρθ : 2 * ENNReal.ofReal ρ ≤ ENNReal.ofReal ε * θ := by
      calc 2 * ENNReal.ofReal ρ = ENNReal.ofReal (2 * ρ) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        _ ≤ ENNReal.ofReal (ε * θ.toReal) := by
            apply ENNReal.ofReal_le_ofReal
            rw [hρ_def]; nlinarith
        _ = ENNReal.ofReal ε * θ := by rw [ENNReal.ofReal_mul hε.le, ENNReal.ofReal_toReal hθt]
    refine ⟨x₀, ?_⟩
    rw [Metric.eventually_nhds_iff]
    refine ⟨ρ, hρ, ?_⟩
    rintro ⟨T, hTm, hTc, hTQ, hTθ⟩ hdist
    rw [Subtype.dist_eq, MSets.dist_def] at hdist
    have hD : ν (symmDiff T.toSet S.toSet) < ENNReal.ofReal ρ := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
      exact (ENNReal.ofReal_lt_ofReal_iff hρ).2 hdist
    have hQT : ν (symmDiff Q T.toSet) ≤ ENNReal.ofReal ρ := by
      calc ν (symmDiff Q T.toSet) ≤ ν (symmDiff Q S.toSet) + ν (symmDiff S.toSet T.toSet) :=
            measure_symmDiff_le _ _ _
        _ = ν (symmDiff T.toSet S.toSet) := by rw [hQS, zero_add, symmDiff_comm]
        _ ≤ _ := hD.le
    refine mem_centerSet_of_symmDiff hI1 hδ hδε hε hx₀ ?_ (hinf_fin _)
    rw [← hνS]
    calc 2 * ν (symmDiff Q T.toSet) ≤ 2 * ENNReal.ofReal ρ := by gcongr
      _ ≤ ENNReal.ofReal ε * θ := hρθ
      _ ≤ ENNReal.ofReal ε * ∫⁻ x in T.toSet, infB φ δ x := by gcongr
  haveI : NormalSpace X := normalSpace_of_pmetric X
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const ht hloc
  classical
  set c : Set (EE n) → EE n := fun S =>
    if h : MSets.ofSet (ν := ν) S ∈ X then g ⟨MSets.ofSet S, h⟩ else 0 with hc_def
  have hmemX : ∀ p : PartitionSpace n N, IsConstrained V p → ∀ w ∈ leaves N,
      θ < ∫⁻ x in tpiece R p w, infB φ δ x → MSets.ofSet (ν := ν) (tpiece R p w) ∈ X :=
    fun p hp w hw hlt => ⟨measurableSet_tpiece R p w, convex_tpiece R p w,
      ⟨_, (isCompact_closedBall _ _).inter_left isClosed_closure,
        (convex_eucl_piece p w).closure.inter (convex_closedBall _ _), hpan p hp w hw,
        measure_symmDiff_closure_tpiece hνac R p w⟩, hlt⟩
  refine ⟨c, fun w hw => ?_, fun p hp w hw hlt => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    set U := {p : {p : PartitionSpace n N // IsConstrained V p} |
      θ < ∫⁻ x in tpiece R p.1 w, infB φ δ x}
    have hφ : Continuous fun q : U => MSets.ofSet (ν := ν) (tpiece R q.1.1 w) := by
      rw [continuous_iff_continuousAt]
      intro q₀
      rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
      have h1 := tendsto_measure_symmDiff_tpiece (mem_leaves.1 hw) hνac R q₀.1.1
      have h2 : Continuous fun q : U => q.1.1 :=
        continuous_subtype_val.comp continuous_subtype_val
      have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h1.comp h2.continuousAt)
      simpa [MSets.dist_def, Function.comp_def] using h3
    have hφX : Continuous fun q : U => (⟨MSets.ofSet (tpiece R q.1.1 w),
        hmemX q.1.1 q.1.2 w hw q.2⟩ : X) := hφ.subtype_mk _
    have heq : U.domRestrict (fun p : {p : PartitionSpace n N // IsConstrained V p} =>
        c (tpiece R p.1 w)) = fun q : U => g ⟨MSets.ofSet (tpiece R q.1.1 w),
          hmemX q.1.1 q.1.2 w hw q.2⟩ := by
      funext q
      simp only [Set.domRestrict_apply, hc_def, dif_pos (hmemX q.1.1 q.1.2 w hw q.2)]
    rw [heq]
    exact g.continuous.comp hφX
  · have := hg ⟨MSets.ofSet (tpiece R p w), hmemX p hp w hw hlt⟩
    simp only [hc_def, dif_pos (hmemX p hp w hw hlt)]
    exact this

end Klartag
