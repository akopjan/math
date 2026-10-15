module

public import RequestProject.Waist.Sphere

/-!
# The final approximation step of the proof (end of Section 6)

If, for every `δ > 0`, the `ε`-neighbourhood of the "thick fibre" `f⁻¹(B(z, δ))` has measure
at least `w` for some `z`, then some genuine fibre `f⁻¹(z)` has an `ε`-neighbourhood of measure
at least `w`.  Consequently the waist inequality passes to uniform limits of maps: this is the
argument which, in the paper, extends the theorem from generic smooth maps to all continuous
maps.
-/

@[expose] public section

noncomputable section

namespace Waist

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

variable {n k : ℕ}

/-- The compactness argument at the end of the paper: thick fibres with large neighbourhoods
produce a fibre with a large neighbourhood. -/
theorem exists_fiber_of_thick_fibers (f : C(Sph n, EuclideanSpace ℝ (Fin k))) (ε : ℝ)
    (w : ℝ≥0∞) (h : ∀ δ > 0, ∃ z, w ≤ sphereMeasure n (tube (f ⁻¹' closedBall z δ) ε)) :
    ∃ z, w ≤ sphereMeasure n (tube (f ⁻¹' {z}) ε) := by
  by_cases hw : w = 0
  · exact ⟨0, by simp [hw]⟩
  choose z hz using fun m : ℕ => h (1 / ((m : ℝ) + 1)) (by positivity)
  have hne : ∀ m, ∃ y, f y ∈ closedBall (z m) (1 / ((m : ℝ) + 1)) := by
    intro m
    by_contra hc
    push_neg at hc
    have he : f ⁻¹' closedBall (z m) (1 / ((m : ℝ) + 1)) = ∅ :=
      eq_empty_of_forall_notMem fun y hy => hc y hy
    have := hz m
    rw [he, tube_empty, measure_empty] at this
    exact hw (nonpos_iff_eq_zero.1 this)
  choose y hy using hne
  obtain ⟨R, hR⟩ := (isCompact_range f.continuous).isBounded.subset_closedBall 0
  have hzb : ∀ m, z m ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) (R + 1) := by
    intro m
    have h1 : dist (f (y m)) (z m) ≤ 1 / ((m : ℝ) + 1) := hy m
    have h2 : dist (f (y m)) 0 ≤ R := hR (mem_range_self _)
    have h3 : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    rw [mem_closedBall]
    calc dist (z m) 0 ≤ dist (z m) (f (y m)) + dist (f (y m)) 0 := dist_triangle _ _ _
      _ ≤ 1 + R := by rw [dist_comm] at h1; linarith
      _ = R + 1 := by ring
  obtain ⟨z₀, -, φ, hφ, hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hzb
  refine ⟨z₀, ?_⟩
  set S : ℕ → Set (Sph n) := fun j => tube (f ⁻¹' closedBall z₀ (1 / ((j : ℝ) + 1))) ε with hS
  -- each `S j` has measure at least `w`
  have hSw : ∀ j, w ≤ sphereMeasure n (S j) := by
    intro j
    have hη : (0 : ℝ) < 1 / (2 * ((j : ℝ) + 1)) := by positivity
    have hδ : Tendsto (fun m => 1 / ((φ m : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
    obtain ⟨m, hm1, hm2⟩ := ((hlim.eventually (ball_mem_nhds z₀ hη)).and
      (hδ.eventually (gt_mem_nhds hη))).exists
    refine (hz (φ m)).trans (measure_mono (tube_mono ?_ ε))
    intro x hx
    simp only [mem_preimage, mem_closedBall] at hx ⊢
    have hm1' : dist (z (φ m)) z₀ < 1 / (2 * ((j : ℝ) + 1)) := hm1
    calc dist (f x) z₀ ≤ dist (f x) (z (φ m)) + dist (z (φ m)) z₀ := dist_triangle _ _ _
      _ ≤ 1 / (2 * ((j : ℝ) + 1)) + 1 / (2 * ((j : ℝ) + 1)) := by
          have := hm2.le; linarith
      _ = 1 / ((j : ℝ) + 1) := by field_simp; ring
  -- the `S j` are closed and decreasing
  have hSc : ∀ j, IsClosed (S j) := fun j =>
    isClosed_tube (isClosed_closedBall.preimage f.continuous) ε
  have hSanti : Antitone S := by
    intro i j hij
    refine tube_mono (preimage_mono (closedBall_subset_closedBall ?_)) ε
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hinter : sphereMeasure n (⋂ j, S j) = ⨅ j, sphereMeasure n (S j) :=
    hSanti.measure_iInter (fun j => (hSc j).measurableSet.nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩
  -- the intersection is contained in the neighbourhood of the fibre over `z₀`
  have hsub : (⋂ j, S j) ⊆ tube (f ⁻¹' {z₀}) ε := by
    intro x hx
    rw [mem_iInter] at hx
    have hx' : ∀ j : ℕ, ∃ y ∈ f ⁻¹' closedBall z₀ (1 / ((j : ℝ) + 1)), geoDist x y ≤ ε := hx
    choose u hu hud using hx'
    obtain ⟨a, -, ψ, hψ, hulim⟩ := isCompact_univ.tendsto_subseq (fun j => mem_univ (u j))
    refine ⟨a, ?_, ?_⟩
    · have hfa : Tendsto (f ∘ u ∘ ψ) atTop (𝓝 (f a)) := (f.continuous.tendsto a).comp hulim
      have hfz : Tendsto (f ∘ u ∘ ψ) atTop (𝓝 z₀) := by
        rw [tendsto_iff_dist_tendsto_zero]
        have hδ : Tendsto (fun j => 1 / ((ψ j : ℝ) + 1)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat).comp hψ.tendsto_atTop
        refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hδ
        exact hu (ψ j)
      exact tendsto_nhds_unique hfa hfz
    · have h1 := (continuous_geoDist.tendsto (x, a)).comp
        ((tendsto_const_nhds (x := x)).prodMk_nhds hulim)
      exact le_of_tendsto' h1 fun j => hud (ψ j)
  calc w ≤ ⨅ j, sphereMeasure n (S j) := le_iInf hSw
    _ = sphereMeasure n (⋂ j, S j) := hinter.symm
    _ ≤ sphereMeasure n (tube (f ⁻¹' {z₀}) ε) := measure_mono hsub

/-- The waist estimate passes to uniform limits: if `f` can be uniformly approximated by maps
having a fibre whose `ε`-neighbourhood has measure at least `w`, then so does `f`. -/
theorem exists_fiber_of_uniform_approx (f : C(Sph n, EuclideanSpace ℝ (Fin k))) (ε : ℝ)
    (w : ℝ≥0∞) (h : ∀ δ > 0, ∃ g : C(Sph n, EuclideanSpace ℝ (Fin k)),
      (∀ x, dist (g x) (f x) ≤ δ) ∧ ∃ z, w ≤ sphereMeasure n (tube (g ⁻¹' {z}) ε)) :
    ∃ z, w ≤ sphereMeasure n (tube (f ⁻¹' {z}) ε) := by
  refine exists_fiber_of_thick_fibers f ε w fun δ hδ => ?_
  obtain ⟨g, hg, z, hz⟩ := h δ hδ
  refine ⟨z, hz.trans (measure_mono (tube_mono ?_ ε))⟩
  intro x hx
  simp only [mem_preimage, mem_singleton_iff] at hx
  simp only [mem_preimage, mem_closedBall]
  rw [dist_comm, ← hx]
  exact hg x

end Waist
