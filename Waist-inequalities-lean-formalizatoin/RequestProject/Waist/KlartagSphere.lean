module

public import RequestProject.Waist.PancakeNet
public import RequestProject.Waist.BorsukUlam
public import RequestProject.Waist.TreeBorsukUlam

/-!
# Klartag's localization argument on the sphere

This file carries out B. Klartag's proof of the waist inequality (arXiv:1608.04121, §3–4) for the
round sphere `𝕊ⁿ` instead of Gaussian space / convex bodies.

* `klartag_pancake_net` (in `PancakeNet.lean`, proved): there are `N` and subspaces `V j` of
  dimension `k + 1` such that every piece of every partition whose cutting normals at depth `j`
  lie in `V j` is a spherical `(k, δ)`-pancake.
* `klartag_partition_sphere`: the topological step (Klartag's Theorem 3.1): for a continuous set
  function `J` with values in `ℝᵏ` there is a constrained partition on all of whose pieces `J`
  takes the same value.  It is derived (in `TreeBorsukUlam.lean`) from the purely topological
  tree Borsuk–Ulam theorem `tree_borsuk_ulam` (Klartag's Theorem 2.1), which is proved there
  for every depth.
* `waist_of_waist_approx` (proved): passage to the limit `ε → 0` by compactness.

The analytic step (continuous choice of centers, `klartag_centers_sphere`) is in
`CenterSelection.lean`; Klartag's Proposition 4.2 on the sphere (`waist_approx_sphere`) and the
resulting waist inequality for `0 < k < n` (`gromov_waist_klartag`) are in `KlartagWaist.lean`.
-/

@[expose] public section

noncomputable section

namespace Waist

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

/-- The waist profile `W(r) = vol(𝕊^{n-k} + r)`. -/
def waistProfile (n k : ℕ) (r : ℝ) : ℝ≥0∞ := sphereMeasure n (tube (equator n k) r)

/-- **Klartag's Theorem 3.1 on the sphere (topological step).**  Let `V j` be subspaces of
dimension `k + 1` and let `J` be a set function with values in `ℝᵏ` that depends continuously on
the constrained configuration on each leaf.  Then some constrained configuration has all its
`2^N` pieces sent by `J` to the same point.  Proved from the tree Borsuk–Ulam theorem
`tree_borsuk_ulam` (the equivariant Borsuk–Ulam theorem for `Aut(T_N)` acting on
`(𝕊ᵏ)^{2^N - 1}`), via the reduction `klartag_partition_of_tree_borsuk_ulam`. -/
theorem klartag_partition_sphere {k N : ℕ} (V : ℕ → Submodule ℝ (E n))
    (hV : ∀ j, Module.finrank ℝ (V j) = k + 1) (J : Set (Sph n) → EuclideanSpace ℝ (Fin k))
    (hJ : ∀ w ∈ leaves N,
      Continuous fun p : {p : PartitionSpace n N // IsConstrained V p} => J (piece p.1 w)) :
    ∃ p : PartitionSpace n N, IsConstrained V p ∧ ∃ z, ∀ w ∈ leaves N, J (piece p w) = z :=
  klartag_partition_of_tree_borsuk_ulam V
    (fun F hF hodd hswap => tree_borsuk_ulam V hV F hF hodd hswap) J hJ

theorem pieceE_congr (q q' : List Bool → E n) (y : E n) :
    ∀ (w pre : List Bool), (∀ j < w.length,
      (0 < ⟪q (pre ++ w.take j), y⟫ ↔ 0 < ⟪q' (pre ++ w.take j), y⟫) ∧
      (⟪q (pre ++ w.take j), y⟫ < 0 ↔ ⟪q' (pre ++ w.take j), y⟫ < 0)) →
      (y ∈ pieceE q pre w ↔ y ∈ pieceE q' pre w) := by
  intro w
  induction w with
  | nil => intro pre _; simp [pieceE]
  | cons b w ih =>
    intro pre h
    have h0 := h 0 (by simp)
    simp only [List.take_zero, List.append_nil] at h0
    have ih' := ih (pre ++ [b]) (fun j hj => by
      have := h (j + 1) (by simp; omega)
      simpa [List.append_assoc] using this)
    simp only [pieceE, mem_inter_iff, mem_setOf_eq, ih']
    cases b <;> simp [side, h0.1, h0.2]

/-- The volume of a piece depends continuously on the configuration: the cutting hyperplanes are
null sets, so the indicator of the piece converges almost everywhere. -/
theorem continuous_sphereMeasure_piece {N : ℕ} {w : List Bool} (hw : w.length = N) :
    Continuous fun p : PartitionSpace n N => sphereMeasure n (piece p w) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  have hidx : ∀ j < N, (w.take j).length < N := fun j hj => by simp; omega
  set Z : Set (Sph n) := ⋃ j : Fin N,
    {x : Sph n | ⟪(p₀ ⟨w.take j, hidx j j.2⟩ : E n), (x : E n)⟫ = 0} with hZ_def
  have hZ : sphereMeasure n Z = 0 :=
    measure_iUnion_null fun j => sphereMeasure_hyperplane_eq_zero _ (coe_sph_ne_zero _)
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _
    (isOpen_piece p₀ w).measurableSet (fun p => (isOpen_piece p w).measurableSet) ?_
  have hae : ∀ᵐ x ∂(sphereMeasure n), x ∉ Z := measure_eq_zero_iff_ae_notMem.1 hZ
  filter_upwards [hae] with x hx
  have hev : ∀ j : Fin N, ∀ᶠ p in 𝓝 p₀,
      (0 < ⟪(p ⟨w.take j, hidx j j.2⟩ : E n), (x : E n)⟫ ↔
        0 < ⟪(p₀ ⟨w.take j, hidx j j.2⟩ : E n), (x : E n)⟫) ∧
      (⟪(p ⟨w.take j, hidx j j.2⟩ : E n), (x : E n)⟫ < 0 ↔
        ⟪(p₀ ⟨w.take j, hidx j j.2⟩ : E n), (x : E n)⟫ < 0) := by
    intro j
    have hne : ⟪(p₀ ⟨w.take j, hidx j j.2⟩ : E n), (x : E n)⟫ ≠ 0 := fun h =>
      hx (mem_iUnion.2 ⟨j, h⟩)
    have hcont : Continuous fun p : PartitionSpace n N =>
        ⟪(p ⟨w.take j, hidx j j.2⟩ : E n), (x : E n)⟫ :=
      (continuous_subtype_val.comp (continuous_apply _)).inner continuous_const
    rcases hne.lt_or_gt with hlt | hgt
    · filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hlt)] with p hp
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun _ => hlt, fun _ => hp⟩⟩ <;> linarith
    · filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hgt)] with p hp
      refine ⟨⟨fun _ => hgt, fun _ => hp⟩, ⟨fun h => ?_, fun h => ?_⟩⟩ <;> linarith
  filter_upwards [eventually_all.2 hev] with p hp
  show (x : E n) ∈ pieceE p.ext [] w ↔ (x : E n) ∈ pieceE p₀.ext [] w
  refine pieceE_congr _ _ _ w [] fun j hj => ?_
  have hjN : j < N := hw ▸ hj
  simp only [List.nil_append, PartitionSpace.ext, hidx j hjN, dite_true]
  exact hp ⟨j, hjN⟩

theorem tube_mono_radius {A : Set (Sph n)} {r r' : ℝ} (h : r ≤ r') : tube A r ⊆ tube A r' :=
  fun _ ⟨y, hy, hd⟩ => ⟨y, hy, hd.trans h⟩

/-- If for every `ε > 0` some fibre satisfies the waist inequality up to `ε` (in radius and in
volume), then some fibre satisfies it exactly, for all radii at once. -/
theorem waist_of_waist_approx {k : ℕ} (f : C(Sph n, EuclideanSpace ℝ (Fin k)))
    (h : ∀ ε > 0, ∃ z, ∀ r : ℝ, waistProfile n k r ≤
      sphereMeasure n (tube (f ⁻¹' {z}) (r + ε)) + ENNReal.ofReal ε) :
    ∃ z, ∀ r : ℝ, waistProfile n k r ≤ sphereMeasure n (tube (f ⁻¹' {z}) r) := by
  have hz' : ∀ m : ℕ, ∃ z ∈ range f, ∀ r : ℝ, waistProfile n k r ≤
      sphereMeasure n (tube (f ⁻¹' {z}) (r + 1 / ((m : ℝ) + 1))) +
        ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
    intro m
    obtain ⟨z, hz⟩ := h (1 / ((m : ℝ) + 1)) (by positivity)
    by_cases hne : (f ⁻¹' {z}).Nonempty
    · obtain ⟨x, hx⟩ := hne
      exact ⟨z, ⟨x, hx⟩, hz⟩
    · refine ⟨f (basePoint n), mem_range_self _, fun r => ?_⟩
      have := hz r
      rw [not_nonempty_iff_eq_empty.1 hne, tube_empty, measure_empty, zero_add] at this
      exact this.trans le_add_self
  choose z hzr hz using hz'
  obtain ⟨z₀, -, φ, hφ, hlim⟩ := (isCompact_range f.continuous).tendsto_subseq hzr
  refine ⟨z₀, fun r => ?_⟩
  set S : ℕ → Set (Sph n) := fun j =>
    tube (f ⁻¹' closedBall z₀ (1 / ((j : ℝ) + 1))) (r + 1 / ((j : ℝ) + 1)) with hS_def
  have hS : ∀ j : ℕ, waistProfile n k r ≤ sphereMeasure n (S j) +
      ENNReal.ofReal (1 / ((j : ℝ) + 1)) := by
    intro j
    have hη : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    obtain ⟨m, hm1, hm2⟩ := ((hlim.eventually (ball_mem_nhds z₀ hη)).and
      (eventually_ge_atTop j)).exists
    have hjm : (j : ℝ) ≤ φ m := by exact_mod_cast hm2.trans (hφ.id_le m)
    have hle : 1 / ((φ m : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    refine (hz (φ m) r).trans (add_le_add (measure_mono ?_) (ENNReal.ofReal_le_ofReal hle))
    refine (tube_mono ?_ _).trans (tube_mono_radius (by linarith))
    intro x hx
    simp only [mem_preimage, mem_singleton_iff, mem_closedBall] at hx ⊢
    rw [hx]
    exact (mem_ball.1 hm1).le
  have hSc : ∀ j, IsClosed (S j) := fun j =>
    isClosed_tube (isClosed_closedBall.preimage f.continuous) _
  have hSanti : Antitone S := by
    intro i j hij
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    have hle : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact (tube_mono (preimage_mono (closedBall_subset_closedBall hle)) _).trans
      (tube_mono_radius (by linarith))
  have hSi : ∀ i, waistProfile n k r ≤ sphereMeasure n (S i) := by
    intro i
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    obtain ⟨j₀, hj₀⟩ := exists_nat_one_div_lt (show (0 : ℝ) < η from hη)
    set j := max i j₀
    have h1 : 1 / ((j : ℝ) + 1) ≤ 1 / ((j₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by
        have : (j₀ : ℝ) ≤ j := by exact_mod_cast le_max_right i j₀
        linarith)
    calc waistProfile n k r ≤ sphereMeasure n (S j) + ENNReal.ofReal (1 / ((j : ℝ) + 1)) :=
          hS j
      _ ≤ sphereMeasure n (S i) + (η : ℝ≥0∞) := by
          refine add_le_add (measure_mono (hSanti (le_max_left i j₀))) ?_
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (h1.trans hj₀.le)
  have hinter : sphereMeasure n (⋂ j, S j) = ⨅ j, sphereMeasure n (S j) :=
    hSanti.measure_iInter (fun j => (hSc j).measurableSet.nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩
  have hsub : (⋂ j, S j) ⊆ tube (f ⁻¹' {z₀}) r := by
    intro x hx
    rw [mem_iInter] at hx
    have hx' : ∀ j : ℕ, ∃ y ∈ f ⁻¹' closedBall z₀ (1 / ((j : ℝ) + 1)),
        geoDist x y ≤ r + 1 / ((j : ℝ) + 1) := hx
    choose u hu hud using hx'
    obtain ⟨a, -, ψ, hψ, hulim⟩ := isCompact_univ.tendsto_subseq (fun j => mem_univ (u j))
    have hδ : Tendsto (fun j => 1 / ((ψ j : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).comp hψ.tendsto_atTop
    refine ⟨a, ?_, ?_⟩
    · have hfa : Tendsto (f ∘ u ∘ ψ) atTop (𝓝 (f a)) := (f.continuous.tendsto a).comp hulim
      have hfz : Tendsto (f ∘ u ∘ ψ) atTop (𝓝 z₀) := by
        rw [tendsto_iff_dist_tendsto_zero]
        exact squeeze_zero (fun _ => dist_nonneg) (fun j => hu (ψ j)) hδ
      exact tendsto_nhds_unique hfa hfz
    · have h1 := (continuous_geoDist.tendsto (x, a)).comp
        ((tendsto_const_nhds (x := x)).prodMk_nhds hulim)
      have h2 : Tendsto (fun j => r + 1 / ((ψ j : ℝ) + 1)) atTop (𝓝 r) := by
        simpa using (tendsto_const_nhds (x := r)).add hδ
      exact le_of_tendsto_of_tendsto' h1 h2 fun j => hud (ψ j)
  calc waistProfile n k r ≤ ⨅ j, sphereMeasure n (S j) := le_iInf hSi
    _ = sphereMeasure n (⋂ j, S j) := hinter.symm
    _ ≤ sphereMeasure n (tube (f ⁻¹' {z₀}) r) := measure_mono hsub

theorem sphereMeasure_univ_ne_zero : sphereMeasure n univ ≠ 0 := by
  unfold sphereMeasure
  exact isOpen_univ.measure_ne_zero _ ⟨basePoint n, trivial⟩

/-- Klartag's cut-off: `0` below `a`, `1` above `2a`, linear in between. -/
def cutoff (a t : ℝ) : ℝ := min 1 (max 0 ((t - a) / a))

theorem continuous_cutoff (a : ℝ) : Continuous (cutoff a) := by
  unfold cutoff; fun_prop

theorem cutoff_nonneg (a t : ℝ) : 0 ≤ cutoff a t := by
  unfold cutoff; exact le_min zero_le_one (le_max_left _ _)

theorem cutoff_eq_zero {a t : ℝ} (ha : 0 ≤ a) (h : t ≤ a) : cutoff a t = 0 := by
  unfold cutoff
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) ha), min_eq_right zero_le_one]

theorem cutoff_eq_one {a t : ℝ} (ha : 0 < a) (h : 2 * a ≤ t) : cutoff a t = 1 := by
  unfold cutoff
  have : 1 ≤ (t - a) / a := by rw [le_div_iff₀ ha]; linarith
  rw [max_eq_right (zero_le_one.trans this), min_eq_left this]

end Waist
