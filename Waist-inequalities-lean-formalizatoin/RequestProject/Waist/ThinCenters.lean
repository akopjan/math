module

public import RequestProject.Waist.KlartagSphere
public import RequestProject.Waist.ThinPiece

/-!
# Centers of thin pancakes (pointwise version)

The analytic step `klartag_centers_sphere` of the localization argument asks for centers of thin
convex pieces satisfying the local waist estimate *and* depending continuously on the piece.
Here we prove the estimate itself: every measurable convex `(k, δ)`-pancake of the sphere
(`δ` small enough) has a center `c` with
`W(r) · vol(P) ≤ vol(𝕊ⁿ) · vol(P ∩ (c + (r + ε))) + ε · vol(P)` for all `r`
(`thin_pancake_centers`).  The center is the direction of the maximal transversal section of
the cone over `P` (`thin_piece_local_estimate`); only its continuous dependence on the piece is
not established.
-/

@[expose] public section

noncomputable section

namespace Waist

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

/-- **Centers of thin pancakes.**  For every `ε > 0` there is `δ > 0` such that every measurable
subset `P` of `𝕊ⁿ` with convex cone which is a `(k, δ)`-pancake has a center `c` satisfying the
local waist estimate `W(r) · vol(P) ≤ vol(𝕊ⁿ) · vol(P ∩ (c + (r + ε))) + ε · vol(P)` for all
`r` (`0 < k < n`). -/
theorem thin_pancake_centers {k : ℕ} (hk0 : 0 < k) (hk : k < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ P : Set (Sph n), MeasurableSet P → Convex ℝ (cone P) → SphPancake k δ P →
      ∃ c : Sph n, ∀ r : ℝ,
        waistProfile n k r * sphereMeasure n P ≤
          sphereMeasure n univ * sphereMeasure n (P ∩ tube {c} (r + ε)) +
            ENNReal.ofReal ε * sphereMeasure n P := by
  set V : ℝ := (sphereMeasure n univ).toReal with hV
  have hVt : sphereMeasure n univ ≠ ⊤ := measure_ne_top _ _
  have hcont : Tendsto (fun δ : ℝ => (1 - Real.cos δ ^ (n + 1)) * V) (𝓝 0) (𝓝 0) := by
    have : Continuous fun δ : ℝ => (1 - Real.cos δ ^ (n + 1)) * V := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (gt_mem_nhds hε))
  set δ : ℝ := min (ρ / 2) (min ε 1) with hδ_def
  have hδ0 : 0 < δ := lt_min (by positivity) (lt_min hε one_pos)
  have hδε : δ ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hδπ : δ < Real.pi / 2 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith [Real.pi_gt_three])
  have hδρ : (1 - Real.cos δ ^ (n + 1)) * V < ε := hρs (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
    exact (min_le_left _ _).trans_lt (by linarith))
  have hcos0 : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδπ⟩
  have hcpow0 : 0 ≤ Real.cos δ ^ (n + 1) := by positivity
  have hcpow1 : Real.cos δ ^ (n + 1) ≤ 1 := pow_le_one₀ hcos0.le (Real.cos_le_one δ)
  refine ⟨δ, hδ0, fun P hPm hPc hP => ?_⟩
  obtain ⟨c, hc⟩ := thin_piece_local_estimate hk0 hk hδ0.le hδπ hPm hPc hP
  refine ⟨c, fun r => ?_⟩
  set a := Real.cos δ ^ (n + 1) with ha
  have hW : waistProfile n k r ≤ sphereMeasure n univ := measure_mono (subset_univ _)
  have hsplit : ENNReal.ofReal a + ENNReal.ofReal (1 - a) = 1 := by
    rw [← ENNReal.ofReal_add hcpow0 (by linarith)]; simp
  have herr : ENNReal.ofReal (1 - a) * sphereMeasure n univ ≤ ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal hVt, ← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal hδρ.le
  have hmono : sphereMeasure n (P ∩ tube {c} (r + δ)) ≤
      sphereMeasure n (P ∩ tube {c} (r + ε)) :=
    measure_mono (inter_subset_inter_right _ (tube_mono_radius (by linarith)))
  calc waistProfile n k r * sphereMeasure n P
      = ENNReal.ofReal a * (waistProfile n k r * sphereMeasure n P) +
          ENNReal.ofReal (1 - a) * (waistProfile n k r * sphereMeasure n P) := by
        rw [← add_mul, hsplit, one_mul]
    _ ≤ sphereMeasure n univ * sphereMeasure n (P ∩ tube {c} (r + ε)) +
          ENNReal.ofReal ε * sphereMeasure n P := by
        refine add_le_add ((hc r).trans (mul_le_mul_right hmono _)) ?_
        calc ENNReal.ofReal (1 - a) * (waistProfile n k r * sphereMeasure n P)
            ≤ ENNReal.ofReal (1 - a) * (sphereMeasure n univ * sphereMeasure n P) := by
              gcongr
          _ = (ENNReal.ofReal (1 - a) * sphereMeasure n univ) * sphereMeasure n P := by ring
          _ ≤ ENNReal.ofReal ε * sphereMeasure n P := by gcongr

end Waist
