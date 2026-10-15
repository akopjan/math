module

public import RequestProject.Waist.Brunn
public import RequestProject.Waist.LocalEstimate

/-!
# The local estimate for convex cones

Combining Brunn's concavity principle (`brunn_concaveOn_cone`) with the model local estimate
`local_estimate_cone`, we obtain the measure-theoretic local estimate for an actual convex
cone `K ⊆ ℝ^{k+1} × ℝ^b`: the part of `K` lying over the unit ball and within angle `r` of a
direction `c` maximising the section volume carries at least the fraction
`capFraction b k r` of the part of `K` over the unit ball (`local_estimate_convex_cone`).
For `b = n - k` this fraction equals `vol(𝕊^{n-k} + r) / vol(𝕊ⁿ)`
(`sphereMeasure_tube_equator`), which is the waist profile of Theorem 1.1.
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped Pointwise ENNReal

namespace Waist

theorem volume_inter_prod_univ {V : Type*} [MeasureSpace V] [SFinite (volume : Measure V)]
    {b : ℕ} {K : Set (V × (Fin b → ℝ))} (hKm : MeasurableSet K) {S : Set V}
    (hS : MeasurableSet S) :
    volume (K ∩ S ×ˢ univ) = ∫⁻ x in S, volume (Prod.mk x ⁻¹' K) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (hKm.inter (hS.prod MeasurableSet.univ)),
    ← lintegral_indicator hS]
  congr 1; ext x
  by_cases hx : x ∈ S
  · simp [hx, Set.indicator_of_mem]
  · simp [hx]

/-- **Local estimate for convex cones** (the analytic heart of the waist argument).  Let
`K ⊆ ℝ^{k+1} × ℝ^b` be a measurable convex cone whose sections `K_x` have finite volume and
whose projection `C` to `ℝ^{k+1}` is closed.  Let `c` be a unit vector of `C` at which the
section volume `|K_c| > 0` is maximal among unit vectors of `C`.  Then the part of `K` lying
over the unit ball and within angle `r` of `c` carries at least the fraction
`capFraction b k r` of the volume of the part of `K` lying over the unit ball. -/
theorem local_estimate_convex_cone {k b : ℕ} (hk : 0 < k) (hb : 0 < b)
    {K : Set (E k × (Fin b → ℝ))} (hK : Convex ℝ K) (hKm : MeasurableSet K)
    (hKc : ∀ p ∈ K, ∀ t : ℝ, 0 < t → t • p ∈ K)
    (hfin : ∀ x, volume (Prod.mk x ⁻¹' K) ≠ ⊤)
    (hCcl : IsClosed {x : E k | (Prod.mk x ⁻¹' K).Nonempty})
    {c : E k} (hc : ‖c‖ = 1)
    (hc0 : volume (Prod.mk c ⁻¹' K) ≠ 0)
    (hmax : ∀ x, ‖x‖ = 1 → volume (Prod.mk x ⁻¹' K) ≤ volume (Prod.mk c ⁻¹' K))
    {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal (capFraction b k r) * volume (K ∩ ball 0 1 ×ˢ univ) ≤
      volume (K ∩ (ball 0 1 ∩ {x | InnerProductGeometry.angle x c ≤ r}) ×ˢ univ) := by
  set C := {x : E k | (Prod.mk x ⁻¹' K).Nonempty}
  have hcC : (Prod.mk c ⁻¹' K).Nonempty := nonempty_of_measure_ne_zero hc0
  obtain ⟨hconc, hhom⟩ := brunn_concaveOn_cone hb hK hKm hKc hfin
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hψm : ∀ x, ENNReal.ofReal
      (((volume (Prod.mk x ⁻¹' K)).toReal ^ (1 / b : ℝ)) ^ (b : ℝ)) =
        volume (Prod.mk x ⁻¹' K) := by
    intro x
    rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hbpos.ne', Real.rpow_one,
      ENNReal.ofReal_toReal (hfin x)]
  have hmeas : Measurable fun x : E k => volume (Prod.mk x ⁻¹' K) :=
    measurable_measure_prodMk_left hKm
  have key := local_estimate_cone hk (m := (b : ℝ)) hbpos (C := C) hconc.1 hCcl
    (fun x hx s hs => section_smul_nonempty hKc hs hx)
    (hmeas.ennreal_toReal.pow_const _) hconc
    (fun x _ s hs => hhom x s hs) (fun x _ => by positivity) hc hcC
    (Real.rpow_pos_of_pos (ENNReal.toReal_pos hc0 (hfin c)) _)
    (fun x _ hx1 => Real.rpow_le_rpow ENNReal.toReal_nonneg
      (ENNReal.toReal_mono (hfin c) (hmax x hx1)) (by positivity)) hr
  simp only [hψm] at key
  have hCm : MeasurableSet C := hCcl.measurableSet
  have hcapm : MeasurableSet {x : E k | InnerProductGeometry.angle x c ≤ r} :=
    measurableSet_le (by unfold InnerProductGeometry.angle; fun_prop) measurable_const
  have e1 : K ∩ ball 0 1 ×ˢ univ = K ∩ (ball 0 1 ∩ C) ×ˢ univ := by
    ext ⟨x, y⟩
    simp only [mem_inter_iff, mem_prod, mem_univ, and_true]
    exact ⟨fun h => ⟨h.1, h.2, y, h.1⟩, fun h => ⟨h.1, h.2.1⟩⟩
  have e2 : K ∩ (ball 0 1 ∩ {x | InnerProductGeometry.angle x c ≤ r}) ×ˢ univ =
      K ∩ (ball 0 1 ∩ C ∩ {x | InnerProductGeometry.angle x c ≤ r}) ×ˢ univ := by
    ext ⟨x, y⟩
    simp only [mem_inter_iff, mem_prod, mem_univ, and_true]
    exact ⟨fun h => ⟨h.1, ⟨h.2.1, y, h.1⟩, h.2.2⟩, fun h => ⟨h.1, h.2.1.1, h.2.2⟩⟩
  rw [e1, e2, volume_inter_prod_univ hKm (measurableSet_ball.inter hCm),
    volume_inter_prod_univ hKm ((measurableSet_ball.inter hCm).inter hcapm)]
  exact key

end Waist
