module

public import BiLipschitzExtension.Contracts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory Asymptotics
open scoped NNReal

namespace BiLipschitzExtension

/-- A bi-Lipschitz map on a ball has an affine approximation on a smaller
ball whose error on the boundary is less than half the linear image radius.
Rademacher's theorem is used only to select an interior differentiability point. -/
theorem affineBall {n : ℕ} (x : E n) (s L : ℝ) (hs : 0 < s) (hL : 1 ≤ L)
    (g : E n → E n) (hg : BL L (Metric.closedBall x s) g) :
    ∃ (z : E n) (a : ℝ) (A : E n ≃L[ℝ] E n), 0 < a ∧ dist z x + a < s ∧
      ∀ u ∈ Metric.sphere (0 : E n) 1,
        dist (a⁻¹ • (g (z + a • u) - g z)) (A u) < ‖A u‖ / 2 := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let B := Metric.ball x s
  have hLip : LipschitzOnWith ⟨L, hL₀.le⟩ g B := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr ?_
    intro u hu v hv
    exact (hg u (Metric.ball_subset_closedBall hu) v (Metric.ball_subset_closedBall hv)).2
  have hDiff := hLip.ae_differentiableWithinAt (μ := volume) Metric.isOpen_ball.measurableSet
  have : (ae (volume.restrict B)).NeBot :=
    ae_restrict_neBot.mpr (Metric.isOpen_ball.measure_pos volume ⟨x,Metric.mem_ball_self hs⟩).ne'
  obtain ⟨z, hz, hzDiff⟩ := (ae_restrict_mem Metric.isOpen_ball.measurableSet |>.and hDiff).exists
  obtain ⟨D, hD⟩ := hzDiff
  have hD' : HasFDerivAt g D z :=
    hD.hasFDerivAt (Metric.isOpen_ball.mem_nhds hz)
  let e : ℝ := 1 / (8 * L)
  have he : 0 < e := by dsimp [e]; positivity
  have hSmall := (isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hD')) he
  obtain ⟨δ, hδ, hErr⟩ := Metric.eventually_nhds_iff.mp hSmall
  have hz' : dist z x < s := hz
  let r := min δ (s - dist z x)
  have hr : 0 < r := lt_min hδ (sub_pos.mpr hz')
  have hLocal (w : E n) (hw : ‖w‖ < r) :
      ‖g (z + w) - g z - D w‖ ≤ e * ‖w‖ ∧ ‖w‖ ≤ L * ‖g (z+w) - g z‖ := by
    have hA : dist w 0 < δ := by simpa using hw.trans_le (min_le_left δ _)
    have hB : dist (z+w) x ≤ s := by
      calc
        dist (z+w) x ≤ dist (z+w) z + dist z x := dist_triangle _ _ _
        _ = ‖w‖ + dist z x := by simp [dist_eq_norm]
        _ ≤ _ := by linarith [hw.trans_le (min_le_right δ (s - dist z x))]
    refine ⟨hErr hA, ?_⟩
    simpa [dist_eq_norm] using (hg (z+w) hB z (Metric.ball_subset_closedBall hz)).1
  have hLower (w : E n) : ‖w‖ / (2 * L) ≤ ‖D w‖ := by
    let t := r / (2 * (‖w‖ + 1))
    have ht : 0 < t := by dsimp [t]; positivity
    have htw : ‖t • w‖ < r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      calc
        t * ‖w‖ < t * (2 * (‖w‖ + 1)) := mul_lt_mul_of_pos_left
          (by linarith [norm_nonneg w]) ht
        _ = r := div_mul_cancel₀ r (by positivity)
    obtain ⟨hE, hW⟩ := hLocal _ htw
    have hB : ‖t • w‖ ≤ L * (‖D (t • w)‖ + e * ‖t • w‖) := by
      refine hW.trans (mul_le_mul_of_nonneg_left ?_ hL₀.le)
      calc
        ‖g (z+t • w) - g z‖ ≤ ‖D (t • w)‖ + ‖g (z+t • w) - g z - D (t • w)‖ :=
          by simpa only [norm_sub_rev] using
            (norm_le_insert (D (t • w)) (g (z+t • w) - g z))
        _ ≤ _ := add_le_add_right hE _
    simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hB
    have hh : ‖w‖ ≤ L * (‖D w‖ + e * ‖w‖) := by
      apply le_of_mul_le_mul_left _ ht
      calc
        t * ‖w‖ ≤ L * (t * ‖D w‖ + e * (t * ‖w‖)) := hB
        _ = _ := by ring
    have hLe : L * e = 1 / 8 := by dsimp [e]; field_simp
    apply (div_le_iff₀ (by positivity : 0 < 2 * L)).2
    nlinarith only [hh, hLe, norm_nonneg w, mul_nonneg (norm_nonneg w) hL₀.le,
      show L * (‖D w‖ + e * ‖w‖) = L * ‖D w‖ + ‖w‖ / 8 by
        rw [mul_add, ← mul_assoc, hLe]; ring]
  have hInj : Function.Injective D := by
    intro u v huv
    have h := hLower (u - v)
    rw [map_sub, huv, sub_self, norm_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using (div_le_iff₀ (by positivity : 0 < 2 * L)).mp h))
  let A := (LinearEquiv.ofInjectiveEndo D.toLinearMap hInj).toContinuousLinearEquiv
  let a := r / 2
  have ha : 0 < a := half_pos hr
  have har : a < r := half_lt_self hr
  refine ⟨z, a, A, ha, ?_, ?_⟩
  · linarith [har.trans_le (min_le_right δ (s - dist z x))]
  intro u hu
  have hu₁ : ‖u‖ = 1 := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hu
  have hAu : A u = D u := rfl
  have hau : ‖a • u‖ = a := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, hu₁, mul_one]
  obtain ⟨hE, _⟩ := hLocal (a • u) (by rwa [hau])
  have hInv : a⁻¹ • D (a • u) = D u := by simp [smul_smul, ha.ne']
  have he₀ : dist (a⁻¹ • (g (z + a • u) - g z)) (A u) ≤ e := by
    rw [hAu, ← hInv, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
    calc
      a⁻¹ * ‖g (z + a • u) - g z - D (a • u)‖ ≤ a⁻¹ * (e * ‖a • u‖) :=
        mul_le_mul_of_nonneg_left hE (inv_pos.mpr ha).le
      _ = e := by rw [hau]; field_simp
  have hh := hLower u
  rw [hu₁] at hh
  have hε : e < (1 / (2 * L)) / 2 := by
    dsimp [e]
    field_simp
    linarith
  exact he₀.trans_lt (hε.trans_le (by rw [hAu]; linarith))

end BiLipschitzExtension
end
