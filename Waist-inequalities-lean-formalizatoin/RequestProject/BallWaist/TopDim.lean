module

public import RequestProject.BallWaist.Defs
public import RequestProject.Waist.BorsukUlam

/-!
# Sanity checks for the definitions: the case `k = n` of Theorem 1.1

When `k = n` the target `ℝ^{n-k}` is a point, the only fibre is the whole ball, and the
`n`-dimensional Minkowski content of a set is at least its volume.  This checks that the
normalizations in `lowerMink` (`v₀ = 1`, `t⁰ = 1`) and in the model volumes are consistent.
-/

@[expose] public section

noncomputable section

namespace BallWaist

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

/-- `v₀ = 1`: the unit ball of `ℝ⁰` is a point of volume one. -/
theorem unitBallVol_zero : unitBallVol 0 = 1 := by
  have : ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = univ := by
    ext x
    simp [Subsingleton.elim x 0]
  rw [unitBallVol, this]
  have h := (PiLp.volume_preserving_ofLp (Fin 0)).measure_preimage (s := univ) (by simp)
  rw [preimage_univ] at h
  rw [h, ← Set.pi_univ, volume_pi_pi]
  simp

/-- A set is contained in its `t`-neighbourhoods as soon as `d x x ≤ t` for all `x`. -/
theorem subset_nbhd {α : Type*} {d : α → α → ℝ} {A : Set α} {t : ℝ}
    (h : ∀ x, d x x ≤ t) : A ⊆ nbhd d A t :=
  fun x hx => ⟨x, hx, h x⟩

/-- The `n`-dimensional (codimension `0`) lower Minkowski content of `A` is at least the
volume of `A`, provided `d x x ≤ 0`. -/
theorem measure_le_lowerMink_self {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {d : α → α → ℝ} (hd : ∀ x, d x x ≤ 0) (n : ℕ) (A : Set α) :
    μ A ≤ lowerMink μ d n n A := by
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [minkRatio, Nat.sub_self, pow_zero, unitBallVol_zero, mul_one, div_one]
  exact measure_mono (subset_nbhd fun x => (hd x).trans (le_of_lt ht))

theorem hypDist_self {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : hypDist x x = 0 := by
  simp [hypDist]

/-- **Theorem 1.1, hyperbolic case, for `k = n`.** -/
theorem waist_hyperbolic_ball_top {n : ℕ} (R : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n - n))) :
    ∃ y, hypVolume n (hypBall n R) ≤
      lowerMink (hypVolume n) hypDist n n (hypClosedBall n R ∩ f ⁻¹' {y}) := by
  refine ⟨0, ?_⟩
  have : f ⁻¹' {0} = univ := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_univ, iff_true]
    ext i
    exact absurd i.2 (by simp)
  rw [this, inter_univ]
  refine le_trans (measure_mono fun x (hx : x ∈ hypBall n R) =>
    (⟨hx.1, hx.2.le⟩ : x ∈ hypClosedBall n R)) ?_
  exact measure_le_lowerMink_self _ (fun x => (hypDist_self x).le) n _

theorem geoDist_self' {n : ℕ} (x : Waist.Sph n) : Waist.geoDist x x = 0 := by
  simp [Waist.geoDist_eq_arccos]

/-- Open caps of the same radius have the same measure. -/
theorem sphereMeasure_capOpen_eq {n : ℕ} (c c' : Waist.Sph n) (R : ℝ) :
    Waist.sphereMeasure n (capOpen c R) = Waist.sphereMeasure n (capOpen c' R) := by
  obtain ⟨T, hT⟩ := Waist.exists_rot c' c
  have hpre : Waist.rotSph T ⁻¹' capOpen c R = capOpen c' R := by
    ext x
    simp only [mem_preimage, capOpen, mem_setOf_eq]
    rw [← hT, Waist.geoDist_rotSph]
  have hc : Continuous fun x : Waist.Sph n => Waist.geoDist x c := by
    simp only [Waist.geoDist_eq_arccos]; fun_prop
  have hopen : IsOpen (capOpen c R) := isOpen_lt hc continuous_const
  rw [← hpre, Waist.sphereMeasure_preimage_rot T hopen.measurableSet]

/-- **Theorem 1.1, spherical case, for `k = n`.** -/
theorem waist_spherical_ball_top {n : ℕ} (c : Waist.Sph n) (R : ℝ)
    (f : Waist.Sph n → EuclideanSpace ℝ (Fin (n - n))) :
    ∃ y, Waist.sphereMeasure n (capOpen (pole n) R) ≤
      lowerMink (Waist.sphereMeasure n) Waist.geoDist n n (capClosed c R ∩ f ⁻¹' {y}) := by
  refine ⟨0, ?_⟩
  have : f ⁻¹' {0} = univ := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_univ, iff_true]
    ext i
    exact absurd i.2 (by simp)
  rw [this, inter_univ, sphereMeasure_capOpen_eq (pole n) c]
  refine le_trans (measure_mono fun x (hx : _ < R) => (le_of_lt hx : _ ≤ R)) ?_
  exact measure_le_lowerMink_self _ (fun x => (geoDist_self' x).le) n _

end BallWaist
