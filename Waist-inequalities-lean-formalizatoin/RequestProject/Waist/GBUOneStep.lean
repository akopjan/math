module

public import RequestProject.Waist.Main

/-!
# Theorem 3 for one-step partitions, and the waist inequality for large `ε`

* `Waist.gromov_borsuk_ulam_le_one` — Theorem 3 (Gromov–Borsuk–Ulam) for `i ≤ 1`: some
  hemisphere pair `{⟪v, x⟫ > 0}`, `{⟪v, x⟫ < 0}` has centers with the same image under `f`.
  The proof follows the paper: the map `v ↦ f (c (hemisphere v))` is continuous because
  hemispheres depend continuously on `v` in the Hausdorff distance, and Borsuk–Ulam applies.
* `Waist.gromov_borsuk_ulam_one_constrained` — the same with the normal restricted to the unit
  sphere of a `(k+1)`-dimensional subspace (case `N = 1` of the corrected Theorem 4 argument).
* `Waist.gromov_waist_of_pi_div_two_le` — Theorem 1.1 for all `ε ≥ π/2` and every `k ≤ n`,
  with a single point `z` valid for all such `ε`.
-/

@[expose] public section

noncomputable section

namespace Waist

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace

variable {n : ℕ}

/-- **Theorem 1.1 for large scales.**  For every continuous `f : 𝕊ⁿ → ℝᵏ` with `k ≤ n` there is
a point `z` such that for every `ε ≥ π/2` the `ε`-neighbourhood of the fibre `f⁻¹(z)` is at least
as large as that of the equatorial `(n-k)`-sphere (in fact it is the whole sphere). -/
theorem gromov_waist_of_pi_div_two_le {k : ℕ} (hk : k ≤ n)
    (f : C(Sph n, EuclideanSpace ℝ (Fin k))) :
    ∃ z, ∀ ε ≥ Real.pi / 2,
      sphereMeasure n (tube (equator n k) ε) ≤ sphereMeasure n (tube (f ⁻¹' {z}) ε) := by
  obtain ⟨x, hx⟩ := borsuk_ulam' hk f
  refine ⟨f x, fun ε hε => ?_⟩
  rw [tube_pi_div_two_eq_univ (A := f ⁻¹' {f x}) (x := x) rfl hx.symm hε]
  exact measure_mono (subset_univ _)

/-- The open hemisphere `{x | ⟪v, x⟫ > 0}`. -/
def hemi (v : Sph n) : Set (Sph n) := {x | 0 < ⟪(v : E n), (x : E n)⟫}

/-- The one-step partition cutting the sphere along the hyperplane `v^⊥`. -/
def hemiPartition (v : Sph n) : PartitionSpace n 1 := fun _ => v

theorem piece_hemiPartition_false (v : Sph n) : piece (hemiPartition v) [false] = hemi v := by
  ext x
  simp [piece, pieceE, PartitionSpace.ext, side, hemiPartition, hemi]

theorem piece_hemiPartition_true (v : Sph n) : piece (hemiPartition v) [true] = hemi (-v) := by
  ext x
  simp [piece, pieceE, PartitionSpace.ext, side, hemiPartition, hemi, inner_neg_left]

theorem isOpen_hemi (v : Sph n) : IsOpen (hemi v) := by
  rw [← piece_hemiPartition_false]; exact isOpen_piece _ _

theorem sphConvex_hemi (v : Sph n) : SphConvex (hemi v) := by
  rw [← piece_hemiPartition_false]; exact sphConvex_piece (by norm_num) _ (by simp)

theorem nonempty_hemi (v : Sph n) : (hemi v).Nonempty :=
  ⟨v, by simp [hemi]⟩

theorem hemi_neg_eq_preimage (v : Sph n) :
    hemi (-v) = rotSph (LinearIsometryEquiv.neg ℝ) ⁻¹' hemi v := by
  ext x
  simp [hemi, inner_neg_left, inner_neg_right]

theorem sphereMeasure_hemi_neg (v : Sph n) :
    sphereMeasure n (hemi (-v)) = sphereMeasure n (hemi v) := by
  rw [hemi_neg_eq_preimage, sphereMeasure_preimage_rot _ (isOpen_hemi v).measurableSet]

/-- Every point of the hemisphere of `v` is `2 dist(v, w)`-close to the hemisphere of `w`. -/
theorem exists_near_hemi (v w x : Sph n) (hx : x ∈ hemi v) :
    ∃ y ∈ hemi w, dist (x : E n) (y : E n) ≤ 2 * dist v w := by
  set d := dist v w with hd_def
  have hd : d = ‖(v : E n) - w‖ := by rw [hd_def, Subtype.dist_eq, dist_eq_norm]
  have hd0 : 0 ≤ d := dist_nonneg
  set y' : E n := (x : E n) + d • (w : E n) with hy'
  have hcs : |⟪(w : E n) - v, (x : E n)⟫| ≤ d := by
    calc _ ≤ ‖(w : E n) - v‖ * ‖(x : E n)‖ := abs_real_inner_le_norm _ _
      _ = d := by rw [norm_coe_sph, mul_one, hd, norm_sub_rev]
  have hwx : -d < ⟪(w : E n), (x : E n)⟫ := by
    have h1 : ⟪(w : E n), (x : E n)⟫ = ⟪(v : E n), (x : E n)⟫ + ⟪(w : E n) - v, (x : E n)⟫ := by
      rw [inner_sub_left]; ring
    have h2 := neg_abs_le ⟪(w : E n) - v, (x : E n)⟫
    have h3 : 0 < ⟪(v : E n), (x : E n)⟫ := hx
    linarith
  have hwy' : 0 < ⟪(w : E n), y'⟫ := by
    rw [hy', inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_coe_sph]
    linarith
  have hy'0 : y' ≠ 0 := by
    intro h; rw [h, inner_zero_right] at hwy'; exact lt_irrefl _ hwy'
  have hn : 0 < ‖y'‖ := norm_pos_iff.2 hy'0
  refine ⟨⟨‖y'‖⁻¹ • y', by simp [norm_smul, hn.ne']⟩, ?_, ?_⟩
  · show 0 < ⟪(w : E n), ‖y'‖⁻¹ • y'⟫
    rw [real_inner_smul_right]; positivity
  · show dist (x : E n) (‖y'‖⁻¹ • y') ≤ 2 * d
    have h1 : dist (x : E n) y' = d := by
      rw [hy', dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, norm_coe_sph,
        Real.norm_eq_abs, abs_of_nonneg hd0, mul_one]
    have h2 : dist y' (‖y'‖⁻¹ • y') ≤ d := by
      rw [dist_eq_norm]
      have e1 : y' - ‖y'‖⁻¹ • y' = (1 - ‖y'‖⁻¹) • y' := by rw [sub_smul, one_smul]
      have e2 : ‖(1 - ‖y'‖⁻¹) • y'‖ = |‖y'‖ - ‖(x : E n)‖| := by
        rw [norm_smul, Real.norm_eq_abs, norm_coe_sph, ← abs_of_pos hn, ← abs_mul,
          abs_of_pos hn]
        congr 1; field_simp
      rw [e1, e2]
      calc |‖y'‖ - ‖(x : E n)‖| ≤ ‖y' - (x : E n)‖ := abs_norm_sub_norm_le _ _
        _ = d := by rw [← dist_eq_norm, dist_comm, h1]
    linarith [dist_triangle (x : E n) y' (‖y'‖⁻¹ • y')]

/-- Hemispheres depend continuously (in fact Lipschitz) on their poles, in the Hausdorff
distance. -/
theorem hausdorffDist_hemi_le (v w : Sph n) :
    hausdorffDist (Subtype.val '' hemi v : Set (E n)) (Subtype.val '' hemi w) ≤
      2 * dist v w := by
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hd⟩ := exists_near_hemi v w x hx
    exact ⟨y, ⟨y, hy, rfl⟩, hd⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hd⟩ := exists_near_hemi w v x hx
    exact ⟨y, ⟨y, hy, rfl⟩, by rw [dist_comm v w]; exact hd⟩

/-- The center of the hemisphere of `v` depends continuously on `v`. -/
theorem continuous_center_hemi (c : CenterMap n) :
    Continuous fun v : Sph n => c.toFun (hemi v) := by
  rw [Metric.continuous_iff]
  intro b η hη
  obtain ⟨δ, hδ, hc⟩ := c.continuous_hausdorff (hemi b) (isOpen_hemi b) (sphConvex_hemi b)
    (nonempty_hemi b) η hη
  refine ⟨δ / 3, by positivity, fun a hab => ?_⟩
  rw [dist_comm]
  refine hc (hemi a) (isOpen_hemi a) (sphConvex_hemi a) (nonempty_hemi a) ?_
  have := hausdorffDist_hemi_le b a
  rw [dist_comm b a] at this
  linarith

theorem leaves_one : leaves 1 = {[false], [true]} := by
  ext w
  simp only [mem_leaves, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 h
    cases b <;> simp
  · rintro (rfl | rfl) <;> rfl

/-- **Theorem 3 for one-step partitions.**  For every continuous `f : 𝕊ⁿ → ℝᵏ` with `k ≤ n`
and every center map `c`, some hyperplane through the origin cuts the sphere into two
hemispheres (of equal volume) whose centers have the same image under `f`. -/
theorem gromov_borsuk_ulam_one {k : ℕ} (hk : k ≤ n) (f : C(Sph n, EuclideanSpace ℝ (Fin k)))
    (c : CenterMap n) :
    ∃ p : PartitionSpace n 1,
      (∀ w ∈ leaves 1, sphereMeasure n (piece p w) = sphereMeasure n univ / 2 ^ 1) ∧
      ∃ z, ∀ w ∈ leaves 1, f (c.toFun (piece p w)) = z := by
  let g : C(Sph n, EuclideanSpace ℝ (Fin k)) :=
    ⟨fun v => f (c.toFun (hemi v)), f.continuous.comp (continuous_center_hemi c)⟩
  obtain ⟨v, hv⟩ := borsuk_ulam' hk g
  have hsum := sum_sphereMeasure_piece (hemiPartition v)
  rw [leaves_one, Finset.sum_pair (by simp), piece_hemiPartition_false,
    piece_hemiPartition_true, sphereMeasure_hemi_neg] at hsum
  have hhalf : sphereMeasure n (hemi v) = sphereMeasure n univ / 2 ^ 1 := by
    rw [pow_one, ENNReal.eq_div_iff (by norm_num) (by norm_num), ← hsum, two_mul]
  refine ⟨hemiPartition v, ?_, f (c.toFun (hemi v)), ?_⟩
  · intro w hw
    rw [leaves_one] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · rw [piece_hemiPartition_false, hhalf]
    · rw [piece_hemiPartition_true, sphereMeasure_hemi_neg, hhalf]
  · intro w hw
    rw [leaves_one] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · rw [piece_hemiPartition_false]
    · rw [piece_hemiPartition_true]
      exact hv.symm

/-- Theorem 3 for `i = 0` (trivial: the only piece is the whole sphere). -/
theorem gromov_borsuk_ulam_zero {k : ℕ} (f : C(Sph n, EuclideanSpace ℝ (Fin k)))
    (c : CenterMap n) :
    ∃ p : PartitionSpace n 0,
      (∀ w ∈ leaves 0, sphereMeasure n (piece p w) = sphereMeasure n univ / 2 ^ 0) ∧
      ∃ z, ∀ w ∈ leaves 0, f (c.toFun (piece p w)) = z := by
  refine ⟨fun l => absurd l.2 (Nat.not_lt_zero _), fun w hw => ?_, f (c.toFun univ),
    fun w hw => ?_⟩ <;>
  · obtain rfl : w = [] := List.length_eq_zero_iff.1 (mem_leaves.1 hw)
    simp [piece, pieceE]

/-- **Theorem 3 for `i ≤ 1`.** -/
theorem gromov_borsuk_ulam_le_one {k : ℕ} (hk : k ≤ n)
    (f : C(Sph n, EuclideanSpace ℝ (Fin k))) (c : CenterMap n) {i : ℕ} (hi : i ≤ 1) :
    ∃ p : PartitionSpace n i,
      (∀ w ∈ leaves i, sphereMeasure n (piece p w) = sphereMeasure n univ / 2 ^ i) ∧
      ∃ z, ∀ w ∈ leaves i, f (c.toFun (piece p w)) = z := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
  · exact gromov_borsuk_ulam_zero f c
  · exact gromov_borsuk_ulam_one hk f c

/-- **Constrained one-step Gromov–Borsuk–Ulam** (the case `N = 1` of Klartag's Theorem 3.3,
without the equal-volume condition).  If the normal of the cut is only allowed to range over
the unit sphere `S^k` of a `(k+1)`-dimensional subspace (the image of `ι`), there is still a
cut into two hemispheres whose centers have the same image under `f : 𝕊ⁿ → ℝᵏ`. -/
theorem gromov_borsuk_ulam_one_constrained {n k : ℕ} (ι : E k →ₗᵢ[ℝ] E n)
    (f : C(Sph n, EuclideanSpace ℝ (Fin k))) (c : CenterMap n) :
    ∃ u : Sph k, f (c.toFun (hemi (embSph ι u))) = f (c.toFun (hemi (-embSph ι u))) := by
  let g : C(Sph k, EuclideanSpace ℝ (Fin k)) :=
    ⟨fun u => f (c.toFun (hemi (embSph ι u))),
      f.continuous.comp ((continuous_center_hemi c).comp (continuous_embSph ι))⟩
  obtain ⟨u, hu⟩ := borsuk_ulam' le_rfl g
  refine ⟨u, ?_⟩
  have : g (-u) = f (c.toFun (hemi (-embSph ι u))) := by
    simp only [g, ContinuousMap.coe_mk, embSph_neg]
  rw [← this]
  exact hu

end Waist
