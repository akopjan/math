module

public import RequestProject.Waists.Defs
public import RequestProject.Klartag.FlatHausdorff

/-!
# Explicit unnormalized Hausdorff-measure lower bound on spherical fibers

For every continuous `f : 𝕊ⁿ → ℝᵏ`, `1 ≤ k ≤ n`, some fibre satisfies
`μH[n - k] (f⁻¹(y)) ≥ 1 / (12 · 4ⁿ · 3ᵏ)` (`sphere_hausdorff_waist`).
Gromov (2003, §1.2) conjectured the sharp lower bound `vol(𝕊ⁿ⁻ᵏ)`; while the sharp constant remains
open for `1 < k < n`, this module establishes an explicit positive lower bound independent of `f`.

Here `μH[d]` (`MeasureTheory.Measure.hausdorffMeasure d`) is Mathlib's **unnormalized** `d`-dimensional
Hausdorff measure (defined directly from coverings via `∑ (ediam Sᵢ) ^ d` without the unit-ball
normalization factor `ω_d / 2^d = vol(B^d(1/2))`, e.g. `π / 4` when `d = 2`) on the sphere `S n`
equipped with its chordal metric induced from `ℝⁿ⁺¹`. Multiplying by `ω_{n-k} / 2^{n-k}` gives the
corresponding positive lower bound for conventionally normalized Hausdorff measure, and since the
geodesic distance is at least the chordal distance, the geodesic Hausdorff measure is at least as large.

Proof: using Akopyan's modification of Klartag's argument, the upper hemisphere is the
graph `x ↦ (x, √(1 - ‖x‖²))` over the unit ball `Bⁿ`, and the projection `ℝⁿ⁺¹ → ℝⁿ` forgetting the
last coordinate is `1`-Lipschitz.  Applying the Hausdorff-measure fibre bound for the convex body
`Bⁿ` (`Klartag.hausdorffMeasure_fiber_ge`) to `f ∘ graph` gives a fibre over the ball of large
`μH[n - k]`; its graph lies in a fibre of `f` and projects back onto it, so the fibre of `f` is at
least as large.  With `K = Bⁿ` the constant `Klartag.fiberConst n k Bⁿ` equals
`1 / (12 · 4ⁿ · 3ᵏ)`.
-/

@[expose] public section

noncomputable section

namespace Waists

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

/-- The projection `ℝⁿ⁺¹ → ℝⁿ` forgetting the last coordinate. -/
def dropLast (n : ℕ) (y : E (n + 1)) : E n :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm fun i => y (Fin.castSucc i)

/-- The graph map `x ↦ (x, √(1 - ‖x‖²))` of the upper hemisphere over the unit ball. -/
def hemiGraph (n : ℕ) (x : E n) : E (n + 1) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
    fun i => Fin.lastCases (Real.sqrt (1 - ‖x‖ ^ 2)) (fun j => x j) i

theorem dropLast_apply (n : ℕ) (y : E (n + 1)) (i : Fin n) :
    dropLast n y i = y (Fin.castSucc i) := rfl

theorem hemiGraph_castSucc (n : ℕ) (x : E n) (i : Fin n) :
    hemiGraph n x (Fin.castSucc i) = x i := by
  simp [hemiGraph]

theorem hemiGraph_last (n : ℕ) (x : E n) :
    hemiGraph n x (Fin.last n) = Real.sqrt (1 - ‖x‖ ^ 2) := by
  simp [hemiGraph]

theorem dropLast_hemiGraph (n : ℕ) (x : E n) : dropLast n (hemiGraph n x) = x := by
  ext i
  rw [dropLast_apply, hemiGraph_castSucc]

theorem lipschitzWith_dropLast (n : ℕ) : LipschitzWith 1 (dropLast n) := by
  refine LipschitzWith.of_dist_le_mul fun y z => ?_
  rw [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_castSucc]
  simp only [dropLast_apply]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem continuous_hemiGraph (n : ℕ) : Continuous (hemiGraph n) := by
  refine (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last]
    fun_prop
  · simp only [Fin.lastCases_castSucc]
    fun_prop

theorem norm_hemiGraph {n : ℕ} {x : E n} (hx : ‖x‖ ≤ 1) : ‖hemiGraph n x‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
  simp only [hemiGraph_castSucc, hemiGraph_last, Real.norm_eq_abs, sq_abs]
  have h1 : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  rw [Real.sq_sqrt h1]
  have h2 : ∑ i, x i ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simp
  rw [h2]
  simp

theorem hemiGraph_mem_sphere {n : ℕ} {x : E n} (hx : x ∈ closedBall (0 : E n) 1) :
    hemiGraph n x ∈ sphere (0 : E (n + 1)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  exact norm_hemiGraph (by simpa using hx)

/-- The explicit constant of the unnormalized Hausdorff-measure fibre bound for the unit ball. -/
theorem fiberConst_unitBall {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Klartag.fiberConst n k (closedBall (0 : E n) 1) = ((12 : ℝ≥0∞) * 4 ^ n * 3 ^ k)⁻¹ := by
  haveI : Nontrivial (E n) := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    infer_instance
  have hdiam : diam (closedBall (0 : E n) 1) = 2 := by
    rw [Metric.diam_closedBall_eq _ zero_le_one]; ring
  have hvol : volume (closedBall (0 : E n) 1) = volume (ball (0 : E n) 1) :=
    Measure.addHaar_closedBall_eq_addHaar_ball _ _ _
  unfold Klartag.fiberConst Klartag.frostConst
  rw [hdiam, hvol]
  set V := volume (ball (0 : E n) 1)
  have hV0 : V ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have key : ∀ a : ℝ≥0∞, a * V⁻¹ * V = a := fun a => by
    rw [mul_assoc, ENNReal.inv_mul_cancel hV0 hVt, mul_one]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos
    (ENNReal.toReal_pos hV0 hVt), ENNReal.ofReal_toReal hVt, key]
  have h1 : ENNReal.ofReal (12 * 2 ^ n * (2 * (2 + 1)) ^ k) = ((12 * 2 ^ n * 6 ^ k : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; ring
  have h2 : 12 * 2 ^ n * 6 ^ k * 2 ^ (n - k) = 12 * 4 ^ n * 3 ^ k := by
    have : (6 : ℕ) ^ k * 2 ^ (n - k) = 3 ^ k * 2 ^ n := by
      rw [show (6 : ℕ) = 3 * 2 by rfl, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hkn]
    rw [show (4 : ℕ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; rfl]
    calc 12 * 2 ^ n * 6 ^ k * 2 ^ (n - k) = 12 * 2 ^ n * (6 ^ k * 2 ^ (n - k)) := by ring
      _ = _ := by rw [this]; ring
  rw [h1]
  congr 1
  exact_mod_cast h2

/-- **Explicit unnormalized Hausdorff-measure lower bound on spherical fibers.**  For every
continuous `f : 𝕊ⁿ → ℝᵏ` with `1 ≤ k ≤ n` there is `y` whose fibre has unnormalized
`(n - k)`-dimensional Hausdorff measure `μH[n - k]` (defined from `(ediam Sᵢ)^{n-k}` without the
unit-ball normalization factor `ω_{n-k} / 2^{n-k}`, in the chordal metric on `𝕊ⁿ`) at least
`1 / (12 · 4ⁿ · 3ᵏ)`.  (Motivated by Gromov's waist problem; Akopyan modification of Klartag's
argument; Gromov conjectured the sharp constant `vol 𝕊ⁿ⁻ᵏ`, while this theorem establishes an
explicit positive lower bound.) -/
theorem sphere_hausdorff_waist {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (f : S n → E k)
    (hf : Continuous f) :
    ∃ y, ((12 : ℝ≥0∞) * 4 ^ n * 3 ^ k)⁻¹ ≤ μH[((n - k : ℕ) : ℝ)] (f ⁻¹' {y}) := by
  classical
  rcases hkn.lt_or_eq with hkn | rfl
  swap
  · set p : S k := ⟨hemiGraph k 0, hemiGraph_mem_sphere (mem_closedBall_self zero_le_one)⟩
    refine ⟨f p, ?_⟩
    calc ((12 : ℝ≥0∞) * 4 ^ k * 3 ^ k)⁻¹ ≤ 1 :=
          ENNReal.inv_le_one.2 (one_le_mul (one_le_mul (by norm_num) (one_le_pow₀ (by norm_num)))
            (one_le_pow₀ (by norm_num)))
      _ = μH[((k - k : ℕ) : ℝ)] ({p} : Set (S k)) := by
          rw [Nat.sub_self, Nat.cast_zero, Measure.hausdorffMeasure_zero_singleton]
      _ ≤ _ := measure_mono (by simp)
  set K := closedBall (0 : E n) 1
  let F : E n → E k := fun x =>
    if h : hemiGraph n x ∈ sphere (0 : E (n + 1)) 1 then f ⟨hemiGraph n x, h⟩ else 0
  have hF : ContinuousOn F K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : K.domRestrict F =
        f ∘ (fun x : K => (⟨hemiGraph n x, hemiGraph_mem_sphere x.2⟩ : S n)) :=
      funext fun x => by
        simp only [Set.domRestrict_apply, Function.comp_apply, F, dif_pos (hemiGraph_mem_sphere x.2)]
    rw [this]
    exact hf.comp (((continuous_hemiGraph n).comp continuous_subtype_val).subtype_mk _)
  have hKi : (interior K).Nonempty := by
    rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩
  obtain ⟨y, hy⟩ := Klartag.hausdorffMeasure_fiber_ge hk hkn (isCompact_closedBall _ _)
    (convex_closedBall _ _) hKi F hF
  rw [fiberConst_unitBall hk hkn.le] at hy
  refine ⟨y, hy.trans ?_⟩
  have hd : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsub : K ∩ F ⁻¹' {y} ⊆ dropLast n '' (Subtype.val '' (f ⁻¹' {y})) := by
    rintro x ⟨hxK, hxF⟩
    refine ⟨hemiGraph n x, ⟨⟨hemiGraph n x, hemiGraph_mem_sphere hxK⟩, ?_, rfl⟩,
      dropLast_hemiGraph n x⟩
    simp only [mem_preimage, mem_singleton_iff, F, dif_pos (hemiGraph_mem_sphere hxK)] at hxF ⊢
    exact hxF
  calc μH[((n - k : ℕ) : ℝ)] (K ∩ F ⁻¹' {y})
      ≤ μH[((n - k : ℕ) : ℝ)] (dropLast n '' (Subtype.val '' (f ⁻¹' {y}))) := measure_mono hsub
    _ ≤ (1 : ℝ≥0∞) ^ ((n - k : ℕ) : ℝ) * μH[((n - k : ℕ) : ℝ)] (Subtype.val '' (f ⁻¹' {y})) := by
      exact_mod_cast (lipschitzWith_dropLast n).hausdorffMeasure_image_le hd _
    _ = μH[((n - k : ℕ) : ℝ)] (f ⁻¹' {y}) := by
      rw [ENNReal.one_rpow, one_mul, isometry_subtype_coe.hausdorffMeasure_image (Or.inl hd)]

/-- The case `k = 0` of the waist (the only fibre is the whole sphere): `μH[n] (𝕊ⁿ) > 0`. -/
theorem hausdorffMeasure_sphere_pos (n : ℕ) : 0 < μH[(n : ℝ)] (univ : Set (S n)) := by
  have hd : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hpos : 0 < μH[(n : ℝ)] (closedBall (0 : E n) 1) := by
    have : Measure.IsAddHaarMeasure (G := E n) μH[Module.finrank ℝ (E n)] := inferInstance
    rw [finrank_euclideanSpace_fin] at this
    exact measure_closedBall_pos _ _ one_pos
  have hsub : closedBall (0 : E n) 1 ⊆ dropLast n '' (Subtype.val '' (univ : Set (S n))) :=
    fun x hx => ⟨hemiGraph n x, ⟨⟨hemiGraph n x, hemiGraph_mem_sphere hx⟩, trivial, rfl⟩,
      dropLast_hemiGraph n x⟩
  calc 0 < μH[(n : ℝ)] (closedBall (0 : E n) 1) := hpos
    _ ≤ μH[(n : ℝ)] (dropLast n '' (Subtype.val '' (univ : Set (S n)))) := measure_mono hsub
    _ ≤ (1 : ℝ≥0∞) ^ (n : ℝ) * μH[(n : ℝ)] (Subtype.val '' (univ : Set (S n))) := by
      exact_mod_cast (lipschitzWith_dropLast n).hausdorffMeasure_image_le hd _
    _ = μH[(n : ℝ)] (univ : Set (S n)) := by
      rw [ENNReal.one_rpow, one_mul, isometry_subtype_coe.hausdorffMeasure_image (Or.inl hd)]

end Waists
