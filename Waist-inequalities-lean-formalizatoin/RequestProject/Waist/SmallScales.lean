module

public import RequestProject.Waist.Sphere

/-!
# Only scales `ε < π/2` matter in Theorem 1.1

The closed `π/2`-neighbourhood of the equatorial sphere `𝕊^{n-k}` is all of `𝕊ⁿ`, and the open
one misses only the complementary great sphere `𝕊^{k-1}` (`coEquator n k`), a null set.  Hence,
by continuity of the measure from below, a point `z` that satisfies the waist inequality for
every `0 < ε < π/2` automatically satisfies it for every `ε > 0`
(`waist_of_waist_lt_pi_div_two`).

For a fixed `ε ≥ π/2` and a point `z` that may depend on `ε`, the inequality instead follows from
Borsuk–Ulam (`gromov_waist_of_pi_div_two_le` in `GBUOneStep.lean`).
-/

@[expose] public section

noncomputable section

namespace Waist

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise

/-- The great sphere `𝕊^{k-1}` complementary to `equator n k`: the unit vectors whose first
`n - k + 1` coordinates vanish. -/
def coEquator (n k : ℕ) : Set (Sph n) :=
  {x | ∀ i : Fin (n + 1), (i : ℕ) ≤ n - k → (x : E n) i = 0}

/-- The complementary great sphere is a null set. -/
theorem sphereMeasure_coEquator (n k : ℕ) : sphereMeasure n (coEquator n k) = 0 := by
  set V : Submodule ℝ (E n) :=
    { carrier := {v | ∀ i : Fin (n + 1), (i : ℕ) ≤ n - k → v i = 0}
      add_mem' := by intro a b ha hb i hi; simp [ha i hi, hb i hi]
      zero_mem' := by intro i _; simp
      smul_mem' := by intro c a ha i hi; simp [ha i hi] } with hV
  have hmeas : MeasurableSet (coEquator n k) := by
    have : coEquator n k = ⋂ i : Fin (n + 1), ⋂ (_ : (i : ℕ) ≤ n - k),
        {x : Sph n | (x : E n) i = 0} := by
      ext x; simp [coEquator]
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
    exact (isClosed_eq (by fun_prop) continuous_const).measurableSet
  unfold sphereMeasure
  rw [Measure.toSphere_apply' _ hmeas]
  have hsub : Ioo (0 : ℝ) 1 • (Subtype.val '' coEquator n k) ⊆ (V : Set (E n)) := by
    rintro _ ⟨t, -, _, ⟨x, hx, rfl⟩, rfl⟩ i hi
    simp [hx i hi]
  have hne : V ≠ ⊤ := by
    intro h
    have : (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) ∈ V := h ▸ Submodule.mem_top
    have h0 := this 0 (by simp)
    simp at h0
  rw [measure_mono_null hsub (Measure.addHaar_submodule _ _ hne), mul_zero]

/-- Every point off the complementary great sphere is at distance `< π/2` from the equator. -/
theorem exists_mem_equator_geoDist_lt {n k : ℕ} (x : Sph n) (hx : x ∉ coEquator n k) :
    ∃ y ∈ equator n k, geoDist x y < Real.pi / 2 := by
  set w : E n := WithLp.toLp 2 (fun i => if (i : ℕ) ≤ n - k then (x : E n) i else 0) with hw
  have hxw : ⟪(x : E n), w⟫ = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hw]
    split_ifs <;> simp
  have hw0 : w ≠ 0 := by
    intro h
    apply hx
    intro i hi
    have := congrArg (fun v : E n => v i) h
    simpa [hw, hi] using this
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  set y : E n := ‖w‖⁻¹ • w with hy
  have hy1 : y ∈ Metric.sphere (0 : E n) 1 := by
    simp [hy, norm_smul, hwpos.ne']
  refine ⟨⟨y, hy1⟩, ?_, ?_⟩
  · intro i hi
    have : ¬ (i : ℕ) ≤ n - k := by omega
    simp [hy, hw, this]
  · rw [geoDist_eq_arccos, Real.arccos_lt_pi_div_two]
    show 0 < ⟪(x : E n), y⟫
    rw [hy, real_inner_smul_right, hxw]
    have : ‖w‖⁻¹ * ‖w‖ ^ 2 = ‖w‖ := by field_simp
    rw [this]; exact hwpos

/-- The radii `π/2 - 1/(m+2)` increase to `π/2`. -/
private theorem pi_div_two_sub_pos (m : ℕ) : 0 < Real.pi / 2 - 1 / ((m : ℝ) + 2) := by
  have h1 : 1 / ((m : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
  linarith [Real.pi_gt_three]

private theorem radii_mono : Monotone fun m : ℕ => Real.pi / 2 - 1 / ((m : ℝ) + 2) := by
  intro a b hab
  have : 1 / ((b : ℝ) + 2) ≤ 1 / ((a : ℝ) + 2) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 2)
  simp only; linarith

theorem tube_mono_radius {n : ℕ} (A : Set (Sph n)) {ε ε' : ℝ} (h : ε ≤ ε') :
    tube A ε ⊆ tube A ε' := fun _ ⟨y, hy, hxy⟩ => ⟨y, hy, hxy.trans h⟩

/-- **Reduction to small scales.**  If a point `z` satisfies the waist inequality for every
`0 < ε < π/2`, it satisfies it for every `ε > 0`.  The set `A` is arbitrary (e.g. a fibre). -/
theorem waist_of_waist_lt_pi_div_two {n k : ℕ} {A : Set (Sph n)}
    (h : ∀ ε, 0 < ε → ε < Real.pi / 2 →
      sphereMeasure n (tube (equator n k) ε) ≤ sphereMeasure n (tube A ε)) :
    ∀ ε > 0, sphereMeasure n (tube (equator n k) ε) ≤ sphereMeasure n (tube A ε) := by
  intro ε hε
  rcases lt_or_ge ε (Real.pi / 2) with hlt | hge
  · exact h ε hε hlt
  set r : ℕ → ℝ := fun m => Real.pi / 2 - 1 / ((m : ℝ) + 2) with hr
  have hr_lt : ∀ m, r m < Real.pi / 2 := fun m => by
    simp only [hr]; have : 0 < 1 / ((m : ℝ) + 2) := by positivity
    linarith
  have hcover : (coEquator n k)ᶜ ⊆ ⋃ m, tube (equator n k) (r m) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := exists_mem_equator_geoDist_lt x hx
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hxy)
    have hm' : geoDist x y < r m := by
      have : 1 / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      simp only [hr]; linarith
    exact mem_iUnion.2 ⟨m, y, hy, hm'.le⟩
  calc sphereMeasure n (tube (equator n k) ε)
      ≤ sphereMeasure n univ := measure_mono (subset_univ _)
    _ ≤ sphereMeasure n (coEquator n k) + sphereMeasure n (coEquator n k)ᶜ := by
        rw [← union_compl_self (coEquator n k)]
        exact (measure_mono (by simp)).trans (measure_union_le _ _)
    _ = sphereMeasure n (coEquator n k)ᶜ := by rw [sphereMeasure_coEquator, zero_add]
    _ ≤ sphereMeasure n (⋃ m, tube (equator n k) (r m)) := measure_mono hcover
    _ = ⨆ m, sphereMeasure n (tube (equator n k) (r m)) :=
        Monotone.measure_iUnion fun a b hab => tube_mono_radius _ (radii_mono hab)
    _ ≤ ⨆ m, sphereMeasure n (tube A (r m)) :=
        iSup_mono fun m => h _ (pi_div_two_sub_pos m) (hr_lt m)
    _ ≤ sphereMeasure n (tube A ε) :=
        iSup_le fun m => measure_mono (tube_mono_radius _ ((hr_lt m).le.trans hge))

/-- Theorem 1.1 in the form `∃ z, ∀ ε > 0, …` follows from its restriction to `0 < ε < π/2`. -/
theorem waist_of_exists_waist_lt_pi_div_two {n k m : ℕ}
    (f : Sph n → EuclideanSpace ℝ (Fin m))
    (h : ∃ z, ∀ ε, 0 < ε → ε < Real.pi / 2 →
      sphereMeasure n (tube (equator n k) ε) ≤ sphereMeasure n (tube (f ⁻¹' {z}) ε)) :
    ∃ z, ∀ ε > 0,
      sphereMeasure n (tube (equator n k) ε) ≤ sphereMeasure n (tube (f ⁻¹' {z}) ε) := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, waist_of_waist_lt_pi_div_two hz⟩

end Waist
