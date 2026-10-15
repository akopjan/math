module

public import RequestProject.Waist.Approximation

/-!
# Reduction of the waist inequality to smooth maps

Every continuous map `𝕊ⁿ → ℝᵏ` is a uniform limit of restrictions of smooth maps
`ℝ^{n+1} → ℝᵏ` (Stone–Weierstrass).  Together with `exists_fiber_of_uniform_approx`, this shows
that the waist inequality for smooth maps implies it for all continuous maps — the last
paragraph of the paper.
-/

@[expose] public section

noncomputable section

namespace Waist

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal ContDiff

variable {n k : ℕ}

/-- The restriction to the sphere of a smooth map `ℝ^{n+1} → ℝᵏ`. -/
def restrictSph (G : E n → EuclideanSpace ℝ (Fin k)) (hG : Continuous G) :
    C(Sph n, EuclideanSpace ℝ (Fin k)) :=
  ⟨fun x => G x, hG.comp continuous_subtype_val⟩

/-- The subalgebra of `C(𝕊ⁿ, ℝ)` of restrictions of smooth functions on `ℝ^{n+1}`. -/
def smoothRestrictions (n : ℕ) : Subalgebra ℝ C(Sph n, ℝ) where
  carrier := {g | ∃ G : E n → ℝ, ContDiff ℝ ∞ G ∧ ∀ x, g x = G x}
  mul_mem' := by
    rintro a b ⟨G, hG, ha⟩ ⟨H, hH, hb⟩
    exact ⟨fun v => G v * H v, hG.mul hH, fun x => by simp [ha, hb]⟩
  add_mem' := by
    rintro a b ⟨G, hG, ha⟩ ⟨H, hH, hb⟩
    exact ⟨fun v => G v + H v, hG.add hH, fun x => by simp [ha, hb]⟩
  algebraMap_mem' := fun r => ⟨fun _ => r, contDiff_const, fun x => by simp⟩

theorem smoothRestrictions_separatesPoints : (smoothRestrictions n).SeparatesPoints := by
  intro x y hxy
  have hne : (x : E n) ≠ (y : E n) := fun h => hxy (Subtype.ext h)
  obtain ⟨i, hi⟩ : ∃ i, (x : E n).ofLp i ≠ (y : E n).ofLp i := by
    by_contra h
    push_neg at h
    exact hne (WithLp.ofLp_injective 2 (funext h))
  refine ⟨fun p => (p : E n).ofLp i, ⟨⟨fun p => (p : E n).ofLp i, by fun_prop⟩,
    ⟨fun v => v.ofLp i, by simpa using ((contDiff_piLp (𝕜 := ℝ) (n := ∞) 2).1 contDiff_id) i,
      fun p => rfl⟩, rfl⟩,
    hi⟩

/-- Every continuous map `𝕊ⁿ → ℝᵏ` is uniformly approximated by restrictions of smooth maps. -/
theorem exists_smooth_near (f : C(Sph n, EuclideanSpace ℝ (Fin k))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : E n → EuclideanSpace ℝ (Fin k), ContDiff ℝ ∞ G ∧ ∀ x : Sph n, dist (G x) (f x) ≤ δ := by
  set η : ℝ := δ / (k + 1) with hη
  have hη0 : 0 < η := by positivity
  have hcoord : ∀ i : Fin k, ∃ Gi : E n → ℝ, ContDiff ℝ ∞ Gi ∧ ∀ x : Sph n,
      dist (Gi x) ((f x).ofLp i) ≤ η := by
    intro i
    let fi : C(Sph n, ℝ) := ⟨fun x => (f x).ofLp i, by fun_prop⟩
    obtain ⟨⟨g, G, hG, hgG⟩, hg⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints _
        smoothRestrictions_separatesPoints fi η hη0
    refine ⟨G, hG, fun x => ?_⟩
    have h1 : dist (g x) (fi x) ≤ dist g fi := ContinuousMap.dist_apply_le_dist x
    rw [dist_eq_norm] at h1 ⊢
    rw [← hgG x]
    calc ‖g x - (f x).ofLp i‖ = ‖g x - fi x‖ := rfl
      _ ≤ ‖g - fi‖ := by rw [← dist_eq_norm, ← dist_eq_norm]; exact h1
      _ ≤ η := hg.le
  choose G hG hGd using hcoord
  refine ⟨fun v => WithLp.toLp 2 (fun i => G i v), ?_, fun x => ?_⟩
  · rw [contDiff_piLp]; intro i; simpa using hG i
  · rw [EuclideanSpace.dist_eq]
    have hsum : ∑ i : Fin k, dist ((WithLp.toLp 2 (fun i => G i (x : E n)) :
        EuclideanSpace ℝ (Fin k)).ofLp i) ((f x).ofLp i) ^ 2 ≤ δ ^ 2 := by
      calc ∑ i : Fin k, dist ((WithLp.toLp 2 (fun i => G i (x : E n)) :
            EuclideanSpace ℝ (Fin k)).ofLp i) ((f x).ofLp i) ^ 2
          ≤ ∑ _i : Fin k, η ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have := hGd i x
            simp only
            exact pow_le_pow_left₀ dist_nonneg this 2
        _ = k * η ^ 2 := by simp
        _ ≤ (k + 1) ^ 2 * η ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        _ = δ ^ 2 := by rw [hη]; field_simp
    calc √(∑ i : Fin k, dist ((WithLp.toLp 2 (fun i => G i (x : E n)) :
          EuclideanSpace ℝ (Fin k)).ofLp i) ((f x).ofLp i) ^ 2) ≤ √(δ ^ 2) :=
          Real.sqrt_le_sqrt hsum
      _ = δ := Real.sqrt_sq hδ.le

/-- **Reduction to smooth maps.**  If, for some `ε` and `w`, every restriction of a smooth map
`ℝ^{n+1} → ℝᵏ` to the sphere has a fibre whose `ε`-neighbourhood has measure at least `w`, then
the same holds for every continuous map `𝕊ⁿ → ℝᵏ`. -/
theorem exists_fiber_of_smooth (ε : ℝ) (w : ℝ≥0∞)
    (h : ∀ (G : E n → EuclideanSpace ℝ (Fin k)) (hG : ContDiff ℝ ∞ G),
      ∃ z, w ≤ sphereMeasure n (tube (restrictSph G hG.continuous ⁻¹' {z}) ε))
    (f : C(Sph n, EuclideanSpace ℝ (Fin k))) :
    ∃ z, w ≤ sphereMeasure n (tube (f ⁻¹' {z}) ε) := by
  refine exists_fiber_of_uniform_approx f ε w fun δ hδ => ?_
  obtain ⟨G, hG, hGd⟩ := exists_smooth_near f hδ
  exact ⟨restrictSph G hG.continuous, hGd, h G hG⟩

end Waist
