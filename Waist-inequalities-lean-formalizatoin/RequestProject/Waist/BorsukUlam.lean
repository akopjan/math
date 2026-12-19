module

public import RequestProject.Waist.BorsukUlamTucker

/-!
# Borsuk–Ulam on `𝕊ⁿ` and rotation invariance of the sphere measure

* `Waist.borsuk_ulam'` — Theorem 2 of the paper (maps `𝕊ⁿ → ℝᵏ`, `k ≤ n`), deduced from
  `borsuk_ulam_sph` (`BorsukUlamTucker.lean`, via the Tucker-type lemma of `TuckerContinuous.lean`);
* `Waist.sphereMeasure_preimage_rot` — `sphereMeasure` is invariant under linear isometries;
* `Waist.sphereMeasure_tube_pair` — all antipodal pairs have tubes of the same measure.
-/

@[expose] public section

noncomputable section

namespace Waist

open MeasureTheory Metric Set Filter Topology
open scoped Pointwise RealInnerProductSpace

/-- **Theorem 2 (Borsuk–Ulam).**  For every continuous `f : 𝕊ⁿ → ℝᵏ` with `k ≤ n`, some fibre
of `f` contains two antipodal points. -/
theorem borsuk_ulam' {n k : ℕ} (hk : k ≤ n) (f : C(Sph n, EuclideanSpace ℝ (Fin k))) :
    ∃ x : Sph n, f x = f (-x) := by
  cases n with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.1 hk
    exact ⟨⟨EuclideanSpace.single 0 1, by simp⟩, Subsingleton.elim _ _⟩
  | succ m =>
    let pad : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin (m + 1)) := fun v =>
      WithLp.toLp 2 (fun j : Fin (m + 1) => if h : (j : ℕ) < k then v ⟨j, h⟩ else 0)
    have hpad : Continuous pad := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
      by_cases h : (j : ℕ) < k
      · simp only [h, dite_true]; fun_prop
      · simp only [h, dite_false]; exact continuous_const
    let g : C(Sph (m + 1), EuclideanSpace ℝ (Fin (m + 1))) :=
      ⟨fun x => pad (f x), hpad.comp f.continuous⟩
    obtain ⟨x, hx⟩ := borsuk_ulam_sph g
    refine ⟨x, ?_⟩
    ext i
    have hi : (i : ℕ) < m + 1 := lt_of_lt_of_le i.2 hk
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) => v ⟨i, hi⟩) hx
    simpa [g, pad, i.2] using this

/-- A linear isometry of `ℝ^{n+1}`, acting on the sphere. -/
def rotSph {n : ℕ} (R : E n ≃ₗᵢ[ℝ] E n) (x : Sph n) : Sph n :=
  ⟨R x, by simp⟩

@[simp] theorem coe_rotSph {n : ℕ} (R : E n ≃ₗᵢ[ℝ] E n) (x : Sph n) :
    (rotSph R x : E n) = R x := rfl

theorem geoDist_rotSph {n : ℕ} (R : E n ≃ₗᵢ[ℝ] E n) (x y : Sph n) :
    geoDist (rotSph R x) (rotSph R y) = geoDist x y := by
  simp only [geoDist, coe_rotSph]
  exact LinearIsometry.angle_map R.toLinearIsometry _ _

theorem rotSph_neg {n : ℕ} (R : E n ≃ₗᵢ[ℝ] E n) (x : Sph n) : rotSph R (-x) = -rotSph R x := by
  apply Subtype.ext
  simp [rotSph]

theorem rotSph_injective {n : ℕ} (R : E n ≃ₗᵢ[ℝ] E n) : Function.Injective (rotSph R) := by
  intro x y h
  apply Subtype.ext
  exact R.injective (congrArg Subtype.val h)

theorem continuous_rotSph {n : ℕ} (R : E n ≃ₗᵢ[ℝ] E n) : Continuous (rotSph R) :=
  (R.continuous.comp continuous_subtype_val).subtype_mk _

/-- The cone construction commutes with linear isometries. -/
theorem cone_preimage_rot {n : ℕ} (R : E n ≃ₗᵢ[ℝ] E n) (s : Set (Sph n)) :
    Ioo (0 : ℝ) 1 • ((↑) '' (rotSph R ⁻¹' s) : Set (E n)) =
      R ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s : Set (E n))) := by
  ext y
  simp only [Set.mem_smul, mem_image, mem_preimage]
  constructor
  · rintro ⟨t, ht, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨t, ht, _, ⟨_, hx, rfl⟩, by simp⟩
  · rintro ⟨t, ht, _, ⟨z, hz, rfl⟩, hy⟩
    let x : Sph n := ⟨R.symm z, by simp⟩
    refine ⟨t, ht, _, ⟨x, ?_, rfl⟩, ?_⟩
    · have : rotSph R x = z := Subtype.ext (by simp [x])
      show rotSph R x ∈ s
      rw [this]; exact hz
    · apply R.injective
      rw [← hy]
      simp [x]

/-- The sphere measure is invariant under linear isometries. -/
theorem sphereMeasure_preimage_rot {n : ℕ} (R : E n ≃ₗᵢ[ℝ] E n) {s : Set (Sph n)}
    (hs : MeasurableSet s) : sphereMeasure n (rotSph R ⁻¹' s) = sphereMeasure n s := by
  have hs' : MeasurableSet (rotSph R ⁻¹' s) := (continuous_rotSph R).measurable hs
  rw [sphereMeasure, Measure.toSphere_apply' _ hs, Measure.toSphere_apply' _ hs',
    cone_preimage_rot]
  congr 1
  exact (R.measurePreserving).measure_preimage_emb R.toHomeomorph.measurableEmbedding _

/-- Any point of the sphere can be moved to any other one by a linear isometry. -/
theorem exists_rot {n : ℕ} (x y : Sph n) : ∃ R : E n ≃ₗᵢ[ℝ] E n, rotSph R x = y := by
  refine ⟨Submodule.reflection (ℝ ∙ ((x : E n) - y))ᗮ, Subtype.ext ?_⟩
  simp only [coe_rotSph]
  exact Submodule.reflection_sub (by simp)

theorem rotSph_preimage_tube_pair {n : ℕ} (R : E n ≃ₗᵢ[ℝ] E n) {x y : Sph n}
    (h : rotSph R x = y) (ε : ℝ) :
    rotSph R ⁻¹' tube {y, -y} ε = tube {x, -x} ε := by
  subst h
  ext a
  simp only [mem_preimage, tube, mem_insert_iff, mem_singleton_iff, mem_setOf_eq,
    exists_eq_or_imp, exists_eq_left]
  rw [← rotSph_neg, geoDist_rotSph, geoDist_rotSph]

/-- All antipodal pairs have tubular neighbourhoods of the same measure. -/
theorem sphereMeasure_tube_pair {n : ℕ} (x y : Sph n) (ε : ℝ) :
    sphereMeasure n (tube {x, -x} ε) = sphereMeasure n (tube {y, -y} ε) := by
  obtain ⟨R, hR⟩ := exists_rot x y
  have hc : IsClosed (tube ({y, -y} : Set (Sph n)) ε) :=
    isClosed_tube ((Set.finite_singleton _).insert _).isClosed ε
  rw [← rotSph_preimage_tube_pair R hR ε, sphereMeasure_preimage_rot R hc.measurableSet]

/-- The north pole `e₀` of `𝕊ⁿ`. -/
def pole (n : ℕ) : Sph n :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The equatorial `0`-sphere is the pair of poles `±e₀`. -/
theorem equator_self_subset (n : ℕ) : equator n n ⊆ {pole n, -pole n} := by
  intro x hx
  simp only [equator, Nat.sub_self, mem_setOf_eq] at hx
  have hx0 : ∀ i : Fin (n + 1), i ≠ 0 → (x : E n) i = 0 := fun i hi =>
    hx i (Nat.pos_of_ne_zero fun h => hi (Fin.ext h))
  have hnorm : ‖(x : E n)‖ ^ 2 = ((x : E n) 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp
    · intro i _ hi; simp [hx0 i hi]
    · simp
  have h1 : ((x : E n) 0) ^ 2 = 1 := by rw [← hnorm]; simp
  have hcases : (x : E n) 0 = 1 ∨ (x : E n) 0 = -1 := by
    have h2 : ((x : E n) 0 - 1) * ((x : E n) 0 + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 h2 with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hcases with h | h
  · left
    apply Subtype.ext
    ext i
    by_cases hi : i = 0
    · subst hi; simp [pole, h]
    · simp [pole, hx0 i hi, EuclideanSpace.single_apply, hi]
  · right
    apply Subtype.ext
    ext i
    by_cases hi : i = 0
    · subst hi; simp [pole, h]
    · simp [pole, hx0 i hi, EuclideanSpace.single_apply, hi]

/-- **Theorem 1.1 for `k = n`** (from Borsuk–Ulam): some fibre contains an antipodal pair, whose
tubes are at least as large as those of the equatorial `0`-sphere `{±e₀}`. -/
theorem gromov_waist_top {n : ℕ} (f : C(Sph n, EuclideanSpace ℝ (Fin n))) :
    ∃ z, ∀ ε > 0,
      sphereMeasure n (tube (equator n n) ε) ≤ sphereMeasure n (tube (f ⁻¹' {z}) ε) := by
  obtain ⟨x, hx⟩ := borsuk_ulam' le_rfl f
  refine ⟨f x, fun ε _ => ?_⟩
  calc sphereMeasure n (tube (equator n n) ε)
      ≤ sphereMeasure n (tube {pole n, -pole n} ε) :=
        measure_mono (tube_mono (equator_self_subset n) ε)
    _ = sphereMeasure n (tube {x, -x} ε) := sphereMeasure_tube_pair _ _ ε
    _ ≤ sphereMeasure n (tube (f ⁻¹' {f x}) ε) := by
        refine measure_mono (tube_mono ?_ ε)
        intro y hy
        rcases hy with rfl | rfl
        · rfl
        · simp [hx]

/-- **Theorem 1.1 for `k = 0`** (trivial: the only fibre is the whole sphere). -/
theorem gromov_waist_zero {n : ℕ} (f : C(Sph n, EuclideanSpace ℝ (Fin 0))) :
    ∃ z, ∀ ε > 0,
      sphereMeasure n (tube (equator n 0) ε) ≤ sphereMeasure n (tube (f ⁻¹' {z}) ε) := by
  refine ⟨0, fun ε _ => measure_mono (tube_mono ?_ ε)⟩
  intro x _
  exact Subsingleton.elim _ _

/-- The unit vector `ι u` for a linear isometric embedding `ι : ℝ^{k+1} → ℝ^{n+1}`. -/
def embSph {n k : ℕ} (ι : E k →ₗᵢ[ℝ] E n) (u : Sph k) : Sph n :=
  ⟨ι u, by simp⟩

theorem continuous_embSph {n k : ℕ} (ι : E k →ₗᵢ[ℝ] E n) : Continuous (embSph ι) :=
  (ι.continuous.comp continuous_subtype_val).subtype_mk _

theorem embSph_neg {n k : ℕ} (ι : E k →ₗᵢ[ℝ] E n) (u : Sph k) :
    embSph ι (-u) = -embSph ι u :=
  Subtype.ext (by simp [embSph])

end Waist
