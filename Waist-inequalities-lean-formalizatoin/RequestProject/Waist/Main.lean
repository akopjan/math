module

public import RequestProject.Waist.Smooth
public import RequestProject.Waist.Partitions
public import RequestProject.Waist.BorsukUlam
public import RequestProject.Waist.KlartagWaist
public import RequestProject.Waist.WaistOne
public import RequestProject.Waist.GBUReduction

/-!
# Main statements of Memarian, *On Gromov's waist of the sphere theorem* (arXiv:0911.3972)

* `Waist.gromov_waist` — Theorem 1.1 (Gromov's waist of the sphere theorem);
* `Waist.borsuk_ulam` — Theorem 2 (classical Borsuk–Ulam, in the form used in the paper);
* `Waist.gromov_borsuk_ulam` — Theorem 3 (the Gromov–Borsuk–Ulam theorem);
* `Waist.pancake_partition_codim_one` — Theorem 4 (partitions into pancakes) for `n = k + 1`,
  in `PancakeCodimOne.lean`.

Theorems 3 and 4 are stated in the paper for `k ≤ n`; for `k = n` both are false (explicit
counterexample in `Counterexample.lean`), so they are stated here for `k < n`.

Theorem 2 is proved from the Tucker-type lemma (`BorsukUlamTucker.lean`), without external
libraries.  Theorem 1.1 is fully proved: `k = 0` is trivial, `k = 1` follows from Lévy's
isoperimetric inequality, `k = n` from Borsuk–Ulam, and `1 < k < n` by Klartag's localization
scheme carried over to the sphere (`KlartagWaist.lean`).  Theorem 3 (with `k < n`) is fully
proved, from the tree Borsuk–Ulam theorem `tree_borsuk_ulam`.  Theorem 4 is proved for
`n = k + 1` (it is not needed for Theorem 1.1).  Also proved in this file:

* the Borsuk–Ulam theorem for maps to `ℝ⁰` and `ℝ¹` by the intermediate value theorem
  (`borsuk_ulam_of_le_one`);
* the remark of Section 2: in the extreme case `k = n`, `ε ≥ π/2`, the waist inequality follows
  from Borsuk–Ulam (`waist_of_antipodal`), and it holds unconditionally for `n = k = 1`;
* the final step of the paper: the waist inequality for (restrictions of) smooth maps implies
  it for all continuous maps (`waist_of_waist_smooth`).
-/

@[expose] public section

noncomputable section

namespace Waist

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

/-- The waist inequality for the map `f` at scale `ε`: some fibre of `f` has an
`ε`-neighbourhood at least as large as the `ε`-neighbourhood of the equatorial `(n-k)`-sphere. -/
def WaistAt {n k : ℕ} (f : C(Sph n, EuclideanSpace ℝ (Fin k))) (ε : ℝ) : Prop :=
  ∃ z, sphereMeasure n (tube (equator n k) ε) ≤ sphereMeasure n (tube (f ⁻¹' {z}) ε)

/-- Theorem 1.1 in the case `0 < k < n`, obtained by Klartag's localization argument carried
over to the sphere (`gromov_waist_klartag` in `KlartagSphere.lean`).  It rests on the three
ingredients stated there: the partition theorem `klartag_partition_sphere`, the pancake
proposition `klartag_pancake_net` and the center step `klartag_centers_sphere`. -/
theorem gromov_waist_of_pos_of_lt {n k : ℕ} (hk0 : 0 < k) (hkn : k < n)
    (f : C(Sph n, EuclideanSpace ℝ (Fin k))) :
    ∃ z, ∀ ε > 0,
      sphereMeasure n (tube (equator n k) ε) ≤ sphereMeasure n (tube (f ⁻¹' {z}) ε) :=
  gromov_waist_klartag hk0 hkn f

/-- **Theorem 1.1 (Gromov's waist of the sphere theorem).**  For every continuous map
`f : 𝕊ⁿ → ℝᵏ` with `k ≤ n` there is a point `z ∈ ℝᵏ` such that for every `ε > 0`,
`vol(f⁻¹(z) + ε) ≥ vol(𝕊^{n-k} + ε)`.  The cases `k = 0`, `k = 1` and `k = n` are proved
(`gromov_waist_zero`, `gromov_waist_one` via Lévy's isoperimetric inequality,
`gromov_waist_top`); the case `1 < k < n` is `gromov_waist_of_pos_of_lt`. -/
theorem gromov_waist {n k : ℕ} (hk : k ≤ n) (f : C(Sph n, EuclideanSpace ℝ (Fin k))) :
    ∃ z, ∀ ε > 0,
      sphereMeasure n (tube (equator n k) ε) ≤ sphereMeasure n (tube (f ⁻¹' {z}) ε) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact gromov_waist_zero f
  rcases hk.lt_or_eq with hkn | rfl
  · rcases Nat.lt_or_ge 1 k with hk1 | hk1
    · exact gromov_waist_of_pos_of_lt hk0 hkn f
    · obtain rfl : k = 1 := le_antisymm hk1 hk0
      exact gromov_waist_one hk f
  · exact gromov_waist_top f

/-- **Theorem 1.1 in the cases `k ≤ 1` and `k = n`**, proved without any open ingredient:
`k = 0` is trivial, `k = 1` follows from Lévy's isoperimetric inequality (`gromov_waist_one`),
and `k = n` from the Borsuk–Ulam theorem (`gromov_waist_top`). -/
theorem gromov_waist_of_le_one_or_eq {n k : ℕ} (hk : k ≤ n) (hk' : k ≤ 1 ∨ k = n)
    (f : C(Sph n, EuclideanSpace ℝ (Fin k))) :
    ∃ z, ∀ ε > 0,
      sphereMeasure n (tube (equator n k) ε) ≤ sphereMeasure n (tube (f ⁻¹' {z}) ε) := by
  rcases hk' with hk1 | rfl
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk1 with rfl | rfl
    · exact gromov_waist_zero f
    · exact gromov_waist_one hk f
  · exact gromov_waist_top f

/-- **Theorem 1.1 for the spheres `𝕊¹` and `𝕊²`** (all `k ≤ n ≤ 2`), fully proved. -/
theorem gromov_waist_of_le_two {n k : ℕ} (hk : k ≤ n) (hn : n ≤ 2)
    (f : C(Sph n, EuclideanSpace ℝ (Fin k))) :
    ∃ z, ∀ ε > 0,
      sphereMeasure n (tube (equator n k) ε) ≤ sphereMeasure n (tube (f ⁻¹' {z}) ε) :=
  gromov_waist_of_le_one_or_eq hk (by omega) f

/-- Theorem 1.1, in the form actually established at the end of the paper (the point `z` may
depend on `ε`). -/
theorem gromov_waist_eps {n k : ℕ} (hk : k ≤ n) (f : C(Sph n, EuclideanSpace ℝ (Fin k)))
    {ε : ℝ} (hε : 0 < ε) : WaistAt f ε := by
  obtain ⟨z, hz⟩ := gromov_waist hk f
  exact ⟨z, hz ε hε⟩

/-- **The last step of the proof of Theorem 1.1**: the waist inequality at scale `ε` for all
restrictions to `𝕊ⁿ` of smooth maps `ℝ^{n+1} → ℝᵏ` implies it for all continuous maps. -/
theorem waist_of_waist_smooth {n k : ℕ} {ε : ℝ}
    (h : ∀ (G : E n → EuclideanSpace ℝ (Fin k)) (hG : ContDiff ℝ ∞ G),
      WaistAt (restrictSph G hG.continuous) ε)
    (f : C(Sph n, EuclideanSpace ℝ (Fin k))) : WaistAt f ε :=
  exists_fiber_of_smooth ε _ h f

/-- **Theorem 2 (Borsuk–Ulam).**  For every continuous `f : 𝕊ⁿ → ℝᵏ` with `k ≤ n`, some fibre
of `f` contains two antipodal points (the centres of two complementary hemispheres). -/
theorem borsuk_ulam {n k : ℕ} (hk : k ≤ n) (f : C(Sph n, EuclideanSpace ℝ (Fin k))) :
    ∃ x : Sph n, f x = f (-x) :=
  borsuk_ulam' hk f

/-- The north pole `e₀` of `𝕊ⁿ`. -/
def northPole (n : ℕ) : Sph n :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- Borsuk–Ulam for maps to `ℝ⁰` and to `ℝ¹` (`n ≥ 1`), via the intermediate value theorem. -/
theorem borsuk_ulam_of_le_one {n k : ℕ} (hk : k ≤ 1) (hkn : k ≤ n)
    (f : C(Sph n, EuclideanSpace ℝ (Fin k))) : ∃ x : Sph n, f x = f (-x) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
  · exact ⟨northPole n, Subsingleton.elim _ _⟩
  · have hn : 1 ≤ n := hkn
    haveI : ConnectedSpace (Sph n) := by
      have hrank : 1 < Module.rank ℝ (E n) := by
        rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis]
        simp
        exact_mod_cast Nat.lt_succ_of_le hn
      exact isConnected_iff_connectedSpace.1 (isConnected_sphere hrank 0 zero_le_one)
    set g : Sph n → ℝ := fun x => (f x).ofLp 0 - (f (-x)).ofLp 0 with hg
    have hgc : Continuous g := by
      have h1 : Continuous fun x : Sph n => (f x).ofLp 0 := by fun_prop
      have h2 : Continuous fun x : Sph n => (f (-x)).ofLp 0 :=
        h1.comp continuous_neg
      exact h1.sub h2
    have hodd : ∀ x, g (-x) = -g x := by intro x; simp [hg]
    have key : ∃ x, g x = 0 := by
      set x₀ := northPole n
      rcases le_total (g x₀) 0 with h | h
      · obtain ⟨x, -, hx⟩ := isPreconnected_univ.intermediate_value (mem_univ x₀)
          (mem_univ (-x₀)) hgc.continuousOn ⟨h, by rw [hodd]; linarith⟩
        exact ⟨x, hx⟩
      · obtain ⟨x, -, hx⟩ := isPreconnected_univ.intermediate_value (mem_univ (-x₀))
          (mem_univ x₀) hgc.continuousOn ⟨by rw [hodd]; linarith, h⟩
        exact ⟨x, hx⟩
    obtain ⟨x, hx⟩ := key
    refine ⟨x, ?_⟩
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp only [hg] at hx
    linarith

/-- **Remark of Section 2**: for `k = n` and `ε ≥ π/2`, the waist inequality holds as soon as
some fibre contains a pair of antipodal points (the conclusion of Borsuk–Ulam), because the
`π/2`-neighbourhood of `{x, -x}` is the whole sphere. -/
theorem waist_of_antipodal {n : ℕ} (f : C(Sph n, EuclideanSpace ℝ (Fin n))) {x : Sph n}
    (hx : f x = f (-x)) {ε : ℝ} (hε : Real.pi / 2 ≤ ε) : WaistAt f ε := by
  refine ⟨f x, ?_⟩
  rw [tube_pi_div_two_eq_univ (A := f ⁻¹' {f x}) (x := x) rfl hx.symm hε]
  exact measure_mono (subset_univ _)

/-- The case `k = n` of Theorem 1.1 for `ε ≥ π/2`, from Borsuk–Ulam. -/
theorem waist_top_dim {n : ℕ} (f : C(Sph n, EuclideanSpace ℝ (Fin n))) {ε : ℝ}
    (hε : Real.pi / 2 ≤ ε) : WaistAt f ε := by
  obtain ⟨x, hx⟩ := borsuk_ulam le_rfl f
  exact waist_of_antipodal f hx hε

/-- The waist inequality for maps `𝕊¹ → ℝ` at every scale `ε ≥ π/2`, fully proved. -/
theorem waist_circle (f : C(Sph 1, EuclideanSpace ℝ (Fin 1))) {ε : ℝ}
    (hε : Real.pi / 2 ≤ ε) : WaistAt f ε := by
  obtain ⟨x, hx⟩ := borsuk_ulam_of_le_one le_rfl le_rfl f
  exact waist_of_antipodal f hx hε

/-! ### Center maps, pancakes, and Theorems 3 and 4 -/

/-- A *center map*: a map from the open convex subsets of `𝕊ⁿ` to `𝕊ⁿ` which is continuous for
the Hausdorff distance (only nonempty sets matter). -/
structure CenterMap (n : ℕ) where
  /-- the center of a convex set -/
  toFun : Set (Sph n) → Sph n
  /-- continuity with respect to the Hausdorff distance on nonempty open convex sets -/
  continuous_hausdorff : ∀ S : Set (Sph n), IsOpen S → SphConvex S → S.Nonempty →
    ∀ η > 0, ∃ δ > 0, ∀ T : Set (Sph n), IsOpen T → SphConvex T → T.Nonempty →
      hausdorffDist (Subtype.val '' S : Set (E n)) (Subtype.val '' T) < δ →
        dist (toFun S) (toFun T) < η

/-- **Theorem 3 (Gromov–Borsuk–Ulam), corrected.**  Let `f : 𝕊ⁿ → ℝᵏ` be continuous, `k < n`,
and let `c` be a center map.  For every `i`, there is an `i`-step partition `p ∈ P_i` of the
sphere into `2^i` open convex pieces of equal volume `vol(𝕊ⁿ) / 2^i` whose centers all have the
same image under `f`.

*Correction.*  The paper states this for `k ≤ n`.  For `k = n` it is false: see
`not_gromov_borsuk_ulam` (`Counterexample.lean`), an explicit counterexample with `n = k = 1`,
`i = 2`.  Each cut has `n` degrees of freedom but must satisfy `1 + k` conditions (equal volumes
and equal images of the centers), so `k < n` is needed.

*Proof status.*  The corrected statement is derived (`gromov_borsuk_ulam_of_tree`,
`GBUReduction.lean`) from the tree Borsuk–Ulam theorem `tree_borsuk_ulam` (for `ℝ^{k+1}`, all
normals in one `(k+2)`-dimensional subspace), which is proved for every depth in
`TreeBorsukUlam.lean`; so this theorem is fully proved.  It is not used for Theorem 1.1. -/
theorem gromov_borsuk_ulam {n k : ℕ} (hk : k < n) (f : C(Sph n, EuclideanSpace ℝ (Fin k)))
    (c : CenterMap n) (i : ℕ) :
    ∃ p : PartitionSpace n i,
      (∀ w ∈ leaves i, sphereMeasure n (piece p w) = sphereMeasure n univ / 2 ^ i) ∧
      ∃ z, ∀ w ∈ leaves i, f (c.toFun (piece p w)) = z :=
  gromov_borsuk_ulam_of_tree hk f c.toFun c.continuous_hausdorff i

/-- An open convex set `S` is a `(k, ε)`-pancake if it lies within distance `ε` of a convex set
of dimension at most `k` (i.e. whose cone spans a subspace of dimension at most `k + 1`). -/
def IsPancake {n : ℕ} (k : ℕ) (ε : ℝ) (S : Set (Sph n)) : Prop :=
  ∃ T : Set (Sph n), SphConvex T ∧
    Module.finrank ℝ (Submodule.span ℝ (Subtype.val '' T : Set (E n))) ≤ k + 1 ∧
    ∀ x ∈ S, ∃ y ∈ T, geoDist x y ≤ ε

/-! Theorem 4 is stated and proved for `n = k + 1` in `PancakeCodimOne.lean`
(`pancake_partition_codim_one`), since its proof uses auxiliary results on thin convex sets. -/

end Waist
