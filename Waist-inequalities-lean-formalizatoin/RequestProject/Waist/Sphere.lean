module

public import Mathlib

/-!
# The round sphere, its normalized-cone measure, tubular neighbourhoods

* `Waist.E n` is `ℝ^{n+1}` and `Waist.Sph n` is the unit sphere `𝕊ⁿ ⊆ ℝ^{n+1}`.
* `Waist.sphereMeasure n` is the Riemannian measure on `𝕊ⁿ`, defined (as in Section 4.1 of
  the paper) through the cone construction: `σ(H) = (n+1) · Leb(cone over H)`
  (Mathlib's `Measure.toSphere`).
* `Waist.geoDist` is the geodesic (angular) distance, `Waist.tube A ε` the closed
  `ε`-tubular neighbourhood `A + ε`, and `Waist.equator n k` the equatorial `(n-k)`-sphere.
-/

@[expose] public section

noncomputable section

namespace Waist

open MeasureTheory Metric Set Filter Topology

/-- The ambient Euclidean space `ℝ^{n+1}`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- The unit sphere `𝕊ⁿ ⊆ ℝ^{n+1}`. -/
abbrev Sph (n : ℕ) := Metric.sphere (0 : E n) 1

/-- The (unnormalized) Riemannian volume of `𝕊ⁿ`, obtained from Lebesgue measure on
`ℝ^{n+1}` by the cone construction. -/
def sphereMeasure (n : ℕ) : Measure (Sph n) := (volume : Measure (E n)).toSphere

/-- Geodesic distance on the sphere: the angle between the two unit vectors. -/
def geoDist {n : ℕ} (x y : Sph n) : ℝ := InnerProductGeometry.angle (x : E n) (y : E n)

/-- The closed `ε`-tubular neighbourhood `A + ε` of a subset of the sphere, for the geodesic
distance. -/
def tube {n : ℕ} (A : Set (Sph n)) (ε : ℝ) : Set (Sph n) :=
  {x | ∃ y ∈ A, geoDist x y ≤ ε}

/-- The equatorial `(n-k)`-sphere `𝕊^{n-k} ⊆ 𝕊ⁿ`: the unit vectors whose last `k` coordinates
vanish. -/
def equator (n k : ℕ) : Set (Sph n) :=
  {x | ∀ i : Fin (n + 1), n - k < (i : ℕ) → (x : E n) i = 0}

theorem norm_coe_sph {n : ℕ} (x : Sph n) : ‖(x : E n)‖ = 1 := by
  simp

theorem coe_sph_ne_zero {n : ℕ} (x : Sph n) : (x : E n) ≠ 0 := by
  intro h; have := norm_coe_sph x; rw [h, norm_zero] at this; exact zero_ne_one this

theorem geoDist_eq_arccos {n : ℕ} (x y : Sph n) :
    geoDist x y = Real.arccos (inner ℝ (x : E n) (y : E n)) := by
  simp [geoDist, InnerProductGeometry.angle]

theorem continuous_geoDist {n : ℕ} :
    Continuous fun p : Sph n × Sph n => geoDist p.1 p.2 := by
  simp only [geoDist_eq_arccos]
  fun_prop

theorem geoDist_comm {n : ℕ} (x y : Sph n) : geoDist x y = geoDist y x :=
  InnerProductGeometry.angle_comm _ _

theorem geoDist_neg_right {n : ℕ} (x y : Sph n) : geoDist x (-y) = Real.pi - geoDist x y := by
  simp only [geoDist]
  rw [show ((-y : Sph n) : E n) = -(y : E n) from rfl, InnerProductGeometry.angle_neg_right]

theorem tube_mono {n : ℕ} {A B : Set (Sph n)} (h : A ⊆ B) (ε : ℝ) : tube A ε ⊆ tube B ε :=
  fun _ ⟨y, hy, hd⟩ => ⟨y, h hy, hd⟩

theorem tube_empty {n : ℕ} (ε : ℝ) : tube (∅ : Set (Sph n)) ε = ∅ := by
  ext x; simp [tube]

/-- The tubular neighbourhood of a closed subset of the sphere is closed. -/
theorem isClosed_tube {n : ℕ} {A : Set (Sph n)} (hA : IsClosed A) (ε : ℝ) :
    IsClosed (tube A ε) := by
  have hAc : IsCompact A := hA.isCompact
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.1 hx
  have hu' : ∀ m, ∃ y ∈ A, geoDist (u m) y ≤ ε := hu
  choose y hyA hyd using hu'
  obtain ⟨a, haA, φ, hφ, hlim⟩ := hAc.tendsto_subseq hyA
  have h1 : Tendsto (u ∘ φ) atTop (𝓝 x) := hux.comp hφ.tendsto_atTop
  have h2 := h1.prodMk_nhds hlim
  have hc := (continuous_geoDist.tendsto (x, a)).comp h2
  have : geoDist x a ≤ ε := le_of_tendsto' hc fun m => hyd (φ m)
  exact ⟨a, haA, this⟩

instance {n : ℕ} : IsFiniteMeasure (sphereMeasure n) := by
  unfold sphereMeasure
  infer_instance

/-- If, for some `x`, both `x` and `-x` lie in `A`, then the `π/2`-neighbourhood of `A` is
the whole sphere. -/
theorem tube_pi_div_two_eq_univ {n : ℕ} {A : Set (Sph n)} {x : Sph n} (hx : x ∈ A)
    (hx' : -x ∈ A) {ε : ℝ} (hε : Real.pi / 2 ≤ ε) : tube A ε = univ := by
  refine eq_univ_of_forall fun y => ?_
  by_cases h : geoDist y x ≤ Real.pi / 2
  · exact ⟨x, hx, h.trans hε⟩
  · refine ⟨-x, hx', ?_⟩
    rw [geoDist_neg_right]
    push_neg at h
    linarith

end Waist
