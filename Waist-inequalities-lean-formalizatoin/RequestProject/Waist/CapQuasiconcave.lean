module

public import RequestProject.Waist.CapCyl
public import RequestProject.Waist.CapEuclid

/-!
# Quasi-concavity of cap volumes on polyhedral pieces (radii `0 ≤ r < π/2`)

Let `P ⊆ 𝕊ⁿ` (`n ≥ 2`) be a finite intersection of open hemispheres with convex cone, and let
`t ↦ z_t = cos t e₁ + sin t e₂` be an arc of `P`.  We show that `g(t) = σ(P ∩ cap(z_t, r))` is
first non-decreasing and then non-increasing along the arc, hence quasi-concave.

* **First variation** (`cap_first_variation`).  In cylindrical coordinates
  `u = √(1 - |w|²)(cos φ e₁ + sin φ e₂) + ι w` the cap is the window `|φ - t| ≤ α(w)`, so sliding
  the window gives `g(θ₂) + ∫_{θ₁}^{θ₂} Bk = g(θ₁) + ∫_{θ₁}^{θ₂} Fr`, where
  `Fr(t)`, `Bk(t)` are the volumes of the sets of `w` whose front/back boundary point of the cap lies
  in `P`.
* **Comparison with a Euclidean chart** (`frontA_le_chart` etc.).  In the gnomonic chart at the
  midpoint `m` of `[θ₀, θ₁]`, the front/back boundary points of the caps at `θ₀, θ₁` differ from the
  front/back points of a Euclidean ball of radius `tan r / cos δ` centred at `(±tan δ, 0)` by a
  nonnegative multiple of the arc point `z_{m ± δ/2}`.
* **Single crossing** (`single_crossing`) from the Euclidean lemma
  `CapEuclid.frontVol_le_backVol_of_le`.
-/

@[expose] public section

noncomputable section

namespace Waist

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal Pointwise

namespace CapQC

variable {q : ℕ}

/-- A cylindrical frame: an orthonormal pair `e₁, e₂` and an isometric embedding `ι` of `ℝ^q` into
the orthogonal complement. -/
structure CylFrame (e₁ e₂ : E (q + 1)) (ι : EuclideanSpace ℝ (Fin q) →ₗᵢ[ℝ] E (q + 1)) :
    Prop where
  ortho : Hemi.Ortho e₁ e₂
  i1 : ∀ w, ⟪ι w, e₁⟫ = 0
  i2 : ∀ w, ⟪ι w, e₂⟫ = 0

/-- Archimedes' formula in the frame. -/
def Archimedes (e₁ e₂ : E (q + 1)) (ι : EuclideanSpace ℝ (Fin q) →ₗᵢ[ℝ] E (q + 1)) : Prop :=
  ∀ T : Set (Sph (q + 1)), MeasurableSet T →
    sphereMeasure (q + 1) T =
      ∫⁻ w in ball (0 : EuclideanSpace ℝ (Fin q)) 1, ∫⁻ φ in Ioo (-Real.pi) Real.pi,
        (((↑) : Sph (q + 1) → E (q + 1)) '' T).indicator 1
          (√(1 - ‖w‖ ^ 2) • Hemi.ee e₁ e₂ φ + ι w)

variable {e₁ e₂ : E (q + 1)} {ι : EuclideanSpace ℝ (Fin q) →ₗᵢ[ℝ] E (q + 1)}

/-- The front boundary point of the cap of radius `r` around `z_t` above `w`. -/
def frontPt (e₁ e₂ : E (q + 1)) (ι : EuclideanSpace ℝ (Fin q) →ₗᵢ[ℝ] E (q + 1)) (r t : ℝ)
    (w : EuclideanSpace ℝ (Fin q)) : E (q + 1) :=
  Real.cos r • Hemi.ee e₁ e₂ t + √(Real.sin r ^ 2 - ‖w‖ ^ 2) • Hemi.ee e₁ e₂ (t + Real.pi / 2) +
    ι w

/-- The back boundary point of the cap of radius `r` around `z_t` above `w`. -/
def backPt (e₁ e₂ : E (q + 1)) (ι : EuclideanSpace ℝ (Fin q) →ₗᵢ[ℝ] E (q + 1)) (r t : ℝ)
    (w : EuclideanSpace ℝ (Fin q)) : E (q + 1) :=
  Real.cos r • Hemi.ee e₁ e₂ t - √(Real.sin r ^ 2 - ‖w‖ ^ 2) • Hemi.ee e₁ e₂ (t + Real.pi / 2) +
    ι w

/-- The `w` whose front boundary point lies in `K`. -/
def frontA (K : Set (E (q + 1))) (e₁ e₂ : E (q + 1))
    (ι : EuclideanSpace ℝ (Fin q) →ₗᵢ[ℝ] E (q + 1)) (r t : ℝ) : Set (EuclideanSpace ℝ (Fin q)) :=
  {w | ‖w‖ < Real.sin r ∧ frontPt e₁ e₂ ι r t w ∈ K}

/-- The `w` whose back boundary point lies in `K`. -/
def backA (K : Set (E (q + 1))) (e₁ e₂ : E (q + 1))
    (ι : EuclideanSpace ℝ (Fin q) →ₗᵢ[ℝ] E (q + 1)) (r t : ℝ) : Set (EuclideanSpace ℝ (Fin q)) :=
  {w | ‖w‖ < Real.sin r ∧ backPt e₁ e₂ ι r t w ∈ K}

/-- The gnomonic chart at `z_m`: `(c, p) ↦ z_m + c e_m + ι p`. -/
def chartK (K : Set (E (q + 1))) (e₁ e₂ : E (q + 1))
    (ι : EuclideanSpace ℝ (Fin q) →ₗᵢ[ℝ] E (q + 1)) (m : ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin q)) :=
  {v | Hemi.ee e₁ e₂ m + v.1 • Hemi.ee e₁ e₂ (m + Real.pi / 2) + ι v.2 ∈ K}

/-! ### Comparison with the Euclidean chart -/

theorem ee_add_split (e₁ e₂ : E (q + 1)) (m d : ℝ) :
    Hemi.ee e₁ e₂ (m + d) =
      Real.cos d • Hemi.ee e₁ e₂ m + Real.sin d • Hemi.ee e₁ e₂ (m + Real.pi / 2) := by
  rw [← Hemi.ee_frame e₁ e₂ m d]; rfl

theorem sqrt_chart {r d : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.pi / 2) (hd : 0 < Real.cos d)
    (w : EuclideanSpace ℝ (Fin q)) :
    Real.cos r * Real.cos d *
        √((Real.tan r / Real.cos d) ^ 2 - ‖(Real.cos r * Real.cos d)⁻¹ • w‖ ^ 2) =
      √(Real.sin r ^ 2 - ‖w‖ ^ 2) := by
  have hcr : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr⟩
  have hγ : 0 < Real.cos r * Real.cos d := mul_pos hcr hd
  have hX : Real.sin r ^ 2 - ‖w‖ ^ 2 = (Real.cos r * Real.cos d) ^ 2 *
      ((Real.tan r / Real.cos d) ^ 2 - ‖(Real.cos r * Real.cos d)⁻¹ • w‖ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hγ, Real.tan_eq_sin_div_cos]
    field_simp
  rw [hX, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hγ.le]

theorem front_identity {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.pi / 2)
    {d : ℝ} (hd : 0 < Real.cos d) (m : ℝ) (w : EuclideanSpace ℝ (Fin q)) :
    (Real.cos r * Real.cos d) • (Hemi.ee e₁ e₂ m +
        (Real.tan d + √((Real.tan r / Real.cos d) ^ 2 -
          ‖(Real.cos r * Real.cos d)⁻¹ • w‖ ^ 2)) • Hemi.ee e₁ e₂ (m + Real.pi / 2) +
        ι ((Real.cos r * Real.cos d)⁻¹ • w)) =
      frontPt e₁ e₂ ι r (m + d) w +
        (2 * √(Real.sin r ^ 2 - ‖w‖ ^ 2) * Real.sin (d / 2)) • Hemi.ee e₁ e₂ (m + d / 2) := by
  have hcr : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr⟩
  have hγ : 0 < Real.cos r * Real.cos d := mul_pos hcr hd
  have hs := sqrt_chart hr0 hr hd w
  set s := √(Real.sin r ^ 2 - ‖w‖ ^ 2)
  set S := √((Real.tan r / Real.cos d) ^ 2 - ‖(Real.cos r * Real.cos d)⁻¹ • w‖ ^ 2)
  have ht : Real.cos r * Real.cos d * Real.tan d = Real.cos r * Real.sin d := by
    rw [Real.tan_eq_sin_div_cos]; field_simp
  have hd2 : d = 2 * (d / 2) := by ring
  have hsin : Real.sin d = 2 * Real.sin (d / 2) * Real.cos (d / 2) := by
    conv_lhs => rw [hd2]
    exact Real.sin_two_mul _
  have hcos : Real.cos d = 1 - 2 * Real.sin (d / 2) ^ 2 := by
    conv_lhs => rw [hd2]
    exact Real.cos_two_mul' _ |>.trans (by rw [Real.cos_sq']; ring)
  rw [map_smul, frontPt, ee_add_split e₁ e₂ m d, ee_add_split e₁ e₂ m (d / 2),
    show m + d + Real.pi / 2 = m + (d + Real.pi / 2) by ring, ee_add_split e₁ e₂ m (d + Real.pi / 2),
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  simp only [smul_add, smul_smul, mul_add, ht, hs, mul_inv_cancel₀ hγ.ne', one_smul]
  rw [hsin, hcos]
  module

theorem back_identity {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.pi / 2)
    {d : ℝ} (hd : 0 < Real.cos d) (m : ℝ) (w : EuclideanSpace ℝ (Fin q)) :
    backPt e₁ e₂ ι r (m + d) w =
      (Real.cos r * Real.cos d) • (Hemi.ee e₁ e₂ m +
        (Real.tan d - √((Real.tan r / Real.cos d) ^ 2 -
          ‖(Real.cos r * Real.cos d)⁻¹ • w‖ ^ 2)) • Hemi.ee e₁ e₂ (m + Real.pi / 2) +
        ι ((Real.cos r * Real.cos d)⁻¹ • w)) +
        (2 * √(Real.sin r ^ 2 - ‖w‖ ^ 2) * Real.sin (d / 2)) • Hemi.ee e₁ e₂ (m + d / 2) := by
  have hcr : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr⟩
  have hγ : 0 < Real.cos r * Real.cos d := mul_pos hcr hd
  have hs := sqrt_chart hr0 hr hd w
  set s := √(Real.sin r ^ 2 - ‖w‖ ^ 2)
  set S := √((Real.tan r / Real.cos d) ^ 2 - ‖(Real.cos r * Real.cos d)⁻¹ • w‖ ^ 2)
  have ht : Real.cos r * Real.cos d * Real.tan d = Real.cos r * Real.sin d := by
    rw [Real.tan_eq_sin_div_cos]; field_simp
  have hd2 : d = 2 * (d / 2) := by ring
  have hsin : Real.sin d = 2 * Real.sin (d / 2) * Real.cos (d / 2) := by
    conv_lhs => rw [hd2]
    exact Real.sin_two_mul _
  have hcos : Real.cos d = 1 - 2 * Real.sin (d / 2) ^ 2 := by
    conv_lhs => rw [hd2]
    exact Real.cos_two_mul' _ |>.trans (by rw [Real.cos_sq']; ring)
  rw [map_smul, backPt, ee_add_split e₁ e₂ m d, ee_add_split e₁ e₂ m (d / 2),
    show m + d + Real.pi / 2 = m + (d + Real.pi / 2) by ring, ee_add_split e₁ e₂ m (d + Real.pi / 2),
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  simp only [smul_add, smul_sub, smul_smul, sub_smul, ht, hs, mul_inv_cancel₀ hγ.ne', one_smul]
  rw [hsin, hcos]
  module

theorem mem_cone_poly {n : ℕ} {A : Finset (E n)} {P : Set (Sph n)}
    (hPA : P = {u : Sph n | ∀ a ∈ A, 0 < ⟪a, (u : E n)⟫}) (v : E n) :
    v ∈ cone P ↔ v ≠ 0 ∧ ∀ a ∈ A, 0 < ⟪a, v⟫ := by
  constructor
  · rintro ⟨t, ht, u, hu, rfl⟩
    rw [hPA] at hu
    refine ⟨smul_ne_zero ht.ne' (coe_sph_ne_zero u), fun a ha => ?_⟩
    rw [real_inner_smul_right]
    exact mul_pos ht (hu a ha)
  · rintro ⟨hv, hA⟩
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    let u : Sph n := ⟨‖v‖⁻¹ • v, by simp [norm_smul, hn.ne']⟩
    refine ⟨‖v‖, hn, u, ?_, ?_⟩
    · rw [hPA]
      intro a ha
      show 0 < ⟪a, ‖v‖⁻¹ • v⟫
      rw [real_inner_smul_right]
      exact mul_pos (inv_pos.2 hn) (hA a ha)
    · show v = ‖v‖ • ‖v‖⁻¹ • v
      rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

theorem inner_iota_ee (hF : CylFrame e₁ e₂ ι) (w : EuclideanSpace ℝ (Fin q)) (t : ℝ) :
    ⟪ι w, Hemi.ee e₁ e₂ t⟫ = 0 := by
  rw [Hemi.inner_ee, hF.i1, hF.i2]; ring



section Comparison

variable {P : Set (Sph (q + 1))} {r θ₀ θ₁ : ℝ}

theorem volume_smul_euc (c : ℝ) (hc : 0 < c) (S : Set (EuclideanSpace ℝ (Fin q))) :
    volume (c • S) = ENNReal.ofReal (c ^ q) * volume S := by
  rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_of_pos (pow_pos hc q)]

theorem frontA_le_chart (hPc : Convex ℝ (cone P))
    (harc : ∀ t ∈ Icc θ₀ θ₁, Hemi.ee e₁ e₂ t ∈ cone P) (h01 : θ₀ ≤ θ₁)
    (h01' : θ₁ - θ₀ < Real.pi) (hr0 : 0 ≤ r) (hr : r < Real.pi / 2) :
    volume (frontA (cone P) e₁ e₂ ι r θ₁) ≤
      ENNReal.ofReal ((Real.cos r * Real.cos ((θ₁ - θ₀) / 2)) ^ q) *
        volume (CapEuclid.frontSec (chartK (cone P) e₁ e₂ ι ((θ₀ + θ₁) / 2))
          (Real.tan r / Real.cos ((θ₁ - θ₀) / 2)) (Real.tan ((θ₁ - θ₀) / 2))) := by
  have hKc : ∀ v ∈ cone P, ∀ t : ℝ, 0 < t → t • v ∈ cone P := fun v hv t ht => cone_smul_mem hv ht
  set m := (θ₀ + θ₁) / 2 with hm
  set δ := (θ₁ - θ₀) / 2 with hδ
  have hcr : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr⟩
  have hcd : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hγ : 0 < Real.cos r * Real.cos δ := mul_pos hcr hcd
  have hsd : 0 ≤ Real.sin (δ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hθ₁ : θ₁ = m + δ := by rw [hm, hδ]; ring
  rw [← volume_smul_euc _ hγ]
  refine measure_mono fun w ⟨hw, hwK⟩ => ⟨(Real.cos r * Real.cos δ)⁻¹ • w, ⟨?_, ?_⟩,
    smul_inv_smul₀ hγ.ne' w⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hγ, inv_mul_lt_iff₀ hγ,
      Real.tan_eq_sin_div_cos]
    calc ‖w‖ < Real.sin r := hw
      _ = Real.cos r * Real.cos δ * (Real.sin r / Real.cos r / Real.cos δ) := by field_simp
  · show Hemi.ee e₁ e₂ m + _ • Hemi.ee e₁ e₂ (m + Real.pi / 2) + ι _ ∈ cone P
    have h := front_identity (e₁ := e₁) (e₂ := e₂) (ι := ι) hr0 hr hcd m w
    rw [← hθ₁] at h
    have hmem : (Real.cos r * Real.cos δ) • (Hemi.ee e₁ e₂ m +
        (Real.tan δ + √((Real.tan r / Real.cos δ) ^ 2 -
          ‖(Real.cos r * Real.cos δ)⁻¹ • w‖ ^ 2)) • Hemi.ee e₁ e₂ (m + Real.pi / 2) +
        ι ((Real.cos r * Real.cos δ)⁻¹ • w)) ∈ cone P := by
      rw [h]
      exact Hemi.add_nonneg_smul_mem hPc hKc hwK (harc _ ⟨by linarith, by linarith⟩)
        (by positivity)
    have := hKc _ hmem _ (inv_pos.2 hγ)
    rwa [smul_smul, inv_mul_cancel₀ hγ.ne', one_smul] at this

theorem chart_le_backA (hPc : Convex ℝ (cone P))
    (harc : ∀ t ∈ Icc θ₀ θ₁, Hemi.ee e₁ e₂ t ∈ cone P) (h01 : θ₀ ≤ θ₁)
    (h01' : θ₁ - θ₀ < Real.pi) (hr0 : 0 ≤ r) (hr : r < Real.pi / 2) :
    ENNReal.ofReal ((Real.cos r * Real.cos ((θ₁ - θ₀) / 2)) ^ q) *
        volume (CapEuclid.backSec (chartK (cone P) e₁ e₂ ι ((θ₀ + θ₁) / 2))
          (Real.tan r / Real.cos ((θ₁ - θ₀) / 2)) (Real.tan ((θ₁ - θ₀) / 2))) ≤
      volume (backA (cone P) e₁ e₂ ι r θ₁) := by
  have hKc : ∀ v ∈ cone P, ∀ t : ℝ, 0 < t → t • v ∈ cone P := fun v hv t ht => cone_smul_mem hv ht
  set m := (θ₀ + θ₁) / 2 with hm
  set δ := (θ₁ - θ₀) / 2 with hδ
  have hcr : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr⟩
  have hcd : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hγ : 0 < Real.cos r * Real.cos δ := mul_pos hcr hcd
  have hsd : 0 ≤ Real.sin (δ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hθ₁ : θ₁ = m + δ := by rw [hm, hδ]; ring
  have hθ₀ : θ₀ = m + -δ := by rw [hm, hδ]; ring
  have hcd' : 0 < Real.cos (-δ) := by rwa [Real.cos_neg]
  rw [← volume_smul_euc _ hγ]
  refine measure_mono ?_
  rintro _ ⟨p, ⟨hp, hpK⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · show ‖(Real.cos r * Real.cos δ) • p‖ < Real.sin r
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
    calc Real.cos r * Real.cos δ * ‖p‖ < Real.cos r * Real.cos δ * (Real.tan r / Real.cos δ) :=
          mul_lt_mul_of_pos_left hp hγ
      _ = Real.sin r := by rw [Real.tan_eq_sin_div_cos]; field_simp
  · have h := back_identity (e₁ := e₁) (e₂ := e₂) (ι := ι) hr0 hr hcd m
      ((Real.cos r * Real.cos δ) • p)
    rw [← hθ₁, inv_smul_smul₀ hγ.ne'] at h
    show backPt e₁ e₂ ι r θ₁ _ ∈ cone P
    rw [h]
    exact Hemi.add_nonneg_smul_mem hPc hKc (hKc _ hpK _ hγ) (harc _ ⟨by linarith, by linarith⟩)
      (by positivity)

theorem chart_le_frontA (hPc : Convex ℝ (cone P))
    (harc : ∀ t ∈ Icc θ₀ θ₁, Hemi.ee e₁ e₂ t ∈ cone P) (h01 : θ₀ ≤ θ₁)
    (h01' : θ₁ - θ₀ < Real.pi) (hr0 : 0 ≤ r) (hr : r < Real.pi / 2) :
    ENNReal.ofReal ((Real.cos r * Real.cos ((θ₁ - θ₀) / 2)) ^ q) *
        volume (CapEuclid.frontSec (chartK (cone P) e₁ e₂ ι ((θ₀ + θ₁) / 2))
          (Real.tan r / Real.cos ((θ₁ - θ₀) / 2)) (-Real.tan ((θ₁ - θ₀) / 2))) ≤
      volume (frontA (cone P) e₁ e₂ ι r θ₀) := by
  have hKc : ∀ v ∈ cone P, ∀ t : ℝ, 0 < t → t • v ∈ cone P := fun v hv t ht => cone_smul_mem hv ht
  set m := (θ₀ + θ₁) / 2 with hm
  set δ := (θ₁ - θ₀) / 2 with hδ
  have hcr : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr⟩
  have hcd : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hγ : 0 < Real.cos r * Real.cos δ := mul_pos hcr hcd
  have hsd : 0 ≤ Real.sin (δ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hθ₁ : θ₁ = m + δ := by rw [hm, hδ]; ring
  have hθ₀ : θ₀ = m + -δ := by rw [hm, hδ]; ring
  have hcd' : 0 < Real.cos (-δ) := by rwa [Real.cos_neg]
  rw [← volume_smul_euc _ hγ]
  refine measure_mono ?_
  rintro _ ⟨p, ⟨hp, hpK⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · show ‖(Real.cos r * Real.cos δ) • p‖ < Real.sin r
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
    calc Real.cos r * Real.cos δ * ‖p‖ < Real.cos r * Real.cos δ * (Real.tan r / Real.cos δ) :=
          mul_lt_mul_of_pos_left hp hγ
      _ = Real.sin r := by rw [Real.tan_eq_sin_div_cos]; field_simp
  · have h := front_identity (e₁ := e₁) (e₂ := e₂) (ι := ι) hr0 hr hcd' m
      ((Real.cos r * Real.cos δ) • p)
    simp only [Real.cos_neg, Real.tan_neg, neg_div, Real.sin_neg] at h
    rw [← hθ₀, inv_smul_smul₀ hγ.ne'] at h
    show frontPt e₁ e₂ ι r θ₀ _ ∈ cone P
    rw [eq_sub_of_add_eq h.symm, mul_neg, neg_smul, sub_neg_eq_add]
    exact Hemi.add_nonneg_smul_mem hPc hKc (hKc _ hpK _ hγ) (harc _ ⟨by linarith, by linarith⟩)
      (by positivity)

theorem backA_le_chart (hPc : Convex ℝ (cone P))
    (harc : ∀ t ∈ Icc θ₀ θ₁, Hemi.ee e₁ e₂ t ∈ cone P) (h01 : θ₀ ≤ θ₁)
    (h01' : θ₁ - θ₀ < Real.pi) (hr0 : 0 ≤ r) (hr : r < Real.pi / 2) :
    volume (backA (cone P) e₁ e₂ ι r θ₀) ≤
      ENNReal.ofReal ((Real.cos r * Real.cos ((θ₁ - θ₀) / 2)) ^ q) *
        volume (CapEuclid.backSec (chartK (cone P) e₁ e₂ ι ((θ₀ + θ₁) / 2))
          (Real.tan r / Real.cos ((θ₁ - θ₀) / 2)) (-Real.tan ((θ₁ - θ₀) / 2))) := by
  have hKc : ∀ v ∈ cone P, ∀ t : ℝ, 0 < t → t • v ∈ cone P := fun v hv t ht => cone_smul_mem hv ht
  set m := (θ₀ + θ₁) / 2 with hm
  set δ := (θ₁ - θ₀) / 2 with hδ
  have hcr : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr⟩
  have hcd : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hγ : 0 < Real.cos r * Real.cos δ := mul_pos hcr hcd
  have hsd : 0 ≤ Real.sin (δ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hθ₁ : θ₁ = m + δ := by rw [hm, hδ]; ring
  have hθ₀ : θ₀ = m + -δ := by rw [hm, hδ]; ring
  have hcd' : 0 < Real.cos (-δ) := by rwa [Real.cos_neg]
  rw [← volume_smul_euc _ hγ]
  refine measure_mono fun w ⟨hw, hwK⟩ => ⟨(Real.cos r * Real.cos δ)⁻¹ • w, ⟨?_, ?_⟩,
    smul_inv_smul₀ hγ.ne' w⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hγ, inv_mul_lt_iff₀ hγ,
      Real.tan_eq_sin_div_cos]
    calc ‖w‖ < Real.sin r := hw
      _ = Real.cos r * Real.cos δ * (Real.sin r / Real.cos r / Real.cos δ) := by field_simp
  · show Hemi.ee e₁ e₂ m + _ • Hemi.ee e₁ e₂ (m + Real.pi / 2) + ι _ ∈ cone P
    have h := back_identity (e₁ := e₁) (e₂ := e₂) (ι := ι) hr0 hr hcd' m w
    simp only [Real.cos_neg, Real.tan_neg, neg_div, Real.sin_neg] at h
    rw [← hθ₀] at h
    have hmem := Hemi.add_nonneg_smul_mem hPc hKc hwK (harc (m + -(δ / 2)) ⟨by linarith, by linarith⟩)
      (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg (Real.sin r ^ 2 - ‖w‖ ^ 2))) hsd)
    rw [h, add_assoc, ← add_smul, mul_neg, neg_add_cancel, zero_smul, add_zero] at hmem
    have := hKc _ hmem _ (inv_pos.2 hγ)
    rwa [smul_smul, inv_mul_cancel₀ hγ.ne', one_smul] at this

/-- For a polyhedral piece the chart is an open polyhedron. -/
theorem chartK_eq_polyK (hF : CylFrame e₁ e₂ ι) {A : Finset (E (q + 1))}
    (hPA : P = {u : Sph (q + 1) | ∀ a ∈ A, 0 < ⟪a, (u : E (q + 1))⟫}) (m : ℝ) :
    chartK (cone P) e₁ e₂ ι m =
      CapEuclid.polyK A (fun a => ⟪a, Hemi.ee e₁ e₂ (m + Real.pi / 2)⟫)
        (fun a => (innerSL ℝ a).comp ι.toContinuousLinearMap) (fun a => ⟪a, Hemi.ee e₁ e₂ m⟫) := by
  ext ⟨c, p⟩
  simp only [chartK, CapEuclid.polyK, mem_setOf_eq, mem_cone_poly hPA]
  have hne : Hemi.ee e₁ e₂ m + c • Hemi.ee e₁ e₂ (m + Real.pi / 2) + ι p ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v => ⟪v, Hemi.ee e₁ e₂ m⟫) h0
    simp only [inner_add_left, real_inner_smul_left, Hemi.inner_ee_ee hF.ortho,
      inner_iota_ee hF, inner_zero_left, sub_self, Real.cos_zero,
      show m + Real.pi / 2 - m = Real.pi / 2 by ring, Real.cos_pi_div_two] at h1
    norm_num at h1
  simp only [hne, ne_eq, not_false_eq_true, true_and, inner_add_right, real_inner_smul_right,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, innerSL_apply_apply]
  refine forall₂_congr fun a _ => ?_
  constructor <;> intro h <;> linarith

theorem chartK_center_mem
    (harc : ∀ t ∈ Icc θ₀ θ₁, Hemi.ee e₁ e₂ t ∈ cone P) (h01 : θ₀ ≤ θ₁)
    (h01' : θ₁ - θ₀ < Real.pi) :
    ∀ c ∈ Icc (-Real.tan ((θ₁ - θ₀) / 2)) (Real.tan ((θ₁ - θ₀) / 2)),
      (c, (0 : EuclideanSpace ℝ (Fin q))) ∈ chartK (cone P) e₁ e₂ ι ((θ₀ + θ₁) / 2) := by
  intro c hc
  have hδ0 : 0 ≤ (θ₁ - θ₀) / 2 := by linarith
  have hδ1 : (θ₁ - θ₀) / 2 < Real.pi / 2 := by linarith
  set β := Real.arctan c
  have hβ1 : β ≤ (θ₁ - θ₀) / 2 := by
    have := Real.arctan_mono hc.2
    rwa [Real.arctan_tan (by linarith) hδ1] at this
  have hβ0 : -((θ₁ - θ₀) / 2) ≤ β := by
    have := Real.arctan_mono hc.1
    rwa [← Real.tan_neg, Real.arctan_tan (by linarith) (by linarith)] at this
  have hcb : 0 < Real.cos β := Real.cos_arctan_pos c
  have hmem := cone_smul_mem (harc ((θ₀ + θ₁) / 2 + β) ⟨by linarith, by linarith⟩)
    (inv_pos.2 hcb)
  show Hemi.ee e₁ e₂ ((θ₀ + θ₁) / 2) + c • Hemi.ee e₁ e₂ ((θ₀ + θ₁) / 2 + Real.pi / 2) +
    ι 0 ∈ cone P
  convert hmem using 1
  rw [ee_add_split e₁ e₂ ((θ₀ + θ₁) / 2) β, map_zero, add_zero, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hcb.ne',
    one_smul, inv_mul_eq_div, ← Real.tan_eq_sin_div_cos, Real.tan_arctan]

/-- **Single crossing** of front and back volumes along the arc. -/
theorem single_crossing (hq : 0 < q) (hF : CylFrame e₁ e₂ ι) {A : Finset (E (q + 1))}
    (hPA : P = {u : Sph (q + 1) | ∀ a ∈ A, 0 < ⟪a, (u : E (q + 1))⟫}) (hPc : Convex ℝ (cone P))
    (harc : ∀ t ∈ Icc θ₀ θ₁, Hemi.ee e₁ e₂ t ∈ cone P) (h01 : θ₀ ≤ θ₁)
    (h01' : θ₁ - θ₀ < Real.pi) (hr0 : 0 ≤ r) (hr : r < Real.pi / 2)
    (h : volume (frontA (cone P) e₁ e₂ ι r θ₀) ≤ volume (backA (cone P) e₁ e₂ ι r θ₀)) :
    volume (frontA (cone P) e₁ e₂ ι r θ₁) ≤ volume (backA (cone P) e₁ e₂ ι r θ₁) := by
  have hδ0 : 0 ≤ (θ₁ - θ₀) / 2 := by linarith
  have hδ1 : (θ₁ - θ₀) / 2 < Real.pi / 2 := by linarith
  have hcr : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr⟩
  have hcd : 0 < Real.cos ((θ₁ - θ₀) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδ1⟩
  have hτ : 0 ≤ Real.tan ((θ₁ - θ₀) / 2) := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hδ0 hδ1.le
  have hγ : 0 < (Real.cos r * Real.cos ((θ₁ - θ₀) / 2)) ^ q := pow_pos (mul_pos hcr hcd) q
  have hγ0 : ENNReal.ofReal ((Real.cos r * Real.cos ((θ₁ - θ₀) / 2)) ^ q) ≠ 0 :=
    ENNReal.ofReal_pos.2 hγ |>.ne'
  have hγt : ENNReal.ofReal ((Real.cos r * Real.cos ((θ₁ - θ₀) / 2)) ^ q) ≠ ∞ :=
    ENNReal.ofReal_ne_top
  have h1 := chart_le_frontA (ι := ι) hPc harc h01 h01' hr0 hr
  have h2 := backA_le_chart (ι := ι) hPc harc h01 h01' hr0 hr
  have h3 := frontA_le_chart (ι := ι) hPc harc h01 h01' hr0 hr
  have h4 := chart_le_backA (ι := ι) hPc harc h01 h01' hr0 hr
  have hcen := chartK_center_mem (ι := ι) harc h01 h01'
  rw [chartK_eq_polyK hF hPA] at h1 h2 h3 h4 hcen
  have hE := CapEuclid.frontVol_le_backVol_of_le hq hτ hcen
    ((ENNReal.mul_le_mul_iff_right hγ0 hγt).1 (h1.trans (h.trans h2)))
  exact h3.trans ((mul_le_mul_right hE _).trans h4)

end Comparison

/-! ### First variation -/

/-- The point with cylindrical coordinates `(φ, w)`. -/
def cylPt (e₁ e₂ : E (q + 1)) (ι : EuclideanSpace ℝ (Fin q) →ₗᵢ[ℝ] E (q + 1)) (φ : ℝ)
    (w : EuclideanSpace ℝ (Fin q)) : E (q + 1) :=
  √(1 - ‖w‖ ^ 2) • Hemi.ee e₁ e₂ φ + ι w

theorem inner_cylPt_ee (hF : CylFrame e₁ e₂ ι) (φ θ : ℝ) (w : EuclideanSpace ℝ (Fin q)) :
    ⟪cylPt e₁ e₂ ι φ w, Hemi.ee e₁ e₂ θ⟫ = √(1 - ‖w‖ ^ 2) * Real.cos (φ - θ) := by
  rw [cylPt, inner_add_left, real_inner_smul_left, Hemi.inner_ee_ee hF.ortho, inner_iota_ee hF,
    add_zero]

theorem norm_cylPt (hF : CylFrame e₁ e₂ ι) (φ : ℝ) {w : EuclideanSpace ℝ (Fin q)}
    (hw : ‖w‖ ≤ 1) : ‖cylPt e₁ e₂ ι φ w‖ = 1 := by
  have h0 : ⟪Hemi.ee e₁ e₂ φ, ι w⟫ = 0 := by rw [real_inner_comm]; exact inner_iota_ee hF w φ
  have h1 : ‖cylPt e₁ e₂ ι φ w‖ ^ 2 = 1 := by
    rw [cylPt, norm_add_sq_real, real_inner_smul_left, h0, norm_smul, Hemi.norm_ee hF.ortho,
      LinearIsometry.norm_map, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have : (0 : ℝ) ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    rw [mul_one, Real.sq_sqrt this]; ring
  have := norm_nonneg (cylPt e₁ e₂ ι φ w)
  nlinarith

theorem mem_image_iff_mem_cone {n : ℕ} (P : Set (Sph n)) {v : E n} (hv : ‖v‖ = 1) :
    v ∈ ((↑) : Sph n → E n) '' P ↔ v ∈ cone P := by
  constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨1, one_pos, u, hu, by simp⟩
  · rintro ⟨t, ht, u, hu, rfl⟩
    have : t = 1 := by
      rw [norm_smul, norm_coe_sph, mul_one, Real.norm_eq_abs, abs_of_pos ht] at hv; exact hv
    subst this
    exact ⟨u, hu, by simp⟩

theorem angle_le_iff {n : ℕ} {u c : E n} (hu : ‖u‖ = 1) (hc : ‖c‖ = 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hrπ : r ≤ Real.pi) : InnerProductGeometry.angle u c ≤ r ↔ Real.cos r ≤ ⟪u, c⟫ := by
  rw [InnerProductGeometry.angle, hu, hc, mul_one, div_one]
  have h1 : ⟪u, c⟫ ≤ 1 := by
    have := real_inner_le_norm u c; rw [hu, hc] at this; linarith
  have h2 : -1 ≤ ⟪u, c⟫ := by
    have := neg_le_of_abs_le (abs_real_inner_le_norm u c); rw [hu, hc] at this; linarith
  constructor
  · intro h
    have := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) hrπ h
    rwa [Real.cos_arccos h2 h1] at this
  · intro h
    have := Real.arccos_le_arccos h
    rwa [Real.arccos_cos hr0 hrπ] at this

theorem mem_cap_iff (hF : CylFrame e₁ e₂ ι) {P : Set (Sph (q + 1))} {c : Sph (q + 1)} {θ : ℝ}
    (hc : (c : E (q + 1)) = Hemi.ee e₁ e₂ θ) {r : ℝ} (hr0 : 0 ≤ r) (hrπ : r ≤ Real.pi) (φ : ℝ)
    {w : EuclideanSpace ℝ (Fin q)} (hw : ‖w‖ ≤ 1) :
    cylPt e₁ e₂ ι φ w ∈ ((↑) : Sph (q + 1) → E (q + 1)) '' (P ∩ tube {c} r) ↔
      cylPt e₁ e₂ ι φ w ∈ cone P ∧ Real.cos r ≤ √(1 - ‖w‖ ^ 2) * Real.cos (φ - θ) := by
  have hn := norm_cylPt hF φ hw
  rw [← mem_image_iff_mem_cone P hn, ← inner_cylPt_ee hF φ θ w, ← hc]
  constructor
  · rintro ⟨u, ⟨huP, hut⟩, hu⟩
    refine ⟨⟨u, huP, hu⟩, ?_⟩
    simp only [tube, mem_singleton_iff, exists_eq_left, mem_setOf_eq, geoDist] at hut
    rw [← hu]
    exact (angle_le_iff (norm_coe_sph u) (norm_coe_sph c) hr0 hrπ).1 hut
  · rintro ⟨⟨u, huP, hu⟩, hcos⟩
    refine ⟨u, ⟨huP, ?_⟩, hu⟩
    simp only [tube, mem_singleton_iff, exists_eq_left, mem_setOf_eq, geoDist]
    rw [angle_le_iff (norm_coe_sph u) (norm_coe_sph c) hr0 hrπ, hu]
    exact hcos


/-- Half-width of the cap window above `w`. -/
def capAngle (r : ℝ) (w : EuclideanSpace ℝ (Fin q)) : ℝ :=
  Real.arccos (Real.cos r / √(1 - ‖w‖ ^ 2))

theorem cap_aux {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.pi / 2) {w : EuclideanSpace ℝ (Fin q)}
    (hw : ‖w‖ < Real.sin r) :
    0 < Real.cos r ∧ Real.cos r < √(1 - ‖w‖ ^ 2) ∧
      Real.cos (capAngle r w) = Real.cos r / √(1 - ‖w‖ ^ 2) ∧
      0 ≤ capAngle r w ∧ capAngle r w < Real.pi / 2 := by
  have hcr : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr⟩
  have hsr : 0 ≤ Real.sin r := Real.sin_nonneg_of_nonneg_of_le_pi hr0 (by linarith [Real.pi_pos])
  have hlt : Real.cos r < √(1 - ‖w‖ ^ 2) := by
    rw [Real.lt_sqrt hcr.le]
    have := Real.sin_sq_add_cos_sq r
    nlinarith [norm_nonneg w]
  have hρ : 0 < √(1 - ‖w‖ ^ 2) := hcr.trans hlt
  have hk0 : 0 < Real.cos r / √(1 - ‖w‖ ^ 2) := div_pos hcr hρ
  have hk1 : Real.cos r / √(1 - ‖w‖ ^ 2) ≤ 1 := (div_le_one hρ).2 hlt.le
  refine ⟨hcr, hlt, Real.cos_arccos (by linarith) hk1, Real.arccos_nonneg _,
    Real.arccos_lt_pi_div_two.2 hk0⟩

theorem cap_window_iff {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.pi / 2)
    {w : EuclideanSpace ℝ (Fin q)} (hw : ‖w‖ < Real.sin r) {x : ℝ}
    (hx : |x| < 3 * Real.pi / 2) :
    Real.cos r ≤ √(1 - ‖w‖ ^ 2) * Real.cos x ↔ |x| ≤ capAngle r w := by
  obtain ⟨hcr, hlt, hcos, hα0, hα1⟩ := cap_aux hr0 hr hw
  have hρ : 0 < √(1 - ‖w‖ ^ 2) := hcr.trans hlt
  have h1 : Real.cos r ≤ √(1 - ‖w‖ ^ 2) * Real.cos x ↔ Real.cos (capAngle r w) ≤ Real.cos |x| := by
    rw [hcos, Real.cos_abs, div_le_iff₀ hρ, mul_comm]
  rw [h1]
  rcases le_or_gt |x| Real.pi with hxπ | hxπ
  · constructor
    · intro h
      by_contra hc
      exact absurd h (not_le.2 (Real.cos_lt_cos_of_nonneg_of_le_pi hα0 hxπ (not_le.1 hc)))
    · intro h
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith [Real.pi_pos]) h
  · have hneg : Real.cos |x| < 0 := by
      have : Real.cos (|x| - Real.pi) = -Real.cos |x| := Real.cos_sub_pi _
      have hp : 0 < Real.cos (|x| - Real.pi) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
      linarith
    have hpos : 0 < Real.cos (capAngle r w) := by rw [hcos]; exact div_pos hcr hρ
    constructor
    · intro h; linarith
    · intro h; linarith [Real.pi_pos]

theorem cap_degenerate {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.pi / 2)
    {w : EuclideanSpace ℝ (Fin q)} (hw : Real.sin r ≤ ‖w‖) {x : ℝ}
    (hx : |x| < 2 * Real.pi) (h : Real.cos r ≤ √(1 - ‖w‖ ^ 2) * Real.cos x) : x = 0 := by
  have hcr : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr⟩
  have hsr : 0 ≤ Real.sin r := Real.sin_nonneg_of_nonneg_of_le_pi hr0 (by linarith [Real.pi_pos])
  have hρ : √(1 - ‖w‖ ^ 2) ≤ Real.cos r := by
    rw [Real.sqrt_le_left hcr.le]
    have := Real.sin_sq_add_cos_sq r
    nlinarith [norm_nonneg w]
  have hρ0 := Real.sqrt_nonneg (1 - ‖w‖ ^ 2)
  have hc1 := Real.cos_le_one x
  have hcx : Real.cos x = 1 := by
    rcases le_or_gt (Real.cos x) 0 with hc | hc
    · nlinarith
    · by_contra hne
      have hlt : Real.cos x < 1 := lt_of_le_of_ne hc1 hne
      nlinarith
  exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [neg_abs_le x]) (by linarith [le_abs_self x])).1 hcx

theorem cylPt_add_capAngle {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.pi / 2)
    {w : EuclideanSpace ℝ (Fin q)} (hw : ‖w‖ < Real.sin r) (θ : ℝ) :
    cylPt e₁ e₂ ι (θ + capAngle r w) w = frontPt e₁ e₂ ι r θ w ∧
      cylPt e₁ e₂ ι (θ - capAngle r w) w = backPt e₁ e₂ ι r θ w := by
  obtain ⟨hcr, hlt, hcos, hα0, hα1⟩ := cap_aux hr0 hr hw
  have hρ : 0 < √(1 - ‖w‖ ^ 2) := hcr.trans hlt
  have hc : √(1 - ‖w‖ ^ 2) * Real.cos (capAngle r w) = Real.cos r := by
    rw [hcos]; field_simp
  have hs : √(1 - ‖w‖ ^ 2) * Real.sin (capAngle r w) = √(Real.sin r ^ 2 - ‖w‖ ^ 2) := by
    rw [capAngle, Real.sin_arccos, ← Real.sqrt_sq hρ.le, ← Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hρ.le]
    congr 1
    have h1 : 0 < 1 - ‖w‖ ^ 2 := Real.sqrt_pos.1 hρ
    rw [div_pow, Real.sq_sqrt h1.le]
    have := Real.sin_sq_add_cos_sq r
    field_simp
    linarith
  constructor
  · rw [cylPt, frontPt, ee_add_split e₁ e₂ θ (capAngle r w), smul_add, smul_smul, smul_smul, hc, hs]
  · rw [cylPt, backPt, sub_eq_add_neg θ, ee_add_split e₁ e₂ θ (-capAngle r w), Real.cos_neg,
      Real.sin_neg, smul_add, smul_smul, smul_smul, hc, mul_neg, hs, neg_smul, ← sub_eq_add_neg]


theorem cap_fiber (hF : CylFrame e₁ e₂ ι) (hA : Archimedes e₁ e₂ ι)
    {P : Set (Sph (q + 1))} (hPm : MeasurableSet P) (hKm : MeasurableSet (cone P)) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < Real.pi / 2) {θ : ℝ} (hθ : |θ| < Real.pi / 2) {c : Sph (q + 1)}
    (hc : (c : E (q + 1)) = Hemi.ee e₁ e₂ θ) :
    sphereMeasure (q + 1) (P ∩ tube {c} r) =
      ∫⁻ w in ball (0 : EuclideanSpace ℝ (Fin q)) (Real.sin r),
        volume ({φ | cylPt e₁ e₂ ι φ w ∈ cone P} ∩ Ioo (θ - capAngle r w) (θ + capAngle r w)) := by
  have hT : MeasurableSet (P ∩ tube {c} r) :=
    hPm.inter (isClosed_tube isClosed_singleton r).measurableSet
  have hrπ : r ≤ Real.pi := by linarith [Real.pi_pos]
  have hθ1 := neg_abs_le θ
  have hθ2 := le_abs_self θ
  rw [hA _ hT]
  change ∫⁻ w in ball (0 : EuclideanSpace ℝ (Fin q)) 1, ∫⁻ φ in Ioo (-Real.pi) Real.pi,
    (((↑) : Sph (q + 1) → E (q + 1)) '' (P ∩ tube {c} r)).indicator 1 (cylPt e₁ e₂ ι φ w) = _
  have hS : ∀ w, MeasurableSet {φ | cylPt e₁ e₂ ι φ w ∈ cone P} := fun w =>
    hKm.preimage (by unfold cylPt Hemi.ee; fun_prop)
  rw [setLIntegral_congr_fun measurableSet_ball (g := (ball (0 : EuclideanSpace ℝ (Fin q))
      (Real.sin r)).indicator fun w =>
        volume ({φ | cylPt e₁ e₂ ι φ w ∈ cone P} ∩ Ioo (θ - capAngle r w) (θ + capAngle r w)))
    ?_, setLIntegral_indicator measurableSet_ball,
    inter_eq_left.2 (ball_subset_ball (Real.sin_le_one r))]
  intro w hw
  have hw1 : ‖w‖ ≤ 1 := by rw [mem_ball_zero_iff] at hw; exact hw.le
  by_cases hwr : ‖w‖ < Real.sin r
  · rw [indicator_of_mem (mem_ball_zero_iff.2 hwr)]
    obtain ⟨hcr, hlt, hcos, hα0, hα1⟩ := cap_aux hr0 hr hwr
    have hset : EqOn (fun φ => (((↑) : Sph (q + 1) → E (q + 1)) '' (P ∩ tube {c} r)).indicator
        (1 : E (q + 1) → ℝ≥0∞) (cylPt e₁ e₂ ι φ w)) (({φ | cylPt e₁ e₂ ι φ w ∈ cone P} ∩
          Icc (θ - capAngle r w) (θ + capAngle r w)).indicator (1 : ℝ → ℝ≥0∞))
          (Ioo (-Real.pi) Real.pi) := by
      intro φ hφ
      have hx : |φ - θ| < 3 * Real.pi / 2 := by
        rw [abs_lt]; constructor <;> linarith [hφ.1, hφ.2]
      have key : cylPt e₁ e₂ ι φ w ∈ ((↑) : Sph (q + 1) → E (q + 1)) '' (P ∩ tube {c} r) ↔
          φ ∈ {φ | cylPt e₁ e₂ ι φ w ∈ cone P} ∩ Icc (θ - capAngle r w) (θ + capAngle r w) := by
        rw [mem_cap_iff hF hc hr0 hrπ φ hw1, cap_window_iff hr0 hr hwr hx, abs_le]
        simp only [mem_inter_iff, mem_setOf_eq, mem_Icc]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
      by_cases hm : φ ∈ {φ | cylPt e₁ e₂ ι φ w ∈ cone P} ∩ Icc (θ - capAngle r w) (θ + capAngle r w)
      · simp only [indicator_of_mem hm, indicator_of_mem (key.2 hm), Pi.one_apply]
      · simp only [indicator_of_notMem hm, indicator_of_notMem (fun h => hm (key.1 h))]
    dsimp only
    rw [setLIntegral_congr_fun measurableSet_Ioo hset, lintegral_indicator_one
      ((hS w).inter measurableSet_Icc), Measure.restrict_apply ((hS w).inter measurableSet_Icc),
      inter_eq_left.2 (inter_subset_right.trans (Icc_subset_Ioo (by linarith) (by linarith)))]
    exact measure_congr (Filter.EventuallyEqSet.inter (ae_eq_refl _) Ioo_ae_eq_Icc.symm)
  · rw [indicator_of_notMem (fun h => hwr (mem_ball_zero_iff.1 h))]
    dsimp only
    refine le_antisymm (le_trans (setLIntegral_mono' measurableSet_Ioo
      (g := ({θ} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞)) fun φ hφ => ?_) ?_) zero_le
    · by_cases hm : cylPt e₁ e₂ ι φ w ∈ ((↑) : Sph (q + 1) → E (q + 1)) '' (P ∩ tube {c} r)
      · have h2 := ((mem_cap_iff hF hc hr0 hrπ φ hw1).1 hm).2
        have hx : |φ - θ| < 2 * Real.pi := by
          rw [abs_lt]; constructor <;> linarith [hφ.1, hφ.2]
        have := cap_degenerate hr0 hr (not_lt.1 hwr) hx h2
        rw [indicator_of_mem hm, indicator_of_mem (show φ ∈ ({θ} : Set ℝ) by
          rw [mem_singleton_iff]; linarith)]
        simp
      · rw [indicator_of_notMem hm]; exact zero_le
    · rw [lintegral_indicator_one (measurableSet_singleton θ)]
      exact (Measure.restrict_apply_le _ _).trans (by simp)


theorem measurable_capAngle (r : ℝ) : Measurable (capAngle (q := q) r) := by
  unfold capAngle; fun_prop

theorem volume_backA_eq {P : Set (Sph (q + 1))} (hKm : MeasurableSet (cone P)) (r t : ℝ) :
    volume (backA (cone P) e₁ e₂ ι r t) =
      ∫⁻ w in ball (0 : EuclideanSpace ℝ (Fin q)) (Real.sin r),
        (cone P).indicator 1 (backPt e₁ e₂ ι r t w) := by
  have hm : Measurable (backPt e₁ e₂ ι r t) := by unfold backPt Hemi.ee; fun_prop
  rw [show (fun w => (cone P).indicator (1 : E (q + 1) → ℝ≥0∞) (backPt e₁ e₂ ι r t w)) =
      (backPt e₁ e₂ ι r t ⁻¹' cone P).indicator 1 from rfl,
    lintegral_indicator_one (hm hKm), Measure.restrict_apply (hm hKm)]
  congr 1; ext w; simp [backA, and_comm]

theorem volume_frontA_eq {P : Set (Sph (q + 1))} (hKm : MeasurableSet (cone P)) (r t : ℝ) :
    volume (frontA (cone P) e₁ e₂ ι r t) =
      ∫⁻ w in ball (0 : EuclideanSpace ℝ (Fin q)) (Real.sin r),
        (cone P).indicator 1 (frontPt e₁ e₂ ι r t w) := by
  have hm : Measurable (frontPt e₁ e₂ ι r t) := by unfold frontPt Hemi.ee; fun_prop
  rw [show (fun w => (cone P).indicator (1 : E (q + 1) → ℝ≥0∞) (frontPt e₁ e₂ ι r t w)) =
      (frontPt e₁ e₂ ι r t ⁻¹' cone P).indicator 1 from rfl,
    lintegral_indicator_one (hm hKm), Measure.restrict_apply (hm hKm)]
  congr 1; ext w; simp [frontA, and_comm]

theorem cap_first_variation (hF : CylFrame e₁ e₂ ι) (hA : Archimedes e₁ e₂ ι)
    {P : Set (Sph (q + 1))} (hPm : MeasurableSet P) (hKm : MeasurableSet (cone P)) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < Real.pi / 2) {θ₁ θ₂ : ℝ} (h12 : θ₁ ≤ θ₂) (h1 : -(Real.pi / 2) < θ₁)
    (h2 : θ₂ < Real.pi / 2) {c₁ c₂ : Sph (q + 1)} (hc₁ : (c₁ : E (q + 1)) = Hemi.ee e₁ e₂ θ₁)
    (hc₂ : (c₂ : E (q + 1)) = Hemi.ee e₁ e₂ θ₂) :
    sphereMeasure (q + 1) (P ∩ tube {c₂} r) +
        ∫⁻ t in Icc θ₁ θ₂, volume (backA (cone P) e₁ e₂ ι r t) =
      sphereMeasure (q + 1) (P ∩ tube {c₁} r) +
        ∫⁻ t in Icc θ₁ θ₂, volume (frontA (cone P) e₁ e₂ ι r t) := by
  have hθ₁ : |θ₁| < Real.pi / 2 := abs_lt.2 ⟨h1, by linarith⟩
  have hθ₂ : |θ₂| < Real.pi / 2 := abs_lt.2 ⟨by linarith, h2⟩
  rw [cap_fiber hF hA hPm hKm hr0 hr hθ₂ hc₂, cap_fiber hF hA hPm hKm hr0 hr hθ₁ hc₁]
  have hcyl : Measurable fun x : EuclideanSpace ℝ (Fin q) × ℝ => cylPt e₁ e₂ ι x.2 x.1 := by
    unfold cylPt Hemi.ee; fun_prop
  have hα := measurable_capAngle (q := q) r
  -- the back and front integrals as iterated integrals over `(w, t)`
  have hswap : ∀ (pt : ℝ → EuclideanSpace ℝ (Fin q) → E (q + 1)) (sgn : ℝ),
      Measurable (fun x : ℝ × EuclideanSpace ℝ (Fin q) => pt x.1 x.2) →
      (∀ t, ∀ w, ‖w‖ < Real.sin r → pt t w = cylPt e₁ e₂ ι (t + sgn * capAngle r w) w) →
      ∫⁻ t in Icc θ₁ θ₂, ∫⁻ w in ball (0 : EuclideanSpace ℝ (Fin q)) (Real.sin r),
          (cone P).indicator 1 (pt t w) =
        ∫⁻ w in ball (0 : EuclideanSpace ℝ (Fin q)) (Real.sin r), ∫⁻ t in Icc θ₁ θ₂,
          {φ | cylPt e₁ e₂ ι φ w ∈ cone P}.indicator 1 (t + sgn * capAngle r w) := by
    intro pt sgn hpt hpteq
    rw [lintegral_lintegral_swap (f := fun t w => (cone P).indicator (1 : E (q + 1) → ℝ≥0∞) (pt t w))
      (by exact ((measurable_one.indicator hKm).comp hpt).aemeasurable)]
    refine setLIntegral_congr_fun measurableSet_ball fun w hw => ?_
    refine lintegral_congr fun t => ?_
    rw [hpteq t w (mem_ball_zero_iff.1 hw)]
    rfl
  have hback := hswap (backPt e₁ e₂ ι r) (-1) (by unfold backPt Hemi.ee; fun_prop)
    (fun t w hw => by rw [neg_one_mul, ← sub_eq_add_neg]; exact (cylPt_add_capAngle hr0 hr hw t).2.symm)
  have hfront := hswap (frontPt e₁ e₂ ι r) 1 (by unfold frontPt Hemi.ee; fun_prop)
    (fun t w hw => by rw [one_mul]; exact (cylPt_add_capAngle hr0 hr hw t).1.symm)
  simp only [volume_backA_eq hKm, volume_frontA_eq hKm]
  rw [hback, hfront]
  simp only [neg_one_mul, one_mul, ← sub_eq_add_neg]
  have hmeas : ∀ sgn : ℝ, AEMeasurable (fun w : EuclideanSpace ℝ (Fin q) => ∫⁻ t in Icc θ₁ θ₂,
      {φ | cylPt e₁ e₂ ι φ w ∈ cone P}.indicator (1 : ℝ → ℝ≥0∞) (t + sgn * capAngle r w))
      (volume.restrict (ball 0 (Real.sin r))) := by
    intro sgn
    refine Measurable.aemeasurable (Measurable.lintegral_prod_right' (f := fun x :
      EuclideanSpace ℝ (Fin q) × ℝ =>
        {φ | cylPt e₁ e₂ ι φ x.1 ∈ cone P}.indicator (1 : ℝ → ℝ≥0∞) (x.2 + sgn * capAngle r x.1)) ?_)
    have : Measurable fun x : EuclideanSpace ℝ (Fin q) × ℝ =>
        cylPt e₁ e₂ ι (x.2 + sgn * capAngle r x.1) x.1 := by
      unfold cylPt Hemi.ee; fun_prop
    exact (measurable_one.indicator hKm).comp this
  have hm1 := hmeas (-1)
  have hm2 := hmeas 1
  simp only [neg_one_mul, one_mul, ← sub_eq_add_neg] at hm1 hm2
  rw [← lintegral_add_right' _ hm1, ← lintegral_add_right' _ hm2]
  refine setLIntegral_congr_fun measurableSet_ball fun w hw => ?_
  exact CapEuclid.window_identity_1d (hKm.preimage (by unfold cylPt Hemi.ee; fun_prop))
    (Real.arccos_nonneg _) h12


theorem volume_backA_lt_top (K : Set (E (q + 1))) (r t : ℝ) :
    volume (backA K e₁ e₂ ι r t) < ∞ :=
  (measure_mono fun _ hw => mem_ball_zero_iff.2 hw.1).trans_lt measure_ball_lt_top

theorem lintegral_backA_ne_top (K : Set (E (q + 1))) (r a b : ℝ) :
    ∫⁻ t in Icc a b, volume (backA K e₁ e₂ ι r t) ≠ ∞ := by
  refine (lt_of_le_of_lt (lintegral_mono fun t => (measure_mono fun w hw =>
    mem_ball_zero_iff.2 (hw.1.trans_le (Real.sin_le_one r)) :
      volume (backA K e₁ e₂ ι r t) ≤ volume (ball (0 : EuclideanSpace ℝ (Fin q)) 1))) ?_).ne
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact ENNReal.mul_lt_top measure_ball_lt_top (by simp)

/-! ### Assembly -/

theorem min_le_of_window {g Fr Bk : ℝ → ℝ≥0∞} {a b θ : ℝ} (haθ : a ≤ θ) (hθb : θ ≤ b)
    (hwin : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      g t + ∫⁻ u in Icc s t, Bk u = g s + ∫⁻ u in Icc s t, Fr u)
    (hfin : ∀ s t, ∫⁻ u in Icc s t, Bk u ≠ ∞)
    (hsc : ∀ s t, a ≤ s → s ≤ t → t ≤ b → Fr s ≤ Bk s → Fr t ≤ Bk t) :
    min (g a) (g b) ≤ g θ := by
  by_cases hθ : Fr θ ≤ Bk θ
  · have hle : ∫⁻ u in Icc θ b, Fr u ≤ ∫⁻ u in Icc θ b, Bk u :=
      lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).2
        (Filter.Eventually.of_forall fun u hu => hsc θ u haθ hu.1 hu.2 hθ))
    have h := hwin θ b haθ hθb le_rfl
    refine min_le_of_right_le (ENNReal.le_of_add_le_add_right (hfin θ b) ?_)
    rw [h]; gcongr
  · have hle : ∫⁻ u in Icc a θ, Bk u ≤ ∫⁻ u in Icc a θ, Fr u :=
      lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).2
        (Filter.Eventually.of_forall fun u hu => by
          by_contra hu'
          exact hθ (hsc u θ hu.1 hu.2 hθb (not_le.1 hu').le)))
    have h := hwin a θ le_rfl haθ hθb
    refine min_le_of_left_le (ENNReal.le_of_add_le_add_right (hfin a θ) ?_)
    rw [h]; gcongr

/-- **Quasi-concavity of cap volumes on polyhedral pieces** for radii `0 ≤ r < π/2`, `n ≥ 2`. -/
theorem sphereMeasure_inter_cap_quasiconcave_poly {n : ℕ} (hn : 2 ≤ n) {A : Finset (E n)}
    {P : Set (Sph n)} (hPA : P = {u : Sph n | ∀ a ∈ A, 0 < ⟪a, (u : E n)⟫}) (hPc : Convex ℝ (cone P))
    {x y z : Sph n} (hx : x ∈ P) (hy : y ∈ P)
    (hz : ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ (z : E n) = s • (x : E n) + t • (y : E n))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.pi / 2) :
    min (sphereMeasure n (P ∩ tube {x} r)) (sphereMeasure n (P ∩ tube {y} r)) ≤
      sphereMeasure n (P ∩ tube {z} r) := by
  have hPm : MeasurableSet P := by
    have : P = ⋂ a ∈ A, {u : Sph n | 0 < ⟪a, (u : E n)⟫} := by
      rw [hPA]; ext; simp
    rw [this]
    exact (isOpen_biInter_finset fun a _ =>
      isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)).measurableSet
  have hKm : MeasurableSet (cone P) := by
    have : cone P = {v : E n | v ≠ 0} ∩ ⋂ a ∈ A, {v : E n | 0 < ⟪a, v⟫} := by
      ext v; rw [mem_cone_poly hPA]; simp
    rw [this]
    exact (isOpen_ne.inter (isOpen_biInter_finset fun a _ =>
      isOpen_lt continuous_const (continuous_const.inner continuous_id))).measurableSet
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨s, t, hs, ht, hzeq⟩ := hz
    have hzx : z = x := by
      have h1 : ‖(z : E n)‖ = 1 := norm_coe_sph z
      rw [hzeq, ← add_smul, norm_smul, norm_coe_sph, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (add_nonneg hs ht)] at h1
      exact Subtype.ext (by rw [hzeq, ← add_smul, h1, one_smul])
    rw [hzx, min_self]
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
  have hq : 0 < q := by omega
  obtain ⟨e₁, e₂, L, θ, hor, hLpi, hcurve, hθ0, hθL, hx0, hyL, hzθ⟩ :=
    exists_arc_frame hPc hx hy hxy hz
  set f₁ := Hemi.ee e₁ e₂ (L / 2) with hf₁
  set f₂ := Hemi.ee e₁ e₂ (L / 2 + Real.pi / 2) with hf₂
  have hor' : Hemi.Ortho f₁ f₂ := Hemi.ortho_frame hor (L / 2)
  have hee : ∀ s, Hemi.ee f₁ f₂ s = Hemi.ee e₁ e₂ (L / 2 + s) := Hemi.ee_frame e₁ e₂ (L / 2)
  obtain ⟨ι, hι1, hι2, hArch⟩ := Cyl.exists_cyl_frame hq hor'
  have hF : CylFrame f₁ f₂ ι := ⟨hor', hι1, hι2⟩
  have hL0 : 0 ≤ L := hθ0.trans hθL
  let pt : ℝ → Sph (q + 1) := fun s => ⟨Hemi.ee f₁ f₂ s, by simp [Hemi.norm_ee hor']⟩
  have hpt : ∀ s, ((pt s : Sph (q + 1)) : E (q + 1)) = Hemi.ee f₁ f₂ s := fun s => rfl
  have hxa : pt (-(L / 2)) = x := Subtype.ext (by rw [hpt, hee, ← hx0]; ring_nf)
  have hyb : pt (L / 2) = y := Subtype.ext (by rw [hpt, hee, ← hyL]; ring_nf)
  have hzθ' : pt (θ - L / 2) = z := Subtype.ext (by rw [hpt, hee, ← hzθ]; ring_nf)
  have harc : ∀ t ∈ Icc (-(L / 2)) (L / 2), Hemi.ee f₁ f₂ t ∈ cone P := by
    intro t ht
    rw [hee]
    exact hcurve _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [← hxa, ← hyb, ← hzθ']
  refine min_le_of_window (g := fun s => sphereMeasure (q + 1) (P ∩ tube {pt s} r))
    (Fr := fun t => volume (frontA (cone P) f₁ f₂ ι r t))
    (Bk := fun t => volume (backA (cone P) f₁ f₂ ι r t))
    (by linarith) (by linarith) ?_ ?_ ?_
  · intro s t hs hst ht
    exact cap_first_variation hF hArch hPm hKm hr0 hr hst (by linarith) (by linarith) (hpt s) (hpt t)
  · intro s t
    exact lintegral_backA_ne_top _ _ _ _
  · intro s t hs hst ht h
    exact single_crossing hq hF hPA hPc (fun u hu => harc u ⟨hs.trans hu.1, hu.2.trans ht⟩) hst
      (by linarith) hr0 hr h

end CapQC

end Waist
