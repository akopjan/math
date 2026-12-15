module

public import FlatDurer.AllAxes.ConstructionDefs

public section

/-!
# AllAxes: towards `ax_protected`

Generic part, proved here: a squeeze along an axis almost normal to a cell keeps the cell a good
cell map (`prot_goodCellMap_squeeze`).  The Gram matrix changes by `-(1-s²) ⟪u,aᵢ⟫⟪u,aⱼ⟫`, the third column
gets shorter, and the orientation is multiplied by `det F = s > 0`.
-/

namespace FlatDurer
namespace AllAxes

theorem prot_colMap_ee0 (a b c : E3) : colMap a b c (ee 0) = a := by
  simp [colMap, ee]

theorem prot_colMap_ee1 (a b c : E3) : colMap a b c (ee 1) = b := by
  simp [colMap, ee]

theorem prot_colMap_ee2 (a b c : E3) : colMap a b c (ee 2) = c := by
  simp [colMap, ee]

theorem prot_inner_eq_coords (x y : E3) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  ring

theorem prot_squeeze_coord (u : E3) (s : ℝ) (x : E3) (i : Fin 3) :
    squeeze u s x i = x i - (1 - s) * inner ℝ u x * u i := by
  simp [squeeze]

theorem prot_inner_squeeze {u : E3} (hu : ‖u‖ = 1) (s : ℝ) (a b : E3) :
    inner ℝ (squeeze u s a) (squeeze u s b) =
      inner ℝ a b - (1 - s ^ 2) * inner ℝ u a * inner ℝ u b := by
  have huu : inner ℝ u u = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  simp only [squeeze, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, huu, real_inner_comm a u]
  ring

theorem prot_det3_coords (a b c : E3) :
    det3 a b c = (a 1 * b 2 - a 2 * b 1) * c 0 + (a 2 * b 0 - a 0 * b 2) * c 1 +
      (a 0 * b 1 - a 1 * b 0) * c 2 := by
  rw [det3, crossE, prot_inner_eq_coords]
  simp

theorem prot_det3_squeeze {u : E3} (hu : ‖u‖ = 1) (s : ℝ) (a b c : E3) :
    det3 (squeeze u s a) (squeeze u s b) (squeeze u s c) = s * det3 a b c := by
  have h1 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have := real_inner_self_eq_norm_sq u
    rw [hu, prot_inner_eq_coords] at this
    nlinarith
  have key : det3 (squeeze u s a) (squeeze u s b) (squeeze u s c) =
      (1 - (1 - s) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)) * det3 a b c := by
    simp only [prot_det3_coords, prot_squeeze_coord, prot_inner_eq_coords]
    ring
  rw [key, h1]
  ring

theorem prot_det3_self_cross (a b : E3) (g : ℝ) :
    det3 a b (g • crossE a b) = g * ‖crossE a b‖ ^ 2 := by
  rw [det3, real_inner_smul_right, real_inner_self_eq_norm_sq]

theorem prot_norm_squeeze_le {u : E3} (hu : ‖u‖ = 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (x : E3) :
    ‖squeeze u s x‖ ≤ ‖x‖ := by
  have h := prot_inner_squeeze hu s x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  have : (1 - s ^ 2) * inner ℝ u x * inner ℝ u x ≥ 0 := by
    have : 0 ≤ 1 - s ^ 2 := by nlinarith
    have := mul_nonneg this (mul_self_nonneg (inner ℝ u x))
    linarith
  have hsq : ‖squeeze u s x‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith
  by_contra h
  push Not at h
  nlinarith [norm_nonneg (squeeze u s x), norm_nonneg x]

/-- **Squeezing a nearly normal cell.**  If the footprint columns `a₁, a₂` are a similarity up to `ε₀`
and nearly orthogonal to the axis (`⟪u,aᵢ⟫² ≤ η σ²`), the squeezed placement is a good cell map with
tolerance `ε₀ + η`, for every `0 < s ≤ 1`. -/
theorem prot_goodCellMap_squeeze {u : E3} (hu : ‖u‖ = 1) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (a₁ a₂ : E3) {g σ ε₀ η τ : ℝ} (hσ : 0 < σ) (hg : 0 < g)
    (h11 : |inner ℝ a₁ a₁ - σ ^ 2| ≤ ε₀ * σ ^ 2) (h22 : |inner ℝ a₂ a₂ - σ ^ 2| ≤ ε₀ * σ ^ 2)
    (h12 : |inner ℝ a₁ a₂| ≤ ε₀ * σ ^ 2)
    (hu1 : inner ℝ u a₁ ^ 2 ≤ η * σ ^ 2) (hu2 : inner ℝ u a₂ ^ 2 ≤ η * σ ^ 2)
    (hcross : crossE a₁ a₂ ≠ 0) (hτ : g * ‖crossE a₁ a₂‖ ≤ τ * σ) :
    GoodCellMap ((squeezeLin u s).comp (colMap a₁ a₂ (g • crossE a₁ a₂))) (ε₀ + η) τ := by
  have hη : 0 ≤ η := by
    have := sq_nonneg (inner ℝ u a₁)
    have hσ2 : 0 < σ ^ 2 := by positivity
    by_contra h; push Not at h; nlinarith
  have hfac : 0 ≤ 1 - s ^ 2 ∧ 1 - s ^ 2 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  refine ⟨σ, hσ, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [LinearMap.comp_apply, prot_colMap_ee0, squeezeLin_apply]
    rw [prot_inner_squeeze hu]
    have : 0 ≤ (1 - s ^ 2) * inner ℝ u a₁ * inner ℝ u a₁ ∧
        (1 - s ^ 2) * inner ℝ u a₁ * inner ℝ u a₁ ≤ η * σ ^ 2 := by
      constructor
      · have := mul_nonneg hfac.1 (mul_self_nonneg (inner ℝ u a₁)); linarith
      · nlinarith [mul_self_nonneg (inner ℝ u a₁)]
    rw [abs_le] at h11 ⊢
    constructor <;> nlinarith
  · simp only [LinearMap.comp_apply, prot_colMap_ee1, squeezeLin_apply]
    rw [prot_inner_squeeze hu]
    have : 0 ≤ (1 - s ^ 2) * inner ℝ u a₂ * inner ℝ u a₂ ∧
        (1 - s ^ 2) * inner ℝ u a₂ * inner ℝ u a₂ ≤ η * σ ^ 2 := by
      constructor
      · have := mul_nonneg hfac.1 (mul_self_nonneg (inner ℝ u a₂)); linarith
      · nlinarith [mul_self_nonneg (inner ℝ u a₂)]
    rw [abs_le] at h22 ⊢
    constructor <;> nlinarith
  · simp only [LinearMap.comp_apply, prot_colMap_ee0, prot_colMap_ee1, squeezeLin_apply]
    rw [prot_inner_squeeze hu]
    have hprod : |inner ℝ u a₁ * inner ℝ u a₂| ≤ η * σ ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (inner ℝ u a₁ - inner ℝ u a₂),
        sq_nonneg (inner ℝ u a₁ + inner ℝ u a₂)]
    have hb : |(1 - s ^ 2) * inner ℝ u a₁ * inner ℝ u a₂| ≤ η * σ ^ 2 := by
      rw [mul_assoc, abs_mul, abs_of_nonneg hfac.1]
      calc (1 - s ^ 2) * |inner ℝ u a₁ * inner ℝ u a₂| ≤ 1 * |inner ℝ u a₁ * inner ℝ u a₂| :=
            mul_le_mul_of_nonneg_right hfac.2 (abs_nonneg _)
        _ ≤ η * σ ^ 2 := by rw [one_mul]; exact hprod
    calc |inner ℝ a₁ a₂ - (1 - s ^ 2) * inner ℝ u a₁ * inner ℝ u a₂|
        ≤ |inner ℝ a₁ a₂| + |(1 - s ^ 2) * inner ℝ u a₁ * inner ℝ u a₂| := abs_sub _ _
      _ ≤ ε₀ * σ ^ 2 + η * σ ^ 2 := add_le_add h12 hb
      _ = (ε₀ + η) * σ ^ 2 := by ring
  · simp only [LinearMap.comp_apply, prot_colMap_ee2, squeezeLin_apply]
    calc ‖squeeze u s (g • crossE a₁ a₂)‖ ≤ ‖g • crossE a₁ a₂‖ :=
          prot_norm_squeeze_le hu hs0.le hs1 _
      _ = g * ‖crossE a₁ a₂‖ := by rw [norm_smul, Real.norm_of_nonneg hg.le]
      _ ≤ τ * σ := hτ
  · simp only [LinearMap.comp_apply, prot_colMap_ee0, prot_colMap_ee1, prot_colMap_ee2, squeezeLin_apply]
    rw [prot_det3_squeeze hu, prot_det3_self_cross]
    have : 0 < ‖crossE a₁ a₂‖ := norm_pos_iff.2 hcross
    positivity

end AllAxes
end FlatDurer
