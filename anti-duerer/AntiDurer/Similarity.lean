module

public import FlatDurer.AllAxes.Robust
public import AntiDurer.Embedding

public section

/-!
# Similarities preserve the good-template hypotheses

The rotations used by `Embedding.lean` are orientation-preserving Euclidean
rotations.  Their compositions with positive uniform scalings preserve
`GoodCellMap`, with unchanged relative tolerances.
-/

namespace AntiDurer

open FlatDurer FlatDurer.AllAxes
open AntiDurerEmbedding

/-- A nonzero scalar triple product of the images of the coordinate basis makes
the linear map injective. -/
theorem linearMap_injective_of_det3_ne (L : E3 →ₗ[ℝ] E3)
    (hD : det3 (L (ee 0)) (L (ee 1)) (L (ee 2)) ≠ 0) : Function.Injective L := by
  let a : E3 := L (ee 0)
  let b : E3 := L (ee 1)
  let c : E3 := L (ee 2)
  have hb (x : E3) : x = x 0 • ee 0 + x 1 • ee 1 + x 2 • ee 2 := by
    ext i
    fin_cases i <;> simp [ee]
  have hcol (x : E3) : L x = x 0 • a + x 1 • b + x 2 • c := by
    calc
      L x = L (x 0 • ee 0 + x 1 • ee 1 + x 2 • ee 2) := congrArg L (hb x)
      _ = x 0 • a + x 1 • b + x 2 • c := by simp [a, b, c]
  have hker (x : E3) (hx : L x = 0) : x = 0 := by
    have he : x 0 • a + x 1 • b + x 2 • c = 0 := (hcol x).symm.trans hx
    have h0 : x 0 * det3 a b c = 0 := by
      calc
        x 0 * det3 a b c = det3 (x 0 • a + x 1 • b + x 2 • c) b c := by
          simp [det3, inner_three, crossE]
          ring
        _ = 0 := by rw [he]; simp [det3, inner_three, crossE]
    have h1 : x 1 * det3 a b c = 0 := by
      calc
        x 1 * det3 a b c = det3 a (x 0 • a + x 1 • b + x 2 • c) c := by
          simp [det3, inner_three, crossE]
          ring
        _ = 0 := by rw [he]; simp [det3, inner_three, crossE]
    have h2 : x 2 * det3 a b c = 0 := by
      calc
        x 2 * det3 a b c = det3 a b (x 0 • a + x 1 • b + x 2 • c) := by
          simp [det3, inner_three, crossE]
          ring
        _ = 0 := by rw [he]; simp [det3]
    have z0 : x 0 = 0 := (mul_eq_zero.mp h0).resolve_right hD
    have z1 : x 1 = 0 := (mul_eq_zero.mp h1).resolve_right hD
    have z2 : x 2 = 0 := (mul_eq_zero.mp h2).resolve_right hD
    ext i
    fin_cases i <;> simp [z0, z1, z2]
  intro x y hxy
  apply sub_eq_zero.mp
  apply hker
  rw [map_sub, hxy, sub_self]

theorem goodCellMap_injective {L : E3 →ₗ[ℝ] E3} {ε τ : ℝ}
    (hL : GoodCellMap L ε τ) : Function.Injective L := by
  obtain ⟨_, _, _, _, _, _, hd⟩ := hL
  exact linearMap_injective_of_det3_ne L hd.ne'

theorem det3_rotate (a : ℝ) (x y z : E3) :
    det3 (rotate a x) (rotate a y) (rotate a z) = det3 x y z := by
  calc
    _ = (rotCos a ^ 2 + rotSin a ^ 2) * det3 x y z := by
      simp only [det3, inner_three, crossE, rotate, PiLp.toLp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    _ = det3 x y z := by rw [rotCos_sq_add_rotSin_sq, one_mul]

theorem det3_scale (r : ℝ) (x y z : E3) :
    det3 (r • x) (r • y) (r • z) = r ^ 3 * det3 x y z := by
  simp only [det3, inner_three, crossE, PiLp.smul_apply, smul_eq_mul,
    PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Positive similarities preserve all relative hypotheses of a good cell map. -/
theorem goodCellMap_scale_rotate (L : E3 →ₗ[ℝ] E3) (a : ℝ) {r ε τ : ℝ}
    (hr : 0 < r) (hL : GoodCellMap L ε τ) :
    GoodCellMap ((r • rotateLinear a).comp L) ε τ := by
  obtain ⟨σ, hσ, h11, h22, h12, hn, hd⟩ := hL
  let M : E3 →ₗ[ℝ] E3 := (r • rotateLinear a).comp L
  have hM (x : E3) : M x = r • rotate a (L x) := rfl
  have hgram (x y : E3) : inner ℝ (M x) (M y) = r ^ 2 * inner ℝ (L x) (L y) := by
    rw [hM, hM, real_inner_smul_left, real_inner_smul_right, rotate_inner]
    ring
  change GoodCellMap M ε τ
  refine ⟨r * σ, mul_pos hr hσ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgram]
    have he : r ^ 2 * inner ℝ (L (ee 0)) (L (ee 0)) - (r * σ) ^ 2 =
        r ^ 2 * (inner ℝ (L (ee 0)) (L (ee 0)) - σ ^ 2) := by ring
    rw [he, abs_mul, abs_of_nonneg (sq_nonneg r)]
    calc
      _ ≤ r ^ 2 * (ε * σ ^ 2) := mul_le_mul_of_nonneg_left h11 (sq_nonneg r)
      _ = ε * (r * σ) ^ 2 := by ring
  · rw [hgram]
    have he : r ^ 2 * inner ℝ (L (ee 1)) (L (ee 1)) - (r * σ) ^ 2 =
        r ^ 2 * (inner ℝ (L (ee 1)) (L (ee 1)) - σ ^ 2) := by ring
    rw [he, abs_mul, abs_of_nonneg (sq_nonneg r)]
    calc
      _ ≤ r ^ 2 * (ε * σ ^ 2) := mul_le_mul_of_nonneg_left h22 (sq_nonneg r)
      _ = ε * (r * σ) ^ 2 := by ring
  · rw [hgram, abs_mul, abs_of_nonneg (sq_nonneg r)]
    calc
      _ ≤ r ^ 2 * (ε * σ ^ 2) := mul_le_mul_of_nonneg_left h12 (sq_nonneg r)
      _ = ε * (r * σ) ^ 2 := by ring
  · rw [hM, norm_smul, Real.norm_of_nonneg hr.le, rotate_norm]
    calc
      _ ≤ r * (τ * σ) := mul_le_mul_of_nonneg_left hn hr.le
      _ = τ * (r * σ) := by ring
  · rw [hM, hM, hM, det3_scale, det3_rotate]
    exact mul_pos (pow_pos hr 3) hd

/-- The coordinate squeeze in the placement construction is the vertical squeeze
used by Barish's cell theorem. -/
theorem embedding_squeeze_eq (t : ℝ) (x : E3) :
    AntiDurerEmbedding.squeeze t x = FlatDurer.squeeze e₃ t x := by
  ext i
  fin_cases i <;> simp [AntiDurerEmbedding.squeeze, FlatDurer.squeeze, e₃,
    EuclideanSpace.inner_single_left] <;> ring

theorem embedding_squeezeLinear_eq (t : ℝ) :
    squeezeLinear t = squeezeLin e₃ t := by
  ext x i
  exact congrArg (fun v : E3 => v i) (embedding_squeeze_eq t x)

/-- A placed affine template is still an affine template, with the stated linear map. -/
theorem placed_cellPt (a t : ℝ) (o : E3) (L : E3 →ₗ[ℝ] E3) (j : ℕ) :
    placed a t (cellPt o L j) =
      cellPt (placed a t o)
        ((t • rotateLinear a).comp ((squeezeLin e₃ t).comp L)) j := by
  have he : ∀ x : E3, AntiDurerEmbedding.squeeze t x = squeezeLin e₃ t x :=
    embedding_squeeze_eq t
  unfold placed cellPt
  rw [he, he, map_add, ← rotateLinear_apply, map_add]
  simp only [smul_add, LinearMap.comp_apply, LinearMap.smul_apply,
    rotateLinear_apply]
  abel

end AntiDurer
