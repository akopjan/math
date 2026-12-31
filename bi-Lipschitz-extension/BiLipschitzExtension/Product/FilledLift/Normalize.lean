module

public import BiLipschitzExtension.Collar.Fill.Radius
public import BiLipschitzExtension.Charts.Tiling
public import BiLipschitzExtension.Product.Lift
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section
noncomputable section
open Set
namespace BiLipschitzExtension
namespace Filled

variable {m k : ℕ}

/-- Coordinate concatenation from the product with its maximum distance. -/
def packLinear : ProdE m k ≃ₗ[ℝ] E (m+1+k) where
  toFun x := WithLp.toLp 2 (Fin.append x.1.ofLp x.2.ofLp)
  invFun x := (WithLp.toLp 2 (fun i => x (Fin.castAdd k i)),
    WithLp.toLp 2 (fun i => x (Fin.natAdd (m+1) i)))
  left_inv x := by
    apply Prod.ext
    · ext i
      exact Fin.append_left _ _ _
    · ext i
      exact Fin.append_right _ _ _
  right_inv x := by
    ext i
    change Fin.append (fun j => x (Fin.castAdd k j)) (fun j => x (Fin.natAdd (m+1) j)) i = _
    exact Fin.addCases_castAdd_natAdd x.ofLp i
  map_add' x y := by
    ext i
    induction i using Fin.addCases with
    | left i =>
        change Fin.append (x+y).1.ofLp (x+y).2.ofLp (Fin.castAdd k i) =
          Fin.append x.1.ofLp x.2.ofLp (Fin.castAdd k i) + Fin.append y.1.ofLp y.2.ofLp (Fin.castAdd k i)
        simp only [Fin.append_left]
        rfl
    | right i =>
        change Fin.append (x+y).1.ofLp (x+y).2.ofLp (Fin.natAdd (m+1) i) =
          Fin.append x.1.ofLp x.2.ofLp (Fin.natAdd (m+1) i) +
            Fin.append y.1.ofLp y.2.ofLp (Fin.natAdd (m+1) i)
        simp only [Fin.append_right]
        rfl
  map_smul' r x := by
    ext i
    induction i using Fin.addCases with
    | left i =>
        change Fin.append _ _ (Fin.castAdd k i) = r * Fin.append _ _ (Fin.castAdd k i)
        simp only [Fin.append_left]
        rfl
    | right i =>
        change Fin.append _ _ (Fin.natAdd (m+1) i) = r * Fin.append _ _ (Fin.natAdd (m+1) i)
        simp only [Fin.append_right]
        rfl

def pack : ProdE m k ≃L[ℝ] E (m+1+k) := packLinear.toContinuousLinearEquiv

theorem pack_left (x : ProdE m k) (i : Fin (m+1)) :
    pack x (Fin.castAdd k i) = x.1 i := Fin.append_left _ _ _

theorem pack_right (x : ProdE m k) (i : Fin k) :
    pack x (Fin.natAdd (m+1) i) = x.2 i := Fin.append_right _ _ _

theorem pack_rad (x : ProdE m k) : Filling.rad (pack x) =
    max (Filling.rad x.1) (Filling.rad x.2) := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left (Filling.rad_nonneg _))).mpr
    intro i
    induction i using Fin.addCases with
    | left i =>
        change ‖pack x (Fin.castAdd k i)‖ ≤ _
        rw [pack_left, Real.norm_eq_abs]
        exact (Filling.abs_coord_le_rad x.1 i).trans (le_max_left _ _)
    | right i =>
        change ‖pack x (Fin.natAdd (m+1) i)‖ ≤ _
        rw [pack_right, Real.norm_eq_abs]
        exact (Filling.abs_coord_le_rad x.2 i).trans (le_max_right _ _)
  · apply max_le
    · apply (pi_norm_le_iff_of_nonneg (Filling.rad_nonneg _)).mpr
      intro i
      simpa only [pack_left, Real.norm_eq_abs] using Filling.abs_coord_le_rad (pack x) (Fin.castAdd k i)
    · apply (pi_norm_le_iff_of_nonneg (Filling.rad_nonneg _)).mpr
      intro i
      simpa only [pack_right, Real.norm_eq_abs] using Filling.abs_coord_le_rad (pack x) (Fin.natAdd (m+1) i)

theorem pack_dist_sq (x y : ProdE m k) : dist (pack x) (pack y)^2 =
    dist x.1 y.1 ^ 2 + dist x.2 y.2 ^ 2 := by
  rw [dist_eq_norm, ← map_sub, dist_eq_norm, dist_eq_norm]
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add, pack_left, pack_right]
  rfl

theorem pack_dist (x y : ProdE m k) :
    dist x y ≤ dist (pack x) (pack y) ∧ dist (pack x) (pack y) ≤ 2*dist x y := by
  have hsq := pack_dist_sq x y
  have hx : dist x.1 y.1 ≤ dist x y := le_max_left _ _
  have hy : dist x.2 y.2 ≤ dist x y := le_max_right _ _
  have hl₁ : dist x.1 y.1 ≤ dist (pack x) (pack y) :=
    (sq_le_sq₀ dist_nonneg dist_nonneg).mp (by linarith only [hsq, sq_nonneg (dist x.2 y.2)])
  have hl₂ : dist x.2 y.2 ≤ dist (pack x) (pack y) :=
    (sq_le_sq₀ dist_nonneg dist_nonneg).mp (by linarith only [hsq, sq_nonneg (dist x.1 y.1)])
  refine ⟨max_le hl₁ hl₂, (sq_le_sq₀ dist_nonneg (by positivity)).mp ?_⟩
  have h₁ := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hx
  have h₂ := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hy
  nlinarith only [h₁, h₂, hsq, sq_nonneg (dist x y)]

/-- Normalize one tile, keeping its longitudinal coordinate fixed. -/
def normalize (j : ℤ) (l : Fin m → ℤ) (x : ProdE m k) : ProdE m k :=
  (normalizeDyadicTile j l x.1, x.2)

/-- The inverse of tile normalization. -/
def denormalize (j : ℤ) (l : Fin m → ℤ) (x : ProdE m k) : ProdE m k :=
  (denormalizeDyadicTile j l x.1, x.2)

theorem normalize_denormalize (j : ℤ) (l : Fin m → ℤ) (x : ProdE m k) :
    normalize j l (denormalize j l x) = x := by
  rcases x with ⟨u,z⟩
  simp [normalize, denormalize, normalize_denormalize_dyadicTile]

theorem denormalize_normalize (j : ℤ) (l : Fin m → ℤ) (x : ProdE m k) :
    denormalize j l (normalize j l x) = x := by
  rcases x with ⟨u,z⟩
  simp [normalize, denormalize, denormalize_normalize_dyadicTile]

theorem dist_normalize (j : ℤ) (l : Fin m → ℤ) (x y : ProdE m k) :
    dist (normalize j l x) (normalize j l y) =
      max ((2/dyadicScale j)*dist x.1 y.1) (dist x.2 y.2) := by
  rw [Prod.dist_eq]
  simp only [normalize, dist_normalizeDyadicTile]

theorem normalize_compare (j : ℤ) (l : Fin m → ℤ) (x y z : ProdE m k)
    (hl : dyadicScale j / 2 ≤ height x.1) (hu : height x.1 ≤ 3*dyadicScale j) :
    sd x y z ≤ dist (normalize j l y) (normalize j l z) ∧
      dist (normalize j l y) (normalize j l z) ≤ 6*sd x y z := by
  have ha := dyadicScale_pos j
  have hx : 0 < height x.1 := by linarith
  rw [dist_normalize, sd]
  constructor
  · apply max_le
    · apply le_trans _ (le_max_left _ _)
      have hc : 1 / height x.1 ≤ 2 / dyadicScale j := by
        rw [div_le_div_iff₀ hx ha]
        linarith
      rw [div_eq_inv_mul, ← one_div]
      exact mul_le_mul_of_nonneg_right hc dist_nonneg
    · exact le_max_right _ _
  · apply max_le
    · apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
      have hc : 2 / dyadicScale j ≤ 6 / height x.1 := by
        rw [div_le_div_iff₀ ha hx]
        linarith
      rw [div_mul_eq_mul_div₀]
      convert mul_le_mul_of_nonneg_right hc (dist_nonneg (x:=y.1) (y:=z.1)) using 1 <;> ring
    · exact (le_max_right _ _).trans (le_mul_of_one_le_left (le_max_of_le_right dist_nonneg) (by norm_num))

/-- A coordinate bound in the normalized tile bounds unnormalized height. -/
theorem height_of_normalize (j : ℤ) (l : Fin m → ℤ) {u : E (m+1)}
    (h : |normalizeDyadicTile j l u (Fin.last m)| ≤ 3/2) :
    dyadicScale j / 2 ≤ height u ∧ height u ≤ 3*dyadicScale j := by
  have ha := dyadicScale_pos j
  rw [normalizeDyadicTile_apply, dyadicTileLower, Fin.lastCases_last] at h
  change |2*(height u - dyadicScale j)/dyadicScale j - 1| ≤ 3/2 at h
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have h₃ : -(1/2) ≤ 2*(height u - dyadicScale j)/dyadicScale j := by linarith
  have h₄ : 2*(height u - dyadicScale j)/dyadicScale j ≤ 5/2 := by linarith
  constructor
  · linarith only [(le_div_iff₀ ha).mp h₃, ha]
  · linarith only [(div_le_iff₀ ha).mp h₄, ha]

end Filled
end BiLipschitzExtension
end
