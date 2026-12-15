module

public import AntiDurer.Defs
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

public section

open FlatDurer

namespace AntiDurer

theorem eq_of_dist_eq_three_of_linearIndependent
    {a b c x y : E2} (hLI : LinearIndependent ℝ ![b - a, c - a])
    (ha : dist x a = dist y a) (hb : dist x b = dist y b)
    (hc : dist x c = dist y c) : x = y := by
  have hba : inner ℝ (b - a) (y - x) = 0 :=
    EuclideanGeometry.inner_vsub_vsub_of_dist_eq_of_dist_eq ha hb
  have hca : inner ℝ (c - a) (y - x) = 0 :=
    EuclideanGeometry.inner_vsub_vsub_of_dist_eq_of_dist_eq ha hc
  let B : Module.Basis (Fin 2) ℝ E2 :=
    basisOfLinearIndependentOfCardEqFinrank hLI (by simp)
  have hyx : y - x = 0 := by
    apply InnerProductSpace.ext_inner_left_basis B
    intro i
    fin_cases i
    · simpa [B] using hba
    · simpa [B] using hca
  exact (sub_eq_zero.mp hyx).symm

theorem linearIndependent_of_inner_eq
    {V W ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Finite ι]
    {v : ι → V} {w : ι → W} (hLI : LinearIndependent ℝ v)
    (hGram : ∀ i j, inner ℝ (v i) (v j) = inner ℝ (w i) (w j)) :
    LinearIndependent ℝ w := by
  have heq : Matrix.gram ℝ v = Matrix.gram ℝ w := Matrix.ext hGram
  apply Matrix.linearIndependent_of_posDef_gram
  rw [← heq]
  exact Matrix.posDef_gram_of_linearIndependent hLI

theorem inner_sub_eq_of_dist_eq
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {x y a : V} {x' y' a' : W}
    (hxa : dist x a = dist x' a') (hya : dist y a = dist y' a')
    (hxy : dist x y = dist x' y') :
    inner ℝ (x - a) (y - a) = inner ℝ (x' - a') (y' - a') := by
  simp only [dist_eq_norm] at hxa hya hxy
  simp only [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    sub_sub_sub_cancel_right, hxa, hya, hxy]

end AntiDurer
