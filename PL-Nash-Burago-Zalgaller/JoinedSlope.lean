module

public import SimplifiedAffineJoin

@[expose] public section

noncomputable section
open scoped RealInnerProductSpace
namespace PL

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- A version of the slope transfer (22) which does not require choosing
a matrix basis. The normalizing map H may be arbitrarily ill-conditioned.
The estimate depends only on the normalized bounds. -/
theorem joinedSlope_normalized
    (L : G →ₗᵢ[ℝ] E) (V : G →ₗᵢ[ℝ] F)
    (A J : E →ₗᵢ[ℝ] F)
    (T : E →ₗ[ℝ] E) (H Hi Dinv : G →ₗ[ℝ] G)
    (hHi : ∀ x, Hi (H x) = x)
    (hH : ∀ x, H (Hi x) = x)
    (C γ t : ℝ) (hC : 0 ≤ C) (hγ : 0 ≤ γ) (ht : 0 ≤ t)
    (hT : ∀ x, ‖T x‖ ≤ t*‖x‖)
    (hHL : ∀ x, ‖T (L x)‖ = ‖H x‖)
    (hA : ∀ x, ‖A x-J x‖ ≤ C*‖T x‖)
    (hV : ∀ x, ‖V x-J (L x)‖ ≤ γ*‖H x‖)
    (hcross : ∀ x y, |inner ℝ (J (L x)) (A y)-inner ℝ (L x) y|
        ≤ C*‖H x‖*‖T y‖)
    (hD : ∀ x, ‖H (Dinv (H.adjoint x))‖ ≤ C*‖x‖) :
    let K : G →ₗ[ℝ] F := V.toLinearMap - A.toLinearMap ∘ₗ L.toLinearMap
    let Astar := (LinearMap.id - K ∘ₗ Dinv ∘ₗ K.adjoint) ∘ₗ A.toLinearMap
    ∀ x, ‖Astar x-J x‖ ≤ (C*t+(C+γ)*C*(γ+C*t))*‖x‖ := by
  intro K Astar x
  have hK (v : G) : ‖K v‖ ≤ (C+γ)*‖H v‖ := by
    change ‖V v-A (L v)‖ ≤ _
    calc
      _ = ‖(V v-J (L v))-(A (L v)-J (L v))‖ := by congr 1; abel
      _ ≤ ‖V v-J (L v)‖+‖A (L v)-J (L v)‖ := norm_sub_le _ _
      _ ≤ γ*‖H v‖+C*‖T (L v)‖ := add_le_add (hV v) (hA (L v))
      _ = _ := by rw [hHL]; ring
  have hpair (v : G) : |inner ℝ (K v) (A x)| ≤ (γ+C*t)*‖H v‖*‖x‖ := by
    have heq : inner ℝ (K v) (A x) =
        inner ℝ (V v-J (L v)) (A x) +
          (inner ℝ (J (L v)) (A x)-inner ℝ (L v) x) := by
      change inner ℝ (V v-A (L v)) (A x) = _
      rw [inner_sub_left,inner_sub_left,A.inner_map_map]
      ring
    rw [heq]
    calc
      _ ≤ |inner ℝ (V v-J (L v)) (A x)|+
          |inner ℝ (J (L v)) (A x)-inner ℝ (L v) x| := abs_add_le _ _
      _ ≤ γ*‖H v‖*‖x‖+ C*‖H v‖*‖T x‖ := by
        apply add_le_add _ (hcross v x)
        exact (abs_real_inner_le_norm _ _).trans (by
          rw [A.norm_map]; exact mul_le_mul_of_nonneg_right (hV v) (norm_nonneg _))
      _ ≤ γ*‖H v‖*‖x‖+C*‖H v‖*(t*‖x‖) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hT x) (show 0 ≤ C*‖H v‖ by positivity))
      _ = _ := by ring
  let z := Hi.adjoint (K.adjoint (A x))
  have hzpair (v : G) : inner ℝ v z = inner ℝ (K (Hi v)) (A x) := by
    rw [show z = Hi.adjoint (K.adjoint (A x)) from rfl,
      LinearMap.adjoint_inner_right,LinearMap.adjoint_inner_right]
  have hz : ‖z‖ ≤ (γ+C*t)*‖x‖ := by
    have h := hpair (Hi z)
    rw [hH,← hzpair,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at h
    by_cases h0 : ‖z‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith [show ‖z‖*((γ+C*t)*‖x‖) = (γ+C*t)*‖z‖*‖x‖ by ring]
  have hzH : H.adjoint z = K.adjoint (A x) := by
    apply ext_inner_left ℝ
    intro v
    rw [LinearMap.adjoint_inner_right,hzpair,hHi,LinearMap.adjoint_inner_right]
  have hcorr : ‖K (Dinv (K.adjoint (A x)))‖ ≤ (C+γ)*C*(γ+C*t)*‖x‖ := by
    rw [← hzH]
    calc
      _ ≤ (C+γ)*‖H (Dinv (H.adjoint z))‖ := hK _
      _ ≤ (C+γ)*(C*‖z‖) := mul_le_mul_of_nonneg_left (hD z) (by positivity)
      _ ≤ (C+γ)*(C*((γ+C*t)*‖x‖)) := by
        gcongr
      _ = _ := by ring
  change ‖A x-K (Dinv (K.adjoint (A x)))-J x‖ ≤ _
  calc
    _ = ‖(A x-J x)-K (Dinv (K.adjoint (A x)))‖ := by congr 1; abel
    _ ≤ ‖A x-J x‖+‖K (Dinv (K.adjoint (A x)))‖ := norm_sub_le _ _
    _ ≤ C*(t*‖x‖)+(C+γ)*C*(γ+C*t)*‖x‖ :=
      add_le_add ((hA x).trans (mul_le_mul_of_nonneg_left (hT x) hC)) hcorr
    _ = _ := by ring

/-- The flat-lemma estimates in their usual normalized operator form
imply the pointwise hypotheses used above. In particular the second term
of (6) is used only in a Cauchy--Schwarz inequality. -/
theorem joinedSlope_from_eq6
    (L : G →ₗᵢ[ℝ] E) (V : G →ₗᵢ[ℝ] F) (A J : E →ₗᵢ[ℝ] F)
    (T Ti : E →ₗ[ℝ] E) (H Hi Dinv : G →ₗ[ℝ] G)
    (hTself : T.adjoint = T) (hHself : H.adjoint = H)
    (hTi : ∀ x, Ti (T x) = x) (hTinv : ∀ x, T (Ti x) = x)
    (hHi : ∀ x, Hi (H x) = x) (hHinv : ∀ x, H (Hi x) = x)
    (C γ t : ℝ) (hC : 0 ≤ C) (hγ : 0 ≤ γ) (ht : 0 ≤ t)
    (hT : ∀ x, ‖T x‖ ≤ t*‖x‖) (hHL : ∀ x, ‖T (L x)‖ = ‖H x‖)
    (hA : ∀ x, ‖A (Ti x)-J (Ti x)‖ ≤ C*‖x‖)
    (hV : ∀ x, ‖V (Hi x)-J (L (Hi x))‖ ≤ γ*‖x‖)
    (hB : ∀ x, ‖Ti (Ti x-J.toLinearMap.adjoint (A (Ti x)))‖ ≤ C*‖x‖)
    (hD : ∀ x, ‖H (Dinv (H x))‖ ≤ C*‖x‖) :
    let K : G →ₗ[ℝ] F := V.toLinearMap-A.toLinearMap ∘ₗ L.toLinearMap
    let Astar := (LinearMap.id-K ∘ₗ Dinv ∘ₗ K.adjoint) ∘ₗ A.toLinearMap
    ∀ x, ‖Astar x-J x‖ ≤ (C*t+(C+γ)*C*(γ+C*t))*‖x‖ := by
  apply joinedSlope_normalized L V A J T H Hi Dinv hHi hHinv C γ t hC hγ ht hT hHL
  · intro x
    simpa only [hTi] using hA (T x)
  · intro x
    simpa only [hHi] using hV (H x)
  · intro x y
    let w := Ti (y-J.toLinearMap.adjoint (A y))
    have hw : ‖w‖ ≤ C*‖T y‖ := by
      simpa only [hTi] using hB (T y)
    have he : inner ℝ (T (L x)) w =
        inner ℝ (L x) y-inner ℝ (J (L x)) (A y) := by
      have hi := LinearMap.adjoint_inner_left T w (L x)
      rw [hTself] at hi
      rw [hi]
      change inner ℝ (L x) (T (Ti (y-J.toLinearMap.adjoint (A y)))) = _
      rw [hTinv,inner_sub_right,LinearMap.adjoint_inner_right]; rfl
    rw [show inner ℝ (J (L x)) (A y)-inner ℝ (L x) y =
      -(inner ℝ (T (L x)) w) by linarith [he],abs_neg]
    exact (abs_real_inner_le_norm _ _).trans (by
      rw [hHL]
      calc
        _ ≤ ‖H x‖*(C*‖T y‖) := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
        _ = _ := by ring)
  · simpa only [hHself] using hD

end PL
