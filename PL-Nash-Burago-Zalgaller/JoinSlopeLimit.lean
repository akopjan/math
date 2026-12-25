module

public import FlatSlopeTransfer
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

noncomputable section
open Matrix Filter Topology
namespace PL

/-- The correction slope on Euclidean matrices, with the contact frame
kept separate from the frame supplied to the flat lemma. -/
def joinedMatrix {n N r : ℕ}
    (A : Matrix (Fin N) (Fin n) ℝ) (L : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin N) (Fin r) ℝ) : Matrix (Fin N) (Fin n) ℝ :=
  let K := V-A*L
  (1-K*(1-Vᵀ*A*L)⁻¹*Kᵀ)*A

set_option maxHeartbeats 1500000 in
private theorem matrix_mul_tendsto {p q r : ℕ}
    {A : ℕ → Matrix (Fin p) (Fin q) ℝ} {B : ℕ → Matrix (Fin q) (Fin r) ℝ}
    {a : Matrix (Fin p) (Fin q) ℝ} {b : Matrix (Fin q) (Fin r) ℝ}
    (hA : Tendsto A atTop (𝓝 a)) (hB : Tendsto B atTop (𝓝 b)) :
    Tendsto (fun k => A k*B k) atTop (𝓝 (a*b)) :=
  by
    let f : Matrix (Fin p) (Fin q) ℝ × Matrix (Fin q) (Fin r) ℝ → Matrix (Fin p) (Fin r) ℝ := fun z => z.1*z.2
    have hc : Continuous f := continuous_fst.matrix_mul continuous_snd
    exact hc.continuousAt.tendsto.comp (hA.prodMk_nhds hB)

private theorem matrix_transpose_tendsto {p q : ℕ}
    {A : ℕ → Matrix (Fin p) (Fin q) ℝ} {a : Matrix (Fin p) (Fin q) ℝ}
    (hA : Tendsto A atTop (𝓝 a)) :
    Tendsto (fun k => (A k)ᵀ) atTop (𝓝 aᵀ) :=
  continuous_id.matrix_transpose.continuousAt.tendsto.comp hA

/-- If prescribed frames and actual contact frames converge to the same
contact frame, Eq. (22) can be transferred through the limit. No
quantitative inverse conditioning is required of the approximating
frames, beyond invertibility of the limiting correction denominator. -/
theorem joinedMatrix_tendsto {n N r : ℕ}
    (A : ℕ → Matrix (Fin N) (Fin n) ℝ)
    (L : ℕ → Matrix (Fin n) (Fin r) ℝ)
    (V : ℕ → Matrix (Fin N) (Fin r) ℝ)
    (A₀ : Matrix (Fin N) (Fin n) ℝ)
    (L₀ : Matrix (Fin n) (Fin r) ℝ)
    (V₀ : Matrix (Fin N) (Fin r) ℝ)
    (hA : Tendsto A atTop (𝓝 A₀)) (hL : Tendsto L atTop (𝓝 L₀))
    (hV : Tendsto V atTop (𝓝 V₀))
    (hD : IsUnit (1-V₀ᵀ*A₀*L₀)) :
    (∀ᶠ k in atTop, IsUnit (1-(V k)ᵀ*A k*L k)) ∧
    Tendsto (fun k => joinedMatrix (A k) (L k) (V k)) atTop
      (𝓝 (joinedMatrix A₀ L₀ V₀)) := by
  let D (k : ℕ) := 1-(V k)ᵀ*A k*L k
  let D₀ := 1-V₀ᵀ*A₀*L₀
  have hDt : Tendsto D atTop (𝓝 D₀) :=
    tendsto_const_nhds.sub (matrix_mul_tendsto (matrix_mul_tendsto (matrix_transpose_tendsto hV) hA) hL)
  have hdet : IsUnit D₀.det := (Matrix.isUnit_iff_isUnit_det D₀).mp hD
  have hdetne : D₀.det ≠ 0 := hdet.ne_zero
  have ht : Tendsto (fun k => (D k).det) atTop (𝓝 D₀.det) :=
    continuous_id.matrix_det.continuousAt.tendsto.comp hDt
  have hE : ∀ᶠ k in atTop, IsUnit (D k) := by
    filter_upwards [ht.eventually_ne hdetne] with k hk
    exact (Matrix.isUnit_iff_isUnit_det (D k)).mpr (isUnit_iff_ne_zero.mpr hk)
  have hinv : ContinuousAt Ring.inverse D₀.det := by
    simpa [Ring.inverse_eq_inv] using continuousAt_inv₀ hdetne
  have hDi : Tendsto (fun k => (D k)⁻¹) atTop (𝓝 D₀⁻¹) :=
    (continuousAt_matrix_inv D₀ hinv).tendsto.comp hDt
  have hK := hV.sub (matrix_mul_tendsto hA hL)
  refine ⟨hE,?_⟩
  exact matrix_mul_tendsto (tendsto_const_nhds.sub (matrix_mul_tendsto (matrix_mul_tendsto hK hDi) (matrix_transpose_tendsto hK))) hA

open scoped Matrix.Norms.Elementwise

/-- A strict margin for the limiting joined matrix remains a uniform
operator-norm margin for every sufficiently late actual contact frame. -/
theorem joinedMatrix_eventual_slope {n N r : ℕ}
    (A : ℕ → Matrix (Fin N) (Fin n) ℝ)
    (L : ℕ → Matrix (Fin n) (Fin r) ℝ)
    (V : ℕ → Matrix (Fin N) (Fin r) ℝ)
    (A₀ : Matrix (Fin N) (Fin n) ℝ)
    (L₀ : Matrix (Fin n) (Fin r) ℝ)
    (V₀ : Matrix (Fin N) (Fin r) ℝ)
    (hA : Tendsto A atTop (𝓝 A₀)) (hL : Tendsto L atTop (𝓝 L₀))
    (hV : Tendsto V atTop (𝓝 V₀))
    (hD : IsUnit (1-V₀ᵀ*A₀*L₀))
    (J : PL.𝔼 n →ₗᵢ[ℝ] PL.𝔼 N)
    (ε₀ ε : ℝ) (hε : ε₀ < ε) (hε₀ : 0 ≤ ε₀)
    (hbound : ∀ x : PL.𝔼 n,
      ‖(joinedMatrix A₀ L₀ V₀).toEuclideanLin x-J x‖ ≤ ε₀*‖x‖) :
    ∀ᶠ k in atTop, IsUnit (1-(V k)ᵀ*A k*L k) ∧
      ∀ x : PL.𝔼 n, ‖(joinedMatrix (A k) (L k) (V k)).toEuclideanLin x-J x‖ ≤ ε*‖x‖ := by
  obtain ⟨hunit,hconv⟩ := joinedMatrix_tendsto A L V A₀ L₀ V₀ hA hL hV hD
  let f : Matrix (Fin N) (Fin n) ℝ →ₗ[ℝ] (PL.𝔼 n →L[ℝ] PL.𝔼 N) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  have hf : Continuous f := f.continuous_of_finiteDimensional
  have hlim : Tendsto (fun k => ‖f (joinedMatrix (A k) (L k) (V k))-f (joinedMatrix A₀ L₀ V₀)‖)
    atTop (𝓝 0) := by
    have h := ((hf.continuousAt.tendsto.comp hconv).sub
      (tendsto_const_nhds (x := f (joinedMatrix A₀ L₀ V₀)))).norm
    simpa using h
  filter_upwards [hunit,hlim.eventually_lt_const (sub_pos.mpr hε)] with k hk hdist
  refine ⟨hk,fun x => ?_⟩
  have hdev := (f (joinedMatrix (A k) (L k) (V k))-f (joinedMatrix A₀ L₀ V₀)).le_opNorm x
  have hdev' : ‖(joinedMatrix (A k) (L k) (V k)).toEuclideanLin x-
      (joinedMatrix A₀ L₀ V₀).toEuclideanLin x‖ ≤ (ε-ε₀)*‖x‖ := by
    exact hdev.trans (mul_le_mul_of_nonneg_right hdist.le (norm_nonneg _))
  calc
    _ ≤ ‖(joinedMatrix (A k) (L k) (V k)).toEuclideanLin x-
      (joinedMatrix A₀ L₀ V₀).toEuclideanLin x‖ +
      ‖(joinedMatrix A₀ L₀ V₀).toEuclideanLin x-J x‖ := by
        rw [show (joinedMatrix (A k) (L k) (V k)).toEuclideanLin x-J x =
          ((joinedMatrix (A k) (L k) (V k)).toEuclideanLin x-
            (joinedMatrix A₀ L₀ V₀).toEuclideanLin x)+
          ((joinedMatrix A₀ L₀ V₀).toEuclideanLin x-J x) by abel]
        exact norm_add_le _ _
    _ ≤ _ := by linarith [hbound x,hdev']

end PL
