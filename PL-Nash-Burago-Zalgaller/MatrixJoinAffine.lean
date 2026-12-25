module

public import JoinSlopeLimit
public import JoinSecantTransfer

@[expose] public section

noncomputable section
open Matrix Set
open scoped RealInnerProductSpace
namespace PL
set_option maxHeartbeats 1000000

private theorem matrix_join_adjoint {n N : ℕ} (B : Matrix (Fin N) (Fin n) ℝ) :
    Bᵀ.toEuclideanLin = B.toEuclideanLin.adjoint := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint B

/-- The matrix slope used in limiting estimates is exactly the linear
part of the actual affine extension for a contact frame. -/
theorem joinedMatrix_affine_extension {n N r : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin N) (Fin n) ℝ) (hA : Aᵀ*A=1)
    (L : Matrix (Fin n) (Fin r) ℝ) (hL : Lᵀ*L=1)
    (V : Matrix (Fin N) (Fin r) ℝ) (hV : Vᵀ*V=1)
    (hD : IsUnit (1-Vᵀ*A*L))
    (y : PL.𝔼 n) (c : PL.𝔼 N) (p : ι → PL.𝔼 n) (q : ι → PL.𝔼 N)
    (v : ι → PL.𝔼 r)
    (hv : ∀ i, L.toEuclideanLin (v i) = p i-y)
    (hq : ∀ i, V.toEuclideanLin (v i) = q i-(A.toEuclideanLin y+c))
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (hcontact : ∀ i, ‖A.toEuclideanLin y+c-q i‖ = ‖y-p i‖) :
    ∃ B : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N, Isometry B ∧ B.linear = (joinedMatrix A L V).toEuclideanLin ∧
      (∀ i, B (p i) = q i) ∧
      ∀ t, (∀ i, ‖A.toEuclideanLin t+c-q i‖ = ‖t-p i‖) → B t = A.toEuclideanLin t+c := by
  let a := matrix_isometricLinear A hA
  let l := matrix_isometricLinear L hL
  let w := matrix_isometricLinear V hV
  let D := 1-Vᵀ*A*L
  let Di := D⁻¹.toEuclideanLin
  have hDm : D.toEuclideanLin =
      LinearMap.id-w.toLinearMap.adjoint ∘ₗ a.toLinearMap ∘ₗ l.toLinearMap := by
    change _ = LinearMap.id-V.toEuclideanLin.adjoint ∘ₗ A.toEuclideanLin ∘ₗ L.toEuclideanLin
    simp only [D,map_sub,Matrix.toLpLin_one,Matrix.toLpLin_mul_same,matrix_join_adjoint,LinearMap.comp_assoc]
  have hdl : Di ∘ₗ D.toEuclideanLin = LinearMap.id := by
    rw [← Matrix.toLpLin_mul_same,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det D).mp hD),Matrix.toLpLin_one]
  have hdr : D.toEuclideanLin ∘ₗ Di = LinearMap.id := by
    rw [← Matrix.toLpLin_mul_same,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det D).mp hD),Matrix.toLpLin_one]
  obtain ⟨hnorm,hfix⟩ := join_isometry_formula l w a Di (hDm ▸ hdl) (hDm ▸ hdr)
  let K := w.toLinearMap-a.toLinearMap ∘ₗ l.toLinearMap
  let B₀ := (LinearMap.id-K ∘ₗ Di ∘ₗ K.adjoint) ∘ₗ a.toLinearMap
  have hK : K = (V-A*L).toEuclideanLin := by
    change V.toEuclideanLin-A.toEuclideanLin ∘ₗ L.toEuclideanLin = _
    rw [map_sub,Matrix.toLpLin_mul_same]
  have hB0 : B₀ = (joinedMatrix A L V).toEuclideanLin := by
    change (LinearMap.id-K ∘ₗ Di ∘ₗ K.adjoint) ∘ₗ A.toEuclideanLin =
      ((1-(V-A*L)*D⁻¹*(V-A*L)ᵀ)*A).toEuclideanLin
    rw [hK,← matrix_join_adjoint]
    simp only [Matrix.toLpLin_mul_same,map_sub,Matrix.toLpLin_one,LinearMap.comp_assoc,Di]
  let B : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N := ⟨fun x => B₀ (x-y)+(a y+c),B₀,by
    intro p u
    simp only [vadd_eq_add]
    rw [show u+p-y = u+(p-y) by abel,map_add]; abel⟩
  have hB (x : PL.𝔼 n) : B x = B₀ (x-y)+(a y+c) := rfl
  refine ⟨B,Isometry.of_dist_eq ?_,hB0,?_,?_⟩
  · intro x z
    rw [dist_eq_norm,dist_eq_norm,hB,hB,show
      B₀ (x-y)+(a y+c)-(B₀ (z-y)+(a y+c)) = B₀ (x-z) by simp only [map_sub]; abel]
    exact hnorm (x-z)
  · intro i
    rw [hB,← hv i]
    have h := LinearMap.congr_fun hfix (v i)
    change B₀ (l (v i)) = w (v i) at h
    change B₀ (l (v i))+(a y+c) = q i
    rw [h]
    change V.toEuclideanLin (v i)+(A.toEuclideanLin y+c) = q i
    rw [hq]; abel
  · intro t ht
    have hz : K.adjoint (a (t-y))=0 := by
      apply ext_inner_left ℝ
      intro u
      have hu : u ∈ Submodule.span ℝ (Set.range v) := by rw [hspan]; trivial
      rw [inner_zero_right]
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i,rfl⟩ := hx
        rw [LinearMap.adjoint_inner_right]
        change inner ℝ (w (v i)-a (l (v i))) (a (t-y)) = 0
        change inner ℝ (V.toEuclideanLin (v i)-a (L.toEuclideanLin (v i))) (a (t-y)) = 0
        rw [inner_sub_left,hq,hv,a.inner_map_map]
        exact sub_eq_zero.mpr (same_piece_contact_linear a y t (p i) c (q i) (hcontact i) (ht i))
      | zero => simp
      | add x z hx hz ihx ihz => rw [inner_add_left,ihx,ihz,add_zero]
      | smul r x hx ih => rw [inner_smul_left,ih,mul_zero]
    rw [hB]
    change a (t-y)-K (Di (K.adjoint (a (t-y))))+(a y+c) = a t+c
    rw [hz,map_zero,map_zero,sub_zero,map_sub]
    abel

end PL
