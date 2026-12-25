module

public import Lemma1Head

@[expose] public section

noncomputable section

open Set Matrix BigOperators Topology Metric

namespace PL

section ChartNetGluingSteps

set_option maxHeartbeats 800000 in
/-- **Step 8.4a (Eq. (10) → Eq. (6b))**: For `A = P.J * Dxy + J_perp * Dxw` from a bounded
`NullGraph n N` `G` and any `ConstraintData P j` `C` whose Eq. (11) determinant exceeds `δ' > 0`,
when `τ₀, γ₀` are small enough relative to `(j, K_B, δ')`, the matrix `D = 1 - C.Vᵀ * A * C.L`
is invertible and `‖C.H * D⁻¹ * C.H‖₂ ≤ 2 * Cinv(j, K_B, δ')`. -/
theorem nullGraph_to_isometry_eq6b {n N j : ℕ}
    (P : PolarData n N)
    (J_perp : Matrix (Fin N) (Fin (N - n)) ℝ)
    (hJp : J_perpᵀ * J_perp = 1) (hJJp : P.Jᵀ * J_perp = 0) (hJpJ : J_perpᵀ * P.J = 0)
    (G : NullGraph n N) (C : ConstraintData P j)
    (K_B τ₀ γ₀ δ' : ℝ) (hKB : 0 ≤ K_B) (hτ₀ : 0 ≤ τ₀) (hγ₀ : 0 ≤ γ₀) (hδ' : 0 < δ')
    (hB : ∀ v : Fin n → ℝ, dotProduct (G.B.mulVec v) (G.B.mulVec v) ≤ K_B ^ 2 * dotProduct v v)
    (hT : ∀ v : Fin n → ℝ, dotProduct (P.T.mulVec v) (P.T.mulVec v) ≤ τ₀ ^ 2 * dotProduct v v)
    (hγ : C.γ ≤ γ₀)
    (hsmall_T : τ₀ ^ 2 * K_B ≤ 1 / 2)
    (hdet :
      let X := P.T * C.L * C.H⁻¹
      let E := (1 / 2 : ℝ) • (C.H⁻¹ * (1 - C.Vᵀ * P.J * C.L) * C.H⁻¹ -
        (C.H⁻¹ * (1 - C.Vᵀ * P.J * C.L) * C.H⁻¹)ᵀ)
      let C_E := (1 + E)⁻¹
      δ' < |(1 - C_E + (2 : ℝ) • ((Xᵀ * G.B * X) * C_E)).det|)
    (hsmall_err :
      let Cinv : ℝ := (j : ℝ) * (Nat.factorial j : ℝ) * (2 + 2 * K_B + 1) ^ j / δ'
      ((1 / 2 : ℝ) * γ₀ ^ 2 + 4 * K_B ^ 2 * τ₀ ^ 2 + γ₀ * (4 * τ₀ * K_B + 4 * Real.sqrt K_B)) * Cinv ≤ 1 / 2) :
    let M := P.T * G.B * P.T
    let Dxy := (1 - M) * (1 + M)⁻¹
    let Dxw := (G.Z * P.T) * (1 + M)⁻¹
    let A := P.J * Dxy + J_perp * Dxw
    let D := 1 - C.Vᵀ * A * C.L
    let Cinv : ℝ := (j : ℝ) * (Nat.factorial j : ℝ) * (2 + 2 * K_B + 1) ^ j / δ'
    IsUnit D ∧
    ∀ v : Fin j → ℝ,
      dotProduct ((C.H * D⁻¹ * C.H).mulVec v) ((C.H * D⁻¹ * C.H).mulVec v) ≤
        (2 * Cinv) ^ 2 * dotProduct v v := by
  let M : Matrix (Fin n) (Fin n) ℝ := P.T * G.B * P.T
  let Dxy : Matrix (Fin n) (Fin n) ℝ := (1 - M) * (1 + M)⁻¹
  let Dxw : Matrix (Fin (N - n)) (Fin n) ℝ := (G.Z * P.T) * (1 + M)⁻¹
  let A : Matrix (Fin N) (Fin n) ℝ := P.J * Dxy + J_perp * Dxw
  let D : Matrix (Fin j) (Fin j) ℝ := 1 - C.Vᵀ * A * C.L
  let X : Matrix (Fin n) (Fin j) ℝ := P.T * C.L * C.H⁻¹
  let E : Matrix (Fin j) (Fin j) ℝ :=
    (1 / 2 : ℝ) • (C.H⁻¹ * (1 - C.Vᵀ * P.J * C.L) * C.H⁻¹ -
      (C.H⁻¹ * (1 - C.Vᵀ * P.J * C.L) * C.H⁻¹)ᵀ)
  let C_E : Matrix (Fin j) (Fin j) ℝ := (1 + E)⁻¹
  let W : Matrix (Fin j) (Fin j) ℝ := 1 - C_E + (2 : ℝ) • ((Xᵀ * G.B * X) * C_E)
  let Cinv : ℝ := (j : ℝ) * (Nat.factorial j : ℝ) * (2 + 2 * K_B + 1) ^ j / δ'
  have hCinv_nn : 0 ≤ Cinv := by positivity
  -- Units for `P.T`, `C.H`, `1 + M`, `1 + E`.
  have hT_unit : IsUnit P.T := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv; by_contra hne
    have hpos := P.hT_pos (u - v) (sub_ne_zero.mpr hne)
    rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hT_mul_inv : P.T * P.T⁻¹ = 1 :=
    Matrix.mul_nonsing_inv P.T ((Matrix.isUnit_iff_isUnit_det _).mp hT_unit)
  have hT_inv_mul : P.T⁻¹ * P.T = 1 :=
    Matrix.nonsing_inv_mul P.T ((Matrix.isUnit_iff_isUnit_det _).mp hT_unit)
  have hH_unit : IsUnit C.H := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv; by_contra hne
    have hpos := C.hH_pos (u - v) (sub_ne_zero.mpr hne)
    rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hH_mul_inv : C.H * C.H⁻¹ = 1 :=
    Matrix.mul_nonsing_inv C.H ((Matrix.isUnit_iff_isUnit_det _).mp hH_unit)
  have hH_inv_mul : C.H⁻¹ * C.H = 1 :=
    Matrix.nonsing_inv_mul C.H ((Matrix.isUnit_iff_isUnit_det _).mp hH_unit)
  have hH_inv_symm : (C.H⁻¹)ᵀ = C.H⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, C.hH_symm]
  -- `Xᵀ * X = 1`, hence `‖X v‖₂ = ‖v‖₂` and `‖Xᵀ w‖₂ ≤ ‖w‖₂`.
  have hX_iso : Xᵀ * X = 1 := by
    calc Xᵀ * X
        = (C.H⁻¹)ᵀ * C.Lᵀ * P.Tᵀ * P.T * C.L * C.H⁻¹ := by
          simp only [X, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = C.H⁻¹ * (C.Lᵀ * (P.T * P.T) * C.L) * C.H⁻¹ := by
          rw [hH_inv_symm, P.hT_symm]; simp only [Matrix.mul_assoc]
      _ = C.H⁻¹ * (C.H * C.H) * C.H⁻¹ := by rw [C.hH_sq]
      _ = (C.H⁻¹ * C.H) * (C.H * C.H⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hH_inv_mul, hH_mul_inv, Matrix.one_mul]
  have hX_norm : ∀ v : Fin j → ℝ, dotProduct (X.mulVec v) (X.mulVec v) = dotProduct v v := fun v ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hX_iso, Matrix.one_mulVec]
  have hXT_norm : ∀ w : Fin n → ℝ, dotProduct (Xᵀ.mulVec w) (Xᵀ.mulVec w) ≤ dotProduct w w := by
    have := transpose_opNorm_le X 1 zero_le_one (fun v ↦ by rw [hX_norm v]; simp)
    simpa using this
  -- `E` is skew-symmetric, so `1 + E` is invertible and `C_E = (1 + E)⁻¹` is a contraction.
  have hE_skew : Eᵀ = -E := by
    simp only [E, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose]
    rw [← smul_neg]
    congr 1; abel
  have h1E_unit : IsUnit (1 + E) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv; by_contra hne
    have hsub : (1 + E).mulVec (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have hdot : dotProduct (u - v) ((1 + E).mulVec (u - v)) = 0 := by rw [hsub, dotProduct_zero]
    have hskew : dotProduct (u - v) (E.mulVec (u - v)) = 0 := by
      have h1 : dotProduct (u - v) (E.mulVec (u - v)) = dotProduct (u - v) (Eᵀ.mulVec (u - v)) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      rw [hE_skew, Matrix.neg_mulVec, dotProduct_neg] at h1
      linarith
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, hskew, add_zero] at hdot
    apply hne; ext k
    have hk : (u k - v k) ^ 2 ≤ dotProduct (u - v) (u - v) := by
      simpa [dotProduct, sq] using
        Finset.single_le_sum (f := fun i ↦ (u i - v i) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hk.trans hdot.le) (sq_nonneg _)))
  have h1E_mul_CE : (1 + E) * C_E = 1 :=
    Matrix.mul_nonsing_inv (1 + E) ((Matrix.isUnit_iff_isUnit_det _).mp h1E_unit)
  have hE_CE : E * C_E = 1 - C_E := by
    have h1 : (1 + E) * C_E = C_E + E * C_E := by rw [Matrix.add_mul, Matrix.one_mul]
    rw [h1E_mul_CE] at h1
    exact eq_sub_of_add_eq' h1.symm
  have hCE_bound : ∀ v : Fin j → ℝ, dotProduct (C_E.mulVec v) (C_E.mulVec v) ≤ dotProduct v v :=
    (skew_resolvent_cayley E hE_skew).2.2
  -- Operator-norm bound on `W = 1 - C_E + 2 (Xᵀ B X) C_E`: `‖W v‖₂ ≤ (2 + 2 K_B) ‖v‖₂`.
  have hW_bound : ∀ v : Fin j → ℝ, dotProduct (W.mulVec v) (W.mulVec v) ≤ (2 + 2 * K_B) ^ 2 * dotProduct v v := by
    intro v
    have hnorm_le : ‖WithLp.toLp 2 (W.mulVec v)‖ ≤ (2 + 2 * K_B) * ‖WithLp.toLp 2 v‖ := by
      have hsplit : WithLp.toLp 2 (W.mulVec v) =
          WithLp.toLp 2 v - WithLp.toLp 2 (C_E.mulVec v) +
          (2 : ℝ) • WithLp.toLp 2 ((Xᵀ * G.B * X * C_E).mulVec v) := by
        ext k; simp [W, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      rw [hsplit]
      have h1 := norm_add_le (WithLp.toLp 2 v - WithLp.toLp 2 (C_E.mulVec v))
        ((2 : ℝ) • WithLp.toLp 2 ((Xᵀ * G.B * X * C_E).mulVec v))
      have h2 := norm_sub_le (WithLp.toLp 2 v) (WithLp.toLp 2 (C_E.mulVec v))
      have hCE_n : ‖WithLp.toLp 2 (C_E.mulVec v)‖ ≤ ‖WithLp.toLp 2 v‖ := by
        have hsq : ‖WithLp.toLp 2 (C_E.mulVec v)‖ ^ 2 ≤ ‖WithLp.toLp 2 v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hCE_bound v
        nlinarith [norm_nonneg (WithLp.toLp 2 (C_E.mulVec v)), norm_nonneg (WithLp.toLp 2 v)]
      have hXBX_n : ‖WithLp.toLp 2 ((Xᵀ * G.B * X * C_E).mulVec v)‖ ≤ K_B * ‖WithLp.toLp 2 v‖ := by
        have hsq : dotProduct ((Xᵀ * G.B * X * C_E).mulVec v) ((Xᵀ * G.B * X * C_E).mulVec v) ≤
            K_B ^ 2 * dotProduct v v := by
          calc dotProduct ((Xᵀ * G.B * X * C_E).mulVec v) ((Xᵀ * G.B * X * C_E).mulVec v)
              ≤ dotProduct ((G.B * X * C_E).mulVec v) ((G.B * X * C_E).mulVec v) := by
                simpa [Matrix.mul_assoc, Matrix.mulVec_mulVec] using hXT_norm ((G.B * X * C_E).mulVec v)
            _ ≤ K_B ^ 2 * dotProduct ((X * C_E).mulVec v) ((X * C_E).mulVec v) := by
                simpa [Matrix.mul_assoc, Matrix.mulVec_mulVec] using hB ((X * C_E).mulVec v)
            _ = K_B ^ 2 * dotProduct (C_E.mulVec v) (C_E.mulVec v) := by
                rw [← Matrix.mulVec_mulVec, hX_norm]
            _ ≤ K_B ^ 2 * dotProduct v v := mul_le_mul_of_nonneg_left (hCE_bound v) (sq_nonneg K_B)
        have hsq2 : ‖WithLp.toLp 2 ((Xᵀ * G.B * X * C_E).mulVec v)‖ ^ 2 ≤ (K_B * ‖WithLp.toLp 2 v‖) ^ 2 := by
          rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
        nlinarith [norm_nonneg (WithLp.toLp 2 ((Xᵀ * G.B * X * C_E).mulVec v)),
          mul_nonneg hKB (norm_nonneg (WithLp.toLp 2 v))]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h1
      linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
  obtain ⟨hW_unit, hW_inv_bound⟩ := matrix_adjugate_inv_bound W (2 + 2 * K_B) δ' (by positivity) hδ' hW_bound hdet
  -- Operator-norm bounds for `1 + M`, `Q_inv = P.T * (1 + M)⁻¹ * P.T⁻¹`, and `(A - P.J) * P.T⁻¹`.
  have hM_bound : ∀ v : Fin n → ℝ, dotProduct (M.mulVec v) (M.mulVec v) ≤ (1 / 2 : ℝ) ^ 2 * dotProduct v v := by
    intro v
    have h1 : dotProduct (M.mulVec v) (M.mulVec v) ≤ τ₀ ^ 2 * dotProduct ((G.B * P.T).mulVec v) ((G.B * P.T).mulVec v) := by
      simpa [M, Matrix.mul_assoc, Matrix.mulVec_mulVec] using hT ((G.B * P.T).mulVec v)
    have h2 : dotProduct ((G.B * P.T).mulVec v) ((G.B * P.T).mulVec v) ≤ K_B ^ 2 * dotProduct (P.T.mulVec v) (P.T.mulVec v) := by
      simpa [Matrix.mulVec_mulVec] using hB (P.T.mulVec v)
    have h3 := hT v
    have h4 : dotProduct (M.mulVec v) (M.mulVec v) ≤ (τ₀ ^ 2 * K_B) ^ 2 * dotProduct v v := by
      calc dotProduct (M.mulVec v) (M.mulVec v)
          ≤ τ₀ ^ 2 * (K_B ^ 2 * (τ₀ ^ 2 * dotProduct v v)) :=
            h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg K_B))) (sq_nonneg τ₀))
        _ = (τ₀ ^ 2 * K_B) ^ 2 * dotProduct v v := by ring
    have hnn_tk : 0 ≤ τ₀ ^ 2 * K_B := by positivity
    exact h4.trans (mul_le_mul_of_nonneg_right (by nlinarith) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
  obtain ⟨h1M_unit, _⟩ := matrix_neumann_inv_bound M hM_bound
  have h1M_mul : (1 + M) * (1 + M)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (1 + M) ((Matrix.isUnit_iff_isUnit_det _).mp h1M_unit)
  let Q_inv : Matrix (Fin n) (Fin n) ℝ := P.T * (1 + M)⁻¹ * P.T⁻¹
  have hQ_bound : ∀ w : Fin n → ℝ, dotProduct (Q_inv.mulVec w) (Q_inv.mulVec w) ≤ 4 * dotProduct w w := by
    intro w
    have hT2B : ∀ u : Fin n → ℝ,
        dotProduct ((P.T * P.T * G.B).mulVec u) ((P.T * P.T * G.B).mulVec u) ≤ (1 / 2 : ℝ) ^ 2 * dotProduct u u := by
      intro u
      have h1 : dotProduct ((P.T * P.T * G.B).mulVec u) ((P.T * P.T * G.B).mulVec u) ≤
          τ₀ ^ 2 * dotProduct ((P.T * G.B).mulVec u) ((P.T * G.B).mulVec u) := by
        simpa [Matrix.mul_assoc, Matrix.mulVec_mulVec] using hT ((P.T * G.B).mulVec u)
      have h2 : dotProduct ((P.T * G.B).mulVec u) ((P.T * G.B).mulVec u) ≤
          τ₀ ^ 2 * dotProduct (G.B.mulVec u) (G.B.mulVec u) := by
        simpa [Matrix.mulVec_mulVec] using hT (G.B.mulVec u)
      have h3 := hB u
      have h4 : dotProduct ((P.T * P.T * G.B).mulVec u) ((P.T * P.T * G.B).mulVec u) ≤
          (τ₀ ^ 2 * K_B) ^ 2 * dotProduct u u := by
        calc dotProduct ((P.T * P.T * G.B).mulVec u) ((P.T * P.T * G.B).mulVec u)
            ≤ τ₀ ^ 2 * (τ₀ ^ 2 * (K_B ^ 2 * dotProduct u u)) :=
              h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg τ₀))) (sq_nonneg τ₀))
          _ = (τ₀ ^ 2 * K_B) ^ 2 * dotProduct u u := by ring
      have hnn_tk : 0 ≤ τ₀ ^ 2 * K_B := by positivity
      exact h4.trans (mul_le_mul_of_nonneg_right (by nlinarith) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
    obtain ⟨hunit2, hinv2⟩ := matrix_neumann_inv_bound (P.T * P.T * G.B) hT2B
    have hconj : Q_inv = (1 + P.T * P.T * G.B)⁻¹ := by
      have hmul : (1 + P.T * P.T * G.B) * Q_inv = 1 := by
        calc (1 + P.T * P.T * G.B) * Q_inv
            = (P.T * (1 + M)) * ((1 + M)⁻¹ * P.T⁻¹) := by
              simp only [Q_inv, M, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
          _ = P.T * ((1 + M) * (1 + M)⁻¹) * P.T⁻¹ := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [h1M_mul, Matrix.mul_one, hT_mul_inv]
      have hleft := Matrix.nonsing_inv_mul (1 + P.T * P.T * G.B) ((Matrix.isUnit_iff_isUnit_det _).mp hunit2)
      calc Q_inv = ((1 + P.T * P.T * G.B)⁻¹ * (1 + P.T * P.T * G.B)) * Q_inv := by rw [hleft, Matrix.one_mul]
        _ = (1 + P.T * P.T * G.B)⁻¹ * ((1 + P.T * P.T * G.B) * Q_inv) := by rw [Matrix.mul_assoc]
        _ = (1 + P.T * P.T * G.B)⁻¹ := by rw [hmul, Matrix.mul_one]
    rw [hconj]; exact hinv2 w
  -- Exact decomposition `C.H⁻¹ * D * C.H⁻¹ = (E + 2 Xᵀ B X) + Err`.
  let R : Matrix (Fin N) (Fin j) ℝ := (C.V - P.J * C.L) * C.H⁻¹
  have hR_bound : ∀ v : Fin j → ℝ, dotProduct (R.mulVec v) (R.mulVec v) ≤ γ₀ ^ 2 * dotProduct v v := fun v ↦ by
    have h1 := C.hbound v
    have h2 : C.γ ^ 2 ≤ γ₀ ^ 2 := by nlinarith [C.hγ_nonneg]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
  have hRT_bound : ∀ w : Fin N → ℝ, dotProduct (Rᵀ.mulVec w) (Rᵀ.mulVec w) ≤ γ₀ ^ 2 * dotProduct w w :=
    transpose_opNorm_le R γ₀ hγ₀ hR_bound
  have hV_eq : C.V = P.J * C.L + R * C.H := by
    simp only [R, Matrix.mul_assoc, hH_inv_mul, Matrix.mul_one]
    abel
  have hsym_E : C.H⁻¹ * (1 - C.Vᵀ * P.J * C.L) * C.H⁻¹ = E + (1 / 2 : ℝ) • (Rᵀ * R) := by
    have hRTR : Rᵀ * R = C.H⁻¹ * ((2 : ℝ) • (1 : Matrix (Fin j) (Fin j) ℝ) - C.Vᵀ * P.J * C.L - C.Lᵀ * P.Jᵀ * C.V) * C.H⁻¹ := by
      have h1 : (C.V - P.J * C.L)ᵀ * (C.V - P.J * C.L) =
          (2 : ℝ) • (1 : Matrix (Fin j) (Fin j) ℝ) - C.Vᵀ * P.J * C.L - C.Lᵀ * P.Jᵀ * C.V := by
        simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        rw [C.hV, ← Matrix.mul_assoc P.Jᵀ P.J, P.hJ, Matrix.one_mul, C.hL, two_smul]
        abel
      calc Rᵀ * R = (C.H⁻¹)ᵀ * ((C.V - P.J * C.L)ᵀ * (C.V - P.J * C.L)) * C.H⁻¹ := by
            simp only [R, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = C.H⁻¹ * ((2 : ℝ) • 1 - C.Vᵀ * P.J * C.L - C.Lᵀ * P.Jᵀ * C.V) * C.H⁻¹ := by
            rw [hH_inv_symm, h1]
    have htrans : (C.H⁻¹ * (1 - C.Vᵀ * P.J * C.L) * C.H⁻¹)ᵀ =
        C.H⁻¹ * (1 - C.Lᵀ * P.Jᵀ * C.V) * C.H⁻¹ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_transpose, hH_inv_symm, Matrix.mul_assoc]
    rw [hRTR]
    dsimp only [E]
    rw [htrans, ← smul_add]
    have hinner : (C.H⁻¹ * (1 - C.Vᵀ * P.J * C.L) * C.H⁻¹ - C.H⁻¹ * (1 - C.Lᵀ * P.Jᵀ * C.V) * C.H⁻¹) +
        C.H⁻¹ * ((2 : ℝ) • 1 - C.Vᵀ * P.J * C.L - C.Lᵀ * P.Jᵀ * C.V) * C.H⁻¹ =
        (2 : ℝ) • (C.H⁻¹ * (1 - C.Vᵀ * P.J * C.L) * C.H⁻¹) := by
      have h1 : (1 - C.Vᵀ * P.J * C.L) - (1 - C.Lᵀ * P.Jᵀ * C.V) +
          ((2 : ℝ) • (1 : Matrix (Fin j) (Fin j) ℝ) - C.Vᵀ * P.J * C.L - C.Lᵀ * P.Jᵀ * C.V) =
          (2 : ℝ) • (1 - C.Vᵀ * P.J * C.L) := by
        rw [smul_sub, two_smul, two_smul]; abel
      calc (C.H⁻¹ * (1 - C.Vᵀ * P.J * C.L) * C.H⁻¹ - C.H⁻¹ * (1 - C.Lᵀ * P.Jᵀ * C.V) * C.H⁻¹) +
            C.H⁻¹ * ((2 : ℝ) • 1 - C.Vᵀ * P.J * C.L - C.Lᵀ * P.Jᵀ * C.V) * C.H⁻¹
          = C.H⁻¹ * ((1 - C.Vᵀ * P.J * C.L) - (1 - C.Lᵀ * P.Jᵀ * C.V) +
              ((2 : ℝ) • 1 - C.Vᵀ * P.J * C.L - C.Lᵀ * P.Jᵀ * C.V)) * C.H⁻¹ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]
        _ = C.H⁻¹ * ((2 : ℝ) • (1 - C.Vᵀ * P.J * C.L)) * C.H⁻¹ := by rw [h1]
        _ = (2 : ℝ) • (C.H⁻¹ * (1 - C.Vᵀ * P.J * C.L) * C.H⁻¹) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [hinner, smul_smul]; norm_num
  have h1Dxy : 1 - Dxy = (2 : ℝ) • (M * (1 + M)⁻¹) := by
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = (1 + M) * (1 + M)⁻¹ := h1M_mul.symm
    calc 1 - Dxy = (1 + M) * (1 + M)⁻¹ - (1 - M) * (1 + M)⁻¹ := by rw [← h1]
      _ = ((1 + M) - (1 - M)) * (1 + M)⁻¹ := by rw [← Matrix.sub_mul]
      _ = (2 : ℝ) • (M * (1 + M)⁻¹) := by
          have : (1 + M) - (1 - M) = (2 : ℝ) • M := by ext a b; simp; ring
          rw [this, Matrix.smul_mul]
  have hQ_add : Q_inv + P.T * P.T * G.B * Q_inv = 1 := by
    have hmul : (1 + P.T * P.T * G.B) * Q_inv = 1 := by
      calc (1 + P.T * P.T * G.B) * Q_inv
          = (P.T * (1 + M)) * ((1 + M)⁻¹ * P.T⁻¹) := by
            simp only [Q_inv, M, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
        _ = P.T * ((1 + M) * (1 + M)⁻¹) * P.T⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h1M_mul, Matrix.mul_one, hT_mul_inv]
    simpa [Matrix.add_mul, Matrix.one_mul] using hmul
  let Err : Matrix (Fin j) (Fin j) ℝ :=
    (1 / 2 : ℝ) • (Rᵀ * R) - (2 : ℝ) • (Xᵀ * G.B * (P.T * P.T * G.B * Q_inv) * X) -
      Rᵀ * ((A - P.J) * P.T⁻¹) * X
  have hHDH_eq : C.H⁻¹ * D * C.H⁻¹ = (E + (2 : ℝ) • (Xᵀ * G.B * X)) + Err := by
    have hJTA : P.Jᵀ * A = Dxy := by
      simp only [A, Matrix.mul_add, ← Matrix.mul_assoc, P.hJ, hJJp, Matrix.one_mul, Matrix.zero_mul, add_zero]
    have hD_split : D = (1 - C.Vᵀ * P.J * C.L) + C.Lᵀ * (1 - Dxy) * C.L - C.H * Rᵀ * (A - P.J) * C.L := by
      have h1 : C.Vᵀ * (P.J - A) * C.L = C.Lᵀ * (1 - Dxy) * C.L - C.H * Rᵀ * (A - P.J) * C.L := by
        have hVT : C.Vᵀ = C.Lᵀ * P.Jᵀ + C.H * Rᵀ := by
          rw [hV_eq, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, C.hH_symm]
        rw [hVT, Matrix.add_mul, Matrix.add_mul]
        have htermA : (C.Lᵀ * P.Jᵀ) * (P.J - A) * C.L = C.Lᵀ * (1 - Dxy) * C.L := by
          have : P.Jᵀ * (P.J - A) = 1 - Dxy := by rw [Matrix.mul_sub, P.hJ, hJTA]
          calc (C.Lᵀ * P.Jᵀ) * (P.J - A) * C.L = C.Lᵀ * (P.Jᵀ * (P.J - A)) * C.L := by simp only [Matrix.mul_assoc]
            _ = C.Lᵀ * (1 - Dxy) * C.L := by rw [this]
        have htermB : (C.H * Rᵀ) * (P.J - A) * C.L = -(C.H * Rᵀ * (A - P.J) * C.L) := by
          have : P.J - A = -(A - P.J) := by abel
          rw [this, Matrix.mul_neg, Matrix.neg_mul]
        rw [htermA, htermB, ← sub_eq_add_neg]
      calc D = (1 - C.Vᵀ * P.J * C.L) + C.Vᵀ * (P.J - A) * C.L := by
            simp only [D, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
        _ = (1 - C.Vᵀ * P.J * C.L) + C.Lᵀ * (1 - Dxy) * C.L - C.H * Rᵀ * (A - P.J) * C.L := by
            rw [h1]; abel
    have hmid1 : C.H⁻¹ * (C.Lᵀ * (1 - Dxy) * C.L) * C.H⁻¹ =
        (2 : ℝ) • (Xᵀ * G.B * X) - (2 : ℝ) • (Xᵀ * G.B * (P.T * P.T * G.B * Q_inv) * X) := by
      have h1 : 1 - Dxy = (2 : ℝ) • (P.T * G.B * Q_inv * P.T) := by
        rw [h1Dxy]
        simp only [Q_inv, M, Matrix.mul_assoc]
        rw [hT_inv_mul, Matrix.mul_one]
      have h2 : C.H⁻¹ * (C.Lᵀ * (1 - Dxy) * C.L) * C.H⁻¹ = (2 : ℝ) • (Xᵀ * G.B * Q_inv * X) := by
        rw [h1]
        simp only [X, Matrix.transpose_mul, hH_inv_symm, P.hT_symm, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_assoc]
      rw [h2]
      have h3 : Q_inv = 1 - P.T * P.T * G.B * Q_inv := eq_sub_of_add_eq hQ_add
      conv_lhs => rw [h3]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, smul_sub, Matrix.mul_assoc]
    have hmid2 : C.H⁻¹ * (C.H * Rᵀ * (A - P.J) * C.L) * C.H⁻¹ = Rᵀ * ((A - P.J) * P.T⁻¹) * X := by
      calc C.H⁻¹ * (C.H * Rᵀ * (A - P.J) * C.L) * C.H⁻¹
          = (C.H⁻¹ * C.H) * Rᵀ * ((A - P.J) * (P.T⁻¹ * P.T) * C.L) * C.H⁻¹ := by
            rw [hT_inv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Rᵀ * ((A - P.J) * P.T⁻¹) * X := by
            rw [hH_inv_mul, Matrix.one_mul]; simp only [X, Matrix.mul_assoc]
    rw [hD_split, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, hsym_E, hmid1, hmid2]
    dsimp only [Err]
    abel
  -- Bound `‖Err v‖₂ ≤ ((1/2) γ₀² + 4 K_B² τ₀² + γ₀ (4 τ₀ K_B + 4 √K_B)) ‖v‖₂`.
  have hAJ_bound : ∀ w : Fin n → ℝ,
      Real.sqrt (dotProduct (((A - P.J) * P.T⁻¹).mulVec w) (((A - P.J) * P.T⁻¹).mulVec w)) ≤
        (4 * τ₀ * K_B + 4 * Real.sqrt K_B) * Real.sqrt (dotProduct w w) := by
    intro w
    have h6a := (nullGraph_to_isometry_eq6a P J_perp hJp hJJp hJpJ G K_B τ₀ hKB hτ₀ hB hT hsmall_T).2 w
    -- Extract the first summand bound from `nullGraph_to_isometry_eq6a` (actually `4 τ₀ K_B + 4 √K_B`
    -- is even simpler: reuse the `u₁ + u₂` bound or note `≤ 4 τ₀ K_B + 4 √K_B + 4 K_B`).
    -- Wait: we only need `≤ 4 τ₀ K_B + 4 √K_B`! Let's prove it directly in 5 lines from `hterm1_eq`.
    have h6a_1 : Real.sqrt (dotProduct (((A - P.J) * P.T⁻¹).mulVec w) (((A - P.J) * P.T⁻¹).mulVec w)) ≤
        (4 * τ₀ * K_B + 4 * Real.sqrt K_B) * Real.sqrt (dotProduct w w) := by
      have hterm1 : (A - P.J) * P.T⁻¹ = -(2 : ℝ) • (P.J * P.T * G.B * Q_inv) + J_perp * G.Z * Q_inv := by
        have hAJ : A - P.J = -(P.J * (1 - Dxy)) + J_perp * Dxw := by
          simp only [A, Matrix.mul_sub, Matrix.mul_one]; abel
        rw [hAJ, h1Dxy, Matrix.add_mul, Matrix.neg_mul]
        simp only [Dxw, Q_inv, M, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, neg_smul]
      rw [hterm1, Matrix.add_mulVec]
      let u₁ : Fin N → ℝ := (-(2 : ℝ) • (P.J * P.T * G.B * Q_inv)).mulVec w
      let u₂ : Fin N → ℝ := (J_perp * G.Z * Q_inv).mulVec w
      have horth : dotProduct u₁ u₂ = 0 := by
        have hu1 : u₁ = P.J.mulVec (-(2 : ℝ) • ((P.T * G.B * Q_inv).mulVec w)) := by
          simp only [u₁, Matrix.smul_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul]
        have hu2 : u₂ = J_perp.mulVec ((G.Z * Q_inv).mulVec w) := by
          simp only [u₂, Matrix.mul_assoc, Matrix.mulVec_mulVec]
        rw [hu1, hu2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          hJpJ, Matrix.zero_mulVec, zero_dotProduct]
      have hpyth : dotProduct (u₁ + u₂) (u₁ + u₂) = dotProduct u₁ u₁ + dotProduct u₂ u₂ := by
        rw [add_dotProduct, dotProduct_add, dotProduct_add, horth, dotProduct_comm u₂ u₁, horth]; ring
      have hu1_le : dotProduct u₁ u₁ ≤ (4 * τ₀ * K_B) ^ 2 * dotProduct w w := by
        have hJ_iso : ∀ u : Fin n → ℝ, dotProduct (P.J.mulVec u) (P.J.mulVec u) = dotProduct u u := fun u ↦ by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, P.hJ, Matrix.one_mulVec]
        have h1 : dotProduct u₁ u₁ = 4 * dotProduct (P.T.mulVec ((G.B * Q_inv).mulVec w))
            (P.T.mulVec ((G.B * Q_inv).mulVec w)) := by
          have hu1' : u₁ = (-2 : ℝ) • P.J.mulVec (P.T.mulVec ((G.B * Q_inv).mulVec w)) := by
            simp only [u₁, Matrix.smul_mulVec, Matrix.mul_assoc, Matrix.mulVec_mulVec]
          rw [hu1', smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hJ_iso]; ring
        rw [h1]
        have h2 := hT ((G.B * Q_inv).mulVec w)
        have h3 : dotProduct ((G.B * Q_inv).mulVec w) ((G.B * Q_inv).mulVec w) ≤ (2 * K_B) ^ 2 * dotProduct w w := by
          have hb1 : dotProduct ((G.B * Q_inv).mulVec w) ((G.B * Q_inv).mulVec w) ≤
              K_B ^ 2 * dotProduct (Q_inv.mulVec w) (Q_inv.mulVec w) := by
            simpa [Matrix.mulVec_mulVec] using hB (Q_inv.mulVec w)
          calc dotProduct ((G.B * Q_inv).mulVec w) ((G.B * Q_inv).mulVec w)
              ≤ K_B ^ 2 * (4 * dotProduct w w) := hb1.trans (mul_le_mul_of_nonneg_left (hQ_bound w) (sq_nonneg K_B))
            _ = (2 * K_B) ^ 2 * dotProduct w w := by ring
        nlinarith [sq_nonneg τ₀]
      have hu2_le : dotProduct u₂ u₂ ≤ (4 * Real.sqrt K_B) ^ 2 * dotProduct w w := by
        have hJp_iso : ∀ u : Fin (N - n) → ℝ, dotProduct (J_perp.mulVec u) (J_perp.mulVec u) = dotProduct u u := fun u ↦ by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hJp, Matrix.one_mulVec]
        have h1 : dotProduct u₂ u₂ = dotProduct (G.Z.mulVec (Q_inv.mulVec w)) (G.Z.mulVec (Q_inv.mulVec w)) := by
          have hu2' : u₂ = J_perp.mulVec (G.Z.mulVec (Q_inv.mulVec w)) := by
            simp only [u₂, Matrix.mul_assoc, Matrix.mulVec_mulVec]
          rw [hu2', hJp_iso]
        rw [h1]
        have hZ_w : dotProduct (G.Z.mulVec (Q_inv.mulVec w)) (G.Z.mulVec (Q_inv.mulVec w)) ≤
            4 * K_B * dotProduct (Q_inv.mulVec w) (Q_inv.mulVec w) := by
          set q := Q_inv.mulVec w
          have hz1 : dotProduct (G.Z.mulVec q) (G.Z.mulVec q) = 4 * dotProduct q (G.B.mulVec q) := by
            have hZ : dotProduct (G.Z.mulVec q) (G.Z.mulVec q) = dotProduct q ((G.Zᵀ * G.Z).mulVec q) := by
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
            have hBT : dotProduct q (G.Bᵀ.mulVec q) = dotProduct q (G.B.mulVec q) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, dotProduct_comm]
            rw [hZ, ← G.hnull, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
              smul_eq_mul, hBT]; ring
          rw [hz1]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) q (G.B.mulVec q)
          have hqq : 0 ≤ dotProduct q q := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
          have hBq := hB q
          have hsq : dotProduct q (G.B.mulVec q) ^ 2 ≤ (K_B * dotProduct q q) ^ 2 := by
            calc dotProduct q (G.B.mulVec q) ^ 2
                ≤ dotProduct q q * dotProduct (G.B.mulVec q) (G.B.mulVec q) := by simpa [dotProduct, sq] using hcs
              _ ≤ dotProduct q q * (K_B ^ 2 * dotProduct q q) := mul_le_mul_of_nonneg_left hBq hqq
              _ = (K_B * dotProduct q q) ^ 2 := by ring
          have hprod : 0 ≤ K_B * dotProduct q q := mul_nonneg hKB hqq
          nlinarith
        have hsq : (4 * Real.sqrt K_B) ^ 2 = 16 * K_B := by rw [mul_pow, Real.sq_sqrt hKB]; ring
        rw [hsq]
        have hQ := hQ_bound w
        nlinarith
      have htot : dotProduct (u₁ + u₂) (u₁ + u₂) ≤
          ((4 * τ₀ * K_B + 4 * Real.sqrt K_B) * Real.sqrt (dotProduct w w)) ^ 2 := by
        have hnn : 0 ≤ dotProduct w w := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
        rw [hpyth, mul_pow, Real.sq_sqrt hnn]
        have hcross : 0 ≤ 2 * (4 * τ₀ * K_B) * (4 * Real.sqrt K_B) := by positivity
        nlinarith
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (4 * τ₀ * K_B + 4 * Real.sqrt K_B) * Real.sqrt (dotProduct w w))]
      exact Real.sqrt_le_sqrt htot
    exact h6a_1
  let K_err : ℝ := (1 / 2 : ℝ) * γ₀ ^ 2 + 4 * K_B ^ 2 * τ₀ ^ 2 + γ₀ * (4 * τ₀ * K_B + 4 * Real.sqrt K_B)
  have hErr_bound : ∀ v : Fin j → ℝ, dotProduct (Err.mulVec v) (Err.mulVec v) ≤ K_err ^ 2 * dotProduct v v := by
    intro v
    have hnorm_le : ‖WithLp.toLp 2 (Err.mulVec v)‖ ≤ K_err * ‖WithLp.toLp 2 v‖ := by
      have hsplit : WithLp.toLp 2 (Err.mulVec v) =
          (1 / 2 : ℝ) • WithLp.toLp 2 ((Rᵀ * R).mulVec v) -
          (2 : ℝ) • WithLp.toLp 2 ((Xᵀ * G.B * (P.T * P.T * G.B * Q_inv) * X).mulVec v) -
          WithLp.toLp 2 ((Rᵀ * ((A - P.J) * P.T⁻¹) * X).mulVec v) := by
        ext k; simp [Err, Matrix.sub_mulVec, Matrix.smul_mulVec]
      rw [hsplit]
      have htri1 := norm_sub_le ((1 / 2 : ℝ) • WithLp.toLp 2 ((Rᵀ * R).mulVec v) -
          (2 : ℝ) • WithLp.toLp 2 ((Xᵀ * G.B * (P.T * P.T * G.B * Q_inv) * X).mulVec v))
        (WithLp.toLp 2 ((Rᵀ * ((A - P.J) * P.T⁻¹) * X).mulVec v))
      have htri2 := norm_sub_le ((1 / 2 : ℝ) • WithLp.toLp 2 ((Rᵀ * R).mulVec v))
        ((2 : ℝ) • WithLp.toLp 2 ((Xᵀ * G.B * (P.T * P.T * G.B * Q_inv) * X).mulVec v))
      have ht1 : ‖WithLp.toLp 2 ((Rᵀ * R).mulVec v)‖ ≤ γ₀ ^ 2 * ‖WithLp.toLp 2 v‖ := by
        have hsq : dotProduct ((Rᵀ * R).mulVec v) ((Rᵀ * R).mulVec v) ≤ (γ₀ ^ 2) ^ 2 * dotProduct v v := by
          calc dotProduct ((Rᵀ * R).mulVec v) ((Rᵀ * R).mulVec v)
              ≤ γ₀ ^ 2 * dotProduct (R.mulVec v) (R.mulVec v) := by simpa [Matrix.mulVec_mulVec] using hRT_bound (R.mulVec v)
            _ ≤ γ₀ ^ 2 * (γ₀ ^ 2 * dotProduct v v) := mul_le_mul_of_nonneg_left (hR_bound v) (sq_nonneg γ₀)
            _ = (γ₀ ^ 2) ^ 2 * dotProduct v v := by ring
        have hsq2 : ‖WithLp.toLp 2 ((Rᵀ * R).mulVec v)‖ ^ 2 ≤ (γ₀ ^ 2 * ‖WithLp.toLp 2 v‖) ^ 2 := by
          rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
        nlinarith [norm_nonneg (WithLp.toLp 2 ((Rᵀ * R).mulVec v)),
          mul_nonneg (sq_nonneg γ₀) (norm_nonneg (WithLp.toLp 2 v))]
      have ht2 : ‖WithLp.toLp 2 ((Xᵀ * G.B * (P.T * P.T * G.B * Q_inv) * X).mulVec v)‖ ≤
          (2 * K_B ^ 2 * τ₀ ^ 2) * ‖WithLp.toLp 2 v‖ := by
        have hsq : dotProduct ((Xᵀ * G.B * (P.T * P.T * G.B * Q_inv) * X).mulVec v)
            ((Xᵀ * G.B * (P.T * P.T * G.B * Q_inv) * X).mulVec v) ≤ (2 * K_B ^ 2 * τ₀ ^ 2) ^ 2 * dotProduct v v := by
          calc dotProduct ((Xᵀ * G.B * (P.T * P.T * G.B * Q_inv) * X).mulVec v)
                ((Xᵀ * G.B * (P.T * P.T * G.B * Q_inv) * X).mulVec v)
              ≤ dotProduct ((G.B * (P.T * P.T * G.B * Q_inv) * X).mulVec v)
                  ((G.B * (P.T * P.T * G.B * Q_inv) * X).mulVec v) := by
                simpa [Matrix.mul_assoc, Matrix.mulVec_mulVec] using
                  hXT_norm ((G.B * (P.T * P.T * G.B * Q_inv) * X).mulVec v)
            _ ≤ K_B ^ 2 * dotProduct ((P.T * (P.T * G.B * Q_inv) * X).mulVec v)
                  ((P.T * (P.T * G.B * Q_inv) * X).mulVec v) := by
                simpa [Matrix.mul_assoc, Matrix.mulVec_mulVec] using hB ((P.T * (P.T * G.B * Q_inv) * X).mulVec v)
            _ ≤ K_B ^ 2 * (τ₀ ^ 2 * dotProduct ((P.T * G.B * Q_inv * X).mulVec v) ((P.T * G.B * Q_inv * X).mulVec v)) := by
                apply mul_le_mul_of_nonneg_left _ (sq_nonneg K_B)
                simpa [Matrix.mul_assoc, Matrix.mulVec_mulVec] using hT ((P.T * G.B * Q_inv * X).mulVec v)
            _ ≤ K_B ^ 2 * (τ₀ ^ 2 * (τ₀ ^ 2 * dotProduct ((G.B * Q_inv * X).mulVec v) ((G.B * Q_inv * X).mulVec v))) := by
                apply mul_le_mul_of_nonneg_left _ (sq_nonneg K_B)
                apply mul_le_mul_of_nonneg_left _ (sq_nonneg τ₀)
                simpa [Matrix.mul_assoc, Matrix.mulVec_mulVec] using hT ((G.B * Q_inv * X).mulVec v)
            _ ≤ K_B ^ 2 * (τ₀ ^ 2 * (τ₀ ^ 2 * (K_B ^ 2 * dotProduct ((Q_inv * X).mulVec v) ((Q_inv * X).mulVec v)))) := by
                apply mul_le_mul_of_nonneg_left _ (sq_nonneg K_B)
                apply mul_le_mul_of_nonneg_left _ (sq_nonneg τ₀)
                apply mul_le_mul_of_nonneg_left _ (sq_nonneg τ₀)
                simpa [Matrix.mul_assoc, Matrix.mulVec_mulVec] using hB ((Q_inv * X).mulVec v)
            _ ≤ K_B ^ 2 * (τ₀ ^ 2 * (τ₀ ^ 2 * (K_B ^ 2 * (4 * dotProduct (X.mulVec v) (X.mulVec v))))) := by
                apply mul_le_mul_of_nonneg_left _ (sq_nonneg K_B)
                apply mul_le_mul_of_nonneg_left _ (sq_nonneg τ₀)
                apply mul_le_mul_of_nonneg_left _ (sq_nonneg τ₀)
                apply mul_le_mul_of_nonneg_left _ (sq_nonneg K_B)
                simpa [Matrix.mulVec_mulVec] using hQ_bound (X.mulVec v)
            _ = (2 * K_B ^ 2 * τ₀ ^ 2) ^ 2 * dotProduct v v := by rw [hX_norm v]; ring
        have hsq2 : ‖WithLp.toLp 2 ((Xᵀ * G.B * (P.T * P.T * G.B * Q_inv) * X).mulVec v)‖ ^ 2 ≤
            (2 * K_B ^ 2 * τ₀ ^ 2 * ‖WithLp.toLp 2 v‖) ^ 2 := by
          rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
        nlinarith [norm_nonneg (WithLp.toLp 2 ((Xᵀ * G.B * (P.T * P.T * G.B * Q_inv) * X).mulVec v)),
          (by positivity : 0 ≤ 2 * K_B ^ 2 * τ₀ ^ 2 * ‖WithLp.toLp 2 v‖)]
      have ht3 : ‖WithLp.toLp 2 ((Rᵀ * ((A - P.J) * P.T⁻¹) * X).mulVec v)‖ ≤
          γ₀ * (4 * τ₀ * K_B + 4 * Real.sqrt K_B) * ‖WithLp.toLp 2 v‖ := by
        have h1 : dotProduct ((Rᵀ * ((A - P.J) * P.T⁻¹) * X).mulVec v) ((Rᵀ * ((A - P.J) * P.T⁻¹) * X).mulVec v) ≤
            γ₀ ^ 2 * dotProduct ((((A - P.J) * P.T⁻¹) * X).mulVec v) ((((A - P.J) * P.T⁻¹) * X).mulVec v) := by
          simpa [Matrix.mul_assoc, Matrix.mulVec_mulVec] using hRT_bound ((((A - P.J) * P.T⁻¹) * X).mulVec v)
        have h2 := hAJ_bound (X.mulVec v)
        rw [hX_norm v] at h2
        have h2_sq : dotProduct ((((A - P.J) * P.T⁻¹) * X).mulVec v) ((((A - P.J) * P.T⁻¹) * X).mulVec v) ≤
            (4 * τ₀ * K_B + 4 * Real.sqrt K_B) ^ 2 * dotProduct v v := by
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
          have hnn1 : 0 ≤ dotProduct (((A - P.J) * P.T⁻¹).mulVec (X.mulVec v))
              (((A - P.J) * P.T⁻¹).mulVec (X.mulVec v)) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
          have hnn2 : 0 ≤ dotProduct v v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
          rw [mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2] at hsq
          simpa [Matrix.mulVec_mulVec] using hsq
        have hsq : dotProduct ((Rᵀ * ((A - P.J) * P.T⁻¹) * X).mulVec v) ((Rᵀ * ((A - P.J) * P.T⁻¹) * X).mulVec v) ≤
            (γ₀ * (4 * τ₀ * K_B + 4 * Real.sqrt K_B)) ^ 2 * dotProduct v v := by
          calc dotProduct ((Rᵀ * ((A - P.J) * P.T⁻¹) * X).mulVec v) ((Rᵀ * ((A - P.J) * P.T⁻¹) * X).mulVec v)
              ≤ γ₀ ^ 2 * ((4 * τ₀ * K_B + 4 * Real.sqrt K_B) ^ 2 * dotProduct v v) :=
                h1.trans (mul_le_mul_of_nonneg_left h2_sq (sq_nonneg γ₀))
            _ = (γ₀ * (4 * τ₀ * K_B + 4 * Real.sqrt K_B)) ^ 2 * dotProduct v v := by ring
        have hsq2 : ‖WithLp.toLp 2 ((Rᵀ * ((A - P.J) * P.T⁻¹) * X).mulVec v)‖ ^ 2 ≤
            (γ₀ * (4 * τ₀ * K_B + 4 * Real.sqrt K_B) * ‖WithLp.toLp 2 v‖) ^ 2 := by
          rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
        nlinarith [norm_nonneg (WithLp.toLp 2 ((Rᵀ * ((A - P.J) * P.T⁻¹) * X).mulVec v)),
          (by positivity : 0 ≤ γ₀ * (4 * τ₀ * K_B + 4 * Real.sqrt K_B) * ‖WithLp.toLp 2 v‖)]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri2
      dsimp only [K_err]
      linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
  -- Neumann perturbation: `(C.H⁻¹ * D * C.H⁻¹) * C_E = W * (1 + W⁻¹ * Err * C_E)`.
  have hW_mul_inv : W * W⁻¹ = 1 :=
    Matrix.mul_nonsing_inv W ((Matrix.isUnit_iff_isUnit_det _).mp hW_unit)
  let N_mat : Matrix (Fin j) (Fin j) ℝ := W⁻¹ * Err * C_E
  have hN_bound : ∀ v : Fin j → ℝ, dotProduct (N_mat.mulVec v) (N_mat.mulVec v) ≤ (1 / 2 : ℝ) ^ 2 * dotProduct v v := by
    intro v
    have h1 : dotProduct (N_mat.mulVec v) (N_mat.mulVec v) ≤
        Cinv ^ 2 * dotProduct ((Err * C_E).mulVec v) ((Err * C_E).mulVec v) := by
      simpa [N_mat, Matrix.mul_assoc, Matrix.mulVec_mulVec] using hW_inv_bound ((Err * C_E).mulVec v)
    have h2 : dotProduct ((Err * C_E).mulVec v) ((Err * C_E).mulVec v) ≤
        K_err ^ 2 * dotProduct (C_E.mulVec v) (C_E.mulVec v) := by
      simpa [Matrix.mulVec_mulVec] using hErr_bound (C_E.mulVec v)
    have h3 : dotProduct (N_mat.mulVec v) (N_mat.mulVec v) ≤ (K_err * Cinv) ^ 2 * dotProduct v v := by
      calc dotProduct (N_mat.mulVec v) (N_mat.mulVec v)
          ≤ Cinv ^ 2 * (K_err ^ 2 * dotProduct v v) :=
            h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left (hCE_bound v) (sq_nonneg K_err))) (sq_nonneg Cinv))
        _ = (K_err * Cinv) ^ 2 * dotProduct v v := by ring
    have hnn_kc : 0 ≤ K_err * Cinv := by positivity
    have hle_kc : K_err * Cinv ≤ 1 / 2 := hsmall_err
    exact h3.trans (mul_le_mul_of_nonneg_right (by nlinarith) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
  obtain ⟨h1N_unit, h1N_inv_bound⟩ := matrix_neumann_inv_bound N_mat hN_bound
  have h1N_mul_inv : (1 + N_mat) * (1 + N_mat)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (1 + N_mat) ((Matrix.isUnit_iff_isUnit_det _).mp h1N_unit)
  have hfac : (C.H⁻¹ * D * C.H⁻¹) * C_E = W * (1 + N_mat) := by
    rw [hHDH_eq, Matrix.add_mul, Matrix.add_mul, hE_CE, Matrix.smul_mul]
    change W + Err * C_E = W * (1 + W⁻¹ * Err * C_E)
    rw [Matrix.mul_add, Matrix.mul_one]
    simp only [← Matrix.mul_assoc, hW_mul_inv, Matrix.one_mul]
  -- Explicit inverse of `D`: `D_inv := C.H⁻¹ * C_E * (1 + N_mat)⁻¹ * W⁻¹ * C.H⁻¹`.
  let D_inv : Matrix (Fin j) (Fin j) ℝ := C.H⁻¹ * C_E * (1 + N_mat)⁻¹ * W⁻¹ * C.H⁻¹
  have hD_mul_Dinv : D * D_inv = 1 := by
    have h1 : (C.H⁻¹ * D * C.H⁻¹) * (C_E * (1 + N_mat)⁻¹ * W⁻¹) = 1 := by
      calc (C.H⁻¹ * D * C.H⁻¹) * (C_E * (1 + N_mat)⁻¹ * W⁻¹)
          = ((C.H⁻¹ * D * C.H⁻¹) * C_E) * ((1 + N_mat)⁻¹ * W⁻¹) := by simp only [Matrix.mul_assoc]
        _ = W * ((1 + N_mat) * (1 + N_mat)⁻¹) * W⁻¹ := by rw [hfac]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h1N_mul_inv, Matrix.mul_one, hW_mul_inv]
    calc D * D_inv
        = C.H * ((C.H⁻¹ * D * C.H⁻¹) * (C_E * (1 + N_mat)⁻¹ * W⁻¹)) * C.H⁻¹ := by
          simp only [D_inv, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc C.H C.H⁻¹, hH_mul_inv, Matrix.one_mul]
      _ = 1 := by rw [h1, Matrix.mul_one, hH_mul_inv]
  have hD_unit : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr <| isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have hdet1 := congrArg Matrix.det hD_mul_Dinv
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hdet1
    exact zero_ne_one hdet1
  have hDinv_eq : D⁻¹ = D_inv := by
    have hleft := Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det _).mp hD_unit)
    calc D⁻¹ = D⁻¹ * (D * D_inv) := by rw [hD_mul_Dinv, Matrix.mul_one]
      _ = (D⁻¹ * D) * D_inv := by rw [Matrix.mul_assoc]
      _ = D_inv := by rw [hleft, Matrix.one_mul]
  refine ⟨hD_unit, fun v ↦ ?_⟩
  have hHDinvH : C.H * D⁻¹ * C.H = C_E * (1 + N_mat)⁻¹ * W⁻¹ := by
    rw [hDinv_eq]
    simp only [D_inv, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc C.H C.H⁻¹, hH_mul_inv, Matrix.one_mul, hH_inv_mul, Matrix.mul_one]
  rw [hHDinvH]
  calc dotProduct ((C_E * (1 + N_mat)⁻¹ * W⁻¹).mulVec v) ((C_E * (1 + N_mat)⁻¹ * W⁻¹).mulVec v)
      ≤ dotProduct (((1 + N_mat)⁻¹ * W⁻¹).mulVec v) (((1 + N_mat)⁻¹ * W⁻¹).mulVec v) := by
        simpa [Matrix.mul_assoc, Matrix.mulVec_mulVec] using hCE_bound (((1 + N_mat)⁻¹ * W⁻¹).mulVec v)
    _ ≤ 4 * dotProduct (W⁻¹.mulVec v) (W⁻¹.mulVec v) := by
        simpa [Matrix.mulVec_mulVec] using h1N_inv_bound (W⁻¹.mulVec v)
    _ ≤ 4 * (Cinv ^ 2 * dotProduct v v) := mul_le_mul_of_nonneg_left (hW_inv_bound v) (by norm_num)
    _ = (2 * Cinv) ^ 2 * dotProduct v v := by ring

/-- Completeness of orthonormal complement: if `Jᵀ J = 1`, `J_perpᵀ J_perp = 1`, `Jᵀ J_perp = 0`,
`J_perpᵀ J = 0` with `n < N`, then `J * Jᵀ + J_perp * J_perpᵀ = 1`. -/
lemma ortho_compl_sum_proj {n N : ℕ} (hcodim : n < N)
    (J : Matrix (Fin N) (Fin n) ℝ) (J_perp : Matrix (Fin N) (Fin (N - n)) ℝ)
    (hJ : Jᵀ * J = 1) (hJp : J_perpᵀ * J_perp = 1)
    (hJJp : Jᵀ * J_perp = 0) (hJpJ : J_perpᵀ * J = 0) :
    J * Jᵀ + J_perp * J_perpᵀ = 1 := by
  let e : Fin N ≃ Fin n ⊕ Fin (N - n) :=
    (finCongr (Nat.add_sub_of_le hcodim.le).symm).trans finSumFinEquiv.symm
  let Q : Matrix (Fin N) (Fin N) ℝ := fun r c ↦
    match e c with
    | Sum.inl i => J r i
    | Sum.inr j => J_perp r j
  have hQTQ : Qᵀ * Q = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ r : Fin N, Qᵀ a r * Q r b = ∑ r : Fin N, Q r a * Q r b := rfl
    rw [hsum]
    cases ha : e a with
    | inl i =>
      cases hb : e b with
      | inl i' =>
        have h1 : ∑ r : Fin N, Q r a * Q r b = (Jᵀ * J) i i' := by
          simp [Q, ha, hb, Matrix.mul_apply]
        rw [h1, hJ, Matrix.one_apply]
        have hiff : i = i' ↔ a = b := by
          constructor
          · intro h; subst h; exact e.injective (by rw [ha, hb])
          · intro h; subst h; rw [ha] at hb; exact Sum.inl.inj hb
        by_cases h : i = i'
        · simp [h, hiff.mp h]
        · have hab : a ≠ b := fun hab ↦ h (hiff.mpr hab)
          simp [h, hab]
      | inr j' =>
        have h1 : ∑ r : Fin N, Q r a * Q r b = (Jᵀ * J_perp) i j' := by
          simp [Q, ha, hb, Matrix.mul_apply]
        have hne : a ≠ b := fun h ↦ by subst h; rw [ha] at hb; cases hb
        rw [h1, hJJp]; simp [hne]
    | inr j =>
      cases hb : e b with
      | inl i' =>
        have h1 : ∑ r : Fin N, Q r a * Q r b = (J_perpᵀ * J) j i' := by
          simp [Q, ha, hb, Matrix.mul_apply]
        have hne : a ≠ b := fun h ↦ by subst h; rw [ha] at hb; cases hb
        rw [h1, hJpJ]; simp [hne]
      | inr j' =>
        have h1 : ∑ r : Fin N, Q r a * Q r b = (J_perpᵀ * J_perp) j j' := by
          simp [Q, ha, hb, Matrix.mul_apply]
        rw [h1, hJp, Matrix.one_apply]
        have hiff : j = j' ↔ a = b := by
          constructor
          · intro h; subst h; exact e.injective (by rw [ha, hb])
          · intro h; subst h; rw [ha] at hb; exact Sum.inr.inj hb
        by_cases h : j = j'
        · simp [h, hiff.mp h]
        · have hab : a ≠ b := fun hab ↦ h (hiff.mpr hab)
          simp [h, hab]
  have hQ_unit : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr <| isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have hdet := congrArg Matrix.det hQTQ
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at hdet
    exact zero_ne_one hdet
  have hQinv : Q⁻¹ = Qᵀ := by
    have h1 := Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ_unit)
    calc Q⁻¹ = (Qᵀ * Q) * Q⁻¹ := by rw [hQTQ, Matrix.one_mul]
      _ = Qᵀ * (Q * Q⁻¹) := by rw [Matrix.mul_assoc]
      _ = Qᵀ := by rw [h1, Matrix.mul_one]
  have hQQT : Q * Qᵀ = 1 := by
    rw [← hQinv]
    exact Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ_unit)
  ext r s
  have h1 := congrFun (congrFun hQQT r) s
  rw [Matrix.mul_apply] at h1
  have h2 : ∑ c : Fin N, Q r c * Qᵀ c s =
      ∑ x : Fin n ⊕ Fin (N - n), Q r (e.symm x) * Q s (e.symm x) := by
    refine Fintype.sum_equiv e _ _ fun c ↦ ?_
    simp [Matrix.transpose_apply]
  rw [h2, Fintype.sum_sum_type] at h1
  have hL : ∑ i : Fin n, Q r (e.symm (Sum.inl i)) * Q s (e.symm (Sum.inl i)) = (J * Jᵀ) r s := by
    simp [Q, Matrix.mul_apply]
  have hR : ∑ j : Fin (N - n), Q r (e.symm (Sum.inr j)) * Q s (e.symm (Sum.inr j)) = (J_perp * J_perpᵀ) r s := by
    simp [Q, Matrix.mul_apply]
  rw [Matrix.add_apply, ← hL, ← hR]
  exact h1

/-- **Step 8.4b (B1)**: Chart coordinate map from `QSpace n N` to physical source `𝔼 n`. -/
def chartQToX {n N : ℕ} (c : EuclideanSpace ℝ (Fin n)) (P : PolarData n N) (ρ : ℝ)
    (p : QSpace n N) : EuclideanSpace ℝ (Fin n) :=
  c + ρ • WithLp.toLp 2 (P.T⁻¹.mulVec (p.1 + (P.T * P.T).mulVec p.2.1))

/-- **Step 8.4b (B1)**: Chart coordinate map from `QSpace n N` to physical target `𝔼 N`. -/
def chartQToY {n N : ℕ} (y₀ : EuclideanSpace ℝ (Fin N)) (P : PolarData n N)
    (J_perp : Matrix (Fin N) (Fin (N - n)) ℝ) (ρ : ℝ) (p : QSpace n N) :
    EuclideanSpace ℝ (Fin N) :=
  y₀ + ρ • WithLp.toLp 2 ((P.J * P.T⁻¹).mulVec (p.1 - (P.T * P.T).mulVec p.2.1) + J_perp.mulVec p.2.2)

/-- Inverse chart coordinate map from `(𝔼 n × 𝔼 N)` to `QSpace n N`. -/
def chartPhysToQ {n N : ℕ} (c : EuclideanSpace ℝ (Fin n)) (y₀ : EuclideanSpace ℝ (Fin N))
    (P : PolarData n N) (J_perp : Matrix (Fin N) (Fin (N - n)) ℝ) (ρ : ℝ)
    (xy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N)) : QSpace n N :=
  let dx := (xy.1 - c).ofLp
  let dy := (xy.2 - y₀).ofLp
  ((1 / (2 * ρ)) • P.T.mulVec (dx + P.Jᵀ.mulVec dy),
   (1 / (2 * ρ)) • P.T⁻¹.mulVec (dx - P.Jᵀ.mulVec dy),
   (1 / ρ) • J_perpᵀ.mulVec dy)

/-- Exact `QForm` distance identity for `chartQToX` and `chartQToY`:
`‖x₁ - x₂‖² - ‖y₁ - y₂‖² = ρ² * QForm (p₁ - p₂)`. -/
lemma chartQToPhys_dist_sq {n N : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (y₀ : EuclideanSpace ℝ (Fin N))
    (P : PolarData n N) (J_perp : Matrix (Fin N) (Fin (N - n)) ℝ)
    (hJp : J_perpᵀ * J_perp = 1) (hJJp : P.Jᵀ * J_perp = 0)
    (ρ : ℝ) (p₁ p₂ : QSpace n N) :
    ‖chartQToX c P ρ p₁ - chartQToX c P ρ p₂‖ ^ 2 -
      ‖chartQToY y₀ P J_perp ρ p₁ - chartQToY y₀ P J_perp ρ p₂‖ ^ 2 =
      ρ ^ 2 * QForm (p₁ - p₂) := by
  have hT_unit : IsUnit P.T := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv; by_contra hne
    have hpos := P.hT_pos (u - v) (sub_ne_zero.mpr hne)
    rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hT_mul_inv : P.T * P.T⁻¹ = 1 :=
    Matrix.mul_nonsing_inv P.T ((Matrix.isUnit_iff_isUnit_det _).mp hT_unit)
  have hT_inv_mul : P.T⁻¹ * P.T = 1 :=
    Matrix.nonsing_inv_mul P.T ((Matrix.isUnit_iff_isUnit_det _).mp hT_unit)
  have hT_inv_symm : (P.T⁻¹)ᵀ = P.T⁻¹ := by rw [Matrix.transpose_nonsing_inv, P.hT_symm]
  let du : Fin n → ℝ := p₁.1 - p₂.1
  let dv : Fin n → ℝ := p₁.2.1 - p₂.2.1
  let dw : Fin (N - n) → ℝ := p₁.2.2 - p₂.2.2
  have hdx : chartQToX c P ρ p₁ - chartQToX c P ρ p₂ =
      ρ • WithLp.toLp 2 (P.T⁻¹.mulVec du + P.T.mulVec dv) := by
    ext k
    simp only [chartQToX, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      add_sub_add_left_eq_sub, ← mul_sub]
    congr 1
    have hlin : P.T⁻¹.mulVec (p₁.1 + (P.T * P.T).mulVec p₁.2.1) -
        P.T⁻¹.mulVec (p₂.1 + (P.T * P.T).mulVec p₂.2.1) =
        P.T⁻¹.mulVec du + P.T.mulVec dv := by
      rw [← Matrix.mulVec_sub]
      have : (p₁.1 + (P.T * P.T).mulVec p₁.2.1) - (p₂.1 + (P.T * P.T).mulVec p₂.2.1) =
          du + (P.T * P.T).mulVec dv := by
        dsimp only [du, dv]; rw [Matrix.mulVec_sub]; abel
      rw [this, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hT_inv_mul, Matrix.one_mul]
    exact congrFun hlin k
  have hdy : chartQToY y₀ P J_perp ρ p₁ - chartQToY y₀ P J_perp ρ p₂ =
      ρ • WithLp.toLp 2 (P.J.mulVec (P.T⁻¹.mulVec du - P.T.mulVec dv) + J_perp.mulVec dw) := by
    ext k
    simp only [chartQToY, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      add_sub_add_left_eq_sub, ← mul_sub]
    congr 1
    have hlin : ((P.J * P.T⁻¹).mulVec (p₁.1 - (P.T * P.T).mulVec p₁.2.1) + J_perp.mulVec p₁.2.2) -
        ((P.J * P.T⁻¹).mulVec (p₂.1 - (P.T * P.T).mulVec p₂.2.1) + J_perp.mulVec p₂.2.2) =
        P.J.mulVec (P.T⁻¹.mulVec du - P.T.mulVec dv) + J_perp.mulVec dw := by
      have h1 : (P.J * P.T⁻¹).mulVec (p₁.1 - (P.T * P.T).mulVec p₁.2.1) -
          (P.J * P.T⁻¹).mulVec (p₂.1 - (P.T * P.T).mulVec p₂.2.1) =
          P.J.mulVec (P.T⁻¹.mulVec du - P.T.mulVec dv) := by
        rw [← Matrix.mulVec_sub]
        have : (p₁.1 - (P.T * P.T).mulVec p₁.2.1) - (p₂.1 - (P.T * P.T).mulVec p₂.2.1) =
            du - (P.T * P.T).mulVec dv := by
          dsimp only [du, dv]; rw [Matrix.mulVec_sub]; abel
        rw [this, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
          ← Matrix.mul_assoc, hT_inv_mul, Matrix.one_mul]
      have h2 : J_perp.mulVec p₁.2.2 - J_perp.mulVec p₂.2.2 = J_perp.mulVec dw :=
        (Matrix.mulVec_sub J_perp p₁.2.2 p₂.2.2).symm
      rw [← h1, ← h2]; abel
    exact congrFun hlin k
  rw [hdx, hdy, norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
  have hsq_x : ‖WithLp.toLp 2 (P.T⁻¹.mulVec du + P.T.mulVec dv)‖ ^ 2 =
      dotProduct (P.T⁻¹.mulVec du) (P.T⁻¹.mulVec du) + 2 * dotProduct du dv +
      dotProduct (P.T.mulVec dv) (P.T.mulVec dv) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hdot : ∑ k : Fin n, ‖(P.T⁻¹.mulVec du + P.T.mulVec dv) k‖ ^ 2 =
        dotProduct (P.T⁻¹.mulVec du + P.T.mulVec dv) (P.T⁻¹.mulVec du + P.T.mulVec dv) := by
      simp [dotProduct, Real.norm_eq_abs, sq]
    rw [hdot, add_dotProduct, dotProduct_add, dotProduct_add]
    have hcross : dotProduct (P.T⁻¹.mulVec du) (P.T.mulVec dv) = dotProduct du dv := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, P.hT_symm,
        Matrix.mulVec_mulVec, hT_mul_inv, Matrix.one_mulVec]
    rw [dotProduct_comm (P.T.mulVec dv) (P.T⁻¹.mulVec du), hcross]
    ring
  have hsq_y : ‖WithLp.toLp 2 (P.J.mulVec (P.T⁻¹.mulVec du - P.T.mulVec dv) + J_perp.mulVec dw)‖ ^ 2 =
      dotProduct (P.T⁻¹.mulVec du) (P.T⁻¹.mulVec du) - 2 * dotProduct du dv +
      dotProduct (P.T.mulVec dv) (P.T.mulVec dv) + dotProduct dw dw := by
    rw [EuclideanSpace.norm_sq_eq]
    have hdot : ∑ k : Fin N, ‖(P.J.mulVec (P.T⁻¹.mulVec du - P.T.mulVec dv) + J_perp.mulVec dw) k‖ ^ 2 =
        dotProduct (P.J.mulVec (P.T⁻¹.mulVec du - P.T.mulVec dv) + J_perp.mulVec dw)
          (P.J.mulVec (P.T⁻¹.mulVec du - P.T.mulVec dv) + J_perp.mulVec dw) := by
      simp [dotProduct, Real.norm_eq_abs, sq]
    rw [hdot, add_dotProduct, dotProduct_add, dotProduct_add]
    have hJ_iso : ∀ u : Fin n → ℝ, dotProduct (P.J.mulVec u) (P.J.mulVec u) = dotProduct u u := fun u ↦ by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, P.hJ, Matrix.one_mulVec]
    have hJp_iso : dotProduct (J_perp.mulVec dw) (J_perp.mulVec dw) = dotProduct dw dw := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hJp, Matrix.one_mulVec]
    have horth : dotProduct (P.J.mulVec (P.T⁻¹.mulVec du - P.T.mulVec dv)) (J_perp.mulVec dw) = 0 := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hJJp, Matrix.zero_mulVec, zero_dotProduct]
    rw [hJ_iso, hJp_iso, horth, dotProduct_comm (J_perp.mulVec dw), horth]
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
    have hcross : dotProduct (P.T⁻¹.mulVec du) (P.T.mulVec dv) = dotProduct du dv := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, P.hT_symm,
        Matrix.mulVec_mulVec, hT_mul_inv, Matrix.one_mulVec]
    rw [dotProduct_comm (P.T.mulVec dv) (P.T⁻¹.mulVec du), hcross]
    ring
  rw [hsq_x, hsq_y]
  unfold QForm
  change ρ ^ 2 * (dotProduct (P.T⁻¹.mulVec du) (P.T⁻¹.mulVec du) + 2 * dotProduct du dv +
      dotProduct (P.T.mulVec dv) (P.T.mulVec dv)) -
    ρ ^ 2 * (dotProduct (P.T⁻¹.mulVec du) (P.T⁻¹.mulVec du) - 2 * dotProduct du dv +
      dotProduct (P.T.mulVec dv) (P.T.mulVec dv) + dotProduct dw dw) =
    ρ ^ 2 * (4 * dotProduct du dv - dotProduct dw dw)
  ring

/-- `chartPhysToQ` is a left inverse of `p ↦ (chartQToX p, chartQToY p)`. -/
lemma chartQToPhys_left_inv {n N : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (y₀ : EuclideanSpace ℝ (Fin N))
    (P : PolarData n N) (J_perp : Matrix (Fin N) (Fin (N - n)) ℝ)
    (hJp : J_perpᵀ * J_perp = 1) (hJJp : P.Jᵀ * J_perp = 0) (hJpJ : J_perpᵀ * P.J = 0)
    (ρ : ℝ) (hρ : ρ ≠ 0) (p : QSpace n N) :
    chartPhysToQ c y₀ P J_perp ρ (chartQToX c P ρ p, chartQToY y₀ P J_perp ρ p) = p := by
  have hT_unit : IsUnit P.T := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv; by_contra hne
    have hpos := P.hT_pos (u - v) (sub_ne_zero.mpr hne)
    rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hT_mul_inv : P.T * P.T⁻¹ = 1 :=
    Matrix.mul_nonsing_inv P.T ((Matrix.isUnit_iff_isUnit_det _).mp hT_unit)
  have hT_inv_mul : P.T⁻¹ * P.T = 1 :=
    Matrix.nonsing_inv_mul P.T ((Matrix.isUnit_iff_isUnit_det _).mp hT_unit)
  dsimp only [chartPhysToQ, chartQToX, chartQToY]
  have hdx : (c + ρ • WithLp.toLp 2 (P.T⁻¹.mulVec (p.1 + (P.T * P.T).mulVec p.2.1)) - c).ofLp =
      ρ • P.T⁻¹.mulVec (p.1 + (P.T * P.T).mulVec p.2.1) := by
    ext k; simp
  have hdy : (y₀ + ρ • WithLp.toLp 2 ((P.J * P.T⁻¹).mulVec (p.1 - (P.T * P.T).mulVec p.2.1) + J_perp.mulVec p.2.2) - y₀).ofLp =
      ρ • ((P.J * P.T⁻¹).mulVec (p.1 - (P.T * P.T).mulVec p.2.1) + J_perp.mulVec p.2.2) := by
    ext k; simp; ring
  rw [hdx, hdy]
  have hJTdy : P.Jᵀ.mulVec (ρ • ((P.J * P.T⁻¹).mulVec (p.1 - (P.T * P.T).mulVec p.2.1) + J_perp.mulVec p.2.2)) =
      ρ • P.T⁻¹.mulVec (p.1 - (P.T * P.T).mulVec p.2.1) := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      P.hJ, Matrix.one_mul, Matrix.mulVec_mulVec, hJJp, Matrix.zero_mulVec, add_zero]
  have hJpTdy : J_perpᵀ.mulVec (ρ • ((P.J * P.T⁻¹).mulVec (p.1 - (P.T * P.T).mulVec p.2.1) + J_perp.mulVec p.2.2)) =
      ρ • p.2.2 := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      hJpJ, Matrix.zero_mul, Matrix.zero_mulVec, zero_add, Matrix.mulVec_mulVec, hJp, Matrix.one_mulVec]
  rw [hJTdy, hJpTdy]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext k
    rw [← smul_add, ← Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hT_mul_inv,
      Matrix.one_mulVec, smul_smul]
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [hρ]; ring
  · ext k
    rw [← smul_sub, ← Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    have hsub : p.1 + (P.T * P.T).mulVec p.2.1 - (p.1 - (P.T * P.T).mulVec p.2.1) =
        (2 : ℝ) • (P.T * P.T).mulVec p.2.1 := by ext r; simp; ring
    have hTinv2 : P.T⁻¹ * P.T⁻¹ * (P.T * P.T) = 1 := by
      rw [Matrix.mul_assoc P.T⁻¹, ← Matrix.mul_assoc P.T⁻¹ P.T, hT_inv_mul, Matrix.one_mul, hT_inv_mul]
    rw [hsub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hTinv2, Matrix.one_mulVec, smul_smul, smul_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hρ]
  · ext k
    rw [smul_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hρ]

/-- `chartPhysToQ` is a right inverse of `p ↦ (chartQToX p, chartQToY p)`. -/
lemma chartQToPhys_right_inv {n N : ℕ} (hcodim : n < N)
    (c : EuclideanSpace ℝ (Fin n)) (y₀ : EuclideanSpace ℝ (Fin N))
    (P : PolarData n N) (J_perp : Matrix (Fin N) (Fin (N - n)) ℝ)
    (hJp : J_perpᵀ * J_perp = 1) (hJJp : P.Jᵀ * J_perp = 0) (hJpJ : J_perpᵀ * P.J = 0)
    (ρ : ℝ) (hρ : ρ ≠ 0) (xy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N)) :
    (chartQToX c P ρ (chartPhysToQ c y₀ P J_perp ρ xy),
     chartQToY y₀ P J_perp ρ (chartPhysToQ c y₀ P J_perp ρ xy)) = xy := by
  have hT_unit : IsUnit P.T := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv; by_contra hne
    have hpos := P.hT_pos (u - v) (sub_ne_zero.mpr hne)
    rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hT_mul_inv : P.T * P.T⁻¹ = 1 :=
    Matrix.mul_nonsing_inv P.T ((Matrix.isUnit_iff_isUnit_det _).mp hT_unit)
  have hT_inv_mul : P.T⁻¹ * P.T = 1 :=
    Matrix.nonsing_inv_mul P.T ((Matrix.isUnit_iff_isUnit_det _).mp hT_unit)
  have hcompl := ortho_compl_sum_proj hcodim P.J J_perp P.hJ hJp hJJp hJpJ
  dsimp only [chartPhysToQ, chartQToX, chartQToY]
  have hTT_v : (P.T * P.T).mulVec ((1 / (2 * ρ)) • P.T⁻¹.mulVec ((xy.1 - c).ofLp - P.Jᵀ.mulVec (xy.2 - y₀).ofLp)) =
      (1 / (2 * ρ)) • P.T.mulVec ((xy.1 - c).ofLp - P.Jᵀ.mulVec (xy.2 - y₀).ofLp) := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc, hT_mul_inv, Matrix.mul_one]
  refine Prod.ext ?_ ?_
  · ext k
    rw [hTT_v, ← smul_add, ← Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      hT_inv_mul, Matrix.one_mulVec]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [hρ]; ring
  · ext k
    rw [hTT_v, ← smul_sub, ← Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, hT_inv_mul, Matrix.mul_one, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    have hsub : ((xy.1 - c).ofLp + P.Jᵀ.mulVec (xy.2 - y₀).ofLp) -
        ((xy.1 - c).ofLp - P.Jᵀ.mulVec (xy.2 - y₀).ofLp) =
        (2 : ℝ) • P.Jᵀ.mulVec (xy.2 - y₀).ofLp := by ext r; simp; ring
    rw [hsub, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    have hsum : (1 / (2 * ρ)) • (2 : ℝ) • (P.J * P.Jᵀ).mulVec (xy.2 - y₀).ofLp +
        (1 / ρ) • (J_perp * J_perpᵀ).mulVec (xy.2 - y₀).ofLp =
        (1 / ρ) • (xy.2 - y₀).ofLp := by
      have h1 : (1 / (2 * ρ)) • (2 : ℝ) • (P.J * P.Jᵀ).mulVec (xy.2 - y₀).ofLp =
          (1 / ρ) • (P.J * P.Jᵀ).mulVec (xy.2 - y₀).ofLp := by
        rw [smul_smul]; congr 1; field_simp [hρ]
      rw [h1, ← smul_add, ← Matrix.add_mulVec, hcompl, Matrix.one_mulVec]
    rw [hsum]
    simp only [PiLp.add_apply, PiLp.smul_apply, Pi.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp [hρ]; ring

/-- Affine isometric map `𝔼 n →ᵃ[ℝ] 𝔼 N` associated to a `NullGraph n N` `G` in chart
`(c, y₀, P, J_perp, ρ)` when `‖P.T * G.B * P.T‖ ≤ 1 / 2`. -/
noncomputable def nullGraphAff {n N : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (y₀ : EuclideanSpace ℝ (Fin N))
    (P : PolarData n N) (J_perp : Matrix (Fin N) (Fin (N - n)) ℝ) (ρ : ℝ)
    (G : NullGraph n N) : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N) :=
  let M : Matrix (Fin n) (Fin n) ℝ := P.T * G.B * P.T
  let Dxy : Matrix (Fin n) (Fin n) ℝ := (1 - M) * (1 + M)⁻¹
  let Dxw : Matrix (Fin (N - n)) (Fin n) ℝ := (G.Z * P.T) * (1 + M)⁻¹
  let A : Matrix (Fin N) (Fin n) ℝ := P.J * Dxy + J_perp * Dxw
  let x₀ : EuclideanSpace ℝ (Fin n) := chartQToX c P ρ (0, G.b, G.e)
  let y₁ : EuclideanSpace ℝ (Fin N) := chartQToY y₀ P J_perp ρ (0, G.b, G.e)
  { toFun := fun x ↦ y₁ + Matrix.toEuclideanLin A (x - x₀)
    linear := Matrix.toEuclideanLin A
    map_vadd' := fun p v ↦ by
      simp only [vadd_eq_add, add_sub_assoc, map_add]
      abel }

/-- `nullGraphAff` is an exact `Isometry` and agrees with `chartQToY` on `chartQToX '' G`. -/
lemma nullGraphAff_isometry_and_graph {n N : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (y₀ : EuclideanSpace ℝ (Fin N))
    (P : PolarData n N) (J_perp : Matrix (Fin N) (Fin (N - n)) ℝ)
    (hJp : J_perpᵀ * J_perp = 1) (hJJp : P.Jᵀ * J_perp = 0) (hJpJ : J_perpᵀ * P.J = 0)
    (ρ : ℝ) (G : NullGraph n N)
    (K_B τ₀ : ℝ) (hKB : 0 ≤ K_B) (hτ₀ : 0 ≤ τ₀)
    (hB : ∀ v : Fin n → ℝ, dotProduct (G.B.mulVec v) (G.B.mulVec v) ≤ K_B ^ 2 * dotProduct v v)
    (hT : ∀ v : Fin n → ℝ, dotProduct (P.T.mulVec v) (P.T.mulVec v) ≤ τ₀ ^ 2 * dotProduct v v)
    (hsmall_T : τ₀ ^ 2 * K_B ≤ 1 / 2) :
    Isometry (nullGraphAff c y₀ P J_perp ρ G) ∧
    ∀ u : Fin n → ℝ,
      let p : QSpace n N := (u, G.B.mulVec u + G.b, G.Z.mulVec u + G.e)
      nullGraphAff c y₀ P J_perp ρ G (chartQToX c P ρ p) = chartQToY y₀ P J_perp ρ p := by
  have h6a := nullGraph_to_isometry_eq6a P J_perp hJp hJJp hJpJ G K_B τ₀ hKB hτ₀ hB hT hsmall_T
  set M := P.T * G.B * P.T
  set Dxy := (1 - M) * (1 + M)⁻¹
  set Dxw := (G.Z * P.T) * (1 + M)⁻¹
  set A := P.J * Dxy + J_perp * Dxw
  have hT_unit : IsUnit P.T := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv; by_contra hne
    have hpos := P.hT_pos (u - v) (sub_ne_zero.mpr hne)
    rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hT_mul_inv : P.T * P.T⁻¹ = 1 :=
    Matrix.mul_nonsing_inv P.T ((Matrix.isUnit_iff_isUnit_det _).mp hT_unit)
  have hT_inv_mul : P.T⁻¹ * P.T = 1 :=
    Matrix.nonsing_inv_mul P.T ((Matrix.isUnit_iff_isUnit_det _).mp hT_unit)
  have hM_bound : ∀ v : Fin n → ℝ, dotProduct (M.mulVec v) (M.mulVec v) ≤ (1 / 2 : ℝ) ^ 2 * dotProduct v v := by
    intro v
    have h1 : dotProduct (M.mulVec v) (M.mulVec v) ≤ τ₀ ^ 2 * dotProduct ((G.B * P.T).mulVec v) ((G.B * P.T).mulVec v) := by
      simpa [M, Matrix.mul_assoc, Matrix.mulVec_mulVec] using hT ((G.B * P.T).mulVec v)
    have h2 : dotProduct ((G.B * P.T).mulVec v) ((G.B * P.T).mulVec v) ≤ K_B ^ 2 * dotProduct (P.T.mulVec v) (P.T.mulVec v) := by
      simpa [Matrix.mulVec_mulVec] using hB (P.T.mulVec v)
    have h3 := hT v
    have h4 : dotProduct (M.mulVec v) (M.mulVec v) ≤ (τ₀ ^ 2 * K_B) ^ 2 * dotProduct v v := by
      calc dotProduct (M.mulVec v) (M.mulVec v)
          ≤ τ₀ ^ 2 * (K_B ^ 2 * (τ₀ ^ 2 * dotProduct v v)) :=
            h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg K_B))) (sq_nonneg τ₀))
        _ = (τ₀ ^ 2 * K_B) ^ 2 * dotProduct v v := by ring
    exact h4.trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (sq_nonneg τ₀) hKB]) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
  obtain ⟨h1M_unit, _⟩ := matrix_neumann_inv_bound M hM_bound
  have h1M_inv_mul : (1 + M)⁻¹ * (1 + M) = 1 :=
    Matrix.nonsing_inv_mul (1 + M) ((Matrix.isUnit_iff_isUnit_det _).mp h1M_unit)
  refine ⟨?_, fun u ↦ ?_⟩
  · rw [isometry_iff_dist_eq]
    intro x₁ x₂
    simp only [dist_eq_norm, nullGraphAff, AffineMap.coe_mk]
    have hdiff : (chartQToY y₀ P J_perp ρ (0, G.b, G.e) + Matrix.toEuclideanLin A (x₁ - chartQToX c P ρ (0, G.b, G.e))) -
        (chartQToY y₀ P J_perp ρ (0, G.b, G.e) + Matrix.toEuclideanLin A (x₂ - chartQToX c P ρ (0, G.b, G.e))) =
        Matrix.toEuclideanLin A (x₁ - x₂) := by
      rw [add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]
    rw [hdiff]
    have hsq : ‖Matrix.toEuclideanLin A (x₁ - x₂)‖ ^ 2 = ‖x₁ - x₂‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have h1 : dotProduct (A.mulVec (x₁ - x₂).ofLp) (A.mulVec (x₁ - x₂).ofLp) =
          dotProduct (x₁ - x₂).ofLp (x₁ - x₂).ofLp := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h6a.1, Matrix.one_mulVec]
      change ∑ r, ‖(A.mulVec (x₁ - x₂).ofLp) r‖ ^ 2 = ∑ r, ‖(x₁ - x₂).ofLp r‖ ^ 2
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h1
    nlinarith [norm_nonneg (Matrix.toEuclideanLin A (x₁ - x₂)), norm_nonneg (x₁ - x₂)]
  · ext r
    change (chartQToY y₀ P J_perp ρ (0, G.b, G.e) +
        Matrix.toEuclideanLin A (chartQToX c P ρ (u, G.B.mulVec u + G.b, G.Z.mulVec u + G.e) -
          chartQToX c P ρ (0, G.b, G.e))).ofLp r =
      (chartQToY y₀ P J_perp ρ (u, G.B.mulVec u + G.b, G.Z.mulVec u + G.e)).ofLp r
    have hdx : chartQToX c P ρ (u, G.B.mulVec u + G.b, G.Z.mulVec u + G.e) -
        chartQToX c P ρ (0, G.b, G.e) =
        ρ • WithLp.toLp 2 (((1 + M) * P.T⁻¹).mulVec u) := by
      ext k
      simp only [chartQToX, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        add_sub_add_left_eq_sub, ← mul_sub]
      congr 1
      have hlin : P.T⁻¹.mulVec (u + (P.T * P.T).mulVec (G.B.mulVec u + G.b)) -
          P.T⁻¹.mulVec (0 + (P.T * P.T).mulVec G.b) = ((1 + M) * P.T⁻¹).mulVec u := by
        rw [← Matrix.mulVec_sub]
        have h1 : (u + (P.T * P.T).mulVec (G.B.mulVec u + G.b)) - (0 + (P.T * P.T).mulVec G.b) =
            u + (P.T * P.T * G.B).mulVec u := by
          rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]; abel
        rw [h1, Matrix.add_mul, Matrix.one_mul, Matrix.add_mulVec, Matrix.mulVec_add]
        congr 1
        rw [Matrix.mulVec_mulVec]
        have hmat : P.T⁻¹ * (P.T * P.T * G.B) = M * P.T⁻¹ := by
          simp only [M, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc P.T⁻¹ P.T, hT_inv_mul, Matrix.one_mul, hT_mul_inv, Matrix.mul_one]
        rw [hmat]
      exact congrFun hlin k
    rw [hdx, map_smul]
    have hA_mul : A * ((1 + M) * P.T⁻¹) = P.J * (P.T⁻¹ - P.T * G.B) + J_perp * G.Z := by
      have h1 : Dxy * ((1 + M) * P.T⁻¹) = P.T⁻¹ - P.T * G.B := by
        calc Dxy * ((1 + M) * P.T⁻¹)
            = (1 - M) * ((1 + M)⁻¹ * (1 + M)) * P.T⁻¹ := by simp only [Dxy, Matrix.mul_assoc]
          _ = (1 - M) * P.T⁻¹ := by rw [h1M_inv_mul, Matrix.mul_one]
          _ = P.T⁻¹ - P.T * G.B := by
              rw [Matrix.sub_mul, Matrix.one_mul]
              simp only [M, Matrix.mul_assoc, hT_mul_inv, Matrix.mul_one]
      have h2 : Dxw * ((1 + M) * P.T⁻¹) = G.Z := by
        calc Dxw * ((1 + M) * P.T⁻¹)
            = (G.Z * P.T) * ((1 + M)⁻¹ * (1 + M)) * P.T⁻¹ := by simp only [Dxw, Matrix.mul_assoc]
          _ = G.Z * (P.T * P.T⁻¹) := by rw [h1M_inv_mul, Matrix.mul_one, Matrix.mul_assoc]
          _ = G.Z := by rw [hT_mul_inv, Matrix.mul_one]
      rw [Matrix.add_mul, Matrix.mul_assoc, h1, Matrix.mul_assoc, h2]
    have hdy_eq : (Matrix.toEuclideanLin A (WithLp.toLp 2 (((1 + M) * P.T⁻¹).mulVec u))).ofLp =
        ((P.J * P.T⁻¹).mulVec (u - (P.T * P.T).mulVec (G.B.mulVec u + G.b)) + J_perp.mulVec (G.Z.mulVec u + G.e)) -
        ((P.J * P.T⁻¹).mulVec (0 - (P.T * P.T).mulVec G.b) + J_perp.mulVec G.e) := by
      change A.mulVec (((1 + M) * P.T⁻¹).mulVec u) = _
      rw [Matrix.mulVec_mulVec, hA_mul, Matrix.add_mulVec]
      have hpart1 : (P.J * (P.T⁻¹ - P.T * G.B)).mulVec u =
          (P.J * P.T⁻¹).mulVec (u - (P.T * P.T).mulVec (G.B.mulVec u + G.b)) -
          (P.J * P.T⁻¹).mulVec (0 - (P.T * P.T).mulVec G.b) := by
        rw [← Matrix.mulVec_sub]
        have hsub : (u - (P.T * P.T).mulVec (G.B.mulVec u + G.b)) - (0 - (P.T * P.T).mulVec G.b) =
            u - (P.T * P.T * G.B).mulVec u := by
          rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]; abel
        rw [hsub, Matrix.mul_sub, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
        congr 1
        have hmat : P.J * P.T⁻¹ * (P.T * P.T * G.B) = P.J * (P.T * G.B) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc P.T⁻¹ P.T, hT_inv_mul, Matrix.one_mul]
        rw [hmat]
      have hpart2 : (J_perp * G.Z).mulVec u = J_perp.mulVec (G.Z.mulVec u + G.e) - J_perp.mulVec G.e := by
        rw [Matrix.mulVec_add, ← Matrix.mulVec_mulVec]; abel
      rw [hpart1, hpart2]; abel
    have hr := congrFun hdy_eq r
    dsimp only [chartQToY]
    change y₀.ofLp r + ρ * (((P.J * P.T⁻¹).mulVec (0 - (P.T * P.T).mulVec G.b) + J_perp.mulVec G.e) r) +
        ρ * (Matrix.toEuclideanLin A (WithLp.toLp 2 (((1 + M) * P.T⁻¹).mulVec u))).ofLp r =
      y₀.ofLp r + ρ * (((P.J * P.T⁻¹).mulVec (u - (P.T * P.T).mulVec (G.B.mulVec u + G.b)) + J_perp.mulVec (G.Z.mulVec u + G.e)) r)
    rw [hr]
    simp only [Pi.sub_apply]
    ring

/-- **Step 8.4b (B2)**: Pad any rank-`j` (`j ≤ n`) constraint `(X, C_E)` to rank `n`
(`X_pad ∈ isometrySpace n n`, `C_pad ∈ resolventClosure n`) with IDENTICAL Eq. (11) determinant. -/
lemma pad_constraint_to_n {n j : ℕ} (hjn : j ≤ n)
    (X : Matrix (Fin n) (Fin j) ℝ) (hX : Xᵀ * X = 1)
    (C_E : Matrix (Fin j) (Fin j) ℝ) (hC : C_E ∈ resolventClosure j) :
    ∃ (X_pad : Matrix (Fin n) (Fin n) ℝ) (C_pad : Matrix (Fin n) (Fin n) ℝ),
      X_pad ∈ isometrySpace n n ∧ C_pad ∈ resolventClosure n ∧
      ∀ B : Matrix (Fin n) (Fin n) ℝ,
        (1 - C_pad + (2 : ℝ) • ((X_padᵀ * B * X_pad) * C_pad)).det =
          (1 - C_E + (2 : ℝ) • ((Xᵀ * B * X) * C_E)).det := by
  rcases eq_or_lt_of_le hjn with rfl | hlt
  · exact ⟨X, C_E, hX, hC, fun _ ↦ rfl⟩
  · obtain ⟨X_perp, hXp, hXXp, hXpX⟩ := exists_orthonormal_complement hlt X hX
    let e : Fin j ⊕ Fin (n - j) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hjn))
    let X_blk : Matrix (Fin n) (Fin j ⊕ Fin (n - j)) ℝ := fun r c ↦
      match c with
      | Sum.inl i => X r i
      | Sum.inr k => X_perp r k
    let C_blk : Matrix (Fin j ⊕ Fin (n - j)) (Fin j ⊕ Fin (n - j)) ℝ :=
      Matrix.fromBlocks C_E 0 0 0
    let X_pad : Matrix (Fin n) (Fin n) ℝ := fun r c ↦ X_blk r (e.symm c)
    let C_pad : Matrix (Fin n) (Fin n) ℝ := Matrix.reindex e e C_blk
    have hX_pad_iso : X_pad ∈ isometrySpace n n := by
      change X_padᵀ * X_pad = 1
      ext a b
      rw [Matrix.mul_apply, Matrix.one_apply]
      cases ha : e.symm a with
      | inl i =>
        cases hb : e.symm b with
        | inl i' =>
          have h1 : ∑ r : Fin n, X_padᵀ a r * X_pad r b = (Xᵀ * X) i i' := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply]; simp [X_pad, X_blk, ha, hb]
          rw [h1, hX, Matrix.one_apply]
          have hiff : i = i' ↔ a = b :=
            ⟨fun h ↦ by subst h; exact e.symm.injective (by rw [ha, hb]),
             fun h ↦ by subst h; rw [ha] at hb; exact Sum.inl.inj hb⟩
          by_cases h : i = i'
          · simp [h, hiff.mp h]
          · have hab : a ≠ b := fun hab ↦ h (hiff.mpr hab)
            simp [h, hab]
        | inr k' =>
          have h1 : ∑ r : Fin n, X_padᵀ a r * X_pad r b = (Xᵀ * X_perp) i k' := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply]; simp [X_pad, X_blk, ha, hb]
          have hne : a ≠ b := fun h ↦ by subst h; rw [ha] at hb; cases hb
          rw [h1, hXXp]; simp [hne]
      | inr k =>
        cases hb : e.symm b with
        | inl i' =>
          have h1 : ∑ r : Fin n, X_padᵀ a r * X_pad r b = (X_perpᵀ * X) k i' := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply]; simp [X_pad, X_blk, ha, hb]
          have hne : a ≠ b := fun h ↦ by subst h; rw [ha] at hb; cases hb
          rw [h1, hXpX]; simp [hne]
        | inr k' =>
          have h1 : ∑ r : Fin n, X_padᵀ a r * X_pad r b = (X_perpᵀ * X_perp) k k' := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply]; simp [X_pad, X_blk, ha, hb]
          rw [h1, hXp, Matrix.one_apply]
          have hiff : k = k' ↔ a = b :=
            ⟨fun h ↦ by subst h; exact e.symm.injective (by rw [ha, hb]),
             fun h ↦ by subst h; rw [ha] at hb; exact Sum.inr.inj hb⟩
          by_cases h : k = k'
          · simp [h, hiff.mp h]
          · have hab : a ≠ b := fun hab ↦ h (hiff.mpr hab)
            simp [h, hab]
    have hreindex_mul : ∀ (U V : Matrix (Fin j ⊕ Fin (n - j)) (Fin j ⊕ Fin (n - j)) ℝ),
        Matrix.reindex e e U * Matrix.reindex e e V = Matrix.reindex e e (U * V) := fun U V ↦ by
      ext a b
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      exact Fintype.sum_equiv e.symm _ _ fun k ↦ rfl
    have hC_pad_res : C_pad ∈ resolventClosure n := by
      change C_padᵀ + C_pad = (2 : ℝ) • (C_padᵀ * C_pad)
      have hC_blk : C_blkᵀ + C_blk = (2 : ℝ) • (C_blkᵀ * C_blk) := by
        simp only [C_blk, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_add,
          Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul, Matrix.zero_mul, Matrix.mul_zero,
          add_zero, smul_zero]
        rw [hC]
      have h1 : C_padᵀ = Matrix.reindex e e C_blkᵀ := by ext a b; rfl
      have h2 : C_padᵀ * C_pad = Matrix.reindex e e (C_blkᵀ * C_blk) := by
        rw [h1]; exact hreindex_mul C_blkᵀ C_blk
      rw [h2, h1]
      ext a b
      have h3 := congrFun (congrFun hC_blk (e.symm a)) (e.symm b)
      simpa [C_pad, Matrix.reindex_apply, Matrix.submatrix_apply] using h3
    refine ⟨X_pad, C_pad, hX_pad_iso, hC_pad_res, fun B ↦ ?_⟩
    have hblk_eq : 1 - C_pad + (2 : ℝ) • ((X_padᵀ * B * X_pad) * C_pad) =
        Matrix.reindex e e
          (Matrix.fromBlocks (1 - C_E + (2 : ℝ) • ((Xᵀ * B * X) * C_E)) 0
            ((2 : ℝ) • ((X_perpᵀ * B * X) * C_E)) 1) := by
      have hXBX : X_padᵀ * B * X_pad = Matrix.reindex e e (X_blkᵀ * B * X_blk) := by
        ext a b
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, X_pad, Matrix.transpose_apply]
        rfl
      have hmul : (X_padᵀ * B * X_pad) * C_pad = Matrix.reindex e e ((X_blkᵀ * B * X_blk) * C_blk) := by
        rw [hXBX]; exact hreindex_mul (X_blkᵀ * B * X_blk) C_blk
      have hXBX_blk : X_blkᵀ * B * X_blk =
          Matrix.fromBlocks (Xᵀ * B * X) (Xᵀ * B * X_perp) (X_perpᵀ * B * X) (X_perpᵀ * B * X_perp) := by
        ext a b
        cases a <;> cases b <;>
          (simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]; rfl)
      rw [hmul, hXBX_blk]
      have hprod : Matrix.fromBlocks (Xᵀ * B * X) (Xᵀ * B * X_perp) (X_perpᵀ * B * X) (X_perpᵀ * B * X_perp) * C_blk =
          Matrix.fromBlocks ((Xᵀ * B * X) * C_E) 0 ((X_perpᵀ * B * X) * C_E) 0 := by
        simp [C_blk, Matrix.fromBlocks_multiply]
      rw [hprod]
      ext a b
      have hab_iff : a = b ↔ e.symm a = e.symm b := e.symm.injective.eq_iff.symm
      cases ha : e.symm a <;> cases hb : e.symm b <;>
        simp [C_pad, C_blk, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply, hab_iff, ha, hb]
    rw [hblk_eq, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

/-- **Step 8.4b (B3, Eq. (6a) transfer)**: Transfer Eq. (6a) from frozen `P_c` to nearby `P_x`. -/
lemma eq6a_transfer_osc {n N : ℕ} (P_c P_x : PolarData n N)
    (A : Matrix (Fin N) (Fin n) ℝ) (hA_iso : Aᵀ * A = 1)
    (C₀ δ_osc M_T : ℝ) (hC₀ : 0 ≤ C₀) (hδ_nn : 0 ≤ δ_osc) (hδ_le : δ_osc ≤ 1 / 4) (hMT : 0 ≤ M_T)
    (h6a_c : ∀ v : Fin n → ℝ,
      Real.sqrt (dotProduct (((A - P_c.J) * P_c.T⁻¹).mulVec v) (((A - P_c.J) * P_c.T⁻¹).mulVec v)) +
      Real.sqrt (dotProduct ((P_c.T⁻¹ * (1 - P_c.Jᵀ * A) * P_c.T⁻¹).mulVec v)
        ((P_c.T⁻¹ * (1 - P_c.Jᵀ * A) * P_c.T⁻¹).mulVec v)) ≤ C₀ * Real.sqrt (dotProduct v v))
    (hT_osc : ∀ v : Fin n → ℝ,
      ‖WithLp.toLp 2 (((P_c.T - P_x.T) * P_x.T⁻¹).mulVec v)‖ ≤ δ_osc * ‖WithLp.toLp 2 v‖)
    (hTx_inv : ∀ v : Fin n → ℝ, ‖WithLp.toLp 2 (P_x.T⁻¹.mulVec v)‖ ≤ M_T * ‖WithLp.toLp 2 v‖)
    (hJ_osc : ∀ v : Fin n → ℝ,
      (M_T ^ 2 + M_T + 1) * ‖WithLp.toLp 2 ((P_x.J - P_c.J).mulVec v)‖ ≤ δ_osc * ‖WithLp.toLp 2 v‖) :
    ∀ v : Fin n → ℝ,
      Real.sqrt (dotProduct (((A - P_x.J) * P_x.T⁻¹).mulVec v) (((A - P_x.J) * P_x.T⁻¹).mulVec v)) +
      Real.sqrt (dotProduct ((P_x.T⁻¹ * (1 - P_x.Jᵀ * A) * P_x.T⁻¹).mulVec v)
        ((P_x.T⁻¹ * (1 - P_x.Jᵀ * A) * P_x.T⁻¹).mulVec v)) ≤ (2 * C₀ + 1) * Real.sqrt (dotProduct v v) := by
  have hsqrt_norm : ∀ {d : ℕ} (u : Fin d → ℝ), Real.sqrt (dotProduct u u) = ‖WithLp.toLp 2 u‖ := fun u ↦ by
    rw [EuclideanSpace.norm_eq]
    congr 1; simp [dotProduct, Real.norm_eq_abs, sq]
  have hTc_unit : IsUnit P_c.T := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv; by_contra hne
    have hpos := P_c.hT_pos (u - v) (sub_ne_zero.mpr hne)
    rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
  have hTx_unit : IsUnit P_x.T := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv; by_contra hne
    have hpos := P_x.hT_pos (u - v) (sub_ne_zero.mpr hne)
    rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
  have hTc_inv_mul : P_c.T⁻¹ * P_c.T = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hTc_unit)
  have hTx_mul_inv : P_x.T * P_x.T⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hTx_unit)
  have hRatio : ∀ v : Fin n → ℝ, ‖WithLp.toLp 2 ((P_c.T * P_x.T⁻¹).mulVec v)‖ ≤ (5 / 4 : ℝ) * ‖WithLp.toLp 2 v‖ := by
    intro v
    have hsplit : WithLp.toLp 2 ((P_c.T * P_x.T⁻¹).mulVec v) =
        WithLp.toLp 2 v + WithLp.toLp 2 (((P_c.T - P_x.T) * P_x.T⁻¹).mulVec v) := by
      have hmat : P_c.T * P_x.T⁻¹ = 1 + (P_c.T - P_x.T) * P_x.T⁻¹ := by
        rw [Matrix.sub_mul, hTx_mul_inv]; abel
      ext k; rw [hmat]; simp [Matrix.add_mulVec, Matrix.one_mulVec]
    rw [hsplit]
    have htri := norm_add_le (WithLp.toLp 2 v) (WithLp.toLp 2 (((P_c.T - P_x.T) * P_x.T⁻¹).mulVec v))
    have h1 := hT_osc v
    nlinarith [norm_nonneg (WithLp.toLp 2 v)]
  have hRatioT : ∀ v : Fin n → ℝ, ‖WithLp.toLp 2 ((P_x.T⁻¹ * P_c.T).mulVec v)‖ ≤ (5 / 4 : ℝ) * ‖WithLp.toLp 2 v‖ := by
    have htrans : (P_c.T * P_x.T⁻¹)ᵀ = P_x.T⁻¹ * P_c.T := by
      rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, P_x.hT_symm, P_c.hT_symm]
    have hsq := transpose_opNorm_le (P_c.T * P_x.T⁻¹) (5 / 4) (by norm_num) (fun u ↦ by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hRatio u) 2
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h1
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h1)
    intro v
    have hv := hsq v
    rw [htrans] at hv
    have hv2 : ‖WithLp.toLp 2 ((P_x.T⁻¹ * P_c.T).mulVec v)‖ ^ 2 ≤ ((5 / 4 : ℝ) * ‖WithLp.toLp 2 v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hv
    nlinarith [norm_nonneg (WithLp.toLp 2 ((P_x.T⁻¹ * P_c.T).mulVec v)), norm_nonneg (WithLp.toLp 2 v)]
  have hJT_osc : ∀ w : Fin N → ℝ,
      (M_T ^ 2 + M_T + 1) * ‖WithLp.toLp 2 ((P_x.J - P_c.J)ᵀ.mulVec w)‖ ≤ δ_osc * ‖WithLp.toLp 2 w‖ := by
    let K_J : ℝ := δ_osc / (M_T ^ 2 + M_T + 1)
    have hKJ_nn : 0 ≤ K_J := by positivity
    have hJ_le : ∀ v : Fin n → ℝ,
        dotProduct ((P_x.J - P_c.J).mulVec v) ((P_x.J - P_c.J).mulVec v) ≤ K_J ^ 2 * dotProduct v v := fun v ↦ by
      have h1 : ‖WithLp.toLp 2 ((P_x.J - P_c.J).mulVec v)‖ ≤ K_J * ‖WithLp.toLp 2 v‖ := by
        dsimp only [K_J]; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < M_T ^ 2 + M_T + 1), mul_comm]
        exact hJ_osc v
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h2
    have hJT := transpose_opNorm_le (P_x.J - P_c.J) K_J hKJ_nn hJ_le
    intro w
    have hw : ‖WithLp.toLp 2 ((P_x.J - P_c.J)ᵀ.mulVec w)‖ ^ 2 ≤ (K_J * ‖WithLp.toLp 2 w‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hJT w
    have hw2 : ‖WithLp.toLp 2 ((P_x.J - P_c.J)ᵀ.mulVec w)‖ ≤ K_J * ‖WithLp.toLp 2 w‖ := by
      nlinarith [norm_nonneg (WithLp.toLp 2 ((P_x.J - P_c.J)ᵀ.mulVec w)), mul_nonneg hKJ_nn (norm_nonneg (WithLp.toLp 2 w))]
    dsimp only [K_J] at hw2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < M_T ^ 2 + M_T + 1), mul_comm] at hw2
    exact hw2
  intro v
  rw [hsqrt_norm, hsqrt_norm, hsqrt_norm]
  let w : Fin n → ℝ := (P_c.T * P_x.T⁻¹).mulVec v
  have h6a_w := h6a_c w
  rw [hsqrt_norm, hsqrt_norm, hsqrt_norm] at h6a_w
  -- Term 1: `(A - J_x) T_x⁻¹ = ((A - J_c) T_c⁻¹) (T_c T_x⁻¹) - (J_x - J_c) T_x⁻¹`.
  have hterm1 : ‖WithLp.toLp 2 (((A - P_x.J) * P_x.T⁻¹).mulVec v)‖ ≤
      ‖WithLp.toLp 2 (((A - P_c.J) * P_c.T⁻¹).mulVec w)‖ + (1 / 4 : ℝ) * ‖WithLp.toLp 2 v‖ := by
    have hsplit : WithLp.toLp 2 (((A - P_x.J) * P_x.T⁻¹).mulVec v) =
        WithLp.toLp 2 (((A - P_c.J) * P_c.T⁻¹).mulVec w) - WithLp.toLp 2 (((P_x.J - P_c.J) * P_x.T⁻¹).mulVec v) := by
      have hmat : (A - P_x.J) * P_x.T⁻¹ = (A - P_c.J) * P_c.T⁻¹ * (P_c.T * P_x.T⁻¹) - (P_x.J - P_c.J) * P_x.T⁻¹ := by
        have h1 : (A - P_c.J) * P_c.T⁻¹ * (P_c.T * P_x.T⁻¹) = (A - P_c.J) * P_x.T⁻¹ := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc P_c.T⁻¹ P_c.T, hTc_inv_mul, Matrix.one_mul]
        rw [h1, ← Matrix.sub_mul]; congr 1; abel
      ext k; rw [hmat, Matrix.sub_mulVec]; simp [w, Matrix.mulVec_mulVec]
    rw [hsplit]
    have htri := norm_sub_le (WithLp.toLp 2 (((A - P_c.J) * P_c.T⁻¹).mulVec w))
      (WithLp.toLp 2 (((P_x.J - P_c.J) * P_x.T⁻¹).mulVec v))
    have herr : ‖WithLp.toLp 2 (((P_x.J - P_c.J) * P_x.T⁻¹).mulVec v)‖ ≤ (1 / 4 : ℝ) * ‖WithLp.toLp 2 v‖ := by
      rw [← Matrix.mulVec_mulVec]
      have h1 := hJ_osc (P_x.T⁻¹.mulVec v)
      have h2 := hTx_inv v
      have htot : (M_T ^ 2 + M_T + 1) * ‖WithLp.toLp 2 ((P_x.J - P_c.J).mulVec (P_x.T⁻¹.mulVec v))‖ ≤
          (M_T ^ 2 + M_T + 1) * ((1 / 4 : ℝ) * ‖WithLp.toLp 2 v‖) := by
        calc (M_T ^ 2 + M_T + 1) * ‖WithLp.toLp 2 ((P_x.J - P_c.J).mulVec (P_x.T⁻¹.mulVec v))‖
            ≤ δ_osc * ‖WithLp.toLp 2 (P_x.T⁻¹.mulVec v)‖ := h1
          _ ≤ δ_osc * (M_T * ‖WithLp.toLp 2 v‖) := mul_le_mul_of_nonneg_left h2 hδ_nn
          _ = M_T * (δ_osc * ‖WithLp.toLp 2 v‖) := by ring
          _ ≤ (M_T ^ 2 + M_T + 1) * ((1 / 4 : ℝ) * ‖WithLp.toLp 2 v‖) :=
              mul_le_mul (by nlinarith) (mul_le_mul_of_nonneg_right hδ_le (norm_nonneg _))
                (mul_nonneg hδ_nn (norm_nonneg _)) (by positivity)
      exact le_of_mul_le_mul_left htot (by positivity : (0 : ℝ) < M_T ^ 2 + M_T + 1)
    linarith
  -- Term 2: `T_x⁻¹ (1 - J_xᵀ A) T_x⁻¹ = (T_x⁻¹ T_c) (T_c⁻¹ (1 - J_cᵀ A) T_c⁻¹) (T_c T_x⁻¹) - T_x⁻¹ (J_x - J_c)ᵀ A T_x⁻¹`.
  have hterm2 : ‖WithLp.toLp 2 ((P_x.T⁻¹ * (1 - P_x.Jᵀ * A) * P_x.T⁻¹).mulVec v)‖ ≤
      (5 / 4 : ℝ) * ‖WithLp.toLp 2 ((P_c.T⁻¹ * (1 - P_c.Jᵀ * A) * P_c.T⁻¹).mulVec w)‖ + (1 / 4 : ℝ) * ‖WithLp.toLp 2 v‖ := by
    have hsplit : WithLp.toLp 2 ((P_x.T⁻¹ * (1 - P_x.Jᵀ * A) * P_x.T⁻¹).mulVec v) =
        WithLp.toLp 2 ((P_x.T⁻¹ * P_c.T).mulVec ((P_c.T⁻¹ * (1 - P_c.Jᵀ * A) * P_c.T⁻¹).mulVec w)) -
        WithLp.toLp 2 ((P_x.T⁻¹ * (P_x.J - P_c.J)ᵀ * A * P_x.T⁻¹).mulVec v) := by
      have hmat : P_x.T⁻¹ * (1 - P_x.Jᵀ * A) * P_x.T⁻¹ =
          (P_x.T⁻¹ * P_c.T) * (P_c.T⁻¹ * (1 - P_c.Jᵀ * A) * P_c.T⁻¹) * (P_c.T * P_x.T⁻¹) -
          P_x.T⁻¹ * (P_x.J - P_c.J)ᵀ * A * P_x.T⁻¹ := by
        have h1 : (P_x.T⁻¹ * P_c.T) * (P_c.T⁻¹ * (1 - P_c.Jᵀ * A) * P_c.T⁻¹) * (P_c.T * P_x.T⁻¹) =
            P_x.T⁻¹ * (1 - P_c.Jᵀ * A) * P_x.T⁻¹ := by
          have hTc_mul_inv : P_c.T * P_c.T⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hTc_unit)
          calc (P_x.T⁻¹ * P_c.T) * (P_c.T⁻¹ * (1 - P_c.Jᵀ * A) * P_c.T⁻¹) * (P_c.T * P_x.T⁻¹)
              = P_x.T⁻¹ * ((P_c.T * P_c.T⁻¹) * (1 - P_c.Jᵀ * A) * (P_c.T⁻¹ * P_c.T)) * P_x.T⁻¹ := by
                simp only [Matrix.mul_assoc]
            _ = P_x.T⁻¹ * (1 - P_c.Jᵀ * A) * P_x.T⁻¹ := by
                rw [hTc_mul_inv, hTc_inv_mul, Matrix.one_mul, Matrix.mul_one]
        rw [h1, Matrix.transpose_sub]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
      ext k; rw [hmat, Matrix.sub_mulVec]; simp [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hsplit]
    have htri := norm_sub_le
      (WithLp.toLp 2 ((P_x.T⁻¹ * P_c.T).mulVec ((P_c.T⁻¹ * (1 - P_c.Jᵀ * A) * P_c.T⁻¹).mulVec w)))
      (WithLp.toLp 2 ((P_x.T⁻¹ * (P_x.J - P_c.J)ᵀ * A * P_x.T⁻¹).mulVec v))
    have hmain := hRatioT ((P_c.T⁻¹ * (1 - P_c.Jᵀ * A) * P_c.T⁻¹).mulVec w)
    have herr : ‖WithLp.toLp 2 ((P_x.T⁻¹ * (P_x.J - P_c.J)ᵀ * A * P_x.T⁻¹).mulVec v)‖ ≤ (1 / 4 : ℝ) * ‖WithLp.toLp 2 v‖ := by
      have hA_norm : ∀ u : Fin n → ℝ, ‖WithLp.toLp 2 (A.mulVec u)‖ = ‖WithLp.toLp 2 u‖ := fun u ↦ by
        rw [← hsqrt_norm, ← hsqrt_norm]
        congr 1; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hA_iso, Matrix.one_mulVec]
      have h1 : ‖WithLp.toLp 2 ((P_x.T⁻¹ * (P_x.J - P_c.J)ᵀ * A * P_x.T⁻¹).mulVec v)‖ ≤
          M_T * ‖WithLp.toLp 2 ((P_x.J - P_c.J)ᵀ.mulVec (A.mulVec (P_x.T⁻¹.mulVec v)))‖ := by
        simpa [Matrix.mul_assoc, Matrix.mulVec_mulVec] using
          hTx_inv ((P_x.J - P_c.J)ᵀ.mulVec (A.mulVec (P_x.T⁻¹.mulVec v)))
      have h2 := hJT_osc (A.mulVec (P_x.T⁻¹.mulVec v))
      rw [hA_norm] at h2
      have h3 := hTx_inv v
      have htot : (M_T ^ 2 + M_T + 1) * ‖WithLp.toLp 2 ((P_x.T⁻¹ * (P_x.J - P_c.J)ᵀ * A * P_x.T⁻¹).mulVec v)‖ ≤
          (M_T ^ 2 + M_T + 1) * ((1 / 4 : ℝ) * ‖WithLp.toLp 2 v‖) := by
        calc (M_T ^ 2 + M_T + 1) * ‖WithLp.toLp 2 ((P_x.T⁻¹ * (P_x.J - P_c.J)ᵀ * A * P_x.T⁻¹).mulVec v)‖
            ≤ (M_T ^ 2 + M_T + 1) * (M_T * ‖WithLp.toLp 2 ((P_x.J - P_c.J)ᵀ.mulVec (A.mulVec (P_x.T⁻¹.mulVec v)))‖) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = M_T * ((M_T ^ 2 + M_T + 1) * ‖WithLp.toLp 2 ((P_x.J - P_c.J)ᵀ.mulVec (A.mulVec (P_x.T⁻¹.mulVec v)))‖) := by ring
          _ ≤ M_T * (δ_osc * ‖WithLp.toLp 2 (P_x.T⁻¹.mulVec v)‖) := mul_le_mul_of_nonneg_left h2 hMT
          _ ≤ M_T * (δ_osc * (M_T * ‖WithLp.toLp 2 v‖)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hδ_nn) hMT
          _ = M_T ^ 2 * (δ_osc * ‖WithLp.toLp 2 v‖) := by ring
          _ ≤ (M_T ^ 2 + M_T + 1) * ((1 / 4 : ℝ) * ‖WithLp.toLp 2 v‖) :=
              mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hδ_le (norm_nonneg _))
                (mul_nonneg hδ_nn (norm_nonneg _)) (by positivity)
      exact le_of_mul_le_mul_left htot (by positivity : (0 : ℝ) < M_T ^ 2 + M_T + 1)
    linarith
  have hw_le := hRatio v
  nlinarith [norm_nonneg (WithLp.toLp 2 (((A - P_c.J) * P_c.T⁻¹).mulVec w)),
    norm_nonneg (WithLp.toLp 2 ((P_c.T⁻¹ * (1 - P_c.Jᵀ * A) * P_c.T⁻¹).mulVec w)),
    norm_nonneg (WithLp.toLp 2 v)]

/-- **Step 8.4b (B3, Eq. (6b) transfer)**: Transfer Eq. (6b) from sample constraint `C_y`
to nearby `C_x` via Neumann perturbation. -/
lemma eq6b_transfer_osc {n N j : ℕ} {P_y P_x : PolarData n N}
    (C_y : ConstraintData P_y j) (C_x : ConstraintData P_x j)
    (A : Matrix (Fin N) (Fin n) ℝ) (hA_iso : Aᵀ * A = 1)
    (C₀ M_H δ_osc : ℝ) (hC₀ : 0 < C₀) (hMH : 0 ≤ M_H) (hδ_nn : 0 ≤ δ_osc)
    (hδ_le : δ_osc ≤ 1 / 4) (hδ_C₀ : 2 * δ_osc * C₀ ≤ 1 / 2)
    (hDy_unit : IsUnit (1 - C_y.Vᵀ * A * C_y.L))
    (hDy_bound : ∀ v : Fin j → ℝ,
      dotProduct ((C_y.H * (1 - C_y.Vᵀ * A * C_y.L)⁻¹ * C_y.H).mulVec v)
        ((C_y.H * (1 - C_y.Vᵀ * A * C_y.L)⁻¹ * C_y.H).mulVec v) ≤ C₀ ^ 2 * dotProduct v v)
    (hHy_inv : ∀ w : Fin j → ℝ, ‖WithLp.toLp 2 (C_y.H⁻¹.mulVec w)‖ ≤ M_H * ‖WithLp.toLp 2 w‖)
    (hH_osc : ∀ v : Fin j → ℝ,
      ‖WithLp.toLp 2 (((C_x.H - C_y.H) * C_y.H⁻¹).mulVec v)‖ ≤ δ_osc * ‖WithLp.toLp 2 v‖)
    (hV_osc : ∀ v : Fin j → ℝ,
      (M_H ^ 2 + 1) * ‖WithLp.toLp 2 ((C_x.V - C_y.V).mulVec v)‖ ≤ δ_osc * ‖WithLp.toLp 2 v‖)
    (hL_osc : ∀ v : Fin j → ℝ,
      (M_H ^ 2 + 1) * ‖WithLp.toLp 2 ((C_x.L - C_y.L).mulVec v)‖ ≤ δ_osc * ‖WithLp.toLp 2 v‖) :
    let D_x := 1 - C_x.Vᵀ * A * C_x.L
    IsUnit D_x ∧
    ∀ v : Fin j → ℝ,
      dotProduct ((C_x.H * D_x⁻¹ * C_x.H).mulVec v) ((C_x.H * D_x⁻¹ * C_x.H).mulVec v) ≤
        (4 * C₀) ^ 2 * dotProduct v v := by
  let D_y := 1 - C_y.Vᵀ * A * C_y.L
  let D_x := 1 - C_x.Vᵀ * A * C_x.L
  have hHy_unit : IsUnit C_y.H := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv; by_contra hne
    have hpos := C_y.hH_pos (u - v) (sub_ne_zero.mpr hne)
    rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
  have hHy_mul_inv : C_y.H * C_y.H⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hHy_unit)
  have hHy_inv_mul : C_y.H⁻¹ * C_y.H = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hHy_unit)
  have hDy_mul_inv : D_y * D_y⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hDy_unit)
  -- Bound `‖C_y.H⁻¹ * (D_x - D_y) * C_y.H⁻¹ v‖ ≤ 2 * δ_osc * ‖v‖`.
  have hΔD_bound : ∀ v : Fin j → ℝ,
      dotProduct ((C_y.H⁻¹ * (D_x - D_y) * C_y.H⁻¹).mulVec v)
        ((C_y.H⁻¹ * (D_x - D_y) * C_y.H⁻¹).mulVec v) ≤ (2 * δ_osc) ^ 2 * dotProduct v v := by
    have hVT_osc : ∀ w : Fin N → ℝ,
        (M_H ^ 2 + 1) * ‖WithLp.toLp 2 ((C_x.V - C_y.V)ᵀ.mulVec w)‖ ≤ δ_osc * ‖WithLp.toLp 2 w‖ := by
      let K_V : ℝ := δ_osc / (M_H ^ 2 + 1)
      have hKV_nn : 0 ≤ K_V := by positivity
      have hV_le : ∀ v : Fin j → ℝ,
          dotProduct ((C_x.V - C_y.V).mulVec v) ((C_x.V - C_y.V).mulVec v) ≤ K_V ^ 2 * dotProduct v v := fun v ↦ by
        have h1 : ‖WithLp.toLp 2 ((C_x.V - C_y.V).mulVec v)‖ ≤ K_V * ‖WithLp.toLp 2 v‖ := by
          dsimp only [K_V]; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < M_H ^ 2 + 1), mul_comm]
          exact hV_osc v
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
        simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h2
      have hVT := transpose_opNorm_le (C_x.V - C_y.V) K_V hKV_nn hV_le
      intro w
      have hw : ‖WithLp.toLp 2 ((C_x.V - C_y.V)ᵀ.mulVec w)‖ ≤ K_V * ‖WithLp.toLp 2 w‖ := by
        have hw2 : ‖WithLp.toLp 2 ((C_x.V - C_y.V)ᵀ.mulVec w)‖ ^ 2 ≤ (K_V * ‖WithLp.toLp 2 w‖) ^ 2 := by
          rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hVT w
        nlinarith [norm_nonneg (WithLp.toLp 2 ((C_x.V - C_y.V)ᵀ.mulVec w)), mul_nonneg hKV_nn (norm_nonneg (WithLp.toLp 2 w))]
      dsimp only [K_V] at hw
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < M_H ^ 2 + 1), mul_comm] at hw
      exact hw
    have hVyT_le : ∀ w : Fin N → ℝ, ‖WithLp.toLp 2 (C_y.Vᵀ.mulVec w)‖ ≤ ‖WithLp.toLp 2 w‖ := by
      have hV_iso : ∀ u : Fin j → ℝ, dotProduct (C_y.V.mulVec u) (C_y.V.mulVec u) ≤ 1 ^ 2 * dotProduct u u := fun u ↦ by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, C_y.hV, Matrix.one_mulVec]; simp
      have hVT := transpose_opNorm_le C_y.V 1 zero_le_one hV_iso
      intro w
      have hw2 : ‖WithLp.toLp 2 (C_y.Vᵀ.mulVec w)‖ ^ 2 ≤ ‖WithLp.toLp 2 w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hVT w
      nlinarith [norm_nonneg (WithLp.toLp 2 (C_y.Vᵀ.mulVec w)), norm_nonneg (WithLp.toLp 2 w)]
    have hA_norm : ∀ u : Fin n → ℝ, ‖WithLp.toLp 2 (A.mulVec u)‖ = ‖WithLp.toLp 2 u‖ := fun u ↦ by
      have hsq : ‖WithLp.toLp 2 (A.mulVec u)‖ ^ 2 = ‖WithLp.toLp 2 u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have h1 : dotProduct (A.mulVec u) (A.mulVec u) = dotProduct u u := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hA_iso, Matrix.one_mulVec]
        simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h1
      nlinarith [norm_nonneg (WithLp.toLp 2 (A.mulVec u)), norm_nonneg (WithLp.toLp 2 u)]
    have hLx_norm : ∀ u : Fin j → ℝ, ‖WithLp.toLp 2 (C_x.L.mulVec u)‖ = ‖WithLp.toLp 2 u‖ := fun u ↦ by
      have hsq : ‖WithLp.toLp 2 (C_x.L.mulVec u)‖ ^ 2 = ‖WithLp.toLp 2 u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have h1 : dotProduct (C_x.L.mulVec u) (C_x.L.mulVec u) = dotProduct u u := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, C_x.hL, Matrix.one_mulVec]
        simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h1
      nlinarith [norm_nonneg (WithLp.toLp 2 (C_x.L.mulVec u)), norm_nonneg (WithLp.toLp 2 u)]
    intro v
    have hnorm : ‖WithLp.toLp 2 ((C_y.H⁻¹ * (D_x - D_y) * C_y.H⁻¹).mulVec v)‖ ≤ (2 * δ_osc) * ‖WithLp.toLp 2 v‖ := by
      have hΔ : D_x - D_y = -((C_x.V - C_y.V)ᵀ * A * C_x.L) - C_y.Vᵀ * A * (C_x.L - C_y.L) := by
        dsimp only [D_x, D_y]
        rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub]; abel
      have h1 : ‖WithLp.toLp 2 ((C_y.H⁻¹ * (D_x - D_y) * C_y.H⁻¹).mulVec v)‖ ≤
          M_H * ‖WithLp.toLp 2 (((D_x - D_y) * C_y.H⁻¹).mulVec v)‖ := by
        simpa [Matrix.mul_assoc, Matrix.mulVec_mulVec] using hHy_inv (((D_x - D_y) * C_y.H⁻¹).mulVec v)
      let u := C_y.H⁻¹.mulVec v
      have hu_le : ‖WithLp.toLp 2 u‖ ≤ M_H * ‖WithLp.toLp 2 v‖ := hHy_inv v
      have hsplit : WithLp.toLp 2 (((D_x - D_y) * C_y.H⁻¹).mulVec v) =
          -(WithLp.toLp 2 (((C_x.V - C_y.V)ᵀ * A * C_x.L).mulVec u)) -
          WithLp.toLp 2 ((C_y.Vᵀ * A * (C_x.L - C_y.L)).mulVec u) := by
        ext k; rw [← Matrix.mulVec_mulVec, hΔ, Matrix.sub_mulVec, Matrix.neg_mulVec]; rfl
      have htri : ‖WithLp.toLp 2 (((D_x - D_y) * C_y.H⁻¹).mulVec v)‖ ≤
          ‖WithLp.toLp 2 (((C_x.V - C_y.V)ᵀ * A * C_x.L).mulVec u)‖ +
          ‖WithLp.toLp 2 ((C_y.Vᵀ * A * (C_x.L - C_y.L)).mulVec u)‖ := by
        rw [hsplit]
        have := norm_sub_le (-(WithLp.toLp 2 (((C_x.V - C_y.V)ᵀ * A * C_x.L).mulVec u)))
          (WithLp.toLp 2 ((C_y.Vᵀ * A * (C_x.L - C_y.L)).mulVec u))
        rwa [norm_neg] at this
      have ht1 : (M_H ^ 2 + 1) * ‖WithLp.toLp 2 (((C_x.V - C_y.V)ᵀ * A * C_x.L).mulVec u)‖ ≤ δ_osc * ‖WithLp.toLp 2 u‖ := by
        have h := hVT_osc (A.mulVec (C_x.L.mulVec u))
        rw [hA_norm, hLx_norm] at h
        simpa [Matrix.mul_assoc, Matrix.mulVec_mulVec] using h
      have ht2 : (M_H ^ 2 + 1) * ‖WithLp.toLp 2 ((C_y.Vᵀ * A * (C_x.L - C_y.L)).mulVec u)‖ ≤ δ_osc * ‖WithLp.toLp 2 u‖ := by
        have h2 := hVyT_le (A.mulVec ((C_x.L - C_y.L).mulVec u))
        rw [hA_norm] at h2
        have h3 := hL_osc u
        have h2' : ‖WithLp.toLp 2 ((C_y.Vᵀ * A * (C_x.L - C_y.L)).mulVec u)‖ ≤
            ‖WithLp.toLp 2 ((C_x.L - C_y.L).mulVec u)‖ := by
          simpa [Matrix.mul_assoc, Matrix.mulVec_mulVec] using h2
        nlinarith [sq_nonneg M_H]
      have hsum : (M_H ^ 2 + 1) * ‖WithLp.toLp 2 (((D_x - D_y) * C_y.H⁻¹).mulVec v)‖ ≤ 2 * δ_osc * ‖WithLp.toLp 2 u‖ := by
        nlinarith [sq_nonneg M_H]
      have htot : (M_H ^ 2 + 1) * ‖WithLp.toLp 2 ((C_y.H⁻¹ * (D_x - D_y) * C_y.H⁻¹).mulVec v)‖ ≤
          (M_H ^ 2 + 1) * (2 * δ_osc * ‖WithLp.toLp 2 v‖) := by
        calc (M_H ^ 2 + 1) * ‖WithLp.toLp 2 ((C_y.H⁻¹ * (D_x - D_y) * C_y.H⁻¹).mulVec v)‖
            ≤ (M_H ^ 2 + 1) * (M_H * ‖WithLp.toLp 2 (((D_x - D_y) * C_y.H⁻¹).mulVec v)‖) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = M_H * ((M_H ^ 2 + 1) * ‖WithLp.toLp 2 (((D_x - D_y) * C_y.H⁻¹).mulVec v)‖) := by ring
          _ ≤ M_H * (2 * δ_osc * ‖WithLp.toLp 2 u‖) := mul_le_mul_of_nonneg_left hsum hMH
          _ ≤ M_H * (2 * δ_osc * (M_H * ‖WithLp.toLp 2 v‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_le (by positivity)) hMH
          _ = M_H ^ 2 * (2 * δ_osc * ‖WithLp.toLp 2 v‖) := by ring
          _ ≤ (M_H ^ 2 + 1) * (2 * δ_osc * ‖WithLp.toLp 2 v‖) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact le_of_mul_le_mul_left htot (by positivity : (0 : ℝ) < M_H ^ 2 + 1)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
  -- Neumann perturbation: `C_y.H⁻¹ * D_x * C_y.H⁻¹ = (C_y.H⁻¹ * D_y * C_y.H⁻¹) * (1 + N_mat)`.
  let N_mat : Matrix (Fin j) (Fin j) ℝ := (C_y.H * D_y⁻¹ * C_y.H) * (C_y.H⁻¹ * (D_x - D_y) * C_y.H⁻¹)
  have hN_bound : ∀ v : Fin j → ℝ, dotProduct (N_mat.mulVec v) (N_mat.mulVec v) ≤ (1 / 2 : ℝ) ^ 2 * dotProduct v v := by
    intro v
    have h1 : dotProduct (N_mat.mulVec v) (N_mat.mulVec v) ≤
        C₀ ^ 2 * dotProduct ((C_y.H⁻¹ * (D_x - D_y) * C_y.H⁻¹).mulVec v)
          ((C_y.H⁻¹ * (D_x - D_y) * C_y.H⁻¹).mulVec v) := by
      simpa [N_mat, Matrix.mulVec_mulVec] using hDy_bound ((C_y.H⁻¹ * (D_x - D_y) * C_y.H⁻¹).mulVec v)
    have h2 : dotProduct (N_mat.mulVec v) (N_mat.mulVec v) ≤ (2 * δ_osc * C₀) ^ 2 * dotProduct v v := by
      calc dotProduct (N_mat.mulVec v) (N_mat.mulVec v)
          ≤ C₀ ^ 2 * ((2 * δ_osc) ^ 2 * dotProduct v v) :=
            h1.trans (mul_le_mul_of_nonneg_left (hΔD_bound v) (sq_nonneg C₀))
        _ = (2 * δ_osc * C₀) ^ 2 * dotProduct v v := by ring
    exact h2.trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hδ_nn) hC₀.le])
      (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
  obtain ⟨h1N_unit, h1N_inv_bound⟩ := matrix_neumann_inv_bound N_mat hN_bound
  have h1N_mul_inv : (1 + N_mat) * (1 + N_mat)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h1N_unit)
  have hfac : C_y.H⁻¹ * D_x * C_y.H⁻¹ = (C_y.H⁻¹ * D_y * C_y.H⁻¹) * (1 + N_mat) := by
    rw [Matrix.mul_add, Matrix.mul_one]
    have hterm : (C_y.H⁻¹ * D_y * C_y.H⁻¹) * N_mat = C_y.H⁻¹ * (D_x - D_y) * C_y.H⁻¹ := by
      calc (C_y.H⁻¹ * D_y * C_y.H⁻¹) * N_mat
          = C_y.H⁻¹ * (D_y * ((C_y.H⁻¹ * C_y.H) * D_y⁻¹) * (C_y.H * C_y.H⁻¹)) * (D_x - D_y) * C_y.H⁻¹ := by
            simp only [N_mat, Matrix.mul_assoc]
        _ = C_y.H⁻¹ * (D_x - D_y) * C_y.H⁻¹ := by
            rw [hHy_inv_mul, Matrix.one_mul, hDy_mul_inv, Matrix.one_mul, hHy_mul_inv, Matrix.mul_one]
    rw [hterm, ← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel]
  let D_x_inv : Matrix (Fin j) (Fin j) ℝ := C_y.H⁻¹ * (1 + N_mat)⁻¹ * (C_y.H * D_y⁻¹ * C_y.H) * C_y.H⁻¹
  have hDx_mul_inv : D_x * D_x_inv = 1 := by
    have h1 : (C_y.H⁻¹ * D_x * C_y.H⁻¹) * ((1 + N_mat)⁻¹ * (C_y.H * D_y⁻¹ * C_y.H)) = 1 := by
      rw [hfac]
      calc (C_y.H⁻¹ * D_y * C_y.H⁻¹) * (1 + N_mat) * ((1 + N_mat)⁻¹ * (C_y.H * D_y⁻¹ * C_y.H))
          = (C_y.H⁻¹ * D_y * C_y.H⁻¹) * ((1 + N_mat) * (1 + N_mat)⁻¹) * (C_y.H * D_y⁻¹ * C_y.H) := by
            simp only [Matrix.mul_assoc]
        _ = C_y.H⁻¹ * (D_y * ((C_y.H⁻¹ * C_y.H) * D_y⁻¹)) * C_y.H := by
            rw [h1N_mul_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hHy_inv_mul, Matrix.one_mul, hDy_mul_inv, Matrix.mul_one, hHy_inv_mul]
    calc D_x * D_x_inv
        = C_y.H * ((C_y.H⁻¹ * D_x * C_y.H⁻¹) * ((1 + N_mat)⁻¹ * (C_y.H * D_y⁻¹ * C_y.H))) * C_y.H⁻¹ := by
          simp only [D_x_inv, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc C_y.H C_y.H⁻¹, hHy_mul_inv, Matrix.one_mul]
      _ = 1 := by rw [h1, Matrix.mul_one, hHy_mul_inv]
  have hDx_unit : IsUnit D_x := (Matrix.isUnit_iff_isUnit_det D_x).mpr <| isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have hdet1 := congrArg Matrix.det hDx_mul_inv
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hdet1; exact zero_ne_one hdet1
  have hDx_inv_eq : D_x⁻¹ = D_x_inv := by
    have hleft := Matrix.nonsing_inv_mul D_x ((Matrix.isUnit_iff_isUnit_det _).mp hDx_unit)
    calc D_x⁻¹ = D_x⁻¹ * (D_x * D_x_inv) := by rw [hDx_mul_inv, Matrix.mul_one]
      _ = (D_x⁻¹ * D_x) * D_x_inv := by rw [Matrix.mul_assoc]
      _ = D_x_inv := by rw [hleft, Matrix.one_mul]
  -- Bound `C_x.H * C_y.H⁻¹` and its transpose `C_y.H⁻¹ * C_x.H` by `5 / 4`.
  have hHRatio : ∀ v : Fin j → ℝ,
      dotProduct ((C_x.H * C_y.H⁻¹).mulVec v) ((C_x.H * C_y.H⁻¹).mulVec v) ≤ (5 / 4 : ℝ) ^ 2 * dotProduct v v := by
    intro v
    have h1 : ‖WithLp.toLp 2 ((C_x.H * C_y.H⁻¹).mulVec v)‖ ≤ (5 / 4 : ℝ) * ‖WithLp.toLp 2 v‖ := by
      have hsplit : WithLp.toLp 2 ((C_x.H * C_y.H⁻¹).mulVec v) =
          WithLp.toLp 2 v + WithLp.toLp 2 (((C_x.H - C_y.H) * C_y.H⁻¹).mulVec v) := by
        have hmat : C_x.H * C_y.H⁻¹ = 1 + (C_x.H - C_y.H) * C_y.H⁻¹ := by
          rw [Matrix.sub_mul, hHy_mul_inv]; abel
        ext k; rw [hmat]; simp [Matrix.add_mulVec, Matrix.one_mulVec]
      rw [hsplit]
      have htri := norm_add_le (WithLp.toLp 2 v) (WithLp.toLp 2 (((C_x.H - C_y.H) * C_y.H⁻¹).mulVec v))
      nlinarith [hH_osc v, norm_nonneg (WithLp.toLp 2 v)]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
  have hHRatioT : ∀ v : Fin j → ℝ,
      dotProduct ((C_y.H⁻¹ * C_x.H).mulVec v) ((C_y.H⁻¹ * C_x.H).mulVec v) ≤ (5 / 4 : ℝ) ^ 2 * dotProduct v v := by
    have htrans : (C_x.H * C_y.H⁻¹)ᵀ = C_y.H⁻¹ * C_x.H := by
      rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, C_y.hH_symm, C_x.hH_symm]
    simpa [htrans] using transpose_opNorm_le (C_x.H * C_y.H⁻¹) (5 / 4) (by norm_num) hHRatio
  refine ⟨hDx_unit, fun v ↦ ?_⟩
  have hHxDxHx : C_x.H * D_x⁻¹ * C_x.H =
      (C_x.H * C_y.H⁻¹) * ((1 + N_mat)⁻¹ * (C_y.H * D_y⁻¹ * C_y.H)) * (C_y.H⁻¹ * C_x.H) := by
    rw [hDx_inv_eq]; simp only [D_x_inv, Matrix.mul_assoc]
  rw [hHxDxHx]
  calc dotProduct (((C_x.H * C_y.H⁻¹) * ((1 + N_mat)⁻¹ * (C_y.H * D_y⁻¹ * C_y.H)) * (C_y.H⁻¹ * C_x.H)).mulVec v)
        (((C_x.H * C_y.H⁻¹) * ((1 + N_mat)⁻¹ * (C_y.H * D_y⁻¹ * C_y.H)) * (C_y.H⁻¹ * C_x.H)).mulVec v)
      ≤ (5 / 4 : ℝ) ^ 2 * dotProduct ((((1 + N_mat)⁻¹ * (C_y.H * D_y⁻¹ * C_y.H)) * (C_y.H⁻¹ * C_x.H)).mulVec v)
          ((((1 + N_mat)⁻¹ * (C_y.H * D_y⁻¹ * C_y.H)) * (C_y.H⁻¹ * C_x.H)).mulVec v) := by
        simpa [Matrix.mul_assoc, Matrix.mulVec_mulVec] using
          hHRatio ((((1 + N_mat)⁻¹ * (C_y.H * D_y⁻¹ * C_y.H)) * (C_y.H⁻¹ * C_x.H)).mulVec v)
    _ ≤ (5 / 4 : ℝ) ^ 2 * (4 * dotProduct (((C_y.H * D_y⁻¹ * C_y.H) * (C_y.H⁻¹ * C_x.H)).mulVec v)
          (((C_y.H * D_y⁻¹ * C_y.H) * (C_y.H⁻¹ * C_x.H)).mulVec v)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa [Matrix.mul_assoc, Matrix.mulVec_mulVec] using
          h1N_inv_bound (((C_y.H * D_y⁻¹ * C_y.H) * (C_y.H⁻¹ * C_x.H)).mulVec v)
    _ ≤ (5 / 4 : ℝ) ^ 2 * (4 * (C₀ ^ 2 * dotProduct ((C_y.H⁻¹ * C_x.H).mulVec v) ((C_y.H⁻¹ * C_x.H).mulVec v))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa [Matrix.mulVec_mulVec] using hDy_bound ((C_y.H⁻¹ * C_x.H).mulVec v)
    _ ≤ (5 / 4 : ℝ) ^ 2 * (4 * (C₀ ^ 2 * ((5 / 4 : ℝ) ^ 2 * dotProduct v v))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left (hHRatioT v) (sq_nonneg C₀)
    _ ≤ (4 * C₀) ^ 2 * dotProduct v v := by
        have hvv : 0 ≤ dotProduct v v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
        nlinarith [sq_nonneg C₀]

/-- **Step 8.4b (B4 helper 1)**: Exact polynomial formula for `(graphLift G₂) ∘ (graphLift G₁)⁻¹`
acting on a `NullGraph n N` `G_m`. Preserves `u` identically, so no matrix inversion is needed! -/
def graphLiftConjNullGraph {n N : ℕ} (G₁ G₂ G_m : NullGraph n N) : NullGraph n N where
  B := G_m.B + G₂.B - G₁.B + (1 / 2 : ℝ) • ((G₂.Z - G₁.Z)ᵀ * (G_m.Z - G₁.Z))
  b := G_m.b + G₂.b - G₁.b + (1 / 2 : ℝ) • ((G₂.Z - G₁.Z)ᵀ.mulVec (G_m.e - G₁.e))
  Z := G_m.Z + G₂.Z - G₁.Z
  e := G_m.e + G₂.e - G₁.e
  hnull := by
    have h1 := G₁.hnull
    have h2 := G₂.hnull
    have hm := G_m.hnull
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose, smul_add, smul_sub, smul_smul]
    have hhalf : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
    rw [hhalf, one_smul]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub]
    have h1' : (2 : ℝ) • G₁.B + (2 : ℝ) • G₁.Bᵀ - G₁.Zᵀ * G₁.Z = 0 :=
      sub_eq_zero.mpr (by rw [← smul_add]; exact h1)
    have h2' : (2 : ℝ) • G₂.B + (2 : ℝ) • G₂.Bᵀ - G₂.Zᵀ * G₂.Z = 0 :=
      sub_eq_zero.mpr (by rw [← smul_add]; exact h2)
    have hm' : (2 : ℝ) • G_m.B + (2 : ℝ) • G_m.Bᵀ - G_m.Zᵀ * G_m.Z = 0 :=
      sub_eq_zero.mpr (by rw [← smul_add]; exact hm)
    rw [← sub_eq_zero]
    simp only [one_smul]
    calc _ = ((2 : ℝ) • G_m.B + (2 : ℝ) • G_m.Bᵀ - G_m.Zᵀ * G_m.Z) +
          ((2 : ℝ) • G₂.B + (2 : ℝ) • G₂.Bᵀ - G₂.Zᵀ * G₂.Z) -
          ((2 : ℝ) • G₁.B + (2 : ℝ) • G₁.Bᵀ - G₁.Zᵀ * G₁.Z) := by abel
      _ = 0 := by rw [hm', h2', h1']; abel

lemma graphLiftConjNullGraph_toAffineSubspace {n N : ℕ} (G₁ G₂ G_m : NullGraph n N) :
    (graphLiftConjNullGraph G₁ G₂ G_m).toAffineSubspace =
      G_m.toAffineSubspace.map ((graphLift G₂).comp (graphLift G₁).inv).toEquiv.toAffineMap := by
  have hpt : ∀ u : Fin n → ℝ,
      ((graphLift G₂).comp (graphLift G₁).inv) (u, G_m.B.mulVec u + G_m.b, G_m.Z.mulVec u + G_m.e) =
      (u, (graphLiftConjNullGraph G₁ G₂ G_m).B.mulVec u + (graphLiftConjNullGraph G₁ G₂ G_m).b,
          (graphLiftConjNullGraph G₁ G₂ G_m).Z.mulVec u + (graphLiftConjNullGraph G₁ G₂ G_m).e) := by
    intro u
    change (graphLift G₂) ((graphLift G₁).inv (u, G_m.B.mulVec u + G_m.b, G_m.Z.mulVec u + G_m.e)) = _
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · ext i
      change (G_m.B.mulVec u + G_m.b - G₁.B.mulVec u -
          (1 / 2 : ℝ) • G₁.Zᵀ.mulVec (G_m.Z.mulVec u + G_m.e - G₁.Z.mulVec u - G₁.e) - G₁.b +
          G₂.B.mulVec u + (1 / 2 : ℝ) • G₂.Zᵀ.mulVec (G_m.Z.mulVec u + G_m.e - G₁.Z.mulVec u - G₁.e) + G₂.b) i = _
      dsimp only [graphLiftConjNullGraph]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mulVec, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub,
        Matrix.mulVec_mulVec, Matrix.transpose_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, mul_add, mul_sub]
      ring
    · ext i
      change (G_m.Z.mulVec u + G_m.e - G₁.Z.mulVec u - G₁.e + G₂.Z.mulVec u + G₂.e) i = _
      dsimp only [graphLiftConjNullGraph]
      simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Pi.add_apply, Pi.sub_apply]
      ring
  ext p
  rw [NullGraph.mem_toAffineSubspace_iff, AffineSubspace.mem_map]
  constructor
  · rintro ⟨hv, he⟩
    refine ⟨(p.1, G_m.B.mulVec p.1 + G_m.b, G_m.Z.mulVec p.1 + G_m.e),
      (G_m.mem_toAffineSubspace_iff _).mpr ⟨rfl, rfl⟩, ?_⟩
    rw [show (((graphLift G₂).comp (graphLift G₁).inv).toEquiv.toAffineMap _) =
        ((graphLift G₂).comp (graphLift G₁).inv) _ from rfl, hpt p.1]
    exact Prod.ext rfl (Prod.ext hv.symm he.symm)
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨hqv, hqe⟩ := (G_m.mem_toAffineSubspace_iff q).mp hq
    have hq_eq : q = (q.1, G_m.B.mulVec q.1 + G_m.b, G_m.Z.mulVec q.1 + G_m.e) :=
      Prod.ext rfl (Prod.ext hqv hqe)
    rw [hq_eq]
    rw [show (((graphLift G₂).comp (graphLift G₁).inv).toEquiv.toAffineMap _) =
        ((graphLift G₂).comp (graphLift G₁).inv) _ from rfl, hpt q.1]
    exact ⟨rfl, rfl⟩

/-- Coordinate representation of an affine map on `QSpace n N` by its images of the standard basis
and its value at `0`. -/
abbrev QLinRaw (n N : ℕ) :=
  (Fin n → QSpace n N) × (Fin n → QSpace n N) × (Fin (N - n) → QSpace n N) × QSpace n N

def evalQLinLinear {n N : ℕ} (r : QLinRaw n N) : QSpace n N →ₗ[ℝ] QSpace n N where
  toFun p :=
    (∑ i : Fin n, p.1 i • r.1 i) +
    (∑ i : Fin n, p.2.1 i • r.2.1 i) +
    (∑ k : Fin (N - n), p.2.2 k • r.2.2.1 k)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul,
      ← Finset.smul_sum, smul_add, RingHom.id_apply]

def evalQLinRaw {n N : ℕ} (r : QLinRaw n N) (p : QSpace n N) : QSpace n N :=
  r.2.2.2 + evalQLinLinear r p

def toQLinRaw {n N : ℕ} (g : AffineQGroup n N) : QLinRaw n N :=
  (fun i ↦ g.toEquiv.linear (Pi.single i 1, 0, 0),
   fun i ↦ g.toEquiv.linear (0, Pi.single i 1, 0),
   fun k ↦ g.toEquiv.linear (0, 0, Pi.single k 1),
   g 0)

lemma evalQLinRaw_toQLinRaw {n N : ℕ} (g : AffineQGroup n N) (p : QSpace n N) :
    evalQLinRaw (toQLinRaw g) p = g p := by
  have hp_decomp : p = (∑ i : Fin n, p.1 i • ((Pi.single i (1 : ℝ), (0 : Fin n → ℝ), (0 : Fin (N - n) → ℝ)) : QSpace n N)) +
      (∑ i : Fin n, p.2.1 i • (((0 : Fin n → ℝ), Pi.single i (1 : ℝ), (0 : Fin (N - n) → ℝ)) : QSpace n N)) +
      (∑ k : Fin (N - n), p.2.2 k • (((0 : Fin n → ℝ), (0 : Fin n → ℝ), Pi.single k (1 : ℝ)) : QSpace n N)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      (ext j; simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
        Prod.smul_snd, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        mul_zero, Finset.sum_const_zero, add_zero, zero_add, Pi.single_apply, mul_ite, mul_one,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte])
  have hg_lin : g p = g 0 + g.toEquiv.linear p := by
    have h1 := g.toEquiv.map_vadd (0 : QSpace n N) p
    simp only [vadd_eq_add, add_zero] at h1
    rw [h1, add_comm]
  rw [hg_lin]
  conv_rhs => rw [hp_decomp]
  simp only [evalQLinRaw, evalQLinLinear, toQLinRaw, LinearMap.coe_mk, AddHom.coe_mk,
    map_add, map_sum, map_smul]

/-- Non-degeneracy of `QForm`: any linear endomorphism of `QSpace n N` preserving `QForm` is injective. -/
lemma qForm_linear_injective {n N : ℕ} (L : QSpace n N →ₗ[ℝ] QSpace n N)
    (hQ : ∀ p : QSpace n N, QForm (L p) = QForm p) :
    Function.Injective L := by
  have hBi : ∀ p q : QSpace n N, QBi (L p) (L q) = QBi p q := fun p q ↦ by
    have h1 := hQ (p + q)
    rw [map_add, QForm_add, QForm_add, hQ p, hQ q] at h1
    linarith
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hzero : ∀ q : QSpace n N, QBi p q = 0 := fun q ↦ by
    rw [← hBi p q, hp]; simp [QBi]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext i
    have := hzero (0, Pi.single i 1, 0)
    simp [QBi, dotProduct, Pi.single_apply] at this
    exact this
  · ext i
    have := hzero (Pi.single i 1, 0, 0)
    simp [QBi, dotProduct, Pi.single_apply] at this
    exact this
  · ext k
    have := hzero (0, 0, Pi.single k 1)
    simp [QBi, dotProduct, Pi.single_apply] at this
    exact this

noncomputable def ofQLinRaw {n N : ℕ} (r : QLinRaw n N)
    (hQ : ∀ p q : QSpace n N, QForm (evalQLinRaw r p - evalQLinRaw r q) = QForm (p - q)) :
    AffineQGroup n N :=
  have hL_Q : ∀ p : QSpace n N, QForm (evalQLinLinear r p) = QForm p := fun p ↦ by
    have h1 := hQ p 0
    simp only [evalQLinRaw, map_zero, add_zero, add_sub_cancel_left, sub_zero] at h1
    exact h1
  let eL : QSpace n N ≃ₗ[ℝ] QSpace n N :=
    LinearEquiv.ofInjectiveEndo (evalQLinLinear r) (qForm_linear_injective _ hL_Q)
  { toEquiv :=
      { toFun := evalQLinRaw r
        invFun := fun y ↦ eL.symm (y - r.2.2.2)
        left_inv := fun p ↦ by
          change eL.symm (r.2.2.2 + eL p - r.2.2.2) = p
          rw [add_sub_cancel_left, eL.symm_apply_apply]
        right_inv := fun y ↦ by
          change r.2.2.2 + eL (eL.symm (y - r.2.2.2)) = y
          rw [eL.apply_symm_apply, add_sub_cancel]
        linear := eL
        map_vadd' := fun p v ↦ by
          change r.2.2.2 + eL (v + p) = eL v + (r.2.2.2 + eL p)
          rw [map_add]; abel }
    map_QForm := hQ }

lemma continuous_evalQLinRaw {n N : ℕ} (p : QSpace n N) :
    Continuous (fun r : QLinRaw n N ↦ evalQLinRaw r p) := by
  have h1 : Continuous (fun r : QLinRaw n N ↦ ∑ i : Fin n, p.1 i • r.1 i) := by
    suffices ∀ s : Finset (Fin n), Continuous (fun r : QLinRaw n N ↦ ∑ i ∈ s, p.1 i • r.1 i) from this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous (fun _ : QLinRaw n N ↦ (0 : QSpace n N)))
    | insert i s his ih =>
      have heq : (fun r : QLinRaw n N ↦ ∑ j ∈ insert i s, p.1 j • r.1 j) =
          fun r ↦ p.1 i • r.1 i + ∑ j ∈ s, p.1 j • r.1 j := by funext r; exact Finset.sum_insert his
      rw [heq]
      have hterm : Continuous (fun r : QLinRaw n N ↦ p.1 i • r.1 i) :=
        (continuous_const : Continuous (fun _ : QLinRaw n N ↦ p.1 i)).smul
          ((continuous_apply i).comp (continuous_fst : Continuous (fun r : QLinRaw n N ↦ r.1)))
      exact hterm.add ih
  have h2 : Continuous (fun r : QLinRaw n N ↦ ∑ i : Fin n, p.2.1 i • r.2.1 i) := by
    suffices ∀ s : Finset (Fin n), Continuous (fun r : QLinRaw n N ↦ ∑ i ∈ s, p.2.1 i • r.2.1 i) from this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous (fun _ : QLinRaw n N ↦ (0 : QSpace n N)))
    | insert i s his ih =>
      have heq : (fun r : QLinRaw n N ↦ ∑ j ∈ insert i s, p.2.1 j • r.2.1 j) =
          fun r ↦ p.2.1 i • r.2.1 i + ∑ j ∈ s, p.2.1 j • r.2.1 j := by funext r; exact Finset.sum_insert his
      rw [heq]
      have hterm : Continuous (fun r : QLinRaw n N ↦ p.2.1 i • r.2.1 i) :=
        (continuous_const : Continuous (fun _ : QLinRaw n N ↦ p.2.1 i)).smul
          ((continuous_apply i).comp (continuous_fst.comp (continuous_snd : Continuous (fun r : QLinRaw n N ↦ r.2))))
      exact hterm.add ih
  have h3 : Continuous (fun r : QLinRaw n N ↦ ∑ k : Fin (N - n), p.2.2 k • r.2.2.1 k) := by
    suffices ∀ s : Finset (Fin (N - n)), Continuous (fun r : QLinRaw n N ↦ ∑ k ∈ s, p.2.2 k • r.2.2.1 k) from this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous (fun _ : QLinRaw n N ↦ (0 : QSpace n N)))
    | insert k s hks ih =>
      have heq : (fun r : QLinRaw n N ↦ ∑ j ∈ insert k s, p.2.2 j • r.2.2.1 j) =
          fun r ↦ p.2.2 k • r.2.2.1 k + ∑ j ∈ s, p.2.2 j • r.2.2.1 j := by funext r; exact Finset.sum_insert hks
      rw [heq]
      have hterm : Continuous (fun r : QLinRaw n N ↦ p.2.2 k • r.2.2.1 k) :=
        (continuous_const : Continuous (fun _ : QLinRaw n N ↦ p.2.2 k)).smul
          ((continuous_apply k).comp (continuous_fst.comp (continuous_snd.comp (continuous_snd : Continuous (fun r : QLinRaw n N ↦ r.2)))))
      exact hterm.add ih
  exact (continuous_snd.comp (continuous_snd.comp (continuous_snd : Continuous (fun r : QLinRaw n N ↦ r.2)))).add ((h1.add h2).add h3)

lemma toQLinRaw_entry_bound {n N : ℕ} (g : AffineQGroup n N) (M : ℝ) (hM : 0 ≤ M)
    (hg : g.Within M) :
    (∀ i : Fin n, qCompNorm ((toQLinRaw g).1 i) ≤ 3 * M + 1) ∧
    (∀ i : Fin n, qCompNorm ((toQLinRaw g).2.1 i) ≤ 3 * M + 1) ∧
    (∀ k : Fin (N - n), qCompNorm ((toQLinRaw g).2.2.1 k) ≤ 3 * M + 1) ∧
    qCompNorm (toQLinRaw g).2.2.2 ≤ 3 * M + 1 := by
  have hg0 : qCompNorm (g 0) ≤ M := by
    have h1 := (AffineQGroup.within_iff_qCompNorm g M).mp hg 0
    simpa [qCompNorm] using h1
  have hlin_le : ∀ e : QSpace n N, ‖e.1‖ + ‖e.2.1‖ + ‖e.2.2‖ ≤ 1 →
      qCompNorm (g.toEquiv.linear e) ≤ 3 * M + 1 := fun e he ↦ by
    have h1 := (AffineQGroup.within_iff_qCompNorm g M).mp hg e
    have h2 : g.toEquiv.linear e = (g e - e) + e + (-(g 0)) := by
      have hv := g.toEquiv.map_vadd (0 : QSpace n N) e
      simp only [vadd_eq_add, add_zero] at hv
      rw [hv]; abel
    rw [h2]
    have htri1 := qCompNorm_add_le ((g e - e) + e) (-(g 0))
    have htri2 := qCompNorm_add_le (g e - e) e
    have hneg : qCompNorm (-(g 0)) = qCompNorm (g 0) := by simp [qCompNorm]
    have he_norm : qCompNorm e ≤ 1 := by simpa [qCompNorm] using he
    have hge_le : qCompNorm (g e - e) ≤ 2 * M := by
      have h1' : qCompNorm (g e - e) ≤ M * (1 + (‖e.1‖ + ‖e.2.1‖ + ‖e.2.2‖)) := h1
      have : 1 + (‖e.1‖ + ‖e.2.1‖ + ‖e.2.2‖) ≤ 2 := by linarith
      exact h1'.trans (by nlinarith)
    linarith
  have hsingle_le : ∀ {d : ℕ} (i : Fin d), ‖(Pi.single i (1 : ℝ) : Fin d → ℝ)‖ ≤ 1 := fun i ↦ by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro j
    by_cases hji : j = i <;> simp [hji]
  refine ⟨fun i ↦ hlin_le _ (by simpa using hsingle_le i),
    fun i ↦ hlin_le _ (by simpa using hsingle_le i),
    fun k ↦ hlin_le _ (by simpa using hsingle_le k), ?_⟩
  change qCompNorm (g 0) ≤ 3 * M + 1
  linarith

abbrev NullRaw (n N : ℕ) :=
  Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × Matrix (Fin (N - n)) (Fin n) ℝ × (Fin (N - n) → ℝ)

abbrev MarkParam (n N k₀ m : ℕ) :=
  (Fin k₀ → NullRaw n N) × (Fin k₀ → QLinRaw n N) ×
  (Fin k₀ → Fin m → Matrix (Fin n) (Fin n) ℝ) × (Fin k₀ → Fin m → Matrix (Fin n) (Fin n) ℝ)

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 2400000 in
/-- **Step 8.4b (B4)**: Compact-parameter uniform mark selection.
Over the compact set of bounded `k₀`-tuples `(P_in, A_in, X, C)` with `|det| ≥ δ_in`,
there exist UNIFORM `δ_out > 0` and `K_out > 0` (independent of the specific tuple!) such that
every tuple admits a perturbation `T₀` (`T₀.Within η`) keeping all `applyCorrections` outputs
entrywise bounded by `K_out` (and operator-norm bounded by `K_out`) with `|det| > δ_out`. -/
theorem uniform_mark_selection_compact {n N s k₀ m : ℕ} (hcodim : n < N)
    (a : Fin s → QSpace n N)
    (K_in M_trans δ_in η : ℝ) (_hKin : 0 ≤ K_in) (hM : 0 ≤ M_trans) (hδ_in : 0 < δ_in) (hη : 0 < η) :
    ∃ δ_out : ℝ, ∃ K_out : ℝ, 0 < δ_out ∧ 0 < K_out ∧
      ∀ (P_in : Fin k₀ → NullGraph n N)
        (A_in : Fin k₀ → AffineQGroup n N)
        (X : Fin k₀ → Fin m → Matrix (Fin n) (Fin n) ℝ)
        (C : Fin k₀ → Fin m → Matrix (Fin n) (Fin n) ℝ),
        (∀ i, (∀ r c, |(P_in i).B r c| ≤ K_in) ∧ (∀ r, |(P_in i).b r| ≤ K_in) ∧
              (∀ r c, |(P_in i).Z r c| ≤ K_in) ∧ (∀ r, |(P_in i).e r| ≤ K_in)) →
        (∀ i, (A_in i).Within M_trans) →
        (∀ i α, X i α ∈ isometrySpace n n) →
        (∀ i α, C i α ∈ resolventClosure n) →
        (∀ i α, δ_in ≤ |(1 - C i α + (2 : ℝ) • ((X i α)ᵀ * (P_in i).B * X i α) * C i α).det|) →
        ∃ T₀ : AffineQGroup n N, T₀.Within η ∧
          ∀ (i : Fin k₀) (sub : List (Fin s)), sub.Nodup →
            ∃ G_out : NullGraph n N,
              G_out.toAffineSubspace =
                applyCorrections (fun l ↦ A_in i (T₀ (a l))) sub (P_in i).toAffineSubspace ∧
              ((∀ r c, |G_out.B r c| ≤ K_out) ∧ (∀ r, |G_out.b r| ≤ K_out) ∧
               (∀ r c, |G_out.Z r c| ≤ K_out) ∧ (∀ r, |G_out.e r| ≤ K_out)) ∧
              (∀ v, dotProduct (G_out.B.mulVec v) (G_out.B.mulVec v) ≤ K_out ^ 2 * dotProduct v v) ∧
              (∀ α, δ_out < |(1 - C i α + (2 : ℝ) • ((X i α)ᵀ * G_out.B * X i α) * C i α).det|) := by
  classical
  have : Fintype {sub : List (Fin s) // sub.Nodup} := Fintype.ofFinite _
  -- Concrete finite-dimensional ambient space `MarkParam n N k₀ m` and compact parameter set `Ω_param`.
  let M_box : ℝ := 3 * M_trans + 1
  have hM_box_nn : 0 ≤ M_box := by positivity
  let QBox : Set (QSpace n N) :=
    (Set.pi Set.univ fun _ ↦ Set.Icc (-M_box) M_box) ×ˢ
    ((Set.pi Set.univ fun _ ↦ Set.Icc (-M_box) M_box) ×ˢ
     (Set.pi Set.univ fun _ ↦ Set.Icc (-M_box) M_box))
  have hQBox_comp : IsCompact QBox :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  let NullBox : Set (NullRaw n N) :=
    (Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-K_in) K_in) ×ˢ
    ((Set.pi Set.univ fun _ ↦ Set.Icc (-K_in) K_in) ×ˢ
     ((Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-K_in) K_in) ×ˢ
      (Set.pi Set.univ fun _ ↦ Set.Icc (-K_in) K_in)))
  have hNullBox_comp : IsCompact NullBox :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
          (isCompact_univ_pi fun _ ↦ isCompact_Icc)))
  let LinBox : Set (QLinRaw n N) :=
    (Set.pi Set.univ fun _ ↦ QBox) ×ˢ ((Set.pi Set.univ fun _ ↦ QBox) ×ˢ ((Set.pi Set.univ fun _ ↦ QBox) ×ˢ QBox))
  have hLinBox_comp : IsCompact LinBox :=
    (isCompact_univ_pi fun _ ↦ hQBox_comp).prod
      ((isCompact_univ_pi fun _ ↦ hQBox_comp).prod
        ((isCompact_univ_pi fun _ ↦ hQBox_comp).prod hQBox_comp))
  let AmbBox : Set (MarkParam n N k₀ m) :=
    (Set.pi Set.univ fun _ ↦ NullBox) ×ˢ
    ((Set.pi Set.univ fun _ ↦ LinBox) ×ˢ
     ((Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ isometrySpace n n) ×ˢ
      (Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ resolventClosure n)))
  have hAmbBox_comp : IsCompact AmbBox :=
    (isCompact_univ_pi fun _ ↦ hNullBox_comp).prod
      ((isCompact_univ_pi fun _ ↦ hLinBox_comp).prod
        ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isometrySpace_isCompact n n).prod
          (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ resolventClosure_isCompact n)))
  let Ω_param : Set (MarkParam n N k₀ m) :=
    {ω ∈ AmbBox |
      (∀ i, (2 : ℝ) • ((ω.1 i).1 + (ω.1 i).1ᵀ) = (ω.1 i).2.2.1ᵀ * (ω.1 i).2.2.1) ∧
      (∀ i p q, QForm (evalQLinRaw (ω.2.1 i) p - evalQLinRaw (ω.2.1 i) q) = QForm (p - q)) ∧
      (∀ i α, δ_in ≤ |(1 - ω.2.2.2 i α + (2 : ℝ) • ((ω.2.2.1 i α)ᵀ * (ω.1 i).1 * ω.2.2.1 i α) * ω.2.2.2 i α).det|)}
  have hQForm_cont : Continuous (QForm (n := n) (N := N)) := by
    unfold QForm
    have hdot1 : Continuous (fun p : QSpace n N ↦ dotProduct p.1 p.2.1) := by
      suffices ∀ s : Finset (Fin n), Continuous (fun p : QSpace n N ↦ ∑ i ∈ s, p.1 i * p.2.1 i) from this Finset.univ
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert i s his ih =>
        have heq : (fun p : QSpace n N ↦ ∑ j ∈ insert i s, p.1 j * p.2.1 j) =
            fun p ↦ p.1 i * p.2.1 i + ∑ j ∈ s, p.1 j * p.2.1 j := by funext p; exact Finset.sum_insert his
        rw [heq]; exact (((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).add ih
    have hdot2 : Continuous (fun p : QSpace n N ↦ dotProduct p.2.2 p.2.2) := by
      suffices ∀ s : Finset (Fin (N - n)), Continuous (fun p : QSpace n N ↦ ∑ k ∈ s, p.2.2 k * p.2.2 k) from this Finset.univ
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert k s hks ih =>
        have heq : (fun p : QSpace n N ↦ ∑ j ∈ insert k s, p.2.2 j * p.2.2 j) =
            fun p ↦ p.2.2 k * p.2.2 k + ∑ j ∈ s, p.2.2 j * p.2.2 j := by funext p; exact Finset.sum_insert hks
        rw [heq]; exact (((continuous_apply k).comp (continuous_snd.comp continuous_snd)).mul ((continuous_apply k).comp (continuous_snd.comp continuous_snd))).add ih
    exact (continuous_const.mul hdot1).sub hdot2
  have hΩ_closed : IsClosed {ω : MarkParam n N k₀ m |
      (∀ i, (2 : ℝ) • ((ω.1 i).1 + (ω.1 i).1ᵀ) = (ω.1 i).2.2.1ᵀ * (ω.1 i).2.2.1) ∧
      (∀ i p q, QForm (evalQLinRaw (ω.2.1 i) p - evalQLinRaw (ω.2.1 i) q) = QForm (p - q)) ∧
      (∀ i α, δ_in ≤ |(1 - ω.2.2.2 i α + (2 : ℝ) • ((ω.2.2.1 i α)ᵀ * (ω.1 i).1 * ω.2.2.1 i α) * ω.2.2.2 i α).det|)} := by
    have h1 : IsClosed {ω : MarkParam n N k₀ m | ∀ i, (2 : ℝ) • ((ω.1 i).1 + (ω.1 i).1ᵀ) = (ω.1 i).2.2.1ᵀ * (ω.1 i).2.2.1} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun i ↦ ?_
      have hB : Continuous (fun ω : MarkParam n N k₀ m ↦ (ω.1 i).1) := continuous_fst.comp ((continuous_apply i).comp continuous_fst)
      have hZ : Continuous (fun ω : MarkParam n N k₀ m ↦ (ω.1 i).2.2.1) :=
        continuous_fst.comp (continuous_snd.comp (continuous_snd.comp ((continuous_apply i).comp continuous_fst)))
      have hBT : Continuous (fun ω : MarkParam n N k₀ m ↦ (ω.1 i).1ᵀ) :=
        continuous_pi fun r ↦ continuous_pi fun c ↦ (continuous_apply r).comp ((continuous_apply c).comp hB)
      have hZTZ : Continuous (fun ω : MarkParam n N k₀ m ↦ (ω.1 i).2.2.1ᵀ * (ω.1 i).2.2.1) := by
        refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        suffices ∀ s : Finset (Fin (N - n)), Continuous (fun ω : MarkParam n N k₀ m ↦ ∑ k ∈ s, (ω.1 i).2.2.1 k r * (ω.1 i).2.2.1 k c) from this Finset.univ
        intro s; induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert k s hks ih =>
          have heq : (fun ω : MarkParam n N k₀ m ↦ ∑ j ∈ insert k s, (ω.1 i).2.2.1 j r * (ω.1 i).2.2.1 j c) =
              fun ω ↦ (ω.1 i).2.2.1 k r * (ω.1 i).2.2.1 k c + ∑ j ∈ s, (ω.1 i).2.2.1 j r * (ω.1 i).2.2.1 j c := by
            funext ω; exact Finset.sum_insert hks
          rw [heq]
          exact (((continuous_apply r).comp ((continuous_apply k).comp hZ)).mul
            ((continuous_apply c).comp ((continuous_apply k).comp hZ))).add ih
      exact isClosed_eq ((continuous_const : Continuous (fun _ : MarkParam n N k₀ m ↦ (2 : ℝ))).smul (hB.add hBT)) hZTZ
    have h2 : IsClosed {ω : MarkParam n N k₀ m | ∀ i p q, QForm (evalQLinRaw (ω.2.1 i) p - evalQLinRaw (ω.2.1 i) q) = QForm (p - q)} := by
      simp_rw [Set.ofPred_forall]
      refine isClosed_iInter fun i ↦ isClosed_iInter fun p ↦ isClosed_iInter fun q ↦ ?_
      have hAi : Continuous (fun ω : MarkParam n N k₀ m ↦ ω.2.1 i) := (continuous_apply i).comp (continuous_fst.comp continuous_snd)
      exact isClosed_eq (hQForm_cont.comp (((continuous_evalQLinRaw p).comp hAi).sub ((continuous_evalQLinRaw q).comp hAi)))
        continuous_const
    have h3 : IsClosed {ω : MarkParam n N k₀ m | ∀ i α, δ_in ≤ |(1 - ω.2.2.2 i α + (2 : ℝ) • ((ω.2.2.1 i α)ᵀ * (ω.1 i).1 * ω.2.2.1 i α) * ω.2.2.2 i α).det|} := by
      simp_rw [Set.ofPred_forall]
      refine isClosed_iInter fun i ↦ isClosed_iInter fun α ↦ ?_
      have hB : Continuous (fun ω : MarkParam n N k₀ m ↦ (ω.1 i).1) := continuous_fst.comp ((continuous_apply i).comp continuous_fst)
      have hX : Continuous (fun ω : MarkParam n N k₀ m ↦ ω.2.2.1 i α) :=
        (continuous_apply α).comp ((continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
      have hC : Continuous (fun ω : MarkParam n N k₀ m ↦ ω.2.2.2 i α) :=
        (continuous_apply α).comp ((continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
      have hXT : Continuous (fun ω : MarkParam n N k₀ m ↦ (ω.2.2.1 i α)ᵀ) :=
        continuous_pi fun r ↦ continuous_pi fun c ↦ (continuous_apply r).comp ((continuous_apply c).comp hX)
      have hM : Continuous (fun ω : MarkParam n N k₀ m ↦ 1 - ω.2.2.2 i α + (2 : ℝ) • ((ω.2.2.1 i α)ᵀ * (ω.1 i).1 * ω.2.2.1 i α) * ω.2.2.2 i α) :=
        (continuous_const.sub hC).add (((continuous_const : Continuous (fun _ : MarkParam n N k₀ m ↦ (2 : ℝ))).smul ((hXT.mul hB).mul hX)).mul hC)
      have hdet : Continuous (fun ω : MarkParam n N k₀ m ↦ (1 - ω.2.2.2 i α + (2 : ℝ) • ((ω.2.2.1 i α)ᵀ * (ω.1 i).1 * ω.2.2.1 i α) * ω.2.2.2 i α).det) := by
        have hcont_det : Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
          have heq : (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) =
              fun M ↦ ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin n, M (σ k) k := by
            funext M; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
          rw [heq]
          have hprod : ∀ (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)),
              Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ∏ k ∈ s, M (σ k) k) := by
            intro σ s; induction s using Finset.induction_on with
            | empty => simpa using continuous_const
            | insert k s hks ih =>
              have h1 : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ∏ j ∈ insert k s, M (σ j) j) =
                  fun M ↦ M (σ k) k * ∏ j ∈ s, M (σ j) j := by funext M; exact Finset.prod_insert hks
              rw [h1]
              exact ((continuous_apply k).comp (continuous_apply (σ k) : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M (σ k)))).mul ih
          suffices ∀ s : Finset (Equiv.Perm (Fin n)),
              Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ∑ σ ∈ s, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin n, M (σ k) k) from
            this Finset.univ
          intro s; induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert σ s hσs ih =>
            have h1 : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ∑ τ ∈ insert σ s, ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ k : Fin n, M (τ k) k) =
                fun M ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin n, M (σ k) k + ∑ τ ∈ s, ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ k : Fin n, M (τ k) k := by
              funext M; exact Finset.sum_insert hσs
            rw [h1]; exact (continuous_const.mul (hprod σ Finset.univ)).add ih
        exact hcont_det.comp hM
      exact isClosed_le continuous_const hdet.abs
    exact h1.inter (h2.inter h3)
  have hΩ_comp : IsCompact Ω_param := hAmbBox_comp.inter_right hΩ_closed
  -- Decode any `ω ∈ Ω_param` into `(P_ω, A_ω, X_ω, C_ω)`.
  let decodeP : (ω : MarkParam n N k₀ m) → ω ∈ Ω_param → Fin k₀ → NullGraph n N := fun ω hω i ↦
    { B := (ω.1 i).1, b := (ω.1 i).2.1, Z := (ω.1 i).2.2.1, e := (ω.1 i).2.2.2, hnull := hω.2.1 i }
  let decodeA : (ω : MarkParam n N k₀ m) → ω ∈ Ω_param → Fin k₀ → AffineQGroup n N := fun ω hω i ↦
    ofQLinRaw (ω.2.1 i) (hω.2.2.1 i)
  -- For each `ω₀ ∈ Ω_param`, obtain `T₀`, `δ_ω₀`, `K_ω₀`, and an open neighborhood `U_ω₀` of `ω₀`
  -- on which the SAME `T₀` works with `δ_ω₀ / 2` and `K_ω₀ + 1`.
  have hloc : ∀ ω₀ : MarkParam n N k₀ m, ω₀ ∈ Ω_param →
      ∃ (U : Set (MarkParam n N k₀ m)) (T₀ : AffineQGroup n N) (δ_u K_u : ℝ),
        IsOpen U ∧ ω₀ ∈ U ∧ 0 < δ_u ∧ 0 < K_u ∧ T₀.Within η ∧
        ∀ ω (hω : ω ∈ U ∩ Ω_param),
          ∀ (i : Fin k₀) (sub : List (Fin s)), sub.Nodup →
            ∃ G_out : NullGraph n N,
              G_out.toAffineSubspace =
                applyCorrections (fun l ↦ decodeA ω hω.2 i (T₀ (a l))) sub (decodeP ω hω.2 i).toAffineSubspace ∧
              ((∀ r c, |G_out.B r c| ≤ K_u) ∧ (∀ r, |G_out.b r| ≤ K_u) ∧
               (∀ r c, |G_out.Z r c| ≤ K_u) ∧ (∀ r, |G_out.e r| ≤ K_u)) ∧
              (∀ v, dotProduct (G_out.B.mulVec v) (G_out.B.mulVec v) ≤ K_u ^ 2 * dotProduct v v) ∧
              (∀ α, δ_u < |(1 - ω.2.2.2 i α + (2 : ℝ) • ((ω.2.2.1 i α)ᵀ * G_out.B * ω.2.2.1 i α) * ω.2.2.2 i α).det|) := by
    intro ω₀ hω₀
    let P₀ := decodeP ω₀ hω₀
    let A₀ := decodeA ω₀ hω₀
    obtain ⟨T₀, δ₀, K₀, hδ₀, hK₀, hT₀_w, hT₀_reg, hT₀_out⟩ :=
      uniform_mark_selection_reg hcodim a P₀ A₀ ω₀.2.2.1 ω₀.2.2.2 (δ_in / 2) η (half_pos hδ_in) hη
        (fun i α ↦ hω₀.1.2.2.1 i (Set.mem_univ i) α (Set.mem_univ α))
        (fun i α ↦ hω₀.1.2.2.2 i (Set.mem_univ i) α (Set.mem_univ α))
        (fun i α ↦ lt_of_lt_of_le (half_lt_self hδ_in) (hω₀.2.2.2 i α))
    -- Extract `(mode, r)` from `hT₀_reg` for each `(i, sub)`.
    let modeOf : Fin k₀ → {sub : List (Fin s) // sub.Nodup} → List Bool := fun i sub ↦
      (hT₀_reg i sub.1 sub.2).choose
    let rOf : Fin k₀ → {sub : List (Fin s) // sub.Nodup} → ℝ := fun i sub ↦
      (hT₀_reg i sub.1 sub.2).choose_spec.choose
    have hrOf_pos : ∀ i sub, 0 < rOf i sub := fun i sub ↦
      (hT₀_reg i sub.1 sub.2).choose_spec.choose_spec.1
    have hmodeOf_spec : ∀ i sub T, T₀.InOpenBall (rOf i sub) T →
        (P₀ i).MatchesMode (fun l ↦ A₀ i (T (a l))) (modeOf i sub) sub.1 := fun i sub ↦
      (hT₀_reg i sub.1 sub.2).choose_spec.choose_spec.2
    -- Define the continuous transport `T_of ω i` for `ω : Param` (using `evalQLinRaw` and `graphLiftRaw`).
    let graphLiftInvRaw : NullRaw n N → QSpace n N → QSpace n N := fun G p ↦
      (p.1, p.2.1 - G.1.mulVec p.1 - (1 / 2 : ℝ) • G.2.2.1ᵀ.mulVec (p.2.2 - G.2.2.1.mulVec p.1 - G.2.2.2) - G.2.1,
       p.2.2 - G.2.2.1.mulVec p.1 - G.2.2.2)
    let ptsOf : MarkParam n N k₀ m → Fin k₀ → Fin s → QSpace n N := fun ω i l ↦
      (graphLift (P₀ i)) (graphLiftInvRaw (ω.1 i) (evalQLinRaw (ω.2.1 i) (T₀ (a l))))
    have hpts_at_ω₀ : ∀ i l, ptsOf ω₀ i l = A₀ i (T₀ (a l)) := fun i l ↦ by
      dsimp only [ptsOf, graphLiftInvRaw]
      change (graphLift (P₀ i)) ((graphLift (P₀ i)).inv (A₀ i (T₀ (a l)))) = A₀ i (T₀ (a l))
      exact (graphLift (P₀ i)).toEquiv.apply_symm_apply _
    have hpts_cont : ∀ i l, Continuous (fun ω : MarkParam n N k₀ m ↦ ptsOf ω i l) := by
      intro i l
      have hG_B : Continuous (fun ω : MarkParam n N k₀ m ↦ (ω.1 i).1) := continuous_fst.comp ((continuous_apply i).comp continuous_fst)
      have hG_b : Continuous (fun ω : MarkParam n N k₀ m ↦ (ω.1 i).2.1) := continuous_fst.comp (continuous_snd.comp ((continuous_apply i).comp continuous_fst))
      have hG_Z : Continuous (fun ω : MarkParam n N k₀ m ↦ (ω.1 i).2.2.1) := continuous_fst.comp (continuous_snd.comp (continuous_snd.comp ((continuous_apply i).comp continuous_fst)))
      have hG_e : Continuous (fun ω : MarkParam n N k₀ m ↦ (ω.1 i).2.2.2) := continuous_snd.comp (continuous_snd.comp (continuous_snd.comp ((continuous_apply i).comp continuous_fst)))
      have hAi : Continuous (fun ω : MarkParam n N k₀ m ↦ evalQLinRaw (ω.2.1 i) (T₀ (a l))) :=
        (continuous_evalQLinRaw (T₀ (a l))).comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
      have hinv_cont : Continuous (fun ω : MarkParam n N k₀ m ↦ graphLiftInvRaw (ω.1 i) (evalQLinRaw (ω.2.1 i) (T₀ (a l)))) := by
        refine (continuous_fst.comp hAi).prodMk (Continuous.prodMk ?_ ?_)
        · have hZT : Continuous (fun ω : MarkParam n N k₀ m ↦ (ω.1 i).2.2.1ᵀ) :=
            continuous_pi fun r ↦ continuous_pi fun c ↦ (continuous_apply r).comp ((continuous_apply c).comp hG_Z)
          have h1 : Continuous (fun ω : MarkParam n N k₀ m ↦ (ω.1 i).1.mulVec (evalQLinRaw (ω.2.1 i) (T₀ (a l))).1) :=
            continuous_iff_continuousAt.mpr fun ω ↦ continuousAt_mulVec_gen _ _ hG_B.continuousAt (continuous_fst.comp hAi).continuousAt
          have h2 : Continuous (fun ω : MarkParam n N k₀ m ↦ (ω.1 i).2.2.1.mulVec (evalQLinRaw (ω.2.1 i) (T₀ (a l))).1) :=
            continuous_iff_continuousAt.mpr fun ω ↦ continuousAt_mulVec_gen _ _ hG_Z.continuousAt (continuous_fst.comp hAi).continuousAt
          have h3 : Continuous (fun ω : MarkParam n N k₀ m ↦ (ω.1 i).2.2.1ᵀ.mulVec ((evalQLinRaw (ω.2.1 i) (T₀ (a l))).2.2 -
              (ω.1 i).2.2.1.mulVec (evalQLinRaw (ω.2.1 i) (T₀ (a l))).1 - (ω.1 i).2.2.2)) :=
            continuous_iff_continuousAt.mpr fun ω ↦ continuousAt_mulVec_gen _ _ hZT.continuousAt
              (((continuous_snd.comp (continuous_snd.comp hAi)).sub h2).sub hG_e).continuousAt
          exact ((((continuous_fst.comp (continuous_snd.comp hAi)).sub h1).sub
            ((continuous_const : Continuous (fun _ : MarkParam n N k₀ m ↦ (1 / 2 : ℝ))).smul h3)).sub hG_b)
        · have h2 : Continuous (fun ω : MarkParam n N k₀ m ↦ (ω.1 i).2.2.1.mulVec (evalQLinRaw (ω.2.1 i) (T₀ (a l))).1) :=
            continuous_iff_continuousAt.mpr fun ω ↦ continuousAt_mulVec_gen _ _ hG_Z.continuousAt (continuous_fst.comp hAi).continuousAt
          exact ((continuous_snd.comp (continuous_snd.comp hAi)).sub h2).sub hG_e
      exact (AffineQGroup.continuous (graphLift (P₀ i))).comp hinv_cont
    -- Show that for `ω ∈ Ω_param` near `ω₀`, `T_of ω i ∈ T₀.InOpenBall (rOf i sub)`.
    have hT_open : ∀ i sub, ∀ᶠ ω in nhds ω₀,
        ∀ (hω : ω ∈ Ω_param),
          T₀.InOpenBall (rOf i sub)
            ((A₀ i).inv.comp ((graphLift (P₀ i)).comp ((graphLift (decodeP ω hω i)).inv.comp ((decodeA ω hω i).comp T₀)))) := by
      intro i sub
      -- `(T_ω ∘ T₀⁻¹) p - p` is a continuous affine map of `p` vanishing at `ω = ω₀`!
      let δF : MarkParam n N k₀ m → QSpace n N → QSpace n N := fun ω p ↦
        (A₀ i).inv ((graphLift (P₀ i)) (graphLiftInvRaw (ω.1 i) (evalQLinRaw (ω.2.1 i) p))) - p
      have hδF_zero : ∀ p, δF ω₀ p = 0 := fun p ↦ by
        dsimp only [δF, graphLiftInvRaw]
        change (A₀ i).toEquiv.symm ((graphLift (P₀ i)).toEquiv ((graphLift (P₀ i)).toEquiv.symm ((A₀ i).toEquiv p))) - p = 0
        rw [(graphLift (P₀ i)).toEquiv.apply_symm_apply, (A₀ i).toEquiv.symm_apply_apply, sub_self]
      have hδF_cont : ∀ p, Continuous (fun ω : MarkParam n N k₀ m ↦ δF ω p) := fun p ↦ by
        have hG_B : Continuous (fun ω : MarkParam n N k₀ m ↦ (ω.1 i).1) := continuous_fst.comp ((continuous_apply i).comp continuous_fst)
        have hG_b : Continuous (fun ω : MarkParam n N k₀ m ↦ (ω.1 i).2.1) := continuous_fst.comp (continuous_snd.comp ((continuous_apply i).comp continuous_fst))
        have hG_Z : Continuous (fun ω : MarkParam n N k₀ m ↦ (ω.1 i).2.2.1) := continuous_fst.comp (continuous_snd.comp (continuous_snd.comp ((continuous_apply i).comp continuous_fst)))
        have hG_e : Continuous (fun ω : MarkParam n N k₀ m ↦ (ω.1 i).2.2.2) := continuous_snd.comp (continuous_snd.comp (continuous_snd.comp ((continuous_apply i).comp continuous_fst)))
        have hAi : Continuous (fun ω : MarkParam n N k₀ m ↦ evalQLinRaw (ω.2.1 i) p) :=
          (continuous_evalQLinRaw p).comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
        have hinv_cont : Continuous (fun ω : MarkParam n N k₀ m ↦ graphLiftInvRaw (ω.1 i) (evalQLinRaw (ω.2.1 i) p)) := by
          refine (continuous_fst.comp hAi).prodMk (Continuous.prodMk ?_ ?_)
          · have hZT : Continuous (fun ω : MarkParam n N k₀ m ↦ (ω.1 i).2.2.1ᵀ) :=
              continuous_pi fun r ↦ continuous_pi fun c ↦ (continuous_apply r).comp ((continuous_apply c).comp hG_Z)
            have h1 : Continuous (fun ω : MarkParam n N k₀ m ↦ (ω.1 i).1.mulVec (evalQLinRaw (ω.2.1 i) p).1) :=
              continuous_iff_continuousAt.mpr fun ω ↦ continuousAt_mulVec_gen _ _ hG_B.continuousAt (continuous_fst.comp hAi).continuousAt
            have h2 : Continuous (fun ω : MarkParam n N k₀ m ↦ (ω.1 i).2.2.1.mulVec (evalQLinRaw (ω.2.1 i) p).1) :=
              continuous_iff_continuousAt.mpr fun ω ↦ continuousAt_mulVec_gen _ _ hG_Z.continuousAt (continuous_fst.comp hAi).continuousAt
            have h3 : Continuous (fun ω : MarkParam n N k₀ m ↦ (ω.1 i).2.2.1ᵀ.mulVec ((evalQLinRaw (ω.2.1 i) p).2.2 -
                (ω.1 i).2.2.1.mulVec (evalQLinRaw (ω.2.1 i) p).1 - (ω.1 i).2.2.2)) :=
              continuous_iff_continuousAt.mpr fun ω ↦ continuousAt_mulVec_gen _ _ hZT.continuousAt
                (((continuous_snd.comp (continuous_snd.comp hAi)).sub h2).sub hG_e).continuousAt
            exact ((((continuous_fst.comp (continuous_snd.comp hAi)).sub h1).sub
              ((continuous_const : Continuous (fun _ : MarkParam n N k₀ m ↦ (1 / 2 : ℝ))).smul h3)).sub hG_b)
          · have h2 : Continuous (fun ω : MarkParam n N k₀ m ↦ (ω.1 i).2.2.1.mulVec (evalQLinRaw (ω.2.1 i) p).1) :=
              continuous_iff_continuousAt.mpr fun ω ↦ continuousAt_mulVec_gen _ _ hG_Z.continuousAt (continuous_fst.comp hAi).continuousAt
            exact ((continuous_snd.comp (continuous_snd.comp hAi)).sub h2).sub hG_e
        exact ((AffineQGroup.continuous (A₀ i).inv).comp ((AffineQGroup.continuous (graphLift (P₀ i))).comp hinv_cont)).sub continuous_const
      -- Bound `qCompNorm (δF ω p)` via basis decomposition of `p` (`1 + ‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖`).
      let r_s : ℝ := rOf i sub / (2 * ((n : ℝ) + (n : ℝ) + ((N - n : ℕ) : ℝ) + 2))
      have hr_s_pos : 0 < r_s := by have := hrOf_pos i sub; positivity
      have hev0 : ∀ᶠ ω in nhds ω₀, qCompNorm (δF ω 0) < r_s := by
        have h := (continuous_qCompNorm.comp (hδF_cont 0)).continuousAt (x := ω₀)
        have hval : qCompNorm (δF ω₀ 0) < r_s := by rw [hδF_zero 0, qCompNorm_zero]; exact hr_s_pos
        exact h.eventually (gt_mem_nhds hval)
      have hev1 : ∀ j : Fin n, ∀ᶠ ω in nhds ω₀, qCompNorm (δF ω (Pi.single j 1, 0, 0) - δF ω 0) < r_s := fun j ↦ by
        have h := (continuous_qCompNorm.comp ((hδF_cont (Pi.single j 1, 0, 0)).sub (hδF_cont 0))).continuousAt (x := ω₀)
        have hval : qCompNorm (δF ω₀ (Pi.single j 1, 0, 0) - δF ω₀ 0) < r_s := by
          simp only [hδF_zero, sub_self, qCompNorm_zero]; exact hr_s_pos
        exact h.eventually (gt_mem_nhds hval)
      have hev2 : ∀ j : Fin n, ∀ᶠ ω in nhds ω₀, qCompNorm (δF ω (0, Pi.single j 1, 0) - δF ω 0) < r_s := fun j ↦ by
        have h := (continuous_qCompNorm.comp ((hδF_cont (0, Pi.single j 1, 0)).sub (hδF_cont 0))).continuousAt (x := ω₀)
        have hval : qCompNorm (δF ω₀ (0, Pi.single j 1, 0) - δF ω₀ 0) < r_s := by
          simp only [hδF_zero, sub_self, qCompNorm_zero]; exact hr_s_pos
        exact h.eventually (gt_mem_nhds hval)
      have hev3 : ∀ k : Fin (N - n), ∀ᶠ ω in nhds ω₀, qCompNorm (δF ω (0, 0, Pi.single k 1) - δF ω 0) < r_s := fun k ↦ by
        have h := (continuous_qCompNorm.comp ((hδF_cont (0, 0, Pi.single k 1)).sub (hδF_cont 0))).continuousAt (x := ω₀)
        have hval : qCompNorm (δF ω₀ (0, 0, Pi.single k 1) - δF ω₀ 0) < r_s := by
          simp only [hδF_zero, sub_self, qCompNorm_zero]; exact hr_s_pos
        exact h.eventually (gt_mem_nhds hval)
      filter_upwards [hev0, Filter.eventually_all.mpr hev1, Filter.eventually_all.mpr hev2, Filter.eventually_all.mpr hev3]
        with ω h0 h1 h2 h3 hω
      let T_ω := (A₀ i).inv.comp ((graphLift (P₀ i)).comp ((graphLift (decodeP ω hω i)).inv.comp ((decodeA ω hω i).comp T₀)))
      refine ⟨rOf i sub / 2, (half_pos (hrOf_pos i sub)).le, half_lt_self (hrOf_pos i sub), ?_⟩
      rw [AffineQGroup.within_iff_qCompNorm]
      have hdiff_eq : ∀ q, (T_ω.comp T₀.inv) q - q = δF ω q := fun q ↦ by
        dsimp only [T_ω, δF, graphLiftInvRaw]
        change (A₀ i).inv ((graphLift (P₀ i)) ((graphLift (decodeP ω hω i)).inv
          (decodeA ω hω i (T₀.toEquiv (T₀.toEquiv.symm q))))) - q = _
        rw [T₀.toEquiv.apply_symm_apply]
        rfl
      intro p
      rw [hdiff_eq p]
      -- Affine decomposition of `δF ω p = δF ω 0 + L_δ p`.
      have hdecomp : δF ω p = δF ω 0 +
          (∑ j : Fin n, p.1 j • (δF ω (Pi.single j 1, 0, 0) - δF ω 0)) +
          (∑ j : Fin n, p.2.1 j • (δF ω (0, Pi.single j 1, 0) - δF ω 0)) +
          (∑ k : Fin (N - n), p.2.2 k • (δF ω (0, 0, Pi.single k 1) - δF ω 0)) := by
        let L_δ : QSpace n N →ₗ[ℝ] QSpace n N :=
          ((T_ω.comp T₀.inv).toEquiv.linear : QSpace n N →ₗ[ℝ] QSpace n N) - LinearMap.id
        have hlin_δ : ∀ q : QSpace n N, δF ω q - δF ω 0 = L_δ q := fun q ↦ by
          have hT1 := (T_ω.comp T₀.inv).toEquiv.map_vadd (0 : QSpace n N) q
          simp only [vadd_eq_add, add_zero] at hT1
          rw [← hdiff_eq q, ← hdiff_eq 0, hT1]
          simp only [L_δ, LinearMap.sub_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply, sub_zero]
          abel
        have hp_dec : p = (∑ j : Fin n, p.1 j • ((Pi.single j (1 : ℝ), (0 : Fin n → ℝ), (0 : Fin (N - n) → ℝ)) : QSpace n N)) +
            (∑ j : Fin n, p.2.1 j • (((0 : Fin n → ℝ), Pi.single j (1 : ℝ), (0 : Fin (N - n) → ℝ)) : QSpace n N)) +
            (∑ k : Fin (N - n), p.2.2 k • (((0 : Fin n → ℝ), (0 : Fin n → ℝ), Pi.single k (1 : ℝ)) : QSpace n N)) := by
          refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
            (ext r; simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
              Prod.smul_snd, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
              mul_zero, Finset.sum_const_zero, add_zero, zero_add, Pi.single_apply, mul_ite, mul_one,
              Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte])
        have hL := hlin_δ p
        conv_rhs at hL => rw [hp_dec]
        simp only [map_add, map_sum, map_smul] at hL
        simp_rw [← hlin_δ] at hL
        exact eq_add_of_sub_eq' hL |>.trans (by abel)
      have hq_le : qCompNorm (δF ω p) ≤ r_s * (1 + (n : ℝ) * ‖p.1‖ + (n : ℝ) * ‖p.2.1‖ + ((N - n : ℕ) : ℝ) * ‖p.2.2‖) := by
        rw [hdecomp]
        have ht1 := qCompNorm_add_le (δF ω 0 + (∑ j : Fin n, p.1 j • (δF ω (Pi.single j 1, 0, 0) - δF ω 0)) +
          (∑ j : Fin n, p.2.1 j • (δF ω (0, Pi.single j 1, 0) - δF ω 0)))
          (∑ k : Fin (N - n), p.2.2 k • (δF ω (0, 0, Pi.single k 1) - δF ω 0))
        have ht2 := qCompNorm_add_le (δF ω 0 + (∑ j : Fin n, p.1 j • (δF ω (Pi.single j 1, 0, 0) - δF ω 0)))
          (∑ j : Fin n, p.2.1 j • (δF ω (0, Pi.single j 1, 0) - δF ω 0))
        have ht3 := qCompNorm_add_le (δF ω 0) (∑ j : Fin n, p.1 j • (δF ω (Pi.single j 1, 0, 0) - δF ω 0))
        have hs1 : qCompNorm (∑ j : Fin n, p.1 j • (δF ω (Pi.single j 1, 0, 0) - δF ω 0)) ≤ (n : ℝ) * r_s * ‖p.1‖ := by
          calc qCompNorm (∑ j : Fin n, p.1 j • (δF ω (Pi.single j 1, 0, 0) - δF ω 0))
              ≤ ∑ j : Fin n, qCompNorm (p.1 j • (δF ω (Pi.single j 1, 0, 0) - δF ω 0)) := qCompNorm_sum_le _ _
            _ ≤ ∑ _j : Fin n, (‖p.1‖ * r_s) := Finset.sum_le_sum fun j _ ↦ by
                rw [qCompNorm_smul]
                exact mul_le_mul (norm_le_pi_norm p.1 j) (h1 j).le (qCompNorm_nonneg _) (norm_nonneg _)
            _ = (n : ℝ) * r_s * ‖p.1‖ := by simp; ring
        have hs2 : qCompNorm (∑ j : Fin n, p.2.1 j • (δF ω (0, Pi.single j 1, 0) - δF ω 0)) ≤ (n : ℝ) * r_s * ‖p.2.1‖ := by
          calc qCompNorm (∑ j : Fin n, p.2.1 j • (δF ω (0, Pi.single j 1, 0) - δF ω 0))
              ≤ ∑ j : Fin n, qCompNorm (p.2.1 j • (δF ω (0, Pi.single j 1, 0) - δF ω 0)) := qCompNorm_sum_le _ _
            _ ≤ ∑ _j : Fin n, (‖p.2.1‖ * r_s) := Finset.sum_le_sum fun j _ ↦ by
                rw [qCompNorm_smul]
                exact mul_le_mul (norm_le_pi_norm p.2.1 j) (h2 j).le (qCompNorm_nonneg _) (norm_nonneg _)
            _ = (n : ℝ) * r_s * ‖p.2.1‖ := by simp; ring
        have hs3 : qCompNorm (∑ k : Fin (N - n), p.2.2 k • (δF ω (0, 0, Pi.single k 1) - δF ω 0)) ≤ ((N - n : ℕ) : ℝ) * r_s * ‖p.2.2‖ := by
          calc qCompNorm (∑ k : Fin (N - n), p.2.2 k • (δF ω (0, 0, Pi.single k 1) - δF ω 0))
              ≤ ∑ k : Fin (N - n), qCompNorm (p.2.2 k • (δF ω (0, 0, Pi.single k 1) - δF ω 0)) := qCompNorm_sum_le _ _
            _ ≤ ∑ _k : Fin (N - n), (‖p.2.2‖ * r_s) := Finset.sum_le_sum fun k _ ↦ by
                rw [qCompNorm_smul]
                exact mul_le_mul (norm_le_pi_norm p.2.2 k) (h3 k).le (qCompNorm_nonneg _) (norm_nonneg _)
            _ = ((N - n : ℕ) : ℝ) * r_s * ‖p.2.2‖ := by simp; ring
        linarith
      have hle_norm : ‖δF ω p‖ ≤ qCompNorm (δF ω p) := by
        simp only [qCompNorm, Prod.norm_def, max_le_iff]
        exact ⟨by linarith [norm_nonneg (δF ω p).2.1, norm_nonneg (δF ω p).2.2],
          by linarith [norm_nonneg (δF ω p).1, norm_nonneg (δF ω p).2.2],
          by linarith [norm_nonneg (δF ω p).1, norm_nonneg (δF ω p).2.1]⟩
      have hfactor : r_s * (1 + (n : ℝ) * ‖p.1‖ + (n : ℝ) * ‖p.2.1‖ + ((N - n : ℕ) : ℝ) * ‖p.2.2‖) <
          (rOf i sub / 2) * (1 + ‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖) := by
        have hden : (0 : ℝ) < 2 * ((n : ℝ) + (n : ℝ) + ((N - n : ℕ) : ℝ) + 2) := by positivity
        have h1 : r_s * (1 + (n : ℝ) * ‖p.1‖ + (n : ℝ) * ‖p.2.1‖ + ((N - n : ℕ) : ℝ) * ‖p.2.2‖) ≤
            r_s * ((n : ℝ) + (n : ℝ) + ((N - n : ℕ) : ℝ) + 1) * (1 + ‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖) := by
          have hnn : 0 ≤ r_s := hr_s_pos.le
          have : 1 + (n : ℝ) * ‖p.1‖ + (n : ℝ) * ‖p.2.1‖ + ((N - n : ℕ) : ℝ) * ‖p.2.2‖ ≤
              ((n : ℝ) + (n : ℝ) + ((N - n : ℕ) : ℝ) + 1) * (1 + ‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖) := by
            nlinarith [norm_nonneg p.1, norm_nonneg p.2.1, norm_nonneg p.2.2,
              Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) (N - n)]
          nlinarith
        have h2 : r_s * ((n : ℝ) + (n : ℝ) + ((N - n : ℕ) : ℝ) + 1) < rOf i sub / 2 := by
          dsimp only [r_s]
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ hden two_pos]
          nlinarith [hrOf_pos i sub, Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) (N - n)]
        have hpos_p : 0 < 1 + ‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖ := by
          linarith [norm_nonneg p.1, norm_nonneg p.2.1, norm_nonneg p.2.2]
        exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_right h2 hpos_p)
      exact (lt_of_le_of_lt hq_le hfactor).le.trans (le_of_eq (by dsimp [qCompNorm]; ring))
    -- Define the continuous `NullGraph` output `G_mid` and `G_out` for each `(i, sub)` and bound at `ω₀`.
    let G_mid : MarkParam n N k₀ m → Fin k₀ → {sub : List (Fin s) // sub.Nodup} → NullGraph n N := fun ω i sub ↦
      (P₀ i).evalMode (ptsOf ω i) (modeOf i sub) sub.1
    let G_outRaw : MarkParam n N k₀ m → Fin k₀ → {sub : List (Fin s) // sub.Nodup} → NullRaw n N := fun ω i sub ↦
      let Gm := G_mid ω i sub
      (Gm.B + (ω.1 i).1 - (P₀ i).B + (1 / 2 : ℝ) • (((ω.1 i).2.2.1 - (P₀ i).Z)ᵀ * (Gm.Z - (P₀ i).Z)),
       Gm.b + (ω.1 i).2.1 - (P₀ i).b + (1 / 2 : ℝ) • (((ω.1 i).2.2.1 - (P₀ i).Z)ᵀ.mulVec (Gm.e - (P₀ i).e)),
       Gm.Z + (ω.1 i).2.2.1 - (P₀ i).Z,
       Gm.e + (ω.1 i).2.2.2 - (P₀ i).e)
    have hG_mid_cont : ∀ i sub,
        ContinuousAt (fun ω ↦ (G_mid ω i sub).B) ω₀ ∧ ContinuousAt (fun ω ↦ (G_mid ω i sub).Z) ω₀ ∧
        ContinuousAt (fun ω ↦ (G_mid ω i sub).b) ω₀ ∧ ContinuousAt (fun ω ↦ (G_mid ω i sub).e) ω₀ := by
      intro i sub
      have hm0 : (P₀ i).MatchesMode (ptsOf ω₀ i) (modeOf i sub) sub.1 := by
        have heq : ptsOf ω₀ i = fun l ↦ A₀ i (T₀ (a l)) := funext (hpts_at_ω₀ i)
        rw [heq]
        exact hmodeOf_spec i sub T₀ (AffineQGroup.inOpenBall_self T₀ (hrOf_pos i sub))
      exact NullGraph.evalMode_continuousAt_gen (fun ω ↦ ptsOf ω i) (modeOf i sub) sub.1 (fun _ ↦ P₀ i)
        (fun l ↦ (hpts_cont i l).continuousAt) continuousAt_const continuousAt_const
        continuousAt_const continuousAt_const hm0
    have hG_out_at_ω₀ : ∀ i sub, G_outRaw ω₀ i sub =
        ((G_mid ω₀ i sub).B, (G_mid ω₀ i sub).b, (G_mid ω₀ i sub).Z, (G_mid ω₀ i sub).e) := fun i sub ↦ by
      dsimp only [G_outRaw, P₀, decodeP]
      simp only [add_sub_cancel_right, sub_self, Matrix.transpose_zero, Matrix.zero_mul,
        Matrix.zero_mulVec, smul_zero, add_zero]
    have hG_out_cont : ∀ i sub,
        ContinuousAt (fun ω ↦ (G_outRaw ω i sub).1) ω₀ ∧
        ContinuousAt (fun ω ↦ (G_outRaw ω i sub).2.1) ω₀ ∧
        ContinuousAt (fun ω ↦ (G_outRaw ω i sub).2.2.1) ω₀ ∧
        ContinuousAt (fun ω ↦ (G_outRaw ω i sub).2.2.2) ω₀ := by
      intro i sub
      obtain ⟨hcB, hcZ, hcb, hce⟩ := hG_mid_cont i sub
      have hB1 : ContinuousAt (fun ω : MarkParam n N k₀ m ↦ (ω.1 i).1) ω₀ :=
        (continuous_fst.comp ((continuous_apply i).comp continuous_fst)).continuousAt
      have hb1 : ContinuousAt (fun ω : MarkParam n N k₀ m ↦ (ω.1 i).2.1) ω₀ :=
        (continuous_fst.comp (continuous_snd.comp ((continuous_apply i).comp continuous_fst))).continuousAt
      have hZ1 : ContinuousAt (fun ω : MarkParam n N k₀ m ↦ (ω.1 i).2.2.1) ω₀ :=
        (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp ((continuous_apply i).comp continuous_fst)))).continuousAt
      have he1 : ContinuousAt (fun ω : MarkParam n N k₀ m ↦ (ω.1 i).2.2.2) ω₀ :=
        (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp ((continuous_apply i).comp continuous_fst)))).continuousAt
      have hZT1 : ContinuousAt (fun ω : MarkParam n N k₀ m ↦ ((ω.1 i).2.2.1 - (P₀ i).Z)ᵀ) ω₀ :=
        continuousAt_pi.mpr fun r ↦ continuousAt_pi.mpr fun c ↦
          ((continuous_apply r).comp (continuous_apply c : Continuous (fun M : Matrix (Fin (N - n)) (Fin n) ℝ ↦ M c))).continuousAt.comp
            (hZ1.sub continuousAt_const)
      refine ⟨((hcB.add hB1).sub continuousAt_const).add
          ((continuousAt_const : ContinuousAt (fun _ : MarkParam n N k₀ m ↦ (1 / 2 : ℝ)) ω₀).smul ?_),
        ((hcb.add hb1).sub continuousAt_const).add
          ((continuousAt_const : ContinuousAt (fun _ : MarkParam n N k₀ m ↦ (1 / 2 : ℝ)) ω₀).smul
            (continuousAt_mulVec_gen _ _ hZT1 (hce.sub continuousAt_const))),
        (hcZ.add hZ1).sub continuousAt_const, (hce.add he1).sub continuousAt_const⟩
      -- Matrix product continuity for `((ω.1 i).2.2.1 - (P₀ i).Z)ᵀ * (Gm.Z - (P₀ i).Z)`.
      refine continuousAt_pi.mpr fun r ↦ continuousAt_pi.mpr fun c ↦ ?_
      change ContinuousAt (fun ω : MarkParam n N k₀ m ↦ ∑ k : Fin (N - n),
        ((ω.1 i).2.2.1 - (P₀ i).Z)ᵀ r k * ((G_mid ω i sub).Z - (P₀ i).Z) k c) ω₀
      refine continuousAt_finset_sum_at Finset.univ
        (fun k ω ↦ ((ω.1 i).2.2.1 - (P₀ i).Z)ᵀ r k * ((G_mid ω i sub).Z - (P₀ i).Z) k c) fun k _ ↦ ?_
      exact ((continuousAt_pi.mp ((continuousAt_pi.mp hZT1) r)) k).mul
        ((continuousAt_pi.mp ((continuousAt_pi.mp (hcZ.sub continuousAt_const)) k)) c)
    -- Uniform entrywise bound `K_u` at `ω₀` (with margin `+ 1` for continuity).
    let entryMax : Fin k₀ → {sub : List (Fin s) // sub.Nodup} → ℝ := fun i sub ↦
      (∑ r : Fin n, ∑ c : Fin n, |(G_mid ω₀ i sub).B r c|) +
      (∑ r : Fin n, |(G_mid ω₀ i sub).b r|) +
      (∑ r : Fin (N - n), ∑ c : Fin n, |(G_mid ω₀ i sub).Z r c|) +
      (∑ r : Fin (N - n), |(G_mid ω₀ i sub).e r|)
    let K_base : ℝ := 1 + ∑ i : Fin k₀, ∑ sub : {sub : List (Fin s) // sub.Nodup}, entryMax i sub
    have hK_base_pos : 0 < K_base := by
      have hnn : 0 ≤ ∑ i : Fin k₀, ∑ sub : {sub : List (Fin s) // sub.Nodup}, entryMax i sub :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
          dsimp only [entryMax]
          positivity
      linarith
    let K_u : ℝ := ((n : ℝ) + (n : ℝ) + 1) * (K_base + 1)
    have hK_u_pos : 0 < K_u := by positivity
    -- Continuity gives an open neighborhood `U` of `ω₀` where all bounds hold!
    have hev_all : ∀ᶠ ω in nhds ω₀,
        (∀ i sub, ∀ hω : ω ∈ Ω_param,
          T₀.InOpenBall (rOf i sub)
            ((A₀ i).inv.comp ((graphLift (P₀ i)).comp ((graphLift (decodeP ω hω i)).inv.comp ((decodeA ω hω i).comp T₀))))) ∧
        (∀ i sub,
          (∀ r c, |(G_outRaw ω i sub).1 r c| ≤ K_base + 1) ∧
          (∀ r, |(G_outRaw ω i sub).2.1 r| ≤ K_base + 1) ∧
          (∀ r c, |(G_outRaw ω i sub).2.2.1 r c| ≤ K_base + 1) ∧
          (∀ r, |(G_outRaw ω i sub).2.2.2 r| ≤ K_base + 1)) ∧
        (∀ i sub α, δ₀ / 2 < |(1 - ω.2.2.2 i α + (2 : ℝ) • ((ω.2.2.1 i α)ᵀ * (G_outRaw ω i sub).1 * ω.2.2.1 i α) * ω.2.2.2 i α).det|) := by
      have h1 := Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun sub ↦ hT_open i sub
      have h2 : ∀ᶠ ω in nhds ω₀, ∀ i sub,
          (∀ r c, |(G_outRaw ω i sub).1 r c| ≤ K_base + 1) ∧
          (∀ r, |(G_outRaw ω i sub).2.1 r| ≤ K_base + 1) ∧
          (∀ r c, |(G_outRaw ω i sub).2.2.1 r c| ≤ K_base + 1) ∧
          (∀ r, |(G_outRaw ω i sub).2.2.2 r| ≤ K_base + 1) := by
        refine Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun sub ↦ ?_
        obtain ⟨hc1, hc2, hc3, hc4⟩ := hG_out_cont i sub
        have hem_le : entryMax i sub < K_base := by
          dsimp only [K_base]
          have ha : entryMax i sub ≤ ∑ sub' : {sub : List (Fin s) // sub.Nodup}, entryMax i sub' :=
            Finset.single_le_sum (fun _ _ ↦ by dsimp only [entryMax]; positivity) (Finset.mem_univ sub)
          have hb : (∑ sub' : {sub : List (Fin s) // sub.Nodup}, entryMax i sub') ≤
              ∑ i' : Fin k₀, ∑ sub' : {sub : List (Fin s) // sub.Nodup}, entryMax i' sub' :=
            Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by dsimp only [entryMax]; positivity) (Finset.mem_univ i)
          linarith
        have hlt1 : ∀ r c, ∀ᶠ ω in nhds ω₀, |(G_outRaw ω i sub).1 r c| < K_base + 1 := fun r c ↦ by
          have hc := ((continuousAt_pi.mp ((continuousAt_pi.mp hc1) r)) c).abs
          have hval : |(G_outRaw ω₀ i sub).1 r c| < K_base + 1 := by
            rw [hG_out_at_ω₀]
            have hle : |(G_mid ω₀ i sub).B r c| ≤ entryMax i sub := by
              dsimp only [entryMax]
              have h1' : |(G_mid ω₀ i sub).B r c| ≤ ∑ c' : Fin n, |(G_mid ω₀ i sub).B r c'| :=
                Finset.single_le_sum (f := fun c' ↦ |(G_mid ω₀ i sub).B r c'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ c)
              have h2' : (∑ c' : Fin n, |(G_mid ω₀ i sub).B r c'|) ≤ ∑ r' : Fin n, ∑ c' : Fin n, |(G_mid ω₀ i sub).B r' c'| :=
                Finset.single_le_sum (f := fun r' ↦ ∑ c' : Fin n, |(G_mid ω₀ i sub).B r' c'|)
                  (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)
              have hnn : 0 ≤ (∑ r : Fin n, |(G_mid ω₀ i sub).b r|) +
                  (∑ r : Fin (N - n), ∑ c : Fin n, |(G_mid ω₀ i sub).Z r c|) +
                  (∑ r : Fin (N - n), |(G_mid ω₀ i sub).e r|) := by positivity
              linarith
            linarith
          exact hc.eventually (gt_mem_nhds hval)
        have hlt2 : ∀ r, ∀ᶠ ω in nhds ω₀, |(G_outRaw ω i sub).2.1 r| < K_base + 1 := fun r ↦ by
          have hc := (continuousAt_pi.mp hc2 r).abs
          have hval : |(G_outRaw ω₀ i sub).2.1 r| < K_base + 1 := by
            rw [hG_out_at_ω₀]
            have hle : |(G_mid ω₀ i sub).b r| ≤ entryMax i sub := by
              dsimp only [entryMax]
              have h1' : |(G_mid ω₀ i sub).b r| ≤ ∑ r' : Fin n, |(G_mid ω₀ i sub).b r'| :=
                Finset.single_le_sum (f := fun r' ↦ |(G_mid ω₀ i sub).b r'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)
              have hnn1 : 0 ≤ ∑ r : Fin n, ∑ c : Fin n, |(G_mid ω₀ i sub).B r c| := by positivity
              have hnn2 : 0 ≤ (∑ r : Fin (N - n), ∑ c : Fin n, |(G_mid ω₀ i sub).Z r c|) +
                  (∑ r : Fin (N - n), |(G_mid ω₀ i sub).e r|) := by positivity
              linarith
            linarith
          exact hc.eventually (gt_mem_nhds hval)
        have hlt3 : ∀ r c, ∀ᶠ ω in nhds ω₀, |(G_outRaw ω i sub).2.2.1 r c| < K_base + 1 := fun r c ↦ by
          have hc := ((continuousAt_pi.mp ((continuousAt_pi.mp hc3) r)) c).abs
          have hval : |(G_outRaw ω₀ i sub).2.2.1 r c| < K_base + 1 := by
            rw [hG_out_at_ω₀]
            have hle : |(G_mid ω₀ i sub).Z r c| ≤ entryMax i sub := by
              dsimp only [entryMax]
              have h1' : |(G_mid ω₀ i sub).Z r c| ≤ ∑ c' : Fin n, |(G_mid ω₀ i sub).Z r c'| :=
                Finset.single_le_sum (f := fun c' ↦ |(G_mid ω₀ i sub).Z r c'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ c)
              have h2' : (∑ c' : Fin n, |(G_mid ω₀ i sub).Z r c'|) ≤ ∑ r' : Fin (N - n), ∑ c' : Fin n, |(G_mid ω₀ i sub).Z r' c'| :=
                Finset.single_le_sum (f := fun r' ↦ ∑ c' : Fin n, |(G_mid ω₀ i sub).Z r' c'|)
                  (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)
              have hnn1 : 0 ≤ (∑ r : Fin n, ∑ c : Fin n, |(G_mid ω₀ i sub).B r c|) +
                  (∑ r : Fin n, |(G_mid ω₀ i sub).b r|) := by positivity
              have hnn2 : 0 ≤ ∑ r : Fin (N - n), |(G_mid ω₀ i sub).e r| := by positivity
              linarith
            linarith
          exact hc.eventually (gt_mem_nhds hval)
        have hlt4 : ∀ r, ∀ᶠ ω in nhds ω₀, |(G_outRaw ω i sub).2.2.2 r| < K_base + 1 := fun r ↦ by
          have hc := (continuousAt_pi.mp hc4 r).abs
          have hval : |(G_outRaw ω₀ i sub).2.2.2 r| < K_base + 1 := by
            rw [hG_out_at_ω₀]
            have hle : |(G_mid ω₀ i sub).e r| ≤ entryMax i sub := by
              dsimp only [entryMax]
              have h1' : |(G_mid ω₀ i sub).e r| ≤ ∑ r' : Fin (N - n), |(G_mid ω₀ i sub).e r'| :=
                Finset.single_le_sum (f := fun r' ↦ |(G_mid ω₀ i sub).e r'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)
              have hnn1 : 0 ≤ (∑ r : Fin n, ∑ c : Fin n, |(G_mid ω₀ i sub).B r c|) +
                  (∑ r : Fin n, |(G_mid ω₀ i sub).b r|) +
                  (∑ r : Fin (N - n), ∑ c : Fin n, |(G_mid ω₀ i sub).Z r c|) := by positivity
              linarith
            linarith
          exact hc.eventually (gt_mem_nhds hval)
        filter_upwards [Filter.eventually_all.mpr fun r ↦ Filter.eventually_all.mpr fun c ↦ hlt1 r c,
          Filter.eventually_all.mpr hlt2,
          Filter.eventually_all.mpr fun r ↦ Filter.eventually_all.mpr fun c ↦ hlt3 r c,
          Filter.eventually_all.mpr hlt4] with ω ha hb hc hd
        exact ⟨fun r c ↦ (ha r c).le, fun r ↦ (hb r).le, fun r c ↦ (hc r c).le, fun r ↦ (hd r).le⟩
      have h3 : ∀ᶠ ω in nhds ω₀, ∀ i sub α,
          δ₀ / 2 < |(1 - ω.2.2.2 i α + (2 : ℝ) • ((ω.2.2.1 i α)ᵀ * (G_outRaw ω i sub).1 * ω.2.2.1 i α) * ω.2.2.2 i α).det| := by
        refine Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun sub ↦ Filter.eventually_all.mpr fun α ↦ ?_
        have hcB := (hG_out_cont i sub).1
        have hX : ContinuousAt (fun ω : MarkParam n N k₀ m ↦ ω.2.2.1 i α) ω₀ :=
          ((continuous_apply α).comp ((continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))).continuousAt
        have hC : ContinuousAt (fun ω : MarkParam n N k₀ m ↦ ω.2.2.2 i α) ω₀ :=
          ((continuous_apply α).comp ((continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))).continuousAt
        have hXT : ContinuousAt (fun ω : MarkParam n N k₀ m ↦ (ω.2.2.1 i α)ᵀ) ω₀ :=
          continuousAt_pi.mpr fun r ↦ continuousAt_pi.mpr fun c ↦
            ((continuous_apply r).comp (continuous_apply c : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M c))).continuousAt.comp hX
        have hM : ContinuousAt (fun ω : MarkParam n N k₀ m ↦ 1 - ω.2.2.2 i α + (2 : ℝ) • ((ω.2.2.1 i α)ᵀ * (G_outRaw ω i sub).1 * ω.2.2.1 i α) * ω.2.2.2 i α) ω₀ :=
          (continuousAt_const.sub hC).add
            (((continuousAt_const : ContinuousAt (fun _ : MarkParam n N k₀ m ↦ (2 : ℝ)) ω₀).smul ((hXT.mul hcB).mul hX)).mul hC)
        have hdet_cont : Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
          have heq : (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) =
              fun M ↦ ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin n, M (σ k) k := by
            funext M; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
          rw [heq]
          have hprod : ∀ (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)),
              Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ∏ k ∈ s, M (σ k) k) := by
            intro σ s; induction s using Finset.induction_on with
            | empty => simpa using continuous_const
            | insert k s hks ih =>
              have h1' : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ∏ j ∈ insert k s, M (σ j) j) =
                  fun M ↦ M (σ k) k * ∏ j ∈ s, M (σ j) j := by funext M; exact Finset.prod_insert hks
              rw [h1']
              exact ((continuous_apply k).comp (continuous_apply (σ k) : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M (σ k)))).mul ih
          suffices ∀ s : Finset (Equiv.Perm (Fin n)),
              Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ∑ σ ∈ s, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin n, M (σ k) k) from
            this Finset.univ
          intro s; induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert σ s hσs ih =>
            have h1' : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ∑ τ ∈ insert σ s, ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ k : Fin n, M (τ k) k) =
                fun M ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin n, M (σ k) k + ∑ τ ∈ s, ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ k : Fin n, M (τ k) k := by
              funext M; exact Finset.sum_insert hσs
            rw [h1']; exact (continuous_const.mul (hprod σ Finset.univ)).add ih
        have hval : δ₀ / 2 < |(1 - ω₀.2.2.2 i α + (2 : ℝ) • ((ω₀.2.2.1 i α)ᵀ * (G_outRaw ω₀ i sub).1 * ω₀.2.2.1 i α) * ω₀.2.2.2 i α).det| := by
          rw [hG_out_at_ω₀]
          obtain ⟨G_ref, hG_ref_eq, _, hG_ref_det⟩ := hT₀_out i sub.1 sub.2
          have hGm_eq : (G_mid ω₀ i sub).toAffineSubspace = G_ref.toAffineSubspace := by
            rw [hG_ref_eq]
            have heq : ptsOf ω₀ i = fun l ↦ A₀ i (T₀ (a l)) := funext (hpts_at_ω₀ i)
            dsimp only [G_mid]; rw [heq]
            exact NullGraph.evalMode_eq _ (modeOf i sub) sub.1 (P₀ i)
              (hmodeOf_spec i sub T₀ (AffineQGroup.inOpenBall_self T₀ (hrOf_pos i sub)))
          have hB_eq : (G_mid ω₀ i sub).B = G_ref.B := by
            have h0 : (0, (G_mid ω₀ i sub).b, (G_mid ω₀ i sub).e) ∈ G_ref.toAffineSubspace := by
              rw [← hGm_eq, NullGraph.mem_toAffineSubspace_iff]; simp
            have hb_eq : (G_mid ω₀ i sub).b = G_ref.b := by
              simpa [NullGraph.mem_toAffineSubspace_iff] using ((G_ref.mem_toAffineSubspace_iff _).mp h0).1
            ext r c
            have hc : (Pi.single c (1 : ℝ), (G_mid ω₀ i sub).B.mulVec (Pi.single c 1) + (G_mid ω₀ i sub).b,
                (G_mid ω₀ i sub).Z.mulVec (Pi.single c 1) + (G_mid ω₀ i sub).e) ∈ G_ref.toAffineSubspace := by
              rw [← hGm_eq, NullGraph.mem_toAffineSubspace_iff]; exact ⟨rfl, rfl⟩
            have hvc := congr_fun (((G_ref.mem_toAffineSubspace_iff _).mp hc).1) r
            simp only [Pi.add_apply, hb_eq, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
              Matrix.col_apply] at hvc
            linarith
          rw [hB_eq]
          linarith [hG_ref_det α]
        exact (hdet_cont.continuousAt.comp hM).abs.eventually (lt_mem_nhds hval)
      exact h1.and (h2.and h3)
    obtain ⟨U, hU_sub, hU_open, hω₀_U⟩ := _root_.mem_nhds_iff.mp hev_all
    refine ⟨U, T₀, δ₀ / 2, K_u, hU_open, hω₀_U, half_pos hδ₀, hK_u_pos, hT₀_w, fun ω ⟨hωU, hωΩ⟩ i sub hsub ↦ ?_⟩
    obtain ⟨hball, hentry, hdet⟩ := hU_sub hωU
    let sub' : {s' : List (Fin s) // s'.Nodup} := ⟨sub, hsub⟩
    let G_out : NullGraph n N := graphLiftConjNullGraph (P₀ i) (decodeP ω hωΩ i) (G_mid ω i sub')
    have hG_out_eq : G_out.toAffineSubspace =
        applyCorrections (fun l ↦ decodeA ω hωΩ i (T₀ (a l))) sub (decodeP ω hωΩ i).toAffineSubspace := by
      let T_ω := (A₀ i).inv.comp ((graphLift (P₀ i)).comp ((graphLift (decodeP ω hωΩ i)).inv.comp ((decodeA ω hωΩ i).comp T₀)))
      have hpts_eq : ptsOf ω i = fun l ↦ A₀ i (T_ω (a l)) := by
        funext l
        dsimp only [ptsOf, T_ω, AffineQGroup.comp, AffineQGroup.inv]
        change (graphLift (P₀ i)) (graphLiftInvRaw (ω.1 i) (evalQLinRaw (ω.2.1 i) (T₀ (a l)))) =
          (A₀ i).toEquiv ((A₀ i).toEquiv.symm ((graphLift (P₀ i)) ((graphLift (decodeP ω hωΩ i)).inv (decodeA ω hωΩ i (T₀ (a l))))))
        rw [(A₀ i).toEquiv.apply_symm_apply]; rfl
      have hGm_sub : (G_mid ω i sub').toAffineSubspace =
          applyCorrections (fun l ↦ A₀ i (T_ω (a l))) sub (P₀ i).toAffineSubspace := by
        dsimp only [G_mid]; rw [hpts_eq]
        exact NullGraph.evalMode_eq _ (modeOf i sub') sub (P₀ i) (hmodeOf_spec i sub' T_ω (hball i sub' hωΩ))
      let g_conj := (graphLift (decodeP ω hωΩ i)).comp (graphLift (P₀ i)).inv
      have hconj_P : (P₀ i).toAffineSubspace.map g_conj.toEquiv.toAffineMap = (decodeP ω hωΩ i).toAffineSubspace := by
        have h1 : (graphLiftConjNullGraph (P₀ i) (decodeP ω hωΩ i) (P₀ i)).toAffineSubspace =
            (P₀ i).toAffineSubspace.map g_conj.toEquiv.toAffineMap :=
          graphLiftConjNullGraph_toAffineSubspace (P₀ i) (decodeP ω hωΩ i) (P₀ i)
        rw [← h1]
        congr 1
        dsimp only [graphLiftConjNullGraph]
        cases decodeP ω hωΩ i; simp
      have hconj_pts : ∀ l, g_conj (A₀ i (T_ω (a l))) = decodeA ω hωΩ i (T₀ (a l)) := fun l ↦ by
        dsimp only [g_conj, T_ω, AffineQGroup.comp, AffineQGroup.inv]
        change (graphLift (decodeP ω hωΩ i)).toEquiv ((graphLift (P₀ i)).toEquiv.symm
          ((A₀ i).toEquiv ((A₀ i).toEquiv.symm ((graphLift (P₀ i)).toEquiv ((graphLift (decodeP ω hωΩ i)).toEquiv.symm (decodeA ω hωΩ i (T₀ (a l)))))))) = _
        rw [(A₀ i).toEquiv.apply_symm_apply, (graphLift (P₀ i)).toEquiv.symm_apply_apply,
          (graphLift (decodeP ω hωΩ i)).toEquiv.apply_symm_apply]
      rw [graphLiftConjNullGraph_toAffineSubspace, hGm_sub]
      -- Commute `g_conj` through `applyCorrections` via `correctNullPlane_comm_G`.
      have hcomm : ∀ (ls : List (Fin s)) (S : AffineSubspace ℝ (QSpace n N)),
          (applyCorrections (fun l ↦ A₀ i (T_ω (a l))) ls S).map g_conj.toEquiv.toAffineMap =
          applyCorrections (fun l ↦ g_conj (A₀ i (T_ω (a l)))) ls (S.map g_conj.toEquiv.toAffineMap) := by
        intro ls
        induction ls with
        | nil => intro S; rfl
        | cons l rest ih =>
          intro S
          simp only [applyCorrections]
          rw [ih, correctNullPlane_comm_G]
      rw [hcomm sub (P₀ i).toAffineSubspace, hconj_P]
      simp_rw [hconj_pts]
    have hK_le : K_base + 1 ≤ K_u := by
      dsimp only [K_u]
      have : (1 : ℝ) ≤ (n : ℝ) + (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    obtain ⟨he1, he2, he3, he4⟩ := hentry i sub'
    refine ⟨G_out, hG_out_eq,
      ⟨fun r c ↦ (he1 r c).trans hK_le, fun r ↦ (he2 r).trans hK_le,
       fun r c ↦ (he3 r c).trans hK_le, fun r ↦ (he4 r).trans hK_le⟩,
      fun v ↦ ?_, fun α ↦ hdet i sub' α⟩
    have hnorm := matrix_mulVec_norm_le_of_entry_le G_out.B (K_base + 1) (by linarith) he1 v
    have hnorm2 : ‖WithLp.toLp 2 (G_out.B.mulVec v)‖ ≤ K_u * ‖WithLp.toLp 2 v‖ := by
      refine hnorm.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      dsimp only [K_u]; nlinarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm2 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
  -- Extract finite subcover of compact `Ω_param`!
  choose U_of T_of δ_of K_of hU_open hU_mem hδ_pos hK_pos hT_w hU_spec using fun ω : Ω_param ↦ hloc ω.1 ω.2
  obtain ⟨F_cov, hF_cov⟩ := hΩ_comp.elim_finite_subcover U_of hU_open
    (fun ω hω ↦ Set.mem_iUnion.mpr ⟨⟨ω, hω⟩, hU_mem ⟨ω, hω⟩⟩)
  by_cases hne : F_cov.Nonempty
  · let δ_out : ℝ := (F_cov.image δ_of).min' (hne.image _)
    let K_out : ℝ := (F_cov.image K_of).max' (hne.image _)
    have hδ_out_pos : 0 < δ_out := by
      obtain ⟨ω, _, hω⟩ := Finset.mem_image.mp (Finset.min'_mem (F_cov.image δ_of) (hne.image _))
      dsimp only [δ_out]; rw [← hω]; exact hδ_pos ω
    have hK_out_pos : 0 < K_out := by
      obtain ⟨ω, _, hω⟩ := Finset.mem_image.mp (Finset.max'_mem (F_cov.image K_of) (hne.image _))
      dsimp only [K_out]; rw [← hω]; exact hK_pos ω
    refine ⟨δ_out, K_out, hδ_out_pos, hK_out_pos, fun P_in A_in X C hP_b hA_w hX hC hdet ↦ ?_⟩
    let ω : MarkParam n N k₀ m := (fun i ↦ ((P_in i).B, (P_in i).b, (P_in i).Z, (P_in i).e),
      fun i ↦ toQLinRaw (A_in i), X, C)
    have hω_mem : ω ∈ Ω_param := by
      refine ⟨⟨fun i _ ↦ ⟨fun r _ c _ ↦ abs_le.mp ((hP_b i).1 r c),
          fun r _ ↦ abs_le.mp ((hP_b i).2.1 r),
          fun r _ c _ ↦ abs_le.mp ((hP_b i).2.2.1 r c),
          fun r _ ↦ abs_le.mp ((hP_b i).2.2.2 r)⟩,
        fun i _ ↦ ?_, fun i _ α _ ↦ hX i α, fun i _ α _ ↦ hC i α⟩,
        fun i ↦ (P_in i).hnull, fun i p q ↦ by simp only [ω, evalQLinRaw_toQLinRaw]; exact (A_in i).map_QForm p q, hdet⟩
      obtain ⟨hb1, hb2, hb3, hb4⟩ := toQLinRaw_entry_bound (A_in i) M_trans hM (hA_w i)
      have hq_to_box : ∀ q : QSpace n N, qCompNorm q ≤ M_box → q ∈ QBox := fun q hq ↦ by
        have h1 : ‖q.1‖ ≤ M_box := by dsimp [qCompNorm] at hq; linarith [norm_nonneg q.2.1, norm_nonneg q.2.2]
        have h2 : ‖q.2.1‖ ≤ M_box := by dsimp [qCompNorm] at hq; linarith [norm_nonneg q.1, norm_nonneg q.2.2]
        have h3 : ‖q.2.2‖ ≤ M_box := by dsimp [qCompNorm] at hq; linarith [norm_nonneg q.1, norm_nonneg q.2.1]
        exact ⟨fun r _ ↦ abs_le.mp ((norm_le_pi_norm q.1 r).trans h1),
          fun r _ ↦ abs_le.mp ((norm_le_pi_norm q.2.1 r).trans h2),
          fun r _ ↦ abs_le.mp ((norm_le_pi_norm q.2.2 r).trans h3)⟩
      exact ⟨fun j _ ↦ hq_to_box _ (hb1 j), fun j _ ↦ hq_to_box _ (hb2 j),
        fun k _ ↦ hq_to_box _ (hb3 k), hq_to_box _ hb4⟩
    obtain ⟨ω₀, hω₀F, hωU⟩ := Set.mem_iUnion₂.mp (hF_cov hω_mem)
    have hδ_le : δ_out ≤ δ_of ω₀ := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨ω₀, hω₀F, rfl⟩)
    have hK_le : K_of ω₀ ≤ K_out := Finset.le_max' _ _ (Finset.mem_image.mpr ⟨ω₀, hω₀F, rfl⟩)
    refine ⟨T_of ω₀, hT_w ω₀, fun i sub hsub ↦ ?_⟩
    obtain ⟨G_out, hG_eq, hG_ent, hG_op, hG_det⟩ := hU_spec ω₀ ω ⟨hωU, hω_mem⟩ i sub hsub
    have hdecP : decodeP ω hω_mem i = P_in i := rfl
    have hdecA : ∀ p, decodeA ω hω_mem i p = A_in i p := fun p ↦ evalQLinRaw_toQLinRaw (A_in i) p
    rw [hdecP] at hG_eq
    simp_rw [hdecA] at hG_eq
    refine ⟨G_out, hG_eq,
      ⟨fun r c ↦ (hG_ent.1 r c).trans hK_le, fun r ↦ (hG_ent.2.1 r).trans hK_le,
       fun r c ↦ (hG_ent.2.2.1 r c).trans hK_le, fun r ↦ (hG_ent.2.2.2 r).trans hK_le⟩,
      fun v ↦ (hG_op v).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hK_pos ω₀).le hK_le 2) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)),
      fun α ↦ lt_of_le_of_lt hδ_le (hG_det α)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, 1, zero_lt_one, zero_lt_one, fun P_in A_in X C hP_b hA_w hX hC hdet ↦ ?_⟩
    exfalso
    let ω : MarkParam n N k₀ m := (fun i ↦ ((P_in i).B, (P_in i).b, (P_in i).Z, (P_in i).e),
      fun i ↦ toQLinRaw (A_in i), X, C)
    have hω_mem : ω ∈ Ω_param := by
      refine ⟨⟨fun i _ ↦ ⟨fun r _ c _ ↦ abs_le.mp ((hP_b i).1 r c),
          fun r _ ↦ abs_le.mp ((hP_b i).2.1 r),
          fun r _ c _ ↦ abs_le.mp ((hP_b i).2.2.1 r c),
          fun r _ ↦ abs_le.mp ((hP_b i).2.2.2 r)⟩,
        fun i _ ↦ ?_, fun i _ α _ ↦ hX i α, fun i _ α _ ↦ hC i α⟩,
        fun i ↦ (P_in i).hnull, fun i p q ↦ by simp only [ω, evalQLinRaw_toQLinRaw]; exact (A_in i).map_QForm p q, hdet⟩
      obtain ⟨hb1, hb2, hb3, hb4⟩ := toQLinRaw_entry_bound (A_in i) M_trans hM (hA_w i)
      have hq_to_box : ∀ q : QSpace n N, qCompNorm q ≤ M_box → q ∈ QBox := fun q hq ↦ by
        have h1 : ‖q.1‖ ≤ M_box := by dsimp [qCompNorm] at hq; linarith [norm_nonneg q.2.1, norm_nonneg q.2.2]
        have h2 : ‖q.2.1‖ ≤ M_box := by dsimp [qCompNorm] at hq; linarith [norm_nonneg q.1, norm_nonneg q.2.2]
        have h3 : ‖q.2.2‖ ≤ M_box := by dsimp [qCompNorm] at hq; linarith [norm_nonneg q.1, norm_nonneg q.2.1]
        exact ⟨fun r _ ↦ abs_le.mp ((norm_le_pi_norm q.1 r).trans h1),
          fun r _ ↦ abs_le.mp ((norm_le_pi_norm q.2.1 r).trans h2),
          fun r _ ↦ abs_le.mp ((norm_le_pi_norm q.2.2 r).trans h3)⟩
      exact ⟨fun j _ ↦ hq_to_box _ (hb1 j), fun j _ ↦ hq_to_box _ (hb2 j),
        fun k _ ↦ hq_to_box _ (hb3 k), hq_to_box _ hb4⟩
    have := hF_cov hω_mem
    simp [hne] at this

/-- **Step 8.4b (B5 helper)**: A continuous map on a convex set that is `1`-Lipschitz on each piece
of a finite closed cover is globally `1`-Lipschitz on the convex set. -/
lemma lipschitzOn_of_finite_closed_cover {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Set E} (hB : Convex ℝ B) {U : E → F} (hU : ContinuousOn U B)
    {k : ℕ} {Q : Fin k → Set E} (hQ_closed : ∀ j, IsClosed (Q j))
    (hcov : B ⊆ ⋃ j, Q j)
    (hlip : ∀ j, ∀ x ∈ Q j ∩ B, ∀ y ∈ Q j ∩ B, ‖U x - U y‖ ≤ ‖x - y‖) :
    ∀ x ∈ B, ∀ y ∈ B, ‖U x - U y‖ ≤ ‖x - y‖ := by
  intro x hx y hy
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ B := fun t ht ↦
    hB hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
  have hγ_dist : ∀ s t : ℝ, ‖γ t - γ s‖ = |t - s| * ‖y - x‖ := fun s t ↦ by
    have heq : γ t - γ s = (t - s) • (y - x) := by dsimp only [γ]; module
    rw [heq, norm_smul, Real.norm_eq_abs]
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | ‖U (γ t) - U x‖ ≤ t * ‖y - x‖}
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    have : γ 0 = x := by simp [γ]
    simp [this]
  have hS_bdd : BddAbove S := ⟨1, fun t ht ↦ ht.1.2⟩
  let s : ℝ := sSup S
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_csSup hS_bdd h0S, csSup_le ⟨0, h0S⟩ fun t ht ↦ ht.1.2⟩
  have hUγ_cont : ContinuousOn (fun t ↦ U (γ t)) (Set.Icc 0 1) :=
    hU.comp hγ_cont.continuousOn fun t ht ↦ hγ_mem t ht
  have hS_closed : IsClosed S := by
    have h1 : IsClosed (Set.Icc (0 : ℝ) 1) := isClosed_Icc
    have h2 : ContinuousOn (fun t ↦ ‖U (γ t) - U x‖ - t * ‖y - x‖) (Set.Icc 0 1) :=
      (hUγ_cont.sub continuousOn_const).norm.sub (continuousOn_id.mul continuousOn_const)
    have h3 : S = {t ∈ Set.Icc (0 : ℝ) 1 | (fun t ↦ ‖U (γ t) - U x‖ - t * ‖y - x‖) t ≤ 0} := by
      ext t; simp [S]
    rw [h3]
    exact h2.preimage_isClosed_of_isClosed h1 isClosed_Iic
  have hs_S : s ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
  by_cases hs1 : s = 1
  · have h1S : (1 : ℝ) ∈ S := hs1 ▸ hs_S
    have hγ1 : γ 1 = y := by simp [γ]
    have hle : ‖U y - U x‖ ≤ ‖y - x‖ := by simpa [S, hγ1] using h1S.2
    rwa [norm_sub_rev (U y) (U x), norm_sub_rev y x] at hle
  · exfalso
    have hs_lt : s < 1 := lt_of_le_of_ne hs_mem.2 hs1
    -- For every `m : ℕ`, `t_m = s + (1 - s) / (m + 2) ∈ (s, 1]` lies in some `Q (j m)`.
    let tseq : ℕ → ℝ := fun m ↦ s + (1 - s) / ((m : ℝ) + 2)
    have htseq_mem : ∀ m, tseq m ∈ Set.Icc (0 : ℝ) 1 := fun m ↦ by
      have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hdiv : (1 - s) / ((m : ℝ) + 2) ≤ 1 - s := div_le_self (by linarith) (by linarith)
      exact ⟨by linarith [hs_mem.1, div_pos (sub_pos.mpr hs_lt) hm], by linarith⟩
    have htseq_gt : ∀ m, s < tseq m := fun m ↦ by
      have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      linarith [div_pos (sub_pos.mpr hs_lt) hm]
    have htseq_tendsto : Filter.Tendsto tseq Filter.atTop (nhds s) := by
      have h0 : Filter.Tendsto (fun m : ℕ ↦ (1 - s) / ((m : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa [tseq] using tendsto_const_nhds.add h0
    -- By pigeonhole over `Fin k`, some `j₀` contains infinitely many `γ (tseq m)`.
    have hpick : ∀ m, ∃ j : Fin k, γ (tseq m) ∈ Q j := fun m ↦
      Set.mem_iUnion.mp (hcov (hγ_mem (tseq m) (htseq_mem m)))
    choose jseq hjseq using hpick
    obtain ⟨j₀, hj₀_inf⟩ := Finite.exists_infinite_fiber jseq
    have hfreq : ∃ᶠ m in Filter.atTop, jseq m = j₀ := by
      rw [Filter.frequently_atTop]
      intro M
      have hne : ((jseq ⁻¹' {j₀}) \ Set.Iio M).Nonempty :=
        ((Set.infinite_coe_iff.mp hj₀_inf).diff (Set.finite_lt_nat M)).nonempty
      obtain ⟨m, hm1, hm2⟩ := hne
      exact ⟨m, not_lt.mp hm2, hm1⟩
    -- Since `Q j₀` is closed and `γ (tseq m) → γ s`, we get `γ s ∈ Q j₀`.
    have hγs_Q : γ s ∈ Q j₀ :=
      (hQ_closed j₀).mem_of_frequently_of_tendsto
        (hfreq.mono fun m hm ↦ hm ▸ hjseq m) (hγ_cont.continuousAt.tendsto.comp htseq_tendsto)
    -- Pick any `m` with `jseq m = j₀`: then `tseq m ∈ S`, contradicting `s = sSup S`.
    obtain ⟨m, _, hm⟩ := (Filter.frequently_atTop.mp hfreq) 0
    have htm_Q : γ (tseq m) ∈ Q j₀ := hm ▸ hjseq m
    have hstep := hlip j₀ (γ (tseq m)) ⟨htm_Q, hγ_mem _ (htseq_mem m)⟩
      (γ s) ⟨hγs_Q, hγ_mem s hs_mem⟩
    rw [hγ_dist, abs_of_pos (sub_pos.mpr (htseq_gt m))] at hstep
    have htm_S : tseq m ∈ S := by
      refine ⟨htseq_mem m, ?_⟩
      calc ‖U (γ (tseq m)) - U x‖
          ≤ ‖U (γ (tseq m)) - U (γ s)‖ + ‖U (γ s) - U x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (tseq m - s) * ‖y - x‖ + s * ‖y - x‖ := add_le_add hstep hs_S.2
        _ = tseq m * ‖y - x‖ := by ring
    exact not_lt.mpr (le_csSup hS_bdd htm_S) (htseq_gt m)

/-- Algebraic null-graph identity for `waveTriangular` and `coreCoeff` (§2, Eq. (8)):
for any sign sequence `σ : ℕ → ℝ` with `(σ k)^2 = 1`,
`waveTriangular σ i j + waveTriangular σ j i = coreCoeff σ n i * coreCoeff σ n j`. -/
lemma waveTriangular_null_identity (σ : ℕ → ℝ) (hσ : ∀ k, σ k ^ 2 = 1) :
    ∀ (n i j : ℕ), i < n → j < n →
      waveTriangular σ i j + waveTriangular σ j i = coreCoeff σ n i * coreCoeff σ n j := by
  intro n
  induction n with
  | zero => intro i j hi; exact (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    intro i j hi hj
    simp only [coreCoeff]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi_eq
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj_eq
      · simp only [hi'.ne', hj'.ne', ↓reduceIte, sub_zero]
        calc waveTriangular σ i j + waveTriangular σ j i
            = coreCoeff σ n i * coreCoeff σ n j := ih i j hi' hj'
          _ = σ n ^ 2 * (coreCoeff σ n i * coreCoeff σ n j) := by rw [hσ n, one_mul]
          _ = (σ n * coreCoeff σ n i) * (σ n * coreCoeff σ n j) := by ring
      · rw [hj_eq]
        simp only [hi'.ne', ↓reduceIte, sub_zero, coreCoeff_zero σ n n le_rfl, zero_sub]
        have h1 : waveTriangular σ i n = 0 := by
          simp [waveTriangular, hi'.ne, coreCoeff_zero σ i n hi'.le]
        have h2 : waveTriangular σ n i = -coreCoeff σ n i := by
          simp [waveTriangular, hi'.ne']
        rw [h1, h2, zero_add]
        calc -coreCoeff σ n i = -(σ n ^ 2) * coreCoeff σ n i := by rw [hσ n]; ring
          _ = (σ n * coreCoeff σ n i) * (σ n * -1) := by ring
    · rw [hi_eq]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj_eq
      · simp only [hj'.ne', ↓reduceIte, sub_zero, coreCoeff_zero σ n n le_rfl, zero_sub]
        have h1 : waveTriangular σ j n = 0 := by
          simp [waveTriangular, hj'.ne, coreCoeff_zero σ j n hj'.le]
        have h2 : waveTriangular σ n j = -coreCoeff σ n j := by
          simp [waveTriangular, hj'.ne']
        rw [h1, h2, add_zero]
        calc -coreCoeff σ n j = -(σ n ^ 2) * coreCoeff σ n j := by rw [hσ n]; ring
          _ = (σ n * -1) * (σ n * coreCoeff σ n j) := by ring
      · rw [hj_eq]
        simp only [↓reduceIte, coreCoeff_zero σ n n le_rfl, zero_sub, waveTriangular_diag]
        calc (1 / 2 : ℝ) + 1 / 2 = σ n ^ 2 := by rw [hσ n]; norm_num
          _ = (σ n * -1) * (σ n * -1) := by ring

/-- Explicit `NullGraph n N` for a branch `σ : Fin n → Bool` of the sawtooth fold with slopes `a_vec`
and constant offsets `(b_v, e_v)`. Its `B` matrix satisfies `2 • B = R * B₀(σ) * R`. -/
noncomputable def waveNullGraph {n N : ℕ} (hcodim : n < N)
    (a_vec : Fin n → ℝ) (σ : Fin n → Bool) (b_v : Fin n → ℝ) (e_v : Fin (N - n) → ℝ) :
    NullGraph n N :=
  let r : Fin n → ℝ := branchSlopes σ a_vec
  let σ_ext : ℕ → ℝ := fun k ↦ if hk : k < n then (if σ ⟨k, hk⟩ then (-1 : ℝ) else 1) else 1
  { B := Matrix.of fun i j ↦ (1 / 2 : ℝ) * r i * waveTriangular σ_ext i.val j.val * r j
    Z := Matrix.of fun k j ↦ if k.val = 0 then coreCoeff σ_ext n j.val * r j else 0
    b := b_v
    e := e_v
    hnull := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.mul_apply, smul_eq_mul]
      have hσ : ∀ k, σ_ext k ^ 2 = 1 := fun k ↦ by
        dsimp only [σ_ext]; split_ifs <;> norm_num
      have hid := waveTriangular_null_identity σ_ext hσ n i.val j.val i.isLt j.isLt
      have hk0 : (⟨0, Nat.sub_pos_of_lt hcodim⟩ : Fin (N - n)) ∈ Finset.univ := Finset.mem_univ _
      rw [Finset.sum_eq_single ⟨0, Nat.sub_pos_of_lt hcodim⟩]
      · simp only [↓reduceIte]
        calc 2 * ((1 / 2 : ℝ) * r i * waveTriangular σ_ext i.val j.val * r j +
              (1 / 2 : ℝ) * r j * waveTriangular σ_ext j.val i.val * r i)
            = r i * r j * (waveTriangular σ_ext i.val j.val + waveTriangular σ_ext j.val i.val) := by ring
          _ = r i * r j * (coreCoeff σ_ext n i.val * coreCoeff σ_ext n j.val) := by rw [hid]
          _ = coreCoeff σ_ext n i.val * r i * (coreCoeff σ_ext n j.val * r j) := by ring
      · intro k _ hkne
        have hk0' : k.val ≠ 0 := fun h ↦ hkne (Fin.ext h)
        simp [hk0']
      · intro h; exact (h hk0).elim }

/-- **Step 8.4b (B5a)**: Uniform Eq. (11) determinant reserve for `waveNullGraph` over all
`m`-tuples of `(X, C) ∈ isometrySpace n n × resolventClosure n` and all `2^n` sawtooth branches `σ`. -/
lemma eq11_uniform_wave_slopes (n N m : ℕ) (hcodim : n < N) :
    ∃ (choices : Finset {a_vec : Fin n → ℝ // ∀ i, a_vec i ∈ Set.Ioo (1 : ℝ) 2}) (δ_init : ℝ),
      0 < δ_init ∧
      ∀ (X : Fin m → Matrix (Fin n) (Fin n) ℝ)
        (C : Fin m → Matrix (Fin n) (Fin n) ℝ),
        (∀ α, X α ∈ isometrySpace n n) →
        (∀ α, C α ∈ resolventClosure n) →
        ∃ a_vec ∈ choices,
          ∀ (α : Fin m) (σ : Fin n → Bool),
            δ_init < |(1 - C α + (2 : ℝ) • ((X α)ᵀ * (waveNullGraph hcodim a_vec.val σ 0 0).B * X α) * C α).det| := by
  classical
  let e : (Fin m × (Fin n → Bool)) ≃ Fin (Fintype.card (Fin m × (Fin n → Bool))) :=
    Fintype.equivFin _
  let σ_ext_of : (Fin n → Bool) → ℕ → ℝ := fun σ k ↦
    if hk : k < n then (if σ ⟨k, hk⟩ then (-1 : ℝ) else 1) else 1
  let B₀_of : Fin (Fintype.card (Fin m × (Fin n → Bool))) → Matrix (Fin n) (Fin n) ℝ := fun idx ↦
    Matrix.of fun i j ↦ waveTriangular (σ_ext_of (e.symm idx).2) i.val j.val
  let b_of : Fin (Fintype.card (Fin m × (Fin n → Bool))) → Fin n → Bool := fun idx ↦
    (e.symm idx).2
  have hB₀_lt : ∀ idx, (B₀_of idx).IsLowerTriangular := fun idx ↦
    waveTriangular_lower (σ_ext_of (e.symm idx).2) n
  have hB₀_diag : ∀ idx i, B₀_of idx i i ≠ 0 := fun idx i ↦ by
    dsimp only [B₀_of, Matrix.of_apply]
    rw [waveTriangular_diag]
    norm_num
  obtain ⟨choices, δ_prod, hδ_prod, hchoices⟩ :=
    eq11_uniform_invertibility (n := n) (j := n) B₀_of b_of hB₀_lt hB₀_diag
  -- Uniform upper bound `M_det ≥ 1` on `|det(1 - C + 2 (Xᵀ B X) C)|` over the compact set
  -- `choices × (Fin n → Bool) × isometrySpace n n × resolventClosure n`.
  let K_pair : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) :=
    isometrySpace n n ×ˢ resolventClosure n
  have hK_pair : IsCompact K_pair := (isometrySpace_isCompact n n).prod (resolventClosure_isCompact n)
  have hM_exists : ∃ M : ℝ, 1 ≤ M ∧
      ∀ a_vec ∈ choices, ∀ (σ : Fin n → Bool) (X C : Matrix (Fin n) (Fin n) ℝ),
        X ∈ isometrySpace n n → C ∈ resolventClosure n →
        |(1 - C + (2 : ℝ) • (Xᵀ * (waveNullGraph hcodim a_vec.val σ 0 0).B * X) * C).det| ≤ M := by
    have hcont_det : Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
      have heq : (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) =
          fun M ↦ ∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ k : Fin n, M (τ k) k := by
        funext M; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      rw [heq]
      have hprod : ∀ (τ : Equiv.Perm (Fin n)) (s : Finset (Fin n)),
          Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ∏ k ∈ s, M (τ k) k) := by
        intro τ s; induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert k s hks ih =>
          have h1' : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ∏ j ∈ insert k s, M (τ j) j) =
              fun M ↦ M (τ k) k * ∏ j ∈ s, M (τ j) j := by funext M; exact Finset.prod_insert hks
          rw [h1']
          exact ((continuous_apply k).comp (continuous_apply (τ k) : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M (τ k)))).mul ih
      suffices ∀ s : Finset (Equiv.Perm (Fin n)),
          Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ∑ τ ∈ s, ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ k : Fin n, M (τ k) k) from
        this Finset.univ
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert τ s hτs ih =>
        have h1' : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ∑ ρ ∈ insert τ s, ((Equiv.Perm.sign ρ : ℤ) : ℝ) * ∏ k : Fin n, M (ρ k) k) =
            fun M ↦ ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ k : Fin n, M (τ k) k + ∑ ρ ∈ s, ((Equiv.Perm.sign ρ : ℤ) : ℝ) * ∏ k : Fin n, M (ρ k) k := by
          funext M; exact Finset.sum_insert hτs
        rw [h1']; exact (continuous_const.mul (hprod τ Finset.univ)).add ih
    have hbdd_each : ∀ (a_vec : {a : Fin n → ℝ // ∀ i, a i ∈ Set.Ioo (1 : ℝ) 2}) (σ : Fin n → Bool),
        ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K_pair,
          |(1 - p.2 + (2 : ℝ) • (p.1ᵀ * (waveNullGraph hcodim a_vec.val σ 0 0).B * p.1) * p.2).det| ≤ M := by
      intro a_vec σ
      let f : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ → ℝ := fun p ↦
        |(1 - p.2 + (2 : ℝ) • (p.1ᵀ * (waveNullGraph hcodim a_vec.val σ 0 0).B * p.1) * p.2).det|
      have hf_cont : Continuous f := by
        have hXT : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1ᵀ) :=
          continuous_pi fun r ↦ continuous_pi fun c ↦ (continuous_apply r).comp ((continuous_apply c).comp continuous_fst)
        have hM : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
            1 - p.2 + (2 : ℝ) • (p.1ᵀ * (waveNullGraph hcodim a_vec.val σ 0 0).B * p.1) * p.2) :=
          (continuous_const.sub continuous_snd).add
            (((continuous_const : Continuous (fun _ : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ (2 : ℝ))).smul
              ((hXT.mul continuous_const).mul continuous_fst)).mul continuous_snd)
        exact (hcont_det.comp hM).abs
      obtain ⟨M, hM⟩ := (hK_pair.image hf_cont).isBounded.subset_closedBall 0
      refine ⟨max M 0, le_max_right _ _, fun p hp ↦ ?_⟩
      have h1 := hM ⟨p, hp, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_abs] at h1
      exact h1.trans (le_max_left _ _)
    choose Mof hMof_nn hMof_le using hbdd_each
    refine ⟨1 + ∑ a_vec ∈ choices, ∑ σ : Fin n → Bool, Mof a_vec σ, ?_, fun a_vec ha σ X C hX hC ↦ ?_⟩
    · have hnn : 0 ≤ ∑ a_vec ∈ choices, ∑ σ : Fin n → Bool, Mof a_vec σ :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hMof_nn _ _
      linarith
    · have h1 : Mof a_vec σ ≤ ∑ σ' : Fin n → Bool, Mof a_vec σ' :=
        Finset.single_le_sum (f := fun σ' ↦ Mof a_vec σ') (fun _ _ ↦ hMof_nn _ _) (Finset.mem_univ σ)
      have h2 : (∑ σ' : Fin n → Bool, Mof a_vec σ') ≤ ∑ a' ∈ choices, ∑ σ' : Fin n → Bool, Mof a' σ' :=
        Finset.single_le_sum (f := fun a' ↦ ∑ σ' : Fin n → Bool, Mof a' σ')
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hMof_nn _ _) ha
      linarith [hMof_le a_vec σ (X, C) ⟨hX, hC⟩]
  obtain ⟨M, hM1, hM_le⟩ := hM_exists
  let K_card := Fintype.card (Fin m × (Fin n → Bool))
  refine ⟨choices, δ_prod / M ^ K_card, by positivity, fun X C hX hC ↦ ?_⟩
  obtain ⟨a_vec, ha_mem, _, hprod⟩ := hchoices
    (fun idx ↦ X (e.symm idx).1) (fun idx ↦ C (e.symm idx).1)
    (fun idx ↦ hX _) (fun idx ↦ hC _)
  refine ⟨a_vec, ha_mem, fun α σ ↦ ?_⟩
  have h2B : ∀ idx, (2 : ℝ) • (waveNullGraph hcodim a_vec.val (b_of idx) 0 0).B =
      Matrix.diagonal (branchSlopes (b_of idx) a_vec.val) * B₀_of idx *
      Matrix.diagonal (branchSlopes (b_of idx) a_vec.val) := fun idx ↦ by
    ext i j
    simp only [waveNullGraph, B₀_of, b_of, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  let f_det : Fin K_card → ℝ := fun idx ↦
    |(1 - C (e.symm idx).1 + (2 : ℝ) • ((X (e.symm idx).1)ᵀ *
      (waveNullGraph hcodim a_vec.val (b_of idx) 0 0).B * X (e.symm idx).1) * C (e.symm idx).1).det|
  have hprod' : δ_prod < ∏ idx : Fin K_card, f_det idx := by
    refine hprod.trans_eq (Finset.prod_congr rfl fun idx _ ↦ ?_)
    dsimp only [f_det]
    have hmul : (X (e.symm idx).1)ᵀ * Matrix.diagonal (branchSlopes (b_of idx) a_vec.val) * B₀_of idx *
        Matrix.diagonal (branchSlopes (b_of idx) a_vec.val) * X (e.symm idx).1 =
        (2 : ℝ) • ((X (e.symm idx).1)ᵀ * (waveNullGraph hcodim a_vec.val (b_of idx) 0 0).B * X (e.symm idx).1) := by
      symm
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, h2B idx]
      simp only [Matrix.mul_assoc]
    rw [hmul]
  let idx₀ : Fin K_card := e (α, σ)
  have hsplit : ∏ idx : Fin K_card, f_det idx =
      f_det idx₀ * ∏ idx ∈ Finset.univ.erase idx₀, f_det idx :=
    (Finset.mul_prod_erase Finset.univ f_det (Finset.mem_univ idx₀)).symm
  have hrest_le : ∏ idx ∈ Finset.univ.erase idx₀, f_det idx ≤ M ^ K_card := by
    have h1 : ∀ s : Finset (Fin K_card), ∏ idx ∈ s, f_det idx ≤ M ^ s.card := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert k s hks ih =>
        rw [Finset.prod_insert hks, Finset.card_insert_of_notMem hks, pow_succ']
        exact mul_le_mul (hM_le a_vec ha_mem (b_of k) _ _ (hX _) (hC _)) ih
          (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by linarith)
    exact (h1 _).trans (pow_le_pow_right₀ hM1 (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ idx₀), Finset.card_univ, Fintype.card_fin]
      omega))
  have hMpow_pos : (0 : ℝ) < M ^ K_card := by positivity
  have hlt : δ_prod / M ^ K_card < f_det idx₀ := by
    rw [div_lt_iff₀ hMpow_pos]
    calc δ_prod < f_det idx₀ * ∏ idx ∈ Finset.univ.erase idx₀, f_det idx := hsplit ▸ hprod'
      _ ≤ f_det idx₀ * M ^ K_card := mul_le_mul_of_nonneg_left hrest_le (abs_nonneg _)
  simpa [f_det, idx₀, b_of] using hlt

/-- Elementary bound `|coreCoeff σ i j| ≤ 2 ^ i` whenever `|σ k| ≤ 1` for all `k`. -/
lemma coreCoeff_abs_le (σ : ℕ → ℝ) (hσ : ∀ k, |σ k| ≤ 1) :
    ∀ i j : ℕ, |coreCoeff σ i j| ≤ (2 : ℝ) ^ i := by
  intro i
  induction i with
  | zero => intro j; simp [coreCoeff]
  | succ i ih =>
    intro j
    simp only [coreCoeff, abs_mul]
    have h1 : |coreCoeff σ i j - if i = j then 1 else 0| ≤ (2 : ℝ) ^ i + 1 := by
      calc |coreCoeff σ i j - if i = j then 1 else 0|
          ≤ |coreCoeff σ i j| + |if i = j then (1 : ℝ) else 0| := abs_sub _ _
        _ ≤ (2 : ℝ) ^ i + 1 := add_le_add (ih j) (by split_ifs <;> norm_num)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    calc |σ i| * |coreCoeff σ i j - if i = j then 1 else 0|
        ≤ 1 * ((2 : ℝ) ^ i + 1) := mul_le_mul (hσ i) h1 (abs_nonneg _) zero_le_one
      _ ≤ (2 : ℝ) ^ (i + 1) := by rw [pow_succ]; linarith

set_option maxHeartbeats 1200000 in
/-- **Step 8.4b (B5b)**: Given slopes `a_vec ∈ (1, 2)^n`, construct the initial piecewise-isometric
sawtooth chart map `U₀` on the compact convex ball `B_i = {x | frozenDist P₀ x x₀ ≤ 20 * b * ρ}`,
with finite closed convex `NullGraph` pieces (all having `B, Z` from `waveNullGraph`),
uniform entrywise and operator-norm bound `K_init`, `1`-Lipschitzness, and Eq. (9) tube `(8 n + 6) h`. -/
lemma initial_chart_map_of_slopes {n N : ℕ} (hcodim : n < N)
    (b h : ℝ) (hb : 0 < b) (hh : 0 < h)
    (a_vec : Fin n → ℝ) (ha : ∀ i, a_vec i ∈ Set.Ioo (1 : ℝ) 2)
    (P₀ : PolarData n N) (J_perp : Matrix (Fin N) (Fin (N - n)) ℝ)
    (hJp : J_perpᵀ * J_perp = 1) (hJJp : P₀.Jᵀ * J_perp = 0) (hJpJ : J_perpᵀ * P₀.J = 0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (y₀ : EuclideanSpace ℝ (Fin N))
    (ρ : ℝ) (hρ : 0 < ρ)
    (τ₀ : ℝ) (hτ₀_nn : 0 ≤ τ₀)
    (hT_bound : ∀ v : Fin n → ℝ, dotProduct (P₀.T.mulVec v) (P₀.T.mulVec v) ≤ τ₀ ^ 2 * dotProduct v v)
    (hτ₀_small : τ₀ ^ 2 * (((n : ℝ) + (n : ℝ)) * (2 : ℝ) ^ (n + 2)) ≤ 1 / 2) :
    let B_i : Set (EuclideanSpace ℝ (Fin n)) := {x | ‖WithLp.toLp 2 (P₀.T.mulVec (x - x₀).ofLp)‖ ≤ 20 * b * ρ}
    let K_init : ℝ := ((n : ℝ) + 1) * (40 * b + 16 * (n : ℝ) * h + 8 * h + 10) * (2 : ℝ) ^ (n + 3)
    let k_bound : ℕ := ((2 * (⌈(40 * b + 16 * (n : ℝ) * h + 2 + 4 * h) / h⌉₊ + 1) + 1) * 2) ^ n
    ∃ U₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N),
      (∀ x ∈ B_i, ∀ y ∈ B_i, ‖U₀ x - U₀ y‖ ≤ ‖x - y‖) ∧
      (∃ (k : ℕ) (Q : Fin k → Set (EuclideanSpace ℝ (Fin n))) (G : Fin k → NullGraph n N),
        k ≤ k_bound ∧
        (∀ j, IsClosed (Q j) ∧ Convex ℝ (Q j)) ∧
        B_i ⊆ ⋃ j, Q j ∧
        (∀ j, ∀ x ∈ Q j ∩ B_i, U₀ x = nullGraphAff x₀ y₀ P₀ J_perp ρ (G j) x) ∧
        (∀ j, ∃ σ : Fin n → Bool, (G j).B = (waveNullGraph hcodim a_vec σ 0 0).B ∧
          (G j).Z = (waveNullGraph hcodim a_vec σ 0 0).Z) ∧
        (∀ j, (∀ r c, |(G j).B r c| ≤ K_init) ∧ (∀ r, |(G j).b r| ≤ K_init) ∧
          (∀ r c, |(G j).Z r c| ≤ K_init) ∧ (∀ r, |(G j).e r| ≤ K_init)) ∧
        (∀ j, ∀ v, dotProduct ((G j).B.mulVec v) ((G j).B.mulVec v) ≤ K_init ^ 2 * dotProduct v v)) ∧
      (∀ x ∈ B_i,
        let p := chartPhysToQ x₀ y₀ P₀ J_perp ρ (x, U₀ x)
        ‖WithLp.toLp 2 (p.2.1 - (1 / 2 : ℝ) • p.1)‖ ≤ (8 * (n : ℝ) + 6) * h ∧
        ‖WithLp.toLp 2 p.2.2‖ ≤ (8 * (n : ℝ) + 6) * h) := by
  classical
  intro B_i K_init k_bound
  let a_ext : ℕ → ℝ := fun k ↦ if hk : k < n then a_vec ⟨k, hk⟩ else 3 / 2
  let b_ext : ℕ → ℝ := fun k ↦ 2 / a_ext k
  have ha1 : ∀ k, 1 ≤ a_ext k := fun k ↦ by
    dsimp only [a_ext]; split_ifs with hk
    · exact (ha ⟨k, hk⟩).1.le
    · norm_num
  have ha2 : ∀ k, a_ext k ≤ 2 := fun k ↦ by
    dsimp only [a_ext]; split_ifs with hk
    · exact (ha ⟨k, hk⟩).2.le
    · norm_num
  have hb1 : ∀ k, 1 ≤ b_ext k := fun k ↦ by
    dsimp only [b_ext]; rw [le_div_iff₀ (by linarith [ha1 k])]; linarith [ha2 k]
  have hb2 : ∀ k, b_ext k ≤ 2 := fun k ↦ by
    dsimp only [b_ext]; rw [div_le_iff₀ (by linarith [ha1 k])]; linarith [ha1 k]
  have hab : ∀ k, a_ext k * b_ext k = 2 := fun k ↦ by
    dsimp only [b_ext]; exact mul_div_cancel₀ 2 (by linarith [ha1 k])
  have hs : ∀ k, a_ext k + b_ext k ≠ 0 := fun k ↦ by linarith [ha1 k, hb1 k]
  let uExt : EuclideanSpace ℝ (Fin n) → ℕ → ℝ := fun u k ↦ if hk : k < n then u.ofLp ⟨k, hk⟩ else 0
  let vMap : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun u ↦
    WithLp.toLp 2 (fun i : Fin n ↦ foldV a_ext b_ext h (uExt u) i.val)
  let wMap : EuclideanSpace ℝ (Fin n) → Fin (N - n) → ℝ := fun u k ↦
    if k.val = 0 then foldZ a_ext b_ext h (uExt u) n else 0
  let qMap : EuclideanSpace ℝ (Fin n) → QSpace n N := fun u ↦
    (u.ofLp, (vMap u).ofLp, wMap u)
  -- Continuity of `vMap` and `wMap`.
  have huExt_cont : ∀ k, Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦ uExt u k) := fun k ↦ by
    dsimp only [uExt]; split_ifs with hk
    · exact (continuous_apply ⟨k, hk⟩).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous
    · exact continuous_const
  have hvMap_cont : Continuous vMap := by
    refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    exact (continuous_foldV a_ext b_ext h (fun k ↦ by linarith [ha1 k]) (fun k ↦ by linarith [hb1 k])
      hh.le i.val).comp (continuous_pi huExt_cont)
  have hwMap_cont : Continuous wMap := by
    refine continuous_pi fun k ↦ ?_
    dsimp only [wMap]; split_ifs
    · exact (continuous_foldZ a_ext b_ext h (fun k ↦ by linarith [ha1 k]) (fun k ↦ by linarith [hb1 k])
        hh.le n).comp (continuous_pi huExt_cont)
    · exact continuous_const
  -- Entrywise bound on `waveNullGraph hcodim a_vec σ 0 0`.
  have hB_ent : ∀ (σ : Fin n → Bool) (r c : Fin n),
      |(waveNullGraph hcodim a_vec σ 0 0).B r c| ≤ (2 : ℝ) ^ (n + 2) := fun σ r c ↦ by
    dsimp only [waveNullGraph, Matrix.of_apply]
    have hr_le : ∀ i : Fin n, |branchSlopes σ a_vec i| ≤ 2 := fun i ↦ by
      dsimp only [branchSlopes]
      split_ifs
      · rw [abs_of_pos (div_pos (by norm_num : (0 : ℝ) < 2) (by linarith [(ha i).1])),
          div_le_iff₀ (by linarith [(ha i).1])]
        linarith [(ha i).1]
      · rw [abs_of_pos (by linarith [(ha i).1])]; exact (ha i).2.le
    have hσ_le : ∀ k, |if hk : k < n then (if σ ⟨k, hk⟩ then (-1 : ℝ) else 1) else 1| ≤ 1 := fun k ↦ by
      split_ifs <;> norm_num
    have hwt : |waveTriangular (fun k ↦ if hk : k < n then (if σ ⟨k, hk⟩ then (-1 : ℝ) else 1) else 1) r.val c.val| ≤
        (2 : ℝ) ^ n + 1 / 2 := by
      dsimp only [waveTriangular]
      calc |(if r.val = c.val then (1 / 2 : ℝ) else 0) - coreCoeff _ r.val c.val|
          ≤ |if r.val = c.val then (1 / 2 : ℝ) else 0| + |coreCoeff _ r.val c.val| := abs_sub _ _
        _ ≤ 1 / 2 + (2 : ℝ) ^ r.val := add_le_add (by split_ifs <;> norm_num) (coreCoeff_abs_le _ hσ_le r.val c.val)
        _ ≤ 1 / 2 + (2 : ℝ) ^ n := add_le_add le_rfl (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) r.isLt.le)
        _ = (2 : ℝ) ^ n + 1 / 2 := add_comm _ _
    have h1 : |(1 / 2 : ℝ) * branchSlopes σ a_vec r *
        waveTriangular (fun k ↦ if hk : k < n then (if σ ⟨k, hk⟩ then (-1 : ℝ) else 1) else 1) r.val c.val *
        branchSlopes σ a_vec c| ≤ (1 / 2 : ℝ) * 2 * ((2 : ℝ) ^ n + 1 / 2) * 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h12 : (1 / 2 : ℝ) * |branchSlopes σ a_vec r| ≤ (1 / 2 : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left (hr_le r) (by norm_num)
      have h123 : (1 / 2 : ℝ) * |branchSlopes σ a_vec r| * |waveTriangular _ r.val c.val| ≤
          (1 / 2 : ℝ) * 2 * ((2 : ℝ) ^ n + 1 / 2) :=
        mul_le_mul h12 hwt (abs_nonneg _) (by positivity)
      exact mul_le_mul h123 (hr_le c) (abs_nonneg _) (by positivity)
    have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hpow : (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n := by rw [pow_add]; ring
    linarith
  have hZ_ent : ∀ (σ : Fin n → Bool) (r : Fin (N - n)) (c : Fin n),
      |(waveNullGraph hcodim a_vec σ 0 0).Z r c| ≤ (2 : ℝ) ^ (n + 2) := fun σ r c ↦ by
    dsimp only [waveNullGraph, Matrix.of_apply]
    split_ifs
    · rw [abs_mul]
      have hσ_le : ∀ k, |if hk : k < n then (if σ ⟨k, hk⟩ then (-1 : ℝ) else 1) else 1| ≤ 1 := fun k ↦ by
        split_ifs <;> norm_num
      have hr_le : |branchSlopes σ a_vec c| ≤ 2 := by
        dsimp only [branchSlopes]; split_ifs
        · rw [abs_of_pos (div_pos two_pos (by linarith [(ha c).1]))]
          rw [div_le_iff₀ (by linarith [(ha c).1])]; linarith [(ha c).1]
        · rw [abs_of_pos (by linarith [(ha c).1])]; exact (ha c).2.le
      have h1 := mul_le_mul (coreCoeff_abs_le _ hσ_le n c.val) hr_le (abs_nonneg _) (by positivity)
      have hpow : (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n := by rw [pow_add]; ring
      have h2n : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
      linarith
    · simp
  -- On any cell of constant `foldLabel`, `vMap` and `wMap` are affine with matrices from `waveNullGraph`.
  have hcell_affine : ∀ (u₁ u₂ : EuclideanSpace ℝ (Fin n)),
      (∀ i : Fin n, foldLabel a_ext b_ext h (uExt u₁) i.val = foldLabel a_ext b_ext h (uExt u₂) i.val) →
      let σ : Fin n → Bool := fun i ↦ (foldLabel a_ext b_ext h (uExt u₁) i.val).2
      let G0 := waveNullGraph hcodim a_vec σ 0 0
      (vMap u₁).ofLp - (vMap u₂).ofLp = G0.B.mulVec (u₁.ofLp - u₂.ofLp) ∧
      wMap u₁ - wMap u₂ = G0.Z.mulVec (u₁.ofLp - u₂.ofLp) := by
    intro u₁ u₂ hlab
    dsimp only
    let σ : Fin n → Bool := fun i ↦ (foldLabel a_ext b_ext h (uExt u₁) i.val).2
    let G0 := waveNullGraph hcodim a_vec σ 0 0
    have hlab_lt : ∀ k < n, foldLabel a_ext b_ext h (uExt u₁) k = foldLabel a_ext b_ext h (uExt u₂) k :=
      fun k hk ↦ hlab ⟨k, hk⟩
    have hr_eq : ∀ j : Fin n,
        (if (foldLabel a_ext b_ext h (uExt u₁) j.val).2 then b_ext j.val else a_ext j.val) =
        branchSlopes σ a_vec j := fun j ↦ by
      dsimp only [σ, branchSlopes, b_ext, a_ext]
      simp [j.isLt]
    have hσ_eq : ∀ k < n,
        (if (foldLabel a_ext b_ext h (uExt u₁) k).2 then (-1 : ℝ) else 1) =
        (if hk : k < n then (if σ ⟨k, hk⟩ then (-1 : ℝ) else 1) else 1) := fun k hk ↦ by
      simp [σ, hk]
    have hcore_eq : ∀ i ≤ n, ∀ j < i,
        coreCoeff (fun k ↦ if (foldLabel a_ext b_ext h (uExt u₁) k).2 then (-1 : ℝ) else 1) i j =
        coreCoeff (fun k ↦ if hk : k < n then (if σ ⟨k, hk⟩ then (-1 : ℝ) else 1) else 1) i j := by
      intro i
      induction i with
      | zero => intro _ j hj; exact (Nat.not_lt_zero j hj).elim
      | succ i ih =>
        intro hi j hj
        simp only [coreCoeff]
        rw [hσ_eq i (by omega)]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj_eq
        · rw [ih (by omega) j hj']
        · rw [hj_eq]; simp [coreCoeff_zero _ i i le_rfl]
    constructor
    · ext i
      have hv := foldV_core a_ext b_ext (uExt u₁) (uExt u₂) h hh.ne' hab hs i.val
        (fun k hk ↦ hlab_lt k (lt_of_le_of_lt hk i.isLt))
      dsimp only at hv
      simp only [Pi.sub_apply, vMap, Matrix.mulVec, dotProduct, waveNullGraph, Matrix.of_apply]
      have hsum_eq : ∑ j ∈ Finset.range (i.val + 1),
          waveTriangular (fun k ↦ if (foldLabel a_ext b_ext h (uExt u₁) k).2 then (-1 : ℝ) else 1) i.val j *
          ((if (foldLabel a_ext b_ext h (uExt u₁) j).2 then b_ext j else a_ext j) * (uExt u₁ j - uExt u₂ j)) =
          ∑ j : Fin n,
            waveTriangular (fun k ↦ if hk : k < n then (if σ ⟨k, hk⟩ then (-1 : ℝ) else 1) else 1) i.val j.val *
            (branchSlopes σ a_vec j * (u₁.ofLp j - u₂.ofLp j)) := by
        have hstep1 : ∑ j ∈ Finset.range (i.val + 1),
            waveTriangular (fun k ↦ if (foldLabel a_ext b_ext h (uExt u₁) k).2 then (-1 : ℝ) else 1) i.val j *
            ((if (foldLabel a_ext b_ext h (uExt u₁) j).2 then b_ext j else a_ext j) * (uExt u₁ j - uExt u₂ j)) =
            ∑ j ∈ Finset.range n,
              waveTriangular (fun k ↦ if (foldLabel a_ext b_ext h (uExt u₁) k).2 then (-1 : ℝ) else 1) i.val j *
              ((if (foldLabel a_ext b_ext h (uExt u₁) j).2 then b_ext j else a_ext j) * (uExt u₁ j - uExt u₂ j)) := by
          refine Finset.sum_subset (Finset.range_mono i.isLt) fun j hj1 hj2 ↦ ?_
          have hlt : i.val < j := by rw [Finset.mem_range] at hj1 hj2; omega
          simp [waveTriangular, hlt.ne, coreCoeff_zero _ i.val j hlt.le]
        rw [hstep1, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hr_eq j]
        have hu1j : uExt u₁ j.val = u₁.ofLp j := by simp [uExt, j.isLt]
        have hu2j : uExt u₂ j.val = u₂.ofLp j := by simp [uExt, j.isLt]
        rw [hu1j, hu2j]
        by_cases hji : j.val ≤ i.val
        · rcases eq_or_lt_of_le hji with hjeq | hlt
          · simp [waveTriangular, hjeq, coreCoeff_zero _ i.val i.val le_rfl]
          · simp only [waveTriangular, hcore_eq i.val i.isLt.le j.val hlt]
        · have hlt : i.val < j.val := Nat.lt_of_not_ge hji
          simp [waveTriangular, hlt.ne, coreCoeff_zero _ i.val j.val hlt.le]
      rw [hr_eq i, hsum_eq] at hv
      have hmul_sum : ∑ x : Fin n,
          (1 / 2 : ℝ) * branchSlopes σ a_vec i *
            waveTriangular (fun k ↦ if hk : k < n then (if σ ⟨k, hk⟩ then (-1 : ℝ) else 1) else 1) i.val x.val *
            branchSlopes σ a_vec x * (u₁.ofLp x - u₂.ofLp x) =
          (1 / 2 : ℝ) * (branchSlopes σ a_vec i * ∑ j : Fin n,
            waveTriangular (fun k ↦ if hk : k < n then (if σ ⟨k, hk⟩ then (-1 : ℝ) else 1) else 1) i.val j.val *
            (branchSlopes σ a_vec j * (u₁.ofLp j - u₂.ofLp j))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hmul_sum, ← hv]; ring
    · ext k
      simp only [Pi.sub_apply, wMap, Matrix.mulVec, dotProduct, waveNullGraph, Matrix.of_apply]
      split_ifs with hk0
      · have hz := foldZ_core a_ext b_ext (uExt u₁) (uExt u₂) h hh.ne' hab hs n hlab_lt
        dsimp only at hz
        rw [coreZ_sum] at hz
        rw [hz, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hjn : j.val < n := j.isLt
        have hu1j : uExt u₁ j.val = u₁.ofLp j := by simp [uExt, hjn]
        have hu2j : uExt u₂ j.val = u₂.ofLp j := by simp [uExt, hjn]
        rw [hcore_eq n le_rfl j.val hjn, hr_eq j, hu1j, hu2j, mul_assoc]
      · simp
  -- Global Lipschitzness of `vMap` with constant `L_v = (n + n) * 2^(n+2)`.
  let L_v : ℝ := ((n : ℝ) + (n : ℝ)) * (2 : ℝ) ^ (n + 2)
  have hLv_nn : 0 ≤ L_v := by positivity
  have hvMap_lip : ∀ u₁ u₂ : EuclideanSpace ℝ (Fin n), ‖vMap u₁ - vMap u₂‖ ≤ L_v * ‖u₁ - u₂‖ := by
    intro u₁ u₂
    by_cases hn0 : n = 0
    · subst hn0
      have h0 : vMap u₁ - vMap u₂ = 0 := by ext i; exact i.elim0
      rw [h0, norm_zero]; positivity
    · have hLv_pos : 0 < L_v := by
        have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        positivity
      let R : ℝ := max ‖u₁‖ ‖u₂‖ + 1
      let B_R : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R
      have hu₁R : u₁ ∈ B_R := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith [le_max_left ‖u₁‖ ‖u₂‖]
      have hu₂R : u₂ ∈ B_R := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith [le_max_right ‖u₁‖ ‖u₂‖]
      -- Finitely many `foldLabel`s on `B_R`.
      let labOf : EuclideanSpace ℝ (Fin n) → (Fin n → ℤ × Bool) := fun u i ↦
        foldLabel a_ext b_ext h (uExt u) i.val
      have hfin : (labOf '' B_R).Finite := by
        let S_i : Fin n → Set (ℤ × Bool) := fun i ↦
          (fun u ↦ foldLabel a_ext b_ext h u i.val) '' {u : ℕ → ℝ | |u i.val| ≤ R}
        have hS_fin : ∀ i, (S_i i).Finite := fun i ↦
          finite_foldLabel a_ext b_ext h R hh ha1 hb1 ha2 hb2 hab i.val
        have hsub : labOf '' B_R ⊆ {f : Fin n → ℤ × Bool | ∀ i, f i ∈ S_i i} := by
          rintro ℓ ⟨u, hu, rfl⟩ i
          refine ⟨uExt u, ?_, rfl⟩
          simp only [Set.mem_ofPred_eq, uExt, i.isLt, ↓reduceDIte]
          have hnorm : ‖u‖ ≤ R := by simpa [B_R, Metric.mem_closedBall, dist_zero_right] using hu
          exact (PiLp.norm_apply_le u i).trans hnorm
        exact (Set.Finite.pi' hS_fin).subset hsub
      let : Fintype (labOf '' B_R) := hfin.fintype
      let eL := Fintype.equivFin (labOf '' B_R)
      let C_cell : Fin (Fintype.card (labOf '' B_R)) → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦
        closure {u ∈ B_R | labOf u = (eL.symm j).val}
      have hlip_scaled := lipschitzOn_of_finite_closed_cover
        (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
        ((continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin n) ↦ (L_v⁻¹ : ℝ))).smul hvMap_cont).continuousOn
        (Q := C_cell) (fun _ ↦ isClosed_closure)
        (fun u hu ↦ Set.mem_iUnion.mpr ⟨eL ⟨labOf u, ⟨u, hu, rfl⟩⟩,
          subset_closure ⟨hu, by simp [eL]⟩⟩)
        (fun j x hx y hy ↦ by
          -- On `{u ∈ B_R | labOf u = ℓ}`, `‖vMap u - vMap v‖ ≤ L_v * ‖u - v‖`; extends to closure by continuity.
          let S_j := {u ∈ B_R | labOf u = (eL.symm j).val}
          have hS_lip : ∀ a ∈ S_j, ∀ b ∈ S_j, ‖(L_v⁻¹ : ℝ) • vMap a - (L_v⁻¹ : ℝ) • vMap b‖ ≤ ‖a - b‖ := by
            intro a ha b hb
            have hlab : ∀ i : Fin n, foldLabel a_ext b_ext h (uExt a) i.val = foldLabel a_ext b_ext h (uExt b) i.val :=
              fun i ↦ (congr_fun ha.2 i).trans (congr_fun hb.2 i).symm
            have haff := (hcell_affine a b hlab).1
            rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hLv_pos)]
            have hdiff : vMap a - vMap b = WithLp.toLp 2 ((waveNullGraph hcodim a_vec (fun i ↦ (foldLabel a_ext b_ext h (uExt a) i.val).2) 0 0).B.mulVec (a.ofLp - b.ofLp)) := by
              ext i; exact congr_fun haff i
            rw [hdiff]
            have hnorm := matrix_mulVec_norm_le_of_entry_le
              (waveNullGraph hcodim a_vec (fun i ↦ (foldLabel a_ext b_ext h (uExt a) i.val).2) 0 0).B
              ((2 : ℝ) ^ (n + 2)) (by positivity) (hB_ent _) (a.ofLp - b.ofLp)
            have heq_ab : WithLp.toLp 2 (a.ofLp - b.ofLp) = a - b := rfl
            rw [heq_ab] at hnorm
            rw [inv_mul_le_iff₀ hLv_pos]
            exact hnorm
          -- Extend `hS_lip` from `S_j` to `closure S_j` via `mem_closure_iff_seq_limit`.
          obtain ⟨as, has_mem, has_lim⟩ := mem_closure_iff_seq_limit.mp hx.1
          obtain ⟨bs, hbs_mem, hbs_lim⟩ := mem_closure_iff_seq_limit.mp hy.1
          have hcont_sv : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦ (L_v⁻¹ : ℝ) • vMap u) :=
            (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin n) ↦ (L_v⁻¹ : ℝ))).smul hvMap_cont
          have hlim_l : Filter.Tendsto (fun m ↦ ‖(L_v⁻¹ : ℝ) • vMap (as m) - (L_v⁻¹ : ℝ) • vMap (bs m)‖) Filter.atTop
              (nhds ‖(L_v⁻¹ : ℝ) • vMap x - (L_v⁻¹ : ℝ) • vMap y‖) :=
            ((hcont_sv.continuousAt.tendsto.comp has_lim).sub
              (hcont_sv.continuousAt.tendsto.comp hbs_lim)).norm
          have hlim_r : Filter.Tendsto (fun m ↦ ‖as m - bs m‖) Filter.atTop (nhds ‖x - y‖) :=
            (has_lim.sub hbs_lim).norm
          exact le_of_tendsto_of_tendsto hlim_l hlim_r
            (Filter.Eventually.of_forall fun m ↦ hS_lip (as m) (has_mem m) (bs m) (hbs_mem m)))
        u₁ hu₁R u₂ hu₂R
      change ‖(L_v⁻¹ : ℝ) • vMap u₁ - (L_v⁻¹ : ℝ) • vMap u₂‖ ≤ ‖u₁ - u₂‖ at hlip_scaled
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hLv_pos),
        inv_mul_le_iff₀ hLv_pos] at hlip_scaled
      exact hlip_scaled
  -- Shared helper for `P₀.T` norm bound and `Matrix.toEuclideanLin (P₀.T * P₀.T)`.
  have hnorm_T : ∀ w : EuclideanSpace ℝ (Fin n), ‖WithLp.toLp 2 (P₀.T.mulVec w.ofLp)‖ ≤ τ₀ * ‖w‖ := fun w ↦ by
    have hsq := hT_bound w.ofLp
    have h1 : ‖WithLp.toLp 2 (P₀.T.mulVec w.ofLp)‖ ^ 2 = dotProduct (P₀.T.mulVec w.ofLp) (P₀.T.mulVec w.ofLp) := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
    have h2 : ‖w‖ ^ 2 = dotProduct w.ofLp w.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
    have h3 : ‖WithLp.toLp 2 (P₀.T.mulVec w.ofLp)‖ ^ 2 ≤ (τ₀ * ‖w‖) ^ 2 := by
      rw [h1, mul_pow, h2]; exact hsq
    nlinarith [norm_nonneg (WithLp.toLp 2 (P₀.T.mulVec w.ofLp)), mul_nonneg hτ₀_nn (norm_nonneg w)]
  have hT2_eq : ∀ w : EuclideanSpace ℝ (Fin n),
      Matrix.toEuclideanLin (P₀.T * P₀.T) w = WithLp.toLp 2 (P₀.T.mulVec (P₀.T.mulVec w.ofLp)) := fun w ↦ by
    ext i
    change ((P₀.T * P₀.T).mulVec w.ofLp) i = (P₀.T.mulVec (P₀.T.mulVec w.ofLp)) i
    rw [Matrix.mulVec_mulVec]
  -- Apply `sawtooth_graph_projection_bijective` to `u ↦ u + P₀.T² (vMap u)`.
  have hT2_lip : LipschitzWith (1 / 2 : NNReal)
      (fun u ↦ Matrix.toEuclideanLin (P₀.T * P₀.T) (vMap u)) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro u₁ u₂
    change ‖Matrix.toEuclideanLin (P₀.T * P₀.T) (vMap u₁) - Matrix.toEuclideanLin (P₀.T * P₀.T) (vMap u₂)‖ ≤
      (1 / 2 : ℝ) * ‖u₁ - u₂‖
    rw [← map_sub, hT2_eq]
    calc ‖WithLp.toLp 2 (P₀.T.mulVec (P₀.T.mulVec (vMap u₁ - vMap u₂).ofLp))‖
        ≤ τ₀ * ‖WithLp.toLp 2 (P₀.T.mulVec (vMap u₁ - vMap u₂).ofLp)‖ :=
          hnorm_T (WithLp.toLp 2 (P₀.T.mulVec (vMap u₁ - vMap u₂).ofLp))
      _ ≤ τ₀ * (τ₀ * ‖vMap u₁ - vMap u₂‖) := mul_le_mul_of_nonneg_left (hnorm_T _) hτ₀_nn
      _ = τ₀ ^ 2 * ‖vMap u₁ - vMap u₂‖ := by ring
      _ ≤ τ₀ ^ 2 * (L_v * ‖u₁ - u₂‖) := mul_le_mul_of_nonneg_left (hvMap_lip u₁ u₂) (sq_nonneg τ₀)
      _ = (τ₀ ^ 2 * L_v) * ‖u₁ - u₂‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖ := mul_le_mul_of_nonneg_right hτ₀_small (norm_nonneg _)
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun u ↦
    u + Matrix.toEuclideanLin (P₀.T * P₀.T) (vMap u)
  have hΦ_bij : Function.Bijective Φ :=
    sawtooth_graph_projection_bijective P₀.T vMap (1 / 2 : NNReal)
      (by norm_num) hT2_lip
  let Φ_equiv := Equiv.ofBijective Φ hΦ_bij
  have hT_unit : IsUnit P₀.T := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv; by_contra hne
    have hpos := P₀.hT_pos (u - v) (sub_ne_zero.mpr hne)
    rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hT_det : IsUnit P₀.T.det := (Matrix.isUnit_iff_isUnit_det _).mp hT_unit
  -- Coordinate map `uOf : x ↦ Φ⁻¹(ρ⁻¹ T (x - x₀))` and initial map `U₀ x = chartQToY (qMap (uOf x))`.
  let uOf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
    Φ_equiv.symm (WithLp.toLp 2 (ρ⁻¹ • P₀.T.mulVec (x.ofLp - x₀.ofLp)))
  let U₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N) := fun x ↦
    chartQToY y₀ P₀ J_perp ρ (qMap (uOf x))
  have hx_eq : ∀ x, chartQToX x₀ P₀ ρ (qMap (uOf x)) = x := fun x ↦ by
    have hΦu : Φ (uOf x) = WithLp.toLp 2 (ρ⁻¹ • P₀.T.mulVec (x.ofLp - x₀.ofLp)) :=
      Φ_equiv.apply_symm_apply _
    have hΦu' : (uOf x).ofLp + (P₀.T * P₀.T).mulVec (vMap (uOf x)).ofLp =
        ρ⁻¹ • P₀.T.mulVec (x.ofLp - x₀.ofLp) := by
      ext i; exact congr_arg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp i) hΦu
    ext i
    simp only [chartQToX, qMap]
    have hTinv : P₀.T⁻¹.mulVec ((uOf x).ofLp + (P₀.T * P₀.T).mulVec (vMap (uOf x)).ofLp) =
        ρ⁻¹ • (x.ofLp - x₀.ofLp) := by
      rw [hΦu', Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hT_det, Matrix.one_mulVec]
    have hTinv_i := congr_fun hTinv i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hTinv_i
    change x₀.ofLp i + ρ * (P₀.T⁻¹.mulVec ((uOf x).ofLp + (P₀.T * P₀.T).mulVec (vMap (uOf x)).ofLp) i) = x.ofLp i
    rw [hTinv_i, ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
    ring
  have hphys_eq : ∀ x, chartPhysToQ x₀ y₀ P₀ J_perp ρ (x, U₀ x) = qMap (uOf x) := fun x ↦ by
    have h1 := chartQToPhys_left_inv x₀ y₀ P₀ J_perp hJp hJJp hJpJ ρ hρ.ne' (qMap (uOf x))
    rwa [hx_eq x] at h1
  -- Bound `‖uOf x‖ ≤ R_box` for `x ∈ B_i`.
  let R_box : ℝ := 40 * b + 16 * (n : ℝ) * h + 2
  have huOf_bound : ∀ x ∈ B_i, ‖uOf x‖ ≤ R_box := fun x hx ↦ by
    have hΦx : ‖Φ (uOf x)‖ ≤ 20 * b := by
      have h1 : Φ (uOf x) = WithLp.toLp 2 (ρ⁻¹ • P₀.T.mulVec (x.ofLp - x₀.ofLp)) :=
        Φ_equiv.apply_symm_apply _
      rw [h1]
      have h2 : ‖WithLp.toLp 2 (ρ⁻¹ • P₀.T.mulVec (x.ofLp - x₀.ofLp))‖ =
          ρ⁻¹ * ‖WithLp.toLp 2 (P₀.T.mulVec (x - x₀).ofLp)‖ := by
        change ‖ρ⁻¹ • WithLp.toLp 2 (P₀.T.mulVec (x - x₀).ofLp)‖ = _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ)]
      rw [h2, inv_mul_le_iff₀ hρ]
      have hx' : ‖WithLp.toLp 2 (P₀.T.mulVec (x - x₀).ofLp)‖ ≤ 20 * b * ρ := hx
      linarith
    have hv0 : ‖vMap 0‖ ≤ 8 * (n : ℝ) * h := by
      have hsq : ‖vMap 0‖ ^ 2 ≤ (8 * (n : ℝ) * h) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin n, ‖(vMap 0).ofLp i‖ ^ 2
            ≤ ∑ _i : Fin n, (8 * h) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              have hvb := foldV_bounds a_ext b_ext (uExt 0) h hh ha1 hb1 ha2 hb2 hab i.val
              have hu0 : uExt 0 i.val = 0 := by simp [uExt]
              rw [hu0, zero_div, sub_zero] at hvb
              rw [Real.norm_eq_abs]
              exact sq_le_sq' (by linarith [abs_nonneg (foldV a_ext b_ext h (uExt 0) i.val)]) hvb
          _ = (n : ℝ) * (8 * h) ^ 2 := by simp
          _ ≤ (8 * (n : ℝ) * h) ^ 2 := by
              by_cases hn0 : n = 0
              · subst hn0; simp
              · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
                nlinarith [sq_nonneg (8 * h)]
      nlinarith [norm_nonneg (vMap 0), show 0 ≤ 8 * (n : ℝ) * h by positivity]
    have hT2v0 : ‖Matrix.toEuclideanLin (P₀.T * P₀.T) (vMap 0)‖ ≤ 8 * (n : ℝ) * h := by
      by_cases hn0 : n = 0
      · subst hn0
        have h0 : Matrix.toEuclideanLin (P₀.T * P₀.T) (vMap 0) = 0 := by ext i; exact i.elim0
        rw [h0, norm_zero]; positivity
      · have hτ1 : τ₀ ^ 2 ≤ 1 := by
          have h1 : (1 : ℝ) ≤ ((n : ℝ) + (n : ℝ)) * (2 : ℝ) ^ (n + 2) := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
            have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 2) := one_le_pow₀ (by norm_num)
            nlinarith
          nlinarith
        rw [hT2_eq]
        calc ‖WithLp.toLp 2 (P₀.T.mulVec (P₀.T.mulVec (vMap 0).ofLp))‖
            ≤ τ₀ * ‖WithLp.toLp 2 (P₀.T.mulVec (vMap 0).ofLp)‖ :=
              hnorm_T (WithLp.toLp 2 (P₀.T.mulVec (vMap 0).ofLp))
          _ ≤ τ₀ * (τ₀ * ‖vMap 0‖) := mul_le_mul_of_nonneg_left (hnorm_T (vMap 0)) hτ₀_nn
          _ = τ₀ ^ 2 * ‖vMap 0‖ := by ring
          _ ≤ 1 * (8 * (n : ℝ) * h) := mul_le_mul hτ1 hv0 (norm_nonneg _) zero_le_one
          _ = 8 * (n : ℝ) * h := one_mul _
    have hΦ_diff : ‖Matrix.toEuclideanLin (P₀.T * P₀.T) (vMap (uOf x)) -
        Matrix.toEuclideanLin (P₀.T * P₀.T) (vMap 0)‖ ≤ (1 / 2 : ℝ) * ‖uOf x‖ := by
      have h1 := (lipschitzWith_iff_norm_sub_le.mp hT2_lip) (uOf x) 0
      rw [sub_zero] at h1
      exact h1
    have htri : ‖uOf x‖ ≤ ‖Φ (uOf x)‖ + ‖Matrix.toEuclideanLin (P₀.T * P₀.T) (vMap (uOf x))‖ := by
      have heq : uOf x = Φ (uOf x) - Matrix.toEuclideanLin (P₀.T * P₀.T) (vMap (uOf x)) := by
        dsimp only [Φ]; abel
      exact (congrArg norm heq).le.trans (norm_sub_le _ _)
    have htri2 : ‖Matrix.toEuclideanLin (P₀.T * P₀.T) (vMap (uOf x))‖ ≤
        (1 / 2 : ℝ) * ‖uOf x‖ + 8 * (n : ℝ) * h := by
      have heq : Matrix.toEuclideanLin (P₀.T * P₀.T) (vMap (uOf x)) =
          (Matrix.toEuclideanLin (P₀.T * P₀.T) (vMap (uOf x)) - Matrix.toEuclideanLin (P₀.T * P₀.T) (vMap 0)) +
          Matrix.toEuclideanLin (P₀.T * P₀.T) (vMap 0) := by abel
      have hle := (congrArg norm heq).le.trans (norm_add_le _ _)
      linarith
    dsimp only [R_box]; linarith
  -- Finite closed convex cover of `B_i` by `Q_j` with `NullGraph` `G_j`.
  let B_Rbox : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R_box
  let labOf : EuclideanSpace ℝ (Fin n) → (Fin n → ℤ × Bool) := fun u i ↦
    foldLabel a_ext b_ext h (uExt u) i.val
  have hfin_box : (labOf '' B_Rbox).Finite := by
    let S_i : Fin n → Set (ℤ × Bool) := fun i ↦
      (fun u ↦ foldLabel a_ext b_ext h u i.val) '' {u : ℕ → ℝ | |u i.val| ≤ R_box}
    have hS_fin : ∀ i, (S_i i).Finite := fun i ↦
      finite_foldLabel a_ext b_ext h R_box hh ha1 hb1 ha2 hb2 hab i.val
    have hsub : labOf '' B_Rbox ⊆ {f : Fin n → ℤ × Bool | ∀ i, f i ∈ S_i i} := by
      rintro ℓ ⟨u, hu, rfl⟩ i
      refine ⟨uExt u, ?_, rfl⟩
      simp only [Set.mem_ofPred_eq, uExt, i.isLt, ↓reduceDIte]
      have hnorm : ‖u‖ ≤ R_box := by simpa [B_Rbox, Metric.mem_closedBall, dist_zero_right] using hu
      exact (PiLp.norm_apply_le u i).trans hnorm
    exact (Set.Finite.pi' hS_fin).subset hsub
  let : Fintype (labOf '' B_Rbox) := hfin_box.fintype
  let k_cov := Fintype.card (labOf '' B_Rbox)
  let eCov := Fintype.equivFin (labOf '' B_Rbox)
  let S_cell : Fin k_cov → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦
    closure {u ∈ B_Rbox | labOf u = (eCov.symm j).val}
  have hS_conv : ∀ j, Convex ℝ (S_cell j) := fun j ↦ by
    refine Convex.closure ?_
    intro u₁ hu₁ u₂ hu₂ t₁ t₂ ht₁ ht₂ hsum
    refine ⟨convex_closedBall 0 R_box hu₁.1 hu₂.1 ht₁ ht₂ hsum, ?_⟩
    have ht1_eq : t₁ = 1 - t₂ := by linarith
    subst ht1_eq
    have hlab : ∀ k < n, foldLabel a_ext b_ext h (uExt u₁) k = foldLabel a_ext b_ext h (uExt u₂) k :=
      fun k hk ↦ (congr_fun hu₁.2 ⟨k, hk⟩).trans (congr_fun hu₂.2 ⟨k, hk⟩).symm
    have hint := (fold_interpolate a_ext b_ext (uExt u₁) (uExt u₂) h t₂ hh ht₂ (by linarith) n hlab).2
    funext i
    have hu_w : uExt ((1 - t₂) • u₁ + t₂ • u₂) = fun k ↦ (1 - t₂) * uExt u₁ k + t₂ * uExt u₂ k := by
      funext k; dsimp only [uExt]; split_ifs <;> simp
    change foldLabel a_ext b_ext h (uExt ((1 - t₂) • u₁ + t₂ • u₂)) i.val = (eCov.symm j).val i
    rw [hu_w, (hint i.val i.isLt).1]
    exact congr_fun hu₁.2 i
  have hS_comp : ∀ j, IsCompact (S_cell j) := fun j ↦
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R_box).of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ hu ↦ hu.1) isClosed_closedBall)
  -- For each `j`, pick a witness `u₀ j ∈ {u ∈ B_Rbox | labOf u = (eCov.symm j).val}` and define `G j`.
  have hwit : ∀ j : Fin k_cov, ∃ u₀ ∈ B_Rbox, labOf u₀ = (eCov.symm j).val := fun j ↦ (eCov.symm j).2
  choose u₀ hu₀_mem hu₀_lab using hwit
  let σ_of : Fin k_cov → Fin n → Bool := fun j i ↦ ((eCov.symm j).val i).2
  let G : Fin k_cov → NullGraph n N := fun j ↦
    let G0 := waveNullGraph hcodim a_vec (σ_of j) 0 0
    waveNullGraph hcodim a_vec (σ_of j)
      ((vMap (u₀ j)).ofLp - G0.B.mulVec (u₀ j).ofLp)
      (wMap (u₀ j) - G0.Z.mulVec (u₀ j).ofLp)
  have hqMap_in_G : ∀ j, ∀ u ∈ S_cell j, qMap u ∈ (G j).toAffineSubspace := by
    intro j u hu
    rw [NullGraph.mem_toAffineSubspace_iff]
    let S_raw := {u ∈ B_Rbox | labOf u = (eCov.symm j).val}
    have hraw : ∀ w ∈ S_raw, (vMap w).ofLp = (G j).B.mulVec w.ofLp + (G j).b ∧
        wMap w = (G j).Z.mulVec w.ofLp + (G j).e := fun w hw ↦ by
      have hlab : ∀ i : Fin n, foldLabel a_ext b_ext h (uExt w) i.val = foldLabel a_ext b_ext h (uExt (u₀ j)) i.val :=
        fun i ↦ (congr_fun hw.2 i).trans (congr_fun (hu₀_lab j) i).symm
      have haff := hcell_affine w (u₀ j) hlab
      have hσ_eq : (fun i : Fin n ↦ (foldLabel a_ext b_ext h (uExt w) i.val).2) = σ_of j := by
        funext i; exact congr_arg Prod.snd (congr_fun hw.2 i)
      rw [hσ_eq] at haff
      constructor
      · have h1 := haff.1
        rw [Matrix.mulVec_sub] at h1
        ext i
        have hi := congr_fun h1 i
        simp only [G, waveNullGraph, Pi.sub_apply, Pi.add_apply] at hi ⊢
        linarith
      · have h2 := haff.2
        rw [Matrix.mulVec_sub] at h2
        ext k
        have hk := congr_fun h2 k
        simp only [G, waveNullGraph, Pi.sub_apply, Pi.add_apply] at hk ⊢
        linarith
    obtain ⟨us, hus_mem, hus_lim⟩ := mem_closure_iff_seq_limit.mp hu
    have hcont_rhs1 : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ (G j).B.mulVec w.ofLp + (G j).b) :=
      ((EuclideanSpace.equiv (Fin n) ℝ).continuous.comp
        (Matrix.toEuclideanLin (G j).B).continuous_of_finiteDimensional).add continuous_const
    have hcont_rhs2 : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ (G j).Z.mulVec w.ofLp + (G j).e) :=
      ((EuclideanSpace.equiv (Fin (N - n)) ℝ).continuous.comp
        (Matrix.toEuclideanLin (G j).Z).continuous_of_finiteDimensional).add continuous_const
    have hv_lim := ((EuclideanSpace.equiv (Fin n) ℝ).continuous.comp hvMap_cont).continuousAt.tendsto.comp hus_lim
    have hw_lim := hwMap_cont.continuousAt.tendsto.comp hus_lim
    exact ⟨tendsto_nhds_unique hv_lim ((hcont_rhs1.continuousAt.tendsto.comp hus_lim).congr fun m ↦ (hraw (us m) (hus_mem m)).1.symm),
      tendsto_nhds_unique hw_lim ((hcont_rhs2.continuousAt.tendsto.comp hus_lim).congr fun m ↦ (hraw (us m) (hus_mem m)).2.symm)⟩
  -- Define `Q j := chartQToX x₀ P₀ ρ '' (qMap '' S_cell j)`.
  let Q : Fin k_cov → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦
    (fun u ↦ chartQToX x₀ P₀ ρ (qMap u)) '' S_cell j
  have hQ_closed_conv : ∀ j, IsClosed (Q j) ∧ Convex ℝ (Q j) := fun j ↦ by
    -- On `S_cell j`, `u ↦ chartQToX x₀ P₀ ρ (qMap u)` agrees with an affine map `affX_j`!
    let linX : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      Matrix.toEuclideanLin (ρ • (P₀.T⁻¹ * (1 + P₀.T * P₀.T * (G j).B)))
    let constX : EuclideanSpace ℝ (Fin n) :=
      x₀ + ρ • WithLp.toLp 2 (P₀.T⁻¹.mulVec ((P₀.T * P₀.T).mulVec (G j).b))
    let affX_j : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
      linX.toAffineMap + AffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) constX
    have haffX_eq : ∀ u ∈ S_cell j, affX_j u = chartQToX x₀ P₀ ρ (qMap u) := fun u hu ↦ by
      have hv1 : (vMap u).ofLp = (G j).B.mulVec u.ofLp + (G j).b :=
        ((G j).mem_toAffineSubspace_iff (qMap u)).mp (hqMap_in_G j u hu) |>.1
      ext i
      change (ρ • (P₀.T⁻¹ * (1 + P₀.T * P₀.T * (G j).B))).mulVec u.ofLp i +
          (x₀.ofLp i + ρ * (P₀.T⁻¹.mulVec ((P₀.T * P₀.T).mulVec (G j).b)) i) =
          x₀.ofLp i + ρ * (P₀.T⁻¹.mulVec (u.ofLp + (P₀.T * P₀.T).mulVec (vMap u).ofLp)) i
      rw [hv1]
      simp only [Matrix.mul_add, Matrix.mul_one, Matrix.smul_mulVec, Matrix.add_mulVec,
        Matrix.mulVec_add, Matrix.mulVec_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    have hQ_eq : Q j = affX_j '' S_cell j := by
      ext x; constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, haffX_eq u hu⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, (haffX_eq u hu).symm⟩
    rw [hQ_eq]
    exact ⟨((hS_comp j).image affX_j.continuous_of_finiteDimensional).isClosed,
      (hS_conv j).affine_image affX_j⟩
  have hQ_cov : B_i ⊆ ⋃ j, Q j := fun x hx ↦ by
    have hu_mem : uOf x ∈ B_Rbox := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact huOf_bound x hx
    let j : Fin k_cov := eCov ⟨labOf (uOf x), ⟨uOf x, hu_mem, rfl⟩⟩
    refine Set.mem_iUnion.mpr ⟨j, uOf x, subset_closure ⟨hu_mem, by simp [j, eCov]⟩, hx_eq x⟩
  have hG_B_op : ∀ j v, dotProduct ((G j).B.mulVec v) ((G j).B.mulVec v) ≤ L_v ^ 2 * dotProduct v v := fun j v ↦ by
    have hnorm := matrix_mulVec_norm_le_of_entry_le (G j).B ((2 : ℝ) ^ (n + 2)) (by positivity)
      (hB_ent (σ_of j)) v
    have hnn1 : 0 ≤ ‖WithLp.toLp 2 ((G j).B.mulVec v)‖ := norm_nonneg _
    have hnn2 : 0 ≤ L_v * ‖WithLp.toLp 2 v‖ := mul_nonneg hLv_nn (norm_nonneg _)
    have hsq := sq_le_sq' (by linarith) hnorm
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    simpa [dotProduct, Real.norm_eq_abs, sq] using hsq
  have hG_aff_spec : ∀ j, Isometry (nullGraphAff x₀ y₀ P₀ J_perp ρ (G j)) ∧
      ∀ u : Fin n → ℝ,
        let p : QSpace n N := (u, (G j).B.mulVec u + (G j).b, (G j).Z.mulVec u + (G j).e)
        nullGraphAff x₀ y₀ P₀ J_perp ρ (G j) (chartQToX x₀ P₀ ρ p) = chartQToY y₀ P₀ J_perp ρ p := fun j ↦
    nullGraphAff_isometry_and_graph x₀ y₀ P₀ J_perp hJp hJJp hJpJ ρ (G j) L_v τ₀ hLv_nn hτ₀_nn
      (hG_B_op j) hT_bound hτ₀_small
  have hU₀_eq_aff : ∀ j, ∀ x ∈ Q j ∩ B_i, U₀ x = nullGraphAff x₀ y₀ P₀ J_perp ρ (G j) x := by
    intro j x ⟨⟨u, hu, hxu⟩, _⟩
    have hu_eq : u = uOf x := by
      apply hΦ_bij.1
      have h1 : Φ (uOf x) = WithLp.toLp 2 (ρ⁻¹ • P₀.T.mulVec (x.ofLp - x₀.ofLp)) :=
        Φ_equiv.apply_symm_apply _
      rw [h1, ← hxu]
      ext i
      have hΦ_i : (Φ u).ofLp i = u.ofLp i + ((P₀.T * P₀.T).mulVec (vMap u).ofLp) i := rfl
      rw [hΦ_i]
      change u.ofLp i + ((P₀.T * P₀.T).mulVec (vMap u).ofLp) i =
        ρ⁻¹ * (P₀.T.mulVec ((x₀.ofLp + ρ • P₀.T⁻¹.mulVec (u.ofLp + (P₀.T * P₀.T).mulVec (vMap u).ofLp)) - x₀.ofLp)) i
      rw [add_sub_cancel_left, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hT_det, Matrix.one_mulVec]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul]
    subst hu_eq
    have hmemG := ((G j).mem_toAffineSubspace_iff (qMap (uOf x))).mp (hqMap_in_G j (uOf x) hu)
    have hq_eq : qMap (uOf x) = ((uOf x).ofLp, (G j).B.mulVec (uOf x).ofLp + (G j).b,
        (G j).Z.mulVec (uOf x).ofLp + (G j).e) := Prod.ext rfl (Prod.ext hmemG.1 hmemG.2)
    have hna := (hG_aff_spec j).2 (uOf x).ofLp
    dsimp only at hna
    rw [← hq_eq, hx_eq x] at hna
    exact hna.symm
  have hG_iso : ∀ j, Isometry (nullGraphAff x₀ y₀ P₀ J_perp ρ (G j)) := fun j ↦ (hG_aff_spec j).1
  -- Continuity of `U₀` on `B_i` (via finite closed cover `Q j` on each of which `U₀ = nullGraphAff G j`, an isometry!).
  have hU₀_cont : ContinuousOn U₀ B_i := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_isClosed.mpr fun s hs ↦ ?_
    have hpre : (B_i.restrict U₀) ⁻¹' s = ⋃ j : Fin k_cov,
        ((Subtype.val : B_i → EuclideanSpace ℝ (Fin n)) ⁻¹' Q j) ∩
        ((fun x : B_i ↦ nullGraphAff x₀ y₀ P₀ J_perp ρ (G j) x.val) ⁻¹' s) := by
      ext ⟨x, hx⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hxs
        change U₀ x ∈ s at hxs
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hQ_cov hx)
        refine ⟨j, hj, ?_⟩
        rwa [← hU₀_eq_aff j x ⟨hj, hx⟩]
      · rintro ⟨j, hj, hxs⟩
        change U₀ x ∈ s
        rwa [hU₀_eq_aff j x ⟨hj, hx⟩]
    change IsClosed ((B_i.restrict U₀) ⁻¹' s)
    rw [hpre]
    refine isClosed_iUnion_of_finite fun j ↦ ?_
    refine ((hQ_closed_conv j).1.preimage continuous_subtypeVal).inter ?_
    exact hs.preimage ((hG_iso j).continuous.comp continuous_subtypeVal)
  -- `1`-Lipschitzness of `U₀` on `B_i` via `lipschitzOn_of_finite_closed_cover`!
  have hB_i_conv : Convex ℝ B_i := by
    intro x hx y hy t₁ t₂ ht₁ ht₂ hsum
    have hlin : (t₁ • x + t₂ • y - x₀).ofLp = t₁ • (x - x₀).ofLp + t₂ • (y - x₀).ofLp := by
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc t₁ * x.ofLp i + t₂ * y.ofLp i - x₀.ofLp i
          = t₁ * x.ofLp i + t₂ * y.ofLp i - (t₁ + t₂) * x₀.ofLp i := by rw [hsum, one_mul]
        _ = t₁ * (x.ofLp i - x₀.ofLp i) + t₂ * (y.ofLp i - x₀.ofLp i) := by ring
    change ‖WithLp.toLp 2 (P₀.T.mulVec (t₁ • x + t₂ • y - x₀).ofLp)‖ ≤ 20 * b * ρ
    rw [hlin, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have htri := norm_add_le
      (t₁ • WithLp.toLp 2 (P₀.T.mulVec (x - x₀).ofLp))
      (t₂ • WithLp.toLp 2 (P₀.T.mulVec (y - x₀).ofLp))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht₁, Real.norm_of_nonneg ht₂] at htri
    calc ‖WithLp.toLp 2 (t₁ • P₀.T.mulVec (x - x₀).ofLp + t₂ • P₀.T.mulVec (y - x₀).ofLp)‖
        ≤ t₁ * ‖WithLp.toLp 2 (P₀.T.mulVec (x - x₀).ofLp)‖ + t₂ * ‖WithLp.toLp 2 (P₀.T.mulVec (y - x₀).ofLp)‖ := htri
      _ ≤ t₁ * (20 * b * ρ) + t₂ * (20 * b * ρ) :=
          add_le_add (mul_le_mul_of_nonneg_left hx ht₁) (mul_le_mul_of_nonneg_left hy ht₂)
      _ = 20 * b * ρ := by rw [← add_mul, hsum, one_mul]
  have hU₀_lip : ∀ x ∈ B_i, ∀ y ∈ B_i, ‖U₀ x - U₀ y‖ ≤ ‖x - y‖ :=
    lipschitzOn_of_finite_closed_cover hB_i_conv hU₀_cont (fun j ↦ (hQ_closed_conv j).1) hQ_cov
      (fun j x hx y hy ↦ by
        rw [hU₀_eq_aff j x hx, hU₀_eq_aff j y hy]
        have hiso := (hG_iso j).dist_eq x y
        simpa [dist_eq_norm] using hiso.le)
  -- Entrywise and operator-norm bounds on `G j` by `K_init`.
  have hG_ent : ∀ j, (∀ r c, |(G j).B r c| ≤ K_init) ∧ (∀ r, |(G j).b r| ≤ K_init) ∧
      (∀ r c, |(G j).Z r c| ≤ K_init) ∧ (∀ r, |(G j).e r| ≤ K_init) := fun j ↦ by
    have h2p : (0 : ℝ) < (2 : ℝ) ^ (n + 2) := by positivity
    have hK_ge_2p : (2 : ℝ) ^ (n + 2) ≤ K_init := by
      dsimp only [K_init]
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : (1 : ℝ) ≤ 40 * b + 16 * (n : ℝ) * h + 8 * h + 10 := by
        have : (0 : ℝ) ≤ (n : ℝ) * h := mul_nonneg (Nat.cast_nonneg n) hh.le
        linarith
      have hpow : (2 : ℝ) ^ (n + 3) = 2 * (2 : ℝ) ^ (n + 2) := by rw [pow_succ]; ring
      rw [hpow]; nlinarith
    have hu0_coord : ∀ c : Fin n, |(u₀ j).ofLp c| ≤ R_box := fun c ↦ by
      have hnorm : ‖u₀ j‖ ≤ R_box := by
        simpa [B_Rbox, Metric.mem_closedBall, dist_zero_right] using hu₀_mem j
      exact (PiLp.norm_apply_le (u₀ j) c).trans hnorm
    refine ⟨fun r c ↦ (hB_ent (σ_of j) r c).trans hK_ge_2p, fun r ↦ ?_,
      fun r c ↦ (hZ_ent (σ_of j) r c).trans hK_ge_2p, fun r ↦ ?_⟩
    · dsimp only [G, waveNullGraph, Pi.sub_apply]
      have hv_le : |(vMap (u₀ j)).ofLp r| ≤ R_box / 2 + 8 * h := by
        have hvb := foldV_bounds a_ext b_ext (uExt (u₀ j)) h hh ha1 hb1 ha2 hb2 hab r.val
        have hur : uExt (u₀ j) r.val = (u₀ j).ofLp r := by simp [uExt, r.isLt]
        rw [hur] at hvb
        have h1 : |(vMap (u₀ j)).ofLp r| ≤ |(vMap (u₀ j)).ofLp r - (u₀ j).ofLp r / 2| + |(u₀ j).ofLp r / 2| := by
          calc |(vMap (u₀ j)).ofLp r|
              = |((vMap (u₀ j)).ofLp r - (u₀ j).ofLp r / 2) + (u₀ j).ofLp r / 2| := by ring_nf
            _ ≤ |(vMap (u₀ j)).ofLp r - (u₀ j).ofLp r / 2| + |(u₀ j).ofLp r / 2| := abs_add_le _ _
        have h2 : |(u₀ j).ofLp r / 2| ≤ R_box / 2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [hu0_coord r]
        linarith
      have hBu_le : |((waveNullGraph hcodim a_vec (σ_of j) 0 0).B.mulVec (u₀ j).ofLp) r| ≤
          (n : ℝ) * (2 : ℝ) ^ (n + 2) * R_box := by
        simp only [Matrix.mulVec, dotProduct]
        calc |∑ c : Fin n, (waveNullGraph hcodim a_vec (σ_of j) 0 0).B r c * (u₀ j).ofLp c|
            ≤ ∑ c : Fin n, |(waveNullGraph hcodim a_vec (σ_of j) 0 0).B r c * (u₀ j).ofLp c| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _c : Fin n, ((2 : ℝ) ^ (n + 2) * R_box) := Finset.sum_le_sum fun c _ ↦ by
              rw [abs_mul]; exact mul_le_mul (hB_ent _ r c) (hu0_coord c) (abs_nonneg _) h2p.le
          _ = (n : ℝ) * (2 : ℝ) ^ (n + 2) * R_box := by simp; ring
      have htri : |(vMap (u₀ j)).ofLp r - ((waveNullGraph hcodim a_vec (σ_of j) 0 0).B.mulVec (u₀ j).ofLp) r| ≤
          (R_box / 2 + 8 * h) + (n : ℝ) * (2 : ℝ) ^ (n + 2) * R_box := by
        linarith [abs_sub ((vMap (u₀ j)).ofLp r) (((waveNullGraph hcodim a_vec (σ_of j) 0 0).B.mulVec (u₀ j).ofLp) r)]
      refine htri.trans ?_
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 2) := one_le_pow₀ (by norm_num)
      have hpow : (2 : ℝ) ^ (n + 3) = 2 * (2 : ℝ) ^ (n + 2) := by rw [pow_succ]; ring
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hR_le : R_box + 8 * h ≤ 40 * b + 16 * (n : ℝ) * h + 8 * h + 10 := by
        dsimp only [R_box]; linarith
      have hR_nn : 0 ≤ R_box := by dsimp only [R_box]; positivity
      have hmid : (R_box / 2 + 8 * h) + (n : ℝ) * (2 : ℝ) ^ (n + 2) * R_box ≤
          ((n : ℝ) + 1) * (R_box + 8 * h) * (2 : ℝ) ^ (n + 2) := by
        have h1 : R_box / 2 + 8 * h ≤ (R_box + 8 * h) * (2 : ℝ) ^ (n + 2) := by nlinarith
        have h2 : (n : ℝ) * (2 : ℝ) ^ (n + 2) * R_box ≤ (n : ℝ) * (R_box + 8 * h) * (2 : ℝ) ^ (n + 2) := by
          have : 0 ≤ (n : ℝ) * (2 : ℝ) ^ (n + 2) := by positivity
          nlinarith
        linarith
      refine hmid.trans ?_
      dsimp only [K_init]
      rw [hpow]
      have hfac : 0 ≤ ((n : ℝ) + 1) * (2 : ℝ) ^ (n + 2) := by positivity
      nlinarith
    · dsimp only [G, waveNullGraph, Pi.sub_apply]
      have hw_le : |wMap (u₀ j) r| ≤ 4 * h := by
        dsimp only [wMap]; split_ifs
        · exact foldZ_bounds a_ext b_ext (uExt (u₀ j)) h hh ha1 hb1 ha2 hb2 hab n
        · simp; positivity
      have hZu_le : |((waveNullGraph hcodim a_vec (σ_of j) 0 0).Z.mulVec (u₀ j).ofLp) r| ≤
          (n : ℝ) * (2 : ℝ) ^ (n + 2) * R_box := by
        simp only [Matrix.mulVec, dotProduct]
        calc |∑ c : Fin n, (waveNullGraph hcodim a_vec (σ_of j) 0 0).Z r c * (u₀ j).ofLp c|
            ≤ ∑ c : Fin n, |(waveNullGraph hcodim a_vec (σ_of j) 0 0).Z r c * (u₀ j).ofLp c| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _c : Fin n, ((2 : ℝ) ^ (n + 2) * R_box) := Finset.sum_le_sum fun c _ ↦ by
              rw [abs_mul]; exact mul_le_mul (hZ_ent _ r c) (hu0_coord c) (abs_nonneg _) h2p.le
          _ = (n : ℝ) * (2 : ℝ) ^ (n + 2) * R_box := by simp; ring
      have htri : |wMap (u₀ j) r - ((waveNullGraph hcodim a_vec (σ_of j) 0 0).Z.mulVec (u₀ j).ofLp) r| ≤
          4 * h + (n : ℝ) * (2 : ℝ) ^ (n + 2) * R_box := by
        linarith [abs_sub (wMap (u₀ j) r) (((waveNullGraph hcodim a_vec (σ_of j) 0 0).Z.mulVec (u₀ j).ofLp) r)]
      refine htri.trans ?_
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 2) := one_le_pow₀ (by norm_num)
      have hpow : (2 : ℝ) ^ (n + 3) = 2 * (2 : ℝ) ^ (n + 2) := by rw [pow_succ]; ring
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hR_le : R_box + 8 * h ≤ 40 * b + 16 * (n : ℝ) * h + 8 * h + 10 := by
        dsimp only [R_box]; linarith
      have hR_nn : 0 ≤ R_box := by dsimp only [R_box]; positivity
      have hmid : 4 * h + (n : ℝ) * (2 : ℝ) ^ (n + 2) * R_box ≤
          ((n : ℝ) + 1) * (R_box + 8 * h) * (2 : ℝ) ^ (n + 2) := by
        have h1 : 4 * h ≤ (R_box + 8 * h) * (2 : ℝ) ^ (n + 2) := by nlinarith
        have h2 : (n : ℝ) * (2 : ℝ) ^ (n + 2) * R_box ≤ (n : ℝ) * (R_box + 8 * h) * (2 : ℝ) ^ (n + 2) := by
          have : 0 ≤ (n : ℝ) * (2 : ℝ) ^ (n + 2) := by positivity
          nlinarith
        linarith
      refine hmid.trans ?_
      dsimp only [K_init]
      rw [hpow]
      have hfac : 0 ≤ ((n : ℝ) + 1) * (2 : ℝ) ^ (n + 2) := by positivity
      nlinarith
  have hG_op : ∀ j v, dotProduct ((G j).B.mulVec v) ((G j).B.mulVec v) ≤ K_init ^ 2 * dotProduct v v := by
    intro j v
    have hnorm := matrix_mulVec_norm_le_of_entry_le (G j).B ((2 : ℝ) ^ (n + 2)) (by positivity)
      (hB_ent (σ_of j)) v
    have h1 : ((n : ℝ) + (n : ℝ)) * (2 : ℝ) ^ (n + 2) ≤ K_init := by
      dsimp only [K_init]
      have h2 : (1 : ℝ) ≤ 40 * b + 16 * (n : ℝ) * h + 8 * h + 10 := by
        have : (0 : ℝ) ≤ (n : ℝ) * h := mul_nonneg (Nat.cast_nonneg n) hh.le
        linarith
      have hpow : (2 : ℝ) ^ (n + 3) = 2 * (2 : ℝ) ^ (n + 2) := by rw [pow_succ]; ring
      rw [hpow]; nlinarith [Nat.cast_nonneg (α := ℝ) n, show (0 : ℝ) < (2 : ℝ) ^ (n + 2) by positivity]
    have h2 : ‖WithLp.toLp 2 ((G j).B.mulVec v)‖ ≤ K_init * ‖WithLp.toLp 2 v‖ :=
      hnorm.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    have hK_nn : 0 ≤ K_init := by positivity
    have hnn1 : 0 ≤ ‖WithLp.toLp 2 ((G j).B.mulVec v)‖ := norm_nonneg _
    have hnn2 : 0 ≤ K_init * ‖WithLp.toLp 2 v‖ := mul_nonneg hK_nn (norm_nonneg _)
    have hsq := sq_le_sq' (by linarith) h2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    simpa [dotProduct, Real.norm_eq_abs, sq] using hsq
  have hk_cov_le : k_cov ≤ k_bound := by
    let M_lab : ℕ := ⌈(R_box + 4 * h) / h⌉₊ + 1
    let box1d : Finset (ℤ × Bool) := Finset.Icc (-(M_lab : ℤ)) (M_lab : ℤ) ×ˢ (Finset.univ : Finset Bool)
    let box : Finset (Fin n → ℤ × Bool) := Fintype.piFinset fun _ : Fin n ↦ box1d
    have hsub_box : hfin_box.toFinset ⊆ box := by
      intro ℓ hℓ
      obtain ⟨u, hu, rfl⟩ := hfin_box.mem_toFinset.mp hℓ
      simp only [box, box1d, Fintype.mem_piFinset, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
      intro i
      have hu_i : |uExt u i.val| ≤ R_box := by
        simp only [uExt, i.isLt, ↓reduceDIte]
        have h1 : |u.ofLp i| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i
        have h2 : ‖u‖ ≤ R_box := by simpa [B_Rbox, Metric.mem_closedBall, dist_zero_right] using hu
        exact h1.trans h2
      have hz_i : |foldZ a_ext b_ext h (uExt u) i.val| ≤ 4 * h :=
        foldZ_bounds a_ext b_ext (uExt u) h hh ha1 hb1 ha2 hb2 hab i.val
      have hab_ge : (2 : ℝ) ≤ a_ext i.val + b_ext i.val := by linarith [ha1 i.val, hb1 i.val]
      have hdiv_le : |2 * foldZ a_ext b_ext h (uExt u) i.val / (a_ext i.val + b_ext i.val)| ≤ 4 * h := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by linarith : 0 < a_ext i.val + b_ext i.val),
          div_le_iff₀ (by linarith : 0 < a_ext i.val + b_ext i.val)]
        nlinarith [abs_nonneg (foldZ a_ext b_ext h (uExt u) i.val)]
      let w_val : ℝ := uExt u i.val - 2 * foldZ a_ext b_ext h (uExt u) i.val / (a_ext i.val + b_ext i.val)
      have hw_abs : |w_val| ≤ R_box + 4 * h := (abs_sub _ _).trans (add_le_add hu_i hdiv_le)
      have hab_w := abs_le.mp hw_abs
      have hceil : (R_box + 4 * h) / h ≤ (⌈(R_box + 4 * h) / h⌉₊ : ℝ) := Nat.le_ceil _
      have hM_ge : (R_box + 4 * h) / h + 1 ≤ (M_lab : ℝ) := by dsimp only [M_lab]; push_cast; linarith
      change -(M_lab : ℤ) ≤ ⌊w_val / h⌋ ∧ ⌊w_val / h⌋ ≤ (M_lab : ℤ)
      constructor
      · rw [Int.le_floor, le_div_iff₀ hh]
        have h1 : R_box + 4 * h ≤ (M_lab : ℝ) * h := (div_le_iff₀ hh).mp (by linarith)
        push_cast; linarith
      · rw [Int.floor_le_iff, div_lt_iff₀ hh]
        have h1 : R_box + 4 * h < ((M_lab : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (by linarith)
        push_cast; linarith
    have hcard_le : k_cov ≤ box.card := by
      dsimp only [k_cov]
      have h1 : Fintype.card {x // x ∈ labOf '' B_Rbox} = hfin_box.toFinset.card :=
        (Set.Finite.card_toFinset hfin_box).symm
      rw [h1]; exact Finset.card_le_card hsub_box
    have hbox_card : box.card = k_bound := by
      simp only [box, box1d, Fintype.card_piFinset_const, Finset.card_product, Finset.card_univ,
        Fintype.card_bool, Int.card_Icc]
      have h1 : ((M_lab : ℤ) + 1 - -(M_lab : ℤ)).toNat = 2 * M_lab + 1 := by omega
      rw [h1]
    exact hcard_le.trans (le_of_eq hbox_card)
  -- Assemble the final tuple!
  refine ⟨U₀, hU₀_lip, ⟨k_cov, Q, G, hk_cov_le, hQ_closed_conv, hQ_cov, hU₀_eq_aff,
    fun j ↦ ⟨σ_of j, rfl, rfl⟩, hG_ent, hG_op⟩, fun x _ ↦ ?_⟩
  rw [hphys_eq x]
  dsimp only [qMap]
  have hB0_nn : 0 ≤ (8 * (n : ℝ) + 6) * h := by positivity
  constructor
  · have hsq : ‖WithLp.toLp 2 ((vMap (uOf x)).ofLp - (1 / 2 : ℝ) • (uOf x).ofLp)‖ ^ 2 ≤ ((8 * (n : ℝ) + 6) * h) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin n, ‖((vMap (uOf x)).ofLp - (1 / 2 : ℝ) • (uOf x).ofLp) i‖ ^ 2
          ≤ ∑ _i : Fin n, (8 * h) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hvb := foldV_bounds a_ext b_ext (uExt (uOf x)) h hh ha1 hb1 ha2 hb2 hab i.val
            have hui : uExt (uOf x) i.val = (uOf x).ofLp i := by simp [uExt, i.isLt]
            rw [hui] at hvb
            have heq : ((vMap (uOf x)).ofLp - (1 / 2 : ℝ) • (uOf x).ofLp) i =
                foldV a_ext b_ext h (uExt (uOf x)) i.val - (uOf x).ofLp i / 2 := by
              simp [vMap]; ring
            rw [heq, Real.norm_eq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (foldV a_ext b_ext h (uExt (uOf x)) i.val - (uOf x).ofLp i / 2)]) hvb
        _ = (n : ℝ) * (8 * h) ^ 2 := by simp
        _ ≤ ((8 * (n : ℝ) + 6) * h) ^ 2 := by
            have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            have : (n : ℝ) * (8 * h) ^ 2 = (64 * (n : ℝ)) * h ^ 2 := by ring
            rw [this]
            have : ((8 * (n : ℝ) + 6) * h) ^ 2 = (64 * (n : ℝ) ^ 2 + 96 * (n : ℝ) + 36) * h ^ 2 := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg h)
    nlinarith [norm_nonneg (WithLp.toLp 2 ((vMap (uOf x)).ofLp - (1 / 2 : ℝ) • (uOf x).ofLp))]
  · have hsq : ‖WithLp.toLp 2 (wMap (uOf x))‖ ^ 2 ≤ ((8 * (n : ℝ) + 6) * h) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hk0 : (⟨0, Nat.sub_pos_of_lt hcodim⟩ : Fin (N - n)) ∈ Finset.univ := Finset.mem_univ _
      rw [Finset.sum_eq_single ⟨0, Nat.sub_pos_of_lt hcodim⟩]
      · simp only [wMap, ↓reduceIte, Real.norm_eq_abs]
        have hzb := foldZ_bounds a_ext b_ext (uExt (uOf x)) h hh ha1 hb1 ha2 hb2 hab n
        have h4 : 4 * h ≤ (8 * (n : ℝ) + 6) * h := by
          have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
        exact sq_le_sq' (by linarith [abs_nonneg (foldZ a_ext b_ext h (uExt (uOf x)) n)]) (hzb.trans h4)
      · intro k _ hkne
        have hk0' : k.val ≠ 0 := fun h ↦ hkne (Fin.ext h)
        simp [wMap, hk0']
      · intro h; exact (h hk0).elim
    nlinarith [norm_nonneg (WithLp.toLp 2 (wMap (uOf x)))]

/-- **Step 8.4c (C0)**: If `G : NullGraph n N` and `q_b ∈ G.toAffineSubspace` satisfies
`QForm (q_b - a) = 0`, then BOTH `a` and `q_b` lie in `correctNullPlane a G.toAffineSubspace`. -/
lemma mem_correctNullPlane_of_mem_H {n N : ℕ} (G : NullGraph n N) (a q_b : QSpace n N)
    (hq_mem : q_b ∈ G.toAffineSubspace) (hq_null : QForm (q_b - a) = 0) :
    a ∈ correctNullPlane a G.toAffineSubspace ∧ q_b ∈ correctNullPlane a G.toAffineSubspace := by
  dsimp only [correctNullPlane]
  set H : Set (QSpace n N) := {b ∈ (G.toAffineSubspace : Set (QSpace n N)) | QForm (b - a) = 0}
  have hH_ne : H.Nonempty := ⟨q_b, hq_mem, hq_null⟩
  split_ifs with hcond
  · exact ⟨subset_affineSpan ℝ _ (Set.mem_union_left _ (Set.mem_singleton a)),
      subset_affineSpan ℝ _ (Set.mem_union_right _ ⟨hq_mem, hq_null⟩)⟩
  · have hH_eq : H = (G.toAffineSubspace : Set (QSpace n N)) := by
      by_contra hne; exact hcond ⟨hH_ne, hne⟩
    have hall : ∀ p ∈ G.toAffineSubspace, QForm (p - a) = 0 := fun p hp ↦ by
      have : p ∈ H := hH_eq.symm ▸ hp
      exact this.2
    -- Show `a ∈ G.toAffineSubspace` directly from `hall`!
    let p₀ : QSpace n N := (a.1, G.B.mulVec a.1 + G.b, G.Z.mulVec a.1 + G.e)
    have hp₀_mem : p₀ ∈ G.toAffineSubspace := (G.mem_toAffineSubspace_iff p₀).mpr ⟨rfl, rfl⟩
    have h0 := hall p₀ hp₀_mem
    have hw_zero : p₀.2.2 = a.2.2 := by
      have hQ0 : QForm (p₀ - a) = -dotProduct (p₀.2.2 - a.2.2) (p₀.2.2 - a.2.2) := by
        simp [QForm, p₀, dotProduct]
      rw [hQ0, neg_eq_zero] at h0
      ext k
      have hsq : (p₀.2.2 k - a.2.2 k) * (p₀.2.2 k - a.2.2 k) = 0 := by
        have hle : (p₀.2.2 k - a.2.2 k) * (p₀.2.2 k - a.2.2 k) ≤
            ∑ r : Fin (N - n), (p₀.2.2 r - a.2.2 r) * (p₀.2.2 r - a.2.2 r) :=
          Finset.single_le_sum (f := fun r ↦ (p₀.2.2 r - a.2.2 r) * (p₀.2.2 r - a.2.2 r))
            (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ k)
        have hnn : 0 ≤ (p₀.2.2 k - a.2.2 k) * (p₀.2.2 k - a.2.2 k) := mul_self_nonneg _
        have hsum : ∑ r : Fin (N - n), (p₀.2.2 r - a.2.2 r) * (p₀.2.2 r - a.2.2 r) = 0 := h0
        linarith
      exact sub_eq_zero.mp (mul_self_eq_zero.mp hsq)
    have hv_zero : p₀.2.1 = a.2.1 := by
      ext k
      let u₁ : Fin n → ℝ := a.1 + Pi.single k 1
      let p₁ : QSpace n N := (u₁, G.B.mulVec u₁ + G.b, G.Z.mulVec u₁ + G.e)
      have hp₁_mem : p₁ ∈ G.toAffineSubspace := (G.mem_toAffineSubspace_iff p₁).mpr ⟨rfl, rfl⟩
      have h1 := hall p₁ hp₁_mem
      have hnull1 : QForm (p₁ - p₀) = 0 := by
        have h1u : (p₁ - p₀).1 = Pi.single k 1 := by
          ext r; simp only [Prod.fst_sub, p₁, p₀, u₁, Pi.add_apply, Pi.sub_apply, add_sub_cancel_left]
        have h1v : (p₁ - p₀).2.1 = G.B.mulVec (Pi.single k 1) := by
          ext r; simp only [Prod.snd_sub, Prod.fst_sub, p₁, p₀, u₁, Matrix.mulVec_add,
            Pi.add_apply, Pi.sub_apply]; ring
        have h1w : (p₁ - p₀).2.2 = G.Z.mulVec (Pi.single k 1) := by
          ext r; simp only [Prod.snd_sub, p₁, p₀, u₁, Matrix.mulVec_add,
            Pi.add_apply, Pi.sub_apply]; ring
        simp only [QForm, h1u, h1v, h1w]
        have hsym := congr_arg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ dotProduct (Pi.single k (1 : ℝ)) (M.mulVec (Pi.single k 1))) G.hnull
        simp only [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
          smul_eq_mul] at hsym
        have htr : dotProduct (Pi.single k (1 : ℝ)) (G.Bᵀ.mulVec (Pi.single k 1)) =
            dotProduct (Pi.single k (1 : ℝ)) (G.B.mulVec (Pi.single k 1)) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
        have hz : dotProduct (Pi.single k (1 : ℝ)) ((G.Zᵀ * G.Z).mulVec (Pi.single k 1)) =
            dotProduct (G.Z.mulVec (Pi.single k 1)) (G.Z.mulVec (Pi.single k 1)) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        rw [htr, hz] at hsym
        linarith
      have hdecomp : p₁ - a = (p₁ - p₀) + (p₀ - a) := by abel
      rw [hdecomp, QForm_add, hnull1, h0, zero_add, add_zero] at h1
      have hbi : QBi (p₁ - p₀) (p₀ - a) = 2 * (p₀.2.1 k - a.2.1 k) := by
        have h1u : (p₁ - p₀).1 = Pi.single k 1 := by
          ext r; simp only [Prod.fst_sub, p₁, p₀, u₁, Pi.add_apply, Pi.sub_apply, add_sub_cancel_left]
        have h0u : (p₀ - a).1 = 0 := by ext r; simp [p₀]
        have h0w : (p₀ - a).2.2 = 0 := sub_eq_zero.mpr hw_zero
        simp only [QBi, h1u, h0u, h0w, dotProduct_zero, zero_dotProduct, add_zero, sub_zero]
        simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rfl
      rw [hbi] at h1
      linarith
    have ha_eq : a = p₀ := Prod.ext rfl (Prod.ext hv_zero.symm hw_zero.symm)
    exact ⟨ha_eq ▸ hp₀_mem, hq_mem⟩

section
open scoped Classical

/-- **Step 8.4c (C0b)**: Canonical local one-point correction on a compact convex set `D`,
depending ONLY on the restriction of `U` to `D` (so any two maps agreeing on `D` produce
the exact same corrected map on `D`). -/
noncomputable def canonicalLocalCorrAux {n N : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin n))) (p_x : EuclideanSpace ℝ (Fin n))
    (q_y : EuclideanSpace ℝ (Fin N)) (U_trunc : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N) :=
  if h : IsCompact D ∧ Convex ℝ D ∧ LipschitzOnWith 1 U_trunc D ∧ p_x ∈ D ∧
      (∃ x ∈ D, x ≠ p_x) ∧ (∀ x ∈ D, x ∉ interior D → ‖U_trunc x - q_y‖ ≤ ‖x - p_x‖) then
    (one_point_correction_convex D h.1 h.2.1 U_trunc h.2.2.1 p_x q_y
      h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).choose
  else
    U_trunc

noncomputable def canonicalLocalCorr {n N : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin n))) (p_x : EuclideanSpace ℝ (Fin n))
    (q_y : EuclideanSpace ℝ (Fin N)) (U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N) :=
  canonicalLocalCorrAux D p_x q_y (fun x ↦ if x ∈ D then U x else 0)

lemma canonicalLocalCorr_eq_of_eqOn {n N : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin n))) (p_x : EuclideanSpace ℝ (Fin n))
    (q_y : EuclideanSpace ℝ (Fin N)) (U₁ U₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (heq : Set.EqOn U₁ U₂ D) :
    canonicalLocalCorr D p_x q_y U₁ = canonicalLocalCorr D p_x q_y U₂ := by
  have htrunc : (fun x ↦ if x ∈ D then U₁ x else 0) = (fun x ↦ if x ∈ D then U₂ x else 0) := by
    funext x; by_cases hx : x ∈ D
    · simp only [hx, ↓reduceIte]; exact heq hx
    · simp only [hx, ↓reduceIte]
  exact congrArg (canonicalLocalCorrAux D p_x q_y) htrunc

set_option maxHeartbeats 1200000 in
/-- **Step 8.4c (C1)**: Canonical single-mark correction step on a chart's compact convex ball
`B_i = {x | ‖T (x - x₀)‖ ≤ 20 * b * ρ}`, localized inside a given compact convex neighborhood
`D_loc ⊆ B_i` of `p_x` (shared across overlapping charts!).
Returns `V x = if x ∈ D_loc then canonicalLocalCorr D_loc p_x q_y U x else U x`, preserving
`1`-Lipschitzness, the Euclidean Eq. (9) tube `(8 n + 6) h`, and the finite closed convex
`NullGraph` cover (using `G j` on unmodified pieces and `G_corr j` on cone pieces). -/
lemma one_point_correction_chart_step {n N k : ℕ} (hn_pos : 0 < n) (hcodim : n < N)
    (b h R₀ : ℝ) (_hb : 0 < b) (hh : 0 < h) (hR₀_bound : 80 * (n : ℝ) + 62 ≤ R₀)
    (P₀ : PolarData n N) (J_perp : Matrix (Fin N) (Fin (N - n)) ℝ)
    (hJp : J_perpᵀ * J_perp = 1) (hJJp : P₀.Jᵀ * J_perp = 0) (hJpJ : J_perpᵀ * P₀.J = 0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (y₀ : EuclideanSpace ℝ (Fin N))
    (ρ : ℝ) (hρ : 0 < ρ)
    (τ₀ : ℝ) (hτ₀_nn : 0 ≤ τ₀) (hτ₀_half : τ₀ ≤ 1 / 2)
    (hT_bound : ∀ v : Fin n → ℝ, dotProduct (P₀.T.mulVec v) (P₀.T.mulVec v) ≤ τ₀ ^ 2 * dotProduct v v)
    (U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (Q : Fin k → Set (EuclideanSpace ℝ (Fin n)))
    (G G_corr : Fin k → NullGraph n N)
    (K_B K_out : ℝ) (hKB : 0 ≤ K_B) (hKout : 0 ≤ K_out)
    (hB_op : ∀ j v, dotProduct ((G j).B.mulVec v) ((G j).B.mulVec v) ≤ K_B ^ 2 * dotProduct v v)
    (hB_out_op : ∀ j v, dotProduct ((G_corr j).B.mulVec v) ((G_corr j).B.mulVec v) ≤ K_out ^ 2 * dotProduct v v)
    (hsmall_T : τ₀ ^ 2 * K_B ≤ 1 / 2) (hsmall_T_out : τ₀ ^ 2 * K_out ≤ 1 / 2)
    (B_i : Set (EuclideanSpace ℝ (Fin n)))
    (hB_i_def : B_i = {x | ‖WithLp.toLp 2 (P₀.T.mulVec (x - x₀).ofLp)‖ ≤ 20 * b * ρ})
    (hU_lip : ∀ x ∈ B_i, ∀ y ∈ B_i, ‖U x - U y‖ ≤ ‖x - y‖)
    (hQ_cc : ∀ j, IsClosed (Q j) ∧ Convex ℝ (Q j))
    (hQ_cov : B_i ⊆ ⋃ j, Q j)
    (hU_aff : ∀ j, ∀ x ∈ Q j ∩ B_i, U x = nullGraphAff x₀ y₀ P₀ J_perp ρ (G j) x)
    (hU_tube : ∀ x ∈ B_i,
      let q := chartPhysToQ x₀ y₀ P₀ J_perp ρ (x, U x)
      ‖WithLp.toLp 2 (q.2.1 - (1 / 2 : ℝ) • q.1)‖ ≤ (8 * (n : ℝ) + 6) * h ∧
      ‖WithLp.toLp 2 q.2.2‖ ≤ (8 * (n : ℝ) + 6) * h)
    (a_pt : QSpace n N)
    (ha_tube : ‖WithLp.toLp 2 (a_pt.2.1 - (1 / 2 : ℝ) • a_pt.1)‖ ≤ (8 * (n : ℝ) + 6) * h ∧
      ‖WithLp.toLp 2 a_pt.2.2‖ ≤ (8 * (n : ℝ) + 6) * h)
    (hG_corr_eq : ∀ j, (G_corr j).toAffineSubspace = correctNullPlane a_pt (G j).toAffineSubspace)
    (D_loc : Set (EuclideanSpace ℝ (Fin n)))
    (hD_comp : IsCompact D_loc) (hD_conv : Convex ℝ D_loc)
    (hD_sub : D_loc ⊆ B_i)
    (hp_D : chartQToX x₀ P₀ ρ a_pt ∈ D_loc)
    (hD_nontriv : ∃ x ∈ D_loc, x ≠ chartQToX x₀ P₀ ρ a_pt)
    (hD_far : ∀ x ∈ B_i, x ∉ interior D_loc →
      R₀ * h * ρ ≤ ‖WithLp.toLp 2 (P₀.T.mulVec (x - chartQToX x₀ P₀ ρ a_pt).ofLp)‖) :
    let p_x := chartQToX x₀ P₀ ρ a_pt
    let q_y := chartQToY y₀ P₀ J_perp ρ a_pt
    let V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N) :=
      fun x ↦ if x ∈ D_loc then canonicalLocalCorr D_loc p_x q_y U x else U x
    (∀ x ∈ B_i, ∀ y ∈ B_i, ‖V x - V y‖ ≤ ‖x - y‖) ∧
    V p_x = q_y ∧
    (∀ x ∈ B_i, x ∉ D_loc → V x = U x) ∧
    (∀ x ∈ B_i, ‖U x - q_y‖ ≤ ‖x - p_x‖ → V x = U x) ∧
    (∃ (Q' : Fin k × Bool → Set (EuclideanSpace ℝ (Fin n))),
      (∀ jb, IsClosed (Q' jb) ∧ Convex ℝ (Q' jb)) ∧
      B_i ⊆ ⋃ jb, Q' jb ∧
      (∀ j, ∀ x ∈ Q' (j, false) ∩ B_i, V x = nullGraphAff x₀ y₀ P₀ J_perp ρ (G j) x) ∧
      (∀ j, ∀ x ∈ Q' (j, true) ∩ B_i, V x = nullGraphAff x₀ y₀ P₀ J_perp ρ (G_corr j) x)) ∧
    (∀ x ∈ B_i,
      let q := chartPhysToQ x₀ y₀ P₀ J_perp ρ (x, V x)
      ‖WithLp.toLp 2 (q.2.1 - (1 / 2 : ℝ) • q.1)‖ ≤ (8 * (n : ℝ) + 6) * h ∧
      ‖WithLp.toLp 2 q.2.2‖ ≤ (8 * (n : ℝ) + 6) * h) := by
  classical
  intro p_x q_y V
  let B₀ : ℝ := 8 * (n : ℝ) + 6
  have hB₀_pos : 0 < B₀ := by dsimp only [B₀]; positivity
  have hR₀_pos : 0 < R₀ := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hT_unit : IsUnit P₀.T := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv; by_contra hne
    have hpos := P₀.hT_pos (u - v) (sub_ne_zero.mpr hne)
    rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hT_det : IsUnit P₀.T.det := (Matrix.isUnit_iff_isUnit_det _).mp hT_unit
  have hnorm_T : ∀ w : EuclideanSpace ℝ (Fin n), ‖WithLp.toLp 2 (P₀.T.mulVec w.ofLp)‖ ≤ τ₀ * ‖w‖ := fun w ↦ by
    have hsq := hT_bound w.ofLp
    have h1 : ‖WithLp.toLp 2 (P₀.T.mulVec w.ofLp)‖ ^ 2 = dotProduct (P₀.T.mulVec w.ofLp) (P₀.T.mulVec w.ofLp) := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
    have h2 : ‖w‖ ^ 2 = dotProduct w.ofLp w.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
    have h3 : ‖WithLp.toLp 2 (P₀.T.mulVec w.ofLp)‖ ^ 2 ≤ (τ₀ * ‖w‖) ^ 2 := by
      rw [h1, mul_pow, h2]; exact hsq
    nlinarith [norm_nonneg (WithLp.toLp 2 (P₀.T.mulVec w.ofLp)), mul_nonneg hτ₀_nn (norm_nonneg w)]
  -- `B_i` is compact and convex.
  have hB_i_comp : IsCompact B_i := by
    let linTinv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin P₀.T⁻¹
    have hBi_eq : B_i = (fun w ↦ x₀ + linTinv w) '' Metric.closedBall 0 (20 * b * ρ) := by
      ext x; rw [hB_i_def]; constructor
      · intro hx
        refine ⟨WithLp.toLp 2 (P₀.T.mulVec (x - x₀).ofLp), by simpa [Metric.mem_closedBall] using hx, ?_⟩
        ext i
        change x₀.ofLp i + (P₀.T⁻¹.mulVec (P₀.T.mulVec (x - x₀).ofLp)) i = x.ofLp i
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hT_det, Matrix.one_mulVec]
        simp only [PiLp.sub_apply]; ring
      · rintro ⟨w, hw, rfl⟩
        have h1 : P₀.T.mulVec (x₀ + linTinv w - x₀).ofLp = w.ofLp := by
          rw [add_sub_cancel_left]
          change P₀.T.mulVec (P₀.T⁻¹.mulVec w.ofLp) = w.ofLp
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hT_det, Matrix.one_mulVec]
        change ‖WithLp.toLp 2 (P₀.T.mulVec (x₀ + linTinv w - x₀).ofLp)‖ ≤ 20 * b * ρ
        rw [h1]
        simpa [Metric.mem_closedBall, dist_zero_right] using hw
    rw [hBi_eq]
    exact (isCompact_closedBall 0 (20 * b * ρ)).image (continuous_const.add linTinv.continuous_of_finiteDimensional)
  have hB_i_conv : Convex ℝ B_i := by
    rw [hB_i_def]
    intro x hx y hy t₁ t₂ ht₁ ht₂ hsum
    have hlin : (t₁ • x + t₂ • y - x₀).ofLp = t₁ • (x - x₀).ofLp + t₂ • (y - x₀).ofLp := by
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc t₁ * x.ofLp i + t₂ * y.ofLp i - x₀.ofLp i
          = t₁ * x.ofLp i + t₂ * y.ofLp i - (t₁ + t₂) * x₀.ofLp i := by rw [hsum, one_mul]
        _ = t₁ * (x.ofLp i - x₀.ofLp i) + t₂ * (y.ofLp i - x₀.ofLp i) := by ring
    change ‖WithLp.toLp 2 (P₀.T.mulVec (t₁ • x + t₂ • y - x₀).ofLp)‖ ≤ 20 * b * ρ
    rw [hlin, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have htri := norm_add_le
      (t₁ • WithLp.toLp 2 (P₀.T.mulVec (x - x₀).ofLp))
      (t₂ • WithLp.toLp 2 (P₀.T.mulVec (y - x₀).ofLp))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht₁, Real.norm_of_nonneg ht₂] at htri
    calc ‖WithLp.toLp 2 (t₁ • P₀.T.mulVec (x - x₀).ofLp + t₂ • P₀.T.mulVec (y - x₀).ofLp)‖
        ≤ t₁ * ‖WithLp.toLp 2 (P₀.T.mulVec (x - x₀).ofLp)‖ + t₂ * ‖WithLp.toLp 2 (P₀.T.mulVec (y - x₀).ofLp)‖ := htri
      _ ≤ t₁ * (20 * b * ρ) + t₂ * (20 * b * ρ) :=
          add_le_add (mul_le_mul_of_nonneg_left hx ht₁) (mul_le_mul_of_nonneg_left hy ht₂)
      _ = 20 * b * ρ := by rw [← add_mul, hsum, one_mul]
  -- **Step C1 (Locality radius)**: `‖T(x - p_x)‖ ≥ R₀ h ρ → ‖U x - q_y‖ ≤ ‖x - p_x‖`.
  have hloc_short : ∀ x ∈ B_i, R₀ * h * ρ ≤ ‖WithLp.toLp 2 (P₀.T.mulVec (x - p_x).ofLp)‖ →
      ‖U x - q_y‖ ≤ ‖x - p_x‖ := by
    intro x hx hfar
    let q_x := chartPhysToQ x₀ y₀ P₀ J_perp ρ (x, U x)
    have hxy_x : chartQToX x₀ P₀ ρ q_x = x ∧ chartQToY y₀ P₀ J_perp ρ q_x = U x := by
      have hr := chartQToPhys_right_inv hcodim x₀ y₀ P₀ J_perp hJp hJJp hJpJ ρ hρ.ne' (x, U x)
      exact ⟨congr_arg Prod.fst hr, congr_arg Prod.snd hr⟩
    have hdist_sq : ‖x - p_x‖ ^ 2 - ‖U x - q_y‖ ^ 2 = ρ ^ 2 * QForm (q_x - a_pt) := by
      have h1 := chartQToPhys_dist_sq x₀ y₀ P₀ J_perp hJp hJJp ρ q_x a_pt
      rw [hxy_x.1, hxy_x.2] at h1
      exact h1
    -- Relate `‖T(x - p_x)‖` to `‖q_x.1 - a_pt.1‖`.
    have hTdx : P₀.T.mulVec (x - p_x).ofLp =
        ρ • ((q_x.1 - a_pt.1) + (P₀.T * P₀.T).mulVec (q_x.2.1 - a_pt.2.1)) := by
      rw [← hxy_x.1]
      have hsub : (chartQToX x₀ P₀ ρ q_x - p_x).ofLp =
          ρ • P₀.T⁻¹.mulVec ((q_x.1 - a_pt.1) + (P₀.T * P₀.T).mulVec (q_x.2.1 - a_pt.2.1)) := by
        ext r
        dsimp only [chartQToX, p_x]
        simp only [Matrix.mulVec_add, Matrix.mulVec_sub, PiLp.sub_apply, PiLp.add_apply,
          PiLp.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hT_det, Matrix.one_mulVec]
    let du : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (q_x.1 - a_pt.1)
    let δv : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((q_x.2.1 - (1 / 2 : ℝ) • q_x.1) - (a_pt.2.1 - (1 / 2 : ℝ) • a_pt.1))
    let dw : EuclideanSpace ℝ (Fin (N - n)) := WithLp.toLp 2 (q_x.2.2 - a_pt.2.2)
    have hδv_le : ‖δv‖ ≤ 2 * B₀ * h := by
      have h1 : δv = WithLp.toLp 2 (q_x.2.1 - (1 / 2 : ℝ) • q_x.1) - WithLp.toLp 2 (a_pt.2.1 - (1 / 2 : ℝ) • a_pt.1) := rfl
      rw [h1]
      linarith [norm_sub_le (WithLp.toLp 2 (q_x.2.1 - (1 / 2 : ℝ) • q_x.1)) (WithLp.toLp 2 (a_pt.2.1 - (1 / 2 : ℝ) • a_pt.1)),
        (hU_tube x hx).1, ha_tube.1]
    have hdw_le : ‖dw‖ ≤ 2 * B₀ * h := by
      have h1 : dw = WithLp.toLp 2 q_x.2.2 - WithLp.toLp 2 a_pt.2.2 := rfl
      rw [h1]
      linarith [norm_sub_le (WithLp.toLp 2 q_x.2.2) (WithLp.toLp 2 a_pt.2.2), (hU_tube x hx).2, ha_tube.2]
    have hT2_norm : ∀ w : EuclideanSpace ℝ (Fin n), ‖WithLp.toLp 2 ((P₀.T * P₀.T).mulVec w.ofLp)‖ ≤ (1 / 4 : ℝ) * ‖w‖ := fun w ↦ by
      rw [← Matrix.mulVec_mulVec]
      calc ‖WithLp.toLp 2 (P₀.T.mulVec (P₀.T.mulVec w.ofLp))‖
          ≤ τ₀ * ‖WithLp.toLp 2 (P₀.T.mulVec w.ofLp)‖ := hnorm_T (WithLp.toLp 2 (P₀.T.mulVec w.ofLp))
        _ ≤ τ₀ * (τ₀ * ‖w‖) := mul_le_mul_of_nonneg_left (hnorm_T w) hτ₀_nn
        _ = τ₀ ^ 2 * ‖w‖ := by ring
        _ ≤ (1 / 4 : ℝ) * ‖w‖ := mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg w)
    have hdv_eq : q_x.2.1 - a_pt.2.1 = (1 / 2 : ℝ) • du.ofLp + δv.ofLp := by
      ext r; simp [du, δv]; ring
    have hfar_u : R₀ * h ≤ (9 / 8 : ℝ) * ‖du‖ + (1 / 2 : ℝ) * B₀ * h := by
      have h1 : R₀ * h * ρ ≤ ρ * ‖WithLp.toLp 2 ((q_x.1 - a_pt.1) + (P₀.T * P₀.T).mulVec (q_x.2.1 - a_pt.2.1))‖ := by
        rw [hTdx] at hfar
        have hsmul : ‖WithLp.toLp 2 (ρ • ((q_x.1 - a_pt.1) + (P₀.T * P₀.T).mulVec (q_x.2.1 - a_pt.2.1)))‖ =
            ρ * ‖WithLp.toLp 2 ((q_x.1 - a_pt.1) + (P₀.T * P₀.T).mulVec (q_x.2.1 - a_pt.2.1))‖ := by
          change ‖ρ • WithLp.toLp 2 ((q_x.1 - a_pt.1) + (P₀.T * P₀.T).mulVec (q_x.2.1 - a_pt.2.1))‖ = _
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
        rwa [hsmul] at hfar
      have h2 : R₀ * h ≤ ‖WithLp.toLp 2 ((q_x.1 - a_pt.1) + (P₀.T * P₀.T).mulVec (q_x.2.1 - a_pt.2.1))‖ := by
        nlinarith
      have h3 : ‖WithLp.toLp 2 ((q_x.1 - a_pt.1) + (P₀.T * P₀.T).mulVec (q_x.2.1 - a_pt.2.1))‖ ≤
          ‖du‖ + ‖WithLp.toLp 2 ((P₀.T * P₀.T).mulVec (q_x.2.1 - a_pt.2.1))‖ :=
        norm_add_le du (WithLp.toLp 2 ((P₀.T * P₀.T).mulVec (q_x.2.1 - a_pt.2.1)))
      have h4 : ‖WithLp.toLp 2 ((P₀.T * P₀.T).mulVec (q_x.2.1 - a_pt.2.1))‖ ≤
          (1 / 4 : ℝ) * ‖WithLp.toLp 2 (q_x.2.1 - a_pt.2.1)‖ :=
        hT2_norm (WithLp.toLp 2 (q_x.2.1 - a_pt.2.1))
      have h5 : ‖WithLp.toLp 2 (q_x.2.1 - a_pt.2.1)‖ ≤ (1 / 2 : ℝ) * ‖du‖ + 2 * B₀ * h := by
        have heq : WithLp.toLp 2 (q_x.2.1 - a_pt.2.1) = (1 / 2 : ℝ) • du + δv := by
          ext r; exact congr_fun hdv_eq r
        rw [heq]
        have ht := norm_add_le ((1 / 2 : ℝ) • du) δv
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at ht
        linarith
      linarith
    have hdu_ge : 5 * B₀ * h ≤ ‖du‖ := by
      have : 10 * B₀ + 2 ≤ R₀ := by dsimp only [B₀]; linarith
      nlinarith
    -- Now `QForm (q_x - a_pt) = 2 * ‖du‖² + 4 * ⟨du, δv⟩ - ‖dw‖² ≥ 0`.
    have hQ_nn : 0 ≤ QForm (q_x - a_pt) := by
      have hQ_exp : QForm (q_x - a_pt) = 2 * ‖du‖ ^ 2 + 4 * @inner ℝ _ _ du δv - ‖dw‖ ^ 2 := by
        have hdu2 : ‖du‖ ^ 2 = dotProduct (q_x.1 - a_pt.1) (q_x.1 - a_pt.1) := by
          rw [EuclideanSpace.norm_sq_eq]; simp [du, dotProduct, Real.norm_eq_abs, sq]
        have hdw2 : ‖dw‖ ^ 2 = dotProduct (q_x.2.2 - a_pt.2.2) (q_x.2.2 - a_pt.2.2) := by
          rw [EuclideanSpace.norm_sq_eq]; simp [dw, dotProduct, Real.norm_eq_abs, sq]
        have hinn : @inner ℝ _ _ du δv = dotProduct (q_x.1 - a_pt.1) δv.ofLp := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
        rw [hdu2, hdw2, hinn]
        simp only [QForm, Prod.fst_sub, Prod.snd_sub, hdv_eq, dotProduct_add, dotProduct_smul,
          smul_eq_mul]
        dsimp only [du]; ring
      have hcs : |@inner ℝ _ _ du δv| ≤ ‖du‖ * ‖δv‖ := abs_real_inner_le_norm du δv
      have hcs' : -‖du‖ * ‖δv‖ ≤ @inner ℝ _ _ du δv := by linarith [(abs_le.mp hcs).1]
      have hdw_sq : ‖dw‖ ^ 2 ≤ (2 * B₀ * h) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg dw, mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * B₀) hh.le]) hdw_le
      have h1 : ‖du‖ * ‖δv‖ ≤ ‖du‖ * (2 * B₀ * h) := mul_le_mul_of_nonneg_left hδv_le (norm_nonneg du)
      have hprod : 0 ≤ (‖du‖ - 5 * B₀ * h) * (‖du‖ + B₀ * h) :=
        mul_nonneg (by linarith) (by linarith [norm_nonneg du, mul_pos hB₀_pos hh])
      rw [hQ_exp]
      nlinarith [hprod, h1, hcs', hdw_sq, mul_pos hB₀_pos hh, sq_nonneg ‖du‖]
    have hsq_le : ‖U x - q_y‖ ^ 2 ≤ ‖x - p_x‖ ^ 2 := by nlinarith [sq_nonneg ρ]
    nlinarith [norm_nonneg (U x - q_y), norm_nonneg (x - p_x)]
  -- **Step C2**: Unpack `canonicalLocalCorr D_loc p_x q_y U` and lift `CorrectionGraphOn` to `B_i`!
  have hp_mem : p_x ∈ B_i := hD_sub hp_D
  have hU_lip' : LipschitzOnWith 1 U B_i := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    simpa [dist_eq_norm] using hU_lip x hx y hy
  let U_trunc : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N) := fun x ↦ if x ∈ D_loc then U x else 0
  have hU_trunc_lip : LipschitzOnWith 1 U_trunc D_loc := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    simp only [U_trunc, hx, hy, ↓reduceIte]
    simpa [dist_eq_norm] using hU_lip x (hD_sub hx) y (hD_sub hy)
  have hD_bdy : ∀ x ∈ D_loc, x ∉ interior D_loc → ‖U_trunc x - q_y‖ ≤ ‖x - p_x‖ := fun x hx hni ↦ by
    simp only [U_trunc, hx, ↓reduceIte]
    exact hloc_short x (hD_sub hx) (hD_far x (hD_sub hx) hni)
  have hcond : IsCompact D_loc ∧ Convex ℝ D_loc ∧ LipschitzOnWith 1 U_trunc D_loc ∧ p_x ∈ D_loc ∧
      (∃ x ∈ D_loc, x ≠ p_x) ∧ (∀ x ∈ D_loc, x ∉ interior D_loc → ‖U_trunc x - q_y‖ ≤ ‖x - p_x‖) :=
    ⟨hD_comp, hD_conv, hU_trunc_lip, hp_D, hD_nontriv, hD_bdy⟩
  have hV_loc_spec := (one_point_correction_convex D_loc hcond.1 hcond.2.1 U_trunc hcond.2.2.1 p_x q_y
    hcond.2.2.2.1 hcond.2.2.2.2.1 hcond.2.2.2.2.2).choose_spec
  have hV_on_D : ∀ x ∈ D_loc, V x = (one_point_correction_convex D_loc hcond.1 hcond.2.1 U_trunc
      hcond.2.2.1 p_x q_y hcond.2.2.2.1 hcond.2.2.2.2.1 hcond.2.2.2.2.2).choose x := fun x hx ↦ by
    dsimp only [V, canonicalLocalCorr, canonicalLocalCorrAux]; rw [ite_eq_left hx, dite_eq_left hcond]
  have hVp : V p_x = q_y := (hV_on_D p_x hp_D).trans hV_loc_spec.2.1
  have hV_keep : ∀ x ∈ B_i, ‖U x - q_y‖ ≤ ‖x - p_x‖ → V x = U x := fun x hx hgood ↦ by
    by_cases hxD : x ∈ D_loc
    · rw [hV_on_D x hxD]
      have h1 := hV_loc_spec.2.2.1 x hxD (by simpa [U_trunc, hxD] using hgood)
      simpa [U_trunc, hxD] using h1
    · dsimp only [V]; rw [ite_eq_right hxD]
  have hV_graph : ∀ x ∈ B_i, CorrectionGraphOn B_i U p_x q_y x (V x) := fun x hx ↦ by
    by_cases hxD : x ∈ D_loc
    · rw [hV_on_D x hxD]
      rcases hV_loc_spec.2.2.2 x hxD with ⟨_, hgood, hval⟩ | ⟨b_pt, hbD, t, ht, he, hxb, hvb⟩
      · left; exact ⟨hx, by simpa [U_trunc, hxD] using hgood, by simpa [U_trunc, hxD] using hval⟩
      · right; exact ⟨b_pt, hD_sub hbD, t, ht, by simpa [U_trunc, hbD] using he, hxb,
          by simpa [U_trunc, hbD] using hvb⟩
    · left
      have hni : x ∉ interior D_loc := fun h ↦ hxD (interior_subset h)
      refine ⟨hx, hloc_short x hx (hD_far x hx hni), ?_⟩
      dsimp only [V]; rw [ite_eq_right hxD]
  have hV_lip : ∀ x ∈ B_i, ∀ y ∈ B_i, ‖V x - V y‖ ≤ ‖x - y‖ := fun x hx y hy ↦
    correctionGraphOn_short B_i U hU_lip' p_x q_y (hV_graph x hx) (hV_graph y hy)
  -- **Step C3**: `V` preserves the Euclidean Eq. (9) tube `(8 n + 6) h` by convexity of `chartPhysToQ`!
  have hV_tube : ∀ x ∈ B_i,
      let q := chartPhysToQ x₀ y₀ P₀ J_perp ρ (x, V x)
      ‖WithLp.toLp 2 (q.2.1 - (1 / 2 : ℝ) • q.1)‖ ≤ B₀ * h ∧ ‖WithLp.toLp 2 q.2.2‖ ≤ B₀ * h := by
    intro x hx
    rcases hV_graph x hx with ⟨_, _, hVx⟩ | ⟨b_pt, hb_mem, t, ht, _, hx_eq, hVx_eq⟩
    · rw [hVx]; exact hU_tube x hx
    · -- `chartPhysToQ` is affine, so `chartPhysToQ (x, V x) = (1 - t) • a_pt + t • chartPhysToQ (b_pt, U b_pt)`.
      have haff_q : chartPhysToQ x₀ y₀ P₀ J_perp ρ (x, V x) =
          (1 - t) • a_pt + t • chartPhysToQ x₀ y₀ P₀ J_perp ρ (b_pt, U b_pt) := by
        have hpa : chartPhysToQ x₀ y₀ P₀ J_perp ρ (p_x, q_y) = a_pt :=
          chartQToPhys_left_inv x₀ y₀ P₀ J_perp hJp hJJp hJpJ ρ hρ.ne' a_pt
        rw [← hpa, hVx_eq, hx_eq]
        have hsub1 : ((1 - t) • p_x + t • b_pt - x₀).ofLp =
            (1 - t) • (p_x - x₀).ofLp + t • (b_pt - x₀).ofLp := by
          ext r; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hsub2 : ((1 - t) • q_y + t • U b_pt - y₀).ofLp =
            (1 - t) • (q_y - y₀).ofLp + t • (U b_pt - y₀).ofLp := by
          ext r; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
          (ext r;
           simp only [chartPhysToQ, hsub1, hsub2, Matrix.mulVec_add, Matrix.mulVec_sub,
             Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Prod.fst_add,
             Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
      rw [haff_q]
      have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have ht2 : 0 ≤ t := ht.1
      constructor
      · have heq : WithLp.toLp 2 (((1 - t) • a_pt + t • chartPhysToQ x₀ y₀ P₀ J_perp ρ (b_pt, U b_pt)).2.1 -
            (1 / 2 : ℝ) • ((1 - t) • a_pt + t • chartPhysToQ x₀ y₀ P₀ J_perp ρ (b_pt, U b_pt)).1) =
            (1 - t) • WithLp.toLp 2 (a_pt.2.1 - (1 / 2 : ℝ) • a_pt.1) +
            t • WithLp.toLp 2 ((chartPhysToQ x₀ y₀ P₀ J_perp ρ (b_pt, U b_pt)).2.1 -
              (1 / 2 : ℝ) • (chartPhysToQ x₀ y₀ P₀ J_perp ρ (b_pt, U b_pt)).1) := by
          ext r; simp only [PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
            Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        rw [heq]
        have htri := norm_add_le
          ((1 - t) • WithLp.toLp 2 (a_pt.2.1 - (1 / 2 : ℝ) • a_pt.1))
          (t • WithLp.toLp 2 ((chartPhysToQ x₀ y₀ P₀ J_perp ρ (b_pt, U b_pt)).2.1 -
            (1 / 2 : ℝ) • (chartPhysToQ x₀ y₀ P₀ J_perp ρ (b_pt, U b_pt)).1))
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht2] at htri
        have hba := ha_tube.1
        have hbb := (hU_tube b_pt hb_mem).1
        calc _ ≤ (1 - t) * (B₀ * h) + t * (B₀ * h) :=
              htri.trans (add_le_add (mul_le_mul_of_nonneg_left hba ht1) (mul_le_mul_of_nonneg_left hbb ht2))
          _ = B₀ * h := by ring
      · have heq : WithLp.toLp 2 ((1 - t) • a_pt + t • chartPhysToQ x₀ y₀ P₀ J_perp ρ (b_pt, U b_pt)).2.2 =
            (1 - t) • WithLp.toLp 2 a_pt.2.2 +
            t • WithLp.toLp 2 (chartPhysToQ x₀ y₀ P₀ J_perp ρ (b_pt, U b_pt)).2.2 := by
          ext r; simp only [PiLp.add_apply, PiLp.smul_apply, Prod.snd_add, Prod.smul_snd,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [heq]
        have htri := norm_add_le ((1 - t) • WithLp.toLp 2 a_pt.2.2)
          (t • WithLp.toLp 2 (chartPhysToQ x₀ y₀ P₀ J_perp ρ (b_pt, U b_pt)).2.2)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht2] at htri
        have hba := ha_tube.2
        have hbb := (hU_tube b_pt hb_mem).2
        calc _ ≤ (1 - t) * (B₀ * h) + t * (B₀ * h) :=
              htri.trans (add_le_add (mul_le_mul_of_nonneg_left hba ht1) (mul_le_mul_of_nonneg_left hbb ht2))
          _ = B₀ * h := by ring
  -- **Step C4**: Finite closed convex cover `Q' : Fin k × Bool → Set (𝔼 n)` with `G` and `G_corr`!
  let Q' : Fin k × Bool → Set (EuclideanSpace ℝ (Fin n)) := fun jb ↦
    if jb.2 then CorrectionCone (Q jb.1 ∩ B_i) U p_x q_y
    else {x ∈ Q jb.1 ∩ B_i | ‖U x - q_y‖ ≤ ‖x - p_x‖}
  have hG_iso : ∀ j, Isometry (nullGraphAff x₀ y₀ P₀ J_perp ρ (G j)) := fun j ↦
    (nullGraphAff_isometry_and_graph x₀ y₀ P₀ J_perp hJp hJJp hJpJ ρ (G j) K_B τ₀ hKB hτ₀_nn
      (hB_op j) hT_bound hsmall_T).1
  have hQ'_cc : ∀ jb, IsClosed (Q' jb) ∧ Convex ℝ (Q' jb) := by
    rintro ⟨j, bflag⟩
    have hQB_closed : IsClosed (Q j ∩ B_i) := (hQ_cc j).1.inter hB_i_comp.isClosed
    have hQB_comp : IsCompact (Q j ∩ B_i) := hB_i_comp.of_isClosed_subset hQB_closed Set.inter_subset_right
    have hQB_conv : Convex ℝ (Q j ∩ B_i) := (hQ_cc j).2.inter hB_i_conv
    have hU_iso_j : ∀ x ∈ Q j ∩ B_i, ∀ y ∈ Q j ∩ B_i, ‖U x - U y‖ = ‖x - y‖ := fun x hx y hy ↦ by
      rw [hU_aff j x hx, hU_aff j y hy]
      simpa [dist_eq_norm] using (hG_iso j).dist_eq x y
    have hU_aff_seg : ∀ x ∈ Q j ∩ B_i, ∀ y ∈ Q j ∩ B_i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        U ((1 - t) • x + t • y) = (1 - t) • U x + t • U y := fun x hx y hy t ht ↦ by
      have hxy : (1 - t) • x + t • y ∈ Q j ∩ B_i :=
        hQB_conv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
      rw [hU_aff j _ hxy, hU_aff j x hx, hU_aff j y hy]
      have h1 := (nullGraphAff x₀ y₀ P₀ J_perp ρ (G j)).apply_lineMap x y t
      simpa [AffineMap.lineMap_apply_module] using h1
    cases bflag
    · -- `false`: `{x ∈ Q j ∩ B_i | ‖U x - q_y‖ ≤ ‖x - p_x‖}` is closed and convex.
      dsimp only [Q', Bool.false_eq_true, ↓reduceIte]
      constructor
      · have hcont : ContinuousOn (fun x ↦ ‖U x - q_y‖ - ‖x - p_x‖) (Q j ∩ B_i) :=
          ((hU_lip'.continuousOn.mono Set.inter_subset_right).sub continuousOn_const).norm.sub
            (continuousOn_id.sub continuousOn_const).norm
        have heq : {x ∈ Q j ∩ B_i | ‖U x - q_y‖ ≤ ‖x - p_x‖} =
            {x ∈ Q j ∩ B_i | (fun x ↦ ‖U x - q_y‖ - ‖x - p_x‖) x ≤ 0} := by
          ext x; simp
        rw [heq]
        exact hcont.preimage_isClosed_of_isClosed hQB_closed isClosed_Iic
      · intro x hx y hy t₁ t₂ ht₁ ht₂ hsum
        have ht1_eq : t₁ = 1 - t₂ := by linarith
        subst ht1_eq
        refine ⟨hQB_conv hx.1 hy.1 ht₁ ht₂ hsum, ?_⟩
        rw [hU_aff_seg x hx.1 y hy.1 t₂ ⟨ht₂, by linarith⟩]
        have hdef := affine_contact_defect p_x x y q_y (U x) (U y) t₂ (hU_iso_j x hx.1 y hy.1).symm
        have hx_nn : 0 ≤ ‖x - p_x‖ ^ 2 - ‖U x - q_y‖ ^ 2 := by
          have := sq_le_sq' (by linarith [norm_nonneg (U x - q_y), norm_nonneg (x - p_x)]) hx.2; linarith
        have hy_nn : 0 ≤ ‖y - p_x‖ ^ 2 - ‖U y - q_y‖ ^ 2 := by
          have := sq_le_sq' (by linarith [norm_nonneg (U y - q_y), norm_nonneg (y - p_x)]) hy.2; linarith
        have hnn : 0 ≤ ‖(1 - t₂) • x + t₂ • y - p_x‖ ^ 2 - ‖(1 - t₂) • U x + t₂ • U y - q_y‖ ^ 2 := by
          rw [hdef]; nlinarith
        nlinarith [norm_nonneg ((1 - t₂) • U x + t₂ • U y - q_y), norm_nonneg ((1 - t₂) • x + t₂ • y - p_x)]
    · -- `true`: `CorrectionCone (Q j ∩ B_i) U p_x q_y` is compact (hence closed) and convex.
      dsimp only [Q', ↓reduceIte]
      let Base := {b_pt ∈ Q j ∩ B_i | ‖U b_pt - q_y‖ = ‖b_pt - p_x‖}
      have hBase_closed : IsClosed Base := by
        have hcont : ContinuousOn (fun x ↦ ‖U x - q_y‖ - ‖x - p_x‖) (Q j ∩ B_i) :=
          ((hU_lip'.continuousOn.mono Set.inter_subset_right).sub continuousOn_const).norm.sub
            (continuousOn_id.sub continuousOn_const).norm
        have heq : Base = {x ∈ Q j ∩ B_i | (fun x ↦ ‖U x - q_y‖ - ‖x - p_x‖) x = 0} := by
          ext x; simp [Base, sub_eq_zero]
        rw [heq]
        exact hcont.preimage_isClosed_of_isClosed hQB_closed isClosed_singleton
      have hBase_comp : IsCompact Base := hQB_comp.of_isClosed_subset hBase_closed (fun _ hx ↦ hx.1)
      have hBase_conv : Convex ℝ Base := by
        intro x hx y hy t₁ t₂ ht₁ ht₂ hsum
        have ht1_eq : t₁ = 1 - t₂ := by linarith
        subst ht1_eq
        refine ⟨hQB_conv hx.1 hy.1 ht₁ ht₂ hsum, ?_⟩
        rw [hU_aff_seg x hx.1 y hy.1 t₂ ⟨ht₂, by linarith⟩]
        have hdef := affine_contact_defect p_x x y q_y (U x) (U y) t₂ (hU_iso_j x hx.1 y hy.1).symm
        have hx0 : ‖x - p_x‖ ^ 2 - ‖U x - q_y‖ ^ 2 = 0 := by rw [hx.2, sub_self]
        have hy0 : ‖y - p_x‖ ^ 2 - ‖U y - q_y‖ ^ 2 = 0 := by rw [hy.2, sub_self]
        rw [hx0, hy0] at hdef
        have hsq : ‖(1 - t₂) • U x + t₂ • U y - q_y‖ ^ 2 = ‖(1 - t₂) • x + t₂ • y - p_x‖ ^ 2 := by linarith
        nlinarith [norm_nonneg ((1 - t₂) • U x + t₂ • U y - q_y), norm_nonneg ((1 - t₂) • x + t₂ • y - p_x)]
      have hCone_eq : CorrectionCone (Q j ∩ B_i) U p_x q_y =
          (fun tb : ℝ × EuclideanSpace ℝ (Fin n) ↦ (1 - tb.1) • p_x + tb.1 • tb.2) ''
            (Set.Icc (0 : ℝ) 1 ×ˢ Base) := by
        ext x; constructor
        · rintro ⟨b_pt, hb, t, ht, he, rfl⟩
          exact ⟨(t, b_pt), ⟨ht, ⟨hb, he⟩⟩, rfl⟩
        · rintro ⟨⟨t, b_pt⟩, ⟨ht, ⟨hb, he⟩⟩, rfl⟩
          exact ⟨b_pt, hb, t, ht, he, rfl⟩
      constructor
      · rw [hCone_eq]
        have hcont : Continuous (fun tb : ℝ × EuclideanSpace ℝ (Fin n) ↦ (1 - tb.1) • p_x + tb.1 • tb.2) :=
          ((continuous_const.sub continuous_fst).smul continuous_const).add (continuous_fst.smul continuous_snd)
        exact ((isCompact_Icc.prod hBase_comp).image hcont).isClosed
      · intro x hx y hy s₁ s₂ hs₁ hs₂ hsum
        obtain ⟨b₁, hb₁, t₁, ht₁, he₁, rfl⟩ := hx
        obtain ⟨b₂, hb₂, t₂, ht₂, he₂, rfl⟩ := hy
        let T := s₁ * t₁ + s₂ * t₂
        have hT_mem : T ∈ Set.Icc (0 : ℝ) 1 := ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2]⟩
        by_cases hT0 : T = 0
        · have h1 : s₁ * t₁ = 0 := by nlinarith [ht₁.1, ht₂.1]
          have h2 : s₂ * t₂ = 0 := by nlinarith [ht₁.1, ht₂.1]
          have heq : s₁ • ((1 - t₁) • p_x + t₁ • b₁) + s₂ • ((1 - t₂) • p_x + t₂ • b₂) = p_x := by
            simp only [smul_add, smul_smul, h1, h2, zero_smul, add_zero]
            have : s₁ * (1 - t₁) + s₂ * (1 - t₂) = 1 := by linarith
            rw [← add_smul, this, one_smul]
          exact ⟨b₁, hb₁, 0, ⟨le_rfl, zero_le_one⟩, he₁, by simpa using heq⟩
        · have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1 (Ne.symm hT0)
          let b_mid := (s₁ * t₁ / T) • b₁ + (s₂ * t₂ / T) • b₂
          have hb_mid : b_mid ∈ Base := hBase_conv ⟨hb₁, he₁⟩ ⟨hb₂, he₂⟩
            (div_nonneg (mul_nonneg hs₁ ht₁.1) hT_pos.le) (div_nonneg (mul_nonneg hs₂ ht₂.1) hT_pos.le)
            (by field_simp [hT_pos.ne']; rfl)
          refine ⟨b_mid, hb_mid.1, T, hT_mem, hb_mid.2, ?_⟩
          have hcoeff : 1 - T = s₁ * (1 - t₁) + s₂ * (1 - t₂) := by dsimp only [T]; linarith
          simp only [b_mid, smul_add, smul_smul]
          rw [mul_div_cancel₀ _ hT_pos.ne', mul_div_cancel₀ _ hT_pos.ne', hcoeff, add_smul]
          abel
  -- Cover `B_i ⊆ ⋃ jb, Q' jb` and exact agreement on `Q' (j, false)` and `Q' (j, true)`.
  have hQ'_cov : B_i ⊆ ⋃ jb, Q' jb := fun x hx ↦ by
    rcases hV_graph x hx with ⟨_, hgood, _⟩ | ⟨b_pt, hb, t, ht, he, hxb, _⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hQ_cov hx)
      exact Set.mem_iUnion.mpr ⟨(j, false), show x ∈ Q' (j, false) from ⟨⟨hj, hx⟩, hgood⟩⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hQ_cov hb)
      exact Set.mem_iUnion.mpr ⟨(j, true), show x ∈ Q' (j, true) from ⟨b_pt, ⟨hj, hb⟩, t, ht, he, hxb⟩⟩
  refine ⟨hV_lip, hVp, fun x _ hxD ↦ by dsimp only [V]; rw [ite_eq_right hxD], hV_keep,
    ⟨Q', hQ'_cc, hQ'_cov, fun j x hx ↦ ?_, fun j x hx ↦ ?_⟩, hV_tube⟩
  · -- `false` piece: `V x = U x = nullGraphAff (G j) x`.
    have hx' : x ∈ Q j ∩ B_i ∧ ‖U x - q_y‖ ≤ ‖x - p_x‖ := hx.1
    rw [hV_keep x hx.2 hx'.2, hU_aff j x hx'.1]
  · -- `true` piece: `V x = nullGraphAff (G_corr j) x` via `mem_correctNullPlane_of_mem_H`!
    obtain ⟨b_pt, hb_QB, t, ht, he, rfl⟩ := (show x ∈ CorrectionCone (Q j ∩ B_i) U p_x q_y from hx.1)
    have hV_seg : V ((1 - t) • p_x + t • b_pt) = (1 - t) • q_y + t • U b_pt := by
      have hx_Bi : (1 - t) • p_x + t • b_pt ∈ B_i :=
        hB_i_conv hp_mem hb_QB.2 (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have h := correctionGraphOn_short B_i U hU_lip' p_x q_y (hV_graph _ hx_Bi)
        (Or.inr ⟨b_pt, hb_QB.2, t, ht, he, rfl, rfl⟩)
      rw [sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at h
      exact h
    -- Show `q_b := chartPhysToQ (b_pt, U b_pt) ∈ (G j).toAffineSubspace` and `QForm (q_b - a_pt) = 0`.
    let q_b := chartPhysToQ x₀ y₀ P₀ J_perp ρ (b_pt, U b_pt)
    have hqb_xy : chartQToX x₀ P₀ ρ q_b = b_pt ∧ chartQToY y₀ P₀ J_perp ρ q_b = U b_pt := by
      have hr := chartQToPhys_right_inv hcodim x₀ y₀ P₀ J_perp hJp hJJp hJpJ ρ hρ.ne' (b_pt, U b_pt)
      exact ⟨congr_arg Prod.fst hr, congr_arg Prod.snd hr⟩
    have hqb_null : QForm (q_b - a_pt) = 0 := by
      have h1 := chartQToPhys_dist_sq x₀ y₀ P₀ J_perp hJp hJJp ρ q_b a_pt
      rw [hqb_xy.1, hqb_xy.2, he, sub_self] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero 2 hρ.ne')
    have hqb_G : q_b ∈ (G j).toAffineSubspace := by
      -- Since `U b_pt = nullGraphAff (G j) b_pt` and `u ↦ chartQToX (u, B u + b, Z u + e)` is bijective!
      have hspec := (nullGraphAff_isometry_and_graph x₀ y₀ P₀ J_perp hJp hJJp hJpJ ρ (G j) K_B τ₀ hKB hτ₀_nn
        (hB_op j) hT_bound hsmall_T).2
      -- Find `u : Fin n → ℝ` with `chartQToX (u, G.B u + G.b, G.Z u + G.e) = b_pt` (invert `1 + T B T`!).
      let M := P₀.T * (G j).B * P₀.T
      have hM_bound : ∀ v, dotProduct (M.mulVec v) (M.mulVec v) ≤ (1 / 2 : ℝ) ^ 2 * dotProduct v v := fun v ↦ by
        have h1 : dotProduct (M.mulVec v) (M.mulVec v) ≤ τ₀ ^ 2 * dotProduct (((G j).B * P₀.T).mulVec v) (((G j).B * P₀.T).mulVec v) := by
          simpa [M, Matrix.mul_assoc, Matrix.mulVec_mulVec] using hT_bound (((G j).B * P₀.T).mulVec v)
        have h2 : dotProduct (((G j).B * P₀.T).mulVec v) (((G j).B * P₀.T).mulVec v) ≤ K_B ^ 2 * dotProduct (P₀.T.mulVec v) (P₀.T.mulVec v) := by
          simpa [Matrix.mulVec_mulVec] using hB_op j (P₀.T.mulVec v)
        have h3 := hT_bound v
        calc dotProduct (M.mulVec v) (M.mulVec v)
            ≤ τ₀ ^ 2 * (K_B ^ 2 * (τ₀ ^ 2 * dotProduct v v)) :=
              h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg K_B))) (sq_nonneg τ₀))
          _ = (τ₀ ^ 2 * K_B) ^ 2 * dotProduct v v := by ring
          _ ≤ (1 / 2 : ℝ) ^ 2 * dotProduct v v :=
              mul_le_mul_of_nonneg_right
                (sq_le_sq' (by linarith [mul_nonneg (sq_nonneg τ₀) hKB]) hsmall_T)
                (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      have h1M_unit : IsUnit (1 + M) := by
        rw [← Matrix.mulVec_injective_iff_isUnit]
        intro v₁ v₂ hv
        by_contra hne
        have hdv : (1 + M).mulVec (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
        have hMv : M.mulVec (v₁ - v₂) = -(v₁ - v₂) := by
          rw [Matrix.add_mulVec, Matrix.one_mulVec] at hdv; exact eq_neg_of_add_eq_zero_right hdv
        have hpos : 0 < dotProduct (v₁ - v₂) (v₁ - v₂) := by
          obtain ⟨r, hr⟩ : ∃ r, (v₁ - v₂) r ≠ 0 := by
            by_contra hall; push Not at hall; exact hne (sub_eq_zero.mp (funext hall))
          have hle := Finset.single_le_sum (f := fun c ↦ (v₁ - v₂) c * (v₁ - v₂) c)
            (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ r)
          have hsq : 0 < (v₁ - v₂) r * (v₁ - v₂) r := mul_self_pos.mpr hr
          dsimp only [dotProduct]; linarith
        have hle := hM_bound (v₁ - v₂)
        rw [hMv, dotProduct_neg, neg_dotProduct, neg_neg] at hle
        nlinarith
      let rhs_v : Fin n → ℝ := ρ⁻¹ • P₀.T.mulVec (b_pt - x₀).ofLp - (P₀.T * P₀.T).mulVec (G j).b
      let u_pt : Fin n → ℝ := P₀.T.mulVec ((1 + M)⁻¹.mulVec (P₀.T⁻¹.mulVec rhs_v))
      have hu_x : chartQToX x₀ P₀ ρ (u_pt, (G j).B.mulVec u_pt + (G j).b, (G j).Z.mulVec u_pt + (G j).e) = b_pt := by
        have hfac : (1 + P₀.T * P₀.T * (G j).B) * P₀.T = P₀.T * (1 + M) := by
          dsimp only [M]; rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
        have hu_sum : u_pt + (P₀.T * P₀.T).mulVec ((G j).B.mulVec u_pt + (G j).b) = ρ⁻¹ • P₀.T.mulVec (b_pt - x₀).ofLp := by
          have h1 : u_pt + (P₀.T * P₀.T).mulVec ((G j).B.mulVec u_pt) = rhs_v := by
            have h2 : u_pt + (P₀.T * P₀.T).mulVec ((G j).B.mulVec u_pt) =
                ((1 + P₀.T * P₀.T * (G j).B) * P₀.T).mulVec ((1 + M)⁻¹.mulVec (P₀.T⁻¹.mulVec rhs_v)) := by
              calc u_pt + (P₀.T * P₀.T).mulVec ((G j).B.mulVec u_pt)
                  = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec u_pt + (P₀.T * P₀.T * (G j).B).mulVec u_pt := by
                    rw [Matrix.one_mulVec, Matrix.mulVec_mulVec]
                _ = (1 + P₀.T * P₀.T * (G j).B).mulVec u_pt := (Matrix.add_mulVec _ _ _).symm
                _ = ((1 + P₀.T * P₀.T * (G j).B) * P₀.T).mulVec ((1 + M)⁻¹.mulVec (P₀.T⁻¹.mulVec rhs_v)) := by
                    dsimp only [u_pt]; rw [Matrix.mulVec_mulVec]
            rw [h2, hfac, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
            have hmat : P₀.T * (1 + M) * (1 + M)⁻¹ * P₀.T⁻¹ = 1 := by
              rw [Matrix.mul_assoc P₀.T (1 + M) (1 + M)⁻¹,
                Matrix.mul_nonsing_inv (1 + M) ((Matrix.isUnit_iff_isUnit_det _).mp h1M_unit),
                Matrix.mul_one, Matrix.mul_nonsing_inv P₀.T hT_det]
            rw [hmat, Matrix.one_mulVec]
          rw [Matrix.mulVec_add, ← add_assoc, h1]
          dsimp only [rhs_v]; abel
        ext i
        change x₀.ofLp i + ρ * (P₀.T⁻¹.mulVec (u_pt + (P₀.T * P₀.T).mulVec ((G j).B.mulVec u_pt + (G j).b))) i = b_pt.ofLp i
        rw [hu_sum, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hT_det, Matrix.one_mulVec]
        simp only [Pi.smul_apply, PiLp.sub_apply, smul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]; ring
      have hu_y : chartQToY y₀ P₀ J_perp ρ (u_pt, (G j).B.mulVec u_pt + (G j).b, (G j).Z.mulVec u_pt + (G j).e) = U b_pt := by
        rw [hU_aff j b_pt hb_QB, ← hu_x]
        exact (hspec u_pt).symm
      have hqb_eq : q_b = (u_pt, (G j).B.mulVec u_pt + (G j).b, (G j).Z.mulVec u_pt + (G j).e) := by
        have h1 := chartQToPhys_left_inv x₀ y₀ P₀ J_perp hJp hJJp hJpJ ρ hρ.ne'
          (u_pt, (G j).B.mulVec u_pt + (G j).b, (G j).Z.mulVec u_pt + (G j).e)
        rwa [hu_x, hu_y] at h1
      rw [hqb_eq, NullGraph.mem_toAffineSubspace_iff]
      exact ⟨rfl, rfl⟩
    -- Now apply `mem_correctNullPlane_of_mem_H` to get BOTH `a_pt` and `q_b` in `(G_corr j).toAffineSubspace`!
    obtain ⟨ha_Gcorr, hqb_Gcorr⟩ := mem_correctNullPlane_of_mem_H (G j) a_pt q_b hqb_G hqb_null
    rw [← hG_corr_eq j] at ha_Gcorr hqb_Gcorr
    let q_seg : QSpace n N := (1 - t) • a_pt + t • q_b
    have hq_seg_mem : q_seg ∈ (G_corr j).toAffineSubspace := by
      have := AffineMap.lineMap_mem t ha_Gcorr hqb_Gcorr
      simpa [q_seg, AffineMap.lineMap_apply_module] using this
    have hq_seg_xy : chartQToX x₀ P₀ ρ q_seg = (1 - t) • p_x + t • b_pt ∧
        chartQToY y₀ P₀ J_perp ρ q_seg = (1 - t) • q_y + t • U b_pt := by
      constructor
      · rw [← hqb_xy.1]
        ext i; dsimp only [chartQToX, p_x, q_seg]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          Matrix.mulVec_add, Matrix.mulVec_smul, PiLp.add_apply, PiLp.smul_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      · rw [← hqb_xy.2]
        ext i; dsimp only [chartQToY, q_y, q_seg]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, PiLp.add_apply, PiLp.smul_apply,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hGcorr_spec := (nullGraphAff_isometry_and_graph x₀ y₀ P₀ J_perp hJp hJJp hJpJ ρ (G_corr j)
      K_out τ₀ hKout hτ₀_nn (hB_out_op j) hT_bound hsmall_T_out).2 q_seg.1
    have hq_seg_eq : q_seg = (q_seg.1, (G_corr j).B.mulVec q_seg.1 + (G_corr j).b,
        (G_corr j).Z.mulVec q_seg.1 + (G_corr j).e) := by
      have hmem := ((G_corr j).mem_toAffineSubspace_iff q_seg).mp hq_seg_mem
      exact Prod.ext rfl (Prod.ext hmem.1 hmem.2)
    dsimp only at hGcorr_spec
    rw [← hq_seg_eq, hq_seg_xy.1, hq_seg_xy.2] at hGcorr_spec
    rw [hV_seg, hGcorr_spec]

end

lemma l2_norm_add_le {d : ℕ} (a b : Fin d → ℝ) :
    ‖WithLp.toLp 2 (a + b)‖ ≤ ‖WithLp.toLp 2 a‖ + ‖WithLp.toLp 2 b‖ :=
  norm_add_le (WithLp.toLp 2 a) (WithLp.toLp 2 b)

lemma l2_norm_sub_le {d : ℕ} (a b : Fin d → ℝ) :
    ‖WithLp.toLp 2 (a - b)‖ ≤ ‖WithLp.toLp 2 a‖ + ‖WithLp.toLp 2 b‖ :=
  norm_sub_le (WithLp.toLp 2 a) (WithLp.toLp 2 b)

lemma l2_norm_smul {d : ℕ} (c : ℝ) (a : Fin d → ℝ) :
    ‖WithLp.toLp 2 (c • a)‖ = |c| * ‖WithLp.toLp 2 a‖ := by
  change ‖c • WithLp.toLp 2 a‖ = _; rw [norm_smul, Real.norm_eq_abs]

/-- Operator norm of transpose equals operator norm: if `‖A v‖₂ ≤ C ‖v‖₂`, then `‖Aᵀ w‖₂ ≤ C ‖w‖₂`. -/
lemma matrix_transpose_norm_le {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hA : ∀ v : Fin q → ℝ, ‖WithLp.toLp 2 (A.mulVec v)‖ ≤ C * ‖WithLp.toLp 2 v‖) :
    ∀ w : Fin p → ℝ, ‖WithLp.toLp 2 (Aᵀ.mulVec w)‖ ≤ C * ‖WithLp.toLp 2 w‖ := by
  intro w
  let u : Fin q → ℝ := Aᵀ.mulVec w
  have hu_sq : ‖WithLp.toLp 2 u‖ ^ 2 = @inner ℝ _ _ (WithLp.toLp 2 w) (WithLp.toLp 2 (A.mulVec u)) := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
    have h1 : dotProduct (A.mulVec u) w = dotProduct u (Aᵀ.mulVec w) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    have h2 : ∑ i : Fin q, ‖u i‖ ^ 2 = dotProduct u u := by
      simp [dotProduct, Real.norm_eq_abs, sq]
    rw [h2]; exact h1.symm
  have hcs : @inner ℝ _ _ (WithLp.toLp 2 w) (WithLp.toLp 2 (A.mulVec u)) ≤
      ‖WithLp.toLp 2 w‖ * ‖WithLp.toLp 2 (A.mulVec u)‖ :=
    real_inner_le_norm _ _
  have hAu := hA u
  have hmul : ‖WithLp.toLp 2 u‖ ^ 2 ≤ C * ‖WithLp.toLp 2 w‖ * ‖WithLp.toLp 2 u‖ := by
    nlinarith [norm_nonneg (WithLp.toLp 2 w), norm_nonneg (WithLp.toLp 2 u)]
  by_cases h0 : ‖WithLp.toLp 2 u‖ = 0
  · rw [h0]; exact mul_nonneg hC (norm_nonneg _)
  · have hpos : 0 < ‖WithLp.toLp 2 u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- If `Mᵀ * M = 1`, then `‖M v‖₂ = ‖v‖₂` and `‖Mᵀ w‖₂ ≤ ‖w‖₂`. -/
lemma isometric_matrix_norm_le {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (hM : Mᵀ * M = 1) :
    (∀ v : Fin q → ℝ, ‖WithLp.toLp 2 (M.mulVec v)‖ ≤ ‖WithLp.toLp 2 v‖) ∧
    (∀ w : Fin p → ℝ, ‖WithLp.toLp 2 (Mᵀ.mulVec w)‖ ≤ ‖WithLp.toLp 2 w‖) := by
  have h1 : ∀ v : Fin q → ℝ, ‖WithLp.toLp 2 (M.mulVec v)‖ ≤ ‖WithLp.toLp 2 v‖ := fun v ↦ by
    have hsq : ‖WithLp.toLp 2 (M.mulVec v)‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hd : dotProduct (M.mulVec v) (M.mulVec v) = dotProduct v v := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
      simpa [dotProduct, Real.norm_eq_abs, sq] using hd
    nlinarith [norm_nonneg (WithLp.toLp 2 (M.mulVec v)), norm_nonneg (WithLp.toLp 2 v)]
  exact ⟨h1, fun w ↦ by simpa using matrix_transpose_norm_le M 1 zero_le_one (fun v ↦ by simpa using h1 v) w⟩

/-- **Step 8.4c (C2a)**: Exact physical chart-to-chart transition `trans_phys i j : AffineQGroup n N`
mapping chart `j`'s `QSpace` coordinates to chart `i`'s `QSpace` coordinates via `(𝔼 n × 𝔼 N)`. -/
noncomputable def chartTransPhys {n N : ℕ} (hcodim : n < N)
    (c_i c_j : EuclideanSpace ℝ (Fin n)) (y_i y_j : EuclideanSpace ℝ (Fin N))
    (P_i P_j : PolarData n N)
    (Jp_i Jp_j : Matrix (Fin N) (Fin (N - n)) ℝ)
    (hJpi : Jp_iᵀ * Jp_i = 1) (hJJpi : P_i.Jᵀ * Jp_i = 0) (hJpJi : Jp_iᵀ * P_i.J = 0)
    (hJpj : Jp_jᵀ * Jp_j = 1) (hJJpj : P_j.Jᵀ * Jp_j = 0) (hJpJj : Jp_jᵀ * P_j.J = 0)
    (ρ : ℝ) (hρ : ρ ≠ 0) : AffineQGroup n N :=
  let fwd : QSpace n N → QSpace n N := fun p ↦
    chartPhysToQ c_i y_i P_i Jp_i ρ (chartQToX c_j P_j ρ p, chartQToY y_j P_j Jp_j ρ p)
  let bwd : QSpace n N → QSpace n N := fun q ↦
    chartPhysToQ c_j y_j P_j Jp_j ρ (chartQToX c_i P_i ρ q, chartQToY y_i P_i Jp_i ρ q)
  let L_fwd : QSpace n N → QSpace n N := fun p ↦
    chartPhysToQ 0 0 P_i Jp_i 1 (chartQToX 0 P_j 1 p, chartQToY 0 P_j Jp_j 1 p)
  let L_bwd : QSpace n N → QSpace n N := fun q ↦
    chartPhysToQ 0 0 P_j Jp_j 1 (chartQToX 0 P_i 1 q, chartQToY 0 P_i Jp_i 1 q)
  have hL_add : ∀ p q : QSpace n N, L_fwd (p + q) = L_fwd p + L_fwd q := fun p q ↦ by
    have hx : (chartQToX 0 P_j 1 (p + q) - 0).ofLp =
        (chartQToX 0 P_j 1 p - 0).ofLp + (chartQToX 0 P_j 1 q - 0).ofLp := by
      ext r; simp only [chartQToX, sub_zero, zero_add, one_smul, Prod.fst_add, Prod.snd_add,
        Matrix.mulVec_add, Pi.add_apply]; ring
    have hy : (chartQToY 0 P_j Jp_j 1 (p + q) - 0).ofLp =
        (chartQToY 0 P_j Jp_j 1 p - 0).ofLp + (chartQToY 0 P_j Jp_j 1 q - 0).ofLp := by
      ext r; simp only [chartQToY, sub_zero, zero_add, one_smul, Prod.fst_add, Prod.snd_add,
        Matrix.mulVec_add, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply]; ring
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      (ext r; simp only [L_fwd, chartPhysToQ, hx, hy, Matrix.mulVec_add, Matrix.mulVec_sub,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add, smul_eq_mul]; ring)
  have hL_smul : ∀ (c : ℝ) (p : QSpace n N), L_fwd (c • p) = c • L_fwd p := fun c p ↦ by
    have hx : (chartQToX 0 P_j 1 (c • p) - 0).ofLp = c • (chartQToX 0 P_j 1 p - 0).ofLp := by
      ext r; simp only [chartQToX, sub_zero, zero_add, one_smul, Prod.smul_fst, Prod.smul_snd,
        Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]; ring
    have hy : (chartQToY 0 P_j Jp_j 1 (c • p) - 0).ofLp = c • (chartQToY 0 P_j Jp_j 1 p - 0).ofLp := by
      ext r; simp only [chartQToY, sub_zero, zero_add, one_smul, Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]; ring
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      (ext r; simp only [L_fwd, chartPhysToQ, hx, hy, Matrix.mulVec_add, Matrix.mulVec_sub,
        Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]; ring)
  have hfwd_eq : ∀ p : QSpace n N, fwd p = L_fwd p + fwd 0 := fun p ↦ by
    have hx : (chartQToX c_j P_j ρ p - c_i).ofLp =
        ρ • (chartQToX 0 P_j 1 p - 0).ofLp + (chartQToX c_j P_j ρ 0 - c_i).ofLp := by
      ext r; simp only [chartQToX, Prod.fst_zero, Prod.snd_zero, sub_zero, zero_add, one_smul,
        Matrix.mulVec_zero, add_zero, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring
    have hy : (chartQToY y_j P_j Jp_j ρ p - y_i).ofLp =
        ρ • (chartQToY 0 P_j Jp_j 1 p - 0).ofLp + (chartQToY y_j P_j Jp_j ρ 0 - y_i).ofLp := by
      ext r; simp only [chartQToY, Prod.fst_zero, Prod.snd_zero, sub_zero, zero_add, one_smul,
        Matrix.mulVec_zero, add_zero, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      (ext r; simp only [fwd, L_fwd, chartPhysToQ, hx, hy, Matrix.mulVec_add, Matrix.mulVec_sub,
        Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add,
        smul_eq_mul]; field_simp [hρ] <;> ring)
  { toEquiv :=
      { toFun := fwd
        invFun := bwd
        left_inv := fun p ↦ by
          dsimp only [fwd, bwd]
          rw [chartQToPhys_right_inv hcodim c_i y_i P_i Jp_i hJpi hJJpi hJpJi ρ hρ]
          exact chartQToPhys_left_inv c_j y_j P_j Jp_j hJpj hJJpj hJpJj ρ hρ p
        right_inv := fun q ↦ by
          dsimp only [fwd, bwd]
          rw [chartQToPhys_right_inv hcodim c_j y_j P_j Jp_j hJpj hJJpj hJpJj ρ hρ]
          exact chartQToPhys_left_inv c_i y_i P_i Jp_i hJpi hJJpi hJpJi ρ hρ q
        linear :=
          { toFun := L_fwd
            invFun := L_bwd
            map_add' := hL_add
            map_smul' := hL_smul
            left_inv := fun p ↦ by
              dsimp only [L_fwd, L_bwd]
              rw [chartQToPhys_right_inv hcodim 0 0 P_i Jp_i hJpi hJJpi hJpJi 1 one_ne_zero]
              exact chartQToPhys_left_inv 0 0 P_j Jp_j hJpj hJJpj hJpJj 1 one_ne_zero p
            right_inv := fun q ↦ by
              dsimp only [L_fwd, L_bwd]
              rw [chartQToPhys_right_inv hcodim 0 0 P_j Jp_j hJpj hJJpj hJpJj 1 one_ne_zero]
              exact chartQToPhys_left_inv 0 0 P_i Jp_i hJpi hJJpi hJpJi 1 one_ne_zero q }
        map_vadd' := fun p v ↦ by
          change fwd (v + p) = L_fwd v + fwd p
          rw [hfwd_eq (v + p), hfwd_eq p, hL_add, add_assoc] }
    map_QForm := fun p q ↦ by
      have h1 := chartQToPhys_dist_sq c_i y_i P_i Jp_i hJpi hJJpi ρ (fwd p) (fwd q)
      have hp := chartQToPhys_right_inv hcodim c_i y_i P_i Jp_i hJpi hJJpi hJpJi ρ hρ
        (chartQToX c_j P_j ρ p, chartQToY y_j P_j Jp_j ρ p)
      have hq := chartQToPhys_right_inv hcodim c_i y_i P_i Jp_i hJpi hJJpi hJpJi ρ hρ
        (chartQToX c_j P_j ρ q, chartQToY y_j P_j Jp_j ρ q)
      have hp1 : chartQToX c_i P_i ρ (fwd p) = chartQToX c_j P_j ρ p := congrArg Prod.fst hp
      have hp2 : chartQToY y_i P_i Jp_i ρ (fwd p) = chartQToY y_j P_j Jp_j ρ p := congrArg Prod.snd hp
      have hq1 : chartQToX c_i P_i ρ (fwd q) = chartQToX c_j P_j ρ q := congrArg Prod.fst hq
      have hq2 : chartQToY y_i P_i Jp_i ρ (fwd q) = chartQToY y_j P_j Jp_j ρ q := congrArg Prod.snd hq
      rw [hp1, hp2, hq1, hq2] at h1
      have h2 := chartQToPhys_dist_sq c_j y_j P_j Jp_j hJpj hJJpj ρ p q
      have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
      exact mul_left_cancel₀ hρ2 (h1.symm.trans h2) }

lemma chartTransPhys_apply {n N : ℕ} (hcodim : n < N)
    (c_i c_j : EuclideanSpace ℝ (Fin n)) (y_i y_j : EuclideanSpace ℝ (Fin N))
    (P_i P_j : PolarData n N) (Jp_i Jp_j : Matrix (Fin N) (Fin (N - n)) ℝ)
    (hJpi : Jp_iᵀ * Jp_i = 1) (hJJpi : P_i.Jᵀ * Jp_i = 0) (hJpJi : Jp_iᵀ * P_i.J = 0)
    (hJpj : Jp_jᵀ * Jp_j = 1) (hJJpj : P_j.Jᵀ * Jp_j = 0) (hJpJj : Jp_jᵀ * P_j.J = 0)
    (ρ : ℝ) (hρ : ρ ≠ 0) (p : QSpace n N) :
    chartTransPhys hcodim c_i c_j y_i y_j P_i P_j Jp_i Jp_j hJpi hJJpi hJpJi hJpj hJJpj hJpJj ρ hρ p =
      chartPhysToQ c_i y_i P_i Jp_i ρ (chartQToX c_j P_j ρ p, chartQToY y_j P_j Jp_j ρ p) := rfl

lemma chartTransPhys_toXY {n N : ℕ} (hcodim : n < N)
    (c_i c_j : EuclideanSpace ℝ (Fin n)) (y_i y_j : EuclideanSpace ℝ (Fin N))
    (P_i P_j : PolarData n N) (Jp_i Jp_j : Matrix (Fin N) (Fin (N - n)) ℝ)
    (hJpi : Jp_iᵀ * Jp_i = 1) (hJJpi : P_i.Jᵀ * Jp_i = 0) (hJpJi : Jp_iᵀ * P_i.J = 0)
    (hJpj : Jp_jᵀ * Jp_j = 1) (hJJpj : P_j.Jᵀ * Jp_j = 0) (hJpJj : Jp_jᵀ * P_j.J = 0)
    (ρ : ℝ) (hρ : ρ ≠ 0) (p : QSpace n N) :
    let q := chartTransPhys hcodim c_i c_j y_i y_j P_i P_j Jp_i Jp_j hJpi hJJpi hJpJi hJpj hJJpj hJpJj ρ hρ p
    chartQToX c_i P_i ρ q = chartQToX c_j P_j ρ p ∧
    chartQToY y_i P_i Jp_i ρ q = chartQToY y_j P_j Jp_j ρ p := by
  have h := chartQToPhys_right_inv hcodim c_i y_i P_i Jp_i hJpi hJJpi hJpJi ρ hρ
    (chartQToX c_j P_j ρ p, chartQToY y_j P_j Jp_j ρ p)
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

set_option maxHeartbeats 1200000 in
/-- **Step 8.4c (C2a)**: Uniform compact bound (`Within`) AND tube-distortion bound for
`chartTransPhys i j` whenever `c_j` is within `30 * b * ρ` of `c_i` in frozen metric. -/
lemma chartTransPhys_bounds {n N : ℕ} (hcodim : n < N)
    (b ρ τ₀ δ_osc : ℝ) (hb : 0 < b) (hρ : 0 < ρ)
    (hτ₀_nn : 0 ≤ τ₀) (hτ₀_half : τ₀ ≤ 1 / 2)
    (hδ_nn : 0 ≤ δ_osc) (hδ_le : δ_osc ≤ 1 / 4)
    (c_i c_j : EuclideanSpace ℝ (Fin n)) (y_i y_j : EuclideanSpace ℝ (Fin N))
    (P_i P_j : PolarData n N) (Jp_i Jp_j : Matrix (Fin N) (Fin (N - n)) ℝ)
    (hJpi : Jp_iᵀ * Jp_i = 1) (hJJpi : P_i.Jᵀ * Jp_i = 0) (hJpJi : Jp_iᵀ * P_i.J = 0)
    (hJpj : Jp_jᵀ * Jp_j = 1) (hJJpj : P_j.Jᵀ * Jp_j = 0) (hJpJj : Jp_jᵀ * P_j.J = 0)
    (hTi_bound : ∀ v : Fin n → ℝ, dotProduct (P_i.T.mulVec v) (P_i.T.mulVec v) ≤ τ₀ ^ 2 * dotProduct v v)
    (hTj_bound : ∀ v : Fin n → ℝ, dotProduct (P_j.T.mulVec v) (P_j.T.mulVec v) ≤ τ₀ ^ 2 * dotProduct v v)
    (hdist_ij : ‖WithLp.toLp 2 (P_i.T.mulVec (c_j - c_i).ofLp)‖ ≤ 30 * b * ρ)
    (hT_osc : (∀ v : Fin n → ℝ, ‖WithLp.toLp 2 (((P_j.T - P_i.T) * P_i.T⁻¹).mulVec v)‖ ≤ δ_osc * ‖WithLp.toLp 2 v‖) ∧
              (∀ v : Fin n → ℝ, ‖WithLp.toLp 2 (((P_i.T - P_j.T) * P_j.T⁻¹).mulVec v)‖ ≤ δ_osc * ‖WithLp.toLp 2 v‖))
    (hJ_osc : ∃ M_T : ℝ, 0 ≤ M_T ∧
      (∀ v : Fin n → ℝ, ‖WithLp.toLp 2 (P_j.T⁻¹.mulVec v)‖ ≤ M_T * ‖WithLp.toLp 2 v‖) ∧
      (∀ v : Fin n → ℝ, (M_T ^ 2 + M_T + 1) * ‖WithLp.toLp 2 (((P_j.J - P_i.J)).mulVec v)‖ ≤ δ_osc * ‖WithLp.toLp 2 v‖))
    (hF_taylor :
      ‖(y_j - y_i) - WithLp.toLp 2 ((P_i.J * P_i.S).mulVec (c_j - c_i).ofLp)‖ ≤ δ_osc * ρ ∧
      ‖WithLp.toLp 2 (P_i.T⁻¹.mulVec (P_i.Jᵀ.mulVec
        ((y_j - y_i) - WithLp.toLp 2 ((P_i.J * P_i.S).mulVec (c_j - c_i).ofLp)).ofLp))‖ ≤ δ_osc * ρ) :
    let g := chartTransPhys hcodim c_i c_j y_i y_j P_i P_j Jp_i Jp_j hJpi hJJpi hJpJi hJpj hJJpj hJpJj ρ hρ.ne'
    g.Within ((50 * b + 5) * (Real.sqrt (N : ℝ) + 1)) ∧
    (∀ p : QSpace n N,
      ‖WithLp.toLp 2 ((g p).2.1 - (1 / 2 : ℝ) • (g p).1)‖ ≤
        ‖WithLp.toLp 2 (p.2.1 - (1 / 2 : ℝ) • p.1)‖ +
        4 * δ_osc * (1 + ‖WithLp.toLp 2 p.1‖ + ‖WithLp.toLp 2 p.2.1‖ + ‖WithLp.toLp 2 p.2.2‖) ∧
      ‖WithLp.toLp 2 (g p).2.2‖ ≤
        ‖WithLp.toLp 2 p.2.2‖ + 2 * δ_osc * (1 + ‖WithLp.toLp 2 p.1‖ + ‖WithLp.toLp 2 p.2.1‖)) := by
  intro g
  obtain ⟨M_T, hMT_nn, hTj_inv_le, hJ_diff_le⟩ := hJ_osc
  have hTi_unit : IsUnit P_i.T := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv; by_contra hne
    have hpos := P_i.hT_pos (u - v) (sub_ne_zero.mpr hne)
    rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
  have hTj_unit : IsUnit P_j.T := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv; by_contra hne
    have hpos := P_j.hT_pos (u - v) (sub_ne_zero.mpr hne)
    rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
  have hTi_det := (Matrix.isUnit_iff_isUnit_det _).mp hTi_unit
  have hTj_det := (Matrix.isUnit_iff_isUnit_det _).mp hTj_unit
  have hTi_mul_inv : P_i.T * P_i.T⁻¹ = 1 := Matrix.mul_nonsing_inv _ hTi_det
  have hTi_inv_mul : P_i.T⁻¹ * P_i.T = 1 := Matrix.nonsing_inv_mul _ hTi_det
  have hTj_mul_inv : P_j.T * P_j.T⁻¹ = 1 := Matrix.mul_nonsing_inv _ hTj_det
  have hTj_inv_mul : P_j.T⁻¹ * P_j.T = 1 := Matrix.nonsing_inv_mul _ hTj_det
  have hTi_norm : ∀ v : Fin n → ℝ, ‖WithLp.toLp 2 (P_i.T.mulVec v)‖ ≤ τ₀ * ‖WithLp.toLp 2 v‖ := fun v ↦ by
    have hsq : ‖WithLp.toLp 2 (P_i.T.mulVec v)‖ ^ 2 ≤ (τ₀ * ‖WithLp.toLp 2 v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simpa [dotProduct, Real.norm_eq_abs, sq] using hTi_bound v
    nlinarith [norm_nonneg (WithLp.toLp 2 (P_i.T.mulVec v)), mul_nonneg hτ₀_nn (norm_nonneg (WithLp.toLp 2 v))]
  have hTj_norm : ∀ v : Fin n → ℝ, ‖WithLp.toLp 2 (P_j.T.mulVec v)‖ ≤ τ₀ * ‖WithLp.toLp 2 v‖ := fun v ↦ by
    have hsq : ‖WithLp.toLp 2 (P_j.T.mulVec v)‖ ^ 2 ≤ (τ₀ * ‖WithLp.toLp 2 v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simpa [dotProduct, Real.norm_eq_abs, sq] using hTj_bound v
    nlinarith [norm_nonneg (WithLp.toLp 2 (P_j.T.mulVec v)), mul_nonneg hτ₀_nn (norm_nonneg (WithLp.toLp 2 v))]
  have hJi_norm := isometric_matrix_norm_le P_i.J P_i.hJ
  have hJpi_norm := isometric_matrix_norm_le Jp_i hJpi
  have hJpj_norm := isometric_matrix_norm_le Jp_j hJpj
  -- Key matrix-norm bounds:
  have hTiTjinv_sub : ∀ v : Fin n → ℝ,
      ‖WithLp.toLp 2 ((P_i.T * P_j.T⁻¹).mulVec v - v)‖ ≤ δ_osc * ‖WithLp.toLp 2 v‖ := fun v ↦ by
    have heq : (P_i.T * P_j.T⁻¹).mulVec v - v = ((P_i.T - P_j.T) * P_j.T⁻¹).mulVec v := by
      rw [Matrix.sub_mul, Matrix.sub_mulVec, hTj_mul_inv, Matrix.one_mulVec]
    rw [heq]; exact hT_osc.2 v
  have hTiinvTj_sub : ∀ v : Fin n → ℝ,
      ‖WithLp.toLp 2 ((P_i.T⁻¹ * P_j.T).mulVec v - v)‖ ≤ δ_osc * ‖WithLp.toLp 2 v‖ := fun v ↦ by
    have htr : ((P_j.T - P_i.T) * P_i.T⁻¹)ᵀ = P_i.T⁻¹ * P_j.T - 1 := by
      rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_nonsing_inv,
        P_i.hT_symm, P_j.hT_symm, Matrix.mul_sub, hTi_inv_mul]
    have heq : (P_i.T⁻¹ * P_j.T).mulVec v - v = (((P_j.T - P_i.T) * P_i.T⁻¹)ᵀ).mulVec v := by
      rw [htr, Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [heq]
    exact matrix_transpose_norm_le ((P_j.T - P_i.T) * P_i.T⁻¹) δ_osc hδ_nn hT_osc.1 v
  have hTiinv_le : ∀ v : Fin n → ℝ, ‖WithLp.toLp 2 (P_i.T⁻¹.mulVec v)‖ ≤ (1 + δ_osc) * M_T * ‖WithLp.toLp 2 v‖ := fun v ↦ by
    have h1 : P_i.T⁻¹.mulVec v = (P_i.T⁻¹ * P_j.T).mulVec (P_j.T⁻¹.mulVec v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hTj_mul_inv, Matrix.mul_one]
    rw [h1]
    have htri := norm_add_le
      (WithLp.toLp 2 ((P_i.T⁻¹ * P_j.T).mulVec (P_j.T⁻¹.mulVec v) - P_j.T⁻¹.mulVec v))
      (WithLp.toLp 2 (P_j.T⁻¹.mulVec v))
    have hadd : WithLp.toLp 2 ((P_i.T⁻¹ * P_j.T).mulVec (P_j.T⁻¹.mulVec v) - P_j.T⁻¹.mulVec v) +
        WithLp.toLp 2 (P_j.T⁻¹.mulVec v) = WithLp.toLp 2 ((P_i.T⁻¹ * P_j.T).mulVec (P_j.T⁻¹.mulVec v)) := by
      ext r; simp
    rw [hadd] at htri
    have h2 := hTiinvTj_sub (P_j.T⁻¹.mulVec v)
    have h3 := hTj_inv_le v
    nlinarith [norm_nonneg (WithLp.toLp 2 (P_j.T⁻¹.mulVec v))]
  have hMT_pos_den : (0 : ℝ) < M_T ^ 2 + M_T + 1 := by positivity
  have hJdiff_le_div : ∀ v : Fin n → ℝ,
      ‖WithLp.toLp 2 ((P_j.J - P_i.J).mulVec v)‖ ≤ (δ_osc / (M_T ^ 2 + M_T + 1)) * ‖WithLp.toLp 2 v‖ := fun v ↦ by
    rw [div_mul_eq_mul_div, le_div_iff₀ hMT_pos_den, mul_comm]; exact hJ_diff_le v
  have hJdiffT_le_div : ∀ w : Fin N → ℝ,
      ‖WithLp.toLp 2 ((P_j.J - P_i.J)ᵀ.mulVec w)‖ ≤ (δ_osc / (M_T ^ 2 + M_T + 1)) * ‖WithLp.toLp 2 w‖ :=
    matrix_transpose_norm_le (P_j.J - P_i.J) (δ_osc / (M_T ^ 2 + M_T + 1)) (by positivity) hJdiff_le_div
  have hM2_div : M_T ^ 2 / (M_T ^ 2 + M_T + 1) ≤ 1 := by rw [div_le_one hMT_pos_den]; linarith
  have hM1_div : M_T / (M_T ^ 2 + M_T + 1) ≤ 1 := by rw [div_le_one hMT_pos_den]; nlinarith
  have h1_div : 1 / (M_T ^ 2 + M_T + 1) ≤ 1 := by rw [div_le_one hMT_pos_den]; nlinarith
  -- Bound the translation `t₀ = g 0` using `PolarData.hT_sq`: `1 - S_i = (1/2) T_i² (1 + S_i)`.
  have h1S_unit : IsUnit (1 + P_i.S) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv; by_contra hne
    have h0 : (1 + P_i.S).mulVec (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have hSv : P_i.S.mulVec (u - v) = -(u - v) := by
      have : (u - v) + P_i.S.mulVec (u - v) = 0 := by simpa [Matrix.add_mulVec, Matrix.one_mulVec] using h0
      exact eq_neg_of_add_eq_zero_right this
    have hpos := P_i.hS_pos (u - v) (sub_ne_zero.mpr hne)
    rw [hSv, dotProduct_neg] at hpos
    have hnn : 0 ≤ dotProduct (u - v) (u - v) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    linarith
  have h1S_inv_mul : (1 + P_i.S)⁻¹ * (1 + P_i.S) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h1S_unit)
  have h1_sub_S : 1 - P_i.S = (1 / 2 : ℝ) • (P_i.T * P_i.T * (1 + P_i.S)) := by
    have h1 := congrArg (· * (1 + P_i.S)) P_i.hT_sq
    simp only [Matrix.smul_mul, Matrix.mul_assoc, h1S_inv_mul, Matrix.mul_one] at h1
    have h2 := congrArg ((1 / 2 : ℝ) • ·) h1.symm
    simpa [smul_smul, Matrix.mul_assoc] using h2
  have h1S_norm : ∀ v : Fin n → ℝ, ‖WithLp.toLp 2 ((1 + P_i.S).mulVec v)‖ ≤ 2 * ‖WithLp.toLp 2 v‖ := fun v ↦ by
    have hSv : ‖WithLp.toLp 2 (P_i.S.mulVec v)‖ ≤ ‖WithLp.toLp 2 v‖ := by
      by_cases hv : v = 0
      · subst hv; simp
      · have hsq : ‖WithLp.toLp 2 (P_i.S.mulVec v)‖ ^ 2 < ‖WithLp.toLp 2 v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simpa [dotProduct, Real.norm_eq_abs, sq] using P_i.hS_short v hv
        nlinarith [norm_nonneg (WithLp.toLp 2 (P_i.S.mulVec v)), norm_nonneg (WithLp.toLp 2 v)]
    rw [Matrix.add_mulVec, Matrix.one_mulVec]
    exact (l2_norm_add_le v (P_i.S.mulVec v)).trans (by linarith)
  have hT1S_comm : P_i.T * (1 + P_i.S) = (1 + P_i.S) * P_i.T := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, P_i.hST_comm]
  let rem : EuclideanSpace ℝ (Fin N) := (y_j - y_i) - WithLp.toLp 2 ((P_i.J * P_i.S).mulVec (c_j - c_i).ofLp)
  have hrem_norm : ‖rem‖ ≤ δ_osc * ρ := hF_taylor.1
  have hTi_Jrem : ‖WithLp.toLp 2 (P_i.T⁻¹.mulVec (P_i.Jᵀ.mulVec rem.ofLp))‖ ≤ δ_osc * ρ := hF_taylor.2
  have hdy0 : (y_j - y_i).ofLp = (P_i.J * P_i.S).mulVec (c_j - c_i).ofLp + rem.ofLp := by
    ext r; simp [rem]
  have hJdy0 : P_i.Jᵀ.mulVec (y_j - y_i).ofLp = P_i.S.mulVec (c_j - c_i).ofLp + P_i.Jᵀ.mulVec rem.ofLp := by
    rw [hdy0, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, P_i.hJ, Matrix.one_mul]
  have hJpdy0 : Jp_iᵀ.mulVec (y_j - y_i).ofLp = Jp_iᵀ.mulVec rem.ofLp := by
    rw [hdy0, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hJpJi, Matrix.zero_mul,
      Matrix.zero_mulVec, zero_add]
  let w0 : Fin n → ℝ := (1 + P_i.S).mulVec (P_i.T.mulVec (c_j - c_i).ofLp)
  have hw0_norm : ‖WithLp.toLp 2 w0‖ ≤ 60 * b * ρ :=
    (h1S_norm _).trans (by nlinarith [hdist_ij])
  have ht0_eq : g 0 =
      (ρ⁻¹ • ((1 / 2 : ℝ) • w0 + (1 / 2 : ℝ) • P_i.T.mulVec (P_i.Jᵀ.mulVec rem.ofLp)),
       ρ⁻¹ • ((1 / 4 : ℝ) • w0 - (1 / 2 : ℝ) • P_i.T⁻¹.mulVec (P_i.Jᵀ.mulVec rem.ofLp)),
       ρ⁻¹ • Jp_iᵀ.mulVec rem.ofLp) := by
    have hx0 : (chartQToX c_j P_j ρ 0 - c_i).ofLp = (c_j - c_i).ofLp := by
      ext r; simp [chartQToX, Prod.fst_zero, Prod.snd_zero]
    have hy0 : (chartQToY y_j P_j Jp_j ρ 0 - y_i).ofLp = (y_j - y_i).ofLp := by
      ext r; simp [chartQToY, Prod.fst_zero, Prod.snd_zero]
    have hT_1pS : P_i.T.mulVec ((c_j - c_i).ofLp + P_i.S.mulVec (c_j - c_i).ofLp) = w0 := by
      have h1 : (c_j - c_i).ofLp + P_i.S.mulVec (c_j - c_i).ofLp = (1 + P_i.S).mulVec (c_j - c_i).ofLp := by
        rw [Matrix.add_mulVec, Matrix.one_mulVec]
      rw [h1, Matrix.mulVec_mulVec, hT1S_comm, ← Matrix.mulVec_mulVec]
    have hTinv_1mS : P_i.T⁻¹.mulVec ((c_j - c_i).ofLp - P_i.S.mulVec (c_j - c_i).ofLp) = (1 / 2 : ℝ) • w0 := by
      have h1 : (c_j - c_i).ofLp - P_i.S.mulVec (c_j - c_i).ofLp = (1 - P_i.S).mulVec (c_j - c_i).ofLp := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      rw [h1, h1_sub_S, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, hTi_inv_mul, Matrix.one_mul, hT1S_comm,
        ← Matrix.mulVec_mulVec]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext r
      have h1 : P_i.T.mulVec ((c_j - c_i).ofLp + (P_i.S.mulVec (c_j - c_i).ofLp + P_i.Jᵀ.mulVec rem.ofLp)) =
          w0 + P_i.T.mulVec (P_i.Jᵀ.mulVec rem.ofLp) := by
        rw [← add_assoc, Matrix.mulVec_add, hT_1pS]
      simp only [g, chartTransPhys_apply, chartPhysToQ, hx0, hy0, hJdy0, h1,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hρ.ne']
    · ext r
      have h1 : P_i.T⁻¹.mulVec ((c_j - c_i).ofLp - (P_i.S.mulVec (c_j - c_i).ofLp + P_i.Jᵀ.mulVec rem.ofLp)) =
          (1 / 2 : ℝ) • w0 - P_i.T⁻¹.mulVec (P_i.Jᵀ.mulVec rem.ofLp) := by
        rw [sub_add_eq_sub_sub, Matrix.mulVec_sub, hTinv_1mS]
      simp only [g, chartTransPhys_apply, chartPhysToQ, hx0, hy0, hJdy0, h1,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hρ.ne']; ring
    · ext r
      simp only [g, chartTransPhys_apply, chartPhysToQ, hy0, hJpdy0, Pi.smul_apply, smul_eq_mul]
      field_simp [hρ.ne']
  have hTJrem_norm : ‖WithLp.toLp 2 (P_i.T.mulVec (P_i.Jᵀ.mulVec rem.ofLp))‖ ≤ τ₀ * (δ_osc * ρ) := by
    calc ‖WithLp.toLp 2 (P_i.T.mulVec (P_i.Jᵀ.mulVec rem.ofLp))‖
        ≤ τ₀ * ‖WithLp.toLp 2 (P_i.Jᵀ.mulVec rem.ofLp)‖ := hTi_norm _
      _ ≤ τ₀ * ‖rem‖ := mul_le_mul_of_nonneg_left (hJi_norm.2 rem.ofLp) hτ₀_nn
      _ ≤ τ₀ * (δ_osc * ρ) := mul_le_mul_of_nonneg_left hrem_norm hτ₀_nn
  have hTJrem_le : ‖WithLp.toLp 2 (P_i.T.mulVec (P_i.Jᵀ.mulVec rem.ofLp))‖ ≤ (1 / 2 : ℝ) * (δ_osc * ρ) :=
    hTJrem_norm.trans (mul_le_mul_of_nonneg_right hτ₀_half (mul_nonneg hδ_nn hρ.le))
  have ht0_u_norm : ‖WithLp.toLp 2 (g 0).1‖ ≤ 30 * b + δ_osc := by
    rw [ht0_eq, l2_norm_smul, abs_of_pos (inv_pos.mpr hρ), inv_mul_le_iff₀ hρ]
    have h1 := l2_norm_add_le ((1 / 2 : ℝ) • w0) ((1 / 2 : ℝ) • P_i.T.mulVec (P_i.Jᵀ.mulVec rem.ofLp))
    rw [l2_norm_smul, l2_norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
    linarith [hw0_norm, hTJrem_le, mul_nonneg hδ_nn hρ.le]
  have ht0_v_norm : ‖WithLp.toLp 2 (g 0).2.1‖ ≤ 15 * b + δ_osc := by
    rw [ht0_eq, l2_norm_smul, abs_of_pos (inv_pos.mpr hρ), inv_mul_le_iff₀ hρ]
    have h1 := l2_norm_sub_le ((1 / 4 : ℝ) • w0) ((1 / 2 : ℝ) • P_i.T⁻¹.mulVec (P_i.Jᵀ.mulVec rem.ofLp))
    rw [l2_norm_smul, l2_norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
    linarith [hw0_norm, hTi_Jrem, mul_nonneg hδ_nn hρ.le]
  have ht0_tube : ‖WithLp.toLp 2 ((g 0).2.1 - (1 / 2 : ℝ) • (g 0).1)‖ ≤ δ_osc := by
    have hdiff : (g 0).2.1 - (1 / 2 : ℝ) • (g 0).1 =
        ρ⁻¹ • (-(1 / 4 : ℝ) • P_i.T.mulVec (P_i.Jᵀ.mulVec rem.ofLp) -
          (1 / 2 : ℝ) • P_i.T⁻¹.mulVec (P_i.Jᵀ.mulVec rem.ofLp)) := by
      rw [ht0_eq]; ext r; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hdiff, l2_norm_smul, abs_of_pos (inv_pos.mpr hρ), inv_mul_le_iff₀ hρ]
    have h1 := l2_norm_sub_le (-(1 / 4 : ℝ) • P_i.T.mulVec (P_i.Jᵀ.mulVec rem.ofLp))
      ((1 / 2 : ℝ) • P_i.T⁻¹.mulVec (P_i.Jᵀ.mulVec rem.ofLp))
    rw [l2_norm_smul, l2_norm_smul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
    linarith [hTJrem_le, hTi_Jrem, mul_nonneg hδ_nn hρ.le]
  have ht0_w_norm : ‖WithLp.toLp 2 (g 0).2.2‖ ≤ δ_osc := by
    rw [ht0_eq, l2_norm_smul, abs_of_pos (inv_pos.mpr hρ), inv_mul_le_iff₀ hρ]
    linarith [hJpi_norm.2 rem.ofLp, hrem_norm]
  -- Now bound the linear part `L p = g p - g 0` for any `p = (u, v, w)`:
  have hL_bounds : ∀ p : QSpace n N,
      let Lp : QSpace n N := g p - g 0
      ‖WithLp.toLp 2 (Lp.1 - p.1)‖ ≤ 2 * δ_osc * (‖WithLp.toLp 2 p.1‖ + ‖WithLp.toLp 2 p.2.1‖ + ‖WithLp.toLp 2 p.2.2‖) ∧
      ‖WithLp.toLp 2 (Lp.2.1 - p.2.1)‖ ≤ 2 * δ_osc * (‖WithLp.toLp 2 p.1‖ + ‖WithLp.toLp 2 p.2.1‖ + ‖WithLp.toLp 2 p.2.2‖) ∧
      ‖WithLp.toLp 2 Lp.2.2‖ ≤ ‖WithLp.toLp 2 p.2.2‖ + δ_osc * (‖WithLp.toLp 2 p.1‖ + ‖WithLp.toLp 2 p.2.1‖) := by
    intro p Lp
    have hdx : (chartQToX c_j P_j ρ p - c_i).ofLp - (chartQToX c_j P_j ρ 0 - c_i).ofLp =
        ρ • (P_j.T⁻¹.mulVec p.1 + P_j.T.mulVec p.2.1) := by
      have h1 : P_j.T⁻¹.mulVec ((P_j.T * P_j.T).mulVec p.2.1) = P_j.T.mulVec p.2.1 := by
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hTj_inv_mul, Matrix.one_mul]
      ext r
      simp only [chartQToX, Prod.fst_zero, Prod.snd_zero, Matrix.mulVec_add, h1,
        Matrix.mulVec_zero, add_zero, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring
    have hdy : (chartQToY y_j P_j Jp_j ρ p - y_i).ofLp - (chartQToY y_j P_j Jp_j ρ 0 - y_i).ofLp =
        ρ • (P_j.J.mulVec (P_j.T⁻¹.mulVec p.1 - P_j.T.mulVec p.2.1) + Jp_j.mulVec p.2.2) := by
      have h1 : (P_j.J * P_j.T⁻¹).mulVec (p.1 - (P_j.T * P_j.T).mulVec p.2.1) =
          P_j.J.mulVec (P_j.T⁻¹.mulVec p.1 - P_j.T.mulVec p.2.1) := by
        rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
          ← Matrix.mul_assoc, hTj_inv_mul, Matrix.one_mul]
      ext r
      simp only [chartQToY, Prod.fst_zero, Prod.snd_zero, h1, Matrix.mulVec_zero, sub_zero,
        add_zero, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring
    let ΔJ : Matrix (Fin N) (Fin n) ℝ := P_j.J - P_i.J
    have hJiJj : P_i.Jᵀ * P_j.J = 1 + P_i.Jᵀ * ΔJ := by
      dsimp only [ΔJ]; rw [Matrix.mul_sub, P_i.hJ]; abel
    have hJiJpj : P_i.Jᵀ * Jp_j = -(ΔJᵀ * Jp_j) := by
      dsimp only [ΔJ]; rw [Matrix.transpose_sub, Matrix.sub_mul, hJJpj, zero_sub, neg_neg]
    have hJpiJj : Jp_iᵀ * P_j.J = Jp_iᵀ * ΔJ := by
      dsimp only [ΔJ]; rw [Matrix.mul_sub, hJpJi, sub_zero]
    let d_u : Fin n → ℝ := P_j.T⁻¹.mulVec p.1 - P_j.T.mulVec p.2.1
    have hJdy_eq : P_i.Jᵀ.mulVec (P_j.J.mulVec d_u + Jp_j.mulVec p.2.2) =
        d_u + P_i.Jᵀ.mulVec (ΔJ.mulVec d_u) - ΔJᵀ.mulVec (Jp_j.mulVec p.2.2) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hJiJj, hJiJpj,
        Matrix.add_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      abel
    have hΔJ_du : ‖WithLp.toLp 2 (ΔJ.mulVec d_u)‖ ≤
        (δ_osc / (M_T ^ 2 + M_T + 1)) * (M_T * ‖WithLp.toLp 2 p.1‖ + τ₀ * ‖WithLp.toLp 2 p.2.1‖) := by
      have hdu_norm : ‖WithLp.toLp 2 d_u‖ ≤ M_T * ‖WithLp.toLp 2 p.1‖ + τ₀ * ‖WithLp.toLp 2 p.2.1‖ := by
        exact (l2_norm_sub_le (P_j.T⁻¹.mulVec p.1) (P_j.T.mulVec p.2.1)).trans
          (add_le_add (hTj_inv_le p.1) (hTj_norm p.2.1))
      exact (hJdiff_le_div d_u).trans (mul_le_mul_of_nonneg_left hdu_norm (by positivity))
    have hΔJT_w : ‖WithLp.toLp 2 (ΔJᵀ.mulVec (Jp_j.mulVec p.2.2))‖ ≤
        (δ_osc / (M_T ^ 2 + M_T + 1)) * ‖WithLp.toLp 2 p.2.2‖ :=
      (hJdiffT_le_div (Jp_j.mulVec p.2.2)).trans
        (mul_le_mul_of_nonneg_left (hJpj_norm.1 p.2.2) (by positivity))
    have hLu_eq : Lp.1 - p.1 =
        ((P_i.T * P_j.T⁻¹).mulVec p.1 - p.1) +
        (1 / 2 : ℝ) • P_i.T.mulVec (P_i.Jᵀ.mulVec (ΔJ.mulVec d_u)) -
        (1 / 2 : ℝ) • P_i.T.mulVec (ΔJᵀ.mulVec (Jp_j.mulVec p.2.2)) := by
      have hsum : (P_j.T⁻¹.mulVec p.1 + P_j.T.mulVec p.2.1) +
          (d_u + P_i.Jᵀ.mulVec (ΔJ.mulVec d_u) - ΔJᵀ.mulVec (Jp_j.mulVec p.2.2)) =
          (2 : ℝ) • P_j.T⁻¹.mulVec p.1 + P_i.Jᵀ.mulVec (ΔJ.mulVec d_u) - ΔJᵀ.mulVec (Jp_j.mulVec p.2.2) := by
        ext r; simp only [d_u, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hLp1 : Lp.1 = (1 / 2 : ℝ) • P_i.T.mulVec
          ((P_j.T⁻¹.mulVec p.1 + P_j.T.mulVec p.2.1) +
            P_i.Jᵀ.mulVec (P_j.J.mulVec d_u + Jp_j.mulVec p.2.2)) := by
        ext r
        have h1 : (g p - g 0).1 r = (1 / (2 * ρ)) * (P_i.T.mulVec
            (((chartQToX c_j P_j ρ p - c_i).ofLp - (chartQToX c_j P_j ρ 0 - c_i).ofLp) +
              P_i.Jᵀ.mulVec ((chartQToY y_j P_j Jp_j ρ p - y_i).ofLp - (chartQToY y_j P_j Jp_j ρ 0 - y_i).ofLp))) r := by
          simp only [g, chartTransPhys_apply, chartPhysToQ, Prod.fst_sub, Pi.sub_apply,
            Pi.smul_apply, smul_eq_mul, Matrix.mulVec_add, Matrix.mulVec_sub, Pi.add_apply]; ring
        rw [h1, hdx, hdy, Matrix.mulVec_smul, ← smul_add, Matrix.mulVec_smul]
        simp only [d_u, Pi.smul_apply, smul_eq_mul]; field_simp [hρ.ne']
      rw [hLp1, hJdy_eq, hsum, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      ext r; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hLv_eq : Lp.2.1 - p.2.1 =
        ((P_i.T⁻¹ * P_j.T).mulVec p.2.1 - p.2.1) -
        (1 / 2 : ℝ) • P_i.T⁻¹.mulVec (P_i.Jᵀ.mulVec (ΔJ.mulVec d_u)) +
        (1 / 2 : ℝ) • P_i.T⁻¹.mulVec (ΔJᵀ.mulVec (Jp_j.mulVec p.2.2)) := by
      have hsub : (P_j.T⁻¹.mulVec p.1 + P_j.T.mulVec p.2.1) -
          (d_u + P_i.Jᵀ.mulVec (ΔJ.mulVec d_u) - ΔJᵀ.mulVec (Jp_j.mulVec p.2.2)) =
          (2 : ℝ) • P_j.T.mulVec p.2.1 - P_i.Jᵀ.mulVec (ΔJ.mulVec d_u) + ΔJᵀ.mulVec (Jp_j.mulVec p.2.2) := by
        ext r; simp only [d_u, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hLp2 : Lp.2.1 = (1 / 2 : ℝ) • P_i.T⁻¹.mulVec
          ((P_j.T⁻¹.mulVec p.1 + P_j.T.mulVec p.2.1) -
            P_i.Jᵀ.mulVec (P_j.J.mulVec d_u + Jp_j.mulVec p.2.2)) := by
        ext r
        have h1 : (g p - g 0).2.1 r = (1 / (2 * ρ)) * (P_i.T⁻¹.mulVec
            (((chartQToX c_j P_j ρ p - c_i).ofLp - (chartQToX c_j P_j ρ 0 - c_i).ofLp) -
              P_i.Jᵀ.mulVec ((chartQToY y_j P_j Jp_j ρ p - y_i).ofLp - (chartQToY y_j P_j Jp_j ρ 0 - y_i).ofLp))) r := by
          simp only [g, chartTransPhys_apply, chartPhysToQ, Prod.snd_sub, Prod.fst_sub, Pi.sub_apply,
            Pi.smul_apply, smul_eq_mul, Matrix.mulVec_sub]; ring
        rw [h1, hdx, hdy, Matrix.mulVec_smul, ← smul_sub, Matrix.mulVec_smul]
        simp only [d_u, Pi.smul_apply, smul_eq_mul]; field_simp [hρ.ne']
      rw [hLp2, hJdy_eq, hsub, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      ext r; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hLw_eq : Lp.2.2 = Jp_iᵀ.mulVec (ΔJ.mulVec d_u) + Jp_iᵀ.mulVec (Jp_j.mulVec p.2.2) := by
      have hLp3 : Lp.2.2 = Jp_iᵀ.mulVec (P_j.J.mulVec d_u + Jp_j.mulVec p.2.2) := by
        ext r
        have h1 : (g p - g 0).2.2 r = (1 / ρ) * (Jp_iᵀ.mulVec
            ((chartQToY y_j P_j Jp_j ρ p - y_i).ofLp - (chartQToY y_j P_j Jp_j ρ 0 - y_i).ofLp)) r := by
          simp only [g, chartTransPhys_apply, chartPhysToQ, Prod.snd_sub, Pi.sub_apply,
            Pi.smul_apply, smul_eq_mul, Matrix.mulVec_sub]; ring
        rw [h1, hdy, Matrix.mulVec_smul]
        simp only [d_u, Pi.smul_apply, smul_eq_mul]; field_simp [hρ.ne']
      rw [hLp3, Matrix.mulVec_add, Matrix.mulVec_mulVec, hJpiJj, ← Matrix.mulVec_mulVec]
    refine ⟨?_, ?_, ?_⟩
    · rw [hLu_eq]
      have h1 := l2_norm_sub_le (((P_i.T * P_j.T⁻¹).mulVec p.1 - p.1) +
        (1 / 2 : ℝ) • P_i.T.mulVec (P_i.Jᵀ.mulVec (ΔJ.mulVec d_u)))
        ((1 / 2 : ℝ) • P_i.T.mulVec (ΔJᵀ.mulVec (Jp_j.mulVec p.2.2)))
      have h2 := l2_norm_add_le ((P_i.T * P_j.T⁻¹).mulVec p.1 - p.1)
        ((1 / 2 : ℝ) • P_i.T.mulVec (P_i.Jᵀ.mulVec (ΔJ.mulVec d_u)))
      rw [l2_norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1 h2
      have hterm1 := hTiTjinv_sub p.1
      have hterm2 : ‖WithLp.toLp 2 (P_i.T.mulVec (P_i.Jᵀ.mulVec (ΔJ.mulVec d_u)))‖ ≤
          δ_osc * (‖WithLp.toLp 2 p.1‖ + ‖WithLp.toLp 2 p.2.1‖) := by
        calc ‖WithLp.toLp 2 (P_i.T.mulVec (P_i.Jᵀ.mulVec (ΔJ.mulVec d_u)))‖
            ≤ τ₀ * ‖WithLp.toLp 2 (P_i.Jᵀ.mulVec (ΔJ.mulVec d_u))‖ := hTi_norm _
          _ ≤ τ₀ * ‖WithLp.toLp 2 (ΔJ.mulVec d_u)‖ := mul_le_mul_of_nonneg_left (hJi_norm.2 _) hτ₀_nn
          _ ≤ τ₀ * ((δ_osc / (M_T ^ 2 + M_T + 1)) * (M_T * ‖WithLp.toLp 2 p.1‖ + τ₀ * ‖WithLp.toLp 2 p.2.1‖)) :=
              mul_le_mul_of_nonneg_left hΔJ_du hτ₀_nn
          _ = δ_osc * ((τ₀ * (M_T / (M_T ^ 2 + M_T + 1))) * ‖WithLp.toLp 2 p.1‖ +
              (τ₀ ^ 2 * (1 / (M_T ^ 2 + M_T + 1))) * ‖WithLp.toLp 2 p.2.1‖) := by ring
          _ ≤ δ_osc * (‖WithLp.toLp 2 p.1‖ + ‖WithLp.toLp 2 p.2.1‖) := by
              apply mul_le_mul_of_nonneg_left _ hδ_nn
              have ha : τ₀ * (M_T / (M_T ^ 2 + M_T + 1)) ≤ 1 :=
                (mul_le_mul hτ₀_half hM1_div (by positivity) (by norm_num)).trans (by norm_num)
              have hb' : τ₀ ^ 2 * (1 / (M_T ^ 2 + M_T + 1)) ≤ 1 :=
                (mul_le_mul (by nlinarith : τ₀ ^ 2 ≤ 1) h1_div (by positivity) zero_le_one).trans (by norm_num)
              linarith [mul_le_mul_of_nonneg_right ha (norm_nonneg (WithLp.toLp 2 p.1)),
                mul_le_mul_of_nonneg_right hb' (norm_nonneg (WithLp.toLp 2 p.2.1))]
      have hterm3 : ‖WithLp.toLp 2 (P_i.T.mulVec (ΔJᵀ.mulVec (Jp_j.mulVec p.2.2)))‖ ≤
          δ_osc * ‖WithLp.toLp 2 p.2.2‖ := by
        calc ‖WithLp.toLp 2 (P_i.T.mulVec (ΔJᵀ.mulVec (Jp_j.mulVec p.2.2)))‖
            ≤ τ₀ * ‖WithLp.toLp 2 (ΔJᵀ.mulVec (Jp_j.mulVec p.2.2))‖ := hTi_norm _
          _ ≤ τ₀ * ((δ_osc / (M_T ^ 2 + M_T + 1)) * ‖WithLp.toLp 2 p.2.2‖) :=
              mul_le_mul_of_nonneg_left hΔJT_w hτ₀_nn
          _ = δ_osc * (τ₀ * (1 / (M_T ^ 2 + M_T + 1))) * ‖WithLp.toLp 2 p.2.2‖ := by ring
          _ ≤ δ_osc * 1 * ‖WithLp.toLp 2 p.2.2‖ := by
              have hc : τ₀ * (1 / (M_T ^ 2 + M_T + 1)) ≤ 1 :=
                (mul_le_mul hτ₀_half h1_div (by positivity) (by norm_num)).trans (by norm_num)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hδ_nn) (norm_nonneg _)
          _ = δ_osc * ‖WithLp.toLp 2 p.2.2‖ := by ring
      linarith [h1, h2, hterm1, hterm2, hterm3,
        mul_nonneg hδ_nn (norm_nonneg (WithLp.toLp 2 p.1)),
        mul_nonneg hδ_nn (norm_nonneg (WithLp.toLp 2 p.2.1)),
        mul_nonneg hδ_nn (norm_nonneg (WithLp.toLp 2 p.2.2))]
    · rw [hLv_eq]
      have h1 := l2_norm_add_le (((P_i.T⁻¹ * P_j.T).mulVec p.2.1 - p.2.1) -
        (1 / 2 : ℝ) • P_i.T⁻¹.mulVec (P_i.Jᵀ.mulVec (ΔJ.mulVec d_u)))
        ((1 / 2 : ℝ) • P_i.T⁻¹.mulVec (ΔJᵀ.mulVec (Jp_j.mulVec p.2.2)))
      have h2 := l2_norm_sub_le ((P_i.T⁻¹ * P_j.T).mulVec p.2.1 - p.2.1)
        ((1 / 2 : ℝ) • P_i.T⁻¹.mulVec (P_i.Jᵀ.mulVec (ΔJ.mulVec d_u)))
      rw [l2_norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1 h2
      have hterm1 := hTiinvTj_sub p.2.1
      have hterm2 : ‖WithLp.toLp 2 (P_i.T⁻¹.mulVec (P_i.Jᵀ.mulVec (ΔJ.mulVec d_u)))‖ ≤
          2 * δ_osc * (‖WithLp.toLp 2 p.1‖ + ‖WithLp.toLp 2 p.2.1‖) := by
        calc ‖WithLp.toLp 2 (P_i.T⁻¹.mulVec (P_i.Jᵀ.mulVec (ΔJ.mulVec d_u)))‖
            ≤ (1 + δ_osc) * M_T * ‖WithLp.toLp 2 (P_i.Jᵀ.mulVec (ΔJ.mulVec d_u))‖ := hTiinv_le _
          _ ≤ (1 + δ_osc) * M_T * ‖WithLp.toLp 2 (ΔJ.mulVec d_u)‖ :=
              mul_le_mul_of_nonneg_left (hJi_norm.2 _) (by positivity)
          _ ≤ (1 + δ_osc) * M_T * ((δ_osc / (M_T ^ 2 + M_T + 1)) * (M_T * ‖WithLp.toLp 2 p.1‖ + τ₀ * ‖WithLp.toLp 2 p.2.1‖)) :=
              mul_le_mul_of_nonneg_left hΔJ_du (by positivity)
          _ = δ_osc * (((1 + δ_osc) * (M_T ^ 2 / (M_T ^ 2 + M_T + 1))) * ‖WithLp.toLp 2 p.1‖ +
              ((1 + δ_osc) * τ₀ * (M_T / (M_T ^ 2 + M_T + 1))) * ‖WithLp.toLp 2 p.2.1‖) := by ring
          _ ≤ δ_osc * (2 * ‖WithLp.toLp 2 p.1‖ + 2 * ‖WithLp.toLp 2 p.2.1‖) := by
              apply mul_le_mul_of_nonneg_left _ hδ_nn
              have ha : (1 + δ_osc) * (M_T ^ 2 / (M_T ^ 2 + M_T + 1)) ≤ 2 :=
                (mul_le_mul (by linarith : 1 + δ_osc ≤ 2) hM2_div (by positivity) (by norm_num)).trans (by norm_num)
              have hb' : (1 + δ_osc) * τ₀ * (M_T / (M_T ^ 2 + M_T + 1)) ≤ 2 :=
                (mul_le_mul (by nlinarith : (1 + δ_osc) * τ₀ ≤ 2) hM1_div (by positivity) (by norm_num)).trans (by norm_num)
              linarith [mul_le_mul_of_nonneg_right ha (norm_nonneg (WithLp.toLp 2 p.1)),
                mul_le_mul_of_nonneg_right hb' (norm_nonneg (WithLp.toLp 2 p.2.1))]
          _ = 2 * δ_osc * (‖WithLp.toLp 2 p.1‖ + ‖WithLp.toLp 2 p.2.1‖) := by ring
      have hterm3 : ‖WithLp.toLp 2 (P_i.T⁻¹.mulVec (ΔJᵀ.mulVec (Jp_j.mulVec p.2.2)))‖ ≤
          2 * δ_osc * ‖WithLp.toLp 2 p.2.2‖ := by
        calc ‖WithLp.toLp 2 (P_i.T⁻¹.mulVec (ΔJᵀ.mulVec (Jp_j.mulVec p.2.2)))‖
            ≤ (1 + δ_osc) * M_T * ‖WithLp.toLp 2 (ΔJᵀ.mulVec (Jp_j.mulVec p.2.2))‖ := hTiinv_le _
          _ ≤ (1 + δ_osc) * M_T * ((δ_osc / (M_T ^ 2 + M_T + 1)) * ‖WithLp.toLp 2 p.2.2‖) :=
              mul_le_mul_of_nonneg_left hΔJT_w (by positivity)
          _ = δ_osc * ((1 + δ_osc) * (M_T / (M_T ^ 2 + M_T + 1))) * ‖WithLp.toLp 2 p.2.2‖ := by ring
          _ ≤ δ_osc * 2 * ‖WithLp.toLp 2 p.2.2‖ := by
              have hc : (1 + δ_osc) * (M_T / (M_T ^ 2 + M_T + 1)) ≤ 2 :=
                (mul_le_mul (by linarith : 1 + δ_osc ≤ 2) hM1_div (by positivity) (by norm_num)).trans (by norm_num)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hδ_nn) (norm_nonneg _)
          _ = 2 * δ_osc * ‖WithLp.toLp 2 p.2.2‖ := by ring
      linarith [h1, h2, hterm1, hterm2, hterm3,
        mul_nonneg hδ_nn (norm_nonneg (WithLp.toLp 2 p.1)),
        mul_nonneg hδ_nn (norm_nonneg (WithLp.toLp 2 p.2.1)),
        mul_nonneg hδ_nn (norm_nonneg (WithLp.toLp 2 p.2.2))]
    · rw [hLw_eq]
      have h1 := l2_norm_add_le (Jp_iᵀ.mulVec (ΔJ.mulVec d_u)) (Jp_iᵀ.mulVec (Jp_j.mulVec p.2.2))
      have hterm1 : ‖WithLp.toLp 2 (Jp_iᵀ.mulVec (ΔJ.mulVec d_u))‖ ≤
          δ_osc * (‖WithLp.toLp 2 p.1‖ + ‖WithLp.toLp 2 p.2.1‖) := by
        calc ‖WithLp.toLp 2 (Jp_iᵀ.mulVec (ΔJ.mulVec d_u))‖
            ≤ ‖WithLp.toLp 2 (ΔJ.mulVec d_u)‖ := hJpi_norm.2 _
          _ ≤ (δ_osc / (M_T ^ 2 + M_T + 1)) * (M_T * ‖WithLp.toLp 2 p.1‖ + τ₀ * ‖WithLp.toLp 2 p.2.1‖) := hΔJ_du
          _ = δ_osc * ((M_T / (M_T ^ 2 + M_T + 1)) * ‖WithLp.toLp 2 p.1‖ +
              (τ₀ * (1 / (M_T ^ 2 + M_T + 1))) * ‖WithLp.toLp 2 p.2.1‖) := by ring
          _ ≤ δ_osc * (‖WithLp.toLp 2 p.1‖ + ‖WithLp.toLp 2 p.2.1‖) := by
              apply mul_le_mul_of_nonneg_left _ hδ_nn
              have hb' : τ₀ * (1 / (M_T ^ 2 + M_T + 1)) ≤ 1 :=
                (mul_le_mul hτ₀_half h1_div (by positivity) (by norm_num)).trans (by norm_num)
              linarith [mul_le_mul_of_nonneg_right hM1_div (norm_nonneg (WithLp.toLp 2 p.1)),
                mul_le_mul_of_nonneg_right hb' (norm_nonneg (WithLp.toLp 2 p.2.1))]
      have hterm2 : ‖WithLp.toLp 2 (Jp_iᵀ.mulVec (Jp_j.mulVec p.2.2))‖ ≤ ‖WithLp.toLp 2 p.2.2‖ :=
        (hJpi_norm.2 _).trans (hJpj_norm.1 p.2.2)
      linarith
  -- Assemble both conclusions (`Within` and tube distortion).
  have hpi_le_l2 : ∀ {d : ℕ} (v : Fin d → ℝ), ‖v‖ ≤ ‖WithLp.toLp 2 v‖ := fun {d} v ↦ by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro k
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 v) k
  have hl2_le_pi : ∀ {d : ℕ} (hd : d ≤ N) (v : Fin d → ℝ),
      ‖WithLp.toLp 2 v‖ ≤ Real.sqrt (N : ℝ) * ‖v‖ := fun {d} hd v ↦ by
    have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ (Real.sqrt (N : ℝ) * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), EuclideanSpace.norm_sq_eq]
      calc ∑ k : Fin d, ‖v k‖ ^ 2
          ≤ ∑ _k : Fin d, ‖v‖ ^ 2 := Finset.sum_le_sum fun k _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v k) 2
        _ = (d : ℝ) * ‖v‖ ^ 2 := by simp
        _ ≤ (N : ℝ) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (sq_nonneg _)
    nlinarith [norm_nonneg (WithLp.toLp 2 v), mul_nonneg (Real.sqrt_nonneg (N : ℝ)) (norm_nonneg v)]
  constructor
  · intro p
    obtain ⟨hLu, hLv, hLw⟩ := hL_bounds p
    have hgp1 : (g p).1 - p.1 = ((g p - g 0).1 - p.1) + (g 0).1 := by
      ext r; simp only [Prod.fst_sub, Pi.sub_apply, Pi.add_apply]; ring
    have hgp2 : (g p).2.1 - p.2.1 = ((g p - g 0).2.1 - p.2.1) + (g 0).2.1 := by
      ext r; simp only [Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, Pi.add_apply]; ring
    have hgp3 : (g p).2.2 - p.2.2 = (g p - g 0).2.2 - p.2.2 + (g 0).2.2 := by
      ext r; simp only [Prod.snd_sub, Pi.sub_apply, Pi.add_apply]; ring
    have hu_le : ‖(g p).1 - p.1‖ ≤ ‖WithLp.toLp 2 ((g p - g 0).1 - p.1)‖ + ‖WithLp.toLp 2 (g 0).1‖ :=
      (hpi_le_l2 _).trans (by rw [hgp1]; exact l2_norm_add_le _ _)
    have hv_le : ‖(g p).2.1 - p.2.1‖ ≤ ‖WithLp.toLp 2 ((g p - g 0).2.1 - p.2.1)‖ + ‖WithLp.toLp 2 (g 0).2.1‖ :=
      (hpi_le_l2 _).trans (by rw [hgp2]; exact l2_norm_add_le _ _)
    have hw_le : ‖(g p).2.2 - p.2.2‖ ≤ ‖WithLp.toLp 2 (g p - g 0).2.2‖ + ‖WithLp.toLp 2 p.2.2‖ + ‖WithLp.toLp 2 (g 0).2.2‖ := by
      have h1 : ‖WithLp.toLp 2 ((g p).2.2 - p.2.2)‖ ≤
          ‖WithLp.toLp 2 ((g p - g 0).2.2 - p.2.2)‖ + ‖WithLp.toLp 2 (g 0).2.2‖ := by
        rw [hgp3]; exact l2_norm_add_le _ _
      have h2 := l2_norm_sub_le (g p - g 0).2.2 p.2.2
      exact (hpi_le_l2 _).trans (by linarith)
    have hp1_l2 := hl2_le_pi hcodim.le p.1
    have hp2_l2 := hl2_le_pi hcodim.le p.2.1
    have hp3_l2 := hl2_le_pi (Nat.sub_le N n) p.2.2
    have hsum_l2 : ‖WithLp.toLp 2 p.1‖ + ‖WithLp.toLp 2 p.2.1‖ + ‖WithLp.toLp 2 p.2.2‖ ≤
        Real.sqrt (N : ℝ) * (‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖) := by linarith
    have hcomb : ‖(g p).1 - p.1‖ + ‖(g p).2.1 - p.2.1‖ + ‖(g p).2.2 - p.2.2‖ ≤
        (45 * b + 3 * δ_osc) + (5 * δ_osc + 2) * (‖WithLp.toLp 2 p.1‖ + ‖WithLp.toLp 2 p.2.1‖ + ‖WithLp.toLp 2 p.2.2‖) := by
      linarith [hu_le, hv_le, hw_le, hLu, hLv, hLw, ht0_u_norm, ht0_v_norm, ht0_w_norm,
        norm_nonneg (WithLp.toLp 2 p.1), norm_nonneg (WithLp.toLp 2 p.2.1),
        mul_nonneg hδ_nn (norm_nonneg (WithLp.toLp 2 p.2.2))]
    have hsqN : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg (N : ℝ)
    have hnorm_nn : 0 ≤ ‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖ := by positivity
    have hstep1 : (5 * δ_osc + 2) * (‖WithLp.toLp 2 p.1‖ + ‖WithLp.toLp 2 p.2.1‖ + ‖WithLp.toLp 2 p.2.2‖) ≤
        (50 * b + 5) * (Real.sqrt (N : ℝ) + 1) * (‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖) := by
      have hc1 : 5 * δ_osc + 2 ≤ 50 * b + 5 := by linarith
      have hc2 : (5 * δ_osc + 2) * (‖WithLp.toLp 2 p.1‖ + ‖WithLp.toLp 2 p.2.1‖ + ‖WithLp.toLp 2 p.2.2‖) ≤
          (50 * b + 5) * (Real.sqrt (N : ℝ) * (‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖)) :=
        mul_le_mul hc1 hsum_l2 (by positivity) (by linarith)
      have hc3 : (50 * b + 5) * (Real.sqrt (N : ℝ) * (‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖)) ≤
          (50 * b + 5) * ((Real.sqrt (N : ℝ) + 1) * (‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hnorm_nn) (by linarith)
      linarith
    have hstep2 : 45 * b + 3 * δ_osc ≤ (50 * b + 5) * (Real.sqrt (N : ℝ) + 1) := by
      have h1 : 45 * b + 3 * δ_osc ≤ 50 * b + 5 := by linarith
      have h2 : (50 * b + 5) * 1 ≤ (50 * b + 5) * (Real.sqrt (N : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    calc ‖(g p).1 - p.1‖ + ‖(g p).2.1 - p.2.1‖ + ‖(g p).2.2 - p.2.2‖
        ≤ (45 * b + 3 * δ_osc) + (5 * δ_osc + 2) * (‖WithLp.toLp 2 p.1‖ + ‖WithLp.toLp 2 p.2.1‖ + ‖WithLp.toLp 2 p.2.2‖) := hcomb
      _ ≤ (50 * b + 5) * (Real.sqrt (N : ℝ) + 1) +
          (50 * b + 5) * (Real.sqrt (N : ℝ) + 1) * (‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖) := add_le_add hstep2 hstep1
      _ = (50 * b + 5) * (Real.sqrt (N : ℝ) + 1) * (1 + ‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖) := by ring
  · intro p
    obtain ⟨hLu, hLv, hLw⟩ := hL_bounds p
    constructor
    · have heq : (g p).2.1 - (1 / 2 : ℝ) • (g p).1 =
          (p.2.1 - (1 / 2 : ℝ) • p.1) + ((g p - g 0).2.1 - p.2.1) -
          (1 / 2 : ℝ) • ((g p - g 0).1 - p.1) + ((g 0).2.1 - (1 / 2 : ℝ) • (g 0).1) := by
        ext r; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
      rw [heq]
      have h1 := l2_norm_add_le
        ((p.2.1 - (1 / 2 : ℝ) • p.1) + ((g p - g 0).2.1 - p.2.1) - (1 / 2 : ℝ) • ((g p - g 0).1 - p.1))
        ((g 0).2.1 - (1 / 2 : ℝ) • (g 0).1)
      have h2 := l2_norm_sub_le
        ((p.2.1 - (1 / 2 : ℝ) • p.1) + ((g p - g 0).2.1 - p.2.1))
        ((1 / 2 : ℝ) • ((g p - g 0).1 - p.1))
      have h3 := l2_norm_add_le (p.2.1 - (1 / 2 : ℝ) • p.1) ((g p - g 0).2.1 - p.2.1)
      rw [l2_norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h2
      linarith [h1, h2, h3, hLu, hLv, ht0_tube,
        mul_nonneg hδ_nn (norm_nonneg (WithLp.toLp 2 p.1)),
        mul_nonneg hδ_nn (norm_nonneg (WithLp.toLp 2 p.2.1)),
        mul_nonneg hδ_nn (norm_nonneg (WithLp.toLp 2 p.2.2))]
    · have heq : (g p).2.2 = (g p - g 0).2.2 + (g 0).2.2 := by
        ext r; simp only [Prod.snd_sub, Pi.sub_apply, Pi.add_apply]; ring
      rw [heq]
      have h1 := l2_norm_add_le (g p - g 0).2.2 (g 0).2.2
      linarith [h1, hLw, ht0_w_norm,
        mul_nonneg hδ_nn (norm_nonneg (WithLp.toLp 2 p.1)),
        mul_nonneg hδ_nn (norm_nonneg (WithLp.toLp 2 p.2.1))]

/-- Linear-part displacement bound: if `g.Within η`, then `qCompNorm (g.toEquiv.linear q - q) ≤ η * qCompNorm q`. -/
lemma AffineQGroup.within_linear {n N : ℕ} (g : AffineQGroup n N) {η : ℝ} (hη : 0 ≤ η)
    (hg : g.Within η) (q : QSpace n N) :
    qCompNorm (g.toEquiv.linear q - q) ≤ η * qCompNorm q := by
  have hg' := (AffineQGroup.within_iff_qCompNorm g η).mp hg
  by_contra hlt
  push Not at hlt
  let d : ℝ := qCompNorm (g.toEquiv.linear q - q) - η * qCompNorm q
  have hd : 0 < d := sub_pos.mpr hlt
  let t : ℝ := (qCompNorm (g 0) + η + 1) / d
  have ht_pos : 0 < t := div_pos (by linarith [qCompNorm_nonneg (g 0)]) hd
  have hlin : g (t • q) - t • q = t • (g.toEquiv.linear q - q) + g 0 := by
    have hv := g.toEquiv.map_vadd (0 : QSpace n N) (t • q)
    simp only [vadd_eq_add, add_zero, map_smul] at hv
    rw [hv, smul_sub]; abel
  have h1 := hg' (t • q)
  have hsmul_q : qCompNorm (t • q) = t * qCompNorm q := by
    dsimp only [qCompNorm]
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]; ring
  have hsmul_d : qCompNorm (t • (g.toEquiv.linear q - q)) = t * qCompNorm (g.toEquiv.linear q - q) := by
    dsimp only [qCompNorm]
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]; ring
  have htri : qCompNorm (t • (g.toEquiv.linear q - q)) ≤ qCompNorm (g (t • q) - t • q) + qCompNorm (-(g 0)) := by
    have heq : t • (g.toEquiv.linear q - q) = (g (t • q) - t • q) + (-(g 0)) := by rw [hlin]; abel
    rw [heq]; exact qCompNorm_add_le _ _
  have hneg : qCompNorm (-(g 0)) = qCompNorm (g 0) := by simp [qCompNorm]
  rw [hsmul_d, hneg] at htri
  rw [hsmul_q] at h1
  have htd : t * d = qCompNorm (g 0) + η + 1 := div_mul_cancel₀ _ hd.ne'
  dsimp only [d] at htd
  linarith

/-- Uniform Euclidean packing bound: any `r`-separated finite subset of the ball of radius `R`
in `𝔼 n` has cardinality at most `(2 * (⌈R / (r / (2 * √n + 1))⌉₊ + 1) + 1) ^ n`. -/
lemma finset_packing_bound {α : Type*} [DecidableEq α] {n : ℕ}
    (S : Finset α) (f : α → EuclideanSpace ℝ (Fin n)) (R r : ℝ) (_hR : 0 ≤ R) (hr : 0 < r)
    (hbound : ∀ i ∈ S, ‖f i‖ ≤ R)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r ≤ ‖f i - f j‖) :
    S.card ≤ (2 * (⌈R / (r / (2 * Real.sqrt (n : ℝ) + 1))⌉₊ + 1) + 1) ^ n := by
  let δ : ℝ := r / (2 * Real.sqrt (n : ℝ) + 1)
  have hδ_pos : 0 < δ := div_pos hr (by positivity)
  let M : ℕ := ⌈R / δ⌉₊ + 1
  let box1d : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  let box : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ box1d
  let cell : α → (Fin n → ℤ) := fun i k ↦ ⌊(f i).ofLp k / δ⌋
  have hmaps : Set.MapsTo cell S box := by
    intro i hi
    simp only [Finset.mem_coe, box, box1d, Fintype.mem_piFinset, Finset.mem_Icc]
    intro k
    have hk1 : |(f i).ofLp k| ≤ ‖f i‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (f i) k
    have hk : |(f i).ofLp k| ≤ R := hk1.trans (hbound i hi)
    have hab := abs_le.mp hk
    have hceil : R / δ ≤ (⌈R / δ⌉₊ : ℝ) := Nat.le_ceil _
    have hM_ge : R / δ + 1 ≤ (M : ℝ) := by dsimp only [M]; push_cast; linarith
    constructor
    · rw [Int.le_floor, le_div_iff₀ hδ_pos]
      have hRδ : R / δ ≤ (M : ℝ) := by linarith
      have h1 : R ≤ (M : ℝ) * δ := (div_le_iff₀ hδ_pos).mp hRδ
      push_cast; linarith
    · rw [Int.floor_le_iff, div_lt_iff₀ hδ_pos]
      have hRδ : R / δ < (M : ℝ) + 1 := by linarith
      have h1 : R < ((M : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).mp hRδ
      push_cast; linarith
  have hinj : Set.InjOn cell S := by
    intro i hi j hj hij
    by_contra hne
    have hcoord : ∀ k : Fin n, |(f i - f j).ofLp k| ≤ δ := fun k ↦ by
      have heq : ⌊(f i).ofLp k / δ⌋ = ⌊(f j).ofLp k / δ⌋ := congrFun hij k
      have hi1 := Int.floor_le ((f i).ofLp k / δ)
      have hi2 := (Int.lt_floor_add_one ((f i).ofLp k / δ)).le
      have hj1 := Int.floor_le ((f j).ofLp k / δ)
      have hj2 := (Int.lt_floor_add_one ((f j).ofLp k / δ)).le
      rw [heq] at hi1 hi2
      have hdiv : |((f i).ofLp k - (f j).ofLp k) / δ| ≤ 1 := by
        rw [sub_div, abs_le]; constructor <;> linarith
      rw [abs_div, abs_of_pos hδ_pos, div_le_iff₀ hδ_pos, one_mul] at hdiv
      exact hdiv
    have hsq : ‖f i - f j‖ ^ 2 ≤ (Real.sqrt (n : ℝ) * δ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), EuclideanSpace.norm_sq_eq]
      calc ∑ k : Fin n, ‖(f i - f j).ofLp k‖ ^ 2
          ≤ ∑ _k : Fin n, δ ^ 2 := Finset.sum_le_sum fun k _ ↦ by
            rw [Real.norm_eq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg ((f i - f j).ofLp k), hδ_pos]) (hcoord k)
        _ = (n : ℝ) * δ ^ 2 := by simp
    have hnorm_le : ‖f i - f j‖ ≤ Real.sqrt (n : ℝ) * δ := by
      nlinarith [norm_nonneg (f i - f j), mul_nonneg (Real.sqrt_nonneg (n : ℝ)) hδ_pos.le]
    have hlt : Real.sqrt (n : ℝ) * δ < r := by
      dsimp only [δ]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt (n : ℝ) + 1)]
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    linarith [hsep i hi j hj hne]
  have hcard := Finset.card_le_card_of_injOn cell hmaps hinj
  have hbox_card : box.card = (2 * M + 1) ^ n := by
    simp only [box, box1d, Fintype.card_piFinset_const, Int.card_Icc]
    have h1 : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
    rw [h1]
  exact hcard.trans (le_of_eq hbox_card)

set_option maxHeartbeats 800000 in
/-- **Step 8.4c (C2b helper)**: Every point `x` in `{x | ‖T₀(x - c₀)‖ ≤ (8/3) ρ}` lies in the
convex hull of `{p_l | l ∈ marks.verts Q}` for some polytope `Q ∈ marks.polytopes`, where
`p_l = chartQToX c₀ P₀ ρ (T₀ (marks.marks l))` and `q_l = chartQToY y₀ P₀ J_perp ρ (T₀ (marks.marks l))`
are pairwise equidistant on `marks.verts Q`. -/
lemma sawtooth_mark_bijective_cover {n N a' : ℕ} (hcodim : n < N)
    (R₀ h : ℝ) (_hh : 0 < h) (hh_le : h ≤ 1)
    (marks : SawtoothMarkData n N a' R₀ h)
    (P₀ : PolarData n N) (J_perp : Matrix (Fin N) (Fin (N - n)) ℝ)
    (hJp : J_perpᵀ * J_perp = 1) (hJJp : P₀.Jᵀ * J_perp = 0)
    (c₀ : EuclideanSpace ℝ (Fin n)) (y₀ : EuclideanSpace ℝ (Fin N))
    (ρ : ℝ) (hρ : 0 < ρ)
    (τ₀ η : ℝ) (hτ₀_nn : 0 ≤ τ₀) (_hτ₀_half : τ₀ ≤ 1 / 2) (hη_nn : 0 ≤ η)
    (hT_bound : ∀ v : Fin n → ℝ, dotProduct (P₀.T.mulVec v) (P₀.T.mulVec v) ≤ τ₀ ^ 2 * dotProduct v v)
    (T₀ : AffineQGroup n N) (hT₀ : T₀.Within η)
    (hτ_small : τ₀ ^ 2 * ((n : ℝ) + 1) ^ 2 ≤ 1 / 64)
    (hh_small : ((n : ℝ) + 1) * h ≤ 1 / 64)
    (hη_small : η * (Real.sqrt (N : ℝ) + 1) * (4 * ((n : ℝ) + 1) ^ 2 + 10) ≤ 1 / 64) :
    ∀ x : EuclideanSpace ℝ (Fin n),
      ‖WithLp.toLp 2 (P₀.T.mulVec (x - c₀).ofLp)‖ ≤ (8 / 3 : ℝ) * ρ →
      ∃ Q ∈ marks.polytopes,
        ∃ t : Fin marks.s → ℝ,
          (∀ l, 0 ≤ t l) ∧ (∀ l, l ∉ marks.verts Q → t l = 0) ∧ (∑ l, t l = 1) ∧
          x = ∑ l, t l • chartQToX c₀ P₀ ρ (T₀ (marks.marks l)) ∧
          ∀ l₁ ∈ marks.verts Q, ∀ l₂ ∈ marks.verts Q,
            ‖chartQToY y₀ P₀ J_perp ρ (T₀ (marks.marks l₁)) - chartQToY y₀ P₀ J_perp ρ (T₀ (marks.marks l₂))‖ =
            ‖chartQToX c₀ P₀ ρ (T₀ (marks.marks l₁)) - chartQToX c₀ P₀ ρ (T₀ (marks.marks l₂))‖ := by
  classical
  have hT_unit : IsUnit P₀.T := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv; by_contra hne
    have hpos := P₀.hT_pos (u - v) (sub_ne_zero.mpr hne)
    rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
  have hT_det := (Matrix.isUnit_iff_isUnit_det _).mp hT_unit
  have hT_mul_inv : P₀.T * P₀.T⁻¹ = 1 := Matrix.mul_nonsing_inv _ hT_det
  have hT_norm : ∀ v : Fin n → ℝ, ‖WithLp.toLp 2 (P₀.T.mulVec v)‖ ≤ τ₀ * ‖WithLp.toLp 2 v‖ := fun v ↦ by
    have hsq : ‖WithLp.toLp 2 (P₀.T.mulVec v)‖ ^ 2 ≤ (τ₀ * ‖WithLp.toLp 2 v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simpa [dotProduct, Real.norm_eq_abs, sq] using hT_bound v
    nlinarith [norm_nonneg (WithLp.toLp 2 (P₀.T.mulVec v)), mul_nonneg hτ₀_nn (norm_nonneg (WithLp.toLp 2 v))]
  have hT2_norm : ∀ v : Fin n → ℝ, ‖WithLp.toLp 2 ((P₀.T * P₀.T).mulVec v)‖ ≤ τ₀ ^ 2 * ‖WithLp.toLp 2 v‖ := fun v ↦ by
    rw [← Matrix.mulVec_mulVec]
    calc ‖WithLp.toLp 2 (P₀.T.mulVec (P₀.T.mulVec v))‖
        ≤ τ₀ * ‖WithLp.toLp 2 (P₀.T.mulVec v)‖ := hT_norm _
      _ ≤ τ₀ * (τ₀ * ‖WithLp.toLp 2 v‖) := mul_le_mul_of_nonneg_left (hT_norm v) hτ₀_nn
      _ = τ₀ ^ 2 * ‖WithLp.toLp 2 v‖ := by ring
  have hl2_le_pi : ∀ {d : ℕ} (hd : d ≤ N) (v : Fin d → ℝ),
      ‖WithLp.toLp 2 v‖ ≤ Real.sqrt (N : ℝ) * ‖v‖ := fun {d} hd v ↦ by
    have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ (Real.sqrt (N : ℝ) * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), EuclideanSpace.norm_sq_eq]
      calc ∑ k : Fin d, ‖v k‖ ^ 2
          ≤ ∑ _k : Fin d, ‖v‖ ^ 2 := Finset.sum_le_sum fun k _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v k) 2
        _ = (d : ℝ) * ‖v‖ ^ 2 := by simp
        _ ≤ (N : ℝ) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (sq_nonneg _)
    nlinarith [norm_nonneg (WithLp.toLp 2 v), mul_nonneg (Real.sqrt_nonneg (N : ℝ)) (norm_nonneg v)]
  have hpi_le_l2 : ∀ {d : ℕ} (v : Fin d → ℝ), ‖v‖ ≤ ‖WithLp.toLp 2 v‖ := fun v ↦ by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro k
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 v) k
  -- Define `Φ u = (T₀ (G_fold u)).1 + T² (T₀ (G_fold u)).2.1` and `ψ u = Φ u - u`.
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun u ↦
    let q := T₀ (marks.G_fold u.ofLp)
    WithLp.toLp 2 (q.1 + (P₀.T * P₀.T).mulVec q.2.1)
  let ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun u ↦ Φ u - u
  have hΦ_eq_X : ∀ u : EuclideanSpace ℝ (Fin n),
      WithLp.toLp 2 (ρ⁻¹ • P₀.T.mulVec (chartQToX c₀ P₀ ρ (T₀ (marks.G_fold u.ofLp)) - c₀).ofLp) = Φ u := fun u ↦ by
    ext r
    have hsub : (chartQToX c₀ P₀ ρ (T₀ (marks.G_fold u.ofLp)) - c₀).ofLp =
        ρ • P₀.T⁻¹.mulVec ((T₀ (marks.G_fold u.ofLp)).1 + (P₀.T * P₀.T).mulVec (T₀ (marks.G_fold u.ofLp)).2.1) := by
      ext k; simp [chartQToX]
    rw [hsub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hT_mul_inv, Matrix.one_mulVec]
    simp only [Φ, Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul]
  -- Bound `‖ψ u₁ - ψ u₂‖ ≤ (1 / 16) * ‖u₁ - u₂‖`.
  have hψ_lip : LipschitzWith (1 / 16 : NNReal) ψ := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro u₁ u₂
    let dq : QSpace n N := marks.G_fold u₁.ofLp - marks.G_fold u₂.ofLp
    have hTdiff : T₀ (marks.G_fold u₁.ofLp) - T₀ (marks.G_fold u₂.ofLp) = T₀.toEquiv.linear dq := by
      have h1 := T₀.toEquiv.map_vadd (marks.G_fold u₂.ofLp) dq
      have hadd : dq + marks.G_fold u₂.ofLp = marks.G_fold u₁.ofLp := by dsimp only [dq]; abel
      simp only [vadd_eq_add, hadd] at h1
      rw [h1]; abel
    have hdq1 : dq.1 = (u₁ - u₂).ofLp := by
      ext k; simp [dq, marks.hG_proj]
    have hlin_bound := T₀.within_linear hη_nn hT₀ dq
    have hdq_norm : qCompNorm dq ≤ (4 * ((n : ℝ) + 1) ^ 2 + 4) * ‖u₁ - u₂‖ := by
      have h1 : ‖dq.1‖ ≤ ‖u₁ - u₂‖ := by rw [hdq1]; exact hpi_le_l2 _
      have h2 : ‖dq.2.1‖ ≤ ((n : ℝ) + 1) ^ 2 * ‖u₁ - u₂‖ :=
        (hpi_le_l2 _).trans ((marks.hG_lip u₁.ofLp u₂.ofLp).1)
      have h3 : ‖dq.2.2‖ ≤ (2 * (n : ℝ) + 2) * ‖u₁ - u₂‖ :=
        (hpi_le_l2 _).trans ((marks.hG_lip u₁.ofLp u₂.ofLp).2)
      dsimp only [qCompNorm]
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [norm_nonneg (u₁ - u₂), sq_nonneg (n : ℝ)]
    have hlin_u : ‖WithLp.toLp 2 ((T₀.toEquiv.linear dq - dq).1)‖ ≤
        Real.sqrt (N : ℝ) * (η * qCompNorm dq) := by
      calc ‖WithLp.toLp 2 ((T₀.toEquiv.linear dq - dq).1)‖
          ≤ Real.sqrt (N : ℝ) * ‖(T₀.toEquiv.linear dq - dq).1‖ := hl2_le_pi hcodim.le _
        _ ≤ Real.sqrt (N : ℝ) * qCompNorm (T₀.toEquiv.linear dq - dq) := by
            apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
            dsimp only [qCompNorm]; linarith [norm_nonneg (T₀.toEquiv.linear dq - dq).2.1, norm_nonneg (T₀.toEquiv.linear dq - dq).2.2]
        _ ≤ Real.sqrt (N : ℝ) * (η * qCompNorm dq) := mul_le_mul_of_nonneg_left hlin_bound (Real.sqrt_nonneg _)
    have hlin_v : ‖WithLp.toLp 2 ((T₀.toEquiv.linear dq - dq).2.1)‖ ≤
        Real.sqrt (N : ℝ) * (η * qCompNorm dq) := by
      calc ‖WithLp.toLp 2 ((T₀.toEquiv.linear dq - dq).2.1)‖
          ≤ Real.sqrt (N : ℝ) * ‖(T₀.toEquiv.linear dq - dq).2.1‖ := hl2_le_pi hcodim.le _
        _ ≤ Real.sqrt (N : ℝ) * qCompNorm (T₀.toEquiv.linear dq - dq) := by
            apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
            dsimp only [qCompNorm]; linarith [norm_nonneg (T₀.toEquiv.linear dq - dq).1, norm_nonneg (T₀.toEquiv.linear dq - dq).2.2]
        _ ≤ Real.sqrt (N : ℝ) * (η * qCompNorm dq) := mul_le_mul_of_nonneg_left hlin_bound (Real.sqrt_nonneg _)
    have hψ_diff : (ψ u₁ - ψ u₂).ofLp =
        (T₀.toEquiv.linear dq - dq).1 + (P₀.T * P₀.T).mulVec ((T₀.toEquiv.linear dq - dq).2.1 + dq.2.1) := by
      have h1 : (T₀ (marks.G_fold u₁.ofLp)).1 - (T₀ (marks.G_fold u₂.ofLp)).1 - (u₁ - u₂).ofLp =
          (T₀.toEquiv.linear dq - dq).1 := by
        rw [← hdq1]; ext k
        have := congrFun (congrArg Prod.fst hTdiff) k
        simp only [Prod.fst_sub, Pi.sub_apply] at this ⊢; linarith
      have h2 : (T₀ (marks.G_fold u₁.ofLp)).2.1 - (T₀ (marks.G_fold u₂.ofLp)).2.1 =
          (T₀.toEquiv.linear dq - dq).2.1 + dq.2.1 := by
        ext k
        have := congrFun (congrArg (fun p : QSpace n N ↦ p.2.1) hTdiff) k
        simp only [Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, Pi.add_apply] at this ⊢; linarith
      ext k
      simp only [ψ, Φ, PiLp.sub_apply, Pi.add_apply]
      rw [← h2, Matrix.mulVec_sub]
      simp only [Pi.sub_apply]
      have h1k := congrFun h1 k
      simp only [Pi.sub_apply, PiLp.sub_apply] at h1k
      linarith
    have hnorm_ψ : ‖ψ u₁ - ψ u₂‖ ≤
        ‖WithLp.toLp 2 (T₀.toEquiv.linear dq - dq).1‖ +
        τ₀ ^ 2 * (‖WithLp.toLp 2 (T₀.toEquiv.linear dq - dq).2.1‖ + ‖WithLp.toLp 2 dq.2.1‖) := by
      have h1 : ‖ψ u₁ - ψ u₂‖ = ‖WithLp.toLp 2 (ψ u₁ - ψ u₂).ofLp‖ := rfl
      rw [h1, hψ_diff]
      have ht1 := l2_norm_add_le (T₀.toEquiv.linear dq - dq).1
        ((P₀.T * P₀.T).mulVec ((T₀.toEquiv.linear dq - dq).2.1 + dq.2.1))
      have ht2 := hT2_norm ((T₀.toEquiv.linear dq - dq).2.1 + dq.2.1)
      have ht3 := l2_norm_add_le (T₀.toEquiv.linear dq - dq).2.1 dq.2.1
      nlinarith [sq_nonneg τ₀]
    have hη_term : Real.sqrt (N : ℝ) * (η * qCompNorm dq) ≤ (1 / 64 : ℝ) * ‖u₁ - u₂‖ := by
      have h1 : Real.sqrt (N : ℝ) * (η * qCompNorm dq) ≤
          (η * (Real.sqrt (N : ℝ) + 1) * (4 * ((n : ℝ) + 1) ^ 2 + 10)) * ‖u₁ - u₂‖ := by
        have ha : Real.sqrt (N : ℝ) ≤ Real.sqrt (N : ℝ) + 1 := by linarith
        have hb : qCompNorm dq ≤ (4 * ((n : ℝ) + 1) ^ 2 + 10) * ‖u₁ - u₂‖ :=
          hdq_norm.trans (by nlinarith [norm_nonneg (u₁ - u₂)])
        calc Real.sqrt (N : ℝ) * (η * qCompNorm dq)
            ≤ (Real.sqrt (N : ℝ) + 1) * (η * ((4 * ((n : ℝ) + 1) ^ 2 + 10) * ‖u₁ - u₂‖)) :=
              mul_le_mul ha (mul_le_mul_of_nonneg_left hb hη_nn) (mul_nonneg hη_nn (qCompNorm_nonneg _)) (by positivity)
          _ = (η * (Real.sqrt (N : ℝ) + 1) * (4 * ((n : ℝ) + 1) ^ 2 + 10)) * ‖u₁ - u₂‖ := by ring
      exact h1.trans (mul_le_mul_of_nonneg_right hη_small (norm_nonneg _))
    have hτ_term : τ₀ ^ 2 * ‖WithLp.toLp 2 dq.2.1‖ ≤ (1 / 64 : ℝ) * ‖u₁ - u₂‖ := by
      have h1 : ‖WithLp.toLp 2 dq.2.1‖ ≤ ((n : ℝ) + 1) ^ 2 * ‖u₁ - u₂‖ := (marks.hG_lip u₁.ofLp u₂.ofLp).1
      calc τ₀ ^ 2 * ‖WithLp.toLp 2 dq.2.1‖
          ≤ τ₀ ^ 2 * (((n : ℝ) + 1) ^ 2 * ‖u₁ - u₂‖) := mul_le_mul_of_nonneg_left h1 (sq_nonneg τ₀)
        _ = (τ₀ ^ 2 * ((n : ℝ) + 1) ^ 2) * ‖u₁ - u₂‖ := by ring
        _ ≤ (1 / 64 : ℝ) * ‖u₁ - u₂‖ := mul_le_mul_of_nonneg_right hτ_small (norm_nonneg _)
    have hτ2_le : τ₀ ^ 2 ≤ 1 / 4 := by nlinarith
    have hfinal : ‖ψ u₁ - ψ u₂‖ ≤ (1 / 16 : ℝ) * ‖u₁ - u₂‖ := by
      nlinarith [norm_nonneg (u₁ - u₂), norm_nonneg (WithLp.toLp 2 (T₀.toEquiv.linear dq - dq).2.1)]
    simpa [NNReal.coe_div] using hfinal
  -- Bound `‖ψ 0‖ ≤ 1 / 16`.
  have hψ0_le : ‖ψ 0‖ ≤ 1 / 16 := by
    let q0 : QSpace n N := marks.G_fold 0
    have hq0_1 : q0.1 = 0 := marks.hG_proj 0
    have hq0_norm : qCompNorm q0 ≤ 2 := by
      dsimp only [qCompNorm]
      have h1 : ‖q0.1‖ = 0 := by rw [hq0_1, norm_zero]
      have h2 : ‖q0.2.1‖ ≤ 1 := (hpi_le_l2 _).trans (marks.hG_zero.1.trans (by linarith))
      have h3 : ‖q0.2.2‖ ≤ 1 := (hpi_le_l2 _).trans (marks.hG_zero.2.trans hh_le)
      linarith
    have hT0_q0 := (AffineQGroup.within_iff_qCompNorm T₀ η).mp hT₀ q0
    have hψ0_eq : (ψ 0).ofLp = (T₀ q0 - q0).1 + (P₀.T * P₀.T).mulVec ((T₀ q0 - q0).2.1 + q0.2.1) := by
      ext k
      simp only [ψ, Φ, sub_zero, WithLp.ofLp_zero, q0, hq0_1, Prod.fst_sub, Prod.snd_sub,
        Matrix.mulVec_add, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply]
      ring
    have h1 : ‖ψ 0‖ ≤ ‖WithLp.toLp 2 (T₀ q0 - q0).1‖ +
        τ₀ ^ 2 * (‖WithLp.toLp 2 (T₀ q0 - q0).2.1‖ + ‖WithLp.toLp 2 q0.2.1‖) := by
      have heq : ‖ψ 0‖ = ‖WithLp.toLp 2 (ψ 0).ofLp‖ := rfl
      rw [heq, hψ0_eq]
      have ht1 := l2_norm_add_le (T₀ q0 - q0).1 ((P₀.T * P₀.T).mulVec ((T₀ q0 - q0).2.1 + q0.2.1))
      have ht2 := hT2_norm ((T₀ q0 - q0).2.1 + q0.2.1)
      have ht3 := l2_norm_add_le (T₀ q0 - q0).2.1 q0.2.1
      nlinarith [sq_nonneg τ₀]
    have h1q0_nn : 0 ≤ η * (1 + qCompNorm q0) := mul_nonneg hη_nn (by linarith [qCompNorm_nonneg q0])
    have hd1 : ‖WithLp.toLp 2 (T₀ q0 - q0).1‖ ≤ 1 / 64 := by
      calc ‖WithLp.toLp 2 (T₀ q0 - q0).1‖
          ≤ Real.sqrt (N : ℝ) * ‖(T₀ q0 - q0).1‖ := hl2_le_pi hcodim.le _
        _ ≤ Real.sqrt (N : ℝ) * (η * (1 + qCompNorm q0)) := by
            apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
            exact (by dsimp only [qCompNorm]; linarith [norm_nonneg (T₀ q0 - q0).2.1, norm_nonneg (T₀ q0 - q0).2.2] :
              ‖(T₀ q0 - q0).1‖ ≤ qCompNorm (T₀ q0 - q0)).trans hT0_q0
        _ ≤ η * (Real.sqrt (N : ℝ) + 1) * (4 * ((n : ℝ) + 1) ^ 2 + 10) := by
            have h1' : 1 + qCompNorm q0 ≤ 4 * ((n : ℝ) + 1) ^ 2 + 10 := by nlinarith [sq_nonneg ((n : ℝ) + 1)]
            have h2' : Real.sqrt (N : ℝ) ≤ Real.sqrt (N : ℝ) + 1 := by linarith
            calc Real.sqrt (N : ℝ) * (η * (1 + qCompNorm q0))
                ≤ (Real.sqrt (N : ℝ) + 1) * (η * (4 * ((n : ℝ) + 1) ^ 2 + 10)) :=
                  mul_le_mul h2' (mul_le_mul_of_nonneg_left h1' hη_nn) h1q0_nn (by positivity)
              _ = η * (Real.sqrt (N : ℝ) + 1) * (4 * ((n : ℝ) + 1) ^ 2 + 10) := by ring
        _ ≤ 1 / 64 := hη_small
    have hd2 : ‖WithLp.toLp 2 (T₀ q0 - q0).2.1‖ ≤ 1 / 64 := by
      calc ‖WithLp.toLp 2 (T₀ q0 - q0).2.1‖
          ≤ Real.sqrt (N : ℝ) * ‖(T₀ q0 - q0).2.1‖ := hl2_le_pi hcodim.le _
        _ ≤ Real.sqrt (N : ℝ) * (η * (1 + qCompNorm q0)) := by
            apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
            exact (by dsimp only [qCompNorm]; linarith [norm_nonneg (T₀ q0 - q0).1, norm_nonneg (T₀ q0 - q0).2.2] :
              ‖(T₀ q0 - q0).2.1‖ ≤ qCompNorm (T₀ q0 - q0)).trans hT0_q0
        _ ≤ η * (Real.sqrt (N : ℝ) + 1) * (4 * ((n : ℝ) + 1) ^ 2 + 10) := by
            have h1' : 1 + qCompNorm q0 ≤ 4 * ((n : ℝ) + 1) ^ 2 + 10 := by nlinarith [sq_nonneg ((n : ℝ) + 1)]
            have h2' : Real.sqrt (N : ℝ) ≤ Real.sqrt (N : ℝ) + 1 := by linarith
            calc Real.sqrt (N : ℝ) * (η * (1 + qCompNorm q0))
                ≤ (Real.sqrt (N : ℝ) + 1) * (η * (4 * ((n : ℝ) + 1) ^ 2 + 10)) :=
                  mul_le_mul h2' (mul_le_mul_of_nonneg_left h1' hη_nn) h1q0_nn (by positivity)
              _ = η * (Real.sqrt (N : ℝ) + 1) * (4 * ((n : ℝ) + 1) ^ 2 + 10) := by ring
        _ ≤ 1 / 64 := hη_small
    have hd3 : ‖WithLp.toLp 2 q0.2.1‖ ≤ 1 / 64 := marks.hG_zero.1.trans hh_small
    have hτ2_le : τ₀ ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 (T₀ q0 - q0).2.1), norm_nonneg (WithLp.toLp 2 q0.2.1)]
  -- Solve `Φ u = ρ⁻¹ T (x - c₀)` via Banach fixed point for `u ↦ y - ψ u`.
  intro x hx
  let y_rhs : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (ρ⁻¹ • P₀.T.mulVec (x - c₀).ofLp)
  have hy_norm : ‖y_rhs‖ ≤ 8 / 3 := by
    dsimp only [y_rhs]
    rw [l2_norm_smul, abs_of_pos (inv_pos.mpr hρ), inv_mul_le_iff₀ hρ]
    linarith
  have hcontr : ContractingWith (1 / 16 : NNReal) (fun u ↦ y_rhs - ψ u) := by
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro u₁ u₂
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
    exact (lipschitzWith_iff_norm_sub_le.mp hψ_lip) u₁ u₂
  let u := hcontr.fixedPoint (fun u ↦ y_rhs - ψ u)
  have hu_fix : y_rhs - ψ u = u := hcontr.fixedPoint_isFixedPt
  have hΦu : Φ u = y_rhs := by
    have h1 : y_rhs - (Φ u - u) = u := hu_fix
    calc Φ u = y_rhs - (y_rhs - (Φ u - u)) + u := by abel
      _ = y_rhs - u + u := by rw [h1]
      _ = y_rhs := by abel
  -- Show `‖u‖ ≤ 3`, so `u.ofLp ∈ [-3, 3]^n`.
  have hu_norm : ‖u‖ ≤ 3 := by
    have h1 := (lipschitzWith_iff_norm_sub_le.mp hψ_lip) u 0
    rw [sub_zero] at h1
    have hψu : ‖ψ u‖ ≤ (1 / 16 : ℝ) * ‖u‖ + ‖ψ 0‖ := by
      have ht := norm_add_le (ψ u - ψ 0) (ψ 0)
      rw [sub_add_cancel] at ht
      have h1' : ‖ψ u - ψ 0‖ ≤ (1 / 16 : ℝ) * ‖u‖ := by
        simpa [NNReal.coe_div] using h1
      linarith
    have htri : ‖u‖ ≤ ‖y_rhs‖ + ‖ψ u‖ :=
      (congrArg norm hu_fix.symm).le.trans (norm_sub_le y_rhs (ψ u))
    linarith
  have hu_box : u.ofLp ∈ {v : Fin n → ℝ | ∀ k : Fin n, |v k| ≤ 3} := fun k ↦ by
    have hk : |u.ofLp k| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u k
    exact hk.trans hu_norm
  obtain ⟨Q, hQ, huQ⟩ := Set.mem_iUnion₂.mp (marks.hpoly_cover hu_box)
  -- Express `u.ofLp` as a convex combination of `{(marks.marks l).1 | l ∈ marks.verts Q}`.
  have hu_hull : u.ofLp ∈ convexHull ℝ {v : Fin n → ℝ | ∃ l ∈ marks.verts Q, (marks.marks l).1 = v} := by
    rwa [← marks.hverts_hull Q hQ]
  let S_comb : Set (Fin n → ℝ) :=
    {v | ∃ t : Fin marks.s → ℝ, (∀ l, 0 ≤ t l) ∧ (∀ l, l ∉ marks.verts Q → t l = 0) ∧
      ∑ l, t l = 1 ∧ v = ∑ l, t l • (marks.marks l).1}
  have hS_conv : Convex ℝ S_comb := by
    rintro v₁ ⟨t₁, ht10, ht1s, ht1sum, rfl⟩ v₂ ⟨t₂, ht20, ht2s, ht2sum, rfl⟩ a b ha hb hab
    refine ⟨fun l ↦ a * t₁ l + b * t₂ l, fun l ↦ add_nonneg (mul_nonneg ha (ht10 l)) (mul_nonneg hb (ht20 l)),
      fun l hl ↦ by simp [ht1s l hl, ht2s l hl], ?_, ?_⟩
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ht1sum, ht2sum, mul_one, hab]
    · simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
  have hS_sub : {v : Fin n → ℝ | ∃ l ∈ marks.verts Q, (marks.marks l).1 = v} ⊆ S_comb := by
    rintro v ⟨l₀, hl₀, rfl⟩
    refine ⟨fun l ↦ if l = l₀ then 1 else 0, fun l ↦ by dsimp only; split_ifs <;> norm_num,
      fun l hl ↦ by dsimp only; rw [ite_eq_right]; exact fun h ↦ hl (h ▸ hl₀), by simp, by simp⟩
  obtain ⟨t, ht0, htsupp, ht1, hu_comb⟩ := convexHull_min hS_sub hS_conv hu_hull
  -- Map `u ↦ chartQToX c₀ P₀ ρ (T₀ (marks.G_fold u))` is affine on `Q`!
  let G_Q := marks.pieceGraph Q
  let affX : (Fin n → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun v ↦ chartQToX c₀ P₀ ρ (T₀ (v, G_Q.B.mulVec v + G_Q.b, G_Q.Z.mulVec v + G_Q.e))
      linear :=
        { toFun := fun v ↦
            let q := T₀.toEquiv.linear (v, G_Q.B.mulVec v, G_Q.Z.mulVec v)
            ρ • WithLp.toLp 2 (P₀.T⁻¹.mulVec (q.1 + (P₀.T * P₀.T).mulVec q.2.1))
          map_add' := fun v₁ v₂ ↦ by
            have harg : ((v₁ + v₂, G_Q.B.mulVec (v₁ + v₂), G_Q.Z.mulVec (v₁ + v₂)) : QSpace n N) =
                (v₁, G_Q.B.mulVec v₁, G_Q.Z.mulVec v₁) + (v₂, G_Q.B.mulVec v₂, G_Q.Z.mulVec v₂) := by
              refine Prod.ext rfl (Prod.ext ?_ ?_)
              · exact Matrix.mulVec_add G_Q.B v₁ v₂
              · exact Matrix.mulVec_add G_Q.Z v₁ v₂
            rw [harg, map_add]
            ext k; simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, Pi.add_apply,
              PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          map_smul' := fun c v ↦ by
            have harg : ((c • v, G_Q.B.mulVec (c • v), G_Q.Z.mulVec (c • v)) : QSpace n N) =
                c • (v, G_Q.B.mulVec v, G_Q.Z.mulVec v) := by
              refine Prod.ext rfl (Prod.ext ?_ ?_)
              · exact Matrix.mulVec_smul G_Q.B c v
              · exact Matrix.mulVec_smul G_Q.Z c v
            rw [harg, map_smul]
            ext k; simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_add, Matrix.mulVec_smul,
              Pi.add_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      map_vadd' := fun v d ↦ by
        have harg : ((d + v, G_Q.B.mulVec (d + v) + G_Q.b, G_Q.Z.mulVec (d + v) + G_Q.e) : QSpace n N) =
            (d, G_Q.B.mulVec d, G_Q.Z.mulVec d) + (v, G_Q.B.mulVec v + G_Q.b, G_Q.Z.mulVec v + G_Q.e) := by
          refine Prod.ext rfl (Prod.ext ?_ ?_)
          · change G_Q.B.mulVec (d + v) + G_Q.b = G_Q.B.mulVec d + (G_Q.B.mulVec v + G_Q.b)
            rw [Matrix.mulVec_add]; abel
          · change G_Q.Z.mulVec (d + v) + G_Q.e = G_Q.Z.mulVec d + (G_Q.Z.mulVec v + G_Q.e)
            rw [Matrix.mulVec_add]; abel
        have hT := T₀.toEquiv.map_vadd (v, G_Q.B.mulVec v + G_Q.b, G_Q.Z.mulVec v + G_Q.e)
          (d, G_Q.B.mulVec d, G_Q.Z.mulVec d)
        simp only [vadd_eq_add] at hT ⊢
        change chartQToX c₀ P₀ ρ (T₀ (d + v, G_Q.B.mulVec (d + v) + G_Q.b, G_Q.Z.mulVec (d + v) + G_Q.e)) = _
        rw [harg, hT]
        ext k; simp only [chartQToX, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
          Matrix.mulVec_add, Pi.add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring }
  have hx_from_u : x = chartQToX c₀ P₀ ρ (T₀ (marks.G_fold u.ofLp)) := by
    have h1 := hΦ_eq_X u
    rw [hΦu] at h1
    have h2 : P₀.T.mulVec (chartQToX c₀ P₀ ρ (T₀ (marks.G_fold u.ofLp)) - c₀).ofLp =
        P₀.T.mulVec (x - c₀).ofLp := by
      ext k
      have h1k := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ ρ * w.ofLp k) h1
      dsimp only [y_rhs] at h1k
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul] at h1k
      exact h1k
    have h3 : (chartQToX c₀ P₀ ρ (T₀ (marks.G_fold u.ofLp)) - c₀).ofLp = (x - c₀).ofLp := by
      have hinv := congrArg (P₀.T⁻¹.mulVec) h2
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hT_det,
        Matrix.one_mulVec, Matrix.one_mulVec] at hinv
    ext k
    have h3k := congrFun h3 k
    simp only [PiLp.sub_apply] at h3k; linarith
  have hx_comb : x = ∑ l, t l • chartQToX c₀ P₀ ρ (T₀ (marks.marks l)) := by
    have haff_lin : ∀ v : Fin n → ℝ, affX v = affX.linear v + affX 0 := fun v ↦ by
      have h := affX.map_vadd (0 : Fin n → ℝ) v
      simpa [vadd_eq_add] using h
    have haff_cm : affX u.ofLp = ∑ l, t l • affX (marks.marks l).1 := by
      rw [hu_comb, haff_lin, map_sum]
      calc (∑ l, affX.linear (t l • (marks.marks l).1)) + affX 0
          = (∑ l, t l • affX.linear (marks.marks l).1) + (∑ l, t l) • affX 0 := by
            simp only [map_smul, ht1, one_smul]
        _ = ∑ l, t l • (affX.linear (marks.marks l).1 + affX 0) := by
            rw [Finset.sum_smul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun l _ ↦ (smul_add _ _ _).symm
        _ = ∑ l, t l • affX (marks.marks l).1 :=
            Finset.sum_congr rfl fun l _ ↦ by rw [← haff_lin]
    have haff_u : affX u.ofLp = x := by
      rw [hx_from_u]
      change chartQToX c₀ P₀ ρ (T₀ (u.ofLp, G_Q.B.mulVec u.ofLp + G_Q.b, G_Q.Z.mulVec u.ofLp + G_Q.e)) = _
      rw [← marks.hG_piece Q hQ u.ofLp huQ]
    rw [haff_u] at haff_cm
    rw [haff_cm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : l ∈ marks.verts Q
    · congr 1
      have hml_mem : (marks.marks l).1 ∈ Q := by
        rw [marks.hverts_hull Q hQ]
        exact subset_convexHull ℝ _ ⟨l, hl, rfl⟩
      have hpiece := marks.hG_piece Q hQ (marks.marks l).1 hml_mem
      rw [marks.hG_verts Q hQ l hl] at hpiece
      change chartQToX c₀ P₀ ρ (T₀ ((marks.marks l).1, G_Q.B.mulVec (marks.marks l).1 + G_Q.b,
        G_Q.Z.mulVec (marks.marks l).1 + G_Q.e)) = _
      rw [← hpiece]
    · simp [htsupp l hl]
  refine ⟨Q, hQ, t, ht0, htsupp, ht1, hx_comb, fun l₁ hl₁ l₂ hl₂ ↦ ?_⟩
  have hQ0 : QForm (T₀ (marks.marks l₁) - T₀ (marks.marks l₂)) = 0 := by
    rw [T₀.map_QForm]
    have h1 : (marks.marks l₁).1 ∈ Q := by rw [marks.hverts_hull Q hQ]; exact subset_convexHull ℝ _ ⟨l₁, hl₁, rfl⟩
    have h2 : (marks.marks l₂).1 ∈ Q := by rw [marks.hverts_hull Q hQ]; exact subset_convexHull ℝ _ ⟨l₂, hl₂, rfl⟩
    have hp1 := marks.hG_piece Q hQ (marks.marks l₁).1 h1
    have hp2 := marks.hG_piece Q hQ (marks.marks l₂).1 h2
    rw [marks.hG_verts Q hQ l₁ hl₁] at hp1
    rw [marks.hG_verts Q hQ l₂ hl₂] at hp2
    rw [hp1, hp2]
    let d := (marks.marks l₁).1 - (marks.marks l₂).1
    have hsub : (((marks.marks l₁).1, G_Q.B.mulVec (marks.marks l₁).1 + G_Q.b, G_Q.Z.mulVec (marks.marks l₁).1 + G_Q.e) : QSpace n N) -
        ((marks.marks l₂).1, G_Q.B.mulVec (marks.marks l₂).1 + G_Q.b, G_Q.Z.mulVec (marks.marks l₂).1 + G_Q.e) =
        (d, G_Q.B.mulVec d, G_Q.Z.mulVec d) := by
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · change (G_Q.B.mulVec (marks.marks l₁).1 + G_Q.b) - (G_Q.B.mulVec (marks.marks l₂).1 + G_Q.b) = G_Q.B.mulVec d
        rw [add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]
      · change (G_Q.Z.mulVec (marks.marks l₁).1 + G_Q.e) - (G_Q.Z.mulVec (marks.marks l₂).1 + G_Q.e) = G_Q.Z.mulVec d
        rw [add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]
    rw [hsub]
    dsimp only [QForm]
    have hsym := G_Q.hnull
    have hquad := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ dotProduct d (M.mulVec d)) hsym
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at hquad
    have htr : dotProduct d (G_Q.Bᵀ.mulVec d) = dotProduct d (G_Q.B.mulVec d) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    have hz : dotProduct d ((G_Q.Zᵀ * G_Q.Z).mulVec d) = dotProduct (G_Q.Z.mulVec d) (G_Q.Z.mulVec d) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [htr, hz] at hquad
    linarith
  have hdist := chartQToPhys_dist_sq c₀ y₀ P₀ J_perp hJp hJJp ρ (T₀ (marks.marks l₁)) (T₀ (marks.marks l₂))
  rw [hQ0, mul_zero] at hdist
  have hsq : ‖chartQToY y₀ P₀ J_perp ρ (T₀ (marks.marks l₁)) - chartQToY y₀ P₀ J_perp ρ (T₀ (marks.marks l₂))‖ ^ 2 =
      ‖chartQToX c₀ P₀ ρ (T₀ (marks.marks l₁)) - chartQToX c₀ P₀ ρ (T₀ (marks.marks l₂))‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (chartQToY y₀ P₀ J_perp ρ (T₀ (marks.marks l₁)) - chartQToY y₀ P₀ J_perp ρ (T₀ (marks.marks l₂))),
    norm_nonneg (chartQToX c₀ P₀ ρ (T₀ (marks.marks l₁)) - chartQToX c₀ P₀ ρ (T₀ (marks.marks l₂)))]

lemma applyCorrections_append_singleton {n N s : ℕ} (pts : Fin s → QSpace n N)
    (sub : List (Fin s)) (l : Fin s) (P₀ : AffineSubspace ℝ (QSpace n N)) :
    applyCorrections pts (sub ++ [l]) P₀ = correctNullPlane (pts l) (applyCorrections pts sub P₀) := by
  induction sub generalizing P₀ with
  | nil => rfl
  | cons a rest ih => simp only [List.cons_append, applyCorrections, ih]

section
open scoped Classical

/-- Canonical sequential application of local one-point corrections along a list `L` of marks.
Depends ONLY on `(D_loc, p_x, q_y, L, U)` — completely independent of chart `i`! -/
noncomputable def applyMarkList {n N s : ℕ}
    (D_loc : Fin s → Set (EuclideanSpace ℝ (Fin n)))
    (p_x : Fin s → EuclideanSpace ℝ (Fin n))
    (q_y : Fin s → EuclideanSpace ℝ (Fin N))
    (L : List (Fin s)) (U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N) :=
  L.foldl (fun U_acc l x ↦ if x ∈ D_loc l then canonicalLocalCorr (D_loc l) (p_x l) (q_y l) U_acc x else U_acc x) U

lemma applyMarkList_nil {n N s : ℕ}
    (D_loc : Fin s → Set (EuclideanSpace ℝ (Fin n)))
    (p_x : Fin s → EuclideanSpace ℝ (Fin n))
    (q_y : Fin s → EuclideanSpace ℝ (Fin N))
    (U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) :
    applyMarkList D_loc p_x q_y [] U = U := rfl

lemma applyMarkList_append {n N s : ℕ}
    (D_loc : Fin s → Set (EuclideanSpace ℝ (Fin n)))
    (p_x : Fin s → EuclideanSpace ℝ (Fin n))
    (q_y : Fin s → EuclideanSpace ℝ (Fin N))
    (L₁ L₂ : List (Fin s)) (U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) :
    applyMarkList D_loc p_x q_y (L₁ ++ L₂) U =
      applyMarkList D_loc p_x q_y L₂ (applyMarkList D_loc p_x q_y L₁ U) :=
  List.foldl_append

lemma applyMarkList_outside {n N s : ℕ}
    (D_loc : Fin s → Set (EuclideanSpace ℝ (Fin n)))
    (p_x : Fin s → EuclideanSpace ℝ (Fin n))
    (q_y : Fin s → EuclideanSpace ℝ (Fin N))
    (L : List (Fin s)) (U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin n)) (hx : ∀ l ∈ L, x ∉ D_loc l) :
    applyMarkList D_loc p_x q_y L U x = U x := by
  induction L generalizing U with
  | nil => rfl
  | cons l rest ih =>
    change applyMarkList D_loc p_x q_y rest
      (fun y ↦ if y ∈ D_loc l then canonicalLocalCorr (D_loc l) (p_x l) (q_y l) U y else U y) x = U x
    rw [ih _ (fun l' hl' ↦ hx l' (List.mem_cons_of_mem l hl'))]
    rw [ite_eq_right (hx l (List.mem_cons_self))]

/-- On any list `L` whose `D_loc l` balls are pairwise disjoint, `applyMarkList` updates each
`D_loc l₀` independently using the initial `U` on `D_loc l₀`. Hence if `U₁ = U₂` on `S` and
every `D_loc l` containing `x` lies inside `S`, then `applyMarkList L U₁ x = applyMarkList L U₂ x`. -/
lemma applyMarkList_disjoint_eq {n N s : ℕ}
    (D_loc : Fin s → Set (EuclideanSpace ℝ (Fin n)))
    (p_x : Fin s → EuclideanSpace ℝ (Fin n))
    (q_y : Fin s → EuclideanSpace ℝ (Fin N))
    (L : List (Fin s)) (hnd : L.Nodup)
    (hdisj : ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ ≠ l₂ → Disjoint (D_loc l₁) (D_loc l₂))
    (U₁ U₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (S : Set (EuclideanSpace ℝ (Fin n))) (heq : Set.EqOn U₁ U₂ S)
    (x : EuclideanSpace ℝ (Fin n)) (hxS : x ∈ S)
    (hD_in_S : ∀ l ∈ L, x ∈ D_loc l → D_loc l ⊆ S) :
    applyMarkList D_loc p_x q_y L U₁ x = applyMarkList D_loc p_x q_y L U₂ x := by
  have hsingle : ∀ (U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (l₀ : Fin s),
      l₀ ∈ L → x ∈ D_loc l₀ →
      applyMarkList D_loc p_x q_y L U x = canonicalLocalCorr (D_loc l₀) (p_x l₀) (q_y l₀) U x := by
    intro U l₀ hl₀ hx₀
    induction L generalizing U with
    | nil => cases hl₀
    | cons l rest ih =>
      rw [List.nodup_cons] at hnd
      have hdisj_rest : ∀ l₁ ∈ rest, ∀ l₂ ∈ rest, l₁ ≠ l₂ → Disjoint (D_loc l₁) (D_loc l₂) :=
        fun l₁ h1 l₂ h2 hne ↦ hdisj l₁ (List.mem_cons_of_mem l h1) l₂ (List.mem_cons_of_mem l h2) hne
      let U' := fun y ↦ if y ∈ D_loc l then canonicalLocalCorr (D_loc l) (p_x l) (q_y l) U y else U y
      change applyMarkList D_loc p_x q_y rest U' x = _
      rcases List.mem_cons.mp hl₀ with rfl | hl₀_rest
      · have hnot : ∀ l' ∈ rest, x ∉ D_loc l' := fun l' hl' hxl' ↦ by
          have hne : l₀ ≠ l' := fun h ↦ hnd.1 (h ▸ hl')
          exact Set.disjoint_left.mp (hdisj l₀ List.mem_cons_self l' (List.mem_cons_of_mem l₀ hl') hne) hx₀ hxl'
        rw [applyMarkList_outside D_loc p_x q_y rest U' x hnot]
        dsimp only [U']; rw [ite_eq_left hx₀]
      · rw [ih hnd.2 hdisj_rest (fun l' hl' ↦ hD_in_S l' (List.mem_cons_of_mem l hl')) U' hl₀_rest]
        have hne : l ≠ l₀ := fun h ↦ hnd.1 (h ▸ hl₀_rest)
        have hdisj_l : Disjoint (D_loc l) (D_loc l₀) :=
          hdisj l List.mem_cons_self l₀ (List.mem_cons_of_mem l hl₀_rest) hne
        have heq_D : Set.EqOn U' U (D_loc l₀) := fun y hy ↦ by
          dsimp only [U']; rw [ite_eq_right (Set.disjoint_right.mp hdisj_l hy)]
        exact congrFun (canonicalLocalCorr_eq_of_eqOn (D_loc l₀) (p_x l₀) (q_y l₀) U' U heq_D) x
  by_cases hex : ∃ l₀ ∈ L, x ∈ D_loc l₀
  · obtain ⟨l₀, hl₀, hx₀⟩ := hex
    rw [hsingle U₁ l₀ hl₀ hx₀, hsingle U₂ l₀ hl₀ hx₀]
    exact congrFun (canonicalLocalCorr_eq_of_eqOn (D_loc l₀) (p_x l₀) (q_y l₀) U₁ U₂
      (heq.mono (hD_in_S l₀ hl₀ hx₀))) x
  · push Not at hex
    rw [applyMarkList_outside D_loc p_x q_y L U₁ x hex,
      applyMarkList_outside D_loc p_x q_y L U₂ x hex]
    exact heq hxS

set_option maxHeartbeats 1200000 in
/-- **Step 8.4c (C2b)**: Sequential application of `one_point_correction_chart_step` along a
`Nodup` list `L : List (Fin s)` of mutually short marks on a single chart `B_i`.
Produces `U_out = applyMarkList D_loc p_x q_y L U_in` together with its finite closed convex
`NullGraph` cover indexed by `Fin (k_in * 2 ^ L.length)` whose graphs are all drawn from
`G_lookup p sub hsub` (`sub.Sublist L`). -/
lemma mark_list_correction_step {n N s k_in : ℕ} (hn_pos : 0 < n) (hcodim : n < N)
    (b' h R₀ : ℝ) (hb' : 0 < b') (hh : 0 < h) (hR₀_bound : 80 * (n : ℝ) + 62 ≤ R₀)
    (P₀ : PolarData n N) (J_perp : Matrix (Fin N) (Fin (N - n)) ℝ)
    (hJp : J_perpᵀ * J_perp = 1) (hJJp : P₀.Jᵀ * J_perp = 0) (hJpJ : J_perpᵀ * P₀.J = 0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (y₀ : EuclideanSpace ℝ (Fin N))
    (ρ : ℝ) (hρ : 0 < ρ)
    (τ₀ : ℝ) (hτ₀_nn : 0 ≤ τ₀) (hτ₀_half : τ₀ ≤ 1 / 2)
    (hT_bound : ∀ v : Fin n → ℝ, dotProduct (P₀.T.mulVec v) (P₀.T.mulVec v) ≤ τ₀ ^ 2 * dotProduct v v)
    (a_pt : Fin s → QSpace n N)
    (ha_short : ∀ l₁ l₂ : Fin s, 0 ≤ QForm (a_pt l₁ - a_pt l₂))
    (ha_tube : ∀ l : Fin s,
      ‖WithLp.toLp 2 ((a_pt l).2.1 - (1 / 2 : ℝ) • (a_pt l).1)‖ ≤ (8 * (n : ℝ) + 6) * h ∧
      ‖WithLp.toLp 2 (a_pt l).2.2‖ ≤ (8 * (n : ℝ) + 6) * h)
    (B_i : Set (EuclideanSpace ℝ (Fin n)))
    (hB_i_def : B_i = {x | ‖WithLp.toLp 2 (P₀.T.mulVec (x - x₀).ofLp)‖ ≤ 20 * b' * ρ})
    (D_loc : Fin s → Set (EuclideanSpace ℝ (Fin n)))
    (hD_comp : ∀ l, IsCompact (D_loc l)) (hD_conv : ∀ l, Convex ℝ (D_loc l))
    (hD_sub : ∀ l, D_loc l ⊆ B_i)
    (hp_D : ∀ l, chartQToX x₀ P₀ ρ (a_pt l) ∈ D_loc l)
    (hD_nontriv : ∀ l, ∃ x ∈ D_loc l, x ≠ chartQToX x₀ P₀ ρ (a_pt l))
    (hD_far : ∀ l, ∀ x ∈ B_i, x ∉ interior (D_loc l) →
      R₀ * h * ρ ≤ ‖WithLp.toLp 2 (P₀.T.mulVec (x - chartQToX x₀ P₀ ρ (a_pt l)).ofLp)‖)
    (U_in : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (Q_in : Fin k_in → Set (EuclideanSpace ℝ (Fin n)))
    (G_in : Fin k_in → NullGraph n N)
    (G_lookup : Fin k_in → (sub : List (Fin s)) → sub.Nodup → NullGraph n N)
    (K_out : ℝ) (hKout : 0 ≤ K_out) (hsmall_T_out : τ₀ ^ 2 * K_out ≤ 1 / 2)
    (hGlookup_eq : ∀ p sub hsub,
      (G_lookup p sub hsub).toAffineSubspace = applyCorrections a_pt sub (G_in p).toAffineSubspace)
    (hGlookup_op : ∀ p sub hsub v,
      dotProduct ((G_lookup p sub hsub).B.mulVec v) ((G_lookup p sub hsub).B.mulVec v) ≤ K_out ^ 2 * dotProduct v v)
    (_hG_in_op : ∀ p v, dotProduct ((G_in p).B.mulVec v) ((G_in p).B.mulVec v) ≤ K_out ^ 2 * dotProduct v v)
    (hU_lip : ∀ x ∈ B_i, ∀ y ∈ B_i, ‖U_in x - U_in y‖ ≤ ‖x - y‖)
    (hQ_cc : ∀ p, IsClosed (Q_in p) ∧ Convex ℝ (Q_in p))
    (hQ_cov : B_i ⊆ ⋃ p, Q_in p)
    (hU_aff : ∀ p, ∀ x ∈ Q_in p ∩ B_i, U_in x = nullGraphAff x₀ y₀ P₀ J_perp ρ (G_in p) x)
    (hU_tube : ∀ x ∈ B_i,
      let q := chartPhysToQ x₀ y₀ P₀ J_perp ρ (x, U_in x)
      ‖WithLp.toLp 2 (q.2.1 - (1 / 2 : ℝ) • q.1)‖ ≤ (8 * (n : ℝ) + 6) * h ∧
      ‖WithLp.toLp 2 q.2.2‖ ≤ (8 * (n : ℝ) + 6) * h)
    (L : List (Fin s)) (hL_nd : L.Nodup) :
    let p_x := fun l ↦ chartQToX x₀ P₀ ρ (a_pt l)
    let q_y := fun l ↦ chartQToY y₀ P₀ J_perp ρ (a_pt l)
    let V := applyMarkList D_loc p_x q_y L U_in
    (∀ x ∈ B_i, ∀ y ∈ B_i, ‖V x - V y‖ ≤ ‖x - y‖) ∧
    (∀ l ∈ L, V (p_x l) = q_y l) ∧
    (∃ (Q_out : Fin (k_in * 2 ^ L.length) → Set (EuclideanSpace ℝ (Fin n)))
       (G_out : Fin (k_in * 2 ^ L.length) → NullGraph n N),
      (∀ idx, IsClosed (Q_out idx) ∧ Convex ℝ (Q_out idx)) ∧
      B_i ⊆ ⋃ idx, Q_out idx ∧
      (∀ idx, ∀ x ∈ Q_out idx ∩ B_i, V x = nullGraphAff x₀ y₀ P₀ J_perp ρ (G_out idx) x) ∧
      (∀ idx, ∃ (p : Fin k_in) (sub : List (Fin s)) (hsub : sub.Nodup),
        sub.Sublist L ∧ G_out idx = G_lookup p sub hsub)) ∧
    (∀ x ∈ B_i,
      let q := chartPhysToQ x₀ y₀ P₀ J_perp ρ (x, V x)
      ‖WithLp.toLp 2 (q.2.1 - (1 / 2 : ℝ) • q.1)‖ ≤ (8 * (n : ℝ) + 6) * h ∧
      ‖WithLp.toLp 2 q.2.2‖ ≤ (8 * (n : ℝ) + 6) * h) := by
  intro p_x q_y
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨hU_lip, fun _ hl ↦ False.elim (List.not_mem_nil hl), ?_, hU_tube⟩
    have hmul1 : k_in * 2 ^ ([] : List (Fin s)).length = k_in := by simp
    let e : Fin (k_in * 2 ^ ([] : List (Fin s)).length) ≃ Fin k_in := finCongr hmul1
    refine ⟨fun idx ↦ Q_in (e idx), fun idx ↦ G_lookup (e idx) [] List.nodup_nil,
      fun idx ↦ hQ_cc (e idx), ?_, ?_, fun idx ↦ ⟨e idx, [], List.nodup_nil, List.Sublist.slnil, rfl⟩⟩
    · intro x hx
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hQ_cov hx)
      exact Set.mem_iUnion.mpr ⟨e.symm p, by rw [e.apply_symm_apply]; exact hp⟩
    · intro idx x hx
      rw [applyMarkList_nil, hU_aff (e idx) x hx]
      have heq_sub : (G_lookup (e idx) [] List.nodup_nil).toAffineSubspace = (G_in (e idx)).toAffineSubspace :=
        hGlookup_eq (e idx) [] List.nodup_nil
      have heq_G : G_lookup (e idx) [] List.nodup_nil = G_in (e idx) := by
        cases hG1 : G_lookup (e idx) [] List.nodup_nil with
        | mk B₁ Z₁ b₁ e₁ hnull₁ =>
        cases hG2 : G_in (e idx) with
        | mk B₂ Z₂ b₂ e₂ hnull₂ =>
        rw [hG1, hG2] at heq_sub
        have hmem_iff : ∀ u : Fin n → ℝ,
            B₁.mulVec u + b₁ = B₂.mulVec u + b₂ ∧ Z₁.mulVec u + e₁ = Z₂.mulVec u + e₂ := fun u ↦ by
          have h := SetLike.ext_iff.mp heq_sub (u, B₁.mulVec u + b₁, Z₁.mulVec u + e₁)
          have hL : (u, B₁.mulVec u + b₁, Z₁.mulVec u + e₁) ∈
              (⟨B₁, Z₁, b₁, e₁, hnull₁⟩ : NullGraph n N).toAffineSubspace := by
            rw [NullGraph.mem_toAffineSubspace_iff]; exact ⟨rfl, rfl⟩
          have hR := h.mp hL
          rw [NullGraph.mem_toAffineSubspace_iff] at hR
          exact hR
        have hb : b₁ = b₂ := by simpa using (hmem_iff 0).1
        have he : e₁ = e₂ := by simpa using (hmem_iff 0).2
        have hB : B₁ = B₂ := by
          ext r c
          have h1 := congrFun (hmem_iff (Pi.single c 1)).1 r
          have hbr := congrFun hb r
          simp only [Matrix.mulVec_single, Pi.add_apply, MulOpposite.op_one, one_smul, Matrix.col_apply] at h1
          linarith
        have hZ : Z₁ = Z₂ := by
          ext r c
          have h1 := congrFun (hmem_iff (Pi.single c 1)).2 r
          have her := congrFun he r
          simp only [Matrix.mulVec_single, Pi.add_apply, MulOpposite.op_one, one_smul, Matrix.col_apply] at h1
          linarith
        subst hb; subst he; subst hB; subst hZ; rfl
      change (nullGraphAff x₀ y₀ P₀ J_perp ρ (G_in (e idx))) x =
        (nullGraphAff x₀ y₀ P₀ J_perp ρ (G_lookup (e idx) [] List.nodup_nil)) x
      rw [heq_G]
  | append_singleton L l ih =>
    have hL_nd' : L.Nodup := (List.nodup_append.mp hL_nd).1
    have hl_not_mem : l ∉ L := fun hl ↦ (List.nodup_append.mp hL_nd).2.2 l hl l List.mem_cons_self rfl
    obtain ⟨hV_lip, hV_marks, ⟨Q_L, G_L, hQ_L_cc, hQ_L_cov, hV_L_aff, hG_L_src⟩, hV_tube⟩ := ih hL_nd'
    let V_L := applyMarkList D_loc p_x q_y L U_in
    have hG_L_op : ∀ idx v, dotProduct ((G_L idx).B.mulVec v) ((G_L idx).B.mulVec v) ≤ K_out ^ 2 * dotProduct v v := by
      intro idx v
      obtain ⟨p, sub, hsub, _, hGeq⟩ := hG_L_src idx
      rw [hGeq]; exact hGlookup_op p sub hsub v
    let G_corr : Fin (k_in * 2 ^ L.length) → NullGraph n N := fun idx ↦
      let p := (hG_L_src idx).choose
      let sub := (hG_L_src idx).choose_spec.choose
      have hsub_nd : sub.Nodup := (hG_L_src idx).choose_spec.choose_spec.choose
      have hsub_sub : sub.Sublist L := (hG_L_src idx).choose_spec.choose_spec.choose_spec.1
      have hsub_app_nd : (sub ++ [l]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hsub_nd, List.nodup_singleton l, fun a ha b hb hab ↦ ?_⟩
        rw [List.mem_singleton.mp hb] at hab; subst hab
        exact hl_not_mem (hsub_sub.subset ha)
      G_lookup p (sub ++ [l]) hsub_app_nd
    have hG_corr_op : ∀ idx v, dotProduct ((G_corr idx).B.mulVec v) ((G_corr idx).B.mulVec v) ≤ K_out ^ 2 * dotProduct v v :=
      fun idx v ↦ hGlookup_op _ _ _ v
    have hG_corr_eq : ∀ idx, (G_corr idx).toAffineSubspace = correctNullPlane (a_pt l) (G_L idx).toAffineSubspace := by
      intro idx
      have hsrc := (hG_L_src idx).choose_spec.choose_spec.choose_spec.2
      calc (G_corr idx).toAffineSubspace
          = applyCorrections a_pt ((hG_L_src idx).choose_spec.choose ++ [l])
              (G_in (hG_L_src idx).choose).toAffineSubspace := hGlookup_eq _ _ _
        _ = correctNullPlane (a_pt l) (applyCorrections a_pt (hG_L_src idx).choose_spec.choose
              (G_in (hG_L_src idx).choose).toAffineSubspace) := applyCorrections_append_singleton _ _ _ _
        _ = correctNullPlane (a_pt l) (G_L idx).toAffineSubspace := by
            rw [← hGlookup_eq _ _ (hG_L_src idx).choose_spec.choose_spec.choose, ← hsrc]
    have hstep := one_point_correction_chart_step hn_pos hcodim b' h R₀ hb' hh hR₀_bound
      P₀ J_perp hJp hJJp hJpJ x₀ y₀ ρ hρ τ₀ hτ₀_nn hτ₀_half hT_bound
      V_L Q_L G_L G_corr K_out K_out hKout hKout hG_L_op hG_corr_op hsmall_T_out hsmall_T_out
      B_i hB_i_def hV_lip hQ_L_cc hQ_L_cov hV_L_aff hV_tube (a_pt l) (ha_tube l) hG_corr_eq
      (D_loc l) (hD_comp l) (hD_conv l) (hD_sub l) (hp_D l) (hD_nontriv l) (hD_far l)
    have hV_eq : applyMarkList D_loc p_x q_y (L ++ [l]) U_in =
        fun x ↦ if x ∈ D_loc l then canonicalLocalCorr (D_loc l) (p_x l) (q_y l) V_L x else V_L x := by
      rw [applyMarkList_append]; rfl
    rw [hV_eq]
    obtain ⟨hV'_lip, hV'_pl, _, hV'_keep, ⟨Q', hQ'_cc, hQ'_cov, hV'_aff_f, hV'_aff_t⟩, hV'_tube⟩ := hstep
    refine ⟨hV'_lip, ?_, ?_, hV'_tube⟩
    · intro l' hl'
      rcases List.mem_append.mp hl' with hl'L | hl'l
      · have hV_mark' : V_L (p_x l') = q_y l' := hV_marks l' hl'L
        have hshort_pair : ‖V_L (p_x l') - q_y l‖ ≤ ‖p_x l' - p_x l‖ := by
          rw [hV_mark']
          have hdist := chartQToPhys_dist_sq x₀ y₀ P₀ J_perp hJp hJJp ρ (a_pt l') (a_pt l)
          have hQnn := ha_short l' l
          have hsq : ‖q_y l' - q_y l‖ ^ 2 ≤ ‖p_x l' - p_x l‖ ^ 2 := by nlinarith [sq_nonneg ρ]
          nlinarith [norm_nonneg (q_y l' - q_y l), norm_nonneg (p_x l' - p_x l)]
        rw [hV'_keep (p_x l') (hD_sub l' (hp_D l')) hshort_pair, hV_mark']
      · rw [List.mem_singleton.mp hl'l]; exact hV'_pl
    · have hlen : k_in * 2 ^ (L ++ [l]).length = k_in * 2 ^ L.length * 2 := by
        simp [pow_succ, mul_assoc]
      let e2 : Fin (k_in * 2 ^ (L ++ [l]).length) ≃ Fin (k_in * 2 ^ L.length) × Bool :=
        { toFun := fun idx ↦ (⟨idx.val / 2, by have hlt : idx.val < k_in * 2 ^ L.length * 2 := hlen ▸ idx.isLt; omega⟩,
            decide (idx.val % 2 = 1))
          invFun := fun jb ↦ ⟨2 * jb.1.val + if jb.2 then 1 else 0, by
            have hj := jb.1.isLt
            have hlt : 2 * jb.1.val + (if jb.2 then 1 else 0) < k_in * 2 ^ L.length * 2 := by
              cases jb.2 <;> simp <;> omega
            omega⟩
          left_inv := fun idx ↦ by
            ext; dsimp only; by_cases hmod : idx.val % 2 = 1 <;> simp [hmod] <;> omega
          right_inv := fun jb ↦ by
            cases jb with
            | mk j b => cases b <;> ext <;> simp ; omega }
      refine ⟨fun idx ↦ Q' (e2 idx), fun idx ↦ if (e2 idx).2 then G_corr (e2 idx).1 else G_L (e2 idx).1,
        fun idx ↦ hQ'_cc (e2 idx), ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨jb, hjb⟩ := Set.mem_iUnion.mp (hQ'_cov hx)
        exact Set.mem_iUnion.mpr ⟨e2.symm jb, by simpa [Equiv.apply_symm_apply] using hjb⟩
      · intro idx x hx
        cases hb : (e2 idx).2
        · simp only [hb, Bool.false_eq_true, ↓reduceIte]
          have hpair : e2 idx = ((e2 idx).1, false) := Prod.ext rfl hb
          dsimp only at hx; rw [hpair] at hx
          exact hV'_aff_f (e2 idx).1 x hx
        · simp only [hb, ↓reduceIte]
          have hpair : e2 idx = ((e2 idx).1, true) := Prod.ext rfl hb
          dsimp only at hx; rw [hpair] at hx
          exact hV'_aff_t (e2 idx).1 x hx
      · intro idx
        cases hb : (e2 idx).2
        · simp only [hb, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨p, sub, hsub, hsubL, hGeq⟩ := hG_L_src (e2 idx).1
          exact ⟨p, sub, hsub, hsubL.trans (List.sublist_append_left L [l]), hGeq⟩
        · simp only [hb, ↓reduceIte]
          let j := (e2 idx).1
          let p := (hG_L_src j).choose
          let sub := (hG_L_src j).choose_spec.choose
          have hsub_nd : sub.Nodup := (hG_L_src j).choose_spec.choose_spec.choose
          have hsub_sub : sub.Sublist L := (hG_L_src j).choose_spec.choose_spec.choose_spec.1
          have hsub_app_nd : (sub ++ [l]).Nodup := by
            rw [List.nodup_append]
            refine ⟨hsub_nd, List.nodup_singleton l, fun a ha b hb hab ↦ ?_⟩
            rw [List.mem_singleton.mp hb] at hab; subst hab
            exact hl_not_mem (hsub_sub.subset ha)
          exact ⟨p, sub ++ [l], hsub_app_nd, hsub_sub.append (List.Sublist.refl [l]), rfl⟩

end

/-- Transport a constraint `C_y : ConstraintData P_y j` at sample point `y` to the frozen
chart center `P_c` keeping `L` and `V` identical, updating `H` to `(Lᵀ T_c² L)^{1/2}`, and
controlling `γ_c = 2 * C_y.γ + 2 * δ_osc` and `‖H_y H_c⁻¹‖ ≤ 2`, `‖H_c⁻¹ H_y‖ ≤ 2`. -/
lemma transport_constraint_to_center {n N j : ℕ}
    (P_c P_y : PolarData n N) (C_y : ConstraintData P_y j)
    (δ_osc M_T : ℝ) (hδ_nn : 0 ≤ δ_osc) (hδ_le : δ_osc ≤ 1 / 4) (hMT : 0 ≤ M_T)
    (hT_osc : (∀ v : Fin n → ℝ, ‖WithLp.toLp 2 (((P_y.T - P_c.T) * P_c.T⁻¹).mulVec v)‖ ≤ δ_osc * ‖WithLp.toLp 2 v‖) ∧
              (∀ v : Fin n → ℝ, ‖WithLp.toLp 2 (((P_c.T - P_y.T) * P_y.T⁻¹).mulVec v)‖ ≤ δ_osc * ‖WithLp.toLp 2 v‖))
    (hTy_inv : ∀ v : Fin n → ℝ, ‖WithLp.toLp 2 (P_y.T⁻¹.mulVec v)‖ ≤ M_T * ‖WithLp.toLp 2 v‖)
    (hJ_osc : ∀ v : Fin n → ℝ, (M_T ^ 2 + M_T + 1) * ‖WithLp.toLp 2 ((P_y.J - P_c.J).mulVec v)‖ ≤ δ_osc * ‖WithLp.toLp 2 v‖) :
    ∃ C_c : ConstraintData P_c j,
      C_c.L = C_y.L ∧ C_c.V = C_y.V ∧ C_c.γ = 2 * C_y.γ + 2 * δ_osc ∧
      (∀ v : Fin j → ℝ, ‖WithLp.toLp 2 ((C_y.H * C_c.H⁻¹).mulVec v)‖ ≤ 2 * ‖WithLp.toLp 2 v‖) ∧
      (∀ v : Fin j → ℝ, ‖WithLp.toLp 2 ((C_c.H⁻¹ * C_y.H).mulVec v)‖ ≤ 2 * ‖WithLp.toLp 2 v‖) := by
  let G : Matrix (Fin j) (Fin j) ℝ := C_y.Lᵀ * (P_c.T * P_c.T) * C_y.L
  have hG_symm : Gᵀ = G := by
    simp only [G, Matrix.transpose_mul, Matrix.transpose_transpose, P_c.hT_symm, Matrix.mul_assoc]
  have hG_herm : G.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hG_symm
  have hTc_unit : IsUnit P_c.T := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv; by_contra hne
    have hpos := P_c.hT_pos (u - v) (sub_ne_zero.mpr hne)
    rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
  have hTy_unit : IsUnit P_y.T := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv; by_contra hne
    have hpos := P_y.hT_pos (u - v) (sub_ne_zero.mpr hne)
    rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
  have hTc_mul_inv : P_c.T * P_c.T⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hTc_unit)
  have hTy_mul_inv : P_y.T * P_y.T⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hTy_unit)
  have hTc_inv_mul : P_c.T⁻¹ * P_c.T = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hTc_unit)
  have hdot_mul : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (u : Fin q → ℝ),
      dotProduct (M.mulVec u) (M.mulVec u) = dotProduct u ((Mᵀ * M).mulVec u) := fun M u ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
  have hG_pos : ∀ v : Fin j → ℝ, v ≠ 0 → 0 < dotProduct v (G.mulVec v) := by
    intro v hv
    have hLv_ne : C_y.L.mulVec v ≠ 0 := fun h0 ↦ hv <| by
      have := congrArg C_y.Lᵀ.mulVec h0
      rwa [Matrix.mulVec_mulVec, C_y.hL, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    have hTLv_ne : P_c.T.mulVec (C_y.L.mulVec v) ≠ 0 := fun h0 ↦ hLv_ne <| by
      have := congrArg P_c.T⁻¹.mulVec h0
      rwa [Matrix.mulVec_mulVec, hTc_inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    have hquad : dotProduct v (G.mulVec v) =
        dotProduct (P_c.T.mulVec (C_y.L.mulVec v)) (P_c.T.mulVec (C_y.L.mulVec v)) := by
      have h1 := hdot_mul (P_c.T * C_y.L) v
      have h2 : (P_c.T * C_y.L)ᵀ * (P_c.T * C_y.L) = G := by
        simp only [G, Matrix.transpose_mul, P_c.hT_symm, Matrix.mul_assoc]
      rw [h2, ← Matrix.mulVec_mulVec] at h1
      exact h1.symm
    rw [hquad]
    have hsq : 0 < ∑ k : Fin n, (P_c.T.mulVec (C_y.L.mulVec v) k) ^ 2 := by
      have hex : ∃ k : Fin n, P_c.T.mulVec (C_y.L.mulVec v) k ≠ 0 := by
        by_contra hall; push Not at hall; exact hTLv_ne (funext hall)
      obtain ⟨k, hk⟩ := hex
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hk)
        (Finset.single_le_sum (f := fun i ↦ (P_c.T.mulVec (C_y.L.mulVec v) i) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k))
    simpa [dotProduct, sq] using hsq
  let U : Matrix (Fin j) (Fin j) ℝ := (hG_herm.eigenvectorUnitary : Matrix (Fin j) (Fin j) ℝ)
  let μ : Fin j → ℝ := hG_herm.eigenvalues
  have hU_left : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hG_herm.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hU_right : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hG_herm.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hG_spec : G = U * Matrix.diagonal μ * Uᵀ := by
    have := hG_herm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [U, μ, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using this
  have hμ_pos : ∀ k : Fin j, 0 < μ k := fun k ↦ by
    let e_k : Fin j → ℝ := U.mulVec (Pi.single k 1)
    have hek_ne : e_k ≠ 0 := fun h0 ↦ by
      have := congrArg Uᵀ.mulVec h0
      rw [Matrix.mulVec_mulVec, hU_left, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      have h1 := congrFun this k
      simp at h1
    have hval : dotProduct e_k (G.mulVec e_k) = μ k := by
      have h1 : G.mulVec e_k = U.mulVec ((Matrix.diagonal μ).mulVec (Pi.single k 1)) := by
        calc G.mulVec e_k
            = (U * Matrix.diagonal μ * Uᵀ * U).mulVec (Pi.single k 1) := by
              dsimp only [e_k]; rw [hG_spec, Matrix.mulVec_mulVec]
          _ = (U * Matrix.diagonal μ).mulVec (Pi.single k 1) := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, hU_left, Matrix.mul_one]
          _ = U.mulVec ((Matrix.diagonal μ).mulVec (Pi.single k 1)) := by
              symm; exact Matrix.mulVec_mulVec _ _ _
      dsimp only [e_k] at h1 ⊢
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hU_left, Matrix.one_mulVec]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply, ite_mul, one_mul, zero_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← hval]; exact hG_pos e_k hek_ne
  let H_c : Matrix (Fin j) (Fin j) ℝ := U * Matrix.diagonal (fun k ↦ Real.sqrt (μ k)) * Uᵀ
  have hHc_symm : H_cᵀ = H_c := by
    simp [H_c, Matrix.transpose_mul, Matrix.mul_assoc]
  have hHc_sq : H_c * H_c = G := by
    dsimp only [H_c]
    calc U * Matrix.diagonal (fun k ↦ Real.sqrt (μ k)) * Uᵀ *
          (U * Matrix.diagonal (fun k ↦ Real.sqrt (μ k)) * Uᵀ)
        = U * Matrix.diagonal (fun k ↦ Real.sqrt (μ k)) * (Uᵀ * U) *
          Matrix.diagonal (fun k ↦ Real.sqrt (μ k)) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k ↦ Real.sqrt (μ k)) * Matrix.diagonal (fun k ↦ Real.sqrt (μ k))) * Uᵀ := by
          rw [hU_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal μ * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; congr 1; congr 1; funext k; exact Real.mul_self_sqrt (hμ_pos k).le
      _ = G := hG_spec.symm
  have hHc_pos : ∀ v : Fin j → ℝ, v ≠ 0 → 0 < dotProduct v (H_c.mulVec v) := fun v hv ↦ by
    have hUv_ne : Uᵀ.mulVec v ≠ 0 := fun h0 ↦ hv <| by
      have := congrArg U.mulVec h0
      rwa [Matrix.mulVec_mulVec, hU_right, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    have hq : dotProduct v (H_c.mulVec v) = ∑ k : Fin j, Real.sqrt (μ k) * (Uᵀ.mulVec v k) ^ 2 := by
      have h1 : dotProduct v (H_c.mulVec v) =
          dotProduct (Uᵀ.mulVec v) ((Matrix.diagonal (fun k ↦ Real.sqrt (μ k))).mulVec (Uᵀ.mulVec v)) := by
        dsimp only [H_c]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          ← Matrix.mulVec_mulVec]
      rw [h1]
      simp only [dotProduct, Matrix.mulVec_diagonal, sq]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hq]
    obtain ⟨k, hk⟩ : ∃ k : Fin j, Uᵀ.mulVec v k ≠ 0 := by
      by_contra hall; push Not at hall; exact hUv_ne (funext hall)
    exact lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr (hμ_pos k)) (sq_pos_of_ne_zero hk))
      (Finset.single_le_sum (f := fun i ↦ Real.sqrt (μ i) * (Uᵀ.mulVec v i) ^ 2)
        (fun i _ ↦ mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) (Finset.mem_univ k))
  have hHc_unit : IsUnit H_c := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv; by_contra hne
    have hpos := hHc_pos (u - v) (sub_ne_zero.mpr hne)
    rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
  have hHc_mul_inv : H_c * H_c⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hHc_unit)
  -- Norm relations `‖H_c v‖ = ‖T_c L v‖` and `‖H_y v‖ = ‖T_y L v‖`.
  have hHc_norm : ∀ v : Fin j → ℝ, ‖WithLp.toLp 2 (H_c.mulVec v)‖ = ‖WithLp.toLp 2 (P_c.T.mulVec (C_y.L.mulVec v))‖ := fun v ↦ by
    have hsq : ‖WithLp.toLp 2 (H_c.mulVec v)‖ ^ 2 = ‖WithLp.toLp 2 (P_c.T.mulVec (C_y.L.mulVec v))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have h1 : dotProduct (H_c.mulVec v) (H_c.mulVec v) = dotProduct v (G.mulVec v) := by
        rw [hdot_mul H_c v, hHc_symm, hHc_sq]
      have h2 : dotProduct (P_c.T.mulVec (C_y.L.mulVec v)) (P_c.T.mulVec (C_y.L.mulVec v)) = dotProduct v (G.mulVec v) := by
        have ha := hdot_mul (P_c.T * C_y.L) v
        have hb : (P_c.T * C_y.L)ᵀ * (P_c.T * C_y.L) = G := by
          simp only [G, Matrix.transpose_mul, P_c.hT_symm, Matrix.mul_assoc]
        rwa [hb, ← Matrix.mulVec_mulVec] at ha
      simpa [dotProduct, Real.norm_eq_abs, sq] using h1.trans h2.symm
    nlinarith [norm_nonneg (WithLp.toLp 2 (H_c.mulVec v)), norm_nonneg (WithLp.toLp 2 (P_c.T.mulVec (C_y.L.mulVec v)))]
  have hHy_norm : ∀ v : Fin j → ℝ, ‖WithLp.toLp 2 (C_y.H.mulVec v)‖ = ‖WithLp.toLp 2 (P_y.T.mulVec (C_y.L.mulVec v))‖ := fun v ↦ by
    have hsq : ‖WithLp.toLp 2 (C_y.H.mulVec v)‖ ^ 2 = ‖WithLp.toLp 2 (P_y.T.mulVec (C_y.L.mulVec v))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have h1 : dotProduct (C_y.H.mulVec v) (C_y.H.mulVec v) = dotProduct v ((C_y.Lᵀ * (P_y.T * P_y.T) * C_y.L).mulVec v) := by
        rw [hdot_mul C_y.H v, C_y.hH_symm, C_y.hH_sq]
      have h2 : dotProduct (P_y.T.mulVec (C_y.L.mulVec v)) (P_y.T.mulVec (C_y.L.mulVec v)) =
          dotProduct v ((C_y.Lᵀ * (P_y.T * P_y.T) * C_y.L).mulVec v) := by
        have ha := hdot_mul (P_y.T * C_y.L) v
        have hb : (P_y.T * C_y.L)ᵀ * (P_y.T * C_y.L) = C_y.Lᵀ * (P_y.T * P_y.T) * C_y.L := by
          simp only [Matrix.transpose_mul, P_y.hT_symm, Matrix.mul_assoc]
        rwa [hb, ← Matrix.mulVec_mulVec] at ha
      simpa [dotProduct, Real.norm_eq_abs, sq] using h1.trans h2.symm
    nlinarith [norm_nonneg (WithLp.toLp 2 (C_y.H.mulVec v)), norm_nonneg (WithLp.toLp 2 (P_y.T.mulVec (C_y.L.mulVec v)))]
  have hHyHcinv : ∀ v : Fin j → ℝ, ‖WithLp.toLp 2 ((C_y.H * H_c⁻¹).mulVec v)‖ ≤ 2 * ‖WithLp.toLp 2 v‖ := fun v ↦ by
    rw [← Matrix.mulVec_mulVec]
    rw [hHy_norm]
    let w := P_c.T.mulVec (C_y.L.mulVec (H_c⁻¹.mulVec v))
    have hw_norm : ‖WithLp.toLp 2 w‖ = ‖WithLp.toLp 2 v‖ := by
      dsimp only [w]; rw [← hHc_norm, Matrix.mulVec_mulVec, hHc_mul_inv, Matrix.one_mulVec]
    have hsplit : P_y.T.mulVec (C_y.L.mulVec (H_c⁻¹.mulVec v)) = w + ((P_y.T - P_c.T) * P_c.T⁻¹).mulVec w := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec _ ((P_y.T - P_c.T) * P_c.T⁻¹) P_c.T, Matrix.mul_assoc, hTc_inv_mul,
        Matrix.mul_one, Matrix.sub_mulVec]; abel
    rw [hsplit]
    have h1 := l2_norm_add_le w (((P_y.T - P_c.T) * P_c.T⁻¹).mulVec w)
    have h2 := hT_osc.1 w
    rw [hw_norm] at h1 h2
    nlinarith [norm_nonneg (WithLp.toLp 2 v)]
  have hHcinvHy : ∀ v : Fin j → ℝ, ‖WithLp.toLp 2 ((H_c⁻¹ * C_y.H).mulVec v)‖ ≤ 2 * ‖WithLp.toLp 2 v‖ := fun v ↦ by
    have htr : (C_y.H * H_c⁻¹)ᵀ = H_c⁻¹ * C_y.H := by
      rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hHc_symm, C_y.hH_symm]
    rw [← htr]
    exact matrix_transpose_norm_le (C_y.H * H_c⁻¹) 2 (by norm_num) hHyHcinv v
  -- Bound `‖(C_y.V - P_c.J * C_y.L) H_c⁻¹ v‖ ≤ (2 * C_y.γ + 2 * δ_osc) ‖v‖`.
  have hTc_inv_norm : ∀ u : Fin n → ℝ, ‖WithLp.toLp 2 (P_c.T⁻¹.mulVec u)‖ ≤ (1 + δ_osc) * M_T * ‖WithLp.toLp 2 u‖ := fun u ↦ by
    have htr : ((P_y.T - P_c.T) * P_c.T⁻¹)ᵀ = P_c.T⁻¹ * P_y.T - 1 := by
      rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_nonsing_inv, P_c.hT_symm, P_y.hT_symm,
        Matrix.mul_sub, hTc_inv_mul]
    have h1 : P_c.T⁻¹.mulVec u = P_y.T⁻¹.mulVec u + (((P_y.T - P_c.T) * P_c.T⁻¹)ᵀ).mulVec (P_y.T⁻¹.mulVec u) := by
      rw [htr, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hTy_mul_inv, Matrix.mul_one]; abel
    rw [h1]
    have h2 := l2_norm_add_le (P_y.T⁻¹.mulVec u) ((((P_y.T - P_c.T) * P_c.T⁻¹)ᵀ).mulVec (P_y.T⁻¹.mulVec u))
    have h3 := matrix_transpose_norm_le ((P_y.T - P_c.T) * P_c.T⁻¹) δ_osc hδ_nn hT_osc.1 (P_y.T⁻¹.mulVec u)
    have h4 := hTy_inv u
    nlinarith [norm_nonneg (WithLp.toLp 2 (P_y.T⁻¹.mulVec u))]
  have hHy_unit : IsUnit C_y.H := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv; by_contra hne
    have hpos := C_y.hH_pos (u - v) (sub_ne_zero.mpr hne)
    rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
  have hHy_inv_mul : C_y.H⁻¹ * C_y.H = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hHy_unit)
  have hbound : ∀ v : Fin j → ℝ,
      dotProduct (((C_y.V - P_c.J * C_y.L) * H_c⁻¹).mulVec v) (((C_y.V - P_c.J * C_y.L) * H_c⁻¹).mulVec v) ≤
        (2 * C_y.γ + 2 * δ_osc) ^ 2 * dotProduct v v := by
    intro v
    have hnorm : ‖WithLp.toLp 2 (((C_y.V - P_c.J * C_y.L) * H_c⁻¹).mulVec v)‖ ≤
        (2 * C_y.γ + 2 * δ_osc) * ‖WithLp.toLp 2 v‖ := by
      have hsplit : ((C_y.V - P_c.J * C_y.L) * H_c⁻¹).mulVec v =
          ((C_y.V - P_y.J * C_y.L) * C_y.H⁻¹).mulVec ((C_y.H * H_c⁻¹).mulVec v) +
          (P_y.J - P_c.J).mulVec (C_y.L.mulVec (H_c⁻¹.mulVec v)) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec]
        congr 1
        have h1 : (C_y.V - P_y.J * C_y.L) * C_y.H⁻¹ * (C_y.H * H_c⁻¹) = (C_y.V - P_y.J * C_y.L) * H_c⁻¹ := by
          calc (C_y.V - P_y.J * C_y.L) * C_y.H⁻¹ * (C_y.H * H_c⁻¹)
              = (C_y.V - P_y.J * C_y.L) * (C_y.H⁻¹ * C_y.H) * H_c⁻¹ := by simp only [Matrix.mul_assoc]
            _ = (C_y.V - P_y.J * C_y.L) * H_c⁻¹ := by rw [hHy_inv_mul, Matrix.mul_one]
        rw [h1]; simp only [Matrix.sub_mul, Matrix.mul_assoc]; abel
      rw [hsplit]
      have htri := l2_norm_add_le
        (((C_y.V - P_y.J * C_y.L) * C_y.H⁻¹).mulVec ((C_y.H * H_c⁻¹).mulVec v))
        ((P_y.J - P_c.J).mulVec (C_y.L.mulVec (H_c⁻¹.mulVec v)))
      have ht1 : ‖WithLp.toLp 2 (((C_y.V - P_y.J * C_y.L) * C_y.H⁻¹).mulVec ((C_y.H * H_c⁻¹).mulVec v))‖ ≤
          2 * C_y.γ * ‖WithLp.toLp 2 v‖ := by
        have hsq : ‖WithLp.toLp 2 (((C_y.V - P_y.J * C_y.L) * C_y.H⁻¹).mulVec ((C_y.H * H_c⁻¹).mulVec v))‖ ^ 2 ≤
            (C_y.γ * ‖WithLp.toLp 2 ((C_y.H * H_c⁻¹).mulVec v)‖) ^ 2 := by
          rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simpa [dotProduct, Real.norm_eq_abs, sq] using C_y.hbound ((C_y.H * H_c⁻¹).mulVec v)
        have h1 : ‖WithLp.toLp 2 (((C_y.V - P_y.J * C_y.L) * C_y.H⁻¹).mulVec ((C_y.H * H_c⁻¹).mulVec v))‖ ≤
            C_y.γ * ‖WithLp.toLp 2 ((C_y.H * H_c⁻¹).mulVec v)‖ := by
          nlinarith [norm_nonneg (WithLp.toLp 2 (((C_y.V - P_y.J * C_y.L) * C_y.H⁻¹).mulVec ((C_y.H * H_c⁻¹).mulVec v))),
            mul_nonneg C_y.hγ_nonneg (norm_nonneg (WithLp.toLp 2 ((C_y.H * H_c⁻¹).mulVec v)))]
        have h2 := hHyHcinv v
        nlinarith [C_y.hγ_nonneg]
      have ht2 : ‖WithLp.toLp 2 ((P_y.J - P_c.J).mulVec (C_y.L.mulVec (H_c⁻¹.mulVec v)))‖ ≤
          2 * δ_osc * ‖WithLp.toLp 2 v‖ := by
        have hLHc : C_y.L.mulVec (H_c⁻¹.mulVec v) = P_c.T⁻¹.mulVec (P_c.T.mulVec (C_y.L.mulVec (H_c⁻¹.mulVec v))) := by
          rw [Matrix.mulVec_mulVec _ P_c.T⁻¹ P_c.T, hTc_inv_mul, Matrix.one_mulVec]
        have hnorm_LHc : ‖WithLp.toLp 2 (C_y.L.mulVec (H_c⁻¹.mulVec v))‖ ≤ (1 + δ_osc) * M_T * ‖WithLp.toLp 2 v‖ := by
          rw [hLHc]
          have h1 := hTc_inv_norm (P_c.T.mulVec (C_y.L.mulVec (H_c⁻¹.mulVec v)))
          have h2 : H_c.mulVec (H_c⁻¹.mulVec v) = v := by rw [Matrix.mulVec_mulVec, hHc_mul_inv, Matrix.one_mulVec]
          rw [← hHc_norm (H_c⁻¹.mulVec v), h2] at h1
          exact h1
        have hMT_pos : (0 : ℝ) < M_T ^ 2 + M_T + 1 := by positivity
        have h1 : ‖WithLp.toLp 2 ((P_y.J - P_c.J).mulVec (C_y.L.mulVec (H_c⁻¹.mulVec v)))‖ ≤
            (δ_osc / (M_T ^ 2 + M_T + 1)) * ‖WithLp.toLp 2 (C_y.L.mulVec (H_c⁻¹.mulVec v))‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hMT_pos, mul_comm]; exact hJ_osc _
        have h2 := h1.trans (mul_le_mul_of_nonneg_left hnorm_LHc (by positivity))
        have hM1 : M_T / (M_T ^ 2 + M_T + 1) ≤ 1 := by rw [div_le_one hMT_pos]; nlinarith
        have hcoef : (δ_osc / (M_T ^ 2 + M_T + 1)) * ((1 + δ_osc) * M_T) ≤ 2 * δ_osc := by
          have heq : (δ_osc / (M_T ^ 2 + M_T + 1)) * ((1 + δ_osc) * M_T) =
              δ_osc * ((1 + δ_osc) * (M_T / (M_T ^ 2 + M_T + 1))) := by ring
          rw [heq]
          have h12 : (1 + δ_osc) * (M_T / (M_T ^ 2 + M_T + 1)) ≤ 2 :=
            (mul_le_mul (by linarith : 1 + δ_osc ≤ 2) hM1 (by positivity) (by norm_num)).trans (by norm_num)
          nlinarith
        have h3 : (δ_osc / (M_T ^ 2 + M_T + 1)) * ((1 + δ_osc) * M_T * ‖WithLp.toLp 2 v‖) =
            ((δ_osc / (M_T ^ 2 + M_T + 1)) * ((1 + δ_osc) * M_T)) * ‖WithLp.toLp 2 v‖ := by ring
        rw [h3] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
      linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    simpa [dotProduct, Real.norm_eq_abs, sq] using hsq
  exact ⟨{
    L := C_y.L
    V := C_y.V
    H := H_c
    γ := 2 * C_y.γ + 2 * δ_osc
    hL := C_y.hL
    hV := C_y.hV
    hH_symm := hHc_symm
    hH_pos := hHc_pos
    hH_sq := hHc_sq
    hγ_nonneg := by linarith [C_y.hγ_nonneg]
    hbound := hbound
  }, rfl, rfl, rfl, hHyHcinv, hHcinvHy⟩

/-- **Step 8.4d helper**: Iterate `uniform_mark_selection_compact` for `r = 0, ..., a - 1`
producing monotone uniform bounds `K_seq r` (increasing) and `δ_seq r` (decreasing, `> 0`)
valid across all `a` chart-color rounds. -/
lemma uniform_round_bounds {n N s m : ℕ} (hcodim : n < N)
    (a_marks : Fin s → QSpace n N) (k_init N_nbr : ℕ)
    (K_init M_trans δ_init η : ℝ) (hK0 : 0 < K_init) (hM : 0 ≤ M_trans) (hδ0 : 0 < δ_init) (hη : 0 < η)
    (a : ℕ) :
    ∃ (K_seq δ_seq : ℕ → ℝ),
      K_seq 0 = K_init ∧ δ_seq 0 = δ_init ∧
      (∀ r ≤ a, 0 < K_seq r ∧ 0 < δ_seq r) ∧
      (∀ r < a, K_seq r ≤ K_seq (r + 1) ∧ δ_seq (r + 1) ≤ δ_seq r) ∧
      (∀ r < a,
        ∀ (P_in : Fin (N_nbr * (k_init * (2 ^ s) ^ r)) → NullGraph n N)
          (A_in : Fin (N_nbr * (k_init * (2 ^ s) ^ r)) → AffineQGroup n N)
          (X : Fin (N_nbr * (k_init * (2 ^ s) ^ r)) → Fin m → Matrix (Fin n) (Fin n) ℝ)
          (C : Fin (N_nbr * (k_init * (2 ^ s) ^ r)) → Fin m → Matrix (Fin n) (Fin n) ℝ),
          (∀ i, (∀ r' c', |(P_in i).B r' c'| ≤ K_seq r) ∧ (∀ r', |(P_in i).b r'| ≤ K_seq r) ∧
                (∀ r' c', |(P_in i).Z r' c'| ≤ K_seq r) ∧ (∀ r', |(P_in i).e r'| ≤ K_seq r)) →
          (∀ i, (A_in i).Within M_trans) →
          (∀ i α, X i α ∈ isometrySpace n n) →
          (∀ i α, C i α ∈ resolventClosure n) →
          (∀ i α, δ_seq r ≤ |(1 - C i α + (2 : ℝ) • ((X i α)ᵀ * (P_in i).B * X i α) * C i α).det|) →
          ∃ T₀ : AffineQGroup n N, T₀.Within η ∧
            ∀ (i : Fin (N_nbr * (k_init * (2 ^ s) ^ r))) (sub : List (Fin s)), sub.Nodup →
              ∃ G_out : NullGraph n N,
                G_out.toAffineSubspace =
                  applyCorrections (fun l ↦ A_in i (T₀ (a_marks l))) sub (P_in i).toAffineSubspace ∧
                ((∀ r' c', |G_out.B r' c'| ≤ K_seq (r + 1)) ∧ (∀ r', |G_out.b r'| ≤ K_seq (r + 1)) ∧
                 (∀ r' c', |G_out.Z r' c'| ≤ K_seq (r + 1)) ∧ (∀ r', |G_out.e r'| ≤ K_seq (r + 1))) ∧
                (∀ v, dotProduct (G_out.B.mulVec v) (G_out.B.mulVec v) ≤ K_seq (r + 1) ^ 2 * dotProduct v v) ∧
                (∀ α, δ_seq (r + 1) < |(1 - C i α + (2 : ℝ) • ((X i α)ᵀ * G_out.B * X i α) * C i α).det|)) := by
  induction a with
  | zero =>
    refine ⟨fun _ ↦ K_init, fun _ ↦ δ_init, rfl, rfl, fun _ _ ↦ ⟨hK0, hδ0⟩,
      fun _ h ↦ False.elim (Nat.not_lt_zero _ h), fun _ h ↦ False.elim (Nat.not_lt_zero _ h)⟩
  | succ a ih =>
    obtain ⟨K_seq, δ_seq, hK0', hδ0', hpos, hmono, hstep⟩ := ih
    obtain ⟨hKa_pos, hδa_pos⟩ := hpos a le_rfl
    obtain ⟨δ_out, K_out, hδ_out, hK_out, hsel⟩ :=
      uniform_mark_selection_compact (k₀ := N_nbr * (k_init * (2 ^ s) ^ a)) (m := m) hcodim
        a_marks (K_seq a) M_trans (δ_seq a) η hKa_pos.le hM hδa_pos hη
    let K_new : ℕ → ℝ := fun r ↦ if r ≤ a then K_seq r else max (K_seq a) K_out
    let δ_new : ℕ → ℝ := fun r ↦ if r ≤ a then δ_seq r else min (δ_seq a) δ_out
    refine ⟨K_new, δ_new, by simp [K_new, hK0'], by simp [δ_new, hδ0'], ?_, ?_, ?_⟩
    · intro r hr
      by_cases hra : r ≤ a
      · simp only [K_new, δ_new, hra, ↓reduceIte]; exact hpos r hra
      · simp only [K_new, δ_new, hra, ↓reduceIte]
        exact ⟨lt_of_lt_of_le hKa_pos (le_max_left _ _), lt_min hδa_pos hδ_out⟩
    · intro r hr
      by_cases hra : r < a
      · have hr1 : r ≤ a := hra.le
        have hr2 : r + 1 ≤ a := hra
        simp only [K_new, δ_new, hr1, hr2, ↓reduceIte]; exact hmono r hra
      · have hreq : r = a := by omega
        subst r
        have hnot : ¬(a + 1 ≤ a) := by omega
        simp only [K_new, δ_new, le_rfl, ↓reduceIte, hnot]
        exact ⟨le_max_left _ _, min_le_left _ _⟩
    · intro r hr P_in A_in X C hP hA hX hC hdet
      by_cases hra : r < a
      · have hr1 : r ≤ a := hra.le
        have hr2 : r + 1 ≤ a := hra
        simp only [K_new, δ_new, hr1, hr2, ↓reduceIte] at hP hdet ⊢
        exact hstep r hra P_in A_in X C hP hA hX hC hdet
      · have hreq : r = a := by omega
        subst r
        have hnot : ¬(a + 1 ≤ a) := by omega
        simp only [K_new, δ_new, le_rfl, ↓reduceIte, hnot] at hP hdet ⊢
        obtain ⟨T₀, hT₀, houts⟩ := hsel P_in A_in X C hP hA hX hC hdet
        refine ⟨T₀, hT₀, fun i sub hsub ↦ ?_⟩
        obtain ⟨G_out, hGeq, ⟨h1, h2, h3, h4⟩, hop, hdet'⟩ := houts i sub hsub
        have hKle : K_out ≤ max (K_seq a) K_out := le_max_right _ _
        have hδle : min (δ_seq a) δ_out ≤ δ_out := min_le_right _ _
        refine ⟨G_out, hGeq,
          ⟨fun r' c' ↦ (h1 r' c').trans hKle, fun r' ↦ (h2 r').trans hKle,
           fun r' c' ↦ (h3 r' c').trans hKle, fun r' ↦ (h4 r').trans hKle⟩,
          fun v ↦ (hop v).trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hK_out.le hKle 2) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)),
          fun α ↦ lt_of_le_of_lt hδle (hdet' α)⟩

/-- State of all charts `i : net.ι` after `r` chart-color rounds in Step 8.4. -/
structure ChartRoundState {n N m a : ℕ} {b h : ℝ}
    {K Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {P : EuclideanSpace ℝ (Fin n) → PolarData n N}
    {numC : ℕ} {rankC : Fin numC → ℕ} {domC : Fin numC → Set (EuclideanSpace ℝ (Fin n))}
    {constr : (α : Fin numC) → (x : EuclideanSpace ℝ (Fin n)) → ConstraintData (P x) (rankC α)}
    {ε δ_osc : ℝ}
    (net : ChartNetData n N m a b h K Ω F P numC rankC domC constr ε δ_osc)
    (Jp : net.ι → Matrix (Fin N) (Fin (N - n)) ℝ)
    (X_pad C_pad : net.ι → Fin m → Matrix (Fin n) (Fin n) ℝ)
    (k_r : ℕ) (K_r δ_r : ℝ) where
  U : net.ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)
  Q : net.ι → Fin k_r → Set (EuclideanSpace ℝ (Fin n))
  G : net.ι → Fin k_r → NullGraph n N
  hlip : ∀ i, ∀ x ∈ {x | ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec (x - net.center i).ofLp)‖ ≤ 4 * b * net.ρ},
    ∀ y ∈ {x | ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec (x - net.center i).ofLp)‖ ≤ 4 * b * net.ρ},
    ‖U i x - U i y‖ ≤ ‖x - y‖
  hQ_cc : ∀ i p, IsClosed (Q i p) ∧ Convex ℝ (Q i p)
  hQ_cov : ∀ i, {x | ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec (x - net.center i).ofLp)‖ ≤ 4 * b * net.ρ} ⊆
    ⋃ p, Q i p
  hU_aff : ∀ i p, ∀ x ∈ Q i p ∩ {x | ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec (x - net.center i).ofLp)‖ ≤ 4 * b * net.ρ},
    U i x = nullGraphAff (net.center i) (F (net.center i)) (P (net.center i)) (Jp i) net.ρ (G i p) x
  hU_tube : ∀ i, ∀ x ∈ {x | ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec (x - net.center i).ofLp)‖ ≤ 4 * b * net.ρ},
    let q := chartPhysToQ (net.center i) (F (net.center i)) (P (net.center i)) (Jp i) net.ρ (x, U i x)
    ‖WithLp.toLp 2 (q.2.1 - (1 / 2 : ℝ) • q.1)‖ ≤ (8 * (n : ℝ) + 6) * h ∧
    ‖WithLp.toLp 2 q.2.2‖ ≤ (8 * (n : ℝ) + 6) * h
  hG_entry : ∀ i p,
    (∀ r' c', |(G i p).B r' c'| ≤ K_r) ∧ (∀ r', |(G i p).b r'| ≤ K_r) ∧
    (∀ r' c', |(G i p).Z r' c'| ≤ K_r) ∧ (∀ r', |(G i p).e r'| ≤ K_r)
  hG_op : ∀ i p v, dotProduct ((G i p).B.mulVec v) ((G i p).B.mulVec v) ≤ K_r ^ 2 * dotProduct v v
  hG_det : ∀ i p α, δ_r ≤ |(1 - C_pad i α + (2 : ℝ) • ((X_pad i α)ᵀ * (G i p).B * X_pad i α) * C_pad i α).det|

section
open scoped Classical

lemma auxDist_self {n N : ℕ} (P : EuclideanSpace ℝ (Fin n) → PolarData n N)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Ω) :
    auxDist P Ω x x = 0 := by
  apply le_antisymm
  · apply csInf_le
    · refine ⟨0, fun L hL ↦ ?_⟩
      obtain ⟨k, γ, _, _, _, rfl⟩ := hL
      exact Finset.sum_nonneg fun i _ ↦ by dsimp only [auxSegLen]; positivity
    · exact ⟨0, fun _ ↦ x, rfl, rfl, fun _ ↦ hx, by simp⟩
  · apply le_csInf
    · exact ⟨0, 0, fun _ ↦ x, rfl, rfl, fun _ ↦ hx, by simp⟩
    · rintro L ⟨k, γ, _, _, _, rfl⟩
      exact Finset.sum_nonneg fun i _ ↦ by dsimp only [auxSegLen]; positivity

lemma auxDist_symm {n N : ℕ} (P : EuclideanSpace ℝ (Fin n) → PolarData n N)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (x y : EuclideanSpace ℝ (Fin n)) :
    auxDist P Ω x y = auxDist P Ω y x := by
  have hseg_symm : ∀ a b : EuclideanSpace ℝ (Fin n), auxSegLen P a b = auxSegLen P b a := fun a b ↦ by
    dsimp only [auxSegLen]
    have h1 : b.ofLp - a.ofLp = -(a.ofLp - b.ofLp) := by ext k; simp
    have h2 : ‖WithLp.toLp 2 ((P a).T.mulVec (b.ofLp - a.ofLp))‖ = ‖WithLp.toLp 2 ((P a).T.mulVec (a.ofLp - b.ofLp))‖ := by
      rw [h1, Matrix.mulVec_neg]; change ‖-(WithLp.toLp 2 ((P a).T.mulVec (a.ofLp - b.ofLp)))‖ = _; rw [norm_neg]
    have h3 : ‖WithLp.toLp 2 ((P b).T.mulVec (b.ofLp - a.ofLp))‖ = ‖WithLp.toLp 2 ((P b).T.mulVec (a.ofLp - b.ofLp))‖ := by
      rw [h1, Matrix.mulVec_neg]; change ‖-(WithLp.toLp 2 ((P b).T.mulVec (a.ofLp - b.ofLp)))‖ = _; rw [norm_neg]
    rw [h2, h3, max_comm]
  have hset : {L : ℝ | ∃ (k : ℕ) (γ : Fin (k + 1) → EuclideanSpace ℝ (Fin n)),
        γ 0 = x ∧ γ (Fin.last k) = y ∧ (∀ i, γ i ∈ Ω) ∧
        L = ∑ i : Fin k, auxSegLen P (γ i.castSucc) (γ i.succ)} =
      {L : ℝ | ∃ (k : ℕ) (γ : Fin (k + 1) → EuclideanSpace ℝ (Fin n)),
        γ 0 = y ∧ γ (Fin.last k) = x ∧ (∀ i, γ i ∈ Ω) ∧
        L = ∑ i : Fin k, auxSegLen P (γ i.castSucc) (γ i.succ)} := by
    ext L; constructor <;>
    · rintro ⟨k, γ, h0, hlast, hΩ, rfl⟩
      refine ⟨k, fun i ↦ γ i.rev, by simpa using hlast, by simpa using h0, fun i ↦ hΩ i.rev, ?_⟩
      refine (Fintype.sum_equiv (Fin.revPerm (n := k)) _ _ fun i ↦ ?_).symm
      have h1 : i.castSucc.rev = (Fin.revPerm i).succ := by ext; simp [Fin.revPerm]; omega
      have h2 : i.succ.rev = (Fin.revPerm i).castSucc := by ext; simp [Fin.revPerm]
      dsimp only; rw [h1, h2, hseg_symm]
  dsimp only [auxDist]; rw [hset]

set_option maxHeartbeats 2400000 in
/-- **Step 8.4c/d**: Single chart-color round `c : Fin a` (`c.val = r`), advancing
`ChartRoundState` from `(k_r, K_r, δ_r)` to `(k_r * 2 ^ marks.s, K_next, δ_next)`,
establishing coincidence on `{x | auxDist x c_j ≤ 2 ρ}` for all charts `j` of color `c`
via `sawtooth_mark_bijective_cover` + `rigid_barycenter`, and preserving earlier coincidences
with shrinkage at most `4 * a' * R₀ * h * ρ` via `applyMarkList_disjoint_eq`. -/
lemma step8_4_single_color_round {n N m a a' : ℕ}
    (hn_pos : 0 < n) (hcodim : n < N) (ha' : 0 < a')
    (R₀ h b : ℝ) (hh : 0 < h) (hR₀_bound : 80 * (n : ℝ) + 62 ≤ R₀)
    (hb_ge1 : 1 ≤ b) (hb_bound : 10 * Real.sqrt (n : ℝ) ≤ b)
    (hR₀h_small : R₀ * h < 1 / 16)
    (marks : SawtoothMarkData n N a' R₀ h)
    {K Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {P : EuclideanSpace ℝ (Fin n) → PolarData n N}
    {numC : ℕ} {rankC : Fin numC → ℕ} {domC : Fin numC → Set (EuclideanSpace ℝ (Fin n))}
    {constr : (α : Fin numC) → (x : EuclideanSpace ℝ (Fin n)) → ConstraintData (P x) (rankC α)}
    {ε δ_osc τ₀ η : ℝ}
    (net : ChartNetData n N m a b h K Ω F P numC rankC domC constr ε δ_osc)
    (hPF : ∀ x ∈ Ω, ∀ v : Fin n → ℝ,
      (fderiv ℝ F x (WithLp.toLp 2 v)).ofLp = ((P x).J * (P x).S).mulVec v)
    (hPT : ∀ x ∈ Ω, ∀ v : Fin n → ℝ,
      dotProduct ((P x).T.mulVec v) ((P x).T.mulVec v) ≤ τ₀ ^ 2 * dotProduct v v)
    (Jp : net.ι → Matrix (Fin N) (Fin (N - n)) ℝ)
    (hJp : ∀ i, (Jp i)ᵀ * Jp i = 1)
    (hJJp : ∀ i, (P (net.center i)).Jᵀ * Jp i = 0)
    (hJpJ : ∀ i, (Jp i)ᵀ * (P (net.center i)).J = 0)
    (X_pad C_pad : net.ι → Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hX_pad : ∀ i α, X_pad i α ∈ isometrySpace n n)
    (hC_pad : ∀ i α, C_pad i α ∈ resolventClosure n)
    (hτ₀_nn : 0 ≤ τ₀) (hτ₀_half : τ₀ ≤ 1 / 2)
    (hδ_nn : 0 ≤ δ_osc) (hδ_le : δ_osc ≤ 1 / 8) (hη_nn : 0 ≤ η)
    (hτ_fold : τ₀ ^ 2 * ((n : ℝ) + 1) ^ 2 ≤ 1 / 64)
    (hh_fold : ((n : ℝ) + 1) * h ≤ 1 / 64)
    (hη_fold : η * (Real.sqrt (N : ℝ) + 1) * (4 * ((n : ℝ) + 1) ^ 2 + 10) ≤ 1 / 64)
    (hη_tube : η * (Real.sqrt (N : ℝ) + 1) * (20 * ((n : ℝ) + 1) + 20) ≤ h / 2)
    (hδ_tube : δ_osc * (20 * Real.sqrt (n : ℝ) + 20) ≤ h / 4)
    (k_r N_nbr : ℕ) (hk_r : 0 < k_r)
    (hN_nbr : ∀ j : net.ι, (Finset.univ.filter fun i : net.ι ↦
      auxDist P Ω (net.center i) (net.center j) ≤ 2 * b * net.ρ).card ≤ N_nbr)
    (K_r δ_r K_next δ_next : ℝ)
    (hKr_le : K_r ≤ K_next) (hδr_ge : δ_next ≤ δ_r) (hKnext_nn : 0 ≤ K_next)
    (hsmall_T_next : τ₀ ^ 2 * K_next ≤ 1 / 2)
    (hsel_r : ∀ (P_in : Fin (N_nbr * k_r) → NullGraph n N)
        (A_in : Fin (N_nbr * k_r) → AffineQGroup n N)
        (X : Fin (N_nbr * k_r) → Fin m → Matrix (Fin n) (Fin n) ℝ)
        (C : Fin (N_nbr * k_r) → Fin m → Matrix (Fin n) (Fin n) ℝ),
        (∀ idx, (∀ r' c', |(P_in idx).B r' c'| ≤ K_r) ∧ (∀ r', |(P_in idx).b r'| ≤ K_r) ∧
                (∀ r' c', |(P_in idx).Z r' c'| ≤ K_r) ∧ (∀ r', |(P_in idx).e r'| ≤ K_r)) →
        (∀ idx, (A_in idx).Within ((50 * b + 5) * (Real.sqrt (N : ℝ) + 1))) →
        (∀ idx α, X idx α ∈ isometrySpace n n) →
        (∀ idx α, C idx α ∈ resolventClosure n) →
        (∀ idx α, δ_r ≤ |(1 - C idx α + (2 : ℝ) • ((X idx α)ᵀ * (P_in idx).B * X idx α) * C idx α).det|) →
        ∃ T₀ : AffineQGroup n N, T₀.Within η ∧
          ∀ (idx : Fin (N_nbr * k_r)) (sub : List (Fin marks.s)), sub.Nodup →
            ∃ G_out : NullGraph n N,
              G_out.toAffineSubspace =
                applyCorrections (fun l ↦ A_in idx (T₀ (marks.marks l))) sub (P_in idx).toAffineSubspace ∧
              ((∀ r' c', |G_out.B r' c'| ≤ K_next) ∧ (∀ r', |G_out.b r'| ≤ K_next) ∧
               (∀ r' c', |G_out.Z r' c'| ≤ K_next) ∧ (∀ r', |G_out.e r'| ≤ K_next)) ∧
              (∀ v, dotProduct (G_out.B.mulVec v) (G_out.B.mulVec v) ≤ K_next ^ 2 * dotProduct v v) ∧
              (∀ α, δ_next < |(1 - C idx α + (2 : ℝ) • ((X idx α)ᵀ * G_out.B * X idx α) * C idx α).det|))
    (st : ChartRoundState net Jp X_pad C_pad k_r K_r δ_r)
    (c : Fin a) (r : ℕ) (hc_val : c.val = r)
    (hcoinc_prev : ∀ j₀ : net.ι, (net.color j₀).val < r →
      ∀ i₁ i₂ : net.ι,
        auxDist P Ω (net.center i₁) (net.center j₀) ≤ 4 * net.ρ →
        auxDist P Ω (net.center i₂) (net.center j₀) ≤ 4 * net.ρ →
        ∀ x ∈ Ω, auxDist P Ω x (net.center j₀) ≤ 2 * net.ρ - 4 * (r : ℝ) * (a' : ℝ) * R₀ * h * net.ρ →
        st.U i₁ x = st.U i₂ x) :
    ∃ st_next : ChartRoundState net Jp X_pad C_pad (k_r * 2 ^ marks.s) K_next δ_next,
      ∀ j₀ : net.ι, (net.color j₀).val < r + 1 →
        ∀ i₁ i₂ : net.ι,
          auxDist P Ω (net.center i₁) (net.center j₀) ≤ 4 * net.ρ →
          auxDist P Ω (net.center i₂) (net.center j₀) ≤ 4 * net.ρ →
          ∀ x ∈ Ω, auxDist P Ω x (net.center j₀) ≤ 2 * net.ρ - 4 * ((r + 1 : ℕ) : ℝ) * (a' : ℝ) * R₀ * h * net.ρ →
          st_next.U i₁ x = st_next.U i₂ x := by
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb_ge1
  have hb_ge10 : 10 ≤ b := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      simpa using Real.sqrt_le_sqrt this
    linarith
  have hρ_pos : 0 < net.ρ := net.hρ_pos
  have hh_le1 : h ≤ 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  have hR₀_pos : 0 < R₀ := by linarith [Nat.cast_nonneg (α := ℝ) n]
  let b' : ℝ := b / 5
  have hb' : 0 < b' := by dsimp only [b']; positivity
  have h20b' : 20 * b' = 4 * b := by dsimp only [b']; ring
  let B_of : net.ι → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦
    {x | ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec (x - net.center i).ofLp)‖ ≤ 4 * b * net.ρ}
  -- Exact physical transition `trans_phys i j : AffineQGroup n N`.
  let trans_phys : net.ι → net.ι → AffineQGroup n N := fun i j ↦
    chartTransPhys hcodim (net.center i) (net.center j) (F (net.center i)) (F (net.center j))
      (P (net.center i)) (P (net.center j)) (Jp i) (Jp j)
      (hJp i) (hJJp i) (hJpJ i) (hJp j) (hJJp j) (hJpJ j) net.ρ hρ_pos.ne'
  -- Helper: if `auxDist c_i c_j ≤ 2 * b * ρ`, then `frozenDist P c_i c_j c_i ≤ 30 * b * ρ` and `trans_phys i j` satisfies `chartTransPhys_bounds`.
  have haux_to_froz : ∀ i x, x ∈ Ω → auxDist P Ω x (net.center i) ≤ 20 * b * net.ρ →
      frozenDist P (net.center i) x (net.center i) ≤ 30 * b * net.ρ := fun i x hxΩ haux ↦ by
    have hlt : auxDist P Ω (net.center i) x < (3 / 4 : ℝ) * (30 * b) * net.ρ := by
      rw [auxDist_symm P Ω]; nlinarith
    exact (net.hcomp_net i).2 x hxΩ hlt
  have htrans_bounds : ∀ i j, auxDist P Ω (net.center i) (net.center j) ≤ 2 * b * net.ρ →
      (trans_phys i j).Within ((50 * b + 5) * (Real.sqrt (N : ℝ) + 1)) ∧
      (∀ p : QSpace n N,
        ‖WithLp.toLp 2 ((trans_phys i j p).2.1 - (1 / 2 : ℝ) • (trans_phys i j p).1)‖ ≤
          ‖WithLp.toLp 2 (p.2.1 - (1 / 2 : ℝ) • p.1)‖ +
          4 * δ_osc * (1 + ‖WithLp.toLp 2 p.1‖ + ‖WithLp.toLp 2 p.2.1‖ + ‖WithLp.toLp 2 p.2.2‖) ∧
        ‖WithLp.toLp 2 (trans_phys i j p).2.2‖ ≤
          ‖WithLp.toLp 2 p.2.2‖ + 2 * δ_osc * (1 + ‖WithLp.toLp 2 p.1‖ + ‖WithLp.toLp 2 p.2.1‖)) := by
    intro i j hij
    have hfroz : frozenDist P (net.center i) (net.center j) (net.center i) ≤ 30 * b * net.ρ :=
      haux_to_froz i (net.center j) (net.hcenter_mem j) (by rw [auxDist_symm P Ω]; nlinarith)
    have hF_t := net.hF_taylor i (net.center j) hfroz
    have hlin_eq : fderiv ℝ F (net.center i) (net.center j - net.center i) =
        WithLp.toLp 2 (((P (net.center i)).J * (P (net.center i)).S).mulVec (net.center j - net.center i).ofLp) := by
      ext r; exact congrFun (hPF (net.center i) (net.hcenter_mem i) (net.center j - net.center i).ofLp) r
    rw [hlin_eq] at hF_t
    have hF_t' : ‖(F (net.center j) - F (net.center i)) -
          WithLp.toLp 2 (((P (net.center i)).J * (P (net.center i)).S).mulVec (net.center j - net.center i).ofLp)‖ ≤
          δ_osc * net.ρ ∧
        ‖WithLp.toLp 2 ((P (net.center i)).T⁻¹.mulVec ((P (net.center i)).Jᵀ.mulVec
          ((F (net.center j) - F (net.center i)) -
            WithLp.toLp 2 (((P (net.center i)).J * (P (net.center i)).S).mulVec (net.center j - net.center i).ofLp)).ofLp))‖ ≤
          δ_osc * net.ρ := hF_t
    exact chartTransPhys_bounds hcodim b net.ρ τ₀ δ_osc hb_pos hρ_pos hτ₀_nn hτ₀_half
      hδ_nn (by linarith) (net.center i) (net.center j) (F (net.center i)) (F (net.center j))
      (P (net.center i)) (P (net.center j)) (Jp i) (Jp j)
      (hJp i) (hJJp i) (hJpJ i) (hJp j) (hJJp j) (hJpJ j)
      (hPT (net.center i) (net.hcenter_mem i)) (hPT (net.center j) (net.hcenter_mem j))
      hfroz (net.hT_osc i (net.center j) hfroz) (net.hJ_osc i (net.center j) hfroz) hF_t'
  -- Group all marks `Fin marks.s` by `a'` mark colors into a `Nodup` list `L_all` of length `marks.s`.
  let L_col : Fin a' → List (Fin marks.s) := fun c' ↦
    (Finset.univ.filter fun l : Fin marks.s ↦ marks.markColor l = c').toList
  have hL_col_nd : ∀ c', (L_col c').Nodup := fun c' ↦ Finset.nodup_toList _
  have hL_col_mem : ∀ c' l, l ∈ L_col c' ↔ marks.markColor l = c' := fun c' l ↦ by
    simp [L_col]
  let L_all : List (Fin marks.s) := (List.finRange a').flatMap L_col
  have hL_all_nd : L_all.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun c' _ ↦ hL_col_nd c', ?_⟩
    exact (List.nodup_finRange a').pairwise_of_forall_ne fun c₁ _ c₂ _ hne ↦ by
      dsimp only [Function.onFun]
      rw [List.disjoint_iff_ne]
      intro l₁ hl₁ l₂ hl₂ heq
      subst heq
      exact hne (((hL_col_mem c₁ l₁).mp hl₁).symm.trans ((hL_col_mem c₂ l₁).mp hl₂))
  have hL_all_mem : ∀ l : Fin marks.s, l ∈ L_all := fun l ↦
    List.mem_flatMap.mpr ⟨marks.markColor l, List.mem_finRange _, (hL_col_mem _ l).mpr rfl⟩
  have hL_all_len : L_all.length = marks.s := by
    have hfin : L_all.toFinset = Finset.univ := by
      ext l; simp [hL_all_mem l]
    have h1 := List.toFinset_card_of_nodup hL_all_nd
    rw [hfin, Finset.card_univ, Fintype.card_fin] at h1
    exact h1.symm
  -- For each active chart `j` of color `c`, collect its `≤ N_nbr` nearby charts `S_nbr j` and select `T₀_j` via `hsel_r`!
  let S_nbr : net.ι → Finset net.ι := fun j ↦
    Finset.univ.filter fun i : net.ι ↦ auxDist P Ω (net.center i) (net.center j) ≤ 2 * b * net.ρ
  have hj_in_Snbr : ∀ j, j ∈ S_nbr j := fun j ↦ by
    simp only [S_nbr, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [auxDist_self P Ω (net.center j) (net.hcenter_mem j)]; positivity
  have hSnbr_pos : ∀ j, 0 < (S_nbr j).card := fun j ↦ Finset.card_pos.mpr ⟨j, hj_in_Snbr j⟩
  -- Build `T₀_of j` and `G_lookup_of j i p sub hsub` for every chart `j` (we only use it when `net.color j = c`).
  have hselect_j : ∀ j : net.ι,
      ∃ (T₀ : AffineQGroup n N), T₀.Within η ∧
        ∀ i ∈ S_nbr j, ∀ (p : Fin k_r) (sub : List (Fin marks.s)), sub.Nodup →
          ∃ G_out : NullGraph n N,
            G_out.toAffineSubspace =
              applyCorrections (fun l ↦ trans_phys i j (T₀ (marks.marks l))) sub (st.G i p).toAffineSubspace ∧
            ((∀ r' c', |G_out.B r' c'| ≤ K_next) ∧ (∀ r', |G_out.b r'| ≤ K_next) ∧
             (∀ r' c', |G_out.Z r' c'| ≤ K_next) ∧ (∀ r', |G_out.e r'| ≤ K_next)) ∧
            (∀ v, dotProduct (G_out.B.mulVec v) (G_out.B.mulVec v) ≤ K_next ^ 2 * dotProduct v v) ∧
            (∀ α, δ_next < |(1 - C_pad i α + (2 : ℝ) • ((X_pad i α)ᵀ * G_out.B * X_pad i α) * C_pad i α).det|) := by
    intro j
    let eS : Fin (S_nbr j).card ≃ {i : net.ι // i ∈ S_nbr j} :=
      (finCongr (Fintype.card_coe (S_nbr j)).symm).trans (Fintype.equivFin {i : net.ι // i ∈ S_nbr j}).symm
    let iOf : Fin N_nbr → net.ι := fun u ↦
      if hu : u.val < (S_nbr j).card then (eS ⟨u.val, hu⟩).1 else j
    have hiOf_mem : ∀ u : Fin N_nbr, iOf u ∈ S_nbr j := fun u ↦ by
      dsimp only [iOf]; split_ifs with hu
      · exact (eS ⟨u.val, hu⟩).2
      · exact hj_in_Snbr j
    let eIdx : Fin (N_nbr * k_r) ≃ Fin N_nbr × Fin k_r := finProdFinEquiv.symm
    let P_in : Fin (N_nbr * k_r) → NullGraph n N := fun idx ↦ st.G (iOf (eIdx idx).1) (eIdx idx).2
    let A_in : Fin (N_nbr * k_r) → AffineQGroup n N := fun idx ↦ trans_phys (iOf (eIdx idx).1) j
    let X_in : Fin (N_nbr * k_r) → Fin m → Matrix (Fin n) (Fin n) ℝ := fun idx ↦ X_pad (iOf (eIdx idx).1)
    let C_in : Fin (N_nbr * k_r) → Fin m → Matrix (Fin n) (Fin n) ℝ := fun idx ↦ C_pad (iOf (eIdx idx).1)
    obtain ⟨T₀, hT₀, houts⟩ := hsel_r P_in A_in X_in C_in
      (fun idx ↦ st.hG_entry (iOf (eIdx idx).1) (eIdx idx).2)
      (fun idx ↦ (htrans_bounds (iOf (eIdx idx).1) j (Finset.mem_filter.mp (hiOf_mem (eIdx idx).1)).2).1)
      (fun idx α ↦ hX_pad (iOf (eIdx idx).1) α)
      (fun idx α ↦ hC_pad (iOf (eIdx idx).1) α)
      (fun idx α ↦ st.hG_det (iOf (eIdx idx).1) (eIdx idx).2 α)
    refine ⟨T₀, hT₀, fun i hi p sub hsub ↦ ?_⟩
    let u₀ : Fin (S_nbr j).card := eS.symm ⟨i, hi⟩
    let u : Fin N_nbr := ⟨u₀.val, lt_of_lt_of_le u₀.isLt (hN_nbr j)⟩
    have hiOf_u : iOf u = i := by
      dsimp only [iOf, u]; rw [dite_eq_left u₀.isLt]
      have := eS.apply_symm_apply ⟨i, hi⟩
      exact congrArg Subtype.val this
    let idx : Fin (N_nbr * k_r) := eIdx.symm (u, p)
    have hidx1 : (eIdx idx).1 = u := by simp [idx]
    have hidx2 : (eIdx idx).2 = p := by simp [idx]
    have hres := houts idx sub hsub
    simpa only [P_in, A_in, X_in, C_in, hidx1, hidx2, hiOf_u] using hres
  let T₀_of : net.ι → AffineQGroup n N := fun j ↦ (hselect_j j).choose
  have hT₀_within : ∀ j, (T₀_of j).Within η := fun j ↦ (hselect_j j).choose_spec.1
  -- Physical mark points `(p_mark j l, q_mark j l)` and shared local correction balls `D_loc j l`!
  let p_mark : net.ι → Fin marks.s → EuclideanSpace ℝ (Fin n) := fun j l ↦
    chartQToX (net.center j) (P (net.center j)) net.ρ (T₀_of j (marks.marks l))
  let q_mark : net.ι → Fin marks.s → EuclideanSpace ℝ (Fin N) := fun j l ↦
    chartQToY (F (net.center j)) (P (net.center j)) (Jp j) net.ρ (T₀_of j (marks.marks l))
  let D_loc : net.ι → Fin marks.s → Set (EuclideanSpace ℝ (Fin n)) := fun j l ↦
    {x | ‖WithLp.toLp 2 ((P (net.center j)).T.mulVec (x - p_mark j l).ofLp)‖ ≤ (5 / 4 : ℝ) * R₀ * h * net.ρ}
  -- Geometric properties of `p_mark j l` and `D_loc j l`!
  have hl2_le_pi : ∀ {d : ℕ} (hd : d ≤ N) (v : Fin d → ℝ),
      ‖WithLp.toLp 2 v‖ ≤ Real.sqrt (N : ℝ) * ‖v‖ := fun {d} hd v ↦ by
    have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ (Real.sqrt (N : ℝ) * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), EuclideanSpace.norm_sq_eq]
      calc ∑ k : Fin d, ‖v k‖ ^ 2
          ≤ ∑ _k : Fin d, ‖v‖ ^ 2 := Finset.sum_le_sum fun k _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v k) 2
        _ = (d : ℝ) * ‖v‖ ^ 2 := by simp
        _ ≤ (N : ℝ) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (sq_nonneg _)
    nlinarith [norm_nonneg (WithLp.toLp 2 v), mul_nonneg (Real.sqrt_nonneg (N : ℝ)) (norm_nonneg v)]
  have hpi_le_l2 : ∀ {d : ℕ} (v : Fin d → ℝ), ‖v‖ ≤ ‖WithLp.toLp 2 v‖ := fun v ↦ by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro k
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 v) k
  -- Bound `T₀_of j (marks.marks l)` displacement from `marks.marks l` in `L²` norm (`≤ h / 2`)!
  have hT₀_mark_shift : ∀ j l,
      let d := T₀_of j (marks.marks l) - marks.marks l
      ‖WithLp.toLp 2 d.1‖ ≤ h / 2 ∧ ‖WithLp.toLp 2 d.2.1‖ ≤ h / 2 ∧ ‖WithLp.toLp 2 d.2.2‖ ≤ h / 2 := by
    intro j l d
    have hml_u : ‖(marks.marks l).1‖ ≤ 5 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)]
      intro k; rw [Real.norm_eq_abs]; linarith [marks.hmarks_u_bound l k]
    have hml_v : ‖(marks.marks l).2.1‖ ≤ ((n : ℝ) + 1) * h + 5 / 2 := by
      have h1 : ‖(marks.marks l).2.1 - (1 / 2 : ℝ) • (marks.marks l).1‖ ≤ ((n : ℝ) + 1) * h :=
        (hpi_le_l2 _).trans (marks.hmarks_tube l).1
      have h2 : ‖(marks.marks l).2.1‖ ≤ ‖(marks.marks l).2.1 - (1 / 2 : ℝ) • (marks.marks l).1‖ +
          (1 / 2 : ℝ) * ‖(marks.marks l).1‖ := by
        have ht := norm_add_le ((marks.marks l).2.1 - (1 / 2 : ℝ) • (marks.marks l).1) ((1 / 2 : ℝ) • (marks.marks l).1)
        rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht; exact ht
      linarith
    have hml_w : ‖(marks.marks l).2.2‖ ≤ h := (hpi_le_l2 _).trans (marks.hmarks_tube l).2
    have hq_norm : 1 + qCompNorm (marks.marks l) ≤ 20 * ((n : ℝ) + 1) + 20 := by
      dsimp only [qCompNorm]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hshift := (AffineQGroup.within_iff_qCompNorm (T₀_of j) η).mp (hT₀_within j) (marks.marks l)
    have hbound_all : Real.sqrt (N : ℝ) * qCompNorm d ≤ h / 2 := by
      have h1 : Real.sqrt (N : ℝ) * qCompNorm d ≤ Real.sqrt (N : ℝ) * (η * (1 + qCompNorm (marks.marks l))) :=
        mul_le_mul_of_nonneg_left hshift (Real.sqrt_nonneg _)
      have h2 : Real.sqrt (N : ℝ) * (η * (1 + qCompNorm (marks.marks l))) ≤
          η * (Real.sqrt (N : ℝ) + 1) * (20 * ((n : ℝ) + 1) + 20) := by
        have ha : Real.sqrt (N : ℝ) ≤ Real.sqrt (N : ℝ) + 1 := by linarith
        have hnn : 0 ≤ η * (1 + qCompNorm (marks.marks l)) := mul_nonneg hη_nn (by linarith [qCompNorm_nonneg (marks.marks l)])
        calc Real.sqrt (N : ℝ) * (η * (1 + qCompNorm (marks.marks l)))
            ≤ (Real.sqrt (N : ℝ) + 1) * (η * (20 * ((n : ℝ) + 1) + 20)) :=
              mul_le_mul ha (mul_le_mul_of_nonneg_left hq_norm hη_nn) hnn (by positivity)
          _ = η * (Real.sqrt (N : ℝ) + 1) * (20 * ((n : ℝ) + 1) + 20) := by ring
      exact h1.trans (h2.trans hη_tube)
    refine ⟨?_, ?_, ?_⟩
    · exact (hl2_le_pi hcodim.le d.1).trans ((mul_le_mul_of_nonneg_left
        (by dsimp only [qCompNorm]; linarith [norm_nonneg d.2.1, norm_nonneg d.2.2]) (Real.sqrt_nonneg _)).trans hbound_all)
    · exact (hl2_le_pi hcodim.le d.2.1).trans ((mul_le_mul_of_nonneg_left
        (by dsimp only [qCompNorm]; linarith [norm_nonneg d.1, norm_nonneg d.2.2]) (Real.sqrt_nonneg _)).trans hbound_all)
    · exact (hl2_le_pi (Nat.sub_le N n) d.2.2).trans ((mul_le_mul_of_nonneg_left
        (by dsimp only [qCompNorm]; linarith [norm_nonneg d.1, norm_nonneg d.2.1]) (Real.sqrt_nonneg _)).trans hbound_all)
  -- Bound `‖T_j (p_mark j l - c_j)‖ ≤ 0.5 * b * ρ`, `auxDist x c_j ≤ 0.75 * b * ρ` on `D_loc j l`,
  -- and `D_loc j l ⊆ B_of i` for all `i ∈ S_nbr j`!
  have hpmark_froz : ∀ j l, frozenDist P (net.center j) (p_mark j l) (net.center j) ≤ (1 / 2 : ℝ) * b * net.ρ := by
    intro j l
    have hTj_unit : IsUnit (P (net.center j)).T := by
      rw [← Matrix.mulVec_injective_iff_isUnit]
      intro u v huv; by_contra hne
      have hpos := (P (net.center j)).hT_pos (u - v) (sub_ne_zero.mpr hne)
      rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
    have hTj_mul_inv : (P (net.center j)).T * (P (net.center j)).T⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hTj_unit)
    let q := T₀_of j (marks.marks l)
    have hTdx : (P (net.center j)).T.mulVec (p_mark j l - net.center j).ofLp =
        net.ρ • (q.1 + ((P (net.center j)).T * (P (net.center j)).T).mulVec q.2.1) := by
      have hsub : (p_mark j l - net.center j).ofLp =
          net.ρ • (P (net.center j)).T⁻¹.mulVec (q.1 + ((P (net.center j)).T * (P (net.center j)).T).mulVec q.2.1) := by
        ext k; simp [p_mark, q, chartQToX]
      rw [hsub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hTj_mul_inv, Matrix.one_mulVec]
    have hT2_q : ∀ v : Fin n → ℝ, ‖WithLp.toLp 2 (((P (net.center j)).T * (P (net.center j)).T).mulVec v)‖ ≤
        (1 / 4 : ℝ) * ‖WithLp.toLp 2 v‖ := fun v ↦ by
      have hTn : ∀ w : Fin n → ℝ, ‖WithLp.toLp 2 ((P (net.center j)).T.mulVec w)‖ ≤ τ₀ * ‖WithLp.toLp 2 w‖ := fun w ↦ by
        have hsq : ‖WithLp.toLp 2 ((P (net.center j)).T.mulVec w)‖ ^ 2 ≤ (τ₀ * ‖WithLp.toLp 2 w‖) ^ 2 := by
          rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simpa [dotProduct, Real.norm_eq_abs, sq] using hPT (net.center j) (net.hcenter_mem j) w
        nlinarith [norm_nonneg (WithLp.toLp 2 ((P (net.center j)).T.mulVec w)), mul_nonneg hτ₀_nn (norm_nonneg (WithLp.toLp 2 w))]
      rw [← Matrix.mulVec_mulVec]
      calc ‖WithLp.toLp 2 ((P (net.center j)).T.mulVec ((P (net.center j)).T.mulVec v))‖
          ≤ τ₀ * ‖WithLp.toLp 2 ((P (net.center j)).T.mulVec v)‖ := hTn _
        _ ≤ τ₀ * (τ₀ * ‖WithLp.toLp 2 v‖) := mul_le_mul_of_nonneg_left (hTn v) hτ₀_nn
        _ = τ₀ ^ 2 * ‖WithLp.toLp 2 v‖ := by ring
        _ ≤ (1 / 4 : ℝ) * ‖WithLp.toLp 2 v‖ := mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
    have hmu_l2 : ‖WithLp.toLp 2 (marks.marks l).1‖ ≤ 3.5 * Real.sqrt (n : ℝ) := by
      have hsq : ‖WithLp.toLp 2 (marks.marks l).1‖ ^ 2 ≤ (3.5 * Real.sqrt (n : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), EuclideanSpace.norm_sq_eq]
        calc ∑ k : Fin n, ‖(marks.marks l).1 k‖ ^ 2
            ≤ ∑ _k : Fin n, (3.5 : ℝ) ^ 2 := Finset.sum_le_sum fun k _ ↦ by
              rw [Real.norm_eq_abs]
              have h1 := marks.hmarks_u_bound l k
              have h2 : |(marks.marks l).1 k| ≤ 3.5 := by
                have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
                nlinarith [hR₀_bound, hR₀h_small, hh]
              exact sq_le_sq' (by linarith [abs_nonneg ((marks.marks l).1 k)]) h2
          _ = (n : ℝ) * (3.5 : ℝ) ^ 2 := by simp
          _ = (3.5 : ℝ) ^ 2 * (n : ℝ) := by ring
      nlinarith [norm_nonneg (WithLp.toLp 2 (marks.marks l).1), Real.sqrt_nonneg (n : ℝ)]
    have hq1_l2 : ‖WithLp.toLp 2 q.1‖ ≤ 3.5 * Real.sqrt (n : ℝ) + h / 2 := by
      have heq : q.1 = (marks.marks l).1 + (T₀_of j (marks.marks l) - marks.marks l).1 := by ext k; simp [q]
      rw [heq]; linarith [l2_norm_add_le (marks.marks l).1 (T₀_of j (marks.marks l) - marks.marks l).1, (hT₀_mark_shift j l).1]
    have hq2_l2 : ‖WithLp.toLp 2 q.2.1‖ ≤ (1 / 2 : ℝ) * (3.5 * Real.sqrt (n : ℝ)) + ((n : ℝ) + 1) * h + h / 2 := by
      have heq : q.2.1 = (1 / 2 : ℝ) • (marks.marks l).1 +
          ((marks.marks l).2.1 - (1 / 2 : ℝ) • (marks.marks l).1) +
          (T₀_of j (marks.marks l) - marks.marks l).2.1 := by ext k; simp [q]
      rw [heq]
      have h1 := l2_norm_add_le ((1 / 2 : ℝ) • (marks.marks l).1 + ((marks.marks l).2.1 - (1 / 2 : ℝ) • (marks.marks l).1))
        (T₀_of j (marks.marks l) - marks.marks l).2.1
      have h2 := l2_norm_add_le ((1 / 2 : ℝ) • (marks.marks l).1) ((marks.marks l).2.1 - (1 / 2 : ℝ) • (marks.marks l).1)
      rw [l2_norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h2
      linarith [(marks.hmarks_tube l).1, (hT₀_mark_shift j l).2.1]
    have hnorm_sum : ‖WithLp.toLp 2 (q.1 + ((P (net.center j)).T * (P (net.center j)).T).mulVec q.2.1)‖ ≤ (1 / 2 : ℝ) * b := by
      have h1 := l2_norm_add_le q.1 (((P (net.center j)).T * (P (net.center j)).T).mulVec q.2.1)
      have h2 := hT2_q q.2.1
      have hsqn : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        simpa using Real.sqrt_le_sqrt this
      nlinarith
    change ‖WithLp.toLp 2 ((P (net.center j)).T.mulVec (p_mark j l - net.center j).ofLp)‖ ≤ (1 / 2 : ℝ) * b * net.ρ
    rw [hTdx, l2_norm_smul, abs_of_pos hρ_pos]
    nlinarith
  have hDloc_aux_j : ∀ j l x, x ∈ D_loc j l →
      frozenDist P (net.center j) x (net.center j) ≤ (3 / 5 : ℝ) * b * net.ρ ∧
      auxDist P Ω x (net.center j) ≤ (3 / 4 : ℝ) * b * net.ρ := by
    intro j l x hx
    have htri : frozenDist P (net.center j) x (net.center j) ≤
        frozenDist P (net.center j) x (p_mark j l) + frozenDist P (net.center j) (p_mark j l) (net.center j) := by
      have h1 : (x - net.center j).ofLp = (x - p_mark j l).ofLp + (p_mark j l - net.center j).ofLp := by
        ext k; simp
      change ‖WithLp.toLp 2 ((P (net.center j)).T.mulVec (x - net.center j).ofLp)‖ ≤ _
      rw [h1, Matrix.mulVec_add]; exact l2_norm_add_le _ _
    have hfx : frozenDist P (net.center j) x (net.center j) ≤ (3 / 5 : ℝ) * b * net.ρ := by
      have hx' : frozenDist P (net.center j) x (p_mark j l) ≤ (5 / 4 : ℝ) * R₀ * h * net.ρ := hx
      have h1 := hpmark_froz j l
      have h2 : (5 / 4 : ℝ) * R₀ * h * net.ρ ≤ (1 / 10 : ℝ) * b * net.ρ := by nlinarith
      linarith
    have haux := ((net.hcomp_net j).1 x (net.center j) (by nlinarith) (by simp [frozenDist]; positivity)).2.2.2
    exact ⟨hfx, by linarith⟩
  -- For `i ∈ S_nbr j`, `D_loc j l ⊆ B_of i`, `D_loc j l` is compact, convex, nontrivial, and satisfies `hD_far`!
  have hDloc_geom : ∀ j l,
      IsCompact (D_loc j l) ∧ Convex ℝ (D_loc j l) ∧ p_mark j l ∈ D_loc j l ∧
      (∃ x ∈ D_loc j l, x ≠ p_mark j l) := by
    intro j l
    have hTj_unit : IsUnit (P (net.center j)).T := by
      rw [← Matrix.mulVec_injective_iff_isUnit]
      intro u v huv; by_contra hne
      have hpos := (P (net.center j)).hT_pos (u - v) (sub_ne_zero.mpr hne)
      rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
    have hTj_det := (Matrix.isUnit_iff_isUnit_det _).mp hTj_unit
    let rD : ℝ := (5 / 4 : ℝ) * R₀ * h * net.ρ
    have hrD_pos : 0 < rD := by dsimp only [rD]; positivity
    let linTinv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      Matrix.toEuclideanLin (P (net.center j)).T⁻¹
    have hDeq : D_loc j l = (fun w ↦ p_mark j l + linTinv w) '' Metric.closedBall 0 rD := by
      ext x; constructor
      · intro hx
        have hx' : ‖WithLp.toLp 2 ((P (net.center j)).T.mulVec (x - p_mark j l).ofLp)‖ ≤ rD := hx
        refine ⟨WithLp.toLp 2 ((P (net.center j)).T.mulVec (x - p_mark j l).ofLp),
          by rw [Metric.mem_closedBall, dist_zero_right]; exact hx', ?_⟩
        ext k
        change (p_mark j l).ofLp k + ((P (net.center j)).T⁻¹.mulVec ((P (net.center j)).T.mulVec (x - p_mark j l).ofLp)) k = x.ofLp k
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hTj_det, Matrix.one_mulVec]
        simp only [PiLp.sub_apply]; ring
      · rintro ⟨w, hw, rfl⟩
        have h1 : (P (net.center j)).T.mulVec (p_mark j l + linTinv w - p_mark j l).ofLp = w.ofLp := by
          rw [add_sub_cancel_left]
          change (P (net.center j)).T.mulVec ((P (net.center j)).T⁻¹.mulVec w.ofLp) = w.ofLp
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hTj_det, Matrix.one_mulVec]
        change ‖WithLp.toLp 2 ((P (net.center j)).T.mulVec (p_mark j l + linTinv w - p_mark j l).ofLp)‖ ≤ rD
        rw [h1]; simpa [Metric.mem_closedBall, dist_zero_right] using hw
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hDeq]; exact (isCompact_closedBall 0 rD).image (continuous_const.add linTinv.continuous_of_finiteDimensional)
    · rw [hDeq]
      let affD : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
        linTinv.toAffineMap + AffineMap.const ℝ _ (p_mark j l)
      have heq : (fun w ↦ p_mark j l + linTinv w) = affD := funext fun w ↦ by simp [affD, add_comm]
      rw [heq]; exact (convex_closedBall 0 rD).affine_image affD
    · change ‖WithLp.toLp 2 ((P (net.center j)).T.mulVec (p_mark j l - p_mark j l).ofLp)‖ ≤ rD
      simp [hrD_pos.le]
    · let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn_pos⟩ (rD / 2)
      refine ⟨p_mark j l + linTinv e0, ?_, ?_⟩
      · rw [hDeq]; refine ⟨e0, ?_, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have he0 : ‖e0‖ = rD / 2 := by
          have hsq : ‖e0‖ ^ 2 = (rD / 2) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            rw [Finset.sum_eq_single ⟨0, hn_pos⟩]
            · simp [e0, EuclideanSpace.single, Real.norm_eq_abs]; rw [abs_of_pos hrD_pos]
            · intro k _ hk; simp [e0, EuclideanSpace.single, hk]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          nlinarith [norm_nonneg e0, hrD_pos]
        linarith
      · intro h0
        have hlin0 : linTinv e0 = 0 := by simpa using h0
        have he0_0 : e0 = 0 := by
          ext k
          have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ ((P (net.center j)).T.mulVec w.ofLp) k) hlin0
          have h2 : (linTinv e0).ofLp = (P (net.center j)).T⁻¹.mulVec e0.ofLp := rfl
          rw [h2, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hTj_det, Matrix.one_mulVec] at h1
          simpa using h1
        have hval := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp ⟨0, hn_pos⟩) he0_0
        simp [e0] at hval; linarith
  have hDloc_sub_B : ∀ j, ∀ i ∈ S_nbr j, ∀ l, D_loc j l ⊆ B_of i := by
    intro j i hi l x hx
    have haux_j := (hDloc_aux_j j l x hx).2
    have haux_ij : auxDist P Ω (net.center i) (net.center j) ≤ 2 * b * net.ρ := (Finset.mem_filter.mp hi).2
    have hxΩ : x ∈ Ω := ((net.hcomp_net j).1 x (net.center j) (by nlinarith [(hDloc_aux_j j l x hx).1])
      (by simp [frozenDist]; positivity)).1
    have haux_i : auxDist P Ω x (net.center i) ≤ (11 / 4 : ℝ) * b * net.ρ := by
      have htri := auxDist_triangle P Ω hxΩ (net.hcenter_mem j) (net.hcenter_mem i)
      rw [auxDist_symm P Ω (net.center j) (net.center i)] at htri
      linarith
    have hfroz_i : frozenDist P (net.center i) x (net.center i) ≤ 30 * b * net.ρ :=
      haux_to_froz i x hxΩ (by nlinarith)
    have hcomp_i := ((net.hcomp_net i).1 x (net.center i) hfroz_i (by simp [frozenDist]; positivity)).2.2.1
    change frozenDist P (net.center i) x (net.center i) ≤ 4 * b * net.ρ
    linarith
  have hDloc_far_i : ∀ j, ∀ i ∈ S_nbr j, ∀ l, ∀ x ∈ B_of i, x ∉ interior (D_loc j l) →
      R₀ * h * net.ρ ≤ ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec (x - p_mark j l).ofLp)‖ := by
    intro j i hi l x hxB hni
    -- Since `x ∉ interior (D_loc j l)`, `‖T_j (x - p_mark j l)‖ ≥ (5/4) * R₀ * h * ρ`.
    have hge_j : (5 / 4 : ℝ) * R₀ * h * net.ρ ≤ ‖WithLp.toLp 2 ((P (net.center j)).T.mulVec (x - p_mark j l).ofLp)‖ := by
      by_contra hlt
      push Not at hlt
      let U_open : Set (EuclideanSpace ℝ (Fin n)) :=
        {y | ‖WithLp.toLp 2 ((P (net.center j)).T.mulVec (y - p_mark j l).ofLp)‖ < (5 / 4 : ℝ) * R₀ * h * net.ρ}
      have hU_open : IsOpen U_open := by
        have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
            ‖Matrix.toEuclideanLin (P (net.center j)).T (y - p_mark j l)‖) :=
          ((Matrix.toEuclideanLin (P (net.center j)).T).continuous_of_finiteDimensional.comp
            (continuous_id.sub continuous_const)).norm
        exact isOpen_lt hcont continuous_const
      have hU_sub : U_open ⊆ D_loc j l := fun y hy ↦ by
        change ‖WithLp.toLp 2 ((P (net.center j)).T.mulVec (y - p_mark j l).ofLp)‖ ≤ _
        exact le_of_lt hy
      exact hni (mem_interior.mpr ⟨U_open, hU_sub, hU_open, hlt⟩)
    -- Compare `T_j` and `T_i` using `net.hT_osc i (center j)` (since `δ_osc ≤ 1/8`):
    have haux_ij : auxDist P Ω (net.center i) (net.center j) ≤ 2 * b * net.ρ := (Finset.mem_filter.mp hi).2
    have hfroz_ij : frozenDist P (net.center i) (net.center j) (net.center i) ≤ 30 * b * net.ρ :=
      haux_to_froz i (net.center j) (net.hcenter_mem j) (by rw [auxDist_symm P Ω]; nlinarith)
    have hTi_unit : IsUnit (P (net.center i)).T := by
      rw [← Matrix.mulVec_injective_iff_isUnit]
      intro u v huv; by_contra hne
      have hpos := (P (net.center i)).hT_pos (u - v) (sub_ne_zero.mpr hne)
      rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
    have hTi_inv_mul : (P (net.center i)).T⁻¹ * (P (net.center i)).T = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hTi_unit)
    let w := (P (net.center i)).T.mulVec (x - p_mark j l).ofLp
    have hsplit : (P (net.center j)).T.mulVec (x - p_mark j l).ofLp =
        w + (((P (net.center j)).T - (P (net.center i)).T) * (P (net.center i)).T⁻¹).mulVec w := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec _ (((P (net.center j)).T - (P (net.center i)).T) * (P (net.center i)).T⁻¹) (P (net.center i)).T,
        Matrix.mul_assoc, hTi_inv_mul, Matrix.mul_one, Matrix.sub_mulVec]; abel
    have h1 : ‖WithLp.toLp 2 ((P (net.center j)).T.mulVec (x - p_mark j l).ofLp)‖ ≤ (1 + δ_osc) * ‖WithLp.toLp 2 w‖ := by
      rw [hsplit]
      have ht1 := l2_norm_add_le w ((((P (net.center j)).T - (P (net.center i)).T) * (P (net.center i)).T⁻¹).mulVec w)
      have ht2 := (net.hT_osc i (net.center j) hfroz_ij).1 w
      linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 w)]
  -- Pairwise disjointness of `D_loc j l` within each mark color `c' : Fin a'`:
  have hDloc_disj : ∀ j c', ∀ l₁ ∈ L_col c', ∀ l₂ ∈ L_col c', l₁ ≠ l₂ →
      Disjoint (D_loc j l₁) (D_loc j l₂) := by
    intro j c' l₁ hl₁ l₂ hl₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hcol : marks.markColor l₁ = marks.markColor l₂ :=
      ((hL_col_mem c' l₁).mp hl₁).trans ((hL_col_mem c' l₂).mp hl₂).symm
    have hsep_u : 10 * R₀ * h < ‖WithLp.toLp 2 ((marks.marks l₁).1 - (marks.marks l₂).1)‖ :=
      marks.hcolor_sep l₁ l₂ hcol hne
    have hTj_unit : IsUnit (P (net.center j)).T := by
      rw [← Matrix.mulVec_injective_iff_isUnit]
      intro u v huv; by_contra hne'
      have hpos := (P (net.center j)).hT_pos (u - v) (sub_ne_zero.mpr hne')
      rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
    have hTj_mul_inv : (P (net.center j)).T * (P (net.center j)).T⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hTj_unit)
    have htri : ‖WithLp.toLp 2 ((P (net.center j)).T.mulVec (p_mark j l₁ - p_mark j l₂).ofLp)‖ ≤
        (5 / 2 : ℝ) * R₀ * h * net.ρ := by
      have hsub : (p_mark j l₁ - p_mark j l₂).ofLp = (x - p_mark j l₂).ofLp - (x - p_mark j l₁).ofLp := by
        ext k; simp
      rw [hsub, Matrix.mulVec_sub]
      have h1 := l2_norm_sub_le ((P (net.center j)).T.mulVec (x - p_mark j l₂).ofLp)
        ((P (net.center j)).T.mulVec (x - p_mark j l₁).ofLp)
      have hx1' : ‖WithLp.toLp 2 ((P (net.center j)).T.mulVec (x - p_mark j l₁).ofLp)‖ ≤ (5 / 4 : ℝ) * R₀ * h * net.ρ := hx₁
      have hx2' : ‖WithLp.toLp 2 ((P (net.center j)).T.mulVec (x - p_mark j l₂).ofLp)‖ ≤ (5 / 4 : ℝ) * R₀ * h * net.ρ := hx₂
      linarith
    let q₁ := T₀_of j (marks.marks l₁)
    let q₂ := T₀_of j (marks.marks l₂)
    have hTdiff : (P (net.center j)).T.mulVec (p_mark j l₁ - p_mark j l₂).ofLp =
        net.ρ • ((q₁.1 - q₂.1) + ((P (net.center j)).T * (P (net.center j)).T).mulVec (q₁.2.1 - q₂.2.1)) := by
      have hsub : (p_mark j l₁ - p_mark j l₂).ofLp =
          net.ρ • (P (net.center j)).T⁻¹.mulVec
            ((q₁.1 - q₂.1) + ((P (net.center j)).T * (P (net.center j)).T).mulVec (q₁.2.1 - q₂.2.1)) := by
        ext k; simp only [p_mark, q₁, q₂, chartQToX, Matrix.mulVec_add, Matrix.mulVec_sub,
          PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hsub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hTj_mul_inv, Matrix.one_mulVec]
    rw [hTdiff, l2_norm_smul, abs_of_pos hρ_pos] at htri
    have hle_u : ‖WithLp.toLp 2 ((q₁.1 - q₂.1) + ((P (net.center j)).T * (P (net.center j)).T).mulVec (q₁.2.1 - q₂.2.1))‖ ≤
        (5 / 2 : ℝ) * R₀ * h := by nlinarith
    have hT2_le : ‖WithLp.toLp 2 (((P (net.center j)).T * (P (net.center j)).T).mulVec (q₁.2.1 - q₂.2.1))‖ ≤
        (1 / 4 : ℝ) * ‖WithLp.toLp 2 (q₁.2.1 - q₂.2.1)‖ := by
      have hTn : ∀ w : Fin n → ℝ, ‖WithLp.toLp 2 ((P (net.center j)).T.mulVec w)‖ ≤ τ₀ * ‖WithLp.toLp 2 w‖ := fun w ↦ by
        have hsq : ‖WithLp.toLp 2 ((P (net.center j)).T.mulVec w)‖ ^ 2 ≤ (τ₀ * ‖WithLp.toLp 2 w‖) ^ 2 := by
          rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simpa [dotProduct, Real.norm_eq_abs, sq] using hPT (net.center j) (net.hcenter_mem j) w
        nlinarith [norm_nonneg (WithLp.toLp 2 ((P (net.center j)).T.mulVec w)), mul_nonneg hτ₀_nn (norm_nonneg (WithLp.toLp 2 w))]
      rw [← Matrix.mulVec_mulVec]
      calc ‖WithLp.toLp 2 ((P (net.center j)).T.mulVec ((P (net.center j)).T.mulVec (q₁.2.1 - q₂.2.1)))‖
          ≤ τ₀ * ‖WithLp.toLp 2 ((P (net.center j)).T.mulVec (q₁.2.1 - q₂.2.1))‖ := hTn _
        _ ≤ τ₀ * (τ₀ * ‖WithLp.toLp 2 (q₁.2.1 - q₂.2.1)‖) := mul_le_mul_of_nonneg_left (hTn _) hτ₀_nn
        _ = τ₀ ^ 2 * ‖WithLp.toLp 2 (q₁.2.1 - q₂.2.1)‖ := by ring
        _ ≤ (1 / 4 : ℝ) * ‖WithLp.toLp 2 (q₁.2.1 - q₂.2.1)‖ := mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
    have hq1_diff : ‖WithLp.toLp 2 ((marks.marks l₁).1 - (marks.marks l₂).1)‖ ≤ ‖WithLp.toLp 2 (q₁.1 - q₂.1)‖ + h := by
      have heq : (marks.marks l₁).1 - (marks.marks l₂).1 =
          (q₁.1 - q₂.1) - (T₀_of j (marks.marks l₁) - marks.marks l₁).1 +
          (T₀_of j (marks.marks l₂) - marks.marks l₂).1 := by
        ext k; simp only [q₁, q₂, Prod.fst_sub, Pi.sub_apply, Pi.add_apply]; ring
      rw [heq]
      have h1 := l2_norm_add_le ((q₁.1 - q₂.1) - (T₀_of j (marks.marks l₁) - marks.marks l₁).1)
        (T₀_of j (marks.marks l₂) - marks.marks l₂).1
      have h2 := l2_norm_sub_le (q₁.1 - q₂.1) (T₀_of j (marks.marks l₁) - marks.marks l₁).1
      linarith [(hT₀_mark_shift j l₁).1, (hT₀_mark_shift j l₂).1]
    have hq2_diff : ‖WithLp.toLp 2 (q₁.2.1 - q₂.2.1)‖ ≤
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 (q₁.1 - q₂.1)‖ + (2 * (n : ℝ) + 4) * h := by
      have heq : q₁.2.1 - q₂.2.1 = (1 / 2 : ℝ) • (q₁.1 - q₂.1) +
          ((marks.marks l₁).2.1 - (1 / 2 : ℝ) • (marks.marks l₁).1) -
          ((marks.marks l₂).2.1 - (1 / 2 : ℝ) • (marks.marks l₂).1) +
          ((T₀_of j (marks.marks l₁) - marks.marks l₁).2.1 - (1 / 2 : ℝ) • (T₀_of j (marks.marks l₁) - marks.marks l₁).1) -
          ((T₀_of j (marks.marks l₂) - marks.marks l₂).2.1 - (1 / 2 : ℝ) • (T₀_of j (marks.marks l₂) - marks.marks l₂).1) := by
        ext k; simp only [q₁, q₂, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq]
      have h1 := l2_norm_sub_le
        ((1 / 2 : ℝ) • (q₁.1 - q₂.1) + ((marks.marks l₁).2.1 - (1 / 2 : ℝ) • (marks.marks l₁).1) -
          ((marks.marks l₂).2.1 - (1 / 2 : ℝ) • (marks.marks l₂).1) +
          ((T₀_of j (marks.marks l₁) - marks.marks l₁).2.1 - (1 / 2 : ℝ) • (T₀_of j (marks.marks l₁) - marks.marks l₁).1))
        ((T₀_of j (marks.marks l₂) - marks.marks l₂).2.1 - (1 / 2 : ℝ) • (T₀_of j (marks.marks l₂) - marks.marks l₂).1)
      have h2 := l2_norm_add_le
        ((1 / 2 : ℝ) • (q₁.1 - q₂.1) + ((marks.marks l₁).2.1 - (1 / 2 : ℝ) • (marks.marks l₁).1) -
          ((marks.marks l₂).2.1 - (1 / 2 : ℝ) • (marks.marks l₂).1))
        ((T₀_of j (marks.marks l₁) - marks.marks l₁).2.1 - (1 / 2 : ℝ) • (T₀_of j (marks.marks l₁) - marks.marks l₁).1)
      have h3 := l2_norm_sub_le
        ((1 / 2 : ℝ) • (q₁.1 - q₂.1) + ((marks.marks l₁).2.1 - (1 / 2 : ℝ) • (marks.marks l₁).1))
        ((marks.marks l₂).2.1 - (1 / 2 : ℝ) • (marks.marks l₂).1)
      have h4 := l2_norm_add_le ((1 / 2 : ℝ) • (q₁.1 - q₂.1)) ((marks.marks l₁).2.1 - (1 / 2 : ℝ) • (marks.marks l₁).1)
      rw [l2_norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h4
      have hs1 := l2_norm_sub_le (T₀_of j (marks.marks l₁) - marks.marks l₁).2.1
        ((1 / 2 : ℝ) • (T₀_of j (marks.marks l₁) - marks.marks l₁).1)
      rw [l2_norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hs1
      have hs2 := l2_norm_sub_le (T₀_of j (marks.marks l₂) - marks.marks l₂).2.1
        ((1 / 2 : ℝ) • (T₀_of j (marks.marks l₂) - marks.marks l₂).1)
      rw [l2_norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hs2
      linarith [(marks.hmarks_tube l₁).1, (marks.hmarks_tube l₂).1,
        (hT₀_mark_shift j l₁).1, (hT₀_mark_shift j l₁).2.1,
        (hT₀_mark_shift j l₂).1, (hT₀_mark_shift j l₂).2.1]
    have hrev : ‖WithLp.toLp 2 (q₁.1 - q₂.1)‖ -
        ‖WithLp.toLp 2 (((P (net.center j)).T * (P (net.center j)).T).mulVec (q₁.2.1 - q₂.2.1))‖ ≤
        ‖WithLp.toLp 2 ((q₁.1 - q₂.1) + ((P (net.center j)).T * (P (net.center j)).T).mulVec (q₁.2.1 - q₂.2.1))‖ := by
      have ht := l2_norm_sub_le ((q₁.1 - q₂.1) + ((P (net.center j)).T * (P (net.center j)).T).mulVec (q₁.2.1 - q₂.2.1))
        (((P (net.center j)).T * (P (net.center j)).T).mulVec (q₁.2.1 - q₂.2.1))
      have heq : (q₁.1 - q₂.1) + ((P (net.center j)).T * (P (net.center j)).T).mulVec (q₁.2.1 - q₂.2.1) -
          ((P (net.center j)).T * (P (net.center j)).T).mulVec (q₁.2.1 - q₂.2.1) = q₁.1 - q₂.1 := by abel
      rw [heq] at ht; linarith
    nlinarith
  -- Tube bound for `trans_phys i j (T₀_of j (marks.marks l))` when `i ∈ S_nbr j`:
  have ha_tube_ij : ∀ j, ∀ i ∈ S_nbr j, ∀ l : Fin marks.s,
      let a_pt := trans_phys i j (T₀_of j (marks.marks l))
      ‖WithLp.toLp 2 (a_pt.2.1 - (1 / 2 : ℝ) • a_pt.1)‖ ≤ (8 * (n : ℝ) + 6) * h ∧
      ‖WithLp.toLp 2 a_pt.2.2‖ ≤ (8 * (n : ℝ) + 6) * h := by
    intro j i hi l a_pt
    have htb := (htrans_bounds i j (Finset.mem_filter.mp hi).2).2 (T₀_of j (marks.marks l))
    let q := T₀_of j (marks.marks l)
    have hq_tube1 : ‖WithLp.toLp 2 (q.2.1 - (1 / 2 : ℝ) • q.1)‖ ≤ ((n : ℝ) + 2) * h := by
      have heq : q.2.1 - (1 / 2 : ℝ) • q.1 =
          ((marks.marks l).2.1 - (1 / 2 : ℝ) • (marks.marks l).1) +
          (T₀_of j (marks.marks l) - marks.marks l).2.1 -
          (1 / 2 : ℝ) • (T₀_of j (marks.marks l) - marks.marks l).1 := by
        ext k; simp only [q, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq]
      have h1 := l2_norm_sub_le
        (((marks.marks l).2.1 - (1 / 2 : ℝ) • (marks.marks l).1) + (T₀_of j (marks.marks l) - marks.marks l).2.1)
        ((1 / 2 : ℝ) • (T₀_of j (marks.marks l) - marks.marks l).1)
      have h2 := l2_norm_add_le ((marks.marks l).2.1 - (1 / 2 : ℝ) • (marks.marks l).1)
        (T₀_of j (marks.marks l) - marks.marks l).2.1
      rw [l2_norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
      linarith [(marks.hmarks_tube l).1, (hT₀_mark_shift j l).1, (hT₀_mark_shift j l).2.1]
    have hq_tube2 : ‖WithLp.toLp 2 q.2.2‖ ≤ 2 * h := by
      have heq : q.2.2 = (marks.marks l).2.2 + (T₀_of j (marks.marks l) - marks.marks l).2.2 := by ext k; simp [q]
      rw [heq]; linarith [l2_norm_add_le (marks.marks l).2.2 (T₀_of j (marks.marks l) - marks.marks l).2.2,
        (marks.hmarks_tube l).2, (hT₀_mark_shift j l).2.2]
    have hmu_l2 : ‖WithLp.toLp 2 (marks.marks l).1‖ ≤ 4 * Real.sqrt (n : ℝ) := by
      have hsq : ‖WithLp.toLp 2 (marks.marks l).1‖ ^ 2 ≤ (4 * Real.sqrt (n : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), EuclideanSpace.norm_sq_eq]
        calc ∑ k : Fin n, ‖(marks.marks l).1 k‖ ^ 2
            ≤ ∑ _k : Fin n, (4 : ℝ) ^ 2 := Finset.sum_le_sum fun k _ ↦ by
              rw [Real.norm_eq_abs]
              have h1 := marks.hmarks_u_bound l k
              have h2 : |(marks.marks l).1 k| ≤ 4 := by
                have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
                nlinarith [hR₀_bound, hR₀h_small, hh]
              exact sq_le_sq' (by linarith [abs_nonneg ((marks.marks l).1 k)]) h2
          _ = (n : ℝ) * (4 : ℝ) ^ 2 := by simp
          _ = (4 : ℝ) ^ 2 * (n : ℝ) := by ring
      nlinarith [norm_nonneg (WithLp.toLp 2 (marks.marks l).1), Real.sqrt_nonneg (n : ℝ)]
    have hq1_l2 : ‖WithLp.toLp 2 q.1‖ ≤ 4 * Real.sqrt (n : ℝ) + 1 := by
      have heq : q.1 = (marks.marks l).1 + (T₀_of j (marks.marks l) - marks.marks l).1 := by ext k; simp [q]
      rw [heq]; linarith [l2_norm_add_le (marks.marks l).1 (T₀_of j (marks.marks l) - marks.marks l).1, (hT₀_mark_shift j l).1]
    have hq2_l2 : ‖WithLp.toLp 2 q.2.1‖ ≤ 2 * Real.sqrt (n : ℝ) + 2 := by
      have heq : q.2.1 = (1 / 2 : ℝ) • q.1 + (q.2.1 - (1 / 2 : ℝ) • q.1) := by ext k; simp
      rw [heq]
      have h1 := l2_norm_add_le ((1 / 2 : ℝ) • q.1) (q.2.1 - (1 / 2 : ℝ) • q.1)
      rw [l2_norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
      linarith
    have hsum_q : 1 + ‖WithLp.toLp 2 q.1‖ + ‖WithLp.toLp 2 q.2.1‖ + ‖WithLp.toLp 2 q.2.2‖ ≤
        20 * Real.sqrt (n : ℝ) + 20 := by
      linarith [Real.sqrt_nonneg (n : ℝ)]
    have hδ_err : 4 * δ_osc * (1 + ‖WithLp.toLp 2 q.1‖ + ‖WithLp.toLp 2 q.2.1‖ + ‖WithLp.toLp 2 q.2.2‖) ≤ h := by
      have h1 := mul_le_mul_of_nonneg_left hsum_q (by positivity : (0 : ℝ) ≤ 4 * δ_osc)
      linarith
    have hδ_err2 : 2 * δ_osc * (1 + ‖WithLp.toLp 2 q.1‖ + ‖WithLp.toLp 2 q.2.1‖) ≤ h := by
      have h1 : 1 + ‖WithLp.toLp 2 q.1‖ + ‖WithLp.toLp 2 q.2.1‖ ≤ 20 * Real.sqrt (n : ℝ) + 20 := by
        linarith [norm_nonneg (WithLp.toLp 2 q.2.2)]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * δ_osc)
      have h3 : 0 ≤ δ_osc * (20 * Real.sqrt (n : ℝ) + 20) := mul_nonneg hδ_nn (by positivity)
      linarith
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have htb1 := htb.1
    have htb2 := htb.2
    dsimp only [a_pt, q] at htb1 htb2 ⊢
    exact ⟨by nlinarith, by nlinarith⟩
  -- Uniqueness of active chart `j` of color `c` with `i ∈ S_nbr j`:
  have huniq_j : ∀ i j₁ j₂, net.color j₁ = c → i ∈ S_nbr j₁ → net.color j₂ = c → i ∈ S_nbr j₂ → j₁ = j₂ := by
    intro i j₁ j₂ hc₁ h₁ hc₂ h₂
    by_contra hne
    have hsep := net.hcolor_sep j₁ j₂ (hc₁.trans hc₂.symm) hne
    have htri := auxDist_triangle P Ω (net.hcenter_mem j₁) (net.hcenter_mem i) (net.hcenter_mem j₂)
    rw [auxDist_symm P Ω (net.center j₁) (net.center i)] at htri
    have hd1 : auxDist P Ω (net.center i) (net.center j₁) ≤ 2 * b * net.ρ := (Finset.mem_filter.mp h₁).2
    have hd2 : auxDist P Ω (net.center i) (net.center j₂) ≤ 2 * b * net.ρ := (Finset.mem_filter.mp h₂).2
    nlinarith
  -- Construct the updated chart data for every `i : net.ι`!
  have hchart_step : ∀ i : net.ι,
      ∃ (U_i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
        (Q_i : Fin (k_r * 2 ^ marks.s) → Set (EuclideanSpace ℝ (Fin n)))
        (G_i : Fin (k_r * 2 ^ marks.s) → NullGraph n N),
        (∀ x ∈ B_of i, ∀ y ∈ B_of i, ‖U_i x - U_i y‖ ≤ ‖x - y‖) ∧
        (∀ idx, IsClosed (Q_i idx) ∧ Convex ℝ (Q_i idx)) ∧
        B_of i ⊆ ⋃ idx, Q_i idx ∧
        (∀ idx, ∀ x ∈ Q_i idx ∩ B_of i,
          U_i x = nullGraphAff (net.center i) (F (net.center i)) (P (net.center i)) (Jp i) net.ρ (G_i idx) x) ∧
        (∀ x ∈ B_of i,
          let q := chartPhysToQ (net.center i) (F (net.center i)) (P (net.center i)) (Jp i) net.ρ (x, U_i x)
          ‖WithLp.toLp 2 (q.2.1 - (1 / 2 : ℝ) • q.1)‖ ≤ (8 * (n : ℝ) + 6) * h ∧
          ‖WithLp.toLp 2 q.2.2‖ ≤ (8 * (n : ℝ) + 6) * h) ∧
        (∀ idx,
          (∀ r' c', |(G_i idx).B r' c'| ≤ K_next) ∧ (∀ r', |(G_i idx).b r'| ≤ K_next) ∧
          (∀ r' c', |(G_i idx).Z r' c'| ≤ K_next) ∧ (∀ r', |(G_i idx).e r'| ≤ K_next)) ∧
        (∀ idx v, dotProduct ((G_i idx).B.mulVec v) ((G_i idx).B.mulVec v) ≤ K_next ^ 2 * dotProduct v v) ∧
        (∀ idx α, δ_next ≤ |(1 - C_pad i α + (2 : ℝ) • ((X_pad i α)ᵀ * (G_i idx).B * X_pad i α) * C_pad i α).det|) ∧
        (∀ j, net.color j = c → i ∈ S_nbr j →
          U_i = applyMarkList (D_loc j) (p_mark j) (q_mark j) L_all (st.U i) ∧
          ∀ l : Fin marks.s, U_i (p_mark j l) = q_mark j l) ∧
        ((∀ j, net.color j = c → i ∉ S_nbr j) → U_i = st.U i) := by
    intro i
    by_cases hex : ∃ j : net.ι, net.color j = c ∧ i ∈ S_nbr j
    · obtain ⟨j, hjc, hij⟩ := hex
      have hG_lk := (hselect_j j).choose_spec.2 i hij
      let G_lookup : Fin k_r → (sub : List (Fin marks.s)) → sub.Nodup → NullGraph n N :=
        fun p sub hsub ↦ (hG_lk p sub hsub).choose
      let a_pt : Fin marks.s → QSpace n N := fun l ↦ trans_phys i j (T₀_of j (marks.marks l))
      have ha_xy : ∀ l, chartQToX (net.center i) (P (net.center i)) net.ρ (a_pt l) = p_mark j l ∧
          chartQToY (F (net.center i)) (P (net.center i)) (Jp i) net.ρ (a_pt l) = q_mark j l := fun l ↦
        chartTransPhys_toXY hcodim (net.center i) (net.center j) (F (net.center i)) (F (net.center j))
          (P (net.center i)) (P (net.center j)) (Jp i) (Jp j)
          (hJp i) (hJJp i) (hJpJ i) (hJp j) (hJJp j) (hJpJ j) net.ρ hρ_pos.ne' (T₀_of j (marks.marks l))
      have hp_eq : (fun l ↦ chartQToX (net.center i) (P (net.center i)) net.ρ (a_pt l)) = p_mark j :=
        funext fun l ↦ (ha_xy l).1
      have hq_eq : (fun l ↦ chartQToY (F (net.center i)) (P (net.center i)) (Jp i) net.ρ (a_pt l)) = q_mark j :=
        funext fun l ↦ (ha_xy l).2
      have hB_def : B_of i = {x | ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec (x - net.center i).ofLp)‖ ≤ 20 * b' * net.ρ} := by
        simp [B_of, h20b']
      have ha_short : ∀ l₁ l₂, 0 ≤ QForm (a_pt l₁ - a_pt l₂) := fun l₁ l₂ ↦ by
        dsimp only [a_pt]; rw [(trans_phys i j).map_QForm, (T₀_of j).map_QForm]; exact marks.hshort l₁ l₂
      have hG_in_op : ∀ p v, dotProduct ((st.G i p).B.mulVec v) ((st.G i p).B.mulVec v) ≤ K_next ^ 2 * dotProduct v v :=
        fun p v ↦ (st.hG_op i p v).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by have h1 := st.hG_entry i p; linarith [abs_nonneg ((st.G i p).B ⟨0, hn_pos⟩ ⟨0, hn_pos⟩), h1.1 ⟨0, hn_pos⟩ ⟨0, hn_pos⟩]) hKr_le 2)
          (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
      have hml := mark_list_correction_step hn_pos hcodim b' h R₀ hb' hh hR₀_bound
        (P (net.center i)) (Jp i) (hJp i) (hJJp i) (hJpJ i) (net.center i) (F (net.center i))
        net.ρ hρ_pos τ₀ hτ₀_nn hτ₀_half (hPT (net.center i) (net.hcenter_mem i))
        a_pt ha_short (ha_tube_ij j i hij) (B_of i) hB_def (D_loc j)
        (fun l ↦ (hDloc_geom j l).1) (fun l ↦ (hDloc_geom j l).2.1) (hDloc_sub_B j i hij)
        (fun l ↦ by rw [(ha_xy l).1]; exact (hDloc_geom j l).2.2.1)
        (fun l ↦ by rw [(ha_xy l).1]; exact (hDloc_geom j l).2.2.2)
        (fun l x hx hni ↦ by rw [(ha_xy l).1]; exact hDloc_far_i j i hij l x hx hni)
        (st.U i) (st.Q i) (st.G i) G_lookup K_next hKnext_nn hsmall_T_next
        (fun p sub hsub ↦ (hG_lk p sub hsub).choose_spec.1)
        (fun p sub hsub v ↦ (hG_lk p sub hsub).choose_spec.2.2.1 v)
        hG_in_op (st.hlip i) (st.hQ_cc i) (st.hQ_cov i) (st.hU_aff i) (st.hU_tube i) L_all hL_all_nd
      dsimp only at hml
      rw [hp_eq, hq_eq] at hml
      obtain ⟨hV_lip, hV_marks, ⟨Q_out, G_out, hQ_cc, hQ_cov, hV_aff, hG_src⟩, hV_tube⟩ := hml
      let eLen : Fin (k_r * 2 ^ marks.s) ≃ Fin (k_r * 2 ^ L_all.length) := finCongr (by rw [hL_all_len])
      refine ⟨applyMarkList (D_loc j) (p_mark j) (q_mark j) L_all (st.U i),
        fun idx ↦ Q_out (eLen idx), fun idx ↦ G_out (eLen idx),
        hV_lip, fun idx ↦ hQ_cc (eLen idx),
        fun x hx ↦ by obtain ⟨idx, hidx⟩ := Set.mem_iUnion.mp (hQ_cov hx); exact Set.mem_iUnion.mpr ⟨eLen.symm idx, by simpa using hidx⟩,
        fun idx x hx ↦ hV_aff (eLen idx) x hx, hV_tube,
        fun idx ↦ by obtain ⟨p, sub, hsub, _, hGeq⟩ := hG_src (eLen idx); dsimp only; rw [hGeq]; exact (hG_lk p sub hsub).choose_spec.2.1,
        fun idx v ↦ by obtain ⟨p, sub, hsub, _, hGeq⟩ := hG_src (eLen idx); dsimp only; rw [hGeq]; exact (hG_lk p sub hsub).choose_spec.2.2.1 v,
        fun idx α ↦ by obtain ⟨p, sub, hsub, _, hGeq⟩ := hG_src (eLen idx); dsimp only; rw [hGeq]; exact ((hG_lk p sub hsub).choose_spec.2.2.2 α).le,
        fun j' hj'c hij' ↦ by
          have hj_eq : j' = j := huniq_j i j' j hj'c hij' hjc hij
          subst hj_eq; exact ⟨rfl, fun l ↦ by simpa only [(ha_xy l).1, (ha_xy l).2] using hV_marks l (hL_all_mem l)⟩,
        fun hnone ↦ False.elim (hnone j hjc hij)⟩
    · -- Unmodified chart `i`: keep `st.U i` and pad `Q, G` from `Fin k_r` to `Fin (k_r * 2 ^ marks.s)`.
      push Not at hex
      have hk_le : k_r ≤ k_r * 2 ^ marks.s := Nat.le_mul_of_pos_right k_r (by positivity)
      let p0 : Fin k_r := ⟨0, hk_r⟩
      let Q_pad : Fin (k_r * 2 ^ marks.s) → Set (EuclideanSpace ℝ (Fin n)) := fun idx ↦
        if hlt : idx.val < k_r then st.Q i ⟨idx.val, hlt⟩ else ∅
      let G_pad : Fin (k_r * 2 ^ marks.s) → NullGraph n N := fun idx ↦
        if hlt : idx.val < k_r then st.G i ⟨idx.val, hlt⟩ else st.G i p0
      have hKr_nn : 0 ≤ K_r := by
        have h1 := st.hG_entry i p0
        linarith [abs_nonneg ((st.G i p0).B ⟨0, hn_pos⟩ ⟨0, hn_pos⟩), h1.1 ⟨0, hn_pos⟩ ⟨0, hn_pos⟩]
      refine ⟨st.U i, Q_pad, G_pad, st.hlip i,
        fun idx ↦ by dsimp only [Q_pad]; split_ifs with hlt; exact st.hQ_cc i ⟨idx.val, hlt⟩; exact ⟨isClosed_empty, convex_empty⟩,
        fun x hx ↦ by
          obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (st.hQ_cov i hx)
          exact Set.mem_iUnion.mpr ⟨⟨p.val, lt_of_lt_of_le p.isLt hk_le⟩, by dsimp only [Q_pad]; rw [dite_eq_left p.isLt]; exact hp⟩,
        fun idx x hx ↦ by
          dsimp only [Q_pad, G_pad] at hx ⊢; split_ifs at hx ⊢ with hlt
          · exact st.hU_aff i ⟨idx.val, hlt⟩ x hx
          · exact False.elim hx.1,
        st.hU_tube i,
        fun idx ↦ by
          dsimp only [G_pad]; split_ifs with hlt
          · have h1 := st.hG_entry i ⟨idx.val, hlt⟩
            exact ⟨fun r' c' ↦ (h1.1 r' c').trans hKr_le, fun r' ↦ (h1.2.1 r').trans hKr_le,
              fun r' c' ↦ (h1.2.2.1 r' c').trans hKr_le, fun r' ↦ (h1.2.2.2 r').trans hKr_le⟩
          · have h1 := st.hG_entry i p0
            exact ⟨fun r' c' ↦ (h1.1 r' c').trans hKr_le, fun r' ↦ (h1.2.1 r').trans hKr_le,
              fun r' c' ↦ (h1.2.2.1 r' c').trans hKr_le, fun r' ↦ (h1.2.2.2 r').trans hKr_le⟩,
        fun idx v ↦ by
          dsimp only [G_pad]; split_ifs with hlt
          · exact (st.hG_op i ⟨idx.val, hlt⟩ v).trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hKr_nn hKr_le 2) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
          · exact (st.hG_op i p0 v).trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hKr_nn hKr_le 2) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)),
        fun idx α ↦ by
          dsimp only [G_pad]; split_ifs with hlt
          · exact hδr_ge.trans (st.hG_det i ⟨idx.val, hlt⟩ α)
          · exact hδr_ge.trans (st.hG_det i p0 α),
        fun j hjc hij ↦ False.elim (hex j hjc hij),
        fun _ ↦ rfl⟩
  let st_next : ChartRoundState net Jp X_pad C_pad (k_r * 2 ^ marks.s) K_next δ_next :=
    { U := fun i ↦ (hchart_step i).choose
      Q := fun i ↦ (hchart_step i).choose_spec.choose
      G := fun i ↦ (hchart_step i).choose_spec.choose_spec.choose
      hlip := fun i ↦ (hchart_step i).choose_spec.choose_spec.choose_spec.1
      hQ_cc := fun i ↦ (hchart_step i).choose_spec.choose_spec.choose_spec.2.1
      hQ_cov := fun i ↦ (hchart_step i).choose_spec.choose_spec.choose_spec.2.2.1
      hU_aff := fun i ↦ (hchart_step i).choose_spec.choose_spec.choose_spec.2.2.2.1
      hU_tube := fun i ↦ (hchart_step i).choose_spec.choose_spec.choose_spec.2.2.2.2.1
      hG_entry := fun i ↦ (hchart_step i).choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
      hG_op := fun i ↦ (hchart_step i).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1
      hG_det := fun i ↦ (hchart_step i).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.1 }
  have hU_mod : ∀ i j, net.color j = c → i ∈ S_nbr j →
      st_next.U i = applyMarkList (D_loc j) (p_mark j) (q_mark j) L_all (st.U i) ∧
      ∀ l : Fin marks.s, st_next.U i (p_mark j l) = q_mark j l :=
    fun i ↦ (hchart_step i).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.1
  have hU_unmod : ∀ i, (∀ j, net.color j = c → i ∉ S_nbr j) → st_next.U i = st.U i :=
    fun i ↦ (hchart_step i).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2
  refine ⟨st_next, fun j₀ hj₀ i₁ i₂ hi₁ hi₂ x hxΩ hx ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj₀ with hj₀_lt | hj₀_eq
  · -- **Case 1**: `(net.color j₀).val < r`: earlier coincidence shrinks by at most `4 * a' * R₀ * h * ρ`!
    by_cases h1 : ∃ j, net.color j = c ∧ i₁ ∈ S_nbr j
    · obtain ⟨j, hjc, hi₁j⟩ := h1
      by_cases hi₂j : i₂ ∈ S_nbr j
      · -- Both `i₁, i₂` are modified by the SAME active chart `j`: use `applyMarkList_disjoint_eq` over `List.finRange a'`!
        rw [(hU_mod i₁ j hjc hi₁j).1, (hU_mod i₂ j hjc hi₂j).1]
        have hshrink : ∀ (cs : List (Fin a')) (U₁ U₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (R : ℝ),
            (∀ y ∈ Ω, auxDist P Ω y (net.center j₀) ≤ R → U₁ y = U₂ y) →
            ∀ y ∈ Ω, auxDist P Ω y (net.center j₀) ≤ R - 4 * (cs.length : ℝ) * R₀ * h * net.ρ →
              applyMarkList (D_loc j) (p_mark j) (q_mark j) (cs.flatMap L_col) U₁ y =
              applyMarkList (D_loc j) (p_mark j) (q_mark j) (cs.flatMap L_col) U₂ y := by
          intro cs
          induction cs with
          | nil =>
            intro U₁ U₂ R hEq y hyΩ hy
            simp only [List.flatMap_nil, applyMarkList_nil, List.length_nil, Nat.cast_zero, zero_mul,
              mul_zero, sub_zero] at hy ⊢
            exact hEq y hyΩ hy
          | cons c' rest ih =>
            intro U₁ U₂ R hEq y hyΩ hy
            rw [List.flatMap_cons, applyMarkList_append, applyMarkList_append]
            refine ih _ _ (R - 4 * R₀ * h * net.ρ) ?_ y hyΩ
              (by simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hy; linarith)
            intro z hzΩ hz
            refine applyMarkList_disjoint_eq (D_loc j) (p_mark j) (q_mark j) (L_col c')
              (hL_col_nd c') (hDloc_disj j c') U₁ U₂ {w | w ∈ Ω ∧ auxDist P Ω w (net.center j₀) ≤ R}
              (fun w hw ↦ hEq w hw.1 hw.2) z ⟨hzΩ, by linarith [mul_pos (mul_pos hR₀_pos hh) hρ_pos]⟩ ?_
            intro l _ hzl w hwD
            have hwΩ : w ∈ Ω := ((net.hcomp_net j).1 w (net.center j) (by nlinarith [(hDloc_aux_j j l w hwD).1])
              (by simp [frozenDist]; positivity)).1
            have hfroz_wz : frozenDist P (net.center j) w z ≤ (5 / 2 : ℝ) * R₀ * h * net.ρ := by
              have hsub : (w - z).ofLp = (w - p_mark j l).ofLp - (z - p_mark j l).ofLp := by ext k; simp
              change ‖WithLp.toLp 2 ((P (net.center j)).T.mulVec (w - z).ofLp)‖ ≤ _
              rw [hsub, Matrix.mulVec_sub]
              have ht := l2_norm_sub_le ((P (net.center j)).T.mulVec (w - p_mark j l).ofLp)
                ((P (net.center j)).T.mulVec (z - p_mark j l).ofLp)
              have hw' : ‖WithLp.toLp 2 ((P (net.center j)).T.mulVec (w - p_mark j l).ofLp)‖ ≤ (5 / 4 : ℝ) * R₀ * h * net.ρ := hwD
              have hz' : ‖WithLp.toLp 2 ((P (net.center j)).T.mulVec (z - p_mark j l).ofLp)‖ ≤ (5 / 4 : ℝ) * R₀ * h * net.ρ := hzl
              linarith
            have haux_wz : auxDist P Ω w z ≤ 4 * R₀ * h * net.ρ := by
              have hc := ((net.hcomp_net j).1 w z (by nlinarith [(hDloc_aux_j j l w hwD).1])
                (by nlinarith [(hDloc_aux_j j l z hzl).1])).2.2.2
              have hpos : 0 ≤ R₀ * h * net.ρ := by positivity
              linarith
            have htri := auxDist_triangle P Ω hwΩ hzΩ (net.hcenter_mem j₀)
            exact ⟨hwΩ, by linarith⟩
        have hlen_fr : ((List.finRange a').length : ℝ) = (a' : ℝ) := by simp
        refine hshrink (List.finRange a') (st.U i₁) (st.U i₂) (2 * net.ρ - 4 * (r : ℝ) * (a' : ℝ) * R₀ * h * net.ρ)
          (hcoinc_prev j₀ hj₀_lt i₁ i₂ hi₁ hi₂) x hxΩ ?_
        rw [hlen_fr]; push_cast at hx; linarith
      · -- `i₁ ∈ S_nbr j` but `i₂ ∉ S_nbr j`: then `auxDist c_{i₂} c_j > 2 b ρ`, so `x ∉ D_loc j l` for all `l`!
        have hi₂_far : 2 * b * net.ρ < auxDist P Ω (net.center i₂) (net.center j) := by
          by_contra hle; push Not at hle
          exact hi₂j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
        have hx_not_D : ∀ l : Fin marks.s, x ∉ D_loc j l := fun l hxl ↦ by
          have h1 := (hDloc_aux_j j l x hxl).2
          have h2 : auxDist P Ω x (net.center j₀) ≤ 2 * net.ρ := by
            have hnn : 0 ≤ 4 * ((r + 1 : ℕ) : ℝ) * (a' : ℝ) * R₀ * h * net.ρ := by positivity
            linarith
          have htri1 := auxDist_triangle P Ω (net.hcenter_mem i₂) (net.hcenter_mem j₀) hxΩ
          rw [auxDist_symm P Ω (net.center j₀) x] at htri1
          have htri2 := auxDist_triangle P Ω (net.hcenter_mem i₂) hxΩ (net.hcenter_mem j)
          nlinarith
        have hi₂_unmod : ∀ j', net.color j' = c → i₂ ∉ S_nbr j' := fun j' hj'c hi₂j' ↦ by
          have hne : j ≠ j' := fun h ↦ hi₂j (h ▸ hi₂j')
          have hsep := net.hcolor_sep j j' (hjc.trans hj'c.symm) hne
          have hd1 : auxDist P Ω (net.center i₁) (net.center j) ≤ 2 * b * net.ρ := (Finset.mem_filter.mp hi₁j).2
          have hd2 : auxDist P Ω (net.center i₂) (net.center j') ≤ 2 * b * net.ρ := (Finset.mem_filter.mp hi₂j').2
          have ht1 := auxDist_triangle P Ω (net.hcenter_mem j) (net.hcenter_mem i₁) (net.hcenter_mem j₀)
          rw [auxDist_symm P Ω (net.center j) (net.center i₁)] at ht1
          have ht2 := auxDist_triangle P Ω (net.hcenter_mem j) (net.hcenter_mem j₀) (net.hcenter_mem i₂)
          rw [auxDist_symm P Ω (net.center j₀) (net.center i₂)] at ht2
          have ht3 := auxDist_triangle P Ω (net.hcenter_mem j) (net.hcenter_mem i₂) (net.hcenter_mem j')
          nlinarith
        rw [(hU_mod i₁ j hjc hi₁j).1, applyMarkList_outside _ _ _ _ _ x (fun l _ ↦ hx_not_D l),
          hU_unmod i₂ hi₂_unmod]
        have hx_prev : auxDist P Ω x (net.center j₀) ≤ 2 * net.ρ - 4 * (r : ℝ) * (a' : ℝ) * R₀ * h * net.ρ := by
          have hnn : 0 ≤ 4 * (a' : ℝ) * R₀ * h * net.ρ := by positivity
          push_cast at hx; linarith
        exact hcoinc_prev j₀ hj₀_lt i₁ i₂ hi₁ hi₂ x hxΩ hx_prev
    · push Not at h1
      by_cases h2 : ∃ j, net.color j = c ∧ i₂ ∈ S_nbr j
      · obtain ⟨j, hjc, hi₂j⟩ := h2
        have hi₁_far : 2 * b * net.ρ < auxDist P Ω (net.center i₁) (net.center j) := by
          by_contra hle; push Not at hle
          exact h1 j hjc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
        have hx_not_D : ∀ l : Fin marks.s, x ∉ D_loc j l := fun l hxl ↦ by
          have h1' := (hDloc_aux_j j l x hxl).2
          have h2' : auxDist P Ω x (net.center j₀) ≤ 2 * net.ρ := by
            have hnn : 0 ≤ 4 * ((r + 1 : ℕ) : ℝ) * (a' : ℝ) * R₀ * h * net.ρ := by positivity
            linarith
          have htri1 := auxDist_triangle P Ω (net.hcenter_mem i₁) (net.hcenter_mem j₀) hxΩ
          rw [auxDist_symm P Ω (net.center j₀) x] at htri1
          have htri2 := auxDist_triangle P Ω (net.hcenter_mem i₁) hxΩ (net.hcenter_mem j)
          nlinarith
        rw [hU_unmod i₁ h1, (hU_mod i₂ j hjc hi₂j).1,
          applyMarkList_outside _ _ _ _ _ x (fun l _ ↦ hx_not_D l)]
        have hx_prev : auxDist P Ω x (net.center j₀) ≤ 2 * net.ρ - 4 * (r : ℝ) * (a' : ℝ) * R₀ * h * net.ρ := by
          have hnn : 0 ≤ 4 * (a' : ℝ) * R₀ * h * net.ρ := by positivity
          push_cast at hx; linarith
        exact hcoinc_prev j₀ hj₀_lt i₁ i₂ hi₁ hi₂ x hxΩ hx_prev
      · push Not at h2
        rw [hU_unmod i₁ h1, hU_unmod i₂ h2]
        have hx_prev : auxDist P Ω x (net.center j₀) ≤ 2 * net.ρ - 4 * (r : ℝ) * (a' : ℝ) * R₀ * h * net.ρ := by
          have hnn : 0 ≤ 4 * (a' : ℝ) * R₀ * h * net.ρ := by positivity
          push_cast at hx; linarith
        exact hcoinc_prev j₀ hj₀_lt i₁ i₂ hi₁ hi₂ x hxΩ hx_prev
  · -- **Case 2**: `(net.color j₀).val = r = c.val`, so `net.color j₀ = c`!
    -- Both `i₁, i₂` are in `S_nbr j₀` (since `4 ρ ≤ 2 b ρ`), so both match `q_mark j₀ l` at all `p_mark j₀ l`!
    -- By `sawtooth_mark_bijective_cover` + `rigid_barycenter`, `st_next.U i₁ x = ∑ t l • q_mark j₀ l = st_next.U i₂ x`!
    have hj₀c : net.color j₀ = c := Fin.ext (hj₀_eq.trans hc_val.symm)
    have hi₁_in : i₁ ∈ S_nbr j₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by nlinarith⟩
    have hi₂_in : i₂ ∈ S_nbr j₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by nlinarith⟩
    have hx_le2 : auxDist P Ω x (net.center j₀) ≤ 2 * net.ρ := by
      have hnn : 0 ≤ 4 * ((r + 1 : ℕ) : ℝ) * (a' : ℝ) * R₀ * h * net.ρ := by positivity
      linarith
    have hfroz_xj₀ : frozenDist P (net.center j₀) x (net.center j₀) ≤ (8 / 3 : ℝ) * net.ρ := by
      have hfr := haux_to_froz j₀ x hxΩ (by nlinarith)
      have hcomp := ((net.hcomp_net j₀).1 x (net.center j₀) hfr (by simp [frozenDist]; positivity)).2.2.1
      linarith
    obtain ⟨Q, hQ, t, ht0, htsupp, ht1, hx_comb, hpair⟩ :=
      sawtooth_mark_bijective_cover hcodim R₀ h hh hh_le1 marks
        (P (net.center j₀)) (Jp j₀) (hJp j₀) (hJJp j₀) (net.center j₀) (F (net.center j₀))
        net.ρ hρ_pos τ₀ η hτ₀_nn hτ₀_half hη_nn (hPT (net.center j₀) (net.hcenter_mem j₀))
        (T₀_of j₀) (hT₀_within j₀) hτ_fold hh_fold hη_fold x hfroz_xj₀
    have hmatch_bary : ∀ i : net.ι, auxDist P Ω (net.center i) (net.center j₀) ≤ 4 * net.ρ →
        st_next.U i x = ∑ l : {l : Fin marks.s // l ∈ marks.verts Q}, t l.1 • q_mark j₀ l.1 := by
      intro i hi
      have hi_in : i ∈ S_nbr j₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by nlinarith⟩
      have hx_in_Bi : x ∈ B_of i := by
        have htri := auxDist_triangle P Ω hxΩ (net.hcenter_mem j₀) (net.hcenter_mem i)
        rw [auxDist_symm P Ω (net.center j₀) (net.center i)] at htri
        have hfr := haux_to_froz i x hxΩ (by nlinarith)
        have hcomp := ((net.hcomp_net i).1 x (net.center i) hfr (by simp [frozenDist]; positivity)).2.2.1
        change frozenDist P (net.center i) x (net.center i) ≤ 4 * b * net.ρ
        nlinarith
      have ht1_sub : ∑ l : {l : Fin marks.s // l ∈ marks.verts Q}, t l.1 = 1 := by
        rw [← ht1]
        have h1 : ∑ l : Fin marks.s, t l = ∑ l ∈ marks.verts Q, t l := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ htsupp l hl
        rw [h1, ← Finset.sum_coe_sort (marks.verts Q)]
      have hx_sub : x = ∑ l : {l : Fin marks.s // l ∈ marks.verts Q}, t l.1 • p_mark j₀ l.1 := by
        rw [hx_comb]
        have h1 : ∑ l : Fin marks.s, t l • p_mark j₀ l = ∑ l ∈ marks.verts Q, t l • p_mark j₀ l := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ by simp [htsupp l hl]
        rw [h1, ← Finset.sum_coe_sort (marks.verts Q)]
      have hres := rigid_barycenter (fun l : {l : Fin marks.s // l ∈ marks.verts Q} ↦ t l.1)
        (fun l ↦ p_mark j₀ l.1) (fun l ↦ q_mark j₀ l.1) ht1_sub (fun l ↦ ht0 l.1)
        (fun l₁ l₂ ↦ (hpair l₁.1 l₁.2 l₂.1 l₂.2).symm) (st_next.U i x) (fun l ↦ by
          have hp_in_Bi : p_mark j₀ l.1 ∈ B_of i := hDloc_sub_B j₀ i hi_in l.1 (hDloc_geom j₀ l.1).2.2.1
          have hlip := st_next.hlip i x hx_in_Bi (p_mark j₀ l.1) hp_in_Bi
          rw [(hU_mod i j₀ hj₀c hi_in).2 l.1] at hlip
          have hbary : barycenter (fun l : {l : Fin marks.s // l ∈ marks.verts Q} ↦ t l.1)
              (fun l ↦ p_mark j₀ l.1) = x := hx_sub.symm
          rw [hbary]
          exact hlip)
      simpa [barycenter] using hres
    rw [hmatch_bary i₁ hi₁, hmatch_bary i₂ hi₂]

end

end ChartNetGluingSteps

end PL
