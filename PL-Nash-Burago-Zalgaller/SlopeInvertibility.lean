import Slope
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Invertibility of the normalized slope matrix (Eqs. (11)–(12))

This module formalizes the non-singularity and uniform invertibility of the
matrices in equations (11)–(12) of `PL-joint-reviewed.pdf` (§2, p. 7):

* `eq12_cauchy_binet_coeff`: exact Cauchy–Binet leading-monomial coefficient of
  `det (E₀ + X₀ᵀ * R * B₀ * R * X₀)` in Eq. (12): for any `e : Fin j₀ ↪o Fin n`,
  the coefficient of `∏ k, r (e k) ^ 2` is `(∏ k, B₀ (e k) (e k)) * (X₀.submatrix e id).det ^ 2`
  (and `2^(-j₀) * det(X₀[I])^2` when `B₀` has diagonal `1/2`).
* `skew_one_add_isUnit`, `skew_resolvent_cayley`: for any skew-symmetric `E`,
  `1 + E` is invertible and its resolvent `C_E = (1 + E)⁻¹` satisfies the Cayley
  relation `C_Eᵀ + C_E = 2 • (C_Eᵀ * C_E)` and `‖C_E.mulVec v‖ ≤ ‖v‖`.
* `resolventClosure_orthogonal_block`: every limit matrix `C` satisfying
  `Cᵀ + C = 2 • (Cᵀ * C)` is orthogonally similar to `fromBlocks C₀ 0 0 0` with
  `(1 + E₀) * C₀ = 1` and `E₀ᵀ = -E₀`.
* `eq11_slopePolynomial_nonzero`, `eq11_uniform_invertibility`: non-singularity
  and uniform invertibility of `ℬ(B, X, C) = 1 - C + 2 Xᵀ B X C` (with
  `2 B = R B₀ R`) across the compact parameter space of all isometric inclusions
  `X` (`Xᵀ X = 1`) and all limit resolvents `C` (`Cᵀ + C = 2 • (Cᵀ * C)`).
-/

noncomputable section

open Set Matrix BigOperators

namespace PL

/-!
## 1. Exact Cauchy–Binet coefficient formula for Eq. (12)
-/

section CauchyBinetEq12

/-- Setting all variables outside `range e` to `0` preserves the coefficient of any
monomial supported on `range e`. -/
private lemma coeff_aeval_mask {n j : ℕ} (e : Fin j ↪o Fin n)
    (p : MvPolynomial (Fin n) ℝ) (d : Fin n →₀ ℕ)
    (hd : ∀ i, d i ≠ 0 → i ∈ range e) :
    (MvPolynomial.aeval (fun i : Fin n ↦
        if i ∈ range e then (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) else 0) p).coeff d =
    p.coeff d := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      MvPolynomial.coeff_monomial]
    by_cases hm : ∀ i, m i ≠ 0 → i ∈ range e
    · have hprod : (m.prod fun i k ↦
          (if i ∈ range e then (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) else 0) ^ k) =
          m.prod fun i k ↦ (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ k :=
        Finsupp.prod_congr fun i hi ↦ by
          rw [if_pos (hm i (Finsupp.mem_support_iff.mp hi))]
      rw [hprod, ← MvPolynomial.monomial_eq, MvPolynomial.coeff_monomial]
    · push_neg at hm
      obtain ⟨i₀, hi₀_ne, hi₀_not⟩ := hm
      have hne : m ≠ d := by
        intro hEq
        subst hEq
        exact hi₀_not (hd i₀ hi₀_ne)
      have hprod0 : (m.prod fun i k ↦
          (if i ∈ range e then (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) else 0) ^ k) = 0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi₀_ne) ?_
        simp [hi₀_not, zero_pow hi₀_ne]
      rw [hprod0, mul_zero, MvPolynomial.coeff_zero, if_neg hne.symm]; rfl
  | add p q hp hq =>
    change (MvPolynomial.lcoeff ℝ d) ((MvPolynomial.aeval _) (p + q)) =
      (MvPolynomial.lcoeff ℝ d) (p + q)
    rw [map_add, map_add, map_add]
    exact congrArg₂ (· + ·) hp hq

private lemma totalDegree_sum_le {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → MvPolynomial (Fin n) ℝ) (k : ℕ) (hf : ∀ a ∈ s, (f a).totalDegree ≤ k) :
    (∑ a ∈ s, f a).totalDegree ≤ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)))

/-- Every entry of `Y.map C ᵀ * R_e * T.map C * R_e * Y.map C` has total degree at most `2`. -/
private lemma totalDegree_quad_entry_le_two {n j : ℕ} (e : Fin j ↪o Fin n)
    (Y T : Matrix (Fin j) (Fin j) ℝ) (a b : Fin j) :
    let c : ℝ →+* MvPolynomial (Fin n) ℝ := MvPolynomial.C
    let Re := Matrix.diagonal (fun k : Fin j ↦ (MvPolynomial.X (e k) : MvPolynomial (Fin n) ℝ))
    ((Y.map c)ᵀ * Re * T.map c * Re * Y.map c) a b |>.totalDegree ≤ 2 := by
  dsimp only
  set c : ℝ →+* MvPolynomial (Fin n) ℝ := MvPolynomial.C
  set Re := Matrix.diagonal (fun k : Fin j ↦ (MvPolynomial.X (e k) : MvPolynomial (Fin n) ℝ))
  have hentry : ((Y.map c)ᵀ * Re * T.map c * Re * Y.map c) a b =
      ∑ k : Fin j, ∑ l : Fin j,
        MvPolynomial.C (Y k a * T k l * Y l b) * (MvPolynomial.X (e k) * MvPolynomial.X (e l)) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.diagonal_apply, Re, c]
    simp only [mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [map_mul]
    ring
  rw [hentry]
  refine totalDegree_sum_le _ _ 2 fun k _ ↦ totalDegree_sum_le _ _ 2 fun l _ ↦ ?_
  calc (MvPolynomial.C (Y k a * T k l * Y l b) *
          (MvPolynomial.X (e k) * MvPolynomial.X (e l))).totalDegree
      ≤ (MvPolynomial.C (Y k a * T k l * Y l b)).totalDegree +
          (MvPolynomial.X (e k) * MvPolynomial.X (e l)).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 2 := by
        rw [MvPolynomial.totalDegree_C, zero_add]
        refine (MvPolynomial.totalDegree_mul (MvPolynomial.X (e k) : MvPolynomial (Fin n) ℝ)
          (MvPolynomial.X (e l))).trans ?_
        have h1 : (MvPolynomial.X (e k) : MvPolynomial (Fin n) ℝ).totalDegree = 1 :=
          MvPolynomial.totalDegree_X (e k)
        have h2 : (MvPolynomial.X (e l) : MvPolynomial (Fin n) ℝ).totalDegree = 1 :=
          MvPolynomial.totalDegree_X (e l)
        omega

/-- Total degree of a product of `t` polynomials of total degree `≤ 2` is `≤ 2 * t`. -/
private lemma totalDegree_prod_le_two_mul {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → MvPolynomial (Fin n) ℝ) (hf : ∀ a ∈ s, (f a).totalDegree ≤ 2) :
    (∏ a ∈ s, f a).totalDegree ≤ 2 * s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    calc (f a * ∏ b ∈ s, f b).totalDegree
        ≤ (f a).totalDegree + (∏ b ∈ s, f b).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ 2 + 2 * s.card :=
          add_le_add (hf a (Finset.mem_insert_self a s))
            (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
      _ = 2 * (s.card + 1) := by ring

/-- Exact Cauchy–Binet coefficient formula for Eq. (12) of `PL-joint-reviewed.pdf` (§2, p. 7):
in `det (E + Xᵀ * R * B * R * X)`, for any lower-triangular `B` and ordered `j`-tuple
of row indices `e : Fin j ↪o Fin n`, the coefficient of `∏ k, r (e k) ^ 2` is
`(∏ k, B (e k) (e k)) * (X.submatrix e id).det ^ 2`. -/
theorem eq12_cauchy_binet_coeff {n j : ℕ}
    (X : Matrix (Fin n) (Fin j) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ)
    (E : Matrix (Fin j) (Fin j) ℝ)
    (hB : B.IsLowerTriangular)
    (e : Fin j ↪o Fin n) :
    (slopePolynomial X B E).coeff (∑ k : Fin j, Finsupp.single (e k) 2) =
      (∏ k : Fin j, B (e k) (e k)) * (X.submatrix e id).det ^ 2 := by
  classical
  let d : Fin n →₀ ℕ := ∑ k : Fin j, Finsupp.single (e k) 2
  have hd_apply : ∀ i : Fin n, d i = ∑ k : Fin j, (Finsupp.single (e k) 2 : Fin n →₀ ℕ) i := by
    intro i
    change (Finsupp.applyAddHom i) d = _
    simp only [d, map_sum, Finsupp.applyAddHom_apply]
  have hd_supp : ∀ i, d i ≠ 0 → i ∈ range e := by
    intro i hi
    by_contra hnot
    apply hi
    rw [hd_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [Finsupp.single_apply]
    rw [if_neg]
    intro hEq
    exact hnot ⟨k, hEq.symm⟩
  have hd_sum : d.sum (fun _ k ↦ k) = 2 * j := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp_rw [hd_apply]
    rw [Finset.sum_comm]
    have h1 : ∀ k : Fin j, ∑ i : Fin n, (Finsupp.single (e k) 2 : Fin n →₀ ℕ) i = 2 := by
      intro k
      simp [Finsupp.single_apply]
    simp [h1, mul_comm]
  rw [← coeff_aeval_mask e (slopePolynomial X B E) d hd_supp]
  let c : ℝ →+* MvPolynomial (Fin n) ℝ := MvPolynomial.C
  let mask : Fin n → MvPolynomial (Fin n) ℝ :=
    fun i ↦ if i ∈ range e then MvPolynomial.X i else 0
  let Y := X.submatrix e id
  let T := B.submatrix e e
  let Re := Matrix.diagonal (fun k : Fin j ↦ (MvPolynomial.X (e k) : MvPolynomial (Fin n) ℝ))
  let M : Matrix (Fin j) (Fin j) (MvPolynomial (Fin n) ℝ) :=
    (Y.map c)ᵀ * Re * T.map c * Re * Y.map c
  have haeval : MvPolynomial.aeval mask (slopePolynomial X B E) = (E.map c + M).det := by
    unfold slopePolynomial
    rw [AlgHom.map_det]
    congr 1
    change Matrix.map _ (MvPolynomial.aeval mask) = E.map c + M
    refine Matrix.ext fun a b ↦ ?_
    simp only [Matrix.map_apply, Matrix.add_apply, map_add, M, c]
    refine congrArg₂ (· + ·) (by rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]) ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.diagonal_apply, Re, Y, T, submatrix_apply, id_eq]
    simp only [mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, map_sum, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X]
    simp_rw [Finset.sum_mul]
    calc ∑ x : Fin n, ∑ x_1 : Fin n,
            MvPolynomial.C (X x_1 a) * mask x_1 * MvPolynomial.C (B x_1 x) * mask x *
              MvPolynomial.C (X x b)
        = ∑ x : Fin n, if x ∈ range e then
            ∑ x_1 : Fin n, if x_1 ∈ range e then
                MvPolynomial.C (X x_1 a) * MvPolynomial.X x_1 * MvPolynomial.C (B x_1 x) *
                  MvPolynomial.X x * MvPolynomial.C (X x b)
              else 0
            else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs with hx
          · refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
            dsimp [mask]
            rw [if_pos hx]
            split_ifs <;> simp
          · refine Finset.sum_eq_zero fun x₁ _ ↦ ?_
            dsimp [mask]
            rw [if_neg hx]
            simp
      _ = ∑ k : Fin j, ∑ l : Fin j,
            MvPolynomial.C (X (e l) a) * MvPolynomial.X (e l) * MvPolynomial.C (B (e l) (e k)) *
              MvPolynomial.X (e k) * MvPolynomial.C (X (e k) b) := by
          have hsum_range : ∀ g : Fin n → MvPolynomial (Fin n) ℝ,
              (∑ x : Fin n, if x ∈ range e then g x else 0) = ∑ k : Fin j, g (e k) := by
            intro g
            rw [← Finset.sum_filter]
            symm
            refine Finset.sum_bij (fun k _ ↦ e k) ?_ ?_ ?_ ?_
            · intro k _; simp
            · intro k₁ _ k₂ _ h; exact e.injective h
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              obtain ⟨k, rfl⟩ := hx
              exact ⟨k, Finset.mem_univ k, rfl⟩
            · intro k _; rfl
          rw [hsum_range]
          refine Finset.sum_congr rfl fun k _ ↦ hsum_range _
  rw [haeval]
  have hdet_eq : (E.map c + M).det.coeff d = M.det.coeff d := by
    rw [Matrix.det_apply, Matrix.det_apply]
    change (MvPolynomial.lcoeff ℝ d) _ = (MvPolynomial.lcoeff ℝ d) _
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Units.smul_def, Matrix.add_apply]
    have hprod_eq : (MvPolynomial.lcoeff ℝ d) (∏ a : Fin j, ((E.map c) (σ a) a + M (σ a) a)) =
        (MvPolynomial.lcoeff ℝ d) (∏ a : Fin j, M (σ a) a) := by
      rw [Finset.prod_add, map_sum]
      rw [Finset.sum_eq_single (∅ : Finset (Fin j))]
      · simp
      · intro s hs hne
        change ((∏ a ∈ s, (E.map c) (σ a) a) * ∏ a ∈ Finset.univ \ s, M (σ a) a).coeff d = 0
        apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
        change _ < d.sum (fun _ k ↦ k)
        rw [hd_sum]
        have hs_nonempty : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
        have hcard_lt : (Finset.univ \ s).card < j := by
          have hsub : Finset.univ \ s ⊂ Finset.univ := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.sdiff_subset, fun hEq ↦ ?_⟩
            obtain ⟨x, hx⟩ := hs_nonempty
            have hx' : x ∈ Finset.univ \ s := hEq.symm ▸ Finset.mem_univ x
            exact (Finset.mem_sdiff.mp hx').2 hx
          simpa using Finset.card_lt_card hsub
        have hdeg1 : (∏ a ∈ s, (E.map c) (σ a) a).totalDegree ≤ 0 := by
          have : (∏ a ∈ s, (E.map c) (σ a) a) = MvPolynomial.C (∏ a ∈ s, E (σ a) a) := by
            simp [c, map_prod]
          rw [this, MvPolynomial.totalDegree_C]
        have hdeg2 : (∏ a ∈ Finset.univ \ s, M (σ a) a).totalDegree ≤ 2 * (Finset.univ \ s).card :=
          totalDegree_prod_le_two_mul _ _ fun a _ ↦ totalDegree_quad_entry_le_two e Y T (σ a) a
        calc ((∏ a ∈ s, (E.map c) (σ a) a) * ∏ a ∈ Finset.univ \ s, M (σ a) a).totalDegree
            ≤ (∏ a ∈ s, (E.map c) (σ a) a).totalDegree +
                (∏ a ∈ Finset.univ \ s, M (σ a) a).totalDegree := MvPolynomial.totalDegree_mul _ _
          _ ≤ 0 + 2 * (Finset.univ \ s).card := add_le_add hdeg1 hdeg2
          _ < 2 * j := by omega
      · intro h; exact absurd (Finset.empty_mem_powerset _) h
    rw [map_zsmul, map_zsmul, hprod_eq]
  rw [hdet_eq]
  have hMdet : M.det =
      MvPolynomial.C ((∏ k : Fin j, B (e k) (e k)) * Y.det ^ 2) * MvPolynomial.monomial d 1 := by
    have htri : T.IsLowerTriangular := fun a b hab ↦ hB (e.strictMono hab)
    have hTdet : T.det = ∏ k : Fin j, B (e k) (e k) := Matrix.det_of_lowerTriangular T htri
    have hRe_sq : Re.det * Re.det = MvPolynomial.monomial d 1 := by
      rw [Matrix.det_diagonal, ← Finset.prod_mul_distrib]
      have hsq : (∏ k : Fin j, (MvPolynomial.X (e k) : MvPolynomial (Fin n) ℝ) *
          MvPolynomial.X (e k)) = ∏ k : Fin j, MvPolynomial.monomial (Finsupp.single (e k) 2) 1 := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← Finsupp.single_add]
      rw [hsq]
      have hprod_mon : ∀ (s : Finset (Fin j)),
          (∏ k ∈ s, (MvPolynomial.monomial (Finsupp.single (e k) 2) (1 : ℝ))) =
          MvPolynomial.monomial (∑ k ∈ s, Finsupp.single (e k) 2) 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [MvPolynomial.monomial_zero']
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul, one_mul]
      exact hprod_mon Finset.univ
    have hM1 : M.det = (Y.map c)ᵀ.det * Re.det * (T.map c).det * Re.det * (Y.map c).det := by
      simp only [M, Matrix.det_mul]
    have hYd : (Y.map c).det = c Y.det := (c.map_det Y).symm
    have hTd : (T.map c).det = c T.det := (c.map_det T).symm
    rw [hM1, Matrix.det_transpose, hYd, hTd, hTdet]
    calc c Y.det * Re.det * c (∏ k : Fin j, B (e k) (e k)) * Re.det * c Y.det
        = c ((∏ k : Fin j, B (e k) (e k)) * Y.det ^ 2) * (Re.det * Re.det) := by
          simp only [c, map_mul, map_pow]; ring
      _ = MvPolynomial.C ((∏ k : Fin j, B (e k) (e k)) * Y.det ^ 2) * MvPolynomial.monomial d 1 := by
          rw [hRe_sq]
  rw [hMdet, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_pos rfl]

/-- Specialization of `eq12_cauchy_binet_coeff` to the exact normalization of §2
(`B₀ i i = 1/2`): the coefficient of `∏ k, r (e k) ^ 2` is
`(1/2)^j * (X.submatrix e id).det ^ 2`. -/
theorem eq12_cauchy_binet_coeff_half {n j : ℕ}
    (X : Matrix (Fin n) (Fin j) ℝ)
    (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (E : Matrix (Fin j) (Fin j) ℝ)
    (hB₀ : B₀.IsLowerTriangular)
    (hdiag : ∀ i, B₀ i i = 1 / 2)
    (e : Fin j ↪o Fin n) :
    (slopePolynomial X B₀ E).coeff (∑ k : Fin j, Finsupp.single (e k) 2) =
      (1 / 2 : ℝ) ^ j * (X.submatrix e id).det ^ 2 := by
  rw [eq12_cauchy_binet_coeff X B₀ E hB₀ e]
  simp [hdiag]

end CauchyBinetEq12

/-!
## 2. Skew-symmetric resolvents and their closure (Cayley characterization)
-/

section ResolventClosure

/-- For a skew-symmetric matrix `E` (`Eᵀ = -E`), the quadratic form `v ⬝ᵥ E v` vanishes. -/
theorem skew_dotProduct_mulVec_self {j : ℕ} (E : Matrix (Fin j) (Fin j) ℝ)
    (hE : Eᵀ = -E) (v : Fin j → ℝ) :
    dotProduct v (E.mulVec v) = 0 := by
  have h1 : dotProduct v (E.mulVec v) = dotProduct (Eᵀ.mulVec v) v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hE, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm] at h1
  rw [dotProduct_comm]
  linarith

/-- For every skew-symmetric matrix `E`, `1 + E` is invertible (`IsUnit (1 + E)`). -/
theorem skew_one_add_isUnit {j : ℕ} (E : Matrix (Fin j) (Fin j) ℝ) (hE : Eᵀ = -E) :
    IsUnit (1 + E) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have hsub : (1 + E).mulVec (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  have hdot : dotProduct (u - v) ((1 + E).mulVec (u - v)) = 0 := by
    rw [hsub, dotProduct_zero]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add,
    skew_dotProduct_mulVec_self E hE (u - v), add_zero] at hdot
  have hzero : u - v = 0 := by
    ext i
    have hsum : ∑ k : Fin j, (u - v) k * (u - v) k = 0 := hdot
    have hsq : ∀ k : Fin j, 0 ≤ (u - v) k * (u - v) k := fun k ↦ mul_self_nonneg _
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hsq k)).mp hsum i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  exact sub_eq_zero.mp hzero

/-- The closed Cayley locus containing all resolvents `C_E = (1 + E)⁻¹` of skew-symmetric
matrices `E`, together with all their limit points. -/
def resolventClosure (j : ℕ) : Set (Matrix (Fin j) (Fin j) ℝ) :=
  {C | Cᵀ + C = (2 : ℝ) • (Cᵀ * C)}

/-- The Stiefel manifold of isometric inclusions `X : ℝ^j → ℝ^n` (`Xᵀ X = 1`). -/
def isometrySpace (n j : ℕ) : Set (Matrix (Fin n) (Fin j) ℝ) :=
  {X | Xᵀ * X = 1}

/-- Every skew-symmetric resolvent `C_E = (1 + E)⁻¹` lies in `resolventClosure j`
and is a contraction (`dotProduct (C_E v) (C_E v) ≤ dotProduct v v`). -/
theorem skew_resolvent_cayley {j : ℕ} (E : Matrix (Fin j) (Fin j) ℝ) (hE : Eᵀ = -E) :
    let C := (1 + E)⁻¹
    (1 + E) * C = 1 ∧
    C ∈ resolventClosure j ∧
    ∀ v : Fin j → ℝ, dotProduct (C.mulVec v) (C.mulVec v) ≤ dotProduct v v := by
  intro C
  have hu : IsUnit (1 + E) := skew_one_add_isUnit E hE
  have hmul : (1 + E) * C = 1 :=
    Matrix.mul_nonsing_inv (1 + E) ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hmulT : Cᵀ * (1 + E)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
  refine ⟨hmul, ?_, ?_⟩
  · change Cᵀ + C = (2 : ℝ) • (Cᵀ * C)
    have hsum : (1 + E) + (1 + E)ᵀ = (2 : ℝ) • (1 : Matrix (Fin j) (Fin j) ℝ) := by
      rw [Matrix.transpose_add, Matrix.transpose_one, hE]
      ext a b
      simp [two_smul]
      ring
    calc Cᵀ + C
        = Cᵀ * ((1 + E) * C) + (Cᵀ * (1 + E)ᵀ) * C := by rw [hmul, hmulT, Matrix.mul_one, Matrix.one_mul]
      _ = Cᵀ * ((1 + E) + (1 + E)ᵀ) * C := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = Cᵀ * ((2 : ℝ) • (1 : Matrix (Fin j) (Fin j) ℝ)) * C := by rw [hsum]
      _ = (2 : ℝ) • (Cᵀ * C) := by simp [Matrix.mul_smul, Matrix.smul_mul]
  · intro v
    set w := C.mulVec v
    have hv : (1 + E).mulVec w = v := by
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    have hnorm : dotProduct v v = dotProduct w w + dotProduct (E.mulVec w) (E.mulVec w) := by
      rw [← hv, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, add_dotProduct,
        add_dotProduct, skew_dotProduct_mulVec_self E hE w, dotProduct_comm (E.mulVec w) w,
        skew_dotProduct_mulVec_self E hE w]
      ring
    have hnonneg : 0 ≤ dotProduct (E.mulVec w) (E.mulVec w) :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    linarith

/-- Equivalence between `C ∈ resolventClosure j` and orthogonality of the Cayley
transform `U = 1 - 2 • C`. -/
theorem mem_resolventClosure_iff_cayley_orth {j : ℕ} (C : Matrix (Fin j) (Fin j) ℝ) :
    C ∈ resolventClosure j ↔ (1 - (2 : ℝ) • C)ᵀ * (1 - (2 : ℝ) • C) = 1 := by
  unfold resolventClosure
  simp only [mem_setOf_eq, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  constructor
  · intro h
    have h2 : (2 : ℝ) • (Cᵀ + C) = (4 : ℝ) • (Cᵀ * C) := by
      rw [h, smul_smul]; norm_num
    ext a b
    have h2ab := congrFun (congrFun h2 a) b
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at h2ab
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    linarith
  · intro h
    ext a b
    have hab := congrFun (congrFun h a) b
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hab
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linarith

/-- `isometrySpace n j` is compact. -/
theorem isometrySpace_isCompact (n j : ℕ) : IsCompact (isometrySpace n j) := by
  have hclosed : IsClosed (isometrySpace n j) := by
    refine isClosed_eq ?_ continuous_const
    exact (continuous_id : Continuous (fun X : Matrix (Fin n) (Fin j) ℝ ↦ X)).matrix_transpose.matrix_mul
      continuous_id
  have hsub : isometrySpace n j ⊆ Set.pi univ (fun _ ↦ Set.pi univ (fun _ ↦ Icc (-1 : ℝ) 1)) := by
    intro X hX a _ b _
    have hdiag : (Xᵀ * X) b b = 1 := by rw [hX, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at hdiag
    have hle : X a b * X a b ≤ ∑ k : Fin n, X k b * X k b :=
      Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (X k b)) (Finset.mem_univ a)
    have hsq : X a b ^ 2 ≤ 1 := by
      have : X a b ^ 2 = X a b * X a b := sq (X a b)
      rw [this]
      simpa [Matrix.transpose_apply] using hle.trans_eq hdiag
    exact ⟨by nlinarith, by nlinarith⟩
  exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    hclosed hsub

/-- `resolventClosure j` is compact (and contains all skew-symmetric resolvents). -/
theorem resolventClosure_isCompact (j : ℕ) : IsCompact (resolventClosure j) := by
  have hid : Continuous (id : Matrix (Fin j) (Fin j) ℝ → Matrix (Fin j) (Fin j) ℝ) := continuous_id
  have hclosed : IsClosed (resolventClosure j) := by
    refine isClosed_eq ?_ ?_
    · exact hid.matrix_transpose.add hid
    · exact (continuous_const : Continuous (fun _ : Matrix (Fin j) (Fin j) ℝ ↦ (2 : ℝ))).smul
        (hid.matrix_transpose.matrix_mul hid)
  have hsub : resolventClosure j ⊆ Set.pi univ (fun _ ↦ Set.pi univ (fun _ ↦ Icc (-1 : ℝ) 1)) := by
    intro C hC a _ b _
    have horth : (1 - (2 : ℝ) • C)ᵀ * (1 - (2 : ℝ) • C) = 1 :=
      (mem_resolventClosure_iff_cayley_orth C).mp hC
    set U := 1 - (2 : ℝ) • C
    have hdiag : (Uᵀ * U) b b = 1 := by rw [horth, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at hdiag
    have hle : U a b * U a b ≤ ∑ k : Fin j, U k b * U k b :=
      Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (U k b)) (Finset.mem_univ a)
    have hU : -1 ≤ U a b ∧ U a b ≤ 1 := by
      have hsq : U a b ^ 2 ≤ 1 := by
        have : U a b ^ 2 = U a b * U a b := sq (U a b)
        rw [this]
        simpa [Matrix.transpose_apply] using hle.trans_eq hdiag
      exact ⟨by nlinarith, by nlinarith⟩
    have hUdef : U a b = (if a = b then (1 : ℝ) else 0) - 2 * C a b := by
      simp [U, Matrix.one_apply]
    by_cases hab : a = b
    · rw [if_pos hab] at hUdef
      exact ⟨by linarith, by linarith⟩
    · rw [if_neg hab] at hUdef
      exact ⟨by linarith, by linarith⟩
  exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    hclosed hsub

/-- Orthogonal block decomposition for every matrix `C ∈ resolventClosure j`:
there exist `j₀ k₀ : ℕ`, an orthogonal matrix `Q : Matrix (Fin j) (Fin j₀ ⊕ Fin k₀) ℝ`
(`Qᵀ * Q = 1` and `Q * Qᵀ = 1`), and matrices `C₀ E₀ : Matrix (Fin j₀) (Fin j₀) ℝ` with
`E₀ᵀ = -E₀`, `(1 + E₀) * C₀ = 1`, and `Qᵀ * C * Q = Matrix.fromBlocks C₀ 0 0 0`. -/
theorem resolventClosure_orthogonal_block {j : ℕ} (C : Matrix (Fin j) (Fin j) ℝ)
    (hC : C ∈ resolventClosure j) :
    ∃ (j₀ k₀ : ℕ) (Q : Matrix (Fin j) (Fin j₀ ⊕ Fin k₀) ℝ)
      (C₀ E₀ : Matrix (Fin j₀) (Fin j₀) ℝ),
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
      E₀ᵀ = -E₀ ∧ (1 + E₀) * C₀ = 1 ∧
      Qᵀ * C * Q = Matrix.fromBlocks C₀ 0 0 0 := by
  classical
  let T : EuclideanSpace ℝ (Fin j) →ₗ[ℝ] EuclideanSpace ℝ (Fin j) :=
    Matrix.toEuclideanLin C
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin j)) := LinearMap.ker T
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin j)) := Kᗮ
  let j₀ := Module.finrank ℝ W
  let k₀ := Module.finrank ℝ K
  let bW : OrthonormalBasis (Fin j₀) ℝ W := stdOrthonormalBasis ℝ W
  let bK : OrthonormalBasis (Fin k₀) ℝ K := stdOrthonormalBasis ℝ K
  let col : Fin j₀ ⊕ Fin k₀ → EuclideanSpace ℝ (Fin j) :=
    Sum.elim (fun i ↦ (bW i : EuclideanSpace ℝ (Fin j)))
      (fun i ↦ (bK i : EuclideanSpace ℝ (Fin j)))
  let Q : Matrix (Fin j) (Fin j₀ ⊕ Fin k₀) ℝ :=
    fun r c ↦ col c r
  -- Verify `Qᵀ * Q = 1` from orthonormality of `bW` and `bK` and `W ⊥ K`.
  have hQ_inner : ∀ a b : Fin j₀ ⊕ Fin k₀,
      inner ℝ (col a) (col b) = if a = b then (1 : ℝ) else 0 := by
    intro a b
    rcases a with a | a <;> rcases b with b | b
    · change inner ℝ (bW a : EuclideanSpace ℝ (Fin j)) (bW b : EuclideanSpace ℝ (Fin j)) = _
      simpa using (orthonormal_iff_ite.mp bW.orthonormal a b)
    · have h0 : inner ℝ (bK b : EuclideanSpace ℝ (Fin j)) (bW a : EuclideanSpace ℝ (Fin j)) = 0 :=
        (Submodule.mem_orthogonal K (bW a).1).mp (bW a).2 (bK b).1 (bK b).2
      rw [show col (Sum.inl a) = (bW a : EuclideanSpace ℝ (Fin j)) from rfl,
          show col (Sum.inr b) = (bK b : EuclideanSpace ℝ (Fin j)) from rfl,
          real_inner_comm, h0, if_neg (by simp)]
    · have h0 : inner ℝ (bK a : EuclideanSpace ℝ (Fin j)) (bW b : EuclideanSpace ℝ (Fin j)) = 0 :=
        (Submodule.mem_orthogonal K (bW b).1).mp (bW b).2 (bK a).1 (bK a).2
      rw [show col (Sum.inr a) = (bK a : EuclideanSpace ℝ (Fin j)) from rfl,
          show col (Sum.inl b) = (bW b : EuclideanSpace ℝ (Fin j)) from rfl,
          h0, if_neg (by simp)]
    · change inner ℝ (bK a : EuclideanSpace ℝ (Fin j)) (bK b : EuclideanSpace ℝ (Fin j)) = _
      simpa using (orthonormal_iff_ite.mp bK.orthonormal a b)
  have hQTQ : Qᵀ * Q = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hdot : ∑ r : Fin j, Q r a * Q r b = inner ℝ (col a) (col b) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [Q, dotProduct, star_trivial]
      exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    simpa [Matrix.transpose_apply] using hdot.trans (hQ_inner a b)
  -- Since `j₀ + k₀ = j`, `Fin j ≃ Fin j₀ ⊕ Fin k₀`, so `Qᵀ * Q = 1` implies `Q * Qᵀ = 1`.
  have hcard : j₀ + k₀ = j := by
    have h := K.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at h
    dsimp [j₀, k₀, W]
    omega
  let eIdx : Fin j₀ ⊕ Fin k₀ ≃ Fin j :=
    (finSumFinEquiv).trans (finCongr hcard)
  have hQQT : Q * Qᵀ = 1 := by
    let Qsq : Matrix (Fin j) (Fin j) ℝ := Q.submatrix id eIdx.symm
    have hsq : Qsqᵀ * Qsq = 1 := by
      ext a b
      have h1 := congrFun (congrFun hQTQ (eIdx.symm a)) (eIdx.symm b)
      simpa [Qsq, Matrix.mul_apply, Matrix.one_apply, eIdx.symm.injective.eq_iff] using h1
    have hsq2 : Qsq * Qsqᵀ = 1 := mul_eq_one_comm.mp hsq
    ext a b
    have h2 := congrFun (congrFun hsq2 a) b
    rw [Matrix.mul_apply] at h2 ⊢
    calc ∑ c : Fin j₀ ⊕ Fin k₀, Q a c * Qᵀ c b
        = ∑ c : Fin j, Q a (eIdx.symm c) * Qᵀ (eIdx.symm c) b :=
          (Equiv.sum_comp eIdx.symm (fun c ↦ Q a c * Qᵀ c b)).symm
      _ = (1 : Matrix (Fin j) (Fin j) ℝ) a b := h2
  -- Show `T` maps `W` into `W` using orthogonality of `U = 1 - 2 • C`.
  have hlin_apply : ∀ (A : Matrix (Fin j) (Fin j) ℝ) (x : EuclideanSpace ℝ (Fin j)),
      (Matrix.toEuclideanLin A x).ofLp = A.mulVec x.ofLp := by
    intro A x; rfl
  have horth : (1 - (2 : ℝ) • C)ᵀ * (1 - (2 : ℝ) • C) = 1 :=
    (mem_resolventClosure_iff_cayley_orth C).mp hC
  have hU_inner : ∀ x y : EuclideanSpace ℝ (Fin j),
      inner ℝ (Matrix.toEuclideanLin (1 - (2 : ℝ) • C) x)
              (Matrix.toEuclideanLin (1 - (2 : ℝ) • C) y) = inner ℝ x y := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, hlin_apply]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, horth, Matrix.one_mulVec, dotProduct_comm]
  have hTW : ∀ w ∈ W, T w ∈ W := by
    intro w hw
    rw [Submodule.mem_orthogonal] at hw ⊢
    intro v hv
    have hTv : T v = 0 := LinearMap.mem_ker.mp hv
    have hUv : Matrix.toEuclideanLin (1 - (2 : ℝ) • C) v = v := by
      ext i
      have hTv_i : (C.mulVec v.ofLp) i = 0 := congrFun (congrArg WithLp.ofLp hTv) i
      change ((1 - (2 : ℝ) • C).mulVec v.ofLp) i = v.ofLp i
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      simp [hTv_i]
    have hUw_v : inner ℝ (Matrix.toEuclideanLin (1 - (2 : ℝ) • C) w) v = 0 := by
      rw [← hUv, hU_inner w v, real_inner_comm]
      exact hw v hv
    have hTw_eq : Matrix.toEuclideanLin (1 - (2 : ℝ) • C) w = w - (2 : ℝ) • T w := by
      ext i
      change ((1 - (2 : ℝ) • C).mulVec w.ofLp) i = w.ofLp i - 2 * (C.mulVec w.ofLp) i
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      simp
    rw [hTw_eq, inner_sub_left, inner_smul_left, real_inner_comm v w, hw v hv] at hUw_v
    simp only [conj_trivial, zero_sub, neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero,
      false_or] at hUw_v
    rw [real_inner_comm]
    exact hUw_v
  -- Now inspect the blocks of `Qᵀ * C * Q`.
  let M : Matrix (Fin j₀ ⊕ Fin k₀) (Fin j₀ ⊕ Fin k₀) ℝ := Qᵀ * C * Q
  let C₀ : Matrix (Fin j₀) (Fin j₀) ℝ := M.submatrix Sum.inl Sum.inl
  have hM_entry : ∀ a b : Fin j₀ ⊕ Fin k₀, M a b = inner ℝ (col a) (T (col b)) := by
    intro a b
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, star_trivial, hlin_apply,
      Matrix.mulVec, dotProduct, Q]
    calc ∑ x : Fin j, (∑ x_1 : Fin j, col a x_1 * C x_1 x) * col b x
        = ∑ x_1 : Fin j, ∑ x : Fin j, col a x_1 * C x_1 x * col b x := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      _ = ∑ x_1 : Fin j, (∑ x : Fin j, C x_1 x * col b x) * col a x_1 := by
          refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hM_block : M = Matrix.fromBlocks C₀ 0 0 0 := by
    ext a b
    rcases a with a | a <;> rcases b with b | b
    · rfl
    · rw [hM_entry]
      have h0 : T (col (Sum.inr b)) = 0 := LinearMap.mem_ker.mp (bK b).2
      simp [h0]
    · rw [hM_entry]
      have hmem : T (col (Sum.inl b)) ∈ W := hTW _ (bW b).2
      have h0 := (Submodule.mem_orthogonal K _).mp hmem (bK a).1 (bK a).2
      simpa [col] using h0
    · rw [hM_entry]
      have h0 : T (col (Sum.inr b)) = 0 := LinearMap.mem_ker.mp (bK b).2
      simp [h0]
  -- Show `C₀` is invertible (`IsUnit C₀`) because `T` is injective on `W`.
  have hC₀_unit : IsUnit C₀ := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv
    have hsub : C₀.mulVec (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    let w : EuclideanSpace ℝ (Fin j) := ∑ i : Fin j₀, (u - v) i • (bW i : EuclideanSpace ℝ (Fin j))
    have hwW : w ∈ W := Submodule.sum_mem W fun i _ ↦ Submodule.smul_mem W _ (bW i).2
    have hTwW : T w ∈ W := hTW w hwW
    have hTw0 : T w = 0 := by
      -- Every inner product with `bW a` vanishes, and `T w ∈ W`.
      have hcoord : ∀ a : Fin j₀, inner ℝ (bW a : EuclideanSpace ℝ (Fin j)) (T w) = 0 := by
        intro a
        have h1 : inner ℝ (bW a : EuclideanSpace ℝ (Fin j)) (T w) =
            ∑ i : Fin j₀, (u - v) i * inner ℝ (bW a : EuclideanSpace ℝ (Fin j))
              (T (bW i : EuclideanSpace ℝ (Fin j))) := by
          simp only [w, map_sum, map_smul, inner_sum, inner_smul_right]
        rw [h1]
        have h2 : ∑ i : Fin j₀, (u - v) i * inner ℝ (bW a : EuclideanSpace ℝ (Fin j))
            (T (bW i : EuclideanSpace ℝ (Fin j))) = C₀.mulVec (u - v) a := by
          simp only [Matrix.mulVec, dotProduct, C₀, Matrix.submatrix_apply, hM_entry]
          refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [h2, hsub]; rfl
      have hW0 : (⟨T w, hTwW⟩ : W) = 0 := by
        apply bW.repr.injective
        ext a
        simpa [OrthonormalBasis.repr_apply_apply] using hcoord a
      exact congrArg Subtype.val hW0
    have hwK : w ∈ K := LinearMap.mem_ker.mpr hTw0
    have hw0 : w = 0 := by
      have h0 : inner ℝ w w = 0 := (Submodule.mem_orthogonal K w).mp hwW w hwK
      exact inner_self_eq_zero.mp h0
    have hW0 : (⟨w, hwW⟩ : W) = 0 := Subtype.ext hw0
    have hrepr := congrArg bW.repr hW0
    ext i
    have hi := congrFun (congrArg WithLp.ofLp hrepr) i
    simp only [map_zero, PiLp.zero_apply] at hi
    have hsum_repr : bW.repr ⟨w, hwW⟩ i = (u - v) i := by
      have hEq : (⟨w, hwW⟩ : W) = ∑ k : Fin j₀, (u - v) k • bW k := by
        ext r; simp [w]
      rw [hEq, map_sum]
      simp [map_smul, OrthonormalBasis.repr_self, PiLp.ofLp_single, Pi.single_apply]
    rw [hsum_repr] at hi
    exact sub_eq_zero.mp hi
  -- Define `E₀ = C₀⁻¹ - 1` and verify `(1 + E₀) * C₀ = 1` and `E₀ᵀ = -E₀`.
  let E₀ : Matrix (Fin j₀) (Fin j₀) ℝ := C₀⁻¹ - 1
  have hC₀_det_unit : IsUnit C₀.det := (Matrix.isUnit_iff_isUnit_det C₀).mp hC₀_unit
  have hC₀_inv : C₀⁻¹ * C₀ = 1 := Matrix.nonsing_inv_mul C₀ hC₀_det_unit
  have hC₀_mul_inv : C₀ * C₀⁻¹ = 1 := Matrix.mul_nonsing_inv C₀ hC₀_det_unit
  have h1E₀ : (1 + E₀) * C₀ = 1 := by
    simp [E₀, hC₀_inv]
  have hM_cayley : Mᵀ + M = (2 : ℝ) • (Mᵀ * M) := by
    have hMT : Mᵀ = Qᵀ * Cᵀ * Q := by
      simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hMM : Mᵀ * M = Qᵀ * (Cᵀ * C) * Q := by
      rw [hMT]
      calc Qᵀ * Cᵀ * Q * (Qᵀ * C * Q)
          = Qᵀ * Cᵀ * (Q * Qᵀ) * C * Q := by simp only [Matrix.mul_assoc]
        _ = Qᵀ * (Cᵀ * C) * Q := by rw [hQQT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hCeq : Cᵀ + C = (2 : ℝ) • (Cᵀ * C) := hC
    rw [hMM, hMT]
    calc Qᵀ * Cᵀ * Q + Qᵀ * C * Q
        = Qᵀ * (Cᵀ + C) * Q := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = Qᵀ * ((2 : ℝ) • (Cᵀ * C)) * Q := by rw [hCeq]
      _ = (2 : ℝ) • (Qᵀ * (Cᵀ * C) * Q) := by simp [Matrix.mul_smul, Matrix.smul_mul]
  have hC₀_cayley : C₀ᵀ + C₀ = (2 : ℝ) • (C₀ᵀ * C₀) := by
    rw [hM_block] at hM_cayley
    ext a b
    have h1 := congrFun (congrFun hM_cayley (Sum.inl a)) (Sum.inl b)
    simpa [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
      Matrix.fromBlocks_smul] using h1
  have hE₀_skew : E₀ᵀ = -E₀ := by
    have hC₀T_mul : C₀⁻¹ᵀ * C₀ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hC₀_mul_inv, Matrix.transpose_one]
    have hinv_sum : C₀⁻¹ + C₀⁻¹ᵀ = (2 : ℝ) • (1 : Matrix (Fin j₀) (Fin j₀) ℝ) := by
      calc C₀⁻¹ + C₀⁻¹ᵀ
          = C₀⁻¹ᵀ * C₀ᵀ * C₀⁻¹ + C₀⁻¹ᵀ * (C₀ * C₀⁻¹) := by
            rw [hC₀T_mul, Matrix.one_mul, hC₀_mul_inv, Matrix.mul_one]
        _ = C₀⁻¹ᵀ * (C₀ᵀ + C₀) * C₀⁻¹ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = C₀⁻¹ᵀ * ((2 : ℝ) • (C₀ᵀ * C₀)) * C₀⁻¹ := by rw [hC₀_cayley]
        _ = (2 : ℝ) • ((C₀⁻¹ᵀ * C₀ᵀ) * (C₀ * C₀⁻¹)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = (2 : ℝ) • (1 : Matrix (Fin j₀) (Fin j₀) ℝ) := by
            rw [hC₀T_mul, hC₀_mul_inv, Matrix.mul_one]
    ext a b
    have h1 := congrFun (congrFun hinv_sum a) b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h1
    simp only [E₀, Matrix.transpose_sub, Matrix.transpose_one, Matrix.neg_apply, Matrix.sub_apply,
      Matrix.one_apply]
    linarith
  exact ⟨j₀, k₀, Q, C₀, E₀, hQTQ, hQQT, hE₀_skew, h1E₀, hM_block⟩

end ResolventClosure

/-!
## 3. Non-singularity and uniform invertibility of Eq. (11)
-/

section Eq11Invertibility

/-- For any injective `X : Matrix (Fin n) (Fin j) ℝ`, any lower-triangular `B₀` with
nonzero diagonal, and any `C ∈ resolventClosure j`, the normalized determinant
polynomial `det (1 - C + (Xᵀ * R * B₀ * R * X) * C)` is nonzero. -/
theorem eq11_slopePolynomial_nonzero {n j : ℕ}
    (X : Matrix (Fin n) (Fin j) ℝ) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin j) (Fin j) ℝ)
    (hX : Function.Injective X.mulVec)
    (hB₀ : B₀.IsLowerTriangular) (hd : ∀ i, B₀ i i ≠ 0)
    (hC : C ∈ resolventClosure j) :
    normalizedSlopePolynomial X B₀ C ≠ 0 := by
  obtain ⟨j₀, k₀, Q, C₀, E₀, hQTQ, hQQT, _hE₀, h1E₀, hQblock⟩ :=
    resolventClosure_orthogonal_block C hC
  let XQ : Matrix (Fin n) (Fin j₀ ⊕ Fin k₀) ℝ := X * Q
  have hXQ : Function.Injective XQ.mulVec := by
    intro u v huv
    have hQinj : Function.Injective Q.mulVec := by
      intro a b hab
      have := congrArg Qᵀ.mulVec hab
      simpa [Matrix.mulVec_mulVec, hQTQ] using this
    exact hQinj (hX (by simpa [XQ, Matrix.mulVec_mulVec] using huv))
  obtain ⟨r, hr⟩ := normalized_split_slope_nonzero XQ B₀ C₀ E₀ hXQ hB₀ hd h1E₀
  intro hzero
  have heval := congrArg (MvPolynomial.eval r) hzero
  rw [normalizedSlopePolynomial_eval, map_zero] at heval
  let R := Matrix.diagonal r
  let Z := Matrix.fromBlocks C₀ (0 : Matrix (Fin j₀) (Fin k₀) ℝ) 0 (0 : Matrix (Fin k₀) (Fin k₀) ℝ)
  -- Conjugating `1 - C + (Xᵀ R B₀ R X) C` by the orthogonal matrix `Q` gives `1 - Z + (XQᵀ R B₀ R XQ) Z`.
  have hconj : Qᵀ * (1 - C + (Xᵀ * R * B₀ * R * X) * C) * Q =
      1 - Z + (XQᵀ * R * B₀ * R * XQ) * Z := by
    have hXQ_T : XQᵀ = Qᵀ * Xᵀ := Matrix.transpose_mul X Q
    have hCeq : C = Q * Z * Qᵀ := by
      calc C = (Q * Qᵀ) * C * (Q * Qᵀ) := by rw [hQQT, Matrix.one_mul, Matrix.mul_one]
        _ = Q * (Qᵀ * C * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = Q * Z * Qᵀ := by rw [hQblock]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, hQTQ, hQblock]
    congr 1
    calc Qᵀ * ((Xᵀ * R * B₀ * R * X) * C) * Q
        = Qᵀ * (Xᵀ * R * B₀ * R * X) * (Q * Z * Qᵀ) * Q := by
          rw [hCeq]; simp only [Matrix.mul_assoc]
      _ = (Qᵀ * Xᵀ) * R * B₀ * R * (X * Q) * Z * (Qᵀ * Q) := by
          simp only [Matrix.mul_assoc]
      _ = (XQᵀ * R * B₀ * R * XQ) * Z := by
          rw [hQTQ, Matrix.mul_one, hXQ_T]
  have hcard : j₀ + k₀ = j := by
    have h1 := congrArg Matrix.trace hQTQ
    have h2 := congrArg Matrix.trace hQQT
    rw [Matrix.trace_mul_comm] at h1
    have h3 : (Fintype.card (Fin j₀ ⊕ Fin k₀) : ℝ) = (Fintype.card (Fin j) : ℝ) := by
      simpa [Matrix.trace_one] using h1.symm.trans h2
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add] at h3
    exact_mod_cast h3
  let eIdx : Fin j₀ ⊕ Fin k₀ ≃ Fin j := (finSumFinEquiv).trans (finCongr hcard)
  let Qsq : Matrix (Fin j) (Fin j) ℝ := Q.submatrix id eIdx.symm
  have hdet_eq : (1 - Z + (XQᵀ * R * B₀ * R * XQ) * Z).det =
      (1 - C + (Xᵀ * R * B₀ * R * X) * C).det := by
    rw [← hconj]
    have hreidx : (Qᵀ * (1 - C + (Xᵀ * R * B₀ * R * X) * C) * Q).det =
        (Qsqᵀ * (1 - C + (Xᵀ * R * B₀ * R * X) * C) * Qsq).det := by
      have hsub : Qsqᵀ * (1 - C + (Xᵀ * R * B₀ * R * X) * C) * Qsq =
          (Qᵀ * (1 - C + (Xᵀ * R * B₀ * R * X) * C) * Q).submatrix eIdx.symm eIdx.symm := by
        ext a b
        simp [Qsq, Matrix.mul_apply]
      rw [hsub, Matrix.det_submatrix_equiv_self]
    rw [hreidx, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hQsq_det : Qsq.det * Qsq.det = 1 := by
      have hsq : Qsqᵀ * Qsq = 1 := by
        ext a b
        have h1 := congrFun (congrFun hQTQ (eIdx.symm a)) (eIdx.symm b)
        simpa [Qsq, Matrix.mul_apply, Matrix.one_apply, eIdx.symm.injective.eq_iff] using h1
      have hd1 := congrArg Matrix.det hsq
      simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using hd1
    calc Qsq.det * (1 - C + Xᵀ * R * B₀ * R * X * C).det * Qsq.det
        = (Qsq.det * Qsq.det) * (1 - C + Xᵀ * R * B₀ * R * X * C).det := by ring
      _ = (1 - C + Xᵀ * R * B₀ * R * X * C).det := by rw [hQsq_det, one_mul]
  exact hr (hdet_eq.trans heval)

/-- Main uniform invertibility theorem for Eqs. (11)–(12) of `PL-joint-reviewed.pdf` (§2, p. 7):
for any dimensions `n, j` and finite constraint count `m`, any lower-triangular `B₀ α`
with nonzero diagonal (e.g. `B₀ α i i = 1/2`), and any branch patterns `b α : Fin n → Bool`,
there exist a finite set of slope vectors `a ∈ (1, 2)^n` and a uniform positive constant
`δ > 0` such that for EVERY family `(X, C)` of isometric inclusions (`(X α)ᵀ * X α = 1`)
and limit resolvents (`C α ∈ resolventClosure j`, including every `C_E = (1 + E)⁻¹` with
`Eᵀ = -E`), there is some `a` in the finite set making every matrix
`ℬ α = 1 - C α + ((X α)ᵀ * R α * B₀ α * R α * X α) * C α` (where `R α = diag(branchSlopes (b α) a)`)
invertible (`IsUnit`) with uniform determinant-product reserve `δ < ∏ α, |det (ℬ α)|`. -/
theorem eq11_uniform_invertibility {n j m : ℕ}
    (B₀ : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin m → Fin n → Bool)
    (hB₀ : ∀ α, (B₀ α).IsLowerTriangular)
    (hd : ∀ α i, B₀ α i i ≠ 0) :
    ∃ (choices : Finset {a : Fin n → ℝ // ∀ i, a i ∈ Ioo (1 : ℝ) 2}) (δ : ℝ),
      0 < δ ∧
      ∀ (X : Fin m → Matrix (Fin n) (Fin j) ℝ)
        (C : Fin m → Matrix (Fin j) (Fin j) ℝ),
        (∀ α, X α ∈ isometrySpace n j) →
        (∀ α, C α ∈ resolventClosure j) →
        ∃ a ∈ choices,
          (∀ α : Fin m,
            let R := Matrix.diagonal (branchSlopes (b α) a.val)
            IsUnit (1 - C α + ((X α)ᵀ * R * B₀ α * R * X α) * C α)) ∧
          δ < ∏ α : Fin m,
            let R := Matrix.diagonal (branchSlopes (b α) a.val)
            |(1 - C α + ((X α)ᵀ * R * B₀ α * R * X α) * C α).det| := by
  let Y := (Fin m → Matrix (Fin n) (Fin j) ℝ) × (Fin m → Matrix (Fin j) (Fin j) ℝ)
  let K : Set Y :=
    (Set.pi univ fun _ : Fin m ↦ isometrySpace n j) ×ˢ
    (Set.pi univ fun _ : Fin m ↦ resolventClosure j)
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isometrySpace_isCompact n j).prod
      (isCompact_univ_pi fun _ ↦ resolventClosure_isCompact j)
  let p : Fin m → Y → MvPolynomial (Fin n) ℝ :=
    fun α y ↦ normalizedSlopePolynomial (y.1 α) (B₀ α) (y.2 α)
  have hp : ∀ y ∈ K, ∀ α, p α y ≠ 0 := by
    intro y hy α
    have hXorth : (y.1 α)ᵀ * y.1 α = 1 := hy.1 α (mem_univ α)
    have hXinj : Function.Injective (y.1 α).mulVec := by
      intro u v huv
      have := congrArg (y.1 α)ᵀ.mulVec huv
      simpa [Matrix.mulVec_mulVec, hXorth] using this
    have hCmem : y.2 α ∈ resolventClosure j := hy.2 α (mem_univ α)
    exact eq11_slopePolynomial_nonzero (y.1 α) (B₀ α) (y.2 α) hXinj (hB₀ α) (hd α) hCmem
  have hc : ∀ α r, Continuous (fun y : Y ↦ MvPolynomial.eval r (p α y)) := by
    intro α r
    have heq : (fun y : Y ↦ MvPolynomial.eval r (p α y)) = fun y : Y ↦
        (1 - y.2 α + ((y.1 α)ᵀ * Matrix.diagonal r * B₀ α * Matrix.diagonal r * y.1 α) * y.2 α).det := by
      funext y
      exact normalizedSlopePolynomial_eval (y.1 α) (B₀ α) (y.2 α) r
    rw [heq]
    have hc1 : Continuous (fun y : Y ↦ y.1 α) := (continuous_apply α).comp continuous_fst
    have hc2 : Continuous (fun y : Y ↦ y.2 α) := (continuous_apply α).comp continuous_snd
    exact ((continuous_const.sub hc2).add
      (((((hc1.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_const).matrix_mul
        continuous_const).matrix_mul hc1).matrix_mul hc2)).matrix_det
  obtain ⟨choices, δ, hδ, hchoose⟩ :=
    uniform_branch_choice K hK p b Finset.univ hp hc
  refine ⟨choices, δ, hδ, fun X C hX hC ↦ ?_⟩
  have hyK : (X, C) ∈ K := ⟨fun α _ ↦ hX α, fun α _ ↦ hC α⟩
  obtain ⟨a, ha_mem, hprod⟩ := hchoose (X, C) hyK
  have hprod' : δ < ∏ α : Fin m,
      |(1 - C α + ((X α)ᵀ * Matrix.diagonal (branchSlopes (b α) a.val) * B₀ α *
        Matrix.diagonal (branchSlopes (b α) a.val) * X α) * C α).det| := by
    simpa only [p, normalizedSlopePolynomial_eval] using hprod
  refine ⟨a, ha_mem, fun α ↦ ?_, hprod'⟩
  have hdet_ne : (1 - C α + ((X α)ᵀ * Matrix.diagonal (branchSlopes (b α) a.val) * B₀ α *
      Matrix.diagonal (branchSlopes (b α) a.val) * X α) * C α).det ≠ 0 := by
    intro h0
    have hprod0 : (∏ β : Fin m,
        |(1 - C β + ((X β)ᵀ * Matrix.diagonal (branchSlopes (b β) a.val) * B₀ β *
          Matrix.diagonal (branchSlopes (b β) a.val) * X β) * C β).det|) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ α) (by simp [h0])
    linarith
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)

end Eq11Invertibility

end PL
