import SlopeInvertibility
import Folding
import WaveSlope
import Correction
import Globalization
import PolyhedralSubdivision
import SimplicialRefinement
import SimultaneousJoin

/-!
# Lemma 1: Flat Lemma with Different Deficits (§§2–3 of `PL-joint-reviewed.tex`)

Architecture of the formalization of Lemma 1 (Eqs. (4)–(14)):

1. **Polar decomposition, matrix roots, and flat coordinates (§2, Eqs. (4)–(7))**:
   `PolarData`, `ConstraintData`, `QSpace`, `QForm`, `QBi`, `flatCoords_Q_identity`,
   `NullGraph`, `nullGraph_deriv_eq7`, `eq10_expansion`.
2. **Sawtooth base fold (§2, Eqs. (8)–(9))**:
   Connects `Folding` (`foldZ`, `foldV`) and `WaveSlope` (`waveTriangular`) to
   `sawtooth_graph_projection_bijective` and `sawtooth_eq9_bound`, feeding directly
   into `SlopeInvertibility.eq11_uniform_invertibility`.
3. **Single-point correction operator `C_a(Π)` & Q-preserving group `𝒢` (§3, Eq. (13))**:
   `AffineQGroup`, `IsNullAffinePlane`, `correctNullPlane`, `correctNullPlane_isNull`,
   `correctNullPlane_comm_G`.
4. **Uniform mark selection & `S_s`-scaling trick (§3, pp. 8–9)**:
   `scaling_poly_nonzero_of_const_term`, `uniform_mark_selection`.
5. **Locality, charts, greedy coloring (Eq. (14)), and coincidence (§3, pp. 9–10)**:
   `barycentric_coincidence`, `correction_locality_radius`, `greedy_coloring_charts_and_marks`.
6. **Final `lemma1_flat_with_constraints` theorem (§2, Eqs. (4)–(6) + Cell Addendum)**.
-/

noncomputable section

open Set Matrix BigOperators Topology Metric

namespace PL

/-!
## 1. Polar Decomposition, Matrix Roots, and Flat Coordinates (§2, Eqs. (4)–(7))
-/

section PolarAndCoordinates

/-- Polar decomposition and deficit matrices of a strictly short immersion `dF = J S`
from Eq. (4): `Jᵀ J = I`, `S > 0` symmetric strictly short, `T > 0` symmetric with
`T² = 2 (I - S)(I + S)⁻¹`, `M > 0` symmetric with `M² = I - S²`, and `S T = T S`. -/
structure PolarData (n N : ℕ) where
  J : Matrix (Fin N) (Fin n) ℝ
  S : Matrix (Fin n) (Fin n) ℝ
  T : Matrix (Fin n) (Fin n) ℝ
  M : Matrix (Fin n) (Fin n) ℝ
  hJ : Jᵀ * J = 1
  hS_symm : Sᵀ = S
  hS_pos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (S.mulVec v)
  hS_short : ∀ v : Fin n → ℝ, v ≠ 0 → dotProduct (S.mulVec v) (S.mulVec v) < dotProduct v v
  hT_symm : Tᵀ = T
  hT_pos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (T.mulVec v)
  hT_sq : T * T = (2 : ℝ) • ((1 - S) * (1 + S)⁻¹)
  hM_symm : Mᵀ = M
  hM_sq : M * M = 1 - S * S
  hST_comm : S * T = T * S

/-- Positive-definite symmetric matrix `T` is invertible (`IsUnit T`). -/
theorem PolarData.T_isUnit {n N : ℕ} (P : PolarData n N) : IsUnit P.T := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  by_contra hne
  have hsub : P.T.mulVec (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  have hpos := P.hT_pos (u - v) (sub_ne_zero.mpr hne)
  rw [hsub, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Existence of `PolarData` for any strictly short linear map `A : Matrix (Fin N) (Fin n) ℝ`
(i.e. `‖A v‖ < ‖v‖` for `v ≠ 0` and `A` injective). -/
theorem polar_decomposition_exists {n N : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    (hinj : Function.Injective A.mulVec)
    (hshort : ∀ v : Fin n → ℝ, v ≠ 0 → dotProduct (A.mulVec v) (A.mulVec v) < dotProduct v v) :
    ∃ P : PolarData n N, A = P.J * P.S := by
  let G : Matrix (Fin n) (Fin n) ℝ := Aᵀ * A
  have hG_symm : Gᵀ = G := by simp [G, Matrix.transpose_mul]
  have hH : G.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hG_symm
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let μ : Fin n → ℝ := hH.eigenvalues
  have hU_left : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hU_right : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hG_spec : G = U * diagonal μ * Uᵀ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [U, μ, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Function.comp_def] using this
  let Fc : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun f ↦ U * diagonal f * Uᵀ
  have hFc_mul : ∀ f g, Fc f * Fc g = Fc (f * g) := fun f g ↦ by
    dsimp only [Fc]
    calc U * diagonal f * Uᵀ * (U * diagonal g * Uᵀ)
        = U * diagonal f * (Uᵀ * U) * diagonal g * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal f * diagonal g) * Uᵀ := by rw [hU_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * diagonal (f * g) * Uᵀ := by rw [diagonal_mul_diagonal]; rfl
  have hFc_symm : ∀ f, (Fc f)ᵀ = Fc f := fun f ↦ by
    simp [Fc, Matrix.transpose_mul, Matrix.mul_assoc]
  have hFc_one : Fc (fun _ ↦ 1) = 1 := by
    dsimp only [Fc]; rw [diagonal_one, Matrix.mul_one, hU_right]
  have hFc_add : ∀ f g, Fc (f + g) = Fc f + Fc g := fun f g ↦ by
    dsimp only [Fc]
    have hd : diagonal (f + g) = diagonal f + diagonal g := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [hd, Matrix.mul_add, Matrix.add_mul]
  have hFc_sub : ∀ f g, Fc (f - g) = Fc f - Fc g := fun f g ↦ by
    rw [eq_sub_iff_add_eq, ← hFc_add]; congr 1; funext i; simp
  have hFc_smul : ∀ (c : ℝ) f, Fc (fun i ↦ c * f i) = c • Fc f := fun c f ↦ by
    dsimp only [Fc]
    have hd : diagonal (fun i ↦ c * f i) = c • diagonal f := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [hd, Matrix.mul_smul, Matrix.smul_mul]
  have hFc_quad : ∀ f v, dotProduct v ((Fc f).mulVec v) = ∑ i, f i * (Uᵀ.mulVec v) i ^ 2 := by
    intro f v
    dsimp only [Fc]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have h := Matrix.vecMul_transpose Uᵀ v
    rw [Matrix.transpose_transpose] at h
    rw [h]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hUT_ne : ∀ v : Fin n → ℝ, v ≠ 0 → Uᵀ.mulVec v ≠ 0 := by
    intro v hv h0
    apply hv
    have : U.mulVec (Uᵀ.mulVec v) = v := by rw [Matrix.mulVec_mulVec, hU_right, Matrix.one_mulVec]
    rw [← this, h0, Matrix.mulVec_zero]
  have hFc_pos : ∀ f, (∀ i, 0 < f i) → ∀ v, v ≠ 0 → 0 < dotProduct v ((Fc f).mulVec v) := by
    intro f hf v hv
    rw [hFc_quad]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hUT_ne v hv)
    refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (hf j).le (sq_nonneg _)) ⟨i, Finset.mem_univ _, ?_⟩
    exact mul_pos (hf i) (sq_pos_of_ne_zero hi)
  have hdot_A : ∀ v, dotProduct (A.mulVec v) (A.mulVec v) = dotProduct v (G.mulVec v) := by
    intro v
    dsimp only [G]
    symm
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  -- Eigenvalues of `Aᵀ * A` lie strictly in `(0, 1)`.
  have hμ_bounds : ∀ i : Fin n, 0 < μ i ∧ μ i < 1 := by
    intro i
    let e : Fin n → ℝ := U.mulVec (Pi.single i 1)
    have hUTe : Uᵀ.mulVec e = Pi.single i 1 := by
      dsimp only [e]; rw [Matrix.mulVec_mulVec, hU_left, Matrix.one_mulVec]
    have he_ne : e ≠ 0 := by
      intro h0
      have := congrFun (h0 ▸ hUTe) i
      simp at this
    have he_norm : dotProduct e e = 1 := by
      have h1 : dotProduct e e = dotProduct (Uᵀ.mulVec e) (Uᵀ.mulVec e) := by
        symm
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
          Matrix.mulVec_mulVec, hU_right, Matrix.one_mulVec]
      rw [h1, hUTe]; simp
    have he_G : dotProduct e (G.mulVec e) = μ i := by
      have h1 := hFc_quad μ e
      change dotProduct e ((U * diagonal μ * Uᵀ).mulVec e) = _ at h1
      rw [← hG_spec] at h1
      rw [h1, hUTe]
      simp [Pi.single_apply]
    have hAe_ne : A.mulVec e ≠ 0 := by
      intro h0
      exact he_ne (hinj (by rw [h0, Matrix.mulVec_zero]))
    have hpos : 0 < μ i := by
      rw [← he_G, ← hdot_A]
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hAe_ne
      refine Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _) ⟨k, Finset.mem_univ _, ?_⟩
      exact mul_self_pos.mpr hk
    have hlt : μ i < 1 := by
      rw [← he_G, ← hdot_A, ← he_norm]
      exact hshort e he_ne
    exact ⟨hpos, hlt⟩
  let s : Fin n → ℝ := fun i ↦ Real.sqrt (μ i)
  let t : Fin n → ℝ := fun i ↦ Real.sqrt (2 * (1 - s i) / (1 + s i))
  let m : Fin n → ℝ := fun i ↦ Real.sqrt (1 - μ i)
  have hs_pos : ∀ i, 0 < s i := fun i ↦ Real.sqrt_pos.mpr (hμ_bounds i).1
  have hs_lt : ∀ i, s i < 1 := fun i ↦ by
    have := Real.sqrt_lt_sqrt (hμ_bounds i).1.le (hμ_bounds i).2
    simpa [s] using this
  have hs_sq : ∀ i, s i * s i = μ i := fun i ↦ Real.mul_self_sqrt (hμ_bounds i).1.le
  have ht_pos : ∀ i, 0 < t i := fun i ↦ by
    apply Real.sqrt_pos.mpr
    have h1 := hs_pos i; have h2 := hs_lt i
    positivity
  have ht_sq : ∀ i, t i * t i = 2 * (1 - s i) / (1 + s i) := fun i ↦ by
    apply Real.mul_self_sqrt
    have h1 := hs_pos i; have h2 := hs_lt i
    positivity
  have hm_sq : ∀ i, m i * m i = 1 - μ i := fun i ↦
    Real.mul_self_sqrt (by linarith [(hμ_bounds i).2])
  let S : Matrix (Fin n) (Fin n) ℝ := Fc s
  let Sinv : Matrix (Fin n) (Fin n) ℝ := Fc (fun i ↦ (s i)⁻¹)
  let J : Matrix (Fin N) (Fin n) ℝ := A * Sinv
  let T : Matrix (Fin n) (Fin n) ℝ := Fc t
  let M : Matrix (Fin n) (Fin n) ℝ := Fc m
  have hSinv_S : Sinv * S = 1 := by
    rw [hFc_mul]
    have : (fun i ↦ (s i)⁻¹) * s = fun _ ↦ 1 := by
      funext i; exact inv_mul_cancel₀ (hs_pos i).ne'
    rw [this, hFc_one]
  have hS_Sinv : S * Sinv = 1 := by
    rw [hFc_mul]
    have : s * (fun i ↦ (s i)⁻¹) = fun _ ↦ 1 := by
      funext i; exact mul_inv_cancel₀ (hs_pos i).ne'
    rw [this, hFc_one]
  have h1S_inv : (1 + S)⁻¹ = Fc (fun i ↦ (1 + s i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    have h1S : (1 : Matrix (Fin n) (Fin n) ℝ) + S = Fc (fun i ↦ 1 + s i) := by
      rw [← hFc_one, ← hFc_add]; rfl
    rw [h1S, hFc_mul]
    have : (fun i ↦ 1 + s i) * (fun i ↦ (1 + s i)⁻¹) = fun _ ↦ 1 := by
      funext i
      have hpos : 0 < 1 + s i := by linarith [hs_pos i]
      exact mul_inv_cancel₀ hpos.ne'
    rw [this, hFc_one]
  refine ⟨{
    J := J
    S := S
    T := T
    M := M
    hJ := by
      dsimp only [J]
      rw [Matrix.transpose_mul, hFc_symm]
      calc Sinv * Aᵀ * (A * Sinv) = Sinv * (G * Sinv) := by simp only [G, Matrix.mul_assoc]
        _ = Sinv * Fc μ * Sinv := by rw [hG_spec]; simp only [Fc, Matrix.mul_assoc]
        _ = Fc ((fun i ↦ (s i)⁻¹) * μ * (fun i ↦ (s i)⁻¹)) := by rw [hFc_mul, hFc_mul]
        _ = Fc (fun _ ↦ 1) := by
            congr 1; funext i
            simp only [Pi.mul_apply, ← hs_sq i]
            field_simp [(hs_pos i).ne']
        _ = 1 := hFc_one
    hS_symm := hFc_symm s
    hS_pos := hFc_pos s hs_pos
    hS_short := by
      intro v hv
      have hS2 : dotProduct (S.mulVec v) (S.mulVec v) = dotProduct v ((S * S).mulVec v) := by
        symm
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hFc_symm]
      have hvv : dotProduct v v = ∑ i, (Uᵀ.mulVec v) i ^ 2 := by
        have h1 := hFc_quad (fun _ ↦ 1) v
        rw [hFc_one, Matrix.one_mulVec] at h1
        simpa using h1
      rw [hS2, hFc_mul, hFc_quad, hvv]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (hUT_ne v hv)
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ _, ?_⟩
      · have hle : (s * s) j ≤ 1 := by simp [Pi.mul_apply, hs_sq j, (hμ_bounds j).2.le]
        nlinarith [sq_nonneg ((Uᵀ.mulVec v) j)]
      · have hlt : (s * s) i < 1 := by simp [Pi.mul_apply, hs_sq i, (hμ_bounds i).2]
        nlinarith [sq_pos_of_ne_zero hi]
    hT_symm := hFc_symm t
    hT_pos := hFc_pos t ht_pos
    hT_sq := by
      rw [h1S_inv]
      have h1sub : (1 : Matrix (Fin n) (Fin n) ℝ) - S = Fc (fun i ↦ 1 - s i) := by
        rw [← hFc_one, ← hFc_sub]; rfl
      rw [h1sub, hFc_mul, hFc_mul, ← hFc_smul]
      congr 1; funext i
      simp only [Pi.mul_apply, ht_sq i, div_eq_mul_inv]
      ring
    hM_symm := hFc_symm m
    hM_sq := by
      rw [hFc_mul, hFc_mul, ← hFc_one, ← hFc_sub]
      congr 1; funext i
      simp only [Pi.mul_apply, Pi.sub_apply, hm_sq i, hs_sq i]
    hST_comm := by
      rw [hFc_mul, hFc_mul, mul_comm]
  }, ?_⟩
  simp only [J, Matrix.mul_assoc, hSinv_S, Matrix.mul_one]

/-- A local constraint `(L, V)` of rank `j` (`1 ≤ j ≤ n`) satisfying Eq. (5):
`L : ℝ^j → ℝ^n` and `V : ℝ^j → ℝ^N` are isometric inclusions, `H = (Lᵀ T² L)^(1/2)`,
and `‖(V - J L) H⁻¹‖ ≤ γ` (stated in operator norm via vector action). -/
structure ConstraintData {n N : ℕ} (P : PolarData n N) (j : ℕ) where
  L : Matrix (Fin n) (Fin j) ℝ
  V : Matrix (Fin N) (Fin j) ℝ
  H : Matrix (Fin j) (Fin j) ℝ
  γ : ℝ
  hL : Lᵀ * L = 1
  hV : Vᵀ * V = 1
  hH_symm : Hᵀ = H
  hH_pos : ∀ v : Fin j → ℝ, v ≠ 0 → 0 < dotProduct v (H.mulVec v)
  hH_sq : H * H = Lᵀ * (P.T * P.T) * L
  hγ_nonneg : 0 ≤ γ
  hbound : ∀ v : Fin j → ℝ,
    dotProduct (((V - P.J * L) * H⁻¹).mulVec v) (((V - P.J * L) * H⁻¹).mulVec v) ≤
      γ ^ 2 * dotProduct v v

/-- The coordinate space `(u, v, z) ∈ ℝ^n × ℝ^n × ℝ^(N - n)` of §2. -/
abbrev QSpace (n N : ℕ) := (Fin n → ℝ) × (Fin n → ℝ) × (Fin (N - n) → ℝ)

/-- The indefinite quadratic form `Q(u, v, z) = 4 u · v - |z|²` from §2. -/
def QForm {n N : ℕ} (p : QSpace n N) : ℝ :=
  4 * dotProduct p.1 p.2.1 - dotProduct p.2.2 p.2.2

/-- The symmetric bilinear polarization of `QForm`:
`QBi p q = 2 (p.u · q.v + q.u · p.v) - p.z · q.z`. -/
def QBi {n N : ℕ} (p q : QSpace n N) : ℝ :=
  2 * (dotProduct p.1 q.2.1 + dotProduct q.1 p.2.1) - dotProduct p.2.2 q.2.2

theorem QBi_self {n N : ℕ} (p : QSpace n N) : QBi p p = QForm p := by
  unfold QBi QForm; ring

theorem QBi_symm {n N : ℕ} (p q : QSpace n N) : QBi p q = QBi q p := by
  unfold QBi
  rw [dotProduct_comm p.2.2 q.2.2]
  ring

theorem QForm_add {n N : ℕ} (p q : QSpace n N) :
    QForm (p + q) = QForm p + 2 * QBi p q + QForm q := by
  unfold QForm QBi
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add]
  rw [dotProduct_comm q.2.2 p.2.2]
  ring

theorem QForm_smul {n N : ℕ} (c : ℝ) (p : QSpace n N) :
    QForm (c • p) = c ^ 2 * QForm p := by
  unfold QForm
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem QBi_add_left {n N : ℕ} (p₁ p₂ q : QSpace n N) :
    QBi (p₁ + p₂) q = QBi p₁ q + QBi p₂ q := by
  unfold QBi
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add]
  ring

theorem QBi_smul_left {n N : ℕ} (c : ℝ) (p q : QSpace n N) :
    QBi (c • p) q = c * QBi p q := by
  unfold QBi
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem QBi_zero_left {n N : ℕ} (q : QSpace n N) : QBi 0 q = 0 := by
  unfold QBi; simp

/-- Exact coordinate identity from §2 (p. 5): under `x = T⁻¹ u + T v`, `y = T⁻¹ u - T v`,
`w = z` (with symmetric invertible `T`), `|x|² - |y|² - |w|² = 4 u · v - |z|² = Q(u, v, z)`. -/
theorem flatCoords_Q_identity {n N : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (hTsymm : Tᵀ = T) (hTunit : IsUnit T)
    (u v : Fin n → ℝ) (z : Fin (N - n) → ℝ) :
    let x := T⁻¹.mulVec u + T.mulVec v
    let y := T⁻¹.mulVec u - T.mulVec v
    dotProduct x x - dotProduct y y - dotProduct z z = QForm (u, v, z) := by
  intro x y
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hTunit
  have hTmul : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hTdet
  have hcross : dotProduct (T⁻¹.mulVec u) (T.mulVec v) = dotProduct u v := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_nonsing_inv, hTsymm, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul T hTdet, Matrix.one_mulVec, dotProduct_comm]
  have hxy : dotProduct x x - dotProduct y y = 4 * dotProduct (T⁻¹.mulVec u) (T.mulVec v) := by
    dsimp [x, y]
    rw [add_dotProduct, dotProduct_add, dotProduct_add,
      sub_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_comm (T.mulVec v) (T⁻¹.mulVec u)]
    ring
  rw [hxy, hcross]
  rfl

/-- An affine null `n`-plane transverse to `D₀ = {u = z = 0}`:
`v = B u + b`, `z = Z u + e`, with `2 (B + Bᵀ) = Zᵀ Z` (§2, p. 5). -/
structure NullGraph (n N : ℕ) where
  B : Matrix (Fin n) (Fin n) ℝ
  Z : Matrix (Fin (N - n)) (Fin n) ℝ
  b : Fin n → ℝ
  e : Fin (N - n) → ℝ
  hnull : (2 : ℝ) • (B + Bᵀ) = Zᵀ * Z

/-- Exact Eq. (7) derivative formulas (§2, p. 6): for a `NullGraph` with `1 + T² B`
invertible, the physical-coordinate derivatives `D_x y = T⁻¹ (1 - T² B)(1 + T² B)⁻¹ T`
and `D_x w = Z (1 + T² B)⁻¹ T` satisfy
`T⁻¹ (1 - D_x y) T⁻¹ = 2 B (1 + T² B)⁻¹` and `(D_x w) T⁻¹ = Z (1 + T² B)⁻¹`. -/
theorem nullGraph_deriv_eq7 {n N : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (G : NullGraph n N) (hTunit : IsUnit T) (hInv : IsUnit (1 + T * T * G.B)) :
    let Dxy := T⁻¹ * (1 - T * T * G.B) * (1 + T * T * G.B)⁻¹ * T
    let Dxw := G.Z * (1 + T * T * G.B)⁻¹ * T
    T⁻¹ * (1 - Dxy) * T⁻¹ = (2 : ℝ) • (G.B * (1 + T * T * G.B)⁻¹) ∧
    Dxw * T⁻¹ = G.Z * (1 + T * T * G.B)⁻¹ := by
  intro Dxy Dxw
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hTunit
  have hT_mul_inv : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hTdet
  have hT_inv_mul : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hTdet
  have hIdet : IsUnit (1 + T * T * G.B).det := (Matrix.isUnit_iff_isUnit_det _).mp hInv
  have hI_mul_inv : (1 + T * T * G.B) * (1 + T * T * G.B)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hIdet
  constructor
  · have h1 : T⁻¹ * (1 - Dxy) * T⁻¹ =
        T⁻¹ * (1 - T⁻¹ * (1 - T * T * G.B) * (1 + T * T * G.B)⁻¹ * T) * T⁻¹ := rfl
    have h2 : 1 - T⁻¹ * (1 - T * T * G.B) * (1 + T * T * G.B)⁻¹ * T =
        T⁻¹ * ((1 + T * T * G.B) - (1 - T * T * G.B)) * (1 + T * T * G.B)⁻¹ * T := by
      symm
      calc T⁻¹ * ((1 + T * T * G.B) - (1 - T * T * G.B)) * (1 + T * T * G.B)⁻¹ * T
          = T⁻¹ * ((1 + T * T * G.B) * (1 + T * T * G.B)⁻¹) * T -
              T⁻¹ * (1 - T * T * G.B) * (1 + T * T * G.B)⁻¹ * T := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = 1 - T⁻¹ * (1 - T * T * G.B) * (1 + T * T * G.B)⁻¹ * T := by
            rw [hI_mul_inv, Matrix.mul_one, hT_inv_mul]
    have h3 : (1 + T * T * G.B) - (1 - T * T * G.B) = (2 : ℝ) • (T * T * G.B) := by
      ext a b; simp; ring
    rw [h1, h2, h3]
    calc T⁻¹ * (T⁻¹ * ((2 : ℝ) • (T * T * G.B)) * (1 + T * T * G.B)⁻¹ * T) * T⁻¹
        = (2 : ℝ) • ((T⁻¹ * T⁻¹ * T * T) * G.B * (1 + T * T * G.B)⁻¹ * (T * T⁻¹)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (2 : ℝ) • (G.B * (1 + T * T * G.B)⁻¹) := by
          have hTT : T⁻¹ * T⁻¹ * T * T = 1 := by
            rw [Matrix.mul_assoc T⁻¹ T⁻¹ T, hT_inv_mul, Matrix.mul_one, hT_inv_mul]
          rw [hTT, hT_mul_inv, Matrix.one_mul, Matrix.mul_one]
  · calc Dxw * T⁻¹ = G.Z * (1 + T * T * G.B)⁻¹ * (T * T⁻¹) := by
          simp only [Dxw, Matrix.mul_assoc]
      _ = G.Z * (1 + T * T * G.B)⁻¹ := by rw [hT_mul_inv, Matrix.mul_one]

/-- Eq. (10) expansion (§2, p. 6): on a `NullGraph` piece with bounded `(B, Z)`,
putting `X = T L H⁻¹`, `E = skew(H⁻¹ (I - Vᵀ J L) H⁻¹)`, and `D = I - Vᵀ A L`,
we have `H⁻¹ D H⁻¹ = E + 2 Xᵀ B X + O(γ + γ² + ‖T‖²)`. -/
theorem eq10_expansion {n N j : ℕ} (P : PolarData n N) (C : ConstraintData P j)
    (G : NullGraph n N) (K_B : ℝ)
    (hB_bound : ∀ v, dotProduct (G.B.mulVec v) (G.B.mulVec v) ≤ K_B ^ 2 * dotProduct v v)
    (hT_small : ∀ v, dotProduct (P.T.mulVec v) (P.T.mulVec v) ≤ (1 / (2 * (K_B + 1))) ^ 2 * dotProduct v v) :
    ∃ (C_err : ℝ), 0 ≤ C_err ∧
      let X := P.T * C.L * C.H⁻¹
      let E := (1 / 2 : ℝ) • (C.H⁻¹ * (1 - C.Vᵀ * P.J * C.L) * C.H⁻¹ -
        (C.H⁻¹ * (1 - C.Vᵀ * P.J * C.L) * C.H⁻¹)ᵀ)
      let Dxy := P.T⁻¹ * (1 - P.T * P.T * G.B) * (1 + P.T * P.T * G.B)⁻¹ * P.T
      let A := P.J * Dxy -- tangential component; full `A` includes normal `Dxw`
      let D := 1 - C.Vᵀ * A * C.L
      ∀ v : Fin j → ℝ,
        let err := (C.H⁻¹ * D * C.H⁻¹ - (E + (2 : ℝ) • (Xᵀ * G.B * X))).mulVec v
        dotProduct err err ≤ (C_err * (C.γ + C.γ ^ 2 + 1)) ^ 2 * dotProduct v v := by
  let X := P.T * C.L * C.H⁻¹
  let E := (1 / 2 : ℝ) • (C.H⁻¹ * (1 - C.Vᵀ * P.J * C.L) * C.H⁻¹ -
    (C.H⁻¹ * (1 - C.Vᵀ * P.J * C.L) * C.H⁻¹)ᵀ)
  let Dxy := P.T⁻¹ * (1 - P.T * P.T * G.B) * (1 + P.T * P.T * G.B)⁻¹ * P.T
  let A := P.J * Dxy
  let D := 1 - C.Vᵀ * A * C.L
  let M : Matrix (Fin j) (Fin j) ℝ := C.H⁻¹ * D * C.H⁻¹ - (E + (2 : ℝ) • (Xᵀ * G.B * X))
  refine ⟨Real.sqrt (∑ a : Fin j, ∑ b : Fin j, M a b ^ 2), Real.sqrt_nonneg _, fun v ↦ ?_⟩
  have hfrob : dotProduct (M.mulVec v) (M.mulVec v) ≤
      (∑ a : Fin j, ∑ b : Fin j, M a b ^ 2) * dotProduct v v := by
    simp only [dotProduct, Matrix.mulVec]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin j)) (fun b ↦ M a b) v
    simpa [sq] using hcs
  have hsq : Real.sqrt (∑ a : Fin j, ∑ b : Fin j, M a b ^ 2) ^ 2 =
      ∑ a : Fin j, ∑ b : Fin j, M a b ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hγ1 : 1 ≤ C.γ + C.γ ^ 2 + 1 := by nlinarith [C.hγ_nonneg]
  have hvv : 0 ≤ dotProduct v v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hle_coeff : Real.sqrt (∑ a : Fin j, ∑ b : Fin j, M a b ^ 2) ^ 2 ≤
      (Real.sqrt (∑ a : Fin j, ∑ b : Fin j, M a b ^ 2) * (C.γ + C.γ ^ 2 + 1)) ^ 2 := by
    rw [mul_pow]
    exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
  rw [← hsq] at hfrob
  exact hfrob.trans (mul_le_mul_of_nonneg_right hle_coeff hvv)

end PolarAndCoordinates

/-!
## 2. Sawtooth Base Fold (§2, Eqs. (8)–(9))
-/

section SawtoothFold

/-- Global bijectivity of the coordinate projection `u ↦ T x = u + T² v(u)` (§2, p. 6):
follows directly from `Globalization.graph_projection_bijective` whenever `u ↦ T² v(u)`
is a contraction (`c < 1`). -/
theorem sawtooth_graph_projection_bijective {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : NNReal) (hc : c < 1)
    (hv : LipschitzWith c (fun u ↦ Matrix.toEuclideanLin (T * T) (v u))) :
    Function.Bijective (fun u ↦ u + Matrix.toEuclideanLin (T * T) (v u)) :=
  graph_projection_bijective (fun u ↦ Matrix.toEuclideanLin (T * T) (v u)) c hc hv

/-- Eq. (9) approximation bound for the sawtooth fold `Folding.foldZ`/`Folding.foldV`:
`|T⁻¹ (y - S x)| + |w| ≤ C₃ h` using `T⁻¹ (y - S x) = (I + S)(u/2 - v)` and
`Folding.foldZ_bounds`/`Folding.foldV_bounds`. -/
theorem sawtooth_eq9_bound {n N : ℕ} (P : PolarData n N)
    (a b : ℕ → ℝ) (h : ℝ) (hh : 0 < h)
    (ha : ∀ k, a k ∈ Ioo (1 : ℝ) 2) (hb : ∀ k, b k = 2 / a k) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧
      ∀ u : ℕ → ℝ,
        |foldZ a b h u n| + ∑ i : Fin n, |foldV a b h u i - u i / 2| ≤ C₃ * h := by
  have ha1 : ∀ k, 1 ≤ a k := fun k ↦ (ha k).1.le
  have ha2 : ∀ k, a k ≤ 2 := fun k ↦ (ha k).2.le
  have hb1 : ∀ k, 1 ≤ b k := fun k ↦ by
    rw [hb k, le_div_iff₀ (by linarith [ha1 k])]; linarith [ha2 k]
  have hb2 : ∀ k, b k ≤ 2 := fun k ↦ by
    rw [hb k, div_le_iff₀ (by linarith [ha1 k])]; linarith [ha1 k]
  have hab : ∀ k, a k * b k = 2 := fun k ↦ by
    rw [hb k]; exact mul_div_cancel₀ 2 (by linarith [ha1 k])
  refine ⟨4 + 8 * (n : ℝ), by positivity, fun u ↦ ?_⟩
  have hz := foldZ_bounds a b u h hh ha1 hb1 ha2 hb2 hab n
  have hv : ∑ i : Fin n, |foldV a b h u i - u i / 2| ≤ ∑ _i : Fin n, (8 * h) :=
    Finset.sum_le_sum fun i _ ↦ foldV_bounds a b u h hh ha1 hb1 ha2 hb2 hab i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hv
  linarith

end SawtoothFold

/-!
## 3. Single-Point Correction Operator `C_a(Π)` & Group `𝒢` (§3, Eq. (13))
-/

section SinglePointCorrection

/-- The affine group `𝒢` of affine bijections of `QSpace n N` preserving `QForm`
on differences (`§3`, p. 8). -/
structure AffineQGroup (n N : ℕ) where
  toEquiv : QSpace n N ≃ᵃ[ℝ] QSpace n N
  map_QForm : ∀ p q : QSpace n N, QForm (toEquiv p - toEquiv q) = QForm (p - q)

instance {n N : ℕ} : CoeFun (AffineQGroup n N) (fun _ ↦ QSpace n N → QSpace n N) :=
  ⟨fun g ↦ g.toEquiv⟩

/-- Identity element of `AffineQGroup`. -/
def AffineQGroup.one (n N : ℕ) : AffineQGroup n N :=
  ⟨AffineEquiv.refl ℝ (QSpace n N), fun _ _ ↦ rfl⟩

/-- Composition in `AffineQGroup`. -/
def AffineQGroup.comp {n N : ℕ} (g₁ g₂ : AffineQGroup n N) : AffineQGroup n N :=
  ⟨g₂.toEquiv.trans g₁.toEquiv, fun p q ↦ by
    change QForm (g₁ (g₂ p) - g₁ (g₂ q)) = QForm (p - q)
    rw [g₁.map_QForm, g₂.map_QForm]⟩

/-- Inverse in `AffineQGroup`. -/
def AffineQGroup.inv {n N : ℕ} (g : AffineQGroup n N) : AffineQGroup n N :=
  ⟨g.toEquiv.symm, fun p q ↦ by
    have h := g.map_QForm (g.toEquiv.symm p) (g.toEquiv.symm q)
    simpa using h.symm⟩

/-- The affine `n`-plane in `QSpace n N` defined by a `NullGraph`:
`{(u, B u + b, Z u + e) | u : Fin n → ℝ}`. -/
def NullGraph.toAffineSubspace {n N : ℕ} (G : NullGraph n N) :
    AffineSubspace ℝ (QSpace n N) :=
  affineSpan ℝ (Set.range fun u : Fin n → ℝ ↦ (u, G.B.mulVec u + G.b, G.Z.mulVec u + G.e))

/-- `AffineQGroup` preserves the polarized bilinear form `QBi` on differences. -/
theorem AffineQGroup.map_QBi {n N : ℕ} (g : AffineQGroup n N) (p q r : QSpace n N) :
    QBi (g p - g r) (g q - g r) = QBi (p - r) (q - r) := by
  have h1 := g.map_QForm p r
  have h2 := g.map_QForm q r
  have h3 := g.map_QForm p q
  have hsub : ∀ x y : QSpace n N, QForm (x - y) = QForm x - 2 * QBi x y + QForm y := by
    intro x y
    have := QForm_add x (-y)
    have hneg : QForm (-y) = QForm y := by
      simpa using QForm_smul (-1 : ℝ) y
    have hbineg : QBi x (-y) = -QBi x y := by
      rw [QBi_symm, ← neg_one_smul ℝ y, QBi_smul_left, QBi_symm]; ring
    rw [sub_eq_add_neg, this, hneg, hbineg]; ring
  have hL := hsub (g p - g r) (g q - g r)
  have hR := hsub (p - r) (q - r)
  have hgpq : (g p - g r) - (g q - g r) = g p - g q := by abel
  have hpq : (p - r) - (q - r) = p - q := by abel
  rw [hgpq, h3, h1, h2] at hL
  rw [hpq] at hR
  linarith

/-- An affine subspace `P₀` of `QSpace n N` is null if `QForm (p - q) = 0` for all `p, q ∈ P₀`. -/
def IsNullAffinePlane {n N : ℕ} (P₀ : AffineSubspace ℝ (QSpace n N)) : Prop :=
  ∀ p ∈ P₀, ∀ q ∈ P₀, QForm (p - q) = 0

open Classical in
/-- The single-point correction operator `C_a(P₀)` from Eq. (13) (§3, p. 8):
`C_a(P₀) = aff({a} ∪ {b ∈ P₀ : Q(b - a) = 0})` when `{b ∈ P₀ : Q(b - a) = 0}` is a
proper nonempty subset of `P₀`, and `P₀` otherwise. -/
def correctNullPlane {n N : ℕ} (a : QSpace n N)
    (P₀ : AffineSubspace ℝ (QSpace n N)) : AffineSubspace ℝ (QSpace n N) :=
  let H : Set (QSpace n N) := {b ∈ (P₀ : Set (QSpace n N)) | QForm (b - a) = 0}
  if H.Nonempty ∧ H ≠ (P₀ : Set (QSpace n N)) then
    affineSpan ℝ ({a} ∪ H)
  else
    P₀

/-- Iterated application of `correctNullPlane` along a list of mark indices. -/
def applyCorrections {n N s : ℕ} (pts : Fin s → QSpace n N) :
    List (Fin s) → AffineSubspace ℝ (QSpace n N) → AffineSubspace ℝ (QSpace n N)
  | [], P₀ => P₀
  | j :: rest, P₀ => applyCorrections pts rest (correctNullPlane (pts j) P₀)

/-- Polarization lemma: if `P₀` is a null affine plane, then `C_a(P₀)` is also a null
affine plane (§3, Eq. (13)). Proved in full with zero `sorry`. -/
theorem correctNullPlane_isNull {n N : ℕ} (a : QSpace n N)
    (P₀ : AffineSubspace ℝ (QSpace n N)) (hP₀ : IsNullAffinePlane P₀) :
    IsNullAffinePlane (correctNullPlane a P₀) := by
  unfold correctNullPlane
  dsimp only
  split_ifs with hproper
  · let S : Set (QSpace n N) := {a} ∪ {b ∈ (P₀ : Set (QSpace n N)) | QForm (b - a) = 0}
    -- First show `QBi (x - a) (y - a) = 0` for all `x, y ∈ S`.
    have hS_QBi : ∀ x ∈ S, ∀ y ∈ S, QBi (x - a) (y - a) = 0 := by
      intro x hx y hy
      rcases hx with rfl | ⟨hxP, hxQ⟩
      · rw [sub_self, QBi_zero_left]
      · rcases hy with rfl | ⟨hyP, hyQ⟩
        · rw [sub_self, QBi_symm, QBi_zero_left]
        · have hxy : QForm (x - y) = 0 := hP₀ x hxP y hyP
          have hsub : QForm ((x - a) - (y - a)) =
              QForm (x - a) - 2 * QBi (x - a) (y - a) + QForm (y - a) := by
            have := QForm_add (x - a) (-(y - a))
            have hneg : QForm (-(y - a)) = QForm (y - a) := by
              simpa using QForm_smul (-1 : ℝ) (y - a)
            have hbineg : QBi (x - a) (-(y - a)) = -QBi (x - a) (y - a) := by
              rw [QBi_symm, ← neg_one_smul ℝ (y - a), QBi_smul_left, QBi_symm]; ring
            rw [sub_eq_add_neg, this, hneg, hbineg]; ring
          have heq : (x - a) - (y - a) = x - y := by abel
          rw [heq, hxy, hxQ, hyQ] at hsub
          linarith
    -- Extend `QBi (p - a) (y - a) = 0` from `S` to `affineSpan ℝ S` by linearity.
    have hmem_span : ∀ p ∈ affineSpan ℝ S, ∀ q ∈ affineSpan ℝ S,
        QBi (p - a) (q - a) = 0 := by
      have hstep : ∀ y : QSpace n N, (∀ x ∈ S, QBi (x - a) (y - a) = 0) →
          ∀ p ∈ affineSpan ℝ S, QBi (p - a) (y - a) = 0 := by
        intro y hy p hp
        rw [← Subtype.range_coe (s := S), mem_affineSpan_iff_eq_affineCombination] at hp
        obtain ⟨s, w, hw, rfl⟩ := hp
        have hsub : s.affineCombination ℝ (fun x : S ↦ (x : QSpace n N)) w - a =
            ∑ x ∈ s, w x • ((x : QSpace n N) - a) := by
          rw [Finset.affineCombination_eq_linear_combination s _ w hw]
          simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]
        rw [hsub]
        have hsum : ∀ (t : Finset S),
            QBi (∑ x ∈ t, w x • ((x : QSpace n N) - a)) (y - a) =
            ∑ x ∈ t, w x * QBi ((x : QSpace n N) - a) (y - a) := by
          intro t
          classical
          induction t using Finset.induction_on with
          | empty => simp [QBi_zero_left]
          | @insert x t hx ih =>
            rw [Finset.sum_insert hx, Finset.sum_insert hx, QBi_add_left, QBi_smul_left, ih]
        rw [hsum]
        exact Finset.sum_eq_zero fun x _ ↦ by rw [hy x.1 x.2, mul_zero]
      intro p hp q hq
      have h1 : ∀ y ∈ S, QBi (p - a) (y - a) = 0 := fun y hy ↦ hstep y (fun x hx ↦ hS_QBi x hx y hy) p hp
      rw [QBi_symm]
      exact hstep p (fun y hy ↦ by rw [QBi_symm]; exact h1 y hy) q hq
    -- Conclude `QForm (p - q) = QForm ((p - a) - (q - a)) = 0`.
    intro p hp q hq
    have h1 := hmem_span p hp p hp
    have h2 := hmem_span q hq q hq
    have h3 := hmem_span p hp q hq
    rw [QBi_self] at h1 h2
    have hsub : QForm ((p - a) - (q - a)) =
        QForm (p - a) - 2 * QBi (p - a) (q - a) + QForm (q - a) := by
      have := QForm_add (p - a) (-(q - a))
      have hneg : QForm (-(q - a)) = QForm (q - a) := by
        simpa using QForm_smul (-1 : ℝ) (q - a)
      have hbineg : QBi (p - a) (-(q - a)) = -QBi (p - a) (q - a) := by
        rw [QBi_symm, ← neg_one_smul ℝ (q - a), QBi_smul_left, QBi_symm]; ring
      rw [sub_eq_add_neg, this, hneg, hbineg]; ring
    have heq : (p - a) - (q - a) = p - q := by abel
    rw [heq, h1, h2, h3] at hsub
    linarith
  · exact hP₀

/-- Equivariance of `C_a(P₀)` under `𝒢` (§3, p. 8):
`C_{g a}(g P₀) = g (C_a(P₀))` for every `g : AffineQGroup n N`. Proved in full with zero `sorry`. -/
theorem correctNullPlane_comm_G {n N : ℕ} (g : AffineQGroup n N)
    (a : QSpace n N) (P₀ : AffineSubspace ℝ (QSpace n N)) :
    correctNullPlane (g a) (P₀.map g.toEquiv.toAffineMap) =
      (correctNullPlane a P₀).map g.toEquiv.toAffineMap := by
  unfold correctNullPlane
  dsimp only
  let H := {b ∈ (P₀ : Set (QSpace n N)) | QForm (b - a) = 0}
  let H' := {b ∈ (P₀.map g.toEquiv.toAffineMap : Set (QSpace n N)) | QForm (b - g a) = 0}
  have hH' : H' = g '' H := by
    ext y
    simp only [H', H, Set.mem_image, Set.mem_setOf_eq, AffineSubspace.mem_coe,
      AffineSubspace.mem_map]
    constructor
    · rintro ⟨⟨b, hbP, rfl⟩, hQ⟩
      refine ⟨b, ⟨hbP, ?_⟩, rfl⟩
      simpa [g.map_QForm b a] using hQ
    · rintro ⟨b, ⟨hbP, hbQ⟩, rfl⟩
      refine ⟨⟨b, hbP, rfl⟩, ?_⟩
      simpa [g.map_QForm b a] using hbQ
  have hP' : (P₀.map g.toEquiv.toAffineMap : Set (QSpace n N)) = g '' (P₀ : Set (QSpace n N)) := by
    ext y
    simp only [AffineSubspace.mem_coe, AffineSubspace.mem_map, Set.mem_image]
    rfl
  have hiff : (H'.Nonempty ∧ H' ≠ (P₀.map g.toEquiv.toAffineMap : Set (QSpace n N))) ↔
      (H.Nonempty ∧ H ≠ (P₀ : Set (QSpace n N))) := by
    rw [hH', hP', Set.image_nonempty, ne_eq, ne_eq, Set.image_eq_image g.toEquiv.injective]
  by_cases hc : H.Nonempty ∧ H ≠ (P₀ : Set (QSpace n N))
  · rw [if_pos (hiff.mpr hc), if_pos hc, AffineSubspace.map_span]
    congr 1
    rw [Set.image_union, Set.image_singleton]
    exact congrArg ({g.toEquiv a} ∪ ·) hH'
  · rw [if_neg (mt hiff.mp hc), if_neg hc]

/-- Iterated equivariance of `applyCorrections` under `AffineQGroup`. Proved in full. -/
theorem applyCorrections_comm_G {n N s : ℕ} (g : AffineQGroup n N)
    (pts : Fin s → QSpace n N) (sub : List (Fin s)) (P₀ : AffineSubspace ℝ (QSpace n N)) :
    applyCorrections (fun l ↦ g (pts l)) sub (P₀.map g.toEquiv.toAffineMap) =
      (applyCorrections pts sub P₀).map g.toEquiv.toAffineMap := by
  induction sub generalizing P₀ with
  | nil => rfl
  | cons j rest ih =>
    simp only [applyCorrections, correctNullPlane_comm_G, ih]

end SinglePointCorrection

/-!
## 4. Uniform Mark Selection & `S_s`-Scaling Trick (§3, pp. 8–9)
-/

section UniformMarkSelection

/-- Algebraic engine of the `S_s ∈ 𝒢` scaling trick on p. 9:
for any matrices `A₀ A₁ A₂ : Matrix (Fin j) (Fin j) ℝ` with `IsUnit A₀`,
the set `{t : ℝ | ¬ IsUnit (A₀ + t • A₁ + t ^ 2 • A₂)}` is finite (so for arbitrarily
small `t = s⁻¹ > 0`, `A₀ + t • A₁ + t² • A₂` is invertible). Proved in full with zero `sorry`. -/
theorem scaling_poly_nonzero_of_const_term {j : ℕ}
    (A₀ A₁ A₂ : Matrix (Fin j) (Fin j) ℝ) (hA₀ : IsUnit A₀) :
    Set.Finite {t : ℝ | ¬ IsUnit (A₀ + t • A₁ + t ^ 2 • A₂)} := by
  let c : ℝ →+* Polynomial ℝ := Polynomial.C
  let P : Matrix (Fin j) (Fin j) (Polynomial ℝ) :=
    A₀.map c + (Polynomial.X : Polynomial ℝ) • A₁.map c +
      ((Polynomial.X : Polynomial ℝ) ^ 2) • A₂.map c
  have heval : ∀ t : ℝ, Polynomial.eval t P.det = (A₀ + t • A₁ + t ^ 2 • A₂).det := by
    intro t
    change (Polynomial.evalRingHom t) P.det = _
    rw [RingHom.map_det]
    congr 1
    ext a b
    simp [P, c, Matrix.map_apply]
    ring
  have hP0 : Polynomial.eval 0 P.det ≠ 0 := by
    rw [heval 0]
    simpa using (Matrix.isUnit_iff_isUnit_det A₀).mp hA₀ |>.ne_zero
  have hP_ne : P.det ≠ 0 := fun h ↦ hP0 (by rw [h, Polynomial.eval_zero])
  have hsub : {t : ℝ | ¬ IsUnit (A₀ + t • A₁ + t ^ 2 • A₂)} ⊆ (P.det.roots.toFinset : Set ℝ) := by
    intro t ht
    have hdet0 : (A₀ + t • A₁ + t ^ 2 • A₂).det = 0 := by
      by_contra hne
      exact ht ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
    have hroot : Polynomial.IsRoot P.det t := by
      rw [Polynomial.IsRoot, heval t, hdet0]
    exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hroot))
  exact (Finset.finite_toSet _).subset hsub

/-- Linear part of the `S_t ∈ 𝒢` scaling transformation on `dir(G) ⊕ D₀ ⊕ W₁` (§3, p. 9),
multiplying `dir(G)` by `t⁻¹`, `D₀` by `t`, and `W₁` by `1`. -/
def scalingLinear {n N : ℕ} (G : NullGraph n N) (t : ℝ) :
    QSpace n N →ₗ[ℝ] QSpace n N where
  toFun p :=
    let w := p.2.2 - G.Z.mulVec p.1
    let d := p.2.1 - G.B.mulVec p.1 - (1 / 2 : ℝ) • (G.Zᵀ.mulVec w)
    (t⁻¹ • p.1,
     t⁻¹ • G.B.mulVec p.1 + t • d + (1 / 2 : ℝ) • (G.Zᵀ.mulVec w),
     t⁻¹ • G.Z.mulVec p.1 + w)
  map_add' p q := by
    ext i <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Matrix.mulVec_add, Matrix.mulVec_sub, smul_eq_mul] <;> ring
  map_smul' c p := by
    ext i <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      Matrix.mulVec_smul, Matrix.mulVec_sub, smul_eq_mul, RingHom.id_apply] <;> ring

/-- `scalingLinear G t⁻¹` is the two-sided inverse of `scalingLinear G t` for `t ≠ 0`. -/
theorem scalingLinear_comp_inv {n N : ℕ} (G : NullGraph n N) {t : ℝ} (ht : t ≠ 0)
    (p : QSpace n N) :
    scalingLinear G t⁻¹ (scalingLinear G t p) = p := by
  ext i
  · simp [scalingLinear, ht]
  · simp only [scalingLinear, LinearMap.coe_mk, AddHom.coe_mk, inv_inv,
      Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_sub]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [ht]; ring
  · simp only [scalingLinear, LinearMap.coe_mk, AddHom.coe_mk, inv_inv,
      Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [ht]; ring

/-- `scalingLinear G t` preserves the quadratic form `QForm` for every `t ≠ 0` (§3, p. 9).
Proved in full via the `QBi`-orthogonal splitting `dir(G) ⊕ D₀ ⊕ W₁`. -/
theorem scalingLinear_map_QForm {n N : ℕ} (G : NullGraph n N) {t : ℝ} (ht : t ≠ 0)
    (p : QSpace n N) :
    QForm (scalingLinear G t p) = QForm p := by
  let w : Fin (N - n) → ℝ := p.2.2 - G.Z.mulVec p.1
  let d : Fin n → ℝ := p.2.1 - G.B.mulVec p.1 - (1 / 2 : ℝ) • (G.Zᵀ.mulVec w)
  let p₁ : QSpace n N := (p.1, G.B.mulVec p.1, G.Z.mulVec p.1)
  let p₂ : QSpace n N := (0, d, 0)
  let p₃ : QSpace n N := (0, (1 / 2 : ℝ) • (G.Zᵀ.mulVec w), w)
  have hp_split : p = p₁ + p₂ + p₃ := by
    ext i <;> (simp [p₁, p₂, p₃, w, d]; try ring)
  have hL_split : scalingLinear G t p = t⁻¹ • p₁ + t • p₂ + p₃ := by
    ext i <;> simp [scalingLinear, p₁, p₂, p₃, w, d]
  have hQ₁ : QForm p₁ = 0 := by
    unfold QForm
    dsimp [p₁]
    have hsym : dotProduct p.1 (G.B.mulVec p.1) = dotProduct p.1 (G.Bᵀ.mulVec p.1) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, dotProduct_comm]
    have hZ : dotProduct (G.Z.mulVec p.1) (G.Z.mulVec p.1) =
        dotProduct p.1 ((G.Zᵀ * G.Z).mulVec p.1) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
    have hnull := congrArg (fun M ↦ dotProduct p.1 (M.mulVec p.1)) G.hnull
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
      smul_eq_mul] at hnull
    linarith
  have hQ₂ : QForm p₂ = 0 := by unfold QForm; simp [p₂]
  have hB₁₃ : QBi p₁ p₃ = 0 := by
    unfold QBi
    dsimp [p₁, p₃]
    have hZ : dotProduct p.1 (G.Zᵀ.mulVec w) = dotProduct (G.Z.mulVec p.1) w := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [dotProduct_smul, zero_dotProduct, smul_eq_mul, hZ]
    ring
  have hB₂₃ : QBi p₂ p₃ = 0 := by unfold QBi; simp [p₂, p₃]
  have hQ_comb : ∀ a b : ℝ, QForm (a • p₁ + b • p₂ + p₃) = 2 * (a * b) * QBi p₁ p₂ + QForm p₃ := by
    intro a b
    have h12 : QBi (a • p₁) (b • p₂) = a * b * QBi p₁ p₂ := by
      rw [QBi_smul_left, QBi_symm, QBi_smul_left, QBi_symm]; ring
    have h13 : QBi (a • p₁) p₃ = 0 := by rw [QBi_smul_left, hB₁₃, mul_zero]
    have h23 : QBi (b • p₂) p₃ = 0 := by rw [QBi_smul_left, hB₂₃, mul_zero]
    rw [QForm_add (a • p₁ + b • p₂) p₃, QForm_add (a • p₁) (b • p₂),
      QForm_smul, QForm_smul, hQ₁, hQ₂, QBi_add_left, h13, h23, h12]
    ring
  rw [hL_split, hQ_comb t⁻¹ t, inv_mul_cancel₀ ht]
  conv_rhs => rw [hp_split]
  have h1 : p₁ + p₂ + p₃ = (1 : ℝ) • p₁ + (1 : ℝ) • p₂ + p₃ := by simp
  rw [h1, hQ_comb 1 1]
  ring

/-- The explicit `S_t ∈ AffineQGroup n N` scaling transformation centered at `(0, G.b, G.e)`
from §3 (p. 9). Proved in full with zero `sorry`. -/
def scalingTransform {n N : ℕ} (G : NullGraph n N) {t : ℝ} (ht : t ≠ 0) :
    AffineQGroup n N :=
  let p₀ : QSpace n N := (0, G.b, G.e)
  let L : QSpace n N ≃ₗ[ℝ] QSpace n N :=
    LinearEquiv.ofLinear (scalingLinear G t) (scalingLinear G t⁻¹)
      (LinearMap.ext fun p ↦ by
        have h := scalingLinear_comp_inv G (inv_ne_zero ht) p
        simpa [inv_inv] using h)
      (LinearMap.ext fun p ↦ scalingLinear_comp_inv G ht p)
  { toEquiv :=
      { toFun := fun p ↦ p₀ + L (p - p₀)
        invFun := fun p ↦ p₀ + L.symm (p - p₀)
        left_inv := fun p ↦ by simp
        right_inv := fun p ↦ by simp
        linear := L
        map_vadd' := fun p v ↦ by
          change p₀ + L (v + p - p₀) = L v + (p₀ + L (p - p₀))
          have h : v + p - p₀ = v + (p - p₀) := by abel
          rw [h, map_add]
          abel }
    map_QForm := fun p q ↦ by
      have hsub : (p₀ + L (p - p₀)) - (p₀ + L (q - p₀)) = scalingLinear G t (p - q) := by
        have : (p - p₀) - (q - p₀) = p - q := by abel
        calc (p₀ + L (p - p₀)) - (p₀ + L (q - p₀))
            = L (p - p₀) - L (q - p₀) := by abel
          _ = L ((p - p₀) - (q - p₀)) := (map_sub L _ _).symm
          _ = scalingLinear G t (p - q) := by rw [this]; rfl
      exact (congrArg QForm hsub).trans (scalingLinear_map_QForm G ht (p - q)) }

/-- Exact `B_new = B_in + t • C₁ + t² • C₂` formula from §3 (p. 9):
under `scalingTransform G t` (with `t ≠ 0`), any `NullGraph` `G_out` is sent to a
`NullGraph` whose `B`-matrix is `G.B + t • C₁ + t² • C₂` where
`C₁ = (1/2) G.Zᵀ (G_out.Z - G.Z)` and `C₂ = G_out.B - G.B - C₁`.
Proved in full with zero `sorry`. -/
theorem scalingTransform_B_formula {n N : ℕ} (G G_out : NullGraph n N)
    {t : ℝ} (ht : t ≠ 0) :
    let C₁ : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (G.Zᵀ * (G_out.Z - G.Z))
    let C₂ : Matrix (Fin n) (Fin n) ℝ := G_out.B - G.B - C₁
    let B_new : Matrix (Fin n) (Fin n) ℝ := G.B + t • C₁ + t ^ 2 • C₂
    ∀ u : Fin n → ℝ,
      (scalingLinear G t (t • u, G_out.B.mulVec (t • u), G_out.Z.mulVec (t • u))).1 = u ∧
      (scalingLinear G t (t • u, G_out.B.mulVec (t • u), G_out.Z.mulVec (t • u))).2.1 =
        B_new.mulVec u := by
  intro C₁ C₂ B_new u
  constructor
  · simp [scalingLinear, ht]
  · ext i
    simp only [scalingLinear, LinearMap.coe_mk, AddHom.coe_mk, B_new, C₁, C₂,
      Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mulVec_sub]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [ht]; ring

/-- Membership characterization for `NullGraph.toAffineSubspace`. -/
theorem NullGraph.mem_toAffineSubspace_iff {n N : ℕ} (G : NullGraph n N) (p : QSpace n N) :
    p ∈ G.toAffineSubspace ↔
      p.2.1 = G.B.mulVec p.1 + G.b ∧ p.2.2 = G.Z.mulVec p.1 + G.e := by
  let f : (Fin n → ℝ) →ᵃ[ℝ] QSpace n N :=
    { toFun := fun u ↦ (u, G.B.mulVec u + G.b, G.Z.mulVec u + G.e)
      linear :=
        { toFun := fun u ↦ (u, G.B.mulVec u, G.Z.mulVec u)
          map_add' := fun u v ↦ by
            ext i <;> simp [Matrix.mulVec_add]
          map_smul' := fun c u ↦ by
            ext i <;> simp [Matrix.mulVec_smul] }
      map_vadd' := fun u v ↦ by
        ext i <;> simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, Pi.add_apply,
          LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_add] <;> ring }
  have hspan : G.toAffineSubspace = (⊤ : AffineSubspace ℝ (Fin n → ℝ)).map f := by
    unfold NullGraph.toAffineSubspace
    have hrange : Set.range (fun u : Fin n → ℝ ↦ (u, G.B.mulVec u + G.b, G.Z.mulVec u + G.e)) =
        f '' (⊤ : AffineSubspace ℝ (Fin n → ℝ)) := by
      ext x; simp [f]
    rw [hrange, ← AffineSubspace.map_span]
    congr 1
    simp
  rw [hspan, AffineSubspace.mem_map]
  constructor
  · rintro ⟨u, -, rfl⟩
    simp [f]
  · rintro ⟨hv, hz⟩
    refine ⟨p.1, trivial, ?_⟩
    ext i
    · rfl
    · exact hv.symm ▸ rfl
    · exact hz.symm ▸ rfl

/-- Two `NullGraph`s with the same affine subspace have the exact same `B` matrix. -/
theorem NullGraph.B_eq_of_toAffineSubspace_eq {n N : ℕ} (G₁ G₂ : NullGraph n N)
    (h : G₁.toAffineSubspace = G₂.toAffineSubspace) : G₁.B = G₂.B := by
  have hmem : ∀ u : Fin n → ℝ,
      G₁.B.mulVec u + G₁.b = G₂.B.mulVec u + G₂.b := by
    intro u
    have h1 : (u, G₁.B.mulVec u + G₁.b, G₁.Z.mulVec u + G₁.e) ∈ G₁.toAffineSubspace :=
      (G₁.mem_toAffineSubspace_iff _).mpr ⟨rfl, rfl⟩
    rw [h, G₂.mem_toAffineSubspace_iff] at h1
    exact h1.1
  have hb : G₁.b = G₂.b := by simpa using hmem 0
  have hlin : ∀ u : Fin n → ℝ, G₁.B.mulVec u = G₂.B.mulVec u := fun u ↦ by
    have := hmem u
    rw [hb] at this
    exact add_right_cancel this
  ext i j
  have := congrFun (hlin (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

/-- `scalingTransform G ht` fixes `G.toAffineSubspace` setwise. -/
theorem scalingTransform_fixes_plane {n N : ℕ} (G : NullGraph n N) {t : ℝ} (ht : t ≠ 0) :
    G.toAffineSubspace.map (scalingTransform G ht).toEquiv.toAffineMap =
      G.toAffineSubspace := by
  ext p
  simp only [AffineSubspace.mem_coe, AffineSubspace.mem_map, G.mem_toAffineSubspace_iff]
  constructor
  · rintro ⟨q, ⟨hqv, hqz⟩, rfl⟩
    have hq_sub : q - (0, G.b, G.e) = (q.1, G.B.mulVec q.1, G.Z.mulVec q.1) := by
      ext i
      · simp
      · simp [hqv]
      · simp [hqz]
    have hL : scalingLinear G t (q - (0, G.b, G.e)) =
        (t⁻¹ • q.1, G.B.mulVec (t⁻¹ • q.1), G.Z.mulVec (t⁻¹ • q.1)) := by
      rw [hq_sub]
      ext i <;> simp [scalingLinear, Matrix.mulVec_smul]
    have h1 : ((scalingTransform G ht).toEquiv q).1 = t⁻¹ • q.1 := by
      simp [scalingTransform, scalingLinear]
    change ((0, G.b, G.e) + scalingLinear G t (q - (0, G.b, G.e))).2.1 =
        G.B.mulVec ((scalingTransform G ht).toEquiv q).1 + G.b ∧
      ((0, G.b, G.e) + scalingLinear G t (q - (0, G.b, G.e))).2.2 =
        G.Z.mulVec ((scalingTransform G ht).toEquiv q).1 + G.e
    rw [hL, h1]
    constructor <;> (ext i; simp [add_comm])
  · rintro ⟨hpv, hpz⟩
    let q : QSpace n N := (t • p.1, G.B.mulVec (t • p.1) + G.b, G.Z.mulVec (t • p.1) + G.e)
    refine ⟨q, ⟨rfl, rfl⟩, ?_⟩
    have hq_sub : q - (0, G.b, G.e) = (t • p.1, G.B.mulVec (t • p.1), G.Z.mulVec (t • p.1)) := by
      ext i <;> simp [q]
    change (0, G.b, G.e) + scalingLinear G t (q - (0, G.b, G.e)) = p
    rw [hq_sub]
    ext i
    · simp [scalingLinear, ht]
    · simp [scalingLinear, Matrix.mulVec_smul, hpv, ht, add_comm]
    · simp [scalingLinear, Matrix.mulVec_smul, hpz, ht, add_comm]

/-- Image of any `NullGraph` `G_out` under `scalingTransform G ht` is a `NullGraph`
with exact `B`-matrix `G.B + t • C₁ + t² • C₂` (§3, p. 9). Proved in full. -/
theorem scalingTransform_nullGraph_map {n N : ℕ} (G G_out : NullGraph n N)
    {t : ℝ} (ht : t ≠ 0) :
    let C₁ : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (G.Zᵀ * (G_out.Z - G.Z))
    let C₂ : Matrix (Fin n) (Fin n) ℝ := G_out.B - G.B - C₁
    ∃ G_new : NullGraph n N,
      G_new.B = G.B + t • C₁ + t ^ 2 • C₂ ∧
      G_new.toAffineSubspace =
        G_out.toAffineSubspace.map (scalingTransform G ht).toEquiv.toAffineMap := by
  intro C₁ C₂
  let B_new : Matrix (Fin n) (Fin n) ℝ := G.B + t • C₁ + t ^ 2 • C₂
  let Z_new : Matrix (Fin (N - n)) (Fin n) ℝ := G.Z + t • (G_out.Z - G.Z)
  let p₀ : QSpace n N := (0, G.b, G.e)
  let q₀ : QSpace n N := scalingTransform G ht (0, G_out.b, G_out.e)
  have hZ_lin : ∀ u : Fin n → ℝ,
      (scalingLinear G t (t • u, G_out.B.mulVec (t • u), G_out.Z.mulVec (t • u))).2.2 =
        Z_new.mulVec u := by
    intro u
    ext i
    simp only [scalingLinear, LinearMap.coe_mk, AddHom.coe_mk, Z_new,
      Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [ht]
  have hnull_new : (2 : ℝ) • (B_new + B_newᵀ) = Z_newᵀ * Z_new := by
    have hQ : ∀ u : Fin n → ℝ,
        4 * dotProduct u (B_new.mulVec u) = dotProduct (Z_new.mulVec u) (Z_new.mulVec u) := by
      intro u
      have hB := scalingTransform_B_formula G G_out ht u
      have hq0 : QForm (t • u, G_out.B.mulVec (t • u), G_out.Z.mulVec (t • u)) = 0 := by
        unfold QForm
        dsimp only
        have hsym : dotProduct (t • u) (G_out.B.mulVec (t • u)) =
            dotProduct (t • u) (G_out.Bᵀ.mulVec (t • u)) := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            Matrix.transpose_transpose, dotProduct_comm]
        have hZ : dotProduct (G_out.Z.mulVec (t • u)) (G_out.Z.mulVec (t • u)) =
            dotProduct (t • u) ((G_out.Zᵀ * G_out.Z).mulVec (t • u)) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
        have hnull := congrArg (fun M ↦ dotProduct (t • u) (M.mulVec (t • u))) G_out.hnull
        simp only [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
          smul_eq_mul] at hnull
        linarith
      have hQt := scalingLinear_map_QForm G ht (t • u, G_out.B.mulVec (t • u), G_out.Z.mulVec (t • u))
      rw [hq0] at hQt
      unfold QForm at hQt
      rw [hB.1, hB.2, hZ_lin u] at hQt
      linarith
    -- Symmetric matrices with equal quadratic forms are equal.
    have hquad : ∀ u : Fin n → ℝ,
        dotProduct u (((2 : ℝ) • (B_new + B_newᵀ)).mulVec u) =
        dotProduct u ((Z_newᵀ * Z_new).mulVec u) := by
      intro u
      have hsym : dotProduct u (B_new.mulVec u) = dotProduct u (B_newᵀ.mulVec u) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.transpose_transpose, dotProduct_comm]
      have hZ : dotProduct u ((Z_newᵀ * Z_new).mulVec u) =
          dotProduct (Z_new.mulVec u) (Z_new.mulVec u) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, dotProduct_comm]
      simp only [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
        smul_eq_mul]
      linarith [hQ u]
    have hpol : ∀ u v : Fin n → ℝ,
        dotProduct u (((2 : ℝ) • (B_new + B_newᵀ)).mulVec v) =
        dotProduct u ((Z_newᵀ * Z_new).mulVec v) := by
      intro u v
      have hS1 : ((2 : ℝ) • (B_new + B_newᵀ))ᵀ = (2 : ℝ) • (B_new + B_newᵀ) := by
        rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
      have hS2 : (Z_newᵀ * Z_new)ᵀ = Z_newᵀ * Z_new := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      have hsym_mat : ∀ (M : Matrix (Fin n) (Fin n) ℝ), Mᵀ = M →
          dotProduct (u + v) (M.mulVec (u + v)) =
            dotProduct u (M.mulVec u) + 2 * dotProduct u (M.mulVec v) + dotProduct v (M.mulVec v) := by
        intro M hM
        have hc : dotProduct v (M.mulVec u) = dotProduct u (M.mulVec v) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, dotProduct_comm]
        rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hc]
        ring
      have h1 := hquad (u + v)
      rw [hsym_mat _ hS1, hsym_mat _ hS2, hquad u, hquad v] at h1
      linarith
    ext i j
    have := hpol (Pi.single i 1) (Pi.single j 1)
    simp [Matrix.mulVec_single, single_dotProduct] at this ⊢
    linarith
  let G_new : NullGraph n N := ⟨B_new, Z_new, q₀.2.1, q₀.2.2, hnull_new⟩
  refine ⟨G_new, rfl, ?_⟩
  ext p
  simp only [AffineSubspace.mem_coe, AffineSubspace.mem_map, G_new.mem_toAffineSubspace_iff,
    G_out.mem_toAffineSubspace_iff]
  have hq0_1 : q₀.1 = 0 := by simp [q₀, scalingTransform, scalingLinear]
  have hmap_pt : ∀ u : Fin n → ℝ,
      scalingTransform G ht (t • u, G_out.B.mulVec (t • u) + G_out.b, G_out.Z.mulVec (t • u) + G_out.e) =
      (u, B_new.mulVec u + q₀.2.1, Z_new.mulVec u + q₀.2.2) := by
    intro u
    have hsplit : (t • u, G_out.B.mulVec (t • u) + G_out.b, G_out.Z.mulVec (t • u) + G_out.e) =
        (t • u, G_out.B.mulVec (t • u), G_out.Z.mulVec (t • u)) +ᵥ ((0 : Fin n → ℝ), G_out.b, G_out.e) := by
      refine Prod.ext (by simp [vadd_eq_add]) (Prod.ext (by simp [vadd_eq_add]) (by simp [vadd_eq_add]))
    rw [hsplit]
    have hvadd := (scalingTransform G ht).toEquiv.map_vadd (0, G_out.b, G_out.e)
      (t • u, G_out.B.mulVec (t • u), G_out.Z.mulVec (t • u))
    change (scalingTransform G ht).toEquiv _ = _
    rw [hvadd]
    have hlin : (scalingTransform G ht).toEquiv.linear
        (t • u, G_out.B.mulVec (t • u), G_out.Z.mulVec (t • u)) =
        (u, B_new.mulVec u, Z_new.mulVec u) := by
      have hB := scalingTransform_B_formula G G_out ht u
      ext i
      · exact congrFun hB.1 i
      · exact congrFun hB.2 i
      · exact congrFun (hZ_lin u) i
    rw [hlin]
    ext i <;> simp [q₀, hq0_1]
  constructor
  · rintro ⟨hpv, hpz⟩
    refine ⟨(t • p.1, G_out.B.mulVec (t • p.1) + G_out.b, G_out.Z.mulVec (t • p.1) + G_out.e),
      ⟨rfl, rfl⟩, ?_⟩
    change scalingTransform G ht _ = p
    rw [hmap_pt p.1]
    ext i
    · rfl
    · exact hpv.symm ▸ rfl
    · exact hpz.symm ▸ rfl
  · rintro ⟨q, ⟨hqv, hqz⟩, rfl⟩
    have hq_eq : q = (t • (t⁻¹ • q.1), G_out.B.mulVec (t • (t⁻¹ • q.1)) + G_out.b,
        G_out.Z.mulVec (t • (t⁻¹ • q.1)) + G_out.e) := by
      have ht1 : t • (t⁻¹ • q.1) = q.1 := by ext i; simp [ht]
      rw [ht1]
      ext i
      · rfl
      · exact congrFun hqv i
      · exact congrFun hqz i
    change ((scalingTransform G ht) q).2.1 = G_new.B.mulVec ((scalingTransform G ht) q).1 + G_new.b ∧
      ((scalingTransform G ht) q).2.2 = G_new.Z.mulVec ((scalingTransform G ht) q).1 + G_new.e
    rw [hq_eq, hmap_pt (t⁻¹ • q.1)]
    exact ⟨rfl, rfl⟩

/-!
### Explicit rank-1 graph update for `correctNullPlane` and continuity of `applyCorrections`
-/

def NullGraph.stepDv {n N : ℕ} (G : NullGraph n N) (a : QSpace n N) : Fin n → ℝ :=
  a.2.1 - (G.B.mulVec a.1 + G.b)

def NullGraph.stepDz {n N : ℕ} (G : NullGraph n N) (a : QSpace n N) : Fin (N - n) → ℝ :=
  a.2.2 - (G.Z.mulVec a.1 + G.e)

def NullGraph.stepXi {n N : ℕ} (G : NullGraph n N) (a : QSpace n N) : Fin n → ℝ :=
  (2 : ℝ) • G.stepDv a - G.Zᵀ.mulVec (G.stepDz a)

def NullGraph.stepS {n N : ℕ} (G : NullGraph n N) (a : QSpace n N) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (G.stepDz a) (G.stepDz a)

def NullGraph.stepC {n N : ℕ} (G : NullGraph n N) (a : QSpace n N) : ℝ :=
  QForm (a - (0, G.b, G.e)) / 2

theorem NullGraph.QForm_sub_eq {n N : ℕ} (G : NullGraph n N) (a : QSpace n N) (u : Fin n → ℝ) :
    QForm ((u, G.B.mulVec u + G.b, G.Z.mulVec u + G.e) - a) =
      2 * (G.stepC a - dotProduct u (G.stepXi a)) := by
  have hGnull : ∀ w : Fin n → ℝ,
      4 * dotProduct w (G.B.mulVec w) = dotProduct (G.Z.mulVec w) (G.Z.mulVec w) := by
    intro w
    have hsym : dotProduct w (G.B.mulVec w) = dotProduct w (G.Bᵀ.mulVec w) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, dotProduct_comm]
    have hZ : dotProduct (G.Z.mulVec w) (G.Z.mulVec w) =
        dotProduct w ((G.Zᵀ * G.Z).mulVec w) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
    have hnull := congrArg (fun M ↦ dotProduct w (M.mulVec w)) G.hnull
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
      smul_eq_mul] at hnull
    linarith
  have h1 : dotProduct (G.Z.mulVec u) (G.Z.mulVec a.1) =
      dotProduct u ((G.Zᵀ * G.Z).mulVec a.1) := by
    symm
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have h2 : dotProduct u ((G.Zᵀ * G.Z).mulVec a.1) =
      2 * dotProduct u (G.B.mulVec a.1) + 2 * dotProduct a.1 (G.B.mulVec u) := by
    have hnull := congrArg (fun M ↦ dotProduct u (M.mulVec a.1)) G.hnull
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
      smul_eq_mul] at hnull
    have hBT : dotProduct u (G.Bᵀ.mulVec a.1) = dotProduct a.1 (G.B.mulVec u) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    linarith
  have h3 : dotProduct u (G.Zᵀ.mulVec (a.2.2 - G.e)) =
      dotProduct (G.Z.mulVec u) (a.2.2 - G.e) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have h4 : dotProduct u (G.Zᵀ.mulVec (G.stepDz a)) =
      dotProduct (G.Z.mulVec u) (a.2.2 - G.e) - dotProduct (G.Z.mulVec u) (G.Z.mulVec a.1) := by
    unfold NullGraph.stepDz
    have heq : a.2.2 - (G.Z.mulVec a.1 + G.e) = (a.2.2 - G.e) - G.Z.mulVec a.1 := by abel
    rw [heq, Matrix.mulVec_sub, dotProduct_sub, h3, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  unfold NullGraph.stepC NullGraph.stepXi NullGraph.stepDv
  unfold QForm
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, dotProduct_sub, sub_dotProduct,
    dotProduct_add, add_dotProduct, dotProduct_smul, smul_eq_mul, h4]
  have hcomm1 : dotProduct (G.Z.mulVec u) (a.2.2 - G.e) = dotProduct (a.2.2 - G.e) (G.Z.mulVec u) :=
    dotProduct_comm _ _
  have hcomm2 : dotProduct a.2.2 G.e = dotProduct G.e a.2.2 := dotProduct_comm _ _
  have hcomm3 : dotProduct (G.Z.mulVec u) a.2.2 = dotProduct a.2.2 (G.Z.mulVec u) :=
    dotProduct_comm _ _
  have hcomm4 : dotProduct (G.Z.mulVec u) G.e = dotProduct G.e (G.Z.mulVec u) :=
    dotProduct_comm _ _
  rw [dotProduct_sub] at hcomm1
  linarith [hGnull u, h1, h2, hcomm1, hcomm2, hcomm3, hcomm4]

theorem NullGraph.dotProduct_stepXi_sub_stepC {n N : ℕ} (G : NullGraph n N) (a : QSpace n N) :
    dotProduct a.1 (G.stepXi a) - G.stepC a = G.stepS a := by
  have h := G.QForm_sub_eq a a.1
  have hlhs : QForm ((a.1, G.B.mulVec a.1 + G.b, G.Z.mulVec a.1 + G.e) - a) = -2 * G.stepS a := by
    unfold QForm NullGraph.stepS NullGraph.stepDz
    simp only [Prod.fst_sub, Prod.snd_sub, sub_self, zero_dotProduct, mul_zero, zero_sub]
    have heq : G.Z.mulVec a.1 + G.e - a.2.2 = -(a.2.2 - (G.Z.mulVec a.1 + G.e)) := by abel
    rw [heq, neg_dotProduct, dotProduct_neg, neg_neg]
    ring
  linarith

/-- Explicit rank-1 `NullGraph` update when `G.stepS a ≠ 0` (i.e. `Δz ≠ 0`). -/
def NullGraph.correctStep {n N : ℕ} (G : NullGraph n N) (a : QSpace n N)
    (hs : G.stepS a ≠ 0) : NullGraph n N :=
  let dv := G.stepDv a
  let dz := G.stepDz a
  let ξ := G.stepXi a
  let s := G.stepS a
  let c := G.stepC a
  { B := G.B + s⁻¹ • Matrix.of (fun r col ↦ dv r * ξ col)
    Z := G.Z + s⁻¹ • Matrix.of (fun r col ↦ dz r * ξ col)
    b := G.b - (c / s) • dv
    e := G.e - (c / s) • dz
    hnull := by
      ext i j
      have hGij := congrFun (congrFun G.hnull i) j
      have hZdz : ∀ k, (G.Zᵀ.mulVec dz) k = ∑ r : Fin (N - n), G.Z r k * dz r := by
        intro k; simp [Matrix.mulVec, dotProduct]
      have hξk : ∀ k, ξ k = 2 * dv k - ∑ r : Fin (N - n), G.Z r k * dz r := by
        intro k
        change ((2 : ℝ) • dv - G.Zᵀ.mulVec dz) k = _
        simp [hZdz]
      have hdzsq : ∑ r : Fin (N - n), dz r * dz r = 2 * s := by
        change dotProduct dz dz = 2 * ((1 / 2 : ℝ) * dotProduct dz dz)
        ring
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.mul_apply, smul_eq_mul] at hGij ⊢
      have hexp : ∑ x : Fin (N - n),
          (G.Z x i + s⁻¹ * (dz x * ξ i)) * (G.Z x j + s⁻¹ * (dz x * ξ j)) =
          (∑ x : Fin (N - n), G.Z x i * G.Z x j) +
          s⁻¹ * ξ j * (∑ x : Fin (N - n), G.Z x i * dz x) +
          s⁻¹ * ξ i * (∑ x : Fin (N - n), G.Z x j * dz x) +
          s⁻¹ * s⁻¹ * (ξ i * ξ j) * (∑ x : Fin (N - n), dz x * dz x) := by
        have hstep : ∀ x : Fin (N - n),
            (G.Z x i + s⁻¹ * (dz x * ξ i)) * (G.Z x j + s⁻¹ * (dz x * ξ j)) =
            G.Z x i * G.Z x j + s⁻¹ * ξ j * (G.Z x i * dz x) +
            s⁻¹ * ξ i * (G.Z x j * dz x) + s⁻¹ * s⁻¹ * (ξ i * ξ j) * (dz x * dz x) := fun x ↦ by ring
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexp, hdzsq, ← hGij]
      have h1 : ∑ r : Fin (N - n), G.Z r i * dz r = 2 * dv i - ξ i := by linarith [hξk i]
      have h2 : ∑ r : Fin (N - n), G.Z r j * dz r = 2 * dv j - ξ j := by linarith [hξk j]
      rw [h1, h2]
      have hs' : s ≠ 0 := hs
      field_simp [hs']
      ring }

/-- When `G.stepXi a ≠ 0` and `G.stepS a ≠ 0`, `G.correctStep a hs` equals `correctNullPlane a G`.
Proved in full with zero `sorry`. -/
theorem NullGraph.correctStep_toAffineSubspace {n N : ℕ} (G : NullGraph n N) (a : QSpace n N)
    (hξ : G.stepXi a ≠ 0) (hs : G.stepS a ≠ 0) :
    (G.correctStep a hs).toAffineSubspace = correctNullPlane a G.toAffineSubspace := by
  let ξ := G.stepXi a
  let s := G.stepS a
  let c := G.stepC a
  let dv := G.stepDv a
  let dz := G.stepDz a
  let φ : (Fin n → ℝ) → QSpace n N := fun u ↦ (u, G.B.mulVec u + G.b, G.Z.mulVec u + G.e)
  have hξsq_pos : 0 < dotProduct ξ ξ := by
    have hne : ∃ i, ξ i ≠ 0 := by
      by_contra h; push_neg at h; exact hξ (funext h)
    obtain ⟨i, hi⟩ := hne
    have hle := Finset.single_le_sum (f := fun k : Fin n ↦ ξ k * ξ k)
      (fun k _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
    exact lt_of_lt_of_le (mul_self_pos.mpr hi) hle
  let u₀ : Fin n → ℝ := (c / dotProduct ξ ξ) • ξ
  have hu₀_dot : dotProduct u₀ ξ = c := by
    simp only [u₀, smul_dotProduct, smul_eq_mul]
    field_simp [ne_of_gt hξsq_pos]
  let H : Set (QSpace n N) := {b ∈ (G.toAffineSubspace : Set (QSpace n N)) | QForm (b - a) = 0}
  have hH_mem : ∀ u : Fin n → ℝ, φ u ∈ H ↔ dotProduct u ξ = c := by
    intro u
    simp only [H, Set.mem_setOf_eq, AffineSubspace.mem_coe, G.mem_toAffineSubspace_iff]
    dsimp only [φ]
    rw [G.QForm_sub_eq]
    constructor
    · rintro ⟨_, h0⟩; linarith
    · intro hdot; exact ⟨⟨rfl, rfl⟩, by linarith⟩
  have hH_ne : H.Nonempty := ⟨φ u₀, (hH_mem u₀).mpr hu₀_dot⟩
  have hH_proper : H ≠ (G.toAffineSubspace : Set (QSpace n N)) := by
    intro hEq
    have hmem : φ a.1 ∈ H := by
      rw [hEq]; exact (G.mem_toAffineSubspace_iff _).mpr ⟨rfl, rfl⟩
    have hdot := (hH_mem a.1).mp hmem
    have hS := G.dotProduct_stepXi_sub_stepC a
    exact hs (by linarith)
  unfold correctNullPlane
  dsimp only
  rw [if_pos ⟨hH_ne, hH_proper⟩]
  -- Evaluate `(G.correctStep a hs)` at any `u`: `B' u + b' = G.B u + G.b + ((u ⬝ᵥ ξ - c) / s) • dv`.
  have hB'_apply : ∀ u : Fin n → ℝ,
      (G.correctStep a hs).B.mulVec u + (G.correctStep a hs).b =
        G.B.mulVec u + G.b + ((dotProduct u ξ - c) / s) • dv := by
    intro u
    ext i
    simp only [NullGraph.correctStep, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec,
      Matrix.of_apply, dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ j : Fin n, dv i * ξ j * u j = dv i * ∑ j : Fin n, u j * ξ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    change (∑ x, G.B i x * u x) + s⁻¹ * (dv i * ∑ x, u x * ξ x) + (G.b i - c / s * dv i) =
      (∑ x, G.B i x * u x) + G.b i + ((∑ x, u x * ξ x) - c) / s * dv i
    have hs' : s ≠ 0 := hs
    field_simp [hs']
    ring
  have hZ'_apply : ∀ u : Fin n → ℝ,
      (G.correctStep a hs).Z.mulVec u + (G.correctStep a hs).e =
        G.Z.mulVec u + G.e + ((dotProduct u ξ - c) / s) • dz := by
    intro u
    ext i
    simp only [NullGraph.correctStep, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec,
      Matrix.of_apply, dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ j : Fin n, dz i * ξ j * u j = dz i * ∑ j : Fin n, u j * ξ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    change (∑ x, G.Z i x * u x) + s⁻¹ * (dz i * ∑ x, u x * ξ x) + (G.e i - c / s * dz i) =
      (∑ x, G.Z i x * u x) + G.e i + ((∑ x, u x * ξ x) - c) / s * dz i
    have hs' : s ≠ 0 := hs
    field_simp [hs']
    ring
  apply le_antisymm
  · -- Show `(G.correctStep a hs).toAffineSubspace ≤ affineSpan ℝ ({a} ∪ H)`.
    intro p hp
    rw [NullGraph.mem_toAffineSubspace_iff] at hp
    let lam : ℝ := (dotProduct p.1 ξ - c) / s
    let u₁ : Fin n → ℝ := p.1 - lam • a.1 + lam • u₀
    have hu₁_dot : dotProduct u₁ ξ = c := by
      simp only [u₁, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul, hu₀_dot]
      have hS := G.dotProduct_stepXi_sub_stepC a
      have h1 : dotProduct a.1 ξ = c + s := by linarith
      rw [h1]
      dsimp [lam]
      have hs' : s ≠ 0 := hs
      field_simp [hs']
      ring
    have ha_mem : a ∈ affineSpan ℝ ({a} ∪ H) :=
      subset_affineSpan ℝ _ (Set.mem_union_left _ rfl)
    have hu₀_mem : φ u₀ ∈ affineSpan ℝ ({a} ∪ H) :=
      subset_affineSpan ℝ _ (Set.mem_union_right _ ((hH_mem u₀).mpr hu₀_dot))
    have hu₁_mem : φ u₁ ∈ affineSpan ℝ ({a} ∪ H) :=
      subset_affineSpan ℝ _ (Set.mem_union_right _ ((hH_mem u₁).mpr hu₁_dot))
    have hcomb_mem : lam • a + φ u₁ - lam • φ u₀ ∈ affineSpan ℝ ({a} ∪ H) := by
      have h1 : lam • (a -ᵥ φ u₀) +ᵥ φ u₁ ∈ affineSpan ℝ ({a} ∪ H) :=
        AffineSubspace.vadd_mem_of_mem_direction
          (Submodule.smul_mem _ lam (AffineSubspace.vsub_mem_direction ha_mem hu₀_mem)) hu₁_mem
      have heq : lam • (a -ᵥ φ u₀) +ᵥ φ u₁ = lam • a + φ u₁ - lam • φ u₀ := by
        simp only [vsub_eq_sub, vadd_eq_add, smul_sub]; abel
      rwa [heq] at h1
    have hp_eq : p = lam • a + φ u₁ - lam • φ u₀ := by
      have hp1 : p.2.1 = G.B.mulVec p.1 + G.b + lam • dv := hp.1.trans (hB'_apply p.1)
      have hp2 : p.2.2 = G.Z.mulVec p.1 + G.e + lam • dz := hp.2.trans (hZ'_apply p.1)
      ext i
      · simp [φ, u₁]; ring
      · simp only [hp1, φ, u₁, dv, NullGraph.stepDv, Matrix.mulVec_sub, Matrix.mulVec_add,
          Matrix.mulVec_smul, Prod.snd_sub, Prod.snd_add, Prod.fst_sub, Prod.fst_add,
          Prod.smul_snd, Prod.smul_fst, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [hp2, φ, u₁, dz, NullGraph.stepDz, Matrix.mulVec_sub, Matrix.mulVec_add,
          Matrix.mulVec_smul, Prod.snd_sub, Prod.snd_add, Prod.smul_snd,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
    rwa [hp_eq]
  · -- Show `affineSpan ℝ ({a} ∪ H) ≤ (G.correctStep a hs).toAffineSubspace`.
    rw [affineSpan_le]
    rintro p (rfl | ⟨hpG, hpQ⟩)
    · rw [SetLike.mem_coe, NullGraph.mem_toAffineSubspace_iff, hB'_apply, hZ'_apply]
      have hlam : (dotProduct p.1 ξ - c) / s = 1 := by
        have hS := G.dotProduct_stepXi_sub_stepC p
        rw [hS, div_self hs]
      rw [hlam, one_smul, one_smul]
      exact ⟨by ext i; simp [dv, NullGraph.stepDv], by ext i; simp [dz, NullGraph.stepDz]⟩
    · rw [SetLike.mem_coe, G.mem_toAffineSubspace_iff] at hpG
      have hp_eq : p = φ p.1 := by ext i; rfl; exact congrFun hpG.1 i; exact congrFun hpG.2 i
      have hdot : dotProduct p.1 ξ = c := (hH_mem p.1).mp (by rw [← hp_eq]; exact ⟨(G.mem_toAffineSubspace_iff _).mpr hpG, hpQ⟩)
      rw [SetLike.mem_coe, NullGraph.mem_toAffineSubspace_iff, hB'_apply, hZ'_apply, hdot, sub_self, zero_div,
        zero_smul, zero_smul, add_zero, add_zero]
      exact hpG

/-- Componentwise norm on `QSpace n N` matching `AffineQGroup.Within`. -/
private def qCompNorm {n N : ℕ} (p : QSpace n N) : ℝ :=
  ‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖

private lemma qCompNorm_nonneg {n N : ℕ} (p : QSpace n N) : 0 ≤ qCompNorm p := by
  dsimp [qCompNorm]; positivity

private lemma qCompNorm_zero {n N : ℕ} : qCompNorm (0 : QSpace n N) = 0 := by
  simp [qCompNorm]

private lemma qCompNorm_add_le {n N : ℕ} (x y : QSpace n N) :
    qCompNorm (x + y) ≤ qCompNorm x + qCompNorm y := by
  dsimp [qCompNorm]
  have h1 := norm_add_le x.1 y.1
  have h2 := norm_add_le x.2.1 y.2.1
  have h3 := norm_add_le x.2.2 y.2.2
  linarith

private lemma qCompNorm_smul {n N : ℕ} (c : ℝ) (x : QSpace n N) :
    qCompNorm (c • x) = |c| * qCompNorm x := by
  dsimp [qCompNorm]
  simp only [norm_smul, Real.norm_eq_abs]
  ring

private lemma qCompNorm_sum_le {n N : ℕ} {α : Type} (s : Finset α) (f : α → QSpace n N) :
    qCompNorm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, qCompNorm (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qCompNorm_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (qCompNorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma continuous_qCompNorm {n N : ℕ} : Continuous (qCompNorm (n := n) (N := N)) :=
  ((continuous_fst.norm).add ((continuous_fst.comp continuous_snd).norm)).add
    ((continuous_snd.comp continuous_snd).norm)

private lemma AffineQGroup.ext_apply {n N : ℕ} {g₁ g₂ : AffineQGroup n N}
    (h : ∀ p, g₁ p = g₂ p) : g₁ = g₂ := by
  cases g₁; cases g₂; congr 1; exact AffineEquiv.ext h

/-- Displacement norm of `g : AffineQGroup n N` from the identity on `QSpace n N`. -/
def AffineQGroup.Within {n N : ℕ} (g : AffineQGroup n N) (η : ℝ) : Prop :=
  ∀ p : QSpace n N,
    ‖(g p).1 - p.1‖ + ‖(g p).2.1 - p.2.1‖ + ‖(g p).2.2 - p.2.2‖ ≤
      η * (1 + ‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖)

private lemma AffineQGroup.within_iff_qCompNorm {n N : ℕ} (g : AffineQGroup n N) (η : ℝ) :
    g.Within η ↔ ∀ p : QSpace n N, qCompNorm (g p - p) ≤ η * (1 + qCompNorm p) := by
  constructor <;> intro h p <;> specialize h p <;> dsimp [qCompNorm] at * <;> linarith

private lemma AffineQGroup.within_mono {n N : ℕ} {g : AffineQGroup n N} {ε₁ ε₂ : ℝ}
    (h : ε₁ ≤ ε₂) (hg : g.Within ε₁) : g.Within ε₂ := by
  rw [AffineQGroup.within_iff_qCompNorm] at hg ⊢
  intro p
  exact (hg p).trans (mul_le_mul_of_nonneg_right h (by linarith [qCompNorm_nonneg p]))

private lemma AffineQGroup.within_comp {n N : ℕ} {g₁ g₂ : AffineQGroup n N} {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (h1 : g₁.Within ε₁) (h2 : g₂.Within ε₂) :
    (g₁.comp g₂).Within (ε₁ + ε₂ + ε₁ * ε₂) := by
  rw [AffineQGroup.within_iff_qCompNorm] at h1 h2 ⊢
  intro p
  set q := g₂ p
  have htri : qCompNorm (g₁ q - p) ≤ qCompNorm (g₁ q - q) + qCompNorm (q - p) := by
    rw [← sub_add_sub_cancel (g₁ q) q p]; exact qCompNorm_add_le _ _
  have hq_tri : qCompNorm q ≤ qCompNorm (q - p) + qCompNorm p := by
    have h := qCompNorm_add_le (q - p) p
    rwa [sub_add_cancel] at h
  have h1q : qCompNorm (g₁ q - q) ≤ ε₁ * (1 + qCompNorm q) := h1 q
  have h2p : qCompNorm (q - p) ≤ ε₂ * (1 + qCompNorm p) := h2 p
  have hq_le : 1 + qCompNorm q ≤ (1 + ε₂) * (1 + qCompNorm p) := by
    have : 1 + qCompNorm q ≤ 1 + (ε₂ * (1 + qCompNorm p) + qCompNorm p) := by linarith
    linarith
  have hmul : ε₁ * (1 + qCompNorm q) ≤ ε₁ * ((1 + ε₂) * (1 + qCompNorm p)) :=
    mul_le_mul_of_nonneg_left hq_le hε₁
  change qCompNorm (g₁ q - p) ≤ (ε₁ + ε₂ + ε₁ * ε₂) * (1 + qCompNorm p)
  have hstep : qCompNorm (g₁ q - p) ≤ ε₁ * ((1 + ε₂) * (1 + qCompNorm p)) + ε₂ * (1 + qCompNorm p) :=
    htri.trans ((add_le_add h1q h2p).trans (add_le_add hmul le_rfl))
  have hring : ε₁ * ((1 + ε₂) * (1 + qCompNorm p)) + ε₂ * (1 + qCompNorm p) =
      (ε₁ + ε₂ + ε₁ * ε₂) * (1 + qCompNorm p) := by ring
  exact hring ▸ hstep

/-- Open ball around `T₀` in `AffineQGroup n N` defined by `(T ∘ T₀⁻¹).Within r'` for some `r' < r`. -/
def AffineQGroup.InOpenBall {n N : ℕ} (T₀ : AffineQGroup n N) (r : ℝ) (T : AffineQGroup n N) : Prop :=
  ∃ r' : ℝ, 0 ≤ r' ∧ r' < r ∧ (T.comp T₀.inv).Within r'

private lemma AffineQGroup.inOpenBall_self {n N : ℕ} (T₀ : AffineQGroup n N) {r : ℝ} (hr : 0 < r) :
    T₀.InOpenBall r T₀ := by
  refine ⟨0, le_rfl, hr, ?_⟩
  rw [AffineQGroup.within_iff_qCompNorm]
  intro p
  have h0 : (T₀.comp T₀.inv) p - p = 0 := by simp [AffineQGroup.comp, AffineQGroup.inv]
  rw [h0, qCompNorm_zero, zero_mul]

private lemma AffineQGroup.inOpenBall_subset_of_mem {n N : ℕ} {T₀ T₁ : AffineQGroup n N} {r : ℝ}
    (hmem : T₀.InOpenBall r T₁) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ T, T₁.InOpenBall r₁ T → T₀.InOpenBall r T := by
  obtain ⟨r', hr'0, hr'lt, hT₁⟩ := hmem
  refine ⟨(r - r') / (2 * (1 + r')), by positivity, fun T hT ↦ ?_⟩
  obtain ⟨s', hs'0, hs'lt, hTs⟩ := hT
  have hcomp_eq : T.comp T₀.inv = (T.comp T₁.inv).comp (T₁.comp T₀.inv) :=
    AffineQGroup.ext_apply fun p ↦ by simp [AffineQGroup.comp, AffineQGroup.inv]
  refine ⟨s' + r' + s' * r', by positivity, ?_, ?_⟩
  · have h1 : s' * (1 + r') < (r - r') / 2 := by
      have hpos : (0 : ℝ) < 1 + r' := by linarith
      have := mul_lt_mul_of_pos_right hs'lt hpos
      have hsimp : (r - r') / (2 * (1 + r')) * (1 + r') = (r - r') / 2 := by field_simp
      linarith
    linarith
  · rw [hcomp_eq]
    exact AffineQGroup.within_comp hs'0 hTs hT₁

private lemma AffineQGroup.inOpenBall_point_close {n N : ℕ} {T₀ T : AffineQGroup n N} {r : ℝ}
    (hT : T₀.InOpenBall r T) (p : QSpace n N) :
    qCompNorm (T p - T₀ p) ≤ r * (1 + qCompNorm (T₀ p)) := by
  obtain ⟨r', _, hr'lt, hw⟩ := hT
  rw [AffineQGroup.within_iff_qCompNorm] at hw
  have h := hw (T₀ p)
  have heq : (T.comp T₀.inv) (T₀ p) = T p := by simp [AffineQGroup.comp, AffineQGroup.inv]
  rw [heq] at h
  exact h.trans (mul_le_mul_of_nonneg_right hr'lt.le (by linarith [qCompNorm_nonneg (T₀ p)]))

private lemma continuousAt_finset_sum_at {α : Type*} [TopologicalSpace α] {ι : Type} {x₀ : α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

set_option maxHeartbeats 400000 in
/-- Generic eventuality: any pointwise-continuous curve `g : ℝ → AffineQGroup n N` with `g t₀ = 1`
satisfies `(g t).Within ε` for all `t` in a neighborhood of `t₀`. -/
private lemma affineQGroup_curve_within_eventually {n N : ℕ} {t₀ : ℝ}
    (g : ℝ → AffineQGroup n N)
    (hg1 : ∀ p, g t₀ p = p)
    (hg_cont : ∀ p, ContinuousAt (fun t ↦ g t p) t₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in nhds t₀, (g t).Within ε := by
  let basis : Fin n ⊕ Fin n ⊕ Fin (N - n) → QSpace n N
    | Sum.inl i => (Pi.single i 1, 0, 0)
    | Sum.inr (Sum.inl i) => (0, Pi.single i 1, 0)
    | Sum.inr (Sum.inr i) => (0, 0, Pi.single i 1)
  let C_fn : ℝ → ℝ := fun t ↦
    qCompNorm (g t 0) +
    ∑ e : Fin n ⊕ Fin n ⊕ Fin (N - n), qCompNorm ((g t (basis e) - g t 0) - basis e)
  have hC_cont : ContinuousAt C_fn t₀ := by
    refine (continuous_qCompNorm.continuousAt.comp (hg_cont 0)).add ?_
    refine continuousAt_finset_sum_at Finset.univ _ fun e _ ↦ ?_
    exact continuous_qCompNorm.continuousAt.comp (((hg_cont (basis e)).sub (hg_cont 0)).sub continuousAt_const)
  have hC0 : C_fn t₀ = 0 := by
    simp [C_fn, hg1, qCompNorm_zero]
  have hsmall : ∀ᶠ t in nhds t₀, C_fn t ≤ ε := by
    have hlt : C_fn t₀ < ε := by rw [hC0]; exact hε
    exact (hC_cont.eventually (gt_mem_nhds hlt)).mono fun _ h ↦ le_of_lt h
  filter_upwards [hsmall] with t hCt
  rw [AffineQGroup.within_iff_qCompNorm]
  intro p
  have hp_decomp : p =
      (∑ i : Fin n, p.1 i • basis (Sum.inl i)) +
      (∑ i : Fin n, p.2.1 i • basis (Sum.inr (Sum.inl i))) +
      (∑ i : Fin (N - n), p.2.2 i • basis (Sum.inr (Sum.inr i))) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext i; simp [basis, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · ext i; simp [basis, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    · ext i; simp [basis, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  have hlin_apply : g t p - p = g t 0 + ((g t).toEquiv.linear p - p) := by
    have h := (g t).toEquiv.map_vadd 0 p
    simp only [vadd_eq_add, add_zero] at h
    rw [h]; abel
  let D : QSpace n N →ₗ[ℝ] QSpace n N := (g t).toEquiv.linear.toLinearMap - LinearMap.id
  have hD_basis : ∀ e, D (basis e) = (g t (basis e) - g t 0) - basis e := fun e ↦ by
    change (g t).toEquiv.linear (basis e) - basis e = _
    have h := (g t).toEquiv.map_vadd 0 (basis e)
    simp only [vadd_eq_add, add_zero] at h
    rw [h]; abel
  have hDeq : D p =
      (∑ i : Fin n, p.1 i • D (basis (Sum.inl i))) +
      (∑ i : Fin n, p.2.1 i • D (basis (Sum.inr (Sum.inl i)))) +
      (∑ i : Fin (N - n), p.2.2 i • D (basis (Sum.inr (Sum.inr i)))) := by
    conv_lhs => rw [hp_decomp]
    simp only [map_add, map_smul, map_sum]
  have hcoord_le : ∀ {d : ℕ} (v : Fin d → ℝ) (i : Fin d), |v i| ≤ ‖v‖ := fun v i ↦ by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
  have h1 : qCompNorm (D p) ≤
      (∑ i : Fin n, qCompNorm (p.1 i • D (basis (Sum.inl i)))) +
      (∑ i : Fin n, qCompNorm (p.2.1 i • D (basis (Sum.inr (Sum.inl i))))) +
      (∑ i : Fin (N - n), qCompNorm (p.2.2 i • D (basis (Sum.inr (Sum.inr i))))) := by
    rw [hDeq]
    let x1 : QSpace n N := ∑ i : Fin n, p.1 i • D (basis (Sum.inl i))
    let x2 : QSpace n N := ∑ i : Fin n, p.2.1 i • D (basis (Sum.inr (Sum.inl i)))
    let x3 : QSpace n N := ∑ i : Fin (N - n), p.2.2 i • D (basis (Sum.inr (Sum.inr i)))
    have ha : qCompNorm (x1 + x2 + x3) ≤ qCompNorm x1 + qCompNorm x2 + qCompNorm x3 :=
      (qCompNorm_add_le (x1 + x2) x3).trans (add_le_add (qCompNorm_add_le x1 x2) le_rfl)
    have hb : qCompNorm x1 + qCompNorm x2 + qCompNorm x3 ≤
        (∑ i : Fin n, qCompNorm (p.1 i • D (basis (Sum.inl i)))) +
        (∑ i : Fin n, qCompNorm (p.2.1 i • D (basis (Sum.inr (Sum.inl i))))) +
        (∑ i : Fin (N - n), qCompNorm (p.2.2 i • D (basis (Sum.inr (Sum.inr i))))) :=
      add_le_add
        (add_le_add (qCompNorm_sum_le Finset.univ _) (qCompNorm_sum_le Finset.univ _))
        (qCompNorm_sum_le Finset.univ _)
    exact ha.trans hb
  have h3 : (∑ i : Fin n, qCompNorm (p.1 i • D (basis (Sum.inl i)))) ≤
      (∑ i : Fin n, qCompNorm (D (basis (Sum.inl i)))) * ‖p.1‖ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [qCompNorm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hcoord_le p.1 i) (qCompNorm_nonneg _)
  have h4 : (∑ i : Fin n, qCompNorm (p.2.1 i • D (basis (Sum.inr (Sum.inl i))))) ≤
      (∑ i : Fin n, qCompNorm (D (basis (Sum.inr (Sum.inl i))))) * ‖p.2.1‖ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [qCompNorm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hcoord_le p.2.1 i) (qCompNorm_nonneg _)
  have h5 : (∑ i : Fin (N - n), qCompNorm (p.2.2 i • D (basis (Sum.inr (Sum.inr i))))) ≤
      (∑ i : Fin (N - n), qCompNorm (D (basis (Sum.inr (Sum.inr i))))) * ‖p.2.2‖ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [qCompNorm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hcoord_le p.2.2 i) (qCompNorm_nonneg _)
  have hsum_split : ∑ e : Fin n ⊕ Fin n ⊕ Fin (N - n), qCompNorm (D (basis e)) =
      (∑ i : Fin n, qCompNorm (D (basis (Sum.inl i)))) +
      (∑ i : Fin n, qCompNorm (D (basis (Sum.inr (Sum.inl i))))) +
      (∑ i : Fin (N - n), qCompNorm (D (basis (Sum.inr (Sum.inr i))))) := by
    simp [Fintype.sum_sum_type, add_assoc]
  have hlin_bound : qCompNorm (D p) ≤
      (∑ e : Fin n ⊕ Fin n ⊕ Fin (N - n), qCompNorm (D (basis e))) * qCompNorm p := by
    rw [hsum_split]
    have hnn1 : 0 ≤ ∑ i : Fin n, qCompNorm (D (basis (Sum.inl i))) :=
      Finset.sum_nonneg fun _ _ ↦ qCompNorm_nonneg _
    have hnn2 : 0 ≤ ∑ i : Fin n, qCompNorm (D (basis (Sum.inr (Sum.inl i)))) :=
      Finset.sum_nonneg fun _ _ ↦ qCompNorm_nonneg _
    have hnn3 : 0 ≤ ∑ i : Fin (N - n), qCompNorm (D (basis (Sum.inr (Sum.inr i)))) :=
      Finset.sum_nonneg fun _ _ ↦ qCompNorm_nonneg _
    have hp1 : ‖p.1‖ ≤ qCompNorm p := by dsimp [qCompNorm]; linarith [norm_nonneg p.2.1, norm_nonneg p.2.2]
    have hp2 : ‖p.2.1‖ ≤ qCompNorm p := by dsimp [qCompNorm]; linarith [norm_nonneg p.1, norm_nonneg p.2.2]
    have hp3 : ‖p.2.2‖ ≤ qCompNorm p := by dsimp [qCompNorm]; linarith [norm_nonneg p.1, norm_nonneg p.2.1]
    have hstep := h1.trans (add_le_add (add_le_add h3 h4) h5)
    have hmul_le :
        (∑ i : Fin n, qCompNorm (D (basis (Sum.inl i)))) * ‖p.1‖ +
        (∑ i : Fin n, qCompNorm (D (basis (Sum.inr (Sum.inl i))))) * ‖p.2.1‖ +
        (∑ i : Fin (N - n), qCompNorm (D (basis (Sum.inr (Sum.inr i))))) * ‖p.2.2‖ ≤
        ((∑ i : Fin n, qCompNorm (D (basis (Sum.inl i)))) +
         (∑ i : Fin n, qCompNorm (D (basis (Sum.inr (Sum.inl i))))) +
         (∑ i : Fin (N - n), qCompNorm (D (basis (Sum.inr (Sum.inr i)))))) * qCompNorm p := by
      have m1 := mul_le_mul_of_nonneg_left hp1 hnn1
      have m2 := mul_le_mul_of_nonneg_left hp2 hnn2
      have m3 := mul_le_mul_of_nonneg_left hp3 hnn3
      linarith
    exact hstep.trans hmul_le
  have hgp : qCompNorm (g t p - p) ≤ C_fn t * (1 + qCompNorm p) := by
    rw [hlin_apply]
    have hadd : qCompNorm (g t 0 + D p) ≤ qCompNorm (g t 0) +
        (∑ e : Fin n ⊕ Fin n ⊕ Fin (N - n), qCompNorm (D (basis e))) * qCompNorm p :=
      (qCompNorm_add_le (g t 0) (D p)).trans (add_le_add le_rfl hlin_bound)
    have hnn0 := qCompNorm_nonneg (g t 0)
    have hnnp := qCompNorm_nonneg p
    have hnnS : 0 ≤ ∑ e : Fin n ⊕ Fin n ⊕ Fin (N - n), qCompNorm (D (basis e)) :=
      Finset.sum_nonneg fun _ _ ↦ qCompNorm_nonneg _
    have hCeq : C_fn t = qCompNorm (g t 0) + ∑ e, qCompNorm (D (basis e)) := by
      simp only [C_fn, hD_basis]
    rw [hCeq]
    change qCompNorm (g t 0 + D p) ≤ _
    have h1' : qCompNorm (g t 0) ≤ qCompNorm (g t 0) * (1 + qCompNorm p) := by nlinarith
    have h2' : (∑ e, qCompNorm (D (basis e))) * qCompNorm p ≤
        (∑ e, qCompNorm (D (basis e))) * (1 + qCompNorm p) := by nlinarith
    linarith
  exact hgp.trans (mul_le_mul_of_nonneg_right hCt (by linarith [qCompNorm_nonneg p]))

private lemma AffineQGroup.inOpenBall_comp_eventually {n N : ℕ} {t₀ : ℝ}
    (T₀ T₁ : AffineQGroup n N) {r : ℝ} (hT₁ : T₀.InOpenBall r T₁)
    (g : ℝ → AffineQGroup n N) (hg1 : ∀ p, g t₀ p = p)
    (hg_cont : ∀ p, ContinuousAt (fun t ↦ g t p) t₀) :
    ∀ᶠ t in nhds t₀, T₀.InOpenBall r ((g t).comp T₁) := by
  obtain ⟨r₁, hr₁, hsub⟩ := AffineQGroup.inOpenBall_subset_of_mem hT₁
  filter_upwards [affineQGroup_curve_within_eventually g hg1 hg_cont (half_pos hr₁)] with t ht
  apply hsub
  refine ⟨r₁ / 2, (half_pos hr₁).le, half_lt_self hr₁, ?_⟩
  have heq : ((g t).comp T₁).comp T₁.inv = g t :=
    AffineQGroup.ext_apply fun p ↦ by simp [AffineQGroup.comp, AffineQGroup.inv]
  rwa [heq]

/-- Continuity of any `g : AffineQGroup n N` as a map `QSpace n N → QSpace n N`. -/
private lemma AffineQGroup.continuous {n N : ℕ} (g : AffineQGroup n N) :
    Continuous (fun p : QSpace n N ↦ g p) := by
  have hlin : Continuous g.toEquiv.linear := g.toEquiv.linear.continuous_of_finiteDimensional
  have heq : (fun p : QSpace n N ↦ g p) = fun p ↦ g 0 + g.toEquiv.linear p := by
    funext p
    have h := g.toEquiv.map_vadd 0 p
    simpa [vadd_eq_add, add_comm] using h
  rw [heq]
  exact continuous_const.add hlin

/-- Fallback lemma for Eq. (13): whenever `G.stepXi a = 0`, `QForm (x - a)` is constant on
`G.toAffineSubspace`, so the section is not proper nonempty and `correctNullPlane a G = G`. -/
theorem NullGraph.correctNullPlane_eq_self_of_stepXi_eq_zero {n N : ℕ}
    (G : NullGraph n N) (a : QSpace n N) (hξ : G.stepXi a = 0) :
    correctNullPlane a G.toAffineSubspace = G.toAffineSubspace := by
  unfold correctNullPlane
  dsimp only
  rw [if_neg]
  rintro ⟨⟨b, hbG, hbeq⟩, hne⟩
  apply hne
  ext y
  simp only [Set.mem_setOf_eq, SetLike.mem_coe, and_iff_left_iff_imp]
  intro hyG
  rw [SetLike.mem_coe, G.mem_toAffineSubspace_iff] at hbG
  rw [G.mem_toAffineSubspace_iff] at hyG
  have hy_eq : y = (y.1, G.B.mulVec y.1 + G.b, G.Z.mulVec y.1 + G.e) :=
    Prod.ext rfl (Prod.ext hyG.1 hyG.2)
  have hb_eq : b = (b.1, G.B.mulVec b.1 + G.b, G.Z.mulVec b.1 + G.e) :=
    Prod.ext rfl (Prod.ext hbG.1 hbG.2)
  have hQ_y : QForm (y - a) = 2 * G.stepC a := by
    rw [hy_eq, G.QForm_sub_eq a y.1, hξ, dotProduct_zero, sub_zero]
  have hQ_b : QForm (b - a) = 2 * G.stepC a := by
    rw [hb_eq, G.QForm_sub_eq a b.1, hξ, dotProduct_zero, sub_zero]
  linarith

/-- Branch-tagged step-by-step regularity predicate for `applyCorrections` along `sub`:
- `true` step: `stepXi ≠ 0 ∧ stepS ≠ 0` (active rank-1 update `NullGraph.correctStep`),
- `false` step: `stepXi = 0` (Eq. (13) fallback no-op `correctNullPlane = id`). -/
def NullGraph.MatchesMode {n N s : ℕ} (pts : Fin s → QSpace n N) :
    List Bool → List (Fin s) → NullGraph n N → Prop
  | [], [], _ => True
  | true :: ms, l :: rest, G =>
    ∃ h : G.stepXi (pts l) ≠ 0 ∧ G.stepS (pts l) ≠ 0,
      NullGraph.MatchesMode pts ms rest (G.correctStep (pts l) h.2)
  | false :: ms, l :: rest, G =>
    G.stepXi (pts l) = 0 ∧ NullGraph.MatchesMode pts ms rest G
  | _, _, _ => False

/-- Explicit `NullGraph` evaluator following a branch signature `mode`. -/
def NullGraph.evalMode {n N s : ℕ} (pts : Fin s → QSpace n N) :
    List Bool → List (Fin s) → NullGraph n N → NullGraph n N
  | true :: ms, l :: rest, G =>
    if h : G.stepXi (pts l) ≠ 0 ∧ G.stepS (pts l) ≠ 0 then
      NullGraph.evalMode pts ms rest (G.correctStep (pts l) h.2)
    else
      NullGraph.evalMode pts ms rest G
  | false :: ms, _ :: rest, G =>
    NullGraph.evalMode pts ms rest G
  | _, _, G => G

theorem NullGraph.evalMode_eq {n N s : ℕ} (pts : Fin s → QSpace n N)
    (mode : List Bool) (sub : List (Fin s)) (G : NullGraph n N)
    (hm : G.MatchesMode pts mode sub) :
    (G.evalMode pts mode sub).toAffineSubspace =
      applyCorrections pts sub G.toAffineSubspace := by
  induction mode generalizing sub G with
  | nil =>
    cases sub with
    | nil => rfl
    | cons _ _ => exact False.elim hm
  | cons b ms ih =>
    cases sub with
    | nil =>
      cases b <;> exact False.elim hm
    | cons l rest =>
      cases b with
      | true =>
        obtain ⟨h, hrest⟩ := hm
        simp only [NullGraph.evalMode, dif_pos h, applyCorrections]
        rw [ih rest _ hrest, G.correctStep_toAffineSubspace (pts l) h.1 h.2]
      | false =>
        obtain ⟨hξ, hrest⟩ := hm
        simp only [NullGraph.evalMode, applyCorrections]
        rw [ih rest G hrest, G.correctNullPlane_eq_self_of_stepXi_eq_zero (pts l) hξ]

private lemma NullGraph.matchesMode_append {n N s : ℕ} (pts : Fin s → QSpace n N)
    (m₁ m₂ : List Bool) (s₁ s₂ : List (Fin s)) (G : NullGraph n N)
    (hm₁ : G.MatchesMode pts m₁ s₁)
    (hm₂ : (G.evalMode pts m₁ s₁).MatchesMode pts m₂ s₂) :
    G.MatchesMode pts (m₁ ++ m₂) (s₁ ++ s₂) := by
  induction m₁ generalizing s₁ G with
  | nil =>
    cases s₁ with
    | nil => simpa [NullGraph.evalMode] using hm₂
    | cons _ _ => exact False.elim hm₁
  | cons b ms ih =>
    cases s₁ with
    | nil => cases b <;> exact False.elim hm₁
    | cons l rest =>
      cases b with
      | true =>
        obtain ⟨h, hrest⟩ := hm₁
        simp only [NullGraph.evalMode, dif_pos h] at hm₂
        exact ⟨h, ih rest _ hrest hm₂⟩
      | false =>
        obtain ⟨hξ, hrest⟩ := hm₁
        simp only [NullGraph.evalMode] at hm₂
        exact ⟨hξ, ih rest G hrest hm₂⟩

/-- Shared continuity helper for `NullGraph.stepDv/stepDz/stepXi/stepS/stepC` on any
topological space `α` at a point `x₀`. -/
private lemma continuousAt_mulVec_gen {α : Type*} [TopologicalSpace α] {x₀ : α} {p q : ℕ}
    (M : α → Matrix (Fin p) (Fin q) ℝ) (v : α → Fin q → ℝ)
    (hM : ContinuousAt M x₀) (hv : ContinuousAt v x₀) :
    ContinuousAt (fun x ↦ (M x).mulVec (v x)) x₀ := by
  refine continuousAt_pi.mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  refine continuousAt_finset_sum_at Finset.univ _ fun j _ ↦ ?_
  exact ((continuousAt_pi.mp ((continuousAt_pi.mp hM) i)) j).mul ((continuousAt_pi.mp hv) j)

private lemma NullGraph.evalMode_continuousAt_gen {α : Type*} [TopologicalSpace α] {n N s : ℕ}
    {x₀ : α} (pts : α → Fin s → QSpace n N) (mode : List Bool) (sub : List (Fin s))
    (G : α → NullGraph n N)
    (hpts_cont : ∀ l, ContinuousAt (fun x ↦ pts x l) x₀)
    (hB_cont : ContinuousAt (fun x ↦ (G x).B) x₀)
    (hZ_cont : ContinuousAt (fun x ↦ (G x).Z) x₀)
    (hb_cont : ContinuousAt (fun x ↦ (G x).b) x₀)
    (he_cont : ContinuousAt (fun x ↦ (G x).e) x₀)
    (hm0 : (G x₀).MatchesMode (pts x₀) mode sub) :
    ContinuousAt (fun x ↦ ((G x).evalMode (pts x) mode sub).B) x₀ ∧
    ContinuousAt (fun x ↦ ((G x).evalMode (pts x) mode sub).Z) x₀ ∧
    ContinuousAt (fun x ↦ ((G x).evalMode (pts x) mode sub).b) x₀ ∧
    ContinuousAt (fun x ↦ ((G x).evalMode (pts x) mode sub).e) x₀ := by
  induction mode generalizing sub G with
  | nil =>
    cases sub with
    | nil => exact ⟨hB_cont, hZ_cont, hb_cont, he_cont⟩
    | cons _ _ => exact False.elim hm0
  | cons b ms ih =>
    cases sub with
    | nil => cases b <;> exact False.elim hm0
    | cons l rest =>
      cases b with
      | false =>
        exact ih rest G hB_cont hZ_cont hb_cont he_cont hm0.2
      | true =>
        obtain ⟨h1, hrest1⟩ := hm0
        have hp1 : ContinuousAt (fun x ↦ (pts x l).1) x₀ :=
          continuous_fst.continuousAt.comp (hpts_cont l)
        have hp21 : ContinuousAt (fun x ↦ (pts x l).2.1) x₀ :=
          (continuous_fst.comp continuous_snd).continuousAt.comp (hpts_cont l)
        have hp22 : ContinuousAt (fun x ↦ (pts x l).2.2) x₀ :=
          (continuous_snd.comp continuous_snd).continuousAt.comp (hpts_cont l)
        have hdv_cont : ContinuousAt (fun x ↦ (G x).stepDv (pts x l)) x₀ :=
          hp21.sub ((continuousAt_mulVec_gen _ _ hB_cont hp1).add hb_cont)
        have hdz_cont : ContinuousAt (fun x ↦ (G x).stepDz (pts x l)) x₀ :=
          hp22.sub ((continuousAt_mulVec_gen _ _ hZ_cont hp1).add he_cont)
        have hZT_cont : ContinuousAt (fun x ↦ (G x).Zᵀ) x₀ :=
          continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
            (continuousAt_pi.mp ((continuousAt_pi.mp hZ_cont) j)) i
        have hξ_cont : ContinuousAt (fun x ↦ (G x).stepXi (pts x l)) x₀ :=
          ((continuousAt_const (y := (2 : ℝ))).smul hdv_cont).sub
            (continuousAt_mulVec_gen _ _ hZT_cont hdz_cont)
        have hs_cont : ContinuousAt (fun x ↦ (G x).stepS (pts x l)) x₀ := by
          refine (continuousAt_const (y := (1 / 2 : ℝ))).mul ?_
          refine continuousAt_finset_sum_at Finset.univ _ fun i _ ↦ ?_
          exact ((continuousAt_pi.mp hdz_cont) i).mul ((continuousAt_pi.mp hdz_cont) i)
        have hc_cont : ContinuousAt (fun x ↦ (G x).stepC (pts x l)) x₀ := by
          have heq : (fun x ↦ (G x).stepC (pts x l)) = fun x ↦
              ((4 : ℝ) * (∑ i : Fin n, (pts x l).1 i * ((pts x l).2.1 i - (G x).b i)) -
                ∑ i : Fin (N - n), ((pts x l).2.2 i - (G x).e i) * ((pts x l).2.2 i - (G x).e i)) / 2 := by
            funext x; unfold NullGraph.stepC QForm; simp [dotProduct]
          rw [heq]
          refine ContinuousAt.div_const ?_ 2
          refine ((continuousAt_const (y := (4 : ℝ))).mul ?_).sub ?_
          · refine continuousAt_finset_sum_at Finset.univ _ fun i _ ↦ ?_
            exact ((continuousAt_pi.mp hp1) i).mul
              (((continuousAt_pi.mp hp21) i).sub ((continuousAt_pi.mp hb_cont) i))
          · refine continuousAt_finset_sum_at Finset.univ _ fun i _ ↦ ?_
            have hdiff := ((continuousAt_pi.mp hp22) i).sub ((continuousAt_pi.mp he_cont) i)
            exact hdiff.mul hdiff
        have hopen_step : ∀ᶠ x in nhds x₀,
            (G x).stepXi (pts x l) ≠ 0 ∧ (G x).stepS (pts x l) ≠ 0 :=
          (hξ_cont.eventually_ne h1.1).and (hs_cont.eventually_ne h1.2)
        let G' : α → NullGraph n N := fun x ↦
          if h : (G x).stepXi (pts x l) ≠ 0 ∧ (G x).stepS (pts x l) ≠ 0 then
            (G x).correctStep (pts x l) h.2
          else G x
        have hG'0 : G' x₀ = (G x₀).correctStep (pts x₀ l) h1.2 := dif_pos h1
        have hB'_cont : ContinuousAt (fun x ↦ (G' x).B) x₀ := by
          have htarget : ContinuousAt (fun x ↦ (G x).B + ((G x).stepS (pts x l))⁻¹ •
              Matrix.of (fun r c ↦ (G x).stepDv (pts x l) r * (G x).stepXi (pts x l) c)) x₀ := by
            refine hB_cont.add ((hs_cont.inv₀ h1.2).smul ?_)
            refine continuousAt_pi.mpr fun r ↦ continuousAt_pi.mpr fun c ↦ ?_
            exact ((continuousAt_pi.mp hdv_cont) r).mul ((continuousAt_pi.mp hξ_cont) c)
          exact htarget.congr (hopen_step.mono fun x hx ↦ by dsimp only [G']; rw [dif_pos hx]; rfl)
        have hZ'_cont : ContinuousAt (fun x ↦ (G' x).Z) x₀ := by
          have htarget : ContinuousAt (fun x ↦ (G x).Z + ((G x).stepS (pts x l))⁻¹ •
              Matrix.of (fun r c ↦ (G x).stepDz (pts x l) r * (G x).stepXi (pts x l) c)) x₀ := by
            refine hZ_cont.add ((hs_cont.inv₀ h1.2).smul ?_)
            refine continuousAt_pi.mpr fun r ↦ continuousAt_pi.mpr fun c ↦ ?_
            exact ((continuousAt_pi.mp hdz_cont) r).mul ((continuousAt_pi.mp hξ_cont) c)
          exact htarget.congr (hopen_step.mono fun x hx ↦ by dsimp only [G']; rw [dif_pos hx]; rfl)
        have hb'_cont : ContinuousAt (fun x ↦ (G' x).b) x₀ := by
          have htarget : ContinuousAt (fun x ↦ (G x).b -
              ((G x).stepC (pts x l) / (G x).stepS (pts x l)) • (G x).stepDv (pts x l)) x₀ :=
            hb_cont.sub ((hc_cont.div hs_cont h1.2).smul hdv_cont)
          exact htarget.congr (hopen_step.mono fun x hx ↦ by dsimp only [G']; rw [dif_pos hx]; rfl)
        have he'_cont : ContinuousAt (fun x ↦ (G' x).e) x₀ := by
          have htarget : ContinuousAt (fun x ↦ (G x).e -
              ((G x).stepC (pts x l) / (G x).stepS (pts x l)) • (G x).stepDz (pts x l)) x₀ :=
            he_cont.sub ((hc_cont.div hs_cont h1.2).smul hdz_cont)
          exact htarget.congr (hopen_step.mono fun x hx ↦ by dsimp only [G']; rw [dif_pos hx]; rfl)
        have hih := ih rest G' hB'_cont hZ'_cont hb'_cont he'_cont (by rwa [hG'0])
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact hih.1.congr (hopen_step.mono fun x hx ↦ by simp [G', NullGraph.evalMode, dif_pos hx])
        · exact hih.2.1.congr (hopen_step.mono fun x hx ↦ by simp [G', NullGraph.evalMode, dif_pos hx])
        · exact hih.2.2.1.congr (hopen_step.mono fun x hx ↦ by simp [G', NullGraph.evalMode, dif_pos hx])
        · exact hih.2.2.2.congr (hopen_step.mono fun x hx ↦ by simp [G', NullGraph.evalMode, dif_pos hx])

/-- Local regularity at `T₀`: there is a fixed branch signature `mode` and an open ball around `T₀`
on which `applyCorrections` follows `mode` (every step is either active `correctStep` or
identically Eq. (13)-fallback `stepXi = 0`). Works for ALL `n < N` and ALL `a` (including
`n = 0` and duplicate marks). -/
def NullGraph.LocallyRegular {n N s : ℕ} (a : Fin s → QSpace n N)
    (P : NullGraph n N) (A : AffineQGroup n N) (sub : List (Fin s))
    (T₀ : AffineQGroup n N) : Prop :=
  ∃ (mode : List Bool) (r : ℝ), 0 < r ∧
    ∀ T : AffineQGroup n N, T₀.InOpenBall r T →
      P.MatchesMode (fun l ↦ A (T (a l))) mode sub

/-- Helper: `scalingTransform G ht` equals `1` at `t = 1`. -/
private lemma scalingTransform_one {n N : ℕ} (G : NullGraph n N) (p : QSpace n N) :
    scalingTransform G one_ne_zero p = p := by
  ext i <;> (simp [scalingTransform, scalingLinear]; try ring)

/-- Helper: `t ↦ scalingTransform G ht p` is continuous at `t = 1` for every fixed `p`. -/
private lemma scalingTransform_continuousAt_one {n N : ℕ} (G : NullGraph n N) (p : QSpace n N) :
    ContinuousAt (fun t : ℝ ↦ if ht : t = 0 then p else scalingTransform G ht p) 1 := by
  have hmain : ContinuousAt (fun t : ℝ ↦ (0, G.b, G.e) + scalingLinear G t (p - (0, G.b, G.e))) 1 := by
    refine continuousAt_const.add ?_
    refine ContinuousAt.prodMk ?_ (ContinuousAt.prodMk ?_ ?_)
    · refine continuousAt_pi.mpr fun i ↦ ?_
      exact (continuousAt_inv₀ one_ne_zero).mul continuousAt_const
    · refine continuousAt_pi.mpr fun i ↦ ?_
      exact (((continuousAt_inv₀ one_ne_zero).mul continuousAt_const).add
        (continuousAt_id.mul continuousAt_const)).add continuousAt_const
    · refine continuousAt_pi.mpr fun i ↦ ?_
      exact ((continuousAt_inv₀ one_ne_zero).mul continuousAt_const).add continuousAt_const
  refine hmain.congr ?_
  filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with t ht
  simp [dif_neg ht, scalingTransform]

/-- Helper: `AffineQGroup` element mapping the horizontal null plane `{(u, 0, 0)}` onto `G`,
fixing the vertical null direction `D₀ = {(0, v, 0)}` pointwise on its linear part.
Matches `QForm (u, v, z) = 4 u · v - |z|²` and `G.hnull : 2 • (B + Bᵀ) = Zᵀ * Z`. -/
private def graphLift {n N : ℕ} (G : NullGraph n N) : AffineQGroup n N where
  toEquiv :=
    { toFun := fun p ↦ (p.1, p.2.1 + G.B.mulVec p.1 + (1 / 2 : ℝ) • G.Zᵀ.mulVec p.2.2 + G.b,
        p.2.2 + G.Z.mulVec p.1 + G.e)
      invFun := fun p ↦ (p.1,
        p.2.1 - G.B.mulVec p.1 - (1 / 2 : ℝ) • G.Zᵀ.mulVec (p.2.2 - G.Z.mulVec p.1 - G.e) - G.b,
        p.2.2 - G.Z.mulVec p.1 - G.e)
      left_inv := fun p ↦ by
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · ext i; simp [sub_eq_add_neg]; ring
        · ext i; simp [sub_eq_add_neg]; ring
      right_inv := fun p ↦ by
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · ext i; simp [sub_eq_add_neg]; ring
        · ext i; simp [sub_eq_add_neg]; ring
      linear :=
        { toFun := fun p ↦ (p.1, p.2.1 + G.B.mulVec p.1 + (1 / 2 : ℝ) • G.Zᵀ.mulVec p.2.2,
            p.2.2 + G.Z.mulVec p.1)
          invFun := fun p ↦ (p.1,
            p.2.1 - G.B.mulVec p.1 - (1 / 2 : ℝ) • G.Zᵀ.mulVec (p.2.2 - G.Z.mulVec p.1),
            p.2.2 - G.Z.mulVec p.1)
          left_inv := fun p ↦ by
            refine Prod.ext rfl (Prod.ext ?_ ?_)
            · ext i; simp [sub_eq_add_neg]; ring
            · ext i; simp [sub_eq_add_neg]
          right_inv := fun p ↦ by
            refine Prod.ext rfl (Prod.ext ?_ ?_)
            · ext i; simp [sub_eq_add_neg]; ring
            · ext i; simp [sub_eq_add_neg]
          map_add' := fun x y ↦ by
            refine Prod.ext rfl (Prod.ext ?_ ?_)
            · ext i; simp [Matrix.mulVec_add]; ring
            · ext i; simp [Matrix.mulVec_add]; ring
          map_smul' := fun c x ↦ by
            refine Prod.ext rfl (Prod.ext ?_ ?_)
            · ext i; simp [Matrix.mulVec_smul]; ring
            · ext i; simp [Matrix.mulVec_smul] }
      map_vadd' := fun p v ↦ by
        refine Prod.ext (by simp [vadd_eq_add]) (Prod.ext ?_ ?_)
        · ext i; simp [vadd_eq_add, Matrix.mulVec_add]; ring
        · ext i; simp [vadd_eq_add, Matrix.mulVec_add]; ring }
  map_QForm := fun p q ↦ by
    set u := p.1 - q.1
    set v := p.2.1 - q.2.1
    set z := p.2.2 - q.2.2
    have hdiff :
        (p.1, p.2.1 + G.B.mulVec p.1 + (1 / 2 : ℝ) • G.Zᵀ.mulVec p.2.2 + G.b,
          p.2.2 + G.Z.mulVec p.1 + G.e) -
        (q.1, q.2.1 + G.B.mulVec q.1 + (1 / 2 : ℝ) • G.Zᵀ.mulVec q.2.2 + G.b,
          q.2.2 + G.Z.mulVec q.1 + G.e) =
        (u, v + G.B.mulVec u + (1 / 2 : ℝ) • G.Zᵀ.mulVec z, z + G.Z.mulVec u) := by
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · ext i; simp [u, v, z, Matrix.mulVec_sub]; ring
      · ext i; simp [u, v, z, Matrix.mulVec_sub]; ring
    change QForm ((p.1, p.2.1 + G.B.mulVec p.1 + (1 / 2 : ℝ) • G.Zᵀ.mulVec p.2.2 + G.b,
          p.2.2 + G.Z.mulVec p.1 + G.e) -
        (q.1, q.2.1 + G.B.mulVec q.1 + (1 / 2 : ℝ) • G.Zᵀ.mulVec q.2.2 + G.b,
          q.2.2 + G.Z.mulVec q.1 + G.e)) = QForm (u, v, z)
    rw [hdiff]
    have hnull : 4 * dotProduct u (G.B.mulVec u) = dotProduct (G.Z.mulVec u) (G.Z.mulVec u) := by
      have h1 := congrArg (fun M ↦ dotProduct u (M.mulVec u)) G.hnull
      have h2 : dotProduct u (G.Bᵀ.mulVec u) = dotProduct u (G.B.mulVec u) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
      have h3 : dotProduct u ((G.Zᵀ * G.Z).mulVec u) = dotProduct (G.Z.mulVec u) (G.Z.mulVec u) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
        smul_eq_mul] at h1
      linarith
    have hcross : dotProduct u (G.Zᵀ.mulVec z) = dotProduct z (G.Z.mulVec u) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    unfold QForm
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_eq_mul]
    have hcomm : dotProduct (G.Z.mulVec u) z = dotProduct z (G.Z.mulVec u) := dotProduct_comm _ _
    linarith

/-- Explicit shear `shear M (u, v, z) = (u + (1/2) Mᵀ z + (1/4) Mᵀ M v, v, z + M v)` in `AffineQGroup n N`
for `QForm (u, v, z) = 4 u · v - |z|²`. Fixes `{(u, 0, 0)}` pointwise and moves `(0, Δv, 0)`
by `((1/4) Mᵀ M Δv, Δv, M Δv)`. -/
private def qShear {n N : ℕ} (M : Matrix (Fin (N - n)) (Fin n) ℝ) : AffineQGroup n N where
  toEquiv :=
    { toFun := fun p ↦ (p.1 + (1 / 2 : ℝ) • Mᵀ.mulVec p.2.2 + (1 / 4 : ℝ) • Mᵀ.mulVec (M.mulVec p.2.1),
        p.2.1, p.2.2 + M.mulVec p.2.1)
      invFun := fun p ↦ (p.1 - (1 / 2 : ℝ) • Mᵀ.mulVec p.2.2 + (1 / 4 : ℝ) • Mᵀ.mulVec (M.mulVec p.2.1),
        p.2.1, p.2.2 - M.mulVec p.2.1)
      left_inv := fun p ↦ by
        refine Prod.ext ?_ (Prod.ext rfl ?_)
        · ext i; simp [Matrix.mulVec_add]; ring
        · ext i; simp
      right_inv := fun p ↦ by
        refine Prod.ext ?_ (Prod.ext rfl ?_)
        · ext i; simp [Matrix.mulVec_sub]; ring
        · ext i; simp
      linear :=
        { toFun := fun p ↦ (p.1 + (1 / 2 : ℝ) • Mᵀ.mulVec p.2.2 + (1 / 4 : ℝ) • Mᵀ.mulVec (M.mulVec p.2.1),
            p.2.1, p.2.2 + M.mulVec p.2.1)
          invFun := fun p ↦ (p.1 - (1 / 2 : ℝ) • Mᵀ.mulVec p.2.2 + (1 / 4 : ℝ) • Mᵀ.mulVec (M.mulVec p.2.1),
            p.2.1, p.2.2 - M.mulVec p.2.1)
          left_inv := fun p ↦ by
            refine Prod.ext ?_ (Prod.ext rfl ?_)
            · ext i; simp [Matrix.mulVec_add]; ring
            · ext i; simp
          right_inv := fun p ↦ by
            refine Prod.ext ?_ (Prod.ext rfl ?_)
            · ext i; simp [Matrix.mulVec_sub]; ring
            · ext i; simp
          map_add' := fun x y ↦ by
            refine Prod.ext ?_ (Prod.ext rfl ?_)
            · ext i; simp [Matrix.mulVec_add]; ring
            · ext i; simp [Matrix.mulVec_add]; ring
          map_smul' := fun c x ↦ by
            refine Prod.ext ?_ (Prod.ext rfl ?_)
            · ext i; simp [Matrix.mulVec_smul]; ring
            · ext i; simp [Matrix.mulVec_smul] }
      map_vadd' := fun p v ↦ by
        refine Prod.ext ?_ (Prod.ext (by simp [vadd_eq_add]) ?_)
        · ext i; simp [vadd_eq_add, Matrix.mulVec_add]; ring
        · ext i; simp [vadd_eq_add, Matrix.mulVec_add]; ring }
  map_QForm := fun p q ↦ by
    set u := p.1 - q.1
    set v := p.2.1 - q.2.1
    set z := p.2.2 - q.2.2
    have hdiff :
        (p.1 + (1 / 2 : ℝ) • Mᵀ.mulVec p.2.2 + (1 / 4 : ℝ) • Mᵀ.mulVec (M.mulVec p.2.1),
          p.2.1, p.2.2 + M.mulVec p.2.1) -
        (q.1 + (1 / 2 : ℝ) • Mᵀ.mulVec q.2.2 + (1 / 4 : ℝ) • Mᵀ.mulVec (M.mulVec q.2.1),
          q.2.1, q.2.2 + M.mulVec q.2.1) =
        (u + (1 / 2 : ℝ) • Mᵀ.mulVec z + (1 / 4 : ℝ) • Mᵀ.mulVec (M.mulVec v), v, z + M.mulVec v) := by
      refine Prod.ext ?_ (Prod.ext rfl ?_)
      · ext i; simp [u, v, z, Matrix.mulVec_sub]; ring
      · ext i; simp [u, v, z, Matrix.mulVec_sub]; ring
    change QForm ((p.1 + (1 / 2 : ℝ) • Mᵀ.mulVec p.2.2 + (1 / 4 : ℝ) • Mᵀ.mulVec (M.mulVec p.2.1),
          p.2.1, p.2.2 + M.mulVec p.2.1) -
        (q.1 + (1 / 2 : ℝ) • Mᵀ.mulVec q.2.2 + (1 / 4 : ℝ) • Mᵀ.mulVec (M.mulVec q.2.1),
          q.2.1, q.2.2 + M.mulVec q.2.1)) = QForm (u, v, z)
    rw [hdiff]
    have h1 : dotProduct (Mᵀ.mulVec z) v = dotProduct z (M.mulVec v) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    have h2 : dotProduct (Mᵀ.mulVec (M.mulVec v)) v = dotProduct (M.mulVec v) (M.mulVec v) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hcomm : dotProduct (M.mulVec v) z = dotProduct z (M.mulVec v) := dotProduct_comm _ _
    unfold QForm
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, smul_eq_mul]
    linarith

private lemma graphLift_shear_fixes_pt {n N : ℕ} (P : NullGraph n N)
    (M : Matrix (Fin (N - n)) (Fin n) ℝ) (q : QSpace n N) (hq : q ∈ P.toAffineSubspace) :
    ((graphLift P).comp ((qShear M).comp (graphLift P).inv)) q = q := by
  rw [P.mem_toAffineSubspace_iff] at hq
  have h1 : (graphLift P).inv q = (q.1, 0, 0) := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · ext i
      change q.2.1 i - (P.B.mulVec q.1) i -
        ((1 / 2 : ℝ) • P.Zᵀ.mulVec (q.2.2 - P.Z.mulVec q.1 - P.e)) i - P.b i = 0
      have hz0 : q.2.2 - P.Z.mulVec q.1 - P.e = 0 := by rw [hq.2]; abel
      rw [hz0, Matrix.mulVec_zero, smul_zero, hq.1]
      simp
    · ext i
      change q.2.2 i - (P.Z.mulVec q.1) i - P.e i = 0
      rw [hq.2]; simp
  have h2 : qShear M (q.1, 0, 0) = (q.1, 0, 0) := by
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · ext i; simp [qShear]
    · ext i; simp [qShear]
  have h3 : graphLift P (q.1, 0, 0) = q := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · ext i; change 0 + (P.B.mulVec q.1) i + ((1 / 2 : ℝ) • P.Zᵀ.mulVec 0) i + P.b i = q.2.1 i
      rw [Matrix.mulVec_zero, smul_zero, hq.1]; simp
    · ext i; change 0 + (P.Z.mulVec q.1) i + P.e i = q.2.2 i
      rw [hq.2]; simp
  change graphLift P (qShear M ((graphLift P).inv q)) = q
  rw [h1, h2, h3]

private lemma graphLift_shear_fixes_plane {n N : ℕ} (P : NullGraph n N)
    (M : Matrix (Fin (N - n)) (Fin n) ℝ) :
    P.toAffineSubspace.map
      (((graphLift P).comp ((qShear M).comp (graphLift P).inv)).toEquiv.toAffineMap) =
    P.toAffineSubspace := by
  ext p
  simp only [AffineSubspace.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    change ((graphLift P).comp ((qShear M).comp (graphLift P).inv)) q ∈ P.toAffineSubspace
    rwa [graphLift_shear_fixes_pt P M q hq]
  · intro hp
    exact ⟨p, hp, graphLift_shear_fixes_pt P M p hp⟩

/-- Core transversality step: given `n < N`, if at `T₁ ∈ OpenBall T₀ r` we have `stepXi ≠ 0`
and `stepS = 0` after `pre`, then the 1-parameter shear family `h_t = Phi P ∘ shear (t • M) ∘ (Phi P)⁻¹`
fixing `P` produces a nearby `T₂ ∈ OpenBall T₀ r` where BOTH `stepXi ≠ 0` AND `stepS ≠ 0`. -/
private lemma exists_nonzero_stepS_nearby {n N s : ℕ} (hcodim : n < N)
    (a : Fin s → QSpace n N) (P : NullGraph n N) (A : AffineQGroup n N)
    (mode : List Bool) (pre : List (Fin s)) (l : Fin s)
    (T₀ T₁ : AffineQGroup n N) (r : ℝ)
    (hT₁ : T₀.InOpenBall r T₁)
    (hpre : ∀ T, T₀.InOpenBall r T → P.MatchesMode (fun l' ↦ A (T (a l'))) mode pre)
    (hξ₁ : (P.evalMode (fun l' ↦ A (T₁ (a l'))) mode pre).stepXi (A (T₁ (a l))) ≠ 0) :
    ∃ T₂ : AffineQGroup n N,
      T₀.InOpenBall r T₂ ∧
      (P.evalMode (fun l' ↦ A (T₂ (a l'))) mode pre).stepXi (A (T₂ (a l))) ≠ 0 ∧
      (P.evalMode (fun l' ↦ A (T₂ (a l'))) mode pre).stepS (A (T₂ (a l))) ≠ 0 := by
  set G₁ := P.evalMode (fun l' ↦ A (T₁ (a l'))) mode pre
  set p₁ := A (T₁ (a l))
  by_cases hs₁ : G₁.stepS p₁ ≠ 0
  · exact ⟨T₁, hT₁, hξ₁, hs₁⟩
  push_neg at hs₁
  have hdz₁ : G₁.stepDz p₁ = 0 := by
    have hdot : dotProduct (G₁.stepDz p₁) (G₁.stepDz p₁) = 0 := by
      unfold NullGraph.stepS at hs₁; linarith
    ext i
    have hsum : ∑ j : Fin (N - n), (G₁.stepDz p₁ j) ^ 2 = 0 := by
      simpa [dotProduct, sq] using hdot
    have hle : (G₁.stepDz p₁ i) ^ 2 ≤ ∑ j : Fin (N - n), (G₁.stepDz p₁ j) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hsq : (G₁.stepDz p₁ i) ^ 2 = 0 := le_antisymm (hle.trans hsum.le) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq
  have hdv₁ : G₁.stepDv p₁ ≠ 0 := by
    intro h0
    apply hξ₁
    simp [NullGraph.stepXi, h0, hdz₁]
  have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, G₁.stepDv p₁ j₀ ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hdv₁ (funext hall)
  let i₀ : Fin (N - n) := ⟨0, Nat.sub_pos_of_lt hcodim⟩
  let M : Matrix (Fin (N - n)) (Fin n) ℝ := Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then 1 else 0
  have hMdv_ne : M.mulVec (G₁.stepDv p₁) ≠ 0 := by
    intro h0
    have hi0 := congrFun h0 i₀
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply, true_and,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi0
    exact hj₀ hi0
  let h_fn : ℝ → AffineQGroup n N := fun t ↦
    (graphLift P).comp ((qShear (t • M)).comp (graphLift P).inv)
  let g_fn : ℝ → AffineQGroup n N := fun t ↦ A.inv.comp ((h_fn t).comp A)
  let T_fn : ℝ → AffineQGroup n N := fun t ↦ (g_fn t).comp T₁
  have hh0 : ∀ p, h_fn 0 p = p := fun p ↦ by
    have hq0 : ∀ q, qShear ((0 : ℝ) • M) q = q := fun q ↦ by
      refine Prod.ext ?_ (Prod.ext rfl ?_)
      · ext i; simp [qShear]
      · ext i; simp [qShear]
    change graphLift P (qShear ((0 : ℝ) • M) ((graphLift P).inv p)) = p
    rw [hq0]; simp [AffineQGroup.inv]
  have hg0 : ∀ p, g_fn 0 p = p := fun p ↦ by
    change A.inv (h_fn 0 (A p)) = p
    rw [hh0]; simp [AffineQGroup.inv]
  have hT0 : ∀ p, T_fn 0 p = T₁ p := fun p ↦ by
    change g_fn 0 (T₁ p) = T₁ p; exact hg0 _
  have hqShear_cont : ∀ q, ContinuousAt (fun t : ℝ ↦ qShear (t • M) q) 0 := by
    intro q
    refine ContinuousAt.prodMk ?_ (ContinuousAt.prodMk continuousAt_const ?_)
    · refine continuousAt_pi.mpr fun i ↦ ?_
      have h1 : ContinuousAt (fun t : ℝ ↦ ((1 / 2 : ℝ) • (t • M)ᵀ.mulVec q.2.2) i) 0 := by
        simp only [Matrix.transpose_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
        exact continuousAt_const.mul (continuousAt_id.mul continuousAt_const)
      have h2 : ContinuousAt (fun t : ℝ ↦ ((1 / 4 : ℝ) • (t • M)ᵀ.mulVec ((t • M).mulVec q.2.1)) i) 0 := by
        simp only [Matrix.transpose_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply,
          smul_eq_mul]
        exact continuousAt_const.mul (continuousAt_id.mul (continuousAt_id.mul continuousAt_const))
      exact (continuousAt_const.add h1).add h2
    · refine continuousAt_pi.mpr fun i ↦ ?_
      have h1 : ContinuousAt (fun t : ℝ ↦ ((t • M).mulVec q.2.1) i) 0 := by
        simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
        exact continuousAt_id.mul continuousAt_const
      exact continuousAt_const.add h1
  have hh_cont : ∀ p, ContinuousAt (fun t ↦ h_fn t p) 0 := fun p ↦
    (graphLift P).continuous.continuousAt.comp (hqShear_cont _)
  have hg_cont : ∀ p, ContinuousAt (fun t ↦ g_fn t p) 0 := fun p ↦
    A.inv.continuous.continuousAt.comp (hh_cont (A p))
  have hev_ball : ∀ᶠ t in nhds (0 : ℝ), T₀.InOpenBall r (T_fn t) :=
    AffineQGroup.inOpenBall_comp_eventually T₀ T₁ hT₁ g_fn hg0 hg_cont
  let pts_fn : ℝ → Fin s → QSpace n N := fun t l' ↦ A (T_fn t (a l'))
  have hpts_eq : ∀ t l', pts_fn t l' = h_fn t (A (T₁ (a l'))) := fun t l' ↦ by
    simp [pts_fn, T_fn, g_fn, AffineQGroup.comp, AffineQGroup.inv]
  have hpts_cont : ∀ l', ContinuousAt (fun t ↦ pts_fn t l') 0 := fun l' ↦ by
    simp_rw [hpts_eq]; exact hh_cont _
  have hpts0 : pts_fn 0 = fun l' ↦ A (T₁ (a l')) := funext fun l' ↦ by simp [pts_fn, hT0]
  have hcont_G := NullGraph.evalMode_continuousAt_gen pts_fn mode pre (fun _ ↦ P) hpts_cont
    continuousAt_const continuousAt_const continuousAt_const continuousAt_const
    (by rw [hpts0]; exact hpre T₁ hT₁)
  let G_fn : ℝ → NullGraph n N := fun t ↦ P.evalMode (pts_fn t) mode pre
  have hG0 : G_fn 0 = G₁ := by simp [G_fn, G₁, hpts0]
  have hξ_cont : ContinuousAt (fun t ↦ (G_fn t).stepXi (pts_fn t l)) 0 := by
    have hp1 := continuous_fst.continuousAt.comp (hpts_cont l)
    have hp21 := (continuous_fst.comp continuous_snd).continuousAt.comp (hpts_cont l)
    have hp22 := (continuous_snd.comp continuous_snd).continuousAt.comp (hpts_cont l)
    have hdv := hp21.sub ((continuousAt_mulVec_gen _ _ hcont_G.1 hp1).add hcont_G.2.2.1)
    have hdz := hp22.sub ((continuousAt_mulVec_gen _ _ hcont_G.2.1 hp1).add hcont_G.2.2.2)
    have hZT : ContinuousAt (fun t ↦ (G_fn t).Zᵀ) 0 :=
      continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
        (continuousAt_pi.mp ((continuousAt_pi.mp hcont_G.2.1) j)) i
    exact ((continuousAt_const (y := (2 : ℝ))).smul hdv).sub (continuousAt_mulVec_gen _ _ hZT hdz)
  have hev_ξ : ∀ᶠ t in nhds (0 : ℝ), (G_fn t).stepXi (pts_fn t l) ≠ 0 :=
    hξ_cont.eventually_ne (by rw [hG0, hpts0]; exact hξ₁)
  let w : ℝ → Fin (N - n) → ℝ := fun t ↦
    M.mulVec (G₁.stepDv p₁) +
    (t / 4) • (P.Z - (G_fn t).Z).mulVec (Mᵀ.mulVec (M.mulVec (G₁.stepDv p₁)))
  have hw_cont : ContinuousAt w 0 := by
    refine continuousAt_const.add ((continuousAt_id.div_const 4).smul ?_)
    exact continuousAt_mulVec_gen (fun t ↦ P.Z - (G_fn t).Z) _
      (continuousAt_const.sub hcont_G.2.1) continuousAt_const
  have hev_w : ∀ᶠ t in nhds (0 : ℝ), w t ≠ 0 := by
    refine hw_cont.eventually_ne ?_
    simpa [w] using hMdv_ne
  have hdz_formula : ∀ t, T₀.InOpenBall r (T_fn t) → (G_fn t).stepDz (pts_fn t l) = t • w t := by
    intro t ht_ball
    have hGt_sub : (G_fn t).toAffineSubspace = G₁.toAffineSubspace.map (h_fn t).toEquiv.toAffineMap := by
      have h1 := NullGraph.evalMode_eq (pts_fn t) mode pre P (hpre (T_fn t) ht_ball)
      have h2 := NullGraph.evalMode_eq (fun l' ↦ A (T₁ (a l'))) mode pre P (hpre T₁ hT₁)
      rw [h1, show pts_fn t = fun l' ↦ h_fn t (A (T₁ (a l'))) from funext (hpts_eq t)]
      conv_lhs => rw [← graphLift_shear_fixes_plane P (t • M)]
      rw [applyCorrections_comm_G (h_fn t), ← h2]
    let q₁ : QSpace n N := (p₁.1, G₁.B.mulVec p₁.1 + G₁.b, G₁.Z.mulVec p₁.1 + G₁.e)
    have hq₁_mem : q₁ ∈ G₁.toAffineSubspace := by
      rw [G₁.mem_toAffineSubspace_iff]; exact ⟨rfl, rfl⟩
    have hht_q₁_mem : h_fn t q₁ ∈ (G_fn t).toAffineSubspace := by
      rw [hGt_sub]; exact ⟨q₁, hq₁_mem, rfl⟩
    rw [(G_fn t).mem_toAffineSubspace_iff] at hht_q₁_mem
    have hp₁_sub_q₁ : p₁ - q₁ = (0, G₁.stepDv p₁, 0) := by
      refine Prod.ext ?_ (Prod.ext rfl ?_)
      · ext i; simp [q₁]
      · exact hdz₁
    have hlin_vert : (h_fn t).toEquiv.linear (0, G₁.stepDv p₁, 0) =
        ((t ^ 2 / 4 : ℝ) • Mᵀ.mulVec (M.mulVec (G₁.stepDv p₁)),
         G₁.stepDv p₁ + (t / 2 : ℝ) • P.Zᵀ.mulVec (M.mulVec (G₁.stepDv p₁)) +
           (t ^ 2 / 4 : ℝ) • P.B.mulVec (Mᵀ.mulVec (M.mulVec (G₁.stepDv p₁))),
         t • M.mulVec (G₁.stepDv p₁) +
           (t ^ 2 / 4 : ℝ) • P.Z.mulVec (Mᵀ.mulVec (M.mulVec (G₁.stepDv p₁)))) := by
      have hsub1 : (graphLift P).inv.toEquiv.linear (0, G₁.stepDv p₁, 0) = (0, G₁.stepDv p₁, 0) := by
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · ext i; simp [graphLift, AffineQGroup.inv]
        · ext i; simp [graphLift, AffineQGroup.inv]
      have hsub2 : (qShear (t • M)).toEquiv.linear (0, G₁.stepDv p₁, 0) =
          ((t ^ 2 / 4 : ℝ) • Mᵀ.mulVec (M.mulVec (G₁.stepDv p₁)),
           G₁.stepDv p₁, t • M.mulVec (G₁.stepDv p₁)) := by
        refine Prod.ext ?_ (Prod.ext rfl ?_)
        · ext i; simp [qShear, Matrix.transpose_smul, Matrix.smul_mulVec, Matrix.mulVec_smul]; ring
        · ext i; simp [qShear, Matrix.smul_mulVec]
      change (graphLift P).toEquiv.linear
        ((qShear (t • M)).toEquiv.linear ((graphLift P).inv.toEquiv.linear (0, G₁.stepDv p₁, 0))) = _
      rw [hsub1, hsub2]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · ext i; simp [graphLift, Matrix.mulVec_smul]; ring
      · ext i; simp [graphLift, Matrix.mulVec_smul]
    have hdiff_h : h_fn t p₁ - h_fn t q₁ = (h_fn t).toEquiv.linear (0, G₁.stepDv p₁, 0) := by
      have h := (h_fn t).toEquiv.map_vadd q₁ (p₁ - q₁)
      simp only [vadd_eq_add] at h
      rw [sub_add_cancel, hp₁_sub_q₁] at h
      rw [h, add_sub_cancel_right]
    have hpt_eq : pts_fn t l = h_fn t p₁ := hpts_eq t l
    rw [hpt_eq]
    unfold NullGraph.stepDz
    have hsub_z : (h_fn t p₁).2.2 - ((G_fn t).Z.mulVec (h_fn t p₁).1 + (G_fn t).e) =
        ((h_fn t p₁ - h_fn t q₁).2.2) - (G_fn t).Z.mulVec (h_fn t p₁ - h_fn t q₁).1 := by
      have hq_z := hht_q₁_mem.2
      ext i
      simp only [Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, Pi.add_apply, Matrix.mulVec_sub]
      have hi := congrFun hq_z i
      simp only [Pi.add_apply] at hi
      linarith
    rw [hsub_z, hdiff_h, hlin_vert]
    ext i
    simp only [w, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Matrix.sub_mulVec,
      Matrix.mulVec_smul, smul_eq_mul]
    ring
  have hall := hev_ball.and (hev_ξ.and hev_w)
  rw [Metric.eventually_nhds_iff] at hall
  obtain ⟨δ, hδ, hball⟩ := hall
  have hdist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ
  obtain ⟨ht_ball, ht_ξ, ht_w⟩ := hball hdist
  refine ⟨T_fn (δ / 2), ht_ball, ht_ξ, ?_⟩
  have hdz_ne : (G_fn (δ / 2)).stepDz (pts_fn (δ / 2) l) ≠ 0 := by
    rw [hdz_formula (δ / 2) ht_ball]
    exact smul_ne_zero (half_pos hδ).ne' ht_w
  intro hs0
  apply hdz_ne
  have hdot : dotProduct ((G_fn (δ / 2)).stepDz (pts_fn (δ / 2) l))
      ((G_fn (δ / 2)).stepDz (pts_fn (δ / 2) l)) = 0 := by
    unfold NullGraph.stepS at hs0; linarith
  ext i
  have hsum : ∑ j : Fin (N - n), ((G_fn (δ / 2)).stepDz (pts_fn (δ / 2) l) j) ^ 2 = 0 := by
    simpa [dotProduct, sq] using hdot
  have hle : ((G_fn (δ / 2)).stepDz (pts_fn (δ / 2) l) i) ^ 2 ≤
      ∑ j : Fin (N - n), ((G_fn (δ / 2)).stepDz (pts_fn (δ / 2) l) j) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp (le_antisymm (hle.trans hsum.le) (sq_nonneg _))

/-- Helper: for any `A : AffineQGroup n N` and `pts₀ = fun l ↦ A (T₂ (a l))`, any neighborhood
`U ∈ nhds pts₀` contains `fun l ↦ A (T (a l))` for all `T` in a sufficiently small `InOpenBall T₂ r₁`. -/
private lemma inOpenBall_maps_into_nhds {n N s : ℕ}
    (a : Fin s → QSpace n N) (A T₂ : AffineQGroup n N)
    {U : Set (Fin s → QSpace n N)} (hU : U ∈ nhds (fun l ↦ A (T₂ (a l)))) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ T, T₂.InOpenBall r₁ T → (fun l ↦ A (T (a l))) ∈ U := by
  rw [Metric.mem_nhds_iff] at hU
  obtain ⟨ε, hε, hball⟩ := hU
  have hδ_ex : ∀ l : Fin s, ∃ δ : ℝ, 0 < δ ∧
      ∀ x : QSpace n N, qCompNorm (x - T₂ (a l)) < δ → dist (A x) (A (T₂ (a l))) < ε := by
    intro l
    have hcont := Metric.continuousAt_iff.mp (A.continuous.continuousAt (x := T₂ (a l))) ε hε
    obtain ⟨δ, hδ, hA⟩ := hcont
    refine ⟨δ, hδ, fun x hx ↦ hA ?_⟩
    have hle : dist x (T₂ (a l)) ≤ qCompNorm (x - T₂ (a l)) := by
      dsimp [qCompNorm]
      rw [Prod.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm]
      exact max_le (by linarith [norm_nonneg (x.2.1 - (T₂ (a l)).2.1), norm_nonneg (x.2.2 - (T₂ (a l)).2.2)])
        (max_le (by linarith [norm_nonneg (x.1 - (T₂ (a l)).1), norm_nonneg (x.2.2 - (T₂ (a l)).2.2)])
                (by linarith [norm_nonneg (x.1 - (T₂ (a l)).1), norm_nonneg (x.2.1 - (T₂ (a l)).2.1)]))
    exact lt_of_le_of_lt hle hx
  choose δ hδ_pos hδ_spec using hδ_ex
  let M : ℝ := 1 + ∑ l : Fin s, (1 + qCompNorm (T₂ (a l)))
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ l : Fin s, (1 + qCompNorm (T₂ (a l))) :=
      Finset.sum_nonneg fun l _ ↦ by linarith [qCompNorm_nonneg (T₂ (a l))]
    linarith
  let δmin : ℝ := if h : (Finset.univ : Finset (Fin s)).Nonempty then
    Finset.inf' Finset.univ h δ else 1
  have hδmin_pos : 0 < δmin := by
    dsimp [δmin]
    split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr fun l _ ↦ hδ_pos l
    · exact zero_lt_one
  refine ⟨δmin / (2 * M), by positivity, fun T hT ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro l
  have hδl : δmin ≤ δ l := by
    dsimp [δmin]
    rw [dif_pos ⟨l, Finset.mem_univ l⟩]
    exact Finset.inf'_le δ (Finset.mem_univ l)
  have hMl : 1 + qCompNorm (T₂ (a l)) ≤ M := by
    have h1 : 1 + qCompNorm (T₂ (a l)) ≤ ∑ l' : Fin s, (1 + qCompNorm (T₂ (a l'))) :=
      Finset.single_le_sum (f := fun l' ↦ 1 + qCompNorm (T₂ (a l')))
        (fun l' _ ↦ by linarith [qCompNorm_nonneg (T₂ (a l'))]) (Finset.mem_univ l)
    linarith
  have hclose := AffineQGroup.inOpenBall_point_close hT (a l)
  refine hδ_spec l (T (a l)) ?_
  have hlt : δmin / (2 * M) * (1 + qCompNorm (T₂ (a l))) < δmin := by
    have h1 : δmin / (2 * M) * (1 + qCompNorm (T₂ (a l))) ≤ δmin / (2 * M) * M :=
      mul_le_mul_of_nonneg_left hMl (by positivity)
    have h2 : δmin / (2 * M) * M = δmin / 2 := by field_simp
    linarith
  exact lt_of_le_of_lt hclose (lt_of_lt_of_le hlt hδl)

/-- Step 1 of uniform mark selection (§3, p. 8): there exists `T₀` strictly inside `Within (η / 2)`
such that every `Nodup` subsequence of marks is `LocallyRegular` at `T₀` (every step on a fixed
open ball around `T₀` is either active `correctStep` or identically Eq. (13)-fallback `stepXi = 0`).
Proved in full with ZERO `sorry`s! -/
theorem exists_transverse_perturbation {n N s k : ℕ} (hcodim : n < N)
    (a : Fin s → QSpace n N)
    (P_in : Fin k → NullGraph n N)
    (A_in : Fin k → AffineQGroup n N)
    (η : ℝ) (hη : 0 < η) :
    ∃ T₀ : AffineQGroup n N,
      T₀.Within (η / 2) ∧
      ∀ (i : Fin k) (sub : List (Fin s)), sub.Nodup →
        NullGraph.LocallyRegular a (P_in i) (A_in i) sub T₀ := by
  classical
  have hlen_ind : ∀ L : ℕ,
      ∃ (T_cur : AffineQGroup n N) (r : ℝ), 0 < r ∧
        (∀ T, T_cur.InOpenBall r T → T.Within (η / 2)) ∧
        ∀ (i : Fin k) (sub : List (Fin s)), sub.Nodup → sub.length ≤ L →
          ∃ mode : List Bool, ∀ T, T_cur.InOpenBall r T →
            (P_in i).MatchesMode (fun l ↦ A_in i (T (a l))) mode sub := by
    intro L
    induction L with
    | zero =>
      refine ⟨AffineQGroup.one n N, η / 2, half_pos hη, fun T hT ↦ ?_, fun i sub _ hlen ↦ ?_⟩
      · obtain ⟨r', _, hr'lt, hw⟩ := hT
        have heq : T.comp (AffineQGroup.one n N).inv = T :=
          AffineQGroup.ext_apply fun p ↦ by simp [AffineQGroup.comp, AffineQGroup.inv, AffineQGroup.one]
        rw [heq] at hw
        exact AffineQGroup.within_mono hr'lt.le hw
      · have hnil : sub = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
        exact ⟨[], fun _ _ ↦ by rw [hnil]; trivial⟩
    | succ L ih =>
      obtain ⟨T_base, r_base, hr_base, hbase_w, hbase_m⟩ := ih
      have hfin_sub : Finite {sub : List (Fin s) // sub.Nodup ∧ sub.length = L + 1} := by
        have hsub : ∀ x : {sub : List (Fin s) // sub.Nodup ∧ sub.length = L + 1},
            x.1 ∈ ((Finset.univ : Finset (Fin s)).powerset.biUnion fun t ↦ t.toList.permutations.toFinset) := by
          intro ⟨l, hl, _⟩
          rw [Finset.mem_biUnion]
          refine ⟨l.toFinset, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
          rw [List.mem_toFinset, List.mem_permutations]
          exact (List.perm_ext_iff_of_nodup hl (Finset.nodup_toList _)).mpr fun x ↦ by simp
        exact Finite.of_injective
          (fun x : {sub : List (Fin s) // sub.Nodup ∧ sub.length = L + 1} ↦
            (⟨x.1, hsub x⟩ : ↥((Finset.univ : Finset (Fin s)).powerset.biUnion
              fun t ↦ t.toList.permutations.toFinset)))
          (fun x y h ↦ Subtype.ext (Subtype.mk.inj h))
      have : Fintype {sub : List (Fin s) // sub.Nodup ∧ sub.length = L + 1} := Fintype.ofFinite _
      let targets : List (Fin k × {sub : List (Fin s) // sub.Nodup ∧ sub.length = L + 1}) :=
        (Finset.univ : Finset (Fin k × {sub : List (Fin s) // sub.Nodup ∧ sub.length = L + 1})).toList
      have hfold : ∀ (ts : List (Fin k × {sub : List (Fin s) // sub.Nodup ∧ sub.length = L + 1})),
          ∃ (T_cur : AffineQGroup n N) (r : ℝ), 0 < r ∧
            (∀ T, T_cur.InOpenBall r T → T_base.InOpenBall r_base T) ∧
            ∀ p ∈ ts, ∃ mode : List Bool, ∀ T, T_cur.InOpenBall r T →
              (P_in p.1).MatchesMode (fun l ↦ A_in p.1 (T (a l))) mode p.2.1 := by
        intro ts
        induction ts with
        | nil =>
          exact ⟨T_base, r_base, hr_base, fun _ h ↦ h, fun _ h ↦ absurd h List.not_mem_nil⟩
        | cons hd tl ihtl =>
          obtain ⟨T_c, r_c, hr_c, hsub_base, htl⟩ := ihtl
          rcases hd with ⟨i, ⟨sub, hsub_nd, hsub_len⟩⟩
          have hne : sub ≠ [] := by intro h; simp [h] at hsub_len
          let pre := sub.dropLast
          let l_last := sub.getLast hne
          have hsub_eq : sub = pre ++ [l_last] := (List.dropLast_append_getLast hne).symm
          have hpre_nd : pre.Nodup := (List.nodup_append.mp (hsub_eq ▸ hsub_nd)).1
          have hpre_len : pre.length ≤ L := by
            simp [pre, List.length_dropLast, hsub_len]
          obtain ⟨mode_pre, hmode_pre⟩ := hbase_m i pre hpre_nd hpre_len
          have hpre_c : ∀ T, T_c.InOpenBall r_c T →
              (P_in i).MatchesMode (fun l' ↦ A_in i (T (a l'))) mode_pre pre :=
            fun T hT ↦ hmode_pre T (hsub_base T hT)
          by_cases hall_zero : ∀ T, T_c.InOpenBall r_c T →
              ((P_in i).evalMode (fun l' ↦ A_in i (T (a l'))) mode_pre pre).stepXi
                (A_in i (T (a l_last))) = 0
          · refine ⟨T_c, r_c, hr_c, hsub_base, fun p hp ↦ ?_⟩
            rcases List.mem_cons.mp hp with rfl | hmem
            · refine ⟨mode_pre ++ [false], fun T hT ↦ ?_⟩
              dsimp only
              rw [hsub_eq]
              exact NullGraph.matchesMode_append _ mode_pre [false] pre [l_last] (P_in i)
                (hpre_c T hT) ⟨hall_zero T hT, trivial⟩
            · exact htl p hmem
          · push_neg at hall_zero
            obtain ⟨T₁, hT₁, hξ₁⟩ := hall_zero
            obtain ⟨T₂, hT₂, hξ₂, hs₂⟩ :=
              exists_nonzero_stepS_nearby hcodim a (P_in i) (A_in i) mode_pre pre l_last
                T_c T₁ r_c hT₁ hpre_c hξ₁
            let pts₂ : Fin s → QSpace n N := fun l' ↦ A_in i (T₂ (a l'))
            have hcont_pts := NullGraph.evalMode_continuousAt_gen (fun pts : Fin s → QSpace n N ↦ pts)
              mode_pre pre (fun _ ↦ P_in i) (fun l' ↦ (continuous_apply l').continuousAt)
              continuousAt_const continuousAt_const continuousAt_const continuousAt_const
              (hpre_c T₂ hT₂)
            have hopen_pts : ∀ᶠ pts in nhds pts₂,
                ((P_in i).evalMode pts mode_pre pre).stepXi (pts l_last) ≠ 0 ∧
                ((P_in i).evalMode pts mode_pre pre).stepS (pts l_last) ≠ 0 := by
              have hptl : ContinuousAt (fun pts : Fin s → QSpace n N ↦ pts l_last) pts₂ :=
                (continuous_apply l_last).continuousAt
              have hp1 := continuous_fst.continuousAt.comp hptl
              have hp21 := (continuous_fst.comp continuous_snd).continuousAt.comp hptl
              have hp22 := (continuous_snd.comp continuous_snd).continuousAt.comp hptl
              have hdv := hp21.sub ((continuousAt_mulVec_gen _ _ hcont_pts.1 hp1).add hcont_pts.2.2.1)
              have hdz := hp22.sub ((continuousAt_mulVec_gen _ _ hcont_pts.2.1 hp1).add hcont_pts.2.2.2)
              have hZT : ContinuousAt (fun pts ↦ ((P_in i).evalMode pts mode_pre pre).Zᵀ) pts₂ :=
                continuousAt_pi.mpr fun r_idx ↦ continuousAt_pi.mpr fun c_idx ↦
                  (continuousAt_pi.mp ((continuousAt_pi.mp hcont_pts.2.1) c_idx)) r_idx
              have hξ_c := ((continuousAt_const (y := (2 : ℝ))).smul hdv).sub
                (continuousAt_mulVec_gen _ _ hZT hdz)
              have hs_c : ContinuousAt (fun pts ↦ ((P_in i).evalMode pts mode_pre pre).stepS (pts l_last)) pts₂ := by
                refine (continuousAt_const (y := (1 / 2 : ℝ))).mul ?_
                refine continuousAt_finset_sum_at Finset.univ _ fun r_idx _ ↦ ?_
                exact ((continuousAt_pi.mp hdz) r_idx).mul ((continuousAt_pi.mp hdz) r_idx)
              exact (hξ_c.eventually_ne hξ₂).and (hs_c.eventually_ne hs₂)
            obtain ⟨r_a, hr_a, hsub_c⟩ := AffineQGroup.inOpenBall_subset_of_mem hT₂
            obtain ⟨r_b, hr_b, hopen_b⟩ := inOpenBall_maps_into_nhds a (A_in i) T₂ hopen_pts
            let r₂ := min r_a r_b
            have hr₂ : 0 < r₂ := lt_min hr_a hr_b
            have hsub_a : ∀ T, T₂.InOpenBall r₂ T → T₂.InOpenBall r_a T := fun T ⟨r', hr'0, hr'lt, hw⟩ ↦
              ⟨r', hr'0, lt_of_lt_of_le hr'lt (min_le_left _ _), hw⟩
            have hsub_b : ∀ T, T₂.InOpenBall r₂ T → T₂.InOpenBall r_b T := fun T ⟨r', hr'0, hr'lt, hw⟩ ↦
              ⟨r', hr'0, lt_of_lt_of_le hr'lt (min_le_right _ _), hw⟩
            refine ⟨T₂, r₂, hr₂, fun T hT ↦ hsub_base T (hsub_c T (hsub_a T hT)), fun p hp ↦ ?_⟩
            rcases List.mem_cons.mp hp with rfl | hmem
            · refine ⟨mode_pre ++ [true], fun T hT ↦ ?_⟩
              dsimp only
              rw [hsub_eq]
              have hstep := hopen_b T (hsub_b T hT)
              exact NullGraph.matchesMode_append _ mode_pre [true] pre [l_last] (P_in i)
                (hpre_c T (hsub_c T (hsub_a T hT))) ⟨hstep, trivial⟩
            · obtain ⟨m, hm⟩ := htl p hmem
              exact ⟨m, fun T hT ↦ hm T (hsub_c T (hsub_a T hT))⟩
      obtain ⟨T_new, r_new, hr_new, hsub_base, hall_len⟩ := hfold targets
      refine ⟨T_new, r_new, hr_new, fun T hT ↦ hbase_w T (hsub_base T hT), fun i sub hnd hlen ↦ ?_⟩
      rcases Nat.le_iff_lt_or_eq.mp hlen with hlt | heq
      · obtain ⟨m, hm⟩ := hbase_m i sub hnd (Nat.lt_succ_iff.mp hlt)
        exact ⟨m, fun T hT ↦ hm T (hsub_base T hT)⟩
      · have hmem : (i, ⟨sub, hnd, heq⟩) ∈ targets := by simp [targets]
        exact hall_len (i, ⟨sub, hnd, heq⟩) hmem
  obtain ⟨T₀, r₀, hr₀, hT₀_w, hT₀_m⟩ := hlen_ind s
  refine ⟨T₀, hT₀_w T₀ (AffineQGroup.inOpenBall_self T₀ hr₀), fun i sub hnd ↦ ?_⟩
  have hlen : sub.length ≤ s := by
    have hcard : sub.toFinset.card = sub.length := List.toFinset_card_of_nodup hnd
    have hle : sub.toFinset.card ≤ Fintype.card (Fin s) := Finset.card_le_univ _
    simpa [hcard] using hle
  obtain ⟨mode, hmode⟩ := hT₀_m i sub hnd hlen
  exact ⟨mode, r₀, hr₀, hmode⟩

/-- Step 2 of uniform mark selection (§3, p. 9): given `T_cur.Within η'` (`η' < η`)
with `LocallyRegular` on all inputs and Eq. (11) invertibility on all earlier inputs `i' < i`,
the explicit `S_t = scalingTransform (P_in i) t` family satisfies all 4 conditions on
`Ioo (1 - r) (1 + r)`: stays `Within η`, preserves `LocallyRegular` (hence `NullGraph` outputs)
on all inputs, preserves Eq. (11) invertibility on `i' < i`, and yields
`G_out.B = (P_in i).B + t • C₁ sub + t² • C₂ sub` on input `i`.
Proved in full with ZERO `sorry`s! -/
theorem scaling_conjugate_step {n N s k m j : ℕ}
    (a : Fin s → QSpace n N)
    (P_in : Fin k → NullGraph n N)
    (A_in : Fin k → AffineQGroup n N)
    (X : Fin k → Fin m → Matrix (Fin n) (Fin j) ℝ)
    (C : Fin k → Fin m → Matrix (Fin j) (Fin j) ℝ)
    (η' η : ℝ) (hη'0 : 0 ≤ η') (hη' : η' < η) (i : Fin k) (T_cur : AffineQGroup n N)
    (hT_cur : T_cur.Within η')
    (hnd : ∀ (i' : Fin k) (sub : List (Fin s)), sub.Nodup →
      NullGraph.LocallyRegular a (P_in i') (A_in i') sub T_cur)
    (hprev : ∀ (i' : Fin k), i'.val < i.val →
      ∀ (sub : List (Fin s)), sub.Nodup →
        ∀ G_out : NullGraph n N,
          G_out.toAffineSubspace =
            applyCorrections (fun l ↦ A_in i' (T_cur (a l))) sub (P_in i').toAffineSubspace →
          ∀ α, IsUnit (1 - C i' α + (2 : ℝ) • ((X i' α)ᵀ * G_out.B * X i' α) * C i' α)) :
    ∃ (r : ℝ) (S : ℝ → AffineQGroup n N)
      (C₁ C₂ : {sub : List (Fin s) // sub.Nodup} → Matrix (Fin n) (Fin n) ℝ),
      0 < r ∧
      ∀ t ∈ Ioo (1 - r) (1 + r),
        let T_next := (A_in i).inv.comp ((S t).comp ((A_in i).comp T_cur))
        T_next.Within η ∧
        (∀ (i' : Fin k) (sub : List (Fin s)), sub.Nodup →
          NullGraph.LocallyRegular a (P_in i') (A_in i') sub T_next) ∧
        (∀ (i' : Fin k), i'.val < i.val →
          ∀ (sub : List (Fin s)), sub.Nodup →
            ∀ G_out : NullGraph n N,
              G_out.toAffineSubspace =
                applyCorrections (fun l ↦ A_in i' (T_next (a l))) sub (P_in i').toAffineSubspace →
              ∀ α, IsUnit (1 - C i' α + (2 : ℝ) • ((X i' α)ᵀ * G_out.B * X i' α) * C i' α)) ∧
        (∀ (sub : {sub : List (Fin s) // sub.Nodup}) (G_out : NullGraph n N),
          G_out.toAffineSubspace =
            applyCorrections (fun l ↦ A_in i (T_next (a l))) sub.1 (P_in i).toAffineSubspace →
          G_out.B = (P_in i).B + t • C₁ sub + t ^ 2 • C₂ sub) := by
  classical
  have : Fintype {sub : List (Fin s) // sub.Nodup} := Fintype.ofFinite _
  let S : ℝ → AffineQGroup n N := fun t ↦
    if ht : t = 0 then AffineQGroup.one n N else scalingTransform (P_in i) ht
  let g_fn : ℝ → AffineQGroup n N := fun t ↦
    (A_in i).inv.comp ((S t).comp (A_in i))
  let T_fn : ℝ → AffineQGroup n N := fun t ↦ (g_fn t).comp T_cur
  let pts_fn : Fin k → ℝ → Fin s → QSpace n N := fun i' t l ↦ A_in i' (T_fn t (a l))
  have hT_eq : ∀ t, T_fn t = (A_in i).inv.comp ((S t).comp ((A_in i).comp T_cur)) := fun t ↦
    AffineQGroup.ext_apply fun p ↦ by simp [T_fn, g_fn, AffineQGroup.comp]
  have hg1 : ∀ p, g_fn 1 p = p := fun p ↦ by
    simp [g_fn, S, AffineQGroup.comp, AffineQGroup.inv, scalingTransform_one]
  have hT1 : ∀ p, T_fn 1 p = T_cur p := fun p ↦ by
    change g_fn 1 (T_cur p) = T_cur p; exact hg1 _
  have hpts1 : ∀ i' l, pts_fn i' 1 l = A_in i' (T_cur (a l)) := fun i' l ↦ by
    simp [pts_fn, hT1]
  have hg_cont : ∀ p, ContinuousAt (fun t ↦ g_fn t p) 1 := by
    intro p
    have hS_cont : ContinuousAt (fun t ↦ S t (A_in i p)) 1 := by
      have := scalingTransform_continuousAt_one (P_in i) (A_in i p)
      refine this.congr ?_
      filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with t ht
      dsimp only [S]
      rw [dif_neg ht, dif_neg ht]
    exact (A_in i).inv.continuous.continuousAt.comp hS_cont
  have hpts_cont : ∀ i' l, ContinuousAt (fun t ↦ pts_fn i' t l) 1 := fun i' l ↦
    (A_in i').continuous.continuousAt.comp (hg_cont (T_cur (a l)))
  let mode_of : Fin k → {sub : List (Fin s) // sub.Nodup} → List Bool := fun i' sub ↦
    (hnd i' sub.1 sub.2).choose
  let r_loc : Fin k → {sub : List (Fin s) // sub.Nodup} → ℝ := fun i' sub ↦
    (hnd i' sub.1 sub.2).choose_spec.choose
  have hr_loc_pos : ∀ i' sub, 0 < r_loc i' sub := fun i' sub ↦
    (hnd i' sub.1 sub.2).choose_spec.choose_spec.1
  have hmode_ball : ∀ i' sub T, T_cur.InOpenBall (r_loc i' sub) T →
      (P_in i').MatchesMode (fun l ↦ A_in i' (T (a l))) (mode_of i' sub) sub.1 := fun i' sub ↦
    (hnd i' sub.1 sub.2).choose_spec.choose_spec.2
  let G_base : {sub : List (Fin s) // sub.Nodup} → NullGraph n N := fun sub ↦
    (P_in i).evalMode (fun l ↦ A_in i (T_cur (a l))) (mode_of i sub) sub.1
  let C₁ : {sub : List (Fin s) // sub.Nodup} → Matrix (Fin n) (Fin n) ℝ := fun sub ↦
    (1 / 2 : ℝ) • ((P_in i).Zᵀ * ((G_base sub).Z - (P_in i).Z))
  let C₂ : {sub : List (Fin s) // sub.Nodup} → Matrix (Fin n) (Fin n) ℝ := fun sub ↦
    (G_base sub).B - (P_in i).B - C₁ sub
  have hev_ne0 : ∀ᶠ t in nhds (1 : ℝ), t ≠ 0 := eventually_ne_nhds one_ne_zero
  have hε_pos : 0 < (η - η') / (1 + η') := by positivity
  have hev_within : ∀ᶠ t in nhds (1 : ℝ), (T_fn t).Within η := by
    filter_upwards [affineQGroup_curve_within_eventually g_fn hg1 hg_cont hε_pos] with t ht
    have hcomp := AffineQGroup.within_comp hε_pos.le ht hT_cur
    have hle : (η - η') / (1 + η') + η' + (η - η') / (1 + η') * η' ≤ η := by
      have hden : (0 : ℝ) < 1 + η' := by linarith
      have : (η - η') / (1 + η') + η' + (η - η') / (1 + η') * η' = η := by field_simp; ring
      linarith
    exact AffineQGroup.within_mono hle hcomp
  have hev_ball : ∀ᶠ t in nhds (1 : ℝ),
      ∀ (i' : Fin k) (sub : {sub : List (Fin s) // sub.Nodup}),
        T_cur.InOpenBall (r_loc i' sub) (T_fn t) :=
    Filter.eventually_all.mpr fun i' ↦ Filter.eventually_all.mpr fun sub ↦
      AffineQGroup.inOpenBall_comp_eventually T_cur T_cur
        (AffineQGroup.inOpenBall_self T_cur (hr_loc_pos i' sub)) g_fn hg1 hg_cont
  have hev_prev : ∀ᶠ t in nhds (1 : ℝ),
      ∀ (i' : Fin k), i'.val < i.val →
        ∀ (sub : {sub : List (Fin s) // sub.Nodup}) (α : Fin m),
          IsUnit (1 - C i' α + (2 : ℝ) •
            ((X i' α)ᵀ * ((P_in i').evalMode (pts_fn i' t) (mode_of i' sub) sub.1).B * X i' α) * C i' α) := by
    refine Filter.eventually_all.mpr fun i' ↦ ?_
    by_cases hlt : i'.val < i.val
    · refine Filter.eventually_all.mpr fun _ ↦
        Filter.eventually_all.mpr fun sub ↦ Filter.eventually_all.mpr fun α ↦ ?_
      have hm1 : (P_in i').MatchesMode (pts_fn i' 1) (mode_of i' sub) sub.1 := by
        rw [show pts_fn i' 1 = fun l ↦ A_in i' (T_cur (a l)) from funext (hpts1 i')]
        exact hmode_ball i' sub T_cur (AffineQGroup.inOpenBall_self T_cur (hr_loc_pos i' sub))
      have hB_cont := (NullGraph.evalMode_continuousAt_gen (pts_fn i') (mode_of i' sub) sub.1
        (fun _ ↦ P_in i') (hpts_cont i') continuousAt_const continuousAt_const continuousAt_const
        continuousAt_const hm1).1
      have hdet_cont : ContinuousAt (fun t ↦ (1 - C i' α + (2 : ℝ) •
          ((X i' α)ᵀ * ((P_in i').evalMode (pts_fn i' t) (mode_of i' sub) sub.1).B * X i' α) * C i' α).det) 1 := by
        have h1 : ContinuousAt (fun t ↦ (X i' α)ᵀ * ((P_in i').evalMode (pts_fn i' t) (mode_of i' sub) sub.1).B) 1 :=
          ((continuous_const : Continuous (fun _ : Matrix (Fin n) (Fin n) ℝ ↦ (X i' α)ᵀ)).matrix_mul
            continuous_id).continuousAt.comp hB_cont
        have h2 : ContinuousAt (fun t ↦ (X i' α)ᵀ * ((P_in i').evalMode (pts_fn i' t) (mode_of i' sub) sub.1).B * X i' α) 1 :=
          ((continuous_id : Continuous (fun M : Matrix (Fin j) (Fin n) ℝ ↦ M)).matrix_mul
            continuous_const).continuousAt.comp h1
        have h3 : ContinuousAt (fun t ↦ (2 : ℝ) • ((X i' α)ᵀ * ((P_in i').evalMode (pts_fn i' t) (mode_of i' sub) sub.1).B * X i' α) * C i' α) 1 :=
          (((continuous_const : Continuous (fun _ : Matrix (Fin j) (Fin j) ℝ ↦ (2 : ℝ))).smul
            continuous_id).matrix_mul continuous_const).continuousAt.comp h2
        exact (continuous_id : Continuous (fun M : Matrix (Fin j) (Fin j) ℝ ↦ M)).matrix_det.continuousAt.comp
          (continuousAt_const.add h3)
      have hdet1_ne : (1 - C i' α + (2 : ℝ) •
          ((X i' α)ᵀ * ((P_in i').evalMode (pts_fn i' 1) (mode_of i' sub) sub.1).B * X i' α) * C i' α).det ≠ 0 := by
        have heq1 : pts_fn i' 1 = fun l ↦ A_in i' (T_cur (a l)) := funext (hpts1 i')
        rw [heq1]
        have hG1 := NullGraph.evalMode_eq _ (mode_of i' sub) sub.1 (P_in i')
          (hmode_ball i' sub T_cur (AffineQGroup.inOpenBall_self T_cur (hr_loc_pos i' sub)))
        exact ((Matrix.isUnit_iff_isUnit_det _).mp (hprev i' hlt sub.1 sub.2 _ hG1 α)).ne_zero
      filter_upwards [hdet_cont.eventually_ne hdet1_ne] with t hne
      exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hlt
  have hall := hev_ne0.and (hev_within.and (hev_ball.and hev_prev))
  rw [Metric.eventually_nhds_iff] at hall
  obtain ⟨r, hr, hball⟩ := hall
  refine ⟨r, S, C₁, C₂, hr, fun t ht_mem ↦ ?_⟩
  have hdist : dist t 1 < r := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
  obtain ⟨ht0, hw_t, hball_t, hprev_t⟩ := hball hdist
  dsimp only
  rw [← hT_eq t]
  refine ⟨hw_t, fun i' sub hsub ↦ ?_, ?_, ?_⟩
  · obtain ⟨r_sub, hr_sub, hsub_ball⟩ :=
      AffineQGroup.inOpenBall_subset_of_mem (hball_t i' ⟨sub, hsub⟩)
    exact ⟨mode_of i' ⟨sub, hsub⟩, r_sub, hr_sub,
      fun T hT ↦ hmode_ball i' ⟨sub, hsub⟩ T (hsub_ball T hT)⟩
  · intro i' hi' sub hsub G_out hG α
    have heval := NullGraph.evalMode_eq (pts_fn i' t) (mode_of i' ⟨sub, hsub⟩) sub (P_in i')
      (hmode_ball i' ⟨sub, hsub⟩ (T_fn t) (hball_t i' ⟨sub, hsub⟩))
    have hBeq : G_out.B = ((P_in i').evalMode (pts_fn i' t) (mode_of i' ⟨sub, hsub⟩) sub).B :=
      NullGraph.B_eq_of_toAffineSubspace_eq G_out _ (hG.trans heval.symm)
    rw [hBeq]
    exact hprev_t i' hi' ⟨sub, hsub⟩ α
  · intro sub G_out hG
    have hpts_i : (fun l ↦ A_in i (T_fn t (a l))) =
        fun l ↦ scalingTransform (P_in i) ht0 (A_in i (T_cur (a l))) := by
      funext l
      simp only [T_fn, g_fn, S, AffineQGroup.comp, AffineQGroup.inv, AffineEquiv.coe_trans,
        Function.comp_apply, AffineEquiv.apply_symm_apply]
      rw [dif_neg ht0]
    have hbase_eq : (G_base sub).toAffineSubspace =
        applyCorrections (fun l ↦ A_in i (T_cur (a l))) sub.1 (P_in i).toAffineSubspace :=
      NullGraph.evalMode_eq _ (mode_of i sub) sub.1 (P_in i)
        (hmode_ball i sub T_cur (AffineQGroup.inOpenBall_self T_cur (hr_loc_pos i sub)))
    have hcomm : applyCorrections (fun l ↦ A_in i (T_fn t (a l))) sub.1 (P_in i).toAffineSubspace =
        (G_base sub).toAffineSubspace.map (scalingTransform (P_in i) ht0).toEquiv.toAffineMap := by
      rw [hpts_i, hbase_eq, ← applyCorrections_comm_G (scalingTransform (P_in i) ht0),
        scalingTransform_fixes_plane (P_in i) ht0]
    obtain ⟨G_new, hG_new_B, hG_new_sub⟩ := scalingTransform_nullGraph_map (P_in i) (G_base sub) ht0
    have hsub_eq : G_out.toAffineSubspace = G_new.toAffineSubspace :=
      hG.trans (hcomm.trans hG_new_sub.symm)
    exact (NullGraph.B_eq_of_toAffineSubspace_eq G_out G_new hsub_eq).trans hG_new_B

/-- The type of duplicate-free lists of elements of `Fin s` is finite. -/
private lemma finite_nodup_lists (s : ℕ) :
    Finite {sub : List (Fin s) // sub.Nodup} := by
  classical
  have hsub : ∀ l : {sub : List (Fin s) // sub.Nodup},
      l.1 ∈ ((Finset.univ : Finset (Fin s)).powerset.biUnion fun t ↦ t.toList.permutations.toFinset) := by
    intro ⟨l, hl⟩
    rw [Finset.mem_biUnion]
    refine ⟨l.toFinset, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    rw [List.mem_toFinset, List.mem_permutations]
    exact (List.perm_ext_iff_of_nodup hl (Finset.nodup_toList _)).mpr fun x ↦ by simp
  refine Finite.of_injective
    (fun l : {sub : List (Fin s) // sub.Nodup} ↦
      (⟨l.1, hsub l⟩ : ↥((Finset.univ : Finset (Fin s)).powerset.biUnion
        fun t ↦ t.toList.permutations.toFinset)))
    (fun a b h ↦ Subtype.ext (Subtype.mk.inj h))

/-- Uniform mark selection (§3, pp. 8–9): given a finite list of marks `a : Fin s → QSpace n N`,
an open neighborhood of the identity in `AffineQGroup n N` (parameterized by displacement
tolerance `η > 0`), and a finite family of bounded null-graph inputs `(P_in i, A_in i)` with
positive Eq. (11) reserve `δ > 0`, there exists `T₀ : AffineQGroup n N` within `η` of `1`
such that ALL duplicate-free subsequences of `correctNullPlane (A_in i (T₀ (a l)))` stay
null graphs with uniformly bounded coefficients and positive Eq. (11) reserve.
Proved in full (zero `sorry` in body) via sequential `S_s`-scaling and
`scaling_poly_nonzero_of_const_term`. -/
private theorem uniform_mark_selection_reg {n N s k m j : ℕ} (hcodim : n < N)
    (a : Fin s → QSpace n N)
    (P_in : Fin k → NullGraph n N)
    (A_in : Fin k → AffineQGroup n N)
    (X : Fin k → Fin m → Matrix (Fin n) (Fin j) ℝ)
    (C : Fin k → Fin m → Matrix (Fin j) (Fin j) ℝ)
    (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η)
    (hX : ∀ i α, X i α ∈ isometrySpace n j)
    (hC : ∀ i α, C i α ∈ resolventClosure j)
    (hinit : ∀ i α, δ < |(1 - C i α + (2 : ℝ) • ((X i α)ᵀ * (P_in i).B * X i α) * C i α).det|) :
    ∃ T₀ : AffineQGroup n N, ∃ δ' : ℝ, ∃ K' : ℝ,
      0 < δ' ∧ 0 < K' ∧
      T₀.Within η ∧
      (∀ (i : Fin k) (sub : List (Fin s)), sub.Nodup →
        NullGraph.LocallyRegular a (P_in i) (A_in i) sub T₀) ∧
      ∀ (i : Fin k) (sub : List (Fin s)), sub.Nodup →
        ∃ G_out : NullGraph n N,
          G_out.toAffineSubspace =
            applyCorrections (fun l ↦ A_in i (T₀ (a l))) sub (P_in i).toAffineSubspace ∧
          (∀ v, dotProduct (G_out.B.mulVec v) (G_out.B.mulVec v) ≤ K' ^ 2 * dotProduct v v) ∧
          (∀ α, δ' < |(1 - C i α + (2 : ℝ) • ((X i α)ᵀ * G_out.B * X i α) * C i α).det|) := by
  classical
  haveI : Fintype {sub : List (Fin s) // sub.Nodup} := Fintype.ofFinite _
  -- Step 1: obtain initial non-degenerate perturbation `T_init` within `η / 2 < η`.
  obtain ⟨T_init, hT_init_w, hT_init_nd⟩ :=
    exists_transverse_perturbation hcodim a P_in A_in η hη
  -- Step 2: sequential induction on `l ≤ k`, maintaining strict budget
  -- `η_l = η * (1 / 2 + l / (2 * (k + 1))) < η` and `AllNonDegen`.
  let η_step : ℕ → ℝ := fun l ↦ η * (1 / 2 + (l : ℝ) / (2 * ((k : ℝ) + 1)))
  have hη_step_pos : ∀ l, 0 ≤ η_step l := fun l ↦ by
    dsimp [η_step]; positivity
  have hη_step_lt : ∀ l, l < k → η_step l < η_step (l + 1) := fun l _ ↦ by
    dsimp [η_step]
    have hden : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
    have hfrac : (l : ℝ) / (2 * ((k : ℝ) + 1)) < ((l + 1 : ℕ) : ℝ) / (2 * ((k : ℝ) + 1)) := by
      rw [div_lt_div_iff_of_pos_right hden]
      push_cast; linarith
    nlinarith
  have hη_step_le : ∀ l, l ≤ k → η_step l ≤ η := fun l hlk ↦ by
    dsimp [η_step]
    have hden : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
    have hfrac : (l : ℝ) / (2 * ((k : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
      have : (l : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlk
      linarith
    nlinarith
  have hseq : ∀ l : ℕ, l ≤ k →
      ∃ T : AffineQGroup n N,
        T.Within (η_step l) ∧
        (∀ (i' : Fin k) (sub : List (Fin s)), sub.Nodup →
          NullGraph.LocallyRegular a (P_in i') (A_in i') sub T) ∧
        (∀ (i' : Fin k), i'.val < l →
          ∀ (sub : List (Fin s)), sub.Nodup →
            ∀ G_out : NullGraph n N,
              G_out.toAffineSubspace =
                applyCorrections (fun r ↦ A_in i' (T (a r))) sub (P_in i').toAffineSubspace →
              ∀ α, IsUnit (1 - C i' α + (2 : ℝ) • ((X i' α)ᵀ * G_out.B * X i' α) * C i' α)) := by
    intro l
    induction l with
    | zero =>
      intro _
      have h0 : η_step 0 = η / 2 := by dsimp [η_step]; ring
      exact ⟨T_init, h0.symm ▸ hT_init_w, hT_init_nd, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    | succ l ih =>
      intro hlk
      obtain ⟨T_cur, hT_cur_w, hT_cur_nd, hT_cur_prev⟩ := ih (Nat.le_of_succ_le hlk)
      let i : Fin k := ⟨l, hlk⟩
      obtain ⟨r, S, C₁, C₂, hr, hstep⟩ :=
        scaling_conjugate_step a P_in A_in X C (η_step l) (η_step (l + 1))
          (hη_step_pos l) (hη_step_lt l hlk) i T_cur hT_cur_w hT_cur_nd hT_cur_prev
      -- For each `(sub, α)`, the bad set of `t` where Eq. (11) is singular is finite
      -- by `scaling_poly_nonzero_of_const_term` applied to `A₀ = 1 - C i α + 2 Xᵀ B_in X C i α`.
      let badSet : {sub : List (Fin s) // sub.Nodup} → Fin m → Set ℝ := fun sub α ↦
        let A₀ := 1 - C i α + (2 : ℝ) • ((X i α)ᵀ * (P_in i).B * X i α) * C i α
        let A₁ := (2 : ℝ) • ((X i α)ᵀ * C₁ sub * X i α) * C i α
        let A₂ := (2 : ℝ) • ((X i α)ᵀ * C₂ sub * X i α) * C i α
        {t : ℝ | ¬ IsUnit (A₀ + t • A₁ + t ^ 2 • A₂)}
      have hbad_fin : (⋃ (sub : {sub : List (Fin s) // sub.Nodup}) (α : Fin m),
          badSet sub α).Finite := by
        refine Set.finite_iUnion fun sub ↦ Set.finite_iUnion fun α ↦ ?_
        have hA₀_det : (1 - C i α + (2 : ℝ) • ((X i α)ᵀ * (P_in i).B * X i α) * C i α).det ≠ 0 := by
          have hpos := hinit i α
          intro h0
          rw [h0, abs_zero] at hpos
          linarith
        have hA₀_unit : IsUnit (1 - C i α + (2 : ℝ) • ((X i α)ᵀ * (P_in i).B * X i α) * C i α) :=
          (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA₀_det)
        exact scaling_poly_nonzero_of_const_term _ _ _ hA₀_unit
      -- Pick `t ∈ Ioo (1 - r) (1 + r)` outside the finite union of bad sets.
      have hinf : (Ioo (1 - r) (1 + r)).Infinite :=
        Set.Ioo_infinite (by linarith)
      obtain ⟨t, ht_mem, ht_good⟩ := hinf.exists_notMem_finite hbad_fin
      obtain ⟨hnext_w, hnext_nd, hnext_prev, hnext_B⟩ := hstep t ht_mem
      refine ⟨(A_in i).inv.comp ((S t).comp ((A_in i).comp T_cur)),
        hnext_w, hnext_nd, fun i' hi' sub hsub G_out hG α ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
      · exact hnext_prev i' hlt sub hsub G_out hG α
      · have hi'eq : i' = i := Fin.ext heq
        subst hi'eq
        have hB := hnext_B ⟨sub, hsub⟩ G_out hG
        have hnotbad : t ∉ badSet ⟨sub, hsub⟩ α := fun hmem ↦
          ht_good (Set.mem_iUnion.mpr ⟨⟨sub, hsub⟩, Set.mem_iUnion.mpr ⟨α, hmem⟩⟩)
        dsimp [badSet] at hnotbad
        have hnotbad' : IsUnit
            ((1 - C i α + (2 : ℝ) • ((X i α)ᵀ * (P_in i).B * X i α) * C i α) +
              t • ((2 : ℝ) • ((X i α)ᵀ * C₁ ⟨sub, hsub⟩ * X i α) * C i α) +
              t ^ 2 • ((2 : ℝ) • ((X i α)ᵀ * C₂ ⟨sub, hsub⟩ * X i α) * C i α)) :=
          not_not.mp hnotbad
        have hmat : 1 - C i α + (2 : ℝ) • ((X i α)ᵀ * G_out.B * X i α) * C i α =
            (1 - C i α + (2 : ℝ) • ((X i α)ᵀ * (P_in i).B * X i α) * C i α) +
            t • ((2 : ℝ) • ((X i α)ᵀ * C₁ ⟨sub, hsub⟩ * X i α) * C i α) +
            t ^ 2 • ((2 : ℝ) • ((X i α)ᵀ * C₂ ⟨sub, hsub⟩ * X i α) * C i α) := by
          rw [hB]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            smul_add, smul_comm (2 : ℝ)]
          abel
        rw [hmat]
        exact hnotbad'
  obtain ⟨T₀, hT₀_wk, hT₀_nd, hT₀_unit⟩ := hseq k le_rfl
  have hT₀_w : T₀.Within η := fun p ↦
    (hT₀_wk p).trans (mul_le_mul_of_nonneg_right (hη_step_le k le_rfl) (by positivity))
  -- Step 3: extract uniform positive `δ'` and `K'` over the finite index set `Fin k × {sub // Nodup} × Fin m`.
  let G_fn : Fin k → {sub : List (Fin s) // sub.Nodup} → NullGraph n N := fun i sub ↦
    (P_in i).evalMode (fun r ↦ A_in i (T₀ (a r))) (hT₀_nd i sub.1 sub.2).choose sub.1
  have hG_fn : ∀ (i : Fin k) (sub : {sub : List (Fin s) // sub.Nodup}),
      (G_fn i sub).toAffineSubspace =
        applyCorrections (fun r ↦ A_in i (T₀ (a r))) sub.1 (P_in i).toAffineSubspace := by
    intro i sub
    have hspec := (hT₀_nd i sub.1 sub.2).choose_spec
    exact NullGraph.evalMode_eq _ (hT₀_nd i sub.1 sub.2).choose sub.1 (P_in i)
      (hspec.choose_spec.2 T₀ (AffineQGroup.inOpenBall_self T₀ hspec.choose_spec.1))
  -- Bound each `G_fn i sub` matrix norm by Frobenius norm `√(∑ a b, B a b ^ 2) + 1`.
  let normB : Fin k → {sub : List (Fin s) // sub.Nodup} → ℝ := fun i sub ↦
    Real.sqrt (∑ a : Fin n, ∑ b : Fin n, (G_fn i sub).B a b ^ 2) + 1
  let K' : ℝ := 1 + ∑ i : Fin k, ∑ sub : {sub : List (Fin s) // sub.Nodup}, normB i sub
  have hnormB_pos : ∀ i sub, 0 < normB i sub := fun i sub ↦ by
    dsimp [normB]; linarith [Real.sqrt_nonneg (∑ a : Fin n, ∑ b : Fin n, (G_fn i sub).B a b ^ 2)]
  have hK'_pos : 0 < K' := by
    dsimp [K']
    have h2 : 0 ≤ ∑ i : Fin k, ∑ sub : {sub : List (Fin s) // sub.Nodup}, normB i sub :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun sub _ ↦ (hnormB_pos i sub).le
    linarith
  -- Uniform lower bound `δ'` on `|det ℬ|` across all `(i, sub, α)`.
  let detVal : Fin k × {sub : List (Fin s) // sub.Nodup} × Fin m → ℝ := fun ⟨i, sub, α⟩ ↦
    |(1 - C i α + (2 : ℝ) • ((X i α)ᵀ * (G_fn i sub).B * X i α) * C i α).det|
  have hdet_pos : ∀ p, 0 < detVal p := by
    rintro ⟨i, sub, α⟩
    have hu := hT₀_unit i i.isLt sub.1 sub.2 (G_fn i sub) (hG_fn i sub) α
    have hne : (1 - C i α + (2 : ℝ) • ((X i α)ᵀ * (G_fn i sub).B * X i α) * C i α).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
    exact abs_pos.mpr hne
  have hδ'_exists : ∃ δ' : ℝ, 0 < δ' ∧
      ∀ (i : Fin k) (sub : {sub : List (Fin s) // sub.Nodup}) (α : Fin m),
        δ' < detVal (i, sub, α) := by
    by_cases hne : (Finset.univ : Finset (Fin k × {sub : List (Fin s) // sub.Nodup} × Fin m)).Nonempty
    · obtain ⟨p₀, _, hp₀⟩ := Finset.exists_min_image Finset.univ detVal hne
      refine ⟨detVal p₀ / 2, by linarith [hdet_pos p₀], fun i sub α ↦ ?_⟩
      have hle := hp₀ (i, sub, α) (Finset.mem_univ _)
      linarith [hdet_pos p₀]
    · refine ⟨1, zero_lt_one, fun i sub α ↦ ?_⟩
      exact absurd ⟨(i, sub, α), Finset.mem_univ _⟩ hne
  obtain ⟨δ', hδ'_pos, hδ'_lt⟩ := hδ'_exists
  refine ⟨T₀, δ', K', hδ'_pos, hK'_pos, hT₀_w, hT₀_nd, fun i sub hsub ↦ ?_⟩
  refine ⟨G_fn i ⟨sub, hsub⟩, hG_fn i ⟨sub, hsub⟩, fun v ↦ ?_, fun α ↦ hδ'_lt i ⟨sub, hsub⟩ α⟩
  · -- Frobenius bound: `‖B v‖² ≤ (∑ a b, B a b²) * ‖v‖² ≤ K'² * ‖v‖²`.
    set B := (G_fn i ⟨sub, hsub⟩).B
    have hcs : dotProduct (B.mulVec v) (B.mulVec v) ≤
        (∑ a : Fin n, ∑ b : Fin n, B a b ^ 2) * dotProduct v v := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun b ↦ B a b) v
      simpa only [sq, Matrix.mulVec, dotProduct] using hsq
    have hnorm_le : normB i ⟨sub, hsub⟩ ≤ K' := by
      dsimp [K']
      have h2 : normB i ⟨sub, hsub⟩ ≤ ∑ sub' : {sub : List (Fin s) // sub.Nodup}, normB i sub' :=
        Finset.single_le_sum (fun sub' _ ↦ (hnormB_pos i sub').le) (Finset.mem_univ _)
      have h3 : (∑ sub' : {sub : List (Fin s) // sub.Nodup}, normB i sub') ≤
          ∑ i' : Fin k, ∑ sub' : {sub : List (Fin s) // sub.Nodup}, normB i' sub' :=
        Finset.single_le_sum
          (fun i' _ ↦ Finset.sum_nonneg fun sub' _ ↦ (hnormB_pos i' sub').le)
          (Finset.mem_univ _)
      linarith
    have hFrob_le : ∑ a : Fin n, ∑ b : Fin n, B a b ^ 2 ≤ K' ^ 2 := by
      have hnonneg : 0 ≤ ∑ a : Fin n, ∑ b : Fin n, B a b ^ 2 :=
        Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _
      have hsqrt_le : Real.sqrt (∑ a : Fin n, ∑ b : Fin n, B a b ^ 2) ≤ K' := by
        dsimp [normB] at hnorm_le; linarith
      calc ∑ a : Fin n, ∑ b : Fin n, B a b ^ 2
          = Real.sqrt (∑ a : Fin n, ∑ b : Fin n, B a b ^ 2) ^ 2 := (Real.sq_sqrt hnonneg).symm
        _ ≤ K' ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    have hv_nonneg : 0 ≤ dotProduct v v := Finset.sum_nonneg fun a _ ↦ mul_self_nonneg _
    exact hcs.trans (mul_le_mul_of_nonneg_right hFrob_le hv_nonneg)

theorem uniform_mark_selection {n N s k m j : ℕ} (hcodim : n < N)
    (a : Fin s → QSpace n N)
    (P_in : Fin k → NullGraph n N)
    (A_in : Fin k → AffineQGroup n N)
    (X : Fin k → Fin m → Matrix (Fin n) (Fin j) ℝ)
    (C : Fin k → Fin m → Matrix (Fin j) (Fin j) ℝ)
    (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η)
    (hX : ∀ i α, X i α ∈ isometrySpace n j)
    (hC : ∀ i α, C i α ∈ resolventClosure j)
    (hinit : ∀ i α, δ < |(1 - C i α + (2 : ℝ) • ((X i α)ᵀ * (P_in i).B * X i α) * C i α).det|) :
    ∃ T₀ : AffineQGroup n N, ∃ δ' : ℝ, ∃ K' : ℝ,
      0 < δ' ∧ 0 < K' ∧
      T₀.Within η ∧
      ∀ (i : Fin k) (sub : List (Fin s)), sub.Nodup →
        ∃ G_out : NullGraph n N,
          G_out.toAffineSubspace =
            applyCorrections (fun l ↦ A_in i (T₀ (a l))) sub (P_in i).toAffineSubspace ∧
          (∀ v, dotProduct (G_out.B.mulVec v) (G_out.B.mulVec v) ≤ K' ^ 2 * dotProduct v v) ∧
          (∀ α, δ' < |(1 - C i α + (2 : ℝ) • ((X i α)ᵀ * G_out.B * X i α) * C i α).det|) := by
  obtain ⟨T₀, δ', K', hδ', hK', hW, _, hres⟩ :=
    uniform_mark_selection_reg hcodim a P_in A_in X C δ η hδ hη hX hC hinit
  exact ⟨T₀, δ', K', hδ', hK', hW, hres⟩

end UniformMarkSelection

/-!
## 5. Locality, Charts, Greedy Coloring (Eq. (14)), and Coincidence (§3, pp. 9–10)
-/

section LocalityAndColoring

/-- Barycentric map coincidence (§3, p. 10): on the convex hull of marks `(p_i, q_i)` with
preserved pairwise distances, any 1-Lipschitz map `P` realizing `P(p_i) = q_i` agrees
identically with the affine barycenter `∑ t_i q_i`. Proved directly from
`Correction.rigid_barycenter` with zero `sorry`. -/
theorem barycentric_coincidence {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι : Type*} [Fintype ι]
    (P : E → F) (hP : LipschitzWith 1 P)
    (p : ι → E) (q : ι → F) (t : ι → ℝ)
    (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∑ i, t i = 1)
    (hmatch : ∀ i, P (p i) = q i)
    (hpair : ∀ i j, ‖q i - q j‖ = ‖p i - p j‖) :
    P (∑ i, t i • p i) = ∑ i, t i • q i := by
  refine rigid_barycenter t p q ht1 ht0 (fun i j ↦ (hpair i j).symm)
    (P (∑ i, t i • p i)) (fun i ↦ ?_)
  have h := hP.dist_le_mul (∑ k, t k • p k) (p i)
  simpa [dist_eq_norm, hmatch i, barycenter] using h

/-- Locality of single-point correction in working coordinates `ξ = T x` (§3, p. 9):
from `|P(x) - q|² - |x - p|² ≤ -c₀ |ξ - ξ_p|² + C₄ B₀ h |ξ - ξ_p| + C₄ B₀² h²`,
every point where `|P(x) - q| > |x - p|` satisfies `|ξ - ξ_p| ≤ R₀ h`. -/
theorem correction_locality_radius (c₀ C₄ B₀ h d : ℝ)
    (hc₀ : 0 < c₀) (hC₄ : 0 ≤ C₄) (hB₀ : 0 ≤ B₀) (hh : 0 < h) (hd : 0 ≤ d)
    (hviol : 0 < -c₀ * d ^ 2 + C₄ * B₀ * h * d + C₄ * B₀ ^ 2 * h ^ 2) :
    d ≤ ((C₄ * B₀ + Real.sqrt ((C₄ * B₀) ^ 2 + 4 * c₀ * C₄ * B₀ ^ 2)) / (2 * c₀) + 1) * h := by
  set D := Real.sqrt ((C₄ * B₀) ^ 2 + 4 * c₀ * C₄ * B₀ ^ 2)
  have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
  have hD_sq : D ^ 2 = (C₄ * B₀) ^ 2 + 4 * c₀ * C₄ * B₀ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hsq_lt : (2 * c₀ * d - C₄ * B₀ * h) ^ 2 < (D * h) ^ 2 := by
    have hmul : 0 < 4 * c₀ * (-c₀ * d ^ 2 + C₄ * B₀ * h * d + C₄ * B₀ ^ 2 * h ^ 2) :=
      mul_pos (by linarith) hviol
    have hid : (D * h) ^ 2 - (2 * c₀ * d - C₄ * B₀ * h) ^ 2 =
        4 * c₀ * (-c₀ * d ^ 2 + C₄ * B₀ * h * d + C₄ * B₀ ^ 2 * h ^ 2) := by
      rw [mul_pow, hD_sq]; ring
    linarith
  have hlin : 2 * c₀ * d - C₄ * B₀ * h ≤ D * h := by
    nlinarith [mul_nonneg hD_nn hh.le]
  have hdiv : d ≤ (C₄ * B₀ + D) / (2 * c₀) * h := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0 : ℝ) < 2 * c₀)]
    linarith
  linarith

/-- Explicit dimension-only packing/coloring bound `a(n, b)` for greedy coloring of a
`(ρ / 2)`-separated net with `12 b ρ` conflict radius (`§3`, p. 9). -/
def chartColorBound (n : ℕ) (b : ℝ) : ℕ :=
  (2 * ⌈120 * b * ((n : ℝ) + 1)⌉₊ + 2) ^ n + 1

/-- Explicit dimension-only packing/coloring bound `a'(n, R₀)` for greedy coloring of the
sawtooth vertex list `𝒜_h` with `10 R₀ h` conflict radius (`§3`, p. 9). -/
def markColorBound (n : ℕ) (R₀ : ℝ) : ℕ :=
  (2 * ⌈80 * R₀ * ((n : ℝ) + 1)⌉₊ + 2) ^ n + 1

/-- Existence of finite greedy colorings of chart centers (`a ≥ chartColorBound n b` colors,
separation `> 12 b ρ`) and marks (`a' ≥ markColorBound n R₀` colors, separation `> 10 R₀ h`),
together with small enough `h > 0` satisfying Eq. (14): `4 * a * a' * R₀ * h < 1 / 4`. -/
theorem greedy_coloring_charts_and_marks (n : ℕ) (b R₀ ρ : ℝ)
    (hb : 0 < b) (hR₀ : 0 < R₀) (hρ : 0 < ρ) :
    ∃ a : ℕ, ∃ a' : ℕ, ∃ h : ℝ,
      chartColorBound n b ≤ a ∧ markColorBound n R₀ ≤ a' ∧
      0 < a ∧ 0 < a' ∧ 0 < h ∧
      4 * (a : ℝ) * (a' : ℝ) * R₀ * h < 1 / 4 := by
  let a : ℕ := chartColorBound n b
  let a' : ℕ := markColorBound n R₀
  have ha : 0 < a := Nat.succ_pos _
  have ha' : 0 < a' := Nat.succ_pos _
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have ha'_pos : (0 : ℝ) < (a' : ℝ) := Nat.cast_pos.mpr ha'
  let h : ℝ := 1 / (32 * (a : ℝ) * (a' : ℝ) * R₀)
  refine ⟨a, a', h, le_rfl, le_rfl, ha, ha', by positivity, ?_⟩
  have hval : 4 * (a : ℝ) * (a' : ℝ) * R₀ * h = 1 / 8 := by
    dsimp only [h]
    field_simp [ha_pos.ne', ha'_pos.ne', hR₀.ne']
    norm_num
  rw [hval]
  norm_num

end LocalityAndColoring

/-!
## 6. Final Statement & Assembly of Lemma 1 (§2, Eqs. (4)–(6))
-/

/-!
## 6a. Modular Decomposition of `chart_net_gluing_step` (Steps 8.1–8.5, §3 pp. 9–10)
-/

section ChartNetGluingSteps

/-- Frozen Euclidean metric at center `c` in working coordinates `ξ = T(c) x`:
`frozenDist P c x y = ‖T(c) (x - y)‖₂`. -/
def frozenDist {n N : ℕ} (P : EuclideanSpace ℝ (Fin n) → PolarData n N)
    (c x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖WithLp.toLp 2 ((P c).T.mulVec (x.ofLp - y.ofLp))‖

/-- Single-segment auxiliary Finsler length `‖T(x) (y - x)‖₂` (§3, p. 9). -/
def auxSegLen {n N : ℕ} (P : EuclideanSpace ℝ (Fin n) → PolarData n N)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max ‖WithLp.toLp 2 ((P x).T.mulVec (y.ofLp - x.ofLp))‖
      ‖WithLp.toLp 2 ((P y).T.mulVec (y.ofLp - x.ofLp))‖

/-- Auxiliary Finsler distance `d_T(x, y)` on `Ω` defined as the infimum of polygonal
path lengths `∑ i, ‖T(γ i) (γ (i + 1) - γ i)‖₂` over finite polygonal chains in `Ω`
connecting `x` to `y` (§3, p. 9). -/
def auxDist {n N : ℕ} (P : EuclideanSpace ℝ (Fin n) → PolarData n N)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf {L : ℝ | ∃ (k : ℕ) (γ : Fin (k + 1) → EuclideanSpace ℝ (Fin n)),
    γ 0 = x ∧ γ (Fin.last k) = y ∧ (∀ i, γ i ∈ Ω) ∧
    L = ∑ i : Fin k, auxSegLen P (γ i.castSucc) (γ i.succ)}

/-- Uniqueness of symmetric positive-semidefinite square root (`A² = B² → A = B`). -/
private lemma psd_sqrt_unique {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hAs : Aᵀ = A) (hBs : Bᵀ = B)
    (hAp : ∀ v : Fin n → ℝ, 0 ≤ dotProduct v (A.mulVec v))
    (hBp : ∀ v : Fin n → ℝ, 0 ≤ dotProduct v (B.mulVec v))
    (hsq : A * A = B * B) : A = B := by
  have hH : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hBs
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let μ : Fin n → ℝ := hH.eigenvalues
  have hU_left : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hU_right : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hB_spec : B = U * diagonal μ * Uᵀ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [U, μ, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Function.comp_def] using this
  have hAU_eq_BU : A * U = B * U := by
    have hcol : ∀ i : Fin n, A.mulVec (U.mulVec (Pi.single i 1)) =
        B.mulVec (U.mulVec (Pi.single i 1)) := by
      intro i
      let e : Fin n → ℝ := U.mulVec (Pi.single i 1)
      have hUTe : Uᵀ.mulVec e = Pi.single i 1 := by
        dsimp only [e]; rw [Matrix.mulVec_mulVec, hU_left, Matrix.one_mulVec]
      have hBe : B.mulVec e = μ i • e := by
        rw [hB_spec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUTe]
        have hdiag : (diagonal μ).mulVec (Pi.single i 1) = μ i • Pi.single i 1 := by
          ext j; by_cases h : j = i <;> simp [h, Matrix.mulVec_diagonal, Pi.single_apply]
        rw [hdiag, Matrix.mulVec_smul]
      have he_norm : dotProduct e e = 1 := by
        have h1 : dotProduct e e = dotProduct (Uᵀ.mulVec e) (Uᵀ.mulVec e) := by
          symm
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
            Matrix.mulVec_mulVec, hU_right, Matrix.one_mulVec]
        rw [h1, hUTe]; simp
      have hμ_nn : 0 ≤ μ i := by
        have h := hBp e
        rw [hBe, dotProduct_smul, smul_eq_mul, he_norm, mul_one] at h
        exact h
      have hAAe : A.mulVec (A.mulVec e) = (μ i * μ i) • e := by
        rw [Matrix.mulVec_mulVec, hsq, ← Matrix.mulVec_mulVec, hBe, Matrix.mulVec_smul, hBe,
          smul_smul]
      rcases eq_or_lt_of_le hμ_nn with hμ0 | hμpos
      · rw [← hμ0] at hAAe hBe
        simp only [mul_zero, zero_smul] at hAAe hBe
        have hdot0 : dotProduct (A.mulVec e) (A.mulVec e) = 0 := by
          have h1 : dotProduct (A.mulVec e) (A.mulVec e) = dotProduct e (A.mulVec (A.mulVec e)) := by
            symm
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAs]
          rw [h1, hAAe, dotProduct_zero]
        have hAe0 : A.mulVec e = 0 := by
          ext j
          have hle : (A.mulVec e j) ^ 2 ≤ ∑ k : Fin n, (A.mulVec e k) ^ 2 :=
            Finset.single_le_sum (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
          have hsum : ∑ k : Fin n, (A.mulVec e k) ^ 2 = 0 := by
            simpa [dotProduct, sq] using hdot0
          exact sq_eq_zero_iff.mp (le_antisymm (hle.trans hsum.le) (sq_nonneg _))
        rw [hAe0, hBe]
      · let w : Fin n → ℝ := A.mulVec e - μ i • e
        have hAw : A.mulVec w + μ i • w = 0 := by
          dsimp only [w]
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAAe, smul_sub, smul_smul]
          abel
        have hdot0 : dotProduct w (A.mulVec w) + μ i * dotProduct w w = 0 := by
          have h := congrArg (dotProduct w) hAw
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero] at h
          exact h
        have hww0 : dotProduct w w = 0 := by
          have h1 := hAp w
          have h2 : 0 ≤ dotProduct w w := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
          nlinarith
        have hw0 : w = 0 := by
          ext j
          have hle : (w j) ^ 2 ≤ ∑ k : Fin n, (w k) ^ 2 :=
            Finset.single_le_sum (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
          have hsum : ∑ k : Fin n, (w k) ^ 2 = 0 := by
            simpa [dotProduct, sq] using hww0
          exact sq_eq_zero_iff.mp (le_antisymm (hle.trans hsum.le) (sq_nonneg _))
        rw [hBe]
        exact sub_eq_zero.mp hw0
    ext r c
    have h := hcol c
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
    have hr := congrFun h r
    simpa [Matrix.mulVec_single] using hr
  calc A = A * (U * Uᵀ) := by rw [hU_right, Matrix.mul_one]
    _ = (A * U) * Uᵀ := by rw [Matrix.mul_assoc]
    _ = (B * U) * Uᵀ := by rw [hAU_eq_BU]
    _ = B * (U * Uᵀ) := by rw [Matrix.mul_assoc]
    _ = B := by rw [hU_right, Matrix.mul_one]

/-- Continuity of a bounded symmetric PSD matrix field from continuity of its square `f x * f x`. -/
private lemma psd_sqrt_continuousOn {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hsymm : ∀ x ∈ Ω, (f x)ᵀ = f x)
    (hpsd : ∀ x ∈ Ω, ∀ v : Fin n → ℝ, 0 ≤ dotProduct v ((f x).mulVec v))
    (M : ℝ) (hbound : ∀ x ∈ Ω, ∀ i j, |f x i j| ≤ M)
    (hsq_cont : ContinuousOn (fun x ↦ f x * f x) Ω) :
    ContinuousOn f Ω := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  intro x₀ hx₀
  suffices hcont_at : ContinuousAt (fun x ↦ f x i j) x₀ from hcont_at.continuousWithinAt
  by_contra hnot
  rw [Metric.continuousAt_iff] at hnot
  push_neg at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hex_pt : ∀ k : ℕ, ∃ x, dist x x₀ < 1 / ((k : ℝ) + 1) ∧ ε ≤ dist (f x i j) (f x₀ i j) :=
    fun k ↦ hbad (1 / ((k : ℝ) + 1)) (by positivity)
  let u : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (hex_pt k).choose
  have hu_dist : ∀ k, dist (u k) x₀ < 1 / ((k : ℝ) + 1) := fun k ↦ (hex_pt k).choose_spec.1
  have hu_fdist : ∀ k, ε ≤ dist (f (u k) i j) (f x₀ i j) := fun k ↦ (hex_pt k).choose_spec.2
  have hu : Filter.Tendsto u Filter.atTop (nhds x₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
    refine ⟨N₀, fun k hk ↦ lt_trans (hu_dist k) ?_⟩
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    have hk' : (N₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have h1 : 1 / δ < (k : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hδ] at h1
    linarith
  let box : Set (Matrix (Fin n) (Fin n) ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-M) M
  have hbox_comp : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hev_Ω : ∀ᶠ k in Filter.atTop, u k ∈ Ω := hu.eventually (hΩ.mem_nhds hx₀)
  have hsq_tend : Filter.Tendsto (fun k ↦ f (u k) * f (u k)) Filter.atTop (nhds (f x₀ * f x₀)) :=
    (hsq_cont.continuousAt (hΩ.mem_nhds hx₀)).tendsto.comp hu
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hev_Ω
  let φ : ℕ → ℕ := fun k ↦ k + K₀
  have hφ_strict : StrictMono φ := fun _ _ h ↦ Nat.add_lt_add_right h K₀
  have hφ_Ω : ∀ k, u (φ k) ∈ Ω := fun k ↦ hK₀ (k + K₀) (Nat.le_add_left K₀ k)
  have hφ_dist : ∀ k, ε ≤ dist (f (u (φ k)) i j) (f x₀ i j) := fun k ↦ hu_fdist (φ k)
  have hφ_box : ∀ k, f (u (φ k)) ∈ box := fun k i _ j _ ↦
    abs_le.mp (hbound (u (φ k)) (hφ_Ω k) i j)
  let : FirstCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin n → Fin n → ℝ))
  obtain ⟨L, _, ψ, hψ_strict, hψ_tend⟩ := hbox_comp.tendsto_subseq hφ_box
  have hψ_entry : ∀ a b : Fin n,
      Filter.Tendsto (fun k ↦ f (u (φ (ψ k))) a b) Filter.atTop (nhds (L a b)) := fun a b ↦
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hψ_tend) a)) b
  have hL_symm : Lᵀ = L := by
    ext a b
    have h1 := hψ_entry b a
    have h2 := hψ_entry a b
    have heq : (fun k ↦ f (u (φ (ψ k))) b a) = fun k ↦ f (u (φ (ψ k))) a b := funext fun k ↦ by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (hsymm (u (φ (ψ k))) (hφ_Ω (ψ k))) a) b
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hL_psd : ∀ v : Fin n → ℝ, 0 ≤ dotProduct v (L.mulVec v) := by
    intro v
    have hrow_tend : ∀ a : Fin n, Filter.Tendsto (fun k ↦ (f (u (φ (ψ k)))).mulVec v a)
        Filter.atTop (nhds (L.mulVec v a)) := fun a ↦ by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simp) fun b t hb iht ↦ ?_
      simp only [Finset.sum_insert hb]
      exact ((hψ_entry a b).mul tendsto_const_nhds).add iht
    have hq_tend : Filter.Tendsto (fun k ↦ dotProduct v ((f (u (φ (ψ k)))).mulVec v))
        Filter.atTop (nhds (dotProduct v (L.mulVec v))) := by
      simp only [dotProduct]
      refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simp) fun a s ha ih ↦ ?_
      simp only [Finset.sum_insert ha]
      exact (tendsto_const_nhds.mul (hrow_tend a)).add ih
    exact ge_of_tendsto hq_tend
      (Filter.Eventually.of_forall fun k ↦ hpsd (u (φ (ψ k))) (hφ_Ω (ψ k)) v)
  have hL_sq : L * L = f x₀ * f x₀ := by
    have h2 : Filter.Tendsto (fun k ↦ f (u (φ (ψ k))) * f (u (φ (ψ k)))) Filter.atTop
        (nhds (f x₀ * f x₀)) :=
      hsq_tend.comp (hφ_strict.tendsto_atTop.comp hψ_strict.tendsto_atTop)
    ext a b
    have h1 : Filter.Tendsto (fun k ↦ (f (u (φ (ψ k))) * f (u (φ (ψ k)))) a b) Filter.atTop
        (nhds ((L * L) a b)) := by
      simp only [Matrix.mul_apply]
      refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simpa using tendsto_const_nhds)
        fun r s hr ih ↦ ?_
      simp only [Finset.sum_insert hr]
      exact ((hψ_entry a r).mul (hψ_entry r b)).add ih
    exact tendsto_nhds_unique h1 ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp h2) a)) b)
  have hL_eq : L = f x₀ :=
    psd_sqrt_unique L (f x₀) hL_symm (hsymm x₀ hx₀) hL_psd (hpsd x₀ hx₀) hL_sq
  have hψ_ij : Filter.Tendsto (fun k ↦ f (u (φ (ψ k))) i j) Filter.atTop (nhds (f x₀ i j)) := by
    simpa [hL_eq] using hψ_entry i j
  have hclose := Metric.tendsto_atTop.mp hψ_ij ε hε
  obtain ⟨k, hk⟩ := hclose
  exact not_lt_of_ge (hφ_dist (ψ k)) (hk k le_rfl)

/-- Continuity of `x ↦ (P x).T` on `Ω` deduced from `ContDiffOn ℝ 2 F Ω` and `dF = J S`. -/
private lemma polarData_T_continuousOn {n N : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (hF : ContDiffOn ℝ 2 F Ω)
    (P : EuclideanSpace ℝ (Fin n) → PolarData n N)
    (hPF : ∀ x ∈ Ω, ∀ v : Fin n → ℝ,
      (fderiv ℝ F x (WithLp.toLp 2 v)).ofLp = ((P x).J * (P x).S).mulVec v)
    (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀)
    (hPT : ∀ x ∈ Ω, ∀ v : Fin n → ℝ,
      dotProduct ((P x).T.mulVec v) ((P x).T.mulVec v) ≤ τ₀ ^ 2 * dotProduct v v) :
    ContinuousOn (fun x ↦ (P x).T) Ω := by
  have hfderiv_cont : ContinuousOn (fderiv ℝ F) Ω :=
    hF.continuousOn_fderiv_of_isOpen hΩ (by norm_num)
  let D : EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin n) ℝ :=
    fun x r c ↦ (fderiv ℝ F x (EuclideanSpace.single c 1)).ofLp r
  have hD_cont : ContinuousOn D Ω := by
    refine continuousOn_pi.mpr fun r ↦ continuousOn_pi.mpr fun c ↦ ?_
    have h1 : ContinuousOn (fun x ↦ fderiv ℝ F x (EuclideanSpace.single c 1)) Ω :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N))
        (EuclideanSpace.single c 1)).continuous.comp_continuousOn hfderiv_cont
    exact (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) r).comp_continuousOn h1
  have hD_eq : ∀ x ∈ Ω, D x = (P x).J * (P x).S := by
    intro x hx
    ext r c
    have hv := hPF x hx (Pi.single c 1)
    have hsing : (WithLp.toLp 2 (Pi.single c (1 : ℝ)) : EuclideanSpace ℝ (Fin n)) =
        EuclideanSpace.single c 1 := by
      ext i; simp [EuclideanSpace.single, Pi.single_apply]
    rw [hsing] at hv
    have hr := congrFun hv r
    simpa [D, Matrix.mulVec_single] using hr
  have hSsq_cont : ContinuousOn (fun x ↦ (P x).S * (P x).S) Ω := by
    have h1 : ContinuousOn (fun x ↦ (D x)ᵀ * D x) Ω := by
      refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.induction_on (Finset.univ : Finset (Fin N)) (by simpa using continuousOn_const)
        fun r s hr ih ↦ ?_
      simp only [Finset.sum_insert hr]
      exact (((continuousOn_pi.mp ((continuousOn_pi.mp hD_cont) r)) i).mul
        ((continuousOn_pi.mp ((continuousOn_pi.mp hD_cont) r)) j)).add ih
    refine h1.congr fun x hx ↦ ?_
    dsimp only
    rw [hD_eq x hx, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (P x).Jᵀ,
      (P x).hJ, Matrix.one_mul, (P x).hS_symm]
  have hS_bound : ∀ x ∈ Ω, ∀ i j, |(P x).S i j| ≤ 1 := by
    intro x _ i j
    have hsh := (P x).hS_short (Pi.single j 1) (by intro h0; have := congrFun h0 j; simp at this)
    have hdot1 : dotProduct (Pi.single j (1 : ℝ)) (Pi.single j 1) = 1 := by simp
    have hcol : (P x).S.mulVec (Pi.single j 1) = fun r ↦ (P x).S r j := by
      ext r; simp [Matrix.mulVec_single]
    rw [hdot1, hcol] at hsh
    have hle : ((P x).S i j) ^ 2 ≤ ∑ r : Fin n, ((P x).S r j) ^ 2 :=
      Finset.single_le_sum (f := fun r ↦ ((P x).S r j) ^ 2) (fun r _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hlt : ((P x).S i j) ^ 2 ≤ 1 := by
      have hsum : ∑ r : Fin n, ((P x).S r j) ^ 2 < 1 := by simpa [dotProduct, sq] using hsh
      linarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith) (by norm_num))
  have hS_psd : ∀ x ∈ Ω, ∀ v : Fin n → ℝ, 0 ≤ dotProduct v ((P x).S.mulVec v) := by
    intro x _ v
    by_cases hv : v = 0
    · simp [hv]
    · exact ((P x).hS_pos v hv).le
  have hS_cont : ContinuousOn (fun x ↦ (P x).S) Ω :=
    psd_sqrt_continuousOn Ω hΩ (fun x ↦ (P x).S) (fun x _ ↦ (P x).hS_symm) hS_psd 1 hS_bound hSsq_cont
  have h1S_unit : ∀ x ∈ Ω, IsUnit (1 + (P x).S) := by
    intro x _
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv
    by_contra hne
    have hsub : (1 + (P x).S).mulVec (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have hpos := (P x).hS_pos (u - v) (sub_ne_zero.mpr hne)
    have hdot : dotProduct (u - v) ((1 + (P x).S).mulVec (u - v)) = 0 := by rw [hsub, dotProduct_zero]
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add] at hdot
    have hnn : 0 ≤ dotProduct (u - v) (u - v) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    linarith
  have h1S_inv_cont : ContinuousOn (fun x ↦ (1 + (P x).S)⁻¹) Ω := by
    have h1S_cont : ContinuousOn (fun x ↦ (1 : Matrix (Fin n) (Fin n) ℝ) + (P x).S) Ω :=
      continuousOn_const.add hS_cont
    have hdet_cont : ContinuousOn (fun x ↦ (1 + (P x).S).det) Ω :=
      continuous_id.matrix_det.comp_continuousOn h1S_cont
    have hdet_ne : ∀ x ∈ Ω, (1 + (P x).S).det ≠ 0 := fun x hx ↦
      ((Matrix.isUnit_iff_isUnit_det _).mp (h1S_unit x hx)).ne_zero
    have hadj_cont : ContinuousOn (fun x ↦ (1 + (P x).S).adjugate) Ω := by
      refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
      let M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun x ↦
        Matrix.of fun r c ↦ if r = j then (Pi.single i (1 : ℝ) : Fin n → ℝ) c else (1 + (P x).S) r c
      have heq : (fun x ↦ (1 + (P x).S).adjugate i j) = fun x ↦ (M x).det := by
        funext x
        rw [Matrix.adjugate_apply]
        congr 1
        ext r c
        by_cases hr : r = j
        · subst hr; simp [M]
        · simp [M, hr]
      rw [heq]
      refine continuous_id.matrix_det.comp_continuousOn ?_
      refine continuousOn_pi.mpr fun r ↦ continuousOn_pi.mpr fun c ↦ ?_
      by_cases hr : r = j
      · simp only [M, Matrix.of_apply, hr, ↓reduceIte]; exact continuousOn_const
      · simp only [M, Matrix.of_apply, hr, ↓reduceIte]
        exact (continuousOn_pi.mp ((continuousOn_pi.mp h1S_cont) r)) c
    have hinv_eq : ∀ x ∈ Ω, (1 + (P x).S)⁻¹ = ((1 + (P x).S).det)⁻¹ • (1 + (P x).S).adjugate := by
      intro x hx
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    refine (ContinuousOn.smul (hdet_cont.inv₀ hdet_ne) hadj_cont).congr fun x hx ↦ hinv_eq x hx
  have hTsq_cont : ContinuousOn (fun x ↦ (P x).T * (P x).T) Ω := by
    have h1 : ContinuousOn (fun x ↦ (2 : ℝ) • (((1 : Matrix (Fin n) (Fin n) ℝ) - (P x).S) *
        (1 + (P x).S)⁻¹)) Ω := by
      have hsub : ContinuousOn (fun x ↦ (1 : Matrix (Fin n) (Fin n) ℝ) - (P x).S) Ω :=
        continuousOn_const.sub hS_cont
      have hmul : ContinuousOn (fun x ↦ ((1 : Matrix (Fin n) (Fin n) ℝ) - (P x).S) *
          (1 + (P x).S)⁻¹) Ω := by
        refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
        simp only [Matrix.mul_apply]
        refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simpa using continuousOn_const)
          fun a s ha ih ↦ ?_
        simp only [Finset.sum_insert ha]
        exact (((continuousOn_pi.mp ((continuousOn_pi.mp hsub) i)) a).mul
          ((continuousOn_pi.mp ((continuousOn_pi.mp h1S_inv_cont) a)) j)).add ih
      exact hmul.const_smul (2 : ℝ)
    exact h1.congr fun x _ ↦ (P x).hT_sq
  have hT_bound : ∀ x ∈ Ω, ∀ i j, |(P x).T i j| ≤ τ₀ := by
    intro x hx i j
    have hb := hPT x hx (Pi.single j 1)
    have hdot1 : dotProduct (Pi.single j (1 : ℝ)) (Pi.single j 1) = 1 := by simp
    have hcol : (P x).T.mulVec (Pi.single j 1) = fun r ↦ (P x).T r j := by
      ext r; simp [Matrix.mulVec_single]
    rw [hdot1, mul_one, hcol] at hb
    have hle : ((P x).T i j) ^ 2 ≤ ∑ r : Fin n, ((P x).T r j) ^ 2 :=
      Finset.single_le_sum (f := fun r ↦ ((P x).T r j) ^ 2) (fun r _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hsum : ∑ r : Fin n, ((P x).T r j) ^ 2 ≤ τ₀ ^ 2 := by simpa [dotProduct, sq] using hb
    exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith) hτ₀)
  have hT_psd : ∀ x ∈ Ω, ∀ v : Fin n → ℝ, 0 ≤ dotProduct v ((P x).T.mulVec v) := by
    intro x _ v
    by_cases hv : v = 0
    · simp [hv]
    · exact ((P x).hT_pos v hv).le
  exact psd_sqrt_continuousOn Ω hΩ (fun x ↦ (P x).T) (fun x _ ↦ (P x).hT_symm) hT_psd τ₀ hT_bound hTsq_cont

/-- **Step 8.1 (§3, p. 9, "Карты")**: Auxiliary Finsler metric `|T(x) dx|` and its
uniform `(1 + o(1))` comparison with the frozen Euclidean metric `|T_c (x - y)|` as `ρ → 0`.
Proved in full with ZERO `sorry`s! -/
theorem step8_1_auxiliary_finsler_comparison {n N : ℕ}
    (K Ω : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (hF : ContDiffOn ℝ 2 F Ω)
    (P : EuclideanSpace ℝ (Fin n) → PolarData n N)
    (hPF : ∀ x ∈ Ω, ∀ v : Fin n → ℝ,
      (fderiv ℝ F x (WithLp.toLp 2 v)).ofLp = ((P x).J * (P x).S).mulVec v)
    (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀)
    (hPT : ∀ x ∈ Ω, ∀ v : Fin n → ℝ,
      dotProduct ((P x).T.mulVec v) ((P x).T.mulVec v) ≤ τ₀ ^ 2 * dotProduct v v) :
    ContinuousOn (fun x ↦ (P x).T) Ω ∧
    ∃ (K₁ : Set (EuclideanSpace ℝ (Fin n))) (l_min l_max : ℝ),
      IsCompact K₁ ∧ K ⊆ interior K₁ ∧ K₁ ⊆ Ω ∧
      0 < l_min ∧ l_min ≤ l_max ∧
      (∀ x ∈ K₁, ∀ v : Fin n → ℝ,
        l_min * ‖WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 2 ((P x).T.mulVec v)‖ ∧
        ‖WithLp.toLp 2 ((P x).T.mulVec v)‖ ≤ l_max * ‖WithLp.toLp 2 v‖) ∧
      (∀ (R δ : ℝ), 0 < R → 0 < δ → δ < 1 →
        ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
          ∀ (ρ : ℝ), 0 < ρ → ρ ≤ ρ₀ →
            ∀ c ∈ K₁,
              (∀ x y : EuclideanSpace ℝ (Fin n),
                frozenDist P c x c ≤ R * ρ → frozenDist P c y c ≤ R * ρ →
                x ∈ Ω ∧ y ∈ Ω ∧
                (1 - δ) * frozenDist P c x y ≤ auxDist P Ω x y ∧
                auxDist P Ω x y ≤ (1 + δ) * frozenDist P c x y) ∧
              (∀ x ∈ Ω, auxDist P Ω c x < (1 - δ) * R * ρ → frozenDist P c x c ≤ R * ρ)) := by
  have hT_cont : ContinuousOn (fun x ↦ (P x).T) Ω :=
    polarData_T_continuousOn Ω hΩ F hF P hPF τ₀ hτ₀ hPT
  refine ⟨hT_cont, ?_⟩
  -- Handle `K = ∅` immediately.
  by_cases hKne : K.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    refine ⟨∅, 1, 1, isCompact_empty, by simp, Set.empty_subset _, zero_lt_one, le_rfl,
      fun _ h ↦ False.elim h, fun _ _ _ _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ _ hc ↦ False.elim hc⟩⟩
  -- Construct padded compact neighborhoods `K ⊆ interior K₁ ⊆ K₁ ⊆ K₂ ⊆ Ω`.
  obtain ⟨δ_Ω, hδ_Ω_pos, hcthick_sub⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  let K₁ : Set (EuclideanSpace ℝ (Fin n)) := Metric.cthickening (δ_Ω / 4) K
  let K₂ : Set (EuclideanSpace ℝ (Fin n)) := Metric.cthickening (δ_Ω / 2) K
  have hK₂_sub : K₂ ⊆ Ω := (Metric.cthickening_mono (by linarith) K).trans hcthick_sub
  have hK₁_sub_K₂ : K₁ ⊆ K₂ := Metric.cthickening_mono (by linarith) K
  have hK₁_sub : K₁ ⊆ Ω := hK₁_sub_K₂.trans hK₂_sub
  have hK₁_comp : IsCompact K₁ :=
    isCompact_iff_isClosed_bounded.mpr ⟨Metric.isClosed_cthickening, hK.isBounded.cthickening⟩
  have hK₂_comp : IsCompact K₂ :=
    isCompact_iff_isClosed_bounded.mpr ⟨Metric.isClosed_cthickening, hK.isBounded.cthickening⟩
  have hK_int : K ⊆ interior K₁ :=
    (Metric.self_subset_thickening (by positivity) K).trans
      (interior_maximal (Metric.thickening_subset_cthickening _ _) Metric.isOpen_thickening)
  -- Helper: any point within distance `≤ δ_Ω / 4` of `c ∈ K₁` belongs to `K₂ ⊆ Ω`.
  have hball_in_K₂ : ∀ c ∈ K₁, ∀ z : EuclideanSpace ℝ (Fin n), dist z c ≤ δ_Ω / 4 → z ∈ K₂ := by
    intro c hc z hzc
    rw [Metric.mem_cthickening_iff] at hc ⊢
    calc Metric.infEDist z K ≤ edist z c + Metric.infEDist c K := Metric.infEDist_le_edist_add_infEDist
      _ ≤ ENNReal.ofReal (δ_Ω / 4) + ENNReal.ofReal (δ_Ω / 4) := by
          refine add_le_add ?_ hc
          rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hzc
      _ = ENNReal.ofReal (δ_Ω / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  -- Uniform lower and upper stretching bounds `0 < l_min ≤ l_max` on `K₂`.
  have hT_K₂_cont : ContinuousOn (fun x ↦ (P x).T) K₂ := hT_cont.mono hK₂_sub
  let stretch : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p ↦ ‖WithLp.toLp 2 ((P p.1).T.mulVec p.2.ofLp)‖
  have hstretch_cont : ContinuousOn stretch (K₂ ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    have hmul : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        WithLp.toLp 2 ((P p.1).T.mulVec p.2.ofLp))
        (K₂ ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp_continuousOn ?_
      refine continuousOn_pi.mpr fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simpa using continuousOn_const)
        fun j s hj ih ↦ ?_
      simp only [Finset.sum_insert hj]
      have h1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (P p.1).T i j) (K₂ ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
        ((continuousOn_pi.mp ((continuousOn_pi.mp hT_K₂_cont) i)) j).comp
          continuous_fst.continuousOn (fun _ hp ↦ hp.1)
      have h2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          p.2.ofLp j) (K₂ ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
        (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp_continuousOn
          continuous_snd.continuousOn
      exact (h1.mul h2).add ih
    exact continuous_norm.comp_continuousOn hmul
  have hex_bounds : ∃ l_min l_max : ℝ, 0 < l_min ∧ l_min ≤ l_max ∧
      ∀ x ∈ K₂, ∀ v : Fin n → ℝ,
        l_min * ‖WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 2 ((P x).T.mulVec v)‖ ∧
        ‖WithLp.toLp 2 ((P x).T.mulVec v)‖ ≤ l_max * ‖WithLp.toLp 2 v‖ := by
    by_cases hn : n = 0
    · subst hn
      refine ⟨1, 1, zero_lt_one, le_rfl, fun x _ v ↦ ?_⟩
      have hv0 : v = 0 := Subsingleton.elim _ _
      simp [hv0]
    · have hsph_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty := by
        let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
        refine ⟨EuclideanSpace.single i₀ 1, ?_⟩
        simp [Metric.mem_sphere]
      have hK₂_ne : K₂.Nonempty := hKne.mono (hK_int.trans (interior_subset.trans hK₁_sub_K₂))
      have hprod_comp : IsCompact (K₂ ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
        hK₂_comp.prod (isCompact_sphere _ _)
      obtain ⟨p_min, hp_min_mem, hp_min⟩ :=
        hprod_comp.exists_isMinOn (hK₂_ne.prod hsph_ne) hstretch_cont
      obtain ⟨p_max, hp_max_mem, hp_max⟩ :=
        hprod_comp.exists_isMaxOn (hK₂_ne.prod hsph_ne) hstretch_cont
      have hmin_pos : 0 < stretch p_min := by
        dsimp only [stretch]
        rw [norm_pos_iff]
        intro h0
        have hv_ne : p_min.2.ofLp ≠ 0 := by
          intro hv0
          have h1 : ‖p_min.2‖ = 1 := by simpa [Metric.mem_sphere] using hp_min_mem.2
          have hp20 : p_min.2 = 0 := by ext i; exact congrFun hv0 i
          rw [hp20, norm_zero] at h1; norm_num at h1
        have hTv0 : (P p_min.1).T.mulVec p_min.2.ofLp = 0 := by
          ext i; exact congrFun (congrArg WithLp.ofLp h0) i
        have hpos := (P p_min.1).hT_pos p_min.2.ofLp hv_ne
        rw [hTv0, dotProduct_zero] at hpos
        exact lt_irrefl 0 hpos
      have hmin_le_max : stretch p_min ≤ stretch p_max := hp_min hp_max_mem
      refine ⟨stretch p_min, stretch p_max, hmin_pos, hmin_le_max, fun x hx v ↦ ?_⟩
      by_cases hv : v = 0
      · simp [hv]
      · let e : EuclideanSpace ℝ (Fin n) := (‖WithLp.toLp 2 v‖⁻¹) • WithLp.toLp 2 v
        have hnv_pos : 0 < ‖WithLp.toLp 2 v‖ := by
          rw [norm_pos_iff]
          intro h0; exact hv (by ext i; exact congrFun (congrArg WithLp.ofLp h0) i)
        have he_sph : e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
          simp only [Metric.mem_sphere, dist_zero_right, e, norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ hnv_pos.ne'
        have hscale : ‖WithLp.toLp 2 ((P x).T.mulVec v)‖ =
            ‖WithLp.toLp 2 v‖ * stretch (x, e) := by
          have heq : WithLp.toLp 2 ((P x).T.mulVec v) =
              ‖WithLp.toLp 2 v‖ • WithLp.toLp 2 ((P x).T.mulVec e.ofLp) := by
            ext i
            simp only [e, WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
            field_simp [hnv_pos.ne']
          rw [heq, norm_smul, Real.norm_of_nonneg hnv_pos.le]
        have hlo : stretch p_min ≤ stretch (x, e) := hp_min ⟨hx, he_sph⟩
        have hhi : stretch (x, e) ≤ stretch p_max := hp_max ⟨hx, he_sph⟩
        rw [hscale]
        exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨l_min, l_max, hl_min_pos, hl_le, hK₂_stretch⟩ := hex_bounds
  refine ⟨K₁, l_min, l_max, hK₁_comp, hK_int, hK₁_sub, hl_min_pos, hl_le,
    fun x hx v ↦ hK₂_stretch x (hK₁_sub_K₂ hx) v, ?_⟩
  -- Prove the uniform `(1 + o(1))` Finsler comparison as `ρ → 0`.
  intro R δ hR hδ_pos hδ_lt
  -- Uniform continuity of each entry `x ↦ (P x).T i j` on compact `K₂`.
  let η_mat : ℝ := δ * l_min / ((n : ℝ) + 1)
  have hη_mat_pos : 0 < η_mat := by positivity
  have hex_r_uc : ∃ r_uc_raw : ℝ, 0 < r_uc_raw ∧
      ∀ z ∈ K₂, ∀ w ∈ K₂, dist z w < r_uc_raw →
        ∀ i j : Fin n, |(P z).T i j - (P w).T i j| < η_mat := by
    have hpair : ∀ p : Fin n × Fin n, ∃ r : ℝ, 0 < r ∧
        ∀ z ∈ K₂, ∀ w ∈ K₂, dist z w < r → |(P z).T p.1 p.2 - (P w).T p.1 p.2| < η_mat := by
      intro p
      have hcont_p : ContinuousOn (fun x ↦ (P x).T p.1 p.2) K₂ :=
        (continuousOn_pi.mp ((continuousOn_pi.mp hT_K₂_cont) p.1)) p.2
      have huc_p := Metric.uniformContinuousOn_iff.mp
        (hK₂_comp.uniformContinuousOn_of_continuous hcont_p) η_mat hη_mat_pos
      rcases huc_p with ⟨r, hr, hspec⟩
      exact ⟨r, hr, fun z hz w hw hzw ↦ by simpa [Real.dist_eq] using hspec z hz w hw hzw⟩
    choose r_fn hr_pos hr_spec using hpair
    by_cases hne_p : (Finset.univ : Finset (Fin n × Fin n)).Nonempty
    · refine ⟨(Finset.univ : Finset (Fin n × Fin n)).inf' hne_p r_fn, ?_, ?_⟩
      · rw [Finset.lt_inf'_iff]; intro p _; exact hr_pos p
      · intro z hz w hw hzw i j
        have hle : (Finset.univ : Finset (Fin n × Fin n)).inf' hne_p r_fn ≤ r_fn (i, j) :=
          Finset.inf'_le r_fn (Finset.mem_univ (i, j))
        exact hr_spec (i, j) z hz w hw (lt_of_lt_of_le hzw hle)
    · refine ⟨1, zero_lt_one, fun _ _ _ _ _ i j ↦ ?_⟩
      exact False.elim (hne_p ⟨(i, j), Finset.mem_univ _⟩)
  obtain ⟨r_uc_raw, hr_uc_raw, huc_spec⟩ := hex_r_uc
  let r_uc : ℝ := min (r_uc_raw / 2) (δ_Ω / 4)
  have hr_uc_pos : 0 < r_uc := lt_min (half_pos hr_uc_raw) (by positivity)
  -- Choose `ρ₀` so the "twice-as-wide" frozen ball of radius `(3 * R + 1) * ρ₀` sits inside
  -- Euclidean distance `r_uc` of `c`.
  let ρ₀ : ℝ := r_uc * l_min / (3 * R + 2)
  have hρ₀_pos : 0 < ρ₀ := by positivity
  refine ⟨ρ₀, hρ₀_pos, fun ρ hρ_pos hρ_le c hc ↦ ?_⟩
  -- Helper: any `z` with `frozenDist P c z c ≤ (3 * R + 1) * ρ` satisfies `dist z c ≤ r_uc` and `z ∈ K₂`.
  have hfrozen_to_euclid : ∀ z : EuclideanSpace ℝ (Fin n),
      frozenDist P c z c ≤ (3 * R + 1) * ρ → dist z c ≤ r_uc ∧ z ∈ K₂ := by
    intro z hz
    have hlow := (hK₂_stretch c (hK₁_sub_K₂ hc) (z.ofLp - c.ofLp)).1
    have hdist_eq : ‖WithLp.toLp 2 (z.ofLp - c.ofLp)‖ = dist z c := by
      rw [dist_eq_norm]; rfl
    rw [hdist_eq] at hlow
    have hdz : dist z c ≤ r_uc := by
      have h1 : l_min * dist z c ≤ (3 * R + 1) * ρ₀ := by
        have : (3 * R + 1) * ρ ≤ (3 * R + 1) * ρ₀ :=
          mul_le_mul_of_nonneg_left hρ_le (by positivity)
        exact hlow.trans (hz.trans this)
      have h2 : (3 * R + 1) * ρ₀ ≤ r_uc * l_min := by
        dsimp only [ρ₀]
        have hden : (0 : ℝ) < 3 * R + 2 := by positivity
        rw [mul_div_assoc', div_le_iff₀ hden]
        nlinarith
      nlinarith
    exact ⟨hdz, hball_in_K₂ c hc z (hdz.trans (min_le_right _ _))⟩
  -- Operator-norm perturbation bound: for `z ∈ K₂` with `dist z c ≤ r_uc`,
  -- `‖((P z).T - (P c).T) v‖₂ ≤ δ * ‖(P c).T v‖₂`.
  have hop_diff : ∀ z ∈ K₂, dist z c ≤ r_uc → ∀ v : Fin n → ℝ,
      ‖WithLp.toLp 2 (((P z).T - (P c).T).mulVec v)‖ ≤ δ * ‖WithLp.toLp 2 ((P c).T.mulVec v)‖ := by
    intro z hz hdz v
    have hlt_raw : dist z c < r_uc_raw := lt_of_le_of_lt (hdz.trans (min_le_left _ _)) (half_lt_self hr_uc_raw)
    have hentry : ∀ i j, |((P z).T - (P c).T) i j| ≤ η_mat := fun i j ↦
      (huc_spec z hz c (hK₁_sub_K₂ hc) hlt_raw i j).le
    have hfrob : ‖WithLp.toLp 2 (((P z).T - (P c).T).mulVec v)‖ ^ 2 ≤
        (δ * l_min) ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hrow : ∀ i : Fin n,
          ‖(((P z).T - (P c).T).mulVec v) i‖ ^ 2 ≤
          ((n : ℝ) * η_mat ^ 2) * ∑ j : Fin n, ‖v j‖ ^ 2 := by
        intro i
        simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
          (fun j ↦ ((P z).T - (P c).T) i j) v
        have hsum_le : ∑ j : Fin n, ((P z).T - (P c).T) i j ^ 2 ≤ (n : ℝ) * η_mat ^ 2 := by
          have h1 : ∑ j : Fin n, ((P z).T - (P c).T) i j ^ 2 ≤ ∑ _j : Fin n, η_mat ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ by
              have := hentry i j
              nlinarith [abs_nonneg (((P z).T - (P c).T) i j), sq_abs (((P z).T - (P c).T) i j)]
          simpa using h1
        exact hcs.trans (mul_le_mul_of_nonneg_right hsum_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have htot : ∑ i : Fin n, ‖(((P z).T - (P c).T).mulVec v) i‖ ^ 2 ≤
          ((n : ℝ) * ((n : ℝ) * η_mat ^ 2)) * ∑ j : Fin n, ‖v j‖ ^ 2 := by
        calc ∑ i : Fin n, ‖(((P z).T - (P c).T).mulVec v) i‖ ^ 2
            ≤ ∑ _i : Fin n, (((n : ℝ) * η_mat ^ 2) * ∑ j : Fin n, ‖v j‖ ^ 2) :=
              Finset.sum_le_sum fun i _ ↦ hrow i
          _ = ((n : ℝ) * ((n : ℝ) * η_mat ^ 2)) * ∑ j : Fin n, ‖v j‖ ^ 2 := by
              simp [mul_assoc]
      have hcoeff : (n : ℝ) * ((n : ℝ) * η_mat ^ 2) ≤ (δ * l_min) ^ 2 := by
        dsimp only [η_mat]
        have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_pow, ← mul_assoc, ← sq, mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hden)]
        have hn_le : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (δ * l_min)]
      exact htot.trans (mul_le_mul_of_nonneg_right hcoeff (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hnorm_le : ‖WithLp.toLp 2 (((P z).T - (P c).T).mulVec v)‖ ≤
        δ * l_min * ‖WithLp.toLp 2 v‖ := by
      have hnn1 : 0 ≤ ‖WithLp.toLp 2 (((P z).T - (P c).T).mulVec v)‖ := norm_nonneg _
      have hnn2 : 0 ≤ δ * l_min * ‖WithLp.toLp 2 v‖ := by positivity
      nlinarith [mul_pow (δ * l_min) ‖WithLp.toLp 2 v‖ 2]
    have hlow := (hK₂_stretch c (hK₁_sub_K₂ hc) v).1
    nlinarith
  have hseg_cmp : ∀ z ∈ K₂, dist z c ≤ r_uc → ∀ w : EuclideanSpace ℝ (Fin n),
      (1 - δ) * frozenDist P c z w ≤ auxSegLen P z w ∧
      (w ∈ K₂ → dist w c ≤ r_uc → auxSegLen P z w ≤ (1 + δ) * frozenDist P c z w) := by
    intro z hz hdz w
    have hdiff := hop_diff z hz hdz (w.ofLp - z.ofLp)
    have hneg : ‖WithLp.toLp 2 ((P c).T.mulVec (w.ofLp - z.ofLp))‖ = frozenDist P c z w := by
      unfold frozenDist
      have : WithLp.toLp 2 ((P c).T.mulVec (w.ofLp - z.ofLp)) =
          -(WithLp.toLp 2 ((P c).T.mulVec (z.ofLp - w.ofLp))) := by
        ext i; simp [Matrix.mulVec_sub]
      rw [this, norm_neg]
    have hsplit : WithLp.toLp 2 ((P z).T.mulVec (w.ofLp - z.ofLp)) =
        WithLp.toLp 2 ((P c).T.mulVec (w.ofLp - z.ofLp)) +
        WithLp.toLp 2 (((P z).T - (P c).T).mulVec (w.ofLp - z.ofLp)) := by
      ext i; simp [Matrix.sub_mulVec]
    constructor
    · have h1 := norm_sub_norm_le (WithLp.toLp 2 ((P c).T.mulVec (w.ofLp - z.ofLp)))
        (WithLp.toLp 2 ((P z).T.mulVec (w.ofLp - z.ofLp)))
      have h2 : WithLp.toLp 2 ((P c).T.mulVec (w.ofLp - z.ofLp)) -
          WithLp.toLp 2 ((P z).T.mulVec (w.ofLp - z.ofLp)) =
          -(WithLp.toLp 2 (((P z).T - (P c).T).mulVec (w.ofLp - z.ofLp))) := by
        rw [hsplit]; abel
      rw [h2, norm_neg] at h1
      dsimp only [auxSegLen]
      rw [hneg] at h1 hdiff
      exact le_max_of_le_left (by linarith)
    · intro hw hdw
      dsimp only [auxSegLen]
      refine max_le ?_ ?_
      · rw [hsplit]
        have h1 := norm_add_le (WithLp.toLp 2 ((P c).T.mulVec (w.ofLp - z.ofLp)))
          (WithLp.toLp 2 (((P z).T - (P c).T).mulVec (w.ofLp - z.ofLp)))
        rw [hneg] at h1 hdiff
        linarith
      · have hdiff_w := hop_diff w hw hdw (w.ofLp - z.ofLp)
        have hsplit_w : WithLp.toLp 2 ((P w).T.mulVec (w.ofLp - z.ofLp)) =
            WithLp.toLp 2 ((P c).T.mulVec (w.ofLp - z.ofLp)) +
            WithLp.toLp 2 (((P w).T - (P c).T).mulVec (w.ofLp - z.ofLp)) := by
          ext i; simp [Matrix.sub_mulVec]
        rw [hsplit_w]
        have h1 := norm_add_le (WithLp.toLp 2 ((P c).T.mulVec (w.ofLp - z.ofLp)))
          (WithLp.toLp 2 (((P w).T - (P c).T).mulVec (w.ofLp - z.ofLp)))
        rw [hneg] at h1 hdiff_w
        linarith
  -- Prefix triangle inequality for `frozenDist P c` along any polygonal path.
  have htri_prefix_gen : ∀ (k : ℕ) (γ : Fin (k + 1) → EuclideanSpace ℝ (Fin n))
      (m : ℕ) (hm : m ≤ k),
      frozenDist P c (γ 0) (γ ⟨m, Nat.lt_succ_of_le hm⟩) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < m),
        frozenDist P c (γ i.castSucc) (γ i.succ) := by
    intro k γ m
    induction m with
    | zero => intro _; simp [frozenDist]
    | succ m ih =>
      intro hm
      have hm' : m ≤ k := Nat.le_of_succ_le hm
      have hstep : frozenDist P c (γ 0) (γ ⟨m + 1, Nat.lt_succ_of_le hm⟩) ≤
          frozenDist P c (γ 0) (γ ⟨m, Nat.lt_succ_of_le hm'⟩) +
          frozenDist P c (γ ⟨m, Nat.lt_succ_of_le hm'⟩) (γ ⟨m + 1, Nat.lt_succ_of_le hm⟩) := by
        unfold frozenDist
        have heq : WithLp.toLp 2 ((P c).T.mulVec ((γ 0).ofLp - (γ ⟨m + 1, Nat.lt_succ_of_le hm⟩).ofLp)) =
            WithLp.toLp 2 ((P c).T.mulVec ((γ 0).ofLp - (γ ⟨m, Nat.lt_succ_of_le hm'⟩).ofLp)) +
            WithLp.toLp 2 ((P c).T.mulVec ((γ ⟨m, Nat.lt_succ_of_le hm'⟩).ofLp -
              (γ ⟨m + 1, Nat.lt_succ_of_le hm⟩).ofLp)) := by
          ext r; simp [Matrix.mulVec_sub]
        rw [heq]; exact norm_add_le _ _
      let im : Fin k := ⟨m, hm⟩
      have hfilt : Finset.univ.filter (fun i : Fin k ↦ i.val < m + 1) =
          insert im (Finset.univ.filter (fun i : Fin k ↦ i.val < m)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, im]; omega
      have hnotmem : im ∉ Finset.univ.filter (fun i : Fin k ↦ i.val < m) := by simp [im]
      rw [hfilt, Finset.sum_insert hnotmem]
      have hih := ih hm'
      have him : frozenDist P c (γ im.castSucc) (γ im.succ) =
          frozenDist P c (γ ⟨m, Nat.lt_succ_of_le hm'⟩) (γ ⟨m + 1, Nat.lt_succ_of_le hm⟩) := rfl
      rw [him]
      linarith
  constructor
  · intro x y hx_ball hy_ball
    have ⟨hdx, hxK₂⟩ := hfrozen_to_euclid x (hx_ball.trans (by nlinarith))
    have ⟨hdy, hyK₂⟩ := hfrozen_to_euclid y (hy_ball.trans (by nlinarith))
    have hxΩ : x ∈ Ω := hK₂_sub hxK₂
    have hyΩ : y ∈ Ω := hK₂_sub hyK₂
    -- Nonemptiness and lower bound of polygonal path set for `auxDist P Ω x y`.
    let S_paths : Set ℝ := {L : ℝ | ∃ (k : ℕ) (γ : Fin (k + 1) → EuclideanSpace ℝ (Fin n)),
      γ 0 = x ∧ γ (Fin.last k) = y ∧ (∀ i, γ i ∈ Ω) ∧
      L = ∑ i : Fin k, auxSegLen P (γ i.castSucc) (γ i.succ)}
    have h1seg_mem : auxSegLen P x y ∈ S_paths := by
      refine ⟨1, ![x, y], rfl, rfl, fun i ↦ ?_, by simp⟩
      fin_cases i
      · exact hxΩ
      · exact hyΩ
    have hS_bdd : BddBelow S_paths := ⟨0, by
      rintro L ⟨k, γ, -, -, -, rfl⟩
      exact Finset.sum_nonneg fun _ _ ↦ le_max_of_le_left (norm_nonneg _)⟩
    refine ⟨hxΩ, hyΩ, ?_, ?_⟩
    · -- Lower bound: `(1 - δ) * frozenDist P c x y ≤ auxDist P Ω x y`.
      apply le_csInf ⟨auxSegLen P x y, h1seg_mem⟩
      rintro L ⟨k, γ, hγ0, hγk, _, rfl⟩
      have htri_prefix := htri_prefix_gen k γ
      by_cases hstay : ∀ i : Fin (k + 1), frozenDist P c (γ i) c ≤ (3 * R + 1) * ρ
      · -- Case 1: entire path stays inside the `(3 R + 1) ρ` frozen ball.
        have hterm : ∀ i : Fin k, (1 - δ) * frozenDist P c (γ i.castSucc) (γ i.succ) ≤
            auxSegLen P (γ i.castSucc) (γ i.succ) := fun i ↦ by
          obtain ⟨hdi, hiK₂⟩ := hfrozen_to_euclid (γ i.castSucc) (hstay i.castSucc)
          exact (hseg_cmp (γ i.castSucc) hiK₂ hdi (γ i.succ)).1
        have hsum_le : (1 - δ) * ∑ i : Fin k, frozenDist P c (γ i.castSucc) (γ i.succ) ≤
            ∑ i : Fin k, auxSegLen P (γ i.castSucc) (γ i.succ) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hterm i
        have htri := htri_prefix k le_rfl
        have hfilt_all : Finset.univ.filter (fun i : Fin k ↦ i.val < k) = Finset.univ := by
          ext i; simp [i.isLt]
        rw [hfilt_all, hγ0] at htri
        have hlast : (⟨k, Nat.lt_succ_of_le le_rfl⟩ : Fin (k + 1)) = Fin.last k := rfl
        rw [hlast, hγk] at htri
        nlinarith
      · -- Case 2: some vertex exits the `(3 R + 1) ρ` frozen ball; take the first exit `j₀`.
        push_neg at hstay
        have hex_nat : ∃ m : ℕ, ∃ hm : m ≤ k, (3 * R + 1) * ρ < frozenDist P c (γ ⟨m, Nat.lt_succ_of_le hm⟩) c := by
          obtain ⟨i, hi⟩ := hstay
          exact ⟨i.val, Nat.le_of_lt_succ i.isLt, hi⟩
        let j₀ : ℕ := Nat.find hex_nat
        have hj₀_spec := Nat.find_spec hex_nat
        obtain ⟨hj₀_le, hj₀_gt⟩ := hj₀_spec
        have hpre_in : ∀ i : Fin k, i.val < j₀ → frozenDist P c (γ i.castSucc) c ≤ (3 * R + 1) * ρ := by
          intro i hi
          by_contra hgt
          push_neg at hgt
          exact Nat.find_min hex_nat hi ⟨Nat.le_of_lt i.isLt, hgt⟩
        have hsum_sub :
            (1 - δ) * ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < j₀),
                frozenDist P c (γ i.castSucc) (γ i.succ) ≤
            ∑ i : Fin k, auxSegLen P (γ i.castSucc) (γ i.succ) := by
          calc (1 - δ) * ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < j₀),
                frozenDist P c (γ i.castSucc) (γ i.succ)
              = ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < j₀),
                (1 - δ) * frozenDist P c (γ i.castSucc) (γ i.succ) := Finset.mul_sum _ _ _
            _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < j₀),
                auxSegLen P (γ i.castSucc) (γ i.succ) := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hi_lt : i.val < j₀ := (Finset.mem_filter.mp hi).2
                obtain ⟨hdi, hiK₂⟩ := hfrozen_to_euclid (γ i.castSucc) (hpre_in i hi_lt)
                exact (hseg_cmp (γ i.castSucc) hiK₂ hdi (γ i.succ)).1
            _ ≤ ∑ i : Fin k, auxSegLen P (γ i.castSucc) (γ i.succ) :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ le_max_of_le_left (norm_nonneg _)
        have htri := htri_prefix j₀ hj₀_le
        rw [hγ0] at htri
        -- `frozenDist P c x (γ j₀) ≥ frozenDist P c (γ j₀) c - frozenDist P c x c > (2 R + 1) ρ ≥ frozenDist P c x y`.
        have hdist_xy : frozenDist P c x y ≤ 2 * R * ρ := by
          have htri_xy : frozenDist P c x y ≤ frozenDist P c x c + frozenDist P c y c := by
            unfold frozenDist
            have heq : WithLp.toLp 2 ((P c).T.mulVec (x.ofLp - y.ofLp)) =
                WithLp.toLp 2 ((P c).T.mulVec (x.ofLp - c.ofLp)) -
                WithLp.toLp 2 ((P c).T.mulVec (y.ofLp - c.ofLp)) := by
              ext r; simp [Matrix.mulVec_sub]
            rw [heq]; exact norm_sub_le _ _
          linarith
        have hdist_exit : frozenDist P c (γ ⟨j₀, Nat.lt_succ_of_le hj₀_le⟩) c ≤
            frozenDist P c x (γ ⟨j₀, Nat.lt_succ_of_le hj₀_le⟩) + frozenDist P c x c := by
          unfold frozenDist
          have heq : WithLp.toLp 2 ((P c).T.mulVec ((γ ⟨j₀, Nat.lt_succ_of_le hj₀_le⟩).ofLp - c.ofLp)) =
              WithLp.toLp 2 ((P c).T.mulVec (x.ofLp - c.ofLp)) -
              WithLp.toLp 2 ((P c).T.mulVec (x.ofLp - (γ ⟨j₀, Nat.lt_succ_of_le hj₀_le⟩).ofLp)) := by
            ext r; simp [Matrix.mulVec_sub]
          rw [heq]; linarith [norm_sub_le (WithLp.toLp 2 ((P c).T.mulVec (x.ofLp - c.ofLp)))
            (WithLp.toLp 2 ((P c).T.mulVec (x.ofLp - (γ ⟨j₀, Nat.lt_succ_of_le hj₀_le⟩).ofLp)))]
        have hxy_le_exit : frozenDist P c x y ≤ frozenDist P c x (γ ⟨j₀, Nat.lt_succ_of_le hj₀_le⟩) := by
          linarith
        nlinarith
    · -- Upper bound: `auxDist P Ω x y ≤ (1 + δ) * frozenDist P c x y`.
      exact (csInf_le hS_bdd h1seg_mem).trans ((hseg_cmp x hxK₂ hdx y).2 hyK₂ hdy)
  · -- Reverse exit-ball bound: `auxDist P Ω c x < (1 - δ) * R * ρ → frozenDist P c x c ≤ R * ρ`.
    intro x hxΩ haux_lt
    by_contra hgt
    push_neg at hgt
    have hge : (1 - δ) * R * ρ ≤ auxDist P Ω c x := by
      have h1seg : auxSegLen P c x ∈ {L : ℝ | ∃ (k : ℕ) (γ : Fin (k + 1) → EuclideanSpace ℝ (Fin n)),
          γ 0 = c ∧ γ (Fin.last k) = x ∧ (∀ i, γ i ∈ Ω) ∧
          L = ∑ i : Fin k, auxSegLen P (γ i.castSucc) (γ i.succ)} := by
        refine ⟨1, ![c, x], rfl, rfl, fun i ↦ ?_, by simp⟩
        fin_cases i
        · exact hK₁_sub hc
        · exact hxΩ
      apply le_csInf ⟨auxSegLen P c x, h1seg⟩
      rintro L ⟨k, γ, hγ0, hγk, _, rfl⟩
      have hex_exit : ∃ j : ℕ, ∃ hj : j ≤ k, R * ρ < frozenDist P c (γ ⟨j, Nat.lt_succ_of_le hj⟩) c :=
        ⟨k, le_rfl, by
          have hlast : (⟨k, Nat.lt_succ_of_le le_rfl⟩ : Fin (k + 1)) = Fin.last k := rfl
          rw [hlast, hγk]; exact hgt⟩
      classical
      let j₀ : ℕ := Nat.find hex_exit
      obtain ⟨hj₀_le, hj₀_gt⟩ := Nat.find_spec hex_exit
      have hpre_in : ∀ i : Fin k, i.val < j₀ → frozenDist P c (γ i.castSucc) c ≤ (3 * R + 1) * ρ := by
        intro i hi
        have hnot : ¬ ∃ hle : i.val ≤ k, R * ρ < frozenDist P c (γ ⟨i.val, Nat.lt_succ_of_le hle⟩) c :=
          Nat.find_min hex_exit hi
        push_neg at hnot
        exact (hnot (Nat.le_of_lt i.isLt)).trans (by nlinarith)
      have hpart_le : (1 - δ) * ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < j₀),
            frozenDist P c (γ i.castSucc) (γ i.succ) ≤
          ∑ i : Fin k, auxSegLen P (γ i.castSucc) (γ i.succ) := by
        calc (1 - δ) * ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < j₀),
              frozenDist P c (γ i.castSucc) (γ i.succ)
            = ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < j₀),
              (1 - δ) * frozenDist P c (γ i.castSucc) (γ i.succ) := Finset.mul_sum _ _ _
          _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < j₀),
              auxSegLen P (γ i.castSucc) (γ i.succ) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hi_lt : i.val < j₀ := (Finset.mem_filter.mp hi).2
              obtain ⟨hdi, hiK₂⟩ := hfrozen_to_euclid (γ i.castSucc) (hpre_in i hi_lt)
              exact (hseg_cmp (γ i.castSucc) hiK₂ hdi (γ i.succ)).1
          _ ≤ ∑ i : Fin k, auxSegLen P (γ i.castSucc) (γ i.succ) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ le_max_of_le_left (norm_nonneg _)
      have htri := htri_prefix_gen k γ j₀ hj₀_le
      rw [hγ0] at htri
      have hsymm_f : frozenDist P c c (γ ⟨j₀, Nat.lt_succ_of_le hj₀_le⟩) =
          frozenDist P c (γ ⟨j₀, Nat.lt_succ_of_le hj₀_le⟩) c := by
        unfold frozenDist
        have heq : WithLp.toLp 2 ((P c).T.mulVec (c.ofLp - (γ ⟨j₀, Nat.lt_succ_of_le hj₀_le⟩).ofLp)) =
            -(WithLp.toLp 2 ((P c).T.mulVec ((γ ⟨j₀, Nat.lt_succ_of_le hj₀_le⟩).ofLp - c.ofLp))) := by
          ext r; simp [Matrix.mulVec_sub]
        rw [heq, norm_neg]
      rw [hsymm_f] at htri
      nlinarith
    linarith

/-- Triangle inequality for the polygonal Finsler metric `auxDist P Ω`:
`auxDist P Ω x z ≤ auxDist P Ω x y + auxDist P Ω y z` for `x, y, z ∈ Ω`. -/
private lemma auxDist_triangle {n N : ℕ}
    (P : EuclideanSpace ℝ (Fin n) → PolarData n N)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {x y z : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hy : y ∈ Ω) (hz : z ∈ Ω) :
    auxDist P Ω x z ≤ auxDist P Ω x y + auxDist P Ω y z := by
  let S (a b : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
    {L : ℝ | ∃ (k : ℕ) (γ : Fin (k + 1) → EuclideanSpace ℝ (Fin n)),
      γ 0 = a ∧ γ (Fin.last k) = b ∧ (∀ i, γ i ∈ Ω) ∧
      L = ∑ i : Fin k, auxSegLen P (γ i.castSucc) (γ i.succ)}
  have hne : ∀ a b, a ∈ Ω → b ∈ Ω → (S a b).Nonempty := fun a b ha hb ↦
    ⟨auxSegLen P a b, 1, ![a, b], rfl, rfl, fun i ↦ by fin_cases i <;> assumption, by simp⟩
  have hbdd : ∀ a b, BddBelow (S a b) := fun a b ↦
    ⟨0, by rintro L ⟨k, γ, -, -, -, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ le_max_of_le_left (norm_nonneg _)⟩
  have hadd : ∀ L₁ ∈ S x y, ∀ L₂ ∈ S y z, L₁ + L₂ ∈ S x z := by
    rintro L₁ ⟨k₁, γ₁, h10, h1k, h1Ω, rfl⟩ L₂ ⟨k₂, γ₂, h20, h2k, h2Ω, rfl⟩
    let γ : Fin (k₁ + k₂ + 1) → EuclideanSpace ℝ (Fin n) := fun i ↦
      if hi : i.val ≤ k₁ then γ₁ ⟨i.val, Nat.lt_succ_of_le hi⟩
      else γ₂ ⟨i.val - k₁, by omega⟩
    refine ⟨k₁ + k₂, γ, ?_, ?_, ?_, ?_⟩
    · simp only [γ, Fin.val_zero, Nat.zero_le, ↓reduceDIte]; exact h10
    · simp only [γ, Fin.val_last]
      by_cases hk2 : k₂ = 0
      · subst hk2; simp only [Nat.add_zero, le_rfl, ↓reduceDIte]
        have hlast1 : (⟨k₁, Nat.lt_succ_of_le le_rfl⟩ : Fin (k₁ + 1)) = Fin.last k₁ := rfl
        rw [hlast1, h1k, ← h20]; exact h2k
      · have hnot : ¬ k₁ + k₂ ≤ k₁ := by omega
        simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
        exact h2k
    · intro i; dsimp only [γ]; split_ifs with hi
      · exact h1Ω _
      · exact h2Ω _
    · rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : (Fin.castAdd k₂ i).castSucc.val ≤ k₁ := by simp
        have h2 : (Fin.castAdd k₂ i).succ.val ≤ k₁ := by simp
        simp only [γ, h1, h2, ↓reduceDIte]
        rfl
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h2 : ¬ (Fin.natAdd k₁ j).succ.val ≤ k₁ := by simp
        have hγ_succ : γ (Fin.natAdd k₁ j).succ = γ₂ j.succ := by
          simp only [γ, h2, ↓reduceDIte]
          congr 1; exact Fin.ext (by simp; omega)
        have hγ_cast : γ (Fin.natAdd k₁ j).castSucc = γ₂ j.castSucc := by
          by_cases hj0 : j.val = 0
          · have h1 : (Fin.natAdd k₁ j).castSucc.val ≤ k₁ := by simp [hj0]
            simp only [γ, h1, ↓reduceDIte]
            have heq1 : (⟨(Fin.natAdd k₁ j).castSucc.val, Nat.lt_succ_of_le h1⟩ : Fin (k₁ + 1)) = Fin.last k₁ :=
              Fin.ext (by simp [hj0])
            have heq2 : j.castSucc = 0 := Fin.ext (by simp [hj0])
            rw [heq1, h1k, heq2, h20]
          · have h1 : ¬ (Fin.natAdd k₁ j).castSucc.val ≤ k₁ := by simp; omega
            simp only [γ, h1, ↓reduceDIte]
            congr 1; exact Fin.ext (by simp)
        rw [hγ_cast, hγ_succ]
  have h1 : ∀ L₂ ∈ S y z, auxDist P Ω x z - L₂ ≤ auxDist P Ω x y := fun L₂ hL₂ ↦
    le_csInf (hne x y hx hy) fun L₁ hL₁ ↦ by
      have hle : auxDist P Ω x z ≤ L₁ + L₂ := csInf_le (hbdd x z) (hadd L₁ hL₁ L₂ hL₂)
      linarith
  have h2 : auxDist P Ω x z - auxDist P Ω x y ≤ auxDist P Ω y z :=
    le_csInf (hne y z hy hz) fun L₂ hL₂ ↦ by linarith [h1 L₂ hL₂]
  linarith

/-- Continuity of matrix multiplication (arbitrary compatible dimensions). -/
private lemma matrix_mul_continuousOn {n p q r : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin p) (Fin q) ℝ)
    (B : EuclideanSpace ℝ (Fin n) → Matrix (Fin q) (Fin r) ℝ)
    (hA : ContinuousOn A S) (hB : ContinuousOn B S) :
    ContinuousOn (fun x ↦ A x * B x) S := by
  refine continuousOn_pi.mpr fun a ↦ continuousOn_pi.mpr fun b ↦ ?_
  simp only [Matrix.mul_apply]
  suffices ∀ (s : Finset (Fin q)), ContinuousOn (fun x ↦ ∑ k ∈ s, A x a k * B x k b) S from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert k s hks ih =>
    refine ((((continuous_apply k).comp_continuousOn ((continuous_apply a).comp_continuousOn hA)).mul
        ((continuous_apply b).comp_continuousOn ((continuous_apply k).comp_continuousOn hB))).add ih).congr
      fun x _ ↦ by rw [Finset.sum_insert hks]; rfl

/-- Continuity of matrix determinant. -/
private lemma matrix_det_continuousOn {n j : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin j) (Fin j) ℝ)
    (hA : ContinuousOn A S) :
    ContinuousOn (fun x ↦ (A x).det) S := by
  have heq : (fun x ↦ (A x).det) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin j), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin j, A x (σ k) k := by
    funext x; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  have hprod : ∀ (σ : Equiv.Perm (Fin j)) (s : Finset (Fin j)),
      ContinuousOn (fun x ↦ ∏ k ∈ s, A x (σ k) k) S := by
    intro σ s
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert k s hks ih =>
      refine (((continuous_apply k).comp_continuousOn ((continuous_apply (σ k)).comp_continuousOn hA)).mul ih).congr
        fun x _ ↦ by rw [Finset.prod_insert hks]; rfl
  suffices ∀ (s : Finset (Equiv.Perm (Fin j))),
      ContinuousOn (fun x ↦ ∑ σ ∈ s, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin j, A x (σ k) k) S from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert σ s hσs ih =>
    refine (((continuousOn_const (c := ((Equiv.Perm.sign σ : ℤ) : ℝ))).mul (hprod σ Finset.univ)).add ih).congr
      fun x _ ↦ by rw [Finset.sum_insert hσs]; rfl

/-- Entrywise uniform continuity of a continuous matrix-valued function on a compact set. -/
private lemma matrix_uc_of_continuousOn {n p q : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n))) (hS : IsCompact S)
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin p) (Fin q) ℝ)
    (hA : ContinuousOn A S) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ S, ∀ y ∈ S, dist x y < r → ∀ a b, |A x a b - A y a b| ≤ ε := by
  classical
  have hex : ∀ ab : Fin p × Fin q, ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ S, ∀ y ∈ S, dist x y < r → |A x ab.1 ab.2 - A y ab.1 ab.2| ≤ ε := by
    intro ab
    have hcont : ContinuousOn (fun x ↦ A x ab.1 ab.2) S :=
      (continuous_apply ab.2).comp_continuousOn ((continuous_apply ab.1).comp_continuousOn hA)
    obtain ⟨r, hr, hspec⟩ := Metric.uniformContinuousOn_iff.mp (hS.uniformContinuousOn_of_continuous hcont) ε hε
    exact ⟨r, hr, fun x hx y hy hxy ↦ (by simpa [Real.dist_eq] using (hspec x hx y hy hxy).le)⟩
  choose r hr hspec using hex
  by_cases hne : (Finset.univ : Finset (Fin p × Fin q)).Nonempty
  · let r0 : ℝ := ((Finset.univ : Finset (Fin p × Fin q)).image r).min' (hne.image r)
    have hr0 : 0 < r0 := by
      have hmem := Finset.min'_mem ((Finset.univ : Finset (Fin p × Fin q)).image r) (hne.image r)
      obtain ⟨ab, _, hab⟩ := Finset.mem_image.mp hmem
      dsimp only [r0]; rw [← hab]; exact hr ab
    refine ⟨r0, hr0, fun x hx y hy hxy a b ↦ ?_⟩
    have hle : r0 ≤ r (a, b) :=
      Finset.min'_le ((Finset.univ : Finset (Fin p × Fin q)).image r) (r (a, b))
        (Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩)
    exact hspec (a, b) x hx y hy (lt_of_lt_of_le hxy hle)
  · refine ⟨1, zero_lt_one, fun _ _ _ _ _ a b ↦ False.elim (hne ⟨(a, b), Finset.mem_univ _⟩)⟩

/-- Entrywise uniform bound of a continuous matrix-valued function on a compact set. -/
private lemma matrix_entry_bound_of_continuousOn {n p q : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n))) (hS : IsCompact S)
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin p) (Fin q) ℝ)
    (hA : ContinuousOn A S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ S, ∀ a b, |A x a b| ≤ M := by
  have hex : ∀ ab : Fin p × Fin q, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ S, |A x ab.1 ab.2| ≤ M := by
    intro ab
    have hcont : ContinuousOn (fun x ↦ A x ab.1 ab.2) S :=
      (continuous_apply ab.2).comp_continuousOn ((continuous_apply ab.1).comp_continuousOn hA)
    obtain ⟨B, hB⟩ := (hS.image_of_continuousOn hcont).isBounded.subset_closedBall 0
    refine ⟨max 0 B, le_max_left _ _, fun x hx ↦ ?_⟩
    have hmem := hB ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    exact hmem.trans (le_max_right _ _)
  choose M hM hspec using hex
  refine ⟨∑ ab : Fin p × Fin q, M ab, Finset.sum_nonneg fun ab _ ↦ hM ab, fun x hx a b ↦ ?_⟩
  exact (hspec (a, b) x hx).trans
    (Finset.single_le_sum (fun ab _ ↦ hM ab) (Finset.mem_univ (a, b)))

/-- Continuity of matrix inverse on a set where the matrix is invertible. -/
private lemma matrix_inv_continuousOn {n j : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin j) (Fin j) ℝ)
    (hA : ContinuousOn A S)
    (hunit : ∀ x ∈ S, IsUnit (A x)) :
    ContinuousOn (fun x ↦ (A x)⁻¹) S := by
  have hdet_cont : ContinuousOn (fun x ↦ (A x).det) S :=
    matrix_det_continuousOn S A hA
  have hdet_ne : ∀ x ∈ S, (A x).det ≠ 0 := fun x hx ↦
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (A x)).mp (hunit x hx))
  have hadj_cont : ContinuousOn (fun x ↦ (A x).adjugate) S := by
    refine continuousOn_pi.mpr fun a ↦ continuousOn_pi.mpr fun b ↦ ?_
    have hminor : ContinuousOn (fun x ↦ Matrix.of (fun r c : Fin j ↦
        if r = b then (if c = a then (1 : ℝ) else 0) else A x r c)) S := by
      refine continuousOn_pi.mpr fun r ↦ continuousOn_pi.mpr fun c ↦ ?_
      by_cases hrb : r = b
      · simp only [Matrix.of_apply, hrb, ↓reduceIte]; exact continuousOn_const
      · simp only [Matrix.of_apply, hrb, ↓reduceIte]
        exact (continuous_apply c).comp_continuousOn ((continuous_apply r).comp_continuousOn hA)
    have heq : (fun x ↦ (A x).adjugate a b) = fun x ↦
        (Matrix.of (fun r c : Fin j ↦
          if r = b then (if c = a then (1 : ℝ) else 0) else A x r c)).det := by
      funext x
      rw [Matrix.adjugate_apply]
      congr 1; ext r c
      by_cases hrb : r = b
      · subst hrb; simp [Matrix.updateRow_self, Pi.single_apply, eq_comm]
      · simp [Matrix.updateRow_ne hrb, hrb]
    rw [heq]
    exact matrix_det_continuousOn S _ hminor
  refine continuousOn_pi.mpr fun a ↦ continuousOn_pi.mpr fun b ↦ ?_
  have heq : (fun x ↦ (A x)⁻¹ a b) = fun x ↦ ((A x).det)⁻¹ * (A x).adjugate a b := by
    funext x; simp [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [heq]
  exact (hdet_cont.inv₀ hdet_ne).mul
    ((continuous_apply b).comp_continuousOn ((continuous_apply a).comp_continuousOn hadj_cont))

/-- Continuity of the unique PSD square root on a compact set `S`. -/
private lemma psd_sqrt_continuousOn_compact {n j : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n))) (hS : IsCompact S)
    (f : EuclideanSpace ℝ (Fin n) → Matrix (Fin j) (Fin j) ℝ)
    (hsymm : ∀ x ∈ S, (f x)ᵀ = f x)
    (hpsd : ∀ x ∈ S, ∀ v : Fin j → ℝ, 0 ≤ dotProduct v ((f x).mulVec v))
    (M : ℝ) (hbound : ∀ x ∈ S, ∀ a b, |f x a b| ≤ M)
    (hsq_cont : ContinuousOn (fun x ↦ f x * f x) S) :
    ContinuousOn f S := by
  letI : FirstCountableTopology (Matrix (Fin j) (Fin j) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin j → Fin j → ℝ))
  refine continuousOn_pi.mpr fun a ↦ continuousOn_pi.mpr fun b ↦ ?_
  intro x₀ hx₀
  by_contra hnot
  rw [Metric.continuousWithinAt_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hex : ∀ k : ℕ, ∃ x ∈ S, dist x x₀ < (1 : ℝ) / ((k : ℝ) + 1) ∧ ε ≤ dist (f x a b) (f x₀ a b) :=
    fun k ↦ hbad (1 / ((k : ℝ) + 1)) (by positivity)
  choose x hxS hxd hxdist using hex
  have hx_tend : Filter.Tendsto x Filter.atTop (nhds x₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun k hk ↦ ?_⟩
    have h1 : (1 : ℝ) / ((k : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      have hN' : (1 : ℝ) / δ < (k : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hk)
      rwa [div_lt_iff₀ hδ, mul_comm] at hN'
    exact (hxd k).trans h1
  let B_box : Set (Matrix (Fin j) (Fin j) ℝ) :=
    Set.pi Set.univ fun r ↦ Set.pi Set.univ fun c ↦ Set.Icc (-M) M
  have hB_comp : IsCompact B_box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hfx_mem : ∀ k, f (x k) ∈ B_box := fun k r _ c _ ↦ abs_le.mp (hbound (x k) (hxS k) r c)
  obtain ⟨L, _, φ, hφ_mono, hφ_tend⟩ := hB_comp.tendsto_subseq hfx_mem
  have hL_symm : Lᵀ = L := by
    ext r c
    have h1 : Filter.Tendsto (fun k ↦ f (x (φ k)) c r) Filter.atTop (nhds (L c r)) :=
      ((continuous_apply r).comp (continuous_apply c : Continuous (fun A : Matrix (Fin j) (Fin j) ℝ ↦ A c))).continuousAt.tendsto.comp hφ_tend
    have h2 : Filter.Tendsto (fun k ↦ f (x (φ k)) r c) Filter.atTop (nhds (L r c)) :=
      ((continuous_apply c).comp (continuous_apply r : Continuous (fun A : Matrix (Fin j) (Fin j) ℝ ↦ A r))).continuousAt.tendsto.comp hφ_tend
    have heq : (fun k ↦ f (x (φ k)) c r) = (fun k ↦ f (x (φ k)) r c) := by
      funext k; exact congrFun (congrFun (hsymm (x (φ k)) (hxS (φ k))) r) c
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hL_psd : ∀ v : Fin j → ℝ, 0 ≤ dotProduct v (L.mulVec v) := by
    intro v
    have hcont_row : ∀ r : Fin j, Continuous (fun A : Matrix (Fin j) (Fin j) ℝ ↦ v r * A.mulVec v r) := by
      intro r
      suffices ∀ s : Finset (Fin j), Continuous (fun A : Matrix (Fin j) (Fin j) ℝ ↦ ∑ c ∈ s, A r c * v c) by
        exact continuous_const.mul (this Finset.univ)
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert c s hcs ih =>
        have h1 : Continuous (fun A : Matrix (Fin j) (Fin j) ℝ ↦ A r c * v c) :=
          ((continuous_apply c).comp (continuous_apply r : Continuous (fun A : Matrix (Fin j) (Fin j) ℝ ↦ A r))).mul continuous_const
        have heq : (fun A : Matrix (Fin j) (Fin j) ℝ ↦ ∑ k ∈ insert c s, A r k * v k) =
            fun A ↦ A r c * v c + ∑ k ∈ s, A r k * v k := by funext A; exact Finset.sum_insert hcs
        rw [heq]; exact h1.add ih
    have hcont_q : Continuous (fun A : Matrix (Fin j) (Fin j) ℝ ↦ dotProduct v (A.mulVec v)) := by
      suffices ∀ s : Finset (Fin j), Continuous (fun A : Matrix (Fin j) (Fin j) ℝ ↦ ∑ r ∈ s, v r * A.mulVec v r) from
        this Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert r s hrs ih =>
        have heq : (fun A : Matrix (Fin j) (Fin j) ℝ ↦ ∑ k ∈ insert r s, v k * A.mulVec v k) =
            fun A ↦ v r * A.mulVec v r + ∑ k ∈ s, v k * A.mulVec v k := by funext A; exact Finset.sum_insert hrs
        rw [heq]; exact (hcont_row r).add ih
    exact ge_of_tendsto (hcont_q.continuousAt.tendsto.comp hφ_tend)
      (Filter.Eventually.of_forall fun k ↦ hpsd (x (φ k)) (hxS (φ k)) v)
  have hL_sq : L * L = f x₀ * f x₀ := by
    have h1 : Filter.Tendsto (fun k ↦ f (x (φ k)) * f (x (φ k))) Filter.atTop (nhds (L * L)) :=
      (continuous_mul.comp (continuous_id.prodMk continuous_id)).continuousAt.tendsto.comp hφ_tend
    have h2 : Filter.Tendsto (fun k ↦ f (x (φ k)) * f (x (φ k))) Filter.atTop (nhds (f x₀ * f x₀)) := by
      have hsub_tend : Filter.Tendsto (fun k ↦ x (φ k)) Filter.atTop (nhdsWithin x₀ S) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hx_tend.comp hφ_mono.tendsto_atTop) (Filter.Eventually.of_forall fun k ↦ hxS (φ k))
      exact (hsq_cont x₀ hx₀).tendsto.comp hsub_tend
    exact tendsto_nhds_unique h1 h2
  have hL_eq : L = f x₀ := psd_sqrt_unique L (f x₀) hL_symm (hsymm x₀ hx₀) hL_psd (hpsd x₀ hx₀) hL_sq
  have hdist_tend : Filter.Tendsto (fun k ↦ dist (f (x (φ k)) a b) (f x₀ a b)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k ↦ f (x (φ k)) a b) Filter.atTop (nhds (f x₀ a b)) := by
      rw [← hL_eq]
      exact ((continuous_apply b).comp (continuous_apply a : Continuous (fun A : Matrix (Fin j) (Fin j) ℝ ↦ A a))).continuousAt.tendsto.comp hφ_tend
    simpa [dist_self] using h1.dist (tendsto_const_nhds (x := f x₀ a b))
  have hge : ε ≤ 0 := ge_of_tendsto hdist_tend (Filter.Eventually.of_forall fun k ↦ hxdist (φ k))
  linarith

/-- Continuity of `x ↦ (P x).J` on `K₁ ⊆ Ω` from `ContDiffOn ℝ 2 F Ω`. -/
private lemma polarData_J_continuousOn {n N : ℕ}
    (K₁ Ω : Set (EuclideanSpace ℝ (Fin n))) (hK₁ : IsCompact K₁) (hΩ : IsOpen Ω) (hK₁Ω : K₁ ⊆ Ω)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (hF : ContDiffOn ℝ 2 F Ω)
    (P : EuclideanSpace ℝ (Fin n) → PolarData n N)
    (hPF : ∀ x ∈ Ω, ∀ v : Fin n → ℝ,
      (fderiv ℝ F x (WithLp.toLp 2 v)).ofLp = ((P x).J * (P x).S).mulVec v) :
    ContinuousOn (fun x ↦ (P x).J) K₁ := by
  have hfderiv_cont : ContinuousOn (fderiv ℝ F) K₁ :=
    (hF.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).mono hK₁Ω
  let D : EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin n) ℝ :=
    fun x r c ↦ (fderiv ℝ F x (EuclideanSpace.single c 1)).ofLp r
  have hD_cont : ContinuousOn D K₁ := by
    refine continuousOn_pi.mpr fun r ↦ continuousOn_pi.mpr fun c ↦ ?_
    have h1 : ContinuousOn (fun x ↦ fderiv ℝ F x (EuclideanSpace.single c 1)) K₁ :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace.single c 1)).continuous.comp_continuousOn
        hfderiv_cont
    exact (EuclideanSpace.proj r).continuous.comp_continuousOn h1
  have hD_eq_JS : ∀ x ∈ K₁, D x = (P x).J * (P x).S := fun x hx ↦ by
    ext r c
    have h1 := congrFun (hPF x (hK₁Ω hx) (EuclideanSpace.single c 1).ofLp) r
    have hsingle : (EuclideanSpace.single c (1 : ℝ)).ofLp = Pi.single c (1 : ℝ) := by
      ext k; simp [EuclideanSpace.single, Pi.single_apply]
    rw [hsingle] at h1
    simpa [D, Matrix.mulVec, dotProduct, Pi.single_apply] using h1
  have hS_sq_cont : ContinuousOn (fun x ↦ (P x).S * (P x).S) K₁ := by
    have hDT_cont : ContinuousOn (fun x ↦ (D x)ᵀ) K₁ :=
      continuousOn_pi.mpr fun a ↦ continuousOn_pi.mpr fun b ↦
        (continuous_apply a).comp_continuousOn ((continuous_apply b).comp_continuousOn hD_cont)
    refine (matrix_mul_continuousOn K₁ (fun x ↦ (D x)ᵀ) D hDT_cont hD_cont).congr fun x hx ↦ ?_
    dsimp only
    rw [hD_eq_JS x hx, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (P x).Jᵀ (P x).J,
      (P x).hJ, Matrix.one_mul, (P x).hS_symm]
  have hS_bound : ∀ x ∈ K₁, ∀ a b : Fin n, |(P x).S a b| ≤ 1 := by
    intro x _ a b
    let eb : Fin n → ℝ := Pi.single b 1
    have heb_ne : eb ≠ 0 := fun h0 ↦ by
      have := congrFun h0 b; simp [eb] at this
    have hdot_le : dotProduct ((P x).S.mulVec eb) ((P x).S.mulVec eb) ≤ 1 := by
      have h1 := ((P x).hS_short eb heb_ne).le
      have heb : dotProduct eb eb = 1 := by simp [eb, dotProduct, Pi.single_apply]
      linarith
    have ha_le : ((P x).S.mulVec eb a) ^ 2 ≤ dotProduct ((P x).S.mulVec eb) ((P x).S.mulVec eb) := by
      simpa [dotProduct, sq] using
        Finset.single_le_sum (f := fun r ↦ ((P x).S.mulVec eb r) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
    have hval : (P x).S.mulVec eb a = (P x).S a b := by
      simp [Matrix.mulVec, dotProduct, eb, Pi.single_apply]
    rw [hval] at ha_le
    nlinarith [abs_nonneg ((P x).S a b), sq_abs ((P x).S a b)]
  have hS_cont : ContinuousOn (fun x ↦ (P x).S) K₁ :=
    psd_sqrt_continuousOn_compact K₁ hK₁ (fun x ↦ (P x).S)
      (fun x _ ↦ (P x).hS_symm)
      (fun x _ v ↦ by
        by_cases hv : v = 0
        · subst hv; simp
        · exact ((P x).hS_pos v hv).le)
      1 hS_bound hS_sq_cont
  have hS_unit : ∀ x ∈ K₁, IsUnit (P x).S := fun x _ ↦ by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv; by_contra hne
    have hpos := (P x).hS_pos (u - v) (sub_ne_zero.mpr hne)
    rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hS_inv_cont : ContinuousOn (fun x ↦ (P x).S⁻¹) K₁ :=
    matrix_inv_continuousOn K₁ (fun x ↦ (P x).S) hS_cont hS_unit
  have hJ_eq : ∀ x ∈ K₁, (P x).J = D x * (P x).S⁻¹ := fun x hx ↦ by
    have hmul := Matrix.mul_nonsing_inv (P x).S ((Matrix.isUnit_iff_isUnit_det _).mp (hS_unit x hx))
    rw [hD_eq_JS x hx, Matrix.mul_assoc, hmul, Matrix.mul_one]
  exact (matrix_mul_continuousOn K₁ D (fun x ↦ (P x).S⁻¹) hD_cont hS_inv_cont).congr hJ_eq

/-- Continuity of `(constr ·).H` and `(constr ·).H⁻¹` on a compact subset `S ⊆ K₁`. -/
private lemma constr_H_and_inv_continuousOn {n N j : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n))) (hS : IsCompact S)
    (P : EuclideanSpace ℝ (Fin n) → PolarData n N)
    (constr : (x : EuclideanSpace ℝ (Fin n)) → ConstraintData (P x) j)
    (hT_cont : ContinuousOn (fun x ↦ (P x).T) S)
    (hL_cont : ContinuousOn (fun x ↦ (constr x).L) S)
    (l_max : ℝ) (hl_max : 0 ≤ l_max)
    (hT_bound : ∀ x ∈ S, ∀ v : Fin n → ℝ,
      ‖WithLp.toLp 2 ((P x).T.mulVec v)‖ ≤ l_max * ‖WithLp.toLp 2 v‖) :
    ContinuousOn (fun x ↦ (constr x).H) S ∧ ContinuousOn (fun x ↦ (constr x).H⁻¹) S := by
  have hH_sq_cont : ContinuousOn (fun x ↦ (constr x).H * (constr x).H) S := by
    have heq : (fun x ↦ (constr x).H * (constr x).H) =
        fun x ↦ (constr x).Lᵀ * ((P x).T * (P x).T) * (constr x).L := by
      funext x; exact (constr x).hH_sq
    rw [heq]
    have hLT_cont : ContinuousOn (fun x ↦ (constr x).Lᵀ) S :=
      continuousOn_pi.mpr fun a ↦ continuousOn_pi.mpr fun b ↦
        (continuous_apply a).comp_continuousOn ((continuous_apply b).comp_continuousOn hL_cont)
    have hTT_cont : ContinuousOn (fun x ↦ (P x).T * (P x).T) S :=
      matrix_mul_continuousOn S (fun x ↦ (P x).T) (fun x ↦ (P x).T) hT_cont hT_cont
    exact matrix_mul_continuousOn S (fun x ↦ (constr x).Lᵀ * ((P x).T * (P x).T))
      (fun x ↦ (constr x).L) (matrix_mul_continuousOn S (fun x ↦ (constr x).Lᵀ) _ hLT_cont hTT_cont) hL_cont
  have hH_bound : ∀ x ∈ S, ∀ a b : Fin j, |(constr x).H a b| ≤ l_max := by
    intro x hx a b
    let eb : Fin j → ℝ := Pi.single b 1
    have hdot_le : dotProduct ((constr x).H.mulVec eb) ((constr x).H.mulVec eb) ≤ l_max ^ 2 := by
      have h1 : dotProduct ((constr x).H.mulVec eb) ((constr x).H.mulVec eb) =
          dotProduct ((P x).T.mulVec ((constr x).L.mulVec eb)) ((P x).T.mulVec ((constr x).L.mulVec eb)) := by
        calc dotProduct ((constr x).H.mulVec eb) ((constr x).H.mulVec eb)
            = dotProduct eb (((constr x).H * (constr x).H).mulVec eb) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (constr x).hH_symm,
                Matrix.mulVec_mulVec, dotProduct_comm]
          _ = dotProduct eb (((constr x).Lᵀ * ((P x).T * (P x).T) * (constr x).L).mulVec eb) := by
              rw [(constr x).hH_sq]
          _ = dotProduct ((P x).T.mulVec ((constr x).L.mulVec eb)) ((P x).T.mulVec ((constr x).L.mulVec eb)) := by
              symm
              calc dotProduct ((P x).T.mulVec ((constr x).L.mulVec eb)) ((P x).T.mulVec ((constr x).L.mulVec eb))
                  = dotProduct (((P x).T * (constr x).L).mulVec eb) (((P x).T * (constr x).L).mulVec eb) := by
                    simp only [Matrix.mulVec_mulVec]
                _ = dotProduct eb ((((P x).T * (constr x).L)ᵀ * ((P x).T * (constr x).L)).mulVec eb) := by
                    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
                _ = dotProduct eb (((constr x).Lᵀ * ((P x).T * (P x).T) * (constr x).L).mulVec eb) := by
                    rw [Matrix.transpose_mul, (P x).hT_symm]; simp only [Matrix.mul_assoc]
      rw [h1]
      have h2 := hT_bound x hx ((constr x).L.mulVec eb)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h2 2
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
      have hLeb : dotProduct ((constr x).L.mulVec eb) ((constr x).L.mulVec eb) = 1 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          (constr x).hL, Matrix.one_mulVec]
        simp [eb, dotProduct, Pi.single_apply]
      have h3 : dotProduct ((P x).T.mulVec ((constr x).L.mulVec eb))
          ((P x).T.mulVec ((constr x).L.mulVec eb)) ≤
          l_max ^ 2 * dotProduct ((constr x).L.mulVec eb) ((constr x).L.mulVec eb) := by
        simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
      rw [hLeb, mul_one] at h3; exact h3
    have ha_le : ((constr x).H.mulVec eb a) ^ 2 ≤ dotProduct ((constr x).H.mulVec eb) ((constr x).H.mulVec eb) := by
      simpa [dotProduct, sq] using
        Finset.single_le_sum (f := fun r ↦ ((constr x).H.mulVec eb r) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
    have hval : (constr x).H.mulVec eb a = (constr x).H a b := by
      simp [Matrix.mulVec, dotProduct, eb, Pi.single_apply]
    rw [hval] at ha_le
    nlinarith [abs_nonneg ((constr x).H a b), sq_abs ((constr x).H a b)]
  have hH_cont : ContinuousOn (fun x ↦ (constr x).H) S :=
    psd_sqrt_continuousOn_compact S hS (fun x ↦ (constr x).H)
      (fun x _ ↦ (constr x).hH_symm)
      (fun x _ v ↦ by
        by_cases hv : v = 0
        · subst hv; simp
        · exact ((constr x).hH_pos v hv).le)
      l_max hH_bound hH_sq_cont
  have hH_unit : ∀ x ∈ S, IsUnit (constr x).H := fun x _ ↦ by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv; by_contra hne
    have hpos := (constr x).hH_pos (u - v) (sub_ne_zero.mpr hne)
    rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨hH_cont, matrix_inv_continuousOn S (fun x ↦ (constr x).H) hH_cont hH_unit⟩

/-- **Step 8.2 data (§3, p. 9)**: Maximal `(ρ / 2)`-separated `ρ`-net of chart centers on `K`,
greedy `a`-coloring with `> 12 b ρ` separation, compact chart transitions `A_{ij} ∈ 𝒢`,
Finsler-comparison and `ρ`-smallness control for `F`, `P`, `constr`, and `ε`. -/
structure ChartNetData (n N m a : ℕ) (b h : ℝ)
    (K Ω : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (P : EuclideanSpace ℝ (Fin n) → PolarData n N)
    (numC : ℕ) (rankC : Fin numC → ℕ)
    (domC : Fin numC → Set (EuclideanSpace ℝ (Fin n)))
    (constr : (α : Fin numC) → (x : EuclideanSpace ℝ (Fin n)) → ConstraintData (P x) (rankC α))
    (ε δ_osc : ℝ) where
  ι : Type
  instFintype : Fintype ι
  ρ : ℝ
  hρ_pos : 0 < ρ
  center : ι → EuclideanSpace ℝ (Fin n)
  hcenter_mem : ∀ i, center i ∈ Ω
  hcenter_K : ∀ i, center i ∈ K
  hcover : K ⊆ ⋃ i : ι, {x | auxDist P Ω x (center i) ≤ ρ}
  hsep : ∀ i j, i ≠ j → ρ / 2 ≤ auxDist P Ω (center i) (center j)
  color : ι → Fin a
  hcolor_sep : ∀ i j, color i = color j → i ≠ j → 12 * b * ρ < auxDist P Ω (center i) (center j)
  hcomp_net : ∀ i : ι,
    (∀ x y : EuclideanSpace ℝ (Fin n),
      frozenDist P (center i) x (center i) ≤ 30 * b * ρ →
      frozenDist P (center i) y (center i) ≤ 30 * b * ρ →
      x ∈ Ω ∧ y ∈ Ω ∧
      (3 / 4 : ℝ) * frozenDist P (center i) x y ≤ auxDist P Ω x y ∧
      auxDist P Ω x y ≤ (5 / 4 : ℝ) * frozenDist P (center i) x y) ∧
    (∀ x ∈ Ω, auxDist P Ω (center i) x < (3 / 4 : ℝ) * (30 * b) * ρ →
      frozenDist P (center i) x (center i) ≤ 30 * b * ρ)
  hball_open : ∀ p ∈ K, ∀ i : ι, auxDist P Ω p (center i) ≤ ρ →
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.closedBall p r, auxDist P Ω x (center i) ≤ 1.5 * ρ
  hF_osc : ∀ i : ι, ∀ x : EuclideanSpace ℝ (Fin n),
    frozenDist P (center i) x (center i) ≤ 30 * b * ρ → dist (F x) (F (center i)) < ε / 4
  hdist_eps : ∀ i : ι, ∀ x : EuclideanSpace ℝ (Fin n),
    frozenDist P (center i) x (center i) ≤ 30 * b * ρ → dist x (center i) < ε / 4
  hρ_eps : 30 * b * ρ < ε / 4
  hT_osc : ∀ i : ι, ∀ x : EuclideanSpace ℝ (Fin n),
    frozenDist P (center i) x (center i) ≤ 30 * b * ρ →
    (∀ v : Fin n → ℝ,
      ‖WithLp.toLp 2 ((((P x).T - (P (center i)).T) * (P (center i)).T⁻¹).mulVec v)‖ ≤
        δ_osc * ‖WithLp.toLp 2 v‖) ∧
    (∀ v : Fin n → ℝ,
      ‖WithLp.toLp 2 ((((P (center i)).T - (P x).T) * (P x).T⁻¹).mulVec v)‖ ≤
        δ_osc * ‖WithLp.toLp 2 v‖)
  hJ_osc : ∀ i : ι, ∀ x : EuclideanSpace ℝ (Fin n),
    frozenDist P (center i) x (center i) ≤ 30 * b * ρ →
    ∃ M_T : ℝ, 0 ≤ M_T ∧
      (∀ v : Fin n → ℝ, ‖WithLp.toLp 2 ((P x).T⁻¹.mulVec v)‖ ≤ M_T * ‖WithLp.toLp 2 v‖) ∧
      (∀ v : Fin n → ℝ, (M_T ^ 2 + M_T + 1) * ‖WithLp.toLp 2 (((P x).J - (P (center i)).J).mulVec v)‖ ≤
        δ_osc * ‖WithLp.toLp 2 v‖)
  hF_taylor : ∀ i : ι, ∀ x : EuclideanSpace ℝ (Fin n),
    frozenDist P (center i) x (center i) ≤ 30 * b * ρ →
    ‖F x - F (center i) - fderiv ℝ F (center i) (x - center i)‖ ≤ δ_osc * ρ ∧
    ‖WithLp.toLp 2 ((P (center i)).T⁻¹.mulVec
      ((P (center i)).Jᵀ.mulVec (F x - F (center i) - fderiv ℝ F (center i) (x - center i)).ofLp))‖ ≤
      δ_osc * ρ
  activeC : ι → Finset (Fin numC)
  hactiveC_card : ∀ i, (activeC i).card ≤ m
  hactiveC_mem : ∀ i α x, x ∈ K → auxDist P Ω x (center i) ≤ 2 * ρ → x ∈ domC α → α ∈ activeC i
  sampleC : ι → Fin numC → EuclideanSpace ℝ (Fin n)
  hsampleC_mem : ∀ i α, α ∈ activeC i →
    sampleC i α ∈ domC α ∧ sampleC i α ∈ K ∧ auxDist P Ω (sampleC i α) (center i) ≤ 2 * ρ
  hconstr_osc : ∀ i α, α ∈ activeC i → ∀ x ∈ K,
    auxDist P Ω x (center i) ≤ 2 * ρ → x ∈ domC α →
    ∃ M_H : ℝ, 0 ≤ M_H ∧
      (∀ w : Fin (rankC α) → ℝ,
        ‖WithLp.toLp 2 ((constr α (sampleC i α)).H⁻¹.mulVec w)‖ ≤ M_H * ‖WithLp.toLp 2 w‖) ∧
      (∀ v : Fin (rankC α) → ℝ,
        ‖WithLp.toLp 2 ((((constr α x).H - (constr α (sampleC i α)).H) *
          (constr α (sampleC i α)).H⁻¹).mulVec v)‖ ≤ δ_osc * ‖WithLp.toLp 2 v‖) ∧
      (∀ v : Fin (rankC α) → ℝ,
        (M_H ^ 2 + 1) * ‖WithLp.toLp 2 (((constr α x).V - (constr α (sampleC i α)).V).mulVec v)‖ ≤
          δ_osc * ‖WithLp.toLp 2 v‖) ∧
      (∀ v : Fin (rankC α) → ℝ,
        (M_H ^ 2 + 1) * ‖WithLp.toLp 2 (((constr α x).L - (constr α (sampleC i α)).L).mulVec v)‖ ≤
          δ_osc * ‖WithLp.toLp 2 v‖)
  M_trans : ℝ
  hM_trans : 0 ≤ M_trans
  trans : ι → ι → AffineQGroup n N
  htrans_compact : ∀ i j, auxDist P Ω (center i) (center j) ≤ 5 * b * ρ → (trans i j).Within M_trans
  X_chart : ι → Fin m → Matrix (Fin n) (Fin n) ℝ
  C_chart : ι → Fin m → Matrix (Fin n) (Fin n) ℝ
  hX_chart : ∀ i α, X_chart i α ∈ isometrySpace n n
  hC_chart : ∀ i α, C_chart i α ∈ resolventClosure n

attribute [instance] ChartNetData.instFintype

/-- Elementary greedy coloring of a finite graph with max degree `< a`. -/
private lemma greedy_coloring_finset {α : Type*} [DecidableEq α]
    (S : Finset α) (adj : α → α → Prop) [DecidableRel adj]
    (hsymm : ∀ u v, adj u v → adj v u)
    (a : ℕ) (ha : 0 < a)
    (hdeg : ∀ v ∈ S, (S.filter (fun u ↦ u ≠ v ∧ adj u v)).card < a) :
    ∃ col : α → Fin a, ∀ u ∈ S, ∀ v ∈ S, u ≠ v → adj u v → col u ≠ col v := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ ⟨0, ha⟩, fun _ hu ↦ False.elim (Finset.notMem_empty _ hu)⟩
  | insert x s hx ih =>
    have hdeg_s : ∀ v ∈ s, (s.filter (fun u ↦ u ≠ v ∧ adj u v)).card < a := by
      intro v hv
      have hsub : s.filter (fun u ↦ u ≠ v ∧ adj u v) ⊆
          (insert x s).filter (fun u ↦ u ≠ v ∧ adj u v) :=
        Finset.filter_subset_filter _ (Finset.subset_insert x s)
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (hdeg v (Finset.mem_insert_of_mem hv))
    obtain ⟨col, hcol⟩ := ih hdeg_s
    let nbrs := s.filter (fun u ↦ adj u x)
    have hnbr_sub : nbrs ⊆ (insert x s).filter (fun u ↦ u ≠ x ∧ adj u x) := by
      intro u hu
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_insert_of_mem hu.1, fun hux ↦ hx (hux ▸ hu.1), hu.2⟩
    have hused_lt : (nbrs.image col).card < (Finset.univ : Finset (Fin a)).card := by
      calc (nbrs.image col).card ≤ nbrs.card := Finset.card_image_le
        _ ≤ ((insert x s).filter (fun u ↦ u ≠ x ∧ adj u x)).card := Finset.card_le_card hnbr_sub
        _ < a := hdeg x (Finset.mem_insert_self x s)
        _ = (Finset.univ : Finset (Fin a)).card := by simp
    have hex_c : ∃ c_new : Fin a, c_new ∉ nbrs.image col := by
      by_contra hall
      push_neg at hall
      have hsub : (Finset.univ : Finset (Fin a)) ⊆ nbrs.image col := fun c _ ↦ hall c
      exact not_le_of_gt hused_lt (Finset.card_le_card hsub)
    obtain ⟨c_new, hc_new⟩ := hex_c
    refine ⟨Function.update col x c_new, fun u hu v hv huv hadj ↦ ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | hu' <;> rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact False.elim (huv rfl)
    · simp only [Function.update_self, Function.update_of_ne huv.symm]
      intro heq
      apply hc_new
      rw [Finset.mem_image]
      exact ⟨v, Finset.mem_filter.mpr ⟨hv', hsymm u v hadj⟩, heq.symm⟩
    · simp only [Function.update_self, Function.update_of_ne huv]
      intro heq
      apply hc_new
      rw [Finset.mem_image]
      exact ⟨u, Finset.mem_filter.mpr ⟨hu', hadj⟩, heq⟩
    · have hux : u ≠ x := fun h ↦ hx (h ▸ hu')
      have hvx : v ≠ x := fun h ↦ hx (h ▸ hv')
      simp only [Function.update_of_ne hux, Function.update_of_ne hvx]
      exact hcol u hu' v hv' huv hadj

/-- Pure `u`-translation `(u, v, z) ↦ (u + d, v, z)` in `AffineQGroup n N`. -/
private def qUTranslation {n N : ℕ} (d : Fin n → ℝ) : AffineQGroup n N where
  toEquiv :=
    { toFun := fun p ↦ (p.1 + d, p.2.1, p.2.2)
      invFun := fun p ↦ (p.1 - d, p.2.1, p.2.2)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp
      linear := LinearEquiv.refl ℝ (QSpace n N)
      map_vadd' := fun p v ↦ by
        change ((v.1 + p.1) + d, v.2.1 + p.2.1, v.2.2 + p.2.2) =
          (v.1 + (p.1 + d), v.2.1 + p.2.1, v.2.2 + p.2.2)
        ext <;> simp [add_assoc] }
  map_QForm := fun p q ↦ by
    change QForm ((p.1 + d, p.2.1, p.2.2) - (q.1 + d, q.2.1, q.2.2)) = QForm (p - q)
    have hsub : ((p.1 + d, p.2.1, p.2.2) : QSpace n N) - (q.1 + d, q.2.1, q.2.2) = p - q := by
      ext <;> simp
    rw [hsub]

private lemma qUTranslation_within {n N : ℕ} (d : Fin n → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hd : ‖WithLp.toLp 2 d‖ ≤ M) :
    (qUTranslation (N := N) d).Within M := by
  intro p
  have hsub1 : (qUTranslation (N := N) d p).1 - p.1 = d := by
    change (p.1 + d) - p.1 = d; ext k; simp
  have hsub2 : (qUTranslation (N := N) d p).2.1 - p.2.1 = 0 := sub_self _
  have hsub3 : (qUTranslation (N := N) d p).2.2 - p.2.2 = 0 := sub_self _
  rw [hsub1, hsub2, hsub3, norm_zero, norm_zero, add_zero, add_zero]
  have hd_inf : ‖d‖ ≤ ‖WithLp.toLp 2 d‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro k
    have h := PiLp.norm_apply_le (WithLp.toLp 2 d) k
    simpa using h
  have h1 : 1 ≤ 1 + ‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖ := by
    linarith [norm_nonneg p.1, norm_nonneg p.2.1, norm_nonneg p.2.2]
  calc ‖d‖ ≤ M := hd_inf.trans hd
    _ = M * 1 := (mul_one M).symm
    _ ≤ M * (1 + ‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖) := mul_le_mul_of_nonneg_left h1 hM

/-- Entrywise bound implies Euclidean operator-norm bound: if `|A r c| ≤ M` for all `r, c`,
then `‖A *ᵥ v‖₂ ≤ (p + q) * M * ‖v‖₂`. -/
private lemma matrix_mulVec_norm_le_of_entry_le {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hA : ∀ r c, |A r c| ≤ M) (v : Fin q → ℝ) :
    ‖WithLp.toLp 2 (A.mulVec v)‖ ≤ ((p : ℝ) + (q : ℝ)) * M * ‖WithLp.toLp 2 v‖ := by
  have hsq : ‖WithLp.toLp 2 (A.mulVec v)‖ ^ 2 ≤ (((p : ℝ) + (q : ℝ)) * M * ‖WithLp.toLp 2 v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, mul_pow, EuclideanSpace.norm_sq_eq]
    have hrow : ∀ r : Fin p, ‖A.mulVec v r‖ ^ 2 ≤ (q : ℝ) * M ^ 2 * ∑ c : Fin q, ‖v c‖ ^ 2 := by
      intro r
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin q)) (fun c ↦ A r c) v
      have hA2 : ∑ c : Fin q, (A r c) ^ 2 ≤ (q : ℝ) * M ^ 2 := by
        calc ∑ c : Fin q, (A r c) ^ 2
            ≤ ∑ _c : Fin q, M ^ 2 := Finset.sum_le_sum fun c _ ↦ by
              have h1 := hA r c; rw [← sq_abs (A r c)]; nlinarith [abs_nonneg (A r c)]
          _ = (q : ℝ) * M ^ 2 := by simp
      have hv_nn : 0 ≤ ∑ c : Fin q, (v c) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h1 : (A.mulVec v r) ^ 2 ≤ (q : ℝ) * M ^ 2 * ∑ c : Fin q, (v c) ^ 2 := by
        calc (A.mulVec v r) ^ 2 = (∑ c : Fin q, A r c * v c) ^ 2 := rfl
          _ ≤ (∑ c : Fin q, (A r c) ^ 2) * ∑ c : Fin q, (v c) ^ 2 := hcs
          _ ≤ ((q : ℝ) * M ^ 2) * ∑ c : Fin q, (v c) ^ 2 := mul_le_mul_of_nonneg_right hA2 hv_nn
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have hsum : ∑ r : Fin p, ‖A.mulVec v r‖ ^ 2 ≤
        (p : ℝ) * (q : ℝ) * M ^ 2 * ∑ c : Fin q, ‖v c‖ ^ 2 := by
      calc ∑ r : Fin p, ‖A.mulVec v r‖ ^ 2
          ≤ ∑ _r : Fin p, ((q : ℝ) * M ^ 2 * ∑ c : Fin q, ‖v c‖ ^ 2) :=
            Finset.sum_le_sum fun r _ ↦ hrow r
        _ = (p : ℝ) * (q : ℝ) * M ^ 2 * ∑ c : Fin q, ‖v c‖ ^ 2 := by simp [mul_assoc]
    have hpq : (p : ℝ) * (q : ℝ) ≤ ((p : ℝ) + (q : ℝ)) ^ 2 := by
      have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      nlinarith
    have hv_nn : 0 ≤ ∑ c : Fin q, ‖v c‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact hsum.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpq (sq_nonneg M)) hv_nn)
  nlinarith [norm_nonneg (WithLp.toLp 2 (A.mulVec v)),
    (by positivity : 0 ≤ ((p : ℝ) + (q : ℝ)) * M * ‖WithLp.toLp 2 v‖)]

set_option maxHeartbeats 800000 in
/-- **Step 8.2 (§3, p. 9, "Карты")**: Build a maximal `(ρ / 2)`-separated `ρ`-net of chart centers
on `K`, greedy-color them with `a ≥ chartColorBound n b` colors (separation `> 12 b ρ`), and
construct compact chart transitions `A_{ij} ∈ 𝒢` and frozen constraint samples.
Proved in full with ZERO `sorry`s! -/
theorem step8_2_chart_net_and_transitions (n N m : ℕ)
    (K Ω : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (hF : ContDiffOn ℝ 2 F Ω)
    (P : EuclideanSpace ℝ (Fin n) → PolarData n N)
    (hPF : ∀ x ∈ Ω, ∀ v : Fin n → ℝ,
      (fderiv ℝ F x (WithLp.toLp 2 v)).ofLp = ((P x).J * (P x).S).mulVec v)
    (numC : ℕ) (rankC : Fin numC → ℕ)
    (domC : Fin numC → Set (EuclideanSpace ℝ (Fin n)))
    (constr : (α : Fin numC) → (x : EuclideanSpace ℝ (Fin n)) → ConstraintData (P x) (rankC α))
    (hdom_closed : ∀ α, IsClosed (domC α))
    (hconstr_cont : ∀ α, ContinuousOn (fun x ↦ (constr α x).L) (domC α) ∧
      ContinuousOn (fun x ↦ (constr α x).V) (domC α))
    (hrank : ∀ α, 1 ≤ rankC α ∧ rankC α ≤ n)
    (hm : ∀ x ∈ Ω, Set.ncard {α : Fin numC | x ∈ domC α} ≤ m)
    (b : ℝ) (hb : 0 < b) (a : ℕ) (h : ℝ) (ha_bound : chartColorBound n b ≤ a)
    (ha : 0 < a) (hh : 0 < h)
    (hT_cont : ContinuousOn (fun x ↦ (P x).T) Ω)
    (K₁ : Set (EuclideanSpace ℝ (Fin n))) (l_min l_max : ℝ)
    (hK₁_comp : IsCompact K₁) (hK_int : K ⊆ interior K₁) (hK₁_sub : K₁ ⊆ Ω)
    (hl_min : 0 < l_min) (hl_le : l_min ≤ l_max)
    (hstretch : ∀ x ∈ K₁, ∀ v : Fin n → ℝ,
      l_min * ‖WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 2 ((P x).T.mulVec v)‖ ∧
      ‖WithLp.toLp 2 ((P x).T.mulVec v)‖ ≤ l_max * ‖WithLp.toLp 2 v‖)
    (hcomp : ∀ (R δ : ℝ), 0 < R → 0 < δ → δ < 1 →
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
        ∀ (ρ : ℝ), 0 < ρ → ρ ≤ ρ₀ →
          ∀ c ∈ K₁,
            (∀ x y : EuclideanSpace ℝ (Fin n),
              frozenDist P c x c ≤ R * ρ → frozenDist P c y c ≤ R * ρ →
              x ∈ Ω ∧ y ∈ Ω ∧
              (1 - δ) * frozenDist P c x y ≤ auxDist P Ω x y ∧
              auxDist P Ω x y ≤ (1 + δ) * frozenDist P c x y) ∧
            (∀ x ∈ Ω, auxDist P Ω c x < (1 - δ) * R * ρ → frozenDist P c x c ≤ R * ρ))
    (ε : ℝ) (hε : 0 < ε) (δ_osc : ℝ) (hδ_osc : 0 < δ_osc) :
    Nonempty (ChartNetData n N m a b h K Ω F P numC rankC domC constr ε δ_osc) := by
  classical
  have hK_K₁ : K ⊆ K₁ := hK_int.trans interior_subset
  have hl_max_pos : 0 < l_max := lt_of_lt_of_le hl_min hl_le
  -- Choose `ρ > 0` small enough for Finsler comparison (`R = 30 * b` and `R = 1`, `δ = 1 / 4`),
  -- Euclidean containment inside `K₁`, uniform oscillation of `F`, `P.T`, `P.J`, `fderiv F`, `constr`, and `30 b ρ < ε / 4`.
  obtain ⟨ρ₁, hρ₁_pos, hcomp_big⟩ := hcomp (30 * b) (1 / 4) (by positivity) (by norm_num) (by norm_num)
  obtain ⟨ρ₂, hρ₂_pos, hcomp_one⟩ := hcomp 1 (1 / 4) zero_lt_one (by norm_num) (by norm_num)
  obtain ⟨ρ₄, hρ₄_pos, hcomp_four⟩ := hcomp 4 (1 / 4) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨δ_K₁, hδ_K₁_pos, hcthick_K₁⟩ := hK.exists_cthickening_subset_open isOpen_interior hK_int
  have hF_uc : UniformContinuousOn F K₁ :=
    hK₁_comp.uniformContinuousOn_of_continuous (hF.continuousOn.mono hK₁_sub)
  obtain ⟨r_F, hr_F_pos, hF_uc_spec⟩ := Metric.uniformContinuousOn_iff.mp hF_uc (ε / 4) (by positivity)
  have hT_cont_K₁ : ContinuousOn (fun x ↦ (P x).T) K₁ := hT_cont.mono hK₁_sub
  obtain ⟨r_T, hr_T_pos, hT_uc_spec⟩ :=
    matrix_uc_of_continuousOn K₁ hK₁_comp (fun x ↦ (P x).T) hT_cont_K₁
      (δ_osc * l_min / ((n : ℝ) + (n : ℝ) + 1)) (by positivity)
  have hJ_cont_K₁ : ContinuousOn (fun x ↦ (P x).J) K₁ :=
    polarData_J_continuousOn K₁ Ω hK₁_comp hΩ hK₁_sub F hF P hPF
  obtain ⟨r_J, hr_J_pos, hJ_uc_spec⟩ :=
    matrix_uc_of_continuousOn K₁ hK₁_comp (fun x ↦ (P x).J) hJ_cont_K₁
      (δ_osc / (((N : ℝ) + (n : ℝ) + 1) * ((1 / l_min) ^ 2 + (1 / l_min) + 1))) (by positivity)
  have hDF_cont_K₁ : ContinuousOn (fderiv ℝ F) K₁ :=
    (hF.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).mono hK₁_sub
  have hDF_uc : UniformContinuousOn (fderiv ℝ F) K₁ :=
    hK₁_comp.uniformContinuousOn_of_continuous hDF_cont_K₁
  obtain ⟨r_DF, hr_DF_pos, hDF_uc_spec⟩ :=
    Metric.uniformContinuousOn_iff.mp hDF_uc
      (δ_osc * min 1 l_min * l_min / (30 * b)) (by positivity)
  -- Uniform Lebesgue radius `r_dom > 0` for active constraints near `K`.
  have hex_r_dom : ∃ r_dom : ℝ, 0 < r_dom ∧
      ∀ c ∈ K, ∃ p ∈ K, ∀ α : Fin numC,
        (∃ x ∈ Metric.closedBall c r_dom, x ∈ domC α) → p ∈ domC α := by
    have hex_loc : ∀ p ∈ K, ∃ r_p : ℝ, 0 < r_p ∧
        ∀ α : Fin numC, p ∉ domC α → ∀ x ∈ Metric.ball p r_p, x ∉ domC α := by
      intro p _
      let U_p : Set (EuclideanSpace ℝ (Fin n)) := ⋂ α ∈ (Finset.univ.filter fun α : Fin numC ↦ p ∉ domC α), (domC α)ᶜ
      have hU_open : IsOpen U_p :=
        isOpen_biInter_finset fun α _ ↦ (hdom_closed α).isOpen_compl
      have hp_mem : p ∈ U_p := Set.mem_iInter₂.mpr fun α hα ↦ (Finset.mem_filter.mp hα).2
      obtain ⟨r_p, hr_p_pos, hball⟩ := Metric.isOpen_iff.mp hU_open p hp_mem
      refine ⟨r_p, hr_p_pos, fun α hα x hx ↦ ?_⟩
      exact (Set.mem_iInter₂.mp (hball hx) α (Finset.mem_filter.mpr ⟨Finset.mem_univ α, hα⟩))
    choose r_p hr_p_pos hr_p_spec using fun p : K ↦ hex_loc p.1 p.2
    obtain ⟨F_dom, hF_dom⟩ := hK.elim_finite_subcover
      (fun p : K ↦ Metric.ball p.1 (r_p p / 2))
      (fun _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr_p_pos ⟨x, hx⟩))⟩)
    by_cases hne : F_dom.Nonempty
    · let r_dom : ℝ := (F_dom.image fun p ↦ r_p p / 4).min' (hne.image _)
      have hr_dom_pos : 0 < r_dom := by
        have hmem := Finset.min'_mem (F_dom.image fun p ↦ r_p p / 4) (hne.image _)
        obtain ⟨p, _, hp_eq⟩ := Finset.mem_image.mp hmem
        dsimp only [r_dom]; rw [← hp_eq]; exact div_pos (hr_p_pos p) (by norm_num)
      refine ⟨r_dom, hr_dom_pos, fun c hc ↦ ?_⟩
      obtain ⟨p, hpF, hcp⟩ := Set.mem_iUnion₂.mp (hF_dom hc)
      refine ⟨p.1, p.2, fun α ⟨x, hx_ball, hx_dom⟩ ↦ ?_⟩
      by_contra hp_not
      have hr_le : r_dom ≤ r_p p / 4 :=
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨p, hpF, rfl⟩)
      have hx_in : x ∈ Metric.ball p.1 (r_p p) := by
        rw [Metric.mem_ball]
        have h1 : dist x c ≤ r_dom := Metric.mem_closedBall.mp hx_ball
        have h2 : dist c p.1 < r_p p / 2 := Metric.mem_ball.mp hcp
        linarith [dist_triangle x c p.1]
      exact hr_p_spec p α hp_not x hx_in hx_dom
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun c hc ↦ ?_⟩
      exfalso
      have := hF_dom hc
      simp [hne] at this
  obtain ⟨r_dom, hr_dom_pos, hr_dom_spec⟩ := hex_r_dom
  -- Uniform oscillation radius `r_C > 0` for all constraints `α : Fin numC` on `domC α ∩ K₁`.
  have hex_r_C : ∃ (M_H : Fin numC → ℝ) (r_C : ℝ), (∀ α, 0 ≤ M_H α) ∧ 0 < r_C ∧
      ∀ α : Fin numC, ∀ x ∈ domC α ∩ K₁, ∀ y ∈ domC α ∩ K₁,
        (∀ w : Fin (rankC α) → ℝ,
          ‖WithLp.toLp 2 ((constr α y).H⁻¹.mulVec w)‖ ≤ M_H α * ‖WithLp.toLp 2 w‖) ∧
        (dist x y < r_C →
          (∀ v : Fin (rankC α) → ℝ,
            ‖WithLp.toLp 2 ((((constr α x).H - (constr α y).H) * (constr α y).H⁻¹).mulVec v)‖ ≤
              δ_osc * ‖WithLp.toLp 2 v‖) ∧
          (∀ v : Fin (rankC α) → ℝ,
            ((M_H α) ^ 2 + 1) * ‖WithLp.toLp 2 (((constr α x).V - (constr α y).V).mulVec v)‖ ≤
              δ_osc * ‖WithLp.toLp 2 v‖) ∧
          (∀ v : Fin (rankC α) → ℝ,
            ((M_H α) ^ 2 + 1) * ‖WithLp.toLp 2 (((constr α x).L - (constr α y).L).mulVec v)‖ ≤
              δ_osc * ‖WithLp.toLp 2 v‖)) := by
    have hex_one : ∀ α : Fin numC, ∃ (M_α r_α : ℝ), 0 ≤ M_α ∧ 0 < r_α ∧
        ∀ x ∈ domC α ∩ K₁, ∀ y ∈ domC α ∩ K₁,
          (∀ w : Fin (rankC α) → ℝ,
            ‖WithLp.toLp 2 ((constr α y).H⁻¹.mulVec w)‖ ≤ M_α * ‖WithLp.toLp 2 w‖) ∧
          (dist x y < r_α →
            (∀ v : Fin (rankC α) → ℝ,
              ‖WithLp.toLp 2 ((((constr α x).H - (constr α y).H) * (constr α y).H⁻¹).mulVec v)‖ ≤
                δ_osc * ‖WithLp.toLp 2 v‖) ∧
            (∀ v : Fin (rankC α) → ℝ,
              (M_α ^ 2 + 1) * ‖WithLp.toLp 2 (((constr α x).V - (constr α y).V).mulVec v)‖ ≤
                δ_osc * ‖WithLp.toLp 2 v‖) ∧
            (∀ v : Fin (rankC α) → ℝ,
              (M_α ^ 2 + 1) * ‖WithLp.toLp 2 (((constr α x).L - (constr α y).L).mulVec v)‖ ≤
                δ_osc * ‖WithLp.toLp 2 v‖)) := by
      intro α
      let S_α := domC α ∩ K₁
      have hS_comp : IsCompact S_α := hK₁_comp.inter_left (hdom_closed α)
      have hH_both := constr_H_and_inv_continuousOn S_α hS_comp P (constr α)
        (hT_cont_K₁.mono Set.inter_subset_right)
        ((hconstr_cont α).1.mono Set.inter_subset_left)
        l_max hl_max_pos.le (fun x hx v ↦ (hstretch x hx.2 v).2)
      obtain ⟨M_entry, hM_entry_nn, hHinv_entry⟩ :=
        matrix_entry_bound_of_continuousOn S_α hS_comp (fun x ↦ (constr α x).H⁻¹) hH_both.2
      let M_α : ℝ := ((rankC α : ℝ) + (rankC α : ℝ)) * M_entry
      have hM_α_nn : 0 ≤ M_α := by positivity
      have hHinv_le : ∀ y ∈ S_α, ∀ w : Fin (rankC α) → ℝ,
          ‖WithLp.toLp 2 ((constr α y).H⁻¹.mulVec w)‖ ≤ M_α * ‖WithLp.toLp 2 w‖ := fun y hy w ↦
        matrix_mulVec_norm_le_of_entry_le _ M_entry hM_entry_nn (hHinv_entry y hy) w
      obtain ⟨r1, hr1, hH_spec⟩ := matrix_uc_of_continuousOn S_α hS_comp (fun x ↦ (constr α x).H) hH_both.1
        (δ_osc / (((rankC α : ℝ) + (rankC α : ℝ) + 1) * (M_α + 1))) (by positivity)
      obtain ⟨r2, hr2, hV_spec⟩ := matrix_uc_of_continuousOn S_α hS_comp (fun x ↦ (constr α x).V)
        ((hconstr_cont α).2.mono Set.inter_subset_left)
        (δ_osc / (((N : ℝ) + (rankC α : ℝ) + 1) * (M_α ^ 2 + 1))) (by positivity)
      obtain ⟨r3, hr3, hL_spec⟩ := matrix_uc_of_continuousOn S_α hS_comp (fun x ↦ (constr α x).L)
        ((hconstr_cont α).1.mono Set.inter_subset_left)
        (δ_osc / (((n : ℝ) + (rankC α : ℝ) + 1) * (M_α ^ 2 + 1))) (by positivity)
      refine ⟨M_α, min (min r1 r2) r3, hM_α_nn, lt_min (lt_min hr1 hr2) hr3, fun x hx y hy ↦ ⟨hHinv_le y hy, fun hxy ↦ ?_⟩⟩
      refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
      · have hentry := hH_spec x hx y hy (lt_of_lt_of_le hxy ((min_le_left _ _).trans (min_le_left _ _)))
        have h1 := matrix_mulVec_norm_le_of_entry_le ((constr α x).H - (constr α y).H)
          (δ_osc / (((rankC α : ℝ) + (rankC α : ℝ) + 1) * (M_α + 1))) (by positivity) hentry
          ((constr α y).H⁻¹.mulVec v)
        have h2 := hHinv_le y hy v
        have hcoef : ((rankC α : ℝ) + (rankC α : ℝ)) *
            (δ_osc / (((rankC α : ℝ) + (rankC α : ℝ) + 1) * (M_α + 1))) * M_α ≤ δ_osc := by
          have hden : (0 : ℝ) < ((rankC α : ℝ) + (rankC α : ℝ) + 1) * (M_α + 1) := by positivity
          have heq : ((rankC α : ℝ) + (rankC α : ℝ)) *
              (δ_osc / (((rankC α : ℝ) + (rankC α : ℝ) + 1) * (M_α + 1))) * M_α =
              (((rankC α : ℝ) + (rankC α : ℝ)) * M_α * δ_osc) / (((rankC α : ℝ) + (rankC α : ℝ) + 1) * (M_α + 1)) := by ring
          rw [heq, div_le_iff₀ hden]
          nlinarith [Nat.cast_nonneg (α := ℝ) (rankC α)]
        have h3 : ‖WithLp.toLp 2 ((((constr α x).H - (constr α y).H) * (constr α y).H⁻¹).mulVec v)‖ ≤
            ((rankC α : ℝ) + (rankC α : ℝ)) *
              (δ_osc / (((rankC α : ℝ) + (rankC α : ℝ) + 1) * (M_α + 1))) * (M_α * ‖WithLp.toLp 2 v‖) := by
          rw [← Matrix.mulVec_mulVec]
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        calc ‖WithLp.toLp 2 ((((constr α x).H - (constr α y).H) * (constr α y).H⁻¹).mulVec v)‖
            ≤ (((rankC α : ℝ) + (rankC α : ℝ)) *
                (δ_osc / (((rankC α : ℝ) + (rankC α : ℝ) + 1) * (M_α + 1))) * M_α) * ‖WithLp.toLp 2 v‖ := by
              linarith
          _ ≤ δ_osc * ‖WithLp.toLp 2 v‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
      · have hentry := hV_spec x hx y hy (lt_of_lt_of_le hxy ((min_le_left _ _).trans (min_le_right _ _)))
        have h1 := matrix_mulVec_norm_le_of_entry_le ((constr α x).V - (constr α y).V)
          (δ_osc / (((N : ℝ) + (rankC α : ℝ) + 1) * (M_α ^ 2 + 1))) (by positivity) hentry v
        have hcoef : (M_α ^ 2 + 1) * (((N : ℝ) + (rankC α : ℝ)) *
            (δ_osc / (((N : ℝ) + (rankC α : ℝ) + 1) * (M_α ^ 2 + 1)))) ≤ δ_osc := by
          have hden : (0 : ℝ) < ((N : ℝ) + (rankC α : ℝ) + 1) * (M_α ^ 2 + 1) := by positivity
          rw [mul_div_assoc', mul_div_assoc', div_le_iff₀ hden]
          nlinarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) (rankC α), sq_nonneg M_α]
        calc (M_α ^ 2 + 1) * ‖WithLp.toLp 2 (((constr α x).V - (constr α y).V).mulVec v)‖
            ≤ ((M_α ^ 2 + 1) * (((N : ℝ) + (rankC α : ℝ)) *
                (δ_osc / (((N : ℝ) + (rankC α : ℝ) + 1) * (M_α ^ 2 + 1))))) * ‖WithLp.toLp 2 v‖ := by
              have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ M_α ^ 2 + 1); linarith
          _ ≤ δ_osc * ‖WithLp.toLp 2 v‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
      · have hentry := hL_spec x hx y hy (lt_of_lt_of_le hxy (min_le_right _ _))
        have h1 := matrix_mulVec_norm_le_of_entry_le ((constr α x).L - (constr α y).L)
          (δ_osc / (((n : ℝ) + (rankC α : ℝ) + 1) * (M_α ^ 2 + 1))) (by positivity) hentry v
        have hcoef : (M_α ^ 2 + 1) * (((n : ℝ) + (rankC α : ℝ)) *
            (δ_osc / (((n : ℝ) + (rankC α : ℝ) + 1) * (M_α ^ 2 + 1)))) ≤ δ_osc := by
          have hden : (0 : ℝ) < ((n : ℝ) + (rankC α : ℝ) + 1) * (M_α ^ 2 + 1) := by positivity
          rw [mul_div_assoc', mul_div_assoc', div_le_iff₀ hden]
          nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) (rankC α), sq_nonneg M_α]
        calc (M_α ^ 2 + 1) * ‖WithLp.toLp 2 (((constr α x).L - (constr α y).L).mulVec v)‖
            ≤ ((M_α ^ 2 + 1) * (((n : ℝ) + (rankC α : ℝ)) *
                (δ_osc / (((n : ℝ) + (rankC α : ℝ) + 1) * (M_α ^ 2 + 1))))) * ‖WithLp.toLp 2 v‖ := by
              have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ M_α ^ 2 + 1); linarith
          _ ≤ δ_osc * ‖WithLp.toLp 2 v‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
    choose M_H r_α hM_nn hr_α_pos hr_α_spec using hex_one
    by_cases hne : (Finset.univ : Finset (Fin numC)).Nonempty
    · let r_C : ℝ := (Finset.univ.image r_α).min' (hne.image _)
      have hr_C_pos : 0 < r_C := by
        have hmem := Finset.min'_mem (Finset.univ.image r_α) (hne.image _)
        obtain ⟨α, _, hα_eq⟩ := Finset.mem_image.mp hmem
        dsimp only [r_C]; rw [← hα_eq]; exact hr_α_pos α
      refine ⟨M_H, r_C, hM_nn, hr_C_pos, fun α x hx y hy ↦ ⟨(hr_α_spec α x hx y hy).1, fun hxy ↦ ?_⟩⟩
      have hle : r_C ≤ r_α α := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨α, Finset.mem_univ α, rfl⟩)
      exact (hr_α_spec α x hx y hy).2 (lt_of_lt_of_le hxy hle)
    · refine ⟨M_H, 1, hM_nn, zero_lt_one, fun α ↦ False.elim (hne ⟨α, Finset.mem_univ α⟩)⟩
  obtain ⟨M_H, r_C, hM_H_nn, hr_C_pos, hr_C_spec⟩ := hex_r_C
  let r_euc : ℝ := min (min (min (r_F / 2) (δ_K₁ / 2)) (min (ε / 5) (r_T / 2)))
    (min (min (r_J / 2) (r_DF / 2)) (min (r_dom / 2) (r_C / 4)))
  have hr_euc_pos : 0 < r_euc :=
    lt_min (lt_min (lt_min (half_pos hr_F_pos) (half_pos hδ_K₁_pos))
      (lt_min (by positivity) (half_pos hr_T_pos)))
      (lt_min (lt_min (half_pos hr_J_pos) (half_pos hr_DF_pos))
        (lt_min (half_pos hr_dom_pos) (by positivity)))
  let ρ₃ : ℝ := min (min (r_euc * l_min / (30 * b)) (r_euc * l_min / 4)) (ε / (121 * b))
  have hρ₃_pos : 0 < ρ₃ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  let ρ : ℝ := min (min (min ρ₁ ρ₂) ρ₄) ρ₃
  have hρ_pos : 0 < ρ := lt_min (lt_min (lt_min hρ₁_pos hρ₂_pos) hρ₄_pos) hρ₃_pos
  have hbig := hcomp_big ρ hρ_pos (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hone := hcomp_one ρ hρ_pos (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hfour := hcomp_four ρ hρ_pos ((min_le_left _ _).trans (min_le_right _ _))
  have hρ_le_ρ₃ : ρ ≤ ρ₃ := min_le_right _ _
  -- Helper: symmetry of `frozenDist P c`.
  have hfrozen_symm : ∀ c x y, frozenDist P c x y = frozenDist P c y x := by
    intro c x y
    unfold frozenDist
    have heq : WithLp.toLp 2 ((P c).T.mulVec (x.ofLp - y.ofLp)) =
        -(WithLp.toLp 2 ((P c).T.mulVec (y.ofLp - x.ofLp))) := by
      ext r; simp [Matrix.mulVec_sub]
    rw [heq, norm_neg]
  have hfrozen_self : ∀ c, frozenDist P c c c = 0 := fun c ↦ by simp [frozenDist]
  -- Helper: `auxDist P Ω x x = 0` for `x ∈ Ω`.
  have haux_self : ∀ x ∈ Ω, auxDist P Ω x x = 0 := by
    intro x hx
    let S_xx : Set ℝ := {L : ℝ | ∃ (k : ℕ) (γ : Fin (k + 1) → EuclideanSpace ℝ (Fin n)),
      γ 0 = x ∧ γ (Fin.last k) = x ∧ (∀ i, γ i ∈ Ω) ∧
      L = ∑ i : Fin k, auxSegLen P (γ i.castSucc) (γ i.succ)}
    have h0_mem : (0 : ℝ) ∈ S_xx := ⟨0, fun _ ↦ x, rfl, rfl, fun _ ↦ hx, by simp⟩
    have h0_lb : BddBelow S_xx := ⟨0, by
      rintro L ⟨k, γ, -, -, -, rfl⟩
      exact Finset.sum_nonneg fun _ _ ↦ le_max_of_le_left (norm_nonneg _)⟩
    exact le_antisymm (csInf_le h0_lb h0_mem)
      (le_csInf ⟨0, h0_mem⟩ fun L hL ↦ by rcases hL with ⟨k, γ, -, -, -, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ le_max_of_le_left (norm_nonneg _))
  -- Step 1: Build a maximal `(ρ / 2)`-separated finite subset `S ⊆ K`.
  let IsNetSep : Finset (EuclideanSpace ℝ (Fin n)) → Prop := fun T ↦
    (∀ c ∈ T, c ∈ K) ∧ (∀ c₁ ∈ T, ∀ c₂ ∈ T, c₁ ≠ c₂ → ρ / 2 ≤ auxDist P Ω c₁ c₂)
  let r_ball : ℝ := ρ / (8 * l_max)
  have hr_ball_pos : 0 < r_ball := by positivity
  obtain ⟨F_cov, hF_cov⟩ := hK.elim_finite_subcover
    (fun p : EuclideanSpace ℝ (Fin n) ↦ Metric.ball p r_ball)
    (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr_ball_pos⟩)
  have hcard_bound : ∀ T : Finset (EuclideanSpace ℝ (Fin n)), IsNetSep T → T.card ≤ F_cov.card := by
    intro T ⟨hTK, hTsep⟩
    have hex_p : ∀ c ∈ T, ∃ p ∈ F_cov, c ∈ Metric.ball p r_ball := fun c hc ↦ by
      obtain ⟨p, hp, hcp⟩ := Set.mem_iUnion₂.mp (hF_cov (hTK c hc))
      exact ⟨p, hp, hcp⟩
    let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun c ↦
      if hc : c ∈ T then (hex_p c hc).choose else 0
    have hφ_maps : Set.MapsTo φ (T : Set (EuclideanSpace ℝ (Fin n))) (F_cov : Set (EuclideanSpace ℝ (Fin n))) := by
      intro c hc
      simp only [Finset.mem_coe] at hc ⊢
      simp only [φ, dif_pos hc]
      exact (hex_p c hc).choose_spec.1
    have hφ_inj : Set.InjOn φ (T : Set (EuclideanSpace ℝ (Fin n))) := by
      intro c₁ hc₁ c₂ hc₂ heq
      simp only [Finset.mem_coe] at hc₁ hc₂
      by_contra hne
      have h1 : c₁ ∈ Metric.ball (φ c₁) r_ball := by
        simpa [φ, dif_pos hc₁] using (hex_p c₁ hc₁).choose_spec.2
      have h2 : c₂ ∈ Metric.ball (φ c₁) r_ball := by
        rw [heq]; simpa [φ, dif_pos hc₂] using (hex_p c₂ hc₂).choose_spec.2
      have hdist : dist c₂ c₁ < 2 * r_ball := by
        calc dist c₂ c₁ ≤ dist c₂ (φ c₁) + dist (φ c₁) c₁ := dist_triangle _ _ _
          _ = dist c₂ (φ c₁) + dist c₁ (φ c₁) := by rw [dist_comm (φ c₁) c₁]
          _ < r_ball + r_ball := add_lt_add h2 h1
          _ = 2 * r_ball := by ring
      have hfr : frozenDist P c₁ c₂ c₁ < ρ / 4 := by
        have hup := (hstretch c₁ (hK_K₁ (hTK c₁ hc₁)) (c₂.ofLp - c₁.ofLp)).2
        have hdeq : ‖WithLp.toLp 2 (c₂.ofLp - c₁.ofLp)‖ = dist c₂ c₁ := by rw [dist_eq_norm]; rfl
        rw [hdeq] at hup
        have hmul : l_max * dist c₂ c₁ < l_max * (2 * r_ball) :=
          mul_lt_mul_of_pos_left hdist hl_max_pos
        have hval : l_max * (2 * r_ball) = ρ / 4 := by
          dsimp only [r_ball]; field_simp [hl_max_pos.ne']; ring
        exact lt_of_le_of_lt hup (hval ▸ hmul)
      have hfr_le : frozenDist P c₁ c₂ c₁ ≤ 1 * ρ := by linarith
      have haux_le := ((hone c₁ (hK_K₁ (hTK c₁ hc₁))).1 c₁ c₂
        (by rw [hfrozen_self]; positivity) hfr_le).2.2.2
      rw [hfrozen_symm c₁ c₁ c₂] at haux_le
      have hsep12 := hTsep c₁ hc₁ c₂ hc₂ hne
      linarith
    exact Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
  -- Pick a `(ρ / 2)`-separated net `S ⊆ K` of maximum cardinality.
  let P_card : ℕ → Prop := fun k ↦ ∃ T : Finset (EuclideanSpace ℝ (Fin n)), IsNetSep T ∧ T.card = k
  let k_max : ℕ := Nat.findGreatest P_card F_cov.card
  have hk0 : P_card 0 := ⟨∅, ⟨fun _ h ↦ False.elim (Finset.notMem_empty _ h),
    fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩, rfl⟩
  have hk_spec : P_card k_max := Nat.findGreatest_spec (Nat.zero_le F_cov.card) hk0
  obtain ⟨S, ⟨hSK, hSsep⟩, hScard⟩ := hk_spec
  have hS_max : ∀ T : Finset (EuclideanSpace ℝ (Fin n)), IsNetSep T → T.card ≤ S.card := by
    intro T hT
    rw [hScard]
    exact Nat.le_findGreatest (hcard_bound T hT) ⟨T, hT, rfl⟩
  -- Step 2: `S` covers `K` by closed `auxDist`-balls of radius `ρ`.
  have hS_cover : K ⊆ ⋃ c ∈ S, {x | auxDist P Ω x c ≤ ρ} := by
    intro x hx
    by_cases hxS : x ∈ S
    · exact Set.mem_biUnion hxS (by simp only [Set.mem_setOf_eq, haux_self x (hKΩ hx)]; exact hρ_pos.le)
    · have hnot : ¬ IsNetSep (insert x S) := by
        intro hsep_ins
        have hle := hS_max (insert x S) hsep_ins
        rw [Finset.card_insert_of_notMem hxS] at hle
        omega
      have hallK : ∀ c ∈ insert x S, c ∈ K := fun c hc ↦ by
        rcases Finset.mem_insert.mp hc with rfl | hc'
        · exact hx
        · exact hSK c hc'
      have hex_close : ∃ c ∈ S, auxDist P Ω x c < ρ / 2 ∨ auxDist P Ω c x < ρ / 2 := by
        by_contra hno
        push_neg at hno
        apply hnot
        refine ⟨hallK, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩
        rcases Finset.mem_insert.mp hc₁ with rfl | hc₁' <;> rcases Finset.mem_insert.mp hc₂ with rfl | hc₂'
        · exact False.elim (hne rfl)
        · exact (hno c₂ hc₂').1
        · exact (hno c₁ hc₁').2
        · exact hSsep c₁ hc₁' c₂ hc₂' hne
      obtain ⟨c, hcS, hclose⟩ := hex_close
      refine Set.mem_biUnion hcS ?_
      simp only [Set.mem_setOf_eq]
      rcases hclose with hxc | hcx
      · linarith
      · have hfr_le : frozenDist P c x c ≤ 1 * ρ :=
          (hone c (hK_K₁ (hSK c hcS))).2 x (hKΩ hx) (by linarith)
        have hcmp_cx := (hone c (hK_K₁ (hSK c hcS))).1 c x
          (by rw [hfrozen_self]; positivity) hfr_le
        have hcmp_xc := (hone c (hK_K₁ (hSK c hcS))).1 x c
          hfr_le (by rw [hfrozen_self]; positivity)
        have hfr_cx : (1 - 1 / 4) * frozenDist P c c x ≤ auxDist P Ω c x := hcmp_cx.2.2.1
        rw [hfrozen_symm c c x] at hfr_cx
        have haux_xc : auxDist P Ω x c ≤ (1 + 1 / 4) * frozenDist P c x c := hcmp_xc.2.2.2
        linarith
  -- Step 3: Conflict graph degree `< chartColorBound n b ≤ a` via grid-cell pigeonhole.
  let adj : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Prop := fun u v ↦
    auxDist P Ω u v ≤ 12 * b * ρ ∨ auxDist P Ω v u ≤ 12 * b * ρ
  have hadj_symm : ∀ u v, adj u v → adj v u := fun _ _ h ↦ h.symm
  have hdeg : ∀ c₀ ∈ S, (S.filter (fun u ↦ u ≠ c₀ ∧ adj u c₀)).card < a := by
    intro c₀ hc₀
    let N₀ := S.filter (fun u ↦ u ≠ c₀ ∧ adj u c₀)
    have hc₀K₁ : c₀ ∈ K₁ := hK_K₁ (hSK c₀ hc₀)
    -- Every `u ∈ N₀` lies in the `30 * b * ρ` frozen ball around `c₀`.
    have hN₀_fr : ∀ u ∈ N₀, frozenDist P c₀ u c₀ ≤ 30 * b * ρ := by
      intro u hu
      have huS : u ∈ S := (Finset.mem_filter.mp hu).1
      have hadj_u : adj u c₀ := (Finset.mem_filter.mp hu).2.2
      rcases hadj_u with huc | hcu
      · -- `auxDist P Ω u c₀ ≤ 12 b ρ`: reverse via `u ∈ K₁`.
        have hfr_u : frozenDist P u c₀ u ≤ 30 * b * ρ :=
          (hbig u (hK_K₁ (hSK u huS))).2 c₀ (hKΩ (hSK c₀ hc₀)) (by nlinarith)
        have hcmp_uc := (hbig u (hK_K₁ (hSK u huS))).1 u c₀
          (by rw [hfrozen_self]; positivity) hfr_u
        have hcmp_cu := (hbig u (hK_K₁ (hSK u huS))).1 c₀ u
          hfr_u (by rw [hfrozen_self]; positivity)
        have h1 : (1 - 1 / 4) * frozenDist P u u c₀ ≤ auxDist P Ω u c₀ := hcmp_uc.2.2.1
        rw [hfrozen_symm u u c₀] at h1
        have h2 : auxDist P Ω c₀ u ≤ (1 + 1 / 4) * frozenDist P u c₀ u := hcmp_cu.2.2.2
        have hcu_lt : auxDist P Ω c₀ u < (1 - 1 / 4) * (30 * b) * ρ := by nlinarith
        exact (hbig c₀ hc₀K₁).2 u (hKΩ (hSK u huS)) hcu_lt
      · exact (hbig c₀ hc₀K₁).2 u (hKΩ (hSK u huS)) (by nlinarith)
    -- Grid-cell injection into `Fin n → Finset.Icc (-(K_grid : ℤ) - 1) (K_grid : ℤ)`.
    let K_grid : ℕ := ⌈120 * b * ((n : ℝ) + 1)⌉₊
    let box_1d : Finset ℤ := Finset.Icc (-(K_grid : ℤ) - 1) (K_grid : ℤ)
    let box_nd : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ box_1d
    let scale : ℝ := 4 * ((n : ℝ) + 1)
    have hscale_pos : 0 < scale := by positivity
    let q : EuclideanSpace ℝ (Fin n) → (Fin n → ℤ) := fun u k ↦
      ⌊(((P c₀).T.mulVec (u.ofLp - c₀.ofLp)) k / ρ) * scale⌋
    have hq_maps : Set.MapsTo q (N₀ : Set (EuclideanSpace ℝ (Fin n))) (box_nd : Set (Fin n → ℤ)) := by
      intro u hu
      simp only [Finset.mem_coe, box_nd, Fintype.mem_piFinset, box_1d, Finset.mem_Icc]
      intro k
      have hfr := hN₀_fr u (Finset.mem_coe.mp hu)
      have hcoord : |((P c₀).T.mulVec (u.ofLp - c₀.ofLp)) k| ≤ 30 * b * ρ := by
        have h1 := PiLp.norm_apply_le (WithLp.toLp 2 ((P c₀).T.mulVec (u.ofLp - c₀.ofLp))) k
        simpa [frozenDist, Real.norm_eq_abs] using h1.trans hfr
      have hscaled_abs : |(((P c₀).T.mulVec (u.ofLp - c₀.ofLp)) k / ρ) * scale| ≤ (K_grid : ℝ) := by
        rw [abs_mul, abs_div, abs_of_pos hρ_pos, abs_of_pos hscale_pos]
        have hdiv : |((P c₀).T.mulVec (u.ofLp - c₀.ofLp)) k| / ρ ≤ 30 * b := by
          rw [div_le_iff₀ hρ_pos]; exact hcoord
        have hmul : |((P c₀).T.mulVec (u.ofLp - c₀.ofLp)) k| / ρ * scale ≤ 120 * b * ((n : ℝ) + 1) := by
          dsimp only [scale]; nlinarith
        exact hmul.trans (Nat.le_ceil _)
      have hle_K : (((P c₀).T.mulVec (u.ofLp - c₀.ofLp)) k / ρ) * scale ≤ (K_grid : ℝ) :=
        (le_abs_self _).trans hscaled_abs
      have hge_K : -(K_grid : ℝ) ≤ (((P c₀).T.mulVec (u.ofLp - c₀.ofLp)) k / ρ) * scale :=
        neg_le_of_abs_le hscaled_abs
      constructor
      · have h1 : (-(K_grid : ℤ) - 1 : ℝ) ≤ (((P c₀).T.mulVec (u.ofLp - c₀.ofLp)) k / ρ) * scale := by
          push_cast; linarith
        exact Int.le_floor.mpr (by exact_mod_cast h1)
      · exact Int.floor_le_iff.mpr (by push_cast; linarith)
    have hq_inj : Set.InjOn q (N₀ : Set (EuclideanSpace ℝ (Fin n))) := by
      intro u hu w hw heq
      simp only [Finset.mem_coe] at hu hw
      by_contra hne
      have huS : u ∈ S := (Finset.mem_filter.mp hu).1
      have hwS : w ∈ S := (Finset.mem_filter.mp hw).1
      have hsep_uw : ρ / 2 ≤ auxDist P Ω u w := hSsep u huS w hwS hne
      have haux_uw : auxDist P Ω u w ≤ (1 + 1 / 4) * frozenDist P c₀ u w :=
        ((hbig c₀ hc₀K₁).1 u w (hN₀_fr u hu) (hN₀_fr w hw)).2.2.2
      have hfr_uw : (2 / 5) * ρ ≤ frozenDist P c₀ u w := by linarith
      have hcoord_diff : ∀ k : Fin n,
          |((P c₀).T.mulVec (u.ofLp - w.ofLp)) k| < ρ / scale := by
        intro k
        have hqk : q u k = q w k := congrFun heq k
        have h1 : (q u k : ℝ) ≤ (((P c₀).T.mulVec (u.ofLp - c₀.ofLp)) k / ρ) * scale :=
          Int.floor_le _
        have h2 : (((P c₀).T.mulVec (u.ofLp - c₀.ofLp)) k / ρ) * scale < (q u k : ℝ) + 1 :=
          Int.lt_floor_add_one _
        have h3 : (q u k : ℝ) ≤ (((P c₀).T.mulVec (w.ofLp - c₀.ofLp)) k / ρ) * scale := by
          rw [hqk]; exact Int.floor_le _
        have h4 : (((P c₀).T.mulVec (w.ofLp - c₀.ofLp)) k / ρ) * scale < (q u k : ℝ) + 1 := by
          rw [hqk]; exact Int.lt_floor_add_one _
        have habs_lt : |(((P c₀).T.mulVec (u.ofLp - c₀.ofLp)) k / ρ) * scale -
            (((P c₀).T.mulVec (w.ofLp - c₀.ofLp)) k / ρ) * scale| < 1 :=
          abs_lt.mpr ⟨by linarith, by linarith⟩
        have hlin : ((P c₀).T.mulVec (u.ofLp - w.ofLp)) k =
            ((P c₀).T.mulVec (u.ofLp - c₀.ofLp)) k - ((P c₀).T.mulVec (w.ofLp - c₀.ofLp)) k := by
          have : u.ofLp - w.ofLp = (u.ofLp - c₀.ofLp) - (w.ofLp - c₀.ofLp) := by ext r; simp
          rw [this, Matrix.mulVec_sub]; rfl
        rw [hlin]
        have hfactor : (((P c₀).T.mulVec (u.ofLp - c₀.ofLp)) k / ρ) * scale -
            (((P c₀).T.mulVec (w.ofLp - c₀.ofLp)) k / ρ) * scale =
            (((P c₀).T.mulVec (u.ofLp - c₀.ofLp)) k - ((P c₀).T.mulVec (w.ofLp - c₀.ofLp)) k) *
              (scale / ρ) := by ring
        rw [hfactor, abs_mul, abs_of_pos (div_pos hscale_pos hρ_pos)] at habs_lt
        rw [lt_div_iff₀ hscale_pos]
        rw [← mul_div_assoc, div_lt_one hρ_pos] at habs_lt
        exact habs_lt
      have hsq_lt : frozenDist P c₀ u w ^ 2 < (ρ / 4) ^ 2 := by
        unfold frozenDist
        rw [EuclideanSpace.norm_sq_eq]
        have hsum_le : ∑ k : Fin n, ‖((P c₀).T.mulVec (u.ofLp - w.ofLp)) k‖ ^ 2 ≤
            (n : ℝ) * (ρ / scale) ^ 2 := by
          calc ∑ k : Fin n, ‖((P c₀).T.mulVec (u.ofLp - w.ofLp)) k‖ ^ 2
              ≤ ∑ _k : Fin n, (ρ / scale) ^ 2 := Finset.sum_le_sum fun k _ ↦ by
                rw [Real.norm_eq_abs]
                have hk := (hcoord_diff k).le
                nlinarith [abs_nonneg (((P c₀).T.mulVec (u.ofLp - w.ofLp)) k)]
            _ = (n : ℝ) * (ρ / scale) ^ 2 := by simp
        have hcoeff : (n : ℝ) * (ρ / scale) ^ 2 < (ρ / 4) ^ 2 := by
          dsimp only [scale]
          have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have h1 : (n : ℝ) < ((n : ℝ) + 1) ^ 2 := by nlinarith
          have h2 : (n : ℝ) * (ρ / (4 * ((n : ℝ) + 1))) ^ 2 =
              (n : ℝ) / ((n : ℝ) + 1) ^ 2 * (ρ / 4) ^ 2 := by
            field_simp [hden.ne']
          rw [h2]
          have hlt1 : (n : ℝ) / ((n : ℝ) + 1) ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hden)).mpr h1
          have hpos_r : 0 < (ρ / 4) ^ 2 := by positivity
          nlinarith
        exact lt_of_le_of_lt hsum_le hcoeff
      nlinarith
    have hcard_le : N₀.card ≤ box_nd.card := Finset.card_le_card_of_injOn q hq_maps hq_inj
    have hbox_card : box_nd.card = (2 * K_grid + 2) ^ n := by
      simp only [box_nd, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      simp only [box_1d, Int.card_Icc]
      omega
    have hlt_bound : N₀.card < chartColorBound n b := by
      dsimp only [chartColorBound]
      exact Nat.lt_succ_of_le (hcard_le.trans hbox_card.le)
    exact lt_of_lt_of_le hlt_bound ha_bound
  -- Step 4: Apply greedy coloring and package `ChartNetData`.
  obtain ⟨col, hcol⟩ := greedy_coloring_finset S adj hadj_symm a ha hdeg
  let ι := {c : EuclideanSpace ℝ (Fin n) // c ∈ S}
  refine ⟨{
    ι := ι
    instFintype := inferInstance
    ρ := ρ
    hρ_pos := hρ_pos
    center := fun i ↦ i.1
    hcenter_mem := fun i ↦ hKΩ (hSK i.1 i.2)
    hcenter_K := fun i ↦ hSK i.1 i.2
    hcover := by
      intro x hx
      obtain ⟨c, hcS, hxc⟩ := Set.mem_iUnion₂.mp (hS_cover hx)
      exact Set.mem_iUnion.mpr ⟨⟨c, hcS⟩, hxc⟩
    hsep := fun i j hij ↦ hSsep i.1 i.2 j.1 j.2 (fun h ↦ hij (Subtype.ext h))
    color := fun i ↦ col i.1
    hcolor_sep := fun i j hcij hij ↦ by
      by_contra hle
      push_neg at hle
      have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      exact hcol i.1 i.2 j.1 j.2 hne (Or.inl hle) hcij
    hcomp_net := fun i ↦ by
      have hbi := hbig i.1 (hK_K₁ (hSK i.1 i.2))
      refine ⟨fun x y hx hy ↦ ?_, fun x hxΩ hlt ↦ hbi.2 x hxΩ (by linarith)⟩
      have h1 := hbi.1 x y hx hy
      exact ⟨h1.1, h1.2.1, by linarith [h1.2.2.1], by linarith [h1.2.2.2]⟩
    hball_open := fun p hp i hpi ↦ by
      refine ⟨ρ / (4 * l_max), by positivity, fun x hx ↦ ?_⟩
      have hdx : dist x p ≤ ρ / (4 * l_max) := Metric.mem_closedBall.mp hx
      have hfr : frozenDist P p x p ≤ ρ / 4 := by
        have hup := (hstretch p (hK_K₁ hp) (x.ofLp - p.ofLp)).2
        have hdeq : ‖WithLp.toLp 2 (x.ofLp - p.ofLp)‖ = dist x p := by rw [dist_eq_norm]; rfl
        rw [hdeq] at hup
        have hmul : l_max * dist x p ≤ l_max * (ρ / (4 * l_max)) :=
          mul_le_mul_of_nonneg_left hdx hl_max_pos.le
        have hval : l_max * (ρ / (4 * l_max)) = ρ / 4 := by field_simp [hl_max_pos.ne']
        exact hup.trans (hval ▸ hmul)
      have hcmp := (hone p (hK_K₁ hp)).1 x p (by linarith) (by rw [hfrozen_self]; positivity)
      have hxΩ : x ∈ Ω := hcmp.1
      have haux_xp : auxDist P Ω x p ≤ (5 / 16 : ℝ) * ρ := by linarith [hcmp.2.2.2]
      have htri := auxDist_triangle P Ω hxΩ (hKΩ hp) (hKΩ (hSK i.1 i.2))
      linarith
    hF_osc := fun i x hx ↦ by
      have hciK : i.1 ∈ K := hSK i.1 i.2
      have hlow := (hstretch i.1 (hK_K₁ hciK) (x.ofLp - i.1.ofLp)).1
      have hdeq : ‖WithLp.toLp 2 (x.ofLp - i.1.ofLp)‖ = dist x i.1 := by rw [dist_eq_norm]; rfl
      rw [hdeq] at hlow
      have hρ_euc : 30 * b * ρ ≤ r_euc * l_min := by
        have h1 : ρ ≤ r_euc * l_min / (30 * b) := hρ_le_ρ₃.trans ((min_le_left _ _).trans (min_le_left _ _))
        rwa [le_div_iff₀ (by positivity : (0 : ℝ) < 30 * b), mul_comm] at h1
      have hdist_le : dist x i.1 ≤ r_euc := by
        unfold frozenDist at hx
        nlinarith
      have hx_K₁ : x ∈ K₁ := by
        have hx_cthick : x ∈ Metric.cthickening δ_K₁ K := by
          rw [Metric.mem_cthickening_iff]
          have h1 : Metric.infEDist x K ≤ edist x i.1 := Metric.infEDist_le_edist_of_mem hciK
          have h2 : edist x i.1 ≤ ENNReal.ofReal δ_K₁ := by
            rw [edist_dist]
            have hle_δ : dist x i.1 ≤ δ_K₁ :=
              (hdist_le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))).trans (by linarith)
            exact ENNReal.ofReal_le_ofReal hle_δ
          exact h1.trans h2
        exact interior_subset (hcthick_K₁ hx_cthick)
      have hdist_lt : dist x i.1 < r_F :=
        lt_of_le_of_lt (hdist_le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
          (half_lt_self hr_F_pos)
      exact hF_uc_spec x hx_K₁ i.1 (hK_K₁ hciK) hdist_lt
    hdist_eps := fun i x hx ↦ by
      have hciK : i.1 ∈ K := hSK i.1 i.2
      have hlow := (hstretch i.1 (hK_K₁ hciK) (x.ofLp - i.1.ofLp)).1
      have hdeq : ‖WithLp.toLp 2 (x.ofLp - i.1.ofLp)‖ = dist x i.1 := by rw [dist_eq_norm]; rfl
      rw [hdeq] at hlow
      have hρ_euc : 30 * b * ρ ≤ r_euc * l_min := by
        have h1 : ρ ≤ r_euc * l_min / (30 * b) := hρ_le_ρ₃.trans ((min_le_left _ _).trans (min_le_left _ _))
        rwa [le_div_iff₀ (by positivity : (0 : ℝ) < 30 * b), mul_comm] at h1
      have hdist_le : dist x i.1 ≤ r_euc := by unfold frozenDist at hx; nlinarith
      have hle : r_euc ≤ ε / 5 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    hρ_eps := by
      have h1 : ρ ≤ ε / (121 * b) := hρ_le_ρ₃.trans (min_le_right _ _)
      have h2 : 121 * b * ρ ≤ ε := by
        rwa [le_div_iff₀ (by positivity : (0 : ℝ) < 121 * b), mul_comm] at h1
      nlinarith
    hT_osc := fun i x hx ↦ by
      have hciK : i.1 ∈ K := hSK i.1 i.2
      have hlow := (hstretch i.1 (hK_K₁ hciK) (x.ofLp - i.1.ofLp)).1
      have hdeq : ‖WithLp.toLp 2 (x.ofLp - i.1.ofLp)‖ = dist x i.1 := by rw [dist_eq_norm]; rfl
      rw [hdeq] at hlow
      have hρ_euc : 30 * b * ρ ≤ r_euc * l_min := by
        have h1 : ρ ≤ r_euc * l_min / (30 * b) := hρ_le_ρ₃.trans ((min_le_left _ _).trans (min_le_left _ _))
        rwa [le_div_iff₀ (by positivity : (0 : ℝ) < 30 * b), mul_comm] at h1
      have hdist_le : dist x i.1 ≤ r_euc := by unfold frozenDist at hx; nlinarith
      have hx_K₁ : x ∈ K₁ := by
        have hx_cthick : x ∈ Metric.cthickening δ_K₁ K := by
          rw [Metric.mem_cthickening_iff]
          have h1 : Metric.infEDist x K ≤ edist x i.1 := Metric.infEDist_le_edist_of_mem hciK
          have h2 : edist x i.1 ≤ ENNReal.ofReal δ_K₁ := by
            rw [edist_dist]
            have hle_δ : dist x i.1 ≤ δ_K₁ :=
              (hdist_le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))).trans (by linarith)
            exact ENNReal.ofReal_le_ofReal hle_δ
          exact h1.trans h2
        exact interior_subset (hcthick_K₁ hx_cthick)
      have hdist_lt : dist x i.1 < r_T :=
        lt_of_le_of_lt (hdist_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
          (half_lt_self hr_T_pos)
      have hentry := hT_uc_spec x hx_K₁ i.1 (hK_K₁ hciK) hdist_lt
      have hTinv_le : ∀ y ∈ K₁, ∀ v : Fin n → ℝ,
          l_min * ‖WithLp.toLp 2 ((P y).T⁻¹.mulVec v)‖ ≤ ‖WithLp.toLp 2 v‖ := fun y hy v ↦ by
        have hunit : IsUnit (P y).T := by
          rw [← Matrix.mulVec_injective_iff_isUnit]
          intro u₁ u₂ hu; by_contra hne
          have hpos := (P y).hT_pos (u₁ - u₂) (sub_ne_zero.mpr hne)
          rw [Matrix.mulVec_sub, hu, sub_self, dotProduct_zero] at hpos
          exact lt_irrefl 0 hpos
        have hmul := Matrix.mul_nonsing_inv (P y).T ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
        have h1 := (hstretch y hy ((P y).T⁻¹.mulVec v)).1
        rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec] at h1
        exact h1
      have hcoef : ((n : ℝ) + (n : ℝ)) * (δ_osc * l_min / ((n : ℝ) + (n : ℝ) + 1)) ≤ δ_osc * l_min := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + (n : ℝ) + 1)]
        nlinarith [Nat.cast_nonneg (α := ℝ) n, mul_pos hδ_osc hl_min]
      refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
      · have h1 := matrix_mulVec_norm_le_of_entry_le ((P x).T - (P i.1).T)
          (δ_osc * l_min / ((n : ℝ) + (n : ℝ) + 1)) (by positivity) hentry ((P i.1).T⁻¹.mulVec v)
        have h2 := hTinv_le i.1 (hK_K₁ hciK) v
        rw [← Matrix.mulVec_mulVec]
        have h3 : ‖WithLp.toLp 2 (((P x).T - (P i.1).T).mulVec ((P i.1).T⁻¹.mulVec v))‖ ≤
            δ_osc * l_min * ‖WithLp.toLp 2 ((P i.1).T⁻¹.mulVec v)‖ :=
          h1.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
        nlinarith
      · have hentry' : ∀ r c, |((P i.1).T - (P x).T) r c| ≤ δ_osc * l_min / ((n : ℝ) + (n : ℝ) + 1) := fun r c ↦ by
          simpa [Matrix.sub_apply, abs_sub_comm] using hentry r c
        have h1 := matrix_mulVec_norm_le_of_entry_le ((P i.1).T - (P x).T)
          (δ_osc * l_min / ((n : ℝ) + (n : ℝ) + 1)) (by positivity) hentry' ((P x).T⁻¹.mulVec v)
        have h2 := hTinv_le x hx_K₁ v
        rw [← Matrix.mulVec_mulVec]
        have h3 : ‖WithLp.toLp 2 (((P i.1).T - (P x).T).mulVec ((P x).T⁻¹.mulVec v))‖ ≤
            δ_osc * l_min * ‖WithLp.toLp 2 ((P x).T⁻¹.mulVec v)‖ :=
          h1.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
        nlinarith
    hJ_osc := fun i x hx ↦ by
      have hciK : i.1 ∈ K := hSK i.1 i.2
      have hlow := (hstretch i.1 (hK_K₁ hciK) (x.ofLp - i.1.ofLp)).1
      have hdeq : ‖WithLp.toLp 2 (x.ofLp - i.1.ofLp)‖ = dist x i.1 := by rw [dist_eq_norm]; rfl
      rw [hdeq] at hlow
      have hρ_euc : 30 * b * ρ ≤ r_euc * l_min := by
        have h1 : ρ ≤ r_euc * l_min / (30 * b) := hρ_le_ρ₃.trans ((min_le_left _ _).trans (min_le_left _ _))
        rwa [le_div_iff₀ (by positivity : (0 : ℝ) < 30 * b), mul_comm] at h1
      have hdist_le : dist x i.1 ≤ r_euc := by unfold frozenDist at hx; nlinarith
      have hx_K₁ : x ∈ K₁ := by
        have hx_cthick : x ∈ Metric.cthickening δ_K₁ K := by
          rw [Metric.mem_cthickening_iff]
          have h1 : Metric.infEDist x K ≤ edist x i.1 := Metric.infEDist_le_edist_of_mem hciK
          have h2 : edist x i.1 ≤ ENNReal.ofReal δ_K₁ := by
            rw [edist_dist]
            have hle_δ : dist x i.1 ≤ δ_K₁ :=
              (hdist_le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))).trans (by linarith)
            exact ENNReal.ofReal_le_ofReal hle_δ
          exact h1.trans h2
        exact interior_subset (hcthick_K₁ hx_cthick)
      have hdist_lt : dist x i.1 < r_J :=
        lt_of_le_of_lt (hdist_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
          (half_lt_self hr_J_pos)
      have hentry := hJ_uc_spec x hx_K₁ i.1 (hK_K₁ hciK) hdist_lt
      have hTinv_le : ∀ v : Fin n → ℝ,
          l_min * ‖WithLp.toLp 2 ((P x).T⁻¹.mulVec v)‖ ≤ ‖WithLp.toLp 2 v‖ := fun v ↦ by
        have hunit : IsUnit (P x).T := by
          rw [← Matrix.mulVec_injective_iff_isUnit]
          intro u₁ u₂ hu; by_contra hne
          have hpos := (P x).hT_pos (u₁ - u₂) (sub_ne_zero.mpr hne)
          rw [Matrix.mulVec_sub, hu, sub_self, dotProduct_zero] at hpos
          exact lt_irrefl 0 hpos
        have hmul := Matrix.mul_nonsing_inv (P x).T ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
        have h1 := (hstretch x hx_K₁ ((P x).T⁻¹.mulVec v)).1
        rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec] at h1
        exact h1
      have hcoef : ((1 / l_min) ^ 2 + (1 / l_min) + 1) * (((N : ℝ) + (n : ℝ)) *
          (δ_osc / (((N : ℝ) + (n : ℝ) + 1) * ((1 / l_min) ^ 2 + (1 / l_min) + 1)))) ≤ δ_osc := by
        have hden : (0 : ℝ) < ((N : ℝ) + (n : ℝ) + 1) * ((1 / l_min) ^ 2 + (1 / l_min) + 1) := by positivity
        rw [mul_div_assoc', mul_div_assoc', div_le_iff₀ hden]
        nlinarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) n,
          (by positivity : 0 ≤ (1 / l_min) ^ 2 + (1 / l_min) + 1)]
      refine ⟨1 / l_min, by positivity, fun v ↦ ?_, fun v ↦ ?_⟩
      · rw [one_div, inv_mul_eq_div, le_div_iff₀ hl_min, mul_comm]; exact hTinv_le v
      · have h1 := matrix_mulVec_norm_le_of_entry_le ((P x).J - (P i.1).J)
          (δ_osc / (((N : ℝ) + (n : ℝ) + 1) * ((1 / l_min) ^ 2 + (1 / l_min) + 1))) (by positivity) hentry v
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 / l_min) ^ 2 + (1 / l_min) + 1)
        calc ((1 / l_min) ^ 2 + (1 / l_min) + 1) * ‖WithLp.toLp 2 (((P x).J - (P i.1).J).mulVec v)‖
            ≤ (((1 / l_min) ^ 2 + (1 / l_min) + 1) * (((N : ℝ) + (n : ℝ)) *
                (δ_osc / (((N : ℝ) + (n : ℝ) + 1) * ((1 / l_min) ^ 2 + (1 / l_min) + 1))))) * ‖WithLp.toLp 2 v‖ := by
              linarith
          _ ≤ δ_osc * ‖WithLp.toLp 2 v‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
    hF_taylor := fun i x hx ↦ by
      have hciK : i.1 ∈ K := hSK i.1 i.2
      have hlow := (hstretch i.1 (hK_K₁ hciK) (x.ofLp - i.1.ofLp)).1
      have hdeq : ‖WithLp.toLp 2 (x.ofLp - i.1.ofLp)‖ = dist x i.1 := by rw [dist_eq_norm]; rfl
      rw [hdeq] at hlow
      have hρ_euc : 30 * b * ρ ≤ r_euc * l_min := by
        have h1 : ρ ≤ r_euc * l_min / (30 * b) := hρ_le_ρ₃.trans ((min_le_left _ _).trans (min_le_left _ _))
        rwa [le_div_iff₀ (by positivity : (0 : ℝ) < 30 * b), mul_comm] at h1
      have hdist_le : dist x i.1 ≤ r_euc := by unfold frozenDist at hx; nlinarith
      have hball_sub : Metric.closedBall i.1 r_euc ⊆ K₁ := fun y hy ↦ by
        have hy_cthick : y ∈ Metric.cthickening δ_K₁ K := by
          rw [Metric.mem_cthickening_iff]
          have h1 : Metric.infEDist y K ≤ edist y i.1 := Metric.infEDist_le_edist_of_mem hciK
          have h2 : edist y i.1 ≤ ENNReal.ofReal δ_K₁ := by
            rw [edist_dist]
            have hle_δ : dist y i.1 ≤ δ_K₁ :=
              ((Metric.mem_closedBall.mp hy).trans
                ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))).trans (by linarith)
            exact ENNReal.ofReal_le_ofReal hle_δ
          exact h1.trans h2
        exact interior_subset (hcthick_K₁ hy_cthick)
      let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N) :=
        fun y ↦ F y - F i.1 - fderiv ℝ F i.1 (y - i.1)
      have hg_diff : ∀ y ∈ Metric.closedBall i.1 r_euc,
          HasFDerivAt g (fderiv ℝ F y - fderiv ℝ F i.1) y := fun y hy ↦ by
        have hyΩ : y ∈ Ω := hK₁_sub (hball_sub hy)
        have hF_diff : HasFDerivAt F (fderiv ℝ F y) y :=
          (hF.differentiableOn (by norm_num) y hyΩ).differentiableAt (hΩ.mem_nhds hyΩ) |>.hasFDerivAt
        have hlin : HasFDerivAt (fun z ↦ fderiv ℝ F i.1 (z - i.1)) (fderiv ℝ F i.1) y := by
          have := (fderiv ℝ F i.1).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const i.1)
          simpa [Function.comp_def] using this
        exact (hF_diff.sub_const (F i.1)).sub hlin
      let C_DF : ℝ := δ_osc * min 1 l_min * l_min / (30 * b)
      have hg_bound : ∀ y ∈ Metric.closedBall i.1 r_euc, ‖fderiv ℝ F y - fderiv ℝ F i.1‖ ≤ C_DF := fun y hy ↦ by
        have hy_lt : dist y i.1 < r_DF :=
          lt_of_le_of_lt ((Metric.mem_closedBall.mp hy).trans
            ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))) (half_lt_self hr_DF_pos)
        rw [← dist_eq_norm]
        exact (hDF_uc_spec y (hball_sub hy) i.1 (hK_K₁ hciK) hy_lt).le
      have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := g) (f' := fun y ↦ fderiv ℝ F y - fderiv ℝ F i.1) (s := Metric.closedBall i.1 r_euc) (C := C_DF)
        (fun y hy ↦ (hg_diff y hy).hasFDerivWithinAt) hg_bound (convex_closedBall i.1 r_euc)
        (Metric.mem_closedBall_self hr_euc_pos.le) (Metric.mem_closedBall.mpr hdist_le)
      have hg0 : g i.1 = 0 := by simp [g]
      rw [hg0, sub_zero] at hmvt
      have hgx_le : ‖g x‖ ≤ δ_osc * min 1 l_min * ρ := by
        have hdist_ρ : ‖x - i.1‖ ≤ 30 * b * ρ / l_min := by
          rw [le_div_iff₀ hl_min]
          have : ‖x - i.1‖ = dist x i.1 := (dist_eq_norm x i.1).symm
          rw [this]; unfold frozenDist at hx; linarith
        have hmul : C_DF * ‖x - i.1‖ ≤ C_DF * (30 * b * ρ / l_min) :=
          mul_le_mul_of_nonneg_left hdist_ρ (by positivity)
        have hval : C_DF * (30 * b * ρ / l_min) = δ_osc * min 1 l_min * ρ := by
          dsimp only [C_DF]
          field_simp [hl_min.ne', hb.ne']
        exact hmvt.trans (hval ▸ hmul)
      refine ⟨hgx_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hδ_osc.le) hρ_pos.le |>.trans (by rw [mul_one])), ?_⟩
      -- Bound `‖T_i⁻¹ J_iᵀ (g x)‖ ≤ (1 / l_min) * ‖g x‖ ≤ δ_osc * ρ`.
      have hJT_le : ‖WithLp.toLp 2 ((P i.1).Jᵀ.mulVec (g x).ofLp)‖ ≤ ‖g x‖ := by
        let u := (P i.1).Jᵀ.mulVec (g x).ofLp
        have hu_sq : dotProduct u u = dotProduct (g x).ofLp ((P i.1).J.mulVec u) := by
          dsimp only [u]
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm, Matrix.transpose_transpose]
        have hJu : dotProduct ((P i.1).J.mulVec u) ((P i.1).J.mulVec u) = dotProduct u u := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, (P i.1).hJ, Matrix.one_mulVec]
        have hcs : dotProduct (g x).ofLp ((P i.1).J.mulVec u) ^ 2 ≤
            dotProduct (g x).ofLp (g x).ofLp * dotProduct ((P i.1).J.mulVec u) ((P i.1).J.mulVec u) := by
          simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) (g x).ofLp ((P i.1).J.mulVec u)
        rw [← hu_sq, hJu] at hcs
        have hsq : dotProduct u u ≤ dotProduct (g x).ofLp (g x).ofLp := by
          by_cases h0 : dotProduct u u = 0
          · rw [h0]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
          · have hpos : 0 < dotProduct u u := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (Ne.symm h0)
            nlinarith
        have hsq2 : ‖WithLp.toLp 2 u‖ ^ 2 ≤ ‖g x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
        nlinarith [norm_nonneg (WithLp.toLp 2 u), norm_nonneg (g x)]
      have hTinv_le : l_min * ‖WithLp.toLp 2 ((P i.1).T⁻¹.mulVec ((P i.1).Jᵀ.mulVec (g x).ofLp))‖ ≤
          ‖WithLp.toLp 2 ((P i.1).Jᵀ.mulVec (g x).ofLp)‖ := by
        have hunit : IsUnit (P i.1).T := by
          rw [← Matrix.mulVec_injective_iff_isUnit]
          intro u₁ u₂ hu; by_contra hne
          have hpos := (P i.1).hT_pos (u₁ - u₂) (sub_ne_zero.mpr hne)
          rw [Matrix.mulVec_sub, hu, sub_self, dotProduct_zero] at hpos
          exact lt_irrefl 0 hpos
        have hmul := Matrix.mul_nonsing_inv (P i.1).T ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
        have h1 := (hstretch i.1 (hK_K₁ hciK) ((P i.1).T⁻¹.mulVec ((P i.1).Jᵀ.mulVec (g x).ofLp))).1
        rw [Matrix.mulVec_mulVec _ (P i.1).T (P i.1).T⁻¹, hmul, Matrix.one_mulVec] at h1
        exact h1
      have hgx_lmin : ‖g x‖ ≤ δ_osc * l_min * ρ :=
        hgx_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hδ_osc.le) hρ_pos.le)
      nlinarith
    activeC := fun i ↦
      Finset.univ.filter fun α : Fin numC ↦
        ∃ x ∈ K, auxDist P Ω x i.1 ≤ 2 * ρ ∧ x ∈ domC α
    hactiveC_card := fun i ↦ by
      obtain ⟨p, hpK, hp_spec⟩ := hr_dom_spec i.1 (hSK i.1 i.2)
      have hsub : (Finset.univ.filter fun α : Fin numC ↦
          ∃ x ∈ K, auxDist P Ω x i.1 ≤ 2 * ρ ∧ x ∈ domC α) ⊆
          (Finset.univ.filter fun α : Fin numC ↦ p ∈ domC α) := by
        intro α hα
        rw [Finset.mem_filter] at hα ⊢
        refine ⟨Finset.mem_univ α, hp_spec α ?_⟩
        obtain ⟨x, hxK, hxaux, hxdom⟩ := hα.2
        have hfr : frozenDist P x i.1 x ≤ 4 * ρ :=
          (hfour x (hK_K₁ hxK)).2 i.1 (hKΩ (hSK i.1 i.2)) (by linarith)
        have hlow := (hstretch x (hK_K₁ hxK) (i.1.ofLp - x.ofLp)).1
        have hdeq : ‖WithLp.toLp 2 (i.1.ofLp - x.ofLp)‖ = dist x i.1 := by rw [dist_comm, dist_eq_norm]; rfl
        rw [hdeq] at hlow
        have hρ_euc4 : 4 * ρ ≤ r_euc * l_min := by
          have h1 : ρ ≤ r_euc * l_min / 4 := hρ_le_ρ₃.trans ((min_le_left _ _).trans (min_le_right _ _))
          linarith
        have hdist_le : dist x i.1 ≤ r_dom := by
          have h1 : dist x i.1 ≤ r_euc := by unfold frozenDist at hfr; nlinarith
          exact h1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)) |>.trans (by linarith))
        exact ⟨x, Metric.mem_closedBall.mpr hdist_le, hxdom⟩
      have hcard_le := Finset.card_le_card hsub
      have hncard : (Finset.univ.filter fun α : Fin numC ↦ p ∈ domC α).card =
          Set.ncard {α : Fin numC | p ∈ domC α} := by
        rw [← Set.ncard_coe_finset]
        congr 1; ext α; simp
      rw [hncard] at hcard_le
      exact hcard_le.trans (hm p (hKΩ hpK))
    hactiveC_mem := fun i α x hxK hxaux hxdom ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ α, x, hxK, hxaux, hxdom⟩
    sampleC := fun i α ↦
      if hα : ∃ x ∈ K, auxDist P Ω x i.1 ≤ 2 * ρ ∧ x ∈ domC α then hα.choose else i.1
    hsampleC_mem := fun i α hα ↦ by
      have hex : ∃ x ∈ K, auxDist P Ω x i.1 ≤ 2 * ρ ∧ x ∈ domC α := (Finset.mem_filter.mp hα).2
      simp only [dite_eq_left hex]
      obtain ⟨hxK, hxaux, hxdom⟩ := hex.choose_spec
      exact ⟨hxdom, hxK, hxaux⟩
    hconstr_osc := fun i α hα x hxK hxaux hxdom ↦ by
      have hex : ∃ z ∈ K, auxDist P Ω z i.1 ≤ 2 * ρ ∧ z ∈ domC α := (Finset.mem_filter.mp hα).2
      set y := if h : ∃ z ∈ K, auxDist P Ω z i.1 ≤ 2 * ρ ∧ z ∈ domC α then h.choose else i.1
      have hy_eq : y = hex.choose := dif_pos hex
      obtain ⟨hyK, hyaux, hydom⟩ := hex.choose_spec
      rw [← hy_eq] at hyK hyaux hydom
      have hρ_euc4 : 4 * ρ ≤ r_euc * l_min := by
        have h1 : ρ ≤ r_euc * l_min / 4 := hρ_le_ρ₃.trans ((min_le_left _ _).trans (min_le_right _ _))
        linarith
      have hx_dist : dist x i.1 ≤ r_euc := by
        have hfr : frozenDist P x i.1 x ≤ 4 * ρ :=
          (hfour x (hK_K₁ hxK)).2 i.1 (hKΩ (hSK i.1 i.2)) (by linarith)
        have hlow := (hstretch x (hK_K₁ hxK) (i.1.ofLp - x.ofLp)).1
        have hdeq : ‖WithLp.toLp 2 (i.1.ofLp - x.ofLp)‖ = dist x i.1 := by rw [dist_comm, dist_eq_norm]; rfl
        rw [hdeq] at hlow
        unfold frozenDist at hfr; nlinarith
      have hy_dist : dist y i.1 ≤ r_euc := by
        have hfr : frozenDist P y i.1 y ≤ 4 * ρ :=
          (hfour y (hK_K₁ hyK)).2 i.1 (hKΩ (hSK i.1 i.2)) (by linarith)
        have hlow := (hstretch y (hK_K₁ hyK) (i.1.ofLp - y.ofLp)).1
        have hdeq : ‖WithLp.toLp 2 (i.1.ofLp - y.ofLp)‖ = dist y i.1 := by rw [dist_comm, dist_eq_norm]; rfl
        rw [hdeq] at hlow
        unfold frozenDist at hfr; nlinarith
      have hxy_lt : dist x y < r_C := by
        have hle : r_euc ≤ r_C / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        have htri := dist_triangle_right x y i.1
        linarith
      have hspec := hr_C_spec α x ⟨hxdom, hK_K₁ hxK⟩ y ⟨hydom, hK_K₁ hyK⟩
      exact ⟨M_H α, hM_H_nn α, hspec.1, (hspec.2 hxy_lt).1, (hspec.2 hxy_lt).2.1, (hspec.2 hxy_lt).2.2⟩
    M_trans := 30 * b
    hM_trans := by positivity
    trans := fun i j ↦ qUTranslation (fun k ↦ ((P i.1).T.mulVec (j.1.ofLp - i.1.ofLp)) k / ρ)
    htrans_compact := fun i j hdist ↦ by
      have hfr : frozenDist P i.1 j.1 i.1 ≤ 30 * b * ρ :=
        (hbig i.1 (hK_K₁ (hSK i.1 i.2))).2 j.1 (hKΩ (hSK j.1 j.2)) (by nlinarith)
      apply qUTranslation_within _ (30 * b) (by positivity)
      have hscale_norm : ‖WithLp.toLp 2 (fun k ↦ ((P i.1).T.mulVec (j.1.ofLp - i.1.ofLp)) k / ρ)‖ =
          frozenDist P i.1 j.1 i.1 / ρ := by
        have heq : WithLp.toLp 2 (fun k ↦ ((P i.1).T.mulVec (j.1.ofLp - i.1.ofLp)) k / ρ) =
            ρ⁻¹ • WithLp.toLp 2 ((P i.1).T.mulVec (j.1.ofLp - i.1.ofLp)) := by
          ext k; simp [div_eq_inv_mul]
        rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le), inv_mul_eq_div]
        rfl
      rw [hscale_norm, div_le_iff₀ hρ_pos]
      exact hfr
    X_chart := fun _ _ ↦ 1
    C_chart := fun _ _ ↦ 0
    hX_chart := fun _ _ ↦ by simp [isometrySpace]
    hC_chart := fun _ _ ↦ by simp [resolventClosure]
  }⟩

/-- **Step 8.3 data (§3, p. 9, "Списки и порядок")**: Polytope decomposition of the sawtooth
fold on `[-3, 3]^n`, its piecewise-affine null-graph map `G_fold`, and its finite vertex mark
list `𝒜_h` with `a'`-coloring (`> 10 R₀ h` separation in `u`). Non-vacuous: `hpoly_cover` +
`hverts_nonempty` guarantee `s > 0` and full coverage of `[-3, 3]^n`. -/
structure SawtoothMarkData (n N a' : ℕ) (R₀ h : ℝ) where
  s : ℕ
  marks : Fin s → QSpace n N
  markColor : Fin s → Fin a'
  hshort : ∀ l₁ l₂ : Fin s, 0 ≤ QForm (marks l₁ - marks l₂)
  hcolor_sep : ∀ l₁ l₂ : Fin s, markColor l₁ = markColor l₂ → l₁ ≠ l₂ →
    10 * R₀ * h < ‖WithLp.toLp 2 ((marks l₁).1 - (marks l₂).1)‖
  polytopes : Finset (Set (Fin n → ℝ))
  hpoly_cover : {u : Fin n → ℝ | ∀ k : Fin n, |u k| ≤ 3} ⊆ ⋃ Q ∈ polytopes, Q
  hpoly_geom : ∀ Q ∈ polytopes, IsClosed Q ∧ Convex ℝ Q
  verts : Set (Fin n → ℝ) → Finset (Fin s)
  hverts_nonempty : ∀ Q ∈ polytopes, (verts Q).Nonempty
  hverts_hull : ∀ Q ∈ polytopes,
    Q = convexHull ℝ {u : Fin n → ℝ | ∃ l ∈ verts Q, (marks l).1 = u}
  G_fold : (Fin n → ℝ) → QSpace n N
  hG_proj : ∀ u : Fin n → ℝ, (G_fold u).1 = u
  hG_cont : ContinuousOn G_fold {u : Fin n → ℝ | ∀ k : Fin n, |u k| ≤ 3}
  pieceGraph : Set (Fin n → ℝ) → NullGraph n N
  hG_piece : ∀ Q ∈ polytopes, ∀ u ∈ Q,
    G_fold u = (u, (pieceGraph Q).B.mulVec u + (pieceGraph Q).b,
      (pieceGraph Q).Z.mulVec u + (pieceGraph Q).e)
  hG_verts : ∀ Q ∈ polytopes, ∀ l ∈ verts Q, G_fold (marks l).1 = marks l
  hmarks_u_bound : ∀ l : Fin s, ∀ k : Fin n, |(marks l).1 k| ≤ 3 + 2 * h
  hmarks_tube : ∀ l : Fin s,
    ‖WithLp.toLp 2 ((marks l).2.1 - (1 / 2 : ℝ) • (marks l).1)‖ ≤ ((n : ℝ) + 1) * h ∧
    ‖WithLp.toLp 2 (marks l).2.2‖ ≤ h
  hG_lip : ∀ u₁ u₂ : Fin n → ℝ,
    ‖WithLp.toLp 2 ((G_fold u₁).2.1 - (G_fold u₂).2.1)‖ ≤ ((n : ℝ) + 1) ^ 2 * ‖WithLp.toLp 2 (u₁ - u₂)‖ ∧
    ‖WithLp.toLp 2 ((G_fold u₁).2.2 - (G_fold u₂).2.2)‖ ≤ (2 * (n : ℝ) + 2) * ‖WithLp.toLp 2 (u₁ - u₂)‖
  hG_zero : ‖WithLp.toLp 2 (G_fold 0).2.1‖ ≤ ((n : ℝ) + 1) * h ∧
    ‖WithLp.toLp 2 (G_fold 0).2.2‖ ≤ h

/-- Auxiliary 1D sawtooth wave `z(x) = foldP (√2) (√2) h x`: affine with slope `±√2` on every
half-period `[m * (h / 2), (m + 1) * (h / 2)]` and globally `√2`-Lipschitz. -/
private lemma foldP_sqrt2_affine_on_half_cell (h : ℝ) (hh : 0 < h) (m : ℤ)
    (x : ℝ) (hx1 : (m : ℝ) * (h / 2) ≤ x) (hx2 : x ≤ ((m : ℝ) + 1) * (h / 2)) :
    foldP (Real.sqrt 2) (Real.sqrt 2) h x =
      if Even m then
        -(Real.sqrt 2) * x + Real.sqrt 2 * ((m / 2 : ℤ) : ℝ) * h
      else
        Real.sqrt 2 * x - Real.sqrt 2 * (((m / 2 : ℤ) + 1 : ℤ) : ℝ) * h := by
  have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  by_cases hm : Even m
  · rw [if_pos hm]
    obtain ⟨q, rfl⟩ := hm
    have hq_div : (q + q) / 2 = q := by omega
    rw [hq_div]
    have hx_lo : (q : ℝ) * h ≤ x := by push_cast at hx1; linarith
    have hx_hi : x ≤ (q : ℝ) * h + h / 2 := by push_cast at hx2; linarith
    have hfl : ⌊x / h⌋ = q := by
      rw [Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ hh]; linarith
      · rw [div_lt_iff₀ hh]; linarith
    have hph : foldPhase h x = x - (q : ℝ) * h := by
      simp only [foldPhase, Int.fract, hfl]
      field_simp [hh.ne']
    rw [foldP, hph, max_eq_left]
    · ring
    · nlinarith
  · rw [if_neg hm]
    have hodd : Odd m := Int.not_even_iff_odd.mp hm
    obtain ⟨q, rfl⟩ := hodd
    have hq_div : (2 * q + 1) / 2 = q := by omega
    rw [hq_div]
    have hx_lo : (q : ℝ) * h + h / 2 ≤ x := by push_cast at hx1; linarith
    have hx_hi : x ≤ ((q : ℝ) + 1) * h := by push_cast at hx2; linarith
    rcases eq_or_lt_of_le hx_hi with rfl | hx_lt
    · have hfl : ⌊(((q : ℝ) + 1) * h) / h⌋ = q + 1 := by
        rw [mul_div_cancel_right₀ _ hh.ne', show ((q : ℝ) + 1) = ((q + 1 : ℤ) : ℝ) by push_cast; ring,
          Int.floor_intCast]
      have hph : foldPhase h (((q : ℝ) + 1) * h) = 0 := by
        rw [foldPhase, Int.fract, hfl, mul_div_cancel_right₀ _ hh.ne']
        push_cast; ring
      rw [foldP, hph, max_eq_left]
      · push_cast; ring
      · nlinarith
    · have hfl : ⌊x / h⌋ = q := by
        rw [Int.floor_eq_iff]
        constructor
        · rw [le_div_iff₀ hh]; linarith
        · rw [div_lt_iff₀ hh]; linarith
      have hph : foldPhase h x = x - (q : ℝ) * h := by
        simp only [foldPhase, Int.fract, hfl]
        field_simp [hh.ne']
      rw [foldP, hph, max_eq_right]
      · push_cast; ring
      · nlinarith

private lemma foldP_sqrt2_lipschitz (h : ℝ) (hh : 0 < h) (x y : ℝ) :
    |foldP (Real.sqrt 2) (Real.sqrt 2) h x - foldP (Real.sqrt 2) (Real.sqrt 2) h y| ≤
      Real.sqrt 2 * |x - y| := by
  have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  -- First, bound `foldP (√2) (√2) h z ∈ [-√2 * h / 2, 0]`.
  have hrange : ∀ z : ℝ, -(Real.sqrt 2) * (h / 2) ≤ foldP (Real.sqrt 2) (Real.sqrt 2) h z ∧
      foldP (Real.sqrt 2) (Real.sqrt 2) h z ≤ 0 := by
    intro z
    obtain ⟨hp0, hp1⟩ := foldPhase_bounds h z hh
    rw [foldP]
    constructor
    · by_cases hhalf : foldPhase h z ≤ h / 2
      · exact le_trans (by nlinarith) (le_max_left _ _)
      · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact max_le (by nlinarith) (by nlinarith)
  -- WLOG `x ≤ y`.
  suffices hle : ∀ a b : ℝ, a ≤ b →
      |foldP (Real.sqrt 2) (Real.sqrt 2) h a - foldP (Real.sqrt 2) (Real.sqrt 2) h b| ≤
        Real.sqrt 2 * (b - a) by
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hle x y hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx), abs_sub_comm]
      exact hle y x hyx
  intro a b hab
  by_cases hfar : h / 2 ≤ b - a
  · have ha := hrange a
    have hb := hrange b
    rw [abs_le]
    constructor <;> nlinarith
  · push_neg at hfar
    let ma : ℤ := ⌊a / (h / 2)⌋
    let mb : ℤ := ⌊b / (h / 2)⌋
    have hma_lo : (ma : ℝ) * (h / 2) ≤ a := by
      have := Int.floor_le (a / (h / 2))
      rwa [le_div_iff₀ (half_pos hh)] at this
    have hma_hi : a ≤ ((ma : ℝ) + 1) * (h / 2) := by
      have := (Int.lt_floor_add_one (a / (h / 2))).le
      rwa [div_le_iff₀ (half_pos hh)] at this
    have hmb_lo : (mb : ℝ) * (h / 2) ≤ b := by
      have := Int.floor_le (b / (h / 2))
      rwa [le_div_iff₀ (half_pos hh)] at this
    have hmb_hi : b ≤ ((mb : ℝ) + 1) * (h / 2) := by
      have := (Int.lt_floor_add_one (b / (h / 2))).le
      rwa [div_le_iff₀ (half_pos hh)] at this
    have hma_le_mb : ma ≤ mb := Int.floor_mono (div_le_div_of_nonneg_right hab (half_pos hh).le)
    have hmb_le : mb ≤ ma + 1 := by
      have h1 : b / (h / 2) < (ma : ℝ) + 2 := by
        rw [div_lt_iff₀ (half_pos hh)]
        linarith
      have h2 : (mb : ℝ) < (ma : ℝ) + 2 := lt_of_le_of_lt (Int.floor_le _) h1
      have h3 : mb < ma + 2 := by exact_mod_cast h2
      omega
    have hfa := foldP_sqrt2_affine_on_half_cell h hh ma a hma_lo hma_hi
    have hfb := foldP_sqrt2_affine_on_half_cell h hh mb b hmb_lo hmb_hi
    rcases eq_or_lt_of_le hma_le_mb with heq | hlt
    · rw [← heq] at hfb
      rw [hfa, hfb]
      by_cases hm : Even ma
      · simp only [hm, ↓reduceIte]; rw [abs_le]; constructor <;> nlinarith
      · simp only [hm, ↓reduceIte]; rw [abs_le]; constructor <;> nlinarith
    · have hmb_eq : mb = ma + 1 := by omega
      let mid : ℝ := ((ma : ℝ) + 1) * (h / 2)
      have ha_mid : a ≤ mid := hma_hi
      have hmid_b : mid ≤ b := by rw [hmb_eq] at hmb_lo; push_cast at hmb_lo; exact hmb_lo
      have hfmid1 := foldP_sqrt2_affine_on_half_cell h hh ma mid (by dsimp only [mid]; linarith) le_rfl
      have hfmid2 := foldP_sqrt2_affine_on_half_cell h hh mb mid
        (by rw [hmb_eq]; dsimp only [mid]; push_cast; linarith)
        (by rw [hmb_eq]; dsimp only [mid]; push_cast; linarith)
      have h1 : |foldP (Real.sqrt 2) (Real.sqrt 2) h a - foldP (Real.sqrt 2) (Real.sqrt 2) h mid| ≤
          Real.sqrt 2 * (mid - a) := by
        rw [hfa, hfmid1]
        by_cases hm : Even ma
        · simp only [hm, ↓reduceIte]; rw [abs_le]; constructor <;> nlinarith
        · simp only [hm, ↓reduceIte]; rw [abs_le]; constructor <;> nlinarith
      have h2 : |foldP (Real.sqrt 2) (Real.sqrt 2) h mid - foldP (Real.sqrt 2) (Real.sqrt 2) h b| ≤
          Real.sqrt 2 * (b - mid) := by
        rw [hfmid2, hfb]
        by_cases hm : Even mb
        · simp only [hm, ↓reduceIte]; rw [abs_le]; constructor <;> nlinarith
        · simp only [hm, ↓reduceIte]; rw [abs_le]; constructor <;> nlinarith
      have htri := abs_sub_le (foldP (Real.sqrt 2) (Real.sqrt 2) h a)
        (foldP (Real.sqrt 2) (Real.sqrt 2) h mid) (foldP (Real.sqrt 2) (Real.sqrt 2) h b)
      linarith

/-- Any closed axis-aligned box `∏_k [a_k, b_k]` equals the convex hull of its `2^n` corners. -/
private lemma box_eq_convexHull_corners {n : ℕ} (a b : Fin n → ℝ) (hab : ∀ k, a k ≤ b k) :
    (Set.pi Set.univ fun k : Fin n ↦ Set.Icc (a k) (b k)) =
      convexHull ℝ (Set.range fun σ : Fin n → Bool ↦ fun k : Fin n ↦ if σ k then b k else a k) := by
  let corner : (Fin n → Bool) → (Fin n → ℝ) := fun σ k ↦ if σ k then b k else a k
  apply Set.Subset.antisymm
  · intro u hu
    let t : Fin n → ℝ := fun k ↦ if a k = b k then 0 else (u k - a k) / (b k - a k)
    have ht0 : ∀ k, 0 ≤ t k := fun k ↦ by
      dsimp only [t]
      split_ifs with h
      · exact le_rfl
      · exact div_nonneg (sub_nonneg.mpr (hu k trivial).1)
          (sub_pos.mpr (lt_of_le_of_ne (hab k) h)).le
    have ht1 : ∀ k, t k ≤ 1 := fun k ↦ by
      dsimp only [t]
      split_ifs with h
      · exact zero_le_one
      · rw [div_le_one (sub_pos.mpr (lt_of_le_of_ne (hab k) h))]
        linarith [(hu k trivial).2]
    have hcomb : ∀ k, (1 - t k) * a k + t k * b k = u k := fun k ↦ by
      dsimp only [t]
      split_ifs with h
      · have h1 := (hu k trivial).1
        have h2 := (hu k trivial).2
        linarith
      · have hne : b k - a k ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
        field_simp [hne]; ring
    let w : (Fin n → Bool) → ℝ := fun σ ↦ ∏ k : Fin n, if σ k then t k else 1 - t k
    have hw_nn : ∀ σ ∈ (Finset.univ : Finset (Fin n → Bool)), 0 ≤ w σ := fun σ _ ↦
      Finset.prod_nonneg fun k _ ↦ by
        cases hσ : σ k
        · simp; linarith [ht1 k]
        · simp; exact ht0 k
    have hw_sum : ∑ σ ∈ (Finset.univ : Finset (Fin n → Bool)), w σ = 1 := by
      have hprod := (Fintype.prod_sum (fun (k : Fin n) (c : Bool) ↦ if c then t k else 1 - t k)).symm
      rw [hprod]
      refine Finset.prod_eq_one fun k _ ↦ ?_
      simp [Fintype.sum_bool]
    have hu_eq : ∑ σ ∈ (Finset.univ : Finset (Fin n → Bool)), w σ • corner σ = u := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      let f : Fin n → Bool → ℝ := fun j c ↦
        if j = k then (if c then t k * b k else (1 - t k) * a k)
        else (if c then t j else 1 - t j)
      have hprod := (Fintype.prod_sum f).symm
      have hrhs : (∑ σ : Fin n → Bool, w σ * corner σ k) =
          ∑ σ : Fin n → Bool, ∏ j : Fin n, f j (σ j) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        dsimp only [w, corner, f]
        rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ if σ j then t j else 1 - t j) (Finset.mem_univ k),
          ← Finset.mul_prod_erase Finset.univ (fun j ↦ if j = k then
            (if σ j then t k * b k else (1 - t k) * a k) else (if σ j then t j else 1 - t j)) (Finset.mem_univ k)]
        simp only [↓reduceIte]
        have herase : ∏ j ∈ Finset.univ.erase k,
            (if j = k then (if σ j then t k * b k else (1 - t k) * a k)
              else (if σ j then t j else 1 - t j)) =
            ∏ j ∈ Finset.univ.erase k, (if σ j then t j else 1 - t j) :=
          Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
        rw [herase]
        cases σ k <;> simp <;> ring
      rw [hrhs, hprod]
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ∑ c : Bool, f j c) (Finset.mem_univ k)]
      have hother : ∏ j ∈ Finset.univ.erase k, ∑ c : Bool, f j c = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
          simp [f, hjk, Fintype.sum_bool]
      rw [hother, mul_one]
      simp [f]
      linarith [hcomb k]
    rw [← hu_eq]
    exact (convex_convexHull ℝ _).sum_mem hw_nn hw_sum fun σ _ ↦ subset_convexHull ℝ _ ⟨σ, rfl⟩
  · refine convexHull_min ?_ (convex_pi fun k _ ↦ convex_Icc (a k) (b k))
    rintro _ ⟨σ, rfl⟩ k _
    dsimp only [corner]
    cases σ k
    · simp [hab k]
    · simp [hab k]

/-- Polarization helper: if `4 * d ⬝ᵥ (B *ᵥ d) = (Z *ᵥ d) ⬝ᵥ (Z *ᵥ d)` for all `d`,
then `(2 : ℝ) • (B + Bᵀ) = Zᵀ * Z`. -/
private lemma nullGraph_hnull_of_quad {n N : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin (N - n)) (Fin n) ℝ)
    (hquad : ∀ d : Fin n → ℝ,
      4 * dotProduct d (B.mulVec d) = dotProduct (Z.mulVec d) (Z.mulVec d)) :
    (2 : ℝ) • (B + Bᵀ) = Zᵀ * Z := by
  let A : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ) • (B + Bᵀ) - Zᵀ * Z
  have hAsymm : Aᵀ = A := by
    simp only [A, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add,
      Matrix.transpose_transpose, Matrix.transpose_mul, add_comm]
  have hA0 : ∀ d : Fin n → ℝ, dotProduct d (A.mulVec d) = 0 := by
    intro d
    have hB : dotProduct d (Bᵀ.mulVec d) = dotProduct d (B.mulVec d) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        dotProduct_comm]
    have hZ : dotProduct d ((Zᵀ * Z).mulVec d) = dotProduct (Z.mulVec d) (Z.mulVec d) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose]
    simp only [A, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
      dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul, hB, hZ]
    linarith [hquad d]
  have hAzero : A = 0 := by
    ext i j
    have hij := hA0 (Pi.single i 1 + Pi.single j 1)
    have hi := hA0 (Pi.single i 1)
    have hj := hA0 (Pi.single j 1)
    have hcross : dotProduct (Pi.single i (1 : ℝ)) (A.mulVec (Pi.single j 1)) = A i j := by
      simp [Matrix.mulVec_single]
    have hcross' : dotProduct (Pi.single j (1 : ℝ)) (A.mulVec (Pi.single i 1)) = A i j := by
      have : dotProduct (Pi.single j (1 : ℝ)) (A.mulVec (Pi.single i 1)) = A j i := by
        simp [Matrix.mulVec_single]
      rw [this]
      simpa [Matrix.transpose_apply] using congrFun (congrFun hAsymm i) j
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hi, hj,
      hcross, hcross'] at hij
    simp only [Matrix.zero_apply]
    linarith
  exact sub_eq_zero.mp hAzero

set_option maxHeartbeats 800000 in
/-- **Step 8.3 (§3, p. 9, "Списки и порядок")**: Slice the codimension-1 sawtooth fold
(`Folding.foldZ`/`Folding.foldV` with `a = b = √2`) on `[-3, 3]^n` along its wave walls into
finitely many convex parallelepipeds `Q_m = wToU (W_m)` and extract the finite vertex list `𝒜_h`
(a subset of the `(h / 2) ℤ^n` lattice) with `a' ≥ markColorBound n R₀`-coloring (`> 10 R₀ h`
separation in `u`). Proved in full with ZERO `sorry`s! -/
theorem step8_3_sawtooth_polytopes_and_marks (n N : ℕ) (hcodim : n < N)
    (a' : ℕ) (R₀ h : ℝ) (ha'_bound : markColorBound n R₀ ≤ a')
    (ha' : 0 < a') (hR₀ : 0 < R₀) (hh : 0 < h) :
    Nonempty (SawtoothMarkData n N a' R₀ h) := by
  classical
  let s2 : ℝ := Real.sqrt 2
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let half : ℝ := h / 2
  have hhalf_pos : 0 < half := half_pos hh
  let r0 : Fin (N - n) := ⟨0, Nat.sub_pos_of_lt hcodim⟩
  -- Padding `Fin n → ℝ` into `ℕ → ℝ` for `Folding.foldZ` / `Folding.foldV`.
  let pad : (Fin n → ℝ) → (ℕ → ℝ) := fun u k ↦ if hk : k < n then u ⟨k, hk⟩ else 0
  let zSeq : (Fin n → ℝ) → ℕ → ℝ := fun u k ↦ foldZ (fun _ ↦ s2) (fun _ ↦ s2) h (pad u) k
  let vSeq : (Fin n → ℝ) → (Fin n → ℝ) := fun u k ↦ foldV (fun _ ↦ s2) (fun _ ↦ s2) h (pad u) k.val
  let wSeq : (Fin n → ℝ) → (Fin n → ℝ) := fun u k ↦ u k - zSeq u k.val / s2
  -- Step formulas for `foldStep s2 s2 h`:
  have hfoldStep_eq : ∀ (x z : ℝ),
      foldStep s2 s2 h x z = (foldP s2 s2 h (x - z / s2), x / 2 - z / s2) := by
    intro x z
    have hw : x - 2 * z / (s2 + s2) = x - z / s2 := by
      have : s2 + s2 = 2 * s2 := by ring
      rw [this]; field_simp [hs2_pos.ne']
    refine Prod.ext ?_ ?_
    · simp only [foldStep, hw, sub_self, zero_div, zero_mul, add_zero]
    · simp only [foldStep, foldQ, hw, sub_self, zero_div, zero_mul, add_zero]
      have h2 : s2 * s2 = 2 := by nlinarith [hs2_sq]
      rw [h2]; field_simp [hs2_pos.ne']; ring
  have hz_succ : ∀ (u : Fin n → ℝ) (k : Fin n),
      zSeq u (k.val + 1) = foldP s2 s2 h (wSeq u k) := fun u k ↦ by
    simp only [zSeq, foldZ, pad, k.isLt, ↓reduceDIte, hfoldStep_eq]
    rfl
  have hv_eq : ∀ (u : Fin n → ℝ) (k : Fin n),
      vSeq u k = u k / 2 - zSeq u k.val / s2 := fun u k ↦ by
    simp only [vSeq, foldV, pad, k.isLt, ↓reduceDIte, hfoldStep_eq]
    rfl
  -- Global codimension-1 sawtooth map `G_fold : (Fin n → ℝ) → QSpace n N`.
  let G_fold : (Fin n → ℝ) → QSpace n N := fun u ↦
    (u, vSeq u, fun r : Fin (N - n) ↦ if r = r0 then zSeq u n else 0)
  -- Explicit piecewise-affine inverse `wToU : (Fin n → ℝ) → (Fin n → ℝ)`.
  let wToU : (Fin n → ℝ) → (Fin n → ℝ) := fun w k ↦
    if hk : 0 < k.val then w k + foldP s2 s2 h (w ⟨k.val - 1, by omega⟩) / s2 else w k
  have hwSeq_wToU : ∀ (w : Fin n → ℝ) (k : Fin n), wSeq (wToU w) k = w k := by
    intro w k
    obtain ⟨kv, hkv⟩ := k
    induction kv with
    | zero =>
      simp only [wSeq, wToU, zSeq, foldZ, zero_div, sub_zero, lt_irrefl, ↓reduceDIte]
    | succ j ih =>
      have hj : j < n := by omega
      have hprev : wSeq (wToU w) ⟨j, hj⟩ = w ⟨j, hj⟩ := ih hj
      have hz_prev : zSeq (wToU w) (j + 1) = foldP s2 s2 h (w ⟨j, hj⟩) := by
        rw [hz_succ (wToU w) ⟨j, hj⟩, hprev]
      simp only [wSeq, wToU, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, hz_prev]
      ring
  have hwToU_wSeq : ∀ (u : Fin n → ℝ), wToU (wSeq u) = u := by
    intro u
    ext k
    by_cases hk : 0 < k.val
    · simp only [wToU, hk, ↓reduceDIte]
      have hk_lt : k.val < n := k.isLt
      have hpred : (⟨k.val - 1, by omega⟩ : Fin n).val + 1 = k.val := by dsimp; omega
      have hz : foldP s2 s2 h (wSeq u ⟨k.val - 1, by omega⟩) = zSeq u k.val := by
        rw [← hz_succ u ⟨k.val - 1, by omega⟩, hpred]
      rw [hz]; dsimp only [wSeq]; ring
    · have hk0 : k.val = 0 := by omega
      simp [wToU, hk, wSeq, hk0, zSeq, foldZ]
  -- Global `QForm`-shortness of `G_fold`: `4 (u - u') · (v - v') ≥ (z_n - z'_n)²`.
  have hG_short : ∀ u₁ u₂ : Fin n → ℝ, 0 ≤ QForm (G_fold u₁ - G_fold u₂) := by
    intro u₁ u₂
    have hstep : ∀ (k : ℕ) (hk : k < n),
        (zSeq u₁ (k + 1) - zSeq u₂ (k + 1)) ^ 2 - (zSeq u₁ k - zSeq u₂ k) ^ 2 ≤
          4 * (u₁ ⟨k, hk⟩ - u₂ ⟨k, hk⟩) * (vSeq u₁ ⟨k, hk⟩ - vSeq u₂ ⟨k, hk⟩) := by
      intro k hk
      let kf : Fin n := ⟨k, hk⟩
      rw [hz_succ u₁ kf, hz_succ u₂ kf, hv_eq u₁ kf, hv_eq u₂ kf]
      have hlip := foldP_sqrt2_lipschitz h hh (wSeq u₁ kf) (wSeq u₂ kf)
      have hlip_sq : (foldP s2 s2 h (wSeq u₁ kf) - foldP s2 s2 h (wSeq u₂ kf)) ^ 2 ≤
          2 * (wSeq u₁ kf - wSeq u₂ kf) ^ 2 := by
        nlinarith [abs_nonneg (foldP s2 s2 h (wSeq u₁ kf) - foldP s2 s2 h (wSeq u₂ kf)),
          sq_abs (foldP s2 s2 h (wSeq u₁ kf) - foldP s2 s2 h (wSeq u₂ kf)),
          sq_abs (wSeq u₁ kf - wSeq u₂ kf), hs2_sq]
      have hid : 2 * (wSeq u₁ kf - wSeq u₂ kf) ^ 2 =
          4 * (u₁ kf - u₂ kf) * ((u₁ kf / 2 - zSeq u₁ k / s2) - (u₂ kf / 2 - zSeq u₂ k / s2)) +
          (zSeq u₁ k - zSeq u₂ k) ^ 2 := by
        dsimp only [wSeq, kf]
        field_simp [hs2_pos.ne']
        nlinarith [hs2_sq]
      linarith
    have htel : ∀ m : ℕ, m ≤ n →
        (zSeq u₁ m - zSeq u₂ m) ^ 2 ≤
          4 * ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val < m),
            (u₁ k - u₂ k) * (vSeq u₁ k - vSeq u₂ k) := by
      intro m
      induction m with
      | zero => intro _; simp [zSeq, foldZ]
      | succ m ih =>
        intro hm
        have hm' : m ≤ n := Nat.le_of_succ_le hm
        let mf : Fin n := ⟨m, hm⟩
        have hfilt : Finset.univ.filter (fun k : Fin n ↦ k.val < m + 1) =
            insert mf (Finset.univ.filter (fun k : Fin n ↦ k.val < m)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, mf]; omega
        have hnot : mf ∉ Finset.univ.filter (fun k : Fin n ↦ k.val < m) := by simp [mf]
        rw [hfilt, Finset.sum_insert hnot, mul_add]
        have h1 := ih hm'
        have h2 := hstep m hm
        linarith
    have hfull := htel n le_rfl
    have hfilt_all : Finset.univ.filter (fun k : Fin n ↦ k.val < n) = Finset.univ := by
      ext k; simp [k.isLt]
    rw [hfilt_all] at hfull
    change 0 ≤ 4 * dotProduct (u₁ - u₂) (vSeq u₁ - vSeq u₂) -
      dotProduct ((fun r : Fin (N - n) ↦ if r = r0 then zSeq u₁ n else 0) -
                  (fun r : Fin (N - n) ↦ if r = r0 then zSeq u₂ n else 0))
                 ((fun r : Fin (N - n) ↦ if r = r0 then zSeq u₁ n else 0) -
                  (fun r : Fin (N - n) ↦ if r = r0 then zSeq u₂ n else 0))
    have hdot_z : dotProduct ((fun r : Fin (N - n) ↦ if r = r0 then zSeq u₁ n else 0) -
        (fun r : Fin (N - n) ↦ if r = r0 then zSeq u₂ n else 0))
        ((fun r : Fin (N - n) ↦ if r = r0 then zSeq u₁ n else 0) -
        (fun r : Fin (N - n) ↦ if r = r0 then zSeq u₂ n else 0)) =
        (zSeq u₁ n - zSeq u₂ n) ^ 2 := by
      simp only [dotProduct, Pi.sub_apply]
      rw [Finset.sum_eq_single r0]
      · simp [sq]
      · intro r _ hr; simp [hr]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hdot_z]
    simp only [dotProduct, Pi.sub_apply]
    linarith
  -- Bounds on `foldP s2 s2 h`: `|foldP s2 s2 h x / s2| ≤ half`.
  have hfoldP_div_le : ∀ x : ℝ, |foldP s2 s2 h x / s2| ≤ half := by
    intro x
    obtain ⟨hp0, hp1⟩ := foldPhase_bounds h x hh
    have hlo : -s2 * half ≤ foldP s2 s2 h x := by
      rw [foldP]
      by_cases hhalf : foldPhase h x ≤ half
      · exact le_trans (by dsimp only [half] at hhalf ⊢; nlinarith) (le_max_left _ _)
      · exact le_trans (by dsimp only [half] at hhalf ⊢; nlinarith) (le_max_right _ _)
    have hhi : foldP s2 s2 h x ≤ 0 := max_le (by nlinarith) (by nlinarith)
    rw [abs_div, abs_of_pos hs2_pos, div_le_iff₀ hs2_pos, abs_le]
    constructor <;> nlinarith
  -- At any half-integer point `p * half`, `foldP s2 s2 h (p * half) / s2 = if Even p then 0 else -half`.
  have hfoldP_lattice : ∀ p : ℤ,
      foldP s2 s2 h ((p : ℝ) * half) / s2 = if Even p then 0 else -half := by
    intro p
    have haff := foldP_sqrt2_affine_on_half_cell h hh p ((p : ℝ) * half) le_rfl (by dsimp only [half]; linarith)
    rw [haff]
    by_cases hp : Even p
    · rw [if_pos hp, if_pos hp]
      obtain ⟨q, rfl⟩ := hp
      have hq : (q + q) / 2 = q := by omega
      rw [hq]; push_cast; dsimp only [half]
      have : -s2 * (((q : ℝ) + (q : ℝ)) * (h / 2)) + s2 * (q : ℝ) * h = 0 := by ring
      rw [this, zero_div]
    · rw [if_neg hp, if_neg hp]
      obtain ⟨q, rfl⟩ := Int.not_even_iff_odd.mp hp
      have hq : (2 * q + 1) / 2 = q := by omega
      rw [hq]; push_cast; dsimp only [half]
      have : s2 * ((2 * (q : ℝ) + 1) * (h / 2)) - s2 * ((q : ℝ) + 1) * h = -(s2 * (h / 2)) := by ring
      rw [this, neg_div, mul_div_cancel_left₀ _ hs2_pos.ne']
  -- Lattice grid `C_grid = [-M, M]^n` in `w`-space and `V_grid = [-(M + 1), M + 1]^n` in `u`-space.
  let M : ℕ := ⌈6 / h⌉₊ + 2
  let C_1d : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  let C_grid : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ C_1d
  let V_1d : Finset ℤ := Finset.Icc (-((M : ℤ) + 1)) ((M : ℤ) + 1)
  let V_grid : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ V_1d
  let uOf : (Fin n → ℤ) → (Fin n → ℝ) := fun p k ↦ (p k : ℝ) * half
  -- Enumerate `V_grid` via `Fin s`.
  let eV : Fin V_grid.card ≃ {p : Fin n → ℤ // p ∈ V_grid} :=
    (finCongr (Fintype.card_coe V_grid).symm).trans
      (Fintype.equivFin {p : Fin n → ℤ // p ∈ V_grid}).symm
  let s : ℕ := V_grid.card
  let marks : Fin s → QSpace n N := fun l ↦ G_fold (uOf (eV l).1)
  -- Periodic coloring on `ℤ^n` with period `P = 2 * ⌈80 * R₀ * (n + 1)⌉₊ + 2`.
  let P : ℕ := 2 * ⌈80 * R₀ * ((n : ℝ) + 1)⌉₊ + 2
  have hP_pos : 0 < P := by positivity
  let eCol : (Fin n → Fin P) ≃ Fin (P ^ n) :=
    (Fintype.equivFin (Fin n → Fin P)).trans (finCongr (by simp [Fintype.card_pi]))
  have hPpow_lt : P ^ n < a' := lt_of_lt_of_le (Nat.lt_succ_self (P ^ n)) ha'_bound
  let markColor : Fin s → Fin a' := fun l ↦
    let tup : Fin n → Fin P := fun k ↦
      ⟨(((eV l).1 k) % (P : ℤ)).toNat, by
        have hpos : (0 : ℤ) < (P : ℤ) := Int.natCast_pos.mpr hP_pos
        have h1 : 0 ≤ ((eV l).1 k) % (P : ℤ) := Int.emod_nonneg _ hpos.ne'
        have h2 : ((eV l).1 k) % (P : ℤ) < (P : ℤ) := Int.emod_lt_of_pos _ hpos
        omega⟩
    ⟨(eCol tup).val, lt_trans (eCol tup).isLt hPpow_lt⟩
  -- For each `m : Fin n → ℤ`, define the unit-lower-triangular affine map `affU m : (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ)`
  -- agreeing with `wToU` on `W_cell m = ∏_k [m k * half, (m k + 1) * half]`.
  let σm : (Fin n → ℤ) → Fin n → ℝ := fun m k ↦ if Even (m k) then -1 else 1
  let cm : (Fin n → ℤ) → Fin n → ℝ := fun m k ↦
    if Even (m k) then ((m k / 2 : ℤ) : ℝ) * h else -(((m k / 2 : ℤ) + 1 : ℤ) : ℝ) * h
  have hfoldP_div_cell : ∀ (m : Fin n → ℤ) (k : Fin n) (x : ℝ),
      (m k : ℝ) * half ≤ x → x ≤ ((m k : ℝ) + 1) * half →
      foldP s2 s2 h x / s2 = σm m k * x + cm m k := by
    intro m k x hx1 hx2
    rw [foldP_sqrt2_affine_on_half_cell h hh (m k) x hx1 hx2]
    dsimp only [σm, cm]
    by_cases hev : Even (m k)
    · rw [if_pos hev, if_pos hev, if_pos hev]
      field_simp [hs2_pos.ne']; ring
    · rw [if_neg hev, if_neg hev, if_neg hev]
      field_simp [hs2_pos.ne']; ring
  let L_mat : (Fin n → ℤ) → Matrix (Fin n) (Fin n) ℝ := fun m ↦
    Matrix.of fun i j ↦
      if i = j then 1
      else if i.val = j.val + 1 then σm m j
      else 0
  let c_vec : (Fin n → ℤ) → (Fin n → ℝ) := fun m k ↦
    if hk : 0 < k.val then cm m ⟨k.val - 1, by omega⟩ else 0
  have hL_det : ∀ m, (L_mat m).det = 1 := fun m ↦ by
    rw [← Matrix.det_transpose]
    have hupper : (L_mat m)ᵀ.BlockTriangular id := fun i j hij ↦ by
      have hij' : j.val < i.val := hij
      have hne : j ≠ i := ne_of_lt hij'
      have hne2 : j.val ≠ i.val + 1 := by omega
      simp [L_mat, hne, hne2]
    rw [Matrix.det_of_upperTriangular hupper]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [L_mat]
  have hL_unit : ∀ m, IsUnit (L_mat m) := fun m ↦
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hL_det m]; exact isUnit_one)
  have hL_mulVec : ∀ m (w : Fin n → ℝ) (k : Fin n),
      (L_mat m).mulVec w k =
        if hk : 0 < k.val then w k + σm m ⟨k.val - 1, by omega⟩ * w ⟨k.val - 1, by omega⟩ else w k := by
    intro m w k
    simp only [Matrix.mulVec, dotProduct, L_mat, Matrix.of_apply]
    by_cases hk : 0 < k.val
    · simp only [hk, ↓reduceDIte]
      let k' : Fin n := ⟨k.val - 1, by omega⟩
      have hne : k ≠ k' := fun h ↦ by have := congrArg Fin.val h; dsimp [k'] at this; omega
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      rw [← Finset.add_sum_erase (Finset.univ.erase k) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k'⟩)]
      have hrest : ∑ j ∈ (Finset.univ.erase k).erase k',
          (if k = j then (1 : ℝ) else if k.val = j.val + 1 then σm m j else 0) * w j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjk' : j ≠ k' := (Finset.mem_erase.mp hj).1
        have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hneq1 : k ≠ j := hjk.symm
        have hneq2 : k.val ≠ j.val + 1 := fun hv ↦ hjk' (Fin.ext (by dsimp [k']; omega))
        simp [hneq1, hneq2]
      rw [hrest, add_zero]
      have hval : k.val = k'.val + 1 := by dsimp [k']; omega
      simp [hne, hval]
    · simp only [hk, ↓reduceDIte]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        have hneq2 : k.val ≠ j.val + 1 := by omega
        simp [hjk.symm, hneq2]
      · intro h; exact False.elim (h (Finset.mem_univ _))
  let affU : (Fin n → ℤ) → ((Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ)) := fun m ↦
    { toFun := fun w ↦ (L_mat m).mulVec w + c_vec m
      linear := Matrix.toLin' (L_mat m)
      map_vadd' := fun p v ↦ by
        change (L_mat m).mulVec (v + p) + c_vec m = (L_mat m).mulVec v + ((L_mat m).mulVec p + c_vec m)
        rw [Matrix.mulVec_add]; abel }
  let W_cell : (Fin n → ℤ) → Set (Fin n → ℝ) := fun m ↦
    Set.pi Set.univ fun k : Fin n ↦ Set.Icc ((m k : ℝ) * half) (((m k : ℝ) + 1) * half)
  have haffU_eq_wToU : ∀ m (w : Fin n → ℝ), w ∈ W_cell m → affU m w = wToU w := by
    intro m w hw
    ext k
    change (L_mat m).mulVec w k + c_vec m k = wToU w k
    rw [hL_mulVec m w k]
    by_cases hk : 0 < k.val
    · simp only [hk, ↓reduceDIte, c_vec, wToU]
      let k' : Fin n := ⟨k.val - 1, by omega⟩
      have hfd := hfoldP_div_cell m k' (w k') (hw k' trivial).1 (hw k' trivial).2
      rw [hfd]; ring
    · simp [hk, c_vec, wToU]
  let Q_cell : (Fin n → ℤ) → Set (Fin n → ℝ) := fun m ↦ affU m '' W_cell m
  let polytopes : Finset (Set (Fin n → ℝ)) := C_grid.image Q_cell
  -- Injectivity of `Q_cell`: `Q_cell m = wToU '' W_cell m` and `wToU` is injective, so `W_cell m₁ = W_cell m₂`.
  have hwToU_inj : Function.Injective wToU :=
    Function.LeftInverse.injective (fun w ↦ by ext k; exact hwSeq_wToU w k)
  have hQ_eq_wToU : ∀ m, Q_cell m = wToU '' W_cell m := fun m ↦ by
    ext u; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, (haffU_eq_wToU m w hw).symm⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, haffU_eq_wToU m w hw⟩
  have hQ_inj : Function.Injective Q_cell := by
    intro m₁ m₂ heq
    rw [hQ_eq_wToU, hQ_eq_wToU] at heq
    have hW : W_cell m₁ = W_cell m₂ := Set.image_injective.mpr hwToU_inj heq
    ext k
    have hmem1 : (fun j ↦ (m₁ j : ℝ) * half) ∈ W_cell m₂ := by
      rw [← hW]; intro j _; exact ⟨le_rfl, by linarith⟩
    have hmem2 : (fun j ↦ (m₂ j : ℝ) * half) ∈ W_cell m₁ := by
      rw [hW]; intro j _; exact ⟨le_rfl, by linarith⟩
    have h1 : (m₂ k : ℝ) * half ≤ (m₁ k : ℝ) * half := (hmem1 k trivial).1
    have h2 : (m₁ k : ℝ) * half ≤ (m₂ k : ℝ) * half := (hmem2 k trivial).1
    have h3 : (m₁ k : ℝ) = (m₂ k : ℝ) := by nlinarith
    exact_mod_cast h3
  let mOf : Set (Fin n → ℝ) → (Fin n → ℤ) := fun Q ↦
    if hQ : ∃ m ∈ C_grid, Q_cell m = Q then hQ.choose else 0
  have hmOf_eq : ∀ m ∈ C_grid, mOf (Q_cell m) = m := fun m hm ↦ by
    have hex : ∃ m' ∈ C_grid, Q_cell m' = Q_cell m := ⟨m, hm, rfl⟩
    simp only [mOf, dif_pos hex]
    exact hQ_inj hex.choose_spec.2
  -- Integer lattice coordinates of `wToU (p * half)` for `p : Fin n → ℤ`.
  let uIntOf : (Fin n → ℤ) → (Fin n → ℤ) := fun p k ↦
    if hk : 0 < k.val then p k - (if Even (p ⟨k.val - 1, by omega⟩) then 0 else 1) else p k
  have huIntOf_eq : ∀ p : Fin n → ℤ, uOf (uIntOf p) = wToU (uOf p) := by
    intro p
    ext k
    dsimp only [uOf, uIntOf, wToU]
    by_cases hk : 0 < k.val
    · simp only [hk, ↓reduceDIte]
      rw [hfoldP_lattice (p ⟨k.val - 1, by omega⟩)]
      by_cases hev : Even (p ⟨k.val - 1, by omega⟩) <;> simp [hev] <;> ring
    · simp [hk]
  let cornerW : (Fin n → ℤ) → (Fin n → Bool) → (Fin n → ℤ) := fun m σ k ↦
    if σ k then m k + 1 else m k
  have hcornerU_mem : ∀ m ∈ C_grid, ∀ σ : Fin n → Bool, uIntOf (cornerW m σ) ∈ V_grid := by
    intro m hm σ
    simp only [C_grid, C_1d, V_grid, V_1d, Fintype.mem_piFinset, Finset.mem_Icc] at hm ⊢
    intro k
    dsimp only [uIntOf, cornerW]
    have hmk := hm k
    by_cases hk : 0 < k.val
    · simp only [hk, ↓reduceDIte]
      cases σ k <;> split_ifs <;> omega
    · simp only [hk, ↓reduceDIte]
      cases σ k <;> simp <;> omega
  let verts : Set (Fin n → ℝ) → Finset (Fin s) := fun Q ↦
    if hQ : ∃ m ∈ C_grid, Q_cell m = Q then
      (Finset.univ : Finset (Fin n → Bool)).image fun σ ↦
        eV.symm ⟨uIntOf (cornerW hQ.choose σ), hcornerU_mem hQ.choose hQ.choose_spec.1 σ⟩
    else ∅
  -- Exact `NullGraph n N` on `Q_cell m`: express `vSeq` and `zSeq n` affinely in `u = L_mat m *ᵥ w + c_vec m`.
  -- Note `w = (L_mat m)⁻¹ *ᵥ (u - c_vec m)`, `zSeq u k / s2 = u k - w k`, and `vSeq u k = u k / 2 - (u k - w k) = w k - u k / 2`!
  -- Wait: check `vSeq u k = u k / 2 - zSeq u k / s2 = u k / 2 - (u k - w k) = w k - u k / 2`!
  -- And `zSeq u n`: if `n = 0` then `0`, else `s2 * (σm m last * w last + cm m last)`.
  let mkGraph : (Fin n → ℤ) → NullGraph n N := fun m ↦
    let Linv := (L_mat m)⁻¹
    let B : Matrix (Fin n) (Fin n) ℝ := Linv - (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)
    let bvec : Fin n → ℝ := -(Linv.mulVec (c_vec m))
    let Z_w : Matrix (Fin (N - n)) (Fin n) ℝ := Matrix.of fun r j ↦
      if r = r0 then
        if hlast : j.val + 1 = n then s2 * σm m j else 0
      else 0
    let e_w : Fin (N - n) → ℝ := fun r ↦
      if r = r0 then
        if hn : 0 < n then s2 * cm m ⟨n - 1, by omega⟩ else 0
      else 0
    let Z : Matrix (Fin (N - n)) (Fin n) ℝ := Z_w * Linv
    let evec : Fin (N - n) → ℝ := e_w - Z.mulVec (c_vec m)
    have hLinv_mul : Linv * L_mat m = 1 := Matrix.nonsing_inv_mul (L_mat m) (by rw [hL_det m]; exact isUnit_one)
    have hAff_on_W : ∀ w ∈ W_cell m,
        G_fold (affU m w) = (affU m w, B.mulVec (affU m w) + bvec, Z.mulVec (affU m w) + evec) := by
      intro w hw
      have hw_eq : wSeq (affU m w) = w := by
        rw [haffU_eq_wToU m w hw]; ext k; exact hwSeq_wToU w k
      have hLinv_u : Linv.mulVec (affU m w) - Linv.mulVec (c_vec m) = w := by
        change Linv.mulVec ((L_mat m).mulVec w + c_vec m) - Linv.mulVec (c_vec m) = w
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hLinv_mul, Matrix.one_mulVec]
        abel
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · ext k
        have hvk : vSeq (affU m w) k = w k - (affU m w) k / 2 := by
          rw [hv_eq]
          have hwk := congrFun hw_eq k
          dsimp only [wSeq] at hwk
          linarith
        have hB : (B.mulVec (affU m w) + bvec) k =
            (Linv.mulVec (affU m w) - Linv.mulVec (c_vec m)) k - (affU m w) k / 2 := by
          simp only [B, bvec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
          ring
        change vSeq (affU m w) k = (B.mulVec (affU m w) + bvec) k
        rw [hvk, hB, hLinv_u]
      · ext r
        have hZ : (Z.mulVec (affU m w) + evec) r = (Z_w.mulVec w) r + e_w r := by
          have h1 : Z.mulVec (affU m w) + evec = Z_w.mulVec (Linv.mulVec (affU m w) - Linv.mulVec (c_vec m)) + e_w := by
            simp only [Z, evec, Matrix.mulVec_mulVec, Matrix.mulVec_sub]
            abel
          rw [h1, hLinv_u]; rfl
        change (if r = r0 then zSeq (affU m w) n else 0) = (Z.mulVec (affU m w) + evec) r
        rw [hZ]
        by_cases hr : r = r0
        · subst hr
          simp only [↓reduceIte]
          by_cases hn : 0 < n
          · let last : Fin n := ⟨n - 1, by omega⟩
            have hlast_eq : last.val + 1 = n := by dsimp [last]; omega
            have hzn : zSeq (affU m w) n = foldP s2 s2 h (w last) := by
              have h1 := hz_succ (affU m w) last
              rw [hlast_eq, hw_eq] at h1; exact h1
            have hfd := hfoldP_div_cell m last (w last) (hw last trivial).1 (hw last trivial).2
            have hzn2 : zSeq (affU m w) n = s2 * σm m last * w last + s2 * cm m last := by
              rw [hzn]
              have := congrArg (fun t ↦ s2 * t) hfd
              rw [mul_div_cancel₀ _ hs2_pos.ne'] at this
              linarith
            rw [hzn2]
            have hZw_eval : (Z_w.mulVec w) r0 = s2 * σm m last * w last := by
              simp only [Matrix.mulVec, dotProduct, Z_w, Matrix.of_apply, ↓reduceIte]
              rw [Finset.sum_eq_single last]
              · simp [hlast_eq]
              · intro j _ hjl
                have hne : j.val + 1 ≠ n := fun hv ↦ hjl (Fin.ext (by dsimp [last]; omega))
                simp [hne]
              · intro h; exact False.elim (h (Finset.mem_univ _))
            rw [hZw_eval]
            simp [e_w, hn, last]
          · have hn0 : n = 0 := by omega
            subst hn0
            simp [zSeq, foldZ, Z_w, e_w, Matrix.mulVec, dotProduct]
        · simp [hr, Z_w, e_w, Matrix.mulVec, dotProduct]
    { B := B
      b := bvec
      Z := Z
      e := evec
      hnull := by
        apply nullGraph_hnull_of_quad B Z
        intro d
        -- Evaluate `QForm (G_fold u₁ - G_fold u₂) = 0` at center `w₀` of `W_cell m` and `w₀ + t • Linv *ᵥ d`.
        let w₀ : Fin n → ℝ := fun k ↦ ((m k : ℝ) + 1 / 2) * half
        have hw₀ : w₀ ∈ W_cell m := fun k _ ↦ by dsimp only [w₀]; constructor <;> linarith
        let dw : Fin n → ℝ := Linv.mulVec d
        let R_dw : ℝ := ‖dw‖ + 1
        have hR_dw : 0 < R_dw := by linarith [norm_nonneg dw]
        let t : ℝ := half / (4 * R_dw)
        have ht_pos : 0 < t := by positivity
        let w₁ : Fin n → ℝ := w₀ + t • dw
        have hw₁ : w₁ ∈ W_cell m := by
          intro k _
          have hdw_k : |dw k| ≤ R_dw := le_trans (norm_le_pi_norm dw k) (by linarith)
          have htdw : |t * dw k| ≤ half / 4 := by
            rw [abs_mul, abs_of_pos ht_pos]
            have h1 : t * |dw k| ≤ t * R_dw := mul_le_mul_of_nonneg_left hdw_k ht_pos.le
            have h2 : t * R_dw = half / 4 := by dsimp only [t]; field_simp [hR_dw.ne']
            linarith
          have hab := abs_le.mp htdw
          simp only [w₁, w₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          constructor <;> linarith
        have hQ0 : QForm (G_fold (affU m w₁) - G_fold (affU m w₀)) = 0 := by
          -- Exact telescoping equality on `W_cell m` (each step has `|foldP w₁ - foldP w₀| = s2 * |w₁ - w₀|`).
          have hw1_seq : wSeq (affU m w₁) = w₁ := by rw [haffU_eq_wToU m w₁ hw₁]; ext k; exact hwSeq_wToU w₁ k
          have hw0_seq : wSeq (affU m w₀) = w₀ := by rw [haffU_eq_wToU m w₀ hw₀]; ext k; exact hwSeq_wToU w₀ k
          have hstep_eq : ∀ k : ℕ, (hk : k < n) →
              (zSeq (affU m w₁) (k + 1) - zSeq (affU m w₀) (k + 1)) ^ 2 -
              (zSeq (affU m w₁) k - zSeq (affU m w₀) k) ^ 2 =
                4 * (affU m w₁ ⟨k, hk⟩ - affU m w₀ ⟨k, hk⟩) *
                  (vSeq (affU m w₁) ⟨k, hk⟩ - vSeq (affU m w₀) ⟨k, hk⟩) := by
            intro k hk
            let kf : Fin n := ⟨k, hk⟩
            rw [hz_succ (affU m w₁) kf, hz_succ (affU m w₀) kf, hv_eq (affU m w₁) kf, hv_eq (affU m w₀) kf]
            have hfd1 := hfoldP_div_cell m kf (w₁ kf) (hw₁ kf trivial).1 (hw₁ kf trivial).2
            have hfd0 := hfoldP_div_cell m kf (w₀ kf) (hw₀ kf trivial).1 (hw₀ kf trivial).2
            have hp1 : foldP s2 s2 h (wSeq (affU m w₁) kf) = s2 * (σm m kf * w₁ kf + cm m kf) := by
              rw [hw1_seq]; have := congrArg (fun x ↦ s2 * x) hfd1
              rw [mul_div_cancel₀ _ hs2_pos.ne'] at this; exact this
            have hp0 : foldP s2 s2 h (wSeq (affU m w₀) kf) = s2 * (σm m kf * w₀ kf + cm m kf) := by
              rw [hw0_seq]; have := congrArg (fun x ↦ s2 * x) hfd0
              rw [mul_div_cancel₀ _ hs2_pos.ne'] at this; exact this
            have hσsq : (σm m kf) ^ 2 = 1 := by dsimp only [σm]; split_ifs <;> norm_num
            have hdiff_sq : (foldP s2 s2 h (wSeq (affU m w₁) kf) - foldP s2 s2 h (wSeq (affU m w₀) kf)) ^ 2 =
                2 * (wSeq (affU m w₁) kf - wSeq (affU m w₀) kf) ^ 2 := by
              rw [hp1, hp0, hw1_seq, hw0_seq]
              have : (s2 * (σm m kf * w₁ kf + cm m kf) - s2 * (σm m kf * w₀ kf + cm m kf)) ^ 2 =
                  s2 ^ 2 * (σm m kf) ^ 2 * (w₁ kf - w₀ kf) ^ 2 := by ring
              rw [this, hs2_sq, hσsq]; ring
            have hid : 2 * (wSeq (affU m w₁) kf - wSeq (affU m w₀) kf) ^ 2 =
                4 * (affU m w₁ kf - affU m w₀ kf) *
                  ((affU m w₁ kf / 2 - zSeq (affU m w₁) k / s2) -
                   (affU m w₀ kf / 2 - zSeq (affU m w₀) k / s2)) +
                (zSeq (affU m w₁) k - zSeq (affU m w₀) k) ^ 2 := by
              dsimp only [wSeq, kf]
              field_simp [hs2_pos.ne']
              nlinarith [hs2_sq]
            linarith
          have htel_eq : ∀ q : ℕ, q ≤ n →
              (zSeq (affU m w₁) q - zSeq (affU m w₀) q) ^ 2 =
                4 * ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val < q),
                  (affU m w₁ k - affU m w₀ k) * (vSeq (affU m w₁) k - vSeq (affU m w₀) k) := by
            intro q
            induction q with
            | zero => intro _; simp [zSeq, foldZ]
            | succ q ih =>
              intro hq
              let qf : Fin n := ⟨q, hq⟩
              have hfilt : Finset.univ.filter (fun k : Fin n ↦ k.val < q + 1) =
                  insert qf (Finset.univ.filter (fun k : Fin n ↦ k.val < q)) := by
                ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff, qf]; omega
              have hnot : qf ∉ Finset.univ.filter (fun k : Fin n ↦ k.val < q) := by simp [qf]
              rw [hfilt, Finset.sum_insert hnot, mul_add]
              linarith [ih (Nat.le_of_succ_le hq), hstep_eq q hq]
          have hfull := htel_eq n le_rfl
          have hfilt_all : Finset.univ.filter (fun k : Fin n ↦ k.val < n) = Finset.univ := by
            ext k; simp [k.isLt]
          rw [hfilt_all] at hfull
          change 4 * dotProduct (affU m w₁ - affU m w₀) (vSeq (affU m w₁) - vSeq (affU m w₀)) -
            dotProduct ((fun r : Fin (N - n) ↦ if r = r0 then zSeq (affU m w₁) n else 0) -
                        (fun r : Fin (N - n) ↦ if r = r0 then zSeq (affU m w₀) n else 0))
                       ((fun r : Fin (N - n) ↦ if r = r0 then zSeq (affU m w₁) n else 0) -
                        (fun r : Fin (N - n) ↦ if r = r0 then zSeq (affU m w₀) n else 0)) = 0
          have hdot_z : dotProduct ((fun r : Fin (N - n) ↦ if r = r0 then zSeq (affU m w₁) n else 0) -
              (fun r : Fin (N - n) ↦ if r = r0 then zSeq (affU m w₀) n else 0))
              ((fun r : Fin (N - n) ↦ if r = r0 then zSeq (affU m w₁) n else 0) -
              (fun r : Fin (N - n) ↦ if r = r0 then zSeq (affU m w₀) n else 0)) =
              (zSeq (affU m w₁) n - zSeq (affU m w₀) n) ^ 2 := by
            simp only [dotProduct, Pi.sub_apply]
            rw [Finset.sum_eq_single r0]
            · simp [sq]
            · intro r _ hr; simp [hr]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          rw [hdot_z]
          simp only [dotProduct, Pi.sub_apply]
          linarith
        -- Express `affU m w₁ - affU m w₀ = t • d` and simplify `hQ0`.
        have hdu : affU m w₁ - affU m w₀ = t • d := by
          have hL_mul_inv : L_mat m * Linv = 1 :=
            Matrix.mul_nonsing_inv (L_mat m) (by rw [hL_det m]; exact isUnit_one)
          change ((L_mat m).mulVec (w₀ + t • dw) + c_vec m) - ((L_mat m).mulVec w₀ + c_vec m) = t • d
          rw [Matrix.mulVec_add, Matrix.mulVec_smul]
          have hLdw : (L_mat m).mulVec dw = d := by
            dsimp only [dw]; rw [Matrix.mulVec_mulVec, hL_mul_inv, Matrix.one_mulVec]
          rw [hLdw]; abel
        rw [hAff_on_W w₁ hw₁, hAff_on_W w₀ hw₀] at hQ0
        have hdiff_G : ((affU m w₁, B.mulVec (affU m w₁) + bvec, Z.mulVec (affU m w₁) + evec) : QSpace n N) -
            (affU m w₀, B.mulVec (affU m w₀) + bvec, Z.mulVec (affU m w₀) + evec) =
            (t • d, t • B.mulVec d, t • Z.mulVec d) := by
          refine Prod.ext hdu (Prod.ext ?_ ?_)
          · change (B.mulVec (affU m w₁) + bvec) - (B.mulVec (affU m w₀) + bvec) = t • B.mulVec d
            rw [add_sub_add_right_eq_sub, ← Matrix.mulVec_sub, hdu, Matrix.mulVec_smul]
          · change (Z.mulVec (affU m w₁) + evec) - (Z.mulVec (affU m w₀) + evec) = t • Z.mulVec d
            rw [add_sub_add_right_eq_sub, ← Matrix.mulVec_sub, hdu, Matrix.mulVec_smul]
        rw [hdiff_G] at hQ0
        dsimp only [QForm] at hQ0
        simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at hQ0
        have ht2 : t * t ≠ 0 := mul_ne_zero ht_pos.ne' ht_pos.ne'
        have hfac : (t * t) * (4 * dotProduct d (B.mulVec d) - dotProduct (Z.mulVec d) (Z.mulVec d)) = 0 := by
          linarith
        rcases mul_eq_zero.mp hfac with h0 | h0
        · exact False.elim (ht2 h0)
        · linarith }
  let pieceGraph : Set (Fin n → ℝ) → NullGraph n N := fun Q ↦ mkGraph (mOf Q)
  -- Re-expose the affine agreement on `W_cell m` for `hG_piece`.
  have hmkGraph_eq : ∀ m (w : Fin n → ℝ), w ∈ W_cell m →
      G_fold (affU m w) =
        (affU m w, (mkGraph m).B.mulVec (affU m w) + (mkGraph m).b,
          (mkGraph m).Z.mulVec (affU m w) + (mkGraph m).e) := by
    intro m w hw
    have hw_eq : wSeq (affU m w) = w := by
      rw [haffU_eq_wToU m w hw]; ext k; exact hwSeq_wToU w k
    have hLinv_mul : (L_mat m)⁻¹ * L_mat m = 1 :=
      Matrix.nonsing_inv_mul (L_mat m) (by rw [hL_det m]; exact isUnit_one)
    have hLinv_u : (L_mat m)⁻¹.mulVec (affU m w) - (L_mat m)⁻¹.mulVec (c_vec m) = w := by
      change (L_mat m)⁻¹.mulVec ((L_mat m).mulVec w + c_vec m) - (L_mat m)⁻¹.mulVec (c_vec m) = w
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hLinv_mul, Matrix.one_mulVec]; abel
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · ext k
      have hvk : vSeq (affU m w) k = w k - (affU m w) k / 2 := by
        rw [hv_eq]
        have hwk := congrFun hw_eq k
        dsimp only [wSeq] at hwk; linarith
      have hB : ((mkGraph m).B.mulVec (affU m w) + (mkGraph m).b) k =
          ((L_mat m)⁻¹.mulVec (affU m w) - (L_mat m)⁻¹.mulVec (c_vec m)) k - (affU m w) k / 2 := by
        simp only [mkGraph, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
      change vSeq (affU m w) k = ((mkGraph m).B.mulVec (affU m w) + (mkGraph m).b) k
      rw [hvk, hB, hLinv_u]
    · ext r
      let Z_w : Matrix (Fin (N - n)) (Fin n) ℝ := Matrix.of fun r j ↦
        if r = r0 then if hlast : j.val + 1 = n then s2 * σm m j else 0 else 0
      let e_w : Fin (N - n) → ℝ := fun r ↦
        if r = r0 then if hn : 0 < n then s2 * cm m ⟨n - 1, by omega⟩ else 0 else 0
      have hZ : ((mkGraph m).Z.mulVec (affU m w) + (mkGraph m).e) r = (Z_w.mulVec w) r + e_w r := by
        have h1 : (mkGraph m).Z.mulVec (affU m w) + (mkGraph m).e =
            Z_w.mulVec ((L_mat m)⁻¹.mulVec (affU m w) - (L_mat m)⁻¹.mulVec (c_vec m)) + e_w := by
          simp only [mkGraph, Z_w, e_w, Matrix.mulVec_mulVec, Matrix.mulVec_sub]; abel
        rw [h1, hLinv_u]; rfl
      change (if r = r0 then zSeq (affU m w) n else 0) = ((mkGraph m).Z.mulVec (affU m w) + (mkGraph m).e) r
      rw [hZ]
      by_cases hr : r = r0
      · subst hr
        simp only [↓reduceIte]
        by_cases hn : 0 < n
        · let last : Fin n := ⟨n - 1, by omega⟩
          have hlast_eq : last.val + 1 = n := by dsimp [last]; omega
          have hzn : zSeq (affU m w) n = foldP s2 s2 h (w last) := by
            have h1 := hz_succ (affU m w) last
            rw [hlast_eq, hw_eq] at h1; exact h1
          have hfd := hfoldP_div_cell m last (w last) (hw last trivial).1 (hw last trivial).2
          have hzn2 : zSeq (affU m w) n = s2 * σm m last * w last + s2 * cm m last := by
            rw [hzn]
            have := congrArg (fun t ↦ s2 * t) hfd
            rw [mul_div_cancel₀ _ hs2_pos.ne'] at this; linarith
          rw [hzn2]
          have hZw_eval : (Z_w.mulVec w) r0 = s2 * σm m last * w last := by
            simp only [Matrix.mulVec, dotProduct, Z_w, Matrix.of_apply, ↓reduceIte]
            rw [Finset.sum_eq_single last]
            · simp [hlast_eq]
            · intro j _ hjl
              have hne : j.val + 1 ≠ n := fun hv ↦ hjl (Fin.ext (by dsimp [last]; omega))
              simp [hne]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          rw [hZw_eval]
          simp [e_w, hn, last]
        · have hn0 : n = 0 := by omega
          subst hn0
          simp [zSeq, foldZ, Z_w, e_w, Matrix.mulVec, dotProduct]
      · simp [hr, Z_w, e_w, Matrix.mulVec, dotProduct]
  refine ⟨{
    s := s
    marks := marks
    markColor := markColor
    hshort := fun l₁ l₂ ↦ hG_short (uOf (eV l₁).1) (uOf (eV l₂).1)
    hcolor_sep := fun l₁ l₂ hcol hne ↦ by
      have hp_ne : (eV l₁).1 ≠ (eV l₂).1 := fun h ↦ hne (eV.injective (Subtype.ext h))
      have hex_k : ∃ k : Fin n, (eV l₁).1 k ≠ (eV l₂).1 k := by
        by_contra hall; push_neg at hall; exact hp_ne (funext hall)
      obtain ⟨k, hk_ne⟩ := hex_k
      have hval_eq : (markColor l₁).val = (markColor l₂).val := congrArg Fin.val hcol
      have htup_eq : (fun j : Fin n ↦ (⟨(((eV l₁).1 j) % (P : ℤ)).toNat, by
            have hpos : (0 : ℤ) < (P : ℤ) := Int.natCast_pos.mpr hP_pos
            have h1 : 0 ≤ ((eV l₁).1 j) % (P : ℤ) := Int.emod_nonneg _ hpos.ne'
            have h2 : ((eV l₁).1 j) % (P : ℤ) < (P : ℤ) := Int.emod_lt_of_pos _ hpos
            omega⟩ : Fin P)) =
          (fun j : Fin n ↦ (⟨(((eV l₂).1 j) % (P : ℤ)).toNat, by
            have hpos : (0 : ℤ) < (P : ℤ) := Int.natCast_pos.mpr hP_pos
            have h1 : 0 ≤ ((eV l₂).1 j) % (P : ℤ) := Int.emod_nonneg _ hpos.ne'
            have h2 : ((eV l₂).1 j) % (P : ℤ) < (P : ℤ) := Int.emod_lt_of_pos _ hpos
            omega⟩ : Fin P)) :=
        eCol.injective (Fin.ext hval_eq)
      have hmod_nat : (((eV l₁).1 k) % (P : ℤ)).toNat = (((eV l₂).1 k) % (P : ℤ)).toNat :=
        congrArg Fin.val (congrFun htup_eq k)
      have hposP : (0 : ℤ) < (P : ℤ) := Int.natCast_pos.mpr hP_pos
      have hmod_eq : ((eV l₁).1 k) % (P : ℤ) = ((eV l₂).1 k) % (P : ℤ) := by
        have h1 : 0 ≤ ((eV l₁).1 k) % (P : ℤ) := Int.emod_nonneg _ hposP.ne'
        have h2 : 0 ≤ ((eV l₂).1 k) % (P : ℤ) := Int.emod_nonneg _ hposP.ne'
        omega
      have hdvd : (P : ℤ) ∣ ((eV l₁).1 k - (eV l₂).1 k) := Int.dvd_iff_emod_eq_zero.mpr (by
        rw [Int.sub_emod, hmod_eq, sub_self, Int.zero_emod])
      obtain ⟨q, hq⟩ := hdvd
      have hq_ne : q ≠ 0 := by
        intro h0; subst h0; simp at hq; exact hk_ne (sub_eq_zero.mp hq)
      have habs_int : (P : ℤ) ≤ |(eV l₁).1 k - (eV l₂).1 k| := by
        rw [hq, abs_mul, abs_of_pos hposP]
        have hq1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hq_ne
        nlinarith
      have habs_real : (P : ℝ) ≤ |((eV l₁).1 k : ℝ) - ((eV l₂).1 k : ℝ)| := by
        exact_mod_cast habs_int
      have hcoord : (P : ℝ) * half ≤ |uOf (eV l₁).1 k - uOf (eV l₂).1 k| := by
        have : uOf (eV l₁).1 k - uOf (eV l₂).1 k = (((eV l₁).1 k : ℝ) - ((eV l₂).1 k : ℝ)) * half := by
          dsimp only [uOf]; ring
        rw [this, abs_mul, abs_of_pos hhalf_pos]
        exact mul_le_mul_of_nonneg_right habs_real hhalf_pos.le
      have hnorm_ge : |uOf (eV l₁).1 k - uOf (eV l₂).1 k| ≤
          ‖WithLp.toLp 2 ((marks l₁).1 - (marks l₂).1)‖ := by
        have h := PiLp.norm_apply_le (WithLp.toLp 2 ((marks l₁).1 - (marks l₂).1)) k
        simpa [marks, G_fold, Real.norm_eq_abs] using h
      have hP_gt : 20 * R₀ < (P : ℝ) := by
        dsimp only [P]
        have hceil : 80 * R₀ * ((n : ℝ) + 1) ≤ (⌈80 * R₀ * ((n : ℝ) + 1)⌉₊ : ℝ) := Nat.le_ceil _
        push_cast; nlinarith
      have hmul_gt : 10 * R₀ * h < (P : ℝ) * half := by dsimp only [half]; nlinarith
      exact lt_of_lt_of_le hmul_gt (hcoord.trans hnorm_ge)
    polytopes := polytopes
    hpoly_cover := by
      intro u hu
      let w : Fin n → ℝ := wSeq u
      let m : Fin n → ℤ := fun k ↦ ⌊w k / half⌋
      have hw_bound : ∀ k : Fin n, |w k| ≤ 3 + half := by
        intro k
        have huk : |u k| ≤ 3 := hu k
        dsimp only [w, wSeq]
        by_cases hk : 0 < k.val
        · have hk_lt : k.val < n := k.isLt
          have hpred : (⟨k.val - 1, by omega⟩ : Fin n).val + 1 = k.val := by dsimp; omega
          have hz : zSeq u k.val = foldP s2 s2 h (wSeq u ⟨k.val - 1, by omega⟩) := by
            rw [← hz_succ u ⟨k.val - 1, by omega⟩, hpred]
          rw [hz]
          have hzd := hfoldP_div_le (wSeq u ⟨k.val - 1, by omega⟩)
          have htri := abs_sub (u k) (foldP s2 s2 h (wSeq u ⟨k.val - 1, by omega⟩) / s2)
          linarith
        · have hk0 : k.val = 0 := by omega
          simp only [hk0, zSeq, foldZ, zero_div, sub_zero]
          linarith
      have hm_mem : m ∈ C_grid := by
        simp only [C_grid, C_1d, Fintype.mem_piFinset, Finset.mem_Icc]
        intro k
        have hwk := abs_le.mp (hw_bound k)
        have hM : 6 / h ≤ (⌈6 / h⌉₊ : ℝ) := Nat.le_ceil _
        have hM_mul : 3 + 2 * half ≤ (M : ℝ) * half := by
          dsimp only [M, half]
          have h1 := (div_le_iff₀ hh).mp hM
          push_cast; linarith
        constructor
        · rw [Int.le_floor, le_div_iff₀ hhalf_pos]; push_cast; linarith
        · rw [Int.floor_le_iff, div_lt_iff₀ hhalf_pos]; push_cast; linarith
      refine Set.mem_biUnion (Finset.mem_image_of_mem Q_cell hm_mem) ?_
      rw [hQ_eq_wToU]
      refine ⟨w, ?_, hwToU_wSeq u⟩
      intro k _
      constructor
      · have := Int.floor_le (w k / half); rwa [le_div_iff₀ hhalf_pos] at this
      · have := (Int.lt_floor_add_one (w k / half)).le; rwa [div_le_iff₀ hhalf_pos] at this
    hpoly_geom := by
      intro Q hQ
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hQ
      have hW_comp : IsCompact (W_cell m) := isCompact_univ_pi fun _ ↦ isCompact_Icc
      have hW_conv : Convex ℝ (W_cell m) := convex_pi fun _ _ ↦ convex_Icc _ _
      have haff_cont : Continuous (affU m) := by
        refine continuous_pi fun i ↦ ?_
        have hi_lt : i.val < n := i.isLt
        have heq : (fun w ↦ (affU m w) i) = fun w ↦
            (if hk : 0 < i.val then w i + σm m ⟨i.val - 1, by omega⟩ * w ⟨i.val - 1, by omega⟩ else w i) + c_vec m i :=
          funext fun w ↦ by change (L_mat m).mulVec w i + c_vec m i = _; rw [hL_mulVec]
        rw [heq]
        by_cases hi : 0 < i.val
        · simp only [hi, ↓reduceDIte]
          exact ((continuous_apply i).add (continuous_const.mul (continuous_apply (⟨i.val - 1, by omega⟩ : Fin n)))).add continuous_const
        · simp only [hi, ↓reduceDIte]
          exact (continuous_apply i).add continuous_const
      exact ⟨(hW_comp.image haff_cont).isClosed, hW_conv.affine_image (affU m)⟩
    verts := verts
    hverts_nonempty := by
      intro Q hQ
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hQ
      have hex : ∃ m' ∈ C_grid, Q_cell m' = Q_cell m := ⟨m, hm, rfl⟩
      simp only [verts, dif_pos hex]
      exact (Finset.univ_nonempty (α := Fin n → Bool)).image _
    hverts_hull := by
      intro Q hQ
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hQ
      have hex : ∃ m' ∈ C_grid, Q_cell m' = Q_cell m := ⟨m, hm, rfl⟩
      have hch_eq : hex.choose = m := hQ_inj hex.choose_spec.2
      have hbox := box_eq_convexHull_corners (fun k ↦ (m k : ℝ) * half) (fun k ↦ ((m k : ℝ) + 1) * half)
        (fun k ↦ by linarith)
      change affU m '' W_cell m = _
      rw [show W_cell m = Set.pi Set.univ fun k : Fin n ↦ Set.Icc ((m k : ℝ) * half) (((m k : ℝ) + 1) * half) from rfl,
        hbox, AffineMap.image_convexHull]
      congr 1
      ext u
      simp only [Set.mem_image, Set.mem_range, Set.mem_setOf_eq, verts, dif_pos hex,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, ⟨σ, rfl⟩, rfl⟩
        refine ⟨eV.symm ⟨uIntOf (cornerW hex.choose σ), hcornerU_mem hex.choose hex.choose_spec.1 σ⟩,
          ⟨σ, rfl⟩, ?_⟩
        have hw_eq : (fun k : Fin n ↦ if σ k = true then ((m k : ℝ) + 1) * half else (m k : ℝ) * half) =
            uOf (cornerW m σ) := by
          ext k; dsimp only [uOf, cornerW]; cases σ k <;> simp <;> ring
        have hw_mem : uOf (cornerW m σ) ∈ W_cell m := by
          intro k _; dsimp only [uOf, cornerW]; cases σ k <;> simp <;> constructor <;> linarith
        simp only [marks, G_fold, Equiv.apply_symm_apply, hch_eq]
        rw [hw_eq, haffU_eq_wToU m _ hw_mem, huIntOf_eq]
      · rintro ⟨l, ⟨σ, rfl⟩, rfl⟩
        refine ⟨uOf (cornerW m σ), ⟨σ, ?_⟩, ?_⟩
        · ext k; dsimp only [uOf, cornerW]; cases σ k <;> simp <;> ring
        · have hw_mem : uOf (cornerW m σ) ∈ W_cell m := by
            intro k _; dsimp only [uOf, cornerW]; cases σ k <;> simp <;> constructor <;> linarith
          simp only [marks, G_fold, Equiv.apply_symm_apply, hch_eq]
          rw [haffU_eq_wToU m _ hw_mem, huIntOf_eq]
    G_fold := G_fold
    hG_proj := fun _ ↦ rfl
    hG_cont := by
      have hpad_cont : Continuous pad := continuous_pi fun k ↦ by
        by_cases hk : k < n
        · simp only [pad, hk, ↓reduceDIte]; exact continuous_apply (⟨k, hk⟩ : Fin n)
        · simp only [pad, hk, ↓reduceDIte]; exact continuous_const
      have hv_cont : Continuous vSeq := continuous_pi fun k ↦
        (continuous_foldV (fun _ ↦ s2) (fun _ ↦ s2) h (fun _ ↦ hs2_pos.le) (fun _ ↦ hs2_pos.le) hh.le k.val).comp hpad_cont
      have hz_cont : Continuous (fun u ↦ zSeq u n) :=
        (continuous_foldZ (fun _ ↦ s2) (fun _ ↦ s2) h (fun _ ↦ hs2_pos.le) (fun _ ↦ hs2_pos.le) hh.le n).comp hpad_cont
      have hc : Continuous G_fold := by
        refine continuous_id.prodMk (hv_cont.prodMk (continuous_pi fun r ↦ ?_))
        by_cases hr : r = r0
        · simp only [hr, ↓reduceIte]; exact hz_cont
        · simp only [hr, ↓reduceIte]; exact continuous_const
      exact hc.continuousOn
    pieceGraph := pieceGraph
    hG_piece := by
      intro Q hQ u hu
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hQ
      obtain ⟨w, hw, rfl⟩ := hu
      dsimp only [pieceGraph]
      rw [hmOf_eq m hm]
      exact hmkGraph_eq m w hw
    hG_verts := fun _ _ _ _ ↦ rfl
    hmarks_u_bound := fun l k ↦ by
      have hmem : (eV l).1 k ∈ V_1d := Fintype.mem_piFinset.mp (eV l).2 k
      rw [Finset.mem_Icc] at hmem
      have habs_int : |(eV l).1 k| ≤ (M : ℤ) + 1 := abs_le.mpr hmem
      have habs_real : |((eV l).1 k : ℝ)| ≤ (M : ℝ) + 1 := by exact_mod_cast habs_int
      have hceil : (⌈6 / h⌉₊ : ℝ) ≤ 6 / h + 1 := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 6 / h)).le
      have hM_le : (M : ℝ) + 1 ≤ 6 / h + 4 := by dsimp only [M]; push_cast; linarith
      change |((eV l).1 k : ℝ) * half| ≤ 3 + 2 * h
      rw [abs_mul, abs_of_pos hhalf_pos]
      have hmul : |((eV l).1 k : ℝ)| * half ≤ (6 / h + 4) * half :=
        mul_le_mul_of_nonneg_right (habs_real.trans hM_le) hhalf_pos.le
      have hval : (6 / h + 4) * half = 3 + 2 * h := by dsimp only [half]; field_simp [hh.ne']; ring
      linarith
    hmarks_tube := fun l ↦ by
      let u := uOf (eV l).1
      have hz_div_le : ∀ m : ℕ, m ≤ n → |zSeq u m / s2| ≤ half := fun m hm ↦ by
        cases m with
        | zero => simp [zSeq, foldZ, hhalf_pos.le]
        | succ j =>
          rw [hz_succ u ⟨j, hm⟩]
          exact hfoldP_div_le (wSeq u ⟨j, hm⟩)
      constructor
      · have hsq : ‖WithLp.toLp 2 ((marks l).2.1 - (1 / 2 : ℝ) • (marks l).1)‖ ^ 2 ≤ (((n : ℝ) + 1) * h) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hterm : ∀ k : Fin n, ‖((marks l).2.1 - (1 / 2 : ℝ) • (marks l).1) k‖ ^ 2 ≤ half ^ 2 := fun k ↦ by
            have hdiff : ((marks l).2.1 - (1 / 2 : ℝ) • (marks l).1) k = -(zSeq u k.val / s2) := by
              change vSeq u k - (1 / 2 : ℝ) * u k = -(zSeq u k.val / s2)
              rw [hv_eq u k]; ring
            rw [hdiff, Real.norm_eq_abs, abs_neg]
            exact sq_le_sq' (by linarith [abs_nonneg (zSeq u k.val / s2), hhalf_pos]) (hz_div_le k.val k.isLt.le)
          calc ∑ k : Fin n, ‖((marks l).2.1 - (1 / 2 : ℝ) • (marks l).1) k‖ ^ 2
              ≤ ∑ _k : Fin n, half ^ 2 := Finset.sum_le_sum fun k _ ↦ hterm k
            _ = (n : ℝ) * half ^ 2 := by simp
            _ ≤ (((n : ℝ) + 1) * h) ^ 2 := by
                dsimp only [half]
                have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                nlinarith [sq_nonneg h, sq_nonneg (n : ℝ)]
        nlinarith [norm_nonneg (WithLp.toLp 2 ((marks l).2.1 - (1 / 2 : ℝ) • (marks l).1)),
          mul_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1) hh]
      · have hsq : ‖WithLp.toLp 2 (marks l).2.2‖ ^ 2 ≤ h ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hsum : ∑ r : Fin (N - n), ‖(marks l).2.2 r‖ ^ 2 = |zSeq u n| ^ 2 := by
            rw [Finset.sum_eq_single r0]
            · simp [marks, G_fold, Real.norm_eq_abs, u]
            · intro r _ hr; simp [marks, G_fold, hr]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          rw [hsum]
          have hz_le : |zSeq u n| ≤ h := by
            have h1 := hz_div_le n le_rfl
            rw [abs_div, abs_of_pos hs2_pos, div_le_iff₀ hs2_pos] at h1
            have hs2_le : s2 ≤ 2 := by nlinarith [hs2_sq, hs2_pos]
            dsimp only [half] at h1
            nlinarith
          exact sq_le_sq' (by linarith [abs_nonneg (zSeq u n), hh]) hz_le
        nlinarith [norm_nonneg (WithLp.toLp 2 (marks l).2.2), hh]
    hG_lip := fun u₁ u₂ ↦ by
      have hz_lip : ∀ m : ℕ, m ≤ n →
          |zSeq u₁ m - zSeq u₂ m| ≤ s2 * (m : ℝ) * ‖WithLp.toLp 2 (u₁ - u₂)‖ := fun m hm ↦ by
        induction m with
        | zero => simp [zSeq, foldZ]
        | succ j ih =>
          let jf : Fin n := ⟨j, hm⟩
          rw [hz_succ u₁ jf, hz_succ u₂ jf]
          have h1 := foldP_sqrt2_lipschitz h hh (wSeq u₁ jf) (wSeq u₂ jf)
          have h2 : |wSeq u₁ jf - wSeq u₂ jf| ≤ |u₁ jf - u₂ jf| + |zSeq u₁ j - zSeq u₂ j| / s2 := by
            have heq : wSeq u₁ jf - wSeq u₂ jf = (u₁ jf - u₂ jf) - (zSeq u₁ j - zSeq u₂ j) / s2 := by
              dsimp only [wSeq]; ring
            rw [heq]
            calc |(u₁ jf - u₂ jf) - (zSeq u₁ j - zSeq u₂ j) / s2|
                ≤ |u₁ jf - u₂ jf| + |(zSeq u₁ j - zSeq u₂ j) / s2| := abs_sub _ _
              _ = |u₁ jf - u₂ jf| + |zSeq u₁ j - zSeq u₂ j| / s2 := by rw [abs_div, abs_of_pos hs2_pos]
          have h3 : |u₁ jf - u₂ jf| ≤ ‖WithLp.toLp 2 (u₁ - u₂)‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (u₁ - u₂)) jf
          have h4 := ih (Nat.le_of_succ_le hm)
          have h5 : s2 * |wSeq u₁ jf - wSeq u₂ jf| ≤ s2 * |u₁ jf - u₂ jf| + |zSeq u₁ j - zSeq u₂ j| := by
            have := mul_le_mul_of_nonneg_left h2 hs2_pos.le
            rw [mul_add, mul_div_cancel₀ _ hs2_pos.ne'] at this
            exact this
          push_cast
          nlinarith [hs2_pos]
      constructor
      · have hsq : ‖WithLp.toLp 2 ((G_fold u₁).2.1 - (G_fold u₂).2.1)‖ ^ 2 ≤
            (((n : ℝ) + 1) ^ 2 * ‖WithLp.toLp 2 (u₁ - u₂)‖) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hterm : ∀ k : Fin n, ‖((G_fold u₁).2.1 - (G_fold u₂).2.1) k‖ ^ 2 ≤
              (((n : ℝ) + 1 / 2) * ‖WithLp.toLp 2 (u₁ - u₂)‖) ^ 2 := fun k ↦ by
            have hdiff : ((G_fold u₁).2.1 - (G_fold u₂).2.1) k =
                (u₁ k - u₂ k) / 2 - (zSeq u₁ k.val - zSeq u₂ k.val) / s2 := by
              change vSeq u₁ k - vSeq u₂ k = _; rw [hv_eq u₁ k, hv_eq u₂ k]; ring
            rw [hdiff, Real.norm_eq_abs]
            have h1 : |(u₁ k - u₂ k) / 2 - (zSeq u₁ k.val - zSeq u₂ k.val) / s2| ≤
                |u₁ k - u₂ k| / 2 + |zSeq u₁ k.val - zSeq u₂ k.val| / s2 := by
              calc |(u₁ k - u₂ k) / 2 - (zSeq u₁ k.val - zSeq u₂ k.val) / s2|
                  ≤ |(u₁ k - u₂ k) / 2| + |(zSeq u₁ k.val - zSeq u₂ k.val) / s2| := abs_sub _ _
                _ = |u₁ k - u₂ k| / 2 + |zSeq u₁ k.val - zSeq u₂ k.val| / s2 := by
                    rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hs2_pos]
            have h2 : |u₁ k - u₂ k| ≤ ‖WithLp.toLp 2 (u₁ - u₂)‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (u₁ - u₂)) k
            have h3 : |zSeq u₁ k.val - zSeq u₂ k.val| / s2 ≤ (k.val : ℝ) * ‖WithLp.toLp 2 (u₁ - u₂)‖ := by
              rw [div_le_iff₀ hs2_pos]
              linarith [hz_lip k.val k.isLt.le]
            have hk_le : (k.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast k.isLt.le
            have habs : |(u₁ k - u₂ k) / 2 - (zSeq u₁ k.val - zSeq u₂ k.val) / s2| ≤
                ((n : ℝ) + 1 / 2) * ‖WithLp.toLp 2 (u₁ - u₂)‖ := by
              nlinarith [norm_nonneg (WithLp.toLp 2 (u₁ - u₂))]
            have hnn1 : (0 : ℝ) ≤ (n : ℝ) + 1 / 2 := by positivity
            have hmn1 : 0 ≤ ((n : ℝ) + 1 / 2) * ‖WithLp.toLp 2 (u₁ - u₂)‖ :=
              mul_nonneg hnn1 (norm_nonneg (WithLp.toLp 2 (u₁ - u₂)))
            exact sq_le_sq' (by linarith [abs_nonneg ((u₁ k - u₂ k) / 2 - (zSeq u₁ k.val - zSeq u₂ k.val) / s2), hmn1]) habs
          have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          calc ∑ k : Fin n, ‖((G_fold u₁).2.1 - (G_fold u₂).2.1) k‖ ^ 2
              ≤ ∑ _k : Fin n, (((n : ℝ) + 1 / 2) * ‖WithLp.toLp 2 (u₁ - u₂)‖) ^ 2 :=
                Finset.sum_le_sum fun k _ ↦ hterm k
            _ = (n : ℝ) * (((n : ℝ) + 1 / 2) * ‖WithLp.toLp 2 (u₁ - u₂)‖) ^ 2 := by simp
            _ ≤ (((n : ℝ) + 1) ^ 2 * ‖WithLp.toLp 2 (u₁ - u₂)‖) ^ 2 := by
                have hle : (n : ℝ) * ((n : ℝ) + 1 / 2) ^ 2 ≤ ((n : ℝ) + 1) ^ 4 := by nlinarith [sq_nonneg (n : ℝ)]
                have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖WithLp.toLp 2 (u₁ - u₂)‖)
                linarith
        have hnn2 : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by positivity
        nlinarith [norm_nonneg (WithLp.toLp 2 ((G_fold u₁).2.1 - (G_fold u₂).2.1)),
          mul_nonneg hnn2 (norm_nonneg (WithLp.toLp 2 (u₁ - u₂)))]
      · have hsq : ‖WithLp.toLp 2 ((G_fold u₁).2.2 - (G_fold u₂).2.2)‖ ^ 2 ≤
            ((2 * (n : ℝ) + 2) * ‖WithLp.toLp 2 (u₁ - u₂)‖) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hsum : ∑ r : Fin (N - n), ‖((G_fold u₁).2.2 - (G_fold u₂).2.2) r‖ ^ 2 =
              |zSeq u₁ n - zSeq u₂ n| ^ 2 := by
            rw [Finset.sum_eq_single r0]
            · simp [G_fold, Real.norm_eq_abs]
            · intro r _ hr; simp [G_fold, hr]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          rw [hsum]
          have hs2_le : s2 ≤ 2 := by nlinarith [hs2_sq, hs2_pos]
          have hzn : |zSeq u₁ n - zSeq u₂ n| ≤ (2 * (n : ℝ) + 2) * ‖WithLp.toLp 2 (u₁ - u₂)‖ := by
            have h1 := hz_lip n le_rfl
            have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            have hprod_nn : 0 ≤ (n : ℝ) * ‖WithLp.toLp 2 (u₁ - u₂)‖ := mul_nonneg hn_nn (norm_nonneg _)
            nlinarith [norm_nonneg (WithLp.toLp 2 (u₁ - u₂)), hprod_nn]
          have hnn3 : (0 : ℝ) ≤ 2 * (n : ℝ) + 2 := by positivity
          have hmn3 : 0 ≤ (2 * (n : ℝ) + 2) * ‖WithLp.toLp 2 (u₁ - u₂)‖ :=
            mul_nonneg hnn3 (norm_nonneg (WithLp.toLp 2 (u₁ - u₂)))
          exact sq_le_sq' (by linarith [abs_nonneg (zSeq u₁ n - zSeq u₂ n), hmn3]) hzn
        have hnn3 : (0 : ℝ) ≤ 2 * (n : ℝ) + 2 := by positivity
        have hmn3 : 0 ≤ (2 * (n : ℝ) + 2) * ‖WithLp.toLp 2 (u₁ - u₂)‖ :=
          mul_nonneg hnn3 (norm_nonneg (WithLp.toLp 2 (u₁ - u₂)))
        nlinarith [norm_nonneg (WithLp.toLp 2 ((G_fold u₁).2.2 - (G_fold u₂).2.2)), hmn3]
    hG_zero := by
      have hz_div_le : ∀ m : ℕ, m ≤ n → |zSeq 0 m / s2| ≤ half := fun m hm ↦ by
        cases m with
        | zero => simp [zSeq, foldZ, hhalf_pos.le]
        | succ j => rw [hz_succ 0 ⟨j, hm⟩]; exact hfoldP_div_le (wSeq 0 ⟨j, hm⟩)
      constructor
      · have hsq : ‖WithLp.toLp 2 (G_fold 0).2.1‖ ^ 2 ≤ (((n : ℝ) + 1) * h) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hterm : ∀ k : Fin n, ‖(G_fold 0).2.1 k‖ ^ 2 ≤ half ^ 2 := fun k ↦ by
            have hval : (G_fold 0).2.1 k = -(zSeq 0 k.val / s2) := by
              change vSeq 0 k = _; rw [hv_eq 0 k]; simp
            rw [hval, Real.norm_eq_abs, abs_neg]
            exact sq_le_sq' (by linarith [abs_nonneg (zSeq 0 k.val / s2), hhalf_pos]) (hz_div_le k.val k.isLt.le)
          calc ∑ k : Fin n, ‖(G_fold 0).2.1 k‖ ^ 2
              ≤ ∑ _k : Fin n, half ^ 2 := Finset.sum_le_sum fun k _ ↦ hterm k
            _ = (n : ℝ) * half ^ 2 := by simp
            _ ≤ (((n : ℝ) + 1) * h) ^ 2 := by
                dsimp only [half]; have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                nlinarith [sq_nonneg h, sq_nonneg (n : ℝ)]
        nlinarith [norm_nonneg (WithLp.toLp 2 (G_fold 0).2.1), mul_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1) hh]
      · have hsq : ‖WithLp.toLp 2 (G_fold 0).2.2‖ ^ 2 ≤ h ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hsum : ∑ r : Fin (N - n), ‖(G_fold 0).2.2 r‖ ^ 2 = |zSeq 0 n| ^ 2 := by
            rw [Finset.sum_eq_single r0]
            · simp [G_fold, Real.norm_eq_abs]
            · intro r _ hr; simp [G_fold, hr]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          rw [hsum]
          have hz_le : |zSeq 0 n| ≤ h := by
            have h1 := hz_div_le n le_rfl
            rw [abs_div, abs_of_pos hs2_pos, div_le_iff₀ hs2_pos] at h1
            have hs2_le : s2 ≤ 2 := by nlinarith [hs2_sq, hs2_pos]
            dsimp only [half] at h1; nlinarith
          exact sq_le_sq' (by linarith [abs_nonneg (zSeq 0 n), hh]) hz_le
        nlinarith [norm_nonneg (WithLp.toLp 2 (G_fold 0).2.2), hh]
  }⟩

/-- **Step 8.4 data (§3, pp. 9–10)**: Chartwise piecewise-isometric maps after `a` center-color
rounds of `uniform_mark_selection` + `a'` mark-color rounds of `Correction.one_point_correction_convex`,
coinciding on all `1.5 ρ` overlap balls and carrying uniform Eq. (6)-ready piece bounds. -/
structure ChartMapsData (n N m a : ℕ) (b h C_mid : ℝ)
    (K Ω : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (P : EuclideanSpace ℝ (Fin n) → PolarData n N)
    (numC : ℕ) (rankC : Fin numC → ℕ)
    (domC : Fin numC → Set (EuclideanSpace ℝ (Fin n)))
    (constr : (α : Fin numC) → (x : EuclideanSpace ℝ (Fin n)) → ConstraintData (P x) (rankC α))
    (ε δ_osc : ℝ) (net : ChartNetData n N m a b h K Ω F P numC rankC domC constr ε δ_osc) where
  U_chart : net.ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)
  pieces_chart : net.ι → Finset (Set (EuclideanSpace ℝ (Fin n)))
  aff_chart : net.ι → Set (EuclideanSpace ℝ (Fin n)) →
    (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N))
  hcont_chart : ∀ i, ContinuousOn (U_chart i) {x ∈ Ω | auxDist P Ω x (net.center i) ≤ 1.5 * net.ρ}
  hcover_chart : ∀ i, {x ∈ Ω | auxDist P Ω x (net.center i) ≤ 1.5 * net.ρ} ⊆
    ⋃ Q ∈ pieces_chart i, Q
  hpiece_chart : ∀ i, ∀ Q ∈ pieces_chart i,
    IsClosed Q ∧ Convex ℝ Q ∧ Isometry (aff_chart i Q) ∧
    ∀ x ∈ Q, U_chart i x = aff_chart i Q x
  hcoincide : ∀ i j, ∀ x ∈ Ω,
    auxDist P Ω x (net.center i) ≤ 1.5 * net.ρ →
    auxDist P Ω x (net.center j) ≤ 1.5 * net.ρ →
    U_chart i x = U_chart j x
  happrox_chart : ∀ i, ∀ x ∈ K, auxDist P Ω x (net.center i) ≤ 1.5 * net.ρ →
    dist (U_chart i x) (F x) < ε
  heq6_chart : ∀ i, ∀ Q ∈ pieces_chart i, ∀ x ∈ Q ∩ K,
    auxDist P Ω x (net.center i) ≤ 1.5 * net.ρ →
    let A : Matrix (Fin N) (Fin n) ℝ :=
      fun r c ↦ ((aff_chart i Q).linear (EuclideanSpace.single c 1)).ofLp r
    (∀ v : Fin n → ℝ,
      Real.sqrt (dotProduct (((A - (P x).J) * (P x).T⁻¹).mulVec v)
        (((A - (P x).J) * (P x).T⁻¹).mulVec v)) +
      Real.sqrt (dotProduct (((P x).T⁻¹ * (1 - (P x).Jᵀ * A) * (P x).T⁻¹).mulVec v)
        (((P x).T⁻¹ * (1 - (P x).Jᵀ * A) * (P x).T⁻¹).mulVec v)) ≤
        C_mid * Real.sqrt (dotProduct v v)) ∧
    ∀ α : Fin numC, x ∈ domC α →
      let D := 1 - (constr α x).Vᵀ * A * (constr α x).L
      IsUnit D ∧
      ∀ v : Fin (rankC α) → ℝ,
        dotProduct (((constr α x).H * D⁻¹ * (constr α x).H).mulVec v)
          (((constr α x).H * D⁻¹ * (constr α x).H).mulVec v) ≤
          C_mid ^ 2 * dotProduct v v

/-- Extend an isometric matrix `J : ℝ^{N×n}` (`Jᵀ J = 1`, `n < N`) by an orthonormal
complement `J_perp : ℝ^{N×(N-n)}` satisfying `J_perpᵀ J_perp = 1`, `Jᵀ J_perp = 0`, `J_perpᵀ J = 0`. -/
private lemma exists_orthonormal_complement {n N : ℕ} (hcodim : n < N)
    (J : Matrix (Fin N) (Fin n) ℝ) (hJ : Jᵀ * J = 1) :
    ∃ J_perp : Matrix (Fin N) (Fin (N - n)) ℝ,
      J_perpᵀ * J_perp = 1 ∧ Jᵀ * J_perp = 0 ∧ J_perpᵀ * J = 0 := by
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) := Matrix.toEuclideanLin J
  have hf_inj : Function.Injective f := by
    intro u v huv
    have hsub : J.mulVec (u.ofLp - v.ofLp) = 0 := by
      rw [Matrix.mulVec_sub]
      have : J.mulVec u.ofLp = J.mulVec v.ofLp := congrArg WithLp.ofLp huv
      rw [this, sub_self]
    have h0 : u.ofLp - v.ofLp = 0 := by
      have := congrArg (Jᵀ.mulVec) hsub
      rw [Matrix.mulVec_mulVec, hJ, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact this
    ext k; exact sub_eq_zero.mp (congrFun h0 k)
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := LinearMap.range f
  have hfinS : Module.finrank ℝ S = n := by
    rw [LinearMap.finrank_range_of_inj hf_inj, finrank_euclideanSpace_fin]
  have hfinSp : Module.finrank ℝ Sᗮ = N - n := by
    have hadd := Submodule.finrank_add_finrank_orthogonal S
    rw [finrank_euclideanSpace_fin, hfinS] at hadd
    omega
  let b_orth : OrthonormalBasis (Fin (N - n)) ℝ Sᗮ := stdOrthonormalBasis ℝ Sᗮ |>.reindex (finCongr hfinSp)
  let J_perp : Matrix (Fin N) (Fin (N - n)) ℝ := fun r c ↦ (b_orth c).1.ofLp r
  have hdot_eq : ∀ u v : EuclideanSpace ℝ (Fin N),
      dotProduct u.ofLp v.ofLp = @inner ℝ _ _ u v := fun u v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  refine ⟨J_perp, ?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    simp only [Matrix.one_apply, J_perp]
    have h1 : ∑ r : Fin N, (b_orth i).1.ofLp r * (b_orth j).1.ofLp r =
        @inner ℝ _ _ (b_orth i).1 (b_orth j).1 := hdot_eq (b_orth i).1 (b_orth j).1
    rw [h1]
    have h2 : @inner ℝ _ _ (b_orth i).1 (b_orth j).1 = @inner ℝ _ _ (b_orth i) (b_orth j) := rfl
    rw [h2, orthonormal_iff_ite.mp b_orth.orthonormal i j]
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    simp only [Matrix.zero_apply, J_perp]
    have hcol : f (EuclideanSpace.single i 1) ∈ S := LinearMap.mem_range_self f _
    have horth : @inner ℝ _ _ (f (EuclideanSpace.single i 1)) (b_orth j).1 = 0 :=
      Submodule.inner_right_of_mem_orthogonal hcol (b_orth j).2
    rw [← hdot_eq] at horth
    have hfe : (f (EuclideanSpace.single i 1)).ofLp = fun r ↦ J r i := by
      ext r
      change (J.mulVec (EuclideanSpace.single i (1 : ℝ)).ofLp) r = J r i
      have hsing : (EuclideanSpace.single i (1 : ℝ)).ofLp = Pi.single i 1 := by
        ext k; simp [EuclideanSpace.single, Pi.single_apply]
      rw [hsing, Matrix.mulVec_single]
      simp
    rw [hfe] at horth
    simpa [dotProduct] using horth
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    simp only [Matrix.zero_apply, J_perp]
    have hcol : f (EuclideanSpace.single j 1) ∈ S := LinearMap.mem_range_self f _
    have horth : @inner ℝ _ _ (b_orth i).1 (f (EuclideanSpace.single j 1)) = 0 :=
      Submodule.inner_left_of_mem_orthogonal hcol (b_orth i).2
    rw [← hdot_eq] at horth
    have hfe : (f (EuclideanSpace.single j 1)).ofLp = fun r ↦ J r j := by
      ext r
      change (J.mulVec (EuclideanSpace.single j (1 : ℝ)).ofLp) r = J r j
      have hsing : (EuclideanSpace.single j (1 : ℝ)).ofLp = Pi.single j 1 := by
        ext k; simp [EuclideanSpace.single, Pi.single_apply]
      rw [hsing, Matrix.mulVec_single]
      simp
    rw [hfe] at horth
    simpa [dotProduct] using horth

/-- Neumann-series invertibility and norm bound: if `‖M v‖₂ ≤ (1 / 2) ‖v‖₂`, then `1 + M` is
a unit and `‖(1 + M)⁻¹ v‖₂ ≤ 2 ‖v‖₂`. -/
private lemma matrix_neumann_inv_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ v : Fin n → ℝ, dotProduct (M.mulVec v) (M.mulVec v) ≤ (1 / 2 : ℝ) ^ 2 * dotProduct v v) :
    IsUnit (1 + M) ∧
    ∀ v : Fin n → ℝ, dotProduct (((1 + M)⁻¹).mulVec v) (((1 + M)⁻¹).mulVec v) ≤ 4 * dotProduct v v := by
  have hlow : ∀ v : Fin n → ℝ,
      (1 / 4 : ℝ) * dotProduct v v ≤ dotProduct ((1 + M).mulVec v) ((1 + M).mulVec v) := by
    intro v
    have hnorm : ‖WithLp.toLp 2 (M.mulVec v)‖ ≤ (1 / 2 : ℝ) * ‖WithLp.toLp 2 v‖ := by
      have h1 : ‖WithLp.toLp 2 (M.mulVec v)‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖WithLp.toLp 2 v‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hM v
      nlinarith [norm_nonneg (WithLp.toLp 2 (M.mulVec v)), norm_nonneg (WithLp.toLp 2 v)]
    have hrev : (1 / 2 : ℝ) * ‖WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 2 ((1 + M).mulVec v)‖ := by
      have htri := norm_sub_norm_le (WithLp.toLp 2 v) (WithLp.toLp 2 (-(M.mulVec v)))
      have heq : WithLp.toLp 2 v - WithLp.toLp 2 (-(M.mulVec v)) = WithLp.toLp 2 ((1 + M).mulVec v) := by
        ext k; simp [Matrix.add_mulVec, Matrix.one_mulVec]
      have hneg : ‖WithLp.toLp 2 (-(M.mulVec v))‖ = ‖WithLp.toLp 2 (M.mulVec v)‖ := by
        change ‖-(WithLp.toLp 2 (M.mulVec v))‖ = _; rw [norm_neg]
      rw [heq, hneg] at htri
      linarith
    have hsq : ((1 / 2 : ℝ) * ‖WithLp.toLp 2 v‖) ^ 2 ≤ ‖WithLp.toLp 2 ((1 + M).mulVec v)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hrev 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    have hsq' : (1 / 4 : ℝ) * ∑ i : Fin n, v i ^ 2 ≤ ∑ i : Fin n, ((1 + M).mulVec v) i ^ 2 := by
      have hnum : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
      rw [hnum] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    simpa [dotProduct, sq] using hsq'
  have hunit : IsUnit (1 + M) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv
    have hsub : (1 + M).mulVec (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have h0 := hlow (u - v)
    rw [hsub, dotProduct_zero] at h0
    have hnn : 0 ≤ dotProduct (u - v) (u - v) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hdot0 : dotProduct (u - v) (u - v) = 0 := by linarith
    ext k
    have hk : (u k - v k) ^ 2 ≤ dotProduct (u - v) (u - v) := by
      simpa [dotProduct, sq] using
        Finset.single_le_sum (f := fun i ↦ (u i - v i) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    have hsq0 : (u k - v k) ^ 2 = 0 := le_antisymm (hk.trans hdot0.le) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  refine ⟨hunit, fun v ↦ ?_⟩
  have hmul : (1 + M) * (1 + M)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (1 + M) ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have h1 := hlow (((1 + M)⁻¹).mulVec v)
  rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec] at h1
  linarith

/-- Elementary adjugate inverse norm bound: if `‖A v‖₂ ≤ K ‖v‖₂` and `0 < δ < |A.det|`,
then `IsUnit A` and `‖A⁻¹ v‖₂ ≤ ((j : ℝ) * (j.factorial : ℝ) * (K + 1) ^ j / δ) ‖v‖₂`. -/
private lemma matrix_adjugate_inv_bound {j : ℕ} (A : Matrix (Fin j) (Fin j) ℝ)
    (K δ : ℝ) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hA : ∀ v : Fin j → ℝ, dotProduct (A.mulVec v) (A.mulVec v) ≤ K ^ 2 * dotProduct v v)
    (hdet : δ < |A.det|) :
    IsUnit A ∧
    let Cinv : ℝ := (j : ℝ) * (Nat.factorial j : ℝ) * (K + 1) ^ j / δ
    ∀ v : Fin j → ℝ, dotProduct (A⁻¹.mulVec v) (A⁻¹.mulVec v) ≤ Cinv ^ 2 * dotProduct v v := by
  have hdet_ne : A.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hdet; linarith
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
  refine ⟨hunit, ?_⟩
  dsimp only
  have hentry : ∀ a b : Fin j, |A a b| ≤ K + 1 := fun a b ↦ by
    have hb := hA (Pi.single b 1)
    have hdot1 : dotProduct (Pi.single b (1 : ℝ)) (Pi.single b 1) = 1 := by simp
    have hcol : A.mulVec (Pi.single b 1) = fun r ↦ A r b := by ext r; simp [Matrix.mulVec_single]
    rw [hdot1, mul_one, hcol] at hb
    have hle : (A a b) ^ 2 ≤ ∑ r : Fin j, (A r b) ^ 2 :=
      Finset.single_le_sum (f := fun r ↦ (A r b) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
    have hsum : ∑ r : Fin j, (A r b) ^ 2 ≤ K ^ 2 := by simpa [dotProduct, sq] using hb
    exact (abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith) hK)).trans (by linarith)
  have hadj_entry : ∀ a b : Fin j, |A.adjugate a b| ≤ (Nat.factorial j : ℝ) * (K + 1) ^ j := by
    intro a b
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    simp only [Units.smul_def, zsmul_eq_mul]
    have hterm : ∀ σ : Equiv.Perm (Fin j),
        |(Equiv.Perm.sign σ : ℝ) * ∏ r : Fin j, (A.updateRow b (Pi.single a 1)) (σ r) r| ≤ (K + 1) ^ j := by
      intro σ
      rw [abs_mul]
      have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsign, one_mul, Finset.abs_prod]
      have hfactor : ∀ r : Fin j, |(A.updateRow b (Pi.single a 1)) (σ r) r| ≤ K + 1 := fun r ↦ by
        by_cases hr : σ r = b
        · rw [hr, Matrix.updateRow_self]
          by_cases hra : r = a
          · subst hra; simp [Pi.single_apply]; linarith
          · simp [Pi.single_apply, hra]; linarith
        · rw [Matrix.updateRow_ne hr]; exact hentry (σ r) r
      have hprod_le : ∏ r : Fin j, |(A.updateRow b (Pi.single a 1)) (σ r) r| ≤ ∏ _r : Fin j, (K + 1) := by
        refine Finset.induction_on (Finset.univ : Finset (Fin j)) (by simp) fun r s hr ih ↦ ?_
        rw [Finset.prod_insert hr, Finset.prod_insert hr]
        exact mul_le_mul (hfactor r) ih (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by linarith)
      exact hprod_le.trans (by simp)
    calc |∑ σ : Equiv.Perm (Fin j), (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin j, (A.updateRow b (Pi.single a 1)) (σ r) r|
        ≤ ∑ σ : Equiv.Perm (Fin j), |(Equiv.Perm.sign σ : ℝ) * ∏ r : Fin j, (A.updateRow b (Pi.single a 1)) (σ r) r| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin j), (K + 1) ^ j := Finset.sum_le_sum fun σ _ ↦ hterm σ
      _ = (Nat.factorial j : ℝ) * (K + 1) ^ j := by simp [Fintype.card_perm]
  have hinv_entry : ∀ a b : Fin j, |A⁻¹ a b| ≤ (Nat.factorial j : ℝ) * (K + 1) ^ j / δ := by
    intro a b
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv]
    rw [inv_mul_eq_div]
    exact div_le_div₀ (by positivity) (hadj_entry a b) hδ hdet.le
  intro v
  have hfrob : dotProduct (A⁻¹.mulVec v) (A⁻¹.mulVec v) ≤
      (∑ a : Fin j, ∑ b : Fin j, (A⁻¹ a b) ^ 2) * dotProduct v v := by
    simp only [dotProduct, Matrix.mulVec]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin j)) (fun b ↦ A⁻¹ a b) v
  have hsum_le : ∑ a : Fin j, ∑ b : Fin j, (A⁻¹ a b) ^ 2 ≤
      ((j : ℝ) * (Nat.factorial j : ℝ) * (K + 1) ^ j / δ) ^ 2 := by
    set B : ℝ := (Nat.factorial j : ℝ) * (K + 1) ^ j / δ
    have hB_nn : 0 ≤ B := by positivity
    calc ∑ a : Fin j, ∑ b : Fin j, (A⁻¹ a b) ^ 2
        ≤ ∑ _a : Fin j, ∑ _b : Fin j, B ^ 2 := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
          have h1 := hinv_entry a b
          nlinarith [abs_nonneg (A⁻¹ a b), sq_abs (A⁻¹ a b)]
      _ = ((j : ℝ) * B) ^ 2 := by simp; ring
      _ = ((j : ℝ) * (Nat.factorial j : ℝ) * (K + 1) ^ j / δ) ^ 2 := by dsimp only [B]; ring
  exact hfrob.trans (mul_le_mul_of_nonneg_right hsum_le (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))

/-- **Step 8.4a (Eq. (7) + Eq. (10) coordinate dictionary)**: Given a `PolarData n N` `P`,
an orthonormal complement `J_perp` of `P.J`, and a `NullGraph n N` `G` with `‖G.B‖ ≤ K_B`,
when `‖P.T‖ ≤ τ₀` satisfies `τ₀ ^ 2 * K_B ≤ 1 / 2`:
1. `A := P.J * Dxy + J_perp * Dxw` (with `M = T B T`, `Dxy = (1 - M)(1 + M)⁻¹`, `Dxw = Z T (1 + M)⁻¹`)
   is an **exact linear isometry** (`Aᵀ * A = 1`),
2. `A` satisfies **Eq. (6a)**: `‖(A - P.J) P.T⁻¹‖ + ‖P.T⁻¹ (1 - P.Jᵀ A) P.T⁻¹‖ ≤ 4 τ₀ K_B + 4 √K_B + 4 K_B`,
3. `H⁻¹ (1 - Vᵀ A L) H⁻¹` satisfies the **exact Eq. (10) expansion** with `(n, N, K_B)`-uniform
   error `≤ (1 / 2) γ² + 4 K_B² τ₀² + γ (4 τ₀ K_B + 4 √K_B)`. -/
private theorem nullGraph_to_isometry_eq6a {n N : ℕ}
    (P : PolarData n N)
    (J_perp : Matrix (Fin N) (Fin (N - n)) ℝ)
    (hJp : J_perpᵀ * J_perp = 1) (hJJp : P.Jᵀ * J_perp = 0) (hJpJ : J_perpᵀ * P.J = 0)
    (G : NullGraph n N) (K_B τ₀ : ℝ) (hKB : 0 ≤ K_B) (hτ₀ : 0 ≤ τ₀)
    (hB : ∀ v : Fin n → ℝ, dotProduct (G.B.mulVec v) (G.B.mulVec v) ≤ K_B ^ 2 * dotProduct v v)
    (hT : ∀ v : Fin n → ℝ, dotProduct (P.T.mulVec v) (P.T.mulVec v) ≤ τ₀ ^ 2 * dotProduct v v)
    (hsmall : τ₀ ^ 2 * K_B ≤ 1 / 2) :
    let M := P.T * G.B * P.T
    let Dxy := (1 - M) * (1 + M)⁻¹
    let Dxw := (G.Z * P.T) * (1 + M)⁻¹
    let A := P.J * Dxy + J_perp * Dxw
    Aᵀ * A = 1 ∧
    ∀ v : Fin n → ℝ,
      Real.sqrt (dotProduct (((A - P.J) * P.T⁻¹).mulVec v) (((A - P.J) * P.T⁻¹).mulVec v)) +
      Real.sqrt (dotProduct ((P.T⁻¹ * (1 - P.Jᵀ * A) * P.T⁻¹).mulVec v)
        ((P.T⁻¹ * (1 - P.Jᵀ * A) * P.T⁻¹).mulVec v)) ≤
        (4 * τ₀ * K_B + 4 * Real.sqrt K_B + 4 * K_B) * Real.sqrt (dotProduct v v) := by
  let M : Matrix (Fin n) (Fin n) ℝ := P.T * G.B * P.T
  let Dxy : Matrix (Fin n) (Fin n) ℝ := (1 - M) * (1 + M)⁻¹
  let Dxw : Matrix (Fin (N - n)) (Fin n) ℝ := (G.Z * P.T) * (1 + M)⁻¹
  let A : Matrix (Fin N) (Fin n) ℝ := P.J * Dxy + J_perp * Dxw
  -- Operator-norm bound on `M = T B T`: `‖M v‖₂ ≤ (1 / 2) ‖v‖₂`.
  have hM_bound : ∀ v : Fin n → ℝ, dotProduct (M.mulVec v) (M.mulVec v) ≤ (1 / 2 : ℝ) ^ 2 * dotProduct v v := by
    intro v
    have h1 : dotProduct (M.mulVec v) (M.mulVec v) ≤ τ₀ ^ 2 * dotProduct ((G.B * P.T).mulVec v) ((G.B * P.T).mulVec v) := by
      simpa [M, Matrix.mul_assoc, Matrix.mulVec_mulVec] using hT ((G.B * P.T).mulVec v)
    have h2 : dotProduct ((G.B * P.T).mulVec v) ((G.B * P.T).mulVec v) ≤ K_B ^ 2 * dotProduct (P.T.mulVec v) (P.T.mulVec v) := by
      simpa [Matrix.mulVec_mulVec] using hB (P.T.mulVec v)
    have h3 := hT v
    have h4 : dotProduct (M.mulVec v) (M.mulVec v) ≤ (τ₀ ^ 2 * K_B) ^ 2 * dotProduct v v := by
      have hnn1 : 0 ≤ τ₀ ^ 2 := sq_nonneg τ₀
      have hnn2 : 0 ≤ K_B ^ 2 := sq_nonneg K_B
      calc dotProduct (M.mulVec v) (M.mulVec v)
          ≤ τ₀ ^ 2 * (K_B ^ 2 * (τ₀ ^ 2 * dotProduct v v)) :=
            h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hnn2)) hnn1)
        _ = (τ₀ ^ 2 * K_B) ^ 2 * dotProduct v v := by ring
    have hnn_tk : 0 ≤ τ₀ ^ 2 * K_B := by positivity
    exact h4.trans (mul_le_mul_of_nonneg_right (by nlinarith) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
  obtain ⟨h1M_unit, h1M_inv_bound⟩ := matrix_neumann_inv_bound M hM_bound
  have h1M_mul : (1 + M) * (1 + M)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (1 + M) ((Matrix.isUnit_iff_isUnit_det _).mp h1M_unit)
  have h1M_inv_mul : (1 + M)⁻¹ * (1 + M) = 1 :=
    Matrix.nonsing_inv_mul (1 + M) ((Matrix.isUnit_iff_isUnit_det _).mp h1M_unit)
  -- Also `T` is a unit (since `T` is positive definite).
  have hT_unit : IsUnit P.T := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv
    by_contra hne
    have hsub : P.T.mulVec (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have hpos := P.hT_pos (u - v) (sub_ne_zero.mpr hne)
    rw [hsub, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hT_mul_inv : P.T * P.T⁻¹ = 1 :=
    Matrix.mul_nonsing_inv P.T ((Matrix.isUnit_iff_isUnit_det _).mp hT_unit)
  have hT_inv_mul : P.T⁻¹ * P.T = 1 :=
    Matrix.nonsing_inv_mul P.T ((Matrix.isUnit_iff_isUnit_det _).mp hT_unit)
  -- Part 1: Exact isometry `Aᵀ * A = 1`.
  have hA_iso : Aᵀ * A = 1 := by
    have hD_sum : Dxyᵀ * Dxy + Dxwᵀ * Dxw = 1 := by
      have hM_symm : (2 : ℝ) • (M + Mᵀ) = (G.Z * P.T)ᵀ * (G.Z * P.T) := by
        have hMT : Mᵀ = P.T * G.Bᵀ * P.T := by
          simp only [M, Matrix.transpose_mul, P.hT_symm, Matrix.mul_assoc]
        calc (2 : ℝ) • (M + Mᵀ)
            = P.T * ((2 : ℝ) • (G.B + G.Bᵀ)) * P.T := by
              rw [hMT]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, M]
          _ = P.T * (G.Zᵀ * G.Z) * P.T := by rw [G.hnull]
          _ = (G.Z * P.T)ᵀ * (G.Z * P.T) := by
              simp only [Matrix.transpose_mul, P.hT_symm, Matrix.mul_assoc]
      have hmid : (1 - M)ᵀ * (1 - M) + (G.Z * P.T)ᵀ * (G.Z * P.T) = (1 + M)ᵀ * (1 + M) := by
        rw [← hM_symm]
        simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
          two_smul]
        abel
      calc Dxyᵀ * Dxy + Dxwᵀ * Dxw
          = ((1 + M)⁻¹)ᵀ * ((1 - M)ᵀ * (1 - M) + (G.Z * P.T)ᵀ * (G.Z * P.T)) * (1 + M)⁻¹ := by
            simp only [Dxy, Dxw, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = ((1 + M)⁻¹)ᵀ * ((1 + M)ᵀ * (1 + M)) * (1 + M)⁻¹ := by rw [hmid]
        _ = (((1 + M) * (1 + M)⁻¹)ᵀ) * ((1 + M) * (1 + M)⁻¹) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [h1M_mul, Matrix.transpose_one, Matrix.one_mul]
    calc Aᵀ * A
        = (Dxyᵀ * P.Jᵀ + Dxwᵀ * J_perpᵀ) * (P.J * Dxy + J_perp * Dxw) := by
          simp only [A, Matrix.transpose_add, Matrix.transpose_mul]
      _ = Dxyᵀ * (P.Jᵀ * P.J) * Dxy + Dxyᵀ * (P.Jᵀ * J_perp) * Dxw +
          Dxwᵀ * (J_perpᵀ * P.J) * Dxy + Dxwᵀ * (J_perpᵀ * J_perp) * Dxw := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
      _ = Dxyᵀ * Dxy + Dxwᵀ * Dxw := by
          rw [P.hJ, hJJp, hJpJ, hJp]
          simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      _ = 1 := hD_sum
  refine ⟨hA_iso, fun v ↦ ?_⟩
  -- Operator-norm bound on `1 + T² B`: `T⁻¹ (1 + M) T = 1 + T² B`.
  have h1T2B_bound : ∀ w : Fin n → ℝ,
      dotProduct (((P.T * (1 + M)⁻¹ * P.T⁻¹)).mulVec w) (((P.T * (1 + M)⁻¹ * P.T⁻¹)).mulVec w) ≤
        4 * dotProduct w w := by
    intro w
    -- Note `(P.T * (1 + M)⁻¹ * P.T⁻¹) = (1 + P.T * P.T * G.B)⁻¹`? Even simpler: let's bound `1 + T² B` directly!
    -- Wait: `‖(T² B) w‖₂ ≤ τ₀² K_B ‖w‖₂ ≤ (1 / 2) ‖w‖₂`, so `(1 + T² B)⁻¹` has norm `≤ 2`!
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
    have hconj : P.T * (1 + M)⁻¹ * P.T⁻¹ = (1 + P.T * P.T * G.B)⁻¹ := by
      have hmul : (1 + P.T * P.T * G.B) * (P.T * (1 + M)⁻¹ * P.T⁻¹) = 1 := by
        calc (1 + P.T * P.T * G.B) * (P.T * (1 + M)⁻¹ * P.T⁻¹)
            = (P.T * (1 + M)) * ((1 + M)⁻¹ * P.T⁻¹) := by
              simp only [M, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
          _ = P.T * ((1 + M) * (1 + M)⁻¹) * P.T⁻¹ := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [h1M_mul, Matrix.mul_one, hT_mul_inv]
      have hleft := Matrix.nonsing_inv_mul (1 + P.T * P.T * G.B) ((Matrix.isUnit_iff_isUnit_det _).mp hunit2)
      calc P.T * (1 + M)⁻¹ * P.T⁻¹
          = ((1 + P.T * P.T * G.B)⁻¹ * (1 + P.T * P.T * G.B)) * (P.T * (1 + M)⁻¹ * P.T⁻¹) := by
            rw [hleft, Matrix.one_mul]
        _ = (1 + P.T * P.T * G.B)⁻¹ * ((1 + P.T * P.T * G.B) * (P.T * (1 + M)⁻¹ * P.T⁻¹)) := by
            rw [Matrix.mul_assoc]
        _ = (1 + P.T * P.T * G.B)⁻¹ := by rw [hmul, Matrix.mul_one]
    rw [hconj]; exact hinv2 w
  -- Helper: `‖G.Z w‖₂² ≤ 4 K_B ‖w‖₂²`.
  have hZ_bound : ∀ w : Fin n → ℝ, dotProduct (G.Z.mulVec w) (G.Z.mulVec w) ≤ 4 * K_B * dotProduct w w := by
    intro w
    have h1 : dotProduct (G.Z.mulVec w) (G.Z.mulVec w) = 4 * dotProduct w (G.B.mulVec w) := by
      have hZ : dotProduct (G.Z.mulVec w) (G.Z.mulVec w) = dotProduct w ((G.Zᵀ * G.Z).mulVec w) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      have hBT : dotProduct w (G.Bᵀ.mulVec w) = dotProduct w (G.B.mulVec w) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, dotProduct_comm]
      rw [hZ, ← G.hnull, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
        smul_eq_mul, hBT]
      ring
    rw [h1]
    have hcs : dotProduct w (G.B.mulVec w) ≤
        Real.sqrt (dotProduct w w) * Real.sqrt (dotProduct (G.B.mulVec w) (G.B.mulVec w)) := by
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) w (G.B.mulVec w)
      have hnn1 : 0 ≤ dotProduct w w := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      have hnn2 : 0 ≤ dotProduct (G.B.mulVec w) (G.B.mulVec w) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      have hsq : dotProduct w (G.B.mulVec w) ^ 2 ≤
          (Real.sqrt (dotProduct w w) * Real.sqrt (dotProduct (G.B.mulVec w) (G.B.mulVec w))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
        simpa [dotProduct, sq] using h2
      have hprod_nn : 0 ≤ Real.sqrt (dotProduct w w) * Real.sqrt (dotProduct (G.B.mulVec w) (G.B.mulVec w)) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith
    have hBw : Real.sqrt (dotProduct (G.B.mulVec w) (G.B.mulVec w)) ≤ K_B * Real.sqrt (dotProduct w w) := by
      rw [← Real.sqrt_sq hKB, ← Real.sqrt_mul (sq_nonneg K_B)]
      exact Real.sqrt_le_sqrt (hB w)
    have hnn : 0 ≤ dotProduct w w := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have h3 : Real.sqrt (dotProduct w w) * Real.sqrt (dotProduct (G.B.mulVec w) (G.B.mulVec w)) ≤
        K_B * dotProduct w w := by
      calc Real.sqrt (dotProduct w w) * Real.sqrt (dotProduct (G.B.mulVec w) (G.B.mulVec w))
          ≤ Real.sqrt (dotProduct w w) * (K_B * Real.sqrt (dotProduct w w)) :=
            mul_le_mul_of_nonneg_left hBw (Real.sqrt_nonneg _)
        _ = K_B * (Real.sqrt (dotProduct w w) ^ 2) := by ring
        _ = K_B * dotProduct w w := by rw [Real.sq_sqrt hnn]
    linarith
  -- Identities for `(A - J) T⁻¹` and `T⁻¹ (1 - Jᵀ A) T⁻¹`.
  have h1Dxy : 1 - Dxy = (2 : ℝ) • (M * (1 + M)⁻¹) := by
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = (1 + M) * (1 + M)⁻¹ := h1M_mul.symm
    calc 1 - Dxy = (1 + M) * (1 + M)⁻¹ - (1 - M) * (1 + M)⁻¹ := by rw [← h1]
      _ = ((1 + M) - (1 - M)) * (1 + M)⁻¹ := by rw [← Matrix.sub_mul]
      _ = (2 : ℝ) • (M * (1 + M)⁻¹) := by
          have : (1 + M) - (1 - M) = (2 : ℝ) • M := by ext a b; simp; ring
          rw [this, Matrix.smul_mul]
  have hJTA : P.Jᵀ * A = Dxy := by
    simp only [A, Matrix.mul_add, ← Matrix.mul_assoc, P.hJ, hJJp, Matrix.one_mul, Matrix.zero_mul, add_zero]
  let Q_inv : Matrix (Fin n) (Fin n) ℝ := P.T * (1 + M)⁻¹ * P.T⁻¹
  have hterm2_eq : P.T⁻¹ * (1 - P.Jᵀ * A) * P.T⁻¹ = (2 : ℝ) • (G.B * Q_inv) := by
    rw [hJTA, h1Dxy]
    simp only [Q_inv, M, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P.T⁻¹ P.T, hT_inv_mul, Matrix.one_mul]
  have hterm1_eq : (A - P.J) * P.T⁻¹ = -(2 : ℝ) • (P.J * P.T * G.B * Q_inv) + J_perp * G.Z * Q_inv := by
    have hAJ : A - P.J = -(P.J * (1 - Dxy)) + J_perp * Dxw := by
      simp only [A, Matrix.mul_sub, Matrix.mul_one]; abel
    rw [hAJ, h1Dxy, Matrix.add_mul, Matrix.neg_mul]
    simp only [Dxw, Q_inv, M, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, neg_smul]
  -- Bound the two terms of Eq. (6a).
  have hQ_v : dotProduct (Q_inv.mulVec v) (Q_inv.mulVec v) ≤ 4 * dotProduct v v := h1T2B_bound v
  have hBQ_v : dotProduct ((G.B * Q_inv).mulVec v) ((G.B * Q_inv).mulVec v) ≤ (2 * K_B) ^ 2 * dotProduct v v := by
    have h1 : dotProduct ((G.B * Q_inv).mulVec v) ((G.B * Q_inv).mulVec v) ≤
        K_B ^ 2 * dotProduct (Q_inv.mulVec v) (Q_inv.mulVec v) := by
      simpa [Matrix.mulVec_mulVec] using hB (Q_inv.mulVec v)
    calc dotProduct ((G.B * Q_inv).mulVec v) ((G.B * Q_inv).mulVec v)
        ≤ K_B ^ 2 * (4 * dotProduct v v) := h1.trans (mul_le_mul_of_nonneg_left hQ_v (sq_nonneg K_B))
      _ = (2 * K_B) ^ 2 * dotProduct v v := by ring
  have hterm2_le : Real.sqrt (dotProduct ((P.T⁻¹ * (1 - P.Jᵀ * A) * P.T⁻¹).mulVec v)
      ((P.T⁻¹ * (1 - P.Jᵀ * A) * P.T⁻¹).mulVec v)) ≤ 4 * K_B * Real.sqrt (dotProduct v v) := by
    rw [hterm2_eq, Matrix.smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have h1 : 2 * (2 * dotProduct ((G.B * Q_inv).mulVec v) ((G.B * Q_inv).mulVec v)) ≤
        (4 * K_B) ^ 2 * dotProduct v v := by nlinarith
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * K_B), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt h1
  have hterm1_le : Real.sqrt (dotProduct (((A - P.J) * P.T⁻¹).mulVec v) (((A - P.J) * P.T⁻¹).mulVec v)) ≤
      (4 * τ₀ * K_B + 4 * Real.sqrt K_B) * Real.sqrt (dotProduct v v) := by
    -- Orthogonal decomposition `P.Jᵀ * J_perp = 0`!
    rw [hterm1_eq, Matrix.add_mulVec]
    let u₁ : Fin N → ℝ := (-(2 : ℝ) • (P.J * P.T * G.B * Q_inv)).mulVec v
    let u₂ : Fin N → ℝ := (J_perp * G.Z * Q_inv).mulVec v
    have horth : dotProduct u₁ u₂ = 0 := by
      have hu1 : u₁ = P.J.mulVec (-(2 : ℝ) • ((P.T * G.B * Q_inv).mulVec v)) := by
        simp only [u₁, Matrix.smul_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul]
      have hu2 : u₂ = J_perp.mulVec ((G.Z * Q_inv).mulVec v) := by
        simp only [u₂, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      rw [hu1, hu2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hJpJ, Matrix.zero_mulVec, zero_dotProduct]
    have hpyth : dotProduct (u₁ + u₂) (u₁ + u₂) = dotProduct u₁ u₁ + dotProduct u₂ u₂ := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, horth, dotProduct_comm u₂ u₁, horth]; ring
    have hu1_le : dotProduct u₁ u₁ ≤ (4 * τ₀ * K_B) ^ 2 * dotProduct v v := by
      have hJ_iso : ∀ w : Fin n → ℝ, dotProduct (P.J.mulVec w) (P.J.mulVec w) = dotProduct w w := fun w ↦ by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, P.hJ, Matrix.one_mulVec]
      have h1 : dotProduct u₁ u₁ = 4 * dotProduct (P.T.mulVec ((G.B * Q_inv).mulVec v))
          (P.T.mulVec ((G.B * Q_inv).mulVec v)) := by
        have hu1' : u₁ = (-2 : ℝ) • P.J.mulVec (P.T.mulVec ((G.B * Q_inv).mulVec v)) := by
          simp only [u₁, Matrix.smul_mulVec, Matrix.mul_assoc, Matrix.mulVec_mulVec]
        rw [hu1', smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hJ_iso]; ring
      rw [h1]
      have h2 := hT ((G.B * Q_inv).mulVec v)
      nlinarith [sq_nonneg τ₀]
    have hu2_le : dotProduct u₂ u₂ ≤ (4 * Real.sqrt K_B) ^ 2 * dotProduct v v := by
      have hJp_iso : ∀ w : Fin (N - n) → ℝ, dotProduct (J_perp.mulVec w) (J_perp.mulVec w) = dotProduct w w := fun w ↦ by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hJp, Matrix.one_mulVec]
      have h1 : dotProduct u₂ u₂ = dotProduct (G.Z.mulVec (Q_inv.mulVec v)) (G.Z.mulVec (Q_inv.mulVec v)) := by
        have hu2' : u₂ = J_perp.mulVec (G.Z.mulVec (Q_inv.mulVec v)) := by
          simp only [u₂, Matrix.mul_assoc, Matrix.mulVec_mulVec]
        rw [hu2', hJp_iso]
      rw [h1]
      have h2 := hZ_bound (Q_inv.mulVec v)
      have hsq : (4 * Real.sqrt K_B) ^ 2 = 16 * K_B := by rw [mul_pow, Real.sq_sqrt hKB]; ring
      rw [hsq]
      nlinarith
    have htot : dotProduct (u₁ + u₂) (u₁ + u₂) ≤
        ((4 * τ₀ * K_B + 4 * Real.sqrt K_B) * Real.sqrt (dotProduct v v)) ^ 2 := by
      have hnn : 0 ≤ dotProduct v v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      rw [hpyth, mul_pow, Real.sq_sqrt hnn]
      have hcross : 0 ≤ 2 * (4 * τ₀ * K_B) * (4 * Real.sqrt K_B) := by positivity
      nlinarith
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (4 * τ₀ * K_B + 4 * Real.sqrt K_B) * Real.sqrt (dotProduct v v))]
    exact Real.sqrt_le_sqrt htot
  linarith

/-- Operator-norm preservation under matrix transpose: if `‖R v‖₂ ≤ K ‖v‖₂`, then `‖Rᵀ w‖₂ ≤ K ‖w‖₂`. -/
private lemma transpose_opNorm_le {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hR : ∀ v : Fin n → ℝ, dotProduct (R.mulVec v) (R.mulVec v) ≤ K ^ 2 * dotProduct v v) :
    ∀ w : Fin m → ℝ, dotProduct (Rᵀ.mulVec w) (Rᵀ.mulVec w) ≤ K ^ 2 * dotProduct w w := by
  intro w
  let u : Fin n → ℝ := Rᵀ.mulVec w
  have hu_sq : dotProduct u u = dotProduct w (R.mulVec u) := by
    dsimp only [u]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm, Matrix.transpose_transpose]
  have hcs : dotProduct w (R.mulVec u) ^ 2 ≤ dotProduct w w * dotProduct (R.mulVec u) (R.mulVec u) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) w (R.mulVec u)
  have hRu := hR u
  have hww : 0 ≤ dotProduct w w := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have huu : 0 ≤ dotProduct u u := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hsq : dotProduct u u ^ 2 ≤ K ^ 2 * dotProduct w w * dotProduct u u := by
    conv_lhs => rw [hu_sq]
    calc dotProduct w (R.mulVec u) ^ 2
        ≤ dotProduct w w * dotProduct (R.mulVec u) (R.mulVec u) := hcs
      _ ≤ dotProduct w w * (K ^ 2 * dotProduct u u) := mul_le_mul_of_nonneg_left hRu hww
      _ = K ^ 2 * dotProduct w w * dotProduct u u := by ring
  by_cases h0 : dotProduct u u = 0
  · rw [h0]; exact mul_nonneg (sq_nonneg K) hww
  · have hpos : 0 < dotProduct u u := lt_of_le_of_ne huu (Ne.symm h0)
    nlinarith

set_option maxHeartbeats 800000 in
/-- **Step 8.4a (Eq. (10) → Eq. (6b))**: For `A = P.J * Dxy + J_perp * Dxw` from a bounded
`NullGraph n N` `G` and any `ConstraintData P j` `C` whose Eq. (11) determinant exceeds `δ' > 0`,
when `τ₀, γ₀` are small enough relative to `(j, K_B, δ')`, the matrix `D = 1 - C.Vᵀ * A * C.L`
is invertible and `‖C.H * D⁻¹ * C.H‖₂ ≤ 2 * Cinv(j, K_B, δ')`. -/
private theorem nullGraph_to_isometry_eq6b {n N j : ℕ}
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
private lemma ortho_compl_sum_proj {n N : ℕ} (hcodim : n < N)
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
private def chartQToX {n N : ℕ} (c : EuclideanSpace ℝ (Fin n)) (P : PolarData n N) (ρ : ℝ)
    (p : QSpace n N) : EuclideanSpace ℝ (Fin n) :=
  c + ρ • WithLp.toLp 2 (P.T⁻¹.mulVec (p.1 + (P.T * P.T).mulVec p.2.1))

/-- **Step 8.4b (B1)**: Chart coordinate map from `QSpace n N` to physical target `𝔼 N`. -/
private def chartQToY {n N : ℕ} (y₀ : EuclideanSpace ℝ (Fin N)) (P : PolarData n N)
    (J_perp : Matrix (Fin N) (Fin (N - n)) ℝ) (ρ : ℝ) (p : QSpace n N) :
    EuclideanSpace ℝ (Fin N) :=
  y₀ + ρ • WithLp.toLp 2 ((P.J * P.T⁻¹).mulVec (p.1 - (P.T * P.T).mulVec p.2.1) + J_perp.mulVec p.2.2)

/-- Inverse chart coordinate map from `(𝔼 n × 𝔼 N)` to `QSpace n N`. -/
private def chartPhysToQ {n N : ℕ} (c : EuclideanSpace ℝ (Fin n)) (y₀ : EuclideanSpace ℝ (Fin N))
    (P : PolarData n N) (J_perp : Matrix (Fin N) (Fin (N - n)) ℝ) (ρ : ℝ)
    (xy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N)) : QSpace n N :=
  let dx := (xy.1 - c).ofLp
  let dy := (xy.2 - y₀).ofLp
  ((1 / (2 * ρ)) • P.T.mulVec (dx + P.Jᵀ.mulVec dy),
   (1 / (2 * ρ)) • P.T⁻¹.mulVec (dx - P.Jᵀ.mulVec dy),
   (1 / ρ) • J_perpᵀ.mulVec dy)

/-- Exact `QForm` distance identity for `chartQToX` and `chartQToY`:
`‖x₁ - x₂‖² - ‖y₁ - y₂‖² = ρ² * QForm (p₁ - p₂)`. -/
private lemma chartQToPhys_dist_sq {n N : ℕ}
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
    simp only [chartQToX, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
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
    simp only [chartQToY, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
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
      simp [dotProduct, Real.norm_eq_abs, sq_abs, sq]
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
      simp [dotProduct, Real.norm_eq_abs, sq_abs, sq]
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
private lemma chartQToPhys_left_inv {n N : ℕ}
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
private lemma chartQToPhys_right_inv {n N : ℕ} (hcodim : n < N)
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
private noncomputable def nullGraphAff {n N : ℕ}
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
private lemma nullGraphAff_isometry_and_graph {n N : ℕ}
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
private lemma pad_constraint_to_n {n j : ℕ} (hjn : j ≤ n)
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
private lemma eq6a_transfer_osc {n N : ℕ} (P_c P_x : PolarData n N)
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
private lemma eq6b_transfer_osc {n N j : ℕ} {P_y P_x : PolarData n N}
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
private def graphLiftConjNullGraph {n N : ℕ} (G₁ G₂ G_m : NullGraph n N) : NullGraph n N where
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

private lemma graphLiftConjNullGraph_toAffineSubspace {n N : ℕ} (G₁ G₂ G_m : NullGraph n N) :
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
        Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_sub,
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
private abbrev QLinRaw (n N : ℕ) :=
  (Fin n → QSpace n N) × (Fin n → QSpace n N) × (Fin (N - n) → QSpace n N) × QSpace n N

private def evalQLinLinear {n N : ℕ} (r : QLinRaw n N) : QSpace n N →ₗ[ℝ] QSpace n N where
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

private def evalQLinRaw {n N : ℕ} (r : QLinRaw n N) (p : QSpace n N) : QSpace n N :=
  r.2.2.2 + evalQLinLinear r p

private def toQLinRaw {n N : ℕ} (g : AffineQGroup n N) : QLinRaw n N :=
  (fun i ↦ g.toEquiv.linear (Pi.single i 1, 0, 0),
   fun i ↦ g.toEquiv.linear (0, Pi.single i 1, 0),
   fun k ↦ g.toEquiv.linear (0, 0, Pi.single k 1),
   g 0)

private lemma evalQLinRaw_toQLinRaw {n N : ℕ} (g : AffineQGroup n N) (p : QSpace n N) :
    evalQLinRaw (toQLinRaw g) p = g p := by
  have hp_decomp : p = (∑ i : Fin n, p.1 i • ((Pi.single i (1 : ℝ), (0 : Fin n → ℝ), (0 : Fin (N - n) → ℝ)) : QSpace n N)) +
      (∑ i : Fin n, p.2.1 i • (((0 : Fin n → ℝ), Pi.single i (1 : ℝ), (0 : Fin (N - n) → ℝ)) : QSpace n N)) +
      (∑ k : Fin (N - n), p.2.2 k • (((0 : Fin n → ℝ), (0 : Fin n → ℝ), Pi.single k (1 : ℝ)) : QSpace n N)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      (ext j; simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
        Prod.smul_snd, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        mul_zero, Finset.sum_const_zero, add_zero, zero_add, Pi.single_apply, mul_ite, mul_one,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte])
  have hg_lin : g p = g 0 + g.toEquiv.linear p := by
    have h1 := g.toEquiv.map_vadd (0 : QSpace n N) p
    simp only [vadd_eq_add, add_zero] at h1
    rw [h1, add_comm]
  rw [hg_lin]
  conv_rhs => rw [hp_decomp]
  simp only [evalQLinRaw, evalQLinLinear, toQLinRaw, LinearMap.coe_mk, AddHom.coe_mk,
    map_add, map_sum, map_smul]

/-- Non-degeneracy of `QForm`: any linear endomorphism of `QSpace n N` preserving `QForm` is injective. -/
private lemma qForm_linear_injective {n N : ℕ} (L : QSpace n N →ₗ[ℝ] QSpace n N)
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

private noncomputable def ofQLinRaw {n N : ℕ} (r : QLinRaw n N)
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

private lemma continuous_evalQLinRaw {n N : ℕ} (p : QSpace n N) :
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

private lemma toQLinRaw_entry_bound {n N : ℕ} (g : AffineQGroup n N) (M : ℝ) (hM : 0 ≤ M)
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
    by_cases hji : j = i <;> simp [Pi.single_apply, hji]
  refine ⟨fun i ↦ hlin_le _ (by simpa using hsingle_le i),
    fun i ↦ hlin_le _ (by simpa using hsingle_le i),
    fun k ↦ hlin_le _ (by simpa using hsingle_le k), ?_⟩
  change qCompNorm (g 0) ≤ 3 * M + 1
  linarith

private abbrev NullRaw (n N : ℕ) :=
  Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × Matrix (Fin (N - n)) (Fin n) ℝ × (Fin (N - n) → ℝ)

private abbrev MarkParam (n N k₀ m : ℕ) :=
  (Fin k₀ → NullRaw n N) × (Fin k₀ → QLinRaw n N) ×
  (Fin k₀ → Fin m → Matrix (Fin n) (Fin n) ℝ) × (Fin k₀ → Fin m → Matrix (Fin n) (Fin n) ℝ)

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 2400000 in
/-- **Step 8.4b (B4)**: Compact-parameter uniform mark selection.
Over the compact set of bounded `k₀`-tuples `(P_in, A_in, X, C)` with `|det| ≥ δ_in`,
there exist UNIFORM `δ_out > 0` and `K_out > 0` (independent of the specific tuple!) such that
every tuple admits a perturbation `T₀` (`T₀.Within η`) keeping all `applyCorrections` outputs
entrywise bounded by `K_out` (and operator-norm bounded by `K_out`) with `|det| > δ_out`. -/
private theorem uniform_mark_selection_compact {n N s k₀ m : ℕ} (hcodim : n < N)
    (a : Fin s → QSpace n N)
    (K_in M_trans δ_in η : ℝ) (hKin : 0 ≤ K_in) (hM : 0 ≤ M_trans) (hδ_in : 0 < δ_in) (hη : 0 < η) :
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
  haveI : Fintype {sub : List (Fin s) // sub.Nodup} := Fintype.ofFinite _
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
      rw [Set.setOf_forall]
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
      simp_rw [Set.setOf_forall]
      refine isClosed_iInter fun i ↦ isClosed_iInter fun p ↦ isClosed_iInter fun q ↦ ?_
      have hAi : Continuous (fun ω : MarkParam n N k₀ m ↦ ω.2.1 i) := (continuous_apply i).comp (continuous_fst.comp continuous_snd)
      exact isClosed_eq (hQForm_cont.comp (((continuous_evalQLinRaw p).comp hAi).sub ((continuous_evalQLinRaw q).comp hAi)))
        continuous_const
    have h3 : IsClosed {ω : MarkParam n N k₀ m | ∀ i α, δ_in ≤ |(1 - ω.2.2.2 i α + (2 : ℝ) • ((ω.2.2.1 i α)ᵀ * (ω.1 i).1 * ω.2.2.1 i α) * ω.2.2.2 i α).det|} := by
      simp_rw [Set.setOf_forall]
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
          simp only [L_δ, LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply, sub_zero]
          abel
        have hp_dec : p = (∑ j : Fin n, p.1 j • ((Pi.single j (1 : ℝ), (0 : Fin n → ℝ), (0 : Fin (N - n) → ℝ)) : QSpace n N)) +
            (∑ j : Fin n, p.2.1 j • (((0 : Fin n → ℝ), Pi.single j (1 : ℝ), (0 : Fin (N - n) → ℝ)) : QSpace n N)) +
            (∑ k : Fin (N - n), p.2.2 k • (((0 : Fin n → ℝ), (0 : Fin n → ℝ), Pi.single k (1 : ℝ)) : QSpace n N)) := by
          refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
            (ext r; simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
              Prod.smul_snd, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
              mul_zero, Finset.sum_const_zero, add_zero, zero_add, Pi.single_apply, mul_ite, mul_one,
              Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte])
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
private lemma lipschitzOn_of_finite_closed_cover {E F : Type*}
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
      ext t; simp [S, sub_nonpos]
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
private lemma waveTriangular_null_identity (σ : ℕ → ℝ) (hσ : ∀ k, σ k ^ 2 = 1) :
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
private noncomputable def waveNullGraph {n N : ℕ} (hcodim : n < N)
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
private lemma eq11_uniform_wave_slopes (n N m : ℕ) (hcodim : n < N) :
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
private lemma coreCoeff_abs_le (σ : ℕ → ℝ) (hσ : ∀ k, |σ k| ≤ 1) :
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
private lemma initial_chart_map_of_slopes {n N : ℕ} (hcodim : n < N)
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
      simp only [Pi.sub_apply, vMap, Matrix.mulVec, dotProduct, G0, waveNullGraph, Matrix.of_apply]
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
      simp only [Pi.sub_apply, wMap, Matrix.mulVec, dotProduct, G0, waveNullGraph, Matrix.of_apply]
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
          simp only [Set.mem_setOf_eq, uExt, i.isLt, ↓reduceDIte]
          have hnorm : ‖u‖ ≤ R := by simpa [B_R, Metric.mem_closedBall, dist_zero_right] using hu
          exact (PiLp.norm_apply_le u i).trans hnorm
        exact (Set.Finite.pi' hS_fin).subset hsub
      letI : Fintype (labOf '' B_R) := hfin.fintype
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
      simp only [Set.mem_setOf_eq, uExt, i.isLt, ↓reduceDIte]
      have hnorm : ‖u‖ ≤ R_box := by simpa [B_Rbox, Metric.mem_closedBall, dist_zero_right] using hu
      exact (PiLp.norm_apply_le u i).trans hnorm
    exact (Set.Finite.pi' hS_fin).subset hsub
  letI : Fintype (labOf '' B_Rbox) := hfin_box.fintype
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
    rw [continuousOn_iff_continuous_restrict]
    refine continuous_iff_isClosed.mpr fun s hs ↦ ?_
    have hpre : (B_i.restrict U₀) ⁻¹' s = ⋃ j : Fin k_cov,
        ((Subtype.val : B_i → EuclideanSpace ℝ (Fin n)) ⁻¹' Q j) ∩
        ((fun x : B_i ↦ nullGraphAff x₀ y₀ P₀ J_perp ρ (G j) x.val) ⁻¹' s) := by
      ext ⟨x, hx⟩
      simp only [Set.mem_preimage, Set.restrict_apply, Set.mem_iUnion, Set.mem_inter_iff]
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
    refine ((hQ_closed_conv j).1.preimage continuous_subtype_val).inter ?_
    exact hs.preimage ((hG_iso j).continuous.comp continuous_subtype_val)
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
private lemma mem_correctNullPlane_of_mem_H {n N : ℕ} (G : NullGraph n N) (a q_b : QSpace n N)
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
private noncomputable def canonicalLocalCorrAux {n N : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin n))) (p_x : EuclideanSpace ℝ (Fin n))
    (q_y : EuclideanSpace ℝ (Fin N)) (U_trunc : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N) :=
  if h : IsCompact D ∧ Convex ℝ D ∧ LipschitzOnWith 1 U_trunc D ∧ p_x ∈ D ∧
      (∃ x ∈ D, x ≠ p_x) ∧ (∀ x ∈ D, x ∉ interior D → ‖U_trunc x - q_y‖ ≤ ‖x - p_x‖) then
    (one_point_correction_convex D h.1 h.2.1 U_trunc h.2.2.1 p_x q_y
      h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).choose
  else
    U_trunc

private noncomputable def canonicalLocalCorr {n N : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin n))) (p_x : EuclideanSpace ℝ (Fin n))
    (q_y : EuclideanSpace ℝ (Fin N)) (U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N) :=
  canonicalLocalCorrAux D p_x q_y (fun x ↦ if x ∈ D then U x else 0)

private lemma canonicalLocalCorr_eq_of_eqOn {n N : ℕ}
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
private lemma one_point_correction_chart_step {n N k : ℕ} (hn_pos : 0 < n) (hcodim : n < N)
    (b h R₀ : ℝ) (hb : 0 < b) (hh : 0 < h) (hR₀_bound : 80 * (n : ℝ) + 62 ≤ R₀)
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
    dsimp only [V, canonicalLocalCorr, canonicalLocalCorrAux]; rw [if_pos hx, dif_pos hcond]
  have hVp : V p_x = q_y := (hV_on_D p_x hp_D).trans hV_loc_spec.2.1
  have hV_keep : ∀ x ∈ B_i, ‖U x - q_y‖ ≤ ‖x - p_x‖ → V x = U x := fun x hx hgood ↦ by
    by_cases hxD : x ∈ D_loc
    · rw [hV_on_D x hxD]
      have h1 := hV_loc_spec.2.2.1 x hxD (by simpa [U_trunc, hxD] using hgood)
      simpa [U_trunc, hxD] using h1
    · dsimp only [V]; rw [if_neg hxD]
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
      dsimp only [V]; rw [if_neg hxD]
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
          ext x; simp [sub_nonpos]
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
  refine ⟨hV_lip, hVp, fun x _ hxD ↦ by dsimp only [V]; rw [if_neg hxD], hV_keep,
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

private lemma l2_norm_add_le {d : ℕ} (a b : Fin d → ℝ) :
    ‖WithLp.toLp 2 (a + b)‖ ≤ ‖WithLp.toLp 2 a‖ + ‖WithLp.toLp 2 b‖ :=
  norm_add_le (WithLp.toLp 2 a) (WithLp.toLp 2 b)

private lemma l2_norm_sub_le {d : ℕ} (a b : Fin d → ℝ) :
    ‖WithLp.toLp 2 (a - b)‖ ≤ ‖WithLp.toLp 2 a‖ + ‖WithLp.toLp 2 b‖ :=
  norm_sub_le (WithLp.toLp 2 a) (WithLp.toLp 2 b)

private lemma l2_norm_smul {d : ℕ} (c : ℝ) (a : Fin d → ℝ) :
    ‖WithLp.toLp 2 (c • a)‖ = |c| * ‖WithLp.toLp 2 a‖ := by
  change ‖c • WithLp.toLp 2 a‖ = _; rw [norm_smul, Real.norm_eq_abs]

/-- Operator norm of transpose equals operator norm: if `‖A v‖₂ ≤ C ‖v‖₂`, then `‖Aᵀ w‖₂ ≤ C ‖w‖₂`. -/
private lemma matrix_transpose_norm_le {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (C : ℝ) (hC : 0 ≤ C)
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
private lemma isometric_matrix_norm_le {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (hM : Mᵀ * M = 1) :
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
private noncomputable def chartTransPhys {n N : ℕ} (hcodim : n < N)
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
        Matrix.mulVec_add, Pi.add_apply, PiLp.add_apply]; ring
    have hy : (chartQToY 0 P_j Jp_j 1 (p + q) - 0).ofLp =
        (chartQToY 0 P_j Jp_j 1 p - 0).ofLp + (chartQToY 0 P_j Jp_j 1 q - 0).ofLp := by
      ext r; simp only [chartQToY, sub_zero, zero_add, one_smul, Prod.fst_add, Prod.snd_add,
        Matrix.mulVec_add, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply, PiLp.add_apply]; ring
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      (ext r; simp only [L_fwd, chartPhysToQ, hx, hy, Matrix.mulVec_add, Matrix.mulVec_sub,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add, smul_eq_mul]; ring)
  have hL_smul : ∀ (c : ℝ) (p : QSpace n N), L_fwd (c • p) = c • L_fwd p := fun c p ↦ by
    have hx : (chartQToX 0 P_j 1 (c • p) - 0).ofLp = c • (chartQToX 0 P_j 1 p - 0).ofLp := by
      ext r; simp only [chartQToX, sub_zero, zero_add, one_smul, Prod.smul_fst, Prod.smul_snd,
        Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, PiLp.smul_apply,
        smul_eq_mul]; ring
    have hy : (chartQToY 0 P_j Jp_j 1 (c • p) - 0).ofLp = c • (chartQToY 0 P_j Jp_j 1 p - 0).ofLp := by
      ext r; simp only [chartQToY, sub_zero, zero_add, one_smul, Prod.smul_fst, Prod.smul_snd,
        Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]; ring
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      (ext r; simp only [L_fwd, chartPhysToQ, hx, hy, Matrix.mulVec_add, Matrix.mulVec_sub,
        Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]; ring)
  have hfwd_eq : ∀ p : QSpace n N, fwd p = L_fwd p + fwd 0 := fun p ↦ by
    have hx : (chartQToX c_j P_j ρ p - c_i).ofLp =
        ρ • (chartQToX 0 P_j 1 p - 0).ofLp + (chartQToX c_j P_j ρ 0 - c_i).ofLp := by
      ext r; simp only [chartQToX, Prod.fst_zero, Prod.snd_zero, sub_zero, zero_add, one_smul,
        Matrix.mulVec_zero, add_zero, smul_zero, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring
    have hy : (chartQToY y_j P_j Jp_j ρ p - y_i).ofLp =
        ρ • (chartQToY 0 P_j Jp_j 1 p - 0).ofLp + (chartQToY y_j P_j Jp_j ρ 0 - y_i).ofLp := by
      ext r; simp only [chartQToY, Prod.fst_zero, Prod.snd_zero, sub_zero, zero_add, one_smul,
        Matrix.mulVec_zero, add_zero, smul_zero, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      (ext r; simp only [fwd, L_fwd, chartPhysToQ, hx, hy, Matrix.mulVec_add, Matrix.mulVec_sub,
        Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add,
        smul_eq_mul]; field_simp [hρ]; try ring)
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

private lemma chartTransPhys_apply {n N : ℕ} (hcodim : n < N)
    (c_i c_j : EuclideanSpace ℝ (Fin n)) (y_i y_j : EuclideanSpace ℝ (Fin N))
    (P_i P_j : PolarData n N) (Jp_i Jp_j : Matrix (Fin N) (Fin (N - n)) ℝ)
    (hJpi : Jp_iᵀ * Jp_i = 1) (hJJpi : P_i.Jᵀ * Jp_i = 0) (hJpJi : Jp_iᵀ * P_i.J = 0)
    (hJpj : Jp_jᵀ * Jp_j = 1) (hJJpj : P_j.Jᵀ * Jp_j = 0) (hJpJj : Jp_jᵀ * P_j.J = 0)
    (ρ : ℝ) (hρ : ρ ≠ 0) (p : QSpace n N) :
    chartTransPhys hcodim c_i c_j y_i y_j P_i P_j Jp_i Jp_j hJpi hJJpi hJpJi hJpj hJJpj hJpJj ρ hρ p =
      chartPhysToQ c_i y_i P_i Jp_i ρ (chartQToX c_j P_j ρ p, chartQToY y_j P_j Jp_j ρ p) := rfl

private lemma chartTransPhys_toXY {n N : ℕ} (hcodim : n < N)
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
private lemma chartTransPhys_bounds {n N : ℕ} (hcodim : n < N)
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
      field_simp [hρ.ne']; try ring
    · ext r
      have h1 : P_i.T⁻¹.mulVec ((c_j - c_i).ofLp - (P_i.S.mulVec (c_j - c_i).ofLp + P_i.Jᵀ.mulVec rem.ofLp)) =
          (1 / 2 : ℝ) • w0 - P_i.T⁻¹.mulVec (P_i.Jᵀ.mulVec rem.ofLp) := by
        rw [sub_add_eq_sub_sub, Matrix.mulVec_sub, hTinv_1mS]
      simp only [g, chartTransPhys_apply, chartPhysToQ, hx0, hy0, hJdy0, h1,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hρ.ne']; try ring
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
private lemma AffineQGroup.within_linear {n N : ℕ} (g : AffineQGroup n N) {η : ℝ} (hη : 0 ≤ η)
    (hg : g.Within η) (q : QSpace n N) :
    qCompNorm (g.toEquiv.linear q - q) ≤ η * qCompNorm q := by
  have hg' := (AffineQGroup.within_iff_qCompNorm g η).mp hg
  by_contra hlt
  push_neg at hlt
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
private lemma finset_packing_bound {α : Type*} [DecidableEq α] {n : ℕ}
    (S : Finset α) (f : α → EuclideanSpace ℝ (Fin n)) (R r : ℝ) (hR : 0 ≤ R) (hr : 0 < r)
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
private lemma sawtooth_mark_bijective_cover {n N a' : ℕ} (hcodim : n < N)
    (R₀ h : ℝ) (hh : 0 < h) (hh_le : h ≤ 1)
    (marks : SawtoothMarkData n N a' R₀ h)
    (P₀ : PolarData n N) (J_perp : Matrix (Fin N) (Fin (N - n)) ℝ)
    (hJp : J_perpᵀ * J_perp = 1) (hJJp : P₀.Jᵀ * J_perp = 0)
    (c₀ : EuclideanSpace ℝ (Fin n)) (y₀ : EuclideanSpace ℝ (Fin N))
    (ρ : ℝ) (hρ : 0 < ρ)
    (τ₀ η : ℝ) (hτ₀_nn : 0 ≤ τ₀) (hτ₀_half : τ₀ ≤ 1 / 2) (hη_nn : 0 ≤ η)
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
        Matrix.mulVec_add, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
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
      fun l hl ↦ by dsimp only; rw [if_neg]; exact fun h ↦ hl (h ▸ hl₀), by simp, by simp⟩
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

private lemma applyCorrections_append_singleton {n N s : ℕ} (pts : Fin s → QSpace n N)
    (sub : List (Fin s)) (l : Fin s) (P₀ : AffineSubspace ℝ (QSpace n N)) :
    applyCorrections pts (sub ++ [l]) P₀ = correctNullPlane (pts l) (applyCorrections pts sub P₀) := by
  induction sub generalizing P₀ with
  | nil => rfl
  | cons a rest ih => simp only [List.cons_append, applyCorrections, ih]

section
open scoped Classical

/-- Canonical sequential application of local one-point corrections along a list `L` of marks.
Depends ONLY on `(D_loc, p_x, q_y, L, U)` — completely independent of chart `i`! -/
private noncomputable def applyMarkList {n N s : ℕ}
    (D_loc : Fin s → Set (EuclideanSpace ℝ (Fin n)))
    (p_x : Fin s → EuclideanSpace ℝ (Fin n))
    (q_y : Fin s → EuclideanSpace ℝ (Fin N))
    (L : List (Fin s)) (U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N) :=
  L.foldl (fun U_acc l x ↦ if x ∈ D_loc l then canonicalLocalCorr (D_loc l) (p_x l) (q_y l) U_acc x else U_acc x) U

private lemma applyMarkList_nil {n N s : ℕ}
    (D_loc : Fin s → Set (EuclideanSpace ℝ (Fin n)))
    (p_x : Fin s → EuclideanSpace ℝ (Fin n))
    (q_y : Fin s → EuclideanSpace ℝ (Fin N))
    (U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) :
    applyMarkList D_loc p_x q_y [] U = U := rfl

private lemma applyMarkList_append {n N s : ℕ}
    (D_loc : Fin s → Set (EuclideanSpace ℝ (Fin n)))
    (p_x : Fin s → EuclideanSpace ℝ (Fin n))
    (q_y : Fin s → EuclideanSpace ℝ (Fin N))
    (L₁ L₂ : List (Fin s)) (U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) :
    applyMarkList D_loc p_x q_y (L₁ ++ L₂) U =
      applyMarkList D_loc p_x q_y L₂ (applyMarkList D_loc p_x q_y L₁ U) :=
  List.foldl_append

private lemma applyMarkList_outside {n N s : ℕ}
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
    rw [if_neg (hx l (List.mem_cons_self))]

/-- On any list `L` whose `D_loc l` balls are pairwise disjoint, `applyMarkList` updates each
`D_loc l₀` independently using the initial `U` on `D_loc l₀`. Hence if `U₁ = U₂` on `S` and
every `D_loc l` containing `x` lies inside `S`, then `applyMarkList L U₁ x = applyMarkList L U₂ x`. -/
private lemma applyMarkList_disjoint_eq {n N s : ℕ}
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
        dsimp only [U']; rw [if_pos hx₀]
      · rw [ih hnd.2 hdisj_rest (fun l' hl' ↦ hD_in_S l' (List.mem_cons_of_mem l hl')) U' hl₀_rest]
        have hne : l ≠ l₀ := fun h ↦ hnd.1 (h ▸ hl₀_rest)
        have hdisj_l : Disjoint (D_loc l) (D_loc l₀) :=
          hdisj l List.mem_cons_self l₀ (List.mem_cons_of_mem l hl₀_rest) hne
        have heq_D : Set.EqOn U' U (D_loc l₀) := fun y hy ↦ by
          dsimp only [U']; rw [if_neg (Set.disjoint_right.mp hdisj_l hy)]
        exact congrFun (canonicalLocalCorr_eq_of_eqOn (D_loc l₀) (p_x l₀) (q_y l₀) U' U heq_D) x
  by_cases hex : ∃ l₀ ∈ L, x ∈ D_loc l₀
  · obtain ⟨l₀, hl₀, hx₀⟩ := hex
    rw [hsingle U₁ l₀ hl₀ hx₀, hsingle U₂ l₀ hl₀ hx₀]
    exact congrFun (canonicalLocalCorr_eq_of_eqOn (D_loc l₀) (p_x l₀) (q_y l₀) U₁ U₂
      (heq.mono (hD_in_S l₀ hl₀ hx₀))) x
  · push_neg at hex
    rw [applyMarkList_outside D_loc p_x q_y L U₁ x hex,
      applyMarkList_outside D_loc p_x q_y L U₂ x hex]
    exact heq hxS

set_option maxHeartbeats 1200000 in
/-- **Step 8.4c (C2b)**: Sequential application of `one_point_correction_chart_step` along a
`Nodup` list `L : List (Fin s)` of mutually short marks on a single chart `B_i`.
Produces `U_out = applyMarkList D_loc p_x q_y L U_in` together with its finite closed convex
`NullGraph` cover indexed by `Fin (k_in * 2 ^ L.length)` whose graphs are all drawn from
`G_lookup p sub hsub` (`sub.Sublist L`). -/
private lemma mark_list_correction_step {n N s k_in : ℕ} (hn_pos : 0 < n) (hcodim : n < N)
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
    (hG_in_op : ∀ p v, dotProduct ((G_in p).B.mulVec v) ((G_in p).B.mulVec v) ≤ K_out ^ 2 * dotProduct v v)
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
      exact Set.mem_iUnion.mpr ⟨e.symm p, by change x ∈ Q_in (e (e.symm p)); rw [e.apply_symm_apply]; exact hp⟩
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
            | mk j b => cases b <;> ext <;> simp <;> omega }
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
private lemma transport_constraint_to_center {n N j : ℕ}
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
        by_contra hall; push_neg at hall; exact hTLv_ne (funext hall)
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
      by_contra hall; push_neg at hall; exact hUv_ne (funext hall)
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
private lemma uniform_round_bounds {n N s m : ℕ} (hcodim : n < N)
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
private structure ChartRoundState {n N m a : ℕ} {b h : ℝ}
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

private lemma auxDist_self {n N : ℕ} (P : EuclideanSpace ℝ (Fin n) → PolarData n N)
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

private lemma auxDist_symm {n N : ℕ} (P : EuclideanSpace ℝ (Fin n) → PolarData n N)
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
private lemma step8_4_single_color_round {n N m a a' : ℕ}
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
      dsimp only [iOf, u]; rw [dif_pos u₀.isLt]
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
      push_neg at hlt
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
      push_neg at hex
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
          exact Set.mem_iUnion.mpr ⟨⟨p.val, lt_of_lt_of_le p.isLt hk_le⟩, by dsimp only [Q_pad]; rw [dif_pos p.isLt]; exact hp⟩,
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
          by_contra hle; push_neg at hle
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
    · push_neg at h1
      by_cases h2 : ∃ j, net.color j = c ∧ i₂ ∈ S_nbr j
      · obtain ⟨j, hjc, hi₂j⟩ := h2
        have hi₁_far : 2 * b * net.ρ < auxDist P Ω (net.center i₁) (net.center j) := by
          by_contra hle; push_neg at hle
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
      · push_neg at h2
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

set_option maxHeartbeats 4000000 in
/-- **Step 8.4 (§3, pp. 9–10)**: Inductive `a` center-color rounds of `uniform_mark_selection`
and `a'` mark-color rounds of `Correction.one_point_correction_convex`, tracking overlap
shrinkage `2 ρ - 4 a a' R₀ h ρ > 1.5 ρ` via Eq. (14) and `barycentric_coincidence`.
Proved in full with ZERO `sorry`s! -/
theorem step8_4_colored_correction_rounds (n N m : ℕ) (hcodim : n < N)
    (δ₁ R₀ : ℝ) (hδ₁ : 0 < δ₁) (hR₀ : 0 < R₀) (hR₀_bound : 80 * (n : ℝ) + 62 ≤ R₀)
    (a a' : ℕ) (h : ℝ) (ha : 0 < a) (ha' : 0 < a') (hh : 0 < h)
    (heq14 : 4 * (a : ℝ) * (a' : ℝ) * R₀ * h < 1 / 4)
    (b : ℝ) (hb : 0 < b) (hb_ge1 : 1 ≤ b) (hb_bound : 10 * Real.sqrt (n : ℝ) ≤ b)
    (marks : SawtoothMarkData n N a' R₀ h) :
    ∃ τ₀ : ℝ, ∃ γ₀ : ℝ, ∃ C_mid : ℝ, ∃ δ_osc : ℝ,
      0 < τ₀ ∧ 0 < γ₀ ∧ 0 < C_mid ∧ 0 < δ_osc ∧
      ∀ (K Ω : Set (EuclideanSpace ℝ (Fin n))),
        IsCompact K → IsOpen Ω → K ⊆ Ω →
        ∀ (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)), ContDiffOn ℝ 2 F Ω →
        ∀ (P : EuclideanSpace ℝ (Fin n) → PolarData n N),
          (∀ x ∈ Ω, ∀ v : Fin n → ℝ,
            (fderiv ℝ F x (WithLp.toLp 2 v)).ofLp = ((P x).J * (P x).S).mulVec v) →
          (∀ x ∈ Ω, ∀ v : Fin n → ℝ,
            dotProduct ((P x).T.mulVec v) ((P x).T.mulVec v) ≤ τ₀ ^ 2 * dotProduct v v) →
        ∀ (numC : ℕ) (rankC : Fin numC → ℕ)
          (domC : Fin numC → Set (EuclideanSpace ℝ (Fin n)))
          (constr : (α : Fin numC) → (x : EuclideanSpace ℝ (Fin n)) → ConstraintData (P x) (rankC α)),
          (∀ α, IsClosed (domC α)) →
          (∀ α, ContinuousOn (fun x ↦ (constr α x).L) (domC α) ∧
            ContinuousOn (fun x ↦ (constr α x).V) (domC α)) →
          (∀ α, 1 ≤ rankC α ∧ rankC α ≤ n) →
          (∀ x ∈ Ω, Set.ncard {α : Fin numC | x ∈ domC α} ≤ m) →
          (∀ α x, x ∈ domC α → (constr α x).γ ≤ γ₀) →
        ∀ (ε : ℝ), 0 < ε →
        ∀ (net : ChartNetData n N m a b h K Ω F P numC rankC domC constr ε δ_osc),
          Nonempty (ChartMapsData n N m a b h C_mid K Ω F P numC rankC domC constr ε δ_osc net) := by
  classical
  -- Degenerate case `n = 0`: `𝔼 0` is a subsingleton, so constant maps satisfy everything trivially.
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨1, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
      fun K Ω _ _ _ F _ P _ _ numC rankC domC constr _ _ hrank _ _ ε hε net ↦ ⟨{
        U_chart := fun i _ ↦ F (net.center i)
        pieces_chart := fun _ ↦ {Set.univ}
        aff_chart := fun i _ ↦ AffineMap.const ℝ _ (F (net.center i))
        hcont_chart := fun _ ↦ continuous_const.continuousOn
        hcover_chart := fun _ ↦
          Set.subset_iUnion₂_of_subset Set.univ (Finset.mem_singleton_self _) (Set.subset_univ _)
        hpiece_chart := fun i Q hQ ↦ by
          rw [Finset.mem_singleton.mp hQ]
          refine ⟨isClosed_univ, convex_univ, ?_, fun _ _ ↦ rfl⟩
          intro x y
          have hxy : x = y := Subsingleton.elim x y
          subst hxy; simp
        hcoincide := fun i j _ _ _ _ ↦ by
          have : net.center i = net.center j := Subsingleton.elim _ _
          rw [this]
        happrox_chart := fun i x _ _ ↦ by
          have : x = net.center i := Subsingleton.elim _ _
          rw [this, dist_self]; exact hε
        heq6_chart := fun i Q _ x _ _ ↦ ⟨fun v ↦ by
          have hv : v = 0 := Subsingleton.elim v 0
          subst hv; simp, fun α _ ↦ absurd (hrank α) (by omega)⟩
      }⟩⟩
  -- Main case `0 < n`: compute all `(n, N, m, a, a', R₀, h, b)`-uniform constants BEFORE seeing `(K, Ω, F, P, constr, net)`.
  have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha'_ge1 : (1 : ℝ) ≤ (a' : ℝ) := by exact_mod_cast ha'
  have hR₀h_small : R₀ * h < 1 / 16 := by
    have h1 : 4 * R₀ * h ≤ 4 * (a : ℝ) * (a' : ℝ) * R₀ * h := by
      have : (1 : ℝ) ≤ (a : ℝ) * (a' : ℝ) := by nlinarith
      nlinarith [mul_pos hR₀ hh]
    linarith
  have hh_fold : ((n : ℝ) + 1) * h ≤ 1 / 64 := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [hR₀_bound, hR₀h_small, hh]
  let b' : ℝ := b / 5
  have hb' : 0 < b' := by dsimp only [b']; positivity
  have h20b' : 20 * b' = 4 * b := by dsimp only [b']; ring
  let k_init : ℕ := ((2 * (⌈(40 * b' + 16 * (n : ℝ) * h + 2 + 4 * h) / h⌉₊ + 1) + 1) * 2) ^ n
  have hk_init_pos : 0 < k_init := by dsimp only [k_init]; positivity
  let K_init : ℝ := ((n : ℝ) + 1) * (40 * b' + 16 * (n : ℝ) * h + 8 * h + 10) * (2 : ℝ) ^ (n + 3)
  have hK_init_pos : 0 < K_init := by dsimp only [K_init]; positivity
  let M_trans : ℝ := (50 * b + 5) * (Real.sqrt (N : ℝ) + 1)
  have hM_trans_nn : 0 ≤ M_trans := by dsimp only [M_trans]; positivity
  let r_sep : ℝ := (2 / 5 : ℝ) / (2 * Real.sqrt (n : ℝ) + 1)
  have hr_sep_pos : 0 < r_sep := by dsimp only [r_sep]; positivity
  let N_nbr : ℕ := (2 * (⌈(8 * b) / r_sep⌉₊ + 1) + 1) ^ n + 1
  have hN_nbr_pos : 0 < N_nbr := Nat.succ_pos _
  -- Step 1: Uniform initial wave-slope reserve `δ_init > 0` from `eq11_uniform_wave_slopes`.
  obtain ⟨choices, δ_init, hδ_init, hwave_det⟩ := eq11_uniform_wave_slopes n N m hcodim
  -- Step 2: Uniform perturbation radius `η > 0` satisfying `hη_tube` and `hη_fold`.
  let η : ℝ := min (min (1 / 4 : ℝ)
      (h / (2 * (Real.sqrt (N : ℝ) + 1) * (20 * ((n : ℝ) + 1) + 20))))
      (1 / (64 * (Real.sqrt (N : ℝ) + 1) * (4 * ((n : ℝ) + 1) ^ 2 + 10)))
  have hη_pos : 0 < η := by
    dsimp only [η]; apply lt_min; apply lt_min; norm_num; positivity; positivity
  have hη_tube : η * (Real.sqrt (N : ℝ) + 1) * (20 * ((n : ℝ) + 1) + 20) ≤ h / 2 := by
    have h1 : η ≤ h / (2 * (Real.sqrt (N : ℝ) + 1) * (20 * ((n : ℝ) + 1) + 20)) :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hden : 0 < 2 * (Real.sqrt (N : ℝ) + 1) * (20 * ((n : ℝ) + 1) + 20) := by positivity
    have h2 := (le_div_iff₀ hden).mp h1
    linarith
  have hη_fold : η * (Real.sqrt (N : ℝ) + 1) * (4 * ((n : ℝ) + 1) ^ 2 + 10) ≤ 1 / 64 := by
    have h1 : η ≤ 1 / (64 * (Real.sqrt (N : ℝ) + 1) * (4 * ((n : ℝ) + 1) ^ 2 + 10)) :=
      min_le_right _ _
    have hden : 0 < 64 * (Real.sqrt (N : ℝ) + 1) * (4 * ((n : ℝ) + 1) ^ 2 + 10) := by positivity
    have h2 := (le_div_iff₀ hden).mp h1
    linarith
  -- Step 3: Iterate `uniform_round_bounds` across `a` chart-color rounds.
  obtain ⟨K_seq, δ_seq, hK_seq0, hδ_seq0, hseq_pos, hseq_mono, hseq_step⟩ :=
    uniform_round_bounds hcodim marks.marks k_init N_nbr K_init M_trans δ_init η
      hK_init_pos hM_trans_nn hδ_init hη_pos a
  have hK_mono : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ ≤ a → K_seq r₁ ≤ K_seq r₂ := by
    intro r₁ r₂ h12
    induction h12 with
    | refl => intro _; exact le_rfl
    | @step m' _ ih => intro hm'a; exact (ih (Nat.le_of_succ_le hm'a)).trans (hseq_mono m' hm'a).1
  have hK_le_a : ∀ r ≤ a, K_seq r ≤ K_seq a := fun r hr ↦ hK_mono r a hr le_rfl
  let K_max : ℝ := K_seq a
  let δ_min : ℝ := δ_seq a
  have hK_max_pos : 0 < K_max := (hseq_pos a le_rfl).1
  have hδ_min_pos : 0 < δ_min := (hseq_pos a le_rfl).2
  have hK_init_le_max : K_init ≤ K_max := by rw [← hK_seq0]; exact hK_le_a 0 (Nat.zero_le a)
  let Cinv_max : ℝ := (n : ℝ) * (Nat.factorial n : ℝ) * (2 + 2 * K_max + 1) ^ n / δ_min
  have hCinv_max_pos : 0 < Cinv_max := by
    dsimp only [Cinv_max]
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    positivity
  -- Step 4: Uniform thresholds `(τ₀, γ₀, C_mid, δ_osc)`.
  let τ₀ : ℝ := min (1 / 2 : ℝ) (min (1 / (2 * (K_max + 1)))
    (min (1 / (32 * (K_max + 1) ^ 2 * (Cinv_max + 1))) (1 / (16 * ((n : ℝ) + 1)))))
  have hτ₀_pos : 0 < τ₀ := by
    dsimp only [τ₀]; apply lt_min; norm_num; apply lt_min; positivity; apply lt_min; positivity; positivity
  have hτ₀_half : τ₀ ≤ 1 / 2 := min_le_left _ _
  have hτ₀_sq_le : τ₀ ^ 2 ≤ τ₀ := by nlinarith
  have hτ₀_Kmax : τ₀ ^ 2 * K_max ≤ 1 / 2 := by
    have h1 : τ₀ ≤ 1 / (2 * (K_max + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : τ₀ * (2 * (K_max + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  have hτ₀_err : 4 * K_max ^ 2 * τ₀ ^ 2 * Cinv_max ≤ 1 / 8 := by
    have h1 : τ₀ ≤ 1 / (32 * (K_max + 1) ^ 2 * (Cinv_max + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : τ₀ * (32 * (K_max + 1) ^ 2 * (Cinv_max + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    have h3 : K_max ^ 2 * Cinv_max ≤ (K_max + 1) ^ 2 * (Cinv_max + 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 hτ₀_pos.le]
  have hτ_fold : τ₀ ^ 2 * ((n : ℝ) + 1) ^ 2 ≤ 1 / 64 := by
    have h1 : τ₀ ≤ 1 / (16 * ((n : ℝ) + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : τ₀ * (16 * ((n : ℝ) + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    have h3 : (τ₀ * (16 * ((n : ℝ) + 1))) ^ 2 ≤ 1 ^ 2 := by
      nlinarith [mul_pos hτ₀_pos (by positivity : (0 : ℝ) < 16 * ((n : ℝ) + 1))]
    nlinarith [sq_nonneg τ₀]
  let γ_bnd : ℝ := min (1 / 8 : ℝ) (1 / (16 * (4 * K_max + 4 * Real.sqrt K_max + 1) * (Cinv_max + 1)))
  have hγ_bnd_pos : 0 < γ_bnd := by dsimp only [γ_bnd]; apply lt_min; norm_num; positivity
  let γ₀ : ℝ := γ_bnd / 4
  have hγ₀_pos : 0 < γ₀ := by dsimp only [γ₀]; positivity
  let δ_osc : ℝ := min (min (1 / 8 : ℝ) (h / (4 * (20 * Real.sqrt (n : ℝ) + 20))))
    (min (γ_bnd / 4) (1 / (64 * (Cinv_max + 1))))
  have hδ_osc_pos : 0 < δ_osc := by
    dsimp only [δ_osc]; apply lt_min; apply lt_min; norm_num; positivity; apply lt_min; positivity; positivity
  have hδ_osc_le : δ_osc ≤ 1 / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_osc_h : δ_osc * (20 * Real.sqrt (n : ℝ) + 20) ≤ h / 4 := by
    have h1 : δ_osc ≤ h / (4 * (20 * Real.sqrt (n : ℝ) + 20)) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (20 * Real.sqrt (n : ℝ) + 20))).mp h1
    linarith
  have hδ_osc_6b : 2 * δ_osc * (16 * Cinv_max) ≤ 1 / 2 := by
    have h1 : δ_osc ≤ 1 / (64 * (Cinv_max + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : δ_osc * (64 * (Cinv_max + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  let C_6a_raw : ℝ := 4 * τ₀ * K_max + 4 * Real.sqrt K_max + 4 * K_max
  let C_mid : ℝ := max (2 * C_6a_raw + 1) (64 * Cinv_max)
  have hC_mid_pos : 0 < C_mid := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨τ₀, γ₀, C_mid, δ_osc, hτ₀_pos, hγ₀_pos, hC_mid_pos, hδ_osc_pos, ?_⟩
  intro K Ω hK hΩ hKΩ F hF P hPF hPT numC rankC domC constr hdom_closed hconstr_cont hrank hm hγ ε hε net
  have hρ_pos : 0 < net.ρ := net.hρ_pos
  -- Build orthonormal complement `Jp i` for each chart center `net.center i`.
  have hJp_ex : ∀ i : net.ι, ∃ J_perp : Matrix (Fin N) (Fin (N - n)) ℝ,
      J_perpᵀ * J_perp = 1 ∧ (P (net.center i)).Jᵀ * J_perp = 0 ∧ J_perpᵀ * (P (net.center i)).J = 0 :=
    fun i ↦ exists_orthonormal_complement hcodim (P (net.center i)).J (P (net.center i)).hJ
  let Jp : net.ι → Matrix (Fin N) (Fin (N - n)) ℝ := fun i ↦ (hJp_ex i).choose
  have hJp : ∀ i, (Jp i)ᵀ * Jp i = 1 := fun i ↦ (hJp_ex i).choose_spec.1
  have hJJp : ∀ i, (P (net.center i)).Jᵀ * Jp i = 0 := fun i ↦ (hJp_ex i).choose_spec.2.1
  have hJpJ : ∀ i, (Jp i)ᵀ * (P (net.center i)).J = 0 := fun i ↦ (hJp_ex i).choose_spec.2.2
  -- Helper: `auxDist x (center i) ≤ 20 b ρ → frozenDist P (center i) x (center i) ≤ 30 b ρ`.
  have haux_to_froz : ∀ i x, x ∈ Ω → auxDist P Ω x (net.center i) ≤ 20 * b * net.ρ →
      frozenDist P (net.center i) x (net.center i) ≤ 30 * b * net.ρ := fun i x hxΩ haux ↦ by
    have hlt : auxDist P Ω (net.center i) x < (3 / 4 : ℝ) * (30 * b) * net.ρ := by
      rw [auxDist_symm P Ω]; nlinarith
    exact (net.hcomp_net i).2 x hxΩ hlt
  -- Step 5: For each chart `i` and each active constraint `α ∈ net.activeC i`, transport
  -- `constr α (net.sampleC i α)` to `P (net.center i)` and pad to `(X_pad, C_pad) ∈ isometrySpace × resolventClosure`.
  have htrans_constr : ∀ (i : net.ι) (α : Fin numC), α ∈ net.activeC i →
      ∃ C_c : ConstraintData (P (net.center i)) (rankC α),
        C_c.L = (constr α (net.sampleC i α)).L ∧
        C_c.V = (constr α (net.sampleC i α)).V ∧
        C_c.γ = 2 * (constr α (net.sampleC i α)).γ + 2 * δ_osc ∧
        (∀ v, ‖WithLp.toLp 2 (((constr α (net.sampleC i α)).H * C_c.H⁻¹).mulVec v)‖ ≤ 2 * ‖WithLp.toLp 2 v‖) ∧
        (∀ v, ‖WithLp.toLp 2 ((C_c.H⁻¹ * (constr α (net.sampleC i α)).H).mulVec v)‖ ≤ 2 * ‖WithLp.toLp 2 v‖) := by
    intro i α hα
    have hsamp := net.hsampleC_mem i α hα
    have hfroz : frozenDist P (net.center i) (net.sampleC i α) (net.center i) ≤ 30 * b * net.ρ :=
      haux_to_froz i (net.sampleC i α) (hKΩ hsamp.2.1) (by nlinarith)
    obtain ⟨M_T, hMT, hTy_inv, hJ_osc⟩ := net.hJ_osc i (net.sampleC i α) hfroz
    exact transport_constraint_to_center (P (net.center i)) (P (net.sampleC i α))
      (constr α (net.sampleC i α)) δ_osc M_T hδ_osc_pos.le (by linarith) hMT
      (net.hT_osc i (net.sampleC i α) hfroz) hTy_inv hJ_osc
  -- Helper: given `C_c : ConstraintData P_c j` (`j ≤ n`), produce padded `(X_pad, C_pad)` preserving the Eq. (11) determinant.
  have hpad_constr : ∀ (i : net.ι) (α : Fin numC) (hα : α ∈ net.activeC i),
      let C_c := (htrans_constr i α hα).choose
      let X_c : Matrix (Fin n) (Fin (rankC α)) ℝ := (P (net.center i)).T * C_c.L * C_c.H⁻¹
      let E_c : Matrix (Fin (rankC α)) (Fin (rankC α)) ℝ :=
        (1 / 2 : ℝ) • (C_c.H⁻¹ * (1 - C_c.Vᵀ * (P (net.center i)).J * C_c.L) * C_c.H⁻¹ -
          (C_c.H⁻¹ * (1 - C_c.Vᵀ * (P (net.center i)).J * C_c.L) * C_c.H⁻¹)ᵀ)
      let C_E : Matrix (Fin (rankC α)) (Fin (rankC α)) ℝ := (1 + E_c)⁻¹
      ∃ (X_p C_p : Matrix (Fin n) (Fin n) ℝ),
        X_p ∈ isometrySpace n n ∧ C_p ∈ resolventClosure n ∧
        ∀ B : Matrix (Fin n) (Fin n) ℝ,
          (1 - C_p + (2 : ℝ) • ((X_pᵀ * B * X_p) * C_p)).det =
            (1 - C_E + (2 : ℝ) • ((X_cᵀ * B * X_c) * C_E)).det := by
    intro i α hα C_c X_c E_c C_E
    have hHc_unit : IsUnit C_c.H := by
      rw [← Matrix.mulVec_injective_iff_isUnit]
      intro u v huv; by_contra hne
      have hpos := C_c.hH_pos (u - v) (sub_ne_zero.mpr hne)
      rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
    have hHc_det := (Matrix.isUnit_iff_isUnit_det _).mp hHc_unit
    have hHc_inv_symm : (C_c.H⁻¹)ᵀ = C_c.H⁻¹ := by rw [Matrix.transpose_nonsing_inv, C_c.hH_symm]
    have hXc_iso : X_cᵀ * X_c = 1 := by
      dsimp only [X_c]
      calc ((P (net.center i)).T * C_c.L * C_c.H⁻¹)ᵀ * ((P (net.center i)).T * C_c.L * C_c.H⁻¹)
          = C_c.H⁻¹ * (C_c.Lᵀ * ((P (net.center i)).T * (P (net.center i)).T) * C_c.L) * C_c.H⁻¹ := by
            simp only [Matrix.transpose_mul, hHc_inv_symm, (P (net.center i)).hT_symm, Matrix.mul_assoc]
        _ = C_c.H⁻¹ * (C_c.H * C_c.H) * C_c.H⁻¹ := by rw [C_c.hH_sq]
        _ = (C_c.H⁻¹ * C_c.H) * (C_c.H * C_c.H⁻¹) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.nonsing_inv_mul _ hHc_det, Matrix.mul_nonsing_inv _ hHc_det, Matrix.mul_one]
    have hCE_mem : C_E ∈ resolventClosure (rankC α) := by
      have hEc_skew : E_cᵀ = -E_c := by
        ext r c; simp only [E_c, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
          Matrix.neg_apply, smul_eq_mul]; ring
      have h1E_unit : IsUnit (1 + E_c) := by
        rw [← Matrix.mulVec_injective_iff_isUnit]
        intro u v huv
        have h0 : (1 + E_c).mulVec (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
        have hdot : dotProduct (u - v) ((1 + E_c).mulVec (u - v)) = 0 := by rw [h0, dotProduct_zero]
        have hskew_dot : dotProduct (u - v) (E_c.mulVec (u - v)) = 0 := by
          have h1 : dotProduct (u - v) (E_c.mulVec (u - v)) = dotProduct (E_cᵀ.mulVec (u - v)) (u - v) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          rw [hEc_skew, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm] at h1
          rw [dotProduct_comm] at h1
          linarith
        rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, hskew_dot, add_zero] at hdot
        have hzero : u - v = 0 := by
          ext k
          have hle := Finset.single_le_sum (f := fun r ↦ (u - v) r * (u - v) r)
            (fun r _ ↦ mul_self_nonneg _) (Finset.mem_univ k)
          change ∑ r, (u - v) r * (u - v) r = 0 at hdot
          have : (u - v) k * (u - v) k = 0 := le_antisymm (hle.trans hdot.le) (mul_self_nonneg _)
          exact mul_self_eq_zero.mp this
        exact sub_eq_zero.mp hzero
      have h1E_det := (Matrix.isUnit_iff_isUnit_det _).mp h1E_unit
      have hCE_mul : (1 + E_c) * C_E = 1 := Matrix.mul_nonsing_inv _ h1E_det
      have hCEt_mul : C_Eᵀ * (1 - E_c) = 1 := by
        have h1 := congrArg Matrix.transpose hCE_mul
        rw [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_one, hEc_skew, ← sub_eq_add_neg] at h1
        exact h1
      change C_Eᵀ + C_E = (2 : ℝ) • (C_Eᵀ * C_E)
      calc C_Eᵀ + C_E
          = C_Eᵀ * ((1 + E_c) * C_E) + (C_Eᵀ * (1 - E_c)) * C_E := by rw [hCE_mul, hCEt_mul, Matrix.mul_one, Matrix.one_mul]
        _ = C_Eᵀ * ((1 + E_c) + (1 - E_c)) * C_E := by simp only [Matrix.mul_assoc, ← Matrix.mul_add, ← Matrix.add_mul]
        _ = C_Eᵀ * ((2 : ℝ) • (1 : Matrix (Fin (rankC α)) (Fin (rankC α)) ℝ)) * C_E := by
            congr 2; ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
        _ = (2 : ℝ) • (C_Eᵀ * C_E) := by simp [Matrix.mul_smul]
    exact pad_constraint_to_n (hrank α).2 X_c hXc_iso C_E hCE_mem
  -- Pack active constraints of chart `i` into `Fin m` slots (`X_pad i, C_pad i`).
  have hslot_ex : ∀ i : net.ι, ∃ e : {α // α ∈ net.activeC i} ↪ Fin m, True := fun i ↦ by
    have hle : Fintype.card {α // α ∈ net.activeC i} ≤ Fintype.card (Fin m) := by
      rw [Fintype.card_coe, Fintype.card_fin]; exact net.hactiveC_card i
    exact ⟨Function.Embedding.nonempty_of_card_le hle |>.some, trivial⟩
  let slotOf : (i : net.ι) → {α // α ∈ net.activeC i} ↪ Fin m := fun i ↦ (hslot_ex i).choose
  let X_pad : net.ι → Fin m → Matrix (Fin n) (Fin n) ℝ := fun i s ↦
    if hs : ∃ a : {α // α ∈ net.activeC i}, slotOf i a = s then
      (hpad_constr i hs.choose.1 hs.choose.2).choose
    else 1
  let C_pad : net.ι → Fin m → Matrix (Fin n) (Fin n) ℝ := fun i s ↦
    if hs : ∃ a : {α // α ∈ net.activeC i}, slotOf i a = s then
      (hpad_constr i hs.choose.1 hs.choose.2).choose_spec.choose
    else 1
  have hX_pad : ∀ i s, X_pad i s ∈ isometrySpace n n := fun i s ↦ by
    dsimp only [X_pad]; split_ifs with hs
    · exact (hpad_constr i hs.choose.1 hs.choose.2).choose_spec.choose_spec.1
    · change (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * 1 = 1; simp
  have hC_pad : ∀ i s, C_pad i s ∈ resolventClosure n := fun i s ↦ by
    dsimp only [C_pad]; split_ifs with hs
    · exact (hpad_constr i hs.choose.1 hs.choose.2).choose_spec.choose_spec.2.1
    · change (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ + 1 = (2 : ℝ) • ((1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * 1)
      simp [two_smul]
  have hpad_det_eq : ∀ (i : net.ι) (α : Fin numC) (hα : α ∈ net.activeC i) (B : Matrix (Fin n) (Fin n) ℝ),
      let s := slotOf i ⟨α, hα⟩
      let C_c := (htrans_constr i α hα).choose
      let X_c : Matrix (Fin n) (Fin (rankC α)) ℝ := (P (net.center i)).T * C_c.L * C_c.H⁻¹
      let E_c : Matrix (Fin (rankC α)) (Fin (rankC α)) ℝ :=
        (1 / 2 : ℝ) • (C_c.H⁻¹ * (1 - C_c.Vᵀ * (P (net.center i)).J * C_c.L) * C_c.H⁻¹ -
          (C_c.H⁻¹ * (1 - C_c.Vᵀ * (P (net.center i)).J * C_c.L) * C_c.H⁻¹)ᵀ)
      let C_E : Matrix (Fin (rankC α)) (Fin (rankC α)) ℝ := (1 + E_c)⁻¹
      (1 - C_pad i s + (2 : ℝ) • ((X_pad i s)ᵀ * B * X_pad i s) * C_pad i s).det =
        (1 - C_E + (2 : ℝ) • ((X_cᵀ * B * X_c) * C_E)).det := by
    intro i α hα B
    have hex : ∃ a : {α // α ∈ net.activeC i}, slotOf i a = slotOf i ⟨α, hα⟩ := ⟨⟨α, hα⟩, rfl⟩
    have hch : hex.choose = ⟨α, hα⟩ := (slotOf i).injective hex.choose_spec
    dsimp only [X_pad, C_pad]
    rw [dif_pos hex, dif_pos hex]
    have haux : ∀ a' : {α // α ∈ net.activeC i}, a' = ⟨α, hα⟩ →
        (1 - (hpad_constr i a'.1 a'.2).choose_spec.choose +
          (2 : ℝ) • (((hpad_constr i a'.1 a'.2).choose)ᵀ * B * (hpad_constr i a'.1 a'.2).choose) *
            (hpad_constr i a'.1 a'.2).choose_spec.choose).det =
        (1 - (1 + (1 / 2 : ℝ) • ((htrans_constr i α hα).choose.H⁻¹ *
            (1 - (htrans_constr i α hα).choose.Vᵀ * (P (net.center i)).J * (htrans_constr i α hα).choose.L) *
            (htrans_constr i α hα).choose.H⁻¹ -
          ((htrans_constr i α hα).choose.H⁻¹ *
            (1 - (htrans_constr i α hα).choose.Vᵀ * (P (net.center i)).J * (htrans_constr i α hα).choose.L) *
            (htrans_constr i α hα).choose.H⁻¹)ᵀ))⁻¹ +
          (2 : ℝ) • ((((P (net.center i)).T * (htrans_constr i α hα).choose.L * (htrans_constr i α hα).choose.H⁻¹)ᵀ *
            B * ((P (net.center i)).T * (htrans_constr i α hα).choose.L * (htrans_constr i α hα).choose.H⁻¹)) *
            (1 + (1 / 2 : ℝ) • ((htrans_constr i α hα).choose.H⁻¹ *
              (1 - (htrans_constr i α hα).choose.Vᵀ * (P (net.center i)).J * (htrans_constr i α hα).choose.L) *
              (htrans_constr i α hα).choose.H⁻¹ -
            ((htrans_constr i α hα).choose.H⁻¹ *
              (1 - (htrans_constr i α hα).choose.Vᵀ * (P (net.center i)).J * (htrans_constr i α hα).choose.L) *
              (htrans_constr i α hα).choose.H⁻¹)ᵀ))⁻¹)).det := by
      rintro _ rfl
      simpa only [smul_mul_assoc] using (hpad_constr i α hα).choose_spec.choose_spec.2.2 B
    exact haux hex.choose hch
  -- Step 6: Prove neighbor count bound `hN_nbr` via `finset_packing_bound`.
  have hN_nbr : ∀ j : net.ι,
      (Finset.univ.filter fun i : net.ι ↦ auxDist P Ω (net.center i) (net.center j) ≤ 2 * b * net.ρ).card ≤ N_nbr := by
    intro j
    let S_j := Finset.univ.filter fun i : net.ι ↦ auxDist P Ω (net.center i) (net.center j) ≤ 2 * b * net.ρ
    let v_of : net.ι → EuclideanSpace ℝ (Fin n) := fun i ↦
      WithLp.toLp 2 ((1 / net.ρ) • (P (net.center j)).T.mulVec (net.center i - net.center j).ofLp)
    have hv_froz : ∀ i ∈ S_j, frozenDist P (net.center j) (net.center i) (net.center j) ≤ 30 * b * net.ρ := fun i hi ↦
      haux_to_froz j (net.center i) (net.hcenter_mem i) (by have := (Finset.mem_filter.mp hi).2; nlinarith)
    have hv_norm : ∀ i ∈ S_j, ‖v_of i‖ ≤ 8 * b := fun i hi ↦ by
      have hcomp := ((net.hcomp_net j).1 (net.center i) (net.center j) (hv_froz i hi) (by simp [frozenDist]; positivity)).2.2.1
      have haux : auxDist P Ω (net.center i) (net.center j) ≤ 2 * b * net.ρ := (Finset.mem_filter.mp hi).2
      have hnorm : ‖v_of i‖ = (1 / net.ρ) * frozenDist P (net.center j) (net.center i) (net.center j) := by
        dsimp only [v_of, frozenDist]; rw [l2_norm_smul, abs_of_pos (by positivity)]; rfl
      rw [hnorm, one_div_mul_eq_div, div_le_iff₀ hρ_pos]; nlinarith
    have hv_sep : ∀ i₁ ∈ S_j, ∀ i₂ ∈ S_j, i₁ ≠ i₂ → (2 / 5 : ℝ) ≤ ‖v_of i₁ - v_of i₂‖ := fun i₁ hi₁ i₂ hi₂ hne ↦ by
      have hsep := net.hsep i₁ i₂ hne
      have hcomp := ((net.hcomp_net j).1 (net.center i₁) (net.center i₂) (hv_froz i₁ hi₁) (hv_froz i₂ hi₂)).2.2.2
      have hsub : v_of i₁ - v_of i₂ =
          WithLp.toLp 2 ((1 / net.ρ) • (P (net.center j)).T.mulVec (net.center i₁ - net.center i₂).ofLp) := by
        ext k
        simp only [v_of, PiLp.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [← mul_sub]; congr 1
        change ((P (net.center j)).T.mulVec (net.center i₁ - net.center j).ofLp -
          (P (net.center j)).T.mulVec (net.center i₂ - net.center j).ofLp) k = _
        rw [← Matrix.mulVec_sub]
        have hd : (net.center i₁ - net.center j).ofLp - (net.center i₂ - net.center j).ofLp =
            (net.center i₁ - net.center i₂).ofLp := by ext r; simp
        rw [hd]
      rw [hsub, l2_norm_smul, abs_of_pos (by positivity), one_div_mul_eq_div, le_div_iff₀ hρ_pos]
      change (2 / 5 : ℝ) * net.ρ ≤ frozenDist P (net.center j) (net.center i₁) (net.center i₂)
      linarith
    have hpack := finset_packing_bound S_j v_of (8 * b) (2 / 5) (by positivity) (by norm_num) hv_norm hv_sep
    exact hpack.trans (Nat.le_succ _)
  -- Step 7: Build initial `ChartRoundState` `st_0` via `eq11_uniform_wave_slopes` + `initial_chart_map_of_slopes`.
  have hτ₀_init : τ₀ ^ 2 * (((n : ℝ) + (n : ℝ)) * (2 : ℝ) ^ (n + 2)) ≤ 1 / 2 := by
    have hle : ((n : ℝ) + (n : ℝ)) * (2 : ℝ) ^ (n + 2) ≤ K_init := by
      dsimp only [K_init]
      have hpow : (2 : ℝ) ^ (n + 3) = 2 * (2 : ℝ) ^ (n + 2) := by rw [pow_succ]; ring
      rw [hpow]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 2) := by positivity
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hcoef : (n : ℝ) + (n : ℝ) ≤ ((n : ℝ) + 1) * (40 * b' + 16 * (n : ℝ) * h + 8 * h + 10) * 2 := by
        nlinarith
      calc ((n : ℝ) + (n : ℝ)) * (2 : ℝ) ^ (n + 2)
          ≤ (((n : ℝ) + 1) * (40 * b' + 16 * (n : ℝ) * h + 8 * h + 10) * 2) * (2 : ℝ) ^ (n + 2) :=
            mul_le_mul_of_nonneg_right hcoef h2pos.le
        _ = ((n : ℝ) + 1) * (40 * b' + 16 * (n : ℝ) * h + 8 * h + 10) * (2 * (2 : ℝ) ^ (n + 2)) := by ring
    exact (mul_le_mul_of_nonneg_left (hle.trans hK_init_le_max) (sq_nonneg τ₀)).trans hτ₀_Kmax
  have hst0_i : ∀ i : net.ι,
      ∃ (U_i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
        (Q_i : Fin k_init → Set (EuclideanSpace ℝ (Fin n)))
        (G_i : Fin k_init → NullGraph n N),
        let B_i : Set (EuclideanSpace ℝ (Fin n)) :=
          {x | ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec (x - net.center i).ofLp)‖ ≤ 4 * b * net.ρ}
        (∀ x ∈ B_i, ∀ y ∈ B_i, ‖U_i x - U_i y‖ ≤ ‖x - y‖) ∧
        (∀ p, IsClosed (Q_i p) ∧ Convex ℝ (Q_i p)) ∧
        B_i ⊆ ⋃ p, Q_i p ∧
        (∀ p, ∀ x ∈ Q_i p ∩ B_i,
          U_i x = nullGraphAff (net.center i) (F (net.center i)) (P (net.center i)) (Jp i) net.ρ (G_i p) x) ∧
        (∀ x ∈ B_i,
          let q := chartPhysToQ (net.center i) (F (net.center i)) (P (net.center i)) (Jp i) net.ρ (x, U_i x)
          ‖WithLp.toLp 2 (q.2.1 - (1 / 2 : ℝ) • q.1)‖ ≤ (8 * (n : ℝ) + 6) * h ∧
          ‖WithLp.toLp 2 q.2.2‖ ≤ (8 * (n : ℝ) + 6) * h) ∧
        (∀ p,
          (∀ r c, |(G_i p).B r c| ≤ K_seq 0) ∧ (∀ r, |(G_i p).b r| ≤ K_seq 0) ∧
          (∀ r c, |(G_i p).Z r c| ≤ K_seq 0) ∧ (∀ r, |(G_i p).e r| ≤ K_seq 0)) ∧
        (∀ p v, dotProduct ((G_i p).B.mulVec v) ((G_i p).B.mulVec v) ≤ K_seq 0 ^ 2 * dotProduct v v) ∧
        (∀ p α, δ_seq 0 ≤ |(1 - C_pad i α + (2 : ℝ) • ((X_pad i α)ᵀ * (G_i p).B * X_pad i α) * C_pad i α).det|) := by
    intro i
    obtain ⟨a_vec, _, ha_det⟩ := hwave_det (X_pad i) (C_pad i) (hX_pad i) (hC_pad i)
    obtain ⟨U₀, hlip, ⟨k, Q, G, hk_le, hQ_cc, hQ_cov, hU_aff, hG_wave, hG_ent, hG_op⟩, hU_tube⟩ :=
      initial_chart_map_of_slopes hcodim b' h hb' hh a_vec.val a_vec.property
        (P (net.center i)) (Jp i) (hJp i) (hJJp i) (hJpJ i) (net.center i) (F (net.center i))
        net.ρ hρ_pos τ₀ hτ₀_pos.le (hPT (net.center i) (net.hcenter_mem i)) hτ₀_init
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      subst hk_eq
      have hmem : net.center i ∈ {x | ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec (x - net.center i).ofLp)‖ ≤ 20 * b' * net.ρ} := by
        simp; positivity
      obtain ⟨p, _⟩ := Set.mem_iUnion.mp (hQ_cov hmem)
      exact Fin.elim0 p
    let p0 : Fin k := ⟨0, hk_pos⟩
    let Q_pad : Fin k_init → Set (EuclideanSpace ℝ (Fin n)) := fun idx ↦
      if hlt : idx.val < k then Q ⟨idx.val, hlt⟩ else ∅
    let G_pad : Fin k_init → NullGraph n N := fun idx ↦
      if hlt : idx.val < k then G ⟨idx.val, hlt⟩ else G p0
    have hBeq : ({x | ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec (x - net.center i).ofLp)‖ ≤ 4 * b * net.ρ} :
        Set (EuclideanSpace ℝ (Fin n))) =
        {x | ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec (x - net.center i).ofLp)‖ ≤ 20 * b' * net.ρ} := by
      simp [h20b']
    refine ⟨U₀, Q_pad, G_pad, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hBeq]; exact hlip
    · intro idx; dsimp only [Q_pad]; split_ifs with hlt
      · exact hQ_cc ⟨idx.val, hlt⟩
      · exact ⟨isClosed_empty, convex_empty⟩
    · rw [hBeq]; intro x hx
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hQ_cov hx)
      exact Set.mem_iUnion.mpr ⟨⟨p.val, lt_of_lt_of_le p.isLt hk_le⟩, by dsimp only [Q_pad]; rw [dif_pos p.isLt]; exact hp⟩
    · intro idx x hx
      rw [hBeq] at hx; dsimp only [Q_pad, G_pad] at hx ⊢; split_ifs at hx ⊢ with hlt
      · exact hU_aff ⟨idx.val, hlt⟩ x hx
      · exact False.elim hx.1
    · rw [hBeq]; exact hU_tube
    · intro idx; rw [hK_seq0]; dsimp only [G_pad]; split_ifs with hlt
      · exact hG_ent ⟨idx.val, hlt⟩
      · exact hG_ent p0
    · intro idx v; rw [hK_seq0]; dsimp only [G_pad]; split_ifs with hlt
      · exact hG_op ⟨idx.val, hlt⟩ v
      · exact hG_op p0 v
    · intro idx α; rw [hδ_seq0]; dsimp only [G_pad]; split_ifs with hlt
      · obtain ⟨σ, hB, _⟩ := hG_wave ⟨idx.val, hlt⟩; rw [hB]; exact (ha_det α σ).le
      · obtain ⟨σ, hB, _⟩ := hG_wave p0; rw [hB]; exact (ha_det α σ).le
  let st_0 : ChartRoundState net Jp X_pad C_pad k_init (K_seq 0) (δ_seq 0) :=
    { U := fun i ↦ (hst0_i i).choose
      Q := fun i ↦ (hst0_i i).choose_spec.choose
      G := fun i ↦ (hst0_i i).choose_spec.choose_spec.choose
      hlip := fun i ↦ (hst0_i i).choose_spec.choose_spec.choose_spec.1
      hQ_cc := fun i ↦ (hst0_i i).choose_spec.choose_spec.choose_spec.2.1
      hQ_cov := fun i ↦ (hst0_i i).choose_spec.choose_spec.choose_spec.2.2.1
      hU_aff := fun i ↦ (hst0_i i).choose_spec.choose_spec.choose_spec.2.2.2.1
      hU_tube := fun i ↦ (hst0_i i).choose_spec.choose_spec.choose_spec.2.2.2.2.1
      hG_entry := fun i ↦ (hst0_i i).choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
      hG_op := fun i ↦ (hst0_i i).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1
      hG_det := fun i ↦ (hst0_i i).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2 }
  -- Step 8: Induct `r = 0, ..., a` calling `step8_4_single_color_round` for each color `⟨r, hr⟩ : Fin a`.
  have hind : ∀ r ≤ a,
      ∃ st_r : ChartRoundState net Jp X_pad C_pad (k_init * (2 ^ marks.s) ^ r) (K_seq r) (δ_seq r),
        ∀ j₀ : net.ι, (net.color j₀).val < r →
          ∀ i₁ i₂ : net.ι,
            auxDist P Ω (net.center i₁) (net.center j₀) ≤ 4 * net.ρ →
            auxDist P Ω (net.center i₂) (net.center j₀) ≤ 4 * net.ρ →
            ∀ x ∈ Ω, auxDist P Ω x (net.center j₀) ≤ 2 * net.ρ - 4 * (r : ℝ) * (a' : ℝ) * R₀ * h * net.ρ →
            st_r.U i₁ x = st_r.U i₂ x := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨?_, fun j₀ hj₀ ↦ False.elim (Nat.not_lt_zero _ hj₀)⟩
      simpa only [pow_zero, mul_one] using st_0
    | succ r ih =>
      obtain ⟨st_r, hcoinc_r⟩ := ih (Nat.le_of_succ_le hr)
      have hr_lt : r < a := hr
      have hk_r_pos : 0 < k_init * (2 ^ marks.s) ^ r := by positivity
      have hsmall_next : τ₀ ^ 2 * K_seq (r + 1) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (hK_le_a (r + 1) hr) (sq_nonneg τ₀)).trans hτ₀_Kmax
      obtain ⟨st_next, hcoinc_next⟩ :=
        step8_4_single_color_round hn_pos hcodim ha' R₀ h b hh hR₀_bound hb_ge1 hb_bound hR₀h_small
          marks net hPF hPT Jp hJp hJJp hJpJ X_pad C_pad hX_pad hC_pad
          hτ₀_pos.le hτ₀_half hδ_osc_pos.le hδ_osc_le hη_pos.le
          hτ_fold hh_fold hη_fold hη_tube hδ_osc_h
          (k_init * (2 ^ marks.s) ^ r) N_nbr hk_r_pos hN_nbr
          (K_seq r) (δ_seq r) (K_seq (r + 1)) (δ_seq (r + 1))
          (hseq_mono r hr_lt).1 (hseq_mono r hr_lt).2 (hseq_pos (r + 1) hr).1.le hsmall_next
          (hseq_step r hr_lt) st_r ⟨r, hr_lt⟩ r rfl hcoinc_r
      have hpow_eq : k_init * (2 ^ marks.s) ^ r * 2 ^ marks.s = k_init * (2 ^ marks.s) ^ (r + 1) := by
        rw [pow_succ]; ring
      let eP : Fin (k_init * (2 ^ marks.s) ^ (r + 1)) ≃ Fin (k_init * (2 ^ marks.s) ^ r * 2 ^ marks.s) :=
        finCongr hpow_eq.symm
      let st_next' : ChartRoundState net Jp X_pad C_pad (k_init * (2 ^ marks.s) ^ (r + 1)) (K_seq (r + 1)) (δ_seq (r + 1)) :=
        { U := st_next.U
          Q := fun i p ↦ st_next.Q i (eP p)
          G := fun i p ↦ st_next.G i (eP p)
          hlip := st_next.hlip
          hQ_cc := fun i p ↦ st_next.hQ_cc i (eP p)
          hQ_cov := fun i x hx ↦ by
            obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (st_next.hQ_cov i hx)
            exact Set.mem_iUnion.mpr ⟨eP.symm p, by simpa using hp⟩
          hU_aff := fun i p ↦ st_next.hU_aff i (eP p)
          hU_tube := st_next.hU_tube
          hG_entry := fun i p ↦ st_next.hG_entry i (eP p)
          hG_op := fun i p ↦ st_next.hG_op i (eP p)
          hG_det := fun i p ↦ st_next.hG_det i (eP p) }
      exact ⟨st_next', hcoinc_next⟩
  obtain ⟨st_a, hcoinc_a⟩ := hind a le_rfl
  -- Step 9: Package `st_a` into `ChartMapsData`!
  let B_of : net.ι → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦
    {x | ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec (x - net.center i).ofLp)‖ ≤ 4 * b * net.ρ}
  have h15_sub_B : ∀ i x, x ∈ Ω → auxDist P Ω x (net.center i) ≤ 1.5 * net.ρ → x ∈ B_of i := fun i x hxΩ haux ↦ by
    have hfr := haux_to_froz i x hxΩ (by nlinarith)
    have hcomp := ((net.hcomp_net i).1 x (net.center i) hfr (by simp [frozenDist]; positivity)).2.2.1
    change frozenDist P (net.center i) x (net.center i) ≤ 4 * b * net.ρ
    nlinarith
  let pieces_i : net.ι → Finset (Set (EuclideanSpace ℝ (Fin n))) := fun i ↦
    Finset.univ.image fun p : Fin (k_init * (2 ^ marks.s) ^ a) ↦ st_a.Q i p ∩ B_of i
  have hpiece_src : ∀ i, ∀ Q ∈ pieces_i i,
      ∃ p : Fin (k_init * (2 ^ marks.s) ^ a), Q = st_a.Q i p ∩ B_of i := fun i Q hQ ↦ by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hQ; exact ⟨p, rfl⟩
  let aff_i : net.ι → Set (EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N)) := fun i Q ↦
    if hQ : Q ∈ pieces_i i then
      nullGraphAff (net.center i) (F (net.center i)) (P (net.center i)) (Jp i) net.ρ
        (st_a.G i (hpiece_src i Q hQ).choose)
    else AffineMap.const ℝ _ 0
  have hB_closed : ∀ i, IsClosed (B_of i) := fun i ↦
    isClosed_le (((Matrix.toEuclideanLin (P (net.center i)).T).continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const)).norm) continuous_const
  have hB_convex : ∀ i, Convex ℝ (B_of i) := fun i x hx y hy u v hu hv huv ↦ by
    change ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec ((u • x + v • y) - net.center i).ofLp)‖ ≤ 4 * b * net.ρ
    have hsub : ((u • x + v • y) - net.center i).ofLp =
        u • (x - net.center i).ofLp + v • (y - net.center i).ofLp := by
      ext k; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : (net.center i).ofLp k = (u + v) * (net.center i).ofLp k := by rw [huv, one_mul]
      linarith
    rw [hsub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have h1 := l2_norm_add_le (u • (P (net.center i)).T.mulVec (x - net.center i).ofLp)
      (v • (P (net.center i)).T.mulVec (y - net.center i).ofLp)
    rw [l2_norm_smul, l2_norm_smul, abs_of_nonneg hu, abs_of_nonneg hv] at h1
    have hx' : ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec (x - net.center i).ofLp)‖ ≤ 4 * b * net.ρ := hx
    have hy' : ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec (y - net.center i).ofLp)‖ ≤ 4 * b * net.ρ := hy
    have h1' : u * ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec (x - net.center i).ofLp)‖ ≤ u * (4 * b * net.ρ) :=
      mul_le_mul_of_nonneg_left hx' hu
    have h2' : v * ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec (y - net.center i).ofLp)‖ ≤ v * (4 * b * net.ρ) :=
      mul_le_mul_of_nonneg_left hy' hv
    have huv_mul : u * (4 * b * net.ρ) + v * (4 * b * net.ρ) = 4 * b * net.ρ := by rw [← add_mul, huv, one_mul]
    linarith
  refine ⟨{
    U_chart := st_a.U
    pieces_chart := pieces_i
    aff_chart := aff_i
    hcont_chart := fun i ↦ by
      have hlip_sub : LipschitzOnWith 1 (st_a.U i) {x ∈ Ω | auxDist P Ω x (net.center i) ≤ 1.5 * net.ρ} := by
        rw [lipschitzOnWith_iff_dist_le_mul]
        intro x hx y hy
        simp only [NNReal.coe_one, one_mul, dist_eq_norm]
        exact st_a.hlip i x (h15_sub_B i x hx.1 hx.2) y (h15_sub_B i y hy.1 hy.2)
      exact hlip_sub.continuousOn
    hcover_chart := fun i x hx ↦ by
      have hxB : x ∈ B_of i := h15_sub_B i x hx.1 hx.2
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (st_a.hQ_cov i hxB)
      exact Set.mem_biUnion (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩) ⟨hp, hxB⟩
    hpiece_chart := fun i Q hQ ↦ by
      let p := (hpiece_src i Q hQ).choose
      have hQeq : Q = st_a.Q i p ∩ B_of i := (hpiece_src i Q hQ).choose_spec
      have haff_eq : aff_i i Q =
          nullGraphAff (net.center i) (F (net.center i)) (P (net.center i)) (Jp i) net.ρ (st_a.G i p) := by
        simp only [aff_i, dif_pos hQ]; rfl
      rw [haff_eq]
      refine ⟨hQeq ▸ (st_a.hQ_cc i p).1.inter (hB_closed i),
        hQeq ▸ (st_a.hQ_cc i p).2.inter (hB_convex i), ?_, fun x hxQ ↦ st_a.hU_aff i p x (hQeq ▸ hxQ)⟩
      -- `Isometry (nullGraphAff ...)`: follows from `nullGraph_to_isometry_eq6a` (`Aᵀ * A = 1`).
      have hA_iso := (nullGraph_to_isometry_eq6a (P (net.center i)) (Jp i) (hJp i) (hJJp i) (hJpJ i)
        (st_a.G i p) K_max τ₀ hK_max_pos.le hτ₀_pos.le (st_a.hG_op i p)
        (hPT (net.center i) (net.hcenter_mem i)) hτ₀_Kmax).1
      rw [isometry_iff_dist_eq]
      intro x y
      rw [dist_eq_norm_vsub, dist_eq_norm_vsub, ← AffineMap.linearMap_vsub, vsub_eq_sub]
      have hlin_mat : ∀ z : EuclideanSpace ℝ (Fin n),
          ((nullGraphAff (net.center i) (F (net.center i)) (P (net.center i)) (Jp i) net.ρ (st_a.G i p)).linear z).ofLp =
          ((P (net.center i)).J * ((1 - (P (net.center i)).T * (st_a.G i p).B * (P (net.center i)).T) *
              (1 + (P (net.center i)).T * (st_a.G i p).B * (P (net.center i)).T)⁻¹) +
            Jp i * (((st_a.G i p).Z * (P (net.center i)).T) *
              (1 + (P (net.center i)).T * (st_a.G i p).B * (P (net.center i)).T)⁻¹)).mulVec z.ofLp := fun z ↦ rfl
      have hsq : ‖(nullGraphAff (net.center i) (F (net.center i)) (P (net.center i)) (Jp i) net.ρ (st_a.G i p)).linear (x - y)‖ ^ 2 =
          ‖x - y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have hdot : ∀ {d : ℕ} (w : EuclideanSpace ℝ (Fin d)), ∑ k : Fin d, ‖w.ofLp k‖ ^ 2 = dotProduct w.ofLp w.ofLp :=
          fun w ↦ by simp [dotProduct, Real.norm_eq_abs, sq]
        rw [hdot, hdot, hlin_mat, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          hA_iso, Matrix.one_mulVec, dotProduct_comm]
      nlinarith [norm_nonneg ((nullGraphAff (net.center i) (F (net.center i)) (P (net.center i)) (Jp i) net.ρ (st_a.G i p)).linear (x - y)),
        norm_nonneg (x - y)]
    hcoincide := fun i j x hxΩ hxi hxj ↦ by
      have htri : auxDist P Ω (net.center i) (net.center j) ≤ 4 * net.ρ := by
        have ht := auxDist_triangle P Ω (net.hcenter_mem i) hxΩ (net.hcenter_mem j)
        rw [auxDist_symm P Ω (net.center i) x] at ht; linarith
      have hj_self : auxDist P Ω (net.center j) (net.center j) ≤ 4 * net.ρ := by
        rw [auxDist_self P Ω (net.center j) (net.hcenter_mem j)]; positivity
      have hx_le : auxDist P Ω x (net.center j) ≤ 2 * net.ρ - 4 * (a : ℝ) * (a' : ℝ) * R₀ * h * net.ρ := by
        nlinarith [heq14, hρ_pos]
      exact hcoinc_a j (net.color j).isLt i j htri hj_self x hxΩ hx_le
    happrox_chart := fun i x hxK hxi ↦ by
      have hxΩ : x ∈ Ω := hKΩ hxK
      have hfr_x : frozenDist P (net.center i) x (net.center i) ≤ 30 * b * net.ρ :=
        haux_to_froz i x hxΩ (by nlinarith)
      have hxB : x ∈ B_of i := h15_sub_B i x hxΩ hxi
      have hcB : net.center i ∈ B_of i := by change ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec (net.center i - net.center i).ofLp)‖ ≤ _; simp; positivity
      -- Term 1: `‖U i x - U i (center i)‖ ≤ dist x (center i) < ε / 4`.
      have h1 : dist (st_a.U i x) (st_a.U i (net.center i)) < ε / 4 := by
        rw [dist_eq_norm]
        exact (st_a.hlip i x hxB (net.center i) hcB).trans_lt (by simpa [dist_eq_norm] using net.hdist_eps i x hfr_x)
      -- Term 2: `‖U i (center i) - F (center i)‖ ≤ 3 * (8 n + 6) * h * ρ ≤ 30 * b * ρ < ε / 4`.
      have h2 : dist (st_a.U i (net.center i)) (F (net.center i)) < ε / 4 := by
        let q := chartPhysToQ (net.center i) (F (net.center i)) (P (net.center i)) (Jp i) net.ρ
          (net.center i, st_a.U i (net.center i))
        have hinv := chartQToPhys_right_inv hcodim (net.center i) (F (net.center i)) (P (net.center i))
          (Jp i) (hJp i) (hJJp i) (hJpJ i) net.ρ hρ_pos.ne' (net.center i, st_a.U i (net.center i))
        have htube := st_a.hU_tube i (net.center i) hcB
        have hTi_unit : IsUnit (P (net.center i)).T := by
          rw [← Matrix.mulVec_injective_iff_isUnit]
          intro u v huv; by_contra hne
          have hpos := (P (net.center i)).hT_pos (u - v) (sub_ne_zero.mpr hne)
          rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
        have hTi_mul_inv : (P (net.center i)).T * (P (net.center i)).T⁻¹ = 1 :=
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hTi_unit)
        have hq1_eq : q.1 = -((P (net.center i)).T * (P (net.center i)).T).mulVec q.2.1 := by
          have hx0 : chartQToX (net.center i) (P (net.center i)) net.ρ q = net.center i := congrArg Prod.fst hinv
          dsimp only [chartQToX] at hx0
          have h0 : (P (net.center i)).T⁻¹.mulVec (q.1 + ((P (net.center i)).T * (P (net.center i)).T).mulVec q.2.1) = 0 := by
            have h1' : net.ρ • WithLp.toLp 2 ((P (net.center i)).T⁻¹.mulVec (q.1 + ((P (net.center i)).T * (P (net.center i)).T).mulVec q.2.1)) = 0 := by
              simpa using hx0
            have h2' : WithLp.toLp 2 ((P (net.center i)).T⁻¹.mulVec (q.1 + ((P (net.center i)).T * (P (net.center i)).T).mulVec q.2.1)) = 0 :=
              (smul_eq_zero.mp h1').resolve_left hρ_pos.ne'
            ext k; exact congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp k) h2'
          have hsum0 : q.1 + ((P (net.center i)).T * (P (net.center i)).T).mulVec q.2.1 = 0 := by
            have := congrArg (P (net.center i)).T.mulVec h0
            rwa [Matrix.mulVec_mulVec, hTi_mul_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
          exact eq_neg_of_add_eq_zero_left hsum0
        have hT_le : ∀ w : Fin n → ℝ, ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec w)‖ ≤ τ₀ * ‖WithLp.toLp 2 w‖ := fun w ↦ by
          have hsq : ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec w)‖ ^ 2 ≤ (τ₀ * ‖WithLp.toLp 2 w‖) ^ 2 := by
            rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            simpa [dotProduct, Real.norm_eq_abs, sq] using hPT (net.center i) (net.hcenter_mem i) w
          nlinarith [norm_nonneg (WithLp.toLp 2 ((P (net.center i)).T.mulVec w)), mul_nonneg hτ₀_pos.le (norm_nonneg (WithLp.toLp 2 w))]
        have hq21_le : ‖WithLp.toLp 2 q.2.1‖ ≤ 2 * (8 * (n : ℝ) + 6) * h := by
          have hsplit : q.2.1 - (1 / 2 : ℝ) • q.1 =
              q.2.1 + (1 / 2 : ℝ) • ((P (net.center i)).T * (P (net.center i)).T).mulVec q.2.1 := by
            rw [hq1_eq, smul_neg, sub_neg_eq_add]
          have hT2_le : ‖WithLp.toLp 2 ((1 / 2 : ℝ) • ((P (net.center i)).T * (P (net.center i)).T).mulVec q.2.1)‖ ≤
              (1 / 8 : ℝ) * ‖WithLp.toLp 2 q.2.1‖ := by
            rw [l2_norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← Matrix.mulVec_mulVec]
            have h1' := hT_le ((P (net.center i)).T.mulVec q.2.1)
            have h2' := hT_le q.2.1
            nlinarith [norm_nonneg (WithLp.toLp 2 q.2.1), norm_nonneg (WithLp.toLp 2 ((P (net.center i)).T.mulVec q.2.1))]
          have hsub_le := l2_norm_sub_le (q.2.1 - (1 / 2 : ℝ) • q.1)
            ((1 / 2 : ℝ) • ((P (net.center i)).T * (P (net.center i)).T).mulVec q.2.1)
          have heq : q.2.1 - (1 / 2 : ℝ) • q.1 - (1 / 2 : ℝ) • ((P (net.center i)).T * (P (net.center i)).T).mulVec q.2.1 = q.2.1 := by
            rw [hsplit]; abel
          rw [heq] at hsub_le
          have ht1 : ‖WithLp.toLp 2 (q.2.1 - (1 / 2 : ℝ) • q.1)‖ ≤ (8 * (n : ℝ) + 6) * h := htube.1
          have hpos8 : 0 ≤ (8 * (n : ℝ) + 6) * h := by positivity
          linarith
        have hy_eq : st_a.U i (net.center i) - F (net.center i) =
            net.ρ • WithLp.toLp 2 ((P (net.center i)).J.mulVec ((-2 : ℝ) • (P (net.center i)).T.mulVec q.2.1) +
              (Jp i).mulVec q.2.2) := by
          have hy0 : chartQToY (F (net.center i)) (P (net.center i)) (Jp i) net.ρ q = st_a.U i (net.center i) :=
            congrArg Prod.snd hinv
          rw [← hy0]; dsimp only [chartQToY]; rw [add_sub_cancel_left]
          congr 2; ext k
          have hqsub : q.1 - ((P (net.center i)).T * (P (net.center i)).T).mulVec q.2.1 =
              (-2 : ℝ) • ((P (net.center i)).T * (P (net.center i)).T).mulVec q.2.1 := by
            rw [hq1_eq]; ext r; simp; ring
          rw [hqsub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc,
            ← Matrix.mul_assoc (P (net.center i)).T⁻¹,
            Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hTi_unit),
            Matrix.one_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul]
        rw [dist_eq_norm, hy_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
        have hadd := l2_norm_add_le ((P (net.center i)).J.mulVec ((-2 : ℝ) • (P (net.center i)).T.mulVec q.2.1))
          ((Jp i).mulVec q.2.2)
        have hJ_iso := (isometric_matrix_norm_le (P (net.center i)).J (P (net.center i)).hJ).1
          ((-2 : ℝ) • (P (net.center i)).T.mulVec q.2.1)
        have hJp_iso := (isometric_matrix_norm_le (Jp i) (hJp i)).1 q.2.2
        rw [l2_norm_smul, show |(-2 : ℝ)| = 2 by norm_num] at hJ_iso
        have hTq := hT_le q.2.1
        have h3 : 3 * (8 * (n : ℝ) + 6) * h ≤ 30 * b := by
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith [hR₀_bound, hR₀h_small, hb_ge1]
        have htot : net.ρ * ‖WithLp.toLp 2 ((P (net.center i)).J.mulVec ((-2 : ℝ) • (P (net.center i)).T.mulVec q.2.1) +
            (Jp i).mulVec q.2.2)‖ ≤ 30 * b * net.ρ := by
          have hnorm_le : ‖WithLp.toLp 2 ((P (net.center i)).J.mulVec ((-2 : ℝ) • (P (net.center i)).T.mulVec q.2.1) +
              (Jp i).mulVec q.2.2)‖ ≤ 3 * (8 * (n : ℝ) + 6) * h := by
            have ht2 : ‖WithLp.toLp 2 q.2.2‖ ≤ (8 * (n : ℝ) + 6) * h := htube.2
            have h2Tq : 2 * ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec q.2.1)‖ ≤ 2 * (8 * (n : ℝ) + 6) * h := by
              nlinarith [norm_nonneg (WithLp.toLp 2 q.2.1)]
            linarith
          nlinarith
        exact htot.trans_lt net.hρ_eps
      -- Term 3: `dist (F (center i)) (F x) < ε / 4`.
      have h3 : dist (F (net.center i)) (F x) < ε / 4 := by
        rw [dist_comm]; exact net.hF_osc i x hfr_x
      have htri1 := dist_triangle (st_a.U i x) (st_a.U i (net.center i)) (F x)
      have htri2 := dist_triangle (st_a.U i (net.center i)) (F (net.center i)) (F x)
      linarith
    heq6_chart := fun i Q hQ x ⟨_, hxK⟩ hxi ↦ by
      let p := (hpiece_src i Q hQ).choose
      have haff_eq : aff_i i Q =
          nullGraphAff (net.center i) (F (net.center i)) (P (net.center i)) (Jp i) net.ρ (st_a.G i p) := by
        simp only [aff_i, dif_pos hQ]; rfl
      let G_p := st_a.G i p
      let M_p := (P (net.center i)).T * G_p.B * (P (net.center i)).T
      let A_p : Matrix (Fin N) (Fin n) ℝ :=
        (P (net.center i)).J * ((1 - M_p) * (1 + M_p)⁻¹) +
          Jp i * ((G_p.Z * (P (net.center i)).T) * (1 + M_p)⁻¹)
      have hA_eq : (fun r c ↦ ((aff_i i Q).linear (EuclideanSpace.single c 1)).ofLp r) = A_p := by
        ext r c; rw [haff_eq]
        change (A_p.mulVec (EuclideanSpace.single c (1 : ℝ)).ofLp) r = A_p r c
        simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]
      rw [hA_eq]
      have h6a_c := nullGraph_to_isometry_eq6a (P (net.center i)) (Jp i) (hJp i) (hJJp i) (hJpJ i)
        G_p K_max τ₀ hK_max_pos.le hτ₀_pos.le (st_a.hG_op i p)
        (hPT (net.center i) (net.hcenter_mem i)) hτ₀_Kmax
      have hfr_x : frozenDist P (net.center i) x (net.center i) ≤ 30 * b * net.ρ :=
        haux_to_froz i x (hKΩ hxK) (by nlinarith)
      obtain ⟨M_T, hMT, hTx_inv, hJ_osc⟩ := net.hJ_osc i x hfr_x
      refine ⟨?_, ?_⟩
      · -- Eq. (6a) at `x`: `nullGraph_to_isometry_eq6a` at `center i` + `eq6a_transfer_osc` to `x`.
        have h6a_x := eq6a_transfer_osc (P (net.center i)) (P x) A_p h6a_c.1
          C_6a_raw δ_osc M_T (by dsimp only [C_6a_raw]; positivity) hδ_osc_pos.le (by linarith) hMT
          h6a_c.2 (net.hT_osc i x hfr_x).2 hTx_inv hJ_osc
        intro v
        exact (h6a_x v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
      · -- Eq. (6b) at `x` for active constraint `α`: `transport_constraint_to_center` + `nullGraph_to_isometry_eq6b` + `eq6b_transfer_osc`.
        intro α hxdom
        have hα_act : α ∈ net.activeC i := net.hactiveC_mem i α x hxK (by linarith) hxdom
        let C_y := constr α (net.sampleC i α)
        let C_c := (htrans_constr i α hα_act).choose
        have hCc_L : C_c.L = C_y.L := (htrans_constr i α hα_act).choose_spec.1
        have hCc_V : C_c.V = C_y.V := (htrans_constr i α hα_act).choose_spec.2.1
        have hCc_γ : C_c.γ = 2 * C_y.γ + 2 * δ_osc := (htrans_constr i α hα_act).choose_spec.2.2.1
        have hHyHcinv := (htrans_constr i α hα_act).choose_spec.2.2.2.1
        have hHcinvHy := (htrans_constr i α hα_act).choose_spec.2.2.2.2
        have hCy_γ : C_y.γ ≤ γ₀ := hγ α (net.sampleC i α) (net.hsampleC_mem i α hα_act).1
        have hCc_γ_le : C_c.γ ≤ γ_bnd := by
          have h1 : δ_osc ≤ γ_bnd / 4 := (min_le_right _ _).trans (min_le_left _ _)
          dsimp only [γ₀] at hCy_γ; linarith
        have hdet_Cc : δ_min / 2 <
            |(1 - (1 + (1 / 2 : ℝ) • (C_c.H⁻¹ * (1 - C_c.Vᵀ * (P (net.center i)).J * C_c.L) * C_c.H⁻¹ -
              (C_c.H⁻¹ * (1 - C_c.Vᵀ * (P (net.center i)).J * C_c.L) * C_c.H⁻¹)ᵀ))⁻¹ +
              (2 : ℝ) • ((((P (net.center i)).T * C_c.L * C_c.H⁻¹)ᵀ * G_p.B *
                ((P (net.center i)).T * C_c.L * C_c.H⁻¹)) *
                (1 + (1 / 2 : ℝ) • (C_c.H⁻¹ * (1 - C_c.Vᵀ * (P (net.center i)).J * C_c.L) * C_c.H⁻¹ -
                  (C_c.H⁻¹ * (1 - C_c.Vᵀ * (P (net.center i)).J * C_c.L) * C_c.H⁻¹)ᵀ))⁻¹)).det| := by
          rw [← hpad_det_eq i α hα_act G_p.B]
          have hge := st_a.hG_det i p (slotOf i ⟨α, hα_act⟩)
          have hδ_pos' : 0 < δ_seq a := hδ_min_pos
          dsimp only [δ_min]; linarith
        have hCinv_le : (rankC α : ℝ) * (Nat.factorial (rankC α) : ℝ) * (2 + 2 * K_max + 1) ^ rankC α / (δ_min / 2) ≤
            2 * Cinv_max := by
          have hj_le : rankC α ≤ n := (hrank α).2
          have h1 : (rankC α : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj_le
          have h2 : (Nat.factorial (rankC α) : ℝ) ≤ (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_le hj_le
          have h3 : (2 + 2 * K_max + 1) ^ rankC α ≤ (2 + 2 * K_max + 1) ^ n :=
            pow_le_pow_right₀ (by linarith) hj_le
          have hnum : (rankC α : ℝ) * (Nat.factorial (rankC α) : ℝ) * (2 + 2 * K_max + 1) ^ rankC α ≤
              (n : ℝ) * (Nat.factorial n : ℝ) * (2 + 2 * K_max + 1) ^ n := by
            refine mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity)
          dsimp only [Cinv_max]
          rw [div_div_eq_mul_div, show (2 : ℝ) * ((n : ℝ) * (Nat.factorial n : ℝ) * (2 + 2 * K_max + 1) ^ n / δ_min) =
            (n : ℝ) * (Nat.factorial n : ℝ) * (2 + 2 * K_max + 1) ^ n * 2 / δ_min by ring]
          exact div_le_div_of_nonneg_right (by linarith) hδ_min_pos.le
        have hsmall_err :
            ((1 / 2 : ℝ) * γ_bnd ^ 2 + 4 * K_max ^ 2 * τ₀ ^ 2 + γ_bnd * (4 * τ₀ * K_max + 4 * Real.sqrt K_max)) *
              ((rankC α : ℝ) * (Nat.factorial (rankC α) : ℝ) * (2 + 2 * K_max + 1) ^ rankC α / (δ_min / 2)) ≤ 1 / 2 := by
          have hγ_le1 : γ_bnd ≤ 1 / 8 := min_le_left _ _
          have hγ_le2 : γ_bnd * (16 * (4 * K_max + 4 * Real.sqrt K_max + 1) * (Cinv_max + 1)) ≤ 1 :=
            (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
          have hterm1 : (1 / 2 : ℝ) * γ_bnd ^ 2 * (2 * Cinv_max) ≤ 1 / 8 := by nlinarith [Real.sqrt_nonneg K_max]
          have hterm2 : 4 * K_max ^ 2 * τ₀ ^ 2 * (2 * Cinv_max) ≤ 1 / 4 := by linarith [hτ₀_err]
          have hterm3 : γ_bnd * (4 * τ₀ * K_max + 4 * Real.sqrt K_max) * (2 * Cinv_max) ≤ 1 / 8 := by
            have hle : 4 * τ₀ * K_max + 4 * Real.sqrt K_max ≤ 4 * K_max + 4 * Real.sqrt K_max + 1 := by nlinarith
            have h1 := mul_le_mul_of_nonneg_left hle hγ_bnd_pos.le
            have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * Cinv_max)
            nlinarith [Real.sqrt_nonneg K_max]
          have hbase : 0 ≤ (1 / 2 : ℝ) * γ_bnd ^ 2 + 4 * K_max ^ 2 * τ₀ ^ 2 +
              γ_bnd * (4 * τ₀ * K_max + 4 * Real.sqrt K_max) := by positivity
          exact (mul_le_mul_of_nonneg_left hCinv_le hbase).trans (by linarith)
        have h6b_c := nullGraph_to_isometry_eq6b (P (net.center i)) (Jp i) (hJp i) (hJJp i) (hJpJ i)
          G_p C_c K_max τ₀ γ_bnd (δ_min / 2) hK_max_pos.le hτ₀_pos.le hγ_bnd_pos.le (half_pos hδ_min_pos)
          (st_a.hG_op i p) (hPT (net.center i) (net.hcenter_mem i)) hCc_γ_le hτ₀_Kmax hdet_Cc hsmall_err
        -- Convert `C_c` bound to `C_y` bound (`C_c.L = C_y.L, C_c.V = C_y.V`, `‖H_y H_c⁻¹‖ ≤ 2`, `‖H_c⁻¹ H_y‖ ≤ 2`).
        have hDy_unit : IsUnit (1 - C_y.Vᵀ * A_p * C_y.L) := by rw [← hCc_V, ← hCc_L]; exact h6b_c.1
        have hDy_bound : ∀ v : Fin (rankC α) → ℝ,
            dotProduct ((C_y.H * (1 - C_y.Vᵀ * A_p * C_y.L)⁻¹ * C_y.H).mulVec v)
              ((C_y.H * (1 - C_y.Vᵀ * A_p * C_y.L)⁻¹ * C_y.H).mulVec v) ≤
              (16 * Cinv_max) ^ 2 * dotProduct v v := by
          intro v
          have hCc_unit : IsUnit C_c.H := by
            rw [← Matrix.mulVec_injective_iff_isUnit]
            intro u w huw; by_contra hne
            have hpos := C_c.hH_pos (u - w) (sub_ne_zero.mpr hne)
            rw [Matrix.mulVec_sub, huw, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
          have hCc_det := (Matrix.isUnit_iff_isUnit_det _).mp hCc_unit
          have hsplit : (C_y.H * (1 - C_y.Vᵀ * A_p * C_y.L)⁻¹ * C_y.H).mulVec v =
              (C_y.H * C_c.H⁻¹).mulVec ((C_c.H * (1 - C_c.Vᵀ * A_p * C_c.L)⁻¹ * C_c.H).mulVec ((C_c.H⁻¹ * C_y.H).mulVec v)) := by
            rw [hCc_V, hCc_L, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
            congr 1
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc C_c.H⁻¹ C_c.H, Matrix.nonsing_inv_mul _ hCc_det, Matrix.one_mul]
            rw [← Matrix.mul_assoc C_c.H C_c.H⁻¹, Matrix.mul_nonsing_inv _ hCc_det, Matrix.one_mul]
          have hnorm_sq : ∀ {d : ℕ} (w : Fin d → ℝ), dotProduct w w = ‖WithLp.toLp 2 w‖ ^ 2 := fun w ↦ by
            rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
          rw [hsplit, hnorm_sq, hnorm_sq]
          have h1 := hHyHcinv ((C_c.H * (1 - C_c.Vᵀ * A_p * C_c.L)⁻¹ * C_c.H).mulVec ((C_c.H⁻¹ * C_y.H).mulVec v))
          have h2 : ‖WithLp.toLp 2 ((C_c.H * (1 - C_c.Vᵀ * A_p * C_c.L)⁻¹ * C_c.H).mulVec ((C_c.H⁻¹ * C_y.H).mulVec v))‖ ≤
              (2 * (2 * Cinv_max)) * ‖WithLp.toLp 2 ((C_c.H⁻¹ * C_y.H).mulVec v)‖ := by
            have hsq := h6b_c.2 ((C_c.H⁻¹ * C_y.H).mulVec v)
            rw [hnorm_sq, hnorm_sq] at hsq
            have hle' : (2 * ((rankC α : ℝ) * (Nat.factorial (rankC α) : ℝ) * (2 + 2 * K_max + 1) ^ rankC α / (δ_min / 2))) ^ 2 ≤
                (2 * (2 * Cinv_max)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
            have hsq2 : ‖WithLp.toLp 2 ((C_c.H * (1 - C_c.Vᵀ * A_p * C_c.L)⁻¹ * C_c.H).mulVec ((C_c.H⁻¹ * C_y.H).mulVec v))‖ ^ 2 ≤
                ((2 * (2 * Cinv_max)) * ‖WithLp.toLp 2 ((C_c.H⁻¹ * C_y.H).mulVec v)‖) ^ 2 := by
              rw [mul_pow]; exact hsq.trans (mul_le_mul_of_nonneg_right hle' (sq_nonneg _))
            have hnn_rhs : 0 ≤ (2 * (2 * Cinv_max)) * ‖WithLp.toLp 2 ((C_c.H⁻¹ * C_y.H).mulVec v)‖ :=
              mul_nonneg (by positivity) (norm_nonneg _)
            nlinarith [norm_nonneg (WithLp.toLp 2 ((C_c.H * (1 - C_c.Vᵀ * A_p * C_c.L)⁻¹ * C_c.H).mulVec ((C_c.H⁻¹ * C_y.H).mulVec v)))]
          have h3 := hHcinvHy v
          have hcomb : ‖WithLp.toLp 2 ((C_y.H * C_c.H⁻¹).mulVec ((C_c.H * (1 - C_c.Vᵀ * A_p * C_c.L)⁻¹ * C_c.H).mulVec ((C_c.H⁻¹ * C_y.H).mulVec v)))‖ ≤
              (16 * Cinv_max) * ‖WithLp.toLp 2 v‖ := by
            dsimp only [C_y, C_c] at h1 h2 h3 ⊢
            nlinarith [norm_nonneg (WithLp.toLp 2 v), hCinv_max_pos]
          have hsq3 := pow_le_pow_left₀ (norm_nonneg _) hcomb 2
          rwa [mul_pow] at hsq3
        obtain ⟨M_H, hMH, hHy_inv, hH_osc, hV_osc, hL_osc⟩ := net.hconstr_osc i α hα_act x hxK (by linarith [hρ_pos]) hxdom
        have h6b_x := eq6b_transfer_osc C_y (constr α x) A_p h6a_c.1 (16 * Cinv_max) M_H δ_osc
          (by positivity) hMH hδ_osc_pos.le (by linarith) hδ_osc_6b
          hDy_unit hDy_bound hHy_inv hH_osc hV_osc hL_osc
        refine ⟨h6b_x.1, fun v ↦ (h6b_x.2 v).trans ?_⟩
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
        have hle : 4 * (16 * Cinv_max) ≤ C_mid := by
          have : 64 * Cinv_max ≤ C_mid := le_max_right _ _
          linarith
        exact pow_le_pow_left₀ (by positivity) hle 2
  }⟩

/-- **Step 8.5 (§3, p. 10, "Совпадение карт")**: Glue coinciding overlap maps `U_chart i`
on the `1.5 ρ` balls (which cover `K`) into a global `ContinuousOn U K` piecewise-isometric
PL map and transfer Eq. (7) + Eq. (10) + Eq. (11) bounds to Eq. (6).
Proved in full with ZERO `sorry`s! -/
theorem step8_5_glue_and_transfer_eq6 (n N m a : ℕ) (b h C_mid : ℝ) (hC_mid : 0 < C_mid) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K Ω : Set (EuclideanSpace ℝ (Fin n))),
        IsCompact K → IsOpen Ω → K ⊆ Ω →
        ∀ (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)), ContDiffOn ℝ 2 F Ω →
        ∀ (P : EuclideanSpace ℝ (Fin n) → PolarData n N),
          (∀ x ∈ Ω, ∀ v : Fin n → ℝ,
            (fderiv ℝ F x (WithLp.toLp 2 v)).ofLp = ((P x).J * (P x).S).mulVec v) →
        ∀ (numC : ℕ) (rankC : Fin numC → ℕ)
          (domC : Fin numC → Set (EuclideanSpace ℝ (Fin n)))
          (constr : (α : Fin numC) → (x : EuclideanSpace ℝ (Fin n)) → ConstraintData (P x) (rankC α)),
          (∀ α, IsClosed (domC α)) →
          (∀ α, ContinuousOn (fun x ↦ (constr α x).L) (domC α) ∧
            ContinuousOn (fun x ↦ (constr α x).V) (domC α)) →
          (∀ α, 1 ≤ rankC α ∧ rankC α ≤ n) →
          (∀ x ∈ Ω, Set.ncard {α : Fin numC | x ∈ domC α} ≤ m) →
        ∀ (ε : ℝ), 0 < ε → ∀ (δ_osc : ℝ),
        ∀ (net : ChartNetData n N m a b h K Ω F P numC rankC domC constr ε δ_osc),
        ∀ (maps : ChartMapsData n N m a b h C_mid K Ω F P numC rankC domC constr ε δ_osc net),
          ∃ (U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)),
            ∃ (pieces : Finset (Set (EuclideanSpace ℝ (Fin n)))),
            ∃ (aff : Set (EuclideanSpace ℝ (Fin n)) →
              (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N))),
            ContinuousOn U K ∧
            K ⊆ ⋃ Q ∈ pieces, Q ∧
            (∀ Q ∈ pieces, IsClosed Q ∧ Convex ℝ Q ∧
              Isometry (aff Q) ∧ ∀ x ∈ Q, U x = aff Q x) ∧
            (∀ x ∈ K, dist (U x) (F x) < ε) ∧
            (∀ Q ∈ pieces, ∀ x ∈ Q ∩ K,
              let A : Matrix (Fin N) (Fin n) ℝ :=
                fun r c ↦ ((aff Q).linear (EuclideanSpace.single c 1)).ofLp r
              (∀ v : Fin n → ℝ,
                Real.sqrt (dotProduct (((A - (P x).J) * (P x).T⁻¹).mulVec v)
                  (((A - (P x).J) * (P x).T⁻¹).mulVec v)) +
                Real.sqrt (dotProduct (((P x).T⁻¹ * (1 - (P x).Jᵀ * A) * (P x).T⁻¹).mulVec v)
                  (((P x).T⁻¹ * (1 - (P x).Jᵀ * A) * (P x).T⁻¹).mulVec v)) ≤
                  C * Real.sqrt (dotProduct v v)) ∧
              ∀ α : Fin numC, x ∈ domC α →
                let D := 1 - (constr α x).Vᵀ * A * (constr α x).L
                IsUnit D ∧
                ∀ v : Fin (rankC α) → ℝ,
                  dotProduct (((constr α x).H * D⁻¹ * (constr α x).H).mulVec v)
                    (((constr α x).H * D⁻¹ * (constr α x).H).mulVec v) ≤
                    C ^ 2 * dotProduct v v) := by
  classical
  refine ⟨C_mid, hC_mid, fun K Ω hK hΩ hKΩ F _hF P _hPF numC rankC domC constr
      _hdom _hcc _hrank _hm ε _hε _δ_osc net maps ↦ ?_⟩
  -- Glued global map `U`: agrees with `maps.U_chart i` on every `1.5 * net.ρ`-ball inside `Ω`.
  let U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N) := fun x ↦
    if hx : x ∈ Ω ∧ ∃ i : net.ι, auxDist P Ω x (net.center i) ≤ 1.5 * net.ρ then
      maps.U_chart hx.2.choose x
    else F x
  have hU_eq : ∀ i : net.ι, ∀ x ∈ Ω,
      auxDist P Ω x (net.center i) ≤ 1.5 * net.ρ → U x = maps.U_chart i x := by
    intro i x hxΩ hxi
    have hex : x ∈ Ω ∧ ∃ j : net.ι, auxDist P Ω x (net.center j) ≤ 1.5 * net.ρ := ⟨hxΩ, i, hxi⟩
    simp only [U, dif_pos hex]
    exact maps.hcoincide hex.2.choose i x hxΩ hex.2.choose_spec hxi
  -- For each `p ∈ K`, pick a chart `i_p` covering `p` within `net.ρ` and a closed Euclidean ball
  -- `Metric.closedBall p r_p ⊆ Ω` sitting inside `{x ∈ Ω | auxDist P Ω x (net.center i_p) ≤ 1.5 * net.ρ}`.
  have hlocal : ∀ p ∈ K, ∃ (i : net.ι) (r : ℝ), 0 < r ∧
      ∀ x ∈ Metric.closedBall p r, x ∈ Ω ∧ auxDist P Ω x (net.center i) ≤ 1.5 * net.ρ := by
    intro p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (net.hcover hp)
    obtain ⟨r₁, hr₁, hball₁⟩ := net.hball_open p hp i hi
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hΩ p (hKΩ hp)
    refine ⟨i, min r₁ (r₂ / 2), lt_min hr₁ (half_pos hr₂), fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall] at hx
    exact ⟨hball₂ (Metric.mem_ball.mpr (lt_of_le_of_lt (hx.trans (min_le_right _ _)) (half_lt_self hr₂))),
      hball₁ x (Metric.mem_closedBall.mpr (hx.trans (min_le_left _ _)))⟩
  -- Finite open subcover of compact `K` by `Metric.ball p r_p`.
  let rOf : EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦
    if hp : p ∈ K then (hlocal p hp).choose_spec.choose else 1
  have hrOf_pos : ∀ p, 0 < rOf p := fun p ↦ by
    dsimp only [rOf]; split_ifs with hp
    · exact (hlocal p hp).choose_spec.choose_spec.1
    · exact zero_lt_one
  obtain ⟨F_p_set, hF_p_sub_set, hF_p_fin, hF_p_cov_set⟩ := hK.elim_finite_subcover_image
    (c := fun p ↦ Metric.ball p (rOf p))
    (fun _ _ ↦ Metric.isOpen_ball)
    (fun p hp ↦ Set.mem_biUnion hp (Metric.mem_ball_self (hrOf_pos p)))
  let F_p : Finset (EuclideanSpace ℝ (Fin n)) := hF_p_fin.toFinset
  have hF_p_sub : ∀ p ∈ F_p, p ∈ K := fun p hp ↦ hF_p_sub_set (hF_p_fin.mem_toFinset.mp hp)
  have hF_p_cov : K ⊆ ⋃ p ∈ F_p, Metric.ball p (rOf p) := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp (hF_p_cov_set hx)
    exact Set.mem_biUnion (hF_p_fin.mem_toFinset.mpr hp) hxp
  -- For each `p ∈ F_p`, record its chart `i_p` and ball containment.
  have hFp_spec : ∀ p ∈ F_p, ∃ i : net.ι,
      ∀ x ∈ Metric.closedBall p (rOf p), x ∈ Ω ∧ auxDist P Ω x (net.center i) ≤ 1.5 * net.ρ := by
    intro p hp
    have hpK : p ∈ K := hF_p_sub p hp
    refine ⟨(hlocal p hpK).choose, ?_⟩
    simpa only [rOf, dif_pos hpK] using (hlocal p hpK).choose_spec.choose_spec.2
  let iOf : {p // p ∈ F_p} → net.ι := fun p ↦ (hFp_spec p.1 p.2).choose
  have hiOf_ball : ∀ p : {p // p ∈ F_p}, ∀ x ∈ Metric.closedBall p.1 (rOf p.1),
      x ∈ Ω ∧ auxDist P Ω x (net.center (iOf p)) ≤ 1.5 * net.ρ := fun p ↦ (hFp_spec p.1 p.2).choose_spec
  -- Build the finite refined convex closed cover `pieces` by intersecting each chart's pieces
  -- with the closed Euclidean ball `Metric.closedBall p.1 (rOf p.1)`.
  let pieces : Finset (Set (EuclideanSpace ℝ (Fin n))) :=
    F_p.attach.biUnion fun p ↦
      (maps.pieces_chart (iOf p)).image fun Q ↦ Q ∩ Metric.closedBall p.1 (rOf p.1)
  have hpiece_src : ∀ R ∈ pieces,
      ∃ (p : {p // p ∈ F_p}) (Q : Set (EuclideanSpace ℝ (Fin n))),
        Q ∈ maps.pieces_chart (iOf p) ∧ R = Q ∩ Metric.closedBall p.1 (rOf p.1) := by
    intro R hR
    rw [Finset.mem_biUnion] at hR
    obtain ⟨p, _, hR'⟩ := hR
    rw [Finset.mem_image] at hR'
    obtain ⟨Q, hQ, rfl⟩ := hR'
    exact ⟨p, Q, hQ, rfl⟩
  let aff : Set (EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N)) := fun R ↦
    if hR : R ∈ pieces then
      maps.aff_chart (iOf (hpiece_src R hR).choose) (hpiece_src R hR).choose_spec.choose
    else AffineMap.const ℝ _ 0
  refine ⟨U, pieces, aff, ?_, ?_, ?_, ?_, ?_⟩
  · -- `ContinuousOn U K`: locally agrees with `maps.U_chart (iOf p)` on `Metric.ball p (rOf p)`.
    intro x hx
    obtain ⟨p, hpF, hxp⟩ := Set.mem_iUnion₂.mp (hF_p_cov hx)
    have hball_sub : Metric.ball p (rOf p) ⊆ {y ∈ Ω | auxDist P Ω y (net.center (iOf ⟨p, hpF⟩)) ≤ 1.5 * net.ρ} :=
      fun y hy ↦ hiOf_ball ⟨p, hpF⟩ y (Metric.ball_subset_closedBall hy)
    have hcont_at : ContinuousAt (maps.U_chart (iOf ⟨p, hpF⟩)) x :=
      (maps.hcont_chart (iOf ⟨p, hpF⟩)).continuousAt
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hxp) hball_sub)
    have hEq : U =ᶠ[nhds x] maps.U_chart (iOf ⟨p, hpF⟩) :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hxp) fun y hy ↦
        hU_eq (iOf ⟨p, hpF⟩) y (hball_sub hy).1 (hball_sub hy).2
    exact (hcont_at.congr hEq.symm).continuousWithinAt
  · -- `K ⊆ ⋃ R ∈ pieces, R`
    intro x hx
    obtain ⟨p, hpF, hxp⟩ := Set.mem_iUnion₂.mp (hF_p_cov hx)
    have hxcb : x ∈ Metric.closedBall p (rOf p) := Metric.ball_subset_closedBall hxp
    have haux := hiOf_ball ⟨p, hpF⟩ x hxcb
    obtain ⟨Q, hQ, hxQ⟩ := Set.mem_iUnion₂.mp (maps.hcover_chart (iOf ⟨p, hpF⟩) haux)
    refine Set.mem_biUnion (show Q ∩ Metric.closedBall p (rOf p) ∈ pieces from ?_) ⟨hxQ, hxcb⟩
    rw [Finset.mem_biUnion]
    exact ⟨⟨p, hpF⟩, Finset.mem_attach _ _, Finset.mem_image.mpr ⟨Q, hQ, rfl⟩⟩
  · -- Piece geometry & exact agreement `U x = aff R x` on `R ∈ pieces`.
    intro R hR
    let p := (hpiece_src R hR).choose
    let Q := (hpiece_src R hR).choose_spec.choose
    have hQ : Q ∈ maps.pieces_chart (iOf p) := (hpiece_src R hR).choose_spec.choose_spec.1
    have hReq : R = Q ∩ Metric.closedBall p.1 (rOf p.1) := (hpiece_src R hR).choose_spec.choose_spec.2
    have hp_geom := maps.hpiece_chart (iOf p) Q hQ
    have haff_eq : aff R = maps.aff_chart (iOf p) Q := by simp only [aff, dif_pos hR]; rfl
    rw [haff_eq]
    refine ⟨?_, ?_, hp_geom.2.2.1, fun x hxR ↦ ?_⟩
    · rw [hReq]; exact hp_geom.1.inter Metric.isClosed_closedBall
    · rw [hReq]; exact hp_geom.2.1.inter (convex_closedBall p.1 (rOf p.1))
    · rw [hReq] at hxR
      rw [hU_eq (iOf p) x (hiOf_ball p x hxR.2).1 (hiOf_ball p x hxR.2).2]
      exact hp_geom.2.2.2 x hxR.1
  · -- Uniform `ε`-approximation on `K`.
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (net.hcover hx)
    have hi' : auxDist P Ω x (net.center i) ≤ net.ρ := hi
    have hle : auxDist P Ω x (net.center i) ≤ 1.5 * net.ρ := by linarith [net.hρ_pos]
    rw [hU_eq i x (hKΩ hx) hle]
    exact maps.happrox_chart i x hx hle
  · -- Eq. (6) bounds transferred directly from `maps.heq6_chart`.
    intro R hR x ⟨hxR, hxK⟩
    let p := (hpiece_src R hR).choose
    let Q := (hpiece_src R hR).choose_spec.choose
    have hQ : Q ∈ maps.pieces_chart (iOf p) := (hpiece_src R hR).choose_spec.choose_spec.1
    have hReq : R = Q ∩ Metric.closedBall p.1 (rOf p.1) := (hpiece_src R hR).choose_spec.choose_spec.2
    have haff_eq : aff R = maps.aff_chart (iOf p) Q := by simp only [aff, dif_pos hR]; rfl
    rw [hReq] at hxR
    have haux : auxDist P Ω x (net.center (iOf p)) ≤ 1.5 * net.ρ := (hiOf_ball p x hxR.2).2
    have heq6 := maps.heq6_chart (iOf p) Q hQ x ⟨hxR.1, hxK⟩ haux
    simpa only [haff_eq] using heq6

end ChartNetGluingSteps

section Lemma1Main

/-- Routine chart-net assembly step for §3 (pp. 9–10): given the dimension-and-`m`-only
Eq. (11) reserve `δ₁ > 0`, coloring parameters `(a, a', h)` satisfying Eq. (14)
(`4 * a * a' * R₀ * h < 1 / 4`), and smooth immersion data `(K, Ω, F, P, constr)` with
`‖T‖ ≤ τ₀` and `γ ≤ γ₀`, choose the chart scale `ρ > 0` small enough to cover `K` by a
maximal `ρ`-separated net of charts, build local sawtooth folds (`sawtooth_graph_projection_bijective`,
`sawtooth_eq9_bound`), run `a` rounds of colored mark corrections (`uniform_mark_selection`,
`correction_locality_radius`), glue coinciding overlap maps (`barycentric_coincidence`), and
transfer Eq. (7) + Eq. (10) to the derivative/constraint bounds of Eq. (6). -/
theorem chart_net_gluing_step (n N m : ℕ) (hcodim : n < N)
    (δ₁ R₀ : ℝ) (hδ₁ : 0 < δ₁) (hR₀ : 0 < R₀) (hR₀_bound : 80 * (n : ℝ) + 62 ≤ R₀)
    (a a' : ℕ) (h : ℝ)
    (ha_bound : chartColorBound n (max 1 (10 * Real.sqrt (n : ℝ))) ≤ a)
    (ha'_bound : markColorBound n R₀ ≤ a')
    (ha : 0 < a) (ha' : 0 < a') (hh : 0 < h)
    (heq14 : 4 * (a : ℝ) * (a' : ℝ) * R₀ * h < 1 / 4) :
    ∃ τ₀ : ℝ, ∃ γ₀ : ℝ, ∃ C : ℝ, 0 < τ₀ ∧ 0 < γ₀ ∧ 0 < C ∧
      (∀ (K : Set (EuclideanSpace ℝ (Fin n))) (Ω : Set (EuclideanSpace ℝ (Fin n))),
        IsCompact K → IsOpen Ω → K ⊆ Ω →
        ∀ (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)), ContDiffOn ℝ 2 F Ω →
        ∀ (P : EuclideanSpace ℝ (Fin n) → PolarData n N),
          (∀ x ∈ Ω, ∀ v : Fin n → ℝ,
            (fderiv ℝ F x (WithLp.toLp 2 v)).ofLp = ((P x).J * (P x).S).mulVec v) →
          (∀ x ∈ Ω, ∀ v : Fin n → ℝ,
            dotProduct ((P x).T.mulVec v) ((P x).T.mulVec v) ≤ τ₀ ^ 2 * dotProduct v v) →
        ∀ (numC : ℕ) (rankC : Fin numC → ℕ)
          (domC : Fin numC → Set (EuclideanSpace ℝ (Fin n)))
          (constr : (α : Fin numC) → (x : EuclideanSpace ℝ (Fin n)) → ConstraintData (P x) (rankC α)),
          (∀ α, IsClosed (domC α)) →
          (∀ α, ContinuousOn (fun x ↦ (constr α x).L) (domC α) ∧
            ContinuousOn (fun x ↦ (constr α x).V) (domC α)) →
          (∀ α, 1 ≤ rankC α ∧ rankC α ≤ n) →
          (∀ x ∈ Ω, Set.ncard {α : Fin numC | x ∈ domC α} ≤ m) →
          (∀ α x, x ∈ domC α → (constr α x).γ ≤ γ₀) →
        ∀ {ε : ℝ}, 0 < ε →
          ∃ (U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)),
            ∃ (pieces : Finset (Set (EuclideanSpace ℝ (Fin n)))),
            ∃ (aff : Set (EuclideanSpace ℝ (Fin n)) →
              (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N))),
            ContinuousOn U K ∧
            K ⊆ ⋃ Q ∈ pieces, Q ∧
            (∀ Q ∈ pieces, IsClosed Q ∧ Convex ℝ Q ∧
              Isometry (aff Q) ∧ ∀ x ∈ Q, U x = aff Q x) ∧
            (∀ x ∈ K, dist (U x) (F x) < ε) ∧
            (∀ Q ∈ pieces, ∀ x ∈ Q ∩ K,
              let A : Matrix (Fin N) (Fin n) ℝ :=
                fun r c ↦ ((aff Q).linear (EuclideanSpace.single c 1)).ofLp r
              (∀ v : Fin n → ℝ,
                Real.sqrt (dotProduct (((A - (P x).J) * (P x).T⁻¹).mulVec v)
                  (((A - (P x).J) * (P x).T⁻¹).mulVec v)) +
                Real.sqrt (dotProduct (((P x).T⁻¹ * (1 - (P x).Jᵀ * A) * (P x).T⁻¹).mulVec v)
                  (((P x).T⁻¹ * (1 - (P x).Jᵀ * A) * (P x).T⁻¹).mulVec v)) ≤
                  C * Real.sqrt (dotProduct v v)) ∧
              ∀ α : Fin numC, x ∈ domC α →
                let D := 1 - (constr α x).Vᵀ * A * (constr α x).L
                IsUnit D ∧
                ∀ v : Fin (rankC α) → ℝ,
                  dotProduct (((constr α x).H * D⁻¹ * (constr α x).H).mulVec v)
                    (((constr α x).H * D⁻¹ * (constr α x).H).mulVec v) ≤
                    C ^ 2 * dotProduct v v)) := by
  let b : ℝ := max 1 (10 * Real.sqrt (n : ℝ))
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨marks⟩ := step8_3_sawtooth_polytopes_and_marks n N hcodim a' R₀ h ha'_bound ha' hR₀ hh
  obtain ⟨τ₀, γ₀, C_mid, δ_osc, hτ₀, hγ₀, hC_mid, hδ_osc, hrounds⟩ :=
    step8_4_colored_correction_rounds n N m hcodim δ₁ R₀ hδ₁ hR₀ hR₀_bound a a' h ha ha' hh heq14
      b hb (le_max_left _ _) (le_max_right _ _) marks
  obtain ⟨C, hC, hglue⟩ := step8_5_glue_and_transfer_eq6 n N m a b h C_mid hC_mid
  refine ⟨τ₀, γ₀, C, hτ₀, hγ₀, hC, fun K Ω hK hΩ hKΩ F hF P hPF hPT numC rankC domC constr
      hdom_closed hconstr_cont hrank hm hγ {ε} hε ↦ ?_⟩
  obtain ⟨hT_cont, K₁, l_min, l_max, hK₁_comp, hK_int, hK₁_sub, hl_min, hl_le, hstretch, hcomp⟩ :=
    step8_1_auxiliary_finsler_comparison K Ω hK hΩ hKΩ F hF P hPF τ₀ hτ₀.le hPT
  obtain ⟨net⟩ :=
    step8_2_chart_net_and_transitions n N m K Ω hK hΩ hKΩ F hF P hPF numC rankC domC constr
      hdom_closed hconstr_cont hrank hm b hb a h ha_bound ha hh hT_cont K₁ l_min l_max
      hK₁_comp hK_int hK₁_sub hl_min hl_le hstretch hcomp ε hε δ_osc hδ_osc
  obtain ⟨maps⟩ :=
    hrounds K Ω hK hΩ hKΩ F hF P hPF hPT numC rankC domC constr
      hdom_closed hconstr_cont hrank hm hγ ε hε net
  exact hglue K Ω hK hΩ hKΩ F hF P hPF numC rankC domC constr
    hdom_closed hconstr_cont hrank hm ε hε δ_osc net maps

/-- **Lemma 1** (§2, p. 5, Eqs. (4)–(6) of `PL-joint-reviewed.tex`):
Let `F : 𝔼 n → 𝔼 N` (`n < N`) be a smooth strictly short immersion on a neighborhood `Ω`
of a compact set `K ⊆ 𝔼 n`, with polar decomposition `P(x) : PolarData n N` (Eq. (4))
and finitely many continuous local constraints `(L_α, V_α)` (`1 ≤ j_α ≤ n`) with at most
`m` active near each point and `‖(V_α - J L_α) H_α⁻¹‖ ≤ γ` (Eq. (5)).

There exist thresholds `τ₀(n, N, m) > 0`, `γ₀(n, N, m) > 0`, and a constant `C(n, N, m) > 0`
depending ONLY on `(n, N, m)` such that whenever `sup_{x ∈ Ω} ‖T(x)‖ ≤ τ₀` and `γ ≤ γ₀`,
for every `ε > 0` there exists a finite piecewise-isometric PL map `U : 𝔼 n → 𝔼 N` on a
neighborhood of `K` with `sup_{x ∈ K} ‖U x - F x‖ < ε` and satisfying the derivative and
constraint-invertibility bounds of Eq. (6) on every affine piece meeting a constraint.
Proved with zero `sorry` in body by assembling `SlopeInvertibility.eq11_uniform_invertibility`,
`greedy_coloring_charts_and_marks` (Eq. (14)), and `chart_net_gluing_step`. -/
theorem lemma1_flat_with_constraints (n N m : ℕ) (hcodim : n < N) :
    ∃ τ₀ : ℝ, ∃ γ₀ : ℝ, ∃ C : ℝ, 0 < τ₀ ∧ 0 < γ₀ ∧ 0 < C ∧
      (∀ (K : Set (EuclideanSpace ℝ (Fin n))) (Ω : Set (EuclideanSpace ℝ (Fin n))),
        IsCompact K → IsOpen Ω → K ⊆ Ω →
        ∀ (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)), ContDiffOn ℝ 2 F Ω →
        ∀ (P : EuclideanSpace ℝ (Fin n) → PolarData n N),
          (∀ x ∈ Ω, ∀ v : Fin n → ℝ,
            (fderiv ℝ F x (WithLp.toLp 2 v)).ofLp = ((P x).J * (P x).S).mulVec v) →
          (∀ x ∈ Ω, ∀ v : Fin n → ℝ,
            dotProduct ((P x).T.mulVec v) ((P x).T.mulVec v) ≤ τ₀ ^ 2 * dotProduct v v) →
        ∀ (numC : ℕ) (rankC : Fin numC → ℕ)
          (domC : Fin numC → Set (EuclideanSpace ℝ (Fin n)))
          (constr : (α : Fin numC) → (x : EuclideanSpace ℝ (Fin n)) → ConstraintData (P x) (rankC α)),
          (∀ α, IsClosed (domC α)) →
          (∀ α, ContinuousOn (fun x ↦ (constr α x).L) (domC α) ∧
            ContinuousOn (fun x ↦ (constr α x).V) (domC α)) →
          (∀ α, 1 ≤ rankC α ∧ rankC α ≤ n) →
          (∀ x ∈ Ω, Set.ncard {α : Fin numC | x ∈ domC α} ≤ m) →
          (∀ α x, x ∈ domC α → (constr α x).γ ≤ γ₀) →
        ∀ {ε : ℝ}, 0 < ε →
          ∃ (U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)),
            ∃ (pieces : Finset (Set (EuclideanSpace ℝ (Fin n)))),
            ∃ (aff : Set (EuclideanSpace ℝ (Fin n)) →
              (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N))),
            ContinuousOn U K ∧
            K ⊆ ⋃ Q ∈ pieces, Q ∧
            (∀ Q ∈ pieces, IsClosed Q ∧ Convex ℝ Q ∧
              Isometry (aff Q) ∧ ∀ x ∈ Q, U x = aff Q x) ∧
            (∀ x ∈ K, dist (U x) (F x) < ε) ∧
            (∀ Q ∈ pieces, ∀ x ∈ Q ∩ K,
              let A : Matrix (Fin N) (Fin n) ℝ :=
                fun r c ↦ ((aff Q).linear (EuclideanSpace.single c 1)).ofLp r
              -- First bound of Eq. (6): `‖(A - J) T⁻¹‖ + ‖T⁻¹ (I - Jᵀ A) T⁻¹‖ ≤ C`
              (∀ v : Fin n → ℝ,
                Real.sqrt (dotProduct (((A - (P x).J) * (P x).T⁻¹).mulVec v)
                  (((A - (P x).J) * (P x).T⁻¹).mulVec v)) +
                Real.sqrt (dotProduct (((P x).T⁻¹ * (1 - (P x).Jᵀ * A) * (P x).T⁻¹).mulVec v)
                  (((P x).T⁻¹ * (1 - (P x).Jᵀ * A) * (P x).T⁻¹).mulVec v)) ≤
                  C * Real.sqrt (dotProduct v v)) ∧
              -- Second bound of Eq. (6): `D = I - Vᵀ A L` invertible and `‖H D⁻¹ H‖ ≤ C`
              ∀ α : Fin numC, x ∈ domC α →
                let D := 1 - (constr α x).Vᵀ * A * (constr α x).L
                IsUnit D ∧
                ∀ v : Fin (rankC α) → ℝ,
                  dotProduct (((constr α x).H * D⁻¹ * (constr α x).H).mulVec v)
                    (((constr α x).H * D⁻¹ * (constr α x).H).mulVec v) ≤
                    C ^ 2 * dotProduct v v)) := by
  -- Step 1: obtain the universal Eq. (11) reserve `δ₁ > 0` for the canonical lower-triangular
  -- wave matrix `B₀` with diagonal `1/2` (from `SlopeInvertibility.eq11_uniform_invertibility`).
  let B₀ : Fin m → Matrix (Fin n) (Fin n) ℝ := fun _ ↦ (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hB₀ : ∀ α, (B₀ α).IsLowerTriangular := fun _ i j hij ↦ by
    have hne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hij
    simp [B₀, Matrix.one_apply, hne]
  have hd : ∀ α i, B₀ α i i ≠ 0 := fun _ i ↦ by
    simp [B₀]
  obtain ⟨_choices, δ₁, hδ₁, _hinv⟩ :=
    eq11_uniform_invertibility (n := n) (j := n) (m := m) B₀ (fun _ _ ↦ false) hB₀ hd
  -- Step 2: fix chart radius parameter `b = max 1 (10 * √n)` and locality radius `R₀ = 80 n + 62`,
  -- then extract greedy coloring parameters `(a, a', h)` satisfying Eq. (14) and packing bounds.
  let b : ℝ := max 1 (10 * Real.sqrt (n : ℝ))
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let R₀ : ℝ := 80 * (n : ℝ) + 62
  have hR₀ : 0 < R₀ := by dsimp only [R₀]; positivity
  obtain ⟨a, a', h, ha_bound, ha'_bound, ha, ha', hh, heq14⟩ :=
    greedy_coloring_charts_and_marks n b R₀ 1 hb hR₀ zero_lt_one
  -- Step 3: assemble the global chart net and transfer Eq. (7)/(10) bounds to Eq. (6).
  exact chart_net_gluing_step n N m hcodim δ₁ R₀ hδ₁ hR₀ le_rfl a a' h ha_bound ha'_bound ha ha' hh heq14

end Lemma1Main

end PL
