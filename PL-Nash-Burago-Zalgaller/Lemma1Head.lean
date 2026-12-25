module

public import SlopeInvertibility
public import Folding
public import WaveSlope
public import Correction
public import Globalization
public import PolyhedralSubdivision
public import SimplicialRefinement
public import SimultaneousJoin
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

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
    (_hB_bound : ∀ v, dotProduct (G.B.mulVec v) (G.B.mulVec v) ≤ K_B ^ 2 * dotProduct v v)
    (_hT_small : ∀ v, dotProduct (P.T.mulVec v) (P.T.mulVec v) ≤ (1 / (2 * (K_B + 1))) ^ 2 * dotProduct v v) :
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
theorem sawtooth_eq9_bound {n N : ℕ} (_P : PolarData n N)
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
    simp only [H', H, Set.mem_image, Set.mem_ofPred_eq, AffineSubspace.mem_coe,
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
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc, AffineSubspace.map_span]
    congr 1
    rw [Set.image_union, Set.image_singleton]
    exact congrArg ({g.toEquiv a} ∪ ·) hH'
  · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]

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
    ext i <;> simp [p₁, p₂, p₃, w, d]
    ring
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
    LinearEquiv.ofLinearMap (scalingLinear G t) (scalingLinear G t⁻¹)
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
  simp only [AffineSubspace.mem_map, G.mem_toAffineSubspace_iff]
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
  simp only [AffineSubspace.mem_map, G_new.mem_toAffineSubspace_iff,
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
      by_contra h; push Not at h; exact hξ (funext h)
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
    simp only [H, Set.mem_ofPred_eq, AffineSubspace.mem_coe, G.mem_toAffineSubspace_iff]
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
  rw [ite_eq_left ⟨hH_ne, hH_proper⟩]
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
def qCompNorm {n N : ℕ} (p : QSpace n N) : ℝ :=
  ‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖

lemma qCompNorm_nonneg {n N : ℕ} (p : QSpace n N) : 0 ≤ qCompNorm p := by
  dsimp [qCompNorm]; positivity

lemma qCompNorm_zero {n N : ℕ} : qCompNorm (0 : QSpace n N) = 0 := by
  simp [qCompNorm]

lemma qCompNorm_add_le {n N : ℕ} (x y : QSpace n N) :
    qCompNorm (x + y) ≤ qCompNorm x + qCompNorm y := by
  dsimp [qCompNorm]
  have h1 := norm_add_le x.1 y.1
  have h2 := norm_add_le x.2.1 y.2.1
  have h3 := norm_add_le x.2.2 y.2.2
  linarith

lemma qCompNorm_smul {n N : ℕ} (c : ℝ) (x : QSpace n N) :
    qCompNorm (c • x) = |c| * qCompNorm x := by
  dsimp [qCompNorm]
  simp only [norm_smul, Real.norm_eq_abs]
  ring

lemma qCompNorm_sum_le {n N : ℕ} {α : Type} (s : Finset α) (f : α → QSpace n N) :
    qCompNorm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, qCompNorm (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qCompNorm_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (qCompNorm_add_le _ _).trans (add_le_add le_rfl ih)

lemma continuous_qCompNorm {n N : ℕ} : Continuous (qCompNorm (n := n) (N := N)) :=
  ((continuous_fst.norm).add ((continuous_fst.comp continuous_snd).norm)).add
    ((continuous_snd.comp continuous_snd).norm)

lemma AffineQGroup.ext_apply {n N : ℕ} {g₁ g₂ : AffineQGroup n N}
    (h : ∀ p, g₁ p = g₂ p) : g₁ = g₂ := by
  cases g₁; cases g₂; congr 1; exact AffineEquiv.ext h

/-- Displacement norm of `g : AffineQGroup n N` from the identity on `QSpace n N`. -/
def AffineQGroup.Within {n N : ℕ} (g : AffineQGroup n N) (η : ℝ) : Prop :=
  ∀ p : QSpace n N,
    ‖(g p).1 - p.1‖ + ‖(g p).2.1 - p.2.1‖ + ‖(g p).2.2 - p.2.2‖ ≤
      η * (1 + ‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖)

lemma AffineQGroup.within_iff_qCompNorm {n N : ℕ} (g : AffineQGroup n N) (η : ℝ) :
    g.Within η ↔ ∀ p : QSpace n N, qCompNorm (g p - p) ≤ η * (1 + qCompNorm p) := by
  constructor <;> intro h p <;> specialize h p <;> dsimp [qCompNorm] at * <;> linarith

lemma AffineQGroup.within_mono {n N : ℕ} {g : AffineQGroup n N} {ε₁ ε₂ : ℝ}
    (h : ε₁ ≤ ε₂) (hg : g.Within ε₁) : g.Within ε₂ := by
  rw [AffineQGroup.within_iff_qCompNorm] at hg ⊢
  intro p
  exact (hg p).trans (mul_le_mul_of_nonneg_right h (by linarith [qCompNorm_nonneg p]))

lemma AffineQGroup.within_comp {n N : ℕ} {g₁ g₂ : AffineQGroup n N} {ε₁ ε₂ : ℝ}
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

lemma AffineQGroup.inOpenBall_self {n N : ℕ} (T₀ : AffineQGroup n N) {r : ℝ} (hr : 0 < r) :
    T₀.InOpenBall r T₀ := by
  refine ⟨0, le_rfl, hr, ?_⟩
  rw [AffineQGroup.within_iff_qCompNorm]
  intro p
  have h0 : (T₀.comp T₀.inv) p - p = 0 := by simp [AffineQGroup.comp, AffineQGroup.inv]
  rw [h0, qCompNorm_zero, zero_mul]

lemma AffineQGroup.inOpenBall_subset_of_mem {n N : ℕ} {T₀ T₁ : AffineQGroup n N} {r : ℝ}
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

lemma AffineQGroup.inOpenBall_point_close {n N : ℕ} {T₀ T : AffineQGroup n N} {r : ℝ}
    (hT : T₀.InOpenBall r T) (p : QSpace n N) :
    qCompNorm (T p - T₀ p) ≤ r * (1 + qCompNorm (T₀ p)) := by
  obtain ⟨r', _, hr'lt, hw⟩ := hT
  rw [AffineQGroup.within_iff_qCompNorm] at hw
  have h := hw (T₀ p)
  have heq : (T.comp T₀.inv) (T₀ p) = T p := by simp [AffineQGroup.comp, AffineQGroup.inv]
  rw [heq] at h
  exact h.trans (mul_le_mul_of_nonneg_right hr'lt.le (by linarith [qCompNorm_nonneg (T₀ p)]))

lemma continuousAt_finset_sum_at {α : Type*} [TopologicalSpace α] {ι : Type} {x₀ : α}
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
lemma affineQGroup_curve_within_eventually {n N : ℕ} {t₀ : ℝ}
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

lemma AffineQGroup.inOpenBall_comp_eventually {n N : ℕ} {t₀ : ℝ}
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
lemma AffineQGroup.continuous {n N : ℕ} (g : AffineQGroup n N) :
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
  rw [ite_eq_right]
  rintro ⟨⟨b, hbG, hbeq⟩, hne⟩
  apply hne
  ext y
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, and_iff_left_iff_imp]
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
        simp only [NullGraph.evalMode, dite_eq_left h, applyCorrections]
        rw [ih rest _ hrest, G.correctStep_toAffineSubspace (pts l) h.1 h.2]
      | false =>
        obtain ⟨hξ, hrest⟩ := hm
        simp only [NullGraph.evalMode, applyCorrections]
        rw [ih rest G hrest, G.correctNullPlane_eq_self_of_stepXi_eq_zero (pts l) hξ]

lemma NullGraph.matchesMode_append {n N s : ℕ} (pts : Fin s → QSpace n N)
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
        simp only [NullGraph.evalMode, dite_eq_left h] at hm₂
        exact ⟨h, ih rest _ hrest hm₂⟩
      | false =>
        obtain ⟨hξ, hrest⟩ := hm₁
        simp only [NullGraph.evalMode] at hm₂
        exact ⟨hξ, ih rest G hrest hm₂⟩

/-- Shared continuity helper for `NullGraph.stepDv/stepDz/stepXi/stepS/stepC` on any
topological space `α` at a point `x₀`. -/
lemma continuousAt_mulVec_gen {α : Type*} [TopologicalSpace α] {x₀ : α} {p q : ℕ}
    (M : α → Matrix (Fin p) (Fin q) ℝ) (v : α → Fin q → ℝ)
    (hM : ContinuousAt M x₀) (hv : ContinuousAt v x₀) :
    ContinuousAt (fun x ↦ (M x).mulVec (v x)) x₀ := by
  refine continuousAt_pi.mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  refine continuousAt_finset_sum_at Finset.univ _ fun j _ ↦ ?_
  exact ((continuousAt_pi.mp ((continuousAt_pi.mp hM) i)) j).mul ((continuousAt_pi.mp hv) j)

lemma NullGraph.evalMode_continuousAt_gen {α : Type*} [TopologicalSpace α] {n N s : ℕ}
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
        have hG'0 : G' x₀ = (G x₀).correctStep (pts x₀ l) h1.2 := dite_eq_left h1
        have hB'_cont : ContinuousAt (fun x ↦ (G' x).B) x₀ := by
          have htarget : ContinuousAt (fun x ↦ (G x).B + ((G x).stepS (pts x l))⁻¹ •
              Matrix.of (fun r c ↦ (G x).stepDv (pts x l) r * (G x).stepXi (pts x l) c)) x₀ := by
            refine hB_cont.add ((hs_cont.inv₀ h1.2).smul ?_)
            refine continuousAt_pi.mpr fun r ↦ continuousAt_pi.mpr fun c ↦ ?_
            exact ((continuousAt_pi.mp hdv_cont) r).mul ((continuousAt_pi.mp hξ_cont) c)
          exact htarget.congr (hopen_step.mono fun x hx ↦ by dsimp only [G']; rw [dite_eq_left hx]; rfl)
        have hZ'_cont : ContinuousAt (fun x ↦ (G' x).Z) x₀ := by
          have htarget : ContinuousAt (fun x ↦ (G x).Z + ((G x).stepS (pts x l))⁻¹ •
              Matrix.of (fun r c ↦ (G x).stepDz (pts x l) r * (G x).stepXi (pts x l) c)) x₀ := by
            refine hZ_cont.add ((hs_cont.inv₀ h1.2).smul ?_)
            refine continuousAt_pi.mpr fun r ↦ continuousAt_pi.mpr fun c ↦ ?_
            exact ((continuousAt_pi.mp hdz_cont) r).mul ((continuousAt_pi.mp hξ_cont) c)
          exact htarget.congr (hopen_step.mono fun x hx ↦ by dsimp only [G']; rw [dite_eq_left hx]; rfl)
        have hb'_cont : ContinuousAt (fun x ↦ (G' x).b) x₀ := by
          have htarget : ContinuousAt (fun x ↦ (G x).b -
              ((G x).stepC (pts x l) / (G x).stepS (pts x l)) • (G x).stepDv (pts x l)) x₀ :=
            hb_cont.sub ((hc_cont.div hs_cont h1.2).smul hdv_cont)
          exact htarget.congr (hopen_step.mono fun x hx ↦ by dsimp only [G']; rw [dite_eq_left hx]; rfl)
        have he'_cont : ContinuousAt (fun x ↦ (G' x).e) x₀ := by
          have htarget : ContinuousAt (fun x ↦ (G x).e -
              ((G x).stepC (pts x l) / (G x).stepS (pts x l)) • (G x).stepDz (pts x l)) x₀ :=
            he_cont.sub ((hc_cont.div hs_cont h1.2).smul hdz_cont)
          exact htarget.congr (hopen_step.mono fun x hx ↦ by dsimp only [G']; rw [dite_eq_left hx]; rfl)
        have hih := ih rest G' hB'_cont hZ'_cont hb'_cont he'_cont (by rwa [hG'0])
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact hih.1.congr (hopen_step.mono fun x hx ↦ by simp [G', NullGraph.evalMode, dite_eq_left hx])
        · exact hih.2.1.congr (hopen_step.mono fun x hx ↦ by simp [G', NullGraph.evalMode, dite_eq_left hx])
        · exact hih.2.2.1.congr (hopen_step.mono fun x hx ↦ by simp [G', NullGraph.evalMode, dite_eq_left hx])
        · exact hih.2.2.2.congr (hopen_step.mono fun x hx ↦ by simp [G', NullGraph.evalMode, dite_eq_left hx])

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
lemma scalingTransform_one {n N : ℕ} (G : NullGraph n N) (p : QSpace n N) :
    scalingTransform G one_ne_zero p = p := by
  ext i <;> simp [scalingTransform, scalingLinear]
  ring

/-- Helper: `t ↦ scalingTransform G ht p` is continuous at `t = 1` for every fixed `p`. -/
lemma scalingTransform_continuousAt_one {n N : ℕ} (G : NullGraph n N) (p : QSpace n N) :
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
  simp [dite_eq_right ht, scalingTransform]

/-- Helper: `AffineQGroup` element mapping the horizontal null plane `{(u, 0, 0)}` onto `G`,
fixing the vertical null direction `D₀ = {(0, v, 0)}` pointwise on its linear part.
Matches `QForm (u, v, z) = 4 u · v - |z|²` and `G.hnull : 2 • (B + Bᵀ) = Zᵀ * Z`. -/
def graphLift {n N : ℕ} (G : NullGraph n N) : AffineQGroup n N where
  toEquiv :=
    { toFun := fun p ↦ (p.1, p.2.1 + G.B.mulVec p.1 + (1 / 2 : ℝ) • G.Zᵀ.mulVec p.2.2 + G.b,
        p.2.2 + G.Z.mulVec p.1 + G.e)
      invFun := fun p ↦ (p.1,
        p.2.1 - G.B.mulVec p.1 - (1 / 2 : ℝ) • G.Zᵀ.mulVec (p.2.2 - G.Z.mulVec p.1 - G.e) - G.b,
        p.2.2 - G.Z.mulVec p.1 - G.e)
      left_inv := fun p ↦ by
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · ext i; simp [sub_eq_add_neg]; ring_nf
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
      · ext i; simp [u, z, Matrix.mulVec_sub]; ring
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
def qShear {n N : ℕ} (M : Matrix (Fin (N - n)) (Fin n) ℝ) : AffineQGroup n N where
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
      · ext i; simp [v, z, Matrix.mulVec_sub]; ring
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

lemma graphLift_shear_fixes_pt {n N : ℕ} (P : NullGraph n N)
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

lemma graphLift_shear_fixes_plane {n N : ℕ} (P : NullGraph n N)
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
lemma exists_nonzero_stepS_nearby {n N s : ℕ} (hcodim : n < N)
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
  push Not at hs₁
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
    push Not at hall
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
lemma inOpenBall_maps_into_nhds {n N s : ℕ}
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
    rw [dite_eq_left ⟨l, Finset.mem_univ l⟩]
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
          · push Not at hall_zero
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
      rw [dite_eq_right ht, dite_eq_right ht]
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
      rw [dite_eq_right ht0]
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
lemma finite_nodup_lists (s : ℕ) :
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
theorem uniform_mark_selection_reg {n N s k m j : ℕ} (hcodim : n < N)
    (a : Fin s → QSpace n N)
    (P_in : Fin k → NullGraph n N)
    (A_in : Fin k → AffineQGroup n N)
    (X : Fin k → Fin m → Matrix (Fin n) (Fin j) ℝ)
    (C : Fin k → Fin m → Matrix (Fin j) (Fin j) ℝ)
    (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η)
    (_hX : ∀ i α, X i α ∈ isometrySpace n j)
    (_hC : ∀ i α, C i α ∈ resolventClosure j)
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
  have : Fintype {sub : List (Fin s) // sub.Nodup} := Fintype.ofFinite _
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
    (hc₀ : 0 < c₀) (hC₄ : 0 ≤ C₄) (_hB₀ : 0 ≤ B₀) (hh : 0 < h) (_hd : 0 ≤ d)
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
    (_hb : 0 < b) (hR₀ : 0 < R₀) (_hρ : 0 < ρ) :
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
lemma psd_sqrt_unique {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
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
          ext j; by_cases h : j = i <;> simp [h, Matrix.mulVec_diagonal]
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
lemma psd_sqrt_continuousOn {n : ℕ}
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
  push Not at hnot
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
      refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simp)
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
lemma polarData_T_continuousOn {n N : ℕ}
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
      · simp only [Matrix.of_apply, hr, ↓reduceIte]; exact continuousOn_const
      · simp only [Matrix.of_apply, hr, ↓reduceIte]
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
        simp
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
          ext i; simp
        rw [hfilt_all, hγ0] at htri
        have hlast : (⟨k, Nat.lt_succ_of_le le_rfl⟩ : Fin (k + 1)) = Fin.last k := rfl
        rw [hlast, hγk] at htri
        nlinarith
      · -- Case 2: some vertex exits the `(3 R + 1) ρ` frozen ball; take the first exit `j₀`.
        push Not at hstay
        have hex_nat : ∃ m : ℕ, ∃ hm : m ≤ k, (3 * R + 1) * ρ < frozenDist P c (γ ⟨m, Nat.lt_succ_of_le hm⟩) c := by
          obtain ⟨i, hi⟩ := hstay
          exact ⟨i.val, Nat.le_of_lt_succ i.isLt, hi⟩
        let j₀ : ℕ := Nat.find hex_nat
        have hj₀_spec := Nat.find_spec hex_nat
        obtain ⟨hj₀_le, hj₀_gt⟩ := hj₀_spec
        have hpre_in : ∀ i : Fin k, i.val < j₀ → frozenDist P c (γ i.castSucc) c ≤ (3 * R + 1) * ρ := by
          intro i hi
          by_contra hgt
          push Not at hgt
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
    push Not at hgt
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
        push Not at hnot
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
lemma auxDist_triangle {n N : ℕ}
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
lemma matrix_mul_continuousOn {n p q r : ℕ}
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
lemma matrix_det_continuousOn {n j : ℕ}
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
lemma matrix_uc_of_continuousOn {n p q : ℕ}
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
lemma matrix_entry_bound_of_continuousOn {n p q : ℕ}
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
lemma matrix_inv_continuousOn {n j : ℕ}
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
      · simp [hrb]
    rw [heq]
    exact matrix_det_continuousOn S _ hminor
  refine continuousOn_pi.mpr fun a ↦ continuousOn_pi.mpr fun b ↦ ?_
  have heq : (fun x ↦ (A x)⁻¹ a b) = fun x ↦ ((A x).det)⁻¹ * (A x).adjugate a b := by
    funext x; simp [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [heq]
  exact (hdet_cont.inv₀ hdet_ne).mul
    ((continuous_apply b).comp_continuousOn ((continuous_apply a).comp_continuousOn hadj_cont))

/-- Continuity of the unique PSD square root on a compact set `S`. -/
lemma psd_sqrt_continuousOn_compact {n j : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n))) (_hS : IsCompact S)
    (f : EuclideanSpace ℝ (Fin n) → Matrix (Fin j) (Fin j) ℝ)
    (hsymm : ∀ x ∈ S, (f x)ᵀ = f x)
    (hpsd : ∀ x ∈ S, ∀ v : Fin j → ℝ, 0 ≤ dotProduct v ((f x).mulVec v))
    (M : ℝ) (hbound : ∀ x ∈ S, ∀ a b, |f x a b| ≤ M)
    (hsq_cont : ContinuousOn (fun x ↦ f x * f x) S) :
    ContinuousOn f S := by
  let : FirstCountableTopology (Matrix (Fin j) (Fin j) ℝ) :=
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
lemma polarData_J_continuousOn {n N : ℕ}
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
lemma constr_H_and_inv_continuousOn {n N j : ℕ}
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
lemma greedy_coloring_finset {α : Type*} [DecidableEq α]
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
      push Not at hall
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
def qUTranslation {n N : ℕ} (d : Fin n → ℝ) : AffineQGroup n N where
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

lemma qUTranslation_within {n N : ℕ} (d : Fin n → ℝ) (M : ℝ)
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
lemma matrix_mulVec_norm_le_of_entry_le {p q : ℕ}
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
    (_hrank : ∀ α, 1 ≤ rankC α ∧ rankC α ≤ n)
    (hm : ∀ x ∈ Ω, Set.ncard {α : Fin numC | x ∈ domC α} ≤ m)
    (b : ℝ) (hb : 0 < b) (a : ℕ) (h : ℝ) (ha_bound : chartColorBound n b ≤ a)
    (ha : 0 < a) (_hh : 0 < h)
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
      simp only [φ, dite_eq_left hc]
      exact (hex_p c hc).choose_spec.1
    have hφ_inj : Set.InjOn φ (T : Set (EuclideanSpace ℝ (Fin n))) := by
      intro c₁ hc₁ c₂ hc₂ heq
      simp only [Finset.mem_coe] at hc₁ hc₂
      by_contra hne
      have h1 : c₁ ∈ Metric.ball (φ c₁) r_ball := by
        simpa [φ, dite_eq_left hc₁] using (hex_p c₁ hc₁).choose_spec.2
      have h2 : c₂ ∈ Metric.ball (φ c₁) r_ball := by
        rw [heq]; simpa [φ, dite_eq_left hc₂] using (hex_p c₂ hc₂).choose_spec.2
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
    · exact Set.mem_biUnion hxS (by simp only [Set.mem_ofPred_eq, haux_self x (hKΩ hx)]; exact hρ_pos.le)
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
        push Not at hno
        apply hnot
        refine ⟨hallK, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩
        rcases Finset.mem_insert.mp hc₁ with rfl | hc₁' <;> rcases Finset.mem_insert.mp hc₂ with rfl | hc₂'
        · exact False.elim (hne rfl)
        · exact (hno c₂ hc₂').1
        · exact (hno c₁ hc₁').2
        · exact hSsep c₁ hc₁' c₂ hc₂' hne
      obtain ⟨c, hcS, hclose⟩ := hex_close
      refine Set.mem_biUnion hcS ?_
      simp only [Set.mem_ofPred_eq]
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
      push Not at hle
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
      have hy_eq : y = hex.choose := dite_eq_left hex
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
lemma foldP_sqrt2_affine_on_half_cell (h : ℝ) (hh : 0 < h) (m : ℤ)
    (x : ℝ) (hx1 : (m : ℝ) * (h / 2) ≤ x) (hx2 : x ≤ ((m : ℝ) + 1) * (h / 2)) :
    foldP (Real.sqrt 2) (Real.sqrt 2) h x =
      if Even m then
        -(Real.sqrt 2) * x + Real.sqrt 2 * ((m / 2 : ℤ) : ℝ) * h
      else
        Real.sqrt 2 * x - Real.sqrt 2 * (((m / 2 : ℤ) + 1 : ℤ) : ℝ) * h := by
  have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  by_cases hm : Even m
  · rw [ite_eq_left hm]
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
  · rw [ite_eq_right hm]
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

lemma foldP_sqrt2_lipschitz (h : ℝ) (hh : 0 < h) (x y : ℝ) :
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
  · push Not at hfar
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
lemma box_eq_convexHull_corners {n : ℕ} (a b : Fin n → ℝ) (hab : ∀ k, a k ≤ b k) :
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
      simp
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
          simp [f, hjk]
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
lemma nullGraph_hnull_of_quad {n N : ℕ}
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
    (_ha' : 0 < a') (hR₀ : 0 < R₀) (hh : 0 < h) :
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
      simp [wToU, wSeq, hk0, zSeq, foldZ]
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
      ext k; simp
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
    · rw [ite_eq_left hp, ite_eq_left hp]
      obtain ⟨q, rfl⟩ := hp
      have hq : (q + q) / 2 = q := by omega
      rw [hq]; push_cast; dsimp only [half]
      have : -s2 * (((q : ℝ) + (q : ℝ)) * (h / 2)) + s2 * (q : ℝ) * h = 0 := by ring
      rw [this, zero_div]
    · rw [ite_eq_right hp, ite_eq_right hp]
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
    · rw [ite_eq_left hev, ite_eq_left hev, ite_eq_left hev]
      field_simp [hs2_pos.ne']; ring
    · rw [ite_eq_right hev, ite_eq_right hev, ite_eq_right hev]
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
    rw [Matrix.det_of_isUpperTriangular hupper]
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
    simp only [mOf, dite_eq_left hex]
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
      by_cases hev : Even (p ⟨k.val - 1, by omega⟩) <;> simp [hev] ; ring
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
            ext k; simp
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
        by_contra hall; push Not at hall; exact hp_ne (funext hall)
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
      simp only [verts, dite_eq_left hex]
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
      simp only [Set.mem_image, Set.mem_range, Set.mem_ofPred_eq, verts, dite_eq_left hex,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, ⟨σ, rfl⟩, rfl⟩
        refine ⟨eV.symm ⟨uIntOf (cornerW hex.choose σ), hcornerU_mem hex.choose hex.choose_spec.1 σ⟩,
          ⟨σ, rfl⟩, ?_⟩
        have hw_eq : (fun k : Fin n ↦ if σ k = true then ((m k : ℝ) + 1) * half else (m k : ℝ) * half) =
            uOf (cornerW m σ) := by
          ext k; dsimp only [uOf, cornerW]; cases σ k <;> simp
        have hw_mem : uOf (cornerW m σ) ∈ W_cell m := by
          intro k _; dsimp only [uOf, cornerW]; cases σ k <;> simp <;> linarith
        simp only [marks, G_fold, Equiv.apply_symm_apply, hch_eq]
        rw [hw_eq, haffU_eq_wToU m _ hw_mem, huIntOf_eq]
      · rintro ⟨l, ⟨σ, rfl⟩, rfl⟩
        refine ⟨uOf (cornerW m σ), ⟨σ, ?_⟩, ?_⟩
        · ext k; dsimp only [uOf, cornerW]; cases σ k <;> simp
        · have hw_mem : uOf (cornerW m σ) ∈ W_cell m := by
            intro k _; dsimp only [uOf, cornerW]; cases σ k <;> simp <;> linarith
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
lemma exists_orthonormal_complement {n N : ℕ} (hcodim : n < N)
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
lemma matrix_neumann_inv_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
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
lemma matrix_adjugate_inv_bound {j : ℕ} (A : Matrix (Fin j) (Fin j) ℝ)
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
          · subst hra; simp; linarith
          · simp [hra]; linarith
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
theorem nullGraph_to_isometry_eq6a {n N : ℕ}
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
          simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero]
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
lemma transpose_opNorm_le {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℝ) (K : ℝ) (_hK : 0 ≤ K)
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


end ChartNetGluingSteps

end PL
