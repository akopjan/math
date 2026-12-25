module

public import MathlibImports
public import SkeletonState
public import FacePreparation
public import CorrugationDensity
public import Preparation

@[expose] public section

/-!
# Full Face Preparation (§7)

This module formalizes the geometric and analytic ingredients of §7:
1. Logarithmic radial cutoff `logCutoff` and tangential-shift removal `a(r) h^∥ + h^⊥`
   with strict shortness and secant preservation.
2. Stereographic projection and link contraction toward a unit normal `e`, yielding the
   tubular normal form Eq. (34): `G(t, r) = A(t) + λ r e(t)`,
   `F(t, r, θ) = G(t, r) + r b_G(t, r) v(t, θ)`.
3. Metric addition Eq. (35) spectral rank-1 decomposition `Δ = ∑ a_j² dψ_j²` with
   `dψ_j|_L = 0` on the active contact subspace `L`.
4. Smooth Nash–Kuiper corrugation wave step Eqs. (36)–(37) via
   `CorrugationDensity.corrugation_loop_exists` and `CorrugationDensity.projection_frame_chain`.
-/

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Set Metric Topology

namespace PL

/-!
## 1. Logarithmic radial cutoff and tangential shift removal (§7)
-/

section TangentialCutoff

/-- Cubic Hermite smoothstep `s(t) = 3 t² - 2 t³` on `[0, 1]`, clamped outside `[0, 1]`. -/
def smoothstep (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else 3 * t ^ 2 - 2 * t ^ 3

theorem smoothstep_bounds (t : ℝ) : 0 ≤ smoothstep t ∧ smoothstep t ≤ 1 := by
  unfold smoothstep
  split_ifs with h0 h1
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at h0 h1
    constructor
    · nlinarith [sq_nonneg t]
    · nlinarith [sq_nonneg (1 - t)]

theorem smoothstep_hasDerivAt_of_mem_Ioo {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt smoothstep (6 * t * (1 - t)) t := by
  have hpoly : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2 - 2 * x ^ 3) (6 * t * (1 - t)) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2) (3 * (2 * t ^ 1)) t :=
      (hasDerivAt_pow 2 t).const_mul 3
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 3) (2 * (3 * t ^ 2)) t :=
      (hasDerivAt_pow 3 t).const_mul 2
    convert h1.sub h2 using 1
    ring
  refine hpoly.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht0 ht1] with x hx
  unfold smoothstep
  rw [if_neg (not_le.mpr hx.1), if_neg (not_le.mpr hx.2)]

theorem smoothstep_deriv_bound {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ 6 * t * (1 - t) ∧ 6 * t * (1 - t) ≤ 3 / 2 := by
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (t - 1 / 2)]

/-- Logarithmic radial cutoff on `[r₁, r₂]` (`0 < r₁ < r₂`): equals `0` for `r ≤ r₁`,
`1` for `r ≥ r₂`, and satisfies `0 ≤ r a'(r) ≤ (3 / 2) / log(r₂ / r₁)` on `(r₁, r₂)`. -/
def logCutoff (r₁ r₂ r : ℝ) : ℝ :=
  smoothstep (Real.log (r / r₁) / Real.log (r₂ / r₁))

theorem logCutoff_bounds (r₁ r₂ r : ℝ) : 0 ≤ logCutoff r₁ r₂ r ∧ logCutoff r₁ r₂ r ≤ 1 :=
  smoothstep_bounds _

theorem logCutoff_eq_zero {r₁ r₂ r : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hr0 : 0 < r) (hr : r ≤ r₁) : logCutoff r₁ r₂ r = 0 := by
  unfold logCutoff smoothstep
  have hden : 0 < Real.log (r₂ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr hr₁₂)
  have hnum : Real.log (r / r₁) ≤ 0 := Real.log_nonpos (div_pos hr0 hr₁).le ((div_le_one hr₁).mpr hr)
  rw [if_pos (div_nonpos_of_nonpos_of_nonneg hnum hden.le)]

theorem logCutoff_eq_one {r₁ r₂ r : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hr : r₂ ≤ r) : logCutoff r₁ r₂ r = 1 := by
  unfold logCutoff smoothstep
  have hden : 0 < Real.log (r₂ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr hr₁₂)
  have hnum : Real.log (r₂ / r₁) ≤ Real.log (r / r₁) :=
    Real.log_le_log (div_pos (hr₁.trans hr₁₂) hr₁) (div_le_div_of_nonneg_right hr hr₁.le)
  have hge1 : 1 ≤ Real.log (r / r₁) / Real.log (r₂ / r₁) := (one_le_div hden).mpr hnum
  rw [if_neg (by linarith), if_pos hge1]

theorem logCutoff_hasDerivAt_Ioo {r₁ r₂ r : ℝ} (hr₁ : 0 < r₁) (hr₁r : r₁ < r) (hrr₂ : r < r₂) :
    let u := Real.log (r / r₁) / Real.log (r₂ / r₁)
    HasDerivAt (logCutoff r₁ r₂) ((6 * u * (1 - u)) / (r * Real.log (r₂ / r₁))) r := by
  intro u
  have hr0 : 0 < r := hr₁.trans hr₁r
  have hr₁₂ : r₁ < r₂ := hr₁r.trans hrr₂
  have hden : 0 < Real.log (r₂ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr hr₁₂)
  have hu0 : 0 < u := div_pos (Real.log_pos ((one_lt_div hr₁).mpr hr₁r)) hden
  have hu1 : u < 1 := (div_lt_one hden).mpr
    (Real.log_lt_log (div_pos hr0 hr₁) (div_lt_div_of_pos_right hrr₂ hr₁))
  have hlog : HasDerivAt (fun x ↦ Real.log (x / r₁)) (1 / r) r := by
    have hdiv : HasDerivAt (fun x ↦ x / r₁) (1 / r₁) r := (hasDerivAt_id r).div_const r₁
    have hne : r / r₁ ≠ 0 := (div_pos hr0 hr₁).ne'
    convert hdiv.log hne using 1
    field_simp [hr₁.ne', hr0.ne']
  have hu_deriv : HasDerivAt (fun x ↦ Real.log (x / r₁) / Real.log (r₂ / r₁))
      ((1 / r) / Real.log (r₂ / r₁)) r :=
    hlog.div_const _
  have hcomp := (smoothstep_hasDerivAt_of_mem_Ioo hu0 hu1).comp r hu_deriv
  have heq : (6 * u * (1 - u)) / (r * Real.log (r₂ / r₁)) =
      6 * u * (1 - u) * (1 / r / Real.log (r₂ / r₁)) := by
    field_simp [hr0.ne', hden.ne']
  rw [heq]
  exact hcomp

/-- Log-derivative bound `|r a'(r)| ≤ (3 / 2) / log(r₂ / r₁)`: arbitrarily small on a
logarithmically long radial strip `r₁ ≪ r₂`. -/
theorem logCutoff_r_deriv_bound {r₁ r₂ r : ℝ} (hr₁ : 0 < r₁) (hr₁r : r₁ < r) (hrr₂ : r < r₂) :
    let u := Real.log (r / r₁) / Real.log (r₂ / r₁)
    |r * ((6 * u * (1 - u)) / (r * Real.log (r₂ / r₁)))| ≤ (3 / 2) / Real.log (r₂ / r₁) := by
  intro u
  have hr0 : 0 < r := hr₁.trans hr₁r
  have hr₁₂ : r₁ < r₂ := hr₁r.trans hrr₂
  have hden : 0 < Real.log (r₂ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr hr₁₂)
  have hu0 : 0 ≤ u := (div_pos (Real.log_pos ((one_lt_div hr₁).mpr hr₁r)) hden).le
  have hu1 : u ≤ 1 := ((div_lt_one hden).mpr
    (Real.log_lt_log (div_pos hr0 hr₁) (div_lt_div_of_pos_right hrr₂ hr₁))).le
  have hsimp : r * ((6 * u * (1 - u)) / (r * Real.log (r₂ / r₁))) =
      (6 * u * (1 - u)) / Real.log (r₂ / r₁) := by
    field_simp [hr0.ne']
  rw [hsimp, abs_of_nonneg (div_nonneg (smoothstep_deriv_bound hu0 hu1).1 hden.le)]
  exact div_le_div_of_nonneg_right (smoothstep_deriv_bound hu0 hu1).2 hden.le

/-- Pointwise shortness of the tangential shift cutoff: for orthogonal components
`h = h_par + h_perp` and `0 ≤ a ≤ 1`, `‖a • h_par + h_perp‖ ≤ ‖h_par + h_perp‖`. -/
theorem tangential_cutoff_norm_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (h_par h_perp : F) (horth : inner ℝ h_par h_perp = 0)
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ‖a • h_par + h_perp‖ ≤ ‖h_par + h_perp‖ := by
  have h1 : ‖a • h_par + h_perp‖ ^ 2 = a ^ 2 * ‖h_par‖ ^ 2 + ‖h_perp‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_left, horth, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp
  have h2 : ‖h_par + h_perp‖ ^ 2 = ‖h_par‖ ^ 2 + ‖h_perp‖ ^ 2 := by
    rw [norm_add_sq_real, horth]; simp
  have ha2 : a ^ 2 ≤ 1 := by nlinarith
  have hsq : ‖a • h_par + h_perp‖ ^ 2 ≤ ‖h_par + h_perp‖ ^ 2 := by
    rw [h1, h2]; nlinarith [sq_nonneg ‖h_par‖]
  nlinarith [norm_nonneg (a • h_par + h_perp), norm_nonneg (h_par + h_perp)]

end TangentialCutoff

/-!
## 2. Stereographic link contraction and tubular normal form (§7, Eq. (34))
-/

section StereographicContraction

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Stereographic projection from pole `-e` (`‖e‖ = 1`) onto `eᗮ`:
`stereo e u = (1 / (1 + ⟨u, e⟩)) • (u - ⟨u, e⟩ • e)`. -/
def stereo (e u : F) : F :=
  (1 / (1 + inner ℝ u e)) • (u - inner ℝ u e • e)

/-- Inverse stereographic projection from `eᗮ` into the unit sphere `S \ {-e}`:
`stereoInv e w = ((1 - ‖w‖²) / (1 + ‖w‖²)) • e + (2 / (1 + ‖w‖²)) • w`. -/
def stereoInv (e w : F) : F :=
  ((1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2)) • e + (2 / (1 + ‖w‖ ^ 2)) • w

theorem stereo_orth (e u : F) (he : ‖e‖ = 1) :
    inner ℝ (stereo e u) e = 0 := by
  unfold stereo
  rw [inner_smul_left, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he]
  simp

theorem stereoInv_norm_eq_one (e w : F) (he : ‖e‖ = 1) (hw : inner ℝ w e = 0) :
    ‖stereoInv e w‖ = 1 := by
  unfold stereoInv
  have hden : 0 < 1 + ‖w‖ ^ 2 := by positivity
  have hinner : inner ℝ (((1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2)) • e)
      ((2 / (1 + ‖w‖ ^ 2)) • w) = 0 := by
    rw [inner_smul_left, inner_smul_right, real_inner_comm, hw]
    simp
  have hsq : ‖((1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2)) • e + (2 / (1 + ‖w‖ ^ 2)) • w‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, hinner, mul_zero, add_zero, norm_smul, norm_smul, he, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]
    field_simp [hden.ne']
    ring
  nlinarith [norm_nonneg (((1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2)) • e + (2 / (1 + ‖w‖ ^ 2)) • w)]

theorem stereoInv_stereo (e u : F) (he : ‖e‖ = 1) (hu : ‖u‖ = 1)
    (hpos : 0 < 1 + inner ℝ u e) :
    stereoInv e (stereo e u) = u := by
  set c := inner ℝ u e
  have hnorm_sub : ‖u - c • e‖ ^ 2 = 1 - c ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, he, hu, mul_one, Real.norm_eq_abs, sq_abs]
    change 1 ^ 2 - 2 * (c * c) + c ^ 2 = 1 - c ^ 2
    ring
  have hnorm_w : ‖stereo e u‖ ^ 2 = (1 - c) / (1 + c) := by
    unfold stereo
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hnorm_sub]
    change (1 / (1 + c)) ^ 2 * (1 - c ^ 2) = (1 - c) / (1 + c)
    field_simp [hpos.ne']
    ring
  have h1p : 1 + ‖stereo e u‖ ^ 2 = 2 / (1 + c) := by
    rw [hnorm_w]; field_simp [hpos.ne']; ring
  have h1m : 1 - ‖stereo e u‖ ^ 2 = 2 * c / (1 + c) := by
    rw [hnorm_w]; field_simp [hpos.ne']; ring
  unfold stereoInv
  rw [h1p, h1m]
  have hcoeff1 : (2 * c / (1 + c)) / (2 / (1 + c)) = c := by field_simp [hpos.ne']
  have hcoeff2 : 2 / (2 / (1 + c)) = 1 + c := by field_simp [hpos.ne']
  rw [hcoeff1, hcoeff2]
  unfold stereo
  rw [smul_smul]
  have hcoeff3 : (1 + c) * (1 / (1 + c)) = 1 := by field_simp [hpos.ne']
  change c • e + ((1 + c) * (1 / (1 + c))) • (u - c • e) = u
  rw [hcoeff3, one_smul]
  abel

theorem stereo_stereoInv (e w : F) (he : ‖e‖ = 1) (hw : inner ℝ w e = 0) :
    stereo e (stereoInv e w) = w := by
  have hden : 0 < 1 + ‖w‖ ^ 2 := by positivity
  have hdot : inner ℝ (stereoInv e w) e = (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) := by
    unfold stereoInv
    rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, he, hw]
    simp
  have hsub : stereoInv e w - inner ℝ (stereoInv e w) e • e = (2 / (1 + ‖w‖ ^ 2)) • w := by
    rw [hdot]; unfold stereoInv; abel
  have h1p : 1 + inner ℝ (stereoInv e w) e = 2 / (1 + ‖w‖ ^ 2) := by
    rw [hdot]; field_simp [hden.ne']; ring
  unfold stereo
  rw [hsub, h1p, smul_smul]
  have hcoeff : 1 / (2 / (1 + ‖w‖ ^ 2)) * (2 / (1 + ‖w‖ ^ 2)) = 1 := by
    have h2 : (2 : ℝ) / (1 + ‖w‖ ^ 2) ≠ 0 := (div_pos (by norm_num) hden).ne'
    field_simp [h2]
  rw [hcoeff, one_smul]

/-- Stereographic contraction toward `e` by factor `t > 0` is injective on `S \ {-e}`. -/
theorem stereo_contraction_injOn (e : F) (he : ‖e‖ = 1) {t : ℝ} (ht : t ≠ 0) :
    Set.InjOn (fun u ↦ stereoInv e (t • stereo e u))
      {u : F | ‖u‖ = 1 ∧ 0 < 1 + inner ℝ u e} := by
  intro u hu v hv heq
  have hwu : inner ℝ (t • stereo e u) e = 0 := by
    rw [inner_smul_left, stereo_orth e u he, mul_zero]
  have hwv : inner ℝ (t • stereo e v) e = 0 := by
    rw [inner_smul_left, stereo_orth e v he, mul_zero]
  have hst := congrArg (stereo e) heq
  rw [stereo_stereoInv e _ he hwu, stereo_stereoInv e _ he hwv] at hst
  have hst' : stereo e u = stereo e v := smul_right_injective F ht hst
  have hinv := congrArg (stereoInv e) hst'
  rwa [stereoInv_stereo e u he hu.1 hu.2, stereoInv_stereo e v he hv.1 hv.2] at hinv

/-- Stereographic contraction image lies strictly closer to `e` as `t → 0⁺`:
the orthogonal component to `e` has norm `2 t ‖w‖ / (1 + t² ‖w‖²) ≤ 2 t ‖w‖`. -/
theorem stereo_contraction_perp_bound (e w : F) (t : ℝ) (ht : 0 ≤ t) :
    ‖(2 / (1 + ‖t • w‖ ^ 2)) • (t • w)‖ ≤ 2 * t * ‖w‖ := by
  have hden : 1 ≤ 1 + ‖t • w‖ ^ 2 := by linarith [sq_nonneg ‖t • w‖]
  have hden_pos : 0 < 1 + ‖t • w‖ ^ 2 := by positivity
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by norm_num) hden_pos.le),
    norm_smul, Real.norm_of_nonneg ht]
  have hden' : 0 < 1 + (t * ‖w‖) ^ 2 := by positivity
  have h1 : 2 / (1 + (t * ‖w‖) ^ 2) ≤ 2 :=
    (div_le_iff₀ hden').mpr (by nlinarith [sq_nonneg (t * ‖w‖)])
  calc 2 / (1 + (t * ‖w‖) ^ 2) * (t * ‖w‖)
      ≤ 2 * (t * ‖w‖) := mul_le_mul_of_nonneg_right h1 (mul_nonneg ht (norm_nonneg w))
    _ = 2 * t * ‖w‖ := by ring

end StereographicContraction

/-!
## 3. Metric addition spectral rank-1 decomposition (§7, Eq. (35))
-/

section MetricAdditionDecomp

/-- Any symmetric positive-semidefinite matrix `Δ : Matrix (Fin d) (Fin d) ℝ` decomposes
as a finite sum of rank-1 squares `vᵀ Δ v = ∑ k : Fin d, (a k * ⟨u k, v⟩)²` where
`a k ≥ 0` and `{u k}` is an orthonormal basis. Moreover, if `Δ v = 0` for all `v ∈ L`,
then every `a k > 0` has `⟨u k, v⟩ = 0` for all `v ∈ L` (i.e. `dψ_k|_L = 0`). -/
theorem psd_rank1_decomposition {d : ℕ} (Δ : Matrix (Fin d) (Fin d) ℝ)
    (hsymm : Δ.transpose = Δ)
    (hpsd : ∀ v : Fin d → ℝ, 0 ≤ dotProduct v (Δ.mulVec v)) :
    ∃ (a : Fin d → ℝ) (u : Fin d → (Fin d → ℝ)),
      (∀ k, 0 ≤ a k) ∧
      (∀ v : Fin d → ℝ, dotProduct v (Δ.mulVec v) = ∑ k, (a k * dotProduct (u k) v) ^ 2) ∧
      (∀ v : Fin d → ℝ, Δ.mulVec v = 0 → ∀ k, a k * dotProduct (u k) v = 0) := by
  have hherm : Δ.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hsymm
  let U : Matrix (Fin d) (Fin d) ℝ := hherm.eigenvectorUnitary
  let μ : Fin d → ℝ := hherm.eigenvalues
  have hU_left : U.transpose * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hherm.eigenvectorUnitary
  have hΔ_spec : Δ = U * Matrix.diagonal μ * U.transpose := by
    simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hherm.spectral_theorem
  let u : Fin d → (Fin d → ℝ) := fun k i ↦ U i k
  have hUt_v : ∀ (v : Fin d → ℝ) (k : Fin d), (U.transpose.mulVec v) k = dotProduct (u k) v := by
    intro v k; rfl
  have hquad : ∀ v : Fin d → ℝ, dotProduct v (Δ.mulVec v) = ∑ k, μ k * (dotProduct (u k) v) ^ 2 := by
    intro v
    have h1 : Δ.mulVec v = U.mulVec ((Matrix.diagonal μ).mulVec (U.transpose.mulVec v)) := by
      rw [hΔ_spec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal, hUt_v]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hμ_nn : ∀ k : Fin d, 0 ≤ μ k := by
    intro k
    have hval := hpsd (u k)
    rw [hquad (u k)] at hval
    have hortho : ∀ j : Fin d, dotProduct (u j) (u k) = if j = k then 1 else 0 := by
      intro j
      have hjk := congrFun (congrFun hU_left j) k
      simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct, u] using hjk
    have hsum : ∑ j, μ j * (dotProduct (u j) (u k)) ^ 2 = μ k := by
      simp_rw [hortho]
      simp [Finset.sum_ite_eq']
    rwa [hsum] at hval
  refine ⟨fun k ↦ Real.sqrt (μ k), u, fun k ↦ Real.sqrt_nonneg _, fun v ↦ ?_, fun v hv k ↦ ?_⟩
  · rw [hquad v]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hμ_nn k)]
  · have hzero : dotProduct v (Δ.mulVec v) = 0 := by rw [hv, dotProduct_zero]
    rw [hquad v] at hzero
    have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        0 ≤ μ j * (dotProduct (u j) v) ^ 2 :=
      fun j _ ↦ mul_nonneg (hμ_nn j) (sq_nonneg _)
    have hterm_zero : μ k * (dotProduct (u k) v) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hzero k (Finset.mem_univ k)
    have hsq : (Real.sqrt (μ k) * dotProduct (u k) v) ^ 2 = 0 := by
      rw [mul_pow, Real.sq_sqrt (hμ_nn k)]; exact hterm_zero
    exact sq_eq_zero_iff.mp hsq

end MetricAdditionDecomp

/-!
## 4. Smooth corrugation wave primitive and tubular extension (§7, Eqs. (36)–(37))
-/

section CorrugationWaveStep

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Given a corrugation loop `(p, Λ)` from `CorrugationDensity.corrugation_loop_exists`
with `∫₀¹ p(u) • Λ(u) du = q`, its antiderivative
`W(t) = ∫₀ᵗ (p(u) • Λ(u) - q) du` satisfies `W(0) = W(1) = 0` (exact periodicity),
`W'(t) = p(t) • Λ(t) - q`, and uniform bound `‖W(t)‖ ≤ C` on `[0, 1]`. -/
theorem corrugation_antiderivative_periodic
    (q n₀ : F) (s a dψ_norm b : ℝ)
    (hs : 0 < s) (hq : ‖q‖ = s) (hn₀ : ‖n₀‖ = 1) (horth : inner ℝ q n₀ = 0)
    (ha : 0 < a) (hdψ : 0 < dψ_norm) (hb : 1 < b)
    (hbβ : b * Real.arctan (a * dψ_norm / s) < Real.pi / 2) :
    let β := Real.arctan (a * dψ_norm / s)
    let D := Real.sqrt (s ^ 2 + a ^ 2 * dψ_norm ^ 2)
    let φ := fun u ↦ b * β * Real.sin (2 * Real.pi * u)
    let Λ := fun u ↦ (D * Real.cos (φ u) / s) • q + (D * Real.sin (φ u)) • n₀
    ∃ (p : ℝ → ℝ) (W : ℝ → F),
      ContinuousOn p (Icc 0 1) ∧
      (∀ u ∈ Icc 0 1, 0 < p u) ∧
      (∫ u in (0 : ℝ)..1, p u) = 1 ∧
      W 0 = 0 ∧
      W 1 = 0 ∧
      ContinuousOn W (Icc 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt W (p t • Λ t - q) t) ∧
      (∀ u : ℝ, ‖Λ u‖ ^ 2 = ‖q‖ ^ 2 + a ^ 2 * dψ_norm ^ 2) ∧
      (∀ u : ℝ, D * Real.cos (b * β) ≤ inner ℝ (Λ u) ((1 / s) • q)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖W t‖ ≤ C) := by
  intro β D φ Λ
  obtain ⟨p, hp_cont, hp_pos, hp_int, hΛ_norm, hΛ_mean, hΛ_proj⟩ :=
    corrugation_loop_exists q n₀ s a dψ_norm b hs hq hn₀ horth ha hdψ hb hbβ
  let g : ℝ → F := fun u ↦ p u • Λ u - q
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    have hΛ_cont : ContinuousOn Λ (Icc 0 1) := by
      dsimp only [Λ, φ]; fun_prop
    exact (hp_cont.smul hΛ_cont).sub continuousOn_const
  let W : ℝ → F := fun t ↦ ∫ u in (0 : ℝ)..t, g u
  have hW_cont : ContinuousOn W (Icc 0 1) := by
    have hint : MeasureTheory.IntegrableOn g (Set.uIcc 0 1) MeasureTheory.volume := by
      rw [Set.uIcc_of_le zero_le_one]; exact hg_cont.integrableOn_Icc
    simpa [Set.uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) hint
  refine ⟨p, W, hp_cont, hp_pos, hp_int, ?_, ?_, hW_cont, ?_, hΛ_norm, hΛ_proj, ?_⟩
  · simp [W]
  · -- `W 1 = ∫₀¹ (p u • Λ u - q) du = q - q = 0`
    dsimp only [W, g]
    have hint1 : IntervalIntegrable (fun u ↦ p u • Λ u) MeasureTheory.volume 0 1 := by
      have hΛ_cont : ContinuousOn Λ (Icc 0 1) := by dsimp only [Λ, φ]; fun_prop
      exact (hp_cont.smul hΛ_cont).intervalIntegrable_of_Icc zero_le_one
    have hint2 : IntervalIntegrable (fun _ : ℝ ↦ q) MeasureTheory.volume 0 1 :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_sub hint1 hint2, hΛ_mean, intervalIntegral.integral_const]
    simp
  · -- `HasDerivAt W (g t) t` for `t ∈ Ioo 0 1`
    intro t ht
    have h1 : IntervalIntegrable g MeasureTheory.volume 0 t :=
      (hg_cont.mono (Set.uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩)).intervalIntegrable
    have hcontAt : ContinuousAt g t :=
      hg_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hmeas := hg_cont.stronglyMeasurableAtFilter_nhdsWithin (μ := MeasureTheory.volume)
      measurableSet_Icc t
    rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht.1 ht.2)] at hmeas
    exact intervalIntegral.integral_hasDerivAt_right h1 hmeas hcontAt
  · -- Uniform `C⁰` bound on `W` over `[0, 1]`
    obtain ⟨t₀, _, ht₀max⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩
      hW_cont.norm
    exact ⟨‖W t₀‖, norm_nonneg _, fun t ht ↦ ht₀max ht⟩

/-- Tubular wave extension bound (Eq. (37)): for `G₁(t, r) = A_{u(r)}(t) + λ r n_H(A_{u(r)}(t))`
with `‖∂_r A_{u(r)}‖ ≤ C₁ / (m l)` and `‖d n_H‖ ≤ C₂`, the radial derivative satisfies
`‖∂_r G₁ - λ n_H‖ ≤ (1 + λ l C₂) * C₁ / (m l)`, which is arbitrarily small when `l → 0`
and `m l → ∞`. -/
theorem tubular_wave_radial_error
    (dAu_r nH dnH_dAu : F) (lam r C₁ C₂ m l : ℝ)
    (hlam : 0 ≤ lam) (hr : 0 ≤ r) (hrl : r ≤ 2 * l)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hm : 0 < m) (hl : 0 < l)
    (hdAu : ‖dAu_r‖ ≤ C₁ / (m * l))
    (hdnH : ‖dnH_dAu‖ ≤ C₂ * ‖dAu_r‖) :
    ‖(dAu_r + lam • nH + (lam * r) • dnH_dAu) - lam • nH‖ ≤
      (1 + 2 * lam * l * C₂) * (C₁ / (m * l)) := by
  have heq : (dAu_r + lam • nH + (lam * r) • dnH_dAu) - lam • nH =
      dAu_r + (lam * r) • dnH_dAu := by abel
  rw [heq]
  calc ‖dAu_r + (lam * r) • dnH_dAu‖
      ≤ ‖dAu_r‖ + ‖(lam * r) • dnH_dAu‖ := norm_add_le _ _
    _ = ‖dAu_r‖ + (lam * r) * ‖dnH_dAu‖ := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hlam hr)]
    _ ≤ ‖dAu_r‖ + (lam * r) * (C₂ * ‖dAu_r‖) := by
        gcongr
    _ = (1 + lam * r * C₂) * ‖dAu_r‖ := by ring
    _ ≤ (1 + 2 * lam * l * C₂) * (C₁ / (m * l)) := by
        have h1 : 1 + lam * r * C₂ ≤ 1 + 2 * lam * l * C₂ := by
          have : lam * r * C₂ ≤ lam * (2 * l) * C₂ := by
            have := mul_le_mul_of_nonneg_left hrl hlam
            exact mul_le_mul_of_nonneg_right this hC₂
          linarith
        exact mul_le_mul h1 hdAu (norm_nonneg _) (by positivity)

end CorrugationWaveStep

end PL
