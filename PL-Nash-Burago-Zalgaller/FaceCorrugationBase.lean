module

public import MathlibImports
public import FaceStepBase
public import FaceFold
public import TubeCoherence
public import TransverseFan
public import UniformFan
public import FanProjection
public import JoinNormalization
public import ExteriorRetraction
public import FacePrepFull
public import PolyhedralBridge
public import SimplicialTube
public import CorrugationGlobal
public import Lemma3Global
public import Lemma2Local
public import ActiveGeometry
public import PLTangentFan
public import IncidentFan
public import NormalTransport
public import CompactShort
public import PieceSecant
public import MaximalCommit
public import SimplifiedStep
public import SimplifiedAffineJoin
public import SimplifiedStrip
public import RankMarks
public import JoinedFaceCommit
public import FacePreparationCommit

@[expose] public section

/-!
# Concrete Single-Face Skeleton Transition (`FaceStep.lean`)

Top-down implementation of `faceStep_addFace : SkeletonState X N → SkeletonState X N`
for adding a minimal unprocessed face `τ ∈ X.K.faces \ st.S` (whose proper faces are
already in `st.S`) when `n < N`.

- An isolated (maximal) vertex is handled by `faceStep_isolated_vertex`.
- For the other faces, the global gluing obligations are isolated into four explicit
  helper lemmas:
  1. `faceStep_tubular_and_prep` (§7): coherent tubular coordinates across cofaces +
     global `ContDiffOn ℝ 2` face preparation with Eq. (33) metric defect bound `< ζ²`.
  2. `faceStep_lemma3_extension` (§8, proved in FaceFold): relative exact face folding.
     The transverse wedge and contact estimates are not asserted by its interface.
  3. `faceStep_mollified_strip_and_injectivity` (§§9–12): Bochner-mollified strip
     transition, bad-set measure bound, link restoration, and §12 local injectivity /
     embedding preservation.
  4. `faceStep_top_simplex_hyperplanes` (§13): maximal-simplex `Lemma1` + Lemma 3 +
     hyperplane arrangement for `SimplicialRefinement.piecewiseAffine_isometry_of_hyperplanes`.
-/

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Set Metric Topology Geometry

namespace PL

section FaceStepData

/-!
## The Four Isolated Global Gluing Lemmas (for non-isolated faces)
-/

/-- Smooth 1-periodic antiderivative of any 1-periodic zero-mean `C¹` function `g : ℝ → F`:
`W(t) = ∫₀ᵗ g(u) du` is `1`-periodic, `ContDiff ℝ 2` on all of `ℝ`, bounded on `ℝ`,
and satisfies `HasDerivAt W (g t) t` at every `t : ℝ`. -/
theorem smooth_periodic_antiderivative {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (g : ℝ → F) (hg_smooth : ContDiff ℝ 1 g)
    (hg_per : Function.Periodic g 1)
    (hg_zero : (∫ u in (0 : ℝ)..1, g u) = 0) :
    let W : ℝ → F := fun t ↦ ∫ u in (0 : ℝ)..t, g u
    Function.Periodic W 1 ∧
    ContDiff ℝ 2 W ∧
    (∀ t : ℝ, HasDerivAt W (g t) t) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖W t‖ ≤ C) := by
  intro W
  have hg_cont : Continuous g := hg_smooth.continuous
  have hderiv : ∀ t : ℝ, HasDerivAt W (g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable 0 t)
      hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hg_cont.continuousAt
  have hper : Function.Periodic W 1 := by
    intro t
    dsimp only [W]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) t (t + 1))
    rw [← hsplit]
    have hshift : (∫ u in t..(t + 1), g u) = ∫ u in (0 : ℝ)..1, g u := by
      simpa using hg_per.intervalIntegral_add_eq t 0
    rw [hshift, hg_zero, add_zero]
  have hC2 : ContDiff ℝ 2 W := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hderiv t).differentiableAt, ?_⟩
    have hderiv_eq : deriv W = g := funext fun t ↦ (hderiv t).deriv
    rw [hderiv_eq]
    exact ⟨fun h ↦ by simp at h, hg_smooth⟩
  have hW_cont : Continuous W := hC2.continuous
  obtain ⟨t₀, _, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩ hW_cont.norm.continuousOn
  have hbdd : ∀ t : ℝ, ‖W t‖ ≤ ‖W t₀‖ := by
    intro t
    have hper_z : W t = W (Int.fract t) := by
      have h1 : t = Int.fract t + (⌊t⌋ : ℝ) * 1 := by
        rw [mul_one, Int.fract_add_floor]
      conv_lhs => rw [h1]
      exact hper.int_mul ⌊t⌋ (Int.fract t)
    rw [hper_z]
    exact ht₀_max ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  exact ⟨hper, hC2, hderiv, ‖W t₀‖, norm_nonneg _, hbdd⟩

/-- Smooth 1-periodic reparametrized corrugation antiderivative (§7, Eq. (36)):
given `q, n₀ : F` orthogonal with `‖q‖ = s > 0`, `‖n₀‖ = 1`, `a > 0`, `dψ_norm > 0`,
`b > 1`, and `b * arctan(a * dψ_norm / s) < π / 2`, there exists a `C²` 1-periodic
function `W : ℝ → F` and a `C¹` 1-periodic loop `Λ̃ : ℝ → F` such that:
1. `ContDiff ℝ 2 W`, `Function.Periodic W 1`, and `∃ C ≥ 0, ∀ t, ‖W t‖ ≤ C`,
2. `∀ t : ℝ, HasDerivAt W (Λ̃ t - q) t`,
3. `∀ t : ℝ, ‖Λ̃ t‖ ^ 2 = ‖q‖ ^ 2 + a ^ 2 * dψ_norm ^ 2`,
4. `∀ t : ℝ, √(s² + a² dψ_norm²) * cos(b β) ≤ inner ℝ (Λ̃ t) ((1 / s) • q)`. -/
theorem corrugation_loop_C2 {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (q n₀ : F) (s a dψ_norm b : ℝ)
    (hs : 0 < s) (hq : ‖q‖ = s) (hn₀ : ‖n₀‖ = 1) (horth : inner ℝ q n₀ = 0)
    (ha : 0 < a) (hdψ : 0 < dψ_norm) (hb : 1 < b)
    (hbβ : b * Real.arctan (a * dψ_norm / s) < Real.pi / 2) :
    let β := Real.arctan (a * dψ_norm / s)
    let D := Real.sqrt (s ^ 2 + a ^ 2 * dψ_norm ^ 2)
    ∃ (W Λ_rep : ℝ → F),
      ContDiff ℝ 2 W ∧
      Function.Periodic W 1 ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖W t‖ ≤ C) ∧
      (∀ t : ℝ, HasDerivAt W (Λ_rep t - q) t) ∧
      (∀ t : ℝ, ‖Λ_rep t‖ ^ 2 = ‖q‖ ^ 2 + a ^ 2 * dψ_norm ^ 2) ∧
      (∀ t : ℝ, D * Real.cos (b * β) ≤ inner ℝ (Λ_rep t) ((1 / s) • q)) := by
  intro β D
  have hβ_pos : 0 < β := Real.arctan_pos.mpr (by positivity)
  obtain ⟨c, ⟨hp_int, hcos, hsin⟩, _⟩ := corrugation_density_inversion hb hβ_pos hbβ
  have hH_C1 : ContDiff ℝ 1 (corrugProfile b β) := by
    unfold corrugProfile; fun_prop
  have hZpos : 0 < tiltZ (corrugProfile b β) c :=
    tiltZ_pos hH_C1.continuous.continuousOn c
  let p : ℝ → ℝ := fun u ↦ Real.exp (c * corrugProfile b β u) / tiltZ (corrugProfile b β) c
  have hp_C1 : ContDiff ℝ 1 p := by
    dsimp only [p]
    exact (Real.contDiff_exp.comp (contDiff_const.mul hH_C1)).div_const _
  have hp_cont : Continuous p := hp_C1.continuous
  have hp_pos : ∀ u : ℝ, 0 < p u := fun u ↦ div_pos (Real.exp_pos _) hZpos
  have hp_per : Function.Periodic p 1 := by
    intro u
    dsimp only [p, corrugProfile]
    have hsin_per : Real.sin (2 * Real.pi * (u + 1)) = Real.sin (2 * Real.pi * u) := by
      rw [mul_add, mul_one, Real.sin_add_two_pi]
    rw [hsin_per]
  -- CDF `Φ(u) = ∫₀ᵘ p(τ) dτ`: strictly increasing `C²` diffeomorphism `ℝ → ℝ` with `Φ(u + 1) = Φ(u) + 1`.
  let Φ : ℝ → ℝ := fun u ↦ ∫ τ in (0 : ℝ)..u, p τ
  have hΦ_deriv : ∀ u : ℝ, HasDerivAt Φ (p u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right
      (hp_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 u)
      hp_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hp_cont.continuousAt
  have hΦ_strictMono : StrictMono Φ :=
    strictMono_of_deriv_pos fun u ↦ by rw [(hΦ_deriv u).deriv]; exact hp_pos u
  have hΦ_add1 : ∀ u : ℝ, Φ (u + 1) = Φ u + 1 := fun u ↦ by
    dsimp only [Φ]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hp_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 u)
      (hp_cont.intervalIntegrable (μ := MeasureTheory.volume) u (u + 1))
    rw [← hsplit]
    have hshift : (∫ τ in u..(u + 1), p τ) = ∫ τ in (0 : ℝ)..1, p τ := by
      simpa using hp_per.intervalIntegral_add_eq u 0
    rw [hshift, hp_int]
  have hΦ_0 : Φ 0 = 0 := by simp [Φ]
  have hΦ_1 : Φ 1 = 1 := by simpa [hΦ_0] using hΦ_add1 0
  have hΦ_int : ∀ k : ℤ, Φ (k : ℝ) = (k : ℝ) := by
    intro k
    induction k using Int.induction_on with
    | zero => simpa using hΦ_0
    | succ n ih =>
      push_cast at ih ⊢; rw [hΦ_add1, ih]
    | pred n ih =>
      have h1 := hΦ_add1 (-(n : ℝ) - 1)
      have h2 : -(n : ℝ) - 1 + 1 = -(n : ℝ) := by ring
      push_cast at ih ⊢
      rw [h2, ih] at h1
      linarith
  have hΦ_surj : Function.Surjective Φ := by
    intro v
    have hcont : Continuous Φ := continuous_iff_continuousAt.mpr fun u ↦ (hΦ_deriv u).continuousAt
    let k : ℤ := ⌊v⌋
    have hlo : Φ (k : ℝ) ≤ v := by rw [hΦ_int]; exact Int.floor_le v
    have hhi : v ≤ Φ ((k + 1 : ℤ) : ℝ) := by
      rw [hΦ_int]; push_cast; exact (Int.lt_floor_add_one v).le
    have hkle : (k : ℝ) ≤ ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
    obtain ⟨u, _, hu⟩ := intermediate_value_Icc hkle hcont.continuousOn ⟨hlo, hhi⟩
    exact ⟨u, hu⟩
  let eΦ : ℝ ≃ₜ ℝ := (hΦ_strictMono.orderIsoOfSurjective Φ hΦ_surj).toHomeomorph
  let Ψ : ℝ → ℝ := eΦ.symm
  have hΦΨ : ∀ v, Φ (Ψ v) = v := fun v ↦ eΦ.apply_symm_apply v
  have hΨΦ : ∀ u, Ψ (Φ u) = u := fun u ↦ eΦ.symm_apply_apply u
  have hΨ_add1 : ∀ v, Ψ (v + 1) = Ψ v + 1 := fun v ↦ by
    apply hΦ_strictMono.injective
    rw [hΦΨ, hΦ_add1, hΦΨ]
  have hΨ_cont : Continuous Ψ := eΦ.symm.continuous
  have hΨ_deriv : ∀ v : ℝ, HasDerivAt Ψ (p (Ψ v))⁻¹ v := fun v ↦ by
    have h1 : HasDerivAt Φ (p (Ψ v)) (Ψ v) := hΦ_deriv (Ψ v)
    have hne : p (Ψ v) ≠ 0 := (hp_pos _).ne'
    exact HasDerivAt.of_local_left_inverse (g := Ψ) (f := Φ) (a := v)
      hΨ_cont.continuousAt h1 hne (Filter.Eventually.of_forall hΦΨ)
  have hΨ_C1 : ContDiff ℝ 1 Ψ := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun v ↦ (hΨ_deriv v).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [show (↑(0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero]
    have hderiv_eq : deriv Ψ = fun v ↦ (p (Ψ v))⁻¹ := funext fun v ↦ (hΨ_deriv v).deriv
    rw [hderiv_eq]
    exact (hp_cont.comp hΨ_cont).inv₀ fun v ↦ (hp_pos _).ne'
  -- Define the reparametrized loop `Λ_rep(v) = Λ(Ψ v)`.
  let φ : ℝ → ℝ := fun u ↦ b * β * Real.sin (2 * Real.pi * u)
  let Λ : ℝ → F := fun u ↦ (D * Real.cos (φ u) / s) • q + (D * Real.sin (φ u)) • n₀
  let Λ_rep : ℝ → F := fun v ↦ Λ (Ψ v)
  have hΛ_C1 : ContDiff ℝ 1 Λ := by
    dsimp only [Λ, φ]; fun_prop
  have hΛ_rep_C1 : ContDiff ℝ 1 Λ_rep := hΛ_C1.comp hΨ_C1
  have hΛ_rep_per : Function.Periodic Λ_rep 1 := fun v ↦ by
    dsimp only [Λ_rep, Λ, φ]
    rw [hΨ_add1 v, mul_add, mul_one, Real.sin_add_two_pi]
  -- Exact mean `∫₀¹ Λ_rep(v) dv = q` by scalar substitution `v = Φ(u)` on each component!
  have hΛ_rep_mean : (∫ v in (0 : ℝ)..1, Λ_rep v) = q := by
    have hcos_sub : (∫ v in (0 : ℝ)..1, Real.cos (φ (Ψ v))) = Real.cos β := by
      have hsub := intervalIntegral.integral_comp_mul_deriv
        (a := (0 : ℝ)) (b := 1) (f := Φ) (f' := p)
        (g := fun v ↦ Real.cos (φ (Ψ v)))
        (fun u _ ↦ hΦ_deriv u) hp_cont.continuousOn
        (by dsimp only [φ]; fun_prop : Continuous fun v ↦ Real.cos (φ (Ψ v)))
      rw [hΦ_0, hΦ_1] at hsub
      rw [← hsub]
      have hsimp : (fun x ↦ ((fun v ↦ Real.cos (φ (Ψ v))) ∘ Φ) x * p x) =
          fun u ↦ Real.cos (φ u) * p u := by
        ext u; simp [hΨΦ]
      rw [hsimp]
      exact hcos
    have hsin_sub : (∫ v in (0 : ℝ)..1, Real.sin (φ (Ψ v))) = 0 := by
      have hsub := intervalIntegral.integral_comp_mul_deriv
        (a := (0 : ℝ)) (b := 1) (f := Φ) (f' := p)
        (g := fun v ↦ Real.sin (φ (Ψ v)))
        (fun u _ ↦ hΦ_deriv u) hp_cont.continuousOn
        (by dsimp only [φ]; fun_prop : Continuous fun v ↦ Real.sin (φ (Ψ v)))
      rw [hΦ_0, hΦ_1] at hsub
      rw [← hsub]
      have hsimp : (fun x ↦ ((fun v ↦ Real.sin (φ (Ψ v))) ∘ Φ) x * p x) =
          fun u ↦ Real.sin (φ u) * p u := by
        ext u; simp [hΨΦ]
      rw [hsimp]
      exact hsin
    have hcos_β : Real.cos β = s / D := by
      have h1 := Real.cos_arctan (a * dψ_norm / s)
      rw [show β = Real.arctan (a * dψ_norm / s) from rfl, h1]
      have hsq : 1 + (a * dψ_norm / s) ^ 2 = (s ^ 2 + a ^ 2 * dψ_norm ^ 2) / s ^ 2 := by
        field_simp [hs.ne']
      rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hs.le, one_div_div]
    have hfun : Λ_rep =
        fun v ↦ ((D / s) * Real.cos (φ (Ψ v))) • q + (D * Real.sin (φ (Ψ v))) • n₀ := by
      ext v; dsimp only [Λ_rep, Λ]; congr 1 <;> congr 1 <;> ring
    have hint1 : IntervalIntegrable (fun v ↦ ((D / s) * Real.cos (φ (Ψ v))) • q)
        MeasureTheory.volume 0 1 :=
      (by dsimp only [φ]; fun_prop : Continuous fun v ↦ ((D / s) * Real.cos (φ (Ψ v))) • q).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun v ↦ (D * Real.sin (φ (Ψ v))) • n₀)
        MeasureTheory.volume 0 1 :=
      (by dsimp only [φ]; fun_prop : Continuous fun v ↦ (D * Real.sin (φ (Ψ v))) • n₀).intervalIntegrable 0 1
    rw [hfun, intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hcos_sub, hsin_sub, mul_zero, zero_smul, add_zero, hcos_β]
    have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
    rw [show (D / s) * (s / D) = 1 by field_simp [hs.ne', hD_pos.ne'], one_smul]
  have hg_zero : (∫ v in (0 : ℝ)..1, (Λ_rep v - q)) = 0 := by
    rw [intervalIntegral.integral_sub (hΛ_rep_C1.continuous.intervalIntegrable 0 1) intervalIntegrable_const,
      hΛ_rep_mean, intervalIntegral.integral_const]
    simp
  obtain ⟨hW_per, hW_C2, hW_deriv, hW_bdd⟩ :=
    smooth_periodic_antiderivative (fun v ↦ Λ_rep v - q) (hΛ_rep_C1.sub contDiff_const)
      (fun v ↦ by dsimp; rw [hΛ_rep_per v]) hg_zero
  refine ⟨_, Λ_rep, hW_C2, hW_per, hW_bdd, hW_deriv, fun t ↦ ?_, fun t ↦ ?_⟩
  · exact corrugation_leading_metric q n₀ s a dψ_norm (φ (Ψ t)) hs hq hn₀ horth
  · dsimp only [Λ_rep, Λ]
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hq, real_inner_comm q n₀, horth]
    simp only [mul_zero, add_zero, conj_trivial]
    have hsimp : D * Real.cos (φ (Ψ t)) / s * (1 / s * s ^ 2) = D * Real.cos (φ (Ψ t)) := by
      field_simp [hs.ne']
    rw [hsimp]
    have habs : |φ (Ψ t)| ≤ b * β := by
      dsimp only [φ]
      rw [abs_mul, abs_of_pos (mul_pos (by linarith) hβ_pos)]
      exact mul_le_of_le_one_right (mul_pos (by linarith) hβ_pos).le (Real.abs_sin_le_one _)
    have hcos_ge : Real.cos (b * β) ≤ Real.cos (φ (Ψ t)) := by
      rw [← Real.cos_abs (φ (Ψ t))]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, habs.trans (by linarith [Real.pi_pos])⟩
        ⟨(mul_pos (by linarith) hβ_pos).le, by linarith [Real.pi_pos]⟩ habs
    exact mul_le_mul_of_nonneg_left hcos_ge (Real.sqrt_nonneg _)

/-- Exact Fréchet derivative of a localized `C²` corrugation wave
`V_m(x) = V(x) + m⁻¹ • (φ x • W (m * ψ x))` at any `x ∈ Ω`. -/
theorem localized_wave_hasFDerivAt {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (V : E → F) (dV : E →L[ℝ] F)
    (φ : E → ℝ) (dφ : E →L[ℝ] ℝ)
    (W : ℝ → F) (dW : F) (ψ : E →L[ℝ] ℝ) (m : ℝ) (hm : m ≠ 0) (x : E)
    (hV : HasFDerivAt V dV x)
    (hφ : HasFDerivAt φ dφ x)
    (hW : HasDerivAt W dW (m * ψ x)) :
    HasFDerivAt (fun y ↦ V y + m⁻¹ • (φ y • W (m * ψ y)))
      (dV + (φ x • (ψ.smulRight dW)) + m⁻¹ • (dφ.smulRight (W (m * ψ x)))) x := by
  have hψ : HasFDerivAt (fun y ↦ m * ψ y) (m • ψ) x := by
    have h1 := (ψ.hasFDerivAt (x := x)).const_smul m
    exact h1
  have hWcomp : HasFDerivAt (fun y ↦ W (m * ψ y)) ((m • ψ).smulRight dW) x := by
    have hcomp := hW.hasFDerivAt.comp x hψ
    have heq : ContinuousLinearMap.toSpanSingleton ℝ dW ∘L (m • ψ) = (m • ψ).smulRight dW := by
      ext v; rfl
    rwa [heq] at hcomp
  have hprod : HasFDerivAt (fun y ↦ φ y • W (m * ψ y))
      (φ x • ((m • ψ).smulRight dW) + dφ.smulRight (W (m * ψ x))) x :=
    hφ.smul hWcomp
  have hscaled := hprod.const_smul m⁻¹
  have hsum := hV.add hscaled
  have hderiv_eq : dV + m⁻¹ • (φ x • ((m • ψ).smulRight dW) + dφ.smulRight (W (m * ψ x))) =
      dV + (φ x • (ψ.smulRight dW)) + m⁻¹ • (dφ.smulRight (W (m * ψ x))) := by
    ext v
    change dV v + m⁻¹ • (φ x • ((m * ψ v) • dW) + dφ v • W (m * ψ x)) =
      dV v + φ x • (ψ v • dW) + m⁻¹ • (dφ v • W (m * ψ x))
    rw [smul_add, smul_smul, smul_smul, smul_smul]
    have h1 : m⁻¹ * φ x * (m * ψ v) = φ x * ψ v := by field_simp [hm]
    rw [h1, add_assoc, smul_smul]
  rwa [hderiv_eq] at hsum

/-- Leading metric identity & convexity upper bound for a localized corrugation wave (§7, Eq. (36)):
decompose `dV h = w_ker + (ψ h) • q` where `w_ker ⊥ q` and `w_ker ⊥ n₀`, with `Λ_v` lying
in `span{q, n₀}` and `‖Λ_v‖² = ‖q‖² + a²`. Then for any bump weight `t ∈ [0, 1]`:
1. At `t = 1` (full wave): `‖dV h + (ψ h) • (Λ_v - q)‖² = ‖dV h‖² + a² * (ψ h)²`.
2. For all `t ∈ [0, 1]` (transition):
   `‖dV h + (t * ψ h) • (Λ_v - q)‖² ≤ ‖dV h‖² + t * a² * (ψ h)² ≤ ‖dV h‖² + a² * (ψ h)²`. -/
theorem localized_wave_leading_metric_bound {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (w_ker q Λ_v : F) (ψh a t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h_orth_q : inner ℝ w_ker q = 0)
    (h_orth_Λ : inner ℝ w_ker Λ_v = 0)
    (hΛ_norm : ‖Λ_v‖ ^ 2 = ‖q‖ ^ 2 + a ^ 2) :
    let dVh := w_ker + ψh • q
    ‖dVh + (t * ψh) • (Λ_v - q)‖ ^ 2 ≤ ‖dVh‖ ^ 2 + t * a ^ 2 * ψh ^ 2 ∧
    (t = 1 → ‖dVh + (t * ψh) • (Λ_v - q)‖ ^ 2 = ‖dVh‖ ^ 2 + a ^ 2 * ψh ^ 2) := by
  intro dVh
  have hdVh_sq : ‖dVh‖ ^ 2 = ‖w_ker‖ ^ 2 + ψh ^ 2 * ‖q‖ ^ 2 := by
    dsimp only [dVh]
    rw [norm_add_sq_real, inner_smul_right, h_orth_q, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp
  have hcomb : dVh + (t * ψh) • (Λ_v - q) = w_ker + ψh • ((1 - t) • q + t • Λ_v) := by
    dsimp only [dVh]; module
  have horth_comb : inner ℝ w_ker (ψh • ((1 - t) • q + t • Λ_v)) = 0 := by
    rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, h_orth_q, h_orth_Λ]
    simp
  have hlhs_sq : ‖dVh + (t * ψh) • (Λ_v - q)‖ ^ 2 =
      ‖w_ker‖ ^ 2 + ψh ^ 2 * ‖(1 - t) • q + t • Λ_v‖ ^ 2 := by
    rw [hcomb, norm_add_sq_real, horth_comb, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp
  -- Convexity of `‖·‖²`: `‖(1 - t) q + t Λ_v‖² ≤ (1 - t) ‖q‖² + t ‖Λ_v‖² = ‖q‖² + t a²`.
  have hconv : ‖(1 - t) • q + t • Λ_v‖ ^ 2 ≤ ‖q‖ ^ 2 + t * a ^ 2 := by
    have hdiff : (1 - t) * ‖q‖ ^ 2 + t * ‖Λ_v‖ ^ 2 - ‖(1 - t) • q + t • Λ_v‖ ^ 2 =
        t * (1 - t) * ‖q - Λ_v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, conj_trivial]
      ring
    have hnn : 0 ≤ t * (1 - t) * ‖q - Λ_v‖ ^ 2 :=
      mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg _)
    rw [hΛ_norm] at hdiff
    linarith
  constructor
  · rw [hlhs_sq, hdVh_sq]
    nlinarith [sq_nonneg ψh]
  · rintro rfl
    rw [hlhs_sq, hdVh_sq]
    simp [hΛ_norm]; ring

/-- Single localized `C²` Nash–Kuiper corrugation step (§7, Eq. (36)) in `PL.𝔼 n → PL.𝔼 N`
(`n < N`): given `V` (`ContDiffOn ℝ 2 V Ω`, `IsOpen Ω`), an immersion point `x₀ ∈ Ω`
(`Function.Injective (fderiv ℝ V x₀)`), a unit direction `u : PL.𝔼 n` (`‖u‖ = 1`),
a `C²` bump `φ : PL.𝔼 n → ℝ` with `‖fderiv ℝ φ x‖ ≤ C_φ` and `0 ≤ φ x ≤ 1`,
an amplitude `a > 0`, and tolerances `ε_C0 > 0`, `ε_deriv > 0`, there exists a `C²` map
`V_new : PL.𝔼 n → PL.𝔼 N` and vectors `q : PL.𝔼 N`, `Λ_rep : ℝ → PL.𝔼 N`, `m > 0` such that:
1. `ContDiffOn ℝ 2 V_new Ω`,
2. `∀ x, ‖V_new x - V x‖ < ε_C0`,
3. `∀ x, φ x = 0 → V_new x = V x`,
4. `∀ t, ‖Λ_rep t‖ ^ 2 = ‖q‖ ^ 2 + a ^ 2`,
5. For every `x ∈ Ω` and `v : PL.𝔼 n`, the derivative of `V_new` differs from the leading
   corrugation derivative `fderiv ℝ V x v + (φ x * ⟨u, v⟩) • (Λ_rep (m ⟨u, x⟩) - q)`
   by at most `ε_deriv * ‖v‖`. -/
theorem single_chart_corrugation_step {n N : ℕ} (hcodim : n < N)
    (Ω : Set (PL.𝔼 n)) (hΩ : IsOpen Ω)
    (V : PL.𝔼 n → PL.𝔼 N) (hV : ContDiffOn ℝ 2 V Ω)
    (x₀ : PL.𝔼 n) (hx₀ : x₀ ∈ Ω)
    (himm : Function.Injective (fderiv ℝ V x₀))
    (u : PL.𝔼 n) (hu : ‖u‖ = 1)
    (φ : PL.𝔼 n → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hφ_bounds : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (C_φ : ℝ) (hCφ : 0 ≤ C_φ) (hφ_deriv : ∀ x, ‖fderiv ℝ φ x‖ ≤ C_φ)
    (a ε_C0 ε_deriv : ℝ) (ha : 0 < a) (hε0 : 0 < ε_C0) (hεd : 0 < ε_deriv) :
    ∃ (V_new : PL.𝔼 n → PL.𝔼 N) (q : PL.𝔼 N) (Λ_rep : ℝ → PL.𝔼 N) (m : ℝ),
      0 < m ∧
      ContDiffOn ℝ 2 V_new Ω ∧
      (∀ x, ‖V_new x - V x‖ < ε_C0) ∧
      (∀ x, φ x = 0 → V_new x = V x) ∧
      (∀ t, ‖Λ_rep t‖ ^ 2 = ‖q‖ ^ 2 + a ^ 2) ∧
      (∀ x ∈ Ω, ∀ v : PL.𝔼 n,
        ‖fderiv ℝ V_new x v -
          (fderiv ℝ V x v + (φ x * inner ℝ u v) • (Λ_rep (m * inner ℝ u x) - q))‖ ≤
          ε_deriv * ‖v‖) := by
  let ψ : PL.𝔼 n →L[ℝ] ℝ := innerSL ℝ u
  let A₀ : PL.𝔼 n →L[ℝ] PL.𝔼 N := fderiv ℝ V x₀
  -- Decompose `A₀ u = v_par + q` where `q ⊥ A₀ '' (ker ψ)`.
  let S_ker : Submodule ℝ (PL.𝔼 N) := Submodule.map A₀.toLinearMap (LinearMap.ker ψ.toLinearMap)
  let q : PL.𝔼 N := (S_kerᗮ.orthogonalProjectionOnto (A₀ u) : PL.𝔼 N)
  have hq_ne : q ≠ 0 := by
    intro hq0
    have hmem : A₀ u ∈ S_ker := by
      have h0 : S_kerᗮ.orthogonalProjectionOnto (A₀ u) = 0 := Subtype.ext hq0
      rw [Submodule.orthogonalProjectionOnto_eq_zero_iff] at h0
      rwa [Submodule.orthogonal_orthogonal] at h0
    obtain ⟨w, hw_ker, hw_eq⟩ := hmem
    have hu_eq_w : w = u := himm hw_eq
    rw [hu_eq_w] at hw_ker
    have hψu : ψ u = 0 := hw_ker
    simp only [ψ, innerSL_apply_apply, real_inner_self_eq_norm_sq, hu, one_pow] at hψu
    norm_num at hψu
  have hs_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq_ne
  -- Unit normal `n₀` orthogonal to the entire range of `A₀` (hence orthogonal to `q`!).
  obtain ⟨n₀, hn₀_unit, hn₀_orth⟩ := exists_unit_orthogonal_of_lt hcodim A₀.toLinearMap
  have hq_orth_n₀ : inner ℝ q n₀ = 0 := by
    have hA₀_u : A₀ u = (S_ker.orthogonalProjectionOnto (A₀ u) : PL.𝔼 N) + q := by
      have h1 : A₀ u - (S_ker.orthogonalProjectionOnto (A₀ u) : PL.𝔼 N) ∈ S_kerᗮ := by
        rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff, map_sub,
          Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, sub_self]
      have h2 : S_kerᗮ.orthogonalProjectionOnto (A₀ u) =
          ⟨A₀ u - (S_ker.orthogonalProjectionOnto (A₀ u) : PL.𝔼 N), h1⟩ := by
        have hsum : A₀ u = (S_ker.orthogonalProjectionOnto (A₀ u) : PL.𝔼 N) +
            (A₀ u - (S_ker.orthogonalProjectionOnto (A₀ u) : PL.𝔼 N)) := by abel
        conv_lhs => rw [hsum]
        rw [map_add,
          Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
            (S_ker.le_orthogonal_orthogonal (S_ker.orthogonalProjectionOnto (A₀ u)).2),
          zero_add]
        exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, h1⟩
      have hq_eq : q = A₀ u - (S_ker.orthogonalProjectionOnto (A₀ u) : PL.𝔼 N) :=
        congrArg Subtype.val h2
      rw [hq_eq]; abel
    have hS_in_range : (S_ker.orthogonalProjectionOnto (A₀ u) : PL.𝔼 N) ∈ LinearMap.range A₀.toLinearMap := by
      obtain ⟨w, _, hw⟩ := (S_ker.orthogonalProjectionOnto (A₀ u)).2
      exact ⟨w, hw⟩
    obtain ⟨w, hw⟩ := hS_in_range
    have h1 : inner ℝ (A₀ u) n₀ = 0 := hn₀_orth u
    have h2 : inner ℝ (A₀.toLinearMap w) n₀ = 0 := hn₀_orth w
    rw [hA₀_u, inner_add_left, ← hw, h2, zero_add] at h1
    exact h1
  -- Pick `b > 1` with `b * arctan(a / ‖q‖) < π / 2`.
  have hβ_pos : 0 < Real.arctan (a / ‖q‖) := Real.arctan_pos.mpr (div_pos ha hs_pos)
  have hβ_lt : Real.arctan (a / ‖q‖) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  let b : ℝ := (1 + (Real.pi / 2) / Real.arctan (a / ‖q‖)) / 2
  have hb_gt1 : 1 < b := by
    dsimp only [b]
    have h1 : 1 < (Real.pi / 2) / Real.arctan (a / ‖q‖) := (one_lt_div hβ_pos).mpr hβ_lt
    linarith
  have hbβ : b * Real.arctan (a * 1 / ‖q‖) < Real.pi / 2 := by
    rw [mul_one]
    dsimp only [b]
    have h1 : (1 + Real.pi / 2 / Real.arctan (a / ‖q‖)) / 2 * Real.arctan (a / ‖q‖) =
        (Real.arctan (a / ‖q‖) + Real.pi / 2) / 2 := by
      field_simp [hβ_pos.ne']
    rw [h1]
    linarith
  obtain ⟨W, Λ_rep, hW_C2, _, ⟨C_W, hCW_nn, hW_bdd⟩, hW_deriv, hΛ_norm, _⟩ :=
    corrugation_loop_C2 q n₀ ‖q‖ a 1 b hs_pos rfl hn₀_unit hq_orth_n₀ ha zero_lt_one hb_gt1 hbβ
  -- Choose frequency `m > 0` large enough for both `C⁰` bound `C_W / m < ε_C0` and
  -- derivative error bound `C_φ * C_W / m ≤ ε_deriv`.
  let m : ℝ := max ((C_W + 1) / ε_C0) ((C_φ * C_W + 1) / ε_deriv)
  have hm_pos : 0 < m := lt_of_lt_of_le (div_pos (by linarith) hε0) (le_max_left _ _)
  let V_new : PL.𝔼 n → PL.𝔼 N := fun x ↦ V x + m⁻¹ • (φ x • W (m * ψ x))
  refine ⟨V_new, q, Λ_rep, m, hm_pos, ?_, ?_, ?_, ?_, ?_⟩
  · -- `ContDiffOn ℝ 2 V_new Ω`
    have hpert : ContDiff ℝ 2 (fun x : PL.𝔼 n ↦ m⁻¹ • (φ x • W (m * ψ x))) := by
      have hψ_C2 : ContDiff ℝ 2 (fun x : PL.𝔼 n ↦ m * ψ x) :=
        contDiff_const.mul ψ.contDiff
      exact (hφ.smul (hW_C2.comp hψ_C2)).const_smul m⁻¹
    exact hV.add hpert.contDiffOn
  · -- `∀ x, ‖V_new x - V x‖ < ε_C0`
    intro x
    have hsub : V_new x - V x = m⁻¹ • (φ x • W (m * ψ x)) := by dsimp only [V_new]; abel
    rw [hsub, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le),
      Real.norm_of_nonneg (hφ_bounds x).1]
    have h1 : φ x * ‖W (m * ψ x)‖ ≤ C_W := by
      calc φ x * ‖W (m * ψ x)‖
          ≤ 1 * C_W := mul_le_mul (hφ_bounds x).2 (hW_bdd _) (norm_nonneg _) zero_le_one
        _ = C_W := one_mul _
    have h2 : m⁻¹ * (φ x * ‖W (m * ψ x)‖) ≤ m⁻¹ * C_W :=
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hm_pos.le)
    have hm_ge : (C_W + 1) / ε_C0 ≤ m := le_max_left _ _
    have h3 : m⁻¹ * C_W < ε_C0 := by
      rw [inv_mul_eq_div, div_lt_iff₀ hm_pos]
      have := (div_le_iff₀ hε0).mp hm_ge
      linarith
    exact h2.trans_lt h3
  · -- `∀ x, φ x = 0 → V_new x = V x`
    intro x hφ0
    simp [V_new, hφ0]
  · -- `∀ t, ‖Λ_rep t‖ ^ 2 = ‖q‖ ^ 2 + a ^ 2`
    intro t; simpa using hΛ_norm t
  · -- Derivative error bound `≤ ε_deriv * ‖v‖`
    intro x hx v
    have hV_diff : HasFDerivAt V (fderiv ℝ V x) x :=
      (hV.differentiableOn (by norm_num) x hx).differentiableAt (hΩ.mem_nhds hx) |>.hasFDerivAt
    have hφ_diff : HasFDerivAt φ (fderiv ℝ φ x) x :=
      (hφ.differentiable (by norm_num) x).hasFDerivAt
    have hVnew_diff := localized_wave_hasFDerivAt V (fderiv ℝ V x) φ (fderiv ℝ φ x)
      W (Λ_rep (m * ψ x) - q) ψ m hm_pos.ne' x hV_diff hφ_diff (hW_deriv (m * ψ x))
    rw [hVnew_diff.fderiv]
    have hsub : (fderiv ℝ V x + φ x • ψ.smulRight (Λ_rep (m * ψ x) - q) +
        m⁻¹ • (fderiv ℝ φ x).smulRight (W (m * ψ x))) v -
        (fderiv ℝ V x v + (φ x * inner ℝ u v) • (Λ_rep (m * inner ℝ u x) - q)) =
        m⁻¹ • ((fderiv ℝ φ x v) • W (m * ψ x)) := by
      change (fderiv ℝ V x v + φ x • (ψ v • (Λ_rep (m * ψ x) - q)) +
          m⁻¹ • ((fderiv ℝ φ x v) • W (m * ψ x))) -
        (fderiv ℝ V x v + (φ x * ψ v) • (Λ_rep (m * ψ x) - q)) =
        m⁻¹ • ((fderiv ℝ φ x v) • W (m * ψ x))
      rw [smul_smul]; abel
    rw [hsub, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le),
      Real.norm_eq_abs]
    have h1 : |fderiv ℝ φ x v| * ‖W (m * ψ x)‖ ≤ C_φ * C_W * ‖v‖ := by
      have hd : |fderiv ℝ φ x v| ≤ C_φ * ‖v‖ := by
        simpa [Real.norm_eq_abs] using
          ((fderiv ℝ φ x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hφ_deriv x) (norm_nonneg v))
      calc |fderiv ℝ φ x v| * ‖W (m * ψ x)‖
          ≤ (C_φ * ‖v‖) * C_W := mul_le_mul hd (hW_bdd _) (norm_nonneg _) (mul_nonneg hCφ (norm_nonneg v))
        _ = C_φ * C_W * ‖v‖ := by ring
    have hm_ge : (C_φ * C_W + 1) / ε_deriv ≤ m := le_max_right _ _
    have h2 : m⁻¹ * (C_φ * C_W) ≤ ε_deriv := by
      rw [inv_mul_eq_div, div_le_iff₀ hm_pos]
      have := (div_le_iff₀ hεd).mp hm_ge
      linarith
    calc m⁻¹ * (|fderiv ℝ φ x v| * ‖W (m * ψ x)‖)
        ≤ m⁻¹ * (C_φ * C_W * ‖v‖) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hm_pos.le)
      _ = (m⁻¹ * (C_φ * C_W)) * ‖v‖ := by ring
      _ ≤ ε_deriv * ‖v‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg v)

/-!
### Smooth Variable-Amplitude Bessel Corrugation Angle `α(r)`
-/

/-- Exact integral Taylor identity: `1 - cos x = x² ∫₀¹ (1 - s) cos(s x) ds` for all `x : ℝ`. -/
lemma one_sub_cos_eq_integral (x : ℝ) :
    1 - Real.cos x = x ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * Real.cos (s * x) := by
  let F : ℝ → ℝ := fun s ↦ (1 - s) * x * Real.sin (s * x) - Real.cos (s * x)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((1 - s) * x ^ 2 * Real.cos (s * x)) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * x) (-x) s := by
      have := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const x
      simpa using this
    have h2 : HasDerivAt (fun s : ℝ ↦ s * x) x s := by
      simpa using (hasDerivAt_id s).mul_const x
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.sin (s * x)) (Real.cos (s * x) * x) s := h2.sin
    have h4 : HasDerivAt (fun s : ℝ ↦ Real.cos (s * x)) (-Real.sin (s * x) * x) s := h2.cos
    have h5 := (h1.mul h3).sub h4
    convert h5 using 1
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ (1 - s) * x ^ 2 * Real.cos (s * x))
      MeasureTheory.volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hF10 : F 1 - F 0 = 1 - Real.cos x := by simp [F]; ring
  rw [hF10] at hftc
  rw [← hftc, ← intervalIntegral.integral_const_mul]
  congr 1
  ext s
  ring

/-- Helper: if `f : ℝ → ℝ → ℝ` has `t`-derivatives `f'` and `f''` jointly continuous in `(t, u)`,
then `t ↦ ∫ u in (0 : ℝ)..1, f t u` is `ContDiff ℝ 2` on `ℝ` with derivative
`t ↦ ∫ u in (0 : ℝ)..1, f' t u`. -/
lemma intervalIntegral_contDiff_two_of_deriv
    (f f' f'' : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f))
    (hf' : Continuous (Function.uncurry f'))
    (hf'' : Continuous (Function.uncurry f''))
    (h1 : ∀ t u, HasDerivAt (fun x ↦ f x u) (f' t u) t)
    (h2 : ∀ t u, HasDerivAt (fun x ↦ f' x u) (f'' t u) t) :
    ContDiff ℝ 2 (fun t : ℝ ↦ ∫ u in (0 : ℝ)..1, f t u) ∧
    (∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ ∫ u in (0 : ℝ)..1, f x u)
      (∫ u in (0 : ℝ)..1, f' t u) t) := by
  have hderiv_gen : ∀ (g g' : ℝ → ℝ → ℝ),
      Continuous (Function.uncurry g) → Continuous (Function.uncurry g') →
      (∀ t u, HasDerivAt (fun x ↦ g x u) (g' t u) t) →
      ∀ t₀ : ℝ, HasDerivAt (fun x : ℝ ↦ ∫ u in (0 : ℝ)..1, g x u)
        (∫ u in (0 : ℝ)..1, g' t₀ u) t₀ := by
    intro g g' hg hg' hgg' t₀
    have hcomp : IsCompact (Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc (0 : ℝ) 1) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hg'.continuousOn
    have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := g) (F' := g') (bound := fun _ ↦ M) (a := (0 : ℝ)) (b := (1 : ℝ)) (x₀ := t₀)
      (Metric.ball_mem_nhds t₀ zero_lt_one)
      (Filter.Eventually.of_forall fun t ↦
        (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
      ((hg'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u hu ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hu
        intro t ht
        rw [Metric.mem_ball, Real.dist_eq] at ht
        have ht_mem : t ∈ Icc (t₀ - 1) (t₀ + 1) := by
          have := abs_lt.mp ht; exact ⟨by linarith, by linarith⟩
        exact hM (t, u) ⟨ht_mem, Ioc_subset_Icc_self hu⟩)
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      (Filter.Eventually.of_forall fun u _ t _ ↦ hgg' t u)
    exact h.2
  have hd1 := hderiv_gen f f' hf hf' h1
  have hd2 := hderiv_gen f' f'' hf' hf'' h2
  refine ⟨?_, hd1⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hd1 t).differentiableAt, ?_, ?_⟩
  · simp
  · have hdeq : deriv (fun t : ℝ ↦ ∫ u in (0 : ℝ)..1, f t u) =
        fun t ↦ ∫ u in (0 : ℝ)..1, f' t u := by
      ext t; exact (hd1 t).deriv
    rw [hdeq]
    rw [show (↑(1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hd2 t).differentiableAt, by simp, ?_⟩
    have hdeq2 : deriv (fun t : ℝ ↦ ∫ u in (0 : ℝ)..1, f' t u) =
        fun t ↦ ∫ u in (0 : ℝ)..1, f'' t u := by
      ext t; exact (hd2 t).deriv
    rw [hdeq2, show (↑(0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun t₀ ↦ by
      have hcomp : IsCompact (Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc (0 : ℝ) 1) :=
        isCompact_Icc.prod isCompact_Icc
      obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hf''.continuousOn
      exact intervalIntegral.continuousAt_of_dominated_interval
        (F := f'') (bound := fun _ ↦ M) (a := (0 : ℝ)) (b := (1 : ℝ)) (x₀ := t₀)
        (Filter.Eventually.of_forall fun t ↦
          (hf''.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ zero_lt_one) fun t ht ↦
          Filter.Eventually.of_forall fun u hu ↦ by
            rw [Set.uIoc_of_le zero_le_one] at hu
            rw [Metric.mem_ball, Real.dist_eq] at ht
            have ht_mem : t ∈ Icc (t₀ - 1) (t₀ + 1) := by
              have := abs_lt.mp ht; exact ⟨by linarith, by linarith⟩
            exact hM (t, u) ⟨ht_mem, Ioc_subset_Icc_self hu⟩)
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        (Filter.Eventually.of_forall fun u _ ↦
          (hf''.comp (continuous_id.prodMk continuous_const)).continuousAt)

/-- Normalized Bessel defect `besselH(t) = (1 - J₀(t)) / t²`, defined smoothly for all `t ∈ ℝ`
by the double integral `∫₀¹ (∫₀¹ (1 - s) cos(s t sin(2π u)) ds) sin²(2π u) du`. -/
def besselH (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1,
    (∫ s in (0 : ℝ)..1, (1 - s) * Real.cos (s * t * Real.sin (2 * Real.pi * u))) *
      (Real.sin (2 * Real.pi * u)) ^ 2

/-- `t² * besselH t = 1 - ∫₀¹ cos(t sin(2π u)) du` for all `t : ℝ`. -/
lemma sq_mul_besselH (t : ℝ) :
    t ^ 2 * besselH t = 1 - ∫ u in (0 : ℝ)..1, Real.cos (t * Real.sin (2 * Real.pi * u)) := by
  dsimp only [besselH]
  rw [← intervalIntegral.integral_const_mul]
  have h1 : ∀ u : ℝ,
      t ^ 2 * ((∫ s in (0 : ℝ)..1, (1 - s) * Real.cos (s * t * Real.sin (2 * Real.pi * u))) *
        (Real.sin (2 * Real.pi * u)) ^ 2) =
      1 - Real.cos (t * Real.sin (2 * Real.pi * u)) := by
    intro u
    have ht := one_sub_cos_eq_integral (t * Real.sin (2 * Real.pi * u))
    have hmul : t ^ 2 * ((∫ s in (0 : ℝ)..1, (1 - s) * Real.cos (s * t * Real.sin (2 * Real.pi * u))) *
        (Real.sin (2 * Real.pi * u)) ^ 2) =
        (t * Real.sin (2 * Real.pi * u)) ^ 2 *
          ∫ s in (0 : ℝ)..1, (1 - s) * Real.cos (s * (t * Real.sin (2 * Real.pi * u))) := by
      have harg : ∀ s : ℝ, s * t * Real.sin (2 * Real.pi * u) = s * (t * Real.sin (2 * Real.pi * u)) :=
        fun s ↦ mul_assoc s t _
      simp_rw [harg]
      ring
    rw [hmul, ← ht]
  simp_rw [h1]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp

/-- `besselH` is `ContDiff ℝ 2` on all of `ℝ`. -/
lemma besselH_contDiff : ContDiff ℝ 2 besselH := by
  let g : ℝ → ℝ → ℝ := fun t u ↦
    (∫ s in (0 : ℝ)..1, (1 - s) * Real.cos (s * t * Real.sin (2 * Real.pi * u))) *
      (Real.sin (2 * Real.pi * u)) ^ 2
  let g' : ℝ → ℝ → ℝ := fun t u ↦
    (∫ s in (0 : ℝ)..1, -(1 - s) * s * Real.sin (s * t * Real.sin (2 * Real.pi * u))) *
      (Real.sin (2 * Real.pi * u)) ^ 3
  let g'' : ℝ → ℝ → ℝ := fun t u ↦
    (∫ s in (0 : ℝ)..1, -(1 - s) * s ^ 2 * Real.cos (s * t * Real.sin (2 * Real.pi * u))) *
      (Real.sin (2 * Real.pi * u)) ^ 4
  have hcont_int : ∀ (F : (ℝ × ℝ) → ℝ → ℝ), Continuous (Function.uncurry F) →
      Continuous (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..1, F p s) := by
    intro F hF
    refine continuous_iff_continuousAt.mpr fun p₀ ↦ ?_
    have hcomp : IsCompact (Metric.closedBall p₀ 1 ×ˢ Icc (0 : ℝ) 1) :=
      (isCompact_closedBall p₀ 1).prod isCompact_Icc
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF.continuousOn
    exact intervalIntegral.continuousAt_of_dominated_interval
      (F := F) (bound := fun _ ↦ M) (a := (0 : ℝ)) (b := (1 : ℝ)) (x₀ := p₀)
      (Filter.Eventually.of_forall fun p ↦
        (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds p₀ zero_lt_one) fun p hp ↦
        Filter.Eventually.of_forall fun s hs ↦ by
          rw [Set.uIoc_of_le zero_le_one] at hs
          exact hM (p, s) ⟨Metric.ball_subset_closedBall hp, Ioc_subset_Icc_self hs⟩)
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      (Filter.Eventually.of_forall fun s _ ↦
        (hF.comp (continuous_id.prodMk continuous_const)).continuousAt)
  have hg_cont : Continuous (Function.uncurry g) :=
    (hcont_int (fun p s ↦ (1 - s) * Real.cos (s * p.1 * Real.sin (2 * Real.pi * p.2)))
      (by fun_prop)).mul (by fun_prop)
  have hg'_cont : Continuous (Function.uncurry g') :=
    (hcont_int (fun p s ↦ -(1 - s) * s * Real.sin (s * p.1 * Real.sin (2 * Real.pi * p.2)))
      (by fun_prop)).mul (by fun_prop)
  have hg''_cont : Continuous (Function.uncurry g'') :=
    (hcont_int (fun p s ↦ -(1 - s) * s ^ 2 * Real.cos (s * p.1 * Real.sin (2 * Real.pi * p.2)))
      (by fun_prop)).mul (by fun_prop)
  have hd1 : ∀ t u, HasDerivAt (fun x ↦ g x u) (g' t u) t := by
    intro t u
    let α := Real.sin (2 * Real.pi * u)
    have hinner := (intervalIntegral_contDiff_two_of_deriv
      (fun x s ↦ (1 - s) * Real.cos (s * x * α))
      (fun x s ↦ -(1 - s) * s * α * Real.sin (s * x * α))
      (fun x s ↦ -(1 - s) * (s * α) ^ 2 * Real.cos (s * x * α))
      (by fun_prop) (by fun_prop) (by fun_prop)
      (fun x s ↦ by
        have h1 : HasDerivAt (fun y : ℝ ↦ s * y * α) (s * α) x := by
          simpa [mul_comm, mul_assoc] using ((hasDerivAt_id x).const_mul s).mul_const α
        convert h1.cos.const_mul (1 - s) using 1; ring)
      (fun x s ↦ by
        have h1 : HasDerivAt (fun y : ℝ ↦ s * y * α) (s * α) x := by
          simpa [mul_comm, mul_assoc] using ((hasDerivAt_id x).const_mul s).mul_const α
        convert h1.sin.const_mul (-(1 - s) * s * α) using 1; ring)).2 t
    have hmul := hinner.mul_const (α ^ 2)
    convert hmul using 1
    dsimp only [g', α]
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
    congr 1; ext s; ring
  have hd2 : ∀ t u, HasDerivAt (fun x ↦ g' x u) (g'' t u) t := by
    intro t u
    let α := Real.sin (2 * Real.pi * u)
    have hinner := (intervalIntegral_contDiff_two_of_deriv
      (fun x s ↦ -(1 - s) * s * Real.sin (s * x * α))
      (fun x s ↦ -(1 - s) * s ^ 2 * α * Real.cos (s * x * α))
      (fun x s ↦ (1 - s) * s ^ 3 * α ^ 2 * Real.sin (s * x * α))
      (by fun_prop) (by fun_prop) (by fun_prop)
      (fun x s ↦ by
        have h1 : HasDerivAt (fun y : ℝ ↦ s * y * α) (s * α) x := by
          simpa [mul_comm, mul_assoc] using ((hasDerivAt_id x).const_mul s).mul_const α
        convert h1.sin.const_mul (-(1 - s) * s) using 1; ring)
      (fun x s ↦ by
        have h1 : HasDerivAt (fun y : ℝ ↦ s * y * α) (s * α) x := by
          simpa [mul_comm, mul_assoc] using ((hasDerivAt_id x).const_mul s).mul_const α
        convert h1.cos.const_mul (-(1 - s) * s ^ 2 * α) using 1; ring)).2 t
    have hmul := hinner.mul_const (α ^ 3)
    convert hmul using 1
    dsimp only [g'', α]
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
    congr 1; ext s; ring
  exact (intervalIntegral_contDiff_two_of_deriv g g' g'' hg_cont hg'_cont hg''_cont hd1 hd2).1

/-- Lower bound `besselH t ≥ 1 / 8` for all `t ∈ [-1, 1]`. -/
lemma besselH_ge_one_eighth {t : ℝ} (ht : |t| ≤ 1) : (1 : ℝ) / 8 ≤ besselH t := by
  -- First prove `1 / 2 ≤ Real.cos 1` from `1 - cos 1 = ∫₀¹ (1 - s) cos s ds ≤ ∫₀¹ (1 - s) ds = 1 / 2`.
  have hcos1 : (1 : ℝ) / 2 ≤ Real.cos 1 := by
    have h1 := one_sub_cos_eq_integral 1
    simp only [one_pow, one_mul, mul_one] at h1
    have hle : (∫ s in (0 : ℝ)..1, (1 - s) * Real.cos s) ≤ ∫ s in (0 : ℝ)..1, (1 - s) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1) fun s hs ↦ ?_
      have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
      nlinarith [Real.cos_le_one s]
    have hhalf : (∫ s in (0 : ℝ)..1, (1 - s)) = 1 / 2 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ s - s ^ 2 / 2) (f' := fun s : ℝ ↦ 1 - s) (a := 0) (b := 1)
        (fun s _ ↦ by
          have := (hasDerivAt_id s).fun_sub (((hasDerivAt_pow 2 s).div_const 2))
          convert this using 1; norm_num; ring)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
      norm_num at hftc; exact hftc
    linarith
  -- For `s, u ∈ [0, 1]` and `|t| ≤ 1`, `|s * t * sin(2π u)| ≤ 1`, so `cos(s * t * sin(2π u)) ≥ cos 1 ≥ 1 / 2`.
  have hinner : ∀ u ∈ Icc (0 : ℝ) 1,
      (1 : ℝ) / 4 ≤ ∫ s in (0 : ℝ)..1, (1 - s) * Real.cos (s * t * Real.sin (2 * Real.pi * u)) := by
    intro u _
    have hle : (∫ s in (0 : ℝ)..1, (1 - s) * ((1 : ℝ) / 2)) ≤
        ∫ s in (0 : ℝ)..1, (1 - s) * Real.cos (s * t * Real.sin (2 * Real.pi * u)) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1) fun s hs ↦ ?_
      have harg : |s * t * Real.sin (2 * Real.pi * u)| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hs.1]
        have hst : s * |t| ≤ 1 := by nlinarith [hs.1, hs.2, abs_nonneg t]
        have hsin : |Real.sin (2 * Real.pi * u)| ≤ 1 := Real.abs_sin_le_one _
        nlinarith [mul_nonneg hs.1 (abs_nonneg t), abs_nonneg (Real.sin (2 * Real.pi * u))]
      have hcos_ge : (1 : ℝ) / 2 ≤ Real.cos (s * t * Real.sin (2 * Real.pi * u)) := by
        have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
        have h1 : Real.cos 1 ≤ Real.cos |s * t * Real.sin (2 * Real.pi * u)| :=
          Real.strictAntiOn_cos.antitoneOn
            ⟨abs_nonneg _, harg.trans hpi⟩ ⟨zero_le_one, hpi⟩ harg
        rw [Real.cos_abs] at h1
        exact hcos1.trans h1
      exact mul_le_mul_of_nonneg_left hcos_ge (sub_nonneg.mpr hs.2)
    have hval : (∫ s in (0 : ℝ)..1, (1 - s) * ((1 : ℝ) / 2)) = 1 / 4 := by
      rw [intervalIntegral.integral_mul_const]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ s - s ^ 2 / 2) (f' := fun s : ℝ ↦ 1 - s) (a := 0) (b := 1)
        (fun s _ ↦ by
          have := (hasDerivAt_id s).fun_sub (((hasDerivAt_pow 2 s).div_const 2))
          convert this using 1; norm_num; ring)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
      norm_num at hftc; rw [hftc]; norm_num
    linarith
  -- Integrate `1 / 4 * sin²(2π u)` over `[0, 1]`, which equals `1 / 8`.
  have hsin2 : (∫ u in (0 : ℝ)..1, (Real.sin (2 * Real.pi * u)) ^ 2) = 1 / 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ u / 2 - Real.sin (4 * Real.pi * u) / (8 * Real.pi))
      (f' := fun u : ℝ ↦ (Real.sin (2 * Real.pi * u)) ^ 2) (a := 0) (b := 1)
      (fun u _ ↦ by
        have h4 : HasDerivAt (fun y : ℝ ↦ 4 * Real.pi * y) (4 * Real.pi) u := by
          simpa using (hasDerivAt_id u).const_mul (4 * Real.pi)
        have hd := ((hasDerivAt_id' u).div_const 2).fun_sub ((h4.sin).div_const (8 * Real.pi))
        convert hd using 1
        have hcos4 : Real.cos (4 * Real.pi * u) = 1 - 2 * (Real.sin (2 * Real.pi * u)) ^ 2 := by
          have h2x : 4 * Real.pi * u = 2 * (2 * Real.pi * u) := by ring
          rw [h2x, Real.cos_two_mul']
          have := Real.sin_sq_add_cos_sq (2 * Real.pi * u)
          linarith
        rw [hcos4]
        field_simp [Real.pi_ne_zero]
        ring)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hsin4 : Real.sin (4 * Real.pi * (1 : ℝ)) = 0 := by
      have : 4 * Real.pi * (1 : ℝ) = (4 : ℕ) * Real.pi := by norm_num
      rw [this]; exact Real.sin_nat_mul_pi 4
    simp only [hsin4, mul_zero, Real.sin_zero, zero_div, sub_zero] at hftc
    linarith
  dsimp only [besselH]
  calc (1 : ℝ) / 8 = (1 / 4) * (∫ u in (0 : ℝ)..1, (Real.sin (2 * Real.pi * u)) ^ 2) := by
        rw [hsin2]; ring
    _ = ∫ u in (0 : ℝ)..1, (1 / 4) * (Real.sin (2 * Real.pi * u)) ^ 2 :=
        (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ u in (0 : ℝ)..1,
          (∫ s in (0 : ℝ)..1, (1 - s) * Real.cos (s * t * Real.sin (2 * Real.pi * u))) *
            (Real.sin (2 * Real.pi * u)) ^ 2 := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable ?_ 0 1) fun u hu ↦
          mul_le_mul_of_nonneg_right (hinner u hu) (sq_nonneg _)
        have hcont_s : Continuous (fun u : ℝ ↦
            ∫ s in (0 : ℝ)..1, (1 - s) * Real.cos (s * t * Real.sin (2 * Real.pi * u))) := by
          refine continuous_iff_continuousAt.mpr fun u₀ ↦ ?_
          exact intervalIntegral.continuousAt_of_dominated_interval
            (bound := fun _ ↦ 1) (a := 0) (b := 1) (x₀ := u₀)
            (Filter.Eventually.of_forall fun u ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun u ↦ Filter.Eventually.of_forall fun s hs ↦ by
              rw [Set.uIoc_of_le zero_le_one] at hs
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
              have h1s : 1 - s ≤ 1 := by linarith [hs.1]
              have hcos : |Real.cos (s * t * Real.sin (2 * Real.pi * u))| ≤ 1 := Real.abs_cos_le_one _
              nlinarith [sub_nonneg.mpr hs.2, abs_nonneg (Real.cos (s * t * Real.sin (2 * Real.pi * u)))])
            (intervalIntegrable_const (μ := MeasureTheory.volume))
            (Filter.Eventually.of_forall fun s _ ↦ (by fun_prop : Continuous _).continuousAt)
        exact hcont_s.mul (by fun_prop)

set_option maxHeartbeats 400000 in
/-- Smooth variable-amplitude Bessel corrugation angle `α : ℝ → ℝ` on `(-1/3, 1/3)`:
`ContDiffOn ℝ 2 α (Ioo (-1/3) (1/3))`, `α 0 = 0`, `|α r| < 1`,
`∫₀¹ cos(α(r) sin(2π u)) du = 1 / √(1 + r²)`, and `∫₀¹ sin(α(r) sin(2π u)) du = 0`. -/
theorem bessel_corrugation_angle :
    ∃ α : ℝ → ℝ,
      ContDiffOn ℝ 2 α (Ioo (-(1 / 3 : ℝ)) (1 / 3)) ∧
      α 0 = 0 ∧
      (∀ r ∈ Ioo (-(1 / 3 : ℝ)) (1 / 3), |α r| < 1) ∧
      (∀ r ∈ Ioo (-(1 / 3 : ℝ)) (1 / 3),
        (∫ u in (0 : ℝ)..1, Real.cos (α r * Real.sin (2 * Real.pi * u))) =
          (Real.sqrt (1 + r ^ 2))⁻¹) ∧
      (∀ t : ℝ, (∫ u in (0 : ℝ)..1, Real.sin (t * Real.sin (2 * Real.pi * u))) = 0) := by
  let Φ : ℝ → ℝ := fun t ↦ t * Real.sqrt (besselH t)
  have hH_pos : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < besselH t := fun t ht ↦
    lt_of_lt_of_le (by norm_num) (besselH_ge_one_eighth (abs_le.mpr ht))
  have hΦ_C2 : ContDiffOn ℝ 2 Φ (Ioo (-1 : ℝ) 1) := by
    refine contDiffOn_id.mul ?_
    intro t ht
    exact (besselH_contDiff.contDiffAt.sqrt (hH_pos t ⟨ht.1.le, ht.2.le⟩).ne').contDiffWithinAt
  -- Derivative of `J₀(t) = ∫₀¹ cos(t sin(2π u)) du` is `-∫₀¹ sin(t sin(2π u)) sin(2π u) du`.
  have hJ0_deriv : ∀ t : ℝ, HasDerivAt
      (fun x : ℝ ↦ ∫ u in (0 : ℝ)..1, Real.cos (x * Real.sin (2 * Real.pi * u)))
      (∫ u in (0 : ℝ)..1, -Real.sin (t * Real.sin (2 * Real.pi * u)) * Real.sin (2 * Real.pi * u)) t :=
    (intervalIntegral_contDiff_two_of_deriv
      (fun x u ↦ Real.cos (x * Real.sin (2 * Real.pi * u)))
      (fun x u ↦ -Real.sin (x * Real.sin (2 * Real.pi * u)) * Real.sin (2 * Real.pi * u))
      (fun x u ↦ -Real.cos (x * Real.sin (2 * Real.pi * u)) * (Real.sin (2 * Real.pi * u)) ^ 2)
      (by fun_prop) (by fun_prop) (by fun_prop)
      (fun x u ↦ by
        have h1 : HasDerivAt (fun y : ℝ ↦ y * Real.sin (2 * Real.pi * u)) (Real.sin (2 * Real.pi * u)) x := by
          simpa using (hasDerivAt_id x).mul_const (Real.sin (2 * Real.pi * u))
        exact h1.cos)
      (fun x u ↦ by
        have h1 : HasDerivAt (fun y : ℝ ↦ y * Real.sin (2 * Real.pi * u)) (Real.sin (2 * Real.pi * u)) x := by
          simpa using (hasDerivAt_id x).mul_const (Real.sin (2 * Real.pi * u))
        have h2 := h1.sin.neg.mul_const (Real.sin (2 * Real.pi * u))
        convert h2 using 1; ring)).2
  -- Show `deriv Φ t > 0` for all `t ∈ (-1, 1)`.
  have hΦ_deriv_pos : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 < deriv Φ t := by
    intro t ht
    have hΦ_diff : HasDerivAt Φ (deriv Φ t) t :=
      ((hΦ_C2.differentiableOn (by norm_num) t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
    by_cases ht0 : t = 0
    · subst ht0
      have hd : HasDerivAt Φ (Real.sqrt (besselH 0)) 0 := by
        have hsq : DifferentiableAt ℝ (fun x ↦ Real.sqrt (besselH x)) 0 :=
          ((besselH_contDiff.contDiffAt.sqrt (hH_pos 0 ⟨by norm_num, by norm_num⟩).ne').differentiableAt (by norm_num))
        have hprod := (hasDerivAt_id (0 : ℝ)).fun_mul hsq.hasDerivAt
        simpa [Φ] using hprod
      rw [hd.deriv]
      exact Real.sqrt_pos.mpr (hH_pos 0 ⟨by norm_num, by norm_num⟩)
    · -- For `t ≠ 0`, `Φ(t)² = 1 - J₀(t)`, so `2 Φ(t) Φ'(t) = ∫₀¹ sin(t sin(2π u)) sin(2π u) du`.
      have hsq_eq : ∀ x ∈ Ioo (-1 : ℝ) 1, (Φ x) ^ 2 =
          1 - ∫ u in (0 : ℝ)..1, Real.cos (x * Real.sin (2 * Real.pi * u)) := by
        intro x hx
        dsimp only [Φ]
        rw [mul_pow, Real.sq_sqrt (hH_pos x ⟨hx.1.le, hx.2.le⟩).le, sq_mul_besselH]
      have hd_lhs : HasDerivAt (fun x ↦ (Φ x) ^ 2) (2 * Φ t * deriv Φ t) t := by
        simpa [mul_assoc, mul_comm] using hΦ_diff.fun_pow 2
      have hd_rhs : HasDerivAt (fun x ↦ 1 - ∫ u in (0 : ℝ)..1, Real.cos (x * Real.sin (2 * Real.pi * u)))
          (∫ u in (0 : ℝ)..1, Real.sin (t * Real.sin (2 * Real.pi * u)) * Real.sin (2 * Real.pi * u)) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).fun_sub (hJ0_deriv t)
        convert h using 1
        rw [zero_sub, ← intervalIntegral.integral_neg]
        congr 1; ext u; ring
      have hev : (fun x ↦ (Φ x) ^ 2) =ᶠ[nhds t]
          (fun x ↦ 1 - ∫ u in (0 : ℝ)..1, Real.cos (x * Real.sin (2 * Real.pi * u))) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hsq_eq
      have h2eq : 2 * Φ t * deriv Φ t =
          ∫ u in (0 : ℝ)..1, Real.sin (t * Real.sin (2 * Real.pi * u)) * Real.sin (2 * Real.pi * u) :=
        (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
      have hsign_int : 0 < t * ∫ u in (0 : ℝ)..1,
          Real.sin (t * Real.sin (2 * Real.pi * u)) * Real.sin (2 * Real.pi * u) := by
        rw [← intervalIntegral.integral_const_mul]
        have hcont_f : Continuous (fun u : ℝ ↦
            t * (Real.sin (t * Real.sin (2 * Real.pi * u)) * Real.sin (2 * Real.pi * u))) := by
          fun_prop
        have hnn : ∀ u ∈ Icc (0 : ℝ) 1,
            0 ≤ t * (Real.sin (t * Real.sin (2 * Real.pi * u)) * Real.sin (2 * Real.pi * u)) := by
          intro u _
          set y := t * Real.sin (2 * Real.pi * u)
          have hylt : |y| < Real.pi := by
            have h1 : |y| ≤ |t| * |Real.sin (2 * Real.pi * u)| := by rw [abs_mul]
            have h2 : |t| < 1 := abs_lt.mpr ht
            have h3 : |Real.sin (2 * Real.pi * u)| ≤ 1 := Real.abs_sin_le_one _
            have h4 : |y| < 1 := by nlinarith [abs_nonneg t, abs_nonneg (Real.sin (2 * Real.pi * u))]
            linarith [Real.pi_gt_three]
          have hmul_eq : t * (Real.sin y * Real.sin (2 * Real.pi * u)) = y * Real.sin y := by
            dsimp only [y]; ring
          rw [hmul_eq]
          rcases lt_trichotomy y 0 with hy_neg | hy0 | hy_pos
          · have hsin_neg : Real.sin y < 0 := by
              have hpos : 0 < Real.sin (-y) :=
                Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hy_neg) (by rw [abs_of_neg hy_neg] at hylt; exact hylt)
              rw [Real.sin_neg] at hpos; linarith
            nlinarith
          · rw [hy0]; simp
          · have hsin_pos : 0 < Real.sin y :=
              Real.sin_pos_of_pos_of_lt_pi hy_pos (by rw [abs_of_pos hy_pos] at hylt; exact hylt)
            nlinarith
        have hpos_at : 0 < t * (Real.sin (t * Real.sin (2 * Real.pi * (1 / 4))) *
            Real.sin (2 * Real.pi * (1 / 4))) := by
          have hsin14 : Real.sin (2 * Real.pi * (1 / 4)) = 1 := by
            have : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
            rw [this, Real.sin_pi_div_two]
          rw [hsin14, mul_one, mul_one]
          have hlt : |t| < Real.pi := by linarith [abs_lt.mpr ht, Real.pi_gt_three]
          rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
          · have hsin_neg : Real.sin t < 0 := by
              have hpos : 0 < Real.sin (-t) :=
                Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr ht_neg) (by rw [abs_of_neg ht_neg] at hlt; exact hlt)
              rw [Real.sin_neg] at hpos; linarith
            nlinarith
          · have hsin_pos : 0 < Real.sin t :=
              Real.sin_pos_of_pos_of_lt_pi ht_pos (by rw [abs_of_pos ht_pos] at hlt; exact hlt)
            nlinarith
        exact intervalIntegral.integral_pos zero_lt_one hcont_f.continuousOn
          (fun u hu ↦ hnn u (Ioc_subset_Icc_self hu))
          ⟨1 / 4, ⟨by norm_num, by norm_num⟩, hpos_at⟩
      have h2tΦ : 0 < 2 * t * Φ t := by
        dsimp only [Φ]
        have : 2 * t * (t * Real.sqrt (besselH t)) = 2 * t ^ 2 * Real.sqrt (besselH t) := by ring
        rw [this]
        have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
        have hsq : 0 < Real.sqrt (besselH t) := Real.sqrt_pos.mpr (hH_pos t ⟨ht.1.le, ht.2.le⟩)
        positivity
      have hprod : 2 * t * Φ t * deriv Φ t =
          t * ∫ u in (0 : ℝ)..1, Real.sin (t * Real.sin (2 * Real.pi * u)) * Real.sin (2 * Real.pi * u) := by
        rw [← h2eq]; ring
      nlinarith
  -- Strict monotonicity of `Φ` on `[-1, 1]` and range containing `(-1 / (2 √2), 1 / (2 √2))`.
  have hΦ_cont_Icc : ContinuousOn Φ (Icc (-1 : ℝ) 1) :=
    continuousOn_id.mul (besselH_contDiff.continuous.continuousOn.sqrt)
  have hΦ_strictMono : StrictMonoOn Φ (Icc (-1 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc (-1) 1) hΦ_cont_Icc (by
      intro x hx; rw [interior_Icc] at hx; exact hΦ_deriv_pos x hx)
  have hΦ_odd : ∀ t : ℝ, Φ (-t) = -Φ t := by
    intro t
    have hH_even : besselH (-t) = besselH t := by
      dsimp only [besselH]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have hinner : (∫ s in (0 : ℝ)..1, (1 - s) * Real.cos (s * -t * Real.sin (2 * Real.pi * u))) =
          ∫ s in (0 : ℝ)..1, (1 - s) * Real.cos (s * t * Real.sin (2 * Real.pi * u)) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        have : s * -t * Real.sin (2 * Real.pi * u) = -(s * t * Real.sin (2 * Real.pi * u)) := by ring
        rw [this, Real.cos_neg]
      rw [hinner]
    simp [Φ, hH_even]
  have hΦ1_ge : Real.sqrt (1 / 8) ≤ Φ 1 := by
    dsimp only [Φ]; rw [one_mul]
    exact Real.sqrt_le_sqrt (besselH_ge_one_eighth (by norm_num))
  -- Build the continuous inverse `Ψ` on `Ioo (-Φ 1) (Φ 1)` using `StrictMonoOn` + IVT.
  have hΦ_maps : MapsTo Φ (Ioo (-1 : ℝ) 1) (Ioo (-Φ 1) (Φ 1)) := by
    intro t ht
    rw [← hΦ_odd 1]
    exact ⟨hΦ_strictMono ⟨le_rfl, by norm_num⟩ ⟨ht.1.le, ht.2.le⟩ ht.1,
      hΦ_strictMono ⟨ht.1.le, ht.2.le⟩ ⟨by norm_num, le_rfl⟩ ht.2⟩
  have hΦ_surj : Ioo (-Φ 1) (Φ 1) ⊆ Φ '' Ioo (-1 : ℝ) 1 := by
    intro y hy
    have hIcc : Icc (Φ (-1)) (Φ 1) ⊆ Φ '' Icc (-1 : ℝ) 1 :=
      intermediate_value_Icc (by norm_num) hΦ_cont_Icc
    rw [hΦ_odd 1] at hIcc
    obtain ⟨t, ht_Icc, rfl⟩ := hIcc ⟨hy.1.le, hy.2.le⟩
    refine ⟨t, ⟨?_, ?_⟩, rfl⟩
    · by_contra hle; push_neg at hle
      have ht1 : t = -1 := le_antisymm hle ht_Icc.1
      rw [ht1, hΦ_odd 1] at hy; exact lt_irrefl _ hy.1
    · by_contra hge; push_neg at hge
      have ht1 : t = 1 := le_antisymm ht_Icc.2 hge
      rw [ht1] at hy; exact lt_irrefl _ hy.2
  -- Define `Ψ : ℝ → ℝ` as the left inverse of `Φ` on `Ioo (-Φ 1) (Φ 1)`.
  let Ψ : ℝ → ℝ := fun y ↦ if hy : y ∈ Ioo (-Φ 1) (Φ 1) then (hΦ_surj hy).choose else 0
  have hΨ_mem : ∀ y ∈ Ioo (-Φ 1) (Φ 1), Ψ y ∈ Ioo (-1 : ℝ) 1 := fun y hy ↦ by
    simp only [Ψ, dif_pos hy]; exact (hΦ_surj hy).choose_spec.1
  have hΦΨ : ∀ y ∈ Ioo (-Φ 1) (Φ 1), Φ (Ψ y) = y := fun y hy ↦ by
    simp only [Ψ, dif_pos hy]; exact (hΦ_surj hy).choose_spec.2
  have hΨΦ : ∀ t ∈ Ioo (-1 : ℝ) 1, Ψ (Φ t) = t := fun t ht ↦ by
    have hmem := hΦ_maps ht
    have h1 := hΦΨ (Φ t) hmem
    have h2 := hΨ_mem (Φ t) hmem
    exact hΦ_strictMono.injOn ⟨h2.1.le, h2.2.le⟩ ⟨ht.1.le, ht.2.le⟩ h1
  -- Show `Ψ` is `ContDiffOn ℝ 2` on `Ioo (-Φ 1) (Φ 1)`.
  have hΨ_cont : ContinuousOn Ψ (Ioo (-Φ 1) (Φ 1)) := by
    intro y₀ hy₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let t₀ := Ψ y₀
    have ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1 := hΨ_mem y₀ hy₀
    let δt := min (ε / 2) (min (t₀ - (-1)) (1 - t₀) / 2)
    have hδt_pos : 0 < δt := lt_min (by linarith) (div_pos (lt_min (by linarith [ht₀.1]) (by linarith [ht₀.2])) two_pos)
    have htL : t₀ - δt ∈ Ioo (-1 : ℝ) 1 := ⟨by have : δt ≤ (t₀ - (-1)) / 2 := (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two); linarith [ht₀.1], by linarith [ht₀.2]⟩
    have htR : t₀ + δt ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht₀.1], by have : δt ≤ (1 - t₀) / 2 := (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two); linarith [ht₀.2]⟩
    have hltL : Φ (t₀ - δt) < y₀ := by
      rw [← hΦΨ y₀ hy₀]
      exact hΦ_strictMono ⟨htL.1.le, htL.2.le⟩ ⟨ht₀.1.le, ht₀.2.le⟩ (by linarith)
    have hltR : y₀ < Φ (t₀ + δt) := by
      rw [← hΦΨ y₀ hy₀]
      exact hΦ_strictMono ⟨ht₀.1.le, ht₀.2.le⟩ ⟨htR.1.le, htR.2.le⟩ (by linarith)
    refine ⟨min (y₀ - Φ (t₀ - δt)) (Φ (t₀ + δt) - y₀), lt_min (by linarith) (by linarith), fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hylt : Φ (t₀ - δt) < y ∧ y < Φ (t₀ + δt) := by
      have h1 := (abs_lt.mp hdist).1
      have h2 := (abs_lt.mp hdist).2
      exact ⟨by linarith [min_le_left (y₀ - Φ (t₀ - δt)) (Φ (t₀ + δt) - y₀)],
        by linarith [min_le_right (y₀ - Φ (t₀ - δt)) (Φ (t₀ + δt) - y₀)]⟩
    have hΨy_mem := hΨ_mem y hy
    have h1 : t₀ - δt < Ψ y := by
      by_contra hle; push_neg at hle
      have := hΦ_strictMono.monotoneOn ⟨hΨy_mem.1.le, hΨy_mem.2.le⟩ ⟨htL.1.le, htL.2.le⟩ hle
      rw [hΦΨ y hy] at this; linarith
    have h2 : Ψ y < t₀ + δt := by
      by_contra hge; push_neg at hge
      have := hΦ_strictMono.monotoneOn ⟨htR.1.le, htR.2.le⟩ ⟨hΨy_mem.1.le, hΨy_mem.2.le⟩ hge
      rw [hΦΨ y hy] at this; linarith
    have hδt_lt : δt < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hΨ_deriv : ∀ y ∈ Ioo (-Φ 1) (Φ 1), HasDerivAt Ψ (deriv Φ (Ψ y))⁻¹ y := by
    intro y hy
    have hmem := hΨ_mem y hy
    have hΦd : HasDerivAt Φ (deriv Φ (Ψ y)) (Ψ y) :=
      ((hΦ_C2.differentiableOn (by norm_num) (Ψ y) hmem).differentiableAt (isOpen_Ioo.mem_nhds hmem)).hasDerivAt
    have hne : deriv Φ (Ψ y) ≠ 0 := (hΦ_deriv_pos (Ψ y) hmem).ne'
    have hΨ_ca : ContinuousAt Ψ y := (hΨ_cont y hy).continuousAt (isOpen_Ioo.mem_nhds hy)
    have hleft : ∀ᶠ z in nhds y, Φ (Ψ z) = z :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) hΦΨ
    exact hΦd.of_local_left_inverse hΨ_ca hne hleft
  have hΨ_C2 : ContDiffOn ℝ 2 Ψ (Ioo (-Φ 1) (Φ 1)) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun y hy ↦ (hΨ_deriv y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hdeq : EqOn (deriv Ψ) (fun y ↦ (deriv Φ (Ψ y))⁻¹) (Ioo (-Φ 1) (Φ 1)) :=
      fun y hy ↦ (hΨ_deriv y hy).deriv
    refine ContDiffOn.congr ?_ hdeq
    have hdΦ_C1 : ContDiffOn ℝ 1 (deriv Φ) (Ioo (-1 : ℝ) 1) := by
      have hΦ_C2' : ContDiffOn ℝ ((1 : ℕ) + 1) Φ (Ioo (-1 : ℝ) 1) := hΦ_C2
      have h := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hΦ_C2'
      exact h.2.2
    have hΨ_C1 : ContDiffOn ℝ 1 Ψ (Ioo (-Φ 1) (Φ 1)) := by
      rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun y hy ↦ (hΨ_deriv y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      rw [show (↑(0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero]
      exact (hdΦ_C1.continuousOn.comp hΨ_cont (fun y hy ↦ hΨ_mem y hy)).inv₀
        (fun y hy ↦ (hΦ_deriv_pos (Ψ y) (hΨ_mem y hy)).ne') |>.congr (fun y hy ↦ (hΨ_deriv y hy).deriv)
    exact (hdΦ_C1.comp hΨ_C1 (fun y hy ↦ hΨ_mem y hy)).inv
      (fun y hy ↦ (hΦ_deriv_pos (Ψ y) (hΨ_mem y hy)).ne')
  -- Define `γ(r) = r / √(√(1 + r²) * (1 + √(1 + r²)))` and `α(r) = Ψ (γ r)`.
  let γ : ℝ → ℝ := fun r ↦ r / Real.sqrt (Real.sqrt (1 + r ^ 2) * (1 + Real.sqrt (1 + r ^ 2)))
  have hγ_maps : ∀ r ∈ Ioo (-(1 / 3 : ℝ)) (1 / 3), γ r ∈ Ioo (-Φ 1) (Φ 1) := by
    intro r hr
    have hden_ge : Real.sqrt 2 ≤ Real.sqrt (Real.sqrt (1 + r ^ 2) * (1 + Real.sqrt (1 + r ^ 2))) := by
      apply Real.sqrt_le_sqrt
      have h1 : 1 ≤ Real.sqrt (1 + r ^ 2) := by
        rw [Real.one_le_sqrt]; linarith [sq_nonneg r]
      nlinarith
    have hγ_abs : |γ r| < Real.sqrt (1 / 8) := by
      dsimp only [γ]
      rw [abs_div, abs_of_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr two_pos) hden_ge)]
      have hr_abs : |r| < 1 / 3 := abs_lt.mpr hr
      calc |r| / Real.sqrt (Real.sqrt (1 + r ^ 2) * (1 + Real.sqrt (1 + r ^ 2)))
          ≤ |r| / Real.sqrt 2 :=
            div_le_div_of_nonneg_left (abs_nonneg r) (Real.sqrt_pos.mpr two_pos) hden_ge
        _ < (1 / 3) / Real.sqrt 2 :=
            div_lt_div_of_pos_right hr_abs (Real.sqrt_pos.mpr two_pos)
        _ < Real.sqrt (1 / 8) := by
            have hsq : ((1 / 3 : ℝ) / Real.sqrt 2) ^ 2 < (Real.sqrt (1 / 8)) ^ 2 := by
              rw [div_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by norm_num)]; norm_num
            nlinarith [Real.sqrt_nonneg (1 / 8 : ℝ), div_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) (Real.sqrt_nonneg 2)]
    exact abs_lt.mp (hγ_abs.trans_le hΦ1_ge)
  have hγ_C2 : ContDiffOn ℝ 2 γ (Ioo (-(1 / 3 : ℝ)) (1 / 3)) := by
    intro r _
    have h1r : (1 + r ^ 2 : ℝ) ≠ 0 := by positivity
    have hsq1 : ContDiffAt ℝ 2 (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2)) r :=
      (contDiffAt_const.add (contDiffAt_id.pow 2)).sqrt h1r
    have hprod_pos : 0 < Real.sqrt (1 + r ^ 2) * (1 + Real.sqrt (1 + r ^ 2)) := by
      have : 0 < Real.sqrt (1 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
      positivity
    have hden : ContDiffAt ℝ 2 (fun x : ℝ ↦ Real.sqrt (Real.sqrt (1 + x ^ 2) * (1 + Real.sqrt (1 + x ^ 2)))) r :=
      (hsq1.mul (contDiffAt_const.add hsq1)).sqrt hprod_pos.ne'
    exact (contDiffAt_id.div hden (Real.sqrt_pos.mpr hprod_pos).ne').contDiffWithinAt
  refine ⟨fun r ↦ Ψ (γ r), hΨ_C2.comp hγ_C2 hγ_maps, ?_, ?_, ?_, ?_⟩
  · -- `α 0 = 0`
    dsimp only
    have hγ0 : γ 0 = 0 := by simp [γ]
    rw [hγ0]
    have hΦ0 : Φ 0 = 0 := by simp [Φ]
    conv_lhs => rw [← hΦ0]
    exact hΨΦ 0 ⟨by norm_num, by norm_num⟩
  · -- `|α r| < 1`
    intro r hr
    exact abs_lt.mpr (hΨ_mem (γ r) (hγ_maps r hr))
  · -- `∫₀¹ cos(α(r) sin(2π u)) du = (√(1 + r²))⁻¹`
    intro r hr
    have hmem := hγ_maps r hr
    have hΦα : Φ (Ψ (γ r)) = γ r := hΦΨ (γ r) hmem
    have hα_Ioo := hΨ_mem (γ r) hmem
    have hsq : (γ r) ^ 2 = 1 - ∫ u in (0 : ℝ)..1, Real.cos (Ψ (γ r) * Real.sin (2 * Real.pi * u)) := by
      conv_lhs => rw [← hΦα]
      dsimp only [Φ]
      rw [mul_pow, Real.sq_sqrt (hH_pos _ ⟨hα_Ioo.1.le, hα_Ioo.2.le⟩).le, sq_mul_besselH]
    have hγ_sq : (γ r) ^ 2 = 1 - (Real.sqrt (1 + r ^ 2))⁻¹ := by
      dsimp only [γ]
      have hs : 0 < Real.sqrt (1 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hprod_nn : 0 ≤ Real.sqrt (1 + r ^ 2) * (1 + Real.sqrt (1 + r ^ 2)) := by positivity
      rw [div_pow, Real.sq_sqrt hprod_nn]
      have hsq_eq : (Real.sqrt (1 + r ^ 2)) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
      have hne1 : 1 + Real.sqrt (1 + r ^ 2) ≠ 0 := by positivity
      field_simp [hs.ne', hne1]
      nlinarith
    linarith
  · -- `∫₀¹ sin(t sin(2π u)) du = 0` by `u ↦ 1 - u` symmetry
    intro t
    have hsym := intervalIntegral.integral_comp_sub_left
      (fun u ↦ Real.sin (t * Real.sin (2 * Real.pi * u))) (1 : ℝ) (a := 0) (b := 1)
    simp only [sub_zero, sub_self] at hsym
    have hneg : ∀ u : ℝ, Real.sin (t * Real.sin (2 * Real.pi * (1 - u))) =
        -Real.sin (t * Real.sin (2 * Real.pi * u)) := by
      intro u
      have harg : 2 * Real.pi * (1 - u) = 2 * Real.pi - 2 * Real.pi * u := by ring
      rw [harg, Real.sin_two_pi_sub, mul_neg, Real.sin_neg]
    simp_rw [hneg, intervalIntegral.integral_neg] at hsym
    linarith

/-- First-order `C¹` regularity and total Fréchet derivative of a parametric antiderivative
`W(r, t) = ∫₀ᵗ f(r, u) du` on an open product `I ×ˢ univ ⊆ ℝ × ℝ`. -/
lemma parametric_antiderivative_C1 {I : Set ℝ} (hI : IsOpen I)
    (f f_r : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (I ×ˢ univ))
    (hf_r : ContinuousOn (Function.uncurry f_r) (I ×ˢ univ))
    (hderiv : ∀ r ∈ I, ∀ u : ℝ, HasDerivAt (fun x ↦ f x u) (f_r r u) r) :
    let W : ℝ × ℝ → ℝ := fun p ↦ ∫ u in (0 : ℝ)..p.2, f p.1 u
    let L : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p ↦
      (∫ u in (0 : ℝ)..p.2, f_r p.1 u) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (f p.1 p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
    (∀ p ∈ I ×ˢ (univ : Set ℝ), HasFDerivAt W (L p) p) ∧
    ContinuousOn L (I ×ˢ univ) ∧
    ContDiffOn ℝ 1 W (I ×ˢ univ) := by
  intro W L
  have hcont_slice : ∀ (g : ℝ → ℝ → ℝ), ContinuousOn (Function.uncurry g) (I ×ˢ univ) →
      ∀ r ∈ I, Continuous (fun u ↦ g r u) := fun g hg r hr ↦
    continuousOn_univ.mp
      (hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ ↦ ⟨hr, trivial⟩))
  -- Helper: `r ↦ ∫₀ᵗ f r u du` has derivative `∫₀ᵗ f_r r u du` for any fixed `t : ℝ`.
  have hWr : ∀ r₀ ∈ I, ∀ t : ℝ,
      HasDerivAt (fun r ↦ ∫ u in (0 : ℝ)..t, f r u) (∫ u in (0 : ℝ)..t, f_r r₀ u) r₀ := by
    intro r₀ hr₀ t
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hI r₀ hr₀
    have hcb_sub : Icc (r₀ - δ / 2) (r₀ + δ / 2) ⊆ I := fun r hr ↦ by
      apply hδ_sub
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hcomp : IsCompact (Icc (r₀ - δ / 2) (r₀ + δ / 2) ×ˢ uIcc (0 : ℝ) t) :=
      isCompact_Icc.prod isCompact_uIcc
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
      (hf_r.mono (Set.prod_mono hcb_sub (subset_univ _)))
    have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := f) (F' := f_r) (bound := fun _ ↦ M) (a := (0 : ℝ)) (b := t) (x₀ := r₀)
      (Metric.ball_mem_nhds r₀ (half_pos hδ_pos))
      (Filter.eventually_of_mem (Metric.ball_mem_nhds r₀ (half_pos hδ_pos)) fun r hr ↦
        (hcont_slice f hf r (hδ_sub (Metric.ball_subset_ball (by linarith) hr))).aestronglyMeasurable)
      ((hcont_slice f hf r₀ hr₀).intervalIntegrable 0 t)
      ((hcont_slice f_r hf_r r₀ hr₀).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u hu r hr ↦ by
        rw [Metric.mem_ball, Real.dist_eq] at hr
        have hr_mem : r ∈ Icc (r₀ - δ / 2) (r₀ + δ / 2) := by
          have := abs_lt.mp hr; exact ⟨by linarith, by linarith⟩
        exact hM (r, u) ⟨hr_mem, Set.uIoc_subset_uIcc hu⟩)
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      (Filter.Eventually.of_forall fun u _ r hr ↦
        hderiv r (hδ_sub (Metric.ball_subset_ball (by linarith) hr)) u)
    exact h.2
  -- Helper: `(r, t) ↦ ∫₀ᵗ g r u du` is continuous on `I ×ˢ univ` for any `ContinuousOn g (I ×ˢ univ)`.
  have hint_cont : ∀ g : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry g) (I ×ˢ univ) →
      ContinuousOn (fun p : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..p.2, g p.1 u) (I ×ˢ univ) := by
    intro g hg p₀ hp₀
    have hopen : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ
    refine (ContinuousAt.continuousWithinAt ?_)
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hI p₀.1 hp₀.1
    let r₁ := min (δ₁ / 2) 1
    have hr₁_pos : 0 < r₁ := lt_min (half_pos hδ₁_pos) one_pos
    have hcb_sub : Icc (p₀.1 - r₁) (p₀.1 + r₁) ⊆ I := fun r hr ↦ by
      apply hδ₁_sub; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have : r₁ ≤ δ₁ / 2 := min_le_left _ _
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    let K_u : Set ℝ := Icc (min 0 p₀.2 - 1) (max 0 p₀.2 + 1)
    have hK_comp : IsCompact (Icc (p₀.1 - r₁) (p₀.1 + r₁) ×ˢ K_u) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn
      (hg.mono (Set.prod_mono hcb_sub (subset_univ _)))
    have hM_nn : 0 ≤ M :=
      (norm_nonneg (g p₀.1 0)).trans
        (hM (p₀.1, 0) ⟨⟨by linarith, by linarith⟩, ⟨by linarith [min_le_left (0 : ℝ) p₀.2],
          by linarith [le_max_left (0 : ℝ) p₀.2]⟩⟩)
    -- Uniform continuity of `g` on the compact box.
    have hunif := hK_comp.uniformContinuousOn_of_continuous
      (hg.mono (Set.prod_mono hcb_sub (subset_univ _)))
    rw [Metric.uniformContinuousOn_iff] at hunif
    let Llen : ℝ := |p₀.2| + 1
    have hLlen_pos : 0 < Llen := by positivity
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hunif (ε / (2 * Llen)) (div_pos hε (by positivity))
    let δ := min r₁ (min δ₂ (ε / (2 * (M + 1))))
    have hδ_pos : 0 < δ := lt_min hr₁_pos (lt_min hδ₂_pos (div_pos hε (by positivity)))
    refine ⟨δ, hδ_pos, fun p hp ↦ ?_⟩
    have hdp1 : dist p.1 p₀.1 < δ := by
      rw [Prod.dist_eq] at hp; exact (le_max_left _ _).trans_lt hp
    have hdp2 : dist p.2 p₀.2 < δ := by
      rw [Prod.dist_eq] at hp; exact (le_max_right _ _).trans_lt hp
    have hp1_cb : p.1 ∈ Icc (p₀.1 - r₁) (p₀.1 + r₁) := by
      rw [Real.dist_eq, abs_lt] at hdp1
      have : δ ≤ r₁ := min_le_left _ _
      exact ⟨by linarith, by linarith⟩
    have hp1_I : p.1 ∈ I := hcb_sub hp1_cb
    have hsplit : (∫ u in (0 : ℝ)..p.2, g p.1 u) - (∫ u in (0 : ℝ)..p₀.2, g p₀.1 u) =
        ((∫ u in (0 : ℝ)..p₀.2, g p.1 u) - (∫ u in (0 : ℝ)..p₀.2, g p₀.1 u)) +
        (∫ u in p₀.2..p.2, g p.1 u) := by
      have hint1 : IntervalIntegrable (fun u ↦ g p.1 u) MeasureTheory.volume 0 p₀.2 :=
        (hcont_slice g hg p.1 hp1_I).intervalIntegrable 0 p₀.2
      have hint2 : IntervalIntegrable (fun u ↦ g p.1 u) MeasureTheory.volume p₀.2 p.2 :=
        (hcont_slice g hg p.1 hp1_I).intervalIntegrable p₀.2 p.2
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      ring
    rw [Real.dist_eq, hsplit]
    have hterm1 : |(∫ u in (0 : ℝ)..p₀.2, g p.1 u) - (∫ u in (0 : ℝ)..p₀.2, g p₀.1 u)| < ε / 2 := by
      rw [← intervalIntegral.integral_sub
        ((hcont_slice g hg p.1 hp1_I).intervalIntegrable 0 p₀.2)
        ((hcont_slice g hg p₀.1 hp₀.1).intervalIntegrable 0 p₀.2)]
      have hbd : ‖∫ u in (0 : ℝ)..p₀.2, (g p.1 u - g p₀.1 u)‖ ≤ (ε / (2 * Llen)) * |p₀.2 - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
        have hu_K : u ∈ K_u := by
          have := Set.uIoc_subset_uIcc hu
          rw [Set.uIcc] at this
          exact ⟨by linarith [this.1], by linarith [this.2]⟩
        have hd_pair : dist (p.1, u) (p₀.1, u) < δ₂ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact hdp1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        exact (hδ₂ (p.1, u) ⟨hp1_cb, hu_K⟩ (p₀.1, u) ⟨⟨by linarith, by linarith⟩, hu_K⟩ hd_pair).le
      rw [Real.norm_eq_abs, sub_zero] at hbd
      have hlt : (ε / (2 * Llen)) * |p₀.2| < ε / 2 := by
        have h1 : |p₀.2| < Llen := by dsimp only [Llen]; linarith
        have h2 : (ε / (2 * Llen)) * |p₀.2| < (ε / (2 * Llen)) * Llen :=
          mul_lt_mul_of_pos_left h1 (div_pos hε (by positivity))
        have h3 : (ε / (2 * Llen)) * Llen = ε / 2 := by field_simp [hLlen_pos.ne']
        linarith
      exact hbd.trans_lt hlt
    have hterm2 : |∫ u in p₀.2..p.2, g p.1 u| < ε / 2 := by
      have hbd : ‖∫ u in p₀.2..p.2, g p.1 u‖ ≤ M * |p.2 - p₀.2| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
        have hu_K : u ∈ K_u := by
          have hu' := Set.uIoc_subset_uIcc hu
          rw [Set.uIcc] at hu'
          have hd2 : |p.2 - p₀.2| < 1 := by
            rw [← Real.dist_eq]; exact hdp2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
          have hlo : min p₀.2 p.2 ≥ min 0 p₀.2 - 1 := by
            have := (abs_lt.mp hd2).1
            exact le_min (by linarith [min_le_right (0 : ℝ) p₀.2]) (by linarith [min_le_right (0 : ℝ) p₀.2])
          have hhi : max p₀.2 p.2 ≤ max 0 p₀.2 + 1 := by
            have := (abs_lt.mp hd2).2
            exact max_le (by linarith [le_max_right (0 : ℝ) p₀.2]) (by linarith [le_max_right (0 : ℝ) p₀.2])
          exact ⟨hlo.trans hu'.1, hu'.2.trans hhi⟩
        exact hM (p.1, u) ⟨hp1_cb, hu_K⟩
      rw [Real.norm_eq_abs] at hbd
      have hlt : M * |p.2 - p₀.2| < ε / 2 := by
        have hdp2' : |p.2 - p₀.2| < ε / (2 * (M + 1)) := by
          rw [← Real.dist_eq]; exact hdp2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have h1 : M * |p.2 - p₀.2| < (M + 1) * (ε / (2 * (M + 1))) := by
          have hnn : 0 ≤ |p.2 - p₀.2| := abs_nonneg _
          have hpos : 0 < ε / (2 * (M + 1)) := div_pos hε (by positivity)
          nlinarith
        have h2 : (M + 1) * (ε / (2 * (M + 1))) = ε / 2 := by
          have : M + 1 ≠ 0 := by positivity
          field_simp [this]
        linarith
      exact hbd.trans_lt hlt
    exact (abs_add_le _ _).trans_lt (by linarith)
  have hL_cont : ContinuousOn L (I ×ˢ univ) := by
    refine ContinuousOn.add ?_ ?_
    · exact (hint_cont f_r hf_r).smul continuousOn_const
    · exact hf.smul continuousOn_const
  -- Show `HasFDerivAt W (L p) p` for all `p ∈ I ×ˢ univ` via mean value theorem on the two coordinates.
  have hW_fderiv : ∀ p₀ ∈ I ×ˢ (univ : Set ℝ), HasFDerivAt W (L p₀) p₀ := by
    intro p₀ hp₀
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hI p₀.1 hp₀.1
    have hL_ca : ContinuousAt L p₀ := (hL_cont p₀ hp₀).continuousAt ((hI.prod isOpen_univ).mem_nhds hp₀)
    have hf_ca : ContinuousAt (Function.uncurry f) p₀ :=
      (hf p₀ hp₀).continuousAt ((hI.prod isOpen_univ).mem_nhds hp₀)
    have hfr_ca : ContinuousAt (fun p : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..p.2, f_r p.1 u) p₀ :=
      ((hint_cont f_r hf_r) p₀ hp₀).continuousAt ((hI.prod isOpen_univ).mem_nhds hp₀)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hf_ca (c / 2) (half_pos hc)
    obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.continuousAt_iff.mp hfr_ca (c / 2) (half_pos hc)
    let δ := min δ₁ (min δ₂ δ₃)
    have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos)
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ × ℝ) hδ_pos) fun h hh ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hh1 : |h.1| < δ := by simpa [Real.norm_eq_abs] using (norm_fst_le h).trans_lt hh
    have hh2 : |h.2| < δ := by simpa [Real.norm_eq_abs] using (norm_snd_le h).trans_lt hh
    have hp1_mem : p₀.1 + h.1 ∈ I := hδ₁_sub (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
      exact hh1.trans_le (min_le_left _ _))
    -- Split `W(p₀ + h) - W(p₀) - L p₀ h = [W(p₀.1 + h.1, p₀.2) - W(p₀.1, p₀.2) - W_r(p₀) h.1] + [∫_{p₀.2}^{p₀.2+h.2} (f(p₀.1 + h.1, u) - f(p₀.1, p₀.2)) du]`.
    have hsplit : W (p₀ + h) - W p₀ - L p₀ h =
        ((∫ u in (0 : ℝ)..p₀.2, f (p₀.1 + h.1) u) - (∫ u in (0 : ℝ)..p₀.2, f p₀.1 u) -
          h.1 * ∫ u in (0 : ℝ)..p₀.2, f_r p₀.1 u) +
        (∫ u in p₀.2..(p₀.2 + h.2), (f (p₀.1 + h.1) u - f p₀.1 p₀.2)) := by
      have hint1 : IntervalIntegrable (fun u ↦ f (p₀.1 + h.1) u) MeasureTheory.volume 0 p₀.2 :=
        (hcont_slice f hf (p₀.1 + h.1) hp1_mem).intervalIntegrable 0 p₀.2
      have hint2 : IntervalIntegrable (fun u ↦ f (p₀.1 + h.1) u) MeasureTheory.volume p₀.2 (p₀.2 + h.2) :=
        (hcont_slice f hf (p₀.1 + h.1) hp1_mem).intervalIntegrable p₀.2 (p₀.2 + h.2)
      have hW_add : W (p₀ + h) = (∫ u in (0 : ℝ)..p₀.2, f (p₀.1 + h.1) u) +
          ∫ u in p₀.2..(p₀.2 + h.2), f (p₀.1 + h.1) u := by
        dsimp only [W]
        exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
      rw [hW_add, intervalIntegral.integral_sub hint2 intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
      dsimp only [W, L]
      simp [smul_eq_mul]
      ring
    rw [hsplit]
    -- Bound term 1 by `(c / 2) * |h.1|` using MVT on `r ↦ ∫₀^{p₀.2} f r u du - r * W_r(p₀)`.
    have hterm1 : ‖(∫ u in (0 : ℝ)..p₀.2, f (p₀.1 + h.1) u) - (∫ u in (0 : ℝ)..p₀.2, f p₀.1 u) -
        h.1 * ∫ u in (0 : ℝ)..p₀.2, f_r p₀.1 u‖ ≤ (c / 2) * |h.1| := by
      let φ : ℝ → ℝ := fun r ↦ (∫ u in (0 : ℝ)..p₀.2, f r u) - r * ∫ u in (0 : ℝ)..p₀.2, f_r p₀.1 u
      have hφ_eq : φ (p₀.1 + h.1) - φ p₀.1 =
          (∫ u in (0 : ℝ)..p₀.2, f (p₀.1 + h.1) u) - (∫ u in (0 : ℝ)..p₀.2, f p₀.1 u) -
            h.1 * ∫ u in (0 : ℝ)..p₀.2, f_r p₀.1 u := by dsimp only [φ]; ring
      rw [← hφ_eq]
      have hseg : ∀ r ∈ Set.uIcc p₀.1 (p₀.1 + h.1), r ∈ I ∧ dist (r, p₀.2) p₀ < δ₃ := by
        intro r hr
        have hr_abs : |r - p₀.1| ≤ |h.1| := by
          rw [Set.uIcc] at hr
          rcases le_total 0 h.1 with hh1_nn | hh1_np
          · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hr
            rw [abs_of_nonneg (by linarith [hr.1]), abs_of_nonneg hh1_nn]; linarith [hr.2]
          · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hr
            rw [abs_of_nonpos (by linarith [hr.2]), abs_of_nonpos hh1_np]; linarith [hr.1]
        refine ⟨hδ₁_sub (by rw [Metric.mem_ball, Real.dist_eq]; exact hr_abs.trans_lt (hh1.trans_le (min_le_left _ _))), ?_⟩
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        exact hr_abs.trans_lt (hh1.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      have hφ_deriv : ∀ r ∈ Set.uIcc p₀.1 (p₀.1 + h.1),
          HasDerivAt φ ((∫ u in (0 : ℝ)..p₀.2, f_r r u) - ∫ u in (0 : ℝ)..p₀.2, f_r p₀.1 u) r := by
        intro r hr
        have h1 := hWr r (hseg r hr).1 p₀.2
        have h2 := (hasDerivAt_id r).mul_const (∫ u in (0 : ℝ)..p₀.2, f_r p₀.1 u)
        simpa [φ] using h1.fun_sub h2
      have hφ_bd : ∀ r ∈ Set.uIcc p₀.1 (p₀.1 + h.1),
          ‖(∫ u in (0 : ℝ)..p₀.2, f_r r u) - ∫ u in (0 : ℝ)..p₀.2, f_r p₀.1 u‖ ≤ c / 2 := by
        intro r hr
        rw [← dist_eq_norm]
        exact (hδ₃ (hseg r hr).2).le
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := φ) (f' := fun r ↦ (∫ u in (0 : ℝ)..p₀.2, f_r r u) - ∫ u in (0 : ℝ)..p₀.2, f_r p₀.1 u)
        (s := Set.uIcc p₀.1 (p₀.1 + h.1)) (C := c / 2)
        (fun r hr ↦ (hφ_deriv r hr).hasDerivWithinAt) hφ_bd (convex_uIcc _ _)
        (Set.left_mem_uIcc) (Set.right_mem_uIcc)
      simpa [add_sub_cancel_left, Real.norm_eq_abs] using hmvt
    -- Bound term 2 by `(c / 2) * |h.2|`.
    have hterm2 : ‖∫ u in p₀.2..(p₀.2 + h.2), (f (p₀.1 + h.1) u - f p₀.1 p₀.2)‖ ≤ (c / 2) * |h.2| := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := c / 2)
        (a := p₀.2) (b := p₀.2 + h.2) (f := fun u ↦ f (p₀.1 + h.1) u - f p₀.1 p₀.2) fun u hu ↦ by
        have hu' := Set.uIoc_subset_uIcc hu
        have hu_abs : |u - p₀.2| ≤ |h.2| := by
          rw [Set.uIcc] at hu'
          rcases le_total 0 h.2 with hh2_nn | hh2_np
          · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hu'
            rw [abs_of_nonneg (by linarith [hu'.1]), abs_of_nonneg hh2_nn]; linarith [hu'.2]
          · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hu'
            rw [abs_of_nonpos (by linarith [hu'.2]), abs_of_nonpos hh2_np]; linarith [hu'.1]
        have hd : dist (p₀.1 + h.1, u) p₀ < δ₂ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
          exact max_lt (hh1.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
            (hu_abs.trans_lt (hh2.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
        rw [← dist_eq_norm]
        exact (hδ₂ hd).le
      simpa [add_sub_cancel_left] using hbd
    have h1_le : |h.1| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_fst_le h
    have h2_le : |h.2| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_snd_le h
    calc ‖((∫ u in (0 : ℝ)..p₀.2, f (p₀.1 + h.1) u) - (∫ u in (0 : ℝ)..p₀.2, f p₀.1 u) -
            h.1 * ∫ u in (0 : ℝ)..p₀.2, f_r p₀.1 u) +
          (∫ u in p₀.2..(p₀.2 + h.2), (f (p₀.1 + h.1) u - f p₀.1 p₀.2))‖
        ≤ (c / 2) * |h.1| + (c / 2) * |h.2| := (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
      _ ≤ (c / 2) * ‖h‖ + (c / 2) * ‖h‖ :=
          add_le_add (mul_le_mul_of_nonneg_left h1_le (by positivity))
            (mul_le_mul_of_nonneg_left h2_le (by positivity))
      _ = c * ‖h‖ := by ring
  refine ⟨hW_fderiv, hL_cont, ?_⟩
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen (hI.prod isOpen_univ)]
  refine ⟨fun p hp ↦ (hW_fderiv p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [show (↑(0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero]
  exact hL_cont.congr fun p hp ↦ (hW_fderiv p hp).fderiv

/-- Second-order `C²` regularity of a parametric antiderivative `W(r, t) = ∫₀ᵗ f(r, u) du`
on `I ×ˢ univ`, plus global 1-periodicity and uniform bounds on `W` and `∂_r W` over
`[-1/4, 1/4] × ℝ` when `f(r, ·)` is 1-periodic with zero mean. -/
lemma parametric_antiderivative_C2 {I : Set ℝ} (hI : IsOpen I)
    (f f_r f_rr : ℝ → ℝ → ℝ)
    (hf_C1 : ContDiffOn ℝ 1 (Function.uncurry f) (I ×ˢ univ))
    (hf_r : ContinuousOn (Function.uncurry f_r) (I ×ˢ univ))
    (hf_rr : ContinuousOn (Function.uncurry f_rr) (I ×ˢ univ))
    (h1 : ∀ r ∈ I, ∀ u : ℝ, HasDerivAt (fun x ↦ f x u) (f_r r u) r)
    (h2 : ∀ r ∈ I, ∀ u : ℝ, HasDerivAt (fun x ↦ f_r x u) (f_rr r u) r) :
    let W : ℝ × ℝ → ℝ := fun p ↦ ∫ u in (0 : ℝ)..p.2, f p.1 u
    let W_r : ℝ × ℝ → ℝ := fun p ↦ ∫ u in (0 : ℝ)..p.2, f_r p.1 u
    ContDiffOn ℝ 2 W (I ×ˢ univ) ∧
    (∀ p ∈ I ×ˢ (univ : Set ℝ), HasFDerivAt W
      (W_r p • ContinuousLinearMap.fst ℝ ℝ ℝ + f p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p) ∧
    ContinuousOn W_r (I ×ˢ univ) := by
  intro W W_r
  have hC1_f := parametric_antiderivative_C1 hI f f_r hf_C1.continuousOn hf_r h1
  have hC1_fr := parametric_antiderivative_C1 hI f_r f_rr hf_r hf_rr h2
  refine ⟨?_, hC1_f.1, hC1_fr.2.2.continuousOn⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen (hI.prod isOpen_univ)]
  refine ⟨fun p hp ↦ (hC1_f.1 p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have hL_C1 : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ ↦ W_r p • ContinuousLinearMap.fst ℝ ℝ ℝ +
        f p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) (I ×ˢ univ) :=
    (hC1_fr.2.2.smul contDiffOn_const).add (hf_C1.smul contDiffOn_const)
  exact hL_C1.congr fun p hp ↦ (hC1_f.1 p hp).fderiv

/-- Smooth variable-amplitude Bessel corrugation potentials `W_cos, W_sin : ℝ × ℝ → ℝ` on
`(-1/3, 1/3) × ℝ`:
1. `ContDiffOn ℝ 2` on `(-1/3, 1/3) × ℝ`,
2. `W_cos (0, t) = 0` and `W_sin (0, t) = 0` for all `t`,
3. `∂_t W_cos (r, t) = √(1 + r²) cos(α(r) sin(2π t)) - 1` and
   `∂_t W_sin (r, t) = √(1 + r²) sin(α(r) sin(2π t))`,
4. Uniform global bound `|W_cos|, |W_sin|, |∂_r W_cos|, |∂_r W_sin| ≤ C` on `[-1/4, 1/4] × ℝ`. -/
theorem bessel_corrugation_potentials :
    ∃ (α : ℝ → ℝ) (W_cos W_sin W_cos_r W_sin_r : ℝ × ℝ → ℝ) (C : ℝ),
      0 ≤ C ∧
      ContDiffOn ℝ 2 α (Ioo (-(1 / 3 : ℝ)) (1 / 3)) ∧
      α 0 = 0 ∧
      (∀ r ∈ Ioo (-(1 / 3 : ℝ)) (1 / 3), |α r| < 1) ∧
      ContDiffOn ℝ 2 W_cos (Ioo (-(1 / 3 : ℝ)) (1 / 3) ×ˢ univ) ∧
      ContDiffOn ℝ 2 W_sin (Ioo (-(1 / 3 : ℝ)) (1 / 3) ×ˢ univ) ∧
      (∀ t : ℝ, W_cos (0, t) = 0 ∧ W_sin (0, t) = 0) ∧
      (∀ r ∈ Ioo (-(1 / 3 : ℝ)) (1 / 3), ∀ t : ℝ,
        HasFDerivAt W_cos
          (W_cos_r (r, t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (Real.sqrt (1 + r ^ 2) * Real.cos (α r * Real.sin (2 * Real.pi * t)) - 1) •
              ContinuousLinearMap.snd ℝ ℝ ℝ) (r, t) ∧
        HasFDerivAt W_sin
          (W_sin_r (r, t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (Real.sqrt (1 + r ^ 2) * Real.sin (α r * Real.sin (2 * Real.pi * t))) •
              ContinuousLinearMap.snd ℝ ℝ ℝ) (r, t)) ∧
      (∀ r ∈ Icc (-(1 / 4 : ℝ)) (1 / 4), ∀ t : ℝ,
        |W_cos (r, t)| ≤ C ∧ |W_sin (r, t)| ≤ C ∧
        |W_cos_r (r, t)| ≤ C ∧ |W_sin_r (r, t)| ≤ C) := by
  obtain ⟨α, hα_C2, hα0, hα_lt1, hα_cos, hα_sin⟩ := bessel_corrugation_angle
  let I : Set ℝ := Ioo (-(1 / 3 : ℝ)) (1 / 3)
  have hI : IsOpen I := isOpen_Ioo
  let α' : ℝ → ℝ := deriv α
  let α'' : ℝ → ℝ := deriv α'
  have hα_C2' : ContDiffOn ℝ ((1 : ℕ) + 1) α I := hα_C2
  have hα_deriv : ∀ r ∈ I, HasDerivAt α (α' r) r := fun r hr ↦
    ((hα_C2.differentiableOn (by norm_num) r hr).differentiableAt (hI.mem_nhds hr)).hasDerivAt
  have hα'_C1 : ContDiffOn ℝ 1 α' I :=
    ((contDiffOn_succ_iff_deriv_of_isOpen hI).mp hα_C2').2.2
  have hα'_deriv : ∀ r ∈ I, HasDerivAt α' (α'' r) r := fun r hr ↦
    ((hα'_C1.differentiableOn (by norm_num) r hr).differentiableAt (hI.mem_nhds hr)).hasDerivAt
  have hα''_cont : ContinuousOn α'' I := by
    have h1 : ContDiffOn ℝ ((0 : ℕ) + 1) α' I := hα'_C1
    have h2 := ((contDiffOn_succ_iff_deriv_of_isOpen hI).mp h1).2.2
    rw [show (↑(0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero] at h2
    exact h2
  -- Helper derivatives of `s(r) = √(1 + r²)`: `s'(r) = r / s(r)`, `s''(r) = 1 / s(r)^3`.
  let sr : ℝ → ℝ := fun r ↦ Real.sqrt (1 + r ^ 2)
  let sr' : ℝ → ℝ := fun r ↦ r / sr r
  let sr'' : ℝ → ℝ := fun r ↦ 1 / (sr r) ^ 3
  have hsr_pos : ∀ r : ℝ, 0 < sr r := fun r ↦ Real.sqrt_pos.mpr (by positivity)
  have hsr_deriv : ∀ r : ℝ, HasDerivAt sr (sr' r) r := fun r ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_const r (1 : ℝ)).fun_add (hasDerivAt_pow 2 r)
    have h2 := h1.sqrt (by positivity : (1 + r ^ 2 : ℝ) ≠ 0)
    convert h2 using 1
    dsimp only [sr', sr]; field_simp [(hsr_pos r).ne']
  have hsr'_deriv : ∀ r : ℝ, HasDerivAt sr' (sr'' r) r := fun r ↦ by
    have h := (hasDerivAt_id' r).fun_div (hsr_deriv r) (hsr_pos r).ne'
    convert h using 1
    dsimp only [sr'', sr', sr]
    have hsq : Real.sqrt (1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
    field_simp [(hsr_pos r).ne']
    nlinarith
  -- Define `fc(r, u) = sr(r) cos(α(r) sin(2π u)) - 1` and `fs(r, u) = sr(r) sin(α(r) sin(2π u))`
  -- along with their first and second `r`-derivatives.
  let ω : ℝ → ℝ := fun u ↦ Real.sin (2 * Real.pi * u)
  let fc : ℝ → ℝ → ℝ := fun r u ↦ sr r * Real.cos (α r * ω u) - 1
  let fc_r : ℝ → ℝ → ℝ := fun r u ↦
    sr' r * Real.cos (α r * ω u) - sr r * (α' r * ω u) * Real.sin (α r * ω u)
  let fc_rr : ℝ → ℝ → ℝ := fun r u ↦
    sr'' r * Real.cos (α r * ω u) - 2 * sr' r * (α' r * ω u) * Real.sin (α r * ω u) -
    sr r * (α'' r * ω u) * Real.sin (α r * ω u) -
    sr r * (α' r * ω u) ^ 2 * Real.cos (α r * ω u)
  let fs : ℝ → ℝ → ℝ := fun r u ↦ sr r * Real.sin (α r * ω u)
  let fs_r : ℝ → ℝ → ℝ := fun r u ↦
    sr' r * Real.sin (α r * ω u) + sr r * (α' r * ω u) * Real.cos (α r * ω u)
  let fs_rr : ℝ → ℝ → ℝ := fun r u ↦
    sr'' r * Real.sin (α r * ω u) + 2 * sr' r * (α' r * ω u) * Real.cos (α r * ω u) +
    sr r * (α'' r * ω u) * Real.cos (α r * ω u) -
    sr r * (α' r * ω u) ^ 2 * Real.sin (α r * ω u)
  have hfc_d1 : ∀ r ∈ I, ∀ u : ℝ, HasDerivAt (fun x ↦ fc x u) (fc_r r u) r := fun r hr u ↦ by
    have hθ : HasDerivAt (fun x ↦ α x * ω u) (α' r * ω u) r := (hα_deriv r hr).mul_const (ω u)
    have h := ((hsr_deriv r).fun_mul hθ.cos).sub_const 1
    convert h using 1; dsimp only [fc_r]; ring
  have hfc_d2 : ∀ r ∈ I, ∀ u : ℝ, HasDerivAt (fun x ↦ fc_r x u) (fc_rr r u) r := fun r hr u ↦ by
    have hθ : HasDerivAt (fun x ↦ α x * ω u) (α' r * ω u) r := (hα_deriv r hr).mul_const (ω u)
    have hθ' : HasDerivAt (fun x ↦ α' x * ω u) (α'' r * ω u) r := (hα'_deriv r hr).mul_const (ω u)
    have h1 := (hsr'_deriv r).fun_mul hθ.cos
    have h2 := ((hsr_deriv r).fun_mul hθ').fun_mul hθ.sin
    convert h1.fun_sub h2 using 1; dsimp only [fc_rr]; ring
  have hfs_d1 : ∀ r ∈ I, ∀ u : ℝ, HasDerivAt (fun x ↦ fs x u) (fs_r r u) r := fun r hr u ↦ by
    have hθ : HasDerivAt (fun x ↦ α x * ω u) (α' r * ω u) r := (hα_deriv r hr).mul_const (ω u)
    have h := (hsr_deriv r).fun_mul hθ.sin
    convert h using 1; dsimp only [fs_r]; ring
  have hfs_d2 : ∀ r ∈ I, ∀ u : ℝ, HasDerivAt (fun x ↦ fs_r x u) (fs_rr r u) r := fun r hr u ↦ by
    have hθ : HasDerivAt (fun x ↦ α x * ω u) (α' r * ω u) r := (hα_deriv r hr).mul_const (ω u)
    have hθ' : HasDerivAt (fun x ↦ α' x * ω u) (α'' r * ω u) r := (hα'_deriv r hr).mul_const (ω u)
    have h1 := (hsr'_deriv r).fun_mul hθ.sin
    have h2 := ((hsr_deriv r).fun_mul hθ').fun_mul hθ.cos
    convert h1.fun_add h2 using 1; dsimp only [fs_rr]; ring
  have hsr_C1 : ContDiff ℝ 1 sr :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt (fun r ↦ by positivity)
  have hα_C1 : ContDiffOn ℝ 1 α I := hα_C2.of_le (by norm_num)
  have hα_prod_C1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ α p.1 * ω p.2) (I ×ˢ univ) :=
    (hα_C1.comp (contDiffOn_fst (s := I ×ˢ (univ : Set ℝ))) (fun p hp ↦ hp.1)).mul
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)).contDiffOn)
  have hfc_C1 : ContDiffOn ℝ 1 (Function.uncurry fc) (I ×ˢ univ) :=
    ((hsr_C1.comp contDiff_fst).contDiffOn.mul hα_prod_C1.cos).sub contDiffOn_const
  have hfs_C1 : ContDiffOn ℝ 1 (Function.uncurry fs) (I ×ˢ univ) :=
    (hsr_C1.comp contDiff_fst).contDiffOn.mul hα_prod_C1.sin
  have hsr_cont : Continuous sr := hsr_C1.continuous
  have hsr'_cont : Continuous sr' := continuous_id.div hsr_cont (fun r ↦ (hsr_pos r).ne')
  have hsr''_cont : Continuous sr'' := continuous_const.div (hsr_cont.pow 3) (fun r ↦ pow_ne_zero 3 (hsr_pos r).ne')
  have hα_cont : ContinuousOn (fun p : ℝ × ℝ ↦ α p.1) (I ×ˢ univ) :=
    hα_C1.continuousOn.comp continuousOn_fst (fun p hp ↦ hp.1)
  have hα'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ α' p.1) (I ×ˢ univ) :=
    hα'_C1.continuousOn.comp continuousOn_fst (fun p hp ↦ hp.1)
  have hα''_cont_p : ContinuousOn (fun p : ℝ × ℝ ↦ α'' p.1) (I ×ˢ univ) :=
    hα''_cont.comp continuousOn_fst (fun p hp ↦ hp.1)
  have hω_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ω p.2) (I ×ˢ univ) := by
    have : Continuous (fun p : ℝ × ℝ ↦ ω p.2) := by dsimp only [ω]; fun_prop
    exact this.continuousOn
  have hcos_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Real.cos (α p.1 * ω p.2)) (I ×ˢ univ) :=
    Real.continuous_cos.comp_continuousOn (hα_cont.mul hω_cont)
  have hsin_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sin (α p.1 * ω p.2)) (I ×ˢ univ) :=
    Real.continuous_sin.comp_continuousOn (hα_cont.mul hω_cont)
  have hfc_r_cont : ContinuousOn (Function.uncurry fc_r) (I ×ˢ univ) :=
    ((hsr'_cont.comp continuous_fst).continuousOn.mul hcos_cont).sub
      (((hsr_cont.comp continuous_fst).continuousOn.mul (hα'_cont.mul hω_cont)).mul hsin_cont)
  have hfc_rr_cont : ContinuousOn (Function.uncurry fc_rr) (I ×ˢ univ) :=
    ((((hsr''_cont.comp continuous_fst).continuousOn.mul hcos_cont).sub
      (((continuousOn_const.mul (hsr'_cont.comp continuous_fst).continuousOn).mul (hα'_cont.mul hω_cont)).mul hsin_cont)).sub
      (((hsr_cont.comp continuous_fst).continuousOn.mul (hα''_cont_p.mul hω_cont)).mul hsin_cont)).sub
      (((hsr_cont.comp continuous_fst).continuousOn.mul ((hα'_cont.mul hω_cont).pow 2)).mul hcos_cont)
  have hfs_r_cont : ContinuousOn (Function.uncurry fs_r) (I ×ˢ univ) :=
    ((hsr'_cont.comp continuous_fst).continuousOn.mul hsin_cont).add
      (((hsr_cont.comp continuous_fst).continuousOn.mul (hα'_cont.mul hω_cont)).mul hcos_cont)
  have hfs_rr_cont : ContinuousOn (Function.uncurry fs_rr) (I ×ˢ univ) :=
    ((((hsr''_cont.comp continuous_fst).continuousOn.mul hsin_cont).add
      (((continuousOn_const.mul (hsr'_cont.comp continuous_fst).continuousOn).mul (hα'_cont.mul hω_cont)).mul hcos_cont)).add
      (((hsr_cont.comp continuous_fst).continuousOn.mul (hα''_cont_p.mul hω_cont)).mul hcos_cont)).sub
      (((hsr_cont.comp continuous_fst).continuousOn.mul ((hα'_cont.mul hω_cont).pow 2)).mul hsin_cont)
  have hWc := parametric_antiderivative_C2 hI fc fc_r fc_rr hfc_C1 hfc_r_cont hfc_rr_cont hfc_d1 hfc_d2
  have hWs := parametric_antiderivative_C2 hI fs fs_r fs_rr hfs_C1 hfs_r_cont hfs_rr_cont hfs_d1 hfs_d2
  let W_cos : ℝ × ℝ → ℝ := fun p ↦ ∫ u in (0 : ℝ)..p.2, fc p.1 u
  let W_sin : ℝ × ℝ → ℝ := fun p ↦ ∫ u in (0 : ℝ)..p.2, fs p.1 u
  let W_cos_r : ℝ × ℝ → ℝ := fun p ↦ ∫ u in (0 : ℝ)..p.2, fc_r p.1 u
  let W_sin_r : ℝ × ℝ → ℝ := fun p ↦ ∫ u in (0 : ℝ)..p.2, fs_r p.1 u
  -- 1-periodicity of `W_cos`, `W_sin`, `W_cos_r`, `W_sin_r` in `t` for `r ∈ I`.
  have hper_int : ∀ (g : ℝ → ℝ → ℝ), ContinuousOn (Function.uncurry g) (I ×ˢ univ) →
      (∀ r ∈ I, Function.Periodic (g r) 1) →
      (∀ r ∈ I, (∫ u in (0 : ℝ)..1, g r u) = 0) →
      ∀ r ∈ I, Function.Periodic (fun t ↦ ∫ u in (0 : ℝ)..t, g r u) 1 := by
    intro g hg hper hzero r hr t
    have hcont : Continuous (g r) :=
      continuousOn_univ.mp (hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ ↦ ⟨hr, trivial⟩))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) t (t + 1))
    have hshift : (∫ u in t..(t + 1), g r u) = ∫ u in (0 : ℝ)..1, g r u :=
      (hper r hr).intervalIntegral_add_eq t 0 |>.trans (by simp)
    linarith [hzero r hr]
  have hω_per : Function.Periodic ω 1 := fun u ↦ by
    dsimp only [ω]; rw [mul_add, mul_one, Real.sin_add_two_pi]
  have hWc_per : ∀ r ∈ I, Function.Periodic (fun t ↦ W_cos (r, t)) 1 :=
    hper_int fc hfc_C1.continuousOn (fun r _ u ↦ by simp [fc, hω_per u]) (fun r hr ↦ by
      dsimp only [fc]
      rw [intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) 0 1) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, hα_cos r hr]
      simp [sr, mul_inv_cancel₀ (hsr_pos r).ne'])
  have hWs_per : ∀ r ∈ I, Function.Periodic (fun t ↦ W_sin (r, t)) 1 :=
    hper_int fs hfs_C1.continuousOn (fun r _ u ↦ by simp [fs, hω_per u]) (fun r _ ↦ by
      dsimp only [fs]
      rw [intervalIntegral.integral_const_mul, hα_sin (α r), mul_zero])
  -- Differentiate `W_cos (r, t + 1) = W_cos (r, t)` in `r` to get 1-periodicity of `W_cos_r` and `W_sin_r`!
  have hWcr_per : ∀ r ∈ I, Function.Periodic (fun t ↦ W_cos_r (r, t)) 1 := by
    intro r hr t
    have hd1 : HasDerivAt (fun x ↦ W_cos (x, t + 1)) (W_cos_r (r, t + 1)) r := by
      have hcomp := (hWc.2.1 (r, t + 1) ⟨hr, trivial⟩).comp_hasDerivAt r
        ((hasDerivAt_id r).prodMk (hasDerivAt_const r (t + 1)))
      simpa [Function.comp_def, W_cos, W_cos_r] using hcomp
    have hd2 : HasDerivAt (fun x ↦ W_cos (x, t)) (W_cos_r (r, t)) r := by
      have hcomp := (hWc.2.1 (r, t) ⟨hr, trivial⟩).comp_hasDerivAt r
        ((hasDerivAt_id r).prodMk (hasDerivAt_const r t))
      simpa [Function.comp_def, W_cos, W_cos_r] using hcomp
    have hev : (fun x ↦ W_cos (x, t + 1)) =ᶠ[nhds r] (fun x ↦ W_cos (x, t)) :=
      Filter.eventually_of_mem (hI.mem_nhds hr) fun x hx ↦ hWc_per x hx t
    exact (hd1.congr_of_eventuallyEq hev.symm).unique hd2
  have hWsr_per : ∀ r ∈ I, Function.Periodic (fun t ↦ W_sin_r (r, t)) 1 := by
    intro r hr t
    have hd1 : HasDerivAt (fun x ↦ W_sin (x, t + 1)) (W_sin_r (r, t + 1)) r := by
      have hcomp := (hWs.2.1 (r, t + 1) ⟨hr, trivial⟩).comp_hasDerivAt r
        ((hasDerivAt_id r).prodMk (hasDerivAt_const r (t + 1)))
      simpa [Function.comp_def, W_sin, W_sin_r] using hcomp
    have hd2 : HasDerivAt (fun x ↦ W_sin (x, t)) (W_sin_r (r, t)) r := by
      have hcomp := (hWs.2.1 (r, t) ⟨hr, trivial⟩).comp_hasDerivAt r
        ((hasDerivAt_id r).prodMk (hasDerivAt_const r t))
      simpa [Function.comp_def, W_sin, W_sin_r] using hcomp
    have hev : (fun x ↦ W_sin (x, t + 1)) =ᶠ[nhds r] (fun x ↦ W_sin (x, t)) :=
      Filter.eventually_of_mem (hI.mem_nhds hr) fun x hx ↦ hWs_per x hx t
    exact (hd1.congr_of_eventuallyEq hev.symm).unique hd2
  -- Uniform bound on `[-1/4, 1/4] × [0, 1]` extends to `[-1/4, 1/4] × ℝ` by 1-periodicity.
  have hK_sub : Icc (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Icc (0 : ℝ) 1 ⊆ I ×ˢ univ :=
    Set.prod_mono (fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩) (subset_univ _)
  have hK_comp : IsCompact (Icc (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C1, hC1⟩ := hK_comp.exists_bound_of_continuousOn (hWc.1.continuousOn.mono hK_sub)
  obtain ⟨C2, hC2⟩ := hK_comp.exists_bound_of_continuousOn (hWs.1.continuousOn.mono hK_sub)
  obtain ⟨C3, hC3⟩ := hK_comp.exists_bound_of_continuousOn (hWc.2.2.mono hK_sub)
  obtain ⟨C4, hC4⟩ := hK_comp.exists_bound_of_continuousOn (hWs.2.2.mono hK_sub)
  let C : ℝ := max (max C1 C2) (max C3 (max C4 0))
  have hC_nn : 0 ≤ C := (le_max_right C4 0).trans ((le_max_right C3 _).trans (le_max_right _ _))
  refine ⟨α, W_cos, W_sin, W_cos_r, W_sin_r, C, hC_nn, hα_C2, hα0, hα_lt1,
    hWc.1, hWs.1, ?_, ?_, ?_⟩
  · intro t
    constructor
    · dsimp only [W_cos, fc, sr]; simp [hα0]
    · dsimp only [W_sin, fs, sr]; simp [hα0]
  · intro r hr t
    exact ⟨hWc.2.1 (r, t) ⟨hr, trivial⟩, hWs.2.1 (r, t) ⟨hr, trivial⟩⟩
  · intro r hr t
    have hrI : r ∈ I := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hfr : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have hper_eq : ∀ f : ℝ → ℝ, Function.Periodic f 1 → f t = f (Int.fract t) := fun f hf ↦ by
      have h1 : t = Int.fract t + (⌊t⌋ : ℝ) * 1 := by rw [Int.fract]; ring
      conv_lhs => rw [h1]
      exact hf.int_mul ⌊t⌋ (Int.fract t)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hper_eq (fun u ↦ W_cos (r, u)) (hWc_per r hrI)]
      have h := hC1 (r, Int.fract t) ⟨hr, hfr⟩
      rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_left _ _).trans (le_max_left _ _))
    · rw [hper_eq (fun u ↦ W_sin (r, u)) (hWs_per r hrI)]
      have h := hC2 (r, Int.fract t) ⟨hr, hfr⟩
      rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_right _ _).trans (le_max_left _ _))
    · rw [hper_eq (fun u ↦ W_cos_r (r, u)) (hWcr_per r hrI)]
      have h := hC3 (r, Int.fract t) ⟨hr, hfr⟩
      rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [hper_eq (fun u ↦ W_sin_r (r, u)) (hWsr_per r hrI)]
      have h := hC4 (r, Int.fract t) ⟨hr, hfr⟩
      rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- Variable-amplitude `C²` Nash–Kuiper corrugation step (Eq. (36) using the smooth Bessel
potentials `W_cos`, `W_sin`): for a `C²` map `V` on open `Ω` with `c_imm ‖v‖ ≤ ‖dV(x₀) v‖`,
unit `u`, and `C²` amplitude `a : PL.𝔼 n → ℝ` with `|a x| ≤ c_imm / 4` and `‖da x‖ ≤ C_a`,
produces `V_new` (`ContDiffOn ℝ 2 V_new Ω`), `C⁰`-close to `V`, equal to `V` where `a x = 0`,
whose leading derivative increases the frozen metric `‖dV(x₀) v‖²` by **exact** `a(x)² ⟨u, v⟩²`
at **every** point `x ∈ Ω` (including the cutoff transition zone). -/
theorem variable_amp_corrugation_step {n N : ℕ} (hcodim : n < N)
    (Ω : Set (PL.𝔼 n)) (hΩ : IsOpen Ω)
    (V : PL.𝔼 n → PL.𝔼 N) (hV : ContDiffOn ℝ 2 V Ω)
    (x₀ : PL.𝔼 n) (c_imm : ℝ) (hc_imm : 0 < c_imm)
    (himm_quant : ∀ v : PL.𝔼 n, c_imm * ‖v‖ ≤ ‖fderiv ℝ V x₀ v‖)
    (u : PL.𝔼 n) (hu : ‖u‖ = 1)
    (a : PL.𝔼 n → ℝ) (ha_C2 : ContDiff ℝ 2 a)
    (ha_bd : ∀ x, |a x| ≤ c_imm / 4)
    (C_a : ℝ) (hCa : 0 ≤ C_a) (ha_deriv : ∀ x, ‖fderiv ℝ a x‖ ≤ C_a)
    (ε_C0 ε_deriv : ℝ) (hε0 : 0 < ε_C0) (hεd : 0 < ε_deriv) :
    ∃ (V_new : PL.𝔼 n → PL.𝔼 N) (q : PL.𝔼 N) (Λ : PL.𝔼 n → PL.𝔼 N),
      ContDiffOn ℝ 2 V_new Ω ∧
      (∀ x, ‖V_new x - V x‖ < ε_C0) ∧
      (∀ x, a x = 0 → V_new x = V x) ∧
      (∀ x ∈ Ω, ∀ v : PL.𝔼 n,
        ‖fderiv ℝ V_new x v - (fderiv ℝ V x v + (inner ℝ u v) • (Λ x - q))‖ ≤
          ε_deriv * ‖v‖) ∧
      (∀ x : PL.𝔼 n, ∀ v : PL.𝔼 n,
        ‖fderiv ℝ V x₀ v + (inner ℝ u v) • (Λ x - q)‖ ^ 2 =
          ‖fderiv ℝ V x₀ v‖ ^ 2 + (a x) ^ 2 * (inner ℝ u v) ^ 2) := by
  let ψ : PL.𝔼 n →L[ℝ] ℝ := innerSL ℝ u
  let A₀ : PL.𝔼 n →L[ℝ] PL.𝔼 N := fderiv ℝ V x₀
  let S_ker : Submodule ℝ (PL.𝔼 N) := Submodule.map A₀.toLinearMap (LinearMap.ker ψ.toLinearMap)
  let q : PL.𝔼 N := (S_kerᗮ.orthogonalProjectionOnto (A₀ u) : PL.𝔼 N)
  -- Show `c_imm ≤ ‖q‖` (hence `0 < ‖q‖`).
  have hq_decomp : A₀ u = (S_ker.orthogonalProjectionOnto (A₀ u) : PL.𝔼 N) + q := by
    have h1 : A₀ u - (S_ker.orthogonalProjectionOnto (A₀ u) : PL.𝔼 N) ∈ S_kerᗮ := by
      rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff, map_sub,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, sub_self]
    have h2 : S_kerᗮ.orthogonalProjectionOnto (A₀ u) =
        ⟨A₀ u - (S_ker.orthogonalProjectionOnto (A₀ u) : PL.𝔼 N), h1⟩ := by
      have hsum : A₀ u = (S_ker.orthogonalProjectionOnto (A₀ u) : PL.𝔼 N) +
          (A₀ u - (S_ker.orthogonalProjectionOnto (A₀ u) : PL.𝔼 N)) := by abel
      conv_lhs => rw [hsum]
      rw [map_add,
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
          (S_ker.le_orthogonal_orthogonal (S_ker.orthogonalProjectionOnto (A₀ u)).2),
        zero_add]
      exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, h1⟩
    have hq_eq : q = A₀ u - (S_ker.orthogonalProjectionOnto (A₀ u) : PL.𝔼 N) :=
      congrArg Subtype.val h2
    rw [hq_eq]; exact (add_sub_cancel _ _).symm
  have hs_ge : c_imm ≤ ‖q‖ := by
    obtain ⟨w, hw_ker, hw_eq⟩ := (S_ker.orthogonalProjectionOnto (A₀ u)).2
    have hq_val : q = A₀ (u - w) := by
      rw [map_sub]
      change q = A₀ u - A₀.toLinearMap w
      rw [hw_eq]
      exact (eq_sub_of_add_eq' hq_decomp.symm)
    have huw_ge : 1 ≤ ‖u - w‖ := by
      have horth : inner ℝ u w = 0 := hw_ker
      have hsq : ‖u - w‖ ^ 2 = 1 + ‖w‖ ^ 2 := by
        rw [norm_sub_sq_real, hu, horth]; norm_num
      have hge1 : 1 ≤ ‖u - w‖ ^ 2 := by linarith [sq_nonneg ‖w‖]
      nlinarith [norm_nonneg (u - w)]
    calc c_imm = c_imm * 1 := (mul_one _).symm
      _ ≤ c_imm * ‖u - w‖ := mul_le_mul_of_nonneg_left huw_ge hc_imm.le
      _ ≤ ‖A₀ (u - w)‖ := himm_quant (u - w)
      _ = ‖q‖ := by rw [hq_val]
  let s : ℝ := ‖q‖
  have hs_pos : 0 < s := lt_of_lt_of_le hc_imm hs_ge
  -- Unit normal `n₀` orthogonal to `range A₀` (hence orthogonal to `q` and `S_ker`).
  obtain ⟨n₀, hn₀_unit, hn₀_orth⟩ := exists_unit_orthogonal_of_lt hcodim A₀.toLinearMap
  have hq_orth_n₀ : inner ℝ q n₀ = 0 := by
    obtain ⟨w, _, hw⟩ := (S_ker.orthogonalProjectionOnto (A₀ u)).2
    have h1 : inner ℝ (A₀ u) n₀ = 0 := hn₀_orth u
    have h2 : inner ℝ (A₀.toLinearMap w) n₀ = 0 := hn₀_orth w
    rw [hq_decomp, inner_add_left, ← hw, h2, zero_add] at h1
    exact h1
  -- Fetch smooth Bessel potentials `W_cos, W_sin`.
  obtain ⟨α, W_cos, W_sin, W_cos_r, W_sin_r, C, hC_nn, hα_C2, _, _,
    hWc_C2, hWs_C2, hW0, hW_fderiv, hW_bd⟩ := bessel_corrugation_potentials
  -- Ratio `r(x) = a(x) / s ∈ [-1/4, 1/4] ⊂ (-1/3, 1/3)`.
  let r : PL.𝔼 n → ℝ := fun x ↦ a x / s
  have hr_Icc : ∀ x, r x ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) := fun x ↦ by
    rw [mem_Icc, ← abs_le]
    dsimp only [r]
    rw [abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos]
    have h1 := ha_bd x
    nlinarith [hs_ge]
  have hr_Ioo : ∀ x, r x ∈ Ioo (-(1 / 3 : ℝ)) (1 / 3) := fun x ↦
    ⟨by linarith [(hr_Icc x).1], by linarith [(hr_Icc x).2]⟩
  -- Choose frequency `m > 0` large enough for both `C⁰` and derivative bounds.
  let B0 : ℝ := 2 * C * s
  let Bd : ℝ := 2 * C * C_a
  let m : ℝ := max ((B0 + 1) / ε_C0) ((Bd + 1) / ε_deriv)
  have hm_pos : 0 < m := lt_of_lt_of_le (div_pos (by positivity) hε0) (le_max_left _ _)
  let V_new : PL.𝔼 n → PL.𝔼 N := fun x ↦
    V x + m⁻¹ • (W_cos (r x, m * ψ x) • q + W_sin (r x, m * ψ x) • (s • n₀))
  let Λ : PL.𝔼 n → PL.𝔼 N := fun x ↦
    (Real.sqrt (1 + (r x) ^ 2) * Real.cos (α (r x) * Real.sin (2 * Real.pi * (m * ψ x)))) • q +
    (Real.sqrt (1 + (r x) ^ 2) * Real.sin (α (r x) * Real.sin (2 * Real.pi * (m * ψ x)))) • (s • n₀)
  refine ⟨V_new, q, Λ, ?_, ?_, ?_, ?_, ?_⟩
  · -- `ContDiffOn ℝ 2 V_new Ω`
    have hpair_C2 : ContDiff ℝ 2 (fun x : PL.𝔼 n ↦ (r x, m * ψ x)) :=
      (ha_C2.div_const s).prodMk (contDiff_const.mul ψ.contDiff)
    have hpair_maps : MapsTo (fun x : PL.𝔼 n ↦ (r x, m * ψ x)) Ω (Ioo (-(1 / 3 : ℝ)) (1 / 3) ×ˢ univ) :=
      fun x _ ↦ ⟨hr_Ioo x, trivial⟩
    have hWc_comp : ContDiffOn ℝ 2 (fun x ↦ W_cos (r x, m * ψ x)) Ω :=
      hWc_C2.comp hpair_C2.contDiffOn hpair_maps
    have hWs_comp : ContDiffOn ℝ 2 (fun x ↦ W_sin (r x, m * ψ x)) Ω :=
      hWs_C2.comp hpair_C2.contDiffOn hpair_maps
    exact hV.add (((hWc_comp.smul contDiffOn_const).add
      (hWs_comp.smul contDiffOn_const)).const_smul m⁻¹)
  · -- `∀ x, ‖V_new x - V x‖ < ε_C0`
    intro x
    have hsub : V_new x - V x =
        m⁻¹ • (W_cos (r x, m * ψ x) • q + W_sin (r x, m * ψ x) • (s • n₀)) := by
      dsimp only [V_new]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    have hbd := hW_bd (r x) (hr_Icc x) (m * ψ x)
    have h1 : ‖W_cos (r x, m * ψ x) • q + W_sin (r x, m * ψ x) • (s • n₀)‖ ≤ B0 := by
      calc ‖W_cos (r x, m * ψ x) • q + W_sin (r x, m * ψ x) • (s • n₀)‖
          ≤ ‖W_cos (r x, m * ψ x) • q‖ + ‖W_sin (r x, m * ψ x) • (s • n₀)‖ := norm_add_le _ _
        _ = |W_cos (r x, m * ψ x)| * s + |W_sin (r x, m * ψ x)| * s := by
            rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              Real.norm_of_nonneg hs_pos.le, hn₀_unit, mul_one]
        _ ≤ C * s + C * s := add_le_add (mul_le_mul_of_nonneg_right hbd.1 hs_pos.le)
            (mul_le_mul_of_nonneg_right hbd.2.1 hs_pos.le)
        _ = B0 := by dsimp only [B0]; ring
    have hm_ge : (B0 + 1) / ε_C0 ≤ m := le_max_left _ _
    have h2 : m⁻¹ * B0 < ε_C0 := by
      rw [inv_mul_eq_div, div_lt_iff₀ hm_pos]
      have := (div_le_iff₀ hε0).mp hm_ge
      linarith
    exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hm_pos.le)).trans_lt h2
  · -- `∀ x, a x = 0 → V_new x = V x`
    intro x ha0
    have hr0 : r x = 0 := by simp [r, ha0]
    simp only [V_new, hr0, (hW0 (m * ψ x)).1, (hW0 (m * ψ x)).2, zero_smul, add_zero, smul_zero]
  · -- Derivative error bound `≤ ε_deriv * ‖v‖`
    intro x hx v
    have hV_diff : HasFDerivAt V (fderiv ℝ V x) x :=
      ((hV.differentiableOn (by norm_num) x hx).differentiableAt (hΩ.mem_nhds hx)).hasFDerivAt
    have ha_diff : HasFDerivAt a (fderiv ℝ a x) x :=
      (ha_C2.differentiable (by norm_num) x).hasFDerivAt
    have hr_diff : HasFDerivAt r (s⁻¹ • fderiv ℝ a x) x := by
      have := ha_diff.const_mul s⁻¹
      convert this using 1
      ext y; simp [r, div_eq_inv_mul]
    have hψ_diff : HasFDerivAt (fun y ↦ m * ψ y) (m • ψ) x := by
      simpa using ψ.hasFDerivAt.const_mul m
    have hpair_diff : HasFDerivAt (fun y ↦ (r y, m * ψ y))
        ((s⁻¹ • fderiv ℝ a x).prod (m • ψ)) x := hr_diff.prodMk hψ_diff
    have hWc_diff := (hW_fderiv (r x) (hr_Ioo x) (m * ψ x)).1.comp x hpair_diff
    have hWs_diff := (hW_fderiv (r x) (hr_Ioo x) (m * ψ x)).2.comp x hpair_diff
    have hpert_diff := ((hWc_diff.smul_const q).add (hWs_diff.smul_const (s • n₀))).const_smul m⁻¹
    have hVnew_diff : HasFDerivAt V_new _ x := hV_diff.add hpert_diff
    rw [hVnew_diff.fderiv]
    -- Compute the difference between `fderiv ℝ V_new x v` and `fderiv ℝ V x v + ⟨u, v⟩ • (Λ x - q)`.
    have hsub : (fderiv ℝ V x +
        m⁻¹ • (((W_cos_r (r x, m * ψ x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (Real.sqrt (1 + (r x) ^ 2) * Real.cos (α (r x) * Real.sin (2 * Real.pi * (m * ψ x))) - 1) •
              ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((s⁻¹ • fderiv ℝ a x).prod (m • ψ))).smulRight q +
          ((W_sin_r (r x, m * ψ x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (Real.sqrt (1 + (r x) ^ 2) * Real.sin (α (r x) * Real.sin (2 * Real.pi * (m * ψ x)))) •
              ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((s⁻¹ • fderiv ℝ a x).prod (m • ψ))).smulRight (s • n₀))) v -
        (fderiv ℝ V x v + (inner ℝ u v) • (Λ x - q)) =
        m⁻¹ • ((W_cos_r (r x, m * ψ x) * (s⁻¹ * fderiv ℝ a x v)) • q +
          (W_sin_r (r x, m * ψ x) * (s⁻¹ * fderiv ℝ a x v)) • (s • n₀)) := by
      simp only [Λ, ψ]
      change (fderiv ℝ V x v +
        m⁻¹ • ((W_cos_r (r x, m * inner ℝ u x) * (s⁻¹ * fderiv ℝ a x v) +
            (Real.sqrt (1 + (r x) ^ 2) * Real.cos (α (r x) * Real.sin (2 * Real.pi * (m * inner ℝ u x))) - 1) *
              (m * inner ℝ u v)) • q +
          (W_sin_r (r x, m * inner ℝ u x) * (s⁻¹ * fderiv ℝ a x v) +
            (Real.sqrt (1 + (r x) ^ 2) * Real.sin (α (r x) * Real.sin (2 * Real.pi * (m * inner ℝ u x)))) *
              (m * inner ℝ u v)) • (s • n₀))) -
        (fderiv ℝ V x v + (inner ℝ u v) •
          ((Real.sqrt (1 + (r x) ^ 2) * Real.cos (α (r x) * Real.sin (2 * Real.pi * (m * inner ℝ u x)))) • q +
           (Real.sqrt (1 + (r x) ^ 2) * Real.sin (α (r x) * Real.sin (2 * Real.pi * (m * inner ℝ u x)))) • (s • n₀) - q)) =
        m⁻¹ • ((W_cos_r (r x, m * inner ℝ u x) * (s⁻¹ * fderiv ℝ a x v)) • q +
          (W_sin_r (r x, m * inner ℝ u x) * (s⁻¹ * fderiv ℝ a x v)) • (s • n₀))
      have hm_cancel : m⁻¹ * m = 1 := inv_mul_cancel₀ hm_pos.ne'
      generalize s • n₀ = n1
      simp only [add_smul, smul_add, smul_sub, smul_smul]
      have h1 : ∀ c : ℝ, m⁻¹ * (c * (m * inner ℝ u v)) = inner ℝ u v * c := fun c ↦ by
        calc m⁻¹ * (c * (m * inner ℝ u v)) = (m⁻¹ * m) * (inner ℝ u v * c) := by ring
          _ = inner ℝ u v * c := by rw [hm_cancel, one_mul]
      simp only [h1]
      module
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    have hbd := hW_bd (r x) (hr_Icc x) (m * ψ x)
    have hda_v : |fderiv ℝ a x v| ≤ C_a * ‖v‖ := by
      simpa [Real.norm_eq_abs] using
        ((fderiv ℝ a x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (ha_deriv x) (norm_nonneg v))
    have h1 : ‖(W_cos_r (r x, m * ψ x) * (s⁻¹ * fderiv ℝ a x v)) • q +
        (W_sin_r (r x, m * ψ x) * (s⁻¹ * fderiv ℝ a x v)) • (s • n₀)‖ ≤ Bd * ‖v‖ := by
      calc ‖(W_cos_r (r x, m * ψ x) * (s⁻¹ * fderiv ℝ a x v)) • q +
              (W_sin_r (r x, m * ψ x) * (s⁻¹ * fderiv ℝ a x v)) • (s • n₀)‖
          ≤ ‖(W_cos_r (r x, m * ψ x) * (s⁻¹ * fderiv ℝ a x v)) • q‖ +
            ‖(W_sin_r (r x, m * ψ x) * (s⁻¹ * fderiv ℝ a x v)) • (s • n₀)‖ := norm_add_le _ _
        _ = |W_cos_r (r x, m * ψ x)| * |fderiv ℝ a x v| +
            |W_sin_r (r x, m * ψ x)| * |fderiv ℝ a x v| := by
            rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              Real.norm_of_nonneg hs_pos.le, hn₀_unit, mul_one, abs_mul, abs_mul,
              abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
            have hsc : s⁻¹ * s = 1 := inv_mul_cancel₀ hs_pos.ne'
            have h1' : |W_cos_r (r x, m * ψ x)| * (s⁻¹ * |fderiv ℝ a x v|) * s =
                |W_cos_r (r x, m * ψ x)| * |fderiv ℝ a x v| := by
              calc _ = |W_cos_r (r x, m * ψ x)| * |fderiv ℝ a x v| * (s⁻¹ * s) := by ring
                _ = _ := by rw [hsc, mul_one]
            have h2' : |W_sin_r (r x, m * ψ x)| * (s⁻¹ * |fderiv ℝ a x v|) * s =
                |W_sin_r (r x, m * ψ x)| * |fderiv ℝ a x v| := by
              calc _ = |W_sin_r (r x, m * ψ x)| * |fderiv ℝ a x v| * (s⁻¹ * s) := by ring
                _ = _ := by rw [hsc, mul_one]
            linarith
        _ ≤ C * (C_a * ‖v‖) + C * (C_a * ‖v‖) :=
            add_le_add (mul_le_mul hbd.2.2.1 hda_v (abs_nonneg _) hC_nn)
              (mul_le_mul hbd.2.2.2 hda_v (abs_nonneg _) hC_nn)
        _ = Bd * ‖v‖ := by dsimp only [Bd]; ring
    have hm_ge : (Bd + 1) / ε_deriv ≤ m := le_max_right _ _
    have h2 : m⁻¹ * Bd ≤ ε_deriv := by
      rw [inv_mul_eq_div, div_le_iff₀ hm_pos]
      have := (div_le_iff₀ hεd).mp hm_ge
      linarith
    calc m⁻¹ * ‖(W_cos_r (r x, m * ψ x) * (s⁻¹ * fderiv ℝ a x v)) • q +
            (W_sin_r (r x, m * ψ x) * (s⁻¹ * fderiv ℝ a x v)) • (s • n₀)‖
        ≤ m⁻¹ * (Bd * ‖v‖) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hm_pos.le)
      _ = (m⁻¹ * Bd) * ‖v‖ := by ring
      _ ≤ ε_deriv * ‖v‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg v)
  · -- Exact metric increase `‖A₀ v + ⟨u, v⟩ (Λ x - q)‖² = ‖A₀ v‖² + a(x)² ⟨u, v⟩²`.
    intro x v
    have hΛ_norm : ‖Λ x‖ ^ 2 = ‖q‖ ^ 2 + (a x) ^ 2 := by
      dsimp only [Λ]
      have horth : inner ℝ
          ((Real.sqrt (1 + (r x) ^ 2) * Real.cos (α (r x) * Real.sin (2 * Real.pi * (m * ψ x)))) • q)
          ((Real.sqrt (1 + (r x) ^ 2) * Real.sin (α (r x) * Real.sin (2 * Real.pi * (m * ψ x)))) • (s • n₀)) = 0 := by
        rw [inner_smul_left, inner_smul_right, inner_smul_right, hq_orth_n₀]; simp
      rw [norm_add_sq_real, horth, norm_smul, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg hs_pos.le,
        hn₀_unit, mul_one, mul_pow, mul_pow, sq_abs, sq_abs]
      have hsc : Real.cos (α (r x) * Real.sin (2 * Real.pi * (m * ψ x))) ^ 2 +
          Real.sin (α (r x) * Real.sin (2 * Real.pi * (m * ψ x))) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq _
      have hsq : Real.sqrt (1 + (r x) ^ 2) ^ 2 = 1 + (r x) ^ 2 := Real.sq_sqrt (by positivity)
      have hmul : (Real.sqrt (1 + (r x) ^ 2) * Real.cos (α (r x) * Real.sin (2 * Real.pi * (m * ψ x)))) ^ 2 * s ^ 2 +
          (Real.sqrt (1 + (r x) ^ 2) * Real.sin (α (r x) * Real.sin (2 * Real.pi * (m * ψ x)))) ^ 2 * s ^ 2 =
          (1 + (r x) ^ 2) * s ^ 2 := by
        calc _ = Real.sqrt (1 + (r x) ^ 2) ^ 2 *
              (Real.cos (α (r x) * Real.sin (2 * Real.pi * (m * ψ x))) ^ 2 +
                Real.sin (α (r x) * Real.sin (2 * Real.pi * (m * ψ x))) ^ 2) * s ^ 2 := by ring
          _ = (1 + (r x) ^ 2) * s ^ 2 := by rw [hsq, hsc, mul_one]
      have hrs : (1 + (r x) ^ 2) * s ^ 2 = s ^ 2 + (a x) ^ 2 := by
        dsimp only [r]; field_simp [hs_pos.ne']
      linarith
    -- Decompose `v = v_ker + ⟨u, v⟩ u` with `v_ker ∈ ker ψ`.
    let v_ker : PL.𝔼 n := v - (inner ℝ u v) • u
    have hv_ker : ψ v_ker = 0 := by
      simp [v_ker, ψ, innerSL_apply_apply, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hu]
    have hA₀_v : A₀ v = (A₀ v_ker + (inner ℝ u v) • (S_ker.orthogonalProjectionOnto (A₀ u) : PL.𝔼 N)) +
        (inner ℝ u v) • q := by
      have hv_eq : v = v_ker + (inner ℝ u v) • u := by dsimp only [v_ker]; abel
      conv_lhs => rw [hv_eq, map_add, map_smul, hq_decomp]
      rw [smul_add]; abel
    let w_ker : PL.𝔼 N := A₀ v_ker + (inner ℝ u v) • (S_ker.orthogonalProjectionOnto (A₀ u) : PL.𝔼 N)
    have hw_in_Sker : w_ker ∈ S_ker :=
      S_ker.add_mem ⟨v_ker, hv_ker, rfl⟩ (S_ker.smul_mem _ (S_ker.orthogonalProjectionOnto (A₀ u)).2)
    have h_orth_q : inner ℝ w_ker q = 0 :=
      Submodule.inner_right_of_mem_orthogonal hw_in_Sker (S_kerᗮ.orthogonalProjectionOnto (A₀ u)).2
    have h_orth_n₀ : inner ℝ w_ker n₀ = 0 := by
      obtain ⟨z, _, hz⟩ := hw_in_Sker
      rw [← hz]; exact hn₀_orth z
    have h_orth_Λ : inner ℝ w_ker (Λ x) = 0 := by
      dsimp only [Λ]
      rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, h_orth_q, h_orth_n₀]
      simp
    have h1 := (localized_wave_leading_metric_bound w_ker q (Λ x) (inner ℝ u v) (a x) 1
      zero_le_one le_rfl h_orth_q h_orth_Λ hΛ_norm).2 rfl
    rw [one_mul] at h1
    change ‖A₀ v + (inner ℝ u v) • (Λ x - q)‖ ^ 2 = ‖A₀ v‖ ^ 2 + (a x) ^ 2 * (inner ℝ u v) ^ 2
    rw [hA₀_v]
    exact h1

/-- Variable-frame `C²` Nash–Kuiper corrugation step (Eq. (36) with `x`-dependent `C²`
frame `(q̃ x, ñ₀ x)` and `C²` amplitude `a x`):
Given `V` (`ContDiffOn ℝ 2 V Ω`), unit `u`, `C²` amplitude `a` (`|a x| ≤ c_q / 4`, `‖da x‖ ≤ C_a`),
and `C²` vector fields `q̃, ñ₀ : PL.𝔼 n → PL.𝔼 N` with `c_q ≤ ‖q̃ x‖ ≤ M_q`, `‖ñ₀ x‖ ≤ M_n`,
`‖dq̃ x‖ ≤ C_q`, `‖dñ₀ x‖ ≤ C_n`, produces `V_new` (`ContDiffOn ℝ 2 V_new Ω`), `C⁰`-close to `V`,
equal to `V` wherever `a x = 0`, with derivative within `ε_deriv * ‖v‖` of
`fderiv ℝ V x v + ⟨u, v⟩ • (Λ x - q̃ x)` at every `x ∈ Ω`, where
`Λ x = √(1 + (a x / ‖q̃ x‖)²) * (cos θ(x) • q̃ x + sin θ(x) • (‖q̃ x‖ • ñ₀ x))`. -/
theorem variable_frame_corrugation_step {n N : ℕ}
    (Ω : Set (PL.𝔼 n)) (hΩ : IsOpen Ω)
    (V : PL.𝔼 n → PL.𝔼 N) (hV : ContDiffOn ℝ 2 V Ω)
    (u : PL.𝔼 n)
    (a : PL.𝔼 n → ℝ) (ha_C2 : ContDiff ℝ 2 a)
    (qf nf : PL.𝔼 n → PL.𝔼 N) (hq_C2 : ContDiff ℝ 2 qf) (hn_C2 : ContDiff ℝ 2 nf)
    (c_q M_q M_n C_a C_q C_n : ℝ)
    (hcq : 0 < c_q) (hMq_nn : 0 ≤ M_q) (hMn_nn : 0 ≤ M_n)
    (hCa : 0 ≤ C_a) (hCq : 0 ≤ C_q) (hCn : 0 ≤ C_n)
    (hq_lb : ∀ x ∈ Ω, c_q ≤ ‖qf x‖) (hq_ub : ∀ x ∈ Ω, ‖qf x‖ ≤ M_q)
    (hn_ub : ∀ x ∈ Ω, ‖nf x‖ ≤ M_n)
    (ha_bd : ∀ x ∈ Ω, |a x| ≤ c_q / 4)
    (ha_deriv : ∀ x, ‖fderiv ℝ a x‖ ≤ C_a)
    (hq_deriv : ∀ x, ‖fderiv ℝ qf x‖ ≤ C_q)
    (hn_deriv : ∀ x, ‖fderiv ℝ nf x‖ ≤ C_n)
    (ε_C0 ε_deriv : ℝ) (hε0 : 0 < ε_C0) (hεd : 0 < ε_deriv) :
    ∃ (V_new : PL.𝔼 n → PL.𝔼 N) (θ : PL.𝔼 n → ℝ) (Λ : PL.𝔼 n → PL.𝔼 N),
      ContDiffOn ℝ 2 V_new Ω ∧
      ContinuousOn θ Ω ∧
      (∀ x ∈ Ω, ‖V_new x - V x‖ < ε_C0) ∧
      (∀ x ∈ Ω, a x = 0 → V_new x = V x) ∧
      (∀ x, Λ x =
        (Real.sqrt (1 + (a x / ‖qf x‖) ^ 2) * Real.cos (θ x)) • qf x +
        (Real.sqrt (1 + (a x / ‖qf x‖) ^ 2) * Real.sin (θ x)) • (‖qf x‖ • nf x)) ∧
      (∀ x ∈ Ω, ∀ v : PL.𝔼 n,
        ‖fderiv ℝ V_new x v - (fderiv ℝ V x v + (inner ℝ u v) • (Λ x - qf x))‖ ≤
          ε_deriv * ‖v‖) := by
  let ψ : PL.𝔼 n →L[ℝ] ℝ := innerSL ℝ u
  let s : PL.𝔼 n → ℝ := fun x ↦ ‖qf x‖
  have hs_pos : ∀ x ∈ Ω, 0 < s x := fun x hx ↦ lt_of_lt_of_le hcq (hq_lb x hx)
  have hs_C2 : ContDiffOn ℝ 2 s Ω := by
    have hsq : ContDiffOn ℝ 2 (fun x ↦ inner ℝ (qf x) (qf x)) Ω :=
      (hq_C2.inner ℝ hq_C2).contDiffOn
    have hpos : ∀ x ∈ Ω, inner ℝ (qf x) (qf x) ≠ 0 := fun x hx ↦ by
      rw [real_inner_self_eq_norm_sq]; exact (sq_pos_of_pos (hs_pos x hx)).ne'
    have h := hsq.sqrt hpos
    refine h.congr fun x _ ↦ ?_
    dsimp only [s]; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hs_deriv : ∀ x ∈ Ω, ‖fderiv ℝ s x‖ ≤ C_q := by
    intro x hx
    have hq_diff : HasFDerivAt qf (fderiv ℝ qf x) x :=
      (hq_C2.differentiable (by norm_num) x).hasFDerivAt
    have h1 : HasFDerivAt (fun y : PL.𝔼 n ↦ inner ℝ (qf y) (qf y))
        ((2 : ℝ) • ((innerSL ℝ (qf x)).comp (fderiv ℝ qf x))) x := by
      have h := hq_diff.inner ℝ hq_diff
      convert h using 1
      ext v
      change (2 : ℝ) * inner ℝ (qf x) (fderiv ℝ qf x v) =
        inner ℝ (qf x) (fderiv ℝ qf x v) + inner ℝ (fderiv ℝ qf x v) (qf x)
      rw [real_inner_comm (fderiv ℝ qf x v) (qf x)]; ring
    have h2 := h1.sqrt (by rw [real_inner_self_eq_norm_sq]; exact (sq_pos_of_pos (hs_pos x hx)).ne')
    have hs_fderiv : HasFDerivAt s ((‖qf x‖⁻¹ • ((innerSL ℝ (qf x)).comp (fderiv ℝ qf x)))) x := by
      convert h2 using 1
      · ext y; dsimp only [s]; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      · ext v
        change (‖qf x‖)⁻¹ * inner ℝ (qf x) (fderiv ℝ qf x v) =
          (1 / (2 * Real.sqrt (inner ℝ (qf x) (qf x)))) * (2 * inner ℝ (qf x) (fderiv ℝ qf x v))
        rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
        field_simp [(hs_pos x hx).ne']
    rw [hs_fderiv.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hCq fun v ↦ ?_
    change |(‖qf x‖)⁻¹ * inner ℝ (qf x) (fderiv ℝ qf x v)| ≤ C_q * ‖v‖
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hs_pos x hx))]
    have hcs := abs_real_inner_le_norm (qf x) (fderiv ℝ qf x v)
    have h1' : (‖qf x‖)⁻¹ * |inner ℝ (qf x) (fderiv ℝ qf x v)| ≤ ‖fderiv ℝ qf x v‖ := by
      calc (‖qf x‖)⁻¹ * |inner ℝ (qf x) (fderiv ℝ qf x v)|
          ≤ (‖qf x‖)⁻¹ * (‖qf x‖ * ‖fderiv ℝ qf x v‖) :=
            mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (norm_nonneg _))
        _ = ‖fderiv ℝ qf x v‖ := by rw [← mul_assoc, inv_mul_cancel₀ (hs_pos x hx).ne', one_mul]
    exact h1'.trans (((fderiv ℝ qf x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hq_deriv x) (norm_nonneg v)))
  -- Fetch smooth Bessel potentials `W_cos, W_sin`.
  obtain ⟨α, W_cos, W_sin, W_cos_r, W_sin_r, C, hC_nn, hα_C2, _, _,
    hWc_C2, hWs_C2, hW0, hW_fderiv, hW_bd⟩ := bessel_corrugation_potentials
  let r : PL.𝔼 n → ℝ := fun x ↦ a x / s x
  have hr_Icc : ∀ x ∈ Ω, r x ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) := fun x hx ↦ by
    rw [mem_Icc, ← abs_le]
    dsimp only [r]
    rw [abs_div, abs_of_pos (hs_pos x hx), div_le_iff₀ (hs_pos x hx)]
    nlinarith [ha_bd x hx, hq_lb x hx]
  have hr_Ioo : ∀ x ∈ Ω, r x ∈ Ioo (-(1 / 3 : ℝ)) (1 / 3) := fun x hx ↦
    ⟨by linarith [(hr_Icc x hx).1], by linarith [(hr_Icc x hx).2]⟩
  have hr_C2 : ContDiffOn ℝ 2 r Ω := ha_C2.contDiffOn.div hs_C2 (fun x hx ↦ (hs_pos x hx).ne')
  -- Bound on `‖fderiv ℝ r x‖` and `‖fderiv ℝ (fun y ↦ s y • nf y) x‖`.
  let C_r : ℝ := (C_a + C_q) / c_q
  have hCr_nn : 0 ≤ C_r := div_nonneg (add_nonneg hCa hCq) hcq.le
  have hr_deriv : ∀ x ∈ Ω, ‖fderiv ℝ r x‖ ≤ C_r := by
    intro x hx
    have ha_diff : HasFDerivAt a (fderiv ℝ a x) x := (ha_C2.differentiable (by norm_num) x).hasFDerivAt
    have hs_diff : HasFDerivAt s (fderiv ℝ s x) x :=
      ((hs_C2.differentiableOn (by norm_num) x hx).differentiableAt (hΩ.mem_nhds hx)).hasFDerivAt
    have hdiv : HasFDerivAt r ((s x)⁻¹ • fderiv ℝ a x - (a x / (s x) ^ 2) • fderiv ℝ s x) x := by
      have hinv := (hasDerivAt_inv (hs_pos x hx).ne').comp_hasFDerivAt x hs_diff
      have h := ha_diff.mul hinv
      convert h using 1
      · ext y; simp [r, div_eq_mul_inv]
      · ext v
        change (s x)⁻¹ * fderiv ℝ a x v - a x / (s x) ^ 2 * fderiv ℝ s x v =
          a x * (-((s x) ^ 2)⁻¹ * fderiv ℝ s x v) + (s x)⁻¹ * fderiv ℝ a x v
        ring
    rw [hdiv.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hCr_nn fun v ↦ ?_
    change |(s x)⁻¹ * fderiv ℝ a x v - a x / (s x) ^ 2 * fderiv ℝ s x v| ≤ C_r * ‖v‖
    have hrewrite : (s x)⁻¹ * fderiv ℝ a x v - a x / (s x) ^ 2 * fderiv ℝ s x v =
        (s x * fderiv ℝ a x v - a x * fderiv ℝ s x v) / (s x) ^ 2 := by
      field_simp [(hs_pos x hx).ne']
    rw [hrewrite, abs_div, abs_of_pos (sq_pos_of_pos (hs_pos x hx))]
    have hnum : |s x * fderiv ℝ a x v - a x * fderiv ℝ s x v| ≤ s x * (C_a + C_q) * ‖v‖ := by
      have h1 : |fderiv ℝ a x v| ≤ C_a * ‖v‖ := by
        simpa [Real.norm_eq_abs] using
          ((fderiv ℝ a x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (ha_deriv x) (norm_nonneg v))
      have h2 : |fderiv ℝ s x v| ≤ C_q * ‖v‖ := by
        simpa [Real.norm_eq_abs] using
          ((fderiv ℝ s x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hs_deriv x hx) (norm_nonneg v))
      have ha_le : |a x| ≤ s x := by nlinarith [ha_bd x hx, hq_lb x hx]
      calc |s x * fderiv ℝ a x v - a x * fderiv ℝ s x v|
          ≤ |s x * fderiv ℝ a x v| + |a x * fderiv ℝ s x v| := abs_sub _ _
        _ = s x * |fderiv ℝ a x v| + |a x| * |fderiv ℝ s x v| := by
            rw [abs_mul, abs_mul, abs_of_pos (hs_pos x hx)]
        _ ≤ s x * (C_a * ‖v‖) + s x * (C_q * ‖v‖) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (hs_pos x hx).le)
              (mul_le_mul ha_le h2 (abs_nonneg _) (hs_pos x hx).le)
        _ = s x * (C_a + C_q) * ‖v‖ := by ring
    have hle : (s x * (C_a + C_q) * ‖v‖) / (s x) ^ 2 ≤ C_r * ‖v‖ := by
      dsimp only [C_r]
      have h1 : (s x * (C_a + C_q) * ‖v‖) / (s x) ^ 2 = ((C_a + C_q) / s x) * ‖v‖ := by
        field_simp [(hs_pos x hx).ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (add_nonneg hCa hCq) hcq (hq_lb x hx)) (norm_nonneg v)
    exact (div_le_div_of_nonneg_right hnum (sq_nonneg (s x))).trans hle
  let sn : PL.𝔼 n → PL.𝔼 N := fun x ↦ s x • nf x
  let C_sn : ℝ := C_q * M_n + M_q * C_n
  have hCsn_nn : 0 ≤ C_sn := by positivity
  have hsn_C2 : ContDiffOn ℝ 2 sn Ω := hs_C2.smul hn_C2.contDiffOn
  have hsn_deriv : ∀ x ∈ Ω, ‖fderiv ℝ sn x‖ ≤ C_sn := by
    intro x hx
    have hs_diff : HasFDerivAt s (fderiv ℝ s x) x :=
      ((hs_C2.differentiableOn (by norm_num) x hx).differentiableAt (hΩ.mem_nhds hx)).hasFDerivAt
    have hn_diff : HasFDerivAt nf (fderiv ℝ nf x) x := (hn_C2.differentiable (by norm_num) x).hasFDerivAt
    have hsm : HasFDerivAt sn (s x • fderiv ℝ nf x + (fderiv ℝ s x).smulRight (nf x)) x :=
      hs_diff.smul hn_diff
    rw [hsm.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hCsn_nn fun v ↦ ?_
    change ‖s x • fderiv ℝ nf x v + (fderiv ℝ s x v) • nf x‖ ≤ C_sn * ‖v‖
    calc ‖s x • fderiv ℝ nf x v + (fderiv ℝ s x v) • nf x‖
        ≤ ‖s x • fderiv ℝ nf x v‖ + ‖(fderiv ℝ s x v) • nf x‖ := norm_add_le _ _
      _ = s x * ‖fderiv ℝ nf x v‖ + |fderiv ℝ s x v| * ‖nf x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (hs_pos x hx).le, Real.norm_eq_abs]
      _ ≤ M_q * (C_n * ‖v‖) + (C_q * ‖v‖) * M_n := by
          have h1 : ‖fderiv ℝ nf x v‖ ≤ C_n * ‖v‖ :=
            ((fderiv ℝ nf x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hn_deriv x) (norm_nonneg v))
          have h2 : |fderiv ℝ s x v| ≤ C_q * ‖v‖ := by
            simpa [Real.norm_eq_abs] using
              ((fderiv ℝ s x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hs_deriv x hx) (norm_nonneg v))
          exact add_le_add (mul_le_mul (hq_ub x hx) h1 (norm_nonneg _) hMq_nn)
            (mul_le_mul h2 (hn_ub x hx) (norm_nonneg _) (mul_nonneg hCq (norm_nonneg v)))
      _ = C_sn * ‖v‖ := by dsimp only [C_sn]; ring
  -- Choose frequency `m > 0`.
  let B0 : ℝ := C * M_q + C * (M_q * M_n)
  let Bd : ℝ := C * C_r * M_q + C * C_q + C * C_r * (M_q * M_n) + C * C_sn
  have hB0_nn : 0 ≤ B0 := by positivity
  have hBd_nn : 0 ≤ Bd := by positivity
  let m : ℝ := max ((B0 + 1) / ε_C0) ((Bd + 1) / ε_deriv)
  have hm_pos : 0 < m := lt_of_lt_of_le (div_pos (by linarith) hε0) (le_max_left _ _)
  let V_new : PL.𝔼 n → PL.𝔼 N := fun x ↦
    V x + m⁻¹ • (W_cos (r x, m * ψ x) • qf x + W_sin (r x, m * ψ x) • sn x)
  let θ : PL.𝔼 n → ℝ := fun x ↦ α (r x) * Real.sin (2 * Real.pi * (m * ψ x))
  let Λ : PL.𝔼 n → PL.𝔼 N := fun x ↦
    (Real.sqrt (1 + (r x) ^ 2) * Real.cos (θ x)) • qf x +
    (Real.sqrt (1 + (r x) ^ 2) * Real.sin (θ x)) • sn x
  refine ⟨V_new, θ, Λ, ?_, ?_, ?_, ?_, fun x ↦ rfl, ?_⟩
  · -- `ContDiffOn ℝ 2 V_new Ω`
    have hpair_C2 : ContDiffOn ℝ 2 (fun x : PL.𝔼 n ↦ (r x, m * ψ x)) Ω :=
      hr_C2.prodMk (contDiff_const.mul ψ.contDiff).contDiffOn
    have hpair_maps : MapsTo (fun x : PL.𝔼 n ↦ (r x, m * ψ x)) Ω (Ioo (-(1 / 3 : ℝ)) (1 / 3) ×ˢ univ) :=
      fun x hx ↦ ⟨hr_Ioo x hx, trivial⟩
    have hWc_comp : ContDiffOn ℝ 2 (fun x ↦ W_cos (r x, m * ψ x)) Ω :=
      hWc_C2.comp hpair_C2 hpair_maps
    have hWs_comp : ContDiffOn ℝ 2 (fun x ↦ W_sin (r x, m * ψ x)) Ω :=
      hWs_C2.comp hpair_C2 hpair_maps
    exact hV.add (((hWc_comp.smul hq_C2.contDiffOn).add
      (hWs_comp.smul hsn_C2)).const_smul m⁻¹)
  · -- `ContinuousOn θ Ω`
    exact (hα_C2.continuousOn.comp hr_C2.continuousOn hr_Ioo).mul
      (Real.continuous_sin.comp (continuous_const.mul (continuous_const.mul ψ.continuous))).continuousOn
  · -- `∀ x ∈ Ω, ‖V_new x - V x‖ < ε_C0`
    intro x hx
    have hsub : V_new x - V x =
        m⁻¹ • (W_cos (r x, m * ψ x) • qf x + W_sin (r x, m * ψ x) • sn x) := by
      dsimp only [V_new]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    have hbd := hW_bd (r x) (hr_Icc x hx) (m * ψ x)
    have hsn_ub : ‖sn x‖ ≤ M_q * M_n := by
      dsimp only [sn]
      rw [norm_smul, Real.norm_of_nonneg (hs_pos x hx).le]
      exact mul_le_mul (hq_ub x hx) (hn_ub x hx) (norm_nonneg _) hMq_nn
    have h1 : ‖W_cos (r x, m * ψ x) • qf x + W_sin (r x, m * ψ x) • sn x‖ ≤ B0 := by
      calc ‖W_cos (r x, m * ψ x) • qf x + W_sin (r x, m * ψ x) • sn x‖
          ≤ ‖W_cos (r x, m * ψ x) • qf x‖ + ‖W_sin (r x, m * ψ x) • sn x‖ := norm_add_le _ _
        _ = |W_cos (r x, m * ψ x)| * ‖qf x‖ + |W_sin (r x, m * ψ x)| * ‖sn x‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ C * M_q + C * (M_q * M_n) :=
            add_le_add (mul_le_mul hbd.1 (hq_ub x hx) (norm_nonneg _) hC_nn)
              (mul_le_mul hbd.2.1 hsn_ub (norm_nonneg _) hC_nn)
        _ = B0 := rfl
    have hm_ge : (B0 + 1) / ε_C0 ≤ m := le_max_left _ _
    have h2 : m⁻¹ * B0 < ε_C0 := by
      rw [inv_mul_eq_div, div_lt_iff₀ hm_pos]
      have := (div_le_iff₀ hε0).mp hm_ge
      linarith
    exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hm_pos.le)).trans_lt h2
  · -- `∀ x ∈ Ω, a x = 0 → V_new x = V x`
    intro x _ ha0
    have hr0 : r x = 0 := by simp [r, ha0]
    simp only [V_new, hr0, (hW0 (m * ψ x)).1, (hW0 (m * ψ x)).2, zero_smul, add_zero, smul_zero]
  · -- Derivative error bound `≤ ε_deriv * ‖v‖`
    intro x hx v
    have hV_diff : HasFDerivAt V (fderiv ℝ V x) x :=
      ((hV.differentiableOn (by norm_num) x hx).differentiableAt (hΩ.mem_nhds hx)).hasFDerivAt
    have hr_diff : HasFDerivAt r (fderiv ℝ r x) x :=
      ((hr_C2.differentiableOn (by norm_num) x hx).differentiableAt (hΩ.mem_nhds hx)).hasFDerivAt
    have hq_diff : HasFDerivAt qf (fderiv ℝ qf x) x := (hq_C2.differentiable (by norm_num) x).hasFDerivAt
    have hsn_diff : HasFDerivAt sn (fderiv ℝ sn x) x :=
      ((hsn_C2.differentiableOn (by norm_num) x hx).differentiableAt (hΩ.mem_nhds hx)).hasFDerivAt
    have hψ_diff : HasFDerivAt (fun y ↦ m * ψ y) (m • ψ) x := by
      simpa using ψ.hasFDerivAt.const_mul m
    have hpair_diff : HasFDerivAt (fun y ↦ (r y, m * ψ y))
        ((fderiv ℝ r x).prod (m • ψ)) x := hr_diff.prodMk hψ_diff
    have hWc_diff : HasFDerivAt (fun y ↦ W_cos (r y, m * ψ y)) _ x :=
      (hW_fderiv (r x) (hr_Ioo x hx) (m * ψ x)).1.comp x hpair_diff
    have hWs_diff : HasFDerivAt (fun y ↦ W_sin (r y, m * ψ y)) _ x :=
      (hW_fderiv (r x) (hr_Ioo x hx) (m * ψ x)).2.comp x hpair_diff
    have hterm1 := hWc_diff.smul hq_diff
    have hterm2 := hWs_diff.smul hsn_diff
    have hVnew_diff : HasFDerivAt V_new _ x := hV_diff.add ((hterm1.add hterm2).const_smul m⁻¹)
    rw [hVnew_diff.fderiv]
    have hsub : (fderiv ℝ V x +
        m⁻¹ • ((W_cos (r x, m * ψ x) • fderiv ℝ qf x +
            ((W_cos_r (r x, m * ψ x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
              (Real.sqrt (1 + (r x) ^ 2) * Real.cos (θ x) - 1) •
                ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((fderiv ℝ r x).prod (m • ψ))).smulRight (qf x)) +
          (W_sin (r x, m * ψ x) • fderiv ℝ sn x +
            ((W_sin_r (r x, m * ψ x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
              (Real.sqrt (1 + (r x) ^ 2) * Real.sin (θ x)) •
                ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((fderiv ℝ r x).prod (m • ψ))).smulRight (sn x)))) v -
        (fderiv ℝ V x v + (inner ℝ u v) • (Λ x - qf x)) =
        m⁻¹ • (W_cos (r x, m * ψ x) • fderiv ℝ qf x v +
          (W_cos_r (r x, m * ψ x) * fderiv ℝ r x v) • qf x +
          W_sin (r x, m * ψ x) • fderiv ℝ sn x v +
          (W_sin_r (r x, m * ψ x) * fderiv ℝ r x v) • sn x) := by
      simp only [Λ, ψ]
      change (fderiv ℝ V x v +
        m⁻¹ • ((W_cos (r x, m * inner ℝ u x) • fderiv ℝ qf x v +
            (W_cos_r (r x, m * inner ℝ u x) * fderiv ℝ r x v +
              (Real.sqrt (1 + (r x) ^ 2) * Real.cos (θ x) - 1) * (m * inner ℝ u v)) • qf x) +
          (W_sin (r x, m * inner ℝ u x) • fderiv ℝ sn x v +
            (W_sin_r (r x, m * inner ℝ u x) * fderiv ℝ r x v +
              (Real.sqrt (1 + (r x) ^ 2) * Real.sin (θ x)) * (m * inner ℝ u v)) • sn x))) -
        (fderiv ℝ V x v + (inner ℝ u v) •
          ((Real.sqrt (1 + (r x) ^ 2) * Real.cos (θ x)) • qf x +
           (Real.sqrt (1 + (r x) ^ 2) * Real.sin (θ x)) • sn x - qf x)) =
        m⁻¹ • (W_cos (r x, m * inner ℝ u x) • fderiv ℝ qf x v +
          (W_cos_r (r x, m * inner ℝ u x) * fderiv ℝ r x v) • qf x +
          W_sin (r x, m * inner ℝ u x) • fderiv ℝ sn x v +
          (W_sin_r (r x, m * inner ℝ u x) * fderiv ℝ r x v) • sn x)
      have hm_cancel : m⁻¹ * m = 1 := inv_mul_cancel₀ hm_pos.ne'
      simp only [add_smul, smul_add, smul_sub, smul_smul]
      have h1 : ∀ c : ℝ, m⁻¹ * (c * (m * inner ℝ u v)) = inner ℝ u v * c := fun c ↦ by
        calc m⁻¹ * (c * (m * inner ℝ u v)) = (m⁻¹ * m) * (inner ℝ u v * c) := by ring
          _ = inner ℝ u v * c := by rw [hm_cancel, one_mul]
      simp only [h1]
      module
    dsimp only [θ] at hsub
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    have hbd := hW_bd (r x) (hr_Icc x hx) (m * ψ x)
    have hsn_ub : ‖sn x‖ ≤ M_q * M_n := by
      dsimp only [sn]
      rw [norm_smul, Real.norm_of_nonneg (hs_pos x hx).le]
      exact mul_le_mul (hq_ub x hx) (hn_ub x hx) (norm_nonneg _) hMq_nn
    have hdr_v : |fderiv ℝ r x v| ≤ C_r * ‖v‖ := by
      simpa [Real.norm_eq_abs] using
        ((fderiv ℝ r x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hr_deriv x hx) (norm_nonneg v))
    have hdq_v : ‖fderiv ℝ qf x v‖ ≤ C_q * ‖v‖ :=
      ((fderiv ℝ qf x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hq_deriv x) (norm_nonneg v))
    have hdsn_v : ‖fderiv ℝ sn x v‖ ≤ C_sn * ‖v‖ :=
      ((fderiv ℝ sn x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hsn_deriv x hx) (norm_nonneg v))
    have h1 : ‖W_cos (r x, m * ψ x) • fderiv ℝ qf x v +
        (W_cos_r (r x, m * ψ x) * fderiv ℝ r x v) • qf x +
        W_sin (r x, m * ψ x) • fderiv ℝ sn x v +
        (W_sin_r (r x, m * ψ x) * fderiv ℝ r x v) • sn x‖ ≤ Bd * ‖v‖ := by
      have ht1 : ‖W_cos (r x, m * ψ x) • fderiv ℝ qf x v‖ ≤ C * C_q * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |W_cos (r x, m * ψ x)| * ‖fderiv ℝ qf x v‖
            ≤ C * (C_q * ‖v‖) := mul_le_mul hbd.1 hdq_v (norm_nonneg _) hC_nn
          _ = C * C_q * ‖v‖ := by ring
      have ht2 : ‖(W_cos_r (r x, m * ψ x) * fderiv ℝ r x v) • qf x‖ ≤ C * C_r * M_q * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        calc |W_cos_r (r x, m * ψ x)| * |fderiv ℝ r x v| * ‖qf x‖
            ≤ (C * (C_r * ‖v‖)) * M_q :=
              mul_le_mul (mul_le_mul hbd.2.2.1 hdr_v (abs_nonneg _) hC_nn) (hq_ub x hx)
                (norm_nonneg _) (mul_nonneg hC_nn (mul_nonneg hCr_nn (norm_nonneg v)))
          _ = C * C_r * M_q * ‖v‖ := by ring
      have ht3 : ‖W_sin (r x, m * ψ x) • fderiv ℝ sn x v‖ ≤ C * C_sn * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |W_sin (r x, m * ψ x)| * ‖fderiv ℝ sn x v‖
            ≤ C * (C_sn * ‖v‖) := mul_le_mul hbd.2.1 hdsn_v (norm_nonneg _) hC_nn
          _ = C * C_sn * ‖v‖ := by ring
      have ht4 : ‖(W_sin_r (r x, m * ψ x) * fderiv ℝ r x v) • sn x‖ ≤ C * C_r * (M_q * M_n) * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        calc |W_sin_r (r x, m * ψ x)| * |fderiv ℝ r x v| * ‖sn x‖
            ≤ (C * (C_r * ‖v‖)) * (M_q * M_n) :=
              mul_le_mul (mul_le_mul hbd.2.2.2 hdr_v (abs_nonneg _) hC_nn) hsn_ub
                (norm_nonneg _) (mul_nonneg hC_nn (mul_nonneg hCr_nn (norm_nonneg v)))
          _ = C * C_r * (M_q * M_n) * ‖v‖ := by ring
      have htri : ‖W_cos (r x, m * ψ x) • fderiv ℝ qf x v +
          (W_cos_r (r x, m * ψ x) * fderiv ℝ r x v) • qf x +
          W_sin (r x, m * ψ x) • fderiv ℝ sn x v +
          (W_sin_r (r x, m * ψ x) * fderiv ℝ r x v) • sn x‖ ≤
          ‖W_cos (r x, m * ψ x) • fderiv ℝ qf x v‖ +
          ‖(W_cos_r (r x, m * ψ x) * fderiv ℝ r x v) • qf x‖ +
          ‖W_sin (r x, m * ψ x) • fderiv ℝ sn x v‖ +
          ‖(W_sin_r (r x, m * ψ x) * fderiv ℝ r x v) • sn x‖ := by
        linarith [norm_add_le (W_cos (r x, m * ψ x) • fderiv ℝ qf x v +
            (W_cos_r (r x, m * ψ x) * fderiv ℝ r x v) • qf x +
            W_sin (r x, m * ψ x) • fderiv ℝ sn x v) ((W_sin_r (r x, m * ψ x) * fderiv ℝ r x v) • sn x),
          norm_add_le (W_cos (r x, m * ψ x) • fderiv ℝ qf x v +
            (W_cos_r (r x, m * ψ x) * fderiv ℝ r x v) • qf x) (W_sin (r x, m * ψ x) • fderiv ℝ sn x v),
          norm_add_le (W_cos (r x, m * ψ x) • fderiv ℝ qf x v)
            ((W_cos_r (r x, m * ψ x) * fderiv ℝ r x v) • qf x)]
      dsimp only [Bd]
      linarith
    have hm_ge : (Bd + 1) / ε_deriv ≤ m := le_max_right _ _
    have h2 : m⁻¹ * Bd ≤ ε_deriv := by
      rw [inv_mul_eq_div, div_le_iff₀ hm_pos]
      have := (div_le_iff₀ hεd).mp hm_ge
      linarith
    calc m⁻¹ * ‖W_cos (r x, m * ψ x) • fderiv ℝ qf x v +
            (W_cos_r (r x, m * ψ x) * fderiv ℝ r x v) • qf x +
            W_sin (r x, m * ψ x) • fderiv ℝ sn x v +
            (W_sin_r (r x, m * ψ x) * fderiv ℝ r x v) • sn x‖
        ≤ m⁻¹ * (Bd * ‖v‖) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hm_pos.le)
      _ = (m⁻¹ * Bd) * ‖v‖ := by ring
      _ ≤ ε_deriv * ‖v‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg v)

/-- Uniform `C²` approximation of any continuous map `g : PL.𝔼 n → PL.𝔼 N` on a compact
set `K ⊆ PL.𝔼 n` with globally bounded `C¹` derivative, via a finite `ContDiffBump` cover. -/
theorem smooth_approx_on_compact {n N : ℕ}
    (K : Set (PL.𝔼 n)) (hK : IsCompact K)
    (g : PL.𝔼 n → PL.𝔼 N) (hg : ContinuousOn g K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (gf : PL.𝔼 n → PL.𝔼 N) (C_g : ℝ),
      0 ≤ C_g ∧
      ContDiff ℝ 2 gf ∧
      (∀ x, ‖fderiv ℝ gf x‖ ≤ C_g) ∧
      (∀ x ∈ K, ‖gf x - g x‖ < ε) := by
  classical
  -- Handle `K = ∅` trivially.
  by_cases hKne : K.Nonempty
  · -- Bound `‖g x‖ ≤ M` on `K`.
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg
    obtain ⟨x_any, hx_any⟩ := hKne
    have hM_nn : 0 ≤ M := (norm_nonneg (g x_any)).trans (hM x_any hx_any)
    -- Uniform continuity of `g` on `K`: pick `δ > 0` so `dist y x < 2 δ → ‖g y - g x‖ < ε / 2` on `K`.
    have hunif := hK.uniformContinuousOn_of_continuous hg
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hunif (ε / 2) (half_pos hε)
    let r : ℝ := δ₂ / 3
    have hr_pos : 0 < r := by positivity
    -- Cover `K` by finitely many balls `B(x_i, r)` with `x_i ∈ K`.
    obtain ⟨s₀, hs₀_cov⟩ := hK.elim_finite_subcover
      (fun x : K ↦ Metric.ball x.1 r) (fun _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hr_pos⟩)
    let s : Finset (PL.𝔼 n) := s₀.image Subtype.val
    have hs_sub : ∀ c ∈ s, c ∈ K := fun c hc ↦ by
      obtain ⟨⟨c', hc'⟩, _, rfl⟩ := Finset.mem_image.mp hc; exact hc'
    have hs_cov : K ⊆ ⋃ c ∈ (s : Set (PL.𝔼 n)), Metric.ball c r := fun x hx ↦ by
      obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp (hs₀_cov hx)
      exact Set.mem_biUnion (Finset.mem_image_of_mem Subtype.val hc) hxc
    -- For each `c ∈ s`, build a smooth bump `φ c` with `φ c = 1` on `closedBall c r` and `supp (φ c) ⊆ ball c (2 r)`.
    let b : PL.𝔼 n → ContDiffBump (0 : PL.𝔼 n) := fun _ ↦
      { rIn := r, rOut := 2 * r, rIn_pos := hr_pos, rIn_lt_rOut := by linarith }
    let φ : PL.𝔼 n → PL.𝔼 n → ℝ := fun c x ↦ (b c) (x - c)
    have hφ_C2 : ∀ c, ContDiff ℝ 2 (φ c) := fun c ↦
      (b c).contDiff.comp (contDiff_id.sub contDiff_const)
    have hφ_nn : ∀ c x, 0 ≤ φ c x := fun c x ↦ (b c).nonneg
    have hφ_one : ∀ c x, dist x c ≤ r → φ c x = 1 := fun c x hx ↦ by
      apply (b c).one_of_mem_closedBall
      simpa [Metric.mem_closedBall, dist_eq_norm, b] using hx
    have hφ_zero : ∀ c x, 2 * r ≤ dist x c → φ c x = 0 := fun c x hx ↦ by
      by_contra hne
      have hmem : x - c ∈ Function.support (b c) := hne
      rw [(b c).support_eq] at hmem
      simp only [Metric.mem_ball, dist_zero_right, b] at hmem
      rw [dist_eq_norm] at hx
      linarith
    -- Denominator `D(x) = ε₀ + ∑ c ∈ s, φ c x` with `ε₀ = ε / (2 * (M + 1))`.
    let ε₀ : ℝ := ε / (2 * (M + 1))
    have hε₀_pos : 0 < ε₀ := div_pos hε (by positivity)
    let D : PL.𝔼 n → ℝ := fun x ↦ ε₀ + ∑ c ∈ s, φ c x
    have hD_ge : ∀ x, ε₀ ≤ D x := fun x ↦ by
      dsimp only [D]
      have : 0 ≤ ∑ c ∈ s, φ c x := Finset.sum_nonneg fun c _ ↦ hφ_nn c x
      linarith
    have hD_pos : ∀ x, 0 < D x := fun x ↦ lt_of_lt_of_le hε₀_pos (hD_ge x)
    have hD_C2 : ContDiff ℝ 2 D :=
      contDiff_const.add (ContDiff.sum fun c _ ↦ hφ_C2 c)
    let gf : PL.𝔼 n → PL.𝔼 N := fun x ↦ (D x)⁻¹ • ∑ c ∈ s, φ c x • g c
    have hgf_C2 : ContDiff ℝ 2 gf :=
      (hD_C2.inv (fun x ↦ (hD_pos x).ne')).smul
        (ContDiff.sum fun c _ ↦ (hφ_C2 c).smul contDiff_const)
    -- `gf` is compactly supported, so `‖fderiv ℝ gf x‖` is globally bounded!
    have hsupp_sub : Function.support gf ⊆ ⋃ c ∈ (s : Set (PL.𝔼 n)), Metric.closedBall c (2 * r) := by
      intro x hx
      by_contra hnot
      apply hx
      have hall0 : ∀ c ∈ s, φ c x = 0 := by
        intro c hc
        apply hφ_zero c x
        by_contra hlt; push_neg at hlt
        exact hnot (Set.mem_biUnion hc (by simpa [Metric.mem_closedBall] using hlt.le))
      dsimp only [gf]
      rw [Finset.sum_eq_zero (fun c hc ↦ by simp [hall0 c hc]), smul_zero]
    let K_big : Set (PL.𝔼 n) := ⋃ c ∈ (s : Set (PL.𝔼 n)), Metric.closedBall c (3 * r)
    have hK_big_comp : IsCompact K_big :=
      s.finite_toSet.isCompact_biUnion fun c _ ↦ isCompact_closedBall c (3 * r)
    have hderiv_cont : Continuous (fun x ↦ fderiv ℝ gf x) :=
      hgf_C2.continuous_fderiv (by norm_num)
    obtain ⟨C_g, hCg⟩ := hK_big_comp.exists_bound_of_continuousOn hderiv_cont.continuousOn
    refine ⟨gf, max C_g 0, le_max_right _ _, hgf_C2, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ K_big
      · exact (hCg x hx).trans (le_max_left _ _)
      · -- Outside `K_big`, `gf = 0` on `ball x r`, so `fderiv ℝ gf x = 0`.
        have hzero_ball : ∀ y ∈ Metric.ball x r, gf y = 0 := by
          intro y hy
          by_contra hne
          obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.mp (hsupp_sub (Function.mem_support.mpr hne))
          apply hx
          refine Set.mem_biUnion hc ?_
          rw [Metric.mem_closedBall] at hyc ⊢
          rw [Metric.mem_ball] at hy
          calc dist x c ≤ dist x y + dist y c := dist_triangle x y c
            _ = dist y x + dist y c := by rw [dist_comm]
            _ ≤ r + 2 * r := add_le_add hy.le hyc
            _ = 3 * r := by ring
        have hfd0 : fderiv ℝ gf x = 0 := by
          have hev : gf =ᶠ[nhds x] (fun _ ↦ (0 : PL.𝔼 N)) :=
            Filter.eventually_of_mem (Metric.ball_mem_nhds x hr_pos) hzero_ball
          rw [hev.fderiv_eq, fderiv_const_apply]
        rw [hfd0, norm_zero]
        exact le_max_right _ _
    · -- Uniform bound `‖gf x - g x‖ < ε` for all `x ∈ K`.
      intro x hx
      have hsum_ge : 1 ≤ ∑ c ∈ s, φ c x := by
        obtain ⟨c₀, hc₀, hx_ball⟩ := Set.mem_iUnion₂.mp (hs_cov hx)
        have h1 : φ c₀ x = 1 := hφ_one c₀ x (Metric.mem_ball.mp hx_ball).le
        calc (1 : ℝ) = φ c₀ x := h1.symm
          _ ≤ ∑ c ∈ s, φ c x := Finset.single_le_sum (fun c _ ↦ hφ_nn c x) hc₀
      have hD_ge1 : 1 ≤ D x := by dsimp only [D]; linarith
      have hdiff : gf x - g x =
          (D x)⁻¹ • ((∑ c ∈ s, φ c x • (g c - g x)) - ε₀ • g x) := by
        dsimp only [gf]
        have hDne : D x ≠ 0 := (hD_pos x).ne'
        have hsum_split : (∑ c ∈ s, φ c x • (g c - g x)) =
            (∑ c ∈ s, φ c x • g c) - (∑ c ∈ s, φ c x) • g x := by
          simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
        rw [hsum_split]
        have hcomb : (∑ c ∈ s, φ c x • g c) - (∑ c ∈ s, φ c x) • g x - ε₀ • g x =
            (∑ c ∈ s, φ c x • g c) - D x • g x := by
          dsimp only [D]; rw [add_smul]; abel
        rw [hcomb, smul_sub, smul_smul, inv_mul_cancel₀ hDne, one_smul]
      rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hD_pos x).le)]
      have hterm1 : ‖∑ c ∈ s, φ c x • (g c - g x)‖ ≤ (∑ c ∈ s, φ c x) * (ε / 2) := by
        calc ‖∑ c ∈ s, φ c x • (g c - g x)‖
            ≤ ∑ c ∈ s, ‖φ c x • (g c - g x)‖ := norm_sum_le _ _
          _ ≤ ∑ c ∈ s, φ c x * (ε / 2) := by
              refine Finset.sum_le_sum fun c hc ↦ ?_
              rw [norm_smul, Real.norm_of_nonneg (hφ_nn c x)]
              by_cases hφ0 : φ c x = 0
              · simp [hφ0]
              · have hdc : dist x c < 2 * r := by
                  by_contra hge; push_neg at hge
                  exact hφ0 (hφ_zero c x hge)
                have hdc' : dist c x < δ₂ := by
                  rw [dist_comm]; exact hdc.trans (by dsimp only [r]; linarith)
                have hgc : ‖g c - g x‖ < ε / 2 := by
                  rw [← dist_eq_norm]
                  exact hδ₂ c (hs_sub c hc) x hx hdc'
                exact mul_le_mul_of_nonneg_left hgc.le (hφ_nn c x)
          _ = (∑ c ∈ s, φ c x) * (ε / 2) := (Finset.sum_mul _ _ _).symm
      have hterm2 : ‖ε₀ • g x‖ < ε / 2 := by
        rw [norm_smul, Real.norm_of_nonneg hε₀_pos.le]
        have hgx : ‖g x‖ ≤ M := hM x hx
        calc ε₀ * ‖g x‖ ≤ ε₀ * M := mul_le_mul_of_nonneg_left hgx hε₀_pos.le
          _ < ε₀ * (M + 1) := by nlinarith
          _ = ε / 2 := by dsimp only [ε₀]; field_simp [(by positivity : (M + 1 : ℝ) ≠ 0)]
      have hnum : ‖(∑ c ∈ s, φ c x • (g c - g x)) - ε₀ • g x‖ <
          (∑ c ∈ s, φ c x) * (ε / 2) + ε / 2 := by
        calc ‖(∑ c ∈ s, φ c x • (g c - g x)) - ε₀ • g x‖
            ≤ ‖∑ c ∈ s, φ c x • (g c - g x)‖ + ‖ε₀ • g x‖ := norm_sub_le _ _
          _ < (∑ c ∈ s, φ c x) * (ε / 2) + ε / 2 := add_lt_add_of_le_of_lt hterm1 hterm2
      have hfrac : (D x)⁻¹ * ((∑ c ∈ s, φ c x) * (ε / 2) + ε / 2) ≤ ε := by
        rw [inv_mul_eq_div, div_le_iff₀ (hD_pos x)]
        dsimp only [D]
        nlinarith [hsum_ge, hε₀_pos, hε]
      exact (mul_lt_mul_of_pos_left hnum (inv_pos.mpr (hD_pos x))).trans_le hfrac
  · -- `K = ∅`
    have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    refine ⟨fun _ ↦ 0, 0, le_rfl, contDiff_const, fun x ↦ by simp, fun x hx ↦ by simp [hKempty] at hx⟩

/-- Continuous Gram-matrix orthogonal projection onto the orthogonal complement of
`span {v 0, ..., v (k-1)}` in `PL.𝔼 N`: when `v : X → Fin k → PL.𝔼 N` is continuous on `K`
and uniformly linearly independent (`c ‖ξ‖ ≤ ‖∑ i, ξ i • v x i‖`), the orthogonal projection
`proj_orth x w` of `w x` onto `(span {v x i})ᗮ` is continuous on `K`, orthogonal to every
`v x i`, and satisfies `‖proj_orth x w‖ ≤ ‖w x‖` and `proj_orth x w = w x` when `w x` is
already orthogonal to all `v x i`. -/
lemma continuous_gram_orth_proj {n N k : ℕ}
    (K : Set (PL.𝔼 n))
    (v : PL.𝔼 n → Fin k → PL.𝔼 N) (w : PL.𝔼 n → PL.𝔼 N)
    (hv_cont : ∀ i : Fin k, ContinuousOn (fun x ↦ v x i) K)
    (hw_cont : ContinuousOn w K)
    (c : ℝ) (hc : 0 < c)
    (hli : ∀ x ∈ K, ∀ ξ : Fin k → ℝ, c ^ 2 * (∑ i, (ξ i) ^ 2) ≤ ‖∑ i, ξ i • v x i‖ ^ 2) :
    ∃ p : PL.𝔼 n → PL.𝔼 N,
      ContinuousOn p K ∧
      (∀ x ∈ K, ∀ i : Fin k, inner ℝ (v x i) (p x) = 0) ∧
      (∀ x ∈ K, ∃ ξ : Fin k → ℝ, w x - p x = ∑ i, ξ i • v x i) ∧
      (∀ x ∈ K, ‖p x‖ ^ 2 + ‖w x - p x‖ ^ 2 = ‖w x‖ ^ 2) := by
  let G : PL.𝔼 n → Matrix (Fin k) (Fin k) ℝ := fun x i j ↦ inner ℝ (v x i) (v x j)
  let rhs : PL.𝔼 n → Fin k → ℝ := fun x i ↦ inner ℝ (v x i) (w x)
  have hG_inv : ∀ x ∈ K, IsUnit (G x).det := by
    intro x hx
    rw [isUnit_iff_ne_zero]
    intro hdet0
    obtain ⟨ξ, hξ_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hdot : dotProduct ξ ((G x).mulVec ξ) = 0 := by rw [hmul, dotProduct_zero]
    have hnorm_sq : ‖∑ i, ξ i • v x i‖ ^ 2 = dotProduct ξ ((G x).mulVec ξ) := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [inner_sum, inner_smul_left, inner_smul_right, conj_trivial, dotProduct,
        Matrix.mulVec, G]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hle := hli x hx ξ
    rw [hnorm_sq, hdot] at hle
    have hsum0 : ∑ i, (ξ i) ^ 2 = 0 := by
      have hnn : 0 ≤ ∑ i, (ξ i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
      nlinarith
    apply hξ_ne
    ext i
    have hi0 : (ξ i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (ξ j))).mp hsum0 i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi0
  let coeff : PL.𝔼 n → Fin k → ℝ := fun x ↦ (G x)⁻¹.mulVec (rhs x)
  let p : PL.𝔼 n → PL.𝔼 N := fun x ↦ w x - ∑ i, coeff x i • v x i
  have hG_cont : ContinuousOn G K := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    exact (hv_cont i).inner (hv_cont j)
  have hcont_sum : ∀ {α E : Type} [NormedAddCommGroup E] (s : Finset α) (f : α → PL.𝔼 n → E),
      (∀ a ∈ s, ContinuousOn (f a) K) → ContinuousOn (fun x ↦ ∑ a ∈ s, f a x) K := by
    intro α E _ s f hf
    classical
    induction s using Finset.induction with
    | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : PL.𝔼 n ↦ (0 : E)) K)
    | insert a s ha ih =>
      have heq : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
  have hcont_prod : ∀ {α : Type} (s : Finset α) (f : α → PL.𝔼 n → ℝ),
      (∀ a ∈ s, ContinuousOn (f a) K) → ContinuousOn (fun x ↦ ∏ a ∈ s, f a x) K := by
    intro α s f hf
    classical
    induction s using Finset.induction with
    | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : PL.𝔼 n ↦ (1 : ℝ)) K)
    | insert a s ha ih =>
      have heq : (fun x ↦ ∏ b ∈ insert a s, f b x) = fun x ↦ f a x * ∏ b ∈ s, f b x := by
        ext x; exact Finset.prod_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
  have hcont_det : ∀ (M : PL.𝔼 n → Matrix (Fin k) (Fin k) ℝ), ContinuousOn M K →
      ContinuousOn (fun x ↦ (M x).det) K := by
    intro M hM
    have heq : (fun x ↦ (M x).det) =
        fun x ↦ ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin k, M x (σ i) i := by
      ext x
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    refine hcont_sum Finset.univ
      (fun σ x ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin k, M x (σ i) i)
      fun σ _ ↦ continuousOn_const.mul ?_
    refine hcont_prod Finset.univ (fun i x ↦ M x (σ i) i) fun i _ ↦ ?_
    exact (continuous_apply i).comp (continuous_apply (σ i)) |>.comp_continuousOn hM
  have hGinv_cont : ContinuousOn (fun x ↦ (G x)⁻¹) K := by
    have hdet_cont : ContinuousOn (fun x ↦ (G x).det) K := hcont_det G hG_cont
    have hadj_cont : ContinuousOn (fun x ↦ (G x).adjugate) K := by
      refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
      simp only [Matrix.adjugate_apply]
      refine hcont_det _ ?_
      refine continuousOn_pi.mpr fun r ↦ continuousOn_pi.mpr fun s ↦ ?_
      by_cases hr : r = j
      · subst hr; simp only [Matrix.updateRow_self]; exact continuousOn_const
      · simp only [Matrix.updateRow_ne hr]
        exact (continuous_apply s).comp (continuous_apply r) |>.comp_continuousOn hG_cont
    have hne : ∀ x ∈ K, (G x).det ≠ 0 := fun x hx ↦ (hG_inv x hx).ne_zero
    have heq : EqOn (fun x ↦ (G x)⁻¹) (fun x ↦ ((G x).det)⁻¹ • (G x).adjugate) K := by
      intro x _
      dsimp only
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    exact ((hdet_cont.inv₀ hne).smul hadj_cont).congr heq
  have hrhs_cont : ContinuousOn rhs K :=
    continuousOn_pi.mpr fun i ↦ (hv_cont i).inner hw_cont
  have hcoeff_cont : ∀ i : Fin k, ContinuousOn (fun x ↦ coeff x i) K := by
    intro i
    have h1 : (fun x ↦ coeff x i) = fun x ↦ ∑ j : Fin k, (G x)⁻¹ i j * rhs x j := by
      ext x; simp [coeff, Matrix.mulVec, dotProduct]
    rw [h1]
    exact hcont_sum Finset.univ (fun j x ↦ (G x)⁻¹ i j * rhs x j) fun j _ ↦
      ((continuous_apply j).comp
        (continuous_apply i : Continuous fun M : Matrix (Fin k) (Fin k) ℝ ↦ M i) |>.comp_continuousOn
        hGinv_cont).mul
        ((continuous_apply j).comp_continuousOn hrhs_cont)
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · exact hw_cont.sub (hcont_sum Finset.univ (fun i x ↦ coeff x i • v x i)
      fun i _ ↦ (hcoeff_cont i).smul (hv_cont i))
  · intro x hx i
    dsimp only [p]
    rw [inner_sub_right, inner_sum]
    simp_rw [inner_smul_right]
    have hsum : ∑ j, coeff x j * inner ℝ (v x i) (v x j) = ((G x).mulVec (coeff x)) i := by
      simp [Matrix.mulVec, dotProduct, G, mul_comm]
    rw [hsum]
    have hmul : (G x).mulVec (coeff x) = rhs x := by
      dsimp only [coeff]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (G x) (hG_inv x hx), Matrix.one_mulVec]
    rw [hmul]
    simp [rhs]
  · intro x _
    exact ⟨coeff x, by dsimp only [p]; abel⟩
  · intro x hx
    have hsub : w x - p x = ∑ i, coeff x i • v x i := by dsimp only [p]; abel
    have horth : inner ℝ (p x) (w x - p x) = 0 := by
      rw [hsub, inner_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [inner_smul_right, real_inner_comm]
      have h0 : inner ℝ (v x i) (p x) = 0 := by
        dsimp only [p]
        rw [inner_sub_right, inner_sum]
        simp_rw [inner_smul_right]
        have hsum : ∑ j, coeff x j * inner ℝ (v x i) (v x j) = ((G x).mulVec (coeff x)) i := by
          simp [Matrix.mulVec, dotProduct, G, mul_comm]
        rw [hsum]
        have hmul : (G x).mulVec (coeff x) = rhs x := by
          dsimp only [coeff]
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (G x) (hG_inv x hx), Matrix.one_mulVec]
        rw [hmul]; simp [rhs]
      rw [h0, mul_zero]
    have hadd : p x + (w x - p x) = w x := add_sub_cancel _ _
    conv_rhs => rw [← hadd]
    rw [norm_add_sq_real, horth]; ring


end FaceStepData
end PL
