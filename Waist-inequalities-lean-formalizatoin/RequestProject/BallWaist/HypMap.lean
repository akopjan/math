module

public import RequestProject.BallWaist.RadialHyp
public import RequestProject.BallWaist.SphereLip

/-!
# The radial map from `𝕊ⁿ ∖ {-e₀}` onto a hyperbolic ball

With `ρ` and `κ` as in `RadialHyp.lean`, the map `H : 𝕊ⁿ → ℍⁿ` (Poincaré ball model) sends the
point at distance `t` from `e₀` in the direction `v ∈ 𝕊^{n-1}` to the point at hyperbolic distance
`ρ(t)` from the origin in the direction `v`, i.e. to the point `σ(ρ(t)) v` with
`σ(r) = sinh r / (1 + cosh r) = tanh (r / 2)`.

The hyperbolic law of cosines `cosh d(Hx, Hy) = cosh ρ₁ cosh ρ₂ - κ₁ κ₂ ⟪u₁, u₂⟫`
(`cosh_hypDist_Hh`) gives the local Lipschitz estimate `Hh_lip`, exactly as in the spherical case.
-/

@[expose] public section

noncomputable section

namespace BallWaist

namespace HypMap

open MeasureTheory Metric Set Filter Topology Waist Rad HRad SphMap
open scoped RealInnerProductSpace ENNReal

variable {n k : ℕ} {R : ℝ}

/-- The model space `ℝⁿ` of the Poincaré ball. -/
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### The hyperbolic distance -/

/-- The argument of `arcosh` in the hyperbolic distance. -/
def hypArg (x y : V n) : ℝ := 1 + 2 * ‖x - y‖ ^ 2 / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2))

theorem hypDist_eq (x y : V n) : hypDist x y = Real.arcosh (hypArg x y) := rfl

theorem one_le_hypArg {x y : V n} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : 1 ≤ hypArg x y := by
  have h1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h2 : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  unfold hypArg
  have : 0 ≤ 2 * ‖x - y‖ ^ 2 / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) := by positivity
  linarith

theorem hypDist_nonneg {x y : V n} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : 0 ≤ hypDist x y :=
  Real.arcosh_nonneg (one_le_hypArg hx hy)

theorem cosh_hypDist {x y : V n} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    Real.cosh (hypDist x y) = hypArg x y :=
  Real.cosh_arcosh (one_le_hypArg hx hy)

theorem hypDist_le_iff {x y : V n} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) {r : ℝ} (hr : 0 ≤ r) :
    hypDist x y ≤ r ↔ hypArg x y ≤ Real.cosh r := by
  rw [hypDist_eq, ← Real.arcosh_cosh hr]
  rw [Real.arcosh_cosh hr]
  constructor
  · intro h
    have := Real.cosh_le_cosh.2 (show |Real.arcosh (hypArg x y)| ≤ |r| by
      rw [abs_of_nonneg (Real.arcosh_nonneg (one_le_hypArg hx hy)), abs_of_nonneg hr]; exact h)
    rwa [Real.cosh_arcosh (one_le_hypArg hx hy)] at this
  · intro h
    have h1 := one_le_hypArg hx hy
    rw [← Real.arcosh_cosh hr]
    exact (Real.arcosh_le_arcosh (by linarith) (by linarith [Real.one_le_cosh r])).2 h

theorem hypArg_zero {x : V n} (hx : ‖x‖ < 1) :
    hypArg x 0 = (1 + ‖x‖ ^ 2) / (1 - ‖x‖ ^ 2) := by
  have h1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  unfold hypArg
  rw [sub_zero, norm_zero]
  field_simp
  ring

theorem continuousOn_hypDist :
    ContinuousOn (fun p : V n × V n => hypDist p.1 p.2) {p | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1} := by
  have hA : ContinuousOn (fun p : V n × V n => hypArg p.1 p.2) {p | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1} := by
    unfold hypArg
    refine ContinuousOn.add continuousOn_const (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    rintro p ⟨h1, h2⟩
    have : 0 < 1 - ‖p.1‖ ^ 2 := by nlinarith [norm_nonneg p.1]
    have : 0 < 1 - ‖p.2‖ ^ 2 := by nlinarith [norm_nonneg p.2]
    positivity
  exact Real.continuousOn_arcosh.comp hA fun p hp => one_le_hypArg hp.1 hp.2

/-! ### The tail projection -/

/-- The projection `ℝ^{n+1} → ℝⁿ` forgetting the first coordinate. -/
def tl (x : E n) : V n := WithLp.toLp 2 (fun i => x i.succ)

theorem continuous_tl : Continuous (tl (n := n)) := by
  unfold tl
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  exact (continuous_apply i.succ).comp (PiLp.continuous_ofLp 2 _)

theorem tl_embTail (v : V n) : tl (embTail n v) = v := by
  ext i; simp [tl, embTail]

theorem tl_add (x y : E n) : tl (x + y) = tl x + tl y := by
  ext i; simp [tl]

theorem tl_smul (a : ℝ) (x : E n) : tl (a • x) = a • tl x := by
  ext i; simp [tl]

theorem tl_eHead : tl (eHead n) = 0 := by
  ext i; simp [tl, eHead, EuclideanSpace.single_apply, Fin.succ_ne_zero]

theorem embTail_tl (x : Sph n) : embTail n (tl (x : E n)) = uvec x := by
  have hx0 : Real.cos (d0 x) = (x : E n) 0 := by
    rw [← inner_e0]
    simp [e0, basePoint, EuclideanSpace.inner_single_right]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [embTail_apply_zero, uvec, hx0, e0, basePoint]
  · rw [embTail_apply_succ]
    simp [uvec, tl, e0, basePoint, EuclideanSpace.single_apply, Fin.succ_ne_zero]

theorem inner_embTail (v w : V n) : ⟪embTail n v, embTail n w⟫ = ⟪v, w⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_succ]
  simp [embTail]

theorem inner_tl (x y : Sph n) : ⟪tl (x : E n), tl (y : E n)⟫ = ⟪uvec x, uvec y⟫ := by
  rw [← embTail_tl x, ← embTail_tl y, inner_embTail]

theorem norm_tl (x : Sph n) : ‖tl (x : E n)‖ = Real.sin (d0 x) := by
  rw [← norm_uvec x, ← embTail_tl x, norm_embTail]

/-! ### The map `H` -/

/-- `σ(r) = sinh r / (1 + cosh r) = tanh (r / 2)`: the Euclidean radius of the hyperbolic
sphere of radius `r` in the Poincaré model. -/
def sig (r : ℝ) : ℝ := Real.sinh r / (1 + Real.cosh r)

theorem one_add_cosh_pos (r : ℝ) : 0 < 1 + Real.cosh r := by linarith [Real.cosh_pos r]

theorem sig_sq (r : ℝ) : sig r ^ 2 = (Real.cosh r - 1) / (Real.cosh r + 1) := by
  have h := one_add_cosh_pos r
  have hs := Real.cosh_sq_sub_sinh_sq r
  unfold sig
  rw [div_pow, div_eq_div_iff (by positivity) (by linarith)]
  nlinarith

theorem one_sub_sig_sq (r : ℝ) : 1 - sig r ^ 2 = 2 / (1 + Real.cosh r) := by
  have h := one_add_cosh_pos r
  rw [sig_sq]
  field_simp
  ring

theorem abs_sig_lt_one (r : ℝ) : |sig r| < 1 := by
  have h := one_sub_sig_sq r
  have h2 : 0 < 2 / (1 + Real.cosh r) := div_pos two_pos (one_add_cosh_pos r)
  have : sig r ^ 2 < 1 := by linarith
  rw [← sq_lt_one_iff_abs_lt_one]; exact this

theorem sig_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ sig r :=
  div_nonneg (Real.sinh_nonneg_iff.2 hr) (one_add_cosh_pos r).le

theorem hasDerivAt_sig (r : ℝ) : HasDerivAt sig (1 / (1 + Real.cosh r)) r := by
  have h := one_add_cosh_pos r
  have := (Real.hasDerivAt_sinh r).div ((Real.hasDerivAt_cosh r).const_add 1) h.ne'
  convert this using 1
  · rfl
  · have hs := Real.cosh_sq_sub_sinh_sq r
    have h1 : 1 + Real.cosh r ≠ 0 := h.ne'
    field_simp
    linear_combination -hs

theorem strictMono_sig : StrictMono sig := by
  refine strictMono_of_deriv_pos fun r => ?_
  rw [(hasDerivAt_sig r).deriv]
  exact div_pos one_pos (one_add_cosh_pos r)

theorem hypArg_smul_zero {v : V n} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    hypArg (sig r • v) 0 = Real.cosh r := by
  have hn : ‖sig r • v‖ = sig r := by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg (sig_nonneg hr)]
  have hl : ‖sig r • v‖ < 1 := by rw [hn]; exact (le_abs_self _).trans_lt (abs_sig_lt_one r)
  rw [hypArg_zero hl, hn, sig_sq]
  have h := one_add_cosh_pos r
  field_simp
  ring

/-- The factor `ψ(t) = κ(t) / (1 + cosh ρ(t))`, so that `ψ(t) sin t = σ(ρ(t))`. -/
def psi (k : ℕ) (R t : ℝ) : ℝ := kapH k R t / (1 + Real.cosh (rhoH k R t))

/-- The radial map `H : 𝕊ⁿ → ℍⁿ`. -/
def Hh (k : ℕ) (R : ℝ) (x : Sph n) : V n := psi k R (d0 x) • tl (x : E n)

theorem psi_mul_sin {t : ℝ} (ht : t ∈ Ico 0 Real.pi) :
    psi k R t * Real.sin t = sig (rhoH k R t) := by
  rw [psi, sig, sinh_rhoH_eq ht]; ring

theorem norm_Hh (hR : 0 < R) {x : Sph n} (hx : d0 x < Real.pi) :
    ‖Hh k R x‖ = sig (rhoH k R (d0 x)) := by
  have ht : d0 x ∈ Ico 0 Real.pi := ⟨d0_nonneg x, hx⟩
  rw [Hh, norm_smul, norm_tl, Real.norm_eq_abs,
    abs_of_pos (show 0 < psi k R (d0 x) from div_pos (kapH_pos hR ht) (one_add_cosh_pos _)),
    psi_mul_sin ht]

theorem norm_Hh_lt (hR : 0 < R) {x : Sph n} (hx : d0 x < Real.pi) : ‖Hh k R x‖ < 1 := by
  rw [norm_Hh hR hx]; exact (le_abs_self _).trans_lt (abs_sig_lt_one _)

theorem inner_Hh (x y : Sph n) :
    ⟪Hh k R x, Hh k R y⟫ = psi k R (d0 x) * psi k R (d0 y) * ⟪uvec x, uvec y⟫ := by
  rw [Hh, Hh, real_inner_smul_left, real_inner_smul_right, inner_tl]; ring

/-- The algebraic identity behind the hyperbolic law of cosines in the Poincaré model. -/
theorem hypArg_alg {c1 c2 s1 s2 κ1 κ2 P : ℝ} (hc1 : 1 ≤ c1) (hc2 : 1 ≤ c2)
    (hs1 : c1 ^ 2 - s1 ^ 2 = 1) (hs2 : c2 ^ 2 - s2 ^ 2 = 1) :
    1 + 2 * ((s1 / (1 + c1)) ^ 2 - 2 * (κ1 / (1 + c1) * (κ2 / (1 + c2)) * P) +
        (s2 / (1 + c2)) ^ 2) /
      ((1 - (s1 / (1 + c1)) ^ 2) * (1 - (s2 / (1 + c2)) ^ 2)) = c1 * c2 - κ1 * κ2 * P := by
  have h1 : 0 < 1 + c1 := by linarith
  have h2 : 0 < 1 + c2 := by linarith
  have e1 : 1 - (s1 / (1 + c1)) ^ 2 = 2 / (1 + c1) := by
    field_simp; nlinarith
  have e2 : 1 - (s2 / (1 + c2)) ^ 2 = 2 / (1 + c2) := by
    field_simp; nlinarith
  rw [e1, e2]
  field_simp
  nlinarith

/-- **The hyperbolic law of cosines** for the images of two points. -/
theorem cosh_hypDist_Hh (hR : 0 < R) {x y : Sph n} (hx : d0 x < Real.pi) (hy : d0 y < Real.pi) :
    Real.cosh (hypDist (Hh k R x) (Hh k R y)) =
      Real.cosh (rhoH k R (d0 x)) * Real.cosh (rhoH k R (d0 y)) -
        kapH k R (d0 x) * kapH k R (d0 y) * ⟪uvec x, uvec y⟫ := by
  rw [cosh_hypDist (norm_Hh_lt hR hx) (norm_Hh_lt hR hy), hypArg, @norm_sub_sq_real,
    norm_Hh hR hx, norm_Hh hR hy, inner_Hh]
  simp only [sig, psi]
  exact hypArg_alg (Real.one_le_cosh _) (Real.one_le_cosh _) (Real.cosh_sq_sub_sinh_sq _)
    (Real.cosh_sq_sub_sinh_sq _)

theorem hypDist_Hh_zero (hR : 0 < R) {x : Sph n} (hx : d0 x < Real.pi) :
    hypDist (Hh k R x) 0 = rhoH k R (d0 x) := by
  have ht : d0 x ∈ Icc 0 Real.pi := ⟨d0_nonneg x, hx.le⟩
  have hρ := (rhoH_spec (k := k) hR ht).1.1
  have hl := norm_Hh_lt (k := k) hR hx
  have h0 : ‖(0 : V n)‖ < 1 := by simp
  rw [hypDist_eq, hypArg_zero hl, norm_Hh hR hx, sig_sq]
  have h := one_add_cosh_pos (rhoH k R (d0 x))
  have e : (1 + (Real.cosh (rhoH k R (d0 x)) - 1) / (Real.cosh (rhoH k R (d0 x)) + 1)) /
      (1 - (Real.cosh (rhoH k R (d0 x)) - 1) / (Real.cosh (rhoH k R (d0 x)) + 1)) =
      Real.cosh (rhoH k R (d0 x)) := by
    field_simp; ring
  rw [e, Real.arcosh_cosh hρ]

theorem continuousOn_Hh (hk : 0 < k) (hR : 0 < R) {θ : ℝ} (hθ : 0 < θ) :
    ContinuousOn (Hh (n := n) k R) {x | d0 x ≤ Real.pi - θ} := by
  have hd : Continuous (d0 (n := n)) := measurable_d0'.1
  have h_kap : ContinuousOn (fun x : Sph n => kapH k R (d0 x)) {x | d0 x ≤ Real.pi - θ} :=
    (continuousOn_kapH hk hR).comp hd.continuousOn fun x hx =>
      ⟨d0_nonneg x, by have : d0 x ≤ Real.pi - θ := hx; linarith⟩
  have h_denom : ContinuousOn (fun x : Sph n => 1 + Real.cosh (rhoH k R (d0 x))) {x | d0 x ≤ Real.pi - θ} :=
    (continuous_const.add (Real.continuous_cosh.comp ((continuous_rhoH k R).comp hd))).continuousOn
  have h_scalar : ContinuousOn (fun x : Sph n => kapH k R (d0 x) / (1 + Real.cosh (rhoH k R (d0 x)))) {x | d0 x ≤ Real.pi - θ} :=
    h_kap.div h_denom fun x _ => (one_add_cosh_pos _).ne'
  exact h_scalar.smul (continuous_tl.comp continuous_subtype_val).continuousOn

/-! ### The local Lipschitz estimate -/

theorem sq_div_two_le_cosh_sub_one (x : ℝ) : x ^ 2 / 2 ≤ Real.cosh x - 1 := by
  have hc : Real.cosh x = 1 + 2 * Real.sinh (x / 2) ^ 2 := by
    have h := Real.cosh_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h
    have := Real.cosh_sq_sub_sinh_sq (x / 2)
    nlinarith
  have hs : |x / 2| ≤ |Real.sinh (x / 2)| := by
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.2 (abs_nonneg _)
  have := sq_le_sq' (by linarith [abs_nonneg (x / 2), neg_abs_le (Real.sinh (x / 2))] :
    -|Real.sinh (x / 2)| ≤ |x / 2|) hs
  rw [sq_abs, sq_abs] at this
  nlinarith

theorem cosh_sub_one_le (x : ℝ) : Real.cosh x - 1 ≤ x ^ 2 / 2 * Real.cosh x := by
  have hc : Real.cosh x = 1 + 2 * Real.sinh (x / 2) ^ 2 := by
    have h := Real.cosh_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h
    have := Real.cosh_sq_sub_sinh_sq (x / 2)
    nlinarith
  have hc2 : Real.cosh x = 2 * Real.cosh (x / 2) ^ 2 - 1 := by
    have := Real.cosh_sq_sub_sinh_sq (x / 2)
    nlinarith
  have hs : |Real.sinh (x / 2)| ≤ |x / 2| * Real.cosh (x / 2) := by
    rw [Real.abs_sinh, ← Real.cosh_abs (x / 2)]
    exact sinh_le_mul_cosh (abs_nonneg _)
  have h2 : Real.sinh (x / 2) ^ 2 ≤ (x / 2) ^ 2 * Real.cosh (x / 2) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [mul_pow, sq_abs, sq_abs] at this
    exact this
  have hx1 := Real.one_le_cosh x
  have hc1 : Real.cosh (x / 2) ^ 2 ≤ Real.cosh x := by nlinarith
  have hx2 : 0 ≤ (x / 2) ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hc1 hx2]

theorem rhoH_sub_le_of_le (hk : 0 < k) (hR : 0 < R) {b L s t : ℝ}
    (hb : b < Real.pi) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ b)
    (hL : ∀ u ∈ Ioo s t, kapH k R u ≤ L) :
    |rhoH k R s - rhoH k R t| ≤ L * |s - t| := by
  rcases hst.lt_or_eq with hlt | heq
  · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (rhoH k R)
      (fun u => aH k R / kapH k R u ^ (k - 1)) hlt (continuous_rhoH k R).continuousOn
      (fun u hu => hasDerivAt_rhoH' hR ⟨hs.trans_lt hu.1, hu.2.trans_le (ht.trans hb.le)⟩)
    have hcI : c ∈ Ico 0 Real.pi := ⟨(hs.trans_lt hc.1).le, hc.2.trans_le (ht.trans hb.le)⟩
    have hd1 := deriv_rhoH_le_kapH hk hR hcI
    have hd0 : 0 ≤ aH k R / kapH k R c ^ (k - 1) :=
      div_nonneg (aH_pos k hR).le (pow_nonneg (kapH_pos hR hcI).le _)
    rw [hcd] at hd1 hd0
    have hts : 0 < t - s := by linarith
    rw [le_div_iff₀ hts, zero_mul] at hd0
    rw [div_le_iff₀ hts] at hd1
    rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_pos hts]
    nlinarith [hL c hc]
  · subst heq; simp

theorem abs_rhoH_sub_le (hk : 0 < k) (hR : 0 < R) {b L s t : ℝ}
    (hb : b < Real.pi) (hs : s ∈ Icc 0 b) (ht : t ∈ Icc 0 b)
    (hL : ∀ u ∈ uIcc s t, kapH k R u ≤ L) :
    |rhoH k R s - rhoH k R t| ≤ L * |s - t| := by
  rcases le_total s t with h | h
  · exact rhoH_sub_le_of_le hk hR hb hs.1 h ht.2 fun u hu =>
      hL u (Icc_subset_uIcc (Ioo_subset_Icc_self hu))
  · rw [abs_sub_comm, abs_sub_comm s]
    exact rhoH_sub_le_of_le hk hR hb ht.1 h hs.2 fun u hu =>
      hL u (Icc_subset_uIcc' (Ioo_subset_Icc_self hu))

/-- The pointwise comparison underlying the Lipschitz estimate. -/
theorem lip_core (hR : 0 < R) {q r0 : ℝ} (hq : 1 ≤ q) (hr0 : 0 < r0)
    (hr0π : r0 ≤ Real.pi / 2) (hsinc : 1 ≤ q * Real.sinc r0) {x y : Sph n}
    (hx : d0 x < Real.pi) (hy : d0 y < Real.pi) (hd : geoDist x y ≤ 2 * r0)
    (hρ : |rhoH k R (d0 x) - rhoH k R (d0 y)| ≤ q * kapH k R (d0 x) * |d0 x - d0 y|)
    (hκ2 : kapH k R (d0 y) ≤ q * kapH k R (d0 x))
    (hcosh : Real.cosh (rhoH k R (d0 x) - rhoH k R (d0 y)) ≤ q) :
    hypDist (Hh k R x) (Hh k R y) ≤ q ^ 3 * kapH k R (d0 x) * geoDist x y := by
  set t1 := d0 x
  set t2 := d0 y
  set d := geoDist x y
  set d' := hypDist (Hh k R x) (Hh k R y)
  set κ1 := kapH k R t1
  set κ2 := kapH k R t2
  set Δ := rhoH k R t1 - rhoH k R t2
  set P := ⟪uvec x, uvec y⟫
  have hcd : Real.cos d = Real.cos t1 * Real.cos t2 + P := cos_geoDist_eq x y
  have hcd' : Real.cosh d' = Real.cosh (rhoH k R t1) * Real.cosh (rhoH k R t2) - κ1 * κ2 * P :=
    cosh_hypDist_Hh hR hx hy
  have hP : P ≤ Real.sin t1 * Real.sin t2 := by
    have := real_inner_le_norm (uvec x) (uvec y)
    rwa [norm_uvec, norm_uvec] at this
  have hs1 : Real.sinh (rhoH k R t1) = κ1 * Real.sin t1 := sinh_rhoH_eq ⟨d0_nonneg x, hx⟩
  have hs2 : Real.sinh (rhoH k R t2) = κ2 * Real.sin t2 := sinh_rhoH_eq ⟨d0_nonneg y, hy⟩
  have hκ1 : 0 < κ1 := kapH_pos hR ⟨d0_nonneg x, hx⟩
  have hd0 : 0 ≤ d := geoDist_nonneg x y
  have hd'0 : 0 ≤ d' := hypDist_nonneg (norm_Hh_lt hR hx) (norm_Hh_lt hR hy)
  have hDnn : 0 ≤ Real.sin t1 * Real.sin t2 - P := by linarith
  have E1 : 1 - Real.cos d = (1 - Real.cos (t1 - t2)) + (Real.sin t1 * Real.sin t2 - P) := by
    rw [hcd, Real.cos_sub]; ring
  have E2 : Real.cosh d' - 1 = (Real.cosh Δ - 1) + κ1 * κ2 * (Real.sin t1 * Real.sin t2 - P) := by
    rw [hcd', Real.cosh_sub, hs1, hs2]; ring
  have B1 : Real.cosh Δ - 1 ≤ q * ((q * κ1) ^ 2 * (t1 - t2) ^ 2 / 2) := by
    have h1 := cosh_sub_one_le Δ
    have h2 : Δ ^ 2 ≤ (q * κ1 * |t1 - t2|) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hρ 2
    rw [mul_pow (q * κ1), sq_abs] at h2
    have h3 : Δ ^ 2 / 2 * Real.cosh Δ ≤ ((q * κ1) ^ 2 * (t1 - t2) ^ 2 / 2) * q := by
      apply mul_le_mul (by linarith) hcosh (by linarith [Real.cosh_pos Δ]) (by positivity)
    linarith
  have hsq : 1 ≤ q ^ 2 * Real.sinc r0 ^ 2 := by
    have := mul_le_mul hsinc hsinc zero_le_one (by linarith)
    linarith [show (q * Real.sinc r0) * (q * Real.sinc r0) = q ^ 2 * Real.sinc r0 ^ 2 by ring]
  have B2 : (t1 - t2) ^ 2 / 2 ≤ q ^ 2 * (1 - Real.cos (t1 - t2)) := by
    have hs := sinc_sq_mul_le_one_sub_cos (r := r0) (s := |t1 - t2|) (abs_nonneg _)
      ((abs_d0_sub_le x y).trans hd) (by linarith [Real.pi_pos])
    rw [Real.cos_abs, sq_abs] at hs
    have h0 : 0 ≤ (t1 - t2) ^ 2 / 2 := by positivity
    have h5 := mul_le_mul_of_nonneg_right hsq h0
    have h6 := mul_le_mul_of_nonneg_left hs (sq_nonneg q)
    nlinarith only [h5, h6]
  have hq5 : q ≤ q ^ 5 := by
    have h4 : 1 ≤ q ^ 4 := one_le_pow₀ hq
    have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ q by linarith)
    linarith [show q * q ^ 4 = q ^ 5 by ring]
  have B3 : κ1 * κ2 ≤ q ^ 5 * κ1 ^ 2 := by
    have h1 : κ1 * κ2 ≤ κ1 * (q * κ1) := mul_le_mul_of_nonneg_left hκ2 hκ1.le
    have h2 := mul_le_mul_of_nonneg_right hq5 (sq_nonneg κ1)
    linarith [show κ1 * (q * κ1) = q * κ1 ^ 2 by ring]
  have hmain : Real.cosh d' - 1 ≤ q ^ 5 * κ1 ^ 2 * (1 - Real.cos d) := by
    rw [E1, E2]
    have h1 : q * ((q * κ1) ^ 2 * (t1 - t2) ^ 2 / 2) ≤
        q ^ 5 * κ1 ^ 2 * (1 - Real.cos (t1 - t2)) := by
      have := mul_le_mul_of_nonneg_left B2 (show 0 ≤ q * (q * κ1) ^ 2 by positivity)
      have e1 : q * (q * κ1) ^ 2 * ((t1 - t2) ^ 2 / 2) = q * ((q * κ1) ^ 2 * (t1 - t2) ^ 2 / 2) := by
        ring
      have e2 : q * (q * κ1) ^ 2 * (q ^ 2 * (1 - Real.cos (t1 - t2))) =
        q ^ 5 * κ1 ^ 2 * (1 - Real.cos (t1 - t2)) := by ring
      linarith
    have h2 := mul_le_mul_of_nonneg_right B3 hDnn
    have e3 : q ^ 5 * κ1 ^ 2 * (1 - Real.cos (t1 - t2) + (Real.sin t1 * Real.sin t2 - P)) =
      q ^ 5 * κ1 ^ 2 * (1 - Real.cos (t1 - t2)) +
        q ^ 5 * κ1 ^ 2 * (Real.sin t1 * Real.sin t2 - P) := by ring
    linarith
  have hcosd := Real.one_sub_sq_div_two_le_cos (x := d)
  have hK : 0 ≤ q ^ 5 * κ1 ^ 2 := by positivity
  have hlow := sq_div_two_le_cosh_sub_one d'
  have hup : d' ^ 2 ≤ q ^ 5 * (κ1 ^ 2 * d ^ 2) := by
    have := mul_le_mul_of_nonneg_left (show 1 - Real.cos d ≤ d ^ 2 / 2 by linarith) hK
    have e : q ^ 5 * κ1 ^ 2 * (d ^ 2 / 2) = q ^ 5 * (κ1 ^ 2 * d ^ 2) / 2 := by ring
    linarith
  have hq56 : q ^ 5 ≤ q ^ 6 := pow_le_pow_right₀ hq (by norm_num)
  have h1 : d' ^ 2 ≤ (q ^ 3 * κ1 * d) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hq56 (show 0 ≤ κ1 ^ 2 * d ^ 2 by positivity)
    have e : (q ^ 3 * κ1 * d) ^ 2 = q ^ 6 * (κ1 ^ 2 * d ^ 2) := by ring
    linarith
  exact (pow_le_pow_iff_left₀ hd'0 (by positivity) two_ne_zero).1 h1

/-- **Local Lipschitz estimate**: near a point at distance `t < π` from `e₀`, `H` is
`(1 + ω) κ(t)`-Lipschitz. -/
theorem Hh_lip (hk : 0 < k) (hR : 0 < R) :
    ∀ θ > 0, ∀ ω > 0, ∃ δ > 0, ∀ x y : Sph n, d0 x ≤ Real.pi - θ → geoDist x y ≤ δ →
      hypDist (Hh k R x) (Hh k R y) ≤ (1 + ω) * kapH k R (d0 x) * geoDist x y := by
  intro θ hθ ω hω
  have hπ := Real.pi_pos
  set θ' := min θ Real.pi with hθ'_def
  have hθ'0 : 0 < θ' := lt_min hθ hπ
  have hθ'π : θ' ≤ Real.pi := min_le_right _ _
  have hθ'θ : θ' ≤ θ := min_le_left _ _
  set b := Real.pi - θ' / 2 with hb_def
  have hb : b < Real.pi := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hsub : Icc 0 b ⊆ Ico 0 Real.pi := fun u hu => ⟨hu.1, hu.2.trans_lt hb⟩
  have hcont : ContinuousOn (kapH k R) (Icc 0 b) := (continuousOn_kapH hk hR).mono hsub
  have hcpt : IsCompact (Icc (0 : ℝ) b) := isCompact_Icc
  obtain ⟨tm, htm, hmin⟩ := hcpt.exists_isMinOn (nonempty_Icc.2 hb0) hcont
  obtain ⟨tM, htM, hmax⟩ := hcpt.exists_isMaxOn (nonempty_Icc.2 hb0) hcont
  set m := kapH k R tm with hm_def
  set K := kapH k R tM with hK_def
  have hm0 : 0 < m := kapH_pos hR (hsub htm)
  have hK0 : 0 < K := kapH_pos hR (hsub htM)
  set s := min (ω / 7) 1 with hs_def
  have hs0 : 0 < s := lt_min (by linarith) one_pos
  have hs1 : s ≤ 1 := min_le_right _ _
  have hsω : s ≤ ω / 7 := min_le_left _ _
  set q := 1 + s with hq_def
  have hq1 : 1 ≤ q := by linarith
  have hq3 : q ^ 3 ≤ 1 + ω := by
    have : q ^ 3 = 1 + s * (3 + 3 * s + s ^ 2) := by ring
    rw [this]; nlinarith
  obtain ⟨η, hη, hU⟩ := Metric.uniformContinuousOn_iff.1
    (hcpt.uniformContinuousOn_of_continuous hcont) (s * m) (mul_pos hs0 hm0)
  have hq_inv : 1 / q < Real.sinc 0 := by
    rw [Real.sinc_zero, div_lt_one (by linarith)]; linarith
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 1 / q < Real.sinc r ∧ r ∈ Ioo 0 (Real.pi / 2) :=
    (((Real.continuous_sinc.tendsto 0).eventually_const_lt hq_inv).filter_mono
      nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (by positivity))
  obtain ⟨r0, hr0s, hr0⟩ := hev.exists
  have hsinc : 1 ≤ q * Real.sinc r0 := by
    rw [div_lt_iff₀ (by linarith)] at hr0s; linarith
  -- smallness of `cosh`
  have hcq : Real.cosh 0 < q := by rw [Real.cosh_zero]; linarith
  obtain ⟨ε, hε, hcε⟩ := Metric.continuousAt_iff.1 Real.continuous_cosh.continuousAt (q - 1)
    (by linarith)
  have hC : 0 < q * K := by positivity
  refine ⟨min (min (2 * r0) (θ' / 2)) (min (η / 2) (ε / 2 / (q * K))),
    lt_min (lt_min (by linarith [hr0.1]) (by linarith)) (lt_min (by linarith)
      (div_pos (by linarith) hC)), ?_⟩
  intro x y hx hxy
  have hδ1 : geoDist x y ≤ 2 * r0 := hxy.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ2 : geoDist x y ≤ θ' / 2 := hxy.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ3 : geoDist x y ≤ η / 2 := hxy.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ4 : geoDist x y ≤ ε / 2 / (q * K) :=
    hxy.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hd0 := geoDist_nonneg x y
  have habs := abs_d0_sub_le x y
  have ht1 : d0 x ∈ Icc 0 b := ⟨d0_nonneg x, by linarith⟩
  have ht2 : d0 y ∈ Icc 0 b := ⟨d0_nonneg y, by
    have := abs_le.1 habs; linarith [this.1]⟩
  have hxπ : d0 x < Real.pi := ht1.2.trans_lt hb
  have hyπ : d0 y < Real.pi := ht2.2.trans_lt hb
  have hκ1m : m ≤ kapH k R (d0 x) := hmin ht1
  have hκ1K : kapH k R (d0 x) ≤ K := hmax ht1
  have hloc : ∀ u ∈ uIcc (d0 x) (d0 y), kapH k R u ≤ q * kapH k R (d0 x) := by
    intro u hu
    have huI : u ∈ Icc 0 b := by
      rcases le_total (d0 x) (d0 y) with h | h
      · rw [uIcc_of_le h] at hu; exact ⟨ht1.1.trans hu.1, hu.2.trans ht2.2⟩
      · rw [uIcc_of_ge h] at hu; exact ⟨ht2.1.trans hu.1, hu.2.trans ht1.2⟩
    have hdist : dist u (d0 x) < η := by
      rw [Real.dist_eq, abs_lt]
      have h2 := abs_le.1 habs
      rcases le_total (d0 x) (d0 y) with h | h
      · rw [uIcc_of_le h] at hu; constructor <;> linarith [hu.1, hu.2]
      · rw [uIcc_of_ge h] at hu; constructor <;> linarith [hu.1, hu.2]
    have h := hU u huI (d0 x) ht1 hdist
    rw [Real.dist_eq] at h
    have := (abs_lt.1 h).2
    nlinarith
  have hρ := abs_rhoH_sub_le hk hR hb ht1 ht2 hloc
  have hκ2 := hloc (d0 y) right_mem_uIcc
  have hcosh : Real.cosh (rhoH k R (d0 x) - rhoH k R (d0 y)) ≤ q := by
    have hΔ : |rhoH k R (d0 x) - rhoH k R (d0 y)| < ε := by
      have h1 : q * kapH k R (d0 x) * |d0 x - d0 y| ≤ q * K * geoDist x y := by
        have := mul_le_mul_of_nonneg_left hκ1K (show 0 ≤ q by linarith)
        exact mul_le_mul this habs (abs_nonneg _) hC.le
      rw [le_div_iff₀ hC] at hδ4
      have e : q * K * geoDist x y = geoDist x y * (q * K) := mul_comm _ _
      linarith
    have := hcε (show dist (rhoH k R (d0 x) - rhoH k R (d0 y)) 0 < ε by
      rwa [Real.dist_eq, sub_zero])
    rw [Real.dist_eq, abs_lt, Real.cosh_zero] at this
    linarith [this.2]
  have hcore := lip_core (k := k) hR hq1 hr0.1 hr0.2.le hsinc hxπ hyπ hδ1 hρ hκ2 hcosh
  have hκpos := kapH_pos (k := k) hR ⟨d0_nonneg x, hxπ⟩
  calc hypDist (Hh k R x) (Hh k R y) ≤ q ^ 3 * kapH k R (d0 x) * geoDist x y := hcore
    _ ≤ (1 + ω) * kapH k R (d0 x) * geoDist x y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq3 hκpos.le) hd0

end HypMap

end BallWaist
