module

public import RequestProject.BallWaist.SpherePolar
public import RequestProject.BallWaist.Transfer

/-!
# The radial map from `𝕊ⁿ ∖ {-e₀}` onto a spherical cap

For `0 < R ≤ π` let `ρ` and `κ` be as in `RadialSphere.lean`.  The map
`H(x) = cos ρ(t) e₀ + κ(t) (x - cos t e₀)`, `t = d(x, e₀)`, sends the point at distance `t` from
`e₀` in the direction `v` to the point at distance `ρ(t)` in the same direction.  It maps
`𝕊ⁿ ∖ {-e₀}` into the closed cap `B(e₀, R)`, is locally `(1 + o(1)) κ(t)`-Lipschitz and multiplies
volumes by `a κ(t)^{n-k}`.
-/

@[expose] public section

noncomputable section

namespace BallWaist

namespace SphMap

open MeasureTheory Metric Set Filter Topology Waist Rad
open scoped RealInnerProductSpace ENNReal

variable {n k : ℕ} {R : ℝ}

/-- The base point `e₀` as a vector. -/
abbrev e0 (n : ℕ) : E n := (basePoint n : E n)

theorem norm_e0 : ‖e0 n‖ = 1 := by simp

theorem measurable_d0' : Continuous (d0 (n := n)) ∧ True := by
  refine ⟨?_, trivial⟩
  unfold d0; simp only [geoDist_eq_arccos]; fun_prop

theorem inner_e0 (x : Sph n) : ⟪(x : E n), e0 n⟫ = Real.cos (d0 x) := by
  rw [d0, geoDist, InnerProductGeometry.cos_angle, norm_coe_sph, norm_coe_sph]; simp

theorem d0_le_pi (x : Sph n) : d0 x ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _

theorem d0_nonneg (x : Sph n) : 0 ≤ d0 x := InnerProductGeometry.angle_nonneg _ _

/-- The component of `x` orthogonal to `e₀`. -/
def uvec (x : Sph n) : E n := (x : E n) - Real.cos (d0 x) • e0 n

theorem inner_uvec_e0 (x : Sph n) : ⟪uvec x, e0 n⟫ = 0 := by
  rw [uvec, inner_sub_left, inner_smul_left, inner_e0, real_inner_self_eq_norm_sq, norm_e0]
  simp

theorem coe_eq (x : Sph n) : (x : E n) = Real.cos (d0 x) • e0 n + uvec x := by
  simp [uvec]

theorem norm_uvec (x : Sph n) : ‖uvec x‖ = Real.sin (d0 x) := by
  have h : ‖uvec x‖ ^ 2 = Real.sin (d0 x) ^ 2 := by
    rw [uvec, @norm_sub_sq_real, inner_smul_right, inner_e0, norm_smul, norm_e0, norm_coe_sph,
      Real.norm_eq_abs, mul_one, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq (d0 x)]
  exact (pow_left_inj₀ (norm_nonneg _)
    (Real.sin_nonneg_of_nonneg_of_le_pi (d0_nonneg x) (d0_le_pi x)) two_ne_zero).1 h

theorem continuous_uvec : Continuous (uvec (n := n)) := by
  unfold uvec
  exact continuous_subtype_val.sub ((Real.continuous_cos.comp measurable_d0'.1).smul
    continuous_const)

/-- The radial map, as a vector. -/
def hvec (k : ℕ) (R : ℝ) (x : Sph n) : E n :=
  Real.cos (rho k R (d0 x)) • e0 n + kap k R (d0 x) • uvec x

theorem rho_mem (hR : 0 < R) (hRπ : R ≤ Real.pi) (x : Sph n) : rho k R (d0 x) ∈ Icc 0 R :=
  (rho_spec hR hRπ ⟨d0_nonneg x, d0_le_pi x⟩).1

theorem norm_kap_uvec (hR : 0 < R) (hRπ : R ≤ Real.pi) {x : Sph n} (hx : d0 x < Real.pi) :
    ‖kap k R (d0 x) • uvec x‖ = Real.sin (rho k R (d0 x)) := by
  rw [norm_smul, norm_uvec, Real.norm_eq_abs, abs_of_pos (kap_pos hR hRπ ⟨d0_nonneg x, hx⟩),
    ← sin_rho_eq hR hRπ ⟨d0_nonneg x, hx⟩]

theorem inner_hvec_e0 (x : Sph n) : ⟪hvec k R x, e0 n⟫ = Real.cos (rho k R (d0 x)) := by
  rw [hvec, inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, norm_e0,
    inner_uvec_e0]
  simp

theorem norm_hvec (hR : 0 < R) (hRπ : R ≤ Real.pi) {x : Sph n} (hx : d0 x < Real.pi) :
    ‖hvec k R x‖ = 1 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_real
    (x := Real.cos (rho k R (d0 x)) • e0 n) (y := kap k R (d0 x) • uvec x) (by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm, inner_uvec_e0]; ring)
  rw [norm_kap_uvec hR hRπ hx, norm_smul, norm_e0, mul_one, Real.norm_eq_abs,
    abs_mul_abs_self] at h
  have hc := Real.cos_sq_add_sin_sq (rho k R (d0 x))
  have h1 : ‖hvec k R x‖ * ‖hvec k R x‖ = 1 := by
    show ‖Real.cos (rho k R (d0 x)) • e0 n + kap k R (d0 x) • uvec x‖ *
      ‖Real.cos (rho k R (d0 x)) • e0 n + kap k R (d0 x) • uvec x‖ = 1
    rw [h]; nlinarith
  have h0 := norm_nonneg (hvec k R x)
  nlinarith

/-- The radial map `H`. -/
def Hmap (k : ℕ) (R : ℝ) (x : Sph n) : Sph n :=
  if d0 x < Real.pi then proj (hvec k R x) else basePoint n

theorem coe_Hmap (hR : 0 < R) (hRπ : R ≤ Real.pi) {x : Sph n} (hx : d0 x < Real.pi) :
    (Hmap k R x : E n) = hvec k R x := by
  simp [Hmap, hx, proj_of_norm_eq_one (norm_hvec hR hRπ hx)]

theorem d0_Hmap (hR : 0 < R) (hRπ : R ≤ Real.pi) {x : Sph n} (hx : d0 x < Real.pi) :
    d0 (Hmap k R x) = rho k R (d0 x) := by
  have hm := rho_mem (k := k) hR hRπ x
  unfold d0 geoDist
  rw [coe_Hmap hR hRπ hx, InnerProductGeometry.angle, inner_hvec_e0, norm_hvec hR hRπ hx,
    norm_e0]
  simp only [mul_one, div_one]
  exact Real.arccos_cos hm.1 (hm.2.trans hRπ)

theorem Hmap_mem (hR : 0 < R) (hRπ : R ≤ Real.pi) {x : Sph n} (hx : d0 x < Real.pi) :
    Hmap k R x ∈ capClosed (basePoint n) R := by
  show d0 (Hmap k R x) ≤ R
  rw [d0_Hmap hR hRπ hx]; exact (rho_mem hR hRπ x).2

theorem continuousOn_hvec (hk : 0 < k) (hR : 0 < R) (hRπ : R ≤ Real.pi) {θ : ℝ} (hθ : 0 < θ) :
    ContinuousOn (hvec (n := n) k R) {x | d0 x ≤ Real.pi - θ} := by
  have hd : Continuous (d0 (n := n)) := measurable_d0'.1
  have h_kap : ContinuousOn (fun x : Sph n => kap k R (d0 x)) {x | d0 x ≤ Real.pi - θ} :=
    (continuousOn_kap hk hR hRπ).comp hd.continuousOn fun x hx =>
      ⟨d0_nonneg x, by have : d0 x ≤ Real.pi - θ := hx; linarith⟩
  exact ContinuousOn.add ((Real.continuous_cos.comp ((continuous_rho k R).comp hd)).smul
    continuous_const).continuousOn (h_kap.smul continuous_uvec.continuousOn)

theorem continuousOn_Hmap (hk : 0 < k) (hR : 0 < R) (hRπ : R ≤ Real.pi) {θ : ℝ} (hθ : 0 < θ) :
    ContinuousOn (Hmap (n := n) k R) {x | d0 x ≤ Real.pi - θ} := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  refine (continuousOn_hvec hk hR hRπ hθ).congr fun x hx => ?_
  have : d0 x < Real.pi := by have : d0 x ≤ Real.pi - θ := hx; linarith
  exact coe_Hmap hR hRπ this

end SphMap

end BallWaist
