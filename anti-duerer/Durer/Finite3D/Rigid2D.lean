module

public import Durer.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Affine.Isometry

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

public section

/-!
# Exact 2D Rigid Motions, Triangle Placement, Hinge Uniqueness, and Overlap Witnesses

Provides the exact Euclidean plane (`E2`) foundations connecting `Durer.IsDevelopment`,
`Durer.Hinged`, `Durer.tile`, and `Durer.Overlaps` to rigid motions and explicit
overlap witness criteria (direct point witness, correlated base-edge crossing,
adaptive edge crossing, and general triangle-pair witness).
-/

namespace Durer.Finite3D

/-! ## Basic Coordinates and Geometry on `E2` -/

/-- Construct a point `(x, y)` in `E2 = EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def mkE2 (x y : ℝ) : E2 := WithLp.toLp 2 ![x, y]

@[simp] theorem mkE2_apply_zero (x y : ℝ) : mkE2 x y 0 = x := rfl
@[simp] theorem mkE2_apply_one (x y : ℝ) : mkE2 x y 1 = y := rfl

theorem e2_ext {u v : E2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

@[simp] theorem e2_eta (v : E2) : mkE2 (v 0) (v 1) = v :=
  e2_ext rfl rfl

theorem e2_norm_sq (v : E2) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem e2_dist_sq (u v : E2) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, e2_norm_sq]
  simp

theorem e2_inner (u v : E2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- 2D signed area (twice the signed area of triangle `(a, b, c)`). -/
@[expose] noncomputable def det2 (a b c : E2) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

theorem det2_cyclic (a b c : E2) : det2 a b c = det2 b c a := by
  unfold det2; ring

theorem det2_swap (a b c : E2) : det2 b a c = -det2 a b c := by
  unfold det2; ring

theorem det2_swap_bc (a b c : E2) : det2 a c b = -det2 a b c := by
  unfold det2; ring

/-- Counterclockwise rotation about the origin by angle `θ`. -/
@[expose] noncomputable def rot2 (θ : ℝ) (v : E2) : E2 :=
  mkE2 (Real.cos θ * v 0 - Real.sin θ * v 1) (Real.sin θ * v 0 + Real.cos θ * v 1)

@[simp] theorem rot2_zero (v : E2) : rot2 0 v = v := by
  apply e2_ext <;> simp [rot2]

theorem rot2_add (θ₁ θ₂ : ℝ) (v : E2) : rot2 (θ₁ + θ₂) v = rot2 θ₁ (rot2 θ₂ v) := by
  apply e2_ext <;> simp [rot2, Real.cos_add, Real.sin_add] <;> ring

theorem rot2_add_vec (θ : ℝ) (u v : E2) : rot2 θ (u + v) = rot2 θ u + rot2 θ v := by
  apply e2_ext <;> simp [rot2] <;> ring

theorem rot2_sub_vec (θ : ℝ) (u v : E2) : rot2 θ (u - v) = rot2 θ u - rot2 θ v := by
  apply e2_ext <;> simp [rot2] <;> ring

theorem rot2_smul (θ c : ℝ) (v : E2) : rot2 θ (c • v) = c • rot2 θ v := by
  apply e2_ext <;> simp [rot2] <;> ring

@[simp] theorem rot2_zero_vec (θ : ℝ) : rot2 θ 0 = 0 := by
  apply e2_ext <;> simp [rot2]

theorem rot2_norm (θ : ℝ) (v : E2) : ‖rot2 θ v‖ = ‖v‖ := by
  have hsq : ‖rot2 θ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [e2_norm_sq, e2_norm_sq]
    simp only [rot2, mkE2_apply_zero, mkE2_apply_one]
    have hcs := Real.cos_sq_add_sin_sq θ
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  nlinarith [norm_nonneg (rot2 θ v), norm_nonneg v]

theorem rot2_dist (θ : ℝ) (u v : E2) : dist (rot2 θ u) (rot2 θ v) = dist u v := by
  rw [dist_eq_norm, dist_eq_norm, ← rot2_sub_vec, rot2_norm]

/-- Exact norm of `(I - R(θ)) v`: `‖v - rot2 θ v‖ = 2 * |sin (θ / 2)| * ‖v‖`. -/
theorem norm_sub_rot2 (θ : ℝ) (v : E2) :
    ‖v - rot2 θ v‖ = 2 * |Real.sin (θ / 2)| * ‖v‖ := by
  have hsq : ‖v - rot2 θ v‖ ^ 2 = (2 * |Real.sin (θ / 2)| * ‖v‖) ^ 2 := by
    rw [e2_norm_sq]
    simp only [PiLp.sub_apply, rot2, mkE2_apply_zero, mkE2_apply_one]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      nlinarith [Real.cos_sq_add_sin_sq (θ / 2)]
    have hcs := Real.cos_sq_add_sin_sq θ
    have hvn := e2_norm_sq v
    have hsqabs : |Real.sin (θ / 2)| ^ 2 = Real.sin (θ / 2) ^ 2 := sq_abs _
    calc (v 0 - (Real.cos θ * v 0 - Real.sin θ * v 1)) ^ 2 +
          (v 1 - (Real.sin θ * v 0 + Real.cos θ * v 1)) ^ 2
        = ((1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
      _ = (2 * (1 - Real.cos θ)) * ‖v‖ ^ 2 := by rw [← hvn]; nlinarith
      _ = 4 * Real.sin (θ / 2) ^ 2 * ‖v‖ ^ 2 := by rw [hcos]; ring
      _ = (2 * |Real.sin (θ / 2)| * ‖v‖) ^ 2 := by rw [mul_pow, mul_pow, hsqabs]; ring
  have h1 : 0 ≤ ‖v - rot2 θ v‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin (θ / 2)| * ‖v‖ := by positivity
  nlinarith

theorem norm_rot2_sub (θ : ℝ) (v : E2) :
    ‖rot2 θ v - v‖ = 2 * |Real.sin (θ / 2)| * ‖v‖ := by
  rw [← norm_neg, neg_sub]
  exact norm_sub_rot2 θ v

theorem norm_sub_rot2_le (θ : ℝ) (v : E2) :
    ‖v - rot2 θ v‖ ≤ |θ| * ‖v‖ := by
  rw [norm_sub_rot2]
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have habs : 2 * |θ / 2| = |θ| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  nlinarith [norm_nonneg v]

/-- Reflection across the x-axis: `(x, y) ↦ (x, -y)`. -/
@[expose] noncomputable def reflectX (v : E2) : E2 := mkE2 (v 0) (-(v 1))

@[simp] theorem reflectX_apply_zero (v : E2) : reflectX v 0 = v 0 := rfl
@[simp] theorem reflectX_apply_one (v : E2) : reflectX v 1 = -(v 1) := rfl

@[simp] theorem reflectX_involutive (v : E2) : reflectX (reflectX v) = v := by
  apply e2_ext <;> simp [reflectX]

theorem reflectX_add (u v : E2) : reflectX (u + v) = reflectX u + reflectX v := by
  apply e2_ext <;> simp [reflectX, add_comm]

theorem reflectX_smul (c : ℝ) (v : E2) : reflectX (c • v) = c • reflectX v := by
  apply e2_ext <;> simp [reflectX]

theorem reflectX_norm (v : E2) : ‖reflectX v‖ = ‖v‖ := by
  have hsq : ‖reflectX v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [e2_norm_sq, e2_norm_sq]; simp [reflectX]
  nlinarith [norm_nonneg (reflectX v), norm_nonneg v]

theorem reflectX_dist (u v : E2) : dist (reflectX u) (reflectX v) = dist u v := by
  have hsq : dist (reflectX u) (reflectX v) ^ 2 = dist u v ^ 2 := by
    rw [e2_dist_sq, e2_dist_sq]
    simp [reflectX]; ring
  nlinarith [dist_nonneg (x := reflectX u) (y := reflectX v), dist_nonneg (x := u) (y := v)]

theorem det2_reflectX (a b c : E2) : det2 (reflectX a) (reflectX b) (reflectX c) = -det2 a b c := by
  unfold det2 reflectX; simp; ring

/-! ## Orientation-Preserving 2D Rigid Motions (`Rigid2D`) -/

/-- Orientation-preserving 2D rigid motion `v ↦ rot2 θ v + t`. -/
structure Rigid2D where
  θ : ℝ
  t : E2

namespace Rigid2D

/-- Apply `Φ` to a point `v ∈ E2`. -/
@[expose] noncomputable def apply (Φ : Rigid2D) (v : E2) : E2 :=
  rot2 Φ.θ v + Φ.t

/-- Identity rigid motion. -/
@[expose] noncomputable def id : Rigid2D := ⟨0, 0⟩

/-- Composition `(Φ₁.comp Φ₂).apply v = Φ₁.apply (Φ₂.apply v)`. -/
@[expose] noncomputable def comp (Φ₁ Φ₂ : Rigid2D) : Rigid2D :=
  ⟨Φ₁.θ + Φ₂.θ, rot2 Φ₁.θ Φ₂.t + Φ₁.t⟩

/-- Inverse rigid motion. -/
@[expose] noncomputable def inv (Φ : Rigid2D) : Rigid2D :=
  ⟨-Φ.θ, -(rot2 (-Φ.θ) Φ.t)⟩

/-- Counterclockwise rotation about center `c` by angle `α`. -/
@[expose] noncomputable def rotAbout (c : E2) (α : ℝ) : Rigid2D :=
  ⟨α, c - rot2 α c⟩

@[simp] theorem apply_id (v : E2) : id.apply v = v := by
  simp [id, apply]

@[simp] theorem apply_comp (Φ₁ Φ₂ : Rigid2D) (v : E2) :
    (Φ₁.comp Φ₂).apply v = Φ₁.apply (Φ₂.apply v) := by
  simp only [comp, apply, rot2_add, rot2_add_vec]
  abel

@[simp] theorem apply_inv_apply (Φ : Rigid2D) (v : E2) :
    Φ.inv.apply (Φ.apply v) = v := by
  simp only [inv, apply, rot2_add_vec, ← rot2_add]
  simp

@[simp] theorem apply_apply_inv (Φ : Rigid2D) (v : E2) :
    Φ.apply (Φ.inv.apply v) = v := by
  simp only [inv, apply, rot2_add_vec, ← rot2_add, add_neg_cancel, rot2_zero]
  have hneg : rot2 Φ.θ (-(rot2 (-Φ.θ) Φ.t)) = -Φ.t := by
    have hsm := rot2_smul Φ.θ (-1) (rot2 (-Φ.θ) Φ.t)
    simp only [neg_one_smul] at hsm
    rw [hsm, ← rot2_add, add_neg_cancel, rot2_zero]
  rw [hneg]
  abel

@[simp] theorem apply_rotAbout (c : E2) (α : ℝ) (v : E2) :
    (rotAbout c α).apply v = c + rot2 α (v - c) := by
  simp only [rotAbout, apply, rot2_sub_vec]
  abel

@[simp] theorem apply_rotAbout_center (c : E2) (α : ℝ) :
    (rotAbout c α).apply c = c := by
  simp [apply_rotAbout]

@[simp] theorem apply_zero (Φ : Rigid2D) : Φ.apply 0 = Φ.t := by
  simp [apply]

theorem apply_sub (Φ : Rigid2D) (u v : E2) :
    Φ.apply u - Φ.apply v = rot2 Φ.θ (u - v) := by
  simp only [apply, rot2_sub_vec]
  abel

theorem dist_apply (Φ : Rigid2D) (u v : E2) : dist (Φ.apply u) (Φ.apply v) = dist u v := by
  rw [dist_eq_norm, dist_eq_norm, apply_sub, rot2_norm]

theorem det2_apply (Φ : Rigid2D) (a b c : E2) :
    det2 (Φ.apply a) (Φ.apply b) (Φ.apply c) = det2 a b c := by
  unfold det2
  have hba := Φ.apply_sub b a
  have hca := Φ.apply_sub c a
  have hb0 : Φ.apply b 0 - Φ.apply a 0 = (rot2 Φ.θ (b - a)) 0 := by rw [← hba]; rfl
  have hb1 : Φ.apply b 1 - Φ.apply a 1 = (rot2 Φ.θ (b - a)) 1 := by rw [← hba]; rfl
  have hc0 : Φ.apply c 0 - Φ.apply a 0 = (rot2 Φ.θ (c - a)) 0 := by rw [← hca]; rfl
  have hc1 : Φ.apply c 1 - Φ.apply a 1 = (rot2 Φ.θ (c - a)) 1 := by rw [← hca]; rfl
  rw [hb0, hb1, hc0, hc1]
  simp only [rot2, mkE2_apply_zero, mkE2_apply_one, PiLp.sub_apply]
  have hcs := Real.cos_sq_add_sin_sq Φ.θ
  calc (Real.cos Φ.θ * (b 0 - a 0) - Real.sin Φ.θ * (b 1 - a 1)) *
          (Real.sin Φ.θ * (c 0 - a 0) + Real.cos Φ.θ * (c 1 - a 1)) -
        (Real.sin Φ.θ * (b 0 - a 0) + Real.cos Φ.θ * (b 1 - a 1)) *
          (Real.cos Φ.θ * (c 0 - a 0) - Real.sin Φ.θ * (c 1 - a 1))
      = (Real.cos Φ.θ ^ 2 + Real.sin Φ.θ ^ 2) *
          ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) := by ring
    _ = (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := by rw [hcs, one_mul]

/-- Linear isometry part `rot2 θ` as `E2 ≃ₗᵢ[ℝ] E2`. -/
noncomputable def rotLinearIsometryEquiv (θ : ℝ) : E2 ≃ₗᵢ[ℝ] E2 where
  toFun := rot2 θ
  invFun := rot2 (-θ)
  left_inv v := by rw [← rot2_add, neg_add_cancel, rot2_zero]
  right_inv v := by rw [← rot2_add, add_neg_cancel, rot2_zero]
  map_add' := rot2_add_vec θ
  map_smul' := rot2_smul θ
  norm_map' := rot2_norm θ

/-- `Rigid2D` as an affine isometric equivalence `E2 ≃ᵃⁱ[ℝ] E2`. -/
noncomputable def toAffineIsometryEquiv (Φ : Rigid2D) : E2 ≃ᵃⁱ[ℝ] E2 :=
  (rotLinearIsometryEquiv Φ.θ).toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ Φ.t)

@[simp] theorem toAffineIsometryEquiv_apply (Φ : Rigid2D) (v : E2) :
    Φ.toAffineIsometryEquiv v = Φ.apply v := by
  simp [toAffineIsometryEquiv, rotLinearIsometryEquiv, apply, vadd_eq_add, add_comm]

/-- Affine combination preservation by `Rigid2D`. -/
theorem apply_affine_comb (Φ : Rigid2D) (a b c : E2) (la lb lc : ℝ) (hsum : la + lb + lc = 1) :
    Φ.apply (la • a + lb • b + lc • c) = la • Φ.apply a + lb • Φ.apply b + lc • Φ.apply c := by
  simp only [apply, rot2_add_vec, rot2_smul, smul_add]
  have ht : la • Φ.t + lb • Φ.t + lc • Φ.t = Φ.t := by
    rw [← add_smul, ← add_smul, hsum, one_smul]
  calc la • rot2 Φ.θ a + lb • rot2 Φ.θ b + lc • rot2 Φ.θ c + Φ.t
      = la • rot2 Φ.θ a + lb • rot2 Φ.θ b + lc • rot2 Φ.θ c + (la • Φ.t + lb • Φ.t + lc • Φ.t) := by rw [ht]
    _ = la • rot2 Φ.θ a + la • Φ.t + (lb • rot2 Φ.θ b + lb • Φ.t) + (lc • rot2 Φ.θ c + lc • Φ.t) := by abel

end Rigid2D

/-- `reflectX` as a linear isometric equivalence `E2 ≃ₗᵢ[ℝ] E2`. -/
noncomputable def reflectXLinearIsometryEquiv : E2 ≃ₗᵢ[ℝ] E2 where
  toFun := reflectX
  invFun := reflectX
  left_inv := reflectX_involutive
  right_inv := reflectX_involutive
  map_add' := reflectX_add
  map_smul' := reflectX_smul
  norm_map' := reflectX_norm

/-- `reflectX` as an affine isometric equivalence `E2 ≃ᵃⁱ[ℝ] E2`. -/
noncomputable def reflectXAffineIsometryEquiv : E2 ≃ᵃⁱ[ℝ] E2 :=
  reflectXLinearIsometryEquiv.toAffineIsometryEquiv

@[simp] theorem reflectXAffineIsometryEquiv_apply (v : E2) :
    reflectXAffineIsometryEquiv v = reflectX v := by
  simp [reflectXAffineIsometryEquiv, reflectXLinearIsometryEquiv]

/-! ## Exact 2D Third-Vertex Placement and Uniqueness -/

/-- Exact 2D placement of vertex `Qc` to the **left** (`det2 pa pb pc > 0`) of directed
segment `pa → pb` matching 3D edge lengths from `Qa, Qb, Qc`. -/
@[expose] noncomputable def placeThird2D (Qa Qb Qc : E3) (pa pb : E2) : E2 :=
  let L := dist Qa Qb
  let ux := (pb 0 - pa 0) / L
  let uy := (pb 1 - pa 1) / L
  let cx := inner ℝ (Qc - Qa) (Qb - Qa) / L
  let cy := Real.sqrt (‖Qc - Qa‖ ^ 2 - cx ^ 2)
  mkE2 (pa 0 + cx * ux - cy * uy) (pa 1 + cx * uy + cy * ux)

/-- Non-degeneracy height `cy` of 3D triangle `(Qa, Qb, Qc)` over base `(Qa, Qb)`. -/
@[expose] noncomputable def triHeight3D (Qa Qb Qc : E3) : ℝ :=
  let L := dist Qa Qb
  let cx := inner ℝ (Qc - Qa) (Qb - Qa) / L
  Real.sqrt (‖Qc - Qa‖ ^ 2 - cx ^ 2)

theorem triHeight3D_sq_nonneg (Qa Qb Qc : E3) (hL : 0 < dist Qa Qb) :
    0 ≤ ‖Qc - Qa‖ ^ 2 - (inner ℝ (Qc - Qa) (Qb - Qa) / dist Qa Qb) ^ 2 := by
  have hcs := abs_real_inner_le_norm (Qc - Qa) (Qb - Qa)
  have hnorm : ‖Qb - Qa‖ = dist Qa Qb := by rw [dist_comm, dist_eq_norm]
  rw [hnorm] at hcs
  have h1 : (inner ℝ (Qc - Qa) (Qb - Qa)) ^ 2 ≤ (‖Qc - Qa‖ * dist Qa Qb) ^ 2 := by
    rw [← sq_abs (inner ℝ (Qc - Qa) (Qb - Qa))]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [div_pow, sub_nonneg, div_le_iff₀ (sq_pos_of_pos hL)]
  nlinarith

theorem placeThird2D_det2 (Qa Qb Qc : E3) (pa pb : E2)
    (hL : dist pa pb = dist Qa Qb) (hpos : 0 < dist Qa Qb) :
    det2 pa pb (placeThird2D Qa Qb Qc pa pb) = dist Qa Qb * triHeight3D Qa Qb Qc := by
  unfold det2 placeThird2D triHeight3D
  dsimp only
  simp only [mkE2_apply_zero, mkE2_apply_one]
  set L := dist Qa Qb
  set cx := inner ℝ (Qc - Qa) (Qb - Qa) / L
  set cy := Real.sqrt (‖Qc - Qa‖ ^ 2 - cx ^ 2)
  have hd : (pb 0 - pa 0) ^ 2 + (pb 1 - pa 1) ^ 2 = L ^ 2 := by
    rw [← hL, dist_comm, e2_dist_sq]
  have hne : L ≠ 0 := hpos.ne'
  field_simp [hne]
  calc _ = cy * ((pb 0 - pa 0) ^ 2 + (pb 1 - pa 1) ^ 2) := by ring
    _ = cy * L ^ 2 := by rw [hd]
    _ = L ^ 2 * cy := by ring

/-- Exact uniqueness for any 2D point `pc` matching the 3D distances from `pa, pb`
with positive orientation `det2 pa pb pc > 0`. -/
theorem eq_placeThird2D_of_dist_of_det2_pos
    {Qa Qb Qc : E3} {pa pb pc : E2}
    (hab : dist pa pb = dist Qa Qb) (hpos : 0 < dist Qa Qb)
    (hac : dist pa pc = dist Qa Qc) (hbc : dist pb pc = dist Qb Qc)
    (hdet : 0 < det2 pa pb pc) :
    pc = placeThird2D Qa Qb Qc pa pb := by
  set L := dist Qa Qb
  have hLne : L ≠ 0 := hpos.ne'
  set ux := (pb 0 - pa 0) / L
  set uy := (pb 1 - pa 1) / L
  have hu_norm : ux ^ 2 + uy ^ 2 = 1 := by
    have hd : (pb 0 - pa 0) ^ 2 + (pb 1 - pa 1) ^ 2 = L ^ 2 := by
      rw [← hab, dist_comm, e2_dist_sq]
    dsimp only [ux, uy]
    field_simp [hLne]
    exact hd
  set dx := pc 0 - pa 0
  set dy := pc 1 - pa 1
  set α := dx * ux + dy * uy
  set β := -dx * uy + dy * ux
  have hdx : dx = α * ux - β * uy := by
    calc dx = dx * (ux ^ 2 + uy ^ 2) := by rw [hu_norm, mul_one]
      _ = α * ux - β * uy := by dsimp only [α, β]; ring
  have hdy : dy = α * uy + β * ux := by
    calc dy = dy * (ux ^ 2 + uy ^ 2) := by rw [hu_norm, mul_one]
      _ = α * uy + β * ux := by dsimp only [α, β]; ring
  have hnorm_ac : dx ^ 2 + dy ^ 2 = ‖Qc - Qa‖ ^ 2 := by
    have h1 : dist pa pc ^ 2 = dx ^ 2 + dy ^ 2 := by
      rw [dist_comm, e2_dist_sq]
    have h2 : dist Qa Qc = ‖Qc - Qa‖ := by rw [dist_comm, dist_eq_norm]
    rw [← h1, hac, h2]
  have hab_sq : α ^ 2 + β ^ 2 = ‖Qc - Qa‖ ^ 2 := by
    have h1 : α ^ 2 + β ^ 2 = (dx ^ 2 + dy ^ 2) * (ux ^ 2 + uy ^ 2) := by
      dsimp only [α, β]; ring
    rw [h1, hu_norm, mul_one, hnorm_ac]
  have hnorm_bc : (α - L) ^ 2 + β ^ 2 = ‖Qc - Qb‖ ^ 2 := by
    have h1 : dist pb pc ^ 2 = (pc 0 - pb 0) ^ 2 + (pc 1 - pb 1) ^ 2 := by
      rw [dist_comm, e2_dist_sq]
    have h2 : dist Qb Qc = ‖Qc - Qb‖ := by rw [dist_comm, dist_eq_norm]
    have hpb0 : pc 0 - pb 0 = dx - L * ux := by
      dsimp only [dx, ux]; field_simp [hLne]; ring
    have hpb1 : pc 1 - pb 1 = dy - L * uy := by
      dsimp only [dy, uy]; field_simp [hLne]; ring
    rw [← h2, ← hbc, h1, hpb0, hpb1, hdx, hdy]
    symm
    calc (α * ux - β * uy - L * ux) ^ 2 + (α * uy + β * ux - L * uy) ^ 2
        = ((α - L) ^ 2 + β ^ 2) * (ux ^ 2 + uy ^ 2) := by ring
      _ = (α - L) ^ 2 + β ^ 2 := by rw [hu_norm, mul_one]
  have h3d : ‖Qc - Qb‖ ^ 2 = ‖Qc - Qa‖ ^ 2 - 2 * inner ℝ (Qc - Qa) (Qb - Qa) + L ^ 2 := by
    have hsub : Qc - Qb = (Qc - Qa) - (Qb - Qa) := by abel
    rw [hsub, norm_sub_sq_real]
    have hL3 : ‖Qb - Qa‖ = L := by dsimp only [L]; rw [dist_comm, dist_eq_norm]
    rw [hL3]
  have hα : α = inner ℝ (Qc - Qa) (Qb - Qa) / L := by
    have hlin : 2 * L * α = 2 * inner ℝ (Qc - Qa) (Qb - Qa) := by linarith
    field_simp [hLne]
    linarith
  have hβ_pos : 0 < β := by
    have hdet_eq : det2 pa pb pc = L * β := by
      unfold det2
      dsimp only [β, ux, uy, dx, dy]
      field_simp [hLne]
      ring
    nlinarith
  have hβ : β = Real.sqrt (‖Qc - Qa‖ ^ 2 - α ^ 2) := by
    have hβsq : β ^ 2 = ‖Qc - Qa‖ ^ 2 - α ^ 2 := by linarith
    rw [← hβsq, Real.sqrt_sq hβ_pos.le]
  apply e2_ext
  · change pc 0 = pa 0 + (inner ℝ (Qc - Qa) (Qb - Qa) / L) * ux -
      Real.sqrt (‖Qc - Qa‖ ^ 2 - (inner ℝ (Qc - Qa) (Qb - Qa) / L) ^ 2) * uy
    rw [← hα, ← hβ]; linarith
  · change pc 1 = pa 1 + (inner ℝ (Qc - Qa) (Qb - Qa) / L) * uy +
      Real.sqrt (‖Qc - Qa‖ ^ 2 - (inner ℝ (Qc - Qa) (Qb - Qa) / L) ^ 2) * ux
    rw [← hα, ← hβ]; linarith

/-- `placeThird2D` commutes with every orientation-preserving rigid motion `Φ : Rigid2D`. -/
theorem rigid_placeThird2D (Φ : Rigid2D) (Qa Qb Qc : E3) (pa pb : E2) :
    Φ.apply (placeThird2D Qa Qb Qc pa pb) = placeThird2D Qa Qb Qc (Φ.apply pa) (Φ.apply pb) := by
  unfold placeThird2D
  dsimp only
  set L := dist Qa Qb
  set cx := inner ℝ (Qc - Qa) (Qb - Qa) / L
  set cy := Real.sqrt (‖Qc - Qa‖ ^ 2 - cx ^ 2)
  set ux := (pb 0 - pa 0) / L
  set uy := (pb 1 - pa 1) / L
  have hsub := Φ.apply_sub pb pa
  have hux' : (Φ.apply pb 0 - Φ.apply pa 0) / L = Real.cos Φ.θ * ux - Real.sin Φ.θ * uy := by
    have h0 : Φ.apply pb 0 - Φ.apply pa 0 = (rot2 Φ.θ (pb - pa)) 0 := by rw [← hsub]; rfl
    rw [h0]
    simp only [rot2, mkE2_apply_zero, PiLp.sub_apply]
    dsimp only [ux, uy]; ring
  have huy' : (Φ.apply pb 1 - Φ.apply pa 1) / L = Real.sin Φ.θ * ux + Real.cos Φ.θ * uy := by
    have h1 : Φ.apply pb 1 - Φ.apply pa 1 = (rot2 Φ.θ (pb - pa)) 1 := by rw [← hsub]; rfl
    rw [h1]
    simp only [rot2, mkE2_apply_one, PiLp.sub_apply]
    dsimp only [ux, uy]; ring
  rw [hux', huy']
  apply e2_ext <;> simp only [Rigid2D.apply, rot2, mkE2_apply_zero, mkE2_apply_one, PiLp.add_apply] <;> ring

/-- Unique `Rigid2D` mapping a positively oriented segment `(a₁, b₁)` to `(a₂, b₂)` of equal length. -/
theorem exists_rigid_of_dist_eq {a₁ b₁ a₂ b₂ : E2}
    (hdist : dist a₁ b₁ = dist a₂ b₂) (hpos : 0 < dist a₁ b₁) :
    ∃ Φ : Rigid2D, Φ.apply a₁ = a₂ ∧ Φ.apply b₁ = b₂ := by
  set L := dist a₁ b₁
  have hLne : L ≠ 0 := hpos.ne'
  set u1x := (b₁ 0 - a₁ 0) / L
  set u1y := (b₁ 1 - a₁ 1) / L
  set u2x := (b₂ 0 - a₂ 0) / L
  set u2y := (b₂ 1 - a₂ 1) / L
  have h1 : u1x ^ 2 + u1y ^ 2 = 1 := by
    have hd : (b₁ 0 - a₁ 0) ^ 2 + (b₁ 1 - a₁ 1) ^ 2 = L ^ 2 := by
      dsimp only [L]; rw [dist_comm, e2_dist_sq]
    dsimp only [u1x, u1y]; field_simp [hLne]; exact hd
  have h2 : u2x ^ 2 + u2y ^ 2 = 1 := by
    have hd : (b₂ 0 - a₂ 0) ^ 2 + (b₂ 1 - a₂ 1) ^ 2 = L ^ 2 := by
      rw [hdist, dist_comm, e2_dist_sq]
    dsimp only [u2x, u2y]; field_simp [hLne]; exact hd
  set c := u1x * u2x + u1y * u2y
  set s := u1x * u2y - u1y * u2x
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]
    calc (u1x * u2x + u1y * u2y) ^ 2 + (u1x * u2y - u1y * u2x) ^ 2
        = (u1x ^ 2 + u1y ^ 2) * (u2x ^ 2 + u2y ^ 2) := by ring
      _ = 1 := by rw [h1, h2, mul_one]
  have hc_le : |c| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg s]
  set θ := if 0 ≤ s then Real.arccos c else -Real.arccos c
  have hcosθ : Real.cos θ = c := by
    dsimp only [θ]
    split_ifs
    · exact Real.cos_arccos (abs_le.mp hc_le).1 (abs_le.mp hc_le).2
    · rw [Real.cos_neg]; exact Real.cos_arccos (abs_le.mp hc_le).1 (abs_le.mp hc_le).2
  have hsinθ : Real.sin θ = s := by
    have hsin_acos : Real.sin (Real.arccos c) = Real.sqrt (1 - c ^ 2) := Real.sin_arccos c
    have h1mc : 1 - c ^ 2 = s ^ 2 := by linarith
    dsimp only [θ]
    split_ifs with hs
    · rw [hsin_acos, h1mc, Real.sqrt_sq hs]
    · rw [Real.sin_neg, hsin_acos, h1mc, Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge hs), neg_neg]
  refine ⟨⟨θ, a₂ - rot2 θ a₁⟩, by simp [Rigid2D.apply], ?_⟩
  apply e2_ext
  · change (rot2 θ b₁ + (a₂ - rot2 θ a₁)) 0 = b₂ 0
    have hstep : (rot2 θ b₁ + (a₂ - rot2 θ a₁)) 0 = a₂ 0 + (rot2 θ (b₁ - a₁)) 0 := by
      rw [rot2_sub_vec]; simp; ring
    rw [hstep]
    simp only [rot2, mkE2_apply_zero, PiLp.sub_apply, hcosθ, hsinθ]
    have hb1 : b₁ 0 - a₁ 0 = L * u1x := by dsimp only [u1x]; field_simp [hLne]
    have hb2 : b₁ 1 - a₁ 1 = L * u1y := by dsimp only [u1y]; field_simp [hLne]
    have hb3 : b₂ 0 - a₂ 0 = L * u2x := by dsimp only [u2x]; field_simp [hLne]
    rw [hb1, hb2]
    have halg : c * (L * u1x) - s * (L * u1y) = L * u2x := by
      dsimp only [c, s]
      calc (u1x * u2x + u1y * u2y) * (L * u1x) - (u1x * u2y - u1y * u2x) * (L * u1y)
          = L * u2x * (u1x ^ 2 + u1y ^ 2) := by ring
        _ = L * u2x := by rw [h1, mul_one]
    linarith
  · change (rot2 θ b₁ + (a₂ - rot2 θ a₁)) 1 = b₂ 1
    have hstep : (rot2 θ b₁ + (a₂ - rot2 θ a₁)) 1 = a₂ 1 + (rot2 θ (b₁ - a₁)) 1 := by
      rw [rot2_sub_vec]; simp; ring
    rw [hstep]
    simp only [rot2, mkE2_apply_one, PiLp.sub_apply, hcosθ, hsinθ]
    have hb1 : b₁ 0 - a₁ 0 = L * u1x := by dsimp only [u1x]; field_simp [hLne]
    have hb2 : b₁ 1 - a₁ 1 = L * u1y := by dsimp only [u1y]; field_simp [hLne]
    have hb3 : b₂ 1 - a₂ 1 = L * u2y := by dsimp only [u2y]; field_simp [hLne]
    rw [hb1, hb2]
    have halg : s * (L * u1x) + c * (L * u1y) = L * u2y := by
      dsimp only [c, s]
      calc (u1x * u2y - u1y * u2x) * (L * u1x) + (u1x * u2x + u1y * u2y) * (L * u1y)
          = L * u2y * (u1x ^ 2 + u1y ^ 2) := by ring
        _ = L * u2y := by rw [h1, mul_one]
    linarith

/-- Two `Rigid2D` motions that agree on two distinct points agree everywhere! -/
theorem rigid_eq_of_apply_eq_two {Φ₁ Φ₂ : Rigid2D} {a b : E2}
    (hab : a ≠ b) (ha : Φ₁.apply a = Φ₂.apply a) (hb : Φ₁.apply b = Φ₂.apply b) :
    ∀ p : E2, Φ₁.apply p = Φ₂.apply p := by
  have hd : Φ₁.apply b - Φ₁.apply a = Φ₂.apply b - Φ₂.apply a := by rw [ha, hb]
  rw [Φ₁.apply_sub, Φ₂.apply_sub] at hd
  set v := b - a
  have hv0 : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
    intro h0
    apply hab
    apply e2_ext
    · have : v 0 = 0 := by nlinarith
      dsimp only [v] at this; simp only [PiLp.sub_apply] at this; linarith
    · have : v 1 = 0 := by nlinarith
      dsimp only [v] at this; simp only [PiLp.sub_apply] at this; linarith
  have h0 : (rot2 Φ₁.θ v) 0 = (rot2 Φ₂.θ v) 0 := congrArg (fun u => u 0) hd
  have h1 : (rot2 Φ₁.θ v) 1 = (rot2 Φ₂.θ v) 1 := congrArg (fun u => u 1) hd
  simp only [rot2, mkE2_apply_zero, mkE2_apply_one] at h0 h1
  have hcos : Real.cos Φ₁.θ = Real.cos Φ₂.θ := by
    have hlin : (Real.cos Φ₁.θ - Real.cos Φ₂.θ) * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
      calc (Real.cos Φ₁.θ - Real.cos Φ₂.θ) * (v 0 ^ 2 + v 1 ^ 2)
          = v 0 * ((Real.cos Φ₁.θ * v 0 - Real.sin Φ₁.θ * v 1) -
                   (Real.cos Φ₂.θ * v 0 - Real.sin Φ₂.θ * v 1)) +
            v 1 * ((Real.sin Φ₁.θ * v 0 + Real.cos Φ₁.θ * v 1) -
                   (Real.sin Φ₂.θ * v 0 + Real.cos Φ₂.θ * v 1)) := by ring
        _ = 0 := by rw [h0, h1]; ring
    rcases mul_eq_zero.mp hlin with hc | hvn
    · linarith
    · exact absurd hvn hv0
  have hsin : Real.sin Φ₁.θ = Real.sin Φ₂.θ := by
    have hlin : (Real.sin Φ₁.θ - Real.sin Φ₂.θ) * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
      calc (Real.sin Φ₁.θ - Real.sin Φ₂.θ) * (v 0 ^ 2 + v 1 ^ 2)
          = v 0 * ((Real.sin Φ₁.θ * v 0 + Real.cos Φ₁.θ * v 1) -
                   (Real.sin Φ₂.θ * v 0 + Real.cos Φ₂.θ * v 1)) -
            v 1 * ((Real.cos Φ₁.θ * v 0 - Real.sin Φ₁.θ * v 1) -
                   (Real.cos Φ₂.θ * v 0 - Real.sin Φ₂.θ * v 1)) := by ring
        _ = 0 := by rw [h0, h1]; ring
    rcases mul_eq_zero.mp hlin with hs | hvn
    · linarith
    · exact absurd hvn hv0
  have hrot : ∀ u : E2, rot2 Φ₁.θ u = rot2 Φ₂.θ u := by
    intro u; apply e2_ext <;> simp [rot2, hcos, hsin]
  have ht : Φ₁.t = Φ₂.t := by
    simp only [Rigid2D.apply, hrot] at ha
    exact add_left_cancel ha
  intro p
  simp only [Rigid2D.apply, hrot, ht]

/-- Existence of a `Rigid2D` carrying one positively oriented placement of a 3D triangle
to another positively oriented placement of the same 3D triangle. -/
theorem exists_rigid_between_triangles
    {Qa Qb Qc : E3} {a₁ b₁ c₁ a₂ b₂ c₂ : E2}
    (hL : 0 < dist Qa Qb)
    (hab1 : dist a₁ b₁ = dist Qa Qb) (hac1 : dist a₁ c₁ = dist Qa Qc) (hbc1 : dist b₁ c₁ = dist Qb Qc)
    (hab2 : dist a₂ b₂ = dist Qa Qb) (hac2 : dist a₂ c₂ = dist Qa Qc) (hbc2 : dist b₂ c₂ = dist Qb Qc)
    (hd1 : 0 < det2 a₁ b₁ c₁) (hd2 : 0 < det2 a₂ b₂ c₂) :
    ∃ Φ : Rigid2D, Φ.apply a₁ = a₂ ∧ Φ.apply b₁ = b₂ ∧ Φ.apply c₁ = c₂ := by
  obtain ⟨Φ, ha, hb⟩ := exists_rigid_of_dist_eq (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
    (hab1.trans hab2.symm) (by rw [hab1]; exact hL)
  refine ⟨Φ, ha, hb, ?_⟩
  have hc1 : c₁ = placeThird2D Qa Qb Qc a₁ b₁ :=
    eq_placeThird2D_of_dist_of_det2_pos hab1 hL hac1 hbc1 hd1
  have hc2 : c₂ = placeThird2D Qa Qb Qc a₂ b₂ :=
    eq_placeThird2D_of_dist_of_det2_pos hab2 hL hac2 hbc2 hd2
  rw [hc1, hc2, rigid_placeThird2D, ha, hb]

/-! ## Triangle Interior and Overlap Criteria -/

/-- Exact barycentric criterion for strict interior membership in a positively oriented 2D triangle. -/
theorem mem_interior_convexHull_triangle
    {A B C P : E2}
    (hABC : 0 < det2 A B C)
    (h1 : 0 < det2 A B P) (h2 : 0 < det2 B C P) (h3 : 0 < det2 C A P) :
    P ∈ interior (convexHull ℝ ({A, B, C} : Set E2)) := by
  set D := det2 A B C
  have hDne : D ≠ 0 := hABC.ne'
  set U : Set E2 := {Q | 0 < det2 A B Q ∧ 0 < det2 B C Q ∧ 0 < det2 C A Q}
  have hcont_det : ∀ X Y : E2, Continuous (fun Q : E2 => det2 X Y Q) := by
    intro X Y
    unfold det2
    have h0 : Continuous (fun Q : E2 => Q 0) := PiLp.continuous_apply 2 _ 0
    have h1 : Continuous (fun Q : E2 => Q 1) := PiLp.continuous_apply 2 _ 1
    fun_prop
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (hcont_det A B)).inter
      ((isOpen_lt continuous_const (hcont_det B C)).inter
       (isOpen_lt continuous_const (hcont_det C A)))
  have hU_sub : U ⊆ convexHull ℝ ({A, B, C} : Set E2) := by
    intro Q hQ
    set lA := det2 B C Q / D
    set lB := det2 C A Q / D
    set lC := det2 A B Q / D
    have hlA : 0 ≤ lA := div_nonneg hQ.2.1.le hABC.le
    have hlB : 0 ≤ lB := div_nonneg hQ.2.2.le hABC.le
    have hlC : 0 ≤ lC := div_nonneg hQ.1.le hABC.le
    have hsum : lA + lB + lC = 1 := by
      dsimp only [lA, lB, lC]
      rw [← add_div, ← add_div, div_eq_one_iff_eq hDne]
      dsimp only [D]; unfold det2; ring
    have hcomb : lA • A + lB • B + lC • C = Q := by
      apply e2_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp only [lA, lB, lC]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
            ← add_div, ← add_div, div_eq_iff hDne]
        dsimp only [D]; unfold det2; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp only [lA, lB, lC]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
            ← add_div, ← add_div, div_eq_iff hDne]
        dsimp only [D]; unfold det2; ring
    have hconv := convex_convexHull ℝ ({A, B, C} : Set E2)
    have hA : A ∈ convexHull ℝ ({A, B, C} : Set E2) := subset_convexHull _ _ (by simp)
    have hB : B ∈ convexHull ℝ ({A, B, C} : Set E2) := subset_convexHull _ _ (by simp)
    have hC : C ∈ convexHull ℝ ({A, B, C} : Set E2) := subset_convexHull _ _ (by simp)
    rw [← hcomb]
    rcases eq_or_lt_of_le (add_nonneg hlA hlB) with h0 | hpos
    · have hA0 : lA = 0 := by linarith
      have hB0 : lB = 0 := by linarith
      have hC1 : lC = 1 := by linarith
      simpa [hA0, hB0, hC1] using hC
    · set s := lA + lB
      have hsne : s ≠ 0 := hpos.ne'
      have hs_eq : lA / s + lB / s = 1 := by
        rw [← add_div, div_self hsne]
      have hAB : (lA / s) • A + (lB / s) • B ∈ convexHull ℝ ({A, B, C} : Set E2) :=
        hconv hA hB (div_nonneg hlA hpos.le) (div_nonneg hlB hpos.le) hs_eq
      have hfinal := hconv hAB hC hpos.le hlC (by linarith)
      have heq : s • ((lA / s) • A + (lB / s) • B) + lC • C = lA • A + lB • B + lC • C := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hsne, mul_div_cancel₀ _ hsne]
      rwa [heq] at hfinal
  exact interior_maximal hU_sub hU_open ⟨h1, h2, h3⟩

/-- If a convex combination `P = (1 - t - s) • A' + t • B' + s • C'` (`0 ≤ t, 0 ≤ s, t + s ≤ 1`)
of a non-degenerate triangle `(A', B', C')` lies strictly inside `interior (convexHull {A, B, C})`,
then the two open triangle interiors intersect! -/
theorem nonempty_inter_interior_of_convex_pt
    {A B C A' B' C' : E2} {t₀ s₀ : ℝ}
    (hABC : 0 < det2 A B C) (hABC' : 0 < det2 A' B' C')
    (ht0 : 0 ≤ t₀) (hs0 : 0 ≤ s₀) (hts : t₀ + s₀ ≤ 1)
    (h1 : 0 < det2 A B ((1 - t₀ - s₀) • A' + t₀ • B' + s₀ • C'))
    (h2 : 0 < det2 B C ((1 - t₀ - s₀) • A' + t₀ • B' + s₀ • C'))
    (h3 : 0 < det2 C A ((1 - t₀ - s₀) • A' + t₀ • B' + s₀ • C')) :
    (interior (convexHull ℝ ({A, B, C} : Set E2)) ∩
     interior (convexHull ℝ ({A', B', C'} : Set E2))).Nonempty := by
  set P₀ := (1 - t₀ - s₀) • A' + t₀ • B' + s₀ • C'
  set G := ((1 : ℝ) / 3) • A' + ((1 : ℝ) / 3) • B' + ((1 : ℝ) / 3) • C'
  have hdet_lin : ∀ X Y : E2, ∀ ε : ℝ,
      det2 X Y ((1 - ε) • P₀ + ε • G) = (1 - ε) * det2 X Y P₀ + ε * det2 X Y G := by
    intro X Y ε
    unfold det2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  set m := min (det2 A B P₀) (min (det2 B C P₀) (det2 C A P₀))
  have hm : 0 < m := lt_min h1 (lt_min h2 h3)
  set M := |det2 A B G - det2 A B P₀| + |det2 B C G - det2 B C P₀| +
           |det2 C A G - det2 C A P₀| + 1
  have hM : 0 < M := by positivity
  set ε := min ((1 : ℝ) / 2) (m / (2 * M))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hm (by positivity))
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_bound : ε * M ≤ m / 2 := by
    have hle : ε ≤ m / (2 * M) := min_le_right _ _
    calc ε * M ≤ (m / (2 * M)) * M := mul_le_mul_of_nonneg_right hle hM.le
      _ = m / 2 := by field_simp [hM.ne']
  set P := (1 - ε) • P₀ + ε • G
  refine ⟨P, ?_, ?_⟩
  · apply mem_interior_convexHull_triangle hABC
    · rw [hdet_lin A B ε]
      have hdiff : (1 - ε) * det2 A B P₀ + ε * det2 A B G = det2 A B P₀ + ε * (det2 A B G - det2 A B P₀) := by ring
      rw [hdiff]
      have hge : m ≤ det2 A B P₀ := min_le_left _ _
      have habs : -(ε * M) ≤ ε * (det2 A B G - det2 A B P₀) := by
        have hle : |det2 A B G - det2 A B P₀| ≤ M := by
          dsimp only [M]; linarith [abs_nonneg (det2 B C G - det2 B C P₀), abs_nonneg (det2 C A G - det2 C A P₀)]
        nlinarith [neg_abs_le (det2 A B G - det2 A B P₀)]
      linarith
    · rw [hdet_lin B C ε]
      have hdiff : (1 - ε) * det2 B C P₀ + ε * det2 B C G = det2 B C P₀ + ε * (det2 B C G - det2 B C P₀) := by ring
      rw [hdiff]
      have hge : m ≤ det2 B C P₀ := le_trans (min_le_right _ _) (min_le_left _ _)
      have habs : -(ε * M) ≤ ε * (det2 B C G - det2 B C P₀) := by
        have hle : |det2 B C G - det2 B C P₀| ≤ M := by
          dsimp only [M]; linarith [abs_nonneg (det2 A B G - det2 A B P₀), abs_nonneg (det2 C A G - det2 C A P₀)]
        nlinarith [neg_abs_le (det2 B C G - det2 B C P₀)]
      linarith
    · rw [hdet_lin C A ε]
      have hdiff : (1 - ε) * det2 C A P₀ + ε * det2 C A G = det2 C A P₀ + ε * (det2 C A G - det2 C A P₀) := by ring
      rw [hdiff]
      have hge : m ≤ det2 C A P₀ := le_trans (min_le_right _ _) (min_le_right _ _)
      have habs : -(ε * M) ≤ ε * (det2 C A G - det2 C A P₀) := by
        have hle : |det2 C A G - det2 C A P₀| ≤ M := by
          dsimp only [M]; linarith [abs_nonneg (det2 A B G - det2 A B P₀), abs_nonneg (det2 B C G - det2 B C P₀)]
        nlinarith [neg_abs_le (det2 C A G - det2 C A P₀)]
      linarith
  · set t' := (1 - ε) * t₀ + ε / 3
    set s' := (1 - ε) * s₀ + ε / 3
    have hP_eq : P = (1 - t' - s') • A' + t' • B' + s' • C' := by
      dsimp only [P, P₀, G, t', s']
      apply e2_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
    have ht' : 0 < t' := by dsimp only [t']; nlinarith
    have hs' : 0 < s' := by dsimp only [s']; nlinarith
    have hts' : 0 < 1 - t' - s' := by dsimp only [t', s']; nlinarith
    rw [hP_eq]
    apply mem_interior_convexHull_triangle hABC'
    · have : det2 A' B' ((1 - t' - s') • A' + t' • B' + s' • C') = s' * det2 A' B' C' := by
        unfold det2; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this]; positivity
    · have : det2 B' C' ((1 - t' - s') • A' + t' • B' + s' • C') = (1 - t' - s') * det2 A' B' C' := by
        unfold det2; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this]; positivity
    · have : det2 C' A' ((1 - t' - s') • A' + t' • B' + s' • C') = t' * det2 A' B' C' := by
        unfold det2; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this]; positivity

/-- Helper rewriting `tile φ {u, v, w}` as `convexHull ℝ {φ T u, φ T v, φ T w}`. -/
theorem tile_triple (φ : Finset E3 → E3 → E2) (T : Finset E3) (u v w : E3)
    (hT : T = {u, v, w}) :
    tile φ T = convexHull ℝ ({φ T u, φ T v, φ T w} : Set E2) := by
  unfold tile
  rw [hT]
  congr 1
  ext y
  simp

/-! ## Hinge Uniqueness Lemma & Normalization of Developments -/

/-- **Same-Side Fold-Back Overlap Lemma:**
If two distinct faces `f = {u, v, w}` and `g = {v, u, w'}` in `F` share hinged edge `(u, v)`
and land on the SAME side of line `φ f u → φ f v` (both `det2 > 0` or both `det2 < 0`),
then `Overlaps F φ` holds immediately! -/
theorem overlaps_of_hinged_same_side
    {F : Finset (Finset E3)} {φ : Finset E3 → E3 → E2}
    {f g : Finset E3} {u v w w' : E3}
    (hf : f ∈ F) (hg : g ∈ F) (hfg : f ≠ g)
    (hf_eq : f = {u, v, w}) (hg_eq : g = {v, u, w'})
    (hu : φ f u = φ g u) (hv : φ f v = φ g v)
    (hsame : 0 < det2 (φ f u) (φ f v) (φ f w) * det2 (φ f u) (φ f v) (φ g w')) :
    Overlaps F φ := by
  set A := φ f u
  set B := φ f v
  set C := φ f w
  set C' := φ g w'
  have htile_f : tile φ f = convexHull ℝ ({A, B, C} : Set E2) := tile_triple φ f u v w hf_eq
  have htile_g : tile φ g = convexHull ℝ ({A, B, C'} : Set E2) := by
    have hgu : g = {u, v, w'} := by
      rw [hg_eq]; ext z; simp [or_left_comm]
    rw [tile_triple φ g u v w' hgu, ← hu, ← hv]
  suffices hpos_case : ∀ (X Y Z Z' : E2),
      0 < det2 X Y Z → 0 < det2 X Y Z' →
      (interior (convexHull ℝ ({X, Y, Z} : Set E2)) ∩
       interior (convexHull ℝ ({X, Y, Z'} : Set E2))).Nonempty by
    refine ⟨f, hf, g, hg, hfg, ?_⟩
    rw [htile_f, htile_g]
    rcases mul_pos_iff.mp hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hpos_case A B C C' h1 h2
    · have hswap1 : ({A, B, C} : Set E2) = {B, A, C} := by ext z; simp [or_left_comm]
      have hswap2 : ({A, B, C'} : Set E2) = {B, A, C'} := by ext z; simp [or_left_comm]
      rw [hswap1, hswap2]
      exact hpos_case B A C C' (by rw [det2_swap]; linarith) (by rw [det2_swap]; linarith)
  intro X Y Z Z' hZ hZ'
  set M := ((1 : ℝ) / 2) • X + ((1 : ℝ) / 2) • Y
  set n := mkE2 (-(Y 1 - X 1)) (Y 0 - X 0)
  have hXY_sq : 0 < (Y 0 - X 0) ^ 2 + (Y 1 - X 1) ^ 2 := by
    by_contra h0
    push Not at h0
    have h0' : Y 0 - X 0 = 0 := by nlinarith
    have h1' : Y 1 - X 1 = 0 := by nlinarith
    have : det2 X Y Z = 0 := by unfold det2; rw [h0', h1']; ring
    linarith
  have hdet_n : ∀ ε : ℝ, det2 X Y (M + ε • n) = ε * ((Y 0 - X 0) ^ 2 + (Y 1 - X 1) ^ 2) := by
    intro ε; unfold det2; dsimp only [M, n]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkE2_apply_zero, mkE2_apply_one]; ring
  have hdet_YZ : ∀ W : E2, ∀ ε : ℝ,
      det2 Y W (M + ε • n) = (1 / 2) * det2 X Y W + ε * ((W 0 - Y 0) * (Y 0 - X 0) + (W 1 - Y 1) * (Y 1 - X 1)) := by
    intro W ε; unfold det2; dsimp only [M, n]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkE2_apply_zero, mkE2_apply_one]; ring
  have hdet_ZX : ∀ W : E2, ∀ ε : ℝ,
      det2 W X (M + ε • n) = (1 / 2) * det2 X Y W + ε * ((X 0 - W 0) * (Y 0 - X 0) + (X 1 - W 1) * (Y 1 - X 1)) := by
    intro W ε; unfold det2; dsimp only [M, n]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkE2_apply_zero, mkE2_apply_one]; ring
  set dmin := min (det2 X Y Z) (det2 X Y Z')
  have hdmin : 0 < dmin := lt_min hZ hZ'
  set c1 := |(Z 0 - Y 0) * (Y 0 - X 0) + (Z 1 - Y 1) * (Y 1 - X 1)|
  set c2 := |(X 0 - Z 0) * (Y 0 - X 0) + (X 1 - Z 1) * (Y 1 - X 1)|
  set c3 := |(Z' 0 - Y 0) * (Y 0 - X 0) + (Z' 1 - Y 1) * (Y 1 - X 1)|
  set c4 := |(X 0 - Z' 0) * (Y 0 - X 0) + (X 1 - Z' 1) * (Y 1 - X 1)|
  have hc10 : 0 ≤ c1 := abs_nonneg _
  have hc20 : 0 ≤ c2 := abs_nonneg _
  have hc30 : 0 ≤ c3 := abs_nonneg _
  have hc40 : 0 ≤ c4 := abs_nonneg _
  set K := c1 + c2 + c3 + c4 + 1
  have hK : 0 < K := by positivity
  set ε := dmin / (4 * K)
  have hε : 0 < ε := div_pos hdmin (by positivity)
  have hεK : ε * K = dmin / 4 := by dsimp only [ε]; field_simp [hK.ne']
  refine ⟨M + ε • n, ?_, ?_⟩
  · apply mem_interior_convexHull_triangle hZ
    · rw [hdet_n]; positivity
    · rw [hdet_YZ Z ε]
      have hc : c1 ≤ K := by linarith
      have h1 : -(ε * c1) ≤ ε * ((Z 0 - Y 0) * (Y 0 - X 0) + (Z 1 - Y 1) * (Y 1 - X 1)) := by
        nlinarith [neg_abs_le ((Z 0 - Y 0) * (Y 0 - X 0) + (Z 1 - Y 1) * (Y 1 - X 1))]
      nlinarith [min_le_left (det2 X Y Z) (det2 X Y Z')]
    · rw [hdet_ZX Z ε]
      have hc : c2 ≤ K := by linarith
      have h1 : -(ε * c2) ≤ ε * ((X 0 - Z 0) * (Y 0 - X 0) + (X 1 - Z 1) * (Y 1 - X 1)) := by
        nlinarith [neg_abs_le ((X 0 - Z 0) * (Y 0 - X 0) + (X 1 - Z 1) * (Y 1 - X 1))]
      nlinarith [min_le_left (det2 X Y Z) (det2 X Y Z')]
  · apply mem_interior_convexHull_triangle hZ'
    · rw [hdet_n]; positivity
    · rw [hdet_YZ Z' ε]
      have hc : c3 ≤ K := by linarith
      have h1 : -(ε * c3) ≤ ε * ((Z' 0 - Y 0) * (Y 0 - X 0) + (Z' 1 - Y 1) * (Y 1 - X 1)) := by
        nlinarith [neg_abs_le ((Z' 0 - Y 0) * (Y 0 - X 0) + (Z' 1 - Y 1) * (Y 1 - X 1))]
      nlinarith [min_le_right (det2 X Y Z) (det2 X Y Z')]
    · rw [hdet_ZX Z' ε]
      have hc : c4 ≤ K := by linarith
      have h1 : -(ε * c4) ≤ ε * ((X 0 - Z' 0) * (Y 0 - X 0) + (X 1 - Z' 1) * (Y 1 - X 1)) := by
        nlinarith [neg_abs_le ((X 0 - Z' 0) * (Y 0 - X 0) + (X 1 - Z' 1) * (Y 1 - X 1))]
      nlinarith [min_le_right (det2 X Y Z) (det2 X Y Z')]

/-- **Hinge Uniqueness Lemma:**
Assuming `IsDevelopment F φ` and `¬ Overlaps F φ`, across any hinged shared edge `(u, v)`
between oppositely oriented non-degenerate faces `f = {u, v, w}` and `g = {v, u, w'}`,
positive orientation of `f` (`det2 (φ f u) (φ f v) (φ f w) > 0`) forces positive orientation
of `g` (`det2 (φ g v) (φ g u) (φ g w') > 0`) AND uniquely determines `φ g w' = placeThird2D v u w' (φ f v) (φ f u)`! -/
theorem hinge_unfold_unique
    {F : Finset (Finset E3)} {φ : Finset E3 → E3 → E2}
    (hdev : IsDevelopment F φ) (hno : ¬ Overlaps F φ)
    {f g : Finset E3} {u v w w' : E3}
    (hf : f ∈ F) (hg : g ∈ F) (hfg : f ≠ g)
    (hf_eq : f = {u, v, w}) (hg_eq : g = {v, u, w'})
    (hu : φ f u = φ g u) (hv : φ f v = φ g v)
    (hL : 0 < dist v u) (hh' : 0 < triHeight3D v u w')
    (hf_pos : 0 < det2 (φ f u) (φ f v) (φ f w)) :
    0 < det2 (φ g v) (φ g u) (φ g w') ∧
    φ g w' = placeThird2D v u w' (φ f v) (φ f u) := by
  have hgu : u ∈ g := by rw [hg_eq]; simp
  have hgv : v ∈ g := by rw [hg_eq]; simp
  have hgw' : w' ∈ g := by rw [hg_eq]; simp
  have hab : dist (φ g v) (φ g u) = dist v u := hdev g hg v hgv u hgu
  have hac : dist (φ g v) (φ g w') = dist v w' := hdev g hg v hgv w' hgw'
  have hbc : dist (φ g u) (φ g w') = dist u w' := hdev g hg u hgu w' hgw'
  have hdet_ne : det2 (φ g v) (φ g u) (φ g w') ≠ 0 := by
    intro hzero
    set L := dist v u
    have hLne : L ≠ 0 := hL.ne'
    set ux := (φ g u 0 - φ g v 0) / L
    set uy := (φ g u 1 - φ g v 1) / L
    have hu_norm : ux ^ 2 + uy ^ 2 = 1 := by
      have hd : (φ g u 0 - φ g v 0) ^ 2 + (φ g u 1 - φ g v 1) ^ 2 = L ^ 2 := by
        rw [← hab, dist_comm, e2_dist_sq]
      dsimp only [ux, uy]; field_simp [hLne]; exact hd
    set dx := φ g w' 0 - φ g v 0
    set dy := φ g w' 1 - φ g v 1
    set α := dx * ux + dy * uy
    set β := -dx * uy + dy * ux
    have hβ0 : β = 0 := by
      have hdet_eq : det2 (φ g v) (φ g u) (φ g w') = L * β := by
        unfold det2; dsimp only [β, ux, uy, dx, dy]; field_simp [hLne]; ring
      nlinarith
    have hα_sq : α ^ 2 = ‖w' - v‖ ^ 2 := by
      have h1 : α ^ 2 + β ^ 2 = (dx ^ 2 + dy ^ 2) * (ux ^ 2 + uy ^ 2) := by
        dsimp only [α, β]; ring
      have h2 : dx ^ 2 + dy ^ 2 = dist (φ g v) (φ g w') ^ 2 := by
        rw [dist_comm, e2_dist_sq]
      rw [hβ0, zero_pow (by norm_num), add_zero, hu_norm, mul_one, h2, hac, dist_comm, dist_eq_norm] at h1
      exact h1
    have hnorm_bc : (α - L) ^ 2 = ‖w' - u‖ ^ 2 := by
      have hdx : dx = α * ux := by
        calc dx = dx * (ux ^ 2 + uy ^ 2) := by rw [hu_norm, mul_one]
          _ = α * ux - β * uy := by dsimp only [α, β]; ring
          _ = α * ux := by rw [hβ0]; ring
      have hdy : dy = α * uy := by
        calc dy = dy * (ux ^ 2 + uy ^ 2) := by rw [hu_norm, mul_one]
          _ = α * uy + β * ux := by dsimp only [α, β]; ring
          _ = α * uy := by rw [hβ0]; ring
      have h1 : dist (φ g u) (φ g w') ^ 2 = (φ g w' 0 - φ g u 0) ^ 2 + (φ g w' 1 - φ g u 1) ^ 2 := by
        rw [dist_comm, e2_dist_sq]
      have h2 : dist u w' = ‖w' - u‖ := by rw [dist_comm, dist_eq_norm]
      have hp0 : φ g w' 0 - φ g u 0 = (α - L) * ux := by
        have : φ g u 0 - φ g v 0 = L * ux := by dsimp only [ux]; field_simp [hLne]
        dsimp only [dx] at hdx; linarith
      have hp1 : φ g w' 1 - φ g u 1 = (α - L) * uy := by
        have : φ g u 1 - φ g v 1 = L * uy := by dsimp only [uy]; field_simp [hLne]
        dsimp only [dy] at hdy; linarith
      rw [← h2, ← hbc, h1, hp0, hp1]
      symm
      calc ((α - L) * ux) ^ 2 + ((α - L) * uy) ^ 2 = (α - L) ^ 2 * (ux ^ 2 + uy ^ 2) := by ring
        _ = (α - L) ^ 2 := by rw [hu_norm, mul_one]
    have h3d : ‖w' - u‖ ^ 2 = ‖w' - v‖ ^ 2 - 2 * inner ℝ (w' - v) (u - v) + L ^ 2 := by
      have hsub : w' - u = (w' - v) - (u - v) := by abel
      rw [hsub, norm_sub_sq_real]
      have hL3 : ‖u - v‖ = L := by dsimp only [L]; rw [dist_comm, dist_eq_norm]
      rw [hL3]
    have hα_val : α = inner ℝ (w' - v) (u - v) / L := by
      have hlin : 2 * L * α = 2 * inner ℝ (w' - v) (u - v) := by linarith
      field_simp [hLne]; linarith
    have hrad : ‖w' - v‖ ^ 2 - (inner ℝ (w' - v) (u - v) / L) ^ 2 = 0 := by
      rw [← hα_val, hα_sq]; ring
    unfold triHeight3D at hh'
    dsimp only at hh'
    rw [hrad, Real.sqrt_zero] at hh'
    exact lt_irrefl 0 hh'
  have hg_pos : 0 < det2 (φ g v) (φ g u) (φ g w') := by
    rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
    · exfalso
      apply hno
      apply overlaps_of_hinged_same_side hf hg hfg hf_eq hg_eq hu hv
      have hswap : det2 (φ f u) (φ f v) (φ g w') = -det2 (φ g v) (φ g u) (φ g w') := by
        rw [hu, hv, det2_swap]
      rw [hswap]
      exact mul_pos hf_pos (neg_pos.mpr hneg)
    · exact hpos
  refine ⟨hg_pos, ?_⟩
  have hpl := eq_placeThird2D_of_dist_of_det2_pos hab hL hac hbc hg_pos
  rwa [← hu, ← hv] at hpl

/-- Post-composing a development `φ` with any 2D affine isometry equivalence `Ψ : E2 ≃ᵃⁱ[ℝ] E2`
preserves `IsDevelopment`, `Hinged`, and `Overlaps`. -/
theorem development_postcomp_affineIsometry
    {F : Finset (Finset E3)} {φ : Finset E3 → E3 → E2} (Ψ : E2 ≃ᵃⁱ[ℝ] E2) :
    (IsDevelopment F φ → IsDevelopment F (fun T q => Ψ (φ T q))) ∧
    (∀ T T', Hinged φ T T' ↔ Hinged (fun T q => Ψ (φ T q)) T T') ∧
    (Overlaps F φ ↔ Overlaps F (fun T q => Ψ (φ T q))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hdev T hT p hp q hq
    rw [Ψ.dist_map]
    exact hdev T hT p hp q hq
  · intro T T'
    constructor
    · rintro ⟨p, q, hpq, hpT, hqT, hpT', hqT', hpe, hqe⟩
      exact ⟨p, q, hpq, hpT, hqT, hpT', hqT', congrArg Ψ hpe, congrArg Ψ hqe⟩
    · rintro ⟨p, q, hpq, hpT, hqT, hpT', hqT', hpe, hqe⟩
      exact ⟨p, q, hpq, hpT, hqT, hpT', hqT', Ψ.injective hpe, Ψ.injective hqe⟩
  · have haff : ∀ (s : Set E2) (x : E2), x ∈ interior (convexHull ℝ s) ↔
        Ψ x ∈ interior (convexHull ℝ (Ψ '' s)) := by
      intro s x
      have himg : convexHull ℝ (Ψ '' s) = Ψ '' convexHull ℝ s :=
        (AffineMap.image_convexHull Ψ.toAffineMap s).symm
      have hint : interior (⇑Ψ '' convexHull ℝ s) = ⇑Ψ '' interior (convexHull ℝ s) :=
        (Ψ.toHomeomorph.image_interior (convexHull ℝ s)).symm
      rw [himg, hint]
      exact Ψ.injective.mem_set_image.symm
    have htile : ∀ T, tile (fun T q => Ψ (φ T q)) T = convexHull ℝ (Ψ '' (φ T '' (T : Set E3))) := by
      intro T; unfold tile; rw [Set.image_image]
    constructor
    · rintro ⟨T, hT, T', hT', hne, ⟨y, hy1, hy2⟩⟩
      refine ⟨T, hT, T', hT', hne, ⟨Ψ y, ?_, ?_⟩⟩
      · rw [htile]; exact (haff _ y).mp hy1
      · rw [htile]; exact (haff _ y).mp hy2
    · rintro ⟨T, hT, T', hT', hne, ⟨y, hy1, hy2⟩⟩
      refine ⟨T, hT, T', hT', hne, ⟨Ψ.symm y, ?_, ?_⟩⟩
      · rw [htile] at hy1; exact (haff _ (Ψ.symm y)).mpr (by simpa using hy1)
      · rw [htile] at hy2; exact (haff _ (Ψ.symm y)).mpr (by simpa using hy2)

/-- **Anchor Normalization Lemma:**
Given any development `φ` of `F` and a non-degenerate anchor face `fR = {p, x, wR} ∈ F`,
there exists a normalized development `φ'` (obtained by post-composing with a 2D affine isometry)
with the exact same `Hinged` and `Overlaps` properties such that:
- `φ' fR x = (0, 0)`,
- `φ' fR p = (dist p x, 0)`,
- `φ' fR wR = placeThird2D p x wR (mkE2 (dist p x) 0) (mkE2 0 0)`,
- `det2 (φ' fR p) (φ' fR x) (φ' fR wR) > 0`! -/
theorem exists_normalized_development
    {F : Finset (Finset E3)} {φ : Finset E3 → E3 → E2}
    (hdev : IsDevelopment F φ)
    {fR : Finset E3} {p x wR : E3}
    (hfR : fR ∈ F) (hfR_eq : fR = {p, x, wR})
    (hL : 0 < dist p x) (hh : 0 < triHeight3D p x wR) :
    ∃ φ' : Finset E3 → E3 → E2,
      IsDevelopment F φ' ∧
      (∀ T T', Hinged φ T T' ↔ Hinged φ' T T') ∧
      (Overlaps F φ ↔ Overlaps F φ') ∧
      φ' fR x = mkE2 0 0 ∧
      φ' fR p = mkE2 (dist p x) 0 ∧
      φ' fR wR = placeThird2D p x wR (mkE2 (dist p x) 0) (mkE2 0 0) ∧
      0 < det2 (φ' fR p) (φ' fR x) (φ' fR wR) := by
  have hp : p ∈ fR := by rw [hfR_eq]; simp
  have hx : x ∈ fR := by rw [hfR_eq]; simp
  have hw : wR ∈ fR := by rw [hfR_eq]; simp
  have hdist_px : dist (φ fR p) (φ fR x) = dist p x := hdev fR hfR p hp x hx
  have hdist_std : dist (mkE2 (dist p x) 0) (mkE2 0 0) = dist p x := by
    have hsq : dist (mkE2 (dist p x) 0) (mkE2 0 0) ^ 2 = dist p x ^ 2 := by
      rw [e2_dist_sq]; simp
    nlinarith [dist_nonneg (x := mkE2 (dist p x) 0) (y := mkE2 0 0)]
  obtain ⟨Φ, hΦp, hΦx⟩ := exists_rigid_of_dist_eq
    (a₁ := φ fR p) (b₁ := φ fR x) (a₂ := mkE2 (dist p x) 0) (b₂ := mkE2 0 0)
    (by rw [hdist_px, hdist_std]) (by rw [hdist_px]; exact hL)
  set φ1 : Finset E3 → E3 → E2 := fun T q => Φ.toAffineIsometryEquiv (φ T q)
  have h1 := development_postcomp_affineIsometry (F := F) (φ := φ) Φ.toAffineIsometryEquiv
  have hdev1 : IsDevelopment F φ1 := h1.1 hdev
  have hp1 : φ1 fR p = mkE2 (dist p x) 0 := by simp [φ1, hΦp]
  have hx1 : φ1 fR x = mkE2 0 0 := by simp [φ1, hΦx]
  have hdet1_ne : det2 (φ1 fR p) (φ1 fR x) (φ1 fR wR) ≠ 0 := by
    intro h0
    have hy0 : φ1 fR wR 1 = 0 := by
      rw [hp1, hx1] at h0
      unfold det2 at h0
      simp only [mkE2_apply_zero, mkE2_apply_one] at h0
      nlinarith
    have hdx1 : dist (φ1 fR p) (φ1 fR wR) = dist p wR := hdev1 fR hfR p hp wR hw
    have hdx2 : dist (φ1 fR x) (φ1 fR wR) = dist x wR := hdev1 fR hfR x hx wR hw
    set cx := φ1 fR wR 0
    have hsq1 : (dist p x - cx) ^ 2 = ‖wR - p‖ ^ 2 := by
      have : dist (φ1 fR p) (φ1 fR wR) ^ 2 = (dist p x - cx) ^ 2 := by
        rw [e2_dist_sq, hp1, hy0]; simp [cx]
      rw [← this, hdx1, dist_comm, dist_eq_norm]
    have hsq2 : cx ^ 2 = ‖wR - x‖ ^ 2 := by
      have : dist (φ1 fR x) (φ1 fR wR) ^ 2 = cx ^ 2 := by
        rw [e2_dist_sq, hx1, hy0]; simp [cx]
      rw [← this, hdx2, dist_comm, dist_eq_norm]
    have h3d : ‖wR - x‖ ^ 2 = ‖wR - p‖ ^ 2 - 2 * inner ℝ (wR - p) (x - p) + dist p x ^ 2 := by
      have hsub : wR - x = (wR - p) - (x - p) := by abel
      rw [hsub, norm_sub_sq_real]
      have hL3 : ‖x - p‖ = dist p x := by rw [dist_comm, dist_eq_norm]
      rw [hL3]
    have hlin : dist p x - cx = inner ℝ (wR - p) (x - p) / dist p x := by
      have hLne : dist p x ≠ 0 := hL.ne'
      field_simp [hLne]; nlinarith
    have hrad : ‖wR - p‖ ^ 2 - (inner ℝ (wR - p) (x - p) / dist p x) ^ 2 = 0 := by
      rw [← hlin, hsq1]; ring
    unfold triHeight3D at hh
    dsimp only at hh
    rw [hrad, Real.sqrt_zero] at hh
    exact lt_irrefl 0 hh
  rcases lt_or_gt_of_ne hdet1_ne with hneg | hpos
  · set Ψ := Φ.toAffineIsometryEquiv.trans reflectXAffineIsometryEquiv
    set φ' : Finset E3 → E3 → E2 := fun T q => Ψ (φ T q)
    have h2 := development_postcomp_affineIsometry (F := F) (φ := φ) Ψ
    have hdev' : IsDevelopment F φ' := h2.1 hdev
    have hx' : φ' fR x = mkE2 0 0 := by
      change reflectX (φ1 fR x) = mkE2 0 0
      rw [hx1]; apply e2_ext <;> simp [reflectX]
    have hp' : φ' fR p = mkE2 (dist p x) 0 := by
      change reflectX (φ1 fR p) = mkE2 (dist p x) 0
      rw [hp1]; apply e2_ext <;> simp [reflectX]
    have hdet' : 0 < det2 (φ' fR p) (φ' fR x) (φ' fR wR) := by
      change 0 < det2 (reflectX (φ1 fR p)) (reflectX (φ1 fR x)) (reflectX (φ1 fR wR))
      rw [det2_reflectX]; linarith
    have hw' : φ' fR wR = placeThird2D p x wR (mkE2 (dist p x) 0) (mkE2 0 0) := by
      rw [← hp', ← hx']
      exact eq_placeThird2D_of_dist_of_det2_pos
        (hdev' fR hfR p hp x hx) hL (hdev' fR hfR p hp wR hw) (hdev' fR hfR x hx wR hw) hdet'
    exact ⟨φ', hdev', h2.2.1, h2.2.2, hx', hp', hw', hdet'⟩
  · have hw1 : φ1 fR wR = placeThird2D p x wR (mkE2 (dist p x) 0) (mkE2 0 0) := by
      rw [← hp1, ← hx1]
      exact eq_placeThird2D_of_dist_of_det2_pos
        (hdev1 fR hfR p hp x hx) hL (hdev1 fR hfR p hp wR hw) (hdev1 fR hfR x hx wR hw) hpos
    exact ⟨φ1, hdev1, h1.2.1, h1.2.2, hx1, hp1, hw1, hpos⟩

/-! ## Exact 2D Overlap Witness Criteria -/

/-- **Criterion 1 (Direct Edge Point Witness):**
Given `fR` at `((L, 0), (0, 0), (aR, -hR))` (`L > 0, hR > 0`) and `fL` at `Φ` applied to
`((0, 0), (L, 0), (aL, hL))` (`hL > 0`), with `Φ.t = (dx, -dp)` and `Φ.θ = θ`:
If for some `0 ≤ t₀, 0 ≤ s₀, t₀ + s₀ ≤ 1`, letting `u = t₀ * L + s₀ * aL`, `v = s₀ * hL`,
`x₀ = dx + u cos θ - v sin θ`, `y₀ = -dp + u sin θ + v cos θ`, we have:
- `y₀ < 0`,
- `0 < hR * x₀ + aR * y₀`,
- `0 < hR * (L - x₀) + (L - aR) * y₀`,
then **`Overlaps F φ`**! -/
theorem overlaps_of_edge_point_witness
    {F : Finset (Finset E3)} {φ : Finset E3 → E3 → E2}
    {fR fL : Finset E3} {p x wR wL : E3}
    (hfR : fR ∈ F) (hfL : fL ∈ F) (hne : fR ≠ fL)
    (hfR_eq : fR = {p, x, wR}) (hfL_eq : fL = {x, p, wL})
    {L aR hR aL hL θ dx dp : ℝ} (hLpos : 0 < L) (hhR : 0 < hR) (hhL : 0 < hL)
    (hpR : φ fR p = mkE2 L 0) (hxR : φ fR x = mkE2 0 0) (hwR : φ fR wR = mkE2 aR (-hR))
    (Φ : Rigid2D) (hθ : Φ.θ = θ) (hdx : Φ.t 0 = dx) (hdp : Φ.t 1 = -dp)
    (hxL : φ fL x = Φ.apply (mkE2 0 0)) (hpL : φ fL p = Φ.apply (mkE2 L 0))
    (hwL : φ fL wL = Φ.apply (mkE2 aL hL))
    {t₀ s₀ : ℝ} (ht0 : 0 ≤ t₀) (hs0 : 0 ≤ s₀) (hts : t₀ + s₀ ≤ 1)
    (hy : -dp + (t₀ * L + s₀ * aL) * Real.sin θ + (s₀ * hL) * Real.cos θ < 0)
    (hs1 : 0 < hR * (dx + (t₀ * L + s₀ * aL) * Real.cos θ - (s₀ * hL) * Real.sin θ) +
               aR * (-dp + (t₀ * L + s₀ * aL) * Real.sin θ + (s₀ * hL) * Real.cos θ))
    (hs2 : 0 < hR * (L - (dx + (t₀ * L + s₀ * aL) * Real.cos θ - (s₀ * hL) * Real.sin θ)) +
               (L - aR) * (-dp + (t₀ * L + s₀ * aL) * Real.sin θ + (s₀ * hL) * Real.cos θ)) :
    Overlaps F φ := by
  refine ⟨fR, hfR, fL, hfL, hne, ?_⟩
  rw [tile_triple φ fR p x wR hfR_eq, tile_triple φ fL x p wL hfL_eq]
  rw [hpR, hxR, hwR, hxL, hpL, hwL]
  have hdetR : 0 < det2 (mkE2 L 0) (mkE2 0 0) (mkE2 aR (-hR)) := by
    unfold det2; simp only [mkE2_apply_zero, mkE2_apply_one]; nlinarith
  have hdetL : 0 < det2 (Φ.apply (mkE2 0 0)) (Φ.apply (mkE2 L 0)) (Φ.apply (mkE2 aL hL)) := by
    rw [Φ.det2_apply]; unfold det2; simp only [mkE2_apply_zero, mkE2_apply_one]; nlinarith
  have hP_eq : (1 - t₀ - s₀) • Φ.apply (mkE2 0 0) + t₀ • Φ.apply (mkE2 L 0) + s₀ • Φ.apply (mkE2 aL hL) =
      mkE2 (dx + (t₀ * L + s₀ * aL) * Real.cos θ - (s₀ * hL) * Real.sin θ)
           (-dp + (t₀ * L + s₀ * aL) * Real.sin θ + (s₀ * hL) * Real.cos θ) := by
    rw [← Φ.apply_affine_comb _ _ _ (1 - t₀ - s₀) t₀ s₀ (by ring)]
    apply e2_ext
    · simp only [Rigid2D.apply, rot2, hθ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        mkE2_apply_zero, mkE2_apply_one, hdx]
      ring
    · simp only [Rigid2D.apply, rot2, hθ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        mkE2_apply_zero, mkE2_apply_one, hdp]
      ring
  apply nonempty_inter_interior_of_convex_pt hdetR hdetL ht0 hs0 hts
  · rw [hP_eq]; unfold det2; simp only [mkE2_apply_zero, mkE2_apply_one]; nlinarith
  · rw [hP_eq]; unfold det2; simp only [mkE2_apply_zero, mkE2_apply_one]; linarith
  · rw [hP_eq]; unfold det2; simp only [mkE2_apply_zero, mkE2_apply_one]; linarith

/-- **Criterion 2 (Correlated Base-Edge Crossing Lemma):**
If `0 < θ < π / 2`, `0 < dp`, `dp / sin θ < L`, and `0 < dx + dp * (cos θ / sin θ) < L`,
then the base edge of `fL` crosses the open base edge `(0, L) × {0}` of `fR` transversely
from below (`y < 0`) to above (`y > 0`), yielding **`Overlaps F φ`**! -/
theorem overlaps_of_base_edge_crossing
    {F : Finset (Finset E3)} {φ : Finset E3 → E3 → E2}
    {fR fL : Finset E3} {p x wR wL : E3}
    (hfR : fR ∈ F) (hfL : fL ∈ F) (hne : fR ≠ fL)
    (hfR_eq : fR = {p, x, wR}) (hfL_eq : fL = {x, p, wL})
    {L aR hR aL hL θ dx dp : ℝ} (hLpos : 0 < L) (hhR : 0 < hR) (hhL : 0 < hL)
    (hpR : φ fR p = mkE2 L 0) (hxR : φ fR x = mkE2 0 0) (hwR : φ fR wR = mkE2 aR (-hR))
    (Φ : Rigid2D) (hθ : Φ.θ = θ) (hdx : Φ.t 0 = dx) (hdp : Φ.t 1 = -dp)
    (hxL : φ fL x = Φ.apply (mkE2 0 0)) (hpL : φ fL p = Φ.apply (mkE2 L 0))
    (hwL : φ fL wL = Φ.apply (mkE2 aL hL))
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 2)
    (hdp0 : 0 < dp) (hu_lt : dp / Real.sin θ < L)
    (hxs_lo : 0 < dx + dp * (Real.cos θ / Real.sin θ))
    (hxs_hi : dx + dp * (Real.cos θ / Real.sin θ) < L) :
    Overlaps F φ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθpi⟩
  set ustar := dp / Real.sin θ
  set tstar := ustar / L
  have htstar_pos : 0 < tstar := div_pos (div_pos hdp0 hsin) hLpos
  have htstar_lt1 : tstar < 1 := (div_lt_one hLpos).mpr hu_lt
  set xstar := dx + dp * (Real.cos θ / Real.sin θ)
  set c1 := |hR * (L * Real.cos θ) + aR * (L * Real.sin θ)|
  set c2 := |hR * (L * Real.cos θ) - (L - aR) * (L * Real.sin θ)|
  set K := c1 + c2 + 1
  have hK : 0 < K := by positivity
  set margin := min (hR * xstar) (hR * (L - xstar))
  have hmargin : 0 < margin := lt_min (mul_pos hhR hxs_lo) (mul_pos hhR (by linarith))
  set ε := min (tstar / 2) (margin / (2 * K))
  have hε0 : 0 < ε := lt_min (by positivity) (div_pos hmargin (by positivity))
  have hε_lt : ε < tstar := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hεK : ε * K ≤ margin / 2 := by
    calc ε * K ≤ (margin / (2 * K)) * K := mul_le_mul_of_nonneg_right (min_le_right _ _) hK.le
      _ = margin / 2 := by field_simp [hK.ne']
  set t₀ := tstar - ε
  have ht0 : 0 ≤ t₀ := by linarith
  have hts : t₀ + 0 ≤ 1 := by linarith
  have hu_eq : t₀ * L + 0 * aL = ustar - ε * L := by
    dsimp only [t₀, tstar]; field_simp [hLpos.ne']; ring
  have hy_eq : -dp + (t₀ * L + 0 * aL) * Real.sin θ + 0 * hL * Real.cos θ = -(ε * L * Real.sin θ) := by
    rw [hu_eq]; dsimp only [ustar]; field_simp [hsin.ne']; ring
  have hx_eq : dx + (t₀ * L + 0 * aL) * Real.cos θ - 0 * hL * Real.sin θ = xstar - ε * L * Real.cos θ := by
    rw [hu_eq]; dsimp only [xstar, ustar]; field_simp [hsin.ne']; ring
  apply overlaps_of_edge_point_witness hfR hfL hne hfR_eq hfL_eq hLpos hhR hhL
    hpR hxR hwR Φ hθ hdx hdp hxL hpL hwL ht0 le_rfl hts
  · rw [hy_eq]; nlinarith [mul_pos (mul_pos hε0 hLpos) hsin]
  · rw [hx_eq, hy_eq]
    have hval : hR * (xstar - ε * L * Real.cos θ) + aR * -(ε * L * Real.sin θ) =
        hR * xstar - ε * (hR * (L * Real.cos θ) + aR * (L * Real.sin θ)) := by ring
    rw [hval]
    have hc : c1 ≤ K := by dsimp only [K]; linarith [abs_nonneg (hR * (L * Real.cos θ) - (L - aR) * (L * Real.sin θ))]
    have habs : ε * (hR * (L * Real.cos θ) + aR * (L * Real.sin θ)) ≤ ε * c1 :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hε0.le
    nlinarith [min_le_left (hR * xstar) (hR * (L - xstar))]
  · rw [hx_eq, hy_eq]
    have hval : hR * (L - (xstar - ε * L * Real.cos θ)) + (L - aR) * -(ε * L * Real.sin θ) =
        hR * (L - xstar) + ε * (hR * (L * Real.cos θ) - (L - aR) * (L * Real.sin θ)) := by ring
    rw [hval]
    have hc : c2 ≤ K := by dsimp only [K]; linarith [abs_nonneg (hR * (L * Real.cos θ) + aR * (L * Real.sin θ))]
    have habs : -(ε * c2) ≤ ε * (hR * (L * Real.cos θ) - (L - aR) * (L * Real.sin θ)) := by
      nlinarith [neg_abs_le (hR * (L * Real.cos θ) - (L - aR) * (L * Real.sin θ))]
    nlinarith [min_le_right (hR * xstar) (hR * (L - xstar))]

/-- **Criterion 3 (Adaptive Edge-Crossing Lemma):**
Splits on whether `t* = dp / (L * sin θ) ≤ t_c` (base-edge crossing!) or `t* > t_c`
(direct point witness at `(t_c, 0)`!). -/
theorem overlaps_of_adaptive_edge_crossing
    {F : Finset (Finset E3)} {φ : Finset E3 → E3 → E2}
    {fR fL : Finset E3} {p x wR wL : E3}
    (hfR : fR ∈ F) (hfL : fL ∈ F) (hne : fR ≠ fL)
    (hfR_eq : fR = {p, x, wR}) (hfL_eq : fL = {x, p, wL})
    {L aR hR aL hL θ dx dp tc : ℝ} (hLpos : 0 < L) (hhR : 0 < hR) (hhL : 0 < hL)
    (hpR : φ fR p = mkE2 L 0) (hxR : φ fR x = mkE2 0 0) (hwR : φ fR wR = mkE2 aR (-hR))
    (Φ : Rigid2D) (hθ : Φ.θ = θ) (hdx : Φ.t 0 = dx) (hdp : Φ.t 1 = -dp)
    (hxL : φ fL x = Φ.apply (mkE2 0 0)) (hpL : φ fL p = Φ.apply (mkE2 L 0))
    (hwL : φ fL wL = Φ.apply (mkE2 aL hL))
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 2)
    (hdp0 : 0 < dp) (htc0 : 0 < tc) (htc1 : tc < 1)
    (hxs_lo : 0 < dx + dp * (Real.cos θ / Real.sin θ))
    (hxc_hi : dx + tc * L * Real.cos θ < L)
    (hs1 : ∀ y : ℝ, min (-dp + tc * L * Real.sin θ) 0 ≤ y → y ≤ 0 →
      0 < hR * (dx + tc * L * Real.cos θ) + aR * y)
    (hs2 : ∀ y : ℝ, min (-dp + tc * L * Real.sin θ) 0 ≤ y → y ≤ 0 →
      0 < hR * (L - (dx + tc * L * Real.cos θ)) + (L - aR) * y) :
    Overlaps F φ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθpi⟩
  rcases le_or_gt (dp / Real.sin θ) (tc * L) with hle | hgt
  · have hu_lt : dp / Real.sin θ < L := lt_of_le_of_lt hle (by nlinarith)
    have hxs_hi : dx + dp * (Real.cos θ / Real.sin θ) < L := by
      have h1 : dp * (Real.cos θ / Real.sin θ) = (dp / Real.sin θ) * Real.cos θ := by ring
      rw [h1]
      have h2 : (dp / Real.sin θ) * Real.cos θ ≤ (tc * L) * Real.cos θ :=
        mul_le_mul_of_nonneg_right hle hcos.le
      linarith
    exact overlaps_of_base_edge_crossing hfR hfL hne hfR_eq hfL_eq hLpos hhR hhL
      hpR hxR hwR Φ hθ hdx hdp hxL hpL hwL hθ0 hθpi hdp0 hu_lt hxs_lo hxs_hi
  · set yc := -dp + tc * L * Real.sin θ
    have hyc : yc < 0 := by
      have : tc * L * Real.sin θ < dp := (lt_div_iff₀ hsin).mp hgt
      linarith
    apply overlaps_of_edge_point_witness hfR hfL hne hfR_eq hfL_eq hLpos hhR hhL
      hpR hxR hwR Φ hθ hdx hdp hxL hpL hwL htc0.le le_rfl (by linarith)
    · simpa [yc] using hyc
    · simpa [yc] using hs1 yc (min_le_left _ _) hyc.le
    · simpa [yc] using hs2 yc (min_le_left _ _) hyc.le

/-- **Criterion 4 (General Triangle-Pair Witness — for `ext_edge` & Vertex-Fan Overlaps):**
Given any two distinct faces `fT = {t0, t1, t2}` and `fL' = {l0, l1, l2}` in `F` with
positively oriented placements `T0, T1, T2` for `fT` and `Φ ∘ (L0, L1, L2)` for `fL'`,
if for some `0 ≤ α, 0 ≤ β, α + β ≤ 1`, the point `P = Φ.apply ((1 - α - β) • L0 + α • L1 + β • L2)`
satisfies all three strict half-plane inequalities of `fT`, then **`Overlaps F φ`**! -/
theorem overlaps_of_general_tri_witness
    {F : Finset (Finset E3)} {φ : Finset E3 → E3 → E2}
    {fT fL' : Finset E3} {t0 t1 t2 l0 l1 l2 : E3}
    (hfT : fT ∈ F) (hfL' : fL' ∈ F) (hne : fT ≠ fL')
    (hfT_eq : fT = {t0, t1, t2}) (hfL'_eq : fL' = {l0, l1, l2})
    {T0 T1 T2 L0 L1 L2 : E2} (Φ : Rigid2D)
    (hT0 : φ fT t0 = T0) (hT1 : φ fT t1 = T1) (hT2 : φ fT t2 = T2)
    (hL0 : φ fL' l0 = Φ.apply L0) (hL1 : φ fL' l1 = Φ.apply L1) (hL2 : φ fL' l2 = Φ.apply L2)
    (hdetT : 0 < det2 T0 T1 T2) (hdetL : 0 < det2 L0 L1 L2)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1)
    (h1 : 0 < det2 T0 T1 (Φ.apply ((1 - α - β) • L0 + α • L1 + β • L2)))
    (h2 : 0 < det2 T1 T2 (Φ.apply ((1 - α - β) • L0 + α • L1 + β • L2)))
    (h3 : 0 < det2 T2 T0 (Φ.apply ((1 - α - β) • L0 + α • L1 + β • L2))) :
    Overlaps F φ := by
  refine ⟨fT, hfT, fL', hfL', hne, ?_⟩
  rw [tile_triple φ fT t0 t1 t2 hfT_eq, tile_triple φ fL' l0 l1 l2 hfL'_eq]
  rw [hT0, hT1, hT2, hL0, hL1, hL2]
  have hdetL' : 0 < det2 (Φ.apply L0) (Φ.apply L1) (Φ.apply L2) := by
    rwa [Φ.det2_apply]
  have hP : (1 - α - β) • Φ.apply L0 + α • Φ.apply L1 + β • Φ.apply L2 =
      Φ.apply ((1 - α - β) • L0 + α • L1 + β • L2) :=
    (Φ.apply_affine_comb L0 L1 L2 (1 - α - β) α β (by ring)).symm
  apply nonempty_inter_interior_of_convex_pt hdetT hdetL' hα hβ hαβ
  · rwa [hP]
  · rwa [hP]
  · rwa [hP]

end Durer.Finite3D

end
