module

public import Durer.Defs
public import Durer.Forest
public import Durer.Finite3D.Rigid2D

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-!
# Generic Strictly Concave Asymptotic Caps, Orthonormal 3D Frames, and Exact Flattening

Provides the topology-agnostic geometric foundation for `Durer/AsymptoticOverlap.lean`:
1. `CapFrame`: arbitrary orthonormal 3D frame `(origin, e1, e2, n)` embedding any planar cap
   `(P : Fin n → E2, Z : Fin n → ℝ)` at height scale `s` via
   `Q_s(v) = origin + (P v)₀ e1 + (P v)₁ e2 + (s * Z v) n` (covering both vertical squeezes
   along `e₃` and tilted 4-cap regular tetrahedron faces).
2. Exact 2D isometric flattening `flat t G p = p + flatK t G * ⟪G, p⟫ • G` (`t = s²`) with
   exact metric preservation `dist (flat t G p) (flat t G q) ^ 2 = dist p q ^ 2 + t * ⟪G, p - q⟫ ^ 2`,
   determinant scaling, and `O(t²)` error estimates.
3. `AsymptoticCap`: any `CapComplex` equipped with positively oriented planar coordinates `P`
   and heights `Z`, with unique left/right faces across every directed interior edge, exact
   planar face gradients `grad i`, exact Maxwell-dual Gaussian curvature density `kappa z`,
   and canonical geometric constants (`Rmax`, `Gmax`, `Kmax`, `Lmin`, `Dmin`).
-/

namespace Durer.Asymptotic

open Durer.Finite3D

/-! ## Section 1: Orthonormal 3D Cap Frames (`CapFrame`) -/

/-- An orthonormal 3D frame `(origin, e1, e2, n)` for embedding a planar cap `(P, s · Z)` into `E3`. -/
structure CapFrame where
  origin : E3
  e1 : E3
  e2 : E3
  n : E3
  norm_e1 : ‖e1‖ = 1
  norm_e2 : ‖e2‖ = 1
  norm_n : ‖n‖ = 1
  inner_e1_e2 : inner ℝ e1 e2 = 0
  inner_e1_n : inner ℝ e1 n = 0
  inner_e2_n : inner ℝ e2 n = 0

namespace CapFrame

/-- Embed planar point `p ∈ E2` with height `s * z` into `E3` relative to frame `F`. -/
@[expose] noncomputable def embed (F : CapFrame) (s : ℝ) (p : E2) (z : ℝ) : E3 :=
  F.origin + p 0 • F.e1 + p 1 • F.e2 + (s * z) • F.n

theorem inner_e2_e1 (F : CapFrame) : inner ℝ F.e2 F.e1 = 0 := by
  rw [real_inner_comm]; exact F.inner_e1_e2

theorem inner_n_e1 (F : CapFrame) : inner ℝ F.n F.e1 = 0 := by
  rw [real_inner_comm]; exact F.inner_e1_n

theorem inner_n_e2 (F : CapFrame) : inner ℝ F.n F.e2 = 0 := by
  rw [real_inner_comm]; exact F.inner_e2_n

theorem inner_e1_self (F : CapFrame) : inner ℝ F.e1 F.e1 = 1 := by
  rw [real_inner_self_eq_norm_sq, F.norm_e1]; norm_num

theorem inner_e2_self (F : CapFrame) : inner ℝ F.e2 F.e2 = 1 := by
  rw [real_inner_self_eq_norm_sq, F.norm_e2]; norm_num

theorem inner_n_self (F : CapFrame) : inner ℝ F.n F.n = 1 := by
  rw [real_inner_self_eq_norm_sq, F.norm_n]; norm_num

/-- Exact Euclidean squared distance between two embedded cap points. -/
theorem dist_sq_embed (F : CapFrame) (s : ℝ) (p₁ p₂ : E2) (z₁ z₂ : ℝ) :
    dist (F.embed s p₁ z₁) (F.embed s p₂ z₂) ^ 2 =
      dist p₁ p₂ ^ 2 + s ^ 2 * (z₁ - z₂) ^ 2 := by
  have hsub : F.embed s p₁ z₁ - F.embed s p₂ z₂ =
      (p₁ 0 - p₂ 0) • F.e1 + (p₁ 1 - p₂ 1) • F.e2 + (s * (z₁ - z₂)) • F.n := by
    unfold embed
    rw [sub_smul, sub_smul, mul_sub, sub_smul]
    abel
  rw [dist_eq_norm, hsub, ← real_inner_self_eq_norm_sq, e2_dist_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    F.inner_e1_self, F.inner_e2_self, F.inner_n_self,
    F.inner_e1_e2, F.inner_e2_e1, F.inner_e1_n, F.inner_n_e1, F.inner_e2_n, F.inner_n_e2]
  ring

/-- Equality of embedded points forces equality of planar coordinates. -/
theorem eq_of_embed_eq (F : CapFrame) (s : ℝ) {p₁ p₂ : E2} {z₁ z₂ : ℝ}
    (h : F.embed s p₁ z₁ = F.embed s p₂ z₂) : p₁ = p₂ := by
  have h0 : inner ℝ F.e1 (F.embed s p₁ z₁ - F.embed s p₂ z₂) = 0 := by rw [h, sub_self, inner_zero_right]
  have h1 : inner ℝ F.e2 (F.embed s p₁ z₁ - F.embed s p₂ z₂) = 0 := by rw [h, sub_self, inner_zero_right]
  have hsub : F.embed s p₁ z₁ - F.embed s p₂ z₂ =
      (p₁ 0 - p₂ 0) • F.e1 + (p₁ 1 - p₂ 1) • F.e2 + (s * (z₁ - z₂)) • F.n := by
    unfold embed
    rw [sub_smul, sub_smul, mul_sub, sub_smul]
    abel
  rw [hsub] at h0 h1
  simp only [inner_add_right, real_inner_smul_right,
    F.inner_e1_self, F.inner_e2_self, F.inner_e1_e2, F.inner_e2_e1, F.inner_e1_n, F.inner_e2_n] at h0 h1
  exact e2_ext (by linarith) (by linarith)

/-- Standard vertical frame `(0, e₁, e₂, e₃)` in `E3`. -/
@[expose] noncomputable def vertical : CapFrame where
  origin := 0
  e1 := EuclideanSpace.single 0 1
  e2 := EuclideanSpace.single 1 1
  n := e₃
  norm_e1 := by simp
  norm_e2 := by simp
  norm_n := by simp [e₃]
  inner_e1_e2 := by simp [EuclideanSpace.inner_single_left]
  inner_e1_n := by simp [e₃, EuclideanSpace.inner_single_left]
  inner_e2_n := by simp [e₃, EuclideanSpace.inner_single_left]

theorem vertical_embed_apply (s : ℝ) (p : E2) (z : ℝ) :
    vertical.embed s p z 0 = p 0 ∧
    vertical.embed s p z 1 = p 1 ∧
    vertical.embed s p z 2 = s * z := by
  simp [embed, vertical, e₃]

/-- Translating `origin` by `squeeze F.n s` gives the exact frame of a squeezed cap. -/
@[expose] noncomputable def squeezedOrigin (F : CapFrame) (s : ℝ) : CapFrame :=
  { F with origin := squeeze F.n s F.origin }

theorem squeeze_embed (F : CapFrame) (s : ℝ) (p : E2) (z : ℝ) :
    squeeze F.n s (F.embed 1 p z) = (F.squeezedOrigin s).embed s p z := by
  unfold squeeze squeezedOrigin embed
  simp only [inner_add_right, real_inner_smul_right, F.inner_n_e1, F.inner_n_e2, F.inner_n_self,
    one_mul, mul_zero, add_zero, mul_one]
  rw [mul_add, add_smul]
  have hz : z • F.n - ((1 - s) * z) • F.n = (s * z) • F.n := by
    rw [← sub_smul]; congr 1; ring
  calc F.origin + p 0 • F.e1 + p 1 • F.e2 + z • F.n -
        (((1 - s) * inner ℝ F.n F.origin) • F.n + ((1 - s) * z) • F.n)
      = (F.origin - ((1 - s) * inner ℝ F.n F.origin) • F.n) + p 0 • F.e1 + p 1 • F.e2 +
        (z • F.n - ((1 - s) * z) • F.n) := by abel
    _ = (F.origin - ((1 - s) * inner ℝ F.n F.origin) • F.n) + p 0 • F.e1 + p 1 • F.e2 +
        (s * z) • F.n := by rw [hz]

theorem squeeze_vertical (s : ℝ) (p : E2) (z : ℝ) :
    squeeze e₃ s (vertical.embed 1 p z) = vertical.embed s p z := by
  have h := vertical.squeeze_embed s p z
  have horig : vertical.squeezedOrigin s = vertical := by
    unfold squeezedOrigin vertical squeeze
    simp
  rw [horig] at h
  exact h

end CapFrame

/-! ## Section 2: 2D Geometry Helpers (`rot90`, `det2`, `rotErr`, `half_gamma`) -/

/-- 90-degree counterclockwise rotation `J(x, y) = (-y, x)` on `E2`. -/
@[expose] noncomputable def rot90 (v : E2) : E2 := mkE2 (-(v 1)) (v 0)

@[simp] theorem rot90_apply_zero (v : E2) : rot90 v 0 = -(v 1) := rfl
@[simp] theorem rot90_apply_one (v : E2) : rot90 v 1 = v 0 := rfl

@[simp] theorem rot90_zero : rot90 0 = 0 := by
  apply e2_ext <;> simp [rot90]

theorem rot90_add (u v : E2) : rot90 (u + v) = rot90 u + rot90 v := by
  apply e2_ext
  · simp [rot90]; ring
  · simp [rot90]

theorem rot90_sub (u v : E2) : rot90 (u - v) = rot90 u - rot90 v := by
  apply e2_ext
  · simp [rot90]; ring
  · simp [rot90]

theorem rot90_neg (v : E2) : rot90 (-v) = -rot90 v := by
  apply e2_ext <;> simp [rot90]

theorem rot90_smul (c : ℝ) (v : E2) : rot90 (c • v) = c • rot90 v := by
  apply e2_ext <;> simp [rot90]

theorem rot90_sum {ι : Type*} (s : Finset ι) (f : ι → E2) :
    rot90 (∑ i ∈ s, f i) = ∑ i ∈ s, rot90 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, rot90_add, ih]

theorem rot90_norm (v : E2) : ‖rot90 v‖ = ‖v‖ := by
  have hsq : ‖rot90 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [e2_norm_sq, e2_norm_sq]; simp [rot90]; ring
  nlinarith [norm_nonneg (rot90 v), norm_nonneg v]

theorem det2_zero_eq (u v : E2) : det2 0 u v = u 0 * v 1 - u 1 * v 0 := by
  unfold det2; simp

theorem det2_zero_rot90 (d w : E2) : det2 0 d (rot90 w) = inner ℝ d w := by
  rw [det2_zero_eq, e2_inner]; simp [rot90]

theorem det2_zero_add_right (u v w : E2) : det2 0 u (v + w) = det2 0 u v + det2 0 u w := by
  simp only [det2_zero_eq, PiLp.add_apply]; ring

theorem det2_zero_sub_right (u v w : E2) : det2 0 u (v - w) = det2 0 u v - det2 0 u w := by
  simp only [det2_zero_eq, PiLp.sub_apply]; ring

theorem det2_zero_add_left (u v w : E2) : det2 0 (u + v) w = det2 0 u w + det2 0 v w := by
  simp only [det2_zero_eq, PiLp.add_apply]; ring

theorem det2_zero_sub_left (u v w : E2) : det2 0 (u - v) w = det2 0 u w - det2 0 v w := by
  simp only [det2_zero_eq, PiLp.sub_apply]; ring

theorem det2_zero_smul_right (c : ℝ) (u v : E2) : det2 0 u (c • v) = c * det2 0 u v := by
  simp only [det2_zero_eq, PiLp.smul_apply, smul_eq_mul]; ring

theorem det2_zero_smul_left (c : ℝ) (u v : E2) : det2 0 (c • u) v = c * det2 0 u v := by
  simp only [det2_zero_eq, PiLp.smul_apply, smul_eq_mul]; ring

theorem det2_eq_det2_zero (a b c : E2) : det2 a b c = det2 0 (b - a) (c - a) := by
  simp [det2]

theorem abs_det2_zero_le (u v : E2) : |det2 0 u v| ≤ ‖u‖ * ‖v‖ := by
  have h : det2 0 u v = inner ℝ (rot90 u) v := by
    rw [det2_zero_eq, e2_inner]; simp [rot90]; ring
  rw [h, ← rot90_norm u]
  exact abs_real_inner_le_norm (rot90 u) v

/-- **Magic Edge Identity (`half_gamma`):**
If two gradients `gL, gR ∈ E2` have the same directional derivative along `d`, then
`½ ⟪gL, d⟫ gL - ½ ⟪gR, d⟫ gR = ½ det2(0, gR, gL) · rot90(d)` identically! -/
theorem half_gamma (gL gR d : E2) (h : inner ℝ gL d = inner ℝ gR d) :
    (1 / 2 * inner ℝ gL d) • gL - (1 / 2 * inner ℝ gR d) • gR =
      (1 / 2 * det2 0 gR gL) • rot90 d := by
  rw [e2_inner, e2_inner] at h
  apply e2_ext
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e2_inner, det2_zero_eq, rot90_apply_zero]
    linear_combination (1 / 2 * (gL 0 + gR 0)) * h
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e2_inner, det2_zero_eq, rot90_apply_one]
    linear_combination (1 / 2 * (gL 1 + gR 1)) * h

/-- Operator norm `‖rot2 θ - I‖ = ‖(cos θ - 1, sin θ)‖ = 2 |sin(θ / 2)|`. -/
@[expose] noncomputable def rotErr (θ : ℝ) : ℝ :=
  ‖mkE2 (Real.cos θ - 1) (Real.sin θ)‖

theorem rotErr_nonneg (θ : ℝ) : 0 ≤ rotErr θ := norm_nonneg _

theorem rotErr_zero : rotErr 0 = 0 := by
  unfold rotErr
  have : mkE2 (Real.cos 0 - 1) (Real.sin 0) = 0 := by apply e2_ext <;> simp
  rw [this, norm_zero]

theorem rotErr_sq (θ : ℝ) : rotErr θ ^ 2 = 2 * (1 - Real.cos θ) := by
  unfold rotErr
  rw [e2_norm_sq]
  simp only [mkE2_apply_zero, mkE2_apply_one]
  have hcs := Real.cos_sq_add_sin_sq θ
  nlinarith

theorem abs_cos_sub_one_eq (θ : ℝ) : |Real.cos θ - 1| = rotErr θ ^ 2 / 2 := by
  have hle : Real.cos θ ≤ 1 := Real.cos_le_one θ
  rw [abs_of_nonpos (by linarith), rotErr_sq]; ring

theorem abs_sin_le_rotErr (θ : ℝ) : |Real.sin θ| ≤ rotErr θ := by
  have hsq : |Real.sin θ| ^ 2 ≤ rotErr θ ^ 2 := by
    rw [sq_abs]
    unfold rotErr
    rw [e2_norm_sq]
    simp only [mkE2_apply_zero, mkE2_apply_one]
    nlinarith [sq_nonneg (Real.cos θ - 1)]
  nlinarith [abs_nonneg (Real.sin θ), rotErr_nonneg θ]

theorem norm_rot2_sub_eq_rotErr (θ : ℝ) (v : E2) :
    ‖rot2 θ v - v‖ = rotErr θ * ‖v‖ := by
  have hsq : ‖rot2 θ v - v‖ ^ 2 = (rotErr θ * ‖v‖) ^ 2 := by
    rw [mul_pow, rotErr_sq, e2_norm_sq, e2_norm_sq]
    simp only [PiLp.sub_apply, rot2, mkE2_apply_zero, mkE2_apply_one]
    have hcs := Real.cos_sq_add_sin_sq θ
    calc (Real.cos θ * v 0 - Real.sin θ * v 1 - v 0) ^ 2 +
          (Real.sin θ * v 0 + Real.cos θ * v 1 - v 1) ^ 2
        = ((Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
      _ = 2 * (1 - Real.cos θ) * (v 0 ^ 2 + v 1 ^ 2) := by nlinarith
  have hmul : 0 ≤ rotErr θ * ‖v‖ := mul_nonneg (rotErr_nonneg θ) (norm_nonneg v)
  nlinarith [norm_nonneg (rot2 θ v - v), hmul]

theorem norm_rot2_sub_rot2 (θ₁ θ₂ : ℝ) (v : E2) :
    ‖rot2 θ₁ v - rot2 θ₂ v‖ = rotErr (θ₁ - θ₂) * ‖v‖ := by
  have h : rot2 θ₁ v - rot2 θ₂ v = rot2 θ₂ (rot2 (θ₁ - θ₂) v - v) := by
    rw [rot2_sub_vec, ← rot2_add, show θ₂ + (θ₁ - θ₂) = θ₁ by ring]
  rw [h, rot2_norm, norm_rot2_sub_eq_rotErr]

theorem rotErr_triangle (θ₁ θ₂ : ℝ) : rotErr θ₂ ≤ rotErr θ₁ + rotErr (θ₂ - θ₁) := by
  set e : E2 := mkE2 1 0
  have he : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by rw [e2_norm_sq]; simp [e]
    nlinarith [norm_nonneg e]
  have h1 : ‖rot2 θ₂ e - e‖ = rotErr θ₂ := by rw [norm_rot2_sub_eq_rotErr, he, mul_one]
  have h2 : ‖rot2 θ₁ e - e‖ = rotErr θ₁ := by rw [norm_rot2_sub_eq_rotErr, he, mul_one]
  have h3 : ‖rot2 θ₂ e - rot2 θ₁ e‖ = rotErr (θ₂ - θ₁) := by rw [norm_rot2_sub_rot2, he, mul_one]
  rw [← h1, ← h2, ← h3]
  have hsplit : rot2 θ₂ e - e = (rot2 θ₁ e - e) + (rot2 θ₂ e - rot2 θ₁ e) := by abel
  rw [hsplit]
  exact norm_add_le _ _

theorem rot2_sub_firstOrder (θ : ℝ) (v : E2) :
    rot2 θ v - v - Real.sin θ • rot90 v = (Real.cos θ - 1) • v := by
  apply e2_ext <;> simp [rot2, rot90] <;> ring

/-! ## Section 3: Exact Isometric Flattening `flat t G` -/

/-- Exact flattening coefficient `k = t / (1 + √(1 + t ‖G‖²))`, solving `2k + k² ‖G‖² = t`. -/
@[expose] noncomputable def flatK (t : ℝ) (G : E2) : ℝ :=
  t / (1 + Real.sqrt (1 + t * ‖G‖ ^ 2))

/-- Exact linear isometric flattening of a triangle with planar gradient `G` at height-squared `t = s²`. -/
@[expose] noncomputable def flat (t : ℝ) (G p : E2) : E2 :=
  p + (flatK t G * inner ℝ G p) • G

section FlatLemmas
variable {t : ℝ} (ht : 0 ≤ t) (G : E2)
include ht

theorem one_le_sqrt_flat : 1 ≤ Real.sqrt (1 + t * ‖G‖ ^ 2) := by
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + t * ‖G‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖G‖])

theorem flatK_nonneg : 0 ≤ flatK t G := by
  unfold flatK; have := one_le_sqrt_flat ht G; positivity

theorem flatK_le : flatK t G ≤ t / 2 := by
  unfold flatK
  have := one_le_sqrt_flat ht G
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

/-- Defining quadratic identity `2 k + k² ‖G‖² = t`. -/
theorem flatK_spec : 2 * flatK t G + flatK t G ^ 2 * ‖G‖ ^ 2 = t := by
  unfold flatK
  set S := Real.sqrt (1 + t * ‖G‖ ^ 2)
  have hS : S ^ 2 = 1 + t * ‖G‖ ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : 1 ≤ S := one_le_sqrt_flat ht G
  have hne : 1 + S ≠ 0 := by linarith
  field_simp [hne]
  nlinarith [hS]

/-- Second-order error `|flatK t G - t / 2| ≤ t² ‖G‖² / 8`. -/
theorem abs_flatK_sub_le : |flatK t G - t / 2| ≤ t ^ 2 * ‖G‖ ^ 2 / 8 := by
  have hk0 := flatK_nonneg ht G
  have hk1 := flatK_le ht G
  have hs := flatK_spec ht G
  rw [abs_of_nonpos (by linarith)]
  have hdiff : t / 2 - flatK t G = flatK t G ^ 2 * ‖G‖ ^ 2 / 2 := by linarith
  have hk2 : flatK t G ^ 2 ≤ (t / 2) ^ 2 := pow_le_pow_left₀ hk0 hk1 2
  rw [neg_sub, hdiff]
  nlinarith [sq_nonneg ‖G‖]

end FlatLemmas

theorem flat_add (t : ℝ) (G p q : E2) : flat t G (p + q) = flat t G p + flat t G q := by
  unfold flat
  rw [inner_add_right, mul_add, add_smul]
  abel

theorem flat_sub (t : ℝ) (G p q : E2) : flat t G (p - q) = flat t G p - flat t G q := by
  unfold flat
  rw [inner_sub_right, mul_sub, sub_smul]
  abel

theorem flat_smul (t : ℝ) (G : E2) (c : ℝ) (p : E2) : flat t G (c • p) = c • flat t G p := by
  unfold flat
  rw [real_inner_smul_right, smul_add, smul_smul]
  congr 2; ring

/-- Exact metric preservation of `flat`: `‖flat t G u‖² = ‖u‖² + t ⟪G, u⟫²`. -/
theorem norm_sq_flat {t : ℝ} (ht : 0 ≤ t) (G u : E2) :
    ‖flat t G u‖ ^ 2 = ‖u‖ ^ 2 + t * (inner ℝ G u) ^ 2 := by
  unfold flat
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right]
  have hcomm : inner ℝ u G = inner ℝ G u := real_inner_comm G u
  rw [hcomm]
  have hs := flatK_spec ht G
  calc ‖u‖ ^ 2 + 2 * (flatK t G * inner ℝ G u * inner ℝ G u) +
        (flatK t G * inner ℝ G u) ^ 2 * ‖G‖ ^ 2
      = ‖u‖ ^ 2 + (2 * flatK t G + flatK t G ^ 2 * ‖G‖ ^ 2) * inner ℝ G u ^ 2 := by ring
    _ = ‖u‖ ^ 2 + t * inner ℝ G u ^ 2 := by rw [hs]

theorem dist_sq_flat {t : ℝ} (ht : 0 ≤ t) (G p q : E2) :
    dist (flat t G p) (flat t G q) ^ 2 = dist p q ^ 2 + t * (inner ℝ G (p - q)) ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, ← flat_sub, norm_sq_flat ht]

theorem norm_flat_ge {t : ℝ} (ht : 0 ≤ t) (G u : E2) : ‖u‖ ≤ ‖flat t G u‖ := by
  have hsq : ‖u‖ ^ 2 ≤ ‖flat t G u‖ ^ 2 := by
    rw [norm_sq_flat ht]; nlinarith [sq_nonneg (inner ℝ G u)]
  nlinarith [norm_nonneg u, norm_nonneg (flat t G u)]

theorem norm_flat_sub_le {t : ℝ} (ht : 0 ≤ t) (G u : E2) :
    ‖flat t G u - u‖ ≤ (t / 2) * ‖G‖ ^ 2 * ‖u‖ := by
  have heq : flat t G u - u = (flatK t G * inner ℝ G u) • G := by unfold flat; abel
  rw [heq, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (flatK_nonneg ht G)]
  have h1 : flatK t G ≤ t / 2 := flatK_le ht G
  have h2 : |inner ℝ G u| ≤ ‖G‖ * ‖u‖ := abs_real_inner_le_norm G u
  have h3 : flatK t G * |inner ℝ G u| ≤ (t / 2) * (‖G‖ * ‖u‖) :=
    mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg G)
  linarith [show (t / 2) * (‖G‖ * ‖u‖) * ‖G‖ = (t / 2) * ‖G‖ ^ 2 * ‖u‖ by ring]

/-- Exact determinant scaling of `flat`: `det2 (flat a) (flat b) (flat c) = (1 + k ‖G‖²) det2 a b c`. -/
theorem det2_flat (t : ℝ) (G a b c : E2) :
    det2 (flat t G a) (flat t G b) (flat t G c) =
      (1 + flatK t G * ‖G‖ ^ 2) * det2 a b c := by
  rw [det2_eq_det2_zero (flat t G a), det2_eq_det2_zero a, ← flat_sub, ← flat_sub]
  set u := b - a
  set v := c - a
  have hG : ‖G‖ ^ 2 = G 0 ^ 2 + G 1 ^ 2 := e2_norm_sq G
  rw [hG, det2_zero_eq, det2_zero_eq]
  unfold flat
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e2_inner]
  ring

/-! ## Section 4: Generic Asymptotic Cap (`AsymptoticCap`) -/

/-- Face `f = (a, b, c)` carries the directed edge `u → v` in cyclic order. -/
@[expose] def hasDirEdge {n : ℕ} (f : Fin n × Fin n × Fin n) (u v : Fin n) : Prop :=
  (f.1 = u ∧ f.2.1 = v) ∨ (f.2.1 = u ∧ f.2.2 = v) ∨ (f.2.2 = u ∧ f.1 = v)

instance instDecidableHasDirEdge {n : ℕ} (f : Fin n × Fin n × Fin n) (u v : Fin n) :
    Decidable (hasDirEdge f u v) := by
  unfold hasDirEdge; infer_instance

/-- Cyclic successor of vertex `u` in face `f = (a, b, c)`. -/
@[expose] def succInFace {n : ℕ} (f : Fin n × Fin n × Fin n) (u : Fin n) : Fin n :=
  if u = f.1 then f.2.1 else if u = f.2.1 then f.2.2 else f.1

/-- Cyclic predecessor of vertex `u` in face `f = (a, b, c)`. -/
@[expose] def predInFace {n : ℕ} (f : Fin n × Fin n × Fin n) (u : Fin n) : Fin n :=
  if u = f.1 then f.2.2 else if u = f.2.1 then f.1 else f.2.1

theorem hasDirEdge_mem {n : ℕ} {f : Fin n × Fin n × Fin n} {u v : Fin n}
    (h : hasDirEdge f u v) : memFace u f ∧ memFace v f := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [memFace]

theorem hasDirEdge_edgeInFace {n : ℕ} {f : Fin n × Fin n × Fin n} {u v : Fin n}
    (h : hasDirEdge f u v) : edgeInFace (u, v) f ∧ edgeInFace (v, u) f := by
  obtain ⟨hu, hv⟩ := hasDirEdge_mem h
  exact ⟨⟨hu, hv⟩, ⟨hv, hu⟩⟩

theorem hasDirEdge_succ {n : ℕ} {f : Fin n × Fin n × Fin n}
    (h12 : f.1 ≠ f.2.1) (h13 : f.1 ≠ f.2.2) (h23 : f.2.1 ≠ f.2.2)
    {u : Fin n} (hu : memFace u f) :
    hasDirEdge f u (succInFace f u) := by
  rcases hu with rfl | rfl | rfl
  · left; simp [succInFace]
  · right; left; simp [succInFace, Ne.symm h12]
  · right; right; simp [succInFace, Ne.symm h13, Ne.symm h23]

theorem hasDirEdge_pred {n : ℕ} {f : Fin n × Fin n × Fin n}
    (h12 : f.1 ≠ f.2.1) (h13 : f.1 ≠ f.2.2) (h23 : f.2.1 ≠ f.2.2)
    {u : Fin n} (hu : memFace u f) :
    hasDirEdge f (predInFace f u) u := by
  rcases hu with rfl | rfl | rfl
  · right; right; simp [predInFace]
  · left; simp [predInFace, Ne.symm h12]
  · right; left; simp [predInFace, Ne.symm h13, Ne.symm h23]

theorem succInFace_eq_of_hasDirEdge {n : ℕ} {f : Fin n × Fin n × Fin n}
    (h12 : f.1 ≠ f.2.1) (h13 : f.1 ≠ f.2.2) (h23 : f.2.1 ≠ f.2.2)
    {u v : Fin n} (h : hasDirEdge f u v) :
    succInFace f u = v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [succInFace]
  · simp [succInFace, Ne.symm h12]
  · simp [succInFace, Ne.symm h13, Ne.symm h23]

theorem predInFace_eq_of_hasDirEdge {n : ℕ} {f : Fin n × Fin n × Fin n}
    (h12 : f.1 ≠ f.2.1) (h13 : f.1 ≠ f.2.2) (h23 : f.2.1 ≠ f.2.2)
    {u v : Fin n} (h : hasDirEdge f u v) :
    predInFace f v = u := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [predInFace, Ne.symm h12]
  · simp [predInFace, Ne.symm h13, Ne.symm h23]
  · simp [predInFace]

theorem memFace_succInFace {n : ℕ} (f : Fin n × Fin n × Fin n) (u : Fin n) :
    memFace (succInFace f u) f := by
  unfold succInFace; split_ifs <;> simp [memFace]

theorem det2_of_hasDirEdge {n : ℕ} (P : Fin n → E2) {f : Fin n × Fin n × Fin n}
    (h12 : f.1 ≠ f.2.1) (h13 : f.1 ≠ f.2.2) (h23 : f.2.1 ≠ f.2.2)
    {u v : Fin n} (h : hasDirEdge f u v) :
    det2 (P f.1) (P f.2.1) (P f.2.2) = det2 (P u) (P v) (P (succInFace f v)) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [succInFace, Ne.symm h12]
  · simp only [succInFace, Ne.symm h13, Ne.symm h23, ↓reduceIte]
    exact det2_cyclic _ _ _
  · simp only [succInFace, ↓reduceIte]
    rw [det2_cyclic, det2_cyclic]

theorem triple_eq_of_hasDirEdge {n : ℕ} {α : Type*} [DecidableEq α] (g : Fin n → α)
    {f : Fin n × Fin n × Fin n}
    (h12 : f.1 ≠ f.2.1) (h13 : f.1 ≠ f.2.2) (h23 : f.2.1 ≠ f.2.2)
    {u v : Fin n} (h : hasDirEdge f u v) :
    ({g f.1, g f.2.1, g f.2.2} : Finset α) = {g u, g v, g (succInFace f v)} := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [succInFace, Ne.symm h12]
  · simp only [succInFace, Ne.symm h13, Ne.symm h23, ↓reduceIte]
    ext x; simp [or_comm, or_left_comm]
  · simp only [succInFace, ↓reduceIte]
    ext x; simp [or_comm, or_left_comm]

/-- A 100% generic triangulated convex cap `(C, P, Z)` equipped with positively oriented planar
coordinates `P` and heights `Z` on ANY `CapComplex C`. -/
structure AsymptoticCap where
  C : CapComplex
  P : Fin C.n → E2
  Z : Fin C.n → ℝ
  P_inj : Function.Injective P
  face_pos : ∀ i : C.FaceIdx,
    0 < det2 (P C.faces[i].1) (P C.faces[i].2.1) (P C.faces[i].2.2)
  face_inj : ∀ i j : C.FaceIdx,
    ({C.faces[i].1, C.faces[i].2.1, C.faces[i].2.2} : Finset (Fin C.n)) =
    {C.faces[j].1, C.faces[j].2.1, C.faces[j].2.2} → i = j
  shared_is_intEdge : ∀ i j : C.FaceIdx, i ≠ j → ∀ u v : Fin C.n, u < v →
    edgeInFace (u, v) C.faces[i] → edgeInFace (u, v) C.faces[j] → (u, v) ∈ C.intEdges
  edge_opp_orient : ∀ k : C.EdgeIdx,
    (hasDirEdge C.faces[C.face1 k] C.intEdges[k].1 C.intEdges[k].2 ∧
     hasDirEdge C.faces[C.face2 k] C.intEdges[k].2 C.intEdges[k].1) ∨
    (hasDirEdge C.faces[C.face1 k] C.intEdges[k].2 C.intEdges[k].1 ∧
     hasDirEdge C.faces[C.face2 k] C.intEdges[k].1 C.intEdges[k].2)

namespace AsymptoticCap

variable (ac : AsymptoticCap)

/-- The three vertices of any face of `ac` are pairwise distinct. -/
theorem face_corners_ne (i : ac.C.FaceIdx) :
    ac.C.faces[i].1 ≠ ac.C.faces[i].2.1 ∧
    ac.C.faces[i].1 ≠ ac.C.faces[i].2.2 ∧
    ac.C.faces[i].2.1 ≠ ac.C.faces[i].2.2 := by
  have h := ac.face_pos i
  refine ⟨?_, ?_, ?_⟩
  · intro heq; rw [heq] at h; unfold det2 at h; ring_nf at h; linarith
  · intro heq; rw [heq] at h; unfold det2 at h; ring_nf at h; linarith
  · intro heq; rw [heq] at h; unfold det2 at h; ring_nf at h; linarith

/-- Embedded 3D vertex coordinates of `ac` in frame `F` at height scale `s`. -/
@[expose] noncomputable def pts (F : CapFrame) (s : ℝ) (v : Fin ac.C.n) : E3 :=
  F.embed s (ac.P v) (ac.Z v)

/-- The finset of 3D triangular faces of `ac` in frame `F` at height scale `s`. -/
@[expose] noncomputable def capFaceFinsets (F : CapFrame) (s : ℝ) : Finset (Finset E3) :=
  ac.C.faceFinsets (ac.pts F s)

theorem pts_inj (F : CapFrame) (s : ℝ) : Function.Injective (ac.pts F s) := by
  intro u v h
  exact ac.P_inj (F.eq_of_embed_eq s h)

theorem faceFinset_inj (F : CapFrame) (s : ℝ) :
    Function.Injective (ac.C.faceFinset (ac.pts F s)) := by
  intro i j hij
  apply ac.face_inj i j
  ext v
  have h1 : ac.pts F s v ∈ ac.C.faceFinset (ac.pts F s) i ↔ ac.pts F s v ∈ ac.C.faceFinset (ac.pts F s) j := by
    rw [hij]
  simp only [CapComplex.faceFinset, Finset.mem_insert, Finset.mem_singleton, (ac.pts_inj F s).eq_iff] at h1
  simpa only [Finset.mem_insert, Finset.mem_singleton] using h1

theorem dist_sq_pts (F : CapFrame) (s : ℝ) (u v : Fin ac.C.n) :
    dist (ac.pts F s u) (ac.pts F s v) ^ 2 =
      dist (ac.P u) (ac.P v) ^ 2 + s ^ 2 * (ac.Z u - ac.Z v) ^ 2 :=
  F.dist_sq_embed s (ac.P u) (ac.P v) (ac.Z u) (ac.Z v)

instance instDecidablePrimalAdj {n : ℕ} (intEdges : List (Fin n × Fin n)) (u v : Fin n) :
    Decidable (primalAdj intEdges u v) := by
  unfold primalAdj; infer_instance

/-- Interior-edge neighbor finset of vertex `z`. -/
@[expose] def nbrsFinset (z : Fin ac.C.n) : Finset (Fin ac.C.n) :=
  Finset.univ.filter fun w : Fin ac.C.n => primalAdj ac.C.intEdges z w

theorem mem_nbrsFinset (z w : Fin ac.C.n) :
    w ∈ ac.nbrsFinset z ↔ primalAdj ac.C.intEdges z w := by
  simp [nbrsFinset]

theorem primalAdj_symm {u v : Fin ac.C.n} (h : primalAdj ac.C.intEdges u v) :
    primalAdj ac.C.intEdges v u := by
  rcases h with h1 | h2
  · exact Or.inr h1
  · exact Or.inl h2

theorem primalAdj_ne {u v : Fin ac.C.n} (h : primalAdj ac.C.intEdges u v) : u ≠ v := by
  rcases h with h1 | h2
  · exact ne_of_lt (ac.C.intEdges_lt (u, v) h1)
  · exact ne_of_gt (ac.C.intEdges_lt (v, u) h2)

/-- Unique interior edge index for an adjacent pair `(u, v)`. -/
theorem exists_edgeIdx_of_primalAdj {u v : Fin ac.C.n} (h : primalAdj ac.C.intEdges u v) :
    ∃ k : ac.C.EdgeIdx, ac.C.intEdges[k] = (u, v) ∨ ac.C.intEdges[k] = (v, u) := by
  rcases h with h1 | h2
  · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h1
    exact ⟨⟨k, hk⟩, Or.inl heq⟩
  · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h2
    exact ⟨⟨k, hk⟩, Or.inr heq⟩

/-- The unique face carrying the directed edge `u → v` (when `{u, v}` is an interior edge). -/
@[expose] def leftFace (u v : Fin ac.C.n) : ac.C.FaceIdx :=
  let S := Finset.univ.filter fun i : ac.C.FaceIdx => hasDirEdge ac.C.faces[i] u v
  if h : S.Nonempty then S.min' h else ⟨0, ac.C.faces_nonempty⟩

/-- The face to the right of `u → v`, i.e., `leftFace v u`. -/
@[expose] def rightFace (u v : Fin ac.C.n) : ac.C.FaceIdx :=
  ac.leftFace v u

theorem hasDirEdge_unique_of_edgeIdx (k : ac.C.EdgeIdx) :
    (∃! i : ac.C.FaceIdx, hasDirEdge ac.C.faces[i] ac.C.intEdges[k].1 ac.C.intEdges[k].2) ∧
    (∃! i : ac.C.FaceIdx, hasDirEdge ac.C.faces[i] ac.C.intEdges[k].2 ac.C.intEdges[k].1) := by
  have hne := ac.C.face1_ne_face2 k
  have hlt : ac.C.intEdges[k].1 ≠ ac.C.intEdges[k].2 :=
    ne_of_lt (ac.C.intEdges_lt _ (List.getElem_mem k.isLt))
  have hnotboth : ∀ i : ac.C.FaceIdx, ∀ a b : Fin ac.C.n, a ≠ b →
      hasDirEdge ac.C.faces[i] a b → ¬ hasDirEdge ac.C.faces[i] b a := by
    intro i a b hab h1 h2
    obtain ⟨h12, h13, h23⟩ := ac.face_corners_ne i
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      rcases h2 with ⟨hb', ha'⟩ | ⟨hb', ha'⟩ | ⟨hb', ha'⟩ <;>
      simp_all
  rcases ac.edge_opp_orient k with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨⟨ac.C.face1 k, h1, ?_⟩, ⟨ac.C.face2 k, h2, ?_⟩⟩
    · intro i hi
      have he : edgeInFace ac.C.intEdges[k] ac.C.faces[i] := (hasDirEdge_edgeInFace hi).1
      rcases (ac.C.edgeInFace_iff_eq_face1_or_face2 k i).mp he with rfl | rfl
      · rfl
      · exact absurd hi (hnotboth _ _ _ hlt.symm h2)
    · intro i hi
      have he : edgeInFace ac.C.intEdges[k] ac.C.faces[i] := (hasDirEdge_edgeInFace hi).2
      rcases (ac.C.edgeInFace_iff_eq_face1_or_face2 k i).mp he with rfl | rfl
      · exact absurd hi (hnotboth _ _ _ hlt h1)
      · rfl
  · refine ⟨⟨ac.C.face2 k, h2, ?_⟩, ⟨ac.C.face1 k, h1, ?_⟩⟩
    · intro i hi
      have he : edgeInFace ac.C.intEdges[k] ac.C.faces[i] := (hasDirEdge_edgeInFace hi).1
      rcases (ac.C.edgeInFace_iff_eq_face1_or_face2 k i).mp he with rfl | rfl
      · exact absurd hi (hnotboth _ _ _ hlt.symm h1)
      · rfl
    · intro i hi
      have he : edgeInFace ac.C.intEdges[k] ac.C.faces[i] := (hasDirEdge_edgeInFace hi).2
      rcases (ac.C.edgeInFace_iff_eq_face1_or_face2 k i).mp he with rfl | rfl
      · rfl
      · exact absurd hi (hnotboth _ _ _ hlt h2)

theorem hasDirEdge_unique {u v : Fin ac.C.n} (h : primalAdj ac.C.intEdges u v) :
    ∃! i : ac.C.FaceIdx, hasDirEdge ac.C.faces[i] u v := by
  obtain ⟨k, hk | hk⟩ := ac.exists_edgeIdx_of_primalAdj h
  · have := (ac.hasDirEdge_unique_of_edgeIdx k).1
    simpa [hk] using this
  · have := (ac.hasDirEdge_unique_of_edgeIdx k).2
    simpa [hk] using this

theorem leftFace_hasDirEdge {u v : Fin ac.C.n} (h : primalAdj ac.C.intEdges u v) :
    hasDirEdge ac.C.faces[ac.leftFace u v] u v := by
  obtain ⟨i, hi, _⟩ := ac.hasDirEdge_unique h
  have hne : (Finset.univ.filter fun j : ac.C.FaceIdx => hasDirEdge ac.C.faces[j] u v).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  unfold leftFace
  simp only [hne, ↓reduceDIte]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

theorem leftFace_eq_of_hasDirEdge {u v : Fin ac.C.n} {i : ac.C.FaceIdx}
    (h : primalAdj ac.C.intEdges u v) (hi : hasDirEdge ac.C.faces[i] u v) :
    ac.leftFace u v = i := by
  obtain ⟨j, _, hj⟩ := ac.hasDirEdge_unique h
  exact (hj _ (ac.leftFace_hasDirEdge h)).trans (hj i hi).symm

theorem rightFace_hasDirEdge {u v : Fin ac.C.n} (h : primalAdj ac.C.intEdges u v) :
    hasDirEdge ac.C.faces[ac.rightFace u v] v u :=
  ac.leftFace_hasDirEdge (ac.primalAdj_symm h)

theorem leftFace_ne_rightFace {u v : Fin ac.C.n} (h : primalAdj ac.C.intEdges u v) :
    ac.leftFace u v ≠ ac.rightFace u v := by
  intro heq
  have h1 := ac.leftFace_hasDirEdge h
  have h2 := ac.rightFace_hasDirEdge h
  simp only [← heq] at h2
  obtain ⟨h12, h13, h23⟩ := ac.face_corners_ne (ac.leftFace u v)
  have huv := ac.primalAdj_ne h
  rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rcases h2 with ⟨hb', ha'⟩ | ⟨hb', ha'⟩ | ⟨hb', ha'⟩ <;>
    simp_all

theorem leftFace_rightFace_of_edgeIdx (k : ac.C.EdgeIdx) :
    (ac.leftFace ac.C.intEdges[k].1 ac.C.intEdges[k].2 = ac.C.face1 k ∧
     ac.rightFace ac.C.intEdges[k].1 ac.C.intEdges[k].2 = ac.C.face2 k) ∨
    (ac.leftFace ac.C.intEdges[k].1 ac.C.intEdges[k].2 = ac.C.face2 k ∧
     ac.rightFace ac.C.intEdges[k].1 ac.C.intEdges[k].2 = ac.C.face1 k) := by
  have hadj : primalAdj ac.C.intEdges ac.C.intEdges[k].1 ac.C.intEdges[k].2 :=
    Or.inl (List.getElem_mem k.isLt)
  rcases ac.edge_opp_orient k with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    exact ⟨ac.leftFace_eq_of_hasDirEdge hadj h1,
      ac.leftFace_eq_of_hasDirEdge (ac.primalAdj_symm hadj) h2⟩
  · right
    exact ⟨ac.leftFace_eq_of_hasDirEdge hadj h2,
      ac.leftFace_eq_of_hasDirEdge (ac.primalAdj_symm hadj) h1⟩

/-- Every edge of a face incident to an interior vertex `z` is an interior edge. -/
theorem intVert_face_edge_is_primalAdj {z w : Fin ac.C.n} {i : ac.C.FaceIdx}
    (hz : ac.C.nRim ≤ z.val) (hdir : hasDirEdge ac.C.faces[i] z w ∨ hasDirEdge ac.C.faces[i] w z) :
    primalAdj ac.C.intEdges z w := by
  obtain ⟨h12, h13, h23⟩ := ac.face_corners_ne i
  have hzm : memFace z ac.C.faces[i] := by
    rcases hdir with h | h
    · exact (hasDirEdge_mem h).1
    · exact (hasDirEdge_mem h).2
  have hwm : memFace w ac.C.faces[i] := by
    rcases hdir with h | h
    · exact (hasDirEdge_mem h).2
    · exact (hasDirEdge_mem h).1
  have hzw : z ≠ w := by
    rcases hdir with (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      intro heq <;> simp_all
  let S : Finset ac.C.EdgeIdx := Finset.univ.filter fun k =>
    memEdge z ac.C.intEdges[k] ∧ edgeInFace ac.C.intEdges[k] ac.C.faces[i]
  have hcard : S.card = 2 := ac.C.intVert_two_edges_in_face i z hz hzm
  let otherOf (k : ac.C.EdgeIdx) : Fin ac.C.n :=
    if ac.C.intEdges[k].1 = z then ac.C.intEdges[k].2 else ac.C.intEdges[k].1
  let Fset : Finset (Fin ac.C.n) := {ac.C.faces[i].1, ac.C.faces[i].2.1, ac.C.faces[i].2.2}
  let T : Finset (Fin ac.C.n) := Fset.erase z
  have hTcard : T.card = 2 := by
    have hnotmem : ac.C.faces[i].1 ∉ ({ac.C.faces[i].2.1, ac.C.faces[i].2.2} : Finset (Fin ac.C.n)) := by
      rw [Finset.mem_insert, Finset.mem_singleton]
      push Not; exact ⟨h12, h13⟩
    have h3 : Fset.card = 3 := by
      dsimp only [Fset]
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_pair h23]
    have hzmem : z ∈ Fset := by
      dsimp only [Fset]
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      exact hzm
    have herase := Finset.card_erase_add_one hzmem
    change T.card + 1 = Fset.card at herase
    omega
  have himg_sub : S.image otherOf ⊆ T := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨k, hkS, rfl⟩
    have hk := (Finset.mem_filter.mp hkS).2
    have hlt := ac.C.intEdges_lt _ (List.getElem_mem k.isLt)
    dsimp only [otherOf, T, Fset]
    split_ifs with h1
    · refine Finset.mem_erase.mpr ⟨by rw [← h1]; exact ne_of_gt hlt, ?_⟩
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      exact hk.2.2
    · have h2 : ac.C.intEdges[k].2 = z := by
        rcases hk.1 with h | h
        · exact absurd h.symm h1
        · exact h.symm
      refine Finset.mem_erase.mpr ⟨by rw [← h2]; exact ne_of_lt hlt, ?_⟩
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      exact hk.2.1
  have hinj : Set.InjOn otherOf S := by
    intro k₁ hk₁ k₂ hk₂ heq
    have h1 := (Finset.mem_filter.mp hk₁).2.1
    have h2 := (Finset.mem_filter.mp hk₂).2.1
    have hlt1 := ac.C.intEdges_lt _ (List.getElem_mem k₁.isLt)
    have hlt2 := ac.C.intEdges_lt _ (List.getElem_mem k₂.isLt)
    apply ac.C.edgeIdx_unique
    dsimp only [otherOf] at heq
    rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
    · simp only [h1a.symm, h2a.symm, ↓reduceIte] at heq
      left; exact Prod.ext (h1a.symm.trans h2a) heq
    · have hne2 : ac.C.intEdges[k₂].1 ≠ z := by rw [h2b]; exact ne_of_lt hlt2
      simp only [h1a.symm, hne2, ↓reduceIte] at heq
      right; exact ⟨h1a.symm.trans h2b, heq⟩
    · have hne1 : ac.C.intEdges[k₁].1 ≠ z := by rw [h1b]; exact ne_of_lt hlt1
      simp only [hne1, h2a.symm, ↓reduceIte] at heq
      right; exact ⟨heq, h1b.symm.trans h2a⟩
    · have hne1 : ac.C.intEdges[k₁].1 ≠ z := by rw [h1b]; exact ne_of_lt hlt1
      have hne2 : ac.C.intEdges[k₂].1 ≠ z := by rw [h2b]; exact ne_of_lt hlt2
      simp only [hne1, hne2, ↓reduceIte] at heq
      left; exact Prod.ext heq (h1b.symm.trans h2b)
  have heq_set : S.image otherOf = T :=
    Finset.eq_of_subset_of_card_le himg_sub (by rw [Finset.card_image_of_injOn hinj, hcard, hTcard])
  have hwT : w ∈ T := by
    dsimp only [T, Fset]
    refine Finset.mem_erase.mpr ⟨hzw.symm, ?_⟩
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    exact hwm
  rw [← heq_set] at hwT
  rcases Finset.mem_image.mp hwT with ⟨k, hkS, hkw⟩
  have hk1 := (Finset.mem_filter.mp hkS).2.1
  have hkmem : ac.C.intEdges[k] ∈ ac.C.intEdges := List.getElem_mem k.isLt
  dsimp only [otherOf] at hkw
  split_ifs at hkw with h1
  · left
    have hpair : (z, w) = ac.C.intEdges[k] := Prod.ext h1.symm hkw.symm
    exact hpair ▸ hkmem
  · have h2 : ac.C.intEdges[k].2 = z := by
      rcases hk1 with h | h
      · exact absurd h.symm h1
      · exact h.symm
    right
    have hpair : (w, z) = ac.C.intEdges[k] := Prod.ext hkw.symm h2.symm
    exact hpair ▸ hkmem

/-- **Universal Left/Right Face Sum Identity at Any Interior Vertex:**
For any interior vertex `z` (`ac.C.nRim ≤ z.val`) and any `Φ : ac.C.FaceIdx → M`,
`∑_{w ~ z} Φ(leftFace z w) = ∑_{i ∋ z} Φ(i) = ∑_{w ~ z} Φ(rightFace z w)`! -/
theorem sum_leftFace_eq_sum_rightFace {M : Type*} [AddCommMonoid M]
    {z : Fin ac.C.n} (hz : ac.C.nRim ≤ z.val) (Φ : ac.C.FaceIdx → M) :
    ∑ w ∈ ac.nbrsFinset z, Φ (ac.leftFace z w) =
      ∑ w ∈ ac.nbrsFinset z, Φ (ac.rightFace z w) := by
  let Fz : Finset ac.C.FaceIdx := Finset.univ.filter fun i : ac.C.FaceIdx => memFace z ac.C.faces[i]
  have hleft : ∑ w ∈ ac.nbrsFinset z, Φ (ac.leftFace z w) = ∑ i ∈ Fz, Φ i := by
    refine Finset.sum_bij (fun w _ => ac.leftFace z w) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro w hw
      have hdir := ac.leftFace_hasDirEdge ((ac.mem_nbrsFinset z w).mp hw)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hasDirEdge_mem hdir).1⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 := ac.leftFace_hasDirEdge ((ac.mem_nbrsFinset z w₁).mp hw₁)
      have h2 := ac.leftFace_hasDirEdge ((ac.mem_nbrsFinset z w₂).mp hw₂)
      simp only [← heq] at h2
      obtain ⟨h12, h13, h23⟩ := ac.face_corners_ne (ac.leftFace z w₁)
      rw [← succInFace_eq_of_hasDirEdge h12 h13 h23 h1, succInFace_eq_of_hasDirEdge h12 h13 h23 h2]
    · intro i hi
      have hzm : memFace z ac.C.faces[i] := (Finset.mem_filter.mp hi).2
      obtain ⟨h12, h13, h23⟩ := ac.face_corners_ne i
      have hdir : hasDirEdge ac.C.faces[i] z (succInFace ac.C.faces[i] z) :=
        hasDirEdge_succ h12 h13 h23 hzm
      have hadj : primalAdj ac.C.intEdges z (succInFace ac.C.faces[i] z) :=
        ac.intVert_face_edge_is_primalAdj hz (Or.inl hdir)
      exact ⟨succInFace ac.C.faces[i] z, (ac.mem_nbrsFinset z _).mpr hadj,
        ac.leftFace_eq_of_hasDirEdge hadj hdir⟩
  have hright : ∑ w ∈ ac.nbrsFinset z, Φ (ac.rightFace z w) = ∑ i ∈ Fz, Φ i := by
    refine Finset.sum_bij (fun w _ => ac.rightFace z w) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro w hw
      have hdir := ac.rightFace_hasDirEdge ((ac.mem_nbrsFinset z w).mp hw)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hasDirEdge_mem hdir).2⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 := ac.rightFace_hasDirEdge ((ac.mem_nbrsFinset z w₁).mp hw₁)
      have h2 := ac.rightFace_hasDirEdge ((ac.mem_nbrsFinset z w₂).mp hw₂)
      simp only [← heq] at h2
      obtain ⟨h12, h13, h23⟩ := ac.face_corners_ne (ac.rightFace z w₁)
      rw [← predInFace_eq_of_hasDirEdge h12 h13 h23 h1, predInFace_eq_of_hasDirEdge h12 h13 h23 h2]
    · intro i hi
      have hzm : memFace z ac.C.faces[i] := (Finset.mem_filter.mp hi).2
      obtain ⟨h12, h13, h23⟩ := ac.face_corners_ne i
      have hdir : hasDirEdge ac.C.faces[i] (predInFace ac.C.faces[i] z) z :=
        hasDirEdge_pred h12 h13 h23 hzm
      have hadj : primalAdj ac.C.intEdges z (predInFace ac.C.faces[i] z) :=
        ac.intVert_face_edge_is_primalAdj hz (Or.inr hdir)
      exact ⟨predInFace ac.C.faces[i] z, (ac.mem_nbrsFinset z _).mpr hadj,
        ac.leftFace_eq_of_hasDirEdge (ac.primalAdj_symm hadj) hdir⟩
  exact hleft.trans hright.symm

/-! ### Exact Planar Face Gradients `grad` and Gaussian Curvature Density `kappa` -/

/-- Exact planar gradient `∇Z|_f ∈ E2` of the affine height function on face `i`. -/
@[expose] noncomputable def grad (i : ac.C.FaceIdx) : E2 :=
  let f := ac.C.faces[i]
  let pa := ac.P f.1
  let pb := ac.P f.2.1
  let pc := ac.P f.2.2
  let d1x := pb 0 - pa 0
  let d1y := pb 1 - pa 1
  let d2x := pc 0 - pa 0
  let d2y := pc 1 - pa 1
  let dz1 := ac.Z f.2.1 - ac.Z f.1
  let dz2 := ac.Z f.2.2 - ac.Z f.1
  let D := det2 pa pb pc
  mkE2 ((dz1 * d2y - dz2 * d1y) / D) ((d1x * dz2 - d2x * dz1) / D)

/-- The planar gradient `ac.grad i` reproduces all height differences on face `i`. -/
theorem inner_grad_eq (i : ac.C.FaceIdx) {u v : Fin ac.C.n}
    (hu : memFace u ac.C.faces[i]) (hv : memFace v ac.C.faces[i]) :
    inner ℝ (ac.grad i) (ac.P u - ac.P v) = ac.Z u - ac.Z v := by
  have hD : det2 (ac.P ac.C.faces[i].1) (ac.P ac.C.faces[i].2.1) (ac.P ac.C.faces[i].2.2) ≠ 0 :=
    (ac.face_pos i).ne'
  have hba : inner ℝ (ac.grad i) (ac.P ac.C.faces[i].2.1 - ac.P ac.C.faces[i].1) =
      ac.Z ac.C.faces[i].2.1 - ac.Z ac.C.faces[i].1 := by
    rw [e2_inner]
    unfold grad
    simp only [mkE2_apply_zero, mkE2_apply_one, PiLp.sub_apply]
    field_simp [hD]
    unfold det2; ring
  have hca : inner ℝ (ac.grad i) (ac.P ac.C.faces[i].2.2 - ac.P ac.C.faces[i].1) =
      ac.Z ac.C.faces[i].2.2 - ac.Z ac.C.faces[i].1 := by
    rw [e2_inner]
    unfold grad
    simp only [mkE2_apply_zero, mkE2_apply_one, PiLp.sub_apply]
    field_simp [hD]
    unfold det2; ring
  have hfrom_a : ∀ w : Fin ac.C.n, memFace w ac.C.faces[i] →
      inner ℝ (ac.grad i) (ac.P w - ac.P ac.C.faces[i].1) = ac.Z w - ac.Z ac.C.faces[i].1 := by
    intro w hw
    rcases hw with rfl | rfl | rfl
    · simp
    · exact hba
    · exact hca
  have hsub : ac.P u - ac.P v = (ac.P u - ac.P ac.C.faces[i].1) - (ac.P v - ac.P ac.C.faces[i].1) := by abel
  rw [hsub, inner_sub_right, hfrom_a u hu, hfrom_a v hv]
  ring

/-- Along any interior edge `(z, w)`, the left and right face gradients agree in the edge direction. -/
theorem inner_grad_edge_eq {z w : Fin ac.C.n} (h : primalAdj ac.C.intEdges z w) :
    inner ℝ (ac.grad (ac.leftFace z w)) (ac.P w - ac.P z) =
      inner ℝ (ac.grad (ac.rightFace z w)) (ac.P w - ac.P z) := by
  obtain ⟨hzL, hwL⟩ := hasDirEdge_mem (ac.leftFace_hasDirEdge h)
  obtain ⟨hwR, hzR⟩ := hasDirEdge_mem (ac.rightFace_hasDirEdge h)
  rw [ac.inner_grad_eq _ hwL hzL, ac.inner_grad_eq _ hwR hzR]

/-- Exact Gaussian curvature density `κ_z = ½ ∑_{w ~ z} det2(0, G_{R(z,w)}, G_{L(z,w)})`
(signed area of the Maxwell dual polygon at vertex `z`). -/
@[expose] noncomputable def kappa (z : Fin ac.C.n) : ℝ :=
  (1 / 2 : ℝ) * ∑ w ∈ ac.nbrsFinset z,
    det2 0 (ac.grad (ac.rightFace z w)) (ac.grad (ac.leftFace z w))

/-- Exact metric match between `flat t (ac.grad i) ∘ ac.P` and the 3D embedded face `ac.pts F s`. -/
theorem dist_flat_eq_dist_pts (F : CapFrame) (s : ℝ) (i : ac.C.FaceIdx)
    {u v : Fin ac.C.n} (hu : memFace u ac.C.faces[i]) (hv : memFace v ac.C.faces[i]) :
    dist (flat (s ^ 2) (ac.grad i) (ac.P u)) (flat (s ^ 2) (ac.grad i) (ac.P v)) =
      dist (ac.pts F s u) (ac.pts F s v) := by
  have hsq : dist (flat (s ^ 2) (ac.grad i) (ac.P u)) (flat (s ^ 2) (ac.grad i) (ac.P v)) ^ 2 =
      dist (ac.pts F s u) (ac.pts F s v) ^ 2 := by
    rw [dist_sq_flat (sq_nonneg s), ac.inner_grad_eq i hu hv, ac.dist_sq_pts F s u v]
  nlinarith [dist_nonneg (x := flat (s ^ 2) (ac.grad i) (ac.P u)) (y := flat (s ^ 2) (ac.grad i) (ac.P v)),
    dist_nonneg (x := ac.pts F s u) (y := ac.pts F s v)]

/-- Exact positive orientation of every flattened face for `t ≥ 0`. -/
theorem det2_flat_face_pos {t : ℝ} (ht : 0 ≤ t) (i : ac.C.FaceIdx) :
    0 < det2 (flat t (ac.grad i) (ac.P ac.C.faces[i].1))
             (flat t (ac.grad i) (ac.P ac.C.faces[i].2.1))
             (flat t (ac.grad i) (ac.P ac.C.faces[i].2.2)) := by
  rw [det2_flat]
  have hk : 0 ≤ flatK t (ac.grad i) := flatK_nonneg ht (ac.grad i)
  have h1 : 0 < 1 + flatK t (ac.grad i) * ‖ac.grad i‖ ^ 2 := by positivity
  exact mul_pos h1 (ac.face_pos i)

/-! ### Cut Subtree Helpers for Any Rim-Rooted Spanning Forest -/

/-- Cut subtree `S_x = {z | IsAncestor rimVerts par x z}` of vertex `x` under `par`. -/
@[expose] noncomputable def subtree (par : Fin ac.C.n → Fin ac.C.n) (x : Fin ac.C.n) :
    Finset (Fin ac.C.n) := by
  classical
  exact Finset.univ.filter fun z : Fin ac.C.n => FinGraph.IsAncestor ac.C.rimVerts par x z

theorem mem_subtree_iff (par : Fin ac.C.n → Fin ac.C.n) (x z : Fin ac.C.n) :
    z ∈ ac.subtree par x ↔ FinGraph.IsAncestor ac.C.rimVerts par x z := by
  classical
  simp [subtree]

theorem self_mem_subtree (par : Fin ac.C.n → Fin ac.C.n) (x : Fin ac.C.n) :
    x ∈ ac.subtree par x := by
  rw [ac.mem_subtree_iff]; exact Relation.ReflTransGen.refl

theorem mem_subtree_interior {par : Fin ac.C.n → Fin ac.C.n} {x z : Fin ac.C.n}
    (hx : ac.C.nRim ≤ x.val) (hz : z ∈ ac.subtree par x) : ac.C.nRim ≤ z.val := by
  rw [ac.mem_subtree_iff] at hz
  cases hz using Relation.ReflTransGen.head_induction_on with
  | refl => exact hx
  | head hstep _ _ =>
    have hnot : z ∉ ac.C.rimVerts := hstep.1
    rw [ac.C.mem_rimVerts] at hnot
    omega

theorem par_not_mem_subtree {par : Fin ac.C.n → Fin ac.C.n} (hpar : ac.C.IsRimForest par)
    {x : Fin ac.C.n} (hx : ac.C.nRim ≤ x.val) :
    par x ∉ ac.subtree par x := by
  intro hmem
  rw [ac.mem_subtree_iff] at hmem
  -- If `par x` reaches `x` via non-rim steps, then `x` lies on a non-rim cycle, contradicting `IsRimForest`!
  have hcycle : ∃ d > 0, par^[d] x = x := by
    have hwalk : ∀ a b, Relation.ReflTransGen (fun u v => u ∉ ac.C.rimVerts ∧ v = par u) a b →
        ∃ d : ℕ, par^[d] a = b := by
      intro a b h
      induction h with
      | refl => exact ⟨0, rfl⟩
      | tail _ hstep ih =>
        rcases ih with ⟨d, hd⟩
        exact ⟨d + 1, by rw [Function.iterate_succ_apply', hd, hstep.2]⟩
    obtain ⟨d, hd⟩ := hwalk (par x) x hmem
    exact ⟨d + 1, Nat.succ_pos d, by rwa [Function.iterate_succ_apply]⟩
  obtain ⟨d, hdpos, hdx⟩ := hcycle
  have hmod : ∀ m : ℕ, par^[m * d] x = x := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hdx]
  obtain ⟨k, _, hk⟩ := hpar.2.2 x
  have hfix : ∀ j : ℕ, par^[j] (par^[k] x) = par^[k] x := by
    intro j; induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      exact hpar.1 _ hk
  have heq : par^[k * d] x = par^[k] x := by
    have hge : k ≤ k * d := Nat.le_mul_of_pos_right k hdpos
    have hadd : k * d = (k * d - k) + k := by omega
    rw [hadd, Function.iterate_add_apply, hfix]
  rw [hmod k] at heq
  rw [heq] at hx
  omega

/-- Every boundary edge `(z, w)` leaving `subtree par x` other than `(x, par x)` is NOT a parent edge! -/
theorem not_parentEdge_of_subtree_boundary {par : Fin ac.C.n → Fin ac.C.n}
    (hpar : ac.C.IsRimForest par) {x z w : Fin ac.C.n} (hx : ac.C.nRim ≤ x.val)
    (hz : z ∈ ac.subtree par x) (hw : w ∉ ac.subtree par x)
    (hne : (z, w) ≠ (x, par x)) :
    par z ≠ w ∧ par w ≠ z := by
  constructor
  · intro hpz
    by_cases hzx : z = x
    · exact hne (Prod.ext hzx (hpz.symm.trans (by rw [hzx])))
    · rw [ac.mem_subtree_iff] at hz hw
      cases hz using Relation.ReflTransGen.head_induction_on with
      | refl => exact hzx rfl
      | head hstep hrest _ =>
        rw [hstep.2, hpz] at hrest
        exact hw hrest
  · intro hpw
    by_cases hwr : w.val < ac.C.nRim
    · have hfix : par w = w := hpar.1 w hwr
      have hzw : z = w := hpw.symm.trans hfix
      have hzi := ac.mem_subtree_interior hx hz
      rw [hzw] at hzi
      omega
    · have hwR : w ∉ ac.C.rimVerts := by rw [ac.C.mem_rimVerts]; omega
      rw [ac.mem_subtree_iff] at hz hw
      exact hw (Relation.ReflTransGen.head ⟨hwR, hpw.symm⟩ hz)

/-! ### Canonical Geometric Constants of `AsymptoticCap` -/

/-- Upper bound `Rmax ≥ 1` on `‖ac.P v‖` for all vertices `v`. -/
@[expose] noncomputable def Rmax : ℝ :=
  1 + ∑ v : Fin ac.C.n, ‖ac.P v‖

theorem one_le_Rmax : 1 ≤ ac.Rmax := by
  unfold Rmax
  have : 0 ≤ ∑ v : Fin ac.C.n, ‖ac.P v‖ := Finset.sum_nonneg fun v _ => norm_nonneg _
  linarith

theorem Rmax_pos : 0 < ac.Rmax := lt_of_lt_of_le zero_lt_one ac.one_le_Rmax

theorem norm_P_le (v : Fin ac.C.n) : ‖ac.P v‖ ≤ ac.Rmax := by
  unfold Rmax
  have hle : ‖ac.P v‖ ≤ ∑ u : Fin ac.C.n, ‖ac.P u‖ :=
    Finset.single_le_sum (fun u _ => norm_nonneg _) (Finset.mem_univ v)
  linarith

theorem norm_P_sub_le (u v : Fin ac.C.n) : ‖ac.P u - ac.P v‖ ≤ 2 * ac.Rmax := by
  calc ‖ac.P u - ac.P v‖ ≤ ‖ac.P u‖ + ‖ac.P v‖ := norm_sub_le _ _
    _ ≤ ac.Rmax + ac.Rmax := add_le_add (ac.norm_P_le u) (ac.norm_P_le v)
    _ = 2 * ac.Rmax := by ring

/-- Upper bound `Gmax ≥ 1` on `‖ac.grad i‖` for all faces `i`. -/
@[expose] noncomputable def Gmax : ℝ :=
  1 + ∑ i : ac.C.FaceIdx, ‖ac.grad i‖

theorem one_le_Gmax : 1 ≤ ac.Gmax := by
  unfold Gmax
  have : 0 ≤ ∑ i : ac.C.FaceIdx, ‖ac.grad i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  linarith

theorem Gmax_pos : 0 < ac.Gmax := lt_of_lt_of_le zero_lt_one ac.one_le_Gmax

theorem norm_grad_le (i : ac.C.FaceIdx) : ‖ac.grad i‖ ≤ ac.Gmax := by
  unfold Gmax
  have hle : ‖ac.grad i‖ ≤ ∑ j : ac.C.FaceIdx, ‖ac.grad j‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  linarith

/-- Upper bound `Kmax ≥ 1` on `∑ z, |ac.kappa z|`. -/
@[expose] noncomputable def Kmax : ℝ :=
  1 + ∑ z : Fin ac.C.n, |ac.kappa z|

theorem one_le_Kmax : 1 ≤ ac.Kmax := by
  unfold Kmax
  have : 0 ≤ ∑ z : Fin ac.C.n, |ac.kappa z| := Finset.sum_nonneg fun z _ => abs_nonneg _
  linarith

theorem Kmax_pos : 0 < ac.Kmax := lt_of_lt_of_le zero_lt_one ac.one_le_Kmax

theorem sum_abs_kappa_le (S : Finset (Fin ac.C.n)) :
    ∑ z ∈ S, |ac.kappa z| ≤ ac.Kmax := by
  unfold Kmax
  have hle : ∑ z ∈ S, |ac.kappa z| ≤ ∑ z : Fin ac.C.n, |ac.kappa z| :=
    Finset.sum_le_univ_sum_of_nonneg fun z => abs_nonneg _
  linarith

/-- Positive lower bound `Dmin > 0` on `det2` of every face of `ac`. -/
@[expose] noncomputable def Dmin : ℝ :=
  Finset.univ.inf' (show (Finset.univ : Finset ac.C.FaceIdx).Nonempty from
      ⟨⟨0, ac.C.faces_nonempty⟩, Finset.mem_univ _⟩)
    fun i : ac.C.FaceIdx => det2 (ac.P ac.C.faces[i].1) (ac.P ac.C.faces[i].2.1) (ac.P ac.C.faces[i].2.2)

theorem Dmin_pos : 0 < ac.Dmin := by
  unfold Dmin
  exact (Finset.lt_inf'_iff _).mpr fun i _ => ac.face_pos i

theorem Dmin_le_det2 (i : ac.C.FaceIdx) :
    ac.Dmin ≤ det2 (ac.P ac.C.faces[i].1) (ac.P ac.C.faces[i].2.1) (ac.P ac.C.faces[i].2.2) := by
  unfold Dmin
  exact Finset.inf'_le _ (Finset.mem_univ i)

/-- Positive lower bound `Lmin > 0` on `‖ac.P u - ac.P v‖` over all distinct vertices `u ≠ v`. -/
@[expose] noncomputable def Lmin : ℝ :=
  (Finset.univ.filter fun p : Fin ac.C.n × Fin ac.C.n => p.1 ≠ p.2).inf'
    (show (Finset.univ.filter fun p : Fin ac.C.n × Fin ac.C.n => p.1 ≠ p.2).Nonempty by
      have hn : 3 ≤ ac.C.n := le_trans ac.C.nRim_ge ac.C.nRim_le
      refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
      simp)
    fun p => ‖ac.P p.1 - ac.P p.2‖

theorem Lmin_pos : 0 < ac.Lmin := by
  unfold Lmin
  exact (Finset.lt_inf'_iff _).mpr fun p hp =>
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => (Finset.mem_filter.mp hp).2 (ac.P_inj h)))

theorem Lmin_le_norm_sub {u v : Fin ac.C.n} (h : u ≠ v) :
    ac.Lmin ≤ ‖ac.P u - ac.P v‖ := by
  unfold Lmin
  exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), h⟩)

/-- Number of faces cast to `ℝ` (at least `1`). -/
@[expose] noncomputable def mFaces : ℝ := (ac.C.faces.length : ℝ)

theorem one_le_mFaces : 1 ≤ ac.mFaces := by
  unfold mFaces
  exact_mod_cast ac.C.faces_nonempty

/-- Number of vertices cast to `ℝ` (at least `3`). -/
@[expose] noncomputable def nVerts : ℝ := (ac.C.n : ℝ)

theorem three_le_nVerts : 3 ≤ ac.nVerts := by
  unfold nVerts
  have : 3 ≤ ac.C.n := le_trans ac.C.nRim_ge ac.C.nRim_le
  exact_mod_cast this

end AsymptoticCap

end Durer.Asymptotic

end
