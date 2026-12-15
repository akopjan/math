module

public import Durer.Asymptotic.FlatCap
public import Durer.Finite3D.Rigid2D
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-!
# Asymptotic Frames, Unfolding Drift, First-Order Subtree Identity, and 3D Angle Defect

For ANY `AsymptoticCap` `ac`, ANY orthonormal 3D `CapFrame` `F`, and ANY height scale `s > 0`
(`t = s²`):
1. **Normalized Frame Extraction (`exists_frames_of_nonoverlapping`):**
   From ANY connected, non-overlapping development `φ` of `ac.capFaceFinsets F s`, extracts
   a rim-rooted spanning forest `par` (via `CapComplex.cap_rimForest_of_isConnected`) and
   per-face orientation-preserving `Rigid2D` frames `Φ : ac.C.FaceIdx → Rigid2D` with exact
   `O(s²)` bounds `rotErr (Φ i).θ ≤ C_rot * s²` and `‖(Φ i).t‖ ≤ C_tau * s²`, plus the
   **`O(s²)` unfolded vertex position drift bound (`unfolded_pos_drift_le`)**.
2. **First-Order Velocity Field & Subtree Identity (`CapFrames.subtree_identity`):**
   Proves the exact algebraic Vertex Identity (`∑_{w ~ z} B z w p = κ_z • rot90 (p - P z)`),
   the `O(t)` Hinge Vanishing bound, and the universal `O(t)` Subtree Identity for every
   interior vertex `x`.
3. **3D Angle Defect Asymptotics (`angleDefect_asymptotic`):**
   Proves `|K_z(s) - s² * ac.kappa z| ≤ C_K * s⁴` for all `0 < s ≤ s₁` using the exact
   isometric flattening `flat (s²) (ac.grad f)` and `half_gamma`.
-/

namespace Durer.Asymptotic

open Durer.Finite3D

namespace AsymptoticCap

variable (ac : AsymptoticCap)

/-! ## Section 1: Explicit Uniform Asymptotic Constants -/

/-- Uniform rotation-error coefficient `C_rot = m * Gmax² ≥ 1`. -/
@[expose] noncomputable def C_rot : ℝ := ac.mFaces * ac.Gmax ^ 2

/-- Uniform translation-error coefficient `C_tau = 2 * m * Gmax² * Rmax ≥ 2`. -/
@[expose] noncomputable def C_tau : ℝ := 2 * ac.mFaces * ac.Gmax ^ 2 * ac.Rmax

/-- Uniform unfolded position drift coefficient `C_pos`. -/
@[expose] noncomputable def C_pos : ℝ :=
  ac.C_rot * ac.Rmax + ac.C_tau + ac.Gmax ^ 2 * ac.Rmax

/-- Uniform velocity-approximation error coefficient `C_V = 2 * C_rot² * Rmax`. -/
@[expose] noncomputable def C_V : ℝ := 2 * ac.C_rot ^ 2 * ac.Rmax

/-- Uniform hinged-edge field error coefficient `C_B = (2 + 8 * Rmax / Lmin) * C_V`. -/
@[expose] noncomputable def C_B : ℝ := (2 + 8 * ac.Rmax / ac.Lmin) * ac.C_V

/-- Uniform subtree-identity error coefficient `C_S = n² * C_B`. -/
@[expose] noncomputable def C_S : ℝ := ac.nVerts ^ 2 * ac.C_B

theorem one_le_C_rot : 1 ≤ ac.C_rot := by
  unfold C_rot
  have h1 := ac.one_le_mFaces
  have h2 := ac.one_le_Gmax
  nlinarith

theorem Gmax_sq_le_C_rot : ac.Gmax ^ 2 ≤ ac.C_rot := by
  unfold C_rot
  have h1 := ac.one_le_mFaces
  nlinarith [sq_nonneg ac.Gmax]

theorem C_rot_pos : 0 < ac.C_rot := lt_of_lt_of_le zero_lt_one ac.one_le_C_rot

theorem C_tau_pos : 0 < ac.C_tau := by
  unfold C_tau
  have := ac.one_le_mFaces; have := ac.one_le_Gmax; have := ac.one_le_Rmax
  positivity

theorem C_pos_pos : 0 < ac.C_pos := by
  unfold C_pos
  have := ac.C_rot_pos; have := ac.C_tau_pos; have := ac.Gmax_pos; have := ac.Rmax_pos
  positivity

theorem C_V_pos : 0 < ac.C_V := by
  unfold C_V
  have := ac.C_rot_pos; have := ac.Rmax_pos
  positivity

theorem C_B_pos : 0 < ac.C_B := by
  unfold C_B
  have := ac.C_V_pos; have := ac.Rmax_pos; have := ac.Lmin_pos
  positivity

theorem C_S_pos : 0 < ac.C_S := by
  unfold C_S
  have := ac.C_B_pos; have := ac.three_le_nVerts
  positivity

/-! ## Section 2: One-Step Frame Propagation Across a Hinged Edge -/

/-- Exact `O(t)` one-step propagation of rotation error and translation norm across a hinged edge. -/
theorem trans_step {t : ℝ} (ht : 0 ≤ t) {Φf Φg : Rigid2D} {Gf Gg pu pv : E2}
    (hGf : ‖Gf‖ ≤ ac.Gmax) (hGg : ‖Gg‖ ≤ ac.Gmax)
    (hpu : ‖pu‖ ≤ ac.Rmax) (huv : pu ≠ pv)
    (eu : Φf.apply (flat t Gf pu) = Φg.apply (flat t Gg pu))
    (ev : Φf.apply (flat t Gf pv) = Φg.apply (flat t Gg pv)) :
    rotErr Φg.θ ≤ rotErr Φf.θ + ac.Gmax ^ 2 * t ∧
    ‖Φg.t‖ ≤ ‖Φf.t‖ + 2 * ac.Gmax ^ 2 * ac.Rmax * t := by
  set d := pv - pu
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr huv.symm
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  set A := flat t Gf d
  set B := flat t Gg d
  have hAB : rot2 Φf.θ A = rot2 Φg.θ B := by
    have hsub : Φf.apply (flat t Gf pv) - Φf.apply (flat t Gf pu) =
        Φg.apply (flat t Gg pv) - Φg.apply (flat t Gg pu) := by rw [eu, ev]
    rw [Rigid2D.apply_sub, Rigid2D.apply_sub, ← flat_sub, ← flat_sub] at hsub
    exact hsub
  have hBd : ‖d‖ ≤ ‖B‖ := norm_flat_ge ht Gg d
  have hBpos : 0 < ‖B‖ := lt_of_lt_of_le hd_pos hBd
  have hAmB : ‖A - B‖ ≤ ac.Gmax ^ 2 * t * ‖d‖ := by
    have hsplit : A - B = (flat t Gf d - d) - (flat t Gg d - d) := by abel
    rw [hsplit]
    have h1 := norm_flat_sub_le ht Gf d
    have h2 := norm_flat_sub_le ht Gg d
    have hGf2 : ‖Gf‖ ^ 2 ≤ ac.Gmax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hGf 2
    have hGg2 : ‖Gg‖ ^ 2 ≤ ac.Gmax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hGg 2
    calc ‖(flat t Gf d - d) - (flat t Gg d - d)‖
        ≤ ‖flat t Gf d - d‖ + ‖flat t Gg d - d‖ := norm_sub_le _ _
      _ ≤ (t / 2) * ‖Gf‖ ^ 2 * ‖d‖ + (t / 2) * ‖Gg‖ ^ 2 * ‖d‖ := add_le_add h1 h2
      _ ≤ (t / 2) * ac.Gmax ^ 2 * ‖d‖ + (t / 2) * ac.Gmax ^ 2 * ‖d‖ := by
          gcongr
      _ = ac.Gmax ^ 2 * t * ‖d‖ := by ring
  have hdiff_rot : rotErr (Φg.θ - Φf.θ) ≤ ac.Gmax ^ 2 * t := by
    have h1 : rotErr (Φg.θ - Φf.θ) * ‖B‖ = ‖rot2 Φg.θ B - rot2 Φf.θ B‖ :=
      (norm_rot2_sub_rot2 Φg.θ Φf.θ B).symm
    have h2 : rot2 Φg.θ B - rot2 Φf.θ B = rot2 Φf.θ (A - B) := by
      rw [← hAB, rot2_sub_vec]
    have h3 : rotErr (Φg.θ - Φf.θ) * ‖B‖ ≤ ac.Gmax ^ 2 * t * ‖B‖ := by
      rw [h1, h2, rot2_norm]
      calc ‖A - B‖ ≤ ac.Gmax ^ 2 * t * ‖d‖ := hAmB
        _ ≤ ac.Gmax ^ 2 * t * ‖B‖ := by
            have : 0 ≤ ac.Gmax ^ 2 * t := by positivity
            exact mul_le_mul_of_nonneg_left hBd this
    exact le_of_mul_le_mul_right h3 hBpos
  have hrot_symm : rotErr (Φf.θ - Φg.θ) = rotErr (Φg.θ - Φf.θ) := by
    have hsq : rotErr (Φf.θ - Φg.θ) ^ 2 = rotErr (Φg.θ - Φf.θ) ^ 2 := by
      rw [rotErr_sq, rotErr_sq, show Φf.θ - Φg.θ = -(Φg.θ - Φf.θ) by ring, Real.cos_neg]
    nlinarith [rotErr_nonneg (Φf.θ - Φg.θ), rotErr_nonneg (Φg.θ - Φf.θ)]
  refine ⟨le_trans (rotErr_triangle Φf.θ Φg.θ) (by linarith), ?_⟩
  have htau_eq : Φg.t = Φf.t +
      (rot2 Φf.θ (flat t Gf pu - pu) - rot2 Φg.θ (flat t Gg pu - pu) +
       (rot2 Φf.θ pu - rot2 Φg.θ pu)) := by
    unfold Rigid2D.apply at eu
    have h1 : rot2 Φf.θ (flat t Gf pu) = rot2 Φf.θ (flat t Gf pu - pu) + rot2 Φf.θ pu := by
      rw [← rot2_add_vec, sub_add_cancel]
    have h2 : rot2 Φg.θ (flat t Gg pu) = rot2 Φg.θ (flat t Gg pu - pu) + rot2 Φg.θ pu := by
      rw [← rot2_add_vec, sub_add_cancel]
    rw [h1, h2] at eu
    have := eq_sub_of_add_eq' eu.symm
    rw [this]; abel
  have hGf2 : ‖Gf‖ ^ 2 ≤ ac.Gmax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hGf 2
  have hGg2 : ‖Gg‖ ^ 2 ≤ ac.Gmax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hGg 2
  have hb1 : ‖rot2 Φf.θ (flat t Gf pu - pu)‖ ≤ (t / 2) * ac.Gmax ^ 2 * ac.Rmax := by
    rw [rot2_norm]
    calc ‖flat t Gf pu - pu‖ ≤ (t / 2) * ‖Gf‖ ^ 2 * ‖pu‖ := norm_flat_sub_le ht Gf pu
      _ ≤ (t / 2) * ac.Gmax ^ 2 * ac.Rmax := by gcongr
  have hb2 : ‖rot2 Φg.θ (flat t Gg pu - pu)‖ ≤ (t / 2) * ac.Gmax ^ 2 * ac.Rmax := by
    rw [rot2_norm]
    calc ‖flat t Gg pu - pu‖ ≤ (t / 2) * ‖Gg‖ ^ 2 * ‖pu‖ := norm_flat_sub_le ht Gg pu
      _ ≤ (t / 2) * ac.Gmax ^ 2 * ac.Rmax := by gcongr
  have hb3 : ‖rot2 Φf.θ pu - rot2 Φg.θ pu‖ ≤ ac.Gmax ^ 2 * ac.Rmax * t := by
    rw [norm_rot2_sub_rot2, hrot_symm]
    calc rotErr (Φg.θ - Φf.θ) * ‖pu‖ ≤ (ac.Gmax ^ 2 * t) * ac.Rmax :=
          mul_le_mul hdiff_rot hpu (norm_nonneg _) (by positivity)
      _ = ac.Gmax ^ 2 * ac.Rmax * t := by ring
  rw [htau_eq]
  calc ‖Φf.t + (rot2 Φf.θ (flat t Gf pu - pu) - rot2 Φg.θ (flat t Gg pu - pu) +
          (rot2 Φf.θ pu - rot2 Φg.θ pu))‖
      ≤ ‖Φf.t‖ + ‖rot2 Φf.θ (flat t Gf pu - pu) - rot2 Φg.θ (flat t Gg pu - pu) +
          (rot2 Φf.θ pu - rot2 Φg.θ pu)‖ := norm_add_le _ _
    _ ≤ ‖Φf.t‖ + (‖rot2 Φf.θ (flat t Gf pu - pu) - rot2 Φg.θ (flat t Gg pu - pu)‖ +
          ‖rot2 Φf.θ pu - rot2 Φg.θ pu‖) := add_le_add le_rfl (norm_add_le _ _)
    _ ≤ ‖Φf.t‖ + ((‖rot2 Φf.θ (flat t Gf pu - pu)‖ + ‖rot2 Φg.θ (flat t Gg pu - pu)‖) +
          ‖rot2 Φf.θ pu - rot2 Φg.θ pu‖) :=
        add_le_add le_rfl (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ‖Φf.t‖ + (((t / 2) * ac.Gmax ^ 2 * ac.Rmax + (t / 2) * ac.Gmax ^ 2 * ac.Rmax) +
          ac.Gmax ^ 2 * ac.Rmax * t) := by linarith
    _ = ‖Φf.t‖ + 2 * ac.Gmax ^ 2 * ac.Rmax * t := by ring

end AsymptoticCap

/-! ## Section 3: Normalized Per-Face Frames (`CapFrames`) and First-Order Theory -/

/-- Per-face `Rigid2D` frames for a non-overlapping connected development of `ac` at height-squared
`t = s² > 0` with rim-rooted spanning forest `par`. -/
structure CapFrames (ac : AsymptoticCap) (t : ℝ) (par : Fin ac.C.n → Fin ac.C.n) where
  Φ : ac.C.FaceIdx → Rigid2D
  hrot : ∀ i : ac.C.FaceIdx, rotErr (Φ i).θ ≤ ac.C_rot * t
  htau : ∀ i : ac.C.FaceIdx, ‖(Φ i).t‖ ≤ ac.C_tau * t
  hinge : ∀ u v : Fin ac.C.n, primalAdj ac.C.intEdges u v →
    par u ≠ v → par v ≠ u →
    (Φ (ac.leftFace u v)).apply (flat t (ac.grad (ac.leftFace u v)) (ac.P u)) =
      (Φ (ac.rightFace u v)).apply (flat t (ac.grad (ac.rightFace u v)) (ac.P u)) ∧
    (Φ (ac.leftFace u v)).apply (flat t (ac.grad (ac.leftFace u v)) (ac.P v)) =
      (Φ (ac.rightFace u v)).apply (flat t (ac.grad (ac.rightFace u v)) (ac.P v))

namespace CapFrames

variable {ac : AsymptoticCap} {t : ℝ} {par : Fin ac.C.n → Fin ac.C.n}

/-- Unfolded planar position of planar point `p` in face `i`'s frame. -/
@[expose] noncomputable def X (fr : CapFrames ac t par) (i : ac.C.FaceIdx) (p : E2) : E2 :=
  (fr.Φ i).apply (flat t (ac.grad i) p)

theorem X_sub (fr : CapFrames ac t par) (i : ac.C.FaceIdx) (p q : E2) :
    fr.X i p - fr.X i q = rot2 (fr.Φ i).θ (flat t (ac.grad i) (p - q)) := by
  unfold X
  rw [Rigid2D.apply_sub, flat_sub]

theorem X_affine (fr : CapFrames ac t par) (i : ac.C.FaceIdx) (p q : E2) (l : ℝ) :
    fr.X i (p + l • (q - p)) = fr.X i p + l • (fr.X i q - fr.X i p) := by
  rw [fr.X_sub]
  unfold X Rigid2D.apply
  rw [flat_add, flat_smul, flat_sub, rot2_add_vec, rot2_smul]
  abel

theorem X_affine3 (fr : CapFrames ac t par) (i : ac.C.FaceIdx) (a b c : E2)
    (la lb lc : ℝ) (hsum : la + lb + lc = 1) :
    fr.X i (la • a + lb • b + lc • c) = la • fr.X i a + lb • fr.X i b + lc • fr.X i c := by
  unfold X
  rw [flat_add, flat_add, flat_smul, flat_smul, flat_smul,
    (fr.Φ i).apply_affine_comb _ _ _ la lb lc hsum]

theorem det2_X (fr : CapFrames ac t par) (i : ac.C.FaceIdx) (a b c : E2) :
    det2 (fr.X i a) (fr.X i b) (fr.X i c) =
      (1 + flatK t (ac.grad i) * ‖ac.grad i‖ ^ 2) * det2 a b c := by
  unfold X
  rw [(fr.Φ i).det2_apply, det2_flat]

/-- **`O(s²)` Unfolded Position Drift Bound:**
For every face `i` and every planar point `p` with `‖p‖ ≤ Rmax` (and `0 ≤ t`),
`‖X_i(p) - p‖ ≤ C_pos * t`. -/
theorem norm_X_sub_le (fr : CapFrames ac t par) (ht0 : 0 ≤ t)
    (i : ac.C.FaceIdx) {p : E2} (hp : ‖p‖ ≤ ac.Rmax) :
    ‖fr.X i p - p‖ ≤ ac.C_pos * t := by
  have hsplit : fr.X i p - p =
      (rot2 (fr.Φ i).θ (flat t (ac.grad i) p - p)) +
      (rot2 (fr.Φ i).θ p - p) + (fr.Φ i).t := by
    unfold X Rigid2D.apply
    rw [rot2_sub_vec]
    abel
  rw [hsplit]
  have h1 : ‖rot2 (fr.Φ i).θ (flat t (ac.grad i) p - p)‖ ≤ (t / 2) * ac.Gmax ^ 2 * ac.Rmax := by
    rw [rot2_norm]
    have hG2 : ‖ac.grad i‖ ^ 2 ≤ ac.Gmax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (ac.norm_grad_le i) 2
    calc ‖flat t (ac.grad i) p - p‖ ≤ (t / 2) * ‖ac.grad i‖ ^ 2 * ‖p‖ := norm_flat_sub_le ht0 _ p
      _ ≤ (t / 2) * ac.Gmax ^ 2 * ac.Rmax := by gcongr
  have h2 : ‖rot2 (fr.Φ i).θ p - p‖ ≤ ac.C_rot * ac.Rmax * t := by
    rw [norm_rot2_sub_eq_rotErr]
    have hCr := ac.C_rot_pos
    calc rotErr (fr.Φ i).θ * ‖p‖ ≤ (ac.C_rot * t) * ac.Rmax :=
          mul_le_mul (fr.hrot i) hp (norm_nonneg _) (by positivity)
      _ = ac.C_rot * ac.Rmax * t := by ring
  have h3 : ‖(fr.Φ i).t‖ ≤ ac.C_tau * t := fr.htau i
  have hGpos : 0 ≤ ac.Gmax ^ 2 * ac.Rmax * t := by
    have := ac.Rmax_pos; positivity
  unfold AsymptoticCap.C_pos
  calc ‖rot2 (fr.Φ i).θ (flat t (ac.grad i) p - p) + (rot2 (fr.Φ i).θ p - p) + (fr.Φ i).t‖
      ≤ ‖rot2 (fr.Φ i).θ (flat t (ac.grad i) p - p) + (rot2 (fr.Φ i).θ p - p)‖ + ‖(fr.Φ i).t‖ :=
        norm_add_le _ _
    _ ≤ (‖rot2 (fr.Φ i).θ (flat t (ac.grad i) p - p)‖ + ‖rot2 (fr.Φ i).θ p - p‖) + ‖(fr.Φ i).t‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ((t / 2) * ac.Gmax ^ 2 * ac.Rmax + ac.C_rot * ac.Rmax * t) + ac.C_tau * t := by linarith
    _ ≤ (ac.C_rot * ac.Rmax + ac.C_tau + ac.Gmax ^ 2 * ac.Rmax) * t := by nlinarith

/-- Linear-part perturbation bound `‖rot2 θ_i (flat t G_i δ) - δ‖ ≤ (C_rot + Gmax²) * t * ‖δ‖`. -/
theorem norm_lin_sub_le (fr : CapFrames ac t par) (ht0 : 0 ≤ t)
    (i : ac.C.FaceIdx) (δ : E2) :
    ‖rot2 (fr.Φ i).θ (flat t (ac.grad i) δ) - δ‖ ≤ (ac.C_rot + ac.Gmax ^ 2) * t * ‖δ‖ := by
  have hsplit : rot2 (fr.Φ i).θ (flat t (ac.grad i) δ) - δ =
      rot2 (fr.Φ i).θ (flat t (ac.grad i) δ - δ) + (rot2 (fr.Φ i).θ δ - δ) := by
    rw [rot2_sub_vec]; abel
  rw [hsplit]
  have hG2 : ‖ac.grad i‖ ^ 2 ≤ ac.Gmax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (ac.norm_grad_le i) 2
  have h1 : ‖rot2 (fr.Φ i).θ (flat t (ac.grad i) δ - δ)‖ ≤ (t / 2) * ac.Gmax ^ 2 * ‖δ‖ := by
    rw [rot2_norm]
    calc ‖flat t (ac.grad i) δ - δ‖ ≤ (t / 2) * ‖ac.grad i‖ ^ 2 * ‖δ‖ := norm_flat_sub_le ht0 _ δ
      _ ≤ (t / 2) * ac.Gmax ^ 2 * ‖δ‖ := by gcongr
  have h2 : ‖rot2 (fr.Φ i).θ δ - δ‖ ≤ ac.C_rot * t * ‖δ‖ := by
    rw [norm_rot2_sub_eq_rotErr]
    exact mul_le_mul_of_nonneg_right (fr.hrot i) (norm_nonneg _)
  have hnn : 0 ≤ t * ac.Gmax ^ 2 * ‖δ‖ := by positivity
  calc ‖rot2 (fr.Φ i).θ (flat t (ac.grad i) δ - δ) + (rot2 (fr.Φ i).θ δ - δ)‖
      ≤ ‖rot2 (fr.Φ i).θ (flat t (ac.grad i) δ - δ)‖ + ‖rot2 (fr.Φ i).θ δ - δ‖ := norm_add_le _ _
    _ ≤ (t / 2) * ac.Gmax ^ 2 * ‖δ‖ + ac.C_rot * t * ‖δ‖ := add_le_add h1 h2
    _ ≤ (ac.C_rot + ac.Gmax ^ 2) * t * ‖δ‖ := by nlinarith

/-- Rescaled displacement velocity `V_i(p) = (X_i(p) - p) / t`. -/
@[expose] noncomputable def V (fr : CapFrames ac t par) (i : ac.C.FaceIdx) (p : E2) : E2 :=
  (1 / t) • (fr.X i p - p)

/-- Infinitesimal rotation rate `ω_i = sin(θ_i) / t`. -/
@[expose] noncomputable def ω (fr : CapFrames ac t par) (i : ac.C.FaceIdx) : ℝ :=
  Real.sin (fr.Φ i).θ / t

/-- First-order affine velocity field `U_i(p) = ½ ⟪G_i, p⟫ G_i + τ_i / t + ω_i · rot90(p)`. -/
@[expose] noncomputable def U (fr : CapFrames ac t par) (i : ac.C.FaceIdx) (p : E2) : E2 :=
  (1 / 2 * inner ℝ (ac.grad i) p) • ac.grad i + (1 / t) • (fr.Φ i).t + (fr.ω i) • rot90 p

theorem U_sub (fr : CapFrames ac t par) (i : ac.C.FaceIdx) (p q : E2) :
    fr.U i p - fr.U i q =
      (1 / 2 * inner ℝ (ac.grad i) (p - q)) • ac.grad i + (fr.ω i) • rot90 (p - q) := by
  unfold U
  rw [inner_sub_right, mul_sub, sub_smul, rot90_sub, smul_sub]
  abel

/-- **First-Order Velocity Approximation (`V_sub_U`):**
For ALL `t > 0` and `‖p‖ ≤ Rmax`, `‖V_i(p) - U_i(p)‖ ≤ C_V * t`! -/
theorem V_sub_U (fr : CapFrames ac t par) (ht0 : 0 < t) (i : ac.C.FaceIdx)
    {p : E2} (hp : ‖p‖ ≤ ac.Rmax) :
    ‖fr.V i p - fr.U i p‖ ≤ ac.C_V * t := by
  set θ := (fr.Φ i).θ
  set G := ac.grad i
  set k := flatK t G
  have htne : t ≠ 0 := ht0.ne'
  have hdecomp : t • (fr.V i p - fr.U i p) =
      (Real.cos θ - 1) • p +
      (k * inner ℝ G p) • (rot2 θ G - G) +
      ((k - t / 2) * inner ℝ G p) • G := by
    rw [smul_sub]
    have hV : t • fr.V i p = fr.X i p - p := by
      unfold V; rw [smul_smul, mul_one_div_cancel htne, one_smul]
    have hU : t • fr.U i p =
        (t / 2 * inner ℝ G p) • G + (fr.Φ i).t + Real.sin θ • rot90 p := by
      unfold U ω
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul,
        mul_one_div_cancel htne, one_smul, mul_div_cancel₀ _ htne]
      dsimp only [θ, G]
      congr 2; congr 1; ring
    rw [hV, hU]
    unfold X Rigid2D.apply flat
    dsimp only [θ, G, k]
    have hrot1 := rot2_sub_firstOrder (fr.Φ i).θ p
    rw [rot2_add_vec, rot2_smul, smul_sub, sub_mul, sub_smul (flatK t (ac.grad i) * inner ℝ (ac.grad i) p)]
    rw [← hrot1]
    abel
  have hnorm_t : ‖t • (fr.V i p - fr.U i p)‖ = t * ‖fr.V i p - fr.U i p‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
  have hG : ‖G‖ ≤ ac.Gmax := ac.norm_grad_le i
  have hG2 : ‖G‖ ^ 2 ≤ ac.Gmax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hG 2
  have hG4 : ‖G‖ ^ 4 ≤ ac.Gmax ^ 4 := by
    calc ‖G‖ ^ 4 = (‖G‖ ^ 2) ^ 2 := by ring
      _ ≤ (ac.Gmax ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hG2 2
      _ = ac.Gmax ^ 4 := by ring
  have hin : |inner ℝ G p| ≤ ‖G‖ * ac.Rmax :=
    le_trans (abs_real_inner_le_norm G p) (mul_le_mul_of_nonneg_left hp (norm_nonneg G))
  have hk0 : 0 ≤ k := flatK_nonneg ht0.le G
  have hk1 : k ≤ t / 2 := flatK_le ht0.le G
  have hk2 : |k - t / 2| ≤ t ^ 2 * ‖G‖ ^ 2 / 8 := abs_flatK_sub_le ht0.le G
  have h1 : ‖(Real.cos θ - 1) • p‖ ≤ (ac.C_rot ^ 2 / 2) * ac.Rmax * t ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_cos_sub_one_eq]
    have hre2 : rotErr θ ^ 2 ≤ (ac.C_rot * t) ^ 2 := pow_le_pow_left₀ (rotErr_nonneg _) (fr.hrot i) 2
    have h1a : rotErr θ ^ 2 / 2 ≤ (ac.C_rot * t) ^ 2 / 2 := by linarith
    calc (rotErr θ ^ 2 / 2) * ‖p‖ ≤ ((ac.C_rot * t) ^ 2 / 2) * ac.Rmax :=
          mul_le_mul h1a hp (norm_nonneg _) (by positivity)
      _ = (ac.C_rot ^ 2 / 2) * ac.Rmax * t ^ 2 := by ring
  have h2 : ‖(k * inner ℝ G p) • (rot2 θ G - G)‖ ≤ (ac.C_rot * ac.Gmax ^ 2 / 2) * ac.Rmax * t ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0, norm_rot2_sub_eq_rotErr]
    have h2a : k * |inner ℝ G p| ≤ (t / 2) * (‖G‖ * ac.Rmax) :=
      mul_le_mul hk1 hin (abs_nonneg _) (by positivity)
    have h2b : rotErr θ * ‖G‖ ≤ (ac.C_rot * t) * ‖G‖ :=
      mul_le_mul_of_nonneg_right (fr.hrot i) (norm_nonneg G)
    have hRpos := ac.Rmax_pos
    have hCr := ac.C_rot_pos
    calc k * |inner ℝ G p| * (rotErr θ * ‖G‖)
        ≤ ((t / 2) * (‖G‖ * ac.Rmax)) * ((ac.C_rot * t) * ‖G‖) :=
          mul_le_mul h2a h2b (mul_nonneg (rotErr_nonneg _) (norm_nonneg _)) (by positivity)
      _ = (ac.C_rot * ‖G‖ ^ 2 / 2) * ac.Rmax * t ^ 2 := by ring
      _ ≤ (ac.C_rot * ac.Gmax ^ 2 / 2) * ac.Rmax * t ^ 2 := by
          gcongr
  have h3 : ‖((k - t / 2) * inner ℝ G p) • G‖ ≤ (ac.Gmax ^ 4 / 8) * ac.Rmax * t ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have h3a : |k - t / 2| * |inner ℝ G p| ≤ (t ^ 2 * ‖G‖ ^ 2 / 8) * (‖G‖ * ac.Rmax) :=
      mul_le_mul hk2 hin (abs_nonneg _) (by positivity)
    calc |k - t / 2| * |inner ℝ G p| * ‖G‖
        ≤ ((t ^ 2 * ‖G‖ ^ 2 / 8) * (‖G‖ * ac.Rmax)) * ‖G‖ :=
          mul_le_mul_of_nonneg_right h3a (norm_nonneg G)
      _ = (‖G‖ ^ 4 / 8) * ac.Rmax * t ^ 2 := by ring
      _ ≤ (ac.Gmax ^ 4 / 8) * ac.Rmax * t ^ 2 := by
          have := ac.Rmax_pos; gcongr
  have hG2_le := ac.Gmax_sq_le_C_rot
  have hG4_le : ac.Gmax ^ 4 ≤ ac.C_rot ^ 2 := by
    calc ac.Gmax ^ 4 = (ac.Gmax ^ 2) ^ 2 := by ring
      _ ≤ ac.C_rot ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hG2_le 2
  have htot : t * ‖fr.V i p - fr.U i p‖ ≤ (ac.C_V * t) * t := by
    rw [← hnorm_t, hdecomp]
    calc ‖(Real.cos θ - 1) • p + (k * inner ℝ G p) • (rot2 θ G - G) +
            ((k - t / 2) * inner ℝ G p) • G‖
        ≤ ‖(Real.cos θ - 1) • p + (k * inner ℝ G p) • (rot2 θ G - G)‖ +
            ‖((k - t / 2) * inner ℝ G p) • G‖ := norm_add_le _ _
      _ ≤ (‖(Real.cos θ - 1) • p‖ + ‖(k * inner ℝ G p) • (rot2 θ G - G)‖) +
            ‖((k - t / 2) * inner ℝ G p) • G‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((ac.C_rot ^ 2 / 2) * ac.Rmax * t ^ 2 + (ac.C_rot * ac.Gmax ^ 2 / 2) * ac.Rmax * t ^ 2) +
            (ac.Gmax ^ 4 / 8) * ac.Rmax * t ^ 2 := by linarith
      _ = (ac.C_rot ^ 2 / 2 + ac.C_rot * ac.Gmax ^ 2 / 2 + ac.Gmax ^ 4 / 8) * (ac.Rmax * t ^ 2) := by ring
      _ ≤ (2 * ac.C_rot ^ 2) * (ac.Rmax * t ^ 2) := by
          have hcoef : ac.C_rot ^ 2 / 2 + ac.C_rot * ac.Gmax ^ 2 / 2 + ac.Gmax ^ 4 / 8 ≤
              2 * ac.C_rot ^ 2 := by
            have := ac.C_rot_pos
            nlinarith
          have hr : 0 ≤ ac.Rmax * t ^ 2 := by have := ac.Rmax_pos; positivity
          exact mul_le_mul_of_nonneg_right hcoef hr
      _ = (ac.C_V * t) * t := by unfold AsymptoticCap.C_V; ring
  exact le_of_mul_le_mul_left (by linarith : t * ‖fr.V i p - fr.U i p‖ ≤ t * (ac.C_V * t)) ht0

/-- Rigid edge field `B(z, w, p)` across directed interior edge `z → w`. -/
@[expose] noncomputable def B (fr : CapFrames ac t par) (z w : Fin ac.C.n) (p : E2) : E2 :=
  (fr.U (ac.leftFace z w) (ac.P z) - fr.U (ac.rightFace z w) (ac.P z)) +
    (fr.ω (ac.leftFace z w) - fr.ω (ac.rightFace z w) +
      (1 / 2 : ℝ) * det2 0 (ac.grad (ac.rightFace z w)) (ac.grad (ac.leftFace z w))) •
      rot90 (p - ac.P z)

theorem B_at (fr : CapFrames ac t par) (z w : Fin ac.C.n) :
    fr.B z w (ac.P z) = fr.U (ac.leftFace z w) (ac.P z) - fr.U (ac.rightFace z w) (ac.P z) := by
  simp [B]

/-- On the line of interior edge `z → w`, `B(z, w, p) = U_L(p) - U_R(p)` identically! -/
theorem B_line (fr : CapFrames ac t par) {z w : Fin ac.C.n}
    (hzw : primalAdj ac.C.intEdges z w) (l : ℝ) :
    fr.B z w (ac.P z + l • (ac.P w - ac.P z)) =
      fr.U (ac.leftFace z w) (ac.P z + l • (ac.P w - ac.P z)) -
      fr.U (ac.rightFace z w) (ac.P z + l • (ac.P w - ac.P z)) := by
  set L := ac.leftFace z w
  set R := ac.rightFace z w
  set d := ac.P w - ac.P z
  set p := ac.P z + l • d
  have hpz : p - ac.P z = l • d := by simp [p]
  have h1 := fr.U_sub L p (ac.P z)
  have h2 := fr.U_sub R p (ac.P z)
  rw [hpz] at h1 h2
  have hg := half_gamma (ac.grad L) (ac.grad R) d (ac.inner_grad_edge_eq hzw)
  have hgl : (1 / 2 * inner ℝ (ac.grad L) (l • d)) • ac.grad L -
      (1 / 2 * inner ℝ (ac.grad R) (l • d)) • ac.grad R =
      (1 / 2 * det2 0 (ac.grad R) (ac.grad L)) • rot90 (l • d) := by
    rw [real_inner_smul_right, real_inner_smul_right, rot90_smul]
    have hsm : (1 / 2 * (l * inner ℝ (ac.grad L) d)) • ac.grad L -
        (1 / 2 * (l * inner ℝ (ac.grad R) d)) • ac.grad R =
        l • ((1 / 2 * inner ℝ (ac.grad L) d) • ac.grad L -
             (1 / 2 * inner ℝ (ac.grad R) d) • ac.grad R) := by
      rw [smul_sub, smul_smul, smul_smul]
      congr 2 <;> ring
    rw [hsm, hg, smul_smul, smul_smul]
    congr 1; ring
  have hdiff : (fr.U L p - fr.U R p) - (fr.U L (ac.P z) - fr.U R (ac.P z)) =
      (fr.U L p - fr.U L (ac.P z)) - (fr.U R p - fr.U R (ac.P z)) := by abel
  have hrhs : (fr.U L p - fr.U L (ac.P z)) - (fr.U R p - fr.U R (ac.P z)) =
      (fr.ω L - fr.ω R + (1 / 2 : ℝ) * det2 0 (ac.grad R) (ac.grad L)) • rot90 (l • d) := by
    rw [h1, h2]
    have hrearr : ((1 / 2 * inner ℝ (ac.grad L) (l • d)) • ac.grad L + fr.ω L • rot90 (l • d)) -
        ((1 / 2 * inner ℝ (ac.grad R) (l • d)) • ac.grad R + fr.ω R • rot90 (l • d)) =
        ((1 / 2 * inner ℝ (ac.grad L) (l • d)) • ac.grad L -
         (1 / 2 * inner ℝ (ac.grad R) (l • d)) • ac.grad R) +
        (fr.ω L - fr.ω R) • rot90 (l • d) := by
      rw [sub_smul]; abel
    rw [hrearr, hgl, ← add_smul]
    congr 1; ring
  unfold B
  rw [hpz, ← hrhs, ← hdiff]
  abel

/-- Antisymmetry `B(w, z, p) = -B(z, w, p)` for every interior edge `(z, w)` and every `p ∈ E2`. -/
theorem B_antisymm (fr : CapFrames ac t par) {z w : Fin ac.C.n}
    (hzw : primalAdj ac.C.intEdges z w) (p : E2) :
    fr.B w z p = -fr.B z w p := by
  have hl := fr.B_line hzw 1
  simp only [one_smul, add_sub_cancel] at hl
  have hdet : det2 0 (ac.grad (ac.leftFace z w)) (ac.grad (ac.rightFace z w)) =
      -det2 0 (ac.grad (ac.rightFace z w)) (ac.grad (ac.leftFace z w)) := det2_swap_bc _ _ _
  have hLwz : ac.leftFace w z = ac.rightFace z w := rfl
  have hRwz : ac.rightFace w z = ac.leftFace z w := rfl
  unfold B at hl ⊢
  rw [hLwz, hRwz, hdet]
  have hsub : p - ac.P w = (p - ac.P z) - (ac.P w - ac.P z) := by abel
  rw [hsub, rot90_sub, smul_sub]
  set c := fr.ω (ac.leftFace z w) - fr.ω (ac.rightFace z w) +
    (1 / 2 : ℝ) * det2 0 (ac.grad (ac.rightFace z w)) (ac.grad (ac.leftFace z w))
  have hcneg : fr.ω (ac.rightFace z w) - fr.ω (ac.leftFace z w) +
      (1 / 2 : ℝ) * -det2 0 (ac.grad (ac.rightFace z w)) (ac.grad (ac.leftFace z w)) = -c := by
    dsimp only [c]; ring
  rw [hcneg, neg_smul, neg_smul]
  have hUdiff : fr.U (ac.rightFace z w) (ac.P w) - fr.U (ac.leftFace z w) (ac.P w) =
      -(fr.U (ac.leftFace z w) (ac.P z) - fr.U (ac.rightFace z w) (ac.P z)) -
      c • rot90 (ac.P w - ac.P z) := by
    have hhl : fr.U (ac.leftFace z w) (ac.P w) - fr.U (ac.rightFace z w) (ac.P w) =
        (fr.U (ac.leftFace z w) (ac.P z) - fr.U (ac.rightFace z w) (ac.P z)) +
        c • rot90 (ac.P w - ac.P z) := hl.symm
    have hneg := congrArg Neg.neg hhl
    rw [neg_sub, neg_add] at hneg
    rw [hneg]; abel
  rw [hUdiff]
  abel

/-- **Exact Algebraic Vertex Identity:**
At every interior vertex `z` (`ac.C.nRim ≤ z.val`) and every `p ∈ E2`:
`∑_{w ~ z} B(z, w, p) = κ_z • rot90(p - P_z)`! -/
theorem vertex_identity (fr : CapFrames ac t par) {z : Fin ac.C.n}
    (hz : ac.C.nRim ≤ z.val) (p : E2) :
    ∑ w ∈ ac.nbrsFinset z, fr.B z w p = ac.kappa z • rot90 (p - ac.P z) := by
  unfold B
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ac.sum_leftFace_eq_sum_rightFace hz (fun i => fr.U i (ac.P z)), sub_self, zero_add]
  rw [← Finset.sum_smul]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ac.sum_leftFace_eq_sum_rightFace hz fr.ω, sub_self, zero_add, ← Finset.mul_sum]
  rfl

/-- **Hinged Edge Vanishing (`hinge_B`):**
For every non-parent interior edge `(z, w)` and every `p` with `‖p‖ ≤ Rmax`,
`‖B(z, w, p)‖ ≤ C_B * t`! -/
theorem hinge_B (fr : CapFrames ac t par) (ht0 : 0 < t) {z w : Fin ac.C.n}
    (hzw : primalAdj ac.C.intEdges z w) (hp1 : par z ≠ w) (hp2 : par w ≠ z)
    {p : E2} (hp : ‖p‖ ≤ ac.Rmax) :
    ‖fr.B z w p‖ ≤ ac.C_B * t := by
  set L := ac.leftFace z w
  set R := ac.rightFace z w
  obtain ⟨hXz, hXw⟩ := fr.hinge z w hzw hp1 hp2
  have hUU : ∀ q : E2, ‖q‖ ≤ ac.Rmax → fr.X L q = fr.X R q →
      ‖fr.U L q - fr.U R q‖ ≤ 2 * ac.C_V * t := by
    intro q hq hX
    have hVeq : fr.V L q = fr.V R q := by unfold V; rw [hX]
    have a1 := fr.V_sub_U ht0 L hq
    have a2 := fr.V_sub_U ht0 R hq
    rw [hVeq] at a1
    have hsplit : fr.U L q - fr.U R q = (fr.V R q - fr.U R q) - (fr.V R q - fr.U L q) := by abel
    rw [hsplit]
    calc ‖(fr.V R q - fr.U R q) - (fr.V R q - fr.U L q)‖
        ≤ ‖fr.V R q - fr.U R q‖ + ‖fr.V R q - fr.U L q‖ := norm_sub_le _ _
      _ ≤ ac.C_V * t + ac.C_V * t := add_le_add a2 a1
      _ = 2 * ac.C_V * t := by ring
  have h1 := hUU (ac.P z) (ac.norm_P_le z) hXz
  have h2 := hUU (ac.P w) (ac.norm_P_le w) hXw
  have hl := fr.B_line hzw 1
  simp only [one_smul, add_sub_cancel] at hl
  set c := fr.ω L - fr.ω R + (1 / 2 : ℝ) * det2 0 (ac.grad R) (ac.grad L)
  have hcd : |c| * ‖ac.P w - ac.P z‖ ≤ 4 * ac.C_V * t := by
    have heq : c • rot90 (ac.P w - ac.P z) =
        (fr.U L (ac.P w) - fr.U R (ac.P w)) - (fr.U L (ac.P z) - fr.U R (ac.P z)) := by
      rw [← hl]; unfold B; abel
    have hnorm : ‖c • rot90 (ac.P w - ac.P z)‖ = |c| * ‖ac.P w - ac.P z‖ := by
      rw [norm_smul, Real.norm_eq_abs, rot90_norm]
    rw [← hnorm, heq]
    calc ‖(fr.U L (ac.P w) - fr.U R (ac.P w)) - (fr.U L (ac.P z) - fr.U R (ac.P z))‖
        ≤ ‖fr.U L (ac.P w) - fr.U R (ac.P w)‖ + ‖fr.U L (ac.P z) - fr.U R (ac.P z)‖ := norm_sub_le _ _
      _ ≤ 2 * ac.C_V * t + 2 * ac.C_V * t := add_le_add h2 h1
      _ = 4 * ac.C_V * t := by ring
  have hLmin : ac.Lmin ≤ ‖ac.P w - ac.P z‖ := ac.Lmin_le_norm_sub (ac.primalAdj_ne hzw).symm
  have hc : |c| ≤ (4 * ac.C_V / ac.Lmin) * t := by
    have hpos := ac.Lmin_pos
    rw [show (4 * ac.C_V / ac.Lmin) * t = (4 * ac.C_V * t) / ac.Lmin by ring, le_div_iff₀ hpos]
    exact le_trans (mul_le_mul_of_nonneg_left hLmin (abs_nonneg c)) hcd
  have hpz : ‖p - ac.P z‖ ≤ 2 * ac.Rmax := by
    calc ‖p - ac.P z‖ ≤ ‖p‖ + ‖ac.P z‖ := norm_sub_le _ _
      _ ≤ ac.Rmax + ac.Rmax := add_le_add hp (ac.norm_P_le z)
      _ = 2 * ac.Rmax := by ring
  unfold B
  change ‖(fr.U L (ac.P z) - fr.U R (ac.P z)) + c • rot90 (p - ac.P z)‖ ≤ ac.C_B * t
  calc ‖(fr.U L (ac.P z) - fr.U R (ac.P z)) + c • rot90 (p - ac.P z)‖
      ≤ ‖fr.U L (ac.P z) - fr.U R (ac.P z)‖ + ‖c • rot90 (p - ac.P z)‖ := norm_add_le _ _
    _ = ‖fr.U L (ac.P z) - fr.U R (ac.P z)‖ + |c| * ‖p - ac.P z‖ := by
        rw [norm_smul, Real.norm_eq_abs, rot90_norm]
    _ ≤ 2 * ac.C_V * t + ((4 * ac.C_V / ac.Lmin) * t) * (2 * ac.Rmax) :=
        add_le_add h1 (mul_le_mul hc hpz (norm_nonneg _) (by have := ac.C_V_pos; have := ac.Lmin_pos; positivity))
    _ = ac.C_B * t := by unfold AsymptoticCap.C_B; ring

/-- **Universal First-Order Subtree Identity (`subtree_identity`):**
For EVERY interior vertex `x` (`ac.C.nRim ≤ x.val`), EVERY `t > 0`, and EVERY `p` with
`‖p‖ ≤ Rmax`:
`‖B(x, par x, p) - rot90 (∑ z ∈ subtree par x, κ_z • (p - P z))‖ ≤ C_S * t`! -/
theorem subtree_identity (fr : CapFrames ac t par) (ht0 : 0 < t)
    (hpar : ac.C.IsRimForest par) {x : Fin ac.C.n} (hx : ac.C.nRim ≤ x.val)
    {p : E2} (hp : ‖p‖ ≤ ac.Rmax) :
    ‖fr.B x (par x) p - rot90 (∑ z ∈ ac.subtree par x, ac.kappa z • (p - ac.P z))‖ ≤ ac.C_S * t := by
  classical
  set S := ac.subtree par x
  let g : Fin ac.C.n → Fin ac.C.n → E2 :=
    fun z w => if primalAdj ac.C.intEdges z w then fr.B z w p else 0
  have hvert : ∀ z ∈ S, ∑ w : Fin ac.C.n, g z w = ac.kappa z • rot90 (p - ac.P z) := by
    intro z hz
    have hzi := ac.mem_subtree_interior hx hz
    rw [← fr.vertex_identity hzi p]
    unfold AsymptoticCap.nbrsFinset
    rw [Finset.sum_filter]
  have hinner : ∑ z ∈ S, ∑ w ∈ S, g z w = 0 := by
    have hanti : ∀ z ∈ S, ∀ w ∈ S, g w z = -g z w := by
      intro z _ w _
      dsimp only [g]
      by_cases h : primalAdj ac.C.intEdges z w
      · have h' : primalAdj ac.C.intEdges w z := ac.primalAdj_symm h
        simp only [h, h', ↓reduceIte]
        exact fr.B_antisymm h p
      · have h' : ¬ primalAdj ac.C.intEdges w z := fun hw => h (ac.primalAdj_symm hw)
        simp only [h, h', ↓reduceIte, neg_zero]
    have hneg : ∑ z ∈ S, ∑ w ∈ S, g z w = -(∑ z ∈ S, ∑ w ∈ S, g z w) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun z hz => hanti w hw z hz
    have h2 : (2 : ℝ) • (∑ z ∈ S, ∑ w ∈ S, g z w) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hneg
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have htot : ∑ z ∈ S, ∑ w : Fin ac.C.n, g z w =
      ∑ q ∈ S ×ˢ (Finset.univ \ S), g q.1 q.2 := by
    rw [Finset.sum_product]
    have hsplit : ∀ z ∈ S, ∑ w : Fin ac.C.n, g z w =
        (∑ w ∈ Finset.univ \ S, g z w) + ∑ w ∈ S, g z w := by
      intro z _
      rw [Finset.sum_sdiff (Finset.subset_univ S)]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hinner, add_zero]
  have hxS : x ∈ S := ac.self_mem_subtree par x
  have hpxS : par x ∉ S := ac.par_not_mem_subtree hpar hx
  have hq0 : (x, par x) ∈ S ×ˢ (Finset.univ \ S) :=
    Finset.mem_product.mpr ⟨hxS, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpxS⟩⟩
  have hgx : g x (par x) = fr.B x (par x) p := by
    dsimp only [g]
    simp [hpar.2.1 x hx]
  have hsum_eq : rot90 (∑ z ∈ S, ac.kappa z • (p - ac.P z)) =
      fr.B x (par x) p + ∑ q ∈ (S ×ˢ (Finset.univ \ S)).erase (x, par x), g q.1 q.2 := by
    rw [rot90_sum]
    have h1 : ∑ z ∈ S, rot90 (ac.kappa z • (p - ac.P z)) = ∑ z ∈ S, ∑ w : Fin ac.C.n, g z w := by
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [rot90_smul, hvert z hz]
    rw [h1, htot, ← Finset.add_sum_erase _ _ hq0, hgx]
  have hdiff : fr.B x (par x) p - rot90 (∑ z ∈ S, ac.kappa z • (p - ac.P z)) =
      -(∑ q ∈ (S ×ˢ (Finset.univ \ S)).erase (x, par x), g q.1 q.2) := by
    rw [hsum_eq]; abel
  rw [hdiff, norm_neg]
  have hterm : ∀ q ∈ (S ×ˢ (Finset.univ \ S)).erase (x, par x), ‖g q.1 q.2‖ ≤ ac.C_B * t := by
    rintro ⟨z, w⟩ hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    obtain ⟨hzS, hwS⟩ := Finset.mem_product.mp hmem
    have hwNot : w ∉ S := (Finset.mem_sdiff.mp hwS).2
    dsimp only [g]
    split_ifs with hadj
    · obtain ⟨hp1, hp2⟩ := ac.not_parentEdge_of_subtree_boundary hpar hx hzS hwNot hne
      exact fr.hinge_B ht0 hadj hp1 hp2 hp
    · rw [norm_zero]; have := ac.C_B_pos; positivity
  have hcard : (((S ×ˢ (Finset.univ \ S)).erase (x, par x)).card : ℝ) ≤ ac.nVerts ^ 2 := by
    have h1 : ((S ×ˢ (Finset.univ \ S)).erase (x, par x)).card ≤ ac.C.n * ac.C.n := by
      calc ((S ×ˢ (Finset.univ \ S)).erase (x, par x)).card
          ≤ (S ×ˢ (Finset.univ \ S)).card := Finset.card_erase_le
        _ = S.card * (Finset.univ \ S).card := Finset.card_product _ _
        _ ≤ ac.C.n * ac.C.n :=
            Nat.mul_le_mul (by simpa using Finset.card_le_univ S)
              (by simpa using Finset.card_le_univ (Finset.univ \ S))
    have h2 : (((S ×ˢ (Finset.univ \ S)).erase (x, par x)).card : ℝ) ≤ (ac.C.n : ℝ) * (ac.C.n : ℝ) := by
      exact_mod_cast h1
    unfold AsymptoticCap.nVerts
    linarith
  calc ‖∑ q ∈ (S ×ˢ (Finset.univ \ S)).erase (x, par x), g q.1 q.2‖
      ≤ ∑ q ∈ (S ×ˢ (Finset.univ \ S)).erase (x, par x), ‖g q.1 q.2‖ := norm_sum_le _ _
    _ ≤ ∑ _q ∈ (S ×ˢ (Finset.univ \ S)).erase (x, par x), (ac.C_B * t) :=
        Finset.sum_le_sum hterm
    _ = (((S ×ˢ (Finset.univ \ S)).erase (x, par x)).card : ℝ) * (ac.C_B * t) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ac.nVerts ^ 2 * (ac.C_B * t) :=
        mul_le_mul_of_nonneg_right hcard (by have := ac.C_B_pos; positivity)
    _ = ac.C_S * t := by unfold AsymptoticCap.C_S; ring

end CapFrames

/-! ## Section 4: Extracting `CapFrames` from Any Non-Overlapping Connected Development -/

namespace AsymptoticCap

variable (ac : AsymptoticCap)

/-- Helper: height `triHeight3D > 0` for every face edge of `ac` in frame `F` at any `s : ℝ`. -/
theorem triHeight3D_face_pos (F : CapFrame) (s : ℝ) (i : ac.C.FaceIdx)
    {u v : Fin ac.C.n} (hdir : hasDirEdge ac.C.faces[i] u v) :
    0 < triHeight3D (ac.pts F s u) (ac.pts F s v) (ac.pts F s (succInFace ac.C.faces[i] v)) := by
  set w := succInFace ac.C.faces[i] v
  obtain ⟨h12, h13, h23⟩ := ac.face_corners_ne i
  obtain ⟨hu, hv⟩ := hasDirEdge_mem hdir
  have hw : memFace w ac.C.faces[i] := memFace_succInFace ac.C.faces[i] v
  have huv : u ≠ v := by
    rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h12
    · exact h23
    · exact h13.symm
  have hLpos : 0 < dist (ac.pts F s u) (ac.pts F s v) := by
    rw [dist_pos]; exact fun h => huv (ac.pts_inj F s h)
  set pa := flat (s ^ 2) (ac.grad i) (ac.P u)
  set pb := flat (s ^ 2) (ac.grad i) (ac.P v)
  set pc := flat (s ^ 2) (ac.grad i) (ac.P w)
  have hab : dist pa pb = dist (ac.pts F s u) (ac.pts F s v) := ac.dist_flat_eq_dist_pts F s i hu hv
  have hac : dist pa pc = dist (ac.pts F s u) (ac.pts F s w) := ac.dist_flat_eq_dist_pts F s i hu hw
  have hbc : dist pb pc = dist (ac.pts F s v) (ac.pts F s w) := ac.dist_flat_eq_dist_pts F s i hv hw
  have hdet : 0 < det2 pa pb pc := by
    rw [det2_flat, ← det2_of_hasDirEdge ac.P h12 h13 h23 hdir]
    have hk : 0 ≤ flatK (s ^ 2) (ac.grad i) := flatK_nonneg (sq_nonneg s) (ac.grad i)
    have h1 : 0 < 1 + flatK (s ^ 2) (ac.grad i) * ‖ac.grad i‖ ^ 2 := by positivity
    exact mul_pos h1 (ac.face_pos i)
  have hpc : pc = placeThird2D (ac.pts F s u) (ac.pts F s v) (ac.pts F s w) pa pb :=
    eq_placeThird2D_of_dist_of_det2_pos hab hLpos hac hbc hdet
  have hdet_eq := placeThird2D_det2 (ac.pts F s u) (ac.pts F s v) (ac.pts F s w) pa pb hab hLpos
  rw [← hpc] at hdet_eq
  nlinarith

/-- Helper: if `Hinged φ` holds between two distinct faces `i ≠ j` sharing edge `(u, v)`,
then `φ` matches at BOTH `pts u` and `pts v`. -/
theorem hinged_eq_endpoints {F : CapFrame} {s : ℝ} {φ : Finset E3 → E3 → E2}
    {u v : Fin ac.C.n} (huv : primalAdj ac.C.intEdges u v)
    (hh : Hinged φ (ac.C.faceFinset (ac.pts F s) (ac.leftFace u v))
                   (ac.C.faceFinset (ac.pts F s) (ac.rightFace u v))) :
    φ (ac.C.faceFinset (ac.pts F s) (ac.leftFace u v)) (ac.pts F s u) =
      φ (ac.C.faceFinset (ac.pts F s) (ac.rightFace u v)) (ac.pts F s u) ∧
    φ (ac.C.faceFinset (ac.pts F s) (ac.leftFace u v)) (ac.pts F s v) =
      φ (ac.C.faceFinset (ac.pts F s) (ac.rightFace u v)) (ac.pts F s v) := by
  set iL := ac.leftFace u v
  set iR := ac.rightFace u v
  have hne : iL ≠ iR := ac.leftFace_ne_rightFace huv
  have hdL := ac.leftFace_hasDirEdge huv
  have hdR := ac.rightFace_hasDirEdge huv
  obtain ⟨h12L, h13L, h23L⟩ := ac.face_corners_ne iL
  obtain ⟨h12R, h13R, h23R⟩ := ac.face_corners_ne iR
  have hw_not : succInFace ac.C.faces[iL] v ≠ succInFace ac.C.faces[iR] u := by
    intro heq
    apply hne
    apply ac.face_inj
    have h1 := triple_eq_of_hasDirEdge id h12L h13L h23L hdL
    have h2 := triple_eq_of_hasDirEdge id h12R h13R h23R hdR
    simp only [id_eq] at h1 h2
    rw [h1, h2, heq]
    ext z; simp [or_left_comm]
  have hmem_both : ∀ q : E3,
      q ∈ ac.C.faceFinset (ac.pts F s) iL → q ∈ ac.C.faceFinset (ac.pts F s) iR →
      q = ac.pts F s u ∨ q = ac.pts F s v := by
    intro q hqL hqR
    have hL3 : ac.C.faceFinset (ac.pts F s) iL =
        {ac.pts F s u, ac.pts F s v, ac.pts F s (succInFace ac.C.faces[iL] v)} :=
      triple_eq_of_hasDirEdge (ac.pts F s) h12L h13L h23L hdL
    have hR3 : ac.C.faceFinset (ac.pts F s) iR =
        {ac.pts F s v, ac.pts F s u, ac.pts F s (succInFace ac.C.faces[iR] u)} :=
      triple_eq_of_hasDirEdge (ac.pts F s) h12R h13R h23R hdR
    rw [hL3] at hqL
    rw [hR3] at hqR
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqL hqR
    rcases hqL with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rcases hqR with h | h | h
      · exact Or.inr h
      · exact Or.inl h
      · exact absurd (ac.pts_inj F s h) hw_not
  rcases hh with ⟨p, q, hpq, hpL, hqL, hpR, hqR, hφp, hφq⟩
  rcases hmem_both p hpL hpR with rfl | rfl <;> rcases hmem_both q hqL hqR with rfl | rfl
  · exact absurd rfl hpq
  · exact ⟨hφp, hφq⟩
  · exact ⟨hφq, hφp⟩
  · exact absurd rfl hpq

/-- **Universal Normalized Frame Extraction (`exists_frames_of_nonoverlapping`):**
Given ANY connected, non-overlapping development `φ` of `ac.capFaceFinsets F s` (`s > 0`),
there exist:
- a rim-rooted spanning forest `par`,
- an isometric normalized development `φ'` with the exact same `Hinged` and `¬ Overlaps`, and
- `fr : CapFrames ac (s ^ 2) par` whose face maps `fr.X i` match `φ'` at every face vertex! -/
theorem exists_frames_of_nonoverlapping (F : CapFrame) {s : ℝ} (hs : 0 < s)
    (φ : Finset E3 → E3 → E2)
    (hdev : IsDevelopment (ac.capFaceFinsets F s) φ)
    (hconn : IsConnected (ac.capFaceFinsets F s) φ)
    (hno : ¬ Overlaps (ac.capFaceFinsets F s) φ) :
    ∃ (par : Fin ac.C.n → Fin ac.C.n) (φ' : Finset E3 → E3 → E2)
      (fr : CapFrames ac (s ^ 2) par),
      ac.C.IsRimForest par ∧
      IsDevelopment (ac.capFaceFinsets F s) φ' ∧
      (∀ A B, Hinged φ A B ↔ Hinged φ' A B) ∧
      ¬ Overlaps (ac.capFaceFinsets F s) φ' ∧
      (∀ i : ac.C.FaceIdx, ∀ v : Fin ac.C.n, memFace v ac.C.faces[i] →
        φ' (ac.C.faceFinset (ac.pts F s) i) (ac.pts F s v) = fr.X i (ac.P v)) := by
  classical
  set t := s ^ 2
  have ht0 : 0 ≤ t := sq_nonneg s
  -- Step 1: Extract rim-rooted spanning forest `par` and hinged dual spanning tree `T`.
  obtain ⟨par, T, hrim, _, hTconn, hTcard, hThinged, hTcompl, _⟩ :=
    ac.C.cap_rimForest_of_isConnected (ac.pts F s) (ac.pts_inj F s) (ac.faceFinset_inj F s)
      ac.shared_is_intEdge φ hconn
  -- Step 2: Normalize `φ` at root face `f₀ = 0` so `φ' f₀ (pts v) = flat t (grad f₀) (P v)`.
  let f₀ : ac.C.FaceIdx := ⟨0, ac.C.faces_nonempty⟩
  let a₀ := ac.C.faces[f₀].1
  let b₀ := ac.C.faces[f₀].2.1
  let c₀ := ac.C.faces[f₀].2.2
  have hf₀_mem : ac.C.faceFinset (ac.pts F s) f₀ ∈ ac.capFaceFinsets F s :=
    Finset.mem_image_of_mem _ (Finset.mem_univ f₀)
  obtain ⟨h12_0, h13_0, h23_0⟩ := ac.face_corners_ne f₀
  have hL0 : 0 < dist (ac.pts F s a₀) (ac.pts F s b₀) := by
    rw [dist_pos]; exact fun h => h12_0 (ac.pts_inj F s h)
  have hflat_ab : dist (flat t (ac.grad f₀) (ac.P a₀)) (flat t (ac.grad f₀) (ac.P b₀)) =
      dist (ac.pts F s a₀) (ac.pts F s b₀) :=
    ac.dist_flat_eq_dist_pts F s f₀ (Or.inl rfl) (Or.inr (Or.inl rfl))
  have hmem_a0 : ac.pts F s a₀ ∈ ac.C.faceFinset (ac.pts F s) f₀ :=
    (ac.C.mem_faceFinset_iff (ac.pts F s) (ac.pts_inj F s) f₀ a₀).mpr (Or.inl rfl)
  have hmem_b0 : ac.pts F s b₀ ∈ ac.C.faceFinset (ac.pts F s) f₀ :=
    (ac.C.mem_faceFinset_iff (ac.pts F s) (ac.pts_inj F s) f₀ b₀).mpr (Or.inr (Or.inl rfl))
  have hmem_c0 : ac.pts F s c₀ ∈ ac.C.faceFinset (ac.pts F s) f₀ :=
    (ac.C.mem_faceFinset_iff (ac.pts F s) (ac.pts_inj F s) f₀ c₀).mpr (Or.inr (Or.inr rfl))
  have hdev_ab : dist (φ (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s a₀))
                      (φ (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s b₀)) =
      dist (ac.pts F s a₀) (ac.pts F s b₀) :=
    hdev _ hf₀_mem _ hmem_a0 _ hmem_b0
  obtain ⟨Φ₀, hΦ₀a, hΦ₀b⟩ := exists_rigid_of_dist_eq
    (hdev_ab.trans hflat_ab.symm) (by rw [hdev_ab]; exact hL0)
  let φ1 : Finset E3 → E3 → E2 := fun face q => Φ₀.toAffineIsometryEquiv (φ face q)
  have hpost1 := development_postcomp_affineIsometry (F := ac.capFaceFinsets F s) (φ := φ)
    Φ₀.toAffineIsometryEquiv
  have hdev1 : IsDevelopment (ac.capFaceFinsets F s) φ1 := hpost1.1 hdev
  have hno1 : ¬ Overlaps (ac.capFaceFinsets F s) φ1 := fun h => hno (hpost1.2.2.mpr h)
  have hdet1_ne : det2 (φ1 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s a₀))
                       (φ1 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s b₀))
                       (φ1 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s c₀)) ≠ 0 := by
    have hh0 : 0 < triHeight3D (ac.pts F s a₀) (ac.pts F s b₀) (ac.pts F s c₀) := by
      have hdir : hasDirEdge ac.C.faces[f₀] a₀ b₀ := Or.inl ⟨rfl, rfl⟩
      have hsucc : succInFace ac.C.faces[f₀] b₀ = c₀ := by
        unfold succInFace
        dsimp only [b₀, c₀]
        split_ifs with h1 h2
        · exact absurd h1 h12_0.symm
        · rfl
        · exact absurd rfl h2
      have htri := ac.triHeight3D_face_pos F s f₀ hdir
      rwa [hsucc] at htri
    intro h0
    -- If det2 = 0 then the 2D triangle has height 0, contradicting `hh0 > 0`.
    have hda := hdev1 _ hf₀_mem (ac.pts F s a₀) hmem_a0 (ac.pts F s b₀) hmem_b0
    have hdb := hdev1 _ hf₀_mem (ac.pts F s a₀) hmem_a0 (ac.pts F s c₀) hmem_c0
    have hdc := hdev1 _ hf₀_mem (ac.pts F s b₀) hmem_b0 (ac.pts F s c₀) hmem_c0
    set pa := φ1 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s a₀)
    set pb := φ1 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s b₀)
    set pc := φ1 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s c₀)
    set L := dist (ac.pts F s a₀) (ac.pts F s b₀)
    have hLne : L ≠ 0 := hL0.ne'
    have hsq1 : (pb 0 - pa 0) ^ 2 + (pb 1 - pa 1) ^ 2 = L ^ 2 := by
      rw [← hda, dist_comm, e2_dist_sq]
    have hsq2 : (pc 0 - pa 0) ^ 2 + (pc 1 - pa 1) ^ 2 = ‖ac.pts F s c₀ - ac.pts F s a₀‖ ^ 2 := by
      rw [← dist_eq_norm, dist_comm, ← hdb, dist_comm, e2_dist_sq]
    have hsq3 : (pc 0 - pb 0) ^ 2 + (pc 1 - pb 1) ^ 2 = ‖ac.pts F s c₀ - ac.pts F s b₀‖ ^ 2 := by
      rw [← dist_eq_norm, dist_comm, ← hdc, dist_comm, e2_dist_sq]
    have h3d : ‖ac.pts F s c₀ - ac.pts F s b₀‖ ^ 2 =
        ‖ac.pts F s c₀ - ac.pts F s a₀‖ ^ 2 -
        2 * inner ℝ (ac.pts F s c₀ - ac.pts F s a₀) (ac.pts F s b₀ - ac.pts F s a₀) + L ^ 2 := by
      have hsub : ac.pts F s c₀ - ac.pts F s b₀ = (ac.pts F s c₀ - ac.pts F s a₀) - (ac.pts F s b₀ - ac.pts F s a₀) := by abel
      rw [hsub, norm_sub_sq_real]
      have : ‖ac.pts F s b₀ - ac.pts F s a₀‖ = L := by rw [← dist_eq_norm, dist_comm]
      rw [this]
    have hdot : (pb 0 - pa 0) * (pc 0 - pa 0) + (pb 1 - pa 1) * (pc 1 - pa 1) =
        inner ℝ (ac.pts F s c₀ - ac.pts F s a₀) (ac.pts F s b₀ - ac.pts F s a₀) := by
      have halg : (pc 0 - pb 0) ^ 2 + (pc 1 - pb 1) ^ 2 =
          ((pc 0 - pa 0) ^ 2 + (pc 1 - pa 1) ^ 2) + ((pb 0 - pa 0) ^ 2 + (pb 1 - pa 1) ^ 2) -
          2 * ((pb 0 - pa 0) * (pc 0 - pa 0) + (pb 1 - pa 1) * (pc 1 - pa 1)) := by ring
      linarith
    have hlag : ((pb 0 - pa 0) * (pc 0 - pa 0) + (pb 1 - pa 1) * (pc 1 - pa 1)) ^ 2 +
        (det2 pa pb pc) ^ 2 =
        ((pb 0 - pa 0) ^ 2 + (pb 1 - pa 1) ^ 2) * ((pc 0 - pa 0) ^ 2 + (pc 1 - pa 1) ^ 2) := by
      unfold det2; ring
    rw [h0, hdot, hsq1, hsq2] at hlag
    have hrad : ‖ac.pts F s c₀ - ac.pts F s a₀‖ ^ 2 -
        (inner ℝ (ac.pts F s c₀ - ac.pts F s a₀) (ac.pts F s b₀ - ac.pts F s a₀) / L) ^ 2 = 0 := by
      field_simp [hLne]; linarith
    unfold triHeight3D at hh0; dsimp only at hh0
    rw [hrad, Real.sqrt_zero] at hh0
    exact lt_irrefl 0 hh0
  -- Choose `φ'` (either `φ1` or reflected+rigidified) so `det2 > 0` AND `φ' f₀ = flat t (grad f₀) ∘ P`!
  have hex_norm : ∃ φ' : Finset E3 → E3 → E2,
      IsDevelopment (ac.capFaceFinsets F s) φ' ∧
      (∀ A B, Hinged φ A B ↔ Hinged φ' A B) ∧
      ¬ Overlaps (ac.capFaceFinsets F s) φ' ∧
      (∀ v : Fin ac.C.n, memFace v ac.C.faces[f₀] →
        φ' (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s v) = flat t (ac.grad f₀) (ac.P v)) := by
    rcases lt_or_gt_of_ne hdet1_ne with hneg | hpos
    · -- Reflect across x-axis then rigidly align `(a₀, b₀)` back to `flat t (grad f₀) (P a₀ / P b₀)`.
      let φ2 : Finset E3 → E3 → E2 := fun face q => reflectXAffineIsometryEquiv (φ1 face q)
      have hpost2 := development_postcomp_affineIsometry (F := ac.capFaceFinsets F s) (φ := φ1)
        reflectXAffineIsometryEquiv
      have hdev2 : IsDevelopment (ac.capFaceFinsets F s) φ2 := hpost2.1 hdev1
      have hdet2_pos : 0 < det2 (φ2 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s a₀))
                                (φ2 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s b₀))
                                (φ2 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s c₀)) := by
        simp only [φ2, reflectXAffineIsometryEquiv_apply, det2_reflectX]; linarith
      obtain ⟨Φ₂, hΦ₂a, hΦ₂b, hΦ₂c⟩ := exists_rigid_between_triangles hL0
        (hdev2 _ hf₀_mem _ hmem_a0 _ hmem_b0)
        (hdev2 _ hf₀_mem _ hmem_a0 _ hmem_c0)
        (hdev2 _ hf₀_mem _ hmem_b0 _ hmem_c0)
        hflat_ab
        (ac.dist_flat_eq_dist_pts F s f₀ (Or.inl rfl) (Or.inr (Or.inr rfl)))
        (ac.dist_flat_eq_dist_pts F s f₀ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
        hdet2_pos (ac.det2_flat_face_pos ht0 f₀)
      let φ' : Finset E3 → E3 → E2 := fun face q => Φ₂.toAffineIsometryEquiv (φ2 face q)
      have hpost3 := development_postcomp_affineIsometry (F := ac.capFaceFinsets F s) (φ := φ2)
        Φ₂.toAffineIsometryEquiv
      refine ⟨φ', hpost3.1 hdev2, fun A B => (hpost1.2.1 A B).trans ((hpost2.2.1 A B).trans (hpost3.2.1 A B)),
        fun h => hno1 (hpost2.2.2.mpr (hpost3.2.2.mpr h)), ?_⟩
      intro v hv
      rcases hv with rfl | rfl | rfl
      · simpa [φ', Rigid2D.toAffineIsometryEquiv_apply, a₀, t] using hΦ₂a
      · simpa [φ', Rigid2D.toAffineIsometryEquiv_apply, b₀, t] using hΦ₂b
      · simpa [φ', Rigid2D.toAffineIsometryEquiv_apply, c₀, t] using hΦ₂c
    · refine ⟨φ1, hdev1, hpost1.2.1, hno1, ?_⟩
      have ha1 : φ1 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s a₀) = flat t (ac.grad f₀) (ac.P a₀) := by
        simpa [φ1, Rigid2D.toAffineIsometryEquiv_apply] using hΦ₀a
      have hb1 : φ1 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s b₀) = flat t (ac.grad f₀) (ac.P b₀) := by
        simpa [φ1, Rigid2D.toAffineIsometryEquiv_apply] using hΦ₀b
      have hc1 : φ1 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s c₀) = flat t (ac.grad f₀) (ac.P c₀) := by
        have h1 := eq_placeThird2D_of_dist_of_det2_pos
          (hdev1 _ hf₀_mem _ hmem_a0 _ hmem_b0) hL0
          (hdev1 _ hf₀_mem _ hmem_a0 _ hmem_c0)
          (hdev1 _ hf₀_mem _ hmem_b0 _ hmem_c0)
          hpos
        have h2 := eq_placeThird2D_of_dist_of_det2_pos hflat_ab hL0
          (ac.dist_flat_eq_dist_pts F s f₀ (Or.inl rfl) (Or.inr (Or.inr rfl)))
          (ac.dist_flat_eq_dist_pts F s f₀ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
          (ac.det2_flat_face_pos ht0 f₀)
        rw [h1, h2, ha1, hb1]
      intro v hv
      rcases hv with rfl | rfl | rfl
      · exact ha1
      · exact hb1
      · exact hc1
  obtain ⟨φ', hdev', hhinge_iff, hno', hφ'_root⟩ := hex_norm
  -- Step 3: Propagate positive orientation AND frame `(Φ_i, rotErr ≤ len * Gmax² * t, ‖τ‖ ≤ len * 2 Gmax² Rmax * t)`
  -- along ANY walk in the hinged dual spanning tree `T`!
  have hwalk_frame : ∀ (i : ac.C.FaceIdx) (P : List ac.C.EdgeIdx),
      ac.C.dualGraph.IsWalk T f₀ i P →
      ∃ Φi : Rigid2D,
        rotErr Φi.θ ≤ (P.length : ℝ) * ac.Gmax ^ 2 * t ∧
        ‖Φi.t‖ ≤ (P.length : ℝ) * (2 * ac.Gmax ^ 2 * ac.Rmax * t) ∧
        (∀ v : Fin ac.C.n, memFace v ac.C.faces[i] →
          φ' (ac.C.faceFinset (ac.pts F s) i) (ac.pts F s v) = Φi.apply (flat t (ac.grad i) (ac.P v))) := by
    intro i P hP
    -- Induct on `P.reverse` (walking forward from `f₀` to `i`)!
    suffices hrev : ∀ (Q : List ac.C.EdgeIdx) (j : ac.C.FaceIdx),
        ac.C.dualGraph.IsWalk T j f₀ Q →
        ∃ Φj : Rigid2D,
          rotErr Φj.θ ≤ (Q.length : ℝ) * ac.Gmax ^ 2 * t ∧
          ‖Φj.t‖ ≤ (Q.length : ℝ) * (2 * ac.Gmax ^ 2 * ac.Rmax * t) ∧
          (∀ v : Fin ac.C.n, memFace v ac.C.faces[j] →
            φ' (ac.C.faceFinset (ac.pts F s) j) (ac.pts F s v) = Φj.apply (flat t (ac.grad j) (ac.P v))) by
      simpa [List.length_reverse] using hrev P.reverse i hP.reverse
    intro Q
    induction Q with
    | nil =>
      intro j hW
      cases hW
      refine ⟨Rigid2D.id, by simp [Rigid2D.id, rotErr_zero], by simp [Rigid2D.id], ?_⟩
      intro v hv
      simpa [Rigid2D.apply_id] using hφ'_root v hv
    | cons k Q' ih =>
      intro j hW
      cases hW with
      | @cons _ w _ _ _ hkT hend hQ' =>
        obtain ⟨Φw, hrot_w, htau_w, hφ_w⟩ := ih w hQ'
        -- Edge `k ∈ T` connects `j` and `w` (the two faces of `ac.C.intEdges[k]`).
        set u0 := ac.C.intEdges[k].1
        set v0 := ac.C.intEdges[k].2
        have hadj0 : primalAdj ac.C.intEdges u0 v0 := Or.inl (List.getElem_mem k.isLt)
        have hhinged_k : Hinged φ' (ac.C.faceFinset (ac.pts F s) (ac.C.face1 k))
                                   (ac.C.faceFinset (ac.pts F s) (ac.C.face2 k)) :=
          (hhinge_iff _ _).mp (hThinged k hkT)
        -- Identify `(u, v)` so that `w = leftFace u v`, `j = rightFace u v`, AND `Hinged φ' w j`!
        have hex_uv : ∃ u v : Fin ac.C.n,
            primalAdj ac.C.intEdges u v ∧ w = ac.leftFace u v ∧ j = ac.rightFace u v ∧
            Hinged φ' (ac.C.faceFinset (ac.pts F s) (ac.leftFace u v))
                      (ac.C.faceFinset (ac.pts F s) (ac.rightFace u v)) := by
          rcases ac.leftFace_rightFace_of_edgeIdx k with ⟨hL1, hR2⟩ | ⟨hL2, hR1⟩
          · rcases hend with h1 | h2
            · have hj1 : j = ac.C.face1 k := (Prod.mk.inj h1).1.symm
              have hw2 : w = ac.C.face2 k := (Prod.mk.inj h1).2.symm
              refine ⟨v0, u0, ac.primalAdj_symm hadj0, hw2.trans hR2.symm, hj1.trans hL1.symm, ?_⟩
              change Hinged φ' (ac.C.faceFinset (ac.pts F s) (ac.rightFace u0 v0))
                               (ac.C.faceFinset (ac.pts F s) (ac.leftFace u0 v0))
              rw [hL1, hR2]; exact hinged_symm φ' hhinged_k
            · have hw1 : w = ac.C.face1 k := (Prod.mk.inj h2).1.symm
              have hj2 : j = ac.C.face2 k := (Prod.mk.inj h2).2.symm
              refine ⟨u0, v0, hadj0, hw1.trans hL1.symm, hj2.trans hR2.symm, ?_⟩
              rw [hL1, hR2]; exact hhinged_k
          · rcases hend with h1 | h2
            · have hj1 : j = ac.C.face1 k := (Prod.mk.inj h1).1.symm
              have hw2 : w = ac.C.face2 k := (Prod.mk.inj h1).2.symm
              refine ⟨u0, v0, hadj0, hw2.trans hL2.symm, hj1.trans hR1.symm, ?_⟩
              rw [hL2, hR1]; exact hinged_symm φ' hhinged_k
            · have hw1 : w = ac.C.face1 k := (Prod.mk.inj h2).1.symm
              have hj2 : j = ac.C.face2 k := (Prod.mk.inj h2).2.symm
              refine ⟨v0, u0, ac.primalAdj_symm hadj0, hw1.trans hR1.symm, hj2.trans hL2.symm, ?_⟩
              change Hinged φ' (ac.C.faceFinset (ac.pts F s) (ac.rightFace u0 v0))
                               (ac.C.faceFinset (ac.pts F s) (ac.leftFace u0 v0))
              rw [hL2, hR1]; exact hhinged_k
        obtain ⟨u, v, huv, rfl, rfl, hhinged_LR⟩ := hex_uv
        obtain ⟨heq_u, heq_v⟩ := ac.hinged_eq_endpoints huv hhinged_LR
        -- Use `hinge_unfold_unique` to prove positive orientation of `rightFace u v`!
        have hdL := ac.leftFace_hasDirEdge huv
        have hdR := ac.rightFace_hasDirEdge huv
        obtain ⟨h12L, h13L, h23L⟩ := ac.face_corners_ne (ac.leftFace u v)
        obtain ⟨h12R, h13R, h23R⟩ := ac.face_corners_ne (ac.rightFace u v)
        obtain ⟨huL, hvL⟩ := hasDirEdge_mem hdL
        obtain ⟨hvR, huR⟩ := hasDirEdge_mem hdR
        set wL := succInFace ac.C.faces[ac.leftFace u v] v
        set wR := succInFace ac.C.faces[ac.rightFace u v] u
        have hwL_mem : memFace wL ac.C.faces[ac.leftFace u v] := memFace_succInFace _ v
        have hwR_mem : memFace wR ac.C.faces[ac.rightFace u v] := memFace_succInFace _ u
        have hdetL_pos : 0 < det2 (φ' (ac.C.faceFinset (ac.pts F s) (ac.leftFace u v)) (ac.pts F s u))
                                  (φ' (ac.C.faceFinset (ac.pts F s) (ac.leftFace u v)) (ac.pts F s v))
                                  (φ' (ac.C.faceFinset (ac.pts F s) (ac.leftFace u v)) (ac.pts F s wL)) := by
          rw [hφ_w u huL, hφ_w v hvL, hφ_w wL hwL_mem, Φw.det2_apply, det2_flat,
            ← det2_of_hasDirEdge ac.P h12L h13L h23L hdL]
          have hk0 : 0 ≤ flatK t (ac.grad (ac.leftFace u v)) := flatK_nonneg ht0 _
          have h1 : 0 < 1 + flatK t (ac.grad (ac.leftFace u v)) * ‖ac.grad (ac.leftFace u v)‖ ^ 2 := by positivity
          exact mul_pos h1 (ac.face_pos _)
        have hLvu : 0 < dist (ac.pts F s v) (ac.pts F s u) := by
          rw [dist_pos]; exact fun h => (ac.primalAdj_ne huv).symm (ac.pts_inj F s h)
        have hhR : 0 < triHeight3D (ac.pts F s v) (ac.pts F s u) (ac.pts F s wR) :=
          ac.triHeight3D_face_pos F s (ac.rightFace u v) hdR
        have hfL_mem : ac.C.faceFinset (ac.pts F s) (ac.leftFace u v) ∈ ac.capFaceFinsets F s :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hfR_mem : ac.C.faceFinset (ac.pts F s) (ac.rightFace u v) ∈ ac.capFaceFinsets F s :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hfLR_ne : ac.C.faceFinset (ac.pts F s) (ac.leftFace u v) ≠
                       ac.C.faceFinset (ac.pts F s) (ac.rightFace u v) :=
          fun h => ac.leftFace_ne_rightFace huv (ac.faceFinset_inj F s h)
        have hstep := hinge_unfold_unique hdev' hno' hfL_mem hfR_mem hfLR_ne
          (triple_eq_of_hasDirEdge (ac.pts F s) h12L h13L h23L hdL)
          (triple_eq_of_hasDirEdge (ac.pts F s) h12R h13R h23R hdR)
          heq_u heq_v hLvu hhR hdetL_pos
        -- Construct `Φj` via `exists_rigid_between_triangles`!
        have hdetR_flat : 0 < det2 (flat t (ac.grad (ac.rightFace u v)) (ac.P v))
                                   (flat t (ac.grad (ac.rightFace u v)) (ac.P u))
                                   (flat t (ac.grad (ac.rightFace u v)) (ac.P wR)) := by
          rw [det2_flat, ← det2_of_hasDirEdge ac.P h12R h13R h23R hdR]
          have hk0 : 0 ≤ flatK t (ac.grad (ac.rightFace u v)) := flatK_nonneg ht0 _
          have h1 : 0 < 1 + flatK t (ac.grad (ac.rightFace u v)) * ‖ac.grad (ac.rightFace u v)‖ ^ 2 := by positivity
          exact mul_pos h1 (ac.face_pos _)
        have hmem_vR : ac.pts F s v ∈ ac.C.faceFinset (ac.pts F s) (ac.rightFace u v) :=
          (ac.C.mem_faceFinset_iff (ac.pts F s) (ac.pts_inj F s) _ _).mpr hvR
        have hmem_uR : ac.pts F s u ∈ ac.C.faceFinset (ac.pts F s) (ac.rightFace u v) :=
          (ac.C.mem_faceFinset_iff (ac.pts F s) (ac.pts_inj F s) _ _).mpr huR
        have hmem_wR : ac.pts F s wR ∈ ac.C.faceFinset (ac.pts F s) (ac.rightFace u v) :=
          (ac.C.mem_faceFinset_iff (ac.pts F s) (ac.pts_inj F s) _ _).mpr hwR_mem
        obtain ⟨Φj, hΦjv, hΦju, hΦjw⟩ := exists_rigid_between_triangles hLvu
          (ac.dist_flat_eq_dist_pts F s (ac.rightFace u v) hvR huR)
          (ac.dist_flat_eq_dist_pts F s (ac.rightFace u v) hvR hwR_mem)
          (ac.dist_flat_eq_dist_pts F s (ac.rightFace u v) huR hwR_mem)
          (hdev' _ hfR_mem _ hmem_vR _ hmem_uR)
          (hdev' _ hfR_mem _ hmem_vR _ hmem_wR)
          (hdev' _ hfR_mem _ hmem_uR _ hmem_wR)
          hdetR_flat hstep.1
        have hφ_j : ∀ z : Fin ac.C.n, memFace z ac.C.faces[ac.rightFace u v] →
            φ' (ac.C.faceFinset (ac.pts F s) (ac.rightFace u v)) (ac.pts F s z) =
              Φj.apply (flat t (ac.grad (ac.rightFace u v)) (ac.P z)) := by
          intro z hz
          have hmem3 : z ∈ ({v, u, wR} : Finset (Fin ac.C.n)) := by
            have ht3 := triple_eq_of_hasDirEdge id h12R h13R h23R hdR
            simp only [id_eq] at ht3
            rw [← ht3]
            rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
            exact hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem3
          rcases hmem3 with rfl | rfl | rfl
          · exact hΦjv.symm
          · exact hΦju.symm
          · exact hΦjw.symm
        have eu : Φw.apply (flat t (ac.grad (ac.leftFace u v)) (ac.P u)) =
            Φj.apply (flat t (ac.grad (ac.rightFace u v)) (ac.P u)) := by
          rw [← hφ_w u huL, heq_u, hφ_j u huR]
        have ev : Φw.apply (flat t (ac.grad (ac.leftFace u v)) (ac.P v)) =
            Φj.apply (flat t (ac.grad (ac.rightFace u v)) (ac.P v)) := by
          rw [← hφ_w v hvL, heq_v, hφ_j v hvR]
        obtain ⟨hrot_step, htau_step⟩ := ac.trans_step ht0
          (ac.norm_grad_le _) (ac.norm_grad_le _) (ac.norm_P_le u)
          (fun h => ac.primalAdj_ne huv (ac.P_inj h)) eu ev
        refine ⟨Φj, ?_, ?_, hφ_j⟩
        · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
        · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
  -- Step 4: For each face `i`, pick a simple trail in `T` from `f₀` to `i` (length ≤ T.card < mFaces).
  have hface_ex : ∀ i : ac.C.FaceIdx, ∃ Φi : Rigid2D,
      rotErr Φi.θ ≤ ac.C_rot * t ∧
      ‖Φi.t‖ ≤ ac.C_tau * t ∧
      (∀ v : Fin ac.C.n, memFace v ac.C.faces[i] →
        φ' (ac.C.faceFinset (ac.pts F s) i) (ac.pts F s v) = Φi.apply (flat t (ac.grad i) (ac.P v))) := by
    intro i
    obtain ⟨P, hP⟩ := (ac.C.dualGraph.reachable_iff_exists_trail T f₀ i).mp (hTconn f₀ i)
    obtain ⟨Φi, hrot_i, htau_i, hφ_i⟩ := hwalk_frame i P hP.1
    have hlen : P.length ≤ ac.C.faces.length := by
      have hsub : P.toFinset ⊆ T := by
        intro e he; exact hP.1.mem_edges (List.mem_toFinset.mp he)
      have hcard_le : P.length ≤ T.card := by
        rw [← List.toFinset_card_of_nodup hP.2]
        exact Finset.card_le_card hsub
      omega
    have hlenR : (P.length : ℝ) ≤ ac.mFaces := by unfold mFaces; exact_mod_cast hlen
    refine ⟨Φi, ?_, ?_, hφ_i⟩
    · unfold C_rot
      have h1 : (P.length : ℝ) * ac.Gmax ^ 2 * t ≤ ac.mFaces * ac.Gmax ^ 2 * t := by
        have : 0 ≤ ac.Gmax ^ 2 * t := by positivity
        nlinarith
      linarith
    · unfold C_tau
      have h1 : (P.length : ℝ) * (2 * ac.Gmax ^ 2 * ac.Rmax * t) ≤
          ac.mFaces * (2 * ac.Gmax ^ 2 * ac.Rmax * t) := by
        have := ac.Rmax_pos
        have : 0 ≤ 2 * ac.Gmax ^ 2 * ac.Rmax * t := by positivity
        nlinarith
      linarith
  let Φ : ac.C.FaceIdx → Rigid2D := fun i => (hface_ex i).choose
  have hΦ_spec : ∀ i : ac.C.FaceIdx,
      rotErr (Φ i).θ ≤ ac.C_rot * t ∧
      ‖(Φ i).t‖ ≤ ac.C_tau * t ∧
      (∀ v : Fin ac.C.n, memFace v ac.C.faces[i] →
        φ' (ac.C.faceFinset (ac.pts F s) i) (ac.pts F s v) = (Φ i).apply (flat t (ac.grad i) (ac.P v))) :=
    fun i => (hface_ex i).choose_spec
  let fr : CapFrames ac t par :=
    { Φ := Φ
      hrot := fun i => (hΦ_spec i).1
      htau := fun i => (hΦ_spec i).2.1
      hinge := by
        intro u v huv hp1 hp2
        obtain ⟨k, hk⟩ := ac.exists_edgeIdx_of_primalAdj huv
        have hkT : k ∈ T := by
          by_contra hknot
          have hpar_e := (hTcompl k).mp hknot
          rcases hk with h | h
          · rw [h] at hpar_e; rcases hpar_e with h1 | h2; exact hp1 h1; exact hp2 h2
          · rw [h] at hpar_e; rcases hpar_e with h1 | h2; exact hp2 h1; exact hp1 h2
        have hh_k : Hinged φ' (ac.C.faceFinset (ac.pts F s) (ac.C.face1 k))
                              (ac.C.faceFinset (ac.pts F s) (ac.C.face2 k)) :=
          (hhinge_iff _ _).mp (hThinged k hkT)
        have hh_LR : Hinged φ' (ac.C.faceFinset (ac.pts F s) (ac.leftFace u v))
                               (ac.C.faceFinset (ac.pts F s) (ac.rightFace u v)) := by
          rcases hk with h | h <;> rcases ac.leftFace_rightFace_of_edgeIdx k with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h] at h1 h2; rw [h1, h2]; exact hh_k
          · rw [h] at h1 h2; rw [h1, h2]; exact hinged_symm φ' hh_k
          · rw [h] at h1 h2
            have hL : ac.leftFace u v = ac.C.face2 k := h2
            have hR : ac.rightFace u v = ac.C.face1 k := h1
            rw [hL, hR]; exact hinged_symm φ' hh_k
          · rw [h] at h1 h2
            have hL : ac.leftFace u v = ac.C.face1 k := h2
            have hR : ac.rightFace u v = ac.C.face2 k := h1
            rw [hL, hR]; exact hh_k
        obtain ⟨eu, ev⟩ := ac.hinged_eq_endpoints huv hh_LR
        obtain ⟨huL, hvL⟩ := hasDirEdge_mem (ac.leftFace_hasDirEdge huv)
        obtain ⟨hvR, huR⟩ := hasDirEdge_mem (ac.rightFace_hasDirEdge huv)
        rw [(hΦ_spec _).2.2 u huL, (hΦ_spec _).2.2 u huR] at eu
        rw [(hΦ_spec _).2.2 v hvL, (hΦ_spec _).2.2 v hvR] at ev
        exact ⟨eu, ev⟩ }
  exact ⟨par, φ', fr, hrim, hdev', hhinge_iff, hno', fun i v hv => (hΦ_spec i).2.2 v hv⟩

/-- **Standalone `O(s²)` Unfolded Vertex Position Drift Theorem:**
In any normalized non-overlapping connected development `φ'` of `ac.capFaceFinsets F s` (`0 < s`),
every unfolded vertex lies within `ac.C_pos * s²` of its planar projection `ac.P v`. -/
theorem unfolded_pos_drift_le (F : CapFrame) {s : ℝ} (hs0 : 0 < s)
    (φ : Finset E3 → E3 → E2)
    (hdev : IsDevelopment (ac.capFaceFinsets F s) φ)
    (hconn : IsConnected (ac.capFaceFinsets F s) φ)
    (hno : ¬ Overlaps (ac.capFaceFinsets F s) φ) :
    ∃ φ' : Finset E3 → E3 → E2,
      IsDevelopment (ac.capFaceFinsets F s) φ' ∧
      ¬ Overlaps (ac.capFaceFinsets F s) φ' ∧
      ∀ i : ac.C.FaceIdx, ∀ v : Fin ac.C.n, memFace v ac.C.faces[i] →
        ‖φ' (ac.C.faceFinset (ac.pts F s) i) (ac.pts F s v) - ac.P v‖ ≤ ac.C_pos * s ^ 2 := by
  obtain ⟨par, φ', fr, _, hdev', _, hno', hmatch⟩ :=
    ac.exists_frames_of_nonoverlapping F hs0 φ hdev hconn hno
  refine ⟨φ', hdev', hno', fun i v hv => ?_⟩
  rw [hmatch i v hv]
  exact fr.norm_X_sub_le (sq_nonneg s) i (ac.norm_P_le v)

/-! ## Section 5: Standalone 3D Angle Defect Asymptotics `K_z(s) = s² κ_z + O(s⁴)` -/

/-- Exact tangent-based error bound `|arctan x - x| ≤ x²` for all `x : ℝ`. -/
private theorem abs_arctan_sub_self_le_sq (x : ℝ) : |Real.arctan x - x| ≤ x ^ 2 := by
  let g : ℝ → ℝ := fun y => Real.arctan y - y
  have hg_deriv : ∀ y, HasDerivAt g (-(y ^ 2 / (1 + y ^ 2))) y := by
    intro y
    have h1 : HasDerivAt Real.arctan (1 / (1 + y ^ 2)) y := Real.hasDerivAt_arctan y
    have h2 : HasDerivAt (fun z : ℝ => z) 1 y := hasDerivAt_id y
    have h3 := h1.sub h2
    have heq : 1 / (1 + y ^ 2) - 1 = -(y ^ 2 / (1 + y ^ 2)) := by
      have hpos : 1 + y ^ 2 ≠ 0 := by positivity
      field_simp [hpos]; ring
    rwa [heq] at h3
  have hg_bound : ∀ y, |y| ≤ |x| → ‖-(y ^ 2 / (1 + y ^ 2))‖ ≤ |x| := by
    intro y hy
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    have hy1 : y ^ 2 / (1 + y ^ 2) ≤ |y| := by
      rw [div_le_iff₀ (by positivity)]
      have : |y| ^ 2 = y ^ 2 := sq_abs y
      nlinarith [sq_nonneg (|y| - 1), abs_nonneg y]
    exact le_trans hy1 hy
  rcases le_total 0 x with hx | hx
  · have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun y => -(y ^ 2 / (1 + y ^ 2))) (s := Set.Icc 0 x)
      (fun y _ => (hg_deriv y).hasDerivWithinAt)
      (fun y hy => hg_bound y (by rw [abs_of_nonneg hy.1, abs_of_nonneg hx]; exact hy.2))
      (convex_Icc 0 x) ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx] at hmv
    simpa [g, sq] using hmv
  · have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun y => -(y ^ 2 / (1 + y ^ 2))) (s := Set.Icc x 0)
      (fun y _ => (hg_deriv y).hasDerivWithinAt)
      (fun y hy => hg_bound y (by rw [abs_of_nonpos hy.2, abs_of_nonpos hx]; linarith [hy.1]))
      (convex_Icc x 0) ⟨hx, le_rfl⟩ ⟨le_rfl, hx⟩
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have hsq : |x| * |x| = x ^ 2 := by rw [← sq, sq_abs]
    simpa [g, hsq] using hmv

/-- Signed ray deflection angle of `flat t G e` relative to unit vector `e ∈ E2`. -/
@[expose] noncomputable def flatRayDeflect (t : ℝ) (G e : E2) : ℝ :=
  Real.arctan ((flatK t G * inner ℝ G e * det2 0 e G) / (1 + flatK t G * inner ℝ G e ^ 2))

private theorem rot2_flatRayDeflect {t : ℝ} (ht : 0 ≤ t) (G e : E2) (he : ‖e‖ = 1) :
    (1 / ‖flat t G e‖) • flat t G e = rot2 (flatRayDeflect t G e) e := by
  set k := flatK t G
  have hk0 : 0 ≤ k := flatK_nonneg ht G
  set a := 1 + k * inner ℝ G e ^ 2
  set b := k * inner ℝ G e * det2 0 e G
  have ha_pos : 0 < a := by positivity
  -- Decompose `flat t G e = a • e + b • rot90 e`.
  have hdecomp : flat t G e = a • e + b • rot90 e := by
    have hG_basis : G = (inner ℝ G e) • e + (det2 0 e G) • rot90 e := by
      have he_sq : e 0 ^ 2 + e 1 ^ 2 = 1 := by rw [← e2_norm_sq, he]; norm_num
      apply e2_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e2_inner, det2_zero_eq, rot90_apply_zero]
        linear_combination -(G 0) * he_sq
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e2_inner, det2_zero_eq, rot90_apply_one]
        linear_combination -(G 1) * he_sq
    calc flat t G e = e + (k * inner ℝ G e) • G := rfl
      _ = e + (k * inner ℝ G e) • ((inner ℝ G e) • e + (det2 0 e G) • rot90 e) := by
          conv_lhs => rhs; rhs; rw [hG_basis]
      _ = (1 + k * inner ℝ G e ^ 2) • e + (k * inner ℝ G e * det2 0 e G) • rot90 e := by
          rw [smul_add, smul_smul, smul_smul, add_smul, one_smul]
          have h1 : k * inner ℝ G e * inner ℝ G e = k * inner ℝ G e ^ 2 := by ring
          rw [h1]; abel
      _ = a • e + b • rot90 e := rfl
  have hnorm_sq : ‖flat t G e‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [hdecomp, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      rot90_norm, he, mul_one, mul_one, real_inner_smul_left, real_inner_smul_right]
    have horth : inner ℝ e (rot90 e) = 0 := by rw [e2_inner]; simp [rot90]; ring
    rw [horth, mul_zero, mul_zero, mul_zero, add_zero, sq_abs, sq_abs]
  have hnorm_pos : 0 < ‖flat t G e‖ := by
    have := norm_flat_ge ht G e; rw [he] at this; linarith
  have hnorm_eq : ‖flat t G e‖ = a * Real.sqrt (1 + (b / a) ^ 2) := by
    have hsq : ‖flat t G e‖ ^ 2 = (a * Real.sqrt (1 + (b / a) ^ 2)) ^ 2 := by
      rw [hnorm_sq, mul_pow a, Real.sq_sqrt (by positivity)]
      field_simp [ha_pos.ne']
    nlinarith [hnorm_pos, mul_pos ha_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + (b / a) ^ 2))]
  have hfrd : flatRayDeflect t G e = Real.arctan (b / a) := rfl
  have hcos : Real.cos (flatRayDeflect t G e) = a / ‖flat t G e‖ := by
    rw [hfrd, Real.cos_arctan, hnorm_eq]
    have hsq_pos : 0 < Real.sqrt (1 + (b / a) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp [ha_pos.ne', hsq_pos.ne']
  have hsin : Real.sin (flatRayDeflect t G e) = b / ‖flat t G e‖ := by
    rw [hfrd, Real.sin_arctan, hnorm_eq]
    have hsq_pos : 0 < Real.sqrt (1 + (b / a) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp [ha_pos.ne', hsq_pos.ne']
  set n := ‖flat t G e‖
  have hn_pos : 0 < n := hnorm_pos
  have h1 : (1 / n) • flat t G e = (1 / n) • (a • e + b • rot90 e) := by rw [hdecomp]
  rw [h1]
  apply e2_ext
  · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, rot2, mkE2_apply_zero, rot90_apply_zero,
      hcos, hsin]
    field_simp [hn_pos.ne']; ring
  · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, rot2, mkE2_apply_one, rot90_apply_one,
      hcos, hsin]
    field_simp [hn_pos.ne']; ring

private theorem abs_flatRayDeflect_sub_le {t : ℝ} (ht : 0 ≤ t) (G e : E2) (he : ‖e‖ = 1) :
    |flatRayDeflect t G e - (t / 2) * inner ℝ G e * det2 0 e G| ≤ 2 * ‖G‖ ^ 4 * t ^ 2 := by
  set k := flatK t G
  have hk0 : 0 ≤ k := flatK_nonneg ht G
  have hk1 : k ≤ t / 2 := flatK_le ht G
  have hk2 : |k - t / 2| ≤ t ^ 2 * ‖G‖ ^ 2 / 8 := abs_flatK_sub_le ht G
  set g1 := inner ℝ G e
  set g2 := det2 0 e G
  have hg1 : |g1| ≤ ‖G‖ := by simpa [he] using abs_real_inner_le_norm G e
  have hg2 : |g2| ≤ ‖G‖ := by simpa [he] using abs_det2_zero_le e G
  set a := k * g1 ^ 2
  set b := k * g1 * g2
  have ha0 : 0 ≤ a := by positivity
  have ha_le : a ≤ (t / 2) * ‖G‖ ^ 2 := by
    have hg1sq : g1 ^ 2 ≤ ‖G‖ ^ 2 := by
      rw [← sq_abs g1]; exact pow_le_pow_left₀ (abs_nonneg _) hg1 2
    exact mul_le_mul hk1 hg1sq (sq_nonneg _) (by positivity)
  have hb_le : |b| ≤ (t / 2) * ‖G‖ ^ 2 := by
    dsimp only [b]
    rw [abs_mul, abs_mul, abs_of_nonneg hk0, mul_assoc]
    have hprod : |g1| * |g2| ≤ ‖G‖ ^ 2 := by
      calc |g1| * |g2| ≤ ‖G‖ * ‖G‖ := mul_le_mul hg1 hg2 (abs_nonneg _) (norm_nonneg _)
        _ = ‖G‖ ^ 2 := by ring
    exact mul_le_mul hk1 hprod (by positivity) (by positivity)
  set x := b / (1 + a)
  have h1a : 1 ≤ 1 + a := by linarith
  have h1a_pos : 0 < 1 + a := by linarith
  have hx_le : |x| ≤ |b| := by
    dsimp only [x]
    rw [abs_div, abs_of_pos h1a_pos]
    exact div_le_self (abs_nonneg b) h1a
  have h1 : |Real.arctan x - x| ≤ (1 / 4) * ‖G‖ ^ 4 * t ^ 2 := by
    refine le_trans (abs_arctan_sub_self_le_sq x) ?_
    have hsq : x ^ 2 ≤ ((t / 2) * ‖G‖ ^ 2) ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg x) (le_trans hx_le hb_le) 2
    linarith [show ((t / 2) * ‖G‖ ^ 2) ^ 2 = (1 / 4) * ‖G‖ ^ 4 * t ^ 2 by ring]
  have h2 : |x - b| ≤ (1 / 4) * ‖G‖ ^ 4 * t ^ 2 := by
    have hdiff : x - b = -(b * a) / (1 + a) := by
      dsimp only [x]; field_simp [h1a_pos.ne']; ring
    rw [hdiff, abs_div, abs_neg, abs_mul, abs_of_nonneg ha0, abs_of_pos h1a_pos]
    refine le_trans (div_le_self (mul_nonneg (abs_nonneg b) ha0) h1a) ?_
    calc |b| * a ≤ ((t / 2) * ‖G‖ ^ 2) * ((t / 2) * ‖G‖ ^ 2) :=
          mul_le_mul hb_le ha_le ha0 (by positivity)
      _ = (1 / 4) * ‖G‖ ^ 4 * t ^ 2 := by ring
  have h3 : |b - (t / 2) * g1 * g2| ≤ (1 / 8) * ‖G‖ ^ 4 * t ^ 2 := by
    have hdiff : b - (t / 2) * g1 * g2 = (k - t / 2) * (g1 * g2) := by dsimp only [b]; ring
    rw [hdiff, abs_mul, abs_mul]
    have hprod : |g1| * |g2| ≤ ‖G‖ ^ 2 := by
      calc |g1| * |g2| ≤ ‖G‖ * ‖G‖ := mul_le_mul hg1 hg2 (abs_nonneg _) (norm_nonneg _)
        _ = ‖G‖ ^ 2 := by ring
    calc |k - t / 2| * (|g1| * |g2|) ≤ (t ^ 2 * ‖G‖ ^ 2 / 8) * ‖G‖ ^ 2 :=
          mul_le_mul hk2 hprod (by positivity) (by positivity)
      _ = (1 / 8) * ‖G‖ ^ 4 * t ^ 2 := by ring
  have htri : |Real.arctan x - (t / 2) * g1 * g2| ≤
      |Real.arctan x - x| + |x - b| + |b - (t / 2) * g1 * g2| := by
    have : Real.arctan x - (t / 2) * g1 * g2 = (Real.arctan x - x) + (x - b) + (b - (t / 2) * g1 * g2) := by ring
    rw [this]
    exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
  change |Real.arctan x - (t / 2) * g1 * g2| ≤ 2 * ‖G‖ ^ 4 * t ^ 2
  have hnn : 0 ≤ ‖G‖ ^ 4 * t ^ 2 := by positivity
  linarith

/-- Cyclic corner-angle sum around vertex `z` along a cyclic CCW spoke list `nbrs`. -/
@[expose] noncomputable def cyclicAngleSum3D (F : CapFrame) (s : ℝ) (z : Fin ac.C.n) :
    List (Fin ac.C.n) → ℝ
  | [] => 0
  | w0 :: rest =>
    let rec go : Fin ac.C.n → List (Fin ac.C.n) → ℝ
      | prev, [] => InnerProductGeometry.angle (ac.pts F s prev - ac.pts F s z) (ac.pts F s w0 - ac.pts F s z)
      | prev, nxt :: tl =>
        InnerProductGeometry.angle (ac.pts F s prev - ac.pts F s z) (ac.pts F s nxt - ac.pts F s z) +
          go nxt tl
    go w0 rest

/-- Cyclic planar corner-angle sum around vertex `z` along `nbrs` (`= 2π` for a full CCW star). -/
@[expose] noncomputable def cyclicAngleSum2D (z : Fin ac.C.n) :
    List (Fin ac.C.n) → ℝ
  | [] => 0
  | w0 :: rest =>
    let rec go : Fin ac.C.n → List (Fin ac.C.n) → ℝ
      | prev, [] => InnerProductGeometry.angle (ac.P prev - ac.P z) (ac.P w0 - ac.P z)
      | prev, nxt :: tl =>
        InnerProductGeometry.angle (ac.P prev - ac.P z) (ac.P nxt - ac.P z) +
          go nxt tl
    go w0 rest

/-- Single-face 3D-vs-2D corner angle difference identity:
for `0 ≤ t` small enough that `|δ₁|, |δ₂|` keep the angle in `(0, π)`,
`angle_3D(z; u, v) - angle_2D(z; u, v) = flatRayDeflect t G e_v - flatRayDeflect t G e_u`! -/
theorem face_angle3D_sub_angle2D (F : CapFrame) {s : ℝ} (i : ac.C.FaceIdx)
    {z u v : Fin ac.C.n} (hdir_zu : hasDirEdge ac.C.faces[i] z u)
    (hdir_vz : hasDirEdge ac.C.faces[i] v z)
    (hsmall : s ^ 2 * ac.Gmax ^ 2 ≤ min (ac.Dmin / (8 * ac.Rmax ^ 2)) (1 / 4)) :
    let eu := (1 / ‖ac.P u - ac.P z‖) • (ac.P u - ac.P z)
    let ev := (1 / ‖ac.P v - ac.P z‖) • (ac.P v - ac.P z)
    InnerProductGeometry.angle (ac.pts F s u - ac.pts F s z) (ac.pts F s v - ac.pts F s z) -
      InnerProductGeometry.angle (ac.P u - ac.P z) (ac.P v - ac.P z) =
      flatRayDeflect (s ^ 2) (ac.grad i) ev - flatRayDeflect (s ^ 2) (ac.grad i) eu := by
  intro eu ev
  set t := s ^ 2
  have ht0 : 0 ≤ t := sq_nonneg s
  set G := ac.grad i
  obtain ⟨h12, h13, h23⟩ := ac.face_corners_ne i
  obtain ⟨hz, hu⟩ := hasDirEdge_mem hdir_zu
  obtain ⟨hv, _⟩ := hasDirEdge_mem hdir_vz
  have hzu : u ≠ z := by
    rcases hdir_zu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h12.symm
    · exact h23.symm
    · exact h13
  have hzv : v ≠ z := by
    rcases hdir_vz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h12
    · exact h23
    · exact h13.symm
  have hnu_pos : 0 < ‖ac.P u - ac.P z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hzu (ac.P_inj h))
  have hnv_pos : 0 < ‖ac.P v - ac.P z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hzv (ac.P_inj h))
  have heu_norm : ‖eu‖ = 1 := by
    dsimp only [eu]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), one_div_mul_cancel hnu_pos.ne']
  have hev_norm : ‖ev‖ = 1 := by
    dsimp only [ev]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), one_div_mul_cancel hnv_pos.ne']
  -- Step 1: 3D angle equals 2D angle of `flat t G eu` and `flat t G ev`!
  have hang3_eq : InnerProductGeometry.angle (ac.pts F s u - ac.pts F s z) (ac.pts F s v - ac.pts F s z) =
      InnerProductGeometry.angle (flat t G eu) (flat t G ev) := by
    have hcos_eq : inner ℝ (ac.pts F s u - ac.pts F s z) (ac.pts F s v - ac.pts F s z) /
        (‖ac.pts F s u - ac.pts F s z‖ * ‖ac.pts F s v - ac.pts F s z‖) =
        inner ℝ (flat t G (ac.P u - ac.P z)) (flat t G (ac.P v - ac.P z)) /
        (‖flat t G (ac.P u - ac.P z)‖ * ‖flat t G (ac.P v - ac.P z)‖) := by
      have hn1 : ‖ac.pts F s u - ac.pts F s z‖ = ‖flat t G (ac.P u - ac.P z)‖ := by
        rw [← dist_eq_norm, flat_sub, ← dist_eq_norm]; exact (ac.dist_flat_eq_dist_pts F s i hu hz).symm
      have hn2 : ‖ac.pts F s v - ac.pts F s z‖ = ‖flat t G (ac.P v - ac.P z)‖ := by
        rw [← dist_eq_norm, flat_sub, ← dist_eq_norm]; exact (ac.dist_flat_eq_dist_pts F s i hv hz).symm
      have hn3 : ‖(ac.pts F s u - ac.pts F s z) - (ac.pts F s v - ac.pts F s z)‖ =
          ‖flat t G (ac.P u - ac.P z) - flat t G (ac.P v - ac.P z)‖ := by
        have h1 : (ac.pts F s u - ac.pts F s z) - (ac.pts F s v - ac.pts F s z) =
            ac.pts F s u - ac.pts F s v := by abel
        have h2 : flat t G (ac.P u - ac.P z) - flat t G (ac.P v - ac.P z) =
            flat t G (ac.P u) - flat t G (ac.P v) := by rw [flat_sub, flat_sub]; abel
        rw [h1, h2, ← dist_eq_norm, ← dist_eq_norm]
        exact (ac.dist_flat_eq_dist_pts F s i hu hv).symm
      have hinner_eq : inner ℝ (ac.pts F s u - ac.pts F s z) (ac.pts F s v - ac.pts F s z) =
          inner ℝ (flat t G (ac.P u - ac.P z)) (flat t G (ac.P v - ac.P z)) := by
        have l1 := norm_sub_sq_real (ac.pts F s u - ac.pts F s z) (ac.pts F s v - ac.pts F s z)
        have l2 := norm_sub_sq_real (flat t G (ac.P u - ac.P z)) (flat t G (ac.P v - ac.P z))
        rw [hn1, hn2, hn3] at l1; linarith
      rw [hinner_eq, hn1, hn2]
    unfold InnerProductGeometry.angle
    rw [hcos_eq]
    congr 1
    dsimp only [eu, ev]
    rw [flat_smul, flat_smul, real_inner_smul_left, real_inner_smul_right,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity), abs_of_pos (by positivity)]
    field_simp [hnu_pos.ne', hnv_pos.ne']
  -- Step 2: 2D angle `α2 = angle eu ev` satisfies `ev = rot2 α2 eu`!
  set α2 := InnerProductGeometry.angle (ac.P u - ac.P z) (ac.P v - ac.P z)
  have hα2_eq : α2 = InnerProductGeometry.angle eu ev := by
    unfold α2 InnerProductGeometry.angle
    congr 1
    dsimp only [eu, ev]
    rw [real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    field_simp [hnu_pos.ne', hnv_pos.ne']
  have hsucc_uv : succInFace ac.C.faces[i] u = v := by
    rcases hdir_zu with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hdir_vz with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact absurd (h1.trans h4.symm) h12
    · exact absurd (h1.trans h4.symm) h13
    · subst h2 h3; unfold succInFace; split_ifs with ha hb
      · exact absurd ha h12.symm
      · rfl
      · exact absurd rfl hb
    · subst h2 h3; unfold succInFace; split_ifs with ha hb
      · exact absurd ha h13.symm
      · exact absurd hb h23.symm
      · rfl
    · exact absurd (h1.trans h4.symm) h23
    · exact absurd (h1.trans h4.symm) h12.symm
    · exact absurd (h1.trans h4.symm) h23.symm
    · subst h2 h3; unfold succInFace; split_ifs with ha
      · rfl
      · exact absurd rfl ha
    · exact absurd (h1.trans h4.symm) h13.symm
  have hdet_face : det2 0 (ac.P u - ac.P z) (ac.P v - ac.P z) =
      det2 (ac.P ac.C.faces[i].1) (ac.P ac.C.faces[i].2.1) (ac.P ac.C.faces[i].2.2) := by
    rw [← det2_eq_det2_zero, ← hsucc_uv]
    exact (det2_of_hasDirEdge ac.P h12 h13 h23 hdir_zu).symm
  have hdet_uv : 0 < det2 0 eu ev := by
    dsimp only [eu, ev]
    rw [det2_zero_smul_left, det2_zero_smul_right, hdet_face]
    exact mul_pos (by positivity) (mul_pos (by positivity) (ac.face_pos i))
  have hcos_α2 : Real.cos α2 = inner ℝ eu ev := by
    rw [hα2_eq, InnerProductGeometry.cos_angle, heu_norm, hev_norm, mul_one, div_one]
  have hsin_α2 : Real.sin α2 = det2 0 eu ev := by
    have hnonneg : 0 ≤ Real.sin α2 :=
      Real.sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
        (InnerProductGeometry.angle_le_pi _ _)
    have hsq : Real.sin α2 ^ 2 = (det2 0 eu ev) ^ 2 := by
      have h1 : Real.sin α2 ^ 2 = 1 - Real.cos α2 ^ 2 := by linarith [Real.cos_sq_add_sin_sq α2]
      rw [h1, hcos_α2, e2_inner, det2_zero_eq]
      have hu1 : eu 0 ^ 2 + eu 1 ^ 2 = 1 := by rw [← e2_norm_sq, heu_norm]; norm_num
      have hv1 : ev 0 ^ 2 + ev 1 ^ 2 = 1 := by rw [← e2_norm_sq, hev_norm]; norm_num
      nlinarith
    nlinarith
  have hev_rot : ev = rot2 α2 eu := by
    have hu1 : eu 0 ^ 2 + eu 1 ^ 2 = 1 := by rw [← e2_norm_sq, heu_norm]; norm_num
    apply e2_ext
    · simp only [rot2, mkE2_apply_zero, hcos_α2, hsin_α2, e2_inner, det2_zero_eq]
      linear_combination -(ev 0) * hu1
    · simp only [rot2, mkE2_apply_one, hcos_α2, hsin_α2, e2_inner, det2_zero_eq]
      linear_combination -(ev 1) * hu1
  -- Step 3: `α3 = α2 + δv - δu` lies in `[0, π]`, so `arccos (cos α3) = α3`!
  set δu := flatRayDeflect t G eu
  set δv := flatRayDeflect t G ev
  have hδ_le : ∀ e : E2, ‖e‖ = 1 → |flatRayDeflect t G e| ≤ (t / 2) * ac.Gmax ^ 2 := by
    intro e he
    unfold flatRayDeflect
    have hk0 := flatK_nonneg ht0 G
    have hk1 := flatK_le ht0 G
    have hG2 : ‖G‖ ^ 2 ≤ ac.Gmax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (ac.norm_grad_le i) 2
    have h1a : 1 ≤ 1 + flatK t G * inner ℝ G e ^ 2 := by nlinarith [sq_nonneg (inner ℝ G e)]
    have h1a_pos : 0 < 1 + flatK t G * inner ℝ G e ^ 2 := by linarith
    set x := (flatK t G * inner ℝ G e * det2 0 e G) / (1 + flatK t G * inner ℝ G e ^ 2)
    have hatan : |Real.arctan x| ≤ |x| := by
      have hderiv : ∀ y : ℝ, HasDerivAt Real.arctan (1 / (1 + y ^ 2)) y := Real.hasDerivAt_arctan
      have hbd : ∀ y : ℝ, ‖(1 : ℝ) / (1 + y ^ 2)‖ ≤ 1 := by
        intro y; rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact div_le_one_of_le₀ (by nlinarith [sq_nonneg y]) (by positivity)
      rcases le_total 0 x with hx | hx
      · have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := Real.arctan) (f' := fun y : ℝ => 1 / (1 + y ^ 2)) (s := Set.Icc 0 x)
          (fun y _ => (hderiv y).hasDerivWithinAt) (fun y _ => hbd y)
          (convex_Icc 0 x) ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩
        simpa [Real.arctan_zero, Real.norm_eq_abs] using hmv
      · have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := Real.arctan) (f' := fun y : ℝ => 1 / (1 + y ^ 2)) (s := Set.Icc x 0)
          (fun y _ => (hderiv y).hasDerivWithinAt) (fun y _ => hbd y)
          (convex_Icc x 0) ⟨hx, le_rfl⟩ ⟨le_rfl, hx⟩
        simpa [Real.arctan_zero, Real.norm_eq_abs] using hmv
    refine le_trans hatan ?_
    dsimp only [x]
    rw [abs_div, abs_of_pos h1a_pos]
    refine le_trans (div_le_self (abs_nonneg _) h1a) ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hk0]
    have hg1 : |inner ℝ G e| ≤ ‖G‖ := by simpa [he] using abs_real_inner_le_norm G e
    have hg2 : |det2 0 e G| ≤ ‖G‖ := by simpa [he] using abs_det2_zero_le e G
    calc flatK t G * |inner ℝ G e| * |det2 0 e G|
        ≤ (t / 2) * ‖G‖ * ‖G‖ := by gcongr
      _ = (t / 2) * ‖G‖ ^ 2 := by ring
      _ ≤ (t / 2) * ac.Gmax ^ 2 := by gcongr
  have hsin_lb : ac.Dmin / (4 * ac.Rmax ^ 2) ≤ Real.sin α2 := by
    rw [hsin_α2]
    dsimp only [eu, ev]
    rw [det2_zero_smul_left, det2_zero_smul_right, hdet_face]
    have hdu : ‖ac.P u - ac.P z‖ ≤ 2 * ac.Rmax := ac.norm_P_sub_le u z
    have hdv : ‖ac.P v - ac.P z‖ ≤ 2 * ac.Rmax := ac.norm_P_sub_le v z
    have hprod : ‖ac.P u - ac.P z‖ * ‖ac.P v - ac.P z‖ ≤ 4 * ac.Rmax ^ 2 := by
      have := ac.Rmax_pos; nlinarith
    have hDm := ac.Dmin_le_det2 i
    have h1 : ac.Dmin / (4 * ac.Rmax ^ 2) ≤ ac.Dmin / (‖ac.P u - ac.P z‖ * ‖ac.P v - ac.P z‖) :=
      div_le_div_of_nonneg_left ac.Dmin_pos.le (mul_pos hnu_pos hnv_pos) hprod
    have h2 : ac.Dmin / (‖ac.P u - ac.P z‖ * ‖ac.P v - ac.P z‖) ≤
        det2 (ac.P ac.C.faces[i].1) (ac.P ac.C.faces[i].2.1) (ac.P ac.C.faces[i].2.2) /
          (‖ac.P u - ac.P z‖ * ‖ac.P v - ac.P z‖) :=
      div_le_div_of_nonneg_right hDm (mul_pos hnu_pos hnv_pos).le
    have heq_div : 1 / ‖ac.P u - ac.P z‖ * (1 / ‖ac.P v - ac.P z‖ *
        det2 (ac.P ac.C.faces[i].1) (ac.P ac.C.faces[i].2.1) (ac.P ac.C.faces[i].2.2)) =
        det2 (ac.P ac.C.faces[i].1) (ac.P ac.C.faces[i].2.1) (ac.P ac.C.faces[i].2.2) /
          (‖ac.P u - ac.P z‖ * ‖ac.P v - ac.P z‖) := by ring
    linarith
  have hsin_le_self : ∀ x : ℝ, 0 ≤ x → Real.sin x ≤ x := by
    intro x hx
    have hbd : ∀ y : ℝ, ‖Real.cos y‖ ≤ 1 := fun y => by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one y
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.sin) (f' := Real.cos) (s := Set.Icc 0 x)
      (fun y _ => (Real.hasDerivAt_sin y).hasDerivWithinAt) (fun y _ => hbd y)
      (convex_Icc 0 x) ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩
    simp only [Real.sin_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hx, one_mul] at hmv
    exact le_trans (le_abs_self _) hmv
  have hα2_lo : ac.Dmin / (4 * ac.Rmax ^ 2) ≤ α2 := by
    have h0 : 0 ≤ α2 := InnerProductGeometry.angle_nonneg _ _
    linarith [hsin_le_self α2 h0]
  have hα2_hi : α2 ≤ Real.pi - ac.Dmin / (4 * ac.Rmax ^ 2) := by
    have h0 : 0 ≤ Real.pi - α2 := by linarith [InnerProductGeometry.angle_le_pi (ac.P u - ac.P z) (ac.P v - ac.P z)]
    have hsin_le := hsin_le_self (Real.pi - α2) h0
    rw [Real.sin_pi_sub] at hsin_le
    linarith
  have hδu_le : |δu| ≤ (t / 2) * ac.Gmax ^ 2 := hδ_le eu heu_norm
  have hδv_le : |δv| ≤ (t / 2) * ac.Gmax ^ 2 := hδ_le ev hev_norm
  have hsmall1 : t * ac.Gmax ^ 2 ≤ ac.Dmin / (8 * ac.Rmax ^ 2) :=
    le_trans hsmall (min_le_left _ _)
  have hhalf : (t / 2) * ac.Gmax ^ 2 = (t * ac.Gmax ^ 2) / 2 := by ring
  have hdiv : ac.Dmin / (4 * ac.Rmax ^ 2) = 2 * (ac.Dmin / (8 * ac.Rmax ^ 2)) := by ring
  have hα3_lo : 0 ≤ α2 + δv - δu := by
    have h1 := abs_le.mp hδu_le
    have h2 := abs_le.mp hδv_le
    have hDpos : 0 < ac.Dmin / (8 * ac.Rmax ^ 2) := by have := ac.Dmin_pos; have := ac.Rmax_pos; positivity
    linarith
  have hα3_hi : α2 + δv - δu ≤ Real.pi := by
    have h1 := abs_le.mp hδu_le
    have h2 := abs_le.mp hδv_le
    have hDpos : 0 < ac.Dmin / (8 * ac.Rmax ^ 2) := by have := ac.Dmin_pos; have := ac.Rmax_pos; positivity
    linarith
  -- Now `inner (flat eu / ‖flat eu‖) (flat ev / ‖flat ev‖) = cos (α2 + δv - δu)`!
  have hcos3 : inner ℝ (flat t G eu) (flat t G ev) / (‖flat t G eu‖ * ‖flat t G ev‖) =
      Real.cos (α2 + δv - δu) := by
    have hunit : inner ℝ ((1 / ‖flat t G eu‖) • flat t G eu) ((1 / ‖flat t G ev‖) • flat t G ev) =
        inner ℝ (flat t G eu) (flat t G ev) / (‖flat t G eu‖ * ‖flat t G ev‖) := by
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [← hunit]
    have hru : (1 / ‖flat t G eu‖) • flat t G eu = rot2 δu eu := rot2_flatRayDeflect ht0 G eu heu_norm
    have hrv : (1 / ‖flat t G ev‖) • flat t G ev = rot2 δv ev := rot2_flatRayDeflect ht0 G ev hev_norm
    rw [hru, hrv, hev_rot, ← rot2_add]
    have hu1 : eu 0 ^ 2 + eu 1 ^ 2 = 1 := by rw [← e2_norm_sq, heu_norm]; norm_num
    rw [e2_inner]
    simp only [rot2, mkE2_apply_zero, mkE2_apply_one]
    have hcos_sub : Real.cos (α2 + δv - δu) =
        Real.cos δu * Real.cos (δv + α2) + Real.sin δu * Real.sin (δv + α2) := by
      rw [show α2 + δv - δu = (δv + α2) - δu by ring, Real.cos_sub]; ring
    rw [hcos_sub]
    linear_combination
      (Real.cos δu * Real.cos (δv + α2) + Real.sin δu * Real.sin (δv + α2)) * hu1
  rw [hang3_eq]
  change InnerProductGeometry.angle (flat t G eu) (flat t G ev) - α2 = δv - δu
  unfold InnerProductGeometry.angle
  rw [hcos3, Real.arccos_cos hα3_lo hα3_hi]
  ring

/-- **3D Angle Defect Asymptotics (`angleDefect_asymptotic`):**
For ANY interior vertex `z` whose cyclic CCW neighbor list `nbrs` (`nbrs.Nodup`, matching
`ac.nbrsFinset z` with consecutive faces `leftFace z w_k = rightFace z w_{k+1}` and planar
angle sum `2π`), there exist explicit `C_K > 0` and `s₁ > 0` such that for all `0 < s ≤ s₁`:
`|(2π - cyclicAngleSum3D ac F s z nbrs) - s² * ac.kappa z| ≤ C_K * s⁴`! -/
theorem angleDefect_asymptotic (F : CapFrame) (z : Fin ac.C.n)
    (nbrs : List (Fin ac.C.n))
    (hnbrs_ne : nbrs ≠ [])
    (hnbrs_nodup : nbrs.Nodup)
    (hnbrs_mem : ∀ w : Fin ac.C.n, w ∈ nbrs ↔ w ∈ ac.nbrsFinset z)
    (hfan : ∀ (k : ℕ) (hk : k < nbrs.length),
      let w := nbrs[k]
      let w_next := nbrs[(k + 1) % nbrs.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hnbrs_ne))
      ac.leftFace z w = ac.rightFace z w_next)
    (hplanar2pi : ac.cyclicAngleSum2D z nbrs = 2 * Real.pi) :
    ∃ (C_K s₁ : ℝ), 0 < s₁ ∧ ∀ s : ℝ, 0 < s → s ≤ s₁ →
      |(2 * Real.pi - ac.cyclicAngleSum3D F s z nbrs) - s ^ 2 * ac.kappa z| ≤ C_K * s ^ 4 := by
  set C_K : ℝ := 4 * (nbrs.length : ℝ) * ac.Gmax ^ 4
  set s₁_sq : ℝ := min (ac.Dmin / (8 * ac.Rmax ^ 2)) (1 / 4) / ac.Gmax ^ 2
  have hs₁_sq_pos : 0 < s₁_sq := by
    have := ac.Dmin_pos; have := ac.Rmax_pos; have := ac.Gmax_pos
    exact div_pos (lt_min (by positivity) (by norm_num)) (by positivity)
  refine ⟨C_K, Real.sqrt s₁_sq, Real.sqrt_pos.mpr hs₁_sq_pos, ?_⟩
  intro s hs0 hs1
  have ht_small : s ^ 2 * ac.Gmax ^ 2 ≤ min (ac.Dmin / (8 * ac.Rmax ^ 2)) (1 / 4) := by
    have hs2 : s ^ 2 ≤ s₁_sq := by
      calc s ^ 2 ≤ Real.sqrt s₁_sq ^ 2 := pow_le_pow_left₀ hs0.le hs1 2
        _ = s₁_sq := Real.sq_sqrt hs₁_sq_pos.le
    have hGpos : 0 < ac.Gmax ^ 2 := by have := ac.Gmax_pos; positivity
    calc s ^ 2 * ac.Gmax ^ 2 ≤ s₁_sq * ac.Gmax ^ 2 := mul_le_mul_of_nonneg_right hs2 hGpos.le
      _ = min (ac.Dmin / (8 * ac.Rmax ^ 2)) (1 / 4) := div_mul_cancel₀ _ hGpos.ne'
  set t := s ^ 2
  have ht0 : 0 ≤ t := sq_nonneg s
  let euOf : Fin ac.C.n → E2 := fun w => (1 / ‖ac.P w - ac.P z‖) • (ac.P w - ac.P z)
  -- Express `cyclicAngleSum3D - cyclicAngleSum2D` as the telescoping sum of `flatRayDeflect`!
  cases nbrs with
  | nil => exact absurd rfl hnbrs_ne
  | cons w0 rest =>
    -- Prove telescoping helper along any suffix `rem` with head `prev`.
    have hgo_diff : ∀ (rem : List (Fin ac.C.n)) (prev : Fin ac.C.n),
        (prev ∈ w0 :: rest) →
        (∀ w ∈ rem, w ∈ w0 :: rest) →
        (∀ k (hk : k < rem.length),
          ac.leftFace z (if k = 0 then prev else rem[k - 1]'(by omega)) =
          ac.rightFace z rem[k]) →
        ac.leftFace z (rem.getLast?.getD prev) = ac.rightFace z w0 →
        cyclicAngleSum3D.go ac F s z w0 prev rem - cyclicAngleSum2D.go ac z w0 prev rem =
          flatRayDeflect t (ac.grad (ac.rightFace z w0)) (euOf w0) -
          flatRayDeflect t (ac.grad (ac.leftFace z prev)) (euOf prev) +
          (rem.map fun w =>
            flatRayDeflect t (ac.grad (ac.rightFace z w)) (euOf w) -
            flatRayDeflect t (ac.grad (ac.leftFace z w)) (euOf w)).sum := by
      intro rem
      induction rem with
      | nil =>
        intro prev hprev _ _ hlast
        simp only [List.getLast?_nil, Option.getD_none] at hlast
        simp only [cyclicAngleSum3D.go, cyclicAngleSum2D.go, List.map_nil, List.sum_nil, add_zero]
        have hadj_prev : primalAdj ac.C.intEdges z prev := (ac.mem_nbrsFinset z prev).mp ((hnbrs_mem prev).mp hprev)
        have hadj_w0 : primalAdj ac.C.intEdges z w0 := (ac.mem_nbrsFinset z w0).mp ((hnbrs_mem w0).mp (List.mem_cons_self ..))
        have h1 := ac.leftFace_hasDirEdge hadj_prev
        have h2 := ac.rightFace_hasDirEdge hadj_w0
        simp only [← hlast] at h2
        have hd := ac.face_angle3D_sub_angle2D F (ac.leftFace z prev) h1 h2 ht_small
        simpa [hlast, euOf, t] using hd
      | cons nxt tl ih =>
        intro prev hprev hrem hadj_rem hlast
        have hnxt_mem : nxt ∈ w0 :: rest := hrem nxt (List.mem_cons_self ..)
        have htl_mem : ∀ w ∈ tl, w ∈ w0 :: rest := fun w hw => hrem w (List.mem_cons_of_mem _ hw)
        have h0 : ac.leftFace z prev = ac.rightFace z nxt := by
          simpa using hadj_rem 0 (Nat.zero_lt_succ _)
        have htl_adj : ∀ k (hk : k < tl.length),
            ac.leftFace z (if k = 0 then nxt else tl[k - 1]'(by omega)) =
            ac.rightFace z tl[k] := by
          intro k hk
          have := hadj_rem (k + 1) (Nat.succ_lt_succ hk)
          cases k with
          | zero => simpa using this
          | succ k' => simpa using this
        have htl_last : ac.leftFace z (tl.getLast?.getD nxt) = ac.rightFace z w0 := by
          cases tl with
          | nil => simpa using hlast
          | cons a b =>
            have heq_l : (nxt :: a :: b).getLast?.getD prev = (a :: b).getLast?.getD nxt := by
              have hgl : (nxt :: a :: b).getLast? = (a :: b).getLast? := rfl
              rw [hgl, List.getLast?_eq_some_getLast (List.cons_ne_nil a b), Option.getD_some, Option.getD_some]
            rwa [heq_l] at hlast
        have hih := ih nxt hnxt_mem htl_mem htl_adj htl_last
        have hadj_prev : primalAdj ac.C.intEdges z prev := (ac.mem_nbrsFinset z prev).mp ((hnbrs_mem prev).mp hprev)
        have hadj_nxt : primalAdj ac.C.intEdges z nxt := (ac.mem_nbrsFinset z nxt).mp ((hnbrs_mem nxt).mp hnxt_mem)
        have h1 := ac.leftFace_hasDirEdge hadj_prev
        have h2 := ac.rightFace_hasDirEdge hadj_nxt
        simp only [← h0] at h2
        have hd := ac.face_angle3D_sub_angle2D F (ac.leftFace z prev) h1 h2 ht_small
        have hd' : InnerProductGeometry.angle (ac.pts F s prev - ac.pts F s z) (ac.pts F s nxt - ac.pts F s z) -
            InnerProductGeometry.angle (ac.P prev - ac.P z) (ac.P nxt - ac.P z) =
            flatRayDeflect t (ac.grad (ac.rightFace z nxt)) (euOf nxt) -
            flatRayDeflect t (ac.grad (ac.leftFace z prev)) (euOf prev) := by
          dsimp only at hd
          change _ - _ = flatRayDeflect t (ac.grad (ac.leftFace z prev)) (euOf nxt) -
            flatRayDeflect t (ac.grad (ac.leftFace z prev)) (euOf prev) at hd
          rw [← h0]; exact hd
        simp only [cyclicAngleSum3D.go, cyclicAngleSum2D.go, List.map_cons, List.sum_cons]
        linarith
    have htel := hgo_diff rest w0 (List.mem_cons_self ..)
      (fun w hw => List.mem_cons_of_mem _ hw)
      (fun k hk => by
        have hfk := hfan k (by simp; omega)
        have hmod : (k + 1) % (w0 :: rest).length = k + 1 :=
          Nat.mod_eq_of_lt (by simp; omega)
        simp only [hmod] at hfk
        cases k with
        | zero => simpa using hfk
        | succ k' => simpa using hfk)
      (by
        have hfk := hfan rest.length (by simp)
        have hmod : (rest.length + 1) % (w0 :: rest).length = 0 := by
          simp
        simp only [hmod, List.getElem_cons_zero] at hfk
        cases rest with
        | nil => simpa using hfk
        | cons a b =>
          have hlast_eq : (a :: b).getLast?.getD w0 = (w0 :: a :: b)[(a :: b).length]'(by simp) := by
            rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.getD_some,
              List.getLast_eq_getElem]
            simp
          rwa [hlast_eq])
    -- Therefore `2π - cyclicAngleSum3D = ∑_{w ∈ w0 :: rest} (flatRayDeflect G_L - flatRayDeflect G_R)`!
    have hsum_def : 2 * Real.pi - ac.cyclicAngleSum3D F s z (w0 :: rest) =
        ((w0 :: rest).map fun w =>
          flatRayDeflect t (ac.grad (ac.leftFace z w)) (euOf w) -
          flatRayDeflect t (ac.grad (ac.rightFace z w)) (euOf w)).sum := by
      unfold cyclicAngleSum3D
      rw [← hplanar2pi]
      unfold cyclicAngleSum2D
      have hneg_map : ∀ l : List (Fin ac.C.n),
          (l.map fun w =>
            flatRayDeflect t (ac.grad (ac.leftFace z w)) (euOf w) -
            flatRayDeflect t (ac.grad (ac.rightFace z w)) (euOf w)).sum =
          -(l.map fun w =>
            flatRayDeflect t (ac.grad (ac.rightFace z w)) (euOf w) -
            flatRayDeflect t (ac.grad (ac.leftFace z w)) (euOf w)).sum := by
        intro l; induction l with
        | nil => simp
        | cons a b ihb => simp only [List.map_cons, List.sum_cons, ihb]; ring
      rw [List.map_cons, List.sum_cons, hneg_map rest]
      linarith
    -- Match `t * ac.kappa z` as the sum over `w0 :: rest` of `(t/2) det2 0 G_R G_L`!
    have hkappa_list : t * ac.kappa z =
        ((w0 :: rest).map fun w =>
          (t / 2) * det2 0 (ac.grad (ac.rightFace z w)) (ac.grad (ac.leftFace z w))).sum := by
      unfold kappa
      have hset : (w0 :: rest).toFinset = ac.nbrsFinset z := by
        ext w; rw [List.mem_toFinset]; exact hnbrs_mem w
      rw [← hset, List.sum_toFinset _ hnbrs_nodup, ← mul_assoc, ← List.sum_map_mul_left]
      congr 1; apply List.map_congr_left; intro w _; ring
    rw [hsum_def, hkappa_list]
    -- Bound each spoke term by `4 * Gmax ^ 4 * t ^ 2` via `abs_flatRayDeflect_sub_le` + `half_gamma`!
    have hspoke : ∀ w ∈ w0 :: rest,
        |(flatRayDeflect t (ac.grad (ac.leftFace z w)) (euOf w) -
          flatRayDeflect t (ac.grad (ac.rightFace z w)) (euOf w)) -
         (t / 2) * det2 0 (ac.grad (ac.rightFace z w)) (ac.grad (ac.leftFace z w))| ≤
          4 * ac.Gmax ^ 4 * t ^ 2 := by
      intro w hw
      have hadj : primalAdj ac.C.intEdges z w := (ac.mem_nbrsFinset z w).mp ((hnbrs_mem w).mp hw)
      have hne : w ≠ z := (ac.primalAdj_ne hadj).symm
      have hnw_pos : 0 < ‖ac.P w - ac.P z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hne (ac.P_inj h))
      have he_norm : ‖euOf w‖ = 1 := by
        dsimp only [euOf]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), one_div_mul_cancel hnw_pos.ne']
      set gL := ac.grad (ac.leftFace z w)
      set gR := ac.grad (ac.rightFace z w)
      have hge : inner ℝ gL (euOf w) = inner ℝ gR (euOf w) := by
        dsimp only [euOf]
        rw [real_inner_smul_right, real_inner_smul_right, ac.inner_grad_edge_eq hadj]
      -- Magic identity from `half_gamma`:
      -- `½ ⟪gL, e⟫ det2(0, e, gL) - ½ ⟪gR, e⟫ det2(0, e, gR) = ½ det2(0, gR, gL)`!
      have halg : (t / 2) * inner ℝ gL (euOf w) * det2 0 (euOf w) gL -
          (t / 2) * inner ℝ gR (euOf w) * det2 0 (euOf w) gR =
          (t / 2) * det2 0 gR gL := by
        have hg := half_gamma gL gR (euOf w) hge
        have hdet := congrArg (det2 0 (euOf w)) hg
        rw [det2_zero_sub_right, det2_zero_smul_right, det2_zero_smul_right,
          det2_zero_smul_right, det2_zero_rot90, real_inner_self_eq_norm_sq, he_norm] at hdet
        have hdet' : (1 / 2) * inner ℝ gL (euOf w) * det2 0 (euOf w) gL -
            (1 / 2) * inner ℝ gR (euOf w) * det2 0 (euOf w) gR = (1 / 2) * det2 0 gR gL := by
          linarith
        linear_combination t * hdet'
      have hbL := abs_flatRayDeflect_sub_le ht0 gL (euOf w) he_norm
      have hbR := abs_flatRayDeflect_sub_le ht0 gR (euOf w) he_norm
      have hgL4 : ‖gL‖ ^ 4 ≤ ac.Gmax ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (ac.norm_grad_le _) 4
      have hgR4 : ‖gR‖ ^ 4 ≤ ac.Gmax ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (ac.norm_grad_le _) 4
      have hsplit : (flatRayDeflect t gL (euOf w) - flatRayDeflect t gR (euOf w)) - (t / 2) * det2 0 gR gL =
          (flatRayDeflect t gL (euOf w) - (t / 2) * inner ℝ gL (euOf w) * det2 0 (euOf w) gL) -
          (flatRayDeflect t gR (euOf w) - (t / 2) * inner ℝ gR (euOf w) * det2 0 (euOf w) gR) := by
        linarith
      rw [hsplit]
      calc |(flatRayDeflect t gL (euOf w) - (t / 2) * inner ℝ gL (euOf w) * det2 0 (euOf w) gL) -
            (flatRayDeflect t gR (euOf w) - (t / 2) * inner ℝ gR (euOf w) * det2 0 (euOf w) gR)|
          ≤ |flatRayDeflect t gL (euOf w) - (t / 2) * inner ℝ gL (euOf w) * det2 0 (euOf w) gL| +
            |flatRayDeflect t gR (euOf w) - (t / 2) * inner ℝ gR (euOf w) * det2 0 (euOf w) gR| :=
            abs_sub _ _
        _ ≤ 2 * ‖gL‖ ^ 4 * t ^ 2 + 2 * ‖gR‖ ^ 4 * t ^ 2 := add_le_add hbL hbR
        _ ≤ 2 * ac.Gmax ^ 4 * t ^ 2 + 2 * ac.Gmax ^ 4 * t ^ 2 := by gcongr
        _ = 4 * ac.Gmax ^ 4 * t ^ 2 := by ring
    -- Sum the per-spoke bounds over `w0 :: rest`.
    have hsum_abs : ∀ (l : List (Fin ac.C.n)) (f g : Fin ac.C.n → ℝ) (B : ℝ),
        (∀ w ∈ l, |f w - g w| ≤ B) → |(l.map f).sum - (l.map g).sum| ≤ (l.length : ℝ) * B := by
      intro l f g B hfg
      induction l with
      | nil => simp
      | cons a b ihb =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have h1 := hfg a (List.mem_cons_self ..)
        have h2 := ihb (fun w hw => hfg w (List.mem_cons_of_mem _ hw))
        have hsplit : (f a + (b.map f).sum) - (g a + (b.map g).sum) =
            (f a - g a) + ((b.map f).sum - (b.map g).sum) := by ring
        rw [hsplit]
        calc |(f a - g a) + ((b.map f).sum - (b.map g).sum)|
            ≤ |f a - g a| + |(b.map f).sum - (b.map g).sum| := abs_add_le _ _
          _ ≤ B + (b.length : ℝ) * B := add_le_add h1 h2
          _ = ((b.length : ℝ) + 1) * B := by ring
    have hfin := hsum_abs (w0 :: rest)
      (fun w => flatRayDeflect t (ac.grad (ac.leftFace z w)) (euOf w) -
                flatRayDeflect t (ac.grad (ac.rightFace z w)) (euOf w))
      (fun w => (t / 2) * det2 0 (ac.grad (ac.rightFace z w)) (ac.grad (ac.leftFace z w)))
      (4 * ac.Gmax ^ 4 * t ^ 2) hspoke
    calc _ ≤ ((w0 :: rest).length : ℝ) * (4 * ac.Gmax ^ 4 * t ^ 2) := hfin
      _ = C_K * s ^ 4 := by dsimp only [C_K, t]; ring

end AsymptoticCap

end Durer.Asymptotic

end
