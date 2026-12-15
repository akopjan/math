module

public import Durer.Asymptotic.Frames
public import Durer.Finite3D.Rigid2D

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-!
# Universal `s → 0⁺` Mode A (Adjacent Cut-Edge) and Mode B (Interior Vertex-Fan) Overlap Theorems

For ANY `AsymptoticCap` `ac` embedded in ANY orthonormal 3D `CapFrame` `F`:
1. **Mode A (`asymptotic_modeA_overlaps`):**
   If an interior vertex `x` has `margin ≤ ac.edgeScoreLin par x` (`margin > 0`), where
   `edgeScoreLin par x = ∑ z ∈ subtree par x, κ_z ⟨P_z - P_x, P_{par x} - P_x⟩`,
   then for ALL `0 < s ≤ ac.modeAThreshold margin`, **`Overlaps (ac.capFaceFinsets F s) φ`**!
2. **Mode B (`asymptotic_modeB_overlaps`):**
   For ANY interior vertex `v` and ANY two distinct faces `fB, fA ∋ v` separated by a CCW spoke
   arc `arc` (`VertexFanSpec ac`), if the exact rational displacement `D = spec.disp par` lies
   strictly inside `int(cone(fB) - cone(fA))` certified by two cross products
   (`marginDet ≤ det2 0 r₁ r₂ ∧ margin ≤ det2 0 r₁ D ∧ margin ≤ det2 0 D r₂` for some
   `r₁, r₂ ∈ {u₁, u₂, -v₁, -v₂}`), then for ALL `0 < s ≤ ac.modeBThreshold marginDet margin`,
   **`Overlaps (ac.capFaceFinsets F s) φ`**!
-/

namespace Durer.Asymptotic

open Durer.Finite3D

namespace AsymptoticCap

variable (ac : AsymptoticCap)

/-! ## Section 1: Mode A (Adjacent Cut-Edge Overlap at `0 < s ≤ s₀`) -/

/-- Exact first-order Mode A edge score:
`edgeScoreLin par x = ∑ z ∈ subtree par x, κ_z * ⟪P_z - P_x, P_{par x} - P_x⟫`.
Strictly positive score forces adjacent-face overlap across cut edge `(x, par x)` for all
sufficiently small `s > 0`. -/
@[expose] noncomputable def edgeScoreLin (par : Fin ac.C.n → Fin ac.C.n) (x : Fin ac.C.n) : ℝ :=
  ∑ z ∈ ac.subtree par x, ac.kappa z * inner ℝ (ac.P z - ac.P x) (ac.P (par x) - ac.P x)

theorem edgeScoreLin_eq_erase_self (par : Fin ac.C.n → Fin ac.C.n) (x : Fin ac.C.n) :
    ac.edgeScoreLin par x =
      ∑ z ∈ (ac.subtree par x).erase x,
        ac.kappa z * inner ℝ (ac.P z - ac.P x) (ac.P (par x) - ac.P x) := by
  unfold edgeScoreLin
  rw [← Finset.add_sum_erase _ _ (ac.self_mem_subtree par x)]
  simp

/-- Explicit Mode A error constants (uniform over all rim forests `par` and developments `φ`). -/
@[expose] noncomputable def modeAErr1 : ℝ :=
  2 * ac.Rmax * (ac.C_S + 2 * ac.C_V) +
  2 * (ac.C_rot + ac.Gmax ^ 2) * ac.Rmax * (2 * ac.Rmax * ac.Kmax + ac.C_S + 2 * ac.C_V) + 1

@[expose] noncomputable def modeAErr2 : ℝ :=
  (2 + ac.Gmax ^ 2) * ac.Rmax * (2 * ac.Rmax * ac.Kmax + ac.C_S + 2 * ac.C_V) + 1

theorem modeAErr1_pos : 0 < ac.modeAErr1 := by
  unfold modeAErr1
  have := ac.Rmax_pos; have := ac.C_S_pos; have := ac.C_V_pos
  have := ac.C_rot_pos; have := ac.Gmax_pos; have := ac.Kmax_pos
  positivity

theorem modeAErr2_pos : 0 < ac.modeAErr2 := by
  unfold modeAErr2
  have := ac.Rmax_pos; have := ac.C_S_pos; have := ac.C_V_pos
  have := ac.Gmax_pos; have := ac.Kmax_pos
  positivity

/-- Explicit Mode A height threshold `s₀ > 0` given a positive edge-score margin `margin > 0`. -/
@[expose] noncomputable def modeAThreshold (margin : ℝ) : ℝ :=
  let l := min (1 / 2 : ℝ) (margin / (2 * (4 * ac.Rmax ^ 2 * ac.Kmax + 1)))
  Real.sqrt (min 1 (min (margin / (4 * ac.modeAErr1)) (l * ac.Dmin / (2 * ac.modeAErr2))))

theorem modeAThreshold_pos {margin : ℝ} (hm : 0 < margin) : 0 < ac.modeAThreshold margin := by
  unfold modeAThreshold
  dsimp only
  have := ac.Rmax_pos; have := ac.Kmax_pos; have := ac.Dmin_pos
  have := ac.modeAErr1_pos; have := ac.modeAErr2_pos
  have hl : 0 < min (1 / 2 : ℝ) (margin / (2 * (4 * ac.Rmax ^ 2 * ac.Kmax + 1))) :=
    lt_min (by norm_num) (div_pos hm (by positivity))
  exact Real.sqrt_pos.mpr (lt_min one_pos (lt_min (div_pos hm (by positivity)) (div_pos (mul_pos hl ac.Dmin_pos) (by positivity))))

/-- Core Mode A overlap lemma at the `CapFrames` level: given `fr : CapFrames ac t par` with
`0 < t ≤ (ac.modeAThreshold margin)^2` and `margin ≤ ac.edgeScoreLin par x`, the two faces
`leftFace x (par x)` and `rightFace x (par x)` have intersecting open interiors! -/
theorem modeA_frames_overlap {t : ℝ} {par : Fin ac.C.n → Fin ac.C.n}
    (fr : CapFrames ac t par) (ht0 : 0 < t) (hpar : ac.C.IsRimForest par)
    {x : Fin ac.C.n} (hx : ac.C.nRim ≤ x.val)
    {margin : ℝ} (hm : 0 < margin) (hscore : margin ≤ ac.edgeScoreLin par x)
    (ht_le : t ≤ (ac.modeAThreshold margin) ^ 2) :
    let L := ac.leftFace x (par x)
    let R := ac.rightFace x (par x)
    (interior (convexHull ℝ ({fr.X R (ac.P ac.C.faces[R].1),
                              fr.X R (ac.P ac.C.faces[R].2.1),
                              fr.X R (ac.P ac.C.faces[R].2.2)} : Set E2)) ∩
     interior (convexHull ℝ ({fr.X L (ac.P ac.C.faces[L].1),
                              fr.X L (ac.P ac.C.faces[L].2.1),
                              fr.X L (ac.P ac.C.faces[L].2.2)} : Set E2))).Nonempty := by
  intro L R
  set y := par x
  have hxy : primalAdj ac.C.intEdges x y := hpar.2.1 x hx
  set l := min (1 / 2 : ℝ) (margin / (2 * (4 * ac.Rmax ^ 2 * ac.Kmax + 1)))
  have hRpos := ac.Rmax_pos
  have hKpos := ac.Kmax_pos
  have hDpos := ac.Dmin_pos
  have hE1pos := ac.modeAErr1_pos
  have hE2pos := ac.modeAErr2_pos
  have hl_pos : 0 < l := lt_min (by norm_num) (div_pos hm (by positivity))
  have hl_half : l ≤ 1 / 2 := min_le_left _ _
  have htsq : (ac.modeAThreshold margin) ^ 2 =
      min 1 (min (margin / (4 * ac.modeAErr1)) (l * ac.Dmin / (2 * ac.modeAErr2))) := by
    unfold modeAThreshold
    exact Real.sq_sqrt (le_of_lt (lt_min one_pos
      (lt_min (div_pos hm (by positivity)) (div_pos (mul_pos hl_pos hDpos) (by positivity)))))
  rw [htsq] at ht_le
  have ht1 : t ≤ 1 := le_trans ht_le (min_le_left _ _)
  have ht_E1 : t * ac.modeAErr1 ≤ margin / 4 := by
    have h1 : t ≤ margin / (4 * ac.modeAErr1) := le_trans ht_le (le_trans (min_le_right _ _) (min_le_left _ _))
    calc t * ac.modeAErr1 ≤ (margin / (4 * ac.modeAErr1)) * ac.modeAErr1 :=
          mul_le_mul_of_nonneg_right h1 hE1pos.le
      _ = margin / 4 := by field_simp [hE1pos.ne']
  have ht_E2 : t * ac.modeAErr2 ≤ l * ac.Dmin / 2 := by
    have h1 : t ≤ l * ac.Dmin / (2 * ac.modeAErr2) :=
      le_trans ht_le (le_trans (min_le_right _ _) (min_le_right _ _))
    calc t * ac.modeAErr2 ≤ (l * ac.Dmin / (2 * ac.modeAErr2)) * ac.modeAErr2 :=
          mul_le_mul_of_nonneg_right h1 hE2pos.le
      _ = l * ac.Dmin / 2 := by field_simp [hE2pos.ne']
  set d := ac.P y - ac.P x
  set p := ac.P x + l • d
  have hd_le : ‖d‖ ≤ 2 * ac.Rmax := ac.norm_P_sub_le y x
  have hp_le : ‖p‖ ≤ ac.Rmax := by
    have heq : p = (1 - l) • ac.P x + l • ac.P y := by
      dsimp only [p, d]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [heq]
    calc ‖(1 - l) • ac.P x + l • ac.P y‖
        ≤ ‖(1 - l) • ac.P x‖ + ‖l • ac.P y‖ := norm_add_le _ _
      _ = (1 - l) * ‖ac.P x‖ + l * ‖ac.P y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith), abs_of_pos hl_pos]
      _ ≤ (1 - l) * ac.Rmax + l * ac.Rmax :=
          add_le_add (mul_le_mul_of_nonneg_left (ac.norm_P_le x) (by linarith))
            (mul_le_mul_of_nonneg_left (ac.norm_P_le y) hl_pos.le)
      _ = ac.Rmax := by ring
  -- Subtree vector `W = ∑_{z ∈ S_x} κ_z (p - P_z)`.
  set S := ac.subtree par x
  set W : E2 := ∑ z ∈ S, ac.kappa z • (p - ac.P z)
  have hW_norm : ‖W‖ ≤ 2 * ac.Rmax * ac.Kmax := by
    calc ‖W‖ ≤ ∑ z ∈ S, ‖ac.kappa z • (p - ac.P z)‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ S, |ac.kappa z| * (2 * ac.Rmax) := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          have hpz : ‖p - ac.P z‖ ≤ 2 * ac.Rmax := by
            calc ‖p - ac.P z‖ ≤ ‖p‖ + ‖ac.P z‖ := norm_sub_le _ _
              _ ≤ ac.Rmax + ac.Rmax := add_le_add hp_le (ac.norm_P_le z)
              _ = 2 * ac.Rmax := by ring
          exact mul_le_mul_of_nonneg_left hpz (abs_nonneg _)
      _ = (∑ z ∈ S, |ac.kappa z|) * (2 * ac.Rmax) := (Finset.sum_mul _ _ _).symm
      _ ≤ ac.Kmax * (2 * ac.Rmax) :=
          mul_le_mul_of_nonneg_right (ac.sum_abs_kappa_le S) (by positivity)
      _ = 2 * ac.Rmax * ac.Kmax := by ring
  have hdW : inner ℝ d W ≤ -(margin / 2) := by
    have hexpand : inner ℝ d W =
        -ac.edgeScoreLin par x + l * ‖d‖ ^ 2 * ∑ z ∈ S, ac.kappa z := by
      dsimp only [W]
      rw [inner_sum]
      have hterm : ∀ z ∈ S, inner ℝ d (ac.kappa z • (p - ac.P z)) =
          -(ac.kappa z * inner ℝ (ac.P z - ac.P x) d) + l * ‖d‖ ^ 2 * ac.kappa z := by
        intro z _
        have hsub : p - ac.P z = -(ac.P z - ac.P x) + l • d := by dsimp only [p]; abel
        rw [real_inner_smul_right, hsub, inner_add_right, inner_neg_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, real_inner_comm d (ac.P z - ac.P x)]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
      rfl
    have hsum_k : ∑ z ∈ S, ac.kappa z ≤ ac.Kmax :=
      le_trans (Finset.sum_le_sum fun z _ => le_abs_self (ac.kappa z)) (ac.sum_abs_kappa_le S)
    have hnd2 : ‖d‖ ^ 2 ≤ 4 * ac.Rmax ^ 2 := by
      calc ‖d‖ ^ 2 ≤ (2 * ac.Rmax) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd_le 2
        _ = 4 * ac.Rmax ^ 2 := by ring
    have hlk : l * ‖d‖ ^ 2 * ∑ z ∈ S, ac.kappa z ≤ margin / 2 := by
      have h1 : l * ‖d‖ ^ 2 * ∑ z ∈ S, ac.kappa z ≤ l * (4 * ac.Rmax ^ 2 * ac.Kmax + 1) := by
        have ha : ‖d‖ ^ 2 * ∑ z ∈ S, ac.kappa z ≤ 4 * ac.Rmax ^ 2 * ac.Kmax := by
          rcases le_or_gt (∑ z ∈ S, ac.kappa z) 0 with hneg | hpos
          · have : ‖d‖ ^ 2 * ∑ z ∈ S, ac.kappa z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg
            have hnn : 0 ≤ 4 * ac.Rmax ^ 2 * ac.Kmax := by positivity
            linarith
          · exact mul_le_mul hnd2 hsum_k hpos.le (by positivity)
        have hb : ‖d‖ ^ 2 * ∑ z ∈ S, ac.kappa z ≤ 4 * ac.Rmax ^ 2 * ac.Kmax + 1 := by linarith
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb hl_pos.le
      have h2 : l ≤ margin / (2 * (4 * ac.Rmax ^ 2 * ac.Kmax + 1)) := min_le_right _ _
      have hden : 0 < 4 * ac.Rmax ^ 2 * ac.Kmax + 1 := by positivity
      calc l * ‖d‖ ^ 2 * ∑ z ∈ S, ac.kappa z
          ≤ l * (4 * ac.Rmax ^ 2 * ac.Kmax + 1) := h1
        _ ≤ (margin / (2 * (4 * ac.Rmax ^ 2 * ac.Kmax + 1))) * (4 * ac.Rmax ^ 2 * ac.Kmax + 1) :=
            mul_le_mul_of_nonneg_right h2 hden.le
        _ = margin / 2 := by field_simp [hden.ne']
    linarith
  -- Displacement `Δ = X_L(p) - X_R(p)` approximates `t • rot90 W` to `O(t²)`.
  set Δ := fr.X L p - fr.X R p
  have hΔ_approx : ‖Δ - t • rot90 W‖ ≤ (ac.C_S + 2 * ac.C_V) * t ^ 2 := by
    have hVdiff : Δ = t • (fr.V L p - fr.V R p) := by
      unfold CapFrames.V
      rw [← smul_sub, smul_smul, mul_one_div_cancel ht0.ne', one_smul]
      dsimp only [Δ]; abel
    have hsplit : (fr.V L p - fr.V R p) - rot90 W =
        (fr.V L p - fr.U L p) - (fr.V R p - fr.U R p) + (fr.B x y p - rot90 W) := by
      rw [fr.B_line hxy l]; abel
    have h1 := fr.V_sub_U ht0 L hp_le
    have h2 := fr.V_sub_U ht0 R hp_le
    have h3 := fr.subtree_identity ht0 hpar hx hp_le
    have hnorm_v : ‖(fr.V L p - fr.V R p) - rot90 W‖ ≤ (ac.C_S + 2 * ac.C_V) * t := by
      rw [hsplit]
      calc ‖(fr.V L p - fr.U L p) - (fr.V R p - fr.U R p) + (fr.B x y p - rot90 W)‖
          ≤ ‖(fr.V L p - fr.U L p) - (fr.V R p - fr.U R p)‖ + ‖fr.B x y p - rot90 W‖ := norm_add_le _ _
        _ ≤ (‖fr.V L p - fr.U L p‖ + ‖fr.V R p - fr.U R p‖) + ‖fr.B x y p - rot90 W‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ (ac.C_V * t + ac.C_V * t) + ac.C_S * t := by linarith
        _ = (ac.C_S + 2 * ac.C_V) * t := by ring
    rw [hVdiff, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    calc t * ‖(fr.V L p - fr.V R p) - rot90 W‖ ≤ t * ((ac.C_S + 2 * ac.C_V) * t) :=
          mul_le_mul_of_nonneg_left hnorm_v ht0.le
      _ = (ac.C_S + 2 * ac.C_V) * t ^ 2 := by ring
  have hΔ_norm : ‖Δ‖ ≤ (2 * ac.Rmax * ac.Kmax + ac.C_S + 2 * ac.C_V) * t := by
    have hsplit : Δ = t • rot90 W + (Δ - t • rot90 W) := by abel
    rw [hsplit]
    have h1 : ‖t • rot90 W‖ ≤ 2 * ac.Rmax * ac.Kmax * t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, rot90_norm]
      nlinarith only [ht0, hW_norm]
    have h2 : (ac.C_S + 2 * ac.C_V) * t ^ 2 ≤ (ac.C_S + 2 * ac.C_V) * t := by
      have hpos : 0 ≤ ac.C_S + 2 * ac.C_V := by have := ac.C_S_pos; have := ac.C_V_pos; positivity
      have ht2 : t ^ 2 ≤ t := by nlinarith only [ht0, ht1]
      exact mul_le_mul_of_nonneg_left ht2 hpos
    calc ‖t • rot90 W + (Δ - t • rot90 W)‖
        ≤ ‖t • rot90 W‖ + ‖Δ - t • rot90 W‖ := norm_add_le _ _
      _ ≤ 2 * ac.Rmax * ac.Kmax * t + (ac.C_S + 2 * ac.C_V) * t := by linarith
      _ = (2 * ac.Rmax * ac.Kmax + ac.C_S + 2 * ac.C_V) * t := by ring
  -- Reorient both face triples to start with directed edge `(x, y)` / `(y, x)`.
  have hdL := ac.leftFace_hasDirEdge hxy
  have hdR := ac.rightFace_hasDirEdge hxy
  obtain ⟨h12L, h13L, h23L⟩ := ac.face_corners_ne L
  obtain ⟨h12R, h13R, h23R⟩ := ac.face_corners_ne R
  set wL := succInFace ac.C.faces[L] y
  set wR := succInFace ac.C.faces[R] x
  have hsetR : ({fr.X R (ac.P ac.C.faces[R].1), fr.X R (ac.P ac.C.faces[R].2.1),
      fr.X R (ac.P ac.C.faces[R].2.2)} : Set E2) =
      {fr.X R (ac.P y), fr.X R (ac.P x), fr.X R (ac.P wR)} := by
    have hf := triple_eq_of_hasDirEdge (fun v => fr.X R (ac.P v)) h12R h13R h23R hdR
    simpa only [Finset.coe_insert, Finset.coe_singleton] using congrArg (fun s : Finset E2 => (s : Set E2)) hf
  have hsetL : ({fr.X L (ac.P ac.C.faces[L].1), fr.X L (ac.P ac.C.faces[L].2.1),
      fr.X L (ac.P ac.C.faces[L].2.2)} : Set E2) =
      {fr.X L (ac.P x), fr.X L (ac.P y), fr.X L (ac.P wL)} := by
    have hf := triple_eq_of_hasDirEdge (fun v => fr.X L (ac.P v)) h12L h13L h23L hdL
    simpa only [Finset.coe_insert, Finset.coe_singleton] using congrArg (fun s : Finset E2 => (s : Set E2)) hf
  rw [hsetR, hsetL]
  have hdetR_ge : ac.Dmin ≤ det2 (fr.X R (ac.P y)) (fr.X R (ac.P x)) (fr.X R (ac.P wR)) := by
    rw [fr.det2_X, ← det2_of_hasDirEdge ac.P h12R h13R h23R hdR]
    have hk0 : 0 ≤ flatK t (ac.grad R) := flatK_nonneg ht0.le _
    have h1 : 1 ≤ 1 + flatK t (ac.grad R) * ‖ac.grad R‖ ^ 2 :=
      le_add_of_nonneg_right (mul_nonneg hk0 (sq_nonneg _))
    exact le_trans (ac.Dmin_le_det2 R) (le_mul_of_one_le_left (ac.face_pos R).le h1)
  have hdetL_pos : 0 < det2 (fr.X L (ac.P x)) (fr.X L (ac.P y)) (fr.X L (ac.P wL)) := by
    rw [fr.det2_X, ← det2_of_hasDirEdge ac.P h12L h13L h23L hdL]
    have hk0 : 0 ≤ flatK t (ac.grad L) := flatK_nonneg ht0.le _
    have h1 : 0 < 1 + flatK t (ac.grad L) * ‖ac.grad L‖ ^ 2 := by positivity
    exact mul_pos h1 (ac.face_pos L)
  have hP0_eq : (1 - l - 0) • fr.X L (ac.P x) + l • fr.X L (ac.P y) + (0 : ℝ) • fr.X L (ac.P wL) =
      fr.X L p := by
    simp only [sub_zero, zero_smul, add_zero]
    rw [show p = ac.P x + l • (ac.P y - ac.P x) from rfl, fr.X_affine]
    rw [sub_smul, one_smul, smul_sub]; abel
  -- Check the 3 strict half-plane inequalities for `fr.X L p` inside `R`!
  apply nonempty_inter_interior_of_convex_pt (lt_of_lt_of_le hDpos hdetR_ge) hdetL_pos
    hl_pos.le le_rfl (by linarith)
  · -- Edge 1: `y → x`
    rw [hP0_eq]
    set d' := fr.X R (ac.P y) - fr.X R (ac.P x)
    have hdet_eq : det2 (fr.X R (ac.P y)) (fr.X R (ac.P x)) (fr.X L p) = -det2 0 d' Δ := by
      have hXp : fr.X R p = fr.X R (ac.P x) + l • d' := fr.X_affine R (ac.P x) (ac.P y) l
      have hXL : fr.X L p = fr.X R (ac.P x) + l • d' + Δ := by dsimp only [Δ]; rw [← hXp]; abel
      rw [hXL, det2_eq_det2_zero]
      have h1 : fr.X R (ac.P x) - fr.X R (ac.P y) = -d' := by dsimp only [d']; abel
      have h2 : fr.X R (ac.P x) + l • d' + Δ - fr.X R (ac.P y) = (l - 1) • d' + Δ := by
        dsimp only [d']; rw [sub_smul, one_smul]; abel
      rw [h1, h2, det2_zero_add_right, det2_zero_smul_right]
      have hself : det2 0 (-d') d' = 0 := by simp [det2_zero_eq]; ring
      rw [hself, mul_zero, zero_add]
      simp [det2_zero_eq]; ring
    rw [hdet_eq, neg_pos]
    have hd'_sub : ‖d' - d‖ ≤ 2 * (ac.C_rot + ac.Gmax ^ 2) * ac.Rmax * t := by
      have hlin := fr.norm_lin_sub_le ht0.le R d
      have hd'_eq : d' = rot2 (fr.Φ R).θ (flat t (ac.grad R) d) := fr.X_sub R (ac.P y) (ac.P x)
      rw [hd'_eq]
      have hpos : 0 ≤ (ac.C_rot + ac.Gmax ^ 2) * t := by have := ac.C_rot_pos; positivity
      calc ‖rot2 (fr.Φ R).θ (flat t (ac.grad R) d) - d‖
          ≤ (ac.C_rot + ac.Gmax ^ 2) * t * ‖d‖ := hlin
        _ ≤ (ac.C_rot + ac.Gmax ^ 2) * t * (2 * ac.Rmax) := mul_le_mul_of_nonneg_left hd_le hpos
        _ = 2 * (ac.C_rot + ac.Gmax ^ 2) * ac.Rmax * t := by ring
    have hsplit : det2 0 d' Δ =
        det2 0 d (t • rot90 W) + det2 0 d (Δ - t • rot90 W) + det2 0 (d' - d) Δ := by
      have h1 : d' = d + (d' - d) := by abel
      have h2 : Δ = t • rot90 W + (Δ - t • rot90 W) := by abel
      conv_lhs => rw [h1, det2_zero_add_left]; lhs; rw [h2, det2_zero_add_right]
    have hlead : det2 0 d (t • rot90 W) ≤ -(margin / 2) * t := by
      rw [det2_zero_smul_right, det2_zero_rot90]; nlinarith only [ht0, hdW]
    have herr1 : |det2 0 d (Δ - t • rot90 W)| ≤ 2 * ac.Rmax * (ac.C_S + 2 * ac.C_V) * t ^ 2 := by
      calc |det2 0 d (Δ - t • rot90 W)| ≤ ‖d‖ * ‖Δ - t • rot90 W‖ := abs_det2_zero_le _ _
        _ ≤ (2 * ac.Rmax) * ((ac.C_S + 2 * ac.C_V) * t ^ 2) :=
            mul_le_mul hd_le hΔ_approx (norm_nonneg _) (by positivity)
        _ = 2 * ac.Rmax * (ac.C_S + 2 * ac.C_V) * t ^ 2 := by ring
    have herr2 : |det2 0 (d' - d) Δ| ≤
        2 * (ac.C_rot + ac.Gmax ^ 2) * ac.Rmax * (2 * ac.Rmax * ac.Kmax + ac.C_S + 2 * ac.C_V) * t ^ 2 := by
      calc |det2 0 (d' - d) Δ| ≤ ‖d' - d‖ * ‖Δ‖ := abs_det2_zero_le _ _
        _ ≤ (2 * (ac.C_rot + ac.Gmax ^ 2) * ac.Rmax * t) *
            ((2 * ac.Rmax * ac.Kmax + ac.C_S + 2 * ac.C_V) * t) :=
            mul_le_mul hd'_sub hΔ_norm (norm_nonneg _) (by have := ac.C_rot_pos; positivity)
        _ = 2 * (ac.C_rot + ac.Gmax ^ 2) * ac.Rmax *
            (2 * ac.Rmax * ac.Kmax + ac.C_S + 2 * ac.C_V) * t ^ 2 := by ring
    have hE1_tot : det2 0 d (Δ - t • rot90 W) + det2 0 (d' - d) Δ ≤ ac.modeAErr1 * t ^ 2 := by
      have ha1 := (abs_le.mp herr1).2
      have ha2 := (abs_le.mp herr2).2
      have hEq : ac.modeAErr1 * t ^ 2 =
          2 * ac.Rmax * (ac.C_S + 2 * ac.C_V) * t ^ 2 +
          2 * (ac.C_rot + ac.Gmax ^ 2) * ac.Rmax * (2 * ac.Rmax * ac.Kmax + ac.C_S + 2 * ac.C_V) * t ^ 2 +
          t ^ 2 := by unfold modeAErr1; ring
      linarith [sq_nonneg t]
    have hfinal : det2 0 d' Δ ≤ -(margin / 2) * t + ac.modeAErr1 * t ^ 2 := by
      rw [hsplit]; linarith
    have hneg_t : -(margin / 2) * t + ac.modeAErr1 * t ^ 2 < 0 := by
      calc -(margin / 2) * t + ac.modeAErr1 * t ^ 2
          = t * (t * ac.modeAErr1 - margin / 2) := by ring
        _ ≤ t * (margin / 4 - margin / 2) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
        _ < 0 := mul_neg_of_pos_of_neg ht0 (by linarith)
    linarith
  · -- Edge 2: `x → wR`
    rw [hP0_eq]
    have hXp : fr.X L p = fr.X R p + Δ := by dsimp only [Δ]; abel
    rw [hXp]
    have hsplit : det2 (fr.X R (ac.P x)) (fr.X R (ac.P wR)) (fr.X R p + Δ) =
        l * det2 (fr.X R (ac.P y)) (fr.X R (ac.P x)) (fr.X R (ac.P wR)) +
        det2 0 (fr.X R (ac.P wR) - fr.X R (ac.P x)) Δ := by
      have hRp : fr.X R p = fr.X R (ac.P x) + l • (fr.X R (ac.P y) - fr.X R (ac.P x)) :=
        fr.X_affine R (ac.P x) (ac.P y) l
      rw [hRp, det2_eq_det2_zero]
      have h1 : fr.X R (ac.P x) + l • (fr.X R (ac.P y) - fr.X R (ac.P x)) + Δ - fr.X R (ac.P x) =
          l • (fr.X R (ac.P y) - fr.X R (ac.P x)) + Δ := by abel
      rw [h1, det2_zero_add_right, det2_zero_smul_right, ← det2_eq_det2_zero, det2_cyclic, det2_cyclic]
    have hedge_norm : ‖fr.X R (ac.P wR) - fr.X R (ac.P x)‖ ≤ (2 + ac.Gmax ^ 2) * ac.Rmax := by
      rw [fr.X_sub, rot2_norm]
      have hf := norm_flat_sub_le ht0.le (ac.grad R) (ac.P wR - ac.P x)
      have hG2 : ‖ac.grad R‖ ^ 2 ≤ ac.Gmax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (ac.norm_grad_le R) 2
      have hdw : ‖ac.P wR - ac.P x‖ ≤ 2 * ac.Rmax := ac.norm_P_sub_le wR x
      have htri : ‖flat t (ac.grad R) (ac.P wR - ac.P x)‖ ≤
          ‖flat t (ac.grad R) (ac.P wR - ac.P x) - (ac.P wR - ac.P x)‖ + ‖ac.P wR - ac.P x‖ := by
        simpa using norm_add_le (flat t (ac.grad R) (ac.P wR - ac.P x) - (ac.P wR - ac.P x)) (ac.P wR - ac.P x)
      have hsub_le : (t / 2) * ‖ac.grad R‖ ^ 2 * ‖ac.P wR - ac.P x‖ ≤ ac.Gmax ^ 2 * ac.Rmax := by
        have h1 : (t / 2) * ‖ac.grad R‖ ^ 2 ≤ (1 / 2) * ac.Gmax ^ 2 :=
          mul_le_mul (by linarith) hG2 (sq_nonneg _) (by norm_num)
        calc (t / 2) * ‖ac.grad R‖ ^ 2 * ‖ac.P wR - ac.P x‖
            ≤ ((1 / 2) * ac.Gmax ^ 2) * (2 * ac.Rmax) :=
              mul_le_mul h1 hdw (norm_nonneg _) (by positivity)
          _ = ac.Gmax ^ 2 * ac.Rmax := by ring
      linarith
    have herr : |det2 0 (fr.X R (ac.P wR) - fr.X R (ac.P x)) Δ| ≤ ac.modeAErr2 * t := by
      calc |det2 0 (fr.X R (ac.P wR) - fr.X R (ac.P x)) Δ|
          ≤ ‖fr.X R (ac.P wR) - fr.X R (ac.P x)‖ * ‖Δ‖ := abs_det2_zero_le _ _
        _ ≤ ((2 + ac.Gmax ^ 2) * ac.Rmax) * ((2 * ac.Rmax * ac.Kmax + ac.C_S + 2 * ac.C_V) * t) :=
            mul_le_mul hedge_norm hΔ_norm (norm_nonneg _) (by positivity)
        _ ≤ ac.modeAErr2 * t := by
            have hEq : ac.modeAErr2 * t =
                ((2 + ac.Gmax ^ 2) * ac.Rmax) * ((2 * ac.Rmax * ac.Kmax + ac.C_S + 2 * ac.C_V) * t) + t := by
              unfold modeAErr2; ring
            linarith
    rw [hsplit]
    have hmain : l * ac.Dmin ≤ l * det2 (fr.X R (ac.P y)) (fr.X R (ac.P x)) (fr.X R (ac.P wR)) :=
      mul_le_mul_of_nonneg_left hdetR_ge hl_pos.le
    have herr_neg : -(ac.modeAErr2 * t) ≤ det2 0 (fr.X R (ac.P wR) - fr.X R (ac.P x)) Δ :=
      (abs_le.mp herr).1
    have hmul_comm : ac.modeAErr2 * t = t * ac.modeAErr2 := mul_comm _ _
    linarith [mul_pos hl_pos hDpos]
  · -- Edge 3: `wR → y`
    rw [hP0_eq]
    have hXp : fr.X L p = fr.X R p + Δ := by dsimp only [Δ]; abel
    rw [hXp]
    have hsplit : det2 (fr.X R (ac.P wR)) (fr.X R (ac.P y)) (fr.X R p + Δ) =
        (1 - l) * det2 (fr.X R (ac.P y)) (fr.X R (ac.P x)) (fr.X R (ac.P wR)) +
        det2 0 (fr.X R (ac.P y) - fr.X R (ac.P wR)) Δ := by
      have hRp : fr.X R p = (1 - l) • fr.X R (ac.P x) + l • fr.X R (ac.P y) := by
        rw [fr.X_affine R (ac.P x) (ac.P y) l, sub_smul, one_smul, smul_sub]; abel
      rw [hRp, det2_eq_det2_zero]
      have h1 : (1 - l) • fr.X R (ac.P x) + l • fr.X R (ac.P y) + Δ - fr.X R (ac.P wR) =
          (1 - l) • (fr.X R (ac.P x) - fr.X R (ac.P wR)) +
          l • (fr.X R (ac.P y) - fr.X R (ac.P wR)) + Δ := by
        have hsum : (1 - l) • fr.X R (ac.P wR) + l • fr.X R (ac.P wR) = fr.X R (ac.P wR) := by
          rw [← add_smul, show (1 - l) + l = 1 by ring, one_smul]
        rw [smul_sub, smul_sub,
          show (1 - l) • fr.X R (ac.P x) - (1 - l) • fr.X R (ac.P wR) +
              (l • fr.X R (ac.P y) - l • fr.X R (ac.P wR)) + Δ =
              (1 - l) • fr.X R (ac.P x) + l • fr.X R (ac.P y) + Δ -
              ((1 - l) • fr.X R (ac.P wR) + l • fr.X R (ac.P wR)) by abel, hsum]
      rw [h1, det2_zero_add_right, det2_zero_add_right, det2_zero_smul_right, det2_zero_smul_right]
      have hself : det2 0 (fr.X R (ac.P y) - fr.X R (ac.P wR)) (fr.X R (ac.P y) - fr.X R (ac.P wR)) = 0 := by
        simp [det2_zero_eq]; ring
      rw [hself, mul_zero, add_zero, ← det2_eq_det2_zero, det2_cyclic, det2_cyclic]
    have hedge_norm : ‖fr.X R (ac.P y) - fr.X R (ac.P wR)‖ ≤ (2 + ac.Gmax ^ 2) * ac.Rmax := by
      rw [fr.X_sub, rot2_norm]
      have hf := norm_flat_sub_le ht0.le (ac.grad R) (ac.P y - ac.P wR)
      have hG2 : ‖ac.grad R‖ ^ 2 ≤ ac.Gmax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (ac.norm_grad_le R) 2
      have hdw : ‖ac.P y - ac.P wR‖ ≤ 2 * ac.Rmax := ac.norm_P_sub_le y wR
      have htri : ‖flat t (ac.grad R) (ac.P y - ac.P wR)‖ ≤
          ‖flat t (ac.grad R) (ac.P y - ac.P wR) - (ac.P y - ac.P wR)‖ + ‖ac.P y - ac.P wR‖ := by
        simpa using norm_add_le (flat t (ac.grad R) (ac.P y - ac.P wR) - (ac.P y - ac.P wR)) (ac.P y - ac.P wR)
      have hsub_le : (t / 2) * ‖ac.grad R‖ ^ 2 * ‖ac.P y - ac.P wR‖ ≤ ac.Gmax ^ 2 * ac.Rmax := by
        have h1 : (t / 2) * ‖ac.grad R‖ ^ 2 ≤ (1 / 2) * ac.Gmax ^ 2 :=
          mul_le_mul (by linarith) hG2 (sq_nonneg _) (by norm_num)
        calc (t / 2) * ‖ac.grad R‖ ^ 2 * ‖ac.P y - ac.P wR‖
            ≤ ((1 / 2) * ac.Gmax ^ 2) * (2 * ac.Rmax) :=
              mul_le_mul h1 hdw (norm_nonneg _) (by positivity)
          _ = ac.Gmax ^ 2 * ac.Rmax := by ring
      linarith
    have herr : |det2 0 (fr.X R (ac.P y) - fr.X R (ac.P wR)) Δ| ≤ ac.modeAErr2 * t := by
      calc |det2 0 (fr.X R (ac.P y) - fr.X R (ac.P wR)) Δ|
          ≤ ‖fr.X R (ac.P y) - fr.X R (ac.P wR)‖ * ‖Δ‖ := abs_det2_zero_le _ _
        _ ≤ ((2 + ac.Gmax ^ 2) * ac.Rmax) * ((2 * ac.Rmax * ac.Kmax + ac.C_S + 2 * ac.C_V) * t) :=
            mul_le_mul hedge_norm hΔ_norm (norm_nonneg _) (by positivity)
        _ ≤ ac.modeAErr2 * t := by
            have hEq : ac.modeAErr2 * t =
                ((2 + ac.Gmax ^ 2) * ac.Rmax) * ((2 * ac.Rmax * ac.Kmax + ac.C_S + 2 * ac.C_V) * t) + t := by
              unfold modeAErr2; ring
            linarith
    rw [hsplit]
    have h1ml : l ≤ 1 - l := by linarith
    have hmain : l * ac.Dmin ≤ (1 - l) * det2 (fr.X R (ac.P y)) (fr.X R (ac.P x)) (fr.X R (ac.P wR)) := by
      calc l * ac.Dmin ≤ (1 - l) * ac.Dmin := mul_le_mul_of_nonneg_right h1ml hDpos.le
        _ ≤ (1 - l) * det2 (fr.X R (ac.P y)) (fr.X R (ac.P x)) (fr.X R (ac.P wR)) :=
            mul_le_mul_of_nonneg_left hdetR_ge (by linarith)
    have herr_neg : -(ac.modeAErr2 * t) ≤ det2 0 (fr.X R (ac.P y) - fr.X R (ac.P wR)) Δ :=
      (abs_le.mp herr).1
    have hmul_comm : ac.modeAErr2 * t = t * ac.modeAErr2 := mul_comm _ _
    linarith [mul_pos hl_pos hDpos]

/-- Helper: turn a `CapFrames` overlap between two distinct faces `i ≠ j` into `Overlaps` on `φ'`. -/
theorem overlaps_of_frames_inter {F : CapFrame} {s : ℝ} {par : Fin ac.C.n → Fin ac.C.n}
    {φ' : Finset E3 → E3 → E2} {fr : CapFrames ac (s ^ 2) par}
    (hmatch : ∀ i : ac.C.FaceIdx, ∀ v : Fin ac.C.n, memFace v ac.C.faces[i] →
      φ' (ac.C.faceFinset (ac.pts F s) i) (ac.pts F s v) = fr.X i (ac.P v))
    {i j : ac.C.FaceIdx} (hne : i ≠ j)
    (hinter : (interior (convexHull ℝ ({fr.X i (ac.P ac.C.faces[i].1),
                                        fr.X i (ac.P ac.C.faces[i].2.1),
                                        fr.X i (ac.P ac.C.faces[i].2.2)} : Set E2)) ∩
               interior (convexHull ℝ ({fr.X j (ac.P ac.C.faces[j].1),
                                        fr.X j (ac.P ac.C.faces[j].2.1),
                                        fr.X j (ac.P ac.C.faces[j].2.2)} : Set E2))).Nonempty) :
    Overlaps (ac.capFaceFinsets F s) φ' := by
  refine ⟨ac.C.faceFinset (ac.pts F s) i, Finset.mem_image_of_mem _ (Finset.mem_univ i),
          ac.C.faceFinset (ac.pts F s) j, Finset.mem_image_of_mem _ (Finset.mem_univ j),
          fun h => hne (ac.faceFinset_inj F s h), ?_⟩
  have htile : ∀ k : ac.C.FaceIdx,
      tile φ' (ac.C.faceFinset (ac.pts F s) k) =
        convexHull ℝ ({fr.X k (ac.P ac.C.faces[k].1),
                       fr.X k (ac.P ac.C.faces[k].2.1),
                       fr.X k (ac.P ac.C.faces[k].2.2)} : Set E2) := by
    intro k
    rw [tile_triple φ' (ac.C.faceFinset (ac.pts F s) k) _ _ _ rfl,
      hmatch k _ (Or.inl rfl), hmatch k _ (Or.inr (Or.inl rfl)), hmatch k _ (Or.inr (Or.inr rfl))]
  rw [htile i, htile j]
  exact hinter

/-- **THEOREM (`asymptotic_modeA_overlaps`):**
If a connected development `φ` of `ac.capFaceFinsets F s` (`0 < s ≤ ac.modeAThreshold margin`)
satisfies that every hinged rim-rooted spanning forest `par` has an interior vertex `x` with
`margin ≤ ac.edgeScoreLin par x`, then **`Overlaps (ac.capFaceFinsets F s) φ`**! -/
theorem asymptotic_modeA_overlaps (F : CapFrame) {s margin : ℝ}
    (hs0 : 0 < s) (hm : 0 < margin) (hs : s ≤ ac.modeAThreshold margin)
    (φ : Finset E3 → E3 → E2)
    (hdev : IsDevelopment (ac.capFaceFinsets F s) φ)
    (hconn : IsConnected (ac.capFaceFinsets F s) φ)
    (hmodeA : ∀ par : Fin ac.C.n → Fin ac.C.n, ac.C.IsRimForest par →
      (∀ u v : Fin ac.C.n, primalAdj ac.C.intEdges u v → par u ≠ v → par v ≠ u →
        Hinged φ (ac.C.faceFinset (ac.pts F s) (ac.leftFace u v))
                 (ac.C.faceFinset (ac.pts F s) (ac.rightFace u v))) →
      ∃ x : Fin ac.C.n, ac.C.nRim ≤ x.val ∧ margin ≤ ac.edgeScoreLin par x) :
    Overlaps (ac.capFaceFinsets F s) φ := by
  by_contra hno
  obtain ⟨par, φ', fr, hrim, _, hhinge_iff, hno', hmatch⟩ :=
    ac.exists_frames_of_nonoverlapping F hs0 φ hdev hconn hno
  have hhinge_φ : ∀ u v : Fin ac.C.n, primalAdj ac.C.intEdges u v → par u ≠ v → par v ≠ u →
      Hinged φ (ac.C.faceFinset (ac.pts F s) (ac.leftFace u v))
               (ac.C.faceFinset (ac.pts F s) (ac.rightFace u v)) := by
    intro u v huv hp1 hp2
    rw [hhinge_iff]
    obtain ⟨huL, hvL⟩ := hasDirEdge_mem (ac.leftFace_hasDirEdge huv)
    obtain ⟨hvR, huR⟩ := hasDirEdge_mem (ac.rightFace_hasDirEdge huv)
    obtain ⟨eu, ev⟩ := fr.hinge u v huv hp1 hp2
    refine ⟨ac.pts F s u, ac.pts F s v, fun h => ac.primalAdj_ne huv (ac.pts_inj F s h),
      (ac.C.mem_faceFinset_iff _ (ac.pts_inj F s) _ _).mpr huL,
      (ac.C.mem_faceFinset_iff _ (ac.pts_inj F s) _ _).mpr hvL,
      (ac.C.mem_faceFinset_iff _ (ac.pts_inj F s) _ _).mpr huR,
      (ac.C.mem_faceFinset_iff _ (ac.pts_inj F s) _ _).mpr hvR, ?_, ?_⟩
    · rw [hmatch _ u huL, hmatch _ u huR]; exact eu
    · rw [hmatch _ v hvL, hmatch _ v hvR]; exact ev
  obtain ⟨x, hx, hscore⟩ := hmodeA par hrim hhinge_φ
  have ht_le : s ^ 2 ≤ (ac.modeAThreshold margin) ^ 2 := pow_le_pow_left₀ hs0.le hs 2
  have hinter := ac.modeA_frames_overlap fr (sq_pos_of_pos hs0) hrim hx hm hscore ht_le
  exact hno' (ac.overlaps_of_frames_inter hmatch (ac.leftFace_ne_rightFace (hrim.2.1 x hx)).symm hinter)

/-! ## Section 2: Mode B (General Interior Vertex-Fan Overlap at `0 < s ≤ s₀`) -/

/-- Spoke moment contribution of neighbor `u` at interior vertex `v`:
if `u` is an interior child of `v` (`par u = v ∧ nRim ≤ u`), returns `rot90 (∑_{z ∈ S_u} κ_z (P_z - P_v))`;
otherwise `0`. -/
@[expose] noncomputable def spokeMoment (par : Fin ac.C.n → Fin ac.C.n)
    (v u : Fin ac.C.n) : E2 :=
  if par u = v ∧ ac.C.nRim ≤ u.val then
    rot90 (∑ z ∈ ac.subtree par u, ac.kappa z • (ac.P z - ac.P v))
  else 0

theorem norm_spokeMoment_le (par : Fin ac.C.n → Fin ac.C.n) (v u : Fin ac.C.n) :
    ‖ac.spokeMoment par v u‖ ≤ 2 * ac.Rmax * ac.Kmax := by
  unfold spokeMoment
  split_ifs with h
  · rw [rot90_norm]
    calc ‖∑ z ∈ ac.subtree par u, ac.kappa z • (ac.P z - ac.P v)‖
        ≤ ∑ z ∈ ac.subtree par u, ‖ac.kappa z • (ac.P z - ac.P v)‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ ac.subtree par u, |ac.kappa z| * (2 * ac.Rmax) := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (ac.norm_P_sub_le z v) (abs_nonneg _)
      _ = (∑ z ∈ ac.subtree par u, |ac.kappa z|) * (2 * ac.Rmax) := (Finset.sum_mul _ _ _).symm
      _ ≤ ac.Kmax * (2 * ac.Rmax) :=
          mul_le_mul_of_nonneg_right (ac.sum_abs_kappa_le _) (by have := ac.Rmax_pos; positivity)
      _ = 2 * ac.Rmax * ac.Kmax := by ring
  · rw [norm_zero]; have := ac.Rmax_pos; have := ac.Kmax_pos; positivity

/-- Combinatorial specification of a Mode B interior vertex-fan overlap pair `(fB, fA)` at an
interior vertex `v`, separated by the CCW spoke arc `arc` with complementary spokes `rest`. -/
structure VertexFanSpec (ac : AsymptoticCap) where
  v : Fin ac.C.n
  hv : ac.C.nRim ≤ v.val
  fB : ac.C.FaceIdx
  fA : ac.C.FaceIdx
  hf_ne : fB ≠ fA
  hfB : memFace v ac.C.faces[fB]
  hfA : memFace v ac.C.faces[fA]
  arc : List (Fin ac.C.n)
  rest : List (Fin ac.C.n)
  harc_ne : arc ≠ []
  hall_nodup : (arc ++ rest).Nodup
  hall_mem : ∀ w : Fin ac.C.n, w ∈ arc ++ rest ↔ w ∈ ac.nbrsFinset v
  harc_start : ac.rightFace v (arc.head harc_ne) = fB
  harc_end : ac.leftFace v (arc.getLast harc_ne) = fA
  harc_chain : ∀ k (hk : k + 1 < arc.length),
    ac.leftFace v arc[k] = ac.rightFace v arc[k + 1]

namespace VertexFanSpec

variable {ac : AsymptoticCap} (spec : VertexFanSpec ac)

/-- Exact rational first-order Mode B displacement `D = U_{fA}(P_v) - U_{fB}(P_v) + O(t)`
computed along whichever side (`arc` or `rest`) does NOT contain `par spec.v`. -/
@[expose] noncomputable def disp (par : Fin ac.C.n → Fin ac.C.n) : E2 :=
  if par spec.v ∈ spec.arc then
    -(spec.rest.map (ac.spokeMoment par spec.v)).sum
  else
    (spec.arc.map (ac.spokeMoment par spec.v)).sum

/-- First bounding ray `u₁ = P(succ(v, fB)) - P(v)` of face `fB` at `v`. -/
@[expose] noncomputable def u1 : E2 := ac.P (succInFace ac.C.faces[spec.fB] spec.v) - ac.P spec.v

/-- Second bounding ray `u₂ = P(pred(v, fB)) - P(v)` of face `fB` at `v`. -/
@[expose] noncomputable def u2 : E2 := ac.P (predInFace ac.C.faces[spec.fB] spec.v) - ac.P spec.v

/-- First bounding ray `v₁ = P(succ(v, fA)) - P(v)` of face `fA` at `v`. -/
@[expose] noncomputable def v1 : E2 := ac.P (succInFace ac.C.faces[spec.fA] spec.v) - ac.P spec.v

/-- Second bounding ray `v₂ = P(pred(v, fA)) - P(v)` of face `fA` at `v`. -/
@[expose] noncomputable def v2 : E2 := ac.P (predInFace ac.C.faces[spec.fA] spec.v) - ac.P spec.v

/-- The 4 generating rays of the Minkowski difference cone `cone(fB) - cone(fA)`: `[u₁, u₂, -v₁, -v₂]`. -/
@[expose] noncomputable def coneRays : List E2 := [spec.u1, spec.u2, -spec.v1, -spec.v2]

/-- Pure 2-cross-product cone-overlap certificate for Mode B:
`D` lies strictly in `int(cone(fB) - cone(fA))` with explicit margins `(marginDet, margin)`. -/
@[expose] def HasOverlapConeMargin (par : Fin ac.C.n → Fin ac.C.n)
    (marginDet margin : ℝ) : Prop :=
  ∃ r₁ ∈ spec.coneRays, ∃ r₂ ∈ spec.coneRays,
    marginDet ≤ det2 0 r₁ r₂ ∧ margin ≤ det2 0 r₁ (spec.disp par) ∧ margin ≤ det2 0 (spec.disp par) r₂

/-- Margin-free 2-cross-product cone-overlap certificate (`> 0`). -/
@[expose] def HasOverlapCone (par : Fin ac.C.n → Fin ac.C.n) : Prop :=
  ∃ r₁ ∈ spec.coneRays, ∃ r₂ ∈ spec.coneRays,
    0 < det2 0 r₁ r₂ ∧ 0 < det2 0 r₁ (spec.disp par) ∧ 0 < det2 0 (spec.disp par) r₂

theorem norm_disp_le (par : Fin ac.C.n → Fin ac.C.n) :
    ‖spec.disp par‖ ≤ 2 * ac.nVerts * ac.Rmax * ac.Kmax := by
  have hlen_le : ∀ l : List (Fin ac.C.n), l.Nodup → (l.length : ℝ) ≤ ac.nVerts := by
    intro l hnd
    have h1 : l.length ≤ ac.C.n := by
      rw [← List.toFinset_card_of_nodup hnd]
      simpa using Finset.card_le_univ l.toFinset
    unfold nVerts; exact_mod_cast h1
  have hsum_le : ∀ l : List (Fin ac.C.n),
      ‖(l.map (ac.spokeMoment par spec.v)).sum‖ ≤ (l.length : ℝ) * (2 * ac.Rmax * ac.Kmax) := by
    intro l
    induction l with
    | nil => simp
    | cons a b ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 := ac.norm_spokeMoment_le par spec.v a
      calc ‖ac.spokeMoment par spec.v a + (b.map (ac.spokeMoment par spec.v)).sum‖
          ≤ ‖ac.spokeMoment par spec.v a‖ + ‖(b.map (ac.spokeMoment par spec.v)).sum‖ := norm_add_le _ _
        _ ≤ 2 * ac.Rmax * ac.Kmax + (b.length : ℝ) * (2 * ac.Rmax * ac.Kmax) := add_le_add h1 ih
        _ = ((b.length : ℝ) + 1) * (2 * ac.Rmax * ac.Kmax) := by ring
  have hnd_arc : spec.arc.Nodup := (List.nodup_append.mp spec.hall_nodup).1
  have hnd_rest : spec.rest.Nodup := (List.nodup_append.mp spec.hall_nodup).2.1
  unfold disp
  split_ifs
  · rw [norm_neg]
    calc ‖(spec.rest.map (ac.spokeMoment par spec.v)).sum‖
        ≤ (spec.rest.length : ℝ) * (2 * ac.Rmax * ac.Kmax) := hsum_le spec.rest
      _ ≤ ac.nVerts * (2 * ac.Rmax * ac.Kmax) :=
          mul_le_mul_of_nonneg_right (hlen_le spec.rest hnd_rest) (by have := ac.Rmax_pos; have := ac.Kmax_pos; positivity)
      _ = 2 * ac.nVerts * ac.Rmax * ac.Kmax := by ring
  · calc ‖(spec.arc.map (ac.spokeMoment par spec.v)).sum‖
        ≤ (spec.arc.length : ℝ) * (2 * ac.Rmax * ac.Kmax) := hsum_le spec.arc
      _ ≤ ac.nVerts * (2 * ac.Rmax * ac.Kmax) :=
          mul_le_mul_of_nonneg_right (hlen_le spec.arc hnd_arc) (by have := ac.Rmax_pos; have := ac.Kmax_pos; positivity)
      _ = 2 * ac.nVerts * ac.Rmax * ac.Kmax := by ring

/-- Exact first-order Mode B displacement approximation:
`‖(U_{fA}(P_v) - U_{fB}(P_v)) - spec.disp par‖ ≤ nVerts * C_S * t`! -/
theorem disp_approx {t : ℝ} {par : Fin ac.C.n → Fin ac.C.n}
    (fr : CapFrames ac t par) (ht0 : 0 < t) (hpar : ac.C.IsRimForest par) :
    ‖(fr.U spec.fA (ac.P spec.v) - fr.U spec.fB (ac.P spec.v)) - spec.disp par‖ ≤
      ac.nVerts * ac.C_S * t := by
  -- Step 1: Per-spoke bound for any neighbor `u` with `par spec.v ≠ u`.
  have hspoke : ∀ u ∈ spec.arc ++ spec.rest, par spec.v ≠ u →
      ‖fr.B spec.v u (ac.P spec.v) - ac.spokeMoment par spec.v u‖ ≤ ac.C_S * t := by
    intro u hu hne
    have hadj : primalAdj ac.C.intEdges spec.v u :=
      (ac.mem_nbrsFinset spec.v u).mp ((spec.hall_mem u).mp hu)
    unfold spokeMoment
    split_ifs with hc
    · obtain ⟨hpu, hui⟩ := hc
      have hsub := fr.subtree_identity ht0 hpar hui (ac.norm_P_le spec.v)
      rw [hpu] at hsub
      rw [fr.B_antisymm (ac.primalAdj_symm hadj) (ac.P spec.v)]
      have hneg_sum : ∑ z ∈ ac.subtree par u, ac.kappa z • (ac.P z - ac.P spec.v) =
          -(∑ z ∈ ac.subtree par u, ac.kappa z • (ac.P spec.v - ac.P z)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← smul_neg, neg_sub]
      have heq : -fr.B u spec.v (ac.P spec.v) -
          rot90 (∑ z ∈ ac.subtree par u, ac.kappa z • (ac.P z - ac.P spec.v)) =
          -(fr.B u spec.v (ac.P spec.v) -
            rot90 (∑ z ∈ ac.subtree par u, ac.kappa z • (ac.P spec.v - ac.P z))) := by
        rw [hneg_sum, rot90_neg]; abel
      rw [heq, norm_neg]
      exact hsub
    · have hpu_ne : par u ≠ spec.v := by
        intro hpu
        have hrim_u : u.val < ac.C.nRim := by
          by_contra hge
          exact hc ⟨hpu, Nat.le_of_not_lt hge⟩
        have hfix : par u = u := hpar.1 u hrim_u
        have huv : u = spec.v := hfix.symm.trans hpu
        have := spec.hv
        rw [← huv] at this
        omega
      have hb := fr.hinge_B ht0 hadj hne hpu_ne (ac.norm_P_le spec.v)
      rw [sub_zero]
      have hle : ac.C_B ≤ ac.C_S := by
        unfold C_S
        have h3 := ac.three_le_nVerts
        have hB := ac.C_B_pos
        have h1 : 1 ≤ ac.nVerts ^ 2 := by nlinarith only [h3]
        nlinarith only [h1, hB]
      nlinarith
  -- Step 2: Telescoping along `spec.arc` gives `(arc.map (B v · (P v))).sum = U fA (P v) - U fB (P v)`.
  have htel : (spec.arc.map fun u => fr.B spec.v u (ac.P spec.v)).sum =
      fr.U spec.fA (ac.P spec.v) - fr.U spec.fB (ac.P spec.v) := by
    have hgo : ∀ (l : List (Fin ac.C.n)) (hne : l ≠ []),
        (∀ k (hk : k + 1 < l.length), ac.leftFace spec.v l[k] = ac.rightFace spec.v l[k + 1]) →
        (l.map fun u => fr.B spec.v u (ac.P spec.v)).sum =
          fr.U (ac.leftFace spec.v (l.getLast hne)) (ac.P spec.v) -
          fr.U (ac.rightFace spec.v (l.head hne)) (ac.P spec.v) := by
      intro l
      induction l with
      | nil => intro hne; exact absurd rfl hne
      | cons a tl ih =>
        intro _ hch
        cases tl with
        | nil => simp [CapFrames.B_at]
        | cons b tl' =>
          have hch_tl : ∀ k (hk : k + 1 < (b :: tl').length),
              ac.leftFace spec.v (b :: tl')[k] = ac.rightFace spec.v (b :: tl')[k + 1] := by
            intro k hk; simpa using hch (k + 1) (Nat.succ_lt_succ hk)
          have hih := ih (List.cons_ne_nil b tl') hch_tl
          have h0 : ac.leftFace spec.v a = ac.rightFace spec.v b := by simpa using hch 0 (by simp)
          rw [List.map_cons, List.sum_cons, List.head_cons, List.getLast_cons (List.cons_ne_nil b tl'),
            hih, List.head_cons, fr.B_at, h0]
          abel
    rw [hgo spec.arc spec.harc_ne spec.harc_chain, spec.harc_start, spec.harc_end]
  -- Step 3: Full sum around `spec.v` is `0` by `vertex_identity`!
  have hfull_zero : ((spec.arc ++ spec.rest).map fun u => fr.B spec.v u (ac.P spec.v)).sum = 0 := by
    have hset : (spec.arc ++ spec.rest).toFinset = ac.nbrsFinset spec.v := by
      ext w; rw [List.mem_toFinset]; exact spec.hall_mem w
    rw [← List.sum_toFinset _ spec.hall_nodup, hset, fr.vertex_identity spec.hv (ac.P spec.v)]
    simp
  have hsum_norm : ∀ (l : List (Fin ac.C.n)) (E : Fin ac.C.n → E2) (B : ℝ),
      (∀ u ∈ l, ‖E u‖ ≤ B) → ‖(l.map E).sum‖ ≤ (l.length : ℝ) * B := by
    intro l E B hB
    induction l with
    | nil => simp
    | cons a b ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 := hB a (List.mem_cons_self ..)
      have h2 := ih (fun u hu => hB u (List.mem_cons_of_mem _ hu))
      calc ‖E a + (b.map E).sum‖ ≤ ‖E a‖ + ‖(b.map E).sum‖ := norm_add_le _ _
        _ ≤ B + (b.length : ℝ) * B := add_le_add h1 h2
        _ = ((b.length : ℝ) + 1) * B := by ring
  have hlen_le : ∀ l : List (Fin ac.C.n), l.Nodup → (l.length : ℝ) ≤ ac.nVerts := by
    intro l hnd
    have h1 : l.length ≤ ac.C.n := by
      rw [← List.toFinset_card_of_nodup hnd]
      simpa using Finset.card_le_univ l.toFinset
    unfold nVerts; exact_mod_cast h1
  unfold disp
  split_ifs with hpar_in
  · -- `par spec.v ∈ spec.arc`, so `par spec.v ∉ spec.rest` (by `hall_nodup`)!
    have hdisj := (List.nodup_append.mp spec.hall_nodup).2.2
    have hrest_ne : ∀ u ∈ spec.rest, par spec.v ≠ u := fun u hu heq =>
      hdisj (par spec.v) hpar_in u hu heq
    have hrest_eq : fr.U spec.fA (ac.P spec.v) - fr.U spec.fB (ac.P spec.v) =
        -(spec.rest.map fun u => fr.B spec.v u (ac.P spec.v)).sum := by
      rw [List.map_append, List.sum_append, htel] at hfull_zero
      exact eq_neg_of_add_eq_zero_left hfull_zero
    have hdiff : (fr.U spec.fA (ac.P spec.v) - fr.U spec.fB (ac.P spec.v)) -
        -(spec.rest.map (ac.spokeMoment par spec.v)).sum =
        -((spec.rest.map fun u => fr.B spec.v u (ac.P spec.v) - ac.spokeMoment par spec.v u).sum) := by
      rw [hrest_eq]
      have hmap_sub : ∀ l : List (Fin ac.C.n),
          (l.map fun u => fr.B spec.v u (ac.P spec.v) - ac.spokeMoment par spec.v u).sum =
          (l.map fun u => fr.B spec.v u (ac.P spec.v)).sum - (l.map (ac.spokeMoment par spec.v)).sum := by
        intro l; induction l with
        | nil => simp
        | cons a b ih => simp only [List.map_cons, List.sum_cons, ih]; abel
      rw [hmap_sub]; abel
    rw [hdiff, norm_neg]
    calc ‖(spec.rest.map fun u => fr.B spec.v u (ac.P spec.v) - ac.spokeMoment par spec.v u).sum‖
        ≤ (spec.rest.length : ℝ) * (ac.C_S * t) :=
          hsum_norm spec.rest _ _ fun u hu => hspoke u (List.mem_append_right _ hu) (hrest_ne u hu)
      _ ≤ ac.nVerts * (ac.C_S * t) :=
          mul_le_mul_of_nonneg_right (hlen_le spec.rest (List.nodup_append.mp spec.hall_nodup).2.1)
            (by have := ac.C_S_pos; positivity)
      _ = ac.nVerts * ac.C_S * t := by ring
  · -- `par spec.v ∉ spec.arc`!
    have harc_ne : ∀ u ∈ spec.arc, par spec.v ≠ u := fun u hu heq => hpar_in (heq ▸ hu)
    have hdiff : (fr.U spec.fA (ac.P spec.v) - fr.U spec.fB (ac.P spec.v)) -
        (spec.arc.map (ac.spokeMoment par spec.v)).sum =
        (spec.arc.map fun u => fr.B spec.v u (ac.P spec.v) - ac.spokeMoment par spec.v u).sum := by
      rw [← htel]
      have hmap_sub : ∀ l : List (Fin ac.C.n),
          (l.map fun u => fr.B spec.v u (ac.P spec.v) - ac.spokeMoment par spec.v u).sum =
          (l.map fun u => fr.B spec.v u (ac.P spec.v)).sum - (l.map (ac.spokeMoment par spec.v)).sum := by
        intro l; induction l with
        | nil => simp
        | cons a b ih => simp only [List.map_cons, List.sum_cons, ih]; abel
      rw [hmap_sub]
    rw [hdiff]
    calc ‖(spec.arc.map fun u => fr.B spec.v u (ac.P spec.v) - ac.spokeMoment par spec.v u).sum‖
        ≤ (spec.arc.length : ℝ) * (ac.C_S * t) :=
          hsum_norm spec.arc _ _ fun u hu => hspoke u (List.mem_append_left _ hu) (harc_ne u hu)
      _ ≤ ac.nVerts * (ac.C_S * t) :=
          mul_le_mul_of_nonneg_right (hlen_le spec.arc (List.nodup_append.mp spec.hall_nodup).1)
            (by have := ac.C_S_pos; positivity)
      _ = ac.nVerts * ac.C_S * t := by ring

end VertexFanSpec

/-! ### Exact 2-Cross-Product Cone Decomposition Lemma (Cramer + Positive Perturbation) -/

/-- Pure 2D linear algebra: if `det2 0 r₁ r₂ > 0`, `det2 0 r₁ D > 0`, `det2 0 D r₂ > 0`,
and `r₁, r₂, r₃, r₄` all have norm `≤ B` while `‖D‖ ≤ Dmax`, then there exist strictly positive
explicitly bounded `c₁, c₂, c₃, c₄` with `D = c₁ • r₁ + c₂ • r₂ + c₃ • r₃ + c₄ • r₄`! -/
theorem exists_four_pos_comb_of_two_det2 {r₁ r₂ r₃ r₄ D : E2}
    {B Dmax marginDet margin : ℝ}
    (hB : 0 < B) (hDmax : 0 < Dmax) (hmd : 0 < marginDet) (hm : 0 < margin)
    (hr₁ : ‖r₁‖ ≤ B) (hr₂ : ‖r₂‖ ≤ B) (hr₃ : ‖r₃‖ ≤ B) (hr₄ : ‖r₄‖ ≤ B)
    (hD : ‖D‖ ≤ Dmax)
    (hdet12 : marginDet ≤ det2 0 r₁ r₂)
    (hdet1D : margin ≤ det2 0 r₁ D)
    (hdetD2 : margin ≤ det2 0 D r₂) :
    let cLo := min (margin / (2 * B ^ 2)) ((margin / (2 * B ^ 2)) / (4 * B ^ 2 / marginDet + 1))
    let cHi := Dmax * B / marginDet + margin / (2 * B ^ 2)
    ∃ c₁ c₂ c₃ c₄ : ℝ,
      cLo ≤ c₁ ∧ cLo ≤ c₂ ∧ cLo ≤ c₃ ∧ cLo ≤ c₄ ∧
      c₁ ≤ cHi ∧ c₂ ≤ cHi ∧ c₃ ≤ cHi ∧ c₄ ≤ cHi ∧
      c₁ • r₁ + c₂ • r₂ + c₃ • r₃ + c₄ • r₄ = D := by
  intro cLo cHi
  set det12 := det2 0 r₁ r₂
  have hdet_pos : 0 < det12 := lt_of_lt_of_le hmd hdet12
  have hdet_le : det12 ≤ B ^ 2 := by
    have h1 := (abs_le.mp (abs_det2_zero_le r₁ r₂)).2
    have h2 : ‖r₁‖ * ‖r₂‖ ≤ B * B := mul_le_mul hr₁ hr₂ (norm_nonneg _) hB.le
    linarith [show B * B = B ^ 2 by ring]
  -- Exact Cramer's rule in `E2`: for any `w`, `(det2 0 w r₂ / det12) • r₁ + (det2 0 r₁ w / det12) • r₂ = w`.
  have hdet_ne : r₁ 0 * r₂ 1 - r₁ 1 * r₂ 0 ≠ 0 := by
    have h := hdet_pos.ne'
    dsimp only [det12] at h; rwa [det2_zero_eq] at h
  have hcramer : ∀ w : E2, (det2 0 w r₂ / det12) • r₁ + (det2 0 r₁ w / det12) • r₂ = w := by
    intro w
    apply e2_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, det2_zero_eq]
      dsimp only [det12]; rw [det2_zero_eq, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet_ne]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, det2_zero_eq]
      dsimp only [det12]; rw [det2_zero_eq, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet_ne]; ring
  set k1 := det2 0 D r₂ / det12
  set k2 := det2 0 r₁ D / det12
  have hk1_lo : margin / B ^ 2 ≤ k1 := by
    calc margin / B ^ 2 ≤ margin / det12 := div_le_div_of_nonneg_left hm.le hdet_pos hdet_le
      _ ≤ det2 0 D r₂ / det12 := div_le_div_of_nonneg_right hdetD2 hdet_pos.le
  have hk2_lo : margin / B ^ 2 ≤ k2 := by
    calc margin / B ^ 2 ≤ margin / det12 := div_le_div_of_nonneg_left hm.le hdet_pos hdet_le
      _ ≤ det2 0 r₁ D / det12 := div_le_div_of_nonneg_right hdet1D hdet_pos.le
  have hk1_hi : k1 ≤ Dmax * B / marginDet := by
    have hnum : det2 0 D r₂ ≤ Dmax * B :=
      le_trans (abs_le.mp (abs_det2_zero_le D r₂)).2 (mul_le_mul hD hr₂ (norm_nonneg _) hDmax.le)
    calc det2 0 D r₂ / det12 ≤ (Dmax * B) / det12 := div_le_div_of_nonneg_right hnum hdet_pos.le
      _ ≤ (Dmax * B) / marginDet := div_le_div_of_nonneg_left (by positivity) hmd hdet12
  have hk2_hi : k2 ≤ Dmax * B / marginDet := by
    have hnum : det2 0 r₁ D ≤ Dmax * B := by
      have h1 := (abs_le.mp (abs_det2_zero_le r₁ D)).2
      have h2 : ‖r₁‖ * ‖D‖ ≤ B * Dmax := mul_le_mul hr₁ hD (norm_nonneg _) hB.le
      linarith
    calc det2 0 r₁ D / det12 ≤ (Dmax * B) / det12 := div_le_div_of_nonneg_right hnum hdet_pos.le
      _ ≤ (Dmax * B) / marginDet := div_le_div_of_nonneg_left (by positivity) hmd hdet12
  set a := det2 0 (r₃ + r₄) r₂ / det12
  set b := det2 0 r₁ (r₃ + r₄) / det12
  have hr34 : ‖r₃ + r₄‖ ≤ 2 * B := by
    calc ‖r₃ + r₄‖ ≤ ‖r₃‖ + ‖r₄‖ := norm_add_le _ _
      _ ≤ B + B := add_le_add hr₃ hr₄
      _ = 2 * B := by ring
  have ha_abs : |a| ≤ 2 * B ^ 2 / marginDet := by
    dsimp only [a]; rw [abs_div, abs_of_pos hdet_pos]
    have hnum : |det2 0 (r₃ + r₄) r₂| ≤ 2 * B ^ 2 := by
      calc |det2 0 (r₃ + r₄) r₂| ≤ ‖r₃ + r₄‖ * ‖r₂‖ := abs_det2_zero_le _ _
        _ ≤ (2 * B) * B := mul_le_mul hr34 hr₂ (norm_nonneg _) (by positivity)
        _ = 2 * B ^ 2 := by ring
    calc |det2 0 (r₃ + r₄) r₂| / det12 ≤ (2 * B ^ 2) / det12 := div_le_div_of_nonneg_right hnum hdet_pos.le
      _ ≤ (2 * B ^ 2) / marginDet := div_le_div_of_nonneg_left (by positivity) hmd hdet12
  have hb_abs : |b| ≤ 2 * B ^ 2 / marginDet := by
    dsimp only [b]; rw [abs_div, abs_of_pos hdet_pos]
    have hnum : |det2 0 r₁ (r₃ + r₄)| ≤ 2 * B ^ 2 := by
      calc |det2 0 r₁ (r₃ + r₄)| ≤ ‖r₁‖ * ‖r₃ + r₄‖ := abs_det2_zero_le _ _
        _ ≤ B * (2 * B) := mul_le_mul hr₁ hr34 (norm_nonneg _) hB.le
        _ = 2 * B ^ 2 := by ring
    calc |det2 0 r₁ (r₃ + r₄)| / det12 ≤ (2 * B ^ 2) / det12 := div_le_div_of_nonneg_right hnum hdet_pos.le
      _ ≤ (2 * B ^ 2) / marginDet := div_le_div_of_nonneg_left (by positivity) hmd hdet12
  set ε := (margin / (2 * B ^ 2)) / (4 * B ^ 2 / marginDet + 1)
  have hden_pos : 0 < 4 * B ^ 2 / marginDet + 1 := by positivity
  have hε_pos : 0 < ε := div_pos (by positivity) hden_pos
  have hε_le_half : ε ≤ margin / (2 * B ^ 2) := div_le_self (by positivity) (by linarith [show 0 ≤ 4 * B ^ 2 / marginDet by positivity])
  have h24 : 4 * B ^ 2 / marginDet = 2 * (2 * B ^ 2 / marginDet) := by ring
  have hεa : ε * |a| ≤ margin / (2 * B ^ 2) := by
    have h1 : |a| ≤ 4 * B ^ 2 / marginDet + 1 := by linarith [show 0 ≤ 2 * B ^ 2 / marginDet by positivity]
    calc ε * |a| ≤ ε * (4 * B ^ 2 / marginDet + 1) := mul_le_mul_of_nonneg_left h1 hε_pos.le
      _ = margin / (2 * B ^ 2) := by dsimp only [ε]; field_simp [hden_pos.ne']
  have hεb : ε * |b| ≤ margin / (2 * B ^ 2) := by
    have h1 : |b| ≤ 4 * B ^ 2 / marginDet + 1 := by linarith [show 0 ≤ 2 * B ^ 2 / marginDet by positivity]
    calc ε * |b| ≤ ε * (4 * B ^ 2 / marginDet + 1) := mul_le_mul_of_nonneg_left h1 hε_pos.le
      _ = margin / (2 * B ^ 2) := by dsimp only [ε]; field_simp [hden_pos.ne']
  have hcLo_eq : cLo = ε := min_eq_right hε_le_half
  refine ⟨k1 - ε * a, k2 - ε * b, ε, ε, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := (abs_le.mp (show |ε * a| ≤ margin / (2 * B ^ 2) by rwa [abs_mul, abs_of_pos hε_pos])).2
    have hlo : margin / (2 * B ^ 2) ≤ k1 - ε * a := by
      have : margin / B ^ 2 = 2 * (margin / (2 * B ^ 2)) := by ring
      linarith
    exact le_trans (min_le_left _ _) hlo
  · have := (abs_le.mp (show |ε * b| ≤ margin / (2 * B ^ 2) by rwa [abs_mul, abs_of_pos hε_pos])).2
    have hlo : margin / (2 * B ^ 2) ≤ k2 - ε * b := by
      have : margin / B ^ 2 = 2 * (margin / (2 * B ^ 2)) := by ring
      linarith
    exact le_trans (min_le_left _ _) hlo
  · rw [hcLo_eq]
  · rw [hcLo_eq]
  · have := (abs_le.mp (show |ε * a| ≤ margin / (2 * B ^ 2) by rwa [abs_mul, abs_of_pos hε_pos])).1
    dsimp only [cHi]; linarith
  · have := (abs_le.mp (show |ε * b| ≤ margin / (2 * B ^ 2) by rwa [abs_mul, abs_of_pos hε_pos])).1
    dsimp only [cHi]; linarith
  · dsimp only [cHi]
    have hnn : 0 ≤ Dmax * B / marginDet := by positivity
    linarith
  · dsimp only [cHi]
    have hnn : 0 ≤ Dmax * B / marginDet := by positivity
    linarith
  · have hD_eq := hcramer D
    have h34_eq := hcramer (r₃ + r₄)
    calc (k1 - ε * a) • r₁ + (k2 - ε * b) • r₂ + ε • r₃ + ε • r₄
        = (k1 • r₁ + k2 • r₂) + ε • ((r₃ + r₄) - (a • r₁ + b • r₂)) := by
          rw [sub_smul, sub_smul, smul_sub, smul_add, smul_add, smul_smul, smul_smul]; abel
      _ = D + ε • 0 := by rw [hD_eq, h34_eq, sub_self]
      _ = D := by simp

/-- Permutation wrapper: from `spec.HasOverlapConeMargin par marginDet margin`, extract explicit
uniformly bounded positive coefficients `α₁, α₂, β₁, β₂` with
`spec.disp par = (α₁ • spec.u1 + α₂ • spec.u2) - (β₁ • spec.v1 + β₂ • spec.v2)`. -/
theorem VertexFanSpec.exists_pos_cone_decomp {ac : AsymptoticCap} (spec : VertexFanSpec ac)
    {par : Fin ac.C.n → Fin ac.C.n} {marginDet margin : ℝ}
    (hmd : 0 < marginDet) (hm : 0 < margin)
    (hcone : spec.HasOverlapConeMargin par marginDet margin) :
    let B := 2 * ac.Rmax
    let Dmax := 2 * ac.nVerts * ac.Rmax * ac.Kmax
    let cLo := min (margin / (2 * B ^ 2)) ((margin / (2 * B ^ 2)) / (4 * B ^ 2 / marginDet + 1))
    let cHi := Dmax * B / marginDet + margin / (2 * B ^ 2)
    ∃ α₁ α₂ β₁ β₂ : ℝ,
      cLo ≤ α₁ ∧ cLo ≤ α₂ ∧ cLo ≤ β₁ ∧ cLo ≤ β₂ ∧
      α₁ ≤ cHi ∧ α₂ ≤ cHi ∧ β₁ ≤ cHi ∧ β₂ ≤ cHi ∧
      (α₁ • spec.u1 + α₂ • spec.u2) - (β₁ • spec.v1 + β₂ • spec.v2) = spec.disp par := by
  intro B Dmax cLo cHi
  have hRpos := ac.Rmax_pos
  have hKpos := ac.Kmax_pos
  have hnpos : (0 : ℝ) < ac.nVerts := by linarith [ac.three_le_nVerts]
  have hBpos : 0 < B := by positivity
  have hDpos : 0 < Dmax := by positivity
  have hu1 : ‖spec.u1‖ ≤ B := ac.norm_P_sub_le _ _
  have hu2 : ‖spec.u2‖ ≤ B := ac.norm_P_sub_le _ _
  have hv1 : ‖-spec.v1‖ ≤ B := by rw [norm_neg]; exact ac.norm_P_sub_le _ _
  have hv2 : ‖-spec.v2‖ ≤ B := by rw [norm_neg]; exact ac.norm_P_sub_le _ _
  have hD : ‖spec.disp par‖ ≤ Dmax := spec.norm_disp_le par
  rcases hcone with ⟨r₁, hr₁_mem, r₂, hr₂_mem, hdet12, hdet1D, hdetD2⟩
  have hne12 : r₁ ≠ r₂ := by
    intro heq; rw [heq] at hdet12
    have : det2 0 r₂ r₂ = 0 := by simp [det2_zero_eq]; ring
    linarith
  simp only [VertexFanSpec.coneRays, List.mem_cons, List.not_mem_nil, or_false] at hr₁_mem hr₂_mem
  -- Exhaust the 12 ordered distinct pairs `(r₁, r₂)` from `[u1, u2, -v1, -v2]`!
  rcases hr₁_mem with rfl | rfl | rfl | rfl <;> rcases hr₂_mem with rfl | rfl | rfl | rfl
  · exact absurd rfl hne12
  · obtain ⟨a1, a2, b1, b2, h1, h2, h3, h4, h5, h6, h7, h8, heq⟩ :=
      exists_four_pos_comb_of_two_det2 hBpos hDpos hmd hm hu1 hu2 hv1 hv2 hD hdet12 hdet1D hdetD2
    exact ⟨a1, a2, b1, b2, h1, h2, h3, h4, h5, h6, h7, h8, by rw [← heq, smul_neg, smul_neg]; abel⟩
  · obtain ⟨a1, b1, a2, b2, h1, h2, h3, h4, h5, h6, h7, h8, heq⟩ :=
      exists_four_pos_comb_of_two_det2 hBpos hDpos hmd hm hu1 hv1 hu2 hv2 hD hdet12 hdet1D hdetD2
    exact ⟨a1, a2, b1, b2, h1, h3, h2, h4, h5, h7, h6, h8, by rw [← heq, smul_neg, smul_neg]; abel⟩
  · obtain ⟨a1, b2, a2, b1, h1, h2, h3, h4, h5, h6, h7, h8, heq⟩ :=
      exists_four_pos_comb_of_two_det2 hBpos hDpos hmd hm hu1 hv2 hu2 hv1 hD hdet12 hdet1D hdetD2
    exact ⟨a1, a2, b1, b2, h1, h3, h4, h2, h5, h7, h8, h6, by rw [← heq, smul_neg, smul_neg]; abel⟩
  · obtain ⟨a2, a1, b1, b2, h1, h2, h3, h4, h5, h6, h7, h8, heq⟩ :=
      exists_four_pos_comb_of_two_det2 hBpos hDpos hmd hm hu2 hu1 hv1 hv2 hD hdet12 hdet1D hdetD2
    exact ⟨a1, a2, b1, b2, h2, h1, h3, h4, h6, h5, h7, h8, by rw [← heq, smul_neg, smul_neg]; abel⟩
  · exact absurd rfl hne12
  · obtain ⟨a2, b1, a1, b2, h1, h2, h3, h4, h5, h6, h7, h8, heq⟩ :=
      exists_four_pos_comb_of_two_det2 hBpos hDpos hmd hm hu2 hv1 hu1 hv2 hD hdet12 hdet1D hdetD2
    exact ⟨a1, a2, b1, b2, h3, h1, h2, h4, h7, h5, h6, h8, by rw [← heq, smul_neg, smul_neg]; abel⟩
  · obtain ⟨a2, b2, a1, b1, h1, h2, h3, h4, h5, h6, h7, h8, heq⟩ :=
      exists_four_pos_comb_of_two_det2 hBpos hDpos hmd hm hu2 hv2 hu1 hv1 hD hdet12 hdet1D hdetD2
    exact ⟨a1, a2, b1, b2, h3, h1, h4, h2, h7, h5, h8, h6, by rw [← heq, smul_neg, smul_neg]; abel⟩
  · obtain ⟨b1, a1, a2, b2, h1, h2, h3, h4, h5, h6, h7, h8, heq⟩ :=
      exists_four_pos_comb_of_two_det2 hBpos hDpos hmd hm hv1 hu1 hu2 hv2 hD hdet12 hdet1D hdetD2
    exact ⟨a1, a2, b1, b2, h2, h3, h1, h4, h6, h7, h5, h8, by rw [← heq, smul_neg, smul_neg]; abel⟩
  · obtain ⟨b1, a2, a1, b2, h1, h2, h3, h4, h5, h6, h7, h8, heq⟩ :=
      exists_four_pos_comb_of_two_det2 hBpos hDpos hmd hm hv1 hu2 hu1 hv2 hD hdet12 hdet1D hdetD2
    exact ⟨a1, a2, b1, b2, h3, h2, h1, h4, h7, h6, h5, h8, by rw [← heq, smul_neg, smul_neg]; abel⟩
  · exact absurd rfl hne12
  · obtain ⟨b1, b2, a1, a2, h1, h2, h3, h4, h5, h6, h7, h8, heq⟩ :=
      exists_four_pos_comb_of_two_det2 hBpos hDpos hmd hm hv1 hv2 hu1 hu2 hD hdet12 hdet1D hdetD2
    exact ⟨a1, a2, b1, b2, h3, h4, h1, h2, h7, h8, h5, h6, by rw [← heq, smul_neg, smul_neg]; abel⟩
  · obtain ⟨b2, a1, a2, b1, h1, h2, h3, h4, h5, h6, h7, h8, heq⟩ :=
      exists_four_pos_comb_of_two_det2 hBpos hDpos hmd hm hv2 hu1 hu2 hv1 hD hdet12 hdet1D hdetD2
    exact ⟨a1, a2, b1, b2, h2, h3, h4, h1, h6, h7, h8, h5, by rw [← heq, smul_neg, smul_neg]; abel⟩
  · obtain ⟨b2, a2, a1, b1, h1, h2, h3, h4, h5, h6, h7, h8, heq⟩ :=
      exists_four_pos_comb_of_two_det2 hBpos hDpos hmd hm hv2 hu2 hu1 hv1 hD hdet12 hdet1D hdetD2
    exact ⟨a1, a2, b1, b2, h3, h2, h4, h1, h7, h6, h8, h5, by rw [← heq, smul_neg, smul_neg]; abel⟩
  · obtain ⟨b2, b1, a1, a2, h1, h2, h3, h4, h5, h6, h7, h8, heq⟩ :=
      exists_four_pos_comb_of_two_det2 hBpos hDpos hmd hm hv2 hv1 hu1 hu2 hD hdet12 hdet1D hdetD2
    exact ⟨a1, a2, b1, b2, h3, h4, h2, h1, h7, h8, h6, h5, by rw [← heq, smul_neg, smul_neg]; abel⟩
  · exact absurd rfl hne12

/-- Explicit Mode B height threshold `s₀ > 0` given positive cone margins `(marginDet, margin)`. -/
@[expose] noncomputable def modeBThreshold (marginDet margin : ℝ) : ℝ :=
  let B := 2 * ac.Rmax
  let Dmax := 2 * ac.nVerts * ac.Rmax * ac.Kmax
  let cLo := min (margin / (2 * B ^ 2)) ((margin / (2 * B ^ 2)) / (4 * B ^ 2 / marginDet + 1))
  let cHi := Dmax * B / marginDet + margin / (2 * B ^ 2)
  let E_B := 2 * ac.C_V + ac.nVerts * ac.C_S + 8 * (ac.C_rot + ac.Gmax ^ 2) * cHi * ac.Rmax + 1
  let edgeMax := (2 + ac.Gmax ^ 2) * ac.Rmax
  Real.sqrt (min 1 (min (1 / (4 * cHi))
    (min (cLo * ac.Dmin / (2 * edgeMax * E_B)) (ac.Dmin / (4 * edgeMax * E_B)))))

theorem modeBThreshold_pos {marginDet margin : ℝ} (hmd : 0 < marginDet) (hm : 0 < margin) :
    0 < ac.modeBThreshold marginDet margin := by
  unfold modeBThreshold
  dsimp only
  have := ac.Rmax_pos; have := ac.Kmax_pos; have := ac.Dmin_pos
  have := ac.C_V_pos; have := ac.C_S_pos; have := ac.C_rot_pos; have := ac.Gmax_pos
  have hnpos : (0 : ℝ) < ac.nVerts := by linarith [ac.three_le_nVerts]
  have hcLo : 0 < min (margin / (2 * (2 * ac.Rmax) ^ 2))
      ((margin / (2 * (2 * ac.Rmax) ^ 2)) / (4 * (2 * ac.Rmax) ^ 2 / marginDet + 1)) :=
    lt_min (by positivity) (div_pos (by positivity) (by positivity))
  have hcHi : 0 < 2 * ac.nVerts * ac.Rmax * ac.Kmax * (2 * ac.Rmax) / marginDet +
      margin / (2 * (2 * ac.Rmax) ^ 2) := by positivity
  have hEB : 0 < 2 * ac.C_V + ac.nVerts * ac.C_S +
      8 * (ac.C_rot + ac.Gmax ^ 2) *
        (2 * ac.nVerts * ac.Rmax * ac.Kmax * (2 * ac.Rmax) / marginDet +
          margin / (2 * (2 * ac.Rmax) ^ 2)) * ac.Rmax + 1 := by positivity
  have hedge : 0 < (2 + ac.Gmax ^ 2) * ac.Rmax := by positivity
  exact Real.sqrt_pos.mpr (lt_min one_pos (lt_min (by positivity)
    (lt_min (div_pos (mul_pos hcLo ac.Dmin_pos) (by positivity)) (div_pos ac.Dmin_pos (by positivity)))))

/-- Core Mode B overlap lemma at the `CapFrames` level: given `fr : CapFrames ac t par` with
`0 < t ≤ (ac.modeBThreshold marginDet margin)^2` and `spec.HasOverlapConeMargin par marginDet margin`,
the two distinct faces `spec.fB` and `spec.fA` have intersecting open interiors! -/
theorem modeB_frames_overlap {t : ℝ} {par : Fin ac.C.n → Fin ac.C.n}
    (fr : CapFrames ac t par) (ht0 : 0 < t) (hpar : ac.C.IsRimForest par)
    (spec : VertexFanSpec ac) {marginDet margin : ℝ}
    (hmd : 0 < marginDet) (hm : 0 < margin)
    (hcone : spec.HasOverlapConeMargin par marginDet margin)
    (ht_le : t ≤ (ac.modeBThreshold marginDet margin) ^ 2) :
    (interior (convexHull ℝ ({fr.X spec.fB (ac.P ac.C.faces[spec.fB].1),
                              fr.X spec.fB (ac.P ac.C.faces[spec.fB].2.1),
                              fr.X spec.fB (ac.P ac.C.faces[spec.fB].2.2)} : Set E2)) ∩
     interior (convexHull ℝ ({fr.X spec.fA (ac.P ac.C.faces[spec.fA].1),
                              fr.X spec.fA (ac.P ac.C.faces[spec.fA].2.1),
                              fr.X spec.fA (ac.P ac.C.faces[spec.fA].2.2)} : Set E2))).Nonempty := by
  have hRpos := ac.Rmax_pos
  have hKpos := ac.Kmax_pos
  have hDpos := ac.Dmin_pos
  have hnpos : (0 : ℝ) < ac.nVerts := by linarith [ac.three_le_nVerts]
  set B := 2 * ac.Rmax
  set Dmax := 2 * ac.nVerts * ac.Rmax * ac.Kmax
  set cLo := min (margin / (2 * B ^ 2)) ((margin / (2 * B ^ 2)) / (4 * B ^ 2 / marginDet + 1))
  set cHi := Dmax * B / marginDet + margin / (2 * B ^ 2)
  set E_B := 2 * ac.C_V + ac.nVerts * ac.C_S + 8 * (ac.C_rot + ac.Gmax ^ 2) * cHi * ac.Rmax + 1
  set edgeMax := (2 + ac.Gmax ^ 2) * ac.Rmax
  have hcLo_pos : 0 < cLo := lt_min (by positivity) (div_pos (by positivity) (by positivity))
  have hcHi_pos : 0 < cHi := by positivity
  have hEB_pos : 0 < E_B := by
    have := ac.C_V_pos; have := ac.C_S_pos; have := ac.C_rot_pos; positivity
  have hedge_pos : 0 < edgeMax := by positivity
  have htsq : (ac.modeBThreshold marginDet margin) ^ 2 =
      min 1 (min (1 / (4 * cHi))
        (min (cLo * ac.Dmin / (2 * edgeMax * E_B)) (ac.Dmin / (4 * edgeMax * E_B)))) := by
    unfold modeBThreshold
    exact Real.sq_sqrt (le_of_lt (lt_min one_pos (lt_min (by positivity)
      (lt_min (div_pos (mul_pos hcLo_pos hDpos) (by positivity)) (div_pos hDpos (by positivity))))))
  rw [htsq] at ht_le
  have ht1 : t ≤ 1 := le_trans ht_le (min_le_left _ _)
  have ht_cHi : t * (2 * cHi) ≤ 1 / 2 := by
    have h1 : t ≤ 1 / (4 * cHi) := le_trans ht_le (le_trans (min_le_right _ _) (min_le_left _ _))
    calc t * (2 * cHi) ≤ (1 / (4 * cHi)) * (2 * cHi) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 / 2 := by field_simp [hcHi_pos.ne']; ring
  have ht_err1 : edgeMax * E_B * t ≤ cLo * ac.Dmin / 2 := by
    have h1 : t ≤ cLo * ac.Dmin / (2 * edgeMax * E_B) :=
      le_trans ht_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    calc edgeMax * E_B * t ≤ edgeMax * E_B * (cLo * ac.Dmin / (2 * edgeMax * E_B)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = cLo * ac.Dmin / 2 := by field_simp [hedge_pos.ne', hEB_pos.ne']
  have ht_err2 : edgeMax * E_B * t ^ 2 ≤ ac.Dmin / 4 := by
    have h1 : t ≤ ac.Dmin / (4 * edgeMax * E_B) :=
      le_trans ht_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have ht2_le : t ^ 2 ≤ t := by nlinarith only [ht0, ht1]
    calc edgeMax * E_B * t ^ 2 ≤ edgeMax * E_B * t := mul_le_mul_of_nonneg_left ht2_le (by positivity)
      _ ≤ edgeMax * E_B * (ac.Dmin / (4 * edgeMax * E_B)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ac.Dmin / 4 := by field_simp [hedge_pos.ne', hEB_pos.ne']
  -- Extract strictly positive cone decomposition `D = (α₁ u₁ + α₂ u₂) - (β₁ v₁ + β₂ v₂)`.
  obtain ⟨α₁, α₂, β₁, β₂, hα1_lo, hα2_lo, hβ1_lo, hβ2_lo, hα1_hi, hα2_hi, hβ1_hi, hβ2_hi, hD_eq⟩ :=
    spec.exists_pos_cone_decomp hmd hm hcone
  change cLo ≤ α₁ at hα1_lo; change cLo ≤ α₂ at hα2_lo
  change cLo ≤ β₁ at hβ1_lo; change cLo ≤ β₂ at hβ2_lo
  change α₁ ≤ cHi at hα1_hi; change α₂ ≤ cHi at hα2_hi
  change β₁ ≤ cHi at hβ1_hi; change β₂ ≤ cHi at hβ2_hi
  -- Express both face vertex triples starting from `spec.v`: `(v, b1, b2)` and `(v, a1, a2)`.
  obtain ⟨h12B, h13B, h23B⟩ := ac.face_corners_ne spec.fB
  obtain ⟨h12A, h13A, h23A⟩ := ac.face_corners_ne spec.fA
  set b1 := succInFace ac.C.faces[spec.fB] spec.v
  set b2 := predInFace ac.C.faces[spec.fB] spec.v
  set a1 := succInFace ac.C.faces[spec.fA] spec.v
  set a2 := predInFace ac.C.faces[spec.fA] spec.v
  have hdB : hasDirEdge ac.C.faces[spec.fB] spec.v b1 := hasDirEdge_succ h12B h13B h23B spec.hfB
  have hdA : hasDirEdge ac.C.faces[spec.fA] spec.v a1 := hasDirEdge_succ h12A h13A h23A spec.hfA
  have hsucc2 : ∀ {f : Fin ac.C.n × Fin ac.C.n × Fin ac.C.n} {v : Fin ac.C.n},
      f.1 ≠ f.2.1 → f.1 ≠ f.2.2 → f.2.1 ≠ f.2.2 → memFace v f →
      succInFace f (succInFace f v) = predInFace f v := by
    intro ⟨u1, u2, u3⟩ v h12 h13 h23 hv
    rcases hv with rfl | rfl | rfl <;> unfold succInFace predInFace <;>
      split_ifs <;> first | rfl | exact absurd rfl ‹_› |
        exact absurd ‹_› h12.symm | exact absurd ‹_› h13.symm | exact absurd ‹_› h23.symm
  have hb2_eq : succInFace ac.C.faces[spec.fB] b1 = b2 := hsucc2 h12B h13B h23B spec.hfB
  have ha2_eq : succInFace ac.C.faces[spec.fA] a1 = a2 := hsucc2 h12A h13A h23A spec.hfA
  have hsetB : ({fr.X spec.fB (ac.P ac.C.faces[spec.fB].1),
                 fr.X spec.fB (ac.P ac.C.faces[spec.fB].2.1),
                 fr.X spec.fB (ac.P ac.C.faces[spec.fB].2.2)} : Set E2) =
      {fr.X spec.fB (ac.P spec.v), fr.X spec.fB (ac.P b1), fr.X spec.fB (ac.P b2)} := by
    have hf := triple_eq_of_hasDirEdge (fun w => fr.X spec.fB (ac.P w)) h12B h13B h23B hdB
    rw [hb2_eq] at hf
    simpa only [Finset.coe_insert, Finset.coe_singleton] using congrArg (fun s : Finset E2 => (s : Set E2)) hf
  have hsetA : ({fr.X spec.fA (ac.P ac.C.faces[spec.fA].1),
                 fr.X spec.fA (ac.P ac.C.faces[spec.fA].2.1),
                 fr.X spec.fA (ac.P ac.C.faces[spec.fA].2.2)} : Set E2) =
      {fr.X spec.fA (ac.P spec.v), fr.X spec.fA (ac.P a1), fr.X spec.fA (ac.P a2)} := by
    have hf := triple_eq_of_hasDirEdge (fun w => fr.X spec.fA (ac.P w)) h12A h13A h23A hdA
    rw [ha2_eq] at hf
    simpa only [Finset.coe_insert, Finset.coe_singleton] using congrArg (fun s : Finset E2 => (s : Set E2)) hf
  rw [hsetB, hsetA]
  -- Positively oriented determinants of `fB` and `fA` (`≥ Dmin > 0`).
  have hdetB_ge : ac.Dmin ≤ det2 (fr.X spec.fB (ac.P spec.v)) (fr.X spec.fB (ac.P b1)) (fr.X spec.fB (ac.P b2)) := by
    rw [fr.det2_X, ← hb2_eq, ← det2_of_hasDirEdge ac.P h12B h13B h23B hdB]
    have hk0 := flatK_nonneg ht0.le (ac.grad spec.fB)
    have h1 : 1 ≤ 1 + flatK t (ac.grad spec.fB) * ‖ac.grad spec.fB‖ ^ 2 :=
      le_add_of_nonneg_right (mul_nonneg hk0 (sq_nonneg _))
    exact le_trans (ac.Dmin_le_det2 spec.fB) (le_mul_of_one_le_left (ac.face_pos spec.fB).le h1)
  have hdetA_pos : 0 < det2 (fr.X spec.fA (ac.P spec.v)) (fr.X spec.fA (ac.P a1)) (fr.X spec.fA (ac.P a2)) := by
    rw [fr.det2_X, ← ha2_eq, ← det2_of_hasDirEdge ac.P h12A h13A h23A hdA]
    have hk0 := flatK_nonneg ht0.le (ac.grad spec.fA)
    have h1 : 0 < 1 + flatK t (ac.grad spec.fA) * ‖ac.grad spec.fA‖ ^ 2 := by positivity
    exact mul_pos h1 (ac.face_pos spec.fA)
  -- Witness point `Q = fr.X spec.fA qA` where `qA = P v + t • (β₁ v₁ + β₂ v₂)`!
  set qA := ac.P spec.v + t • (β₁ • spec.v1 + β₂ • spec.v2)
  set qB := ac.P spec.v + t • (α₁ • spec.u1 + α₂ • spec.u2)
  set Q := fr.X spec.fA qA
  have hQA_bary : Q = (1 - t * β₁ - t * β₂) • fr.X spec.fA (ac.P spec.v) +
      (t * β₁) • fr.X spec.fA (ac.P a1) + (t * β₂) • fr.X spec.fA (ac.P a2) := by
    have hqA_eq : qA = (1 - t * β₁ - t * β₂) • ac.P spec.v + (t * β₁) • ac.P a1 + (t * β₂) • ac.P a2 := by
      dsimp only [qA, VertexFanSpec.v1, VertexFanSpec.v2, a1, a2]
      rw [smul_add, smul_smul, smul_smul, smul_sub, smul_sub, sub_smul, sub_smul, one_smul]
      abel
    rw [show Q = fr.X spec.fA qA from rfl, hqA_eq, fr.X_affine3 _ _ _ _ _ _ _ (by ring)]
  have hQB_bary : fr.X spec.fB qB = (1 - t * α₁ - t * α₂) • fr.X spec.fB (ac.P spec.v) +
      (t * α₁) • fr.X spec.fB (ac.P b1) + (t * α₂) • fr.X spec.fB (ac.P b2) := by
    have hqB_eq : qB = (1 - t * α₁ - t * α₂) • ac.P spec.v + (t * α₁) • ac.P b1 + (t * α₂) • ac.P b2 := by
      dsimp only [qB, VertexFanSpec.u1, VertexFanSpec.u2, b1, b2]
      rw [smul_add, smul_smul, smul_smul, smul_sub, smul_sub, sub_smul, sub_smul, one_smul]
      abel
    rw [hqB_eq, fr.X_affine3 _ _ _ _ _ _ _ (by ring)]
  -- Bound `‖Q - fr.X spec.fB qB‖ ≤ E_B * t²`!
  set δQ := Q - fr.X spec.fB qB
  have hδQ_le : ‖δQ‖ ≤ E_B * t ^ 2 := by
    set wA := β₁ • spec.v1 + β₂ • spec.v2
    set wB := α₁ • spec.u1 + α₂ • spec.u2
    have hQA_lin : Q - fr.X spec.fA (ac.P spec.v) = t • rot2 (fr.Φ spec.fA).θ (flat t (ac.grad spec.fA) wA) := by
      dsimp only [Q]
      rw [fr.X_sub, show qA - ac.P spec.v = t • wA by dsimp only [qA, wA]; abel, flat_smul, rot2_smul]
    have hQB_lin : fr.X spec.fB qB - fr.X spec.fB (ac.P spec.v) =
        t • rot2 (fr.Φ spec.fB).θ (flat t (ac.grad spec.fB) wB) := by
      rw [fr.X_sub, show qB - ac.P spec.v = t • wB by dsimp only [qB, wB]; abel, flat_smul, rot2_smul]
    have hsplit : δQ =
        ((fr.X spec.fA (ac.P spec.v) - fr.X spec.fB (ac.P spec.v)) - t • spec.disp par) +
        t • (rot2 (fr.Φ spec.fA).θ (flat t (ac.grad spec.fA) wA) - wA) -
        t • (rot2 (fr.Φ spec.fB).θ (flat t (ac.grad spec.fB) wB) - wB) := by
      have h1 : ∀ u1 u2 v1 v2 : E2, u1 - u2 = (v1 - v2) + (u1 - v1) - (u2 - v2) := fun _ _ _ _ => by abel
      have hQsplit := h1 Q (fr.X spec.fB qB) (fr.X spec.fA (ac.P spec.v)) (fr.X spec.fB (ac.P spec.v))
      dsimp only [δQ]
      rw [hQsplit, hQA_lin, hQB_lin, ← hD_eq]
      change _ = ((fr.X spec.fA (ac.P spec.v) - fr.X spec.fB (ac.P spec.v)) - t • (wB - wA)) +
          t • (rot2 (fr.Φ spec.fA).θ (flat t (ac.grad spec.fA) wA) - wA) -
          t • (rot2 (fr.Φ spec.fB).θ (flat t (ac.grad spec.fB) wB) - wB)
      rw [smul_sub, smul_sub, smul_sub]
      abel
    -- Bound term 1: `‖(X_A(P v) - X_B(P v)) - t • D‖ ≤ (2 C_V + n C_S) t²`.
    have ht1_err : ‖(fr.X spec.fA (ac.P spec.v) - fr.X spec.fB (ac.P spec.v)) - t • spec.disp par‖ ≤
        (2 * ac.C_V + ac.nVerts * ac.C_S) * t ^ 2 := by
      have hVeq : fr.X spec.fA (ac.P spec.v) - fr.X spec.fB (ac.P spec.v) =
          t • (fr.V spec.fA (ac.P spec.v) - fr.V spec.fB (ac.P spec.v)) := by
        unfold CapFrames.V
        rw [← smul_sub, smul_smul, mul_one_div_cancel ht0.ne', one_smul]; abel
      rw [hVeq, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      have hsub2 : (fr.V spec.fA (ac.P spec.v) - fr.V spec.fB (ac.P spec.v)) - spec.disp par =
          (fr.V spec.fA (ac.P spec.v) - fr.U spec.fA (ac.P spec.v)) -
          (fr.V spec.fB (ac.P spec.v) - fr.U spec.fB (ac.P spec.v)) +
          ((fr.U spec.fA (ac.P spec.v) - fr.U spec.fB (ac.P spec.v)) - spec.disp par) := by abel
      have h1 := fr.V_sub_U ht0 spec.fA (ac.norm_P_le spec.v)
      have h2 := fr.V_sub_U ht0 spec.fB (ac.norm_P_le spec.v)
      have h3 := spec.disp_approx fr ht0 hpar
      have hv_le : ‖(fr.V spec.fA (ac.P spec.v) - fr.V spec.fB (ac.P spec.v)) - spec.disp par‖ ≤
          (2 * ac.C_V + ac.nVerts * ac.C_S) * t := by
        rw [hsub2]
        calc ‖(fr.V spec.fA (ac.P spec.v) - fr.U spec.fA (ac.P spec.v)) -
              (fr.V spec.fB (ac.P spec.v) - fr.U spec.fB (ac.P spec.v)) +
              ((fr.U spec.fA (ac.P spec.v) - fr.U spec.fB (ac.P spec.v)) - spec.disp par)‖
            ≤ ‖(fr.V spec.fA (ac.P spec.v) - fr.U spec.fA (ac.P spec.v)) -
               (fr.V spec.fB (ac.P spec.v) - fr.U spec.fB (ac.P spec.v))‖ +
              ‖(fr.U spec.fA (ac.P spec.v) - fr.U spec.fB (ac.P spec.v)) - spec.disp par‖ := norm_add_le _ _
          _ ≤ (‖fr.V spec.fA (ac.P spec.v) - fr.U spec.fA (ac.P spec.v)‖ +
               ‖fr.V spec.fB (ac.P spec.v) - fr.U spec.fB (ac.P spec.v)‖) +
              ‖(fr.U spec.fA (ac.P spec.v) - fr.U spec.fB (ac.P spec.v)) - spec.disp par‖ :=
              add_le_add (norm_sub_le _ _) le_rfl
          _ ≤ (ac.C_V * t + ac.C_V * t) + ac.nVerts * ac.C_S * t := by linarith
          _ = (2 * ac.C_V + ac.nVerts * ac.C_S) * t := by ring
      calc t * ‖(fr.V spec.fA (ac.P spec.v) - fr.V spec.fB (ac.P spec.v)) - spec.disp par‖
          ≤ t * ((2 * ac.C_V + ac.nVerts * ac.C_S) * t) := mul_le_mul_of_nonneg_left hv_le ht0.le
        _ = (2 * ac.C_V + ac.nVerts * ac.C_S) * t ^ 2 := by ring
    have hwA_le : ‖wA‖ ≤ 4 * cHi * ac.Rmax := by
      dsimp only [wA]
      calc ‖β₁ • spec.v1 + β₂ • spec.v2‖ ≤ ‖β₁ • spec.v1‖ + ‖β₂ • spec.v2‖ := norm_add_le _ _
        _ = β₁ * ‖spec.v1‖ + β₂ * ‖spec.v2‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (lt_of_lt_of_le hcLo_pos hβ1_lo), abs_of_pos (lt_of_lt_of_le hcLo_pos hβ2_lo)]
        _ ≤ cHi * (2 * ac.Rmax) + cHi * (2 * ac.Rmax) :=
            add_le_add (mul_le_mul hβ1_hi (ac.norm_P_sub_le _ _) (norm_nonneg _) hcHi_pos.le)
              (mul_le_mul hβ2_hi (ac.norm_P_sub_le _ _) (norm_nonneg _) hcHi_pos.le)
        _ = 4 * cHi * ac.Rmax := by ring
    have hwB_le : ‖wB‖ ≤ 4 * cHi * ac.Rmax := by
      dsimp only [wB]
      calc ‖α₁ • spec.u1 + α₂ • spec.u2‖ ≤ ‖α₁ • spec.u1‖ + ‖α₂ • spec.u2‖ := norm_add_le _ _
        _ = α₁ * ‖spec.u1‖ + α₂ * ‖spec.u2‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (lt_of_lt_of_le hcLo_pos hα1_lo), abs_of_pos (lt_of_lt_of_le hcLo_pos hα2_lo)]
        _ ≤ cHi * (2 * ac.Rmax) + cHi * (2 * ac.Rmax) :=
            add_le_add (mul_le_mul hα1_hi (ac.norm_P_sub_le _ _) (norm_nonneg _) hcHi_pos.le)
              (mul_le_mul hα2_hi (ac.norm_P_sub_le _ _) (norm_nonneg _) hcHi_pos.le)
        _ = 4 * cHi * ac.Rmax := by ring
    have ht2_err : ‖t • (rot2 (fr.Φ spec.fA).θ (flat t (ac.grad spec.fA) wA) - wA)‖ ≤
        4 * (ac.C_rot + ac.Gmax ^ 2) * cHi * ac.Rmax * t ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      have h1 := fr.norm_lin_sub_le ht0.le spec.fA wA
      have hpos : 0 ≤ (ac.C_rot + ac.Gmax ^ 2) * t := by have := ac.C_rot_pos; positivity
      calc t * ‖rot2 (fr.Φ spec.fA).θ (flat t (ac.grad spec.fA) wA) - wA‖
          ≤ t * ((ac.C_rot + ac.Gmax ^ 2) * t * ‖wA‖) := mul_le_mul_of_nonneg_left h1 ht0.le
        _ ≤ t * ((ac.C_rot + ac.Gmax ^ 2) * t * (4 * cHi * ac.Rmax)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwA_le hpos) ht0.le
        _ = 4 * (ac.C_rot + ac.Gmax ^ 2) * cHi * ac.Rmax * t ^ 2 := by ring
    have ht3_err : ‖t • (rot2 (fr.Φ spec.fB).θ (flat t (ac.grad spec.fB) wB) - wB)‖ ≤
        4 * (ac.C_rot + ac.Gmax ^ 2) * cHi * ac.Rmax * t ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      have h1 := fr.norm_lin_sub_le ht0.le spec.fB wB
      have hpos : 0 ≤ (ac.C_rot + ac.Gmax ^ 2) * t := by have := ac.C_rot_pos; positivity
      calc t * ‖rot2 (fr.Φ spec.fB).θ (flat t (ac.grad spec.fB) wB) - wB‖
          ≤ t * ((ac.C_rot + ac.Gmax ^ 2) * t * ‖wB‖) := mul_le_mul_of_nonneg_left h1 ht0.le
        _ ≤ t * ((ac.C_rot + ac.Gmax ^ 2) * t * (4 * cHi * ac.Rmax)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwB_le hpos) ht0.le
        _ = 4 * (ac.C_rot + ac.Gmax ^ 2) * cHi * ac.Rmax * t ^ 2 := by ring
    rw [hsplit]
    calc ‖((fr.X spec.fA (ac.P spec.v) - fr.X spec.fB (ac.P spec.v)) - t • spec.disp par) +
          t • (rot2 (fr.Φ spec.fA).θ (flat t (ac.grad spec.fA) wA) - wA) -
          t • (rot2 (fr.Φ spec.fB).θ (flat t (ac.grad spec.fB) wB) - wB)‖
        ≤ ‖((fr.X spec.fA (ac.P spec.v) - fr.X spec.fB (ac.P spec.v)) - t • spec.disp par) +
           t • (rot2 (fr.Φ spec.fA).θ (flat t (ac.grad spec.fA) wA) - wA)‖ +
          ‖t • (rot2 (fr.Φ spec.fB).θ (flat t (ac.grad spec.fB) wB) - wB)‖ := norm_sub_le _ _
      _ ≤ (‖(fr.X spec.fA (ac.P spec.v) - fr.X spec.fB (ac.P spec.v)) - t • spec.disp par‖ +
           ‖t • (rot2 (fr.Φ spec.fA).θ (flat t (ac.grad spec.fA) wA) - wA)‖) +
          ‖t • (rot2 (fr.Φ spec.fB).θ (flat t (ac.grad spec.fB) wB) - wB)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((2 * ac.C_V + ac.nVerts * ac.C_S) * t ^ 2 +
           4 * (ac.C_rot + ac.Gmax ^ 2) * cHi * ac.Rmax * t ^ 2) +
          4 * (ac.C_rot + ac.Gmax ^ 2) * cHi * ac.Rmax * t ^ 2 := by linarith
      _ ≤ E_B * t ^ 2 := by
          have hEq : E_B * t ^ 2 = ((2 * ac.C_V + ac.nVerts * ac.C_S) * t ^ 2 +
              4 * (ac.C_rot + ac.Gmax ^ 2) * cHi * ac.Rmax * t ^ 2) +
              4 * (ac.C_rot + ac.Gmax ^ 2) * cHi * ac.Rmax * t ^ 2 + t ^ 2 := by
            dsimp only [E_B]; ring
          linarith [sq_nonneg t]
  -- Helper: bound the length of any edge of `fr.X spec.fB` by `edgeMax`.
  have hedge_B : ∀ x1 x2 : Fin ac.C.n, ‖fr.X spec.fB (ac.P x1) - fr.X spec.fB (ac.P x2)‖ ≤ edgeMax := by
    intro x1 x2
    rw [fr.X_sub, rot2_norm]
    have hf := norm_flat_sub_le ht0.le (ac.grad spec.fB) (ac.P x1 - ac.P x2)
    have hG2 : ‖ac.grad spec.fB‖ ^ 2 ≤ ac.Gmax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (ac.norm_grad_le _) 2
    have hdw : ‖ac.P x1 - ac.P x2‖ ≤ 2 * ac.Rmax := ac.norm_P_sub_le x1 x2
    have htri : ‖flat t (ac.grad spec.fB) (ac.P x1 - ac.P x2)‖ ≤
        ‖flat t (ac.grad spec.fB) (ac.P x1 - ac.P x2) - (ac.P x1 - ac.P x2)‖ + ‖ac.P x1 - ac.P x2‖ := by
      simpa using norm_add_le (flat t (ac.grad spec.fB) (ac.P x1 - ac.P x2) - (ac.P x1 - ac.P x2)) (ac.P x1 - ac.P x2)
    have hsub_le : (t / 2) * ‖ac.grad spec.fB‖ ^ 2 * ‖ac.P x1 - ac.P x2‖ ≤ ac.Gmax ^ 2 * ac.Rmax := by
      have h1 : (t / 2) * ‖ac.grad spec.fB‖ ^ 2 ≤ (1 / 2) * ac.Gmax ^ 2 :=
        mul_le_mul (by linarith) hG2 (sq_nonneg _) (by norm_num)
      calc (t / 2) * ‖ac.grad spec.fB‖ ^ 2 * ‖ac.P x1 - ac.P x2‖
          ≤ ((1 / 2) * ac.Gmax ^ 2) * (2 * ac.Rmax) := mul_le_mul h1 hdw (norm_nonneg _) (by positivity)
        _ = ac.Gmax ^ 2 * ac.Rmax := by ring
    dsimp only [edgeMax]; linarith
  -- Witness `Q` lies in BOTH open triangle interiors!
  refine ⟨Q, ?_, ?_⟩
  · -- `Q ∈ interior (convexHull {X_fB v, X_fB b1, X_fB b2})`
    have hQ_eq : Q = fr.X spec.fB qB + δQ := by dsimp only [δQ]; abel
    apply mem_interior_convexHull_triangle (lt_of_lt_of_le hDpos hdetB_ge)
    · -- Edge `v → b1`
      rw [hQ_eq, det2_eq_det2_zero, show fr.X spec.fB qB + δQ - fr.X spec.fB (ac.P spec.v) =
        (fr.X spec.fB qB - fr.X spec.fB (ac.P spec.v)) + δQ by abel, det2_zero_add_right, ← det2_eq_det2_zero]
      have hmain : det2 (fr.X spec.fB (ac.P spec.v)) (fr.X spec.fB (ac.P b1)) (fr.X spec.fB qB) =
          (t * α₂) * det2 (fr.X spec.fB (ac.P spec.v)) (fr.X spec.fB (ac.P b1)) (fr.X spec.fB (ac.P b2)) := by
        rw [hQB_bary]; unfold det2; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have herr : |det2 0 (fr.X spec.fB (ac.P b1) - fr.X spec.fB (ac.P spec.v)) δQ| ≤ edgeMax * E_B * t ^ 2 := by
        calc |det2 0 (fr.X spec.fB (ac.P b1) - fr.X spec.fB (ac.P spec.v)) δQ|
            ≤ ‖fr.X spec.fB (ac.P b1) - fr.X spec.fB (ac.P spec.v)‖ * ‖δQ‖ := abs_det2_zero_le _ _
          _ ≤ edgeMax * (E_B * t ^ 2) := mul_le_mul (hedge_B b1 spec.v) hδQ_le (norm_nonneg _) hedge_pos.le
          _ = edgeMax * E_B * t ^ 2 := by ring
      rw [hmain]
      have h1 : t * (cLo * ac.Dmin) ≤ (t * α₂) * det2 (fr.X spec.fB (ac.P spec.v)) (fr.X spec.fB (ac.P b1)) (fr.X spec.fB (ac.P b2)) := by
        have ha : cLo * ac.Dmin ≤ α₂ * det2 (fr.X spec.fB (ac.P spec.v)) (fr.X spec.fB (ac.P b1)) (fr.X spec.fB (ac.P b2)) :=
          mul_le_mul hα2_lo hdetB_ge hDpos.le (lt_of_lt_of_le hcLo_pos hα2_lo).le
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ha ht0.le
      have h2 := (abs_le.mp herr).1
      have h3 : edgeMax * E_B * t ^ 2 ≤ t * (cLo * ac.Dmin / 2) := by
        calc edgeMax * E_B * t ^ 2 = t * (edgeMax * E_B * t) := by ring
          _ ≤ t * (cLo * ac.Dmin / 2) := mul_le_mul_of_nonneg_left ht_err1 ht0.le
      have h4 : t * (cLo * ac.Dmin) = 2 * (t * (cLo * ac.Dmin / 2)) := by ring
      linarith [mul_pos ht0 (mul_pos hcLo_pos hDpos)]
    · -- Edge `b1 → b2`
      rw [hQ_eq, det2_eq_det2_zero, show fr.X spec.fB qB + δQ - fr.X spec.fB (ac.P b1) =
        (fr.X spec.fB qB - fr.X spec.fB (ac.P b1)) + δQ by abel, det2_zero_add_right, ← det2_eq_det2_zero]
      have hmain : det2 (fr.X spec.fB (ac.P b1)) (fr.X spec.fB (ac.P b2)) (fr.X spec.fB qB) =
          (1 - t * α₁ - t * α₂) * det2 (fr.X spec.fB (ac.P spec.v)) (fr.X spec.fB (ac.P b1)) (fr.X spec.fB (ac.P b2)) := by
        rw [hQB_bary]; unfold det2; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have herr : |det2 0 (fr.X spec.fB (ac.P b2) - fr.X spec.fB (ac.P b1)) δQ| ≤ edgeMax * E_B * t ^ 2 := by
        calc |det2 0 (fr.X spec.fB (ac.P b2) - fr.X spec.fB (ac.P b1)) δQ|
            ≤ ‖fr.X spec.fB (ac.P b2) - fr.X spec.fB (ac.P b1)‖ * ‖δQ‖ := abs_det2_zero_le _ _
          _ ≤ edgeMax * (E_B * t ^ 2) := mul_le_mul (hedge_B b2 b1) hδQ_le (norm_nonneg _) hedge_pos.le
          _ = edgeMax * E_B * t ^ 2 := by ring
      rw [hmain]
      have hw0 : (1 / 2 : ℝ) ≤ 1 - t * α₁ - t * α₂ := by
        have hsum : t * α₁ + t * α₂ ≤ t * (2 * cHi) := by
          have : t * α₁ + t * α₂ = t * (α₁ + α₂) := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) ht0.le
        linarith
      have h1 : (1 / 2 : ℝ) * ac.Dmin ≤ (1 - t * α₁ - t * α₂) * det2 (fr.X spec.fB (ac.P spec.v)) (fr.X spec.fB (ac.P b1)) (fr.X spec.fB (ac.P b2)) :=
        mul_le_mul hw0 hdetB_ge hDpos.le (by linarith)
      have h2 := (abs_le.mp herr).1
      linarith
    · -- Edge `b2 → v`
      rw [hQ_eq, det2_eq_det2_zero, show fr.X spec.fB qB + δQ - fr.X spec.fB (ac.P b2) =
        (fr.X spec.fB qB - fr.X spec.fB (ac.P b2)) + δQ by abel, det2_zero_add_right, ← det2_eq_det2_zero]
      have hmain : det2 (fr.X spec.fB (ac.P b2)) (fr.X spec.fB (ac.P spec.v)) (fr.X spec.fB qB) =
          (t * α₁) * det2 (fr.X spec.fB (ac.P spec.v)) (fr.X spec.fB (ac.P b1)) (fr.X spec.fB (ac.P b2)) := by
        rw [hQB_bary]; unfold det2; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have herr : |det2 0 (fr.X spec.fB (ac.P spec.v) - fr.X spec.fB (ac.P b2)) δQ| ≤ edgeMax * E_B * t ^ 2 := by
        calc |det2 0 (fr.X spec.fB (ac.P spec.v) - fr.X spec.fB (ac.P b2)) δQ|
            ≤ ‖fr.X spec.fB (ac.P spec.v) - fr.X spec.fB (ac.P b2)‖ * ‖δQ‖ := abs_det2_zero_le _ _
          _ ≤ edgeMax * (E_B * t ^ 2) := mul_le_mul (hedge_B spec.v b2) hδQ_le (norm_nonneg _) hedge_pos.le
          _ = edgeMax * E_B * t ^ 2 := by ring
      rw [hmain]
      have h1 : t * (cLo * ac.Dmin) ≤ (t * α₁) * det2 (fr.X spec.fB (ac.P spec.v)) (fr.X spec.fB (ac.P b1)) (fr.X spec.fB (ac.P b2)) := by
        have ha : cLo * ac.Dmin ≤ α₁ * det2 (fr.X spec.fB (ac.P spec.v)) (fr.X spec.fB (ac.P b1)) (fr.X spec.fB (ac.P b2)) :=
          mul_le_mul hα1_lo hdetB_ge hDpos.le (lt_of_lt_of_le hcLo_pos hα1_lo).le
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ha ht0.le
      have h2 := (abs_le.mp herr).1
      have h3 : edgeMax * E_B * t ^ 2 ≤ t * (cLo * ac.Dmin / 2) := by
        calc edgeMax * E_B * t ^ 2 = t * (edgeMax * E_B * t) := by ring
          _ ≤ t * (cLo * ac.Dmin / 2) := mul_le_mul_of_nonneg_left ht_err1 ht0.le
      have h4 : t * (cLo * ac.Dmin) = 2 * (t * (cLo * ac.Dmin / 2)) := by ring
      linarith [mul_pos ht0 (mul_pos hcLo_pos hDpos)]
  · -- `Q ∈ interior (convexHull {X_fA v, X_fA a1, X_fA a2})`
    rw [hQA_bary]
    have hβ1_pos : 0 < t * β₁ := mul_pos ht0 (lt_of_lt_of_le hcLo_pos hβ1_lo)
    have hβ2_pos : 0 < t * β₂ := mul_pos ht0 (lt_of_lt_of_le hcLo_pos hβ2_lo)
    have hw0_pos : 0 < 1 - t * β₁ - t * β₂ := by
      have hsum : t * β₁ + t * β₂ ≤ t * (2 * cHi) := by
        have : t * β₁ + t * β₂ = t * (β₁ + β₂) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) ht0.le
      linarith
    apply mem_interior_convexHull_triangle hdetA_pos
    · have : det2 (fr.X spec.fA (ac.P spec.v)) (fr.X spec.fA (ac.P a1))
          ((1 - t * β₁ - t * β₂) • fr.X spec.fA (ac.P spec.v) +
           (t * β₁) • fr.X spec.fA (ac.P a1) + (t * β₂) • fr.X spec.fA (ac.P a2)) =
          (t * β₂) * det2 (fr.X spec.fA (ac.P spec.v)) (fr.X spec.fA (ac.P a1)) (fr.X spec.fA (ac.P a2)) := by
        unfold det2; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this]; exact mul_pos hβ2_pos hdetA_pos
    · have : det2 (fr.X spec.fA (ac.P a1)) (fr.X spec.fA (ac.P a2))
          ((1 - t * β₁ - t * β₂) • fr.X spec.fA (ac.P spec.v) +
           (t * β₁) • fr.X spec.fA (ac.P a1) + (t * β₂) • fr.X spec.fA (ac.P a2)) =
          (1 - t * β₁ - t * β₂) * det2 (fr.X spec.fA (ac.P spec.v)) (fr.X spec.fA (ac.P a1)) (fr.X spec.fA (ac.P a2)) := by
        unfold det2; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this]; exact mul_pos hw0_pos hdetA_pos
    · have : det2 (fr.X spec.fA (ac.P a2)) (fr.X spec.fA (ac.P spec.v))
          ((1 - t * β₁ - t * β₂) • fr.X spec.fA (ac.P spec.v) +
           (t * β₁) • fr.X spec.fA (ac.P a1) + (t * β₂) • fr.X spec.fA (ac.P a2)) =
          (t * β₁) * det2 (fr.X spec.fA (ac.P spec.v)) (fr.X spec.fA (ac.P a1)) (fr.X spec.fA (ac.P a2)) := by
        unfold det2; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this]; exact mul_pos hβ1_pos hdetA_pos

/-- **THEOREM (`asymptotic_modeB_overlaps`):**
If a connected development `φ` of `ac.capFaceFinsets F s` (`0 < s ≤ ac.modeBThreshold marginDet margin`)
satisfies that every hinged rim-rooted spanning forest `par` admits a `VertexFanSpec` with
`spec.HasOverlapConeMargin par marginDet margin`, then **`Overlaps (ac.capFaceFinsets F s) φ`**! -/
theorem asymptotic_modeB_overlaps (F : CapFrame) {s marginDet margin : ℝ}
    (hs0 : 0 < s) (hmd : 0 < marginDet) (hm : 0 < margin)
    (hs : s ≤ ac.modeBThreshold marginDet margin)
    (φ : Finset E3 → E3 → E2)
    (hdev : IsDevelopment (ac.capFaceFinsets F s) φ)
    (hconn : IsConnected (ac.capFaceFinsets F s) φ)
    (hmodeB : ∀ par : Fin ac.C.n → Fin ac.C.n, ac.C.IsRimForest par →
      (∀ u v : Fin ac.C.n, primalAdj ac.C.intEdges u v → par u ≠ v → par v ≠ u →
        Hinged φ (ac.C.faceFinset (ac.pts F s) (ac.leftFace u v))
                 (ac.C.faceFinset (ac.pts F s) (ac.rightFace u v))) →
      ∃ spec : VertexFanSpec ac, spec.HasOverlapConeMargin par marginDet margin) :
    Overlaps (ac.capFaceFinsets F s) φ := by
  by_contra hno
  obtain ⟨par, φ', fr, hrim, _, hhinge_iff, hno', hmatch⟩ :=
    ac.exists_frames_of_nonoverlapping F hs0 φ hdev hconn hno
  have hhinge_φ : ∀ u v : Fin ac.C.n, primalAdj ac.C.intEdges u v → par u ≠ v → par v ≠ u →
      Hinged φ (ac.C.faceFinset (ac.pts F s) (ac.leftFace u v))
               (ac.C.faceFinset (ac.pts F s) (ac.rightFace u v)) := by
    intro u v huv hp1 hp2
    rw [hhinge_iff]
    obtain ⟨huL, hvL⟩ := hasDirEdge_mem (ac.leftFace_hasDirEdge huv)
    obtain ⟨hvR, huR⟩ := hasDirEdge_mem (ac.rightFace_hasDirEdge huv)
    obtain ⟨eu, ev⟩ := fr.hinge u v huv hp1 hp2
    refine ⟨ac.pts F s u, ac.pts F s v, fun h => ac.primalAdj_ne huv (ac.pts_inj F s h),
      (ac.C.mem_faceFinset_iff _ (ac.pts_inj F s) _ _).mpr huL,
      (ac.C.mem_faceFinset_iff _ (ac.pts_inj F s) _ _).mpr hvL,
      (ac.C.mem_faceFinset_iff _ (ac.pts_inj F s) _ _).mpr huR,
      (ac.C.mem_faceFinset_iff _ (ac.pts_inj F s) _ _).mpr hvR, ?_, ?_⟩
    · rw [hmatch _ u huL, hmatch _ u huR]; exact eu
    · rw [hmatch _ v hvL, hmatch _ v hvR]; exact ev
  obtain ⟨spec, hcone⟩ := hmodeB par hrim hhinge_φ
  have ht_le : s ^ 2 ≤ (ac.modeBThreshold marginDet margin) ^ 2 := pow_le_pow_left₀ hs0.le hs 2
  have hinter := ac.modeB_frames_overlap fr (sq_pos_of_pos hs0) hrim spec hmd hm hcone ht_le
  exact hno' (ac.overlaps_of_frames_inter hmatch spec.hf_ne hinter)

end AsymptoticCap

end Durer.Asymptotic

end
