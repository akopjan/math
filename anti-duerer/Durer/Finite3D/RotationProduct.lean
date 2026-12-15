module

public import Durer.Finite3D.Rigid2D

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section

/-!
# Exact Rotation-Product Linearization (Theorem 3 / Lemma 1) and Fixed-Point Bounds

Formalizes:
1. `prodRot`: composition of planar rotations `R(u_1, k_1) ∘ ... ∘ R(u_m, k_m)`.
2. `prodRot_move_point_le`: exact displacement bound for any point `p ∈ E2`.
3. `prodRot_apply_zero_linearization`: exact telescoping finite-angle pivot bound
   eliminating all self-curvature `k_i^2` error identically (both `erot1` and `erot2` + `epos`).
4. `fixed_point_le_of_ineq` & `max_bound_of_contraction`: 10-line maximum-ratio fixed-point
   theorems for global and right-bank vertex-drift bounds `M*(z)`.
-/

namespace Durer.Finite3D

/-! ## Composition Algebra for `Rigid2D` and `prodRot` -/

theorem Rigid2D.comp_assoc (Φ₁ Φ₂ Φ₃ : Rigid2D) :
    (Φ₁.comp Φ₂).comp Φ₃ = Φ₁.comp (Φ₂.comp Φ₃) := by
  unfold Rigid2D.comp
  congr 1
  · ring
  · rw [rot2_add_vec, rot2_add, add_assoc]

@[simp] theorem Rigid2D.id_comp (Φ : Rigid2D) : Rigid2D.id.comp Φ = Φ := by
  cases Φ with
  | mk θ t =>
    unfold Rigid2D.id Rigid2D.comp
    simp

@[simp] theorem Rigid2D.comp_id (Φ : Rigid2D) : Φ.comp Rigid2D.id = Φ := by
  cases Φ with
  | mk θ t =>
    unfold Rigid2D.id Rigid2D.comp
    simp

/-- Product of planar rotations: `prodRot [(u₁, k₁), ..., (uₘ, kₘ)] = R(u₁, k₁) ∘ ... ∘ R(uₘ, kₘ)`. -/
@[expose] noncomputable def prodRot : List (E2 × ℝ) → Rigid2D
  | [] => Rigid2D.id
  | (u, k) :: rest => (Rigid2D.rotAbout u k).comp (prodRot rest)

@[simp] theorem prodRot_nil : prodRot [] = Rigid2D.id := rfl

@[simp] theorem prodRot_cons (u : E2) (k : ℝ) (rest : List (E2 × ℝ)) :
    prodRot ((u, k) :: rest) = (Rigid2D.rotAbout u k).comp (prodRot rest) := rfl

theorem prodRot_append (L₁ L₂ : List (E2 × ℝ)) :
    prodRot (L₁ ++ L₂) = (prodRot L₁).comp (prodRot L₂) := by
  induction L₁ with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨u, k⟩
    simp [prodRot_cons, ih, Rigid2D.comp_assoc]

theorem prodRot_theta (L : List (E2 × ℝ)) :
    (prodRot L).θ = (L.map Prod.snd).sum := by
  induction L with
  | nil => simp [Rigid2D.id]
  | cons hd tl ih =>
    rcases hd with ⟨u, k⟩
    simp [prodRot_cons, Rigid2D.comp, Rigid2D.rotAbout, ih]

/-- First-order exact rotation displacement vector `(I - R(k)) u = u - rot2 k u`. -/
@[expose] noncomputable def rotDisp (u : E2) (k : ℝ) : E2 := u - rot2 k u

theorem rotDisp_zero_coord (u : E2) (k : ℝ) :
    (rotDisp u k) 0 = (1 - Real.cos k) * u 0 + Real.sin k * u 1 := by
  unfold rotDisp rot2
  simp only [PiLp.sub_apply, mkE2_apply_zero]
  ring

theorem rotDisp_one_coord (u : E2) (k : ℝ) :
    (rotDisp u k) 1 = (1 - Real.cos k) * u 1 - Real.sin k * u 0 := by
  unfold rotDisp rot2
  simp only [PiLp.sub_apply, mkE2_apply_one]
  ring

theorem rotDisp_sub (u q : E2) (k : ℝ) :
    rotDisp u k - rotDisp q k = (u - q) - rot2 k (u - q) := by
  unfold rotDisp
  rw [rot2_sub_vec]
  abel

/-- Exact displacement bound for any point `p ∈ E2` under a product of rotations. -/
theorem prodRot_move_point_le (L : List (E2 × ℝ)) (p : E2) :
    ‖(prodRot L).apply p - p‖ ≤
      (L.map fun uk => 2 * |Real.sin (uk.2 / 2)| * ‖uk.1 - p‖).sum := by
  induction L with
  | nil => simp [Rigid2D.apply_id]
  | cons hd tl ih =>
    rcases hd with ⟨u, k⟩
    simp only [prodRot_cons, Rigid2D.apply_comp, Rigid2D.apply_rotAbout, List.map_cons, List.sum_cons]
    have hstep : u + rot2 k ((prodRot tl).apply p - u) - p =
        rot2 k ((prodRot tl).apply p - p) + ((u - p) - rot2 k (u - p)) := by
      have hsub : (prodRot tl).apply p - u = ((prodRot tl).apply p - p) - (u - p) := by abel
      rw [hsub, rot2_sub_vec]
      abel
    rw [hstep]
    calc ‖rot2 k ((prodRot tl).apply p - p) + ((u - p) - rot2 k (u - p))‖
        ≤ ‖rot2 k ((prodRot tl).apply p - p)‖ + ‖(u - p) - rot2 k (u - p)‖ := norm_add_le _ _
      _ = ‖(prodRot tl).apply p - p‖ + 2 * |Real.sin (k / 2)| * ‖u - p‖ := by
          rw [rot2_norm, norm_sub_rot2]
      _ ≤ (tl.map fun uk => 2 * |Real.sin (uk.2 / 2)| * ‖uk.1 - p‖).sum +
          2 * |Real.sin (k / 2)| * ‖u - p‖ := by linarith
      _ = 2 * |Real.sin (k / 2)| * ‖u - p‖ +
          (tl.map fun uk => 2 * |Real.sin (uk.2 / 2)| * ‖uk.1 - p‖).sum := add_comm _ _

/-- Linear-angle corollary of `prodRot_move_point_le`: `‖(prodRot L).apply p - p‖ ≤ ∑ |k_i| ‖u_i - p‖`. -/
theorem prodRot_move_point_le_angle (L : List (E2 × ℝ)) (p : E2) :
    ‖(prodRot L).apply p - p‖ ≤ (L.map fun uk => |uk.2| * ‖uk.1 - p‖).sum := by
  refine le_trans (prodRot_move_point_le L p) ?_
  induction L with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨u, k⟩
    simp only [List.map_cons, List.sum_cons]
    have h1 : 2 * |Real.sin (k / 2)| * ‖u - p‖ ≤ |k| * ‖u - p‖ := by
      rw [← norm_sub_rot2]
      exact norm_sub_rot2_le k (u - p)
    linarith

/-! ## Exact Telescoping Finite-Angle Pivot (Theorem 3 / Lemma 1) -/

/-- Sum of first-order rotation displacements `∑ (u_i - rot2 k_i u_i)`. -/
@[expose] noncomputable def sumRotDisp (L : List (E2 × ℝ)) : E2 :=
  (L.map fun uk => rotDisp uk.1 uk.2).sum

@[simp] theorem sumRotDisp_nil : sumRotDisp [] = 0 := rfl

theorem sumRotDisp_append (L₁ L₂ : List (E2 × ℝ)) :
    sumRotDisp (L₁ ++ L₂) = sumRotDisp L₁ + sumRotDisp L₂ := by
  simp [sumRotDisp]

/-- Exact telescoping error bound `erot2` (using `2 sin((Θ - k_i) / 2)` for `Θ ≤ π`). -/
theorem prodRot_telescoping_erot2
    (L : List (E2 × ℝ)) (Θ : ℝ)
    (hk_nonneg : ∀ uk ∈ L, 0 ≤ uk.2)
    (hΘ_ge : (L.map Prod.snd).sum ≤ Θ)
    (hΘ_pi : Θ ≤ Real.pi) :
    ‖(prodRot L).apply 0 - sumRotDisp L‖ ≤
      (L.map fun uk =>
        (2 * Real.sin (uk.2 / 2)) * (2 * Real.sin ((Θ - uk.2) / 2)) * ‖uk.1‖).sum := by
  induction L using List.reverseRecOn with
  | nil => simp [Rigid2D.id]
  | append_singleton L uk ih =>
    rcases uk with ⟨u, k⟩
    have hk_L : ∀ x ∈ L, 0 ≤ x.2 := fun x hx => hk_nonneg x (List.mem_append_left _ hx)
    have hk0 : 0 ≤ k := hk_nonneg (u, k) (by simp)
    have hsumL_nonneg : 0 ≤ (L.map Prod.snd).sum :=
      List.sum_nonneg (by intro r hr; rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩; exact hk_L x hx)
    have hsum_all : (L.map Prod.snd).sum + k ≤ Θ := by
      simpa using hΘ_ge
    have hsumL_le : (L.map Prod.snd).sum ≤ Θ := by linarith
    have ih' := ih hk_L hsumL_le
    -- Exact telescoping identity on append:
    -- prodRot (L ++ [(u, k)]) 0 = rot2 (sum L) (rotDisp u k) + prodRot L 0
    have happly : (prodRot (L ++ [(u, k)])).apply 0 =
        rot2 (L.map Prod.snd).sum (rotDisp u k) + (prodRot L).apply 0 := by
      rw [prodRot_append, Rigid2D.apply_comp]
      have hsingle : (prodRot [(u, k)]).apply 0 = rotDisp u k := by
        simp [prodRot_cons, Rigid2D.comp_id, Rigid2D.rotAbout, Rigid2D.apply, rotDisp]
      rw [hsingle, Rigid2D.apply, prodRot_theta, Rigid2D.apply_zero]
    have hsplit : (prodRot (L ++ [(u, k)])).apply 0 - sumRotDisp (L ++ [(u, k)]) =
        ((prodRot L).apply 0 - sumRotDisp L) +
        (rot2 (L.map Prod.snd).sum (rotDisp u k) - rotDisp u k) := by
      rw [happly, sumRotDisp_append]
      simp only [sumRotDisp, List.map_singleton, List.sum_singleton]
      abel
    rw [hsplit]
    have hnorm_term : ‖rot2 (L.map Prod.snd).sum (rotDisp u k) - rotDisp u k‖ =
        (2 * |Real.sin ((L.map Prod.snd).sum / 2)|) * (2 * |Real.sin (k / 2)| * ‖u‖) := by
      rw [norm_rot2_sub, show rotDisp u k = u - rot2 k u from rfl, norm_sub_rot2]
    have hsin_k_nonneg : 0 ≤ Real.sin (k / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hsin_L_nonneg : 0 ≤ Real.sin ((L.map Prod.snd).sum / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hsin_mono : Real.sin ((L.map Prod.snd).sum / 2) ≤ Real.sin ((Θ - k) / 2) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith⟩
        ⟨by linarith [Real.pi_pos], by linarith⟩
        (by linarith)
    have hstep_le : ‖rot2 (L.map Prod.snd).sum (rotDisp u k) - rotDisp u k‖ ≤
        (2 * Real.sin (k / 2)) * (2 * Real.sin ((Θ - k) / 2)) * ‖u‖ := by
      rw [hnorm_term, abs_of_nonneg hsin_L_nonneg, abs_of_nonneg hsin_k_nonneg]
      have hfactor : 0 ≤ 2 * Real.sin (k / 2) * ‖u‖ := by positivity
      nlinarith
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    exact le_trans (norm_add_le _ _) (add_le_add ih' hstep_le)

/-- Exact telescoping error bound `erot1`:
`‖(prodRot L).apply 0 - sumRotDisp L‖ ≤ (1/2) * ((∑ k_i)^2 - ∑ k_i^2) * R_max`.
Eliminates ALL self-curvature `k_i^2` terms identically! -/
theorem prodRot_telescoping_erot1
    (L : List (E2 × ℝ)) (Rmax : ℝ)
    (hRmax : ∀ uk ∈ L, ‖uk.1‖ ≤ Rmax)
    (hk_nonneg : ∀ uk ∈ L, 0 ≤ uk.2) :
    ‖(prodRot L).apply 0 - sumRotDisp L‖ ≤
      (1 / 2 : ℝ) * (((L.map Prod.snd).sum) ^ 2 - (L.map fun uk => uk.2 ^ 2).sum) * Rmax := by
  induction L using List.reverseRecOn with
  | nil => simp [Rigid2D.id]
  | append_singleton L uk ih =>
    rcases uk with ⟨u, k⟩
    have hk_L : ∀ x ∈ L, 0 ≤ x.2 := fun x hx => hk_nonneg x (List.mem_append_left _ hx)
    have hR_L : ∀ x ∈ L, ‖x.1‖ ≤ Rmax := fun x hx => hRmax x (List.mem_append_left _ hx)
    have hk0 : 0 ≤ k := hk_nonneg (u, k) (by simp)
    have huR : ‖u‖ ≤ Rmax := hRmax (u, k) (by simp)
    have hsumL_nonneg : 0 ≤ (L.map Prod.snd).sum :=
      List.sum_nonneg (by intro r hr; rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩; exact hk_L x hx)
    have ih' := ih hR_L hk_L
    have happly : (prodRot (L ++ [(u, k)])).apply 0 =
        rot2 (L.map Prod.snd).sum (rotDisp u k) + (prodRot L).apply 0 := by
      rw [prodRot_append, Rigid2D.apply_comp]
      have hsingle : (prodRot [(u, k)]).apply 0 = rotDisp u k := by
        simp [prodRot_cons, Rigid2D.comp_id, Rigid2D.rotAbout, Rigid2D.apply, rotDisp]
      rw [hsingle, Rigid2D.apply, prodRot_theta, Rigid2D.apply_zero]
    have hsplit : (prodRot (L ++ [(u, k)])).apply 0 - sumRotDisp (L ++ [(u, k)]) =
        ((prodRot L).apply 0 - sumRotDisp L) +
        (rot2 (L.map Prod.snd).sum (rotDisp u k) - rotDisp u k) := by
      rw [happly, sumRotDisp_append]
      simp only [sumRotDisp, List.map_singleton, List.sum_singleton]
      abel
    rw [hsplit]
    have hstep_le : ‖rot2 (L.map Prod.snd).sum (rotDisp u k) - rotDisp u k‖ ≤
        (L.map Prod.snd).sum * k * Rmax := by
      have h1 : ‖rot2 (L.map Prod.snd).sum (rotDisp u k) - rotDisp u k‖ ≤
          |(L.map Prod.snd).sum| * ‖rotDisp u k‖ := by
        rw [← norm_neg, neg_sub]
        exact norm_sub_rot2_le _ _
      have h2 : ‖rotDisp u k‖ ≤ |k| * ‖u‖ := norm_sub_rot2_le k u
      rw [abs_of_nonneg hsumL_nonneg] at h1
      rw [abs_of_nonneg hk0] at h2
      have h3 : (L.map Prod.snd).sum * ‖rotDisp u k‖ ≤ (L.map Prod.snd).sum * (k * ‖u‖) :=
        mul_le_mul_of_nonneg_left h2 hsumL_nonneg
      have h4 : (L.map Prod.snd).sum * (k * ‖u‖) ≤ (L.map Prod.snd).sum * (k * Rmax) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huR hk0) hsumL_nonneg
      linarith
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    have halg : (1 / 2 : ℝ) * (((L.map Prod.snd).sum) ^ 2 - (L.map fun uk => uk.2 ^ 2).sum) * Rmax +
        (L.map Prod.snd).sum * k * Rmax =
        (1 / 2 : ℝ) * (((L.map Prod.snd).sum + k) ^ 2 - ((L.map fun uk => uk.2 ^ 2).sum + k ^ 2)) * Rmax := by
      ring
    linarith [norm_add_le ((prodRot L).apply 0 - sumRotDisp L)
      (rot2 (L.map Prod.snd).sum (rotDisp u k) - rotDisp u k)]

/-- Position perturbation bound when replacing actual centers `u_i` by reference centers `q_i`
with `‖u_i - q_i‖ ≤ M_i`. -/
theorem sumRotDisp_perturb_le
    (L : List (E2 × E2 × ℝ × ℝ))
    (hM : ∀ item ∈ L, ‖item.1 - item.2.1‖ ≤ item.2.2.2)
    (hk : ∀ item ∈ L, 0 ≤ item.2.2.1)
    (hk_pi : ∀ item ∈ L, item.2.2.1 ≤ Real.pi) :
    ‖sumRotDisp (L.map fun x => (x.1, x.2.2.1)) -
     sumRotDisp (L.map fun x => (x.2.1, x.2.2.1))‖ ≤
      (L.map fun x => 2 * Real.sin (x.2.2.1 / 2) * x.2.2.2).sum := by
  induction L with
  | nil => simp [sumRotDisp]
  | cons hd tl ih =>
    rcases hd with ⟨u, q, k, M⟩
    have ih' := ih
      (fun x hx => hM x (List.mem_cons_of_mem _ hx))
      (fun x hx => hk x (List.mem_cons_of_mem _ hx))
      (fun x hx => hk_pi x (List.mem_cons_of_mem _ hx))
    have hM0 : ‖u - q‖ ≤ M := hM (u, q, k, M) (List.mem_cons_self ..)
    have hk0 : 0 ≤ k := hk (u, q, k, M) (List.mem_cons_self ..)
    have hkpi0 : k ≤ Real.pi := hk_pi (u, q, k, M) (List.mem_cons_self ..)
    have hsin0 : 0 ≤ Real.sin (k / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    simp only [sumRotDisp, List.map_map, Function.comp_def, List.map_cons, List.sum_cons] at ih' ⊢
    have hsub : (rotDisp u k + (tl.map fun x => rotDisp x.1 x.2.2.1).sum) -
        (rotDisp q k + (tl.map fun x => rotDisp x.2.1 x.2.2.1).sum) =
        (rotDisp u k - rotDisp q k) +
        ((tl.map fun x => rotDisp x.1 x.2.2.1).sum -
         (tl.map fun x => rotDisp x.2.1 x.2.2.1).sum) := by abel
    rw [hsub]
    have hhead : ‖rotDisp u k - rotDisp q k‖ ≤ 2 * Real.sin (k / 2) * M := by
      rw [rotDisp_sub, norm_sub_rot2, abs_of_nonneg hsin0]
      exact mul_le_mul_of_nonneg_left hM0 (by positivity)
    exact le_trans (norm_add_le _ _) (add_le_add hhead ih')

/-- **Combined Theorem 3 (Exact Telescoping Pivot Linearization Bound):**
Given a list of `(u_i, q_i, k_i, M_i)` with `‖u_i - q_i‖ ≤ M_i`, `0 ≤ k_i`, `∑ k_i ≤ Θ ≤ π`,
and `Rmax` bounding `‖q_i‖ + M_i` for every item, the exact translation `(prodRot L).apply 0`
lies within `min erot1 erot2 + epos` of the reference sum `∑ (I - R(k_i)) q_i`! -/
theorem prodRot_apply_zero_linearization
    (L : List (E2 × E2 × ℝ × ℝ)) (Θ Rmax : ℝ)
    (hM : ∀ x ∈ L, ‖x.1 - x.2.1‖ ≤ x.2.2.2)
    (hk : ∀ x ∈ L, 0 ≤ x.2.2.1)
    (hΘ_ge : (L.map fun x => x.2.2.1).sum ≤ Θ)
    (hΘ_pi : Θ ≤ Real.pi)
    (hRmax : ∀ x ∈ L, ‖x.2.1‖ + x.2.2.2 ≤ Rmax) :
    let Lu := L.map fun x => (x.1, x.2.2.1)
    let Lq := L.map fun x => (x.2.1, x.2.2.1)
    let epos := (L.map fun x => 2 * Real.sin (x.2.2.1 / 2) * x.2.2.2).sum
    let erot1 := (1 / 2 : ℝ) * (((L.map fun x => x.2.2.1).sum) ^ 2 -
        (L.map fun x => x.2.2.1 ^ 2).sum) * Rmax
    let erot2 := (L.map fun x =>
        (2 * Real.sin (x.2.2.1 / 2)) * (2 * Real.sin ((Θ - x.2.2.1) / 2)) * (‖x.2.1‖ + x.2.2.2)).sum
    ‖(prodRot Lu).apply 0 - sumRotDisp Lq‖ ≤ min erot1 erot2 + epos := by
  intro Lu Lq epos erot1 erot2
  have hu_le : ∀ x ∈ L, ‖x.1‖ ≤ ‖x.2.1‖ + x.2.2.2 := by
    intro x hx
    have htri : ‖x.1‖ ≤ ‖x.1 - x.2.1‖ + ‖x.2.1‖ := by
      simpa using norm_add_le (x.1 - x.2.1) x.2.1
    linarith [hM x hx]
  have hk_Lu : ∀ uk ∈ Lu, 0 ≤ uk.2 := by
    intro uk huk
    rcases List.mem_map.mp huk with ⟨x, hx, rfl⟩
    exact hk x hx
  have hsum_Lu : (Lu.map Prod.snd).sum = (L.map fun x => x.2.2.1).sum := by
    simp [Lu, List.map_map, Function.comp_def]
  have hsum_sq_Lu : (Lu.map fun uk => uk.2 ^ 2).sum = (L.map fun x => x.2.2.1 ^ 2).sum := by
    simp [Lu, List.map_map, Function.comp_def]
  have hk_le_pi : ∀ x ∈ L, x.2.2.1 ≤ Real.pi := by
    intro x hx
    have hle : x.2.2.1 ≤ (L.map fun y => y.2.2.1).sum := by
      have hmem : x.2.2.1 ∈ L.map fun y => y.2.2.1 := List.mem_map.mpr ⟨x, hx, rfl⟩
      exact List.single_le_sum (fun r hr => by
        rcases List.mem_map.mp hr with ⟨y, hy, rfl⟩; exact hk y hy) _ hmem
    linarith
  have hpos_err : ‖sumRotDisp Lu - sumRotDisp Lq‖ ≤ epos :=
    sumRotDisp_perturb_le L hM hk hk_le_pi
  have hrot1 : ‖(prodRot Lu).apply 0 - sumRotDisp Lu‖ ≤ erot1 := by
    have h := prodRot_telescoping_erot1 Lu Rmax
      (fun uk huk => by
        rcases List.mem_map.mp huk with ⟨x, hx, rfl⟩
        exact le_trans (hu_le x hx) (hRmax x hx))
      hk_Lu
    simpa [erot1, hsum_Lu, hsum_sq_Lu] using h
  have hrot2 : ‖(prodRot Lu).apply 0 - sumRotDisp Lu‖ ≤ erot2 := by
    have h := prodRot_telescoping_erot2 Lu Θ hk_Lu (by rw [hsum_Lu]; exact hΘ_ge) hΘ_pi
    refine le_trans h ?_
    have hmap : (Lu.map fun uk => (2 * Real.sin (uk.2 / 2)) * (2 * Real.sin ((Θ - uk.2) / 2)) * ‖uk.1‖) =
        L.map fun x => (2 * Real.sin (x.2.2.1 / 2)) * (2 * Real.sin ((Θ - x.2.2.1) / 2)) * ‖x.1‖ := by
      simp [Lu, List.map_map, Function.comp_def]
    rw [hmap]
    have hsum_le_map : ∀ (M : List (E2 × E2 × ℝ × ℝ)) (f g : (E2 × E2 × ℝ × ℝ) → ℝ),
        (∀ x ∈ M, f x ≤ g x) → (M.map f).sum ≤ (M.map g).sum := by
      intro M f g hfg
      induction M with
      | nil => simp
      | cons a t iht =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hfg a (List.mem_cons_self ..)) (iht fun x hx => hfg x (List.mem_cons_of_mem _ hx))
    apply hsum_le_map L
    intro x hx
    have h1 := hu_le x hx
    have hk0 := hk x hx
    have hkle : x.2.2.1 ≤ Θ := by
      have hmem : x.2.2.1 ∈ L.map fun y => y.2.2.1 := List.mem_map.mpr ⟨x, hx, rfl⟩
      have hle := List.single_le_sum (fun r hr => by
        rcases List.mem_map.mp hr with ⟨y, hy, rfl⟩; exact hk y hy) _ hmem
      linarith
    have hs1 : 0 ≤ Real.sin (x.2.2.1 / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hs2 : 0 ≤ Real.sin ((Θ - x.2.2.1) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have htri : ‖(prodRot Lu).apply 0 - sumRotDisp Lq‖ ≤
      ‖(prodRot Lu).apply 0 - sumRotDisp Lu‖ + ‖sumRotDisp Lu - sumRotDisp Lq‖ := by
    have heq : (prodRot Lu).apply 0 - sumRotDisp Lq =
        ((prodRot Lu).apply 0 - sumRotDisp Lu) + (sumRotDisp Lu - sumRotDisp Lq) := by abel
    rw [heq]
    exact norm_add_le _ _
  exact le_trans htri (add_le_add (le_min hrot1 hrot2) hpos_err)

/-! ## General Fixed-Point Bound (Maximum-Ratio Lemma) -/

/-- **10-line Maximum-Ratio Fixed-Point Lemma:**
If a nonnegative vector `v : α → ℝ` on a finite type `α` satisfies `v z ≤ A z + ∑ w, C z w * v w`
(with `A z ≥ 0`, `C z w ≥ 0`), and a strictly positive witness `M : α → ℝ` satisfies the strict
componentwise contraction inequality `A z + ∑ w, C z w * M w < M z`, then `∀ z, v z ≤ M z`! -/
theorem fixed_point_le_of_ineq {α : Type*} [Fintype α]
    (v M A : α → ℝ) (C : α → α → ℝ)
    (hM_pos : ∀ z, 0 < M z)
    (hA_nonneg : ∀ z, 0 ≤ A z)
    (hC_nonneg : ∀ z w, 0 ≤ C z w)
    (hv_le : ∀ z, v z ≤ A z + ∑ w : α, C z w * v w)
    (hM_ineq : ∀ z, A z + ∑ w : α, C z w * M w < M z) :
    ∀ z, v z ≤ M z := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨z_bad, hz_bad⟩
  have hne : (Finset.univ : Finset α).Nonempty := ⟨z_bad, Finset.mem_univ z_bad⟩
  obtain ⟨z₀, _, hz₀_max⟩ := Finset.exists_max_image Finset.univ (fun z => v z / M z) hne
  set r := v z₀ / M z₀
  have hr_gt1 : 1 < r := by
    have hbad_gt1 : 1 < v z_bad / M z_bad := (one_lt_div (hM_pos z_bad)).mpr hz_bad
    exact lt_of_lt_of_le hbad_gt1 (hz₀_max z_bad (Finset.mem_univ z_bad))
  have hv_le_rM : ∀ w : α, v w ≤ r * M w := by
    intro w
    have hw : v w / M w ≤ r := hz₀_max w (Finset.mem_univ w)
    exact (div_le_iff₀ (hM_pos w)).mp hw
  have hv_eq : v z₀ = r * M z₀ := by
    dsimp only [r]; field_simp [(hM_pos z₀).ne']
  have hsum_le : ∑ w : α, C z₀ w * v w ≤ r * ∑ w : α, C z₀ w * M w := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro w _
    have := mul_le_mul_of_nonneg_left (hv_le_rM w) (hC_nonneg z₀ w)
    linarith
  have hA_le : A z₀ ≤ r * A z₀ := by nlinarith [hA_nonneg z₀]
  have hcontra : r * M z₀ < r * M z₀ := by
    calc r * M z₀ = v z₀ := hv_eq.symm
      _ ≤ A z₀ + ∑ w : α, C z₀ w * v w := hv_le z₀
      _ ≤ r * A z₀ + r * ∑ w : α, C z₀ w * M w := add_le_add hA_le hsum_le
      _ = r * (A z₀ + ∑ w : α, C z₀ w * M w) := by ring
      _ < r * M z₀ := mul_lt_mul_of_pos_left (hM_ineq z₀) (by linarith)
  exact lt_irrefl _ hcontra

/-- Scalar contraction corollary for right-bank drift `M_rb`:
if `∀ z ∈ S, v z ≤ B + α * max_{w ∈ S} v w` with `0 ≤ α < 1`, then `∀ z ∈ S, v z ≤ B / (1 - α)`. -/
theorem scalar_contraction_le {α : Type*} [DecidableEq α]
    (S : Finset α) (v : α → ℝ) (B c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hstep : ∀ z ∈ S, ∃ w ∈ S, v z ≤ B + c * v w) :
    ∀ z ∈ S, v z ≤ B / (1 - c) := by
  intro z hz
  have hne : S.Nonempty := ⟨z, hz⟩
  obtain ⟨z₀, hz₀, hz₀_max⟩ := S.exists_max_image v hne
  obtain ⟨w, hw, hzw⟩ := hstep z₀ hz₀
  have hvw : v w ≤ v z₀ := hz₀_max w hw
  have hmax : v z₀ ≤ B / (1 - c) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  exact le_trans (hz₀_max z hz) hmax

end Durer.Finite3D

end
