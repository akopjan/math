module

public import Durer.Defs
public import Durer.Interval
public import Durer.Finite3D.Rigid2D
public import Durer.Finite3D.RotationProduct

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section

/-!
# Exact Finite-Height 3D Unfolding Overlap Soundness

Bridges `Durer.IsDevelopment`, `Durer.Hinged`, `Durer.tile`, and `Durer.Overlaps`
to certified finite-height 3D unfolding overlap proofs:

1. **Fan Unfolding & Angle Defect Identity (`fanWalkRay_closed_eq_rotAbout`):**
   Unfolding the cyclic CW fan around any interior vertex `x` rotates the closing edge by
   exactly `+K_x = 2π - ∑ α_k` around `U(x)`.
2. **Theorem 1 (`cutTree_rotation_product`):**
   Exact finite-height rotation-product identity for any cut subtree `T` rooted at `(x, p)`:
   `U(f_L) = (prodRot (rotListNoRoot T) ∘ rotAbout (U^pre x) K_x) ∘ f_L^{adj}`.
3. **Right-Bank Sibling Jump Decomposition (`cutTree_child_jump`):**
   Along any parent-to-child step `x → c` in `T`, the vertex jump of `x` from `f_R(x, p)` to
   `f_R(c, x)` equals `(prodRot B_c).apply (U^pre x) - U^pre x` for the disjoint earlier-sibling
   rotation list `B_c`.
4. **Zero-Winding Local Holonomy (`holonomy_along_dual_path`) & Right-Bank Drift Bound
   (`right_bank_drift_bound`):**
   Elementary path-induction bound on the relative rotation angle `ω(f)` between `U` and any
   reference unfolding `U_0`, plus the exact right-bank drift bound `M_rb + δ_0(z)`.
5. **Uncut Hinge-Chain Propagation (`hinge_chain_unique`):**
   Propagates exact `Rigid2D` relations across any finite hinged face chain (for `ext_edge`
   and vertex-fan certificates).
6. **Pure-Kernel `Ival`-Certified Overlap Theorems:**
   - `overlaps_of_ival_edge_witness`
   - `overlaps_of_ival_base_crossing`
   - `overlaps_of_ival_adaptive_crossing`
   - `overlaps_of_ival_general_tri_witness`
-/

namespace Durer.Finite3D

open Durer.Interval

/-! ## Part 1: Exact 3D Fan Unfolding and Angle Defect Identity -/

/-- Distance preservation of `placeThird2D` from the second base vertex `pb`. -/
theorem placeThird2D_dist_right (Qa Qb Qc : E3) (pa pb : E2)
    (hL : dist pa pb = dist Qa Qb) (hpos : 0 < dist Qa Qb) :
    dist (placeThird2D Qa Qb Qc pa pb) pb = dist Qc Qb := by
  set L := dist Qa Qb
  have hLne : L ≠ 0 := hpos.ne'
  set ux := (pb 0 - pa 0) / L
  set uy := (pb 1 - pa 1) / L
  have hu : ux ^ 2 + uy ^ 2 = 1 := by
    have hd : (pb 0 - pa 0) ^ 2 + (pb 1 - pa 1) ^ 2 = L ^ 2 := by
      rw [← hL, dist_comm, e2_dist_sq]
    dsimp only [ux, uy]; field_simp [hLne]; exact hd
  set cx := inner ℝ (Qc - Qa) (Qb - Qa) / L
  set cy := Real.sqrt (‖Qc - Qa‖ ^ 2 - cx ^ 2)
  have hcy_sq : cy ^ 2 = ‖Qc - Qa‖ ^ 2 - cx ^ 2 :=
    Real.sq_sqrt (triHeight3D_sq_nonneg Qa Qb Qc hpos)
  have hsq : dist (placeThird2D Qa Qb Qc pa pb) pb ^ 2 = dist Qc Qb ^ 2 := by
    rw [e2_dist_sq]
    unfold placeThird2D
    dsimp only
    simp only [mkE2_apply_zero, mkE2_apply_one]
    have hpb0 : pa 0 - pb 0 = -L * ux := by dsimp only [ux]; field_simp [hLne]; ring
    have hpb1 : pa 1 - pb 1 = -L * uy := by dsimp only [uy]; field_simp [hLne]; ring
    have h1 : pa 0 + cx * ux - cy * uy - pb 0 = (cx - L) * ux - cy * uy := by linarith
    have h2 : pa 1 + cx * uy + cy * ux - pb 1 = (cx - L) * uy + cy * ux := by linarith
    change (pa 0 + cx * ux - cy * uy - pb 0) ^ 2 + (pa 1 + cx * uy + cy * ux - pb 1) ^ 2 = dist Qc Qb ^ 2
    rw [h1, h2]
    have h3d : dist Qc Qb ^ 2 = ‖Qc - Qa‖ ^ 2 - 2 * inner ℝ (Qc - Qa) (Qb - Qa) + L ^ 2 := by
      rw [dist_eq_norm]
      have hsub : Qc - Qb = (Qc - Qa) - (Qb - Qa) := by abel
      rw [hsub, norm_sub_sq_real]
      have hL3 : ‖Qb - Qa‖ = L := by dsimp only [L]; rw [dist_comm, dist_eq_norm]
      rw [hL3]
    have hcxL : 2 * L * cx = 2 * inner ℝ (Qc - Qa) (Qb - Qa) := by
      dsimp only [cx]; field_simp [hLne]
    calc ((cx - L) * ux - cy * uy) ^ 2 + ((cx - L) * uy + cy * ux) ^ 2
        = ((cx - L) ^ 2 + cy ^ 2) * (ux ^ 2 + uy ^ 2) := by ring
      _ = (cx - L) ^ 2 + cy ^ 2 := by rw [hu, mul_one]
      _ = ‖Qc - Qa‖ ^ 2 - 2 * L * cx + L ^ 2 := by linarith [hcy_sq]
      _ = dist Qc Qb ^ 2 := by linarith [h3d, hcxL]
  nlinarith [dist_nonneg (x := placeThird2D Qa Qb Qc pa pb) (y := pb), dist_nonneg (x := Qc) (y := Qb)]

/-- Distance preservation of `placeThird2D` from the first base vertex `pa`. -/
theorem placeThird2D_dist_left (Qa Qb Qc : E3) (pa pb : E2)
    (hL : dist pa pb = dist Qa Qb) (hpos : 0 < dist Qa Qb) :
    dist (placeThird2D Qa Qb Qc pa pb) pa = dist Qc Qa := by
  set L := dist Qa Qb
  have hLne : L ≠ 0 := hpos.ne'
  set ux := (pb 0 - pa 0) / L
  set uy := (pb 1 - pa 1) / L
  have hu : ux ^ 2 + uy ^ 2 = 1 := by
    have hd : (pb 0 - pa 0) ^ 2 + (pb 1 - pa 1) ^ 2 = L ^ 2 := by
      rw [← hL, dist_comm, e2_dist_sq]
    dsimp only [ux, uy]; field_simp [hLne]; exact hd
  set cx := inner ℝ (Qc - Qa) (Qb - Qa) / L
  set cy := Real.sqrt (‖Qc - Qa‖ ^ 2 - cx ^ 2)
  have hcy_sq : cy ^ 2 = ‖Qc - Qa‖ ^ 2 - cx ^ 2 :=
    Real.sq_sqrt (triHeight3D_sq_nonneg Qa Qb Qc hpos)
  have hsq : dist (placeThird2D Qa Qb Qc pa pb) pa ^ 2 = dist Qc Qa ^ 2 := by
    rw [e2_dist_sq]
    unfold placeThird2D
    dsimp only
    simp only [mkE2_apply_zero, mkE2_apply_one]
    change (pa 0 + cx * ux - cy * uy - pa 0) ^ 2 + (pa 1 + cx * uy + cy * ux - pa 1) ^ 2 = dist Qc Qa ^ 2
    rw [dist_eq_norm]
    calc (pa 0 + cx * ux - cy * uy - pa 0) ^ 2 + (pa 1 + cx * uy + cy * ux - pa 1) ^ 2
        = (cx ^ 2 + cy ^ 2) * (ux ^ 2 + uy ^ 2) := by ring
      _ = cx ^ 2 + cy ^ 2 := by rw [hu, mul_one]
      _ = ‖Qc - Qa‖ ^ 2 := by linarith [hcy_sq]
  nlinarith [dist_nonneg (x := placeThird2D Qa Qb Qc pa pb) (y := pa), dist_nonneg (x := Qc) (y := Qa)]

/-- **Single CW Fan-Step Identity:**
Placing `s₁` to the left of `s₀ → x` (`placeThird2D s₀ x s₁ p₀ O`) rotates the unit ray
from `O` clockwise by the exact 3D corner angle `α = angle (s₀ - x) (s₁ - x)`! -/
theorem placeThird2D_fan_ray (s₀ x s₁ : E3) (p₀ O : E2)
    (hL0 : 0 < dist s₀ x) (hL1 : 0 < dist s₁ x) :
    let p₁ := placeThird2D s₀ x s₁ p₀ O
    let α := InnerProductGeometry.angle (s₀ - x) (s₁ - x)
    (1 / dist s₁ x) • (p₁ - O) = rot2 (-α) ((1 / dist s₀ x) • (p₀ - O)) := by
  intro p₁ α
  set L0 := dist s₀ x
  set L1 := dist s₁ x
  have hL0n : ‖s₀ - x‖ = L0 := by rw [← dist_eq_norm]
  have hL1n : ‖s₁ - x‖ = L1 := by rw [← dist_eq_norm]
  have hL0ne : L0 ≠ 0 := hL0.ne'
  have hL1ne : L1 ≠ 0 := hL1.ne'
  have hcos : Real.cos α = inner ℝ (s₀ - x) (s₁ - x) / (L0 * L1) := by
    dsimp only [α]
    rw [InnerProductGeometry.cos_angle, hL0n, hL1n]
  have hsin_nonneg : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _)
  have hsin_sq : Real.sin α ^ 2 = 1 - Real.cos α ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq α]
  set cx := inner ℝ (s₁ - s₀) (x - s₀) / L0
  have hcx : cx = L0 - L1 * Real.cos α := by
    dsimp only [cx]
    have hinner : inner ℝ (s₁ - s₀) (x - s₀) = L0 ^ 2 - L0 * L1 * Real.cos α := by
      have hsub : s₁ - s₀ = (s₁ - x) - (s₀ - x) := by abel
      have hneg : x - s₀ = -(s₀ - x) := by abel
      rw [hsub, hneg, inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq, hL0n]
      have hsym : inner ℝ (s₁ - x) (s₀ - x) = inner ℝ (s₀ - x) (s₁ - x) := real_inner_comm _ _
      have hmul : inner ℝ (s₀ - x) (s₁ - x) = L0 * L1 * Real.cos α := by
        rw [hcos]; field_simp [hL0ne, hL1ne]
      linarith
    rw [hinner]; field_simp [hL0ne]
  set cy := Real.sqrt (‖s₁ - s₀‖ ^ 2 - cx ^ 2)
  have hcy : cy = L1 * Real.sin α := by
    have hnorm3 : ‖s₁ - s₀‖ ^ 2 = L1 ^ 2 - 2 * L0 * L1 * Real.cos α + L0 ^ 2 := by
      have hsub : s₁ - s₀ = (s₁ - x) - (s₀ - x) := by abel
      rw [hsub, norm_sub_sq_real, hL0n, hL1n]
      have hsym : inner ℝ (s₁ - x) (s₀ - x) = inner ℝ (s₀ - x) (s₁ - x) := real_inner_comm _ _
      have hmul : inner ℝ (s₀ - x) (s₁ - x) = L0 * L1 * Real.cos α := by
        rw [hcos]; field_simp [hL0ne, hL1ne]
      linarith
    have hrad : ‖s₁ - s₀‖ ^ 2 - cx ^ 2 = (L1 * Real.sin α) ^ 2 := by
      rw [hnorm3, hcx]
      calc L1 ^ 2 - 2 * L0 * L1 * Real.cos α + L0 ^ 2 - (L0 - L1 * Real.cos α) ^ 2
          = L1 ^ 2 * (1 - Real.cos α ^ 2) := by ring
        _ = L1 ^ 2 * Real.sin α ^ 2 := by rw [← hsin_sq]
        _ = (L1 * Real.sin α) ^ 2 := by ring
    dsimp only [cy]
    rw [hrad, Real.sqrt_sq (mul_nonneg hL1.le hsin_nonneg)]
  apply e2_ext
  · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, rot2,
      mkE2_apply_zero, Real.cos_neg, Real.sin_neg]
    dsimp only [p₁, placeThird2D]
    simp only [mkE2_apply_zero]
    change 1 / L1 * (p₀ 0 + cx * ((O 0 - p₀ 0) / L0) - cy * ((O 1 - p₀ 1) / L0) - O 0) =
      Real.cos α * (1 / L0 * (p₀ 0 - O 0)) - -Real.sin α * (1 / L0 * (p₀ 1 - O 1))
    rw [hcx, hcy]
    field_simp [hL0ne, hL1ne]
    ring
  · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, rot2,
      mkE2_apply_one, Real.cos_neg, Real.sin_neg]
    dsimp only [p₁, placeThird2D]
    simp only [mkE2_apply_one]
    change 1 / L1 * (p₀ 1 + cx * ((O 1 - p₀ 1) / L0) + cy * ((O 0 - p₀ 0) / L0) - O 1) =
      -Real.sin α * (1 / L0 * (p₀ 0 - O 0)) + Real.cos α * (1 / L0 * (p₀ 1 - O 1))
    rw [hcx, hcy]
    field_simp [hL0ne, hL1ne]
    ring

/-- Iterate `placeThird2D` CW around center vertex `x` (placed at `O`), returning the
final spoke position and its 3D vertex. -/
@[expose] noncomputable def fanWalkRay (x : E3) (O : E2) : E3 → E2 → List E3 → E3 × E2
  | s_prev, p_prev, [] => (s_prev, p_prev)
  | s_prev, p_prev, s_next :: tl =>
    fanWalkRay x O s_next (placeThird2D s_prev x s_next p_prev O) tl

/-- Sum of 3D corner angles at `x` along a CW sequence of spokes starting from `s_prev`. -/
@[expose] noncomputable def fanAngleSum (x : E3) : E3 → List E3 → ℝ
  | _, [] => 0
  | s_prev, s_next :: tl =>
    InnerProductGeometry.angle (s_prev - x) (s_next - x) + fanAngleSum x s_next tl

theorem fanWalkRay_spec (x : E3) (O : E2) :
    ∀ (rest : List E3) (s₀ : E3) (p₀ : E2),
      0 < dist s₀ x →
      (∀ s ∈ rest, 0 < dist s x) →
      dist p₀ O = dist s₀ x →
      let res := fanWalkRay x O s₀ p₀ rest
      dist res.2 O = dist res.1 x ∧
      (1 / dist res.1 x) • (res.2 - O) =
        rot2 (-(fanAngleSum x s₀ rest)) ((1 / dist s₀ x) • (p₀ - O))
  | [], s₀, p₀, _, _, hd0 => by
      simp [fanWalkRay, fanAngleSum, hd0]
  | s₁ :: tl, s₀, p₀, hL0, hrest, hd0 => by
      have hL1 : 0 < dist s₁ x := hrest s₁ (List.mem_cons_self ..)
      have htl : ∀ s ∈ tl, 0 < dist s x := fun s hs => hrest s (List.mem_cons_of_mem _ hs)
      have hd1 : dist (placeThird2D s₀ x s₁ p₀ O) O = dist s₁ x :=
        placeThird2D_dist_right s₀ x s₁ p₀ O hd0 hL0
      have hray1 := placeThird2D_fan_ray s₀ x s₁ p₀ O hL0 hL1
      have ih := fanWalkRay_spec x O tl s₁ (placeThird2D s₀ x s₁ p₀ O) hL1 htl hd1
      refine ⟨ih.1, ?_⟩
      change (1 / dist (fanWalkRay x O s₁ (placeThird2D s₀ x s₁ p₀ O) tl).1 x) •
          ((fanWalkRay x O s₁ (placeThird2D s₀ x s₁ p₀ O) tl).2 - O) =
        rot2 (-(InnerProductGeometry.angle (s₀ - x) (s₁ - x) + fanAngleSum x s₁ tl))
          ((1 / dist s₀ x) • (p₀ - O))
      rw [ih.2, hray1, ← rot2_add]
      congr 1; ring

theorem fanWalkRay_append (x : E3) (O : E2) (l₁ l₂ : List E3) (s₀ : E3) (p₀ : E2) :
    fanWalkRay x O s₀ p₀ (l₁ ++ l₂) =
      let res := fanWalkRay x O s₀ p₀ l₁
      fanWalkRay x O res.1 res.2 l₂ := by
  induction l₁ generalizing s₀ p₀ with
  | nil => rfl
  | cons s₁ tl ih => exact ih s₁ (placeThird2D s₀ x s₁ p₀ O)

/-- **Exact Angle-Defect Fan Closure Identity:**
Unfolding all `d` faces CW around interior vertex `x` (with 3D angle defect
`K = 2π - fanAngleSum x s₀ (rest ++ [s₀])`) lands the closing face `(s_last, x, s₀)`
at **exactly `Rigid2D.rotAbout O K`** applied to the adjacent-hinged placement `(O, p₀, w_adj)`! -/
theorem fanWalkRay_closed_eq_rotAbout (x s₀ : E3) (O p₀ : E2) (rest : List E3)
    (hL0 : 0 < dist s₀ x) (hrest : ∀ s ∈ rest, 0 < dist s x)
    (hd0 : dist p₀ O = dist s₀ x) :
    let K := 2 * Real.pi - fanAngleSum x s₀ (rest ++ [s₀])
    let last := fanWalkRay x O s₀ p₀ rest
    let p_close := placeThird2D last.1 x s₀ last.2 O
    p_close = (Rigid2D.rotAbout O K).apply p₀ ∧
    (0 < triHeight3D last.1 x s₀ →
      last.2 = (Rigid2D.rotAbout O K).apply (placeThird2D x s₀ last.1 O p₀)) := by
  intro K last p_close
  have hrest' : ∀ s ∈ rest ++ [s₀], 0 < dist s x := by
    intro s hs
    rcases List.mem_append.mp hs with h1 | h2
    · exact hrest s h1
    · simp only [List.mem_singleton] at h2; rwa [h2]
  have hspec := fanWalkRay_spec x O (rest ++ [s₀]) s₀ p₀ hL0 hrest' hd0
  have happ : fanWalkRay x O s₀ p₀ (rest ++ [s₀]) = (s₀, p_close) := by
    rw [fanWalkRay_append]
    rfl
  rw [happ] at hspec
  have hrot_period : ∀ v : E2, rot2 (-(fanAngleSum x s₀ (rest ++ [s₀]))) v = rot2 K v := by
    intro v
    have hK : -(fanAngleSum x s₀ (rest ++ [s₀])) = K - 2 * Real.pi := by dsimp only [K]; ring
    rw [hK]
    apply e2_ext <;> simp [rot2, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
  have hp_close : p_close = (Rigid2D.rotAbout O K).apply p₀ := by
    have hray := hspec.2
    dsimp only at hray
    rw [hrot_period, rot2_smul] at hray
    have hscale : dist s₀ x • ((1 / dist s₀ x) • (p_close - O)) =
        dist s₀ x • ((1 / dist s₀ x) • rot2 K (p₀ - O)) := congrArg (dist s₀ x • ·) hray
    have hLne : dist s₀ x ≠ 0 := hL0.ne'
    rw [smul_smul, smul_smul, mul_one_div_cancel hLne, one_smul, one_smul] at hscale
    rw [Rigid2D.apply_rotAbout]
    exact eq_add_of_sub_eq' hscale
  refine ⟨hp_close, fun hh => ?_⟩
  have hlast_spec := fanWalkRay_spec x O rest s₀ p₀ hL0 hrest hd0
  have hlast_pos : 0 < dist last.1 x := by
    have hgen : ∀ (l : List E3) (s : E3) (p : E2), (fanWalkRay x O s p l).1 ∈ s :: l := by
      intro l; induction l with
      | nil => intro s p; simp [fanWalkRay]
      | cons c l' ihl => intro s p; exact List.mem_cons_of_mem s (ihl c _)
    cases rest with
    | nil => exact hL0
    | cons a tl =>
      have hmem : last.1 ∈ a :: tl := hgen tl a (placeThird2D s₀ x a p₀ O)
      exact hrest last.1 hmem
  have hd_last : dist last.2 O = dist last.1 x := hlast_spec.1
  have hdist_close_O : dist O p_close = dist x s₀ := by
    rw [dist_comm, dist_comm x s₀]
    exact placeThird2D_dist_right last.1 x s₀ last.2 O hd_last hlast_pos
  have hdist_close_last : dist p_close last.2 = dist s₀ last.1 :=
    placeThird2D_dist_left last.1 x s₀ last.2 O hd_last hlast_pos
  have hdet_pos : 0 < det2 O p_close last.2 := by
    rw [det2_cyclic, det2_cyclic]
    have hdet := placeThird2D_det2 last.1 x s₀ last.2 O hd_last hlast_pos
    change 0 < det2 last.2 O p_close
    rw [hdet]
    exact mul_pos hlast_pos hh
  have heq1 : last.2 = placeThird2D x s₀ last.1 O p_close :=
    eq_placeThird2D_of_dist_of_det2_pos hdist_close_O (by rwa [dist_comm])
      (by rwa [dist_comm, dist_comm x last.1]) hdist_close_last hdet_pos
  calc last.2 = placeThird2D x s₀ last.1 O p_close := heq1
    _ = placeThird2D x s₀ last.1 ((Rigid2D.rotAbout O K).apply O) ((Rigid2D.rotAbout O K).apply p₀) := by
        rw [Rigid2D.apply_rotAbout_center, hp_close]
    _ = (Rigid2D.rotAbout O K).apply (placeThird2D x s₀ last.1 O p₀) := (rigid_placeThird2D _ _ _ _ _ _).symm

/-! ## Part 2: Inductive Cut Subtree & Theorem 1 (Exact Rotation-Product Identity) -/

/-- An explicit finite cut subtree rooted at interior vertex `v` with cut parent `p`,
listing the remaining CW spokes around `v` after `p`, each tagged `none` (uncut/hinged edge)
or `some child` (cut child subtree rooted at that spoke with parent `v`). -/
inductive CutTree (ι : Type*) where
  | node (v p : ι) (spokes : List (ι × Option (CutTree ι))) : CutTree ι

namespace CutTree

variable {ι : Type*}

/-- Root vertex of a cut subtree. -/
@[expose] def root : CutTree ι → ι
  | node v _ _ => v

/-- Parent vertex of a cut subtree. -/
@[expose] def parent : CutTree ι → ι
  | node _ p _ => p

/-- Spokes list of the root of a cut subtree. -/
@[expose] def spokesList : CutTree ι → List (ι × Option (CutTree ι))
  | node _ _ sp => sp

/-- Exact 3D angle defect `K_v = 2π - ∑ α_k` at the root `v` of `T`. -/
@[expose] noncomputable def rootDefect (Q : ι → E3) : CutTree ι → ℝ
  | node v p sp => 2 * Real.pi - fanAngleSum (Q v) (Q p) (sp.map (fun s => Q s.1) ++ [Q p])

/-- Triangle face `{Q a, Q b, Q c}` in `E3`. -/
@[expose] noncomputable def face3 (Q : ι → E3) (a b c : ι) : Finset E3 := {Q a, Q b, Q c}

/-- Right (entry) face `f_R(v, p) = {Q p, Q v, Q s₁}` where `s₁` is the first CW spoke after `p`. -/
@[expose] noncomputable def entryFace (Q : ι → E3) : CutTree ι → Finset E3
  | node v p ((s₁, _) :: _) => face3 Q p v s₁
  | node v p [] => face3 Q p v p

/-- Last CW spoke before `p` around `v`. -/
@[expose] def lastSpoke : CutTree ι → ι
  | node _ p sp => (sp.getLast?.map Prod.fst).getD p

/-- Left (exit) face `f_L(v, p) = {Q s_last, Q v, Q p}`. -/
@[expose] noncomputable def exitFace (Q : ι → E3) (T : CutTree ι) : Finset E3 :=
  face3 Q T.lastSpoke T.root T.parent

/-- Exact unfolded position `U^{pre}(v)` of the root vertex upon first reaching `v` at `entryFace`. -/
@[expose] noncomputable def rootPos (Q : ι → E3) (φ : Finset E3 → E3 → E2) (T : CutTree ι) : E2 :=
  φ (T.entryFace Q) (Q T.root)

mutual
/-- Non-root rotation list `(U^{pre}(z), K_z)` for `z ∈ S_v \ {v}` in reverse CW postorder
so that `prodRot (rotListNoRoot T) = Φ_{c_r} ∘ ... ∘ Φ_{c_1}`. -/
@[expose] noncomputable def rotListNoRoot (Q : ι → E3) (φ : Finset E3 → E3 → E2) :
    CutTree ι → List (E2 × ℝ)
  | node _ _ sp => rotListSpokes Q φ sp

@[expose] noncomputable def rotListSpokes (Q : ι → E3) (φ : Finset E3 → E3 → E2) :
    List (ι × Option (CutTree ι)) → List (E2 × ℝ)
  | [] => []
  | (_, none) :: rest => rotListSpokes Q φ rest
  | (_, some child) :: rest =>
    rotListSpokes Q φ rest ++ (rotListNoRoot Q φ child ++ [(rootPos Q φ child, rootDefect Q child)])
end

/-- Full rotation list for `T` including the root `(U^{pre}(v), K_v)` on the right (applied first). -/
@[expose] noncomputable def rotListFull (Q : ι → E3) (φ : Finset E3 → E3 → E2) (T : CutTree ι) :
    List (E2 × ℝ) :=
  rotListNoRoot Q φ T ++ [(rootPos Q φ T, rootDefect Q T)]

/-- Validity of a `CutTree` with respect to face family `F` and development `φ`:
every fan triangle around every node in `T` lies in `F`, is non-degenerate, has distinct
adjacent faces across every spoke, every `none` spoke is hinged in `φ`, and every `some child`
spoke matches `(s_k, v)` with its entry/exit faces aligned with the fan! -/
def Valid (Q : ι → E3) (F : Finset (Finset E3)) (φ : Finset E3 → E3 → E2) : CutTree ι → Prop
  | node v p sp =>
    sp ≠ [] ∧
    0 < dist (Q p) (Q v) ∧
    (∀ s ∈ sp, 0 < dist (Q s.1) (Q v)) ∧
    ValidChain Q F φ v p p sp
where
  ValidChain (Q : ι → E3) (F : Finset (Finset E3)) (φ : Finset E3 → E3 → E2)
      (v p : ι) : ι → List (ι × Option (CutTree ι)) → Prop
    | s_prev, [] =>
      face3 Q s_prev v p ∈ F ∧
      0 < triHeight3D (Q s_prev) (Q v) (Q p)
    | s_prev, (s_cur, opt) :: rest =>
      let s_next := (rest.head?.map Prod.fst).getD p
      let f_prev := face3 Q s_prev v s_cur
      let f_cur := face3 Q s_cur v s_next
      f_prev ∈ F ∧
      f_cur ∈ F ∧
      f_prev ≠ f_cur ∧
      0 < triHeight3D (Q s_prev) (Q v) (Q s_cur) ∧
      0 < triHeight3D (Q s_cur) (Q v) (Q s_next) ∧
      (match opt with
       | none => φ f_prev (Q s_cur) = φ f_cur (Q s_cur) ∧ φ f_prev (Q v) = φ f_cur (Q v)
       | some child =>
         child.root = s_cur ∧
         child.parent = v ∧
         child.entryFace Q = f_prev ∧
         child.exitFace Q = f_cur ∧
         Valid Q F φ child) ∧
      ValidChain Q F φ v p s_cur rest

/-- Helper: for a valid `CutTree` whose `entryFace` equals `face3 Q s_prev v s_cur` with
`child.root = s_cur` and `child.parent = v`, its first spoke has 3D position `Q s_prev`. -/
private theorem valid_child_first_spoke {Q : ι → E3} {F : Finset (Finset E3)}
    {φ : Finset E3 → E3 → E2} {v s_prev s_cur : ι} {child : CutTree ι}
    (hLcur : 0 < dist (Q s_cur) (Q v))
    (hc_root : child.root = s_cur) (hc_par : child.parent = v)
    (hc_ent : child.entryFace Q = face3 Q s_prev v s_cur)
    (hc_val : child.Valid Q F φ) :
    Q ((child.spokesList.head?.map Prod.fst).getD child.parent) = Q s_prev := by
  cases child with
  | node cv cp csp =>
    dsimp only [root, parent] at hc_root hc_par
    subst hc_root; subst hc_par
    unfold Valid at hc_val
    cases csp with
    | nil => exact absurd rfl hc_val.1
    | cons chd ctl =>
      simp only [entryFace, spokesList, List.head?_cons, Option.map_some, Option.getD_some] at hc_ent ⊢
      have hmem : Q chd.1 ∈ face3 Q s_prev cp cv := by
        rw [← hc_ent]; simp [face3]
      simp only [face3, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2 | h3
      · exact h1
      · exfalso
        have hvc := hc_val.2.2.2
        unfold Valid.ValidChain at hvc
        have hhh := hvc.2.2.2.1
        unfold triHeight3D at hhh; dsimp only at hhh
        rw [h2] at hhh
        have hzero : ‖Q cp - Q cp‖ ^ 2 - (inner ℝ (Q cp - Q cp) (Q cv - Q cp) / dist (Q cp) (Q cv)) ^ 2 = 0 := by simp
        rw [hzero, Real.sqrt_zero] at hhh; exact lt_irrefl 0 hhh
      · exfalso
        have hvc := hc_val.2.2.2
        unfold Valid.ValidChain at hvc
        have hhh := hvc.2.2.2.1
        unfold triHeight3D at hhh; dsimp only at hhh
        rw [h3] at hhh
        have hzero : ‖Q cv - Q cp‖ ^ 2 - (inner ℝ (Q cv - Q cp) (Q cv - Q cp) / dist (Q cp) (Q cv)) ^ 2 = 0 := by
          rw [real_inner_self_eq_norm_sq, dist_comm, dist_eq_norm]
          have hn : ‖Q cv - Q cp‖ ≠ 0 := by rw [← dist_eq_norm]; exact hLcur.ne'
          field_simp [hn]; ring
        rw [hzero, Real.sqrt_zero] at hhh; exact lt_irrefl 0 hhh

/-- **THEOREM 1 (Exact Finite-Height Rotation-Product Identity for a Cut Subtree):**
For ANY valid cut subtree `T = node x p sp` in a non-overlapping development `φ`
(`IsDevelopment F φ`, `¬ Overlaps F φ`) that is positively oriented on `f_R = entryFace T`,
the actual unfolded placement `φ f_L` of `f_L = exitFace T` equals
`Φ_T = prodRot (rotListNoRoot T) ∘ rotAbout (U^{pre} x) K_x` applied to the adjacent-hinged
placement `f_L^{adj}` across `(x, p)`!

In particular, when `U^{pre} x = (0, 0)`, `rotAbout 0 K_x` fixes `0`, so `Φ_T(0)` depends
ONLY on `rotListNoRoot T` (`S_x \ {x}`) while `Φ_T.θ = K_x + ∑_{z ∈ S_x \ {x}} K_z`! -/
theorem cutTree_rotation_product {Q : ι → E3} {F : Finset (Finset E3)} {φ : Finset E3 → E3 → E2}
    (hdev : IsDevelopment F φ) (hno : ¬ Overlaps F φ)
    (T : CutTree ι) (hval : T.Valid Q F φ)
    (hpos : 0 < det2 (φ (T.entryFace Q) (Q T.parent))
                     (φ (T.entryFace Q) (Q T.root))
                     (φ (T.entryFace Q) (Q ((T.spokesList.head?.map Prod.fst).getD T.parent)))) :
    0 < det2 (φ (T.exitFace Q) (Q T.lastSpoke)) (φ (T.exitFace Q) (Q T.root)) (φ (T.exitFace Q) (Q T.parent)) ∧
    φ (T.exitFace Q) (Q T.root) = (prodRot (T.rotListFull Q φ)).apply (φ (T.entryFace Q) (Q T.root)) ∧
    φ (T.exitFace Q) (Q T.parent) = (prodRot (T.rotListFull Q φ)).apply (φ (T.entryFace Q) (Q T.parent)) ∧
    φ (T.exitFace Q) (Q T.lastSpoke) =
      (prodRot (T.rotListFull Q φ)).apply
        (placeThird2D (Q T.root) (Q T.parent) (Q T.lastSpoke)
          (φ (T.entryFace Q) (Q T.root)) (φ (T.entryFace Q) (Q T.parent))) := by
  -- Strong induction on `sizeOf T`!
  suffices hstrong : ∀ k : ℕ, ∀ T : CutTree ι, sizeOf T ≤ k →
      T.Valid Q F φ →
      0 < det2 (φ (T.entryFace Q) (Q T.parent))
               (φ (T.entryFace Q) (Q T.root))
               (φ (T.entryFace Q) (Q ((T.spokesList.head?.map Prod.fst).getD T.parent))) →
      0 < det2 (φ (T.exitFace Q) (Q T.lastSpoke)) (φ (T.exitFace Q) (Q T.root)) (φ (T.exitFace Q) (Q T.parent)) ∧
      φ (T.exitFace Q) (Q T.root) = (prodRot (T.rotListFull Q φ)).apply (φ (T.entryFace Q) (Q T.root)) ∧
      φ (T.exitFace Q) (Q T.parent) = (prodRot (T.rotListFull Q φ)).apply (φ (T.entryFace Q) (Q T.parent)) ∧
      φ (T.exitFace Q) (Q T.lastSpoke) =
        (prodRot (T.rotListFull Q φ)).apply
          (placeThird2D (Q T.root) (Q T.parent) (Q T.lastSpoke)
            (φ (T.entryFace Q) (Q T.root)) (φ (T.entryFace Q) (Q T.parent))) from
    hstrong (sizeOf T) T le_rfl hval hpos
  intro k
  induction k with
  | zero =>
    intro T hsz
    cases T with
    | node v p sp =>
      simp only [node.sizeOf_spec] at hsz
      omega
  | succ k ih_size =>
    intro T hsz hval hpos
    match T with
    | node v p sp =>
    unfold Valid at hval
    rcases hval with ⟨hsp_ne, hLp, hLsp, hchain⟩
    cases sp with
    | nil => exact absurd rfl hsp_ne
    | cons hd tl =>
      rcases hd with ⟨s₁, opt₁⟩
      set O := φ (face3 Q p v s₁) (Q v)
      set p₀ := φ (face3 Q p v s₁) (Q p)
      set p₁ := φ (face3 Q p v s₁) (Q s₁)
      have hf0_mem : face3 Q p v s₁ ∈ F := by
        unfold Valid.ValidChain at hchain; exact hchain.1
      have hdist_p0 : dist p₀ O = dist (Q p) (Q v) :=
        hdev _ hf0_mem (Q p) (by simp [face3]) (Q v) (by simp [face3])
      have hp1_eq : p₁ = placeThird2D (Q p) (Q v) (Q s₁) p₀ O :=
        eq_placeThird2D_of_dist_of_det2_pos hdist_p0 hLp
          (hdev _ hf0_mem (Q p) (by simp [face3]) (Q s₁) (by simp [face3]))
          (hdev _ hf0_mem (Q v) (by simp [face3]) (Q s₁) (by simp [face3]))
          (by simpa [entryFace, root, parent, spokesList] using hpos)
      -- General spoke-loop invariant along any suffix `rem` of spokes starting from `(s_cur, opt_cur) :: rem`
      -- where the face `f_prev = face3 Q s_prev v s_cur` already satisfies `U(f_prev) = Ψ ∘ F_prev`!
      have hloop : ∀ (rem : List (ι × Option (CutTree ι))) (s_prev s_cur : ι)
          (opt_cur : Option (CutTree ι)) (q_prev q_cur : E2) (Ψ : Rigid2D),
          (∀ s ∈ (s_cur, opt_cur) :: rem, ∀ c : CutTree ι, s.2 = some c →
            c.Valid Q F φ →
            0 < det2 (φ (c.entryFace Q) (Q c.parent))
                     (φ (c.entryFace Q) (Q c.root))
                     (φ (c.entryFace Q) (Q ((c.spokesList.head?.map Prod.fst).getD c.parent))) →
            let Φc := prodRot (c.rotListFull Q φ)
            let Oc := φ (c.entryFace Q) (Q c.root)
            let pc₀ := φ (c.entryFace Q) (Q c.parent)
            let wc_adj := placeThird2D (Q c.root) (Q c.parent) (Q c.lastSpoke) Oc pc₀
            0 < det2 (φ (c.exitFace Q) (Q c.lastSpoke)) (φ (c.exitFace Q) (Q c.root)) (φ (c.exitFace Q) (Q c.parent)) ∧
            φ (c.exitFace Q) (Q c.root) = Φc.apply Oc ∧
            φ (c.exitFace Q) (Q c.parent) = Φc.apply pc₀ ∧
            φ (c.exitFace Q) (Q c.lastSpoke) = Φc.apply wc_adj) →
          (∀ s ∈ (s_cur, opt_cur) :: rem, 0 < dist (Q s.1) (Q v)) →
          0 < dist (Q s_prev) (Q v) →
          dist q_prev O = dist (Q s_prev) (Q v) →
          q_cur = placeThird2D (Q s_prev) (Q v) (Q s_cur) q_prev O →
          Valid.ValidChain Q F φ v p s_prev ((s_cur, opt_cur) :: rem) →
          0 < det2 (φ (face3 Q s_prev v s_cur) (Q s_prev))
                   (φ (face3 Q s_prev v s_cur) (Q v))
                   (φ (face3 Q s_prev v s_cur) (Q s_cur)) →
          φ (face3 Q s_prev v s_cur) (Q v) = Ψ.apply O →
          φ (face3 Q s_prev v s_cur) (Q s_cur) = Ψ.apply q_cur →
          let s_last := ((s_cur, opt_cur) :: rem).getLast?.map Prod.fst |>.getD p
          let res := fanWalkRay (Q v) O (Q s_cur) q_cur (rem.map (fun s => Q s.1))
          let Φ_rem := (prodRot (rotListSpokes Q φ ((s_cur, opt_cur) :: rem))).comp Ψ
          res.1 = Q s_last ∧
          0 < det2 (φ (face3 Q s_last v p) (Q s_last))
                   (φ (face3 Q s_last v p) (Q v))
                   (φ (face3 Q s_last v p) (Q p)) ∧
          φ (face3 Q s_last v p) (Q v) = Φ_rem.apply O ∧
          φ (face3 Q s_last v p) (Q s_last) = Φ_rem.apply res.2 ∧
          φ (face3 Q s_last v p) (Q p) =
            Φ_rem.apply (placeThird2D (Q s_last) (Q v) (Q p) res.2 O) := by
        intro rem
        induction rem with
        | nil =>
          intro s_prev s_cur opt_cur q_prev q_cur Ψ hchild_ih hLrem hLs_prev hd_prev hq_cur hvc hdet_prev hφv hφcur
          unfold Valid.ValidChain at hvc
          simp only [List.head?_nil, Option.map_none, Option.getD_none] at hvc
          rcases hvc with ⟨hf_prev_mem, hf_cur_mem, hne_fc, hh_prev, hh_cur, hopt, hvc_nil⟩
          have hLcur : 0 < dist (Q s_cur) (Q v) := hLrem (s_cur, opt_cur) (List.mem_cons_self ..)
          have hd_cur : dist q_cur O = dist (Q s_cur) (Q v) := by
            rw [hq_cur]; exact placeThird2D_dist_right (Q s_prev) (Q v) (Q s_cur) q_prev O hd_prev hLs_prev
          cases opt_cur with
          | none =>
            rcases hopt with ⟨hhinge_cur, hhinge_v⟩
            have hdet_cyc : 0 < det2 (φ (face3 Q s_prev v s_cur) (Q v))
                (φ (face3 Q s_prev v s_cur) (Q s_cur))
                (φ (face3 Q s_prev v s_cur) (Q s_prev)) := by
              rw [det2_cyclic, det2_cyclic]; exact hdet_prev
            have hfg_eq1 : face3 Q s_prev v s_cur = {Q v, Q s_cur, Q s_prev} := by
              unfold face3; ext z; simp [or_left_comm, or_comm]
            have hfg_eq2 : face3 Q s_cur v p = {Q s_cur, Q v, Q p} := rfl
            have hh_step := hinge_unfold_unique hdev hno hf_prev_mem hf_cur_mem hne_fc
              hfg_eq1 hfg_eq2 hhinge_v hhinge_cur hLcur hh_cur hdet_cyc
            refine ⟨rfl, hh_step.1, ?_, ?_, ?_⟩
            · simp only [rotListSpokes, prodRot_nil, Rigid2D.id_comp, List.getLast?_singleton,
                Option.map_some, Option.getD_some]
              rw [← hhinge_v, hφv]
            · simp only [rotListSpokes, prodRot_nil, Rigid2D.id_comp, List.getLast?_singleton,
                Option.map_some, Option.getD_some, fanWalkRay, List.map_nil]
              rw [← hhinge_cur, hφcur]
            · simp only [rotListSpokes, prodRot_nil, Rigid2D.id_comp, List.getLast?_singleton,
                Option.map_some, Option.getD_some, fanWalkRay, List.map_nil]
              rw [hh_step.2, hφcur, hφv, ← rigid_placeThird2D]
          | some child =>
            rcases hopt with ⟨hc_root, hc_par, hc_ent, hc_ext, hc_val⟩
            have hsc1 := valid_child_first_spoke hLcur hc_root hc_par hc_ent hc_val
            have hdet_child : 0 < det2 (φ (child.entryFace Q) (Q child.parent))
                (φ (child.entryFace Q) (Q child.root))
                (φ (child.entryFace Q) (Q ((child.spokesList.head?.map Prod.fst).getD child.parent))) := by
              rw [hsc1, hc_ent, hc_par, hc_root]
              rw [det2_cyclic, det2_cyclic]; exact hdet_prev
            have hih := hchild_ih (s_cur, some child) (List.mem_cons_self ..) child rfl hc_val hdet_child
            have hclast : Q child.lastSpoke = Q p := by
              have hmem : Q child.lastSpoke ∈ face3 Q s_cur v p := by
                rw [← hc_ext]; simp [exitFace, face3]
              simp only [face3, Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h1 | h2 | h3
              · exfalso
                have hdetc := hih.1
                rw [hc_root, h1] at hdetc
                unfold det2 at hdetc; ring_nf at hdetc; linarith
              · exfalso
                have hdetc := hih.1
                rw [hc_par, h2] at hdetc
                unfold det2 at hdetc; ring_nf at hdetc; linarith
              · exact h3
            rcases hih with ⟨hdet_out, hφ_croot, hφ_cpar, hφ_clast⟩
            simp only [hc_ext, hc_ent, hc_root, hc_par, hclast] at hdet_out hφ_croot hφ_cpar hφ_clast
            refine ⟨rfl, ?_, ?_, ?_, ?_⟩
            · simp only [List.getLast?_singleton, Option.map_some, Option.getD_some]
              rw [det2_cyclic] at hdet_out; exact hdet_out
            · simp only [rotListSpokes, List.nil_append, List.getLast?_singleton,
                Option.map_some, Option.getD_some]
              change φ (face3 Q s_cur v p) (Q v) =
                ((prodRot (rotListFull Q φ child)).comp Ψ).apply O
              rw [Rigid2D.apply_comp, ← hφv]; exact hφ_cpar
            · simp only [rotListSpokes, List.nil_append, List.getLast?_singleton,
                Option.map_some, Option.getD_some, fanWalkRay, List.map_nil]
              change φ (face3 Q s_cur v p) (Q s_cur) =
                ((prodRot (rotListFull Q φ child)).comp Ψ).apply q_cur
              rw [Rigid2D.apply_comp, ← hφcur]; exact hφ_croot
            · simp only [rotListSpokes, List.nil_append, List.getLast?_singleton,
                Option.map_some, Option.getD_some, fanWalkRay, List.map_nil]
              change φ (face3 Q s_cur v p) (Q p) =
                ((prodRot (rotListFull Q φ child)).comp Ψ).apply (placeThird2D (Q s_cur) (Q v) (Q p) q_cur O)
              rw [Rigid2D.apply_comp, rigid_placeThird2D, ← hφcur, ← hφv]
              exact hφ_clast
        | cons nxt rem2 ih =>
          rcases nxt with ⟨s_next, opt_next⟩
          intro s_prev s_cur opt_cur q_prev q_cur Ψ hchild_ih hLrem hLs_prev hd_prev hq_cur hvc hdet_prev hφv hφcur
          unfold Valid.ValidChain at hvc
          simp only [List.head?_cons, Option.map_some, Option.getD_some] at hvc
          rcases hvc with ⟨hf_prev_mem, hf_cur_mem, hne_fc, hh_prev, hh_cur, hopt, hvc_next⟩
          have hLcur : 0 < dist (Q s_cur) (Q v) := hLrem (s_cur, opt_cur) (List.mem_cons_self ..)
          have hchild_ih2 : ∀ s ∈ (s_next, opt_next) :: rem2, ∀ c : CutTree ι, s.2 = some c →
              c.Valid Q F φ →
              0 < det2 (φ (c.entryFace Q) (Q c.parent))
                       (φ (c.entryFace Q) (Q c.root))
                       (φ (c.entryFace Q) (Q ((c.spokesList.head?.map Prod.fst).getD c.parent))) →
              let Φc := prodRot (c.rotListFull Q φ)
              let Oc := φ (c.entryFace Q) (Q c.root)
              let pc₀ := φ (c.entryFace Q) (Q c.parent)
              let wc_adj := placeThird2D (Q c.root) (Q c.parent) (Q c.lastSpoke) Oc pc₀
              0 < det2 (φ (c.exitFace Q) (Q c.lastSpoke)) (φ (c.exitFace Q) (Q c.root)) (φ (c.exitFace Q) (Q c.parent)) ∧
              φ (c.exitFace Q) (Q c.root) = Φc.apply Oc ∧
              φ (c.exitFace Q) (Q c.parent) = Φc.apply pc₀ ∧
              φ (c.exitFace Q) (Q c.lastSpoke) = Φc.apply wc_adj :=
            fun s hs => hchild_ih s (List.mem_cons_of_mem _ hs)
          have hLrem2 : ∀ s ∈ (s_next, opt_next) :: rem2, 0 < dist (Q s.1) (Q v) :=
            fun s hs => hLrem s (List.mem_cons_of_mem _ hs)
          have hd_cur : dist q_cur O = dist (Q s_cur) (Q v) := by
            rw [hq_cur]; exact placeThird2D_dist_right (Q s_prev) (Q v) (Q s_cur) q_prev O hd_prev hLs_prev
          set q_next := placeThird2D (Q s_cur) (Q v) (Q s_next) q_cur O
          cases opt_cur with
          | none =>
            rcases hopt with ⟨hhinge_cur, hhinge_v⟩
            have hdet_cyc : 0 < det2 (φ (face3 Q s_prev v s_cur) (Q v))
                (φ (face3 Q s_prev v s_cur) (Q s_cur))
                (φ (face3 Q s_prev v s_cur) (Q s_prev)) := by
              rw [det2_cyclic, det2_cyclic]; exact hdet_prev
            have hfg_eq1 : face3 Q s_prev v s_cur = {Q v, Q s_cur, Q s_prev} := by
              unfold face3; ext z; simp [or_left_comm, or_comm]
            have hfg_eq2 : face3 Q s_cur v s_next = {Q s_cur, Q v, Q s_next} := rfl
            have hh_step := hinge_unfold_unique hdev hno hf_prev_mem hf_cur_mem hne_fc
              hfg_eq1 hfg_eq2 hhinge_v hhinge_cur hLcur hh_cur hdet_cyc
            have hφv' : φ (face3 Q s_cur v s_next) (Q v) = Ψ.apply O := by
              rw [← hhinge_v, hφv]
            have hφnext' : φ (face3 Q s_cur v s_next) (Q s_next) = Ψ.apply q_next := by
              rw [hh_step.2, hφcur, hφv, ← rigid_placeThird2D]
            exact ih s_cur s_next opt_next q_cur q_next Ψ hchild_ih2 hLrem2 hLcur hd_cur rfl hvc_next
              hh_step.1 hφv' hφnext'
          | some child =>
            rcases hopt with ⟨hc_root, hc_par, hc_ent, hc_ext, hc_val⟩
            have hsc1 := valid_child_first_spoke hLcur hc_root hc_par hc_ent hc_val
            have hdet_child : 0 < det2 (φ (child.entryFace Q) (Q child.parent))
                (φ (child.entryFace Q) (Q child.root))
                (φ (child.entryFace Q) (Q ((child.spokesList.head?.map Prod.fst).getD child.parent))) := by
              rw [hsc1, hc_ent, hc_par, hc_root]
              rw [det2_cyclic, det2_cyclic]; exact hdet_prev
            have hih := hchild_ih (s_cur, some child) (List.mem_cons_self ..) child rfl hc_val hdet_child
            have hclast : Q child.lastSpoke = Q s_next := by
              have hmem : Q child.lastSpoke ∈ face3 Q s_cur v s_next := by
                rw [← hc_ext]; simp [exitFace, face3]
              simp only [face3, Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h1 | h2 | h3
              · exfalso
                have hdetc := hih.1
                rw [hc_root, h1] at hdetc
                unfold det2 at hdetc; ring_nf at hdetc; linarith
              · exfalso
                have hdetc := hih.1
                rw [hc_par, h2] at hdetc
                unfold det2 at hdetc; ring_nf at hdetc; linarith
              · exact h3
            rcases hih with ⟨hdet_out, hφ_croot, hφ_cpar, hφ_clast⟩
            simp only [hc_ext, hc_ent, hc_root, hc_par, hclast] at hdet_out hφ_croot hφ_cpar hφ_clast
            set Ψ' := (prodRot (rotListFull Q φ child)).comp Ψ
            have hdet_next : 0 < det2 (φ (face3 Q s_cur v s_next) (Q s_cur))
                (φ (face3 Q s_cur v s_next) (Q v))
                (φ (face3 Q s_cur v s_next) (Q s_next)) := by
              rw [det2_cyclic] at hdet_out; exact hdet_out
            have hφv' : φ (face3 Q s_cur v s_next) (Q v) = Ψ'.apply O := by
              dsimp only [Ψ']; rw [Rigid2D.apply_comp, ← hφv]; exact hφ_cpar
            have hφnext' : φ (face3 Q s_cur v s_next) (Q s_next) = Ψ'.apply q_next := by
              dsimp only [Ψ', q_next]
              rw [Rigid2D.apply_comp, rigid_placeThird2D, ← hφcur, ← hφv]; exact hφ_clast
            have hrec := ih s_cur s_next opt_next q_cur q_next Ψ' hchild_ih2 hLrem2 hLcur hd_cur rfl hvc_next
              hdet_next hφv' hφnext'
            have hcomp_eq : (prodRot (rotListSpokes Q φ ((s_next, opt_next) :: rem2))).comp Ψ' =
                (prodRot (rotListSpokes Q φ ((s_cur, some child) :: (s_next, opt_next) :: rem2))).comp Ψ := by
              have hsp_eq : rotListSpokes Q φ ((s_cur, some child) :: (s_next, opt_next) :: rem2) =
                  rotListSpokes Q φ ((s_next, opt_next) :: rem2) ++ rotListFull Q φ child := rfl
              rw [hsp_eq, prodRot_append, Rigid2D.comp_assoc]
            simpa [hcomp_eq, fanWalkRay, q_next] using hrec
      have hchild_top : ∀ s ∈ (s₁, opt₁) :: tl, ∀ c : CutTree ι, s.2 = some c →
          c.Valid Q F φ →
          0 < det2 (φ (c.entryFace Q) (Q c.parent))
                   (φ (c.entryFace Q) (Q c.root))
                   (φ (c.entryFace Q) (Q ((c.spokesList.head?.map Prod.fst).getD c.parent))) →
          let Φc := prodRot (c.rotListFull Q φ)
          let Oc := φ (c.entryFace Q) (Q c.root)
          let pc₀ := φ (c.entryFace Q) (Q c.parent)
          let wc_adj := placeThird2D (Q c.root) (Q c.parent) (Q c.lastSpoke) Oc pc₀
          0 < det2 (φ (c.exitFace Q) (Q c.lastSpoke)) (φ (c.exitFace Q) (Q c.root)) (φ (c.exitFace Q) (Q c.parent)) ∧
          φ (c.exitFace Q) (Q c.root) = Φc.apply Oc ∧
          φ (c.exitFace Q) (Q c.parent) = Φc.apply pc₀ ∧
          φ (c.exitFace Q) (Q c.lastSpoke) = Φc.apply wc_adj := by
        intro s hs c hsc
        have hlt : sizeOf c < sizeOf (node v p ((s₁, opt₁) :: tl)) := by
          have h1 : sizeOf s < sizeOf ((s₁, opt₁) :: tl) := List.sizeOf_lt_of_mem hs
          have h2 : sizeOf c < sizeOf s := by
            rcases s with ⟨sv, so⟩
            dsimp only at hsc
            subst hsc
            simp only [Prod.mk.sizeOf_spec, Option.some.sizeOf_spec]
            omega
          simp only [node.sizeOf_spec]
          omega
        exact ih_size c (by omega)
      have hres := hloop tl p s₁ opt₁ p₀ p₁ Rigid2D.id hchild_top hLsp hLp hdist_p0 hp1_eq hchain
        (by simpa [entryFace, root, parent, spokesList] using hpos)
        (by simp [O]) (by simp [p₁])
      set rest3 := ((s₁, opt₁) :: tl).map (fun s => Q s.1)
      have hrest3_pos : ∀ s ∈ rest3, 0 < dist s (Q v) := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨a, ha, rfl⟩
        exact hLsp a ha
      have hclose := fanWalkRay_closed_eq_rotAbout (Q v) (Q p) O p₀ rest3 hLp hrest3_pos hdist_p0
      have hwalk_eq : fanWalkRay (Q v) O (Q p) p₀ rest3 =
          fanWalkRay (Q v) O (Q s₁) p₁ (tl.map (fun s => Q s.1)) := by
        simp [rest3, fanWalkRay, hp1_eq]
      have hwalk_fst : (fanWalkRay (Q v) O (Q s₁) p₁ (tl.map (fun s => Q s.1))).1 =
          Q (lastSpoke (node v p ((s₁, opt₁) :: tl))) := hres.1
      have hh_close : 0 < triHeight3D (Q (lastSpoke (node v p ((s₁, opt₁) :: tl)))) (Q v) (Q p) := by
        clear hres hclose hwalk_eq hwalk_fst
        have hvc_end : ∀ (l : List (ι × Option (CutTree ι))) (sprev : ι),
            Valid.ValidChain Q F φ v p sprev l →
            0 < triHeight3D (Q ((l.getLast?.map Prod.fst).getD sprev)) (Q v) (Q p) := by
          intro l; induction l with
          | nil =>
            intro sprev hv
            unfold Valid.ValidChain at hv
            simpa using hv.2
          | cons a t ihl =>
            intro sprev hv
            unfold Valid.ValidChain at hv
            have ht := ihl a.1 hv.2.2.2.2.2.2
            cases t with
            | nil => simpa using ht
            | cons b t' =>
              have hne : b :: t' ≠ [] := List.cons_ne_nil b t'
              have hgl : (a :: b :: t').getLast? = (b :: t').getLast? := rfl
              rw [hgl, List.getLast?_eq_some_getLast hne]
              rw [List.getLast?_eq_some_getLast hne] at ht
              simpa using ht
        have := hvc_end ((s₁, opt₁) :: tl) p hchain
        cases tl with
        | nil => simpa [lastSpoke] using this
        | cons b t' => simpa [lastSpoke] using this
      rcases hres with ⟨hres1, hdet_last, hφv_last, hφsl_last, hφp_last⟩
      have hwalk_eq_res : (fanWalkRay (Q v) O (Q p) p₀ rest3).1 = Q (lastSpoke (node v p ((s₁, opt₁) :: tl))) := by
        rw [hwalk_eq]; exact hwalk_fst
      have hwalk_eq_snd : (fanWalkRay (Q v) O (Q p) p₀ rest3).2 =
          (fanWalkRay (Q v) O (Q s₁) p₁ (tl.map (fun s => Q s.1))).2 := by
        rw [hwalk_eq]
      set Φ_no := prodRot (rotListNoRoot Q φ (node v p ((s₁, opt₁) :: tl)))
      set K := rootDefect Q (node v p ((s₁, opt₁) :: tl))
      have hK_eq : K = 2 * Real.pi - fanAngleSum (Q v) (Q p) (rest3 ++ [Q p]) := rfl
      have hΦ_full : prodRot (rotListFull Q φ (node v p ((s₁, opt₁) :: tl))) =
          Φ_no.comp (Rigid2D.rotAbout O K) := by
        simp [rotListFull, prodRot_append, prodRot_cons, Rigid2D.comp_id, Φ_no, rootPos, entryFace, root, K, O]
      dsimp only [entryFace, exitFace, root, parent]
      rw [hΦ_full]
      refine ⟨hdet_last, ?_, ?_, ?_⟩
      · change φ (face3 Q (lastSpoke (node v p ((s₁, opt₁) :: tl))) v p) (Q v) =
          (Φ_no.comp (Rigid2D.rotAbout O K)).apply O
        rw [Rigid2D.apply_comp, Rigid2D.apply_rotAbout_center]
        simpa [lastSpoke, Φ_no, rotListNoRoot] using hφv_last
      · change φ (face3 Q (lastSpoke (node v p ((s₁, opt₁) :: tl))) v p) (Q p) =
          (Φ_no.comp (Rigid2D.rotAbout O K)).apply p₀
        rw [Rigid2D.apply_comp, hK_eq]
        have hpcl := hclose.1
        rw [hwalk_eq_res, hwalk_eq_snd] at hpcl
        rw [← hpcl]
        simpa [lastSpoke, Φ_no, rotListNoRoot] using hφp_last
      · change φ (face3 Q (lastSpoke (node v p ((s₁, opt₁) :: tl))) v p) (Q (lastSpoke (node v p ((s₁, opt₁) :: tl)))) =
          (Φ_no.comp (Rigid2D.rotAbout O K)).apply (placeThird2D (Q v) (Q p) (Q (lastSpoke (node v p ((s₁, opt₁) :: tl)))) O p₀)
        rw [Rigid2D.apply_comp, hK_eq]
        have hlast_eq := hclose.2 (by rw [hwalk_eq_res]; exact hh_close)
        rw [hwalk_eq_res, hwalk_eq_snd] at hlast_eq
        rw [← hlast_eq]
        simpa [lastSpoke, Φ_no, rotListNoRoot] using hφsl_last

end CutTree

/-! ## Part 3: Uncut Hinge-Chain Propagation (`hinge_chain_unique`, Bonus for `ext_edge`) -/

/-- A step across a shared edge `(u, v)` from face `(u, v, w)` to adjacent face `(v, u, w')`. -/
structure HingeStep (ι : Type*) where
  u : ι
  v : ι
  w : ι
  w' : ι

/-- Propagate a 2D face placement across a single hinged edge `(u, v)` from `f = {u, v, w}`
to `g = {v, u, w'}`: if `U(f) = Φ ∘ V(f)`, then `U(g) = Φ ∘ V(g)` where `V(g)` is placed
via `placeThird2D`! -/
theorem hinge_step_rigid_propagate
    {F : Finset (Finset E3)} {φ : Finset E3 → E3 → E2}
    (hdev : IsDevelopment F φ) (hno : ¬ Overlaps F φ)
    {u v w w' : E3}
    (hf : ({u, v, w} : Finset E3) ∈ F) (hg : ({v, u, w'} : Finset E3) ∈ F)
    (hfg : ({u, v, w} : Finset E3) ≠ {v, u, w'})
    (hu : φ {u, v, w} u = φ {v, u, w'} u) (hv : φ {u, v, w} v = φ {v, u, w'} v)
    (hL : 0 < dist v u) (hh' : 0 < triHeight3D v u w')
    (Φ : Rigid2D) {pu pv pw : E2}
    (hdet_base : 0 < det2 pu pv pw)
    (hφu : φ {u, v, w} u = Φ.apply pu) (hφv : φ {u, v, w} v = Φ.apply pv)
    (hφw : φ {u, v, w} w = Φ.apply pw) :
    let pw' := placeThird2D v u w' pv pu
    0 < det2 (φ {v, u, w'} v) (φ {v, u, w'} u) (φ {v, u, w'} w') ∧
    φ {v, u, w'} v = Φ.apply pv ∧
    φ {v, u, w'} u = Φ.apply pu ∧
    φ {v, u, w'} w' = Φ.apply pw' := by
  have hdet_f : 0 < det2 (φ {u, v, w} u) (φ {u, v, w} v) (φ {u, v, w} w) := by
    rw [hφu, hφv, hφw, Φ.det2_apply]; exact hdet_base
  have hstep := hinge_unfold_unique hdev hno hf hg hfg rfl rfl hu hv hL hh' hdet_f
  refine ⟨hstep.1, by rw [← hv, hφv], by rw [← hu, hφu], ?_⟩
  rw [hstep.2, hφv, hφu, ← rigid_placeThird2D]

/-! ## Part 4: Zero-Winding Local Holonomy Along a Dual Path (Lemma 2) -/

/-- A dual step between two positively oriented faces `(f, g)` sharing edge `(a, b)` that is
hinged in `φ`, together with the relative rotation angle `δθ` contributed when crossing `(a, b)`
in the reference unfolding `U₀` (`δθ = 0` if `(a, b)` is uncut in `U₀`, or `|δθ| ≤ θ₀` if
`(a, b)` is a cut edge of `U₀` with subtree defect sum `θ₀`). -/
structure DualHolonomyStep (φ U₀ : Finset E3 → E3 → E2) where
  f : Finset E3
  g : Finset E3
  a : E3
  b : E3
  δθ : ℝ
  hab : a ≠ b
  ha_f : a ∈ f
  hb_f : b ∈ f
  ha_g : a ∈ g
  hb_g : b ∈ g
  hφ_a : φ f a = φ g a
  hφ_b : φ f b = φ g b
  /-- Across `(a, b)`, `U₀ g` differs from the adjacent-hinged placement to `U₀ f` by a rotation
  of angle `δθ` (zero if `(a, b)` is hinged in `U₀`, or `± ∑_{w ∈ S_u^{(0)}} K_w` by Theorem 1
  if `(a, b)` is a cut edge of `U₀`!). -/
  hU₀_rel : ∃ Ψ : Rigid2D, Ψ.θ = δθ ∧
    U₀ g a = Ψ.apply (U₀ f a) ∧ U₀ g b = Ψ.apply (U₀ f b)

/-- **Elementary Dual-Path Holonomy Bound (Zero-Winding Local Holonomy Lemma):**
Along ANY chain of hinged dual steps `steps` starting from anchor face `f₀` (where `φ f₀ = U₀ f₀`),
if `D_k` is the orientation-preserving `Rigid2D` relating `U₀(f_k)` to `φ(f_k)`, then there
exists a lifted real rotation angle `ω : ℝ` such that:
1. `rot2 (D_final.θ) = rot2 ω` (so `‖(I - rot2 D_final.θ) v‖ = 2 |sin(ω / 2)| ‖v‖`),
2. `|ω| ≤ (steps.map fun s => |s.δθ|).sum`!

In particular, when `steps` is a simple path in `T*` crossing only edges in `E_allowed`
(e.g., `e ≠ (x, p)` with an endpoint in `barS`), each edge `e` of `f0_paths[w]` is crossed at
most once, giving `|ω| ≤ ∑_{w ∈ I} (count of edges in f0_paths[w] ∩ E_allowed) * K_w = Ω_loc`! -/
theorem holonomy_along_dual_path
    {φ U₀ : Finset E3 → E3 → E2}
    (steps : List (DualHolonomyStep φ U₀))
    (hpos : ∀ s ∈ steps, U₀ s.f s.a ≠ U₀ s.f s.b ∧ U₀ s.g s.a ≠ U₀ s.g s.b)
    (D_list : List Rigid2D)
    (hlen : D_list.length = steps.length + 1)
    (hD0 : (D_list.get ⟨0, by omega⟩).θ = 0)
    (hD_eq : ∀ i (hi : i < steps.length),
      let s := steps.get ⟨i, hi⟩
      let Di := D_list.get ⟨i, by omega⟩
      let Di1 := D_list.get ⟨i + 1, by omega⟩
      φ s.f s.a = Di.apply (U₀ s.f s.a) ∧ φ s.f s.b = Di.apply (U₀ s.f s.b) ∧
      φ s.g s.a = Di1.apply (U₀ s.g s.a) ∧ φ s.g s.b = Di1.apply (U₀ s.g s.b)) :
    ∃ ω : ℝ,
      (∀ v : E2, rot2 (D_list.get ⟨steps.length, by omega⟩).θ v = rot2 ω v) ∧
      |ω| ≤ (steps.map fun s => |s.δθ|).sum := by
  -- Induct on prefix index `k ≤ steps.length`!
  suffices hpref : ∀ k (hk : k ≤ steps.length),
      ∃ ω : ℝ,
        (∀ v : E2, rot2 (D_list.get ⟨k, by omega⟩).θ v = rot2 ω v) ∧
        |ω| ≤ ((steps.take k).map fun s => |s.δθ|).sum by
    simpa [List.take_length] using hpref steps.length le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨0, fun v => by rw [hD0], by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨ω, hrot_k, hω_le⟩ := ih (by omega)
    set s := steps.get ⟨k, by omega⟩
    set Dk := D_list.get ⟨k, by omega⟩
    set Dk1 := D_list.get ⟨k + 1, by omega⟩
    have hs_mem : s ∈ steps := List.get_mem steps ⟨k, by omega⟩
    have hD_k := hD_eq k (by omega)
    rcases s.hU₀_rel with ⟨Ψ, hΨθ, hΨa, hΨb⟩
    -- Dk1 ∘ Ψ and Dk agree on the two distinct points U₀ s.f s.a and U₀ s.f s.b!
    have hagree_a : (Dk1.comp Ψ).apply (U₀ s.f s.a) = Dk.apply (U₀ s.f s.a) := by
      rw [Rigid2D.apply_comp, ← hΨa, ← hD_k.2.2.1, ← s.hφ_a, hD_k.1]
    have hagree_b : (Dk1.comp Ψ).apply (U₀ s.f s.b) = Dk.apply (U₀ s.f s.b) := by
      rw [Rigid2D.apply_comp, ← hΨb, ← hD_k.2.2.2, ← s.hφ_b, hD_k.2.1]
    have hne_ab : U₀ s.f s.a ≠ U₀ s.f s.b := (hpos s hs_mem).1
    have hfull := rigid_eq_of_apply_eq_two hne_ab hagree_a hagree_b
    -- Therefore rot2 (Dk1.θ + s.δθ) = rot2 Dk.θ = rot2 ω, hence rot2 Dk1.θ = rot2 (ω - s.δθ)!
    have hrot_step : ∀ v : E2, rot2 Dk1.θ v = rot2 (ω - s.δθ) v := by
      intro v
      have hsub_eq : (Dk1.comp Ψ).apply v - (Dk1.comp Ψ).apply 0 = Dk.apply v - Dk.apply 0 := by
        rw [hfull v, hfull 0]
      simp only [Rigid2D.apply_sub, sub_zero] at hsub_eq
      change rot2 (Dk1.θ + Ψ.θ) v = rot2 Dk.θ v at hsub_eq
      rw [hΨθ, hrot_k] at hsub_eq
      have hback : rot2 (-s.δθ) (rot2 (Dk1.θ + s.δθ) v) = rot2 (-s.δθ) (rot2 ω v) :=
        congrArg (rot2 (-s.δθ)) hsub_eq
      rw [← rot2_add, ← rot2_add] at hback
      have h1 : -s.δθ + (Dk1.θ + s.δθ) = Dk1.θ := by ring
      have h2 : -s.δθ + ω = ω - s.δθ := by ring
      rwa [h1, h2] at hback
    refine ⟨ω - s.δθ, hrot_step, ?_⟩
    have htake : steps.take (k + 1) = steps.take k ++ [s] := by
      rw [List.take_succ_eq_append_getElem (by omega)]
      rfl
    rw [htake, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    calc |ω - s.δθ| ≤ |ω| + |s.δθ| := abs_sub ω s.δθ
      _ ≤ ((steps.take k).map fun st => |st.δθ|).sum + |s.δθ| := add_le_add hω_le le_rfl

/-- **Right-Bank Edge-Step Drift Lemma:**
If `U(f)` and `U₀(f)` differ by a `Rigid2D` `D` with `rot2 D.θ = rot2 ω` and `|ω| ≤ Ω ≤ π`,
then for any two vertices `a, b ∈ f` with `dist (U₀ f a) (U₀ f b) = dist3`:
`‖(U f b - U f a) - (U₀ f b - U₀ f a)‖ ≤ 2 * Real.sin (Ω / 2) * dist3`! -/
theorem edge_vector_drift_le
    {u_a u_b u0_a u0_b : E2} {D : Rigid2D} {ω Ω d3 : ℝ}
    (ha : u_a = D.apply u0_a) (hb : u_b = D.apply u0_b)
    (hrot : ∀ v : E2, rot2 D.θ v = rot2 ω v)
    (hω : |ω| ≤ Ω) (hΩ_pi : Ω ≤ Real.pi)
    (hd : ‖u0_b - u0_a‖ ≤ d3) :
    ‖(u_b - u_a) - (u0_b - u0_a)‖ ≤ 2 * Real.sin (Ω / 2) * d3 := by
  have hsub : u_b - u_a = rot2 ω (u0_b - u0_a) := by
    rw [ha, hb, D.apply_sub, hrot]
  rw [hsub, norm_rot2_sub]
  have hsin_abs : |Real.sin (ω / 2)| = Real.sin (|ω| / 2) := by
    rcases le_total 0 ω with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonneg h0]))]
    · have hneg : |ω| = -ω := abs_of_nonpos h0
      have h1 : Real.sin (ω / 2) = -Real.sin (|ω| / 2) := by
        rw [hneg, neg_div, Real.sin_neg, neg_neg]
      rw [h1, abs_neg, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [abs_nonneg ω]) (by linarith))]
  rw [hsin_abs]
  have hsin_mono : Real.sin (|ω| / 2) ≤ Real.sin (Ω / 2) :=
    Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [abs_nonneg ω, Real.pi_pos], by linarith⟩
      ⟨by linarith [abs_nonneg ω, Real.pi_pos], by linarith⟩
      (by linarith)
  have hsin_nonneg : 0 ≤ Real.sin (Ω / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [abs_nonneg ω]) (by linarith [Real.pi_pos])
  have h1 : 2 * Real.sin (|ω| / 2) * ‖u0_b - u0_a‖ ≤ 2 * Real.sin (Ω / 2) * ‖u0_b - u0_a‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have h2 : 2 * Real.sin (Ω / 2) * ‖u0_b - u0_a‖ ≤ 2 * Real.sin (Ω / 2) * d3 :=
    mul_le_mul_of_nonneg_left hd (by positivity)
  exact le_trans h1 h2

/-- **Right-Bank Vertex-Drift Bound (Lemma 2):**
If along the right bank of `S_x \ {x}`, every vertex `z ∈ S` satisfies
`‖u z - u0 z‖ ≤ B + (2 * Θ_S) * M_max` (where `B = e_edge + e_d0 + e_jump`, `0 ≤ 2 * Θ_S < 1`,
and `‖u0 z - q0 z‖ ≤ δ0 z`), then for every `z ∈ S`:
`‖u z - q0 z‖ ≤ B / (1 - 2 * Θ_S) + δ0 z`! -/
theorem right_bank_drift_bound {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (u u0 q0 : ι → E2) (δ0 : ι → ℝ) (B Θ_S : ℝ)
    (hΘ0 : 0 ≤ Θ_S) (hΘ1 : 2 * Θ_S < 1)
    (hδ0 : ∀ z ∈ S, ‖u0 z - q0 z‖ ≤ δ0 z)
    (hstep : ∀ z ∈ S, ∃ w ∈ S, ‖u z - u0 z‖ ≤ B + (2 * Θ_S) * ‖u w - u0 w‖) :
    ∀ z ∈ S, ‖u z - q0 z‖ ≤ B / (1 - 2 * Θ_S) + δ0 z := by
  have hrb := scalar_contraction_le S (fun z => ‖u z - u0 z‖) B (2 * Θ_S) (by linarith) hΘ1 hstep
  intro z hz
  have htri : ‖u z - q0 z‖ ≤ ‖u z - u0 z‖ + ‖u0 z - q0 z‖ := by
    have heq : u z - q0 z = (u z - u0 z) + (u0 z - q0 z) := by abel
    rw [heq]; exact norm_add_le _ _
  linarith [hrb z hz, hδ0 z hz]

/-! ## Part 5: Pure-Kernel `Ival P`-Certified Overlap Bridges -/

/-- Pure-kernel check for Criterion 1 (Direct Edge Point Witness) in `Ival P`.
Given interval enclosures of `L, aR, hR, aL, hL, θ, dx, dp`, `π`, and exact witness `(t0, s0)`
with `0 ≤ t0, 0 ≤ s0, t0 + s0 ≤ 1`, checks all three strict half-plane inequalities of `fR`. -/
@[expose] def checkEdgeWitnessIval {P : ℕ} (m : ℕ) (piI : Ival P)
    (L_I aR_I hR_I aL_I hL_I th_I dx_I dp_I t0_I s0_I : Ival P) : Bool :=
  let cos_th := th_I.cosOnZeroPi m
  let sin_th := th_I.sinOnHalfPi m
  let u := (t0_I.mul L_I).add (s0_I.mul aL_I)
  let v := s0_I.mul hL_I
  let x0 := dx_I.add ((u.mul cos_th).sub (v.mul sin_th))
  let y0 := (dp_I.neg).add ((u.mul sin_th).add (v.mul cos_th))
  let s1 := (hR_I.mul x0).add (aR_I.mul y0)
  let s2 := (hR_I.mul (L_I.sub x0)).add ((L_I.sub aR_I).mul y0)
  decide (0 < L_I.lo ∧ 0 < hR_I.lo ∧ 0 < hL_I.lo ∧
    0 ≤ th_I.lo ∧ 2 * th_I.hi ≤ piI.lo ∧ th_I.hi ≤ piI.lo ∧
    0 ≤ t0_I.lo ∧ 0 ≤ s0_I.lo ∧ (t0_I.add s0_I).hi ≤ pow2 P ∧
    y0.hi < 0 ∧ 0 < s1.lo ∧ 0 < s2.lo)

/-- **Soundness of `checkEdgeWitnessIval`:**
A `decide +kernel` check of `checkEdgeWitnessIval` directly proves **`Overlaps F φ`**! -/
theorem overlaps_of_ival_edge_witness {P : ℕ} (m : ℕ)
    {F : Finset (Finset E3)} {φ : Finset E3 → E3 → E2}
    {fR fL : Finset E3} {p x wR wL : E3}
    (hfR : fR ∈ F) (hfL : fL ∈ F) (hne : fR ≠ fL)
    (hfR_eq : fR = {p, x, wR}) (hfL_eq : fL = {x, p, wL})
    {L aR hR aL hL θ dx dp t₀ s₀ : ℝ}
    (hpR : φ fR p = mkE2 L 0) (hxR : φ fR x = mkE2 0 0) (hwR : φ fR wR = mkE2 aR (-hR))
    (Φ : Rigid2D) (hθ : Φ.θ = θ) (hdx : Φ.t 0 = dx) (hdp : Φ.t 1 = -dp)
    (hxL : φ fL x = Φ.apply (mkE2 0 0)) (hpL : φ fL p = Φ.apply (mkE2 L 0))
    (hwL : φ fL wL = Φ.apply (mkE2 aL hL))
    {piI L_I aR_I hR_I aL_I hL_I th_I dx_I dp_I t0_I s0_I : Ival P}
    (hpi : Mem P Real.pi piI)
    (hL_m : Mem P L L_I) (haR_m : Mem P aR aR_I) (hhR_m : Mem P hR hR_I)
    (haL_m : Mem P aL aL_I) (hhL_m : Mem P hL hL_I)
    (hth_m : Mem P θ th_I) (hdx_m : Mem P dx dx_I) (hdp_m : Mem P dp dp_I)
    (ht0_m : Mem P t₀ t0_I) (hs0_m : Mem P s₀ s0_I)
    (hc : checkEdgeWitnessIval m piI L_I aR_I hR_I aL_I hL_I th_I dx_I dp_I t0_I s0_I = true) :
    Overlaps F φ := by
  unfold checkEdgeWitnessIval at hc
  dsimp only at hc
  simp only [decide_eq_true_eq] at hc
  rcases hc with ⟨hL0, hhR0, hhL0, hth0, hth_half, hth_pi, ht00, hs00, hts1, hy_neg, hs1_pos, hs2_pos⟩
  have hth_le : th_I.lo ≤ th_I.hi := hth_m.lo_le_hi
  have hpi_nonneg : 0 ≤ piI.lo := by omega
  have hcos_m : Mem P (Real.cos θ) (th_I.cosOnZeroPi m) := hth_m.cosOnZeroPi m hpi hth0 hth_pi
  have hsin_m : Mem P (Real.sin θ) (th_I.sinOnHalfPi m) :=
    hth_m.sinOnHalfPi m hpi (by omega) hth_half
  have hu_m := (ht0_m.mul hL_m).add (hs0_m.mul haL_m)
  have hv_m := hs0_m.mul hhL_m
  have hx0_m := hdx_m.add ((hu_m.mul hcos_m).sub (hv_m.mul hsin_m))
  have hy0_m := (hdp_m.neg).add ((hu_m.mul hsin_m).add (hv_m.mul hcos_m))
  have hs1_m := (hhR_m.mul hx0_m).add (haR_m.mul hy0_m)
  have hs2_m := (hhR_m.mul (hL_m.sub hx0_m)).add ((hL_m.sub haR_m).mul hy0_m)
  have hts_le : t₀ + s₀ ≤ 1 := by
    have hsum := ht0_m.add hs0_m
    have h1 := mem_one P
    exact hsum.le_of_hi_le_lo h1 hts1
  have hy_val : -dp + (t₀ * L + s₀ * aL) * Real.sin θ + s₀ * hL * Real.cos θ < 0 := by
    have := hy0_m.neg_of_hi_neg hy_neg; linarith
  have hs1_val : 0 < hR * (dx + (t₀ * L + s₀ * aL) * Real.cos θ - s₀ * hL * Real.sin θ) +
      aR * (-dp + (t₀ * L + s₀ * aL) * Real.sin θ + s₀ * hL * Real.cos θ) := by
    have := hs1_m.pos_of_lo_pos hs1_pos; linarith
  have hs2_val : 0 < hR * (L - (dx + (t₀ * L + s₀ * aL) * Real.cos θ - s₀ * hL * Real.sin θ)) +
      (L - aR) * (-dp + (t₀ * L + s₀ * aL) * Real.sin θ + s₀ * hL * Real.cos θ) := by
    have := hs2_m.pos_of_lo_pos hs2_pos; linarith
  exact overlaps_of_edge_point_witness hfR hfL hne hfR_eq hfL_eq
    (hL_m.pos_of_lo_pos hL0) (hhR_m.pos_of_lo_pos hhR0) (hhL_m.pos_of_lo_pos hhL0)
    hpR hxR hwR Φ hθ hdx hdp hxL hpL hwL
    (ht0_m.nonneg_of_lo_nonneg ht00) (hs0_m.nonneg_of_lo_nonneg hs00) hts_le
    hy_val hs1_val hs2_val

/-- Pure-kernel check for Criterion 2 (Correlated Base-Edge Crossing Lemma) in `Ival P`.
Supports correlated interval enclosures `xstar_I` of `dx + dp * cot θ`! -/
@[expose] def checkBaseCrossingIval {P : ℕ} (m : ℕ) (piI : Ival P)
    (L_I hR_I hL_I th_I dp_I xstar_I : Ival P) : Bool :=
  let sin_th := th_I.sinOnHalfPi m
  let u_hi := dp_I.div sin_th
  decide (0 < L_I.lo ∧ 0 < hR_I.lo ∧ 0 < hL_I.lo ∧
    0 < th_I.lo ∧ 2 * th_I.hi < piI.lo ∧
    0 < dp_I.lo ∧ 0 < sin_th.lo ∧
    u_hi.hi < L_I.lo ∧ 0 < xstar_I.lo ∧ xstar_I.hi < L_I.lo)

/-- **Soundness of `checkBaseCrossingIval`:**
Certifies Correlated Base-Edge Crossing in `Ival P`, directly proving **`Overlaps F φ`**! -/
theorem overlaps_of_ival_base_crossing {P : ℕ} (m : ℕ)
    {F : Finset (Finset E3)} {φ : Finset E3 → E3 → E2}
    {fR fL : Finset E3} {p x wR wL : E3}
    (hfR : fR ∈ F) (hfL : fL ∈ F) (hne : fR ≠ fL)
    (hfR_eq : fR = {p, x, wR}) (hfL_eq : fL = {x, p, wL})
    {L aR hR aL hL θ dx dp : ℝ}
    (hpR : φ fR p = mkE2 L 0) (hxR : φ fR x = mkE2 0 0) (hwR : φ fR wR = mkE2 aR (-hR))
    (Φ : Rigid2D) (hθ : Φ.θ = θ) (hdx : Φ.t 0 = dx) (hdp : Φ.t 1 = -dp)
    (hxL : φ fL x = Φ.apply (mkE2 0 0)) (hpL : φ fL p = Φ.apply (mkE2 L 0))
    (hwL : φ fL wL = Φ.apply (mkE2 aL hL))
    {piI L_I hR_I hL_I th_I dp_I xstar_I : Ival P}
    (hpi : Mem P Real.pi piI)
    (hL_m : Mem P L L_I) (hhR_m : Mem P hR hR_I) (hhL_m : Mem P hL hL_I)
    (hth_m : Mem P θ th_I) (hdp_m : Mem P dp dp_I)
    (hxstar_m : Mem P (dx + dp * (Real.cos θ / Real.sin θ)) xstar_I)
    (hc : checkBaseCrossingIval m piI L_I hR_I hL_I th_I dp_I xstar_I = true) :
    Overlaps F φ := by
  unfold checkBaseCrossingIval at hc
  dsimp only at hc
  simp only [decide_eq_true_eq] at hc
  rcases hc with ⟨hL0, hhR0, hhL0, hth0, hth_half, hdp0, hsin0, hu_lt, hxs_lo, hxs_hi⟩
  have hle : th_I.lo ≤ th_I.hi := hth_m.lo_le_hi
  have hpi_pos : 0 < piI.lo := by omega
  have hsin_m : Mem P (Real.sin θ) (th_I.sinOnHalfPi m) :=
    hth_m.sinOnHalfPi m hpi (by omega) (by omega)
  have hu_m : Mem P (dp / Real.sin θ) (dp_I.div (th_I.sinOnHalfPi m)) :=
    hdp_m.div hsin_m (Or.inl hsin0)
  have hθ_lt_halfpi : θ < Real.pi / 2 := by
    have hpos := scale_pos P
    have h1 : (2 * th_I.hi : ℝ) < (piI.lo : ℝ) := by exact_mod_cast hth_half
    have h2 : 2 * ((th_I.hi : ℝ) / (2 : ℝ) ^ P) < (piI.lo : ℝ) / (2 : ℝ) ^ P := by
      have hdiv := div_lt_div_of_pos_right h1 hpos
      linarith [show (2 * (th_I.hi : ℝ)) / (2 : ℝ) ^ P = 2 * ((th_I.hi : ℝ) / (2 : ℝ) ^ P) by ring]
    linarith [hth_m.2, hpi.1]
  exact overlaps_of_base_edge_crossing hfR hfL hne hfR_eq hfL_eq
    (hL_m.pos_of_lo_pos hL0) (hhR_m.pos_of_lo_pos hhR0) (hhL_m.pos_of_lo_pos hhL0)
    hpR hxR hwR Φ hθ hdx hdp hxL hpL hwL
    (hth_m.pos_of_lo_pos hth0) hθ_lt_halfpi (hdp_m.pos_of_lo_pos hdp0)
    (hu_m.lt_of_hi_lt_lo hL_m hu_lt)
    (hxstar_m.pos_of_lo_pos hxs_lo)
    (hxstar_m.lt_of_hi_lt_lo hL_m hxs_hi)

/-- Pure-kernel check for Criterion 3 (Adaptive Edge-Crossing Lemma) in `Ival P`. -/
@[expose] def checkAdaptiveCrossingIval {P : ℕ} (m : ℕ) (piI : Ival P)
    (L_I aR_I hR_I hL_I th_I dx_I dp_I tc_I : Ival P) : Bool :=
  let cos_th := th_I.cosOnZeroPi m
  let sin_th := th_I.sinOnHalfPi m
  let cot_max := (cosPt P m th_I.hi).div (sinPt P m th_I.hi)
  let xstar_lo_I := dx_I.add (dp_I.mul cot_max)
  let uc := tc_I.mul L_I
  let xc := dx_I.add (uc.mul cos_th)
  let yc_raw := (dp_I.neg).add (uc.mul sin_th)
  let yc_iv : Ival P := ⟨min yc_raw.lo 0, 0⟩
  let s1 := (hR_I.mul xc).add (aR_I.mul yc_iv)
  let s2 := (hR_I.mul (L_I.sub xc)).add ((L_I.sub aR_I).mul yc_iv)
  decide (0 < L_I.lo ∧ 0 < hR_I.lo ∧ 0 < hL_I.lo ∧
    0 < th_I.lo ∧ 2 * th_I.hi < piI.lo ∧ th_I.hi ≤ piI.lo ∧
    0 < dp_I.lo ∧ 0 < tc_I.lo ∧ tc_I.hi < pow2 P ∧
    0 < (sinPt P m th_I.hi).lo ∧
    0 < xstar_lo_I.lo ∧ xc.hi < L_I.lo ∧
    0 < s1.lo ∧ 0 < s2.lo)

/-- **Soundness of `checkAdaptiveCrossingIval`:**
Certifies Adaptive Edge-Crossing in `Ival P`, directly proving **`Overlaps F φ`**! -/
theorem overlaps_of_ival_adaptive_crossing {P : ℕ} (m : ℕ)
    {F : Finset (Finset E3)} {φ : Finset E3 → E3 → E2}
    {fR fL : Finset E3} {p x wR wL : E3}
    (hfR : fR ∈ F) (hfL : fL ∈ F) (hne : fR ≠ fL)
    (hfR_eq : fR = {p, x, wR}) (hfL_eq : fL = {x, p, wL})
    {L aR hR aL hL θ dx dp tc : ℝ}
    (hpR : φ fR p = mkE2 L 0) (hxR : φ fR x = mkE2 0 0) (hwR : φ fR wR = mkE2 aR (-hR))
    (Φ : Rigid2D) (hθ : Φ.θ = θ) (hdx : Φ.t 0 = dx) (hdp : Φ.t 1 = -dp)
    (hxL : φ fL x = Φ.apply (mkE2 0 0)) (hpL : φ fL p = Φ.apply (mkE2 L 0))
    (hwL : φ fL wL = Φ.apply (mkE2 aL hL))
    {piI L_I aR_I hR_I hL_I th_I dx_I dp_I tc_I : Ival P}
    (hpi : Mem P Real.pi piI)
    (hL_m : Mem P L L_I) (haR_m : Mem P aR aR_I) (hhR_m : Mem P hR hR_I) (hhL_m : Mem P hL hL_I)
    (hth_m : Mem P θ th_I) (hdx_m : Mem P dx dx_I) (hdp_m : Mem P dp dp_I) (htc_m : Mem P tc tc_I)
    (hc : checkAdaptiveCrossingIval m piI L_I aR_I hR_I hL_I th_I dx_I dp_I tc_I = true) :
    Overlaps F φ := by
  unfold checkAdaptiveCrossingIval at hc
  dsimp only at hc
  simp only [decide_eq_true_eq] at hc
  rcases hc with ⟨hL0, hhR0, hhL0, hth0, hth_half, hth_pi, hdp0, htc0, htc1, hsin_hi0, hxstar_lo, hxc_hi, hs1_pos, hs2_pos⟩
  have hle : th_I.lo ≤ th_I.hi := hth_m.lo_le_hi
  have hpi_pos : 0 < piI.lo := by omega
  have hcos_m := hth_m.cosOnZeroPi m hpi (by omega) hth_pi
  have hsin_m := hth_m.sinOnHalfPi m hpi (by omega) (by omega)
  have hθ_pos : 0 < θ := hth_m.pos_of_lo_pos hth0
  have hθ_lt_halfpi : θ < Real.pi / 2 := by
    have hpos := scale_pos P
    have h1 : (2 * th_I.hi : ℝ) < (piI.lo : ℝ) := by exact_mod_cast hth_half
    have h2 : 2 * ((th_I.hi : ℝ) / (2 : ℝ) ^ P) < (piI.lo : ℝ) / (2 : ℝ) ^ P := by
      have hdiv := div_lt_div_of_pos_right h1 hpos
      linarith [show (2 * (th_I.hi : ℝ)) / (2 : ℝ) ^ P = 2 * ((th_I.hi : ℝ) / (2 : ℝ) ^ P) by ring]
    linarith [hth_m.2, hpi.1]
  have hth_hi_lt_halfpi : (th_I.hi : ℝ) / (2 : ℝ) ^ P < Real.pi / 2 := by
    have hpos := scale_pos P
    have h1 : (2 * th_I.hi : ℝ) < (piI.lo : ℝ) := by exact_mod_cast hth_half
    have h2 : 2 * ((th_I.hi : ℝ) / (2 : ℝ) ^ P) < (piI.lo : ℝ) / (2 : ℝ) ^ P := by
      have hdiv := div_lt_div_of_pos_right h1 hpos
      linarith [show (2 * (th_I.hi : ℝ)) / (2 : ℝ) ^ P = 2 * ((th_I.hi : ℝ) / (2 : ℝ) ^ P) by ring]
    linarith [hpi.1]
  have hsin_θ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hsin_b : 0 < Real.sin ((th_I.hi : ℝ) / (2 : ℝ) ^ P) :=
    (mem_sinPt P m th_I.hi).pos_of_lo_pos hsin_hi0
  have hth_hi_nonneg : 0 ≤ (th_I.hi : ℝ) / (2 : ℝ) ^ P := le_trans hθ_pos.le hth_m.2
  have hcos_b_le : Real.cos ((th_I.hi : ℝ) / (2 : ℝ) ^ P) ≤ Real.cos θ :=
    Real.strictAntiOn_cos.antitoneOn ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩
      ⟨hth_hi_nonneg, by linarith [Real.pi_pos]⟩ hth_m.2
  have hsin_le_b : Real.sin θ ≤ Real.sin ((th_I.hi : ℝ) / (2 : ℝ) ^ P) :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], hθ_lt_halfpi.le⟩
      ⟨by linarith [Real.pi_pos], hth_hi_lt_halfpi.le⟩ hth_m.2
  have hcos_b_nonneg : 0 ≤ Real.cos ((th_I.hi : ℝ) / (2 : ℝ) ^ P) :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hth_hi_lt_halfpi⟩).le
  have hcot_le : Real.cos ((th_I.hi : ℝ) / (2 : ℝ) ^ P) / Real.sin ((th_I.hi : ℝ) / (2 : ℝ) ^ P) ≤
      Real.cos θ / Real.sin θ := by
    calc Real.cos ((th_I.hi : ℝ) / (2 : ℝ) ^ P) / Real.sin ((th_I.hi : ℝ) / (2 : ℝ) ^ P)
        ≤ Real.cos ((th_I.hi : ℝ) / (2 : ℝ) ^ P) / Real.sin θ :=
          div_le_div_of_nonneg_left hcos_b_nonneg hsin_θ hsin_le_b
      _ ≤ Real.cos θ / Real.sin θ := div_le_div_of_nonneg_right hcos_b_le hsin_θ.le
  have hcot_m := (mem_cosPt P m th_I.hi).div (mem_sinPt P m th_I.hi) (Or.inl hsin_hi0)
  have hdp_pos : 0 < dp := hdp_m.pos_of_lo_pos hdp0
  have hxstar_val : 0 < dx + dp * (Real.cos θ / Real.sin θ) := by
    have h1 : 0 < dx + dp * (Real.cos ((th_I.hi : ℝ) / (2 : ℝ) ^ P) / Real.sin ((th_I.hi : ℝ) / (2 : ℝ) ^ P)) :=
      (hdx_m.add (hdp_m.mul hcot_m)).pos_of_lo_pos hxstar_lo
    nlinarith
  have huc_m := htc_m.mul hL_m
  have hxc_m := hdx_m.add (huc_m.mul hcos_m)
  have hyc_m := (hdp_m.neg).add (huc_m.mul hsin_m)
  have htc_lt1 : tc < 1 := htc_m.lt_of_hi_lt_lo (mem_one P) htc1
  apply overlaps_of_adaptive_edge_crossing hfR hfL hne hfR_eq hfL_eq
    (hL_m.pos_of_lo_pos hL0) (hhR_m.pos_of_lo_pos hhR0) (hhL_m.pos_of_lo_pos hhL0)
    hpR hxR hwR Φ hθ hdx hdp hxL hpL hwL hθ_pos hθ_lt_halfpi hdp_pos
    (htc_m.pos_of_lo_pos htc0) htc_lt1 hxstar_val (hxc_m.lt_of_hi_lt_lo hL_m hxc_hi)
  · intro y hy1 hy2
    have hy_m : Mem P y ⟨min ((dp_I.neg).add ((tc_I.mul L_I).mul (th_I.sinOnHalfPi m))).lo 0, 0⟩ := by
      constructor
      · have hpos := scale_pos P
        rw [div_le_iff₀ hpos, Int.cast_min, Int.cast_zero]
        have hmin1 : min (((dp_I.neg).add ((tc_I.mul L_I).mul (th_I.sinOnHalfPi m))).lo : ℝ) 0 ≤
            min ((-dp + tc * L * Real.sin θ) * (2 : ℝ) ^ P) 0 :=
          min_le_min ((div_le_iff₀ hpos).mp hyc_m.1) le_rfl
        have hmul : min (-dp + tc * L * Real.sin θ) 0 * (2 : ℝ) ^ P ≤ y * (2 : ℝ) ^ P :=
          mul_le_mul_of_nonneg_right hy1 hpos.le
        rw [min_mul_of_nonneg _ _ hpos.le, zero_mul] at hmul
        exact le_trans hmin1 hmul
      · simpa using hy2
    exact ((hhR_m.mul hxc_m).add (haR_m.mul hy_m)).pos_of_lo_pos hs1_pos
  · intro y hy1 hy2
    have hy_m : Mem P y ⟨min ((dp_I.neg).add ((tc_I.mul L_I).mul (th_I.sinOnHalfPi m))).lo 0, 0⟩ := by
      constructor
      · have hpos := scale_pos P
        rw [div_le_iff₀ hpos, Int.cast_min, Int.cast_zero]
        have hmin1 : min (((dp_I.neg).add ((tc_I.mul L_I).mul (th_I.sinOnHalfPi m))).lo : ℝ) 0 ≤
            min ((-dp + tc * L * Real.sin θ) * (2 : ℝ) ^ P) 0 :=
          min_le_min ((div_le_iff₀ hpos).mp hyc_m.1) le_rfl
        have hmul : min (-dp + tc * L * Real.sin θ) 0 * (2 : ℝ) ^ P ≤ y * (2 : ℝ) ^ P :=
          mul_le_mul_of_nonneg_right hy1 hpos.le
        rw [min_mul_of_nonneg _ _ hpos.le, zero_mul] at hmul
        exact le_trans hmin1 hmul
      · simpa using hy2
    exact ((hhR_m.mul (hL_m.sub hxc_m)).add ((hL_m.sub haR_m).mul hy_m)).pos_of_lo_pos hs2_pos

/-- Pure-kernel check for Criterion 4 (General Triangle-Pair Witness — for `ext_edge` & fans) in `Ival P`. -/
@[expose] def checkGeneralTriWitnessIval {P : ℕ} (m : ℕ) (piI : Ival P)
    (T0x T0y T1x T1y T2x T2y L0x L0y L1x L1y L2x L2y : Ival P)
    (th_I tx_I ty_I α_I β_I : Ival P) : Bool :=
  let detI := fun (ax ay bx by_ cx cy : Ival P) =>
    ((bx.sub ax).mul (cy.sub ay)).sub ((by_.sub ay).mul (cx.sub ax))
  let cos_th := th_I.cosOnZeroPi m
  let sin_th := th_I.sinOnHalfPi m
  let oneI := Ival.one P
  let w0 := (oneI.sub α_I).sub β_I
  let px := ((w0.mul L0x).add (α_I.mul L1x)).add (β_I.mul L2x)
  let py := ((w0.mul L0y).add (α_I.mul L1y)).add (β_I.mul L2y)
  let qx := ((px.mul cos_th).sub (py.mul sin_th)).add tx_I
  let qy := ((px.mul sin_th).add (py.mul cos_th)).add ty_I
  let dT := detI T0x T0y T1x T1y T2x T2y
  let dL := detI L0x L0y L1x L1y L2x L2y
  let d1 := detI T0x T0y T1x T1y qx qy
  let d2 := detI T1x T1y T2x T2y qx qy
  let d3 := detI T2x T2y T0x T0y qx qy
  decide (0 ≤ th_I.lo ∧ 2 * th_I.hi ≤ piI.lo ∧ th_I.hi ≤ piI.lo ∧
    0 ≤ α_I.lo ∧ 0 ≤ β_I.lo ∧ (α_I.add β_I).hi ≤ pow2 P ∧
    0 < dT.lo ∧ 0 < dL.lo ∧ 0 < d1.lo ∧ 0 < d2.lo ∧ 0 < d3.lo)

/-- **Soundness of `checkGeneralTriWitnessIval`:**
Certifies any general triangle-pair overlap (including `ext_edge` and vertex-fan clauses)
purely in `Ival P`, directly proving **`Overlaps F φ`**! -/
theorem overlaps_of_ival_general_tri_witness {P : ℕ} (m : ℕ)
    {F : Finset (Finset E3)} {φ : Finset E3 → E3 → E2}
    {fT fL' : Finset E3} {t0 t1 t2 l0 l1 l2 : E3}
    (hfT : fT ∈ F) (hfL' : fL' ∈ F) (hne : fT ≠ fL')
    (hfT_eq : fT = {t0, t1, t2}) (hfL'_eq : fL' = {l0, l1, l2})
    {T0 T1 T2 L0 L1 L2 : E2} (Φ : Rigid2D) {α β : ℝ}
    (hT0 : φ fT t0 = T0) (hT1 : φ fT t1 = T1) (hT2 : φ fT t2 = T2)
    (hL0 : φ fL' l0 = Φ.apply L0) (hL1 : φ fL' l1 = Φ.apply L1) (hL2 : φ fL' l2 = Φ.apply L2)
    {piI T0x T0y T1x T1y T2x T2y L0x L0y L1x L1y L2x L2y th_I tx_I ty_I α_I β_I : Ival P}
    (hpi : Mem P Real.pi piI)
    (hT0x : Mem P (T0 0) T0x) (hT0y : Mem P (T0 1) T0y)
    (hT1x : Mem P (T1 0) T1x) (hT1y : Mem P (T1 1) T1y)
    (hT2x : Mem P (T2 0) T2x) (hT2y : Mem P (T2 1) T2y)
    (hL0x : Mem P (L0 0) L0x) (hL0y : Mem P (L0 1) L0y)
    (hL1x : Mem P (L1 0) L1x) (hL1y : Mem P (L1 1) L1y)
    (hL2x : Mem P (L2 0) L2x) (hL2y : Mem P (L2 1) L2y)
    (hth_m : Mem P Φ.θ th_I) (htx_m : Mem P (Φ.t 0) tx_I) (hty_m : Mem P (Φ.t 1) ty_I)
    (hα_m : Mem P α α_I) (hβ_m : Mem P β β_I)
    (hc : checkGeneralTriWitnessIval m piI T0x T0y T1x T1y T2x T2y L0x L0y L1x L1y L2x L2y
      th_I tx_I ty_I α_I β_I = true) :
    Overlaps F φ := by
  unfold checkGeneralTriWitnessIval at hc
  dsimp only at hc
  simp only [decide_eq_true_eq] at hc
  rcases hc with ⟨hth0, hth_half, hth_pi, hα0, hβ0, hαβ1, hdT, hdL, hd1, hd2, hd3⟩
  have hth_le : th_I.lo ≤ th_I.hi := hth_m.lo_le_hi
  have hpi_nonneg : 0 ≤ piI.lo := by omega
  have hcos_m := hth_m.cosOnZeroPi m hpi hth0 hth_pi
  have hsin_m := hth_m.sinOnHalfPi m hpi (by omega) hth_half
  have hdet_mem : ∀ {a b c : E2} {ax ay bx by_ cx cy : Ival P},
      Mem P (a 0) ax → Mem P (a 1) ay → Mem P (b 0) bx → Mem P (b 1) by_ →
      Mem P (c 0) cx → Mem P (c 1) cy →
      Mem P (det2 a b c) (((bx.sub ax).mul (cy.sub ay)).sub ((by_.sub ay).mul (cx.sub ax))) := by
    intro a b c ax ay bx by_ cx cy hax hay hbx hby hcx hcy
    exact ((hbx.sub hax).mul (hcy.sub hay)).sub ((hby.sub hay).mul (hcx.sub hax))
  set Ppt := (1 - α - β) • L0 + α • L1 + β • L2
  have hw0_m := ((mem_one P).sub hα_m).sub hβ_m
  set px_I := (((((Ival.one P).sub α_I).sub β_I).mul L0x).add (α_I.mul L1x)).add (β_I.mul L2x)
  set py_I := (((((Ival.one P).sub α_I).sub β_I).mul L0y).add (α_I.mul L1y)).add (β_I.mul L2y)
  set qx_I := ((px_I.mul (th_I.cosOnZeroPi m)).sub (py_I.mul (th_I.sinOnHalfPi m))).add tx_I
  set qy_I := ((px_I.mul (th_I.sinOnHalfPi m)).add (py_I.mul (th_I.cosOnZeroPi m))).add ty_I
  have hpx_m : Mem P (Ppt 0) px_I := by
    simpa [Ppt, px_I] using ((hw0_m.mul hL0x).add (hα_m.mul hL1x)).add (hβ_m.mul hL2x)
  have hpy_m : Mem P (Ppt 1) py_I := by
    simpa [Ppt, py_I] using ((hw0_m.mul hL0y).add (hα_m.mul hL1y)).add (hβ_m.mul hL2y)
  have hqx_m : Mem P ((Φ.apply Ppt) 0) qx_I := by
    have h := ((hpx_m.mul hcos_m).sub (hpy_m.mul hsin_m)).add htx_m
    have heq : (Φ.apply Ppt) 0 = Ppt 0 * Real.cos Φ.θ - Ppt 1 * Real.sin Φ.θ + Φ.t 0 := by
      simp [Rigid2D.apply, rot2]; ring
    rwa [heq]
  have hqy_m : Mem P ((Φ.apply Ppt) 1) qy_I := by
    have h := ((hpx_m.mul hsin_m).add (hpy_m.mul hcos_m)).add hty_m
    have heq : (Φ.apply Ppt) 1 = Ppt 0 * Real.sin Φ.θ + Ppt 1 * Real.cos Φ.θ + Φ.t 1 := by
      simp [Rigid2D.apply, rot2]; ring
    rwa [heq]
  have hαβ_le : α + β ≤ 1 := (hα_m.add hβ_m).le_of_hi_le_lo (mem_one P) hαβ1
  exact overlaps_of_general_tri_witness hfT hfL' hne hfT_eq hfL'_eq Φ hT0 hT1 hT2 hL0 hL1 hL2
    ((hdet_mem hT0x hT0y hT1x hT1y hT2x hT2y).pos_of_lo_pos hdT)
    ((hdet_mem hL0x hL0y hL1x hL1y hL2x hL2y).pos_of_lo_pos hdL)
    (hα_m.nonneg_of_lo_nonneg hα0) (hβ_m.nonneg_of_lo_nonneg hβ0) hαβ_le
    ((hdet_mem hT0x hT0y hT1x hT1y hqx_m hqy_m).pos_of_lo_pos hd1)
    ((hdet_mem hT1x hT1y hT2x hT2y hqx_m hqy_m).pos_of_lo_pos hd2)
    ((hdet_mem hT2x hT2y hT0x hT0y hqx_m hqy_m).pos_of_lo_pos hd3)

end Durer.Finite3D

end
