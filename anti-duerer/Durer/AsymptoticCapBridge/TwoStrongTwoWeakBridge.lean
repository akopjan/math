module

public import Durer.AsymptoticCapBridge
public import Durer.Interval

import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-!
# 2-Strong + 2-Weak Half-Turn Tetrahedron Bridge (`Durer.AsymptoticCapBridge.TwoStrongTwoWeakBridge`)

Reusable pure-kernel verification bridge for half-turn symmetric 4-cap tetrahedra with:
- Two congruent strong caps `C0`, `C1 = ρ(C0)` (`HasNoNet (C0 s)` for `0 < s ≤ s_strong` via
  `AsymptoticCapBridge` Mode A+B pure-RUP LRAT), and
- Two congruent weak caps `C2`, `C3 = ρ(C2)` paired with designated guard faces `g2 ∈ C0`
  (across seam `(0, 2)`) and `g3 = ρ(g2) ∈ C1` (across seam `(1, 3)`), where `W2(s) = C2 ∪ {g2(s)}`
  is a 4-rim `CapComplex` refuted for all `s ∈ [0, s_weak]` by `Ival P` overlapping dual-path
  certificates at `s = 0` lifted continuously to `[0, s_weak]` plus a pure-RUP LRAT proof.

Components:
1. **Exact Rational Half-Turn Isometry** `halfTurnIso (m u : E3) (hu : u ≠ 0) : E3 ≃ᵢ E3`
   with orientation-preservation (`halfTurnLin_crossR`), involution, and zero-GCD `RawRat3` check.
2. **2-Strong + 2-Weak Tetrahedron Counting Lemma** (`two_strong_two_weak_exists_connected`):
   in ANY connected development of `C0 ∪ C1 ∪ C2 ∪ C3` with at most 1 hinged seam per cap pair,
   either `C0`, `C1`, `insert g2 C2`, or `insert g3 C3` is internally connected!
3. **Pure-Kernel `Ival P` Weak-Cap Path Certifier & Continuity Lift**
   (`weakCap_no_isNet_near_zero`): certifies overlapping dual paths at `s = 0` via `Ival P`
   (zero `Nat.sqrt`, zero trig) and lifts to `[0, s_weak]` by continuity of `placeThird2D`,
   then refutes all 4-rim forests via pure-RUP LRAT (`Durer.Cert.checkR`).
4. **Master Parametric Polytope Assembly** (`twoStrongTwoWeak_counterexample`):
   proves strict convexity of `P(s)` for `0 < s ≤ s_conv` from exact intra-cap `gradR` concavity
   on `C0`, `z < 0` on non-`C0` vertices at `s = 0`, `Ival P` half-spaces on `C2` at `s = 0`, and
   `halfTurnIso` symmetry, then picks rational `q ∈ (0, min s_conv (min s_strong s_weak))` to
   produce a rational strictly convex triangulated counterexample `S` with `MinVertexDegreeGE S d`
   and `HasNoNet (faces S)`!
-/

namespace Durer.AsymptoticCapBridge

open Durer Durer.Cert Durer.Asymptotic Durer.Interval Durer.Finite3D Durer.Finite3DCapBridge

/-! ## Section 1: Zero-GCD `RawRat3` & Exact Rational Half-Turn Isometry `halfTurnIso` -/

/-- Exact rational 3D vector (zero-GCD `RawRat` triple). -/
abbrev RawRat3 : Type := RawRat × RawRat × RawRat

namespace RawRat3

@[expose] def denPos (p : RawRat3) : Bool :=
  decide (0 < p.1.2 ∧ 0 < p.2.1.2 ∧ 0 < p.2.2.2)

@[expose] def eqB (a b : RawRat3) : Bool :=
  RawRat.eqB a.1 b.1 && RawRat.eqB a.2.1 b.2.1 && RawRat.eqB a.2.2 b.2.2

@[expose] def add (a b : RawRat3) : RawRat3 :=
  (RawRat.add a.1 b.1, RawRat.add a.2.1 b.2.1, RawRat.add a.2.2 b.2.2)

@[expose] def sub (a b : RawRat3) : RawRat3 :=
  (RawRat.sub a.1 b.1, RawRat.sub a.2.1 b.2.1, RawRat.sub a.2.2 b.2.2)

@[expose] def scale (c : RawRat) (a : RawRat3) : RawRat3 :=
  (RawRat.mul c a.1, RawRat.mul c a.2.1, RawRat.mul c a.2.2)

@[expose] def dot (a b : RawRat3) : RawRat :=
  RawRat.add (RawRat.add (RawRat.mul a.1 b.1) (RawRat.mul a.2.1 b.2.1)) (RawRat.mul a.2.2 b.2.2)

@[expose] noncomputable def toE3 (p : RawRat3) : E3 :=
  mkE3 p.1.toR p.2.1.toR p.2.2.toR

lemma toE3_zero (p : RawRat3) : p.toE3 0 = p.1.toR := rfl
lemma toE3_one (p : RawRat3) : p.toE3 1 = p.2.1.toR := rfl
lemma toE3_two (p : RawRat3) : p.toE3 2 = p.2.2.toR := rfl

lemma toE3_rat (p : RawRat3) (c : Fin 3) : ∃ q : ℚ, p.toE3 c = (q : ℝ) := by
  fin_cases c
  · exact ⟨p.1.toQ, (RawRat.toQ_cast p.1).symm⟩
  · exact ⟨p.2.1.toQ, (RawRat.toQ_cast p.2.1).symm⟩
  · exact ⟨p.2.2.toQ, (RawRat.toQ_cast p.2.2).symm⟩

lemma eqB_sound {a b : RawRat3} (h : eqB a b = true) : a.toE3 = b.toE3 := by
  unfold eqB at h
  simp only [Bool.and_eq_true] at h
  rw [E3_ext_iff]
  exact ⟨RawRat.eqB_sound h.1.1, RawRat.eqB_sound h.1.2, RawRat.eqB_sound h.2⟩

lemma denPos_spec {p : RawRat3} (h : denPos p = true) :
    0 < p.1.2 ∧ 0 < p.2.1.2 ∧ 0 < p.2.2.2 := by
  unfold denPos at h; exact of_decide_eq_true h

end RawRat3

/-- Pure-kernel check that `r : RawRat` lies in dyadic interval `I : Ival P`. -/
@[expose] def checkRawRatMemIval {P : ℕ} (r : RawRat) (I : Ival P) : Bool :=
  let d : ℤ := Int.ofNat r.2
  decide (0 < r.2 ∧ I.lo * d ≤ r.1 * pow2 P ∧ r.1 * pow2 P ≤ I.hi * d)

lemma mem_of_checkRawRatMemIval {P : ℕ} {r : RawRat} {I : Ival P}
    (hc : checkRawRatMemIval r I = true) : Mem P r.toR I := by
  unfold checkRawRatMemIval at hc
  simp only [decide_eq_true_eq] at hc
  obtain ⟨hd, hlo, hhi⟩ := hc
  have hdR : (0 : ℝ) < (r.2 : ℝ) := Nat.cast_pos.mpr hd
  have h2R : (0 : ℝ) < (2 : ℝ) ^ P := scale_pos P
  have hloR : (I.lo : ℝ) * (r.2 : ℝ) ≤ (r.1 : ℝ) * (2 : ℝ) ^ P := by
    have h : ((I.lo * Int.ofNat r.2 : ℤ) : ℝ) ≤ ((r.1 * pow2 P : ℤ) : ℝ) := by exact_mod_cast hlo
    simpa [pow2_eq] using h
  have hhiR : (r.1 : ℝ) * (2 : ℝ) ^ P ≤ (I.hi : ℝ) * (r.2 : ℝ) := by
    have h : ((r.1 * pow2 P : ℤ) : ℝ) ≤ ((I.hi * Int.ofNat r.2 : ℤ) : ℝ) := by exact_mod_cast hhi
    simpa [pow2_eq] using h
  unfold Mem RawRat.toR
  exact ⟨(div_le_div_iff₀ h2R hdR).mpr hloR, (div_le_div_iff₀ hdR h2R).mpr hhiR⟩

/-- Pure-kernel check that `p : RawRat3` lies in `ptI : Pt3I P`. -/
@[expose] def checkRawRat3MemIval {P : ℕ} (p : RawRat3) (ptI : Pt3I P) : Bool :=
  checkRawRatMemIval p.1 ptI.1 &&
  checkRawRatMemIval p.2.1 ptI.2.1 &&
  checkRawRatMemIval p.2.2 ptI.2.2

lemma mem3_of_checkRawRat3MemIval {P : ℕ} {p : RawRat3} {ptI : Pt3I P}
    (hc : checkRawRat3MemIval p ptI = true) : Mem3 P p.toE3 ptI := by
  unfold checkRawRat3MemIval at hc
  simp only [Bool.and_eq_true] at hc
  exact ⟨mem_of_checkRawRatMemIval hc.1.1,
         mem_of_checkRawRatMemIval hc.1.2,
         mem_of_checkRawRatMemIval hc.2⟩

/-- Linear part of the 3D half-turn (`180°` rotation) about axis `u`: `v ↦ -v + (2⟪v, u⟫ / ‖u‖²) u`. -/
@[expose] noncomputable def halfTurnLin (u v : E3) : E3 :=
  -v + (2 * inner ℝ v u / ‖u‖ ^ 2) • u

/-- Affine 3D half-turn (`180°` rotation) about the line through `m` with direction `u`. -/
@[expose] noncomputable def halfTurnE3 (m u x : E3) : E3 :=
  m + halfTurnLin u (x - m)

lemma halfTurnLin_add (u v w : E3) :
    halfTurnLin u (v + w) = halfTurnLin u v + halfTurnLin u w := by
  unfold halfTurnLin
  rw [inner_add_left, mul_add, add_div, add_smul, neg_add]
  abel

lemma halfTurnLin_sub (u v w : E3) :
    halfTurnLin u (v - w) = halfTurnLin u v - halfTurnLin u w := by
  unfold halfTurnLin
  rw [inner_sub_left, mul_sub, sub_div, sub_smul, neg_sub]
  abel

lemma halfTurnLin_smul (u : E3) (c : ℝ) (v : E3) :
    halfTurnLin u (c • v) = c • halfTurnLin u v := by
  unfold halfTurnLin
  rw [real_inner_smul_left, smul_add, smul_neg, smul_smul]
  congr 2; ring

lemma halfTurnLin_zero (u : E3) : halfTurnLin u 0 = 0 := by
  simp [halfTurnLin]

lemma halfTurnLin_involutive {u : E3} (hu : u ≠ 0) (v : E3) :
    halfTurnLin u (halfTurnLin u v) = v := by
  have hnsq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  unfold halfTurnLin
  rw [inner_add_left, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hcoef : -(2 * inner ℝ v u / ‖u‖ ^ 2) +
      2 * (-inner ℝ v u + 2 * inner ℝ v u / ‖u‖ ^ 2 * ‖u‖ ^ 2) / ‖u‖ ^ 2 = 0 := by
    field_simp [hnsq]; ring
  calc -(-v + (2 * inner ℝ v u / ‖u‖ ^ 2) • u) +
        (2 * (-inner ℝ v u + 2 * inner ℝ v u / ‖u‖ ^ 2 * ‖u‖ ^ 2) / ‖u‖ ^ 2) • u
      = v + (-(2 * inner ℝ v u / ‖u‖ ^ 2) +
          2 * (-inner ℝ v u + 2 * inner ℝ v u / ‖u‖ ^ 2 * ‖u‖ ^ 2) / ‖u‖ ^ 2) • u := by
            rw [neg_add, neg_neg, ← neg_smul, add_assoc, ← add_smul]
    _ = v + (0 : ℝ) • u := by rw [hcoef]
    _ = v := by simp

lemma halfTurnLin_inner {u : E3} (hu : u ≠ 0) (v w : E3) :
    inner ℝ (halfTurnLin u v) (halfTurnLin u w) = inner ℝ v w := by
  have hnsq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  unfold halfTurnLin
  rw [inner_add_left, inner_add_right, inner_add_right, inner_neg_left, inner_neg_right,
    inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm u w]
  field_simp [hnsq]
  ring

lemma halfTurnLin_norm {u : E3} (hu : u ≠ 0) (v : E3) :
    ‖halfTurnLin u v‖ = ‖v‖ := by
  have hsq : ‖halfTurnLin u v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, halfTurnLin_inner hu]
  nlinarith [norm_nonneg (halfTurnLin u v), norm_nonneg v]

/-- Orientation preservation (`det = +1`): `halfTurnLin u` commutes with `crossR`! -/
lemma halfTurnLin_crossR {u : E3} (hu : u ≠ 0) (v w : E3) :
    crossR (halfTurnLin u v) (halfTurnLin u w) = halfTurnLin u (crossR v w) := by
  have hnsq_ne : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 ≠ 0 := by
    have h1 := norm_sq_E3 u
    have h2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    intro h0; exact h2 (h1.trans h0)
  rw [E3_ext_iff]
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [halfTurnLin, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      crossR_zero, crossR_one, crossR_two, inner_E3, norm_sq_E3];
     field_simp [hnsq_ne]; ring)

lemma halfTurnE3_involutive {u : E3} (hu : u ≠ 0) (m x : E3) :
    halfTurnE3 m u (halfTurnE3 m u x) = x := by
  unfold halfTurnE3
  rw [add_sub_cancel_left, halfTurnLin_involutive hu]
  abel

lemma halfTurnE3_sub (m u x y : E3) :
    halfTurnE3 m u x - halfTurnE3 m u y = halfTurnLin u (x - y) := by
  unfold halfTurnE3
  have h1 : (m + halfTurnLin u (x - m)) - (m + halfTurnLin u (y - m)) =
      halfTurnLin u (x - m) - halfTurnLin u (y - m) := by abel
  rw [h1, ← halfTurnLin_sub]
  congr 1; abel

lemma halfTurnE3_dist {u : E3} (hu : u ≠ 0) (m x y : E3) :
    dist (halfTurnE3 m u x) (halfTurnE3 m u y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, halfTurnE3_sub, halfTurnLin_norm hu]

/-- Exact 3D half-turn packaged as an isometric equivalence `E3 ≃ᵢ E3`. -/
@[expose] noncomputable def halfTurnIso (m u : E3) (hu : u ≠ 0) : E3 ≃ᵢ E3 where
  toFun := halfTurnE3 m u
  invFun := halfTurnE3 m u
  left_inv := halfTurnE3_involutive hu m
  right_inv := halfTurnE3_involutive hu m
  isometry_toFun := Isometry.of_dist_eq (halfTurnE3_dist hu m)

@[simp] lemma halfTurnIso_apply (m u : E3) (hu : u ≠ 0) (x : E3) :
    halfTurnIso m u hu x = halfTurnE3 m u x := rfl

lemma halfTurnE3_rational {m u x : E3}
    (hm : ∀ c : Fin 3, ∃ q : ℚ, m c = (q : ℝ))
    (hu : ∀ c : Fin 3, ∃ q : ℚ, u c = (q : ℝ))
    (hx : ∀ c : Fin 3, ∃ q : ℚ, x c = (q : ℝ)) :
    ∀ c : Fin 3, ∃ q : ℚ, halfTurnE3 m u x c = (q : ℝ) := by
  obtain ⟨m0, hm0⟩ := hm 0; obtain ⟨m1, hm1⟩ := hm 1; obtain ⟨m2, hm2⟩ := hm 2
  obtain ⟨u0, hu0⟩ := hu 0; obtain ⟨u1, hu1⟩ := hu 1; obtain ⟨u2, hu2⟩ := hu 2
  obtain ⟨x0, hx0⟩ := hx 0; obtain ⟨x1, hx1⟩ := hx 1; obtain ⟨x2, hx2⟩ := hx 2
  have hinner : inner ℝ (x - m) u = (((x0 - m0) * u0 + (x1 - m1) * u1 + (x2 - m2) * u2 : ℚ) : ℝ) := by
    rw [inner_E3]; simp only [PiLp.sub_apply, hm0, hm1, hm2, hu0, hu1, hu2, hx0, hx1, hx2]; push_cast; ring
  have hnsq : ‖u‖ ^ 2 = ((u0 ^ 2 + u1 ^ 2 + u2 ^ 2 : ℚ) : ℝ) := by
    rw [norm_sq_E3, hu0, hu1, hu2]; push_cast; ring
  set kQ : ℚ := 2 * ((x0 - m0) * u0 + (x1 - m1) * u1 + (x2 - m2) * u2) / (u0 ^ 2 + u1 ^ 2 + u2 ^ 2)
  have hk : 2 * inner ℝ (x - m) u / ‖u‖ ^ 2 = (kQ : ℝ) := by
    rw [hinner, hnsq]; dsimp only [kQ]; push_cast; rfl
  intro c
  fin_cases c
  · refine ⟨m0 - (x0 - m0) + kQ * u0, ?_⟩
    change (m + halfTurnLin u (x - m)) 0 = _
    unfold halfTurnLin; simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, hk, hm0, hu0, hx0]; push_cast; ring
  · refine ⟨m1 - (x1 - m1) + kQ * u1, ?_⟩
    change (m + halfTurnLin u (x - m)) 1 = _
    unfold halfTurnLin; simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, hk, hm1, hu1, hx1]; push_cast; ring
  · refine ⟨m2 - (x2 - m2) + kQ * u2, ?_⟩
    change (m + halfTurnLin u (x - m)) 2 = _
    unfold halfTurnLin; simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, hk, hm2, hu2, hx2]; push_cast; ring

/-- Zero-GCD rational half-turn formula given precomputed `invU2 = 1 / ‖u‖²`. -/
@[expose] def halfTurnRaw (m u : RawRat3) (invU2 : RawRat) (x : RawRat3) : RawRat3 :=
  let d := RawRat3.sub x m
  let c := RawRat.mul (RawRat.ofNat 2) (RawRat.mul (RawRat3.dot d u) invU2)
  RawRat3.add (RawRat3.sub m d) (RawRat3.scale c u)

lemma halfTurnRaw_toE3 {m u x : RawRat3} {invU2 : RawRat}
    (hm : m.denPos = true) (hu : u.denPos = true) (hx : x.denPos = true)
    (hinv : RawRat.eqB (RawRat.mul (RawRat3.dot u u) invU2) (1, 1) = true) :
    (halfTurnRaw m u invU2 x).toE3 = halfTurnE3 m.toE3 u.toE3 x.toE3 := by
  have hm' := RawRat3.denPos_spec hm
  have hu' := RawRat3.denPos_spec hu
  have hx' := RawRat3.denPos_spec hx
  have hinvR := RawRat.eqB_sound hinv
  rw [RawRat.toR_mul] at hinvR
  have h11 : RawRat.toR (1, 1) = (1 : ℝ) := by simp [RawRat.toR]
  rw [h11] at hinvR
  have hdot_u : (RawRat3.dot u u).toR = ‖u.toE3‖ ^ 2 := by
    unfold RawRat3.dot
    rw [RawRat.toR_add (Nat.mul_pos (Nat.mul_pos hu'.1 hu'.1) (Nat.mul_pos hu'.2.1 hu'.2.1))
          (Nat.mul_pos hu'.2.2 hu'.2.2),
        RawRat.toR_add (Nat.mul_pos hu'.1 hu'.1) (Nat.mul_pos hu'.2.1 hu'.2.1),
        RawRat.toR_mul, RawRat.toR_mul, RawRat.toR_mul, norm_sq_E3]
    simp only [RawRat3.toE3_zero, RawRat3.toE3_one, RawRat3.toE3_two]; ring
  rw [hdot_u] at hinvR
  have hnsq_ne : ‖u.toE3‖ ^ 2 ≠ 0 := fun h0 => by rw [h0, zero_mul] at hinvR; norm_num at hinvR
  have hinv_eq : invU2.toR = (‖u.toE3‖ ^ 2)⁻¹ :=
    eq_inv_of_mul_eq_one_right hinvR
  have hd_sub : (RawRat3.sub x m).toE3 = x.toE3 - m.toE3 := by
    rw [E3_ext_iff]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [RawRat3.sub, RawRat3.toE3_zero, RawRat3.toE3_one, RawRat3.toE3_two, PiLp.sub_apply,
        RawRat.toR_sub hx'.1 hm'.1, RawRat.toR_sub hx'.2.1 hm'.2.1, RawRat.toR_sub hx'.2.2 hm'.2.2]
  have hd_den : 0 < (RawRat3.sub x m).1.2 ∧ 0 < (RawRat3.sub x m).2.1.2 ∧ 0 < (RawRat3.sub x m).2.2.2 :=
    ⟨Nat.mul_pos hx'.1 hm'.1, Nat.mul_pos hx'.2.1 hm'.2.1, Nat.mul_pos hx'.2.2 hm'.2.2⟩
  have hdot_du : (RawRat3.dot (RawRat3.sub x m) u).toR = inner ℝ (x.toE3 - m.toE3) u.toE3 := by
    unfold RawRat3.dot
    rw [RawRat.toR_add (Nat.mul_pos (Nat.mul_pos hd_den.1 hu'.1) (Nat.mul_pos hd_den.2.1 hu'.2.1))
          (Nat.mul_pos hd_den.2.2 hu'.2.2),
        RawRat.toR_add (Nat.mul_pos hd_den.1 hu'.1) (Nat.mul_pos hd_den.2.1 hu'.2.1),
        RawRat.toR_mul, RawRat.toR_mul, RawRat.toR_mul, inner_E3, ← hd_sub]
    simp only [RawRat3.toE3_zero, RawRat3.toE3_one, RawRat3.toE3_two]
  have hinv_den : 0 < invU2.2 := by
    unfold RawRat.eqB at hinv; simp only [decide_eq_true_eq] at hinv
    have hmul_pos : 0 < (RawRat3.dot u u).2 * invU2.2 := hinv.1
    exact Nat.pos_of_mul_pos_left hmul_pos
  have hdot_den : 0 < (RawRat3.dot (RawRat3.sub x m) u).2 := by
    unfold RawRat3.dot
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd_den.1 hu'.1) (Nat.mul_pos hd_den.2.1 hu'.2.1))
      (Nat.mul_pos hd_den.2.2 hu'.2.2)
  have hc_den : 0 < (RawRat.mul (RawRat.ofNat 2) (RawRat.mul (RawRat3.dot (RawRat3.sub x m) u) invU2)).2 :=
    Nat.mul_pos Nat.one_pos (Nat.mul_pos hdot_den hinv_den)
  have hc_eq : (RawRat.mul (RawRat.ofNat 2) (RawRat.mul (RawRat3.dot (RawRat3.sub x m) u) invU2)).toR =
      2 * inner ℝ (x.toE3 - m.toE3) u.toE3 / ‖u.toE3‖ ^ 2 := by
    rw [RawRat.toR_mul, RawRat.toR_mul, RawRat.toR_ofNat, hdot_du, hinv_eq, div_eq_mul_inv]
    push_cast; ring
  rw [E3_ext_iff]
  refine ⟨?_, ?_, ?_⟩
  · unfold halfTurnRaw RawRat3.add RawRat3.sub RawRat3.scale halfTurnE3 halfTurnLin
    simp only [RawRat3.toE3_zero, PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [RawRat.toR_add (Nat.mul_pos hm'.1 (Nat.mul_pos hx'.1 hm'.1)) (Nat.mul_pos hc_den hu'.1),
        RawRat.toR_sub hm'.1 (Nat.mul_pos hx'.1 hm'.1), RawRat.toR_sub hx'.1 hm'.1, RawRat.toR_mul,
        show (x.1.sub m.1, x.2.1.sub m.2.1, x.2.2.sub m.2.2) = x.sub m from rfl, hc_eq]
    ring
  · unfold halfTurnRaw RawRat3.add RawRat3.sub RawRat3.scale halfTurnE3 halfTurnLin
    simp only [RawRat3.toE3_one, PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [RawRat.toR_add (Nat.mul_pos hm'.2.1 (Nat.mul_pos hx'.2.1 hm'.2.1)) (Nat.mul_pos hc_den hu'.2.1),
        RawRat.toR_sub hm'.2.1 (Nat.mul_pos hx'.2.1 hm'.2.1), RawRat.toR_sub hx'.2.1 hm'.2.1, RawRat.toR_mul,
        show (x.1.sub m.1, x.2.1.sub m.2.1, x.2.2.sub m.2.2) = x.sub m from rfl, hc_eq]
    ring
  · unfold halfTurnRaw RawRat3.add RawRat3.sub RawRat3.scale halfTurnE3 halfTurnLin
    simp only [RawRat3.toE3_two, PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [RawRat.toR_add (Nat.mul_pos hm'.2.2 (Nat.mul_pos hx'.2.2 hm'.2.2)) (Nat.mul_pos hc_den hu'.2.2),
        RawRat.toR_sub hm'.2.2 (Nat.mul_pos hx'.2.2 hm'.2.2), RawRat.toR_sub hx'.2.2 hm'.2.2, RawRat.toR_mul,
        show (x.1.sub m.1, x.2.1.sub m.2.1, x.2.2.sub m.2.2) = x.sub m from rfl, hc_eq]
    ring

/-! ## Section 2: 2-Strong + 2-Weak Tetrahedron Counting Theorem -/

open Classical in
lemma isConnected_insert_of_hinged {φ : Finset E3 → E3 → E2} {S : Finset (Finset E3)}
    {a b : Finset E3} (hconn : IsConnected S φ) (hb : b ∈ S) (hhing : Hinged φ a b) :
    IsConnected (insert a S) φ := by
  have hmono : ∀ u v, Relation.ReflTransGen (fun X Y => X ∈ S ∧ Y ∈ S ∧ Hinged φ X Y) u v →
      Relation.ReflTransGen (fun X Y => X ∈ insert a S ∧ Y ∈ insert a S ∧ Hinged φ X Y) u v := by
    intro u v h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.tail ih
        ⟨Finset.mem_insert_of_mem hstep.1, Finset.mem_insert_of_mem hstep.2.1, hstep.2.2⟩
  have hab : Relation.ReflTransGen (fun X Y => X ∈ insert a S ∧ Y ∈ insert a S ∧ Hinged φ X Y) a b :=
    Relation.ReflTransGen.single ⟨Finset.mem_insert_self a S, Finset.mem_insert_of_mem hb, hhing⟩
  have hba : Relation.ReflTransGen (fun X Y => X ∈ insert a S ∧ Y ∈ insert a S ∧ Hinged φ X Y) b a :=
    Relation.ReflTransGen.single ⟨Finset.mem_insert_of_mem hb, Finset.mem_insert_self a S, hinged_symm φ hhing⟩
  intro x hx y hy
  rcases Finset.mem_insert.mp hx with rfl | hxS <;> rcases Finset.mem_insert.mp hy with rfl | hyS
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.trans hab (hmono b y (hconn b hb y hyS))
  · exact Relation.ReflTransGen.trans (hmono x b (hconn x hxS b hb)) hba
  · exact hmono x y (hconn x hxS y hyS)

/-- **2-Strong + 2-Weak Tetrahedron Counting Theorem:**
In ANY connected development `φ` of a 4-cap closed tetrahedron `F = C 0 ∪ C 1 ∪ C 2 ∪ C 3`
where every distinct pair `i < j` shares at most ONE hinged pair `(A i j, B i j)`, and
`(g2, w2)` is the unique candidate pair across `(0, 2)` and `(g3, w3)` across `(1, 3)`,
either `C 0` is connected, or `C 1` is connected, or `insert g2 (C 2)` is connected, or
`insert g3 (C 3)` is connected! -/
theorem two_strong_two_weak_exists_connected
    (F : Finset (Finset E3)) (C : Fin 4 → Finset (Finset E3)) (φ : Finset E3 → E3 → E2)
    (hpart : F = Finset.univ.biUnion C)
    (hdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (C i) (C j))
    (hnonempty : ∀ i : Fin 4, (C i).Nonempty)
    (hconn : IsConnected F φ)
    (hedge : ∀ i j : Fin 4, i < j →
      ∃ A B : Finset E3, ∀ a ∈ C i, ∀ b ∈ C j, Hinged φ a b → a = A ∧ b = B)
    (g2 w2 g3 w3 : Finset E3)
    (hw2 : w2 ∈ C 2) (hw3 : w3 ∈ C 3)
    (h02 : ∀ a ∈ C 0, ∀ b ∈ C 2, Hinged φ a b → a = g2 ∧ b = w2)
    (h13 : ∀ a ∈ C 1, ∀ b ∈ C 3, Hinged φ a b → a = g3 ∧ b = w3) :
    IsConnected (C 0) φ ∨ IsConnected (C 1) φ ∨
    IsConnected (insert g2 (C 2)) φ ∨ IsConnected (insert g3 (C 3)) φ := by
  classical
  have hsym : ∀ A B, Hinged φ A B → Hinged φ B A := fun _ _ h => hinged_symm φ h
  by_cases hc0 : IsConnected (C 0) φ
  · exact Or.inl hc0
  by_cases hc1 : IsConnected (C 1) φ
  · exact Or.inr (Or.inl hc1)
  have hge2_0 : 2 ≤ relCompCount hsym (C 0) := by
    have h1 := relCompCount_pos hsym (hnonempty 0)
    have hne : relCompCount hsym (C 0) ≠ 1 := fun h => hc0 ((relConnected_iff_relCompCount_eq_one hsym (hnonempty 0)).mpr h)
    omega
  have hge2_1 : 2 ≤ relCompCount hsym (C 1) := by
    have h1 := relCompCount_pos hsym (hnonempty 1)
    have hne : relCompCount hsym (C 1) ≠ 1 := fun h => hc1 ((relConnected_iff_relCompCount_eq_one hsym (hnonempty 1)).mpr h)
    omega
  have hpos2 : 1 ≤ relCompCount hsym (C 2) := relCompCount_pos hsym (hnonempty 2)
  have hpos3 : 1 ≤ relCompCount hsym (C 3) := relCompCount_pos hsym (hnonempty 3)
  let pairs : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p => p.1 < p.2
  have hpairs_card : pairs.card = 6 := by decide
  let bridgeOf : (p : Fin 4 × Fin 4) → p ∈ pairs → Sym2 (Finset E3) := fun p hp =>
    let h := hedge p.1 p.2 (Finset.mem_filter.mp hp).2
    s(h.choose, h.choose_spec.choose)
  let activePairs : Finset (Fin 4 × Fin 4) := pairs.filter fun p =>
    ∃ a ∈ C p.1, ∃ b ∈ C p.2, Hinged φ a b
  let bridges : Finset (Sym2 (Finset E3)) :=
    activePairs.attach.image fun ⟨p, hp⟩ => bridgeOf p (Finset.mem_filter.mp hp).1
  have hbridges_cov : ∀ i j : Fin 4, i ≠ j → ∀ a ∈ C i, ∀ b ∈ C j, Hinged φ a b →
      s(a, b) ∈ bridges := by
    intro i j hij a ha b hb hhing
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hp : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hact : (i, j) ∈ activePairs := Finset.mem_filter.mpr ⟨hp, a, ha, b, hb, hhing⟩
      refine Finset.mem_image.mpr ⟨⟨(i, j), hact⟩, Finset.mem_attach _ _, ?_⟩
      have hspec := (hedge i j hlt).choose_spec.choose_spec a ha b hb hhing
      dsimp only [bridgeOf]; rw [hspec.1, hspec.2]
    · have hp : (j, i) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hact : (j, i) ∈ activePairs := Finset.mem_filter.mpr ⟨hp, b, hb, a, ha, hinged_symm φ hhing⟩
      refine Finset.mem_image.mpr ⟨⟨(j, i), hact⟩, Finset.mem_attach _ _, ?_⟩
      have hspec := (hedge j i hlt).choose_spec.choose_spec b hb a ha (hinged_symm φ hhing)
      dsimp only [bridgeOf]; rw [hspec.1, hspec.2, Sym2.eq_swap]
  have hsum := partition_sum_components_le hsym F C hpart hdisj hnonempty hconn bridges hbridges_cov
  have hsum4 : ∑ i : Fin 4, relCompCount hsym (C i) =
      relCompCount hsym (C 0) + relCompCount hsym (C 1) +
      relCompCount hsym (C 2) + relCompCount hsym (C 3) := by
    rw [Fin.sum_univ_four]
  have hBcard : bridges.card ≤ activePairs.card := by
    calc bridges.card ≤ activePairs.attach.card := Finset.card_image_le
      _ = activePairs.card := Finset.card_attach
  have h02_mem : ((0 : Fin 4), (2 : Fin 4)) ∈ pairs := by decide
  have h13_mem : ((1 : Fin 4), (3 : Fin 4)) ∈ pairs := by decide
  have hne_02_13 : ((0 : Fin 4), (2 : Fin 4)) ≠ ((1 : Fin 4), (3 : Fin 4)) := by decide
  by_cases ha02 : ((0 : Fin 4), (2 : Fin 4)) ∈ activePairs <;>
    by_cases ha13 : ((1 : Fin 4), (3 : Fin 4)) ∈ activePairs
  · -- Both `(0, 2)` and `(1, 3)` active: `activePairs.card ≤ 6`, so `c2 + c3 ≤ 3`, hence `c2 = 1 ∨ c3 = 1`!
    have hcard6 : activePairs.card ≤ 6 := hpairs_card ▸ Finset.card_le_card (Finset.filter_subset _ _)
    have hor : relCompCount hsym (C 2) = 1 ∨ relCompCount hsym (C 3) = 1 := by omega
    rcases hor with hc2 | hc3
    · obtain ⟨a, ha, b, hb, hhing⟩ := (Finset.mem_filter.mp ha02).2
      obtain ⟨rfl, rfl⟩ := h02 a ha b hb hhing
      exact Or.inr (Or.inr (Or.inl (isConnected_insert_of_hinged
        ((relConnected_iff_relCompCount_eq_one hsym (hnonempty 2)).mpr hc2) hw2 hhing)))
    · obtain ⟨a, ha, b, hb, hhing⟩ := (Finset.mem_filter.mp ha13).2
      obtain ⟨rfl, rfl⟩ := h13 a ha b hb hhing
      exact Or.inr (Or.inr (Or.inr (isConnected_insert_of_hinged
        ((relConnected_iff_relCompCount_eq_one hsym (hnonempty 3)).mpr hc3) hw3 hhing)))
  · -- `(0, 2)` active, `(1, 3)` inactive: `activePairs ⊆ pairs.erase (1, 3)`, card ≤ 5, so `c2 = 1`!
    have hsub : activePairs ⊆ pairs.erase (1, 3) := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => ha13 (h ▸ hx), (Finset.mem_filter.mp hx).1⟩
    have hcard5 : activePairs.card ≤ 5 := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_erase_of_mem h13_mem
      omega
    have hc2 : relCompCount hsym (C 2) = 1 := by omega
    obtain ⟨a, ha, b, hb, hhing⟩ := (Finset.mem_filter.mp ha02).2
    obtain ⟨rfl, rfl⟩ := h02 a ha b hb hhing
    exact Or.inr (Or.inr (Or.inl (isConnected_insert_of_hinged
      ((relConnected_iff_relCompCount_eq_one hsym (hnonempty 2)).mpr hc2) hw2 hhing)))
  · -- `(1, 3)` active, `(0, 2)` inactive: `activePairs ⊆ pairs.erase (0, 2)`, card ≤ 5, so `c3 = 1`!
    have hsub : activePairs ⊆ pairs.erase (0, 2) := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => ha02 (h ▸ hx), (Finset.mem_filter.mp hx).1⟩
    have hcard5 : activePairs.card ≤ 5 := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_erase_of_mem h02_mem
      omega
    have hc3 : relCompCount hsym (C 3) = 1 := by omega
    obtain ⟨a, ha, b, hb, hhing⟩ := (Finset.mem_filter.mp ha13).2
    obtain ⟨rfl, rfl⟩ := h13 a ha b hb hhing
    exact Or.inr (Or.inr (Or.inr (isConnected_insert_of_hinged
      ((relConnected_iff_relCompCount_eq_one hsym (hnonempty 3)).mpr hc3) hw3 hhing)))
  · -- Neither active: `activePairs ⊆ (pairs.erase (0, 2)).erase (1, 3)`, card ≤ 4, contradiction!
    have hsub : activePairs ⊆ (pairs.erase (0, 2)).erase (1, 3) := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => ha13 (h ▸ hx),
        Finset.mem_erase.mpr ⟨fun h => ha02 (h ▸ hx), (Finset.mem_filter.mp hx).1⟩⟩
    have h13_in : ((1 : Fin 4), (3 : Fin 4)) ∈ pairs.erase (0, 2) :=
      Finset.mem_erase.mpr ⟨hne_02_13.symm, h13_mem⟩
    have hcard4 : activePairs.card ≤ 4 := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_erase_of_mem h13_in
      have h3 := Finset.card_erase_of_mem h02_mem
      omega
    omega

/-! ## Section 3: Pure-Kernel `Ival P` Weak-Cap Path Certifier & Continuity Lift -/

/-- One uncut hinge step along a weak-cap overlapping dual path (zero `Nat.sqrt`). -/
structure WeakPathStep (P : ℕ) (C : CapComplex) where
  edgeIdx : Fin 3
  nxtFace : C.FaceIdx
  w' : Fin C.n
  cy : Ival P

/-- Pure-kernel `Ival P` certificate for an overlapping dual path `f0 → ... → fEnd` at `s = 0`. -/
structure WeakPathCert (P : ℕ) (C : CapComplex) where
  f0 : C.FaceIdx
  fEnd : C.FaceIdx
  L0 : Ival P
  cy0 : Ival P
  steps : List (WeakPathStep P C)
  α : ℤ
  β : ℤ

/-- Dyadic interval state while walking a weak-cap dual path. -/
structure WeakHingeStateI (P : ℕ) (C : CapComplex) where
  fi : C.FaceIdx
  a : Fin C.n
  b : Fin C.n
  c : Fin C.n
  paI : Pt2I P
  pbI : Pt2I P
  pcI : Pt2I P

/-- Check undirected membership in `C.intEdges`. -/
@[expose] def weakPrimalAdjB {n : ℕ} (edges : List (Fin n × Fin n)) (u v : Fin n) : Bool :=
  edges.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

/-- Basic `Ival P` non-degeneracy check for a weak cap at `s = 0`: pairwise vertex separation,
positive face edge lengths and positive face heights, and certified `dist3I` on all interior edges. -/
@[expose] def checkWeakGeomBasic {P : ℕ} (C : CapComplex)
    (ptsI : Fin C.n → Pt3I P) (dist3I : Fin C.n → Fin C.n → Ival P) : Bool :=
  let vertsDistinct := (List.finRange C.n).all fun u =>
    (List.finRange C.n).all fun v =>
      if u.val < v.val then disjoint3I (ptsI u) (ptsI v) else true
  let facesOk := (List.finRange C.faces.length).all fun fi =>
    let f := C.faces[fi]
    let d1 := dist3I f.1 f.2.1
    let d2 := dist3I f.2.1 f.2.2
    let d3 := dist3I f.2.2 f.1
    let d1r := dist3I f.2.1 f.1
    let d2r := dist3I f.2.2 f.2.1
    let d3r := dist3I f.1 f.2.2
    let e1 := sub3I (ptsI f.2.1) (ptsI f.1)
    let e2 := sub3I (ptsI f.2.2) (ptsI f.1)
    let hsq := ((normSq3I e2).mul (normSq3I e1)).sub (dot3I e2 e1).sq
    decide (0 < d1.lo ∧ 0 < d2.lo ∧ 0 < d3.lo ∧ 0 < d1r.lo ∧ 0 < d2r.lo ∧ 0 < d3r.lo ∧ 0 < hsq.lo) &&
    checkDist3I (ptsI f.1) (ptsI f.2.1) d1 &&
    checkDist3I (ptsI f.2.1) (ptsI f.2.2) d2 &&
    checkDist3I (ptsI f.2.2) (ptsI f.1) d3 &&
    checkDist3I (ptsI f.2.1) (ptsI f.1) d1r &&
    checkDist3I (ptsI f.2.2) (ptsI f.2.1) d2r &&
    checkDist3I (ptsI f.1) (ptsI f.2.2) d3r
  let edgesOk := (List.finRange C.intEdges.length).all fun k =>
    let e := C.intEdges[k]
    let d1 := dist3I e.1 e.2
    let d2 := dist3I e.2 e.1
    decide (0 < d1.lo ∧ 0 < d2.lo) &&
    checkDist3I (ptsI e.1) (ptsI e.2) d1 &&
    checkDist3I (ptsI e.2) (ptsI e.1) d2
  vertsDistinct && facesOk && edgesOk

/-- Walk `steps` in `Ival P` collecting crossed primal edges `(u, v)`. -/
@[expose] def runWeakHingeI {P : ℕ} (C : CapComplex)
    (ptsI : Fin C.n → Pt3I P) (dist3I : Fin C.n → Fin C.n → Ival P) :
    WeakHingeStateI P C → List (WeakPathStep P C) → Option (WeakHingeStateI P C × List (Fin C.n × Fin C.n))
  | st, [] => some (st, [])
  | st, step :: rest =>
    let (u, v, puI, pvI) := match step.edgeIdx with
      | ⟨0, _⟩ => (st.a, st.b, st.paI, st.pbI)
      | ⟨1, _⟩ => (st.b, st.c, st.pbI, st.pcI)
      | ⟨2, _⟩ => (st.c, st.a, st.pcI, st.paI)
    let L_I := dist3I v u
    if weakPrimalAdjB C.intEdges u v &&
       (st.fi != step.nxtFace) &&
       isCyclicTriple C.faces[step.nxtFace] v u step.w' &&
       checkPlaceThird2DCy (ptsI v) (ptsI u) (ptsI step.w') L_I step.cy then
      let pwI := placeThird2DI (ptsI v) (ptsI u) (ptsI step.w') pvI puI L_I step.cy
      match runWeakHingeI C ptsI dist3I ⟨step.nxtFace, v, u, step.w', pvI, puI, pwI⟩ rest with
      | some (stEnd, es) => some (stEnd, (u, v) :: es)
      | none => none
    else none

/-- Extract the crossed primal edges of a `WeakPathCert` purely combinatorially. -/
@[expose] def weakPathEdgesGo {P : ℕ} {C : CapComplex} :
    Fin C.n → Fin C.n → Fin C.n → List (WeakPathStep P C) → List (Fin C.n × Fin C.n)
  | _, _, _, [] => []
  | a, b, c, step :: rest =>
    let (u, v) := match step.edgeIdx with
      | ⟨0, _⟩ => (a, b)
      | ⟨1, _⟩ => (b, c)
      | ⟨2, _⟩ => (c, a)
    (u, v) :: weakPathEdgesGo v u step.w' rest

@[expose] def weakPathEdges {P : ℕ} {C : CapComplex} (cert : WeakPathCert P C) :
    List (Fin C.n × Fin C.n) :=
  let f0 := C.faces[cert.f0]
  weakPathEdgesGo f0.1 f0.2.1 f0.2.2 cert.steps

/-- Pure-kernel 2D signed area in `Ival P`. -/
@[expose] def det2I {P : ℕ} (a b c : Pt2I P) : Ival P :=
  ((b.1.sub a.1).mul (c.2.sub a.2)).sub ((b.2.sub a.2).mul (c.1.sub a.1))

lemma mem_det2I {P : ℕ} {a b c : E2} {Ia Ib Ic : Pt2I P}
    (ha : Mem2 P a Ia) (hb : Mem2 P b Ib) (hc : Mem2 P c Ic) :
    Mem P (det2 a b c) (det2I Ia Ib Ic) :=
  ((hb.1.sub ha.1).mul (hc.2.sub ha.2)).sub ((hb.2.sub ha.2).mul (hc.1.sub ha.1))

/-- Pure-kernel `Ival P` checker for a single weak-cap overlapping dual path at `s = 0`
(zero `Nat.sqrt`, zero `cos`/`sin`/`pi`). -/
@[expose] def checkWeakPathCert {P : ℕ} (C : CapComplex)
    (ptsI : Fin C.n → Pt3I P) (dist3I : Fin C.n → Fin C.n → Ival P)
    (cert : WeakPathCert P C) : Bool :=
  let f0 := C.faces[cert.f0]
  let a0 := f0.1; let b0 := f0.2.1; let c0 := f0.2.2
  if (cert.f0 == cert.fEnd) || !decide (0 < cert.L0.lo) ||
     !checkDist3I (ptsI a0) (ptsI b0) cert.L0 ||
     !checkPlaceThird2DCy (ptsI a0) (ptsI b0) (ptsI c0) cert.L0 cert.cy0 then
    false
  else
    let pa0 : Pt2I P := (Ival.zero P, Ival.zero P)
    let pb0 : Pt2I P := (cert.L0, Ival.zero P)
    let pc0 : Pt2I P := placeThird2DI (ptsI a0) (ptsI b0) (ptsI c0) pa0 pb0 cert.L0 cert.cy0
    let st0 : WeakHingeStateI P C := ⟨cert.f0, a0, b0, c0, pa0, pb0, pc0⟩
    match runWeakHingeI C ptsI dist3I st0 cert.steps with
    | none => false
    | some (stEnd, _) =>
      let aI := Ival.pt P cert.α
      let bI := Ival.pt P cert.β
      let w0I := ((Ival.one P).sub aI).sub bI
      let qx := ((w0I.mul stEnd.paI.1).add (aI.mul stEnd.pbI.1)).add (bI.mul stEnd.pcI.1)
      let qy := ((w0I.mul stEnd.paI.2).add (aI.mul stEnd.pbI.2)).add (bI.mul stEnd.pcI.2)
      let qI : Pt2I P := (qx, qy)
      let dT := det2I pa0 pb0 pc0
      let dL := det2I stEnd.paI stEnd.pbI stEnd.pcI
      let d1 := det2I pa0 pb0 qI
      let d2 := det2I pb0 pc0 qI
      let d3 := det2I pc0 pa0 qI
      (stEnd.fi == cert.fEnd) &&
      decide (0 ≤ cert.α ∧ 0 ≤ cert.β ∧ cert.α + cert.β ≤ pow2 P ∧
              0 < dT.lo ∧ 0 < dL.lo ∧ 0 < d1.lo ∧ 0 < d2.lo ∧ 0 < d3.lo)

/-! ### Continuity of `placeThird2D`, `triHeight3D`, and `HingeState` chains -/

private lemma continuousAt_e2_of_coords {f : ℝ → E2} {s₀ : ℝ}
    (h0 : ContinuousAt (fun s => f s 0) s₀) (h1 : ContinuousAt (fun s => f s 1) s₀) :
    ContinuousAt f s₀ := by
  have hpi : ContinuousAt (fun s => (f s : Fin 2 → ℝ)) s₀ := by
    rw [continuousAt_pi]
    intro i; fin_cases i; exact h0; exact h1
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).continuousAt).comp hpi

private lemma continuousAt_mkE2 {fx fy : ℝ → ℝ} {s₀ : ℝ}
    (hx : ContinuousAt fx s₀) (hy : ContinuousAt fy s₀) :
    ContinuousAt (fun s => mkE2 (fx s) (fy s)) s₀ :=
  continuousAt_e2_of_coords (by simpa [mkE2_apply_zero] using hx)
    (by simpa [mkE2_apply_one] using hy)

private lemma continuousAt_triHeight3D {Qa Qb Qc : ℝ → E3} {s₀ : ℝ}
    (ha : ContinuousAt Qa s₀) (hb : ContinuousAt Qb s₀) (hc : ContinuousAt Qc s₀)
    (hL : 0 < dist (Qa s₀) (Qb s₀)) :
    ContinuousAt (fun s => triHeight3D (Qa s) (Qb s) (Qc s)) s₀ := by
  unfold triHeight3D
  have hdist : ContinuousAt (fun s => dist (Qa s) (Qb s)) s₀ := ha.dist hb
  have hcx : ContinuousAt (fun s => inner ℝ (Qc s - Qa s) (Qb s - Qa s) / dist (Qa s) (Qb s)) s₀ :=
    ((hc.sub ha).inner (hb.sub ha)).div hdist hL.ne'
  have hrad : ContinuousAt (fun s => ‖Qc s - Qa s‖ ^ 2 -
      (inner ℝ (Qc s - Qa s) (Qb s - Qa s) / dist (Qa s) (Qb s)) ^ 2) s₀ :=
    ((hc.sub ha).norm.pow 2).sub (hcx.pow 2)
  exact Real.continuous_sqrt.continuousAt.comp hrad

private lemma continuousAt_placeThird2D {Qa Qb Qc : ℝ → E3} {pa pb : ℝ → E2} {s₀ : ℝ}
    (ha : ContinuousAt Qa s₀) (hb : ContinuousAt Qb s₀) (hc : ContinuousAt Qc s₀)
    (hpa : ContinuousAt pa s₀) (hpb : ContinuousAt pb s₀)
    (hL : 0 < dist (Qa s₀) (Qb s₀)) :
    ContinuousAt (fun s => placeThird2D (Qa s) (Qb s) (Qc s) (pa s) (pb s)) s₀ := by
  unfold placeThird2D
  have hdist : ContinuousAt (fun s => dist (Qa s) (Qb s)) s₀ := ha.dist hb
  have hpa0 : ContinuousAt (fun s => pa s 0) s₀ := (PiLp.continuous_apply 2 _ 0).continuousAt.comp hpa
  have hpa1 : ContinuousAt (fun s => pa s 1) s₀ := (PiLp.continuous_apply 2 _ 1).continuousAt.comp hpa
  have hpb0 : ContinuousAt (fun s => pb s 0) s₀ := (PiLp.continuous_apply 2 _ 0).continuousAt.comp hpb
  have hpb1 : ContinuousAt (fun s => pb s 1) s₀ := (PiLp.continuous_apply 2 _ 1).continuousAt.comp hpb
  have hux : ContinuousAt (fun s => (pb s 0 - pa s 0) / dist (Qa s) (Qb s)) s₀ :=
    (hpb0.sub hpa0).div hdist hL.ne'
  have huy : ContinuousAt (fun s => (pb s 1 - pa s 1) / dist (Qa s) (Qb s)) s₀ :=
    (hpb1.sub hpa1).div hdist hL.ne'
  have hcx : ContinuousAt (fun s => inner ℝ (Qc s - Qa s) (Qb s - Qa s) / dist (Qa s) (Qb s)) s₀ :=
    ((hc.sub ha).inner (hb.sub ha)).div hdist hL.ne'
  have hcy : ContinuousAt (fun s => Real.sqrt (‖Qc s - Qa s‖ ^ 2 -
      (inner ℝ (Qc s - Qa s) (Qb s - Qa s) / dist (Qa s) (Qb s)) ^ 2)) s₀ :=
    continuousAt_triHeight3D ha hb hc hL
  exact continuousAt_mkE2
    ((hpa0.add (hcx.mul hux)).sub (hcy.mul huy))
    ((hpa1.add (hcx.mul huy)).add (hcy.mul hux))

private lemma continuousAt_det2 {a b c : ℝ → E2} {s₀ : ℝ}
    (ha : ContinuousAt a s₀) (hb : ContinuousAt b s₀) (hc : ContinuousAt c s₀) :
    ContinuousAt (fun s => det2 (a s) (b s) (c s)) s₀ := by
  unfold det2
  have ha0 : ContinuousAt (fun s => a s 0) s₀ := (PiLp.continuous_apply 2 _ 0).continuousAt.comp ha
  have ha1 : ContinuousAt (fun s => a s 1) s₀ := (PiLp.continuous_apply 2 _ 1).continuousAt.comp ha
  have hb0 : ContinuousAt (fun s => b s 0) s₀ := (PiLp.continuous_apply 2 _ 0).continuousAt.comp hb
  have hb1 : ContinuousAt (fun s => b s 1) s₀ := (PiLp.continuous_apply 2 _ 1).continuousAt.comp hb
  have hc0 : ContinuousAt (fun s => c s 0) s₀ := (PiLp.continuous_apply 2 _ 0).continuousAt.comp hc
  have hc1 : ContinuousAt (fun s => c s 1) s₀ := (PiLp.continuous_apply 2 _ 1).continuousAt.comp hc
  exact ((hb0.sub ha0).mul (hc1.sub ha1)).sub ((hb1.sub ha1).mul (hc0.sub ha0))

/-- Reflecting a development across the x-axis preserves `IsDevelopment`, `Hinged`, `¬ Overlaps`. -/
@[expose] noncomputable def reflectXDev (φ : Finset E3 → E3 → E2) : Finset E3 → E3 → E2 :=
  fun T p => reflectX (φ T p)

lemma reflectXDev_isDevelopment {F : Finset (Finset E3)} {φ : Finset E3 → E3 → E2}
    (hdev : IsDevelopment F φ) : IsDevelopment F (reflectXDev φ) := fun T hT p hp q hq => by
  unfold reflectXDev; rw [reflectX_dist]; exact hdev T hT p hp q hq

lemma reflectXDev_hinged {φ : Finset E3 → E3 → E2} {A B : Finset E3}
    (h : Hinged φ A B) : Hinged (reflectXDev φ) A B := by
  rcases h with ⟨p, q, hpq, hpA, hqA, hpB, hqB, hφp, hφq⟩
  exact ⟨p, q, hpq, hpA, hqA, hpB, hqB, congrArg reflectX hφp, congrArg reflectX hφq⟩

lemma reflectXDev_not_overlaps {F : Finset (Finset E3)} {φ : Finset E3 → E3 → E2}
    (hno : ¬ Overlaps F φ) : ¬ Overlaps F (reflectXDev φ) := by
  intro ⟨T, hT, T', hT', hne, x, hx1, hx2⟩
  have htile : ∀ A : Finset E3, tile (reflectXDev φ) A = reflectXAffineIsometryEquiv.toHomeomorph '' tile φ A := by
    intro A; unfold tile reflectXDev
    have himg : (fun p => reflectX (φ A p)) '' (A : Set E3) =
        reflectXAffineIsometryEquiv.toAffineMap '' (φ A '' (A : Set E3)) := by
      ext y; simp [reflectXAffineIsometryEquiv_apply]
    rw [himg, ← AffineMap.image_convexHull]; rfl
  apply hno
  refine ⟨T, hT, T', hT', hne, reflectX x, ?_, ?_⟩
  · rw [htile T, ← reflectXAffineIsometryEquiv.toHomeomorph.image_interior] at hx1
    rcases hx1 with ⟨y, hy, rfl⟩
    simpa [reflectXAffineIsometryEquiv_apply] using hy
  · rw [htile T', ← reflectXAffineIsometryEquiv.toHomeomorph.image_interior] at hx2
    rcases hx2 with ⟨y, hy, rfl⟩
    simpa [reflectXAffineIsometryEquiv_apply] using hy

private lemma triHeight3D_pos_of_hsq {P : ℕ} {a b c : E3} {Ia Ib Ic : Pt3I P}
    (ha : Mem3 P a Ia) (hb : Mem3 P b Ib) (hc : Mem3 P c Ic)
    (hab : 0 < dist a b)
    (hhsq : 0 < (((normSq3I (sub3I Ic Ia)).mul (normSq3I (sub3I Ib Ia))).sub
                 (dot3I (sub3I Ic Ia) (sub3I Ib Ia)).sq).lo) :
    0 < triHeight3D a b c := by
  have h1 : 0 < ‖c - a‖ ^ 2 * ‖b - a‖ ^ 2 - (inner ℝ (c - a) (b - a)) ^ 2 :=
    (((mem_normSq3I (mem3_sub hc ha)).mul (mem_normSq3I (mem3_sub hb ha))).sub
      (mem_dot3I (mem3_sub hc ha) (mem3_sub hb ha)).sq).pos_of_lo_pos hhsq
  unfold triHeight3D
  apply Real.sqrt_pos.mpr
  have hba : ‖b - a‖ = dist a b := by rw [dist_comm, dist_eq_norm]
  rw [div_pow, sub_pos, div_lt_iff₀ (sq_pos_of_pos hab)]
  rw [hba] at h1; linarith

private lemma hinged_shared_edge_eq_w {φ : Finset E3 → E3 → E2}
    {A B : Finset E3} {p q r s : E3}
    (hA : A = {p, q, r}) (hB : B = {q, p, s}) (hne : A ≠ B) (hpq : p ≠ q)
    (hH : Hinged φ A B) :
    φ A p = φ B p ∧ φ A q = φ B q := by
  rcases hH with ⟨x, y, hxy, hxA, hyA, hxB, hyB, hφx, hφy⟩
  have hmem_pq : ∀ z ∈ A, z ∈ B → z = p ∨ z = q := by
    intro z hzA hzB
    rw [hA] at hzA; rw [hB] at hzB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzA hzB
    rcases hzA with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rcases hzB with rfl | rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exfalso; apply hne; rw [hA, hB]; ext t; simp; tauto
  rcases hmem_pq x hxA hxB with rfl | rfl <;> rcases hmem_pq y hyA hyB with rfl | rfl
  · exact absurd rfl hxy
  · exact ⟨hφx, hφy⟩
  · exact ⟨hφy, hφx⟩
  · exact absurd rfl hxy

/-- Walk a `HingeState` along `steps` at parameter `s`. -/
@[expose] noncomputable def evalWeakSteps {P : ℕ} {C : CapComplex}
    (pts : Fin C.n → E3) : HingeState → List (WeakPathStep P C) → HingeState
  | st, [] => st
  | st, step :: rest => evalWeakSteps pts (st.step step.edgeIdx (pts step.w')) rest

set_option maxHeartbeats 600000 in
/-- Soundness & continuity of `runWeakHingeI` for a parametric family `pts : ℝ → Fin C.n → E3`! -/
private lemma runWeakHingeI_sound_near_zero {P : ℕ} (C : CapComplex)
    (pts : ℝ → Fin C.n → E3) (hcont : ∀ v : Fin C.n, ContinuousAt (fun s => pts s v) 0)
    (ptsI : Fin C.n → Pt3I P) (dist3I : Fin C.n → Fin C.n → Ival P)
    (hpts0 : ∀ v : Fin C.n, Mem3 P (pts 0 v) (ptsI v))
    (hdist_adj : ∀ u v : Fin C.n, primalAdj C.intEdges u v →
      Mem P (dist (pts 0 u) (pts 0 v)) (dist3I u v) ∧ 0 < (dist3I u v).lo)
    (hheight_all0 : ∀ fi : C.FaceIdx,
      0 < triHeight3D (pts 0 C.faces[fi].1) (pts 0 C.faces[fi].2.1) (pts 0 C.faces[fi].2.2) ∧
      0 < triHeight3D (pts 0 C.faces[fi].2.1) (pts 0 C.faces[fi].2.2) (pts 0 C.faces[fi].1) ∧
      0 < triHeight3D (pts 0 C.faces[fi].2.2) (pts 0 C.faces[fi].1) (pts 0 C.faces[fi].2.1)) :
    ∀ (steps : List (WeakPathStep P C)) (stI : WeakHingeStateI P C)
      (stF : ℝ → HingeState) (stEndI : WeakHingeStateI P C) (es : List (Fin C.n × Fin C.n)),
      isCyclicTriple C.faces[stI.fi] stI.a stI.b stI.c = true →
      (∀ s, (stF s).a = pts s stI.a ∧ (stF s).b = pts s stI.b ∧ (stF s).c = pts s stI.c) →
      ContinuousAt (fun s => (stF s).pa) 0 →
      ContinuousAt (fun s => (stF s).pb) 0 →
      ContinuousAt (fun s => (stF s).pc) 0 →
      Mem2 P (stF 0).pa stI.paI → Mem2 P (stF 0).pb stI.pbI → Mem2 P (stF 0).pc stI.pcI →
      runWeakHingeI C ptsI dist3I stI steps = some (stEndI, es) →
      es = weakPathEdgesGo stI.a stI.b stI.c steps ∧
      (∀ e ∈ es, primalAdj C.intEdges e.1 e.2) ∧
      isCyclicTriple C.faces[stEndI.fi] stEndI.a stEndI.b stEndI.c = true ∧
      (∀ s, (evalWeakSteps (pts s) (stF s) steps).a = pts s stEndI.a ∧
            (evalWeakSteps (pts s) (stF s) steps).b = pts s stEndI.b ∧
            (evalWeakSteps (pts s) (stF s) steps).c = pts s stEndI.c) ∧
      ContinuousAt (fun s => (evalWeakSteps (pts s) (stF s) steps).pa) 0 ∧
      ContinuousAt (fun s => (evalWeakSteps (pts s) (stF s) steps).pb) 0 ∧
      ContinuousAt (fun s => (evalWeakSteps (pts s) (stF s) steps).pc) 0 ∧
      Mem2 P (evalWeakSteps (pts 0) (stF 0) steps).pa stEndI.paI ∧
      Mem2 P (evalWeakSteps (pts 0) (stF 0) steps).pb stEndI.pbI ∧
      Mem2 P (evalWeakSteps (pts 0) (stF 0) steps).pc stEndI.pcI ∧
      ∃ s₁ > 0, ∀ s, 0 ≤ s → s ≤ s₁ →
        ∀ (φ : Finset E3 → E3 → E2) (T : Finset C.EdgeIdx) (Φ : Rigid2D),
          Function.Injective (C.faceFinset (pts s)) →
          IsDevelopment (C.faceFinsets (pts s)) φ →
          ¬ Overlaps (C.faceFinsets (pts s)) φ →
          (∀ k ∈ T, Hinged φ (C.faceFinset (pts s) (C.face1 k)) (C.faceFinset (pts s) (C.face2 k))) →
          (∀ e ∈ es, ∃ k ∈ T, C.intEdges[k] = (e.1, e.2) ∨ C.intEdges[k] = (e.2, e.1)) →
          0 < det2 (stF s).pa (stF s).pb (stF s).pc →
          φ (C.faceFinset (pts s) stI.fi) (pts s stI.a) = Φ.apply (stF s).pa →
          φ (C.faceFinset (pts s) stI.fi) (pts s stI.b) = Φ.apply (stF s).pb →
          φ (C.faceFinset (pts s) stI.fi) (pts s stI.c) = Φ.apply (stF s).pc →
          let stE := evalWeakSteps (pts s) (stF s) steps
          0 < det2 stE.pa stE.pb stE.pc ∧
          φ (C.faceFinset (pts s) stEndI.fi) (pts s stEndI.a) = Φ.apply stE.pa ∧
          φ (C.faceFinset (pts s) stEndI.fi) (pts s stEndI.b) = Φ.apply stE.pb ∧
          φ (C.faceFinset (pts s) stEndI.fi) (pts s stEndI.c) = Φ.apply stE.pc := by
  intro steps
  induction steps with
  | nil =>
    intro stI stF stEndI es hcyc habc hcpa hcpb hcpc hpa0 hpb0 hpc0 hrun
    unfold runWeakHingeI at hrun
    have ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrun)
    refine ⟨rfl, (fun _ h => by cases h), hcyc, habc, hcpa, hcpb, hcpc, hpa0, hpb0, hpc0, 1, one_pos,
      fun s _ _ φ T Φ _ _ _ _ _ hdet hφa hφb hφc => ⟨hdet, hφa, hφb, hφc⟩⟩
  | cons step rest ih_steps =>
    intro stI stF stEndI es hcyc habc hcpa hcpb hcpc hpa0 hpb0 hpc0 hrun
    unfold runWeakHingeI at hrun
    dsimp only at hrun
    split_ifs at hrun with hcond
    · cases hrec : runWeakHingeI C ptsI dist3I _ rest with
      | none => rw [hrec] at hrun; cases hrun
      | some res =>
        rw [hrec] at hrun
        rcases Prod.mk.inj (Option.some.inj hrun) with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, bne_iff_ne] at hcond
        obtain ⟨⟨⟨hadj_b, hne_f⟩, hcyc_nxt⟩, hcy_chk⟩ := hcond
        set uv := match step.edgeIdx with
          | ⟨0, _⟩ => (stI.a, stI.b, stI.paI, stI.pbI)
          | ⟨1, _⟩ => (stI.b, stI.c, stI.pbI, stI.pcI)
          | ⟨2, _⟩ => (stI.c, stI.a, stI.pcI, stI.paI)
        set u : Fin C.n := uv.1
        set v : Fin C.n := uv.2.1
        set puI : Pt2I P := uv.2.2.1
        set pvI : Pt2I P := uv.2.2.2
        have hadj_vu : primalAdj C.intEdges v u := by
          unfold weakPrimalAdjB at hadj_b
          simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj_b
          obtain ⟨⟨e1, e2⟩, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hadj_b
          · dsimp only at h1 h2; subst h1; subst h2; exact Or.inr he
          · dsimp only at h1 h2; subst h1; subst h2; exact Or.inl he
        have hdist_vu0 := hdist_adj v u hadj_vu
        have hL0_pos : 0 < dist (pts 0 v) (pts 0 u) := hdist_vu0.1.pos_of_lo_pos hdist_vu0.2
        have hh0_pos : 0 < triHeight3D (pts 0 v) (pts 0 u) (pts 0 step.w') := by
          have hh := hheight_all0 step.nxtFace
          unfold isCyclicTriple at hcyc_nxt
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcyc_nxt
          rcases hcyc_nxt with (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩
          · rw [← h1, ← h2, ← h3]; exact hh.1
          · rw [← h3, ← h1, ← h2]; exact hh.2.2
          · rw [← h2, ← h3, ← h1]; exact hh.2.1
        let stF' : ℝ → HingeState := fun s => (stF s).step step.edgeIdx (pts s step.w')
        let stI' : WeakHingeStateI P C :=
          ⟨step.nxtFace, v, u, step.w', pvI, puI,
           placeThird2DI (ptsI v) (ptsI u) (ptsI step.w') pvI puI (dist3I v u) step.cy⟩
        have hstep_props :
            (∀ s, (stF' s).a = pts s v ∧ (stF' s).b = pts s u ∧ (stF' s).c = pts s step.w') ∧
            ContinuousAt (fun s => (stF' s).pa) 0 ∧
            ContinuousAt (fun s => (stF' s).pb) 0 ∧
            ContinuousAt (fun s => (stF' s).pc) 0 ∧
            Mem2 P (stF' 0).pa pvI ∧ Mem2 P (stF' 0).pb puI ∧
            Mem2 P (stF' 0).pc (placeThird2DI (ptsI v) (ptsI u) (ptsI step.w') pvI puI (dist3I v u) step.cy) ∧
            edgeInFace (u, v) C.faces[stI.fi] ∧
            (∀ s, ∃ w0 : E3, C.faceFinset (pts s) stI.fi = {pts s u, pts s v, w0}) := by
          cases hei : step.edgeIdx with
          | mk ei hlt_ei =>
            interval_cases ei
            · have hu_e : u = stI.a := by simp [u, uv, hei]
              have hv_e : v = stI.b := by simp [v, uv, hei]
              have hpu_e : puI = stI.paI := by simp [puI, uv, hei]
              have hpv_e : pvI = stI.pbI := by simp [pvI, uv, hei]
              refine ⟨fun s => by simp [stF', HingeState.step, hei, habc s, hu_e, hv_e],
                by simpa [stF', HingeState.step, hei] using hcpb,
                by simpa [stF', HingeState.step, hei] using hcpa,
                ?_, by simpa [stF', HingeState.step, hei, hpv_e] using hpb0,
                by simpa [stF', HingeState.step, hei, hpu_e] using hpa0, ?_, ?_, ?_⟩
              · have heq : (fun s => (stF' s).pc) =
                    fun s => placeThird2D (pts s v) (pts s u) (pts s step.w') (stF s).pb (stF s).pa := by
                  funext s; simp [stF', HingeState.step, hei, habc s, hu_e, hv_e]
                rw [heq]; exact continuousAt_placeThird2D (hcont v) (hcont u) (hcont step.w') hcpb hcpa hL0_pos
              · dsimp only [stF', HingeState.step]; rw [hei]
                simp only [(habc 0).1, (habc 0).2.1, ← hu_e, ← hv_e]
                exact mem2_placeThird2D_of_check (hpts0 v) (hpts0 u) (hpts0 step.w')
                  (hpv_e ▸ hpb0) (hpu_e ▸ hpa0) hdist_vu0.1 hcy_chk
              · rw [hu_e, hv_e]
                exact ⟨memFace_of_isCyclicTriple hcyc (Or.inl rfl), memFace_of_isCyclicTriple hcyc (Or.inr (Or.inl rfl))⟩
              · intro s; refine ⟨pts s stI.c, ?_⟩
                rw [hu_e, hv_e]; exact face3_eq_of_isCyclicTriple (pts s) hcyc
            · have hu_e : u = stI.b := by simp [u, uv, hei]
              have hv_e : v = stI.c := by simp [v, uv, hei]
              have hpu_e : puI = stI.pbI := by simp [puI, uv, hei]
              have hpv_e : pvI = stI.pcI := by simp [pvI, uv, hei]
              refine ⟨fun s => by simp [stF', HingeState.step, hei, habc s, hu_e, hv_e],
                by simpa [stF', HingeState.step, hei] using hcpc,
                by simpa [stF', HingeState.step, hei] using hcpb,
                ?_, by simpa [stF', HingeState.step, hei, hpv_e] using hpc0,
                by simpa [stF', HingeState.step, hei, hpu_e] using hpb0, ?_, ?_, ?_⟩
              · have heq : (fun s => (stF' s).pc) =
                    fun s => placeThird2D (pts s v) (pts s u) (pts s step.w') (stF s).pc (stF s).pb := by
                  funext s; simp [stF', HingeState.step, hei, habc s, hu_e, hv_e]
                rw [heq]; exact continuousAt_placeThird2D (hcont v) (hcont u) (hcont step.w') hcpc hcpb hL0_pos
              · dsimp only [stF', HingeState.step]; rw [hei]
                simp only [(habc 0).2.1, (habc 0).2.2, ← hu_e, ← hv_e]
                exact mem2_placeThird2D_of_check (hpts0 v) (hpts0 u) (hpts0 step.w')
                  (hpv_e ▸ hpc0) (hpu_e ▸ hpb0) hdist_vu0.1 hcy_chk
              · rw [hu_e, hv_e]
                exact ⟨memFace_of_isCyclicTriple hcyc (Or.inr (Or.inl rfl)), memFace_of_isCyclicTriple hcyc (Or.inr (Or.inr rfl))⟩
              · intro s; refine ⟨pts s stI.a, ?_⟩
                unfold CapComplex.faceFinset
                rw [hu_e, hv_e, face3_eq_of_isCyclicTriple (pts s) hcyc]
                unfold CutTree.face3; ext z; simp [or_left_comm, or_comm]
            · have hu_e : u = stI.c := by simp [u, uv, hei]
              have hv_e : v = stI.a := by simp [v, uv, hei]
              have hpu_e : puI = stI.pcI := by simp [puI, uv, hei]
              have hpv_e : pvI = stI.paI := by simp [pvI, uv, hei]
              refine ⟨fun s => by simp [stF', HingeState.step, hei, habc s, hu_e, hv_e],
                by simpa [stF', HingeState.step, hei] using hcpa,
                by simpa [stF', HingeState.step, hei] using hcpc,
                ?_, by simpa [stF', HingeState.step, hei, hpv_e] using hpa0,
                by simpa [stF', HingeState.step, hei, hpu_e] using hpc0, ?_, ?_, ?_⟩
              · have heq : (fun s => (stF' s).pc) =
                    fun s => placeThird2D (pts s v) (pts s u) (pts s step.w') (stF s).pa (stF s).pc := by
                  funext s; simp [stF', HingeState.step, hei, habc s, hu_e, hv_e]
                rw [heq]; exact continuousAt_placeThird2D (hcont v) (hcont u) (hcont step.w') hcpa hcpc hL0_pos
              · dsimp only [stF', HingeState.step]; rw [hei]
                simp only [(habc 0).1, (habc 0).2.2, ← hu_e, ← hv_e]
                exact mem2_placeThird2D_of_check (hpts0 v) (hpts0 u) (hpts0 step.w')
                  (hpv_e ▸ hpa0) (hpu_e ▸ hpc0) hdist_vu0.1 hcy_chk
              · rw [hu_e, hv_e]
                exact ⟨memFace_of_isCyclicTriple hcyc (Or.inr (Or.inr rfl)), memFace_of_isCyclicTriple hcyc (Or.inl rfl)⟩
              · intro s; refine ⟨pts s stI.b, ?_⟩
                unfold CapComplex.faceFinset
                rw [hu_e, hv_e, face3_eq_of_isCyclicTriple (pts s) hcyc]
                unfold CutTree.face3; ext z; simp [or_left_comm, or_comm]
        obtain ⟨habc', hcpa', hcpb', hcpc', hpa0', hpb0', hpc0', he_in_fi, hfw0⟩ := hstep_props
        have ih := ih_steps stI' stF' res.1 res.2 hcyc_nxt habc' hcpa' hcpb' hcpc' hpa0' hpb0' hpc0' hrec
        obtain ⟨hes_eq, hes_adj, hcyc_end, habc_end, hcpa_end, hcpb_end, hcpc_end, hpa_end, hpb_end, hpc_end,
          s_rest, hs_rest_pos, hrest_ok⟩ := ih
        -- Continuity at `s = 0` gives `s_step > 0` where `dist (pts s v) (pts s u) > 0` and `triHeight3D > 0`!
        have hL_cont : ContinuousAt (fun s => dist (pts s v) (pts s u)) 0 := (hcont v).dist (hcont u)
        have hh_cont : ContinuousAt (fun s => triHeight3D (pts s v) (pts s u) (pts s step.w')) 0 :=
          continuousAt_triHeight3D (hcont v) (hcont u) (hcont step.w') hL0_pos
        obtain ⟨ε1, hε1, hball1⟩ := Metric.eventually_nhds_iff.mp (hL_cont.eventually (isOpen_Ioi.mem_nhds hL0_pos))
        obtain ⟨ε2, hε2, hball2⟩ := Metric.eventually_nhds_iff.mp (hh_cont.eventually (isOpen_Ioi.mem_nhds hh0_pos))
        let s₁ := min s_rest (min (ε1 / 2) (ε2 / 2))
        have hs₁_pos : 0 < s₁ := lt_min hs_rest_pos (lt_min (by positivity) (by positivity))
        have hu_v_eq : (u, v) = (match step.edgeIdx with
            | ⟨0, _⟩ => (stI.a, stI.b)
            | ⟨1, _⟩ => (stI.b, stI.c)
            | ⟨2, _⟩ => (stI.c, stI.a)) := by
          cases h : step.edgeIdx with | mk val hlt =>
            interval_cases val <;> simp [u, v, uv, h]
        have hadj_uv : primalAdj C.intEdges u v := by
          rcases hadj_vu with h | h; exact Or.inr h; exact Or.inl h
        refine ⟨by dsimp only [weakPathEdgesGo]; rw [← hu_v_eq, hes_eq],
          fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact hadj_uv
            · exact hes_adj e he',
          hcyc_end, habc_end,
          hcpa_end, hcpb_end, hcpc_end, hpa_end, hpb_end, hpc_end, s₁, hs₁_pos, ?_⟩
        intro s hs0 hs1 φ T Φ hface_inj hdev hno hhinged hes_uncut hdet hφa hφb hφc
        have hs_rest : s ≤ s_rest := le_trans hs1 (min_le_left _ _)
        have hL_s : 0 < dist (pts s v) (pts s u) := hball1 (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]
          have := le_trans hs1 (le_trans (min_le_right _ _) (min_le_left _ _)); linarith)
        have hh_s : 0 < triHeight3D (pts s v) (pts s u) (pts s step.w') := hball2 (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]
          have := le_trans hs1 (le_trans (min_le_right _ _) (min_le_right _ _)); linarith)
        have hvu_ne : pts s v ≠ pts s u := fun h => by rw [h, dist_self] at hL_s; exact lt_irrefl 0 hL_s
        obtain ⟨k, hkT, hk_uv⟩ := hes_uncut (u, v) (List.mem_cons_self ..)
        have he_k_fi : edgeInFace C.intEdges[k] C.faces[stI.fi] := by
          rcases hk_uv with h | h; rw [h]; exact he_in_fi; rw [h]; exact ⟨he_in_fi.2, he_in_fi.1⟩
        have he_k_nxt : edgeInFace C.intEdges[k] C.faces[step.nxtFace] := by
          have hvu_nxt : edgeInFace (v, u) C.faces[step.nxtFace] :=
            ⟨memFace_of_isCyclicTriple hcyc_nxt (Or.inl rfl), memFace_of_isCyclicTriple hcyc_nxt (Or.inr (Or.inl rfl))⟩
          rcases hk_uv with h | h; rw [h]; exact ⟨hvu_nxt.2, hvu_nxt.1⟩; rw [h]; exact hvu_nxt
        have hH_fi_nxt : Hinged φ (C.faceFinset (pts s) stI.fi) (C.faceFinset (pts s) step.nxtFace) := by
          have h1 := (C.edgeInFace_iff_eq_face1_or_face2 k stI.fi).mp he_k_fi
          have h2 := (C.edgeInFace_iff_eq_face1_or_face2 k step.nxtFace).mp he_k_nxt
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hne_f
          · rw [h1, h2]; exact hhinged k hkT
          · rw [h1, h2]; exact hinged_symm φ (hhinged k hkT)
          · exact absurd (h1.trans h2.symm) hne_f
        have hne_fin : C.faceFinset (pts s) stI.fi ≠ C.faceFinset (pts s) step.nxtFace :=
          fun h => hne_f (hface_inj h)
        have hf_eq : C.faceFinset (pts s) stI.fi = {(stF s).a, (stF s).b, (stF s).c} := by
          rw [(habc s).1, (habc s).2.1, (habc s).2.2]; exact face3_eq_of_isCyclicTriple (pts s) hcyc
        have hg_eq : C.faceFinset (pts s) step.nxtFace = {pts s v, pts s u, pts s step.w'} :=
          face3_eq_of_isCyclicTriple (pts s) hcyc_nxt
        obtain ⟨w0, hfw0_s⟩ := hfw0 s
        have ⟨hφ_u, hφ_v⟩ := hinged_shared_edge_eq_w hfw0_s hg_eq hne_fin hvu_ne.symm hH_fi_nxt
        have hprop := hinge_state_step_propagate hdev hno Φ (stF s) step.edgeIdx (pts s step.w')
          (hf_eq ▸ cap_faceFinset_mem C (pts s) stI.fi) hdet
          (by rw [← hf_eq, (habc s).1]; exact hφa)
          (by rw [← hf_eq, (habc s).2.1]; exact hφb)
          (by rw [← hf_eq, (habc s).2.2]; exact hφc)
          (by rw [(habc' s).1, (habc' s).2.1, (habc' s).2.2, ← hg_eq]; exact cap_faceFinset_mem C (pts s) step.nxtFace)
          (by rw [(habc' s).1, (habc' s).2.1, (habc' s).2.2, ← hf_eq, ← hg_eq]; exact hne_fin)
          (by rw [(habc' s).1, (habc' s).2.1, (habc' s).2.2, ← hf_eq, ← hg_eq]; exact hφ_v)
          (by rw [(habc' s).1, (habc' s).2.1, (habc' s).2.2, ← hf_eq, ← hg_eq]; exact hφ_u)
          (by rw [(habc' s).1, (habc' s).2.1]; exact hL_s)
          (by rw [(habc' s).1, (habc' s).2.1, (habc' s).2.2]; exact hh_s)
        exact hrest_ok s hs0 hs_rest φ T Φ hface_inj hdev hno hhinged
          (fun e he => hes_uncut e (List.mem_cons_of_mem _ he)) hprop.1
          (by have h := hprop.2.1; rw [(habc' s).1, (habc' s).2.1, (habc' s).2.2, ← hg_eq] at h; exact h)
          (by have h := hprop.2.2.1; rw [(habc' s).1, (habc' s).2.1, (habc' s).2.2, ← hg_eq] at h; exact h)
          (by have h := hprop.2.2.2; rw [(habc' s).1, (habc' s).2.1, (habc' s).2.2, ← hg_eq] at h; exact h)

/-- Soundness of a single `WeakPathCert` near `s = 0`:
for all `s ∈ [0, s_p]`, in ANY non-overlapping development with rim forest `par` and hinged dual tree `T`,
at least one edge of `weakPathEdges cert` must be cut by `par`! -/
theorem weakPathCert_sound_near_zero {P : ℕ} (C : CapComplex)
    (pts : ℝ → Fin C.n → E3) (hcont : ∀ v : Fin C.n, ContinuousAt (fun s => pts s v) 0)
    (ptsI : Fin C.n → Pt3I P) (dist3I : Fin C.n → Fin C.n → Ival P)
    (hpts0 : ∀ v : Fin C.n, Mem3 P (pts 0 v) (ptsI v))
    (hbasic : checkWeakGeomBasic C ptsI dist3I = true)
    (cert : WeakPathCert P C)
    (hcert : checkWeakPathCert C ptsI dist3I cert = true) :
    ∃ s_p > 0, ∀ s, 0 ≤ s → s ≤ s_p →
      ∀ (φ : Finset E3 → E3 → E2) (par : Fin C.n → Fin C.n) (T : Finset C.EdgeIdx),
        Function.Injective (C.faceFinset (pts s)) →
        IsDevelopment (C.faceFinsets (pts s)) φ →
        ¬ Overlaps (C.faceFinsets (pts s)) φ →
        C.IsRimForest par →
        (∀ k ∈ T, Hinged φ (C.faceFinset (pts s) (C.face1 k)) (C.faceFinset (pts s) (C.face2 k))) →
        (∀ k : C.EdgeIdx, k ∉ T ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1) →
        ∃ e ∈ weakPathEdges cert,
          (C.nRim ≤ e.1.val ∧ par e.1 = e.2) ∨ (C.nRim ≤ e.2.val ∧ par e.2 = e.1) := by
  -- Unpack `hbasic`
  unfold checkWeakGeomBasic at hbasic
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hbasic
  obtain ⟨⟨_, hfacesOk⟩, hedgesOk⟩ := hbasic
  have hdist_adj : ∀ u v : Fin C.n, primalAdj C.intEdges u v →
      Mem P (dist (pts 0 u) (pts 0 v)) (dist3I u v) ∧ 0 < (dist3I u v).lo := by
    intro u v hadj
    rcases hadj with h | h
    · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h
      have hke := hedgesOk ⟨k, hk⟩ (List.mem_finRange _)
      change ((0 < (dist3I C.intEdges[k].1 C.intEdges[k].2).lo ∧ 0 < (dist3I C.intEdges[k].2 C.intEdges[k].1).lo) ∧
        checkDist3I (ptsI C.intEdges[k].1) (ptsI C.intEdges[k].2) (dist3I C.intEdges[k].1 C.intEdges[k].2) = true) ∧
        checkDist3I (ptsI C.intEdges[k].2) (ptsI C.intEdges[k].1) (dist3I C.intEdges[k].2 C.intEdges[k].1) = true at hke
      rw [heq] at hke
      exact ⟨mem_dist3_of_check (hpts0 u) (hpts0 v) hke.1.2, hke.1.1.1⟩
    · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h
      have hke := hedgesOk ⟨k, hk⟩ (List.mem_finRange _)
      change ((0 < (dist3I C.intEdges[k].1 C.intEdges[k].2).lo ∧ 0 < (dist3I C.intEdges[k].2 C.intEdges[k].1).lo) ∧
        checkDist3I (ptsI C.intEdges[k].1) (ptsI C.intEdges[k].2) (dist3I C.intEdges[k].1 C.intEdges[k].2) = true) ∧
        checkDist3I (ptsI C.intEdges[k].2) (ptsI C.intEdges[k].1) (dist3I C.intEdges[k].2 C.intEdges[k].1) = true at hke
      rw [heq] at hke
      exact ⟨mem_dist3_of_check (hpts0 u) (hpts0 v) hke.2, hke.1.1.2⟩
  have hheight_all0 : ∀ fi : C.FaceIdx,
      0 < triHeight3D (pts 0 C.faces[fi].1) (pts 0 C.faces[fi].2.1) (pts 0 C.faces[fi].2.2) ∧
      0 < triHeight3D (pts 0 C.faces[fi].2.1) (pts 0 C.faces[fi].2.2) (pts 0 C.faces[fi].1) ∧
      0 < triHeight3D (pts 0 C.faces[fi].2.2) (pts 0 C.faces[fi].1) (pts 0 C.faces[fi].2.1) := by
    intro fi
    have hf := hfacesOk fi (List.mem_finRange fi)
    obtain ⟨⟨⟨⟨⟨⟨⟨hd1, hd2, hd3, _, _, _, hhsq⟩, hc1⟩, hc2⟩, hc3⟩, _⟩, _⟩, _⟩ := hf
    have hL1 := (mem_dist3_of_check (hpts0 _) (hpts0 _) hc1).pos_of_lo_pos hd1
    have hL2 := (mem_dist3_of_check (hpts0 _) (hpts0 _) hc2).pos_of_lo_pos hd2
    have hL3 := (mem_dist3_of_check (hpts0 _) (hpts0 _) hc3).pos_of_lo_pos hd3
    have h1 := triHeight3D_pos_of_hsq (hpts0 _) (hpts0 _) (hpts0 _) hL1 hhsq
    have h2 := triHeight3D_pos_cyclic hL1 hL2 h1
    have h3 := triHeight3D_pos_cyclic hL2 hL3 h2
    exact ⟨h1, h2, h3⟩
  -- Unpack `hcert`
  unfold checkWeakPathCert at hcert
  dsimp only at hcert
  set a0 := C.faces[cert.f0].1
  set b0 := C.faces[cert.f0].2.1
  set c0 := C.faces[cert.f0].2.2
  by_cases hbad : ((cert.f0 == cert.fEnd) || !decide (0 < cert.L0.lo) ||
     !checkDist3I (ptsI a0) (ptsI b0) cert.L0 ||
     !checkPlaceThird2DCy (ptsI a0) (ptsI b0) (ptsI c0) cert.L0 cert.cy0) = true
  · rw [if_pos hbad] at hcert; cases hcert
  · rw [if_neg hbad] at hcert
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, not_or, not_ne_iff,
      decide_eq_false_iff_not, not_not, decide_eq_true_eq] at hbad
    have hne_f0_end : cert.f0 ≠ cert.fEnd := fun h => hbad.1.1.1 (beq_iff_eq.mpr h)
    have hL0_lo : 0 < cert.L0.lo := hbad.1.1.2
    have hL0_chk : checkDist3I (ptsI a0) (ptsI b0) cert.L0 = true := hbad.1.2
    have hcy0_chk : checkPlaceThird2DCy (ptsI a0) (ptsI b0) (ptsI c0) cert.L0 cert.cy0 = true := hbad.2
    let pa0I : Pt2I P := (Ival.zero P, Ival.zero P)
    let pb0I : Pt2I P := (cert.L0, Ival.zero P)
    let pc0I : Pt2I P := placeThird2DI (ptsI a0) (ptsI b0) (ptsI c0) pa0I pb0I cert.L0 cert.cy0
    let st0I : WeakHingeStateI P C := ⟨cert.f0, a0, b0, c0, pa0I, pb0I, pc0I⟩
    cases hrun : runWeakHingeI C ptsI dist3I st0I cert.steps with
    | none => rw [hrun] at hcert; cases hcert
    | some res =>
      rw [hrun] at hcert
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcert
      obtain ⟨hEnd_eq, hα0, hβ0, hαβ1, hdT0, hdL0, hd10, hd20, hd30⟩ := hcert
      have hL0_mem : Mem P (dist (pts 0 a0) (pts 0 b0)) cert.L0 :=
        mem_dist3_of_check (hpts0 a0) (hpts0 b0) hL0_chk
      have hL0_pos : 0 < dist (pts 0 a0) (pts 0 b0) := hL0_mem.pos_of_lo_pos hL0_lo
      -- Define continuous base state `stF0 s`
      let stF0 : ℝ → HingeState := fun s =>
        let pa := mkE2 0 0
        let pb := mkE2 (dist (pts s a0) (pts s b0)) 0
        let pc := placeThird2D (pts s a0) (pts s b0) (pts s c0) pa pb
        ⟨pts s a0, pts s b0, pts s c0, pa, pb, pc⟩
      have hcpa0 : ContinuousAt (fun s => (stF0 s).pa) 0 := continuousAt_const
      have hcpb0 : ContinuousAt (fun s => (stF0 s).pb) 0 :=
        continuousAt_mkE2 ((hcont a0).dist (hcont b0)) continuousAt_const
      have hcpc0 : ContinuousAt (fun s => (stF0 s).pc) 0 :=
        continuousAt_placeThird2D (hcont a0) (hcont b0) (hcont c0) hcpa0 hcpb0 hL0_pos
      have hpa0_m : Mem2 P (stF0 0).pa pa0I := ⟨mem_zero P, mem_zero P⟩
      have hpb0_m : Mem2 P (stF0 0).pb pb0I := ⟨hL0_mem, mem_zero P⟩
      have hpc0_m : Mem2 P (stF0 0).pc pc0I :=
        mem2_placeThird2D_of_check (hpts0 a0) (hpts0 b0) (hpts0 c0) hpa0_m hpb0_m hL0_mem hcy0_chk
      have hcyc0 : isCyclicTriple C.faces[cert.f0] a0 b0 c0 = true := by simp [isCyclicTriple, a0, b0, c0]
      obtain ⟨hes_eq, hes_adj, hcyc_end, habc_end, hcpa_end, hcpb_end, hcpc_end,
        hpa_end, hpb_end, hpc_end, s₁, hs₁_pos, hsteps_ok⟩ :=
        runWeakHingeI_sound_near_zero C pts hcont ptsI dist3I hpts0 hdist_adj hheight_all0
          cert.steps st0I stF0 res.1 res.2 hcyc0 (fun _ => ⟨rfl, rfl, rfl⟩)
          hcpa0 hcpb0 hcpc0 hpa0_m hpb0_m hpc0_m hrun
      -- Evaluate witness point `q(s)` and the 5 determinants at `s = 0` and lift by continuity!
      set α : ℝ := (cert.α : ℝ) / (2 : ℝ) ^ P
      set β : ℝ := (cert.β : ℝ) / (2 : ℝ) ^ P
      have hα_m : Mem P α (Ival.pt P cert.α) := mem_pt P cert.α
      have hβ_m : Mem P β (Ival.pt P cert.β) := mem_pt P cert.β
      have hα_nn : 0 ≤ α := hα_m.nonneg_of_lo_nonneg hα0
      have hβ_nn : 0 ≤ β := hβ_m.nonneg_of_lo_nonneg hβ0
      have hαβ_le : α + β ≤ 1 := (hα_m.add hβ_m).le_of_hi_le_lo (mem_one P) hαβ1
      let stEndF : ℝ → HingeState := fun s => evalWeakSteps (pts s) (stF0 s) cert.steps
      let qF : ℝ → E2 := fun s => (1 - α - β) • (stEndF s).pa + α • (stEndF s).pb + β • (stEndF s).pc
      have hcq : ContinuousAt qF 0 :=
        ((hcpa_end.const_smul (1 - α - β)).add (hcpb_end.const_smul α)).add (hcpc_end.const_smul β)
      have hq0_m : Mem2 P (qF 0) (
          (((((Ival.one P).sub (Ival.pt P cert.α)).sub (Ival.pt P cert.β)).mul res.1.paI.1).add
            ((Ival.pt P cert.α).mul res.1.pbI.1)).add ((Ival.pt P cert.β).mul res.1.pcI.1),
          (((((Ival.one P).sub (Ival.pt P cert.α)).sub (Ival.pt P cert.β)).mul res.1.paI.2).add
            ((Ival.pt P cert.α).mul res.1.pbI.2)).add ((Ival.pt P cert.β).mul res.1.pcI.2)) := by
        have hw0_m := ((mem_one P).sub hα_m).sub hβ_m
        have hx0 : qF 0 0 = (1 - α - β) * (stEndF 0).pa 0 + α * (stEndF 0).pb 0 + β * (stEndF 0).pc 0 := by
          dsimp only [qF]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hy0 : qF 0 1 = (1 - α - β) * (stEndF 0).pa 1 + α * (stEndF 0).pb 1 + β * (stEndF 0).pc 1 := by
          dsimp only [qF]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        refine ⟨?_, ?_⟩
        · rw [hx0]; exact ((hw0_m.mul hpa_end.1).add (hα_m.mul hpb_end.1)).add (hβ_m.mul hpc_end.1)
        · rw [hy0]; exact ((hw0_m.mul hpa_end.2).add (hα_m.mul hpb_end.2)).add (hβ_m.mul hpc_end.2)
      have hdT_pos0 : 0 < det2 (stF0 0).pa (stF0 0).pb (stF0 0).pc :=
        (mem_det2I hpa0_m hpb0_m hpc0_m).pos_of_lo_pos hdT0
      have hdL_pos0 : 0 < det2 (stEndF 0).pa (stEndF 0).pb (stEndF 0).pc :=
        (mem_det2I hpa_end hpb_end hpc_end).pos_of_lo_pos hdL0
      have hd1_pos0 : 0 < det2 (stF0 0).pa (stF0 0).pb (qF 0) :=
        (mem_det2I hpa0_m hpb0_m hq0_m).pos_of_lo_pos hd10
      have hd2_pos0 : 0 < det2 (stF0 0).pb (stF0 0).pc (qF 0) :=
        (mem_det2I hpb0_m hpc0_m hq0_m).pos_of_lo_pos hd20
      have hd3_pos0 : 0 < det2 (stF0 0).pc (stF0 0).pa (qF 0) :=
        (mem_det2I hpc0_m hpa0_m hq0_m).pos_of_lo_pos hd30
      -- Lift `L0 > 0`, `triHeight3D f0 > 0`, and all 5 determinants `> 0` to `[0, s_p]`!
      have hL0_cont : ContinuousAt (fun s => dist (pts s a0) (pts s b0)) 0 := (hcont a0).dist (hcont b0)
      have hh0_cont : ContinuousAt (fun s => triHeight3D (pts s a0) (pts s b0) (pts s c0)) 0 :=
        continuousAt_triHeight3D (hcont a0) (hcont b0) (hcont c0) hL0_pos
      have hh0_pos0 : 0 < triHeight3D (pts 0 a0) (pts 0 b0) (pts 0 c0) := (hheight_all0 cert.f0).1
      obtain ⟨e0, he0, hb0⟩ := Metric.eventually_nhds_iff.mp (hL0_cont.eventually (isOpen_Ioi.mem_nhds hL0_pos))
      obtain ⟨eh, heh, hbh⟩ := Metric.eventually_nhds_iff.mp (hh0_cont.eventually (isOpen_Ioi.mem_nhds hh0_pos0))
      obtain ⟨eT, heT, hbT⟩ := Metric.eventually_nhds_iff.mp
        ((continuousAt_det2 hcpa0 hcpb0 hcpc0).eventually (isOpen_Ioi.mem_nhds hdT_pos0))
      obtain ⟨eL, heL, hbL⟩ := Metric.eventually_nhds_iff.mp
        ((continuousAt_det2 hcpa_end hcpb_end hcpc_end).eventually (isOpen_Ioi.mem_nhds hdL_pos0))
      obtain ⟨e1, he1, hb1⟩ := Metric.eventually_nhds_iff.mp
        ((continuousAt_det2 hcpa0 hcpb0 hcq).eventually (isOpen_Ioi.mem_nhds hd1_pos0))
      obtain ⟨e2, he2, hb2⟩ := Metric.eventually_nhds_iff.mp
        ((continuousAt_det2 hcpb0 hcpc0 hcq).eventually (isOpen_Ioi.mem_nhds hd2_pos0))
      obtain ⟨e3, he3, hb3⟩ := Metric.eventually_nhds_iff.mp
        ((continuousAt_det2 hcpc0 hcpa0 hcq).eventually (isOpen_Ioi.mem_nhds hd3_pos0))
      let s_p := min s₁ (min (e0 / 2) (min (eh / 2) (min (eT / 2) (min (eL / 2) (min (e1 / 2) (min (e2 / 2) (e3 / 2)))))))
      have hs_p_pos : 0 < s_p :=
        lt_min hs₁_pos (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
          (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))))
      refine ⟨s_p, hs_p_pos, fun s hs0 hsp φ par T hface_inj hdev hno hrim hhinged hcompl => ?_⟩
      by_contra hnone
      push Not at hnone
      -- Every edge of `res.2` is uncut (lies in `T`)!
      have hes_T : ∀ e ∈ res.2, ∃ k ∈ T, C.intEdges[k] = (e.1, e.2) ∨ C.intEdges[k] = (e.2, e.1) := by
        intro e he
        have he_path : e ∈ weakPathEdges cert := by unfold weakPathEdges; dsimp only; rw [← hes_eq]; exact he
        have hnot_cut := hnone e he_path
        have hadj_e := hes_adj e he
        have hne_e : e.1 ≠ e.2 := by
          have hd := hdist_adj e.1 e.2 hadj_e
          have hpos := hd.1.pos_of_lo_pos hd.2
          intro heq; rw [heq, dist_self] at hpos; exact lt_irrefl 0 hpos
        have hnot1 : par e.1 ≠ e.2 := by
          by_cases h1 : C.nRim ≤ e.1.val
          · exact hnot_cut.1 h1
          · rw [hrim.1 e.1 (Nat.lt_of_not_le h1)]; exact hne_e
        have hnot2 : par e.2 ≠ e.1 := by
          by_cases h2 : C.nRim ≤ e.2.val
          · exact hnot_cut.2 h2
          · rw [hrim.1 e.2 (Nat.lt_of_not_le h2)]; exact hne_e.symm
        rcases hadj_e with hmem | hmem
        · obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
          have hkT : ⟨k, hk⟩ ∈ T := by
            by_contra hnotT
            have hc := (hcompl ⟨k, hk⟩).mp hnotT
            change par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1 at hc
            rw [hkeq] at hc
            exact hc.elim hnot1 hnot2
          exact ⟨⟨k, hk⟩, hkT, Or.inl hkeq⟩
        · obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
          have hkT : ⟨k, hk⟩ ∈ T := by
            by_contra hnotT
            have hc := (hcompl ⟨k, hk⟩).mp hnotT
            change par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1 at hc
            rw [hkeq] at hc
            exact hc.elim hnot2 hnot1
          exact ⟨⟨k, hk⟩, hkT, Or.inr hkeq⟩
      have hs_s1 : s ≤ s₁ := le_trans hsp (min_le_left _ _)
      have hball_of : ∀ {e : ℝ}, s ≤ e / 2 → 0 < e → dist s 0 < e := fun hle he => by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]; linarith
      have hL0_s : 0 < dist (pts s a0) (pts s b0) :=
        hb0 (hball_of (le_trans hsp (le_trans (min_le_right _ _) (min_le_left _ _))) he0)
      have hh0_s : 0 < triHeight3D (pts s a0) (pts s b0) (pts s c0) :=
        hbh (hball_of (le_trans hsp (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))) heh)
      have hdT_s : 0 < det2 (stF0 s).pa (stF0 s).pb (stF0 s).pc :=
        hbT (hball_of (le_trans hsp (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (min_le_left _ _))))) heT)
      have hdL_s : 0 < det2 (stEndF s).pa (stEndF s).pb (stEndF s).pc :=
        hbL (hball_of (le_trans hsp (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))) heL)
      have hd1_s : 0 < det2 (stF0 s).pa (stF0 s).pb (qF s) :=
        hb1 (hball_of (le_trans hsp (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
            (le_trans (min_le_right _ _) (min_le_left _ _))))))) he1)
      have hd2_s : 0 < det2 (stF0 s).pb (stF0 s).pc (qF s) :=
        hb2 (hball_of (le_trans hsp (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
            (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))))) he2)
      have hd3_s : 0 < det2 (stF0 s).pc (stF0 s).pa (qF s) :=
        hb3 (hball_of (le_trans hsp (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
            (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))))))) he3)
      -- Orient `φ` on `cert.f0` (reflecting across the x-axis if `det2 < 0`).
      set F0 := C.faceFinset (pts s) cert.f0
      have hF0_mem : F0 ∈ C.faceFinsets (pts s) := cap_faceFinset_mem C (pts s) cert.f0
      have hF0_eq : F0 = {pts s a0, pts s b0, pts s c0} := rfl
      have hda_mem : pts s a0 ∈ F0 := by rw [hF0_eq]; simp
      have hdb_mem : pts s b0 ∈ F0 := by rw [hF0_eq]; simp
      have hdc_mem : pts s c0 ∈ F0 := by rw [hF0_eq]; simp
      have hdist_ab : dist (φ F0 (pts s a0)) (φ F0 (pts s b0)) = dist (pts s a0) (pts s b0) :=
        hdev F0 hF0_mem _ hda_mem _ hdb_mem
      have hdist_ac : dist (φ F0 (pts s a0)) (φ F0 (pts s c0)) = dist (pts s a0) (pts s c0) :=
        hdev F0 hF0_mem _ hda_mem _ hdc_mem
      have hdist_bc : dist (φ F0 (pts s b0)) (φ F0 (pts s c0)) = dist (pts s b0) (pts s c0) :=
        hdev F0 hF0_mem _ hdb_mem _ hdc_mem
      have hdet_φ_ne : det2 (φ F0 (pts s a0)) (φ F0 (pts s b0)) (φ F0 (pts s c0)) ≠ 0 := by
        set pa := φ F0 (pts s a0); set pb := φ F0 (pts s b0); set pc := φ F0 (pts s c0)
        set Qa := pts s a0; set Qb := pts s b0; set Qc := pts s c0
        have h2d_ab : (pb 0 - pa 0) ^ 2 + (pb 1 - pa 1) ^ 2 = dist Qa Qb ^ 2 := by
          rw [← hdist_ab, dist_comm, e2_dist_sq]
        have h2d_ac : (pc 0 - pa 0) ^ 2 + (pc 1 - pa 1) ^ 2 = dist Qa Qc ^ 2 := by
          rw [← hdist_ac, dist_comm, e2_dist_sq]
        have h2d_bc : (pc 0 - pb 0) ^ 2 + (pc 1 - pb 1) ^ 2 = dist Qb Qc ^ 2 := by
          rw [← hdist_bc, dist_comm, e2_dist_sq]
        have h3d_ab : ‖Qb - Qa‖ ^ 2 = dist Qa Qb ^ 2 := by rw [dist_comm, dist_eq_norm]
        have h3d_ac : ‖Qc - Qa‖ ^ 2 = dist Qa Qc ^ 2 := by rw [dist_comm, dist_eq_norm]
        have h3d_bc : ‖Qc - Qb‖ ^ 2 = dist Qb Qc ^ 2 := by rw [dist_comm, dist_eq_norm]
        have hdot3 : 2 * inner ℝ (Qc - Qa) (Qb - Qa) = dist Qa Qc ^ 2 + dist Qa Qb ^ 2 - dist Qb Qc ^ 2 := by
          have hsub : Qc - Qb = (Qc - Qa) - (Qb - Qa) := by abel
          have := norm_sub_sq_real (Qc - Qa) (Qb - Qa)
          rw [← hsub, h3d_bc, h3d_ac, h3d_ab] at this; linarith
        have hdot2 : (pb 0 - pa 0) * (pc 0 - pa 0) + (pb 1 - pa 1) * (pc 1 - pa 1) =
            inner ℝ (Qc - Qa) (Qb - Qa) := by
          have hsq : ((pc 0 - pa 0) - (pb 0 - pa 0)) ^ 2 + ((pc 1 - pa 1) - (pb 1 - pa 1)) ^ 2 =
              dist Qb Qc ^ 2 := by convert h2d_bc using 2 <;> ring
          linarith [h2d_ab, h2d_ac, hsq, hdot3]
        have hdet_sq : det2 pa pb pc ^ 2 = dist Qa Qb ^ 2 * triHeight3D Qa Qb Qc ^ 2 := by
          have hLne : dist Qa Qb ≠ 0 := hL0_s.ne'
          have hht_sq : triHeight3D Qa Qb Qc ^ 2 =
              ‖Qc - Qa‖ ^ 2 - (inner ℝ (Qc - Qa) (Qb - Qa) / dist Qa Qb) ^ 2 :=
            Real.sq_sqrt (triHeight3D_sq_nonneg Qa Qb Qc hL0_s)
          rw [hht_sq, div_pow, mul_sub, mul_div_cancel₀ _ (pow_ne_zero 2 hLne), h3d_ac]
          unfold det2
          calc ((pb 0 - pa 0) * (pc 1 - pa 1) - (pb 1 - pa 1) * (pc 0 - pa 0)) ^ 2
              = ((pb 0 - pa 0) ^ 2 + (pb 1 - pa 1) ^ 2) * ((pc 0 - pa 0) ^ 2 + (pc 1 - pa 1) ^ 2) -
                ((pb 0 - pa 0) * (pc 0 - pa 0) + (pb 1 - pa 1) * (pc 1 - pa 1)) ^ 2 := by ring
            _ = dist Qa Qb ^ 2 * dist Qa Qc ^ 2 - inner ℝ (Qc - Qa) (Qb - Qa) ^ 2 := by
                rw [h2d_ab, h2d_ac, hdot2]
        intro h0
        rw [h0, zero_pow (by decide : 2 ≠ 0)] at hdet_sq
        have hpos : 0 < dist Qa Qb ^ 2 * triHeight3D Qa Qb Qc ^ 2 := by positivity
        linarith
      have horient : ∃ φ' : Finset E3 → E3 → E2,
          IsDevelopment (C.faceFinsets (pts s)) φ' ∧
          ¬ Overlaps (C.faceFinsets (pts s)) φ' ∧
          (∀ k ∈ T, Hinged φ' (C.faceFinset (pts s) (C.face1 k)) (C.faceFinset (pts s) (C.face2 k))) ∧
          0 < det2 (φ' F0 (pts s a0)) (φ' F0 (pts s b0)) (φ' F0 (pts s c0)) := by
        rcases lt_or_gt_of_ne hdet_φ_ne with hneg | hpos
        · refine ⟨reflectXDev φ, reflectXDev_isDevelopment hdev, reflectXDev_not_overlaps hno,
            fun k hk => reflectXDev_hinged (hhinged k hk), ?_⟩
          have hdet_ref : det2 (reflectXDev φ F0 (pts s a0)) (reflectXDev φ F0 (pts s b0)) (reflectXDev φ F0 (pts s c0)) =
              -det2 (φ F0 (pts s a0)) (φ F0 (pts s b0)) (φ F0 (pts s c0)) := by
            unfold reflectXDev det2 reflectX; simp only [mkE2_apply_zero, mkE2_apply_one]; ring
          linarith
        · exact ⟨φ, hdev, hno, hhinged, hpos⟩
      obtain ⟨φ', hdev', hno', hhinged', hdet_φ'⟩ := horient
      -- Match `stF0 s` to `φ' F0` via a `Rigid2D` motion `Φ`!
      have hst0_ab : dist (stF0 s).pa (stF0 s).pb = dist (pts s a0) (pts s b0) := by
        have hsq : dist (stF0 s).pa (stF0 s).pb ^ 2 = dist (pts s a0) (pts s b0) ^ 2 := by
          rw [e2_dist_sq]; simp [stF0]
        nlinarith [dist_nonneg (x := (stF0 s).pa) (y := (stF0 s).pb), dist_nonneg (x := pts s a0) (y := pts s b0)]
      have hst0_ac : dist (stF0 s).pa (stF0 s).pc = dist (pts s a0) (pts s c0) := by
        rw [dist_comm, dist_comm (pts s a0)]; exact placeThird2D_dist_left _ _ _ _ _ hst0_ab hL0_s
      have hst0_bc : dist (stF0 s).pb (stF0 s).pc = dist (pts s b0) (pts s c0) := by
        rw [dist_comm, dist_comm (pts s b0)]; exact placeThird2D_dist_right _ _ _ _ _ hst0_ab hL0_s
      obtain ⟨Φ, hΦa, hΦb, hΦc⟩ := exists_rigid_between_triangles hL0_s
        hst0_ab hst0_ac hst0_bc
        (hdev' F0 hF0_mem _ hda_mem _ hdb_mem)
        (hdev' F0 hF0_mem _ hda_mem _ hdc_mem)
        (hdev' F0 hF0_mem _ hdb_mem _ hdc_mem)
        hdT_s hdet_φ'
      -- Propagate `Φ` along `cert.steps` to `res.1.fi = cert.fEnd`!
      obtain ⟨_, hφEnd_a, hφEnd_b, hφEnd_c⟩ := hsteps_ok s hs0 hs_s1 φ' T Φ hface_inj hdev' hno'
        hhinged' hes_T hdT_s hΦa.symm hΦb.symm hΦc.symm
      -- Contradict `hno'` via `overlaps_of_general_tri_witness`!
      apply hno'
      have hEnd_mem : C.faceFinset (pts s) res.1.fi ∈ C.faceFinsets (pts s) :=
        cap_faceFinset_mem C (pts s) res.1.fi
      have hne_fin : F0 ≠ C.faceFinset (pts s) res.1.fi := fun h =>
        hne_f0_end (hface_inj h |>.trans hEnd_eq)
      have hEnd_eq_set : C.faceFinset (pts s) res.1.fi =
          {pts s res.1.a, pts s res.1.b, pts s res.1.c} :=
        face3_eq_of_isCyclicTriple (pts s) hcyc_end
      exact overlaps_of_general_tri_witness hF0_mem hEnd_mem hne_fin hF0_eq hEnd_eq_set Φ
        hΦa.symm hΦb.symm hΦc.symm hφEnd_a hφEnd_b hφEnd_c
        (by rw [Φ.det2_apply]; exact hdT_s) hdL_s hα_nn hβ_nn hαβ_le
        (by rw [Φ.det2_apply]; exact hd1_s)
        (by rw [Φ.det2_apply]; exact hd2_s)
        (by rw [Φ.det2_apply]; exact hd3_s)

/-! ### Weak-Cap Pure-RUP LRAT Clause Checker & `weakCap_no_isNet_near_zero` -/

/-- SAT variable for a weak-cap rim-forest refutation: parent `P(z, w)` or strict descendant `D(z, x)`. -/
inductive WeakVar (C : CapComplex) where
  | varP (z w : Fin C.n)
  | varD (z x : Fin C.n)
  deriving DecidableEq

open Classical in
/-- Evaluate a `WeakVar C` on a rim-rooted forest `par : Fin C.n → Fin C.n`. -/
@[expose] noncomputable def evalWeakVar (C : CapComplex) (par : Fin C.n → Fin C.n) :
    WeakVar C → Bool
  | .varP z w => decide (par z = w)
  | .varD z x => decide (FinGraph.IsAncestor C.rimVerts par x z ∧ z ≠ x)

/-- Valuation `ℕ → Bool` induced by `par` and variable decoder `varOf`. -/
@[expose] noncomputable def valOfWeakForest (C : CapComplex)
    (varOf : ℕ → Option (WeakVar C)) (par : Fin C.n → Fin C.n) : ℕ → Bool :=
  fun v => match varOf v with
    | some av => evalWeakVar C par av
    | none => false

/-- Check whether `lits` contains the positive literal `+P(u, v)`. -/
@[expose] def hasPosP {C : CapComplex} (varOf : ℕ → Option (WeakVar C))
    (lits : List ℕ) (u v : Fin C.n) : Bool :=
  lits.any fun l =>
    Nat.beq (l % 2) 0 && match varOf (l / 2) with
      | some (.varP u' v') => u' == u && v' == v
      | _ => false

/-- Check whether `lits` covers a weak-cap overlapping path `cert` (for every crossed primal edge
`(u, v)`, both interior-sourced orientations appear positively in `lits`). -/
@[expose] def coversWeakPath {P : ℕ} {C : CapComplex}
    (varOf : ℕ → Option (WeakVar C)) (lits : List ℕ) (cert : WeakPathCert P C) : Bool :=
  (weakPathEdges cert).all fun e =>
    (if C.nRim ≤ e.1.val then hasPosP varOf lits e.1 e.2 else true) &&
    (if C.nRim ≤ e.2.val then hasPosP varOf lits e.2 e.1 else true)

/-- Pure-kernel checker for structural 2-literal and 3-literal weak-cap rim-forest clauses. -/
@[expose] def checkWeakStruct (C : CapComplex)
    (varOf : ℕ → Option (WeakVar C)) : List ℕ → Bool
  | [l0, l1] =>
    match Nat.beq (l0 % 2) 0, varOf (l0 / 2), Nat.beq (l1 % 2) 0, varOf (l1 / 2) with
    | false, some (.varP z w), false, some (.varP z' w') =>
      (z == z') && (w != w')
    | false, some (.varP z w), false, some (.varD z' x) =>
      ((z == z') && decide (w.val < C.nRim) && decide (C.nRim ≤ x.val)) ||
      (decide (C.nRim ≤ z.val) && (z' == w) && (x == z))
    | false, some (.varP z w), true, some (.varD z' w') =>
      decide (C.nRim ≤ z.val) && (z == z') && (w == w') && (z != w)
    | _, _, _, _ => false
  | [l0, l1, l2] =>
    match Nat.beq (l0 % 2) 0, varOf (l0 / 2),
          Nat.beq (l1 % 2) 0, varOf (l1 / 2),
          Nat.beq (l2 % 2) 0, varOf (l2 / 2) with
    | false, some (.varP z w), false, some (.varD z' x), true, some (.varD w' x') =>
      decide (C.nRim ≤ z.val) && (z' == z) && (w' == w) && (x' == x) && (x != w)
    | false, some (.varP z w), true, some (.varD z' x), false, some (.varD w' x') =>
      decide (C.nRim ≤ z.val) && (z' == z) && (w' == w) && (x' == x) && (z != x)
    | _, _, _, _, _, _ => false
  | _ => false

/-- Pure-kernel checker for a single original clause of a weak-cap rim-forest SAT refutation:
covers `struct_P_amo`, `struct_D_rim`, `struct_D_asym`, `struct_D_child`, `struct_D_up`,
`struct_D_dn`, `struct_P_alo`, and `weak_path` clauses! -/
@[expose] def checkWeakOrigClause {P : ℕ} (C : CapComplex)
    (nbrs : Fin C.n → List (Fin C.n))
    (varOf : ℕ → Option (WeakVar C))
    (certs : List (WeakPathCert P C))
    (lits : List ℕ) : Bool :=
  checkWeakStruct C varOf lits ||
  (match lits with
   | l0 :: _ =>
     (match Nat.beq (l0 % 2) 0, varOf (l0 / 2) with
      | true, some (.varP z _) =>
        decide (C.nRim ≤ z.val) && (nbrs z).all fun w => hasPosP varOf lits z w
      | _, _ => false) ||
     certs.any (coversWeakPath varOf lits)
   | [] => false)

/-- Check all original clauses `clauseOf clauseDB j` for `j ∈ [start, start + count)`. -/
@[expose] noncomputable def checkWeakOrigRange {P : ℕ} (C : CapComplex)
    (nbrs : Fin C.n → List (Fin C.n))
    (varOf : ℕ → Option (WeakVar C))
    (certs : List (WeakPathCert P C))
    (clauseDB : ℕ → ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | start, count + 1 =>
    checkWeakOrigClause C nbrs varOf certs (clauseOf clauseDB start) &&
    checkWeakOrigRange C nbrs varOf certs clauseDB (start + 1) count

private lemma hasPosP_sound {C : CapComplex} {varOf : ℕ → Option (WeakVar C)}
    {par : Fin C.n → Fin C.n} {lits : List ℕ} {u v : Fin C.n}
    (h : hasPosP varOf lits u v = true) (hp : par u = v) :
    ClauseTrue (valOfWeakForest C varOf par) lits := by
  unfold hasPosP at h
  rw [List.any_eq_true] at h
  obtain ⟨l, hl, hcond⟩ := h
  simp only [Bool.and_eq_true] at hcond
  cases hv : varOf (l / 2) with
  | none => rw [hv] at hcond; cases hcond.2
  | some av =>
    rw [hv] at hcond
    cases av with
    | varD _ _ => cases hcond.2
    | varP u' v' =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond.2 with ⟨rfl, rfl⟩
      refine ⟨l, hl, ?_⟩
      unfold LitTrue valOfWeakForest
      rw [hv, Nat.beq_eq.mp hcond.1]
      simp [evalWeakVar, hp]

private lemma isAncestor_not_rim_of_int_w {C : CapComplex} {par : Fin C.n → Fin C.n}
    {x z : Fin C.n} (hx : C.nRim ≤ x.val) (hanc : FinGraph.IsAncestor C.rimVerts par x z) :
    C.nRim ≤ z.val := by
  cases hanc using Relation.ReflTransGen.head_induction_on with
  | refl => exact hx
  | head hstep _ _ =>
    have hnot := hstep.1; rw [C.mem_rimVerts] at hnot; omega

private lemma isAncestor_step_par_w {C : CapComplex} {par : Fin C.n → Fin C.n}
    {x z : Fin C.n} (hz : C.nRim ≤ z.val) (hanc : FinGraph.IsAncestor C.rimVerts par x (par z)) :
    FinGraph.IsAncestor C.rimVerts par x z :=
  Relation.ReflTransGen.head ⟨by rw [C.mem_rimVerts]; omega, rfl⟩ hanc

private lemma isAncestor_of_ne_par_w {C : CapComplex} {par : Fin C.n → Fin C.n}
    {x z : Fin C.n} (hanc : FinGraph.IsAncestor C.rimVerts par x z) (hne : z ≠ x) :
    FinGraph.IsAncestor C.rimVerts par x (par z) := by
  cases hanc using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hne
  | head hstep hrest _ => rwa [hstep.2] at hrest

private lemma isAncestor_not_cycle_w {C : CapComplex} {par : Fin C.n → Fin C.n}
    (hrim : C.IsRimForest par) {z : Fin C.n} (hz : C.nRim ≤ z.val) :
    ¬ FinGraph.IsAncestor C.rimVerts par z (par z) := by
  intro hanc
  have h1 := isAncestor_depth_le hrim hanc
  have h2 := forestDepth_par hrim hz
  omega

private lemma checkWeakOrigClause_sound {P : ℕ} {C : CapComplex}
    {nbrs : Fin C.n → List (Fin C.n)}
    (hnbrs : ∀ v : Fin C.n, ∀ w : Fin C.n, primalAdj C.intEdges v w → w ∈ nbrs v)
    {varOf : ℕ → Option (WeakVar C)} {certs : List (WeakPathCert P C)}
    {par : Fin C.n → Fin C.n} (hrim : C.IsRimForest par)
    (hpaths : ∀ cert ∈ certs, ∃ e ∈ weakPathEdges cert,
      (C.nRim ≤ e.1.val ∧ par e.1 = e.2) ∨ (C.nRim ≤ e.2.val ∧ par e.2 = e.1))
    (lits : List ℕ)
    (hchk : checkWeakOrigClause C nbrs varOf certs lits = true) :
    ClauseTrue (valOfWeakForest C varOf par) lits := by
  classical
  set ν := valOfWeakForest C varOf par
  have hlit_pos : ∀ {l : ℕ} {v : WeakVar C},
      Nat.beq (l % 2) 0 = true → varOf (l / 2) = some v →
      (LitTrue ν l ↔ evalWeakVar C par v = true) := by
    intro l v hm hv; unfold LitTrue ν valOfWeakForest; rw [hv, Nat.beq_eq.mp hm]; simp
  have hlit_neg : ∀ {l : ℕ} {v : WeakVar C},
      Nat.beq (l % 2) 0 = false → varOf (l / 2) = some v →
      (LitTrue ν l ↔ evalWeakVar C par v = false) := by
    intro l v hm hv; unfold LitTrue ν valOfWeakForest
    have hne : l % 2 ≠ 0 := fun h => by rw [h] at hm; cases hm
    rw [hv, decide_eq_false hne]
  have hfallback : ∀ (l0 : ℕ) (tl : List ℕ),
      ((match Nat.beq (l0 % 2) 0, varOf (l0 / 2) with
        | true, some (.varP z _) =>
          decide (C.nRim ≤ z.val) && (nbrs z).all fun w => hasPosP varOf (l0 :: tl) z w
        | _, _ => false) || certs.any (coversWeakPath varOf (l0 :: tl))) = true →
      ClauseTrue ν (l0 :: tl) := by
    intro l0 tl hf
    rcases Bool.or_eq_true _ _ |>.mp hf with halo | hpath
    · cases hm0 : Nat.beq (l0 % 2) 0 <;> cases hv0 : varOf (l0 / 2)
      all_goals try (rw [hm0, hv0] at halo; cases halo)
      rename_i av; rw [hm0, hv0] at halo
      cases av with
      | varD _ _ => cases halo
      | varP z _ =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at halo
        have hadj : primalAdj C.intEdges z (par z) := by
          rcases (hrim.2.1 z halo.1) with h | h; exact Or.inl h; exact Or.inr h
        exact hasPosP_sound (halo.2 (par z) (hnbrs z (par z) hadj)) rfl
    · rw [List.any_eq_true] at hpath
      obtain ⟨cert, hcmem, hcov⟩ := hpath
      obtain ⟨e, he_mem, he_cut⟩ := hpaths cert hcmem
      unfold coversWeakPath at hcov
      have he_ok := List.all_eq_true.mp hcov e he_mem
      simp only [Bool.and_eq_true] at he_ok
      rcases he_cut with ⟨h1, hp1⟩ | ⟨h2, hp2⟩
      · simp only [h1, ↓reduceIte] at he_ok
        exact hasPosP_sound he_ok.1 hp1
      · simp only [h2, ↓reduceIte] at he_ok
        exact hasPosP_sound he_ok.2 hp2
  -- Dispatch on `checkWeakStruct || fallback`!
  unfold checkWeakOrigClause at hchk
  rcases Bool.or_eq_true _ _ |>.mp hchk with hst | hfb
  · unfold checkWeakStruct at hst
    match lits with
    | [l0, l1] =>
      dsimp only at hst
      cases hm0 : Nat.beq (l0 % 2) 0 with
      | true => rw [hm0] at hst; cases hst
      | false =>
        cases hv0 : varOf (l0 / 2) with
        | none => rw [hm0, hv0] at hst; cases hst
        | some v0 =>
          cases v0 with
          | varD _ _ => rw [hm0, hv0] at hst; cases hst
          | varP z w =>
            by_cases hpzw : par z = w
            · cases hm1 : Nat.beq (l1 % 2) 0 with
              | false =>
                cases hv1 : varOf (l1 / 2) with
                | none => rw [hm0, hv0, hm1, hv1] at hst; cases hst
                | some v1 =>
                  rw [hm0, hv0, hm1, hv1] at hst
                  cases v1 with
                  | varP z' w' =>
                    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hst
                    rcases hst with ⟨rfl, hne⟩
                    exact ⟨l1, by simp, (hlit_neg hm1 hv1).mpr (by simp [evalWeakVar, hpzw, hne])⟩
                  | varD z' x =>
                    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hst
                    refine ⟨l1, by simp, (hlit_neg hm1 hv1).mpr ?_⟩
                    simp only [evalWeakVar, decide_eq_false_iff_not]
                    rintro ⟨hanc, hne⟩
                    rcases hst with ⟨⟨rfl, hw_rim⟩, hx_int⟩ | ⟨⟨hz_int, rfl⟩, rfl⟩
                    · have hpar_anc := isAncestor_of_ne_par_w hanc hne
                      rw [hpzw] at hpar_anc
                      have := isAncestor_not_rim_of_int_w hx_int hpar_anc
                      omega
                    · rw [← hpzw] at hanc
                      exact isAncestor_not_cycle_w hrim hz_int hanc
              | true =>
                cases hv1 : varOf (l1 / 2) with
                | none => rw [hm0, hv0, hm1, hv1] at hst; simp at hst
                | some v1 =>
                  rw [hm0, hv0, hm1, hv1] at hst
                  cases v1 with
                  | varP _ _ => simp at hst
                  | varD z' w' =>
                    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hst
                    rcases hst with ⟨⟨⟨hz_int, hz_eq⟩, hw_eq⟩, hne⟩
                    subst z'; subst w'
                    refine ⟨l1, by simp, (hlit_pos hm1 hv1).mpr ?_⟩
                    simp only [evalWeakVar, decide_eq_true_eq]
                    exact ⟨isAncestor_step_par_w hz_int (hpzw ▸ Relation.ReflTransGen.refl), hne⟩
            · exact ⟨l0, by simp, (hlit_neg hm0 hv0).mpr (by simp [evalWeakVar, hpzw])⟩
    | [l0, l1, l2] =>
      dsimp only at hst
      cases hm0 : Nat.beq (l0 % 2) 0 with
      | true => rw [hm0] at hst; simp at hst
      | false =>
        cases hv0 : varOf (l0 / 2) with
        | none => rw [hm0, hv0] at hst; simp at hst
        | some v0 =>
          cases v0 with
          | varD _ _ => rw [hm0, hv0] at hst; simp at hst
          | varP z w =>
            by_cases hpzw : par z = w
            · cases hm1 : Nat.beq (l1 % 2) 0 with
              | false =>
                cases hm2 : Nat.beq (l2 % 2) 0 with
                | false => rw [hm0, hv0, hm1, hm2] at hst; cases hv1 : varOf (l1 / 2) <;> cases hv2 : varOf (l2 / 2) <;> simp [hv1, hv2] at hst
                | true =>
                  cases hv1 : varOf (l1 / 2) with
                  | none => rw [hm0, hv0, hm1, hv1, hm2] at hst; simp at hst
                  | some v1 =>
                    cases hv2 : varOf (l2 / 2) with
                    | none => rw [hm0, hv0, hm1, hv1, hm2, hv2] at hst; simp at hst
                    | some v2 =>
                      rw [hm0, hv0, hm1, hv1, hm2, hv2] at hst
                      cases v1 with
                      | varP _ _ => simp at hst
                      | varD z' x =>
                        cases v2 with
                        | varP _ _ => simp at hst
                        | varD w' x' =>
                          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hst
                          rcases hst with ⟨⟨⟨⟨hz_int, hz_eq⟩, hw_eq⟩, hx_eq⟩, hne⟩
                          subst z'; subst w'; subst x'
                          by_cases h1 : FinGraph.IsAncestor C.rimVerts par x z ∧ z ≠ x
                          · refine ⟨l2, by simp, (hlit_pos hm2 hv2).mpr ?_⟩
                            simp only [evalWeakVar, decide_eq_true_eq]
                            have hwx := isAncestor_of_ne_par_w h1.1 h1.2
                            rw [hpzw] at hwx
                            exact ⟨hwx, hne.symm⟩
                          · exact ⟨l1, by simp, (hlit_neg hm1 hv1).mpr (by simp [evalWeakVar, h1])⟩
              | true =>
                cases hm2 : Nat.beq (l2 % 2) 0 with
                | true => rw [hm0, hv0, hm1, hm2] at hst; cases hv1 : varOf (l1 / 2) <;> cases hv2 : varOf (l2 / 2) <;> simp [hv1, hv2] at hst
                | false =>
                  cases hv1 : varOf (l1 / 2) with
                  | none => rw [hm0, hv0, hm1, hv1, hm2] at hst; simp at hst
                  | some v1 =>
                    cases hv2 : varOf (l2 / 2) with
                    | none => rw [hm0, hv0, hm1, hv1, hm2, hv2] at hst; simp at hst
                    | some v2 =>
                      rw [hm0, hv0, hm1, hv1, hm2, hv2] at hst
                      cases v1 with
                      | varP _ _ => simp at hst
                      | varD z' x =>
                        cases v2 with
                        | varP _ _ => simp at hst
                        | varD w' x' =>
                          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hst
                          rcases hst with ⟨⟨⟨⟨hz_int, hz_eq⟩, hw_eq⟩, hx_eq⟩, hne⟩
                          subst z'; subst w'; subst x'
                          by_cases h2 : FinGraph.IsAncestor C.rimVerts par x w ∧ w ≠ x
                          · refine ⟨l1, by simp, (hlit_pos hm1 hv1).mpr ?_⟩
                            simp only [evalWeakVar, decide_eq_true_eq]
                            exact ⟨isAncestor_step_par_w hz_int (hpzw ▸ h2.1), hne⟩
                          · exact ⟨l2, by simp, (hlit_neg hm2 hv2).mpr (by simp [evalWeakVar, h2])⟩
            · exact ⟨l0, by simp, (hlit_neg hm0 hv0).mpr (by simp [evalWeakVar, hpzw])⟩
    | [] => cases hst
    | [_] => cases hst
    | _ :: _ :: _ :: _ :: _ => cases hst
  · cases lits with
    | nil => cases hfb
    | cons l0 tl => exact hfallback l0 tl hfb

theorem checkWeakOrigRange_sound {P : ℕ} {C : CapComplex}
    {nbrs : Fin C.n → List (Fin C.n)}
    (hnbrs : ∀ v : Fin C.n, ∀ w : Fin C.n, primalAdj C.intEdges v w → w ∈ nbrs v)
    {varOf : ℕ → Option (WeakVar C)} {certs : List (WeakPathCert P C)}
    {clauseDB : ℕ → ℕ}
    {par : Fin C.n → Fin C.n} (hrim : C.IsRimForest par)
    (hpaths : ∀ cert ∈ certs, ∃ e ∈ weakPathEdges cert,
      (C.nRim ≤ e.1.val ∧ par e.1 = e.2) ∨ (C.nRim ≤ e.2.val ∧ par e.2 = e.1)) :
    ∀ (start count : ℕ),
      checkWeakOrigRange C nbrs varOf certs clauseDB start count = true →
      ∀ j, start ≤ j → j < start + count →
        ClauseTrue (valOfWeakForest C varOf par) (clauseOf clauseDB j)
  | _, 0, _, _, h1, h2 => by omega
  | start, count + 1, hc, j, h1, h2 => by
    unfold checkWeakOrigRange at hc
    simp only [Bool.and_eq_true] at hc
    by_cases hj : j = start
    · subst hj; exact checkWeakOrigClause_sound hnbrs hrim hpaths _ hc.1
    · exact checkWeakOrigRange_sound hnbrs hrim hpaths (start + 1) count hc.2 j (by omega) (by omega)

/-- Pure-kernel check that `nbrs` contains all primal neighbors of every vertex in `C.intEdges`. -/
@[expose] def checkWeakNbrs (C : CapComplex) (nbrs : Fin C.n → List (Fin C.n)) : Bool :=
  C.intEdges.all fun e => (nbrs e.1).contains e.2 && (nbrs e.2).contains e.1

lemma checkWeakNbrs_sound {C : CapComplex} {nbrs : Fin C.n → List (Fin C.n)}
    (h : checkWeakNbrs C nbrs = true) :
    ∀ v w : Fin C.n, primalAdj C.intEdges v w → w ∈ nbrs v := by
  intro v w hadj
  unfold checkWeakNbrs at h
  rcases hadj with hm | hm
  · have he := List.all_eq_true.mp h (v, w) hm
    simp only [Bool.and_eq_true] at he
    exact List.contains_iff_mem.mp he.1
  · have he := List.all_eq_true.mp h (w, v) hm
    simp only [Bool.and_eq_true] at he
    exact List.contains_iff_mem.mp he.2

/-- **Weak-Cap Parametric Non-Unfoldability Theorem (`weakCap_no_isNet_near_zero`):**
Given a `CapComplex` `C` with continuous vertex family `pts : ℝ → Fin C.n → E3`, `Ival P`
enclosures at `s = 0` passing `checkWeakGeomBasic`, a list of `WeakPathCert`s all passing
`checkWeakPathCert`, and a pure-RUP LRAT refutation (`hOrig`, `hReplay`, `hEmpty`),
there exists `s_w > 0` such that for ALL `s ∈ [0, s_w]`, `C.faceFinsets (pts s)` admits NO `IsNet`! -/
theorem weakCap_no_isNet_near_zero {P : ℕ} (C : CapComplex)
    (pts : ℝ → Fin C.n → E3) (hcont : ∀ v : Fin C.n, ContinuousAt (fun s => pts s v) 0)
    (ptsI : Fin C.n → Pt3I P) (dist3I : Fin C.n → Fin C.n → Ival P)
    (hpts0 : ∀ v : Fin C.n, Mem3 P (pts 0 v) (ptsI v))
    (hbasic : checkWeakGeomBasic C ptsI dist3I = true)
    (hfdist : checkCapFacesDistinct C = true)
    (hshared : checkCapSharedEdgesInt C = true)
    (nbrs : Fin C.n → List (Fin C.n)) (hnbrs : checkWeakNbrs C nbrs = true)
    (varOf : ℕ → Option (WeakVar C))
    (certs : List (WeakPathCert P C))
    (hcerts : ∀ cert ∈ certs, checkWeakPathCert C ptsI dist3I cert = true)
    (clauseDB : ℕ → ℕ) (nOrig nTotal : ℕ) (hnTotal : 0 < nTotal)
    (hOrig : checkWeakOrigRange C nbrs varOf certs clauseDB 0 nOrig = true)
    (hReplay : ∀ (ν : ℕ → Bool),
      (∀ j < nOrig, ClauseTrue ν (clauseOf clauseDB j)) →
      ∀ j < nTotal, ClauseTrue ν (clauseOf clauseDB j))
    (hEmpty : clauseOf clauseDB (nTotal - 1) = []) :
    ∃ s_w > 0, ∀ s : ℝ, 0 ≤ s → s ≤ s_w →
      ∀ φ : Finset E3 → E3 → E2, ¬ IsNet (C.faceFinsets (pts s)) φ := by
  classical
  -- Step 1: Vertices of `C` remain pairwise distinct for `s ∈ [0, s_dist]`.
  have hdist0 : ∀ u v : Fin C.n, u ≠ v → pts 0 u ≠ pts 0 v := by
    unfold checkWeakGeomBasic at hbasic
    simp only [Bool.and_eq_true, List.all_eq_true] at hbasic
    intro u v hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · have h := hbasic.1.1 u (List.mem_finRange u) v (List.mem_finRange v)
      simp only [hlt, ↓reduceIte] at h
      exact ne_of_disjoint3I (hpts0 u) (hpts0 v) h
    · have h := hbasic.1.1 v (List.mem_finRange v) u (List.mem_finRange u)
      simp only [hlt, ↓reduceIte] at h
      exact (ne_of_disjoint3I (hpts0 v) (hpts0 u) h).symm
  have hpair_dist : ∀ p : Fin C.n × Fin C.n, p.1 ≠ p.2 →
      ∃ s_d > 0, ∀ s, 0 ≤ s → s ≤ s_d → pts s p.1 ≠ pts s p.2 := by
    intro ⟨u, v⟩ hne
    have hpos : 0 < dist (pts 0 u) (pts 0 v) := dist_pos.mpr (hdist0 u v hne)
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp
      (((hcont u).dist (hcont v)).eventually (isOpen_Ioi.mem_nhds hpos))
    refine ⟨ε / 2, by positivity, fun s hs0 hs heq => ?_⟩
    have hlt := hb (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]; linarith)
    rw [heq, dist_self] at hlt; exact lt_irrefl 0 hlt
  have hcerts_near : ∀ (k : Fin certs.length),
      ∃ s_p > 0, ∀ s, 0 ≤ s → s ≤ s_p →
        ∀ (φ : Finset E3 → E3 → E2) (par : Fin C.n → Fin C.n) (T : Finset C.EdgeIdx),
          Function.Injective (C.faceFinset (pts s)) →
          IsDevelopment (C.faceFinsets (pts s)) φ →
          ¬ Overlaps (C.faceFinsets (pts s)) φ →
          C.IsRimForest par →
          (∀ k ∈ T, Hinged φ (C.faceFinset (pts s) (C.face1 k)) (C.faceFinset (pts s) (C.face2 k))) →
          (∀ k : C.EdgeIdx, k ∉ T ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1) →
          ∃ e ∈ weakPathEdges certs[k],
            (C.nRim ≤ e.1.val ∧ par e.1 = e.2) ∨ (C.nRim ≤ e.2.val ∧ par e.2 = e.1) := fun k =>
    weakPathCert_sound_near_zero C pts hcont ptsI dist3I hpts0 hbasic certs[k]
      (hcerts certs[k] (List.getElem_mem k.isLt))
  -- Combine thresholds across all vertex pairs and all `certs`.
  have hne_vv : (Finset.univ : Finset (Fin C.n × Fin C.n)).Nonempty :=
    ⟨(⟨0, by have := C.nRim_ge; have := C.nRim_le; omega⟩,
      ⟨0, by have := C.nRim_ge; have := C.nRim_le; omega⟩), Finset.mem_univ _⟩
  let s_d_fn : Fin C.n × Fin C.n → ℝ := fun p =>
    if h : p.1 ≠ p.2 then (hpair_dist p h).choose else 1
  let s_d : ℝ := Finset.univ.inf' hne_vv s_d_fn
  have hs_d_pos : 0 < s_d := (Finset.lt_inf'_iff hne_vv).mpr fun p _ => by
    dsimp only [s_d_fn]; split_ifs with h; exact (hpair_dist p h).choose_spec.1; exact one_pos
  have hex_sc : ∃ s_c > 0, ∀ (k : Fin certs.length), s_c ≤ (hcerts_near k).choose := by
    by_cases hne : (Finset.univ : Finset (Fin certs.length)).Nonempty
    · refine ⟨Finset.univ.inf' hne fun k => (hcerts_near k).choose,
        (Finset.lt_inf'_iff hne).mpr fun k _ => (hcerts_near k).choose_spec.1,
        fun k => Finset.inf'_le (fun k => (hcerts_near k).choose) (Finset.mem_univ k)⟩
    · refine ⟨1, one_pos, fun k => (hne ⟨k, Finset.mem_univ k⟩).elim⟩
  obtain ⟨s_c, hs_c_pos, hs_c_le⟩ := hex_sc
  refine ⟨min s_d s_c, lt_min hs_d_pos hs_c_pos, fun s hs0 hs φ ⟨hdev, hconn, hno⟩ => ?_⟩
  have hpts_inj : Function.Injective (pts s) := by
    intro u v huv; by_contra hne
    have hle : s ≤ (hpair_dist (u, v) hne).choose := by
      have h1 := Finset.inf'_le s_d_fn (Finset.mem_univ (u, v))
      dsimp only [s_d_fn] at h1; rw [dif_pos hne] at h1
      exact le_trans (le_trans hs (min_le_left _ _)) h1
    exact (hpair_dist (u, v) hne).choose_spec.2 s hs0 hle huv
  have hface_inj : Function.Injective (C.faceFinset (pts s)) := by
    intro fi fj hEq
    apply capFacesDistinct_sound C hfdist fi fj
    have himg : ({C.faces[fi].1, C.faces[fi].2.1, C.faces[fi].2.2} : Finset (Fin C.n)).image (pts s) =
        ({C.faces[fj].1, C.faces[fj].2.1, C.faces[fj].2.2} : Finset (Fin C.n)).image (pts s) := by
      simpa only [CapComplex.faceFinset, Finset.image_insert, Finset.image_singleton] using hEq
    exact Finset.image_injective hpts_inj himg
  have hshared_pf := capSharedEdgesInt_sound C hshared
  obtain ⟨par, T, hrim, _, _, _, hhinged, hcompl, _⟩ :=
    C.cap_rimForest_of_isConnected (pts s) hpts_inj hface_inj hshared_pf φ hconn
  have hpaths_ok : ∀ cert ∈ certs, ∃ e ∈ weakPathEdges cert,
      (C.nRim ≤ e.1.val ∧ par e.1 = e.2) ∨ (C.nRim ≤ e.2.val ∧ par e.2 = e.1) := by
    intro cert hc
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    exact (hcerts_near ⟨k, hk⟩).choose_spec.2 s hs0
      (le_trans (le_trans hs (min_le_right _ _)) (hs_c_le ⟨k, hk⟩))
      φ par T hface_inj hdev hno hrim hhinged hcompl
  have hOrig_sat : ∀ j < nOrig, ClauseTrue (valOfWeakForest C varOf par) (clauseOf clauseDB j) :=
    fun j hj => checkWeakOrigRange_sound (checkWeakNbrs_sound hnbrs) hrim hpaths_ok 0 nOrig hOrig j
      (Nat.zero_le j) (by omega)
  have hlast := hReplay (valOfWeakForest C varOf par) hOrig_sat (nTotal - 1) (by omega)
  rw [hEmpty] at hlast
  exact clauseTrue_nil hlast

/-! ## Section 4: Master Parametric Polytope Assembly (`twoStrongTwoWeak_counterexample`) -/

/-- Exact rational `IntMesh` construction with an arbitrary rational interior point `q0`. -/
private lemma exists_intMesh_of_rat_pts_q0 {n : ℕ} (pts : Fin n → E3) (q0 : E3)
    (hrat : ∀ i : Fin n, ∀ c : Fin 3, ∃ q : ℚ, pts i c = (q : ℝ))
    (hrat_q0 : ∀ c : Fin 3, ∃ q : ℚ, q0 c = (q : ℝ))
    (tris : List (ℕ × ℕ × ℕ)) :
    ∃ M : IntMesh, M.verts.length = n ∧ M.toE3 M.q0 = q0 ∧ M.tris = tris ∧
      ∀ i : Fin n, M.pt i.val = pts i := by
  classical
  let qpt : Fin n → ℚ × ℚ × ℚ := fun i =>
    ((hrat i 0).choose, (hrat i 1).choose, (hrat i 2).choose)
  let qq0 : ℚ × ℚ × ℚ := ((hrat_q0 0).choose, (hrat_q0 1).choose, (hrat_q0 2).choose)
  have hqpt : ∀ i : Fin n,
      pts i 0 = ((qpt i).1 : ℝ) ∧ pts i 1 = ((qpt i).2.1 : ℝ) ∧ pts i 2 = ((qpt i).2.2 : ℝ) :=
    fun i => ⟨(hrat i 0).choose_spec, (hrat i 1).choose_spec, (hrat i 2).choose_spec⟩
  have hqq0 : q0 0 = (qq0.1 : ℝ) ∧ q0 1 = (qq0.2.1 : ℝ) ∧ q0 2 = (qq0.2.2 : ℝ) :=
    ⟨(hrat_q0 0).choose_spec, (hrat_q0 1).choose_spec, (hrat_q0 2).choose_spec⟩
  let Dq0 : ℕ := qq0.1.den * qq0.2.1.den * qq0.2.2.den
  let D : ℕ := Dq0 * ∏ i : Fin n, ((qpt i).1.den * (qpt i).2.1.den * (qpt i).2.2.den)
  have hDq0_pos : 0 < Dq0 := Nat.mul_pos (Nat.mul_pos qq0.1.pos qq0.2.1.pos) qq0.2.2.pos
  have hD_pos : 0 < D := Nat.mul_pos hDq0_pos (Finset.prod_pos fun i _ =>
    Nat.mul_pos (Nat.mul_pos (qpt i).1.pos (qpt i).2.1.pos) (qpt i).2.2.pos)
  have hdvd_q0 : qq0.1.den ∣ D ∧ qq0.2.1.den ∣ D ∧ qq0.2.2.den ∣ D := by
    have h1 : Dq0 ∣ D := dvd_mul_right Dq0 _
    exact ⟨dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) h1,
           dvd_trans (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _)) h1,
           dvd_trans (dvd_mul_left _ _) h1⟩
  have hdvd : ∀ i : Fin n, (qpt i).1.den ∣ D ∧ (qpt i).2.1.den ∣ D ∧ (qpt i).2.2.den ∣ D := by
    intro i
    have hprod : (qpt i).1.den * (qpt i).2.1.den * (qpt i).2.2.den ∣ D :=
      dvd_trans (Finset.dvd_prod_of_mem (fun k : Fin n => (qpt k).1.den * (qpt k).2.1.den * (qpt k).2.2.den)
        (Finset.mem_univ i)) (dvd_mul_left _ Dq0)
    exact ⟨dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) hprod,
           dvd_trans (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _)) hprod,
           dvd_trans (dvd_mul_left _ _) hprod⟩
  let toZ (q : ℚ) : ℤ := q.num * Int.ofNat (D / q.den)
  have htoZ : ∀ (q : ℚ), q.den ∣ D → ((D : ℝ)⁻¹ * (toZ q : ℝ)) = (q : ℝ) := by
    intro q hdiv
    have hDR : (D : ℝ) ≠ 0 := (Nat.cast_pos.mpr hD_pos).ne'
    have hqR : (q.den : ℝ) ≠ 0 := (Nat.cast_pos.mpr q.pos).ne'
    have hmulR : ((D / q.den : ℕ) : ℝ) * (q.den : ℝ) = (D : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdiv
    rw [Rat.cast_def]; dsimp only [toZ]; push_cast
    rw [inv_mul_eq_div, div_eq_div_iff hDR hqR]
    calc (q.num : ℝ) * ((D / q.den : ℕ) : ℝ) * (q.den : ℝ)
        = (q.num : ℝ) * (((D / q.den : ℕ) : ℝ) * (q.den : ℝ)) := by ring
      _ = (q.num : ℝ) * (D : ℝ) := by rw [hmulR]
  let verts : List Vec3Z := (List.finRange n).map fun i =>
    (toZ (qpt i).1, toZ (qpt i).2.1, toZ (qpt i).2.2)
  let q0Z : Vec3Z := (toZ qq0.1, toZ qq0.2.1, toZ qq0.2.2)
  refine ⟨⟨D, hD_pos, verts, q0Z, tris⟩, by simp [verts], ?_, rfl, fun i => ?_⟩
  · rw [E3_ext_iff]; unfold IntMesh.toE3
    simp only [q0Z, PiLp.smul_apply, smul_eq_mul, toE3Raw_zero, toE3Raw_one, toE3Raw_two]
    exact ⟨(htoZ _ hdvd_q0.1).trans hqq0.1.symm,
           (htoZ _ hdvd_q0.2.1).trans hqq0.2.1.symm,
           (htoZ _ hdvd_q0.2.2).trans hqq0.2.2.symm⟩
  · have hptZ : verts.getD i.val (0, 0, 0) = (toZ (qpt i).1, toZ (qpt i).2.1, toZ (qpt i).2.2) := by
      rw [list_getD_eq_getElem _ _ (by simp [verts])]; simp [verts]
    rw [E3_ext_iff]; unfold IntMesh.pt IntMesh.toE3 IntMesh.ptZ
    simp only [hptZ, PiLp.smul_apply, smul_eq_mul, toE3Raw_zero, toE3Raw_one, toE3Raw_two]
    exact ⟨(htoZ _ (hdvd i).1).trans (hqpt i).1.symm,
           (htoZ _ (hdvd i).2.1).trans (hqpt i).2.1.symm,
           (htoZ _ (hdvd i).2.2).trans (hqpt i).2.2.symm⟩

private lemma continuous_crossR_2s {f1 f2 : ℝ → E3} (hf1 : Continuous f1) (hf2 : Continuous f2) :
    Continuous (fun s => crossR (f1 s) (f2 s)) := by
  have hc : ∀ idx : Fin 3, Continuous (fun s => (crossR (f1 s) (f2 s)) idx) := by
    intro idx
    have h1 : ∀ j : Fin 3, Continuous (fun s => f1 s j) := fun j => (PiLp.continuous_apply 2 _ j).comp hf1
    have h2 : ∀ j : Fin 3, Continuous (fun s => f2 s j) := fun j => (PiLp.continuous_apply 2 _ j).comp hf2
    fin_cases idx <;> simp only [crossR_zero, crossR_one, crossR_two]
    · exact ((h1 1).mul (h2 2)).sub ((h1 2).mul (h2 1))
    · exact ((h1 2).mul (h2 0)).sub ((h1 0).mul (h2 2))
    · exact ((h1 0).mul (h2 1)).sub ((h1 1).mul (h2 0))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi hc)

/-- Pure-kernel check of strict intra-cap concavity for Cap 0 using exact face gradients `gradR`:
for every face `i` (`(a, b, c)`) and every `q ∉ {a, b, c}`, `z_q - z_a < gx * (x_q - x_a) + gy * (y_q - y_a)`. -/
@[expose] def checkCap0GradConcaveRaw (C0 : CapComplex)
    (PR0 : Fin C0.n → RawRat × RawRat) (ZR0 : Fin C0.n → RawRat)
    (gradR0 : Fin C0.faces.length → RawRat × RawRat) : Bool :=
  (List.finRange C0.faces.length).all fun i =>
    let f := C0.faces[i]
    let a := f.1; let b := f.2.1; let c := f.2.2
    let g := gradR0 i
    (List.finRange C0.n).all fun q =>
      if q == a || q == b || q == c then true
      else
        let lhs := RawRat.sub (ZR0 q) (ZR0 a)
        let rhs := RawRat.add
          (RawRat.mul g.1 (RawRat.sub (PR0 q).1 (PR0 a).1))
          (RawRat.mul g.2 (RawRat.sub (PR0 q).2 (PR0 a).2))
        RawRat.ltB lhs rhs

/-- Exact algebraic identity: for Cap 0 lifted vertically by `s`, the 3D face normal dot product
at any intra-cap vertex `q` equals `s * det2_xy(a,b,c) * ((z_q - z_a) - gx*(x_q - x_a) - gy*(y_q - y_a))`! -/
private lemma cap0_intra_det_eq {xa ya za xb yb zb xc yc zc xq yq zq gx gy s : ℝ}
    (hgb : zb - za = gx * (xb - xa) + gy * (yb - ya))
    (hgc : zc - za = gx * (xc - xa) + gy * (yc - ya)) :
    inner ℝ (crossR (mkE3 xb yb (s * zb) - mkE3 xa ya (s * za))
                     (mkE3 xc yc (s * zc) - mkE3 xa ya (s * za)))
            (mkE3 xq yq (s * zq) - mkE3 xa ya (s * za)) =
      s * ((xb - xa) * (yc - ya) - (yb - ya) * (xc - xa)) *
        ((zq - za) - (gx * (xq - xa) + gy * (yq - ya))) := by
  rw [inner_E3]
  simp only [crossR_zero, crossR_one, crossR_two, PiLp.sub_apply, mkE3_zero, mkE3_one, mkE3_two]
  have hzb : s * zb - s * za = s * (gx * (xb - xa) + gy * (yb - ya)) := by linarith [congrArg (s * ·) hgb]
  have hzc : s * zc - s * za = s * (gx * (xc - xa) + gy * (yc - ya)) := by linarith [congrArg (s * ·) hgc]
  rw [hzb, hzc]; ring

/-- Pure-kernel 3D cross product in `Ival P`. -/
@[expose] def cross3I {P : ℕ} (a b : Pt3I P) : Pt3I P :=
  ((a.2.1.mul b.2.2).sub (a.2.2.mul b.2.1),
   (a.2.2.mul b.1).sub (a.1.mul b.2.2),
   (a.1.mul b.2.1).sub (a.2.1.mul b.1))

lemma mem3_cross {P : ℕ} {a b : E3} {Ia Ib : Pt3I P}
    (ha : Mem3 P a Ia) (hb : Mem3 P b Ib) : Mem3 P (crossR a b) (cross3I Ia Ib) := by
  unfold cross3I
  refine ⟨?_, ?_, ?_⟩
  · simpa only [crossR_zero] using (ha.2.1.mul hb.2.2).sub (ha.2.2.mul hb.2.1)
  · simpa only [crossR_one] using (ha.2.2.mul hb.1).sub (ha.1.mul hb.2.2)
  · simpa only [crossR_two] using (ha.1.mul hb.2.1).sub (ha.2.1.mul hb.1)

/-- Pure-kernel check that every `cap2Tris` face has strictly negative half-space at `s = 0`
for all `nV` vertices (not in the face) and for `q0I`! -/
@[expose] def checkWeak2ConvexIval {P : ℕ} (nV : ℕ)
    (cap2Tris : List (ℕ × ℕ × ℕ)) (pts0I : Fin nV → Pt3I P) (q0I : Pt3I P) : Bool :=
  cap2Tris.all fun t =>
    if h : t.1 < nV ∧ t.2.1 < nV ∧ t.2.2 < nV then
      let pa := pts0I ⟨t.1, h.1⟩
      let pb := pts0I ⟨t.2.1, h.2.1⟩
      let pc := pts0I ⟨t.2.2, h.2.2⟩
      let nI := cross3I (sub3I pb pa) (sub3I pc pa)
      decide ((dot3I nI (sub3I q0I pa)).hi < 0) &&
      (List.finRange nV).all fun j =>
        if j.val == t.1 || j.val == t.2.1 || j.val == t.2.2 then true
        else decide ((dot3I nI (sub3I (pts0I j) pa)).hi < 0)
    else false

/-- Pure-kernel check that all `nV` vertices at `s = 0` are pairwise separated in `Ival P`. -/
@[expose] def checkPts0DistinctIval {P : ℕ} (nV : ℕ) (pts0I : Fin nV → Pt3I P) : Bool :=
  (List.finRange nV).all fun u =>
    (List.finRange nV).all fun v =>
      if u.val < v.val then disjoint3I (pts0I u) (pts0I v) else true

/-- Pure-kernel check that three witness faces `(t0, t1, t2)` have linearly independent normals at `s = 0`. -/
@[expose] def checkThreeNormalsSpanIval {P : ℕ} (nV : ℕ) (pts0I : Fin nV → Pt3I P)
    (t0 t1 t2 : ℕ × ℕ × ℕ) : Bool :=
  if h : t0.1 < nV ∧ t0.2.1 < nV ∧ t0.2.2 < nV ∧
         t1.1 < nV ∧ t1.2.1 < nV ∧ t1.2.2 < nV ∧
         t2.1 < nV ∧ t2.2.1 < nV ∧ t2.2.2 < nV then
    let n0 := cross3I (sub3I (pts0I ⟨t0.2.1, h.2.1⟩) (pts0I ⟨t0.1, h.1⟩))
                      (sub3I (pts0I ⟨t0.2.2, h.2.2.1⟩) (pts0I ⟨t0.1, h.1⟩))
    let n1 := cross3I (sub3I (pts0I ⟨t1.2.1, h.2.2.2.2.1⟩) (pts0I ⟨t1.1, h.2.2.2.1⟩))
                      (sub3I (pts0I ⟨t1.2.2, h.2.2.2.2.2.1⟩) (pts0I ⟨t1.1, h.2.2.2.1⟩))
    let n2 := cross3I (sub3I (pts0I ⟨t2.2.1, h.2.2.2.2.2.2.2.1⟩) (pts0I ⟨t2.1, h.2.2.2.2.2.2.1⟩))
                      (sub3I (pts0I ⟨t2.2.2, h.2.2.2.2.2.2.2.2⟩) (pts0I ⟨t2.1, h.2.2.2.2.2.2.1⟩))
    let d := dot3I (cross3I n0 n1) n2
    decide (d.hi < 0 ∨ 0 < d.lo)
  else false

/-- Map a global triangle `(a, b, c)` through a vertex permutation `perm : Fin nV → Fin nV`. -/
@[expose] def mapTriFin {nV : ℕ} (perm : Fin nV → Fin nV) (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if h : t.1 < nV ∧ t.2.1 < nV ∧ t.2.2 < nV then
    ((perm ⟨t.1, h.1⟩).val, (perm ⟨t.2.1, h.2.1⟩).val, (perm ⟨t.2.2, h.2.2⟩).val)
  else t

/-- Map a `CapComplex` face through `vmap : Fin n → Fin nV`. -/
@[expose] def mapCapFaceFin {n nV : ℕ} (vmap : Fin n → Fin nV) (f : Fin n × Fin n × Fin n) :
    ℕ × ℕ × ℕ :=
  ((vmap f.1).val, (vmap f.2.1).val, (vmap f.2.2).val)

/-- Pure-kernel check of the 4-cap partition of `tris` into `(cap0, cap1, cap2, cap3)` with:
- `tris = cap0 ++ cap1 ++ cap2 ++ cap3`,
- `cap0`, `cap1`, `cap2`, `cap3` pairwise disjoint (strictly sorted `sortTri`),
- every pair `i < j` shares at most one edge-adjacent triangle pair,
- `(g2, w2)` is the unique edge-adjacent pair across `(cap0, cap2)`,
- `(g3, w3)` is the unique edge-adjacent pair across `(cap1, cap3)`,
- `CW2.faces` mapped via `vmapW2` equals `g2 :: cap2` (as sets of unordered triples),
- `cap1 = cap0.map (mapTriFin rhoPerm)` and `cap3 = cap2.map (mapTriFin rhoPerm)`,
- `g3 = mapTriFin rhoPerm g2` and `w3 = mapTriFin rhoPerm w2`. -/
@[expose] def checkTwoStrongTwoWeakPartition {nV : ℕ}
    (C0 CW2 : CapComplex) (vmap0 : Fin C0.n → Fin nV) (vmapW2 : Fin CW2.n → Fin nV)
    (rhoPerm : Fin nV → Fin nV)
    (tris cap2 : List (ℕ × ℕ × ℕ)) (g2 w2 : ℕ × ℕ × ℕ) : Bool :=
  let cap0 := C0.faces.map (mapCapFaceFin vmap0)
  let cap1 := cap0.map (mapTriFin rhoPerm)
  let cap3 := cap2.map (mapTriFin rhoPerm)
  let g3 := mapTriFin rhoPerm g2
  let w3 := mapTriFin rhoPerm w2
  let caps : Fin 4 → List (ℕ × ℕ × ℕ) := ![cap0, cap1, cap2, cap3]
  let allSorted := msort leTriNat ((cap0 ++ cap1 ++ cap2 ++ cap3).map sortTri)
  (tris == cap0 ++ cap1 ++ cap2 ++ cap3) &&
  !cap0.isEmpty && !cap2.isEmpty &&
  checkStrictlySortedTris allSorted &&
  (List.finRange 4).all (fun i =>
    (List.finRange 4).all fun j =>
      if i.val < j.val then checkAtMostOneSharedEdgePair (caps i) (caps j) else true) &&
  (cap2.contains w2) && (cap0.contains g2) &&
  -- Unique seam across `(0, 2)` is `(g2, w2)`
  (cap0.all fun t0 => cap2.all fun t2 =>
    if sharesEdgeIdx t0 t2 then (sortTri t0 == sortTri g2) && (sortTri t2 == sortTri w2) else true) &&
  -- Unique seam across `(1, 3)` is `(g3, w3)`
  (cap1.all fun t1 => cap3.all fun t3 =>
    if sharesEdgeIdx t1 t3 then (sortTri t1 == sortTri g3) && (sortTri t3 == sortTri w3) else true) &&
  -- `CW2` faces equal `g2 :: cap2` as unordered triples
  checkTrisSameSet (CW2.faces.map (mapCapFaceFin vmapW2)) (g2 :: cap2)

/-- Pure-kernel check of all `halfTurnIso` symmetry & `cap0Z` lift compatibility conditions at `s = 0`. -/
@[expose] def checkHalfTurnAndCap0Data {P nV : ℕ}
    (C0 : CapComplex) (PR0 : Fin C0.n → RawRat × RawRat) (ZR0 : Fin C0.n → RawRat)
    (vmap0 : Fin C0.n → Fin nV) (cap0Z : Fin nV → RawRat)
    (mR uR q0R : RawRat3) (invU2 : RawRat)
    (pts0R : Fin nV → RawRat3) (pts0I : Fin nV → Pt3I P) (q0I : Pt3I P)
    (rhoPerm : Fin nV → Fin nV) : Bool :=
  mR.denPos && uR.denPos && q0R.denPos &&
  RawRat.eqB (RawRat.mul (RawRat3.dot uR uR) invU2) (1, 1) &&
  RawRat3.eqB (halfTurnRaw mR uR invU2 q0R) q0R &&
  checkRawRat3MemIval q0R q0I &&
  RawRat.ltB q0R.2.2 (0, 1) &&
  (List.finRange nV).all (fun j =>
    (pts0R j).denPos && decide (0 < (cap0Z j).2) &&
    checkRawRat3MemIval (pts0R j) (pts0I j) &&
    (rhoPerm (rhoPerm j) == j) &&
    RawRat3.eqB (halfTurnRaw mR uR invU2 (pts0R j)) (pts0R (rhoPerm j))) &&
  -- `vmap0` matches `PR0` on `z = 0`, `cap0Z (vmap0 v) = ZR0 v`, and `cap0Z (rhoPerm (vmap0 v)) = 0`!
  (List.finRange C0.n).all (fun v =>
    let j := vmap0 v
    RawRat.eqB (pts0R j).1 (PR0 v).1 &&
    RawRat.eqB (pts0R j).2.1 (PR0 v).2 &&
    RawRat.eqB (pts0R j).2.2 (0, 1) &&
    RawRat.eqB (cap0Z j) (ZR0 v) &&
    RawRat.eqB (cap0Z (rhoPerm j)) (0, 1)) &&
  -- Every vertex NOT in `range vmap0` has strictly negative `z` at `s = 0`!
  (List.finRange nV).all (fun j =>
    if (List.finRange C0.n).any (fun v => vmap0 v == j) then true
    else RawRat.ltB (pts0R j).2.2 (0, 1))

private lemma checkStrictlySortedTris_nodup_2s :
    ∀ l : List (ℕ × ℕ × ℕ), checkStrictlySortedTris l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | x :: y :: rest, hc => by
    unfold checkStrictlySortedTris at hc
    simp only [Bool.and_eq_true] at hc
    have hlt_trans : ∀ {a b c}, ltTriNat a b = true → ltTriNat b c = true → ltTriNat a c = true := by
      intro a b c h1 h2; unfold ltTriNat at h1 h2 ⊢
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2 ⊢; omega
    have hlt_irrefl : ∀ a, ltTriNat a a = false := fun a => by unfold ltTriNat; simp
    have hgt : ∀ z ∈ y :: rest, ltTriNat x z = true := by
      have haux : ∀ (a : ℕ × ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)),
          checkStrictlySortedTris (a :: l) = true → ∀ z ∈ l, ltTriNat a z = true := by
        intro a l; induction l generalizing a with
        | nil => intro _ _ h; cases h
        | cons b tl ih =>
          intro h z hz
          unfold checkStrictlySortedTris at h; simp only [Bool.and_eq_true] at h
          rcases List.mem_cons.mp hz with rfl | htl
          · exact h.1
          · exact hlt_trans h.1 (ih b h.2 z htl)
      intro z hz
      rcases List.mem_cons.mp hz with rfl | htl
      · exact hc.1
      · exact hlt_trans hc.1 (haux y rest hc.2 z htl)
    exact List.nodup_cons.mpr ⟨(fun hx => by have := hgt x hx; rw [hlt_irrefl] at this; cases this),
      checkStrictlySortedTris_nodup_2s (y :: rest) hc.2⟩

private lemma disjoint_append4_nodup_2s {α : Type*} (L : Fin 4 → List α)
    (hnd : (L 0 ++ L 1 ++ L 2 ++ L 3).Nodup) {i j : Fin 4} (hij : i ≠ j) {x : α}
    (hi : x ∈ L i) (hj : x ∈ L j) : False := by
  simp only [List.nodup_append, List.mem_append] at hnd
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  · exact hnd.1.1.2.2 x hi x hj rfl
  · exact hnd.1.2.2 x (Or.inl hi) x hj rfl
  · exact hnd.2.2 x (Or.inl (Or.inl hi)) x hj rfl
  · exact hnd.1.1.2.2 x hj x hi rfl
  · exact hnd.1.2.2 x (Or.inr hi) x hj rfl
  · exact hnd.2.2 x (Or.inl (Or.inr hi)) x hj rfl
  · exact hnd.1.2.2 x (Or.inl hj) x hi rfl
  · exact hnd.1.2.2 x (Or.inr hj) x hi rfl
  · exact hnd.2.2 x (Or.inr hi) x hj rfl
  · exact hnd.2.2 x (Or.inl (Or.inl hj)) x hi rfl
  · exact hnd.2.2 x (Or.inl (Or.inr hj)) x hi rfl
  · exact hnd.2.2 x (Or.inr hj) x hi rfl

private lemma triFinset_eq_of_sortTri_eq_2s (M : IntMesh) {t1 t2 : ℕ × ℕ × ℕ}
    (h : sortTri t1 = sortTri t2) : M.triFinset t1 = M.triFinset t2 := by
  have hset : ∀ a b c : ℕ, ({M.pt a, M.pt b, M.pt c} : Finset E3) =
      {M.pt (sortTri (a, b, c)).1, M.pt (sortTri (a, b, c)).2.1, M.pt (sortTri (a, b, c)).2.2} := by
    intro a b c; unfold sortTri; split_ifs <;> (ext x; simp [or_comm, or_left_comm])
  unfold IntMesh.triFinset
  rw [hset t1.1 t1.2.1 t1.2.2, hset t2.1 t2.2.1 t2.2.2, h]

private lemma sortTri_eq_of_triFinset_eq_2s (M : IntMesh) (hnd : M.verts.Nodup)
    {t1 t2 : ℕ × ℕ × ℕ}
    (hv1 : t1.1 < M.verts.length ∧ t1.2.1 < M.verts.length ∧ t1.2.2 < M.verts.length ∧
           t1.1 ≠ t1.2.1 ∧ t1.2.1 ≠ t1.2.2 ∧ t1.2.2 ≠ t1.1)
    (hv2 : t2.1 < M.verts.length ∧ t2.2.1 < M.verts.length ∧ t2.2.2 < M.verts.length ∧
           t2.1 ≠ t2.2.1 ∧ t2.2.1 ≠ t2.2.2 ∧ t2.2.2 ≠ t2.1)
    (heq : M.triFinset t1 = M.triFinset t2) : sortTri t1 = sortTri t2 := by
  have hinj : ∀ a b : ℕ, a < M.verts.length → b < M.verts.length → M.pt a = M.pt b → a = b :=
    fun a b ha hb h => M.pt_inj_of_nodup hnd ha hb h
  have hmem_iff : ∀ x, x ∈ ({t1.1, t1.2.1, t1.2.2} : Finset ℕ) ↔ x ∈ ({t2.1, t2.2.1, t2.2.2} : Finset ℕ) := by
    intro x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      have h1 : M.pt x ∈ M.triFinset t1 := by
        unfold IntMesh.triFinset; rcases hx with rfl | rfl | rfl <;> simp
      rw [heq] at h1; unfold IntMesh.triFinset at h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      have hxlt : x < M.verts.length := by rcases hx with rfl | rfl | rfl <;> tauto
      rcases h1 with h | h | h
      · exact Or.inl (hinj x t2.1 hxlt hv2.1 h)
      · exact Or.inr (Or.inl (hinj x t2.2.1 hxlt hv2.2.1 h))
      · exact Or.inr (Or.inr (hinj x t2.2.2 hxlt hv2.2.2.1 h))
    · intro hx
      have h2 : M.pt x ∈ M.triFinset t2 := by
        unfold IntMesh.triFinset; rcases hx with rfl | rfl | rfl <;> simp
      rw [← heq] at h2; unfold IntMesh.triFinset at h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      have hxlt : x < M.verts.length := by rcases hx with rfl | rfl | rfl <;> tauto
      rcases h2 with h | h | h
      · exact Or.inl (hinj x t1.1 hxlt hv1.1 h)
      · exact Or.inr (Or.inl (hinj x t1.2.1 hxlt hv1.2.1 h))
      · exact Or.inr (Or.inr (hinj x t1.2.2 hxlt hv1.2.2.1 h))
  have hsort_spec : ∀ t : ℕ × ℕ × ℕ, t.1 ≠ t.2.1 → t.2.1 ≠ t.2.2 → t.2.2 ≠ t.1 →
      (sortTri t).1 < (sortTri t).2.1 ∧ (sortTri t).2.1 < (sortTri t).2.2 ∧
      ∀ x, (x = (sortTri t).1 ∨ x = (sortTri t).2.1 ∨ x = (sortTri t).2.2) ↔
           x ∈ ({t.1, t.2.1, t.2.2} : Finset ℕ) := by
    intro ⟨a, b, c⟩ h1 h2 h3
    dsimp only at h1 h2 h3
    unfold sortTri; dsimp only; split_ifs <;>
      (dsimp only; refine ⟨by omega, by omega, fun x => by simp [or_comm, or_left_comm]⟩)
  obtain ⟨ha1, hb1, hs1⟩ := hsort_spec t1 hv1.2.2.2.1 hv1.2.2.2.2.1 hv1.2.2.2.2.2
  obtain ⟨ha2, hb2, hs2⟩ := hsort_spec t2 hv2.2.2.2.1 hv2.2.2.2.2.1 hv2.2.2.2.2.2
  have hiff : ∀ x, (x = (sortTri t1).1 ∨ x = (sortTri t1).2.1 ∨ x = (sortTri t1).2.2) ↔
      (x = (sortTri t2).1 ∨ x = (sortTri t2).2.1 ∨ x = (sortTri t2).2.2) :=
    fun x => (hs1 x).trans ((hmem_iff x).trans (hs2 x).symm)
  have h1a := (hiff (sortTri t1).1).mp (Or.inl rfl)
  have h1b := (hiff (sortTri t1).2.1).mp (Or.inr (Or.inl rfl))
  have h1c := (hiff (sortTri t1).2.2).mp (Or.inr (Or.inr rfl))
  have h2a := (hiff (sortTri t2).1).mpr (Or.inl rfl)
  have h2b := (hiff (sortTri t2).2.1).mpr (Or.inr (Or.inl rfl))
  have h2c := (hiff (sortTri t2).2.2).mpr (Or.inr (Or.inr rfl))
  rcases h : sortTri t1 with ⟨x1, y1, z1⟩
  rcases h' : sortTri t2 with ⟨x2, y2, z2⟩
  rw [h] at ha1 hb1 h1a h1b h1c h2a h2b h2c
  rw [h'] at ha2 hb2 h1a h1b h1c h2a h2b h2c
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

private lemma sharesEdgeIdx_of_hinged_2s (M : IntMesh) (hnd : M.verts.Nodup)
    {φ : Finset E3 → E3 → E2} {t1 t2 : ℕ × ℕ × ℕ}
    (hv1 : t1.1 < M.verts.length ∧ t1.2.1 < M.verts.length ∧ t1.2.2 < M.verts.length)
    (hv2 : t2.1 < M.verts.length ∧ t2.2.1 < M.verts.length ∧ t2.2.2 < M.verts.length)
    (hhing : Hinged φ (M.triFinset t1) (M.triFinset t2)) :
    sharesEdgeIdx t1 t2 = true := by
  rcases hhing with ⟨p, q, hpq, hp1, hq1, hp2, hq2, _, _⟩
  unfold IntMesh.triFinset at hp1 hq1 hp2 hq2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hq1 hp2 hq2
  have hinj : ∀ a b : ℕ, a < M.verts.length → b < M.verts.length → M.pt a = M.pt b → a = b :=
    fun a b ha hb h => M.pt_inj_of_nodup hnd ha hb h
  have hex : ∀ x : E3, (x = M.pt t1.1 ∨ x = M.pt t1.2.1 ∨ x = M.pt t1.2.2) →
      (x = M.pt t2.1 ∨ x = M.pt t2.2.1 ∨ x = M.pt t2.2.2) →
      ∃ idx : ℕ, idx < M.verts.length ∧ M.pt idx = x ∧
        (idx = t1.1 ∨ idx = t1.2.1 ∨ idx = t1.2.2) ∧
        (idx = t2.1 ∨ idx = t2.2.1 ∨ idx = t2.2.2) := by
    intro x hx1 hx2
    have hex1 : ∃ i : ℕ, i < M.verts.length ∧ M.pt i = x ∧ (i = t1.1 ∨ i = t1.2.1 ∨ i = t1.2.2) := by
      rcases hx1 with rfl | rfl | rfl
      · exact ⟨t1.1, hv1.1, rfl, Or.inl rfl⟩
      · exact ⟨t1.2.1, hv1.2.1, rfl, Or.inr (Or.inl rfl)⟩
      · exact ⟨t1.2.2, hv1.2.2, rfl, Or.inr (Or.inr rfl)⟩
    obtain ⟨i, hilt, hix, hi1⟩ := hex1
    refine ⟨i, hilt, hix, hi1, ?_⟩
    rcases hx2 with h | h | h
    · exact Or.inl (hinj i t2.1 hilt hv2.1 (hix.trans h))
    · exact Or.inr (Or.inl (hinj i t2.2.1 hilt hv2.2.1 (hix.trans h)))
    · exact Or.inr (Or.inr (hinj i t2.2.2 hilt hv2.2.2 (hix.trans h)))
  obtain ⟨ip, _, hptp, hip1, hip2⟩ := hex p hp1 hp2
  obtain ⟨iq, _, hptq, hiq1, hiq2⟩ := hex q hq1 hq2
  have hne : ip ≠ iq := fun h => hpq (by rw [← hptp, ← hptq, h])
  unfold sharesEdgeIdx
  dsimp only
  simp only [decide_eq_true_eq]
  have hmem2 : ∀ v : ℕ, (v = t2.1 ∨ v = t2.2.1 ∨ v = t2.2.2) →
      ((v == t2.1) || (v == t2.2.1) || (v == t2.2.2)) = true := by
    intro v hv; rcases hv with h | h | h <;> simp [h]
  have hp_m := hmem2 ip hip2
  have hq_m := hmem2 iq hiq2
  rcases hip1 with rfl | rfl | rfl <;> rcases hiq1 with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hne
    | (simp only [hp_m, hq_m, ↓reduceIte]; split_ifs <;> omega)

/-- Standalone helper: if `M.checkQ0Inside = true` and three faces in `M.tris` have linearly
independent `realNormal`s, then `M.checkNormalsSpan3 = true`! -/
private lemma checkNormalsSpan3_of_three_2s (M : IntMesh)
    (hM_q0_in : M.checkQ0Inside = true)
    (tSpan0 tSpan1 tSpan2 : ℕ × ℕ × ℕ)
    (htSpan0 : tSpan0 ∈ M.tris) (htSpan1 : tSpan1 ∈ M.tris) (htSpan2 : tSpan2 ∈ M.tris)
    (hdet3 : inner ℝ (crossR (M.realNormal tSpan0) (M.realNormal tSpan1)) (M.realNormal tSpan2) ≠ 0) :
    M.checkNormalsSpan3 = true := by
  cases htc : M.tris with
  | nil => rw [htc] at htSpan0; cases htSpan0
  | cons f0 rest =>
    have hsc_ne : ((M.scale : ℝ)⁻¹ * (M.scale : ℝ)⁻¹) ≠ 0 :=
      mul_ne_zero (inv_ne_zero M.scale_pos_real.ne') (inv_ne_zero M.scale_pos_real.ne')
    have hcrossZ_ne_iff : ∀ a b : ℕ × ℕ × ℕ,
        (crossZ (M.faceNormal a) (M.faceNormal b) != (0, 0, 0)) = true ↔
          crossR (M.realNormal a) (M.realNormal b) ≠ 0 := by
      intro a b
      rw [bne_iff_ne, M.realNormal_eq_smul_faceNormal a, M.realNormal_eq_smul_faceNormal b,
        crossR_smul_left, crossR_smul_right, smul_smul, crossR_toE3Raw]
      have hsc2 : (((M.scale : ℝ)⁻¹ * (M.scale : ℝ)⁻¹) * ((M.scale : ℝ)⁻¹ * (M.scale : ℝ)⁻¹)) ≠ 0 :=
        mul_ne_zero hsc_ne hsc_ne
      constructor
      · intro hne h0
        have hz : toE3Raw (crossZ (M.faceNormal a) (M.faceNormal b)) = toE3Raw (0, 0, 0) := by
          rw [(smul_eq_zero.mp h0).resolve_left hsc2, E3_ext_iff]; simp
        exact hne (toE3Raw_injective hz)
      · intro hne h0; apply hne; rw [h0]
        have : toE3Raw (0, 0, 0) = 0 := by rw [E3_ext_iff]; simp
        rw [this, smul_zero]
    have hdotZ_ne_iff : ∀ a b c : ℕ × ℕ × ℕ,
        (dotZ (crossZ (M.faceNormal a) (M.faceNormal b)) (M.faceNormal c) != 0) = true ↔
          inner ℝ (crossR (M.realNormal a) (M.realNormal b)) (M.realNormal c) ≠ 0 := by
      intro a b c
      rw [bne_iff_ne, M.realNormal_eq_smul_faceNormal a, M.realNormal_eq_smul_faceNormal b,
        M.realNormal_eq_smul_faceNormal c, crossR_smul_left, crossR_smul_right, smul_smul,
        crossR_toE3Raw, real_inner_smul_left, real_inner_smul_right, inner_toE3Raw]
      have hsc3 : (((M.scale : ℝ)⁻¹ * (M.scale : ℝ)⁻¹) * ((M.scale : ℝ)⁻¹ * (M.scale : ℝ)⁻¹)) ≠ 0 :=
        mul_ne_zero hsc_ne hsc_ne
      constructor
      · intro hne h0
        have h1 : (dotZ (crossZ (M.faceNormal a) (M.faceNormal b)) (M.faceNormal c) : ℝ) = 0 := by
          rcases mul_eq_zero.mp h0 with h | h
          · exact absurd h hsc3
          · exact (mul_eq_zero.mp h).resolve_left hsc_ne
        exact hne (Int.cast_eq_zero.mp h1)
      · intro hne h0; apply hne; rw [h0]; simp
    have hf0_ne : M.realNormal f0 ≠ 0 := by
      intro h0
      have hq := hM_q0_in; unfold IntMesh.checkQ0Inside at hq
      have hq0f := List.all_eq_true.mp hq f0 (by rw [htc]; simp)
      simp only [BitTree.getD_ofList, decide_eq_true_eq] at hq0f
      change dotZ (M.faceNormal f0) (subZ M.q0 (M.ptZ f0.1)) < 0 at hq0f
      rw [← M.inner_realNormal_lt_iff f0 M.q0] at hq0f
      unfold IntMesh.realOffset at hq0f
      rw [h0, inner_zero_left, inner_zero_left] at hq0f; exact lt_irrefl 0 hq0f
    have hex_g1 : ∃ g1 ∈ rest, crossR (M.realNormal f0) (M.realNormal g1) ≠ 0 := by
      by_contra hnone; push Not at hnone
      have hcol : ∀ t ∈ M.tris, crossR (M.realNormal f0) (M.realNormal t) = 0 := by
        intro t ht; rw [htc] at ht
        rcases List.mem_cons.mp ht with rfl | hrest
        · rw [E3_ext_iff]; refine ⟨?_, ?_, ?_⟩ <;> simp [crossR_zero, crossR_one, crossR_two] <;> ring
        · exact hnone t hrest
      have hpar : ∀ v : E3, crossR (M.realNormal f0) v = 0 →
          ∃ c : ℝ, v = c • M.realNormal f0 := by
        intro v hv
        refine ⟨inner ℝ v (M.realNormal f0) / ‖M.realNormal f0‖ ^ 2, ?_⟩
        have hnsq : ‖M.realNormal f0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hf0_ne)
        have h0 : (crossR (M.realNormal f0) v) 0 = 0 := congrArg (· 0) hv
        have h1 : (crossR (M.realNormal f0) v) 1 = 0 := congrArg (· 1) hv
        have h2 : (crossR (M.realNormal f0) v) 2 = 0 := congrArg (· 2) hv
        simp only [crossR_zero, crossR_one, crossR_two, PiLp.zero_apply] at h0 h1 h2
        have hnsq' : M.realNormal f0 0 ^ 2 + M.realNormal f0 1 ^ 2 + M.realNormal f0 2 ^ 2 ≠ 0 := by
          rw [← norm_sq_E3]; exact hnsq
        rw [E3_ext_iff]
        refine ⟨?_, ?_, ?_⟩
        · simp only [PiLp.smul_apply, smul_eq_mul, inner_E3, norm_sq_E3]
          field_simp [hnsq']
          have hlin : v 0 * (M.realNormal f0 0 ^ 2 + M.realNormal f0 1 ^ 2 + M.realNormal f0 2 ^ 2) -
              (v 0 * M.realNormal f0 0 + v 1 * M.realNormal f0 1 + v 2 * M.realNormal f0 2) * M.realNormal f0 0 =
              M.realNormal f0 2 * (M.realNormal f0 2 * v 0 - M.realNormal f0 0 * v 2) -
              M.realNormal f0 1 * (M.realNormal f0 0 * v 1 - M.realNormal f0 1 * v 0) := by ring
          rw [h1, h2] at hlin; linarith
        · simp only [PiLp.smul_apply, smul_eq_mul, inner_E3, norm_sq_E3]
          field_simp [hnsq']
          have hlin : v 1 * (M.realNormal f0 0 ^ 2 + M.realNormal f0 1 ^ 2 + M.realNormal f0 2 ^ 2) -
              (v 0 * M.realNormal f0 0 + v 1 * M.realNormal f0 1 + v 2 * M.realNormal f0 2) * M.realNormal f0 1 =
              M.realNormal f0 0 * (M.realNormal f0 0 * v 1 - M.realNormal f0 1 * v 0) -
              M.realNormal f0 2 * (M.realNormal f0 1 * v 2 - M.realNormal f0 2 * v 1) := by ring
          rw [h2, h0] at hlin; linarith
        · simp only [PiLp.smul_apply, smul_eq_mul, inner_E3, norm_sq_E3]
          field_simp [hnsq']
          have hlin : v 2 * (M.realNormal f0 0 ^ 2 + M.realNormal f0 1 ^ 2 + M.realNormal f0 2 ^ 2) -
              (v 0 * M.realNormal f0 0 + v 1 * M.realNormal f0 1 + v 2 * M.realNormal f0 2) * M.realNormal f0 2 =
              M.realNormal f0 1 * (M.realNormal f0 1 * v 2 - M.realNormal f0 2 * v 1) -
              M.realNormal f0 0 * (M.realNormal f0 2 * v 0 - M.realNormal f0 0 * v 2) := by ring
          rw [h0, h1] at hlin; linarith
      obtain ⟨c0, hc0⟩ := hpar _ (hcol tSpan0 htSpan0)
      obtain ⟨c1, hc1⟩ := hpar _ (hcol tSpan1 htSpan1)
      apply hdet3
      rw [hc0, hc1, crossR_smul_left, crossR_smul_right, smul_smul]
      have hself : crossR (M.realNormal f0) (M.realNormal f0) = 0 := by
        rw [E3_ext_iff]; refine ⟨?_, ?_, ?_⟩ <;> simp [crossR_zero, crossR_one, crossR_two] <;> ring
      rw [hself, smul_zero, inner_zero_left]
    unfold IntMesh.checkNormalsSpan3
    rw [htc]; simp only [BitTree.getD_ofList]
    change (match rest.find? (fun f1 => crossZ (M.faceNormal f0) (M.faceNormal f1) != (0, 0, 0)) with
      | none => false
      | some f1 => rest.any (fun f2 => dotZ (crossZ (M.faceNormal f0) (M.faceNormal f1)) (M.faceNormal f2) != 0)) = true
    cases hfind : rest.find? (fun f1 => crossZ (M.faceNormal f0) (M.faceNormal f1) != (0, 0, 0)) with
    | none =>
      exfalso; obtain ⟨g1, hg1, hcr⟩ := hex_g1
      exact List.find?_eq_none.mp hfind g1 hg1 ((hcrossZ_ne_iff f0 g1).mpr hcr)
    | some f1 =>
      have hf1_cr : crossR (M.realNormal f0) (M.realNormal f1) ≠ 0 :=
        (hcrossZ_ne_iff f0 f1).mp (List.find?_some (p := fun x => crossZ (M.faceNormal f0) (M.faceNormal x) != (0, 0, 0)) hfind)
      rw [List.any_eq_true]
      set w := crossR (M.realNormal f0) (M.realNormal f1)
      have hw_f0 : inner ℝ w (M.realNormal f0) = 0 := inner_crossR_left _ _
      have hnot_all_zero : ∃ t ∈ ([tSpan0, tSpan1, tSpan2] : List (ℕ × ℕ × ℕ)),
          inner ℝ w (M.realNormal t) ≠ 0 := by
        by_contra hall; push Not at hall
        have h0 : inner ℝ (M.realNormal tSpan0) w = 0 := by rw [real_inner_comm]; exact hall tSpan0 (by simp)
        have h1 : inner ℝ (M.realNormal tSpan1) w = 0 := by rw [real_inner_comm]; exact hall tSpan1 (by simp)
        have h2 : inner ℝ (M.realNormal tSpan2) w = 0 := by rw [real_inner_comm]; exact hall tSpan2 (by simp)
        have hcr := cramer_crossR (M.realNormal tSpan0) (M.realNormal tSpan1) (M.realNormal tSpan2) w
        rw [h0, h1, h2] at hcr; simp only [zero_smul, add_zero] at hcr
        have hdet_eq : inner ℝ (M.realNormal tSpan0) (crossR (M.realNormal tSpan1) (M.realNormal tSpan2)) =
            inner ℝ (crossR (M.realNormal tSpan0) (M.realNormal tSpan1)) (M.realNormal tSpan2) := by
          rw [inner_E3, inner_E3]; simp [crossR]; ring
        rw [hdet_eq] at hcr
        exact hf1_cr ((smul_eq_zero.mp hcr).resolve_left hdet3)
      obtain ⟨t, ht_in, hwt_ne⟩ := hnot_all_zero
      have ht_tris : t ∈ M.tris := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_in
        rcases ht_in with rfl | rfl | rfl <;> assumption
      rw [htc] at ht_tris
      rcases List.mem_cons.mp ht_tris with rfl | ht_rest
      · exact absurd hw_f0 hwt_ne
      · exact ⟨t, ht_rest, (hdotZ_ne_iff f0 f1 t).mpr hwt_ne⟩

set_option maxHeartbeats 1200000 in
/-- **Master 2-Strong + 2-Weak Half-Turn Tetrahedron Counterexample Theorem:**
Given:
- Combinatorial 4-cap closed triangulated mesh `tris` on `nV` vertices with `MinVertexDegreeGE d`
  and `dualTree`,
- Half-turn symmetry `(mR, uR, invU2, rhoPerm)` fixing interior point `q0R`,
- Strong Cap 0 `(C0, PR0, ZR0, gradR0, vmap0)` with exact intra-cap concavity `hCap0Concave`
  and asymptotic `s → 0⁺` non-unfoldability `hCap0NoNet` under `CapFrame.vertical.embed s`,
- Weak Cap 2 + guard `g2` (`CW2, vmapW2`) with `s → 0⁺` non-unfoldability `hWeak2NoNet`,
- Pure-kernel `s = 0` checks (`hHalfTurn`, `hWeak2Conv`, `hPts0Dist`, `hSpan3`, `hPart4`),
produces an EXPLICIT rational strictly convex triangulated counterexample `S : Finset E3` with
`S.card = nV`, `(faces S).card = tris.length`, `MinVertexDegreeGE S d`, and `HasNoNet (faces S)`! -/
theorem twoStrongTwoWeak_counterexample {P nV : ℕ} (hnV : 0 < nV)
    (C0 CW2 : CapComplex)
    (PR0 : Fin C0.n → RawRat × RawRat) (ZR0 : Fin C0.n → RawRat)
    (gradR0 : Fin C0.faces.length → RawRat × RawRat)
    (hden0 : checkRawDenPos PR0 ZR0 = true)
    (hpos0 : checkFacesPosRaw C0 PR0 = true)
    (hgrad0 : checkGradsRaw C0 PR0 ZR0 gradR0 = true)
    (vmap0 : Fin C0.n → Fin nV) (vmapW2 : Fin CW2.n → Fin nV)
    (cap0Z : Fin nV → RawRat)
    (mR uR q0R : RawRat3) (invU2 : RawRat)
    (pts0R : Fin nV → RawRat3) (pts0I : Fin nV → Pt3I P) (q0I : Pt3I P)
    (rhoPerm : Fin nV → Fin nV)
    (tris cap2 : List (ℕ × ℕ × ℕ)) (g2 w2 : ℕ × ℕ × ℕ) (dualTree : List (ℕ × ℕ))
    (d : ℕ) (hd3 : 3 ≤ d)
    (tSpan0 tSpan1 tSpan2 : ℕ × ℕ × ℕ)
    (htSpan0 : tSpan0 ∈ tris) (htSpan1 : tSpan1 ∈ tris) (htSpan2 : tSpan2 ∈ tris)
    (hTrisValid : tris.all (fun (a, b, c) =>
      decide (a < nV) && decide (b < nV) && decide (c < nV) &&
      decide (a ≠ b) && decide (b ≠ c) && decide (c ≠ a)) = true)
    (hClosed : let sf := msort lePairNat (fwdEdges tris)
      let sr := msort lePairNat (revEdges tris)
      isStrictlySorted ltPairNat sf && (sf == sr) = true)
    (hMinDeg : checkMinDegree nV tris d = true)
    (hDualTree : checkDualTree tris dualTree = true)
    (hPart4 : checkTwoStrongTwoWeakPartition C0 CW2 vmap0 vmapW2 rhoPerm tris cap2 g2 w2 = true)
    (hHalfTurn : checkHalfTurnAndCap0Data C0 PR0 ZR0 vmap0 cap0Z mR uR q0R invU2 pts0R pts0I q0I rhoPerm = true)
    (hCap0Concave : checkCap0GradConcaveRaw C0 PR0 ZR0 gradR0 = true)
    (hWeak2Conv : checkWeak2ConvexIval nV cap2 pts0I q0I = true)
    (hPts0Dist : checkPts0DistinctIval nV pts0I = true)
    (hSpan3 : checkThreeNormalsSpanIval nV pts0I tSpan0 tSpan1 tSpan2 = true)
    (hCap0NoNet : ∃ s_s > 0, ∀ s : ℝ, 0 < s → s ≤ s_s →
      ∀ φ, ¬ IsNet (C0.faceFinsets (fun v =>
        CapFrame.vertical.embed s (anisoRawToE2 1 1 (PR0 v)) (ZR0 v).toR)) φ)
    (hWeak2NoNet : ∃ s_w > 0, ∀ s : ℝ, 0 ≤ s → s ≤ s_w →
      ∀ φ, ¬ IsNet (CW2.faceFinsets (fun v =>
        let j := vmapW2 v
        (pts0R j).toE3 + (s * (cap0Z j).toR) • mkE3 0 0 1 +
          (s * (cap0Z (rhoPerm j)).toR) • halfTurnLin uR.toE3 (mkE3 0 0 1))) φ) :
    ∃ S : Finset E3, S.card = nV ∧ IsRationalPolytope S ∧
      IsTriangulatedPolytope S ∧ (faces S).card = tris.length ∧
      MinVertexDegreeGE S d ∧ HasNoNet (faces S) := by
  classical
  -- Step 1: Unpack `hHalfTurn` and construct `iso : E3 ≃ᵢ E3` and parametric family `pts s j`.
  unfold checkHalfTurnAndCap0Data at hHalfTurn
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hHalfTurn
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hmDen, huDen⟩, hq0Den⟩, hinv⟩, hq0Fix⟩, hq0Mem⟩, hq0ZNeg⟩, hAllVerts⟩, hCap0Match⟩, hNonCap0Z⟩ := hHalfTurn
  have hu_ne : uR.toE3 ≠ 0 := by
    have hu' := RawRat3.denPos_spec huDen
    have hinvR := RawRat.eqB_sound hinv
    rw [RawRat.toR_mul] at hinvR
    have hdot_u : (RawRat3.dot uR uR).toR = ‖uR.toE3‖ ^ 2 := by
      unfold RawRat3.dot
      rw [RawRat.toR_add (Nat.mul_pos (Nat.mul_pos hu'.1 hu'.1) (Nat.mul_pos hu'.2.1 hu'.2.1))
            (Nat.mul_pos hu'.2.2 hu'.2.2),
          RawRat.toR_add (Nat.mul_pos hu'.1 hu'.1) (Nat.mul_pos hu'.2.1 hu'.2.1),
          RawRat.toR_mul, RawRat.toR_mul, RawRat.toR_mul, norm_sq_E3]
      simp only [RawRat3.toE3_zero, RawRat3.toE3_one, RawRat3.toE3_two]; ring
    intro h0
    rw [hdot_u, h0, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul] at hinvR
    simp [RawRat.toR] at hinvR
  let iso : E3 ≃ᵢ E3 := halfTurnIso mR.toE3 uR.toE3 hu_ne
  let e3 : E3 := mkE3 0 0 1
  let pts : ℝ → Fin nV → E3 := fun s j =>
    (pts0R j).toE3 + (s * (cap0Z j).toR) • e3 +
      (s * (cap0Z (rhoPerm j)).toR) • halfTurnLin uR.toE3 e3
  have hcont_pt : ∀ j : Fin nV, Continuous (fun s : ℝ => pts s j) := by
    intro j; dsimp only [pts]; fun_prop
  have hpts_zero : ∀ j : Fin nV, pts 0 j = (pts0R j).toE3 := by
    intro j; simp [pts]
  have hpts_mem0 : ∀ j : Fin nV, Mem3 P (pts 0 j) (pts0I j) := fun j => by
    rw [hpts_zero j]
    exact mem3_of_checkRawRat3MemIval (hAllVerts j (List.mem_finRange j)).1.1.2
  have hq0_mem : Mem3 P q0R.toE3 q0I := mem3_of_checkRawRat3MemIval hq0Mem
  have hq0_fix : iso q0R.toE3 = q0R.toE3 := by
    change halfTurnE3 mR.toE3 uR.toE3 q0R.toE3 = q0R.toE3
    rw [← halfTurnRaw_toE3 hmDen huDen hq0Den hinv]
    exact RawRat3.eqB_sound hq0Fix
  have hrho_inv : ∀ j : Fin nV, rhoPerm (rhoPerm j) = j := fun j =>
    (hAllVerts j (List.mem_finRange j)).1.2
  have hiso_pts0 : ∀ j : Fin nV, iso (pts 0 j) = pts 0 (rhoPerm j) := fun j => by
    rw [hpts_zero j, hpts_zero (rhoPerm j)]
    change halfTurnE3 mR.toE3 uR.toE3 (pts0R j).toE3 = (pts0R (rhoPerm j)).toE3
    have hdenj := (hAllVerts j (List.mem_finRange j)).1.1.1.1
    rw [← halfTurnRaw_toE3 hmDen huDen hdenj hinv]
    exact RawRat3.eqB_sound (hAllVerts j (List.mem_finRange j)).2
  have hiso_pts : ∀ (s : ℝ) (j : Fin nV), iso (pts s j) = pts s (rhoPerm j) := by
    intro s j
    change halfTurnE3 mR.toE3 uR.toE3 (pts s j) = pts s (rhoPerm j)
    have hsub : pts s j - mR.toE3 = ((pts0R j).toE3 - mR.toE3) +
        ((s * (cap0Z j).toR) • e3 + (s * (cap0Z (rhoPerm j)).toR) • halfTurnLin uR.toE3 e3) := by
      dsimp only [pts]; abel
    have hlin : halfTurnLin uR.toE3 (pts s j - mR.toE3) =
        halfTurnLin uR.toE3 ((pts0R j).toE3 - mR.toE3) +
        (s * (cap0Z j).toR) • halfTurnLin uR.toE3 e3 +
        (s * (cap0Z (rhoPerm j)).toR) • e3 := by
      rw [hsub, halfTurnLin_add, halfTurnLin_add, halfTurnLin_smul, halfTurnLin_smul,
        halfTurnLin_involutive hu_ne, add_assoc]
    have h0 := hiso_pts0 j
    rw [hpts_zero j, hpts_zero (rhoPerm j)] at h0
    change mR.toE3 + halfTurnLin uR.toE3 ((pts0R j).toE3 - mR.toE3) = (pts0R (rhoPerm j)).toE3 at h0
    unfold halfTurnE3
    rw [hlin, ← add_assoc, ← add_assoc, h0]
    dsimp only [pts]; rw [hrho_inv j]; abel
  -- Exact match between `pts s (vmap0 v)` and `CapFrame.vertical.embed s`!
  have hpts_cap0 : ∀ (s : ℝ) (v : Fin C0.n),
      pts s (vmap0 v) = mkE3 (PR0 v).1.toR (PR0 v).2.toR (s * (ZR0 v).toR) := by
    intro s v
    have hv := hCap0Match v (List.mem_finRange v)
    have hx := RawRat.eqB_sound hv.1.1.1.1
    have hy := RawRat.eqB_sound hv.1.1.1.2
    have hz0 := RawRat.eqB_sound hv.1.1.2
    have hcz := RawRat.eqB_sound hv.1.2
    have hczr := RawRat.eqB_sound hv.2
    have h01 : RawRat.toR (0, 1) = (0 : ℝ) := by simp [RawRat.toR]
    rw [h01] at hz0 hczr
    rw [E3_ext_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp only [pts, e3, hcz, hczr, mul_zero, zero_smul, add_zero, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, RawRat3.toE3_zero, mkE3_zero, hx]
    · simp only [pts, e3, hcz, hczr, mul_zero, zero_smul, add_zero, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, RawRat3.toE3_one, mkE3_one, hy]
    · simp only [pts, e3, hcz, hczr, mul_zero, zero_smul, add_zero, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, RawRat3.toE3_two, mkE3_two, hz0]; ring
  have hpts_cap0_embed : ∀ (s : ℝ) (v : Fin C0.n),
      pts s (vmap0 v) = CapFrame.vertical.embed s (anisoRawToE2 1 1 (PR0 v)) (ZR0 v).toR := by
    intro s v; rw [hpts_cap0 s v, E3_ext_iff]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [CapFrame.vertical, CapFrame.embed, anisoRawToE2, e₃,
        mkE2_apply_zero, mkE2_apply_one, mkE3_zero, mkE3_one, mkE3_two]
  -- Step 2: Unpack `hPart4` and `hTrisValid`.
  let cap0 := C0.faces.map (mapCapFaceFin vmap0)
  let cap1 := cap0.map (mapTriFin rhoPerm)
  let cap3 := cap2.map (mapTriFin rhoPerm)
  let g3 := mapTriFin rhoPerm g2
  let w3 := mapTriFin rhoPerm w2
  let caps : Fin 4 → List (ℕ × ℕ × ℕ) := ![cap0, cap1, cap2, cap3]
  unfold checkTwoStrongTwoWeakPartition at hPart4
  dsimp only at hPart4
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hPart4
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨htris_eq, hcap0_ne⟩, hcap2_ne⟩, hallSorted⟩, hatMost1⟩, hw2_in⟩, hg2_in⟩,
    hseam02⟩, hseam13⟩, hCW2_same⟩ := hPart4
  have hvalid_tri : ∀ t ∈ tris,
      t.1 < nV ∧ t.2.1 < nV ∧ t.2.2 < nV ∧ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro t ht
    have h := List.all_eq_true.mp hTrisValid t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  -- Step 3: Continuity thresholds at `s = 0`!
  -- (A) Pairwise vertex distinctness near `s = 0`
  have hcond_dist : ∀ u v : Fin nV, u ≠ v → ∃ s1 > 0, ∀ s, 0 ≤ s → s ≤ s1 → pts s u ≠ pts s v := by
    intro u v hne
    unfold checkPts0DistinctIval at hPts0Dist
    simp only [List.all_eq_true] at hPts0Dist
    have h0 : pts 0 u ≠ pts 0 v := by
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
      · have h := hPts0Dist u (List.mem_finRange u) v (List.mem_finRange v)
        simp only [hlt, ↓reduceIte] at h
        exact ne_of_disjoint3I (hpts_mem0 u) (hpts_mem0 v) h
      · have h := hPts0Dist v (List.mem_finRange v) u (List.mem_finRange u)
        simp only [hlt, ↓reduceIte] at h
        exact (ne_of_disjoint3I (hpts_mem0 v) (hpts_mem0 u) h).symm
    have hpos : 0 < dist (pts 0 u) (pts 0 v) := dist_pos.mpr h0
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp
      (isOpen_lt continuous_const ((hcont_pt u).dist (hcont_pt v))) 0 hpos
    refine ⟨ε / 2, by positivity, fun s hs0 hs heq => ?_⟩
    have hlt := hb (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs0]; linarith)
    change 0 < dist (pts s u) (pts s v) at hlt
    rw [heq, dist_self] at hlt; exact lt_irrefl 0 hlt
  -- (B) Cap 0 face positive 2D det & exact intra-cap concavity for ALL `s > 0`
  have hden0' : ∀ v : Fin C0.n, 0 < (PR0 v).1.2 ∧ 0 < (PR0 v).2.2 ∧ 0 < (ZR0 v).2 := fun v =>
    of_decide_eq_true (List.all_eq_true.mp hden0 v (List.mem_finRange v))
  have hdet2_pos : ∀ i : C0.FaceIdx,
      0 < ((PR0 C0.faces[i].2.1).1.toR - (PR0 C0.faces[i].1).1.toR) *
          ((PR0 C0.faces[i].2.2).2.toR - (PR0 C0.faces[i].1).2.toR) -
          ((PR0 C0.faces[i].2.1).2.toR - (PR0 C0.faces[i].1).2.toR) *
          ((PR0 C0.faces[i].2.2).1.toR - (PR0 C0.faces[i].1).1.toR) := by
    intro i
    have h := RawRat.pos_sound (List.all_eq_true.mp hpos0 i (List.mem_finRange i))
    rw [det2Raw_toR (hden0' _).1 (hden0' _).2.1 (hden0' _).1 (hden0' _).2.1
      (hden0' _).1 (hden0' _).2.1] at h
    exact h
  have hgrad_eq : ∀ i : C0.FaceIdx,
      (ZR0 C0.faces[i].2.1).toR - (ZR0 C0.faces[i].1).toR =
        (gradR0 i).1.toR * ((PR0 C0.faces[i].2.1).1.toR - (PR0 C0.faces[i].1).1.toR) +
        (gradR0 i).2.toR * ((PR0 C0.faces[i].2.1).2.toR - (PR0 C0.faces[i].1).2.toR) ∧
      (ZR0 C0.faces[i].2.2).toR - (ZR0 C0.faces[i].1).toR =
        (gradR0 i).1.toR * ((PR0 C0.faces[i].2.2).1.toR - (PR0 C0.faces[i].1).1.toR) +
        (gradR0 i).2.toR * ((PR0 C0.faces[i].2.2).2.toR - (PR0 C0.faces[i].1).2.toR) := by
    intro i
    unfold checkGradsRaw at hgrad0
    have hi := List.all_eq_true.mp hgrad0 i (List.mem_finRange i)
    simp only [Bool.and_eq_true] at hi
    have h1 := RawRat.eqB_sound hi.1.2
    have h2 := RawRat.eqB_sound hi.2
    have hgden : 0 < (gradR0 i).1.2 ∧ 0 < (gradR0 i).2.2 := of_decide_eq_true hi.1.1
    rw [RawRat.toR_add (Nat.mul_pos hgden.1 (Nat.mul_pos (hden0' _).1 (hden0' _).1))
          (Nat.mul_pos hgden.2 (Nat.mul_pos (hden0' _).2.1 (hden0' _).2.1)),
        RawRat.toR_mul, RawRat.toR_mul,
        RawRat.toR_sub (hden0' _).1 (hden0' _).1, RawRat.toR_sub (hden0' _).2.1 (hden0' _).2.1,
        RawRat.toR_sub (hden0' _).2.2 (hden0' _).2.2] at h1
    rw [RawRat.toR_add (Nat.mul_pos hgden.1 (Nat.mul_pos (hden0' _).1 (hden0' _).1))
          (Nat.mul_pos hgden.2 (Nat.mul_pos (hden0' _).2.1 (hden0' _).2.1)),
        RawRat.toR_mul, RawRat.toR_mul,
        RawRat.toR_sub (hden0' _).1 (hden0' _).1, RawRat.toR_sub (hden0' _).2.1 (hden0' _).2.1,
        RawRat.toR_sub (hden0' _).2.2 (hden0' _).2.2] at h2
    exact ⟨h1.symm, h2.symm⟩
  have hcap0_intra : ∀ (s : ℝ), 0 < s → ∀ (i : C0.FaceIdx) (q : Fin C0.n),
      q ≠ C0.faces[i].1 → q ≠ C0.faces[i].2.1 → q ≠ C0.faces[i].2.2 →
      inner ℝ (crossR (pts s (vmap0 C0.faces[i].2.1) - pts s (vmap0 C0.faces[i].1))
                       (pts s (vmap0 C0.faces[i].2.2) - pts s (vmap0 C0.faces[i].1)))
              (pts s (vmap0 q) - pts s (vmap0 C0.faces[i].1)) < 0 := by
    intro s hs i q hq1 hq2 hq3
    rw [hpts_cap0, hpts_cap0, hpts_cap0, hpts_cap0,
      cap0_intra_det_eq (hgrad_eq i).1 (hgrad_eq i).2]
    unfold checkCap0GradConcaveRaw at hCap0Concave
    have hq := List.all_eq_true.mp (List.all_eq_true.mp hCap0Concave i (List.mem_finRange i)) q (List.mem_finRange q)
    have hne_b : (q == C0.faces[i].1 || q == C0.faces[i].2.1 || q == C0.faces[i].2.2) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨⟨hq1, hq2⟩, hq3⟩
    rw [hne_b] at hq; simp only [Bool.false_eq_true, ↓reduceIte] at hq
    have hlt := RawRat.ltB_sound hq
    have hgden : 0 < (gradR0 i).1.2 ∧ 0 < (gradR0 i).2.2 := by
      unfold checkGradsRaw at hgrad0
      have hi := List.all_eq_true.mp hgrad0 i (List.mem_finRange i)
      simp only [Bool.and_eq_true] at hi; exact of_decide_eq_true hi.1.1
    rw [RawRat.toR_sub (hden0' _).2.2 (hden0' _).2.2,
        RawRat.toR_add (Nat.mul_pos hgden.1 (Nat.mul_pos (hden0' _).1 (hden0' _).1))
          (Nat.mul_pos hgden.2 (Nat.mul_pos (hden0' _).2.1 (hden0' _).2.1)),
        RawRat.toR_mul, RawRat.toR_mul,
        RawRat.toR_sub (hden0' _).1 (hden0' _).1, RawRat.toR_sub (hden0' _).2.1 (hden0' _).2.1] at hlt
    exact mul_neg_of_pos_of_neg (mul_pos hs (hdet2_pos i)) (sub_neg.mpr hlt)
  -- (C) Cap 0 cross-cap vertices & `q0` near `s = 0`
  have hcap0_normal0 : ∀ i : C0.FaceIdx,
      crossR (pts 0 (vmap0 C0.faces[i].2.1) - pts 0 (vmap0 C0.faces[i].1))
             (pts 0 (vmap0 C0.faces[i].2.2) - pts 0 (vmap0 C0.faces[i].1)) =
      mkE3 0 0 (((PR0 C0.faces[i].2.1).1.toR - (PR0 C0.faces[i].1).1.toR) *
                ((PR0 C0.faces[i].2.2).2.toR - (PR0 C0.faces[i].1).2.toR) -
                ((PR0 C0.faces[i].2.1).2.toR - (PR0 C0.faces[i].1).2.toR) *
                ((PR0 C0.faces[i].2.2).1.toR - (PR0 C0.faces[i].1).1.toR)) := by
    intro i; rw [hpts_cap0, hpts_cap0, hpts_cap0, E3_ext_iff]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [crossR_zero, crossR_one, crossR_two, mkE3_zero, mkE3_one, mkE3_two]
  have hcond_cap0_cross : ∀ (i : C0.FaceIdx) (j : Fin nV),
      (¬ ∃ v : Fin C0.n, vmap0 v = j) →
      ∃ s1 > 0, ∀ s, 0 ≤ s → s ≤ s1 →
        inner ℝ (crossR (pts s (vmap0 C0.faces[i].2.1) - pts s (vmap0 C0.faces[i].1))
                         (pts s (vmap0 C0.faces[i].2.2) - pts s (vmap0 C0.faces[i].1)))
                (pts s j - pts s (vmap0 C0.faces[i].1)) < 0 := by
    intro i j hj_not
    let g : ℝ → ℝ := fun s =>
      inner ℝ (crossR (pts s (vmap0 C0.faces[i].2.1) - pts s (vmap0 C0.faces[i].1))
                       (pts s (vmap0 C0.faces[i].2.2) - pts s (vmap0 C0.faces[i].1)))
              (pts s j - pts s (vmap0 C0.faces[i].1))
    have hg_cont : Continuous g :=
      (continuous_crossR_2s ((hcont_pt _).sub (hcont_pt _)) ((hcont_pt _).sub (hcont_pt _))).inner
        ((hcont_pt j).sub (hcont_pt _))
    have hg0 : g 0 < 0 := by
      dsimp only [g]; rw [hcap0_normal0 i, hpts_zero j, hpts_cap0 0 _, inner_E3]
      simp only [PiLp.sub_apply, mkE3_zero, mkE3_one, mkE3_two, RawRat3.toE3_two, zero_mul, zero_add, sub_zero]
      have hj_z : (pts0R j).2.2.toR < 0 := by
        have h := hNonCap0Z j (List.mem_finRange j)
        have hfalse : (List.finRange C0.n).any (fun v => vmap0 v == j) = false := by
          rw [Bool.eq_false_iff]; intro ht
          obtain ⟨v, _, hv⟩ := List.any_eq_true.mp ht
          exact hj_not ⟨v, beq_iff_eq.mp hv⟩
        rw [hfalse] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        simpa [RawRat.toR] using RawRat.ltB_sound h
      exact mul_neg_of_pos_of_neg (hdet2_pos i) hj_z
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (isOpen_lt hg_cont continuous_const) 0 hg0
    refine ⟨ε / 2, by positivity, fun s hs0 hs =>
      hb (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs0]; linarith)⟩
  have hcond_cap0_q0 : ∀ i : C0.FaceIdx,
      ∃ s1 > 0, ∀ s, 0 ≤ s → s ≤ s1 →
        inner ℝ (crossR (pts s (vmap0 C0.faces[i].2.1) - pts s (vmap0 C0.faces[i].1))
                         (pts s (vmap0 C0.faces[i].2.2) - pts s (vmap0 C0.faces[i].1)))
                (q0R.toE3 - pts s (vmap0 C0.faces[i].1)) < 0 := by
    intro i
    let g : ℝ → ℝ := fun s =>
      inner ℝ (crossR (pts s (vmap0 C0.faces[i].2.1) - pts s (vmap0 C0.faces[i].1))
                       (pts s (vmap0 C0.faces[i].2.2) - pts s (vmap0 C0.faces[i].1)))
              (q0R.toE3 - pts s (vmap0 C0.faces[i].1))
    have hg_cont : Continuous g :=
      (continuous_crossR_2s ((hcont_pt _).sub (hcont_pt _)) ((hcont_pt _).sub (hcont_pt _))).inner
        (continuous_const.sub (hcont_pt _))
    have hg0 : g 0 < 0 := by
      dsimp only [g]; rw [hcap0_normal0 i, hpts_cap0 0 _, inner_E3]
      simp only [PiLp.sub_apply, mkE3_zero, mkE3_one, mkE3_two, RawRat3.toE3_two, zero_mul, zero_add, sub_zero]
      have hqz : q0R.2.2.toR < 0 := by simpa [RawRat.toR] using RawRat.ltB_sound hq0ZNeg
      exact mul_neg_of_pos_of_neg (hdet2_pos i) hqz
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (isOpen_lt hg_cont continuous_const) 0 hg0
    refine ⟨ε / 2, by positivity, fun s hs0 hs =>
      hb (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs0]; linarith)⟩
  -- (D) Weak Cap 2 half-spaces (all `17 × 67 + 17`) near `s = 0`
  have hcond_cap2 : ∀ (k : Fin cap2.length),
      ∃ s1 > 0, ∀ s, 0 ≤ s → s ≤ s1 →
        let t := cap2[k]
        ∀ h : t.1 < nV ∧ t.2.1 < nV ∧ t.2.2 < nV,
          let n_s := crossR (pts s ⟨t.2.1, h.2.1⟩ - pts s ⟨t.1, h.1⟩)
                            (pts s ⟨t.2.2, h.2.2⟩ - pts s ⟨t.1, h.1⟩)
          inner ℝ n_s (q0R.toE3 - pts s ⟨t.1, h.1⟩) < 0 ∧
          ∀ j : Fin nV, j.val ≠ t.1 → j.val ≠ t.2.1 → j.val ≠ t.2.2 →
            inner ℝ n_s (pts s j - pts s ⟨t.1, h.1⟩) < 0 := by
    intro k
    unfold checkWeak2ConvexIval at hWeak2Conv
    have hk := List.all_eq_true.mp hWeak2Conv cap2[k] (List.getElem_mem k.isLt)
    dsimp only at hk
    split_ifs at hk with hlt
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hk
      set t := cap2[k]
      let nF : ℝ → E3 := fun s =>
        crossR (pts s ⟨t.2.1, hlt.2.1⟩ - pts s ⟨t.1, hlt.1⟩)
               (pts s ⟨t.2.2, hlt.2.2⟩ - pts s ⟨t.1, hlt.1⟩)
      have hnF_cont : Continuous nF :=
        continuous_crossR_2s ((hcont_pt _).sub (hcont_pt _)) ((hcont_pt _).sub (hcont_pt _))
      have hn0_m : Mem3 P (nF 0) (cross3I (sub3I (pts0I ⟨t.2.1, hlt.2.1⟩) (pts0I ⟨t.1, hlt.1⟩))
          (sub3I (pts0I ⟨t.2.2, hlt.2.2⟩) (pts0I ⟨t.1, hlt.1⟩))) :=
        mem3_cross (mem3_sub (hpts_mem0 _) (hpts_mem0 _)) (mem3_sub (hpts_mem0 _) (hpts_mem0 _))
      have hq0_0 : inner ℝ (nF 0) (q0R.toE3 - pts 0 ⟨t.1, hlt.1⟩) < 0 :=
        (mem_dot3I hn0_m (mem3_sub hq0_mem (hpts_mem0 _))).neg_of_hi_neg hk.1
      let gq0 : ℝ → ℝ := fun s => inner ℝ (nF s) (q0R.toE3 - pts s ⟨t.1, hlt.1⟩)
      have hgq0_cont : Continuous gq0 := hnF_cont.inner (continuous_const.sub (hcont_pt _))
      obtain ⟨ε0, hε0, hb0⟩ := Metric.isOpen_iff.mp (isOpen_lt hgq0_cont continuous_const) 0 hq0_0
      have hv_each : ∀ j : Fin nV, j.val ≠ t.1 ∧ j.val ≠ t.2.1 ∧ j.val ≠ t.2.2 →
          ∃ sj > 0, ∀ s, 0 ≤ s → s ≤ sj → inner ℝ (nF s) (pts s j - pts s ⟨t.1, hlt.1⟩) < 0 := by
        intro j ⟨h1, h2, h3⟩
        have hj := hk.2 j (List.mem_finRange j)
        have hbf : (j.val == t.1 || j.val == t.2.1 || j.val == t.2.2) = false := by
          simp [beq_eq_false_iff_ne, h1, h2, h3]
        rw [hbf] at hj; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hj
        have h0 := (mem_dot3I hn0_m (mem3_sub (hpts_mem0 j) (hpts_mem0 _))).neg_of_hi_neg hj
        let gj : ℝ → ℝ := fun s => inner ℝ (nF s) (pts s j - pts s ⟨t.1, hlt.1⟩)
        have hgj_cont : Continuous gj := hnF_cont.inner ((hcont_pt j).sub (hcont_pt _))
        obtain ⟨εj, hεj, hbj⟩ := Metric.isOpen_iff.mp (isOpen_lt hgj_cont continuous_const) 0 h0
        refine ⟨εj / 2, by positivity, fun s hs0 hs =>
          hbj (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs0]; linarith)⟩
      have hne_v : (Finset.univ : Finset (Fin nV)).Nonempty := ⟨⟨0, hnV⟩, Finset.mem_univ _⟩
      let sv_fn : Fin nV → ℝ := fun j =>
        if h : j.val ≠ t.1 ∧ j.val ≠ t.2.1 ∧ j.val ≠ t.2.2 then (hv_each j h).choose else 1
      let sv : ℝ := Finset.univ.inf' hne_v sv_fn
      have hsv_pos : 0 < sv := (Finset.lt_inf'_iff hne_v).mpr fun j _ => by
        dsimp only [sv_fn]
        by_cases h : j.val ≠ t.1 ∧ j.val ≠ t.2.1 ∧ j.val ≠ t.2.2
        · rw [dif_pos h]; exact (hv_each j h).choose_spec.1
        · rw [dif_neg h]; exact one_pos
      refine ⟨min (ε0 / 2) sv, lt_min (by positivity) hsv_pos, fun s hs0 hs _ => ⟨?_, fun j h1 h2 h3 => ?_⟩⟩
      · exact hb0 (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs0]
          have := le_trans hs (min_le_left _ _); linarith)
      · have hle : s ≤ (hv_each j ⟨h1, h2, h3⟩).choose := by
          have hinf := Finset.inf'_le sv_fn (Finset.mem_univ j)
          dsimp only [sv_fn] at hinf; rw [dif_pos ⟨h1, h2, h3⟩] at hinf
          exact le_trans (le_trans hs (min_le_right _ _)) hinf
        exact (hv_each j ⟨h1, h2, h3⟩).choose_spec.2 s hs0 hle
  -- (E) 3-face normal span near `s = 0`
  have hcond_span : ∃ s_sp > 0, ∀ s, 0 ≤ s → s ≤ s_sp →
      ∀ h0 : tSpan0.1 < nV ∧ tSpan0.2.1 < nV ∧ tSpan0.2.2 < nV,
      ∀ h1 : tSpan1.1 < nV ∧ tSpan1.2.1 < nV ∧ tSpan1.2.2 < nV,
      ∀ h2 : tSpan2.1 < nV ∧ tSpan2.2.1 < nV ∧ tSpan2.2.2 < nV,
        inner ℝ (crossR
          (crossR (pts s ⟨tSpan0.2.1, h0.2.1⟩ - pts s ⟨tSpan0.1, h0.1⟩)
                  (pts s ⟨tSpan0.2.2, h0.2.2⟩ - pts s ⟨tSpan0.1, h0.1⟩))
          (crossR (pts s ⟨tSpan1.2.1, h1.2.1⟩ - pts s ⟨tSpan1.1, h1.1⟩)
                  (pts s ⟨tSpan1.2.2, h1.2.2⟩ - pts s ⟨tSpan1.1, h1.1⟩)))
          (crossR (pts s ⟨tSpan2.2.1, h2.2.1⟩ - pts s ⟨tSpan2.1, h2.1⟩)
                  (pts s ⟨tSpan2.2.2, h2.2.2⟩ - pts s ⟨tSpan2.1, h2.1⟩)) ≠ 0 := by
    unfold checkThreeNormalsSpanIval at hSpan3
    dsimp only at hSpan3
    split_ifs at hSpan3 with hlt
    · have hne0 : inner ℝ (crossR
          (crossR (pts 0 ⟨tSpan0.2.1, hlt.2.1⟩ - pts 0 ⟨tSpan0.1, hlt.1⟩)
                  (pts 0 ⟨tSpan0.2.2, hlt.2.2.1⟩ - pts 0 ⟨tSpan0.1, hlt.1⟩))
          (crossR (pts 0 ⟨tSpan1.2.1, hlt.2.2.2.2.1⟩ - pts 0 ⟨tSpan1.1, hlt.2.2.2.1⟩)
                  (pts 0 ⟨tSpan1.2.2, hlt.2.2.2.2.2.1⟩ - pts 0 ⟨tSpan1.1, hlt.2.2.2.1⟩)))
          (crossR (pts 0 ⟨tSpan2.2.1, hlt.2.2.2.2.2.2.2.1⟩ - pts 0 ⟨tSpan2.1, hlt.2.2.2.2.2.2.1⟩)
                  (pts 0 ⟨tSpan2.2.2, hlt.2.2.2.2.2.2.2.2⟩ - pts 0 ⟨tSpan2.1, hlt.2.2.2.2.2.2.1⟩)) ≠ 0 := by
        have hm := mem_dot3I
          (mem3_cross
            (mem3_cross (mem3_sub (hpts_mem0 ⟨tSpan0.2.1, hlt.2.1⟩) (hpts_mem0 ⟨tSpan0.1, hlt.1⟩))
                        (mem3_sub (hpts_mem0 ⟨tSpan0.2.2, hlt.2.2.1⟩) (hpts_mem0 ⟨tSpan0.1, hlt.1⟩)))
            (mem3_cross (mem3_sub (hpts_mem0 ⟨tSpan1.2.1, hlt.2.2.2.2.1⟩) (hpts_mem0 ⟨tSpan1.1, hlt.2.2.2.1⟩))
                        (mem3_sub (hpts_mem0 ⟨tSpan1.2.2, hlt.2.2.2.2.2.1⟩) (hpts_mem0 ⟨tSpan1.1, hlt.2.2.2.1⟩))))
          (mem3_cross (mem3_sub (hpts_mem0 ⟨tSpan2.2.1, hlt.2.2.2.2.2.2.2.1⟩) (hpts_mem0 ⟨tSpan2.1, hlt.2.2.2.2.2.2.1⟩))
                      (mem3_sub (hpts_mem0 ⟨tSpan2.2.2, hlt.2.2.2.2.2.2.2.2⟩) (hpts_mem0 ⟨tSpan2.1, hlt.2.2.2.2.2.2.1⟩)))
        rcases of_decide_eq_true hSpan3 with hneg | hpos
        · exact (hm.neg_of_hi_neg hneg).ne
        · exact (hm.pos_of_lo_pos hpos).ne'
      let g : ℝ → ℝ := fun s => inner ℝ (crossR
          (crossR (pts s ⟨tSpan0.2.1, hlt.2.1⟩ - pts s ⟨tSpan0.1, hlt.1⟩)
                  (pts s ⟨tSpan0.2.2, hlt.2.2.1⟩ - pts s ⟨tSpan0.1, hlt.1⟩))
          (crossR (pts s ⟨tSpan1.2.1, hlt.2.2.2.2.1⟩ - pts s ⟨tSpan1.1, hlt.2.2.2.1⟩)
                  (pts s ⟨tSpan1.2.2, hlt.2.2.2.2.2.1⟩ - pts s ⟨tSpan1.1, hlt.2.2.2.1⟩)))
          (crossR (pts s ⟨tSpan2.2.1, hlt.2.2.2.2.2.2.2.1⟩ - pts s ⟨tSpan2.1, hlt.2.2.2.2.2.2.1⟩)
                  (pts s ⟨tSpan2.2.2, hlt.2.2.2.2.2.2.2.2⟩ - pts s ⟨tSpan2.1, hlt.2.2.2.2.2.2.1⟩))
      have hg_cont : Continuous g :=
        (continuous_crossR_2s
          (continuous_crossR_2s ((hcont_pt _).sub (hcont_pt _)) ((hcont_pt _).sub (hcont_pt _)))
          (continuous_crossR_2s ((hcont_pt _).sub (hcont_pt _)) ((hcont_pt _).sub (hcont_pt _)))).inner
          (continuous_crossR_2s ((hcont_pt _).sub (hcont_pt _)) ((hcont_pt _).sub (hcont_pt _)))
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (isOpen_ne_fun hg_cont continuous_const) 0 hne0
      refine ⟨ε / 2, by positivity, fun s hs0 hs _ _ _ =>
        hb (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs0]; linarith)⟩
  -- Step 4: Combine ALL positive thresholds as OPAQUE existentials (prevents `whnf` from unfolding `Classical.choose`!)
  obtain ⟨s_s, hs_s_pos, hcap0_no⟩ := hCap0NoNet
  obtain ⟨s_w, hs_w_pos, hweak2_no⟩ := hWeak2NoNet
  obtain ⟨s_sp, hs_sp_pos, hsp_ok⟩ := hcond_span
  have hex_dst : ∃ s_dst > 0, ∀ u v : Fin nV, u ≠ v → ∀ s, 0 ≤ s → s ≤ s_dst → pts s u ≠ pts s v := by
    have hne_vv : (Finset.univ : Finset (Fin nV × Fin nV)).Nonempty := ⟨(⟨0, hnV⟩, ⟨0, hnV⟩), Finset.mem_univ _⟩
    let f : Fin nV × Fin nV → ℝ := fun p => if h : p.1 ≠ p.2 then (hcond_dist p.1 p.2 h).choose else 1
    refine ⟨Finset.univ.inf' hne_vv f, (Finset.lt_inf'_iff hne_vv).mpr fun p _ => ?_, fun u v hne s hs0 hs => ?_⟩
    · dsimp only [f]; by_cases h : p.1 ≠ p.2; rw [dif_pos h]; exact (hcond_dist p.1 p.2 h).choose_spec.1; rw [dif_neg h]; exact one_pos
    · have hle : Finset.univ.inf' hne_vv f ≤ (hcond_dist u v hne).choose := by
        have h1 := Finset.inf'_le f (Finset.mem_univ (u, v)); dsimp only [f] at h1; rwa [dif_pos hne] at h1
      exact (hcond_dist u v hne).choose_spec.2 s hs0 (le_trans hs hle)
  obtain ⟨s_dst, hs_dst_pos, hdst_ok⟩ := hex_dst
  have hex_q0 : ∃ s_q0 > 0, ∀ i : C0.FaceIdx, ∀ s, 0 ≤ s → s ≤ s_q0 →
      inner ℝ (crossR (pts s (vmap0 C0.faces[i].2.1) - pts s (vmap0 C0.faces[i].1))
                       (pts s (vmap0 C0.faces[i].2.2) - pts s (vmap0 C0.faces[i].1)))
              (q0R.toE3 - pts s (vmap0 C0.faces[i].1)) < 0 := by
    have hne_f0 : (Finset.univ : Finset C0.FaceIdx).Nonempty := ⟨⟨0, C0.faces_nonempty⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.inf' hne_f0 (fun i => (hcond_cap0_q0 i).choose),
      (Finset.lt_inf'_iff hne_f0).mpr fun i _ => (hcond_cap0_q0 i).choose_spec.1,
      fun i s hs0 hs => (hcond_cap0_q0 i).choose_spec.2 s hs0
        (le_trans hs (Finset.inf'_le (fun i => (hcond_cap0_q0 i).choose) (Finset.mem_univ i)))⟩
  obtain ⟨s_q0, hs_q0_pos, hq0_cap0_ok⟩ := hex_q0
  have hex_cr : ∃ s_cr > 0, ∀ (i : C0.FaceIdx) (j : Fin nV), (¬ ∃ v : Fin C0.n, vmap0 v = j) →
      ∀ s, 0 ≤ s → s ≤ s_cr →
        inner ℝ (crossR (pts s (vmap0 C0.faces[i].2.1) - pts s (vmap0 C0.faces[i].1))
                         (pts s (vmap0 C0.faces[i].2.2) - pts s (vmap0 C0.faces[i].1)))
                (pts s j - pts s (vmap0 C0.faces[i].1)) < 0 := by
    have hne_fv : (Finset.univ : Finset (C0.FaceIdx × Fin nV)).Nonempty :=
      ⟨(⟨0, C0.faces_nonempty⟩, ⟨0, hnV⟩), Finset.mem_univ _⟩
    let f : C0.FaceIdx × Fin nV → ℝ := fun p =>
      if h : ¬ ∃ v : Fin C0.n, vmap0 v = p.2 then (hcond_cap0_cross p.1 p.2 h).choose else 1
    refine ⟨Finset.univ.inf' hne_fv f, (Finset.lt_inf'_iff hne_fv).mpr fun p _ => ?_, fun i j hj s hs0 hs => ?_⟩
    · dsimp only [f]; by_cases h : ¬ ∃ v : Fin C0.n, vmap0 v = p.2
      · rw [dif_pos h]; exact (hcond_cap0_cross p.1 p.2 h).choose_spec.1
      · rw [dif_neg h]; exact one_pos
    · have hle : Finset.univ.inf' hne_fv f ≤ (hcond_cap0_cross i j hj).choose := by
        have h1 := Finset.inf'_le f (Finset.mem_univ (i, j)); dsimp only [f] at h1; rwa [dif_pos hj] at h1
      exact (hcond_cap0_cross i j hj).choose_spec.2 s hs0 (le_trans hs hle)
  obtain ⟨s_cr, hs_cr_pos, hcr_ok⟩ := hex_cr
  have hex_c2 : ∃ s_c2 > 0, ∀ (k : Fin cap2.length) (s : ℝ), 0 ≤ s → s ≤ s_c2 →
      let t := cap2[k]
      ∀ h : t.1 < nV ∧ t.2.1 < nV ∧ t.2.2 < nV,
        let n_s := crossR (pts s ⟨t.2.1, h.2.1⟩ - pts s ⟨t.1, h.1⟩)
                          (pts s ⟨t.2.2, h.2.2⟩ - pts s ⟨t.1, h.1⟩)
        inner ℝ n_s (q0R.toE3 - pts s ⟨t.1, h.1⟩) < 0 ∧
        ∀ j : Fin nV, j.val ≠ t.1 → j.val ≠ t.2.1 → j.val ≠ t.2.2 →
          inner ℝ n_s (pts s j - pts s ⟨t.1, h.1⟩) < 0 := by
    have hcap2_pos : 0 < cap2.length := by
      cases h : cap2 with | nil => simp [h] at hcap2_ne | cons _ _ => simp
    have hne_f2 : (Finset.univ : Finset (Fin cap2.length)).Nonempty := ⟨⟨0, hcap2_pos⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.inf' hne_f2 (fun k => (hcond_cap2 k).choose),
      (Finset.lt_inf'_iff hne_f2).mpr fun k _ => (hcond_cap2 k).choose_spec.1,
      fun k s hs0 hs => (hcond_cap2 k).choose_spec.2 s hs0
        (le_trans hs (Finset.inf'_le (fun k => (hcond_cap2 k).choose) (Finset.mem_univ k)))⟩
  obtain ⟨s_c2, hs_c2_pos, hc2_ok⟩ := hex_c2
  set s_bound := min s_s (min s_w (min s_sp (min s_dst (min s_q0 (min s_cr s_c2)))))
  have hs_bound_pos : 0 < s_bound :=
    lt_min hs_s_pos (lt_min hs_w_pos (lt_min hs_sp_pos (lt_min hs_dst_pos (lt_min hs_q0_pos (lt_min hs_cr_pos hs_c2_pos)))))
  obtain ⟨sq, hsq_pos, hsq_lt⟩ := exists_rat_btwn hs_bound_pos
  set s : ℝ := (sq : ℝ)
  have hs_pos : 0 < s := hsq_pos
  have hs_nn : 0 ≤ s := hs_pos.le
  have hs_le_s : s ≤ s_s := le_trans hsq_lt.le (min_le_left _ _)
  have hs_le_w : s ≤ s_w := le_trans hsq_lt.le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hs_le_sp : s ≤ s_sp := le_trans hsq_lt.le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hs_le_dst : s ≤ s_dst := le_trans hsq_lt.le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hs_le_q0 : s ≤ s_q0 := le_trans hsq_lt.le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))
  have hs_le_cr : s ≤ s_cr := le_trans hsq_lt.le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))
  have hs_le_c2 : s ≤ s_c2 := le_trans hsq_lt.le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))))
  -- Step 5: Build exact rational `IntMesh M` at rational `sq`!
  have hrat_e3 : ∀ c : Fin 3, ∃ q : ℚ, e3 c = (q : ℝ) := fun c => by
    fin_cases c
    · exact ⟨0, by simp [e3]⟩
    · exact ⟨0, by simp [e3]⟩
    · exact ⟨1, by simp [e3]⟩
  have hrat_ht_e3 : ∀ c : Fin 3, ∃ q : ℚ, halfTurnLin uR.toE3 e3 c = (q : ℝ) := by
    have h := halfTurnE3_rational (m := 0) (u := uR.toE3) (x := e3)
      (fun c => ⟨0, by simp⟩) (RawRat3.toE3_rat uR) hrat_e3
    intro c; obtain ⟨q, hq⟩ := h c
    exact ⟨q, by simpa [halfTurnE3] using hq⟩
  have hrat_pts : ∀ j : Fin nV, ∀ c : Fin 3, ∃ q : ℚ, pts s j c = (q : ℝ) := by
    intro j c
    obtain ⟨q0c, hq0c⟩ := RawRat3.toE3_rat (pts0R j) c
    obtain ⟨qe3, hqe3⟩ := hrat_e3 c
    obtain ⟨qht, hqht⟩ := hrat_ht_e3 c
    refine ⟨q0c + sq * (cap0Z j).toQ * qe3 + sq * (cap0Z (rhoPerm j)).toQ * qht, ?_⟩
    dsimp only [pts]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq0c, hqe3, hqht,
      ← RawRat.toQ_cast (cap0Z j), ← RawRat.toQ_cast (cap0Z (rhoPerm j))]
    push_cast; ring
  obtain ⟨M, hM_len, hM_q0, hM_tris, hM_pt⟩ :=
    exists_intMesh_of_rat_pts_q0 (pts s) q0R.toE3 hrat_pts (RawRat3.toE3_rat q0R) tris
  have hM_pt_eq : ∀ idx : ℕ, (h : idx < nV) → M.pt idx = pts s ⟨idx, h⟩ := fun idx h => hM_pt ⟨idx, h⟩
  -- Verify `M.checkVertsDistinct`
  have hpts_inj : Function.Injective (pts s) := fun u v huv => by
    by_contra hne; exact hdst_ok u v hne s hs_nn hs_le_dst huv
  have hM_verts_nodup : M.verts.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    apply Fin.ext; dsimp only at hab ⊢
    have hpt_eq : M.pt a = M.pt b := by
      unfold IntMesh.pt IntMesh.ptZ
      rw [list_getD_eq_getElem _ _ ha, list_getD_eq_getElem _ _ hb, hab]
    have ha' : a < nV := by omega
    have hb' : b < nV := by omega
    rw [hM_pt ⟨a, ha'⟩, hM_pt ⟨b, hb'⟩] at hpt_eq
    exact congrArg Fin.val (hpts_inj hpt_eq)
  have hM_dist : M.checkVertsDistinct = true := isStrictlySorted_msort_vec3Z_of_nodup M.verts hM_verts_nodup
  have hM_tval : M.checkTrisValid = true := by unfold IntMesh.checkTrisValid; rw [hM_len, hM_tris]; exact hTrisValid
  have hM_mani : M.checkClosedManifold = true := by unfold IntMesh.checkClosedManifold; rw [hM_tris]; exact hClosed
  have hM_mdeg3 : checkMinDegree M.verts.length M.tris 3 = true := by
    rw [hM_len, hM_tris]; unfold checkMinDegree at hMinDeg ⊢
    have hmono : ∀ (rem cur : ℕ) (l : List ℕ),
        checkSortedRunsGE d cur rem l = true → checkSortedRunsGE 3 cur rem l = true := by
      intro rem; induction rem with
      | zero => intro _ _ _; rfl
      | succ rem ih =>
        intro cur l hl; unfold checkSortedRunsGE at hl ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hl ⊢
        exact ⟨by omega, ih (cur + 1) _ hl.2⟩
    exact hmono _ _ _ hMinDeg
  -- Symmetry of `M.realNormal` under `mapTriFin rhoPerm`!
  have hM_normal_rho : ∀ t : ℕ × ℕ × ℕ, t.1 < nV → t.2.1 < nV → t.2.2 < nV →
      M.realNormal (mapTriFin rhoPerm t) = halfTurnLin uR.toE3 (M.realNormal t) := by
    intro t h1 h2 h3
    unfold IntMesh.realNormal mapTriFin
    simp only [h1, h2, h3, and_self, ↓reduceDIte]
    rw [hM_pt_eq _ (rhoPerm ⟨t.1, h1⟩).isLt, hM_pt_eq _ (rhoPerm ⟨t.2.1, h2⟩).isLt,
      hM_pt_eq _ (rhoPerm ⟨t.2.2, h3⟩).isLt, hM_pt_eq _ h1, hM_pt_eq _ h2, hM_pt_eq _ h3,
      ← hiso_pts, ← hiso_pts, ← hiso_pts]
    change crossR (halfTurnE3 _ _ _ - halfTurnE3 _ _ _) (halfTurnE3 _ _ _ - halfTurnE3 _ _ _) = _
    rw [halfTurnE3_sub, halfTurnE3_sub, halfTurnLin_crossR hu_ne]
  -- Helper: any half-space `< 0` on `t` transfers to `mapTriFin rhoPerm t`!
  have hM_halfspace_rho : ∀ (t : ℕ × ℕ × ℕ) (h1 : t.1 < nV) (h2 : t.2.1 < nV) (h3 : t.2.2 < nV) (x : E3),
      inner ℝ (M.realNormal t) (iso x - M.pt t.1) < 0 →
      inner ℝ (M.realNormal (mapTriFin rhoPerm t)) (x - M.pt (mapTriFin rhoPerm t).1) < 0 := by
    intro t h1 h2 h3 x hx
    rw [hM_normal_rho t h1 h2 h3]
    have hpt1 : M.pt (mapTriFin rhoPerm t).1 = iso (M.pt t.1) := by
      unfold mapTriFin; simp only [h1, h2, h3, and_self, ↓reduceDIte]
      rw [hM_pt_eq _ (rhoPerm ⟨t.1, h1⟩).isLt, hM_pt_eq _ h1, hiso_pts]
    rw [hpt1]
    have hx_sub : x - iso (M.pt t.1) = halfTurnLin uR.toE3 (iso x - M.pt t.1) :=
      calc x - iso (M.pt t.1)
          = halfTurnE3 mR.toE3 uR.toE3 (iso x) - halfTurnE3 mR.toE3 uR.toE3 (M.pt t.1) := by
              rw [show halfTurnE3 mR.toE3 uR.toE3 (iso x) = x from halfTurnE3_involutive hu_ne mR.toE3 x]; rfl
        _ = halfTurnLin uR.toE3 (iso x - M.pt t.1) := halfTurnE3_sub mR.toE3 uR.toE3 (iso x) (M.pt t.1)
    rw [hx_sub, halfTurnLin_inner hu_ne]
    exact hx
  -- Verify `M.checkQ0Inside`
  have hcap0_q0_ok : ∀ t ∈ cap0, inner ℝ (M.realNormal t) (q0R.toE3 - M.pt t.1) < 0 := by
    intro t ht
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
    unfold IntMesh.realNormal mapCapFaceFin
    rw [hM_pt_eq _ (vmap0 _).isLt, hM_pt_eq _ (vmap0 _).isLt, hM_pt_eq _ (vmap0 _).isLt]
    exact hq0_cap0_ok ⟨i, hi⟩ s hs_nn hs_le_q0
  have hcap2_q0_ok : ∀ t ∈ cap2, inner ℝ (M.realNormal t) (q0R.toE3 - M.pt t.1) < 0 := by
    intro t ht
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
    have hvt := hvalid_tri cap2[k] (by rw [htris_eq]; simp [List.getElem_mem hk])
    unfold IntMesh.realNormal
    rw [hM_pt_eq _ hvt.1, hM_pt_eq _ hvt.2.1, hM_pt_eq _ hvt.2.2.1]
    exact (hc2_ok ⟨k, hk⟩ s hs_nn hs_le_c2 ⟨hvt.1, hvt.2.1, hvt.2.2.1⟩).1
  have hM_q0_in : M.checkQ0Inside = true := by
    unfold IntMesh.checkQ0Inside; rw [List.all_eq_true]; intro t ht
    simp only [BitTree.getD_ofList, decide_eq_true_eq]
    change dotZ (M.faceNormal t) (subZ M.q0 (M.ptZ t.1)) < 0
    rw [← M.inner_realNormal_lt_iff t M.q0]; unfold IntMesh.realOffset
    rw [hM_q0, ← sub_lt_zero, ← inner_sub_right]
    rw [hM_tris, htris_eq] at ht
    simp only [List.mem_append] at ht
    rcases ht with ((h0 | h1) | h2) | h3
    · exact hcap0_q0_ok t h0
    · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp h1
      have hvt := hvalid_tri t0 (by rw [htris_eq]; simp [ht0])
      exact hM_halfspace_rho t0 hvt.1 hvt.2.1 hvt.2.2.1 q0R.toE3 (by rw [hq0_fix]; exact hcap0_q0_ok t0 ht0)
    · exact hcap2_q0_ok t h2
    · obtain ⟨t2, ht2, rfl⟩ := List.mem_map.mp h3
      have hvt := hvalid_tri t2 (by rw [htris_eq]; simp [ht2])
      exact hM_halfspace_rho t2 hvt.1 hvt.2.1 hvt.2.2.1 q0R.toE3 (by rw [hq0_fix]; exact hcap2_q0_ok t2 ht2)
  -- Verify `M.checkNormalsSpan3`
  have hM_span : M.checkNormalsSpan3 = true := by
    apply checkNormalsSpan3_of_three_2s M hM_q0_in tSpan0 tSpan1 tSpan2
      (hM_tris ▸ htSpan0) (hM_tris ▸ htSpan1) (hM_tris ▸ htSpan2)
    have hv0 := hvalid_tri tSpan0 htSpan0
    have hv1 := hvalid_tri tSpan1 htSpan1
    have hv2 := hvalid_tri tSpan2 htSpan2
    unfold IntMesh.realNormal
    rw [hM_pt_eq _ hv0.1, hM_pt_eq _ hv0.2.1, hM_pt_eq _ hv0.2.2.1,
      hM_pt_eq _ hv1.1, hM_pt_eq _ hv1.2.1, hM_pt_eq _ hv1.2.2.1,
      hM_pt_eq _ hv2.1, hM_pt_eq _ hv2.2.1, hM_pt_eq _ hv2.2.2.1]
    exact hsp_ok s hs_nn hs_le_sp ⟨hv0.1, hv0.2.1, hv0.2.2.1⟩ ⟨hv1.1, hv1.2.1, hv1.2.2.1⟩ ⟨hv2.1, hv2.2.1, hv2.2.2.1⟩
  have hM_struct : M.checkStructure = true := by
    unfold IntMesh.checkStructure
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨by omega, hM_dist⟩, hM_tval⟩, hM_q0_in⟩, hM_mani⟩, hM_mdeg3⟩, hM_span⟩
  -- Verify `hM_conv` (all 136 faces × 70 vertices)!
  have hcap0_conv_ok : ∀ t ∈ cap0, ∀ j : Fin nV,
      j.val ≠ t.1 → j.val ≠ t.2.1 → j.val ≠ t.2.2 →
      inner ℝ (M.realNormal t) (pts s j - M.pt t.1) < 0 := by
    intro t ht j hj1 hj2 hj3
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
    unfold IntMesh.realNormal mapCapFaceFin at hj1 hj2 hj3 ⊢
    rw [hM_pt_eq _ (vmap0 _).isLt, hM_pt_eq _ (vmap0 _).isLt, hM_pt_eq _ (vmap0 _).isLt]
    by_cases hmem0 : ∃ q : Fin C0.n, vmap0 q = j
    · obtain ⟨q, rfl⟩ := hmem0
      have hq1 : q ≠ C0.faces[i].1 := fun h => hj1 (congrArg Fin.val (congrArg vmap0 h))
      have hq2 : q ≠ C0.faces[i].2.1 := fun h => hj2 (congrArg Fin.val (congrArg vmap0 h))
      have hq3 : q ≠ C0.faces[i].2.2 := fun h => hj3 (congrArg Fin.val (congrArg vmap0 h))
      exact hcap0_intra s hs_pos ⟨i, hi⟩ q hq1 hq2 hq3
    · exact hcr_ok ⟨i, hi⟩ j hmem0 s hs_nn hs_le_cr
  have hcap2_conv_ok : ∀ t ∈ cap2, ∀ j : Fin nV,
      j.val ≠ t.1 → j.val ≠ t.2.1 → j.val ≠ t.2.2 →
      inner ℝ (M.realNormal t) (pts s j - M.pt t.1) < 0 := by
    intro t ht j hj1 hj2 hj3
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
    have hvt := hvalid_tri cap2[k] (by rw [htris_eq]; simp [List.getElem_mem hk])
    unfold IntMesh.realNormal
    rw [hM_pt_eq _ hvt.1, hM_pt_eq _ hvt.2.1, hM_pt_eq _ hvt.2.2.1]
    exact (hc2_ok ⟨k, hk⟩ s hs_nn hs_le_c2 ⟨hvt.1, hvt.2.1, hvt.2.2.1⟩).2 j hj1 hj2 hj3
  have hM_conv : ∀ t ∈ M.tris,
      checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true := by
    intro t ht
    unfold checkFaceConvexAt; rw [List.all_eq_true]; intro p hp
    obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hp
    have hj_nV : j < nV := by omega
    have hptZ_j : M.verts[j]'hj_lt = M.ptZ j := by unfold IntMesh.ptZ; rw [list_getD_eq_getElem _ _ hj_lt]
    rw [hptZ_j]
    by_cases hmem_t : M.ptZ j = M.ptZ t.1 ∨ M.ptZ j = M.ptZ t.2.1 ∨ M.ptZ j = M.ptZ t.2.2
    · simp only [Bool.or_eq_true, beq_iff_eq]
      rcases hmem_t with h1 | h2 | h3
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inl (Or.inl (Or.inr h2))
      · exact Or.inl (Or.inr h3)
    · push Not at hmem_t
      simp only [Bool.or_eq_true, decide_eq_true_eq]; right
      change dotZ (M.faceNormal t) (subZ (M.ptZ j) (M.ptZ t.1)) < 0
      rw [← M.inner_realNormal_lt_iff t (M.ptZ j)]
      change inner ℝ (M.realNormal t) (M.pt j) < inner ℝ (M.realNormal t) (M.pt t.1)
      rw [← sub_lt_zero, ← inner_sub_right, hM_pt_eq j hj_nV]
      have hj_ne1 : j ≠ t.1 := fun h => hmem_t.1 (congrArg M.ptZ h)
      have hj_ne2 : j ≠ t.2.1 := fun h => hmem_t.2.1 (congrArg M.ptZ h)
      have hj_ne3 : j ≠ t.2.2 := fun h => hmem_t.2.2 (congrArg M.ptZ h)
      rw [hM_tris, htris_eq] at ht; simp only [List.mem_append] at ht
      rcases ht with ((h0 | h1) | h2) | h3
      · exact hcap0_conv_ok t h0 ⟨j, hj_nV⟩ hj_ne1 hj_ne2 hj_ne3
      · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp h1
        have hvt := hvalid_tri t0 (by rw [htris_eq]; simp [ht0])
        apply hM_halfspace_rho t0 hvt.1 hvt.2.1 hvt.2.2.1 (pts s ⟨j, hj_nV⟩)
        rw [hiso_pts]
        have hne_r : ∀ (a : ℕ) (ha : a < nV), j ≠ (rhoPerm ⟨a, ha⟩).val → (rhoPerm ⟨j, hj_nV⟩).val ≠ a := by
          intro a ha hne heq; apply hne
          have h := congrArg rhoPerm (Fin.ext heq : rhoPerm ⟨j, hj_nV⟩ = ⟨a, ha⟩)
          rw [hrho_inv] at h; exact congrArg Fin.val h
        unfold mapTriFin at hj_ne1 hj_ne2 hj_ne3
        simp only [hvt.1, hvt.2.1, hvt.2.2.1, and_self, ↓reduceDIte] at hj_ne1 hj_ne2 hj_ne3
        exact hcap0_conv_ok t0 ht0 (rhoPerm ⟨j, hj_nV⟩)
          (hne_r _ hvt.1 hj_ne1) (hne_r _ hvt.2.1 hj_ne2) (hne_r _ hvt.2.2.1 hj_ne3)
      · exact hcap2_conv_ok t h2 ⟨j, hj_nV⟩ hj_ne1 hj_ne2 hj_ne3
      · obtain ⟨t2, ht2, rfl⟩ := List.mem_map.mp h3
        have hvt := hvalid_tri t2 (by rw [htris_eq]; simp [ht2])
        apply hM_halfspace_rho t2 hvt.1 hvt.2.1 hvt.2.2.1 (pts s ⟨j, hj_nV⟩)
        rw [hiso_pts]
        have hne_r : ∀ (a : ℕ) (ha : a < nV), j ≠ (rhoPerm ⟨a, ha⟩).val → (rhoPerm ⟨j, hj_nV⟩).val ≠ a := by
          intro a ha hne heq; apply hne
          have h := congrArg rhoPerm (Fin.ext heq : rhoPerm ⟨j, hj_nV⟩ = ⟨a, ha⟩)
          rw [hrho_inv] at h; exact congrArg Fin.val h
        unfold mapTriFin at hj_ne1 hj_ne2 hj_ne3
        simp only [hvt.1, hvt.2.1, hvt.2.2.1, and_self, ↓reduceDIte] at hj_ne1 hj_ne2 hj_ne3
        exact hcap2_conv_ok t2 ht2 (rhoPerm ⟨j, hj_nV⟩)
          (hne_r _ hvt.1 hj_ne1) (hne_r _ hvt.2.1 hj_ne2) (hne_r _ hvt.2.2.1 hj_ne3)
  -- Step 6: Assemble final theorem using `two_strong_two_weak_exists_connected` + `pullbackDev`!
  refine ⟨M.vertSet, ?_, M.isRationalPolytope_vertSet,
    M.isTriangulatedPolytope_of_checks hM_struct hM_conv, ?_,
    M.minVertexDegreeGE_of_check d hM_struct hM_conv (by rw [hM_len, hM_tris]; exact hMinDeg), ?_⟩
  · rw [M.vertSet_card_of_distinct hM_dist, hM_len]
  · rw [M.faces_card_of_checks hM_struct hM_conv, hM_tris]
  · refine ⟨M.exists_connected_development_faces_of_checks dualTree hM_struct hM_conv
      (by rw [hM_tris]; exact hDualTree), fun φ ⟨hdev, hconn, hno⟩ => ?_⟩
    have hfaces_eq : faces M.vertSet = (M.tris.map M.triFinset).toFinset :=
      M.faces_eq_faceFinsets_of_checks hM_struct hM_conv
    let Cf : Fin 4 → Finset (Finset E3) := fun k => ((caps k).map M.triFinset).toFinset
    have hcaps0 : caps 0 = cap0 := rfl
    have hcaps1 : caps 1 = cap1 := rfl
    have hcaps2 : caps 2 = cap2 := rfl
    have hcaps3 : caps 3 = cap3 := rfl
    have hcaps_mem : ∀ (k : Fin 4) (t : ℕ × ℕ × ℕ), t ∈ caps k → t ∈ tris := by
      intro k t ht; rw [htris_eq]; simp only [List.mem_append]
      fin_cases k
      · exact Or.inl (Or.inl (Or.inl ht))
      · exact Or.inl (Or.inl (Or.inr ht))
      · exact Or.inl (Or.inr ht)
      · exact Or.inr ht
    have hpart_F : faces M.vertSet = Finset.univ.biUnion Cf := by
      rw [hfaces_eq, hM_tris, htris_eq, List.map_append, List.map_append, List.map_append,
        List.toFinset_append, List.toFinset_append, List.toFinset_append]
      ext A
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Cf]
      constructor
      · rintro (((h0 | h1) | h2) | h3)
        · exact ⟨0, h0⟩
        · exact ⟨1, h1⟩
        · exact ⟨2, h2⟩
        · exact ⟨3, h3⟩
      · rintro ⟨k, hk⟩
        fin_cases k
        · exact Or.inl (Or.inl (Or.inl hk))
        · exact Or.inl (Or.inl (Or.inr hk))
        · exact Or.inl (Or.inr hk)
        · exact Or.inr hk
    have hall_nd : ((cap0 ++ cap1 ++ cap2 ++ cap3).map sortTri).Nodup :=
      (msort_perm leTriNat _).nodup_iff.mp (checkStrictlySortedTris_nodup_2s _ hallSorted)
    have hdisj_C : ∀ i j : Fin 4, i ≠ j → Disjoint (Cf i) (Cf j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro A hAi hAj
      obtain ⟨t1, ht1, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hAi)
      obtain ⟨t2, ht2, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hAj)
      have hv1 := hvalid_tri t1 (hcaps_mem i t1 ht1)
      have hv2 := hvalid_tri t2 (hcaps_mem j t2 ht2)
      have hs_eq : sortTri t1 = sortTri t2 :=
        sortTri_eq_of_triFinset_eq_2s M hM_verts_nodup
          ⟨by omega, by omega, by omega, hv1.2.2.2⟩ ⟨by omega, by omega, by omega, hv2.2.2.2⟩ heq.symm
      have hnd4 : ((caps 0).map sortTri ++ (caps 1).map sortTri ++
          (caps 2).map sortTri ++ (caps 3).map sortTri).Nodup := by
        rw [hcaps0, hcaps1, hcaps2, hcaps3]
        simpa only [List.map_append] using hall_nd
      exact disjoint_append4_nodup_2s (fun k => (caps k).map sortTri) hnd4 hij
        (List.mem_map_of_mem ht1) (hs_eq ▸ List.mem_map_of_mem ht2)
    have hne_C : ∀ i : Fin 4, (Cf i).Nonempty := by
      intro i
      have h0 : ∃ t, t ∈ cap0 := by
        cases h : C0.faces with
        | nil => simp [h] at hcap0_ne
        | cons hd _ => exact ⟨mapCapFaceFin vmap0 hd, by simp [cap0, h]⟩
      have h2 : ∃ t, t ∈ cap2 := by
        cases h : cap2 with | nil => simp [h] at hcap2_ne | cons hd _ => exact ⟨hd, by simp⟩
      have hne_l : ∃ t, t ∈ caps i := by
        fin_cases i
        · exact h0
        · obtain ⟨t, ht⟩ := h0; exact ⟨mapTriFin rhoPerm t, List.mem_map_of_mem ht⟩
        · exact h2
        · obtain ⟨t, ht⟩ := h2; exact ⟨mapTriFin rhoPerm t, List.mem_map_of_mem ht⟩
      obtain ⟨t, ht⟩ := hne_l
      exact ⟨M.triFinset t, List.mem_toFinset.mpr (List.mem_map_of_mem ht)⟩
    have hedge_C : ∀ i j : Fin 4, i < j →
        ∃ A B : Finset E3, ∀ a ∈ Cf i, ∀ b ∈ Cf j, Hinged φ a b → a = A ∧ b = B := by
      intro i j hij
      have hat := List.all_eq_true.mp (List.all_eq_true.mp hatMost1 i (List.mem_finRange i)) j (List.mem_finRange j)
      have hlt : i.val < j.val := hij
      simp only [hlt, ↓reduceIte] at hat
      unfold checkAtMostOneSharedEdgePair at hat
      set pairs := (caps i).flatMap fun t1 => ((caps j).filter fun t2 => sharesEdgeIdx t1 t2).map fun t2 => (t1, t2)
      have hlen : pairs.length ≤ 1 := of_decide_eq_true hat
      cases hp : pairs with
      | nil =>
        refine ⟨∅, ∅, fun a ha b hb hhing => ?_⟩
        obtain ⟨t1, ht1, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
        obtain ⟨t2, ht2, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
        have hv1 := hvalid_tri t1 (hcaps_mem i t1 ht1)
        have hv2 := hvalid_tri t2 (hcaps_mem j t2 ht2)
        have hsh := sharesEdgeIdx_of_hinged_2s M hM_verts_nodup
          ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ hhing
        have hmem : (t1, t2) ∈ pairs := List.mem_flatMap.mpr
          ⟨t1, ht1, List.mem_map.mpr ⟨t2, List.mem_filter.mpr ⟨ht2, hsh⟩, rfl⟩⟩
        rw [hp] at hmem; cases hmem
      | cons hd tl =>
        cases tl with
        | cons _ _ => rw [hp] at hlen; simp at hlen
        | nil =>
          refine ⟨M.triFinset hd.1, M.triFinset hd.2, fun a ha b hb hhing => ?_⟩
          obtain ⟨t1, ht1, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
          obtain ⟨t2, ht2, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
          have hv1 := hvalid_tri t1 (hcaps_mem i t1 ht1)
          have hv2 := hvalid_tri t2 (hcaps_mem j t2 ht2)
          have hsh := sharesEdgeIdx_of_hinged_2s M hM_verts_nodup
            ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ hhing
          have hmem : (t1, t2) ∈ pairs := List.mem_flatMap.mpr
            ⟨t1, ht1, List.mem_map.mpr ⟨t2, List.mem_filter.mpr ⟨ht2, hsh⟩, rfl⟩⟩
          rw [hp, List.mem_singleton] at hmem
          rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    have h02_C : ∀ a ∈ Cf 0, ∀ b ∈ Cf 2, Hinged φ a b → a = M.triFinset g2 ∧ b = M.triFinset w2 := by
      intro a ha b hb hhing
      obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      obtain ⟨t2, ht2, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
      have hv0 := hvalid_tri t0 (hcaps_mem 0 t0 ht0)
      have hv2 := hvalid_tri t2 (hcaps_mem 2 t2 ht2)
      have hsh := sharesEdgeIdx_of_hinged_2s M hM_verts_nodup
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ hhing
      have h := List.all_eq_true.mp (List.all_eq_true.mp hseam02 t0 ht0) t2 ht2
      simp only [hsh, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨triFinset_eq_of_sortTri_eq_2s M h.1, triFinset_eq_of_sortTri_eq_2s M h.2⟩
    have h13_C : ∀ a ∈ Cf 1, ∀ b ∈ Cf 3, Hinged φ a b → a = M.triFinset g3 ∧ b = M.triFinset w3 := by
      intro a ha b hb hhing
      obtain ⟨t1, ht1, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      obtain ⟨t3, ht3, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
      have hv1 := hvalid_tri t1 (hcaps_mem 1 t1 ht1)
      have hv3 := hvalid_tri t3 (hcaps_mem 3 t3 ht3)
      have hsh := sharesEdgeIdx_of_hinged_2s M hM_verts_nodup
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ hhing
      have h := List.all_eq_true.mp (List.all_eq_true.mp hseam13 t1 ht1) t3 ht3
      simp only [hsh, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨triFinset_eq_of_sortTri_eq_2s M h.1, triFinset_eq_of_sortTri_eq_2s M h.2⟩
    have hw2_C : M.triFinset w2 ∈ Cf 2 :=
      List.mem_toFinset.mpr (List.mem_map_of_mem (List.contains_iff_mem.mp hw2_in))
    have hw3_C : M.triFinset w3 ∈ Cf 3 :=
      List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_map_of_mem (List.contains_iff_mem.mp hw2_in)))
    have hfour := two_strong_two_weak_exists_connected (faces M.vertSet) Cf φ
      hpart_F hdisj_C hne_C hconn hedge_C (M.triFinset g2) (M.triFinset w2)
      (M.triFinset g3) (M.triFinset w3) hw2_C hw3_C h02_C h13_C
    -- Helper: `M.triFinset (mapTriFin rhoPerm t) = (M.triFinset t).image iso`
    have htri_iso : ∀ t : ℕ × ℕ × ℕ, t.1 < nV → t.2.1 < nV → t.2.2 < nV →
        M.triFinset (mapTriFin rhoPerm t) = (M.triFinset t).image iso := by
      intro t h1 h2 h3
      unfold IntMesh.triFinset mapTriFin
      simp only [h1, h2, h3, and_self, ↓reduceDIte, Finset.image_insert, Finset.image_singleton]
      rw [hM_pt_eq _ (rhoPerm ⟨t.1, h1⟩).isLt, hM_pt_eq _ (rhoPerm ⟨t.2.1, h2⟩).isLt,
        hM_pt_eq _ (rhoPerm ⟨t.2.2, h3⟩).isLt, hM_pt_eq _ h1, hM_pt_eq _ h2, hM_pt_eq _ h3,
        hiso_pts, hiso_pts, hiso_pts]
    -- Helper: `Cf 0 = C0.faceFinsets (embed s)` and `insert g2 (Cf 2) = CW2.faceFinsets (pts s ∘ vmapW2)`!
    have hCf0_eq : Cf 0 = C0.faceFinsets (fun v => CapFrame.vertical.embed s (anisoRawToE2 1 1 (PR0 v)) (ZR0 v).toR) := by
      ext A
      simp only [Cf, hcaps0, CapComplex.faceFinsets, CapComplex.faceFinset,
        List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
        refine ⟨⟨i, hi⟩, ?_⟩
        unfold IntMesh.triFinset mapCapFaceFin
        simp only [hM_pt_eq _ (vmap0 _).isLt, Fin.eta, hpts_cap0_embed]; rfl
      · rintro ⟨i, rfl⟩
        refine ⟨mapCapFaceFin vmap0 C0.faces[i], List.mem_map.mpr ⟨C0.faces[i], List.getElem_mem i.isLt, rfl⟩, ?_⟩
        unfold IntMesh.triFinset mapCapFaceFin
        simp only [hM_pt_eq _ (vmap0 _).isLt, Fin.eta, hpts_cap0_embed]
    have hCf1_eq : Cf 1 = (Cf 0).image (Finset.image iso) := by
      ext A
      simp only [Cf, hcaps1, hcaps0, List.mem_toFinset, List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
        have hvt := hvalid_tri t0 (hcaps_mem 0 t0 ht0)
        exact ⟨M.triFinset t0, ⟨t0, ht0, rfl⟩, (htri_iso t0 hvt.1 hvt.2.1 hvt.2.2.1).symm⟩
      · rintro ⟨_, ⟨t0, ht0, rfl⟩, rfl⟩
        have hvt := hvalid_tri t0 (hcaps_mem 0 t0 ht0)
        exact ⟨mapTriFin rhoPerm t0, List.mem_map.mpr ⟨t0, ht0, rfl⟩, htri_iso t0 hvt.1 hvt.2.1 hvt.2.2.1⟩
    have hW2_eq : insert (M.triFinset g2) (Cf 2) = CW2.faceFinsets (fun v => pts s (vmapW2 v)) := by
      unfold checkTrisSameSet at hCW2_same
      have hperm : ((CW2.faces.map (mapCapFaceFin vmapW2)).map sortTri).Perm ((g2 :: cap2).map sortTri) :=
        (msort_perm leTriNat _).symm.trans ((beq_iff_eq.mp hCW2_same) ▸ msort_perm leTriNat _)
      ext A
      simp only [Finset.mem_insert, Cf, hcaps2, List.mem_toFinset, List.mem_map,
        CapComplex.faceFinsets, CapComplex.faceFinset, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hA
        have hex : ∃ t ∈ g2 :: cap2, M.triFinset t = A := by
          rcases hA with rfl | ⟨t, ht, rfl⟩
          · exact ⟨g2, List.mem_cons_self .., rfl⟩
          · exact ⟨t, List.mem_cons_of_mem _ ht, rfl⟩
        obtain ⟨t, ht, rfl⟩ := hex
        have hs_in : sortTri t ∈ (CW2.faces.map (mapCapFaceFin vmapW2)).map sortTri :=
          hperm.mem_iff.mpr (List.mem_map_of_mem ht)
        obtain ⟨t', ht', hs_eq⟩ := List.mem_map.mp hs_in
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
        refine ⟨⟨i, hi⟩, ?_⟩
        rw [← triFinset_eq_of_sortTri_eq_2s M hs_eq]
        unfold IntMesh.triFinset mapCapFaceFin
        simp only [hM_pt_eq _ (vmapW2 _).isLt, Fin.eta]; rfl
      · rintro ⟨i, rfl⟩
        have hs_in : sortTri (mapCapFaceFin vmapW2 CW2.faces[i]) ∈ (g2 :: cap2).map sortTri :=
          hperm.mem_iff.mp (List.mem_map_of_mem (List.mem_map_of_mem (List.getElem_mem i.isLt)))
        obtain ⟨t, ht, hs_eq⟩ := List.mem_map.mp hs_in
        have htri_eq : M.triFinset t = {pts s (vmapW2 CW2.faces[i].1), pts s (vmapW2 CW2.faces[i].2.1),
            pts s (vmapW2 CW2.faces[i].2.2)} := by
          rw [triFinset_eq_of_sortTri_eq_2s M hs_eq]
          unfold IntMesh.triFinset mapCapFaceFin
          simp only [hM_pt_eq _ (vmapW2 _).isLt, Fin.eta]
        rcases List.mem_cons.mp ht with rfl | hcap2_m
        · exact Or.inl htri_eq.symm
        · exact Or.inr ⟨t, hcap2_m, htri_eq⟩
    have hW3_eq : insert (M.triFinset g3) (Cf 3) = (insert (M.triFinset g2) (Cf 2)).image (Finset.image iso) := by
      have hvg2 := hvalid_tri g2 (hcaps_mem 0 g2 (List.contains_iff_mem.mp hg2_in))
      ext A
      simp only [Finset.mem_insert, Finset.mem_image, Cf, hcaps3, hcaps2,
        List.mem_toFinset, List.mem_map]
      constructor
      · rintro (rfl | ⟨t, ht, rfl⟩)
        · exact ⟨M.triFinset g2, Or.inl rfl, (htri_iso g2 hvg2.1 hvg2.2.1 hvg2.2.2.1).symm⟩
        · obtain ⟨t2, ht2, rfl⟩ := List.mem_map.mp ht
          have hvt := hvalid_tri t2 (hcaps_mem 2 t2 ht2)
          exact ⟨M.triFinset t2, Or.inr ⟨t2, ht2, rfl⟩, (htri_iso t2 hvt.1 hvt.2.1 hvt.2.2.1).symm⟩
      · rintro ⟨_, rfl | ⟨t2, ht2, rfl⟩, rfl⟩
        · exact Or.inl (htri_iso g2 hvg2.1 hvg2.2.1 hvg2.2.2.1).symm
        · have hvt := hvalid_tri t2 (hcaps_mem 2 t2 ht2)
          exact Or.inr ⟨mapTriFin rhoPerm t2, List.mem_map.mpr ⟨t2, ht2, rfl⟩, htri_iso t2 hvt.1 hvt.2.1 hvt.2.2.1⟩
    -- Subset helpers for `faces M.vertSet`
    have hsub_C : ∀ k : Fin 4, Cf k ⊆ faces M.vertSet := fun k A hA => by
      rw [hpart_F]; exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hA⟩
    have hg2_in_F : M.triFinset g2 ∈ faces M.vertSet :=
      hsub_C 0 (List.mem_toFinset.mpr (List.mem_map_of_mem (List.contains_iff_mem.mp hg2_in)))
    have hg3_in_F : M.triFinset g3 ∈ faces M.vertSet :=
      hsub_C 1 (List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_map_of_mem (List.contains_iff_mem.mp hg2_in))))
    have hsub_W2 : insert (M.triFinset g2) (Cf 2) ⊆ faces M.vertSet := fun A hA => by
      rcases Finset.mem_insert.mp hA with rfl | h2; exact hg2_in_F; exact hsub_C 2 h2
    have hsub_W3 : insert (M.triFinset g3) (Cf 3) ⊆ faces M.vertSet := fun A hA => by
      rcases Finset.mem_insert.mp hA with rfl | h3; exact hg3_in_F; exact hsub_C 3 h3
    -- Refute all 4 cases!
    rcases hfour with hc0 | hc1 | hcw2 | hcw3
    · exact hcap0_no s hs_pos hs_le_s φ
        ⟨fun T hT => hdev T (hsub_C 0 (hCf0_eq ▸ hT)),
         hCf0_eq ▸ hc0,
         fun ⟨T, hT, T', hT', hne, hx⟩ => hno ⟨T, hsub_C 0 (hCf0_eq ▸ hT), T', hsub_C 0 (hCf0_eq ▸ hT'), hne, hx⟩⟩
    · have hsub1 : (Cf 0).image (Finset.image iso) ⊆ faces M.vertSet := hCf1_eq ▸ hsub_C 1
      exact hcap0_no s hs_pos hs_le_s (pullbackDev iso φ)
        ⟨pullbackDev_isDevelopment iso (hCf0_eq ▸ hsub1) hdev,
         pullbackDev_isConnected iso (by rw [← hCf0_eq, ← hCf1_eq]; exact hc1),
         fun hov => hno (pullbackDev_overlaps_imp iso (hCf0_eq ▸ hsub1) hov)⟩
    · exact hweak2_no s hs_nn hs_le_w φ
        ⟨fun T hT => hdev T (hsub_W2 (hW2_eq ▸ hT)),
         hW2_eq ▸ hcw2,
         fun ⟨T, hT, T', hT', hne, hx⟩ => hno ⟨T, hsub_W2 (hW2_eq ▸ hT), T', hsub_W2 (hW2_eq ▸ hT'), hne, hx⟩⟩
    · have hsub3 : (insert (M.triFinset g2) (Cf 2)).image (Finset.image iso) ⊆ faces M.vertSet :=
        hW3_eq ▸ hsub_W3
      exact hweak2_no s hs_nn hs_le_w (pullbackDev iso φ)
        ⟨pullbackDev_isDevelopment iso (hW2_eq ▸ hsub3) hdev,
         pullbackDev_isConnected iso (by rw [← hW2_eq, ← hW3_eq]; exact hcw3),
         fun hov => hno (pullbackDev_overlaps_imp iso (hW2_eq ▸ hsub3) hov)⟩

end Durer.AsymptoticCapBridge

end
