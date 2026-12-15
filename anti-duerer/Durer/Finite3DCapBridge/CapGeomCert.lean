module

public import Durer.Defs
public import Durer.Forest
public import Durer.Interval
public import Durer.Finite3DOverlap
public import Durer.Finite3DCapBridge.CutTreeBuild
public import Durer.Finite3DCapBridge.RefUnfolding

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section

/-!
# Pure-Kernel `Ival P` Cap Geometry & Reference-Unfolding Certificate Verifier

Provides zero-`Nat.sqrt`, pure-kernel `Ival P` verification of:
1. `CapGeomData` + `checkCapGeomCert` + `capGeomCert_sound`:
   - 3D edge lengths (`Ival.checkSqrt`), positive triangle heights, pairwise vertex separation,
   - 3D angle defects `K_z = 2π - ∑ α_k` (`Ival.checkArccos`),
   - Precomputed `sin(K_z)`, `1 - cos(K_z)`, and `2 sin(K_z / 2)`.
2. `EdgeRefSummary` + `EdgeRefCert` + `checkEdgeRefCert` + `edgeRefCert_sound`:
   - Rim-rooted reference forest `par0` (certified via `depth0`),
   - Exact reference unfolding `U0` along the `F - 1` uncut BFS tree steps (`checkPlaceThird2D`),
   - Exact CW `fanWalkRay` positions around `x`, `q0`, `δ0`, `piNorm`, `dpEx`, `dxEx`, `f0Paths`,
   - Optional Global Fixed-Point `M_glob` certification via `global_fp_vertex_drift_le`.
-/

namespace Durer.Finite3DCapBridge

open Durer.Interval Durer.Finite3D

/-! ## 1. 2D / 3D Interval Primitives (Zero `Nat.sqrt`) -/

/-- 2D dyadic interval box. -/
abbrev Pt2I (P : ℕ) := Ival P × Ival P

/-- 3D dyadic interval box. -/
abbrev Pt3I (P : ℕ) := Ival P × Ival P × Ival P

/-- 2D point membership in a dyadic interval box. -/
@[expose] def Mem2 (P : ℕ) (p : E2) (I : Pt2I P) : Prop :=
  Mem P (p 0) I.1 ∧ Mem P (p 1) I.2

/-- 3D point membership in a dyadic interval box. -/
@[expose] def Mem3 (P : ℕ) (q : E3) (I : Pt3I P) : Prop :=
  Mem P (q 0) I.1 ∧ Mem P (q 1) I.2.1 ∧ Mem P (q 2) I.2.2

/-- Check that `I` is contained in `J` (`J.lo ≤ I.lo ∧ I.hi ≤ J.hi`). -/
@[expose] def ivalSub {P : ℕ} (I J : Ival P) : Bool :=
  decide (J.lo ≤ I.lo ∧ I.hi ≤ J.hi)

lemma mem_of_ivalSub {P : ℕ} {x : ℝ} {I J : Ival P}
    (hx : Mem P x I) (h : ivalSub I J = true) : Mem P x J := by
  unfold ivalSub at h; simp only [decide_eq_true_eq] at h
  exact hx.mono h.1 h.2

@[expose] def pt2Sub {P : ℕ} (I J : Pt2I P) : Bool :=
  ivalSub I.1 J.1 && ivalSub I.2 J.2

lemma mem2_of_pt2Sub {P : ℕ} {p : E2} {I J : Pt2I P}
    (hp : Mem2 P p I) (h : pt2Sub I J = true) : Mem2 P p J := by
  unfold pt2Sub at h; simp only [Bool.and_eq_true] at h
  exact ⟨mem_of_ivalSub hp.1 h.1, mem_of_ivalSub hp.2 h.2⟩

@[expose] def sub3I {P : ℕ} (a b : Pt3I P) : Pt3I P :=
  (a.1.sub b.1, a.2.1.sub b.2.1, a.2.2.sub b.2.2)

@[expose] def dot3I {P : ℕ} (a b : Pt3I P) : Ival P :=
  ((a.1.mul b.1).add (a.2.1.mul b.2.1)).add (a.2.2.mul b.2.2)

@[expose] def normSq3I {P : ℕ} (a : Pt3I P) : Ival P :=
  (a.1.sq.add a.2.1.sq).add a.2.2.sq

lemma mem3_sub {P : ℕ} {a b : E3} {Ia Ib : Pt3I P}
    (ha : Mem3 P a Ia) (hb : Mem3 P b Ib) : Mem3 P (a - b) (sub3I Ia Ib) :=
  ⟨ha.1.sub hb.1, ha.2.1.sub hb.2.1, ha.2.2.sub hb.2.2⟩

lemma e3_inner_eq (a b : E3) :
    inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]; ring

lemma e3_norm_sq_eq (a : E3) :
    ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, e3_inner_eq]; ring

lemma mem_dot3I {P : ℕ} {a b : E3} {Ia Ib : Pt3I P}
    (ha : Mem3 P a Ia) (hb : Mem3 P b Ib) : Mem P (inner ℝ a b) (dot3I Ia Ib) := by
  rw [e3_inner_eq]
  exact ((ha.1.mul hb.1).add (ha.2.1.mul hb.2.1)).add (ha.2.2.mul hb.2.2)

lemma mem_normSq3I {P : ℕ} {a : E3} {Ia : Pt3I P}
    (ha : Mem3 P a Ia) : Mem P (‖a‖ ^ 2) (normSq3I Ia) := by
  rw [e3_norm_sq_eq]
  exact (ha.1.sq.add ha.2.1.sq).add ha.2.2.sq

/-- O(1) witness check for 3D distance `dist a b ∈ W` (zero `Nat.sqrt`). -/
@[expose] def checkDist3I {P : ℕ} (Ia Ib : Pt3I P) (W : Ival P) : Bool :=
  Ival.checkSqrt (normSq3I (sub3I Ia Ib)) W

lemma mem_dist3_of_check {P : ℕ} {a b : E3} {Ia Ib : Pt3I P} {W : Ival P}
    (ha : Mem3 P a Ia) (hb : Mem3 P b Ib) (hc : checkDist3I Ia Ib W = true) :
    Mem P (dist a b) W := by
  have hsq : Mem P (‖a - b‖ ^ 2) (normSq3I (sub3I Ia Ib)) := mem_normSq3I (mem3_sub ha hb)
  have hrt := mem_sqrt_of_check hsq hc
  rw [Real.sqrt_sq (norm_nonneg _), ← dist_eq_norm] at hrt
  exact hrt

/-- O(1) pure-integer check certifying `‖p - q‖ ≤ r / 2^P` (zero `Ival.mul`, zero divisions). -/
@[expose] def checkDist2Le {P : ℕ} (Ip Iq : Pt2I P) (r : ℤ) : Bool :=
  let dx := max (Ip.1.hi - Iq.1.lo) (Iq.1.hi - Ip.1.lo)
  let dy := max (Ip.2.hi - Iq.2.lo) (Iq.2.hi - Ip.2.lo)
  decide (0 ≤ r ∧ dx * dx + dy * dy ≤ r * r)

lemma norm_sub_le_of_checkDist2Le {P : ℕ} {p q : E2} {Ip Iq : Pt2I P} {r : ℤ}
    (hp : Mem2 P p Ip) (hq : Mem2 P q Iq) (hc : checkDist2Le Ip Iq r = true) :
    ‖p - q‖ ≤ (r : ℝ) / (2 : ℝ) ^ P := by
  unfold checkDist2Le at hc; dsimp only at hc; simp only [decide_eq_true_eq] at hc
  set dx : ℤ := max (Ip.1.hi - Iq.1.lo) (Iq.1.hi - Ip.1.lo)
  set dy : ℤ := max (Ip.2.hi - Iq.2.lo) (Iq.2.hi - Ip.2.lo)
  have hS : (0 : ℝ) < (2 : ℝ) ^ P := scale_pos P
  have hdx1 : p 0 - q 0 ≤ (dx : ℝ) / (2 : ℝ) ^ P := by
    have h1 : p 0 - q 0 ≤ ((Ip.1.hi - Iq.1.lo : ℤ) : ℝ) / (2 : ℝ) ^ P := by
      push_cast; rw [sub_div]; linarith [hp.1.2, hq.1.1]
    exact le_trans h1 (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_left _ _)) hS.le)
  have hdx2 : -(p 0 - q 0) ≤ (dx : ℝ) / (2 : ℝ) ^ P := by
    have h1 : q 0 - p 0 ≤ ((Iq.1.hi - Ip.1.lo : ℤ) : ℝ) / (2 : ℝ) ^ P := by
      push_cast; rw [sub_div]; linarith [hq.1.2, hp.1.1]
    have h2 : q 0 - p 0 ≤ (dx : ℝ) / (2 : ℝ) ^ P :=
      le_trans h1 (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right (Ip.1.hi - Iq.1.lo) _)) hS.le)
    linarith
  have hdy1 : p 1 - q 1 ≤ (dy : ℝ) / (2 : ℝ) ^ P := by
    have h1 : p 1 - q 1 ≤ ((Ip.2.hi - Iq.2.lo : ℤ) : ℝ) / (2 : ℝ) ^ P := by
      push_cast; rw [sub_div]; linarith [hp.2.2, hq.2.1]
    exact le_trans h1 (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_left _ _)) hS.le)
  have hdy2 : -(p 1 - q 1) ≤ (dy : ℝ) / (2 : ℝ) ^ P := by
    have h1 : q 1 - p 1 ≤ ((Iq.2.hi - Ip.2.lo : ℤ) : ℝ) / (2 : ℝ) ^ P := by
      push_cast; rw [sub_div]; linarith [hq.2.2, hp.2.1]
    have h2 : q 1 - p 1 ≤ (dy : ℝ) / (2 : ℝ) ^ P :=
      le_trans h1 (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right (Ip.2.hi - Iq.2.lo) _)) hS.le)
    linarith
  have hsqx : (p 0 - q 0) ^ 2 ≤ ((dx : ℝ) / (2 : ℝ) ^ P) ^ 2 := by nlinarith
  have hsqy : (p 1 - q 1) ^ 2 ≤ ((dy : ℝ) / (2 : ℝ) ^ P) ^ 2 := by nlinarith
  have hle_Z : (dx : ℝ) * (dx : ℝ) + (dy : ℝ) * (dy : ℝ) ≤ (r : ℝ) * (r : ℝ) := by
    exact_mod_cast hc.2
  have hle_sq : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 ≤ ((r : ℝ) / (2 : ℝ) ^ P) ^ 2 := by
    have h1 : ((dx : ℝ) / (2 : ℝ) ^ P) ^ 2 + ((dy : ℝ) / (2 : ℝ) ^ P) ^ 2 ≤ ((r : ℝ) / (2 : ℝ) ^ P) ^ 2 := by
      rw [div_pow, div_pow, div_pow, ← add_div]
      exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
    linarith
  have hn_sq : ‖p - q‖ ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
    rw [← dist_eq_norm, e2_dist_sq]
  have hr_nn : 0 ≤ (r : ℝ) / (2 : ℝ) ^ P := div_nonneg (by exact_mod_cast hc.1) hS.le
  nlinarith [norm_nonneg (p - q)]

/-- O(1) pure-integer check certifying `‖p‖ ≤ r / 2^P` (zero `Ival.mul`, zero divisions). -/
@[expose] def checkNorm2Le {P : ℕ} (Ip : Pt2I P) (r : ℤ) : Bool :=
  let dx := max Ip.1.hi (-Ip.1.lo)
  let dy := max Ip.2.hi (-Ip.2.lo)
  decide (0 ≤ r ∧ dx * dx + dy * dy ≤ r * r)

lemma norm_le_of_checkNorm2Le {P : ℕ} {p : E2} {Ip : Pt2I P} {r : ℤ}
    (hp : Mem2 P p Ip) (hc : checkNorm2Le Ip r = true) :
    ‖p‖ ≤ (r : ℝ) / (2 : ℝ) ^ P := by
  unfold checkNorm2Le at hc; dsimp only at hc; simp only [decide_eq_true_eq] at hc
  set dx : ℤ := max Ip.1.hi (-Ip.1.lo)
  set dy : ℤ := max Ip.2.hi (-Ip.2.lo)
  have hS : (0 : ℝ) < (2 : ℝ) ^ P := scale_pos P
  have hdx1 : p 0 ≤ (dx : ℝ) / (2 : ℝ) ^ P :=
    le_trans hp.1.2 (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_left _ _)) hS.le)
  have hdx2 : -p 0 ≤ (dx : ℝ) / (2 : ℝ) ^ P := by
    have h1 : -p 0 ≤ ((-Ip.1.lo : ℤ) : ℝ) / (2 : ℝ) ^ P := by
      push_cast; rw [neg_div]; linarith [hp.1.1]
    exact le_trans h1 (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right _ _)) hS.le)
  have hdy1 : p 1 ≤ (dy : ℝ) / (2 : ℝ) ^ P :=
    le_trans hp.2.2 (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_left _ _)) hS.le)
  have hdy2 : -p 1 ≤ (dy : ℝ) / (2 : ℝ) ^ P := by
    have h1 : -p 1 ≤ ((-Ip.2.lo : ℤ) : ℝ) / (2 : ℝ) ^ P := by
      push_cast; rw [neg_div]; linarith [hp.2.1]
    exact le_trans h1 (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right _ _)) hS.le)
  have hsqx : p 0 ^ 2 ≤ ((dx : ℝ) / (2 : ℝ) ^ P) ^ 2 := by nlinarith
  have hsqy : p 1 ^ 2 ≤ ((dy : ℝ) / (2 : ℝ) ^ P) ^ 2 := by nlinarith
  have hle_Z : (dx : ℝ) * (dx : ℝ) + (dy : ℝ) * (dy : ℝ) ≤ (r : ℝ) * (r : ℝ) := by
    exact_mod_cast hc.2
  have hle_sq : p 0 ^ 2 + p 1 ^ 2 ≤ ((r : ℝ) / (2 : ℝ) ^ P) ^ 2 := by
    have h1 : ((dx : ℝ) / (2 : ℝ) ^ P) ^ 2 + ((dy : ℝ) / (2 : ℝ) ^ P) ^ 2 ≤ ((r : ℝ) / (2 : ℝ) ^ P) ^ 2 := by
      rw [div_pow, div_pow, div_pow, ← add_div]
      exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
    linarith
  have hn_sq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    have := e2_dist_sq p 0; rw [dist_zero_right] at this; simpa using this
  have hr_nn : 0 ≤ (r : ℝ) / (2 : ℝ) ^ P := div_nonneg (by exact_mod_cast hc.1) hS.le
  nlinarith [norm_nonneg p]

/-- Interval computation of `placeThird2D` given certified height witness `cy_I`. -/
@[expose] def placeThird2DI {P : ℕ} (Qa Qb Qc : Pt3I P) (pa pb : Pt2I P)
    (L_I cy_I : Ival P) : Pt2I P :=
  let ux := (pb.1.sub pa.1).div L_I
  let uy := (pb.2.sub pa.2).div L_I
  let cx := (dot3I (sub3I Qc Qa) (sub3I Qb Qa)).div L_I
  ((pa.1.add (cx.mul ux)).sub (cy_I.mul uy),
   (pa.2.add (cx.mul uy)).add (cy_I.mul ux))

/-- Check that `cy_I` encloses `triHeight3D Qa Qb Qc` (zero `Nat.sqrt`). -/
@[expose] def checkPlaceThird2DCy {P : ℕ} (Qa Qb Qc : Pt3I P) (L_I cy_I : Ival P) : Bool :=
  let cx := (dot3I (sub3I Qc Qa) (sub3I Qb Qa)).div L_I
  let rad := (normSq3I (sub3I Qc Qa)).sub cx.sq
  decide (0 < L_I.lo) && Ival.checkSqrt rad cy_I

lemma mem_triHeight3D_of_check {P : ℕ} {Qa Qb Qc : E3} {IQa IQb IQc : Pt3I P} {L_I cy_I : Ival P}
    (ha : Mem3 P Qa IQa) (hb : Mem3 P Qb IQb) (hc : Mem3 P Qc IQc)
    (hL : Mem P (dist Qa Qb) L_I) (hchk : checkPlaceThird2DCy IQa IQb IQc L_I cy_I = true) :
    Mem P (triHeight3D Qa Qb Qc) cy_I := by
  unfold checkPlaceThird2DCy at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hcx : Mem P (inner ℝ (Qc - Qa) (Qb - Qa) / dist Qa Qb)
      ((dot3I (sub3I IQc IQa) (sub3I IQb IQa)).div L_I) :=
    (mem_dot3I (mem3_sub hc ha) (mem3_sub hb ha)).div hL (Or.inl hchk.1)
  have hrad : Mem P (‖Qc - Qa‖ ^ 2 - (inner ℝ (Qc - Qa) (Qb - Qa) / dist Qa Qb) ^ 2)
      ((normSq3I (sub3I IQc IQa)).sub ((dot3I (sub3I IQc IQa) (sub3I IQb IQa)).div L_I).sq) :=
    (mem_normSq3I (mem3_sub hc ha)).sub hcx.sq
  exact mem_sqrt_of_check hrad hchk.2

lemma mem2_placeThird2D_of_check {P : ℕ} {Qa Qb Qc : E3} {pa pb : E2}
    {IQa IQb IQc : Pt3I P} {Ipa Ipb : Pt2I P} {L_I cy_I : Ival P}
    (ha : Mem3 P Qa IQa) (hb : Mem3 P Qb IQb) (hc : Mem3 P Qc IQc)
    (hpa : Mem2 P pa Ipa) (hpb : Mem2 P pb Ipb)
    (hL : Mem P (dist Qa Qb) L_I) (hchk : checkPlaceThird2DCy IQa IQb IQc L_I cy_I = true) :
    Mem2 P (placeThird2D Qa Qb Qc pa pb) (placeThird2DI IQa IQb IQc Ipa Ipb L_I cy_I) := by
  have hcy := mem_triHeight3D_of_check ha hb hc hL hchk
  unfold checkPlaceThird2DCy at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hux : Mem P ((pb 0 - pa 0) / dist Qa Qb) ((Ipb.1.sub Ipa.1).div L_I) :=
    (hpb.1.sub hpa.1).div hL (Or.inl hchk.1)
  have huy : Mem P ((pb 1 - pa 1) / dist Qa Qb) ((Ipb.2.sub Ipa.2).div L_I) :=
    (hpb.2.sub hpa.2).div hL (Or.inl hchk.1)
  have hcx : Mem P (inner ℝ (Qc - Qa) (Qb - Qa) / dist Qa Qb)
      ((dot3I (sub3I IQc IQa) (sub3I IQb IQa)).div L_I) :=
    (mem_dot3I (mem3_sub hc ha) (mem3_sub hb ha)).div hL (Or.inl hchk.1)
  unfold Mem2 placeThird2D placeThird2DI
  simp only [mkE2_apply_zero, mkE2_apply_one]
  exact ⟨(hpa.1.add (hcx.mul hux)).sub (hcy.mul huy),
         (hpa.2.add (hcx.mul huy)).add (hcy.mul hux)⟩

/-- Check whether two 3D interval boxes are strictly disjoint (certifying `a ≠ b`). -/
@[expose] def disjoint3I {P : ℕ} (a b : Pt3I P) : Bool :=
  decide (a.1.hi < b.1.lo ∨ b.1.hi < a.1.lo ∨
          a.2.1.hi < b.2.1.lo ∨ b.2.1.hi < a.2.1.lo ∨
          a.2.2.hi < b.2.2.lo ∨ b.2.2.hi < a.2.2.lo)

lemma ne_of_disjoint3I {P : ℕ} {a b : E3} {Ia Ib : Pt3I P}
    (ha : Mem3 P a Ia) (hb : Mem3 P b Ib) (h : disjoint3I Ia Ib = true) : a ≠ b := by
  intro heq; subst heq
  unfold disjoint3I at h; simp only [decide_eq_true_eq] at h
  rcases h with h1 | h2 | h3 | h4 | h5 | h6
  · exact lt_irrefl (a 0) (ha.1.lt_of_hi_lt_lo hb.1 h1)
  · exact lt_irrefl (a 0) (hb.1.lt_of_hi_lt_lo ha.1 h2)
  · exact lt_irrefl (a 1) (ha.2.1.lt_of_hi_lt_lo hb.2.1 h3)
  · exact lt_irrefl (a 1) (hb.2.1.lt_of_hi_lt_lo ha.2.1 h4)
  · exact lt_irrefl (a 2) (ha.2.2.lt_of_hi_lt_lo hb.2.2 h5)
  · exact lt_irrefl (a 2) (hb.2.2.lt_of_hi_lt_lo ha.2.2 h6)

/-! ## 2. Cap Geometry Certificate (`CapGeomData` & `checkCapGeomCert`) -/

/-- Precomputed `Ival P` geometry data for a `CapComplex C`. -/
structure CapGeomData (P : ℕ) (C : CapComplex) where
  m : ℕ
  piI : Ival P
  ptsI : Fin C.n → Pt3I P
  /-- `dist3I u v` encloses `dist (pts u) (pts v)` for every edge `(u, v)` of `C`. -/
  dist3I : Fin C.n → Fin C.n → Ival P
  K_I : Fin C.n → Ival P
  sinK_I : Fin C.n → Ival P
  omcK_I : Fin C.n → Ival P
  twoSinHalfK_I : Fin C.n → Ival P

/-- Witness data used ONCE to certify `CapGeomData` in the kernel (`cornerAngs`). -/
structure CapGeomWitness (P : ℕ) (C : CapComplex) where
  cornerAngs : Fin C.n → List (Ival P)

/-- Sum a list of `Ival P`. -/
@[expose] def sumIval {P : ℕ} : List (Ival P) → Ival P
  | [] => Ival.zero P
  | x :: xs => x.add (sumIval xs)

lemma mem_sumIval {P : ℕ} : ∀ {xs : List ℝ} {Is : List (Ival P)} (hlen : xs.length = Is.length),
    (∀ i (hi : i < xs.length), Mem P xs[i] (Is[i]'(hlen ▸ hi))) →
    Mem P xs.sum (sumIval Is)
  | [], [], _, _ => mem_zero P
  | x :: xs, I :: Is, hlen, hm => by
    simp only [List.sum_cons, sumIval]
    have hx : Mem P x I := hm 0 (Nat.zero_lt_succ _)
    have htl := mem_sumIval (xs := xs) (Is := Is) (by simpa using hlen) (fun i hi => hm (i + 1) (Nat.succ_lt_succ hi))
    exact hx.add htl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

/-- Part 1 of `checkCapGeomCert`: vertex distinctness, face lengths/heights, edge lengths. -/
@[expose] def checkCapGeomBasic {P : ℕ} (C : CapComplex) (G : CapGeomData P C) : Bool :=
  let vertsDistinct := (List.finRange C.n).all fun u =>
    (List.finRange C.n).all fun v =>
      if u.val < v.val then disjoint3I (G.ptsI u) (G.ptsI v) else true
  let facesOk := (List.finRange C.faces.length).all fun fi =>
    let f := C.faces[fi]
    let d1 := G.dist3I f.1 f.2.1
    let d2 := G.dist3I f.2.1 f.2.2
    let d3 := G.dist3I f.2.2 f.1
    let d1r := G.dist3I f.2.1 f.1
    let d2r := G.dist3I f.2.2 f.2.1
    let d3r := G.dist3I f.1 f.2.2
    let e1 := sub3I (G.ptsI f.2.1) (G.ptsI f.1)
    let e2 := sub3I (G.ptsI f.2.2) (G.ptsI f.1)
    let hsq := ((normSq3I e2).mul (normSq3I e1)).sub (dot3I e2 e1).sq
    decide (0 < d1.lo ∧ 0 < d2.lo ∧ 0 < d3.lo ∧ 0 < d1r.lo ∧ 0 < d2r.lo ∧ 0 < d3r.lo ∧ 0 < hsq.lo) &&
    checkDist3I (G.ptsI f.1) (G.ptsI f.2.1) d1 &&
    checkDist3I (G.ptsI f.2.1) (G.ptsI f.2.2) d2 &&
    checkDist3I (G.ptsI f.2.2) (G.ptsI f.1) d3 &&
    checkDist3I (G.ptsI f.2.1) (G.ptsI f.1) d1r &&
    checkDist3I (G.ptsI f.2.2) (G.ptsI f.2.1) d2r &&
    checkDist3I (G.ptsI f.1) (G.ptsI f.2.2) d3r
  let edgesOk := (List.finRange C.intEdges.length).all fun k =>
    let e := C.intEdges[k]
    let d1 := G.dist3I e.1 e.2
    let d2 := G.dist3I e.2 e.1
    decide (0 < d1.lo ∧ 0 < d2.lo) &&
    checkDist3I (G.ptsI e.1) (G.ptsI e.2) d1 &&
    checkDist3I (G.ptsI e.2) (G.ptsI e.1) d2
  vertsDistinct && facesOk && edgesOk

/-- Per-vertex defect & trig check (can be sharded across modules for bounded RAM). -/
@[expose] def checkCapGeomDefectAt {P : ℕ} (C : CapComplex) (FD : CapFanData C)
    (G : CapGeomData P C) (W : CapGeomWitness P C) (v : Fin C.n) : Bool :=
  if C.nRim ≤ v.val then
    let pairs := cyclicPairs (FD.cwFan v)
    let angs := W.cornerAngs v
    let angsOk := (pairs.length == angs.length) &&
      (pairs.zip angs).all fun pa =>
        let ab := pa.1; let angI := pa.2
        let L1 := G.dist3I ab.1 v
        let L2 := G.dist3I ab.2 v
        let Lprod := L1.mul L2
        let cosI := (dot3I (sub3I (G.ptsI ab.1) (G.ptsI v)) (sub3I (G.ptsI ab.2) (G.ptsI v))).div Lprod
        decide (0 < L1.lo ∧ 0 < L2.lo ∧ 0 < Lprod.lo) &&
        checkDist3I (G.ptsI ab.1) (G.ptsI v) L1 &&
        checkDist3I (G.ptsI ab.2) (G.ptsI v) L2 &&
        Ival.checkArccos G.m G.piI cosI angI
    let kCalc := (Ival.scaleNat 2 G.piI).sub (sumIval angs)
    let kI := G.K_I v
    angsOk &&
    ivalSub kCalc kI &&
    decide (0 ≤ kI.lo ∧ 2 * kI.hi ≤ G.piI.lo ∧ kI.hi ≤ G.piI.lo) &&
    ivalSub (kI.sinOnHalfPi G.m) (G.sinK_I v) &&
    ivalSub ((Ival.one P).sub (kI.cosOnZeroPi G.m)) (G.omcK_I v) &&
    ivalSub (Ival.scaleNat 2 ((kI.divNat 2).sinOnHalfPi G.m)) (G.twoSinHalfK_I v)
  else true

/-- Pure-kernel check certifying `CapGeomData` (zero `Nat.sqrt`). -/
@[expose] def checkCapGeomCert {P : ℕ} (C : CapComplex) (FD : CapFanData C)
    (G : CapGeomData P C) (W : CapGeomWitness P C) : Bool :=
  checkCapGeomBasic C G && (List.finRange C.n).all (checkCapGeomDefectAt C FD G W)

/-- Assemble `checkCapGeomCert = true` from `checkCapGeomBasic = true` and sharded `checkCapGeomDefectAt`. -/
theorem checkCapGeomCert_of_parts {P : ℕ} (C : CapComplex) (FD : CapFanData C)
    (G : CapGeomData P C) (W : CapGeomWitness P C)
    (hBasic : checkCapGeomBasic C G = true)
    (hDef : ∀ v : Fin C.n, checkCapGeomDefectAt C FD G W v = true) :
    checkCapGeomCert C FD G W = true := by
  unfold checkCapGeomCert
  rw [Bool.and_eq_true]
  exact ⟨hBasic, List.all_eq_true.mpr (fun v _ => hDef v)⟩

/-- Semantic soundness bundle produced once by `capGeomCert_sound`. -/
structure CapGeomSound {P : ℕ} (C : CapComplex) (FD : CapFanData C)
    (pts : Fin C.n → E3) (G : CapGeomData P C) : Prop where
  hpi : Mem P Real.pi G.piI
  hpts : ∀ v : Fin C.n, Mem3 P (pts v) (G.ptsI v)
  hpts_inj : Function.Injective pts
  hface_inj : Function.Injective (C.faceFinset pts)
  hdist_face : ∀ fi : C.FaceIdx,
    0 < dist (pts C.faces[fi].1) (pts C.faces[fi].2.1) ∧
    0 < dist (pts C.faces[fi].2.1) (pts C.faces[fi].2.2) ∧
    0 < dist (pts C.faces[fi].2.2) (pts C.faces[fi].1)
  hdist_face_mem : ∀ fi : C.FaceIdx,
    Mem P (dist (pts C.faces[fi].1) (pts C.faces[fi].2.1)) (G.dist3I C.faces[fi].1 C.faces[fi].2.1) ∧
    Mem P (dist (pts C.faces[fi].2.1) (pts C.faces[fi].2.2)) (G.dist3I C.faces[fi].2.1 C.faces[fi].2.2) ∧
    Mem P (dist (pts C.faces[fi].2.2) (pts C.faces[fi].1)) (G.dist3I C.faces[fi].2.2 C.faces[fi].1) ∧
    Mem P (dist (pts C.faces[fi].2.1) (pts C.faces[fi].1)) (G.dist3I C.faces[fi].2.1 C.faces[fi].1) ∧
    Mem P (dist (pts C.faces[fi].2.2) (pts C.faces[fi].2.1)) (G.dist3I C.faces[fi].2.2 C.faces[fi].2.1) ∧
    Mem P (dist (pts C.faces[fi].1) (pts C.faces[fi].2.2)) (G.dist3I C.faces[fi].1 C.faces[fi].2.2)
  hheight_face : ∀ fi : C.FaceIdx,
    0 < triHeight3D (pts C.faces[fi].1) (pts C.faces[fi].2.1) (pts C.faces[fi].2.2) ∧
    0 < triHeight3D (pts C.faces[fi].2.1) (pts C.faces[fi].2.2) (pts C.faces[fi].1) ∧
    0 < triHeight3D (pts C.faces[fi].2.2) (pts C.faces[fi].1) (pts C.faces[fi].2.1)
  hheight_fan : ∀ (v : Fin C.n), C.nRim ≤ v.val → ∀ ab ∈ cyclicPairs (FD.cwFan v),
    0 < triHeight3D (pts ab.1) (pts v) (pts ab.2)
  hdist_pos : ∀ k : C.EdgeIdx, 0 < dist (pts C.intEdges[k].1) (pts C.intEdges[k].2)
  hdist_adj_mem : ∀ u v : Fin C.n, primalAdj C.intEdges u v →
    Mem P (dist (pts u) (pts v)) (G.dist3I u v) ∧ 0 < (G.dist3I u v).lo
  hK_mem : ∀ v : Fin C.n, C.nRim ≤ v.val → Mem P (vertexDefect FD.cwFan pts v) (G.K_I v)
  hK_nn : ∀ v : Fin C.n, C.nRim ≤ v.val → 0 ≤ vertexDefect FD.cwFan pts v
  hsinK_mem : ∀ v : Fin C.n, C.nRim ≤ v.val → Mem P (Real.sin (vertexDefect FD.cwFan pts v)) (G.sinK_I v)
  homcK_mem : ∀ v : Fin C.n, C.nRim ≤ v.val → Mem P (1 - Real.cos (vertexDefect FD.cwFan pts v)) (G.omcK_I v)
  h2sinHalfK_mem : ∀ v : Fin C.n, C.nRim ≤ v.val →
    Mem P (2 * Real.sin (vertexDefect FD.cwFan pts v / 2)) (G.twoSinHalfK_I v)

set_option maxHeartbeats 600000 in
/-- Soundness of `checkCapGeomCert`! -/
theorem capGeomCert_sound {P : ℕ}
    (C : CapComplex) (FD : CapFanData C) (hFD : checkCapFanData C FD = true)
    (pts : Fin C.n → E3) (G : CapGeomData P C) (W : CapGeomWitness P C)
    (hpi : Mem P Real.pi G.piI)
    (hpts : ∀ v : Fin C.n, Mem3 P (pts v) (G.ptsI v))
    (hfaces_distinct : ∀ fi fj : C.FaceIdx,
      ({C.faces[fi].1, C.faces[fi].2.1, C.faces[fi].2.2} : Finset (Fin C.n)) =
      {C.faces[fj].1, C.faces[fj].2.1, C.faces[fj].2.2} → fi = fj)
    (hc : checkCapGeomCert C FD G W = true) :
    CapGeomSound C FD pts G := by
  unfold checkCapGeomCert checkCapGeomBasic checkCapGeomDefectAt at hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const] at hc
  obtain ⟨⟨⟨hvdist, hfaces⟩, hedges⟩, hdefects⟩ := hc
  have hpts_inj : Function.Injective pts := by
    intro u v heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hd := hvdist u v; simp only [hlt, ↓reduceIte] at hd
      exact ne_of_disjoint3I (hpts u) (hpts v) hd heq
    · have hd := hvdist v u; simp only [hlt, ↓reduceIte] at hd
      exact ne_of_disjoint3I (hpts v) (hpts u) hd heq.symm
  have hface_inj : Function.Injective (C.faceFinset pts) := by
    intro fi fj hfeq
    apply hfaces_distinct
    have himg : Finset.image pts {C.faces[fi].1, C.faces[fi].2.1, C.faces[fi].2.2} =
        Finset.image pts {C.faces[fj].1, C.faces[fj].2.1, C.faces[fj].2.2} := by
      simpa [CapComplex.faceFinset] using hfeq
    exact Finset.image_injective hpts_inj himg
  have hdist_face_all : ∀ fi : C.FaceIdx,
      (0 < dist (pts C.faces[fi].1) (pts C.faces[fi].2.1) ∧
       0 < dist (pts C.faces[fi].2.1) (pts C.faces[fi].2.2) ∧
       0 < dist (pts C.faces[fi].2.2) (pts C.faces[fi].1)) ∧
      (Mem P (dist (pts C.faces[fi].1) (pts C.faces[fi].2.1)) (G.dist3I C.faces[fi].1 C.faces[fi].2.1) ∧
       Mem P (dist (pts C.faces[fi].2.1) (pts C.faces[fi].2.2)) (G.dist3I C.faces[fi].2.1 C.faces[fi].2.2) ∧
       Mem P (dist (pts C.faces[fi].2.2) (pts C.faces[fi].1)) (G.dist3I C.faces[fi].2.2 C.faces[fi].1) ∧
       Mem P (dist (pts C.faces[fi].2.1) (pts C.faces[fi].1)) (G.dist3I C.faces[fi].2.1 C.faces[fi].1) ∧
       Mem P (dist (pts C.faces[fi].2.2) (pts C.faces[fi].2.1)) (G.dist3I C.faces[fi].2.2 C.faces[fi].2.1) ∧
       Mem P (dist (pts C.faces[fi].1) (pts C.faces[fi].2.2)) (G.dist3I C.faces[fi].1 C.faces[fi].2.2)) ∧
      0 < triHeight3D (pts C.faces[fi].1) (pts C.faces[fi].2.1) (pts C.faces[fi].2.2) := by
    intro fi
    set a := C.faces[fi].1
    set b := C.faces[fi].2.1
    set c := C.faces[fi].2.2
    have hf := hfaces fi
    simp only [decide_eq_true_eq] at hf
    obtain ⟨⟨⟨⟨⟨⟨⟨hd1, hd2, hd3, _, _, _, hhsq⟩, hc1⟩, hc2⟩, hc3⟩, hc1r⟩, hc2r⟩, hc3r⟩ := hf
    have hm1 := mem_dist3_of_check (hpts a) (hpts b) hc1
    have hm2 := mem_dist3_of_check (hpts b) (hpts c) hc2
    have hm3 := mem_dist3_of_check (hpts c) (hpts a) hc3
    have hm1r := mem_dist3_of_check (hpts b) (hpts a) hc1r
    have hm2r := mem_dist3_of_check (hpts c) (hpts b) hc2r
    have hm3r := mem_dist3_of_check (hpts a) (hpts c) hc3r
    have hp1 : 0 < dist (pts a) (pts b) := hm1.pos_of_lo_pos hd1
    have hp2 : 0 < dist (pts b) (pts c) := hm2.pos_of_lo_pos hd2
    have hp3 : 0 < dist (pts c) (pts a) := hm3.pos_of_lo_pos hd3
    have hh1 : 0 < triHeight3D (pts a) (pts b) (pts c) := by
      unfold triHeight3D
      apply Real.sqrt_pos.mpr
      have he1 := mem3_sub (hpts b) (hpts a)
      have he2 := mem3_sub (hpts c) (hpts a)
      have hsq_m := ((mem_normSq3I he2).mul (mem_normSq3I he1)).sub (mem_dot3I he2 he1).sq
      have hpos_det : 0 < ‖pts c - pts a‖ ^ 2 * ‖pts b - pts a‖ ^ 2 -
          (inner ℝ (pts c - pts a) (pts b - pts a)) ^ 2 :=
        hsq_m.pos_of_lo_pos hhsq
      have hnorm : ‖pts b - pts a‖ = dist (pts a) (pts b) := by
        rw [dist_comm, dist_eq_norm]
      rw [hnorm] at hpos_det
      rw [div_pow, sub_pos, div_lt_iff₀ (sq_pos_of_pos hp1)]
      linarith
    exact ⟨⟨hp1, hp2, hp3⟩, ⟨hm1, hm2, hm3, hm1r, hm2r, hm3r⟩, hh1⟩
  have hheight_face : ∀ fi : C.FaceIdx,
      0 < triHeight3D (pts C.faces[fi].1) (pts C.faces[fi].2.1) (pts C.faces[fi].2.2) ∧
      0 < triHeight3D (pts C.faces[fi].2.1) (pts C.faces[fi].2.2) (pts C.faces[fi].1) ∧
      0 < triHeight3D (pts C.faces[fi].2.2) (pts C.faces[fi].1) (pts C.faces[fi].2.1) := by
    intro fi
    have h := hdist_face_all fi
    have hh2 := triHeight3D_pos_cyclic h.1.1 h.1.2.1 h.2.2
    have hh3 := triHeight3D_pos_cyclic h.1.2.1 h.1.2.2 hh2
    exact ⟨h.2.2, hh2, hh3⟩
  have hheight_fan : ∀ (v : Fin C.n), C.nRim ≤ v.val → ∀ ab ∈ cyclicPairs (FD.cwFan v),
      0 < triHeight3D (pts ab.1) (pts v) (pts ab.2) := by
    intro v hv ab hab
    obtain ⟨fi, _, hcyc⟩ := ((checkCapFanData_spec hFD).1 v hv).2.2.2.1 ab hab
    have hh := hheight_face fi
    unfold isCyclicTriple at hcyc
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcyc
    rcases hcyc with (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩
    · rw [← h1, ← h2, ← h3]; exact hh.1
    · rw [← h3, ← h1, ← h2]; exact hh.2.2
    · rw [← h2, ← h3, ← h1]; exact hh.2.1
  have hdist_edge : ∀ k : C.EdgeIdx,
      0 < (G.dist3I C.intEdges[k].1 C.intEdges[k].2).lo ∧
      0 < (G.dist3I C.intEdges[k].2 C.intEdges[k].1).lo ∧
      Mem P (dist (pts C.intEdges[k].1) (pts C.intEdges[k].2)) (G.dist3I C.intEdges[k].1 C.intEdges[k].2) ∧
      Mem P (dist (pts C.intEdges[k].2) (pts C.intEdges[k].1)) (G.dist3I C.intEdges[k].2 C.intEdges[k].1) := by
    intro k
    have hk := hedges k
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    exact ⟨hk.1.1.1, hk.1.1.2,
      mem_dist3_of_check (hpts _) (hpts _) hk.1.2,
      mem_dist3_of_check (hpts _) (hpts _) hk.2⟩
  have hdist_adj_mem : ∀ u v : Fin C.n, primalAdj C.intEdges u v →
      Mem P (dist (pts u) (pts v)) (G.dist3I u v) ∧ 0 < (G.dist3I u v).lo := by
    intro u v hadj
    rcases hadj with h | h
    · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h
      let ek : C.EdgeIdx := ⟨k, hk⟩
      have := hdist_edge ek
      have h1 : C.intEdges[ek].1 = u := congrArg Prod.fst heq
      have h2 : C.intEdges[ek].2 = v := congrArg Prod.snd heq
      rw [h1, h2] at this; exact ⟨this.2.2.1, this.1⟩
    · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h
      let ek : C.EdgeIdx := ⟨k, hk⟩
      have := hdist_edge ek
      have h1 : C.intEdges[ek].1 = v := congrArg Prod.fst heq
      have h2 : C.intEdges[ek].2 = u := congrArg Prod.snd heq
      rw [h1, h2] at this; exact ⟨this.2.2.2, this.2.1⟩
  have hdef_all : ∀ v : Fin C.n, C.nRim ≤ v.val →
      Mem P (vertexDefect FD.cwFan pts v) (G.K_I v) ∧
      0 ≤ vertexDefect FD.cwFan pts v ∧
      Mem P (Real.sin (vertexDefect FD.cwFan pts v)) (G.sinK_I v) ∧
      Mem P (1 - Real.cos (vertexDefect FD.cwFan pts v)) (G.omcK_I v) ∧
      Mem P (2 * Real.sin (vertexDefect FD.cwFan pts v / 2)) (G.twoSinHalfK_I v) := by
    intro v hv
    have hd := hdefects v
    simp only [hv, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
    obtain ⟨⟨⟨⟨⟨⟨hlen, hangs_all⟩, hk_sub⟩, ⟨hk0, hkhalf, hkpi⟩⟩, hsin_sub⟩, homc_sub⟩, h2s_sub⟩ := hd
    have hang_sum_m : Mem P ((cyclicPairs (FD.cwFan v)).map fun ab =>
        InnerProductGeometry.angle (pts ab.1 - pts v) (pts ab.2 - pts v)).sum
        (sumIval (W.cornerAngs v)) := by
      refine mem_sumIval (by simp [hlen]) fun i hi => ?_
      simp only [List.length_map] at hi
      have hzip_mem : ((cyclicPairs (FD.cwFan v))[i], (W.cornerAngs v)[i]'(by omega)) ∈
          (cyclicPairs (FD.cwFan v)).zip (W.cornerAngs v) := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [hlen]; omega, by simp⟩
      have hpa := List.all_eq_true.mp hangs_all _ hzip_mem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpa
      obtain ⟨⟨⟨⟨_, _, hLprod_pos⟩, hcL1⟩, hcL2⟩, harc⟩ := hpa
      have hmL1 := mem_dist3_of_check (hpts _) (hpts _) hcL1
      have hmL2 := mem_dist3_of_check (hpts _) (hpts _) hcL2
      have hdot := mem_dot3I (mem3_sub (hpts (cyclicPairs (FD.cwFan v))[i].1) (hpts v))
        (mem3_sub (hpts (cyclicPairs (FD.cwFan v))[i].2) (hpts v))
      have hprod : Mem P (‖pts (cyclicPairs (FD.cwFan v))[i].1 - pts v‖ *
          ‖pts (cyclicPairs (FD.cwFan v))[i].2 - pts v‖)
          ((G.dist3I (cyclicPairs (FD.cwFan v))[i].1 v).mul
            (G.dist3I (cyclicPairs (FD.cwFan v))[i].2 v)) := by
        rw [← dist_eq_norm, ← dist_eq_norm]; exact hmL1.mul hmL2
      have hcos := hdot.div hprod (Or.inl hLprod_pos)
      have harc_m := mem_arccos_of_check G.m hpi hcos harc
      simpa [InnerProductGeometry.angle] using harc_m
    have h2pi_m : Mem P (2 * Real.pi) (Ival.scaleNat 2 G.piI) := by
      simpa using hpi.scaleNat 2
    have hK_m : Mem P (vertexDefect FD.cwFan pts v) (G.K_I v) :=
      mem_of_ivalSub (h2pi_m.sub hang_sum_m) hk_sub
    have hK_nn : 0 ≤ vertexDefect FD.cwFan pts v := hK_m.nonneg_of_lo_nonneg hk0
    have hpi_nn : 0 ≤ G.piI.lo := by have := hK_m.lo_le_hi; omega
    have hsin_m : Mem P (Real.sin (vertexDefect FD.cwFan pts v)) (G.sinK_I v) :=
      mem_of_ivalSub (hK_m.sinOnHalfPi G.m hpi (by omega) hkhalf) hsin_sub
    have homc_m : Mem P (1 - Real.cos (vertexDefect FD.cwFan pts v)) (G.omcK_I v) :=
      mem_of_ivalSub ((mem_one P).sub (hK_m.cosOnZeroPi G.m hpi hk0 hkpi)) homc_sub
    have hhalf_m : Mem P (vertexDefect FD.cwFan pts v / 2) ((G.K_I v).divNat 2) := by
      simpa using hK_m.divNat (by norm_num : 0 < 2)
    have hhalf_lo : 0 ≤ ((G.K_I v).divNat 2).lo := by
      unfold Ival.divNat fdiv; exact Int.ediv_nonneg hk0 (by norm_num)
    have hhalf_hi : 2 * ((G.K_I v).divNat 2).hi ≤ G.piI.lo := by
      have h1 : ((G.K_I v).divNat 2).hi ≤ (G.K_I v).hi := by
        unfold Ival.divNat cdiv; dsimp only
        change ((G.K_I v).hi + 2 - 1) / 2 ≤ (G.K_I v).hi
        have := hK_m.lo_le_hi; omega
      omega
    have h2s_m : Mem P (2 * Real.sin (vertexDefect FD.cwFan pts v / 2)) (G.twoSinHalfK_I v) :=
      mem_of_ivalSub (by simpa using (hhalf_m.sinOnHalfPi G.m hpi (by omega) hhalf_hi).scaleNat 2) h2s_sub
    exact ⟨hK_m, hK_nn, hsin_m, homc_m, h2s_m⟩
  exact ⟨hpi, hpts, hpts_inj, hface_inj,
    fun fi => (hdist_face_all fi).1,
    fun fi => (hdist_face_all fi).2.1,
    hheight_face, hheight_fan,
    fun k => (hdist_edge k).2.2.1.pos_of_lo_pos (hdist_edge k).1,
    hdist_adj_mem,
    fun v hv => (hdef_all v hv).1,
    fun v hv => (hdef_all v hv).2.1,
    fun v hv => (hdef_all v hv).2.2.1,
    fun v hv => (hdef_all v hv).2.2.2.1,
    fun v hv => (hdef_all v hv).2.2.2.2⟩

/-! ## 3. Per-Edge Reference Unfolding Summary & Certificate (`EdgeRefSummary`, `EdgeRefCert`) -/

/-- Compact certified summary for a single directed cut edge `(x, p)` of `C`,
reused across all edge clauses sharing `(x, p)` without re-running the BFS! -/
structure EdgeRefSummary (P : ℕ) (C : CapComplex) where
  x : Fin C.n
  p : Fin C.n
  fR : C.FaceIdx
  fL : C.FaceIdx
  wR : Fin C.n
  wL : Fin C.n
  L_I : Ival P
  aR_I : Ival P
  hR_I : Ival P
  aL_I : Ival P
  hL_I : Ival P
  q0_I : Fin C.n → Pt2I P
  δ0_hi : Fin C.n → ℤ
  piNorm_hi : Fin C.n → ℤ
  dpEx_I : Fin C.n → Ival P
  dxEx_I : Fin C.n → Ival P
  f0Paths : Fin C.n → List C.EdgeIdx
  M_glob_hi? : Option (Fin C.n → ℤ)

/-- Optional global fixed-point witness (only populated for edges that need `M_glob`). -/
structure GlobalFpWitness (P : ℕ) (C : CapComplex) where
  paths : Fin C.n → List (Fin C.n)
  sum_d0_K_I : Ival P
  Θ_cap_I : Ival P
  J_q_hi : Fin C.n → ℤ
  M_cand_hi : Fin C.n → ℤ
  dq_hi : Fin C.n → Fin C.n → ℤ

/-- Single BFS step placing `childF` from already-placed `parentF` across shared directed edge `u → v`
(which appears as `v → u` in `childF` with opposite third vertex `w'`). -/
structure BfsStep (P : ℕ) (C : CapComplex) where
  parentF : C.FaceIdx
  childF : C.FaceIdx
  u : Fin C.n
  v : Fin C.n
  w' : Fin C.n
  cyW : Ival P

/-- One-time certificate verifying `EdgeRefSummary` in the kernel (zero `Nat.sqrt`). -/
structure EdgeRefWitness (P : ℕ) (C : CapComplex) where
  par0 : Fin C.n → Fin C.n
  depth0 : Fin C.n → ℕ
  cy_fR : Ival P
  cy_fL : Ival P
  fanCy : List (Ival P)
  bfsSteps : List (BfsStep P C)
  q0Face : Fin C.n → C.FaceIdx
  glob? : Option (GlobalFpWitness P C)

/-- Look up the 2D value of vertex `v` in a placed face triple `(p1, p2, p3)` corresponding to `C.faces[fi]`. -/
@[expose] def facePt2 {α : Type*} {n : ℕ} (f : Fin n × Fin n × Fin n)
    (tri : α × α × α) (v : Fin n) : α :=
  if v == f.1 then tri.1 else if v == f.2.1 then tri.2.1 else tri.2.2

/-- Build the face triple `(p1, p2, p3)` matching `C.faces[fi]` from 3 vertices `(a, b, c)` and their 2D values. -/
@[expose] def mkFaceTri2 {α : Type*} {n : ℕ} (f : Fin n × Fin n × Fin n)
    (a b _c : Fin n) (pa pb pc : α) : α × α × α :=
  let get (v : Fin n) : α := if v == a then pa else if v == b then pb else pc
  (get f.1, get f.2.1, get f.2.2)

/-- Fold CW `fanWalkRay` in `Ival P` using height witnesses `cys`, returning `(s, pt_s)` pairs
for all spokes in `spokes` (starting from `(s_prev, p_prev)` around center `(x, (0, 0))`). -/
@[expose] def runFanWalkI {P : ℕ} (C : CapComplex) (G : CapGeomData P C) (x : Fin C.n) :
    Fin C.n → Pt2I P → List (Fin C.n) → List (Ival P) → Option (List (Fin C.n × Pt2I P))
  | _, _, [], [] => some []
  | s_prev, p_prev, s_next :: tl, cy :: cys =>
    let L := G.dist3I s_prev x
    if checkPlaceThird2DCy (G.ptsI s_prev) (G.ptsI x) (G.ptsI s_next) L cy then
      let p_next := placeThird2DI (G.ptsI s_prev) (G.ptsI x) (G.ptsI s_next) p_prev (Ival.zero P, Ival.zero P) L cy
      match runFanWalkI C G x s_next p_next tl cys with
      | none => none
      | some rest => some ((s_next, p_next) :: rest)
    else none
  | _, _, _, _ => none

/-- Fold `bfsSteps` to place all face triples in `Ival P` (only writing into `none` slots so
no already-placed face is ever overwritten!). -/
@[expose] def runBfsStepsI {P : ℕ} (C : CapComplex) (G : CapGeomData P C) :
    List (BfsStep P C) → List (Option (Pt2I P × Pt2I P × Pt2I P)) →
    Option (List (Option (Pt2I P × Pt2I P × Pt2I P)))
  | [], placed => some placed
  | st :: rest, placed =>
    match placed.getD st.parentF.val none, placed.getD st.childF.val none with
    | some pTri, none =>
      let fP := C.faces[st.parentF]
      let fC := C.faces[st.childF]
      let pv := facePt2 fP pTri st.v
      let pu := facePt2 fP pTri st.u
      let L := G.dist3I st.v st.u
      if hasDirEdge fP st.u st.v &&
         isCyclicTriple fC st.v st.u st.w' &&
         checkPlaceThird2DCy (G.ptsI st.v) (G.ptsI st.u) (G.ptsI st.w') L st.cyW then
        let pw' := placeThird2DI (G.ptsI st.v) (G.ptsI st.u) (G.ptsI st.w') pv pu L st.cyW
        let cTri := mkFaceTri2 fC st.v st.u st.w' pv pu pw'
        runBfsStepsI C G rest (placed.set st.childF.val (some cTri))
      else none
    | _, _ => none

/-- Check that `par0` with `depth0` is a valid `CapComplex.IsRimForest`! -/
@[expose] def checkRimForest (C : CapComplex) (par0 : Fin C.n → Fin C.n) (depth0 : Fin C.n → ℕ) : Bool :=
  let adjInt (u v : Fin C.n) : Bool :=
    C.intEdges.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)
  (List.finRange C.n).all fun v =>
    if v.val < C.nRim then
      (par0 v == v) && (depth0 v == 0)
    else
      adjInt v (par0 v) && decide (depth0 (par0 v) + 1 = depth0 v ∧ depth0 v < C.n)

lemma isRimForest_of_check {C : CapComplex} {par0 : Fin C.n → Fin C.n} {depth0 : Fin C.n → ℕ}
    (hc : checkRimForest C par0 depth0 = true) : C.IsRimForest par0 := by
  unfold checkRimForest at hc
  simp only [List.all_eq_true, List.mem_finRange, forall_const] at hc
  have hrim : ∀ v : Fin C.n, v.val < C.nRim → par0 v = v ∧ depth0 v = 0 := by
    intro v hv
    have h := hc v; simp only [hv, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
    exact h
  have hint : ∀ v : Fin C.n, C.nRim ≤ v.val →
      primalAdj C.intEdges v (par0 v) ∧ depth0 (par0 v) + 1 = depth0 v ∧ depth0 v < C.n := by
    intro v hv
    have hlt : ¬ (v.val < C.nRim) := by omega
    have h := hc v
    simp only [hlt, ↓reduceIte, Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    refine ⟨?_, h.2.1, h.2.2⟩
    rcases h.1 with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · left; have : e = (v, par0 v) := Prod.ext h1 h2; rwa [← this]
    · right; have : e = (par0 v, v) := Prod.ext h1 h2; rwa [← this]
  refine ⟨fun v hv => (hrim v hv).1, fun v hv => (hint v hv).1, fun v => ?_⟩
  have hiter : ∀ (d : ℕ) (w : Fin C.n), depth0 w = d → (par0^[d] w).val < C.nRim := by
    intro d; induction d with
    | zero =>
      intro w hd0
      by_contra hge
      have := (hint w (Nat.le_of_not_lt hge)).2.1; omega
    | succ d ih =>
      intro w hd
      have hge : C.nRim ≤ w.val := by
        by_contra hlt; have := (hrim w (Nat.lt_of_not_le hlt)).2; omega
      have hpar_d := (hint w hge).2.1
      rw [Function.iterate_succ_apply]
      exact ih (par0 w) (by omega)
  by_cases hv : v.val < C.nRim
  · exact ⟨0, Nat.zero_lt_of_lt v.isLt, by simpa using hv⟩
  · exact ⟨depth0 v, (hint v (Nat.le_of_not_lt hv)).2.2, hiter (depth0 v) v rfl⟩

/-- Check that `f0Paths w` contains every edge on `w`'s ancestry path to the rim in `par0`. -/
@[expose] def checkF0Path (C : CapComplex) (par0 : Fin C.n → Fin C.n) :
    ℕ → Fin C.n → List C.EdgeIdx → Bool
  | 0, w, _ => decide (w.val < C.nRim)
  | fuel + 1, w, path =>
    if w.val < C.nRim then true
    else
      let pw := par0 w
      path.any (fun k =>
        let e := C.intEdges[k]
        (e.1 == w && e.2 == pw) || (e.1 == pw && e.2 == w)) &&
      checkF0Path C par0 fuel pw path

lemma mem_f0Path_of_check {C : CapComplex} {par0 : Fin C.n → Fin C.n}
    (hrim0 : C.IsRimForest par0) {w : Fin C.n} {path : List C.EdgeIdx}
    (hc : checkF0Path C par0 C.n w path = true) :
    ∀ k : C.EdgeIdx, isCutEdgeOnPath C par0 w k → k ∈ path := by
  have haux : ∀ (fuel : ℕ) (u : Fin C.n),
      checkF0Path C par0 fuel u path = true →
      ∀ (v : Fin C.n), C.nRim ≤ v.val → FinGraph.IsAncestor C.rimVerts par0 v u →
        ∀ k : C.EdgeIdx, (C.intEdges[k] = (v, par0 v) ∨ C.intEdges[k] = (par0 v, v)) →
        k ∈ path := by
    intro fuel; induction fuel with
    | zero =>
      intro u hu v hv hanc
      unfold checkF0Path at hu; simp only [decide_eq_true_eq] at hu
      exfalso
      have := isAncestor_int_of_int hrim0 hv hanc; omega
    | succ fuel ih =>
      intro u hu v hv hanc k hk_end
      unfold checkF0Path at hu
      by_cases huR : u.val < C.nRim
      · exfalso; have := isAncestor_int_of_int hrim0 hv hanc; omega
      · simp only [huR, ↓reduceIte, Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hu
        rcases Relation.ReflTransGen.cases_head hanc with rfl | ⟨c, ⟨_, rfl⟩, hcu⟩
        · obtain ⟨k', hk'_mem, hk'_eq⟩ := hu.1
          have heq_e : C.intEdges[k'] = C.intEdges[k] ∨
              (C.intEdges[k'].1 = C.intEdges[k].2 ∧ C.intEdges[k'].2 = C.intEdges[k].1) := by
            rcases hk'_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hk_end with he | he
            · left; rw [he]; exact Prod.ext h1 h2
            · right; rw [he]; exact ⟨h1, h2⟩
            · right; rw [he]; exact ⟨h1, h2⟩
            · left; rw [he]; exact Prod.ext h1 h2
          -- Use `C.intEdges_nodup` and `C.intEdges_lt` to deduce `k' = k`!
          have hk_eq : k' = k := by
            rcases heq_e with he | ⟨h1, h2⟩
            · exact Fin.ext ((List.Nodup.getElem_inj_iff C.intEdges_nodup).mp he)
            · exfalso
              have hlt1 := C.intEdges_lt C.intEdges[k'] (List.getElem_mem k'.isLt)
              have hlt2 := C.intEdges_lt C.intEdges[k] (List.getElem_mem k.isLt)
              rw [h1, h2] at hlt1
              exact lt_asymm hlt1 hlt2
          exact hk_eq ▸ hk'_mem
        · exact ih (par0 u) hu.2 v hv hcu k hk_end
  intro k hk
  rcases hk with ⟨h1, h2, hanc⟩ | ⟨h1, h2, hanc⟩
  · exact haux C.n w hc C.intEdges[k].1 h1 hanc k (Or.inl (Prod.ext rfl h2.symm))
  · exact haux C.n w hc C.intEdges[k].2 h1 hanc k (Or.inr (Prod.ext h2.symm rfl))

/-- Check a `GlobalFpWitness` against an `EdgeRefSummary` (pure kernel, zero `Nat.sqrt`). -/
@[expose] def checkGlobalFpWitness {P : ℕ} (C : CapComplex) (G : CapGeomData P C)
    (S : EdgeRefSummary P C) (gw : GlobalFpWitness P C) (M_g : Fin C.n → ℤ) : Bool :=
  let intVerts := (List.finRange C.n).filter fun v => decide (C.nRim ≤ v.val)
  let adjInt (u v : Fin C.n) : Bool :=
    C.intEdges.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)
  let sumD0Calc := sumIval (intVerts.map fun w => Ival.scaleNat (S.f0Paths w).length (G.K_I w))
  let thCapCalc := sumIval (intVerts.map fun w => G.K_I w)
  let sinGlob := Ival.scaleNat 2 ((gw.sum_d0_K_I.divNat 2).sinOnHalfPi G.m)
  let globBoundsOk :=
    ivalSub sumD0Calc gw.sum_d0_K_I &&
    decide (0 ≤ gw.sum_d0_K_I.lo ∧ gw.sum_d0_K_I.hi ≤ G.piI.lo ∧
      2 * (gw.sum_d0_K_I.divNat 2).hi ≤ G.piI.lo) &&
    ivalSub thCapCalc gw.Θ_cap_I
  let dqOk := intVerts.all fun u =>
    intVerts.all fun w =>
      if u.val < w.val then
        (gw.dq_hi w u == gw.dq_hi u w) && checkDist2Le (S.q0_I w) (S.q0_I u) (gw.dq_hi w u)
      else true
  let jqOk :=
    let s2P : ℤ := (2 : ℤ) ^ P
    intVerts.all fun u =>
      let num : ℤ := (intVerts.filter fun w => w != u).foldl (fun acc w =>
        acc + (G.K_I w).hi * (gw.dq_hi w u + S.δ0_hi w + S.δ0_hi u)) 0
      decide (0 ≤ gw.J_q_hi u ∧ num ≤ gw.J_q_hi u * s2P)
  let totalKM := sumIval (intVerts.map fun w => (G.K_I w).mul (Ival.pt P (gw.M_cand_hi w)))
  let pathsAndContractionOk := intVerts.all fun z =>
    let p := gw.paths z
    let pOk :=
      p.all (fun u => decide (C.nRim ≤ u.val)) &&
      (p.head? == some S.x) &&
      (p.getLast? == some z) &&
      (List.range (p.length - 1)).all (fun i => adjInt (p.getD i S.x) (p.getD (i + 1) S.x))
    let onAnc : Bool := match p with
      | _ :: v1 :: _ => decide (memFace v1 C.faces[S.fR])
      | _ => false
    let jvs : List (Fin C.n) := match p with
      | [] => [S.x]
      | [_] => [S.x]
      | _ :: tl => if onAnc then tl else p
    let edgeSum := sumIval ((List.range (p.length - 1)).map fun i =>
      if i == 0 && onAnc then Ival.zero P
      else sinGlob.mul (G.dist3I (p.getD i S.x) (p.getD (i + 1) S.x)))
    let jumpConst := sumIval (jvs.map fun u => Ival.pt P (gw.J_q_hi u + 2 * S.δ0_hi u))
    let jumpLin := sumIval (jvs.map fun u =>
      ((gw.Θ_cap_I.sub (G.K_I u)).mul (Ival.pt P (gw.M_cand_hi u))).add
        (totalKM.sub ((G.K_I u).mul (Ival.pt P (gw.M_cand_hi u)))))
    let totalRhs := (edgeSum.add jumpConst).add jumpLin
    pOk && decide (0 < gw.M_cand_hi z ∧ totalRhs.hi < gw.M_cand_hi z ∧
      gw.M_cand_hi z + S.δ0_hi z ≤ M_g z)
  globBoundsOk && dqOk && jqOk && pathsAndContractionOk

/-- Master pure-kernel check certifying an `EdgeRefSummary` via `EdgeRefWitness` (zero `Nat.sqrt`). -/
@[expose] def checkEdgeRefCert {P : ℕ} (C : CapComplex) (FD : CapFanData C)
    (G : CapGeomData P C) (S : EdgeRefSummary P C) (W : EdgeRefWitness P C) : Bool :=
  let intVerts := (List.finRange C.n).filter fun v => decide (C.nRim ≤ v.val)
  let basicOk :=
    decide (C.nRim ≤ S.x.val) &&
    (FD.dirEdgeFace S.p S.x == some S.fR) &&
    (FD.dirEdgeFace S.x S.p == some S.fL) &&
    isCyclicTriple C.faces[S.fR] S.p S.x S.wR &&
    isCyclicTriple C.faces[S.fL] S.x S.p S.wL &&
    ivalSub (G.dist3I S.p S.x) S.L_I &&
    decide (0 < S.L_I.lo ∧ 0 < (G.dist3I S.p S.x).lo ∧ 0 < (G.dist3I S.x S.p).lo) &&
    checkPlaceThird2DCy (G.ptsI S.p) (G.ptsI S.x) (G.ptsI S.wR) (G.dist3I S.p S.x) W.cy_fR &&
    checkPlaceThird2DCy (G.ptsI S.x) (G.ptsI S.p) (G.ptsI S.wL) (G.dist3I S.x S.p) W.cy_fL
  let px2 : Pt2I P := (Ival.zero P, Ival.zero P)
  let pp2 : Pt2I P := (G.dist3I S.p S.x, Ival.zero P)
  let pwR := placeThird2DI (G.ptsI S.p) (G.ptsI S.x) (G.ptsI S.wR) pp2 px2 (G.dist3I S.p S.x) W.cy_fR
  let pwL := placeThird2DI (G.ptsI S.x) (G.ptsI S.p) (G.ptsI S.wL) px2 pp2 (G.dist3I S.x S.p) W.cy_fL
  let shapeOk :=
    ivalSub pwR.1 S.aR_I && ivalSub pwR.2.neg S.hR_I &&
    ivalSub pwL.1 S.aL_I && ivalSub pwL.2 S.hL_I
  let par0Ok := checkRimForest C W.par0 W.depth0 &&
    intVerts.all fun w => checkF0Path C W.par0 C.n w (S.f0Paths w)
  let rot := rotateAfter (FD.cwFan S.x) S.p
  let fanRes := runFanWalkI C G S.x S.p pp2 rot W.fanCy
  let initPlaced : List (Option (Pt2I P × Pt2I P × Pt2I P)) :=
    (List.replicate C.faces.length none).set S.fR.val
      (some (mkFaceTri2 C.faces[S.fR] S.p S.x S.wR pp2 px2 pwR))
  let bfsRes := runBfsStepsI C G W.bfsSteps initPlaced
  let bfsCoverOk :=
    C.intEdges.all fun e =>
      if W.par0 e.1 == e.2 || W.par0 e.2 == e.1 then true
      else
        match FD.dirEdgeFace e.1 e.2, FD.dirEdgeFace e.2 e.1 with
        | some f1, some f2 =>
          W.bfsSteps.any fun st =>
            (st.parentF == f1 && st.childF == f2 &&
              ((st.u == e.1 && st.v == e.2) || (st.u == e.2 && st.v == e.1))) ||
            (st.parentF == f2 && st.childF == f1 &&
              ((st.u == e.1 && st.v == e.2) || (st.u == e.2 && st.v == e.1)))
        | _, _ => false
  let restOk :=
    match fanRes, bfsRes with
    | some fanPts, some placed =>
      let allPlaced := (List.finRange C.faces.length).all fun fi => (placed.getD fi.val none).isSome
      let q0Ok := intVerts.all fun v =>
        if v == S.x then pt2Sub px2 (S.q0_I v)
        else
          match fanPts.find? (fun sp => sp.1 == v) with
          | some sp => pt2Sub sp.2 (S.q0_I v)
          | none =>
            let fi := W.q0Face v
            decide (memFace v C.faces[fi]) &&
            match placed.getD fi.val none with
            | none => false
            | some tri => pt2Sub (facePt2 C.faces[fi] tri v) (S.q0_I v)
      let deltaOk :=
        intVerts.all (fun v => decide (0 ≤ S.δ0_hi v)) &&
        (C.faces.zip placed).all fun fp =>
          let f := fp.1
          match fp.2 with
          | none => false
          | some tri =>
            (decide (f.1.val < C.nRim) || checkDist2Le tri.1 (S.q0_I f.1) (S.δ0_hi f.1)) &&
            (decide (f.2.1.val < C.nRim) || checkDist2Le tri.2.1 (S.q0_I f.2.1) (S.δ0_hi f.2.1)) &&
            (decide (f.2.2.val < C.nRim) || checkDist2Le tri.2.2 (S.q0_I f.2.2) (S.δ0_hi f.2.2))
      let normAndDispOk := intVerts.all fun v =>
        let qv := S.q0_I v
        let dpCalc := ((G.sinK_I v).mul qv.1).sub ((G.omcK_I v).mul qv.2)
        let dxCalc := ((G.omcK_I v).mul qv.1).add ((G.sinK_I v).mul qv.2)
        checkNorm2Le qv (S.piNorm_hi v) &&
        ivalSub dpCalc (S.dpEx_I v) &&
        ivalSub dxCalc (S.dxEx_I v)
      let globOk :=
        match S.M_glob_hi?, W.glob? with
        | none, _ => true
        | some M_g, some gw => checkGlobalFpWitness C G S gw M_g
        | some _, none => false
      allPlaced && q0Ok && deltaOk && normAndDispOk && globOk
    | _, _ => false
  basicOk && shapeOk && par0Ok && bfsCoverOk && restOk

/-- Abstract semantic soundness bundle for an `EdgeRefSummary`, consumed by `EdgeClauseCert`! -/
structure EdgeRefSound {P : ℕ} (C : CapComplex) (FD : CapFanData C)
    (pts : Fin C.n → E3) (G : CapGeomData P C) (S : EdgeRefSummary P C) : Prop where
  hx : C.nRim ≤ S.x.val
  hfR : FD.dirEdgeFace S.p S.x = some S.fR
  hfL : FD.dirEdgeFace S.x S.p = some S.fL
  hcycR : isCyclicTriple C.faces[S.fR] S.p S.x S.wR = true
  hcycL : isCyclicTriple C.faces[S.fL] S.x S.p S.wL = true
  hL_m : Mem P (dist (pts S.p) (pts S.x)) S.L_I
  haR_m : Mem P ((placeThird2D (pts S.p) (pts S.x) (pts S.wR) (mkE2 (dist (pts S.p) (pts S.x)) 0) (mkE2 0 0)) 0) S.aR_I
  hhR_m : Mem P (-(placeThird2D (pts S.p) (pts S.x) (pts S.wR) (mkE2 (dist (pts S.p) (pts S.x)) 0) (mkE2 0 0)) 1) S.hR_I
  haL_m : Mem P ((placeThird2D (pts S.x) (pts S.p) (pts S.wL) (mkE2 0 0) (mkE2 (dist (pts S.p) (pts S.x)) 0)) 0) S.aL_I
  hhL_m : Mem P ((placeThird2D (pts S.x) (pts S.p) (pts S.wL) (mkE2 0 0) (mkE2 (dist (pts S.p) (pts S.x)) 0)) 1) S.hL_I
  hexists :
    ∃ (par0 : Fin C.n → Fin C.n) (hrim0 : C.IsRimForest par0)
      (U0 : C.FaceIdx → Fin C.n → E2) (q0 : Fin C.n → E2),
      IsRefUnfolding C FD pts par0 U0 ∧
      U0 S.fR S.x = mkE2 0 0 ∧
      U0 S.fR S.p = mkE2 (dist (pts S.p) (pts S.x)) 0 ∧
      U0 S.fR S.wR = placeThird2D (pts S.p) (pts S.x) (pts S.wR) (mkE2 (dist (pts S.p) (pts S.x)) 0) (mkE2 0 0) ∧
      (∀ v : Fin C.n, C.nRim ≤ v.val → Mem2 P (q0 v) (S.q0_I v)) ∧
      (∀ v : Fin C.n, C.nRim ≤ v.val → 0 ≤ S.δ0_hi v) ∧
      (∀ v : Fin C.n, C.nRim ≤ v.val → ∀ fi : C.FaceIdx, memFace v C.faces[fi] →
        ‖U0 fi v - q0 v‖ ≤ (S.δ0_hi v : ℝ) / (2 : ℝ) ^ P) ∧
      (∀ v : Fin C.n, C.nRim ≤ v.val → ‖q0 v‖ ≤ (S.piNorm_hi v : ℝ) / (2 : ℝ) ^ P) ∧
      (∀ v : Fin C.n, C.nRim ≤ v.val →
        Mem P (Real.sin (vertexDefect FD.cwFan pts v) * (q0 v 0) -
          (1 - Real.cos (vertexDefect FD.cwFan pts v)) * (q0 v 1)) (S.dpEx_I v) ∧
        Mem P ((1 - Real.cos (vertexDefect FD.cwFan pts v)) * (q0 v 0) +
          Real.sin (vertexDefect FD.cwFan pts v) * (q0 v 1)) (S.dxEx_I v)) ∧
      (∀ (pre rest : List (Fin C.n)) (z : Fin C.n),
        rotateAfter (FD.cwFan S.x) S.p = pre ++ z :: rest →
        C.nRim ≤ z.val →
        q0 z = (fanWalkRay (pts S.x) (mkE2 0 0) (pts S.p) (mkE2 (dist (pts S.p) (pts S.x)) 0)
          (pre.map pts ++ [pts z])).2) ∧
      (∀ (w : Fin C.n), C.nRim ≤ w.val → ∀ k : C.EdgeIdx,
        isCutEdgeOnPath C par0 w k → k ∈ S.f0Paths w) ∧
      (∀ M_g : Fin C.n → ℤ, S.M_glob_hi? = some M_g →
        ∀ (φ : Finset E3 → E3 → E2) (par : Fin C.n → Fin C.n) (Tstar : Finset C.EdgeIdx),
          IsDevelopment (C.faceFinsets pts) φ → ¬ Overlaps (C.faceFinsets pts) φ →
          (∀ fi : C.FaceIdx, 0 < det2 (φ (C.faceFinset pts fi) (pts C.faces[fi].1))
                                      (φ (C.faceFinset pts fi) (pts C.faces[fi].2.1))
                                      (φ (C.faceFinset pts fi) (pts C.faces[fi].2.2))) →
          C.IsRimForest par → C.dualGraph.Connected Tstar →
          (∀ k ∈ Tstar, Hinged φ (C.faceFinset pts (C.face1 k)) (C.faceFinset pts (C.face2 k))) →
          (∀ k : C.EdgeIdx, k ∉ Tstar ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1) →
          (∀ v : Fin C.n, memFace v C.faces[S.fR] → φ (C.faceFinset pts S.fR) (pts v) = U0 S.fR v) →
          ∀ z : Fin C.n, C.nRim ≤ z.val →
            ‖uPreOf C FD pts φ par z - q0 z‖ ≤ (M_g z : ℝ) / (2 : ℝ) ^ P)

private lemma facePt2_mkFaceTri2 {α : Type*} {n : ℕ} {f : Fin n × Fin n × Fin n}
    {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hcyc : isCyclicTriple f a b c = true) (pa pb pc : α) :
    facePt2 f (mkFaceTri2 f a b c pa pb pc) a = pa ∧
    facePt2 f (mkFaceTri2 f a b c pa pb pc) b = pb ∧
    facePt2 f (mkFaceTri2 f a b c pa pb pc) c = pc := by
  unfold isCyclicTriple at hcyc
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcyc
  unfold facePt2 mkFaceTri2
  rcases hcyc with (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩ <;>
    rw [h1, h2, h3] <;> simp [hab, hab.symm, hbc, hbc.symm, hca, hca.symm]

private lemma det2_mkFaceTri2 {n : ℕ} {f : Fin n × Fin n × Fin n}
    {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hcyc : isCyclicTriple f a b c = true) (pa pb pc : E2) :
    det2 (mkFaceTri2 f a b c pa pb pc).1 (mkFaceTri2 f a b c pa pb pc).2.1
      (mkFaceTri2 f a b c pa pb pc).2.2 = det2 pa pb pc := by
  unfold isCyclicTriple at hcyc
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcyc
  unfold mkFaceTri2
  rcases hcyc with (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩ <;>
    rw [h1, h2, h3] <;> simp [hab, hab.symm, hbc, hbc.symm, hca, hca.symm] <;> (unfold det2; ring)

private lemma mem_face_dist_eq_of_isCyclicTriple {n : ℕ} {f : Fin n × Fin n × Fin n}
    {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hcyc : isCyclicTriple f a b c = true)
    (pts : Fin n → E3) (pa pb pc : E2)
    (h1 : dist pa pb = dist (pts a) (pts b))
    (h2 : dist pb pc = dist (pts b) (pts c))
    (h3 : dist pc pa = dist (pts c) (pts a)) :
    ∀ u v : Fin n, memFace u f → memFace v f →
      dist (facePt2 f (mkFaceTri2 f a b c pa pb pc) u)
           (facePt2 f (mkFaceTri2 f a b c pa pb pc) v) = dist (pts u) (pts v) := by
  have hget := facePt2_mkFaceTri2 hab hbc hca hcyc pa pb pc
  have hmem : ∀ z : Fin n, memFace z f → z = a ∨ z = b ∨ z = c := by
    intro z hz
    unfold isCyclicTriple at hcyc; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcyc
    unfold memFace at hz
    rcases hcyc with (⟨⟨e1, e2⟩, e3⟩ | ⟨⟨e1, e2⟩, e3⟩) | ⟨⟨e1, e2⟩, e3⟩
    · rw [e1, e2, e3] at hz; exact hz
    · rw [e1, e2, e3] at hz; rcases hz with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h
    · rw [e1, e2, e3] at hz; rcases hz with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h)
  intro u v hu hv
  rcases hmem u hu with rfl | rfl | rfl <;> rcases hmem v hv with rfl | rfl | rfl
  · simp [hget.1]
  · rw [hget.1, hget.2.1, h1]
  · rw [hget.1, hget.2.2, dist_comm, h3, dist_comm]
  · rw [hget.2.1, hget.1, dist_comm, h1, dist_comm]
  · simp [hget.2.1]
  · rw [hget.2.1, hget.2.2, h2]
  · rw [hget.2.2, hget.1, h3]
  · rw [hget.2.2, hget.2.1, dist_comm, h2, dist_comm]
  · simp [hget.2.2]

private lemma runFanWalkI_sound {P : ℕ} (C : CapComplex) (G : CapGeomData P C)
    (pts : Fin C.n → E3) (hG_pts : ∀ v, Mem3 P (pts v) (G.ptsI v))
    (x : Fin C.n) :
    ∀ (spokes : List (Fin C.n)) (cys : List (Ival P))
      (s_prev : Fin C.n) (p_prev : E2) (p_prev_I : Pt2I P)
      (fanPts : List (Fin C.n × Pt2I P)),
      Mem2 P p_prev p_prev_I →
      (∀ s ∈ s_prev :: spokes, Mem P (dist (pts s) (pts x)) (G.dist3I s x)) →
      runFanWalkI C G x s_prev p_prev_I spokes cys = some fanPts →
      (fanPts.map Prod.fst) = spokes ∧
      (∀ (pre rest : List (Fin C.n)) (z : Fin C.n),
        spokes = pre ++ z :: rest →
        ∃ ptI, (z, ptI) ∈ fanPts ∧
          Mem2 P (fanWalkRay (pts x) (mkE2 0 0) (pts s_prev) p_prev (pre.map pts ++ [pts z])).2 ptI)
  | [], [], _, _, _, fanPts, _, _, hrun => by
    unfold runFanWalkI at hrun
    have hEq := Option.some.inj hrun; subst hEq
    refine ⟨rfl, fun pre rest z hsp => ?_⟩
    cases pre <;> simp at hsp
  | [], _ :: _, _, _, _, _, _, _, hrun => by unfold runFanWalkI at hrun; cases hrun
  | _ :: _, [], _, _, _, _, _, _, hrun => by unfold runFanWalkI at hrun; cases hrun
  | s_next :: tl, cy :: cys, s_prev, p_prev, p_prev_I, fanPts, hp_m, hdist, hrun => by
    unfold runFanWalkI at hrun
    dsimp only at hrun
    split_ifs at hrun with hchk
    · cases hrec : runFanWalkI C G x s_next
        (placeThird2DI (G.ptsI s_prev) (G.ptsI x) (G.ptsI s_next) p_prev_I (Ival.zero P, Ival.zero P)
          (G.dist3I s_prev x) cy) tl cys with
      | none => rw [hrec] at hrun; cases hrun
      | some restPts =>
        rw [hrec] at hrun
        have hEq := Option.some.inj hrun; subst hEq
        have hzero_m : Mem2 P (mkE2 0 0) (Ival.zero P, Ival.zero P) := by
          unfold Mem2; simp [mem_zero]
        have hpnext_m := mem2_placeThird2D_of_check (hG_pts s_prev) (hG_pts x) (hG_pts s_next)
          hp_m hzero_m (hdist s_prev (List.mem_cons_self ..)) hchk
        have ih := runFanWalkI_sound C G pts hG_pts x tl cys s_next
          (placeThird2D (pts s_prev) (pts x) (pts s_next) p_prev (mkE2 0 0))
          (placeThird2DI (G.ptsI s_prev) (G.ptsI x) (G.ptsI s_next) p_prev_I (Ival.zero P, Ival.zero P)
            (G.dist3I s_prev x) cy)
          restPts hpnext_m (fun s hs => hdist s (List.mem_cons_of_mem s_prev hs)) hrec
        refine ⟨by simp [ih.1], fun pre rest z hsp => ?_⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hsp
          rcases hsp with ⟨rfl, rfl⟩
          exact ⟨_, List.mem_cons_self .., by simpa [fanWalkRay] using hpnext_m⟩
        | cons a pre' =>
          simp only [List.cons_append, List.cons.injEq] at hsp
          rcases hsp with ⟨rfl, htl⟩
          obtain ⟨ptI, hpt_mem, hpt_m⟩ := ih.2 pre' rest z htl
          exact ⟨ptI, List.mem_cons_of_mem _ hpt_mem, by simpa [fanWalkRay] using hpt_m⟩

/-- Exact real fold mirroring `runBfsStepsI` to construct `U0` along `bfsSteps`. -/
private noncomputable def runBfsStepsReal {P : ℕ} (C : CapComplex) (pts : Fin C.n → E3) :
    List (BfsStep P C) → List (Option (E2 × E2 × E2)) → List (Option (E2 × E2 × E2))
  | [], placed => placed
  | st :: rest, placed =>
    match placed.getD st.parentF.val none, placed.getD st.childF.val none with
    | some pTri, none =>
      let fP := C.faces[st.parentF]
      let fC := C.faces[st.childF]
      let pv := facePt2 fP pTri st.v
      let pu := facePt2 fP pTri st.u
      let pw' := placeThird2D (pts st.v) (pts st.u) (pts st.w') pv pu
      let cTri := mkFaceTri2 fC st.v st.u st.w' pv pu pw'
      runBfsStepsReal C pts rest (placed.set st.childF.val (some cTri))
    | _, _ => placed

private lemma list_getD_set_eq {α : Type*} (l : List α) (i : ℕ) (v d : α) (hi : i < l.length) :
    (l.set i v).getD i d = v := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]

private lemma list_getD_set_ne {α : Type*} (l : List α) (i j : ℕ) (v d : α) (hne : i ≠ j) :
    (l.set i v).getD j d = l.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

set_option maxHeartbeats 1600000 in
/-- **Soundness of `checkEdgeRefCert`**:
Verifying `checkEdgeRefCert C FD G S W = true` in the kernel certifies `EdgeRefSound C FD pts G S`! -/
theorem edgeRefCert_sound {P : ℕ}
    (C : CapComplex) (FD : CapFanData C) (hFD : checkCapFanData C FD = true)
    (pts : Fin C.n → E3) (G : CapGeomData P C) (hG : CapGeomSound C FD pts G)
    (S : EdgeRefSummary P C) (W : EdgeRefWitness P C)
    (hc : checkEdgeRefCert C FD G S W = true) :
    EdgeRefSound C FD pts G S := by
  classical
  have hFDspec := checkCapFanData_spec hFD
  unfold checkEdgeRefCert at hc
  dsimp only at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hbasic, hshape⟩, hpar0⟩, hbfsCov⟩, hrest⟩ := hc
  simp only [beq_iff_eq, decide_eq_true_eq] at hbasic hshape
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hx_int, hfR⟩, hfL⟩, hcycR⟩, hcycL⟩, hL_sub⟩, ⟨hL_pos, hdpx_pos, hdxp_pos⟩⟩, hcyR⟩, hcyL⟩ := hbasic
  obtain ⟨⟨⟨haR_sub, hhR_sub⟩, haL_sub⟩, hhL_sub⟩ := hshape
  -- Distance `dist (pts p) (pts x)` enclosed in `G.dist3I S.p S.x` and `S.L_I`
  have hdist_px_m : Mem P (dist (pts S.p) (pts S.x)) (G.dist3I S.p S.x) := by
    have hm := hG.hdist_face_mem S.fR
    unfold isCyclicTriple at hcycR
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcycR
    rcases hcycR with (⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, _⟩, h3⟩) | ⟨⟨_, h2⟩, h3⟩
    · rw [← h1, ← h2]; exact hm.1
    · rw [← h3, ← h1]; exact hm.2.2.1
    · rw [← h2, ← h3]; exact hm.2.1
  have hdist_xp_m : Mem P (dist (pts S.x) (pts S.p)) (G.dist3I S.x S.p) := by
    have hm := hG.hdist_face_mem S.fL
    unfold isCyclicTriple at hcycL
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcycL
    rcases hcycL with (⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, _⟩, h3⟩) | ⟨⟨_, h2⟩, h3⟩
    · rw [← h1, ← h2]; exact hm.1
    · rw [← h3, ← h1]; exact hm.2.2.1
    · rw [← h2, ← h3]; exact hm.2.1
  have hL_m : Mem P (dist (pts S.p) (pts S.x)) S.L_I := mem_of_ivalSub hdist_px_m hL_sub
  let L_R := dist (pts S.p) (pts S.x)
  let px2R : E2 := mkE2 0 0
  let pp2R : E2 := mkE2 L_R 0
  let pwRR : E2 := placeThird2D (pts S.p) (pts S.x) (pts S.wR) pp2R px2R
  let pwLR : E2 := placeThird2D (pts S.x) (pts S.p) (pts S.wL) px2R pp2R
  have hpx2_m : Mem2 P px2R (Ival.zero P, Ival.zero P) := by unfold Mem2; simp [px2R, mem_zero]
  have hpp2_m : Mem2 P pp2R (G.dist3I S.p S.x, Ival.zero P) := by unfold Mem2; simp [pp2R, L_R, hdist_px_m, mem_zero]
  have hpwR_m : Mem2 P pwRR (placeThird2DI (G.ptsI S.p) (G.ptsI S.x) (G.ptsI S.wR)
      (G.dist3I S.p S.x, Ival.zero P) (Ival.zero P, Ival.zero P) (G.dist3I S.p S.x) W.cy_fR) :=
    mem2_placeThird2D_of_check (hG.hpts _) (hG.hpts _) (hG.hpts _) hpp2_m hpx2_m hdist_px_m hcyR
  have hpwL_m : Mem2 P pwLR (placeThird2DI (G.ptsI S.x) (G.ptsI S.p) (G.ptsI S.wL)
      (Ival.zero P, Ival.zero P) (G.dist3I S.p S.x, Ival.zero P) (G.dist3I S.x S.p) W.cy_fL) :=
    mem2_placeThird2D_of_check (hG.hpts _) (hG.hpts _) (hG.hpts _) hpx2_m hpp2_m hdist_xp_m hcyL
  have haR_m : Mem P (pwRR 0) S.aR_I := mem_of_ivalSub hpwR_m.1 haR_sub
  have hhR_m : Mem P (-pwRR 1) S.hR_I := mem_of_ivalSub hpwR_m.2.neg hhR_sub
  have haL_m : Mem P (pwLR 0) S.aL_I := mem_of_ivalSub hpwL_m.1 haL_sub
  have hhL_m : Mem P (pwLR 1) S.hL_I := mem_of_ivalSub hpwL_m.2 hhL_sub
  -- Unpack `par0` & `f0Paths`
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq] at hpar0
  have hrim0 : C.IsRimForest W.par0 := isRimForest_of_check hpar0.1
  have hf0Paths : ∀ w : Fin C.n, C.nRim ≤ w.val → ∀ k : C.EdgeIdx,
      isCutEdgeOnPath C W.par0 w k → k ∈ S.f0Paths w :=
    fun w hw => mem_f0Path_of_check hrim0 (hpar0.2 w hw)
  -- Unpack `fanRes` and `bfsRes` from `hrest`
  cases hfan : runFanWalkI C G S.x S.p (G.dist3I S.p S.x, Ival.zero P) (rotateAfter (FD.cwFan S.x) S.p) W.fanCy with
  | none => rw [hfan] at hrest; cases hrest
  | some fanPts =>
    cases hbfs : runBfsStepsI C G W.bfsSteps
        ((List.replicate C.faces.length none).set S.fR.val
          (some (mkFaceTri2 C.faces[S.fR] S.p S.x S.wR (G.dist3I S.p S.x, Ival.zero P) (Ival.zero P, Ival.zero P)
            (placeThird2DI (G.ptsI S.p) (G.ptsI S.x) (G.ptsI S.wR) (G.dist3I S.p S.x, Ival.zero P)
              (Ival.zero P, Ival.zero P) (G.dist3I S.p S.x) W.cy_fR)))) with
    | none => rw [hfan, hbfs] at hrest; cases hrest
    | some placedI =>
      rw [hfan, hbfs] at hrest
      dsimp only at hrest
      simp only [Bool.and_eq_true] at hrest
      obtain ⟨⟨⟨⟨hallPlaced, hq0Ok⟩, hdeltaOk⟩, hnormDisp⟩, hglobOk⟩ := hrest
      -- Helper: any face triple `fi` has pairwise distinct vertices & positive height on cyclic triples!
      have hface_dist_verts : ∀ (fi : C.FaceIdx) (a b c : Fin C.n), isCyclicTriple C.faces[fi] a b c = true →
          a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ 0 < dist (pts a) (pts b) ∧ 0 < triHeight3D (pts a) (pts b) (pts c) ∧
          Mem P (dist (pts a) (pts b)) (G.dist3I a b) := by
        intro fi a b c hcyc
        have hd := hG.hdist_face fi
        have hdm := hG.hdist_face_mem fi
        have hh := hG.hheight_face fi
        have hne1 := ne_of_triHeight3D_pos hd.1 hh.1
        have hne_v : C.faces[fi].1 ≠ C.faces[fi].2.1 ∧ C.faces[fi].2.1 ≠ C.faces[fi].2.2 ∧ C.faces[fi].2.2 ≠ C.faces[fi].1 :=
          ⟨fun h => hne1.1 (congrArg pts h), fun h => hne1.2.2 (congrArg pts h.symm), fun h => hne1.2.1 (congrArg pts h)⟩
        unfold isCyclicTriple at hcyc; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcyc
        rcases hcyc with (⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩
        · exact ⟨hne_v.1, hne_v.2.1, hne_v.2.2, hd.1, hh.1, hdm.1⟩
        · exact ⟨hne_v.2.2, hne_v.1, hne_v.2.1, hd.2.2, hh.2.2, hdm.2.2.1⟩
        · exact ⟨hne_v.2.1, hne_v.2.2, hne_v.1, hd.2.1, hh.2.1, hdm.2.1⟩
      -- Prove the BFS loop invariant connecting `runBfsStepsReal` and `runBfsStepsI`!
      let initR : List (Option (E2 × E2 × E2)) :=
        (List.replicate C.faces.length none).set S.fR.val (some (mkFaceTri2 C.faces[S.fR] S.p S.x S.wR pp2R px2R pwRR))
      let initI : List (Option (Pt2I P × Pt2I P × Pt2I P)) :=
        (List.replicate C.faces.length none).set S.fR.val
          (some (mkFaceTri2 C.faces[S.fR] S.p S.x S.wR (G.dist3I S.p S.x, Ival.zero P) (Ival.zero P, Ival.zero P)
            (placeThird2DI (G.ptsI S.p) (G.ptsI S.x) (G.ptsI S.wR) (G.dist3I S.p S.x, Ival.zero P)
              (Ival.zero P, Ival.zero P) (G.dist3I S.p S.x) W.cy_fR)))
      let Inv (pR : List (Option (E2 × E2 × E2))) (pI : List (Option (Pt2I P × Pt2I P × Pt2I P))) : Prop :=
        pR.length = C.faces.length ∧ pI.length = C.faces.length ∧
        ∀ fi : C.FaceIdx,
          ((pR.getD fi.val none).isSome ↔ (pI.getD fi.val none).isSome) ∧
          ∀ triR triI, pR.getD fi.val none = some triR → pI.getD fi.val none = some triI →
            (∀ u v : Fin C.n, memFace u C.faces[fi] → memFace v C.faces[fi] →
              dist (facePt2 C.faces[fi] triR u) (facePt2 C.faces[fi] triR v) = dist (pts u) (pts v)) ∧
            0 < det2 triR.1 triR.2.1 triR.2.2 ∧
            Mem2 P triR.1 triI.1 ∧ Mem2 P triR.2.1 triI.2.1 ∧ Mem2 P triR.2.2 triI.2.2
      have hInv_init : Inv initR initI := by
        refine ⟨by simp [initR], by simp [initI], fun fi => ?_⟩
        by_cases hfi : fi = S.fR
        · subst hfi
          have hgetR := list_getD_set_eq (List.replicate C.faces.length (none : Option (E2 × E2 × E2))) S.fR.val
            (some (mkFaceTri2 C.faces[S.fR] S.p S.x S.wR pp2R px2R pwRR)) none (by simp)
          have hgetI := list_getD_set_eq (List.replicate C.faces.length (none : Option (Pt2I P × Pt2I P × Pt2I P))) S.fR.val
            (some (mkFaceTri2 C.faces[S.fR] S.p S.x S.wR (G.dist3I S.p S.x, Ival.zero P) (Ival.zero P, Ival.zero P)
              (placeThird2DI (G.ptsI S.p) (G.ptsI S.x) (G.ptsI S.wR) (G.dist3I S.p S.x, Ival.zero P)
                (Ival.zero P, Ival.zero P) (G.dist3I S.p S.x) W.cy_fR))) none (by simp)
          dsimp only [initR, initI]; rw [hgetR, hgetI]
          refine ⟨by simp, fun triR triI hR hI => ?_⟩
          have hR' := Option.some.inj hR; subst hR'
          have hI' := Option.some.inj hI; subst hI'
          have hfv := hface_dist_verts S.fR S.p S.x S.wR hcycR
          have hd_pp_px : dist pp2R px2R = dist (pts S.p) (pts S.x) := by
            have h1 : dist pp2R px2R ^ 2 = L_R ^ 2 := by rw [e2_dist_sq]; simp [pp2R, px2R]
            nlinarith [dist_nonneg (x := pp2R) (y := px2R), hfv.2.2.2.1]
          have hd_px_wR : dist px2R pwRR = dist (pts S.x) (pts S.wR) := by
            rw [dist_comm, dist_comm (pts S.x)]
            exact placeThird2D_dist_right (pts S.p) (pts S.x) (pts S.wR) pp2R px2R hd_pp_px hfv.2.2.2.1
          have hd_wR_pp : dist pwRR pp2R = dist (pts S.wR) (pts S.p) :=
            placeThird2D_dist_left (pts S.p) (pts S.x) (pts S.wR) pp2R px2R hd_pp_px hfv.2.2.2.1
          refine ⟨mem_face_dist_eq_of_isCyclicTriple hfv.1 hfv.2.1 hfv.2.2.1 hcycR pts pp2R px2R pwRR
              hd_pp_px hd_px_wR hd_wR_pp, ?_, ?_⟩
          · rw [det2_mkFaceTri2 hfv.1 hfv.2.1 hfv.2.2.1 hcycR,
                placeThird2D_det2 (pts S.p) (pts S.x) (pts S.wR) pp2R px2R hd_pp_px hfv.2.2.2.1]
            exact mul_pos hfv.2.2.2.1 hfv.2.2.2.2.1
          · unfold mkFaceTri2; dsimp only
            split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> first | exact hpp2_m | exact hpx2_m | exact hpwR_m
        · have hne : S.fR.val ≠ fi.val := fun h => hfi (Fin.ext h.symm)
          have hgetR := list_getD_set_ne (List.replicate C.faces.length (none : Option (E2 × E2 × E2))) S.fR.val fi.val
            (some (mkFaceTri2 C.faces[S.fR] S.p S.x S.wR pp2R px2R pwRR)) none hne
          have hgetI := list_getD_set_ne (List.replicate C.faces.length (none : Option (Pt2I P × Pt2I P × Pt2I P))) S.fR.val fi.val
            (some (mkFaceTri2 C.faces[S.fR] S.p S.x S.wR (G.dist3I S.p S.x, Ival.zero P) (Ival.zero P, Ival.zero P)
              (placeThird2DI (G.ptsI S.p) (G.ptsI S.x) (G.ptsI S.wR) (G.dist3I S.p S.x, Ival.zero P)
                (Ival.zero P, Ival.zero P) (G.dist3I S.p S.x) W.cy_fR))) none hne
          have hrepR : (List.replicate C.faces.length (none : Option (E2 × E2 × E2))).getD fi.val none = none := by
            simp [List.getD_eq_getElem?_getD]
          have hrepI : (List.replicate C.faces.length (none : Option (Pt2I P × Pt2I P × Pt2I P))).getD fi.val none = none := by
            simp [List.getD_eq_getElem?_getD]
          dsimp only [initR, initI]; rw [hgetR, hgetI, hrepR, hrepI]
          exact ⟨by simp, fun _ _ hR _ => by cases hR⟩
      -- Induct on `steps` proving `Inv`, preservation of already-placed slots, and hinging across every step!
      have hbfs_ind : ∀ (steps : List (BfsStep P C))
          (pR : List (Option (E2 × E2 × E2))) (pI pI_end : List (Option (Pt2I P × Pt2I P × Pt2I P))),
          Inv pR pI → runBfsStepsI C G steps pI = some pI_end →
          let pR_end := runBfsStepsReal C pts steps pR
          Inv pR_end pI_end ∧
          (∀ fi : C.FaceIdx, ∀ triR, pR.getD fi.val none = some triR → pR_end.getD fi.val none = some triR) ∧
          (∀ st ∈ steps, ∃ triP triC,
            pR_end.getD st.parentF.val none = some triP ∧
            pR_end.getD st.childF.val none = some triC ∧
            facePt2 C.faces[st.childF] triC st.v = facePt2 C.faces[st.parentF] triP st.v ∧
            facePt2 C.faces[st.childF] triC st.u = facePt2 C.faces[st.parentF] triP st.u) := by
        intro steps; induction steps with
        | nil =>
          intro pR pI pI_end hInv hrun
          unfold runBfsStepsI at hrun; have hEq := Option.some.inj hrun; subst hEq
          exact ⟨hInv, fun _ _ h => h, fun _ hm => by cases hm⟩
        | cons st rest ih =>
          intro pR pI pI_end hInv hrun
          unfold runBfsStepsI at hrun
          cases hpI : pI.getD st.parentF.val none with
          | none => rw [hpI] at hrun; cases hrun
          | some pTriI =>
            cases hcI : pI.getD st.childF.val none with
            | some _ => rw [hpI, hcI] at hrun; cases hrun
            | none =>
              rw [hpI, hcI] at hrun
              dsimp only at hrun
              split_ifs at hrun with hcond
              · simp only [Bool.and_eq_true] at hcond
                obtain ⟨⟨hdirP, hcycC⟩, hcyC⟩ := hcond
                have hpR_some : (pR.getD st.parentF.val none).isSome := (hInv.2.2 st.parentF).1.mpr (by rw [hpI]; rfl)
                cases hpR : pR.getD st.parentF.val none with
                | none => rw [hpR] at hpR_some; simp at hpR_some
                | some pTriR =>
                  have hcR : pR.getD st.childF.val none = none := by
                    cases h : pR.getD st.childF.val none with
                    | none => rfl
                    | some _ =>
                      have := (hInv.2.2 st.childF).1.mp (by rw [h]; rfl); rw [hcI] at this; simp at this
                  have hfvC := hface_dist_verts st.childF st.v st.u st.w' hcycC
                  have hPspec := (hInv.2.2 st.parentF).2 pTriR pTriI hpR hpI
                  have hmemP_u : memFace st.u C.faces[st.parentF] := by
                    obtain ⟨wP, hwP⟩ := isCyclicTriple_of_hasDirEdge hdirP
                    exact memFace_of_isCyclicTriple hwP (Or.inl rfl)
                  have hmemP_v : memFace st.v C.faces[st.parentF] := by
                    obtain ⟨wP, hwP⟩ := isCyclicTriple_of_hasDirEdge hdirP
                    exact memFace_of_isCyclicTriple hwP (Or.inr (Or.inl rfl))
                  let pvR := facePt2 C.faces[st.parentF] pTriR st.v
                  let puR := facePt2 C.faces[st.parentF] pTriR st.u
                  let pwR' := placeThird2D (pts st.v) (pts st.u) (pts st.w') pvR puR
                  let cTriR := mkFaceTri2 C.faces[st.childF] st.v st.u st.w' pvR puR pwR'
                  let pvI := facePt2 C.faces[st.parentF] pTriI st.v
                  let puI := facePt2 C.faces[st.parentF] pTriI st.u
                  let pwI' := placeThird2DI (G.ptsI st.v) (G.ptsI st.u) (G.ptsI st.w') pvI puI (G.dist3I st.v st.u) st.cyW
                  let cTriI := mkFaceTri2 C.faces[st.childF] st.v st.u st.w' pvI puI pwI'
                  have hfacePt2_mem : ∀ z : Fin C.n, memFace z C.faces[st.parentF] →
                      Mem2 P (facePt2 C.faces[st.parentF] pTriR z) (facePt2 C.faces[st.parentF] pTriI z) := by
                    intro z hz; unfold facePt2; split_ifs
                    · exact hPspec.2.2.1
                    · exact hPspec.2.2.2.1
                    · exact hPspec.2.2.2.2
                  have hpv_m : Mem2 P pvR pvI := hfacePt2_mem st.v hmemP_v
                  have hpu_m : Mem2 P puR puI := hfacePt2_mem st.u hmemP_u
                  have hpw'_m : Mem2 P pwR' pwI' :=
                    mem2_placeThird2D_of_check (hG.hpts _) (hG.hpts _) (hG.hpts _) hpv_m hpu_m hfvC.2.2.2.2.2 hcyC
                  have hd_vu : dist pvR puR = dist (pts st.v) (pts st.u) := hPspec.1 st.v st.u hmemP_v hmemP_u
                  have hd_uw' : dist puR pwR' = dist (pts st.u) (pts st.w') := by
                    rw [dist_comm, dist_comm (pts st.u)]
                    exact placeThird2D_dist_right (pts st.v) (pts st.u) (pts st.w') pvR puR hd_vu hfvC.2.2.2.1
                  have hd_w'v : dist pwR' pvR = dist (pts st.w') (pts st.v) :=
                    placeThird2D_dist_left (pts st.v) (pts st.u) (pts st.w') pvR puR hd_vu hfvC.2.2.2.1
                  have hInv' : Inv (pR.set st.childF.val (some cTriR)) (pI.set st.childF.val (some cTriI)) := by
                    refine ⟨by simp [hInv.1], by simp [hInv.2.1], fun fi => ?_⟩
                    by_cases hfi : fi = st.childF
                    · subst hfi
                      rw [list_getD_set_eq _ _ _ _ (by rw [hInv.1]; exact st.childF.isLt),
                          list_getD_set_eq _ _ _ _ (by rw [hInv.2.1]; exact st.childF.isLt)]
                      refine ⟨by simp, fun triR triI hR hI => ?_⟩
                      have hR' := Option.some.inj hR; subst hR'
                      have hI' := Option.some.inj hI; subst hI'
                      refine ⟨mem_face_dist_eq_of_isCyclicTriple hfvC.1 hfvC.2.1 hfvC.2.2.1 hcycC pts pvR puR pwR'
                          hd_vu hd_uw' hd_w'v, ?_, ?_⟩
                      · rw [det2_mkFaceTri2 hfvC.1 hfvC.2.1 hfvC.2.2.1 hcycC,
                            placeThird2D_det2 (pts st.v) (pts st.u) (pts st.w') pvR puR hd_vu hfvC.2.2.2.1]
                        exact mul_pos hfvC.2.2.2.1 hfvC.2.2.2.2.1
                      · unfold cTriR cTriI mkFaceTri2; dsimp only
                        split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> first | exact hpv_m | exact hpu_m | exact hpw'_m
                    · have hne : st.childF.val ≠ fi.val := fun h => hfi (Fin.ext h.symm)
                      rw [list_getD_set_ne _ _ _ _ _ hne, list_getD_set_ne _ _ _ _ _ hne]
                      exact hInv.2.2 fi
                  have hih := ih (pR.set st.childF.val (some cTriR)) (pI.set st.childF.val (some cTriI)) pI_end hInv' hrun
                  have hstep_eq : runBfsStepsReal C pts (st :: rest) pR =
                      runBfsStepsReal C pts rest (pR.set st.childF.val (some cTriR)) := by
                    simp only [runBfsStepsReal, hpR, hcR]; rfl
                  rw [hstep_eq]
                  refine ⟨hih.1, ?_, ?_⟩
                  · intro fi triR hfi
                    apply hih.2.1 fi triR
                    have hne : st.childF.val ≠ fi.val := by
                      intro heq
                      have hfeq : st.childF = fi := Fin.ext heq
                      rw [← hfeq, hcR] at hfi; cases hfi
                    rw [list_getD_set_ne _ _ _ _ _ hne]; exact hfi
                  · intro st' hst'
                    rcases List.mem_cons.mp hst' with hst_eq | hmem_r
                    · subst st'
                      have hne_pc : st.childF.val ≠ st.parentF.val := by
                        intro heq; have : st.childF = st.parentF := Fin.ext heq
                        rw [← this, hcR] at hpR; cases hpR
                      have hp_in_next : (pR.set st.childF.val (some cTriR)).getD st.parentF.val none = some pTriR := by
                        rw [list_getD_set_ne _ _ _ _ _ hne_pc]; exact hpR
                      have hc_in_next : (pR.set st.childF.val (some cTriR)).getD st.childF.val none = some cTriR :=
                        list_getD_set_eq _ _ _ _ (by rw [hInv.1]; exact st.childF.isLt)
                      have hgetC := facePt2_mkFaceTri2 hfvC.1 hfvC.2.1 hfvC.2.2.1 hcycC pvR puR pwR'
                      exact ⟨pTriR, cTriR, hih.2.1 _ _ hp_in_next, hih.2.1 _ _ hc_in_next, hgetC.1, hgetC.2.1⟩
                    · exact hih.2.2 st' hmem_r
      obtain ⟨hInv_end, hpres_init, hsteps_hinged⟩ := hbfs_ind W.bfsSteps initR initI placedI hInv_init hbfs
      let placedR := runBfsStepsReal C pts W.bfsSteps initR
      -- Define `U0 fi v` from `placedR`!
      let U0 : C.FaceIdx → Fin C.n → E2 := fun fi v =>
        match placedR.getD fi.val none with
        | some tri => facePt2 C.faces[fi] tri v
        | none => mkE2 0 0
      have hall_placedI : ∀ fi : C.FaceIdx, ∃ triI, placedI.getD fi.val none = some triI := by
        intro fi
        have h := List.all_eq_true.mp hallPlaced fi (List.mem_finRange fi)
        cases hp : placedI.getD fi.val none with
        | none => rw [hp] at h; simp at h
        | some triI => exact ⟨triI, rfl⟩
      have hall_placedR : ∀ fi : C.FaceIdx, ∃ triR triI,
          placedR.getD fi.val none = some triR ∧ placedI.getD fi.val none = some triI := by
        intro fi
        obtain ⟨triI, hI⟩ := hall_placedI fi
        have hR_is : (placedR.getD fi.val none).isSome := (hInv_end.2.2 fi).1.mpr (by rw [hI]; rfl)
        cases hR : placedR.getD fi.val none with
        | none => rw [hR] at hR_is; simp at hR_is
        | some triR => exact ⟨triR, triI, rfl, hI⟩
      have hU0_mem2 : ∀ (fi : C.FaceIdx) (triI : Pt2I P × Pt2I P × Pt2I P),
          placedI.getD fi.val none = some triI →
          ∀ v : Fin C.n, memFace v C.faces[fi] → Mem2 P (U0 fi v) (facePt2 C.faces[fi] triI v) := by
        intro fi triI hI v hv
        obtain ⟨triR, triI', hR, hI'⟩ := hall_placedR fi
        have heqI : triI' = triI := Option.some.inj (hI'.symm.trans hI); subst heqI
        have hspec := (hInv_end.2.2 fi).2 triR triI' hR hI'
        dsimp only [U0]; rw [hR]
        unfold facePt2; split_ifs
        · exact hspec.2.2.1
        · exact hspec.2.2.2.1
        · exact hspec.2.2.2.2
      -- Prove `IsRefUnfolding C FD pts W.par0 U0`!
      have hU0_ref : IsRefUnfolding C FD pts W.par0 U0 := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro fi u v hu hv
          obtain ⟨triR, triI, hR, hI⟩ := hall_placedR fi
          dsimp only [U0]; rw [hR]
          exact ((hInv_end.2.2 fi).2 triR triI hR hI).1 u v hu hv
        · intro v hv ab hab fi hdef
          obtain ⟨fi', hdef', hcyc⟩ := (hFDspec.1 v hv).2.2.2.1 ab hab
          have hfi_eq : fi = fi' := Option.some.inj (hdef.symm.trans hdef'); subst hfi_eq
          obtain ⟨triR, triI, hR, hI⟩ := hall_placedR fi
          have hspec := (hInv_end.2.2 fi).2 triR triI hR hI
          have hfv := hface_dist_verts fi ab.1 v ab.2 hcyc
          dsimp only [U0]; rw [hR]
          have hdet_eq : det2 (facePt2 C.faces[fi] triR ab.1) (facePt2 C.faces[fi] triR v)
              (facePt2 C.faces[fi] triR ab.2) = det2 triR.1 triR.2.1 triR.2.2 := by
            have h1 := hfv.1; have h2 := hfv.2.1; have h3 := hfv.2.2.1
            unfold isCyclicTriple at hcyc; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcyc
            unfold facePt2
            rcases hcyc with (⟨⟨e1, e2⟩, _⟩ | ⟨⟨e1, e2⟩, _⟩) | ⟨⟨e1, e2⟩, _⟩ <;>
              rw [e1, e2] <;> simp [h1, h1.symm, h2, h2.symm, h3, h3.symm] <;> (unfold det2; ring)
          rw [hdet_eq]; exact hspec.2.1
        · intro fi
          obtain ⟨triR, triI, hR, hI⟩ := hall_placedR fi
          have hspec := (hInv_end.2.2 fi).2 triR triI hR hI
          have hd := hG.hdist_face fi; have hh := hG.hheight_face fi
          have hne := ne_of_triHeight3D_pos hd.1 hh.1
          have h12 : C.faces[fi].1 ≠ C.faces[fi].2.1 := fun h => hne.1 (congrArg pts h)
          have h23 : C.faces[fi].2.1 ≠ C.faces[fi].2.2 := fun h => hne.2.2 (congrArg pts h.symm)
          have h31 : C.faces[fi].2.2 ≠ C.faces[fi].1 := fun h => hne.2.1 (congrArg pts h)
          dsimp only [U0]; rw [hR]
          unfold facePt2
          simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq, h12.symm, h31, h23.symm]
          exact hspec.2.1
        · intro k hne1 hne2
          have hk := List.all_eq_true.mp hbfsCov C.intEdges[k] (List.getElem_mem k.isLt)
          have hcond_f : (W.par0 C.intEdges[k].1 == C.intEdges[k].2 || W.par0 C.intEdges[k].2 == C.intEdges[k].1) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact ⟨hne1, hne2⟩
          obtain ⟨f1, f2, hf1, hf2, h12⟩ := hFDspec.2 k
          rw [hcond_f, hf1, hf2] at hk
          simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true, Bool.or_eq_true,
            Bool.and_eq_true, beq_iff_eq] at hk
          obtain ⟨st, hst_mem, hst_match⟩ := hk
          obtain ⟨triP, triC, hP, hC, hEq_v, hEq_u⟩ := hsteps_hinged st hst_mem
          dsimp only [U0]
          rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases hst_match with ⟨⟨hP1, hC2⟩, ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩⟩ | ⟨⟨hP2, hC1⟩, ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩⟩
            · rw [← hP1, ← hC2, hP, hC, ← hu1, ← hv2]; exact ⟨hEq_u.symm, hEq_v.symm⟩
            · rw [← hP1, ← hC2, hP, hC, ← hv1, ← hu2]; exact ⟨hEq_v.symm, hEq_u.symm⟩
            · rw [← hC1, ← hP2, hC, hP, ← hu1, ← hv2]; exact ⟨hEq_u, hEq_v⟩
            · rw [← hC1, ← hP2, hC, hP, ← hv1, ← hu2]; exact ⟨hEq_v, hEq_u⟩
          · rcases hst_match with ⟨⟨hP2, hC1⟩, ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩⟩ | ⟨⟨hP1, hC2⟩, ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩⟩
            · rw [← hC1, ← hP2, hC, hP, ← hu1, ← hv2]; exact ⟨hEq_u, hEq_v⟩
            · rw [← hC1, ← hP2, hC, hP, ← hv1, ← hu2]; exact ⟨hEq_v, hEq_u⟩
            · rw [← hP1, ← hC2, hP, hC, ← hu1, ← hv2]; exact ⟨hEq_u.symm, hEq_v.symm⟩
            · rw [← hP1, ← hC2, hP, hC, ← hv1, ← hu2]; exact ⟨hEq_v.symm, hEq_u.symm⟩
      -- Values of `U0 S.fR` on `S.x, S.p, S.wR`
      have hU0_fR : U0 S.fR S.x = px2R ∧ U0 S.fR S.p = pp2R ∧ U0 S.fR S.wR = pwRR := by
        have hinit_fR : initR.getD S.fR.val none =
            some (mkFaceTri2 C.faces[S.fR] S.p S.x S.wR pp2R px2R pwRR) :=
          list_getD_set_eq _ _ _ _ (by simp)
        have hfR_end := hpres_init S.fR _ hinit_fR
        have hfv := hface_dist_verts S.fR S.p S.x S.wR hcycR
        have hget := facePt2_mkFaceTri2 hfv.1 hfv.2.1 hfv.2.2.1 hcycR pp2R px2R pwRR
        dsimp only [U0]; rw [hfR_end]
        exact ⟨hget.2.1, hget.1, hget.2.2⟩
      -- Soundness of `runFanWalkI`!
      have hx_spec := hFDspec.1 S.x hx_int
      have hp_mem_x : S.p ∈ FD.cwFan S.x := by
        have h1 : primalAdj C.intEdges S.x S.p := by
          -- `S.x` is interior and `S.fR` contains `S.x` and `S.p` (distinct), so `(S.x, S.p)` is an interior edge!
          have hfv := hface_dist_verts S.fR S.p S.x S.wR hcycR
          have hmem_p : memFace S.p C.faces[S.fR] := memFace_of_isCyclicTriple hcycR (Or.inl rfl)
          have hmem_x : memFace S.x C.faces[S.fR] := memFace_of_isCyclicTriple hcycR (Or.inr (Or.inl rfl))
          -- By `C.intVert_two_edges_in_face`: the two edges of `S.fR` incident to `S.x` are interior edges!
          have hcard2 := C.intVert_two_edges_in_face S.fR S.x hx_int hmem_x
          -- Check: any edge `k` in that filter has `memEdge S.x e ∧ edgeInFace e fR`, so its other endpoint is `S.p` or `S.wR`!
          -- Since card = 2 and there are only 2 other vertices (`S.p`, `S.wR`) and no multi-edges, BOTH `(S.x, S.p)` and `(S.x, S.wR)` are in `C.intEdges`!
          let E_f := Finset.univ.filter fun k : C.EdgeIdx => memEdge S.x C.intEdges[k] ∧ edgeInFace C.intEdges[k] C.faces[S.fR]
          let other : C.EdgeIdx → Fin C.n := fun k => if C.intEdges[k].1 = S.x then C.intEdges[k].2 else C.intEdges[k].1
          have hsub_o : E_f.image other ⊆ ({S.p, S.wR} : Finset (Fin C.n)) := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
            have hks := (Finset.mem_filter.mp hk).2
            have hy_mem : memFace (other k) C.faces[S.fR] := by
              dsimp only [other]; split_ifs
              · exact hks.2.2
              · exact hks.2.1
            have hy_ne_x : other k ≠ S.x := by
              dsimp only [other]; split_ifs with h1
              · intro he; exact C.primalGraph.loopless k (h1.trans he.symm)
              · exact h1
            have hmem3 : other k = S.p ∨ other k = S.x ∨ other k = S.wR := by
              unfold isCyclicTriple at hcycR; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcycR
              unfold memFace at hy_mem
              rcases hcycR with (⟨⟨e1, e2⟩, e3⟩ | ⟨⟨e1, e2⟩, e3⟩) | ⟨⟨e1, e2⟩, e3⟩
              · rw [e1, e2, e3] at hy_mem; exact hy_mem
              · rw [e1, e2, e3] at hy_mem; rcases hy_mem with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h
              · rw [e1, e2, e3] at hy_mem; rcases hy_mem with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h)
            rcases hmem3 with h | h | h
            · simp [h]
            · exact absurd h hy_ne_x
            · simp [h]
          have hinj_o : Set.InjOn other (E_f : Set C.EdgeIdx) := by
            intro k1 hk1 k2 hk2 heq
            by_contra hne
            have h1 := (Finset.mem_filter.mp hk1).2.1
            have h2 := (Finset.mem_filter.mp hk2).2.1
            have hlt1 := C.intEdges_lt C.intEdges[k1] (List.getElem_mem k1.isLt)
            have hlt2 := C.intEdges_lt C.intEdges[k2] (List.getElem_mem k2.isLt)
            have hnod := fun he : C.intEdges[k1] = C.intEdges[k2] =>
              hne (Fin.ext ((List.Nodup.getElem_inj_iff C.intEdges_nodup).mp he))
            dsimp only [other] at heq
            split_ifs at heq with ha hb hb
            · exact hnod (Prod.ext (ha.trans hb.symm) heq)
            · have hb2 : C.intEdges[k2].2 = S.x := (Or.resolve_left h2 (Ne.symm hb)).symm
              rw [ha, heq] at hlt1; rw [hb2] at hlt2; exact lt_asymm hlt1 hlt2
            · have ha2 : C.intEdges[k1].2 = S.x := (Or.resolve_left h1 (Ne.symm ha)).symm
              rw [ha2, heq] at hlt1; rw [hb] at hlt2; exact lt_asymm hlt1 hlt2
            · have ha2 : C.intEdges[k1].2 = S.x := (Or.resolve_left h1 (Ne.symm ha)).symm
              have hb2 : C.intEdges[k2].2 = S.x := (Or.resolve_left h2 (Ne.symm hb)).symm
              exact hnod (Prod.ext heq (ha2.trans hb2.symm))
          have hcard_img : (E_f.image other).card = 2 := by
            rw [Finset.card_image_of_injOn hinj_o]; exact hcard2
          have hcard_pw : ({S.p, S.wR} : Finset (Fin C.n)).card = 2 := Finset.card_pair hfv.2.2.1.symm
          have heq_img : E_f.image other = {S.p, S.wR} := Finset.eq_of_subset_of_card_le hsub_o (by omega)
          have hp_in_img : S.p ∈ E_f.image other := heq_img ▸ by simp
          rcases Finset.mem_image.mp hp_in_img with ⟨k, hk, hok⟩
          have hks := (Finset.mem_filter.mp hk).2.1
          dsimp only [other] at hok
          split_ifs at hok with h1
          · left; have : C.intEdges[k] = (S.x, S.p) := Prod.ext h1 hok; rw [← this]; exact List.getElem_mem k.isLt
          · right; have : C.intEdges[k] = (S.p, S.x) := Prod.ext hok (Or.resolve_left hks (Ne.symm h1)).symm; rw [← this]; exact List.getElem_mem k.isLt
        exact (hx_spec.2.2.1 S.p).mpr h1
      have hdist_fan_m : ∀ s ∈ S.p :: rotateAfter (FD.cwFan S.x) S.p,
          Mem P (dist (pts s) (pts S.x)) (G.dist3I s S.x) := by
        intro s hs
        have hs_fan : s ∈ FD.cwFan S.x := (rotateAfter_perm_cons hp_mem_x).subset hs
        have hadj : primalAdj C.intEdges s S.x := by
          have h := (hx_spec.2.2.1 s).mp hs_fan; rcases h with h1 | h2; exact Or.inr h1; exact Or.inl h2
        exact (hG.hdist_adj_mem s S.x hadj).1
      obtain ⟨hfan_fsts, hfan_mem⟩ := runFanWalkI_sound C G pts hG.hpts S.x
        (rotateAfter (FD.cwFan S.x) S.p) W.fanCy S.p pp2R (G.dist3I S.p S.x, Ival.zero P) fanPts
        hpp2_m hdist_fan_m hfan
      -- Define exact `q0 : Fin C.n → E2`!
      let rot := rotateAfter (FD.cwFan S.x) S.p
      have hrot_nd : rot.Nodup := (rotateAfter_nodup hx_spec.2.1 hp_mem_x).1
      have hfan_nd_fst : (fanPts.map Prod.fst).Nodup := hfan_fsts.symm ▸ hrot_nd
      let q0 : Fin C.n → E2 := fun v =>
        if v = S.x then px2R
        else if hv : v ∈ rot then
          let pre := rot.takeWhile (fun w => w != v)
          (fanWalkRay (pts S.x) px2R (pts S.p) pp2R (pre.map pts ++ [pts v])).2
        else U0 (W.q0Face v) v
      have hq0_rot : ∀ (pre rest : List (Fin C.n)) (z : Fin C.n),
          rot = pre ++ z :: rest →
          q0 z = (fanWalkRay (pts S.x) px2R (pts S.p) pp2R (pre.map pts ++ [pts z])).2 := by
        intro pre rest z hsplit
        have hz_rot : z ∈ rot := hsplit ▸ List.mem_append_right pre (List.mem_cons_self ..)
        have hz_ne_x : z ≠ S.x := by
          have hz_fan : z ∈ FD.cwFan S.x := ((mem_rotateAfter_iff hx_spec.2.1 hp_mem_x).mp hz_rot).1
          have hadj := (hx_spec.2.2.1 z).mp hz_fan
          have hpos := (hG.hdist_adj_mem S.x z hadj).1.pos_of_lo_pos (hG.hdist_adj_mem S.x z hadj).2
          intro heq; subst heq; simp at hpos
        have htw : rot.takeWhile (fun w => w != z) = pre := by
          have hnot_pre : z ∉ pre := by
            rw [hsplit] at hrot_nd
            exact fun hm => (List.nodup_append.mp hrot_nd).2.2 z hm z (List.mem_cons_self ..) rfl
          rw [hsplit]
          have htw_aux : ∀ (l : List (Fin C.n)), z ∉ l → (l ++ z :: rest).takeWhile (fun w => w != z) = l := by
            intro l; induction l with
            | nil => intro _; simp
            | cons a tl ihl =>
              intro hnot
              have haz : (a != z) = true := bne_iff_ne.mpr (fun heq => hnot (heq ▸ List.mem_cons_self ..))
              simp only [List.cons_append, List.takeWhile_cons, haz, ↓reduceIte]
              congr 1; exact ihl (fun hm => hnot (List.mem_cons_of_mem a hm))
          exact htw_aux pre hnot_pre
        dsimp only [q0]
        simp only [hz_ne_x, ↓reduceIte, hz_rot, ↓reduceDIte, htw]
      -- Verify `Mem2 P (q0 v) (S.q0_I v)` for all interior `v`!
      have hq0_m : ∀ v : Fin C.n, C.nRim ≤ v.val → Mem2 P (q0 v) (S.q0_I v) := by
        intro v hv
        have hq := List.all_eq_true.mp hq0Ok v (List.mem_filter.mpr ⟨List.mem_finRange v, by simp [hv]⟩)
        by_cases hvx : v = S.x
        · subst hvx; simp only [beq_self_eq_true, ↓reduceIte] at hq
          dsimp only [q0]; simp only [↓reduceIte]
          exact mem2_of_pt2Sub hpx2_m hq
        · simp only [beq_iff_eq, hvx, ↓reduceIte] at hq
          by_cases hv_rot : v ∈ rot
          · obtain ⟨pre, rest, hsplit⟩ := List.append_of_mem hv_rot
            obtain ⟨ptI, hpt_mem, hpt_m⟩ := hfan_mem pre rest v hsplit
            have hfind_eq : fanPts.find? (fun sp => sp.1 == v) = some (v, ptI) := by
              cases hfind : fanPts.find? (fun sp => sp.1 == v) with
              | none =>
                have := List.find?_eq_none.mp hfind (v, ptI) hpt_mem
                simp at this
              | some sp =>
                have hsp_mem := List.mem_of_find?_eq_some hfind
                have hsp_v : sp.1 = v := by
                  have h := List.find?_some hfind
                  exact beq_iff_eq.mp h
                -- By `hfan_nd_fst`, `sp = (v, ptI)`!
                have hpair_eq : ∀ (L : List (Fin C.n × Pt2I P)), (L.map Prod.fst).Nodup →
                    ∀ a b, a ∈ L → b ∈ L → a.1 = b.1 → a = b := by
                  intro L; induction L with
                  | nil => intro _ _ _ h; cases h
                  | cons hd tl ihL =>
                    intro hnd a b ha hb heq
                    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_tl⟩
                    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
                    · rfl
                    · exact absurd (heq ▸ List.mem_map_of_mem hb') hnot
                    · exact absurd (heq.symm ▸ List.mem_map_of_mem ha') hnot
                    · exact ihL hnd_tl a b ha' hb' heq
                have := hpair_eq fanPts hfan_nd_fst sp (v, ptI) hsp_mem hpt_mem hsp_v
                rw [this]
            rw [hfind_eq] at hq
            rw [hq0_rot pre rest v hsplit]
            exact mem2_of_pt2Sub hpt_m hq
          · have hfind_none : fanPts.find? (fun sp => sp.1 == v) = none := by
              rw [List.find?_eq_none]
              intro sp hsp
              simp only [beq_iff_eq]
              intro hEq
              have : v ∈ fanPts.map Prod.fst := hEq ▸ List.mem_map_of_mem hsp
              rw [hfan_fsts] at this; exact hv_rot this
            rw [hfind_none] at hq
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
            obtain ⟨triI, htriI⟩ := hall_placedI (W.q0Face v)
            rw [htriI] at hq
            dsimp only [q0]; simp only [hvx, ↓reduceIte, hv_rot, ↓reduceDIte]
            exact mem2_of_pt2Sub (hU0_mem2 (W.q0Face v) triI htriI v hq.1) hq.2
      -- Verify `δ0`, `piNorm`, `dpEx`, `dxEx`!
      have hδ0_all : ∀ v : Fin C.n, C.nRim ≤ v.val →
          0 ≤ S.δ0_hi v ∧
          ∀ fi : C.FaceIdx, memFace v C.faces[fi] → ‖U0 fi v - q0 v‖ ≤ (S.δ0_hi v : ℝ) / (2 : ℝ) ^ P := by
        have ⟨hδ_nn, hδ_zip⟩ := hdeltaOk
        intro v hv
        have hv_nn : 0 ≤ S.δ0_hi v := of_decide_eq_true
          (List.all_eq_true.mp hδ_nn v (List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩))
        refine ⟨hv_nn, fun fi hfi => ?_⟩
        obtain ⟨triI, htriI⟩ := hall_placedI fi
        have hlen_pI : placedI.length = C.faces.length := hInv_end.2.1
        have hfi_lt : fi.val < placedI.length := by rw [hlen_pI]; exact fi.isLt
        have hzip_mem : (C.faces[fi], some triI) ∈ C.faces.zip placedI := by
          have hget_pI : placedI[fi.val]'hfi_lt = some triI := by
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi_lt] using htriI
          have hlt_zip : fi.val < (C.faces.zip placedI).length := by
            rw [List.length_zip, hlen_pI, min_self]; exact fi.isLt
          have heq_z : (C.faces.zip placedI)[fi.val]'hlt_zip = (C.faces[fi], some triI) := by
            rw [List.getElem_zip]; exact Prod.ext rfl hget_pI
          exact heq_z ▸ List.getElem_mem hlt_zip
        have hfp := List.all_eq_true.mp hδ_zip (C.faces[fi], some triI) hzip_mem
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hfp
        have hnotlt : ¬ v.val < C.nRim := by omega
        obtain ⟨triR, triI', hR, hI'⟩ := hall_placedR fi
        have hEqTri : triI' = triI := Option.some.inj (hI'.symm.trans htriI)
        rw [hEqTri] at hI'
        have hspec := (hInv_end.2.2 fi).2 triR triI hR hI'
        have hU0_eq : U0 fi v = facePt2 C.faces[fi] triR v := by dsimp only [U0]; rw [hR]
        have hhd := hG.hdist_face fi; have hhh := hG.hheight_face fi
        have hne := ne_of_triHeight3D_pos hhd.1 hhh.1
        have h12 : C.faces[fi].1 ≠ C.faces[fi].2.1 := fun h => hne.1 (congrArg pts h)
        have h23 : C.faces[fi].2.1 ≠ C.faces[fi].2.2 := fun h => hne.2.2 (congrArg pts h.symm)
        have h31 : C.faces[fi].2.2 ≠ C.faces[fi].1 := fun h => hne.2.1 (congrArg pts h)
        rw [hU0_eq]
        rcases hfi with rfl | rfl | rfl
        · have hchk : checkDist2Le triI.1 (S.q0_I C.faces[fi].1) (S.δ0_hi C.faces[fi].1) = true :=
            hfp.1.1.resolve_left hnotlt
          have hfp_eq : facePt2 C.faces[fi] triR C.faces[fi].1 = triR.1 := by
            unfold facePt2; simp
          rw [hfp_eq]; exact norm_sub_le_of_checkDist2Le hspec.2.2.1 (hq0_m _ hv) hchk
        · have hchk : checkDist2Le triI.2.1 (S.q0_I C.faces[fi].2.1) (S.δ0_hi C.faces[fi].2.1) = true :=
            hfp.1.2.resolve_left hnotlt
          have hfp_eq : facePt2 C.faces[fi] triR C.faces[fi].2.1 = triR.2.1 := by
            simp only [facePt2, beq_iff_eq, h12.symm, ↓reduceIte]
          rw [hfp_eq]; exact norm_sub_le_of_checkDist2Le hspec.2.2.2.1 (hq0_m _ hv) hchk
        · have hchk : checkDist2Le triI.2.2 (S.q0_I C.faces[fi].2.2) (S.δ0_hi C.faces[fi].2.2) = true :=
            hfp.2.resolve_left hnotlt
          have hfp_eq : facePt2 C.faces[fi] triR C.faces[fi].2.2 = triR.2.2 := by
            simp only [facePt2, beq_iff_eq, h31, h23.symm, ↓reduceIte]
          rw [hfp_eq]; exact norm_sub_le_of_checkDist2Le hspec.2.2.2.2 (hq0_m _ hv) hchk
      have hnorm_disp_all : ∀ v : Fin C.n, C.nRim ≤ v.val →
          ‖q0 v‖ ≤ (S.piNorm_hi v : ℝ) / (2 : ℝ) ^ P ∧
          Mem P (Real.sin (vertexDefect FD.cwFan pts v) * (q0 v 0) -
            (1 - Real.cos (vertexDefect FD.cwFan pts v)) * (q0 v 1)) (S.dpEx_I v) ∧
          Mem P ((1 - Real.cos (vertexDefect FD.cwFan pts v)) * (q0 v 0) +
            Real.sin (vertexDefect FD.cwFan pts v) * (q0 v 1)) (S.dxEx_I v) := by
        intro v hv
        have hn := List.all_eq_true.mp hnormDisp v (List.mem_filter.mpr ⟨List.mem_finRange v, by simp [hv]⟩)
        simp only [Bool.and_eq_true] at hn
        have hqm := hq0_m v hv
        have hsk := hG.hsinK_mem v hv
        have hom := hG.homcK_mem v hv
        exact ⟨norm_le_of_checkNorm2Le hqm hn.1.1,
          mem_of_ivalSub ((hsk.mul hqm.1).sub (hom.mul hqm.2)) hn.1.2,
          mem_of_ivalSub ((hom.mul hqm.1).add (hsk.mul hqm.2)) hn.2⟩
      -- Assemble `EdgeRefSound`, including optional `M_glob_hi?` via `global_fp_vertex_drift_le`!
      refine ⟨hx_int, hfR, hfL, hcycR, hcycL, hL_m, haR_m, hhR_m, haL_m, hhL_m,
        ⟨W.par0, hrim0, U0, q0, hU0_ref, hU0_fR.1, hU0_fR.2.1, hU0_fR.2.2,
          hq0_m, fun v hv => (hδ0_all v hv).1, fun v hv => (hδ0_all v hv).2,
          fun v hv => (hnorm_disp_all v hv).1,
          fun v hv => ⟨(hnorm_disp_all v hv).2.1, (hnorm_disp_all v hv).2.2⟩,
          fun pre rest z hsp _ => hq0_rot pre rest z hsp,
          hf0Paths, ?_⟩⟩
      intro M_g hMg φ par Tstar hdev hno hpos_all hrim hTconn hhinged hcompl hanchor z hz
      rw [hMg] at hglobOk
      cases hgw : W.glob? with
      | none => rw [hgw] at hglobOk; cases hglobOk
      | some gw =>
        rw [hgw] at hglobOk
        unfold checkGlobalFpWitness at hglobOk
        dsimp only at hglobOk
        have ⟨hg1, hpathsOk⟩ := Bool.and_eq_true_iff.mp hglobOk
        have ⟨hg2, hjqOk⟩ := Bool.and_eq_true_iff.mp hg1
        have ⟨hgb, hdqOk⟩ := Bool.and_eq_true_iff.mp hg2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hgb
        obtain ⟨⟨hsum_sub, ⟨hsum_lo, hsum_pi, hhalf_hi⟩⟩, hth_sub⟩ := hgb
        let intList := (List.finRange C.n).filter fun v => decide (C.nRim ≤ v.val)
        let intFin : Finset (Fin C.n) := Finset.univ.filter fun v : Fin C.n => C.nRim ≤ v.val
        have hintList_nd : intList.Nodup := (List.nodup_finRange C.n).filter _
        have hintList_fin : intList.toFinset = intFin := by
          apply Finset.ext; intro v
          simp [intList, intFin]
        have hsum_d0_le : ∑ w ∈ intFin, ((Finset.univ.filter (fun k : C.EdgeIdx => isCutEdgeOnPath C W.par0 w k)).card : ℝ) *
            vertexDefect FD.cwFan pts w ≤ (gw.sum_d0_K_I.hi : ℝ) / (2 : ℝ) ^ P := by
          have hmem_sum : Mem P (intList.map fun w => ((S.f0Paths w).length : ℝ) * vertexDefect FD.cwFan pts w).sum
              (sumIval (intList.map fun w => Ival.scaleNat (S.f0Paths w).length (G.K_I w))) := by
            refine mem_sumIval (by simp) fun i hi => ?_
            simp only [List.length_map] at hi
            have hw_int : C.nRim ≤ intList[i].val := by
              have := (List.mem_filter.mp (List.getElem_mem hi)).2; simpa using this
            simpa using (hG.hK_mem intList[i] hw_int).scaleNat (S.f0Paths intList[i]).length
          have hmem_gw := mem_of_ivalSub hmem_sum hsum_sub
          refine le_trans ?_ hmem_gw.2
          rw [← List.sum_toFinset _ hintList_nd, hintList_fin]
          apply Finset.sum_le_sum; intro w hw
          have hw_int : C.nRim ≤ w.val := (Finset.mem_filter.mp hw).2
          apply mul_le_mul_of_nonneg_right _ (hG.hK_nn w hw_int)
          have hsub : Finset.univ.filter (fun k : C.EdgeIdx => isCutEdgeOnPath C W.par0 w k) ⊆ (S.f0Paths w).toFinset := by
            intro k hk; exact List.mem_toFinset.mpr (hf0Paths w hw_int k (Finset.mem_filter.mp hk).2)
          have hcard := le_trans (Finset.card_le_card hsub) (List.toFinset_card_le (S.f0Paths w))
          exact_mod_cast hcard
        have hsum_pi_R : (gw.sum_d0_K_I.hi : ℝ) / (2 : ℝ) ^ P ≤ Real.pi :=
          le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hsum_pi) (scale_pos P).le) hG.hpi.1
        have hΘ_cap_m : Mem P (∑ w ∈ intFin, vertexDefect FD.cwFan pts w) gw.Θ_cap_I := by
          have hm : Mem P (intList.map fun w => vertexDefect FD.cwFan pts w).sum
              (sumIval (intList.map fun w => G.K_I w)) := by
            apply mem_sumIval (by simp)
            intro i hi; simp only [List.length_map] at hi
            have hw_int : C.nRim ≤ intList[i].val := by
              have := (List.mem_filter.mp (List.getElem_mem hi)).2; simpa using this
            simpa using hG.hK_mem intList[i] hw_int
          rw [← List.sum_toFinset _ hintList_nd, hintList_fin] at hm
          exact mem_of_ivalSub hm hth_sub
        let dqR : Fin C.n → Fin C.n → ℝ := fun w u =>
          if w = u then 0 else if C.nRim ≤ w.val ∧ C.nRim ≤ u.val then (gw.dq_hi w u : ℝ) / (2 : ℝ) ^ P else ‖q0 w - q0 u‖
        have hdqR : ∀ w u : Fin C.n, ‖q0 w - q0 u‖ ≤ dqR w u := by
          intro w u; dsimp only [dqR]
          split_ifs with h1 h2
          · subst h1; simp
          · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h1) with hlt | hlt
            · have hd1 := List.all_eq_true.mp hdqOk w (List.mem_filter.mpr ⟨List.mem_finRange w, by simp [h2.1]⟩)
              have hd2 := List.all_eq_true.mp hd1 u (List.mem_filter.mpr ⟨List.mem_finRange u, by simp [h2.2]⟩)
              simp only [hlt, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hd2
              rw [norm_sub_rev, ← hd2.1]
              exact norm_sub_le_of_checkDist2Le (hq0_m u h2.2) (hq0_m w h2.1) hd2.2
            · have hd1 := List.all_eq_true.mp hdqOk u (List.mem_filter.mpr ⟨List.mem_finRange u, by simp [h2.2]⟩)
              have hd2 := List.all_eq_true.mp hd1 w (List.mem_filter.mpr ⟨List.mem_finRange w, by simp [h2.1]⟩)
              simp only [hlt, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hd2
              exact norm_sub_le_of_checkDist2Le (hq0_m w h2.1) (hq0_m u h2.2) hd2.2
          · exact le_rfl
        let δ0R : Fin C.n → ℝ := fun v => if C.nRim ≤ v.val then (S.δ0_hi v : ℝ) / (2 : ℝ) ^ P else 0
        have hδ0R_nn : ∀ v : Fin C.n, 0 ≤ δ0R v := fun v => by
          dsimp only [δ0R]; split_ifs with hv
          · exact div_nonneg (by exact_mod_cast (hδ0_all v hv).1) (scale_pos P).le
          · exact le_rfl
        let JqR : Fin C.n → ℝ := fun u => (gw.J_q_hi u : ℝ) / (2 : ℝ) ^ P
        have hJq_spec : ∀ u : Fin C.n, C.nRim ≤ u.val →
            0 ≤ JqR u ∧ ∑ w ∈ intFin.erase u, vertexDefect FD.cwFan pts w * (dqR w u + δ0R w + δ0R u) ≤ JqR u := by
          intro u hu
          have hj := List.all_eq_true.mp hjqOk u (List.mem_filter.mpr ⟨List.mem_finRange u, by simp [hu]⟩)
          simp only [decide_eq_true_eq] at hj
          refine ⟨div_nonneg (by exact_mod_cast hj.1) (scale_pos P).le, ?_⟩
          let fl := intList.filter fun w => w != u
          have hfl_nd : fl.Nodup := hintList_nd.filter _
          have hfl_fin : fl.toFinset = intFin.erase u := by
            apply Finset.ext; intro w; simp [fl, intList, intFin, bne_iff_ne]
          have hfold_eq : ∀ (l : List (Fin C.n)) (acc : ℤ),
              l.foldl (fun a w => a + (G.K_I w).hi * (gw.dq_hi w u + S.δ0_hi w + S.δ0_hi u)) acc =
              acc + (l.map fun w => (G.K_I w).hi * (gw.dq_hi w u + S.δ0_hi w + S.δ0_hi u)).sum := by
            intro l; induction l with
            | nil => intro acc; simp
            | cons a tl ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
          have hnum_le : ((fl.map fun w => (G.K_I w).hi * (gw.dq_hi w u + S.δ0_hi w + S.δ0_hi u)).sum : ℤ) ≤
              gw.J_q_hi u * (2 : ℤ) ^ P := by
            have := hj.2; rw [hfold_eq fl 0, zero_add] at this; exact this
          have hS : (0 : ℝ) < (2 : ℝ) ^ P := scale_pos P
          have hsum_le : ∑ w ∈ intFin.erase u, vertexDefect FD.cwFan pts w * (dqR w u + δ0R w + δ0R u) ≤
              ∑ w ∈ intFin.erase u, (((G.K_I w).hi * (gw.dq_hi w u + S.δ0_hi w + S.δ0_hi u) : ℤ) : ℝ) / ((2 : ℝ) ^ P * (2 : ℝ) ^ P) := by
            apply Finset.sum_le_sum; intro w hw
            have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
            have hw_int : C.nRim ≤ w.val := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2
            have hdq_nn : 0 ≤ dqR w u := le_trans (norm_nonneg _) (hdqR w u)
            have hdist_nn : 0 ≤ dqR w u + δ0R w + δ0R u := by linarith [hδ0R_nn w, hδ0R_nn u]
            have hK_le : vertexDefect FD.cwFan pts w ≤ ((G.K_I w).hi : ℝ) / (2 : ℝ) ^ P := (hG.hK_mem w hw_int).2
            have h1 := mul_le_mul_of_nonneg_right hK_le hdist_nn
            refine le_trans h1 (le_of_eq ?_)
            dsimp only [dqR, δ0R]; simp only [hwu, ↓reduceIte, hw_int, hu, and_self]
            push_cast; ring
          refine le_trans hsum_le ?_
          rw [← Finset.sum_div, ← hfl_fin, List.sum_toFinset _ hfl_nd]
          have hcast_sum : ∀ l : List (Fin C.n),
              (l.map fun w => (((G.K_I w).hi * (gw.dq_hi w u + S.δ0_hi w + S.δ0_hi u) : ℤ) : ℝ)).sum =
              (((l.map fun w => (G.K_I w).hi * (gw.dq_hi w u + S.δ0_hi w + S.δ0_hi u)).sum : ℤ) : ℝ) := by
            intro l; induction l with
            | nil => simp
            | cons a tl ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]
          rw [hcast_sum fl]
          have hnum_R : (((fl.map fun w => (G.K_I w).hi * (gw.dq_hi w u + S.δ0_hi w + S.δ0_hi u)).sum : ℤ) : ℝ) ≤
              (gw.J_q_hi u : ℝ) * (2 : ℝ) ^ P := by exact_mod_cast hnum_le
          have hdiv : (((fl.map fun w => (G.K_I w).hi * (gw.dq_hi w u + S.δ0_hi w + S.δ0_hi u)).sum : ℤ) : ℝ) / ((2 : ℝ) ^ P * (2 : ℝ) ^ P) ≤
              ((gw.J_q_hi u : ℝ) * (2 : ℝ) ^ P) / ((2 : ℝ) ^ P * (2 : ℝ) ^ P) :=
            div_le_div_of_nonneg_right hnum_R (mul_nonneg hS.le hS.le)
          refine le_trans hdiv (le_of_eq ?_)
          dsimp only [JqR]; field_simp [hS.ne']
        -- Verify `sinGlob` encloses `2 * sin(sum_d0_K_hi / 2)`!
        have hsinGlob_m : Mem P (2 * Real.sin (((gw.sum_d0_K_I.hi : ℝ) / (2 : ℝ) ^ P) / 2))
            (Ival.scaleNat 2 ((gw.sum_d0_K_I.divNat 2).sinOnHalfPi G.m)) := by
          have hhi_m : Mem P ((gw.sum_d0_K_I.hi : ℝ) / (2 : ℝ) ^ P) gw.sum_d0_K_I :=
            ⟨div_le_div_of_nonneg_right (Int.cast_le.mpr (by
              have hmem_s : Mem P (intList.map fun w => ((S.f0Paths w).length : ℝ) * vertexDefect FD.cwFan pts w).sum gw.sum_d0_K_I := by
                refine mem_of_ivalSub (mem_sumIval (by simp [intList]) fun i hi => ?_) hsum_sub
                simp only [List.length_map] at hi
                have hw_int : C.nRim ≤ intList[i].val := by
                  have := (List.mem_filter.mp (List.getElem_mem hi)).2; simpa using this
                simpa using (hG.hK_mem intList[i] hw_int).scaleNat _
              exact hmem_s.lo_le_hi)) (scale_pos P).le, le_rfl⟩
          have hhalf_m : Mem P (((gw.sum_d0_K_I.hi : ℝ) / (2 : ℝ) ^ P) / 2) (gw.sum_d0_K_I.divNat 2) := by
            simpa using hhi_m.divNat (by norm_num : 0 < 2)
          have hhalf_lo : 0 ≤ (gw.sum_d0_K_I.divNat 2).lo := by
            unfold Ival.divNat fdiv; exact Int.ediv_nonneg hsum_lo (by norm_num)
          have hhalf_le := hhalf_m.lo_le_hi
          simpa using (hhalf_m.sinOnHalfPi G.m hG.hpi (by omega) hhalf_hi).scaleNat 2
        -- Unpack `pathsAndContractionOk` for every interior `z`!
        have hpath_all : ∀ w : Fin C.n, C.nRim ≤ w.val →
            (∀ u ∈ gw.paths w, C.nRim ≤ u.val) ∧
            (gw.paths w).head? = some S.x ∧
            (gw.paths w).getLast? = some w ∧
            (∀ i (hi : i + 1 < (gw.paths w).length), primalAdj C.intEdges (gw.paths w)[i] (gw.paths w)[i + 1]) ∧
            0 < (gw.M_cand_hi w : ℝ) / (2 : ℝ) ^ P ∧
            (let p := gw.paths w
             let on_anc : Bool := match p with | _ :: v1 :: _ => decide (memFace v1 C.faces[S.fR]) | _ => false
             let jvs : List (Fin C.n) := match p with | [] => [S.x] | [_] => [S.x] | _ :: tl => if on_anc then tl else p
             ((List.range (p.length - 1)).map fun i =>
               if i == 0 && on_anc then (0 : ℝ)
               else 2 * Real.sin (((gw.sum_d0_K_I.hi : ℝ) / (2 : ℝ) ^ P) / 2) *
                 dist (pts (p.getD i S.x)) (pts (p.getD (i + 1) S.x))).sum +
             (jvs.map fun u => JqR u + 2 * δ0R u).sum +
             (jvs.map fun u =>
               ((∑ v ∈ intFin, vertexDefect FD.cwFan pts v) - vertexDefect FD.cwFan pts u) *
                 ((gw.M_cand_hi u : ℝ) / (2 : ℝ) ^ P) +
               ∑ v ∈ intFin.erase u, vertexDefect FD.cwFan pts v * ((gw.M_cand_hi v : ℝ) / (2 : ℝ) ^ P)).sum <
             (gw.M_cand_hi w : ℝ) / (2 : ℝ) ^ P) ∧
            (gw.M_cand_hi w : ℝ) / (2 : ℝ) ^ P + δ0R w ≤ (M_g w : ℝ) / (2 : ℝ) ^ P := by
          intro w hw
          have hp := List.all_eq_true.mp hpathsOk w (List.mem_filter.mpr ⟨List.mem_finRange w, by simp [hw]⟩)
          have ⟨hp_ok, hM_dec⟩ := Bool.and_eq_true_iff.mp hp
          simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hp_ok
          obtain ⟨⟨⟨hp_int, hp_hd⟩, hp_last⟩, hp_adj⟩ := hp_ok
          have ⟨hMpos, hMlt, hMsum⟩ := of_decide_eq_true hM_dec
          have hadj_w : ∀ i (hi : i + 1 < (gw.paths w).length),
              primalAdj C.intEdges (gw.paths w)[i] (gw.paths w)[i + 1] := by
            intro i hi
            have ha := hp_adj i (List.mem_range.mpr (by omega))
            simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ha
            have h1 : (gw.paths w).getD i S.x = (gw.paths w)[i] := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
            have h2 : (gw.paths w).getD (i + 1) S.x = (gw.paths w)[i + 1] := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
            rw [h1, h2] at ha
            rcases ha with ⟨e, he, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
            · left; have : e = ((gw.paths w)[i], (gw.paths w)[i + 1]) := Prod.ext e1 e2; rwa [← this]
            · right; have : e = ((gw.paths w)[i + 1], (gw.paths w)[i]) := Prod.ext e1 e2; rwa [← this]
          -- Enclose `edge_sum`, `jump_const`, `jump_lin` in `totalRhs`!
          let p := gw.paths w
          let on_anc : Bool := match p with | _ :: v1 :: _ => decide (memFace v1 C.faces[S.fR]) | _ => false
          let jvs : List (Fin C.n) := match p with | [] => [S.x] | [_] => [S.x] | _ :: tl => if on_anc then tl else p
          have hjvs_int : ∀ u ∈ jvs, C.nRim ≤ u.val := by
            intro u hu; dsimp only [jvs] at hu
            cases hpeq : p with
            | nil => rw [hpeq] at hu; simp at hu; subst hu; exact hx_int
            | cons a tl =>
              cases tl with
              | nil => rw [hpeq] at hu; simp at hu; subst hu; exact hx_int
              | cons b tl2 =>
                dsimp only [p] at hu hpeq
                rw [hpeq] at hu hp_int; split_ifs at hu
                · exact hp_int u (List.mem_cons_of_mem a hu)
                · exact hp_int u hu
          have hedge_m : Mem P (((List.range (p.length - 1)).map fun i =>
              if i == 0 && on_anc then (0 : ℝ)
              else 2 * Real.sin (((gw.sum_d0_K_I.hi : ℝ) / (2 : ℝ) ^ P) / 2) *
                dist (pts (p.getD i S.x)) (pts (p.getD (i + 1) S.x))).sum)
              (sumIval ((List.range (p.length - 1)).map fun i =>
                if i == 0 && on_anc then Ival.zero P
                else (Ival.scaleNat 2 ((gw.sum_d0_K_I.divNat 2).sinOnHalfPi G.m)).mul
                  (G.dist3I (p.getD i S.x) (p.getD (i + 1) S.x)))) := by
            apply mem_sumIval (by simp)
            intro i hi; simp only [List.length_map, List.length_range] at hi
            simp only [List.getElem_map, List.getElem_range]
            split_ifs
            · exact mem_zero P
            · have hi2 : i + 1 < p.length := by omega
              have h1 : p.getD i S.x = p[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
              have h2 : p.getD (i + 1) S.x = p[i + 1] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]; rfl
              rw [h1, h2]
              exact hsinGlob_m.mul (hG.hdist_adj_mem p[i] p[i + 1] (hadj_w i hi2)).1
          have hjc_m : Mem P ((jvs.map fun u => JqR u + 2 * δ0R u).sum)
              (sumIval (jvs.map fun u => Ival.pt P (gw.J_q_hi u + 2 * S.δ0_hi u))) := by
            apply mem_sumIval (by simp)
            intro i hi; simp only [List.length_map] at hi
            have hu_int := hjvs_int jvs[i] (List.getElem_mem hi)
            simp only [List.getElem_map]
            have heq : JqR jvs[i] + 2 * δ0R jvs[i] = ((gw.J_q_hi jvs[i] + 2 * S.δ0_hi jvs[i] : ℤ) : ℝ) / (2 : ℝ) ^ P := by
              dsimp only [JqR, δ0R]; simp only [hu_int, ↓reduceIte]; push_cast; ring
            rw [heq]; exact mem_pt P _
          let totalKM_I := sumIval (intList.map fun v => (G.K_I v).mul (Ival.pt P (gw.M_cand_hi v)))
          have htotKM_m : Mem P (∑ v ∈ intFin, vertexDefect FD.cwFan pts v * ((gw.M_cand_hi v : ℝ) / (2 : ℝ) ^ P)) totalKM_I := by
            have hm : Mem P (intList.map fun v => vertexDefect FD.cwFan pts v * ((gw.M_cand_hi v : ℝ) / (2 : ℝ) ^ P)).sum totalKM_I := by
              apply mem_sumIval (by simp)
              intro j hj; simp only [List.length_map] at hj
              have hv_int : C.nRim ≤ intList[j].val := by
                have := (List.mem_filter.mp (List.getElem_mem hj)).2; simpa using this
              simpa using (hG.hK_mem intList[j] hv_int).mul (mem_pt P _)
            rwa [← List.sum_toFinset _ hintList_nd, hintList_fin] at hm
          have hjl_m : Mem P ((jvs.map fun u =>
              ((∑ v ∈ intFin, vertexDefect FD.cwFan pts v) - vertexDefect FD.cwFan pts u) *
                ((gw.M_cand_hi u : ℝ) / (2 : ℝ) ^ P) +
              ∑ v ∈ intFin.erase u, vertexDefect FD.cwFan pts v * ((gw.M_cand_hi v : ℝ) / (2 : ℝ) ^ P)).sum)
              (sumIval (jvs.map fun u =>
                ((gw.Θ_cap_I.sub (G.K_I u)).mul (Ival.pt P (gw.M_cand_hi u))).add
                  (totalKM_I.sub ((G.K_I u).mul (Ival.pt P (gw.M_cand_hi u)))))) := by
            apply mem_sumIval (by simp)
            intro i hi; simp only [List.length_map] at hi
            have hu_int := hjvs_int jvs[i] (List.getElem_mem hi)
            have hu_fin : jvs[i] ∈ intFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_int⟩
            simp only [List.getElem_map]
            apply Mem.add
            · exact (hΘ_cap_m.sub (hG.hK_mem jvs[i] hu_int)).mul (mem_pt P _)
            · rw [Finset.sum_erase_eq_sub hu_fin]
              exact htotKM_m.sub ((hG.hK_mem jvs[i] hu_int).mul (mem_pt P _))
          have htot_m := (hedge_m.add hjc_m).add hjl_m
          refine ⟨hp_int, hp_hd, hp_last, hadj_w, div_pos (Int.cast_pos.mpr hMpos) (scale_pos P),
            htot_m.lt_of_hi_lt_lo (mem_pt P _) hMlt, ?_⟩
          dsimp only [δ0R]; simp only [hw, ↓reduceIte]
          have h1 : ((gw.M_cand_hi w + S.δ0_hi w : ℤ) : ℝ) / (2 : ℝ) ^ P ≤ (M_g w : ℝ) / (2 : ℝ) ^ P :=
            div_le_div_of_nonneg_right (Int.cast_le.mpr hMsum) (scale_pos P).le
          push_cast at h1; rw [add_div] at h1; exact h1
        have hglob := global_fp_vertex_drift_le C FD hFD pts hG.hpts_inj hG.hface_inj hG.hdist_pos
          hG.hheight_face hG.hheight_fan hG.hK_nn φ hdev hno hpos_all par Tstar hrim hTconn hhinged hcompl
          W.par0 hrim0 U0 hU0_ref S.x hx_int S.fR (memFace_of_isCyclicTriple hcycR (Or.inr (Or.inl rfl)))
          hanchor q0 δ0R dqR (fun v hv fi hfi => by dsimp only [δ0R]; simp only [hv, ↓reduceIte]; exact (hδ0_all v hv).2 fi hfi)
          hδ0R_nn hdqR ((gw.sum_d0_K_I.hi : ℝ) / (2 : ℝ) ^ P) (∑ w ∈ intFin, vertexDefect FD.cwFan pts w)
          hsum_d0_le hsum_pi_R rfl JqR (fun u hu => (hJq_spec u hu).2) (fun u hu => (hJq_spec u hu).1)
          gw.paths (fun w hw => (hpath_all w hw).1) (fun w hw => (hpath_all w hw).2.1)
          (fun w hw => (hpath_all w hw).2.2.1) (fun w hw => (hpath_all w hw).2.2.2.1)
          (fun w => (gw.M_cand_hi w : ℝ) / (2 : ℝ) ^ P) (fun w hw => (hpath_all w hw).2.2.2.2.1)
          (fun w hw => (hpath_all w hw).2.2.2.2.2.1) z hz
        exact le_trans hglob (hpath_all z hz).2.2.2.2.2.2

end Durer.Finite3DCapBridge

end
