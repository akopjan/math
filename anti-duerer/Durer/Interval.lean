module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

public section

/-!
# Verified Pure-Kernel Fixed-Precision Dyadic Interval Arithmetic

Fixed-precision scaled-integer intervals `Ival P` represent `[lo / 2^P, hi / 2^P] ⊆ ℝ`.
All operations use pure `ℤ` / `ℕ` arithmetic (`Int.ediv`, `Nat.shiftLeft`, `Nat.sqrt`)
with zero `Int.gcd` calls, so `decide +kernel` reduces 128–200 bit interval expressions
directly inside the Lean 4 kernel using only standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

namespace Durer.Interval

/-- Fixed-precision dyadic interval representing `[lo / 2^P, hi / 2^P]`. -/
structure Ival (P : ℕ) where
  lo : ℤ
  hi : ℤ
deriving DecidableEq, Repr

/-- `2 ^ P` computed via `Nat.shiftLeft` for fast kernel reduction. -/
@[expose] def pow2Nat (P : ℕ) : ℕ := Nat.shiftLeft 1 P

theorem pow2Nat_eq (P : ℕ) : pow2Nat P = 2 ^ P := by
  unfold pow2Nat
  exact Nat.one_shiftLeft P

theorem pow2Nat_pos (P : ℕ) : 0 < pow2Nat P := by
  rw [pow2Nat_eq]; positivity

/-- `2 ^ P` as an integer. -/
@[expose] def pow2 (P : ℕ) : ℤ := Int.ofNat (pow2Nat P)

theorem pow2_eq (P : ℕ) : (pow2 P : ℝ) = (2 : ℝ) ^ P := by
  change ((pow2Nat P : ℤ) : ℝ) = (2 : ℝ) ^ P
  rw [Int.cast_natCast, pow2Nat_eq]
  norm_cast

theorem scale_pos (P : ℕ) : (0 : ℝ) < (2 : ℝ) ^ P := by positivity

/-- Exact floor division `⌊a / d⌋` for `d > 0`. -/
@[expose] def fdiv (a : ℤ) (d : ℕ) : ℤ := Int.ediv a (Int.ofNat d)

/-- Exact ceiling division `⌈a / d⌉` for `d > 0`. -/
@[expose] def cdiv (a : ℤ) (d : ℕ) : ℤ := Int.ediv (a + Int.ofNat d - 1) (Int.ofNat d)

/-- Exact floor division by `2 ^ P`. -/
@[expose] def fdivPow2 (P : ℕ) (a : ℤ) : ℤ := fdiv a (pow2Nat P)

/-- Exact ceiling division by `2 ^ P`. -/
@[expose] def cdivPow2 (P : ℕ) (a : ℤ) : ℤ := cdiv a (pow2Nat P)

theorem fdiv_mul_le (a : ℤ) {d : ℕ} (hd : 0 < d) :
    (fdiv a d : ℝ) * (d : ℝ) ≤ (a : ℝ) := by
  unfold fdiv
  have hd0 : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
  have hmod : 0 ≤ a % (d : ℤ) := Int.emod_nonneg a (ne_of_gt hd0)
  have hdiv : (d : ℤ) * (a / (d : ℤ)) + a % (d : ℤ) = a := Int.mul_ediv_add_emod a (d : ℤ)
  have hle : (a / (d : ℤ)) * (d : ℤ) ≤ a := by
    have hc : (a / (d : ℤ)) * (d : ℤ) = (d : ℤ) * (a / (d : ℤ)) := mul_comm _ _
    linarith
  exact_mod_cast hle

theorem le_cdiv_mul (a : ℤ) {d : ℕ} (hd : 0 < d) :
    (a : ℝ) ≤ (cdiv a d : ℝ) * (d : ℝ) := by
  unfold cdiv
  have hd0 : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
  have hmod : (a + (d : ℤ) - 1) % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos _ hd0
  have hdiv : (d : ℤ) * ((a + (d : ℤ) - 1) / (d : ℤ)) + (a + (d : ℤ) - 1) % (d : ℤ) =
      a + (d : ℤ) - 1 := Int.mul_ediv_add_emod _ (d : ℤ)
  have hle : a ≤ ((a + (d : ℤ) - 1) / (d : ℤ)) * (d : ℤ) := by
    have hc : ((a + (d : ℤ) - 1) / (d : ℤ)) * (d : ℤ) =
        (d : ℤ) * ((a + (d : ℤ) - 1) / (d : ℤ)) := mul_comm _ _
    omega
  exact_mod_cast hle

theorem fdiv_le_div (a : ℤ) {d : ℕ} (hd : 0 < d) :
    (fdiv a d : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [le_div_iff₀ hdR]
  exact fdiv_mul_le a hd

theorem div_le_cdiv (a : ℤ) {d : ℕ} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ (cdiv a d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [div_le_iff₀ hdR]
  exact le_cdiv_mul a hd

theorem fdivPow2_le_div (P : ℕ) (a : ℤ) :
    (fdivPow2 P a : ℝ) ≤ (a : ℝ) / (2 : ℝ) ^ P := by
  have h := fdiv_le_div a (pow2Nat_pos P)
  unfold fdivPow2
  have hcast : ((pow2Nat P : ℕ) : ℝ) = (2 : ℝ) ^ P := by
    rw [pow2Nat_eq]; norm_cast
  rwa [hcast] at h

theorem div_le_cdivPow2 (P : ℕ) (a : ℤ) :
    (a : ℝ) / (2 : ℝ) ^ P ≤ (cdivPow2 P a : ℝ) := by
  have h := div_le_cdiv a (pow2Nat_pos P)
  unfold cdivPow2
  have hcast : ((pow2Nat P : ℕ) : ℝ) = (2 : ℝ) ^ P := by
    rw [pow2Nat_eq]; norm_cast
  rwa [hcast] at h

/-- Interval membership semantics: `x ∈ [I.lo / 2^P, I.hi / 2^P]`. -/
@[expose] def Mem (P : ℕ) (x : ℝ) (I : Ival P) : Prop :=
  (I.lo : ℝ) / (2 : ℝ) ^ P ≤ x ∧ x ≤ (I.hi : ℝ) / (2 : ℝ) ^ P

theorem mem_iff_mul (P : ℕ) (x : ℝ) (I : Ival P) :
    Mem P x I ↔ (I.lo : ℝ) ≤ x * (2 : ℝ) ^ P ∧ x * (2 : ℝ) ^ P ≤ (I.hi : ℝ) := by
  have hpos := scale_pos P
  unfold Mem
  rw [div_le_iff₀ hpos, le_div_iff₀ hpos]

theorem Mem.mono {P : ℕ} {x : ℝ} {I J : Ival P}
    (hx : Mem P x I) (hlo : J.lo ≤ I.lo) (hhi : I.hi ≤ J.hi) : Mem P x J := by
  have hpos := scale_pos P
  refine ⟨le_trans ?_ hx.1, le_trans hx.2 ?_⟩
  · exact div_le_div_of_nonneg_right (Int.cast_le.mpr hlo) hpos.le
  · exact div_le_div_of_nonneg_right (Int.cast_le.mpr hhi) hpos.le

theorem Mem.lo_le_hi {P : ℕ} {x : ℝ} {I : Ival P} (hx : Mem P x I) : I.lo ≤ I.hi := by
  rw [mem_iff_mul] at hx
  exact_mod_cast le_trans hx.1 hx.2

theorem Mem.pos_of_lo_pos {P : ℕ} {x : ℝ} {I : Ival P} (hx : Mem P x I) (h : 0 < I.lo) :
    0 < x := by
  have h1 : (0 : ℝ) < (I.lo : ℝ) / (2 : ℝ) ^ P := div_pos (Int.cast_pos.mpr h) (scale_pos P)
  exact lt_of_lt_of_le h1 hx.1

theorem Mem.nonneg_of_lo_nonneg {P : ℕ} {x : ℝ} {I : Ival P} (hx : Mem P x I) (h : 0 ≤ I.lo) :
    0 ≤ x := by
  have h0 : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast h
  have h1 : (0 : ℝ) ≤ (I.lo : ℝ) / (2 : ℝ) ^ P := div_nonneg h0 (scale_pos P).le
  exact le_trans h1 hx.1

theorem Mem.neg_of_hi_neg {P : ℕ} {x : ℝ} {I : Ival P} (hx : Mem P x I) (h : I.hi < 0) :
    x < 0 := by
  have h1 : (I.hi : ℝ) / (2 : ℝ) ^ P < 0 := div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr h) (scale_pos P)
  exact lt_of_le_of_lt hx.2 h1

theorem Mem.nonpos_of_hi_nonpos {P : ℕ} {x : ℝ} {I : Ival P} (hx : Mem P x I) (h : I.hi ≤ 0) :
    x ≤ 0 := by
  have h0 : (I.hi : ℝ) ≤ 0 := by exact_mod_cast h
  have h1 : (I.hi : ℝ) / (2 : ℝ) ^ P ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 (scale_pos P).le
  exact le_trans hx.2 h1

theorem Mem.lt_of_hi_lt_lo {P : ℕ} {x y : ℝ} {I J : Ival P}
    (hx : Mem P x I) (hy : Mem P y J) (h : I.hi < J.lo) : x < y := by
  have h1 : (I.hi : ℝ) / (2 : ℝ) ^ P < (J.lo : ℝ) / (2 : ℝ) ^ P :=
    div_lt_div_of_pos_right (Int.cast_lt.mpr h) (scale_pos P)
  exact lt_of_le_of_lt hx.2 (lt_of_lt_of_le h1 hy.1)

theorem Mem.le_of_hi_le_lo {P : ℕ} {x y : ℝ} {I J : Ival P}
    (hx : Mem P x I) (hy : Mem P y J) (h : I.hi ≤ J.lo) : x ≤ y := by
  have h1 : (I.hi : ℝ) / (2 : ℝ) ^ P ≤ (J.lo : ℝ) / (2 : ℝ) ^ P :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr h) (scale_pos P).le
  exact le_trans hx.2 (le_trans h1 hy.1)

/-! ## Constants and Rational Enclosures -/

namespace Ival

@[expose] def zero (P : ℕ) : Ival P := ⟨0, 0⟩
@[expose] def one (P : ℕ) : Ival P := ⟨pow2 P, pow2 P⟩
@[expose] def ofInt (P : ℕ) (n : ℤ) : Ival P := ⟨n * pow2 P, n * pow2 P⟩
@[expose] def pt (P : ℕ) (a : ℤ) : Ival P := ⟨a, a⟩

/-- Outward-rounded enclosure of `p / q` for `q > 0`. -/
@[expose] def ofRat (P : ℕ) (p : ℤ) (q : ℕ) : Ival P :=
  ⟨fdiv (p * pow2 P) q, cdiv (p * pow2 P) q⟩

/-- Outward-rounded enclosure of a rational `r : ℚ`. -/
@[expose] def ofQ (P : ℕ) (r : ℚ) : Ival P := ofRat P r.num r.den

@[expose] def join {P : ℕ} (I J : Ival P) : Ival P := ⟨min I.lo J.lo, max I.hi J.hi⟩
@[expose] def neg {P : ℕ} (I : Ival P) : Ival P := ⟨-I.hi, -I.lo⟩
@[expose] def add {P : ℕ} (I J : Ival P) : Ival P := ⟨I.lo + J.lo, I.hi + J.hi⟩
@[expose] def sub {P : ℕ} (I J : Ival P) : Ival P := ⟨I.lo - J.hi, I.hi - J.lo⟩

@[expose] def scaleNat {P : ℕ} (n : ℕ) (I : Ival P) : Ival P :=
  ⟨Int.ofNat n * I.lo, Int.ofNat n * I.hi⟩

@[expose] def scaleInt {P : ℕ} (n : ℤ) (I : Ival P) : Ival P :=
  if 0 ≤ n then ⟨n * I.lo, n * I.hi⟩ else ⟨n * I.hi, n * I.lo⟩

@[expose] def divNat {P : ℕ} (I : Ival P) (n : ℕ) : Ival P :=
  ⟨fdiv I.lo n, cdiv I.hi n⟩

/-- Outward-rounded multiplication of two intervals. -/
@[expose] def mul {P : ℕ} (I J : Ival P) : Ival P :=
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  ⟨fdivPow2 P (min (min p1 p2) (min p3 p4)),
   cdivPow2 P (max (max p1 p2) (max p3 p4))⟩

/-- Tighter outward-rounded squaring of an interval. -/
@[expose] def sq {P : ℕ} (I : Ival P) : Ival P :=
  if 0 ≤ I.lo then
    ⟨fdivPow2 P (I.lo * I.lo), cdivPow2 P (I.hi * I.hi)⟩
  else if I.hi ≤ 0 then
    ⟨fdivPow2 P (I.hi * I.hi), cdivPow2 P (I.lo * I.lo)⟩
  else
    ⟨0, cdivPow2 P (max (I.lo * I.lo) (I.hi * I.hi))⟩

/-- Outward-rounded absolute value of an interval. -/
@[expose] def abs {P : ℕ} (I : Ival P) : Ival P :=
  if 0 ≤ I.lo then I
  else if I.hi ≤ 0 then neg I
  else ⟨0, max (-I.lo) I.hi⟩

@[expose] def imax {P : ℕ} (I J : Ival P) : Ival P := ⟨max I.lo J.lo, max I.hi J.hi⟩
@[expose] def imin {P : ℕ} (I J : Ival P) : Ival P := ⟨min I.lo J.lo, min I.hi J.hi⟩

/-- Outward-rounded reciprocal for strictly positive intervals (`0 < I.lo`). -/
@[expose] def invPos {P : ℕ} (I : Ival P) : Ival P :=
  let num : ℤ := pow2 (2 * P)
  ⟨fdiv num I.hi.toNat, cdiv num I.lo.toNat⟩

/-- Outward-rounded reciprocal for intervals bounded away from zero (`0 < I.lo ∨ I.hi < 0`). -/
@[expose] def inv {P : ℕ} (I : Ival P) : Ival P :=
  if 0 < I.lo then invPos I else neg (invPos (neg I))

/-- Outward-rounded division `I / J` for `J` bounded away from zero. -/
@[expose] def div {P : ℕ} (I J : Ival P) : Ival P := mul I (inv J)

@[expose] def pow {P : ℕ} (I : Ival P) : ℕ → Ival P
  | 0 => one P
  | n + 1 => mul (pow I n) I

/-- O(1) kernel witness check certifying `W` encloses `√x` for all `x ∈ I`. -/
@[expose] def checkSqrt {P : ℕ} (I W : Ival P) : Bool :=
  decide (0 ≤ W.lo ∧ W.lo ≤ W.hi ∧
    W.lo * W.lo ≤ I.lo * pow2 P ∧ I.hi * pow2 P ≤ W.hi * W.hi)

/-- Exact computable outward-rounded square root via `Nat.sqrt` (for `0 ≤ I.lo`). -/
@[expose] def sqrt {P : ℕ} (I : Ival P) : Ival P :=
  let a := Nat.sqrt (I.lo.toNat * pow2Nat P)
  let hiScaled := I.hi.toNat * pow2Nat P
  let b0 := Nat.sqrt hiScaled
  let b := if b0 * b0 = hiScaled then b0 else b0 + 1
  ⟨Int.ofNat a, Int.ofNat b⟩

end Ival

theorem mem_zero (P : ℕ) : Mem P 0 (Ival.zero P) := by
  simp [Mem, Ival.zero]

theorem mem_one (P : ℕ) : Mem P 1 (Ival.one P) := by
  simp [Mem, Ival.one, pow2_eq]

theorem mem_ofInt (P : ℕ) (n : ℤ) : Mem P (n : ℝ) (Ival.ofInt P n) := by
  have hpos := (scale_pos P).ne'
  simp [Mem, Ival.ofInt, pow2_eq, mul_div_cancel_right₀ _ hpos]

theorem mem_pt (P : ℕ) (a : ℤ) : Mem P ((a : ℝ) / (2 : ℝ) ^ P) (Ival.pt P a) :=
  ⟨le_rfl, le_rfl⟩

theorem mem_ofRat (P : ℕ) (p : ℤ) {q : ℕ} (hq : 0 < q) :
    Mem P ((p : ℝ) / (q : ℝ)) (Ival.ofRat P p q) := by
  rw [mem_iff_mul]
  unfold Ival.ofRat
  have h1 := fdiv_le_div (p * pow2 P) hq
  have h2 := div_le_cdiv (p * pow2 P) hq
  simp only [Int.cast_mul, pow2_eq] at h1 h2
  rw [mul_div_right_comm] at h1 h2
  exact ⟨h1, h2⟩

theorem mem_ofQ (P : ℕ) (r : ℚ) : Mem P (r : ℝ) (Ival.ofQ P r) := by
  have hr : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
    exact_mod_cast r.num_div_den.symm
  rw [hr]
  exact mem_ofRat P r.num r.pos

/-! ## Soundness of Interval Lattice & Arithmetic Operations -/

theorem Mem.join_left {P : ℕ} {x : ℝ} {I J : Ival P} (hx : Mem P x I) :
    Mem P x (I.join J) :=
  hx.mono (min_le_left _ _) (le_max_left _ _)

theorem Mem.join_right {P : ℕ} {x : ℝ} {I J : Ival P} (hx : Mem P x J) :
    Mem P x (I.join J) :=
  hx.mono (min_le_right _ _) (le_max_right _ _)

theorem Mem.neg {P : ℕ} {x : ℝ} {I : Ival P} (hx : Mem P x I) : Mem P (-x) I.neg := by
  rw [mem_iff_mul] at hx ⊢
  unfold Ival.neg
  push_cast
  constructor <;> linarith

theorem Mem.add {P : ℕ} {x y : ℝ} {I J : Ival P} (hx : Mem P x I) (hy : Mem P y J) :
    Mem P (x + y) (I.add J) := by
  rw [mem_iff_mul] at hx hy ⊢
  unfold Ival.add
  push_cast
  constructor <;> linarith

theorem Mem.sub {P : ℕ} {x y : ℝ} {I J : Ival P} (hx : Mem P x I) (hy : Mem P y J) :
    Mem P (x - y) (I.sub J) := by
  rw [mem_iff_mul] at hx hy ⊢
  unfold Ival.sub
  push_cast
  constructor <;> linarith

theorem Mem.scaleNat {P : ℕ} (n : ℕ) {x : ℝ} {I : Ival P} (hx : Mem P x I) :
    Mem P ((n : ℝ) * x) (I.scaleNat n) := by
  rw [mem_iff_mul] at hx ⊢
  unfold Ival.scaleNat
  push_cast
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  constructor
  · calc (n : ℝ) * (I.lo : ℝ) ≤ (n : ℝ) * (x * (2 : ℝ) ^ P) := mul_le_mul_of_nonneg_left hx.1 hn
      _ = (n : ℝ) * x * (2 : ℝ) ^ P := by ring
  · calc (n : ℝ) * x * (2 : ℝ) ^ P = (n : ℝ) * (x * (2 : ℝ) ^ P) := by ring
      _ ≤ (n : ℝ) * (I.hi : ℝ) := mul_le_mul_of_nonneg_left hx.2 hn

theorem Mem.scaleInt {P : ℕ} (n : ℤ) {x : ℝ} {I : Ival P} (hx : Mem P x I) :
    Mem P ((n : ℝ) * x) (I.scaleInt n) := by
  rw [mem_iff_mul] at hx ⊢
  unfold Ival.scaleInt
  split_ifs with hn
  · have hnR : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast
    constructor <;> nlinarith
  · have hnR : (n : ℝ) ≤ 0 := by
      have : n ≤ 0 := le_of_not_ge hn
      exact_mod_cast this
    push_cast
    constructor <;> nlinarith

theorem Mem.divNat {P : ℕ} {x : ℝ} {I : Ival P} {n : ℕ} (hx : Mem P x I) (hn : 0 < n) :
    Mem P (x / (n : ℝ)) (I.divNat n) := by
  rw [mem_iff_mul] at hx ⊢
  unfold Ival.divNat
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlo := fdiv_le_div I.lo hn
  have hhi := div_le_cdiv I.hi hn
  constructor
  · calc (fdiv I.lo n : ℝ) ≤ (I.lo : ℝ) / (n : ℝ) := hlo
      _ ≤ (x * (2 : ℝ) ^ P) / (n : ℝ) := div_le_div_of_nonneg_right hx.1 hnR.le
      _ = x / (n : ℝ) * (2 : ℝ) ^ P := by ring
  · calc x / (n : ℝ) * (2 : ℝ) ^ P = (x * (2 : ℝ) ^ P) / (n : ℝ) := by ring
      _ ≤ (I.hi : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hx.2 hnR.le
      _ ≤ (cdiv I.hi n : ℝ) := hhi

private theorem mul_corners_bounds {a b c d x y : ℝ}
    (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have h1 : min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
    rcases le_total 0 y with hv | hv
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx1 hv),
             le_trans (mul_le_mul_of_nonneg_right hx2 hv) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx2 hv),
             le_trans (mul_le_mul_of_nonpos_right hx1 hv) (le_max_left _ _)⟩
  have ha : min (a * c) (a * d) ≤ a * y ∧ a * y ≤ max (a * c) (a * d) := by
    rcases le_total 0 a with ha0 | ha0
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy1 ha0),
             le_trans (mul_le_mul_of_nonneg_left hy2 ha0) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy2 ha0),
             le_trans (mul_le_mul_of_nonpos_left hy1 ha0) (le_max_left _ _)⟩
  have hb : min (b * c) (b * d) ≤ b * y ∧ b * y ≤ max (b * c) (b * d) := by
    rcases le_total 0 b with hb0 | hb0
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy1 hb0),
             le_trans (mul_le_mul_of_nonneg_left hy2 hb0) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy2 hb0),
             le_trans (mul_le_mul_of_nonpos_left hy1 hb0) (le_max_left _ _)⟩
  exact ⟨le_trans (min_le_min ha.1 hb.1) h1.1, le_trans h1.2 (max_le_max ha.2 hb.2)⟩

theorem Mem.mul {P : ℕ} {x y : ℝ} {I J : Ival P} (hx : Mem P x I) (hy : Mem P y J) :
    Mem P (x * y) (I.mul J) := by
  rw [mem_iff_mul] at hx hy ⊢
  unfold Ival.mul
  dsimp only
  have hpos := scale_pos P
  have hb := mul_corners_bounds hx.1 hx.2 hy.1 hy.2
  have hxy : (x * (2 : ℝ) ^ P) * (y * (2 : ℝ) ^ P) / (2 : ℝ) ^ P = x * y * (2 : ℝ) ^ P := by
    field_simp
  constructor
  · calc (fdivPow2 P (min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))) : ℝ)
        ≤ ((min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ) /
            (2 : ℝ) ^ P := fdivPow2_le_div P _
      _ ≤ (x * (2 : ℝ) ^ P) * (y * (2 : ℝ) ^ P) / (2 : ℝ) ^ P := by
          apply div_le_div_of_nonneg_right _ hpos.le
          push_cast
          exact hb.1
      _ = x * y * (2 : ℝ) ^ P := hxy
  · calc x * y * (2 : ℝ) ^ P
        = (x * (2 : ℝ) ^ P) * (y * (2 : ℝ) ^ P) / (2 : ℝ) ^ P := hxy.symm
      _ ≤ ((max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ) /
            (2 : ℝ) ^ P := by
          apply div_le_div_of_nonneg_right _ hpos.le
          push_cast
          exact hb.2
      _ ≤ (cdivPow2 P (max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))) : ℝ) :=
          div_le_cdivPow2 P _

theorem Mem.sq {P : ℕ} {x : ℝ} {I : Ival P} (hx : Mem P x I) : Mem P (x ^ 2) I.sq := by
  rw [mem_iff_mul] at hx ⊢
  unfold Ival.sq
  have hpos := scale_pos P
  have hsq : (x * (2 : ℝ) ^ P) ^ 2 / (2 : ℝ) ^ P = x ^ 2 * (2 : ℝ) ^ P := by field_simp
  split_ifs with h1 h2
  · have h1R : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast h1
    constructor
    · calc (fdivPow2 P (I.lo * I.lo) : ℝ)
          ≤ ((I.lo * I.lo : ℤ) : ℝ) / (2 : ℝ) ^ P := fdivPow2_le_div P _
        _ ≤ (x * (2 : ℝ) ^ P) ^ 2 / (2 : ℝ) ^ P := by
            apply div_le_div_of_nonneg_right _ hpos.le
            push_cast; nlinarith
        _ = x ^ 2 * (2 : ℝ) ^ P := hsq
    · calc x ^ 2 * (2 : ℝ) ^ P = (x * (2 : ℝ) ^ P) ^ 2 / (2 : ℝ) ^ P := hsq.symm
        _ ≤ ((I.hi * I.hi : ℤ) : ℝ) / (2 : ℝ) ^ P := by
            apply div_le_div_of_nonneg_right _ hpos.le
            push_cast; nlinarith
        _ ≤ (cdivPow2 P (I.hi * I.hi) : ℝ) := div_le_cdivPow2 P _
  · have h2R : (I.hi : ℝ) ≤ 0 := by exact_mod_cast h2
    constructor
    · calc (fdivPow2 P (I.hi * I.hi) : ℝ)
          ≤ ((I.hi * I.hi : ℤ) : ℝ) / (2 : ℝ) ^ P := fdivPow2_le_div P _
        _ ≤ (x * (2 : ℝ) ^ P) ^ 2 / (2 : ℝ) ^ P := by
            apply div_le_div_of_nonneg_right _ hpos.le
            push_cast; nlinarith
        _ = x ^ 2 * (2 : ℝ) ^ P := hsq
    · calc x ^ 2 * (2 : ℝ) ^ P = (x * (2 : ℝ) ^ P) ^ 2 / (2 : ℝ) ^ P := hsq.symm
        _ ≤ ((I.lo * I.lo : ℤ) : ℝ) / (2 : ℝ) ^ P := by
            apply div_le_div_of_nonneg_right _ hpos.le
            push_cast; nlinarith
        _ ≤ (cdivPow2 P (I.lo * I.lo) : ℝ) := div_le_cdivPow2 P _
  · constructor
    · push_cast; positivity
    · calc x ^ 2 * (2 : ℝ) ^ P = (x * (2 : ℝ) ^ P) ^ 2 / (2 : ℝ) ^ P := hsq.symm
        _ ≤ ((max (I.lo * I.lo) (I.hi * I.hi) : ℤ) : ℝ) / (2 : ℝ) ^ P := by
            apply div_le_div_of_nonneg_right _ hpos.le
            push_cast
            rcases le_total 0 (x * (2 : ℝ) ^ P) with hx0 | hx0
            · exact le_trans (by nlinarith) (le_max_right _ _)
            · exact le_trans (by nlinarith) (le_max_left _ _)
        _ ≤ (cdivPow2 P (max (I.lo * I.lo) (I.hi * I.hi)) : ℝ) := div_le_cdivPow2 P _

theorem Mem.abs {P : ℕ} {x : ℝ} {I : Ival P} (hx : Mem P x I) : Mem P |x| I.abs := by
  unfold Ival.abs
  split_ifs with h1 h2
  · rw [abs_of_nonneg (hx.nonneg_of_lo_nonneg h1)]
    exact hx
  · rw [abs_of_nonpos (hx.nonpos_of_hi_nonpos h2)]
    exact hx.neg
  · rw [mem_iff_mul] at hx ⊢
    constructor
    · push_cast; positivity
    · push_cast
      rw [← abs_of_pos (scale_pos P), ← abs_mul, abs_le]
      exact ⟨by linarith [le_max_left (-(I.lo : ℝ)) (I.hi : ℝ)],
             by linarith [le_max_right (-(I.lo : ℝ)) (I.hi : ℝ)]⟩

theorem Mem.max {P : ℕ} {x y : ℝ} {I J : Ival P} (hx : Mem P x I) (hy : Mem P y J) :
    Mem P (max x y) (I.imax J) := by
  rw [mem_iff_mul] at hx hy ⊢
  unfold Ival.imax
  push_cast
  have hpos := scale_pos P
  rw [max_mul_of_nonneg _ _ hpos.le]
  exact ⟨max_le_max hx.1 hy.1, max_le_max hx.2 hy.2⟩

theorem Mem.min {P : ℕ} {x y : ℝ} {I J : Ival P} (hx : Mem P x I) (hy : Mem P y J) :
    Mem P (min x y) (I.imin J) := by
  rw [mem_iff_mul] at hx hy ⊢
  unfold Ival.imin
  push_cast
  have hpos := scale_pos P
  rw [min_mul_of_nonneg _ _ hpos.le]
  exact ⟨min_le_min hx.1 hy.1, min_le_min hx.2 hy.2⟩

theorem Mem.invPos {P : ℕ} {x : ℝ} {I : Ival P} (hx : Mem P x I) (hpos : 0 < I.lo) :
    Mem P x⁻¹ I.invPos := by
  have hle : I.lo ≤ I.hi := hx.lo_le_hi
  have hhi_pos : 0 < I.hi := lt_of_lt_of_le hpos hle
  have hlo_nat : 0 < I.lo.toNat := by omega
  have hhi_nat : 0 < I.hi.toNat := by omega
  have hlo_eq : (I.lo.toNat : ℝ) = (I.lo : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hpos.le
  have hhi_eq : (I.hi.toNat : ℝ) = (I.hi : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hhi_pos.le
  have hx_pos : 0 < x := hx.pos_of_lo_pos hpos
  have hs_pos := scale_pos P
  rw [mem_iff_mul] at hx ⊢
  unfold Ival.invPos
  dsimp only
  have hnum : (pow2 (2 * P) : ℝ) = (2 : ℝ) ^ P * (2 : ℝ) ^ P := by
    rw [pow2_eq, two_mul, pow_add]
  have hlo_R : (0 : ℝ) < (I.lo : ℝ) := Int.cast_pos.mpr hpos
  constructor
  · calc (fdiv (pow2 (2 * P)) I.hi.toNat : ℝ)
        ≤ (pow2 (2 * P) : ℝ) / (I.hi.toNat : ℝ) := fdiv_le_div _ hhi_nat
      _ = ((2 : ℝ) ^ P * (2 : ℝ) ^ P) / (I.hi : ℝ) := by rw [hnum, hhi_eq]
      _ ≤ ((2 : ℝ) ^ P * (2 : ℝ) ^ P) / (x * (2 : ℝ) ^ P) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity) hx.2
      _ = x⁻¹ * (2 : ℝ) ^ P := by field_simp
  · calc x⁻¹ * (2 : ℝ) ^ P
        = ((2 : ℝ) ^ P * (2 : ℝ) ^ P) / (x * (2 : ℝ) ^ P) := by field_simp
      _ ≤ ((2 : ℝ) ^ P * (2 : ℝ) ^ P) / (I.lo : ℝ) := by
          apply div_le_div_of_nonneg_left (by positivity) hlo_R hx.1
      _ = (pow2 (2 * P) : ℝ) / (I.lo.toNat : ℝ) := by rw [hnum, hlo_eq]
      _ ≤ (cdiv (pow2 (2 * P)) I.lo.toNat : ℝ) := div_le_cdiv _ hlo_nat

theorem Mem.inv {P : ℕ} {x : ℝ} {I : Ival P} (hx : Mem P x I)
    (hnz : 0 < I.lo ∨ I.hi < 0) : Mem P x⁻¹ I.inv := by
  unfold Ival.inv
  split_ifs with h
  · exact hx.invPos h
  · rcases hnz with h1 | h2
    · exact absurd h1 h
    · have hneg := hx.neg.invPos (by simp [Ival.neg]; omega)
      have := hneg.neg
      rwa [inv_neg, neg_neg] at this

theorem Mem.div {P : ℕ} {x y : ℝ} {I J : Ival P} (hx : Mem P x I) (hy : Mem P y J)
    (hnz : 0 < J.lo ∨ J.hi < 0) : Mem P (x / y) (I.div J) := by
  rw [div_eq_mul_inv]
  exact hx.mul (hy.inv hnz)

theorem Mem.pow {P : ℕ} {x : ℝ} {I : Ival P} (hx : Mem P x I) :
    ∀ n : ℕ, Mem P (x ^ n) (I.pow n)
  | 0 => by simpa [Ival.pow] using mem_one P
  | n + 1 => by
      rw [pow_succ]
      exact (hx.pow n).mul hx

/-! ## Soundness of Square Root -/

theorem mem_sqrt_of_check {P : ℕ} {x : ℝ} {I W : Ival P}
    (hx : Mem P x I) (hc : Ival.checkSqrt I W = true) :
    Mem P (Real.sqrt x) W := by
  unfold Ival.checkSqrt at hc
  simp only [decide_eq_true_eq] at hc
  rcases hc with ⟨hW0, hWle, hlo, hhi⟩
  have hpos := scale_pos P
  have hW0_R : (0 : ℝ) ≤ (W.lo : ℝ) := by exact_mod_cast hW0
  have hWhi_R : (0 : ℝ) ≤ (W.hi : ℝ) := by
    have : 0 ≤ W.hi := le_trans hW0 hWle
    exact_mod_cast this
  have hW0R : (0 : ℝ) ≤ (W.lo : ℝ) / (2 : ℝ) ^ P := div_nonneg hW0_R hpos.le
  have hWhiR : (0 : ℝ) ≤ (W.hi : ℝ) / (2 : ℝ) ^ P := div_nonneg hWhi_R hpos.le
  have hloR : ((W.lo : ℝ) / (2 : ℝ) ^ P) ^ 2 ≤ (I.lo : ℝ) / (2 : ℝ) ^ P := by
    have h1 : (W.lo : ℝ) * (W.lo : ℝ) ≤ (I.lo : ℝ) * (2 : ℝ) ^ P := by
      have hcast : ((W.lo * W.lo : ℤ) : ℝ) ≤ ((I.lo * pow2 P : ℤ) : ℝ) := Int.cast_le.mpr hlo
      simpa [pow2_eq] using hcast
    rw [div_pow, pow_two ((2 : ℝ) ^ P), div_le_div_iff₀ (by positivity) hpos]
    nlinarith
  have hhiR : (I.hi : ℝ) / (2 : ℝ) ^ P ≤ ((W.hi : ℝ) / (2 : ℝ) ^ P) ^ 2 := by
    have h1 : (I.hi : ℝ) * (2 : ℝ) ^ P ≤ (W.hi : ℝ) * (W.hi : ℝ) := by
      have hcast : ((I.hi * pow2 P : ℤ) : ℝ) ≤ ((W.hi * W.hi : ℤ) : ℝ) := Int.cast_le.mpr hhi
      simpa [pow2_eq] using hcast
    rw [div_pow, pow_two ((2 : ℝ) ^ P), div_le_div_iff₀ hpos (by positivity)]
    nlinarith
  constructor
  · exact (Real.le_sqrt hW0R (le_trans (sq_nonneg _) (le_trans hloR hx.1))).mpr (le_trans hloR hx.1)
  · exact Real.sqrt_le_iff.mpr ⟨hWhiR, le_trans hx.2 hhiR⟩

theorem Mem.sqrt {P : ℕ} {x : ℝ} {I : Ival P} (hx : Mem P x I) (h0 : 0 ≤ I.lo) :
    Mem P (Real.sqrt x) I.sqrt := by
  have hle : I.lo ≤ I.hi := hx.lo_le_hi
  have hhi0 : 0 ≤ I.hi := le_trans h0 hle
  apply mem_sqrt_of_check hx
  unfold Ival.checkSqrt Ival.sqrt
  simp only [decide_eq_true_eq]
  set a := Nat.sqrt (I.lo.toNat * pow2Nat P)
  set hiScaled := I.hi.toNat * pow2Nat P
  set b0 := Nat.sqrt hiScaled
  set b := if b0 * b0 = hiScaled then b0 else b0 + 1
  have ha_sq : a * a ≤ I.lo.toNat * pow2Nat P := Nat.sqrt_le _
  have hb_sq : hiScaled ≤ b * b := by
    dsimp only [b]
    split_ifs with h
    · exact le_of_eq h.symm
    · exact Nat.le_of_lt (Nat.lt_succ_sqrt hiScaled)
  have hab : a ≤ b := by
    have hmono : a ≤ b0 := Nat.sqrt_le_sqrt (Nat.mul_le_mul_right _ (Int.toNat_le_toNat hle))
    dsimp only [b]
    split_ifs
    · exact hmono
    · omega
  refine ⟨Int.natCast_nonneg a, Int.ofNat_le.mpr hab, ?_, ?_⟩
  · have hlo_eq : ((I.lo.toNat * pow2Nat P : ℕ) : ℤ) = I.lo * pow2 P := by
      unfold pow2
      rw [Int.natCast_mul, Int.toNat_of_nonneg h0]
      rfl
    change ((a : ℤ) * (a : ℤ)) ≤ I.lo * pow2 P
    rw [← hlo_eq]
    exact_mod_cast ha_sq
  · have hhi_eq : (hiScaled : ℤ) = I.hi * pow2 P := by
      unfold pow2 hiScaled
      rw [Int.natCast_mul, Int.toNat_of_nonneg hhi0]
      rfl
    change I.hi * pow2 P ≤ (b : ℤ) * (b : ℤ)
    rw [← hhi_eq]
    exact_mod_cast hb_sq

/-! ## Elementary Alternating Taylor Bounds for `sin`, `cos`, and `arctan` -/

/-- Alternating Taylor polynomial for `cos` with `m` terms:
`∑_{k=0}^{m-1} (-1)^k x^{2k} / (2k)!`. -/
noncomputable def cosPoly (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)

/-- Alternating Taylor polynomial for `sin` with `m` terms:
`∑_{k=0}^{m-1} (-1)^k x^{2k+1} / (2k+1)!`. -/
noncomputable def sinPoly (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)

/-- Alternating Taylor polynomial for `arctan` with `m` terms:
`∑_{k=0}^{m-1} (-1)^k x^{2k+1} / (2k+1)`. -/
noncomputable def atanPoly (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1 : ℝ)

private theorem hasDerivAt_sinPoly (n : ℕ) (x : ℝ) :
    HasDerivAt (sinPoly n) (cosPoly n x) x := by
  unfold sinPoly cosPoly
  have hsum : HasDerivAt
      (fun y => ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * y ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
      (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) * x ^ (2 * k)) / ((2 * k + 1).factorial : ℝ))
      x := by
    apply HasDerivAt.fun_sum
    intro k _
    have hp : HasDerivAt (fun y : ℝ => y ^ (2 * k + 1)) ((2 * k + 1 : ℕ) * x ^ (2 * k)) x :=
      hasDerivAt_pow (2 * k + 1) x
    simpa [mul_div_assoc] using (hp.const_mul ((-1 : ℝ) ^ k)).div_const ((2 * k + 1).factorial : ℝ)
  convert hsum using 1
  apply Finset.sum_congr rfl
  intro k _
  have hfac : ((2 * k + 1).factorial : ℝ) = (2 * k + 1 : ℕ) * ((2 * k).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [hfac]
  field_simp [hne]

private theorem hasDerivAt_cosPoly_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (cosPoly (n + 1)) (-sinPoly n x) x := by
  unfold cosPoly sinPoly
  have hsplit : (fun y : ℝ => ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * y ^ (2 * k) / ((2 * k).factorial : ℝ)) =
      fun y : ℝ => (1 : ℝ) + ∑ j ∈ Finset.range n,
        (-1 : ℝ) ^ (j + 1) * y ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ) := by
    funext y
    rw [Finset.sum_range_succ']
    simp [add_comm]
  rw [hsplit]
  have hsum : HasDerivAt
      (fun y : ℝ => (1 : ℝ) + ∑ j ∈ Finset.range n,
        (-1 : ℝ) ^ (j + 1) * y ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ))
      (0 + ∑ j ∈ Finset.range n,
        (-1 : ℝ) ^ (j + 1) * ((2 * (j + 1) : ℕ) * x ^ (2 * j + 1)) / ((2 * (j + 1)).factorial : ℝ))
      x := by
    apply HasDerivAt.add (hasDerivAt_const x (1 : ℝ))
    apply HasDerivAt.fun_sum
    intro j _
    have hp : HasDerivAt (fun y : ℝ => y ^ (2 * (j + 1))) ((2 * (j + 1) : ℕ) * x ^ (2 * j + 1)) x := by
      simpa [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] using hasDerivAt_pow (2 * (j + 1)) x
    simpa [mul_div_assoc] using (hp.const_mul ((-1 : ℝ) ^ (j + 1))).div_const ((2 * (j + 1)).factorial : ℝ)
  convert hsum using 1
  rw [zero_add, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hfac : ((2 * (j + 1)).factorial : ℝ) =
      (2 * (j + 1) : ℕ) * ((2 * j + 1).factorial : ℝ) := by
    have h2 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
    rw [h2, Nat.factorial_succ]; push_cast; ring
  have hne : ((2 * (j + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hfac, pow_succ]
  field_simp [hne]
  ring

private theorem nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (h0 : f 0 = 0)
    (hd : ∀ y, 0 ≤ y → 0 ≤ f' y) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun y => (hf y).continuousAt
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
    · intro y _; exact (hf y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hf y).deriv]
      exact hd y (le_of_lt hy)
  have := hmono Set.self_mem_Ici hx hx
  rwa [h0] at this

private theorem nonpos_of_hasDerivAt_nonpos {f f' : ℝ → ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (h0 : f 0 = 0)
    (hd : ∀ y, 0 ≤ y → f' y ≤ 0) {x : ℝ} (hx : 0 ≤ x) : f x ≤ 0 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun y => -f y) (f' := fun y => -f' y)
    (fun y => (hf y).neg) (by simp [h0]) (fun y hy => neg_nonneg.mpr (hd y hy)) hx
  linarith

private theorem cosPoly_zero (m : ℕ) (hm : 0 < m) : cosPoly m 0 = 1 := by
  rcases m with _ | m
  · omega
  · unfold cosPoly
    rw [Finset.sum_range_succ']
    have h0 : ∀ k ∈ Finset.range m,
        (-1 : ℝ) ^ (k + 1) * (0 : ℝ) ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) = 0 := by
      intro k _
      have hne : 2 * (k + 1) ≠ 0 := by omega
      simp [zero_pow hne]
    rw [Finset.sum_eq_zero h0]
    simp

private theorem sinPoly_zero (m : ℕ) : sinPoly m 0 = 0 := by
  unfold sinPoly
  apply Finset.sum_eq_zero
  intro k _
  simp [zero_pow (Nat.succ_ne_zero (2 * k))]

/-- Universal alternating Taylor bounds for `cos` and `sin` on ALL `x ≥ 0`. -/
theorem trig_taylor_bounds (m : ℕ) :
    (∀ x : ℝ, 0 ≤ x → Real.cos x ≤ cosPoly (2 * m + 1) x) ∧
    (∀ x : ℝ, 0 ≤ x → Real.sin x ≤ sinPoly (2 * m + 1) x) ∧
    (∀ x : ℝ, 0 ≤ x → cosPoly (2 * m + 2) x ≤ Real.cos x) ∧
    (∀ x : ℝ, 0 ≤ x → sinPoly (2 * m + 2) x ≤ Real.sin x) := by
  induction m with
  | zero =>
    have h1 : ∀ x : ℝ, 0 ≤ x → Real.cos x ≤ cosPoly 1 x := by
      intro x _
      simpa [cosPoly] using Real.cos_le_one x
    have h2 : ∀ x : ℝ, 0 ≤ x → Real.sin x ≤ sinPoly 1 x := by
      intro x hx
      have := nonpos_of_hasDerivAt_nonpos
        (f := fun y => Real.sin y - sinPoly 1 y)
        (f' := fun y => Real.cos y - cosPoly 1 y)
        (fun y => (Real.hasDerivAt_sin y).sub (hasDerivAt_sinPoly 1 y))
        (by simp [sinPoly_zero]) (fun y hy => sub_nonpos.mpr (h1 y hy)) hx
      linarith
    have h3 : ∀ x : ℝ, 0 ≤ x → cosPoly 2 x ≤ Real.cos x := by
      intro x hx
      have := nonneg_of_hasDerivAt_nonneg
        (f := fun y => Real.cos y - cosPoly 2 y)
        (f' := fun y => -(Real.sin y - sinPoly 1 y))
        (fun y => by
          have := (Real.hasDerivAt_cos y).sub (hasDerivAt_cosPoly_succ 1 y)
          convert this using 1; ring)
        (by simp [cosPoly_zero 2 (by omega)])
        (fun y hy => by linarith [h2 y hy]) hx
      linarith
    have h4 : ∀ x : ℝ, 0 ≤ x → sinPoly 2 x ≤ Real.sin x := by
      intro x hx
      have := nonneg_of_hasDerivAt_nonneg
        (f := fun y => Real.sin y - sinPoly 2 y)
        (f' := fun y => Real.cos y - cosPoly 2 y)
        (fun y => (Real.hasDerivAt_sin y).sub (hasDerivAt_sinPoly 2 y))
        (by simp [sinPoly_zero]) (fun y hy => sub_nonneg.mpr (h3 y hy)) hx
      linarith
    exact ⟨h1, h2, h3, h4⟩
  | succ m ih =>
    rcases ih with ⟨_, _, _, ih4⟩
    have hm3 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    have hm4 : 2 * (m + 1) + 2 = 2 * m + 4 := by omega
    have h1 : ∀ x : ℝ, 0 ≤ x → Real.cos x ≤ cosPoly (2 * m + 3) x := by
      intro x hx
      have := nonpos_of_hasDerivAt_nonpos
        (f := fun y => Real.cos y - cosPoly (2 * m + 3) y)
        (f' := fun y => -(Real.sin y - sinPoly (2 * m + 2) y))
        (fun y => by
          have := (Real.hasDerivAt_cos y).sub (hasDerivAt_cosPoly_succ (2 * m + 2) y)
          convert this using 1; ring)
        (by simp [cosPoly_zero (2 * m + 3) (by omega)])
        (fun y hy => by linarith [ih4 y hy]) hx
      linarith
    have h2 : ∀ x : ℝ, 0 ≤ x → Real.sin x ≤ sinPoly (2 * m + 3) x := by
      intro x hx
      have := nonpos_of_hasDerivAt_nonpos
        (f := fun y => Real.sin y - sinPoly (2 * m + 3) y)
        (f' := fun y => Real.cos y - cosPoly (2 * m + 3) y)
        (fun y => (Real.hasDerivAt_sin y).sub (hasDerivAt_sinPoly (2 * m + 3) y))
        (by simp [sinPoly_zero])
        (fun y hy => sub_nonpos.mpr (h1 y hy)) hx
      linarith
    have h3 : ∀ x : ℝ, 0 ≤ x → cosPoly (2 * m + 4) x ≤ Real.cos x := by
      intro x hx
      have := nonneg_of_hasDerivAt_nonneg
        (f := fun y => Real.cos y - cosPoly (2 * m + 4) y)
        (f' := fun y => -(Real.sin y - sinPoly (2 * m + 3) y))
        (fun y => by
          have := (Real.hasDerivAt_cos y).sub (hasDerivAt_cosPoly_succ (2 * m + 3) y)
          convert this using 1; ring)
        (by simp [cosPoly_zero (2 * m + 4) (by omega)])
        (fun y hy => by linarith [h2 y hy]) hx
      linarith
    have h4 : ∀ x : ℝ, 0 ≤ x → sinPoly (2 * m + 4) x ≤ Real.sin x := by
      intro x hx
      have := nonneg_of_hasDerivAt_nonneg
        (f := fun y => Real.sin y - sinPoly (2 * m + 4) y)
        (f' := fun y => Real.cos y - cosPoly (2 * m + 4) y)
        (fun y => (Real.hasDerivAt_sin y).sub (hasDerivAt_sinPoly (2 * m + 4) y))
        (by simp [sinPoly_zero])
        (fun y hy => sub_nonneg.mpr (h3 y hy)) hx
      linarith
    rw [hm3, hm4]
    exact ⟨h1, h2, h3, h4⟩

private theorem hasDerivAt_atanPoly (n : ℕ) (x : ℝ) :
    HasDerivAt (atanPoly n) (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k)) x := by
  unfold atanPoly
  have hsum : HasDerivAt
      (fun y => ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * y ^ (2 * k + 1) / (2 * k + 1 : ℝ))
      (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) * x ^ (2 * k)) / (2 * k + 1 : ℝ))
      x := by
    apply HasDerivAt.fun_sum
    intro k _
    have hp : HasDerivAt (fun y : ℝ => y ^ (2 * k + 1)) ((2 * k + 1 : ℕ) * x ^ (2 * k)) x :=
      hasDerivAt_pow (2 * k + 1) x
    simpa [mul_div_assoc] using (hp.const_mul ((-1 : ℝ) ^ k)).div_const (2 * k + 1 : ℝ)
  convert hsum using 1
  apply Finset.sum_congr rfl
  intro k _
  have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hne]

private theorem geom_alt_sum (n : ℕ) (x : ℝ) :
    (1 + x ^ 2) * (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k)) =
      1 - (-1 : ℝ) ^ n * x ^ (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem atanPoly_even_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    atanPoly (2 * m) x ≤ Real.arctan x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun y => Real.arctan y - atanPoly (2 * m) y)
    (f' := fun y => 1 / (1 + y ^ 2) - ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * y ^ (2 * k))
    (fun y => (Real.hasDerivAt_arctan y).sub (hasDerivAt_atanPoly (2 * m) y))
    (by
      simp only [Real.arctan_zero, sub_eq_zero, atanPoly]
      symm
      apply Finset.sum_eq_zero
      intro k _; simp [zero_pow (Nat.succ_ne_zero (2 * k))])
    (fun y _ => by
      have hpos : 0 < 1 + y ^ 2 := by positivity
      have hg := geom_alt_sum (2 * m) y
      have hsign : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
      rw [hsign, one_mul] at hg
      have hdiff : 1 / (1 + y ^ 2) - ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * y ^ (2 * k) =
          y ^ (2 * (2 * m)) / (1 + y ^ 2) := by
        field_simp [hpos.ne']
        linarith
      rw [hdiff]
      positivity)
    hx
  linarith

theorem le_atanPoly_odd (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤ atanPoly (2 * m + 1) x := by
  have h := nonpos_of_hasDerivAt_nonpos
    (f := fun y => Real.arctan y - atanPoly (2 * m + 1) y)
    (f' := fun y => 1 / (1 + y ^ 2) - ∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * y ^ (2 * k))
    (fun y => (Real.hasDerivAt_arctan y).sub (hasDerivAt_atanPoly (2 * m + 1) y))
    (by
      simp only [Real.arctan_zero, sub_eq_zero, atanPoly]
      symm
      apply Finset.sum_eq_zero
      intro k _; simp [zero_pow (Nat.succ_ne_zero (2 * k))])
    (fun y _ => by
      have hpos : 0 < 1 + y ^ 2 := by positivity
      have hg := geom_alt_sum (2 * m + 1) y
      have hsign : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_succ, pow_mul]
      rw [hsign] at hg
      have hdiff : 1 / (1 + y ^ 2) - ∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * y ^ (2 * k) =
          -(y ^ (2 * (2 * m + 1)) / (1 + y ^ 2)) := by
        field_simp [hpos.ne']
        linarith
      rw [hdiff]
      exact neg_nonpos.mpr (by positivity))
    hx
  linarith

/-! ## Machin's Formula and Arbitrary-Precision Enclosure of `π` -/

theorem machin_pi :
    Real.pi = 4 * (4 * Real.arctan (1 / 5 : ℝ) - Real.arctan (1 / 239 : ℝ)) := by
  have h1 : Real.arctan (1 / 5 : ℝ) + Real.arctan (1 / 5 : ℝ) = Real.arctan (5 / 12 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]
    congr 1; norm_num
  have h2 : Real.arctan (5 / 12 : ℝ) + Real.arctan (5 / 12 : ℝ) = Real.arctan (120 / 119 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]
    congr 1; norm_num
  have h3 : Real.arctan (120 / 119 : ℝ) + Real.arctan (-(1 / 239 : ℝ)) = Real.arctan 1 := by
    rw [Real.arctan_add (by norm_num)]
    congr 1; norm_num
  rw [Real.arctan_neg, Real.arctan_one] at h3
  linarith

/-- Iterative interval evaluator for `atanPoly n (1 / q)` (`q > 0`).
Returns `(acc, curPow)` where `curPow` encloses `(1 / q)^(2*n + 1)` and `acc` encloses `atanPoly n (1/q)`. -/
@[expose] def atanInvNatLoop (P : ℕ) (q : ℕ) : ℕ → Ival P × Ival P
  | 0 => (Ival.zero P, Ival.ofRat P 1 q)
  | n + 1 =>
    let (acc, term) := atanInvNatLoop P q n
    let contrib := term.divNat (2 * n + 1)
    let acc' := if n % 2 = 0 then acc.add contrib else acc.sub contrib
    let term' := term.divNat (q * q)
    (acc', term')

private theorem atanInvNatLoop_sound (P : ℕ) {q : ℕ} (hq : 0 < q) :
    ∀ n : ℕ,
      Mem P (atanPoly n (1 / (q : ℝ))) (atanInvNatLoop P q n).1 ∧
      Mem P ((1 / (q : ℝ)) ^ (2 * n + 1)) (atanInvNatLoop P q n).2
  | 0 => by
    constructor
    · simpa [atanInvNatLoop, atanPoly] using mem_zero P
    · simpa [atanInvNatLoop] using mem_ofRat P 1 hq
  | n + 1 => by
    have ih := atanInvNatLoop_sound P hq n
    change Mem P (atanPoly (n + 1) (1 / (q : ℝ)))
        (if n % 2 = 0 then (atanInvNatLoop P q n).1.add ((atanInvNatLoop P q n).2.divNat (2 * n + 1))
         else (atanInvNatLoop P q n).1.sub ((atanInvNatLoop P q n).2.divNat (2 * n + 1))) ∧
      Mem P ((1 / (q : ℝ)) ^ (2 * (n + 1) + 1))
        ((atanInvNatLoop P q n).2.divNat (q * q))
    constructor
    · unfold atanPoly
      rw [Finset.sum_range_succ]
      have hdiv_pos : 0 < 2 * n + 1 := by omega
      have hc0 := Mem.divNat ih.2 hdiv_pos
      have hc : Mem P ((1 / (q : ℝ)) ^ (2 * n + 1) / (2 * (n : ℝ) + 1))
          ((atanInvNatLoop P q n).2.divNat (2 * n + 1)) := by
        simpa [Nat.cast_add, Nat.cast_mul] using hc0
      split_ifs with hev
      · have hsign : (-1 : ℝ) ^ n = 1 := by
          obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hev
          rw [hk, pow_mul]; norm_num
        rw [hsign, one_mul]
        exact ih.1.add hc
      · have hsign : (-1 : ℝ) ^ n = -1 := by
          have hk : n = 2 * (n / 2) + 1 := by omega
          rw [hk, pow_succ, pow_mul]; norm_num
        rw [hsign, neg_one_mul, neg_div, ← sub_eq_add_neg]
        exact ih.1.sub hc
    · have hpow : (1 / (q : ℝ)) ^ (2 * (n + 1) + 1) =
          (1 / (q : ℝ)) ^ (2 * n + 1) / ((q * q : ℕ) : ℝ) := by
        push_cast
        have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add, pow_two]
        field_simp [hqR]
      rw [hpow]
      exact ih.2.divNat (Nat.mul_pos hq hq)

/-- Outward-rounded enclosure of `arctan (1 / q)` using `2 * m` / `2 * m + 1` alternating terms. -/
@[expose] def atanInvNatIval (P q m : ℕ) : Ival P :=
  let (accEven, term) := atanInvNatLoop P q (2 * m)
  let accOdd := accEven.add (term.divNat (4 * m + 1))
  ⟨accEven.lo, accOdd.hi⟩

theorem mem_atanInvNatIval (P : ℕ) {q : ℕ} (hq : 0 < q) (m : ℕ) :
    Mem P (Real.arctan (1 / (q : ℝ))) (atanInvNatIval P q m) := by
  have h1 := atanInvNatLoop_sound P hq (2 * m)
  have h2 := atanInvNatLoop_sound P hq (2 * m + 1)
  have hlo : atanPoly (2 * m) (1 / (q : ℝ)) ≤ Real.arctan (1 / (q : ℝ)) :=
    atanPoly_even_le m (by positivity)
  have hhi : Real.arctan (1 / (q : ℝ)) ≤ atanPoly (2 * m + 1) (1 / (q : ℝ)) :=
    le_atanPoly_odd m (by positivity)
  have hodd_eq : (atanInvNatLoop P q (2 * m + 1)).1 =
      (atanInvNatLoop P q (2 * m)).1.add ((atanInvNatLoop P q (2 * m)).2.divNat (4 * m + 1)) := by
    change (if (2 * m) % 2 = 0
      then (atanInvNatLoop P q (2 * m)).1.add ((atanInvNatLoop P q (2 * m)).2.divNat (2 * (2 * m) + 1))
      else (atanInvNatLoop P q (2 * m)).1.sub ((atanInvNatLoop P q (2 * m)).2.divNat (2 * (2 * m) + 1))) = _
    simp [show 2 * (2 * m) + 1 = 4 * m + 1 by omega]
  unfold atanInvNatIval
  dsimp only
  rw [← hodd_eq]
  exact ⟨le_trans h1.1.1 hlo, le_trans hhi h2.1.2⟩

/-- Arbitrary-precision outward-rounded enclosure of `π` via Machin's formula.
Default parameters `(m5, m239) = (45, 14)` give > 200 bits of precision. -/
@[expose] def piIval (P : ℕ) (m5 : ℕ := 45) (m239 : ℕ := 14) : Ival P :=
  (((atanInvNatIval P 5 m5).scaleNat 4).sub (atanInvNatIval P 239 m239)).scaleNat 4

theorem mem_piIval (P : ℕ) (m5 : ℕ := 45) (m239 : ℕ := 14) :
    Mem P Real.pi (piIval P m5 m239) := by
  rw [machin_pi]
  have h5 := mem_atanInvNatIval P (by omega : 0 < 5) m5
  have h239 := mem_atanInvNatIval P (by omega : 0 < 239) m239
  have h := ((h5.scaleNat 4).sub h239).scaleNat 4
  simpa [piIval] using h

/-! ## Interval `cos` and `sin` via Alternating Taylor Series -/

/-- Iterative evaluator for `cosPoly n x` on an interval `I`.
Returns `(acc, term)` where `term` encloses `x^(2*n) / (2*n)!`. -/
@[expose] def cosLoop {P : ℕ} (sqI : Ival P) : ℕ → Ival P × Ival P
  | 0 => (Ival.zero P, Ival.one P)
  | n + 1 =>
    let (acc, term) := cosLoop sqI n
    let acc' := if n % 2 = 0 then acc.add term else acc.sub term
    let term' := (term.mul sqI).divNat ((2 * n + 1) * (2 * n + 2))
    (acc', term')

private theorem cosLoop_sound {P : ℕ} {x : ℝ} {sqI : Ival P} (hsq : Mem P (x ^ 2) sqI) :
    ∀ n : ℕ,
      Mem P (cosPoly n x) (cosLoop sqI n).1 ∧
      Mem P (x ^ (2 * n) / ((2 * n).factorial : ℝ)) (cosLoop sqI n).2
  | 0 => by
    constructor
    · simpa [cosLoop, cosPoly] using mem_zero P
    · simpa [cosLoop] using mem_one P
  | n + 1 => by
    have ih := cosLoop_sound hsq n
    change Mem P (cosPoly (n + 1) x)
        (if n % 2 = 0 then (cosLoop sqI n).1.add (cosLoop sqI n).2
         else (cosLoop sqI n).1.sub (cosLoop sqI n).2) ∧
      Mem P (x ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ))
        (((cosLoop sqI n).2.mul sqI).divNat ((2 * n + 1) * (2 * n + 2)))
    constructor
    · unfold cosPoly
      rw [Finset.sum_range_succ]
      split_ifs with hev
      · have hsign : (-1 : ℝ) ^ n = 1 := by
          obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hev
          rw [hk, pow_mul]; norm_num
        rw [hsign, one_mul]
        exact ih.1.add ih.2
      · have hsign : (-1 : ℝ) ^ n = -1 := by
          have hk : n = 2 * (n / 2) + 1 := by omega
          rw [hk, pow_succ, pow_mul]; norm_num
        rw [hsign, neg_one_mul, neg_div, ← sub_eq_add_neg]
        exact ih.1.sub ih.2
    · have hterm : x ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) =
          (x ^ (2 * n) / ((2 * n).factorial : ℝ) * x ^ 2) / (((2 * n + 1) * (2 * n + 2) : ℕ) : ℝ) := by
        have hfac : (2 * (n + 1)).factorial = ((2 * n + 1) * (2 * n + 2)) * (2 * n).factorial := by
          rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
          ring
        rw [hfac, show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
        push_cast
        have h1 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : ((2 * n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have h3 : ((2 * n).factorial : ℝ) ≠ 0 := by positivity
        field_simp [h1, h2, h3]
      rw [hterm]
      exact (ih.2.mul hsq).divNat (by positivity)

/-- Iterative evaluator for `sinPoly n x` on an interval `I`.
Returns `(acc, term)` where `term` encloses `x^(2*n+1) / (2*n+1)!`. -/
@[expose] def sinLoop {P : ℕ} (I sqI : Ival P) : ℕ → Ival P × Ival P
  | 0 => (Ival.zero P, I)
  | n + 1 =>
    let (acc, term) := sinLoop I sqI n
    let acc' := if n % 2 = 0 then acc.add term else acc.sub term
    let term' := (term.mul sqI).divNat ((2 * n + 2) * (2 * n + 3))
    (acc', term')

private theorem sinLoop_sound {P : ℕ} {x : ℝ} {I sqI : Ival P}
    (hx : Mem P x I) (hsq : Mem P (x ^ 2) sqI) :
    ∀ n : ℕ,
      Mem P (sinPoly n x) (sinLoop I sqI n).1 ∧
      Mem P (x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) (sinLoop I sqI n).2
  | 0 => by
    constructor
    · simpa [sinLoop, sinPoly] using mem_zero P
    · simpa [sinLoop] using hx
  | n + 1 => by
    have ih := sinLoop_sound hx hsq n
    change Mem P (sinPoly (n + 1) x)
        (if n % 2 = 0 then (sinLoop I sqI n).1.add (sinLoop I sqI n).2
         else (sinLoop I sqI n).1.sub (sinLoop I sqI n).2) ∧
      Mem P (x ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1).factorial : ℝ))
        (((sinLoop I sqI n).2.mul sqI).divNat ((2 * n + 2) * (2 * n + 3)))
    constructor
    · unfold sinPoly
      rw [Finset.sum_range_succ]
      split_ifs with hev
      · have hsign : (-1 : ℝ) ^ n = 1 := by
          obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hev
          rw [hk, pow_mul]; norm_num
        rw [hsign, one_mul]
        exact ih.1.add ih.2
      · have hsign : (-1 : ℝ) ^ n = -1 := by
          have hk : n = 2 * (n / 2) + 1 := by omega
          rw [hk, pow_succ, pow_mul]; norm_num
        rw [hsign, neg_one_mul, neg_div, ← sub_eq_add_neg]
        exact ih.1.sub ih.2
    · have hterm : x ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1).factorial : ℝ) =
          (x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) * x ^ 2) /
            (((2 * n + 2) * (2 * n + 3) : ℕ) : ℝ) := by
        have hfac : (2 * (n + 1) + 1).factorial =
            ((2 * n + 2) * (2 * n + 3)) * (2 * n + 1).factorial := by
          rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, Nat.factorial_succ,
              show 2 * n + 2 = (2 * n + 1) + 1 by omega, Nat.factorial_succ]
          ring
        rw [hfac, show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]
        push_cast
        have h1 : ((2 * n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : ((2 * n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
        have h3 : ((2 * n + 1).factorial : ℝ) ≠ 0 := by positivity
        field_simp [h1, h2, h3]
      rw [hterm]
      exact (ih.2.mul hsq).divNat (by positivity)

namespace Ival

/-- Direct Taylor enclosure of `cos x` for any `x ∈ I` (works for all `x ∈ ℝ` via `|x|`).
Uses `2 * m + 2` terms (`m = 24` gives > 200 bits for `|x| ≤ π/2`, `m = 36` for `|x| ≤ π`). -/
@[expose] def cosTaylor {P : ℕ} (m : ℕ) (I : Ival P) : Ival P :=
  let sqI := I.sq
  let (accOdd, termOdd) := cosLoop sqI (2 * m + 1)
  let accEven := accOdd.sub termOdd
  ⟨max (-pow2 P) accEven.lo, min (pow2 P) accOdd.hi⟩

/-- Direct Taylor enclosure of `sin x` for `x ∈ I` with `0 ≤ I.lo`. -/
@[expose] def sinTaylorNonneg {P : ℕ} (m : ℕ) (I : Ival P) : Ival P :=
  let sqI := I.sq
  let (accOdd, termOdd) := sinLoop I sqI (2 * m + 1)
  let accEven := accOdd.sub termOdd
  ⟨max (-pow2 P) accEven.lo, min (pow2 P) accOdd.hi⟩

/-- General enclosure of `sin x` for any `I : Ival P`. -/
@[expose] def sinTaylor {P : ℕ} (m : ℕ) (I : Ival P) : Ival P :=
  if 0 ≤ I.lo then sinTaylorNonneg m I
  else if I.hi ≤ 0 then (sinTaylorNonneg m I.neg).neg
  else ((sinTaylorNonneg m ⟨0, -I.lo⟩).neg).join (sinTaylorNonneg m ⟨0, I.hi⟩)

end Ival

theorem Mem.cosTaylor {P : ℕ} (m : ℕ) {x : ℝ} {I : Ival P} (hx : Mem P x I) :
    Mem P (Real.cos x) (I.cosTaylor m) := by
  have hsq : Mem P ((|x|) ^ 2) I.sq := by
    rw [sq_abs]
    exact hx.sq
  have h1 := cosLoop_sound hsq (2 * m + 1)
  have h2 := cosLoop_sound hsq (2 * m + 2)
  have htb := trig_taylor_bounds m
  have hcos_abs : Real.cos |x| = Real.cos x := Real.cos_abs x
  have hhi : Real.cos x ≤ cosPoly (2 * m + 1) |x| := by
    rw [← hcos_abs]; exact htb.1 |x| (abs_nonneg x)
  have hlo : cosPoly (2 * m + 2) |x| ≤ Real.cos x := by
    rw [← hcos_abs]; exact htb.2.2.1 |x| (abs_nonneg x)
  have heven_eq : (cosLoop I.sq (2 * m + 2)).1 =
      (cosLoop I.sq (2 * m + 1)).1.sub (cosLoop I.sq (2 * m + 1)).2 := by
    change (if (2 * m + 1) % 2 = 0
      then (cosLoop I.sq (2 * m + 1)).1.add (cosLoop I.sq (2 * m + 1)).2
      else (cosLoop I.sq (2 * m + 1)).1.sub (cosLoop I.sq (2 * m + 1)).2) = _
    simp [show (2 * m + 1) % 2 = 1 by omega]
  unfold Ival.cosTaylor
  dsimp only
  rw [← heven_eq]
  have hpos := scale_pos P
  constructor
  · rw [div_le_iff₀ hpos, Int.cast_max]
    apply max_le
    · rw [Int.cast_neg, pow2_eq]
      nlinarith [Real.neg_one_le_cos x]
    · exact (div_le_iff₀ hpos).mp (le_trans h2.1.1 hlo)
  · rw [le_div_iff₀ hpos, Int.cast_min]
    apply le_min
    · rw [pow2_eq]
      nlinarith [Real.cos_le_one x]
    · exact (le_div_iff₀ hpos).mp (le_trans hhi h1.1.2)

theorem Mem.sinTaylorNonneg {P : ℕ} (m : ℕ) {x : ℝ} {I : Ival P}
    (hx : Mem P x I) (h0 : 0 ≤ I.lo) :
    Mem P (Real.sin x) (I.sinTaylorNonneg m) := by
  have hx0 : 0 ≤ x := hx.nonneg_of_lo_nonneg h0
  have h1 := sinLoop_sound hx hx.sq (2 * m + 1)
  have h2 := sinLoop_sound hx hx.sq (2 * m + 2)
  have htb := trig_taylor_bounds m
  have hhi : Real.sin x ≤ sinPoly (2 * m + 1) x := htb.2.1 x hx0
  have hlo : sinPoly (2 * m + 2) x ≤ Real.sin x := htb.2.2.2 x hx0
  have heven_eq : (sinLoop I I.sq (2 * m + 2)).1 =
      (sinLoop I I.sq (2 * m + 1)).1.sub (sinLoop I I.sq (2 * m + 1)).2 := by
    change (if (2 * m + 1) % 2 = 0
      then (sinLoop I I.sq (2 * m + 1)).1.add (sinLoop I I.sq (2 * m + 1)).2
      else (sinLoop I I.sq (2 * m + 1)).1.sub (sinLoop I I.sq (2 * m + 1)).2) = _
    simp [show (2 * m + 1) % 2 = 1 by omega]
  unfold Ival.sinTaylorNonneg
  dsimp only
  rw [← heven_eq]
  have hpos := scale_pos P
  constructor
  · rw [div_le_iff₀ hpos, Int.cast_max]
    apply max_le
    · rw [Int.cast_neg, pow2_eq]
      nlinarith [Real.neg_one_le_sin x]
    · exact (div_le_iff₀ hpos).mp (le_trans h2.1.1 hlo)
  · rw [le_div_iff₀ hpos, Int.cast_min]
    apply le_min
    · rw [pow2_eq]
      nlinarith [Real.sin_le_one x]
    · exact (le_div_iff₀ hpos).mp (le_trans hhi h1.1.2)

/-- Point evaluation of `cos (a / 2^P)`. -/
@[expose] def cosPt (P m : ℕ) (a : ℤ) : Ival P := (Ival.pt P a).cosTaylor m

theorem mem_cosPt (P m : ℕ) (a : ℤ) : Mem P (Real.cos ((a : ℝ) / (2 : ℝ) ^ P)) (cosPt P m a) :=
  (mem_pt P a).cosTaylor m

/-- Point evaluation of `sin (a / 2^P)` for any `a : ℤ`. -/
@[expose] def sinPt (P m : ℕ) (a : ℤ) : Ival P :=
  if 0 ≤ a then (Ival.pt P a).sinTaylorNonneg m else ((Ival.pt P (-a)).sinTaylorNonneg m).neg

theorem mem_sinPt (P m : ℕ) (a : ℤ) : Mem P (Real.sin ((a : ℝ) / (2 : ℝ) ^ P)) (sinPt P m a) := by
  unfold sinPt
  split_ifs with h
  · exact (mem_pt P a).sinTaylorNonneg m h
  · have hneg : 0 ≤ -a := by omega
    have hm := ((mem_pt P (-a)).sinTaylorNonneg m hneg).neg
    have hsin : -Real.sin (((-a : ℤ) : ℝ) / (2 : ℝ) ^ P) = Real.sin ((a : ℝ) / (2 : ℝ) ^ P) := by
      rw [Int.cast_neg, neg_div, Real.sin_neg, neg_neg]
    rwa [hsin] at hm

namespace Ival

/-- Sharp endpoint-monotone enclosure of `cos` on `[0, π]`.
Requires `0 ≤ I.lo` and `I.hi ≤ piI.lo` where `Mem P Real.pi piI`. -/
@[expose] def cosOnZeroPi {P : ℕ} (m : ℕ) (I : Ival P) : Ival P :=
  ⟨(cosPt P m I.hi).lo, (cosPt P m I.lo).hi⟩

/-- Sharp endpoint-monotone enclosure of `sin` on `[-π/2, π/2]`.
Requires `-piI.lo ≤ 2 * I.lo` and `2 * I.hi ≤ piI.lo`. -/
@[expose] def sinOnHalfPi {P : ℕ} (m : ℕ) (I : Ival P) : Ival P :=
  ⟨(sinPt P m I.lo).lo, (sinPt P m I.hi).hi⟩

/-- Witness check certifying `W` encloses `Real.arccos x` for all `x ∈ I`,
using `Real.cos` anti-monotonicity on `[0, π]`. -/
@[expose] def checkArccos {P : ℕ} (m : ℕ) (piI I W : Ival P) : Bool :=
  decide (0 ≤ W.lo ∧ W.lo ≤ W.hi ∧ W.hi ≤ piI.lo ∧
    (cosPt P m W.hi).hi ≤ I.lo ∧ I.hi ≤ (cosPt P m W.lo).lo)

end Ival

theorem Mem.cosOnZeroPi {P : ℕ} (m : ℕ) {x : ℝ} {I piI : Ival P}
    (hx : Mem P x I) (hpi : Mem P Real.pi piI)
    (h0 : 0 ≤ I.lo) (hhi : I.hi ≤ piI.lo) :
    Mem P (Real.cos x) (I.cosOnZeroPi m) := by
  have hpos := scale_pos P
  have h0R : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast h0
  have ha0 : (0 : ℝ) ≤ (I.lo : ℝ) / (2 : ℝ) ^ P := div_nonneg h0R hpos.le
  have hb_pi : (I.hi : ℝ) / (2 : ℝ) ^ P ≤ Real.pi :=
    le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hhi) hpos.le) hpi.1
  have hcos_hi : Real.cos ((I.hi : ℝ) / (2 : ℝ) ^ P) ≤ Real.cos x :=
    Real.strictAntiOn_cos.antitoneOn ⟨le_trans ha0 hx.1, le_trans hx.2 hb_pi⟩
      ⟨le_trans ha0 (le_trans hx.1 hx.2), hb_pi⟩ hx.2
  have hcos_lo : Real.cos x ≤ Real.cos ((I.lo : ℝ) / (2 : ℝ) ^ P) :=
    Real.strictAntiOn_cos.antitoneOn ⟨ha0, le_trans (le_trans hx.1 hx.2) hb_pi⟩
      ⟨le_trans ha0 hx.1, le_trans hx.2 hb_pi⟩ hx.1
  have hlo := mem_cosPt P m I.hi
  have hhi := mem_cosPt P m I.lo
  exact ⟨le_trans hlo.1 hcos_hi, le_trans hcos_lo hhi.2⟩

theorem Mem.sinOnHalfPi {P : ℕ} (m : ℕ) {x : ℝ} {I piI : Ival P}
    (hx : Mem P x I) (hpi : Mem P Real.pi piI)
    (hlo_b : -piI.lo ≤ 2 * I.lo) (hhi_b : 2 * I.hi ≤ piI.lo) :
    Mem P (Real.sin x) (I.sinOnHalfPi m) := by
  have hpos := scale_pos P
  have ha_ge : -(Real.pi / 2) ≤ (I.lo : ℝ) / (2 : ℝ) ^ P := by
    have h1 : (-(piI.lo : ℝ)) / (2 : ℝ) ^ P ≤ 2 * ((I.lo : ℝ) / (2 : ℝ) ^ P) := by
      have hcast : (-(piI.lo : ℝ)) ≤ 2 * (I.lo : ℝ) := by exact_mod_cast hlo_b
      have hdiv := div_le_div_of_nonneg_right hcast hpos.le
      linarith [show (2 * (I.lo : ℝ)) / (2 : ℝ) ^ P = 2 * ((I.lo : ℝ) / (2 : ℝ) ^ P) by ring]
    have h2 : -Real.pi ≤ (-(piI.lo : ℝ)) / (2 : ℝ) ^ P := by
      rw [neg_div]; linarith [hpi.1]
    linarith
  have hb_le : (I.hi : ℝ) / (2 : ℝ) ^ P ≤ Real.pi / 2 := by
    have h1 : 2 * ((I.hi : ℝ) / (2 : ℝ) ^ P) ≤ (piI.lo : ℝ) / (2 : ℝ) ^ P := by
      have hcast : 2 * (I.hi : ℝ) ≤ (piI.lo : ℝ) := by exact_mod_cast hhi_b
      have hdiv := div_le_div_of_nonneg_right hcast hpos.le
      linarith [show (2 * (I.hi : ℝ)) / (2 : ℝ) ^ P = 2 * ((I.hi : ℝ) / (2 : ℝ) ^ P) by ring]
    linarith [hpi.1]
  have hsin_lo : Real.sin ((I.lo : ℝ) / (2 : ℝ) ^ P) ≤ Real.sin x :=
    Real.strictMonoOn_sin.monotoneOn
      ⟨ha_ge, le_trans (le_trans hx.1 hx.2) hb_le⟩
      ⟨le_trans ha_ge hx.1, le_trans hx.2 hb_le⟩ hx.1
  have hsin_hi : Real.sin x ≤ Real.sin ((I.hi : ℝ) / (2 : ℝ) ^ P) :=
    Real.strictMonoOn_sin.monotoneOn
      ⟨le_trans ha_ge hx.1, le_trans hx.2 hb_le⟩
      ⟨le_trans ha_ge (le_trans hx.1 hx.2), hb_le⟩ hx.2
  have hlo := mem_sinPt P m I.lo
  have hhi := mem_sinPt P m I.hi
  exact ⟨le_trans hlo.1 hsin_lo, le_trans hsin_hi hhi.2⟩

theorem Mem.sinTaylor {P : ℕ} (m : ℕ) {x : ℝ} {I : Ival P} (hx : Mem P x I) :
    Mem P (Real.sin x) (I.sinTaylor m) := by
  unfold Ival.sinTaylor
  split_ifs with h1 h2
  · exact hx.sinTaylorNonneg m h1
  · have hneg := (hx.neg.sinTaylorNonneg m (by simp [Ival.neg]; omega)).neg
    rwa [Real.sin_neg, neg_neg] at hneg
  · rcases le_total 0 x with hx0 | hx0
    · have hm : Mem P x ⟨0, I.hi⟩ := ⟨by simpa using hx0, hx.2⟩
      exact (hm.sinTaylorNonneg m le_rfl).join_right
    · have hm : Mem P (-x) ⟨0, -I.lo⟩ := by
        refine ⟨by simpa using neg_nonneg.mpr hx0, ?_⟩
        rw [Int.cast_neg, neg_div]
        exact neg_le_neg hx.1
      have hneg := (hm.sinTaylorNonneg m le_rfl).neg
      rw [Real.sin_neg, neg_neg] at hneg
      exact hneg.join_left

theorem mem_arccos_of_check {P : ℕ} (m : ℕ) {x : ℝ} {piI I W : Ival P}
    (hpi : Mem P Real.pi piI) (hx : Mem P x I)
    (hc : Ival.checkArccos m piI I W = true) :
    Mem P (Real.arccos x) W := by
  unfold Ival.checkArccos at hc
  simp only [decide_eq_true_eq] at hc
  rcases hc with ⟨hW0, hWle, hWpi, hcos_hi, hcos_lo⟩
  have hpos := scale_pos P
  set a : ℝ := (W.lo : ℝ) / (2 : ℝ) ^ P
  set b : ℝ := (W.hi : ℝ) / (2 : ℝ) ^ P
  have hW0R : (0 : ℝ) ≤ (W.lo : ℝ) := by exact_mod_cast hW0
  have ha0 : 0 ≤ a := div_nonneg hW0R hpos.le
  have hab : a ≤ b := div_le_div_of_nonneg_right (Int.cast_le.mpr hWle) hpos.le
  have hb_pi : b ≤ Real.pi :=
    le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hWpi) hpos.le) hpi.1
  have hcb : Real.cos b ≤ x := by
    have hpt := mem_cosPt P m W.hi
    exact le_trans hpt.2 (le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hcos_hi) hpos.le) hx.1)
  have hca : x ≤ Real.cos a := by
    have hpt := mem_cosPt P m W.lo
    exact le_trans hx.2 (le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hcos_lo) hpos.le) hpt.1)
  have hanti : Antitone Real.arccos := by
    intro u v huv
    unfold Real.arccos
    linarith [Real.arcsin_le_arcsin huv]
  constructor
  · calc a = Real.arccos (Real.cos a) := (Real.arccos_cos ha0 (le_trans hab hb_pi)).symm
      _ ≤ Real.arccos x := hanti hca
  · calc Real.arccos x ≤ Real.arccos (Real.cos b) := hanti hcb
      _ = b := Real.arccos_cos (le_trans ha0 hab) hb_pi

end Durer.Interval

end
