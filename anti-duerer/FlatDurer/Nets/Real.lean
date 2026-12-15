module

public import FlatDurer.Nets.Compute
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

/-!
# Soundness of the fixed-point computations

`Encl p e`: the plane point `p` lies within `e.2.2 / 2 ^ netPrec` of `(e.1, e.2.1) / 2 ^ netPrec` in
both coordinates.  `encl_step` shows that `encStep` encloses the step of the layout, `det_le_of_UB`
that `det2UB ≤ 0` forces the determinant to be `≤ 0`, and `step_d2`, `step_det` are the exact
geometry of a step.
-/

namespace FlatDurer
namespace Nets

/-- `2 ^ netPrec` as a real number. -/
noncomputable abbrev Dn : ℝ := (2 : ℝ) ^ netPrec

theorem Dn_pos : 0 < Dn := by positivity

/-- The plane point `p` is enclosed by `e`. -/
@[expose] def Encl (p : ℝ × ℝ) (e : ℤ × ℤ × ℕ) : Prop :=
  |Dn * p.1 - e.1| ≤ e.2.2 ∧ |Dn * p.2 - e.2.1| ≤ e.2.2

/-- One step of the layout: `P + (Q - P) * z` in complex notation. -/
@[expose] noncomputable def cstep (P Q z : ℝ × ℝ) : ℝ × ℝ :=
  (P.1 + ((Q.1 - P.1) * z.1 - (Q.2 - P.2) * z.2), P.2 + ((Q.1 - P.1) * z.2 + (Q.2 - P.2) * z.1))

/-- Squared distance in the plane. -/
@[expose] def d2 (a b : ℝ × ℝ) : ℝ := (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

/-- `det(q - p, r - p)`: positive when `r` lies to the left of the directed line `p → q`. -/
@[expose] def det2 (p q r : ℝ × ℝ) : ℝ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-! ## Rounding -/

theorem two_pow_int (n : ℕ) : ((2 : ℤ) ^ n : ℤ) = ((2 ^ n : ℕ) : ℤ) := by push_cast; ring

/-- Integer division by `2 ^ n` rounds down by less than one unit. -/
theorem ediv_bounds (a : ℤ) (n : ℕ) :
    ((a / 2 ^ n : ℤ) : ℝ) ≤ (a : ℝ) / 2 ^ n ∧ (a : ℝ) / 2 ^ n < ((a / 2 ^ n : ℤ) : ℝ) + 1 := by
  have hp : (0 : ℤ) < 2 ^ n := by positivity
  have h1 := Int.mul_ediv_add_emod a (2 ^ n)
  have h2 := Int.emod_nonneg a hp.ne'
  have h3 := Int.emod_lt_of_pos a hp
  have hp' : (0 : ℝ) < 2 ^ n := by positivity
  have e : (a : ℝ) = 2 ^ n * ((a / 2 ^ n : ℤ) : ℝ) + ((a % 2 ^ n : ℤ) : ℝ) := by
    have := congrArg (fun t : ℤ => (t : ℝ)) h1
    push_cast at this ⊢; linarith
  have r0 : (0 : ℝ) ≤ ((a % 2 ^ n : ℤ) : ℝ) := by exact_mod_cast h2
  have r1 : ((a % 2 ^ n : ℤ) : ℝ) < 2 ^ n := by exact_mod_cast h3
  constructor
  · rw [le_div_iff₀ hp']; nlinarith
  · rw [div_lt_iff₀ hp']; nlinarith

/-- Natural division by `2 ^ n`, rounded up, bounds the real quotient. -/
theorem ceil_div_bound (e n : ℕ) : (e : ℝ) / 2 ^ n ≤ (((e + 2 ^ n - 1) / 2 ^ n : ℕ) : ℝ) := by
  have hp' : (0 : ℝ) < 2 ^ n := by positivity
  have hcast : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
  rw [← hcast]
  generalize hm : 2 ^ n = m
  have hp : 0 < m := by rw [← hm]; positivity
  have h1 := Nat.div_add_mod (e + m - 1) m
  have h2 := Nat.mod_lt (e + m - 1) hp
  have hk : e ≤ m * ((e + m - 1) / m) := by
    generalize (e + m - 1) / m = k at h1
    generalize (e + m - 1) % m = r at h1 h2
    generalize m * k = c at h1 ⊢
    omega
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hp
  rw [div_le_iff₀ hm']
  have : (e : ℝ) ≤ ((m * ((e + m - 1) / m) : ℕ) : ℝ) := by exact_mod_cast hk
  push_cast at this; linarith

theorem natAbs_cast (a : ℤ) : ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

/-! ## The enclosure step -/

/-- The product error: `|a X - A zx| ≤ R (|zx| + 1) + |A|` when `|a - A| ≤ R` and `|X - zx| ≤ 1`. -/
theorem prod_err {a X A z R : ℝ} (ha : |a - A| ≤ R) (hX : |X - z| ≤ 1) :
    |a * X - A * z| ≤ R * (|z| + 1) + |A| := by
  have hR : 0 ≤ R := le_trans (abs_nonneg _) ha
  have hXb : |X| ≤ |z| + 1 := by
    have := abs_sub_abs_le_abs_sub X z; linarith
  have e : a * X - A * z = (a - A) * X + A * (X - z) := by ring
  rw [e]
  calc |(a - A) * X + A * (X - z)| ≤ |(a - A) * X| + |A * (X - z)| := abs_add_le _ _
    _ = |a - A| * |X| + |A| * |X - z| := by rw [abs_mul, abs_mul]
    _ ≤ R * (|z| + 1) + |A| * 1 := by
        gcongr
    _ = R * (|z| + 1) + |A| := by ring

theorem encl_step {P Q z : ℝ × ℝ} {e1 e2 : ℤ × ℤ × ℕ} {zx : ℤ} {zy : ℕ}
    (h1 : Encl P e1) (h2 : Encl Q e2) (hx : |Dn * z.1 - zx| ≤ 1) (hy : |Dn * z.2 - zy| ≤ 1) :
    Encl (cstep P Q z) (encStep e1 e2 zx zy) := by
  obtain ⟨h1x, h1y⟩ := h1
  obtain ⟨h2x, h2y⟩ := h2
  set A : ℤ := e2.1 - e1.1
  set B : ℤ := e2.2.1 - e1.2.1
  set R : ℕ := e1.2.2 + e2.2.2
  have hD := Dn_pos
  -- scaled differences
  have hA : |Dn * (Q.1 - P.1) - (A : ℝ)| ≤ (R : ℝ) := by
    have e : Dn * (Q.1 - P.1) - (A : ℝ) = (Dn * Q.1 - e2.1) - (Dn * P.1 - e1.1) := by
      simp only [A]; push_cast; ring
    rw [e]; simp only [R]; push_cast
    calc _ ≤ |Dn * Q.1 - e2.1| + |Dn * P.1 - e1.1| := abs_sub _ _
      _ ≤ _ := by linarith
  have hB : |Dn * (Q.2 - P.2) - (B : ℝ)| ≤ (R : ℝ) := by
    have e : Dn * (Q.2 - P.2) - (B : ℝ) = (Dn * Q.2 - e2.2.1) - (Dn * P.2 - e1.2.1) := by
      simp only [B]; push_cast; ring
    rw [e]; simp only [R]; push_cast
    calc _ ≤ |Dn * Q.2 - e2.2.1| + |Dn * P.2 - e1.2.1| := abs_sub _ _
      _ ≤ _ := by linarith
  have pAx := prod_err hA hx
  have pBy := prod_err hB hy
  have pAy := prod_err hA hy
  have pBx := prod_err hB hx
  -- the error bound
  set E : ℕ := R * (zx.natAbs + 1) + A.natAbs + R * (zy + 1) + B.natAbs
  have hE : (E : ℝ) = R * (|(zx : ℝ)| + 1) + |(A : ℝ)| + R * (|(zy : ℝ)| + 1) + |(B : ℝ)| := by
    simp only [E]; push_cast
    simp only [natAbs_cast]
    have : |((zy : ℕ) : ℝ)| = (zy : ℝ) := abs_of_nonneg (by positivity)
    rw [this]
  have hceil := ceil_div_bound E netPrec
  have hEdef : encStep e1 e2 zx zy =
      (e1.1 + (A * zx - B * zy) / 2 ^ netPrec, e1.2.1 + (A * zy + B * zx) / 2 ^ netPrec,
        e1.2.2 + (E + 2 ^ netPrec - 1) / 2 ^ netPrec + 1) := by
    simp only [encStep, A, B, R, E]
  rw [hEdef]
  refine ⟨?_, ?_⟩
  · -- first coordinate
    simp only [cstep]
    obtain ⟨f1, f2⟩ := ediv_bounds (A * zx - B * zy) netPrec
    set q : ℤ := (A * zx - B * zy) / 2 ^ netPrec
    have key : Dn * (P.1 + ((Q.1 - P.1) * z.1 - (Q.2 - P.2) * z.2)) - ((e1.1 + q : ℤ) : ℝ) =
        (Dn * P.1 - e1.1) +
          ((Dn * (Q.1 - P.1)) * (Dn * z.1) - (A : ℝ) * zx -
            ((Dn * (Q.2 - P.2)) * (Dn * z.2) - (B : ℝ) * zy)) / Dn +
          (((A * zx - B * zy : ℤ) : ℝ) / Dn - q) := by
      field_simp; push_cast; ring
    rw [key]
    have t2 : |((Dn * (Q.1 - P.1)) * (Dn * z.1) - (A : ℝ) * zx -
            ((Dn * (Q.2 - P.2)) * (Dn * z.2) - (B : ℝ) * zy)) / Dn| ≤ (E : ℝ) / Dn := by
      rw [abs_div, abs_of_pos hD]
      apply div_le_div_of_nonneg_right _ hD.le
      rw [hE]
      calc _ ≤ |(Dn * (Q.1 - P.1)) * (Dn * z.1) - (A : ℝ) * zx| +
              |(Dn * (Q.2 - P.2)) * (Dn * z.2) - (B : ℝ) * zy| := abs_sub _ _
        _ ≤ _ := by linarith
    have t3 : |((A * zx - B * zy : ℤ) : ℝ) / Dn - q| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    refine le_trans (abs_add_three _ _ _) ?_
    have hc : (E : ℝ) / Dn ≤ (((E + 2 ^ netPrec - 1) / 2 ^ netPrec : ℕ) : ℝ) := hceil
    push_cast at t3 hc ⊢
    linarith
  · -- second coordinate
    simp only [cstep]
    obtain ⟨f1, f2⟩ := ediv_bounds (A * zy + B * zx) netPrec
    set q : ℤ := (A * zy + B * zx) / 2 ^ netPrec
    have key : Dn * (P.2 + ((Q.1 - P.1) * z.2 + (Q.2 - P.2) * z.1)) - ((e1.2.1 + q : ℤ) : ℝ) =
        (Dn * P.2 - e1.2.1) +
          ((Dn * (Q.1 - P.1)) * (Dn * z.2) - (A : ℝ) * zy +
            ((Dn * (Q.2 - P.2)) * (Dn * z.1) - (B : ℝ) * zx)) / Dn +
          (((A * zy + B * zx : ℤ) : ℝ) / Dn - q) := by
      field_simp; push_cast; ring
    rw [key]
    have t2 : |((Dn * (Q.1 - P.1)) * (Dn * z.2) - (A : ℝ) * zy +
            ((Dn * (Q.2 - P.2)) * (Dn * z.1) - (B : ℝ) * zx)) / Dn| ≤ (E : ℝ) / Dn := by
      rw [abs_div, abs_of_pos hD]
      apply div_le_div_of_nonneg_right _ hD.le
      rw [hE]
      calc _ ≤ |(Dn * (Q.1 - P.1)) * (Dn * z.2) - (A : ℝ) * zy| +
              |(Dn * (Q.2 - P.2)) * (Dn * z.1) - (B : ℝ) * zx| := abs_add_le _ _
        _ ≤ _ := by linarith
    have t3 : |((A * zy + B * zx : ℤ) : ℝ) / Dn - q| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    refine le_trans (abs_add_three _ _ _) ?_
    have hc : (E : ℝ) / Dn ≤ (((E + 2 ^ netPrec - 1) / 2 ^ netPrec : ℕ) : ℝ) := hceil
    push_cast at t3 hc ⊢
    linarith

/-! ## Determinants -/

/-- `det2UB` is an upper bound for `2 ^ (2 netPrec) · det(q - p, r - p)`. -/
theorem det_UB {p q r : ℝ × ℝ} {ep eq er : ℤ × ℤ × ℕ}
    (hp : Encl p ep) (hq : Encl q eq) (hr : Encl r er) :
    Dn ^ 2 * det2 p q r ≤ (det2UB ep eq er : ℝ) := by
  obtain ⟨hpx, hpy⟩ := hp
  obtain ⟨hqx, hqy⟩ := hq
  obtain ⟨hrx, hry⟩ := hr
  have hD := Dn_pos
  set Ax : ℤ := eq.1 - ep.1
  set Ay : ℤ := eq.2.1 - ep.2.1
  set Bx : ℤ := er.1 - ep.1
  set By : ℤ := er.2.1 - ep.2.1
  set Ar : ℕ := eq.2.2 + ep.2.2
  set Br : ℕ := er.2.2 + ep.2.2
  have dAx : |Dn * (q.1 - p.1) - (Ax : ℝ)| ≤ (Ar : ℝ) := by
    have e : Dn * (q.1 - p.1) - (Ax : ℝ) = (Dn * q.1 - eq.1) - (Dn * p.1 - ep.1) := by
      simp only [Ax]; push_cast; ring
    rw [e]; simp only [Ar]; push_cast
    calc _ ≤ |Dn * q.1 - eq.1| + |Dn * p.1 - ep.1| := abs_sub _ _
      _ ≤ _ := by linarith
  have dAy : |Dn * (q.2 - p.2) - (Ay : ℝ)| ≤ (Ar : ℝ) := by
    have e : Dn * (q.2 - p.2) - (Ay : ℝ) = (Dn * q.2 - eq.2.1) - (Dn * p.2 - ep.2.1) := by
      simp only [Ay]; push_cast; ring
    rw [e]; simp only [Ar]; push_cast
    calc _ ≤ |Dn * q.2 - eq.2.1| + |Dn * p.2 - ep.2.1| := abs_sub _ _
      _ ≤ _ := by linarith
  have dBx : |Dn * (r.1 - p.1) - (Bx : ℝ)| ≤ (Br : ℝ) := by
    have e : Dn * (r.1 - p.1) - (Bx : ℝ) = (Dn * r.1 - er.1) - (Dn * p.1 - ep.1) := by
      simp only [Bx]; push_cast; ring
    rw [e]; simp only [Br]; push_cast
    calc _ ≤ |Dn * r.1 - er.1| + |Dn * p.1 - ep.1| := abs_sub _ _
      _ ≤ _ := by linarith
  have dBy : |Dn * (r.2 - p.2) - (By : ℝ)| ≤ (Br : ℝ) := by
    have e : Dn * (r.2 - p.2) - (By : ℝ) = (Dn * r.2 - er.2.1) - (Dn * p.2 - ep.2.1) := by
      simp only [By]; push_cast; ring
    rw [e]; simp only [Br]; push_cast
    calc _ ≤ |Dn * r.2 - er.2.1| + |Dn * p.2 - ep.2.1| := abs_sub _ _
      _ ≤ _ := by linarith
  -- |a b - A B| ≤ R (|B| + S) + |A| S  when |a - A| ≤ R, |b - B| ≤ S
  have pe : ∀ {a b A B R S : ℝ}, |a - A| ≤ R → |b - B| ≤ S →
      |a * b - A * B| ≤ R * (|B| + S) + |A| * S := by
    intro a b A B R S ha hb
    have hbb : |b| ≤ |B| + S := by have := abs_sub_abs_le_abs_sub b B; linarith
    have e : a * b - A * B = (a - A) * b + A * (b - B) := by ring
    rw [e]
    calc _ ≤ |(a - A) * b| + |A * (b - B)| := abs_add_le _ _
      _ = |a - A| * |b| + |A| * |b - B| := by rw [abs_mul, abs_mul]
      _ ≤ R * (|B| + S) + |A| * S := by
          have hR : 0 ≤ R := le_trans (abs_nonneg _) ha
          gcongr
  have e1 := pe dAx dBy
  have e2 := pe dAy dBx
  have hUB : (det2UB ep eq er : ℝ) = (Ax : ℝ) * By - (Ay : ℝ) * Bx +
      (Ar : ℝ) * (|(By : ℝ)| + Br) + |(Ax : ℝ)| * Br + (Ar : ℝ) * (|(Bx : ℝ)| + Br) +
      |(Ay : ℝ)| * Br := by
    simp only [det2UB, Ax, Ay, Bx, By, Ar, Br]; push_cast; ring
  have key : Dn ^ 2 * det2 p q r =
      (Dn * (q.1 - p.1)) * (Dn * (r.2 - p.2)) - (Dn * (q.2 - p.2)) * (Dn * (r.1 - p.1)) := by
    simp only [det2]; ring
  rw [key, hUB]
  have a1 := (abs_le.1 e1).2
  have a2 := (abs_le.1 e2).1
  linarith

theorem det_le_of_UB {p q r : ℝ × ℝ} {ep eq er : ℤ × ℤ × ℕ}
    (hp : Encl p ep) (hq : Encl q eq) (hr : Encl r er) (h : det2UB ep eq er ≤ 0) :
    det2 p q r ≤ 0 := by
  have hU : (det2UB ep eq er : ℝ) ≤ 0 := by exact_mod_cast h
  have := det_UB hp hq hr
  have hD2 : 0 < Dn ^ 2 := by have := Dn_pos; positivity
  nlinarith

theorem det_lt_of_UB {p q r : ℝ × ℝ} {ep eq er : ℤ × ℤ × ℕ}
    (hp : Encl p ep) (hq : Encl q eq) (hr : Encl r er) (h : det2UB ep eq er < 0) :
    det2 p q r < 0 := by
  have hU : (det2UB ep eq er : ℝ) < 0 := by exact_mod_cast h
  have := det_UB hp hq hr
  have hD2 : 0 < Dn ^ 2 := by have := Dn_pos; positivity
  nlinarith

/-! ## Exact geometry of a step -/

theorem cstep_sub (P Q z : ℝ × ℝ) :
    (cstep P Q z).1 - P.1 = (Q.1 - P.1) * z.1 - (Q.2 - P.2) * z.2 ∧
      (cstep P Q z).2 - P.2 = (Q.1 - P.1) * z.2 + (Q.2 - P.2) * z.1 := by
  simp [cstep]

/-- Squared distances of a step: `|R - P|² = |Q - P|² |z|²`, `|R - Q|² = |Q - P|² |z - 1|²`. -/
theorem step_d2 (P Q z : ℝ × ℝ) :
    d2 (cstep P Q z) P = d2 Q P * (z.1 ^ 2 + z.2 ^ 2) ∧
      d2 (cstep P Q z) Q = d2 Q P * ((z.1 - 1) ^ 2 + z.2 ^ 2) := by
  simp only [d2, cstep]; constructor <;> ring

/-- Orientation of a step: `det(Q - P, R - P) = |Q - P|² y`. -/
theorem step_det (P Q z : ℝ × ℝ) : det2 P Q (cstep P Q z) = d2 Q P * z.2 := by
  simp only [det2, d2, cstep]; ring

/-- The determinant is invariant under rotating the three points. -/
theorem det2_rot (a b c : ℝ × ℝ) : det2 b c a = det2 a b c := by
  simp only [det2]; ring

theorem det2_left (p q : ℝ × ℝ) : det2 p q p = 0 := by simp [det2]
theorem det2_right (p q : ℝ × ℝ) : det2 p q q = 0 := by simp only [det2]; ring

theorem d2_comm (a b : ℝ × ℝ) : d2 a b = d2 b a := by simp only [d2]; ring

end Nets
end FlatDurer
