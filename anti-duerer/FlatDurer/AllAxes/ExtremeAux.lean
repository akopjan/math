module

public import FlatDurer.AllAxes.Proof_ax_isFace_apex

public section

/-!
# AllAxes: extreme points on the unit sphere and centre points

* every point of `axSolid` on the unit sphere (south pole, apexes, lattice points) is the unique
  maximizer of `⟪w, ·⟫`;
* every centre point is the unique maximizer of the plane functional of its own square circle.
-/

namespace FlatDurer
namespace AllAxes

open Classical

theorem sphere_lt {w q : E3} (hw : ‖w‖ = 1) (hq : ‖q‖ = 1) (hne : q ≠ w) : inner ℝ w q < 1 := by
  have h := norm_sub_sq_real w q
  rw [hw, hq] at h
  have : 0 < ‖w - q‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
  nlinarith

theorem hh_le' : hh ≤ 1 / 1024 := by
  unfold hh
  calc (1 / 2 : ℝ) ^ 90 ≤ (1 / 2) ^ 10 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
    _ = 1 / 1024 := by norm_num

theorem gg_le : gg * 1024 ≤ dd ∧ gg * 2 ^ 400 ≤ hh ^ 3 := by
  have hg := gg_small
  have hd : dd = hh ^ 3 := by unfold dd; rfl
  have h10 : (1024 : ℝ) ≤ 2 ^ 400 := by
    have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show 10 ≤ 400 by norm_num)
    norm_num at this ⊢; exact this
  refine ⟨?_, hg⟩
  rw [hd]
  calc gg * 1024 ≤ gg * 2 ^ 400 := by have := gg_pos; gcongr
    _ ≤ hh ^ 3 := hg

theorem cell_lt_sphere {w : E3} (hw : ‖w‖ = 1) (x : CellIdx) {t : ℕ} (ht : t < 71) (t1 : t ≠ 1)
    (t2 : t ≠ 2) : inner ℝ w (cellPoint x t) < 1 := by
  have h0 : inner ℝ w (cenPt x.1.1 x.1.2) - 1 ≤ -dd := by
    have := real_inner_le_norm w (cenPt x.1.1 x.1.2)
    rw [hw, norm_cenPt] at this; linarith
  have h1 : inner ℝ w (cP1 x) - 1 ≤ -0 := by
    have := real_inner_le_norm w (cP1 x)
    have hn : ‖cP1 x‖ = 1 := norm_latPt _ _
    rw [hw, hn] at this; linarith
  have h2 : inner ℝ w (cP2 x) - 1 ≤ -0 := by
    have := real_inner_le_norm w (cP2 x)
    have hn : ‖cP2 x‖ = 1 := norm_latPt _ _
    rw [hw, hn] at this; linarith
  have key := cell_le' w 1 x ht (le_of_eq hw) h0 h1 h2
  obtain ⟨-, -, -, -, -, h34, -⟩ := tvec_bounds ht
  have h34 := h34 t1 t2
  obtain ⟨g1, -⟩ := gg_le
  have hgg := gg_pos
  have hdd := dd_pos
  have hXY : 1 / 4 ≤ 1 - tVec t 0 - tVec t 1 := by linarith
  have hq : (1 / 4) * dd ≤ (1 - tVec t 0 - tVec t 1) * dd := mul_le_mul_of_nonneg_right hXY hdd.le
  have : inner ℝ w (cellPoint x t) - 1 < 0 := by
    calc inner ℝ w (cellPoint x t) - 1
        ≤ -((1 - tVec t 0 - tVec t 1) * dd + tVec t 0 * 0 + tVec t 1 * 0) + 8 * gg * 1 := key
      _ = -((1 - tVec t 0 - tVec t 1) * dd) + 8 * gg := by ring
      _ < 0 := by linarith only [hq, g1, hgg]
  exact sub_neg.1 this

theorem norm_southPole : ‖southPole‖ = 1 := by
  have h : ‖southPole‖ ^ 2 = 1 := by rw [norm_sq3]; simp [southPole]
  nlinarith [norm_nonneg southPole]

/-- Norm-one points of the solid. -/
theorem sphere_points {q : E3} (hq : q ∈ axSolid) :
    ‖q‖ = 1 ∨ ∃ x ∈ cellIdx, ∃ t < 71, t ≠ 1 ∧ t ≠ 2 ∧ cellPoint x t = q := by
  rcases mem_axSolid.1 hq with (rfl | rfl | rfl | rfl | rfl) | ⟨x, hx, t, ht, rfl⟩
  · exact Or.inl norm_southPole
  · exact Or.inl (norm_sig _ _)
  · exact Or.inl (norm_sig _ _)
  · exact Or.inl (norm_sig _ _)
  · exact Or.inl (norm_sig _ _)
  · obtain ⟨-, e1, e2⟩ := cellPoint_012 x
    by_cases t1 : t = 1
    · subst t1; left; rw [e1, cP1, norm_latPt]
    by_cases t2 : t = 2
    · subst t2; left; rw [e2, cP2, norm_latPt]
    exact Or.inr ⟨x, hx, t, ht, t1, t2, rfl⟩

theorem sphere_extreme {w : E3} (hwS : w ∈ axSolid) (hw : ‖w‖ = 1) :
    w ∈ (convexHull ℝ (axSolid : Set E3)).extremePoints ℝ := by
  refine mem_extremePoints_of_functional hwS w 1 (by rw [real_inner_self_eq_norm_sq, hw]; norm_num) ?_
  intro q hq hne
  rcases sphere_points hq with h | ⟨x, -, t, ht, t1, t2, rfl⟩
  · exact sphere_lt hw h hne
  · exact cell_lt_sphere hw x ht t1 t2

/-! ## Centre points -/

@[expose] noncomputable def qm1 (a : ℤ) : ℝ := hh * ((a : ℝ) + 1 / 2)

@[expose] noncomputable def sqNrm (a b : ℤ) : E3 := circNrm (qm1 a) (qm1 b) (hh ^ 2 / 2)
@[expose] noncomputable def sqOff (a b : ℤ) : ℝ := circOff (qm1 a) (qm1 b) (hh ^ 2 / 2)

theorem qm1_bound {a : ℤ} (h0 : -NN ≤ a) (h1 : a < NN) : -2 ≤ qm1 a ∧ qm1 a ≤ 2 := by
  have h0' : -(NN : ℝ) ≤ a := by exact_mod_cast h0
  have h1' : (a : ℝ) + 1 ≤ NN := by exact_mod_cast h1
  have := hh_NN
  have := hh_pos
  unfold qm1
  constructor <;> nlinarith

theorem sq_val (a b : ℤ) (x y : ℝ) :
    inner ℝ (sqNrm a b) (sig x y) - sqOff a b =
      -cpow (qm1 a) (qm1 b) (hh ^ 2 / 2) x y / (1 + x ^ 2 + y ^ 2) := circ_sig _ _ _ _ _

theorem sq_lat (a b a' b' : ℤ) : cpow (qm1 a) (qm1 b) (hh ^ 2 / 2) (hh * a') (hh * b') =
    hh ^ 2 * (((a' - a : ℤ) : ℝ) * (((a' - a : ℤ) : ℝ) - 1) + ((b' - b : ℤ) : ℝ) * (((b' - b : ℤ) : ℝ) - 1)) := by
  simp only [cpow, qm1]; push_cast; ring

theorem int_kk (k : ℤ) : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
  have : 0 ≤ k * (k - 1) := by
    rcases (show k ≤ 0 ∨ 1 ≤ k by omega) with h | h <;> nlinarith
  exact_mod_cast this

theorem sq_lat_nonneg (a b a' b' : ℤ) : 0 ≤ cpow (qm1 a) (qm1 b) (hh ^ 2 / 2) (hh * a') (hh * b') := by
  rw [sq_lat]
  have := int_kk (a' - a); have := int_kk (b' - b)
  positivity

theorem sq_cen (a b a' b' : ℤ) (hne : (a', b') ≠ (a, b)) :
    0 < cpow (qm1 a) (qm1 b) (hh ^ 2 / 2) (qm1 a') (qm1 b') := by
  have e : cpow (qm1 a) (qm1 b) (hh ^ 2 / 2) (qm1 a') (qm1 b') =
      hh ^ 2 * (((a' - a : ℤ) : ℝ) ^ 2 + ((b' - b : ℤ) : ℝ) ^ 2 - 1 / 2) := by
    simp only [cpow, qm1]; push_cast; ring
  rw [e]
  have : 1 ≤ (a' - a) ^ 2 + (b' - b) ^ 2 := by
    by_contra h
    push Not at h
    have h1 : (a' - a) ^ 2 = 0 := by nlinarith [sq_nonneg (a' - a), sq_nonneg (b' - b)]
    have h2 : (b' - b) ^ 2 = 0 := by nlinarith [sq_nonneg (a' - a), sq_nonneg (b' - b)]
    apply hne
    have : a' - a = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
    have : b' - b = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
    ext <;> simp <;> omega
  have : (1 : ℝ) ≤ ((a' - a : ℤ) : ℝ) ^ 2 + ((b' - b : ℤ) : ℝ) ^ 2 := by exact_mod_cast this
  have := hh_pos
  have : 0 < hh ^ 2 := by positivity
  nlinarith

theorem sqOff_bounds {a b : ℤ} (ha0 : -NN ≤ a) (ha1 : a < NN) (hb0 : -NN ≤ b) (hb1 : b < NN) :
    1 / 4 ≤ sqOff a b ∧ sqOff a b ≤ 5 := by
  obtain ⟨p0, p1⟩ := qm1_bound ha0 ha1
  obtain ⟨q0, q1⟩ := qm1_bound hb0 hb1
  have := hh_le
  have := hh_pos
  unfold sqOff circOff
  constructor <;> nlinarith [sq_nonneg (qm1 a), sq_nonneg (qm1 b)]

theorem norm_sqNrm {a b : ℤ} (ha0 : -NN ≤ a) (ha1 : a < NN) (hb0 : -NN ≤ b) (hb1 : b < NN) :
    ‖sqNrm a b‖ ≤ 5 := by
  obtain ⟨p0, p1⟩ := qm1_bound ha0 ha1
  obtain ⟨q0, q1⟩ := qm1_bound hb0 hb1
  have := hh_le
  have := hh_pos
  have h : ‖sqNrm a b‖ ^ 2 ≤ 25 := by
    rw [norm_sq3]
    simp only [sqNrm, circNrm, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have w0 : -4 ≤ (1 + hh ^ 2 / 2 - qm1 a ^ 2 - qm1 b ^ 2) / 2 := by nlinarith
    have w1 : (1 + hh ^ 2 / 2 - qm1 a ^ 2 - qm1 b ^ 2) / 2 ≤ 1 := by nlinarith
    nlinarith
  nlinarith [norm_nonneg (sqNrm a b)]

/-- The centre point is beyond its own square plane by at least `hh² / 40`. -/
theorem sq_centre_val {a b : ℤ} (ha0 : -NN ≤ a) (ha1 : a < NN) (hb0 : -NN ≤ b) (hb1 : b < NN) :
    hh ^ 2 / 40 ≤ inner ℝ (sqNrm a b) (cenPt a b) - sqOff a b := by
  obtain ⟨p0, p1⟩ := qm1_bound ha0 ha1
  obtain ⟨q0, q1⟩ := qm1_bound hb0 hb1
  obtain ⟨o0, o1⟩ := sqOff_bounds ha0 ha1 hb0 hb1
  have hl := hh_le'
  have hp := hh_pos
  have hd : dd = hh ^ 3 := by unfold dd; rfl
  rw [inner_cenPt]
  have e : inner ℝ (sqNrm a b) (sig (hh * (a + 1 / 2)) (hh * (b + 1 / 2))) - sqOff a b =
      (hh ^ 2 / 2) / (1 + qm1 a ^ 2 + qm1 b ^ 2) := by
    have := sq_val a b (qm1 a) (qm1 b)
    simp only [qm1] at this ⊢
    rw [this]; simp only [cpow]; ring
  rw [e]
  have hden : 0 < 1 + qm1 a ^ 2 + qm1 b ^ 2 := one_add_sq_pos _ _
  have hden9 : 1 + qm1 a ^ 2 + qm1 b ^ 2 ≤ 9 := by nlinarith
  have hfrac : hh ^ 2 / 18 ≤ (hh ^ 2 / 2) / (1 + qm1 a ^ 2 + qm1 b ^ 2) := by
    rw [le_div_iff₀ hden]; nlinarith [sq_nonneg hh]
  have hdd : dd ≤ hh ^ 2 / 1024 := by
    rw [hd]; have : hh ^ 3 = hh ^ 2 * hh := by ring
    rw [this]; nlinarith [sq_nonneg hh]
  have hdd0 := dd_pos
  have : (1 - dd) * (hh ^ 2 / 18) ≤ (1 - dd) * ((hh ^ 2 / 2) / (1 + qm1 a ^ 2 + qm1 b ^ 2)) :=
    mul_le_mul_of_nonneg_left hfrac (by linarith [dd_lt_one])
  nlinarith [sq_nonneg hh]

end AllAxes
end FlatDurer
