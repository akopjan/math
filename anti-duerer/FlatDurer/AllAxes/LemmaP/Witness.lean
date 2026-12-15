module

public import FlatDurer.AllAxes.LemmaP.Kappa

public section

/-!
# Lemma P: transfer of the robust witnesses

Each term `kap z · cdot(P'_i − P'_j, P'_k − P'_l)` is `c₁₁c₂₂ κ_z (dot ± δR ‖e‖₁‖d‖₁)`, so
`edgeQ ≤ c₁₁c₂₂ · edgeScoreR δR` and the hub sums are at least `c₁₁c₂₂` times the robust hub
sums.  Integrality (`kappaDen · 2⁴¹⁰`) turns the strict inequalities into the margin `μL`.
-/

namespace FlatDurer
namespace AllAxes
namespace Lin

open Analysis Complex

set_option exponentiation.threshold 600

/-! ## Integrality -/

/-- `q · M` is an integer. -/
@[expose] def IntM (M q : ℚ) : Prop := ∃ n : ℤ, q * M = n

theorem IntM.zero (M : ℚ) : IntM M 0 := ⟨0, by simp⟩

theorem IntM.add {M q r : ℚ} (h1 : IntM M q) (h2 : IntM M r) : IntM M (q + r) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a + b, by push_cast; rw [add_mul, ha, hb]⟩

theorem IntM.neg {M q : ℚ} (h1 : IntM M q) : IntM M (-q) := by
  obtain ⟨a, ha⟩ := h1
  exact ⟨-a, by push_cast; rw [neg_mul, ha]⟩

theorem IntM.mul {M M' N q r : ℚ} (h1 : IntM M q) (h2 : IntM M' r) (hN : M * M' = N) :
    IntM N (q * r) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a * b, by push_cast; rw [← ha, ← hb, ← hN]; ring⟩

theorem IntM.list_sum {M : ℚ} {α : Type*} (l : List α) (F : α → ℚ)
    (h : ∀ x ∈ l, IntM M (F x)) : IntM M (l.map F).sum := by
  induction l with
  | nil => exact IntM.zero M
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons]
    exact (h x (by simp)).add (ih fun y hy => h y (by simp [hy]))

theorem IntM.lift {M q : ℚ} (h : IntM M q) (k : ℤ) : IntM (M * k) q := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n * k, by rw [← mul_assoc, hn]; push_cast; ring⟩

theorem IntM.abs' {M q : ℚ} (hM : 0 < M) (h : IntM M q) : IntM M |q| := by
  obtain ⟨n, hn⟩ := h
  refine ⟨|n|, ?_⟩
  rw [← abs_of_pos hM, ← abs_mul, hn]
  push_cast
  rfl

theorem intM_kappa {z : ℕ} (hz : 3 ≤ z) (hz' : z < 71) : IntM (kappaDen : ℚ) (kappa z) := by
  obtain ⟨m, hm⟩ := den_dvd_kappaDen hz hz'
  refine ⟨(kappa z).num * m, ?_⟩
  rw [hm]; push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

theorem intM_sub_tP (i j : ℕ) : IntM (2 ^ 168) (sub2 (tP i) (tP j)).1 ∧
    IntM (2 ^ 168) (sub2 (tP i) (tP j)).2 := by
  constructor
  · exact ⟨(templateRow i).1 - (templateRow j).1, by simp only [sub2, tP]; push_cast; field_simp⟩
  · exact ⟨(templateRow i).2.1 - (templateRow j).2.1, by
      simp only [sub2, tP]; push_cast; field_simp⟩

theorem intM_dot2_sub_tP (i j k l : ℕ) :
    IntM (2 ^ 336) (dot2 (sub2 (tP i) (tP j)) (sub2 (tP k) (tP l))) := by
  obtain ⟨a1, a2⟩ := intM_sub_tP i j
  obtain ⟨b1, b2⟩ := intM_sub_tP k l
  exact (a1.mul b1 (by norm_num)).add (a2.mul b2 (by norm_num))

theorem intM_l1_sub_tP (i j : ℕ) : IntM (2 ^ 168) (l1 (sub2 (tP i) (tP j))) := by
  obtain ⟨a1, a2⟩ := intM_sub_tP i j
  unfold l1
  exact (a1.abs' (by positivity)).add (a2.abs' (by positivity))

theorem δR_eq : δR = 1 / 2 ^ 74 := by unfold δR; rfl

theorem intM_δR : IntM (2 ^ 74) δR := ⟨1, by rw [δR_eq]; norm_num⟩

theorem intM_sign {s : ℚ} (hs : s = 1 ∨ s = -1) : IntM 1 s := by
  rcases hs with rfl | rfl
  · exact ⟨1, by norm_num⟩
  · exact ⟨-1, by norm_num⟩

/-- The robust terms are multiples of `2⁻⁴¹⁰`. -/
theorem intM_robust_term {s t : ℚ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (i j k l : ℕ) :
    IntM (2 ^ 410) (s * dot2 (sub2 (tP i) (tP j)) (sub2 (tP k) (tP l)) +
      t * (δR * l1 (sub2 (tP i) (tP j)) * l1 (sub2 (tP k) (tP l)))) := by
  have h1 : IntM (2 ^ 336) (s * dot2 (sub2 (tP i) (tP j)) (sub2 (tP k) (tP l))) :=
    (intM_sign hs).mul (intM_dot2_sub_tP i j k l) (by norm_num)
  have h1' : IntM (2 ^ 410) (s * dot2 (sub2 (tP i) (tP j)) (sub2 (tP k) (tP l))) := by
    have := h1.lift (2 ^ 74)
    rwa [show (2 : ℚ) ^ 336 * (((2 ^ 74 : ℤ)) : ℚ) = 2 ^ 410 by norm_num] at this
  have h2 : IntM (2 ^ 242) (δR * l1 (sub2 (tP i) (tP j))) :=
    intM_δR.mul (intM_l1_sub_tP i j) (by norm_num)
  have h3 : IntM (2 ^ 410) (δR * l1 (sub2 (tP i) (tP j)) * l1 (sub2 (tP k) (tP l))) :=
    h2.mul (intM_l1_sub_tP k l) (by norm_num)
  exact h1'.add ((intM_sign ht).mul h3 (by norm_num))

theorem le_of_intM_neg {N q : ℚ} (hN : 0 < N) (h : IntM N q) (hq : q < 0) : q ≤ -(1 / N) := by
  obtain ⟨n, hn⟩ := h
  have hn0 : (n : ℚ) < 0 := by rw [← hn]; exact mul_neg_of_neg_of_pos hq hN
  have hn1 : (n : ℚ) ≤ -1 := by
    have : n < 0 := by exact_mod_cast hn0
    have : n ≤ -1 := by omega
    exact_mod_cast this
  have : q * N ≤ -1 := by rw [hn]; exact hn1
  rw [div_eq_mul_inv, one_mul, le_neg]
  rw [← neg_le_neg_iff, neg_neg] at this
  calc N⁻¹ ≤ (-(q * N)) * N⁻¹ := by
        have := inv_pos.mpr hN
        nlinarith
    _ = -q := by field_simp

theorem le_of_intM_pos {N q : ℚ} (hN : 0 < N) (h : IntM N q) (hq : 0 < q) : 1 / N ≤ q := by
  have := le_of_intM_neg hN h.neg (by linarith)
  linarith

/-- The margin `2⁻⁴¹⁰ / kappaDen`, halved, is at least `μL`. -/
theorem muL_le : μL ≤ (1 / 2) * ((1 / ((kappaDen : ℚ) * 2 ^ 410) : ℚ) : ℝ) := by
  have h1 : (0 : ℝ) < kappaDen := by exact_mod_cast kappaDen_pos
  have h2 : (kappaDen : ℝ) ≤ 2 ^ 33900 := by exact_mod_cast kappaDen_le
  push_cast
  have e : (1 / 2 : ℝ) * (1 / ((kappaDen : ℝ) * 2 ^ 410)) = 1 / ((kappaDen : ℝ) * 2 ^ 411) := by
    field_simp
  rw [e, μL]
  have h3 : (1 / 2 : ℝ) ^ 34400 ≤ (1 / 2) ^ 34311 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
  refine h3.trans ?_
  rw [one_div_pow]
  apply one_div_le_one_div_of_le (by positivity)
  rw [show (34311 : ℕ) = 33900 + 411 by norm_num, pow_add]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

/-! ## One term -/

theorem abs_dot_le_l1 (a b : ℚ × ℚ) :
    |((dot2 a b : ℚ) : ℝ)| ≤ ((l1 a * l1 b : ℚ) : ℝ) := by
  rw [Rat.cast_mul, l1_cast, l1_cast]
  simp only [dot2, Rat.cast_add, Rat.cast_mul]
  set a1 := ((a.1 : ℚ) : ℝ)
  set a2 := ((a.2 : ℚ) : ℝ)
  set b1 := ((b.1 : ℚ) : ℝ)
  set b2 := ((b.2 : ℚ) : ℝ)
  have h1 := abs_add_le (a1 * b1) (a2 * b2)
  rw [abs_mul, abs_mul] at h1
  have : 0 ≤ |a1| * |b2| + |a2| * |b1| := by positivity
  nlinarith

section
variable (C : LinCell)

theorem LinCell.term {i j k l z : ℕ} (hk : k < 71) (hl : l < 71) (he : sub2 (tP i) (tP j) ≠ 0)
    (hz : 3 ≤ z) (hz' : z < 71) {s : ℝ} (hs : |s| = 1) :
    C.kap z * (s * cdot (C.P i - C.P j) (C.P k - C.P l)) ≤
        C.c11 * C.c22 * (((kappa z : ℚ) : ℝ) *
          (s * ((dot2 (sub2 (tP i) (tP j)) (sub2 (tP k) (tP l)) : ℚ) : ℝ) +
            (1 / 2) ^ 74 * ((l1 (sub2 (tP i) (tP j)) * l1 (sub2 (tP k) (tP l)) : ℚ) : ℝ))) ∧
      C.c11 * C.c22 * (((kappa z : ℚ) : ℝ) *
          (s * ((dot2 (sub2 (tP i) (tP j)) (sub2 (tP k) (tP l)) : ℚ) : ℝ) -
            (1 / 2) ^ 74 * ((l1 (sub2 (tP i) (tP j)) * l1 (sub2 (tP k) (tP l)) : ℚ) : ℝ))) ≤
        C.kap z * (s * cdot (C.P i - C.P j) (C.P k - C.P l)) := by
  have hρ : 0 < C.c11 * C.c22 := mul_pos C.c11_bounds.1 C.c22_bounds.1
  have hκ : 0 ≤ ((kappa z : ℚ) : ℝ) := by exact_mod_cast (kappa_bounds hz hz').1
  obtain ⟨k1, k2⟩ := C.kap_bounds hz hz'
  have hL0 : 0 ≤ ((l1 (sub2 (tP i) (tP j)) * l1 (sub2 (tP k) (tP l)) : ℚ) : ℝ) := by
    rw [Rat.cast_mul, l1_cast, l1_cast]; positivity
  have hX : |s * ((dot2 (sub2 (tP i) (tP j)) (sub2 (tP k) (tP l)) : ℚ) : ℝ)| ≤
      ((l1 (sub2 (tP i) (tP j)) * l1 (sub2 (tP k) (tP l)) : ℚ) : ℝ) := by
    rw [abs_mul, hs, one_mul]; exact abs_dot_le_l1 _ _
  have hX' : |s * cdot (C.P i - C.P j) (C.P k - C.P l) -
      s * ((dot2 (sub2 (tP i) (tP j)) (sub2 (tP k) (tP l)) : ℚ) : ℝ)| ≤
      (1 / 2) ^ 75 * ((l1 (sub2 (tP i) (tP j)) * l1 (sub2 (tP k) (tP l)) : ℚ) : ℝ) := by
    rw [← mul_sub, abs_mul, hs, one_mul]
    by_cases hd : sub2 (tP k) (tP l) = 0
    · have hkl : k = l := by
        by_contra hkl; exact tP_sub_ne hk hl hkl hd
      subst hkl
      rw [hd, sub_self]
      simp only [dot2, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, Rat.cast_zero, sub_zero]
      have : cdot (C.P i - C.P j) 0 = 0 := by simp [cdot]
      rw [this, abs_zero]
      rw [hd] at hL0
      exact mul_nonneg (by positivity) hL0
    · exact C.cdot_rel i j k l he hd
  have hW := C.W_le
  have hW0 := C.W_nonneg
  have hδ : 150 * C.W + (1 + 150 * C.W) * (1 / 2) ^ 75 ≤ (1 / 2 : ℝ) ^ 74 := by
    have : (150 : ℝ) * (1 / 2) ^ 500 + (1 + 150 * (1 / 2) ^ 500) * (1 / 2) ^ 75 ≤ (1 / 2) ^ 74 := by
      norm_num
    nlinarith
  exact term_bound hρ hκ k1 k2 hX hX' (by positivity) (by positivity) hδ

end

end Lin
end AllAxes
end FlatDurer
