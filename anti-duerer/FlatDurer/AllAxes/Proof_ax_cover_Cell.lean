module

public import FlatDurer.AllAxes.Proof_ax_cover_Aux

public section

/-!
# AllAxes, covering (§4.5): an abstract cell

A cell with coarse corners `c, p, p'` and template coordinates `X, Y, Z` (all rows in the unit
triangle, heights in `[0, 1]`): if the coarse determinant `det(c - s, p - c, p' - c)` is at least
`2⁻²⁰⁰`, then every placed point lies above the tangent plane at the south pole `s`, and every
template triple with positive planar orientation has positive determinant `det(q a - s, q b - s, q c - s)`
(main term `det(c - s, p - c, p' - c) · orient` plus `γ`-terms of size `≤ 600 γ`).

Conversions between cones at the south pole and convex combinations of projections.
-/

namespace FlatDurer
namespace AllAxes
namespace AxCover

open Set

/-- The abstract placement of the template. -/
@[expose] noncomputable def qpt (c p p' : E3) (X Y Z : ℕ → ℝ) (t : ℕ) : E3 :=
  c + (X t • (p - c) + Y t • (p' - c) + Z t • (gg • crossE (p - c) (p' - c)))

theorem gg_pos : 0 < gg := by unfold gg; positivity

theorem gg_le : gg ≤ (1 / 2) ^ 1000 := by
  unfold gg; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)

theorem sp0 : southPole 0 = 0 := by simp [southPole]
theorem sp1 : southPole 1 = 0 := by simp [southPole]
theorem sp2 : southPole 2 = -1 := by simp [southPole]

theorem norm_southPole : ‖southPole‖ = 1 := by
  have h := norm_sq_coords southPole
  rw [sp0, sp1, sp2] at h
  have := norm_nonneg southPole
  nlinarith

theorem E3_ext {x y : E3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  exacts [h0, h1, h2]

theorem proj0 (y : E3) : proj y 0 = y 0 / (1 + y 2) := by simp [proj]
theorem proj1 (y : E3) : proj y 1 = y 1 / (1 + y 2) := by simp [proj]
theorem proj2' (y : E3) : proj y 2 = 0 := by simp [proj]

theorem det3_tele (x y z x' y' z' : E3) :
    det3 (x + x') (y + y') (z + z') =
      det3 x y z + det3 x' (y + y') (z + z') + det3 x y' (z + z') + det3 x y z' := by
  simp only [det3_eq, PiLp.add_apply]; ring

theorem det3_affine (u a1 a2 : E3) (Xa Ya Xb Yb Xd Yd : ℝ) :
    det3 (u + Xa • a1 + Ya • a2) (u + Xb • a1 + Yb • a2) (u + Xd • a1 + Yd • a2) =
      det3 u a1 a2 * ((Xb - Xa) * (Yd - Ya) - (Yb - Ya) * (Xd - Xa)) := by
  simp only [det3_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem det3_le_of {x y z : E3} {A B C : ℝ} (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ B) (hz : ‖z‖ ≤ C) :
    |det3 x y z| ≤ A * B * C := by
  refine (abs_det3_le x y z).trans ?_
  have hA : 0 ≤ A := (norm_nonneg _).trans hx
  have hB : 0 ≤ B := (norm_nonneg _).trans hy
  exact mul_le_mul (mul_le_mul hx hy (norm_nonneg _) hA) hz (norm_nonneg _) (mul_nonneg hA hB)

theorem cell_abstract {c p p' : E3} {X Y Z : ℕ → ℝ}
    (hX : ∀ t, 0 ≤ X t) (hY : ∀ t, 0 ≤ Y t) (hXY : ∀ t, X t + Y t ≤ 1) (hZ0 : ∀ t, 0 ≤ Z t)
    (hZ1 : ∀ t, Z t ≤ 1)
    (hc : ‖c‖ ≤ 1) (hp : ‖p‖ ≤ 1) (hp' : ‖p'‖ ≤ 1)
    (hc2 : 1 / 9 ≤ 1 + c 2) (hp2 : 1 / 9 ≤ 1 + p 2) (hp'2 : 1 / 9 ≤ 1 + p' 2)
    (hK : (1 / 2) ^ 200 ≤ det3 (c - southPole) (p - c) (p' - c))
    (hΔ : ∀ a b d, 0 < orient2 (templateRow a) (templateRow b) (templateRow d) →
      (1 / 2) ^ 336 ≤ (X b - X a) * (Y d - Y a) - (Y b - Y a) * (X d - X a)) :
    (∀ t, 0 < 1 + qpt c p p' X Y Z t 2) ∧
    ∀ a b d, 0 < orient2 (templateRow a) (templateRow b) (templateRow d) →
      0 < det3 (qpt c p p' X Y Z a - southPole) (qpt c p p' X Y Z b - southPole)
        (qpt c p p' X Y Z d - southPole) := by
  set a1 := p - c with ha1
  set a2 := p' - c with ha2
  set n := crossE a1 a2 with hn
  set u0 := c - southPole with hu0
  have hg0 := gg_pos
  have hg1 := gg_le
  have hgs : gg ≤ 1 / 1000 :=
    hg1.trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num : 10 ≤ 1000)).trans
      (by norm_num))
  have nu0 : ‖u0‖ ≤ 2 := by
    rw [hu0]; refine (norm_sub_le _ _).trans ?_; rw [norm_southPole]; linarith
  have na1 : ‖a1‖ ≤ 2 := by rw [ha1]; refine (norm_sub_le _ _).trans ?_; linarith
  have na2 : ‖a2‖ ≤ 2 := by rw [ha2]; refine (norm_sub_le _ _).trans ?_; linarith
  have nn : ‖n‖ ≤ 4 := by
    rw [hn]; refine (norm_crossE_le _ _).trans ?_
    nlinarith [norm_nonneg a1, norm_nonneg a2]
  have hXa : ∀ t, |X t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (hX t)]; linarith [hY t, hXY t]
  have hYa : ∀ t, |Y t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (hY t)]; linarith [hX t, hXY t]
  refine ⟨?_, ?_⟩
  · intro t
    have hn2 := abs_coord_le_norm n 2
    have hn2' : -4 ≤ n 2 := by linarith [neg_abs_le (n 2)]
    have e : qpt c p p' X Y Z t 2 =
        c 2 + (X t * (p 2 - c 2) + Y t * (p' 2 - c 2) + Z t * (gg * n 2)) := by
      simp only [qpt, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hn, ha1, ha2]
    rw [e]
    have h1 : 0 ≤ (1 - X t - Y t) * (1 + c 2 - 1 / 9) :=
      mul_nonneg (by linarith [hXY t]) (by linarith)
    have h2 : 0 ≤ X t * (1 + p 2 - 1 / 9) := mul_nonneg (hX t) (by linarith)
    have h3 : 0 ≤ Y t * (1 + p' 2 - 1 / 9) := mul_nonneg (hY t) (by linarith)
    have h4 : 0 ≤ Z t * gg * (n 2 + 4) := mul_nonneg (mul_nonneg (hZ0 t) hg0.le) (by linarith)
    have h5 : Z t * gg ≤ gg := by nlinarith [hZ1 t]
    nlinarith
  · intro a b d hab
    set w : ℕ → E3 := fun t => u0 + X t • a1 + Y t • a2 with hw
    set e : ℕ → E3 := fun t => (Z t * gg) • n with he
    have hq : ∀ t, qpt c p p' X Y Z t - southPole = w t + e t := by
      intro t
      simp only [qpt, hw, he, hu0, ha1, ha2, hn, mul_smul]
      abel
    have nw : ∀ t, ‖w t‖ ≤ 6 := by
      intro t
      simp only [hw]
      refine (norm_add_le _ _).trans ?_
      have h1 := (norm_add_le u0 (X t • a1))
      rw [norm_smul, Real.norm_eq_abs] at h1
      rw [norm_smul, Real.norm_eq_abs]
      have := mul_le_mul (hXa t) na1 (norm_nonneg _) zero_le_one
      have := mul_le_mul (hYa t) na2 (norm_nonneg _) zero_le_one
      linarith
    have ne : ∀ t, ‖e t‖ ≤ 4 * gg := by
      intro t
      simp only [he]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hZ0 t) hg0.le)]
      have : Z t * gg ≤ gg := by nlinarith [hZ1 t, hZ0 t]
      nlinarith [norm_nonneg n, mul_nonneg (hZ0 t) hg0.le]
    have nv : ∀ t, ‖w t + e t‖ ≤ 7 := by
      intro t
      refine (norm_add_le _ _).trans ?_
      linarith [nw t, ne t]
    rw [hq, hq, hq, det3_tele]
    have hmain : det3 (w a) (w b) (w d) =
        det3 u0 a1 a2 * ((X b - X a) * (Y d - Y a) - (Y b - Y a) * (X d - X a)) := by
      simp only [hw]; exact det3_affine _ _ _ _ _ _ _ _ _
    have hK' : det3 u0 a1 a2 = det3 (c - southPole) (p - c) (p' - c) := rfl
    have t1 := det3_le_of (ne a) (nv b) (nv d)
    have t2 := det3_le_of (nw a) (ne b) (nv d)
    have t3 := det3_le_of (nw a) (nw b) (ne d)
    have hD := hΔ a b d hab
    have hprod : (1 / 2 : ℝ) ^ 200 * (1 / 2) ^ 336 ≤
        det3 u0 a1 a2 * ((X b - X a) * (Y d - Y a) - (Y b - Y a) * (X d - X a)) := by
      rw [hK']
      exact mul_le_mul hK hD (by positivity) ((by positivity : (0 : ℝ) ≤ (1 / 2) ^ 200).trans hK)
    have hnum : (508 : ℝ) * (1 / 2) ^ 1000 < (1 / 2 : ℝ) ^ 200 * (1 / 2) ^ 336 := by
      have e1 : (1 / 2 : ℝ) ^ 200 * (1 / 2) ^ 336 = (1 / 2) ^ 536 := by rw [← pow_add]
      have e2 : (1 / 2 : ℝ) ^ 1000 = (1 / 2) ^ 536 * (1 / 2) ^ 464 := by rw [← pow_add]
      rw [e1, e2]
      have h1 : (1 / 2 : ℝ) ^ 464 ≤ (1 / 2) ^ 10 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
      have h2 : (0 : ℝ) < (1 / 2) ^ 536 := by positivity
      have h3 : (1 / 2 : ℝ) ^ 10 = 1 / 1024 := by norm_num
      have h4 : (1 / 2 : ℝ) ^ 536 * (1 / 2) ^ 464 ≤ (1 / 2) ^ 536 * (1 / 1024) := by
        rw [← h3]; exact mul_le_mul_of_nonneg_left h1 h2.le
      generalize (1 / 2 : ℝ) ^ 536 = A at h2 h4 ⊢
      generalize (1 / 2 : ℝ) ^ 464 = B at h4 ⊢
      linarith
    rw [hmain]
    have l1 := neg_abs_le (det3 (e a) (w b + e b) (w d + e d))
    have l2 := neg_abs_le (det3 (w a) (e b) (w d + e d))
    have l3 := neg_abs_le (det3 (w a) (w b) (e d))
    nlinarith

/-! ## Cones at the south pole and convex combinations of projections -/

theorem cone_of_tri {a b c w : E3} (ha : 0 < 1 + a 2) (hb : 0 < 1 + b 2) (hc : 0 < 1 + c 2)
    (hw2 : w 2 = 0) {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hs : α + β + γ = 1)
    (h0 : w 0 = α * proj a 0 + β * proj b 0 + γ * proj c 0)
    (h1 : w 1 = α * proj a 1 + β * proj b 1 + γ * proj c 1) :
    Cone3 (a - southPole) (b - southPole) (c - southPole) (w - southPole) := by
  refine ⟨α / (1 + a 2), β / (1 + b 2), γ / (1 + c 2), by positivity, by positivity,
    by positivity, ?_⟩
  apply E3_ext
  · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sp0]
    rw [h0, proj0, proj0, proj0]; ring
  · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sp1]
    rw [h1, proj1, proj1, proj1]; ring
  · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sp2, hw2]
    have ea : α / (1 + a 2) * (a 2 - -1) = α := by
      rw [div_mul_eq_mul_div, div_eq_iff ha.ne']; ring
    have eb : β / (1 + b 2) * (b 2 - -1) = β := by
      rw [div_mul_eq_mul_div, div_eq_iff hb.ne']; ring
    have ec : γ / (1 + c 2) * (c 2 - -1) = γ := by
      rw [div_mul_eq_mul_div, div_eq_iff hc.ne']; ring
    rw [ea, eb, ec]; linarith

theorem tri_of_cone {a b c w : E3} (ha : 0 < 1 + a 2) (hb : 0 < 1 + b 2) (hc : 0 < 1 + c 2)
    (hw2 : w 2 = 0) (h : Cone3 (a - southPole) (b - southPole) (c - southPole) (w - southPole)) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      w = α • proj a + β • proj b + γ • proj c := by
  obtain ⟨x, y, z, hx, hy, hz, hW⟩ := h
  have e0 := congrArg (fun v : E3 => v 0) hW
  have e1 := congrArg (fun v : E3 => v 1) hW
  have e2 := congrArg (fun v : E3 => v 2) hW
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sp0, sp1, sp2,
    hw2] at e0 e1 e2
  refine ⟨x * (1 + a 2), y * (1 + b 2), z * (1 + c 2), by positivity, by positivity,
    by positivity, by linear_combination (-1 : ℝ) * e2, ?_⟩
  apply E3_ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, proj0]
    have ka : x * (1 + a 2) * (a 0 / (1 + a 2)) = x * a 0 := by field_simp
    have kb : y * (1 + b 2) * (b 0 / (1 + b 2)) = y * b 0 := by field_simp
    have kc : z * (1 + c 2) * (c 0 / (1 + c 2)) = z * c 0 := by field_simp
    rw [ka, kb, kc]; linarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, proj1]
    have ka : x * (1 + a 2) * (a 1 / (1 + a 2)) = x * a 1 := by field_simp
    have kb : y * (1 + b 2) * (b 1 / (1 + b 2)) = y * b 1 := by field_simp
    have kc : z * (1 + c 2) * (c 1 / (1 + c 2)) = z * c 1 := by field_simp
    rw [ka, kb, kc]; linarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, proj2', hw2]; ring

theorem mu_of_bary [DecidableEq E3] (a b c w : E3) {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hs : α + β + γ = 1) (hw : w = α • proj a + β • proj b + γ • proj c) :
    ∃ μ : E3 → ℝ, (∀ p ∈ ({a, b, c} : Finset E3), 0 ≤ μ p) ∧
      ∑ p ∈ ({a, b, c} : Finset E3), μ p = 1 ∧
      ∑ p ∈ ({a, b, c} : Finset E3), μ p • proj p = w := by
  refine ⟨fun p => (if p = a then α else 0) + (if p = b then β else 0) +
    (if p = c then γ else 0), ?_, ?_, ?_⟩
  · intro p _
    have h1 : 0 ≤ (if p = a then α else 0) := by split_ifs <;> linarith
    have h2 : 0 ≤ (if p = b then β else 0) := by split_ifs <;> linarith
    have h3 : 0 ≤ (if p = c then γ else 0) := by split_ifs <;> linarith
    simp only
    linarith
  · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true, ite_true]
    exact hs
  · simp only [add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ite_true]
    exact hw.symm

/-- The coarse determinant through the projections. -/
theorem det3_pole (a b c : E3) (ha : 1 + a 2 ≠ 0) (hb : 1 + b 2 ≠ 0) (hc : 1 + c 2 ≠ 0) :
    det3 (a - southPole) (b - a) (c - a) = (1 + a 2) * (1 + b 2) * (1 + c 2) *
      or2 (proj a 0) (proj a 1) (proj b 0) (proj b 1) (proj c 0) (proj c 1) := by
  simp only [det3_eq, PiLp.sub_apply, sp0, sp1, sp2, proj0, proj1, or2]
  field_simp
  ring

end AxCover
end AllAxes
end FlatDurer
