module

public import FlatDurer.AllAxes.LemmaP.Surface

public section

/-!
# Lemma P: curvatures of the footprint surface

`Σ_w cdet(G'_R, G'_L) = Σ_w cdet(G'_R − G'_{F₀}, G'_L − G'_{F₀})` (fan permutations), each term
equals `det(A')⁻¹ D_w / (w_{F₀} w_R w_L)` (projective identity) with `D_w ≥ 0` (`convOK_all`), so
`kap z = c₁₁ c₂₂ κ_z (1 ± 150 ‖w‖₁)`.
-/

namespace FlatDurer
namespace AllAxes
namespace Lin

open Analysis Complex

set_option exponentiation.threshold 600

theorem list_sum_add_sub (l : List ℕ) (a b c : ℕ → ℝ) :
    (l.map fun w => a w + (b w - c w)).sum = (l.map a).sum + ((l.map b).sum - (l.map c).sum) := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Translating all gradients of a fan does not change its signed area. -/
theorem fan_translate (Φ : ℕ × ℕ × ℕ → ℂ) (B : ℂ) {z : ℕ} (hz : 3 ≤ z) (hz' : z < 71) :
    ((nbrs z).map fun w => cdet (Φ (leftFace w z)) (Φ (leftFace z w))).sum =
      ((nbrs z).map fun w => cdet (Φ (leftFace w z) - B) (Φ (leftFace z w) - B)).sum := by
  have pt : ∀ w, cdet (Φ (leftFace w z) - B) (Φ (leftFace z w) - B) =
      cdet (Φ (leftFace w z)) (Φ (leftFace z w)) +
        (cdet (Φ (leftFace z w)) B - cdet (Φ (leftFace w z)) B) := by
    intro w; simp only [cdet, sub_re, sub_im]; ring
  rw [List.map_congr_left (fun w _ => pt w), list_sum_add_sub,
    sum_left_eq_sum_right (fun f => cdet (Φ f) B) hz hz']
  ring

theorem kappa_eq {z : ℕ} (hz : 3 ≤ z) (hz' : z < 71) :
    ((kappa z : ℚ) : ℝ) =
      (1 / 2) * ((nbrs z).map fun w => cdet (gC (leftFace w z)) (gC (leftFace z w))).sum := by
  have hk : kappa z = (1 / 2) *
      ((nbrs z).map (fun w => det2 (grad (leftFace w z)) (grad (leftFace z w)))).sum := by
    unfold kappa
    have e : (templateFaces.filter fun f => tmemB z f) = facesAt z := rfl
    rw [e, ← ((fan_perm_left hz hz').map _).sum_eq, List.map_map]
    congr 2
    apply List.map_congr_left
    intro w hw
    simp only [Function.comp_apply]
    rw [succIn_leftFace hz (mem_nbrs.mp hw)]
  rw [hk, Rat.cast_mul, Rat.cast_list_sum, List.map_map]
  push_cast
  congr 2
  apply List.map_congr_left
  intro w _
  simp only [Function.comp_apply, det2, cdet, gC]
  push_cast
  ring

section
variable (C : LinCell)

/-- The projective identity for triangles. -/
theorem LinCell.proj_identity (g0 gR gL : ℂ) {t0 tR tL : ℝ} (h0 : t0 = 1 + cdot C.b g0)
    (hR : tR = 1 + cdot C.b gR) (hL : tL = 1 + cdot C.b gL) (h0' : t0 ≠ 0) (hR' : tR ≠ 0)
    (hL' : tL ≠ 0) :
    cdet (C.Mp gR tR - C.Mp g0 t0) (C.Mp gL tL - C.Mp g0 t0) =
      C.c11 * C.c22 * cdet (gR - g0) (gL - g0) / (t0 * tR * tL) := by
  simp only [cdet, LinCell.Mp, sub_re, sub_im]
  field_simp
  rw [h0, hR, hL]
  simp only [cdot]
  ring

/-- Curvature of the footprint surface (the `Surf.kap` of `LinCell.G`). -/
@[expose] noncomputable def LinCell.kap (z : ℕ) : ℝ :=
  (1 / 2) * ((nbrs z).map fun w => cdet (C.G (leftFace w z)) (C.G (leftFace z w))).sum

theorem LinCell.kap_bounds {z : ℕ} (hz : 3 ≤ z) (hz' : z < 71) :
    C.c11 * C.c22 * ((kappa z : ℚ) : ℝ) * (1 - 150 * C.W) ≤ C.kap z ∧
      C.kap z ≤ C.c11 * C.c22 * ((kappa z : ℚ) : ℝ) * (1 + 150 * C.W) := by
  have hconv := convOK_all hz hz'
  unfold convOK convOKg at hconv
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hconv
  obtain ⟨hF0, hD⟩ := hconv
  set F0 := fanBase z
  set ρ := C.c11 * C.c22
  have hρ : 0 < ρ := mul_pos C.c11_bounds.1 C.c22_bounds.1
  let D : ℕ → ℝ := fun w => cdet (gC (leftFace w z) - gC F0) (gC (leftFace z w) - gC F0)
  let p : ℕ → ℝ := fun w => C.wt F0 * C.wt (leftFace w z) * C.wt (leftFace z w)
  have hmem : ∀ w ∈ nbrs z, leftFace w z ∈ templateFaces ∧ leftFace z w ∈ templateFaces := by
    intro w hw
    have E := edgeFacts_of_interior hz (mem_nbrs.mp hw)
    exact ⟨E.memR, E.memL⟩
  have hk : C.kap z = (1 / 2) * ((nbrs z).map fun w => ρ * D w / p w).sum := by
    unfold LinCell.kap
    rw [fan_translate C.G (C.G F0) hz hz']
    congr 2
    apply List.map_congr_left
    intro w hw
    obtain ⟨m1, m2⟩ := hmem w hw
    exact C.proj_identity (gC F0) (gC (leftFace w z)) (gC (leftFace z w)) rfl rfl rfl
      (by linarith [C.wt_pos hF0]) (by linarith [C.wt_pos m1]) (by linarith [C.wt_pos m2])
  have hκ : ((kappa z : ℚ) : ℝ) = (1 / 2) * ((nbrs z).map D).sum := by
    rw [kappa_eq hz hz', fan_translate gC (gC F0) hz hz']
  have hD0 : ∀ w ∈ nbrs z, 0 ≤ D w := by
    intro w hw
    have h := hD w hw
    have e : D w = ((det2 (sub2 (grad (leftFace w z)) (grad F0))
        (sub2 (grad (leftFace z w)) (grad F0)) : ℚ) : ℝ) := by
      simp only [D, cdet, gC, det2, sub2, sub_re, sub_im]; push_cast; ring
    rw [e]; exact_mod_cast h
  have hβ := C.W25
  have hβ0 : 0 ≤ 25 * C.W := by have := C.W_nonneg; linarith
  have hp : ∀ w ∈ nbrs z, 1 - 150 * C.W ≤ 1 / p w ∧ 1 / p w ≤ 1 + 150 * C.W := by
    intro w hw
    obtain ⟨m1, m2⟩ := hmem w hw
    have := inv3_bounds hβ0 (by linarith) (C.wt_bound hF0) (C.wt_bound m1) (C.wt_bound m2)
    constructor <;> linarith [this.1, this.2]
  have e1 : ∀ w, ρ * D w / p w = (ρ * D w) * (1 / p w) := fun w => by ring
  constructor
  · rw [hk, hκ]
    have := list_sum_le (nbrs z) (fun w => (ρ * (1 - 150 * C.W)) * D w)
      (fun w => ρ * D w / p w) (by
        intro w hw
        rw [e1]
        have := mul_le_mul_of_nonneg_left (hp w hw).1 (mul_nonneg hρ.le (hD0 w hw))
        linarith)
    rw [List.sum_map_mul_left] at this
    nlinarith
  · rw [hk, hκ]
    have := list_sum_le (nbrs z) (fun w => ρ * D w / p w)
      (fun w => (ρ * (1 + 150 * C.W)) * D w) (by
        intro w hw
        rw [e1]
        have := mul_le_mul_of_nonneg_left (hp w hw).2 (mul_nonneg hρ.le (hD0 w hw))
        linarith)
    rw [List.sum_map_mul_left] at this
    nlinarith

end

end Lin
end AllAxes
end FlatDurer
