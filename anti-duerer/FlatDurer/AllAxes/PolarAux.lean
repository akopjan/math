module

public import FlatDurer.AllAxes.ConstructionDefs

public section

/-!
# AllAxes: explicit data of the eight polar faces

`polarFace i = {southPole, sig (pX1 i) (pY1 i), sig (pX2 i) (pY2 i)}` and
`polarNrm i = lineNrm (pA i) (pB i) 6`, with rational data.
-/

namespace FlatDurer
namespace AllAxes

@[expose] def pA (i : Fin 8) : ℚ := ![2, 1, -1, -2, -2, -1, 1, 2] i
@[expose] def pB (i : Fin 8) : ℚ := ![1, 2, 2, 1, -1, -2, -2, -1] i
@[expose] def pX1 (i : Fin 8) : ℚ := ![3, 2, 0, -2, -3, -2, 0, 2] i
@[expose] def pY1 (i : Fin 8) : ℚ := ![0, 2, 3, 2, 0, -2, -3, -2] i
@[expose] def pX2 (i : Fin 8) : ℚ := ![2, 0, -2, -3, -2, 0, 2, 3] i
@[expose] def pY2 (i : Fin 8) : ℚ := ![2, 3, 2, 0, -2, -3, -2, 0] i

theorem NN_pos : (0 : ℤ) < NN := by unfold NN; norm_num

theorem latPt_pp : latPt NN NN = sig 2 2 := by
  rw [latPt_corner NN NN (Or.inl rfl) (Or.inl rfl)]; simp
theorem latPt_mp : latPt (-NN) NN = sig (-2) 2 := by
  have h : -NN ≠ NN := by have := NN_pos; omega
  rw [latPt_corner (-NN) NN (Or.inr rfl) (Or.inl rfl)]; simp [h]
theorem latPt_mm : latPt (-NN) (-NN) = sig (-2) (-2) := by
  have h : -NN ≠ NN := by have := NN_pos; omega
  rw [latPt_corner (-NN) (-NN) (Or.inr rfl) (Or.inr rfl)]; simp [h]
theorem latPt_pm : latPt NN (-NN) = sig 2 (-2) := by
  have h : -NN ≠ NN := by have := NN_pos; omega
  rw [latPt_corner NN (-NN) (Or.inl rfl) (Or.inr rfl)]; simp [h]

theorem polarFace_eq (i : Fin 8) :
    polarFace i = {southPole, sig (pX1 i) (pY1 i), sig (pX2 i) (pY2 i)} := by
  fin_cases i <;>
    simp only [polarFace, pX1, pY1, pX2, pY2, latPt_pp, latPt_mp, latPt_mm, latPt_pm, apexE, apexN,
      apexW, apexS, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Rat.cast_ofNat,
      Rat.cast_zero, Rat.cast_neg]

theorem polarNrm_eq (i : Fin 8) : polarNrm i = lineNrm (pA i) (pB i) 6 := by
  fin_cases i <;>
    simp only [polarNrm, pA, pB, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      Rat.cast_ofNat, Rat.cast_neg, Rat.cast_one]

/-- The value of the polar functional at `sig x y`. -/
theorem polar_sig (i : Fin 8) (x y : ℝ) :
    inner ℝ (polarNrm i) (sig x y) - 6 =
      2 * ((pA i : ℝ) * x + (pB i : ℝ) * y - 6) / (1 + x ^ 2 + y ^ 2) := by
  rw [polarNrm_eq, line_sig]

theorem polar_pole (i : Fin 8) : inner ℝ (polarNrm i) southPole = 6 := by
  have := line_pole (pA i) (pB i) 6
  rw [polarNrm_eq]; linarith

theorem polar_sig_eq_iff (i : Fin 8) (x y : ℝ) :
    inner ℝ (polarNrm i) (sig x y) = 6 ↔ (pA i : ℝ) * x + (pB i : ℝ) * y = 6 := by
  have h := polar_sig i x y
  have hp := one_add_sq_pos x y
  constructor
  · intro e
    rw [e, sub_self] at h
    have : 2 * ((pA i : ℝ) * x + (pB i : ℝ) * y - 6) = 0 := by
      have := (div_eq_zero_iff.1 h.symm).resolve_right hp.ne'
      exact this
    linarith
  · intro e
    have : inner ℝ (polarNrm i) (sig x y) - 6 = 0 := by rw [h, e]; simp
    linarith

/-- The data: face `i` lies on line `i`; every other face has a point off line `i`. -/
theorem polar_data :
    (∀ i : Fin 8, pA i * pX1 i + pB i * pY1 i = 6 ∧ pA i * pX2 i + pB i * pY2 i = 6) ∧
    (∀ i j : Fin 8, i ≠ j → pA i * pX1 j + pB i * pY1 j ≠ 6 ∨ pA i * pX2 j + pB i * pY2 j ≠ 6) := by
  decide +kernel

theorem polar_on (i : Fin 8) : ∀ p ∈ polarFace i, inner ℝ (polarNrm i) p = 6 := by
  intro p hp
  rw [polarFace_eq] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  obtain ⟨h1, h2⟩ := polar_data.1 i
  rcases hp with rfl | rfl | rfl
  · exact polar_pole i
  · rw [polar_sig_eq_iff]; exact_mod_cast h1
  · rw [polar_sig_eq_iff]; exact_mod_cast h2

end AllAxes
end FlatDurer
