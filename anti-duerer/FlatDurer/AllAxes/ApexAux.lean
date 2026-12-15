module

public import FlatDurer.AllAxes.GeoAux

public section

/-!
# AllAxes: the circles of the apex faces

Side `d` (0 = E, 1 = N, 2 = W, 3 = S) is rotated to side E by `rotR d`.  In local coordinates the
face with local parameter `jl` lies on the circle with centre `(2 + κ, ȳ)`, `ȳ = hh (jl + ½)`,
`κ = (1 + ȳ² - hh²/4)/2`, squared radius `κ² + hh²/4`, through `(3, 0)` and `(2, ȳ ± hh/2)`.
-/

namespace FlatDurer
namespace AllAxes

@[expose] def rotR (d : Fin 4) (q : ℝ × ℝ) : ℝ × ℝ :=
  match d with
  | 0 => q
  | 1 => (q.2, -q.1)
  | 2 => (-q.1, -q.2)
  | 3 => (-q.2, q.1)

@[expose] def rotI (d : Fin 4) (q : ℝ × ℝ) : ℝ × ℝ :=
  match d with
  | 0 => q
  | 1 => (-q.2, q.1)
  | 2 => (-q.1, -q.2)
  | 3 => (q.2, -q.1)

/-- Lattice indices in local coordinates. -/
@[expose] def rotZ (d : Fin 4) (q : ℤ × ℤ) : ℤ × ℤ :=
  match d with
  | 0 => q
  | 1 => (q.2, -q.1)
  | 2 => (-q.1, -q.2)
  | 3 => (-q.2, q.1)

/-- Square indices in local coordinates. -/
@[expose] def rotC (d : Fin 4) (q : ℤ × ℤ) : ℤ × ℤ :=
  match d with
  | 0 => q
  | 1 => (q.2, -q.1 - 1)
  | 2 => (-q.1 - 1, -q.2 - 1)
  | 3 => (-q.2 - 1, q.1)

/-- Local parameter of the apex face `j` of side `d`. -/
@[expose] def jloc (d : Fin 4) (j : ℤ) : ℤ :=
  match d with
  | 0 => j
  | 1 => -j - 1
  | 2 => -j - 1
  | 3 => j

@[expose] noncomputable def ybar (d : Fin 4) (j : ℤ) : ℝ := hh * ((jloc d j : ℝ) + 1 / 2)
@[expose] noncomputable def kap (d : Fin 4) (j : ℤ) : ℝ := (1 + ybar d j ^ 2 - hh ^ 2 / 4) / 2
@[expose] noncomputable def rhoA (d : Fin 4) (j : ℤ) : ℝ := kap d j ^ 2 + hh ^ 2 / 4
@[expose] noncomputable def cenA (d : Fin 4) (j : ℤ) : ℝ × ℝ := rotI d (2 + kap d j, ybar d j)

/-- Normal and offset of the apex face. -/
@[expose] noncomputable def apexNrm (d : Fin 4) (j : ℤ) : E3 :=
  circNrm (cenA d j).1 (cenA d j).2 (rhoA d j)
@[expose] noncomputable def apexOff (d : Fin 4) (j : ℤ) : ℝ :=
  circOff (cenA d j).1 (cenA d j).2 (rhoA d j)

/-- Local power. -/
@[expose] noncomputable def lpw (d : Fin 4) (j : ℤ) (q : ℝ × ℝ) : ℝ :=
  (q.1 - (2 + kap d j)) ^ 2 + (q.2 - ybar d j) ^ 2 - rhoA d j

/-- The apex face `j` of side `d`. -/
@[expose] noncomputable def apexFace (d : Fin 4) (j : ℤ) : Finset E3 :=
  match d with
  | 0 => {apexE, latPt NN j, latPt NN (j + 1)}
  | 1 => {apexN, latPt j NN, latPt (j + 1) NN}
  | 2 => {apexW, latPt (-NN) j, latPt (-NN) (j + 1)}
  | 3 => {apexS, latPt j (-NN), latPt (j + 1) (-NN)}

theorem cpow_rot (d : Fin 4) (j : ℤ) (x y : ℝ) :
    cpow (cenA d j).1 (cenA d j).2 (rhoA d j) x y = lpw d j (rotR d (x, y)) := by
  fin_cases d <;> simp [cenA, rotI, rotR, cpow, lpw] <;> ring

theorem apex_sig (d : Fin 4) (j : ℤ) (x y : ℝ) :
    inner ℝ (apexNrm d j) (sig x y) - apexOff d j = -lpw d j (rotR d (x, y)) / (1 + x ^ 2 + y ^ 2) := by
  rw [apexNrm, apexOff, circ_sig, cpow_rot]

theorem rotR_lat (d : Fin 4) (a b : ℤ) :
    rotR d (hh * a, hh * b) = (hh * (rotZ d (a, b)).1, hh * (rotZ d (a, b)).2) := by
  fin_cases d <;> simp [rotR, rotZ]

theorem rotR_cen (d : Fin 4) (a b : ℤ) :
    rotR d (hh * (a + 1 / 2), hh * (b + 1 / 2)) =
      (hh * ((rotC d (a, b)).1 + 1 / 2), hh * ((rotC d (a, b)).2 + 1 / 2)) := by
  fin_cases d <;> refine Prod.ext ?_ ?_ <;> simp [rotR, rotC] <;> ring

theorem rotZ_range (d : Fin 4) {a b : ℤ} (ha0 : -NN ≤ a) (ha1 : a ≤ NN) (hb0 : -NN ≤ b) (hb1 : b ≤ NN) :
    (-NN ≤ (rotZ d (a, b)).1 ∧ (rotZ d (a, b)).1 ≤ NN) ∧ (-NN ≤ (rotZ d (a, b)).2 ∧ (rotZ d (a, b)).2 ≤ NN) := by
  fin_cases d <;> simp [rotZ] <;> omega

theorem rotC_range (d : Fin 4) {a b : ℤ} (ha0 : -NN ≤ a) (ha1 : a < NN) (hb0 : -NN ≤ b) (hb1 : b < NN) :
    (-NN ≤ (rotC d (a, b)).1 ∧ (rotC d (a, b)).1 < NN) ∧ (-NN ≤ (rotC d (a, b)).2 ∧ (rotC d (a, b)).2 < NN) := by
  fin_cases d <;> simp [rotC] <;> omega

theorem jloc_range (d : Fin 4) {j : ℤ} (h0 : -NN ≤ j) (h1 : j < NN) : -NN ≤ jloc d j ∧ jloc d j < NN := by
  fin_cases d <;> simp [jloc] <;> omega

theorem hh_le : hh ≤ 1 / 8 := by
  unfold hh
  calc (1 / 2 : ℝ) ^ 90 ≤ (1 / 2) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
    _ = 1 / 8 := by norm_num

/-- Bounds on the circle parameters. -/
theorem param_bounds (d : Fin 4) {j : ℤ} (h0 : -NN ≤ j) (h1 : j < NN) :
    ybar d j ^ 2 ≤ 4 ∧ 3 / 8 ≤ kap d j ∧ kap d j ≤ 3 := by
  obtain ⟨l0, l1⟩ := jloc_range d h0 h1
  have l0' : -(NN : ℝ) ≤ jloc d j := by exact_mod_cast l0
  have l1' : (jloc d j : ℝ) + 1 ≤ NN := by exact_mod_cast l1
  have hN := hh_NN
  have hp := hh_pos
  have hl := hh_le
  have hy0 : -2 ≤ ybar d j := by
    unfold ybar; nlinarith
  have hy1 : ybar d j ≤ 2 := by
    unfold ybar; nlinarith
  have hy : ybar d j ^ 2 ≤ 4 := by nlinarith
  refine ⟨hy, ?_, ?_⟩
  · unfold kap; nlinarith [sq_nonneg (ybar d j)]
  · unfold kap; nlinarith [sq_nonneg hh]

/-- `lpw` in expanded form. -/
theorem lpw_eq (d : Fin 4) (j : ℤ) (u v : ℝ) :
    lpw d j (u, v) = (2 - u) ^ 2 + 2 * kap d j * (2 - u) + (v - ybar d j) ^ 2 - hh ^ 2 / 4 := by
  simp only [lpw, rhoA]; ring

/-- Local lattice points: nonnegative power, zero exactly at the two face points. -/
theorem lpw_lat (d : Fin 4) {j : ℤ} (h0 : -NN ≤ j) (h1 : j < NN) {a b : ℤ} (ha0 : -NN ≤ a)
    (ha1 : a ≤ NN) :
    0 ≤ lpw d j (hh * a, hh * b) ∧
      (lpw d j (hh * a, hh * b) = 0 → a = NN ∧ (b = jloc d j ∨ b = jloc d j + 1)) := by
  obtain ⟨-, hk, -⟩ := param_bounds d h0 h1
  have hp := hh_pos
  have hl := hh_le
  have hN := hh_NN
  rw [lpw_eq]
  rcases (show a = NN ∨ a ≤ NN - 1 by omega) with rfl | ha
  · have e : (2 : ℝ) - hh * NN = 0 := by linarith
    have e2 : (2 - hh * NN) ^ 2 + 2 * kap d j * (2 - hh * NN) + (hh * b - ybar d j) ^ 2 - hh ^ 2 / 4 =
        hh ^ 2 * (((b - jloc d j : ℤ) : ℝ) * (((b - jloc d j : ℤ) : ℝ) - 1)) := by
      rw [e]; simp only [ybar]; push_cast; ring
    rw [e2]
    have hk : 0 ≤ (b - jloc d j) * ((b - jloc d j) - 1) := by
      rcases (show b - jloc d j ≤ 0 ∨ 1 ≤ b - jloc d j by omega) with h | h <;> nlinarith
    have hk' : (0 : ℝ) ≤ ((b - jloc d j : ℤ) : ℝ) * (((b - jloc d j : ℤ) : ℝ) - 1) := by
      exact_mod_cast hk
    refine ⟨by nlinarith, fun hz => ⟨rfl, ?_⟩⟩
    have : ((b - jloc d j : ℤ) : ℝ) * (((b - jloc d j : ℤ) : ℝ) - 1) = 0 := by
      have : hh ^ 2 * (((b - jloc d j : ℤ) : ℝ) * (((b - jloc d j : ℤ) : ℝ) - 1)) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (by positivity)
      · exact h
    have hz' : (b - jloc d j) * ((b - jloc d j) - 1) = 0 := by exact_mod_cast this
    rcases mul_eq_zero.1 hz' with h | h
    · left; omega
    · right; omega
  · have ha' : (a : ℝ) ≤ NN - 1 := by exact_mod_cast ha
    have hu : hh ≤ 2 - hh * a := by nlinarith
    have : 0 < (2 - hh * a) ^ 2 + 2 * kap d j * (2 - hh * a) + (hh * b - ybar d j) ^ 2 - hh ^ 2 / 4 := by
      nlinarith [sq_nonneg (hh * b - ybar d j), sq_nonneg (2 - hh * a)]
    exact ⟨this.le, fun hz => absurd hz this.ne'⟩

/-- Local centres: positive power. -/
theorem lpw_cen (d : Fin 4) {j : ℤ} (h0 : -NN ≤ j) (h1 : j < NN) {a b : ℤ} (ha1 : a < NN) :
    0 < lpw d j (hh * (a + 1 / 2), hh * (b + 1 / 2)) := by
  obtain ⟨-, hk, -⟩ := param_bounds d h0 h1
  have hp := hh_pos
  have hl := hh_le
  have hN := hh_NN
  have ha' : (a : ℝ) + 1 ≤ NN := by exact_mod_cast ha1
  rw [lpw_eq]
  have hu : hh / 2 ≤ 2 - hh * (a + 1 / 2) := by nlinarith
  nlinarith [sq_nonneg (hh * (b + 1 / 2) - ybar d j), sq_nonneg (2 - hh * (a + 1 / 2))]

/-- Apexes in local coordinates. -/
theorem lpw_apex (d : Fin 4) {j : ℤ} (h0 : -NN ≤ j) (h1 : j < NN) :
    lpw d j (3, 0) = 0 ∧ 0 < lpw d j (0, 3) ∧ 0 < lpw d j (-3, 0) ∧ 0 < lpw d j (0, -3) := by
  obtain ⟨hy, hk, hk3⟩ := param_bounds d h0 h1
  have hl := hh_le
  have hp := hh_pos
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [lpw_eq]
  · simp only [kap]; ring
  · nlinarith [sq_nonneg (3 - ybar d j)]
  · nlinarith [sq_nonneg (ybar d j)]
  · nlinarith [sq_nonneg (-3 - ybar d j)]

end AllAxes
end FlatDurer
