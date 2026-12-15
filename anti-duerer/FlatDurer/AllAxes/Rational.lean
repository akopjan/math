module

public import FlatDurer.AllAxes.PointInj

public section

/-!
# AllAxes: the polyhedron for every axis has rational coordinates

Every point of `axSolid` is built from the dyadic constants `hh`, `dd`, `gg`, the rational template
rows and inverse stereographic projection of rational points, using only field operations.
-/

namespace FlatDurer
namespace AllAxes

/-- A real number is rational. -/
def IsRat (x : ℝ) : Prop := ∃ q : ℚ, x = (q : ℝ)

theorem isRat_rat (q : ℚ) : IsRat (q : ℝ) := ⟨q, rfl⟩

theorem isRat_of_eq {x y : ℝ} (h : x = y) (hy : IsRat y) : IsRat x := h ▸ hy

theorem isRat_int (n : ℤ) : IsRat (n : ℝ) := ⟨n, by push_cast; rfl⟩

theorem isRat_nat (n : ℕ) : IsRat (n : ℝ) := ⟨n, by push_cast; rfl⟩

theorem IsRat.add {x y : ℝ} (hx : IsRat x) (hy : IsRat y) : IsRat (x + y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, by push_cast; rfl⟩

theorem IsRat.sub {x y : ℝ} (hx : IsRat x) (hy : IsRat y) : IsRat (x - y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a - b, by push_cast; rfl⟩

theorem IsRat.mul {x y : ℝ} (hx : IsRat x) (hy : IsRat y) : IsRat (x * y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a * b, by push_cast; rfl⟩

theorem IsRat.div {x y : ℝ} (hx : IsRat x) (hy : IsRat y) : IsRat (x / y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a / b, by push_cast; rfl⟩

theorem IsRat.neg {x : ℝ} (hx : IsRat x) : IsRat (-x) := by
  obtain ⟨a, rfl⟩ := hx; exact ⟨-a, by push_cast; rfl⟩

theorem IsRat.pow {x : ℝ} (hx : IsRat x) (n : ℕ) : IsRat (x ^ n) := by
  obtain ⟨a, rfl⟩ := hx; exact ⟨a ^ n, by push_cast; rfl⟩

theorem isRat_zero : IsRat 0 := ⟨0, by simp⟩

theorem isRat_one : IsRat 1 := ⟨1, by simp⟩

theorem isRat_two : IsRat 2 := ⟨2, by norm_num⟩

theorem isRat_half : IsRat (1 / 2) := ⟨1 / 2, by norm_num⟩

theorem isRat_three : IsRat 3 := ⟨3, by norm_num⟩

theorem isRat_hh : IsRat hh := by unfold hh; exact isRat_half.pow 90

theorem isRat_dd : IsRat dd := by unfold dd; exact isRat_hh.pow 3

theorem isRat_gg : IsRat gg := by unfold gg; exact isRat_half.pow 70000

/-- A point of `E3` with rational coordinates. -/
def RVec (p : E3) : Prop := ∀ i : Fin 3, IsRat (p i)

theorem rvec_mk {a b c : ℝ} (ha : IsRat a) (hb : IsRat b) (hc : IsRat c) :
    RVec (!₂[a, b, c] : E3) := by
  intro i
  fin_cases i
  · simpa using ha
  · simpa using hb
  · simpa using hc

theorem RVec.add {p q : E3} (hp : RVec p) (hq : RVec q) : RVec (p + q) := fun i => by
  rw [PiLp.add_apply]; exact (hp i).add (hq i)

theorem RVec.sub {p q : E3} (hp : RVec p) (hq : RVec q) : RVec (p - q) := fun i => by
  rw [PiLp.sub_apply]; exact (hp i).sub (hq i)

theorem RVec.smul {r : ℝ} {p : E3} (hr : IsRat r) (hp : RVec p) : RVec (r • p) := fun i => by
  rw [PiLp.smul_apply, smul_eq_mul]; exact hr.mul (hp i)

theorem rvec_sig {x y : ℝ} (hx : IsRat x) (hy : IsRat y) : RVec (sig x y) := by
  unfold sig
  have hd : IsRat (1 + x ^ 2 + y ^ 2) := (isRat_one.add (hx.pow 2)).add (hy.pow 2)
  exact rvec_mk ((isRat_two.mul hx).div hd) ((isRat_two.mul hy).div hd)
    (((isRat_one.sub (hx.pow 2)).sub (hy.pow 2)).div hd)

theorem rvec_latPt (i j : ℤ) : RVec (latPt i j) := by
  unfold latPt
  exact rvec_sig (isRat_hh.mul (isRat_int i)) (isRat_hh.mul (isRat_int j))

theorem rvec_cenPt (i j : ℤ) : RVec (cenPt i j) := by
  unfold cenPt
  exact RVec.smul (isRat_one.sub isRat_dd)
    (rvec_sig (isRat_hh.mul ((isRat_int i).add isRat_half))
      (isRat_hh.mul ((isRat_int j).add isRat_half)))

theorem rvec_southPole : RVec southPole := by
  unfold southPole
  exact rvec_mk isRat_zero isRat_zero isRat_one.neg

theorem rvec_crossE {a b : E3} (ha : RVec a) (hb : RVec b) : RVec (crossE a b) := by
  unfold crossE
  exact rvec_mk (((ha 1).mul (hb 2)).sub ((ha 2).mul (hb 1)))
    (((ha 2).mul (hb 0)).sub ((ha 0).mul (hb 2))) (((ha 0).mul (hb 1)).sub ((ha 1).mul (hb 0)))

theorem colMap_apply (a b c y : E3) : colMap a b c y = y 0 • a + y 1 • b + y 2 • c := rfl

theorem rvec_colMap {a b c y : E3} (ha : RVec a) (hb : RVec b) (hc : RVec c) (hy : RVec y) :
    RVec (colMap a b c y) := by
  rw [colMap_apply]
  exact ((RVec.smul (hy 0) ha).add (RVec.smul (hy 1) hb)).add (RVec.smul (hy 2) hc)

theorem rvec_tVec (t : ℕ) : RVec (tVec t) := by
  unfold tVec
  exact rvec_mk (isRat_rat _) (isRat_rat _) (isRat_rat _)

theorem rvec_cellPoint (x : CellIdx) (t : ℕ) : RVec (cellPoint x t) := by
  have h1 : RVec (cellA1 x) := by unfold cellA1; exact (rvec_latPt _ _).sub (rvec_cenPt _ _)
  have h2 : RVec (cellA2 x) := by unfold cellA2; exact (rvec_latPt _ _).sub (rvec_cenPt _ _)
  unfold cellPoint cellPt cellL
  exact (rvec_cenPt _ _).add (rvec_colMap h1 h2 (RVec.smul isRat_gg (rvec_crossE h1 h2)) (rvec_tVec t))

/-- Every vertex of the polyhedron for every axis has rational coordinates. -/
theorem axSolid_rational : ∀ p ∈ axSolid, ∀ i : Fin 3, ∃ q : ℚ, p i = (q : ℝ) := by
  intro p hp
  rw [PtInj.mem_axSolid] at hp
  rcases hp with hs | ⟨x, -, t, -, rfl⟩
  · rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact rvec_southPole
    · exact rvec_sig isRat_three isRat_zero
    · exact rvec_sig isRat_zero isRat_three
    · exact rvec_sig isRat_three.neg isRat_zero
    · exact rvec_sig isRat_zero isRat_three.neg
  · exact rvec_cellPoint x t

end AllAxes
end FlatDurer
