module

public import FlatDurer.Blueprint
public import Mathlib.Analysis.Complex.Basic

public section

/-!
# Analysis: planar foundations

Planar geometry in `ℂ`: the edge determinant `cdet`, the dot product `cdot`, strict insideness of
a point in a triangle (`InsideTri`), its consequence for interiors of convex hulls in `E2`, its
invariance under plane isometries, the two elementary overlap criteria (`sameSide_overlap`,
`nearHinge_inside`), and the congruence of triangles with equal side lengths by a direct motion
(`direct_congr`).
-/

namespace FlatDurer
namespace Analysis

open Complex

/-- Edge determinant: `Im (conj a * b)`. -/
@[expose] def cdet (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

/-- Dot product: `Re (conj a * b)`. -/
@[expose] def cdot (a b : ℂ) : ℝ := a.re * b.re + a.im * b.im

theorem cdet_eq_im (a b : ℂ) : cdet a b = ((starRingEnd ℂ) a * b).im := by
  simp [cdet, mul_im]; ring

theorem cdot_eq_re (a b : ℂ) : cdot a b = ((starRingEnd ℂ) a * b).re := by
  simp [cdot, mul_re]

theorem abs_cdet_le (a b : ℂ) : |cdet a b| ≤ ‖a‖ * ‖b‖ := by
  rw [cdet_eq_im]
  calc |((starRingEnd ℂ) a * b).im| ≤ ‖(starRingEnd ℂ) a * b‖ := Complex.abs_im_le_norm _
    _ = ‖a‖ * ‖b‖ := by rw [norm_mul, Complex.norm_conj]

theorem abs_cdot_le (a b : ℂ) : |cdot a b| ≤ ‖a‖ * ‖b‖ := by
  rw [cdot_eq_re]
  calc |((starRingEnd ℂ) a * b).re| ≤ ‖(starRingEnd ℂ) a * b‖ := Complex.abs_re_le_norm _
    _ = ‖a‖ * ‖b‖ := by rw [norm_mul, Complex.norm_conj]

theorem cdet_add_left (a b c : ℂ) : cdet (a + b) c = cdet a c + cdet b c := by
  simp [cdet]; ring
theorem cdet_add_right (a b c : ℂ) : cdet a (b + c) = cdet a b + cdet a c := by
  simp [cdet]; ring
theorem cdet_sub_left (a b c : ℂ) : cdet (a - b) c = cdet a c - cdet b c := by
  simp [cdet]; ring
theorem cdet_sub_right (a b c : ℂ) : cdet a (b - c) = cdet a b - cdet a c := by
  simp [cdet]; ring
theorem cdet_smul_left (r : ℝ) (a b : ℂ) : cdet ((r : ℂ) * a) b = r * cdet a b := by
  simp [cdet]; ring
theorem cdet_smul_right (r : ℝ) (a b : ℂ) : cdet a ((r : ℂ) * b) = r * cdet a b := by
  simp [cdet]; ring
theorem cdet_self (a : ℂ) : cdet a a = 0 := by simp [cdet]; ring
theorem cdet_swap (a b : ℂ) : cdet b a = - cdet a b := by simp [cdet]; ring
theorem cdet_neg_left (a b : ℂ) : cdet (-a) b = - cdet a b := by simp [cdet]; ring
theorem cdet_neg_right (a b : ℂ) : cdet a (-b) = - cdet a b := by simp [cdet]; ring
/-- `cdet a (I b) = cdot a b`. -/
theorem cdet_I_right (a b : ℂ) : cdet a (I * b) = cdot a b := by
  simp only [cdet, cdot, mul_re, mul_im, I_re, I_im]; ring
theorem cdot_comm (a b : ℂ) : cdot a b = cdot b a := by simp [cdot]; ring
theorem cdot_add_right (a b c : ℂ) : cdot a (b + c) = cdot a b + cdot a c := by
  simp [cdot]; ring
theorem cdot_sub_right (a b c : ℂ) : cdot a (b - c) = cdot a b - cdot a c := by
  simp [cdot]; ring
theorem cdot_smul_right (r : ℝ) (a b : ℂ) : cdot a ((r : ℂ) * b) = r * cdot a b := by
  simp [cdot]; ring
theorem cdot_self (a : ℂ) : cdot a a = normSq a := by simp [cdot, normSq_apply]

/-- Rotations scale determinants by `|ρ|²`. -/
theorem cdet_mul_mul (ρ a b : ℂ) : cdet (ρ * a) (ρ * b) = normSq ρ * cdet a b := by
  simp [cdet, normSq_apply]; ring

theorem cdot_mul_mul (ρ a b : ℂ) : cdot (ρ * a) (ρ * b) = normSq ρ * cdot a b := by
  simp [cdot, normSq_apply]; ring

theorem cdet_conj (a b : ℂ) : cdet ((starRingEnd ℂ) a) ((starRingEnd ℂ) b) = - cdet a b := by
  simp [cdet]; ring

/-- Lagrange's identity. -/
theorem lagrange (a b : ℂ) : cdot a b ^ 2 + cdet a b ^ 2 = normSq a * normSq b := by
  simp [cdot, cdet, normSq_apply]; ring

theorem normSq_sub_eq (u e : ℂ) : normSq (u - e) = normSq u - 2 * cdot e u + normSq e := by
  simp [cdot, normSq_apply]; ring

/-- Sum of the three edge determinants of `y` is the determinant of the triangle. -/
theorem cdet_three (a b c y : ℂ) :
    cdet (b - a) (y - a) + cdet (c - b) (y - b) + cdet (a - c) (y - c) = cdet (b - a) (c - a) := by
  simp [cdet]; ring

/-! ## Points strictly inside a triangle -/

/-- `y` is strictly inside the (non-degenerate) triangle `a b c`, in either orientation. -/
@[expose] def InsideTri (a b c y : ℂ) : Prop :=
  (0 < cdet (b - a) (y - a) ∧ 0 < cdet (c - b) (y - b) ∧ 0 < cdet (a - c) (y - c)) ∨
  (cdet (b - a) (y - a) < 0 ∧ cdet (c - b) (y - b) < 0 ∧ cdet (a - c) (y - c) < 0)

theorem insideTri_rotate {a b c y : ℂ} : InsideTri a b c y ↔ InsideTri b c a y := by
  unfold InsideTri; constructor <;> rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> tauto

theorem insideTri_swap {a b c y : ℂ} : InsideTri a b c y ↔ InsideTri a c b y := by
  have e1 : ∀ a b c : ℂ, cdet (c - a) (y - a) = - cdet (a - c) (y - c) := by
    intro a b c; simp [cdet]; ring
  have e2 : ∀ a b c : ℂ, cdet (b - c) (y - c) = - cdet (c - b) (y - b) := by
    intro a b c; simp [cdet]; ring
  have e3 : ∀ a b c : ℂ, cdet (a - b) (y - b) = - cdet (b - a) (y - a) := by
    intro a b c; simp [cdet]; ring
  unfold InsideTri
  rw [e1 a b c, e2 a b c, e3 a b c]
  constructor <;> rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
  · right; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · left; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · right; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · left; refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Invariance under a direct motion `z ↦ ρ z + τ` with `ρ ≠ 0`. -/
theorem insideTri_motion {ρ τ a b c y : ℂ} (hρ : ρ ≠ 0) :
    InsideTri (ρ * a + τ) (ρ * b + τ) (ρ * c + τ) (ρ * y + τ) ↔ InsideTri a b c y := by
  have hp : 0 < normSq ρ := normSq_pos.mpr hρ
  have e : ∀ u v w : ℂ, cdet ((ρ * v + τ) - (ρ * u + τ)) ((ρ * w + τ) - (ρ * u + τ)) =
      normSq ρ * cdet (v - u) (w - u) := by
    intro u v w
    rw [show (ρ * v + τ) - (ρ * u + τ) = ρ * (v - u) by ring,
      show (ρ * w + τ) - (ρ * u + τ) = ρ * (w - u) by ring, cdet_mul_mul]
  have hpos : ∀ x : ℝ, 0 < normSq ρ * x ↔ 0 < x := fun x => mul_pos_iff_of_pos_left hp
  have hneg : ∀ x : ℝ, normSq ρ * x < 0 ↔ x < 0 := fun x => by
    constructor
    · intro h; by_contra h'; have := not_lt.mp h'; nlinarith
    · intro h; nlinarith
  unfold InsideTri
  rw [e a b y, e b c y, e c a y]
  simp only [hpos, hneg]

theorem insideTri_conj {a b c y : ℂ} :
    InsideTri ((starRingEnd ℂ) a) ((starRingEnd ℂ) b) ((starRingEnd ℂ) c) ((starRingEnd ℂ) y) ↔
      InsideTri a b c y := by
  have e : ∀ u v w : ℂ, cdet ((starRingEnd ℂ) v - (starRingEnd ℂ) u)
      ((starRingEnd ℂ) w - (starRingEnd ℂ) u) = - cdet (v - u) (w - u) := by
    intro u v w; rw [← map_sub, ← map_sub, cdet_conj]
  unfold InsideTri
  rw [e a b y, e b c y, e c a y]
  constructor <;> rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
  · right; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · left; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · right; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · left; refine ⟨?_, ?_, ?_⟩ <;> linarith

/-! ## From `InsideTri` to interiors of convex hulls in `E2` -/

/-- Coordinates of a point of the plane as a complex number. -/
@[expose] def toC (v : E2) : ℂ := ⟨v 0, v 1⟩

/-- The point of `E2` with the coordinates of a complex number. -/
@[expose] noncomputable def ofC (z : ℂ) : E2 := !₂[z.re, z.im]

@[simp] theorem toC_ofC (z : ℂ) : toC (ofC z) = z := by
  apply Complex.ext <;> simp [toC, ofC]

theorem dist_eq_norm_toC (v w : E2) : dist v w = ‖toC v - toC w‖ := by
  rw [EuclideanSpace.dist_eq, Complex.norm_def, normSq_apply]
  simp [Fin.sum_univ_two, toC, Real.dist_eq, sq]

theorem interior_of_insideTri_pos {A B C Y : E2}
    (h1 : 0 < cdet (toC B - toC A) (toC Y - toC A)) (h2 : 0 < cdet (toC C - toC B) (toC Y - toC B))
    (h3 : 0 < cdet (toC A - toC C) (toC Y - toC C)) :
    Y ∈ interior (convexHull ℝ ({A, B, C} : Set E2)) := by
  let g1 : E2 → ℝ := fun z => cdet (toC B - toC A) (toC z - toC A)
  let g2 : E2 → ℝ := fun z => cdet (toC C - toC B) (toC z - toC B)
  let g3 : E2 → ℝ := fun z => cdet (toC A - toC C) (toC z - toC C)
  have hc1 : Continuous g1 := by simp only [g1, cdet, toC, sub_re, sub_im]; fun_prop
  have hc2 : Continuous g2 := by simp only [g2, cdet, toC, sub_re, sub_im]; fun_prop
  have hc3 : Continuous g3 := by simp only [g3, cdet, toC, sub_re, sub_im]; fun_prop
  let O : Set E2 := {z | 0 < g1 z} ∩ {z | 0 < g2 z} ∩ {z | 0 < g3 z}
  have hO : IsOpen O :=
    ((isOpen_lt continuous_const hc1).inter (isOpen_lt continuous_const hc2)).inter
      (isOpen_lt continuous_const hc3)
  have hYO : Y ∈ O := ⟨⟨h1, h2⟩, h3⟩
  have hsub : O ⊆ convexHull ℝ ({A, B, C} : Set E2) := by
    rintro z ⟨⟨hz1, hz2⟩, hz3⟩
    have hz1' : 0 < g1 z := hz1
    have hz2' : 0 < g2 z := hz2
    have hz3' : 0 < g3 z := hz3
    set D := g1 z + g2 z + g3 z with hD
    have hDpos : 0 < D := by linarith
    have hA : A ∈ convexHull ℝ ({A, B, C} : Set E2) := subset_convexHull ℝ _ (by simp)
    have hB : B ∈ convexHull ℝ ({A, B, C} : Set E2) := subset_convexHull ℝ _ (by simp)
    have hC : C ∈ convexHull ℝ ({A, B, C} : Set E2) := subset_convexHull ℝ _ (by simp)
    have hcvx := convex_convexHull ℝ ({A, B, C} : Set E2)
    have hw : (g3 z / (g3 z + g1 z)) • B + (g1 z / (g3 z + g1 z)) • C ∈
        convexHull ℝ ({A, B, C} : Set E2) :=
      hcvx hB hC (by positivity) (by positivity) (by field_simp)
    have hz : z = (g2 z / D) • A + ((g3 z + g1 z) / D) •
        ((g3 z / (g3 z + g1 z)) • B + (g1 z / (g3 z + g1 z)) • C) := by
      have hne : g3 z + g1 z ≠ 0 := by positivity
      have hD0 : D ≠ 0 := hDpos.ne'
      have e0 : z 0 = (g2 z / D) * A 0 + ((g3 z + g1 z) / D) *
          ((g3 z / (g3 z + g1 z)) * B 0 + (g1 z / (g3 z + g1 z)) * C 0) := by
        field_simp
        simp only [hD, g1, g2, g3, cdet, toC, sub_re, sub_im]
        ring
      have e1 : z 1 = (g2 z / D) * A 1 + ((g3 z + g1 z) / D) *
          ((g3 z / (g3 z + g1 z)) * B 1 + (g1 z / (g3 z + g1 z)) * C 1) := by
        field_simp
        simp only [hD, g1, g2, g3, cdet, toC, sub_re, sub_im]
        ring
      ext i
      fin_cases i
      · simp; linear_combination e0
      · simp; linear_combination e1
    rw [hz]
    exact hcvx hA hw (by positivity) (by positivity) (by field_simp; linarith)
  exact interior_maximal hsub hO hYO

theorem interior_of_insideTri {A B C Y : E2} (h : InsideTri (toC A) (toC B) (toC C) (toC Y)) :
    Y ∈ interior (convexHull ℝ ({A, B, C} : Set E2)) := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact interior_of_insideTri_pos h1 h2 h3
  · have h' : InsideTri (toC A) (toC C) (toC B) (toC Y) := insideTri_swap.mp (Or.inr ⟨h1, h2, h3⟩)
    rcases h' with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
    · have := interior_of_insideTri_pos k1 k2 k3
      rwa [Set.pair_comm C B] at this
    · exfalso
      have := cdet_three (toC A) (toC B) (toC C) (toC Y)
      have := cdet_three (toC A) (toC C) (toC B) (toC Y)
      have e : cdet (toC C - toC A) (toC B - toC A) = - cdet (toC B - toC A) (toC C - toC A) :=
        cdet_swap _ _
      linarith

/-! ## Two elementary overlap criteria -/

/-- Two triangles on the same side of a common edge `a b` have a common interior point. -/
theorem sameSide_overlap {a b c c' : ℂ} (hc : 0 < cdet (b - a) (c - a))
    (hc' : 0 < cdet (b - a) (c' - a)) :
    ∃ y, InsideTri a b c y ∧ InsideTri b a c' y := by
  set D := cdet (b - a) (c - a)
  set D' := cdet (b - a) (c' - a)
  set X := cdet (c - b) (c' - b)
  set X' := cdet (a - c) (c' - c)
  set ε := D / (2 * (D + |X| + |X'|))
  have hden : 0 < D + |X| + |X'| := by positivity
  have hε : 0 < ε := by positivity
  have hε1 : ε * (D + |X| + |X'|) = D / 2 := by
    simp only [ε]; field_simp
  have hε2 : ε < 1 := by
    have : ε * (D + |X| + |X'|) < 1 * (D + |X| + |X'|) := by
      rw [hε1]; nlinarith [abs_nonneg X, abs_nonneg X']
    exact lt_of_mul_lt_mul_right this hden.le
  refine ⟨((1 - ε) / 2 : ℝ) * (a + b) + (ε : ℂ) * c', Or.inl ⟨?_, ?_, ?_⟩, Or.inr ⟨?_, ?_, ?_⟩⟩
  · have : cdet (b - a) (((1 - ε) / 2 : ℝ) * (a + b) + (ε : ℂ) * c' - a) = ε * D' := by
      simp only [D', cdet]; simp; ring
    rw [this]; positivity
  · have : cdet (c - b) (((1 - ε) / 2 : ℝ) * (a + b) + (ε : ℂ) * c' - b) =
        (1 - ε) * D / 2 + ε * X := by
      simp only [D, X, cdet]; simp; ring
    rw [this]
    have := neg_abs_le X
    nlinarith [abs_nonneg X', abs_nonneg X]
  · have : cdet (a - c) (((1 - ε) / 2 : ℝ) * (a + b) + (ε : ℂ) * c' - c) =
        (1 - ε) * D / 2 + ε * X' := by
      simp only [D, X', cdet]; simp; ring
    rw [this]
    have := neg_abs_le X'
    nlinarith [abs_nonneg X', abs_nonneg X]
  · have : cdet (a - b) (((1 - ε) / 2 : ℝ) * (a + b) + (ε : ℂ) * c' - b) = - (ε * D') := by
      simp only [D', cdet]; simp; ring
    rw [this]; have : 0 < ε * D' := by positivity
    linarith
  · have : cdet (c' - a) (((1 - ε) / 2 : ℝ) * (a + b) + (ε : ℂ) * c' - a) =
        - ((1 - ε) * D' / 2) := by
      simp only [D', cdet]; simp; ring
    rw [this]; have : 0 < (1 - ε) * D' / 2 := by
      have : 0 < 1 - ε := by linarith
      positivity
    linarith
  · have : cdet (b - c') (((1 - ε) / 2 : ℝ) * (a + b) + (ε : ℂ) * c' - c') =
        - ((1 - ε) * D' / 2) := by
      simp only [D', cdet]; simp; ring
    rw [this]; have : 0 < (1 - ε) * D' / 2 := by
      have : 0 < 1 - ε := by linarith
      positivity
    linarith

/-- Near-hinge criterion.  Two copies `a b` and `a' b'` of a cut edge, the points `m`, `m'` at the
same parameter `λ` on them, and `y` their midpoint.  If each copy of the point lies strictly on the
inner side of the other tile's copy of the edge, and the remaining edges are far enough, then `y`
is inside the tile `a b c` and the tile `b' a' c'`. -/
theorem nearHinge_inside {a b c a' b' c' : ℂ} (l : ℝ)
    (h1 : 0 < cdet (b - a) ((a' + (l : ℂ) * (b' - a')) - (a + (l : ℂ) * (b - a))))
    (h2 : ‖c - b‖ * ‖(a' + (l : ℂ) * (b' - a')) - (a + (l : ℂ) * (b - a))‖ <
      2 * cdet (c - b) ((a + (l : ℂ) * (b - a)) - b))
    (h3 : ‖a - c‖ * ‖(a' + (l : ℂ) * (b' - a')) - (a + (l : ℂ) * (b - a))‖ <
      2 * cdet (a - c) ((a + (l : ℂ) * (b - a)) - c))
    (h4 : 0 < cdet (a' - b') ((a + (l : ℂ) * (b - a)) - (a' + (l : ℂ) * (b' - a'))))
    (h5 : ‖c' - a'‖ * ‖(a + (l : ℂ) * (b - a)) - (a' + (l : ℂ) * (b' - a'))‖ <
      2 * cdet (c' - a') ((a' + (l : ℂ) * (b' - a')) - a'))
    (h6 : ‖b' - c'‖ * ‖(a + (l : ℂ) * (b - a)) - (a' + (l : ℂ) * (b' - a'))‖ <
      2 * cdet (b' - c') ((a' + (l : ℂ) * (b' - a')) - c')) :
    InsideTri a b c (((a + (l : ℂ) * (b - a)) + (a' + (l : ℂ) * (b' - a'))) / 2) ∧
      InsideTri b' a' c' (((a + (l : ℂ) * (b - a)) + (a' + (l : ℂ) * (b' - a'))) / 2) := by
  set m := a + (l : ℂ) * (b - a)
  set m' := a' + (l : ℂ) * (b' - a')
  have ey : ((m + m') / 2 : ℂ) = m + ((1 / 2 : ℝ) : ℂ) * (m' - m) := by push_cast; ring
  have ey' : ((m + m') / 2 : ℂ) = m' + ((1 / 2 : ℝ) : ℂ) * (m - m') := by push_cast; ring
  have key : ∀ u v w : ℂ, cdet u (v + ((1 / 2 : ℝ) : ℂ) * w) = cdet u v + (1 / 2) * cdet u w := by
    intro u v w; rw [cdet_add_right, cdet_smul_right]
  have hm : cdet (b - a) (m - a) = 0 := by
    simp only [m, cdet]; simp; ring
  have hm' : cdet (a' - b') (m' - b') = 0 := by
    simp only [m', cdet]; simp; ring
  have b1 := abs_cdet_le (c - b) (m' - m)
  have b2 := abs_cdet_le (a - c) (m' - m)
  have b3 := abs_cdet_le (c' - a') (m - m')
  have b4 := abs_cdet_le (b' - c') (m - m')
  refine ⟨Or.inl ⟨?_, ?_, ?_⟩, Or.inl ⟨?_, ?_, ?_⟩⟩
  · rw [ey, show m + ((1 / 2 : ℝ) : ℂ) * (m' - m) - a = (m - a) + ((1 / 2 : ℝ) : ℂ) * (m' - m) by
      ring, key, hm]
    linarith
  · rw [ey, show m + ((1 / 2 : ℝ) : ℂ) * (m' - m) - b = (m - b) + ((1 / 2 : ℝ) : ℂ) * (m' - m) by
      ring, key]
    have := neg_abs_le (cdet (c - b) (m' - m))
    linarith
  · rw [ey, show m + ((1 / 2 : ℝ) : ℂ) * (m' - m) - c = (m - c) + ((1 / 2 : ℝ) : ℂ) * (m' - m) by
      ring, key]
    have := neg_abs_le (cdet (a - c) (m' - m))
    linarith
  · rw [ey', show m' + ((1 / 2 : ℝ) : ℂ) * (m - m') - b' =
      (m' - b') + ((1 / 2 : ℝ) : ℂ) * (m - m') by ring, key, hm']
    linarith
  · rw [ey', show m' + ((1 / 2 : ℝ) : ℂ) * (m - m') - a' =
      (m' - a') + ((1 / 2 : ℝ) : ℂ) * (m - m') by ring, key]
    have := neg_abs_le (cdet (c' - a') (m - m'))
    linarith
  · rw [ey', show m' + ((1 / 2 : ℝ) : ℂ) * (m - m') - c' =
      (m' - c') + ((1 / 2 : ℝ) : ℂ) * (m - m') by ring, key]
    have := neg_abs_le (cdet (b' - c') (m - m'))
    linarith

/-! ## Congruent triangles and direct motions -/

/-- A point is determined by its distances to two distinct points and the side it lies on. -/
theorem apex_unique {e u₁ u₂ : ℂ} (he : e ≠ 0) (h1 : normSq u₁ = normSq u₂)
    (h2 : normSq (u₁ - e) = normSq (u₂ - e)) (h3 : 0 < cdet e u₁) (h4 : 0 < cdet e u₂) :
    u₁ = u₂ := by
  have hd : cdot e u₁ = cdot e u₂ := by
    rw [normSq_sub_eq, normSq_sub_eq, h1] at h2; linarith
  have l1 := lagrange e u₁
  have l2 := lagrange e u₂
  have hc : cdet e u₁ = cdet e u₂ := by
    have : cdet e u₁ ^ 2 = cdet e u₂ ^ 2 := by rw [hd, h1] at l1; linarith
    have := (sq_eq_sq₀ h3.le h4.le).mp this
    exact this
  have hne : 0 < normSq e := normSq_pos.mpr he
  simp only [cdot, cdet] at hd hc
  rw [normSq_apply] at hne
  apply Complex.ext
  · have : (e.re * e.re + e.im * e.im) * (u₁.re - u₂.re) = 0 := by
      linear_combination e.re * hd - e.im * hc
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  · have : (e.re * e.re + e.im * e.im) * (u₁.im - u₂.im) = 0 := by
      linear_combination e.im * hd + e.re * hc
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith

/-- Triangles with the same side lengths and positive orientation differ by a direct motion. -/
theorem direct_congr {a b c a' b' c' : ℂ} (h : 0 < cdet (b - a) (c - a))
    (h' : 0 < cdet (b' - a') (c' - a')) (hab : normSq (b - a) = normSq (b' - a'))
    (hac : normSq (c - a) = normSq (c' - a')) (hbc : normSq (c - b) = normSq (c' - b')) :
    ∃ ρ τ : ℂ, normSq ρ = 1 ∧ a' = ρ * a + τ ∧ b' = ρ * b + τ ∧ c' = ρ * c + τ := by
  have hba : b - a ≠ 0 := by
    intro h0; rw [h0] at h; simp [cdet] at h
  have hba' : normSq (b - a) ≠ 0 := by rwa [Ne, normSq_eq_zero]
  set ρ := (b' - a') / (b - a)
  have hρ : normSq ρ = 1 := by
    simp only [ρ, map_div₀, ← hab]; field_simp
  have hρb : ρ * (b - a) = b' - a' := by simp only [ρ]; field_simp
  refine ⟨ρ, a' - ρ * a, hρ, by ring, by linear_combination -hρb, ?_⟩
  have hu : c' - a' = ρ * (c - a) := by
    apply apex_unique (e := b' - a')
    · intro h0; rw [h0] at h'; simp [cdet] at h'
    · rw [map_mul, hρ, one_mul, hac]
    · rw [show c' - a' - (b' - a') = c' - b' by ring, ← hρb,
        show ρ * (c - a) - ρ * (b - a) = ρ * (c - b) by ring, map_mul, hρ, one_mul, hbc]
    · exact h'
    · rw [← hρb, cdet_mul_mul, hρ, one_mul]; exact h
  linear_combination hu

/-- Two direct motions agreeing at two distinct points are equal. -/
theorem motion_unique {ρ₁ τ₁ ρ₂ τ₂ z₁ z₂ : ℂ} (hz : z₁ ≠ z₂)
    (h1 : ρ₁ * z₁ + τ₁ = ρ₂ * z₁ + τ₂) (h2 : ρ₁ * z₂ + τ₁ = ρ₂ * z₂ + τ₂) :
    ρ₁ = ρ₂ ∧ τ₁ = τ₂ := by
  have : (ρ₁ - ρ₂) * (z₁ - z₂) = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.mp this with h | h
  · have hρ : ρ₁ = ρ₂ := sub_eq_zero.mp h
    refine ⟨hρ, ?_⟩; rw [hρ] at h1; linear_combination h1
  · exact absurd (sub_eq_zero.mp h) hz

end Analysis
end FlatDurer
