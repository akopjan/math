module

public import FlatDurer.AllAxes.ConstructionDefs

public section

/-!
# AllAxes: injectivity of the point indexing of `axSolid`, part 1 (interior rows)

Separating functionals: for a line `a ξ₁ + b ξ₂ = c` of the stereographic plane, the affine function
`lf a b c y = a y₀ + b y₁ - c (1 + y₂)` vanishes at the south pole and has, at `y` with `y₂ > -1`, the sign
of `a ξ₁ + b ξ₂ - c` at the stereographic coordinate `ξ` of `y`.  At a cell point it is the barycentric
combination of its values at the three corners up to `64 gg` (`lf_cellPoint`).  Hence an interior row
of the cell `((i, j), k)` lies over the open square `(i, j)` (`int_sL`, `int_sR`, `int_sB`, `int_sT`),
strictly above the tangent plane at the south pole (`int_z`), and on the sides of the two diagonals
of the square determined by `k` (`int_psi0`, `int_psi1`).
-/
namespace FlatDurer
namespace AllAxes
namespace PtInj

theorem hh_pos : 0 < hh := by unfold hh; positivity
theorem hh_small : hh ≤ 1 / 1024 := by unfold hh; norm_num
theorem dd_eq : dd = hh ^ 3 := by unfold dd; rfl
theorem gg_pos : 0 < gg := by unfold gg; positivity
theorem gg_le : gg ≤ hh ^ 4 := by
  unfold gg hh
  rw [← pow_mul]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)

theorem hh_pows : 0 < hh ∧ hh ≤ 1 / 1024 ∧ hh ^ 2 ≤ hh / 1024 ∧ hh ^ 3 ≤ hh ^ 2 / 1024 ∧
    hh ^ 4 ≤ hh ^ 3 / 1024 ∧ 0 < hh ^ 2 ∧ 0 < hh ^ 3 ∧ 0 < hh ^ 4 := by
  have hp := hh_pos
  have hs := hh_small
  refine ⟨hp, hs, ?_, ?_, ?_, by positivity, by positivity, by positivity⟩
  · nlinarith
  · have : 0 < hh ^ 2 := by positivity
    nlinarith
  · have : 0 < hh ^ 3 := by positivity
    nlinarith

theorem dd_pos : 0 < dd := by rw [dd_eq]; exact hh_pows.2.2.2.2.2.2.1
theorem dd_small : dd ≤ hh / 2 ^ 20 := by
  obtain ⟨_, _, h2, h3, _⟩ := hh_pows
  rw [dd_eq]; linarith

theorem NN_pos : (0 : ℤ) < NN := by unfold NN; norm_num

theorem mem_squareIdx {q : ℤ × ℤ} : q ∈ squareIdx ↔ (-NN ≤ q.1 ∧ q.1 < NN) ∧ (-NN ≤ q.2 ∧ q.2 < NN) := by
  unfold squareIdx
  rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]

theorem mem_cellIdx {x : CellIdx} : x ∈ cellIdx ↔ x.1 ∈ squareIdx ∧ x.2 < 4 := by
  unfold cellIdx
  rw [Finset.mem_product, Finset.mem_range]

theorem int_range {i : ℤ} (h1 : -NN ≤ i) (h2 : i < NN) : -2 ≤ hh * i ∧ hh * i + hh ≤ 2 := by
  have e := hh_NN
  have hp := hh_pos
  have a1 : (-(NN : ℝ)) ≤ i := by exact_mod_cast h1
  have a2 : (i : ℝ) + 1 ≤ NN := by exact_mod_cast (show i + 1 ≤ NN by omega)
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left a1 hp.le]
  · nlinarith [mul_le_mul_of_nonneg_left a2 hp.le]

theorem int_range' {i : ℤ} (h1 : -NN ≤ i) (h2 : i ≤ NN) : -2 ≤ hh * i ∧ hh * i ≤ 2 := by
  have e := hh_NN
  have hp := hh_pos
  have a1 : (-(NN : ℝ)) ≤ i := by exact_mod_cast h1
  have a2 : (i : ℝ) ≤ NN := by exact_mod_cast h2
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left a1 hp.le]
  · nlinarith [mul_le_mul_of_nonneg_left a2 hp.le]

/-- Value of the plane through the south pole over the line `a ξ₁ + b ξ₂ = c`. -/
@[expose] noncomputable def lf (a b c : ℝ) (y : E3) : ℝ := a * y 0 + b * y 1 - c * (1 + y 2)

/-- Its linear part. -/
@[expose] noncomputable def lin (a b c : ℝ) (v : E3) : ℝ := a * v 0 + b * v 1 - c * v 2

theorem lf_sig (a b c x y : ℝ) :
    lf a b c (sig x y) = 2 * (a * x + b * y - c) / (1 + x ^ 2 + y ^ 2) := by
  have h := one_add_sq_pos x y
  rw [sig_vals]; simp only [lf]; simp
  field_simp
  ring

theorem lf_smul (a b c r : ℝ) (y : E3) : lf a b c (r • y) = r * lf a b c y - (1 - r) * c := by
  simp only [lf, PiLp.smul_apply, smul_eq_mul]; ring

theorem lf_southPole (a b c : ℝ) : lf a b c southPole = 0 := by
  simp [lf, southPole]

theorem lf_latPt (a b c : ℝ) (i j : ℤ) :
    lf a b c (latPt i j) = 2 * (a * (hh * i) + b * (hh * j) - c) / (1 + (hh * i) ^ 2 + (hh * j) ^ 2) :=
  lf_sig _ _ _ _ _

theorem lf_cenPt (a b c : ℝ) (i j : ℤ) :
    lf a b c (cenPt i j) = (1 - dd) * (2 * (a * (hh * i + hh / 2) + b * (hh * j + hh / 2) - c) /
      (1 + (hh * i + hh / 2) ^ 2 + (hh * j + hh / 2) ^ 2)) - dd * c := by
  rw [cenPt, lf_smul, lf_sig]
  ring_nf

theorem sig_coord (x y : ℝ) (i : Fin 3) : |sig x y i| ≤ 1 := by
  have h := one_add_sq_pos x y
  fin_cases i <;> simp only [sig_vals] <;> simp <;> rw [abs_div, abs_of_pos h, div_le_one h] <;>
    refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (x + 1), sq_nonneg (x - 1), sq_nonneg (y + 1),
      sq_nonneg (y - 1), sq_nonneg x, sq_nonneg y]

theorem cen_coord (i j : ℤ) (l : Fin 3) : |cenPt i j l| ≤ 1 := by
  have h1 : 0 ≤ 1 - dd := by have := dd_small; have := hh_small; linarith
  have h2 : 1 - dd ≤ 1 := by have := dd_pos; linarith
  rw [cenPt, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg h1]
  have := sig_coord (hh * (i + 1 / 2)) (hh * (j + 1 / 2)) l
  nlinarith [abs_nonneg (sig (hh * (i + 1 / 2)) (hh * (j + 1 / 2)) l)]

theorem lat_coord (i j : ℤ) (l : Fin 3) : |latPt i j l| ≤ 1 := sig_coord _ _ _


/-! ## Template data -/

theorem template_int_bool :
    (List.range 68).all (fun n =>
      decide (2 ^ 168 ≤ 5 * (templateRow (n + 3)).1) && decide (2 ^ 168 ≤ 5 * (templateRow (n + 3)).2.1) &&
      decide (2 ^ 168 ≤ 5 * (2 ^ 168 - (templateRow (n + 3)).1 - (templateRow (n + 3)).2.1)) &&
      decide (0 ≤ (templateRow (n + 3)).2.2) && decide ((templateRow (n + 3)).2.2 ≤ 2 ^ 296)) = true := by
  decide +kernel

theorem templateRow_inj_bool :
    (List.range 71).all (fun i => (List.range 71).all (fun j =>
      (i == j) || (templateRow i != templateRow j))) = true := by
  decide +kernel

theorem template_corners : templateRow 0 = (0, 0, 0) ∧ templateRow 1 = (2 ^ 168, 0, 0) ∧
    templateRow 2 = (0, 2 ^ 168, 0) := by
  decide +kernel

theorem templateRow_inj {i j : ℕ} (hi : i < 71) (hj : j < 71) (h : templateRow i = templateRow j) :
    i = j := by
  have := List.all_eq_true.1 (List.all_eq_true.1 templateRow_inj_bool i (List.mem_range.2 hi)) j
    (List.mem_range.2 hj)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
  rcases this with h' | h'
  · exact h'
  · exact absurd h h'

/-- Interior rows: barycentric coordinates at least `1/5`, heights in `[0, 1]`. -/
theorem template_int {t : ℕ} (h3 : 3 ≤ t) (h71 : t < 71) :
    (1 / 5 : ℝ) ≤ ((tP t).1 : ℝ) ∧ (1 / 5 : ℝ) ≤ ((tP t).2 : ℝ) ∧
      (1 / 5 : ℝ) ≤ 1 - ((tP t).1 : ℝ) - ((tP t).2 : ℝ) ∧ 0 ≤ ((tZ t : ℚ) : ℝ) ∧ ((tZ t : ℚ) : ℝ) ≤ 1 := by
  have := List.all_eq_true.1 template_int_bool (t - 3) (List.mem_range.2 (by omega))
  rw [show t - 3 + 3 = t by omega] at this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := this
  have a' : (2 : ℝ) ^ 168 ≤ 5 * ((templateRow t).1 : ℝ) := by exact_mod_cast a
  have b' : (2 : ℝ) ^ 168 ≤ 5 * ((templateRow t).2.1 : ℝ) := by exact_mod_cast b
  have c' : (2 : ℝ) ^ 168 ≤ 5 * (2 ^ 168 - ((templateRow t).1 : ℝ) - ((templateRow t).2.1 : ℝ)) := by
    exact_mod_cast c
  have d' : (0 : ℝ) ≤ ((templateRow t).2.2 : ℝ) := by exact_mod_cast d
  have e' : ((templateRow t).2.2 : ℝ) ≤ 2 ^ 296 := by exact_mod_cast e
  simp only [tP, tZ]
  push_cast
  have p1 : (0 : ℝ) < 2 ^ 168 := by positivity
  have p2 : (0 : ℝ) < 2 ^ 296 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ p1]; linarith
  · rw [le_div_iff₀ p1]; linarith
  · have : (1 : ℝ) - (templateRow t).1 / 2 ^ 168 - (templateRow t).2.1 / 2 ^ 168 =
        (2 ^ 168 - ((templateRow t).1 : ℝ) - (templateRow t).2.1) / 2 ^ 168 := by field_simp
    rw [this, le_div_iff₀ p1]; linarith
  · positivity
  · rw [div_le_one p2]; exact e'

theorem tP_zero : tP 0 = (0, 0) ∧ tZ 0 = 0 := by
  simp [tP, tZ, template_corners.1]
theorem tP_one : tP 1 = (1, 0) ∧ tZ 1 = 0 := by
  simp only [tP, tZ, template_corners.2.1]; norm_num
theorem tP_two : tP 2 = (0, 1) ∧ tZ 2 = 0 := by
  simp only [tP, tZ, template_corners.2.2]; norm_num

/-! ## Cell points as affine combinations -/

theorem cellPoint_expand (x : CellIdx) (t : ℕ) :
    cellPoint x t = cenPt x.1.1 x.1.2 + ((tP t).1 : ℝ) • cellA1 x + ((tP t).2 : ℝ) • cellA2 x +
      (((tZ t : ℚ) : ℝ) * gg) • crossE (cellA1 x) (cellA2 x) := by
  simp only [cellPoint, cellPt, cellL, colMap, LinearMap.coe_mk, AddHom.coe_mk, tVec]
  simp [smul_smul, add_assoc]

theorem lin_cross_le {u v : E3} (hu : ∀ l, |u l| ≤ 2) (hv : ∀ l, |v l| ≤ 2) {a b c : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 6) : |lin a b c (crossE u v)| ≤ 64 := by
  have w : ∀ p q r s : ℝ, |p| ≤ 2 → |q| ≤ 2 → |r| ≤ 2 → |s| ≤ 2 → |p * q - r * s| ≤ 8 := by
    intro p q r s hp hq hr hs
    have h1 : |p * q| ≤ 4 := by rw [abs_mul]; nlinarith [abs_nonneg p, abs_nonneg q]
    have h2 : |r * s| ≤ 4 := by rw [abs_mul]; nlinarith [abs_nonneg r, abs_nonneg s]
    have := abs_sub (p * q) (r * s)
    linarith
  have w0 : |crossE u v 0| ≤ 8 := by simp only [crossE]; simp; exact w _ _ _ _ (hu 1) (hv 2) (hu 2) (hv 1)
  have w1 : |crossE u v 1| ≤ 8 := by simp only [crossE]; simp; exact w _ _ _ _ (hu 2) (hv 0) (hu 0) (hv 2)
  have w2 : |crossE u v 2| ≤ 8 := by simp only [crossE]; simp; exact w _ _ _ _ (hu 0) (hv 1) (hu 1) (hv 0)
  simp only [lin]
  have e1 : |a * crossE u v 0| ≤ 8 := by rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg (crossE u v 0)]
  have e2 : |b * crossE u v 1| ≤ 8 := by rw [abs_mul]; nlinarith [abs_nonneg b, abs_nonneg (crossE u v 1)]
  have e3 : |c * crossE u v 2| ≤ 48 := by rw [abs_mul]; nlinarith [abs_nonneg c, abs_nonneg (crossE u v 2)]
  have := abs_add_le (a * crossE u v 0) (b * crossE u v 1)
  have := abs_sub (a * crossE u v 0 + b * crossE u v 1) (c * crossE u v 2)
  linarith

theorem cellA_coord (x : CellIdx) (l : Fin 3) : |cellA1 x l| ≤ 2 ∧ |cellA2 x l| ≤ 2 := by
  constructor
  · simp only [cellA1, PiLp.sub_apply]
    have := abs_sub (latPt (sqCorner x.1.1 x.1.2 x.2).1 (sqCorner x.1.1 x.1.2 x.2).2 l) (cenPt x.1.1 x.1.2 l)
    have := lat_coord (sqCorner x.1.1 x.1.2 x.2).1 (sqCorner x.1.1 x.1.2 x.2).2 l
    have := cen_coord x.1.1 x.1.2 l
    linarith
  · simp only [cellA2, PiLp.sub_apply]
    have := abs_sub (latPt (sqCorner x.1.1 x.1.2 (x.2 + 1)).1 (sqCorner x.1.1 x.1.2 (x.2 + 1)).2 l)
      (cenPt x.1.1 x.1.2 l)
    have := lat_coord (sqCorner x.1.1 x.1.2 (x.2 + 1)).1 (sqCorner x.1.1 x.1.2 (x.2 + 1)).2 l
    have := cen_coord x.1.1 x.1.2 l
    linarith

/-- The value of a line functional at a cell point: the barycentric combination of the values at the
three corners, up to an error of at most `64 gg`. -/
theorem lf_cellPoint (x : CellIdx) {t : ℕ} (h3 : 3 ≤ t) (h71 : t < 71) {a b c : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 6) :
    ∃ E : ℝ, |E| ≤ 64 * gg ∧
      lf a b c (cellPoint x t) = (1 - ((tP t).1 : ℝ) - ((tP t).2 : ℝ)) * lf a b c (cenPt x.1.1 x.1.2) +
        ((tP t).1 : ℝ) * lf a b c (latPt (sqCorner x.1.1 x.1.2 x.2).1 (sqCorner x.1.1 x.1.2 x.2).2) +
        ((tP t).2 : ℝ) * lf a b c (latPt (sqCorner x.1.1 x.1.2 (x.2 + 1)).1
          (sqCorner x.1.1 x.1.2 (x.2 + 1)).2) + E := by
  refine ⟨(((tZ t : ℚ) : ℝ) * gg) * lin a b c (crossE (cellA1 x) (cellA2 x)), ?_, ?_⟩
  · obtain ⟨_, _, _, z0, z1⟩ := template_int h3 h71
    have hl := lin_cross_le (fun l => (cellA_coord x l).1) (fun l => (cellA_coord x l).2) ha hb hc
    rw [abs_mul, abs_mul, abs_of_nonneg z0, abs_of_pos gg_pos]
    have := gg_pos
    have : ((tZ t : ℚ) : ℝ) * gg ≤ gg := by nlinarith
    calc ((tZ t : ℚ) : ℝ) * gg * |lin a b c (crossE (cellA1 x) (cellA2 x))| ≤ gg * 64 := by
          apply mul_le_mul this hl (abs_nonneg _) gg_pos.le
      _ = 64 * gg := by ring
  · rw [cellPoint_expand]
    simp only [lf, lin, cellA1, cellA2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring


/-! ## Corner offsets -/

theorem sqCorner_off (i j : ℤ) (k : ℕ) :
    sqCorner i j k = (i + (sqCorner 0 0 k).1, j + (sqCorner 0 0 k).2) := by
  unfold sqCorner; split <;> simp

theorem sqCorner_off01 (k : ℕ) :
    ((sqCorner 0 0 k).1 = 0 ∨ (sqCorner 0 0 k).1 = 1) ∧ ((sqCorner 0 0 k).2 = 0 ∨ (sqCorner 0 0 k).2 = 1) := by
  unfold sqCorner; split <;> simp

theorem latPt_off (i j : ℤ) (k : ℕ) :
    latPt (sqCorner i j k).1 (sqCorner i j k).2 =
      sig (hh * i + hh * ((sqCorner 0 0 k).1 : ℝ)) (hh * j + hh * ((sqCorner 0 0 k).2 : ℝ)) := by
  rw [sqCorner_off, latPt]
  push_cast
  ring_nf

/-! ## The separating functionals -/

/-- `ξ₁ > h i`. -/
@[expose] noncomputable def sL (i : ℤ) : E3 → ℝ := lf 1 0 (hh * i)
/-- `ξ₁ < h (i + 1)`. -/
@[expose] noncomputable def sR (i : ℤ) : E3 → ℝ := lf (-1) 0 (-(hh * i + hh))
/-- `ξ₂ > h j`. -/
@[expose] noncomputable def sB (j : ℤ) : E3 → ℝ := lf 0 1 (hh * j)
/-- `ξ₂ < h (j + 1)`. -/
@[expose] noncomputable def sT (j : ℤ) : E3 → ℝ := lf 0 (-1) (-(hh * j + hh))
/-- The diagonal of the square `(i, j)` through corners 1 and 3 (positive towards corner 0). -/
@[expose] noncomputable def psi0 (i j : ℤ) : E3 → ℝ := lf (-1) (-1) (-(hh * i + hh * j + hh))
/-- The diagonal of the square `(i, j)` through corners 0 and 2 (positive towards corner 1). -/
@[expose] noncomputable def psi1 (i j : ℤ) : E3 → ℝ := lf 1 (-1) (hh * i - hh * j)

theorem comb_pos {l0 α β fC fP fP' E e : ℝ} (h0 : 1 / 5 ≤ l0) (h1 : 1 / 5 ≤ α) (h2 : 1 / 5 ≤ β)
    (hC : 0 ≤ fC) (hP : 0 ≤ fP) (hP' : 0 ≤ fP') (hE : |E| ≤ e) :
    (fC + fP + fP') / 5 - e ≤ l0 * fC + α * fP + β * fP' + E := by
  have := (abs_le.1 hE).1
  nlinarith [mul_nonneg (sub_nonneg.2 h0) hC, mul_nonneg (sub_nonneg.2 h1) hP,
    mul_nonneg (sub_nonneg.2 h2) hP']

theorem comb_pos' {l0 α β fC fP fP' E e D : ℝ} (h0 : 0 ≤ l0) (h0' : l0 ≤ 1) (h1 : 1 / 5 ≤ α)
    (h2 : 1 / 5 ≤ β) (hD : 0 ≤ D) (hC : -D ≤ fC) (hP : 0 ≤ fP) (hP' : 0 ≤ fP') (hE : |E| ≤ e) :
    (fP + fP') / 5 - D - e ≤ l0 * fC + α * fP + β * fP' + E := by
  have := (abs_le.1 hE).1
  nlinarith [mul_nonneg (sub_nonneg.2 h1) hP, mul_nonneg (sub_nonneg.2 h2) hP',
    mul_nonneg h0 (show 0 ≤ fC + D by linarith), mul_nonneg (sub_nonneg.2 h0') hD]

theorem comb_neg' {l0 α β fC fP fP' E e D : ℝ} (h0 : 0 ≤ l0) (h0' : l0 ≤ 1) (h1 : 1 / 5 ≤ α)
    (h2 : 1 / 5 ≤ β) (hD : 0 ≤ D) (hC : fC ≤ D) (hP : fP ≤ 0) (hP' : fP' ≤ 0) (hE : |E| ≤ e) :
    l0 * fC + α * fP + β * fP' + E ≤ (fP + fP') / 5 + D + e := by
  have := (abs_le.1 hE).2
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 hP), mul_nonneg (sub_nonneg.2 h2) (neg_nonneg.2 hP'),
    mul_nonneg h0 (show 0 ≤ D - fC by linarith), mul_nonneg (sub_nonneg.2 h0') hD]

theorem frac_ge {n A : ℝ} (hA : 0 < A) (hA9 : A ≤ 9) (hn : 0 ≤ n) : n / 9 ≤ n / A :=
  div_le_div_of_nonneg_left hn hA hA9

theorem frac_le {n A : ℝ} (hA : 0 < A) (hA9 : A ≤ 9) (hn : n ≤ 0) : n / A ≤ n / 9 := by
  have := frac_ge hA hA9 (neg_nonneg.2 hn)
  rw [neg_div, neg_div] at this
  linarith

theorem den_le {X Y : ℝ} (hX : -2 ≤ X) (hX' : X ≤ 2) (hY : -2 ≤ Y) (hY' : Y ≤ 2) :
    1 + X ^ 2 + Y ^ 2 ≤ 9 := by nlinarith

theorem side_C_lb : hh / 10 ≤ (1 - dd) * (hh / 9) - 2 * dd := by
  have := dd_small; have := dd_pos; have := hh_pos; have := hh_small
  nlinarith [mul_le_mul_of_nonneg_left (show dd ≤ hh / 2 ^ 20 from dd_small) hh_pos.le]

theorem tiny_gg : 64 * gg ≤ hh / 2 ^ 20 := by
  obtain ⟨_, _, h2, h3, h4, _⟩ := hh_pows
  have := gg_le
  linarith


theorem combA {l0 α β fC fP fP' E e lC lP lP' : ℝ} (h0 : 1 / 5 ≤ l0) (h1 : 1 / 5 ≤ α)
    (h2 : 1 / 5 ≤ β) (hC : lC ≤ fC) (hlC : 0 ≤ lC) (hP : lP ≤ fP) (hlP : 0 ≤ lP) (hP' : lP' ≤ fP')
    (hlP' : 0 ≤ lP') (hE : |E| ≤ e) :
    (lC + lP + lP') / 5 - e ≤ l0 * fC + α * fP + β * fP' + E := by
  have := comb_pos h0 h1 h2 (le_trans hlC hC) (le_trans hlP hP) (le_trans hlP' hP') hE
  linarith

theorem combB {l0 α β fC fP fP' E e D lP lP' : ℝ} (h0 : 1 / 5 ≤ l0) (h1 : 1 / 5 ≤ α)
    (h2 : 1 / 5 ≤ β) (hsum : l0 = 1 - α - β) (hD : 0 ≤ D) (hC : -D ≤ fC) (hP : lP ≤ fP)
    (hlP : 0 ≤ lP) (hP' : lP' ≤ fP') (hlP' : 0 ≤ lP') (hE : |E| ≤ e) :
    (lP + lP') / 5 - D - e ≤ l0 * fC + α * fP + β * fP' + E := by
  have h0' : 0 ≤ l0 := by linarith
  have h0'' : l0 ≤ 1 := by linarith
  have := comb_pos' h0' h0'' h1 h2 hD hC (le_trans hlP hP) (le_trans hlP' hP') hE
  linarith

theorem combC {l0 α β fC fP fP' E e D uP uP' : ℝ} (h0 : 1 / 5 ≤ l0) (h1 : 1 / 5 ≤ α)
    (h2 : 1 / 5 ≤ β) (hsum : l0 = 1 - α - β) (hD : 0 ≤ D) (hC : fC ≤ D) (hP : fP ≤ uP)
    (huP : uP ≤ 0) (hP' : fP' ≤ uP') (huP' : uP' ≤ 0) (hE : |E| ≤ e) :
    l0 * fC + α * fP + β * fP' + E ≤ (uP + uP') / 5 + D + e := by
  have h0' : 0 ≤ l0 := by linarith
  have h0'' : l0 ≤ 1 := by linarith
  have := comb_neg' h0' h0'' h1 h2 hD hC (le_trans hP huP) (le_trans hP' huP') hE
  linarith

theorem cen_lb {n A c : ℝ} (hA : 0 < A) (hA9 : A ≤ 9) (hn : hh ≤ n) (hc : |c| ≤ 2) :
    hh / 10 ≤ (1 - dd) * (n / A) - dd * c := by
  have h1 : hh / 9 ≤ n / A :=
    le_trans (div_le_div_of_nonneg_right hn (by norm_num)) (frac_ge hA hA9 (by linarith [hh_pos]))
  have h2 : 0 ≤ 1 - dd := by have := dd_small; have := hh_small; linarith
  have h3 : dd * c ≤ 2 * dd := by have := (abs_le.1 hc).2; nlinarith [dd_pos]
  have := mul_le_mul_of_nonneg_left h1 h2
  have := side_C_lb
  nlinarith

theorem cen_small {n A c : ℝ} (hn : n = 0) (hc : |c| ≤ 4) :
    -(4 * dd) ≤ (1 - dd) * (n / A) - dd * c ∧ (1 - dd) * (n / A) - dd * c ≤ 4 * dd := by
  subst hn
  have := abs_le.1 hc
  have := dd_pos
  simp only [zero_div, mul_zero, zero_sub]
  constructor <;> nlinarith

theorem corner_nonneg {n A : ℝ} (hA : 0 < A) (hn : 0 ≤ n) : 0 ≤ n / A := div_nonneg hn hA.le

theorem corner_lb {n A : ℝ} (hA : 0 < A) (hA9 : A ≤ 9) (hn : 2 * hh ≤ n) : 2 * hh / 9 ≤ n / A :=
  le_trans (div_le_div_of_nonneg_right hn (by norm_num)) (frac_ge hA hA9 (by linarith [hh_pos]))

theorem corner_nonpos {n A : ℝ} (hA : 0 < A) (hn : n ≤ 0) : n / A ≤ 0 := div_nonpos_of_nonpos_of_nonneg hn hA.le

theorem corner_ub {n A : ℝ} (hA : 0 < A) (hA9 : A ≤ 9) (hn : n ≤ -(2 * hh)) : n / A ≤ -(2 * hh) / 9 :=
  le_trans (frac_le hA hA9 (by linarith [hh_pos])) (div_le_div_of_nonneg_right hn (by norm_num))

theorem sc0 : sqCorner 0 0 0 = (0, 0) := rfl
theorem sc1 : sqCorner 0 0 (0 + 1) = (1, 0) := rfl
theorem sc1' : sqCorner 0 0 1 = (1, 0) := rfl
theorem sc2 : sqCorner 0 0 (1 + 1) = (1, 1) := rfl
theorem sc2' : sqCorner 0 0 2 = (1, 1) := rfl
theorem sc3 : sqCorner 0 0 (2 + 1) = (0, 1) := rfl
theorem sc3' : sqCorner 0 0 3 = (0, 1) := rfl
theorem sc4 : sqCorner 0 0 (3 + 1) = (0, 0) := rfl

set_option hygiene false in
macro "pinj_side" : tactic => `(tactic| (
  refine lt_of_lt_of_le ?_ (combA tl tα tβ (cen_lb (by positivity)
    (den_le (by linarith) (by linarith) (by linarith) (by linarith)) (by linarith)
    (abs_le.2 ⟨by linarith, by linarith⟩)) (by positivity)
    (corner_nonneg (by positivity) (by linarith)) le_rfl
    (corner_nonneg (by positivity) (by linarith)) le_rfl hE)
  linarith))

set_option hygiene false in
macro "pinj_pos" : tactic => `(tactic| (
  first
  | refine lt_of_lt_of_le ?_ (combB tl tα tβ rfl (by positivity)
      (cen_small (by ring) (abs_le.2 ⟨by linarith, by linarith⟩)).1
      (corner_lb (by positivity) (den_le (by linarith) (by linarith) (by linarith) (by linarith))
        (by linarith)) (by positivity)
      (corner_nonneg (by positivity) (by linarith)) le_rfl hE)
    linarith
  | refine lt_of_lt_of_le ?_ (combB tl tα tβ rfl (by positivity)
      (cen_small (by ring) (abs_le.2 ⟨by linarith, by linarith⟩)).1
      (corner_nonneg (by positivity) (by linarith)) le_rfl
      (corner_lb (by positivity) (den_le (by linarith) (by linarith) (by linarith) (by linarith))
        (by linarith)) (by positivity) hE)
    linarith))

set_option hygiene false in
macro "pinj_neg" : tactic => `(tactic| (
  first
  | refine lt_of_le_of_lt (combC tl tα tβ rfl (by positivity)
      (cen_small (by ring) (abs_le.2 ⟨by linarith, by linarith⟩)).2
      (corner_ub (by positivity) (den_le (by linarith) (by linarith) (by linarith) (by linarith))
        (by linarith)) (by linarith)
      (corner_nonpos (by positivity) (by linarith)) le_rfl hE) ?_
    linarith
  | refine lt_of_le_of_lt (combC tl tα tβ rfl (by positivity)
      (cen_small (by ring) (abs_le.2 ⟨by linarith, by linarith⟩)).2
      (corner_nonpos (by positivity) (by linarith)) le_rfl
      (corner_ub (by positivity) (den_le (by linarith) (by linarith) (by linarith) (by linarith))
        (by linarith)) (by linarith) hE) ?_
    linarith))

set_option hygiene false in
macro "pinj_setup" : tactic => `(tactic| (
  obtain ⟨⟨i, j⟩, k⟩ := x
  rw [mem_cellIdx, mem_squareIdx] at hx
  obtain ⟨⟨⟨hi1, hi2⟩, hj1, hj2⟩, hk⟩ := hx
  dsimp only at hi1 hi2 hj1 hj2 hk ⊢
  have hs := hh_small
  obtain ⟨rX1, rX2⟩ := int_range hi1 hi2
  obtain ⟨rY1, rY2⟩ := int_range hj1 hj2
  obtain ⟨tα, tβ, tl, -, -⟩ := template_int h3 h71
  have hp := hh_pos
  have hdd := dd_pos
  have hsd := dd_small
  have hg := tiny_gg
  have hgg := gg_pos
  have dec := fun a b c (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 6) =>
    lf_cellPoint ((i, j), k) h3 h71 ha hb hc
  simp only [latPt_off, lf_sig, lf_cenPt] at dec
  try simp only [sL, sR, sB, sT, psi0, psi1]))

set_option hygiene false in
macro "pinj_cases" : tactic => `(tactic| (
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;>
  simp only [sc0, sc1, sc2, sc3, sc4, Int.cast_zero, Int.cast_one, mul_zero, mul_one, add_zero] at *))

theorem int_z {x : CellIdx} (hx : x ∈ cellIdx) {t : ℕ} (h3 : 3 ≤ t) (h71 : t < 71) :
    0 < lf 0 0 (-1) (cellPoint x t) := by
  pinj_setup
  pinj_cases <;>
  · obtain ⟨E, hE, hval⟩ := dec 0 0 (-1) (by norm_num) (by norm_num) (by norm_num)
    rw [hval]; pinj_side

theorem int_sL {x : CellIdx} (hx : x ∈ cellIdx) {t : ℕ} (h3 : 3 ≤ t) (h71 : t < 71) :
    0 < sL x.1.1 (cellPoint x t) := by
  pinj_setup
  pinj_cases <;>
  · obtain ⟨E, hE, hval⟩ := dec 1 0 (hh * i) (by norm_num) (by norm_num)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [hval]; pinj_side

theorem int_sR {x : CellIdx} (hx : x ∈ cellIdx) {t : ℕ} (h3 : 3 ≤ t) (h71 : t < 71) :
    0 < sR x.1.1 (cellPoint x t) := by
  pinj_setup
  pinj_cases <;>
  · obtain ⟨E, hE, hval⟩ := dec (-1) 0 (-(hh * i + hh)) (by norm_num) (by norm_num)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [hval]; pinj_side

theorem int_sB {x : CellIdx} (hx : x ∈ cellIdx) {t : ℕ} (h3 : 3 ≤ t) (h71 : t < 71) :
    0 < sB x.1.2 (cellPoint x t) := by
  pinj_setup
  pinj_cases <;>
  · obtain ⟨E, hE, hval⟩ := dec 0 1 (hh * j) (by norm_num) (by norm_num)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [hval]; pinj_side

theorem int_sT {x : CellIdx} (hx : x ∈ cellIdx) {t : ℕ} (h3 : 3 ≤ t) (h71 : t < 71) :
    0 < sT x.1.2 (cellPoint x t) := by
  pinj_setup
  pinj_cases <;>
  · obtain ⟨E, hE, hval⟩ := dec 0 (-1) (-(hh * j + hh)) (by norm_num) (by norm_num)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [hval]; pinj_side

theorem int_psi0 {x : CellIdx} (hx : x ∈ cellIdx) {t : ℕ} (h3 : 3 ≤ t) (h71 : t < 71) :
    ((x.2 = 0 ∨ x.2 = 3) → 4 * dd < psi0 x.1.1 x.1.2 (cellPoint x t)) ∧
    ((x.2 = 1 ∨ x.2 = 2) → psi0 x.1.1 x.1.2 (cellPoint x t) < -(4 * dd)) := by
  pinj_setup
  obtain ⟨E, hE, hval⟩ := dec (-1) (-1) (-(hh * i + hh * j + hh)) (by norm_num) (by norm_num)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [hval]
  clear dec
  pinj_cases
  · exact ⟨fun _ => by pinj_pos, fun h => by simp at h⟩
  · exact ⟨fun h => by simp at h, fun _ => by pinj_neg⟩
  · exact ⟨fun h => by simp at h, fun _ => by pinj_neg⟩
  · exact ⟨fun _ => by pinj_pos, fun h => by simp at h⟩

theorem int_psi1 {x : CellIdx} (hx : x ∈ cellIdx) {t : ℕ} (h3 : 3 ≤ t) (h71 : t < 71) :
    ((x.2 = 0 ∨ x.2 = 1) → 0 < psi1 x.1.1 x.1.2 (cellPoint x t)) ∧
    ((x.2 = 2 ∨ x.2 = 3) → psi1 x.1.1 x.1.2 (cellPoint x t) < 0) := by
  pinj_setup
  obtain ⟨E, hE, hval⟩ := dec 1 (-1) (hh * i - hh * j) (by norm_num) (by norm_num)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [hval]
  clear dec
  pinj_cases
  · exact ⟨fun _ => by pinj_pos, fun h => by simp at h⟩
  · exact ⟨fun _ => by pinj_pos, fun h => by simp at h⟩
  · exact ⟨fun h => by simp at h, fun _ => by pinj_neg⟩
  · exact ⟨fun h => by simp at h, fun _ => by pinj_neg⟩

end PtInj
end AllAxes
end FlatDurer
