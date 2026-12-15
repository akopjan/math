module

public import FlatDurer.Analysis.Template
public import FlatDurer.Analysis.MarginsData

public section

/-!
# Analysis: quantitative margins of the two witnesses

`edgeScore`, `hubD` and the hub cone determinants are rationals whose denominators divide
`kappaDen · 2³³⁶` (resp. `kappaDen · 2¹⁶⁸`), `kappaDen = lcm` of the denominators of the `κ_z`.
So a strict inequality gives a margin `mEdge = 1/(kappaDen · 2³³⁶) ≥ 2⁻³⁴²³⁶`.
-/

namespace FlatDurer
namespace Analysis

set_option exponentiation.threshold 2000

/-- Common denominator of all curvatures. -/
@[expose] def kappaDen : ℕ := (List.range 68).foldl (fun a i => Nat.lcm a (kappa (i + 3)).den) 1

theorem kappaFold_pos (l : List ℕ) {a : ℕ} (ha : 0 < a) :
    0 < l.foldl (fun a i => Nat.lcm a (kappa (i + 3)).den) a := by
  induction l generalizing a with
  | nil => exact ha
  | cons x l ih => exact ih (Nat.lcm_pos ha (kappa (x + 3)).den_pos)

theorem dvd_kappaFold (l : List ℕ) (a : ℕ) :
    a ∣ l.foldl (fun a i => Nat.lcm a (kappa (i + 3)).den) a := by
  induction l generalizing a with
  | nil => exact dvd_rfl
  | cons x l ih => exact (Nat.dvd_lcm_left _ _).trans (ih _)

theorem den_dvd_kappaFold (l : List ℕ) (a : ℕ) {x : ℕ} (hx : x ∈ l) :
    (kappa (x + 3)).den ∣ l.foldl (fun a i => Nat.lcm a (kappa (i + 3)).den) a := by
  induction l generalizing a with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (Nat.dvd_lcm_right _ _).trans (dvd_kappaFold _ _)
    · exact ih _ hx

theorem kappaDen_pos : 0 < kappaDen := kappaFold_pos _ one_pos

theorem den_dvd_kappaDen {z : ℕ} (hz : 3 ≤ z) (hz' : z < 71) : (kappa z).den ∣ kappaDen := by
  have := den_dvd_kappaFold (List.range 68) 1 (x := z - 3) (List.mem_range.mpr (by omega))
  rwa [show z - 3 + 3 = z by omega] at this

theorem kappaDen_le : kappaDen ≤ 2 ^ 33900 := by
  have e : List.range 68 = List.range' 0 17 ++ List.range' 17 17 ++ List.range' 34 17 ++
      List.range' 51 17 := by decide
  rw [kappaDen, e, List.foldl_append, List.foldl_append, List.foldl_append, kappaDen_block_0,
    kappaDen_block_1, kappaDen_block_2, kappaDen_block_3]
  exact kappaDen_value_le

/-- The margin. -/
@[expose] noncomputable def mEdge : ℝ := 1 / ((kappaDen : ℝ) * 2 ^ 336)

theorem mEdge_pos : 0 < mEdge := by
  have : (0 : ℝ) < kappaDen := by exact_mod_cast kappaDen_pos
  rw [mEdge]; positivity

theorem mEdge_ge : (1 / 2 : ℝ) ^ 34236 ≤ mEdge := by
  have h1 : (0 : ℝ) < kappaDen := by exact_mod_cast kappaDen_pos
  have h2 : (kappaDen : ℝ) ≤ 2 ^ 33900 := by exact_mod_cast kappaDen_le
  rw [mEdge, one_div_pow]
  apply one_div_le_one_div_of_le (by positivity)
  rw [show (34236 : ℕ) = 33900 + 336 by norm_num, pow_add]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

/-! ## Integrality -/

/-- `q · M` is an integer. -/
def IntMul (M q : ℚ) : Prop := ∃ n : ℤ, q * M = n

theorem IntMul.zero (M : ℚ) : IntMul M 0 := ⟨0, by simp⟩

theorem IntMul.add {M q r : ℚ} (h1 : IntMul M q) (h2 : IntMul M r) : IntMul M (q + r) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a + b, by push_cast; rw [add_mul, ha, hb]⟩

theorem IntMul.neg {M q : ℚ} (h1 : IntMul M q) : IntMul M (-q) := by
  obtain ⟨a, ha⟩ := h1
  exact ⟨-a, by push_cast; rw [neg_mul, ha]⟩

theorem IntMul.sub {M q r : ℚ} (h1 : IntMul M q) (h2 : IntMul M r) : IntMul M (q - r) := by
  rw [sub_eq_add_neg]; exact h1.add h2.neg

theorem IntMul.mul {M M' N q r : ℚ} (h1 : IntMul M q) (h2 : IntMul M' r) (hN : M * M' = N) :
    IntMul N (q * r) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a * b, by push_cast; rw [← ha, ← hb, ← hN]; ring⟩

theorem IntMul.list_sum {M : ℚ} {α : Type*} (l : List α) (F : α → ℚ)
    (h : ∀ x ∈ l, IntMul M (F x)) : IntMul M (l.map F).sum := by
  induction l with
  | nil => exact IntMul.zero M
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons]
    exact (h x (by simp)).add (ih fun y hy => h y (by simp [hy]))

theorem intMul_kappa {z : ℕ} (hz : 3 ≤ z) (hz' : z < 71) : IntMul (kappaDen : ℚ) (kappa z) := by
  obtain ⟨m, hm⟩ := den_dvd_kappaDen hz hz'
  refine ⟨(kappa z).num * m, ?_⟩
  rw [hm]; push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

theorem intMul_tP1 (i : ℕ) : IntMul (2 ^ 168) (tP i).1 :=
  ⟨(templateRow i).1, by simp only [tP]; field_simp⟩

theorem intMul_tP2 (i : ℕ) : IntMul (2 ^ 168) (tP i).2 :=
  ⟨(templateRow i).2.1, by simp only [tP]; field_simp⟩

/-- Vectors with `IntMul` components. -/
def IntMul2 (M : ℚ) (v : ℚ × ℚ) : Prop := IntMul M v.1 ∧ IntMul M v.2

theorem intMul2_sub_tP (i j : ℕ) : IntMul2 (2 ^ 168) (sub2 (tP i) (tP j)) :=
  ⟨(intMul_tP1 i).sub (intMul_tP1 j), (intMul_tP2 i).sub (intMul_tP2 j)⟩

theorem intMul_dot2 {M M' N : ℚ} {a b : ℚ × ℚ} (ha : IntMul2 M a) (hb : IntMul2 M' b)
    (hN : M * M' = N) : IntMul N (dot2 a b) :=
  (ha.1.mul hb.1 hN).add (ha.2.mul hb.2 hN)

theorem intMul_det2 {M M' N : ℚ} {a b : ℚ × ℚ} (ha : IntMul2 M a) (hb : IntMul2 M' b)
    (hN : M * M' = N) : IntMul N (det2 a b) :=
  (ha.1.mul hb.2 hN).sub (ha.2.mul hb.1 hN)

theorem IntMul2.add {M : ℚ} {a b : ℚ × ℚ} (ha : IntMul2 M a) (hb : IntMul2 M b) :
    IntMul2 M (add2 a b) := ⟨ha.1.add hb.1, ha.2.add hb.2⟩

theorem IntMul2.foldr {M : ℚ} (l : List (ℚ × ℚ)) (h : ∀ v ∈ l, IntMul2 M v) :
    IntMul2 M (l.foldr add2 (0, 0)) := by
  induction l with
  | nil => exact ⟨IntMul.zero M, IntMul.zero M⟩
  | cons x l ih =>
    rw [List.foldr_cons]
    exact (h x (by simp)).add (ih fun y hy => h y (by simp [hy]))

theorem IntMul2.foldr_map {M : ℚ} (l : List ℕ) (F : ℕ → ℚ × ℚ) (h : ∀ v, IntMul2 M (F v)) :
    IntMul2 M ((l.map F).foldr add2 (0, 0)) :=
  IntMul2.foldr _ fun w hw => by
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
    exact h v

theorem IntMul2.smul_neg_one {M : ℚ} {v : ℚ × ℚ} (h : IntMul2 M v) :
    IntMul2 M (smul2 (-1) v) := by
  simp only [smul2, neg_one_mul]
  exact ⟨h.1.neg, h.2.neg⟩

/-- From integrality to a margin. -/
theorem margin_of_intMul {q : ℚ} (h : IntMul ((kappaDen : ℚ) * 2 ^ 336) q) (hq : 0 < q) :
    mEdge ≤ ((q : ℚ) : ℝ) := by
  obtain ⟨n, hn⟩ := h
  have hK : (0 : ℚ) < kappaDen := by exact_mod_cast kappaDen_pos
  have hM : (0 : ℚ) < (kappaDen : ℚ) * 2 ^ 336 := by positivity
  have hn0 : (0 : ℚ) < n := by rw [← hn]; positivity
  have hn1 : (1 : ℚ) ≤ n := by
    have : (0 : ℤ) < n := by exact_mod_cast hn0
    exact_mod_cast this
  have hq' : 1 / ((kappaDen : ℚ) * 2 ^ 336) ≤ q := by
    rw [div_le_iff₀ hM, hn]; exact hn1
  have := (Rat.cast_le (K := ℝ)).mpr hq'
  rw [mEdge]
  push_cast at this
  exact this

/-- Margin of the edge witness. -/
theorem edgeScore_margin {par : ℕ → ℕ} {x : ℕ} (h : edgeScore par x < 0) :
    ((edgeScore par x : ℚ) : ℝ) ≤ - mEdge := by
  have hI : IntMul ((kappaDen : ℚ) * 2 ^ 336) (-edgeScore par x) := by
    apply IntMul.neg
    unfold edgeScore
    apply IntMul.list_sum
    intro z hz
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hz
    exact (intMul_kappa hz.2.1 hz.1).mul
      (intMul_dot2 (intMul2_sub_tP _ _) (intMul2_sub_tP _ _) (by norm_num)) rfl
  have := margin_of_intMul hI (by linarith)
  push_cast at this
  linarith

/-- Margins of the hub witness: `hubD` lies strictly inside the cone spanned by
`e₁ = P_r − P_14` and `e₂ = P_4 − P_r`, with margin `mEdge` in both determinants. -/
theorem hub_margin {par : ℕ → ℕ} (h : hubWitness par) :
    mEdge ≤ ((det2 (sub2 (tP hub) (tP 14)) (hubD par) : ℚ) : ℝ) ∧
      mEdge ≤ ((det2 (hubD par) (sub2 (tP 4) (tP hub)) : ℚ) : ℝ) := by
  have hmom : ∀ v, IntMul2 ((kappaDen : ℚ) * 2 ^ 168) (subtreeMoment par v) := by
    intro v
    unfold subtreeMoment
    have h := IntMul2.foldr (M := (kappaDen : ℚ) * 2 ^ 168)
      (((List.range 71).filter fun z => decide (3 ≤ z) && ancB par v z).map fun z =>
        smul2 (kappa z) (sub2 (tP z) (tP hub))) (by
          intro w hw
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
          simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hz
          exact ⟨(intMul_kappa hz.2.1 hz.1).mul (intMul2_sub_tP _ _).1 rfl,
            (intMul_kappa hz.2.1 hz.1).mul (intMul2_sub_tP _ _).2 rfl⟩)
    exact ⟨h.2.neg, h.1⟩
  have hD : IntMul2 ((kappaDen : ℚ) * 2 ^ 168) (hubD par) := by
    unfold hubD
    split_ifs
    · exact (IntMul2.foldr_map _ _ hmom).smul_neg_one
    · exact IntMul2.foldr_map _ _ hmom
  obtain ⟨a, b, c, d, ha, hb, hc, hd, he⟩ := h
  obtain ⟨g1, g2, g3, g4, g5⟩ := hub_gen_dets
  have hN : (2 : ℚ) ^ 168 * ((kappaDen : ℚ) * 2 ^ 168) = (kappaDen : ℚ) * 2 ^ 336 := by ring
  have hN' : ((kappaDen : ℚ) * 2 ^ 168) * 2 ^ 168 = (kappaDen : ℚ) * 2 ^ 336 := by ring
  constructor
  · apply margin_of_intMul (intMul_det2 (intMul2_sub_tP _ _) hD hN)
    have e : det2 (sub2 (tP hub) (tP 14)) (hubD par) =
        a * det2 (sub2 (tP hub) (tP 14)) (sub2 (tP 0) (tP hub)) +
        b * det2 (sub2 (tP hub) (tP 14)) (sub2 (tP 4) (tP hub)) +
        d * det2 (sub2 (tP hub) (tP 14)) (sub2 (tP hub) (tP 15)) := by
      rw [he]; simp only [det2, add2, smul2, sub2]; ring
    rw [e]; positivity
  · apply margin_of_intMul (intMul_det2 hD (intMul2_sub_tP _ _) hN')
    have e : det2 (hubD par) (sub2 (tP 4) (tP hub)) =
        a * det2 (sub2 (tP 0) (tP hub)) (sub2 (tP 4) (tP hub)) +
        c * det2 (sub2 (tP hub) (tP 14)) (sub2 (tP 4) (tP hub)) +
        d * det2 (sub2 (tP hub) (tP 15)) (sub2 (tP 4) (tP hub)) := by
      rw [he]; simp only [det2, add2, smul2, sub2]; ring
    rw [e]; positivity

end Analysis
end FlatDurer
