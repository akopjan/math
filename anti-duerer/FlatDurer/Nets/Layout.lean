module

public import FlatDurer.Nets.Checks
public import FlatDurer.Nets.Real
public import FlatDurer.Geometry.Counts
public import FlatDurer.Geometry.Polytope
public import FlatDurer.Reduction.Simplex
public import FlatDurer.Reduction.Cells

public section

set_option maxRecDepth 100000

/-!
# The layout of the solid at `s = 1` along the cut tree

* `pos i`: the plane position of the image id `i` (exact, with square roots), by the recursion of
  `genList`; `encl_pos`: it lies in the enclosure `encAt i`.
* `iso_face`: every face is laid out congruently; `ori_face`: counterclockwise.
* `netMap`: the development; `net_isDevelopment`, `net_isConnected`.
* `disjoint_of_pairOK`: two faces whose records pass `pairOK` have disjoint interiors.
  (`Nets/Strict.lean` shows more: their closed tiles meet only in the images of ids they share.)
-/

namespace FlatDurer
namespace Nets

open Reduction

/-! ## The checks as propositions -/

theorem zOK_of {i : ℕ} (h2 : 2 ≤ i) (hi : i < nIds) : zOK i = true :=
  List.all_eq_true.1 zOK_all i (List.mem_range'_1.2 ⟨h2, by omega⟩)

theorem encOK_of {i : ℕ} (h2 : 2 ≤ i) (hi : i < nIds) : encOK i = true :=
  List.all_eq_true.1 encOK_all i (List.mem_range'_1.2 ⟨h2, by omega⟩)

theorem rowsOK_of {g : ℕ} (hg : g < 548) : rowsOK g = true :=
  List.all_eq_true.1 rowsOK_all g (List.mem_range.2 hg)

theorem root_facts :
    faceAt 0 = rootRows ∧ imgAt 0 = (0, 1, 2) ∧ cidAt 0 = 2 ∧
      genAt 2 = (0, 1, rootRows.1, rootRows.2.1, rootRows.2.2) ∧ encAt 0 = (0, 0, 0) ∧
      encAt 1 = ((lenLo : ℤ), 0, 1) ∧
      (lenLo : ℤ) * 2 ^ 312 * ((lenLo : ℤ) * 2 ^ 312) ≤
        nnI rootRows.1 rootRows.2.1 * 2 ^ (2 * netPrec) ∧
      nnI rootRows.1 rootRows.2.1 * 2 ^ (2 * netPrec) <
        ((lenLo : ℤ) + 1) * 2 ^ 312 * (((lenLo : ℤ) + 1) * 2 ^ 312) := by
  have h := rootOK_eq
  simp only [rootOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem nIds_eq : nIds = 550 := rfl

theorem faceAt_eq {g : ℕ} (hg : g < 548) :
    faceAt g = solidFaces[g]'(by rw [solidFaces_length]; exact hg) := by
  simp only [faceAt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show g < solidFaces.length by rw [solidFaces_length]; exact hg), Option.getD_some]

theorem faceAt_mem {g : ℕ} (hg : g < 548) : faceAt g ∈ solidFaces := by
  rw [faceAt_eq hg]; exact List.getElem_mem _

theorem rows_of {g : ℕ} (hg : g < 548) :
    (faceAt g).1 < 276 ∧ (faceAt g).2.1 < 276 ∧ (faceAt g).2.2 < 276 ∧
      (faceAt g).1 ≠ (faceAt g).2.1 ∧ (faceAt g).2.1 ≠ (faceAt g).2.2 ∧ (faceAt g).2.2 ≠ (faceAt g).1 := by
  have h := rowsOK_of hg
  simp only [rowsOK, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ## Points and exact coordinates -/

/-- Row `i` of the solid, unsqueezed. -/
noncomputable abbrev spt (i : ℕ) : E3 := solidPoint 1 i

theorem spt_coord (i : ℕ) :
    spt i 0 = ((scI i).1 : ℝ) / 2 ^ 312 ∧ spt i 1 = ((scI i).2.1 : ℝ) / 2 ^ 312 ∧
      spt i 2 = ((scI i).2.2 : ℝ) / 2 ^ 312 := by
  simp only [spt, solidPoint_eq_sqp, sqp_eq, mk3_apply0, mk3_apply1, mk3_apply2, scI]
  push_cast
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem inner_spt (a b c d : ℕ) :
    inner ℝ (spt a - spt b) (spt c - spt d) =
      (dotI (subI (scI a) (scI b)) (subI (scI c) (scI d)) : ℝ) / 2 ^ 624 := by
  rw [inner_eq3]
  simp only [PiLp.sub_apply]
  obtain ⟨a0, a1, a2⟩ := spt_coord a
  obtain ⟨b0, b1, b2⟩ := spt_coord b
  obtain ⟨c0, c1, c2⟩ := spt_coord c
  obtain ⟨d0, d1, d2⟩ := spt_coord d
  rw [a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2]
  simp only [dotI, subI]
  push_cast
  field_simp

theorem normsq_spt (v u : ℕ) : ‖spt u - spt v‖ ^ 2 = (nnI v u : ℝ) / 2 ^ 624 := by
  rw [← real_inner_self_eq_norm_sq, inner_spt]; rfl

theorem spt_ne {a b : ℕ} (ha : a < 276) (hb : b < 276) (h : a ≠ b) : spt a ≠ spt b :=
  fun e => h (geom_solidPoint_injOn one_pos ha hb e)

theorem normsq_pos {a b : ℕ} (ha : a < 276) (hb : b < 276) (h : a ≠ b) : 0 < ‖spt a - spt b‖ ^ 2 := by
  have : spt a - spt b ≠ 0 := sub_ne_zero.2 (spt_ne ha hb h)
  positivity

/-! ## The numbers of a step -/

/-- `x + i y` for the vectors `a = u - v`, `b = w - v`: the planar image of `b` when `a` is laid
along the positive real axis with unit length. -/
@[expose] noncomputable def zv (a b : E3) : ℝ × ℝ :=
  (inner ℝ b a / ‖a‖ ^ 2, Real.sqrt (‖a‖ ^ 2 * ‖b‖ ^ 2 - inner ℝ b a ^ 2) / ‖a‖ ^ 2)

/-- The numbers of the step with rows `v, u, w`. -/
@[expose] noncomputable def zR (v u w : ℕ) : ℝ × ℝ := zv (spt u - spt v) (spt w - spt v)

theorem zv_snd_nonneg (a b : E3) : 0 ≤ (zv a b).2 := by
  unfold zv; positivity

theorem zv_norm {a b : E3} (ha : a ≠ 0) :
    ‖a‖ ^ 2 * ((zv a b).1 ^ 2 + (zv a b).2 ^ 2) = ‖b‖ ^ 2 ∧
      ‖a‖ ^ 2 * (((zv a b).1 - 1) ^ 2 + (zv a b).2 ^ 2) = ‖b - a‖ ^ 2 := by
  have hn : 0 < ‖a‖ ^ 2 := by positivity
  have hcs : inner ℝ b a ^ 2 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    have := real_inner_mul_inner_self_le b a
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    nlinarith
  have hy : (Real.sqrt (‖a‖ ^ 2 * ‖b‖ ^ 2 - inner ℝ b a ^ 2)) ^ 2 =
      ‖a‖ ^ 2 * ‖b‖ ^ 2 - inner ℝ b a ^ 2 := Real.sq_sqrt (by linarith)
  have hsub : ‖b - a‖ ^ 2 = ‖b‖ ^ 2 - 2 * inner ℝ b a + ‖a‖ ^ 2 := norm_sub_sq_real b a
  unfold zv
  simp only
  constructor
  · field_simp
    rw [hy]; ring
  · rw [hsub]
    field_simp
    rw [hy]; ring

/-- The numbers of a step from the integers of the table. -/
theorem zR_eq {v u w : ℕ} (hn : 0 < nnI v u) :
    (zR v u w).1 = (ddI v u w : ℝ) / nnI v u ∧
      (zR v u w).2 = Real.sqrt (ccI v u w) / nnI v u := by
  have hn' : (0 : ℝ) < nnI v u := by exact_mod_cast hn
  have e1 : inner ℝ (spt w - spt v) (spt u - spt v) = (ddI v u w : ℝ) / 2 ^ 624 := by
    rw [inner_spt]; rfl
  have e2 : ‖spt u - spt v‖ ^ 2 = (nnI v u : ℝ) / 2 ^ 624 := normsq_spt v u
  have e3 : ‖spt w - spt v‖ ^ 2 =
      (dotI (subI (scI w) (scI v)) (subI (scI w) (scI v)) : ℝ) / 2 ^ 624 := by
    rw [← real_inner_self_eq_norm_sq, inner_spt]
  unfold zR zv
  simp only
  rw [e1, e2, e3]
  constructor
  · field_simp
  · have hc : (nnI v u : ℝ) / 2 ^ 624 * ((dotI (subI (scI w) (scI v)) (subI (scI w) (scI v)) : ℝ) / 2 ^ 624) -
        ((ddI v u w : ℝ) / 2 ^ 624) ^ 2 = (ccI v u w : ℝ) / (2 ^ 624) ^ 2 := by
      simp only [ccI]; push_cast; field_simp
    rw [hc, Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ (2 ^ 624) ^ 2),
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 ^ 624)]
    field_simp

/-- The table numbers `zx`, `zy` enclose `2 ^ netPrec x` and `2 ^ netPrec y`. -/
theorem z_bounds {i : ℕ} (h2 : 2 ≤ i) (hi : i < nIds) :
    0 < nnI (genAt i).2.2.1 (genAt i).2.2.2.1 ∧
    |Dn * (zR (genAt i).2.2.1 (genAt i).2.2.2.1 (genAt i).2.2.2.2).1 - (zAt i).1| ≤ 1 ∧
      |Dn * (zR (genAt i).2.2.1 (genAt i).2.2.2.1 (genAt i).2.2.2.2).2 - (zAt i).2| ≤ 1 := by
  have h := zOK_of h2 hi
  simp only [zOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hn, hx1⟩, hx2⟩, hy1⟩, hy2⟩ := h
  set v := (genAt i).2.2.1
  set u := (genAt i).2.2.2.1
  set w := (genAt i).2.2.2.2
  set zx := (zAt i).1
  set zy := (zAt i).2
  obtain ⟨ex, ey⟩ := zR_eq (w := w) hn
  have hn' : (0 : ℝ) < nnI v u := by exact_mod_cast hn
  have hD : (2 : ℝ) ^ netPrec = Dn := rfl
  refine ⟨hn, ?_, ?_⟩
  · rw [ex]
    have a1 : (zx : ℝ) * nnI v u ≤ ddI v u w * Dn := by
      rw [← hD]; exact_mod_cast hx1
    have a2 : (ddI v u w : ℝ) * Dn < (zx + 1) * nnI v u := by
      rw [← hD]; exact_mod_cast hx2
    have b1 : (zx : ℝ) ≤ Dn * ((ddI v u w : ℝ) / nnI v u) := by
      rw [mul_div_assoc', le_div_iff₀ hn']; linarith
    have b2 : Dn * ((ddI v u w : ℝ) / nnI v u) < zx + 1 := by
      rw [mul_div_assoc', div_lt_iff₀ hn']; linarith
    rw [abs_le]; constructor <;> linarith
  · rw [ey]
    have hc0 : (0 : ℝ) ≤ ccI v u w := by
      have : (0 : ℤ) ≤ ccI v u w * 2 ^ (2 * netPrec) := by
        have : (0 : ℤ) ≤ (zy : ℤ) * zy * (nnI v u * nnI v u) := by positivity
        linarith
      have h2N : (0 : ℤ) < 2 ^ (2 * netPrec) := by positivity
      have : (0 : ℤ) ≤ ccI v u w := by
        by_contra hneg; push Not at hneg; nlinarith
      exact_mod_cast this
    have hD2 : (2 : ℝ) ^ (2 * netPrec) = Dn ^ 2 := by rw [← hD, ← pow_mul, mul_comm]
    have a1 : ((zy : ℝ) * nnI v u) ^ 2 ≤ ccI v u w * Dn ^ 2 := by
      have : ((zy : ℤ) * zy * (nnI v u * nnI v u) : ℝ) ≤ (ccI v u w * 2 ^ (2 * netPrec) : ℤ) := by
        exact_mod_cast hy1
      push_cast at this; rw [hD2] at this; nlinarith
    have a2 : (ccI v u w : ℝ) * Dn ^ 2 < (((zy : ℝ) + 1) * nnI v u) ^ 2 := by
      have : ((ccI v u w * 2 ^ (2 * netPrec) : ℤ) : ℝ) <
          (((zy : ℤ) + 1) * ((zy : ℤ) + 1) * (nnI v u * nnI v u) : ℤ) := by exact_mod_cast hy2
      push_cast at this; rw [hD2] at this; nlinarith
    have hs : Real.sqrt ((ccI v u w : ℝ) * Dn ^ 2) = Real.sqrt (ccI v u w) * Dn := by
      rw [Real.sqrt_mul hc0, Real.sqrt_sq Dn_pos.le]
    have b1 : (zy : ℝ) * nnI v u ≤ Real.sqrt (ccI v u w) * Dn := by
      rw [← hs]; exact Real.le_sqrt_of_sq_le a1
    have b2 : Real.sqrt (ccI v u w) * Dn < ((zy : ℝ) + 1) * nnI v u := by
      rw [← hs, Real.sqrt_lt' (by positivity)]; exact a2
    have c1 : (zy : ℝ) ≤ Dn * (Real.sqrt (ccI v u w) / nnI v u) := by
      rw [mul_div_assoc', le_div_iff₀ hn']; linarith
    have c2 : Dn * (Real.sqrt (ccI v u w) / nnI v u) < zy + 1 := by
      rw [mul_div_assoc', div_lt_iff₀ hn']; linarith
    rw [abs_le]; constructor <;> linarith

/-! ## Plane positions -/

/-- The plane position of the image id `i`. -/
@[expose] noncomputable def pos : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (‖spt rootRows.2.1 - spt rootRows.1‖, 0)
  | n + 2 =>
    if h : (genAt (n + 2)).1 < n + 2 ∧ (genAt (n + 2)).2.1 < n + 2 then
      cstep (pos (genAt (n + 2)).1) (pos (genAt (n + 2)).2.1)
        (zR (genAt (n + 2)).2.2.1 (genAt (n + 2)).2.2.2.1 (genAt (n + 2)).2.2.2.2)
    else (0, 0)
termination_by i => i
decreasing_by
  · exact h.1
  · exact h.2

theorem gen_lt {i : ℕ} (h2 : 2 ≤ i) (hi : i < nIds) : (genAt i).1 < i ∧ (genAt i).2.1 < i := by
  have h := encOK_of h2 hi
  simp only [encOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2⟩

theorem pos_gen {i : ℕ} (h2 : 2 ≤ i) (hi : i < nIds) :
    pos i = cstep (pos (genAt i).1) (pos (genAt i).2.1)
      (zR (genAt i).2.2.1 (genAt i).2.2.2.1 (genAt i).2.2.2.2) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
  rw [pos, dite_eq_left (gen_lt h2 hi)]

set_option exponentiation.threshold 1024 in
/-- `lenLo` encloses `2 ^ netPrec` times the length of the first edge. -/
theorem len_bounds : (lenLo : ℝ) ≤ Dn * ‖spt rootRows.2.1 - spt rootRows.1‖ ∧
    Dn * ‖spt rootRows.2.1 - spt rootRows.1‖ < lenLo + 1 := by
  obtain ⟨-, -, -, -, -, -, l1, l2⟩ := root_facts
  have hN := normsq_spt rootRows.1 rootRows.2.1
  have hL : 0 ≤ ‖spt rootRows.2.1 - spt rootRows.1‖ := norm_nonneg _
  generalize ‖spt rootRows.2.1 - spt rootRows.1‖ = L at hN hL ⊢
  generalize nnI rootRows.1 rootRows.2.1 = n at hN l1 l2
  have hD2 : (2 : ℝ) ^ (2 * netPrec) = Dn ^ 2 := by rw [← pow_mul, mul_comm]
  have c1 : ((lenLo : ℝ) * 2 ^ 312) ^ 2 ≤ (n : ℝ) * Dn ^ 2 := by
    have : (((lenLo : ℤ) * 2 ^ 312 * ((lenLo : ℤ) * 2 ^ 312) : ℤ) : ℝ) ≤
        ((n * 2 ^ (2 * netPrec) : ℤ) : ℝ) := by exact_mod_cast l1
    push_cast at this; rw [hD2] at this; nlinarith
  have c2 : (n : ℝ) * Dn ^ 2 < (((lenLo : ℝ) + 1) * 2 ^ 312) ^ 2 := by
    have : ((n * 2 ^ (2 * netPrec) : ℤ) : ℝ) <
        ((((lenLo : ℤ) + 1) * 2 ^ 312 * (((lenLo : ℤ) + 1) * 2 ^ 312) : ℤ) : ℝ) := by
      exact_mod_cast l2
    push_cast at this; rw [hD2] at this; nlinarith
  have e : (n : ℝ) * Dn ^ 2 = (Dn * L * 2 ^ 312) ^ 2 := by
    have : L ^ 2 * (2 : ℝ) ^ 624 = n := by rw [hN]; field_simp
    rw [← this]; ring
  rw [e] at c1 c2
  have hpos : 0 ≤ Dn * L * 2 ^ 312 := by have := Dn_pos; positivity
  have d1 : (lenLo : ℝ) * 2 ^ 312 ≤ Dn * L * 2 ^ 312 := (sq_le_sq₀ (by positivity) hpos).1 c1
  have d2 : Dn * L * 2 ^ 312 < ((lenLo : ℝ) + 1) * 2 ^ 312 := (sq_lt_sq₀ hpos (by positivity)).1 c2
  have hp : (0 : ℝ) < 2 ^ 312 := by positivity
  exact ⟨le_of_mul_le_mul_right d1 hp, lt_of_mul_lt_mul_right d2 hp.le⟩

theorem encl_pos : ∀ i, i < nIds → Encl (pos i) (encAt i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    obtain ⟨-, -, -, -, h0, h1, -, -⟩ := root_facts
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | h2
    · rw [h0]; simp [Encl, pos]
    · rw [h1]
      refine ⟨?_, by simp [pos]⟩
      obtain ⟨f1, f2⟩ := len_bounds
      simp only [pos]
      show |Dn * ‖spt rootRows.2.1 - spt rootRows.1‖ - (((lenLo : ℤ) : ℝ))| ≤ ((1 : ℕ) : ℝ)
      rw [Int.cast_natCast, Nat.cast_one, abs_le]
      constructor <;> linarith
    · have hg := gen_lt h2 hi
      have h := encOK_of h2 hi
      simp only [encOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rw [pos_gen h2 hi, h.2]
      obtain ⟨-, zx, zy⟩ := z_bounds h2 hi
      exact encl_step (ih _ hg.1 (by omega)) (ih _ hg.2 (by omega)) zx zy

/-! ## Congruence and orientation of the faces -/

/-- The three edges of face `g` are laid out with their true lengths. -/
@[expose] def IsoF (g : ℕ) : Prop :=
  d2 (pos (imgAt g).1) (pos (imgAt g).2.1) = ‖spt (faceAt g).1 - spt (faceAt g).2.1‖ ^ 2 ∧
  d2 (pos (imgAt g).2.1) (pos (imgAt g).2.2) = ‖spt (faceAt g).2.1 - spt (faceAt g).2.2‖ ^ 2 ∧
  d2 (pos (imgAt g).2.2) (pos (imgAt g).1) = ‖spt (faceAt g).2.2 - spt (faceAt g).1‖ ^ 2

/-- Face `g` is laid out counterclockwise. -/
@[expose] def OriF (g : ℕ) : Prop := 0 ≤ det2 (pos (imgAt g).1) (pos (imgAt g).2.1) (pos (imgAt g).2.2)

theorem norm_sub_sq_comm (a b : E3) : ‖a - b‖ ^ 2 = ‖b - a‖ ^ 2 := by rw [norm_sub_rev]

/-- A step lays out the new corner at its true distances from the hinge. -/
theorem step_iso {i : ℕ} (h2 : 2 ≤ i) (hi : i < nIds)
    (hh : d2 (pos (genAt i).1) (pos (genAt i).2.1) =
      ‖spt (genAt i).2.2.1 - spt (genAt i).2.2.2.1‖ ^ 2) :
    d2 (pos i) (pos (genAt i).1) = ‖spt (genAt i).2.2.2.2 - spt (genAt i).2.2.1‖ ^ 2 ∧
      d2 (pos i) (pos (genAt i).2.1) = ‖spt (genAt i).2.2.2.2 - spt (genAt i).2.2.2.1‖ ^ 2 := by
  obtain ⟨hn, -, -⟩ := z_bounds h2 hi
  set v := (genAt i).2.2.1
  set u := (genAt i).2.2.2.1
  set w := (genAt i).2.2.2.2
  have hne : spt u - spt v ≠ 0 := by
    intro h0
    have : ‖spt u - spt v‖ ^ 2 = 0 := by rw [h0]; simp
    rw [normsq_spt] at this
    have h' : (2 : ℝ) ^ 624 ≠ 0 := by positivity
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · exact absurd (by exact_mod_cast h : nnI v u = 0) hn.ne'
    · exact h' h
  obtain ⟨n1, n2⟩ := zv_norm (b := spt w - spt v) hne
  have hb : spt w - spt v - (spt u - spt v) = spt w - spt u := by abel
  rw [hb] at n2
  rw [pos_gen h2 hi]
  obtain ⟨s1, s2⟩ := step_d2 (pos (genAt i).1) (pos (genAt i).2.1) (zR v u w)
  have hh' : d2 (pos (genAt i).2.1) (pos (genAt i).1) = ‖spt u - spt v‖ ^ 2 := by
    rw [d2_comm, hh, norm_sub_sq_comm]
  rw [s1, s2, hh']
  exact ⟨n1, n2⟩

theorem step_ori {i : ℕ} (h2 : 2 ≤ i) (hi : i < nIds) :
    0 ≤ det2 (pos (genAt i).1) (pos (genAt i).2.1) (pos i) := by
  rw [pos_gen h2 hi, step_det]
  have : 0 ≤ d2 (pos (genAt i).2.1) (pos (genAt i).1) := by unfold d2; positivity
  exact mul_nonneg this (zv_snd_nonneg _ _)

/-- The corner data of a face laid out by the step of the id `c`. -/
theorem rot_cases {F I : ℕ × ℕ × ℕ} {v u w s1 s2 c : ℕ} (h : rotOK F I v u w s1 s2 c = true) :
    (F = (v, u, w) ∧ I = (s1, s2, c)) ∨ (F = (u, w, v) ∧ I = (s2, c, s1)) ∨
      (F = (w, v, u) ∧ I = (c, s1, s2)) := by
  simp only [rotOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem faceOK_facts {g : ℕ} (h1 : 1 ≤ g) (h2 : g < 548) :
    2 < cidAt g ∧ cidAt g < nIds ∧ parAt g < 548 ∧ cidAt (parAt g) < cidAt g ∧
      rotOK (faceAt g) (imgAt g) (genAt (cidAt g)).2.2.1 (genAt (cidAt g)).2.2.2.1
        (genAt (cidAt g)).2.2.2.2 (genAt (cidAt g)).1 (genAt (cidAt g)).2.1 (cidAt g) = true ∧
      tmem (genAt (cidAt g)).2.2.1 (faceAt (parAt g)) ∧ tmem (genAt (cidAt g)).2.2.2.1 (faceAt (parAt g)) ∧
      imgOf (parAt g) (genAt (cidAt g)).2.2.1 = (genAt (cidAt g)).1 ∧
      imgOf (parAt g) (genAt (cidAt g)).2.2.2.1 = (genAt (cidAt g)).2.1 := by
  have h := faceOK_of h1 h2
  simp only [faceOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩ := h
  refine ⟨a1, a2, a3, a4, a5, ?_, ?_, a8, a9⟩
  · rcases a6 with (e | e) | e <;> simp [tmem, e]
  · rcases a7 with (e | e) | e <;> simp [tmem, e]

/-- `imgOf` on the corners of a face with three different rows. -/
theorem imgOf_corners {g : ℕ} (hg : g < 548) :
    imgOf g (faceAt g).1 = (imgAt g).1 ∧ imgOf g (faceAt g).2.1 = (imgAt g).2.1 ∧
      imgOf g (faceAt g).2.2 = (imgAt g).2.2 := by
  obtain ⟨-, -, -, n1, n2, n3⟩ := rows_of hg
  refine ⟨?_, ?_, ?_⟩ <;> simp only [imgOf] <;> split_ifs <;> first | rfl | omega

theorem imgOf_mem (g r : ℕ) :
    imgOf g r = (imgAt g).1 ∨ imgOf g r = (imgAt g).2.1 ∨ imgOf g r = (imgAt g).2.2 := by
  simp only [imgOf]; split_ifs <;> simp

/-- All the corner distances of a congruently laid-out face. -/
theorem iso_corners {g : ℕ} (hg : g < 548) (hI : IsoF g) {a b : ℕ}
    (ha : tmem a (faceAt g)) (hb : tmem b (faceAt g)) :
    d2 (pos (imgOf g a)) (pos (imgOf g b)) = ‖spt a - spt b‖ ^ 2 := by
  obtain ⟨c1, c2, c3⟩ := imgOf_corners hg
  obtain ⟨i1, i2, i3⟩ := hI
  have z : ∀ x : ℝ × ℝ, d2 x x = 0 := fun x => by simp [d2]
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp only [c1, c2, c3, z, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] <;>
    first
    | assumption
    | rwa [d2_comm, norm_sub_sq_comm]

theorem iso_face : ∀ g, g < 548 → IsoF g := by
  suffices H : ∀ n, ∀ g, g < 548 → cidAt g = n → IsoF g from fun g hg => H _ g hg rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g hg hc
    obtain ⟨r0, i0, c0, gen2, -, -, -, -⟩ := root_facts
    by_cases g0 : g = 0
    · subst g0
      have hp2 : pos 2 = cstep (pos 0) (pos 1) (zR rootRows.1 rootRows.2.1 rootRows.2.2) := by
        rw [pos_gen (le_refl 2) (by rw [nIds_eq]; omega), gen2]
      have h01 : d2 (pos 0) (pos 1) = ‖spt rootRows.1 - spt rootRows.2.1‖ ^ 2 := by
        simp only [pos, d2]; rw [norm_sub_sq_comm]; ring
      have hs := step_iso (i := 2) (le_refl 2) (by rw [nIds_eq]; omega) (by rw [gen2]; exact h01)
      rw [gen2] at hs
      unfold IsoF
      rw [r0, i0]
      refine ⟨h01, ?_, ?_⟩
      · rw [d2_comm, hs.2, norm_sub_sq_comm]
      · exact hs.1
    · obtain ⟨c2, cn, fl, cf, rot, mv, mu, iv, iu⟩ := faceOK_facts (by omega) hg
      set c := cidAt g
      set f := parAt g
      set s1 := (genAt c).1
      set s2 := (genAt c).2.1
      set v := (genAt c).2.2.1
      set u := (genAt c).2.2.2.1
      set w := (genAt c).2.2.2.2
      have hf : IsoF f := ih _ (by omega) f fl rfl
      have hh : d2 (pos s1) (pos s2) = ‖spt v - spt u‖ ^ 2 := by
        have := iso_corners fl hf mv mu
        rwa [iv, iu] at this
      obtain ⟨e1, e2⟩ := step_iso (i := c) (by omega) cn hh
      have e3 : d2 (pos s2) (pos c) = ‖spt u - spt w‖ ^ 2 := by
        rw [d2_comm, e2, norm_sub_sq_comm]
      have e4 : d2 (pos c) (pos s1) = ‖spt w - spt v‖ ^ 2 := e1
      unfold IsoF
      rcases rot_cases rot with ⟨hF, hI⟩ | ⟨hF, hI⟩ | ⟨hF, hI⟩ <;> rw [hF, hI] <;> simp only
      · exact ⟨hh, e3, e4⟩
      · exact ⟨e3, e4, hh⟩
      · exact ⟨e4, hh, e3⟩

theorem ori_face {g : ℕ} (hg : g < 548) : OriF g := by
  obtain ⟨r0, i0, c0, gen2, -, -, -, -⟩ := root_facts
  by_cases g0 : g = 0
  · subst g0
    unfold OriF; rw [i0]
    have := step_ori (i := 2) (le_refl 2) (by rw [nIds_eq]; omega)
    rwa [gen2] at this
  · obtain ⟨c2, cn, -, -, rot, -, -, -, -⟩ := faceOK_facts (by omega) hg
    have h := step_ori (i := cidAt g) (by omega) cn
    unfold OriF
    rcases rot_cases rot with ⟨-, hI⟩ | ⟨-, hI⟩ | ⟨-, hI⟩ <;> rw [hI] <;> simp only
    · exact h
    · rw [det2_rot]; exact h
    · rw [← det2_rot]; exact h

/-- The image ids of face `g` are ids of the layout. -/
theorem img_lt {g : ℕ} (hg : g < 548) :
    (imgAt g).1 < nIds ∧ (imgAt g).2.1 < nIds ∧ (imgAt g).2.2 < nIds := by
  obtain ⟨-, i0, -, -, -, -, -, -⟩ := root_facts
  by_cases g0 : g = 0
  · subst g0; rw [i0, nIds_eq]; norm_num
  · obtain ⟨c2, cn, -, -, rot, -, -, -, -⟩ := faceOK_facts (by omega) hg
    have hl := gen_lt (i := cidAt g) (by omega) cn
    rcases rot_cases rot with ⟨-, hI⟩ | ⟨-, hI⟩ | ⟨-, hI⟩ <;> rw [hI] <;> simp only <;> omega

/-- The two ends of an edge of a face are laid out at different points. -/
theorem pos_ne {g : ℕ} (hg : g < 548) :
    pos (imgAt g).1 ≠ pos (imgAt g).2.1 ∧ pos (imgAt g).2.1 ≠ pos (imgAt g).2.2 ∧
      pos (imgAt g).2.2 ≠ pos (imgAt g).1 := by
  obtain ⟨a, b, c, n1, n2, n3⟩ := rows_of hg
  obtain ⟨i1, i2, i3⟩ := iso_face g hg
  have z : ∀ x y : ℝ × ℝ, x = y → d2 x y = 0 := fun x y h => by subst h; simp [d2]
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have := normsq_pos a b n1; rw [← i1, z _ _ e] at this; exact lt_irrefl _ this
  · have := normsq_pos b c n2; rw [← i2, z _ _ e] at this; exact lt_irrefl _ this
  · have := normsq_pos c a n3; rw [← i3, z _ _ e] at this; exact lt_irrefl _ this

/-! ## The development -/

/-- Row number of a point of the solid. -/
@[expose] noncomputable def rowIdx (p : E3) : ℕ :=
  open Classical in if h : ∃ i, i < 276 ∧ spt i = p then Classical.choose h else 0

/-- Face number of a face of the solid. -/
@[expose] noncomputable def faceIdx (T : Finset E3) : ℕ :=
  open Classical in if h : ∃ g, g < 548 ∧ faceSet 1 (faceAt g) = T then Classical.choose h else 0

/-- The development: corner `p` of face `T` goes to the position of its image id. -/
@[expose] noncomputable def netMap (T : Finset E3) (p : E3) : E2 :=
  P2 (pos (imgOf (faceIdx T) (rowIdx p))).1 (pos (imgOf (faceIdx T) (rowIdx p))).2

theorem rowIdx_spt {i : ℕ} (hi : i < 276) : rowIdx (spt i) = i := by
  have h : ∃ j, j < 276 ∧ spt j = spt i := ⟨i, hi, rfl⟩
  unfold rowIdx
  rw [dite_eq_left h]
  obtain ⟨hj, e⟩ := Classical.choose_spec h
  exact geom_solidPoint_injOn one_pos hj hi e

theorem faceSet_inj {g g' : ℕ} (hg : g < 548) (hg' : g' < 548)
    (h : faceSet 1 (faceAt g) = faceSet 1 (faceAt g')) : g = g' := by
  have hlt : ∀ {F : ℕ × ℕ × ℕ}, F ∈ solidFaces → F.1 < 276 ∧ F.2.1 < 276 ∧ F.2.2 < 276 :=
    fun hF => solidFaces_lt hF
  have key : ∀ {a b : ℕ}, a < 548 → b < 548 → a < b →
      faceSet 1 (faceAt a) = faceSet 1 (faceAt b) → False := by
    intro a b ha hb hab e
    have hp := List.pairwise_iff_getElem.1 solidFaces_pairwise a b
      (by rw [solidFaces_length]; exact ha) (by rw [solidFaces_length]; exact hb) hab
    rw [faceAt_eq ha, faceAt_eq hb] at e
    exact hp (tmem_of_faceSet_eq one_pos (hlt (List.getElem_mem _)) (hlt (List.getElem_mem _)) e)
  rcases lt_trichotomy g g' with l | e | l
  · exact (key hg hg' l h).elim
  · exact e
  · exact (key hg' hg l h.symm).elim

theorem faceIdx_face {g : ℕ} (hg : g < 548) : faceIdx (faceSet 1 (faceAt g)) = g := by
  have h : ∃ g', g' < 548 ∧ faceSet 1 (faceAt g') = faceSet 1 (faceAt g) := ⟨g, hg, rfl⟩
  unfold faceIdx
  rw [dite_eq_left h]
  obtain ⟨hj, e⟩ := Classical.choose_spec h
  exact faceSet_inj hj hg e

theorem netMap_face {g a : ℕ} (hg : g < 548) (ha : a < 276) :
    netMap (faceSet 1 (faceAt g)) (spt a) = P2 (pos (imgOf g a)).1 (pos (imgOf g a)).2 := by
  simp only [netMap, faceIdx_face hg, rowIdx_spt ha]

theorem mem_face {g : ℕ} {x : E3} (hx : x ∈ faceSet 1 (faceAt g)) :
    ∃ a, tmem a (faceAt g) ∧ x = spt a := by
  rw [mem_faceSet] at hx
  rcases hx with e | e | e
  · exact ⟨_, Or.inl rfl, e⟩
  · exact ⟨_, Or.inr (Or.inl rfl), e⟩
  · exact ⟨_, Or.inr (Or.inr rfl), e⟩

theorem tmem_lt {g a : ℕ} (hg : g < 548) (ha : tmem a (faceAt g)) : a < 276 := by
  obtain ⟨h1, h2, h3, -⟩ := rows_of hg
  rcases ha with rfl | rfl | rfl <;> assumption

theorem tmem_face {g a : ℕ} (ha : tmem a (faceAt g)) : spt a ∈ faceSet 1 (faceAt g) := by
  rw [mem_faceSet]
  rcases ha with rfl | rfl | rfl <;> simp

theorem mem_allFaces_iff {T : Finset E3} : T ∈ allFaces 1 ↔ ∃ g, g < 548 ∧ faceSet 1 (faceAt g) = T := by
  rw [mem_allFaces]
  constructor
  · rintro ⟨F, hF, rfl⟩
    obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hF
    refine ⟨g, by rw [← solidFaces_length]; exact hg, ?_⟩
    rw [faceAt_eq (by rw [← solidFaces_length]; exact hg)]
  · rintro ⟨g, hg, rfl⟩
    exact ⟨_, faceAt_mem hg, rfl⟩

theorem net_isDevelopment : IsDevelopment (allFaces 1) netMap := by
  intro T hT p hp q hq
  obtain ⟨g, hg, rfl⟩ := mem_allFaces_iff.1 hT
  obtain ⟨a, ha, rfl⟩ := mem_face hp
  obtain ⟨b, hb, rfl⟩ := mem_face hq
  rw [netMap_face hg (tmem_lt hg ha), netMap_face hg (tmem_lt hg hb)]
  apply dist_eq_of_sq dist_nonneg dist_nonneg
  rw [dist_sq_E2, dist_eq_norm]
  simp only [P2_0, P2_1]
  exact iso_corners hg (iso_face g hg) ha hb

/-- Hinged faces along the cut tree. -/
theorem hinged_parent {g : ℕ} (h1 : 1 ≤ g) (hg : g < 548) :
    Hinged netMap (faceSet 1 (faceAt g)) (faceSet 1 (faceAt (parAt g))) := by
  obtain ⟨c2, cn, fl, -, rot, mv, mu, iv, iu⟩ := faceOK_facts h1 hg
  obtain ⟨hn, -, -⟩ := z_bounds (i := cidAt g) (by omega) cn
  set c := cidAt g
  set v := (genAt c).2.2.1
  set u := (genAt c).2.2.2.1
  obtain ⟨-, -, -, n1, n2, n3⟩ := rows_of hg
  have hv : tmem v (faceAt g) ∧ tmem u (faceAt g) ∧ imgOf g v = (genAt c).1 ∧
      imgOf g u = (genAt c).2.1 := by
    rcases rot_cases rot with ⟨hF, hI⟩ | ⟨hF, hI⟩ | ⟨hF, hI⟩ <;>
      rw [hF] at n1 n2 n3 <;> simp only at n1 n2 n3 <;>
      refine ⟨by simp [tmem, hF], by simp [tmem, hF], ?_, ?_⟩ <;>
      simp only [imgOf, hF, hI] <;> split_ifs <;> first | rfl | omega
  obtain ⟨gv, gu, giv, giu⟩ := hv
  have hvu : v ≠ u := by
    intro e
    have : nnI v u = 0 := by rw [e]; simp [nnI, dotI, subI]
    omega
  refine ⟨spt v, spt u, spt_ne (tmem_lt hg gv) (tmem_lt hg gu) hvu, tmem_face gv, tmem_face gu,
    tmem_face mv, tmem_face mu, ?_, ?_⟩
  · rw [netMap_face hg (tmem_lt hg gv), netMap_face fl (tmem_lt fl mv), giv, iv]
  · rw [netMap_face hg (tmem_lt hg gu), netMap_face fl (tmem_lt fl mu), giu, iu]

theorem reach_root : ∀ g, g < 548 →
    Relation.ReflTransGen (fun A B => A ∈ allFaces 1 ∧ B ∈ allFaces 1 ∧ Hinged netMap A B)
      (faceSet 1 (faceAt g)) (faceSet 1 (faceAt 0)) := by
  suffices H : ∀ n, ∀ g, g < 548 → cidAt g = n →
      Relation.ReflTransGen (fun A B => A ∈ allFaces 1 ∧ B ∈ allFaces 1 ∧ Hinged netMap A B)
        (faceSet 1 (faceAt g)) (faceSet 1 (faceAt 0)) from fun g hg => H _ g hg rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g hg hc
    by_cases g0 : g = 0
    · subst g0; exact .refl
    · obtain ⟨-, -, fl, cf, -⟩ := faceOK_facts (by omega) hg
      exact .head ⟨mem_allFaces_iff.2 ⟨g, hg, rfl⟩, mem_allFaces_iff.2 ⟨_, fl, rfl⟩,
        hinged_parent (by omega) hg⟩ (ih _ (by omega) _ fl rfl)

theorem net_isConnected : IsConnected (allFaces 1) netMap := by
  intro T hT T' hT'
  obtain ⟨g, hg, rfl⟩ := mem_allFaces_iff.1 hT
  obtain ⟨g', hg', rfl⟩ := mem_allFaces_iff.1 hT'
  refine (reach_root g hg).trans (rtg_symm ?_ (reach_root g' hg'))
  rintro A B ⟨hA, hB, h⟩
  exact ⟨hB, hA, hingedSymm h⟩

/-! ## Separation -/

theorem tile_sub {g : ℕ} (hg : g < 548) {H : Set E2} (hH : Convex ℝ H)
    (h : ∀ i, (i = (imgAt g).1 ∨ i = (imgAt g).2.1 ∨ i = (imgAt g).2.2) → P2 (pos i).1 (pos i).2 ∈ H) :
    tile netMap (faceSet 1 (faceAt g)) ⊆ H := by
  apply convexHull_min _ hH
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha, rfl⟩ := mem_face (Finset.mem_coe.1 hx)
  rw [netMap_face hg (tmem_lt hg ha)]
  exact h _ (imgOf_mem g a)

/-- A line that leaves face `g` on its closed left side and face `g'` on its closed right side. -/
theorem disj_of_line {g g' : ℕ} (hg : g < 548) (hg' : g' < 548) {P Q : ℝ × ℝ} (hPQ : P ≠ Q)
    (hA : ∀ i, (i = (imgAt g).1 ∨ i = (imgAt g).2.1 ∨ i = (imgAt g).2.2) → 0 ≤ det2 P Q (pos i))
    (hB : ∀ i, (i = (imgAt g').1 ∨ i = (imgAt g').2.1 ∨ i = (imgAt g').2.2) → det2 P Q (pos i) ≤ 0) :
    ¬ (interior (tile netMap (faceSet 1 (faceAt g))) ∩
        interior (tile netMap (faceSet 1 (faceAt g')))).Nonempty := by
  set a := -(Q.2 - P.2)
  set b := Q.1 - P.1
  set c := a * P.1 + b * P.2
  have hL : ∀ z : ℝ × ℝ, det2 P Q z = a * z.1 + b * z.2 - c := fun z => by
    simp only [det2, a, b, c]; ring
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hc; push Not at hc
    apply hPQ
    have h1 : Q.2 = P.2 := by linarith [hc.1]
    have h2 : Q.1 = P.1 := by linarith [hc.2]
    exact Prod.ext h2.symm h1.symm
  have tB : tile netMap (faceSet 1 (faceAt g')) ⊆ {p : E2 | a * p 0 + b * p 1 ≤ c} := by
    apply tile_sub hg' (convex_le a b c)
    intro i hi
    have := hB i hi; rw [hL] at this
    simp only [Set.mem_ofPred_eq, P2_0, P2_1]; linarith
  have tA : tile netMap (faceSet 1 (faceAt g)) ⊆ {p : E2 | c ≤ a * p 0 + b * p 1} := by
    apply tile_sub hg (convex_ge a b c)
    intro i hi
    have := hA i hi; rw [hL] at this
    simp only [Set.mem_ofPred_eq, P2_0, P2_1]; linarith
  rw [Set.inter_comm]
  exact interiors_disjoint a b c hab tB tA

/-- A vertical line `x = c`: face `g` on the left, face `g'` on the right. -/
theorem disj_of_x {g g' : ℕ} (hg : g < 548) (hg' : g' < 548) (c : ℝ)
    (hA : ∀ i, (i = (imgAt g).1 ∨ i = (imgAt g).2.1 ∨ i = (imgAt g).2.2) → (pos i).1 ≤ c)
    (hB : ∀ i, (i = (imgAt g').1 ∨ i = (imgAt g').2.1 ∨ i = (imgAt g').2.2) → c ≤ (pos i).1) :
    ¬ (interior (tile netMap (faceSet 1 (faceAt g))) ∩
        interior (tile netMap (faceSet 1 (faceAt g')))).Nonempty := by
  have tA : tile netMap (faceSet 1 (faceAt g)) ⊆ {p : E2 | 1 * p 0 + 0 * p 1 ≤ c} := by
    apply tile_sub hg (convex_le 1 0 c)
    intro i hi; simp only [Set.mem_ofPred_eq, P2_0, P2_1]; linarith [hA i hi]
  have tB : tile netMap (faceSet 1 (faceAt g')) ⊆ {p : E2 | c ≤ 1 * p 0 + 0 * p 1} := by
    apply tile_sub hg' (convex_ge 1 0 c)
    intro i hi; simp only [Set.mem_ofPred_eq, P2_0, P2_1]; linarith [hB i hi]
  exact interiors_disjoint 1 0 c (Or.inl one_ne_zero) tA tB

/-- A horizontal line `y = c`: face `g` below, face `g'` above. -/
theorem disj_of_y {g g' : ℕ} (hg : g < 548) (hg' : g' < 548) (c : ℝ)
    (hA : ∀ i, (i = (imgAt g).1 ∨ i = (imgAt g).2.1 ∨ i = (imgAt g).2.2) → (pos i).2 ≤ c)
    (hB : ∀ i, (i = (imgAt g').1 ∨ i = (imgAt g').2.1 ∨ i = (imgAt g').2.2) → c ≤ (pos i).2) :
    ¬ (interior (tile netMap (faceSet 1 (faceAt g))) ∩
        interior (tile netMap (faceSet 1 (faceAt g')))).Nonempty := by
  have tA : tile netMap (faceSet 1 (faceAt g)) ⊆ {p : E2 | 0 * p 0 + 1 * p 1 ≤ c} := by
    apply tile_sub hg (convex_le 0 1 c)
    intro i hi; simp only [Set.mem_ofPred_eq, P2_0, P2_1]; linarith [hA i hi]
  have tB : tile netMap (faceSet 1 (faceAt g')) ⊆ {p : E2 | c ≤ 0 * p 0 + 1 * p 1} := by
    apply tile_sub hg' (convex_ge 0 1 c)
    intro i hi; simp only [Set.mem_ofPred_eq, P2_0, P2_1]; linarith [hB i hi]
  exact interiors_disjoint 0 1 c (Or.inr one_ne_zero) tA tB

theorem encl_img {g i : ℕ} (hg : g < 548)
    (hi : i = (imgAt g).1 ∨ i = (imgAt g).2.1 ∨ i = (imgAt g).2.2) : Encl (pos i) (encAt i) := by
  obtain ⟨l1, l2, l3⟩ := img_lt hg
  apply encl_pos
  rcases hi with rfl | rfl | rfl <;> assumption

/-- A corner that passes `cornerOK` is an end of the edge or lies on the open right side. -/
theorem cornerOK_strict {p q r : ℕ} (hp : p < nIds) (hq : q < nIds) (hr : r < nIds)
    (h : cornerOK (p, encAt p) (q, encAt q) (r, encAt r) = true) :
    r = p ∨ r = q ∨ det2 (pos p) (pos q) (pos r) < 0 := by
  simp only [cornerOK, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (det_lt_of_UB (encl_pos p hp) (encl_pos q hq) (encl_pos r hr) h))

/-- A corner that passes `cornerOK` lies on the closed right side. -/
theorem cornerOK_sound {p q r : ℕ} (hp : p < nIds) (hq : q < nIds) (hr : r < nIds)
    (h : cornerOK (p, encAt p) (q, encAt q) (r, encAt r) = true) :
    det2 (pos p) (pos q) (pos r) ≤ 0 := by
  rcases cornerOK_strict hp hq hr h with rfl | rfl | h
  · rw [det2_left]
  · rw [det2_right]
  · exact h.le

theorem edgeOK_sound {g' p q : ℕ} (hg' : g' < 548) (hp : p < nIds) (hq : q < nIds)
    (h : edgeOK (p, encAt p) (q, encAt q) (recOf g').1 = true) :
    ∀ i, (i = (imgAt g').1 ∨ i = (imgAt g').2.1 ∨ i = (imgAt g').2.2) → det2 (pos p) (pos q) (pos i) ≤ 0 := by
  obtain ⟨l1, l2, l3⟩ := img_lt hg'
  simp only [edgeOK, recOf, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rintro i (rfl | rfl | rfl)
  · exact cornerOK_sound hp hq l1 h1
  · exact cornerOK_sound hp hq l2 h2
  · exact cornerOK_sound hp hq l3 h3

theorem disj_of_sepBy {g g' : ℕ} (hg : g < 548) (hg' : g' < 548)
    (h : sepBy (recOf g).1 (recOf g').1 = true) :
    ¬ (interior (tile netMap (faceSet 1 (faceAt g))) ∩
        interior (tile netMap (faceSet 1 (faceAt g')))).Nonempty := by
  obtain ⟨l1, l2, l3⟩ := img_lt hg
  obtain ⟨n1, n2, n3⟩ := pos_ne hg
  have ho : OriF g := ori_face hg
  unfold OriF at ho
  set I := imgAt g
  have hdef : (recOf g).1 = ((I.1, encAt I.1), (I.2.1, encAt I.2.1), (I.2.2, encAt I.2.2)) := rfl
  rw [hdef] at h
  simp only [sepBy, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · refine disj_of_line hg hg' n1 ?_ (edgeOK_sound hg' l1 l2 h)
    rintro i (rfl | rfl | rfl)
    · rw [det2_left]
    · rw [det2_right]
    · exact ho
  · refine disj_of_line hg hg' n2 ?_ (edgeOK_sound hg' l2 l3 h)
    rintro i (rfl | rfl | rfl)
    · rw [det2_rot]; exact ho
    · rw [det2_left]
    · rw [det2_right]
  · refine disj_of_line hg hg' n3 ?_ (edgeOK_sound hg' l3 l1 h)
    rintro i (rfl | rfl | rfl)
    · rw [det2_right]
    · rw [← det2_rot]; exact ho
    · rw [det2_left]

/-- Box bounds of the record of face `g`. -/
theorem box_bounds {g : ℕ} (hg : g < 548) :
    ∀ i, (i = (imgAt g).1 ∨ i = (imgAt g).2.1 ∨ i = (imgAt g).2.2) →
      Dn * (pos i).1 ≤ (recOf g).2.1 ∧ ((recOf g).2.2.1 : ℝ) ≤ Dn * (pos i).1 ∧
      Dn * (pos i).2 ≤ (recOf g).2.2.2.1 ∧ ((recOf g).2.2.2.2 : ℝ) ≤ Dn * (pos i).2 := by
  intro i hi
  obtain ⟨ex, ey⟩ := encl_img hg hi
  rw [abs_le] at ex ey
  set I := imgAt g
  have hdef : (recOf g).2 =
      (max (max ((encAt I.1).1 + (encAt I.1).2.2) ((encAt I.2.1).1 + (encAt I.2.1).2.2))
          ((encAt I.2.2).1 + (encAt I.2.2).2.2),
       min (min ((encAt I.1).1 - (encAt I.1).2.2) ((encAt I.2.1).1 - (encAt I.2.1).2.2))
          ((encAt I.2.2).1 - (encAt I.2.2).2.2),
       max (max ((encAt I.1).2.1 + (encAt I.1).2.2) ((encAt I.2.1).2.1 + (encAt I.2.1).2.2))
          ((encAt I.2.2).2.1 + (encAt I.2.2).2.2),
       min (min ((encAt I.1).2.1 - (encAt I.1).2.2) ((encAt I.2.1).2.1 - (encAt I.2.1).2.2))
          ((encAt I.2.2).2.1 - (encAt I.2.2).2.2)) := rfl
  have k1 : (encAt i).1 + (encAt i).2.2 ≤ (recOf g).2.1 := by
    rw [hdef]; dsimp only; rcases hi with rfl | rfl | rfl <;> simp
  have k2 : (recOf g).2.2.1 ≤ (encAt i).1 - (encAt i).2.2 := by
    rw [hdef]; dsimp only; rcases hi with rfl | rfl | rfl <;> simp
  have k3 : (encAt i).2.1 + (encAt i).2.2 ≤ (recOf g).2.2.2.1 := by
    rw [hdef]; dsimp only; rcases hi with rfl | rfl | rfl <;> simp
  have k4 : (recOf g).2.2.2.2 ≤ (encAt i).2.1 - (encAt i).2.2 := by
    rw [hdef]; dsimp only; rcases hi with rfl | rfl | rfl <;> simp
  have c1 := (Int.cast_le (R := ℝ)).2 k1
  have c2 := (Int.cast_le (R := ℝ)).2 k2
  have c3 := (Int.cast_le (R := ℝ)).2 k3
  have c4 := (Int.cast_le (R := ℝ)).2 k4
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast] at c1 c2 c3 c4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Faces whose records pass `pairOK` have disjoint interiors. -/
theorem disjoint_of_pairOK {g g' : ℕ} (hg : g < 548) (hg' : g' < 548)
    (h : pairOK (recOf g) (recOf g') = true) :
    ¬ (interior (tile netMap (faceSet 1 (faceAt g))) ∩
        interior (tile netMap (faceSet 1 (faceAt g')))).Nonempty := by
  have bA := box_bounds hg
  have bB := box_bounds hg'
  have hD := Dn_pos
  simp only [pairOK, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · refine disj_of_x hg hg' (((recOf g).2.1 : ℝ) / Dn) (fun i hi => ?_) (fun i hi => ?_)
    · rw [le_div_iff₀ hD]; linarith [(bA i hi).1]
    · rw [div_le_iff₀ hD]
      have : ((recOf g).2.1 : ℝ) ≤ (recOf g').2.2.1 := by exact_mod_cast h.le
      linarith [(bB i hi).2.1]
  · rw [Set.inter_comm]
    refine disj_of_x hg' hg (((recOf g').2.1 : ℝ) / Dn) (fun i hi => ?_) (fun i hi => ?_)
    · rw [le_div_iff₀ hD]; linarith [(bB i hi).1]
    · rw [div_le_iff₀ hD]
      have : ((recOf g').2.1 : ℝ) ≤ (recOf g).2.2.1 := by exact_mod_cast h.le
      linarith [(bA i hi).2.1]
  · refine disj_of_y hg hg' (((recOf g).2.2.2.1 : ℝ) / Dn) (fun i hi => ?_) (fun i hi => ?_)
    · rw [le_div_iff₀ hD]; linarith [(bA i hi).2.2.1]
    · rw [div_le_iff₀ hD]
      have : ((recOf g).2.2.2.1 : ℝ) ≤ (recOf g').2.2.2.2 := by exact_mod_cast h.le
      linarith [(bB i hi).2.2.2]
  · rw [Set.inter_comm]
    refine disj_of_y hg' hg (((recOf g').2.2.2.1 : ℝ) / Dn) (fun i hi => ?_) (fun i hi => ?_)
    · rw [le_div_iff₀ hD]; linarith [(bB i hi).2.2.1]
    · rw [div_le_iff₀ hD]
      have : ((recOf g').2.2.2.1 : ℝ) ≤ (recOf g).2.2.2.2 := by exact_mod_cast h.le
      linarith [(bA i hi).2.2.2]
  · exact disj_of_sepBy hg hg' h
  · rw [Set.inter_comm]; exact disj_of_sepBy hg' hg h

end Nets
end FlatDurer
