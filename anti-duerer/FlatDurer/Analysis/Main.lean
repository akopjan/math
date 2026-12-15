module

public import FlatDurer.Analysis.Core
public import FlatDurer.Analysis.CellsData

public section

/-!
# Analysis: `cell_overlap_of_forest`

The cells of the solid in template coordinates, and the final statement.
-/

namespace FlatDurer
namespace Analysis

open Complex

set_option exponentiation.threshold 2000

/-- Height parameters of cell `k`. -/
@[expose] noncomputable def cellHP (k : ℕ) : HParams :=
  match k with
  | 0 => ⟨0, 0, 0, -1, Or.inr rfl, by norm_num⟩
  | 1 => ⟨1, -1, -1, -1, Or.inr rfl, by norm_num⟩
  | _ => ⟨0, 0, 1, 1, Or.inl rfl, by norm_num⟩


theorem solidPoint_apply (s : ℝ) (n : ℕ) :
    solidPoint s n 0 = ((solidRow n).1 : ℝ) / 2 ^ 168 ∧
    solidPoint s n 1 = ((solidRow n).2.1 : ℝ) / 2 ^ 168 ∧
    solidPoint s n 2 = s * (((solidRow n).2.2 : ℝ) / 2 ^ 312) := by
  simp only [solidPoint, squeeze, rowPoint, e₃]
  refine ⟨?_, ?_, ?_⟩ <;> simp [EuclideanSpace.inner_single_left] <;> ring

theorem cell_coords {k : ℕ} (hk : k < 4) (s : ℝ) {i : ℕ} (hi : i < 71) :
    ((k = 0 ∨ k = 1 ∨ k = 2) ∨ k = 3) ∧
    (k = 0 → solidPoint s (cellIndex k i) 0 = (Pc i).re ∧ solidPoint s (cellIndex k i) 1 = (Pc i).im) ∧
    (k = 1 → solidPoint s (cellIndex k i) 0 = 1 - (Pc i).im ∧
      solidPoint s (cellIndex k i) 1 = 1 - (Pc i).re) ∧
    (k = 2 → solidPoint s (cellIndex k i) 0 = 1 - (Pc i).re ∧
      solidPoint s (cellIndex k i) 1 = (Pc i).im) ∧
    (k = 3 → solidPoint s (cellIndex k i) 0 = (Pc i).im ∧
      solidPoint s (cellIndex k i) 1 = 1 - (Pc i).re) ∧
    solidPoint s (cellIndex k i) 2 = s * (cellHP k).H i := by
  obtain ⟨h0, h1, h2⟩ := solidPoint_apply s (cellIndex k i)
  rw [cell_rows k hk i hi] at h0 h1 h2
  rw [h0, h1, h2, Pc_re, Pc_im]
  have n168 : ((0x1000000000000000000000000000000000000000000 : ℤ) : ℝ) = 2 ^ 168 := by norm_num
  have m144 : ((0x1000000000000000000000000000000000000 : ℤ) : ℝ) = 2 ^ 144 := by norm_num
  interval_cases k <;>
    simp only [cellRow, cellHP, HParams.H, tP, tZ, cH, Int.cast_sub, Int.cast_mul, Int.cast_neg,
      n168, m144, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat] <;>
    norm_num <;> ring_nf <;> simp

/-- Squared 3D distances in cell `k` in template coordinates. -/
theorem cell_dist_sq {k : ℕ} (hk : k < 4) (s : ℝ) {i j : ℕ} (hi : i < 71) (hj : j < 71) :
    dist (solidPoint s (cellIndex k i)) (solidPoint s (cellIndex k j)) ^ 2 =
      normSq (Pc i - Pc j) + s ^ 2 * ((cellHP k).H i - (cellHP k).H j) ^ 2 := by
  obtain ⟨hk', ci0, ci1, ci2, ci3, ciz⟩ := cell_coords hk s hi
  obtain ⟨-, cj0, cj1, cj2, cj3, cjz⟩ := cell_coords hk s hj
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]
  rw [ciz, cjz, normSq_apply, sub_re, sub_im]
  rcases hk' with (rfl | rfl | rfl) | rfl
  · rw [(ci0 rfl).1, (ci0 rfl).2, (cj0 rfl).1, (cj0 rfl).2]; ring
  · rw [(ci1 rfl).1, (ci1 rfl).2, (cj1 rfl).1, (cj1 rfl).2]; ring
  · rw [(ci2 rfl).1, (ci2 rfl).2, (cj2 rfl).1, (cj2 rfl).2]; ring
  · rw [(ci3 rfl).1, (ci3 rfl).2, (cj3 rfl).1, (cj3 rfl).2]; ring

/-- Different template rows give different points of cell `k`. -/
theorem cell_point_inj {k : ℕ} (hk : k < 4) (s : ℝ) {i j : ℕ} (hi : i < 71) (hj : j < 71)
    (h : solidPoint s (cellIndex k i) = solidPoint s (cellIndex k j)) : i = j := by
  obtain ⟨hk', ci0, ci1, ci2, ci3, -⟩ := cell_coords hk s hi
  obtain ⟨-, cj0, cj1, cj2, cj3, -⟩ := cell_coords hk s hj
  have h0 := congrArg (fun q : E3 => q 0) h
  have h1 := congrArg (fun q : E3 => q 1) h
  simp only at h0 h1
  apply Pc_inj hi hj
  apply Complex.ext
  · rcases hk' with (rfl | rfl | rfl) | rfl
    · rw [(ci0 rfl).1, (cj0 rfl).1] at h0; exact h0
    · rw [(ci1 rfl).2, (cj1 rfl).2] at h1; linarith
    · rw [(ci2 rfl).1, (cj2 rfl).1] at h0; linarith
    · rw [(ci3 rfl).2, (cj3 rfl).2] at h1; linarith
  · rcases hk' with (rfl | rfl | rfl) | rfl
    · rw [(ci0 rfl).2, (cj0 rfl).2] at h1; exact h1
    · rw [(ci1 rfl).1, (cj1 rfl).1] at h0; linarith
    · rw [(ci2 rfl).2, (cj2 rfl).2] at h1; exact h1
    · rw [(ci3 rfl).1, (cj3 rfl).1] at h0; exact h0

/-- The corners of a face are the two ends of any of its directed edges and the third vertex. -/
theorem tmem_of_dedge {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) {u v : ℕ}
    (h : hasDEdge f u v = true) {i : ℕ} (hi : tmem i f) : i = u ∨ i = v ∨ i = succIn v f :=
  (face_rot_iff hf h (fun a b c => i = a ∨ i = b ∨ i = c) (fun a b c => by tauto)).mp hi

end Analysis

open Analysis in
/-- `Analysis`: the statement `cell_overlap_of_forest`. -/
theorem ana_cell_overlap_of_forest (k : ℕ) (hk : k < 4) {s : ℝ} (hs0 : 0 < s)
    (hs : s ≤ (1 / 2 : ℝ) ^ 32768) (φ : Finset E3 → E3 → E2)
    (hdev : IsDevelopment (cellFaces k s) φ) (par : ℕ → ℕ) (hpar : IsRimForest par)
    (hhinge : ∀ u v, tIntEdgeB u v = true → ¬ IsParentEdge par u v → HingedCellEdge k s φ u v)
    (hwit : (∃ x, tInterior x ∧ edgeScore par x < 0) ∨ hubWitness par) :
    Overlaps (cellFaces k s) φ := by
  classical
  set t := s ^ 2 with htdef
  have ht0 : 0 < t := by positivity
  have ht : t ≤ (1 / 2) ^ 65536 := by
    rw [htdef, show (65536 : ℕ) = 32768 * 2 by norm_num, pow_mul]
    exact pow_le_pow_left₀ hs0.le hs 2
  set p : ℕ → E3 := fun i => solidPoint s (cellIndex k i) with hpdef
  let Q : ℕ × ℕ × ℕ → ℕ → ℂ := fun f i => toC (φ (cellFaceSet k s f) (p i))
  have hmemF : ∀ f ∈ templateFaces, cellFaceSet k s f ∈ cellFaces k s := by
    intro f hf; simp only [cellFaces, List.mem_toFinset, List.mem_map]; exact ⟨f, hf, rfl⟩
  have hpT : ∀ f : ℕ × ℕ × ℕ, ∀ i, tmem i f → p i ∈ cellFaceSet k s f := by
    intro f i hi; rcases hi with rfl | rfl | rfl <;> simp [cellFaceSet, p]
  have hTp : ∀ f : ℕ × ℕ × ℕ, ∀ q ∈ cellFaceSet k s f, ∃ i, tmem i f ∧ q = p i := by
    intro f q hq
    simp only [cellFaceSet, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with h | h | h
    · exact ⟨f.1, Or.inl rfl, h⟩
    · exact ⟨f.2.1, Or.inr (Or.inl rfl), h⟩
    · exact ⟨f.2.2, Or.inr (Or.inr rfl), h⟩
  have pinj : ∀ i j, i < 71 → j < 71 → p i = p j → i = j :=
    fun i j hi hj h => cell_point_inj hk s hi hj h
  have hL : Layout (cellHP k) t par Q := by
    constructor
    · intro f hf i j hi hj
      have hd := hdev _ (hmemF f hf) _ (hpT f i hi) _ (hpT f j hj)
      show Complex.normSq (toC _ - toC _) = _
      rw [← Complex.sq_norm, ← dist_eq_norm_toC, hd,
        cell_dist_sq hk s (corner_lt hf hi) (corner_lt hf hj)]
    · intro u v he hnp
      have E := edgeFacts_of_int he
      have hthird : ¬ tmem (succIn v (leftFace u v)) (leftFace v u) := by
        rw [← tmemB_iff]; simp [E.thirdL]
      have hne : leftFace u v ≠ leftFace v u := by
        intro h; apply hthird; rw [← h]; exact tmem_succIn _ _
      obtain ⟨tuL, tvL⟩ := tmem_of_hasDEdge E.dL
      obtain ⟨tvR, tuR⟩ := tmem_of_hasDEdge E.dR
      obtain ⟨p0, q0, hpq, hp0L, hq0L, hp0R, hq0R, e1, e2⟩ :=
        hhinge u v he hnp _ E.memL _ E.memR hne tuL tvL tuR tvR
      have key : ∀ q, q ∈ cellFaceSet k s (leftFace u v) → q ∈ cellFaceSet k s (leftFace v u) →
          q = p u ∨ q = p v := by
        intro q hqL hqR
        obtain ⟨i, hiL, rfl⟩ := hTp _ q hqL
        obtain ⟨j, hjR, hij⟩ := hTp _ _ hqR
        have := pinj i j (corner_lt E.memL hiL) (corner_lt E.memR hjR) hij
        subst this
        rcases tmem_of_dedge E.memL E.dL hiL with h | h | h
        · left; rw [h]
        · right; rw [h]
        · exact absurd (h ▸ hjR) hthird
      rcases key p0 hp0L hp0R with h1 | h1 <;> rcases key q0 hq0L hq0R with h2 | h2
      · exact absurd (h1.trans h2.symm) hpq
      · subst h1 h2; exact ⟨congrArg toC e1, congrArg toC e2⟩
      · subst h1 h2; exact ⟨congrArg toC e2, congrArg toC e1⟩
      · exact absurd (h1.trans h2.symm) hpq
  obtain ⟨f, hf, g, hg, ⟨i, hif, hig⟩, y, h1, h2⟩ := core_overlap (cellHP k) ht0 ht hpar hL hwit
  refine ⟨_, hmemF f hf, _, hmemF g hg, ?_, ofC y, ?_, ?_⟩
  · intro h
    have := hpT f i hif
    rw [h] at this
    obtain ⟨j, hjg, hj⟩ := hTp g _ this
    have := pinj i j (corner_lt hf hif) (corner_lt hg hjg) hj
    subst this; exact hig hjg
  · simp only [tile, cellFaceSet, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
      Set.image_singleton]
    apply interior_of_insideTri
    rw [toC_ofC]; exact h1
  · simp only [tile, cellFaceSet, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
      Set.image_singleton]
    apply interior_of_insideTri
    rw [toC_ofC]; exact h2

end FlatDurer
