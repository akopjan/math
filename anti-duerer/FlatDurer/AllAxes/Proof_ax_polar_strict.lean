module

public import FlatDurer.AllAxes.GeoAux

public section

/-!
# AllAxes: the polar faces are strict faces (`ax_polar_strict`)
-/

namespace FlatDurer
namespace AllAxes

open Classical

theorem NN_pos_real : (0 : ℝ) < NN := by exact_mod_cast NN_pos

/-- The octagon lines bound the square `[-NN, NN]²` (scaled lattice coordinates). -/
theorem polar_lin_le (i : Fin 8) {u v : ℝ} (hu0 : -NN ≤ u) (hu1 : u ≤ NN) (hv0 : -NN ≤ v)
    (hv1 : v ≤ NN) : (pA i : ℝ) * u + (pB i : ℝ) * v ≤ 3 * NN := by
  fin_cases i <;> simp [pA, pB] <;> linarith

theorem polar_scaled (i : Fin 8) {u v : ℝ} (hu0 : -NN ≤ u) (hu1 : u ≤ NN) (hv0 : -NN ≤ v)
    (hv1 : v ≤ NN) : (pA i : ℝ) * (hh * u) + (pB i : ℝ) * (hh * v) - 6 ≤ 0 := by
  have h := polar_lin_le i hu0 hu1 hv0 hv1
  have e : (pA i : ℝ) * (hh * u) + (pB i : ℝ) * (hh * v) - 6 =
      hh * ((pA i : ℝ) * u + (pB i : ℝ) * v - 3 * NN) := by
    have := hh_NN; linear_combination 3 * this
  rw [e]
  exact mul_nonpos_of_nonneg_of_nonpos hh_pos.le (by linarith)

theorem polar_sig_le {i : Fin 8} {x y : ℝ} (h : (pA i : ℝ) * x + (pB i : ℝ) * y - 6 ≤ 0) :
    inner ℝ (polarNrm i) (sig x y) - 6 ≤ 0 := by
  rw [polar_sig]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (one_add_sq_pos x y).le

theorem polar_sig_lt {i : Fin 8} {x y : ℝ} (h : (pA i : ℝ) * x + (pB i : ℝ) * y - 6 < 0) :
    inner ℝ (polarNrm i) (sig x y) - 6 < 0 := by
  rw [polar_sig]
  exact div_neg_of_neg_of_pos (by linarith) (one_add_sq_pos x y)

/-- Lattice points: on the inner side, and on the plane only at the face's corner. -/
theorem polar_lat (i : Fin 8) {a b : ℤ} (ha0 : -NN ≤ a) (ha1 : a ≤ NN) (hb0 : -NN ≤ b)
    (hb1 : b ≤ NN) (hn : latPt a b ∉ polarFace i) : inner ℝ (polarNrm i) (latPt a b) < 6 := by
  have ha0' : -(NN : ℝ) ≤ a := by exact_mod_cast ha0
  have ha1' : (a : ℝ) ≤ NN := by exact_mod_cast ha1
  have hb0' : -(NN : ℝ) ≤ b := by exact_mod_cast hb0
  have hb1' : (b : ℝ) ≤ NN := by exact_mod_cast hb1
  have hN := NN_pos_real
  have hle := polar_lin_le i ha0' ha1' hb0' hb1'
  rcases hle.lt_or_eq with hlt | heq
  · have e : (pA i : ℝ) * (hh * a) + (pB i : ℝ) * (hh * b) - 6 =
        hh * ((pA i : ℝ) * a + (pB i : ℝ) * b - 3 * NN) := by
      have := hh_NN; linear_combination 3 * this
    have : (pA i : ℝ) * (hh * a) + (pB i : ℝ) * (hh * b) - 6 < 0 := by
      rw [e]; exact mul_neg_of_pos_of_neg hh_pos (by linarith)
    have := polar_sig_lt this
    unfold latPt; linarith
  · exfalso
    apply hn
    fin_cases i <;> simp [pA, pB] at heq
    · obtain rfl : a = NN := by exact_mod_cast (show (a : ℝ) = NN by linarith)
      obtain rfl : b = NN := by exact_mod_cast (show (b : ℝ) = NN by linarith)
      simp [polarFace]
    · obtain rfl : a = NN := by exact_mod_cast (show (a : ℝ) = NN by linarith)
      obtain rfl : b = NN := by exact_mod_cast (show (b : ℝ) = NN by linarith)
      simp [polarFace]
    · obtain rfl : a = -NN := by exact_mod_cast (show (a : ℝ) = -NN by linarith)
      obtain rfl : b = NN := by exact_mod_cast (show (b : ℝ) = NN by linarith)
      simp [polarFace]
    · obtain rfl : a = -NN := by exact_mod_cast (show (a : ℝ) = -NN by linarith)
      obtain rfl : b = NN := by exact_mod_cast (show (b : ℝ) = NN by linarith)
      simp [polarFace]
    · obtain rfl : a = -NN := by exact_mod_cast (show (a : ℝ) = -NN by linarith)
      obtain rfl : b = -NN := by exact_mod_cast (show (b : ℝ) = -NN by linarith)
      simp [polarFace]
    · obtain rfl : a = -NN := by exact_mod_cast (show (a : ℝ) = -NN by linarith)
      obtain rfl : b = -NN := by exact_mod_cast (show (b : ℝ) = -NN by linarith)
      simp [polarFace]
    · obtain rfl : a = NN := by exact_mod_cast (show (a : ℝ) = NN by linarith)
      obtain rfl : b = -NN := by exact_mod_cast (show (b : ℝ) = -NN by linarith)
      simp [polarFace]
    · obtain rfl : a = NN := by exact_mod_cast (show (a : ℝ) = NN by linarith)
      obtain rfl : b = -NN := by exact_mod_cast (show (b : ℝ) = -NN by linarith)
      simp [polarFace]

/-- Centre points are strictly inside, with margin `6 dd`. -/
theorem polar_cen (i : Fin 8) {a b : ℤ} (ha0 : -NN ≤ a) (ha1 : a < NN) (hb0 : -NN ≤ b)
    (hb1 : b < NN) : inner ℝ (polarNrm i) (cenPt a b) - 6 ≤ -(6 * dd) := by
  have ha0' : -(NN : ℝ) ≤ a := by exact_mod_cast ha0
  have ha1' : (a : ℝ) + 1 ≤ NN := by exact_mod_cast ha1
  have hb0' : -(NN : ℝ) ≤ b := by exact_mod_cast hb0
  have hb1' : (b : ℝ) + 1 ≤ NN := by exact_mod_cast hb1
  have h := polar_sig_le (polar_scaled i (u := (a : ℝ) + 1 / 2) (v := (b : ℝ) + 1 / 2)
    (by linarith) (by linarith) (by linarith) (by linarith))
  rw [inner_cenPt]
  have := dd_lt_one
  nlinarith

theorem norm_polarNrm (i : Fin 8) : ‖polarNrm i‖ ≤ 7 := by
  have h : ‖polarNrm i‖ ^ 2 ≤ 49 := by
    rw [norm_sq3, polarNrm_eq]
    fin_cases i <;> simp [lineNrm, pA, pB] <;> norm_num
  nlinarith [norm_nonneg (polarNrm i)]

/-- Apex data: the apexes are on the inner side of each octagon line, on it only if in the face. -/
theorem polar_apex_data :
    ∀ i : Fin 8, ∀ q ∈ ([(3, 0), (0, 3), (-3, 0), (0, -3)] : List (ℚ × ℚ)),
      pA i * q.1 + pB i * q.2 ≤ 6 ∧
      (pA i * q.1 + pB i * q.2 = 6 → (q.1 = pX1 i ∧ q.2 = pY1 i) ∨ (q.1 = pX2 i ∧ q.2 = pY2 i)) := by
  decide +kernel

theorem polar_apex (i : Fin 8) {q : ℚ × ℚ} (hq : q ∈ ([(3, 0), (0, 3), (-3, 0), (0, -3)] : List (ℚ × ℚ)))
    (hn : sig q.1 q.2 ∉ polarFace i) : inner ℝ (polarNrm i) (sig q.1 q.2) < 6 := by
  obtain ⟨hle, heq⟩ := polar_apex_data i q hq
  rcases hle.lt_or_eq with hlt | he
  · have : (pA i : ℝ) * q.1 + (pB i : ℝ) * q.2 - 6 < 0 := by
      have : ((pA i * q.1 + pB i * q.2 : ℚ) : ℝ) < 6 := by exact_mod_cast hlt
      push_cast at this; linarith
    have := polar_sig_lt this
    linarith
  · exfalso; apply hn
    rw [polarFace_eq]
    rcases heq he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; simp
    · rw [h1, h2]; simp

theorem corner_mem_axSolid :
    latPt NN NN ∈ axSolid ∧ latPt (-NN) NN ∈ axSolid ∧ latPt (-NN) (-NN) ∈ axSolid ∧
      latPt NN (-NN) ∈ axSolid := by
  have hN := NN_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hx : (((NN - 1, NN - 1), 2) : CellIdx) ∈ cellIdx := mem_cellIdx.2 (by simp; omega)
    have := (latPt_mem_of_corner hx).1
    simpa [cP1, sqCorner] using this
  · have hx : (((-NN, NN - 1), 3) : CellIdx) ∈ cellIdx := mem_cellIdx.2 (by simp; omega)
    have := (latPt_mem_of_corner hx).1
    simpa [cP1, sqCorner] using this
  · have hx : (((-NN, -NN), 0) : CellIdx) ∈ cellIdx := mem_cellIdx.2 (by simp; omega)
    have := (latPt_mem_of_corner hx).1
    simpa [cP1, sqCorner] using this
  · have hx : (((NN - 1, -NN), 1) : CellIdx) ∈ cellIdx := mem_cellIdx.2 (by simp; omega)
    have := (latPt_mem_of_corner hx).1
    simpa [cP1, sqCorner] using this

theorem apex_mem_axSolid :
    southPole ∈ axSolid ∧ apexE ∈ axSolid ∧ apexN ∈ axSolid ∧ apexW ∈ axSolid ∧ apexS ∈ axSolid := by
  refine ⟨mem_axSolid.2 (Or.inl (Or.inl rfl)), mem_axSolid.2 (Or.inl (Or.inr (Or.inl rfl))),
    mem_axSolid.2 (Or.inl (Or.inr (Or.inr (Or.inl rfl)))),
    mem_axSolid.2 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    mem_axSolid.2 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩

theorem polar_sq_data :
    ∀ i : Fin 8, pX1 i ^ 2 + pY1 i ^ 2 ≠ pX2 i ^ 2 + pY2 i ^ 2 := by decide +kernel

theorem sig_ne_pole (x y : ℝ) : sig x y ≠ southPole := by
  intro h
  have := sig_two x y
  rw [h] at this
  simp [southPole] at this
  have := one_add_sq_pos x y
  have : 0 < 2 / (1 + x ^ 2 + y ^ 2) := by positivity
  linarith

theorem polar_card (i : Fin 8) : (polarFace i).card = 3 := by
  rw [polarFace_eq, Finset.card_eq_three]
  refine ⟨_, _, _, (sig_ne_pole _ _).symm, (sig_ne_pole _ _).symm, ?_, rfl⟩
  intro h
  have e := congrArg (fun v : E3 => 1 + v 2) h
  simp only [sig_two] at e
  have h1 := one_add_sq_pos (pX1 i : ℝ) (pY1 i)
  have h2 := one_add_sq_pos (pX2 i : ℝ) (pY2 i)
  field_simp at e
  apply polar_sq_data i
  have : ((pX1 i ^ 2 + pY1 i ^ 2 : ℚ) : ℝ) = ((pX2 i ^ 2 + pY2 i ^ 2 : ℚ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast this

theorem polar_subset (i : Fin 8) : polarFace i ⊆ axSolid := by
  obtain ⟨c1, c2, c3, c4⟩ := corner_mem_axSolid
  obtain ⟨s0, sE, sN, sW, sS⟩ := apex_mem_axSolid
  intro p hp
  fin_cases i <;> simp only [polarFace, Finset.mem_insert, Finset.mem_singleton] at hp <;>
    rcases hp with rfl | rfl | rfl <;> assumption

theorem ax_polar_strict_proof (i : Fin 8) :
    polarFace i ⊆ axSolid ∧ (polarFace i).card = 3 ∧
      (∀ p ∈ polarFace i, inner ℝ (polarNrm i) p = 6) ∧
      (∀ p ∈ axSolid, p ∉ polarFace i → inner ℝ (polarNrm i) p < 6) := by
  refine ⟨polar_subset i, polar_card i, polar_on i, ?_⟩
  intro p hp hpF
  rcases mem_axSolid.1 hp with (rfl | rfl | rfl | rfl | rfl) | ⟨x, hx, t, ht, rfl⟩
  · exfalso; apply hpF; rw [polarFace_eq]; simp
  · simpa [apexE] using polar_apex i (q := (3, 0)) (by simp) (by simpa [apexE] using hpF)
  · simpa [apexN] using polar_apex i (q := (0, 3)) (by simp) (by simpa [apexN] using hpF)
  · simpa [apexW] using polar_apex i (q := (-3, 0)) (by simp) (by simpa [apexW] using hpF)
  · simpa [apexS] using polar_apex i (q := (0, -3)) (by simp) (by simpa [apexS] using hpF)
  · obtain ⟨⟨hi0, hi1⟩, ⟨hj0, hj1⟩, hk⟩ := mem_cellIdx.1 hx
    obtain ⟨-, e1, e2⟩ := cellPoint_012 x
    by_cases t1 : t = 1
    · subst t1
      rw [e1] at hpF ⊢
      obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := sqCorner_range x.1.1 x.1.2 x.2 ⟨hi0, hi1⟩ ⟨hj0, hj1⟩
      exact polar_lat i a0 a1 b0 b1 hpF
    by_cases t2 : t = 2
    · subst t2
      rw [e2] at hpF ⊢
      obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := sqCorner_range x.1.1 x.1.2 (x.2 + 1) ⟨hi0, hi1⟩ ⟨hj0, hj1⟩
      exact polar_lat i a0 a1 b0 b1 hpF
    have hc := polar_cen i hi0 hi1 hj0 hj1
    have hp1 : inner ℝ (polarNrm i) (cP1 x) - 6 ≤ -0 := by
      obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := sqCorner_range x.1.1 x.1.2 x.2 ⟨hi0, hi1⟩ ⟨hj0, hj1⟩
      have := polar_sig_le (polar_scaled i (u := ((sqCorner x.1.1 x.1.2 x.2).1 : ℝ))
        (v := ((sqCorner x.1.1 x.1.2 x.2).2 : ℝ)) (by exact_mod_cast a0) (by exact_mod_cast a1)
        (by exact_mod_cast b0) (by exact_mod_cast b1))
      unfold cP1 latPt; linarith
    have hp2 : inner ℝ (polarNrm i) (cP2 x) - 6 ≤ -0 := by
      obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := sqCorner_range x.1.1 x.1.2 (x.2 + 1) ⟨hi0, hi1⟩ ⟨hj0, hj1⟩
      have := polar_sig_le (polar_scaled i (u := ((sqCorner x.1.1 x.1.2 (x.2 + 1)).1 : ℝ))
        (v := ((sqCorner x.1.1 x.1.2 (x.2 + 1)).2 : ℝ)) (by exact_mod_cast a0) (by exact_mod_cast a1)
        (by exact_mod_cast b0) (by exact_mod_cast b1))
      unfold cP2 latPt; linarith
    have key := cell_le' (polarNrm i) 6 x ht (norm_polarNrm i) hc hp1 hp2
    obtain ⟨-, -, -, -, -, h34, -⟩ := tvec_bounds ht
    have h34 := h34 t1 t2
    have hn := norm_polarNrm i
    have hg := gg_small
    have hd : dd = hh ^ 3 := by unfold dd; rfl
    have hdd := dd_pos
    have hgg := gg_pos
    have h10 : (1024 : ℝ) ≤ 2 ^ 400 := by
      have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show 10 ≤ 400 by norm_num)
      norm_num at this ⊢; exact this
    have hg1024 : gg * 1024 ≤ dd := by
      rw [hd]
      calc gg * 1024 ≤ gg * 2 ^ 400 := by gcongr
        _ ≤ hh ^ 3 := hg
    have hXY : 1 / 4 ≤ 1 - tVec t 0 - tVec t 1 := by linarith
    have hq : (1 / 4) * (6 * dd) ≤ (1 - tVec t 0 - tVec t 1) * (6 * dd) :=
      mul_le_mul_of_nonneg_right hXY (by positivity)
    have : inner ℝ (polarNrm i) (cellPoint x t) - 6 < 0 := by
      calc inner ℝ (polarNrm i) (cellPoint x t) - 6
          ≤ -((1 - tVec t 0 - tVec t 1) * (6 * dd) + tVec t 0 * 0 + tVec t 1 * 0) + 8 * gg * 7 := key
        _ = -((1 - tVec t 0 - tVec t 1) * (6 * dd)) + 56 * gg := by ring
        _ < 0 := by linarith only [hq, hg1024, hgg]
    exact sub_neg.1 this

end AllAxes
end FlatDurer
