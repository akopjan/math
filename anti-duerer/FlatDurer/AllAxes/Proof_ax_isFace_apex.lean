module

public import FlatDurer.AllAxes.ApexAux
public import FlatDurer.AllAxes.Proof_ax_polar_strict

public section

/-!
# AllAxes: the apex faces are strict faces (`ax_isFace_apex`)
-/

namespace FlatDurer
namespace AllAxes

open Classical

theorem apex_val (d : Fin 4) (j : ℤ) (q : ℝ × ℝ) :
    inner ℝ (apexNrm d j) (sig q.1 q.2) - apexOff d j =
      -lpw d j (rotR d q) / (1 + q.1 ^ 2 + q.2 ^ 2) := apex_sig d j q.1 q.2

theorem apex_on_of (d : Fin 4) (j : ℤ) (q : ℝ × ℝ) (h : lpw d j (rotR d q) = 0) :
    inner ℝ (apexNrm d j) (sig q.1 q.2) = apexOff d j := by
  have := apex_val d j q
  rw [h, neg_zero, zero_div] at this; linarith

theorem apex_lt_of (d : Fin 4) (j : ℤ) (q : ℝ × ℝ) (h : 0 < lpw d j (rotR d q)) :
    inner ℝ (apexNrm d j) (sig q.1 q.2) < apexOff d j := by
  have := apex_val d j q
  have : -lpw d j (rotR d q) / (1 + q.1 ^ 2 + q.2 ^ 2) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (one_add_sq_pos _ _)
  linarith

theorem apex_le_of (d : Fin 4) (j : ℤ) (q : ℝ × ℝ) (h : 0 ≤ lpw d j (rotR d q)) :
    inner ℝ (apexNrm d j) (sig q.1 q.2) - apexOff d j ≤ 0 := by
  rw [apex_val]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (one_add_sq_pos _ _).le

theorem lpw_face (d : Fin 4) (j : ℤ) :
    lpw d j (hh * NN, hh * jloc d j) = 0 ∧ lpw d j (hh * NN, hh * (jloc d j + 1)) = 0 := by
  have hN := hh_NN
  constructor <;> rw [lpw_eq, hN] <;> simp only [ybar] <;> ring

theorem latPt_sig (a b : ℤ) : latPt a b = sig (hh * a, hh * b).1 (hh * a, hh * b).2 := rfl

/-- Lattice point value through local coordinates. -/
theorem lat_local (d : Fin 4) (j a b : ℤ) :
    lpw d j (rotR d (hh * a, hh * b)) =
      lpw d j (hh * (rotZ d (a, b)).1, hh * (rotZ d (a, b)).2) := by rw [rotR_lat]

theorem face_of_local (d : Fin 4) (j a b : ℤ) (h1 : (rotZ d (a, b)).1 = NN)
    (h2 : (rotZ d (a, b)).2 = jloc d j ∨ (rotZ d (a, b)).2 = jloc d j + 1) :
    latPt a b ∈ apexFace d j := by
  fin_cases d <;> simp only [rotZ, jloc] at h1 h2 <;> simp only [apexFace]
  · subst h1; rcases h2 with h2 | h2
    · subst h2; simp
    · subst h2; simp
  · subst h1
    rcases h2 with h2 | h2
    · obtain rfl : a = j + 1 := by omega
      simp
    · obtain rfl : a = j := by omega
      simp
  · obtain rfl : a = -NN := by omega
    rcases h2 with h2 | h2
    · obtain rfl : b = j + 1 := by omega
      simp
    · obtain rfl : b = j := by omega
      simp
  · obtain rfl : b = -NN := by omega
    rcases h2 with h2 | h2
    · subst h2; simp
    · subst h2; simp

/-- Lattice points: on the inner side of the apex face plane, strictly unless in the face. -/
theorem apex_lat (d : Fin 4) {j : ℤ} (h0 : -NN ≤ j) (h1 : j < NN) {a b : ℤ} (ha0 : -NN ≤ a)
    (ha1 : a ≤ NN) (hb0 : -NN ≤ b) (hb1 : b ≤ NN) :
    inner ℝ (apexNrm d j) (latPt a b) - apexOff d j ≤ 0 ∧
      (latPt a b ∉ apexFace d j → inner ℝ (apexNrm d j) (latPt a b) < apexOff d j) := by
  obtain ⟨⟨r0, r1⟩, -⟩ := rotZ_range d ha0 ha1 hb0 hb1
  obtain ⟨hle, heq⟩ := lpw_lat d h0 h1 (b := (rotZ d (a, b)).2) r0 r1
  rw [latPt_sig]
  refine ⟨apex_le_of d j _ (by rw [lat_local]; exact hle), fun hn => ?_⟩
  rcases hle.lt_or_eq with hlt | he
  · exact apex_lt_of d j _ (by rw [lat_local]; exact hlt)
  · obtain ⟨e1, e2⟩ := heq he.symm
    exact absurd (face_of_local d j a b e1 e2) hn

theorem apex_cen (d : Fin 4) {j : ℤ} (h0 : -NN ≤ j) (h1 : j < NN) {a b : ℤ} (ha0 : -NN ≤ a)
    (ha1 : a < NN) (hb0 : -NN ≤ b) (hb1 : b < NN) :
    inner ℝ (apexNrm d j) (sig (hh * (a + 1 / 2)) (hh * (b + 1 / 2))) - apexOff d j ≤ 0 := by
  obtain ⟨⟨-, r1⟩, -⟩ := rotC_range d ha0 ha1 hb0 hb1
  have := lpw_cen d h0 h1 (b := (rotC d (a, b)).2) r1
  have h := apex_le_of d j (hh * (a + 1 / 2), hh * (b + 1 / 2)) (by rw [rotR_cen]; exact this.le)
  exact h

theorem cenA_sq (d : Fin 4) (j : ℤ) :
    (cenA d j).1 ^ 2 + (cenA d j).2 ^ 2 = (2 + kap d j) ^ 2 + ybar d j ^ 2 := by
  fin_cases d <;> simp [cenA, rotI] <;> ring

theorem apexOff_ge (d : Fin 4) {j : ℤ} (h0 : -NN ≤ j) (h1 : j < NN) : 2 ≤ apexOff d j := by
  obtain ⟨hy, hk, hk3⟩ := param_bounds d h0 h1
  have hl := hh_le
  have hp := hh_pos
  have e : apexOff d j = (1 - rhoA d j + ((2 + kap d j) ^ 2 + ybar d j ^ 2)) / 2 := by
    rw [apexOff, circOff, ← cenA_sq]; ring
  rw [e, rhoA]
  nlinarith [sq_nonneg (ybar d j)]

theorem norm_apexNrm (d : Fin 4) {j : ℤ} (h0 : -NN ≤ j) (h1 : j < NN) : ‖apexNrm d j‖ ≤ 20 := by
  obtain ⟨hy, hk, hk3⟩ := param_bounds d h0 h1
  have hl := hh_le
  have hp := hh_pos
  have h : ‖apexNrm d j‖ ^ 2 ≤ 400 := by
    rw [norm_sq3]
    simp only [apexNrm, circNrm, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have e := cenA_sq d j
    have e2 : (1 + rhoA d j - (cenA d j).1 ^ 2 - (cenA d j).2 ^ 2) / 2 =
        (1 + rhoA d j - ((2 + kap d j) ^ 2 + ybar d j ^ 2)) / 2 := by rw [← e]; ring
    rw [e2, e]
    have e3 : (1 + rhoA d j - ((2 + kap d j) ^ 2 + ybar d j ^ 2)) / 2 =
        -((3 + 4 * kap d j + ybar d j ^ 2 - hh ^ 2 / 4) / 2) := by simp only [rhoA]; ring
    rw [e3]
    have w0 : 0 ≤ (3 + 4 * kap d j + ybar d j ^ 2 - hh ^ 2 / 4) / 2 := by nlinarith [sq_nonneg (ybar d j)]
    have w1 : (3 + 4 * kap d j + ybar d j ^ 2 - hh ^ 2 / 4) / 2 ≤ 10 := by nlinarith [sq_nonneg hh]
    have w2 : (2 + kap d j) ^ 2 ≤ 25 := by nlinarith
    have w3 : (-((3 + 4 * kap d j + ybar d j ^ 2 - hh ^ 2 / 4) / 2)) ^ 2 ≤ 100 := by
      rw [neg_sq]; nlinarith
    linarith
  nlinarith [norm_nonneg (apexNrm d j)]

theorem sig_inj {x y x' y' : ℝ} (h : sig x y = sig x' y') : x = x' ∧ y = y' := by
  have e := congrArg proj h
  rw [proj_sig, proj_sig] at e
  have e0 := congrArg (fun v : E3 => v 0) e
  have e1 := congrArg (fun v : E3 => v 1) e
  simp at e0 e1
  exact ⟨e0, e1⟩

theorem apexFace_subset (d : Fin 4) {j : ℤ} (h0 : -NN ≤ j) (h1 : j < NN) :
    apexFace d j ⊆ axSolid := by
  obtain ⟨-, sE, sN, sW, sS⟩ := apex_mem_axSolid
  have hN := NN_pos
  intro p hp
  fin_cases d <;> simp only [apexFace, Finset.mem_insert, Finset.mem_singleton] at hp <;>
    rcases hp with rfl | rfl | rfl
  · exact sE
  · have hx : (((NN - 1, j), 1) : CellIdx) ∈ cellIdx := mem_cellIdx.2 (by simp; omega)
    simpa [cP1, sqCorner] using (latPt_mem_of_corner hx).1
  · have hx : (((NN - 1, j), 1) : CellIdx) ∈ cellIdx := mem_cellIdx.2 (by simp; omega)
    simpa [cP2, sqCorner] using (latPt_mem_of_corner hx).2
  · exact sN
  · have hx : (((j, NN - 1), 2) : CellIdx) ∈ cellIdx := mem_cellIdx.2 (by simp; omega)
    simpa [cP2, sqCorner] using (latPt_mem_of_corner hx).2
  · have hx : (((j, NN - 1), 2) : CellIdx) ∈ cellIdx := mem_cellIdx.2 (by simp; omega)
    simpa [cP1, sqCorner] using (latPt_mem_of_corner hx).1
  · exact sW
  · have hx : (((-NN, j), 3) : CellIdx) ∈ cellIdx := mem_cellIdx.2 (by simp; omega)
    simpa [cP2, sqCorner] using (latPt_mem_of_corner hx).2
  · have hx : (((-NN, j), 3) : CellIdx) ∈ cellIdx := mem_cellIdx.2 (by simp; omega)
    simpa [cP1, sqCorner] using (latPt_mem_of_corner hx).1
  · exact sS
  · have hx : (((j, -NN), 0) : CellIdx) ∈ cellIdx := mem_cellIdx.2 (by simp; omega)
    simpa [cP1, sqCorner] using (latPt_mem_of_corner hx).1
  · have hx : (((j, -NN), 0) : CellIdx) ∈ cellIdx := mem_cellIdx.2 (by simp; omega)
    simpa [cP2, sqCorner] using (latPt_mem_of_corner hx).2

theorem lpw_lat_eq (d : Fin 4) (j a b : ℤ) (h1 : (rotZ d (a, b)).1 = NN)
    (h2 : (rotZ d (a, b)).2 = jloc d j ∨ (rotZ d (a, b)).2 = jloc d j + 1) :
    lpw d j (rotR d (hh * a, hh * b)) = 0 := by
  rw [lat_local, h1]
  rcases h2 with h2 | h2
  · rw [h2]; exact (lpw_face d j).1
  · rw [h2]; push_cast; exact (lpw_face d j).2

theorem apexFace_on_aux (d : Fin 4) {j : ℤ} (h0 : -NN ≤ j) (h1 : j < NN) (q : ℝ × ℝ) (hq : rotR d q = (3, 0))
    {a1 b1 a2 b2 : ℤ} (e1 : rotZ d (a1, b1) = (NN, jloc d j)) (e2 : rotZ d (a2, b2) = (NN, jloc d j + 1))
    (hF : apexFace d j = {sig q.1 q.2, latPt a1 b1, latPt a2 b2}) :
    ∀ p ∈ apexFace d j, inner ℝ (apexNrm d j) p = apexOff d j := by
  have la := lpw_apex d h0 h1
  rw [hF]
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact apex_on_of d j q (by rw [hq]; exact la.1)
  · exact apex_on_of d j (hh * a1, hh * b1) (lpw_lat_eq d j a1 b1 (by rw [e1]) (Or.inl (by rw [e1])))
  · exact apex_on_of d j (hh * a2, hh * b2) (lpw_lat_eq d j a2 b2 (by rw [e2]) (Or.inr (by rw [e2])))

theorem apexFace_on (d : Fin 4) {j : ℤ} (h0 : -NN ≤ j) (h1 : j < NN) :
    ∀ p ∈ apexFace d j, inner ℝ (apexNrm d j) p = apexOff d j := by
  fin_cases d
  · exact apexFace_on_aux 0 h0 h1 (3, 0) (a1 := NN) (b1 := j) (a2 := NN) (b2 := j + 1)
      rfl rfl rfl rfl
  · exact apexFace_on_aux 1 h0 h1 (0, 3) (a1 := j + 1) (b1 := NN) (a2 := j) (b2 := NN)
      (by simp [rotR]) (by simp [rotZ, jloc]; ring) (by simp [rotZ, jloc])
      (by simp only [apexFace, apexN]; ext p; simp; tauto)
  · exact apexFace_on_aux 2 h0 h1 (-3, 0) (a1 := -NN) (b1 := j + 1) (a2 := -NN) (b2 := j)
      (by simp [rotR]) (by simp [rotZ, jloc]; ring) (by simp [rotZ, jloc])
      (by simp only [apexFace, apexW]; ext p; simp; tauto)
  · exact apexFace_on_aux 3 h0 h1 (0, -3) (a1 := j) (b1 := -NN) (a2 := j + 1) (b2 := -NN)
      (by simp [rotR]) (by simp [rotZ, jloc]) (by simp [rotZ, jloc])
      (by simp only [apexFace, apexS])

theorem apexFace_card (d : Fin 4) (j : ℤ) : (apexFace d j).card = 3 := by
  have hN := hh_NN
  have hp := hh_pos
  fin_cases d <;> simp only [apexFace] <;> rw [Finset.card_eq_three] <;>
    refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;> intro h <;>
    obtain ⟨e1, e2⟩ := sig_inj h <;> push_cast at e1 e2 <;> nlinarith

theorem apex_apex (d : Fin 4) {j : ℤ} (h0 : -NN ≤ j) (h1 : j < NN) {q : ℝ × ℝ}
    (hq : q = (3, 0) ∨ q = (0, 3) ∨ q = (-3, 0) ∨ q = (0, -3)) (hn : sig q.1 q.2 ∉ apexFace d j) :
    inner ℝ (apexNrm d j) (sig q.1 q.2) < apexOff d j := by
  have la := lpw_apex d h0 h1
  fin_cases d <;> rcases hq with rfl | rfl | rfl | rfl
  all_goals first
    | (exfalso; apply hn; simp [apexFace, apexE, apexN, apexW, apexS]; done)
    | (apply apex_lt_of; simp only [rotR, neg_zero, neg_neg]
       first | exact la.2.1 | exact la.2.2.1 | exact la.2.2.2)

theorem apexFace_strict (d : Fin 4) {j : ℤ} (h0 : -NN ≤ j) (h1 : j < NN) :
    ∀ p ∈ axSolid, p ∉ apexFace d j → inner ℝ (apexNrm d j) p < apexOff d j := by
  intro p hp hpF
  rcases mem_axSolid.1 hp with (rfl | rfl | rfl | rfl | rfl) | ⟨x, hx, t, ht, rfl⟩
  · have := circ_pole (cenA d j).1 (cenA d j).2 (rhoA d j)
    rw [apexNrm, apexOff]; linarith
  · exact apex_apex d h0 h1 (q := (3, 0)) (Or.inl rfl) hpF
  · exact apex_apex d h0 h1 (q := (0, 3)) (Or.inr (Or.inl rfl)) hpF
  · exact apex_apex d h0 h1 (q := (-3, 0)) (Or.inr (Or.inr (Or.inl rfl))) hpF
  · exact apex_apex d h0 h1 (q := (0, -3)) (Or.inr (Or.inr (Or.inr rfl))) hpF
  · obtain ⟨⟨hi0, hi1⟩, ⟨hj0, hj1⟩, hk⟩ := mem_cellIdx.1 hx
    obtain ⟨-, e1, e2⟩ := cellPoint_012 x
    obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := sqCorner_range x.1.1 x.1.2 x.2 ⟨hi0, hi1⟩ ⟨hj0, hj1⟩
    obtain ⟨⟨c0, c1⟩, ⟨d0, d1⟩⟩ := sqCorner_range x.1.1 x.1.2 (x.2 + 1) ⟨hi0, hi1⟩ ⟨hj0, hj1⟩
    have L1 := apex_lat d h0 h1 a0 a1 b0 b1
    have L2 := apex_lat d h0 h1 c0 c1 d0 d1
    by_cases t1 : t = 1
    · subst t1; rw [e1] at hpF ⊢; exact L1.2 hpF
    by_cases t2 : t = 2
    · subst t2; rw [e2] at hpF ⊢; exact L2.2 hpF
    have hoff := apexOff_ge d h0 h1
    have hc : inner ℝ (apexNrm d j) (cenPt x.1.1 x.1.2) - apexOff d j ≤ -(2 * dd) := by
      rw [inner_cenPt]
      have := apex_cen d h0 h1 hi0 hi1 hj0 hj1
      have := dd_lt_one
      have := dd_pos
      nlinarith
    have key := cell_le' (apexNrm d j) (apexOff d j) x ht (norm_apexNrm d h0 h1) hc
      (μ₁ := 0) (μ₂ := 0) (by simpa [cP1] using L1.1) (by simpa [cP2] using L2.1)
    obtain ⟨-, -, -, -, -, h34, -⟩ := tvec_bounds ht
    have h34 := h34 t1 t2
    have hg := gg_small
    have hd : dd = hh ^ 3 := by unfold dd; rfl
    have hgg := gg_pos
    have h10 : (1024 : ℝ) ≤ 2 ^ 400 := by
      have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show 10 ≤ 400 by norm_num)
      norm_num at this ⊢; exact this
    have hg1024 : gg * 1024 ≤ dd := by
      rw [hd]
      calc gg * 1024 ≤ gg * 2 ^ 400 := by gcongr
        _ ≤ hh ^ 3 := hg
    have hXY : 1 / 4 ≤ 1 - tVec t 0 - tVec t 1 := by linarith
    have hq : (1 / 4) * (2 * dd) ≤ (1 - tVec t 0 - tVec t 1) * (2 * dd) :=
      mul_le_mul_of_nonneg_right hXY (by have := dd_pos; positivity)
    have : inner ℝ (apexNrm d j) (cellPoint x t) - apexOff d j < 0 := by
      calc inner ℝ (apexNrm d j) (cellPoint x t) - apexOff d j
          ≤ -((1 - tVec t 0 - tVec t 1) * (2 * dd) + tVec t 0 * 0 + tVec t 1 * 0) + 8 * gg * 20 := key
        _ = -((1 - tVec t 0 - tVec t 1) * (2 * dd)) + 160 * gg := by ring
        _ < 0 := by linarith only [hq, hg1024, hgg]
    exact sub_neg.1 this

theorem apexFace_isFace (d : Fin 4) {j : ℤ} (h0 : -NN ≤ j) (h1 : j < NN) :
    IsFace axSolid (apexFace d j) :=
  ⟨apexFace_subset d h0 h1, apexFace_card d j, apexNrm d j, apexOff d j, apexFace_on d h0 h1,
    apexFace_strict d h0 h1⟩

theorem ax_isFace_apex_proof : ∀ F ∈ apexFaces, IsFace axSolid F := by
  intro F hF
  unfold apexFaces at hF
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_union] at hF
  rcases hF with ((hF | hF) | hF) | hF <;> obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hF <;>
    rw [Finset.mem_Ico] at hj
  · exact apexFace_isFace 0 hj.1 hj.2
  · exact apexFace_isFace 1 hj.1 hj.2
  · exact apexFace_isFace 2 hj.1 hj.2
  · exact apexFace_isFace 3 hj.1 hj.2

end AllAxes
end FlatDurer
