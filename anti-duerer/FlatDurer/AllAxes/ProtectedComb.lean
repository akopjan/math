module

public import FlatDurer.AllAxes.ProtectedAnalytic

public section

/-!
# AllAxes: coarse points of the polyhedron (for `ax_protected`)

The three template corners of cell `((a,b),k)` are the centre point `cenPt a b` and the lattice
points at corners `k`, `k+1` of the square.  Lattice points and centre points are pairwise
distinct, and different from the south pole.
-/

namespace FlatDurer
namespace AllAxes

theorem prot_tVec_zero : tVec 0 = 0 := by
  have h1 : tP 0 = (0, 0) := by decide +kernel
  have h2 : tZ 0 = 0 := by decide +kernel
  unfold tVec; rw [h1, h2]; ext i; fin_cases i <;> simp

theorem prot_tVec_one : tVec 1 = ee 0 := by
  have h1 : tP 1 = (1, 0) := by decide +kernel
  have h2 : tZ 1 = 0 := by decide +kernel
  unfold tVec; rw [h1, h2]; ext i; fin_cases i <;> simp [ee]

theorem prot_tVec_two : tVec 2 = ee 1 := by
  have h1 : tP 2 = (0, 1) := by decide +kernel
  have h2 : tZ 2 = 0 := by decide +kernel
  unfold tVec; rw [h1, h2]; ext i; fin_cases i <;> simp [ee]

theorem prot_cellPoint_zero (x : CellIdx) : cellPoint x 0 = cenPt x.1.1 x.1.2 := by
  simp [cellPoint, cellPt, prot_tVec_zero]

theorem prot_cellPoint_one (x : CellIdx) :
    cellPoint x 1 = latPt (sqCorner x.1.1 x.1.2 x.2).1 (sqCorner x.1.1 x.1.2 x.2).2 := by
  simp [cellPoint, cellPt, prot_tVec_one, cellL, prot_colMap_ee0, cellA1]

theorem prot_cellPoint_two (x : CellIdx) :
    cellPoint x 2 = latPt (sqCorner x.1.1 x.1.2 (x.2 + 1)).1 (sqCorner x.1.1 x.1.2 (x.2 + 1)).2 := by
  simp [cellPoint, cellPt, prot_tVec_two, cellL, prot_colMap_ee1, cellA2]

theorem prot_hh_pos : 0 < hh := prot_hh_small.hpos

theorem prot_proj_coord_sig (x y : ℝ) : proj (sig x y) 0 = x ∧ proj (sig x y) 1 = y := by
  rw [proj_sig]; simp

theorem prot_latPt_inj {i j i' j' : ℤ} (h : latPt i j = latPt i' j') : i = i' ∧ j = j' := by
  have h0 := (prot_proj_coord_sig (hh * i) (hh * j)).1
  have h1 := (prot_proj_coord_sig (hh * i) (hh * j)).2
  unfold latPt at h
  rw [h, (prot_proj_coord_sig _ _).1] at h0
  rw [h, (prot_proj_coord_sig _ _).2] at h1
  have hp := prot_hh_pos
  constructor
  · have := mul_left_cancel₀ hp.ne' h0; exact_mod_cast this.symm
  · have := mul_left_cancel₀ hp.ne' h1; exact_mod_cast this.symm

theorem prot_dd_lt : 0 < dd ∧ dd < 1 := by
  obtain ⟨h0, h1, h2, _⟩ := prot_small_facts prot_hh_small
  have : 0 < dd := by unfold dd; exact pow_pos prot_hh_pos 3
  exact ⟨this, by linarith⟩

theorem prot_norm_cenPt (a b : ℤ) : ‖cenPt a b‖ = 1 - dd := by
  unfold cenPt
  rw [norm_smul, norm_sig, Real.norm_of_nonneg (by linarith [prot_dd_lt.2]), mul_one]

theorem prot_norm_latPt (i j : ℤ) : ‖latPt i j‖ = 1 := norm_sig _ _

theorem prot_cenPt_inj {a b a' b' : ℤ} (h : cenPt a b = cenPt a' b') : a = a' ∧ b = b' := by
  unfold cenPt at h
  have hne : (1 - dd) ≠ 0 := by linarith [prot_dd_lt.2]
  have h' := smul_right_injective E3 hne h
  have h0 := (prot_proj_coord_sig (hh * (a + 1 / 2)) (hh * (b + 1 / 2))).1
  have h1 := (prot_proj_coord_sig (hh * (a + 1 / 2)) (hh * (b + 1 / 2))).2
  rw [h', (prot_proj_coord_sig _ _).1] at h0
  rw [h', (prot_proj_coord_sig _ _).2] at h1
  have hp := prot_hh_pos
  have e0 := mul_left_cancel₀ hp.ne' h0
  have e1 := mul_left_cancel₀ hp.ne' h1
  constructor
  · have : (a' : ℝ) = a := by linarith
    exact_mod_cast this.symm
  · have : (b' : ℝ) = b := by linarith
    exact_mod_cast this.symm

theorem prot_latPt_ne_cenPt (i j a b : ℤ) : latPt i j ≠ cenPt a b := by
  intro h
  have := congrArg norm h
  rw [prot_norm_latPt, prot_norm_cenPt] at this
  linarith [prot_dd_lt.1]

theorem prot_latPt_ne_pole (i j : ℤ) : latPt i j ≠ southPole := by
  intro h
  have := congrArg (fun v : E3 => 1 + v 2) h
  simp only [latPt] at this
  rw [sig_two] at this
  simp [southPole] at this
  have := one_add_sq_pos (hh * i) (hh * j)
  linarith [div_pos two_pos this]

theorem prot_cenPt_ne_pole (a b : ℤ) : cenPt a b ≠ southPole := by
  intro h
  have := congrArg norm h
  rw [prot_norm_cenPt] at this
  have hs : ‖southPole‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), ← real_inner_self_eq_norm_sq, southPole,
      inner_coords]
    simp
  rw [hs] at this
  linarith [prot_dd_lt.1]

theorem prot_cenPt_ne_apex (a b : ℤ) (p : E3) (hp : ‖p‖ = 1) : cenPt a b ≠ p := by
  intro h
  have := congrArg norm h
  rw [prot_norm_cenPt, hp] at this
  linarith [prot_dd_lt.1]

theorem prot_latPt_ne_sig {i j : ℤ} {x y : ℝ} (h : hh * i ≠ x ∨ hh * j ≠ y) : latPt i j ≠ sig x y := by
  intro e
  have h0 := (prot_proj_coord_sig (hh * i) (hh * j)).1
  have h1 := (prot_proj_coord_sig (hh * i) (hh * j)).2
  unfold latPt at e
  rw [e, (prot_proj_coord_sig _ _).1] at h0
  rw [e, (prot_proj_coord_sig _ _).2] at h1
  rcases h with h | h
  · exact h h0.symm
  · exact h h1.symm

/-- Lattice points inside the square are not apexes. -/
theorem prot_latPt_ne_apexes {i j : ℤ} (hi : |hh * i| ≤ 2) (hj : |hh * j| ≤ 2) :
    latPt i j ≠ apexE ∧ latPt i j ≠ apexN ∧ latPt i j ≠ apexW ∧ latPt i j ≠ apexS := by
  have hi' := abs_le.1 hi
  have hj' := abs_le.1 hj
  refine ⟨prot_latPt_ne_sig (Or.inl (by intro h; linarith)), prot_latPt_ne_sig (Or.inr (by intro h; linarith)),
    prot_latPt_ne_sig (Or.inl (by intro h; linarith)), prot_latPt_ne_sig (Or.inr (by intro h; linarith))⟩

end AllAxes
end FlatDurer
