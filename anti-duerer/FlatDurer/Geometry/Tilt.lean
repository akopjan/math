module

public import FlatDurer.Geometry.Cap

public section

/-!
# Geometry: the cap faces are nearly horizontal
-/

namespace FlatDurer

open Classical InnerProductGeometry

theorem cap_slope_of {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) :
    nX (cellEntry 0 f) * nX (cellEntry 0 f) + nY (cellEntry 0 f) * nY (cellEntry 0 f) <
      2 ^ 288 * (nZ (cellEntry 0 f) * nZ (cellEntry 0 f)) := by
  simpa using List.all_eq_true.1 cap_slope f hf

theorem capAxis_apply : capAxis 0 = 0 ∧ capAxis 1 = 0 ∧ capAxis 2 = -1 := by
  simp [capAxis, e₃]

/-- Angle bound from the tangent: if `tan θ < δ` with `θ < π / 2` and `δ > 0`, then `θ < δ`. -/
theorem angle_lt_of_tan {θ δ : ℝ} (hθ : θ < Real.pi / 2) (hδ : 0 < δ)
    (ht : Real.tan θ < δ) : θ < δ := by
  by_contra h
  push Not at h
  have hδ' : δ < Real.pi / 2 := lt_of_le_of_lt h hθ
  have h1 : δ ≤ Real.tan δ := Real.le_tan hδ.le hδ'
  have h2 : Real.tan δ ≤ Real.tan θ := by
    rcases h.lt_or_eq with h | h
    · exact (Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [Real.pi_pos]) hθ h).le
    · rw [h]
  linarith

set_option linter.unusedVariables false in
theorem geom_squeezed_tilt {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {δ : ℝ} (hδ : s ≤ δ) :
    TiltLT (squeezed solid e₃ s) capAxis 0 δ := by
  intro T hT
  rw [geom_capFaces_squeezed hs, mem_cellFaces] at hT
  obtain ⟨f, hf, rfl⟩ := hT
  have hF : cellEntry 0 f ∈ solidFaces := cellEntry_mem (by norm_num) hf
  have hz : (nZ (cellEntry 0 f) : ℝ) < 0 := by exact_mod_cast cell_nz_lower (by norm_num) hf
  have hA : ((nX (cellEntry 0 f) : ℝ) * nX (cellEntry 0 f) + nY (cellEntry 0 f) * nY (cellEntry 0 f)) <
      2 ^ 288 * ((nZ (cellEntry 0 f) : ℝ) * nZ (cellEntry 0 f)) := by
    exact_mod_cast cap_slope_of hf
  set a : ℝ := (nX (cellEntry 0 f) : ℝ) with ha
  set b : ℝ := (nY (cellEntry 0 f) : ℝ) with hb
  set c : ℝ := (nZ (cellEntry 0 f) : ℝ) with hc
  set r : ℝ := s / (-c * 2 ^ 312) with hr
  have hc0 : c ≠ 0 := hz.ne
  have hr0 : 0 < r := div_pos hs (by have : 0 < -c := by linarith
                                     positivity)
  set w : E3 := mk3 (r * (a * 2 ^ 168)) (r * (b * 2 ^ 168)) 0 with hw
  have hM : r • NF s (cellEntry 0 f) = capAxis + w := by
    obtain ⟨c0, c1, c2⟩ := capAxis_apply
    apply ext3
    · simp [NF, realN, hw, c0, ha]
    · simp [NF, realN, hw, c1, hb]
    · simp only [NF, realN, hw, PiLp.smul_apply, PiLp.add_apply, mk3_apply2, c2, smul_eq_mul, ← hc]
      rw [hr]
      field_simp
      ring
  have hcap0 : capAxis ≠ 0 := by
    intro h; have := capAxis_apply.2.2; rw [h] at this; simp at this
  have hperp : inner ℝ capAxis w = 0 := by
    rw [inner_capAxis, hw, mk3_apply2]; simp
  have hMne : r • NF s (cellEntry 0 f) ≠ 0 := by
    intro h
    have := congrArg (fun v : E3 => v 2) h
    rw [hM] at this
    simp [hw, capAxis_apply.2.2] at this
  set M := r • NF s (cellEntry 0 f) with hMdef
  have hnM : 0 < ‖M‖ := norm_pos_iff.2 hMne
  refine ⟨‖M‖⁻¹ • M, ‖M‖⁻¹ * (r * cF (cellEntry 0 f)), norm_smul_inv_norm hMne, ?_, ?_, ?_⟩
  · intro p hp
    rw [hMdef, real_inner_smul_left, real_inner_smul_left, listed_eq hs.ne' _ p hp]
  · intro p hp hpT
    rw [hMdef, real_inner_smul_left, real_inner_smul_left]
    have := listed_lt hs.ne' hF p hp hpT
    have : r * inner ℝ (NF s (cellEntry 0 f)) p < r * cF (cellEntry 0 f) :=
      mul_lt_mul_of_pos_left this hr0
    exact mul_lt_mul_of_pos_left this (inv_pos.2 hnM)
  · rw [angle_smul_left_of_pos _ _ (inv_pos.2 hnM), angle_comm, hM]
    have htan := tan_angle_add_of_inner_eq_zero hperp
    rw [geom_norm_capAxis, div_one] at htan
    have hlt := angle_add_lt_pi_div_two_of_inner_eq_zero hperp hcap0
    have hw2 : ‖w‖ ^ 2 < s ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq3, hw]
      simp only [mk3_apply0, mk3_apply1, mk3_apply2, mul_zero, add_zero]
      have e : r * (a * 2 ^ 168) * (r * (a * 2 ^ 168)) + r * (b * 2 ^ 168) * (r * (b * 2 ^ 168)) =
          s ^ 2 * (a * a + b * b) / (c * c * 2 ^ 288) := by
        rw [hr]; field_simp
      rw [e, div_lt_iff₀ (by nlinarith)]
      have hs2 : 0 < s ^ 2 := by positivity
      nlinarith
    have hwl : ‖w‖ < s := lt_of_pow_lt_pow_left₀ 2 hs.le hw2
    exact angle_lt_of_tan hlt (by linarith) (by rw [htan]; linarith)

end FlatDurer
