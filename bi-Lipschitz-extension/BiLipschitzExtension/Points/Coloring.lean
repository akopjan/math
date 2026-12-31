module

public import BiLipschitzExtension.Contracts
import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section

open Set

namespace BiLipschitzExtension

/-- Color the coordinates of fine integer-lattice cells periodically.
Equal colors in the prescribed range force the same cell, which contains
at most one of the separated points. -/
theorem color (n : ℕ) (B : ℝ) (_hB : 1 ≤ B) :
    ∃ N : ℕ, ∀ (ι : Type) (a : ι → E n), Sep (9/10) a →
      ∃ c : ι → Fin N, ∀ i j, i ≠ j → c i = c j → 2*(B+1) < dist (a i) (a j) := by
  classical
  let m : ℝ := 2 * (n+1)
  let R := 2*(B+1)
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨p₀,hp₀⟩ := exists_nat_gt (m * R + 1)
  let p := p₀+1
  have hp : m * R + 1 < (p : ℝ) := by dsimp [p]; push_cast; linarith
  let : NeZero p := ⟨Nat.succ_ne_zero _⟩
  let N := Fintype.card (Fin n → ZMod p)
  refine ⟨N, ?_⟩
  intro ι a ha
  let f : ι → Fin n → ℤ := fun i k => ⌊m * a i k⌋
  let e := Fintype.equivFin (Fin n → ZMod p)
  let c : ι → Fin N := fun i => e (fun k => (f i k : ZMod p))
  refine ⟨c, ?_⟩
  intro i j hne hcol
  by_contra! hClose
  have habs (k : Fin n) : |a j k-a i k| ≤ dist (a i) (a j) := by
    simpa [Real.dist_eq, abs_sub_comm] using PiLp.dist_apply_le (p:=2) (a i) (a j) k
  have hFloor (k : Fin n) : f j k = f i k := by
    have hEq : (f i k : ZMod p) = (f j k : ZMod p) :=
      congrFun (e.injective hcol) k
    have hDiv := (ZMod.intCast_eq_intCast_iff_dvd_sub (f i k) (f j k) p).mp hEq
    have habs' : |m*a j k-m*a i k| ≤ m*R := by
      rw [← mul_sub, abs_mul, abs_of_pos hm]
      exact mul_le_mul_of_nonneg_left ((habs k).trans hClose) hm.le
    have hf_i := Int.floor_le (m*a i k)
    have hf_j := Int.floor_le (m*a j k)
    have hg_i := Int.lt_floor_add_one (m*a i k)
    have hg_j := Int.lt_floor_add_one (m*a j k)
    change (f i k : ℝ) ≤ _ at hf_i
    change (f j k : ℝ) ≤ _ at hf_j
    change _ < (f i k : ℝ)+1 at hg_i
    change _ < (f j k : ℝ)+1 at hg_j
    have hf : |((f j k : ℝ)-(f i k : ℝ))| < (p:ℝ) := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp habs'
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    by_contra hh
    have h : (p : ℤ) ≤ |f j k-f i k| := Int.le_abs_of_dvd (sub_ne_zero.mpr hh) hDiv
    have ht : (p : ℝ) ≤ |((f j k : ℝ)-(f i k : ℝ))| := by exact_mod_cast h
    exact (not_lt_of_ge ht) hf
  have hCoord (k : Fin n) : |a i k-a j k| ≤ 1/m := by
    have hf_i := Int.floor_le (m*a i k)
    have hf_j := Int.floor_le (m*a j k)
    have hg_i := Int.lt_floor_add_one (m*a i k)
    have hg_j := Int.lt_floor_add_one (m*a j k)
    change (f i k : ℝ) ≤ _ at hf_i
    change (f j k : ℝ) ≤ _ at hf_j
    change _ < (f i k : ℝ)+1 at hg_i
    change _ < (f j k : ℝ)+1 at hg_j
    rw [hFloor k] at hf_j hg_j
    have hb : |m*a i k-m*a j k| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [← mul_sub, abs_mul, abs_of_pos hm] at hb
    exact (le_div_iff₀ hm).mpr (by rwa [mul_comm])
  have hGrid : ‖a i - a j‖^2 ≤ (n:ℝ) * (1/m)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _k : Fin n, (1/m)^2 := Finset.sum_le_sum fun k _ => by
        change (a i k - a j k)^2 ≤ _
        rw [← sq_abs (a i k-a j k)]
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hCoord k)
      _ = _ := by simp
  have hGrid' : (n:ℝ) * (1/m)^2 ≤ 1/4 := by
    have aux : (n:ℝ) ≤ ((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n, sq_nonneg (n:ℝ)]
    calc
      _ = (n:ℝ)/m^2 := by ring
      _ ≤ ((n:ℝ)+1)^2 / m^2 := div_le_div_of_nonneg_right aux (sq_nonneg _)
      _ = _ := by dsimp [m]; field_simp; norm_num
  have hlow := ha i j hne
  rw [dist_eq_norm] at hlow
  nlinarith [hGrid.trans hGrid']

end BiLipschitzExtension
end
