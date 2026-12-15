module

public import FlatDurer.Defs

public section

/-!
Sanity checks of the definitions on the corner simplex.
-/

namespace FlatDurer

open Classical

/-- Coordinates of a point of three-space. -/
noncomputable def pt (x y z : ℝ) : E3 := !₂[x, y, z]

theorem inner_pt (a b c x y z : ℝ) : inner ℝ (pt a b c) (pt x y z) = a * x + b * y + c * z := by
  simp [pt, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  ring

theorem pt_ne {x y z x' y' z' : ℝ} (h : x ≠ x' ∨ y ≠ y' ∨ z ≠ z') : pt x y z ≠ pt x' y' z' := by
  intro e
  have h0 := congrArg (fun v : E3 => v 0) e
  have h1 := congrArg (fun v : E3 => v 1) e
  have h2 := congrArg (fun v : E3 => v 2) e
  simp [pt] at h0 h1 h2
  rcases h with h | h | h
  · exact h h0
  · exact h h1
  · exact h h2

/-- The corner simplex. -/
noncomputable def simplex : Finset E3 := {pt 0 0 0, pt 1 0 0, pt 0 1 0, pt 0 0 1}

/-- The bottom triangle of the corner simplex is a face in the sense of the Challenge. -/
theorem bottom_isFace : IsFace simplex {pt 0 0 0, pt 1 0 0, pt 0 1 0} := by
  refine ⟨?_, ?_, pt 0 0 (-1), 0, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [simplex, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact pt_ne (by norm_num)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨pt_ne (by norm_num), pt_ne (by norm_num)⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> rw [inner_pt] <;> norm_num
  · intro p hp hnp
    simp only [simplex, Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnp
    rcases hp with rfl | rfl | rfl | rfl
    · exact absurd rfl hnp.1
    · exact absurd rfl hnp.2.1
    · exact absurd rfl hnp.2.2
    · rw [inner_pt]; norm_num

end FlatDurer
