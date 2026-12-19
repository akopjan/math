module

public import RequestProject.Waist.Sphere
public import RequestProject.Waist.TuckerContinuous

/-!
# The Borsuk–Ulam theorem from the Tucker-type lemma

`Waist.borsuk_ulam_sph`: every continuous map `f : 𝕊ⁿ → ℝⁿ` identifies some pair of antipodal
points.  It is deduced from the continuous Tucker-type theorem
`Waist.Tucker.exists_zero_of_equivariant` (with a single block of coordinates, all negated), so
the project needs no external algebraic topology.

The cube `[-1,1]ⁿ` is mapped onto the upper hemisphere by `y ↦ (y, 1 - ‖y‖∞)/‖(y, 1 - ‖y‖∞)‖`;
on the boundary of the cube this map is odd, so `y ↦ f(φ y) - f(-φ y)` is odd on the boundary and
has a zero.
-/

@[expose] public section

noncomputable section

namespace Waist

open Metric Set

/-- The flip structure with one block in which every coordinate is negated. -/
def negFlips (C : Type*) : Tucker.Flips C Unit where
  blk _ := ()
  p _ c := c
  ε _ _ := -1
  p_p _ _ := rfl
  ε_pm _ _ := Or.inr rfl
  ε_p _ _ := rfl
  p_self _ := rfl
  ε_self _ := rfl

theorem actR_negFlips {C : Type*} [Fintype C] [DecidableEq C] (y : C → ℝ) :
    Tucker.actR (negFlips C) () y = -y := by
  funext d; simp [Tucker.actR, negFlips]

/-- The vector `(y, 1 - ‖y‖∞) ∈ ℝ^{n+1}` attached to `y ∈ ℝⁿ`. -/
def cubeLift {n : ℕ} (y : Fin n → ℝ) : E n :=
  WithLp.toLp 2 fun j : Fin (n + 1) => if h : (j : ℕ) < n then y ⟨j, h⟩ else 1 - ‖y‖

theorem continuous_cubeLift {n : ℕ} : Continuous (cubeLift (n := n)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  by_cases h : (j : ℕ) < n
  · simp only [h, dite_true]; exact continuous_apply _
  · simp only [h, dite_false]; exact continuous_const.sub continuous_norm

theorem cubeLift_ne_zero {n : ℕ} (y : Fin n → ℝ) : cubeLift y ≠ 0 := by
  intro h0
  have hy : y = 0 := by
    funext i
    have := congrArg (fun v : E n => v ⟨i, by omega⟩) h0
    simpa [cubeLift] using this
  have := congrArg (fun v : E n => v (Fin.last n)) h0
  simp [cubeLift, hy] at this

theorem cubeLift_neg {n : ℕ} (y : Fin n → ℝ) (hy : ‖y‖ = 1) :
    cubeLift (-y) = -cubeLift y := by
  ext j
  by_cases h : (j : ℕ) < n
  · simp [cubeLift, h]
  · simp [cubeLift, h, norm_neg, hy]

/-- The point of `𝕊ⁿ` attached to `y ∈ ℝⁿ` (normalisation of `cubeLift y`). -/
def cubeSph {n : ℕ} (y : Fin n → ℝ) : Sph n :=
  ⟨‖cubeLift y‖⁻¹ • cubeLift y, by
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 (cubeLift_ne_zero y))]⟩

theorem continuous_cubeSph {n : ℕ} : Continuous (cubeSph (n := n)) := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_cubeLift.norm.inv₀ fun y => norm_ne_zero_iff.2 (cubeLift_ne_zero y)).smul
    continuous_cubeLift

theorem cubeSph_neg {n : ℕ} (y : Fin n → ℝ) (hy : ‖y‖ = 1) : cubeSph (-y) = -cubeSph y := by
  apply Subtype.ext
  simp [cubeSph, cubeLift_neg y hy, norm_neg]

/-- **Borsuk–Ulam theorem** for `𝕊ⁿ → ℝⁿ`. -/
theorem borsuk_ulam_sph {n : ℕ} (f : C(Sph n, EuclideanSpace ℝ (Fin n))) :
    ∃ x : Sph n, f x = f (-x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨⟨EuclideanSpace.single 0 1, by simp⟩, Subsingleton.elim _ _⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let G : (Fin n → ℝ) → (Fin n → ℝ) := fun y i => f (cubeSph y) i - f (-cubeSph y) i
  have hGc : Continuous G := by
    refine continuous_pi fun i => ?_
    have h1 : Continuous fun y => f (cubeSph y) := f.continuous.comp continuous_cubeSph
    have h2 : Continuous fun y => f (-cubeSph y) :=
      f.continuous.comp (continuous_neg.comp continuous_cubeSph)
    exact ((PiLp.continuous_apply 2 _ i).comp h1).sub ((PiLp.continuous_apply 2 _ i).comp h2)
  have hnorm : ∀ y : Fin n → ℝ, (∀ c, |y c| ≤ 1) → ∀ c, |y c| = 1 → ‖y‖ = 1 := by
    intro y hy c hc
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_) ?_
    · simpa using hy i
    · have := norm_le_pi_norm y c
      simpa [hc] using this
  obtain ⟨y, -, hy0⟩ := Tucker.exists_zero_of_equivariant (negFlips (Fin n)) G hGc.continuousOn
    (fun _ c => c.val) (fun _ => Fin.val_injective)
    (by
      intro y hy c hc
      change G (Tucker.actR (negFlips (Fin n)) () y) = Tucker.actR (negFlips (Fin n)) () (G y)
      rw [actR_negFlips, actR_negFlips]
      funext i
      simp only [G, Pi.neg_apply, cubeSph_neg y (hnorm y hy c hc), neg_neg, neg_sub])
    (fun _ _ _ _ _ => rfl)
  refine ⟨cubeSph y, ?_⟩
  ext i
  have := congrFun hy0 i
  simp only [G, Pi.zero_apply] at this
  linarith

end Waist
