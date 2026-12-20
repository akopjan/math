module

public import Lower
public import Asymptotic

/-- Fix a positive integer k. Among finite families of closed axis-parallel boxes in
ℝᵈ with at most k pairwise disjoint members, the largest number of points needed
to meet every box is d^(⌊log₂ k⌋ + o(1)) as d tends to infinity.

The order on points is coordinatewise, so Icc a b is the box with corners a and b.
The first bound holds for every admissible family. The second is attained as a
lower bound by some admissible family in each sufficiently large dimension. -/
public theorem piercing_boxes (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    let r : ℝ := Nat.log2 k
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
      let X := Fin d → ℝ
      let admissible (F : Set (Set X)) :=
        F.Finite ∧
        (∀ B ∈ F, ∃ a b : X, a ≤ b ∧ B = Set.Icc a b) ∧
        (∀ G : Set (Set X), G ⊆ F → G.Pairwise Disjoint → G.ncard ≤ k)
      let pierces (P : Finset X) (F : Set (Set X)) :=
        ∀ B ∈ F, ∃ x ∈ P, x ∈ B
      (∀ F, admissible F → ∃ P, pierces P F ∧ (P.card : ℝ) ≤ (d : ℝ) ^ (r + ε)) ∧
      (∃ F, admissible F ∧ ∀ P, pierces P F → (d : ℝ) ^ (r - ε) ≤ (P.card : ℝ)) := by
  obtain ⟨Du,hu⟩ := BoxPiercing.piercing_boxes_upper k hk ε hε
  obtain ⟨Dl,hl⟩ := BoxPiercing.piercing_boxes_lower_of_progression
    BoxPiercing.lower_progression k hk ε hε
  exact ⟨max Du Dl, fun d hd => ⟨hu d ((le_max_left _ _).trans hd),
    hl d ((le_max_right _ _).trans hd)⟩⟩

#print axioms piercing_boxes
