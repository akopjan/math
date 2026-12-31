module

public import BiLipschitzExtension.Contracts

@[expose] public section
noncomputable section

open Set

namespace BiLipschitzExtension

/-- A separated configuration in a fixed-radius ball has a uniform finite
packing bound. The embedding assigns each point a ball in a finite small-ball
cover, and separation forces these assignments to be distinct. -/
theorem packing (n : ℕ) (R s : ℝ) (hs : 0 < s) :
    ∃ N : ℕ, 0 < N ∧ ∀ (c : E n) (Z : Set (E n)),
      Z ⊆ Metric.closedBall c R →
      (∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → s ≤ dist x y) →
      Nonempty (Z ↪ Fin N) := by
  classical
  obtain ⟨K, _, hK, hcov⟩ :=
    (isCompact_closedBall (0 : E n) R).finite_cover_balls (e := s/2) (half_pos hs)
  let _ : Fintype K := hK.fintype
  let N := Fintype.card K
  refine ⟨N+1, by omega, ?_⟩
  intro c Z hZ hSep
  have hpoint (z : Z) : ∃ k : K, dist (z.val-c) k.val < s/2 := by
    have hz : z.val-c ∈ Metric.closedBall (0 : E n) R := by
      simpa [Metric.mem_closedBall, dist_zero_right, dist_eq_norm] using hZ z.property
    obtain ⟨k, h⟩ := mem_iUnion.mp (hcov hz)
    obtain ⟨hk, hkz⟩ := mem_iUnion.mp h
    exact ⟨⟨k,hk⟩, hkz⟩
  let p : Z → K := fun z => (hpoint z).choose
  have hp : Function.Injective p := by
    intro x y he
    apply Subtype.ext
    by_contra hne
    have h₁ := (hpoint x).choose_spec
    have h₂ := (hpoint y).choose_spec
    change dist (x.val-c) (p x).val < s/2 at h₁
    change dist (y.val-c) (p y).val < s/2 at h₂
    rw [← he] at h₂
    have ht := dist_triangle_right (x.val-c) (y.val-c) (p x).val
    rw [dist_sub_right] at ht
    have hL := hSep _ x.property _ y.property hne
    linarith
  let e := Fintype.equivFin K
  exact ⟨⟨fun z => (e (p z)).castSucc,
    fun _ _ h => hp (e.injective (Fin.castSucc_injective _ h))⟩⟩

end BiLipschitzExtension
end
