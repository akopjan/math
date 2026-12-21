module

public import Preparation

@[expose] public section

open Set Topology

namespace PL

/-- Final assembly from a family of geometrically constructed maps.
The fixed-cover hypothesis is the part still to be established by the
skeleton construction of §§8–12. This theorem is NOT the Comparator target. -/
theorem approximation_of_common_cover {n N : ℕ} (X : Polyhedron n)
    (f₀ : C(X, 𝔼 N)) {ι : Type*} (U : ι → Set X)
    (hopen : ∀ i, IsOpen (U i)) (hcover : (univ : Set X) ⊆ ⋃ i, U i)
    (hconstruct : ∀ η : ℝ, 0 < η → ∃ f : C(X, 𝔼 N),
      ‖f-f₀‖ < η ∧ X.PiecewiseAffine Isometry f ∧
      ∀ i, (U i).InjOn f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C(X, 𝔼 N), ‖f-f₀‖ < ε ∧ X.PiecewiseAffine Isometry f ∧
      IsLocallyInjective f ∧ (IsEmbedding f₀ → IsEmbedding f) := by
  by_cases he : IsEmbedding f₀
  · obtain ⟨δ,hδ,hδ'⟩ := embedding_of_close_cover U hopen hcover
      f₀ f₀.continuous he.injective
    obtain ⟨f,hf,hiso,hinj⟩ := hconstruct (min ε δ) (lt_min hε hδ)
    have hc : ∀ x, dist (f x) (f₀ x) < δ := by
      intro x
      have hx := (f-f₀).norm_coe_le_norm x
      change ‖f x-f₀ x‖ ≤ ‖f-f₀‖ at hx
      rw [dist_eq_norm]
      exact hx.trans_lt (hf.trans_le (min_le_right _ _))
    exact ⟨f,hf.trans_le (min_le_left _ _),hiso,
      local_injection_of_cover U hopen hcover f hinj,
      fun _ => hδ' f f.continuous hc hinj⟩
  · obtain ⟨f,hf,hiso,hinj⟩ := hconstruct ε hε
    exact ⟨f,hf,hiso,local_injection_of_cover U hopen hcover f hinj,
      fun h => (he h).elim⟩

end PL
