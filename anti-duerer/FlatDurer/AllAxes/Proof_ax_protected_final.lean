module

public import FlatDurer.AllAxes.Proof_ax_protected
public import FlatDurer.AllAxes.PointInj

public section

/-!
# AllAxes: `ax_protected_proof`

The point-indexing facts `PrivFacts` from `PointInj.lean`, and the statement `ax_protected`.
-/

namespace FlatDurer
namespace AllAxes

theorem privFacts : PrivFacts where
  inj := fun x hx y hy t t' h3 h71 h71' h => PtInj.int_eq hx hy h3 h71 h71' h
  lat := fun x hx t h3 h71 i j => PtInj.int_ne_latPt hx h3 h71 i j
  pole := fun x hx t h3 h71 => PtInj.int_ne_special hx h3 h71 (Or.inl rfl)
  apex := fun x hx t h3 h71 =>
    ⟨PtInj.int_ne_special hx h3 h71 (Or.inr (Or.inl rfl)), PtInj.int_ne_special hx h3 h71 (Or.inr (Or.inr (Or.inl rfl))),
     PtInj.int_ne_special hx h3 h71 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
     PtInj.int_ne_special hx h3 h71 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩

open Classical in
theorem ax_protected_proof {u : E3} (hu : ‖u‖ = 1) :
    ∃ X : Fin 10 → CellIdx, (∀ k, X k ∈ cellIdx) ∧
      (∀ k l, k ≠ l → Disjoint (genCellFaces (cellPoint (X k))) (genCellFaces (cellPoint (X l)))) ∧
      (∃ T ∈ axFaces, ∀ k, T ∉ genCellFaces (cellPoint (X k))) ∧
      (∀ s : ℝ, 0 < s → s ≤ 1 → ∀ k, GoodCellMap ((squeezeLin u s).comp (cellL (X k))) εA τA) ∧
      ∃ E : Finset (Finset E3), E.card < 2 * 10 ∧
        (∀ k, ∀ A ∈ genCellFaces (cellPoint (X k)), ∀ B ∈ axFaces,
          B ∉ genCellFaces (cellPoint (X k)) → ∀ p q, p ≠ q → p ∈ A → q ∈ A → p ∈ B → q ∈ B →
          ({p, q} : Finset E3) ∈ E) ∧
        (∀ e ∈ E, (axFaces.filter fun T => e ⊆ T).card ≤ 2) :=
  ax_protected_of_facts privFacts hu

end AllAxes
end FlatDurer
