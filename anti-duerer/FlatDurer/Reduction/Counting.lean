module

public import FlatDurer.Defs

public section

/-!
# Removing edges from a connected graph

If a set `V` is connected by a relation `r` together with a list `P` of extra edges, then every
point of `V` is `r`-equivalent to one of at most `P.length + 1` representatives
(`exists_reps`).  This is the counting fact "a connected graph minus `m` edges has at most `m + 1`
components", in the form used for `exists_connected_cell`.
-/

namespace FlatDurer
namespace Reduction

open Relation

/-- Adding one edge `x y` merges at most the classes of `x` and `y`. -/
theorem eqvGen_add_edge {α : Type*} (r : α → α → Prop) (x y : α) {a b : α}
    (h : EqvGen (fun a b => r a b ∨ (a = x ∧ b = y)) a b) :
    EqvGen r a b ∨ (EqvGen r a x ∧ EqvGen r b y) ∨ (EqvGen r a y ∧ EqvGen r b x) := by
  induction h with
  | rel a b h =>
    rcases h with h | ⟨rfl, rfl⟩
    · exact Or.inl (EqvGen.rel _ _ h)
    · exact Or.inr (Or.inl ⟨EqvGen.refl _, EqvGen.refl _⟩)
  | refl a => exact Or.inl (EqvGen.refl _)
  | symm a b _ ih =>
    rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (EqvGen.symm _ _ h)
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
  | trans a b c _ _ ih1 ih2 =>
    have T := fun {u v w : α} (h1 : EqvGen r u v) (h2 : EqvGen r v w) => EqvGen.trans _ _ _ h1 h2
    have S := fun {u v : α} (h : EqvGen r u v) => EqvGen.symm _ _ h
    rcases ih1 with h | ⟨ax, by'⟩ | ⟨ay, bx⟩ <;> rcases ih2 with h' | ⟨bx', cy⟩ | ⟨by'', cx⟩
    · exact Or.inl (T h h')
    · exact Or.inr (Or.inl ⟨T h bx', cy⟩)
    · exact Or.inr (Or.inr ⟨T h by'', cx⟩)
    · exact Or.inr (Or.inl ⟨ax, T (S h') by'⟩)
    · exact Or.inl (T ax (T (S bx') (T by' (S cy))))
    · exact Or.inl (T ax (S cx))
    · exact Or.inr (Or.inr ⟨ay, T (S h') bx⟩)
    · exact Or.inl (T ay (S cy))
    · exact Or.inl (T ay (T (S by'') (T bx (S cx))))

/-- A set connected by `r` and the extra edges `P` has at most `P.length + 1` classes under `r`. -/
theorem exists_reps {α : Type*} [DecidableEq α] (V : Set α) (x0 : α) :
    ∀ (P : List (α × α)) (r : α → α → Prop),
      (∀ x ∈ V, EqvGen (fun a b => r a b ∨ (a, b) ∈ P) x x0) →
      ∃ S : Finset α, S.card ≤ P.length + 1 ∧ ∀ x ∈ V, ∃ w ∈ S, EqvGen r x w := by
  intro P
  induction P with
  | nil =>
    intro r hV
    refine ⟨{x0}, by simp, fun x hx => ⟨x0, Finset.mem_singleton_self _, ?_⟩⟩
    exact EqvGen.mono (fun a b h => h.resolve_right (List.not_mem_nil)) _ _ (hV x hx)
  | cons e P ih =>
    intro r hV
    obtain ⟨x, y⟩ := e
    obtain ⟨S1, hS1, hS1V⟩ := ih (fun a b => r a b ∨ (a = x ∧ b = y)) (by
      intro z hz
      refine EqvGen.mono ?_ _ _ (hV z hz)
      intro a b h
      rcases h with h | h
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl (Or.inr (Prod.mk.inj h))
        · exact Or.inr h)
    by_cases hc : ∃ w ∈ S1, EqvGen r w y
    · refine ⟨insert x S1, ?_, ?_⟩
      · calc (insert x S1).card ≤ S1.card + 1 := Finset.card_insert_le _ _
          _ ≤ (P.length + 1) + 1 := by omega
          _ = ((x, y) :: P).length + 1 := by simp
      · intro z hz
        obtain ⟨w1, hw1, hzw⟩ := hS1V z hz
        rcases eqvGen_add_edge r x y hzw with h | ⟨h1, -⟩ | ⟨h1, -⟩
        · exact ⟨w1, Finset.mem_insert_of_mem hw1, h⟩
        · exact ⟨x, Finset.mem_insert_self _ _, h1⟩
        · obtain ⟨w, hw, hwy⟩ := hc
          exact ⟨w, Finset.mem_insert_of_mem hw, EqvGen.trans _ _ _ h1 (EqvGen.symm _ _ hwy)⟩
    · refine ⟨insert y S1, ?_, ?_⟩
      · calc (insert y S1).card ≤ S1.card + 1 := Finset.card_insert_le _ _
          _ ≤ (P.length + 1) + 1 := by omega
          _ = ((x, y) :: P).length + 1 := by simp
      · intro z hz
        obtain ⟨w1, hw1, hzw⟩ := hS1V z hz
        rcases eqvGen_add_edge r x y hzw with h | ⟨-, h2⟩ | ⟨h1, -⟩
        · exact ⟨w1, Finset.mem_insert_of_mem hw1, h⟩
        · exact absurd ⟨w1, hw1, h2⟩ hc
        · exact ⟨y, Finset.mem_insert_self _ _, h1⟩

end Reduction
end FlatDurer
