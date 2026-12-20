module

public import Gallai
public import Encoding

@[expose] public section
namespace BoxPiercing

/-- If every triple of slots has a distinguished member, whose test
requires disagreement on the intersection of the other two sets,
no triangle of conflicts has three distinct witnessing slots. -/
theorem tests_rainbow_free
    {V I U H : Type*}
    (C : I → Set U) (T : I → I → I → Prop)
    (X : V → U → H → Bool) (e : V → V → I)
    (orient : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      T i j k ∨ T j i k ∨ T k i j)
    (agree : ∀ a b, a ≠ b → ∀ u ∈ C (e a b), X a u = X b u)
    (test : ∀ a b, a ≠ b → ∀ j k, T (e a b) j k →
      ∃ u ∈ C j ∩ C k, ∃ h, X a u h ≠ X b u h) :
    RainbowFree e := by
  intro a b c hab hac hbc
  by_contra! h
  obtain ⟨h₁,h₂,h₃⟩ := h
  rcases orient (e a b) (e a c) (e b c) h₁ h₂ h₃ with h | h | h
  · obtain ⟨u,hu,t,ht⟩ := test a b hab _ _ h
    exact ht (congrFun ((agree a c hac u hu.1).trans (agree b c hbc u hu.2).symm) t)
  · obtain ⟨u,hu,t,ht⟩ := test a c hac _ _ h
    exact ht (congrFun ((agree a b hab u hu.1).trans (agree b c hbc u hu.2)) t)
  · obtain ⟨u,hu,t,ht⟩ := test b c hbc _ _ h
    exact ht (congrFun ((agree a b hab u hu.1).symm.trans (agree a c hac u hu.2)) t)

/-- The deterministic packing estimate in the construction, when the
vertices under consideration form a clique and e supplies witnessing slots. -/
theorem tested_clique_bound
    {V I U H A : Type*} [DecidableEq V] [DecidableEq I] [Nonempty I]
    (C : I → Set U) (T : I → I → I → Prop)
    (X : V → U → H → Bool) (e : V → V → I)
    (primary : I → V → A) (sign : I → V → Bool)
    (p : ℕ) (hp : 0 < p)
    (orient : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      T i j k ∨ T j i k ∨ T k i j)
    (he : ∀ a b, a ≠ b →
      primary (e a b) a = primary (e a b) b ∧
      sign (e a b) a ≠ sign (e a b) b ∧
      (∀ u ∈ C (e a b), X a u = X b u) ∧
      ∀ j k, T (e a b) j k →
        ∃ u ∈ C j ∩ C k, ∃ h, X a u h ≠ X b u h)
    (hsep : ∀ a b (J : Finset I), p ≤ J.card →
      (∀ j ∈ J, primary j a = primary j b) → a = b)
    (s : Finset V) : s.card ≤ 2 ^ (p-1) := by
  apply gallai_clique_bound e
      (tests_rainbow_free C T X e orient (fun a b h => (he a b h).2.2.1)
        (fun a b h => (he a b h).2.2.2)) primary sign p hp
      (fun a b h => ⟨(he a b h).1, (he a b h).2.1⟩) hsep

/-- The packing bound for an actual pairwise disjoint family of the
encoded boxes. Use the subtype of a packing as V. -/
theorem encoded_boxes_packing
    {V I U H A : Type*} [Fintype V] [DecidableEq V] [DecidableEq I] [Nonempty I]
    (C : I → Set U) (T : I → I → I → Prop)
    (X : V → U → H → Bool) (lab : I → V → A) (sign : I → V → Bool)
    (p : ℕ) (hp : 0 < p)
    (orient : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      T i j k ∨ T j i k ∨ T k i j)
    (hC : ∀ i a b, lab i a = lab i b → ∀ u ∈ C i, X a u = X b u)
    (hsep : ∀ a b (J : Finset I), p ≤ J.card →
      (∀ j ∈ J, lab j a = lab j b) → a = b)
    (hpack : ∀ a b, a ≠ b → Disjoint
      (boxOfWord (encodedWord C T lab X sign a))
      (boxOfWord (encodedWord C T lab X sign b))) :
    Fintype.card V ≤ 2^(p-1) := by
  classical
  have H (a b : V) (hab : a ≠ b) :
      ∃ i, lab i a = lab i b ∧ sign i a ≠ sign i b ∧
        ∀ j k, T i j k → ∃ u ∈ C j ∩ C k, ∃ h, X a u h ≠ X b u h :=
    (encoded_conflict_iff C T lab X sign a b).mp
      ((boxOfWord_disjoint _ _).mp (hpack a b hab))
  let e (a b : V) : I := if hab : a ≠ b then Classical.choose (H a b hab)
    else Classical.choice inferInstance
  have he (a b : V) (hab : a ≠ b) :
      lab (e a b) a = lab (e a b) b ∧ sign (e a b) a ≠ sign (e a b) b ∧
      (∀ u ∈ C (e a b), X a u = X b u) ∧
      ∀ j k, T (e a b) j k →
        ∃ u ∈ C j ∩ C k, ∃ h, X a u h ≠ X b u h := by
    unfold e
    rw [dif_pos hab]
    obtain ⟨hl,hs,hd⟩ := Classical.choose_spec (H a b hab)
    exact ⟨hl,hs,hC _ _ _ hl,hd⟩
  simpa using tested_clique_bound C T X e lab sign p hp orient he hsep Finset.univ

end BoxPiercing
