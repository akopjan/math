module

public import Design
public import IndependentClasses

@[expose] public section
namespace BoxPiercing

/-- The private-block case of the auxiliary-set lemma. The hypotheses
are deterministic properties of the masks to be obtained by sampling. -/
theorem private_case {A U : Type*} [DecidableEq A] [DecidableEq U]
    (s : Finset A) (J : A → Finset A) (R L : ℕ)
    (input target block : A → Finset U)
    (hJ : ∀ a, (J a).card ≤ R)
    (hblocks : ∀ a b, a ≠ b → Disjoint (block a) (block b))
    (havoid : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → b ∉ J a → Disjoint (input a) (block b))
    (hsize : ∀ a ∈ s, L ≤ (((block a) ∩ target a) \ input a).card) :
    ∃ S ⊆ s, ∃ W : Finset U,
      L*s.card ≤ W.card*(2*R+1) ∧
      (∀ a ∈ S, Disjoint W (input a)) ∧
      (∀ u ∈ W, ∃ a ∈ S, u ∈ target a) := by
  classical
  obtain ⟨S,hS,hcard,hind⟩ := independent_classes J R hJ s
  let extra (a : A) := (block a ∩ target a) \ input a
  let W := S.biUnion extra
  have he : ∀ a, extra a ⊆ block a := fun a u hu =>
    (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).1
  have hpair : (↑S : Set A).PairwiseDisjoint extra := by
    intro a ha b hb hab
    exact Disjoint.mono (he a) (he b) (hblocks a b hab)
  have hc : S.card * L ≤ W.card := by
    calc
      _ = ∑ _a ∈ S, L := by simp
      _ ≤ ∑ a ∈ S, (extra a).card :=
        Finset.sum_le_sum (fun a ha => hsize a (hS ha))
      _ = _ := (Finset.card_biUnion hpair).symm
  refine ⟨S,hS,W,?_,?_,?_⟩
  · calc
      L*s.card ≤ L*(S.card*(2*R+1)) := Nat.mul_le_mul_left _ hcard
      _ = (S.card*L)*(2*R+1) := by ring
      _ ≤ W.card*(2*R+1) := Nat.mul_le_mul_right _ hc
  · intro a ha
    rw [Finset.disjoint_left]
    intro u hu hui
    obtain ⟨b,hb,hbu⟩ := Finset.mem_biUnion.mp hu
    by_cases hab : a = b
    · subst b
      exact (Finset.mem_sdiff.mp hbu).2 hui
    · exact (Finset.disjoint_left.mp (havoid a (hS ha) b (hS hb) hab (hind a ha b hb hab))) hui (he b hbu)
  · intro u hu
    obtain ⟨a,ha,hea⟩ := Finset.mem_biUnion.mp hu
    exact ⟨a,ha,(Finset.mem_inter.mp (Finset.mem_sdiff.mp hea).1).2⟩

/-- The shared-block case needs only a greedy matching of tested pairs.
The mask coverage hypothesis can therefore be stated for disjoint pairs. -/
theorem global_case {I U : Type*} [DecidableEq I] [DecidableEq U]
    (n B : ℕ) (allowed : I → I → Prop)
    (C : I → Finset U) (G : Finset U)
    (hp : ∀ F : Finset I, F.card < 2*n →
      ∃ j k, j ≠ k ∧ j ∉ F ∧ k ∉ F ∧ allowed j k)
    (hcoverage : ∀ M : Finset (I × I), M.card = n →
      (∀ a ∈ M, a.1 ≠ a.2 ∧ allowed a.1 a.2) →
      (∀ a ∈ M, ∀ b ∈ M, a ≠ b →
        Disjoint ({a.1,a.2} : Finset I) {b.1,b.2}) →
      B ≤ (G ∩ M.biUnion (fun a => C a.1 ∩ C a.2)).card) :
    ∃ M : Finset (I × I), M.card = n ∧
      (∀ a ∈ M, allowed a.1 a.2) ∧
      ∃ W ⊆ G, B ≤ W.card ∧
        (∀ u ∈ W, ∃ a ∈ M, u ∈ C a.1 ∩ C a.2) := by
  classical
  obtain ⟨M,hM,hgood,hdis⟩ := greedy_pairs n allowed hp
  refine ⟨M,hM,fun a ha => (hgood a ha).2, G ∩ M.biUnion (fun a => C a.1 ∩ C a.2),
    Finset.inter_subset_left, hcoverage M hM hgood hdis, ?_⟩
  intro u hu
  exact Finset.mem_biUnion.mp (Finset.mem_inter.mp hu).2

end BoxPiercing
