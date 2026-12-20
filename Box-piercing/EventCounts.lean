module

public import Sampling

@[expose] public section
namespace BoxPiercing

/-- A convenient finite lower bound for unions from single-event and
pair-intersection counts. The ordered-pair bound suffices here. -/
theorem lower_union_card {A Ω : Type*} [DecidableEq A] [DecidableEq Ω]
    (s : Finset A) (event : A → Finset Ω) (l u : ℕ)
    (hl : ∀ a ∈ s, l ≤ (event a).card)
    (hu : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (event a ∩ event b).card ≤ u) :
    s.card*l ≤ (s.biUnion event).card + s.card*s.card*u := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h := ih (fun b hb => hl b (Finset.mem_insert_of_mem hb))
      (fun b hb c hc hbc => hu b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc) hbc)
    have hs : event a ∩ s.biUnion event = s.biUnion (fun b => event a ∩ event b) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hx,b,hb,hxb⟩
        exact ⟨b,hb,hx,hxb⟩
      · rintro ⟨b,hb,hxa,hxb⟩
        exact ⟨hxa,b,hb,hxb⟩
    have hI : (event a ∩ s.biUnion event).card ≤ s.card*u := by
      rw [hs]
      exact Finset.card_biUnion_le_card_mul _ _ _ (fun b hb =>
        hu a (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb)))
    have hL := hl a (Finset.mem_insert_self _ _)
    have hU := Finset.card_union_add_card_inter (event a) (s.biUnion event)
    rw [Finset.card_insert_of_notMem ha,Finset.biUnion_insert]
    have hh : s.card*s.card*u + s.card*u ≤ (s.card+1)*(s.card+1)*u := by
      calc
        _ = (s.card*(s.card+1))*u := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
    rw [Nat.add_mul,Nat.one_mul]
    omega

/-- Exact count of rows satisfying independent coordinate restrictions. -/
theorem independent_event_card {I Q : Type*} [Fintype I] [Fintype Q]
    [DecidableEq I] [DecidableEq Q] (S : Finset I) (allows : I → Finset Q)
    (b : ℕ) (hb : ∀ i ∈ S, (allows i).card = b) :
    (Finset.univ.filter (fun f : I → Q => ∀ i ∈ S, f i ∈ allows i)).card =
      b^S.card * Fintype.card Q^(Fintype.card I-S.card) := by
  classical
  have h : (Finset.univ.filter (fun f : I → Q => ∀ i ∈ S, f i ∈ allows i)) =
      Fintype.piFinset (fun i => if i ∈ S then allows i else Finset.univ) := by
    ext f
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro hf i
      by_cases hi : i ∈ S
      · simpa [hi] using hf i hi
      · simp [hi]
    · intro hf i hi
      simpa [hi] using hf i
  rw [h,Fintype.card_piFinset]
  simp only [apply_ite,Finset.card_univ]
  rw [Finset.prod_ite]
  have h₁ : (Finset.univ.filter (fun i => i ∈ S)) = S := by ext i; simp
  have h₂ : (Finset.univ.filter (fun i => i ∉ S)) = Finset.univ \ S := by ext i; simp
  rw [h₁,h₂]
  have h₃ : (∏ i ∈ S, (allows i).card) = b^S.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl hb
  rw [h₃,Finset.prod_const,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]

/-- Assigning given values on S costs exactly one factor of the alphabet
size per specified position. -/
theorem prescribed_event_card {I Q : Type*} [Fintype I] [Fintype Q]
    [DecidableEq I] [DecidableEq Q] (S : Finset I) (v : I → Q) :
    (Finset.univ.filter (fun f : I → Q => ∀ i ∈ S, f i = v i)).card =
      Fintype.card Q^(Fintype.card I-S.card) := by
  simpa using independent_event_card S (fun i => {v i}) 1 (fun _ _ => Finset.card_singleton _)

end BoxPiercing
