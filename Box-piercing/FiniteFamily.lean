module

public import Clique
public import Counting

@[expose] public section
namespace BoxPiercing

/-- A finite family of encoded boxes with bounded corner depth realizes
the packing and piercing estimates simultaneously. This separates geometric
realization from the remaining existence problem for the random labels. -/
theorem encoded_family_bound
    {V I U H A : Type*} [Fintype V] [DecidableEq I] [Nonempty I]
    (C : I → Set U) (T : I → I → I → Prop)
    (X : V → U → H → Bool) (lab : I → V → A) (sign : I → V → Bool)
    (p : ℕ) (hp : 0 < p)
    (orient : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      T i j k ∨ T j i k ∨ T k i j)
    (hC : ∀ i a b, lab i a = lab i b → ∀ u ∈ C i, X a u = X b u)
    (hsep : ∀ a b (J : Finset I), p ≤ J.card →
      (∀ j ∈ J, lab j a = lab j b) → a = b)
    (hinj : Function.Injective (encodedWord C T lab X sign))
    (M : ℕ)
    (depth : ∀ corner : TestCoordinate I A U H → Bool,
      ∃ s : Finset V, (∀ v, (∀ c b,
        encodedWord C T lab X sign v c = some b → corner c = b) → v ∈ s) ∧ s.card ≤ M) :
    let Y := TestCoordinate I A U H → ℝ
    ∃ F : Set (Set Y), F.Finite ∧
      (∀ B ∈ F, ∃ a b : Y, a ≤ b ∧ B = Set.Icc a b) ∧
      (∀ G : Set (Set Y), G ⊆ F → G.Pairwise Disjoint → G.ncard ≤ 2^(p-1)) ∧
      ∀ P : Finset Y, (∀ B ∈ F, ∃ x ∈ P, x ∈ B) →
        Fintype.card V ≤ P.card * M := by
  classical
  dsimp only
  let Y := TestCoordinate I A U H → ℝ
  let B : V → Set Y := fun v => boxOfWord (encodedWord C T lab X sign v)
  have hB : Function.Injective B := boxOfWord_injective.comp hinj
  let F := Finset.univ.image B
  have hF : (↑F : Set (Set Y)) = Set.range B := by
    ext b
    simp [F]
  refine ⟨↑F, F.finite_toSet, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨v,rfl⟩ := (show b ∈ Set.range B by rwa [←hF])
    exact ⟨_,_,fun c => lower_le_upper _,rfl⟩
  · intro G hG hg
    let W := {v : V // B v ∈ G}
    letI : Fintype W := Fintype.ofFinite W
    have hGfin : G.Finite := F.finite_toSet.subset hG
    letI : Fintype G := hGfin.fintype
    let e : W ≃ G := Equiv.ofBijective (fun v => ⟨B v,v.property⟩) ⟨
      fun a b hab => Subtype.ext (hB (congrArg Subtype.val hab)), by
        intro g
        obtain ⟨v,hv⟩ := (show g.val ∈ Set.range B by rw [←hF]; exact hG g.property)
        exact ⟨⟨v,by rw [hv]; exact g.property⟩,Subtype.ext hv⟩⟩
    have hc := encoded_boxes_packing C T (fun v : W => X v)
      (fun i (v : W) => lab i v) (fun i (v : W) => sign i v)
      p hp orient (fun i a b => hC i a b)
      (fun a b J hJ he => Subtype.ext (hsep a b J hJ he))
      (fun a b hab => hg a.property b.property (fun h => hab (Subtype.ext (hB h))))
    rw [← Set.fintypeCard_eq_ncard G, ← Fintype.card_congr e]
    exact hc
  · intro P hP
    have hdepth (x : Y) : (F.filter (fun b => x ∈ b)).card ≤ M := by
      let corner : TestCoordinate I A U H → Bool := fun c => decide (¬ x c ≤ 1)
      have hcorner (v : V) (hx : x ∈ B v) : ∀ c b,
          encodedWord C T lab X sign v c = some b → corner c = b := by
        intro c b hb
        have hlo := hx.1 c
        have hhi := hx.2 c
        change lower (encodedWord C T lab X sign v c) ≤ x c at hlo
        change x c ≤ upper (encodedWord C T lab X sign v c) at hhi
        rw [hb] at hlo hhi
        cases b <;> simp [lower,upper,corner] at * <;> linarith
      obtain ⟨s,hs,hsc⟩ := depth corner
      have hsub : F.filter (fun b => x ∈ b) ⊆ s.image B := by
        intro b hb
        obtain ⟨hbF,hx⟩ := Finset.mem_filter.mp hb
        obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hbF
        exact Finset.mem_image.mpr ⟨v,hs v (hcorner v hx),rfl⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hsc)
    have h := piercing_from_depth F P M hdepth hP
    simpa [F,Finset.card_image_of_injective _ hB] using h

end BoxPiercing
