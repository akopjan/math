module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

@[expose] public section
namespace BoxPiercing

/-- Restriction to the complement of W determines a string satisfying all
the given predictions, provided that every position in W is predicted
using only positions outside W. This is the finite counting step in the
depth argument. -/
theorem prediction_injective {U Q J : Type*} (C D : J → Set U)
    (predict : ∀ j, (C j → Q) → (D j → Q))
    (W : Set U)
    (hout : ∀ j, C j ⊆ Wᶜ)
    (hcover : W ⊆ ⋃ j, D j) :
    Function.Injective
      (fun x : {x : U → Q // ∀ j, ∀ u : D j,
        x u = predict j (fun v : C j => x v) u} =>
          fun u : (Wᶜ : Set U) => x.val u) := by
  intro a b hab
  apply Subtype.ext
  funext u
  by_cases hu : u ∈ W
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hcover hu)
    have heq : (fun v : C j => a.val v) = (fun v : C j => b.val v) := by
      funext v
      exact congrFun hab ⟨v.val, hout j v.property⟩
    calc
      a.val u = predict j (fun v : C j => a.val v) ⟨u,hj⟩ := a.property j ⟨u,hj⟩
      _ = predict j (fun v : C j => b.val v) ⟨u,hj⟩ := by rw [heq]
      _ = b.val u := (b.property j ⟨u,hj⟩).symm
  · exact congrFun hab ⟨u, hu⟩

/-- The number of possible strings after predicting W is at most the
alphabet size to the power of the number of remaining positions. -/
theorem prediction_card {U Q J : Type*} [Fintype U] [Fintype Q]
    (C D : J → Set U) (predict : ∀ j, (C j → Q) → (D j → Q))
    (W : Set U) (hout : ∀ j, C j ⊆ Wᶜ) (hcover : W ⊆ ⋃ j, D j) :
    letI := Fintype.ofFinite {x : U → Q // ∀ j, ∀ u : D j,
        x u = predict j (fun v : C j => x v) u}
    letI := Fintype.ofFinite (Wᶜ : Set U)
    Fintype.card {x : U → Q // ∀ j, ∀ u : D j,
        x u = predict j (fun v : C j => x v) u} ≤
      Fintype.card Q ^ Fintype.card (Wᶜ : Set U) := by
  classical
  letI := Fintype.ofFinite {x : U → Q // ∀ j, ∀ u : D j,
        x u = predict j (fun v : C j => x v) u}
  letI := Fintype.ofFinite (Wᶜ : Set U)
  have h := Fintype.card_le_of_injective _ (prediction_injective C D predict W hout hcover)
  simpa [Fintype.card_fun] using h

/-- Finite union bound for independent samples at the vertices. The inequality
in the hypothesis bounds the number of bad assignments by a quantity strictly
smaller than the total number of assignments. -/
theorem simultaneous_depth
    {V C Ω : Type*} [Fintype V] [Fintype C] [Fintype Ω] [DecidableEq Ω]
    (good : C → V → Finset Ω) (b D : ℕ)
    (hg : ∀ c v, (good c v).card ≤ b)
    (hn : Fintype.card C * (Fintype.card V).choose D *
      (b^D * (Fintype.card Ω)^(Fintype.card V-D)) <
        (Fintype.card Ω)^(Fintype.card V)) :
    ∃ f : V → Ω, ∀ c, (Finset.univ.filter (fun v => f v ∈ good c v)).card < D := by
  classical
  let K := (Finset.univ : Finset C) ×ˢ (Finset.univ : Finset V).powersetCard D
  let event (a : C × Finset V) := Fintype.piFinset (fun v =>
    if v ∈ a.2 then good a.1 v else Finset.univ)
  let bad := K.biUnion event
  have hcard : ∀ a ∈ K, (event a).card ≤ b^D * (Fintype.card Ω)^(Fintype.card V-D) := by
    intro a ha
    have hT := (Finset.mem_powersetCard.mp (Finset.mem_product.mp ha).2).2
    calc
      _ = ∏ v : V, (if v ∈ a.2 then good a.1 v else Finset.univ).card := Fintype.card_piFinset _
      _ ≤ ∏ v : V, if v ∈ a.2 then b else Fintype.card Ω := by
        apply Finset.prod_le_prod'
        intro v _
        split <;> rename_i hv
        · simp [hv, hg]
        · simp [hv]
      _ = b^D * (Fintype.card Ω)^(Fintype.card V-D) := by
        rw [Finset.prod_ite]
        simp only [Finset.prod_const]
        have h₁ : (Finset.univ.filter (fun v => v ∈ a.2)) = a.2 := by ext v; simp
        have h₂ : (Finset.univ.filter (fun v => v ∉ a.2)) = Finset.univ \ a.2 := by ext v; simp
        rw [h₁,h₂,Finset.card_sdiff_of_subset (Finset.subset_univ _),hT,Finset.card_univ]
  have hb : bad.card < (Finset.univ : Finset (V → Ω)).card := by
    calc
      _ ≤ K.card * (b^D * (Fintype.card Ω)^(Fintype.card V-D)) :=
        Finset.card_biUnion_le_card_mul _ _ _ hcard
      _ < _ := by
        simpa [K, Finset.card_powersetCard, Fintype.card_fun] using hn
  obtain ⟨f,_,hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hb
  refine ⟨f,?_⟩
  intro c
  by_contra! hc
  obtain ⟨T,hT,hTc⟩ := Finset.exists_subset_card_eq hc
  apply hf
  apply Finset.mem_biUnion.mpr
  refine ⟨(c,T), Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _,hTc⟩⟩,?_⟩
  apply Fintype.mem_piFinset.mpr
  intro v
  by_cases hv : v ∈ T
  · simpa [hv] using (Finset.mem_filter.mp (hT hv)).2
  · simp [hv]

/-- Bounding the depth controls the size of every piercing set. -/
theorem piercing_from_depth {X : Type*} [∀ (x : X) (B : Set X), Decidable (x ∈ B)] (F : Finset (Set X)) (P : Finset X) (M : ℕ)
    (hdepth : ∀ x, (F.filter (fun B => x ∈ B)).card ≤ M)
    (hp : ∀ B ∈ F, ∃ x ∈ P, x ∈ B) :
    F.card ≤ P.card * M := by
  classical
  have he : F = P.biUnion (fun x => F.filter (fun B => x ∈ B)) := by
    ext B
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro h
      obtain ⟨x,hx,hxB⟩ := hp B h
      exact ⟨x,hx,h,hxB⟩
    · rintro ⟨x,hx,h,hxB⟩
      exact h
  conv_lhs => rw [he]
  exact Finset.card_biUnion_le_card_mul _ _ _ (fun x _ => hdepth x)

/-- Count a union of prediction certificates. Each certificate may have
a different set of unseen positions, but all have at most M possible
restrictions to the complement of those positions. -/
theorem certificate_union_bound {U Q J : Type*}
    [Fintype U] [Fintype Q] [Nonempty Q] [Fintype J] [DecidableEq U] [DecidableEq Q]
    (valid : J → (U → Q) → Prop) [∀ j x, Decidable (valid j x)]
    (W : J → Finset U) (B : ℕ)
    (hB : ∀ j, B ≤ (W j).card)
    (hdet : ∀ j, Function.Injective
      (fun x : {x : U → Q // valid j x} =>
        fun u : (Finset.univ \ W j : Finset U) => x.val u))
    (good : Finset (U → Q)) (hgood : ∀ x ∈ good, ∃ j, valid j x) :
    good.card ≤ Fintype.card J * (Fintype.card Q)^(Fintype.card U - B) := by
  classical
  let events (j : J) := Finset.univ.filter (valid j)
  have he (j : J) : (events j).card ≤ (Fintype.card Q)^(Fintype.card U - B) := by
    have h := Fintype.card_le_of_injective _ (hdet j)
    have h' : (events j).card ≤ Fintype.card Q ^ (Fintype.card U - (W j).card) := by
      have h₁ : Fintype.card {x : U → Q // valid j x} = (events j).card := by
        exact Fintype.card_of_subtype _ (by simp [events])
      rw [h₁, Fintype.card_fun, Fintype.card_coe,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at h
      exact h
    exact h'.trans (Nat.pow_le_pow_right Fintype.card_pos (Nat.sub_le_sub_left (hB j) _))
  have hsub : good ⊆ (Finset.univ : Finset J).biUnion events := by
    intro x hx
    obtain ⟨j,hj⟩ := hgood x hx
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,by simp [events,hj]⟩
  calc
    _ ≤ ((Finset.univ : Finset J).biUnion events).card := Finset.card_le_card hsub
    _ ≤ _ := by
      simpa using (Finset.card_biUnion_le_card_mul (Finset.univ : Finset J)
        events ((Fintype.card Q)^(Fintype.card U - B)) (fun j _ => he j))

end BoxPiercing
