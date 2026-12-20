module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

@[expose] public section
namespace BoxPiercing

variable {V I A : Type*} [DecidableEq V] [DecidableEq I]

/-- A complete graph whose edges are colored by I. -/
def RainbowFree (e : V → V → I) : Prop :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    e a b = e a c ∨ e a b = e b c ∨ e a c = e b c

/-- Connectedness expressed by the absence of a nontrivial cut. -/
def MonoConnected (s : Finset V) (e : V → V → I) (i : I) : Prop :=
  ∀ f : V → Prop,
    (∀ a ∈ s, ∀ b ∈ s, a ≠ b → e a b = i → (f a ↔ f b)) →
    ∀ a ∈ s, ∀ b ∈ s, (f a ↔ f b)

/-- A Gallai coloring has a monochromatic spanning connected subgraph.
This elementary proof adds vertices one at a time. -/
theorem mono_connected [Nonempty I] (e : V → V → I)
    (hr : RainbowFree e)
    (s : Finset V) : ∃ i, MonoConnected s e i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Classical.choice inferInstance, by simp [MonoConnected]⟩
  | @insert x t hxt ih =>
    obtain ⟨i, hi⟩ := ih
    by_cases h : ∃ y ∈ t, e x y = i
    · obtain ⟨y, hy, hxy⟩ := h
      refine ⟨i, ?_⟩
      intro f hf a ha b hb
      have ht : ∀ a ∈ t, ∀ b ∈ t, (f a ↔ f b) := hi f (by
        intro a ha b hb hab hc
        exact hf a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab hc)
      have hxyf := hf x (Finset.mem_insert_self x t) y (Finset.mem_insert_of_mem hy)
        (by rintro rfl; exact hxt hy) hxy
      have hall : ∀ z ∈ insert x t, (f z ↔ f y) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hxyf
        · exact ht z hz y hy
      exact (hall a ha).trans (hall b hb).symm
    · by_cases ht : t.Nonempty
      · obtain ⟨y, hy⟩ := ht
        have hconstant : ∀ z ∈ t, e x z = e x y := by
          have hprop := hi (fun z => e x z = e x y) (by
            intro a ha b hb hab hc
            have hxa : x ≠ a := by rintro rfl; exact hxt ha
            have hxb : x ≠ b := by rintro rfl; exact hxt hb
            rcases hr x a b hxa hxb hab with he | he | he
            · rw [he]
            · exact False.elim (h ⟨a, ha, he.trans hc⟩)
            · exact False.elim (h ⟨b, hb, he.trans hc⟩))
          intro z hz
          exact (hprop z hz y hy).2 rfl
        refine ⟨e x y, ?_⟩
        intro f hf a ha b hb
        have hall : ∀ z ∈ insert x t, (f x ↔ f z) := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · rfl
          · exact hf x (Finset.mem_insert_self x t) z (Finset.mem_insert_of_mem hz)
              (by rintro rfl; exact hxt hz) (hconstant z hz)
        exact (hall a ha).symm.trans (hall b hb)
      · have ht' : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
        subst t
        exact ⟨i, by simp [MonoConnected]⟩

/-- A monochromatic connected subgraph has only one value of any label
that is preserved along edges of its color. -/
theorem mono_label {s : Finset V} {e : V → V → I} {i : I}
    (h : MonoConnected s e i) (label : V → A)
    (he : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → e a b = i → label a = label b) :
    ∀ a ∈ s, ∀ b ∈ s, label a = label b := by
  intro a ha b hb
  have h' := h (fun z => label a = label z) (by
    intro u hu v hv huv hc
    rw [he u hu v hv huv hc])
  exact (h' a ha b hb).1 rfl

/-- If p distinct labels identify a vertex, a rainbow-free clique with
opposite binary signs on each witnessing edge has at most 2^(p-1) vertices. -/
theorem binary_split_bound [Nonempty I] (e : V → V → I)
    (hr : RainbowFree e)
    (label : I → V → A) (sign : I → V → Bool) (p : ℕ)
    (he : ∀ a b, a ≠ b →
      label (e a b) a = label (e a b) b ∧ sign (e a b) a ≠ sign (e a b) b)
    (hsep : ∀ a b (J : Finset I), p ≤ J.card →
      (∀ j ∈ J, label j a = label j b) → a = b) :
    ∀ (r : ℕ) (s : Finset V) (used : Finset I), p ≤ used.card + r + 1 →
      (∀ j ∈ used, ∀ a ∈ s, ∀ b ∈ s, label j a = label j b ∧ sign j a = sign j b) →
      s.card ≤ 2 ^ r := by
  classical
  intro r
  induction r with
  | zero =>
    intro s used hcard hu
    simp only [pow_zero]
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra hab
    let i := e a b
    have hi : i ∉ used := fun him => (he a b hab).2 (hu i him a ha b hb).2
    apply hab
    apply hsep a b (insert i used) (by simpa [Finset.card_insert_of_notMem hi] using hcard)
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (he a b hab).1
    · exact (hu j hj a ha b hb).1
  | succ r ih =>
    intro s used hcard hu
    by_cases hs : s.card ≤ 1
    · exact hs.trans (Nat.one_le_pow _ _ (by decide))
    obtain ⟨i, hi⟩ := mono_connected e hr s
    have hnot : i ∉ used := by
      intro him
      apply hs
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have H := hi (fun z => z = a) (by
        intro u hu' v hv huv hc
        have hne := (he u v huv).2
        rw [hc] at hne
        exact False.elim (hne (hu i him u hu' v hv).2))
      exact ((H a ha b hb).1 rfl).symm
    have hall : ∀ a ∈ s, ∀ b ∈ s, label i a = label i b :=
      mono_label hi (label i) (by
        intro a ha b hb hab hc
        simpa [hc] using (he a b hab).1)
    have hcard' : p ≤ (insert i used).card + r + 1 := by
      rw [Finset.card_insert_of_notMem hnot]
      omega
    have hsplit (b : Bool) : (s.filter (fun v => sign i v = b)).card ≤ 2 ^ r := by
      apply ih _ (insert i used) hcard'
      intro j hj a ha c hc
      simp only [Finset.mem_filter] at ha hc
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨hall a ha.1 c hc.1, ha.2.trans hc.2.symm⟩
      · exact hu j hj a ha.1 c hc.1
    have hsum : (s.filter (fun v => sign i v = true)).card +
        (s.filter (fun v => sign i v = false)).card = s.card := by
      simpa using Finset.card_filter_add_card_filter_not
        (s := s) (p := fun v => sign i v = true)
    rw [pow_succ, ← hsum]
    have h₁ := hsplit true
    have h₂ := hsplit false
    omega

theorem gallai_clique_bound [Nonempty I] (e : V → V → I)
    (hr : RainbowFree e)
    (label : I → V → A) (sign : I → V → Bool) (p : ℕ) (hp : 0 < p)
    (he : ∀ a b, a ≠ b →
      label (e a b) a = label (e a b) b ∧ sign (e a b) a ≠ sign (e a b) b)
    (hsep : ∀ a b (J : Finset I), p ≤ J.card →
      (∀ j ∈ J, label j a = label j b) → a = b)
    (s : Finset V) : s.card ≤ 2 ^ (p - 1) := by
  apply binary_split_bound e hr label sign p he hsep (p - 1) s ∅
  · simp
    omega
  · simp

end BoxPiercing
