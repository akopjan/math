module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

@[expose] public section
namespace BoxPiercing

/-- A family of directed exclusion lists of size at most R has an
independent subset of size at least |s|/(2R+1). -/
theorem independent_classes {A : Type*} [DecidableEq A] (J : A → Finset A)
    (R : ℕ) (hJ : ∀ a, (J a).card ≤ R) (s : Finset A) :
    ∃ S ⊆ s, s.card ≤ S.card * (2*R+1) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → b ∉ J a := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · let indeg : A → ℕ := fun a => (s.filter (fun b => a ∈ J b)).card
      have hav : ∑ a ∈ s, indeg a ≤ s.card * R := by
        calc
          _ = ∑ a ∈ s, ∑ b ∈ s, if a ∈ J b then 1 else 0 := by
            simp [indeg, Finset.sum_boole]
          _ = ∑ b ∈ s, ∑ a ∈ s, if a ∈ J b then 1 else 0 := Finset.sum_comm
          _ = ∑ b ∈ s, (s.filter (fun a => a ∈ J b)).card := by
            apply Finset.sum_congr rfl
            intro b hb
            rw [Finset.sum_boole]
            rfl
          _ ≤ ∑ _b ∈ s, R := by
            apply Finset.sum_le_sum
            intro a ha
            exact (Finset.card_le_card (by
              intro b hb
              exact (Finset.mem_filter.mp hb).2)).trans (hJ a)
          _ = _ := by simp
      have hmin : ∃ a ∈ s, indeg a ≤ R := by
        by_contra! h
        have H : s.card * (R+1) ≤ ∑ a ∈ s, indeg a := by
          calc
            _ = ∑ _a ∈ s, (R+1) := by simp
            _ ≤ _ := Finset.sum_le_sum (fun a ha => by have := h a ha; omega)
        have hpos := Finset.card_pos.mpr hs
        rw [Nat.mul_add, Nat.mul_one] at H
        omega
      obtain ⟨a,ha,hia⟩ := hmin
      let bad := insert a (J a ∪ s.filter (fun b => a ∈ J b))
      let t := s \ bad
      have hb : bad.card ≤ 2*R+1 := by
        have H := Finset.card_insert_le (a := a) (s := J a ∪ s.filter (fun b => a ∈ J b))
        have H' := Finset.card_union_le (J a) (s.filter (fun b => a ∈ J b))
        change (s.filter (fun b => a ∈ J b)).card ≤ R at hia
        have H'' := hJ a
        change bad.card ≤ _
        change bad.card ≤ _ at H
        omega
      have hsub : t ⊆ s := Finset.sdiff_subset
      have hstrict : t ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, by
        intro he
        have h := Finset.mem_sdiff.mp (show a ∈ t from he ▸ ha)
        exact h.2 (Finset.mem_insert_self _ _)⟩
      obtain ⟨S,hS,hc,hind⟩ := ih t hstrict
      have han : a ∉ S := fun h => (Finset.mem_sdiff.mp (hS h)).2 (Finset.mem_insert_self _ _)
      refine ⟨insert a S, Finset.insert_subset ha (hS.trans hsub), ?_, ?_⟩
      · have hsize := Finset.card_le_card_sdiff_add_card (s := s) (t := bad)
        change s.card ≤ t.card + bad.card at hsize
        rw [Finset.card_insert_of_notMem han, Nat.add_mul, Nat.one_mul]
        omega
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · rcases Finset.mem_insert.mp hv with rfl | hv'
          · contradiction
          · intro h
            exact (Finset.mem_sdiff.mp (hS hv')).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
        · rcases Finset.mem_insert.mp hv with rfl | hv'
          · intro h
            exact (Finset.mem_sdiff.mp (hS hu')).2 (Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hsub (hS hu'),h⟩)))
          · exact hind u hu' v hv' huv
    · have he := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      exact ⟨∅,by simp⟩

end BoxPiercing
