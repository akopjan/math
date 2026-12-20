module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

@[expose] public section
namespace BoxPiercing

/-- Each type has a distinguished label and two bounded sets of other labels. -/
structure SlotType (L : Type*) [DecidableEq L] (R : ℕ) where
  a : L
  A : Finset L
  B : Finset L
  A_sub : A ⊆ B
  a_not : a ∉ B
  A_card : A.card ≤ R
  B_card : B.card ≤ R^2 + R

variable {L : Type*} [DecidableEq L] {R : ℕ}

/-- An arrow represents an exemption from being distinguished in a triple. -/
def Arc (v w : SlotType L R) : Prop :=
  w.a ∈ v.A ∧ w.A ⊆ v.B ∧ v.a ∉ w.B

theorem arc_asymm {v w : SlotType L R} (h : Arc v w) : ¬ Arc w v := by
  intro h'
  exact h.2.2 (w.A_sub h'.1)

theorem arc_no_triangle {u v w : SlotType L R}
    (h₁ : Arc u v) (h₂ : Arc v w) (h₃ : Arc w u) : False :=
  h₁.2.2 (h₂.2.1 h₃.1)

/-- At least one member of every triple is a sink in its induced digraph. -/
theorem triple_sink (u v w : SlotType L R) :
    (¬ Arc u v ∧ ¬ Arc u w) ∨
    (¬ Arc v u ∧ ¬ Arc v w) ∨
    (¬ Arc w u ∧ ¬ Arc w v) := by
  have h₁ := @arc_asymm L _ R u v
  have h₂ := @arc_asymm L _ R v w
  have h₃ := @arc_asymm L _ R w u
  have h₄ := @arc_asymm L _ R v u
  have h₅ := @arc_asymm L _ R w v
  have h₆ := @arc_asymm L _ R u w
  have h₇ := @arc_no_triangle L _ R u v w
  have h₈ := @arc_no_triangle L _ R u w v
  tauto

/-- For a class containing more than R(R²+R+1) labels, every collection
of at most R types has a common predecessor whose label lies in that class. -/
theorem common_predecessor
    (K : Finset L) (hK : R * (R^2 + R + 1) < K.card)
    {ι : Type*} (S : Finset ι) (hS : S.card ≤ R) (v : ι → SlotType L R) :
    ∃ u : SlotType L R, u.a ∈ K ∧ ∀ j ∈ S, Arc u (v j) := by
  classical
  let A := S.image (fun j => (v j).a)
  let B := A ∪ S.biUnion (fun j => (v j).A)
  let forbidden := A ∪ S.biUnion (fun j => (v j).B)
  have hA : A.card ≤ R := (Finset.card_image_le).trans hS
  have hB₀ : (S.biUnion fun j => (v j).A).card ≤ R * R := by
    calc
      _ ≤ S.card * R := Finset.card_biUnion_le_card_mul _ _ _ (fun j _ => (v j).A_card)
      _ ≤ _ := Nat.mul_le_mul_right _ hS
  have hB : B.card ≤ R^2 + R := by
    have H := (Finset.card_union_le A (S.biUnion fun j => (v j).A))
    change B.card ≤ _
    rw [pow_two]
    change B.card ≤ A.card + (S.biUnion fun j => (v j).A).card at H
    omega
  have hfor : forbidden.card ≤ R * (R^2 + R + 1) := by
    have H := Finset.card_union_le A (S.biUnion fun j => (v j).B)
    have H' : (S.biUnion fun j => (v j).B).card ≤ R * (R^2 + R) :=
      (Finset.card_biUnion_le_card_mul _ _ _ (fun j _ => (v j).B_card)).trans
        (Nat.mul_le_mul_right _ hS)
    rw [Nat.mul_add, Nat.mul_one]
    change forbidden.card ≤ A.card + (S.biUnion fun j => (v j).B).card at H
    omega
  obtain ⟨a, haK, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card (hfor.trans_lt hK)
  have hsub : B ⊆ forbidden := by
    intro b hb
    rcases Finset.mem_union.mp hb with h | h
    · exact Finset.mem_union_left _ h
    · obtain ⟨j, hj, hb⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, (v j).A_sub hb⟩)
  let u : SlotType L R := ⟨a, A, B, Finset.subset_union_left,
    fun h => ha (hsub h), hA, hB⟩
  refine ⟨u, haK, ?_⟩
  intro j hj
  refine ⟨Finset.mem_image_of_mem _ hj, ?_, ?_⟩
  · intro b hb
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, hb⟩)
  · intro hb
    exact ha (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, hb⟩))

/-- Greedy disjoint-pair selection used in the shared-block case.
The hypothesis is supplied by the common-predecessor property. -/
theorem greedy_pairs {I : Type*} [DecidableEq I] (n : ℕ) (allowed : I → I → Prop)
    (h : ∀ F : Finset I, F.card < 2*n →
      ∃ j k, j ≠ k ∧ j ∉ F ∧ k ∉ F ∧ allowed j k) :
    ∃ M : Finset (I × I), M.card = n ∧
      (∀ a ∈ M, a.1 ≠ a.2 ∧ allowed a.1 a.2) ∧
      (∀ a ∈ M, ∀ b ∈ M, a ≠ b →
        Disjoint ({a.1, a.2} : Finset I) {b.1, b.2}) := by
  classical
  have step : ∀ t ≤ n, ∃ M : Finset (I × I), M.card = t ∧
      (∀ a ∈ M, a.1 ≠ a.2 ∧ allowed a.1 a.2) ∧
      (∀ a ∈ M, ∀ b ∈ M, a ≠ b →
        Disjoint ({a.1, a.2} : Finset I) {b.1, b.2}) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨∅, by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨M, hM, hgood, hdis⟩ := ih (by omega)
      let F : Finset I := M.biUnion (fun a => {a.1, a.2})
      have hF : F.card ≤ M.card * 2 := Finset.card_biUnion_le_card_mul _ _ _ (by
        intro a ha
        by_cases ha' : a.1 = a.2
        · simp [ha']
        · simp [ha'])
      obtain ⟨j,k,hjk,hj,hk,ha⟩ := h F (by omega)
      have hnew : (j,k) ∉ M := by
        intro hm
        exact hj (Finset.mem_biUnion.mpr ⟨(j,k),hm,by simp⟩)
      have hnewdis : ∀ a ∈ M, Disjoint ({j,k} : Finset I) {a.1,a.2} := by
        intro a ham
        rw [Finset.disjoint_left]
        intro x hx hxa
        have hxf : x ∈ F := Finset.mem_biUnion.mpr ⟨a,ham,hxa⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hj hxf
        · exact hk hxf
      refine ⟨insert (j,k) M, by rw [Finset.card_insert_of_notMem hnew, hM], ?_, ?_⟩
      · intro a ham
        rcases Finset.mem_insert.mp ham with rfl | ham
        · exact ⟨hjk,ha⟩
        · exact hgood a ham
      · intro a ham b hbm hab
        rcases Finset.mem_insert.mp ham with rfl | ham
        · rcases Finset.mem_insert.mp hbm with rfl | hbm
          · exact False.elim (hab rfl)
          · exact hnewdis b hbm
        · rcases Finset.mem_insert.mp hbm with rfl | hbm
          · exact (hnewdis a ham).symm
          · exact hdis a ham b hbm hab
  exact step n le_rfl

end BoxPiercing
