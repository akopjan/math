module

public import AntiDurer.Defs
public import AntiDurer.Counting

public section

/-!
# From local non-unfoldability to a lower bound on the number of sheets

The theorems are about actual finite families of polygonal faces and their
planar developments.  No existence of geometric obstruction blocks is
assumed implicitly.
-/

namespace AntiDurer

open FlatDurer SimpleGraph

theorem hinge_symmetric {φ : Finset E3 → E3 → E2} {A B : Finset E3}
    (h : Hinged φ A B) : Hinged φ B A := by
  obtain ⟨p, q, hpq, hpA, hqA, hpB, hqB, h₁, h₂⟩ := h
  exact ⟨p, q, hpq, hpB, hqB, hpA, hqA, h₁.symm, h₂.symm⟩

/-- Hinges are permitted only between faces in the same sheet. -/
@[expose] def hingeGraph {S : Type*} (F : Finset (Finset E3))
    (φ : Finset E3 → E3 → E2) (sheet : {T // T ∈ F} → S) :
    SimpleGraph {T // T ∈ F} where
  Adj A B := A ≠ B ∧ sheet A = sheet B ∧ Hinged φ A.val B.val
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.1.symm, hinge_symmetric h.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Retain just the edges whose endpoints have the same group label. -/
@[expose] def withinGroups {V L : Type*} (G : SimpleGraph V) (label : V → L) :
    SimpleGraph V where
  Adj A B := G.Adj A B ∧ label A = label B
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => (G.ne_of_adj h.1) rfl⟩

/-- Every edge crossing group boundaries has a coarse edge label.  If at
most two faces contain each coarse edge, different face edges have
different labels. -/
theorem crossing_edges_card_le {L : Type*} (F : Finset (Finset E3))
    (φ : Finset E3 → E3 → E2) (G : SimpleGraph {T // T ∈ F})
    (label : {T // T ∈ F} → L)
    (hadj : ∀ A B, G.Adj A B → Hinged φ A.val B.val)
    (E : Finset (Finset E3))
    (hcross : ∀ A B, G.Adj A B → label A ≠ label B →
      ∀ p q, p ≠ q → p ∈ A.val → q ∈ A.val → p ∈ B.val → q ∈ B.val →
        ({p, q} : Finset E3) ∈ E)
    (htwo : ∀ e ∈ E, (F.filter fun T => e ⊆ T).card ≤ 2) :
    Nat.card (G.edgeSet \ (withinGroups G label).edgeSet : Set (Sym2 {T // T ∈ F})) ≤
      E.card := by
  classical
  let V := {T // T ∈ F}
  let X : Set (Sym2 V) := G.edgeSet \ (withinGroups G label).edgeSet
  have hpair : ∀ e ∈ E, ∀ a b c : V, a ≠ b → e ⊆ a.val → e ⊆ b.val → e ⊆ c.val →
      c = a ∨ c = b := by
    intro e he a b c hab ha hb hc
    by_contra hne
    push Not at hne
    have hab' : a.val ≠ b.val := fun h => hab (Subtype.ext h)
    have hca : c.val ≠ a.val := fun h => hne.1 (Subtype.ext h)
    have hcb : c.val ≠ b.val := fun h => hne.2 (Subtype.ext h)
    have hsubset : ({a.val, b.val, c.val} : Finset (Finset E3)) ⊆
        F.filter fun T => e ⊆ T := by
      intro T hT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨a.property, ha⟩
      · exact Finset.mem_filter.mpr ⟨b.property, hb⟩
      · exact Finset.mem_filter.mpr ⟨c.property, hc⟩
    have hcard := (Finset.card_le_card hsubset).trans (htwo e he)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton] at hcard
    · omega
    · simpa using hcb.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab', hca.symm⟩
  have hex : ∀ e : X, ∃ l : {l // l ∈ E},
      ∀ a b : V, e.val = s(a, b) → l.val ⊆ a.val ∧ l.val ⊆ b.val := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h a b =>
      have hab : G.Adj a b := G.mem_edgeSet.mp he.1
      have hlabel : label a ≠ label b := by
        intro h
        exact he.2 ((withinGroups G label).mem_edgeSet.mpr ⟨hab, h⟩)
      obtain ⟨p, q, hpq, hpa, hqa, hpb, hqb, _, _⟩ := hadj a b hab
      have hE := hcross a b hab hlabel p q hpq hpa hqa hpb hqb
      have hsa : ({p, q} : Finset E3) ⊆ a.val := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsb : ({p, q} : Finset E3) ⊆ b.val := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      refine ⟨⟨{p, q}, hE⟩, ?_⟩
      intro c d h
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hsa, hsb⟩
      · exact ⟨hsb, hsa⟩
  let edgeLabel : X → {l // l ∈ E} := fun e => Classical.choose (hex e)
  have edgeLabel_spec : ∀ e : X, ∀ a b : V, e.val = s(a, b) →
      (edgeLabel e).val ⊆ a.val ∧ (edgeLabel e).val ⊆ b.val :=
    fun e => Classical.choose_spec (hex e)
  have hinj : Function.Injective edgeLabel := by
    rintro ⟨e, he⟩ ⟨f, hf⟩ hlabel
    induction e using Sym2.ind with
    | h a b =>
      induction f using Sym2.ind with
      | h c d =>
        have hab : a ≠ b := G.ne_of_adj (G.mem_edgeSet.mp he.1)
        have hcd : c ≠ d := G.ne_of_adj (G.mem_edgeSet.mp hf.1)
        have h₁ := edgeLabel_spec ⟨s(a, b), he⟩ a b rfl
        have h₂ := edgeLabel_spec ⟨s(c, d), hf⟩ c d rfl
        rw [← hlabel] at h₂
        have hc := hpair _ (edgeLabel ⟨s(a, b), he⟩).property a b c hab h₁.1 h₁.2 h₂.1
        have hd := hpair _ (edgeLabel ⟨s(a, b), he⟩).property a b d hab h₁.1 h₁.2 h₂.2
        apply Subtype.ext
        rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
        · exact False.elim (hcd rfl)
        · rfl
        · exact Sym2.eq_swap
        · exact False.elim (hcd rfl)
  exact (Nat.card_le_card_of_injective edgeLabel hinj).trans_eq (Nat.card_eq_finsetCard E)

/-- A quantitative obstruction theorem for an actual developed face
family, with overlap forbidden within each connected sheet. -/
theorem developed_cells_count {S I : Type*} [Finite S] [Finite I]
    (F : Finset (Finset E3)) (φ : Finset E3 → E3 → E2)
    (sheet : {T // T ∈ F} → S)
    (hdev : IsDevelopment F φ)
    (hconn : ∀ A B, sheet A = sheet B → (hingeGraph F φ sheet).Reachable A B)
    (hno : ∀ A B : {T // T ∈ F}, sheet A = sheet B → A ≠ B →
      ¬ (interior (tile φ A.val) ∩ interior (tile φ B.val)).Nonempty)
    (cell : I → Finset (Finset E3))
    (hsub : ∀ i, cell i ⊆ F)
    (hdisj : ∀ i j, i ≠ j → Disjoint (cell i) (cell j))
    (hnonet : ∀ i, ∀ ψ : Finset E3 → E3 → E2, ¬ IsNet (cell i) ψ)
    (E : Finset (Finset E3))
    (hcross : ∀ i, ∀ A ∈ cell i, ∀ B ∈ F, B ∉ cell i →
      ∀ p q, p ≠ q → p ∈ A → q ∈ A → p ∈ B → q ∈ B → ({p, q} : Finset E3) ∈ E)
    (htwo : ∀ e ∈ E, (F.filter fun T => e ⊆ T).card ≤ 2) :
    2 * Nat.card I ≤ E.card + Nat.card S := by
  classical
  let V := {T // T ∈ F}
  let grp : Finset E3 → Option I := fun T =>
    if h : ∃ i, T ∈ cell i then some (Classical.choose h) else none
  have grp_cell : ∀ i, ∀ T ∈ cell i, grp T = some i := by
    intro i T hT
    have h : ∃ j, T ∈ cell j := ⟨i, hT⟩
    simp only [grp, dif_pos h, Option.some.injEq]
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj _ _ hne) (Classical.choose_spec h) hT
  have cell_of_grp : ∀ i T, grp T = some i → T ∈ cell i := by
    intro i T h
    by_cases hT : ∃ j, T ∈ cell j
    · simp only [grp, dif_pos hT, Option.some.injEq] at h
      rw [← h]
      exact Classical.choose_spec hT
    · simp [grp, dif_neg hT] at h
  let G : SimpleGraph V := hingeGraph F φ sheet
  let H : SimpleGraph V := withinGroups G (fun T => grp T.val)
  have hHG : H ≤ G := fun _ _ h => h.1
  have hgrp : ∀ A B, H.Adj A B → grp A.val = grp B.val := fun _ _ h => h.2
  have hsheet : ∀ A B, H.Adj A B → sheet A = sheet B := fun _ _ h => h.1.2.1
  have cell_nonempty : ∀ i, (cell i).Nonempty := by
    intro i
    by_contra h
    have he : cell i = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    apply hnonet i (fun _ _ => 0)
    rw [he]
    simp [IsNet, IsDevelopment, FlatDurer.IsConnected, Overlaps]
  have cell_reach : ∀ i, ∀ A B : V, H.Reachable A B → A.val ∈ cell i →
      Relation.ReflTransGen (fun T U => T ∈ cell i ∧ U ∈ cell i ∧ Hinged φ T U)
        A.val B.val := by
    intro i A B hr
    obtain ⟨p⟩ := hr
    induction p with
    | nil => intro _; exact Relation.ReflTransGen.refl
    | @cons A B D hab p ih =>
      intro hA
      have hB : B.val ∈ cell i := cell_of_grp i B.val
        (hab.2.symm.trans (grp_cell i A.val hA))
      exact Relation.ReflTransGen.head ⟨hA, hB, hab.1.2.2⟩ (ih hB)
  have split : ∀ i, ∃ A : V, A.val ∈ cell i ∧ ∃ B : V, B.val ∈ cell i ∧
      ¬ H.Reachable A B := by
    intro i
    by_contra h
    push Not at h
    obtain ⟨T₀, hT₀⟩ := cell_nonempty i
    let A₀ : V := ⟨T₀, hsub i hT₀⟩
    have sheet_cell : ∀ T, ∀ hT : T ∈ cell i, sheet ⟨T, hsub i hT⟩ = sheet A₀ := by
      intro T hT
      exact label_eq_of_reachable H sheet hsheet
        (h ⟨T, hsub i hT⟩ hT A₀ hT₀)
    apply hnonet i φ
    refine ⟨fun T hT => hdev T (hsub i hT), ?_, ?_⟩
    · intro T hT U hU
      exact cell_reach i ⟨T, hsub i hT⟩ ⟨U, hsub i hU⟩
        (h ⟨T, hsub i hT⟩ hT ⟨U, hsub i hU⟩ hU) hT
    · rintro ⟨T, hT, U, hU, hne, hnov⟩
      have hs : sheet ⟨T, hsub i hT⟩ = sheet ⟨U, hsub i hU⟩ :=
        (sheet_cell T hT).trans (sheet_cell U hU).symm
      exact hno ⟨T, hsub i hT⟩ ⟨U, hsub i hU⟩ hs
        (fun heq => hne (congrArg Subtype.val heq)) hnov
  choose a ha b hb hab using split
  have hcomponents : 2 * Nat.card I ≤ Nat.card H.ConnectedComponent := by
    simpa using two_components_per_cell H (fun T => grp T.val) hgrp a b
      (fun i => grp_cell i _ (ha i)) (fun i => grp_cell i _ (hb i)) hab
  have hcross' : ∀ A B : V, G.Adj A B → grp A.val ≠ grp B.val →
      ∀ p q, p ≠ q → p ∈ A.val → q ∈ A.val → p ∈ B.val → q ∈ B.val →
        ({p, q} : Finset E3) ∈ E := by
    intro A B _ hne p q hpq hpa hqa hpb hqb
    cases hga : grp A.val with
    | none =>
      cases hgb : grp B.val with
      | none => exact False.elim (hne (hga.trans hgb.symm))
      | some j =>
        have hB := cell_of_grp j B.val hgb
        have hA : A.val ∉ cell j := fun h => by rw [grp_cell j _ h] at hga; cases hga
        exact hcross j B.val hB A.val A.property hA p q hpq hpb hqb hpa hqa
    | some i =>
      have hA := cell_of_grp i A.val hga
      have hB : B.val ∉ cell i := fun h => hne (hga.trans (grp_cell i _ h).symm)
      exact hcross i A.val hA B.val B.property hB p q hpq hpa hqa hpb hqb
  have he : Nat.card (G.edgeSet \ H.edgeSet : Set (Sym2 V)) ≤ E.card :=
    crossing_edges_card_le F φ G (fun T => grp T.val)
      (fun _ _ h => h.2.2) E hcross' htwo
  have hc := components_le_deleted_edges_add_components G H hHG
  have hs : Nat.card G.ConnectedComponent ≤ Nat.card S := components_le_sheet_labels G sheet hconn
  omega

/-- The concrete counting theorem for a partition of a face family into
`k` connected, non-overlapping edge developments. -/
theorem partition_cells_count {I : Type*} [Finite I]
    (F : Finset (Finset E3)) (cell : I → Finset (Finset E3))
    (hsub : ∀ i, cell i ⊆ F)
    (hdisj : ∀ i j, i ≠ j → Disjoint (cell i) (cell j))
    (hnonet : ∀ i, ∀ ψ : Finset E3 → E3 → E2, ¬ IsNet (cell i) ψ)
    (E : Finset (Finset E3))
    (hcross : ∀ i, ∀ A ∈ cell i, ∀ B ∈ F, B ∉ cell i →
      ∀ p q, p ≠ q → p ∈ A → q ∈ A → p ∈ B → q ∈ B → ({p, q} : Finset E3) ∈ E)
    (htwo : ∀ e ∈ E, (F.filter fun T => e ⊆ T).card ≤ 2)
    {k : ℕ} (part : Fin k → Finset (Finset E3))
    (hpartsub : ∀ i, part i ⊆ F)
    (hpartdisj : ∀ i j, i ≠ j → Disjoint (part i) (part j))
    (hcover : ∀ T ∈ F, ∃ i, T ∈ part i)
    (hnet : ∀ i, ∃ ψ : Finset E3 → E3 → E2, IsNet (part i) ψ) :
    2 * Nat.card I ≤ E.card + k := by
  classical
  choose ψ hψ using hnet
  let V := {T // T ∈ F}
  let sheet : V → Fin k := fun T => Classical.choose (hcover T.val T.property)
  have sheet_mem : ∀ T : V, T.val ∈ part (sheet T) :=
    fun T => Classical.choose_spec (hcover T.val T.property)
  have sheet_of_mem : ∀ i, ∀ T, ∀ hT : T ∈ part i,
      sheet ⟨T, hpartsub i hT⟩ = i := by
    intro i T hT
    by_contra hne
    exact Finset.disjoint_left.mp (hpartdisj _ _ hne) (sheet_mem ⟨T, hpartsub i hT⟩) hT
  let φ : Finset E3 → E3 → E2 := fun T =>
    if h : T ∈ F then ψ (sheet ⟨T, h⟩) T else fun _ => 0
  have φ_face : ∀ T, ∀ hT : T ∈ F, φ T = ψ (sheet ⟨T, hT⟩) T := by
    intro T hT
    simp only [φ, dif_pos hT]
  have φ_part : ∀ i, ∀ T, T ∈ part i → φ T = ψ i T := by
    intro i T hT
    rw [φ_face T (hpartsub i hT), sheet_of_mem i T hT]
  have hdev : IsDevelopment F φ := by
    intro T hT p hp q hq
    rw [φ_face T hT]
    exact (hψ (sheet ⟨T, hT⟩)).1 T (sheet_mem ⟨T, hT⟩) p hp q hq
  have hinge_part : ∀ i, ∀ A ∈ part i, ∀ B ∈ part i,
      Hinged (ψ i) A B → Hinged φ A B := by
    intro i A hA B hB h
    simpa only [Hinged, φ_part i A hA, φ_part i B hB] using h
  have lift_part : ∀ i, ∀ A : V, ∀ B,
      Relation.ReflTransGen (fun T U => T ∈ part i ∧ U ∈ part i ∧ Hinged (ψ i) T U)
        A.val B → ∀ hB : B ∈ F, (hingeGraph F φ sheet).Reachable A ⟨B, hB⟩ := by
    intro i A B hr
    induction hr with
    | refl => intro _; exact SimpleGraph.Reachable.rfl
    | @tail B' B'' _ hstep ih =>
      intro hB''
      have hB' : B' ∈ F := hpartsub i hstep.1
      have r := ih hB'
      by_cases heq : (⟨B', hB'⟩ : V) = ⟨B'', hB''⟩
      · rw [← heq]
        exact r
      · apply r.trans
        apply SimpleGraph.Adj.reachable
        refine ⟨heq, ?_, hinge_part i B' hstep.1 B'' hstep.2.1 hstep.2.2⟩
        exact (sheet_of_mem i B' hstep.1).trans (sheet_of_mem i B'' hstep.2.1).symm
  have hconn : ∀ A B, sheet A = sheet B → (hingeGraph F φ sheet).Reachable A B := by
    intro A B hs
    have hB : B.val ∈ part (sheet A) := by simpa only [hs] using sheet_mem B
    exact lift_part (sheet A) A B.val
      ((hψ (sheet A)).2.1 A.val (sheet_mem A) B.val hB) B.property
  have hno : ∀ A B : V, sheet A = sheet B → A ≠ B →
      ¬ (interior (tile φ A.val) ∩ interior (tile φ B.val)).Nonempty := by
    intro A B hs hne hov
    apply (hψ (sheet A)).2.2
    have hB : B.val ∈ part (sheet A) := by simpa only [hs] using sheet_mem B
    refine ⟨A.val, sheet_mem A, B.val, hB, fun heq => hne (Subtype.ext heq), ?_⟩
    simpa only [tile, φ_part (sheet A) A.val (sheet_mem A), φ_part (sheet A) B.val hB] using hov
  simpa using developed_cells_count F φ sheet hdev hconn hno cell hsub hdisj hnonet E hcross htwo

/-- If the connector budget plus the proposed number of sheets is smaller
than twice the number of obstructed cells, that proposed unfolding cannot
exist. -/
theorem no_at_most_sheets_of_cells {I : Type*} [Finite I]
    (S : Finset E3) (cell : I → Finset (Finset E3))
    (hsub : ∀ i, cell i ⊆ facets S)
    (hdisj : ∀ i j, i ≠ j → Disjoint (cell i) (cell j))
    (hnonet : ∀ i, ∀ ψ : Finset E3 → E3 → E2, ¬ IsNet (cell i) ψ)
    (E : Finset (Finset E3))
    (hcross : ∀ i, ∀ A ∈ cell i, ∀ B ∈ facets S, B ∉ cell i →
      ∀ p q, p ≠ q → p ∈ A → q ∈ A → p ∈ B → q ∈ B → ({p, q} : Finset E3) ∈ E)
    (htwo : ∀ e ∈ E, ((facets S).filter fun T => e ⊆ T).card ≤ 2)
    (n : ℕ) (hbudget : E.card + n < 2 * Nat.card I) :
    ¬ HasAtMostSheets S n := by
  rintro ⟨k, hkn, part, _, hpartsub, hpartdisj, hcover, hnet⟩
  have hcount := partition_cells_count (facets S) cell hsub hdisj hnonet E hcross htwo
    part hpartsub hpartdisj hcover hnet
  omega

end AntiDurer
