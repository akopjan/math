module

public import AntiDurer.Sheets
public import Mathlib.SetTheory.Cardinal.NatCard

public section

/-! # The additional component outside all protected cells -/

namespace AntiDurer

open FlatDurer SimpleGraph

/-- An exterior vertex contributes one component in addition to the two
components forced by each protected cell. -/
theorem two_components_per_cell_with_exterior
    {V I : Type*} [Finite V] [Finite I]
    (H : SimpleGraph V) (label : V → Option I)
    (hedge : ∀ x y, H.Adj x y → label x = label y)
    (a b : I → V) (ha : ∀ i, label (a i) = some i)
    (hb : ∀ i, label (b i) = some i)
    (hsplit : ∀ i, ¬ H.Reachable (a i) (b i))
    (outside : V) (houtside : label outside = none) :
    2 * Nat.card I + 1 ≤ Nat.card H.ConnectedComponent := by
  classical
  let vertex : Option (I × Bool) → V
    | none => outside
    | some x => if x.2 then b x.1 else a x.1
  have hlabel : ∀ x, label (vertex x) = x.map Prod.fst := by
    rintro (_ | ⟨i, bit⟩)
    · exact houtside
    · cases bit <;> simp [vertex, ha, hb]
  let component : Option (I × Bool) → H.ConnectedComponent :=
    fun x => H.connectedComponentMk (vertex x)
  have hinj : Function.Injective component := by
    intro x y heq
    have hr : H.Reachable (vertex x) (vertex y) := ConnectedComponent.exact heq
    have hxy : x.map Prod.fst = y.map Prod.fst :=
      (hlabel x).symm.trans ((label_eq_of_reachable H label hedge hr).trans (hlabel y))
    rcases x with _ | ⟨i, bit⟩ <;> rcases y with _ | ⟨j, bit'⟩
    · rfl
    · cases hxy
    · cases hxy
    · have hij : i = j := Option.some.inj hxy
      subst j
      cases bit <;> cases bit'
      · rfl
      · exact False.elim (hsplit i (by simpa [vertex] using hr))
      · exact False.elim (hsplit i (by simpa [vertex] using hr.symm))
      · rfl
  have h := Nat.card_le_card_of_injective component hinj
  simpa [Finite.card_option, Nat.card_prod, mul_comm] using h

theorem developed_cells_count_with_exterior {S I : Type*} [Finite S] [Finite I]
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
    (htwo : ∀ e ∈ E, (F.filter fun T => e ⊆ T).card ≤ 2)
    (houtside : ∃ T ∈ F, ∀ i, T ∉ cell i) :
    2 * Nat.card I + 1 ≤ E.card + Nat.card S := by
  classical
  let V := {T // T ∈ F}
  let grp : Finset E3 → Option I := fun T =>
    if h : ∃ i, T ∈ cell i then some (Classical.choose h) else none
  have grp_cell : ∀ i, ∀ T ∈ cell i, grp T = some i := by
    intro i T hT
    have h : ∃ j, T ∈ cell j := ⟨i, hT⟩
    simp only [grp, dite_eq_left h, Option.some.injEq]
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj _ _ hne) (Classical.choose_spec h) hT
  have cell_of_grp : ∀ i T, grp T = some i → T ∈ cell i := by
    intro i T h
    by_cases hT : ∃ j, T ∈ cell j
    · simp only [grp, dite_eq_left hT, Option.some.injEq] at h
      rw [← h]
      exact Classical.choose_spec hT
    · simp [grp, dite_eq_right hT] at h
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
  obtain ⟨T₀, hT₀, hT₀cell⟩ := houtside
  have hT₀grp : grp T₀ = none := by
    have hn : ¬ ∃ i, T₀ ∈ cell i := by simpa using hT₀cell
    simp only [grp, dite_eq_right hn]
  have hcomponents : 2 * Nat.card I + 1 ≤ Nat.card H.ConnectedComponent := by
    exact two_components_per_cell_with_exterior H (fun T => grp T.val) hgrp a b
      (fun i => grp_cell i _ (ha i)) (fun i => grp_cell i _ (hb i)) hab
      ⟨T₀, hT₀⟩ hT₀grp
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
theorem partition_cells_count_with_exterior {I : Type*} [Finite I]
    (F : Finset (Finset E3)) (cell : I → Finset (Finset E3))
    (hsub : ∀ i, cell i ⊆ F)
    (hdisj : ∀ i j, i ≠ j → Disjoint (cell i) (cell j))
    (hnonet : ∀ i, ∀ ψ : Finset E3 → E3 → E2, ¬ IsNet (cell i) ψ)
    (E : Finset (Finset E3))
    (hcross : ∀ i, ∀ A ∈ cell i, ∀ B ∈ F, B ∉ cell i →
      ∀ p q, p ≠ q → p ∈ A → q ∈ A → p ∈ B → q ∈ B → ({p, q} : Finset E3) ∈ E)
    (htwo : ∀ e ∈ E, (F.filter fun T => e ⊆ T).card ≤ 2)
    (houtside : ∃ T ∈ F, ∀ i, T ∉ cell i)
    {k : ℕ} (part : Fin k → Finset (Finset E3))
    (hpartsub : ∀ i, part i ⊆ F)
    (hpartdisj : ∀ i j, i ≠ j → Disjoint (part i) (part j))
    (hcover : ∀ T ∈ F, ∃ i, T ∈ part i)
    (hnet : ∀ i, ∃ ψ : Finset E3 → E3 → E2, IsNet (part i) ψ) :
    2 * Nat.card I + 1 ≤ E.card + k := by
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
    simp only [φ, dite_eq_left hT]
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
  simpa using developed_cells_count_with_exterior F φ sheet hdev hconn hno cell hsub hdisj hnonet E hcross htwo houtside

/-- If the connector budget plus the proposed number of sheets is smaller
than twice the number of obstructed cells, that proposed unfolding cannot
exist. -/
theorem no_at_most_sheets_of_cells_with_exterior {I : Type*} [Finite I]
    (S : Finset E3) (cell : I → Finset (Finset E3))
    (hsub : ∀ i, cell i ⊆ facets S)
    (hdisj : ∀ i j, i ≠ j → Disjoint (cell i) (cell j))
    (hnonet : ∀ i, ∀ ψ : Finset E3 → E3 → E2, ¬ IsNet (cell i) ψ)
    (E : Finset (Finset E3))
    (hcross : ∀ i, ∀ A ∈ cell i, ∀ B ∈ facets S, B ∉ cell i →
      ∀ p q, p ≠ q → p ∈ A → q ∈ A → p ∈ B → q ∈ B → ({p, q} : Finset E3) ∈ E)
    (htwo : ∀ e ∈ E, ((facets S).filter fun T => e ⊆ T).card ≤ 2)
    (houtside : ∃ T ∈ facets S, ∀ i, T ∉ cell i)
    (n : ℕ) (hbudget : E.card + n < 2 * Nat.card I + 1) :
    ¬ HasAtMostSheets S n := by
  rintro ⟨k, hkn, part, _, hpartsub, hpartdisj, hcover, hnet⟩
  have hcount := partition_cells_count_with_exterior (facets S) cell hsub hdisj hnonet E hcross htwo houtside
    part hpartsub hpartdisj hcover hnet
  omega


end AntiDurer
