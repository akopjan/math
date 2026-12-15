module

public import FlatDurer.AllAxes.Robust
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

public section

/-!
# AllAxes: edge counting for a protected region

In a connected development of a triangulated surface `F`, consider `C` pairwise disjoint *cells*
(sets of faces) such that every hinge between a face of a cell and a face outside that cell uses a
pair of points from a set `E` of fewer than `2C` *coarse edges*, each contained in at most two faces,
and some face lies outside all cells.  Then some cell is connected by its own hinges.

Proof: let two faces be equivalent when they are joined by hinges inside one group (a cell, or the
outside).  If no cell were connected, there would be at least `2C + 1` classes.  The quotient graph is
connected, so it has at least `2C` edges; but every quotient edge comes from a hinge across groups,
whose shared pair is a coarse edge, and each coarse edge yields at most one pair of faces.
-/

namespace FlatDurer
namespace AllAxes

theorem hinged_symm {φ : Finset E3 → E3 → E2} {A B : Finset E3} (h : Hinged φ A B) : Hinged φ B A := by
  obtain ⟨p, q, hpq, hpA, hqA, hpB, hqB, h1, h2⟩ := h
  exact ⟨p, q, hpq, hpB, hqB, hpA, hqA, h1.symm, h2.symm⟩

open Classical in
theorem exists_clean_cell_proof {F : Finset (Finset E3)} {φ : Finset E3 → E3 → E2}
    (hcon : IsConnected F φ) {C : ℕ} (cell : Fin C → Finset (Finset E3))
    (hsub : ∀ k, cell k ⊆ F) (hdisj : ∀ k l, k ≠ l → Disjoint (cell k) (cell l))
    (hout : ∃ T ∈ F, ∀ k, T ∉ cell k)
    (E : Finset (Finset E3)) (hcard : E.card < 2 * C)
    (hcross : ∀ k, ∀ A ∈ cell k, ∀ B ∈ F, B ∉ cell k → ∀ p q, p ≠ q → p ∈ A → q ∈ A →
      p ∈ B → q ∈ B → ({p, q} : Finset E3) ∈ E)
    (htwo : ∀ e ∈ E, (F.filter fun T => e ⊆ T).card ≤ 2) :
    ∃ k, IsConnected (cell k) φ := by
  classical
  by_contra hno
  push Not at hno
  -- groups
  let grp : Finset E3 → Option (Fin C) := fun T =>
    if h : ∃ k, T ∈ cell k then some (Classical.choose h) else none
  have grp_cell : ∀ k, ∀ T ∈ cell k, grp T = some k := by
    intro k T hT
    have h : ∃ k, T ∈ cell k := ⟨k, hT⟩
    simp only [grp, dif_pos h, Option.some.injEq]
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj _ _ hne) (Classical.choose_spec h) hT
  have cell_of_grp : ∀ k T, grp T = some k → T ∈ cell k := by
    intro k T h
    by_cases hT : ∃ k, T ∈ cell k
    · simp only [grp, dif_pos hT, Option.some.injEq] at h
      rw [← h]; exact Classical.choose_spec hT
    · simp [grp, dif_neg hT] at h
  -- within-group hinges
  let W : Finset E3 → Finset E3 → Prop := fun A B => A ∈ F ∧ B ∈ F ∧ grp A = grp B ∧ Hinged φ A B
  have W_symm : ∀ A B, W A B → W B A := fun A B h => ⟨h.2.1, h.1, h.2.2.1.symm, hinged_symm h.2.2.2⟩
  let R := Relation.ReflTransGen W
  have R_symm : ∀ A B, R A B → R B A := by
    intro A B h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hW ih => exact Relation.ReflTransGen.head (W_symm _ _ hW) ih
  have R_grp : ∀ A B, R A B → grp A = grp B := by
    intro A B h
    induction h with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans hbc.2.2.1
  let s : Setoid {T // T ∈ F} :=
    ⟨fun a b => R a.1 b.1, ⟨fun _ => Relation.ReflTransGen.refl, fun h => R_symm _ _ h,
      fun h1 h2 => h1.trans h2⟩⟩
  let V := Quotient s
  let mk : {T // T ∈ F} → V := Quotient.mk s
  have mk_eq : ∀ a b, mk a = mk b → R a.1 b.1 := fun a b h => Quotient.exact h
  have mk_sound : ∀ a b, R a.1 b.1 → mk a = mk b := fun a b h => Quotient.sound h
  let rel : V → V → Prop := fun x y => ∃ a b : {T // T ∈ F}, mk a = x ∧ mk b = y ∧ Hinged φ a.1 b.1
  have rel_symm : ∀ x y, rel x y → rel y x := by
    rintro x y ⟨a, b, ha, hb, hab⟩
    exact ⟨b, a, hb, ha, hinged_symm hab⟩
  let G : SimpleGraph V := SimpleGraph.fromRel rel
  have G_adj : ∀ x y, G.Adj x y ↔ x ≠ y ∧ rel x y := by
    intro x y
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact ⟨h1, h2⟩
      · exact ⟨h1, rel_symm _ _ h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inl h2⟩
  -- the outside face and two classes in each cell
  obtain ⟨T₀, hT₀F, hT₀out⟩ := hout
  have hgrp0 : grp T₀ = none := by
    have : ¬ ∃ k, T₀ ∈ cell k := fun ⟨k, hk⟩ => hT₀out k hk
    simp [grp, dif_neg this]
  have hsplit : ∀ k, ∃ T ∈ cell k, ∃ T' ∈ cell k,
      ¬ Relation.ReflTransGen (fun A B => A ∈ cell k ∧ B ∈ cell k ∧ Hinged φ A B) T T' := by
    intro k
    have := hno k
    unfold IsConnected at this
    push Not at this
    exact this
  choose Tk hTk Tk' hTk' hnot using hsplit
  have R_cell : ∀ k, ∀ A B, R A B → A ∈ cell k →
      Relation.ReflTransGen (fun A B => A ∈ cell k ∧ B ∈ cell k ∧ Hinged φ A B) A B := by
    intro k A B h hA
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail B' B'' hAB' hW ih =>
      have g1 : grp B' = some k := (R_grp A B' hAB').symm.trans (grp_cell k A hA)
      have hB' := cell_of_grp k B' g1
      have hB'' := cell_of_grp k B'' (hW.2.2.1.symm.trans g1)
      exact ih.tail ⟨hB', hB'', hW.2.2.2⟩
  -- injection of `2C + 1` points into the vertices
  let ι : (Fin C × Bool) ⊕ Unit → V := fun x =>
    match x with
    | Sum.inl (k, false) => mk ⟨Tk k, hsub k (hTk k)⟩
    | Sum.inl (k, true) => mk ⟨Tk' k, hsub k (hTk' k)⟩
    | Sum.inr _ => mk ⟨T₀, hT₀F⟩
  have grp_of_mk : ∀ a b, mk a = mk b → grp a.1 = grp b.1 := fun a b h => R_grp _ _ (mk_eq a b h)
  have hι : Function.Injective ι := by
    intro x y hxy
    rcases x with ⟨k, bk⟩ | u <;> rcases y with ⟨l, bl⟩ | v
    · cases bk <;> cases bl <;> simp only [ι] at hxy
      · have hg := grp_of_mk _ _ hxy
        rw [grp_cell k _ (hTk k), grp_cell l _ (hTk l)] at hg
        cases hg; rfl
      · have hg := grp_of_mk _ _ hxy
        rw [grp_cell k _ (hTk k), grp_cell l _ (hTk' l)] at hg
        cases hg
        exact absurd (R_cell k _ _ (mk_eq _ _ hxy) (hTk k)) (hnot k)
      · have hg := grp_of_mk _ _ hxy
        rw [grp_cell k _ (hTk' k), grp_cell l _ (hTk l)] at hg
        cases hg
        exact absurd (R_cell k _ _ (R_symm _ _ (mk_eq _ _ hxy)) (hTk k)) (hnot k)
      · have hg := grp_of_mk _ _ hxy
        rw [grp_cell k _ (hTk' k), grp_cell l _ (hTk' l)] at hg
        cases hg; rfl
    · cases bk <;> simp only [ι] at hxy
      · have hg := grp_of_mk _ _ hxy
        rw [grp_cell k _ (hTk k), hgrp0] at hg; cases hg
      · have hg := grp_of_mk _ _ hxy
        rw [grp_cell k _ (hTk' k), hgrp0] at hg; cases hg
    · cases bl <;> simp only [ι] at hxy
      · have hg := grp_of_mk _ _ hxy
        rw [grp_cell l _ (hTk l), hgrp0] at hg; cases hg
      · have hg := grp_of_mk _ _ hxy
        rw [grp_cell l _ (hTk' l), hgrp0] at hg; cases hg
    · rfl
  have : Finite V := Quotient.finite s
  have hV : 2 * C + 1 ≤ Nat.card V := by
    have := Nat.card_le_card_of_injective ι hι
    simpa [Nat.card_sum, Nat.card_prod, mul_comm] using this
  -- connectedness of the quotient graph
  have : Nonempty V := ⟨mk ⟨T₀, hT₀F⟩⟩
  have hreach : ∀ a : {T // T ∈ F}, ∀ B,
      Relation.ReflTransGen (fun A B => A ∈ F ∧ B ∈ F ∧ Hinged φ A B) a.1 B →
      ∀ hB : B ∈ F, G.Reachable (mk a) (mk ⟨B, hB⟩) := by
    intro a B h
    induction h with
    | refl => intro hB; exact SimpleGraph.Reachable.refl _
    | @tail B' B'' _ hstep ih =>
      intro hB''
      have r1 := ih hstep.1
      by_cases heq : mk ⟨B', hstep.1⟩ = mk ⟨B'', hB''⟩
      · rw [← heq]; exact r1
      · exact r1.trans (SimpleGraph.Adj.reachable ((G_adj _ _).2
          ⟨heq, ⟨B', hstep.1⟩, ⟨B'', hB''⟩, rfl, rfl, hstep.2.2⟩))
  have hconn : G.Connected := by
    refine ⟨?_⟩
    intro x y
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b =>
        exact hreach a b.1 (hcon a.1 a.2 b.1 b.2) b.2
  have hVE := hconn.card_vert_le_card_edgeSet_add_one
  -- edges come from coarse edges
  let v₀ : V := mk ⟨T₀, hT₀F⟩
  let g : {e // e ∈ E} → Sym2 V := fun e =>
    if h : ∃ a b : {T // T ∈ F}, a ≠ b ∧ e.1 ⊆ a.1 ∧ e.1 ⊆ b.1 then
      s(mk (Classical.choose h), mk (Classical.choose (Classical.choose_spec h)))
    else s(v₀, v₀)
  have hpair : ∀ e ∈ E, ∀ a b a' : {T // T ∈ F}, a ≠ b → e ⊆ a.1 → e ⊆ b.1 → e ⊆ a'.1 →
      a' = a ∨ a' = b := by
    intro e he a b a' hab ha hb ha'
    by_contra hne
    push Not at hne
    have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    have h1 : a'.1 ≠ a.1 := fun h => hne.1 (Subtype.ext h)
    have h2 : a'.1 ≠ b.1 := fun h => hne.2 (Subtype.ext h)
    have hsubset : ({a.1, b.1, a'.1} : Finset (Finset E3)) ⊆ F.filter fun T => e ⊆ T := by
      intro T hT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl
      · exact Finset.mem_filter.2 ⟨a.2, ha⟩
      · exact Finset.mem_filter.2 ⟨b.2, hb⟩
      · exact Finset.mem_filter.2 ⟨a'.2, ha'⟩
    have := (Finset.card_le_card hsubset).trans (htwo e he)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] at this
    · omega
    · simpa using h2.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab', h1.symm⟩
  have hcover : ∀ x ∈ G.edgeSet, ∃ e, g e = x := by
    intro x hx
    induction x using Sym2.ind with
    | h v w =>
      rw [SimpleGraph.mem_edgeSet, G_adj] at hx
      obtain ⟨hvw, a, b, rfl, rfl, hab⟩ := hx
      have hgrp : grp a.1 ≠ grp b.1 := fun h => hvw (mk_sound a b
        (Relation.ReflTransGen.single ⟨a.2, b.2, h, hab⟩))
      have hab_ne : a ≠ b := fun h => hvw (by rw [h])
      obtain ⟨p, q, hpq, hpa, hqa, hpb, hqb, _, _⟩ := hab
      have he : ({p, q} : Finset E3) ∈ E := by
        rcases hga : grp a.1 with _ | k
        · rcases hgb : grp b.1 with _ | l
          · exact absurd (hga.trans hgb.symm) hgrp
          · have hb := cell_of_grp l b.1 hgb
            have ha : a.1 ∉ cell l := fun h => by rw [grp_cell l _ h] at hga; cases hga
            exact hcross l b.1 hb a.1 a.2 ha p q hpq hpb hqb hpa hqa
        · have ha := cell_of_grp k a.1 hga
          have hb : b.1 ∉ cell k := fun h => hgrp (by rw [hga, grp_cell k _ h])
          exact hcross k a.1 ha b.1 b.2 hb p q hpq hpa hqa hpb hqb
      refine ⟨⟨{p, q}, he⟩, ?_⟩
      have hsa : ({p, q} : Finset E3) ⊆ a.1 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsb : ({p, q} : Finset E3) ⊆ b.1 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hex : ∃ a b : {T // T ∈ F}, a ≠ b ∧ ({p, q} : Finset E3) ⊆ a.1 ∧
          ({p, q} : Finset E3) ⊆ b.1 := ⟨a, b, hab_ne, hsa, hsb⟩
      have key : ∀ a' b' : {T // T ∈ F}, a' ≠ b' → ({p, q} : Finset E3) ⊆ a'.1 →
          ({p, q} : Finset E3) ⊆ b'.1 → s(mk a', mk b') = s(mk a, mk b) := by
        intro a' b' hne' ha' hb'
        rcases hpair _ he a b a' hab_ne hsa hsb ha' with h1 | h1 <;>
          rcases hpair _ he a b b' hab_ne hsa hsb hb' with h2 | h2
        · exact absurd (h1.trans h2.symm) hne'
        · rw [h1, h2]
        · rw [h1, h2, Sym2.eq_swap]
        · exact absurd (h1.trans h2.symm) hne'
      have hspec := Classical.choose_spec hex
      have hspec' := Classical.choose_spec hspec
      simp only [g, dif_pos hex]
      exact key _ _ hspec'.1 hspec'.2.1 hspec'.2.2
  have hEle : Nat.card G.edgeSet ≤ E.card := by
    let f : {e : {e // e ∈ E} // g e ∈ G.edgeSet} → G.edgeSet := fun e => ⟨g e.1, e.2⟩
    have hf : Function.Surjective f := by
      rintro ⟨x, hx⟩
      obtain ⟨e, he⟩ := hcover x hx
      exact ⟨⟨e, he ▸ hx⟩, Subtype.ext he⟩
    calc Nat.card G.edgeSet ≤ Nat.card {e : {e // e ∈ E} // g e ∈ G.edgeSet} :=
          Nat.card_le_card_of_surjective f hf
      _ ≤ Nat.card {e // e ∈ E} := Finite.card_subtype_le _
      _ = E.card := Nat.card_eq_finsetCard E
  omega

end AllAxes
end FlatDurer
