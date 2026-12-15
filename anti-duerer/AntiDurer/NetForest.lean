module

public import AntiDurer.Sheets

public section

/-!
# Tree hinges for a connected development

The connectivity convention in `IsNet` allows extra retained hinges.
Every nonempty net has a spanning tree of those hinges, so the same
layout is obtained by retaining tree edges and cutting the other
adjacencies.  This statement audits the edge-cutting interpretation of
the connected-sheet definition.
-/

namespace AntiDurer

open FlatDurer

/-- A nonempty connected development contains a tree of retained hinges. -/
theorem net_has_hinge_tree {F : Finset (Finset E3)} (hF : F.Nonempty)
    {φ : Finset E3 → E3 → E2} (hnet : IsNet F φ) :
    ∃ T : SimpleGraph {A // A ∈ F}, T.IsTree ∧
      ∀ A B, T.Adj A B → Hinged φ A.val B.val := by
  classical
  let V := {A // A ∈ F}
  let G : SimpleGraph V := hingeGraph F φ (fun _ => ())
  have lift_chain : ∀ A : V, ∀ B,
      Relation.ReflTransGen (fun U W => U ∈ F ∧ W ∈ F ∧ Hinged φ U W)
        A.val B → ∀ hB : B ∈ F, G.Reachable A ⟨B, hB⟩ := by
    intro A B hr
    induction hr with
    | refl => intro _; exact SimpleGraph.Reachable.rfl
    | @tail B' B'' _ hstep ih =>
      intro hB''
      have hB' : B' ∈ F := hstep.1
      have r := ih hB'
      by_cases heq : (⟨B', hB'⟩ : V) = ⟨B'', hB''⟩
      · rw [← heq]
        exact r
      · exact r.trans (SimpleGraph.Adj.reachable ⟨heq, rfl, hstep.2.2⟩)
  have hpre : G.Preconnected := by
    intro A B
    exact lift_chain A B.val (hnet.2.1 A.val A.property B.val B.property) B.property
  have : Nonempty V := ⟨⟨hF.choose, hF.choose_spec⟩⟩
  have hconn : G.Connected := ⟨hpre⟩
  obtain ⟨T, hTG, htree⟩ := hconn.exists_isTree_le
  refine ⟨T, htree, ?_⟩
  intro A B hAB
  exact (hTG hAB).2.2

/-- In particular, the sheet bound applies to strict nets, whose extra
condition prohibits accidental boundary contacts. -/
theorem hasAtMostSheets_of_strict_partition (S : Finset E3) (k : ℕ)
    (part : Fin k → Finset (Finset E3))
    (hne : ∀ i, (part i).Nonempty)
    (hsub : ∀ i, part i ⊆ facets S)
    (hdisj : ∀ i j, i ≠ j → Disjoint (part i) (part j))
    (hcover : ∀ F ∈ facets S, ∃ i, F ∈ part i)
    (hnet : ∀ i, ∃ φ : Finset E3 → E3 → E2, IsStrictNet (part i) φ) :
    HasAtMostSheets S k := by
  refine ⟨k, le_rfl, part, hne, hsub, hdisj, hcover, ?_⟩
  intro i
  obtain ⟨φ, hφ⟩ := hnet i
  exact ⟨φ, hφ.1⟩

end AntiDurer
