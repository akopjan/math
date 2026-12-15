module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

public section

/-!
# Finite Multigraphs, Spanning Forests/Trees, Trails, and Quotient Component Counting

General finite-graph infrastructure shared across:
- `ZMod 2` cut-cycle duality & rim-rooted spanning forests on triangulated disk caps,
- fundamental dual-path / cut-subtree equivalence,
- 4-cap regular tetrahedron pigeonhole (`c₀ + c₁ + c₂ + c₃ ≤ 7`), and
- 2-cap lens 5-case reduction (`c₊ + c₋ ≤ 4`).
-/

namespace Durer

/-! ## Section 1: Finite loopless multigraphs -/

/-- A finite loopless multigraph on vertex type `V` with edge index type `E`. -/
structure FinGraph (V E : Type*) where
  endpts : E → V × V
  loopless : ∀ e, (endpts e).1 ≠ (endpts e).2

namespace FinGraph

variable {V E : Type*}

/-- Two vertices are adjacent via an edge in `S`. -/
@[expose] def adj (G : FinGraph V E) (S : Finset E) (u v : V) : Prop :=
  ∃ e ∈ S, G.endpts e = (u, v) ∨ G.endpts e = (v, u)

theorem adj_symm (G : FinGraph V E) (S : Finset E) {u v : V} (h : G.adj S u v) :
    G.adj S v u := by
  rcases h with ⟨e, he, h | h⟩
  · exact ⟨e, he, Or.inr h⟩
  · exact ⟨e, he, Or.inl h⟩

theorem adj_mono (G : FinGraph V E) {S T : Finset E} (hST : S ⊆ T) {u v : V}
    (h : G.adj S u v) : G.adj T u v := by
  rcases h with ⟨e, he, h⟩
  exact ⟨e, hST he, h⟩

/-- Reachability using edges in `S`. -/
@[expose] def Reachable (G : FinGraph V E) (S : Finset E) (u v : V) : Prop :=
  Relation.ReflTransGen (G.adj S) u v

theorem reachable_refl (G : FinGraph V E) (S : Finset E) (u : V) : G.Reachable S u u :=
  Relation.ReflTransGen.refl

theorem reachable_trans (G : FinGraph V E) (S : Finset E) {u v w : V}
    (h₁ : G.Reachable S u v) (h₂ : G.Reachable S v w) : G.Reachable S u w :=
  Relation.ReflTransGen.trans h₁ h₂

theorem reachable_symm (G : FinGraph V E) (S : Finset E) {u v : V}
    (h : G.Reachable S u v) : G.Reachable S v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (G.adj_symm S hstep) ih

theorem reachable_mono (G : FinGraph V E) {S T : Finset E} (hST : S ⊆ T) {u v : V}
    (h : G.Reachable S u v) : G.Reachable T u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (G.adj_mono hST hstep)

theorem reachable_edge (G : FinGraph V E) {S : Finset E} {e : E} (he : e ∈ S) :
    G.Reachable S (G.endpts e).1 (G.endpts e).2 :=
  Relation.ReflTransGen.single ⟨e, he, Or.inl rfl⟩

/-- Connectedness of the subgraph `(V, S)`. -/
@[expose] def Connected (G : FinGraph V E) (S : Finset E) : Prop :=
  ∀ u v : V, G.Reachable S u v

/-- Acyclicity of `S`: no edge `e ∈ S` connects two vertices already connected in `S.erase e`. -/
@[expose] def IsAcyclic [DecidableEq E] (G : FinGraph V E) (S : Finset E) : Prop :=
  ∀ e ∈ S, ¬ G.Reachable (S.erase e) (G.endpts e).1 (G.endpts e).2

/-- Reachability setoid on `V` for edge subset `S`. -/
@[expose] def reachableSetoid (G : FinGraph V E) (S : Finset E) : Setoid V where
  r := G.Reachable S
  iseqv := ⟨G.reachable_refl S, fun h => G.reachable_symm S h, fun h₁ h₂ => G.reachable_trans S h₁ h₂⟩

open Classical in
/-- Number of connected components of `(V, S)`. -/
@[expose] noncomputable def numComponents [Fintype V] (G : FinGraph V E) (S : Finset E) : ℕ :=
  Fintype.card (Quotient (G.reachableSetoid S))

/-! ### Reachability under inserting an edge -/

theorem reachable_empty_iff (G : FinGraph V E) (u v : V) :
    G.Reachable ∅ u v ↔ u = v := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hstep _ =>
      rcases hstep with ⟨e, he, _⟩
      exact (Finset.notMem_empty e he).elim
  · rintro rfl
    exact G.reachable_refl ∅ u

theorem reachable_insert_iff [DecidableEq E] (G : FinGraph V E) (S : Finset E) (e : E) (u v : V) :
    G.Reachable (insert e S) u v ↔
      G.Reachable S u v ∨
      (G.Reachable S u (G.endpts e).1 ∧ G.Reachable S (G.endpts e).2 v) ∨
      (G.Reachable S u (G.endpts e).2 ∧ G.Reachable S (G.endpts e).1 v) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl (G.reachable_refl S u)
    | @tail b c _ hbc ih =>
      rcases hbc with ⟨e', he', hend⟩
      rcases Finset.mem_insert.mp he' with heq | he'S
      · -- Used the inserted edge `e`
        rw [heq] at hend
        rcases hend with h1 | h2
        · -- endpts e = (b, c)
          have hb : b = (G.endpts e).1 := by rw [h1]
          have hc : c = (G.endpts e).2 := by rw [h1]
          subst hb; subst hc
          rcases ih with h | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inl ⟨h, G.reachable_refl S _⟩)
          · exact Or.inr (Or.inl ⟨h1, G.reachable_refl S _⟩)
          · exact Or.inl h1
        · -- endpts e = (c, b)
          have hb : b = (G.endpts e).2 := by rw [h2]
          have hc : c = (G.endpts e).1 := by rw [h2]
          subst hb; subst hc
          rcases ih with h | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inr ⟨h, G.reachable_refl S _⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨h1, G.reachable_refl S _⟩)
      · -- Used an edge in `S`
        have hstep : G.Reachable S b c := Relation.ReflTransGen.single ⟨e', he'S, hend⟩
        rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (G.reachable_trans S h hstep)
        · exact Or.inr (Or.inl ⟨h1, G.reachable_trans S h2 hstep⟩)
        · exact Or.inr (Or.inr ⟨h1, G.reachable_trans S h2 hstep⟩)
  · intro h
    have hsub : S ⊆ insert e S := Finset.subset_insert e S
    have he12 : G.Reachable (insert e S) (G.endpts e).1 (G.endpts e).2 :=
      G.reachable_edge (Finset.mem_insert_self e S)
    have he21 : G.Reachable (insert e S) (G.endpts e).2 (G.endpts e).1 :=
      G.reachable_symm _ he12
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact G.reachable_mono hsub h
    · exact G.reachable_trans _ (G.reachable_mono hsub h1) (G.reachable_trans _ he12 (G.reachable_mono hsub h2))
    · exact G.reachable_trans _ (G.reachable_mono hsub h1) (G.reachable_trans _ he21 (G.reachable_mono hsub h2))

theorem numComponents_empty [Fintype V] (G : FinGraph V E) :
    G.numComponents ∅ = Fintype.card V := by
  classical
  unfold numComponents
  apply Fintype.card_congr
  refine Equiv.ofBijective (fun q => Quotient.liftOn q id (fun a b h => (G.reachable_empty_iff a b).mp h)) ?_
  constructor
  · intro q₁ q₂ h
    induction q₁ using Quotient.ind with
    | _ a =>
      induction q₂ using Quotient.ind with
      | _ b =>
        change a = b at h
        subst h
        rfl
  · intro v
    exact ⟨Quotient.mk (G.reachableSetoid ∅) v, rfl⟩

theorem numComponents_insert_of_reachable [Fintype V] [DecidableEq E]
    (G : FinGraph V E) (S : Finset E) (e : E)
    (hreach : G.Reachable S (G.endpts e).1 (G.endpts e).2) :
    G.numComponents (insert e S) = G.numComponents S := by
  classical
  have hiff : ∀ u v, G.Reachable (insert e S) u v ↔ G.Reachable S u v := by
    intro u v
    rw [G.reachable_insert_iff]
    constructor
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h
      · exact G.reachable_trans S h1 (G.reachable_trans S hreach h2)
      · exact G.reachable_trans S h1 (G.reachable_trans S (G.reachable_symm S hreach) h2)
    · exact Or.inl
  unfold numComponents
  apply Fintype.card_congr
  refine
    { toFun := Quotient.lift (Quotient.mk (G.reachableSetoid S))
        (fun a b hab => Quotient.sound ((hiff a b).mp hab))
      invFun := Quotient.lift (Quotient.mk (G.reachableSetoid (insert e S)))
        (fun a b hab => Quotient.sound ((hiff a b).mpr hab))
      left_inv := fun q => Quotient.inductionOn q (fun _ => rfl)
      right_inv := fun q => Quotient.inductionOn q (fun _ => rfl) }

theorem numComponents_insert_of_not_reachable [Fintype V] [DecidableEq E]
    (G : FinGraph V E) (S : Finset E) (e : E)
    (hnreach : ¬ G.Reachable S (G.endpts e).1 (G.endpts e).2) :
    G.numComponents (insert e S) + 1 = G.numComponents S := by
  classical
  set a := (G.endpts e).1
  set b := (G.endpts e).2
  set Q₁ := Quotient (G.reachableSetoid S)
  set Q₂ := Quotient (G.reachableSetoid (insert e S))
  let qa : Q₁ := Quotient.mk (G.reachableSetoid S) a
  let qb : Q₁ := Quotient.mk (G.reachableSetoid S) b
  have hqab : qa ≠ qb := fun h => hnreach (Quotient.exact h)
  let proj : Q₁ → Q₂ :=
    Quotient.lift (Quotient.mk (G.reachableSetoid (insert e S)))
      (fun u v huv => Quotient.sound (G.reachable_mono (Finset.subset_insert e S) huv))
  have hproj_eq : ∀ u v : V, proj (Quotient.mk _ u) = proj (Quotient.mk _ v) ↔
      G.Reachable (insert e S) u v := fun u v => Quotient.eq
  have hbij : Function.Bijective (fun x : {c : Q₁ // c ≠ qb} => proj x.1) := by
    constructor
    · rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
      apply Subtype.ext
      induction c₁ using Quotient.ind with
      | _ u =>
        induction c₂ using Quotient.ind with
        | _ v =>
          have hreach : G.Reachable (insert e S) u v := (hproj_eq u v).mp heq
          rcases (G.reachable_insert_iff S e u v).mp hreach with h | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Quotient.sound h
          · exact absurd (Quotient.sound (G.reachable_symm S h2)) hc₂
          · exact absurd (Quotient.sound h1) hc₁
    · intro q
      induction q using Quotient.ind with
      | _ u =>
        by_cases hu : Quotient.mk (G.reachableSetoid S) u = qb
        · refine ⟨⟨qa, hqab⟩, ?_⟩
          apply Quotient.sound
          have hub : G.Reachable S u b := Quotient.exact hu
          exact G.reachable_trans _ (G.reachable_edge (Finset.mem_insert_self e S))
            (G.reachable_mono (Finset.subset_insert e S) (G.reachable_symm S hub))
        · exact ⟨⟨Quotient.mk (G.reachableSetoid S) u, hu⟩, rfl⟩
  have hcard1 : Fintype.card {c : Q₁ // c ≠ qb} = Fintype.card Q₂ :=
    Fintype.card_of_bijective hbij
  have hcard2 : Fintype.card {c : Q₁ // c ≠ qb} + 1 = Fintype.card Q₁ := by
    have hcompl : Fintype.card {c : Q₁ // c ≠ qb} = Fintype.card Q₁ - Fintype.card {c : Q₁ // c = qb} :=
      Fintype.card_subtype_compl (fun c : Q₁ => c = qb)
    have huniq : Fintype.card {c : Q₁ // c = qb} = 1 := Fintype.card_unique
    have hpos : 0 < Fintype.card Q₁ := Fintype.card_pos_iff.mpr ⟨qb⟩
    omega
  unfold numComponents
  change Fintype.card Q₂ + 1 = Fintype.card Q₁
  omega

theorem numComponents_add_card_ge [Fintype V] [DecidableEq E]
    (G : FinGraph V E) (S : Finset E) :
    Fintype.card V ≤ G.numComponents S + S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [G.numComponents_empty, Finset.card_empty, add_zero]
  | @insert e S he ih =>
    rw [Finset.card_insert_of_notMem he]
    by_cases h : G.Reachable S (G.endpts e).1 (G.endpts e).2
    · rw [G.numComponents_insert_of_reachable S e h]
      omega
    · have hdec := G.numComponents_insert_of_not_reachable S e h
      omega

theorem numComponents_pos [Fintype V] [Nonempty V] (G : FinGraph V E) (S : Finset E) :
    0 < G.numComponents S := by
  classical
  unfold numComponents
  exact Fintype.card_pos_iff.mpr ⟨Quotient.mk _ (Classical.arbitrary V)⟩

theorem connected_iff_numComponents_eq_one [Fintype V] [Nonempty V]
    (G : FinGraph V E) (S : Finset E) :
    G.Connected S ↔ G.numComponents S = 1 := by
  classical
  unfold Connected numComponents
  constructor
  · intro hconn
    have : Subsingleton (Quotient (G.reachableSetoid S)) :=
      ⟨fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ (fun u v => Quotient.sound (hconn u v))⟩
    exact Fintype.card_eq_one_iff.mpr
      ⟨Quotient.mk _ (Classical.arbitrary V), fun q => Subsingleton.elim q _⟩
  · intro hcard u v
    obtain ⟨c, hc⟩ := Fintype.card_eq_one_iff.mp hcard
    have h1 : Quotient.mk (G.reachableSetoid S) u = c := hc _
    have h2 : Quotient.mk (G.reachableSetoid S) v = c := hc _
    exact Quotient.exact (h1.trans h2.symm)

/-! ### Acyclicity, spanning forests, and spanning trees -/

theorem isAcyclic_empty [DecidableEq E] (G : FinGraph V E) : G.IsAcyclic ∅ := by
  intro e he
  exact (Finset.notMem_empty e he).elim

theorem isAcyclic_insert_of_not_reachable [DecidableEq E] (G : FinGraph V E) {S : Finset E} {e : E}
    (he : e ∉ S) (hS : G.IsAcyclic S)
    (hnreach : ¬ G.Reachable S (G.endpts e).1 (G.endpts e).2) :
    G.IsAcyclic (insert e S) := by
  intro e' he'
  rcases Finset.mem_insert.mp he' with rfl | he'S
  · rw [Finset.erase_insert he]
    exact hnreach
  · have hne : e ≠ e' := fun h => he (h ▸ he'S)
    rw [Finset.erase_insert_of_ne hne]
    intro hreach
    have hnot : ¬ G.Reachable (S.erase e') (G.endpts e').1 (G.endpts e').2 := hS e' he'S
    rcases (G.reachable_insert_iff (S.erase e') e _ _).mp hreach with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hnot h
    · have h1' := G.reachable_mono (Finset.erase_subset e' S) h1
      have h2' := G.reachable_mono (Finset.erase_subset e' S) h2
      exact hnreach (G.reachable_trans S (G.reachable_symm S h1')
        (G.reachable_trans S (G.reachable_edge he'S) (G.reachable_symm S h2')))
    · have h1' := G.reachable_mono (Finset.erase_subset e' S) h1
      have h2' := G.reachable_mono (Finset.erase_subset e' S) h2
      exact hnreach (G.reachable_trans S h2'
        (G.reachable_trans S (G.reachable_symm S (G.reachable_edge he'S)) h1'))

theorem isAcyclic_subset [DecidableEq E] (G : FinGraph V E) {S T : Finset E}
    (hST : S ⊆ T) (hT : G.IsAcyclic T) : G.IsAcyclic S := by
  intro e he hreach
  exact hT e (hST he) (G.reachable_mono (Finset.erase_subset_erase e hST) hreach)

theorem isAcyclic_iff_numComponents_add_card [Fintype V] [DecidableEq E]
    (G : FinGraph V E) (S : Finset E) :
    G.IsAcyclic S ↔ G.numComponents S + S.card = Fintype.card V := by
  classical
  constructor
  · induction S using Finset.induction_on with
    | empty =>
      intro _
      rw [G.numComponents_empty, Finset.card_empty, add_zero]
    | @insert e S he ih =>
      intro hacyc
      have hS : G.IsAcyclic S := G.isAcyclic_subset (Finset.subset_insert e S) hacyc
      have hnreach : ¬ G.Reachable S (G.endpts e).1 (G.endpts e).2 := by
        have := hacyc e (Finset.mem_insert_self e S)
        rwa [Finset.erase_insert he] at this
      have hdec := G.numComponents_insert_of_not_reachable S e hnreach
      have hih := ih hS
      rw [Finset.card_insert_of_notMem he]
      omega
  · intro heq e he hreach
    have hins : insert e (S.erase e) = S := Finset.insert_erase he
    have hnc : G.numComponents S = G.numComponents (S.erase e) := by
      conv_lhs => rw [← hins]
      exact G.numComponents_insert_of_reachable (S.erase e) e hreach
    have hge := G.numComponents_add_card_ge (S.erase e)
    have hcard : (S.erase e).card + 1 = S.card := Finset.card_erase_add_one he
    omega

/-- Every edge subset `H` contains a spanning forest `F ⊆ H` with the exact same reachability. -/
theorem exists_spanningForest [Fintype V] [DecidableEq E] (G : FinGraph V E) (H : Finset E) :
    ∃ F : Finset E, F ⊆ H ∧ G.IsAcyclic F ∧
      (∀ u v, G.Reachable F u v ↔ G.Reachable H u v) ∧
      G.numComponents F = G.numComponents H ∧
      F.card + G.numComponents H = Fintype.card V := by
  classical
  induction H using Finset.induction_on with
  | empty =>
    refine ⟨∅, Finset.Subset.refl _, G.isAcyclic_empty, fun _ _ => Iff.rfl, rfl, ?_⟩
    rw [Finset.card_empty, zero_add, G.numComponents_empty]
  | @insert e H he ih =>
    rcases ih with ⟨F, hFH, hFacyc, hFreach, hFnc, hFcard⟩
    by_cases hr : G.Reachable F (G.endpts e).1 (G.endpts e).2
    · have hrH : G.Reachable H (G.endpts e).1 (G.endpts e).2 := (hFreach _ _).mp hr
      have hnc : G.numComponents (insert e H) = G.numComponents H :=
        G.numComponents_insert_of_reachable H e hrH
      refine ⟨F, hFH.trans (Finset.subset_insert e H), hFacyc, ?_, hFnc.trans hnc.symm, by omega⟩
      intro u v
      rw [G.reachable_insert_iff]
      constructor
      · intro h; exact Or.inl ((hFreach u v).mp h)
      · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact (hFreach u v).mpr h
        · exact (hFreach u v).mpr (G.reachable_trans H h1 (G.reachable_trans H hrH h2))
        · exact (hFreach u v).mpr (G.reachable_trans H h1 (G.reachable_trans H (G.reachable_symm H hrH) h2))
    · have heF : e ∉ F := fun h => he (hFH h)
      have hrH : ¬ G.Reachable H (G.endpts e).1 (G.endpts e).2 := fun h => hr ((hFreach _ _).mpr h)
      have hncH := G.numComponents_insert_of_not_reachable H e hrH
      have hncF := G.numComponents_insert_of_not_reachable F e hr
      refine ⟨insert e F, Finset.insert_subset_insert e hFH,
        G.isAcyclic_insert_of_not_reachable heF hFacyc hr, ?_, by omega, ?_⟩
      · intro u v
        rw [G.reachable_insert_iff, G.reachable_insert_iff]
        simp only [hFreach]
      · rw [Finset.card_insert_of_notMem heF]
        omega

/-- Every connected edge subset `H` on a nonempty vertex set contains a spanning tree `T ⊆ H`. -/
theorem exists_spanningTree [Fintype V] [Nonempty V] [DecidableEq E]
    (G : FinGraph V E) (H : Finset E) (hconn : G.Connected H) :
    ∃ T : Finset E, T ⊆ H ∧ G.IsAcyclic T ∧ G.Connected T ∧
      T.card + 1 = Fintype.card V := by
  obtain ⟨T, hTH, hTacyc, hTreach, _, hTcard⟩ := G.exists_spanningForest H
  have hnc : G.numComponents H = 1 := (G.connected_iff_numComponents_eq_one H).mp hconn
  refine ⟨T, hTH, hTacyc, fun u v => (hTreach u v).mpr (hconn u v), ?_⟩
  omega

/-! ### Walks, simple trails, and `ZMod 2` boundary identities -/

/-- An edge walk in `S` from `u` to `v`. -/
inductive IsWalk (G : FinGraph V E) (S : Finset E) : V → V → List E → Prop
  | nil (u : V) : IsWalk G S u u []
  | cons {u w v : V} {e : E} {P : List E}
      (he : e ∈ S)
      (hend : G.endpts e = (u, w) ∨ G.endpts e = (w, u))
      (hP : IsWalk G S w v P) : IsWalk G S u v (e :: P)

/-- An edge-simple trail in `S` from `u` to `v`. -/
@[expose] def IsTrail (G : FinGraph V E) (S : Finset E) (u v : V) (P : List E) : Prop :=
  G.IsWalk S u v P ∧ P.Nodup

theorem IsWalk.reachable {G : FinGraph V E} {S : Finset E} {u v : V} {P : List E}
    (hP : G.IsWalk S u v P) : G.Reachable S u v := by
  induction hP with
  | nil u => exact G.reachable_refl S u
  | cons he hend _ ih => exact Relation.ReflTransGen.head ⟨_, he, hend⟩ ih

theorem IsWalk.append {G : FinGraph V E} {S : Finset E} {u w v : V} {P₁ P₂ : List E}
    (h₁ : G.IsWalk S u w P₁) (h₂ : G.IsWalk S w v P₂) :
    G.IsWalk S u v (P₁ ++ P₂) := by
  induction h₁ with
  | nil _ => exact h₂
  | cons he hend _ ih => exact IsWalk.cons he hend (ih h₂)

theorem IsWalk.reverse {G : FinGraph V E} {S : Finset E} {u v : V} {P : List E}
    (hP : G.IsWalk S u v P) : G.IsWalk S v u P.reverse := by
  induction hP with
  | nil u => exact IsWalk.nil u
  | cons he hend _ ih =>
    rw [List.reverse_cons]
    exact ih.append (IsWalk.cons he hend.symm (IsWalk.nil _))

theorem IsWalk.mono {G : FinGraph V E} {S T : Finset E} (hST : S ⊆ T) {u v : V} {P : List E}
    (hP : G.IsWalk S u v P) : G.IsWalk T u v P := by
  induction hP with
  | nil u => exact IsWalk.nil u
  | cons he hend _ ih => exact IsWalk.cons (hST he) hend ih

theorem IsWalk.mem_edges {G : FinGraph V E} {S : Finset E} {u v : V} {P : List E}
    (hP : G.IsWalk S u v P) {e : E} (he : e ∈ P) : e ∈ S := by
  induction hP with
  | nil _ => cases he
  | cons heS _ _ ih =>
    rcases List.mem_cons.mp he with rfl | he'
    · exact heS
    · exact ih he'

theorem IsWalk.mem_iff_subset {G : FinGraph V E} {S : Finset E} {u v : V} {P : List E}
    (hP : G.IsWalk S u v P) {T : Finset E} (hPT : ∀ e ∈ P, e ∈ T) :
    G.IsWalk T u v P := by
  induction hP with
  | nil u => exact IsWalk.nil u
  | cons _ hend _ ih =>
    exact IsWalk.cons (hPT _ List.mem_cons_self) hend
      (ih (fun e he => hPT e (List.mem_cons_of_mem _ he)))

theorem reachable_iff_exists_walk (G : FinGraph V E) (S : Finset E) (u v : V) :
    G.Reachable S u v ↔ ∃ P, G.IsWalk S u v P := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], IsWalk.nil u⟩
    | tail _ hstep ih =>
      rcases ih with ⟨P, hP⟩
      rcases hstep with ⟨e, he, hend⟩
      exact ⟨P ++ [e], hP.append (IsWalk.cons he hend (IsWalk.nil _))⟩
  · rintro ⟨P, hP⟩
    exact hP.reachable

/-- From a walk containing an edge `e`, extract a strictly shorter sub-walk when `e` repeats. -/
private theorem exists_shorter_walk_of_mem (G : FinGraph V E) {S : Finset E} {w v : V}
    {e : E} {P : List E} (hP : G.IsWalk S w v P) (heP : e ∈ P) :
    ∃ P', P'.length < P.length ∧
      (G.IsWalk S (G.endpts e).1 v P' ∨ G.IsWalk S (G.endpts e).2 v P') := by
  induction hP with
  | nil _ => cases heP
  | @cons a b _ e' Q he' hend hQ ih =>
    rcases List.mem_cons.mp heP with rfl | heQ
    · refine ⟨Q, by simp, ?_⟩
      rcases hend with h | h
      · right; rwa [h]
      · left; rwa [h]
    · obtain ⟨P', hlen, hwalk⟩ := ih heQ
      exact ⟨P', by simp; omega, hwalk⟩

/-- Any walk can be shortened to an edge-simple trail (`Nodup`) of length `≤ P.length`. -/
theorem exists_trail_of_walk (G : FinGraph V E) {S : Finset E} {u v : V} {P : List E}
    (hP : G.IsWalk S u v P) : ∃ Q, G.IsTrail S u v Q ∧ Q.length ≤ P.length := by
  classical
  -- Strong induction on `P.length`
  suffices ∀ n, ∀ (u v : V) (P : List E), P.length = n → G.IsWalk S u v P →
      ∃ Q, G.IsTrail S u v Q ∧ Q.length ≤ P.length from this P.length u v P rfl hP
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u v P hlen hwalk
    cases hwalk with
    | nil u => exact ⟨[], ⟨IsWalk.nil u, List.nodup_nil⟩, le_rfl⟩
    | @cons u w v e P' heS hend hP' =>
      by_cases heP' : e ∈ P'
      · obtain ⟨R, hRlen, hRwalk⟩ := G.exists_shorter_walk_of_mem hP' heP'
        -- Either `R` starts at `u` (length < P'.length < n), or `R` starts at `w` (prepend `e`, length ≤ P'.length < n)
        have hshortcut : ∃ T, G.IsWalk S u v T ∧ T.length < (e :: P').length := by
          rcases hend with h1 | h2
          · rcases hRwalk with hRa | hRb
            · rw [h1] at hRa; exact ⟨R, hRa, by simp; omega⟩
            · rw [h1] at hRb; exact ⟨e :: R, IsWalk.cons heS (Or.inl h1) hRb, by simp; omega⟩
          · rcases hRwalk with hRa | hRb
            · rw [h2] at hRa; exact ⟨e :: R, IsWalk.cons heS (Or.inr h2) hRa, by simp; omega⟩
            · rw [h2] at hRb; exact ⟨R, hRb, by simp; omega⟩
        obtain ⟨T, hTwalk, hTlen⟩ := hshortcut
        obtain ⟨Q, hQtrail, hQlen⟩ := ih T.length (by omega) u v T rfl hTwalk
        exact ⟨Q, hQtrail, by omega⟩
      · obtain ⟨Q', ⟨hQ'walk, hQ'nodup⟩, hQ'len⟩ := ih P'.length (by simp at hlen; omega) w v P' rfl hP'
        by_cases heQ' : e ∈ Q'
        · obtain ⟨R, hRlen, hRwalk⟩ := G.exists_shorter_walk_of_mem hQ'walk heQ'
          have hshortcut : ∃ T, G.IsWalk S u v T ∧ T.length < (e :: P').length := by
            rcases hend with h1 | h2
            · rcases hRwalk with hRa | hRb
              · rw [h1] at hRa; exact ⟨R, hRa, by simp; omega⟩
              · rw [h1] at hRb; exact ⟨e :: R, IsWalk.cons heS (Or.inl h1) hRb, by simp; omega⟩
            · rcases hRwalk with hRa | hRb
              · rw [h2] at hRa; exact ⟨e :: R, IsWalk.cons heS (Or.inr h2) hRa, by simp; omega⟩
              · rw [h2] at hRb; exact ⟨R, hRb, by simp; omega⟩
          obtain ⟨T, hTwalk, hTlen⟩ := hshortcut
          obtain ⟨Q, hQtrail, hQlen⟩ := ih T.length (by omega) u v T rfl hTwalk
          exact ⟨Q, hQtrail, by omega⟩
        · exact ⟨e :: Q', ⟨IsWalk.cons heS hend hQ'walk, List.nodup_cons.mpr ⟨heQ', hQ'nodup⟩⟩,
            by simp; omega⟩

theorem reachable_iff_exists_trail (G : FinGraph V E) (S : Finset E) (u v : V) :
    G.Reachable S u v ↔ ∃ P, G.IsTrail S u v P := by
  constructor
  · intro h
    obtain ⟨P, hP⟩ := (G.reachable_iff_exists_walk S u v).mp h
    obtain ⟨Q, hQ, _⟩ := G.exists_trail_of_walk hP
    exact ⟨Q, hQ⟩
  · rintro ⟨P, hP, _⟩
    exact hP.reachable

/-- In `ZMod 2`, the vertex-boundary of a simple trail from `u` to `v` is `1_u + 1_v`. -/
theorem trail_zmod2_boundary [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) {S : Finset E} {u v : V} {P : List E}
    (hP : G.IsTrail S u v P) (w : V) :
    (∑ e ∈ P.toFinset,
      if w = (G.endpts e).1 ∨ w = (G.endpts e).2 then (1 : ZMod 2) else 0) =
      (if w = u then (1 : ZMod 2) else 0) + (if w = v then 1 else 0) := by
  rcases hP with ⟨hwalk, hnodup⟩
  induction hwalk with
  | nil u =>
    simp only [List.toFinset_nil, Finset.sum_empty]
    by_cases hwu : w = u
    · simp only [hwu, ↓reduceIte]; decide
    · simp only [hwu, ↓reduceIte, add_zero]
  | @cons u x v e P' heS hend hP' ih =>
    rcases List.nodup_cons.mp hnodup with ⟨heP', hnodup'⟩
    have hefin : e ∉ P'.toFinset := by simpa using heP'
    rw [List.toFinset_cons, Finset.sum_insert hefin, ih hnodup']
    have hne : u ≠ x := by
      rcases hend with h | h
      · intro heq; exact G.loopless e (by rw [h, heq])
      · intro heq; exact G.loopless e (by rw [h, heq])
    have hend_iff : (w = (G.endpts e).1 ∨ w = (G.endpts e).2) ↔ (w = u ∨ w = x) := by
      rcases hend with h | h
      · rw [h]
      · rw [h]; exact or_comm
    rw [if_congr hend_iff rfl rfl]
    split_ifs
    all_goals first
      | decide
      | (exfalso; grind)

/-- An acyclic subgraph carries NO nonzero `ZMod 2`-cycle (edge function with even degree at every vertex). -/
theorem acyclic_zmod2_cycle_eq_zero [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) {T : Finset E} (hT : G.IsAcyclic T) (γ : E → ZMod 2)
    (hsupp : ∀ e, e ∉ T → γ e = 0)
    (hdiv : ∀ v : V,
      ∑ e : E, (if v = (G.endpts e).1 ∨ v = (G.endpts e).2 then γ e else 0) = 0) :
    γ = 0 := by
  classical
  funext e₀
  by_cases he₀ : e₀ ∈ T
  · let A : Finset V := Finset.univ.filter fun v => G.Reachable (T.erase e₀) (G.endpts e₀).1 v
    have hsum0 : ∑ v ∈ A, ∑ e : E,
        (if v = (G.endpts e).1 ∨ v = (G.endpts e).2 then γ e else 0) = 0 :=
      Finset.sum_eq_zero (fun v _ => hdiv v)
    rw [Finset.sum_comm] at hsum0
    have hinner : ∀ e : E,
        (∑ v ∈ A, if v = (G.endpts e).1 ∨ v = (G.endpts e).2 then γ e else 0) =
          (if (G.endpts e).1 ∈ A then γ e else 0) + (if (G.endpts e).2 ∈ A then γ e else 0) := by
      intro e
      have hne : (G.endpts e).1 ≠ (G.endpts e).2 := G.loopless e
      have hsplit : ∀ v : V,
          (if v = (G.endpts e).1 ∨ v = (G.endpts e).2 then γ e else 0) =
            (if v = (G.endpts e).1 then γ e else 0) + (if v = (G.endpts e).2 then γ e else 0) := by
        intro v
        split_ifs <;> first | (simp; done) | (exfalso; grind)
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp_rw [hinner] at hsum0
    have hterm : ∀ e : E, e ≠ e₀ →
        (if (G.endpts e).1 ∈ A then γ e else 0) + (if (G.endpts e).2 ∈ A then γ e else 0) = 0 := by
      intro e hene
      by_cases heT : e ∈ T
      · have heerase : e ∈ T.erase e₀ := Finset.mem_erase.mpr ⟨hene, heT⟩
        have hiff : (G.endpts e).1 ∈ A ↔ (G.endpts e).2 ∈ A := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h; exact G.reachable_trans _ h (G.reachable_edge heerase)
          · intro h; exact G.reachable_trans _ h (G.reachable_symm _ (G.reachable_edge heerase))
        by_cases h1 : (G.endpts e).1 ∈ A
        · have h2 : (G.endpts e).2 ∈ A := hiff.mp h1
          simp only [h1, h2, ↓reduceIte]
          exact CharTwo.add_self_eq_zero (γ e)
        · have h2 : (G.endpts e).2 ∉ A := fun h => h1 (hiff.mpr h)
          simp [h1, h2]
      · simp [hsupp e heT]
    have hsingle : (∑ e : E,
        ((if (G.endpts e).1 ∈ A then γ e else 0) + (if (G.endpts e).2 ∈ A then γ e else 0))) =
        (if (G.endpts e₀).1 ∈ A then γ e₀ else 0) + (if (G.endpts e₀).2 ∈ A then γ e₀ else 0) :=
      Finset.sum_eq_single e₀ (fun e _ hene => hterm e hene) (fun h => absurd (Finset.mem_univ e₀) h)
    rw [hsingle] at hsum0
    have h1A : (G.endpts e₀).1 ∈ A := by
      simp [A, G.reachable_refl]
    have h2A : (G.endpts e₀).2 ∉ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hT e₀ he₀
    simp only [h1A, h2A, ↓reduceIte, add_zero] at hsum0
    exact hsum0
  · exact hsupp e₀ he₀

/-- In an acyclic subgraph `T`, any two simple trails between `u` and `v` have the exact same edge set. -/
theorem acyclic_trail_toFinset_eq [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) {T : Finset E} (hT : G.IsAcyclic T) {u v : V} {P₁ P₂ : List E}
    (h₁ : G.IsTrail T u v P₁) (h₂ : G.IsTrail T u v P₂) :
    P₁.toFinset = P₂.toFinset := by
  let γ : E → ZMod 2 := fun e =>
    (if e ∈ P₁.toFinset then 1 else 0) + (if e ∈ P₂.toFinset then 1 else 0)
  have hzero : γ = 0 := by
    apply G.acyclic_zmod2_cycle_eq_zero hT γ
    · intro e heT
      have h1 : e ∉ P₁.toFinset := fun h => heT (h₁.1.mem_edges (List.mem_toFinset.mp h))
      have h2 : e ∉ P₂.toFinset := fun h => heT (h₂.1.mem_edges (List.mem_toFinset.mp h))
      simp only [γ, h1, h2, ↓reduceIte, add_zero]
    · intro w
      have hsum_ind : ∀ (A : Finset E),
          (∑ e : E, if w = (G.endpts e).1 ∨ w = (G.endpts e).2 then
            (if e ∈ A then (1 : ZMod 2) else 0) else 0) =
          ∑ e ∈ A, if w = (G.endpts e).1 ∨ w = (G.endpts e).2 then (1 : ZMod 2) else 0 := by
        intro A
        rw [← Finset.sum_subset (Finset.subset_univ A)]
        · refine Finset.sum_congr rfl fun e he => by simp [he]
        · intro e _ he; simp [he]
      have hsplit : (∑ e : E, if w = (G.endpts e).1 ∨ w = (G.endpts e).2 then γ e else 0) =
          (∑ e ∈ P₁.toFinset, if w = (G.endpts e).1 ∨ w = (G.endpts e).2 then (1 : ZMod 2) else 0) +
          (∑ e ∈ P₂.toFinset, if w = (G.endpts e).1 ∨ w = (G.endpts e).2 then (1 : ZMod 2) else 0) := by
        simp only [γ, ite_add_zero, Finset.sum_add_distrib, hsum_ind]
      rw [hsplit, G.trail_zmod2_boundary h₁ w, G.trail_zmod2_boundary h₂ w]
      exact CharTwo.add_self_eq_zero _
  ext e
  have he := congr_fun hzero e
  simp only [γ, Pi.zero_apply] at he
  by_cases h1 : e ∈ P₁.toFinset <;> by_cases h2 : e ∈ P₂.toFinset <;> simp [h1, h2] at he ⊢

/-- Fundamental cycle uniqueness in an acyclic subgraph `T`:
if `γ : E → ZMod 2` is a `ZMod 2`-cycle supported in `insert e₀ T` with `γ e₀ = 1`,
and `P` is a simple trail in `T` between the endpoints of `e₀`, then `γ` is the indicator of
`insert e₀ P.toFinset`. -/
theorem acyclic_fundamental_cycle_eq [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) {T : Finset E} (hT : G.IsAcyclic T) {e₀ : E} (he₀ : e₀ ∉ T)
    {P : List E} (hP : G.IsTrail T (G.endpts e₀).1 (G.endpts e₀).2 P)
    (γ : E → ZMod 2) (hγ0 : γ e₀ = 1)
    (hsupp : ∀ e, e ∉ insert e₀ T → γ e = 0)
    (hdiv : ∀ v : V,
      ∑ e : E, (if v = (G.endpts e).1 ∨ v = (G.endpts e).2 then γ e else 0) = 0) :
    ∀ e ∈ T, γ e = 1 ↔ e ∈ P := by
  let δ : E → ZMod 2 := fun e =>
    γ e + (if e = e₀ then 1 else 0) + (if e ∈ P.toFinset then 1 else 0)
  have he₀P : e₀ ∉ P.toFinset := fun h => he₀ (hP.1.mem_edges (List.mem_toFinset.mp h))
  have hzero : δ = 0 := by
    apply G.acyclic_zmod2_cycle_eq_zero hT δ
    · intro e heT
      by_cases h : e = e₀
      · subst h
        simp only [δ, hγ0, ↓reduceIte, he₀P, add_zero]
        decide
      · have hnotins : e ∉ insert e₀ T := by simp [h, heT]
        have hnotP : e ∉ P.toFinset := fun hp => heT (hP.1.mem_edges (List.mem_toFinset.mp hp))
        simp only [δ, hsupp e hnotins, h, hnotP, ↓reduceIte, add_zero]
    · intro w
      have hsplit : (∑ e : E, if w = (G.endpts e).1 ∨ w = (G.endpts e).2 then δ e else 0) =
          (∑ e : E, if w = (G.endpts e).1 ∨ w = (G.endpts e).2 then γ e else 0) +
          (if w = (G.endpts e₀).1 ∨ w = (G.endpts e₀).2 then (1 : ZMod 2) else 0) +
          (∑ e ∈ P.toFinset, if w = (G.endpts e).1 ∨ w = (G.endpts e).2 then (1 : ZMod 2) else 0) := by
        have h1 : ∀ e : E, (if w = (G.endpts e).1 ∨ w = (G.endpts e).2 then δ e else 0) =
            (if w = (G.endpts e).1 ∨ w = (G.endpts e).2 then γ e else 0) +
            (if e = e₀ then (if w = (G.endpts e).1 ∨ w = (G.endpts e).2 then (1 : ZMod 2) else 0) else 0) +
            (if e ∈ P.toFinset then (if w = (G.endpts e).1 ∨ w = (G.endpts e).2 then (1 : ZMod 2) else 0) else 0) := by
          intro e; dsimp only [δ]; split_ifs <;> simp
        simp_rw [h1, Finset.sum_add_distrib]
        congr 1
        · congr 1
          rw [Finset.sum_ite_eq' Finset.univ e₀]
          simp
        · rw [← Finset.sum_subset (Finset.subset_univ P.toFinset)]
          · refine Finset.sum_congr rfl fun e he => by simp [he]
          · intro e _ he; simp [he]
      rw [hsplit, hdiv w, zero_add, G.trail_zmod2_boundary hP w]
      have hne : (G.endpts e₀).1 ≠ (G.endpts e₀).2 := G.loopless e₀
      split_ifs <;> first | decide | (exfalso; grind)
  intro e heT
  have hene : e ≠ e₀ := fun h => he₀ (h ▸ heT)
  have hval := congr_fun hzero e
  simp only [δ, hene, ↓reduceIte, add_zero, Pi.zero_apply] at hval
  have heq : γ e = if e ∈ P.toFinset then 1 else 0 := by
    have := congr_arg (· + (if e ∈ P.toFinset then (1 : ZMod 2) else 0)) hval
    simp only [zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero] at this
    exact this
  rw [heq]
  simp only [List.mem_toFinset]
  by_cases hp : e ∈ P <;> simp [hp]

/-! ### Rooted spanning forests & parent maps -/

/-- Ancestry along a parent map `par` rooted at `R`: walking up `par` from `z` reaches `x`. -/
@[expose] def IsAncestor (R : Finset V) (par : V → V) (x z : V) : Prop :=
  Relation.ReflTransGen (fun a b => a ∉ R ∧ b = par a) z x

/-- Given an acyclic forest `F` with `F.card + R.card = Fintype.card V` and no two distinct
roots in `R` connected in `F`, every vertex reaches a unique root in `R`, yielding a rooted
parent map `par : V → V` with depth function `dist : V → ℕ` and exact edge/subtree properties. -/
theorem exists_rooted_parent [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) (F : Finset E) (R : Finset V)
    (hacyc : G.IsAcyclic F)
    (hcard : F.card + R.card = Fintype.card V)
    (hsep : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → ¬ G.Reachable F r₁ r₂) :
    ∃ (par : V → V) (dist : V → ℕ),
      (∀ r ∈ R, par r = r ∧ dist r = 0) ∧
      (∀ v, v ∉ R → G.adj F v (par v) ∧ dist (par v) + 1 = dist v) ∧
      (∀ v, ∃ r ∈ R, par^[dist v] v = r) ∧
      (∀ e ∈ F, par (G.endpts e).1 = (G.endpts e).2 ∨ par (G.endpts e).2 = (G.endpts e).1) ∧
      (∀ x, x ∉ R →
        (∀ r ∈ R, ¬ IsAncestor R par x r) ∧
        IsAncestor R par x x ∧
        ¬ IsAncestor R par x (par x) ∧
        (∀ e ∈ F,
          (IsAncestor R par x (G.endpts e).1 ↔ ¬ IsAncestor R par x (G.endpts e).2) ↔
            (G.endpts e = (x, par x) ∨ G.endpts e = (par x, x)))) := by
  classical
  -- Step 1: `R` bijects with the connected components of `F`.
  have hnc : G.numComponents F = R.card := by
    have := (G.isAcyclic_iff_numComponents_add_card F).mp hacyc
    omega
  set Q := Quotient (G.reachableSetoid F)
  let emb : {r : V // r ∈ R} → Q := fun r => Quotient.mk (G.reachableSetoid F) r.1
  have hemb_inj : Function.Injective emb := by
    rintro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hsep r₁ hr₁ r₂ hr₂ hne (Quotient.exact heq)
  have hcard_eq : Fintype.card {r : V // r ∈ R} = Fintype.card Q := by
    rw [Fintype.card_coe]
    exact hnc.symm
  have hemb_surj : Function.Surjective emb :=
    (Fintype.bijective_iff_injective_and_card emb).mpr ⟨hemb_inj, hcard_eq⟩ |>.2
  -- Every vertex reaches a unique root in `R`.
  have hex_root : ∀ v : V, ∃ r ∈ R, G.Reachable F v r := by
    intro v
    obtain ⟨⟨r, hr⟩, hq⟩ := hemb_surj (Quotient.mk (G.reachableSetoid F) v)
    exact ⟨r, hr, G.reachable_symm F (Quotient.exact hq)⟩
  have huniq_root : ∀ v r₁ r₂, r₁ ∈ R → r₂ ∈ R →
      G.Reachable F v r₁ → G.Reachable F v r₂ → r₁ = r₂ := by
    intro v r₁ r₂ hr₁ hr₂ h1 h2
    by_contra hne
    exact hsep r₁ hr₁ r₂ hr₂ hne (G.reachable_trans F (G.reachable_symm F h1) h2)
  -- Step 2: Define `dist v` = minimum length of a walk in `F` from `v` to some root in `R`.
  have hex_len : ∀ v : V, ∃ k : ℕ, ∃ r ∈ R, ∃ P : List E, P.length = k ∧ G.IsWalk F v r P := by
    intro v
    obtain ⟨r, hr, hreach⟩ := hex_root v
    obtain ⟨P, hP⟩ := (G.reachable_iff_exists_walk F v r).mp hreach
    exact ⟨P.length, r, hr, P, rfl, hP⟩
  let dist : V → ℕ := fun v => Nat.find (hex_len v)
  have hdist_spec : ∀ v, ∃ r ∈ R, ∃ P : List E, P.length = dist v ∧ G.IsWalk F v r P :=
    fun v => Nat.find_spec (hex_len v)
  have hdist_min : ∀ v r P, r ∈ R → G.IsWalk F v r P → dist v ≤ P.length :=
    fun v r P hr hP => Nat.find_min' (hex_len v) ⟨r, hr, P, rfl, hP⟩
  have hdist_zero_iff : ∀ v, dist v = 0 ↔ v ∈ R := by
    intro v
    constructor
    · intro h0
      obtain ⟨r, hr, P, hlen, hwalk⟩ := hdist_spec v
      rw [h0] at hlen
      cases P with
      | nil => cases hwalk; exact hr
      | cons _ _ => simp at hlen
    · intro hv
      exact Nat.eq_zero_of_le_zero (hdist_min v v [] hv (IsWalk.nil v))
  -- Step 3: For each non-root `v`, pick its first step toward its root as `par v`.
  have hstep_exists : ∀ v, v ∉ R → ∃ w, G.adj F v w ∧ dist w + 1 = dist v := by
    intro v hv
    obtain ⟨r, hr, P, hlen, hwalk⟩ := hdist_spec v
    cases hwalk with
    | nil _ => exact absurd hr hv
    | @cons _ w _ e P' heS hend hP' =>
      refine ⟨w, ⟨e, heS, hend⟩, ?_⟩
      have hle1 : dist w ≤ P'.length := hdist_min w r P' hr hP'
      obtain ⟨r', hr', Q, hQlen, hQwalk⟩ := hdist_spec w
      have hle2 : dist v ≤ Q.length + 1 :=
        hdist_min v r' (e :: Q) hr' (IsWalk.cons heS hend hQwalk)
      simp only [List.length_cons] at hlen
      omega
  let par : V → V := fun v =>
    if hv : v ∈ R then v else Classical.choose (hstep_exists v hv)
  have hpar_root : ∀ r ∈ R, par r = r ∧ dist r = 0 := fun r hr =>
    ⟨by simp [par, hr], (hdist_zero_iff r).mpr hr⟩
  have hpar_nonroot : ∀ v, v ∉ R → G.adj F v (par v) ∧ dist (par v) + 1 = dist v := by
    intro v hv
    have hparv : par v = Classical.choose (hstep_exists v hv) := by simp [par, hv]
    rw [hparv]
    exact Classical.choose_spec (hstep_exists v hv)
  -- Helper: iterating `par` reaches a root in `dist v` steps.
  have hiter : ∀ k v, dist v = k → ∃ r ∈ R, par^[k] v = r := by
    intro k
    induction k with
    | zero =>
      intro v h0
      exact ⟨v, (hdist_zero_iff v).mp h0, rfl⟩
    | succ k ih =>
      intro v hk
      have hv : v ∉ R := fun hr => by rw [(hdist_zero_iff v).mpr hr] at hk; omega
      obtain ⟨_, hstep⟩ := hpar_nonroot v hv
      obtain ⟨r, hr, hpar⟩ := ih (par v) (by omega)
      refine ⟨r, hr, ?_⟩
      rw [Function.iterate_succ_apply]
      exact hpar
  -- Helper: any walk from `v` to `R` of length `dist v` has `par v` as its first step?
  -- Even better: for ANY `e ∈ F` with endpoints `(u, w)`, `dist u ≠ dist w` and in fact
  -- the strictly deeper endpoint MUST have `par` equal to the shallower endpoint!
  have hpar_unique_step : ∀ v w, v ∉ R → G.adj F v w → dist w < dist v → par v = w := by
    intro v w hv hadj hlt
    by_contra hne
    -- `v` has TWO distinct steps into `F`: to `par v` (via some `e₁ ∈ F`) and to `w` (via some `e₂ ∈ F`).
    -- Both `par v` and `w` have strictly smaller `dist` than `v`, so walking from `par v` and `w`
    -- via `par` to their roots stays strictly below `dist v` (hence avoids `v` and uses neither `e₁` nor `e₂`!).
    obtain ⟨⟨e₁, he₁, hend₁⟩, hd₁⟩ := hpar_nonroot v hv
    rcases hadj with ⟨e₂, he₂, hend₂⟩
    have hene : e₁ ≠ e₂ := by
      intro heq
      subst heq
      have hne_v : v ≠ par v := fun h => by rw [← h] at hd₁; omega
      rcases hend₁ with h1 | h1 <;> rcases hend₂ with h2 | h2
      · exact hne (Prod.mk.inj (h1.symm.trans h2)).2
      · exact hne_v (Prod.mk.inj (h1.symm.trans h2)).2.symm
      · exact hne_v (Prod.mk.inj (h1.symm.trans h2)).1.symm
      · exact hne (Prod.mk.inj (h1.symm.trans h2)).1
    -- Any vertex `z` with `dist z < dist v` reaches a root in `F.erase e₁`!
    have hbelow_reach : ∀ d z, dist z = d → d < dist v → ∃ r ∈ R, G.Reachable (F.erase e₁) z r := by
      intro d
      induction d with
      | zero =>
        intro z hz _
        exact ⟨z, (hdist_zero_iff z).mp hz, G.reachable_refl _ z⟩
      | succ d ih =>
        intro z hz hltz
        have hzR : z ∉ R := fun hr => by rw [(hdist_zero_iff z).mpr hr] at hz; omega
        obtain ⟨⟨e', he', hend'⟩, hdz⟩ := hpar_nonroot z hzR
        have he'ne : e' ≠ e₁ := by
          intro heq
          subst heq
          have hvz : v = z ∨ v = par z := by
            rcases hend₁ with h1 | h1 <;> rcases hend' with h2 | h2
            · left; exact (Prod.mk.inj (h1.symm.trans h2)).1
            · right; exact (Prod.mk.inj (h1.symm.trans h2)).1
            · right; exact (Prod.mk.inj (h1.symm.trans h2)).2
            · left; exact (Prod.mk.inj (h1.symm.trans h2)).2
          rcases hvz with rfl | rfl <;> omega
        obtain ⟨r, hr, hreach⟩ := ih (par z) (by omega) (by omega)
        exact ⟨r, hr, Relation.ReflTransGen.head ⟨e', Finset.mem_erase.mpr ⟨he'ne, he'⟩, hend'⟩ hreach⟩
    obtain ⟨r₁, hr₁, hreach₁⟩ := hbelow_reach (dist (par v)) (par v) rfl (by omega)
    obtain ⟨r₂, hr₂, hreach₂⟩ := hbelow_reach (dist w) w rfl hlt
    have hr_eq : r₁ = r₂ := by
      apply huniq_root v r₁ r₂ hr₁ hr₂
      · exact G.reachable_trans F (Relation.ReflTransGen.single ⟨e₁, he₁, hend₁⟩)
          (G.reachable_mono (Finset.erase_subset e₁ F) hreach₁)
      · exact G.reachable_trans F (Relation.ReflTransGen.single ⟨e₂, he₂, hend₂⟩)
          (G.reachable_mono (Finset.erase_subset e₁ F) hreach₂)
    subst hr_eq
    -- Now `v ~ w ~ r₁ ~ par v` in `F.erase e₁`, contradicting `hacyc e₁ he₁`!
    have hv_to_parv : G.Reachable (F.erase e₁) v (par v) :=
      Relation.ReflTransGen.head ⟨e₂, Finset.mem_erase.mpr ⟨hene.symm, he₂⟩, hend₂⟩
        (G.reachable_trans _ hreach₂ (G.reachable_symm _ hreach₁))
    rcases hend₁ with h1 | h1
    · exact hacyc e₁ he₁ (by rwa [h1])
    · exact hacyc e₁ he₁ (by rw [h1]; exact G.reachable_symm _ hv_to_parv)
  -- For any edge `e ∈ F` with endpoints `(a, b)`, `dist a ≠ dist b`!
  have hdist_ne_of_edge : ∀ e ∈ F, dist (G.endpts e).1 ≠ dist (G.endpts e).2 := by
    intro e he heq
    -- Both `a = (G.endpts e).1` and `b = (G.endpts e).2` walk strictly down via `par`
    -- (never using `e` since `e` connects two vertices of equal `dist`!), reaching the same root!
    have hdown : ∀ d z, dist z = d → ∃ r ∈ R, G.Reachable (F.erase e) z r := by
      intro d
      induction d with
      | zero =>
        intro z hz
        exact ⟨z, (hdist_zero_iff z).mp hz, G.reachable_refl _ z⟩
      | succ d ih =>
        intro z hz
        have hzR : z ∉ R := fun hr => by rw [(hdist_zero_iff z).mpr hr] at hz; omega
        obtain ⟨⟨e', he', hend'⟩, hdz⟩ := hpar_nonroot z hzR
        have he'ne : e' ≠ e := by
          intro h; subst h
          rcases hend' with h1 | h1
          · rw [h1] at heq; dsimp only at heq; omega
          · rw [h1] at heq; dsimp only at heq; omega
        obtain ⟨r, hr, hreach⟩ := ih (par z) (by omega)
        exact ⟨r, hr, Relation.ReflTransGen.head ⟨e', Finset.mem_erase.mpr ⟨he'ne, he'⟩, hend'⟩ hreach⟩
    obtain ⟨r₁, hr₁, hreach₁⟩ := hdown (dist (G.endpts e).1) (G.endpts e).1 rfl
    obtain ⟨r₂, hr₂, hreach₂⟩ := hdown (dist (G.endpts e).2) (G.endpts e).2 rfl
    have hreq : r₁ = r₂ :=
      huniq_root (G.endpts e).1 r₁ r₂ hr₁ hr₂
        (G.reachable_mono (Finset.erase_subset e F) hreach₁)
        (G.reachable_trans F (G.reachable_edge he) (G.reachable_mono (Finset.erase_subset e F) hreach₂))
    subst hreq
    exact hacyc e he (G.reachable_trans _ hreach₁ (G.reachable_symm _ hreach₂))
  -- Therefore for EVERY `e ∈ F`, either `par a = b` or `par b = a`!
  have hedge_par : ∀ e ∈ F, par (G.endpts e).1 = (G.endpts e).2 ∨ par (G.endpts e).2 = (G.endpts e).1 := by
    intro e he
    have hne := hdist_ne_of_edge e he
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · right
      have h2R : (G.endpts e).2 ∉ R := fun hr => by rw [(hdist_zero_iff _).mpr hr] at hlt; omega
      exact hpar_unique_step (G.endpts e).2 (G.endpts e).1 h2R ⟨e, he, Or.inr rfl⟩ hlt
    · left
      have h1R : (G.endpts e).1 ∉ R := fun hr => by rw [(hdist_zero_iff _).mpr hr] at hgt; omega
      exact hpar_unique_step (G.endpts e).1 (G.endpts e).2 h1R ⟨e, he, Or.inl rfl⟩ hgt
  -- Ancestry properties
  have hanc_dist : ∀ x z, IsAncestor R par x z → dist x ≤ dist z := by
    intro x z h
    induction h with
    | refl => exact le_rfl
    | @tail a b _ hstep ih =>
      rcases hstep with ⟨haR, rfl⟩
      have hd := (hpar_nonroot a haR).2
      omega
  have hanc_not_root : ∀ x, x ∉ R → ∀ r ∈ R, ¬ IsAncestor R par x r := by
    intro x hxR r hr hanc
    have hle := hanc_dist x r hanc
    rw [(hdist_zero_iff r).mpr hr] at hle
    exact hxR ((hdist_zero_iff x).mp (Nat.eq_zero_of_le_zero hle))
  have hanc_not_par : ∀ x, x ∉ R → ¬ IsAncestor R par x (par x) := by
    intro x hxR hanc
    have hle := hanc_dist x (par x) hanc
    have hd := (hpar_nonroot x hxR).2
    omega
  have hanc_par_iff : ∀ x z, x ∉ R → z ∉ R → z ≠ x →
      (IsAncestor R par x z ↔ IsAncestor R par x (par z)) := by
    intro x z hxR hzR hzx
    constructor
    · intro hanc
      cases hanc using Relation.ReflTransGen.head_induction_on with
      | refl => exact absurd rfl hzx
      | head hstep hrest =>
        rcases hstep with ⟨_, rfl⟩
        exact hrest
    · intro hanc
      exact Relation.ReflTransGen.head ⟨hzR, rfl⟩ hanc
  refine ⟨par, dist, hpar_root, hpar_nonroot, fun v => hiter (dist v) v rfl, hedge_par, ?_⟩
  intro x hxR
  refine ⟨hanc_not_root x hxR, Relation.ReflTransGen.refl, hanc_not_par x hxR, ?_⟩
  intro e he
  have hpar_e := hedge_par e he
  -- Notice `par u = w` forces `u ∉ R` (since `G.loopless e` and `par r = r` for `r ∈ R`)!
  constructor
  · intro hdiff
    rcases hpar_e with h1 | h2
    · have huR : (G.endpts e).1 ∉ R := fun hr =>
        G.loopless e ((hpar_root _ hr).1.symm.trans h1)
      by_cases hux : (G.endpts e).1 = x
      · left; exact Prod.ext hux (by rw [← h1, hux])
      · exfalso
        have hiff := hanc_par_iff x (G.endpts e).1 hxR huR hux
        rw [h1] at hiff
        tauto
    · have hwR : (G.endpts e).2 ∉ R := fun hr =>
        G.loopless e (((hpar_root _ hr).1.symm.trans h2).symm)
      by_cases hwx : (G.endpts e).2 = x
      · right; exact Prod.ext (by rw [← h2, hwx]) hwx
      · exfalso
        have hiff := hanc_par_iff x (G.endpts e).2 hxR hwR hwx
        rw [h2] at hiff
        tauto
  · rintro (h | h)
    · rw [h]
      exact ⟨fun _ => hanc_not_par x hxR, fun _ => Relation.ReflTransGen.refl⟩
    · rw [h]
      exact ⟨fun h1 => absurd h1 (hanc_not_par x hxR), fun h2 => absurd Relation.ReflTransGen.refl h2⟩

end FinGraph

/-! ## Section 2: General Relation Component Counting & Partition Quotient Theorem -/

section PartitionComponents

variable {α : Type*} [DecidableEq α]

/-- Reachability inside `S : Finset α` along relation `R`. -/
@[expose] def RelReachable (R : α → α → Prop) (S : Finset α) (a b : α) : Prop :=
  Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ R x y) a b

/-- Connectedness of `S : Finset α` under relation `R`. -/
@[expose] def RelConnected (R : α → α → Prop) (S : Finset α) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, RelReachable R S a b

omit [DecidableEq α] in
theorem relReachable_symm {R : α → α → Prop} (hsym : ∀ a b, R a b → R b a)
    {S : Finset α} {a b : α} (h : RelReachable R S a b) : RelReachable R S b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hsym _ _ hstep.2.2⟩ ih

/-- Equivalence relation of `RelReachable R S` on `{x // x ∈ S}`. -/
@[expose] def relSetoid {R : α → α → Prop} (hsym : ∀ a b, R a b → R b a) (S : Finset α) :
    Setoid {x : α // x ∈ S} where
  r x y := RelReachable R S x.1 y.1
  iseqv :=
    ⟨fun _ => Relation.ReflTransGen.refl,
     fun h => relReachable_symm hsym h,
     fun h₁ h₂ => Relation.ReflTransGen.trans h₁ h₂⟩

open Classical in
/-- Number of connected components of `S : Finset α` under symmetric relation `R`. -/
@[expose] noncomputable def relCompCount {R : α → α → Prop} (hsym : ∀ a b, R a b → R b a)
    (S : Finset α) : ℕ :=
  Fintype.card (Quotient (relSetoid hsym S))

omit [DecidableEq α] in
theorem relCompCount_pos {R : α → α → Prop} (hsym : ∀ a b, R a b → R b a)
    {S : Finset α} (hS : S.Nonempty) : 0 < relCompCount hsym S := by
  classical
  obtain ⟨x, hx⟩ := hS
  unfold relCompCount
  exact Fintype.card_pos_iff.mpr ⟨Quotient.mk _ ⟨x, hx⟩⟩

omit [DecidableEq α] in
theorem relConnected_iff_relCompCount_eq_one {R : α → α → Prop} (hsym : ∀ a b, R a b → R b a)
    {S : Finset α} (hS : S.Nonempty) :
    RelConnected R S ↔ relCompCount hsym S = 1 := by
  classical
  unfold RelConnected relCompCount
  constructor
  · intro hconn
    obtain ⟨x₀, hx₀⟩ := hS
    refine Fintype.card_eq_one_iff.mpr ⟨Quotient.mk _ ⟨x₀, hx₀⟩, fun q => ?_⟩
    induction q using Quotient.ind with
    | _ y => exact Quotient.sound (hconn y.1 y.2 x₀ hx₀)
  · intro h1 a ha b hb
    obtain ⟨c, hc⟩ := Fintype.card_eq_one_iff.mp h1
    have hqa : Quotient.mk (relSetoid hsym S) ⟨a, ha⟩ = c := hc _
    have hqb : Quotient.mk (relSetoid hsym S) ⟨b, hb⟩ = c := hc _
    exact Quotient.exact (hqa.trans hqb.symm)

/-- **Universal Multi-Cap Component-Counting Theorem**:
If a connected finite set `F` (under symmetric relation `R`) is partitioned into `k`
nonempty pairwise-disjoint pieces `C : Fin k → Finset α`, and every inter-piece `R`-edge
lies in a finite bridge set `bridges : Finset (Sym2 α)`, then:
1. `∑ i, relCompCount hsym (C i) ≤ bridges.card + 1`, and
2. If equality `∑ i, relCompCount hsym (C i) = bridges.card + 1` holds, then EVERY bridge in
   `bridges` is active (realized by an inter-piece `R`-edge), and the quotient graph on
   `Σ i, Quotient (relSetoid hsym (C i))` with edges `bridges` is a spanning tree (in particular,
   every component of every piece `C i` contains an endpoint of some bridge in `bridges` when
   `∑ i, relCompCount hsym (C i) ≥ 2`). -/
theorem partition_sum_components_le {k : ℕ} {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a)
    (F : Finset α) (C : Fin k → Finset α)
    (hpart : F = Finset.univ.biUnion C)
    (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hnonempty : ∀ i, (C i).Nonempty)
    (hconn : RelConnected R F)
    (bridges : Finset (Sym2 α))
    (hbridges : ∀ i j, i ≠ j → ∀ a ∈ C i, ∀ b ∈ C j, R a b → s(a, b) ∈ bridges) :
    ∑ i : Fin k, relCompCount hsym (C i) ≤ bridges.card + 1 := by
  classical
  -- Vertices of the quotient graph `Q`: all components across all pieces `C i`.
  let VQ := Σ i : Fin k, Quotient (relSetoid hsym (C i))
  -- Map each element `x ∈ F` to its component in `VQ`.
  have hmem_unique : ∀ x ∈ F, ∃! i : Fin k, x ∈ C i := by
    intro x hx
    rw [hpart, Finset.mem_biUnion] at hx
    rcases hx with ⟨i, _, hxi⟩
    refine ⟨i, hxi, fun j hxj => ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj j i hne) hxj hxi
  let pieceOf : ∀ x : α, x ∈ F → Fin k := fun x hx => (hmem_unique x hx).choose
  have hpiece_mem : ∀ x (hx : x ∈ F), x ∈ C (pieceOf x hx) :=
    fun x hx => (hmem_unique x hx).choose_spec.1
  have hpiece_eq : ∀ x (hx : x ∈ F) i, x ∈ C i → pieceOf x hx = i :=
    fun x hx i hxi => ((hmem_unique x hx).choose_spec.2 i hxi).symm
  let compOf : ∀ x : α, x ∈ F → VQ := fun x hx =>
    ⟨pieceOf x hx, Quotient.mk (relSetoid hsym (C (pieceOf x hx))) ⟨x, hpiece_mem x hx⟩⟩
  have hcomp_mk : ∀ (x : α) (hx : x ∈ F) (i : Fin k) (hxi : x ∈ C i),
      compOf x hx = ⟨i, Quotient.mk (relSetoid hsym (C i)) ⟨x, hxi⟩⟩ := by
    intro x hx i hxi
    have hpi : pieceOf x hx = i := hpiece_eq x hx i hxi
    refine Sigma.ext hpi ?_
    have haux : ∀ (j : Fin k) (hj : j = i) (hxj : x ∈ C j),
        HEq (Quotient.mk (relSetoid hsym (C j)) ⟨x, hxj⟩)
            (Quotient.mk (relSetoid hsym (C i)) ⟨x, hxi⟩) := by
      rintro _ rfl _; exact HEq.rfl
    exact haux (pieceOf x hx) hpi (hpiece_mem x hx)
  -- Active bridges: those `s ∈ bridges` realized by an inter-piece `R`-edge `(a, b)`.
  let isActive (s : Sym2 α) : Prop :=
    ∃ (i j : Fin k) (a b : α), i ≠ j ∧ a ∈ C i ∧ b ∈ C j ∧ R a b ∧ s = s(a, b)
  let EAct : Finset (Sym2 α) := bridges.filter isActive
  -- Endpoint map on `EAct`: each active bridge connects two distinct vertices of `VQ`.
  have hend_exists : ∀ e : {s // s ∈ EAct}, ∃ p : VQ × VQ, p.1 ≠ p.2 ∧
      ∃ (i j : Fin k) (a b : α) (ha : a ∈ C i) (hb : b ∈ C j),
        i ≠ j ∧ R a b ∧ e.1 = s(a, b) ∧
        p = (⟨i, Quotient.mk _ ⟨a, ha⟩⟩, ⟨j, Quotient.mk _ ⟨b, hb⟩⟩) := by
    intro ⟨s, hs⟩
    have hact : isActive s := (Finset.mem_filter.mp hs).2
    rcases hact with ⟨i, j, a, b, hij, ha, hb, hab, rfl⟩
    refine ⟨(⟨i, Quotient.mk _ ⟨a, ha⟩⟩, ⟨j, Quotient.mk _ ⟨b, hb⟩⟩), ?_,
      i, j, a, b, ha, hb, hij, hab, rfl, rfl⟩
    intro heq
    exact hij (congr_arg Sigma.fst heq)
  let GQ : FinGraph VQ {s // s ∈ EAct} :=
    { endpts := fun e => (hend_exists e).choose
      loopless := fun e => (hend_exists e).choose_spec.1 }
  -- Every inter-piece `R`-step produces an edge in `GQ` between `compOf a` and `compOf b`.
  have hstep_adj : ∀ a b (ha : a ∈ F) (hb : b ∈ F), R a b →
      compOf a ha = compOf b hb ∨ GQ.adj Finset.univ (compOf a ha) (compOf b hb) := by
    intro a b ha hb hab
    by_cases hpeq : pieceOf a ha = pieceOf b hb
    · left
      have ha' : a ∈ C (pieceOf a ha) := hpiece_mem a ha
      have hb' : b ∈ C (pieceOf a ha) := hpeq ▸ hpiece_mem b hb
      rw [hcomp_mk a ha (pieceOf a ha) ha', hcomp_mk b hb (pieceOf a ha) hb']
      congr 1
      exact Quotient.sound (Relation.ReflTransGen.single ⟨ha', hb', hab⟩)
    · right
      have hsB : s(a, b) ∈ bridges :=
        hbridges _ _ hpeq a (hpiece_mem a ha) b (hpiece_mem b hb) hab
      have hsAct : s(a, b) ∈ EAct :=
        Finset.mem_filter.mpr ⟨hsB, pieceOf a ha, pieceOf b hb, a, b, hpeq,
          hpiece_mem a ha, hpiece_mem b hb, hab, rfl⟩
      let e : {s // s ∈ EAct} := ⟨s(a, b), hsAct⟩
      refine ⟨e, Finset.mem_univ e, ?_⟩
      rcases (hend_exists e).choose_spec.2 with ⟨i, j, a', b', ha', hb', hij, _, hsym_eq, hpe⟩
      change (hend_exists e).choose = _ ∨ (hend_exists e).choose = _
      rw [hpe]
      rcases Sym2.eq_iff.mp hsym_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left
        exact Prod.ext (hcomp_mk a ha i ha').symm (hcomp_mk b hb j hb').symm
      · right
        exact Prod.ext (hcomp_mk b hb i ha').symm (hcomp_mk a ha j hb').symm
  -- Therefore `GQ` is connected on `VQ`!
  have hreach_GQ : ∀ u v, RelReachable R F u v → ∀ (hu : u ∈ F) (hv : v ∈ F),
      GQ.Reachable Finset.univ (compOf u hu) (compOf v hv) := by
    intro u v hpath
    induction hpath with
    | refl => intro hu hv; exact GQ.reachable_refl _ _
    | @tail b c _ hbc ih =>
      intro hu hcF
      have hbF : b ∈ F := hbc.1
      rcases hstep_adj b c hbF hcF hbc.2.2 with heq | hadj
      · rw [← heq]; exact ih hu hbF
      · exact GQ.reachable_trans _ (ih hu hbF) (Relation.ReflTransGen.single hadj)
  have hGQ_conn : GQ.Connected Finset.univ := by
    intro v₁ v₂
    rcases v₁ with ⟨i₁, q₁⟩
    rcases v₂ with ⟨i₂, q₂⟩
    induction q₁ using Quotient.ind with
    | _ x₁ =>
      induction q₂ using Quotient.ind with
      | _ x₂ =>
        have hx₁F : x₁.1 ∈ F := by rw [hpart, Finset.mem_biUnion]; exact ⟨i₁, Finset.mem_univ _, x₁.2⟩
        have hx₂F : x₂.1 ∈ F := by rw [hpart, Finset.mem_biUnion]; exact ⟨i₂, Finset.mem_univ _, x₂.2⟩
        rw [← hcomp_mk x₁.1 hx₁F i₁ x₁.2, ← hcomp_mk x₂.1 hx₂F i₂ x₂.2]
        exact hreach_GQ x₁.1 x₂.1 (hconn x₁.1 hx₁F x₂.1 hx₂F) hx₁F hx₂F
  -- Now apply `FinGraph.numComponents_add_card_ge` to `GQ`!
  by_cases hk : k = 0
  · subst hk; simp
  · have : Nonempty VQ := by
      let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
      obtain ⟨x, hx⟩ := hnonempty i0
      exact ⟨⟨i0, Quotient.mk _ ⟨x, hx⟩⟩⟩
    have hnc : GQ.numComponents Finset.univ = 1 :=
      (GQ.connected_iff_numComponents_eq_one Finset.univ).mp hGQ_conn
    have hge := GQ.numComponents_add_card_ge Finset.univ
    rw [hnc, Finset.card_univ, Fintype.card_coe] at hge
    have hcardVQ : Fintype.card VQ = ∑ i : Fin k, relCompCount hsym (C i) := by
      rw [Fintype.card_sigma]
      rfl
    have hle : EAct.card ≤ bridges.card := Finset.card_filter_le bridges isActive
    omega

/-- In a 2-piece partition `F = C₀ ∪ C₁` with `relCompCount C₀ = 2`, `relCompCount C₁ = 2`,
and `bridges.card ≤ 3`, EVERY bridge in `bridges` is active (in particular, if `bridges`
consists of 3 pairs `(a_t, b_t) ∈ C₀ × C₁`, then all 3 are `R`-related AND the 3 endpoints
`b_0, b_1, b_2` in `C₁` cannot all lie in the same connected component of `C₁`!). -/
theorem two_partition_bridges_all_active {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a)
    (C₀ C₁ : Finset α)
    (hdisj : Disjoint C₀ C₁)
    (hconn : RelConnected R (C₀ ∪ C₁))
    (a b : Fin 3 → α)
    (ha : ∀ t, a t ∈ C₀) (hb : ∀ t, b t ∈ C₁)
    (hbridges : ∀ x ∈ C₀, ∀ y ∈ C₁, R x y → ∃ t : Fin 3, x = a t ∧ y = b t)
    (hc0 : relCompCount hsym C₀ = 2) (hc1 : relCompCount hsym C₁ = 2) :
    (∀ t : Fin 3, R (a t) (b t)) ∧
    ¬ (∀ t₁ t₂ : Fin 3, RelReachable R C₁ (b t₁) (b t₂)) := by
  classical
  have hne0 : C₀.Nonempty := ⟨a 0, ha 0⟩
  have hne1 : C₁.Nonempty := ⟨b 0, hb 0⟩
  let C : Fin 2 → Finset α := fun i => if i = 0 then C₀ else C₁
  have hpart : C₀ ∪ C₁ = Finset.univ.biUnion C := by
    ext x; simp [C, Fin.exists_fin_two]
  have hdisjC : ∀ i j : Fin 2, i ≠ j → Disjoint (C i) (C j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hij
  have hneC : ∀ i : Fin 2, (C i).Nonempty := by
    intro i; fin_cases i <;> simp [C, hne0, hne1]
  -- Part 1: Every `t : Fin 3` must have `R (a t) (b t)`, otherwise the remaining `≤ 2` bridges
  -- would yield `relCompCount C₀ + relCompCount C₁ ≤ 2 + 1 = 3`, contradicting `2 + 2 = 4`!
  have hallR : ∀ t : Fin 3, R (a t) (b t) := by
    intro t
    by_contra hnot
    let B : Finset (Sym2 α) := (Finset.univ.erase t).image fun s => s(a s, b s)
    have hBcard : B.card ≤ 2 := by
      calc B.card ≤ (Finset.univ.erase t).card := Finset.card_image_le
        _ = 2 := by simp
    have hle := partition_sum_components_le hsym (C₀ ∪ C₁) C hpart hdisjC hneC hconn B (by
      intro i j hij x hx y hy hxy
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp only [C, Fin.zero_eta, ↓reduceIte, Fin.mk_one, Fin.one_eq_zero_iff,
          Nat.reduceEqDiff] at hx hy
        obtain ⟨s, rfl, rfl⟩ := hbridges x hx y hy hxy
        have hst : s ≠ t := fun h => hnot (h ▸ hxy)
        exact Finset.mem_image.mpr ⟨s, Finset.mem_erase.mpr ⟨hst, Finset.mem_univ s⟩, rfl⟩
      · simp only [C, Fin.zero_eta, ↓reduceIte, Fin.mk_one, Fin.one_eq_zero_iff,
          Nat.reduceEqDiff] at hx hy
        obtain ⟨s, rfl, rfl⟩ := hbridges y hy x hx (hsym _ _ hxy)
        have hst : s ≠ t := fun h => hnot (h ▸ hsym _ _ hxy)
        exact Finset.mem_image.mpr ⟨s, Finset.mem_erase.mpr ⟨hst, Finset.mem_univ s⟩, Sym2.eq_swap⟩
      · exact absurd rfl hij)
    rw [Fin.sum_univ_two] at hle
    simp only [C, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at hle
    omega
  refine ⟨hallR, ?_⟩
  -- Part 2: `b 0, b 1, b 2` cannot all be in the same connected component of `C₁`,
  -- because `C₁` has 2 components, so some `y ∈ C₁` is unreachable in `C₁` from `b 0`;
  -- yet `y` is reachable in `C₀ ∪ C₁` from `b 0`, so any path from `y` to `b 0` must exit `C₁`
  -- through some `b t`, making `y` reachable in `C₁` from `b t` and hence from `b 0`!
  intro hsame
  have hex : ∃ y ∈ C₁, ¬ RelReachable R C₁ (b 0) y := by
    by_contra hall
    push Not at hall
    have hconn1 : RelConnected R C₁ := fun u hu v hv =>
      Relation.ReflTransGen.trans (relReachable_symm hsym (hall u hu)) (hall v hv)
    have h1 := (relConnected_iff_relCompCount_eq_one hsym hne1).mp hconn1
    omega
  obtain ⟨y, hyC₁, hyunreach⟩ := hex
  -- Take a path in `C₀ ∪ C₁` from `y` to `a 0` (which is in `C₀`, hence outside `C₁`!).
  have hreach : RelReachable R (C₀ ∪ C₁) y (a 0) :=
    hconn y (Finset.mem_union_right C₀ hyC₁) (a 0) (Finset.mem_union_left C₁ (ha 0))
  -- Along any path starting in `C₁` and ending in `C₀`, there is a first step crossing `C₁ → C₀`,
  -- before which all vertices stay in `C₁`!
  have hfirst_exit : ∀ u v, u ∈ C₁ → v ∈ C₀ → RelReachable R (C₀ ∪ C₁) u v →
      ∃ t : Fin 3, RelReachable R C₁ u (b t) := by
    intro u v hu hv hpath
    induction hpath using Relation.ReflTransGen.head_induction_on with
    | refl => exact absurd hv (Finset.disjoint_right.mp hdisj hu)
    | @head p q hpq _ ih =>
      have hq : q ∈ C₀ ∪ C₁ := hpq.2.1
      rcases Finset.mem_union.mp hq with hq0 | hq1
      · obtain ⟨t, _, rfl⟩ := hbridges q hq0 p hu (hsym _ _ hpq.2.2)
        exact ⟨t, Relation.ReflTransGen.refl⟩
      · obtain ⟨t, hqt⟩ := ih hq1
        exact ⟨t, Relation.ReflTransGen.head ⟨hu, hq1, hpq.2.2⟩ hqt⟩
  obtain ⟨t, hyt⟩ := hfirst_exit y (a 0) hyC₁ (ha 0) hreach
  exact hyunreach (Relation.ReflTransGen.trans (hsame 0 t) (relReachable_symm hsym hyt))

end PartitionComponents

end Durer
