module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.Fintype.BigOperators

public section

/-!
# Component counting for edge unfoldings

The results in this file are finite graph theorems.  They do not assert the
existence of any polyhedron.  Geometric applications must supply the actual
face graph and the verified local obstruction data.
-/

namespace AntiDurer

open SimpleGraph
open scoped BigOperators

universe u v

/-- Forget the component label of an edge in a connected component. -/
private def componentEdge {V : Type u} (G : SimpleGraph V) :
    (Σ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet) → G.edgeSet :=
  fun e => e.1.toSimpleGraph_hom.mapEdgeSet e.2

private theorem componentEdge_injective {V : Type u} (G : SimpleGraph V) :
    Function.Injective (componentEdge G) := by
  rintro ⟨c, e⟩ ⟨d, f⟩ h
  have hval := congrArg Subtype.val h
  change Sym2.map (Subtype.val : c → V) e.val =
    Sym2.map (Subtype.val : d → V) f.val at hval
  let a : c := e.val.out.1
  have ha : a.val ∈ Sym2.map (Subtype.val : c → V) e.val :=
    Sym2.mem_map.mpr ⟨a, Sym2.out_fst_mem e.val, rfl⟩
  rw [hval] at ha
  obtain ⟨b, _, hba⟩ := Sym2.mem_map.mp ha
  have hcd : c = d :=
    ConnectedComponent.eq_of_common_vertex a.property (hba ▸ b.property)
  subst d
  change c.toSimpleGraph_hom.mapEdgeSet e = c.toSimpleGraph_hom.mapEdgeSet f at h
  have hef : e = f :=
    SimpleGraph.Hom.mapEdgeSet.injective _ Subtype.val_injective h
  subst f
  rfl

/-- A finite graph has at most as many vertices as edges plus connected
components.  This includes the empty graph. -/
theorem card_vertices_le_edges_add_components {V : Type u} [Finite V]
    (G : SimpleGraph V) :
    Nat.card V ≤ Nat.card G.edgeSet + Nat.card G.ConnectedComponent := by
  classical
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hv : Nat.card V = ∑ c : G.ConnectedComponent, Nat.card c := by
    calc
      Nat.card V = Nat.card (Σ c : G.ConnectedComponent,
          {x : V // G.connectedComponentMk x = c}) :=
        (Nat.card_congr (Equiv.sigmaFiberEquiv G.connectedComponentMk)).symm
      _ = ∑ c : G.ConnectedComponent, Nat.card c := by
        rw [Nat.card_sigma]
        rfl
  have he : (∑ c : G.ConnectedComponent, Nat.card c.toSimpleGraph.edgeSet) ≤
      Nat.card G.edgeSet := by
    rw [← Nat.card_sigma]
    exact Nat.card_le_card_of_injective (componentEdge G) (componentEdge_injective G)
  calc
    Nat.card V = ∑ c : G.ConnectedComponent, Nat.card c := hv
    _ ≤ ∑ c : G.ConnectedComponent, (Nat.card c.toSimpleGraph.edgeSet + 1) :=
      Finset.sum_le_sum fun c _ => c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    _ = (∑ c : G.ConnectedComponent, Nat.card c.toSimpleGraph.edgeSet) +
        Nat.card G.ConnectedComponent := by simp [Finset.sum_add_distrib, Nat.card_eq_fintype_card]
    _ ≤ Nat.card G.edgeSet + Nat.card G.ConnectedComponent := Nat.add_le_add_right he _

/-- Quantitative form used after contracting every internal component of
every cell: at least `2 * cells` vertices and at most `crossings` connecting
edges force at least `2 * cells - crossings` sheets. -/
theorem components_lower_bound {V : Type u} [Finite V] (G : SimpleGraph V)
    (cells crossings : ℕ) (hvertices : 2 * cells ≤ Nat.card V)
    (hedges : Nat.card G.edgeSet ≤ crossings) :
    2 * cells - crossings ≤ Nat.card G.ConnectedComponent := by
  have := card_vertices_le_edges_add_components G
  omega

/-- Ten disconnected cells per block and at most nineteen intercell or
boundary connectors per block force at least one sheet per block. -/
theorem ten_cells_nineteen_edges {V : Type u} [Finite V] (G : SimpleGraph V)
    (blocks : ℕ) (hvertices : 20 * blocks ≤ Nat.card V)
    (hedges : Nat.card G.edgeSet ≤ 19 * blocks) :
    blocks ≤ Nat.card G.ConnectedComponent := by
  have := card_vertices_le_edges_add_components G
  omega

/-- Deleting `r` edges can increase the number of connected components by
at most `r`.  The proof contracts the connected components of `H`. -/
theorem components_le_deleted_edges_add_components {V : Type u} [Finite V]
    (G H : SimpleGraph V) (_hsub : H ≤ G) :
    Nat.card H.ConnectedComponent ≤
      Nat.card (G.edgeSet \ H.edgeSet : Set (Sym2 V)) + Nat.card G.ConnectedComponent := by
  classical
  let rel : H.ConnectedComponent → H.ConnectedComponent → Prop := fun c d =>
    ∃ x y : V, H.connectedComponentMk x = c ∧ H.connectedComponentMk y = d ∧ G.Adj x y
  have rel_symm : ∀ c d, rel c d → rel d c := by
    rintro c d ⟨x, y, hx, hy, hxy⟩
    exact ⟨y, x, hy, hx, hxy.symm⟩
  let Q : SimpleGraph H.ConnectedComponent := SimpleGraph.fromRel rel
  have adj_iff : ∀ c d, Q.Adj c d ↔ c ≠ d ∧ rel c d := by
    intro c d
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨hne, h | h⟩
      · exact ⟨hne, h⟩
      · exact ⟨hne, rel_symm _ _ h⟩
    · rintro ⟨hne, h⟩
      exact ⟨hne, Or.inl h⟩
  have reach : ∀ x y : V, G.Reachable x y →
      Q.Reachable (H.connectedComponentMk x) (H.connectedComponentMk y) := by
    intro x y h
    rcases h with ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons a b c hab p ih =>
      have hab' : Q.Reachable (H.connectedComponentMk a) (H.connectedComponentMk b) := by
        by_cases heq : H.connectedComponentMk a = H.connectedComponentMk b
        · rw [heq]
        · exact SimpleGraph.Adj.reachable ((adj_iff _ _).mpr ⟨heq, a, b, rfl, rfl, hab⟩)
      exact hab'.trans ih
  let compMap : G.ConnectedComponent → Q.ConnectedComponent :=
    Quot.lift (fun x => Q.connectedComponentMk (H.connectedComponentMk x))
      (fun x y h => ConnectedComponent.sound (reach x y h))
  have compMap_surjective : Function.Surjective compMap := by
    intro c
    obtain ⟨d, rfl⟩ := c.exists_rep
    obtain ⟨x, rfl⟩ := d.exists_rep
    exact ⟨G.connectedComponentMk x, rfl⟩
  have hcomponents : Nat.card Q.ConnectedComponent ≤ Nat.card G.ConnectedComponent :=
    Nat.card_le_card_of_surjective compMap compMap_surjective
  let E : Set (Sym2 V) := G.edgeSet \ H.edgeSet
  let edgeMap : E → Sym2 H.ConnectedComponent := fun e => Sym2.map H.connectedComponentMk e.val
  have cover : ∀ e ∈ Q.edgeSet, ∃ f : E, edgeMap f = e := by
    intro e he
    induction e using Sym2.ind with
    | h c d =>
      rw [SimpleGraph.mem_edgeSet, adj_iff] at he
      obtain ⟨hne, x, y, rfl, rfl, hxy⟩ := he
      have hnot : s(x, y) ∉ H.edgeSet := by
        intro hh
        exact hne (ConnectedComponent.connectedComponentMk_eq_of_adj (H.mem_edgeSet.mp hh))
      exact ⟨⟨s(x, y), G.mem_edgeSet.mpr hxy, hnot⟩, rfl⟩
  have hedges : Nat.card Q.edgeSet ≤ Nat.card E := by
    let f : {e : E // edgeMap e ∈ Q.edgeSet} → Q.edgeSet := fun e => ⟨edgeMap e.val, e.property⟩
    have hf : Function.Surjective f := by
      rintro ⟨e, he⟩
      obtain ⟨e', he'⟩ := cover e he
      exact ⟨⟨e', he' ▸ he⟩, Subtype.ext he'⟩
    exact (Nat.card_le_card_of_surjective f hf).trans (Finite.card_subtype_le _)
  have hbound := card_vertices_le_edges_add_components Q
  exact hbound.trans (Nat.add_le_add hedges hcomponents)

/-- A convenient numerical specialization for a face graph `G` and its
subgraph `H` containing only hinges internal to the chosen cells. -/
theorem sheet_bound_of_internal_components {V : Type u} [Finite V]
    (G H : SimpleGraph V) (hsub : H ≤ G) (blocks : ℕ)
    (hinternal : 20 * blocks ≤ Nat.card H.ConnectedComponent)
    (hcross : Nat.card (G.edgeSet \ H.edgeSet : Set (Sym2 V)) ≤ 19 * blocks) :
    blocks ≤ Nat.card G.ConnectedComponent := by
  have := components_le_deleted_edges_add_components G H hsub
  omega

/-- If the label of a vertex is constant along edges, it is constant along
every walk.  The label type is arbitrary. -/
theorem label_eq_of_reachable {V : Type u} {L : Type v} (H : SimpleGraph V)
    (label : V → L) (hedge : ∀ x y, H.Adj x y → label x = label y)
    {x y : V} (hreach : H.Reachable x y) : label x = label y := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hedge _ _ h).trans ih

/-- Two vertices in distinct internal components of each cell contribute
two distinct components.  Labels prevent components of different cells
from being counted twice. -/
theorem two_components_per_cell {V : Type u} [Finite V] {I : Type v} [Finite I]
    (H : SimpleGraph V) (label : V → Option I)
    (hedge : ∀ x y, H.Adj x y → label x = label y)
    (a b : I → V) (ha : ∀ i, label (a i) = some i)
    (hb : ∀ i, label (b i) = some i)
    (hsplit : ∀ i, ¬H.Reachable (a i) (b i)) :
    2 * Nat.card I ≤ Nat.card H.ConnectedComponent := by
  classical
  let vertex : I × Bool → V := fun x => if x.2 then b x.1 else a x.1
  have hlabel : ∀ x, label (vertex x) = some x.1 := by
    rintro ⟨i, bit⟩
    cases bit <;> simp [vertex, ha, hb]
  let component : I × Bool → H.ConnectedComponent :=
    fun x => H.connectedComponentMk (vertex x)
  have hinj : Function.Injective component := by
    rintro ⟨i, bit⟩ ⟨j, bit'⟩ heq
    have hr : H.Reachable (vertex (i, bit)) (vertex (j, bit')) :=
      ConnectedComponent.exact heq
    have hij : i = j := Option.some.inj <|
      (hlabel (i, bit)).symm.trans <|
        (label_eq_of_reachable H label hedge hr).trans (hlabel (j, bit'))
    subst j
    cases bit <;> cases bit'
    · rfl
    · exact False.elim (hsplit i (by simpa [vertex] using hr))
    · exact False.elim (hsplit i (by simpa [vertex] using hr.symm))
    · rfl
  have := Nat.card_le_card_of_injective component hinj
  simpa [Nat.card_prod, mul_comm] using this

/-- A connected sheet can meet only one connected component of the hinge
graph. Empty sheet labels are allowed. -/
theorem components_le_sheet_labels {V : Type u} [Finite V] {S : Type v} [Finite S]
    (G : SimpleGraph V) (sheet : V → S)
    (hconnected : ∀ x y, sheet x = sheet y → G.Reachable x y) :
    Nat.card G.ConnectedComponent ≤ Nat.card S := by
  classical
  let label : G.ConnectedComponent → S := fun c => sheet c.out
  apply Nat.card_le_card_of_injective label
  intro c d h
  have hre : G.Reachable c.out d.out := hconnected c.out d.out h
  have heq := ConnectedComponent.sound hre
  exact (Quot.out_eq c).symm.trans (heq.trans (Quot.out_eq d))

/-- The finite-graph conclusion needed for a partition into connected
non-overlapping sheets.  Non-overlap is used in geometric applications to
establish the internal component lower bound. -/
theorem sheet_labels_lower_bound {V : Type u} [Finite V] {S : Type v} [Finite S]
    (G H : SimpleGraph V) (hsub : H ≤ G) (blocks : ℕ)
    (hinternal : 20 * blocks ≤ Nat.card H.ConnectedComponent)
    (hcross : Nat.card (G.edgeSet \ H.edgeSet : Set (Sym2 V)) ≤ 19 * blocks)
    (sheet : V → S) (hconnected : ∀ x y, sheet x = sheet y → G.Reachable x y) :
    blocks ≤ Nat.card S :=
  (sheet_bound_of_internal_components G H hsub blocks hinternal hcross).trans
    (components_le_sheet_labels G sheet hconnected)

/-- A family of genuine witnesses with unbounded lower bounds implies the
strictly quantified form of the anti-Dürer assertion. -/
theorem unbounded_of_witness_family {P : Type u} (K : P → ℕ)
    (witness : ℕ → P) (hlower : ∀ n, n ≤ K (witness n)) :
    ∀ N : ℕ, ∃ p : P, N < K p := by
  intro N
  exact ⟨witness (N + 1), Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (hlower (N + 1))⟩

end AntiDurer
