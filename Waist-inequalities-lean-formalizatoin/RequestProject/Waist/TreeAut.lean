module

public import RequestProject.Waist.Partitions

/-!
# The automorphism group of the rooted binary tree `T_i` (Section 2.5)

Vertices of the rooted binary tree `T_i` of depth `i` are the lists of booleans of length
`≤ i` (the path from the root); `v` is a child of `u` when `v = u ++ [b]`.  An automorphism is a
permutation of the vertices preserving the child relation.

We prove `|Aut(T_i)| = 2^(2^i - 1)`, as stated in the paper after the wreath product lemma:
an automorphism is determined by its *portrait*, i.e. by the choice, at each of the `2^i - 1`
internal nodes, of whether the two children are swapped.
-/

@[expose] public section

noncomputable section

namespace Waist

open Set

/-- The action on paths of the tree automorphism with portrait `a`: the `j`-th edge of the path
`l` is flipped iff `a` says so at the node `l.take j`. -/
def portraitAct (a : List Bool → Bool) (l : List Bool) : List Bool :=
  l.mapIdx fun j b => xor b (a (l.take j))

@[simp] theorem portraitAct_length (a : List Bool → Bool) (l : List Bool) :
    (portraitAct a l).length = l.length := by
  simp [portraitAct]

@[simp] theorem portraitAct_nil (a : List Bool → Bool) : portraitAct a [] = [] := rfl

theorem portraitAct_append_singleton (a : List Bool → Bool) (l : List Bool) (c : Bool) :
    portraitAct a (l ++ [c]) = portraitAct a l ++ [xor c (a l)] := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [portraitAct, List.getElem_mapIdx]
    rcases lt_or_ge j l.length with hj | hj
    · rw [List.getElem_append_left (by simpa using hj)]
      simp [List.take_append_of_le_length hj.le]
      rw [List.getElem_append_left (by simpa using hj), List.getElem_mapIdx]
    · have hj' : j = l.length := by simp at h1; omega
      subst hj'
      rw [List.getElem_append_right (by simp)]
      simp

theorem portraitAct_congr {a a' : List Bool → Bool} {l : List Bool}
    (h : ∀ u : List Bool, u.length < l.length → a u = a' u) :
    portraitAct a l = portraitAct a' l := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [portraitAct, List.getElem_mapIdx]
  rw [h (l.take j) (by simp at h1 ⊢; omega)]

theorem portraitAct_injective (a : List Bool → Bool) :
    ∀ (m : ℕ) (l l' : List Bool), l.length = m → l'.length = m →
      portraitAct a l = portraitAct a l' → l = l' := by
  intro m
  induction m with
  | zero => intro l l' h h' _; rw [List.length_eq_zero_iff.1 h, List.length_eq_zero_iff.1 h']
  | succ m ih =>
    intro l l' h h' heq
    have hl : l ≠ [] := by rintro rfl; simp at h
    have hl' : l' ≠ [] := by rintro rfl; simp at h'
    rw [← List.dropLast_append_getLast hl, ← List.dropLast_append_getLast hl'] at heq ⊢
    rw [portraitAct_append_singleton, portraitAct_append_singleton] at heq
    have hlen : (portraitAct a l.dropLast).length = (portraitAct a l'.dropLast).length := by
      simp [h, h']
    obtain ⟨h1, h2⟩ := List.append_inj heq hlen
    have hu : l.dropLast = l'.dropLast :=
      ih _ _ (by simp [h]) (by simp [h']) h1
    rw [hu] at h2 ⊢
    simp only [List.cons.injEq, and_true] at h2
    rw [Bool.xor_left_inj] at h2
    rw [h2]

/-- The vertices of the rooted binary tree `T_i` of depth `i`. -/
abbrev TreeVert (i : ℕ) := {l : List Bool // l.length ≤ i}

instance (i : ℕ) : Finite (TreeVert i) := (List.finite_length_le Bool i).to_subtype

/-- `v` is a child of `u`. -/
def IsChild {i : ℕ} (u v : TreeVert i) : Prop := ∃ b : Bool, v.1 = u.1 ++ [b]

/-- The automorphism group `Aut(T_i)` of the rooted binary tree of depth `i`: permutations of the
vertices preserving the child relation. -/
def TreeAut (i : ℕ) : Subgroup (Equiv.Perm (TreeVert i)) where
  carrier := {σ | ∀ u v, IsChild u v ↔ IsChild (σ u) (σ v)}
  mul_mem' := by
    intro σ τ hσ hτ u v
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [hτ, hσ]
  one_mem' := by intro u v; simp
  inv_mem' := by
    intro σ hσ u v
    simp only [mem_setOf_eq] at hσ ⊢
    rw [hσ (σ⁻¹ u) (σ⁻¹ v)]
    simp

section Structure

variable {i : ℕ} {σ : Equiv.Perm (TreeVert i)} (hσ : σ ∈ TreeAut i)
include hσ

theorem TreeAut.isChild_iff (u v : TreeVert i) : IsChild u v ↔ IsChild (σ u) (σ v) := hσ u v

theorem TreeAut.map_root : (σ ⟨[], Nat.zero_le _⟩).1 = [] := by
  by_contra hne
  set v := σ ⟨[], Nat.zero_le _⟩
  have hv := v.2
  set u : TreeVert i := ⟨v.1.dropLast, by simp; omega⟩
  have hc : IsChild u v := ⟨v.1.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have hinv : σ⁻¹ ∈ TreeAut i := inv_mem hσ
  rw [TreeAut.isChild_iff hinv] at hc
  obtain ⟨b, hb⟩ := hc
  have : (σ⁻¹ v).1 = [] := by simp [v]
  rw [this] at hb
  simp at hb

theorem TreeAut.length_map : ∀ (m : ℕ) (v : TreeVert i), v.1.length = m →
    (σ v).1.length = m := by
  intro m
  induction m with
  | zero =>
    intro v hv
    have : v = ⟨[], Nat.zero_le _⟩ := Subtype.ext (List.length_eq_zero_iff.1 hv)
    rw [this, TreeAut.map_root hσ]; rfl
  | succ m ih =>
    intro v hv
    have hne : v.1 ≠ [] := by rintro h; rw [h] at hv; simp at hv
    set u : TreeVert i := ⟨v.1.dropLast, by simp; omega⟩
    have hc : IsChild u v := ⟨v.1.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    obtain ⟨b, hb⟩ := (TreeAut.isChild_iff hσ u v).1 hc
    rw [hb, List.length_append, ih u (by simp [u, hv])]
    simp

/-- The portrait of a tree automorphism: at the node `u`, whether the left child is sent to the
right child of the image. -/
def portrait (σ : Equiv.Perm (TreeVert i)) (u : List Bool) : Bool :=
  if h : u.length < i then ((σ ⟨u ++ [false], by simp; omega⟩).1.getLastD false) else false

omit hσ in
theorem portrait_def (σ : Equiv.Perm (TreeVert i)) (u : List Bool) (h : u.length < i) :
    portrait σ u = ((σ ⟨u ++ [false], by simp; omega⟩).1.getLastD false) := by
  simp [portrait, h]

theorem TreeAut.map_child (u : TreeVert i) (b : Bool) (h : u.1.length < i) :
    (σ ⟨u.1 ++ [b], by simp; omega⟩).1 = (σ u).1 ++ [xor b (portrait σ u.1)] := by
  have key : ∀ c : Bool, ∃ c', (σ ⟨u.1 ++ [c], by simp; omega⟩).1 = (σ u).1 ++ [c'] :=
    fun c => (TreeAut.isChild_iff hσ u ⟨u.1 ++ [c], by simp; omega⟩).1 ⟨c, rfl⟩
  obtain ⟨c₀, hc₀⟩ := key false
  obtain ⟨c₁, hc₁⟩ := key true
  have hp : portrait σ u.1 = c₀ := by rw [portrait_def σ u.1 h, hc₀]; simp
  have hne : c₀ ≠ c₁ := by
    intro heq
    have : σ ⟨u.1 ++ [false], by simp; omega⟩ = σ ⟨u.1 ++ [true], by simp; omega⟩ :=
      Subtype.ext (by rw [hc₀, hc₁, heq])
    have := congrArg Subtype.val (σ.injective this)
    simp at this
  cases b
  · rw [hc₀, hp]; simp
  · rw [hc₁, hp]
    cases c₀ <;> cases c₁ <;> simp_all

theorem TreeAut.eq_portraitAct : ∀ (m : ℕ) (v : TreeVert i), v.1.length = m →
    (σ v).1 = portraitAct (portrait σ) v.1 := by
  intro m
  induction m with
  | zero =>
    intro v hv
    have : v = ⟨[], Nat.zero_le _⟩ := Subtype.ext (List.length_eq_zero_iff.1 hv)
    rw [this, TreeAut.map_root hσ]; rfl
  | succ m ih =>
    intro v hv
    have hne : v.1 ≠ [] := by rintro h; rw [h] at hv; simp at hv
    set u : TreeVert i := ⟨v.1.dropLast, by simp; omega⟩
    have hvu : v = ⟨u.1 ++ [v.1.getLast hne], by simp [u]; omega⟩ :=
      Subtype.ext (List.dropLast_append_getLast hne).symm
    have hu : u.1.length < i := by simp [u]; omega
    rw [hvu, TreeAut.map_child hσ u _ hu, ih u (by simp [u, hv]), portraitAct_append_singleton]

end Structure

/-- The tree automorphism with a given portrait. -/
def ofPortrait (i : ℕ) (a : List Bool → Bool) : Equiv.Perm (TreeVert i) :=
  Equiv.ofBijective (fun v => ⟨portraitAct a v.1, by simpa using v.2⟩)
    (Finite.injective_iff_bijective.1 fun v w h => Subtype.ext
      (portraitAct_injective a _ v.1 w.1 rfl
        (by have := congrArg (fun x => x.1.length) h; simpa using this.symm)
        (congrArg Subtype.val h)))

theorem ofPortrait_apply (i : ℕ) (a : List Bool → Bool) (v : TreeVert i) :
    (ofPortrait i a v).1 = portraitAct a v.1 := rfl

theorem ofPortrait_mem (i : ℕ) (a : List Bool → Bool) : ofPortrait i a ∈ TreeAut i := by
  intro u v
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨xor b (a u.1), ?_⟩
    rw [ofPortrait_apply, ofPortrait_apply, hb, portraitAct_append_singleton]
  · rintro ⟨c, hc⟩
    rw [ofPortrait_apply, ofPortrait_apply] at hc
    have hne : v.1 ≠ [] := by
      rintro h; rw [h] at hc; simp at hc
    rw [← List.dropLast_append_getLast hne, portraitAct_append_singleton] at hc
    have hlen : (portraitAct a v.1.dropLast).length = (portraitAct a u.1).length := by
      have := congrArg List.length hc
      simp at this ⊢; omega
    obtain ⟨h1, -⟩ := List.append_inj hc hlen
    have := portraitAct_injective a _ _ _ rfl (by simpa using hlen.symm) h1
    exact ⟨v.1.getLast hne, by rw [← this, List.dropLast_append_getLast hne]⟩

/-- The internal nodes of `T_i`. -/
abbrev InternalNode (i : ℕ) := {l : List Bool // l.length < i}

/-- Restriction of a function on all nodes to the internal ones, and extension by `false`. -/
def extendPortrait {i : ℕ} (a : InternalNode i → Bool) (u : List Bool) : Bool :=
  if h : u.length < i then a ⟨u, h⟩ else false

/-- `Aut(T_i)` is in bijection with portraits, i.e. with maps from internal nodes to `Bool`. -/
def treeAutEquivPortrait (i : ℕ) : TreeAut i ≃ (InternalNode i → Bool) where
  toFun σ := fun u => portrait σ.1 u.1
  invFun a := ⟨ofPortrait i (extendPortrait a), ofPortrait_mem i _⟩
  left_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro v
    apply Subtype.ext
    rw [ofPortrait_apply, TreeAut.eq_portraitAct σ.2 _ v rfl]
    apply portraitAct_congr
    intro u hu
    simp [extendPortrait, show u.length < i by have := v.2; omega]
  right_inv a := by
    funext u
    simp only
    rw [portrait_def _ _ u.2]
    simp [ofPortrait_apply, portraitAct_append_singleton, extendPortrait, u.2]

theorem card_internalNode (i : ℕ) : Nat.card (InternalNode i) = 2 ^ i - 1 := by
  set S : Finset (List Bool) := (Finset.range i).biUnion leaves
  have hS : ∀ l : List Bool, l ∈ S ↔ l.length < i := by
    intro l
    simp only [S, Finset.mem_biUnion, Finset.mem_range, mem_leaves]
    exact ⟨fun ⟨m, hm, h⟩ => h ▸ hm, fun h => ⟨l.length, h, rfl⟩⟩
  have e : InternalNode i ≃ {l // l ∈ S} := Equiv.subtypeEquivRight fun l => (hS l).symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [Finset.card_biUnion]
  · simp only [card_leaves]
    rw [Nat.geomSum_eq le_rfl]
    simp
  · intro a _ b _ hab
    show Disjoint (leaves a) (leaves b)
    rw [Finset.disjoint_left]
    intro l ha hb
    exact hab ((mem_leaves.1 ha).symm.trans (mem_leaves.1 hb))

instance (i : ℕ) : Finite (InternalNode i) := (List.finite_length_lt Bool i).to_subtype

/-- **`|Aut(T_i)| = 2^(2^i - 1)`.** -/
theorem card_treeAut (i : ℕ) : Nat.card (TreeAut i) = 2 ^ (2 ^ i - 1) := by
  rw [Nat.card_congr (treeAutEquivPortrait i), Nat.card_fun, card_internalNode]
  simp

/-- Consequence of the wreath product decomposition `Aut(T_{i+1}) = Aut(T_i) ≀ ℤ₂`:
`|Aut(T_{i+1})| = 2^(2^i) · |Aut(T_i)|`. -/
theorem card_treeAut_succ (i : ℕ) :
    Nat.card (TreeAut (i + 1)) = 2 ^ (2 ^ i) * Nat.card (TreeAut i) := by
  rw [card_treeAut, card_treeAut, ← pow_add]
  congr 1
  have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  rw [pow_succ]
  omega

end Waist
