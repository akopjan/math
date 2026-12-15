module

public import FlatDurer.Analysis.Template
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

public section

/-!
# Analysis: the hinges of a rim forest connect the faces

For a rim-rooted forest `par`, two faces are *hinged* when they are the two faces of an interior
edge that is not a parent edge.  The hinged faces connect all faces, by paths of at most 136 steps.
Also the facts about ancestors (`ancB`) used by the subtree identity.
-/

namespace FlatDurer
namespace Analysis

/-- `f` and `g` are the left and right faces of a non-parent interior edge. -/
@[expose] def HingeRel (par : ℕ → ℕ) (f g : ℕ × ℕ × ℕ) : Prop :=
  ∃ u v, tIntEdgeB u v = true ∧ ¬ IsParentEdge par u v ∧ f = leftFace u v ∧ g = leftFace v u

/-- The hinged faces connect all faces (parity argument). -/
theorem hinge_connected (par : ℕ → ℕ) (hpar : IsRimForest par) :
    ∀ f ∈ templateFaces, Relation.ReflTransGen (HingeRel par) face0 f := by
  classical
  set C : ℕ × ℕ × ℕ → Prop := fun f => Relation.ReflTransGen (HingeRel par) face0 f with hCdef
  -- across a non-parent interior edge, membership in `C` agrees
  have hnp : ∀ u v, tIntEdgeB u v = true → ¬ IsParentEdge par u v →
      (C (leftFace u v) ↔ C (leftFace v u)) := by
    intro u v huv hp
    have hvu : tIntEdgeB v u = true := by rw [tIntEdgeB_comm]; exact huv
    have hp' : ¬ IsParentEdge par v u := by
      intro h; apply hp; rcases h with h | h
      · exact Or.inr h
      · exact Or.inl h
    constructor
    · intro h; exact h.tail ⟨u, v, huv, hp, rfl, rfl⟩
    · intro h; exact h.tail ⟨v, u, hvu, hp', rfl, rfl⟩
  apply dual_closed C Relation.ReflTransGen.refl
  intro u v huv hCu
  by_contra hCv
  obtain ⟨ht, hht⟩ := hpar.2
  -- the separating parent edges, indexed by their child endpoint
  let S : Finset ℕ := (Finset.Ico 3 71).filter
    (fun x => (C (leftFace x (par x)) ↔ ¬ C (leftFace (par x) x)))
  have hS : S.Nonempty := by
    have hp : IsParentEdge par u v := by
      by_contra hp; exact hCv ((hnp u v huv hp).mp hCu)
    rcases hp with ⟨hu, hpu⟩ | ⟨hv, hpv⟩
    · refine ⟨u, ?_⟩
      simp only [S, Finset.mem_filter, Finset.mem_Ico, hpu]
      exact ⟨hu, by tauto⟩
    · refine ⟨v, ?_⟩
      simp only [S, Finset.mem_filter, Finset.mem_Ico, hpv]
      exact ⟨hv, by tauto⟩
  obtain ⟨x, hxS, hxmax⟩ := Finset.exists_max_image S ht hS
  simp only [S, Finset.mem_filter, Finset.mem_Ico] at hxS
  obtain ⟨hx, hsepx⟩ := hxS
  have hxi : tInterior x := hx
  -- at `x`, only the spoke to `par x` separates
  have hspoke : ∀ w ∈ nbrs x, ((C (leftFace x w) ↔ ¬ C (leftFace w x)) ↔ w = par x) := by
    intro w hw
    have hxw : tEdgeB x w = true := mem_nbrs.mp hw
    have hixw := tIntEdgeB_of_interior hx.1 hxw
    constructor
    · intro hsep
      by_contra hne
      have hp : IsParentEdge par x w := by
        by_contra hp; have := hnp x w hixw hp; tauto
      rcases hp with ⟨-, h⟩ | ⟨hwi, hpw⟩
      · exact hne h.symm
      · have hwS : w ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_Ico, hpw]
          exact ⟨hwi, by tauto⟩
        have h1 := hxmax w hwS
        have h2 := hht w hwi
        rw [hpw] at h2
        omega
    · rintro rfl; exact hsepx
  have hpx : par x ∈ nbrs x := mem_nbrs.mpr (hpar.1 x hxi).1
  -- parity
  let ind : ℕ × ℕ × ℕ → ZMod 2 := fun f => if C f then 1 else 0
  have hterm : ∀ w ∈ nbrs x, ind (leftFace x w) + ind (leftFace w x) =
      if w = par x then 1 else 0 := by
    intro w hw
    have key : ((if C (leftFace x w) then (1 : ZMod 2) else 0) +
        (if C (leftFace w x) then 1 else 0)) =
        if (C (leftFace x w) ↔ ¬ C (leftFace w x)) then 1 else 0 := by
      by_cases h1 : C (leftFace x w) <;> by_cases h2 : C (leftFace w x) <;> simp [h1, h2, show (1 : ZMod 2) + 1 = 0 from rfl]
    simp only [ind]; rw [key]; exact if_congr (hspoke w hw) rfl rfl
  have hL : ((nbrs x).map (fun w => ind (leftFace x w))).sum = ((facesAt x).map ind).sum := by
    have := ((fan_perm_left hx.1 hx.2).map ind).sum_eq
    rw [List.map_map] at this; exact this
  have hR : ((nbrs x).map (fun w => ind (leftFace w x))).sum = ((facesAt x).map ind).sum := by
    have := ((fan_perm_right hx.1 hx.2).map ind).sum_eq
    rw [List.map_map] at this; exact this
  have hsum : ((nbrs x).map (fun w => ind (leftFace x w) + ind (leftFace w x))).sum = 0 := by
    rw [List.sum_map_add, hL, hR]
    generalize ((facesAt x).map ind).sum = a
    revert a; decide
  have hsum' : ((nbrs x).map (fun w => ind (leftFace x w) + ind (leftFace w x))).sum =
      ((nbrs x).map (fun w => if w = par x then (1 : ZMod 2) else 0)).sum :=
    congrArg List.sum (List.map_congr_left hterm)
  rw [hsum', ← List.sum_toFinset _ (nbrs_nodup x), Finset.sum_ite_eq'] at hsum
  simp [hpx] at hsum

theorem hingeRel_symm {par : ℕ → ℕ} {f g : ℕ × ℕ × ℕ} (h : HingeRel par f g) :
    HingeRel par g f := by
  obtain ⟨u, v, huv, hp, rfl, rfl⟩ := h
  refine ⟨v, u, by rw [tIntEdgeB_comm]; exact huv, ?_, rfl, rfl⟩
  intro h; apply hp; rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem hingeRel_mem {par : ℕ → ℕ} {f g : ℕ × ℕ × ℕ} (h : HingeRel par f g) :
    f ∈ templateFaces ∧ g ∈ templateFaces := by
  obtain ⟨u, v, huv, -, rfl, rfl⟩ := h
  exact ⟨(edgeFacts_of_int huv).memL, (edgeFacts_of_int huv).memR⟩

/-- Short paths: a property propagated along hinges, one step per hinge, holds at every face
after 136 steps. -/
theorem hinge_bounded (par : ℕ → ℕ) (hpar : IsRimForest par) (P : ℕ × ℕ × ℕ → ℕ → Prop)
    (h0 : P face0 0)
    (hstep : ∀ f g n, f ∈ templateFaces → g ∈ templateFaces → HingeRel par f g → P f n →
      P g (n + 1))
    (hmono : ∀ f n m, n ≤ m → P f n → P f m) :
    ∀ f ∈ templateFaces, P f 136 := by
  classical
  let V := {f : ℕ × ℕ × ℕ // f ∈ templateFaces.toFinset}
  let G : SimpleGraph V := SimpleGraph.fromRel (fun a b : V => HingeRel par a.1 b.1)
  have hwalk : ∀ (a b : V) (p : G.Walk a b), ∀ n, P a.1 n → P b.1 (n + p.length) := by
    intro a b p
    induction p with
    | nil => intro n hn; simpa using hn
    | cons h p ih =>
      intro n hn
      rename_i a' c _
      have hr : HingeRel par a'.1 c.1 := by
        rcases h.2 with h | h
        · exact h
        · exact hingeRel_symm h
      have := ih (n + 1) (hstep _ _ n (List.mem_toFinset.mp a'.2) (List.mem_toFinset.mp c.2) hr hn)
      rw [SimpleGraph.Walk.length_cons]
      rwa [show n + (p.length + 1) = n + 1 + p.length by omega]
  have h0V : face0 ∈ templateFaces.toFinset := List.mem_toFinset.mpr face0_mem
  have hreach : ∀ f, Relation.ReflTransGen (HingeRel par) face0 f →
      ∀ hf : f ∈ templateFaces.toFinset, G.Reachable ⟨face0, h0V⟩ ⟨f, hf⟩ := by
    intro f h
    induction h with
    | refl => intro _; exact SimpleGraph.Reachable.refl _
    | tail _ hbc ih =>
      rename_i b c _
      intro hc
      have hb : b ∈ templateFaces.toFinset := List.mem_toFinset.mpr (hingeRel_mem hbc).1
      refine (ih hb).trans ?_
      by_cases hbc' : b = c
      · subst hbc'; exact SimpleGraph.Reachable.refl _
      · apply SimpleGraph.Adj.reachable
        refine ⟨fun h => hbc' (congrArg Subtype.val h), Or.inl hbc⟩
  intro f hf
  obtain ⟨p⟩ := hreach f (hinge_connected par hpar f hf) (List.mem_toFinset.mpr hf)
  have hlen := p.toPath.2.length_lt
  have hcard : Fintype.card V ≤ 137 := by
    rw [Fintype.card_coe]
    have := List.toFinset_card_le templateFaces
    have hl : templateFaces.length = 137 := by decide +kernel
    omega
  have := hwalk _ _ p.toPath.1 0 h0
  exact hmono _ _ _ (by omega) this

/-! ## Ancestors -/

theorem pstep_rim {par : ℕ → ℕ} {z : ℕ} (hz : z < 3) : pstep par z = z := by
  simp [pstep, hz]

theorem pstep_int {par : ℕ → ℕ} {z : ℕ} (hz : tInterior z) : pstep par z = par z := by
  have : ¬ z < 3 := by have := hz.1; omega
  simp [pstep, this]

/-- Along a chain of `pstep` ending at an interior vertex, every vertex is interior. -/
theorem chain_interior (par : ℕ → ℕ) (hpar : IsRimForest par) {y x n : ℕ} (hy : tInterior y)
    (hx : tInterior x) (h : (pstep par)^[n] y = x) : ∀ k ≤ n, tInterior ((pstep par)^[k] y) := by
  have hrim : ∀ k, (pstep par)^[k] y < 3 → ∀ j, (pstep par)^[j + k] y < 3 := by
    intro k hk j
    induction j with
    | zero => simpa using hk
    | succ j ih =>
      rw [show j + 1 + k = (j + k) + 1 by omega, Function.iterate_succ_apply', pstep_rim ih]
      exact ih
  have hge : ∀ k ≤ n, 3 ≤ (pstep par)^[k] y := by
    intro k hk
    by_contra hlt
    have := hrim k (by omega) (n - k)
    rw [show n - k + k = n by omega, h] at this
    have := hx.1; omega
  intro k hk
  induction k with
  | zero => exact hy
  | succ k ih =>
    have hi := ih (by omega)
    refine ⟨hge _ hk, ?_⟩
    rw [Function.iterate_succ_apply', pstep_int hi]
    exact (hpar.1 _ hi).2

/-- Chains of `pstep` between interior vertices have fewer than 68 steps. -/
theorem chain_short (par : ℕ → ℕ) (hpar : IsRimForest par) {y x n : ℕ} (hy : tInterior y)
    (hx : tInterior x) (h : (pstep par)^[n] y = x) : n < 68 := by
  obtain ⟨ht, hht⟩ := hpar.2
  have hint := chain_interior par hpar hy hx h
  have hdec : ∀ k j, k + j + 1 ≤ n →
      ht ((pstep par)^[k + j + 1] y) < ht ((pstep par)^[k] y) := by
    intro k j
    induction j with
    | zero =>
      intro hk
      have hi := hint k (by omega)
      rw [Function.iterate_succ_apply', pstep_int hi]
      exact hht _ hi
    | succ j ih =>
      intro hk
      have hi := hint (k + j + 1) (by omega)
      rw [show k + (j + 1) + 1 = (k + j + 1) + 1 by omega, Function.iterate_succ_apply', pstep_int hi]
      exact lt_trans (hht _ hi) (ih (by omega))
  have hinj : Set.InjOn (fun k => (pstep par)^[k] y) (Finset.range (n + 1) : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := hdec a (b - a - 1) (by omega)
      rw [show a + (b - a - 1) + 1 = b by omega] at this
      simp only at hab; rw [hab] at this; exact lt_irrefl _ this
    · have := hdec b (a - b - 1) (by omega)
      rw [show b + (a - b - 1) + 1 = a by omega] at this
      simp only at hab; rw [hab] at this; exact lt_irrefl _ this
  have hmaps : ∀ k ∈ Finset.range (n + 1), (pstep par)^[k] y ∈ Finset.Ico 3 71 := by
    intro k hk
    simp only [Finset.mem_range] at hk
    have := hint k (by omega)
    simp only [Finset.mem_Ico]; exact this
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  simp at this
  omega

theorem ancB_self (par : ℕ → ℕ) (x : ℕ) : ancB par x x = true := by
  simp only [ancB, List.any_eq_true, List.mem_range, beq_iff_eq]
  exact ⟨0, by norm_num, rfl⟩

/-- A rim vertex has only itself as ancestor. -/
theorem ancB_rim (par : ℕ → ℕ) {x w : ℕ} (hw : w < 3) (h : ancB par x w = true) : x = w := by
  simp only [ancB, List.any_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨n, -, hn⟩ := h
  have key : ∀ k, (pstep par)^[k] w = w := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, pstep_rim hw]
  rw [key] at hn
  exact hn.symm

/-- An ancestor of `z ≠ x` is an ancestor of the parent of `z`. -/
theorem ancB_parent (par : ℕ → ℕ) {x z : ℕ} (hz : tInterior z) (hxz : z ≠ x)
    (h : ancB par x z = true) : ancB par x (par z) = true := by
  simp only [ancB, List.any_eq_true, List.mem_range, beq_iff_eq] at h ⊢
  obtain ⟨n, hn, hx⟩ := h
  rcases n with _ | n
  · exact absurd hx hxz
  · refine ⟨n, by omega, ?_⟩
    rw [Function.iterate_succ_apply, pstep_int hz] at hx
    exact hx

/-- An ancestor of the parent of an interior vertex `w` is an ancestor of `w` (ancestor chains of a
rim forest have fewer than 72 steps). -/
theorem ancB_child (par : ℕ → ℕ) (hpar : IsRimForest par) {x w : ℕ} (hx : tInterior x)
    (hw : tInterior w) (h : ancB par x (par w) = true) : ancB par x w = true := by
  simp only [ancB, List.any_eq_true, List.mem_range, beq_iff_eq] at h ⊢
  obtain ⟨n, -, hn⟩ := h
  have hx' : (pstep par)^[n + 1] w = x := by
    rw [Function.iterate_succ_apply, pstep_int hw]
    exact hn
  exact ⟨n + 1, by have := chain_short par hpar hw hx hx'; omega, hx'⟩

end Analysis
end FlatDurer
