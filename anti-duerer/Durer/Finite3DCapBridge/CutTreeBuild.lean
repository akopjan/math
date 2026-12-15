module

public import Durer.Defs
public import Durer.Forest
public import Durer.Finite3DOverlap

import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section

/-!
# Cap Fan Data, Direct Cut-Subtree Rotation-Product Identity, and Right-Bank Dual Trails

Connects `Durer.CapComplex.cap_rimForest_of_isConnected` (`Durer/Forest.lean`) with
`Durer.Finite3D` (`Durer/Finite3DOverlap.lean`):

1. `CapFanData C`: cyclic CW neighbor fans `cwFan` and directed-edge face lookup `dirEdgeFace`,
   verified purely in the kernel by `checkCapFanData`.
2. Forest depth & ancestry lemmas for `CapComplex.IsRimForest`.
3. Direct Rotation-Product Identity (`cap_cut_rotation_product`) AND Spoke-Prefix / Face-Jump
   Identity (`cap_spoke_prefix_rot`, `cap_face_jump_rot`) proved directly by structural fuel
   induction on `(C, FD, par, T*)` (avoiding private `CutTree.Valid` internals!).
4. Right-bank dual trail existence (`exists_rightBank_trail`) for Zero-Winding Local Holonomy.
5. `hinge_state_step_propagate` for `ext_edge` uncut hinge-chain certificates.
-/

namespace Durer.Finite3DCapBridge

open Durer.Finite3D

/-! ## 1. Cyclic Fan Utilities & `CapFanData` -/

/-- Check if combinatorial face `f` is a cyclic permutation of `(a, b, c)`. -/
@[expose] def isCyclicTriple {n : ℕ} (f : Fin n × Fin n × Fin n) (a b c : Fin n) : Bool :=
  (f.1 == a && f.2.1 == b && f.2.2 == c) ||
  (f.1 == b && f.2.1 == c && f.2.2 == a) ||
  (f.1 == c && f.2.1 == a && f.2.2 == b)

lemma face3_eq_of_isCyclicTriple {n : ℕ} (pts : Fin n → E3)
    {f : Fin n × Fin n × Fin n} {a b c : Fin n}
    (h : isCyclicTriple f a b c = true) :
    ({pts f.1, pts f.2.1, pts f.2.2} : Finset E3) = CutTree.face3 pts a b c := by
  unfold isCyclicTriple at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  unfold CutTree.face3
  rcases h with (⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩
  · rfl
  · ext x; simp [or_left_comm, or_comm]
  · ext x; simp [or_left_comm, or_comm]

lemma memFace_of_isCyclicTriple {n : ℕ} {f : Fin n × Fin n × Fin n} {a b c x : Fin n}
    (h : isCyclicTriple f a b c = true) (hx : x = a ∨ x = b ∨ x = c) :
    memFace x f := by
  unfold isCyclicTriple at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  unfold memFace
  rcases h with (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩ <;> rw [h1, h2, h3] <;> tauto

/-- Consecutive pairs of a list starting at `prev` and wrapping back to `first`. -/
@[expose] def cyclicPairsGo {α : Type*} (first : α) : α → List α → List (α × α)
  | prev, [] => [(prev, first)]
  | prev, x :: xs => (prev, x) :: cyclicPairsGo first x xs

/-- All consecutive cyclic pairs of a list (empty if list is empty). -/
@[expose] def cyclicPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | x :: xs => cyclicPairsGo x x xs

private lemma cyclicPairsGo_append_singleton {α : Type*} (first : α) :
    ∀ (l : List α) (prev last : α),
      cyclicPairsGo first prev (l ++ [last]) =
        match l with
        | [] => [(prev, last), (last, first)]
        | _ => cyclicPairsGo last prev l ++ [(last, first)]
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | a :: b :: t, prev, last => by
    have ih := cyclicPairsGo_append_singleton first (b :: t) a last
    simpa [cyclicPairsGo] using ih

lemma cyclicPairs_rotate_one {α : Type*} (x : α) (xs : List α) :
    (cyclicPairs (xs ++ [x])).Perm (cyclicPairs (x :: xs)) := by
  cases xs with
  | nil => simp [cyclicPairs, cyclicPairsGo]
  | cons y ys =>
    simp only [List.cons_append, cyclicPairs]
    rw [cyclicPairsGo_append_singleton y ys y x]
    cases ys with
    | nil =>
      simp only [cyclicPairsGo]
      exact List.Perm.swap (x, y) (y, x) []
    | cons z zs =>
      change (cyclicPairsGo x y (z :: zs) ++ [(x, y)]).Perm ((x, y) :: cyclicPairsGo x y (z :: zs))
      exact List.perm_append_singleton (x, y) _

lemma cyclicPairs_rotate {α : Type*} (l₁ l₂ : List α) :
    (cyclicPairs (l₂ ++ l₁)).Perm (cyclicPairs (l₁ ++ l₂)) := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons x xs ih =>
    have h1 : (cyclicPairs ((l₂ ++ [x]) ++ xs)).Perm (cyclicPairs (xs ++ (l₂ ++ [x]))) :=
      ih (l₂ ++ [x])
    have h2 : (cyclicPairs ((xs ++ l₂) ++ [x])).Perm (cyclicPairs (x :: (xs ++ l₂))) :=
      cyclicPairs_rotate_one x (xs ++ l₂)
    have h1' : (cyclicPairs (l₂ ++ x :: xs)).Perm (cyclicPairs ((xs ++ l₂) ++ [x])) := by
      simpa [List.append_assoc] using h1
    exact h1'.trans (by simpa [List.append_assoc] using h2)

lemma mem_of_mem_cyclicPairs {α : Type*} :
    ∀ (l : List α) (a b : α), (a, b) ∈ cyclicPairs l → a ∈ l ∧ b ∈ l
  | [], _, _, h => by cases h
  | x :: xs, a, b, h => by
    have hgo : ∀ (t : List α) (pr : α), pr ∈ x :: xs → (∀ y ∈ t, y ∈ x :: xs) →
        (a, b) ∈ cyclicPairsGo x pr t → a ∈ x :: xs ∧ b ∈ x :: xs := by
      intro t; induction t with
      | nil =>
        intro pr hpr _ hmem
        simp only [cyclicPairsGo, List.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        exact ⟨hpr, List.mem_cons_self ..⟩
      | cons y ys ihy =>
        intro pr hpr hsub hmem
        simp only [cyclicPairsGo, List.mem_cons, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h1, h2⟩ | hmem'
        · exact ⟨h1 ▸ hpr, h2 ▸ hsub y (List.mem_cons_self ..)⟩
        · exact ihy y (hsub y (List.mem_cons_self ..))
            (fun z hz => hsub z (List.mem_cons_of_mem y hz)) hmem'
    exact hgo xs x (List.mem_cons_self ..) (fun y hy => List.mem_cons_of_mem x hy) h

lemma not_self_mem_cyclicPairs {α : Type*} (l : List α) (hlen : 2 ≤ l.length) (hnd : l.Nodup) (x : α) :
    (x, x) ∉ cyclicPairs l := by
  cases l with
  | nil => simp at hlen
  | cons y ys =>
    cases ys with
    | nil => simp at hlen
    | cons z zs =>
      have hgo : ∀ (t : List α) (pr : α), (y :: t).Nodup → pr ∉ t → (pr ≠ y ∨ t ≠ []) →
          (x, x) ∉ cyclicPairsGo y pr t := by
        intro t; induction t with
        | nil =>
          intro pr _ _ hne h
          simp only [cyclicPairsGo, List.mem_singleton, Prod.mk.injEq] at h
          rcases hne with hne | hne
          · exact hne (h.1.symm.trans h.2)
          · exact hne rfl
        | cons c cs ihc =>
          intro pr hnd' hpr _ h
          simp only [cyclicPairsGo, List.mem_cons, Prod.mk.injEq] at h
          rcases h with ⟨h1, h2⟩ | h'
          · exact hpr (by rw [← h1, h2]; exact List.mem_cons_self ..)
          · rcases List.nodup_cons.mp hnd' with ⟨hy_cs, hnd_cs⟩
            rcases List.nodup_cons.mp hnd_cs with ⟨hc_cs, hnd_cs'⟩
            have hy_ne_c : c ≠ y := fun he => hy_cs (he ▸ List.mem_cons_self ..)
            exact ihc c (List.nodup_cons.mpr ⟨fun hm => hy_cs (List.mem_cons_of_mem c hm), hnd_cs'⟩)
              hc_cs (Or.inl hy_ne_c) h'
      rcases List.nodup_cons.mp hnd with ⟨hy_zzs, _⟩
      exact hgo (z :: zs) y hnd hy_zzs (Or.inr (List.cons_ne_nil z zs))

/-- Split a list at the first occurrence of `p` and return `post ++ pre`. -/
@[expose] def rotateAfterGo {α : Type*} [DecidableEq α] (p : α) : List α → List α → List α
  | acc, [] => acc.reverse
  | acc, x :: xs => if x = p then xs ++ acc.reverse else rotateAfterGo p (x :: acc) xs

@[expose] def rotateAfter {α : Type*} [DecidableEq α] (l : List α) (p : α) : List α :=
  rotateAfterGo p [] l

lemma rotateAfterGo_spec {α : Type*} [DecidableEq α] (p : α) :
    ∀ (l acc : List α), p ∈ l →
      ∃ pre post, l = pre ++ p :: post ∧ rotateAfterGo p acc l = post ++ acc.reverse ++ pre
  | [], _, h => by cases h
  | x :: xs, acc, h => by
    unfold rotateAfterGo
    by_cases hxp : x = p
    · subst hxp
      simp only [↓reduceIte]
      exact ⟨[], xs, rfl, by simp⟩
    · simp only [hxp, ↓reduceIte]
      have hmem : p ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm hxp)
      obtain ⟨pre, post, hxs, hrot⟩ := rotateAfterGo_spec p xs (x :: acc) hmem
      refine ⟨x :: pre, post, by rw [hxs]; rfl, ?_⟩
      rw [hrot]
      simp [List.append_assoc]

lemma rotateAfter_spec {α : Type*} [DecidableEq α] {l : List α} {p : α} (hp : p ∈ l) :
    ∃ pre post, l = pre ++ p :: post ∧ rotateAfter l p = post ++ pre := by
  obtain ⟨pre, post, hl, hrot⟩ := rotateAfterGo_spec p l [] hp
  unfold rotateAfter
  exact ⟨pre, post, hl, by simpa using hrot⟩

lemma rotateAfter_perm_cons {α : Type*} [DecidableEq α] {l : List α} {p : α} (hp : p ∈ l) :
    (p :: rotateAfter l p).Perm l := by
  obtain ⟨pre, post, rfl, hrot⟩ := rotateAfter_spec hp
  rw [hrot]
  have h1 : (p :: (post ++ pre)) = (p :: post) ++ pre := rfl
  rw [h1]
  exact List.perm_append_comm

lemma rotateAfter_nodup {α : Type*} [DecidableEq α] {l : List α} {p : α}
    (hnd : l.Nodup) (hp : p ∈ l) : (rotateAfter l p).Nodup ∧ p ∉ rotateAfter l p := by
  have hnd' : (p :: rotateAfter l p).Nodup := (rotateAfter_perm_cons hp).nodup_iff.mpr hnd
  rcases List.nodup_cons.mp hnd' with ⟨hnp, hnd_r⟩
  exact ⟨hnd_r, hnp⟩

lemma mem_rotateAfter_iff {α : Type*} [DecidableEq α] {l : List α} {p x : α}
    (hnd : l.Nodup) (hp : p ∈ l) : x ∈ rotateAfter l p ↔ x ∈ l ∧ x ≠ p := by
  have hperm := rotateAfter_perm_cons hp
  have hnp : p ∉ rotateAfter l p := (rotateAfter_nodup hnd hp).2
  constructor
  · intro hx
    exact ⟨hperm.subset (List.mem_cons_of_mem p hx), fun h => hnp (h ▸ hx)⟩
  · rintro ⟨hx, hne⟩
    have hmem : x ∈ p :: rotateAfter l p := hperm.symm.subset hx
    exact (List.mem_cons.mp hmem).resolve_left hne

lemma cyclicPairs_rotateAfter_perm {α : Type*} [DecidableEq α] {l : List α} {p : α} (hp : p ∈ l) :
    (cyclicPairs (p :: rotateAfter l p)).Perm (cyclicPairs l) := by
  obtain ⟨pre, post, rfl, hrot⟩ := rotateAfter_spec hp
  rw [hrot]
  simpa [List.cons_append] using cyclicPairs_rotate pre (p :: post)

lemma fanAngleSum_eq_cyclicPairsGo {n : ℕ} (pts : Fin n → E3) (v p : Fin n) :
    ∀ (rest : List (Fin n)) (s_prev : Fin n),
      fanAngleSum (pts v) (pts s_prev) (rest.map pts ++ [pts p]) =
        ((cyclicPairsGo p s_prev rest).map fun ab =>
          InnerProductGeometry.angle (pts ab.1 - pts v) (pts ab.2 - pts v)).sum
  | [], s_prev => by simp [fanAngleSum, cyclicPairsGo]
  | s_next :: tl, s_prev => by
    have ih := fanAngleSum_eq_cyclicPairsGo pts v p tl s_next
    simpa [fanAngleSum, cyclicPairsGo] using ih

/-- Exact 3D angle defect `K_v = 2π - ∑ α_k` at interior vertex `v` from its cyclic CW fan. -/
@[expose] noncomputable def vertexDefect {n : ℕ} (cwFan : Fin n → List (Fin n))
    (pts : Fin n → E3) (v : Fin n) : ℝ :=
  2 * Real.pi - ((cyclicPairs (cwFan v)).map fun ab =>
    InnerProductGeometry.angle (pts ab.1 - pts v) (pts ab.2 - pts v)).sum

/-- Pure-Bool nodup check for fast `decide +kernel`. -/
@[expose] def checkNodup {α : Type*} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.any (fun y => x == y)) && checkNodup xs

lemma nodup_of_checkNodup {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ l : List α, checkNodup l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [checkNodup, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h
    refine List.nodup_cons.mpr ⟨fun hx => h.1 x hx rfl, nodup_of_checkNodup xs h.2⟩

/-- Combinatorial fan & directed-edge face data for a `CapComplex`. -/
structure CapFanData (C : CapComplex) where
  cwFan : Fin C.n → List (Fin C.n)
  dirEdgeFace : Fin C.n → Fin C.n → Option C.FaceIdx

/-- Check if combinatorial face `f` contains the directed edge `u → v`. -/
@[expose] def hasDirEdge {n : ℕ} (f : Fin n × Fin n × Fin n) (u v : Fin n) : Bool :=
  (f.1 == u && f.2.1 == v) || (f.2.1 == u && f.2.2 == v) || (f.2.2 == u && f.1 == v)

lemma isCyclicTriple_of_hasDirEdge {n : ℕ} {f : Fin n × Fin n × Fin n} {u v : Fin n}
    (h : hasDirEdge f u v = true) :
    ∃ w : Fin n, isCyclicTriple f u v w = true := by
  unfold hasDirEdge at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
  · exact ⟨f.2.2, by simp [isCyclicTriple]⟩
  · exact ⟨f.1, by simp [isCyclicTriple]⟩
  · exact ⟨f.2.1, by simp [isCyclicTriple]⟩

lemma det2_of_isCyclicTriple {n : ℕ} {pts : Fin n → E3} {φ : Finset E3 → E3 → E2}
    {f : Fin n × Fin n × Fin n} {a b c : Fin n} (F : Finset E3)
    (h : isCyclicTriple f a b c = true) :
    det2 (φ F (pts a)) (φ F (pts b)) (φ F (pts c)) =
      det2 (φ F (pts f.1)) (φ F (pts f.2.1)) (φ F (pts f.2.2)) := by
  unfold isCyclicTriple at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩ <;> (unfold det2; ring)

/-- Pure-kernel check that `FD : CapFanData C` is consistent with `C.faces` and `C.intEdges`. -/
@[expose] def checkCapFanData (C : CapComplex) (FD : CapFanData C) : Bool :=
  let intVerts := (List.finRange C.n).filter fun v => decide (C.nRim ≤ v.val)
  let fansOk := intVerts.all fun v =>
    let fan := FD.cwFan v
    decide (3 ≤ fan.length) &&
    checkNodup fan &&
    (fan.length == C.intEdges.countP fun e => e.1.val == v.val || e.2.val == v.val) &&
    (cyclicPairs fan).all (fun ab =>
      match FD.dirEdgeFace ab.1 v with
      | none => false
      | some fi => isCyclicTriple C.faces[fi] ab.1 v ab.2) &&
    checkNodup (fan.map fun a => FD.dirEdgeFace a v)
  let edgesOk := C.intEdges.all fun e =>
    (decide (e.1.val < C.nRim) || (FD.cwFan e.1).any (fun w => w.val == e.2.val)) &&
    (decide (e.2.val < C.nRim) || (FD.cwFan e.2).any (fun w => w.val == e.1.val)) &&
    match FD.dirEdgeFace e.1 e.2, FD.dirEdgeFace e.2 e.1 with
    | some g1, some g2 =>
      (g1 != g2) &&
      hasDirEdge C.faces[g1] e.1 e.2 &&
      hasDirEdge C.faces[g2] e.2 e.1
    | _, _ => false
  fansOk && edgesOk

private lemma edgeInFace_of_hasDirEdge {n : ℕ} {f : Fin n × Fin n × Fin n} {u v : Fin n}
    (h : hasDirEdge f u v = true) : edgeInFace (u, v) f := by
  unfold hasDirEdge at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  unfold edgeInFace memFace
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ <;> tauto

private lemma edgeInFace_symm_of_hasDirEdge {n : ℕ} {f : Fin n × Fin n × Fin n} {u v : Fin n}
    (h : hasDirEdge f v u = true) : edgeInFace (u, v) f := by
  have h1 := edgeInFace_of_hasDirEdge h
  exact ⟨h1.2, h1.1⟩

private lemma card_fin_filter_eq_countP_aux {α : Type*} (l : List α) (p : α → Bool) :
    (Finset.univ.filter fun i : Fin l.length => p l[i] = true).card = l.countP p := by
  have hnodup : ((List.finRange l.length).filter fun i : Fin l.length => p l[i]).Nodup :=
    (List.nodup_finRange l.length).filter _
  have hset : ((List.finRange l.length).filter fun i : Fin l.length => p l[i]).toFinset =
      Finset.univ.filter fun i : Fin l.length => p l[i] = true := by
    ext i; simp
  rw [← hset, List.toFinset_card_of_nodup hnodup, ← List.countP_eq_length_filter]
  have hmap : (List.finRange l.length).map (fun i : Fin l.length => l[i]) = l := by
    apply List.ext_getElem <;> simp
  conv_rhs => rw [← hmap, List.countP_map]
  rfl

lemma checkCapFanData_spec {C : CapComplex} {FD : CapFanData C} (h : checkCapFanData C FD = true) :
    (∀ v : Fin C.n, C.nRim ≤ v.val →
      3 ≤ (FD.cwFan v).length ∧
      (FD.cwFan v).Nodup ∧
      (∀ u : Fin C.n, u ∈ FD.cwFan v ↔ primalAdj C.intEdges v u) ∧
      (∀ ab ∈ cyclicPairs (FD.cwFan v), ∃ fi : C.FaceIdx,
        FD.dirEdgeFace ab.1 v = some fi ∧ isCyclicTriple C.faces[fi] ab.1 v ab.2 = true) ∧
      ((FD.cwFan v).map fun a => FD.dirEdgeFace a v).Nodup) ∧
    (∀ k : C.EdgeIdx, ∃ f1 f2 : C.FaceIdx,
      FD.dirEdgeFace C.intEdges[k].1 C.intEdges[k].2 = some f1 ∧
      FD.dirEdgeFace C.intEdges[k].2 C.intEdges[k].1 = some f2 ∧
      ((f1 = C.face1 k ∧ f2 = C.face2 k) ∨ (f1 = C.face2 k ∧ f2 = C.face1 k))) := by
  unfold checkCapFanData at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hfans, hedges⟩ := h
  have hfans' := List.all_eq_true.mp hfans
  have hedges' := List.all_eq_true.mp hedges
  constructor
  · intro v hv
    have hv' := hfans' v (List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv'
    have hnd_fan : (FD.cwFan v).Nodup := nodup_of_checkNodup _ hv'.1.1.1.2
    refine ⟨hv'.1.1.1.1, hnd_fan, ?_, ?_, nodup_of_checkNodup _ hv'.2⟩
    · -- Prove `u ∈ FD.cwFan v ↔ primalAdj C.intEdges v u` by pigeonhole on `S_adj.image other`!
      let p : Fin C.n × Fin C.n → Bool := fun e => e.1.val == v.val || e.2.val == v.val
      let S_adj : Finset C.EdgeIdx := Finset.univ.filter fun k => p C.intEdges[k] = true
      let other : C.EdgeIdx → Fin C.n := fun k =>
        if C.intEdges[k].1 = v then C.intEdges[k].2 else C.intEdges[k].1
      have hsub : S_adj.image other ⊆ (FD.cwFan v).toFinset := by
        intro u hu
        rw [Finset.mem_image] at hu
        obtain ⟨k, hk, rfl⟩ := hu
        have hk_p : C.intEdges[k].1 = v ∨ C.intEdges[k].2 = v := by
          have := (Finset.mem_filter.mp hk).2
          simp only [p, Bool.or_eq_true, beq_iff_eq, ← Fin.ext_iff] at this
          exact this
        have he_ok := hedges' C.intEdges[k] (List.getElem_mem k.isLt)
        rw [Bool.and_eq_true, Bool.and_eq_true] at he_ok
        have hnotlt : ¬ v.val < C.nRim := by omega
        rw [List.mem_toFinset]
        dsimp only [other]
        by_cases h1 : C.intEdges[k].1 = v
        · rw [if_pos h1]
          have ha := he_ok.1.1
          rw [h1] at ha
          simp only [Bool.or_eq_true, decide_eq_true_eq, hnotlt, false_or, List.any_eq_true,
            beq_iff_eq, ← Fin.ext_iff] at ha
          obtain ⟨w, hw, rfl⟩ := ha
          exact hw
        · rw [if_neg h1]
          have h2 : C.intEdges[k].2 = v := hk_p.resolve_left h1
          have hb := he_ok.1.2
          rw [h2] at hb
          simp only [Bool.or_eq_true, decide_eq_true_eq, hnotlt, false_or, List.any_eq_true,
            beq_iff_eq, ← Fin.ext_iff] at hb
          obtain ⟨w, hw, rfl⟩ := hb
          exact hw
      have hinj_other : Set.InjOn other (S_adj : Set C.EdgeIdx) := by
        intro k1 hk1 k2 hk2 heq
        have hp1 : C.intEdges[k1].1 = v ∨ C.intEdges[k1].2 = v := by
          have := (Finset.mem_filter.mp hk1).2
          simp only [p, Bool.or_eq_true, beq_iff_eq, ← Fin.ext_iff] at this; exact this
        have hp2 : C.intEdges[k2].1 = v ∨ C.intEdges[k2].2 = v := by
          have := (Finset.mem_filter.mp hk2).2
          simp only [p, Bool.or_eq_true, beq_iff_eq, ← Fin.ext_iff] at this; exact this
        have hlt1 := C.intEdges_lt C.intEdges[k1] (List.getElem_mem k1.isLt)
        have hlt2 := C.intEdges_lt C.intEdges[k2] (List.getElem_mem k2.isLt)
        have hedge_eq : C.intEdges[k1] = C.intEdges[k2] := by
          dsimp only [other] at heq
          by_cases h1 : C.intEdges[k1].1 = v <;> by_cases h2 : C.intEdges[k2].1 = v
          · rw [if_pos h1, if_pos h2] at heq; exact Prod.ext (h1.trans h2.symm) heq
          · rw [if_pos h1, if_neg h2] at heq
            have h2' := hp2.resolve_left h2
            exfalso; exact lt_asymm (h1 ▸ hlt1) (heq ▸ h2' ▸ hlt2)
          · rw [if_neg h1, if_pos h2] at heq
            have h1' := hp1.resolve_left h1
            exfalso; exact lt_asymm (h2 ▸ hlt2) (heq ▸ h1' ▸ hlt1)
          · rw [if_neg h1, if_neg h2] at heq
            exact Prod.ext heq ((hp1.resolve_left h1).trans (hp2.resolve_left h2).symm)
        exact (List.nodup_iff_injective_getElem.mp C.intEdges_nodup) hedge_eq
      have hcard_eq : (S_adj.image other).card = (FD.cwFan v).toFinset.card := by
        rw [Finset.card_image_of_injOn hinj_other, card_fin_filter_eq_countP_aux C.intEdges p,
          ← hv'.1.1.2, List.toFinset_card_of_nodup hnd_fan]
      have hset_eq : S_adj.image other = (FD.cwFan v).toFinset :=
        Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
      intro u
      rw [← List.mem_toFinset, ← hset_eq, Finset.mem_image]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hkp : C.intEdges[k].1 = v ∨ C.intEdges[k].2 = v := by
          have := (Finset.mem_filter.mp hk).2
          simp only [p, Bool.or_eq_true, beq_iff_eq, ← Fin.ext_iff] at this; exact this
        dsimp only [other]
        by_cases h1 : C.intEdges[k].1 = v
        · rw [if_pos h1]; left
          have : (v, C.intEdges[k].2) = C.intEdges[k] := Prod.ext h1.symm rfl
          rw [this]; exact List.getElem_mem k.isLt
        · rw [if_neg h1]; right
          have h2 := hkp.resolve_left h1
          have : (C.intEdges[k].1, v) = C.intEdges[k] := Prod.ext rfl h2.symm
          rw [this]; exact List.getElem_mem k.isLt
      · rintro (hvu | huv)
        · obtain ⟨k, hk_lt, hkeq⟩ := List.mem_iff_getElem.mp hvu
          refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [p, hkeq]⟩
          · dsimp only [other]; simp [hkeq]
        · obtain ⟨k, hk_lt, hkeq⟩ := List.mem_iff_getElem.mp huv
          have hne : u ≠ v := ne_of_lt (C.intEdges_lt (u, v) huv)
          refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [p, hkeq]⟩
          · dsimp only [other]; simp [hkeq, hne]
    · intro ab hab
      have hpair := List.all_eq_true.mp hv'.1.2 ab hab
      cases hdef : FD.dirEdgeFace ab.1 v with
      | none => rw [hdef] at hpair; cases hpair
      | some fi => rw [hdef] at hpair; exact ⟨fi, rfl, hpair⟩
  · intro k
    have hk := (Bool.and_eq_true _ _ |>.mp (hedges' C.intEdges[k] (List.getElem_mem k.isLt))).2
    cases h1 : FD.dirEdgeFace C.intEdges[k].1 C.intEdges[k].2 with
    | none => rw [h1] at hk; cases hk
    | some f1 =>
      cases h2 : FD.dirEdgeFace C.intEdges[k].2 C.intEdges[k].1 with
      | none => rw [h1, h2] at hk; cases hk
      | some f2 =>
        rw [h1, h2] at hk
        simp only [Bool.and_eq_true, bne_iff_ne] at hk
        have hf1_in : edgeInFace C.intEdges[k] C.faces[f1] := edgeInFace_of_hasDirEdge hk.1.2
        have hf2_in : edgeInFace C.intEdges[k] C.faces[f2] := edgeInFace_symm_of_hasDirEdge hk.2
        have h1_or := (C.edgeInFace_iff_eq_face1_or_face2 k f1).mp hf1_in
        have h2_or := (C.edgeInFace_iff_eq_face1_or_face2 k f2).mp hf2_in
        refine ⟨f1, f2, rfl, rfl, ?_⟩
        rcases h1_or with rfl | rfl <;> rcases h2_or with h2e | h2e
        · exact absurd h2e.symm hk.1.1
        · exact Or.inl ⟨rfl, h2e⟩
        · exact Or.inr ⟨rfl, h2e⟩
        · exact absurd h2e.symm hk.1.1

lemma checkCapFanData_orient_spec {C : CapComplex} {FD : CapFanData C}
    (h : checkCapFanData C FD = true) (k : C.EdgeIdx) :
    (hasDirEdge C.faces[C.face1 k] C.intEdges[k].1 C.intEdges[k].2 = true ∧
     hasDirEdge C.faces[C.face2 k] C.intEdges[k].2 C.intEdges[k].1 = true) ∨
    (hasDirEdge C.faces[C.face1 k] C.intEdges[k].2 C.intEdges[k].1 = true ∧
     hasDirEdge C.faces[C.face2 k] C.intEdges[k].1 C.intEdges[k].2 = true) := by
  have hspec := (checkCapFanData_spec h).2 k
  obtain ⟨f1, f2, hf1, hf2, h12⟩ := hspec
  unfold checkCapFanData at h
  rw [Bool.and_eq_true] at h
  have hk := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h.2 C.intEdges[k] (List.getElem_mem k.isLt))).2
  rw [hf1, hf2] at hk
  simp only [Bool.and_eq_true] at hk
  rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨hk.1.2, hk.2⟩
  · exact Or.inr ⟨hk.2, hk.1.2⟩

lemma cap_faceFinset_mem (C : CapComplex) (pts : Fin C.n → E3) (f : C.FaceIdx) :
    C.faceFinset pts f ∈ C.faceFinsets pts :=
  Finset.mem_image.mpr ⟨f, Finset.mem_univ f, rfl⟩

lemma ne_of_triHeight3D_pos {a b c : E3} (hL : 0 < dist a b) (hh : 0 < triHeight3D a b c) :
    a ≠ b ∧ c ≠ a ∧ c ≠ b := by
  refine ⟨fun hab => by rw [hab, dist_self] at hL; exact lt_irrefl 0 hL, ?_, ?_⟩
  · intro hca; rw [hca] at hh
    unfold triHeight3D at hh; simp at hh
  · intro hcb; rw [hcb] at hh
    unfold triHeight3D at hh
    dsimp only at hh
    have hnorm : ‖b - a‖ = dist a b := by rw [dist_comm, dist_eq_norm]
    have hrad : ‖b - a‖ ^ 2 - (inner ℝ (b - a) (b - a) / dist a b) ^ 2 = 0 := by
      rw [real_inner_self_eq_norm_sq, hnorm]
      have hne : dist a b ≠ 0 := hL.ne'
      field_simp [hne]; ring
    rw [hrad, Real.sqrt_zero] at hh
    exact lt_irrefl 0 hh

lemma triHeight3D_pos_cyclic {a b c : E3} (hab : 0 < dist a b) (hbc : 0 < dist b c)
    (hh : 0 < triHeight3D a b c) : 0 < triHeight3D b c a := by
  unfold triHeight3D at hh ⊢
  apply Real.sqrt_pos.mpr
  have h1 : 0 < ‖c - a‖ ^ 2 - (inner ℝ (c - a) (b - a) / dist a b) ^ 2 := by
    by_contra hle; push Not at hle
    rw [Real.sqrt_eq_zero_of_nonpos hle] at hh; exact lt_irrefl 0 hh
  have hab_n : ‖b - a‖ = dist a b := by rw [dist_comm, dist_eq_norm]
  have hbc_n : ‖c - b‖ = dist b c := by rw [dist_comm, dist_eq_norm]
  have hdet1 : 0 < ‖c - a‖ ^ 2 * ‖b - a‖ ^ 2 - (inner ℝ (c - a) (b - a)) ^ 2 := by
    rw [div_pow, sub_pos, div_lt_iff₀ (sq_pos_of_pos hab)] at h1
    rw [hab_n]; linarith
  have hdet_eq : ‖a - b‖ ^ 2 * ‖c - b‖ ^ 2 - (inner ℝ (a - b) (c - b)) ^ 2 =
      ‖c - a‖ ^ 2 * ‖b - a‖ ^ 2 - (inner ℝ (c - a) (b - a)) ^ 2 := by
    set u := a - b
    set v := c - b
    have hca : c - a = v - u := by dsimp only [u, v]; abel
    have hba : b - a = -u := by dsimp only [u]; abel
    rw [hca, hba, norm_neg, norm_sub_sq_real v u, inner_neg_right, inner_sub_left v u u,
      real_inner_self_eq_norm_sq, real_inner_comm v u]
    ring
  have hdet2 : 0 < ‖a - b‖ ^ 2 * ‖c - b‖ ^ 2 - (inner ℝ (a - b) (c - b)) ^ 2 := by linarith
  rw [div_pow, sub_pos, div_lt_iff₀ (sq_pos_of_pos hbc), ← hbc_n]
  linarith

lemma hinged_eq_shared_edge {φ : Finset E3 → E3 → E2} {u v w w' : E3}
    (hne : ({u, v, w} : Finset E3) ≠ {v, u, w'})
    (hwu : w ≠ u) (hwv : w ≠ v)
    (hh : Hinged φ {u, v, w} {v, u, w'}) :
    φ {u, v, w} u = φ {v, u, w'} u ∧ φ {u, v, w} v = φ {v, u, w'} v := by
  rcases hh with ⟨p, q, hpq, hp1, hq1, hp2, hq2, hφp, hφq⟩
  have hww' : w ≠ w' := by
    intro h; subst h; apply hne; ext x; simp [or_left_comm]
  have hw_not : w ∉ ({v, u, w'} : Finset E3) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hwv, hwu, hww'⟩
  have hp_uv : p = u ∨ p = v := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp1
    rcases hp1 with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hp2 hw_not
  have hq_uv : q = u ∨ q = v := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq1
    rcases hq1 with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hq2 hw_not
  rcases hp_uv with rfl | rfl <;> rcases hq_uv with rfl | rfl
  · exact absurd rfl hpq
  · exact ⟨hφp, hφq⟩
  · exact ⟨hφq, hφp⟩
  · exact absurd rfl hpq

/-- Propagate positive orientation (`0 < det2`) from ANY single face `f₀` to EVERY face of `C`
along a connected dual spanning tree `Tstar`! -/
theorem all_faces_pos_det2
    (C : CapComplex) (FD : CapFanData C) (hFD : checkCapFanData C FD = true)
    (pts : Fin C.n → E3) (hface_inj : Function.Injective (C.faceFinset pts))
    (hdist_face : ∀ f : C.FaceIdx,
      0 < dist (pts C.faces[f].1) (pts C.faces[f].2.1) ∧
      0 < dist (pts C.faces[f].2.1) (pts C.faces[f].2.2) ∧
      0 < dist (pts C.faces[f].2.2) (pts C.faces[f].1))
    (hheight_face : ∀ f : C.FaceIdx,
      0 < triHeight3D (pts C.faces[f].1) (pts C.faces[f].2.1) (pts C.faces[f].2.2))
    (φ : Finset E3 → E3 → E2) (hdev : IsDevelopment (C.faceFinsets pts) φ)
    (hno : ¬ Overlaps (C.faceFinsets pts) φ)
    (Tstar : Finset C.EdgeIdx) (hTconn : C.dualGraph.Connected Tstar)
    (hhinged : ∀ k ∈ Tstar, Hinged φ (C.faceFinset pts (C.face1 k)) (C.faceFinset pts (C.face2 k)))
    (f₀ : C.FaceIdx)
    (hf₀ : 0 < det2 (φ (C.faceFinset pts f₀) (pts C.faces[f₀].1))
                     (φ (C.faceFinset pts f₀) (pts C.faces[f₀].2.1))
                     (φ (C.faceFinset pts f₀) (pts C.faces[f₀].2.2))) :
    ∀ f : C.FaceIdx,
      0 < det2 (φ (C.faceFinset pts f) (pts C.faces[f].1))
               (φ (C.faceFinset pts f) (pts C.faces[f].2.1))
               (φ (C.faceFinset pts f) (pts C.faces[f].2.2)) := by
  have hcyc_h : ∀ (f : C.FaceIdx) (a b c : Fin C.n), isCyclicTriple C.faces[f] a b c = true →
      0 < dist (pts a) (pts b) ∧ 0 < triHeight3D (pts a) (pts b) (pts c) := by
    intro f a b c hc
    have hd := hdist_face f
    have hh := hheight_face f
    have hh2 := triHeight3D_pos_cyclic hd.1 hd.2.1 hh
    have hh3 := triHeight3D_pos_cyclic hd.2.1 hd.2.2 hh2
    unfold isCyclicTriple at hc
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with (⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩
    · exact ⟨hd.1, hh⟩
    · exact ⟨hd.2.2, hh3⟩
    · exact ⟨hd.2.1, hh2⟩
  have hstep_dir : ∀ (f g : C.FaceIdx) (u v : Fin C.n),
      f ≠ g → hasDirEdge C.faces[f] u v = true → hasDirEdge C.faces[g] v u = true →
      Hinged φ (C.faceFinset pts f) (C.faceFinset pts g) →
      0 < det2 (φ (C.faceFinset pts f) (pts C.faces[f].1))
               (φ (C.faceFinset pts f) (pts C.faces[f].2.1))
               (φ (C.faceFinset pts f) (pts C.faces[f].2.2)) →
      0 < det2 (φ (C.faceFinset pts g) (pts C.faces[g].1))
               (φ (C.faceFinset pts g) (pts C.faces[g].2.1))
               (φ (C.faceFinset pts g) (pts C.faces[g].2.2)) := by
    intro f g u v hfg hfu hgv hhg hfpos
    obtain ⟨w, hfw⟩ := isCyclicTriple_of_hasDirEdge hfu
    obtain ⟨w', hgw'⟩ := isCyclicTriple_of_hasDirEdge hgv
    have hfeq : C.faceFinset pts f = {pts u, pts v, pts w} := face3_eq_of_isCyclicTriple pts hfw
    have hgeq : C.faceFinset pts g = {pts v, pts u, pts w'} := face3_eq_of_isCyclicTriple pts hgw'
    have hfne : C.faceFinset pts f ≠ C.faceFinset pts g := fun he => hfg (hface_inj he)
    have hfh := hcyc_h f u v w hfw
    have hgh := hcyc_h g v u w' hgw'
    have hne_w := ne_of_triHeight3D_pos hfh.1 hfh.2
    have hsh := hinged_eq_shared_edge (hfeq ▸ hgeq ▸ hfne) hne_w.2.1 hne_w.2.2 (hfeq ▸ hgeq ▸ hhg)
    have hpos_uvw : 0 < det2 (φ (C.faceFinset pts f) (pts u)) (φ (C.faceFinset pts f) (pts v))
        (φ (C.faceFinset pts f) (pts w)) := by
      rw [det2_of_isCyclicTriple _ hfw]; exact hfpos
    have hu_eq : φ (C.faceFinset pts f) (pts u) = φ (C.faceFinset pts g) (pts u) := by
      rw [hfeq, hgeq]; exact hsh.1
    have hv_eq : φ (C.faceFinset pts f) (pts v) = φ (C.faceFinset pts g) (pts v) := by
      rw [hfeq, hgeq]; exact hsh.2
    have hres := hinge_unfold_unique hdev hno (cap_faceFinset_mem C pts f) (cap_faceFinset_mem C pts g)
      hfne hfeq hgeq hu_eq hv_eq hgh.1 hgh.2 hpos_uvw
    rw [← det2_of_isCyclicTriple _ hgw']
    exact hres.1
  intro f
  obtain ⟨P, hP⟩ := (C.dualGraph.reachable_iff_exists_trail Tstar f₀ f).mp (hTconn f₀ f)
  have hwalk := hP.1
  clear hP
  revert hf₀
  induction hwalk with
  | nil => intro hf₀; exact hf₀
  | @cons a b c e Q heT hinc _ ih =>
    intro hfa
    apply ih
    have hor := checkCapFanData_orient_spec hFD e
    have hhh := hhinged e heT
    have hne12 : C.face1 e ≠ C.face2 e := C.face1_ne_face2 e
    rcases hinc with h1 | h1
    · have ha : C.face1 e = a := congrArg Prod.fst h1
      have hb : C.face2 e = b := congrArg Prod.snd h1
      subst ha; subst hb
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hstep_dir _ _ _ _ hne12 h1 h2 hhh hfa
      · exact hstep_dir _ _ _ _ hne12 h1 h2 hhh hfa
    · have ha : C.face2 e = a := congrArg Prod.snd h1
      have hb : C.face1 e = b := congrArg Prod.fst h1
      subst ha; subst hb
      have hhh' : Hinged φ (C.faceFinset pts (C.face2 e)) (C.faceFinset pts (C.face1 e)) := by
        rcases hhh with ⟨p, q, hpq, hp1, hq1, hp2, hq2, h1, h2⟩
        exact ⟨p, q, hpq, hp2, hq2, hp1, hq1, h1.symm, h2.symm⟩
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hstep_dir _ _ _ _ hne12.symm h2 h1 hhh' hfa
      · exact hstep_dir _ _ _ _ hne12.symm h2 h1 hhh' hfa

/-- Every face `f` incident to an interior vertex `u` is `FD.dirEdgeFace a u` for some `a ∈ FD.cwFan u`. -/
lemma CapFanData.exists_dirEdgeFace_of_memFace
    {C : CapComplex} {FD : CapFanData C} (hFD : checkCapFanData C FD = true)
    {u : Fin C.n} (hu : C.nRim ≤ u.val) {f : C.FaceIdx} (hf : memFace u C.faces[f]) :
    ∃ a ∈ FD.cwFan u, FD.dirEdgeFace a u = some f := by
  have hFDspec := checkCapFanData_spec hFD
  have hu_spec := hFDspec.1 u hu
  have hcard2 := C.intVert_two_edges_in_face f u hu hf
  obtain ⟨k1, hk1⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter fun k : C.EdgeIdx =>
    memEdge u C.intEdges[k] ∧ edgeInFace C.intEdges[k] C.faces[f]).card by rw [hcard2]; norm_num)
  have hk1_spec := (Finset.mem_filter.mp hk1).2
  -- Extract the other endpoint `w1` of edge `k1`
  obtain ⟨w1, hw1, hk1_end, h1_or⟩ : ∃ w1 ∈ FD.cwFan u,
      (C.intEdges[k1] = (u, w1) ∨ C.intEdges[k1] = (w1, u)) ∧
      (FD.dirEdgeFace w1 u = some f ∨ FD.dirEdgeFace u w1 = some f) := by
    obtain ⟨g1, g2, hg1, hg2, hg12⟩ := hFDspec.2 k1
    have hf12 : f = C.face1 k1 ∨ f = C.face2 k1 := (C.edgeInFace_iff_eq_face1_or_face2 k1 f).mp hk1_spec.2
    rcases hk1_spec.1 with hu1 | hu2
    · have hw : C.intEdges[k1].2 ∈ FD.cwFan u := (hu_spec.2.2.1 _).mpr (Or.inl (hu1 ▸ List.getElem_mem k1.isLt))
      refine ⟨C.intEdges[k1].2, hw, Or.inl (Prod.ext hu1.symm rfl), ?_⟩
      rw [← hu1] at hg1 hg2
      rcases hg12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hf12 with rfl | rfl
      · exact Or.inr hg1
      · exact Or.inl hg2
      · exact Or.inl hg2
      · exact Or.inr hg1
    · have hw : C.intEdges[k1].1 ∈ FD.cwFan u := (hu_spec.2.2.1 _).mpr (Or.inr (hu2 ▸ List.getElem_mem k1.isLt))
      refine ⟨C.intEdges[k1].1, hw, Or.inr (Prod.ext rfl hu2.symm), ?_⟩
      rw [← hu2] at hg1 hg2
      rcases hg12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hf12 with rfl | rfl
      · exact Or.inl hg1
      · exact Or.inr hg2
      · exact Or.inr hg2
      · exact Or.inl hg1
  rcases h1_or with h1_ok | h1_rev
  · exact ⟨w1, hw1, h1_ok⟩
  · -- Take the cyclic predecessor `a1` of `w1` in `FD.cwFan u`!
    have hne_rot : rotateAfter (FD.cwFan u) w1 ≠ [] := by
      have hlen := (rotateAfter_perm_cons hw1).length_eq
      have := hu_spec.1; intro h0; rw [h0] at hlen; simp at hlen; omega
    let a1 := (rotateAfter (FD.cwFan u) w1).getLast hne_rot
    have ha1_rot : a1 ∈ rotateAfter (FD.cwFan u) w1 := List.getLast_mem hne_rot
    have ha1_fan : a1 ∈ FD.cwFan u := ((mem_rotateAfter_iff hu_spec.2.1 hw1).mp ha1_rot).1
    have ha1_ne_w1 : a1 ≠ w1 := ((mem_rotateAfter_iff hu_spec.2.1 hw1).mp ha1_rot).2
    have ha1_pair : (a1, w1) ∈ cyclicPairs (FD.cwFan u) := by
      apply (cyclicPairs_rotateAfter_perm hw1).subset
      have hlast_mem : ∀ (l : List (Fin C.n)) (hne : l ≠ []) (prev : Fin C.n),
          (l.getLast hne, w1) ∈ cyclicPairsGo w1 prev l := by
        intro l; induction l with
        | nil => intro hne; exact absurd rfl hne
        | cons x t iht =>
          intro _ prev; cases t with
          | nil => simp [cyclicPairsGo]
          | cons y t' => exact List.mem_cons_of_mem _ (iht (List.cons_ne_nil y t') x)
      exact hlast_mem (rotateAfter (FD.cwFan u) w1) hne_rot w1
    obtain ⟨fa1, hfa1_def, hfa1_ct⟩ := hu_spec.2.2.2.1 (a1, w1) ha1_pair
    obtain ⟨b1, hb1_pair⟩ : ∃ b1, (w1, b1) ∈ cyclicPairs (FD.cwFan u) := by
      cases hrot : rotateAfter (FD.cwFan u) w1 with
      | nil => exact absurd hrot hne_rot
      | cons b1 _ => exact ⟨b1, (cyclicPairs_rotateAfter_perm hw1).subset (by simp [cyclicPairs, cyclicPairsGo, hrot])⟩
    obtain ⟨fw1, hfw1_def, _⟩ := hu_spec.2.2.2.1 (w1, b1) hb1_pair
    have hfa1_ne_fw1 : fa1 ≠ fw1 := by
      intro hfeq
      have hinj := (List.nodup_map_iff_inj_on hu_spec.2.1).mp hu_spec.2.2.2.2
      exact ha1_ne_w1 (hinj a1 ha1_fan w1 hw1 (hfa1_def.trans (hfeq ▸ hfw1_def.symm)))
    have hfa1_in_k1 : fa1 = C.face1 k1 ∨ fa1 = C.face2 k1 := by
      rw [← C.edgeInFace_iff_eq_face1_or_face2 k1 fa1]
      rcases hk1_end with he | he <;> rw [he]
      · exact ⟨memFace_of_isCyclicTriple hfa1_ct (Or.inr (Or.inl rfl)),
               memFace_of_isCyclicTriple hfa1_ct (Or.inr (Or.inr rfl))⟩
      · exact ⟨memFace_of_isCyclicTriple hfa1_ct (Or.inr (Or.inr rfl)),
               memFace_of_isCyclicTriple hfa1_ct (Or.inr (Or.inl rfl))⟩
    obtain ⟨g1, g2, hg1, hg2, hg12⟩ := hFDspec.2 k1
    have hf_fw1 : (f = C.face1 k1 ∧ fw1 = C.face2 k1) ∨ (f = C.face2 k1 ∧ fw1 = C.face1 k1) := by
      rcases hk1_end with he | he
      · rw [he] at hg1 hg2
        have h1 : g1 = f := Option.some.inj (hg1.symm.trans h1_rev)
        have h2 : g2 = fw1 := Option.some.inj (hg2.symm.trans hfw1_def)
        subst h1; subst h2; exact hg12
      · rw [he] at hg1 hg2
        have h1 : g1 = fw1 := Option.some.inj (hg1.symm.trans hfw1_def)
        have h2 : g2 = f := Option.some.inj (hg2.symm.trans h1_rev)
        subst h1; subst h2
        rcases hg12 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inr ⟨hb, ha⟩
        · exact Or.inl ⟨hb, ha⟩
    have hfa1_eq_f : fa1 = f := by
      rcases hf_fw1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hfa1_in_k1 with h | h
      · exact h
      · exact absurd h hfa1_ne_fw1
      · exact absurd h hfa1_ne_fw1
      · exact h
    exact ⟨a1, ha1_fan, hfa1_eq_f ▸ hfa1_def⟩

/-! ## 2. Forest Depth & Ancestry Properties for `CapComplex.IsRimForest` -/

/-- Depth to the rim along a rim-rooted spanning forest `par`. -/
@[expose] noncomputable def forestDepth (C : CapComplex) (par : Fin C.n → Fin C.n)
    (hrim : C.IsRimForest par) (v : Fin C.n) : ℕ :=
  Nat.find (hrim.2.2 v)

lemma forestDepth_lt {C : CapComplex} {par : Fin C.n → Fin C.n}
    (hrim : C.IsRimForest par) (v : Fin C.n) :
    forestDepth C par hrim v < C.n :=
  (Nat.find_spec (hrim.2.2 v)).1

lemma forestDepth_reach_rim {C : CapComplex} {par : Fin C.n → Fin C.n}
    (hrim : C.IsRimForest par) (v : Fin C.n) :
    (par^[forestDepth C par hrim v] v).val < C.nRim :=
  (Nat.find_spec (hrim.2.2 v)).2

lemma forestDepth_zero_iff {C : CapComplex} {par : Fin C.n → Fin C.n}
    (hrim : C.IsRimForest par) (v : Fin C.n) :
    forestDepth C par hrim v = 0 ↔ v.val < C.nRim := by
  constructor
  · intro h0; simpa [h0] using forestDepth_reach_rim hrim v
  · intro hv
    have hle : forestDepth C par hrim v ≤ 0 :=
      Nat.find_min' (hrim.2.2 v) ⟨Nat.zero_lt_of_lt v.isLt, by simpa using hv⟩
    omega

lemma forestDepth_par {C : CapComplex} {par : Fin C.n → Fin C.n}
    (hrim : C.IsRimForest par) {v : Fin C.n} (hv : C.nRim ≤ v.val) :
    forestDepth C par hrim (par v) + 1 = forestDepth C par hrim v := by
  have hpos : 0 < forestDepth C par hrim v := by
    by_contra h0
    have := (forestDepth_zero_iff hrim v).mp (by omega)
    omega
  have hle1 : forestDepth C par hrim (par v) ≤ forestDepth C par hrim v - 1 := by
    apply Nat.find_min' (hrim.2.2 (par v))
    refine ⟨by have := forestDepth_lt hrim v; omega, ?_⟩
    have hr := forestDepth_reach_rim hrim v
    have hstep : par^[forestDepth C par hrim v - 1] (par v) = par^[forestDepth C par hrim v] v := by
      have heq : forestDepth C par hrim v = (forestDepth C par hrim v - 1) + 1 := by omega
      conv_rhs => rw [heq, Function.iterate_succ_apply]
    rwa [hstep]
  have hle2 : forestDepth C par hrim v ≤ forestDepth C par hrim (par v) + 1 := by
    apply Nat.find_min' (hrim.2.2 v)
    refine ⟨by have := forestDepth_lt hrim v; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    exact forestDepth_reach_rim hrim (par v)
  omega

lemma isAncestor_depth_le {C : CapComplex} {par : Fin C.n → Fin C.n}
    (hrim : C.IsRimForest par) {x z : Fin C.n}
    (hanc : FinGraph.IsAncestor C.rimVerts par x z) :
    forestDepth C par hrim x ≤ forestDepth C par hrim z := by
  induction hanc with
  | refl => exact le_rfl
  | @tail a b _ hstep ih =>
    rcases hstep with ⟨haR, rfl⟩
    have ha : C.nRim ≤ a.val := by rw [C.mem_rimVerts] at haR; omega
    have hd := forestDepth_par hrim ha
    omega

lemma isAncestor_strict_depth_lt {C : CapComplex} {par : Fin C.n → Fin C.n}
    (hrim : C.IsRimForest par) {x z : Fin C.n}
    (hanc : FinGraph.IsAncestor C.rimVerts par x z) (hne : z ≠ x) :
    forestDepth C par hrim x < forestDepth C par hrim z := by
  cases hanc with
  | refl => exact absurd rfl hne
  | @tail a b hab hstep =>
    rcases hstep with ⟨haR, rfl⟩
    have ha : C.nRim ≤ a.val := by rw [C.mem_rimVerts] at haR; omega
    have hle := isAncestor_depth_le hrim hab
    have hd := forestDepth_par hrim ha
    omega

lemma isAncestor_iff_child {C : CapComplex} {par : Fin C.n → Fin C.n}
    (hrim : C.IsRimForest par) {v z : Fin C.n} :
    (FinGraph.IsAncestor C.rimVerts par v z ∧ z ≠ v) ↔
      ∃ c : Fin C.n, C.nRim ≤ c.val ∧ par c = v ∧ FinGraph.IsAncestor C.rimVerts par c z := by
  constructor
  · rintro ⟨hanc, hne⟩
    cases hanc with
    | refl => exact absurd rfl hne
    | @tail a b hab hstep =>
      rcases hstep with ⟨haR, rfl⟩
      have ha : C.nRim ≤ a.val := by rw [C.mem_rimVerts] at haR; omega
      exact ⟨a, ha, rfl, hab⟩
  · rintro ⟨c, hc, hpc, hcz⟩
    have hcR : c ∉ C.rimVerts := by rw [C.mem_rimVerts]; omega
    have hvz : FinGraph.IsAncestor C.rimVerts par v z :=
      Relation.ReflTransGen.tail hcz ⟨hcR, hpc.symm⟩
    refine ⟨hvz, ?_⟩
    intro hzv; subst hzv
    have hle := isAncestor_depth_le hrim hcz
    have hd := forestDepth_par hrim hc
    rw [hpc] at hd; omega

lemma isAncestor_children_unique {C : CapComplex} {par : Fin C.n → Fin C.n}
    (hrim : C.IsRimForest par) {v c₁ c₂ z : Fin C.n}
    (hc₁ : C.nRim ≤ c₁.val) (hp₁ : par c₁ = v) (hanc₁ : FinGraph.IsAncestor C.rimVerts par c₁ z)
    (hc₂ : C.nRim ≤ c₂.val) (hp₂ : par c₂ = v) (hanc₂ : FinGraph.IsAncestor C.rimVerts par c₂ z) :
    c₁ = c₂ := by
  have hiter : ∀ {a b : Fin C.n}, FinGraph.IsAncestor C.rimVerts par a b →
      par^[forestDepth C par hrim b - forestDepth C par hrim a] b = a := by
    intro a b h
    induction h with
    | refl => simp
    | @tail u w huw hstep ih =>
      rcases hstep with ⟨huR, rfl⟩
      have hu : C.nRim ≤ u.val := by rw [C.mem_rimVerts] at huR; omega
      have hle := isAncestor_depth_le hrim huw
      have hd := forestDepth_par hrim hu
      have hsub : forestDepth C par hrim b - forestDepth C par hrim (par u) =
          (forestDepth C par hrim b - forestDepth C par hrim u) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply', ih]
  have hd1 := forestDepth_par hrim hc₁
  have hd2 := forestDepth_par hrim hc₂
  rw [hp₁] at hd1; rw [hp₂] at hd2
  have heq1 := hiter hanc₁
  have heq2 := hiter hanc₂
  rw [show forestDepth C par hrim c₂ = forestDepth C par hrim c₁ by omega] at heq2
  exact heq1.symm.trans heq2

lemma isAncestor_int_of_int {C : CapComplex} {par : Fin C.n → Fin C.n}
    (hrim : C.IsRimForest par) {x z : Fin C.n} (hx : C.nRim ≤ x.val)
    (hanc : FinGraph.IsAncestor C.rimVerts par x z) : C.nRim ≤ z.val := by
  have hle := isAncestor_depth_le hrim hanc
  by_contra hlt
  have hz0 := (forestDepth_zero_iff hrim z).mpr (Nat.lt_of_not_le hlt)
  have hx0 := (forestDepth_zero_iff hrim x).mp (by omega)
  omega

/-! ## 3. Direct Cut-Subtree Rotation-Product Identity & Spoke-Prefix Jumps -/

/-- Inverse of a product of planar rotations: reverse the list and negate every angle. -/
theorem prodRot_inv_eq (L : List (E2 × ℝ)) :
    (prodRot L).inv = prodRot (L.reverse.map fun uk => (uk.1, -uk.2)) := by
  have hinv_comp : ∀ Φ₁ Φ₂ : Rigid2D, (Φ₁.comp Φ₂).inv = Φ₂.inv.comp Φ₁.inv := by
    intro Φ₁ Φ₂
    unfold Rigid2D.comp Rigid2D.inv
    congr 1
    · ring
    · rw [rot2_add_vec, ← rot2_add]
      have h1 : -(Φ₁.θ + Φ₂.θ) + Φ₁.θ = -Φ₂.θ := by ring
      rw [h1, neg_add]
      have hsm := rot2_smul (-Φ₂.θ) (-1) (rot2 (-Φ₁.θ) Φ₁.t)
      simp only [neg_one_smul] at hsm
      rw [← rot2_add] at hsm
      have h2 : -Φ₂.θ + -Φ₁.θ = -(Φ₁.θ + Φ₂.θ) := by ring
      rw [h2] at hsm
      rw [hsm, add_comm]
  have hinv_rotAbout : ∀ (c : E2) (α : ℝ), (Rigid2D.rotAbout c α).inv = Rigid2D.rotAbout c (-α) := by
    intro c α
    unfold Rigid2D.rotAbout Rigid2D.inv
    congr 1
    rw [rot2_sub_vec, ← rot2_add, neg_add_cancel, rot2_zero, neg_sub]
  induction L with
  | nil => simp [Rigid2D.id, Rigid2D.inv]
  | cons hd tl ih =>
    rcases hd with ⟨u, k⟩
    simp only [prodRot_cons, List.reverse_cons, List.map_append, List.map_singleton, prodRot_append,
      prodRot_nil, Rigid2D.comp_id]
    rw [hinv_comp, ih, hinv_rotAbout]

/-- Angle-linear displacement bound for `(prodRot L).inv`. -/
theorem prodRot_inv_move_point_le_angle (L : List (E2 × ℝ)) (p : E2) :
    ‖(prodRot L).inv.apply p - p‖ ≤ (L.map fun uk => |uk.2| * ‖uk.1 - p‖).sum := by
  rw [prodRot_inv_eq]
  have h := prodRot_move_point_le_angle (L.reverse.map fun uk => (uk.1, -uk.2)) p
  refine le_trans h ?_
  have hmap : ((L.reverse.map fun uk => (uk.1, -uk.2)).map fun uk => |uk.2| * ‖uk.1 - p‖) =
      (L.map fun uk => |uk.2| * ‖uk.1 - p‖).reverse := by
    rw [List.map_map, ← List.map_reverse]
    congr 1; funext uk; simp
  rw [hmap, List.sum_reverse]

/-- Exact entry face `f_R(v, par v)` of interior vertex `v`. -/
@[expose] noncomputable def entryFaceOf (C : CapComplex) (FD : CapFanData C)
    (pts : Fin C.n → E3) (par : Fin C.n → Fin C.n) (v : Fin C.n) : Finset E3 :=
  CutTree.face3 pts (par v) v ((rotateAfter (FD.cwFan v) (par v)).head?.getD (par v))

/-- Exact unfolded position `U^{pre}(v)` of interior vertex `v` at its entry face `f_R(v, par v)`. -/
@[expose] noncomputable def uPreOf (C : CapComplex) (FD : CapFanData C)
    (pts : Fin C.n → E3) (φ : Finset E3 → E3 → E2) (par : Fin C.n → Fin C.n) (v : Fin C.n) : E2 :=
  φ (entryFaceOf C FD pts par v) (pts v)

/-- Helper: fold cut-subtree vertex lists over a spoke list `l` using child recursion `recFn`. -/
@[expose] def cutVertsSpokesWith (C : CapComplex) (par : Fin C.n → Fin C.n)
    (recFn : Fin C.n → Fin C.n → List (Fin C.n)) (v : Fin C.n) : List (Fin C.n) → List (Fin C.n)
  | [] => []
  | s :: rest =>
    if C.nRim ≤ s.val ∧ par s = v then
      cutVertsSpokesWith C par recFn v rest ++ (recFn s v ++ [s])
    else cutVertsSpokesWith C par recFn v rest

/-- Postorder vertex list of all strict descendants `S_v \ {v}` of `v` in reverse CW order. -/
@[expose] def cutVertsNoRootFuel (C : CapComplex) (FD : CapFanData C)
    (par : Fin C.n → Fin C.n) : ℕ → Fin C.n → Fin C.n → List (Fin C.n)
  | 0, _, _ => []
  | fuel + 1, v, p =>
    cutVertsSpokesWith C par (cutVertsNoRootFuel C FD par fuel) v (rotateAfter (FD.cwFan v) p)

/-- Helper: `cutVertsSpokesWith` specialized to `cutVertsNoRootFuel ... fuel`. -/
@[expose] def cutVertsSpokesFuel (C : CapComplex) (FD : CapFanData C)
    (par : Fin C.n → Fin C.n) (fuel : ℕ) (v : Fin C.n) (l : List (Fin C.n)) : List (Fin C.n) :=
  cutVertsSpokesWith C par (cutVertsNoRootFuel C FD par fuel) v l

lemma cutVertsNoRootFuel_succ (C : CapComplex) (FD : CapFanData C)
    (par : Fin C.n → Fin C.n) (fuel : ℕ) (v p : Fin C.n) :
    cutVertsNoRootFuel C FD par (fuel + 1) v p =
      cutVertsSpokesFuel C FD par fuel v (rotateAfter (FD.cwFan v) p) := rfl

lemma cutVertsSpokesFuel_nil (C : CapComplex) (FD : CapFanData C)
    (par : Fin C.n → Fin C.n) (fuel : ℕ) (v : Fin C.n) :
    cutVertsSpokesFuel C FD par fuel v [] = [] := rfl

lemma cutVertsSpokesFuel_cons (C : CapComplex) (FD : CapFanData C)
    (par : Fin C.n → Fin C.n) (fuel : ℕ) (v s : Fin C.n) (rest : List (Fin C.n)) :
    cutVertsSpokesFuel C FD par fuel v (s :: rest) =
      if C.nRim ≤ s.val ∧ par s = v then
        cutVertsSpokesFuel C FD par fuel v rest ++ (cutVertsNoRootFuel C FD par fuel s v ++ [s])
      else cutVertsSpokesFuel C FD par fuel v rest := rfl

lemma cutVertsSpokesFuel_append (C : CapComplex) (FD : CapFanData C)
    (par : Fin C.n → Fin C.n) (fuel : ℕ) (v : Fin C.n) (l₁ l₂ : List (Fin C.n)) :
    cutVertsSpokesFuel C FD par fuel v (l₁ ++ l₂) =
      cutVertsSpokesFuel C FD par fuel v l₂ ++ cutVertsSpokesFuel C FD par fuel v l₁ := by
  induction l₁ with
  | nil => simp [cutVertsSpokesFuel_nil]
  | cons s tl ih =>
    simp only [List.cons_append, cutVertsSpokesFuel_cons]
    split_ifs
    · rw [ih, List.append_assoc]
    · exact ih

/-- Rotation list `(uPre z, vertexDefect z)` for a vertex list `vs`. -/
@[expose] noncomputable def toRotList (C : CapComplex) (FD : CapFanData C)
    (pts : Fin C.n → E3) (φ : Finset E3 → E3 → E2) (par : Fin C.n → Fin C.n)
    (vs : List (Fin C.n)) : List (E2 × ℝ) :=
  vs.map fun z => (uPreOf C FD pts φ par z, vertexDefect FD.cwFan pts z)

/-- Exact `Nodup` and ancestry characterization of `cutVertsNoRootFuel` and `cutVertsSpokesFuel`. -/
theorem cutVertsNoRootFuel_spec
    (C : CapComplex) (FD : CapFanData C) (hFD : checkCapFanData C FD = true)
    (par : Fin C.n → Fin C.n) (hrim : C.IsRimForest par) :
    ∀ (fuel : ℕ) (v : Fin C.n), C.nRim ≤ v.val → C.n - forestDepth C par hrim v ≤ fuel →
      (cutVertsNoRootFuel C FD par fuel v (par v)).Nodup ∧
      (∀ z : Fin C.n, z ∈ cutVertsNoRootFuel C FD par fuel v (par v) ↔
        FinGraph.IsAncestor C.rimVerts par v z ∧ z ≠ v) := by
  have hFDspec := checkCapFanData_spec hFD
  intro fuel
  induction fuel with
  | zero => intro v _ hle; have := forestDepth_lt hrim v; omega
  | succ fuel ih =>
    intro v hv hle
    have hv_spec := hFDspec.1 v hv
    have hp_mem : par v ∈ FD.cwFan v := (hv_spec.2.2.1 (par v)).mpr (hrim.2.1 v hv)
    have hrot_nd := rotateAfter_nodup hv_spec.2.1 hp_mem
    have hsp : ∀ l : List (Fin C.n), l.Nodup →
        (cutVertsSpokesFuel C FD par fuel v l).Nodup ∧
        (∀ z : Fin C.n, z ∈ cutVertsSpokesFuel C FD par fuel v l ↔
          ∃ c ∈ l, C.nRim ≤ c.val ∧ par c = v ∧ FinGraph.IsAncestor C.rimVerts par c z) := by
      intro l; induction l with
      | nil => intro _; simp [cutVertsSpokesFuel_nil]
      | cons s tl ihtl =>
        intro hnd_l
        rcases List.nodup_cons.mp hnd_l with ⟨hs_tl, hnd_tl⟩
        have htl := ihtl hnd_tl
        rw [cutVertsSpokesFuel_cons]
        split_ifs with hch
        · rcases hch with ⟨hs_int, hps⟩
          have hds := forestDepth_par hrim hs_int; rw [hps] at hds
          have ihs := ih s hs_int (by omega)
          rw [hps] at ihs
          have hs_not : s ∉ cutVertsNoRootFuel C FD par fuel s v := fun hm => ((ihs.2 s).mp hm).2 rfl
          have hnd_s : (cutVertsNoRootFuel C FD par fuel s v ++ [s]).Nodup :=
            List.nodup_append.mpr ⟨ihs.1, List.nodup_singleton s, fun a ha b hb heq => by
              rw [List.mem_singleton.mp hb] at heq; subst heq; exact hs_not ha⟩
          have hmem_s : ∀ z, z ∈ cutVertsNoRootFuel C FD par fuel s v ++ [s] ↔
              FinGraph.IsAncestor C.rimVerts par s z := by
            intro z; rw [List.mem_append, List.mem_singleton, ihs.2]
            constructor
            · rintro (⟨h1, _⟩ | rfl); exact h1; exact Relation.ReflTransGen.refl
            · intro h; by_cases hzs : z = s; exact Or.inr hzs; exact Or.inl ⟨h, hzs⟩
          have hdisj : ∀ a ∈ cutVertsSpokesFuel C FD par fuel v tl,
              ∀ b ∈ cutVertsNoRootFuel C FD par fuel s v ++ [s], a ≠ b := by
            intro a ha b hb heq; subst heq
            obtain ⟨c, hc_tl, hc_int, hpc, hanc_c⟩ := (htl.2 a).mp ha
            have hcs := isAncestor_children_unique hrim hc_int hpc hanc_c hs_int hps ((hmem_s a).mp hb)
            exact hs_tl (hcs ▸ hc_tl)
          refine ⟨List.nodup_append.mpr ⟨htl.1, hnd_s, hdisj⟩, fun z => ?_⟩
          rw [List.mem_append, htl.2, hmem_s]
          constructor
          · rintro (⟨c, hc_tl, hc_int, hpc, hanc⟩ | hanc)
            · exact ⟨c, List.mem_cons_of_mem s hc_tl, hc_int, hpc, hanc⟩
            · exact ⟨s, List.mem_cons_self .., hs_int, hps, hanc⟩
          · rintro ⟨c, hc_m, hc_int, hpc, hanc⟩
            rcases List.mem_cons.mp hc_m with rfl | hc_tl
            · exact Or.inr hanc
            · exact Or.inl ⟨c, hc_tl, hc_int, hpc, hanc⟩
        · refine ⟨htl.1, fun z => ?_⟩
          rw [htl.2]
          constructor
          · rintro ⟨c, hc_tl, hc_int, hpc, hanc⟩
            exact ⟨c, List.mem_cons_of_mem s hc_tl, hc_int, hpc, hanc⟩
          · rintro ⟨c, hc_m, hc_int, hpc, hanc⟩
            rcases List.mem_cons.mp hc_m with rfl | hc_tl
            · exact absurd ⟨hc_int, hpc⟩ hch
            · exact ⟨c, hc_tl, hc_int, hpc, hanc⟩
    rw [cutVertsNoRootFuel_succ]
    have hmain := hsp (rotateAfter (FD.cwFan v) (par v)) hrot_nd.1
    refine ⟨hmain.1, fun z => ?_⟩
    rw [hmain.2, isAncestor_iff_child hrim]
    constructor
    · rintro ⟨c, _, hc_int, hpc, hanc⟩; exact ⟨c, hc_int, hpc, hanc⟩
    · rintro ⟨c, hc_int, hpc, hanc⟩
      have hc_fan : c ∈ FD.cwFan v := (hv_spec.2.2.1 c).mpr (by
        have h := hrim.2.1 c hc_int; rw [hpc] at h; rcases h with h1 | h2; exact Or.inr h1; exact Or.inl h2)
      have hc_ne_p : c ≠ par v := by
        intro heq; have h1 := forestDepth_par hrim hc_int; have h2 := forestDepth_par hrim hv
        rw [hpc] at h1; rw [heq] at h1; omega
      exact ⟨c, (mem_rotateAfter_iff hv_spec.2.1 hp_mem).mpr ⟨hc_fan, hc_ne_p⟩, hc_int, hpc, hanc⟩

/-- Exact `Nodup` and membership characterization of `cutVertsSpokesFuel` for any nodup sublist `l`. -/
lemma cutVertsSpokesFuel_spec
    (C : CapComplex) (FD : CapFanData C) (hFD : checkCapFanData C FD = true)
    (par : Fin C.n → Fin C.n) (hrim : C.IsRimForest par)
    {fuel : ℕ} {v : Fin C.n} (_hv : C.nRim ≤ v.val) (hle : C.n - forestDepth C par hrim v ≤ fuel + 1)
    {l : List (Fin C.n)} (hnd : l.Nodup) :
    (cutVertsSpokesFuel C FD par fuel v l).Nodup ∧
    (∀ z : Fin C.n, z ∈ cutVertsSpokesFuel C FD par fuel v l ↔
      ∃ c ∈ l, C.nRim ≤ c.val ∧ par c = v ∧ FinGraph.IsAncestor C.rimVerts par c z) := by
  induction l with
  | nil => simp [cutVertsSpokesFuel_nil]
  | cons s tl ihtl =>
    rcases List.nodup_cons.mp hnd with ⟨hs_tl, hnd_tl⟩
    have htl := ihtl hnd_tl
    rw [cutVertsSpokesFuel_cons]
    split_ifs with hch
    · rcases hch with ⟨hs_int, hps⟩
      have hds := forestDepth_par hrim hs_int; rw [hps] at hds
      have ihs := cutVertsNoRootFuel_spec C FD hFD par hrim fuel s hs_int (by omega)
      rw [hps] at ihs
      have hs_not : s ∉ cutVertsNoRootFuel C FD par fuel s v := fun hm => ((ihs.2 s).mp hm).2 rfl
      have hnd_s : (cutVertsNoRootFuel C FD par fuel s v ++ [s]).Nodup :=
        List.nodup_append.mpr ⟨ihs.1, List.nodup_singleton s, fun a ha b hb heq => by
          rw [List.mem_singleton.mp hb] at heq; subst heq; exact hs_not ha⟩
      have hmem_s : ∀ z, z ∈ cutVertsNoRootFuel C FD par fuel s v ++ [s] ↔
          FinGraph.IsAncestor C.rimVerts par s z := by
        intro z; rw [List.mem_append, List.mem_singleton, ihs.2]
        constructor
        · rintro (⟨h1, _⟩ | rfl); exact h1; exact Relation.ReflTransGen.refl
        · intro h; by_cases hzs : z = s; exact Or.inr hzs; exact Or.inl ⟨h, hzs⟩
      have hdisj : ∀ a ∈ cutVertsSpokesFuel C FD par fuel v tl,
          ∀ b ∈ cutVertsNoRootFuel C FD par fuel s v ++ [s], a ≠ b := by
        intro a ha b hb heq; subst heq
        obtain ⟨c, hc_tl, hc_int, hpc, hanc_c⟩ := (htl.2 a).mp ha
        have hcs := isAncestor_children_unique hrim hc_int hpc hanc_c hs_int hps ((hmem_s a).mp hb)
        exact hs_tl (hcs ▸ hc_tl)
      refine ⟨List.nodup_append.mpr ⟨htl.1, hnd_s, hdisj⟩, fun z => ?_⟩
      rw [List.mem_append, htl.2, hmem_s]
      constructor
      · rintro (⟨c, hc_tl, hc_int, hpc, hanc⟩ | hanc)
        · exact ⟨c, List.mem_cons_of_mem s hc_tl, hc_int, hpc, hanc⟩
        · exact ⟨s, List.mem_cons_self .., hs_int, hps, hanc⟩
      · rintro ⟨c, hc_m, hc_int, hpc, hanc⟩
        rcases List.mem_cons.mp hc_m with rfl | hc_tl
        · exact Or.inr hanc
        · exact Or.inl ⟨c, hc_tl, hc_int, hpc, hanc⟩
    · refine ⟨htl.1, fun z => ?_⟩
      rw [htl.2]
      constructor
      · rintro ⟨c, hc_tl, hc_int, hpc, hanc⟩
        exact ⟨c, List.mem_cons_of_mem s hc_tl, hc_int, hpc, hanc⟩
      · rintro ⟨c, hc_m, hc_int, hpc, hanc⟩
        rcases List.mem_cons.mp hc_m with rfl | hc_tl
        · exact absurd ⟨hc_int, hpc⟩ hch
        · exact ⟨c, hc_tl, hc_int, hpc, hanc⟩

/-- **DIRECT THEOREM 1 (Exact Finite-Height Rotation-Product & Spoke-Prefix Identity):**
For ANY `CapComplex` with verified `CapFanData FD`, non-overlapping development `φ` hinged along `T*`,
and rim-rooted spanning forest `par`, for ANY interior vertex `v` with positively oriented entry face
`f_R(v, par v)`:
1. **Closure Identity (`f_L = Φ_full ∘ f_L^{adj}`):**
   Letting `p = par v`, `s_last` = last CW spoke before `p`, `f_L = face3 pts s_last v p`,
   `O = uPreOf v`, `p₀ = φ f_R (pts p)`, `L_no = toRotList (cutVertsNoRootFuel ... v p)`,
   `Φ_full = (prodRot L_no).comp (Rigid2D.rotAbout O (vertexDefect v))`:
   - `0 < det2 (φ f_L (pts s_last)) (φ f_L (pts v)) (φ f_L (pts p))`,
   - `φ f_L (pts v) = Φ_full.apply O`,
   - `φ f_L (pts p) = Φ_full.apply p₀`,
   - `φ f_L (pts s_last) = Φ_full.apply (placeThird2D (pts v) (pts p) (pts s_last) O p₀)`!
2. **Spoke-Prefix Identity (for right-bank jumps, global FP, and Claims A–D!):**
   For EVERY prefix split `rotateAfter (FD.cwFan v) p = pre ++ s_cur :: rest`:
   letting `s_prev = pre.getLast?.getD p`, `f_cur = face3 pts s_prev v s_cur`,
   `Ψ_pre = prodRot (toRotList (cutVertsSpokesFuel ... v pre))`,
   `q_cur = (fanWalkRay (pts v) O (pts p) p₀ (pre.map pts ++ [pts s_cur])).2`:
   - `0 < det2 (φ f_cur (pts s_prev)) (φ f_cur (pts v)) (φ f_cur (pts s_cur))`,
   - `φ f_cur (pts v) = Ψ_pre.apply O`,
   - `φ f_cur (pts s_cur) = Ψ_pre.apply q_cur`! -/
private lemma getLast?_cons_getD {α : Type*} (a s₀ : α) (tl : List α) :
    (a :: tl).getLast?.getD s₀ = tl.getLast?.getD a := by
  cases tl with
  | nil => rfl
  | cons b tl' => rfl

private lemma fanWalkRay_fst {n : ℕ} (pts : Fin n → E3) (v : Fin n) (O : E2) :
    ∀ (l : List (Fin n)) (s₀ : Fin n) (q₀ : E2),
      (fanWalkRay (pts v) O (pts s₀) q₀ (l.map pts)).1 = pts (l.getLast?.getD s₀)
  | [], s₀, q₀ => rfl
  | a :: tl, s₀, q₀ => by
    simp only [List.map_cons, fanWalkRay, getLast?_cons_getD]
    exact fanWalkRay_fst pts v O tl a _

private lemma third_eq_of_tri_eq {a b c d : E3}
    (h1 : c ≠ a) (h2 : c ≠ b) (h3 : d ≠ a) (h4 : d ≠ b)
    (heq : ({a, b, c} : Finset E3) = {a, b, d}) : c = d := by
  have hc : c ∈ ({a, b, d} : Finset E3) := heq ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  · exact absurd rfl h1
  · exact absurd rfl h2
  · rfl

private lemma mem_cyclicPairs_of_split {α : Type*} [DecidableEq α] {l : List α} {p : α}
    (hp : p ∈ l) {pre rest : List α} {s_cur : α}
    (hsplit : rotateAfter l p = pre ++ s_cur :: rest) :
    (pre.getLast?.getD p, s_cur) ∈ cyclicPairs l ∧
    (s_cur, rest.head?.getD p) ∈ cyclicPairs l := by
  have hperm := cyclicPairs_rotateAfter_perm hp
  rw [hsplit] at hperm
  have hgo_mem : ∀ (l₁ : List α) (prev : α),
      (l₁.getLast?.getD prev, s_cur) ∈ cyclicPairsGo p prev (l₁ ++ s_cur :: rest) ∧
      (s_cur, rest.head?.getD p) ∈ cyclicPairsGo p prev (l₁ ++ s_cur :: rest) := by
    intro l₁; induction l₁ with
    | nil =>
      intro prev
      simp only [List.nil_append, List.getLast?_nil, Option.getD_none, cyclicPairsGo]
      constructor
      · exact List.mem_cons_self ..
      · apply List.mem_cons_of_mem
        cases rest with
        | nil => simp [cyclicPairsGo]
        | cons b _ => simp [cyclicPairsGo]
    | cons a tl ihtl =>
      intro prev
      simp only [List.cons_append, cyclicPairsGo, getLast?_cons_getD]
      have h := ihtl a
      exact ⟨List.mem_cons_of_mem _ h.1, List.mem_cons_of_mem _ h.2⟩
  have h := hgo_mem pre p
  exact ⟨hperm.subset h.1, hperm.subset h.2⟩

private lemma cap_cut_step_of_children
    (C : CapComplex) (FD : CapFanData C) (hFD : checkCapFanData C FD = true)
    (pts : Fin C.n → E3) (hface_inj : Function.Injective (C.faceFinset pts))
    (hdist_pos : ∀ k : C.EdgeIdx, 0 < dist (pts C.intEdges[k].1) (pts C.intEdges[k].2))
    (hheight_pos : ∀ (v : Fin C.n), C.nRim ≤ v.val → ∀ ab ∈ cyclicPairs (FD.cwFan v),
      0 < triHeight3D (pts ab.1) (pts v) (pts ab.2))
    (φ : Finset E3 → E3 → E2) (hdev : IsDevelopment (C.faceFinsets pts) φ)
    (hno : ¬ Overlaps (C.faceFinsets pts) φ)
    (par : Fin C.n → Fin C.n) (Tstar : Finset C.EdgeIdx)
    (hrim : C.IsRimForest par)
    (hhinged : ∀ k ∈ Tstar, Hinged φ (C.faceFinset pts (C.face1 k)) (C.faceFinset pts (C.face2 k)))
    (hcompl : ∀ k : C.EdgeIdx,
      k ∉ Tstar ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1)
    (fuel : ℕ) (v : Fin C.n) (hv : C.nRim ≤ v.val)
    (hchild : ∀ (s : Fin C.n), C.nRim ≤ s.val → par s = v →
      let rot_s := rotateAfter (FD.cwFan s) v
      let fR_s := entryFaceOf C FD pts par s
      let O_s := uPreOf C FD pts φ par s
      let p0_s := φ fR_s (pts v)
      let s_last_s := rot_s.getLast?.getD v
      let fL_s := CutTree.face3 pts s_last_s s v
      let Φ_s := (prodRot (toRotList C FD pts φ par (cutVertsNoRootFuel C FD par fuel s v))).comp
        (Rigid2D.rotAbout O_s (vertexDefect FD.cwFan pts s))
      0 < det2 p0_s O_s (φ fR_s (pts (rot_s.head?.getD v))) →
      0 < det2 (φ fL_s (pts s_last_s)) (φ fL_s (pts s)) (φ fL_s (pts v)) ∧
      φ fL_s (pts s) = Φ_s.apply O_s ∧
      φ fL_s (pts v) = Φ_s.apply p0_s ∧
      φ fL_s (pts s_last_s) = Φ_s.apply (placeThird2D (pts s) (pts v) (pts s_last_s) O_s p0_s)) :
    let p := par v
    let rot := rotateAfter (FD.cwFan v) p
    let fR := entryFaceOf C FD pts par v
    let O := uPreOf C FD pts φ par v
    let p₀ := φ fR (pts p)
    let s_last := rot.getLast?.getD p
    let fL := CutTree.face3 pts s_last v p
    let Φ_full := (prodRot (toRotList C FD pts φ par (cutVertsNoRootFuel C FD par (fuel + 1) v p))).comp
      (Rigid2D.rotAbout O (vertexDefect FD.cwFan pts v))
    0 < det2 p₀ O (φ fR (pts (rot.head?.getD p))) →
    (0 < det2 (φ fL (pts s_last)) (φ fL (pts v)) (φ fL (pts p)) ∧
     φ fL (pts v) = Φ_full.apply O ∧
     φ fL (pts p) = Φ_full.apply p₀ ∧
     φ fL (pts s_last) = Φ_full.apply (placeThird2D (pts v) (pts p) (pts s_last) O p₀)) ∧
    (∀ (pre rest : List (Fin C.n)) (s_cur : Fin C.n),
      rot = pre ++ s_cur :: rest →
      let s_prev := pre.getLast?.getD p
      let f_cur := CutTree.face3 pts s_prev v s_cur
      let Ψ_pre := prodRot (toRotList C FD pts φ par (cutVertsSpokesFuel C FD par fuel v pre))
      let q_cur := (fanWalkRay (pts v) O (pts p) p₀ (pre.map pts ++ [pts s_cur])).2
      0 < det2 (φ f_cur (pts s_prev)) (φ f_cur (pts v)) (φ f_cur (pts s_cur)) ∧
      φ f_cur (pts v) = Ψ_pre.apply O ∧
      φ f_cur (pts s_cur) = Ψ_pre.apply q_cur) := by
  intro p rot fR O p₀ s_last fL Φ_full hpos_R
  have hFDspec := checkCapFanData_spec hFD
  have hv_spec := hFDspec.1 v hv
  have hp_mem : p ∈ FD.cwFan v := (hv_spec.2.2.1 p).mpr (hrim.2.1 v hv)
  have hdist_adj : ∀ u w : Fin C.n, primalAdj C.intEdges u w → 0 < dist (pts u) (pts w) := by
    intro u w hadj
    rcases hadj with h | h
    · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h; have := hdist_pos ⟨k, hk⟩; simpa [heq] using this
    · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h; have := hdist_pos ⟨k, hk⟩; rw [dist_comm]; simpa [heq] using this
  have hdist_fan : ∀ w ∈ FD.cwFan v, 0 < dist (pts w) (pts v) := by
    intro w hw
    have hadj := (hv_spec.2.2.1 w).mp hw
    rw [dist_comm]; exact hdist_adj v w hadj
  have hrot_ne : rot ≠ [] := by
    intro h0
    have hlen := (rotateAfter_perm_cons hp_mem).length_eq
    have := hv_spec.1
    rw [show rotateAfter (FD.cwFan v) p = [] from h0] at hlen
    simp at hlen; omega
  -- Helper: face index & finset for any cyclic pair `(a, b) ∈ cyclicPairs (FD.cwFan v)`
  have hface_pair : ∀ ab ∈ cyclicPairs (FD.cwFan v),
      ∃ fi : C.FaceIdx, FD.dirEdgeFace ab.1 v = some fi ∧
        isCyclicTriple C.faces[fi] ab.1 v ab.2 = true ∧
        CutTree.face3 pts ab.1 v ab.2 = C.faceFinset pts fi := by
    intro ab hab
    obtain ⟨fi, hdef, hcyc⟩ := hv_spec.2.2.2.1 ab hab
    exact ⟨fi, hdef, hcyc, (face3_eq_of_isCyclicTriple pts hcyc).symm⟩
  -- Distance `dist p₀ O = dist (pts p) (pts v)`
  have hd_p0 : dist p₀ O = dist (pts p) (pts v) := by
    cases hrot : rot with
    | nil => exact absurd hrot hrot_ne
    | cons s0 rest0 =>
      have hpair0 := (mem_cyclicPairs_of_split hp_mem (pre := []) (s_cur := s0) (rest := rest0) hrot).1
      obtain ⟨fi0, _, _, hfeq0⟩ := hface_pair (p, s0) hpair0
      have hfR_eq : fR = C.faceFinset pts fi0 := by
        dsimp only [fR, entryFaceOf]
        change CutTree.face3 pts p v (rot.head?.getD p) = C.faceFinset pts fi0
        rw [hrot]; simpa using hfeq0
      have hfR_mem : fR ∈ C.faceFinsets pts := hfR_eq ▸ cap_faceFinset_mem C pts fi0
      have hp_in : pts p ∈ fR := by dsimp only [fR, entryFaceOf, CutTree.face3]; simp [p]
      have hv_in : pts v ∈ fR := by dsimp only [fR, entryFaceOf, CutTree.face3]; simp
      exact hdev fR hfR_mem (pts p) hp_in (pts v) hv_in
  -- Core single-spoke step lemma: advance from `f_cur = face3 s_prev v s_cur` across spoke `s_cur`
  -- to `f_next = face3 s_cur v s_next`!
  have hstep_spoke : ∀ (pre rest : List (Fin C.n)) (s_cur : Fin C.n),
      rot = pre ++ s_cur :: rest →
      let s_prev := pre.getLast?.getD p
      let s_next := rest.head?.getD p
      let f_cur := CutTree.face3 pts s_prev v s_cur
      let f_next := CutTree.face3 pts s_cur v s_next
      let Ψ_pre := prodRot (toRotList C FD pts φ par (cutVertsSpokesFuel C FD par fuel v pre))
      let Ψ_next := prodRot (toRotList C FD pts φ par (cutVertsSpokesFuel C FD par fuel v (pre ++ [s_cur])))
      let q_cur := (fanWalkRay (pts v) O (pts p) p₀ (pre.map pts ++ [pts s_cur])).2
      let q_next := placeThird2D (pts s_cur) (pts v) (pts s_next) q_cur O
      0 < det2 (φ f_cur (pts s_prev)) (φ f_cur (pts v)) (φ f_cur (pts s_cur)) →
      φ f_cur (pts v) = Ψ_pre.apply O →
      φ f_cur (pts s_cur) = Ψ_pre.apply q_cur →
      0 < det2 (φ f_next (pts s_cur)) (φ f_next (pts v)) (φ f_next (pts s_next)) ∧
      φ f_next (pts v) = Ψ_next.apply O ∧
      φ f_next (pts s_cur) = Ψ_next.apply q_cur ∧
      φ f_next (pts s_next) = Ψ_next.apply q_next := by
    intro pre rest s_cur hsplit s_prev s_next f_cur f_next Ψ_pre Ψ_next q_cur q_next hdet_c hv_c hs_c
    have hpairs := mem_cyclicPairs_of_split hp_mem hsplit
    obtain ⟨fi_c, hdef_c, hcyc_c, hfeq_c⟩ := hface_pair (s_prev, s_cur) hpairs.1
    obtain ⟨fi_n, hdef_n, hcyc_n, hfeq_n⟩ := hface_pair (s_cur, s_next) hpairs.2
    dsimp only at hdef_c hcyc_c hfeq_c hdef_n hcyc_n hfeq_n
    change f_cur = C.faceFinset pts fi_c at hfeq_c
    change f_next = C.faceFinset pts fi_n at hfeq_n
    have hs_cur_rot : s_cur ∈ rot := hsplit ▸ List.mem_append_right pre (List.mem_cons_self ..)
    have hs_cur_fan : s_cur ∈ FD.cwFan v := ((mem_rotateAfter_iff hv_spec.2.1 hp_mem).mp hs_cur_rot).1
    have hs_cur_ne_p : s_cur ≠ p := ((mem_rotateAfter_iff hv_spec.2.1 hp_mem).mp hs_cur_rot).2
    have hs_prev_fan : s_prev ∈ FD.cwFan v := (mem_of_mem_cyclicPairs (FD.cwFan v) _ _ hpairs.1).1
    have hs_prev_ne_cur : s_prev ≠ s_cur := by
      intro heq
      have hlen2 : 2 ≤ (FD.cwFan v).length := by have := hv_spec.1; omega
      exact not_self_mem_cyclicPairs (FD.cwFan v) hlen2 hv_spec.2.1 s_cur (heq ▸ hpairs.1)
    have hfi_ne : fi_c ≠ fi_n := by
      intro hfe
      have hinj := (List.nodup_map_iff_inj_on hv_spec.2.1).mp hv_spec.2.2.2.2
      exact hs_prev_ne_cur (hinj s_prev hs_prev_fan s_cur hs_cur_fan (hdef_c.trans (hfe ▸ hdef_n.symm)))
    have hf_ne : f_cur ≠ f_next := by
      rw [hfeq_c, hfeq_n]; intro h; exact hfi_ne (hface_inj h)
    -- Find the interior edge `k` connecting `v` and `s_cur`
    have hadj_vs : primalAdj C.intEdges v s_cur := (hv_spec.2.2.1 s_cur).mp hs_cur_fan
    obtain ⟨k, hk_end⟩ : ∃ k : C.EdgeIdx, C.intEdges[k] = (v, s_cur) ∨ C.intEdges[k] = (s_cur, v) := by
      rcases hadj_vs with h | h
      · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h; exact ⟨⟨k, hk⟩, Or.inl heq⟩
      · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h; exact ⟨⟨k, hk⟩, Or.inr heq⟩
    have hfi_c_12 : fi_c = C.face1 k ∨ fi_c = C.face2 k := by
      rw [← C.edgeInFace_iff_eq_face1_or_face2 k fi_c]
      rcases hk_end with he | he <;> rw [he]
      · exact ⟨memFace_of_isCyclicTriple hcyc_c (Or.inr (Or.inl rfl)),
               memFace_of_isCyclicTriple hcyc_c (Or.inr (Or.inr rfl))⟩
      · exact ⟨memFace_of_isCyclicTriple hcyc_c (Or.inr (Or.inr rfl)),
               memFace_of_isCyclicTriple hcyc_c (Or.inr (Or.inl rfl))⟩
    have hfi_n_12 : fi_n = C.face1 k ∨ fi_n = C.face2 k := by
      rw [← C.edgeInFace_iff_eq_face1_or_face2 k fi_n]
      rcases hk_end with he | he <;> rw [he]
      · exact ⟨memFace_of_isCyclicTriple hcyc_n (Or.inr (Or.inl rfl)),
               memFace_of_isCyclicTriple hcyc_n (Or.inl rfl)⟩
      · exact ⟨memFace_of_isCyclicTriple hcyc_n (Or.inl rfl),
               memFace_of_isCyclicTriple hcyc_n (Or.inr (Or.inl rfl))⟩
    have hL_sv : 0 < dist (pts s_cur) (pts v) := hdist_fan s_cur hs_cur_fan
    have hh_c : 0 < triHeight3D (pts s_prev) (pts v) (pts s_cur) := hheight_pos v hv (s_prev, s_cur) hpairs.1
    have hh_n : 0 < triHeight3D (pts s_cur) (pts v) (pts s_next) := hheight_pos v hv (s_cur, s_next) hpairs.2
    -- Case split: is `s_cur` an interior child of `v`?
    by_cases hch : C.nRim ≤ s_cur.val ∧ par s_cur = v
    · -- CUT SPOKE CASE: `s_cur` is an interior child of `v`!
      rcases hch with ⟨hs_int, hps⟩
      have hs_spec := hFDspec.1 s_cur hs_int
      have hv_mem_s : v ∈ FD.cwFan s_cur := (hs_spec.2.2.1 v).mpr (by
        rcases hadj_vs with h | h; exact Or.inr h; exact Or.inl h)
      let rot_s := rotateAfter (FD.cwFan s_cur) v
      have hrot_s_ne : rot_s ≠ [] := by
        intro h0
        have hlen := (rotateAfter_perm_cons hv_mem_s).length_eq
        have := hs_spec.1; rw [show rotateAfter (FD.cwFan s_cur) v = [] from h0] at hlen
        simp at hlen; omega
      let s_first := rot_s.head?.getD v
      let s_last_s := rot_s.getLast?.getD v
      -- Identify `entryFaceOf s_cur = f_cur` and `fL_s = f_next`!
      have hpair_sR : (v, s_first) ∈ cyclicPairs (FD.cwFan s_cur) := by
        cases hrs : rot_s with
        | nil => exact absurd hrs hrot_s_ne
        | cons b tl =>
          have h := (mem_cyclicPairs_of_split hv_mem_s (pre := []) (s_cur := b) (rest := tl) hrs).1
          simpa [s_first, hrs] using h
      have hpair_sL : (s_last_s, v) ∈ cyclicPairs (FD.cwFan s_cur) := by
        have hsplit_last : ∃ pre_s, rot_s = pre_s ++ [s_last_s] := by
          refine ⟨rot_s.dropLast, ?_⟩
          have hgl : s_last_s = rot_s.getLast hrot_s_ne := by
            dsimp only [s_last_s]; rw [List.getLast?_eq_some_getLast hrot_s_ne]; rfl
          rw [hgl, List.dropLast_append_getLast hrot_s_ne]
        obtain ⟨pre_s, hpre_s⟩ := hsplit_last
        have h := (mem_cyclicPairs_of_split hv_mem_s (pre := pre_s) (s_cur := s_last_s) (rest := []) hpre_s).2
        simpa using h
      obtain ⟨fi_sR, hdef_sR, hcyc_sR⟩ := hs_spec.2.2.2.1 (v, s_first) hpair_sR
      have hfeq_sR : CutTree.face3 pts v s_cur s_first = C.faceFinset pts fi_sR :=
        (face3_eq_of_isCyclicTriple pts hcyc_sR).symm
      obtain ⟨fi_sL, hdef_sL, hcyc_sL⟩ := hs_spec.2.2.2.1 (s_last_s, v) hpair_sL
      have hfeq_sL : CutTree.face3 pts s_last_s s_cur v = C.faceFinset pts fi_sL :=
        (face3_eq_of_isCyclicTriple pts hcyc_sL).symm
      -- By `edgesOk`, `{dirEdgeFace v s_cur, dirEdgeFace s_cur v} = {C.face1 k, C.face2 k}`,
      -- so `fi_sR = fi_c` and `fi_sL = fi_n`!
      obtain ⟨g1, g2, hg1, hg2, hg12⟩ := hFDspec.2 k
      have h_sR_n_12 : (fi_sR = C.face1 k ∧ fi_n = C.face2 k) ∨ (fi_sR = C.face2 k ∧ fi_n = C.face1 k) := by
        rcases hk_end with he | he <;> rw [he] at hg1 hg2
        · have h1 : g1 = fi_sR := Option.some.inj (hg1.symm.trans hdef_sR)
          have h2 : g2 = fi_n := Option.some.inj (hg2.symm.trans hdef_n)
          subst h1; subst h2; exact hg12
        · have h1 : g1 = fi_n := Option.some.inj (hg1.symm.trans hdef_n)
          have h2 : g2 = fi_sR := Option.some.inj (hg2.symm.trans hdef_sR)
          subst h1; subst h2
          rcases hg12 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inr ⟨hb, ha⟩
          · exact Or.inl ⟨hb, ha⟩
      have hfi_sR_eq_c : fi_sR = fi_c := by
        rcases h_sR_n_12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hfi_c_12 with hc | hc
        · exact h1.trans hc.symm
        · exact absurd (hc.trans h2.symm) hfi_ne
        · exact absurd (hc.trans h2.symm) hfi_ne
        · exact h1.trans hc.symm
      have hs_last_ne_v : s_last_s ≠ v := by
        have hgl : s_last_s = rot_s.getLast hrot_s_ne := by
          dsimp only [s_last_s]; rw [List.getLast?_eq_some_getLast hrot_s_ne]; rfl
        have hmem : s_last_s ∈ rot_s := hgl ▸ List.getLast_mem hrot_s_ne
        exact ((mem_rotateAfter_iff hs_spec.2.1 hv_mem_s).mp hmem).2
      have hs_last_fan : s_last_s ∈ FD.cwFan s_cur := (mem_of_mem_cyclicPairs (FD.cwFan s_cur) _ _ hpair_sL).1
      have hfi_sL_ne_sR : fi_sL ≠ fi_sR := by
        intro heq
        have hinj := (List.nodup_map_iff_inj_on hs_spec.2.1).mp hs_spec.2.2.2.2
        exact hs_last_ne_v (hinj s_last_s hs_last_fan v hv_mem_s (hdef_sL.trans (heq ▸ hdef_sR.symm)))
      have hfi_sL_12 : fi_sL = C.face1 k ∨ fi_sL = C.face2 k := by
        rw [← C.edgeInFace_iff_eq_face1_or_face2 k fi_sL]
        rcases hk_end with he | he <;> rw [he]
        · exact ⟨memFace_of_isCyclicTriple hcyc_sL (Or.inr (Or.inr rfl)),
                 memFace_of_isCyclicTriple hcyc_sL (Or.inr (Or.inl rfl))⟩
        · exact ⟨memFace_of_isCyclicTriple hcyc_sL (Or.inr (Or.inl rfl)),
                 memFace_of_isCyclicTriple hcyc_sL (Or.inr (Or.inr rfl))⟩
      have hfi_sL_eq_n : fi_sL = fi_n := by
        rcases h_sR_n_12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hfi_sL_12 with hl | hl
        · exact absurd (hl.trans h1.symm) hfi_sL_ne_sR
        · exact hl.trans h2.symm
        · exact hl.trans h2.symm
        · exact absurd (hl.trans h1.symm) hfi_sL_ne_sR
      have hfR_s_eq : entryFaceOf C FD pts par s_cur = f_cur := by
        dsimp only [entryFaceOf]; rw [hps]
        change CutTree.face3 pts v s_cur s_first = f_cur
        rw [hfeq_sR, hfi_sR_eq_c, ← hfeq_c]
      have hfL_s_eq : CutTree.face3 pts s_last_s s_cur v = f_next := by
        rw [hfeq_sL, hfi_sL_eq_n, ← hfeq_n]
      -- Identify `pts s_first = pts s_prev` and `pts s_last_s = pts s_next`!
      have hpt_first : pts s_first = pts s_prev := by
        have htri : ({pts v, pts s_cur, pts s_first} : Finset E3) = {pts v, pts s_cur, pts s_prev} := by
          have h1 : CutTree.face3 pts v s_cur s_first = CutTree.face3 pts s_prev v s_cur := by
            rw [hfeq_sR, hfi_sR_eq_c, ← hfeq_c]
          unfold CutTree.face3 at h1
          rw [h1]; ext x; simp [or_left_comm, or_comm]
        have hne1 := ne_of_triHeight3D_pos (dist_comm (pts s_cur) (pts v) ▸ hL_sv)
          (hheight_pos s_cur hs_int (v, s_first) hpair_sR)
        have hne2 := ne_of_triHeight3D_pos (hdist_fan s_prev hs_prev_fan) hh_c
        have hne_p_v : pts s_prev ≠ pts v := hne2.1
        have hne_p_s : pts s_prev ≠ pts s_cur := hne2.2.1.symm
        exact third_eq_of_tri_eq hne1.2.1 hne1.2.2 hne_p_v hne_p_s htri
      have hpt_last : pts s_last_s = pts s_next := by
        have htri : ({pts s_cur, pts v, pts s_last_s} : Finset E3) = {pts s_cur, pts v, pts s_next} := by
          have h1 : CutTree.face3 pts s_last_s s_cur v = CutTree.face3 pts s_cur v s_next := hfL_s_eq
          unfold CutTree.face3 at h1
          rw [← h1]; ext x; simp [or_left_comm, or_comm]
        have hne1 := ne_of_triHeight3D_pos (by
          have hadj_sl := (hs_spec.2.2.1 s_last_s).mp hs_last_fan
          rw [dist_comm]; exact hdist_adj s_cur s_last_s hadj_sl)
          (hheight_pos s_cur hs_int (s_last_s, v) hpair_sL)
        have hne2 := ne_of_triHeight3D_pos hL_sv hh_n
        exact third_eq_of_tri_eq hne1.1 hne1.2.1.symm hne2.2.1 hne2.2.2 htri
      -- Check positive orientation at `entryFaceOf s_cur` and invoke `hchild`!
      have hpos_sR : 0 < det2 (φ (entryFaceOf C FD pts par s_cur) (pts v))
          (uPreOf C FD pts φ par s_cur)
          (φ (entryFaceOf C FD pts par s_cur) (pts (rot_s.head?.getD v))) := by
        dsimp only [uPreOf]
        change 0 < det2 (φ (entryFaceOf C FD pts par s_cur) (pts v))
          (φ (entryFaceOf C FD pts par s_cur) (pts s_cur))
          (φ (entryFaceOf C FD pts par s_cur) (pts s_first))
        rw [hfR_s_eq, hpt_first, det2_cyclic, det2_cyclic]
        exact hdet_c
      have hch_res := hchild s_cur hs_int hps hpos_sR
      -- Rewrite `Φ_s.comp Ψ_pre = Ψ_next`
      let Φ_s := (prodRot (toRotList C FD pts φ par (cutVertsNoRootFuel C FD par fuel s_cur v))).comp
        (Rigid2D.rotAbout (uPreOf C FD pts φ par s_cur) (vertexDefect FD.cwFan pts s_cur))
      have hΨ_eq : Ψ_next = Φ_s.comp Ψ_pre := by
        dsimp only [Ψ_next, Ψ_pre, Φ_s]
        rw [cutVertsSpokesFuel_append]
        have h1 : cutVertsSpokesFuel C FD par fuel v [s_cur] =
            cutVertsNoRootFuel C FD par fuel s_cur v ++ [s_cur] := by
          simp [cutVertsSpokesFuel_cons, cutVertsSpokesFuel_nil, hs_int, hps]
        rw [h1]
        simp only [toRotList, List.map_append, List.map_singleton, prodRot_append, prodRot_cons,
          prodRot_nil, Rigid2D.comp_id]
      have huPre_s : uPreOf C FD pts φ par s_cur = Ψ_pre.apply q_cur := by
        dsimp only [uPreOf]; rw [hfR_s_eq]; exact hs_c
      have hp0_s : φ (entryFaceOf C FD pts par s_cur) (pts v) = Ψ_pre.apply O := by
        rw [hfR_s_eq]; exact hv_c
      have hdet_n : 0 < det2 (φ f_next (pts s_cur)) (φ f_next (pts v)) (φ f_next (pts s_next)) := by
        have h1 := hch_res.1
        change 0 < det2 (φ (CutTree.face3 pts s_last_s s_cur v) (pts s_last_s))
          (φ (CutTree.face3 pts s_last_s s_cur v) (pts s_cur))
          (φ (CutTree.face3 pts s_last_s s_cur v) (pts v)) at h1
        rw [hfL_s_eq, hpt_last] at h1
        rw [det2_cyclic, det2_cyclic]; exact h1
      have hv_n : φ f_next (pts v) = Ψ_next.apply O := by
        rw [hΨ_eq, Rigid2D.apply_comp, ← hp0_s, ← hfL_s_eq]
        exact hch_res.2.2.1
      have hs_n : φ f_next (pts s_cur) = Ψ_next.apply q_cur := by
        rw [hΨ_eq, Rigid2D.apply_comp, ← huPre_s, ← hfL_s_eq]
        exact hch_res.2.1
      have hnext_n : φ f_next (pts s_next) = Ψ_next.apply q_next := by
        have h1 := hch_res.2.2.2
        change φ (CutTree.face3 pts s_last_s s_cur v) (pts s_last_s) =
          Φ_s.apply (placeThird2D (pts s_cur) (pts v) (pts s_last_s)
            (uPreOf C FD pts φ par s_cur) (φ (entryFaceOf C FD pts par s_cur) (pts v))) at h1
        rw [hfL_s_eq, hpt_last, huPre_s, hp0_s, ← rigid_placeThird2D] at h1
        rw [hΨ_eq, Rigid2D.apply_comp]; exact h1
      exact ⟨hdet_n, hv_n, hs_n, hnext_n⟩
    · -- UNCUT SPOKE CASE: `k ∈ Tstar`, so `Hinged φ f_cur f_next`!
      have hkT : k ∈ Tstar := by
        by_contra hkNot
        have hpar_eq := (hcompl k).mp hkNot
        have hne_sv : s_cur ≠ v := fun h => (ne_of_triHeight3D_pos hL_sv hh_n).1 (congrArg pts h)
        have h_par_s : par s_cur = v := by
          rcases hk_end with he | he <;> rw [he] at hpar_eq
          · rcases hpar_eq with h1 | h2
            · exact absurd h1.symm hs_cur_ne_p
            · exact h2
          · rcases hpar_eq with h1 | h2
            · exact h1
            · exact absurd h2.symm hs_cur_ne_p
        by_cases hs_int : C.nRim ≤ s_cur.val
        · exact hch ⟨hs_int, h_par_s⟩
        · have hfix := hrim.1 s_cur (Nat.lt_of_not_le hs_int)
          exact hne_sv (hfix.symm.trans h_par_s)
      have hhinged_cn : Hinged φ f_cur f_next := by
        have hhh := hhinged k hkT
        rw [hfeq_c, hfeq_n]
        rcases hfi_c_12 with rfl | rfl <;> rcases hfi_n_12 with h2 | h2
        · exact absurd h2.symm hfi_ne
        · rw [h2]; exact hhh
        · rw [h2]
          rcases hhh with ⟨a, b, hab, ha1, hb1, ha2, hb2, h1, h2⟩
          exact ⟨a, b, hab, ha2, hb2, ha1, hb1, h1.symm, h2.symm⟩
        · exact absurd h2.symm hfi_ne
      have hne_prev := ne_of_triHeight3D_pos (hdist_fan s_prev hs_prev_fan) hh_c
      have hfc_eq : f_cur = {pts v, pts s_cur, pts s_prev} := by
        dsimp only [f_cur, CutTree.face3]; ext x; simp [or_left_comm, or_comm]
      have hfn_eq : f_next = {pts s_cur, pts v, pts s_next} := rfl
      have hsh := hinged_eq_shared_edge (hfc_eq ▸ hfn_eq ▸ hf_ne) hne_prev.1 hne_prev.2.1.symm
        (hfc_eq ▸ hfn_eq ▸ hhinged_cn)
      have hv_eq : φ f_cur (pts v) = φ f_next (pts v) := by rw [hfc_eq, hfn_eq]; exact hsh.1
      have hs_eq : φ f_cur (pts s_cur) = φ f_next (pts s_cur) := by rw [hfc_eq, hfn_eq]; exact hsh.2
      have hdet_c' : 0 < det2 (φ f_cur (pts v)) (φ f_cur (pts s_cur)) (φ f_cur (pts s_prev)) := by
        rw [det2_cyclic, det2_cyclic]; exact hdet_c
      have hunf := hinge_unfold_unique hdev hno (hfeq_c ▸ cap_faceFinset_mem C pts fi_c)
        (hfeq_n ▸ cap_faceFinset_mem C pts fi_n) hf_ne hfc_eq hfn_eq hv_eq hs_eq hL_sv hh_n hdet_c'
      have hΨ_eq : Ψ_next = Ψ_pre := by
        dsimp only [Ψ_next, Ψ_pre]
        rw [cutVertsSpokesFuel_append]
        have h0 : cutVertsSpokesFuel C FD par fuel v [s_cur] = [] := by
          simp [cutVertsSpokesFuel_cons, cutVertsSpokesFuel_nil, hch]
        rw [h0, List.nil_append]
      refine ⟨hunf.1, hΨ_eq ▸ hv_eq.symm.trans hv_c, hΨ_eq ▸ hs_eq.symm.trans hs_c, ?_⟩
      rw [hΨ_eq, hunf.2, hs_c, hv_c, ← rigid_placeThird2D]
  -- Now prove the Spoke-Prefix Identity by induction on `pre.length` (or `pre`)!
  have hpref : ∀ (pre rest : List (Fin C.n)) (s_cur : Fin C.n),
      rot = pre ++ s_cur :: rest →
      let s_prev := pre.getLast?.getD p
      let f_cur := CutTree.face3 pts s_prev v s_cur
      let Ψ_pre := prodRot (toRotList C FD pts φ par (cutVertsSpokesFuel C FD par fuel v pre))
      let q_cur := (fanWalkRay (pts v) O (pts p) p₀ (pre.map pts ++ [pts s_cur])).2
      0 < det2 (φ f_cur (pts s_prev)) (φ f_cur (pts v)) (φ f_cur (pts s_cur)) ∧
      φ f_cur (pts v) = Ψ_pre.apply O ∧
      φ f_cur (pts s_cur) = Ψ_pre.apply q_cur := by
    intro pre
    induction pre using List.reverseRecOn with
    | nil =>
      intro rest s_cur hsplit
      simp only [List.nil_append, List.getLast?_nil, Option.getD_none, cutVertsSpokesFuel_nil,
        toRotList, List.map_nil, prodRot_nil, Rigid2D.apply_id, fanWalkRay]
      have hfR_eq : CutTree.face3 pts p v s_cur = fR := by
        dsimp only [fR, entryFaceOf]
        change CutTree.face3 pts p v s_cur = CutTree.face3 pts p v (rot.head?.getD p)
        rw [hsplit]; rfl
      have hpos0 : 0 < det2 (φ fR (pts p)) (φ fR (pts v)) (φ fR (pts s_cur)) := by
        have h := hpos_R
        change 0 < det2 (φ fR (pts p)) (φ fR (pts v)) (φ fR (pts (rot.head?.getD p))) at h
        rw [hsplit] at h; simpa using h
      refine ⟨hfR_eq ▸ hpos0, hfR_eq ▸ rfl, ?_⟩
      rw [hfR_eq]
      have hpair0 := (mem_cyclicPairs_of_split hp_mem hsplit).1
      obtain ⟨fi0, _, _, hfeq0⟩ := hface_pair (p, s_cur) hpair0
      dsimp only at hfeq0
      have hfR_mem : fR ∈ C.faceFinsets pts := hfR_eq ▸ hfeq0 ▸ cap_faceFinset_mem C pts fi0
      have hp_in : pts p ∈ fR := by rw [← hfR_eq]; simp [CutTree.face3]
      have hv_in : pts v ∈ fR := by rw [← hfR_eq]; simp [CutTree.face3]
      have hs_in : pts s_cur ∈ fR := by rw [← hfR_eq]; simp [CutTree.face3]
      exact eq_placeThird2D_of_dist_of_det2_pos hd_p0 (hdist_fan p hp_mem)
        (hdev fR hfR_mem (pts p) hp_in (pts s_cur) hs_in)
        (hdev fR hfR_mem (pts v) hv_in (pts s_cur) hs_in) hpos0
    | append_singleton pre' s_prev' ih =>
      intro rest s_cur hsplit
      have hsplit' : rot = pre' ++ s_prev' :: (s_cur :: rest) := by
        simpa [List.append_assoc] using hsplit
      have hih := ih (s_cur :: rest) s_prev' hsplit'
      have hst := hstep_spoke pre' (s_cur :: rest) s_prev' hsplit' hih.1 hih.2.1 hih.2.2
      have hlast : (pre' ++ [s_prev']).getLast?.getD p = s_prev' := by simp
      have hq_eq : (fanWalkRay (pts v) O (pts p) p₀ ((pre' ++ [s_prev']).map pts ++ [pts s_cur])).2 =
          placeThird2D (pts s_prev') (pts v) (pts s_cur)
            (fanWalkRay (pts v) O (pts p) p₀ (pre'.map pts ++ [pts s_prev'])).2 O := by
        rw [fanWalkRay_append, List.map_append, List.map_singleton]
        dsimp only
        have hfst := fanWalkRay_fst pts v O (pre' ++ [s_prev']) p p₀
        have hgl : (pre' ++ [s_prev']).getLast?.getD p = s_prev' := by simp
        rw [hgl, List.map_append, List.map_singleton] at hfst
        rw [hfst]; simp [fanWalkRay]
      rw [hlast, hq_eq]
      exact ⟨hst.1, hst.2.1, hst.2.2.2⟩
  -- Finally, derive the Closure Identity from the last spoke `rot = pre_last ++ [s_last]`!
  refine ⟨?_, hpref⟩
  have hgl : s_last = rot.getLast hrot_ne := by
    dsimp only [s_last]; rw [List.getLast?_eq_some_getLast hrot_ne]; rfl
  let pre_last := rot.dropLast
  have hsplit_last : rot = pre_last ++ s_last :: [] := by
    dsimp only [pre_last]; rw [hgl]; simpa using (List.dropLast_append_getLast hrot_ne).symm
  have hlast_ih := hpref pre_last [] s_last hsplit_last
  have hclose := hstep_spoke pre_last [] s_last hsplit_last hlast_ih.1 hlast_ih.2.1 hlast_ih.2.2
  change 0 < det2 (φ fL (pts s_last)) (φ fL (pts v)) (φ fL (pts p)) ∧
      φ fL (pts v) = (prodRot (toRotList C FD pts φ par (cutVertsSpokesFuel C FD par fuel v (pre_last ++ [s_last])))).apply O ∧
      φ fL (pts s_last) = (prodRot (toRotList C FD pts φ par (cutVertsSpokesFuel C FD par fuel v (pre_last ++ [s_last])))).apply
        (fanWalkRay (pts v) O (pts p) p₀ (pre_last.map pts ++ [pts s_last])).2 ∧
      φ fL (pts p) = (prodRot (toRotList C FD pts φ par (cutVertsSpokesFuel C FD par fuel v (pre_last ++ [s_last])))).apply
        (placeThird2D (pts s_last) (pts v) (pts p) (fanWalkRay (pts v) O (pts p) p₀ (pre_last.map pts ++ [pts s_last])).2 O)
    at hclose
  have hΨ_last : prodRot (toRotList C FD pts φ par (cutVertsSpokesFuel C FD par fuel v (pre_last ++ [s_last]))) =
      prodRot (toRotList C FD pts φ par (cutVertsNoRootFuel C FD par (fuel + 1) v p)) := by
    rw [← hsplit_last, cutVertsNoRootFuel_succ]
  have hK_eq : 2 * Real.pi - fanAngleSum (pts v) (pts p) (rot.map pts ++ [pts p]) =
      vertexDefect FD.cwFan pts v := by
    unfold vertexDefect
    congr 1
    rw [fanAngleSum_eq_cyclicPairsGo]
    exact ((cyclicPairs_rotateAfter_perm hp_mem).map _).sum_eq
  have hrest_pos : ∀ s ∈ rot.map pts, 0 < dist s (pts v) := by
    intro s hs
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hs
    exact hdist_fan w ((mem_rotateAfter_iff hv_spec.2.1 hp_mem).mp hw).1
  have hfan_close := fanWalkRay_closed_eq_rotAbout (pts v) (pts p) O p₀ (rot.map pts)
    (hdist_fan p hp_mem) hrest_pos hd_p0
  dsimp only at hfan_close
  have hlast_fst : (fanWalkRay (pts v) O (pts p) p₀ (rot.map pts)).1 = pts s_last :=
    fanWalkRay_fst pts v O rot p p₀
  have hlast_snd : (fanWalkRay (pts v) O (pts p) p₀ (pre_last.map pts ++ [pts s_last])).2 =
      (fanWalkRay (pts v) O (pts p) p₀ (rot.map pts)).2 := by
    have : pre_last.map pts ++ [pts s_last] = rot.map pts := by rw [hsplit_last]; simp
    rw [this]
  have hpair_close : (s_last, p) ∈ cyclicPairs (FD.cwFan v) := by
    simpa using (mem_cyclicPairs_of_split hp_mem hsplit_last).2
  have hh_close : 0 < triHeight3D (pts s_last) (pts v) (pts p) := hheight_pos v hv (s_last, p) hpair_close
  rw [hK_eq, hlast_fst] at hfan_close
  refine ⟨hclose.1, ?_, ?_, ?_⟩
  · rw [hclose.2.1, hΨ_last]
    dsimp only [Φ_full]
    rw [Rigid2D.apply_comp, Rigid2D.apply_rotAbout_center]
  · rw [hclose.2.2.2, hΨ_last, hlast_snd, hfan_close.1]
    dsimp only [Φ_full]; rw [Rigid2D.apply_comp]
  · rw [hclose.2.2.1, hΨ_last, hlast_snd, hfan_close.2 hh_close]
    dsimp only [Φ_full]; rw [Rigid2D.apply_comp]

theorem cap_cut_rotation_product_and_prefixes
    (C : CapComplex) (FD : CapFanData C) (hFD : checkCapFanData C FD = true)
    (pts : Fin C.n → E3) (hface_inj : Function.Injective (C.faceFinset pts))
    (hdist_pos : ∀ k : C.EdgeIdx, 0 < dist (pts C.intEdges[k].1) (pts C.intEdges[k].2))
    (hheight_pos : ∀ (v : Fin C.n), C.nRim ≤ v.val → ∀ ab ∈ cyclicPairs (FD.cwFan v),
      0 < triHeight3D (pts ab.1) (pts v) (pts ab.2))
    (φ : Finset E3 → E3 → E2) (hdev : IsDevelopment (C.faceFinsets pts) φ)
    (hno : ¬ Overlaps (C.faceFinsets pts) φ)
    (par : Fin C.n → Fin C.n) (Tstar : Finset C.EdgeIdx)
    (hrim : C.IsRimForest par)
    (hhinged : ∀ k ∈ Tstar, Hinged φ (C.faceFinset pts (C.face1 k)) (C.faceFinset pts (C.face2 k)))
    (hcompl : ∀ k : C.EdgeIdx,
      k ∉ Tstar ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1) :
    ∀ (fuel : ℕ) (v : Fin C.n), C.nRim ≤ v.val → C.n - forestDepth C par hrim v ≤ fuel + 1 →
      let p := par v
      let rot := rotateAfter (FD.cwFan v) p
      let fR := entryFaceOf C FD pts par v
      let O := uPreOf C FD pts φ par v
      let p₀ := φ fR (pts p)
      let s_last := rot.getLast?.getD p
      let fL := CutTree.face3 pts s_last v p
      let Φ_full := (prodRot (toRotList C FD pts φ par (cutVertsNoRootFuel C FD par (fuel + 1) v p))).comp
        (Rigid2D.rotAbout O (vertexDefect FD.cwFan pts v))
      0 < det2 p₀ O (φ fR (pts (rot.head?.getD p))) →
      (0 < det2 (φ fL (pts s_last)) (φ fL (pts v)) (φ fL (pts p)) ∧
       φ fL (pts v) = Φ_full.apply O ∧
       φ fL (pts p) = Φ_full.apply p₀ ∧
       φ fL (pts s_last) = Φ_full.apply (placeThird2D (pts v) (pts p) (pts s_last) O p₀)) ∧
      (∀ (pre rest : List (Fin C.n)) (s_cur : Fin C.n),
        rot = pre ++ s_cur :: rest →
        let s_prev := pre.getLast?.getD p
        let f_cur := CutTree.face3 pts s_prev v s_cur
        let Ψ_pre := prodRot (toRotList C FD pts φ par (cutVertsSpokesFuel C FD par fuel v pre))
        let q_cur := (fanWalkRay (pts v) O (pts p) p₀ (pre.map pts ++ [pts s_cur])).2
        0 < det2 (φ f_cur (pts s_prev)) (φ f_cur (pts v)) (φ f_cur (pts s_cur)) ∧
        φ f_cur (pts v) = Ψ_pre.apply O ∧
        φ f_cur (pts s_cur) = Ψ_pre.apply q_cur) := by
  intro fuel
  induction fuel with
  | zero =>
    intro v hv hle
    refine cap_cut_step_of_children C FD hFD pts hface_inj hdist_pos hheight_pos φ hdev hno
      par Tstar hrim hhinged hcompl 0 v hv ?_
    intro s hs hps
    exfalso
    have hd := forestDepth_par hrim hs; rw [hps] at hd
    have hlt := forestDepth_lt hrim s
    omega
  | succ fuel ih =>
    intro v hv hle
    refine cap_cut_step_of_children C FD hFD pts hface_inj hdist_pos hheight_pos φ hdev hno
      par Tstar hrim hhinged hcompl (fuel + 1) v hv ?_
    intro s hs hps
    dsimp only
    intro hpos
    have hd := forestDepth_par hrim hs; rw [hps] at hd
    have hres := ih s hs (by omega)
    dsimp only at hres
    rw [hps] at hres
    exact (hres hpos).1

/-- **Face-Jump Corollary (`cap_face_jump_rot`)**:
For ANY interior vertex `v` and ANY face `f` incident to `v`, `φ f (pts v)` is obtained from
`uPreOf v` by applying `prodRot (toRotList (cutVertsSpokesFuel ... v pre))` for some prefix `pre`
of `rotateAfter (FD.cwFan v) (par v)`! -/
theorem cap_face_jump_rot
    (C : CapComplex) (FD : CapFanData C) (hFD : checkCapFanData C FD = true)
    (pts : Fin C.n → E3) (hface_inj : Function.Injective (C.faceFinset pts))
    (hdist_pos : ∀ k : C.EdgeIdx, 0 < dist (pts C.intEdges[k].1) (pts C.intEdges[k].2))
    (hheight_pos : ∀ (v : Fin C.n), C.nRim ≤ v.val → ∀ ab ∈ cyclicPairs (FD.cwFan v),
      0 < triHeight3D (pts ab.1) (pts v) (pts ab.2))
    (φ : Finset E3 → E3 → E2) (hdev : IsDevelopment (C.faceFinsets pts) φ)
    (hno : ¬ Overlaps (C.faceFinsets pts) φ)
    (par : Fin C.n → Fin C.n) (Tstar : Finset C.EdgeIdx)
    (hrim : C.IsRimForest par)
    (hhinged : ∀ k ∈ Tstar, Hinged φ (C.faceFinset pts (C.face1 k)) (C.faceFinset pts (C.face2 k)))
    (hcompl : ∀ k : C.EdgeIdx,
      k ∉ Tstar ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1)
    {v : Fin C.n} (hv : C.nRim ≤ v.val)
    (hpos : 0 < det2 (φ (entryFaceOf C FD pts par v) (pts (par v)))
                     (uPreOf C FD pts φ par v)
                     (φ (entryFaceOf C FD pts par v) (pts ((rotateAfter (FD.cwFan v) (par v)).head?.getD (par v)))))
    {f : C.FaceIdx} (hf : memFace v C.faces[f]) :
    ∃ pre : List (Fin C.n), pre <+: rotateAfter (FD.cwFan v) (par v) ∧
      φ (C.faceFinset pts f) (pts v) =
        (prodRot (toRotList C FD pts φ par (cutVertsSpokesFuel C FD par C.n v pre))).apply
          (uPreOf C FD pts φ par v) := by
  have hFDspec := checkCapFanData_spec hFD
  have hv_spec := hFDspec.1 v hv
  have hp_mem : par v ∈ FD.cwFan v := (hv_spec.2.2.1 (par v)).mpr (hrim.2.1 v hv)
  have hmain := cap_cut_rotation_product_and_prefixes C FD hFD pts hface_inj hdist_pos hheight_pos
    φ hdev hno par Tstar hrim hhinged hcompl C.n v hv (by omega) hpos
  obtain ⟨a, ha_fan, hfa⟩ := CapFanData.exists_dirEdgeFace_of_memFace hFD hv hf
  let rot := rotateAfter (FD.cwFan v) (par v)
  have hrot_ne : rot ≠ [] := by
    intro h0
    have hlen := (rotateAfter_perm_cons hp_mem).length_eq
    have := hv_spec.1; rw [show rotateAfter (FD.cwFan v) (par v) = [] from h0] at hlen
    simp at hlen; omega
  by_cases hap : a = par v
  · subst hap
    refine ⟨[], List.nil_prefix, ?_⟩
    cases hrot : rot with
    | nil => exact absurd hrot hrot_ne
    | cons s0 rest0 =>
      have hpair0 := (mem_cyclicPairs_of_split hp_mem (pre := []) (s_cur := s0) (rest := rest0) hrot).1
      obtain ⟨fi0, hdef0, hcyc0⟩ := hv_spec.2.2.2.1 (par v, s0) hpair0
      have hfi_eq : f = fi0 := Option.some.inj (hfa.symm.trans hdef0)
      subst hfi_eq
      have hfeq : C.faceFinset pts f = entryFaceOf C FD pts par v := by
        dsimp only [entryFaceOf]
        change C.faceFinset pts f = CutTree.face3 pts (par v) v (rot.head?.getD (par v))
        rw [hrot]; exact face3_eq_of_isCyclicTriple pts hcyc0
      simp [hfeq, uPreOf, cutVertsSpokesFuel_nil, toRotList]
  · have ha_rot : a ∈ rot := (mem_rotateAfter_iff hv_spec.2.1 hp_mem).mpr ⟨ha_fan, hap⟩
    obtain ⟨pre, rest, hsplit⟩ := List.append_of_mem ha_rot
    cases rest with
    | nil =>
      refine ⟨rot, List.prefix_refl rot, ?_⟩
      have hgl : rot.getLast?.getD (par v) = a := by rw [hsplit]; simp
      have hpair_last : (a, par v) ∈ cyclicPairs (FD.cwFan v) := by
        simpa using (mem_cyclicPairs_of_split hp_mem hsplit).2
      obtain ⟨fiL, hdefL, hcycL⟩ := hv_spec.2.2.2.1 (a, par v) hpair_last
      have hfi_eq : f = fiL := Option.some.inj (hfa.symm.trans hdefL)
      subst hfi_eq
      have hfeq : C.faceFinset pts f = CutTree.face3 pts (rot.getLast?.getD (par v)) v (par v) := by
        rw [hgl]; exact face3_eq_of_isCyclicTriple pts hcycL
      rw [hfeq, hmain.1.2.1]
      rw [Rigid2D.apply_comp, Rigid2D.apply_rotAbout_center, cutVertsNoRootFuel_succ]
    | cons b rest' =>
      refine ⟨pre ++ [a], ⟨b :: rest', by rw [List.append_assoc]; exact hsplit.symm⟩, ?_⟩
      have hsplit' : rot = (pre ++ [a]) ++ b :: rest' := by simpa [List.append_assoc] using hsplit
      have hpair_ab : (a, b) ∈ cyclicPairs (FD.cwFan v) := by
        simpa using (mem_cyclicPairs_of_split hp_mem hsplit').1
      obtain ⟨fi_ab, hdef_ab, hcyc_ab⟩ := hv_spec.2.2.2.1 (a, b) hpair_ab
      have hfi_eq : f = fi_ab := Option.some.inj (hfa.symm.trans hdef_ab)
      subst hfi_eq
      have hgl_pa : (pre ++ [a]).getLast?.getD (par v) = a := by simp
      have hfeq : C.faceFinset pts f = CutTree.face3 pts ((pre ++ [a]).getLast?.getD (par v)) v b := by
        rw [hgl_pa]
        exact face3_eq_of_isCyclicTriple pts hcyc_ab
      rw [hfeq]
      exact (hmain.2 (pre ++ [a]) rest' b hsplit').2.1

/-- **Two-Face Jump Corollary (`cap_two_faces_jump_rot`)**:
For ANY interior vertex `v` and ANY two faces `f₁, f₂` incident to `v`, `φ f₂ (pts v)` is
obtained from `φ f₁ (pts v)` by applying either `prodRot (toRotList L)` or `(prodRot (toRotList L)).inv`
for a `Nodup` list `L` whose elements all belong to `S_v \ {v}`! -/
theorem cap_two_faces_jump_rot
    (C : CapComplex) (FD : CapFanData C) (hFD : checkCapFanData C FD = true)
    (pts : Fin C.n → E3) (hface_inj : Function.Injective (C.faceFinset pts))
    (hdist_pos : ∀ k : C.EdgeIdx, 0 < dist (pts C.intEdges[k].1) (pts C.intEdges[k].2))
    (hheight_pos : ∀ (v : Fin C.n), C.nRim ≤ v.val → ∀ ab ∈ cyclicPairs (FD.cwFan v),
      0 < triHeight3D (pts ab.1) (pts v) (pts ab.2))
    (φ : Finset E3 → E3 → E2) (hdev : IsDevelopment (C.faceFinsets pts) φ)
    (hno : ¬ Overlaps (C.faceFinsets pts) φ)
    (par : Fin C.n → Fin C.n) (Tstar : Finset C.EdgeIdx)
    (hrim : C.IsRimForest par)
    (hhinged : ∀ k ∈ Tstar, Hinged φ (C.faceFinset pts (C.face1 k)) (C.faceFinset pts (C.face2 k)))
    (hcompl : ∀ k : C.EdgeIdx,
      k ∉ Tstar ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1)
    {v : Fin C.n} (hv : C.nRim ≤ v.val)
    (hpos : 0 < det2 (φ (entryFaceOf C FD pts par v) (pts (par v)))
                     (uPreOf C FD pts φ par v)
                     (φ (entryFaceOf C FD pts par v) (pts ((rotateAfter (FD.cwFan v) (par v)).head?.getD (par v)))))
    {f₁ f₂ : C.FaceIdx} (hf₁ : memFace v C.faces[f₁]) (hf₂ : memFace v C.faces[f₂]) :
    ∃ L : List (Fin C.n), L.Nodup ∧ (∀ z ∈ L, FinGraph.IsAncestor C.rimVerts par v z ∧ z ≠ v) ∧
      (φ (C.faceFinset pts f₂) (pts v) = (prodRot (toRotList C FD pts φ par L)).apply (φ (C.faceFinset pts f₁) (pts v)) ∨
       φ (C.faceFinset pts f₂) (pts v) = (prodRot (toRotList C FD pts φ par L)).inv.apply (φ (C.faceFinset pts f₁) (pts v))) := by
  have hFDspec := checkCapFanData_spec hFD
  have hv_spec := hFDspec.1 v hv
  have hp_mem : par v ∈ FD.cwFan v := (hv_spec.2.2.1 (par v)).mpr (hrim.2.1 v hv)
  have hrot_nd : (rotateAfter (FD.cwFan v) (par v)).Nodup := (rotateAfter_nodup hv_spec.2.1 hp_mem).1
  obtain ⟨pre₁, hp₁, heq₁⟩ := cap_face_jump_rot C FD hFD pts hface_inj hdist_pos hheight_pos
    φ hdev hno par Tstar hrim hhinged hcompl hv hpos hf₁
  obtain ⟨pre₂, hp₂, heq₂⟩ := cap_face_jump_rot C FD hFD pts hface_inj hdist_pos hheight_pos
    φ hdev hno par Tstar hrim hhinged hcompl hv hpos hf₂
  have hprefix_tot : pre₁ <+: pre₂ ∨ pre₂ <+: pre₁ := by
    obtain ⟨t₁, ht₁⟩ := hp₁
    obtain ⟨t₂, ht₂⟩ := hp₂
    have heq : pre₁ ++ t₁ = pre₂ ++ t₂ := ht₁.trans ht₂.symm
    rcases List.append_eq_append_iff.mp heq with ⟨mid, rfl, _⟩ | ⟨mid, rfl, _⟩
    · exact Or.inl ⟨mid, rfl⟩
    · exact Or.inr ⟨mid, rfl⟩
  have hmid_spec : ∀ mid : List (Fin C.n), (∀ x ∈ mid, x ∈ rotateAfter (FD.cwFan v) (par v)) → mid.Nodup →
      (cutVertsSpokesFuel C FD par C.n v mid).Nodup ∧
      ∀ z ∈ cutVertsSpokesFuel C FD par C.n v mid, FinGraph.IsAncestor C.rimVerts par v z ∧ z ≠ v := by
    intro mid _ hnd_m
    have hs := cutVertsSpokesFuel_spec C FD hFD par hrim (fuel := C.n) hv (by omega) hnd_m
    refine ⟨hs.1, fun z hz => ?_⟩
    rw [isAncestor_iff_child hrim]
    obtain ⟨c, _, hc_int, hpc, hanc⟩ := (hs.2 z).mp hz
    exact ⟨c, hc_int, hpc, hanc⟩
  rcases hprefix_tot with ⟨mid, rfl⟩ | ⟨mid, rfl⟩
  · have hnd_m : mid.Nodup := by
      obtain ⟨t, ht⟩ := hp₂
      have hnd1 := hrot_nd; rw [← ht] at hnd1
      exact (List.nodup_append.mp (List.nodup_append.mp hnd1).1).2.1
    have hsub_m : ∀ x ∈ mid, x ∈ rotateAfter (FD.cwFan v) (par v) := by
      obtain ⟨t, ht⟩ := hp₂
      intro x hx; rw [← ht]; simp [hx]
    have hms := hmid_spec mid hsub_m hnd_m
    refine ⟨cutVertsSpokesFuel C FD par C.n v mid, hms.1, hms.2, Or.inl ?_⟩
    rw [heq₂, heq₁, cutVertsSpokesFuel_append]
    simp [toRotList, prodRot_append, Rigid2D.apply_comp]
  · have hnd_m : mid.Nodup := by
      obtain ⟨t, ht⟩ := hp₁
      have hnd1 := hrot_nd; rw [← ht] at hnd1
      exact (List.nodup_append.mp (List.nodup_append.mp hnd1).1).2.1
    have hsub_m : ∀ x ∈ mid, x ∈ rotateAfter (FD.cwFan v) (par v) := by
      obtain ⟨t, ht⟩ := hp₁
      intro x hx; rw [← ht]; simp [hx]
    have hms := hmid_spec mid hsub_m hnd_m
    refine ⟨cutVertsSpokesFuel C FD par C.n v mid, hms.1, hms.2, Or.inr ?_⟩
    rw [heq₁, cutVertsSpokesFuel_append]
    simp only [toRotList, List.map_append, prodRot_append, Rigid2D.apply_comp, Rigid2D.apply_inv_apply]
    exact heq₂

/-! ## 4. Right-Bank Dual Trail Existence (`exists_rightBank_trail`) -/

open Classical in
/-- Along any cut subtree rooted at `x` with `par x = p`, every vertex `z ∈ S_x` and every face `f`
incident to `z` is reachable from `f_R(x, p)` by an edge-simple dual trail `P` in `T*` whose
every edge `k ∈ P` belongs to `T*` (hence `k ≠ (x, p)`) and has at least one endpoint in `S_x`! -/
theorem exists_rightBank_trail
    (C : CapComplex) (FD : CapFanData C) (hFD : checkCapFanData C FD = true)
    (par : Fin C.n → Fin C.n) (Tstar : Finset C.EdgeIdx)
    (hrim : C.IsRimForest par)
    (hTconn : C.dualGraph.Connected Tstar)
    (hcompl : ∀ k : C.EdgeIdx,
      k ∉ Tstar ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1)
    (hdual : ∀ (u : Fin C.n), C.nRim ≤ u.val → ∀ (k₀ : C.EdgeIdx),
      (C.intEdges[k₀] = (u, par u) ∨ C.intEdges[k₀] = (par u, u)) →
      ∀ (P : List C.EdgeIdx), C.dualGraph.IsTrail Tstar (C.face1 k₀) (C.face2 k₀) P →
      ∀ k ∈ Tstar,
        (k ∈ P ↔
          (FinGraph.IsAncestor C.rimVerts par u C.intEdges[k].1 ↔
            ¬ FinGraph.IsAncestor C.rimVerts par u C.intEdges[k].2)))
    {x : Fin C.n} (hx : C.nRim ≤ x.val) :
    let E_ok : Finset C.EdgeIdx := Tstar.filter fun k =>
      FinGraph.IsAncestor C.rimVerts par x C.intEdges[k].1 ∨
      FinGraph.IsAncestor C.rimVerts par x C.intEdges[k].2
    ∀ (z : Fin C.n), C.nRim ≤ z.val → FinGraph.IsAncestor C.rimVerts par x z →
      ∀ (f : C.FaceIdx), memFace z C.faces[f] →
      ∃ f_anchor : C.FaceIdx, FD.dirEdgeFace (par x) x = some f_anchor ∧
      ∃ P : List C.EdgeIdx, C.dualGraph.IsTrail E_ok f_anchor f P := by
  classical
  intro E_ok
  have hFDspec := checkCapFanData_spec hFD
  have hfan_reach : ∀ (u : Fin C.n), C.nRim ≤ u.val → FinGraph.IsAncestor C.rimVerts par x u →
      ∀ (f₁ f₂ : C.FaceIdx), memFace u C.faces[f₁] → memFace u C.faces[f₂] →
      C.dualGraph.Reachable E_ok f₁ f₂ := by
    intro u hu hu_anc
    have hu_spec := hFDspec.1 u hu
    have hpu_mem : par u ∈ FD.cwFan u := (hu_spec.2.2.1 (par u)).mpr (hrim.2.1 u hu)
    have hspoke_reach : ∀ (s : Fin C.n), s ∈ rotateAfter (FD.cwFan u) (par u) →
        ∀ (k : C.EdgeIdx), (C.intEdges[k] = (u, s) ∨ C.intEdges[k] = (s, u)) →
        C.dualGraph.Reachable E_ok (C.face1 k) (C.face2 k) := by
      intro s hs_rot k hk_end
      by_cases hkT : k ∈ Tstar
      · have hkE : k ∈ E_ok := Finset.mem_filter.mpr ⟨hkT, by
          rcases hk_end with he | he <;> rw [he]
          · exact Or.inl hu_anc
          · exact Or.inr hu_anc⟩
        exact C.dualGraph.reachable_edge hkE
      · have hpar_eq := (hcompl k).mp hkT
        have hs_ne_pu : s ≠ par u := ((mem_rotateAfter_iff hu_spec.2.1 hpu_mem).mp hs_rot).2
        have hs_int : C.nRim ≤ s.val ∧ par s = u := by
          rcases hk_end with he | he <;> rw [he] at hpar_eq
          · rcases hpar_eq with h1 | h2
            · exact absurd h1.symm hs_ne_pu
            · by_cases hs' : C.nRim ≤ s.val
              · exact ⟨hs', h2⟩
              · exfalso; have hfix := hrim.1 s (Nat.lt_of_not_le hs'); rw [hfix] at h2
                exact C.primalGraph.loopless k (by change C.intEdges[k].1 = C.intEdges[k].2; rw [he, h2])
          · rcases hpar_eq with h1 | h2
            · by_cases hs' : C.nRim ≤ s.val
              · exact ⟨hs', h1⟩
              · exfalso; have hfix := hrim.1 s (Nat.lt_of_not_le hs'); rw [hfix] at h1
                exact C.primalGraph.loopless k (by change C.intEdges[k].1 = C.intEdges[k].2; rw [he, h1])
            · exact absurd h2.symm hs_ne_pu
        obtain ⟨P, hP⟩ := (C.dualGraph.reachable_iff_exists_trail Tstar (C.face1 k) (C.face2 k)).mp
          (hTconn (C.face1 k) (C.face2 k))
        have hP_sub : ∀ e ∈ P, e ∈ E_ok := by
          intro e heP
          have heT : e ∈ Tstar := hP.1.mem_edges heP
          have hk_s : C.intEdges[k] = (s, par s) ∨ C.intEdges[k] = (par s, s) := by
            rw [hs_int.2]; exact hk_end.symm
          have hiff := (hdual s hs_int.1 k hk_s P hP e heT).mp heP
          have htrans : ∀ w, FinGraph.IsAncestor C.rimVerts par s w →
              FinGraph.IsAncestor C.rimVerts par x w := fun w hw =>
            Relation.ReflTransGen.trans
              (Relation.ReflTransGen.tail hw ⟨by rw [C.mem_rimVerts]; omega, hs_int.2.symm⟩) hu_anc
          refine Finset.mem_filter.mpr ⟨heT, ?_⟩
          by_cases h1 : FinGraph.IsAncestor C.rimVerts par s C.intEdges[e].1
          · exact Or.inl (htrans _ h1)
          · exact Or.inr (htrans _ (by tauto))
        exact (hP.1.mem_iff_subset hP_sub).reachable
    have hto_entry : ∀ a ∈ FD.cwFan u, ∀ fa fu : C.FaceIdx,
        FD.dirEdgeFace a u = some fa → FD.dirEdgeFace (par u) u = some fu →
        C.dualGraph.Reachable E_ok fu fa := by
      intro a ha_fan fa fu hfa hfu
      have hwalk_list : ∀ (l : List (Fin C.n)) (s_prev : Fin C.n) (fp : C.FaceIdx),
          FD.dirEdgeFace s_prev u = some fp →
          (∀ s ∈ l, s ∈ rotateAfter (FD.cwFan u) (par u)) →
          (∀ ab ∈ cyclicPairsGo (par u) s_prev l, ab ∈ cyclicPairs (FD.cwFan u)) →
          ∀ s ∈ s_prev :: l, ∀ fs : C.FaceIdx, FD.dirEdgeFace s u = some fs →
            C.dualGraph.Reachable E_ok fp fs := by
        intro l; induction l with
        | nil =>
          intro s_prev fp hfp _ _ s hs fs hfs
          rw [List.mem_singleton.mp hs] at hfs
          have heq : fp = fs := Option.some.inj (hfp.symm.trans hfs)
          subst heq; exact C.dualGraph.reachable_refl E_ok fp
        | cons s_cur rest ih_l =>
          intro s_prev fp hfp hsub hcp s hs fs hfs
          rcases List.mem_cons.mp hs with rfl | hs_rest
          · have heq : fp = fs := Option.some.inj (hfp.symm.trans hfs)
            subst heq; exact C.dualGraph.reachable_refl E_ok fp
          · have hpair1 : (s_prev, s_cur) ∈ cyclicPairs (FD.cwFan u) :=
              hcp (s_prev, s_cur) (by simp [cyclicPairsGo])
            let s_next := rest.head?.getD (par u)
            have hpair2 : (s_cur, s_next) ∈ cyclicPairs (FD.cwFan u) := by
              apply hcp; cases rest <;> simp [cyclicPairsGo, s_next]
            obtain ⟨fcur, hfcur_def, hfcur_ct⟩ := hu_spec.2.2.2.1 (s_cur, s_next) hpair2
            have hfp_ct : isCyclicTriple C.faces[fp] s_prev u s_cur = true := by
              have h := (hu_spec.2.2.2.1 (s_prev, s_cur) hpair1).choose_spec
              exact (Option.some.inj (h.1.symm.trans hfp)) ▸ h.2
            have hs_cur_rot : s_cur ∈ rotateAfter (FD.cwFan u) (par u) := hsub s_cur (List.mem_cons_self ..)
            have hs_cur_fan : s_cur ∈ FD.cwFan u := ((mem_rotateAfter_iff hu_spec.2.1 hpu_mem).mp hs_cur_rot).1
            have hadj : primalAdj C.intEdges u s_cur := (hu_spec.2.2.1 s_cur).mp hs_cur_fan
            obtain ⟨k, hk_end⟩ : ∃ k : C.EdgeIdx, C.intEdges[k] = (u, s_cur) ∨ C.intEdges[k] = (s_cur, u) := by
              rcases hadj with h | h
              · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h; exact ⟨⟨k, hk⟩, Or.inl heq⟩
              · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h; exact ⟨⟨k, hk⟩, Or.inr heq⟩
            have hstep_r : C.dualGraph.Reachable E_ok fp fcur := by
              have h12 := hspoke_reach s_cur hs_cur_rot k hk_end
              have hfp_12 : fp = C.face1 k ∨ fp = C.face2 k := by
                rw [← C.edgeInFace_iff_eq_face1_or_face2 k fp]
                rcases hk_end with he | he <;> rw [he]
                · exact ⟨memFace_of_isCyclicTriple hfp_ct (Or.inr (Or.inl rfl)),
                         memFace_of_isCyclicTriple hfp_ct (Or.inr (Or.inr rfl))⟩
                · exact ⟨memFace_of_isCyclicTriple hfp_ct (Or.inr (Or.inr rfl)),
                         memFace_of_isCyclicTriple hfp_ct (Or.inr (Or.inl rfl))⟩
              have hfcur_12 : fcur = C.face1 k ∨ fcur = C.face2 k := by
                rw [← C.edgeInFace_iff_eq_face1_or_face2 k fcur]
                rcases hk_end with he | he <;> rw [he]
                · exact ⟨memFace_of_isCyclicTriple hfcur_ct (Or.inr (Or.inl rfl)),
                         memFace_of_isCyclicTriple hfcur_ct (Or.inl rfl)⟩
                · exact ⟨memFace_of_isCyclicTriple hfcur_ct (Or.inl rfl),
                         memFace_of_isCyclicTriple hfcur_ct (Or.inr (Or.inl rfl))⟩
              rcases hfp_12 with rfl | rfl <;> rcases hfcur_12 with rfl | rfl
              · exact C.dualGraph.reachable_refl E_ok _
              · exact h12
              · exact C.dualGraph.reachable_symm E_ok h12
              · exact C.dualGraph.reachable_refl E_ok _
            have hrest_r := ih_l s_cur fcur hfcur_def
              (fun y hy => hsub y (List.mem_cons_of_mem s_cur hy))
              (fun ab hab => hcp ab (List.mem_cons_of_mem _ hab))
              s hs_rest fs hfs
            exact C.dualGraph.reachable_trans E_ok hstep_r hrest_r
      have ha_mem : a ∈ par u :: rotateAfter (FD.cwFan u) (par u) :=
        (rotateAfter_perm_cons hpu_mem).symm.subset ha_fan
      exact hwalk_list (rotateAfter (FD.cwFan u) (par u)) (par u) fu hfu (fun _ hx => hx)
        (fun ab hab => (cyclicPairs_rotateAfter_perm hpu_mem).subset hab) a ha_mem fa hfa
    intro f₁ f₂ hf₁ hf₂
    obtain ⟨a₁, ha₁, hfa₁⟩ := CapFanData.exists_dirEdgeFace_of_memFace hFD hu hf₁
    obtain ⟨a₂, ha₂, hfa₂⟩ := CapFanData.exists_dirEdgeFace_of_memFace hFD hu hf₂
    obtain ⟨b, hb⟩ : ∃ b, (par u, b) ∈ cyclicPairs (FD.cwFan u) := by
      cases hrot : rotateAfter (FD.cwFan u) (par u) with
      | nil =>
        have hlen := (rotateAfter_perm_cons hpu_mem).length_eq
        have := hu_spec.1; rw [hrot] at hlen; simp at hlen; omega
      | cons b _ =>
        exact ⟨b, (cyclicPairs_rotateAfter_perm hpu_mem).subset (by simp [cyclicPairs, cyclicPairsGo, hrot])⟩
    obtain ⟨fu, hfu, _⟩ := hu_spec.2.2.2.1 (par u, b) hb
    exact C.dualGraph.reachable_trans E_ok
      (C.dualGraph.reachable_symm E_ok (hto_entry a₁ ha₁ f₁ fu hfa₁ hfu))
      (hto_entry a₂ ha₂ f₂ fu hfa₂ hfu)
  have hx_spec := hFDspec.1 x hx
  have hpx_mem : par x ∈ FD.cwFan x := (hx_spec.2.2.1 (par x)).mpr (hrim.2.1 x hx)
  obtain ⟨bx, hbx⟩ : ∃ b, (par x, b) ∈ cyclicPairs (FD.cwFan x) := by
    cases hrot : rotateAfter (FD.cwFan x) (par x) with
    | nil =>
      have hlen := (rotateAfter_perm_cons hpx_mem).length_eq
      have := hx_spec.1; rw [hrot] at hlen; simp at hlen; omega
    | cons b _ =>
      exact ⟨b, (cyclicPairs_rotateAfter_perm hpx_mem).subset (by simp [cyclicPairs, cyclicPairsGo, hrot])⟩
  obtain ⟨f_anchor, hfa_def, hfa_ct⟩ := hx_spec.2.2.2.1 (par x, bx) hbx
  have hfa_mem_x : memFace x C.faces[f_anchor] := memFace_of_isCyclicTriple hfa_ct (Or.inr (Or.inl rfl))
  have hreach_z : ∀ (z : Fin C.n), FinGraph.IsAncestor C.rimVerts par x z →
      C.nRim ≤ z.val → ∀ (f : C.FaceIdx), memFace z C.faces[f] →
      C.dualGraph.Reachable E_ok f_anchor f := by
    intro z hz
    induction hz using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro _ f hf
      exact hfan_reach x hx Relation.ReflTransGen.refl f_anchor f hfa_mem_x hf
    | @head a b hstep hbx_anc ih =>
      intro ha f hf
      rcases hstep with ⟨haR, rfl⟩
      have hb_int : C.nRim ≤ (par a).val := isAncestor_int_of_int hrim hx hbx_anc
      have hadj : primalAdj C.intEdges a (par a) := hrim.2.1 a ha
      obtain ⟨k, hk_end⟩ : ∃ k : C.EdgeIdx, C.intEdges[k] = (a, par a) ∨ C.intEdges[k] = (par a, a) := by
        rcases hadj with h | h
        · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h; exact ⟨⟨k, hk⟩, Or.inl heq⟩
        · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h; exact ⟨⟨k, hk⟩, Or.inr heq⟩
      let f_bridge := C.face1 k
      have hfb_mem : edgeInFace C.intEdges[k] C.faces[f_bridge] := C.face1_mem k
      have hfb_a : memFace a C.faces[f_bridge] := by
        rcases hk_end with he | he <;> rw [he] at hfb_mem
        · exact hfb_mem.1
        · exact hfb_mem.2
      have hfb_pa : memFace (par a) C.faces[f_bridge] := by
        rcases hk_end with he | he <;> rw [he] at hfb_mem
        · exact hfb_mem.2
        · exact hfb_mem.1
      have hr1 : C.dualGraph.Reachable E_ok f_anchor f_bridge := ih hb_int f_bridge hfb_pa
      have ha_anc : FinGraph.IsAncestor C.rimVerts par x a :=
        Relation.ReflTransGen.head ⟨haR, rfl⟩ hbx_anc
      have hr2 : C.dualGraph.Reachable E_ok f_bridge f := hfan_reach a ha ha_anc f_bridge f hfb_a hf
      exact C.dualGraph.reachable_trans E_ok hr1 hr2
  intro z hz hz_anc f hf
  obtain ⟨P, hP⟩ := (C.dualGraph.reachable_iff_exists_trail E_ok f_anchor f).mp (hreach_z z hz_anc hz f hf)
  exact ⟨f_anchor, hfa_def, P, hP⟩

/-! ## 5. Uncut Hinge-Chain Propagation (`hinge_state_step_propagate`, for `ext_edge`) -/

/-- State along an uncut hinge chain: current oriented face `(a, b, c)` and its reference 2D placement. -/
structure HingeState where
  a : E3
  b : E3
  c : E3
  pa : E2
  pb : E2
  pc : E2

/-- One step across one of the three directed edges of the current face (`edgeIdx : Fin 3`). -/
@[expose] noncomputable def HingeState.step (st : HingeState) (edgeIdx : Fin 3) (w' : E3) : HingeState :=
  match edgeIdx with
  | ⟨0, _⟩ => ⟨st.b, st.a, w', st.pb, st.pa, placeThird2D st.b st.a w' st.pb st.pa⟩
  | ⟨1, _⟩ => ⟨st.c, st.b, w', st.pc, st.pb, placeThird2D st.c st.b w' st.pc st.pb⟩
  | ⟨2, _⟩ => ⟨st.a, st.c, w', st.pa, st.pc, placeThird2D st.a st.c w' st.pa st.pc⟩

/-- Propagate a rigid relation `φ f_0 = Φ ∘ V_0` across one uncut hinge step! -/
theorem hinge_state_step_propagate
    {F : Finset (Finset E3)} {φ : Finset E3 → E3 → E2}
    (hdev : IsDevelopment F φ) (hno : ¬ Overlaps F φ)
    (Φ : Rigid2D) (st : HingeState) (edgeIdx : Fin 3) (w' : E3)
    (hf : ({st.a, st.b, st.c} : Finset E3) ∈ F)
    (hdet : 0 < det2 st.pa st.pb st.pc)
    (hφa : φ {st.a, st.b, st.c} st.a = Φ.apply st.pa)
    (hφb : φ {st.a, st.b, st.c} st.b = Φ.apply st.pb)
    (hφc : φ {st.a, st.b, st.c} st.c = Φ.apply st.pc)
    (hg : ({(st.step edgeIdx w').a, (st.step edgeIdx w').b, (st.step edgeIdx w').c} : Finset E3) ∈ F)
    (hne : ({st.a, st.b, st.c} : Finset E3) ≠
      {(st.step edgeIdx w').a, (st.step edgeIdx w').b, (st.step edgeIdx w').c})
    (hha : φ {st.a, st.b, st.c} (st.step edgeIdx w').a =
      φ {(st.step edgeIdx w').a, (st.step edgeIdx w').b, (st.step edgeIdx w').c} (st.step edgeIdx w').a)
    (hhb : φ {st.a, st.b, st.c} (st.step edgeIdx w').b =
      φ {(st.step edgeIdx w').a, (st.step edgeIdx w').b, (st.step edgeIdx w').c} (st.step edgeIdx w').b)
    (hL : 0 < dist (st.step edgeIdx w').a (st.step edgeIdx w').b)
    (hh' : 0 < triHeight3D (st.step edgeIdx w').a (st.step edgeIdx w').b (st.step edgeIdx w').c) :
    let st' := st.step edgeIdx w'
    0 < det2 st'.pa st'.pb st'.pc ∧
    φ {st'.a, st'.b, st'.c} st'.a = Φ.apply st'.pa ∧
    φ {st'.a, st'.b, st'.c} st'.b = Φ.apply st'.pb ∧
    φ {st'.a, st'.b, st'.c} st'.c = Φ.apply st'.pc := by
  have hcase : ∀ (u v w : E3) (pu pv pw : E2),
      ({st.a, st.b, st.c} : Finset E3) = {u, v, w} →
      0 < det2 pu pv pw →
      φ {u, v, w} u = Φ.apply pu → φ {u, v, w} v = Φ.apply pv → φ {u, v, w} w = Φ.apply pw →
      ({v, u, w'} : Finset E3) ∈ F →
      ({u, v, w} : Finset E3) ≠ {v, u, w'} →
      φ {u, v, w} v = φ {v, u, w'} v →
      φ {u, v, w} u = φ {v, u, w'} u →
      0 < dist v u → 0 < triHeight3D v u w' →
      0 < det2 pv pu (placeThird2D v u w' pv pu) ∧
      φ {v, u, w'} v = Φ.apply pv ∧
      φ {v, u, w'} u = Φ.apply pu ∧
      φ {v, u, w'} w' = Φ.apply (placeThird2D v u w' pv pu) := by
    intro u v w pu pv pw hfeq hd hpu hpv hpw hg' hne' hhv hhu hL' hht'
    have hprop := hinge_step_rigid_propagate hdev hno (hfeq ▸ hf) hg' hne' hhu hhv hL' hht' Φ hd hpu hpv hpw
    refine ⟨?_, hprop.2.1, hprop.2.2.1, hprop.2.2.2⟩
    have := hprop.1
    rw [hprop.2.1, hprop.2.2.1, hprop.2.2.2, Φ.det2_apply] at this
    exact this
  fin_cases edgeIdx
  · dsimp only [HingeState.step] at hg hne hha hhb hL hh' ⊢
    exact hcase st.a st.b st.c st.pa st.pb st.pc rfl hdet hφa hφb hφc hg hne hha hhb hL hh'
  · dsimp only [HingeState.step] at hg hne hha hhb hL hh' ⊢
    have hfeq : ({st.a, st.b, st.c} : Finset E3) = {st.b, st.c, st.a} := by ext z; simp [or_left_comm, or_comm]
    exact hcase st.b st.c st.a st.pb st.pc st.pa hfeq (by rw [← det2_cyclic]; exact hdet)
      (hfeq ▸ hφb) (hfeq ▸ hφc) (hfeq ▸ hφa) hg (hfeq ▸ hne) (hfeq ▸ hha) (hfeq ▸ hhb) hL hh'
  · dsimp only [HingeState.step] at hg hne hha hhb hL hh' ⊢
    have hfeq : ({st.a, st.b, st.c} : Finset E3) = {st.c, st.a, st.b} := by ext z; simp [or_left_comm, or_comm]
    exact hcase st.c st.a st.b st.pc st.pa st.pb hfeq (by rw [det2_cyclic]; exact hdet)
      (hfeq ▸ hφc) (hfeq ▸ hφa) (hfeq ▸ hφb) hg (hfeq ▸ hne) (hfeq ▸ hha) (hfeq ▸ hhb) hL hh'

end Durer.Finite3DCapBridge

end
