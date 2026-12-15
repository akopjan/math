module

public import Durer.Defs
public import Durer.Forest.Graph
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

public section

/-!
# Universal Non-Stacked Disk Cut-Forest Duality, 4-Cap Tetrahedron Pigeonhole, and 2-Cap Lens Reduction

This module proves three completely general, topology-agnostic combinatorial theorems for
edge unfoldings of triangulated convex polyhedra (including zero-degree-3 caps with `min_deg ≥ 4`
and arbitrary rim sizes `nRim ≥ 3`):

1. **Part 1 — `ZMod 2` Cut-Cycle Duality & Rim-Rooted Spanning Forests (`cap_rimForest_of_connected_dual`,
   `cap_rimForest_of_isConnected`)**:
   For ANY triangulated disk `CapComplex` and ANY subset `H` of interior edges whose dual graph is
   connected, there exist a dual spanning tree `T* ⊆ H` and a rim-rooted spanning forest `par` of
   the primal vertices whose cut edges are precisely `E_int \ T*`, AND for every interior vertex `x`
   with cut edge `k₀ = {x, par x}`, an edge `k ∈ T*` lies on the unique dual trail in `T*` between
   the two faces of `k₀` iff `k` has exactly one endpoint in the cut subtree `S_x`.

2. **Part 2 — 4-Cap Regular Tetrahedron Pigeonhole (`tet_exists_connected_cap`)**:
   In ANY connected development of a 4-cap closed polyhedron whose caps meet across at most `6`
   inter-cap edges, at least one of the 4 caps is internally connected.

3. **Part 3 — 2-Cap Lens 5-Case Dual-Tree Theorem (`triRimCap_twoPieceForest_of_two_components`,
   `lens_five_case_reduction`)**:
   In ANY connected development of a 2-cap lens sharing `3` rim edges, either the upper cap is
   internally connected, or the lower cap is internally connected, or both caps have exactly `2`
   dual components, all `3` rim edges are hinged, and the lower cap admits a 2-piece spanning forest
   bridging a unique rim edge `t₀ ∈ Fin 3` such that every cut edge off the bridge has both incident
   faces in the same hinged dual component of the lower cap.
-/

namespace Durer

/-! ## Part 1: Combinatorial Triangulated Disk Cap (`CapComplex`) & `ZMod 2` Duality -/

/-- Vertex membership in a combinatorial triangle `(a, b, c)`. -/
@[expose] def memFace {n : ℕ} (v : Fin n) (f : Fin n × Fin n × Fin n) : Prop :=
  v = f.1 ∨ v = f.2.1 ∨ v = f.2.2

/-- Vertex membership in an unordered combinatorial edge `(u, v)`. -/
@[expose] def memEdge {n : ℕ} (v : Fin n) (e : Fin n × Fin n) : Prop :=
  v = e.1 ∨ v = e.2

/-- Edge membership in a combinatorial triangle `f`. -/
@[expose] def edgeInFace {n : ℕ} (e : Fin n × Fin n) (f : Fin n × Fin n × Fin n) : Prop :=
  memFace e.1 f ∧ memFace e.2 f

/-- Primal adjacency along `intEdges`. -/
@[expose] def primalAdj {n : ℕ} (intEdges : List (Fin n × Fin n)) (u v : Fin n) : Prop :=
  (u, v) ∈ intEdges ∨ (v, u) ∈ intEdges

/-- Dual adjacency between faces sharing an edge in `intEdges`. -/
@[expose] def dualAdj {n : ℕ} (faces : List (Fin n × Fin n × Fin n))
    (intEdges : List (Fin n × Fin n)) (i j : Fin faces.length) : Prop :=
  i ≠ j ∧ ∃ e ∈ intEdges, edgeInFace e faces[i] ∧ edgeInFace e faces[j]

instance instDecidableMemFace {n : ℕ} (v : Fin n) (f : Fin n × Fin n × Fin n) :
    Decidable (memFace v f) := by
  unfold memFace; infer_instance

instance instDecidableMemEdge {n : ℕ} (v : Fin n) (e : Fin n × Fin n) :
    Decidable (memEdge v e) := by
  unfold memEdge; infer_instance

instance instDecidableEdgeInFace {n : ℕ} (e : Fin n × Fin n) (f : Fin n × Fin n × Fin n) :
    Decidable (edgeInFace e f) := by
  unfold edgeInFace; infer_instance

/-- Certificate-based proof of interior-to-rim connectivity (O(n) checkable via BFS rank). -/
theorem int_connected_to_rim_of_rank {n nRim : ℕ} (intEdges : List (Fin n × Fin n))
    (rank : Fin n → ℕ)
    (hstep : ∀ v : Fin n, nRim ≤ v.val →
      ∃ w : Fin n, primalAdj intEdges v w ∧ (w.val < nRim ∨ rank w < rank v)) :
    ∀ v : Fin n, ∃ r : Fin n, r.val < nRim ∧ Relation.ReflTransGen (primalAdj intEdges) v r := by
  suffices ∀ d (v : Fin n), rank v = d →
      ∃ r : Fin n, r.val < nRim ∧ Relation.ReflTransGen (primalAdj intEdges) v r from
    fun v => this (rank v) v rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro v hrv
    by_cases hv : v.val < nRim
    · exact ⟨v, hv, Relation.ReflTransGen.refl⟩
    · obtain ⟨w, hadj, hw⟩ := hstep v (Nat.le_of_not_lt hv)
      rcases hw with hwrim | hlt
      · exact ⟨w, hwrim, Relation.ReflTransGen.single hadj⟩
      · obtain ⟨r, hr, hpath⟩ := ih (rank w) (by omega) w rfl
        exact ⟨r, hr, Relation.ReflTransGen.head hadj hpath⟩

/-- Certificate-based proof of dual connectivity (O(m) checkable via BFS rank). -/
theorem dual_connected_of_rank {n : ℕ} (faces : List (Fin n × Fin n × Fin n))
    (intEdges : List (Fin n × Fin n)) (root : Fin faces.length) (rank : Fin faces.length → ℕ)
    (hstep : ∀ i : Fin faces.length, i ≠ root →
      ∃ j : Fin faces.length, dualAdj faces intEdges i j ∧ rank j < rank i) :
    ∀ i j : Fin faces.length, Relation.ReflTransGen (dualAdj faces intEdges) i j := by
  have hsym : ∀ i j, dualAdj faces intEdges i j → dualAdj faces intEdges j i := by
    intro i j ⟨hne, e, he, hi, hj⟩
    exact ⟨hne.symm, e, he, hj, hi⟩
  have hto_root : ∀ d (i : Fin faces.length), rank i = d →
      Relation.ReflTransGen (dualAdj faces intEdges) i root := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i hri
      by_cases hi : i = root
      · subst hi; exact Relation.ReflTransGen.refl
      · obtain ⟨j, hadj, hlt⟩ := hstep i hi
        exact Relation.ReflTransGen.head hadj (ih (rank j) (by omega) j rfl)
  have hrev : ∀ a b : Fin faces.length,
      Relation.ReflTransGen (dualAdj faces intEdges) a b →
      Relation.ReflTransGen (dualAdj faces intEdges) b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hxy ih => exact Relation.ReflTransGen.head (hsym _ _ hxy) ih
  intro i j
  exact Relation.ReflTransGen.trans (hto_root (rank i) i rfl) (hrev _ _ (hto_root (rank j) j rfl))

/-- A combinatorial triangulated disk cap with `n` vertices (`0 .. nRim - 1` on the rim,
`nRim .. n - 1` in the interior), triangular faces `faces`, and canonical unordered interior
edges `intEdges`, satisfying the 4 combinatorial disk hypotheses. -/
structure CapComplex where
  n : ℕ
  nRim : ℕ
  faces : List (Fin n × Fin n × Fin n)
  intEdges : List (Fin n × Fin n)
  nRim_ge : 3 ≤ nRim
  nRim_le : nRim ≤ n
  faces_nonempty : 0 < faces.length
  euler : intEdges.length = (n - nRim) + faces.length - 1
  intEdges_lt : ∀ e ∈ intEdges, e.1 < e.2
  intEdges_nodup : intEdges.Nodup
  edge_two_faces : ∀ k : Fin intEdges.length,
    (Finset.univ.filter fun i : Fin faces.length => edgeInFace intEdges[k] faces[i]).card = 2
  intVert_two_edges_in_face : ∀ (i : Fin faces.length) (v : Fin n),
    nRim ≤ v.val → memFace v faces[i] →
    (Finset.univ.filter fun k : Fin intEdges.length =>
      memEdge v intEdges[k] ∧ edgeInFace intEdges[k] faces[i]).card = 2
  int_connected_to_rim : ∀ v : Fin n, ∃ r : Fin n,
    r.val < nRim ∧ Relation.ReflTransGen (primalAdj intEdges) v r
  dual_connected : ∀ i j : Fin faces.length,
    Relation.ReflTransGen (dualAdj faces intEdges) i j

namespace CapComplex

/-- Face index type of a cap complex. -/
abbrev FaceIdx (C : CapComplex) : Type := Fin C.faces.length

/-- Interior-edge index type of a cap complex. -/
abbrev EdgeIdx (C : CapComplex) : Type := Fin C.intEdges.length

/-- Interior vertex subtype of a cap complex. -/
abbrev IntVert (C : CapComplex) : Type := {v : Fin C.n // C.nRim ≤ v.val}

/-- Rim vertex finset of a cap complex. -/
@[expose] def rimVerts (C : CapComplex) : Finset (Fin C.n) :=
  Finset.univ.filter fun v : Fin C.n => v.val < C.nRim

theorem mem_rimVerts (C : CapComplex) (v : Fin C.n) :
    v ∈ C.rimVerts ↔ v.val < C.nRim := by
  simp [rimVerts]

theorem card_rimVerts (C : CapComplex) : C.rimVerts.card = C.nRim := by
  have hbij : C.rimVerts = (Finset.univ : Finset (Fin C.nRim)).image
      (fun r : Fin C.nRim => (⟨r.val, lt_of_lt_of_le r.isLt C.nRim_le⟩ : Fin C.n)) := by
    ext v
    simp only [rimVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hv; exact ⟨⟨v.val, hv⟩, Fin.ext rfl⟩
    · rintro ⟨r, rfl⟩; exact r.isLt
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro a b h
    exact Fin.ext (by simpa using congr_arg Fin.val h)

theorem card_intVert (C : CapComplex) : Fintype.card C.IntVert = C.n - C.nRim := by
  have hcompl : Fintype.card {v : Fin C.n // ¬ v.val < C.nRim} =
      Fintype.card (Fin C.n) - Fintype.card {v : Fin C.n // v.val < C.nRim} :=
    Fintype.card_subtype_compl (fun v : Fin C.n => v.val < C.nRim)
  have hrim : Fintype.card {v : Fin C.n // v.val < C.nRim} = C.nRim := by
    rw [Fintype.card_subtype]
    exact C.card_rimVerts
  have heq : Fintype.card C.IntVert = Fintype.card {v : Fin C.n // ¬ v.val < C.nRim} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ => not_lt.symm)
  rw [heq, hcompl, Fintype.card_fin, hrim]

/-- The 2-element finset of faces incident to interior edge `k`. -/
@[expose] def facesOfEdge (C : CapComplex) (k : C.EdgeIdx) : Finset C.FaceIdx :=
  Finset.univ.filter fun i : C.FaceIdx => edgeInFace C.intEdges[k] C.faces[i]

theorem card_facesOfEdge (C : CapComplex) (k : C.EdgeIdx) :
    (C.facesOfEdge k).card = 2 :=
  C.edge_two_faces k

theorem facesOfEdge_nonempty (C : CapComplex) (k : C.EdgeIdx) :
    (C.facesOfEdge k).Nonempty :=
  Finset.card_pos.mp (by rw [C.card_facesOfEdge k]; omega)

/-- The smaller of the two face indices incident to interior edge `k`. -/
@[expose] def face1 (C : CapComplex) (k : C.EdgeIdx) : C.FaceIdx :=
  (C.facesOfEdge k).min' (C.facesOfEdge_nonempty k)

/-- The larger of the two face indices incident to interior edge `k`. -/
@[expose] def face2 (C : CapComplex) (k : C.EdgeIdx) : C.FaceIdx :=
  (C.facesOfEdge k).max' (C.facesOfEdge_nonempty k)

theorem face1_mem (C : CapComplex) (k : C.EdgeIdx) :
    edgeInFace C.intEdges[k] C.faces[C.face1 k] :=
  (Finset.mem_filter.mp (Finset.min'_mem (C.facesOfEdge k) (C.facesOfEdge_nonempty k))).2

theorem face2_mem (C : CapComplex) (k : C.EdgeIdx) :
    edgeInFace C.intEdges[k] C.faces[C.face2 k] :=
  (Finset.mem_filter.mp (Finset.max'_mem (C.facesOfEdge k) (C.facesOfEdge_nonempty k))).2

theorem face1_lt_face2 (C : CapComplex) (k : C.EdgeIdx) :
    C.face1 k < C.face2 k := by
  have hle : C.face1 k ≤ C.face2 k :=
    Finset.min'_le _ _ (Finset.max'_mem _ _)
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hsub : C.facesOfEdge k ⊆ {C.face1 k} := by
    intro i hi
    have h1 : C.face1 k ≤ i := Finset.min'_le _ i hi
    have h2 : i ≤ C.face2 k := Finset.le_max' _ i hi
    rw [← heq] at h2
    exact Finset.mem_singleton.mpr (le_antisymm h2 h1)
  have hcard : (C.facesOfEdge k).card ≤ 1 := by
    calc (C.facesOfEdge k).card ≤ ({C.face1 k} : Finset C.FaceIdx).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
  rw [C.card_facesOfEdge k] at hcard
  omega

theorem face1_ne_face2 (C : CapComplex) (k : C.EdgeIdx) :
    C.face1 k ≠ C.face2 k :=
  ne_of_lt (C.face1_lt_face2 k)

theorem facesOfEdge_eq_pair (C : CapComplex) (k : C.EdgeIdx) :
    C.facesOfEdge k = {C.face1 k, C.face2 k} := by
  have hsub : ({C.face1 k, C.face2 k} : Finset C.FaceIdx) ⊆ C.facesOfEdge k := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact Finset.min'_mem _ _
    · rw [Finset.mem_singleton.mp hi']
      exact Finset.max'_mem _ _
  have hcard : ({C.face1 k, C.face2 k} : Finset C.FaceIdx).card = (C.facesOfEdge k).card := by
    rw [Finset.card_pair (C.face1_ne_face2 k), C.card_facesOfEdge k]
  exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)).symm

theorem edgeInFace_iff_eq_face1_or_face2 (C : CapComplex) (k : C.EdgeIdx) (i : C.FaceIdx) :
    edgeInFace C.intEdges[k] C.faces[i] ↔ i = C.face1 k ∨ i = C.face2 k := by
  have hmem : i ∈ C.facesOfEdge k ↔ edgeInFace C.intEdges[k] C.faces[i] := by
    simp [facesOfEdge]
  rw [← hmem, C.facesOfEdge_eq_pair k, Finset.mem_insert, Finset.mem_singleton]

/-- Primal graph `(Fin C.n, C.intEdges)`. -/
@[expose] def primalGraph (C : CapComplex) : FinGraph (Fin C.n) C.EdgeIdx where
  endpts k := C.intEdges[k]
  loopless k := ne_of_lt (C.intEdges_lt _ (List.getElem_mem k.isLt))

/-- Dual graph `(C.FaceIdx, C.intEdges)` connecting `face1 k` and `face2 k`. -/
@[expose] def dualGraph (C : CapComplex) : FinGraph C.FaceIdx C.EdgeIdx where
  endpts k := (C.face1 k, C.face2 k)
  loopless k := C.face1_ne_face2 k

/-- Unique edge-index lookup: since `intEdges` is `Nodup` and ordered `e.1 < e.2`,
at most one interior edge connects any two vertices `u, v`. -/
theorem edgeIdx_unique (C : CapComplex) {k₁ k₂ : C.EdgeIdx}
    (h : C.intEdges[k₁] = C.intEdges[k₂] ∨
         (C.intEdges[k₁].1 = C.intEdges[k₂].2 ∧ C.intEdges[k₁].2 = C.intEdges[k₂].1)) :
    k₁ = k₂ := by
  rcases h with heq | ⟨h1, h2⟩
  · exact Fin.ext ((List.Nodup.getElem_inj_iff C.intEdges_nodup).mp heq)
  · have hlt1 : C.intEdges[k₁].1 < C.intEdges[k₁].2 := C.intEdges_lt _ (List.getElem_mem k₁.isLt)
    have hlt2 : C.intEdges[k₂].1 < C.intEdges[k₂].2 := C.intEdges_lt _ (List.getElem_mem k₂.isLt)
    rw [h1, h2] at hlt1
    exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)

/-! ### `ZMod 2` Incidence Matrices & Rank-Nullity Duality (`range ∂ = ker δᵀ`) -/

/-- Vertex-edge incidence matrix over `ZMod 2`: `incVE k v = 1` iff `v ∈ e_k`. -/
@[expose] def incVE (C : CapComplex) : Matrix C.EdgeIdx C.IntVert (ZMod 2) :=
  fun k v => if memEdge v.1 C.intEdges[k] then 1 else 0

/-- Edge-face incidence matrix over `ZMod 2`: `incEF k i = 1` iff `e_k ⊆ f_i`. -/
@[expose] def incEF (C : CapComplex) : Matrix C.EdgeIdx C.FaceIdx (ZMod 2) :=
  fun k i => if edgeInFace C.intEdges[k] C.faces[i] then 1 else 0

/-- Vertex coboundary `δ : (IntVert → ZMod 2) →ₗ[ZMod 2] (EdgeIdx → ZMod 2)`. -/
@[expose] def delta (C : CapComplex) : (C.IntVert → ZMod 2) →ₗ[ZMod 2] (C.EdgeIdx → ZMod 2) :=
  C.incVE.mulVecLin

/-- Edge-vertex boundary `δᵀ : (EdgeIdx → ZMod 2) →ₗ[ZMod 2] (IntVert → ZMod 2)`. -/
@[expose] def deltaT (C : CapComplex) : (C.EdgeIdx → ZMod 2) →ₗ[ZMod 2] (C.IntVert → ZMod 2) :=
  C.incVE.transpose.mulVecLin

/-- Face boundary `∂ : (FaceIdx → ZMod 2) →ₗ[ZMod 2] (EdgeIdx → ZMod 2)`. -/
@[expose] def boundary (C : CapComplex) : (C.FaceIdx → ZMod 2) →ₗ[ZMod 2] (C.EdgeIdx → ZMod 2) :=
  C.incEF.mulVecLin

/-- Dual edge-face boundary `∂ᵀ : (EdgeIdx → ZMod 2) →ₗ[ZMod 2] (FaceIdx → ZMod 2)`. -/
@[expose] def coboundary (C : CapComplex) : (C.EdgeIdx → ZMod 2) →ₗ[ZMod 2] (C.FaceIdx → ZMod 2) :=
  C.incEF.transpose.mulVecLin

/-- Extend a function on interior vertices to `Fin C.n` by `0` on rim vertices. -/
@[expose] def extZero (C : CapComplex) (f : C.IntVert → ZMod 2) (v : Fin C.n) : ZMod 2 :=
  if hv : C.nRim ≤ v.val then f ⟨v, hv⟩ else 0

theorem delta_apply (C : CapComplex) (f : C.IntVert → ZMod 2) (k : C.EdgeIdx) :
    C.delta f k = C.extZero f C.intEdges[k].1 + C.extZero f C.intEdges[k].2 := by
  change (∑ v : C.IntVert, C.incVE k v * f v) = _
  have hne : C.intEdges[k].1 ≠ C.intEdges[k].2 := ne_of_lt (C.intEdges_lt _ (List.getElem_mem k.isLt))
  have hterm : ∀ v : C.IntVert, C.incVE k v * f v =
      (if v.1 = C.intEdges[k].1 then f v else 0) + (if v.1 = C.intEdges[k].2 then f v else 0) := by
    intro v
    simp only [incVE, memEdge]
    split_ifs <;> first | (simp; done) | (exfalso; grind)
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsingle : ∀ u : Fin C.n,
      (∑ v : C.IntVert, if v.1 = u then f v else 0) = C.extZero f u := by
    intro u
    by_cases hu : C.nRim ≤ u.val
    · rw [Finset.sum_eq_single (⟨u, hu⟩ : C.IntVert)]
      · simp [extZero, hu]
      · intro v _ hvne
        have : v.1 ≠ u := fun h => hvne (Subtype.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [extZero, hu, ↓reduceDIte]
      apply Finset.sum_eq_zero
      intro v _
      have : v.1 ≠ u := fun h => hu (h ▸ v.2)
      simp [this]
  rw [hsingle C.intEdges[k].1, hsingle C.intEdges[k].2]

theorem delta_injective (C : CapComplex) : Function.Injective C.delta := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hstep : ∀ u v : Fin C.n, primalAdj C.intEdges u v → C.extZero f u = C.extZero f v := by
    intro u v hadj
    have hsum : C.extZero f u + C.extZero f v = 0 := by
      rcases hadj with h | h
      · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h
        have h0 := congr_fun hf ⟨k, hk⟩
        rw [C.delta_apply f ⟨k, hk⟩] at h0
        simpa [heq] using h0
      · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h
        have h0 := congr_fun hf ⟨k, hk⟩
        rw [C.delta_apply f ⟨k, hk⟩, add_comm] at h0
        simpa [heq] using h0
    have hadd := congr_arg (· + C.extZero f v) hsum
    simp only [zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero] at hadd
    exact hadd
  have hreach : ∀ u v : Fin C.n, Relation.ReflTransGen (primalAdj C.intEdges) u v →
      C.extZero f u = C.extZero f v := by
    intro u v h
    induction h with
    | refl => rfl
    | tail _ hxy ih => exact ih.trans (hstep _ _ hxy)
  funext v
  obtain ⟨r, hr, hpath⟩ := C.int_connected_to_rim v.1
  have heq := hreach v.1 r hpath
  have hrim : C.extZero f r = 0 := by
    have : ¬ C.nRim ≤ r.val := not_le.mpr hr
    simp [extZero, this]
  have hv : C.extZero f v.1 = f v := by simp [extZero, v.2]
  change f v = 0
  rw [← hv, heq, hrim]

theorem boundary_apply (C : CapComplex) (a : C.FaceIdx → ZMod 2) (k : C.EdgeIdx) :
    C.boundary a k = a (C.face1 k) + a (C.face2 k) := by
  change (∑ i : C.FaceIdx, C.incEF k i * a i) = _
  have hne : C.face1 k ≠ C.face2 k := C.face1_ne_face2 k
  have hterm : ∀ i : C.FaceIdx, C.incEF k i * a i =
      (if i = C.face1 k then a i else 0) + (if i = C.face2 k then a i else 0) := by
    intro i
    simp only [incEF, C.edgeInFace_iff_eq_face1_or_face2 k i]
    split_ifs <;> first | (simp; done) | (exfalso; grind)
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

theorem ker_boundary_eq_span_const (C : CapComplex) :
    LinearMap.ker C.boundary = Submodule.span (ZMod 2) {fun _ : C.FaceIdx => (1 : ZMod 2)} := by
  ext a
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro ha
    have hstep : ∀ i j : C.FaceIdx, dualAdj C.faces C.intEdges i j → a i = a j := by
      intro i j ⟨hne, e, he, hi, hj⟩
      obtain ⟨k, hk, heq⟩ := List.getElem_of_mem he
      have hi' : edgeInFace C.intEdges[(⟨k, hk⟩ : C.EdgeIdx)] C.faces[i] := by simpa [heq] using hi
      have hj' : edgeInFace C.intEdges[(⟨k, hk⟩ : C.EdgeIdx)] C.faces[j] := by simpa [heq] using hj
      rw [C.edgeInFace_iff_eq_face1_or_face2] at hi' hj'
      have h0 := congr_fun ha ⟨k, hk⟩
      rw [C.boundary_apply a ⟨k, hk⟩] at h0
      have h12 : a (C.face1 ⟨k, hk⟩) = a (C.face2 ⟨k, hk⟩) := by
        have := congr_arg (· + a (C.face2 ⟨k, hk⟩)) h0
        simpa [add_assoc, CharTwo.add_self_eq_zero] using this
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
      · rfl
      · exact h12
      · exact h12.symm
      · rfl
    have hconst : ∀ i j : C.FaceIdx, a i = a j := by
      intro i j
      have h := C.dual_connected i j
      induction h with
      | refl => rfl
      | tail _ hxy ih => exact ih.trans (hstep _ _ hxy)
    let i₀ : C.FaceIdx := ⟨0, C.faces_nonempty⟩
    refine ⟨a i₀, ?_⟩
    funext i
    simp [hconst i₀ i]
  · rintro ⟨c, rfl⟩
    funext k
    rw [C.boundary_apply]
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    exact CharTwo.add_self_eq_zero c

theorem finrank_range_boundary (C : CapComplex) :
    Module.finrank (ZMod 2) (LinearMap.range C.boundary) = C.faces.length - 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : (fun _ : C.FaceIdx => (1 : ZMod 2)) ≠ 0 := by
    intro h
    have := congr_fun h ⟨0, C.faces_nonempty⟩
    exact one_ne_zero this
  have hker : Module.finrank (ZMod 2) (LinearMap.ker C.boundary) = 1 := by
    rw [C.ker_boundary_eq_span_const, finrank_span_singleton hne]
  have hrn := LinearMap.finrank_range_add_finrank_ker C.boundary
  rw [Module.finrank_pi, Fintype.card_fin, hker] at hrn
  omega

theorem finrank_ker_deltaT (C : CapComplex) :
    Module.finrank (ZMod 2) (LinearMap.ker C.deltaT) = C.faces.length - 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hrank_delta : C.incVE.rank = C.n - C.nRim := by
    unfold Matrix.rank
    change Module.finrank (ZMod 2) (LinearMap.range C.delta) = C.n - C.nRim
    rw [LinearMap.finrank_range_of_inj C.delta_injective, Module.finrank_pi, C.card_intVert]
  have hrank_T : Module.finrank (ZMod 2) (LinearMap.range C.deltaT) = C.n - C.nRim := by
    change C.incVE.transpose.rank = C.n - C.nRim
    rw [Matrix.rank_transpose, hrank_delta]
  have hrn := LinearMap.finrank_range_add_finrank_ker C.deltaT
  rw [Module.finrank_pi, Fintype.card_fin, hrank_T, C.euler] at hrn
  omega

/-- Key incidence cancellation in `ZMod 2`: every interior vertex `v` belongs to `0` or `2`
interior edges of any face `i`, so `∑ k, incVE k v * incEF k i = 0`. -/
theorem sum_incVE_mul_incEF (C : CapComplex) (v : C.IntVert) (i : C.FaceIdx) :
    ∑ k : C.EdgeIdx, C.incVE k v * C.incEF k i = 0 := by
  have hterm : ∀ k : C.EdgeIdx, C.incVE k v * C.incEF k i =
      if memEdge v.1 C.intEdges[k] ∧ edgeInFace C.intEdges[k] C.faces[i] then (1 : ZMod 2) else 0 := by
    intro k
    simp only [incVE, incEF]
    split_ifs <;> simp_all
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases hv : memFace v.1 C.faces[i]
  · rw [C.intVert_two_edges_in_face i v.1 v.2 hv]
    decide
  · have hempty : (Finset.univ.filter fun k : C.EdgeIdx =>
        memEdge v.1 C.intEdges[k] ∧ edgeInFace C.intEdges[k] C.faces[i]) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hmem, h1, h2⟩
      rcases hmem with h | h
      · exact hv (h ▸ h1)
      · exact hv (h ▸ h2)
    rw [hempty, Finset.card_empty]
    simp

theorem deltaT_comp_boundary (C : CapComplex) :
    C.deltaT.comp C.boundary = 0 := by
  apply LinearMap.ext; intro a; funext v
  change (∑ k : C.EdgeIdx, C.incVE k v * (∑ i : C.FaceIdx, C.incEF k i * a i)) = 0
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  have : (∑ k : C.EdgeIdx, C.incVE k v * (C.incEF k i * a i)) =
      (∑ k : C.EdgeIdx, C.incVE k v * C.incEF k i) * a i := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
  rw [this, C.sum_incVE_mul_incEF v i, zero_mul]

theorem coboundary_comp_delta (C : CapComplex) :
    C.coboundary.comp C.delta = 0 := by
  apply LinearMap.ext; intro f; funext i
  change (∑ k : C.EdgeIdx, C.incEF k i * (∑ v : C.IntVert, C.incVE k v * f v)) = 0
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro v _
  have : (∑ k : C.EdgeIdx, C.incEF k i * (C.incVE k v * f v)) =
      (∑ k : C.EdgeIdx, C.incVE k v * C.incEF k i) * f v := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [this, C.sum_incVE_mul_incEF v i, zero_mul]

/-- **Exactness of the `ZMod 2` Disk Chain Complex**: `range ∂ = ker δᵀ`. -/
theorem range_boundary_eq_ker_deltaT (C : CapComplex) :
    LinearMap.range C.boundary = LinearMap.ker C.deltaT := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : LinearMap.range C.boundary ≤ LinearMap.ker C.deltaT := by
    rintro _ ⟨a, rfl⟩
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun C.deltaT_comp_boundary a
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [C.finrank_range_boundary, C.finrank_ker_deltaT])

/-- Core cut-tree lemma: any `γ ∈ ker δᵀ` vanishing on a connected dual subgraph `T` is `0`. -/
theorem eq_zero_of_mem_ker_deltaT_of_dual_connected (C : CapComplex) {T : Finset C.EdgeIdx}
    (hTconn : C.dualGraph.Connected T) {γ : C.EdgeIdx → ZMod 2}
    (hker : γ ∈ LinearMap.ker C.deltaT) (hzeroT : ∀ k ∈ T, γ k = 0) :
    γ = 0 := by
  rw [← C.range_boundary_eq_ker_deltaT] at hker
  rcases hker with ⟨a, rfl⟩
  have hstep : ∀ i j : C.FaceIdx, C.dualGraph.adj T i j → a i = a j := by
    intro i j ⟨k, hkT, hend⟩
    have h0 : C.boundary a k = 0 := hzeroT k hkT
    rw [C.boundary_apply] at h0
    have h12 : a (C.face1 k) = a (C.face2 k) := by
      have := congr_arg (· + a (C.face2 k)) h0
      simpa [add_assoc, CharTwo.add_self_eq_zero] using this
    rcases hend with h | h
    · have hi : C.face1 k = i := (Prod.mk.inj h).1
      have hj : C.face2 k = j := (Prod.mk.inj h).2
      rw [← hi, ← hj]; exact h12
    · have hi : C.face2 k = i := (Prod.mk.inj h).2
      have hj : C.face1 k = j := (Prod.mk.inj h).1
      rw [← hi, ← hj]; exact h12.symm
  have hconst : ∀ i j : C.FaceIdx, a i = a j := by
    intro i j
    have h := hTconn i j
    induction h with
    | refl => rfl
    | tail _ hxy ih => exact ih.trans (hstep _ _ hxy)
  funext k
  rw [C.boundary_apply, hconst (C.face1 k) (C.face2 k)]
  exact CharTwo.add_self_eq_zero _

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

/-- Helper: rewriting `deltaT γ v` as a vertex-degree sum in `primalGraph`. -/
theorem deltaT_apply_eq_sum (C : CapComplex) (γ : C.EdgeIdx → ZMod 2) (v : C.IntVert) :
    C.deltaT γ v = ∑ k : C.EdgeIdx,
      if v.1 = (C.primalGraph.endpts k).1 ∨ v.1 = (C.primalGraph.endpts k).2 then γ k else 0 := by
  change (∑ k : C.EdgeIdx, C.incVE.transpose v k * γ k) = _
  refine Finset.sum_congr rfl fun k _ => ?_
  change (if v.1 = C.intEdges[k].1 ∨ v.1 = C.intEdges[k].2 then (1 : ZMod 2) else 0) * γ k =
    if v.1 = C.intEdges[k].1 ∨ v.1 = C.intEdges[k].2 then γ k else 0
  by_cases h : v.1 = C.intEdges[k].1 ∨ v.1 = C.intEdges[k].2 <;> simp only [h, ↓reduceIte, one_mul, zero_mul]

/-- Helper: rewriting `coboundary γ i` as a dual-vertex-degree sum in `dualGraph`. -/
theorem coboundary_apply_eq_sum (C : CapComplex) (γ : C.EdgeIdx → ZMod 2) (i : C.FaceIdx) :
    C.coboundary γ i = ∑ k : C.EdgeIdx,
      if i = (C.dualGraph.endpts k).1 ∨ i = (C.dualGraph.endpts k).2 then γ k else 0 := by
  change (∑ k : C.EdgeIdx, C.incEF.transpose i k * γ k) = _
  refine Finset.sum_congr rfl fun k _ => ?_
  change (if edgeInFace C.intEdges[k] C.faces[i] then (1 : ZMod 2) else 0) * γ k =
    if i = C.face1 k ∨ i = C.face2 k then γ k else 0
  have hiff := C.edgeInFace_iff_eq_face1_or_face2 k i
  by_cases h : i = C.face1 k ∨ i = C.face2 k
  · have h' : edgeInFace C.intEdges[k] C.faces[i] := hiff.mpr h
    simp only [h, h', ↓reduceIte, one_mul]
  · have h' : ¬ edgeInFace C.intEdges[k] C.faces[i] := fun hx => h (hiff.mp hx)
    simp only [h, h', ↓reduceIte, zero_mul]

/-! ### Rim-Rooted Spanning Forests & Theorem 1 (`cap_rimForest_of_connected_dual`) -/

/-- `par : Fin C.n → Fin C.n` is a rim-rooted spanning forest of `C`:
rim vertices are fixed points, every interior vertex steps along an interior edge to its parent,
and every vertex reaches the rim in `< C.n` steps. -/
@[expose] def IsRimForest (C : CapComplex) (par : Fin C.n → Fin C.n) : Prop :=
  (∀ r : Fin C.n, r.val < C.nRim → par r = r) ∧
  (∀ x : Fin C.n, C.nRim ≤ x.val → primalAdj C.intEdges x (par x)) ∧
  (∀ v : Fin C.n, ∃ k < C.n, (par^[k] v).val < C.nRim)

/-- **Theorem 1 — Universal `ZMod 2` Cut-Forest & Dual-Tree Duality**:
Given ANY `CapComplex C` (arbitrary `nRim ≥ 3`, arbitrary vertex degrees including `min_deg ≥ 4`)
and ANY subset `H` of interior edges whose dual graph `(C.FaceIdx, H)` is connected:
1. There exist a dual spanning tree `T ⊆ H` (`T.card + 1 = C.faces.length`) and a rim-rooted
   spanning forest `par : Fin C.n → Fin C.n` (`C.IsRimForest par`).
2. The cut edges `E_cut = univ \ T` are **precisely** the parent edges `{x, par x}`
   (so every interior edge with `par u ≠ v ∧ par v ≠ u` belongs to `T ⊆ H`).
3. **Fundamental Dual-Path / Cut-Subtree Duality** (for `Finite3DOverlap`):
   For every interior vertex `x` (`C.nRim ≤ x.val`), letting `k₀` be the unique interior edge
   connecting `x` and `par x` (`k₀ ∉ T`), for EVERY simple dual trail `P` in `T` between
   `C.face1 k₀` and `C.face2 k₀` and EVERY `k ∈ T`:
   `k ∈ P` iff `k` has **exact opposite membership** in the cut subtree
   `S_x = {z | FinGraph.IsAncestor C.rimVerts par x z}`! -/
theorem cap_rimForest_of_connected_dual (C : CapComplex) (H : Finset C.EdgeIdx)
    (hconn : C.dualGraph.Connected H) :
    ∃ (par : Fin C.n → Fin C.n) (T : Finset C.EdgeIdx),
      C.IsRimForest par ∧
      T ⊆ H ∧
      C.dualGraph.IsAcyclic T ∧
      C.dualGraph.Connected T ∧
      T.card + 1 = C.faces.length ∧
      (∀ k : C.EdgeIdx,
        k ∉ T ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1) ∧
      (∀ (x : Fin C.n), C.nRim ≤ x.val → ∀ (k₀ : C.EdgeIdx),
        (C.intEdges[k₀] = (x, par x) ∨ C.intEdges[k₀] = (par x, x)) →
        ∀ (P : List C.EdgeIdx), C.dualGraph.IsTrail T (C.face1 k₀) (C.face2 k₀) P →
        ∀ k ∈ T,
          (k ∈ P ↔
            (FinGraph.IsAncestor C.rimVerts par x C.intEdges[k].1 ↔
              ¬ FinGraph.IsAncestor C.rimVerts par x C.intEdges[k].2))) := by
  classical
  have : Nonempty C.FaceIdx := ⟨⟨0, C.faces_nonempty⟩⟩
  -- Step 1: Extract dual spanning tree `T ⊆ H` of size `m - 1`.
  obtain ⟨T, hTH, hTacyc, hTconn, hTcard⟩ := C.dualGraph.exists_spanningTree H hconn
  rw [Fintype.card_fin] at hTcard
  -- Step 2: Define cut edges `Ecut := univ \ T`, with `Ecut.card = n - nRim`.
  let Ecut : Finset C.EdgeIdx := Finset.univ \ T
  have hEcut_card : Ecut.card + C.rimVerts.card = Fintype.card (Fin C.n) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin,
      C.card_rimVerts, Fintype.card_fin, C.euler]
    have hle1 : 1 ≤ C.faces.length := C.faces_nonempty
    have hle2 : C.nRim ≤ C.n := C.nRim_le
    omega
  -- Helper: indicator of a simple trail in `Ecut` from `u` to `v` vanishes on `T`.
  have htrail_ker : ∀ {u v : Fin C.n} {P : List C.EdgeIdx},
      C.primalGraph.IsTrail Ecut u v P →
      (u = v ∨ (u.val < C.nRim ∧ v.val < C.nRim)) →
      P = [] := by
    intro u v P hP huv
    let γ : C.EdgeIdx → ZMod 2 := fun k => if k ∈ P.toFinset then 1 else 0
    have hker : γ ∈ LinearMap.ker C.deltaT := by
      rw [LinearMap.mem_ker]
      funext w
      rw [C.deltaT_apply_eq_sum]
      have hsum : (∑ k : C.EdgeIdx,
          if w.1 = (C.primalGraph.endpts k).1 ∨ w.1 = (C.primalGraph.endpts k).2 then γ k else 0) =
          ∑ k ∈ P.toFinset,
          if w.1 = (C.primalGraph.endpts k).1 ∨ w.1 = (C.primalGraph.endpts k).2 then (1 : ZMod 2) else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ P.toFinset)]
        · refine Finset.sum_congr rfl fun k hk => ?_
          simp only [γ, hk, ↓reduceIte]
        · intro k _ hk
          simp only [γ, hk, ↓reduceIte, ite_self]
      rw [hsum, C.primalGraph.trail_zmod2_boundary hP w.1]
      rcases huv with rfl | ⟨hu, hv⟩
      · exact CharTwo.add_self_eq_zero _
      · have hwu : w.1 ≠ u := fun h => by have := w.2; rw [h] at this; omega
        have hwv : w.1 ≠ v := fun h => by have := w.2; rw [h] at this; omega
        simp [hwu, hwv]
    have hzeroT : ∀ k ∈ T, γ k = 0 := by
      intro k hkT
      have hkP : k ∉ P.toFinset := by
        intro hmem
        have hkE : k ∈ Ecut := hP.1.mem_edges (List.mem_toFinset.mp hmem)
        exact (Finset.mem_sdiff.mp hkE).2 hkT
      simp only [γ, hkP, ↓reduceIte]
    have hγ0 : γ = 0 := C.eq_zero_of_mem_ker_deltaT_of_dual_connected hTconn hker hzeroT
    cases P with
    | nil => rfl
    | cons e P' =>
      exfalso
      have he := congr_fun hγ0 e
      simp [γ] at he
  -- Step 3: `Ecut` is acyclic!
  have hEcut_acyc : C.primalGraph.IsAcyclic Ecut := by
    intro e he hreach
    obtain ⟨P, hP⟩ := (C.primalGraph.reachable_iff_exists_trail (Ecut.erase e) _ _).mp
      (C.primalGraph.reachable_symm _ hreach)
    have heP : e ∉ P := fun hmem => (Finset.mem_erase.mp (hP.1.mem_edges hmem)).1 rfl
    have htrail : C.primalGraph.IsTrail Ecut (C.primalGraph.endpts e).1 (C.primalGraph.endpts e).1 (e :: P) :=
      ⟨FinGraph.IsWalk.cons he (Or.inl rfl) (hP.1.mono (Finset.erase_subset e Ecut)),
       List.nodup_cons.mpr ⟨heP, hP.2⟩⟩
    exact List.cons_ne_nil e P (htrail_ker htrail (Or.inl rfl))
  -- Step 4: No two distinct rim vertices are connected in `Ecut`!
  have hEcut_sep : ∀ r₁ ∈ C.rimVerts, ∀ r₂ ∈ C.rimVerts, r₁ ≠ r₂ →
      ¬ C.primalGraph.Reachable Ecut r₁ r₂ := by
    intro r₁ hr₁ r₂ hr₂ hne hreach
    obtain ⟨P, hP⟩ := (C.primalGraph.reachable_iff_exists_trail Ecut r₁ r₂).mp hreach
    have hnil : P = [] := htrail_ker hP (Or.inr ⟨(C.mem_rimVerts r₁).mp hr₁, (C.mem_rimVerts r₂).mp hr₂⟩)
    rw [hnil] at hP
    cases hP.1
    exact hne rfl
  -- Step 5: Construct rooted parent map `par` and depth `dist` via `FinGraph.exists_rooted_parent`!
  obtain ⟨par, dist, hpar_root, hpar_nonroot, hiter, hedge_par, hanc_spec⟩ :=
    C.primalGraph.exists_rooted_parent Ecut C.rimVerts hEcut_acyc hEcut_card hEcut_sep
  -- Bound `dist v < C.n` for `IsRimForest`.
  have hdist_lt : ∀ v : Fin C.n, dist v < C.n := by
    intro v
    -- Every step `par^[i] v` for `i ≤ dist v` has strictly decreasing `dist`, hence all `dist v + 1`
    -- iterates are pairwise distinct elements of `Fin C.n`!
    have hdist_iter : ∀ j, j ≤ dist v → dist (par^[j] v) + j = dist v := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hle
        have hdj : dist (par^[j] v) + j = dist v := ih (by omega)
        have hnotR : par^[j] v ∉ C.rimVerts := by
          intro hR
          have h0 := (hpar_root _ hR).2
          omega
        have hstep := (hpar_nonroot _ hnotR).2
        rw [Function.iterate_succ_apply']
        omega
    have hinj : Function.Injective (fun i : Fin (dist v + 1) => par^[i.val] v) := by
      intro a b hab
      dsimp only at hab
      have ha := hdist_iter a.val (Nat.lt_succ_iff.mp a.isLt)
      have hb := hdist_iter b.val (Nat.lt_succ_iff.mp b.isLt)
      rw [hab] at ha
      exact Fin.ext (by omega)
    have hcard_le := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hcard_le
    omega
  -- Verify `C.IsRimForest par`.
  have hrimForest : C.IsRimForest par := by
    refine ⟨fun r hr => (hpar_root r ((C.mem_rimVerts r).mpr hr)).1, ?_, ?_⟩
    · intro x hx
      have hxR : x ∉ C.rimVerts := by rw [C.mem_rimVerts]; omega
      rcases (hpar_nonroot x hxR).1 with ⟨k, _, hend⟩
      have hkmem : C.intEdges[k] ∈ C.intEdges := List.getElem_mem k.isLt
      rcases hend with h | h
      · left; exact h ▸ hkmem
      · right; exact h ▸ hkmem
    · intro v
      obtain ⟨r, hr, hreach⟩ := hiter v
      exact ⟨dist v, hdist_lt v, by rw [hreach]; exact (C.mem_rimVerts r).mp hr⟩
  -- Verify exact complement `k ∉ T ↔ par e.1 = e.2 ∨ par e.2 = e.1`.
  have hcompl : ∀ k : C.EdgeIdx,
      k ∉ T ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1 := by
    intro k
    constructor
    · intro hkT
      have hkE : k ∈ Ecut := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hkT⟩
      exact hedge_par k hkE
    · intro hpar
      have hkE : k ∈ Ecut := by
        rcases hpar with h1 | h2
        · have huR : C.intEdges[k].1 ∉ C.rimVerts := fun hr =>
            C.primalGraph.loopless k ((hpar_root _ hr).1.symm.trans h1)
          rcases (hpar_nonroot _ huR).1 with ⟨k', hk'E, hend'⟩
          have heq : k = k' := C.edgeIdx_unique (by
            rcases hend' with h' | h'
            · left; exact Prod.ext (Prod.mk.inj h').1.symm (h1.symm.trans (Prod.mk.inj h').2.symm)
            · right; exact ⟨(Prod.mk.inj h').2.symm, h1.symm.trans (Prod.mk.inj h').1.symm⟩)
          exact heq ▸ hk'E
        · have hvR : C.intEdges[k].2 ∉ C.rimVerts := fun hr =>
            C.primalGraph.loopless k (((hpar_root _ hr).1.symm.trans h2).symm)
          rcases (hpar_nonroot _ hvR).1 with ⟨k', hk'E, hend'⟩
          have heq : k = k' := C.edgeIdx_unique (by
            rcases hend' with h' | h'
            · right; exact ⟨h2.symm.trans (Prod.mk.inj h').2.symm, (Prod.mk.inj h').1.symm⟩
            · left; exact Prod.ext (h2.symm.trans (Prod.mk.inj h').1.symm) (Prod.mk.inj h').2.symm)
          exact heq ▸ hk'E
      exact (Finset.mem_sdiff.mp hkE).2
  -- Step 6: Fundamental Dual-Path / Cut-Subtree Duality!
  refine ⟨par, T, hrimForest, hTH, hTacyc, hTconn, hTcard, hcompl, ?_⟩
  intro x hx k₀ hk₀ P hP k hkT
  have hxR : x ∉ C.rimVerts := by rw [C.mem_rimVerts]; omega
  obtain ⟨hnot_root, hself, hnot_par, hcut_iff⟩ := hanc_spec x hxR
  have hk₀_notT : k₀ ∉ T := by
    rw [hcompl k₀]
    rcases hk₀ with h | h
    · left; rw [h]
    · right; rw [h]
  -- Indicator of cut subtree `S_x` on `C.IntVert`, and its vertex coboundary `γ = δ (1_{S_x})`.
  let f : C.IntVert → ZMod 2 := fun v =>
    if FinGraph.IsAncestor C.rimVerts par x v.1 then 1 else 0
  let γ : C.EdgeIdx → ZMod 2 := C.delta f
  have hext_eq : ∀ v : Fin C.n, C.extZero f v =
      if FinGraph.IsAncestor C.rimVerts par x v then 1 else 0 := by
    intro v
    by_cases hv : C.nRim ≤ v.val
    · simp [extZero, f, hv]
    · have hvR : v ∈ C.rimVerts := (C.mem_rimVerts v).mpr (Nat.lt_of_not_le hv)
      simp [extZero, hv, hnot_root v hvR]
  have hγ_eq : ∀ e : C.EdgeIdx, γ e = 1 ↔
      (FinGraph.IsAncestor C.rimVerts par x C.intEdges[e].1 ↔
        ¬ FinGraph.IsAncestor C.rimVerts par x C.intEdges[e].2) := by
    intro e
    change C.delta f e = 1 ↔ _
    rw [C.delta_apply f e, hext_eq, hext_eq]
    by_cases h1 : FinGraph.IsAncestor C.rimVerts par x C.intEdges[e].1 <;>
      by_cases h2 : FinGraph.IsAncestor C.rimVerts par x C.intEdges[e].2
    · simp only [h1, h2, ↓reduceIte, not_true_eq_false, iff_false]; decide
    · simp only [h1, h2, ↓reduceIte, not_false_eq_true, add_zero]
    · simp only [h1, h2, ↓reduceIte, not_true_eq_false, zero_add]
    · simp only [h1, h2, ↓reduceIte, not_false_eq_true, add_zero]; decide
  have hγ_k₀ : γ k₀ = 1 := (hγ_eq k₀).mpr ((hcut_iff k₀ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k₀, hk₀_notT⟩)).mpr hk₀)
  have hγ_supp : ∀ e, e ∉ insert k₀ T → γ e = 0 := by
    intro e he
    have heT : e ∉ T := fun h => he (Finset.mem_insert_of_mem h)
    have hene : e ≠ k₀ := fun h => he (h ▸ Finset.mem_insert_self k₀ T)
    have heE : e ∈ Ecut := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, heT⟩
    have hnot : ¬ (FinGraph.IsAncestor C.rimVerts par x C.intEdges[e].1 ↔
        ¬ FinGraph.IsAncestor C.rimVerts par x C.intEdges[e].2) := by
      change ¬ (FinGraph.IsAncestor C.rimVerts par x (C.primalGraph.endpts e).1 ↔
        ¬ FinGraph.IsAncestor C.rimVerts par x (C.primalGraph.endpts e).2)
      rw [hcut_iff e heE]
      intro hor
      apply hene
      apply C.edgeIdx_unique
      rcases hor with h1 | h1 <;> rcases hk₀ with h2 | h2
      · left; exact h1.trans h2.symm
      · change C.intEdges[e] = (x, par x) at h1
        right; rw [h1, h2]; exact ⟨rfl, rfl⟩
      · change C.intEdges[e] = (par x, x) at h1
        right; rw [h1, h2]; exact ⟨rfl, rfl⟩
      · left; exact h1.trans h2.symm
    have hne1 : γ e ≠ 1 := mt (hγ_eq e).mp hnot
    exact (zmod2_eq_zero_or_one (γ e)).resolve_right hne1
  have hγ_div : ∀ i : C.FaceIdx,
      ∑ e : C.EdgeIdx,
        (if i = (C.dualGraph.endpts e).1 ∨ i = (C.dualGraph.endpts e).2 then γ e else 0) = 0 := by
    intro i
    rw [← C.coboundary_apply_eq_sum γ i]
    exact congr_fun (LinearMap.congr_fun C.coboundary_comp_delta f) i
  have hfund := C.dualGraph.acyclic_fundamental_cycle_eq hTacyc hk₀_notT hP γ hγ_k₀ hγ_supp hγ_div k hkT
  exact hfund.symm.trans (hγ_eq k)

/-! ### Geometric Bridge to `Durer.Defs.IsConnected` -/

/-- The geometric triangle in `E3` associated to face index `i` under vertex map `pts`. -/
@[expose] noncomputable def faceFinset (C : CapComplex) (pts : Fin C.n → E3) (i : C.FaceIdx) : Finset E3 :=
  {pts C.faces[i].1, pts C.faces[i].2.1, pts C.faces[i].2.2}

/-- The finset of all geometric triangles of the cap under vertex map `pts`. -/
@[expose] noncomputable def faceFinsets (C : CapComplex) (pts : Fin C.n → E3) : Finset (Finset E3) :=
  Finset.univ.image (C.faceFinset pts)

theorem mem_faceFinset_iff (C : CapComplex) (pts : Fin C.n → E3) (hpts : Function.Injective pts)
    (i : C.FaceIdx) (v : Fin C.n) :
    pts v ∈ C.faceFinset pts i ↔ memFace v C.faces[i] := by
  simp only [faceFinset, memFace, Finset.mem_insert, Finset.mem_singleton, hpts.eq_iff]

/-- **Corollary (`cap_rimForest_of_isConnected`)**:
Direct bridge from `Durer.Defs.IsConnected (C.faceFinsets pts) φ` to a rim-rooted spanning forest
`par` and hinged dual spanning tree `T` (with exact complement and dual-path / cut-subtree duality). -/
theorem cap_rimForest_of_isConnected (C : CapComplex) (pts : Fin C.n → E3)
    (hpts : Function.Injective pts)
    (hface_inj : Function.Injective (C.faceFinset pts))
    (hshared : ∀ (i j : C.FaceIdx), i ≠ j → ∀ (u v : Fin C.n), u < v →
      edgeInFace (u, v) C.faces[i] → edgeInFace (u, v) C.faces[j] → (u, v) ∈ C.intEdges)
    (φ : Finset E3 → E3 → E2)
    (hconn : IsConnected (C.faceFinsets pts) φ) :
    ∃ (par : Fin C.n → Fin C.n) (T : Finset C.EdgeIdx),
      C.IsRimForest par ∧
      C.dualGraph.IsAcyclic T ∧
      C.dualGraph.Connected T ∧
      T.card + 1 = C.faces.length ∧
      (∀ k ∈ T, Hinged φ (C.faceFinset pts (C.face1 k)) (C.faceFinset pts (C.face2 k))) ∧
      (∀ k : C.EdgeIdx,
        k ∉ T ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1) ∧
      (∀ (x : Fin C.n), C.nRim ≤ x.val → ∀ (k₀ : C.EdgeIdx),
        (C.intEdges[k₀] = (x, par x) ∨ C.intEdges[k₀] = (par x, x)) →
        ∀ (P : List C.EdgeIdx), C.dualGraph.IsTrail T (C.face1 k₀) (C.face2 k₀) P →
        ∀ k ∈ T,
          (k ∈ P ↔
            (FinGraph.IsAncestor C.rimVerts par x C.intEdges[k].1 ↔
              ¬ FinGraph.IsAncestor C.rimVerts par x C.intEdges[k].2))) := by
  classical
  let H : Finset C.EdgeIdx := Finset.univ.filter fun k : C.EdgeIdx =>
    Hinged φ (C.faceFinset pts (C.face1 k)) (C.faceFinset pts (C.face2 k))
  have hH_conn : C.dualGraph.Connected H := by
    intro i j
    have hiF : C.faceFinset pts i ∈ C.faceFinsets pts := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hjF : C.faceFinset pts j ∈ C.faceFinsets pts := Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have hpath := hconn (C.faceFinset pts i) hiF (C.faceFinset pts j) hjF
    -- Induct on `ReflTransGen` pulling back along `hface_inj`.
    have hpull : ∀ A B, Relation.ReflTransGen
        (fun X Y => X ∈ C.faceFinsets pts ∧ Y ∈ C.faceFinsets pts ∧ Hinged φ X Y) A B →
        ∀ a b : C.FaceIdx, A = C.faceFinset pts a → B = C.faceFinset pts b →
        C.dualGraph.Reachable H a b := by
      intro A B h
      induction h with
      | refl =>
        intro a b ha hb
        have : a = b := hface_inj (ha.symm.trans hb)
        subst this
        exact C.dualGraph.reachable_refl H a
      | @tail X Y _ hXY ih =>
        intro a b ha hb
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hXY.1
        have hax : C.dualGraph.Reachable H a x := ih a x ha rfl
        have hxb : C.dualGraph.Reachable H x b := by
          by_cases hne : x = b
          · subst hne; exact C.dualGraph.reachable_refl H x
          · have hhinged : Hinged φ (C.faceFinset pts x) (C.faceFinset pts b) := by
              rw [← hb]; exact hXY.2.2
            rcases hhinged with ⟨p, q, hpq, hpX, hqX, hpY, hqY, hφp, hφq⟩
            have hmem_pts : ∀ z ∈ C.faceFinset pts x, ∃ u : Fin C.n, pts u = z := by
              intro z hz
              simp only [faceFinset, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
            obtain ⟨u, rfl⟩ := hmem_pts p hpX
            obtain ⟨v, rfl⟩ := hmem_pts q hqX
            have huv : u ≠ v := fun h => hpq (congr_arg pts h)
            have huX : memFace u C.faces[x] := (C.mem_faceFinset_iff pts hpts x u).mp hpX
            have hvX : memFace v C.faces[x] := (C.mem_faceFinset_iff pts hpts x v).mp hqX
            have huY : memFace u C.faces[b] := (C.mem_faceFinset_iff pts hpts b u).mp hpY
            have hvY : memFace v C.faces[b] := (C.mem_faceFinset_iff pts hpts b v).mp hqY
            have hex_edge : ∃ k : C.EdgeIdx,
                edgeInFace C.intEdges[k] C.faces[x] ∧ edgeInFace C.intEdges[k] C.faces[b] := by
              rcases lt_or_gt_of_ne huv with hlt | hlt
              · have hmem := hshared x b hne u v hlt ⟨huX, hvX⟩ ⟨huY, hvY⟩
                obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hmem
                exact ⟨⟨k, hk⟩, by simpa [heq] using ⟨huX, hvX⟩, by simpa [heq] using ⟨huY, hvY⟩⟩
              · have hmem := hshared x b hne v u hlt ⟨hvX, huX⟩ ⟨hvY, huY⟩
                obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hmem
                exact ⟨⟨k, hk⟩, by simpa [heq] using ⟨hvX, huX⟩, by simpa [heq] using ⟨hvY, huY⟩⟩
            obtain ⟨k, hkx, hkb⟩ := hex_edge
            rw [C.edgeInFace_iff_eq_face1_or_face2] at hkx hkb
            have hhinged_sym : Hinged φ (C.faceFinset pts b) (C.faceFinset pts x) :=
              ⟨pts u, pts v, hpq, hpY, hqY, hpX, hqX, hφp.symm, hφq.symm⟩
            rcases hkx with hx1 | hx2 <;> rcases hkb with hb1 | hb2
            · exact absurd (hx1.trans hb1.symm) hne
            · have hkH : k ∈ H := by
                simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
                rw [← hx1, ← hb2]; exact ⟨pts u, pts v, hpq, hpX, hqX, hpY, hqY, hφp, hφq⟩
              exact Relation.ReflTransGen.single ⟨k, hkH, Or.inl (Prod.ext hx1.symm hb2.symm)⟩
            · have hkH : k ∈ H := by
                simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
                rw [← hb1, ← hx2]; exact hhinged_sym
              exact Relation.ReflTransGen.single ⟨k, hkH, Or.inr (Prod.ext hb1.symm hx2.symm)⟩
            · exact absurd (hx2.trans hb2.symm) hne
        exact C.dualGraph.reachable_trans H hax hxb
    exact hpull _ _ hpath i j rfl rfl
  obtain ⟨par, T, hrim, hTH, hTacyc, hTconn, hTcard, hcompl, hdual⟩ :=
    C.cap_rimForest_of_connected_dual H hH_conn
  refine ⟨par, T, hrim, hTacyc, hTconn, hTcard, ?_, hcompl, hdual⟩
  intro k hkT
  exact (Finset.mem_filter.mp (hTH hkT)).2

end CapComplex

/-! ## Part 2: 4-Cap Regular Tetrahedron Pigeonhole (`tet_exists_connected_cap`) -/

theorem hinged_symm (φ : Finset E3 → E3 → E2) {A B : Finset E3}
    (h : Hinged φ A B) : Hinged φ B A := by
  rcases h with ⟨p, q, hpq, hpA, hqA, hpB, hqB, hφp, hφq⟩
  exact ⟨p, q, hpq, hpB, hqB, hpA, hqA, hφp.symm, hφq.symm⟩

/-- **4-Cap Regular Tetrahedron Pigeonhole (bridge-set version)**:
If a connected development `φ` of `F = ⋃_{k : Fin 4} C k` (pairwise disjoint nonempty caps)
has all inter-cap hinged pairs covered by at most `6` bridges, then at least one cap `C k`
is internally connected (`IsConnected (C k) φ`). -/
theorem tet_exists_connected_cap_of_bridges
    (F : Finset (Finset E3)) (C : Fin 4 → Finset (Finset E3)) (φ : Finset E3 → E3 → E2)
    (hpart : F = Finset.univ.biUnion C)
    (hdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (C i) (C j))
    (hnonempty : ∀ i : Fin 4, (C i).Nonempty)
    (hconn : IsConnected F φ)
    (bridges : Finset (Sym2 (Finset E3)))
    (hcard : bridges.card ≤ 6)
    (hbridges : ∀ i j : Fin 4, i ≠ j → ∀ A ∈ C i, ∀ B ∈ C j, Hinged φ A B → s(A, B) ∈ bridges) :
    ∃ k : Fin 4, IsConnected (C k) φ := by
  have hsym : ∀ A B, Hinged φ A B → Hinged φ B A := fun _ _ h => hinged_symm φ h
  have hsum := partition_sum_components_le hsym F C hpart hdisj hnonempty hconn bridges hbridges
  have hpos : ∀ i : Fin 4, 1 ≤ relCompCount hsym (C i) := fun i => relCompCount_pos hsym (hnonempty i)
  have hex : ∃ k : Fin 4, relCompCount hsym (C k) = 1 := by
    by_contra hall
    push Not at hall
    have hge2 : ∀ i : Fin 4, 2 ≤ relCompCount hsym (C i) := by
      intro i
      have h1 := hpos i
      have hne := hall i
      omega
    have h8 : 8 ≤ ∑ i : Fin 4, relCompCount hsym (C i) := by
      calc 8 = ∑ _i : Fin 4, 2 := by decide
        _ ≤ ∑ i : Fin 4, relCompCount hsym (C i) := Finset.sum_le_sum fun i _ => hge2 i
    omega
  obtain ⟨k, hk⟩ := hex
  exact ⟨k, (relConnected_iff_relCompCount_eq_one hsym (hnonempty k)).mpr hk⟩

/-- **Theorem 2 — 4-Cap Regular Tetrahedron Pigeonhole (`tet_exists_connected_cap`)**:
For ANY 4-cap closed tetrahedron (`4` pairwise-disjoint nonempty caps `C 0, C 1, C 2, C 3`
where each of the `6` pairs of distinct caps `i < j` shares at most one hinged pair of faces),
every connected development `φ` of `F = ⋃ k, C k` has at least one internally connected cap
`IsConnected (C k) φ`! -/
theorem tet_exists_connected_cap
    (F : Finset (Finset E3)) (C : Fin 4 → Finset (Finset E3)) (φ : Finset E3 → E3 → E2)
    (hpart : F = Finset.univ.biUnion C)
    (hdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (C i) (C j))
    (hnonempty : ∀ i : Fin 4, (C i).Nonempty)
    (hconn : IsConnected F φ)
    (hedge : ∀ i j : Fin 4, i < j →
      ∃ A B : Finset E3, ∀ a ∈ C i, ∀ b ∈ C j, Hinged φ a b → a = A ∧ b = B) :
    ∃ k : Fin 4, IsConnected (C k) φ := by
  classical
  let pairs : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p => p.1 < p.2
  have hpairs_card : pairs.card = 6 := by decide
  let bridges : Finset (Sym2 (Finset E3)) :=
    pairs.attach.image fun ⟨p, hp⟩ =>
      let h := hedge p.1 p.2 (Finset.mem_filter.mp hp).2
      s(h.choose, h.choose_spec.choose)
  have hBcard : bridges.card ≤ 6 := by
    calc bridges.card ≤ pairs.attach.card := Finset.card_image_le
      _ = pairs.card := Finset.card_attach
      _ = 6 := hpairs_card
  refine tet_exists_connected_cap_of_bridges F C φ hpart hdisj hnonempty hconn bridges hBcard ?_
  intro i j hij A hA B hB hhinged
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hp : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    refine Finset.mem_image.mpr ⟨⟨(i, j), hp⟩, Finset.mem_attach _ _, ?_⟩
    have hspec := (hedge i j hlt).choose_spec.choose_spec A hA B hB hhinged
    rw [hspec.1, hspec.2]
  · have hp : (j, i) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    refine Finset.mem_image.mpr ⟨⟨(j, i), hp⟩, Finset.mem_attach _ _, ?_⟩
    have hspec := (hedge j i hlt).choose_spec.choose_spec B hB A hA (hinged_symm φ hhinged)
    rw [hspec.1, hspec.2, Sym2.eq_swap]

/-! ## Part 3: 2-Cap Lens 5-Case Dual-Tree Theorem (`lens_five_case_reduction`) -/

/-- The 3 canonical rim edges of a 3-rim cap (`0 ↦ (0,1)`, `1 ↦ (1,2)`, `2 ↦ (0,2)`). -/
@[expose] def triRimEdge (n : ℕ) (hn : 3 ≤ n) : Fin 3 → Fin n × Fin n
  | ⟨0, _⟩ => (⟨0, by omega⟩, ⟨1, by omega⟩)
  | ⟨1, _⟩ => (⟨1, by omega⟩, ⟨2, by omega⟩)
  | ⟨2, _⟩ => (⟨0, by omega⟩, ⟨2, by omega⟩)

/-- The rim vertex opposite to each of the 3 rim edges (`0 ↦ 2`, `1 ↦ 0`, `2 ↦ 1`). -/
@[expose] def triRimOpposite (n : ℕ) (hn : 3 ≤ n) : Fin 3 → Fin n
  | ⟨0, _⟩ => ⟨2, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩
  | ⟨2, _⟩ => ⟨1, by omega⟩

/-- Combinatorial triangulated disk cap with `nRim = 3` and explicit unique boundary faces
`rimFace 0, rimFace 1, rimFace 2` along the 3 rim edges `(0,1), (1,2), (0,2)`. -/
structure TriRimCap extends CapComplex where
  nRim_eq : nRim = 3
  rimFace : Fin 3 → Fin faces.length
  rimEdge_unique_face : ∀ (t : Fin 3) (i : Fin faces.length),
    edgeInFace (triRimEdge n (by omega) t) faces[i] ↔ i = rimFace t
  rimEdge_not_int : ∀ t : Fin 3, triRimEdge n (by omega) t ∉ intEdges
  face_nodup : ∀ i : Fin faces.length,
    faces[i].1 ≠ faces[i].2.1 ∧ faces[i].1 ≠ faces[i].2.2 ∧ faces[i].2.1 ≠ faces[i].2.2
  face_edges_mem : ∀ (i : Fin faces.length) (u v : Fin n),
    u < v → edgeInFace (u, v) faces[i] →
    (u, v) ∈ intEdges ∨ ∃ t : Fin 3, (u, v) = triRimEdge n (by omega) t

namespace TriRimCap

theorem three_le_n (C : TriRimCap) : 3 ≤ C.n := by
  have := C.nRim_ge; have := C.nRim_le; omega

/-- The `t`-th rim edge of `C`. -/
@[expose] def rEdge (C : TriRimCap) (t : Fin 3) : Fin C.n × Fin C.n :=
  triRimEdge C.n C.three_le_n t

/-- The rim vertex opposite to `C.rEdge t`. -/
@[expose] def rOpp (C : TriRimCap) (t : Fin 3) : Fin C.n :=
  triRimOpposite C.n C.three_le_n t

theorem rEdge_inj (C : TriRimCap) : Function.Injective C.rEdge := by
  intro t₁ t₂ h
  fin_cases t₁ <;> fin_cases t₂ <;> simp [rEdge, triRimEdge] at h ⊢

/-- Parity identity at any rim vertex `r` and any face `i`:
the number of interior edges of face `i` incident to `r` has the same parity (in `ZMod 2`)
as the number of rim edges of face `i` incident to `r`! -/
theorem rimVert_face_parity (C : TriRimCap) (r : Fin C.n) (i : C.FaceIdx) :
    (∑ k : C.EdgeIdx,
      if memEdge r C.intEdges[k] ∧ edgeInFace C.intEdges[k] C.faces[i] then (1 : ZMod 2) else 0) =
    (∑ t : Fin 3,
      if memEdge r (C.rEdge t) ∧ i = C.rimFace t then (1 : ZMod 2) else 0) := by
  by_cases hri : memFace r C.faces[i]
  · -- Both sides count disjoint subsets of `{a, b, c}.erase r` (size 2), so their sum is `2 = 0` in `ZMod 2`!
    let SInt : Finset C.EdgeIdx := Finset.univ.filter fun k =>
      memEdge r C.intEdges[k] ∧ edgeInFace C.intEdges[k] C.faces[i]
    let SRim : Finset (Fin 3) := Finset.univ.filter fun t =>
      memEdge r (C.rEdge t) ∧ i = C.rimFace t
    let otherOf (e : Fin C.n × Fin C.n) : Fin C.n := if e.1 = r then e.2 else e.1
    let intNbrs : Finset (Fin C.n) := SInt.image (fun k => otherOf C.intEdges[k])
    let rimNbrs : Finset (Fin C.n) := SRim.image (fun t => otherOf (C.rEdge t))
    have hrEdge_lt : ∀ t : Fin 3, (C.rEdge t).1 < (C.rEdge t).2 := by
      intro t; fin_cases t <;> simp [rEdge, triRimEdge, Fin.lt_def]
    have hother_int_inj : Set.InjOn (fun k : C.EdgeIdx => otherOf C.intEdges[k]) SInt := by
      intro k₁ hk₁ k₂ hk₂ heq
      have h1 : memEdge r C.intEdges[k₁] := (Finset.mem_filter.mp hk₁).2.1
      have h2 : memEdge r C.intEdges[k₂] := (Finset.mem_filter.mp hk₂).2.1
      have hlt1 : C.intEdges[k₁].1 < C.intEdges[k₁].2 := C.intEdges_lt _ (List.getElem_mem k₁.isLt)
      have hlt2 : C.intEdges[k₂].1 < C.intEdges[k₂].2 := C.intEdges_lt _ (List.getElem_mem k₂.isLt)
      apply C.edgeIdx_unique
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · have heq' : C.intEdges[k₁].2 = C.intEdges[k₂].2 := by
          dsimp only [otherOf] at heq
          simp only [h1a.symm, h2a.symm, ↓reduceIte] at heq; exact heq
        left; exact Prod.ext (h1a.symm.trans h2a) heq'
      · have hne2 : C.intEdges[k₂].1 ≠ r := fun h => ne_of_lt hlt2 (h.trans h2b)
        have heq' : C.intEdges[k₁].2 = C.intEdges[k₂].1 := by
          dsimp only [otherOf] at heq
          simp only [h1a.symm, hne2, ↓reduceIte] at heq; exact heq
        right; exact ⟨h1a.symm.trans h2b, heq'⟩
      · have hne1 : C.intEdges[k₁].1 ≠ r := fun h => ne_of_lt hlt1 (h.trans h1b)
        have heq' : C.intEdges[k₁].1 = C.intEdges[k₂].2 := by
          dsimp only [otherOf] at heq
          simp only [hne1, h2a.symm, ↓reduceIte] at heq; exact heq
        right; exact ⟨heq', h1b.symm.trans h2a⟩
      · have hne1 : C.intEdges[k₁].1 ≠ r := fun h => ne_of_lt hlt1 (h.trans h1b)
        have hne2 : C.intEdges[k₂].1 ≠ r := fun h => ne_of_lt hlt2 (h.trans h2b)
        have heq' : C.intEdges[k₁].1 = C.intEdges[k₂].1 := by
          dsimp only [otherOf] at heq
          simp only [hne1, hne2, ↓reduceIte] at heq; exact heq
        left; exact Prod.ext heq' (h1b.symm.trans h2b)
    have hother_rim_inj : Set.InjOn (fun t : Fin 3 => otherOf (C.rEdge t)) SRim := by
      intro t₁ ht₁ t₂ ht₂ heq
      have h1 := (Finset.mem_filter.mp ht₁).2.1
      have h2 := (Finset.mem_filter.mp ht₂).2.1
      apply C.rEdge_inj
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · have heq' : (C.rEdge t₁).2 = (C.rEdge t₂).2 := by
          simpa [otherOf, h1a.symm, h2a.symm] using heq
        exact Prod.ext (h1a.symm.trans h2a) heq'
      · have hne2 : (C.rEdge t₂).1 ≠ r := fun h => ne_of_lt (hrEdge_lt t₂) (h.trans h2b)
        have heq' : (C.rEdge t₁).2 = (C.rEdge t₂).1 := by
          simpa [otherOf, h1a.symm, hne2] using heq
        have hlt1 := hrEdge_lt t₁
        have hlt2 := hrEdge_lt t₂
        rw [← h1a, heq'] at hlt1
        rw [← h2b] at hlt2
        exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
      · have hne1 : (C.rEdge t₁).1 ≠ r := fun h => ne_of_lt (hrEdge_lt t₁) (h.trans h1b)
        have heq' : (C.rEdge t₁).1 = (C.rEdge t₂).2 := by
          simpa [otherOf, hne1, h2a.symm] using heq
        have hlt1 := hrEdge_lt t₁
        have hlt2 := hrEdge_lt t₂
        rw [← h1b, heq'] at hlt1
        rw [← h2a] at hlt2
        exact absurd (lt_trans hlt2 hlt1) (lt_irrefl _)
      · have hne1 : (C.rEdge t₁).1 ≠ r := fun h => ne_of_lt (hrEdge_lt t₁) (h.trans h1b)
        have hne2 : (C.rEdge t₂).1 ≠ r := fun h => ne_of_lt (hrEdge_lt t₂) (h.trans h2b)
        have heq' : (C.rEdge t₁).1 = (C.rEdge t₂).1 := by
          simpa [otherOf, hne1, hne2] using heq
        exact Prod.ext heq' (h1b.symm.trans h2b)
    have hdisj : Disjoint intNbrs rimNbrs := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      obtain ⟨k, hk, hkw⟩ := Finset.mem_image.mp hw1
      obtain ⟨t, ht, htw⟩ := Finset.mem_image.mp hw2
      have h1 := (Finset.mem_filter.mp hk).2.1
      have h2 := (Finset.mem_filter.mp ht).2.1
      have hlt1 : C.intEdges[k].1 < C.intEdges[k].2 := C.intEdges_lt _ (List.getElem_mem k.isLt)
      have hlt2 := hrEdge_lt t
      have hother_eq : otherOf C.intEdges[k] = otherOf (C.rEdge t) := hkw.trans htw.symm
      have heq_edge : C.intEdges[k] = C.rEdge t := by
        rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
        · have hw' : C.intEdges[k].2 = (C.rEdge t).2 := by
            dsimp only [otherOf] at hother_eq
            simp only [h1a.symm, h2a.symm, ↓reduceIte] at hother_eq; exact hother_eq
          exact Prod.ext (h1a.symm.trans h2a) hw'
        · have hne2 : (C.rEdge t).1 ≠ r := fun h => ne_of_lt hlt2 (h.trans h2b)
          have hw' : C.intEdges[k].2 = (C.rEdge t).1 := by
            dsimp only [otherOf] at hother_eq
            simp only [h1a.symm, hne2, ↓reduceIte] at hother_eq; exact hother_eq
          rw [← h1a, hw'] at hlt1; rw [← h2b] at hlt2
          exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
        · have hne1 : C.intEdges[k].1 ≠ r := fun h => ne_of_lt hlt1 (h.trans h1b)
          have hw' : C.intEdges[k].1 = (C.rEdge t).2 := by
            dsimp only [otherOf] at hother_eq
            simp only [hne1, h2a.symm, ↓reduceIte] at hother_eq; exact hother_eq
          rw [← h1b, hw'] at hlt1; rw [← h2a] at hlt2
          exact absurd (lt_trans hlt2 hlt1) (lt_irrefl _)
        · have hne1 : C.intEdges[k].1 ≠ r := fun h => ne_of_lt hlt1 (h.trans h1b)
          have hne2 : (C.rEdge t).1 ≠ r := fun h => ne_of_lt hlt2 (h.trans h2b)
          have hw' : C.intEdges[k].1 = (C.rEdge t).1 := by
            dsimp only [otherOf] at hother_eq
            simp only [hne1, hne2, ↓reduceIte] at hother_eq; exact hother_eq
          exact Prod.ext hw' (h1b.symm.trans h2b)
      have hmem : C.rEdge t ∈ C.intEdges := heq_edge ▸ (List.getElem_mem k.isLt)
      exact C.rimEdge_not_int t hmem
    have hunion : intNbrs ∪ rimNbrs =
        ({C.faces[i].1, C.faces[i].2.1, C.faces[i].2.2} : Finset (Fin C.n)).erase r := by
      ext w
      simp only [Finset.mem_union, intNbrs, rimNbrs, Finset.mem_image, Finset.mem_erase,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨k, hk, rfl⟩ | ⟨t, ht, rfl⟩)
        · rcases (Finset.mem_filter.mp hk).2 with ⟨hmem, hf1, hf2⟩
          have hlt := C.intEdges_lt _ (List.getElem_mem k.isLt)
          rcases hmem with h1 | h2
          · simp only [otherOf, h1.symm, ↓reduceIte]
            exact ⟨ne_of_gt (h1 ▸ hlt), hf2⟩
          · have hne : C.intEdges[k].1 ≠ r := fun h => ne_of_lt hlt (h.trans h2)
            simp only [otherOf, hne, ↓reduceIte]
            exact ⟨hne, hf1⟩
        · rcases (Finset.mem_filter.mp ht).2 with ⟨hmem, hrf⟩
          have hlt := hrEdge_lt t
          have hed : edgeInFace (C.rEdge t) C.faces[i] := (C.rimEdge_unique_face t i).mpr hrf
          rcases hmem with h1 | h2
          · simp only [otherOf, h1.symm, ↓reduceIte]
            exact ⟨ne_of_gt (h1 ▸ hlt), hed.2⟩
          · have hne : (C.rEdge t).1 ≠ r := fun h => ne_of_lt hlt (h.trans h2)
            simp only [otherOf, hne, ↓reduceIte]
            exact ⟨hne, hed.1⟩
      · rintro ⟨hne, hmem⟩
        have hmem_face : memFace w C.faces[i] := hmem
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · rcases C.face_edges_mem i w r hlt ⟨hmem_face, hri⟩ with hmemE | ⟨t, ht⟩
          · left
            obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmemE
            refine ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
            · right; simp [hkeq]
            · change edgeInFace C.intEdges[k] C.faces[i]
              rw [hkeq]; exact ⟨hmem_face, hri⟩
            · simp [otherOf, hkeq, hne]
          · right
            refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
            · right; simp [rEdge, ← ht]
            · exact (C.rimEdge_unique_face t i).mp (by rw [← ht]; exact ⟨hmem_face, hri⟩)
            · simp [otherOf, rEdge, ← ht, hne]
        · rcases C.face_edges_mem i r w hlt ⟨hri, hmem_face⟩ with hmemE | ⟨t, ht⟩
          · left
            obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmemE
            refine ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
            · left; simp [hkeq]
            · change edgeInFace C.intEdges[k] C.faces[i]
              rw [hkeq]; exact ⟨hri, hmem_face⟩
            · simp [otherOf, hkeq]
          · right
            refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
            · left; simp [rEdge, ← ht]
            · exact (C.rimEdge_unique_face t i).mp (by rw [← ht]; exact ⟨hri, hmem_face⟩)
            · simp [otherOf, rEdge, ← ht]
    obtain ⟨h12, h13, h23⟩ := C.face_nodup i
    have hcard3 : ({C.faces[i].1, C.faces[i].2.1, C.faces[i].2.2} : Finset (Fin C.n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
      intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact h12 h
      · exact h13 h
    have hrmem : r ∈ ({C.faces[i].1, C.faces[i].2.1, C.faces[i].2.2} : Finset (Fin C.n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact hri
    have herase2 : (({C.faces[i].1, C.faces[i].2.1, C.faces[i].2.2} : Finset (Fin C.n)).erase r).card = 2 := by
      have := Finset.card_erase_add_one hrmem
      omega
    have hsum2 : SInt.card + SRim.card = 2 := by
      rw [← Finset.card_image_of_injOn hother_int_inj, ← Finset.card_image_of_injOn hother_rim_inj]
      change intNbrs.card + rimNbrs.card = 2
      rw [← Finset.card_union_of_disjoint hdisj, hunion, herase2]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    change (∑ _k ∈ SInt, (1 : ZMod 2)) = ∑ _t ∈ SRim, (1 : ZMod 2)
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
    have hcast : ((SInt.card : ZMod 2) + (SRim.card : ZMod 2)) = 0 := by
      rw [← Nat.cast_add, hsum2]
      decide
    have := congr_arg (· + (SRim.card : ZMod 2)) hcast
    simpa [add_assoc, CharTwo.add_self_eq_zero] using this
  · -- `¬ memFace r C.faces[i]`: both sums are `0`!
    have hL : (∑ k : C.EdgeIdx,
        if memEdge r C.intEdges[k] ∧ edgeInFace C.intEdges[k] C.faces[i] then (1 : ZMod 2) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hfalse : ¬ (memEdge r C.intEdges[k] ∧ edgeInFace C.intEdges[k] C.faces[i]) := by
        rintro ⟨hmem, h1, h2⟩
        rcases hmem with rfl | rfl
        · exact hri h1
        · exact hri h2
      simp only [hfalse, ↓reduceIte]
    have hR : (∑ t : Fin 3,
        if memEdge r (C.rEdge t) ∧ i = C.rimFace t then (1 : ZMod 2) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      have hfalse : ¬ (memEdge r (C.rEdge t) ∧ i = C.rimFace t) := by
        rintro ⟨hmem, hrf⟩
        have hed : edgeInFace (C.rEdge t) C.faces[i] := (C.rimEdge_unique_face t i).mpr hrf
        rcases hmem with rfl | rfl
        · exact hri hed.1
        · exact hri hed.2
      simp only [hfalse, ↓reduceIte]
    rw [hL, hR]

/-- Rim-vertex degree of the boundary `∂ 1_A` equals the parity of rim faces in `A` incident to `r`. -/
theorem rimVert_boundary_indicator (C : TriRimCap) (A : Finset C.FaceIdx) (r : Fin C.n) :
    (∑ k : C.EdgeIdx,
      if memEdge r C.intEdges[k] then C.boundary (fun i => if i ∈ A then 1 else 0) k else 0) =
    (∑ t : Fin 3, if memEdge r (C.rEdge t) ∧ C.rimFace t ∈ A then (1 : ZMod 2) else 0) := by
  have hL : (∑ k : C.EdgeIdx,
      if memEdge r C.intEdges[k] then C.boundary (fun i => if i ∈ A then 1 else 0) k else 0) =
      ∑ i ∈ A, ∑ k : C.EdgeIdx,
        if memEdge r C.intEdges[k] ∧ edgeInFace C.intEdges[k] C.faces[i] then (1 : ZMod 2) else 0 := by
    have hterm : ∀ k : C.EdgeIdx,
        (if memEdge r C.intEdges[k] then C.boundary (fun i => if i ∈ A then 1 else 0) k else 0) =
        ∑ i ∈ A, if memEdge r C.intEdges[k] ∧ edgeInFace C.intEdges[k] C.faces[i] then (1 : ZMod 2) else 0 := by
      intro k
      by_cases hmk : memEdge r C.intEdges[k]
      · simp only [hmk, ↓reduceIte]
        change (∑ i : C.FaceIdx, C.incEF k i * (if i ∈ A then 1 else 0)) = _
        rw [← Finset.sum_subset (Finset.subset_univ A)]
        · refine Finset.sum_congr rfl fun i hi => ?_
          simp only [CapComplex.incEF, hi, true_and, ↓reduceIte, mul_one]
        · intro i _ hi; simp [hi]
      · simp only [hmk, ↓reduceIte]
        symm
        apply Finset.sum_eq_zero
        intro i _
        exact ite_eq_right_iff.mpr fun h => h.1.elim
    simp_rw [hterm]
    exact Finset.sum_comm
  rw [hL]
  simp_rw [C.rimVert_face_parity r]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hmt : memEdge r (C.rEdge t) <;> by_cases hA : C.rimFace t ∈ A
  · simp [hmt, hA, Finset.sum_ite_eq']
  · simp [hmt, hA, Finset.sum_ite_eq']
  · simp only [hmt, false_and, ↓reduceIte, Finset.sum_const_zero]
  · simp only [hmt, false_and, ↓reduceIte, Finset.sum_const_zero]

/-- **Theorem 2b — 2-Piece Spanning Forest for a 3-Rim Cap with 2 Dual Components**:
If `H ⊆ C.intEdges` partitions `C.faces` into `2` dual connected components AND the 3 rim faces
`C.rimFace 0, C.rimFace 1, C.rimFace 2` do NOT all lie in the same component of `H`, then:
- There exists a unique rim edge `t₀ : Fin 3` whose rim face `C.rimFace t₀` is separated from the
  other two rim faces,
- There exists a dual spanning forest `F* ⊆ H` (`F*.card + 2 = C.faces.length`, same reachability as `H`),
- Letting `r_a = (C.rEdge t₀).1`, `r_b = (C.rEdge t₀).2`, `r_c = C.rOpp t₀`, `Ecut = univ \ F*`:
  1. `Ecut` is acyclic on `Fin C.n` (`Ecut.card = C.n - 2`),
  2. `r_b` and `r_c` lie in the 2 distinct components of `Ecut`,
  3. There is a simple bridge trail `P_bridge` in `Ecut` from `r_a` to `r_b` whose edges are
     **precisely** the interior edges crossing between the 2 dual components of `H`
     (`k ∈ P_bridge ↔ ¬ C.dualGraph.Reachable H (C.face1 k) (C.face2 k)`),
     so EVERY cut edge `k ∈ Ecut` off `P_bridge` has both faces in the SAME component of `F* ⊆ H`!
  4. There is a 2-piece parent map `par : Fin C.n → Fin C.n` rooted at `{r_b, r_c}` whose edges
     are precisely `Ecut = univ \ F*`! -/
theorem triRimCap_twoPieceForest_of_two_components (C : TriRimCap) (H : Finset C.EdgeIdx)
    (hcomp2 : C.dualGraph.numComponents H = 2)
    (hnot_same : ¬ ∀ t₁ t₂ : Fin 3, C.dualGraph.Reachable H (C.rimFace t₁) (C.rimFace t₂)) :
    ∃ (t₀ : Fin 3) (Fstar : Finset C.EdgeIdx) (P_bridge : List C.EdgeIdx) (par : Fin C.n → Fin C.n),
      Fstar ⊆ H ∧
      C.dualGraph.IsAcyclic Fstar ∧
      Fstar.card + 2 = C.faces.length ∧
      (∀ i j : C.FaceIdx, C.dualGraph.Reachable Fstar i j ↔ C.dualGraph.Reachable H i j) ∧
      C.primalGraph.IsAcyclic (Finset.univ \ Fstar) ∧
      C.primalGraph.IsTrail (Finset.univ \ Fstar) (C.rEdge t₀).1 (C.rEdge t₀).2 P_bridge ∧
      (∀ k : C.EdgeIdx, k ∈ P_bridge ↔ ¬ C.dualGraph.Reachable H (C.face1 k) (C.face2 k)) ∧
      par (C.rEdge t₀).2 = (C.rEdge t₀).2 ∧
      par (C.rOpp t₀) = C.rOpp t₀ ∧
      (∀ v : Fin C.n, v ≠ (C.rEdge t₀).2 → v ≠ C.rOpp t₀ → primalAdj C.intEdges v (par v)) ∧
      (∀ v : Fin C.n, ∃ m < C.n, par^[m] v = (C.rEdge t₀).2 ∨ par^[m] v = C.rOpp t₀) ∧
      (∀ k : C.EdgeIdx,
        k ∉ Fstar ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1) := by
  classical
  -- Step 1: Extract dual spanning forest `Fstar ⊆ H` with `Fstar.card + 2 = C.faces.length`.
  obtain ⟨Fstar, hFstarH, hFstarAcyc, hFstarReach, hFstarNC, hFstarCard⟩ :=
    C.dualGraph.exists_spanningForest H
  rw [hcomp2, Fintype.card_fin] at hFstarCard
  -- Step 2: Among `rimFace 0, rimFace 1, rimFace 2`, in a 2-component graph where not all 3 are in
  -- the same component, there is a unique `t₀ : Fin 3` separated from the other two!
  have htwo_comp : ∀ i j k : C.FaceIdx,
      C.dualGraph.Reachable H i j ∨ C.dualGraph.Reachable H i k ∨ C.dualGraph.Reachable H j k := by
    intro i j k
    -- 3 elements in a 2-element quotient must have 2 equal!
    let Q := Quotient (C.dualGraph.reachableSetoid H)
    have hQcard : Fintype.card Q = 2 := hcomp2
    by_contra h
    push Not at h
    rcases h with ⟨hij, hik, hjk⟩
    let qi : Q := Quotient.mk _ i
    let qj : Q := Quotient.mk _ j
    let qk : Q := Quotient.mk _ k
    have h1 : qi ≠ qj := fun heq => hij (Quotient.exact heq)
    have h2 : qi ≠ qk := fun heq => hik (Quotient.exact heq)
    have h3 : qj ≠ qk := fun heq => hjk (Quotient.exact heq)
    have hle : 3 ≤ Fintype.card Q := by
      have hcard3 : ({qi, qj, qk} : Finset Q).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair h3]
        simp [h1, h2]
      calc 3 = ({qi, qj, qk} : Finset Q).card := hcard3.symm
        _ ≤ Fintype.card Q := Finset.card_le_univ _
    omega
  have hex_t0 : ∃ t₀ : Fin 3, ∀ t : Fin 3,
      C.dualGraph.Reachable H (C.rimFace t₀) (C.rimFace t) ↔ t = t₀ := by
    by_cases h01 : C.dualGraph.Reachable H (C.rimFace 0) (C.rimFace 1)
    · by_cases h02 : C.dualGraph.Reachable H (C.rimFace 0) (C.rimFace 2)
      · exfalso; apply hnot_same
        intro t₁ t₂
        have hall : ∀ t : Fin 3, C.dualGraph.Reachable H (C.rimFace 0) (C.rimFace t) := by
          intro t; fin_cases t
          · exact C.dualGraph.reachable_refl H _
          · exact h01
          · exact h02
        exact C.dualGraph.reachable_trans H (C.dualGraph.reachable_symm H (hall t₁)) (hall t₂)
      · refine ⟨2, fun t => ?_⟩
        fin_cases t
        · exact ⟨fun h => absurd (C.dualGraph.reachable_symm H h) h02, fun h => by cases h⟩
        · exact ⟨fun h => absurd (C.dualGraph.reachable_trans H h01 (C.dualGraph.reachable_symm H h)) h02, fun h => by cases h⟩
        · exact ⟨fun _ => rfl, fun _ => C.dualGraph.reachable_refl H _⟩
    · rcases htwo_comp (C.rimFace 0) (C.rimFace 1) (C.rimFace 2) with h | h02 | h12
      · exact absurd h h01
      · refine ⟨1, fun t => ?_⟩
        fin_cases t
        · exact ⟨fun h => absurd (C.dualGraph.reachable_symm H h) h01, fun h => by cases h⟩
        · exact ⟨fun _ => rfl, fun _ => C.dualGraph.reachable_refl H _⟩
        · exact ⟨fun h => absurd (C.dualGraph.reachable_trans H h02 (C.dualGraph.reachable_symm H h)) h01, fun h => by cases h⟩
      · refine ⟨0, fun t => ?_⟩
        fin_cases t
        · exact ⟨fun _ => rfl, fun _ => C.dualGraph.reachable_refl H _⟩
        · exact ⟨fun h => absurd h h01, fun h => by cases h⟩
        · exact ⟨fun h => absurd (C.dualGraph.reachable_trans H h (C.dualGraph.reachable_symm H h12)) h01, fun h => by cases h⟩
  obtain ⟨t₀, ht₀⟩ := hex_t0
  -- Define component `A` of `C.rimFace t₀`, and separating boundary `γ_sep = ∂ (1_A)`.
  let A : Finset C.FaceIdx := Finset.univ.filter fun i =>
    C.dualGraph.Reachable H (C.rimFace t₀) i
  have hA_iff : ∀ i j : C.FaceIdx,
      C.dualGraph.Reachable H i j ↔ (i ∈ A ↔ j ∈ A) := by
    intro i j
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hij
      exact ⟨fun hi => C.dualGraph.reachable_trans H hi hij,
             fun hj => C.dualGraph.reachable_trans H hj (C.dualGraph.reachable_symm H hij)⟩
    · intro hiff
      by_cases hi : C.dualGraph.Reachable H (C.rimFace t₀) i
      · exact C.dualGraph.reachable_trans H (C.dualGraph.reachable_symm H hi) (hiff.mp hi)
      · have hj : ¬ C.dualGraph.Reachable H (C.rimFace t₀) j := fun h => hi (hiff.mpr h)
        rcases htwo_comp (C.rimFace t₀) i j with h | h | h
        · exact absurd h hi
        · exact absurd h hj
        · exact h
  let γ_sep : C.EdgeIdx → ZMod 2 := C.boundary (fun i => if i ∈ A then 1 else 0)
  have hγ_sep_eq : ∀ k : C.EdgeIdx,
      γ_sep k = 1 ↔ ¬ C.dualGraph.Reachable H (C.face1 k) (C.face2 k) := by
    intro k
    change C.boundary (fun i => if i ∈ A then 1 else 0) k = 1 ↔ _
    rw [C.boundary_apply, hA_iff (C.face1 k) (C.face2 k)]
    by_cases h1 : C.face1 k ∈ A <;> by_cases h2 : C.face2 k ∈ A
    · simp only [h1, h2, ↓reduceIte, iff_self, not_true_eq_false]; decide
    · simp only [h1, h2, ↓reduceIte, add_zero]; decide
    · simp only [h1, h2, ↓reduceIte, zero_add]; decide
    · simp only [h1, h2, ↓reduceIte, add_zero, iff_self, not_true_eq_false]; decide
  -- Compute the rim-vertex degree of `γ_sep`: `1` at `(rEdge t₀).1` and `(rEdge t₀).2`, `0` at `rOpp t₀`!
  have hγ_sep_rim : ∀ r : Fin C.n, r.val < 3 →
      (∑ k : C.EdgeIdx, if memEdge r C.intEdges[k] then γ_sep k else 0) =
      if memEdge r (C.rEdge t₀) then (1 : ZMod 2) else 0 := by
    intro r _
    rw [C.rimVert_boundary_indicator A r]
    have hterm : ∀ t : Fin 3,
        (if memEdge r (C.rEdge t) ∧ C.rimFace t ∈ A then (1 : ZMod 2) else 0) =
        if t = t₀ then (if memEdge r (C.rEdge t₀) then 1 else 0) else 0 := by
      intro t
      have htA : C.rimFace t ∈ A ↔ t = t₀ := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ht₀ t
      by_cases hteq : t = t₀
      · subst hteq; simp [htA]
      · simp [htA, hteq]
    simp_rw [hterm, Finset.sum_ite_eq']
    simp
  -- Key characterization of ANY `γ ∈ ker δᵀ` vanishing on `Fstar`: either `γ = 0` or `γ = γ_sep`!
  have hker_dichotomy : ∀ γ : C.EdgeIdx → ZMod 2,
      γ ∈ LinearMap.ker C.deltaT → (∀ k ∈ Fstar, γ k = 0) →
      γ = 0 ∨ γ = γ_sep := by
    intro γ hker hzeroF
    rw [← C.range_boundary_eq_ker_deltaT] at hker
    rcases hker with ⟨a, rfl⟩
    have hstep : ∀ i j : C.FaceIdx, C.dualGraph.adj Fstar i j → a i = a j := by
      intro i j ⟨k, hkF, hend⟩
      have h0 : C.boundary a k = 0 := hzeroF k hkF
      rw [C.boundary_apply] at h0
      have h12 : a (C.face1 k) = a (C.face2 k) := by
        have := congr_arg (· + a (C.face2 k)) h0
        simpa [add_assoc, CharTwo.add_self_eq_zero] using this
      rcases hend with h | h
      · have hi : C.face1 k = i := (Prod.mk.inj h).1
        have hj : C.face2 k = j := (Prod.mk.inj h).2
        rw [← hi, ← hj]; exact h12
      · have hi : C.face2 k = i := (Prod.mk.inj h).2
        have hj : C.face1 k = j := (Prod.mk.inj h).1
        rw [← hi, ← hj]; exact h12.symm
    have hconst_reach : ∀ i j : C.FaceIdx, C.dualGraph.Reachable H i j → a i = a j := by
      intro i j hij
      have hF := (hFstarReach i j).mpr hij
      clear hij
      induction hF with
      | refl => rfl
      | tail _ hxy ih => exact ih.trans (hstep _ _ hxy)
    -- Pick a face `iB ∉ A` (e.g. one of the other 2 rim faces!).
    have hexB : ∃ iB : C.FaceIdx, iB ∉ A := by
      let t1 : Fin 3 := if t₀ = 0 then 1 else 0
      have ht1 : t1 ≠ t₀ := by fin_cases t₀ <;> decide
      refine ⟨C.rimFace t1, ?_⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact mt (ht₀ t1).mp ht1
    obtain ⟨iB, hiB⟩ := hexB
    let cA := a (C.rimFace t₀)
    let cB := a iB
    have ha_val : ∀ i : C.FaceIdx, a i = if i ∈ A then cA else cB := by
      intro i
      by_cases hi : i ∈ A
      · simp only [hi, ↓reduceIte]
        exact (hconst_reach (C.rimFace t₀) i (Finset.mem_filter.mp hi).2).symm
      · simp only [hi, ↓reduceIte]
        have hreach : C.dualGraph.Reachable H iB i :=
          (hA_iff iB i).mpr ⟨fun h => absurd h hiB, fun h => absurd h hi⟩
        exact (hconst_reach iB i hreach).symm
    by_cases hc : cA = cB
    · left
      funext k
      rw [C.boundary_apply, ha_val, ha_val, hc]
      split_ifs <;> exact CharTwo.add_self_eq_zero cB
    · right
      funext k
      change C.boundary a k = C.boundary (fun i => if i ∈ A then 1 else 0) k
      rw [C.boundary_apply, C.boundary_apply, ha_val, ha_val]
      rcases CapComplex.zmod2_eq_zero_or_one cA with h1 | h1 <;>
        rcases CapComplex.zmod2_eq_zero_or_one cB with h2 | h2
      · exact absurd (h1.trans h2.symm) hc
      · rw [h1, h2]
        by_cases hm1 : C.face1 k ∈ A <;> by_cases hm2 : C.face2 k ∈ A <;>
          simp only [hm1, hm2, ↓reduceIte] <;> decide
      · rw [h1, h2]
      · exact absurd (h1.trans h2.symm) hc
  -- Step 3: Pick ANY crossing edge `e*` with `γ_sep e* = 1` (exists since full dual graph is connected!).
  have hex_cross : ∃ eStar : C.EdgeIdx, ¬ C.dualGraph.Reachable H (C.face1 eStar) (C.face2 eStar) := by
    let t1 : Fin 3 := if t₀ = 0 then 1 else 0
    have ht1 : t1 ≠ t₀ := by fin_cases t₀ <;> decide
    have hnot : ¬ C.dualGraph.Reachable H (C.rimFace t₀) (C.rimFace t1) := mt (ht₀ t1).mp ht1
    have hfind : ∀ a b : C.FaceIdx, Relation.ReflTransGen (dualAdj C.faces C.intEdges) a b →
        C.dualGraph.Reachable H (C.rimFace t₀) a → ¬ C.dualGraph.Reachable H (C.rimFace t₀) b →
        ∃ eStar : C.EdgeIdx, ¬ C.dualGraph.Reachable H (C.face1 eStar) (C.face2 eStar) := by
      intro a b hpath
      induction hpath with
      | refl => intro h1 h2; exact absurd h1 h2
      | @tail x y _ hxy ih =>
        intro ha hy
        by_cases hx : C.dualGraph.Reachable H (C.rimFace t₀) x
        · rcases hxy with ⟨hne, e, he, hxf, hyf⟩
          obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem he
          have hx' : edgeInFace C.intEdges[(⟨k, hk⟩ : C.EdgeIdx)] C.faces[x] := by simpa [hkeq] using hxf
          have hy' : edgeInFace C.intEdges[(⟨k, hk⟩ : C.EdgeIdx)] C.faces[y] := by simpa [hkeq] using hyf
          rw [C.edgeInFace_iff_eq_face1_or_face2] at hx' hy'
          refine ⟨⟨k, hk⟩, fun hreach => hy ?_⟩
          rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
          · exact absurd rfl hne
          · exact C.dualGraph.reachable_trans H hx hreach
          · exact C.dualGraph.reachable_trans H hx (C.dualGraph.reachable_symm H hreach)
          · exact absurd rfl hne
        · exact ih ha hx
    exact hfind (C.rimFace t₀) (C.rimFace t1) (C.dual_connected _ _)
      (C.dualGraph.reachable_refl H _) hnot
  obtain ⟨eStar, heStar_cross⟩ := hex_cross
  have heStar_notF : eStar ∉ Fstar := fun h => heStar_cross ((hFstarReach _ _).mp (C.dualGraph.reachable_edge h))
  -- Adding `eStar` to `Fstar` yields a CONNECTED dual spanning tree `Tstar := insert eStar Fstar`!
  let Tstar : Finset C.EdgeIdx := insert eStar Fstar
  have hTstar_conn : C.dualGraph.Connected Tstar := by
    have : Nonempty C.FaceIdx := ⟨⟨0, C.faces_nonempty⟩⟩
    rw [C.dualGraph.connected_iff_numComponents_eq_one]
    have hnot_Fstar : ¬ C.dualGraph.Reachable Fstar (C.face1 eStar) (C.face2 eStar) :=
      fun h => heStar_cross ((hFstarReach _ _).mp h)
    have hdec := C.dualGraph.numComponents_insert_of_not_reachable Fstar eStar hnot_Fstar
    have hnc_Fstar : C.dualGraph.numComponents Fstar = 2 := by rw [hFstarNC, hcomp2]
    change C.dualGraph.numComponents (insert eStar Fstar) = 1
    omega
  -- Let `Ecut := univ \ Fstar` and `Ecut' := univ \ Tstar = Ecut.erase eStar`!
  let Ecut : Finset C.EdgeIdx := Finset.univ \ Fstar
  let Ecut' : Finset C.EdgeIdx := Finset.univ \ Tstar
  have heStar_Ecut : eStar ∈ Ecut := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, heStar_notF⟩
  have hEcut_eq : Ecut = insert eStar Ecut' := by
    ext k
    simp only [Ecut, Ecut', Tstar, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases h : k = eStar
    · subst h; simp [heStar_notF]
    · simp [h]
  have heStar_notEcut' : eStar ∉ Ecut' := by
    simp [Ecut', Tstar]
  -- By the EXACT Part 1 argument on `Tstar`, `Ecut'` is an acyclic rim-rooted forest of size `C.n - 3`!
  have htrail'_ker : ∀ {u v : Fin C.n} {P : List C.EdgeIdx},
      C.primalGraph.IsTrail Ecut' u v P →
      (u = v ∨ (u.val < 3 ∧ v.val < 3)) →
      P = [] := by
    intro u v P hP huv
    let γ : C.EdgeIdx → ZMod 2 := fun k => if k ∈ P.toFinset then 1 else 0
    have hker : γ ∈ LinearMap.ker C.deltaT := by
      rw [LinearMap.mem_ker]
      funext w
      rw [C.deltaT_apply_eq_sum]
      have hsum : (∑ k : C.EdgeIdx,
          if w.1 = (C.primalGraph.endpts k).1 ∨ w.1 = (C.primalGraph.endpts k).2 then γ k else 0) =
          ∑ k ∈ P.toFinset,
          if w.1 = (C.primalGraph.endpts k).1 ∨ w.1 = (C.primalGraph.endpts k).2 then (1 : ZMod 2) else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ P.toFinset)]
        · refine Finset.sum_congr rfl fun k hk => ?_
          simp only [γ, hk, ↓reduceIte]
        · intro k _ hk
          simp only [γ, hk, ↓reduceIte, ite_self]
      rw [hsum, C.primalGraph.trail_zmod2_boundary hP w.1]
      rcases huv with rfl | ⟨hu, hv⟩
      · exact CharTwo.add_self_eq_zero _
      · have hwu : w.1 ≠ u := fun h => by
          have hw := w.2; have hnr := C.nRim_eq; rw [h] at hw; omega
        have hwv : w.1 ≠ v := fun h => by
          have hw := w.2; have hnr := C.nRim_eq; rw [h] at hw; omega
        simp [hwu, hwv]
    have hzeroT : ∀ k ∈ Tstar, γ k = 0 := by
      intro k hkT
      have hkP : k ∉ P.toFinset := fun hmem =>
        (Finset.mem_sdiff.mp (hP.1.mem_edges (List.mem_toFinset.mp hmem))).2 hkT
      simp only [γ, hkP, ↓reduceIte]
    have hγ0 : γ = 0 := C.toCapComplex.eq_zero_of_mem_ker_deltaT_of_dual_connected hTstar_conn hker hzeroT
    cases P with
    | nil => rfl
    | cons e P' =>
      exfalso; have := congr_fun hγ0 e; simp [γ] at this
  have hEcut'_acyc : C.primalGraph.IsAcyclic Ecut' := by
    intro e he hreach
    obtain ⟨P, hP⟩ := (C.primalGraph.reachable_iff_exists_trail (Ecut'.erase e) _ _).mp
      (C.primalGraph.reachable_symm _ hreach)
    have heP : e ∉ P := fun hmem => (Finset.mem_erase.mp (hP.1.mem_edges hmem)).1 rfl
    have htrail : C.primalGraph.IsTrail Ecut' (C.primalGraph.endpts e).1 (C.primalGraph.endpts e).1 (e :: P) :=
      ⟨FinGraph.IsWalk.cons he (Or.inl rfl) (hP.1.mono (Finset.erase_subset e Ecut')),
       List.nodup_cons.mpr ⟨heP, hP.2⟩⟩
    exact List.cons_ne_nil e P (htrail'_ker htrail (Or.inl rfl))
  have hEcut'_sep : ∀ r₁ ∈ C.rimVerts, ∀ r₂ ∈ C.rimVerts, r₁ ≠ r₂ →
      ¬ C.primalGraph.Reachable Ecut' r₁ r₂ := by
    intro r₁ hr₁ r₂ hr₂ hne hreach
    obtain ⟨P, hP⟩ := (C.primalGraph.reachable_iff_exists_trail Ecut' r₁ r₂).mp hreach
    have h1 : r₁.val < 3 := by have := (C.mem_rimVerts r₁).mp hr₁; have := C.nRim_eq; omega
    have h2 : r₂.val < 3 := by have := (C.mem_rimVerts r₂).mp hr₂; have := C.nRim_eq; omega
    have hnil : P = [] := htrail'_ker hP (Or.inr ⟨h1, h2⟩)
    rw [hnil] at hP; cases hP.1; exact hne rfl
  have hEcut'_card : Ecut'.card + C.rimVerts.card = Fintype.card (Fin C.n) := by
    have hTcard : Tstar.card = C.faces.length - 1 := by
      rw [Finset.card_insert_of_notMem heStar_notF]; omega
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Tstar), Finset.card_univ, Fintype.card_fin,
      C.card_rimVerts, Fintype.card_fin, C.euler, hTcard]
    have := C.faces_nonempty; have := C.nRim_le; omega
  -- Every vertex reaches a unique rim vertex in `Ecut'`!
  obtain ⟨par', dist', hpar'_root, hpar'_nonroot, hiter', _, _⟩ :=
    C.primalGraph.exists_rooted_parent Ecut' C.rimVerts hEcut'_acyc hEcut'_card hEcut'_sep
  have hex_rim' : ∀ v : Fin C.n, ∃ r ∈ C.rimVerts, C.primalGraph.Reachable Ecut' v r := by
    intro v
    obtain ⟨r, hr, hreach⟩ := hiter' v
    refine ⟨r, hr, ?_⟩
    have hstep_iter : ∀ k (x : Fin C.n), C.primalGraph.Reachable Ecut' x (par'^[k] x) := by
      intro k
      induction k with
      | zero => intro x; exact C.primalGraph.reachable_refl _ _
      | succ k ih =>
        intro x
        rw [Function.iterate_succ_apply]
        by_cases hx : x ∈ C.rimVerts
        · rw [(hpar'_root x hx).1]; exact ih x
        · exact Relation.ReflTransGen.head (hpar'_nonroot x hx).1 (ih (par' x))
    rw [← hreach]
    exact hstep_iter (dist' v) v
  -- Step 4: Endpoints `(u*, v*)` of `eStar` reach DISTINCT rim vertices `r_u ≠ r_v` in `Ecut'`!
  let uStar := (C.primalGraph.endpts eStar).1
  let vStar := (C.primalGraph.endpts eStar).2
  obtain ⟨ru, hru_rim, hru_reach⟩ := hex_rim' uStar
  obtain ⟨rv, hrv_rim, hrv_reach⟩ := hex_rim' vStar
  have hru_ne_rv : ru ≠ rv := by
    intro heq
    subst heq
    -- Then `uStar` and `vStar` are connected in `Ecut'`, forming a closed trail `eStar :: Q` in `Ecut`!
    have huv_reach : C.primalGraph.Reachable Ecut' vStar uStar :=
      C.primalGraph.reachable_trans _ hrv_reach (C.primalGraph.reachable_symm _ hru_reach)
    obtain ⟨Q, hQ⟩ := (C.primalGraph.reachable_iff_exists_trail Ecut' vStar uStar).mp huv_reach
    have heQ : eStar ∉ Q := fun h => heStar_notEcut' (hQ.1.mem_edges h)
    have hC : C.primalGraph.IsTrail Ecut uStar uStar (eStar :: Q) :=
      ⟨FinGraph.IsWalk.cons heStar_Ecut (Or.inl rfl)
        (hQ.1.mono (by rw [hEcut_eq]; exact Finset.subset_insert _ _)),
       List.nodup_cons.mpr ⟨heQ, hQ.2⟩⟩
    let γC : C.EdgeIdx → ZMod 2 := fun k => if k ∈ (eStar :: Q).toFinset then 1 else 0
    have hγC_deg : ∀ w : Fin C.n,
        (∑ k : C.EdgeIdx, if memEdge w C.intEdges[k] then γC k else 0) = 0 := by
      intro w
      have hsum : (∑ k : C.EdgeIdx, if memEdge w C.intEdges[k] then γC k else 0) =
          ∑ k ∈ (eStar :: Q).toFinset,
          if w = (C.primalGraph.endpts k).1 ∨ w = (C.primalGraph.endpts k).2 then (1 : ZMod 2) else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ (eStar :: Q).toFinset)]
        · refine Finset.sum_congr rfl fun k hk => ?_
          simp only [γC, hk, ↓reduceIte]; rfl
        · intro k _ hk
          simp only [γC, hk, ↓reduceIte, ite_self]
      rw [hsum, C.primalGraph.trail_zmod2_boundary hC w]
      exact CharTwo.add_self_eq_zero _
    have hγC_ker : γC ∈ LinearMap.ker C.deltaT := by
      rw [LinearMap.mem_ker]; funext w
      rw [C.deltaT_apply_eq_sum]; exact hγC_deg w.1
    have hγC_zeroF : ∀ k ∈ Fstar, γC k = 0 := by
      intro k hkF
      have hknot : k ∉ (eStar :: Q).toFinset := fun h =>
        (Finset.mem_sdiff.mp (hC.1.mem_edges (List.mem_toFinset.mp h))).2 hkF
      simp only [γC, hknot, ↓reduceIte]
    have hγC_ne0 : γC ≠ 0 := by
      intro h; have := congr_fun h eStar; simp [γC] at this
    have hγC_eq : γC = γ_sep := (hker_dichotomy γC hγC_ker hγC_zeroF).resolve_left hγC_ne0
    -- Evaluate degree at rim vertex `ra := (C.rEdge t₀).1`: `0` in `γC`, `1` in `γ_sep`!
    let ra := (C.rEdge t₀).1
    have hra_lt : ra.val < 3 := by fin_cases t₀ <;> simp [ra, rEdge, triRimEdge]
    have h0 := hγC_deg ra
    rw [hγC_eq, hγ_sep_rim ra hra_lt] at h0
    have hmem_ra : memEdge ra (C.rEdge t₀) := Or.inl rfl
    simp [hmem_ra] at h0
  -- Step 5: Since `ru ≠ rv`, `uStar` and `vStar` are NOT connected in `Ecut'`, so `Ecut` IS ACYCLIC!
  have huv_not_reach : ¬ C.primalGraph.Reachable Ecut' uStar vStar := by
    intro hreach
    exact hEcut'_sep ru hru_rim rv hrv_rim hru_ne_rv
      (C.primalGraph.reachable_trans _ (C.primalGraph.reachable_symm _ hru_reach)
        (C.primalGraph.reachable_trans _ hreach hrv_reach))
  have hEcut_acyc : C.primalGraph.IsAcyclic Ecut := by
    rw [hEcut_eq]
    exact C.primalGraph.isAcyclic_insert_of_not_reachable heStar_notEcut' hEcut'_acyc huv_not_reach
  -- Step 6: Build the simple trail `P0` in `Ecut` from `ru` to `rv` passing through `eStar`,
  -- prove its indicator equals `γ_sep`, and deduce `{ru, rv} = {(rEdge t₀).1, (rEdge t₀).2}`!
  obtain ⟨Pu, hPu⟩ := (C.primalGraph.reachable_iff_exists_trail Ecut' ru uStar).mp
    (C.primalGraph.reachable_symm _ hru_reach)
  obtain ⟨Pv, hPv⟩ := (C.primalGraph.reachable_iff_exists_trail Ecut' vStar rv).mp hrv_reach
  have hwalk0 : C.primalGraph.IsWalk Ecut ru rv (Pu ++ eStar :: Pv) :=
    (hPu.1.mono (by rw [hEcut_eq]; exact Finset.subset_insert _ _)).append
      (FinGraph.IsWalk.cons heStar_Ecut (Or.inl rfl)
        (hPv.1.mono (by rw [hEcut_eq]; exact Finset.subset_insert _ _)))
  obtain ⟨P0, hP0, _⟩ := C.primalGraph.exists_trail_of_walk hwalk0
  -- Notice `P0` MUST be nonempty (since `ru ≠ rv`) and its indicator `γP` lies in `ker δᵀ`!
  let γP : C.EdgeIdx → ZMod 2 := fun k => if k ∈ P0.toFinset then 1 else 0
  have hγP_deg : ∀ w : Fin C.n,
      (∑ k : C.EdgeIdx, if memEdge w C.intEdges[k] then γP k else 0) =
      (if w = ru then (1 : ZMod 2) else 0) + (if w = rv then 1 else 0) := by
    intro w
    have hsum : (∑ k : C.EdgeIdx, if memEdge w C.intEdges[k] then γP k else 0) =
        ∑ k ∈ P0.toFinset,
        if w = (C.primalGraph.endpts k).1 ∨ w = (C.primalGraph.endpts k).2 then (1 : ZMod 2) else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ P0.toFinset)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        simp only [γP, hk, ↓reduceIte]; rfl
      · intro k _ hk
        simp only [γP, hk, ↓reduceIte, ite_self]
    rw [hsum, C.primalGraph.trail_zmod2_boundary hP0 w]
  have hγP_ker : γP ∈ LinearMap.ker C.deltaT := by
    rw [LinearMap.mem_ker]; funext w
    rw [C.deltaT_apply_eq_sum]
    change (∑ k : C.EdgeIdx, if memEdge w.1 C.intEdges[k] then γP k else 0) = 0
    rw [hγP_deg w.1]
    have hwu : w.1 ≠ ru := fun h => by
      have hw := w.2; have hru := (C.mem_rimVerts ru).mp hru_rim; rw [h] at hw; omega
    have hwv : w.1 ≠ rv := fun h => by
      have hw := w.2; have hrv := (C.mem_rimVerts rv).mp hrv_rim; rw [h] at hw; omega
    simp [hwu, hwv]
  have hγP_zeroF : ∀ k ∈ Fstar, γP k = 0 := by
    intro k hkF
    have hknot : k ∉ P0.toFinset := fun h =>
      (Finset.mem_sdiff.mp (hP0.1.mem_edges (List.mem_toFinset.mp h))).2 hkF
    simp only [γP, hknot, ↓reduceIte]
  have hγP_ne0 : γP ≠ 0 := by
    intro h0
    cases P0 with
    | nil => cases hP0.1; exact hru_ne_rv rfl
    | cons e _ => have := congr_fun h0 e; simp [γP] at this
  have hγP_eq : γP = γ_sep := (hker_dichotomy γP hγP_ker hγP_zeroF).resolve_left hγP_ne0
  -- Compare rim-vertex degrees of `γP` and `γ_sep` to identify `{ru, rv} = {(rEdge t₀).1, (rEdge t₀).2}`!
  have hrim_match : ∀ r : Fin C.n, r.val < 3 →
      ((r = ru ∨ r = rv) ↔ memEdge r (C.rEdge t₀)) := by
    intro r hr
    have hdeg := hγP_deg r
    rw [hγP_eq, hγ_sep_rim r hr] at hdeg
    by_cases h1 : r = ru <;> by_cases h2 : r = rv <;> by_cases h3 : memEdge r (C.rEdge t₀)
    · exact absurd (h1.symm.trans h2) hru_ne_rv
    · exact absurd (h1.symm.trans h2) hru_ne_rv
    · exact ⟨fun _ => h3, fun _ => Or.inl h1⟩
    · simp only [h3, h2, ↓reduceIte] at hdeg
      simp only [h1, ↓reduceIte, add_zero] at hdeg
      exact absurd hdeg (by decide)
    · exact ⟨fun _ => h3, fun _ => Or.inr h2⟩
    · simp only [h3, h1, ↓reduceIte] at hdeg
      simp only [h2, ↓reduceIte, zero_add] at hdeg
      exact absurd hdeg (by decide)
    · simp only [h3, h1, h2, ↓reduceIte, add_zero] at hdeg
      exact absurd hdeg (by decide)
    · exact ⟨fun h => h.elim (fun x => absurd x h1) (fun x => absurd x h2), fun h => absurd h h3⟩
  have hra_lt : (C.rEdge t₀).1.val < 3 := by fin_cases t₀ <;> simp [rEdge, triRimEdge]
  have hrb_lt : (C.rEdge t₀).2.val < 3 := by fin_cases t₀ <;> simp [rEdge, triRimEdge]
  have hrc_lt : (C.rOpp t₀).val < 3 := by fin_cases t₀ <;> simp [rOpp, triRimOpposite]
  have hra_ne_rb : (C.rEdge t₀).1 ≠ (C.rEdge t₀).2 := by fin_cases t₀ <;> simp [rEdge, triRimEdge]
  have hrc_not_mem : ¬ memEdge (C.rOpp t₀) (C.rEdge t₀) := by
    fin_cases t₀ <;> simp [rOpp, rEdge, triRimOpposite, triRimEdge, memEdge]
  have hpair_eq : (ru = (C.rEdge t₀).1 ∧ rv = (C.rEdge t₀).2) ∨
      (ru = (C.rEdge t₀).2 ∧ rv = (C.rEdge t₀).1) := by
    have ha := (hrim_match (C.rEdge t₀).1 hra_lt).mpr (Or.inl rfl)
    have hb := (hrim_match (C.rEdge t₀).2 hrb_lt).mpr (Or.inr rfl)
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact absurd (ha.trans hb.symm) hra_ne_rb
    · left; exact ⟨ha.symm, hb.symm⟩
    · right; exact ⟨hb.symm, ha.symm⟩
    · exact absurd (ha.trans hb.symm) hra_ne_rb
  -- Orient `P_bridge` from `(C.rEdge t₀).1` to `(C.rEdge t₀).2`!
  have hex_bridge : ∃ P_bridge : List C.EdgeIdx,
      C.primalGraph.IsTrail Ecut (C.rEdge t₀).1 (C.rEdge t₀).2 P_bridge ∧
      ∀ k : C.EdgeIdx, k ∈ P_bridge ↔ k ∈ P0 := by
    rcases hpair_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨P0, ⟨h1 ▸ h2 ▸ hP0.1, hP0.2⟩, fun _ => Iff.rfl⟩
    · exact ⟨P0.reverse, ⟨(h1 ▸ h2 ▸ hP0.1).reverse, List.nodup_reverse.mpr hP0.2⟩,
        fun k => List.mem_reverse⟩
  obtain ⟨P_bridge, hP_bridge, hP_mem_iff⟩ := hex_bridge
  have hP_cross_iff : ∀ k : C.EdgeIdx,
      k ∈ P_bridge ↔ ¬ C.dualGraph.Reachable H (C.face1 k) (C.face2 k) := by
    intro k
    rw [hP_mem_iff k, ← hγ_sep_eq k, ← hγP_eq]
    simp only [γP, List.mem_toFinset]
    by_cases hk : k ∈ P0 <;> simp [hk]
  -- Step 7: Build the 2-piece parent map `par` rooted at `R₂ := {(C.rEdge t₀).2, C.rOpp t₀}`!
  let rb := (C.rEdge t₀).2
  let rc := C.rOpp t₀
  have hrb_ne_rc : rb ≠ rc := fun h => hrc_not_mem (Or.inr h.symm)
  let R2 : Finset (Fin C.n) := {rb, rc}
  have hR2_card : R2.card = 2 := Finset.card_pair hrb_ne_rc
  have hEcut_card : Ecut.card + R2.card = Fintype.card (Fin C.n) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Fstar), Finset.card_univ, Fintype.card_fin,
      hR2_card, Fintype.card_fin, C.euler, C.nRim_eq]
    have := C.three_le_n; omega
  have hEcut_sep2 : ∀ r₁ ∈ R2, ∀ r₂ ∈ R2, r₁ ≠ r₂ → ¬ C.primalGraph.Reachable Ecut r₁ r₂ := by
    -- `rc` is NOT connected to `rb` in `Ecut = insert eStar Ecut'` because `rc ≠ ru, rv`!
    have hrc_not_rb : ¬ C.primalGraph.Reachable Ecut rb rc := by
      rw [hEcut_eq, C.primalGraph.reachable_insert_iff]
      have hrb_rim : rb ∈ C.rimVerts := (C.mem_rimVerts rb).mpr (by rw [C.nRim_eq]; exact hrb_lt)
      have hrc_rim : rc ∈ C.rimVerts := (C.mem_rimVerts rc).mpr (by rw [C.nRim_eq]; exact hrc_lt)
      have hrc_ne_ru : rc ≠ ru := fun h => hrc_not_mem ((hrim_match rc hrc_lt).mp (Or.inl h))
      have hrc_ne_rv : rc ≠ rv := fun h => hrc_not_mem ((hrim_match rc hrc_lt).mp (Or.inr h))
      rintro (h | ⟨_, h2⟩ | ⟨_, h2⟩)
      · exact hEcut'_sep rb hrb_rim rc hrc_rim hrb_ne_rc h
      · exact hEcut'_sep rv hrv_rim rc hrc_rim hrc_ne_rv.symm
          (C.primalGraph.reachable_trans _ (C.primalGraph.reachable_symm _ hrv_reach) h2)
      · exact hEcut'_sep ru hru_rim rc hrc_rim hrc_ne_ru.symm
          (C.primalGraph.reachable_trans _ (C.primalGraph.reachable_symm _ hru_reach) h2)
    intro r₁ hr₁ r₂ hr₂ hne
    rcases Finset.mem_insert.mp hr₁ with rfl | hr₁' <;>
      rcases Finset.mem_insert.mp hr₂ with rfl | hr₂'
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.mp hr₂']; exact hrc_not_rb
    · rw [Finset.mem_singleton.mp hr₁']
      exact fun h => hrc_not_rb (C.primalGraph.reachable_symm _ h)
    · rw [Finset.mem_singleton.mp hr₁', Finset.mem_singleton.mp hr₂'] at hne
      exact absurd rfl hne
  obtain ⟨par, dist, hpar_root, hpar_nonroot, hiter, hedge_par, _⟩ :=
    C.primalGraph.exists_rooted_parent Ecut R2 hEcut_acyc hEcut_card hEcut_sep2
  -- Bound `dist v < C.n` identically to Part 1.
  have hdist_lt : ∀ v : Fin C.n, dist v < C.n := by
    intro v
    have hdist_iter : ∀ j, j ≤ dist v → dist (par^[j] v) + j = dist v := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hle
        have hdj : dist (par^[j] v) + j = dist v := ih (by omega)
        have hnotR : par^[j] v ∉ R2 := fun hR => by have := (hpar_root _ hR).2; omega
        have hstep := (hpar_nonroot _ hnotR).2
        rw [Function.iterate_succ_apply']; omega
    have hinj : Function.Injective (fun i : Fin (dist v + 1) => par^[i.val] v) := by
      intro a b hab
      dsimp only at hab
      have ha := hdist_iter a.val (Nat.lt_succ_iff.mp a.isLt)
      have hb := hdist_iter b.val (Nat.lt_succ_iff.mp b.isLt)
      rw [hab] at ha; exact Fin.ext (by omega)
    have hcard_le := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hcard_le
    omega
  -- Verify exact complement `k ∉ Fstar ↔ par e.1 = e.2 ∨ par e.2 = e.1`.
  have hcompl : ∀ k : C.EdgeIdx,
      k ∉ Fstar ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1 := by
    intro k
    constructor
    · intro hkF
      exact hedge_par k (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hkF⟩)
    · intro hpar
      have hkE : k ∈ Ecut := by
        rcases hpar with h1 | h2
        · have huR : C.intEdges[k].1 ∉ R2 := fun hr =>
            C.primalGraph.loopless k ((hpar_root _ hr).1.symm.trans h1)
          rcases (hpar_nonroot _ huR).1 with ⟨k', hk'E, hend'⟩
          have heq : k = k' := C.edgeIdx_unique (by
            rcases hend' with h' | h'
            · left; exact Prod.ext (Prod.mk.inj h').1.symm (h1.symm.trans (Prod.mk.inj h').2.symm)
            · right; exact ⟨(Prod.mk.inj h').2.symm, h1.symm.trans (Prod.mk.inj h').1.symm⟩)
          exact heq ▸ hk'E
        · have hvR : C.intEdges[k].2 ∉ R2 := fun hr =>
            C.primalGraph.loopless k (((hpar_root _ hr).1.symm.trans h2).symm)
          rcases (hpar_nonroot _ hvR).1 with ⟨k', hk'E, hend'⟩
          have heq : k = k' := C.edgeIdx_unique (by
            rcases hend' with h' | h'
            · right; exact ⟨h2.symm.trans (Prod.mk.inj h').2.symm, (Prod.mk.inj h').1.symm⟩
            · left; exact Prod.ext (h2.symm.trans (Prod.mk.inj h').1.symm) (Prod.mk.inj h').2.symm)
          exact heq ▸ hk'E
      exact (Finset.mem_sdiff.mp hkE).2
  refine ⟨t₀, Fstar, P_bridge, par, hFstarH, hFstarAcyc, hFstarCard, hFstarReach,
    hEcut_acyc, hP_bridge, hP_cross_iff,
    (hpar_root rb (Finset.mem_insert_self rb {rc})).1,
    (hpar_root rc (Finset.mem_insert_of_mem (Finset.mem_singleton_self rc))).1, ?_, ?_, hcompl⟩
  · intro v hvb hvc
    have hvR : v ∉ R2 := by
      simp only [R2, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hvb, hvc⟩
    rcases (hpar_nonroot v hvR).1 with ⟨k, _, hend⟩
    have hkmem : C.intEdges[k] ∈ C.intEdges := List.getElem_mem k.isLt
    rcases hend with h | h
    · left; exact h ▸ hkmem
    · right; exact h ▸ hkmem
  · intro v
    obtain ⟨r, hr, hreach⟩ := hiter v
    refine ⟨dist v, hdist_lt v, ?_⟩
    rw [hreach]
    simpa [R2] using hr

end TriRimCap

/-- **Theorem 3 — 2-Cap Lens 5-Case Dual-Tree Theorem (`lens_five_case_reduction`)**:
Given a connected development `φ` of a 2-cap lens formed by two disjoint 3-rim caps `C₊, C₋`
whose ONLY possible inter-cap hinges lie across the 3 pairs of rim faces `(rimFace t, rimFace t)`:
EITHER
1. `IsConnected (C₊.faceFinsets pts₊) φ` (1-piece rim forest on `C₊`), OR
2. `IsConnected (C₋.faceFinsets pts₋) φ` (1-piece rim forest on `C₋`), OR
3. (**3 remaining cases, indexed by `t₀ : Fin 3`**): ALL 3 rim edges are hinged between `C₊` and `C₋`,
   AND on `C₋` there exist a dual spanning forest `F*` of hinged interior edges (`F*.card + 2 = C₋.faces.length`),
   a unique bridge trail `P_bridge` in `E_cut = univ \ F*` connecting the two endpoints of rim edge `t₀`,
   and a 2-piece parent map `par` rooted at `{(C₋.rEdge t₀).2, C₋.rOpp t₀}` such that:
   - every interior edge off `E_cut` is hinged in `C₋`,
   - every cut edge `k ∈ E_cut` NOT on `P_bridge` has both incident faces connected by a hinged dual
     path **entirely inside `C₋`** (in `F*`)! -/
theorem lens_five_case_reduction
    (Ctop Cbot : TriRimCap)
    (ptsTop : Fin Ctop.n → E3) (ptsBot : Fin Cbot.n → E3)
    (hptsBot : Function.Injective ptsBot)
    (hface_injBot : Function.Injective (Cbot.faceFinset ptsBot))
    (hsharedBot : ∀ (i j : Cbot.FaceIdx), i ≠ j → ∀ (u v : Fin Cbot.n), u < v →
      edgeInFace (u, v) Cbot.faces[i] → edgeInFace (u, v) Cbot.faces[j] → (u, v) ∈ Cbot.intEdges)
    (hdisj : Disjoint (Ctop.faceFinsets ptsTop) (Cbot.faceFinsets ptsBot))
    (φ : Finset E3 → E3 → E2)
    (hbridges : ∀ A ∈ Ctop.faceFinsets ptsTop, ∀ B ∈ Cbot.faceFinsets ptsBot, Hinged φ A B →
      ∃ t : Fin 3, A = Ctop.faceFinset ptsTop (Ctop.rimFace t) ∧ B = Cbot.faceFinset ptsBot (Cbot.rimFace t))
    (hconn : IsConnected (Ctop.faceFinsets ptsTop ∪ Cbot.faceFinsets ptsBot) φ) :
    IsConnected (Ctop.faceFinsets ptsTop) φ ∨
    IsConnected (Cbot.faceFinsets ptsBot) φ ∨
    ((∀ t : Fin 3, Hinged φ (Ctop.faceFinset ptsTop (Ctop.rimFace t)) (Cbot.faceFinset ptsBot (Cbot.rimFace t))) ∧
     ∃ (t₀ : Fin 3) (Fstar : Finset Cbot.EdgeIdx) (P_bridge : List Cbot.EdgeIdx) (par : Fin Cbot.n → Fin Cbot.n),
       Cbot.dualGraph.IsAcyclic Fstar ∧
       Fstar.card + 2 = Cbot.faces.length ∧
       (∀ k ∈ Fstar, Hinged φ (Cbot.faceFinset ptsBot (Cbot.face1 k)) (Cbot.faceFinset ptsBot (Cbot.face2 k))) ∧
       Cbot.primalGraph.IsAcyclic (Finset.univ \ Fstar) ∧
       Cbot.primalGraph.IsTrail (Finset.univ \ Fstar) (Cbot.rEdge t₀).1 (Cbot.rEdge t₀).2 P_bridge ∧
       (∀ k : Cbot.EdgeIdx, k ∉ P_bridge → Cbot.dualGraph.Reachable Fstar (Cbot.face1 k) (Cbot.face2 k)) ∧
       par (Cbot.rEdge t₀).2 = (Cbot.rEdge t₀).2 ∧
       par (Cbot.rOpp t₀) = Cbot.rOpp t₀ ∧
       (∀ v : Fin Cbot.n, v ≠ (Cbot.rEdge t₀).2 → v ≠ Cbot.rOpp t₀ → primalAdj Cbot.intEdges v (par v)) ∧
       (∀ v : Fin Cbot.n, ∃ m < Cbot.n, par^[m] v = (Cbot.rEdge t₀).2 ∨ par^[m] v = Cbot.rOpp t₀) ∧
       (∀ k : Cbot.EdgeIdx,
         k ∉ Fstar ↔ par Cbot.intEdges[k].1 = Cbot.intEdges[k].2 ∨ par Cbot.intEdges[k].2 = Cbot.intEdges[k].1)) := by
  classical
  have hsym : ∀ A B, Hinged φ A B → Hinged φ B A := fun _ _ h => hinged_symm φ h
  let Ftop := Ctop.faceFinsets ptsTop
  let Fbot := Cbot.faceFinsets ptsBot
  have hneTop : Ftop.Nonempty := ⟨Ctop.faceFinset ptsTop ⟨0, Ctop.faces_nonempty⟩,
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hneBot : Fbot.Nonempty := ⟨Cbot.faceFinset ptsBot ⟨0, Cbot.faces_nonempty⟩,
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let Cpair : Fin 2 → Finset (Finset E3) := fun i => if i = 0 then Ftop else Fbot
  have hpart : Ftop ∪ Fbot = Finset.univ.biUnion Cpair := by
    ext x; simp [Cpair, Fin.exists_fin_two]
  have hdisj2 : ∀ i j : Fin 2, i ≠ j → Disjoint (Cpair i) (Cpair j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hij
  have hne2 : ∀ i : Fin 2, (Cpair i).Nonempty := by
    intro i; fin_cases i <;> simp [Cpair, hneTop, hneBot]
  let B : Finset (Sym2 (Finset E3)) := Finset.univ.image fun t : Fin 3 =>
    s(Ctop.faceFinset ptsTop (Ctop.rimFace t), Cbot.faceFinset ptsBot (Cbot.rimFace t))
  have hBcard : B.card ≤ 3 := by
    calc B.card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_image_le
      _ = 3 := by simp
  have hsum := partition_sum_components_le hsym (Ftop ∪ Fbot) Cpair hpart hdisj2 hne2 hconn B (by
    intro i j hij X hX Y hY hXY
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [Cpair, Fin.zero_eta, ↓reduceIte, Fin.mk_one, Fin.one_eq_zero_iff,
        Nat.reduceEqDiff] at hX hY
      obtain ⟨t, rfl, rfl⟩ := hbridges X hX Y hY hXY
      exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
    · simp only [Cpair, Fin.zero_eta, ↓reduceIte, Fin.mk_one, Fin.one_eq_zero_iff,
        Nat.reduceEqDiff] at hX hY
      obtain ⟨t, rfl, rfl⟩ := hbridges Y hY X hX (hsym _ _ hXY)
      exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, Sym2.eq_swap⟩
    · exact absurd rfl hij)
  rw [Fin.sum_univ_two] at hsum
  simp only [Cpair, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at hsum
  have hcTop_pos : 1 ≤ relCompCount hsym Ftop := relCompCount_pos hsym hneTop
  have hcBot_pos : 1 ≤ relCompCount hsym Fbot := relCompCount_pos hsym hneBot
  by_cases hcTop1 : relCompCount hsym Ftop = 1
  · left; exact (relConnected_iff_relCompCount_eq_one hsym hneTop).mpr hcTop1
  · by_cases hcBot1 : relCompCount hsym Fbot = 1
    · right; left; exact (relConnected_iff_relCompCount_eq_one hsym hneBot).mpr hcBot1
    · right; right
      have hcTop2 : relCompCount hsym Ftop = 2 := by omega
      have hcBot2 : relCompCount hsym Fbot = 2 := by omega
      obtain ⟨hall_hinged, hnot_same_F⟩ :=
        two_partition_bridges_all_active hsym Ftop Fbot hdisj hconn
          (fun t => Ctop.faceFinset ptsTop (Ctop.rimFace t))
          (fun t => Cbot.faceFinset ptsBot (Cbot.rimFace t))
          (fun t => Finset.mem_image_of_mem _ (Finset.mem_univ _))
          (fun t => Finset.mem_image_of_mem _ (Finset.mem_univ _))
          hbridges hcTop2 hcBot2
      let Hbot : Finset Cbot.EdgeIdx := Finset.univ.filter fun k : Cbot.EdgeIdx =>
        Hinged φ (Cbot.faceFinset ptsBot (Cbot.face1 k)) (Cbot.faceFinset ptsBot (Cbot.face2 k))
      have hreach_iff : ∀ i j : Cbot.FaceIdx,
          Cbot.dualGraph.Reachable Hbot i j ↔
          RelReachable (Hinged φ) Fbot (Cbot.faceFinset ptsBot i) (Cbot.faceFinset ptsBot j) := by
        intro i j
        constructor
        · intro h
          induction h with
          | refl => exact Relation.ReflTransGen.refl
          | @tail a b _ hab ih =>
            rcases hab with ⟨k, hkH, hend⟩
            have hhinged : Hinged φ (Cbot.faceFinset ptsBot (Cbot.face1 k)) (Cbot.faceFinset ptsBot (Cbot.face2 k)) :=
              (Finset.mem_filter.mp hkH).2
            have haF : Cbot.faceFinset ptsBot a ∈ Fbot := Finset.mem_image_of_mem _ (Finset.mem_univ a)
            have hbF : Cbot.faceFinset ptsBot b ∈ Fbot := Finset.mem_image_of_mem _ (Finset.mem_univ b)
            rcases hend with h1 | h2
            · have ha : Cbot.face1 k = a := (Prod.mk.inj h1).1
              have hb : Cbot.face2 k = b := (Prod.mk.inj h1).2
              rw [ha, hb] at hhinged
              exact Relation.ReflTransGen.tail ih ⟨haF, hbF, hhinged⟩
            · have ha : Cbot.face2 k = a := (Prod.mk.inj h2).2
              have hb : Cbot.face1 k = b := (Prod.mk.inj h2).1
              rw [hb, ha] at hhinged
              exact Relation.ReflTransGen.tail ih ⟨haF, hbF, hsym _ _ hhinged⟩
        · intro h
          have hpull : ∀ A B, RelReachable (Hinged φ) Fbot A B →
              ∀ a b : Cbot.FaceIdx, A = Cbot.faceFinset ptsBot a → B = Cbot.faceFinset ptsBot b →
              Cbot.dualGraph.Reachable Hbot a b := by
            intro A B hpath
            induction hpath with
            | refl =>
              intro a b ha hb
              have : a = b := hface_injBot (ha.symm.trans hb)
              subst this; exact Cbot.dualGraph.reachable_refl Hbot a
            | @tail X Y _ hXY ih =>
              intro a b ha hb
              obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hXY.1
              have hax := ih a x ha rfl
              have hxb : Cbot.dualGraph.Reachable Hbot x b := by
                by_cases hne : x = b
                · subst hne; exact Cbot.dualGraph.reachable_refl Hbot x
                · have hhinged : Hinged φ (Cbot.faceFinset ptsBot x) (Cbot.faceFinset ptsBot b) := by
                    rw [← hb]; exact hXY.2.2
                  rcases hhinged with ⟨p, q, hpq, hpX, hqX, hpY, hqY, hφp, hφq⟩
                  have hmem_pts : ∀ z ∈ Cbot.faceFinset ptsBot x, ∃ u : Fin Cbot.n, ptsBot u = z := by
                    intro z hz
                    simp only [CapComplex.faceFinset, Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
                  obtain ⟨u, rfl⟩ := hmem_pts p hpX
                  obtain ⟨v, rfl⟩ := hmem_pts q hqX
                  have huv : u ≠ v := fun h => hpq (congr_arg ptsBot h)
                  have huX := (Cbot.mem_faceFinset_iff ptsBot hptsBot x u).mp hpX
                  have hvX := (Cbot.mem_faceFinset_iff ptsBot hptsBot x v).mp hqX
                  have huY := (Cbot.mem_faceFinset_iff ptsBot hptsBot b u).mp hpY
                  have hvY := (Cbot.mem_faceFinset_iff ptsBot hptsBot b v).mp hqY
                  have hex_edge : ∃ k : Cbot.EdgeIdx,
                      edgeInFace Cbot.intEdges[k] Cbot.faces[x] ∧ edgeInFace Cbot.intEdges[k] Cbot.faces[b] := by
                    rcases lt_or_gt_of_ne huv with hlt | hlt
                    · have hmem := hsharedBot x b hne u v hlt ⟨huX, hvX⟩ ⟨huY, hvY⟩
                      obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hmem
                      exact ⟨⟨k, hk⟩, by simpa [heq] using ⟨huX, hvX⟩, by simpa [heq] using ⟨huY, hvY⟩⟩
                    · have hmem := hsharedBot x b hne v u hlt ⟨hvX, huX⟩ ⟨hvY, huY⟩
                      obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hmem
                      exact ⟨⟨k, hk⟩, by simpa [heq] using ⟨hvX, huX⟩, by simpa [heq] using ⟨hvY, huY⟩⟩
                  obtain ⟨k, hkx, hkb⟩ := hex_edge
                  rw [Cbot.edgeInFace_iff_eq_face1_or_face2] at hkx hkb
                  rcases hkx with hx1 | hx2 <;> rcases hkb with hb1 | hb2
                  · exact absurd (hx1.trans hb1.symm) hne
                  · have hkH : k ∈ Hbot := by
                      simp only [Hbot, Finset.mem_filter, Finset.mem_univ, true_and]
                      rw [← hx1, ← hb2]; exact ⟨ptsBot u, ptsBot v, hpq, hpX, hqX, hpY, hqY, hφp, hφq⟩
                    exact Relation.ReflTransGen.single ⟨k, hkH, Or.inl (Prod.ext hx1.symm hb2.symm)⟩
                  · have hkH : k ∈ Hbot := by
                      simp only [Hbot, Finset.mem_filter, Finset.mem_univ, true_and]
                      rw [← hb1, ← hx2]; exact hsym _ _ ⟨ptsBot u, ptsBot v, hpq, hpX, hqX, hpY, hqY, hφp, hφq⟩
                    exact Relation.ReflTransGen.single ⟨k, hkH, Or.inr (Prod.ext hb1.symm hx2.symm)⟩
                  · exact absurd (hx2.trans hb2.symm) hne
              exact Cbot.dualGraph.reachable_trans Hbot hax hxb
          exact hpull _ _ h i j rfl rfl
      have hcomp2 : Cbot.dualGraph.numComponents Hbot = 2 := by
        rw [← hcBot2]
        unfold FinGraph.numComponents relCompCount
        apply Fintype.card_congr
        let idxOf : {X // X ∈ Fbot} → Cbot.FaceIdx := fun x =>
          (Finset.mem_image.mp (show x.1 ∈ Finset.univ.image (Cbot.faceFinset ptsBot) from x.2)).choose
        have hidxOf_spec : ∀ x : {X // X ∈ Fbot}, Cbot.faceFinset ptsBot (idxOf x) = x.1 := fun x =>
          (Finset.mem_image.mp (show x.1 ∈ Finset.univ.image (Cbot.faceFinset ptsBot) from x.2)).choose_spec.2
        refine
          { toFun := Quotient.lift
              (fun i : Cbot.FaceIdx => Quotient.mk (relSetoid hsym Fbot)
                ⟨Cbot.faceFinset ptsBot i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
              (fun a b hab => Quotient.sound ((hreach_iff a b).mp hab))
            invFun := Quotient.lift
              (fun x : {X // X ∈ Fbot} => Quotient.mk (Cbot.dualGraph.reachableSetoid Hbot) (idxOf x))
              (fun x y hxy => Quotient.sound (by
                change Cbot.dualGraph.Reachable Hbot (idxOf x) (idxOf y)
                rw [hreach_iff, hidxOf_spec x, hidxOf_spec y]
                exact hxy))
            left_inv := fun q => Quotient.inductionOn q fun i => by
              apply Quotient.sound
              change Cbot.dualGraph.Reachable Hbot _ i
              have heq : idxOf ⟨Cbot.faceFinset ptsBot i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ = i :=
                hface_injBot (hidxOf_spec _)
              rw [heq]
              exact Cbot.dualGraph.reachable_refl Hbot i
            right_inv := fun q => Quotient.inductionOn q fun x => by
              apply Quotient.sound
              change RelReachable (Hinged φ) Fbot (Cbot.faceFinset ptsBot (idxOf x)) x.1
              rw [hidxOf_spec x]
              exact Relation.ReflTransGen.refl }
      have hnot_same : ¬ ∀ t₁ t₂ : Fin 3, Cbot.dualGraph.Reachable Hbot (Cbot.rimFace t₁) (Cbot.rimFace t₂) := by
        intro h
        exact hnot_same_F (fun t₁ t₂ => (hreach_iff _ _).mp (h t₁ t₂))
      obtain ⟨t₀, Fstar, P_bridge, par, hFstarH, hFstarAcyc, hFstarCard, hFstarReach,
        hEcutAcyc, hP_bridge, hP_cross_iff, hpar_rb, hpar_rc, hpar_adj, hpar_iter, hcompl⟩ :=
        Cbot.triRimCap_twoPieceForest_of_two_components Hbot hcomp2 hnot_same
      refine ⟨hall_hinged, t₀, Fstar, P_bridge, par, hFstarAcyc, hFstarCard,
        fun k hk => (Finset.mem_filter.mp (hFstarH hk)).2,
        hEcutAcyc, hP_bridge, ?_, hpar_rb, hpar_rc, hpar_adj, hpar_iter, hcompl⟩
      intro k hknot
      have hreachH : Cbot.dualGraph.Reachable Hbot (Cbot.face1 k) (Cbot.face2 k) := by
        by_contra hnot
        exact hknot ((hP_cross_iff k).mpr hnot)
      exact (hFstarReach _ _).mpr hreachH

end Durer

