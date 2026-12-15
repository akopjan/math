module

public import Durer.Finite3DCapBridge.TetCongruence
public import Durer.Finite3DCapBridge.CutTreeBuild
public import Durer.Finite3DCapBridge.RefUnfolding
public import Durer.Finite3DCapBridge.CapGeomCert
public import Durer.Finite3DCapBridge.EdgeClauseCert

import Mathlib.Tactic.Linarith

public section

/-!
# Finite-Height 3D Cap Bridge & 4-Cap Tetrahedron End-to-End Theorem

Umbrella module re-exporting all five verified components of the finite-height 3D unfolding
bridge:
1. `TetCongruence`: 4-cap `V_4 ⊂ A_4` regular tetrahedron congruence transfer (`regtet_hasNoNet_of_cap0`).
2. `CutTreeBuild`: Exact cut-subtree rotation product (`cap_cut_rotation_product_and_prefixes`),
   face-jump bounds, right-bank trails, and uncut hinge-chain propagation.
3. `RefUnfolding`: Local holonomy bound, right-bank drift bound, global fixed-point drift bound,
   fan fixed-point tightening (Claims A–D), and anti-wrapping overlap soundness.
4. `CapGeomCert`: Zero-`Nat.sqrt` `Ival P` verification of cap 3D geometry, defects, and
   per-edge reference unfoldings (`capGeomCert_sound`, `edgeRefCert_sound`).
5. `EdgeClauseCert`: Zero-`Nat.sqrt` `Ival P` verification of edge overlap clauses, structural
   SAT clauses, and chunked LRAT cap refutations (`cap_no_isNet_of_lrat`).
-/

namespace Durer.Finite3DCapBridge

open Durer Durer.Interval Durer.Cert

/-- Pure-kernel check that exact rational mesh vertex `M.pt v` lies inside `ptI : Pt3I P`. -/
@[expose] def checkIntMeshPtI {P : ℕ} (M : IntMesh) (v : Fin M.verts.length) (ptI : Pt3I P) : Bool :=
  let d : ℤ := Int.ofNat M.scale
  let p := M.verts[v]
  decide (0 < M.scale ∧
    ptI.1.lo * d ≤ p.1 * pow2 P ∧ p.1 * pow2 P ≤ ptI.1.hi * d ∧
    ptI.2.1.lo * d ≤ p.2.1 * pow2 P ∧ p.2.1 * pow2 P ≤ ptI.2.1.hi * d ∧
    ptI.2.2.lo * d ≤ p.2.2 * pow2 P ∧ p.2.2 * pow2 P ≤ ptI.2.2.hi * d)

private lemma mem_of_rat_mul_le {P : ℕ} {c : ℤ} {d : ℕ} (hd : 0 < d) {I : Ival P}
    (hlo : I.lo * Int.ofNat d ≤ c * pow2 P) (hhi : c * pow2 P ≤ I.hi * Int.ofNat d) :
    Mem P ((d : ℝ)⁻¹ * (c : ℝ)) I := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h2R : (0 : ℝ) < (2 : ℝ) ^ P := scale_pos P
  have hloR : (I.lo : ℝ) * (d : ℝ) ≤ (c : ℝ) * (2 : ℝ) ^ P := by
    have h : ((I.lo * Int.ofNat d : ℤ) : ℝ) ≤ ((c * pow2 P : ℤ) : ℝ) := by exact_mod_cast hlo
    simpa [pow2_eq] using h
  have hhiR : (c : ℝ) * (2 : ℝ) ^ P ≤ (I.hi : ℝ) * (d : ℝ) := by
    have h : ((c * pow2 P : ℤ) : ℝ) ≤ ((I.hi * Int.ofNat d : ℤ) : ℝ) := by exact_mod_cast hhi
    simpa [pow2_eq] using h
  have heq : (d : ℝ)⁻¹ * (c : ℝ) = (c : ℝ) / (d : ℝ) := by rw [div_eq_inv_mul]
  rw [heq]
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ h2R hdR]; exact hloR
  · rw [div_le_div_iff₀ hdR h2R]; exact hhiR

/-- Soundness of `checkIntMeshPtI`: certifies `Mem3 P (M.pt v.val) ptI` for any exact `IntMesh`. -/
theorem mem3_of_checkIntMeshPtI {P : ℕ} (M : IntMesh) (v : Fin M.verts.length) (ptI : Pt3I P)
    (hc : checkIntMeshPtI M v ptI = true) :
    Mem3 P (M.pt v.val) ptI := by
  unfold checkIntMeshPtI at hc
  simp only [decide_eq_true_eq] at hc
  obtain ⟨hd, h1l, h1h, h2l, h2h, h3l, h3h⟩ := hc
  have hptZ : M.ptZ v.val = M.verts[v] := by
    unfold IntMesh.ptZ
    simp [List.getD_eq_getElem?_getD]
  refine ⟨?_, ?_, ?_⟩
  · simpa [IntMesh.pt, IntMesh.toE3, hptZ] using mem_of_rat_mul_le hd h1l h1h
  · simpa [IntMesh.pt, IntMesh.toE3, hptZ] using mem_of_rat_mul_le hd h2l h2h
  · simpa [IntMesh.pt, IntMesh.toE3, hptZ] using mem_of_rat_mul_le hd h3l h3h

/-- Pure-kernel check that every cap vertex `i : Fin C.n` mapped via `vmap0` lies in `G.ptsI i`. -/
@[expose] def checkCapPtsMatchMesh {P : ℕ} (M : IntMesh) (C : CapComplex)
    (vmap0 : Fin C.n → Fin M.verts.length) (G : CapGeomData P C) : Bool :=
  (List.finRange C.n).all fun i => checkIntMeshPtI M (vmap0 i) (G.ptsI i)

theorem capPtsMatchMesh_sound {P : ℕ} (M : IntMesh) (C : CapComplex)
    (vmap0 : Fin C.n → Fin M.verts.length) (G : CapGeomData P C)
    (hc : checkCapPtsMatchMesh M C vmap0 G = true) :
    ∀ i : Fin C.n, Mem3 P (M.pt (vmap0 i).val) (G.ptsI i) := by
  intro i
  unfold checkCapPtsMatchMesh at hc
  exact mem3_of_checkIntMeshPtI M (vmap0 i) (G.ptsI i)
    (List.all_eq_true.mp hc i (List.mem_finRange i))

/-- Pure-kernel check that all faces of `C` have pairwise distinct vertex sets (needed for `capGeomCert_sound`). -/
@[expose] def checkCapFacesDistinct (C : CapComplex) : Bool :=
  (List.finRange C.faces.length).all fun fi =>
    (List.finRange C.faces.length).all fun fj =>
      if fi.val < fj.val then
        let a := C.faces[fi]
        let b := C.faces[fj]
        let same :=
          (a.1 == b.1 || a.1 == b.2.1 || a.1 == b.2.2) &&
          (a.2.1 == b.1 || a.2.1 == b.2.1 || a.2.1 == b.2.2) &&
          (a.2.2 == b.1 || a.2.2 == b.2.1 || a.2.2 == b.2.2) &&
          (b.1 == a.1 || b.1 == a.2.1 || b.1 == a.2.2) &&
          (b.2.1 == a.1 || b.2.1 == a.2.1 || b.2.1 == a.2.2) &&
          (b.2.2 == a.1 || b.2.2 == a.2.1 || b.2.2 == a.2.2)
        !same
      else true

theorem capFacesDistinct_sound (C : CapComplex) (hc : checkCapFacesDistinct C = true) :
    ∀ fi fj : C.FaceIdx,
      ({C.faces[fi].1, C.faces[fi].2.1, C.faces[fi].2.2} : Finset (Fin C.n)) =
      {C.faces[fj].1, C.faces[fj].2.1, C.faces[fj].2.2} → fi = fj := by
  unfold checkCapFacesDistinct at hc
  simp only [List.all_eq_true, List.mem_finRange, forall_const] at hc
  have hne_of_lt : ∀ fi fj : C.FaceIdx, fi.val < fj.val →
      ({C.faces[fi].1, C.faces[fi].2.1, C.faces[fi].2.2} : Finset (Fin C.n)) ≠
      {C.faces[fj].1, C.faces[fj].2.1, C.faces[fj].2.2} := by
    intro fi fj hlt heq
    have h := hc fi fj
    simp only [hlt, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff,
      beq_eq_false_iff_ne] at h
    have hsub1 : ∀ v ∈ ({C.faces[fi].1, C.faces[fi].2.1, C.faces[fi].2.2} : Finset (Fin C.n)),
        v = C.faces[fj].1 ∨ v = C.faces[fj].2.1 ∨ v = C.faces[fj].2.2 := fun v hv => by
      rw [heq] at hv; simpa using hv
    have hsub2 : ∀ v ∈ ({C.faces[fj].1, C.faces[fj].2.1, C.faces[fj].2.2} : Finset (Fin C.n)),
        v = C.faces[fi].1 ∨ v = C.faces[fi].2.1 ∨ v = C.faces[fi].2.2 := fun v hv => by
      rw [← heq] at hv; simpa using hv
    have ha1 := hsub1 C.faces[fi].1 (by simp)
    have ha2 := hsub1 C.faces[fi].2.1 (by simp)
    have ha3 := hsub1 C.faces[fi].2.2 (by simp)
    have hb1 := hsub2 C.faces[fj].1 (by simp)
    have hb2 := hsub2 C.faces[fj].2.1 (by simp)
    have hb3 := hsub2 C.faces[fj].2.2 (by simp)
    rcases h with (((((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩)
    · rcases ha1 with r | r | r <;> contradiction
    · rcases ha2 with r | r | r <;> contradiction
    · rcases ha3 with r | r | r <;> contradiction
    · rcases hb1 with r | r | r <;> contradiction
    · rcases hb2 with r | r | r <;> contradiction
    · rcases hb3 with r | r | r <;> contradiction
  intro fi fj heq
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · exact hne_of_lt fi fj hlt heq
  · exact hne_of_lt fj fi hlt heq.symm

/-! ### Fast `O(|E|·|F|)` Pure-Kernel Checkers for `CapComplex` Axioms -/

private lemma card_fin_filter_eq_countP {α : Type*} (l : List α) (p : α → Bool) :
    (Finset.univ.filter fun i : Fin l.length => p l[i] = true).card = l.countP p := by
  have hnodup : ((List.finRange l.length).filter fun i : Fin l.length => p l[i]).Nodup :=
    (List.nodup_finRange l.length).filter _
  have hset : ((List.finRange l.length).filter fun i : Fin l.length => p l[i]).toFinset =
      Finset.univ.filter fun i : Fin l.length => p l[i] = true := by
    ext i
    simp [List.mem_filter, List.mem_finRange]
  rw [← hset, List.toFinset_card_of_nodup hnodup, ← List.countP_eq_length_filter]
  have hmap : (List.finRange l.length).map (fun i : Fin l.length => l[i]) = l := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp
  conv_rhs => rw [← hmap, List.countP_map]
  rfl

/-- Fast `O(|E|)` kernel check for `CapComplex.intEdges_lt`. -/
@[expose] def checkCapIntEdgesLt {n : ℕ} (intEdges : List (Fin n × Fin n)) : Bool :=
  intEdges.all fun e => decide (e.1.val < e.2.val)

theorem capIntEdgesLt_sound {n : ℕ} (intEdges : List (Fin n × Fin n))
    (hc : checkCapIntEdgesLt intEdges = true) :
    ∀ e ∈ intEdges, e.1 < e.2 := by
  intro e he
  have h := List.all_eq_true.mp hc e he
  exact of_decide_eq_true h

/-- Fast `O(|E|^2)` kernel check for `CapComplex.intEdges_nodup`. -/
@[expose] def checkCapIntEdgesNodup {n : ℕ} : List (Fin n × Fin n) → Bool
  | [] => true
  | e :: es => !(es.any (fun e' => e.1.val == e'.1.val && e.2.val == e'.2.val)) && checkCapIntEdgesNodup es

theorem capIntEdgesNodup_sound {n : ℕ} :
    ∀ intEdges : List (Fin n × Fin n), checkCapIntEdgesNodup intEdges = true → intEdges.Nodup
  | [], _ => List.nodup_nil
  | e :: es, hc => by
    unfold checkCapIntEdgesNodup at hc
    rw [Bool.and_eq_true] at hc
    refine List.nodup_cons.mpr ⟨?_, capIntEdgesNodup_sound es hc.2⟩
    intro hmem
    have hnot : (es.any fun e' => e.1.val == e'.1.val && e.2.val == e'.2.val) = false := by
      cases h : es.any (fun e' => e.1.val == e'.1.val && e.2.val == e'.2.val)
      · rfl
      · simp [h] at hc
    have hany : (es.any fun e' => e.1.val == e'.1.val && e.2.val == e'.2.val) = true :=
      List.any_eq_true.mpr ⟨e, hmem, by simp⟩
    rw [hnot] at hany
    cases hany

/-- Fast `O(|E|·|F|)` kernel check for `CapComplex.edge_two_faces`. -/
@[expose] def checkCapEdgeTwoFaces {n : ℕ} (faces : List (Fin n × Fin n × Fin n))
    (intEdges : List (Fin n × Fin n)) : Bool :=
  intEdges.all fun e =>
    (faces.countP fun f =>
      (e.1.val == f.1.val || e.1.val == f.2.1.val || e.1.val == f.2.2.val) &&
      (e.2.val == f.1.val || e.2.val == f.2.1.val || e.2.val == f.2.2.val)) == 2

theorem capEdgeTwoFaces_sound {n : ℕ} (faces : List (Fin n × Fin n × Fin n))
    (intEdges : List (Fin n × Fin n))
    (hc : checkCapEdgeTwoFaces faces intEdges = true) :
    ∀ k : Fin intEdges.length,
      (Finset.univ.filter fun i : Fin faces.length => edgeInFace intEdges[k] faces[i]).card = 2 := by
  intro k
  have hk := List.all_eq_true.mp hc intEdges[k] (List.getElem_mem k.isLt)
  rw [beq_iff_eq] at hk
  let p : Fin n × Fin n × Fin n → Bool := fun f =>
    (intEdges[k].1.val == f.1.val || intEdges[k].1.val == f.2.1.val || intEdges[k].1.val == f.2.2.val) &&
    (intEdges[k].2.val == f.1.val || intEdges[k].2.val == f.2.1.val || intEdges[k].2.val == f.2.2.val)
  have hiff : ∀ f : Fin n × Fin n × Fin n, edgeInFace intEdges[k] f ↔ p f = true := by
    intro f
    simp only [p, edgeInFace, memFace, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Fin.ext_iff,
      or_assoc]
  have heq : (Finset.univ.filter fun i : Fin faces.length => edgeInFace intEdges[k] faces[i]) =
      (Finset.univ.filter fun i : Fin faces.length => p faces[i] = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hiff faces[i]
  rw [heq, card_fin_filter_eq_countP faces p]
  exact hk

/-- Fast `O(|F|·|E|)` kernel check for `CapComplex.intVert_two_edges_in_face`. -/
@[expose] def checkCapIntVertTwoEdges (n nRim : ℕ) (faces : List (Fin n × Fin n × Fin n))
    (intEdges : List (Fin n × Fin n)) : Bool :=
  faces.all fun f =>
    [f.1, f.2.1, f.2.2].all fun v =>
      if v.val < nRim then true
      else
        (intEdges.countP fun e =>
          (v.val == e.1.val || v.val == e.2.val) &&
          (e.1.val == f.1.val || e.1.val == f.2.1.val || e.1.val == f.2.2.val) &&
          (e.2.val == f.1.val || e.2.val == f.2.1.val || e.2.val == f.2.2.val)) == 2

theorem capIntVertTwoEdges_sound (n nRim : ℕ) (faces : List (Fin n × Fin n × Fin n))
    (intEdges : List (Fin n × Fin n))
    (hc : checkCapIntVertTwoEdges n nRim faces intEdges = true) :
    ∀ (i : Fin faces.length) (v : Fin n),
      nRim ≤ v.val → memFace v faces[i] →
      (Finset.univ.filter fun k : Fin intEdges.length =>
        memEdge v intEdges[k] ∧ edgeInFace intEdges[k] faces[i]).card = 2 := by
  intro i v hv hmem
  have hf := List.all_eq_true.mp hc faces[i] (List.getElem_mem i.isLt)
  have hv_mem : v ∈ [faces[i].1, faces[i].2.1, faces[i].2.2] := by
    rcases hmem with rfl | rfl | rfl <;> simp
  have hv_chk := List.all_eq_true.mp hf v hv_mem
  have hnotlt : ¬ v.val < nRim := by omega
  simp only [hnotlt, ↓reduceIte, beq_iff_eq] at hv_chk
  let p : Fin n × Fin n → Bool := fun e =>
    (v.val == e.1.val || v.val == e.2.val) &&
    (e.1.val == faces[i].1.val || e.1.val == faces[i].2.1.val || e.1.val == faces[i].2.2.val) &&
    (e.2.val == faces[i].1.val || e.2.val == faces[i].2.1.val || e.2.val == faces[i].2.2.val)
  have hiff : ∀ e : Fin n × Fin n, (memEdge v e ∧ edgeInFace e faces[i]) ↔ p e = true := by
    intro e
    simp only [p, memEdge, edgeInFace, memFace, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      Fin.ext_iff, and_assoc, or_assoc]
  have heq : (Finset.univ.filter fun k : Fin intEdges.length =>
      memEdge v intEdges[k] ∧ edgeInFace intEdges[k] faces[i]) =
      (Finset.univ.filter fun k : Fin intEdges.length => p intEdges[k] = true) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hiff intEdges[k]
  rw [heq, card_fin_filter_eq_countP intEdges p]
  exact hv_chk

end Durer.Finite3DCapBridge

end
