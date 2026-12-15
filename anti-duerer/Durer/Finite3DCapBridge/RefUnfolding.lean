module

public import Durer.Defs
public import Durer.Forest
public import Durer.Finite3DOverlap
public import Durer.Finite3DCapBridge.CutTreeBuild

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section

/-!
# Exact Reference Unfolding `U₀`, Zero-Winding Local Holonomy, and Vertex-Drift Bounds

Provides the pure-real (`ℝ`, `E2`, `E3`) finite-height drift engine connecting
`CutTreeBuild` and `Durer/Finite3DOverlap.lean`:

1. `IsRefUnfolding`: exact isometric, positively oriented reference unfolding `U₀` along a
   rim-rooted reference forest `par₀`.
2. `refUnfolding_cutEdge_rot`: across any cut edge `{u, par₀ u}` of `par₀`, `U₀` jumps by an
   exact `Rigid2D` of rotation angle `∑_{w ∈ S_u^{(0)}} K_w` (requiring NO `¬ Overlaps`!).
3. `local_holonomy_bound`: Zero-Winding Local Holonomy along any edge-simple dual trail `P`
   in `T*` whose edges satisfy `E_ok`, bounding `|ω|` by
   `∑_{w ≥ nRim} (count of edges in f0_paths[w] satisfying E_ok) * K_w`.
4. `right_bank_vertex_drift_le`: Right-Bank Vertex Drift Bound `M_rb + δ₀(z)` for `z ∈ S_x \ {x}`.
5. `global_fp_vertex_drift_le`: Global `U₀` Fixed-Point Bound `M_cand(z) + δ₀(z)`.
6. `fan_fp_tighten_le`: Exact Fan-Fixed-Point Cancellation (Claims A–D) on direct neighbors of `x`.
-/

namespace Durer.Finite3DCapBridge

open Durer.Finite3D

/-! ## 1. Reference Unfolding & Cut-Edge Rotation Identity (`refUnfolding_cutEdge_rot`) -/

/-- `U0 : C.FaceIdx → Fin C.n → E2` is an exact positively oriented reference unfolding of `C`
for a rim-rooted spanning forest `par0`: isometric on every face, positively oriented on every
fan face around every interior vertex, and hinged across every interior edge uncut by `par0`. -/
structure IsRefUnfolding (C : CapComplex) (FD : CapFanData C) (pts : Fin C.n → E3)
    (par0 : Fin C.n → Fin C.n) (U0 : C.FaceIdx → Fin C.n → E2) : Prop where
  isom : ∀ (fi : C.FaceIdx) (u v : Fin C.n),
    memFace u C.faces[fi] → memFace v C.faces[fi] →
    dist (U0 fi u) (U0 fi v) = dist (pts u) (pts v)
  pos_orient : ∀ (v : Fin C.n), C.nRim ≤ v.val → ∀ ab ∈ cyclicPairs (FD.cwFan v),
    ∀ fi : C.FaceIdx, FD.dirEdgeFace ab.1 v = some fi →
    0 < det2 (U0 fi ab.1) (U0 fi v) (U0 fi ab.2)
  pos_orient_face : ∀ fi : C.FaceIdx,
    0 < det2 (U0 fi C.faces[fi].1) (U0 fi C.faces[fi].2.1) (U0 fi C.faces[fi].2.2)
  hinged_uncut : ∀ k : C.EdgeIdx,
    par0 C.intEdges[k].1 ≠ C.intEdges[k].2 → par0 C.intEdges[k].2 ≠ C.intEdges[k].1 →
    U0 (C.face1 k) C.intEdges[k].1 = U0 (C.face2 k) C.intEdges[k].1 ∧
    U0 (C.face1 k) C.intEdges[k].2 = U0 (C.face2 k) C.intEdges[k].2

section ClassicalSection
open Classical

/-- Helper: given `checkCapFanData C FD = true`, for any interior `v` and neighbor `p`,
identify the entry face `fR = dirEdgeFace p v` and exit face `fL = dirEdgeFace s_last v`. -/
lemma refUnfolding_cutEdge_rot_aux
    (C : CapComplex) (FD : CapFanData C) (hFD : checkCapFanData C FD = true)
    (pts : Fin C.n → E3)
    (hdist_pos : ∀ k : C.EdgeIdx, 0 < dist (pts C.intEdges[k].1) (pts C.intEdges[k].2))
    (par0 : Fin C.n → Fin C.n) (hrim0 : C.IsRimForest par0)
    (U0 : C.FaceIdx → Fin C.n → E2) (hU0 : IsRefUnfolding C FD pts par0 U0) :
    ∀ (fuel : ℕ) (v : Fin C.n), C.nRim ≤ v.val → C.n - forestDepth C par0 hrim0 v ≤ fuel →
      ∀ (fR fL : C.FaceIdx),
        FD.dirEdgeFace (par0 v) v = some fR →
        FD.dirEdgeFace v (par0 v) = some fL →
        ∃ Φ : Rigid2D,
          Φ.θ = ∑ w ∈ Finset.univ.filter (fun w : Fin C.n => FinGraph.IsAncestor C.rimVerts par0 v w),
            vertexDefect FD.cwFan pts w ∧
          U0 fL v = Φ.apply (U0 fR v) ∧
          U0 fL (par0 v) = Φ.apply (U0 fR (par0 v)) := by
  classical
  have hFDspec := checkCapFanData_spec hFD
  have hdist_adj : ∀ u w : Fin C.n, primalAdj C.intEdges u w → 0 < dist (pts u) (pts w) := by
    intro u w hadj
    rcases hadj with h | h
    · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h
      have := hdist_pos ⟨k, hk⟩; simpa [heq] using this
    · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h
      have := hdist_pos ⟨k, hk⟩; rw [dist_comm]; simpa [heq] using this
  intro fuel
  induction fuel with
  | zero =>
    intro v _ hle
    have := forestDepth_lt hrim0 v; omega
  | succ fuel ih =>
    intro v hv hle fR fL hfR hfL
    have hv_spec := hFDspec.1 v hv
    have hp_mem : par0 v ∈ FD.cwFan v := (hv_spec.2.2.1 (par0 v)).mpr (hrim0.2.1 v hv)
    have hrot_nd := rotateAfter_nodup hv_spec.2.1 hp_mem
    have hrot_len : 2 ≤ (rotateAfter (FD.cwFan v) (par0 v)).length := by
      have hlen := (rotateAfter_perm_cons hp_mem).length_eq
      simp only [List.length_cons] at hlen
      have := hv_spec.1; omega
    set p := par0 v
    set O := U0 fR v
    set p₀ := U0 fR p
    have hLp : 0 < dist (pts p) (pts v) := by rw [dist_comm]; exact hdist_adj v p (hrim0.2.1 v hv)
    have hrot_ne : rotateAfter (FD.cwFan v) p ≠ [] := by
      intro h0; rw [h0] at hrot_len; simp at hrot_len
    -- Identify first spoke `s₁` and last spoke `s_last`
    cases hrot_eq : rotateAfter (FD.cwFan v) p with
    | nil => exact absurd hrot_eq hrot_ne
    | cons s₁ tl =>
      have hp_s1_pair : (p, s₁) ∈ cyclicPairs (FD.cwFan v) :=
        (cyclicPairs_rotateAfter_perm hp_mem).subset (by simp [cyclicPairs, cyclicPairsGo, hrot_eq])
      have hfR_ct : isCyclicTriple C.faces[fR] p v s₁ = true := by
        have h := (hv_spec.2.2.2.1 (p, s₁) hp_s1_pair).choose_spec
        have heq := Option.some.inj (h.1.symm.trans hfR)
        exact heq ▸ h.2
      have hd_p0 : dist p₀ O = dist (pts p) (pts v) :=
        hU0.isom fR p v (memFace_of_isCyclicTriple hfR_ct (Or.inl rfl))
          (memFace_of_isCyclicTriple hfR_ct (Or.inr (Or.inl rfl)))
      have hU0_s1 : U0 fR s₁ = placeThird2D (pts p) (pts v) (pts s₁) p₀ O :=
        eq_placeThird2D_of_dist_of_det2_pos hd_p0 hLp
          (hU0.isom fR p s₁ (memFace_of_isCyclicTriple hfR_ct (Or.inl rfl))
            (memFace_of_isCyclicTriple hfR_ct (Or.inr (Or.inr rfl))))
          (hU0.isom fR v s₁ (memFace_of_isCyclicTriple hfR_ct (Or.inr (Or.inl rfl)))
            (memFace_of_isCyclicTriple hfR_ct (Or.inr (Or.inr rfl))))
          (hU0.pos_orient v hv (p, s₁) hp_s1_pair fR hfR)
      -- Spoke-walking loop along any suffix `rem` of `s₁ :: tl`:
      -- tracks accumulated `Rigid2D` `Ψ` whose `Ψ.θ` equals the sum of `K_w` over all descendants
      -- of cut children of `v` already crossed!
      have hwalk : ∀ (rem : List (Fin C.n)) (s_prev s_cur : Fin C.n) (q_prev q_cur : E2)
          (f_prev : C.FaceIdx) (Ψ : Rigid2D),
          (s_cur :: rem).Nodup →
          (∀ s ∈ s_cur :: rem, s ∈ rotateAfter (FD.cwFan v) p) →
          (∀ ab ∈ cyclicPairsGo p s_prev (s_cur :: rem), ab ∈ cyclicPairs (FD.cwFan v)) →
          0 < dist (pts s_prev) (pts v) →
          dist q_prev O = dist (pts s_prev) (pts v) →
          q_cur = placeThird2D (pts s_prev) (pts v) (pts s_cur) q_prev O →
          FD.dirEdgeFace s_prev v = some f_prev →
          U0 f_prev v = Ψ.apply O →
          U0 f_prev s_cur = Ψ.apply q_cur →
          let s_last := (s_cur :: rem).getLast (List.cons_ne_nil _ _)
          let res := fanWalkRay (pts v) O (pts s_cur) q_cur (rem.map pts)
          ∃ (f_end : C.FaceIdx) (Φ_rem : Rigid2D),
            FD.dirEdgeFace s_last v = some f_end ∧
            res.1 = pts s_last ∧
            Φ_rem.θ = Ψ.θ + ∑ c ∈ (s_cur :: rem).toFinset.filter (fun c => C.nRim ≤ c.val ∧ par0 c = v),
              ∑ w ∈ Finset.univ.filter (fun w : Fin C.n => FinGraph.IsAncestor C.rimVerts par0 c w),
                vertexDefect FD.cwFan pts w ∧
            U0 f_end v = Φ_rem.apply O ∧
            U0 f_end s_last = Φ_rem.apply res.2 ∧
            U0 f_end p = Φ_rem.apply (placeThird2D (pts s_last) (pts v) (pts p) res.2 O) := by
        intro rem
        induction rem with
        | nil =>
          intro s_prev s_cur q_prev q_cur f_prev Ψ _ hsub hcp hLs_prev hd_prev hq_cur hf_prev hU0v hU0cur
          have hpair1 : (s_prev, s_cur) ∈ cyclicPairs (FD.cwFan v) := hcp _ (by simp [cyclicPairsGo])
          have hpair2 : (s_cur, p) ∈ cyclicPairs (FD.cwFan v) := hcp _ (by simp [cyclicPairsGo])
          obtain ⟨f_end, hf_end_def, hf_end_ct⟩ := hv_spec.2.2.2.1 (s_cur, p) hpair2
          have hs_cur_rot : s_cur ∈ rotateAfter (FD.cwFan v) p := hsub s_cur (List.mem_cons_self ..)
          have hs_cur_fan : s_cur ∈ FD.cwFan v := ((mem_rotateAfter_iff hv_spec.2.1 hp_mem).mp hs_cur_rot).1
          have hLcur : 0 < dist (pts s_cur) (pts v) := by
            rw [dist_comm]; exact hdist_adj v s_cur ((hv_spec.2.2.1 s_cur).mp hs_cur_fan)
          have hd_cur : dist q_cur O = dist (pts s_cur) (pts v) := by
            rw [hq_cur]; exact placeThird2D_dist_right (pts s_prev) (pts v) (pts s_cur) q_prev O hd_prev hLs_prev
          have hadj : primalAdj C.intEdges v s_cur := (hv_spec.2.2.1 s_cur).mp hs_cur_fan
          obtain ⟨k, hk_end⟩ : ∃ k : C.EdgeIdx, C.intEdges[k] = (v, s_cur) ∨ C.intEdges[k] = (s_cur, v) := by
            rcases hadj with h | h
            · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h; exact ⟨⟨k, hk⟩, Or.inl heq⟩
            · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h; exact ⟨⟨k, hk⟩, Or.inr heq⟩
          have hf_prev_ct : isCyclicTriple C.faces[f_prev] s_prev v s_cur = true := by
            have h := (hv_spec.2.2.2.1 (s_prev, s_cur) hpair1).choose_spec
            exact (Option.some.inj (h.1.symm.trans hf_prev)) ▸ h.2
          -- Step across spoke `s_cur` from `f_prev` to `f_end`:
          have hU0_p : ∀ (Φ' : Rigid2D), U0 f_end v = Φ'.apply O → U0 f_end s_cur = Φ'.apply q_cur →
              U0 f_end p = Φ'.apply (placeThird2D (pts s_cur) (pts v) (pts p) q_cur O) := by
            intro Φ' hv' hcur'
            rw [rigid_placeThird2D, ← hcur', ← hv']
            exact eq_placeThird2D_of_dist_of_det2_pos
              (hU0.isom f_end s_cur v (memFace_of_isCyclicTriple hf_end_ct (Or.inl rfl))
                (memFace_of_isCyclicTriple hf_end_ct (Or.inr (Or.inl rfl)))) hLcur
              (hU0.isom f_end s_cur p (memFace_of_isCyclicTriple hf_end_ct (Or.inl rfl))
                (memFace_of_isCyclicTriple hf_end_ct (Or.inr (Or.inr rfl))))
              (hU0.isom f_end v p (memFace_of_isCyclicTriple hf_end_ct (Or.inr (Or.inl rfl)))
                (memFace_of_isCyclicTriple hf_end_ct (Or.inr (Or.inr rfl))))
              (hU0.pos_orient v hv (s_cur, p) hpair2 f_end hf_end_def)
          by_cases hch : C.nRim ≤ s_cur.val ∧ par0 s_cur = v
          · rcases hch with ⟨hs_int, hps⟩
            have hds := forestDepth_par hrim0 hs_int; rw [hps] at hds
            -- Identify `FD.dirEdgeFace v s_cur = some f_prev` and `FD.dirEdgeFace s_cur v = some f_end`!
            obtain ⟨g1, g2, hg1, hg2, hg12⟩ := hFDspec.2 k
            have hfp_ne_fe : f_prev ≠ f_end := by
              intro hfeq
              have hinj := (List.nodup_map_iff_inj_on hv_spec.2.1).mp hv_spec.2.2.2.2
              have hs_prev_in : s_prev ∈ FD.cwFan v :=
                (mem_of_mem_cyclicPairs (FD.cwFan v) s_prev s_cur hpair1).1
              have hsp_eq := hinj s_prev hs_prev_in s_cur hs_cur_fan (hf_prev.trans (hfeq ▸ hf_end_def.symm))
              have hdet0 := hU0.pos_orient v hv (s_prev, s_cur) hpair1 f_prev hf_prev
              rw [hsp_eq] at hdet0; unfold det2 at hdet0; ring_nf at hdet0; linarith
            have hf_prev_12 : f_prev = C.face1 k ∨ f_prev = C.face2 k := by
              rw [← C.edgeInFace_iff_eq_face1_or_face2 k f_prev]
              rcases hk_end with he | he <;> rw [he]
              · exact ⟨memFace_of_isCyclicTriple hf_prev_ct (Or.inr (Or.inl rfl)),
                       memFace_of_isCyclicTriple hf_prev_ct (Or.inr (Or.inr rfl))⟩
              · exact ⟨memFace_of_isCyclicTriple hf_prev_ct (Or.inr (Or.inr rfl)),
                       memFace_of_isCyclicTriple hf_prev_ct (Or.inr (Or.inl rfl))⟩
            have hdef_v_sc : FD.dirEdgeFace v s_cur = some f_prev := by
              rcases hk_end with he | he
              · rw [he] at hg1 hg2
                have hg2' : g2 = f_end := Option.some.inj (hg2.symm.trans hf_end_def)
                subst hg2'
                have hg1' : g1 = f_prev := by
                  rcases hg12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hf_prev_12 with h | h
                  · exact h.symm
                  · exact absurd h hfp_ne_fe
                  · exact absurd h hfp_ne_fe
                  · exact h.symm
                rw [hg1, hg1']
              · rw [he] at hg1 hg2
                have hg1' : g1 = f_end := Option.some.inj (hg1.symm.trans hf_end_def)
                subst hg1'
                have hg2' : g2 = f_prev := by
                  rcases hg12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hf_prev_12 with h | h
                  · exact absurd h hfp_ne_fe
                  · exact h.symm
                  · exact h.symm
                  · exact absurd h hfp_ne_fe
                rw [hg2, hg2']
            obtain ⟨Φc, hΦc_θ, hΦc_sc, hΦc_v⟩ := ih s_cur hs_int (by omega) f_prev f_end
              (by rw [hps]; exact hdef_v_sc) (by rw [hps]; exact hf_end_def)
            rw [hps] at hΦc_v
            set Φ' := Φc.comp Ψ
            have hΦ'v : U0 f_end v = Φ'.apply O := by dsimp only [Φ']; rw [Rigid2D.apply_comp, ← hU0v]; exact hΦc_v
            have hΦ'c : U0 f_end s_cur = Φ'.apply q_cur := by dsimp only [Φ']; rw [Rigid2D.apply_comp, ← hU0cur]; exact hΦc_sc
            refine ⟨f_end, Φ', hf_end_def, rfl, ?_, hΦ'v, hΦ'c, hU0_p Φ' hΦ'v hΦ'c⟩
            have hfilt : (([s_cur] : List (Fin C.n)).toFinset.filter (fun c => C.nRim ≤ c.val ∧ par0 c = v)) = {s_cur} := by
              apply Finset.ext; intro c
              rw [Finset.mem_filter, List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
              exact ⟨fun h => h.1, fun h => ⟨h, h ▸ ⟨hs_int, hps⟩⟩⟩
            rw [hfilt, Finset.sum_singleton]
            change Φc.θ + Ψ.θ = _
            rw [hΦc_θ, add_comm]
          · -- Uncut spoke `s_cur`: `U0` is hinged across `k`!
            have hne_par : par0 C.intEdges[k].1 ≠ C.intEdges[k].2 ∧ par0 C.intEdges[k].2 ≠ C.intEdges[k].1 := by
              have hs_ne_p : s_cur ≠ p := ((mem_rotateAfter_iff hv_spec.2.1 hp_mem).mp hs_cur_rot).2
              rcases hk_end with he | he <;> rw [he]
              · refine ⟨fun h => hs_ne_p h.symm, fun h => ?_⟩
                by_cases hs_int : C.nRim ≤ s_cur.val
                · exact hch ⟨hs_int, h⟩
                · have hfix := hrim0.1 s_cur (Nat.lt_of_not_le hs_int)
                  rw [hfix] at h
                  exact C.primalGraph.loopless k (by change C.intEdges[k].1 = C.intEdges[k].2; rw [he, h])
              · refine ⟨fun h => ?_, fun h => hs_ne_p h.symm⟩
                by_cases hs_int : C.nRim ≤ s_cur.val
                · exact hch ⟨hs_int, h⟩
                · have hfix := hrim0.1 s_cur (Nat.lt_of_not_le hs_int)
                  rw [hfix] at h
                  exact C.primalGraph.loopless k (by change C.intEdges[k].1 = C.intEdges[k].2; rw [he, h])
            have hhing := hU0.hinged_uncut k hne_par.1 hne_par.2
            have hf_prev_12 : f_prev = C.face1 k ∨ f_prev = C.face2 k := by
              rw [← C.edgeInFace_iff_eq_face1_or_face2 k f_prev]
              rcases hk_end with he | he <;> rw [he]
              · exact ⟨memFace_of_isCyclicTriple hf_prev_ct (Or.inr (Or.inl rfl)),
                       memFace_of_isCyclicTriple hf_prev_ct (Or.inr (Or.inr rfl))⟩
              · exact ⟨memFace_of_isCyclicTriple hf_prev_ct (Or.inr (Or.inr rfl)),
                       memFace_of_isCyclicTriple hf_prev_ct (Or.inr (Or.inl rfl))⟩
            have hf_end_12 : f_end = C.face1 k ∨ f_end = C.face2 k := by
              rw [← C.edgeInFace_iff_eq_face1_or_face2 k f_end]
              rcases hk_end with he | he <;> rw [he]
              · exact ⟨memFace_of_isCyclicTriple hf_end_ct (Or.inr (Or.inl rfl)),
                       memFace_of_isCyclicTriple hf_end_ct (Or.inl rfl)⟩
              · exact ⟨memFace_of_isCyclicTriple hf_end_ct (Or.inl rfl),
                       memFace_of_isCyclicTriple hf_end_ct (Or.inr (Or.inl rfl))⟩
            have hEq_v : U0 f_end v = U0 f_prev v := by
              rcases hk_end with he | he <;> rw [he] at hhing <;>
                rcases hf_prev_12 with rfl | rfl <;> rcases hf_end_12 with rfl | rfl <;>
                first | rfl | exact hhing.1.symm | exact hhing.1 | exact hhing.2.symm | exact hhing.2
            have hEq_cur : U0 f_end s_cur = U0 f_prev s_cur := by
              rcases hk_end with he | he <;> rw [he] at hhing <;>
                rcases hf_prev_12 with rfl | rfl <;> rcases hf_end_12 with rfl | rfl <;>
                first | rfl | exact hhing.1.symm | exact hhing.1 | exact hhing.2.symm | exact hhing.2
            have hΨv : U0 f_end v = Ψ.apply O := hEq_v.trans hU0v
            have hΨc : U0 f_end s_cur = Ψ.apply q_cur := hEq_cur.trans hU0cur
            refine ⟨f_end, Ψ, hf_end_def, rfl, ?_, hΨv, hΨc, hU0_p Ψ hΨv hΨc⟩
            have hfilt : (([s_cur] : List (Fin C.n)).toFinset.filter (fun c => C.nRim ≤ c.val ∧ par0 c = v)) = ∅ := by
              apply Finset.ext; intro c
              rw [Finset.mem_filter, List.mem_toFinset, List.mem_singleton]
              simp only [Finset.notMem_empty, iff_false]
              rintro ⟨rfl, h1, h2⟩; exact hch ⟨h1, h2⟩
            rw [hfilt, Finset.sum_empty, add_zero]
        | cons s_next rem2 ih_rem =>
          intro s_prev s_cur q_prev q_cur f_prev Ψ hnd_rem hsub hcp hLs_prev hd_prev hq_cur hf_prev hU0v hU0cur
          rcases List.nodup_cons.mp hnd_rem with ⟨hs_not_rem, hnd_next⟩
          have hpair1 : (s_prev, s_cur) ∈ cyclicPairs (FD.cwFan v) := hcp _ (by simp [cyclicPairsGo])
          have hpair2 : (s_cur, s_next) ∈ cyclicPairs (FD.cwFan v) := hcp _ (by simp [cyclicPairsGo])
          obtain ⟨f_cur, hf_cur_def, hf_cur_ct⟩ := hv_spec.2.2.2.1 (s_cur, s_next) hpair2
          have hs_cur_rot : s_cur ∈ rotateAfter (FD.cwFan v) p := hsub s_cur (List.mem_cons_self ..)
          have hs_cur_fan : s_cur ∈ FD.cwFan v := ((mem_rotateAfter_iff hv_spec.2.1 hp_mem).mp hs_cur_rot).1
          have hLcur : 0 < dist (pts s_cur) (pts v) := by
            rw [dist_comm]; exact hdist_adj v s_cur ((hv_spec.2.2.1 s_cur).mp hs_cur_fan)
          have hd_cur : dist q_cur O = dist (pts s_cur) (pts v) := by
            rw [hq_cur]; exact placeThird2D_dist_right (pts s_prev) (pts v) (pts s_cur) q_prev O hd_prev hLs_prev
          set q_next := placeThird2D (pts s_cur) (pts v) (pts s_next) q_cur O
          have hadj : primalAdj C.intEdges v s_cur := (hv_spec.2.2.1 s_cur).mp hs_cur_fan
          obtain ⟨k, hk_end⟩ : ∃ k : C.EdgeIdx, C.intEdges[k] = (v, s_cur) ∨ C.intEdges[k] = (s_cur, v) := by
            rcases hadj with h | h
            · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h; exact ⟨⟨k, hk⟩, Or.inl heq⟩
            · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h; exact ⟨⟨k, hk⟩, Or.inr heq⟩
          have hf_prev_ct : isCyclicTriple C.faces[f_prev] s_prev v s_cur = true := by
            have h := (hv_spec.2.2.2.1 (s_prev, s_cur) hpair1).choose_spec
            exact (Option.some.inj (h.1.symm.trans hf_prev)) ▸ h.2
          have hU0_nxt : ∀ (Φ' : Rigid2D), U0 f_cur v = Φ'.apply O → U0 f_cur s_cur = Φ'.apply q_cur →
              U0 f_cur s_next = Φ'.apply q_next := by
            intro Φ' hv' hcur'
            dsimp only [q_next]
            rw [rigid_placeThird2D, ← hcur', ← hv']
            exact eq_placeThird2D_of_dist_of_det2_pos
              (hU0.isom f_cur s_cur v (memFace_of_isCyclicTriple hf_cur_ct (Or.inl rfl))
                (memFace_of_isCyclicTriple hf_cur_ct (Or.inr (Or.inl rfl)))) hLcur
              (hU0.isom f_cur s_cur s_next (memFace_of_isCyclicTriple hf_cur_ct (Or.inl rfl))
                (memFace_of_isCyclicTriple hf_cur_ct (Or.inr (Or.inr rfl))))
              (hU0.isom f_cur v s_next (memFace_of_isCyclicTriple hf_cur_ct (Or.inr (Or.inl rfl)))
                (memFace_of_isCyclicTriple hf_cur_ct (Or.inr (Or.inr rfl))))
              (hU0.pos_orient v hv (s_cur, s_next) hpair2 f_cur hf_cur_def)
          have hstep_to_next : ∃ Φ' : Rigid2D,
              Φ'.θ = Ψ.θ + (if C.nRim ≤ s_cur.val ∧ par0 s_cur = v then
                ∑ w ∈ Finset.univ.filter (fun w : Fin C.n => FinGraph.IsAncestor C.rimVerts par0 s_cur w),
                  vertexDefect FD.cwFan pts w else 0) ∧
              U0 f_cur v = Φ'.apply O ∧ U0 f_cur s_next = Φ'.apply q_next := by
            by_cases hch : C.nRim ≤ s_cur.val ∧ par0 s_cur = v
            · rcases hch with ⟨hs_int, hps⟩
              have hds := forestDepth_par hrim0 hs_int; rw [hps] at hds
              obtain ⟨g1, g2, hg1, hg2, hg12⟩ := hFDspec.2 k
              have hfp_ne_fc : f_prev ≠ f_cur := by
                intro hfeq
                have hinj := (List.nodup_map_iff_inj_on hv_spec.2.1).mp hv_spec.2.2.2.2
                have hs_prev_in : s_prev ∈ FD.cwFan v :=
                  (mem_of_mem_cyclicPairs (FD.cwFan v) s_prev s_cur hpair1).1
                have hsp_eq := hinj s_prev hs_prev_in s_cur hs_cur_fan (hf_prev.trans (hfeq ▸ hf_cur_def.symm))
                have hdet0 := hU0.pos_orient v hv (s_prev, s_cur) hpair1 f_prev hf_prev
                rw [hsp_eq] at hdet0; unfold det2 at hdet0; ring_nf at hdet0; linarith
              have hf_prev_12 : f_prev = C.face1 k ∨ f_prev = C.face2 k := by
                rw [← C.edgeInFace_iff_eq_face1_or_face2 k f_prev]
                rcases hk_end with he | he <;> rw [he]
                · exact ⟨memFace_of_isCyclicTriple hf_prev_ct (Or.inr (Or.inl rfl)),
                         memFace_of_isCyclicTriple hf_prev_ct (Or.inr (Or.inr rfl))⟩
                · exact ⟨memFace_of_isCyclicTriple hf_prev_ct (Or.inr (Or.inr rfl)),
                         memFace_of_isCyclicTriple hf_prev_ct (Or.inr (Or.inl rfl))⟩
              have hdef_v_sc : FD.dirEdgeFace v s_cur = some f_prev := by
                rcases hk_end with he | he
                · rw [he] at hg1 hg2
                  have hg2' : g2 = f_cur := Option.some.inj (hg2.symm.trans hf_cur_def)
                  subst hg2'
                  have hg1' : g1 = f_prev := by
                    rcases hg12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hf_prev_12 with h | h
                    · exact h.symm
                    · exact absurd h hfp_ne_fc
                    · exact absurd h hfp_ne_fc
                    · exact h.symm
                  rw [hg1, hg1']
                · rw [he] at hg1 hg2
                  have hg1' : g1 = f_cur := Option.some.inj (hg1.symm.trans hf_cur_def)
                  subst hg1'
                  have hg2' : g2 = f_prev := by
                    rcases hg12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hf_prev_12 with h | h
                    · exact absurd h hfp_ne_fc
                    · exact h.symm
                    · exact h.symm
                    · exact absurd h hfp_ne_fc
                  rw [hg2, hg2']
              obtain ⟨Φc, hΦc_θ, hΦc_sc, hΦc_v⟩ := ih s_cur hs_int (by omega) f_prev f_cur
                (by rw [hps]; exact hdef_v_sc) (by rw [hps]; exact hf_cur_def)
              rw [hps] at hΦc_v
              set Φ' := Φc.comp Ψ
              have hΦ'v : U0 f_cur v = Φ'.apply O := by dsimp only [Φ']; rw [Rigid2D.apply_comp, ← hU0v]; exact hΦc_v
              have hΦ'c : U0 f_cur s_cur = Φ'.apply q_cur := by dsimp only [Φ']; rw [Rigid2D.apply_comp, ← hU0cur]; exact hΦc_sc
              refine ⟨Φ', ?_, hΦ'v, hU0_nxt Φ' hΦ'v hΦ'c⟩
              simp only [hs_int, hps, and_self, ↓reduceIte]
              change Φc.θ + Ψ.θ = _
              rw [hΦc_θ, add_comm]
            · have hne_par : par0 C.intEdges[k].1 ≠ C.intEdges[k].2 ∧ par0 C.intEdges[k].2 ≠ C.intEdges[k].1 := by
                have hs_ne_p : s_cur ≠ p := ((mem_rotateAfter_iff hv_spec.2.1 hp_mem).mp hs_cur_rot).2
                rcases hk_end with he | he <;> rw [he]
                · refine ⟨fun h => hs_ne_p h.symm, fun h => ?_⟩
                  by_cases hs_int : C.nRim ≤ s_cur.val
                  · exact hch ⟨hs_int, h⟩
                  · have hfix := hrim0.1 s_cur (Nat.lt_of_not_le hs_int); rw [hfix] at h
                    exact C.primalGraph.loopless k (by change C.intEdges[k].1 = C.intEdges[k].2; rw [he, h])
                · refine ⟨fun h => ?_, fun h => hs_ne_p h.symm⟩
                  by_cases hs_int : C.nRim ≤ s_cur.val
                  · exact hch ⟨hs_int, h⟩
                  · have hfix := hrim0.1 s_cur (Nat.lt_of_not_le hs_int); rw [hfix] at h
                    exact C.primalGraph.loopless k (by change C.intEdges[k].1 = C.intEdges[k].2; rw [he, h])
              have hhing := hU0.hinged_uncut k hne_par.1 hne_par.2
              have hf_prev_12 : f_prev = C.face1 k ∨ f_prev = C.face2 k := by
                rw [← C.edgeInFace_iff_eq_face1_or_face2 k f_prev]
                rcases hk_end with he | he <;> rw [he]
                · exact ⟨memFace_of_isCyclicTriple hf_prev_ct (Or.inr (Or.inl rfl)),
                         memFace_of_isCyclicTriple hf_prev_ct (Or.inr (Or.inr rfl))⟩
                · exact ⟨memFace_of_isCyclicTriple hf_prev_ct (Or.inr (Or.inr rfl)),
                         memFace_of_isCyclicTriple hf_prev_ct (Or.inr (Or.inl rfl))⟩
              have hf_cur_12 : f_cur = C.face1 k ∨ f_cur = C.face2 k := by
                rw [← C.edgeInFace_iff_eq_face1_or_face2 k f_cur]
                rcases hk_end with he | he <;> rw [he]
                · exact ⟨memFace_of_isCyclicTriple hf_cur_ct (Or.inr (Or.inl rfl)),
                         memFace_of_isCyclicTriple hf_cur_ct (Or.inl rfl)⟩
                · exact ⟨memFace_of_isCyclicTriple hf_cur_ct (Or.inl rfl),
                         memFace_of_isCyclicTriple hf_cur_ct (Or.inr (Or.inl rfl))⟩
              have hEq_v : U0 f_cur v = U0 f_prev v := by
                rcases hk_end with he | he <;> rw [he] at hhing <;>
                  rcases hf_prev_12 with rfl | rfl <;> rcases hf_cur_12 with rfl | rfl <;>
                  first | rfl | exact hhing.1.symm | exact hhing.1 | exact hhing.2.symm | exact hhing.2
              have hEq_cur : U0 f_cur s_cur = U0 f_prev s_cur := by
                rcases hk_end with he | he <;> rw [he] at hhing <;>
                  rcases hf_prev_12 with rfl | rfl <;> rcases hf_cur_12 with rfl | rfl <;>
                  first | rfl | exact hhing.1.symm | exact hhing.1 | exact hhing.2.symm | exact hhing.2
              have hΨv : U0 f_cur v = Ψ.apply O := hEq_v.trans hU0v
              have hΨc : U0 f_cur s_cur = Ψ.apply q_cur := hEq_cur.trans hU0cur
              refine ⟨Ψ, by simp [hch], hΨv, hU0_nxt Ψ hΨv hΨc⟩
          obtain ⟨Φ', hΦ'θ, hΦ'v, hΦ'nxt⟩ := hstep_to_next
          obtain ⟨f_end, Φ_rem, hf_end_def, hres1, hθ_rem, hEnd_v, hEnd_l, hEnd_p⟩ :=
            ih_rem s_cur s_next q_cur q_next f_cur Φ' hnd_next
              (fun s hs => hsub s (List.mem_cons_of_mem s_cur hs))
              (fun ab hab => hcp ab (List.mem_cons_of_mem _ hab))
              hLcur hd_cur rfl hf_cur_def hΦ'v hΦ'nxt
          refine ⟨f_end, Φ_rem, hf_end_def, hres1, ?_, hEnd_v, hEnd_l, hEnd_p⟩
          rw [hθ_rem, hΦ'θ]
          have hnot_mem : s_cur ∉ (s_next :: rem2).toFinset.filter (fun c => C.nRim ≤ c.val ∧ par0 c = v) := by
            rw [Finset.mem_filter, List.mem_toFinset]
            exact fun h => hs_not_rem h.1
          by_cases hch : C.nRim ≤ s_cur.val ∧ par0 s_cur = v
          · have hfilt_eq : ((s_cur :: s_next :: rem2).toFinset.filter (fun c => C.nRim ≤ c.val ∧ par0 c = v)) =
                insert s_cur ((s_next :: rem2).toFinset.filter (fun c => C.nRim ≤ c.val ∧ par0 c = v)) := by
              apply Finset.ext; intro c; simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hc, h2⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hc, h2⟩
              · rintro (rfl | ⟨hc, h2⟩)
                · exact ⟨Or.inl rfl, hch⟩
                · exact ⟨Or.inr hc, h2⟩
            rw [hfilt_eq, Finset.sum_insert hnot_mem]; simp only [hch.1, hch.2, and_self, ↓reduceIte]; ring
          · have hfilt_eq : ((s_cur :: s_next :: rem2).toFinset.filter (fun c => C.nRim ≤ c.val ∧ par0 c = v)) =
                (s_next :: rem2).toFinset.filter (fun c => C.nRim ≤ c.val ∧ par0 c = v) := by
              apply Finset.ext; intro c; simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hc, h2⟩
                · exact absurd h2 hch
                · exact ⟨hc, h2⟩
              · rintro ⟨hc, h2⟩
                exact ⟨Or.inr hc, h2⟩
            rw [hfilt_eq]; simp only [hch, ↓reduceIte, add_zero]
      -- Invoke `hwalk` on `s₁ :: tl`!
      obtain ⟨f_end, Φ_rem, hf_end_def, hres1, hθ_rem, hEnd_v, hEnd_l, hEnd_p⟩ :=
        hwalk tl p s₁ p₀ (placeThird2D (pts p) (pts v) (pts s₁) p₀ O) fR Rigid2D.id
          (hrot_eq ▸ hrot_nd.1) (fun s hs => hrot_eq ▸ hs)
          (fun ab hab => (cyclicPairs_rotateAfter_perm hp_mem).subset (by simpa [cyclicPairs, hrot_eq] using hab))
          hLp hd_p0 rfl hfR (by simp [O]) (by simpa using hU0_s1)
      -- Identify `f_end = fL`!
      set s_last := (s₁ :: tl).getLast (List.cons_ne_nil _ _)
      have hs_last_pair : (s_last, p) ∈ cyclicPairs (FD.cwFan v) := by
        apply (cyclicPairs_rotateAfter_perm hp_mem).subset
        have hlast_mem : ∀ (l : List (Fin C.n)) (hne : l ≠ []) (prev : Fin C.n),
            (l.getLast hne, p) ∈ cyclicPairsGo p prev l := by
          intro l; induction l with
          | nil => intro hne; exact absurd rfl hne
          | cons a t iht =>
            intro _ prev; cases t with
            | nil => simp [cyclicPairsGo]
            | cons b t' => exact List.mem_cons_of_mem _ (iht (List.cons_ne_nil b t') a)
        rw [hrot_eq]; exact hlast_mem (s₁ :: tl) (List.cons_ne_nil _ _) p
      have hf_end_eq_fL : f_end = fL := by
        have hadj_vp : primalAdj C.intEdges v p := hrim0.2.1 v hv
        obtain ⟨k₀, hk₀_end⟩ : ∃ k : C.EdgeIdx, C.intEdges[k] = (v, p) ∨ C.intEdges[k] = (p, v) := by
          rcases hadj_vp with h | h
          · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h; exact ⟨⟨k, hk⟩, Or.inl heq⟩
          · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h; exact ⟨⟨k, hk⟩, Or.inr heq⟩
        obtain ⟨g1, g2, hg1, hg2, hg12⟩ := hFDspec.2 k₀
        have hfRL : (fR = C.face1 k₀ ∧ fL = C.face2 k₀) ∨ (fR = C.face2 k₀ ∧ fL = C.face1 k₀) := by
          rcases hk₀_end with he | he
          · rw [he] at hg1 hg2
            have h1 : g1 = fL := Option.some.inj (hg1.symm.trans hfL)
            have h2 : g2 = fR := Option.some.inj (hg2.symm.trans hfR)
            subst h1; subst h2
            rcases hg12 with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact Or.inr ⟨hb, ha⟩
            · exact Or.inl ⟨hb, ha⟩
          · rw [he] at hg1 hg2
            have h1 : g1 = fR := Option.some.inj (hg1.symm.trans hfR)
            have h2 : g2 = fL := Option.some.inj (hg2.symm.trans hfL)
            subst h1; subst h2; exact hg12
        have hf_end_12 : f_end = C.face1 k₀ ∨ f_end = C.face2 k₀ := by
          rw [← C.edgeInFace_iff_eq_face1_or_face2 k₀ f_end]
          have hct := (hv_spec.2.2.2.1 (s_last, p) hs_last_pair).choose_spec
          have hf_ct : isCyclicTriple C.faces[f_end] s_last v p = true :=
            (Option.some.inj (hct.1.symm.trans hf_end_def)) ▸ hct.2
          rcases hk₀_end with he | he <;> rw [he]
          · exact ⟨memFace_of_isCyclicTriple hf_ct (Or.inr (Or.inl rfl)),
                   memFace_of_isCyclicTriple hf_ct (Or.inr (Or.inr rfl))⟩
          · exact ⟨memFace_of_isCyclicTriple hf_ct (Or.inr (Or.inr rfl)),
                   memFace_of_isCyclicTriple hf_ct (Or.inr (Or.inl rfl))⟩
        have hf_end_ne_fR : f_end ≠ fR := by
          intro hfeq
          have hinj := (List.nodup_map_iff_inj_on hv_spec.2.1).mp hv_spec.2.2.2.2
          have hsl_rot : s_last ∈ rotateAfter (FD.cwFan v) p := hrot_eq ▸ List.getLast_mem (List.cons_ne_nil _ _)
          have hsl_fan : s_last ∈ FD.cwFan v := ((mem_rotateAfter_iff hv_spec.2.1 hp_mem).mp hsl_rot).1
          have hsl_ne_p : s_last ≠ p := ((mem_rotateAfter_iff hv_spec.2.1 hp_mem).mp hsl_rot).2
          exact hsl_ne_p (hinj s_last hsl_fan p hp_mem (hf_end_def.trans (hfeq ▸ hfR.symm)))
        rcases hfRL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hf_end_12 with h | h
        · exact absurd h hf_end_ne_fR
        · exact h
        · exact h
        · exact absurd h hf_end_ne_fR
      rw [hf_end_eq_fL] at hEnd_v hEnd_p
      -- Apply `fanWalkRay_closed_eq_rotAbout` to close the fan around `v`!
      set rest3 := (s₁ :: tl).map pts
      have hrest3_pos : ∀ s ∈ rest3, 0 < dist s (pts v) := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨u, hu, rfl⟩
        have hu_fan : u ∈ FD.cwFan v := ((mem_rotateAfter_iff hv_spec.2.1 hp_mem).mp (hrot_eq ▸ hu)).1
        rw [dist_comm]; exact hdist_adj v u ((hv_spec.2.2.1 u).mp hu_fan)
      have hclose := fanWalkRay_closed_eq_rotAbout (pts v) (pts p) O p₀ rest3 hLp hrest3_pos hd_p0
      have hwalk_eq : fanWalkRay (pts v) O (pts p) p₀ rest3 =
          fanWalkRay (pts v) O (pts s₁) (placeThird2D (pts p) (pts v) (pts s₁) p₀ O) (tl.map pts) := by
        simp [rest3, fanWalkRay]
      have hK_eq : 2 * Real.pi - fanAngleSum (pts v) (pts p) (rest3 ++ [pts p]) = vertexDefect FD.cwFan pts v := by
        have hsp_eq : (s₁ :: tl) = rotateAfter (FD.cwFan v) p := hrot_eq.symm
        dsimp only [rest3]
        rw [hsp_eq, fanAngleSum_eq_cyclicPairsGo]
        unfold vertexDefect
        congr 1
        exact ((cyclicPairs_rotateAfter_perm hp_mem).map _).sum_eq
      set Φ := Φ_rem.comp (Rigid2D.rotAbout O (vertexDefect FD.cwFan pts v))
      refine ⟨Φ, ?_, ?_, ?_⟩
      · -- Sum of `K_w` over `S0(v)` = `K_v` + sum over children of `v`!
        change Φ_rem.θ + vertexDefect FD.cwFan pts v = _
        rw [hθ_rem]
        simp only [Rigid2D.id, zero_add]
        let S_all : Finset (Fin C.n) := Finset.univ.filter (fun w => FinGraph.IsAncestor C.rimVerts par0 v w)
        let children : Finset (Fin C.n) := (s₁ :: tl).toFinset.filter (fun c => C.nRim ≤ c.val ∧ par0 c = v)
        have hpart : S_all = insert v (children.biUnion fun c =>
            Finset.univ.filter (fun w => FinGraph.IsAncestor C.rimVerts par0 c w)) := by
          apply Finset.ext; intro w
          simp only [S_all, children, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_biUnion, List.mem_toFinset]
          by_cases hwv : w = v
          · subst hwv; simp only [true_or, iff_true]; exact Relation.ReflTransGen.refl
          · simp only [hwv, false_or]
            rw [show FinGraph.IsAncestor C.rimVerts par0 v w ↔ (FinGraph.IsAncestor C.rimVerts par0 v w ∧ w ≠ v) by tauto,
                isAncestor_iff_child hrim0]
            constructor
            · rintro ⟨c, hc_int, hpc, hanc⟩
              have hc_fan : c ∈ FD.cwFan v := (hv_spec.2.2.1 c).mpr (by
                have h := hrim0.2.1 c hc_int; rw [hpc] at h; rcases h with h1 | h2; exact Or.inr h1; exact Or.inl h2)
              have hc_ne_p : c ≠ p := by
                intro heq; have h1 := forestDepth_par hrim0 hc_int; have h2 := forestDepth_par hrim0 hv
                rw [hpc] at h1; rw [heq] at h1; dsimp only [p] at h1; omega
              have hc_rot : c ∈ s₁ :: tl := hrot_eq ▸ (mem_rotateAfter_iff hv_spec.2.1 hp_mem).mpr ⟨hc_fan, hc_ne_p⟩
              exact ⟨c, ⟨hc_rot, hc_int, hpc⟩, hanc⟩
            · rintro ⟨c, ⟨_, hc_int, hpc⟩, hanc⟩
              exact ⟨c, hc_int, hpc, hanc⟩
        have hv_not_bi : v ∉ children.biUnion (fun c =>
            Finset.univ.filter (fun w => FinGraph.IsAncestor C.rimVerts par0 c w)) := by
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
          intro c hc hanc
          have hc_int := (Finset.mem_filter.mp hc).2.1
          have hpc := (Finset.mem_filter.mp hc).2.2
          have hle := isAncestor_depth_le hrim0 hanc
          have hd := forestDepth_par hrim0 hc_int
          rw [hpc] at hd; omega
        have hdisj : Set.PairwiseDisjoint (children : Set (Fin C.n))
            (fun c => Finset.univ.filter (fun w => FinGraph.IsAncestor C.rimVerts par0 c w)) := by
          intro c₁ hc₁ c₂ hc₂ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          have hc1' := (Finset.mem_filter.mp hc₁).2
          have hc2' := (Finset.mem_filter.mp hc₂).2
          exact hne (isAncestor_children_unique hrim0 hc1'.1 hc1'.2 (Finset.mem_filter.mp hw1).2
            hc2'.1 hc2'.2 (Finset.mem_filter.mp hw2).2)
        dsimp only [S_all, children] at hpart hv_not_bi hdisj
        rw [hpart, Finset.sum_insert hv_not_bi, Finset.sum_biUnion hdisj, add_comm]
      · dsimp only [Φ]
        rw [Rigid2D.apply_comp, Rigid2D.apply_rotAbout_center]
        exact hEnd_v
      · dsimp only [Φ]
        rw [Rigid2D.apply_comp, ← hK_eq]
        have hpcl := hclose.1
        rw [hwalk_eq, hres1] at hpcl
        rw [← hpcl]
        exact hEnd_p

/-- Predicate: `k` is a cut edge of `par0` lying on the ancestry path of `w` (`w ∈ S_u^{(0)}`). -/
@[expose] def isCutEdgeOnPath (C : CapComplex) (par0 : Fin C.n → Fin C.n) (w : Fin C.n) (k : C.EdgeIdx) : Prop :=
  (C.nRim ≤ C.intEdges[k].1.val ∧ par0 C.intEdges[k].1 = C.intEdges[k].2 ∧
    FinGraph.IsAncestor C.rimVerts par0 C.intEdges[k].1 w) ∨
  (C.nRim ≤ C.intEdges[k].2.val ∧ par0 C.intEdges[k].2 = C.intEdges[k].1 ∧
    FinGraph.IsAncestor C.rimVerts par0 C.intEdges[k].2 w)

/-! ## 2. Zero-Winding Local Holonomy (`local_holonomy_bound`) -/

private lemma refUnfolding_edge_step_rel
    (C : CapComplex) (FD : CapFanData C) (hFD : checkCapFanData C FD = true)
    (pts : Fin C.n → E3)
    (hdist_pos : ∀ k : C.EdgeIdx, 0 < dist (pts C.intEdges[k].1) (pts C.intEdges[k].2))
    (hK_nonneg : ∀ w : Fin C.n, C.nRim ≤ w.val → 0 ≤ vertexDefect FD.cwFan pts w)
    (par0 : Fin C.n → Fin C.n) (hrim0 : C.IsRimForest par0)
    (U0 : C.FaceIdx → Fin C.n → E2) (hU0 : IsRefUnfolding C FD pts par0 U0)
    (k : C.EdgeIdx) (fi fj : C.FaceIdx)
    (h12 : (fi = C.face1 k ∧ fj = C.face2 k) ∨ (fi = C.face2 k ∧ fj = C.face1 k)) :
    ∃ Ψ : Rigid2D,
      |Ψ.θ| = ∑ w ∈ Finset.univ.filter (fun w : Fin C.n => C.nRim ≤ w.val ∧ isCutEdgeOnPath C par0 w k),
        vertexDefect FD.cwFan pts w ∧
      U0 fj C.intEdges[k].1 = Ψ.apply (U0 fi C.intEdges[k].1) ∧
      U0 fj C.intEdges[k].2 = Ψ.apply (U0 fi C.intEdges[k].2) := by
  have hFDspec := checkCapFanData_spec hFD
  set u := C.intEdges[k].1
  set v := C.intEdges[k].2
  by_cases hcut : par0 u = v ∨ par0 v = u
  · have hchild : (C.nRim ≤ u.val ∧ par0 u = v) ∨ (C.nRim ≤ v.val ∧ par0 v = u) := by
      rcases hcut with h1 | h2
      · by_cases hu : C.nRim ≤ u.val
        · exact Or.inl ⟨hu, h1⟩
        · exfalso; have := hrim0.1 u (Nat.lt_of_not_le hu); rw [this] at h1
          exact C.primalGraph.loopless k h1
      · by_cases hv : C.nRim ≤ v.val
        · exact Or.inr ⟨hv, h2⟩
        · exfalso; have := hrim0.1 v (Nat.lt_of_not_le hv); rw [this] at h2
          exact C.primalGraph.loopless k h2.symm
    obtain ⟨g1, g2, hg1, hg2, hg12⟩ := hFDspec.2 k
    have hfrom_child : ∀ (c p : Fin C.n), C.nRim ≤ c.val → par0 c = p →
        ((c = u ∧ p = v) ∨ (c = v ∧ p = u)) →
        ∃ Ψ : Rigid2D,
          |Ψ.θ| = ∑ w ∈ Finset.univ.filter (fun w : Fin C.n => C.nRim ≤ w.val ∧ isCutEdgeOnPath C par0 w k),
            vertexDefect FD.cwFan pts w ∧
          U0 fj u = Ψ.apply (U0 fi u) ∧ U0 fj v = Ψ.apply (U0 fi v) := by
      intro c p hc hpc hcp
      have hanc_eq : Finset.univ.filter (fun w : Fin C.n => FinGraph.IsAncestor C.rimVerts par0 c w) =
          Finset.univ.filter (fun w : Fin C.n => C.nRim ≤ w.val ∧ isCutEdgeOnPath C par0 w k) := by
        apply Finset.ext; intro w
        rw [Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, isCutEdgeOnPath]
        have hno_rev : ¬ (C.nRim ≤ p.val ∧ par0 p = c) := by
          rintro ⟨hp_int, hpp⟩
          have h1 := forestDepth_par hrim0 hc
          have h2 := forestDepth_par hrim0 hp_int
          rw [hpc] at h1; rw [hpp] at h2; omega
        have hw_int : FinGraph.IsAncestor C.rimVerts par0 c w → C.nRim ≤ w.val :=
          isAncestor_int_of_int hrim0 hc
        rcases hcp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · constructor
          · intro h; exact ⟨hw_int h, Or.inl ⟨hc, hpc, h⟩⟩
          · rintro ⟨_, ⟨_, _, h⟩ | ⟨hp1, hp2, _⟩⟩
            · exact h
            · exact absurd ⟨hp1, hp2⟩ hno_rev
        · constructor
          · intro h; exact ⟨hw_int h, Or.inr ⟨hc, hpc, h⟩⟩
          · rintro ⟨_, ⟨hp1, hp2, _⟩ | ⟨_, _, h⟩⟩
            · exact absurd ⟨hp1, hp2⟩ hno_rev
            · exact h
      have hsum_nn : 0 ≤ ∑ w ∈ Finset.univ.filter (fun w : Fin C.n => FinGraph.IsAncestor C.rimVerts par0 c w),
          vertexDefect FD.cwFan pts w := by
        apply Finset.sum_nonneg
        intro w hw; rw [hanc_eq] at hw
        exact hK_nonneg w (Finset.mem_filter.mp hw).2.1
      have hex_pair : ∃ fR0 fL0 : C.FaceIdx,
          FD.dirEdgeFace p c = some fR0 ∧ FD.dirEdgeFace c p = some fL0 ∧
          ((fR0 = fi ∧ fL0 = fj) ∨ (fR0 = fj ∧ fL0 = fi)) := by
        rcases hcp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨g2, g1, hg2, hg1, ?_⟩
          rcases hg12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · refine ⟨g1, g2, hg1, hg2, ?_⟩
          rcases hg12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
      obtain ⟨fR0, fL0, hfR0, hfL0, hdir⟩ := hex_pair
      obtain ⟨Φ, hΦθ, hΦc, hΦp⟩ := refUnfolding_cutEdge_rot_aux C FD hFD pts hdist_pos par0 hrim0 U0 hU0
        (C.n - forestDepth C par0 hrim0 c) c hc le_rfl fR0 fL0 (hpc ▸ hfR0) (hpc ▸ hfL0)
      rw [hpc] at hΦp
      rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨Φ, by rw [hΦθ, abs_of_nonneg hsum_nn, hanc_eq], ?_, ?_⟩
        · rcases hcp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        · rcases hcp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      · refine ⟨Φ.inv, ?_, ?_, ?_⟩
        · change |-Φ.θ| = _; rw [abs_neg, hΦθ, abs_of_nonneg hsum_nn, hanc_eq]
        · rcases hcp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hΦc, Rigid2D.apply_inv_apply]
          · rw [hΦp, Rigid2D.apply_inv_apply]
        · rcases hcp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hΦp, Rigid2D.apply_inv_apply]
          · rw [hΦc, Rigid2D.apply_inv_apply]
    rcases hchild with ⟨hu, hpu⟩ | ⟨hv, hpv⟩
    · exact hfrom_child u v hu hpu (Or.inl ⟨rfl, rfl⟩)
    · exact hfrom_child v u hv hpv (Or.inr ⟨rfl, rfl⟩)
  · push Not at hcut
    have hhing := hU0.hinged_uncut k hcut.1 hcut.2
    refine ⟨Rigid2D.id, ?_, ?_, ?_⟩
    · have hempty : Finset.univ.filter (fun w : Fin C.n => C.nRim ≤ w.val ∧ isCutEdgeOnPath C par0 w k) = ∅ := by
        apply Finset.ext; intro w
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, isCutEdgeOnPath]
        rintro ⟨_, ⟨_, h1, _⟩ | ⟨_, h2, _⟩⟩
        · exact hcut.1 h1
        · exact hcut.2 h2
      rw [hempty, Finset.sum_empty]; simp [Rigid2D.id]
    · simp only [Rigid2D.apply_id]
      rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hhing.1.symm
      · exact hhing.1
    · simp only [Rigid2D.apply_id]
      rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hhing.2.symm
      · exact hhing.2

/-- **Zero-Winding Local Holonomy Bound (`local_holonomy_bound`):**
Given a reference unfolding `U0` for `par0` anchored at `f_anchor` (`φ f_anchor = U0 f_anchor`),
a non-overlapping development `φ` hinged along `Tstar`, and ANY `Nodup` dual trail `P` in `Tstar`
from `f_anchor` to face `f` whose edges all satisfy `E_ok : C.EdgeIdx → Prop`:
there exist `D : Rigid2D` mapping `U0 f` to `φ f` on all 3 vertices of `f`, and a lifted angle
`ω : ℝ` with `∀ v, rot2 D.θ v = rot2 ω v` and
`|ω| ≤ ∑ w ∈ intVerts, (count of edges k satisfying E_ok k ∧ isCutEdgeOnPath C par0 w k) * K_w`! -/
theorem local_holonomy_bound
    (C : CapComplex) (FD : CapFanData C) (hFD : checkCapFanData C FD = true)
    (pts : Fin C.n → E3) (_hpts : Function.Injective pts) (hface_inj : Function.Injective (C.faceFinset pts))
    (hdist_pos : ∀ k : C.EdgeIdx, 0 < dist (pts C.intEdges[k].1) (pts C.intEdges[k].2))
    (hheight_face : ∀ fi : C.FaceIdx,
      0 < triHeight3D (pts C.faces[fi].1) (pts C.faces[fi].2.1) (pts C.faces[fi].2.2) ∧
      0 < triHeight3D (pts C.faces[fi].2.1) (pts C.faces[fi].2.2) (pts C.faces[fi].1) ∧
      0 < triHeight3D (pts C.faces[fi].2.2) (pts C.faces[fi].1) (pts C.faces[fi].2.1))
    (hK_nonneg : ∀ w : Fin C.n, C.nRim ≤ w.val → 0 ≤ vertexDefect FD.cwFan pts w)
    (φ : Finset E3 → E3 → E2) (hdev : IsDevelopment (C.faceFinsets pts) φ)
    (hno : ¬ Overlaps (C.faceFinsets pts) φ)
    (Tstar : Finset C.EdgeIdx)
    (hhinged : ∀ k ∈ Tstar, Hinged φ (C.faceFinset pts (C.face1 k)) (C.faceFinset pts (C.face2 k)))
    (par0 : Fin C.n → Fin C.n) (hrim0 : C.IsRimForest par0)
    (U0 : C.FaceIdx → Fin C.n → E2) (hU0 : IsRefUnfolding C FD pts par0 U0)
    (f_anchor : C.FaceIdx)
    (hanchor : ∀ v : Fin C.n, memFace v C.faces[f_anchor] → φ (C.faceFinset pts f_anchor) (pts v) = U0 f_anchor v)
    (E_ok : C.EdgeIdx → Prop) [DecidablePred E_ok]
    (f : C.FaceIdx) (P : List C.EdgeIdx)
    (hP : C.dualGraph.IsTrail (Tstar.filter E_ok) f_anchor f P) :
    ∃ (D : Rigid2D) (ω : ℝ),
      (∀ v : Fin C.n, memFace v C.faces[f] → φ (C.faceFinset pts f) (pts v) = D.apply (U0 f v)) ∧
      (∀ v : E2, rot2 D.θ v = rot2 ω v) ∧
      |ω| ≤ ∑ w ∈ Finset.univ.filter (fun w : Fin C.n => C.nRim ≤ w.val),
        ((Finset.univ.filter (fun k : C.EdgeIdx => E_ok k ∧ isCutEdgeOnPath C par0 w k)).card : ℝ) *
          vertexDefect FD.cwFan pts w := by
  -- Helper: single dual-edge propagation of `(D, ω)` along an edge `e ∈ Tstar` from `a` to `b`!
  have hstep_walk : ∀ (a b : C.FaceIdx) (e : C.EdgeIdx) (D : Rigid2D) (ω : ℝ),
      e ∈ Tstar →
      (C.dualGraph.endpts e = (a, b) ∨ C.dualGraph.endpts e = (b, a)) →
      (∀ v : Fin C.n, memFace v C.faces[a] → φ (C.faceFinset pts a) (pts v) = D.apply (U0 a v)) →
      (∀ x : E2, rot2 D.θ x = rot2 ω x) →
      ∃ (D' : Rigid2D) (ω' : ℝ),
        (∀ v : Fin C.n, memFace v C.faces[b] → φ (C.faceFinset pts b) (pts v) = D'.apply (U0 b v)) ∧
        (∀ x : E2, rot2 D'.θ x = rot2 ω' x) ∧
        |ω' - ω| = ∑ w ∈ Finset.univ.filter (fun w : Fin C.n => C.nRim ≤ w.val ∧ isCutEdgeOnPath C par0 w e),
          vertexDefect FD.cwFan pts w := by
    intro a b e D ω heT hend hDa hωa
    have h12 : (a = C.face1 e ∧ b = C.face2 e) ∨ (a = C.face2 e ∧ b = C.face1 e) := by
      rcases hend with h | h
      · exact Or.inl ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
      · exact Or.inr ⟨(congrArg Prod.snd h).symm, (congrArg Prod.fst h).symm⟩
    obtain ⟨Ψ, hΨθ, hΨ1, hΨ2⟩ :=
      refUnfolding_edge_step_rel C FD hFD pts hdist_pos hK_nonneg par0 hrim0 U0 hU0 e a b h12
    -- Extract opposite directed edge `(u, v)` on `(a, b)`
    have hor := checkCapFanData_orient_spec hFD e
    have hab_ne : a ≠ b := by
      rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact C.face1_ne_face2 e
      · exact (C.face1_ne_face2 e).symm
    have hdir_uv : ∃ u v : Fin C.n,
        ((u = C.intEdges[e].1 ∧ v = C.intEdges[e].2) ∨ (u = C.intEdges[e].2 ∧ v = C.intEdges[e].1)) ∧
        hasDirEdge C.faces[a] u v = true ∧ hasDirEdge C.faces[b] v u = true := by
      rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨C.intEdges[e].1, C.intEdges[e].2, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
      · exact ⟨C.intEdges[e].2, C.intEdges[e].1, Or.inr ⟨rfl, rfl⟩, h1, h2⟩
      · exact ⟨C.intEdges[e].2, C.intEdges[e].1, Or.inr ⟨rfl, rfl⟩, h2, h1⟩
      · exact ⟨C.intEdges[e].1, C.intEdges[e].2, Or.inl ⟨rfl, rfl⟩, h2, h1⟩
    obtain ⟨u, v, huv_eq, hau, hbv⟩ := hdir_uv
    obtain ⟨w, haw⟩ := isCyclicTriple_of_hasDirEdge hau
    obtain ⟨w', hbw'⟩ := isCyclicTriple_of_hasDirEdge hbv
    have ha_eq : C.faceFinset pts a = {pts u, pts v, pts w} := face3_eq_of_isCyclicTriple pts haw
    have hb_eq : C.faceFinset pts b = {pts v, pts u, pts w'} := face3_eq_of_isCyclicTriple pts hbw'
    have hfab_ne : C.faceFinset pts a ≠ C.faceFinset pts b := fun h => hab_ne (hface_inj h)
    have hhing_ab : Hinged φ (C.faceFinset pts a) (C.faceFinset pts b) := by
      have hhh := hhinged e heT
      rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hhh
      · rcases hhh with ⟨p, q, hpq, hp1, hq1, hp2, hq2, h1, h2⟩
        exact ⟨p, q, hpq, hp2, hq2, hp1, hq1, h1.symm, h2.symm⟩
    have hL_uv : 0 < dist (pts u) (pts v) := by
      have h := hdist_pos e
      rcases huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · rwa [dist_comm]
    have hL_vu : 0 < dist (pts v) (pts u) := by rwa [dist_comm]
    have hheight_cyc : ∀ (fi : C.FaceIdx) (x y z : Fin C.n), isCyclicTriple C.faces[fi] x y z = true →
        0 < triHeight3D (pts x) (pts y) (pts z) := by
      intro fi x y z hc
      have hh := hheight_face fi
      unfold isCyclicTriple at hc
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with (⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩
      · exact hh.1
      · exact hh.2.2
      · exact hh.2.1
    have hne_w := ne_of_triHeight3D_pos hL_uv (hheight_cyc a u v w haw)
    have hsh := hinged_eq_shared_edge (ha_eq ▸ hb_eq ▸ hfab_ne) hne_w.2.1 hne_w.2.2
      (ha_eq ▸ hb_eq ▸ hhing_ab)
    have hφu : φ (C.faceFinset pts a) (pts u) = φ (C.faceFinset pts b) (pts u) := by
      rw [ha_eq, hb_eq]; exact hsh.1
    have hφv : φ (C.faceFinset pts a) (pts v) = φ (C.faceFinset pts b) (pts v) := by
      rw [ha_eq, hb_eq]; exact hsh.2
    have ha_pos : 0 < det2 (φ (C.faceFinset pts a) (pts u)) (φ (C.faceFinset pts a) (pts v))
        (φ (C.faceFinset pts a) (pts w)) := by
      rw [hDa u (memFace_of_isCyclicTriple haw (Or.inl rfl)),
          hDa v (memFace_of_isCyclicTriple haw (Or.inr (Or.inl rfl))),
          hDa w (memFace_of_isCyclicTriple haw (Or.inr (Or.inr rfl))),
          D.det2_apply]
      have hdet_u0 : det2 (U0 a u) (U0 a v) (U0 a w) =
          det2 (U0 a C.faces[a].1) (U0 a C.faces[a].2.1) (U0 a C.faces[a].2.2) := by
        unfold isCyclicTriple at haw
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at haw
        rcases haw with (⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩ <;> (unfold det2; ring)
      rw [hdet_u0]; exact hU0.pos_orient_face a
    have hunf := hinge_unfold_unique hdev hno (cap_faceFinset_mem C pts a) (cap_faceFinset_mem C pts b)
      hfab_ne ha_eq hb_eq hφu hφv hL_vu (hheight_cyc b v u w' hbw') ha_pos
    -- Define `D' := D.comp Ψ.inv` and `ω' := ω - Ψ.θ`!
    let D' := D.comp Ψ.inv
    have hΨu : U0 b u = Ψ.apply (U0 a u) := by
      rcases huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hΨv : U0 b v = Ψ.apply (U0 a v) := by
      rcases huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hD'u : φ (C.faceFinset pts b) (pts u) = D'.apply (U0 b u) := by
      dsimp only [D']
      rw [Rigid2D.apply_comp, hΨu, Rigid2D.apply_inv_apply, ← hφu]
      exact hDa u (memFace_of_isCyclicTriple haw (Or.inl rfl))
    have hD'v : φ (C.faceFinset pts b) (pts v) = D'.apply (U0 b v) := by
      dsimp only [D']
      rw [Rigid2D.apply_comp, hΨv, Rigid2D.apply_inv_apply, ← hφv]
      exact hDa v (memFace_of_isCyclicTriple haw (Or.inr (Or.inl rfl)))
    have hD'w' : φ (C.faceFinset pts b) (pts w') = D'.apply (U0 b w') := by
      have hdet_u0b : 0 < det2 (U0 b v) (U0 b u) (U0 b w') := by
        have hdet_eq : det2 (U0 b v) (U0 b u) (U0 b w') =
            det2 (U0 b C.faces[b].1) (U0 b C.faces[b].2.1) (U0 b C.faces[b].2.2) := by
          unfold isCyclicTriple at hbw'
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbw'
          rcases hbw' with (⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩ <;> (unfold det2; ring)
        rw [hdet_eq]; exact hU0.pos_orient_face b
      have hu0_w' : U0 b w' = placeThird2D (pts v) (pts u) (pts w') (U0 b v) (U0 b u) :=
        eq_placeThird2D_of_dist_of_det2_pos
          (hU0.isom b v u (memFace_of_isCyclicTriple hbw' (Or.inl rfl)) (memFace_of_isCyclicTriple hbw' (Or.inr (Or.inl rfl))))
          hL_vu
          (hU0.isom b v w' (memFace_of_isCyclicTriple hbw' (Or.inl rfl)) (memFace_of_isCyclicTriple hbw' (Or.inr (Or.inr rfl))))
          (hU0.isom b u w' (memFace_of_isCyclicTriple hbw' (Or.inr (Or.inl rfl))) (memFace_of_isCyclicTriple hbw' (Or.inr (Or.inr rfl))))
          hdet_u0b
      rw [hu0_w', rigid_placeThird2D, ← hD'v, ← hD'u, ← hφv, ← hφu]
      exact hunf.2
    refine ⟨D', ω - Ψ.θ, ?_, ?_, ?_⟩
    · intro z hz
      have hmem_z : z = v ∨ z = u ∨ z = w' := by
        unfold isCyclicTriple at hbw'
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbw'
        unfold memFace at hz
        rcases hbw' with (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩
        · rw [h1, h2, h3] at hz; exact hz
        · rw [h1, h2, h3] at hz; rcases hz with h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
        · rw [h1, h2, h3] at hz; rcases hz with h | h | h
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
      rcases hmem_z with rfl | rfl | rfl
      · exact hD'v
      · exact hD'u
      · exact hD'w'
    · intro x
      change rot2 (D.θ + (-Ψ.θ)) x = rot2 (ω - Ψ.θ) x
      rw [rot2_add, hωa, ← rot2_add, sub_eq_add_neg]
    · have : ω - Ψ.θ - ω = -Ψ.θ := by ring
      rw [this, abs_neg, hΨθ]
  -- Induct along any walk starting at ANY `f_start` with `(D0, ω0)`!
  have hwalk_ind : ∀ (f_start f_end : C.FaceIdx) (P' : List C.EdgeIdx),
      C.dualGraph.IsWalk (Tstar.filter E_ok) f_start f_end P' →
      ∀ (D0 : Rigid2D) (ω0 : ℝ),
        (∀ v : Fin C.n, memFace v C.faces[f_start] → φ (C.faceFinset pts f_start) (pts v) = D0.apply (U0 f_start v)) →
        (∀ x : E2, rot2 D0.θ x = rot2 ω0 x) →
        ∃ (D : Rigid2D) (ω : ℝ),
          (∀ v : Fin C.n, memFace v C.faces[f_end] → φ (C.faceFinset pts f_end) (pts v) = D.apply (U0 f_end v)) ∧
          (∀ x : E2, rot2 D.θ x = rot2 ω x) ∧
          |ω - ω0| ≤ (P'.map fun k => ∑ w ∈ Finset.univ.filter (fun w : Fin C.n => C.nRim ≤ w.val ∧ isCutEdgeOnPath C par0 w k),
            vertexDefect FD.cwFan pts w).sum := by
    intro f_start f_end P' hwalk
    induction hwalk with
    | nil u =>
      intro D0 ω0 hD0 hω0
      exact ⟨D0, ω0, hD0, hω0, by simp⟩
    | @cons a b c e Q heS hend _ ih =>
      intro D0 ω0 hD0 hω0
      have heT : e ∈ Tstar := (Finset.mem_filter.mp heS).1
      obtain ⟨D1, ω1, hD1, hω1, hstep_abs⟩ := hstep_walk a b e D0 ω0 heT hend hD0 hω0
      obtain ⟨D2, ω2, hD2, hω2, hrest_le⟩ := ih D1 ω1 hD1 hω1
      refine ⟨D2, ω2, hD2, hω2, ?_⟩
      simp only [List.map_cons, List.sum_cons]
      have htri : |ω2 - ω0| ≤ |ω2 - ω1| + |ω1 - ω0| := by
        have : ω2 - ω0 = (ω2 - ω1) + (ω1 - ω0) := by ring
        rw [this]; exact abs_add_le _ _
      linarith
  -- Apply `hwalk_ind` to the `Nodup` trail `P` from `f_anchor` to `f`, and swap the double sum!
  obtain ⟨D, ω, hDf, hωf, hω_le⟩ := hwalk_ind f_anchor f P hP.1 Rigid2D.id 0
    (fun v hv => by simpa using hanchor v hv) (fun _ => rfl)
  refine ⟨D, ω, hDf, hωf, ?_⟩
  rw [sub_zero] at hω_le
  refine le_trans hω_le ?_
  let term : C.EdgeIdx → ℝ := fun k =>
    ∑ w ∈ Finset.univ.filter (fun w : Fin C.n => C.nRim ≤ w.val ∧ isCutEdgeOnPath C par0 w k),
      vertexDefect FD.cwFan pts w
  have hterm_nn : ∀ k : C.EdgeIdx, 0 ≤ term k := fun k =>
    Finset.sum_nonneg fun w hw => hK_nonneg w (Finset.mem_filter.mp hw).2.1
  have hsum_P : (P.map term).sum = ∑ k ∈ P.toFinset, term k := by
    rw [List.sum_toFinset _ hP.2]
  have hsub_P : P.toFinset ⊆ Finset.univ.filter E_ok := by
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Finset.mem_filter.mp (hP.1.mem_edges (List.mem_toFinset.mp hk))).2⟩
  calc (P.map term).sum
      = ∑ k ∈ P.toFinset, term k := hsum_P
    _ ≤ ∑ k ∈ Finset.univ.filter E_ok, term k := Finset.sum_le_sum_of_subset_of_nonneg hsub_P (fun k _ _ => hterm_nn k)
    _ = ∑ k ∈ Finset.univ.filter E_ok,
          ∑ w ∈ Finset.univ.filter (fun w : Fin C.n => C.nRim ≤ w.val),
            if isCutEdgeOnPath C par0 w k then vertexDefect FD.cwFan pts w else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        dsimp only [term]
        rw [← Finset.sum_filter, Finset.filter_filter]
    _ = ∑ w ∈ Finset.univ.filter (fun w : Fin C.n => C.nRim ≤ w.val),
          ∑ k ∈ Finset.univ.filter E_ok,
            if isCutEdgeOnPath C par0 w k then vertexDefect FD.cwFan pts w else 0 := Finset.sum_comm
    _ = ∑ w ∈ Finset.univ.filter (fun w : Fin C.n => C.nRim ≤ w.val),
          ((Finset.univ.filter (fun k : C.EdgeIdx => E_ok k ∧ isCutEdgeOnPath C par0 w k)).card : ℝ) *
            vertexDefect FD.cwFan pts w := by
        apply Finset.sum_congr rfl
        intro w _
        rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]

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
      have hgl : (a :: tl).getLast?.getD prev = tl.getLast?.getD a := by cases tl <;> rfl
      simp only [List.cons_append, cyclicPairsGo, hgl]
      have h := ihtl a
      exact ⟨List.mem_cons_of_mem _ h.1, List.mem_cons_of_mem _ h.2⟩
  have h := hgo_mem pre p
  exact ⟨hperm.subset h.1, hperm.subset h.2⟩

/-! ## 3. Entry-Face Helper & Right-Bank Vertex-Drift Bound (`right_bank_vertex_drift_le`) -/

/-- For any interior vertex `v`, extract its entry face index `fi = dirEdgeFace (par v) v`,
matching `entryFaceOf v` and positively oriented whenever `hpos_all` holds. -/
lemma entryFaceIdx_spec
    (C : CapComplex) (FD : CapFanData C) (hFD : checkCapFanData C FD = true)
    (pts : Fin C.n → E3) (φ : Finset E3 → E3 → E2)
    (hpos_all : ∀ fi : C.FaceIdx,
      0 < det2 (φ (C.faceFinset pts fi) (pts C.faces[fi].1))
               (φ (C.faceFinset pts fi) (pts C.faces[fi].2.1))
               (φ (C.faceFinset pts fi) (pts C.faces[fi].2.2)))
    (par : Fin C.n → Fin C.n) (hrim : C.IsRimForest par)
    {v : Fin C.n} (hv : C.nRim ≤ v.val) :
    ∃ fi : C.FaceIdx,
      FD.dirEdgeFace (par v) v = some fi ∧
      C.faceFinset pts fi = entryFaceOf C FD pts par v ∧
      memFace v C.faces[fi] ∧
      memFace (par v) C.faces[fi] ∧
      0 < det2 (φ (entryFaceOf C FD pts par v) (pts (par v)))
               (uPreOf C FD pts φ par v)
               (φ (entryFaceOf C FD pts par v) (pts ((rotateAfter (FD.cwFan v) (par v)).head?.getD (par v)))) := by
  have hFDspec := checkCapFanData_spec hFD
  have hv_spec := hFDspec.1 v hv
  have hp_mem : par v ∈ FD.cwFan v := (hv_spec.2.2.1 (par v)).mpr (hrim.2.1 v hv)
  cases hrot : rotateAfter (FD.cwFan v) (par v) with
  | nil =>
    exfalso
    have hlen := (rotateAfter_perm_cons hp_mem).length_eq
    have := hv_spec.1; rw [hrot] at hlen; simp at hlen; omega
  | cons s0 rest0 =>
    have hpair0 : (par v, s0) ∈ cyclicPairs (FD.cwFan v) :=
      (cyclicPairs_rotateAfter_perm hp_mem).subset (by simp [cyclicPairs, cyclicPairsGo, hrot])
    obtain ⟨fi, hdef, hcyc⟩ := hv_spec.2.2.2.1 (par v, s0) hpair0
    have hfeq : C.faceFinset pts fi = entryFaceOf C FD pts par v := by
      dsimp only [entryFaceOf]; rw [hrot]; exact face3_eq_of_isCyclicTriple pts hcyc
    refine ⟨fi, hdef, hfeq,
      memFace_of_isCyclicTriple hcyc (Or.inr (Or.inl rfl)),
      memFace_of_isCyclicTriple hcyc (Or.inl rfl), ?_⟩
    dsimp only [uPreOf]; rw [← hfeq]
    simp only [List.head?_cons, Option.getD_some]
    rw [det2_of_isCyclicTriple _ hcyc]
    exact hpos_all fi

/-- **Right-Bank Vertex-Drift Bound (`right_bank_vertex_drift_le`)**:
For any interior root `x` with `par x = p`, enclosure `barS` containing `S_x`,
reference unfolding `U0` anchored at `f_anchor = dirEdgeFace p x`, and right-bank bounds
`Ω_loc ≤ π`, `Θ_S < 1/2`, `e_edge`, `e_d0`, `e_jump`, every strict descendant `z ∈ S_x \ {x}`
satisfies:
`‖uPreOf z - q0 z‖ ≤ (e_edge + e_d0 + e_jump) / (1 - 2 * Θ_S) + δ0 z`! -/
theorem right_bank_vertex_drift_le
    (C : CapComplex) (FD : CapFanData C) (hFD : checkCapFanData C FD = true)
    (pts : Fin C.n → E3) (hpts : Function.Injective pts) (hface_inj : Function.Injective (C.faceFinset pts))
    (hdist_pos : ∀ k : C.EdgeIdx, 0 < dist (pts C.intEdges[k].1) (pts C.intEdges[k].2))
    (hheight_face : ∀ fi : C.FaceIdx,
      0 < triHeight3D (pts C.faces[fi].1) (pts C.faces[fi].2.1) (pts C.faces[fi].2.2) ∧
      0 < triHeight3D (pts C.faces[fi].2.1) (pts C.faces[fi].2.2) (pts C.faces[fi].1) ∧
      0 < triHeight3D (pts C.faces[fi].2.2) (pts C.faces[fi].1) (pts C.faces[fi].2.1))
    (hheight_fan : ∀ (v : Fin C.n), C.nRim ≤ v.val → ∀ ab ∈ cyclicPairs (FD.cwFan v),
      0 < triHeight3D (pts ab.1) (pts v) (pts ab.2))
    (hK_nonneg : ∀ w : Fin C.n, C.nRim ≤ w.val → 0 ≤ vertexDefect FD.cwFan pts w)
    (φ : Finset E3 → E3 → E2) (hdev : IsDevelopment (C.faceFinsets pts) φ)
    (hno : ¬ Overlaps (C.faceFinsets pts) φ)
    (hpos_all : ∀ fi : C.FaceIdx,
      0 < det2 (φ (C.faceFinset pts fi) (pts C.faces[fi].1))
               (φ (C.faceFinset pts fi) (pts C.faces[fi].2.1))
               (φ (C.faceFinset pts fi) (pts C.faces[fi].2.2)))
    (par : Fin C.n → Fin C.n) (Tstar : Finset C.EdgeIdx)
    (hrim : C.IsRimForest par)
    (hTconn : C.dualGraph.Connected Tstar)
    (hhinged : ∀ k ∈ Tstar, Hinged φ (C.faceFinset pts (C.face1 k)) (C.faceFinset pts (C.face2 k)))
    (hcompl : ∀ k : C.EdgeIdx,
      k ∉ Tstar ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1)
    (hdual : ∀ (u : Fin C.n), C.nRim ≤ u.val → ∀ (k₀ : C.EdgeIdx),
      (C.intEdges[k₀] = (u, par u) ∨ C.intEdges[k₀] = (par u, u)) →
      ∀ (P : List C.EdgeIdx), C.dualGraph.IsTrail Tstar (C.face1 k₀) (C.face2 k₀) P →
      ∀ k ∈ Tstar,
        (k ∈ P ↔
          (FinGraph.IsAncestor C.rimVerts par u C.intEdges[k].1 ↔
            ¬ FinGraph.IsAncestor C.rimVerts par u C.intEdges[k].2)))
    (par0 : Fin C.n → Fin C.n) (hrim0 : C.IsRimForest par0)
    (U0 : C.FaceIdx → Fin C.n → E2) (hU0 : IsRefUnfolding C FD pts par0 U0)
    (x p : Fin C.n) (hx : C.nRim ≤ x.val) (hpx : par x = p)
    (f_anchor : C.FaceIdx) (hf_anc : FD.dirEdgeFace p x = some f_anchor)
    (hanchor : ∀ v : Fin C.n, memFace v C.faces[f_anchor] → φ (C.faceFinset pts f_anchor) (pts v) = U0 f_anchor v)
    (barS : Finset (Fin C.n))
    (hbarS_int : ∀ z ∈ barS, C.nRim ≤ z.val)
    (hbarS_sub : ∀ z : Fin C.n, FinGraph.IsAncestor C.rimVerts par x z → z ∈ barS)
    (q0 : Fin C.n → E2) (δ0 : Fin C.n → ℝ) (dq : Fin C.n → Fin C.n → ℝ)
    (hδ0 : ∀ (v : Fin C.n), C.nRim ≤ v.val → ∀ (fi : C.FaceIdx), memFace v C.faces[fi] →
      ‖U0 fi v - q0 v‖ ≤ δ0 v)
    (hδ0_nn : ∀ v : Fin C.n, 0 ≤ δ0 v)
    (hdq : ∀ u w : Fin C.n, ‖q0 u - q0 w‖ ≤ dq u w)
    (Ω_loc Θ_S e_edge e_d0 e_jump : ℝ)
    (b_edge d_jump : Fin C.n → ℝ)
    (hΩ_ge : ∑ w ∈ Finset.univ.filter (fun w : Fin C.n => C.nRim ≤ w.val),
      ((Finset.univ.filter (fun k : C.EdgeIdx =>
        (C.intEdges[k].1 ∈ barS ∨ C.intEdges[k].2 ∈ barS) ∧
        ¬ (C.intEdges[k] = (x, p) ∨ C.intEdges[k] = (p, x)) ∧
        isCutEdgeOnPath C par0 w k)).card : ℝ) * vertexDefect FD.cwFan pts w ≤ Ω_loc)
    (hΩ_pi : Ω_loc ≤ Real.pi)
    (hΘ_ge : ∑ w ∈ barS.erase x, vertexDefect FD.cwFan pts w ≤ Θ_S)
    (hΘ_nn : 0 ≤ Θ_S) (hΘ_half : 2 * Θ_S < 1)
    (hb_edge_nn : ∀ w ∈ barS.erase x, 0 ≤ b_edge w)
    (hb_edge : ∀ w ∈ barS.erase x, ∀ q ∈ barS, primalAdj C.intEdges w q →
      2 * Real.sin (Ω_loc / 2) * dist (pts w) (pts q) ≤ b_edge w)
    (he_edge_ge : ∑ w ∈ barS.erase x, b_edge w ≤ e_edge)
    (he_d0_ge : ∑ u ∈ barS, 2 * δ0 u ≤ e_d0)
    (hd_jump_nn : ∀ w ∈ barS.erase x, 0 ≤ d_jump w)
    (hd_jump : ∀ w ∈ barS.erase x, ∀ u ∈ barS, dq w u + δ0 w + δ0 u ≤ d_jump w)
    (he_jump_ge : ∑ w ∈ barS.erase x, vertexDefect FD.cwFan pts w * d_jump w ≤ e_jump) :
    ∀ z : Fin C.n, FinGraph.IsAncestor C.rimVerts par x z → z ≠ x →
      ‖uPreOf C FD pts φ par z - q0 z‖ ≤ (e_edge + e_d0 + e_jump) / (1 - 2 * Θ_S) + δ0 z := by
  classical
  have hFDspec := checkCapFanData_spec hFD
  let S_no_x : Finset (Fin C.n) := Finset.univ.filter (fun z : Fin C.n => FinGraph.IsAncestor C.rimVerts par x z ∧ z ≠ x)
  have hS_sub : S_no_x ⊆ barS.erase x := by
    intro z hz
    rcases (Finset.mem_filter.mp hz).2 with ⟨hanc, hne⟩
    exact Finset.mem_erase.mpr ⟨hne, hbarS_sub z hanc⟩
  -- Pick canonical `entryIdx v` for every interior `v` (and `f_anchor` for `x`)
  let entryIdx : Fin C.n → C.FaceIdx := fun v =>
    if hv : C.nRim ≤ v.val then
      (entryFaceIdx_spec C FD hFD pts φ hpos_all par hrim hv).choose
    else f_anchor
  have hentry_spec : ∀ v : Fin C.n, C.nRim ≤ v.val →
      FD.dirEdgeFace (par v) v = some (entryIdx v) ∧
      C.faceFinset pts (entryIdx v) = entryFaceOf C FD pts par v ∧
      memFace v C.faces[entryIdx v] ∧ memFace (par v) C.faces[entryIdx v] := by
    intro v hv
    have h := (entryFaceIdx_spec C FD hFD pts φ hpos_all par hrim hv).choose_spec
    simp only [entryIdx, hv, ↓reduceDIte]
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hentry_x : entryIdx x = f_anchor := by
    have h1 := (hentry_spec x hx).1
    rw [hpx] at h1
    exact Option.some.inj (h1.symm.trans hf_anc)
  let u : Fin C.n → E2 := fun v => uPreOf C FD pts φ par v
  let u0 : Fin C.n → E2 := fun v => U0 (entryIdx v) v
  have hu_x_eq : u x = u0 x := by
    dsimp only [u, u0, uPreOf]
    rw [← (hentry_spec x hx).2.1, hentry_x]
    exact hanchor x (hentry_x ▸ (hentry_spec x hx).2.2.1)
  have hδ0_u0 : ∀ z ∈ S_no_x, ‖u0 z - q0 z‖ ≤ δ0 z := by
    intro z hz
    have hanc := (Finset.mem_filter.mp hz).2.1
    have hz_int := isAncestor_int_of_int hrim hx hanc
    exact hδ0 z hz_int (entryIdx z) (hentry_spec z hz_int).2.2.1
  -- Apply `right_bank_drift_bound` on `S_no_x`!
  suffices hstep : ∀ z ∈ S_no_x, ∃ w ∈ S_no_x,
      ‖u z - u0 z‖ ≤ (e_edge + e_d0 + e_jump) + (2 * Θ_S) * ‖u w - u0 w‖ by
    have hrb := right_bank_drift_bound S_no_x u u0 q0 δ0 (e_edge + e_d0 + e_jump) Θ_S hΘ_nn hΘ_half hδ0_u0 hstep
    intro z hanc hne
    exact hrb z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hanc, hne⟩)
  intro z hz
  have hne_S : S_no_x.Nonempty := ⟨z, hz⟩
  obtain ⟨w_max, hw_max_mem, hw_max_ge⟩ := Finset.exists_max_image S_no_x (fun w => ‖u w - u0 w‖) hne_S
  refine ⟨w_max, hw_max_mem, ?_⟩
  set Mmax := ‖u w_max - u0 w_max‖
  have hMmax_nn : 0 ≤ Mmax := norm_nonneg _
  have hle_Mmax : ∀ w : Fin C.n, FinGraph.IsAncestor C.rimVerts par x w → ‖u w - u0 w‖ ≤ Mmax := by
    intro w hw
    by_cases hwx : w = x
    · subst hwx; rw [hu_x_eq, sub_self, norm_zero]; exact hMmax_nn
    · exact hw_max_ge w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw, hwx⟩)
  -- Local holonomy predicate `E_loc`: endpoint in `barS` and edge `≠ (x, p)`
  let E_loc : C.EdgeIdx → Prop := fun k =>
    (C.intEdges[k].1 ∈ barS ∨ C.intEdges[k].2 ∈ barS) ∧
    ¬ (C.intEdges[k] = (x, p) ∨ C.intEdges[k] = (p, x))
  -- Single parent-child step bound for any `a ∈ S_x \ {x}` with `b = par a ∈ S_x`:
  have hchild_step : ∀ (a : Fin C.n), FinGraph.IsAncestor C.rimVerts par x a → a ≠ x →
      let b := par a
      ∃ B : List (Fin C.n), B.Nodup ∧
        (∀ w ∈ B, FinGraph.IsAncestor C.rimVerts par b w ∧ w ≠ b ∧ ¬ FinGraph.IsAncestor C.rimVerts par a w) ∧
        ‖(u a - u0 a) - (u b - u0 b)‖ ≤
          b_edge a + 2 * δ0 b +
          (B.map fun w => vertexDefect FD.cwFan pts w * (d_jump w + 2 * Mmax)).sum := by
    intro a ha_anc ha_ne b
    have ha_int : C.nRim ≤ a.val := isAncestor_int_of_int hrim hx ha_anc
    have ha_barS : a ∈ barS.erase x := Finset.mem_erase.mpr ⟨ha_ne, hbarS_sub a ha_anc⟩
    have hb_anc : FinGraph.IsAncestor C.rimVerts par x b := by
      rcases Relation.ReflTransGen.cases_head ha_anc with rfl | ⟨c, ⟨_, rfl⟩, hcx⟩
      · exact absurd rfl ha_ne
      · exact hcx
    have hb_int : C.nRim ≤ b.val := isAncestor_int_of_int hrim hx hb_anc
    have hb_barS : b ∈ barS := hbarS_sub b hb_anc
    -- 1. Edge-vector drift inside `entryIdx a` via `exists_rightBank_trail` + `local_holonomy_bound`!
    obtain ⟨f_anc', hf_anc', P, hP⟩ := exists_rightBank_trail C FD hFD par Tstar hrim hTconn hcompl hdual hx
      a ha_int ha_anc (entryIdx a) (hentry_spec a ha_int).2.2.1
    have hf_anc_eq : f_anc' = f_anchor := by
      rw [hpx] at hf_anc'; exact Option.some.inj (hf_anc'.symm.trans hf_anc)
    subst f_anc'
    have hP_loc : C.dualGraph.IsTrail (Tstar.filter E_loc) f_anchor (entryIdx a) P := by
      refine ⟨hP.1.mem_iff_subset ?_, hP.2⟩
      intro k hkP
      have hkE := Finset.mem_filter.mp (hP.1.mem_edges hkP)
      refine Finset.mem_filter.mpr ⟨hkE.1, ?_, ?_⟩
      · rcases hkE.2 with h1 | h2
        · exact Or.inl (hbarS_sub _ h1)
        · exact Or.inr (hbarS_sub _ h2)
      · rintro (he | he)
        · have : k ∉ Tstar := (hcompl k).mpr (by rw [he]; exact Or.inl hpx)
          exact this hkE.1
        · have : k ∉ Tstar := (hcompl k).mpr (by rw [he]; exact Or.inr hpx)
          exact this hkE.1
    obtain ⟨D, ω, hDa, hωa, hω_le⟩ := local_holonomy_bound C FD hFD pts hpts hface_inj hdist_pos hheight_face
      hK_nonneg φ hdev hno Tstar hhinged par0 hrim0 U0 hU0 f_anchor hanchor E_loc (entryIdx a) P hP_loc
    have hω_le_Ω : |ω| ≤ Ω_loc := le_trans hω_le (by
      refine le_trans (le_of_eq ?_) hΩ_ge
      apply Finset.sum_congr rfl; intro w _
      congr 1; congr 1; congr 1; apply Finset.ext; intro k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, E_loc, and_assoc])
    have hedge_drift : ‖(φ (C.faceFinset pts (entryIdx a)) (pts a) - φ (C.faceFinset pts (entryIdx a)) (pts b)) -
        (U0 (entryIdx a) a - U0 (entryIdx a) b)‖ ≤ b_edge a := by
      have ha_m := (hentry_spec a ha_int).2.2.1
      have hb_m := (hentry_spec a ha_int).2.2.2
      have hdist_u0 : ‖U0 (entryIdx a) a - U0 (entryIdx a) b‖ ≤ dist (pts a) (pts b) := by
        rw [← dist_eq_norm, hU0.isom (entryIdx a) a b ha_m hb_m]
      have hed := edge_vector_drift_le (hDa b hb_m) (hDa a ha_m) hωa hω_le_Ω hΩ_pi hdist_u0
      exact le_trans hed (hb_edge a ha_barS b hb_barS (hrim.2.1 a ha_int))
    -- 2. Reference-unfolding jump at `b`: `‖U0 (entryIdx a) b - U0 (entryIdx b) b‖ ≤ 2 * δ0 b`!
    have hu0_jump : ‖U0 (entryIdx a) b - U0 (entryIdx b) b‖ ≤ 2 * δ0 b := by
      have h1 := hδ0 b hb_int (entryIdx a) (hentry_spec a ha_int).2.2.2
      have h2 := hδ0 b hb_int (entryIdx b) (hentry_spec b hb_int).2.2.1
      have hsplit : U0 (entryIdx a) b - U0 (entryIdx b) b =
          (U0 (entryIdx a) b - q0 b) - (U0 (entryIdx b) b - q0 b) := by abel
      rw [hsplit]
      exact le_trans (norm_sub_le _ _) (by linarith)
    -- 3. Cut-subtree jump at `b` from `entryFaceOf b` to `entryFaceOf a` via Part 2 of `cap_cut_rotation_product_and_prefixes`!
    have hb_spec := hFDspec.1 b hb_int
    have hpb_mem : par b ∈ FD.cwFan b := (hb_spec.2.2.1 (par b)).mpr (hrim.2.1 b hb_int)
    have ha_fan_b : a ∈ FD.cwFan b := (hb_spec.2.2.1 a).mpr (by
      have h := hrim.2.1 a ha_int; rcases h with h1 | h2; exact Or.inr h1; exact Or.inl h2)
    have ha_ne_pb : a ≠ par b := by
      intro heq
      have h1 := forestDepth_par hrim ha_int
      have h2 := forestDepth_par hrim hb_int
      have h3 : forestDepth C par hrim (par b) = forestDepth C par hrim a := congrArg (forestDepth C par hrim) heq.symm
      dsimp only [b] at h2 h3; omega
    have ha_rot_b : a ∈ rotateAfter (FD.cwFan b) (par b) :=
      (mem_rotateAfter_iff hb_spec.2.1 hpb_mem).mpr ⟨ha_fan_b, ha_ne_pb⟩
    obtain ⟨pre, rest, hsplit⟩ := List.append_of_mem ha_rot_b
    have hpos_b := (entryFaceIdx_spec C FD hFD pts φ hpos_all par hrim hb_int).choose_spec.2.2.2.2
    have hpref_b := (cap_cut_rotation_product_and_prefixes C FD hFD pts hface_inj hdist_pos hheight_fan
      φ hdev hno par Tstar hrim hhinged hcompl C.n b hb_int (by omega) hpos_b).2 pre rest a hsplit
    -- Identify `f_cur` at spoke `a` of `b` with `entryFaceOf a` (`C.faceFinset pts (entryIdx a)`)!
    have hf_cur_eq : CutTree.face3 pts (pre.getLast?.getD (par b)) b a = C.faceFinset pts (entryIdx a) := by
      have hpairs := mem_cyclicPairs_of_split hpb_mem hsplit
      obtain ⟨fi_c, hdef_c, hcyc_c⟩ := hb_spec.2.2.2.1 (pre.getLast?.getD (par b), a) hpairs.1
      obtain ⟨fi_n, hdef_n, hcyc_n⟩ := hb_spec.2.2.2.1 (a, rest.head?.getD (par b)) hpairs.2
      have hsp_fan : pre.getLast?.getD (par b) ∈ FD.cwFan b :=
        (mem_of_mem_cyclicPairs (FD.cwFan b) _ _ hpairs.1).1
      have hsp_ne_a : pre.getLast?.getD (par b) ≠ a := by
        intro heq; exact not_self_mem_cyclicPairs (FD.cwFan b) (by have := hb_spec.1; omega) hb_spec.2.1 a (heq ▸ hpairs.1)
      have hfi_ne : fi_c ≠ fi_n := by
        intro heq
        have hinj := (List.nodup_map_iff_inj_on hb_spec.2.1).mp hb_spec.2.2.2.2
        exact hsp_ne_a (hinj _ hsp_fan a ha_fan_b (hdef_c.trans (heq ▸ hdef_n.symm)))
      have hadj_ba : primalAdj C.intEdges b a := (hb_spec.2.2.1 a).mp ha_fan_b
      obtain ⟨k, hk_end⟩ : ∃ k : C.EdgeIdx, C.intEdges[k] = (b, a) ∨ C.intEdges[k] = (a, b) := by
        rcases hadj_ba with h | h
        · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h; exact ⟨⟨k, hk⟩, Or.inl heq⟩
        · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h; exact ⟨⟨k, hk⟩, Or.inr heq⟩
      obtain ⟨g1, g2, hg1, hg2, hg12⟩ := hFDspec.2 k
      have hdef_ba : FD.dirEdgeFace b a = some (entryIdx a) := (hentry_spec a ha_int).1
      have hfi_c_12 : fi_c = C.face1 k ∨ fi_c = C.face2 k := by
        rw [← C.edgeInFace_iff_eq_face1_or_face2 k fi_c]
        rcases hk_end with he | he <;> rw [he]
        · exact ⟨memFace_of_isCyclicTriple hcyc_c (Or.inr (Or.inl rfl)),
                 memFace_of_isCyclicTriple hcyc_c (Or.inr (Or.inr rfl))⟩
        · exact ⟨memFace_of_isCyclicTriple hcyc_c (Or.inr (Or.inr rfl)),
                 memFace_of_isCyclicTriple hcyc_c (Or.inr (Or.inl rfl))⟩
      have hfi_eq : fi_c = entryIdx a := by
        rcases hk_end with he | he <;> rw [he] at hg1 hg2
        · have h1 : g1 = entryIdx a := Option.some.inj (hg1.symm.trans hdef_ba)
          have h2 : g2 = fi_n := Option.some.inj (hg2.symm.trans hdef_n)
          rcases hg12 with ⟨hg1f, hg2f⟩ | ⟨hg1f, hg2f⟩ <;>
            (rw [h1] at hg1f; rw [h2] at hg2f) <;>
            rcases hfi_c_12 with h | h
          · exact h.trans hg1f.symm
          · exact absurd (h.trans hg2f.symm) hfi_ne
          · exact absurd (h.trans hg2f.symm) hfi_ne
          · exact h.trans hg1f.symm
        · have h1 : g1 = fi_n := Option.some.inj (hg1.symm.trans hdef_n)
          have h2 : g2 = entryIdx a := Option.some.inj (hg2.symm.trans hdef_ba)
          rcases hg12 with ⟨hg1f, hg2f⟩ | ⟨hg1f, hg2f⟩ <;>
            (rw [h1] at hg1f; rw [h2] at hg2f) <;>
            rcases hfi_c_12 with h | h
          · exact absurd (h.trans hg1f.symm) hfi_ne
          · exact h.trans hg2f.symm
          · exact h.trans hg2f.symm
          · exact absurd (h.trans hg1f.symm) hfi_ne
      rw [← hfi_eq]
      exact (face3_eq_of_isCyclicTriple pts hcyc_c).symm
    let B := cutVertsSpokesFuel C FD par C.n b pre
    have hrot_nd : (rotateAfter (FD.cwFan b) (par b)).Nodup := (rotateAfter_nodup hb_spec.2.1 hpb_mem).1
    have hpre_nd : pre.Nodup := by
      rw [hsplit] at hrot_nd; exact (List.nodup_append.mp hrot_nd).1
    have ha_not_pre : a ∉ pre := by
      rw [hsplit] at hrot_nd
      exact fun hm => (List.nodup_append.mp hrot_nd).2.2 a hm a (List.mem_cons_self ..) rfl
    have hB_spec := cutVertsSpokesFuel_spec C FD hFD par hrim (fuel := C.n) hb_int (by omega) hpre_nd
    have hB_props : ∀ w ∈ B, FinGraph.IsAncestor C.rimVerts par b w ∧ w ≠ b ∧ ¬ FinGraph.IsAncestor C.rimVerts par a w := by
      intro w hw
      obtain ⟨c, hc_pre, hc_int, hpc, hanc_cw⟩ := (hB_spec.2 w).mp hw
      have hbw : FinGraph.IsAncestor C.rimVerts par b w ∧ w ≠ b :=
        (isAncestor_iff_child hrim).mpr ⟨c, hc_int, hpc, hanc_cw⟩
      refine ⟨hbw.1, hbw.2, fun hanc_aw => ?_⟩
      have hca := isAncestor_children_unique hrim hc_int hpc hanc_cw ha_int rfl hanc_aw
      exact ha_not_pre (hca ▸ hc_pre)
    have hjump_b : ‖φ (C.faceFinset pts (entryIdx a)) (pts b) - u b‖ ≤
        (B.map fun w => vertexDefect FD.cwFan pts w * (d_jump w + 2 * Mmax)).sum := by
      have heq_b : φ (C.faceFinset pts (entryIdx a)) (pts b) =
          (prodRot (toRotList C FD pts φ par B)).apply (u b) := by
        rw [← hf_cur_eq]; exact hpref_b.2.1
      rw [heq_b]
      refine le_trans (prodRot_move_point_le_angle _ (u b)) ?_
      simp only [toRotList, List.map_map, Function.comp_def]
      have hlist_le : ∀ (L : List (Fin C.n)), (∀ w ∈ L, w ∈ B) →
          (L.map fun w => |vertexDefect FD.cwFan pts w| * ‖u w - u b‖).sum ≤
          (L.map fun w => vertexDefect FD.cwFan pts w * (d_jump w + 2 * Mmax)).sum := by
        intro L hL; induction L with
        | nil => simp
        | cons w tl ihL =>
          simp only [List.map_cons, List.sum_cons]
          have hwB := hL w (List.mem_cons_self ..)
          have hwb := hB_props w hwB
          have hwx_anc : FinGraph.IsAncestor C.rimVerts par x w := Relation.ReflTransGen.trans hwb.1 hb_anc
          have hw_int : C.nRim ≤ w.val := isAncestor_int_of_int hrim hx hwx_anc
          have hw_ne_x : w ≠ x := by
            intro heq; subst heq
            have hle1 := isAncestor_depth_le hrim hb_anc
            have hlt2 := isAncestor_strict_depth_lt hrim hwb.1 hwb.2.1
            omega
          have hw_barS : w ∈ barS.erase x := Finset.mem_erase.mpr ⟨hw_ne_x, hbarS_sub w hwx_anc⟩
          have hKw_nn : 0 ≤ vertexDefect FD.cwFan pts w := hK_nonneg w hw_int
          have hdist_w : ‖u w - u b‖ ≤ d_jump w + 2 * Mmax := by
            have htri : u w - u b = (u w - u0 w) + (u0 w - q0 w) + (q0 w - q0 b) + (q0 b - u0 b) + (u0 b - u b) := by abel
            have h1 : ‖u w - u0 w‖ ≤ Mmax := hle_Mmax w hwx_anc
            have h2 : ‖u0 w - q0 w‖ ≤ δ0 w := hδ0 w hw_int (entryIdx w) (hentry_spec w hw_int).2.2.1
            have h3 : ‖q0 w - q0 b‖ ≤ dq w b := hdq w b
            have h4 : ‖q0 b - u0 b‖ ≤ δ0 b := by rw [norm_sub_rev]; exact hδ0 b hb_int (entryIdx b) (hentry_spec b hb_int).2.2.1
            have h5 : ‖u0 b - u b‖ ≤ Mmax := by rw [norm_sub_rev]; exact hle_Mmax b hb_anc
            have h6 : dq w b + δ0 w + δ0 b ≤ d_jump w := hd_jump w hw_barS b hb_barS
            have hnorm_sum : ‖u w - u b‖ ≤ ‖u w - u0 w‖ + ‖u0 w - q0 w‖ + ‖q0 w - q0 b‖ + ‖q0 b - u0 b‖ + ‖u0 b - u b‖ := by
              rw [htri]
              calc ‖(u w - u0 w) + (u0 w - q0 w) + (q0 w - q0 b) + (q0 b - u0 b) + (u0 b - u b)‖
                  ≤ ‖(u w - u0 w) + (u0 w - q0 w) + (q0 w - q0 b) + (q0 b - u0 b)‖ + ‖u0 b - u b‖ := norm_add_le _ _
                _ ≤ ‖(u w - u0 w) + (u0 w - q0 w) + (q0 w - q0 b)‖ + ‖q0 b - u0 b‖ + ‖u0 b - u b‖ := by linarith [norm_add_le ((u w - u0 w) + (u0 w - q0 w) + (q0 w - q0 b)) (q0 b - u0 b)]
                _ ≤ ‖(u w - u0 w) + (u0 w - q0 w)‖ + ‖q0 w - q0 b‖ + ‖q0 b - u0 b‖ + ‖u0 b - u b‖ := by linarith [norm_add_le ((u w - u0 w) + (u0 w - q0 w)) (q0 w - q0 b)]
                _ ≤ ‖u w - u0 w‖ + ‖u0 w - q0 w‖ + ‖q0 w - q0 b‖ + ‖q0 b - u0 b‖ + ‖u0 b - u b‖ := by linarith [norm_add_le (u w - u0 w) (u0 w - q0 w)]
            linarith
          have hhd : |vertexDefect FD.cwFan pts w| * ‖u w - u b‖ ≤ vertexDefect FD.cwFan pts w * (d_jump w + 2 * Mmax) := by
            rw [abs_of_nonneg hKw_nn]
            exact mul_le_mul_of_nonneg_left hdist_w hKw_nn
          exact add_le_add hhd (ihL fun y hy => hL y (List.mem_cons_of_mem w hy))
      exact hlist_le B (fun _ h => h)
    -- Combine the 3 telescoping terms!
    refine ⟨B, hB_spec.1, hB_props, ?_⟩
    have htele : (u a - u0 a) - (u b - u0 b) =
        ((φ (C.faceFinset pts (entryIdx a)) (pts a) - φ (C.faceFinset pts (entryIdx a)) (pts b)) -
          (U0 (entryIdx a) a - U0 (entryIdx a) b)) +
        (φ (C.faceFinset pts (entryIdx a)) (pts b) - u b) -
        (U0 (entryIdx a) b - U0 (entryIdx b) b) := by
      have hua : u a = φ (C.faceFinset pts (entryIdx a)) (pts a) := by
        dsimp only [u, uPreOf]; rw [(hentry_spec a ha_int).2.1]
      dsimp only [u0]; rw [hua]; abel
    rw [htele]
    have htri1 := norm_sub_le
      (((φ (C.faceFinset pts (entryIdx a)) (pts a) - φ (C.faceFinset pts (entryIdx a)) (pts b)) -
          (U0 (entryIdx a) a - U0 (entryIdx a) b)) +
        (φ (C.faceFinset pts (entryIdx a)) (pts b) - u b))
      (U0 (entryIdx a) b - U0 (entryIdx b) b)
    have htri2 := norm_add_le
      ((φ (C.faceFinset pts (entryIdx a)) (pts a) - φ (C.faceFinset pts (entryIdx a)) (pts b)) -
          (U0 (entryIdx a) a - U0 (entryIdx a) b))
      (φ (C.faceFinset pts (entryIdx a)) (pts b) - u b)
    linarith
  -- Now induct along `IsAncestor C.rimVerts par x z` accumulating disjoint sets `(A_vs, P_vs, J_vs)`!
  have hpath_bound : ∀ y : Fin C.n, FinGraph.IsAncestor C.rimVerts par x y →
      ∃ (A_vs P_vs J_vs : Finset (Fin C.n)),
        A_vs ⊆ barS.erase x ∧ P_vs ⊆ barS ∧ J_vs ⊆ barS.erase x ∧
        (∀ a ∈ A_vs, forestDepth C par hrim a ≤ forestDepth C par hrim y) ∧
        (∀ b ∈ P_vs, forestDepth C par hrim b < forestDepth C par hrim y) ∧
        (∀ w ∈ J_vs, ¬ FinGraph.IsAncestor C.rimVerts par y w) ∧
        ‖u y - u0 y‖ ≤
          (∑ a ∈ A_vs, b_edge a) + (∑ b ∈ P_vs, 2 * δ0 b) +
          (∑ w ∈ J_vs, vertexDefect FD.cwFan pts w * (d_jump w + 2 * Mmax)) := by
    intro y hy
    induction hy using Relation.ReflTransGen.head_induction_on with
    | refl =>
      refine ⟨∅, ∅, ∅, Finset.empty_subset _, Finset.empty_subset _, Finset.empty_subset _,
        by simp, by simp, by simp, ?_⟩
      rw [hu_x_eq, sub_self, norm_zero]; simp
    | @head a b hstep hbx_anc ih =>
      rcases hstep with ⟨haR, rfl⟩
      have ha_anc : FinGraph.IsAncestor C.rimVerts par x a :=
        Relation.ReflTransGen.head ⟨haR, rfl⟩ hbx_anc
      have ha_int : C.nRim ≤ a.val := by rw [C.mem_rimVerts] at haR; omega
      have ha_ne_x : a ≠ x := by
        intro heq; subst heq
        have hle := isAncestor_depth_le hrim hbx_anc
        have hd := forestDepth_par hrim ha_int; omega
      obtain ⟨A_vs, P_vs, J_vs, hA_sub, hP_sub, hJ_sub, hA_d, hP_d, hJ_na, hnorm_b⟩ := ih
      obtain ⟨B, hB_nd, hB_props, hstep_norm⟩ := hchild_step a ha_anc ha_ne_x
      have hd_a := forestDepth_par hrim ha_int
      have ha_not_A : a ∉ A_vs := fun hm => by have := hA_d a hm; omega
      have hpa_not_P : par a ∉ P_vs := fun hm => by have := hP_d (par a) hm; omega
      have hJ_disj : Disjoint J_vs B.toFinset := by
        rw [Finset.disjoint_left]
        intro w hwJ hwB
        have hbw := (hB_props w (List.mem_toFinset.mp hwB)).1
        exact hJ_na w hwJ hbw
      have hB_sub : B.toFinset ⊆ barS.erase x := by
        intro w hw
        have hwb := hB_props w (List.mem_toFinset.mp hw)
        have hwx := Relation.ReflTransGen.trans hwb.1 hbx_anc
        have hw_ne_x : w ≠ x := by
          intro heq; subst heq
          have h1 := isAncestor_depth_le hrim hbx_anc
          have h2 := isAncestor_strict_depth_lt hrim hwb.1 hwb.2.1; omega
        exact Finset.mem_erase.mpr ⟨hw_ne_x, hbarS_sub w hwx⟩
      refine ⟨insert a A_vs, insert (par a) P_vs, J_vs ∪ B.toFinset,
        Finset.insert_subset (Finset.mem_erase.mpr ⟨ha_ne_x, hbarS_sub a ha_anc⟩) hA_sub,
        Finset.insert_subset (hbarS_sub (par a) hbx_anc) hP_sub,
        Finset.union_subset hJ_sub hB_sub, ?_, ?_, ?_, ?_⟩
      · intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact le_rfl
        · have := hA_d v hv'; omega
      · intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv'
        · omega
        · have := hP_d v hv'; omega
      · intro w hw hanc_aw
        rcases Finset.mem_union.mp hw with hwJ | hwB
        · exact hJ_na w hwJ (Relation.ReflTransGen.tail hanc_aw ⟨haR, rfl⟩)
        · exact (hB_props w (List.mem_toFinset.mp hwB)).2.2 hanc_aw
      · rw [Finset.sum_insert ha_not_A, Finset.sum_insert hpa_not_P, Finset.sum_union hJ_disj]
        have hB_sum : (B.map fun w => vertexDefect FD.cwFan pts w * (d_jump w + 2 * Mmax)).sum =
            ∑ w ∈ B.toFinset, vertexDefect FD.cwFan pts w * (d_jump w + 2 * Mmax) :=
          (List.sum_toFinset _ hB_nd).symm
        have htri := norm_add_le ((u a - u0 a) - (u (par a) - u0 (par a))) (u (par a) - u0 (par a))
        simp only [sub_add_cancel] at htri
        linarith
  obtain ⟨A_vs, P_vs, J_vs, hA_sub, hP_sub, hJ_sub, _, _, _, hnorm_z⟩ :=
    hpath_bound z (Finset.mem_filter.mp hz).2.1
  have h1 : ∑ a ∈ A_vs, b_edge a ≤ e_edge :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun a ha _ => hb_edge_nn a ha) he_edge_ge
  have h2 : ∑ b ∈ P_vs, 2 * δ0 b ≤ e_d0 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun b _ _ => by linarith [hδ0_nn b]) he_d0_ge
  have h3 : ∑ w ∈ J_vs, vertexDefect FD.cwFan pts w * (d_jump w + 2 * Mmax) ≤ e_jump + (2 * Θ_S) * Mmax := by
    have hnn_J : ∀ w ∈ barS.erase x, 0 ≤ vertexDefect FD.cwFan pts w * (d_jump w + 2 * Mmax) := by
      intro w hw
      have hw_int : C.nRim ≤ w.val := hbarS_int w (Finset.mem_of_mem_erase hw)
      exact mul_nonneg (hK_nonneg w hw_int) (by linarith [hd_jump_nn w hw])
    calc ∑ w ∈ J_vs, vertexDefect FD.cwFan pts w * (d_jump w + 2 * Mmax)
        ≤ ∑ w ∈ barS.erase x, vertexDefect FD.cwFan pts w * (d_jump w + 2 * Mmax) :=
          Finset.sum_le_sum_of_subset_of_nonneg hJ_sub (fun w hw _ => hnn_J w hw)
      _ = (∑ w ∈ barS.erase x, vertexDefect FD.cwFan pts w * d_jump w) +
          (2 * (∑ w ∈ barS.erase x, vertexDefect FD.cwFan pts w)) * Mmax := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]; ring
      _ ≤ e_jump + (2 * Θ_S) * Mmax := by
          have hmul : (2 * ∑ w ∈ barS.erase x, vertexDefect FD.cwFan pts w) * Mmax ≤ (2 * Θ_S) * Mmax :=
            mul_le_mul_of_nonneg_right (by linarith) hMmax_nn
          linarith
  linarith

/-! ## 4. Global `U₀` Fixed-Point Vertex-Drift Bound (`global_fp_vertex_drift_le`) -/

set_option maxHeartbeats 400000 in
/-- **Global `U₀` Fixed-Point Vertex-Drift Bound (`global_fp_vertex_drift_le`)**:
Given a reference unfolding `U0` anchored at `f_anchor` (incident to `x`), global holonomy bound
`sum_d0_K ≤ π`, and for each interior vertex `z` a chosen interior path `path z` from `x` to `z`
with strict contraction witness `M_cand : Fin C.n → ℝ` satisfying `rhs z < M_cand z` for every
interior `z`, we have `‖uPreOf z - q0 z‖ ≤ M_cand z + δ0 z` for EVERY interior `z`! -/
theorem global_fp_vertex_drift_le
    (C : CapComplex) (FD : CapFanData C) (hFD : checkCapFanData C FD = true)
    (pts : Fin C.n → E3) (hpts : Function.Injective pts) (hface_inj : Function.Injective (C.faceFinset pts))
    (hdist_pos : ∀ k : C.EdgeIdx, 0 < dist (pts C.intEdges[k].1) (pts C.intEdges[k].2))
    (hheight_face : ∀ fi : C.FaceIdx,
      0 < triHeight3D (pts C.faces[fi].1) (pts C.faces[fi].2.1) (pts C.faces[fi].2.2) ∧
      0 < triHeight3D (pts C.faces[fi].2.1) (pts C.faces[fi].2.2) (pts C.faces[fi].1) ∧
      0 < triHeight3D (pts C.faces[fi].2.2) (pts C.faces[fi].1) (pts C.faces[fi].2.1))
    (hheight_fan : ∀ (v : Fin C.n), C.nRim ≤ v.val → ∀ ab ∈ cyclicPairs (FD.cwFan v),
      0 < triHeight3D (pts ab.1) (pts v) (pts ab.2))
    (hK_nonneg : ∀ w : Fin C.n, C.nRim ≤ w.val → 0 ≤ vertexDefect FD.cwFan pts w)
    (φ : Finset E3 → E3 → E2) (hdev : IsDevelopment (C.faceFinsets pts) φ)
    (hno : ¬ Overlaps (C.faceFinsets pts) φ)
    (hpos_all : ∀ fi : C.FaceIdx,
      0 < det2 (φ (C.faceFinset pts fi) (pts C.faces[fi].1))
               (φ (C.faceFinset pts fi) (pts C.faces[fi].2.1))
               (φ (C.faceFinset pts fi) (pts C.faces[fi].2.2)))
    (par : Fin C.n → Fin C.n) (Tstar : Finset C.EdgeIdx)
    (hrim : C.IsRimForest par)
    (hTconn : C.dualGraph.Connected Tstar)
    (hhinged : ∀ k ∈ Tstar, Hinged φ (C.faceFinset pts (C.face1 k)) (C.faceFinset pts (C.face2 k)))
    (hcompl : ∀ k : C.EdgeIdx,
      k ∉ Tstar ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1)
    (par0 : Fin C.n → Fin C.n) (hrim0 : C.IsRimForest par0)
    (U0 : C.FaceIdx → Fin C.n → E2) (hU0 : IsRefUnfolding C FD pts par0 U0)
    (x : Fin C.n) (hx : C.nRim ≤ x.val)
    (f_anchor : C.FaceIdx) (hf_anc_x : memFace x C.faces[f_anchor])
    (hanchor : ∀ v : Fin C.n, memFace v C.faces[f_anchor] → φ (C.faceFinset pts f_anchor) (pts v) = U0 f_anchor v)
    (q0 : Fin C.n → E2) (δ0 : Fin C.n → ℝ) (dq : Fin C.n → Fin C.n → ℝ)
    (hδ0 : ∀ (v : Fin C.n), C.nRim ≤ v.val → ∀ (fi : C.FaceIdx), memFace v C.faces[fi] →
      ‖U0 fi v - q0 v‖ ≤ δ0 v)
    (hδ0_nn : ∀ v : Fin C.n, 0 ≤ δ0 v)
    (hdq : ∀ u w : Fin C.n, ‖q0 u - q0 w‖ ≤ dq u w)
    (sum_d0_K Θ_cap : ℝ)
    (hΩ_ge : ∑ w ∈ Finset.univ.filter (fun w : Fin C.n => C.nRim ≤ w.val),
      ((Finset.univ.filter (fun k : C.EdgeIdx => isCutEdgeOnPath C par0 w k)).card : ℝ) *
        vertexDefect FD.cwFan pts w ≤ sum_d0_K)
    (hΩ_pi : sum_d0_K ≤ Real.pi)
    (hΘ_cap : Θ_cap = ∑ w ∈ Finset.univ.filter (fun w : Fin C.n => C.nRim ≤ w.val), vertexDefect FD.cwFan pts w)
    (J_q : Fin C.n → ℝ)
    (hJq_ge : ∀ u : Fin C.n, C.nRim ≤ u.val →
      ∑ w ∈ (Finset.univ.filter (fun w : Fin C.n => C.nRim ≤ w.val)).erase u,
        vertexDefect FD.cwFan pts w * (dq w u + δ0 w + δ0 u) ≤ J_q u)
    (hJq_nn : ∀ u : Fin C.n, C.nRim ≤ u.val → 0 ≤ J_q u)
    -- For each interior vertex `z`, a path of interior vertices `path z` ending at `z` and starting at `x`:
    (path : Fin C.n → List (Fin C.n))
    (hpath_int : ∀ z : Fin C.n, C.nRim ≤ z.val → ∀ u ∈ path z, C.nRim ≤ u.val)
    (hpath_start : ∀ z : Fin C.n, C.nRim ≤ z.val → (path z).head? = some x)
    (hpath_end : ∀ z : Fin C.n, C.nRim ≤ z.val → (path z).getLast? = some z)
    (hpath_adj : ∀ z : Fin C.n, C.nRim ≤ z.val →
      ∀ i (hi : i + 1 < (path z).length),
        primalAdj C.intEdges (path z)[i] (path z)[i + 1])
    (M_cand : Fin C.n → ℝ) (hM_pos : ∀ z : Fin C.n, C.nRim ≤ z.val → 0 < M_cand z)
    (hM_ineq : ∀ z : Fin C.n, C.nRim ≤ z.val →
      let p := path z
      let on_anc : Bool := match p with
        | _ :: v1 :: _ => decide (memFace v1 C.faces[f_anchor])
        | _ => false
      let jvs : List (Fin C.n) := match p with
        | [] => [x]
        | [_] => [x]
        | _ :: tl => if on_anc then tl else p
      let edge_sum : ℝ := ((List.range (p.length - 1)).map fun i =>
        if i == 0 && on_anc then 0
        else 2 * Real.sin (sum_d0_K / 2) * dist (pts (p.getD i x)) (pts (p.getD (i + 1) x))).sum
      let jump_const : ℝ := (jvs.map fun u => J_q u + 2 * δ0 u).sum
      let jump_lin : ℝ := (jvs.map fun u =>
        (Θ_cap - vertexDefect FD.cwFan pts u) * M_cand u +
        ∑ w ∈ (Finset.univ.filter (fun w : Fin C.n => C.nRim ≤ w.val)).erase u,
          vertexDefect FD.cwFan pts w * M_cand w).sum
      edge_sum + jump_const + jump_lin < M_cand z) :
    ∀ z : Fin C.n, C.nRim ≤ z.val →
      ‖uPreOf C FD pts φ par z - q0 z‖ ≤ M_cand z + δ0 z := by
  classical
  have hFDspec := checkCapFanData_spec hFD
  let IntV := {z : Fin C.n // C.nRim ≤ z.val}
  let intFin : Finset (Fin C.n) := Finset.univ.filter (fun w : Fin C.n => C.nRim ≤ w.val)
  -- Define `v_true z := max_{f ∋ z} ‖φ f (pts z) - U0 f z‖`
  have hhas_face : ∀ z : IntV, (Finset.univ.filter fun fi : C.FaceIdx => memFace z.1 C.faces[fi]).Nonempty := by
    intro z
    obtain ⟨fi, _, _, hmem, _, _⟩ := entryFaceIdx_spec C FD hFD pts φ hpos_all par hrim z.2
    exact ⟨fi, Finset.mem_filter.mpr ⟨Finset.mem_univ fi, hmem⟩⟩
  let v_true : IntV → ℝ := fun z =>
    (Finset.univ.filter fun fi : C.FaceIdx => memFace z.1 C.faces[fi]).sup' (hhas_face z)
      (fun fi => ‖φ (C.faceFinset pts fi) (pts z.1) - U0 fi z.1‖)
  have hv_ge : ∀ (z : IntV) (fi : C.FaceIdx), memFace z.1 C.faces[fi] →
      ‖φ (C.faceFinset pts fi) (pts z.1) - U0 fi z.1‖ ≤ v_true z := by
    intro z fi hfi
    exact Finset.le_sup' (f := fun fi => ‖φ (C.faceFinset pts fi) (pts z.1) - U0 fi z.1‖)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ fi, hfi⟩)
  -- Helper: face-to-face jump bound at any interior vertex `u`!
  let jumpLinOf : (IntV → ℝ) → Fin C.n → ℝ := fun vec u =>
    (Θ_cap - vertexDefect FD.cwFan pts u) * (if hu : C.nRim ≤ u.val then vec ⟨u, hu⟩ else 0) +
    ∑ w : IntV, if w.1 = u then 0 else vertexDefect FD.cwFan pts w.1 * vec w
  have hjump_face : ∀ (u : IntV) (f₁ f₂ : C.FaceIdx),
      memFace u.1 C.faces[f₁] → memFace u.1 C.faces[f₂] →
      ‖φ (C.faceFinset pts f₂) (pts u.1) - U0 f₂ u.1‖ ≤
        ‖φ (C.faceFinset pts f₁) (pts u.1) - U0 f₁ u.1‖ + (J_q u.1 + 2 * δ0 u.1) + jumpLinOf v_true u.1 := by
    intro u f₁ f₂ hf₁ hf₂
    have hpos_u := (entryFaceIdx_spec C FD hFD pts φ hpos_all par hrim u.2).choose_spec.2.2.2.2
    obtain ⟨L, hL_nd, hL_sub, hL_rot⟩ := cap_two_faces_jump_rot C FD hFD pts hface_inj hdist_pos hheight_fan
      φ hdev hno par Tstar hrim hhinged hcompl u.2 hpos_u hf₁ hf₂
    have hφ_jump : ‖φ (C.faceFinset pts f₂) (pts u.1) - φ (C.faceFinset pts f₁) (pts u.1)‖ ≤
        (L.map fun w => vertexDefect FD.cwFan pts w *
          (dq w u.1 + δ0 w + δ0 u.1 + v_true u + (if hw : C.nRim ≤ w.val then v_true ⟨w, hw⟩ else 0))).sum := by
      have hrot_bound : ‖φ (C.faceFinset pts f₂) (pts u.1) - φ (C.faceFinset pts f₁) (pts u.1)‖ ≤
          ((toRotList C FD pts φ par L).map fun uk => |uk.2| * ‖uk.1 - φ (C.faceFinset pts f₁) (pts u.1)‖).sum := by
        rcases hL_rot with h | h <;> rw [h]
        · exact prodRot_move_point_le_angle _ _
        · exact prodRot_inv_move_point_le_angle _ _
      refine le_trans hrot_bound ?_
      simp only [toRotList, List.map_map, Function.comp_def]
      have hlist_le : ∀ M : List (Fin C.n), (∀ w ∈ M, w ∈ L) →
          (M.map fun w => |vertexDefect FD.cwFan pts w| * ‖uPreOf C FD pts φ par w - φ (C.faceFinset pts f₁) (pts u.1)‖).sum ≤
          (M.map fun w => vertexDefect FD.cwFan pts w *
            (dq w u.1 + δ0 w + δ0 u.1 + v_true u + (if hw : C.nRim ≤ w.val then v_true ⟨w, hw⟩ else 0))).sum := by
        intro M hM; induction M with
        | nil => simp
        | cons w tl ihM =>
          simp only [List.map_cons, List.sum_cons]
          have hwL := hM w (List.mem_cons_self ..)
          have hw_int : C.nRim ≤ w.val := isAncestor_int_of_int hrim u.2 (hL_sub w hwL).1
          have hKw_nn : 0 ≤ vertexDefect FD.cwFan pts w := hK_nonneg w hw_int
          obtain ⟨fw, _, hfw_eq, hfw_mem, _, _⟩ := entryFaceIdx_spec C FD hFD pts φ hpos_all par hrim hw_int
          have hdist_w : ‖uPreOf C FD pts φ par w - φ (C.faceFinset pts f₁) (pts u.1)‖ ≤
              dq w u.1 + δ0 w + δ0 u.1 + v_true u + v_true ⟨w, hw_int⟩ := by
            have h1 : ‖uPreOf C FD pts φ par w - U0 fw w‖ ≤ v_true ⟨w, hw_int⟩ := by
              dsimp only [uPreOf]; rw [← hfw_eq]; exact hv_ge ⟨w, hw_int⟩ fw hfw_mem
            have h2 : ‖U0 fw w - q0 w‖ ≤ δ0 w := hδ0 w hw_int fw hfw_mem
            have h3 : ‖q0 w - q0 u.1‖ ≤ dq w u.1 := hdq w u.1
            have h4 : ‖q0 u.1 - U0 f₁ u.1‖ ≤ δ0 u.1 := by rw [norm_sub_rev]; exact hδ0 u.1 u.2 f₁ hf₁
            have h5 : ‖U0 f₁ u.1 - φ (C.faceFinset pts f₁) (pts u.1)‖ ≤ v_true u := by
              rw [norm_sub_rev]; exact hv_ge u f₁ hf₁
            have htri : uPreOf C FD pts φ par w - φ (C.faceFinset pts f₁) (pts u.1) =
                (uPreOf C FD pts φ par w - U0 fw w) + (U0 fw w - q0 w) + (q0 w - q0 u.1) +
                (q0 u.1 - U0 f₁ u.1) + (U0 f₁ u.1 - φ (C.faceFinset pts f₁) (pts u.1)) := by abel
            have hns : ‖uPreOf C FD pts φ par w - φ (C.faceFinset pts f₁) (pts u.1)‖ ≤
                ‖uPreOf C FD pts φ par w - U0 fw w‖ + ‖U0 fw w - q0 w‖ + ‖q0 w - q0 u.1‖ +
                ‖q0 u.1 - U0 f₁ u.1‖ + ‖U0 f₁ u.1 - φ (C.faceFinset pts f₁) (pts u.1)‖ := by
              rw [htri]
              calc _ ≤ ‖(uPreOf C FD pts φ par w - U0 fw w) + (U0 fw w - q0 w) + (q0 w - q0 u.1) + (q0 u.1 - U0 f₁ u.1)‖ +
                      ‖U0 f₁ u.1 - φ (C.faceFinset pts f₁) (pts u.1)‖ := norm_add_le _ _
                _ ≤ ‖(uPreOf C FD pts φ par w - U0 fw w) + (U0 fw w - q0 w) + (q0 w - q0 u.1)‖ + ‖q0 u.1 - U0 f₁ u.1‖ +
                      ‖U0 f₁ u.1 - φ (C.faceFinset pts f₁) (pts u.1)‖ := by linarith [norm_add_le ((uPreOf C FD pts φ par w - U0 fw w) + (U0 fw w - q0 w) + (q0 w - q0 u.1)) (q0 u.1 - U0 f₁ u.1)]
                _ ≤ ‖(uPreOf C FD pts φ par w - U0 fw w) + (U0 fw w - q0 w)‖ + ‖q0 w - q0 u.1‖ + ‖q0 u.1 - U0 f₁ u.1‖ +
                      ‖U0 f₁ u.1 - φ (C.faceFinset pts f₁) (pts u.1)‖ := by linarith [norm_add_le ((uPreOf C FD pts φ par w - U0 fw w) + (U0 fw w - q0 w)) (q0 w - q0 u.1)]
                _ ≤ _ := by linarith [norm_add_le (uPreOf C FD pts φ par w - U0 fw w) (U0 fw w - q0 w)]
            linarith
          simp only [hw_int, ↓reduceDIte]
          have hhd : |vertexDefect FD.cwFan pts w| * ‖uPreOf C FD pts φ par w - φ (C.faceFinset pts f₁) (pts u.1)‖ ≤
              vertexDefect FD.cwFan pts w * (dq w u.1 + δ0 w + δ0 u.1 + v_true u + v_true ⟨w, hw_int⟩) := by
            rw [abs_of_nonneg hKw_nn]
            exact mul_le_mul_of_nonneg_left hdist_w hKw_nn
          exact add_le_add hhd (ihM fun y hy => hM y (List.mem_cons_of_mem w hy))
      exact hlist_le L (fun _ h => h)
    -- Bound the sum over `L.toFinset ⊆ intFin.erase u.1`!
    have hL_sub_fin : L.toFinset ⊆ intFin.erase u.1 := by
      intro w hw
      have hwL := List.mem_toFinset.mp hw
      exact Finset.mem_erase.mpr ⟨(hL_sub w hwL).2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, isAncestor_int_of_int hrim u.2 (hL_sub w hwL).1⟩⟩
    have hv_nn : ∀ w : IntV, 0 ≤ v_true w := fun w => by
      obtain ⟨fi, hfi⟩ := hhas_face w
      exact le_trans (norm_nonneg _) (hv_ge w fi (Finset.mem_filter.mp hfi).2)
    have hsum_L : (L.map fun w => vertexDefect FD.cwFan pts w *
        (dq w u.1 + δ0 w + δ0 u.1 + v_true u + (if hw : C.nRim ≤ w.val then v_true ⟨w, hw⟩ else 0))).sum ≤
        J_q u.1 + jumpLinOf v_true u.1 := by
      rw [← List.sum_toFinset _ hL_nd]
      have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg hL_sub_fin (f := fun w => vertexDefect FD.cwFan pts w *
          (dq w u.1 + δ0 w + δ0 u.1 + v_true u + (if hw : C.nRim ≤ w.val then v_true ⟨w, hw⟩ else 0))) (by
        intro w hw _
        have hw_int : C.nRim ≤ w.val := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2
        have hdq_nn : 0 ≤ dq w u.1 := le_trans (norm_nonneg _) (hdq w u.1)
        simp only [hw_int, ↓reduceDIte]
        exact mul_nonneg (hK_nonneg w hw_int) (by linarith [hδ0_nn w, hδ0_nn u.1, hv_nn u, hv_nn ⟨w, hw_int⟩]))
      refine le_trans hsub_le ?_
      have hsplit_sum : ∑ w ∈ intFin.erase u.1, vertexDefect FD.cwFan pts w *
          (dq w u.1 + δ0 w + δ0 u.1 + v_true u + (if hw : C.nRim ≤ w.val then v_true ⟨w, hw⟩ else 0)) =
          (∑ w ∈ intFin.erase u.1, vertexDefect FD.cwFan pts w * (dq w u.1 + δ0 w + δ0 u.1)) +
          (∑ w ∈ intFin.erase u.1, vertexDefect FD.cwFan pts w) * v_true u +
          (∑ w ∈ intFin.erase u.1, vertexDefect FD.cwFan pts w * (if hw : C.nRim ≤ w.val then v_true ⟨w, hw⟩ else 0)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [hsplit_sum]
      have hΘ_erase : ∑ w ∈ intFin.erase u.1, vertexDefect FD.cwFan pts w = Θ_cap - vertexDefect FD.cwFan pts u.1 := by
        have hu_in : u.1 ∈ intFin := Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, u.2⟩
        rw [hΘ_cap, ← Finset.add_sum_erase intFin _ hu_in]; ring
      have hsum_subtype : ∑ w ∈ intFin.erase u.1, vertexDefect FD.cwFan pts w *
            (if hw : C.nRim ≤ w.val then v_true ⟨w, hw⟩ else 0) =
          ∑ w : IntV, if w.1 = u.1 then 0 else vertexDefect FD.cwFan pts w.1 * v_true w := by
        have hflip : ∀ w : IntV, (if w.1 = u.1 then (0 : ℝ) else vertexDefect FD.cwFan pts w.1 * v_true w) =
            (if w.1 ≠ u.1 then vertexDefect FD.cwFan pts w.1 * v_true w else 0) := fun w => by
          by_cases h : w.1 = u.1 <;> simp [h]
        simp_rw [hflip]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun w hw => ⟨w, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2⟩)
          (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hw).1⟩)
          (fun a _ b _ h => congrArg Subtype.val h)
          (fun b hb => ⟨b.1, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hb).2,
            Finset.mem_filter.mpr ⟨Finset.mem_univ b.1, b.2⟩⟩, rfl⟩)
          (fun w hw => by
            have hw_int : C.nRim ≤ w.val := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2
            simp [hw_int])
      dsimp only [jumpLinOf]; simp only [u.2, ↓reduceDIte]
      rw [hΘ_erase, hsum_subtype]
      linarith [hJq_ge u.1 u.2]
    have hu0_jump : ‖U0 f₂ u.1 - U0 f₁ u.1‖ ≤ 2 * δ0 u.1 := by
      have h1 := hδ0 u.1 u.2 f₂ hf₂
      have h2 := hδ0 u.1 u.2 f₁ hf₁
      have : U0 f₂ u.1 - U0 f₁ u.1 = (U0 f₂ u.1 - q0 u.1) - (U0 f₁ u.1 - q0 u.1) := by abel
      rw [this]; exact le_trans (norm_sub_le _ _) (by linarith)
    have htele : φ (C.faceFinset pts f₂) (pts u.1) - U0 f₂ u.1 =
        (φ (C.faceFinset pts f₁) (pts u.1) - U0 f₁ u.1) +
        (φ (C.faceFinset pts f₂) (pts u.1) - φ (C.faceFinset pts f₁) (pts u.1)) -
        (U0 f₂ u.1 - U0 f₁ u.1) := by abel
    rw [htele]
    have htri1 := norm_sub_le
      ((φ (C.faceFinset pts f₁) (pts u.1) - U0 f₁ u.1) +
        (φ (C.faceFinset pts f₂) (pts u.1) - φ (C.faceFinset pts f₁) (pts u.1)))
      (U0 f₂ u.1 - U0 f₁ u.1)
    have htri2 := norm_add_le
      (φ (C.faceFinset pts f₁) (pts u.1) - U0 f₁ u.1)
      (φ (C.faceFinset pts f₂) (pts u.1) - φ (C.faceFinset pts f₁) (pts u.1))
    linarith
  -- Helper: single edge-step bound across any adjacent interior vertices `(u, w)`!
  have hedge_step : ∀ (u w : Fin C.n), primalAdj C.intEdges u w →
      ∃ fi : C.FaceIdx, memFace u C.faces[fi] ∧ memFace w C.faces[fi] ∧
        ‖(φ (C.faceFinset pts fi) (pts w) - U0 fi w) - (φ (C.faceFinset pts fi) (pts u) - U0 fi u)‖ ≤
          2 * Real.sin (sum_d0_K / 2) * dist (pts u) (pts w) := by
    intro u w hadj
    obtain ⟨k, hk_end⟩ : ∃ k : C.EdgeIdx, C.intEdges[k] = (u, w) ∨ C.intEdges[k] = (w, u) := by
      rcases hadj with h | h
      · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h; exact ⟨⟨k, hk⟩, Or.inl heq⟩
      · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h; exact ⟨⟨k, hk⟩, Or.inr heq⟩
    let fi := C.face1 k
    have hmem_e := C.face1_mem k
    have hmu : memFace u C.faces[fi] := by
      rcases hk_end with he | he
      · have h1 : C.intEdges[k].1 = u := congrArg Prod.fst he
        rw [← h1]; exact hmem_e.1
      · have h2 : C.intEdges[k].2 = u := congrArg Prod.snd he
        rw [← h2]; exact hmem_e.2
    have hmw : memFace w C.faces[fi] := by
      rcases hk_end with he | he
      · have h2 : C.intEdges[k].2 = w := congrArg Prod.snd he
        rw [← h2]; exact hmem_e.2
      · have h1 : C.intEdges[k].1 = w := congrArg Prod.fst he
        rw [← h1]; exact hmem_e.1
    obtain ⟨P, hP⟩ := (C.dualGraph.reachable_iff_exists_trail Tstar f_anchor fi).mp (hTconn f_anchor fi)
    have hP_true : C.dualGraph.IsTrail (Tstar.filter fun _ => True) f_anchor fi P := by
      simpa using hP
    obtain ⟨D, ω, hDfi, hωfi, hω_le⟩ := local_holonomy_bound C FD hFD pts hpts hface_inj hdist_pos hheight_face
      hK_nonneg φ hdev hno Tstar hhinged par0 hrim0 U0 hU0 f_anchor hanchor (fun _ => True) fi P hP_true
    have hω_le_sum : |ω| ≤ sum_d0_K := le_trans hω_le (by simpa using hΩ_ge)
    have hdu0 : ‖U0 fi w - U0 fi u‖ ≤ dist (pts u) (pts w) := by
      rw [← dist_eq_norm, dist_comm, hU0.isom fi u w hmu hmw]
    have hed := edge_vector_drift_le (hDfi u hmu) (hDfi w hmw) hωfi hω_le_sum hΩ_pi hdu0
    refine ⟨fi, hmu, hmw, ?_⟩
    have hrew : (φ (C.faceFinset pts fi) (pts w) - U0 fi w) - (φ (C.faceFinset pts fi) (pts u) - U0 fi u) =
        (φ (C.faceFinset pts fi) (pts w) - φ (C.faceFinset pts fi) (pts u)) - (U0 fi w - U0 fi u) := by abel
    rwa [hrew]
  -- Define linear operator `A z + ∑ w, Cmat z w * vec w` matching `hM_ineq`, and apply `fixed_point_le_of_ineq`!
  let onAncFn : IntV → Bool := fun z =>
    match path z.1 with
    | _ :: v1 :: _ => decide (memFace v1 C.faces[f_anchor])
    | _ => false
  let jvsFn : IntV → List (Fin C.n) := fun z =>
    match path z.1 with
    | [] => [x]
    | [_] => [x]
    | _ :: tl => if onAncFn z then tl else path z.1
  let A_fn : IntV → ℝ := fun z =>
    let p := path z.1
    let edge_sum := ((List.range (p.length - 1)).map fun i =>
      if i == 0 && onAncFn z then 0
      else 2 * Real.sin (sum_d0_K / 2) * dist (pts (p.getD i x)) (pts (p.getD (i + 1) x))).sum
    let jump_const := ((jvsFn z).map fun u => J_q u + 2 * δ0 u).sum
    edge_sum + jump_const
  let C_mat : IntV → IntV → ℝ := fun z w =>
    ((jvsFn z).map fun u =>
      if w.1 = u then Θ_cap - vertexDefect FD.cwFan pts u else vertexDefect FD.cwFan pts w.1).sum
  have hlin_eq : ∀ (z : IntV) (vec : IntV → ℝ),
      (∀ u ∈ jvsFn z, C.nRim ≤ u.val) →
      ∑ w : IntV, C_mat z w * vec w = ((jvsFn z).map fun u => jumpLinOf vec u).sum := by
    intro z vec hjvs_int
    dsimp only [C_mat, jumpLinOf]
    have hcomm : ∀ L : List (Fin C.n), (∀ u ∈ L, C.nRim ≤ u.val) →
        ∑ w : IntV, (L.map fun u => if w.1 = u then Θ_cap - vertexDefect FD.cwFan pts u else vertexDefect FD.cwFan pts w.1).sum * vec w =
        (L.map fun u => (Θ_cap - vertexDefect FD.cwFan pts u) * (if hu : C.nRim ≤ u.val then vec ⟨u, hu⟩ else 0) +
          ∑ w : IntV, if w.1 = u then 0 else vertexDefect FD.cwFan pts w.1 * vec w).sum := by
      intro L hL; induction L with
      | nil => simp
      | cons u tl ihL =>
        simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
        rw [ihL (fun a ha => hL a (List.mem_cons_of_mem u ha))]
        congr 1
        have hu : C.nRim ≤ u.val := hL u (List.mem_cons_self ..)
        simp only [hu, ↓reduceDIte]
        have hsplit : ∑ w : IntV, (if w.1 = u then Θ_cap - vertexDefect FD.cwFan pts u else vertexDefect FD.cwFan pts w.1) * vec w =
            ∑ w : IntV, ((if w = ⟨u, hu⟩ then (Θ_cap - vertexDefect FD.cwFan pts u) * vec ⟨u, hu⟩ else 0) +
              (if w.1 = u then 0 else vertexDefect FD.cwFan pts w.1 * vec w)) := by
          apply Finset.sum_congr rfl; intro w _
          by_cases hwu : w.1 = u
          · have : w = ⟨u, hu⟩ := Subtype.ext hwu
            simp [this]
          · have : w ≠ ⟨u, hu⟩ := fun h => hwu (congrArg Subtype.val h)
            simp [hwu, this]
        rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
    exact hcomm (jvsFn z) hjvs_int
  have hjvs_int : ∀ z : IntV, ∀ u ∈ jvsFn z, C.nRim ≤ u.val := by
    intro z u hu
    dsimp only [jvsFn] at hu
    cases hp : path z.1 with
    | nil => rw [hp] at hu; simp at hu; subst hu; exact hx
    | cons hd tl =>
      cases tl with
      | nil => rw [hp] at hu; simp at hu; subst hu; exact hx
      | cons v1 tl2 =>
        rw [hp] at hu
        split_ifs at hu
        · exact hpath_int z.1 z.2 u (hp ▸ List.mem_cons_of_mem hd hu)
        · exact hpath_int z.1 z.2 u (hp ▸ hu)
  -- Prove `v_true z ≤ A_fn z + ∑ w, C_mat z w * v_true w` for every `z : IntV`!
  have hv_le : ∀ z : IntV, v_true z ≤ A_fn z + ∑ w : IntV, C_mat z w * v_true w := by
    intro z
    rw [hlin_eq z v_true (hjvs_int z)]
    apply Finset.sup'_le
    intro f_end hf_end_mem
    have hf_end : memFace z.1 C.faces[f_end] := (Finset.mem_filter.mp hf_end_mem).2
    -- Helper: walk from index `0` to index `k < (path z.1).length` along `path z.1`
    have hstart := hpath_start z.1 z.2
    have hend := hpath_end z.1 z.2
    have hadj_p := hpath_adj z.1 z.2
    have hint_p := hpath_int z.1 z.2
    cases hp : path z.1 with
    | nil => rw [hp] at hstart; cases hstart
    | cons v0 tl =>
      have hv0 : v0 = x := Option.some.inj (by simpa [hp] using hstart)
      subst v0
      cases tl with
      | nil =>
        have hzx : z.1 = x := (Option.some.inj (by simpa [hp] using hend)).symm
        have hzx' : z = ⟨x, hx⟩ := Subtype.ext hzx
        subst hzx'
        have hanc0 : ‖φ (C.faceFinset pts f_anchor) (pts x) - U0 f_anchor x‖ = 0 := by
          rw [hanchor x hf_anc_x, sub_self, norm_zero]
        have hj := hjump_face ⟨x, hx⟩ f_anchor f_end hf_anc_x hf_end
        dsimp only [A_fn, jvsFn, onAncFn]
        simp only [hp, List.length_singleton, Nat.sub_self, List.range_zero, List.map_nil, List.sum_nil,
          List.map_singleton, List.sum_singleton, zero_add]
        linarith
      | cons v1 tl2 =>
        -- Clean uniform induction `hwalk_all`: starting from `(u0, f0)`, jumping once at every vertex in `u0 :: L`!
        have hwalk_all : ∀ (L : List (Fin C.n)) (u0 : Fin C.n) (f0 : C.FaceIdx) (h0 : C.nRim ≤ u0.val),
            memFace u0 C.faces[f0] →
            (∀ u ∈ L, C.nRim ≤ u.val) →
            (∀ i (hi : i < L.length), primalAdj C.intEdges ((u0 :: L).getD i x) ((u0 :: L).getD (i + 1) x)) →
            ∀ f_fin : C.FaceIdx, memFace ((u0 :: L).getLast (List.cons_ne_nil _ _)) C.faces[f_fin] →
            ‖φ (C.faceFinset pts f_fin) (pts ((u0 :: L).getLast (List.cons_ne_nil _ _))) -
              U0 f_fin ((u0 :: L).getLast (List.cons_ne_nil _ _))‖ ≤
              ‖φ (C.faceFinset pts f0) (pts u0) - U0 f0 u0‖ +
              ((List.range L.length).map fun i =>
                2 * Real.sin (sum_d0_K / 2) * dist (pts ((u0 :: L).getD i x)) (pts ((u0 :: L).getD (i + 1) x))).sum +
              ((u0 :: L).map fun u => (J_q u + 2 * δ0 u) + jumpLinOf v_true u).sum := by
          intro L; induction L with
          | nil =>
            intro u0 f0 h0 hf0 _ _ f_fin hfin
            simp only [List.getLast_singleton, List.length_nil, List.range_zero, List.map_nil, List.sum_nil,
              add_zero, List.map_singleton, List.sum_singleton]
            linarith [hjump_face ⟨u0, h0⟩ f0 f_fin hf0 hfin]
          | cons w rest ihL =>
            intro u0 f0 h0 hf0 hL_int hL_adj f_fin hfin
            have hw_int : C.nRim ≤ w.val := hL_int w (List.mem_cons_self ..)
            have hadj0 : primalAdj C.intEdges u0 w := by simpa using hL_adj 0 (Nat.zero_lt_succ _)
            obtain ⟨f_st, hf_st_u0, hf_st_w, hstep_err⟩ := hedge_step u0 w hadj0
            have hj0 := hjump_face ⟨u0, h0⟩ f0 f_st hf0 hf_st_u0
            have herr_w : ‖φ (C.faceFinset pts f_st) (pts w) - U0 f_st w‖ ≤
                ‖φ (C.faceFinset pts f0) (pts u0) - U0 f0 u0‖ +
                2 * Real.sin (sum_d0_K / 2) * dist (pts u0) (pts w) +
                ((J_q u0 + 2 * δ0 u0) + jumpLinOf v_true u0) := by
              have htri : φ (C.faceFinset pts f_st) (pts w) - U0 f_st w =
                  ((φ (C.faceFinset pts f_st) (pts w) - U0 f_st w) - (φ (C.faceFinset pts f_st) (pts u0) - U0 f_st u0)) +
                  (φ (C.faceFinset pts f_st) (pts u0) - U0 f_st u0) := by abel
              have h1 := norm_add_le
                ((φ (C.faceFinset pts f_st) (pts w) - U0 f_st w) - (φ (C.faceFinset pts f_st) (pts u0) - U0 f_st u0))
                (φ (C.faceFinset pts f_st) (pts u0) - U0 f_st u0)
              rw [← htri] at h1
              linarith
            have hih := ihL w f_st hw_int hf_st_w
              (fun u hu => hL_int u (List.mem_cons_of_mem w hu))
              (fun i hi => by
                have h := hL_adj (i + 1) (Nat.succ_lt_succ hi)
                simpa using h)
              f_fin (by simpa [List.getLast_cons (List.cons_ne_nil w rest)] using hfin)
            have hrange : ((List.range (rest.length + 1)).map fun i =>
                2 * Real.sin (sum_d0_K / 2) * dist (pts ((u0 :: w :: rest).getD i x)) (pts ((u0 :: w :: rest).getD (i + 1) x))).sum =
                2 * Real.sin (sum_d0_K / 2) * dist (pts u0) (pts w) +
                ((List.range rest.length).map fun i =>
                  2 * Real.sin (sum_d0_K / 2) * dist (pts ((w :: rest).getD i x)) (pts ((w :: rest).getD (i + 1) x))).sum := by
              rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
              simp [Function.comp_def]
            simp only [List.getLast_cons (List.cons_ne_nil w rest), List.length_cons] at hih ⊢
            rw [hrange, List.map_cons, List.sum_cons]
            linarith
        have hv1_int : C.nRim ≤ v1.val := hint_p v1 (hp ▸ List.mem_cons_of_mem x (List.mem_cons_self ..))
        have htl2_int : ∀ u ∈ tl2, C.nRim ≤ u.val := fun u hu =>
          hint_p u (hp ▸ List.mem_cons_of_mem x (List.mem_cons_of_mem v1 hu))
        have hz_last : (x :: v1 :: tl2).getLast (List.cons_ne_nil _ _) = z.1 := by
          have h := hend; rw [hp, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at h
          exact Option.some.inj h
        have hz_last_tl : (v1 :: tl2).getLast (List.cons_ne_nil _ _) = z.1 := by
          simpa [List.getLast_cons (List.cons_ne_nil v1 tl2)] using hz_last
        have hadj_full : ∀ i (hi : i < (v1 :: tl2).length),
            primalAdj C.intEdges ((x :: v1 :: tl2).getD i x) ((x :: v1 :: tl2).getD (i + 1) x) := by
          intro i hi
          have hi1 : i < (path z.1).length := by rw [hp]; simp at hi ⊢; omega
          have hi2 : i + 1 < (path z.1).length := by rw [hp]; simp at hi ⊢; omega
          have h := hadj_p i hi2
          have h1 : (x :: v1 :: tl2).getD i x = (path z.1)[i]'hi1 := by
            rw [← hp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]; rfl
          have h2 : (x :: v1 :: tl2).getD (i + 1) x = (path z.1)[i + 1]'hi2 := by
            rw [← hp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]; rfl
          rw [h1, h2]; exact h
        have hsum_split : ∀ L : List (Fin C.n),
            (L.map fun u => (J_q u + 2 * δ0 u) + jumpLinOf v_true u).sum =
            (L.map fun u => J_q u + 2 * δ0 u).sum + (L.map fun u => jumpLinOf v_true u).sum := by
          intro L; induction L with
          | nil => simp
          | cons a t iht => simp only [List.map_cons, List.sum_cons]; linarith
        by_cases hon : memFace v1 C.faces[f_anchor]
        · have hres := hwalk_all tl2 v1 f_anchor hv1_int hon htl2_int
            (fun i hi => by simpa using hadj_full (i + 1) (Nat.succ_lt_succ hi))
            f_end (hz_last_tl.symm ▸ hf_end)
          rw [hz_last_tl, hanchor v1 hon, sub_self, norm_zero, zero_add, hsum_split] at hres
          dsimp only [A_fn, jvsFn, onAncFn]
          simp only [hp, hon, decide_true, ↓reduceIte, List.length_cons, Nat.add_sub_cancel]
          have hrange_on : ((List.range (tl2.length + 1)).map fun i =>
              if (i == 0 && true) = true then (0 : ℝ)
              else 2 * Real.sin (sum_d0_K / 2) * dist (pts ((x :: v1 :: tl2).getD i x)) (pts ((x :: v1 :: tl2).getD (i + 1) x))).sum =
              ((List.range tl2.length).map fun i =>
                2 * Real.sin (sum_d0_K / 2) * dist (pts ((v1 :: tl2).getD i x)) (pts ((v1 :: tl2).getD (i + 1) x))).sum := by
            rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
            simp [Function.comp_def]
          rw [hrange_on]; linarith
        · have hres := hwalk_all (v1 :: tl2) x f_anchor hx hf_anc_x
            (fun u hu => hint_p u (hp ▸ List.mem_cons_of_mem x hu)) hadj_full
            f_end (hz_last.symm ▸ hf_end)
          rw [hz_last, hanchor x hf_anc_x, sub_self, norm_zero, zero_add, hsum_split] at hres
          simp only [List.length_cons] at hres
          dsimp only [A_fn, jvsFn, onAncFn]
          simp only [hp, hon, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_false,
            List.length_cons, Nat.add_sub_cancel]
          linarith
  -- Apply `fixed_point_le_of_ineq` to `v_true` and `M_cand`!
  have hC_nn : ∀ z w : IntV, 0 ≤ C_mat z w := by
    intro z w
    dsimp only [C_mat]
    apply List.sum_nonneg
    intro r hr
    rcases List.mem_map.mp hr with ⟨u, hu, rfl⟩
    split_ifs with hwu
    · have hu_in : u ∈ intFin := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hjvs_int z u hu⟩
      rw [hΘ_cap, ← Finset.add_sum_erase intFin _ hu_in, add_sub_cancel_left]
      exact Finset.sum_nonneg fun y hy => hK_nonneg y (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).2
    · exact hK_nonneg w.1 w.2
  have hA_nn : ∀ z : IntV, 0 ≤ A_fn z := by
    intro z
    dsimp only [A_fn]
    have h1 : 0 ≤ ((List.range ((path z.1).length - 1)).map fun i =>
        if i == 0 && onAncFn z then 0
        else 2 * Real.sin (sum_d0_K / 2) * dist (pts ((path z.1).getD i x)) (pts ((path z.1).getD (i + 1) x))).sum := by
      apply List.sum_nonneg; intro r hr
      rcases List.mem_map.mp hr with ⟨i, _, rfl⟩
      split_ifs
      · exact le_rfl
      · have hsum_nn : 0 ≤ sum_d0_K := le_trans (Finset.sum_nonneg fun w hw =>
          mul_nonneg (Nat.cast_nonneg _) (hK_nonneg w (Finset.mem_filter.mp hw).2)) hΩ_ge
        have hsin_nn : 0 ≤ Real.sin (sum_d0_K / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        exact mul_nonneg (by positivity) dist_nonneg
    have h2 : 0 ≤ ((jvsFn z).map fun u => J_q u + 2 * δ0 u).sum := by
      apply List.sum_nonneg; intro r hr
      rcases List.mem_map.mp hr with ⟨u, hu, rfl⟩
      linarith [hJq_nn u (hjvs_int z u hu), hδ0_nn u]
    linarith
  have hM_lt : ∀ z : IntV, A_fn z + ∑ w : IntV, C_mat z w * M_cand w.1 < M_cand z.1 := by
    intro z
    rw [hlin_eq z (fun w => M_cand w.1) (hjvs_int z)]
    have hi := hM_ineq z.1 z.2
    dsimp only [A_fn, jvsFn, onAncFn, jumpLinOf] at hi ⊢
    -- Match the subtype sum with `intFin.erase u`!
    have heq_map : ∀ L : List (Fin C.n), (∀ u ∈ L, C.nRim ≤ u.val) →
        (L.map fun u => (Θ_cap - vertexDefect FD.cwFan pts u) * (if hu : C.nRim ≤ u.val then M_cand u else 0) +
          ∑ w : IntV, if w.1 = u then 0 else vertexDefect FD.cwFan pts w.1 * M_cand w.1) =
        (L.map fun u => (Θ_cap - vertexDefect FD.cwFan pts u) * M_cand u +
          ∑ w ∈ intFin.erase u, vertexDefect FD.cwFan pts w * M_cand w) := by
      intro L hL; apply List.map_congr_left; intro u hu
      have hu_int := hL u hu
      simp only [hu_int, ↓reduceDIte]
      congr 1
      have hflip : ∀ w : IntV, (if w.1 = u then (0 : ℝ) else vertexDefect FD.cwFan pts w.1 * M_cand w.1) =
          (if w.1 ≠ u then vertexDefect FD.cwFan pts w.1 * M_cand w.1 else 0) := fun w => by
        by_cases h : w.1 = u <;> simp [h]
      simp_rw [hflip]
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun w hw => ⟨w, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2⟩)
        (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hw).1⟩)
        (fun a _ b _ h => congrArg Subtype.val h)
        (fun b hb => ⟨b.1, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hb).2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ b.1, b.2⟩⟩, rfl⟩)
        (fun _ _ => rfl)
    have hmap := heq_map (jvsFn z) (hjvs_int z)
    dsimp only [jvsFn, onAncFn] at hmap
    rw [hmap]
    exact hi
  have hfp := fixed_point_le_of_ineq v_true (fun z => M_cand z.1) A_fn C_mat
    (fun z => hM_pos z.1 z.2) hA_nn hC_nn hv_le hM_lt
  intro z hz
  obtain ⟨fz, _, hfz_eq, hfz_mem, _, _⟩ := entryFaceIdx_spec C FD hFD pts φ hpos_all par hrim hz
  have h1 : ‖uPreOf C FD pts φ par z - U0 fz z‖ ≤ M_cand z := by
    dsimp only [uPreOf]; rw [← hfz_eq]
    exact le_trans (hv_ge ⟨z, hz⟩ fz hfz_mem) (hfp ⟨z, hz⟩)
  have h2 : ‖U0 fz z - q0 z‖ ≤ δ0 z := hδ0 z hz fz hfz_mem
  have htri : uPreOf C FD pts φ par z - q0 z = (uPreOf C FD pts φ par z - U0 fz z) + (U0 fz z - q0 z) := by abel
  rw [htri]; linarith [norm_add_le (uPreOf C FD pts φ par z - U0 fz z) (U0 fz z - q0 z)]

/-! ## 5. Exact Fan-Fixed-Point Cancellation (Claims A–D, `fan_fp_tighten_le`) -/

/-- **Exact Fan-Fixed-Point Cancellation (Claims A–D, `fan_fp_tighten_le`)**:
Given `barS_no_x` containing `S_x \ {x}`, initial valid bounds `M_init z` on non-tightened vertices,
and tightened strict contraction witnesses `M_try z` on a subset `T ⊆ barS_no_x ∩ rotateAfter (cwFan x) p`
where `q0 z` equals the exact CW `fanWalkRay` position of `z` around `x`:
if for every `z ∈ T`,
`(1 + th_o z) * K_z * M_try z + (2 + th_o z) * ∑_{w ∈ barS_no_x \ {z}} K_w * (dq w z + M_try w) < M_try z`,
then `∀ z ∈ S_x \ {x}, ‖uPreOf z - q0 z‖ ≤ M_try z`! -/
theorem fan_fp_tighten_le
    (C : CapComplex) (FD : CapFanData C) (hFD : checkCapFanData C FD = true)
    (pts : Fin C.n → E3) (hface_inj : Function.Injective (C.faceFinset pts))
    (hdist_pos : ∀ k : C.EdgeIdx, 0 < dist (pts C.intEdges[k].1) (pts C.intEdges[k].2))
    (hheight_fan : ∀ (v : Fin C.n), C.nRim ≤ v.val → ∀ ab ∈ cyclicPairs (FD.cwFan v),
      0 < triHeight3D (pts ab.1) (pts v) (pts ab.2))
    (hK_nonneg : ∀ w : Fin C.n, C.nRim ≤ w.val → 0 ≤ vertexDefect FD.cwFan pts w)
    (φ : Finset E3 → E3 → E2) (hdev : IsDevelopment (C.faceFinsets pts) φ)
    (hno : ¬ Overlaps (C.faceFinsets pts) φ)
    (hpos_all : ∀ fi : C.FaceIdx,
      0 < det2 (φ (C.faceFinset pts fi) (pts C.faces[fi].1))
               (φ (C.faceFinset pts fi) (pts C.faces[fi].2.1))
               (φ (C.faceFinset pts fi) (pts C.faces[fi].2.2)))
    (par : Fin C.n → Fin C.n) (Tstar : Finset C.EdgeIdx)
    (hrim : C.IsRimForest par)
    (hhinged : ∀ k ∈ Tstar, Hinged φ (C.faceFinset pts (C.face1 k)) (C.faceFinset pts (C.face2 k)))
    (hcompl : ∀ k : C.EdgeIdx,
      k ∉ Tstar ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1)
    (x p : Fin C.n) (hx : C.nRim ≤ x.val) (hpx : par x = p)
    (barS_no_x : Finset (Fin C.n))
    (hbarS_int : ∀ z ∈ barS_no_x, C.nRim ≤ z.val)
    (hbarS_sub : ∀ z : Fin C.n, FinGraph.IsAncestor C.rimVerts par x z → z ≠ x → z ∈ barS_no_x)
    (q0 : Fin C.n → E2) (dq : Fin C.n → Fin C.n → ℝ)
    (hdq : ∀ u w : Fin C.n, ‖q0 u - q0 w‖ ≤ dq u w)
    (T : Finset (Fin C.n)) (hT_sub : T ⊆ barS_no_x)
    (hT_fan : ∀ z ∈ T, ∃ pre rest,
      rotateAfter (FD.cwFan x) p = pre ++ z :: rest ∧
      q0 z = (fanWalkRay (pts x) (uPreOf C FD pts φ par x) (pts p)
        (φ (entryFaceOf C FD pts par x) (pts p)) (pre.map pts ++ [pts z])).2)
    (M_try : Fin C.n → ℝ) (hM_pos : ∀ z ∈ barS_no_x, 0 < M_try z)
    (hM_nonT : ∀ z ∈ barS_no_x, z ∉ T → FinGraph.IsAncestor C.rimVerts par x z → z ≠ x →
      ‖uPreOf C FD pts φ par z - q0 z‖ ≤ M_try z)
    (th_o : Fin C.n → ℝ)
    (hth_o_ge : ∀ z ∈ T, ∑ w ∈ barS_no_x.erase z, vertexDefect FD.cwFan pts w ≤ th_o z)
    (hth_o_nn : ∀ z ∈ T, 0 ≤ th_o z)
    (hT_ineq : ∀ z ∈ T,
      (1 + th_o z) * vertexDefect FD.cwFan pts z * M_try z +
      (2 + th_o z) * (∑ w ∈ barS_no_x.erase z, vertexDefect FD.cwFan pts w * (dq w z + M_try w)) < M_try z) :
    ∀ z : Fin C.n, FinGraph.IsAncestor C.rimVerts par x z → z ≠ x →
      ‖uPreOf C FD pts φ par z - q0 z‖ ≤ M_try z := by
  classical
  have hFDspec := checkCapFanData_spec hFD
  let Tv := {z : Fin C.n // z ∈ T}
  let v_T : Tv → ℝ := fun z =>
    if FinGraph.IsAncestor C.rimVerts par x z.1 ∧ z.1 ≠ x then
      ‖uPreOf C FD pts φ par z.1 - q0 z.1‖
    else 0
  have hv_all_le : ∀ w ∈ barS_no_x, FinGraph.IsAncestor C.rimVerts par x w → w ≠ x →
      ‖uPreOf C FD pts φ par w - q0 w‖ ≤ if hw : w ∈ T then v_T ⟨w, hw⟩ else M_try w := by
    intro w hw hanc hne
    split_ifs with hwT
    · dsimp only [v_T]; simp [hanc, hne]
    · exact hM_nonT w hw hwT hanc hne
  -- Key Claims A–D inequality for each `z ∈ T` with `z ∈ S_x \ {x}`:
  have hclaim_AD : ∀ z : Tv,
      v_T z ≤
        (2 + th_o z.1) * (∑ w ∈ barS_no_x.erase z.1, vertexDefect FD.cwFan pts w *
          (dq w z.1 + if w ∈ T then 0 else M_try w)) +
        ∑ w : Tv, (if w = z then (1 + th_o z.1) * vertexDefect FD.cwFan pts z.1
          else (2 + th_o z.1) * vertexDefect FD.cwFan pts w.1) * v_T w := by
    intro z
    by_cases hanc_z : FinGraph.IsAncestor C.rimVerts par x z.1 ∧ z.1 ≠ x
    · have hz_int : C.nRim ≤ z.1.val := hbarS_int z.1 (hT_sub z.2)
      obtain ⟨pre, rest, hsplit, hq0_z⟩ := hT_fan z.1 z.2
      have hpos_x := (entryFaceIdx_spec C FD hFD pts φ hpos_all par hrim hx).choose_spec.2.2.2.2
      have hpref_x := (cap_cut_rotation_product_and_prefixes C FD hFD pts hface_inj hdist_pos hheight_fan
        φ hdev hno par Tstar hrim hhinged hcompl C.n x hx (by omega) hpos_x).2 pre rest z.1 (hpx.symm ▸ hsplit)
      -- Face `f_z` at spoke `z` around `x`
      have hx_spec := hFDspec.1 x hx
      have hp_mem_x : p ∈ FD.cwFan x := (hx_spec.2.2.1 p).mpr (hpx ▸ hrim.2.1 x hx)
      have hpair_z := (mem_cyclicPairs_of_split hp_mem_x hsplit).1
      obtain ⟨fi_z, _, hcyc_z⟩ := hx_spec.2.2.2.1 (pre.getLast?.getD p, z.1) hpair_z
      have hfz_eq : CutTree.face3 pts (pre.getLast?.getD p) x z.1 = C.faceFinset pts fi_z :=
        (face3_eq_of_isCyclicTriple pts hcyc_z).symm
      have hfz_mem_z : memFace z.1 C.faces[fi_z] := memFace_of_isCyclicTriple hcyc_z (Or.inr (Or.inr rfl))
      -- Bound `‖φ fi_z (pts z) - q0 z‖` from `hpref_x`!
      let B_z := cutVertsSpokesFuel C FD par C.n x pre
      have hrot_nd : (rotateAfter (FD.cwFan x) p).Nodup := (rotateAfter_nodup hx_spec.2.1 hp_mem_x).1
      have hpre_nd : pre.Nodup := by rw [hsplit] at hrot_nd; exact (List.nodup_append.mp hrot_nd).1
      have hBz_spec := cutVertsSpokesFuel_spec C FD hFD par hrim (fuel := C.n) hx (by omega) hpre_nd
      have hBz_sub : B_z.toFinset ⊆ barS_no_x := by
        intro w hw
        obtain ⟨c, _, hc_int, hpc, hanc_cw⟩ := (hBz_spec.2 w).mp (List.mem_toFinset.mp hw)
        have hwx := (isAncestor_iff_child hrim).mpr ⟨c, hc_int, hpc, hanc_cw⟩
        exact hbarS_sub w hwx.1 hwx.2
      -- Define `s_o_true := ∑ w ∈ barS_no_x.erase z.1, K_w * (dq w z + bound w)`
      let bound : Fin C.n → ℝ := fun w => if hw : w ∈ T then v_T ⟨w, hw⟩ else M_try w
      have hbound_nn : ∀ w ∈ barS_no_x, 0 ≤ bound w := by
        intro w hw; dsimp only [bound]
        split_ifs with hwT
        · dsimp only [v_T]; split_ifs; exact norm_nonneg _; exact le_rfl
        · exact (hM_pos w hw).le
      let s_o_true : ℝ := ∑ w ∈ barS_no_x.erase z.1, vertexDefect FD.cwFan pts w * (dq w z.1 + bound w)
      have hso_nn : 0 ≤ s_o_true := Finset.sum_nonneg fun w hw =>
        mul_nonneg (hK_nonneg w (hbarS_int w (Finset.mem_of_mem_erase hw)))
          (add_nonneg (le_trans (norm_nonneg _) (hdq w z.1)) (hbound_nn w (Finset.mem_of_mem_erase hw)))
      have hclaim_A : ‖φ (C.faceFinset pts fi_z) (pts z.1) - q0 z.1‖ ≤
          vertexDefect FD.cwFan pts z.1 * v_T z + s_o_true := by
        have hfz_rot : φ (C.faceFinset pts fi_z) (pts z.1) =
            (prodRot (toRotList C FD pts φ par B_z)).apply (q0 z.1) := by
          rw [← hfz_eq, hq0_z]
          have h := hpref_x.2.2
          rw [hpx] at h
          exact h
        rw [hfz_rot]
        refine le_trans (prodRot_move_point_le_angle _ (q0 z.1)) ?_
        simp only [toRotList, List.map_map, Function.comp_def]
        rw [← List.sum_toFinset _ hBz_spec.1]
        have hterm_le : ∀ w ∈ B_z.toFinset,
            |vertexDefect FD.cwFan pts w| * ‖uPreOf C FD pts φ par w - q0 z.1‖ ≤
              if w = z.1 then vertexDefect FD.cwFan pts z.1 * v_T z
              else vertexDefect FD.cwFan pts w * (dq w z.1 + bound w) := by
          intro w hw
          obtain ⟨c, _, hc_int, hpc, hanc_cw⟩ := (hBz_spec.2 w).mp (List.mem_toFinset.mp hw)
          have hwx := (isAncestor_iff_child hrim).mpr ⟨c, hc_int, hpc, hanc_cw⟩
          have hw_bar : w ∈ barS_no_x := hbarS_sub w hwx.1 hwx.2
          have hKw_nn : 0 ≤ vertexDefect FD.cwFan pts w := hK_nonneg w (hbarS_int w hw_bar)
          rw [abs_of_nonneg hKw_nn]
          split_ifs with hwz
          · subst hwz; dsimp only [v_T]; simp [hanc_z]
          · apply mul_le_mul_of_nonneg_left _ hKw_nn
            have h1 := hv_all_le w hw_bar hwx.1 hwx.2
            have h2 := hdq w z.1
            have htri : uPreOf C FD pts φ par w - q0 z.1 = (uPreOf C FD pts φ par w - q0 w) + (q0 w - q0 z.1) := by abel
            rw [htri]; linarith [norm_add_le (uPreOf C FD pts φ par w - q0 w) (q0 w - q0 z.1)]
        refine le_trans (Finset.sum_le_sum hterm_le) ?_
        have hnn_bar : ∀ w ∈ barS_no_x, 0 ≤ if w = z.1 then vertexDefect FD.cwFan pts z.1 * v_T z
            else vertexDefect FD.cwFan pts w * (dq w z.1 + bound w) := by
          intro w hw; split_ifs
          · exact mul_nonneg (hK_nonneg z.1 hz_int) (by dsimp only [v_T]; simp [hanc_z])
          · exact mul_nonneg (hK_nonneg w (hbarS_int w hw))
              (add_nonneg (le_trans (norm_nonneg _) (hdq w z.1)) (hbound_nn w hw))
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hBz_sub fun w hw _ => hnn_bar w hw) ?_
        rw [← Finset.add_sum_erase barS_no_x _ (hT_sub z.2)]
        simp only [↓reduceIte]
        have hrest : ∑ w ∈ barS_no_x.erase z.1,
            (if w = z.1 then vertexDefect FD.cwFan pts z.1 * v_T z
             else vertexDefect FD.cwFan pts w * (dq w z.1 + bound w)) = s_o_true := by
          apply Finset.sum_congr rfl; intro w hw
          simp [(Finset.mem_erase.mp hw).1]
        rw [hrest]
      -- Bound `‖uPreOf z - φ fi_z (pts z)‖` by walking around `z` via `cap_face_jump_rot`!
      have hpos_z := (entryFaceIdx_spec C FD hFD pts φ hpos_all par hrim hz_int).choose_spec.2.2.2.2
      obtain ⟨pre_z, hpre_z_pref, hfz_z⟩ := cap_face_jump_rot C FD hFD pts hface_inj hdist_pos hheight_fan
        φ hdev hno par Tstar hrim hhinged hcompl hz_int hpos_z hfz_mem_z
      let D_z := cutVertsSpokesFuel C FD par C.n z.1 pre_z
      have hz_spec := hFDspec.1 z.1 hz_int
      have hpz_mem : par z.1 ∈ FD.cwFan z.1 := (hz_spec.2.2.1 (par z.1)).mpr (hrim.2.1 z.1 hz_int)
      have hprez_nd : pre_z.Nodup := by
        obtain ⟨t, ht⟩ := hpre_z_pref
        have hnd := (rotateAfter_nodup hz_spec.2.1 hpz_mem).1
        rw [← ht] at hnd; exact (List.nodup_append.mp hnd).1
      have hDz_spec := cutVertsSpokesFuel_spec C FD hFD par hrim (fuel := C.n) hz_int (by omega) hprez_nd
      have hDz_sub : D_z.toFinset ⊆ barS_no_x.erase z.1 := by
        intro w hw
        obtain ⟨c, _, hc_int, hpc, hanc_cw⟩ := (hDz_spec.2 w).mp (List.mem_toFinset.mp hw)
        have hwz := (isAncestor_iff_child hrim).mpr ⟨c, hc_int, hpc, hanc_cw⟩
        have hwx_anc : FinGraph.IsAncestor C.rimVerts par x w := Relation.ReflTransGen.trans hwz.1 hanc_z.1
        have hwx_ne : w ≠ x := by
          intro heq; subst heq
          have h1 := isAncestor_depth_le hrim hanc_z.1
          have h2 := isAncestor_strict_depth_lt hrim hwz.1 hwz.2; omega
        exact Finset.mem_erase.mpr ⟨hwz.2, hbarS_sub w hwx_anc hwx_ne⟩
      have hclaim_B : ‖uPreOf C FD pts φ par z.1 - φ (C.faceFinset pts fi_z) (pts z.1)‖ ≤
          s_o_true + th_o z.1 * ‖φ (C.faceFinset pts fi_z) (pts z.1) - q0 z.1‖ := by
        have hinv : uPreOf C FD pts φ par z.1 =
            (prodRot (toRotList C FD pts φ par D_z)).inv.apply (φ (C.faceFinset pts fi_z) (pts z.1)) := by
          rw [hfz_z, Rigid2D.apply_inv_apply]
        rw [hinv]
        refine le_trans (prodRot_inv_move_point_le_angle _ _) ?_
        simp only [toRotList, List.map_map, Function.comp_def]
        rw [← List.sum_toFinset _ hDz_spec.1]
        have hterm_le : ∀ w ∈ D_z.toFinset,
            |vertexDefect FD.cwFan pts w| * ‖uPreOf C FD pts φ par w - φ (C.faceFinset pts fi_z) (pts z.1)‖ ≤
              vertexDefect FD.cwFan pts w * (dq w z.1 + bound w) +
              vertexDefect FD.cwFan pts w * ‖φ (C.faceFinset pts fi_z) (pts z.1) - q0 z.1‖ := by
          intro w hw
          have hw_er := hDz_sub hw
          have hw_bar := Finset.mem_of_mem_erase hw_er
          obtain ⟨c, _, hc_int, hpc, hanc_cw⟩ := (hDz_spec.2 w).mp (List.mem_toFinset.mp hw)
          have hwz := (isAncestor_iff_child hrim).mpr ⟨c, hc_int, hpc, hanc_cw⟩
          have hwx_anc := Relation.ReflTransGen.trans hwz.1 hanc_z.1
          have hwx_ne : w ≠ x := by
            intro heq; subst heq
            have h1 := isAncestor_depth_le hrim hanc_z.1
            have h2 := isAncestor_strict_depth_lt hrim hwz.1 hwz.2; omega
          have hKw_nn := hK_nonneg w (hbarS_int w hw_bar)
          rw [abs_of_nonneg hKw_nn, ← mul_add]
          apply mul_le_mul_of_nonneg_left _ hKw_nn
          have h1 := hv_all_le w hw_bar hwx_anc hwx_ne
          have h2 := hdq w z.1
          have htri : uPreOf C FD pts φ par w - φ (C.faceFinset pts fi_z) (pts z.1) =
              (uPreOf C FD pts φ par w - q0 w) + (q0 w - q0 z.1) - (φ (C.faceFinset pts fi_z) (pts z.1) - q0 z.1) := by abel
          rw [htri]
          have hns1 := norm_sub_le ((uPreOf C FD pts φ par w - q0 w) + (q0 w - q0 z.1))
            (φ (C.faceFinset pts fi_z) (pts z.1) - q0 z.1)
          have hns2 := norm_add_le (uPreOf C FD pts φ par w - q0 w) (q0 w - q0 z.1)
          linarith
        refine le_trans (Finset.sum_le_sum hterm_le) ?_
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        have h1 : ∑ w ∈ D_z.toFinset, vertexDefect FD.cwFan pts w * (dq w z.1 + bound w) ≤ s_o_true :=
          Finset.sum_le_sum_of_subset_of_nonneg hDz_sub fun w hw _ =>
            mul_nonneg (hK_nonneg w (hbarS_int w (Finset.mem_of_mem_erase hw)))
              (add_nonneg (le_trans (norm_nonneg _) (hdq w z.1)) (hbound_nn w (Finset.mem_of_mem_erase hw)))
        have h2 : ∑ w ∈ D_z.toFinset, vertexDefect FD.cwFan pts w ≤ th_o z.1 :=
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg hDz_sub fun w hw _ =>
            hK_nonneg w (hbarS_int w (Finset.mem_of_mem_erase hw))) (hth_o_ge z.1 z.2)
        have hmul := mul_le_mul_of_nonneg_right h2 (norm_nonneg (φ (C.faceFinset pts fi_z) (pts z.1) - q0 z.1))
        linarith
      -- Combine Claims A & B!
      have hv_z_eq : v_T z = ‖uPreOf C FD pts φ par z.1 - q0 z.1‖ := by dsimp only [v_T]; simp [hanc_z]
      have hcomb : v_T z ≤ (1 + th_o z.1) * vertexDefect FD.cwFan pts z.1 * v_T z + (2 + th_o z.1) * s_o_true := by
        have htri : uPreOf C FD pts φ par z.1 - q0 z.1 =
            (uPreOf C FD pts φ par z.1 - φ (C.faceFinset pts fi_z) (pts z.1)) +
            (φ (C.faceFinset pts fi_z) (pts z.1) - q0 z.1) := by abel
        have h1 : v_T z ≤ ‖uPreOf C FD pts φ par z.1 - φ (C.faceFinset pts fi_z) (pts z.1)‖ +
            ‖φ (C.faceFinset pts fi_z) (pts z.1) - q0 z.1‖ := by
          rw [hv_z_eq, htri]; exact norm_add_le _ _
        have h2 : (1 + th_o z.1) * ‖φ (C.faceFinset pts fi_z) (pts z.1) - q0 z.1‖ ≤
            (1 + th_o z.1) * (vertexDefect FD.cwFan pts z.1 * v_T z + s_o_true) :=
          mul_le_mul_of_nonneg_left hclaim_A (by linarith [hth_o_nn z.1 z.2])
        linarith
      -- Expand `s_o_true` into constant part + linear part over `Tv`!
      have hso_eq : s_o_true =
          (∑ w ∈ barS_no_x.erase z.1, vertexDefect FD.cwFan pts w * (dq w z.1 + if w ∈ T then 0 else M_try w)) +
          ∑ w : Tv, if w = z then 0 else vertexDefect FD.cwFan pts w.1 * v_T w := by
        dsimp only [s_o_true, bound]
        have hsplit : ∑ w ∈ barS_no_x.erase z.1, vertexDefect FD.cwFan pts w *
              (dq w z.1 + if hw : w ∈ T then v_T ⟨w, hw⟩ else M_try w) =
            (∑ w ∈ barS_no_x.erase z.1, vertexDefect FD.cwFan pts w * (dq w z.1 + if w ∈ T then 0 else M_try w)) +
            ∑ w ∈ barS_no_x.erase z.1, if hw : w ∈ T then vertexDefect FD.cwFan pts w * v_T ⟨w, hw⟩ else 0 := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro w _
          split_ifs <;> ring
        rw [hsplit]
        congr 1
        have hflip : ∀ w : Tv, (if w = z then (0 : ℝ) else vertexDefect FD.cwFan pts w.1 * v_T w) =
            (if w ≠ z then vertexDefect FD.cwFan pts w.1 * v_T w else 0) := fun w => by
          by_cases h : w = z <;> simp [h]
        simp_rw [hflip]
        rw [← Finset.sum_filter]
        have hfilt_dite : (∑ w ∈ barS_no_x.erase z.1, if hw : w ∈ T then vertexDefect FD.cwFan pts w * v_T ⟨w, hw⟩ else 0) =
            ∑ w ∈ (barS_no_x.erase z.1).filter (· ∈ T),
              if hw : w ∈ T then vertexDefect FD.cwFan pts w * v_T ⟨w, hw⟩ else 0 :=
          (Finset.sum_filter_of_ne (fun w _ hne => by split_ifs at hne with hw; exact hw; exact absurd rfl hne)).symm
        rw [hfilt_dite]
        refine Finset.sum_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩)
          (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun heq => (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).1 (congrArg Subtype.val heq)⟩)
          (fun a _ b _ h => congrArg Subtype.val h)
          (fun b hb => ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
            ⟨fun h => (Finset.mem_filter.mp hb).2 (Subtype.ext h), hT_sub b.2⟩, b.2⟩, rfl⟩)
          (fun w hw => by simp [(Finset.mem_filter.mp hw).2])
      refine le_trans hcomb ?_
      have hsum_combine : (1 + th_o z.1) * vertexDefect FD.cwFan pts z.1 * v_T z +
          (2 + th_o z.1) * (∑ w : Tv, if w = z then 0 else vertexDefect FD.cwFan pts w.1 * v_T w) =
          ∑ w : Tv, (if w = z then (1 + th_o z.1) * vertexDefect FD.cwFan pts z.1
            else (2 + th_o z.1) * vertexDefect FD.cwFan pts w.1) * v_T w := by
        rw [Finset.mul_sum]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)]
        simp only [↓reduceIte, mul_zero, zero_add]
        congr 1
        apply Finset.sum_congr rfl; intro w hw
        have hne : w ≠ z := (Finset.mem_erase.mp hw).1
        simp [hne]; ring
      rw [hso_eq, mul_add]
      linarith
    · -- `z ∉ S_x \ {x}`: `v_T z = 0 ≤ RHS`!
      have hv0 : v_T z = 0 := by dsimp only [v_T]; simp [hanc_z]
      rw [hv0]
      have h1 : 0 ≤ (2 + th_o z.1) * (∑ w ∈ barS_no_x.erase z.1, vertexDefect FD.cwFan pts w *
          (dq w z.1 + if w ∈ T then 0 else M_try w)) := by
        apply mul_nonneg (by linarith [hth_o_nn z.1 z.2])
        apply Finset.sum_nonneg; intro w hw
        apply mul_nonneg (hK_nonneg w (hbarS_int w (Finset.mem_of_mem_erase hw)))
        have hdq_nn : 0 ≤ dq w z.1 := le_trans (norm_nonneg _) (hdq w z.1)
        split_ifs
        · linarith
        · linarith [(hM_pos w (Finset.mem_of_mem_erase hw)).le]
      have h2 : 0 ≤ ∑ w : Tv, (if w = z then (1 + th_o z.1) * vertexDefect FD.cwFan pts z.1
          else (2 + th_o z.1) * vertexDefect FD.cwFan pts w.1) * v_T w := by
        apply Finset.sum_nonneg; intro w _
        have hvw : 0 ≤ v_T w := by dsimp only [v_T]; split_ifs; exact norm_nonneg _; exact le_rfl
        apply mul_nonneg _ hvw
        split_ifs
        · exact mul_nonneg (by linarith [hth_o_nn z.1 z.2]) (hK_nonneg z.1 (hbarS_int z.1 (hT_sub z.2)))
        · exact mul_nonneg (by linarith [hth_o_nn z.1 z.2]) (hK_nonneg w.1 (hbarS_int w.1 (hT_sub w.2)))
      linarith
  -- Apply `fixed_point_le_of_ineq` on `Tv`!
  have hfp := fixed_point_le_of_ineq v_T (fun z => M_try z.1)
    (fun z => (2 + th_o z.1) * (∑ w ∈ barS_no_x.erase z.1, vertexDefect FD.cwFan pts w *
      (dq w z.1 + if w ∈ T then 0 else M_try w)))
    (fun z w => if w = z then (1 + th_o z.1) * vertexDefect FD.cwFan pts z.1
      else (2 + th_o z.1) * vertexDefect FD.cwFan pts w.1)
    (fun z => hM_pos z.1 (hT_sub z.2))
    (fun z => mul_nonneg (by linarith [hth_o_nn z.1 z.2]) (Finset.sum_nonneg fun w hw =>
      mul_nonneg (hK_nonneg w (hbarS_int w (Finset.mem_of_mem_erase hw))) (by
        have := le_trans (norm_nonneg _) (hdq w z.1)
        split_ifs; linarith; linarith [(hM_pos w (Finset.mem_of_mem_erase hw)).le])))
    (fun z w => by
      split_ifs
      · exact mul_nonneg (by linarith [hth_o_nn z.1 z.2]) (hK_nonneg z.1 (hbarS_int z.1 (hT_sub z.2)))
      · exact mul_nonneg (by linarith [hth_o_nn z.1 z.2]) (hK_nonneg w.1 (hbarS_int w.1 (hT_sub w.2))))
    hclaim_AD
    (fun z => by
      have hi := hT_ineq z.1 z.2
      -- Match the subtype sum with `barS_no_x.erase z.1`!
      have heq : (2 + th_o z.1) * (∑ w ∈ barS_no_x.erase z.1, vertexDefect FD.cwFan pts w *
            (dq w z.1 + if w ∈ T then 0 else M_try w)) +
          ∑ w : Tv, (if w = z then (1 + th_o z.1) * vertexDefect FD.cwFan pts z.1
            else (2 + th_o z.1) * vertexDefect FD.cwFan pts w.1) * M_try w.1 =
          (1 + th_o z.1) * vertexDefect FD.cwFan pts z.1 * M_try z.1 +
          (2 + th_o z.1) * (∑ w ∈ barS_no_x.erase z.1, vertexDefect FD.cwFan pts w * (dq w z.1 + M_try w)) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)]
        simp only [↓reduceIte]
        have hsub : ∑ w ∈ Finset.univ.erase z, (if w = z then (1 + th_o z.1) * vertexDefect FD.cwFan pts z.1
              else (2 + th_o z.1) * vertexDefect FD.cwFan pts w.1) * M_try w.1 =
            (2 + th_o z.1) * ∑ w ∈ barS_no_x.erase z.1, if w ∈ T then vertexDefect FD.cwFan pts w * M_try w else 0 := by
          rw [← Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_bij (fun w _ => w.1)
            (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
              ⟨fun h => (Finset.mem_erase.mp hw).1 (Subtype.ext h), hT_sub w.2⟩, w.2⟩)
            (fun a _ b _ h => Subtype.ext h)
            (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).2⟩,
              Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).1 (congrArg Subtype.val h),
                Finset.mem_univ _⟩, rfl⟩)
            (fun w hw => by simp [(Finset.mem_erase.mp hw).1]; ring)
        rw [hsub]
        have hcomb : (∑ w ∈ barS_no_x.erase z.1, vertexDefect FD.cwFan pts w * (dq w z.1 + if w ∈ T then 0 else M_try w)) +
            (∑ w ∈ barS_no_x.erase z.1, if w ∈ T then vertexDefect FD.cwFan pts w * M_try w else 0) =
            ∑ w ∈ barS_no_x.erase z.1, vertexDefect FD.cwFan pts w * (dq w z.1 + M_try w) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro w _; split_ifs <;> ring
        linarith [show (2 + th_o z.1) * (∑ w ∈ barS_no_x.erase z.1, vertexDefect FD.cwFan pts w * (dq w z.1 + M_try w)) =
          (2 + th_o z.1) * (∑ w ∈ barS_no_x.erase z.1, vertexDefect FD.cwFan pts w * (dq w z.1 + if w ∈ T then 0 else M_try w)) +
          (2 + th_o z.1) * (∑ w ∈ barS_no_x.erase z.1, if w ∈ T then vertexDefect FD.cwFan pts w * M_try w else 0) by
          rw [← mul_add, hcomb]]
      linarith)
  intro z hanc hne
  have hz_bar := hbarS_sub z hanc hne
  by_cases hzT : z ∈ T
  · have h := hfp ⟨z, hzT⟩
    dsimp only [v_T] at h
    simpa [hanc, hne] using h
  · exact hM_nonT z hz_bar hzT hanc hne

end ClassicalSection

/-! ## 6. Anti-Wrapping (`s₀ = 0`) Direct Edge Witness Soundness -/

section AntiwrapSection
open Durer.Interval

/-- Pure-kernel check for anti-wrapping (`s₀ = 0`) direct edge witness in `Ival P`, accepting a
correlated upper bound `y0_hi` on `-dp + t₀ * L * sin θ` (e.g. from `sin θ ≤ θ` cancellation!). -/
@[expose] def checkEdgeWitnessAntiwrapIval {P : ℕ} (m : ℕ) (piI : Ival P)
    (L_I aR_I hR_I hL_I th_I dx_I dp_I t0_I : Ival P) (y0_hi : ℤ) : Bool :=
  let cos_th := th_I.cosOnZeroPi m
  let sin_th := th_I.sinOnHalfPi m
  let u := t0_I.mul L_I
  let x0 := dx_I.add (u.mul cos_th)
  let y0_raw := (dp_I.neg).add (u.mul sin_th)
  let y0 : Ival P := ⟨y0_raw.lo, min y0_raw.hi y0_hi⟩
  let s1 := (hR_I.mul x0).add (aR_I.mul y0)
  let s2 := (hR_I.mul (L_I.sub x0)).add ((L_I.sub aR_I).mul y0)
  decide (0 < L_I.lo ∧ 0 < hR_I.lo ∧ 0 < hL_I.lo ∧
    0 ≤ th_I.lo ∧ 2 * th_I.hi ≤ piI.lo ∧ th_I.hi ≤ piI.lo ∧
    0 ≤ t0_I.lo ∧ t0_I.hi ≤ pow2 P ∧
    y0.hi < 0 ∧ 0 < s1.lo ∧ 0 < s2.lo)

/-- **Soundness of `checkEdgeWitnessAntiwrapIval`**:
Given a sharper upper bound `-dp + t₀ * L * sin θ ≤ y0_hi / 2^P` (certified from `sin θ ≤ θ`
and `dp_ex` cancellation!), proves **`Overlaps F φ`**! -/
theorem overlaps_of_ival_edge_witness_antiwrap {P : ℕ} (m : ℕ)
    {F : Finset (Finset E3)} {φ : Finset E3 → E3 → E2}
    {fR fL : Finset E3} {p x wR wL : E3}
    (hfR : fR ∈ F) (hfL : fL ∈ F) (hne : fR ≠ fL)
    (hfR_eq : fR = {p, x, wR}) (hfL_eq : fL = {x, p, wL})
    {L aR hR aL hL θ dx dp t₀ : ℝ}
    (hpR : φ fR p = mkE2 L 0) (hxR : φ fR x = mkE2 0 0) (hwR : φ fR wR = mkE2 aR (-hR))
    (Φ : Rigid2D) (hθ : Φ.θ = θ) (hdx : Φ.t 0 = dx) (hdp : Φ.t 1 = -dp)
    (hxL : φ fL x = Φ.apply (mkE2 0 0)) (hpL : φ fL p = Φ.apply (mkE2 L 0))
    (hwL : φ fL wL = Φ.apply (mkE2 aL hL))
    {piI L_I aR_I hR_I hL_I th_I dx_I dp_I t0_I : Ival P} {y0_hi : ℤ}
    (hpi : Mem P Real.pi piI)
    (hL_m : Mem P L L_I) (haR_m : Mem P aR aR_I) (hhR_m : Mem P hR hR_I) (hhL_m : Mem P hL hL_I)
    (hth_m : Mem P θ th_I) (hdx_m : Mem P dx dx_I) (hdp_m : Mem P dp dp_I) (ht0_m : Mem P t₀ t0_I)
    (hy_ub : -dp + t₀ * L * Real.sin θ ≤ (y0_hi : ℝ) / (2 : ℝ) ^ P)
    (hc : checkEdgeWitnessAntiwrapIval m piI L_I aR_I hR_I hL_I th_I dx_I dp_I t0_I y0_hi = true) :
    Overlaps F φ := by
  unfold checkEdgeWitnessAntiwrapIval at hc
  dsimp only at hc
  simp only [decide_eq_true_eq] at hc
  rcases hc with ⟨hL0, hhR0, hhL0, hth0, hth_half, hth_pi, ht00, ht01, hy_neg, hs1_pos, hs2_pos⟩
  have hth_le : th_I.lo ≤ th_I.hi := hth_m.lo_le_hi
  have hpi_nonneg : 0 ≤ piI.lo := by omega
  have hcos_m := hth_m.cosOnZeroPi m hpi hth0 hth_pi
  have hsin_m := hth_m.sinOnHalfPi m hpi (by omega) hth_half
  have hu_m := ht0_m.mul hL_m
  have hx0_m := hdx_m.add (hu_m.mul hcos_m)
  have hy0_raw_m := (hdp_m.neg).add (hu_m.mul hsin_m)
  have hy0_m : Mem P (-dp + t₀ * L * Real.sin θ)
      ⟨((dp_I.neg).add ((t0_I.mul L_I).mul (th_I.sinOnHalfPi m))).lo,
       min ((dp_I.neg).add ((t0_I.mul L_I).mul (th_I.sinOnHalfPi m))).hi y0_hi⟩ := by
    refine ⟨hy0_raw_m.1, ?_⟩
    have hpos := scale_pos P
    rw [le_div_iff₀ hpos, Int.cast_min]
    exact le_min ((le_div_iff₀ hpos).mp hy0_raw_m.2) ((le_div_iff₀ hpos).mp hy_ub)
  have hs1_m := (hhR_m.mul hx0_m).add (haR_m.mul hy0_m)
  have hs2_m := (hhR_m.mul (hL_m.sub hx0_m)).add ((hL_m.sub haR_m).mul hy0_m)
  have ht0_le1 : t₀ ≤ 1 := ht0_m.le_of_hi_le_lo (mem_one P) ht01
  have hy_val : -dp + (t₀ * L + 0 * aL) * Real.sin θ + 0 * hL * Real.cos θ < 0 := by
    have := hy0_m.neg_of_hi_neg hy_neg; linarith
  have hs1_val : 0 < hR * (dx + (t₀ * L + 0 * aL) * Real.cos θ - 0 * hL * Real.sin θ) +
      aR * (-dp + (t₀ * L + 0 * aL) * Real.sin θ + 0 * hL * Real.cos θ) := by
    have := hs1_m.pos_of_lo_pos hs1_pos; linarith
  have hs2_val : 0 < hR * (L - (dx + (t₀ * L + 0 * aL) * Real.cos θ - 0 * hL * Real.sin θ)) +
      (L - aR) * (-dp + (t₀ * L + 0 * aL) * Real.sin θ + 0 * hL * Real.cos θ) := by
    have := hs2_m.pos_of_lo_pos hs2_pos; linarith
  exact overlaps_of_edge_point_witness hfR hfL hne hfR_eq hfL_eq
    (hL_m.pos_of_lo_pos hL0) (hhR_m.pos_of_lo_pos hhR0) (hhL_m.pos_of_lo_pos hhL0)
    hpR hxR hwR Φ hθ hdx hdp hxL hpL hwL
    (ht0_m.nonneg_of_lo_nonneg ht00) le_rfl (by linarith)
    hy_val hs1_val hs2_val

end AntiwrapSection

end Durer.Finite3DCapBridge

end
