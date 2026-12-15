module

public import Durer.Defs
public import Durer.Forest
public import Durer.Lrat
public import Durer.Asymptotic.FlatCap
public import Durer.Asymptotic.Frames
public import Durer.Asymptotic.Witnesses

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-!
# Universal `s → 0⁺` Asymptotic Overlap Engine, LRAT Bridge, and Conjecture Refutations

Umbrella module providing a 100% generic, topology-agnostic `s → 0⁺` Mode A + Mode B
certification pipeline for ANY strictly concave rational cap `(C, P, Z)` embedded in ANY
orthonormal 3D frame `CapFrame` (covering vertical squeezes along `e₃`, tilted 4-cap regular
tetrahedron faces, and arbitrary `nRim ≥ 3` / `min_deg ≥ 4` triangulated caps):

1. **Connected Development Existence (`AsymptoticCap.exists_connected_development`):**
   Every `AsymptoticCap` admits a connected isometric development in any `CapFrame` at any `s`.
2. **Universal `HasNoNet` Theorems:**
   - `asymptotic_cap_hasNoNet_of_margins` (explicit uniform threshold `s₀ > 0`)
   - `asymptotic_cap_hasNoNet_of_forest_witness` (margin-free via finiteness of rim forests)
   - `asymptotic_cap_hasNoNet_of_lrat` (direct bridge to `Durer.Cert.checkR_sound`)
   - `asymptotic_cap_hasNoNet_of_lrat_modeA` (Mode-A-only specialization)
   - `asymptotic_tet_hasNoNet_of_four_caps` (4-cap regular tetrahedron pigeonhole bridge)
3. **Exact Rational (`ℚ`) Computable Layer (`ofRatCap`, `gradQ`, `kappaQ`, `edgeScoreQ`, `checkModeBConeQ`):**
   Kernel-decidable (`decide +kernel`) rational formulas with exact cast-to-`ℝ` soundness theorems.
4. **Conjecture Refutation Corollaries (verbatim matching `Durer.Defs`):**
   - `not_durerConjecture_of_hasNoNet`
   - `not_strongFlatDurer_of_fixedAxis`
   - `not_flatCapUniform_of_arbitrarilyFlatCap`
   - `not_flatCapSqueeze_of_cap`
   - `tiltLT_squeezed_of_cap` & `not_flatCapUniform_of_squeezed_cap`
-/

namespace Durer.Asymptotic

open Durer.Finite3D

/-! ## Section 1: Automatic Connected Development Existence -/

namespace AsymptoticCap

variable (ac : AsymptoticCap)

/-- Every `AsymptoticCap` embedded in any `CapFrame F` at any `s : ℝ` admits a connected
isometric development `φ` (built by unfolding along a dual spanning tree of `ac.C`). -/
theorem exists_connected_development (F : CapFrame) (s : ℝ) :
    ∃ φ : Finset E3 → E3 → E2,
      IsDevelopment (ac.capFaceFinsets F s) φ ∧
      IsConnected (ac.capFaceFinsets F s) φ := by
  classical
  have hnonempty : Nonempty ac.C.FaceIdx := ⟨⟨0, ac.C.faces_nonempty⟩⟩
  -- Build a dual spanning tree `T` of `ac.C.dualGraph`.
  have hall_conn : ac.C.dualGraph.Connected (Finset.univ : Finset ac.C.EdgeIdx) := by
    intro i j
    have h := ac.C.dual_connected i j
    induction h with
    | refl => exact ac.C.dualGraph.reachable_refl _ i
    | @tail a b _ hab ih =>
      rcases hab with ⟨hne, e, he, ha, hb⟩
      obtain ⟨k, hk, heq⟩ := List.getElem_of_mem he
      have ha' : edgeInFace ac.C.intEdges[(⟨k, hk⟩ : ac.C.EdgeIdx)] ac.C.faces[a] := by
        simpa [heq] using ha
      have hb' : edgeInFace ac.C.intEdges[(⟨k, hk⟩ : ac.C.EdgeIdx)] ac.C.faces[b] := by
        simpa [heq] using hb
      rw [ac.C.edgeInFace_iff_eq_face1_or_face2] at ha' hb'
      have hstep : ac.C.dualGraph.adj Finset.univ a b := by
        rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
        · exact absurd rfl hne
        · exact ⟨⟨k, hk⟩, Finset.mem_univ _, Or.inl rfl⟩
        · exact ⟨⟨k, hk⟩, Finset.mem_univ _, Or.inr rfl⟩
        · exact absurd rfl hne
      exact Relation.ReflTransGen.tail ih hstep
  obtain ⟨T, _, hTacyc, _, hTcard⟩ := ac.C.dualGraph.exists_spanningTree Finset.univ hall_conn
  let f₀ : ac.C.FaceIdx := ⟨0, ac.C.faces_nonempty⟩
  have hTcard' : T.card + ({f₀} : Finset ac.C.FaceIdx).card = Fintype.card ac.C.FaceIdx := by
    rw [Finset.card_singleton]; exact hTcard
  have hTsep : ∀ r₁ ∈ ({f₀} : Finset ac.C.FaceIdx), ∀ r₂ ∈ ({f₀} : Finset ac.C.FaceIdx),
      r₁ ≠ r₂ → ¬ ac.C.dualGraph.Reachable T r₁ r₂ := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Finset.mem_singleton.mp hr₁, Finset.mem_singleton.mp hr₂] at hne
    exact absurd rfl hne
  obtain ⟨dpar, ddist, hdroot, hdnonroot, hditer, _, _⟩ :=
    ac.C.dualGraph.exists_rooted_parent T {f₀} hTacyc hTcard' hTsep
  -- Construct `Ψ : ac.C.FaceIdx → Rigid2D` by strong induction on `ddist i` so that every
  -- face `i ≠ f₀` matches `dpar i` along their shared edge!
  have hex_rigid : ∀ d : ℕ, ∃ Ψ : ac.C.FaceIdx → Rigid2D,
      ∀ i : ac.C.FaceIdx, ddist i ≤ d → i ≠ f₀ →
        ∃ k : ac.C.EdgeIdx,
          (ac.C.dualGraph.endpts k = (i, dpar i) ∨ ac.C.dualGraph.endpts k = (dpar i, i)) ∧
          (Ψ i).apply (flat (s ^ 2) (ac.grad i) (ac.P ac.C.intEdges[k].1)) =
            (Ψ (dpar i)).apply (flat (s ^ 2) (ac.grad (dpar i)) (ac.P ac.C.intEdges[k].1)) ∧
          (Ψ i).apply (flat (s ^ 2) (ac.grad i) (ac.P ac.C.intEdges[k].2)) =
            (Ψ (dpar i)).apply (flat (s ^ 2) (ac.grad (dpar i)) (ac.P ac.C.intEdges[k].2)) := by
    intro d
    induction d with
    | zero =>
      refine ⟨fun _ => Rigid2D.id, fun i hle hne => ?_⟩
      have hi0 : ddist i = 0 := Nat.eq_zero_of_le_zero hle
      obtain ⟨r, hr, hreach⟩ := hditer i
      rw [hi0, Function.iterate_zero_apply] at hreach
      exact absurd (hreach.trans (Finset.mem_singleton.mp hr)) hne
    | succ d ih =>
      obtain ⟨Ψ₀, hΨ₀⟩ := ih
      -- For each `i` with `ddist i = d + 1`, pick `k` connecting `i` and `dpar i` and align via `exists_rigid_of_dist_eq`.
      have hstep_ex : ∀ i : ac.C.FaceIdx, ddist i = d + 1 →
          ∃ Φi : Rigid2D, ∃ k : ac.C.EdgeIdx,
            (ac.C.dualGraph.endpts k = (i, dpar i) ∨ ac.C.dualGraph.endpts k = (dpar i, i)) ∧
            Φi.apply (flat (s ^ 2) (ac.grad i) (ac.P ac.C.intEdges[k].1)) =
              (Ψ₀ (dpar i)).apply (flat (s ^ 2) (ac.grad (dpar i)) (ac.P ac.C.intEdges[k].1)) ∧
            Φi.apply (flat (s ^ 2) (ac.grad i) (ac.P ac.C.intEdges[k].2)) =
              (Ψ₀ (dpar i)).apply (flat (s ^ 2) (ac.grad (dpar i)) (ac.P ac.C.intEdges[k].2)) := by
        intro i hdi
        have hi_not : i ∉ ({f₀} : Finset ac.C.FaceIdx) := by
          intro hmem
          have := (hdroot i hmem).2
          omega
        obtain ⟨⟨k, _, hend⟩, _⟩ := hdnonroot i hi_not
        set u := ac.C.intEdges[k].1
        set v := ac.C.intEdges[k].2
        have huv : u ≠ v := ne_of_lt (ac.C.intEdges_lt _ (List.getElem_mem k.isLt))
        have hi_mem : edgeInFace (u, v) ac.C.faces[i] := by
          rw [ac.C.edgeInFace_iff_eq_face1_or_face2 k i]
          rcases hend with h | h
          · left; exact (Prod.mk.inj h).1.symm
          · right; exact (Prod.mk.inj h).2.symm
        have hp_mem : edgeInFace (u, v) ac.C.faces[dpar i] := by
          rw [ac.C.edgeInFace_iff_eq_face1_or_face2 k (dpar i)]
          rcases hend with h | h
          · right; exact (Prod.mk.inj h).2.symm
          · left; exact (Prod.mk.inj h).1.symm
        have hdist_eq : dist (flat (s ^ 2) (ac.grad i) (ac.P u)) (flat (s ^ 2) (ac.grad i) (ac.P v)) =
            dist ((Ψ₀ (dpar i)).apply (flat (s ^ 2) (ac.grad (dpar i)) (ac.P u)))
                 ((Ψ₀ (dpar i)).apply (flat (s ^ 2) (ac.grad (dpar i)) (ac.P v))) := by
          rw [Rigid2D.dist_apply, ac.dist_flat_eq_dist_pts F s i hi_mem.1 hi_mem.2,
            ac.dist_flat_eq_dist_pts F s (dpar i) hp_mem.1 hp_mem.2]
        have hpos : 0 < dist (flat (s ^ 2) (ac.grad i) (ac.P u)) (flat (s ^ 2) (ac.grad i) (ac.P v)) := by
          rw [ac.dist_flat_eq_dist_pts F s i hi_mem.1 hi_mem.2, dist_pos]
          exact fun h => huv (ac.pts_inj F s h)
        obtain ⟨Φi, hu_eq, hv_eq⟩ := exists_rigid_of_dist_eq hdist_eq hpos
        exact ⟨Φi, k, hend, hu_eq, hv_eq⟩
      let Ψ : ac.C.FaceIdx → Rigid2D := fun i =>
        if h : ddist i = d + 1 then (hstep_ex i h).choose else Ψ₀ i
      refine ⟨Ψ, fun i hle hne => ?_⟩
      have hdpar_lt : ddist (dpar i) < ddist i := by
        have hi_not : i ∉ ({f₀} : Finset ac.C.FaceIdx) := by simpa using hne
        have := (hdnonroot i hi_not).2
        omega
      have hΨ_par : Ψ (dpar i) = Ψ₀ (dpar i) := by
        dsimp only [Ψ]
        split_ifs with h
        · omega
        · rfl
      by_cases hdi : ddist i = d + 1
      · have hΨ_i : Ψ i = (hstep_ex i hdi).choose := by simp [Ψ, hdi]
        rw [hΨ_i, hΨ_par]
        exact (hstep_ex i hdi).choose_spec
      · have hle' : ddist i ≤ d := by omega
        have hΨ_i : Ψ i = Ψ₀ i := by simp [Ψ, hdi]
        rw [hΨ_i, hΨ_par]
        exact hΨ₀ i hle' hne
  let dmax : ℕ := Finset.univ.sup ddist
  obtain ⟨Ψ, hΨ⟩ := hex_rigid dmax
  -- Define `φ : Finset E3 → E3 → E2` from `Ψ`.
  let φ : Finset E3 → E3 → E2 := fun face q =>
    if hf : ∃ i : ac.C.FaceIdx, ac.C.faceFinset (ac.pts F s) i = face then
      if hq : ∃ v : Fin ac.C.n, ac.pts F s v = q then
        (Ψ hf.choose).apply (flat (s ^ 2) (ac.grad hf.choose) (ac.P hq.choose))
      else 0
    else 0
  have hφ_eq : ∀ (i : ac.C.FaceIdx) (v : Fin ac.C.n),
      φ (ac.C.faceFinset (ac.pts F s) i) (ac.pts F s v) =
        (Ψ i).apply (flat (s ^ 2) (ac.grad i) (ac.P v)) := by
    intro i v
    have hf : ∃ j : ac.C.FaceIdx, ac.C.faceFinset (ac.pts F s) j = ac.C.faceFinset (ac.pts F s) i := ⟨i, rfl⟩
    have hq : ∃ w : Fin ac.C.n, ac.pts F s w = ac.pts F s v := ⟨v, rfl⟩
    dsimp only [φ]
    simp only [hf, hq, ↓reduceDIte]
    have hi_eq : hf.choose = i := ac.faceFinset_inj F s hf.choose_spec
    have hv_eq : hq.choose = v := ac.pts_inj F s hq.choose_spec
    rw [hi_eq, hv_eq]
  refine ⟨φ, ?_, ?_⟩
  · -- `IsDevelopment`
    intro face hface p hp q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hface
    have hmem_v : ∀ z ∈ ac.C.faceFinset (ac.pts F s) i, ∃ v : Fin ac.C.n, memFace v ac.C.faces[i] ∧ ac.pts F s v = z := by
      intro z hz
      simp only [CapComplex.faceFinset, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨_, Or.inr (Or.inr rfl), rfl⟩
    obtain ⟨u, hu, rfl⟩ := hmem_v p hp
    obtain ⟨v, hv, rfl⟩ := hmem_v q hq
    rw [hφ_eq i u, hφ_eq i v, Rigid2D.dist_apply]
    exact ac.dist_flat_eq_dist_pts F s i hu hv
  · -- `IsConnected`: every face reaches `f₀` by induction on `ddist i`!
    have hto_root : ∀ d : ℕ, ∀ i : ac.C.FaceIdx, ddist i ≤ d →
        Relation.ReflTransGen (fun A B => A ∈ ac.capFaceFinsets F s ∧ B ∈ ac.capFaceFinsets F s ∧ Hinged φ A B)
          (ac.C.faceFinset (ac.pts F s) i) (ac.C.faceFinset (ac.pts F s) f₀) := by
      intro d
      induction d with
      | zero =>
        intro i hle
        have hi0 : ddist i = 0 := Nat.eq_zero_of_le_zero hle
        obtain ⟨r, hr, hreach⟩ := hditer i
        rw [hi0, Function.iterate_zero_apply] at hreach
        rw [hreach, Finset.mem_singleton.mp hr]
      | succ d ih =>
        intro i hle
        by_cases hne : i = f₀
        · rw [hne]
        · have hi_not : i ∉ ({f₀} : Finset ac.C.FaceIdx) := by simpa using hne
          have hdpar_le : ddist (dpar i) ≤ d := by have := (hdnonroot i hi_not).2; omega
          obtain ⟨k, hend, hu_eq, hv_eq⟩ := hΨ i (Finset.le_sup (Finset.mem_univ i)) hne
          set u := ac.C.intEdges[k].1
          set v := ac.C.intEdges[k].2
          have huv : u ≠ v := ne_of_lt (ac.C.intEdges_lt _ (List.getElem_mem k.isLt))
          have hi_mem : edgeInFace (u, v) ac.C.faces[i] := by
            rw [ac.C.edgeInFace_iff_eq_face1_or_face2 k i]
            rcases hend with h | h
            · left; exact (Prod.mk.inj h).1.symm
            · right; exact (Prod.mk.inj h).2.symm
          have hp_mem : edgeInFace (u, v) ac.C.faces[dpar i] := by
            rw [ac.C.edgeInFace_iff_eq_face1_or_face2 k (dpar i)]
            rcases hend with h | h
            · right; exact (Prod.mk.inj h).2.symm
            · left; exact (Prod.mk.inj h).1.symm
          have hhinged : Hinged φ (ac.C.faceFinset (ac.pts F s) i) (ac.C.faceFinset (ac.pts F s) (dpar i)) := by
            refine ⟨ac.pts F s u, ac.pts F s v, fun h => huv (ac.pts_inj F s h),
              (ac.C.mem_faceFinset_iff _ (ac.pts_inj F s) _ _).mpr hi_mem.1,
              (ac.C.mem_faceFinset_iff _ (ac.pts_inj F s) _ _).mpr hi_mem.2,
              (ac.C.mem_faceFinset_iff _ (ac.pts_inj F s) _ _).mpr hp_mem.1,
              (ac.C.mem_faceFinset_iff _ (ac.pts_inj F s) _ _).mpr hp_mem.2, ?_, ?_⟩
            · rw [hφ_eq i u, hφ_eq (dpar i) u]; exact hu_eq
            · rw [hφ_eq i v, hφ_eq (dpar i) v]; exact hv_eq
          exact Relation.ReflTransGen.head
            ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
             Finset.mem_image_of_mem _ (Finset.mem_univ (dpar i)), hhinged⟩
            (ih (dpar i) hdpar_le)
    have hsym : ∀ A B, Relation.ReflTransGen
        (fun X Y => X ∈ ac.capFaceFinsets F s ∧ Y ∈ ac.capFaceFinsets F s ∧ Hinged φ X Y) A B →
        Relation.ReflTransGen
        (fun X Y => X ∈ ac.capFaceFinsets F s ∧ Y ∈ ac.capFaceFinsets F s ∧ Hinged φ X Y) B A := by
      intro A B h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hxy ih =>
        exact Relation.ReflTransGen.head ⟨hxy.2.1, hxy.1, hinged_symm φ hxy.2.2⟩ ih
    intro T₁ hT₁ T₂ hT₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hT₁
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hT₂
    exact Relation.ReflTransGen.trans (hto_root dmax i (Finset.le_sup (Finset.mem_univ i)))
      (hsym _ _ (hto_root dmax j (Finset.le_sup (Finset.mem_univ j))))

/-! ## Section 2: Universal `s → 0⁺` `HasNoNet` Theorems & LRAT Bridge -/

/-- **Explicit-Margin Universal `HasNoNet` Theorem:**
If every rim-rooted spanning forest `par` of `ac` admits either a Mode A edge witness with
`marginA ≤ edgeScoreLin par x` OR a Mode B vertex-fan witness with `HasOverlapConeMargin par marginDet marginB`,
then for ALL `0 < s ≤ min (ac.modeAThreshold marginA) (ac.modeBThreshold marginDet marginB)`,
`HasNoNet (ac.capFaceFinsets F s)`! -/
theorem asymptotic_cap_hasNoNet_of_margins (F : CapFrame)
    {marginA marginDet marginB : ℝ}
    (hA : 0 < marginA) (hmd : 0 < marginDet) (hB : 0 < marginB)
    (hwit : ∀ par : Fin ac.C.n → Fin ac.C.n, ac.C.IsRimForest par →
      (∃ x : Fin ac.C.n, ac.C.nRim ≤ x.val ∧ marginA ≤ ac.edgeScoreLin par x) ∨
      (∃ spec : VertexFanSpec ac, spec.HasOverlapConeMargin par marginDet marginB)) :
    let s₀ := min (ac.modeAThreshold marginA) (ac.modeBThreshold marginDet marginB)
    0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → HasNoNet (ac.capFaceFinsets F s) := by
  intro s₀
  have hs₀ : 0 < s₀ := lt_min (ac.modeAThreshold_pos hA) (ac.modeBThreshold_pos hmd hB)
  refine ⟨hs₀, fun s hs0 hs => ⟨ac.exists_connected_development F s, fun φ ⟨hdev, hconn, hno⟩ => ?_⟩⟩
  obtain ⟨par, φ', fr, hrim, _, _, hno', hmatch⟩ :=
    ac.exists_frames_of_nonoverlapping F hs0 φ hdev hconn hno
  rcases hwit par hrim with ⟨x, hx, hscore⟩ | ⟨spec, hcone⟩
  · have hsA : s ≤ ac.modeAThreshold marginA := le_trans hs (min_le_left _ _)
    have ht_le : s ^ 2 ≤ (ac.modeAThreshold marginA) ^ 2 := pow_le_pow_left₀ hs0.le hsA 2
    have hinter := ac.modeA_frames_overlap fr (sq_pos_of_pos hs0) hrim hx hA hscore ht_le
    exact hno' (ac.overlaps_of_frames_inter hmatch (ac.leftFace_ne_rightFace (hrim.2.1 x hx)).symm hinter)
  · have hsB : s ≤ ac.modeBThreshold marginDet marginB := le_trans hs (min_le_right _ _)
    have ht_le : s ^ 2 ≤ (ac.modeBThreshold marginDet marginB) ^ 2 := pow_le_pow_left₀ hs0.le hsB 2
    have hinter := ac.modeB_frames_overlap fr (sq_pos_of_pos hs0) hrim spec hmd hB hcone ht_le
    exact hno' (ac.overlaps_of_frames_inter hmatch spec.hf_ne hinter)

/-- **Margin-Free Universal `HasNoNet` Theorem (`asymptotic_cap_hasNoNet_of_forest_witness`):**
If every rim-rooted spanning forest `par` of `ac` admits either a strict Mode A witness
(`0 < edgeScoreLin par x`) OR a strict Mode B witness (`spec.HasOverlapCone par`),
then by finiteness of `Fin ac.C.n → Fin ac.C.n` there exists a uniform `s₀ > 0` such that
`HasNoNet (ac.capFaceFinsets F s)` for ALL `0 < s ≤ s₀`! -/
theorem asymptotic_cap_hasNoNet_of_forest_witness (F : CapFrame)
    (hwit : ∀ par : Fin ac.C.n → Fin ac.C.n, ac.C.IsRimForest par →
      (∃ x : Fin ac.C.n, ac.C.nRim ≤ x.val ∧ 0 < ac.edgeScoreLin par x) ∨
      (∃ spec : VertexFanSpec ac, spec.HasOverlapCone par)) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → HasNoNet (ac.capFaceFinsets F s) := by
  classical
  -- For each `par`, extract a strictly positive threshold `thresh par > 0`.
  have hper : ∀ par : Fin ac.C.n → Fin ac.C.n,
      ∃ s_p : ℝ, 0 < s_p ∧
        (ac.C.IsRimForest par →
          ∀ {s : ℝ}, 0 < s → s ≤ s_p →
            ∀ {φ' : Finset E3 → E3 → E2} (fr : CapFrames ac (s ^ 2) par),
              (∀ i : ac.C.FaceIdx, ∀ v : Fin ac.C.n, memFace v ac.C.faces[i] →
                φ' (ac.C.faceFinset (ac.pts F s) i) (ac.pts F s v) = fr.X i (ac.P v)) →
              Overlaps (ac.capFaceFinsets F s) φ') := by
    intro par
    by_cases hrim : ac.C.IsRimForest par
    · rcases hwit par hrim with ⟨x, hx, hscore⟩ | ⟨spec, r₁, hr₁, r₂, hr₂, hd12, hd1D, hdD2⟩
      · refine ⟨ac.modeAThreshold (ac.edgeScoreLin par x), ac.modeAThreshold_pos hscore, ?_⟩
        intro _ s hs0 hs φ' fr hmatch
        have ht_le : s ^ 2 ≤ (ac.modeAThreshold (ac.edgeScoreLin par x)) ^ 2 := pow_le_pow_left₀ hs0.le hs 2
        have hinter := ac.modeA_frames_overlap fr (sq_pos_of_pos hs0) hrim hx hscore le_rfl ht_le
        exact ac.overlaps_of_frames_inter hmatch (ac.leftFace_ne_rightFace (hrim.2.1 x hx)).symm hinter
      · set m := min (det2 0 r₁ (spec.disp par)) (det2 0 (spec.disp par) r₂)
        have hm : 0 < m := lt_min hd1D hdD2
        refine ⟨ac.modeBThreshold (det2 0 r₁ r₂) m, ac.modeBThreshold_pos hd12 hm, ?_⟩
        intro _ s hs0 hs φ' fr hmatch
        have ht_le : s ^ 2 ≤ (ac.modeBThreshold (det2 0 r₁ r₂) m) ^ 2 := pow_le_pow_left₀ hs0.le hs 2
        have hcone : spec.HasOverlapConeMargin par (det2 0 r₁ r₂) m :=
          ⟨r₁, hr₁, r₂, hr₂, le_rfl, min_le_left _ _, min_le_right _ _⟩
        have hinter := ac.modeB_frames_overlap fr (sq_pos_of_pos hs0) hrim spec hd12 hm hcone ht_le
        exact ac.overlaps_of_frames_inter hmatch spec.hf_ne hinter
    · exact ⟨1, one_pos, fun h => absurd h hrim⟩
  let thresh : (Fin ac.C.n → Fin ac.C.n) → ℝ := fun par => (hper par).choose
  have hne : (Finset.univ : Finset (Fin ac.C.n → Fin ac.C.n)).Nonempty :=
    ⟨id, Finset.mem_univ _⟩
  let s₀ : ℝ := Finset.univ.inf' hne thresh
  have hs₀ : 0 < s₀ := (Finset.lt_inf'_iff hne).mpr fun par _ => (hper par).choose_spec.1
  refine ⟨s₀, hs₀, fun s hs0 hs => ⟨ac.exists_connected_development F s, fun φ ⟨hdev, hconn, hno⟩ => ?_⟩⟩
  obtain ⟨par, φ', fr, hrim, _, _, hno', hmatch⟩ :=
    ac.exists_frames_of_nonoverlapping F hs0 φ hdev hconn hno
  have hs_par : s ≤ thresh par := le_trans hs (Finset.inf'_le thresh (Finset.mem_univ par))
  exact hno' ((hper par).choose_spec.2 hrim hs0 hs_par fr hmatch)

/-- **Universal LRAT-to-`HasNoNet` Bridge (`asymptotic_cap_hasNoNet_of_lrat`):**
Given ANY `AsymptoticCap` `ac`, ANY orthonormal 3D frame `F`, ANY SAT valuation
`val : (Fin ac.C.n → Fin ac.C.n) → Nat → Bool`, packed clause database `G : Nat → Nat`,
`nInput : Nat`, and packed LRAT hints `ps : List Nat` certified by `Durer.Cert.checkR`:
if every rim-rooted spanning forest `par` with NO Mode A and NO Mode B witness satisfies
all `nInput` input clauses under `val par`, then there exists `s₀ > 0` such that
`HasNoNet (ac.capFaceFinsets F s)` for ALL `0 < s ≤ s₀`! -/
theorem asymptotic_cap_hasNoNet_of_lrat (F : CapFrame)
    (val : (Fin ac.C.n → Fin ac.C.n) → Nat → Bool)
    (G : Nat → Nat) (nInput : Nat) (ps : List Nat)
    (hcheck : Durer.Cert.checkR G nInput ps = true)
    (hempty : ∃ k < nInput + ps.length, G k = 0)
    (hinput : ∀ par : Fin ac.C.n → Fin ac.C.n, ac.C.IsRimForest par →
      (¬ ∃ x : Fin ac.C.n, ac.C.nRim ≤ x.val ∧ 0 < ac.edgeScoreLin par x) →
      (¬ ∃ spec : VertexFanSpec ac, spec.HasOverlapCone par) →
      ∀ j < nInput, Durer.Cert.ClauseTrue (val par) (Durer.Cert.clauseOf G j)) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → HasNoNet (ac.capFaceFinsets F s) := by
  apply ac.asymptotic_cap_hasNoNet_of_forest_witness F
  intro par hrim
  by_contra hnone
  push Not at hnone
  have hall := Durer.Cert.checkR_sound G ps nInput hcheck (hinput par hrim
    (fun ⟨x, hx, hs⟩ => not_le.mpr hs (hnone.1 x hx))
    (fun ⟨spec, hc⟩ => hnone.2 spec hc))
  obtain ⟨k, hk, hk0⟩ := hempty
  have hnil : Durer.Cert.clauseOf G k = [] := by
    unfold Durer.Cert.clauseOf; rw [hk0]; rfl
  have hct := hall k hk
  rw [hnil] at hct
  exact Durer.Cert.clauseTrue_nil hct

/-- Mode-A-only convenience specialization of `asymptotic_cap_hasNoNet_of_lrat`. -/
theorem asymptotic_cap_hasNoNet_of_lrat_modeA (F : CapFrame)
    (val : (Fin ac.C.n → Fin ac.C.n) → Nat → Bool)
    (G : Nat → Nat) (nInput : Nat) (ps : List Nat)
    (hcheck : Durer.Cert.checkR G nInput ps = true)
    (hempty : ∃ k < nInput + ps.length, G k = 0)
    (hinput : ∀ par : Fin ac.C.n → Fin ac.C.n, ac.C.IsRimForest par →
      (¬ ∃ x : Fin ac.C.n, ac.C.nRim ≤ x.val ∧ 0 < ac.edgeScoreLin par x) →
      ∀ j < nInput, Durer.Cert.ClauseTrue (val par) (Durer.Cert.clauseOf G j)) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → HasNoNet (ac.capFaceFinsets F s) :=
  ac.asymptotic_cap_hasNoNet_of_lrat F val G nInput ps hcheck hempty
    (fun par hrim hnoA _ => hinput par hrim hnoA)

end AsymptoticCap

/-! ## Section 3: Exact Rational (`ℚ`) Computable Layer for `decide +kernel` -/

/-- Exact rational 2D signed area `det2Q a b c`. -/
@[expose] def det2Q (a b c : ℚ × ℚ) : ℚ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Exact rational 2D dot product. -/
@[expose] def dot2Q (a b : ℚ × ℚ) : ℚ := a.1 * b.1 + a.2 * b.2

/-- Exact rational 2D subtraction. -/
@[expose] def sub2Q (a b : ℚ × ℚ) : ℚ × ℚ := (a.1 - b.1, a.2 - b.2)

/-- Exact rational 2D addition. -/
@[expose] def add2Q (a b : ℚ × ℚ) : ℚ × ℚ := (a.1 + b.1, a.2 + b.2)

/-- Exact rational 2D scalar multiplication. -/
@[expose] def smul2Q (c : ℚ) (a : ℚ × ℚ) : ℚ × ℚ := (c * a.1, c * a.2)

/-- Exact rational 90° CCW rotation `J(x, y) = (-y, x)`. -/
@[expose] def rot90Q (a : ℚ × ℚ) : ℚ × ℚ := (-a.2, a.1)

/-- Embed a rational pair `(x, y) : ℚ × ℚ` into `E2`. -/
@[expose] noncomputable def ratToE2 (p : ℚ × ℚ) : E2 := mkE2 (p.1 : ℝ) (p.2 : ℝ)

theorem ratToE2_inj : Function.Injective ratToE2 := by
  intro a b h
  have h0 : (a.1 : ℝ) = (b.1 : ℝ) := congrArg (fun v : E2 => v 0) h
  have h1 : (a.2 : ℝ) = (b.2 : ℝ) := congrArg (fun v : E2 => v 1) h
  exact Prod.ext (Rat.cast_injective h0) (Rat.cast_injective h1)

theorem det2_ratToE2 (a b c : ℚ × ℚ) :
    det2 (ratToE2 a) (ratToE2 b) (ratToE2 c) = (det2Q a b c : ℝ) := by
  unfold det2 det2Q ratToE2
  simp only [mkE2_apply_zero, mkE2_apply_one]
  push_cast; ring

theorem inner_ratToE2 (a b : ℚ × ℚ) :
    inner ℝ (ratToE2 a) (ratToE2 b) = (dot2Q a b : ℝ) := by
  rw [e2_inner]; unfold dot2Q ratToE2
  simp only [mkE2_apply_zero, mkE2_apply_one]
  push_cast; ring

theorem ratToE2_sub (a b : ℚ × ℚ) : ratToE2 (sub2Q a b) = ratToE2 a - ratToE2 b := by
  apply e2_ext <;> simp [ratToE2, sub2Q]

theorem ratToE2_add (a b : ℚ × ℚ) : ratToE2 (add2Q a b) = ratToE2 a + ratToE2 b := by
  apply e2_ext <;> simp [ratToE2, add2Q]

theorem ratToE2_smul (c : ℚ) (a : ℚ × ℚ) : ratToE2 (smul2Q c a) = (c : ℝ) • ratToE2 a := by
  apply e2_ext <;> simp [ratToE2, smul2Q]

theorem ratToE2_rot90 (a : ℚ × ℚ) : ratToE2 (rot90Q a) = rot90 (ratToE2 a) := by
  apply e2_ext <;> simp [ratToE2, rot90Q, rot90]

/-- Construct an `AsymptoticCap` directly from rational coordinates `(PQ, ZQ)` on any `CapComplex C`. -/
@[expose] noncomputable def ofRatCap (C : CapComplex)
    (PQ : Fin C.n → ℚ × ℚ) (ZQ : Fin C.n → ℚ)
    (hP_inj : Function.Injective PQ)
    (hface_pos : ∀ i : C.FaceIdx, 0 < det2Q (PQ C.faces[i].1) (PQ C.faces[i].2.1) (PQ C.faces[i].2.2))
    (hface_inj : ∀ i j : C.FaceIdx,
      ({C.faces[i].1, C.faces[i].2.1, C.faces[i].2.2} : Finset (Fin C.n)) =
      {C.faces[j].1, C.faces[j].2.1, C.faces[j].2.2} → i = j)
    (hshared : ∀ i j : C.FaceIdx, i ≠ j → ∀ u v : Fin C.n, u < v →
      edgeInFace (u, v) C.faces[i] → edgeInFace (u, v) C.faces[j] → (u, v) ∈ C.intEdges)
    (hopp : ∀ k : C.EdgeIdx,
      (hasDirEdge C.faces[C.face1 k] C.intEdges[k].1 C.intEdges[k].2 ∧
       hasDirEdge C.faces[C.face2 k] C.intEdges[k].2 C.intEdges[k].1) ∨
      (hasDirEdge C.faces[C.face1 k] C.intEdges[k].2 C.intEdges[k].1 ∧
       hasDirEdge C.faces[C.face2 k] C.intEdges[k].1 C.intEdges[k].2)) :
    AsymptoticCap where
  C := C
  P := fun v => ratToE2 (PQ v)
  Z := fun v => (ZQ v : ℝ)
  P_inj := fun _ _ h => hP_inj (ratToE2_inj h)
  face_pos := fun i => by rw [det2_ratToE2]; exact_mod_cast hface_pos i
  face_inj := hface_inj
  shared_is_intEdge := hshared
  edge_opp_orient := hopp

/-- Exact rational face gradient `gradQ` (matches `AsymptoticCap.grad` on `ofRatCap`). -/
@[expose] def gradQ (C : CapComplex) (PQ : Fin C.n → ℚ × ℚ) (ZQ : Fin C.n → ℚ)
    (i : C.FaceIdx) : ℚ × ℚ :=
  let f := C.faces[i]
  let pa := PQ f.1
  let pb := PQ f.2.1
  let pc := PQ f.2.2
  let d1x := pb.1 - pa.1
  let d1y := pb.2 - pa.2
  let d2x := pc.1 - pa.1
  let d2y := pc.2 - pa.2
  let dz1 := ZQ f.2.1 - ZQ f.1
  let dz2 := ZQ f.2.2 - ZQ f.1
  let D := det2Q pa pb pc
  ((dz1 * d2y - dz2 * d1y) / D, (d1x * dz2 - d2x * dz1) / D)

/-- Exact rational Gaussian curvature density `kappaQ` (matches `AsymptoticCap.kappa` on `ofRatCap`). -/
@[expose] def kappaQ (C : CapComplex) (PQ : Fin C.n → ℚ × ℚ) (ZQ : Fin C.n → ℚ)
    (leftF : Fin C.n → Fin C.n → C.FaceIdx) (z : Fin C.n) : ℚ :=
  let nbrs := Finset.univ.filter fun w : Fin C.n => primalAdj C.intEdges z w
  (1 / 2 : ℚ) * ∑ w ∈ nbrs, det2Q (0, 0) (gradQ C PQ ZQ (leftF w z)) (gradQ C PQ ZQ (leftF z w))

/-- Exact rational Mode A score for subtree finset `S` and cut edge `(x, p)`. -/
@[expose] def edgeScoreQ (C : CapComplex) (PQ : Fin C.n → ℚ × ℚ)
    (kap : Fin C.n → ℚ) (S : Finset (Fin C.n)) (x p : Fin C.n) : ℚ :=
  ∑ z ∈ S, kap z * dot2Q (sub2Q (PQ z) (PQ x)) (sub2Q (PQ p) (PQ x))

/-- Purely computable `Bool` 2-cross-product Mode B cone check on rational vectors! -/
@[expose] def checkModeBConeQ (u1 u2 v1 v2 D : ℚ × ℚ) : Bool :=
  let rays : List (ℚ × ℚ) := [u1, u2, (-v1.1, -v1.2), (-v2.1, -v2.2)]
  rays.any fun r1 => rays.any fun r2 =>
    decide (0 < det2Q (0, 0) r1 r2 ∧ 0 < det2Q (0, 0) r1 D ∧ 0 < det2Q (0, 0) D r2)

theorem grad_ofRatCap {C : CapComplex} {PQ : Fin C.n → ℚ × ℚ} {ZQ : Fin C.n → ℚ}
    {h1 h2 h3 h4 h5} (i : C.FaceIdx) :
    (ofRatCap C PQ ZQ h1 h2 h3 h4 h5).grad i = ratToE2 (gradQ C PQ ZQ i) := by
  unfold AsymptoticCap.grad gradQ ofRatCap
  apply e2_ext
  · simp only [ratToE2, mkE2_apply_zero, mkE2_apply_one, det2, det2Q]
    push_cast; rfl
  · simp only [ratToE2, mkE2_apply_zero, mkE2_apply_one, det2, det2Q]
    push_cast; rfl

theorem kappa_ofRatCap {C : CapComplex} {PQ : Fin C.n → ℚ × ℚ} {ZQ : Fin C.n → ℚ}
    {h1 h2 h3 h4 h5} (z : Fin C.n) :
    let ac := ofRatCap C PQ ZQ h1 h2 h3 h4 h5
    ac.kappa z = (kappaQ C PQ ZQ ac.leftFace z : ℝ) := by
  intro ac
  unfold AsymptoticCap.kappa kappaQ
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  have hL : ac.grad (ac.leftFace z w) = ratToE2 (gradQ C PQ ZQ (ac.leftFace z w)) := grad_ofRatCap _
  have hR : ac.grad (ac.rightFace z w) = ratToE2 (gradQ C PQ ZQ (ac.leftFace w z)) := grad_ofRatCap _
  have h0 : (0 : E2) = ratToE2 (0, 0) := by apply e2_ext <;> simp [ratToE2]
  rw [h0, hL, hR, det2_ratToE2]

theorem edgeScoreLin_ofRatCap {C : CapComplex} {PQ : Fin C.n → ℚ × ℚ} {ZQ : Fin C.n → ℚ}
    {h1 h2 h3 h4 h5} (par : Fin C.n → Fin C.n) (x : Fin C.n) :
    let ac := ofRatCap C PQ ZQ h1 h2 h3 h4 h5
    ac.edgeScoreLin par x =
      (edgeScoreQ C PQ (kappaQ C PQ ZQ ac.leftFace) (ac.subtree par x) x (par x) : ℝ) := by
  intro ac
  unfold AsymptoticCap.edgeScoreLin edgeScoreQ
  trans (∑ z ∈ ac.subtree par x,
      ((kappaQ C PQ ZQ ac.leftFace z * dot2Q (sub2Q (PQ z) (PQ x)) (sub2Q (PQ (par x)) (PQ x)) : ℚ) : ℝ))
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [Rat.cast_mul]
    congr 1
    · exact kappa_ofRatCap z
    · change inner ℝ (ratToE2 (PQ z) - ratToE2 (PQ x)) (ratToE2 (PQ (par x)) - ratToE2 (PQ x)) = _
      rw [← ratToE2_sub, ← ratToE2_sub, inner_ratToE2]
  · exact (Rat.cast_sum (ac.subtree par x) fun z =>
      kappaQ C PQ ZQ ac.leftFace z * dot2Q (sub2Q (PQ z) (PQ x)) (sub2Q (PQ (par x)) (PQ x))).symm

/-- Soundness of `checkModeBConeQ`: a `decide +kernel` check proves `spec.HasOverlapCone par`! -/
theorem hasOverlapCone_of_checkModeBConeQ {ac : AsymptoticCap} (spec : ac.VertexFanSpec)
    {par : Fin ac.C.n → Fin ac.C.n} {u1Q u2Q v1Q v2Q DQ : ℚ × ℚ}
    (hu1 : spec.u1 = ratToE2 u1Q) (hu2 : spec.u2 = ratToE2 u2Q)
    (hv1 : spec.v1 = ratToE2 v1Q) (hv2 : spec.v2 = ratToE2 v2Q)
    (hD : spec.disp par = ratToE2 DQ)
    (hc : checkModeBConeQ u1Q u2Q v1Q v2Q DQ = true) :
    spec.HasOverlapCone par := by
  unfold checkModeBConeQ at hc
  rw [List.any_eq_true] at hc
  obtain ⟨r1Q, hr1Q, hc2⟩ := hc
  rw [List.any_eq_true] at hc2
  obtain ⟨r2Q, hr2Q, hdec⟩ := hc2
  rw [decide_eq_true_eq] at hdec
  have hmem : ∀ rQ ∈ [u1Q, u2Q, (-v1Q.1, -v1Q.2), (-v2Q.1, -v2Q.2)], ratToE2 rQ ∈ spec.coneRays := by
    intro rQ hrQ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrQ
    simp only [AsymptoticCap.VertexFanSpec.coneRays, List.mem_cons, List.not_mem_nil, or_false]
    rcases hrQ with rfl | rfl | rfl | rfl
    · exact Or.inl hu1.symm
    · exact Or.inr (Or.inl hu2.symm)
    · refine Or.inr (Or.inr (Or.inl ?_))
      rw [hv1]; apply e2_ext <;> simp [ratToE2]
    · refine Or.inr (Or.inr (Or.inr ?_))
      rw [hv2]; apply e2_ext <;> simp [ratToE2]
  have h0 : (0 : E2) = ratToE2 (0, 0) := by apply e2_ext <;> simp [ratToE2]
  refine ⟨ratToE2 r1Q, hmem r1Q hr1Q, ratToE2 r2Q, hmem r2Q hr2Q, ?_, ?_, ?_⟩
  · rw [h0, det2_ratToE2]; exact_mod_cast hdec.1
  · rw [h0, hD, det2_ratToE2]; exact_mod_cast hdec.2.1
  · rw [h0, hD, det2_ratToE2]; exact_mod_cast hdec.2.2

/-! ## Section 4: 4-Cap Tetrahedron Bridge & Conjecture Refutation Corollaries -/

/-- **4-Cap Tetrahedron Pigeonhole Bridge:**
If a closed polyhedron's face set `F` partitions into 4 pairwise-disjoint nonempty caps `C 0 .. C 3`
sharing at most one hinged pair across each of the 6 inter-cap edges, and EACH cap `C k` has
no non-overlapping connected development (`∀ φ, ¬ IsNet (C k) φ`), then **`∀ φ, ¬ IsNet F φ`**! -/
theorem not_isNet_of_four_caps
    (F : Finset (Finset E3)) (C : Fin 4 → Finset (Finset E3))
    (hpart : F = Finset.univ.biUnion C)
    (hdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (C i) (C j))
    (hnonempty : ∀ i : Fin 4, (C i).Nonempty)
    (hedge : ∀ φ, ∀ i j : Fin 4, i < j →
      ∃ A B : Finset E3, ∀ a ∈ C i, ∀ b ∈ C j, Hinged φ a b → a = A ∧ b = B)
    (hcap_noNet : ∀ k : Fin 4, ∀ φ, ¬ IsNet (C k) φ) :
    ∀ φ, ¬ IsNet F φ := by
  intro φ ⟨hdev, hconn, hno⟩
  obtain ⟨k, hk_conn⟩ := tet_exists_connected_cap F C φ hpart hdisj hnonempty hconn (hedge φ)
  have hk_sub : C k ⊆ F := by
    rw [hpart]; exact Finset.subset_biUnion_of_mem C (Finset.mem_univ k)
  have hk_dev : IsDevelopment (C k) φ := fun T hT => hdev T (hk_sub hT)
  have hk_no : ¬ Overlaps (C k) φ := by
    rintro ⟨T, hT, T', hT', hne, hinter⟩
    exact hno ⟨T, hk_sub hT, T', hk_sub hT', hne, hinter⟩
  exact hcap_noNet k φ ⟨hk_dev, hk_conn, hk_no⟩

end Durer.Asymptotic

namespace Durer

/-- **Refutation of Dürer's Conjecture** from any strictly convex triangulated polyhedron with `HasNoNet`. -/
theorem not_durerConjecture_of_hasNoNet {S : Finset E3}
    (hpoly : IsTriangulatedPolytope S) (hno : HasNoNet (faces S)) :
    ¬ DurerConjecture := by
  intro h
  obtain ⟨φ, hφ⟩ := h S hpoly
  exact hno.2 φ hφ

/-- **Refutation of the Strong Flat Dürer Conjecture** from any fixed-axis squeezed polyhedron. -/
theorem not_strongFlatDurer_of_fixedAxis {S : Finset E3} {u : E3}
    (hpoly : IsTriangulatedPolytope S) (hu : ‖u‖ = 1)
    (hsq : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → HasNoNet (faces (squeezed S u s))) :
    ¬ StrongFlatDurer := by
  intro h
  obtain ⟨s₁, hs₁, hnet⟩ := h S hpoly u hu
  obtain ⟨s₀, hs₀, hno⟩ := hsq
  set s := min s₀ s₁
  have hs_pos : 0 < s := lt_min hs₀ hs₁
  obtain ⟨φ, hφ⟩ := hnet s hs_pos (min_le_right _ _)
  exact (hno s hs_pos (min_le_left _ _)).2 φ hφ

/-- **Refutation of the Flat Cap Uniform Conjecture** from arbitrarily flat open caps without nets. -/
theorem not_flatCapUniform_of_arbitrarilyFlatCap
    (harb : ∀ Φ : ℝ, 0 < Φ →
      ∃ (S : Finset E3) (n : E3) (c : ℝ),
        IsTriangulatedPolytope S ∧ ‖n‖ = 1 ∧ IsCap S n c ∧ TiltLT S n c Φ ∧
        HasNoNet (capFaces S n c)) :
    ¬ FlatCapUniform := by
  rintro ⟨Φ, hΦ, h⟩
  obtain ⟨S, n, c, hpoly, hn, hcap, htilt, hno⟩ := harb Φ hΦ
  obtain ⟨φ, hφ⟩ := h S n c hpoly hn hcap htilt
  exact hno.2 φ hφ

/-- **Refutation of the Flat Cap Squeeze Conjecture** from any squeezed convex cap without nets. -/
theorem not_flatCapSqueeze_of_cap {S : Finset E3} {n : E3} {c : ℝ}
    (hpoly : IsTriangulatedPolytope S) (hn : ‖n‖ = 1) (hcap : IsCap S n c)
    (hsq : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      HasNoNet (capFaces (squeezed S n s) n (s * c))) :
    ¬ FlatCapSqueeze := by
  intro h
  obtain ⟨s₁, hs₁, hnet⟩ := h S n c hpoly hn hcap
  obtain ⟨s₀, hs₀, hno⟩ := hsq
  set s := min s₀ s₁
  have hs_pos : 0 < s := lt_min hs₀ hs₁
  obtain ⟨φ, hφ⟩ := hnet s hs_pos (min_le_right _ _)
  exact (hno s hs_pos (min_le_left _ _)).2 φ hφ

/-- **Squeezed Cap Tilt Lemma:**
If every face `T ∈ capFaces S n c` has an outward supporting normal `ν` with strictly positive
vertical component `0 < ⟪ν, n⟫` (so `‖n‖ = 1` and `s > 0`), then for any target tilt angle `Φ > 0`,
there exists `s₁ > 0` such that for all `0 < s ≤ s₁`, every face image under `squeeze n s`
admits a unit outward normal within angle `< Φ` of `n`! -/
theorem tiltLT_of_squeeze_cap {S : Finset E3} {n : E3} {c : ℝ}
    (hn : ‖n‖ = 1)
    (hcap_eq : ∀ s : ℝ, 0 < s →
      capFaces (squeezed S n s) n (s * c) = (capFaces S n c).image (Finset.image (squeeze n s)))
    (hup : ∀ T ∈ capFaces S n c, ∃ (ν : E3) (b : ℝ),
      0 < inner ℝ ν n ∧ (∀ p ∈ T, inner ℝ ν p = b) ∧ (∀ p ∈ S, p ∉ T → inner ℝ ν p < b)) :
    ∀ Φ : ℝ, 0 < Φ → ∃ s₁ : ℝ, 0 < s₁ ∧ ∀ s : ℝ, 0 < s → s ≤ s₁ →
      TiltLT (squeezed S n s) n (s * c) Φ := by
  classical
  intro Φ hΦ
  -- For any `ν` with `α = ⟪ν, n⟫ > 0`, define the squeezed normal `ν_s = s • ν + ((1 - s) * α) • n`!
  -- Check: `⟪ν_s, squeeze n s x⟫ = s * ⟪ν, x⟫` identically!
  have hinner_sq : ∀ (ν x : E3) (s : ℝ),
      inner ℝ (s • ν + ((1 - s) * inner ℝ ν n) • n) (squeeze n s x) = s * inner ℝ ν x := by
    intro ν x s
    unfold squeeze
    rw [inner_sub_right, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
    have hcomm : inner ℝ n x = inner ℝ x n := real_inner_comm x n
    ring
  have hinner_n : ∀ (ν : E3) (s : ℝ),
      inner ℝ (s • ν + ((1 - s) * inner ℝ ν n) • n) n = inner ℝ ν n := by
    intro ν s
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
    ring
  have hnorm_sq : ∀ (ν : E3) (s : ℝ),
      ‖s • ν + ((1 - s) * inner ℝ ν n) • n‖ ^ 2 =
        inner ℝ ν n ^ 2 + s ^ 2 * (‖ν‖ ^ 2 - inner ℝ ν n ^ 2) := by
    intro ν s
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, hn, real_inner_smul_left, real_inner_smul_right]
    ring
  -- For any `s > 0`, `squeeze n s` is injective on `E3`.
  have hsq_inj : ∀ {s : ℝ}, 0 < s → Function.Injective (squeeze n s) := by
    intro s hs x y hxy
    have h1 : inner ℝ n (squeeze n s x) = s * inner ℝ n x := by
      unfold squeeze; rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]; ring
    have h2 : inner ℝ n (squeeze n s y) = s * inner ℝ n y := by
      unfold squeeze; rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]; ring
    have hnx : inner ℝ n x = inner ℝ n y := by
      have : s * inner ℝ n x = s * inner ℝ n y := by rw [← h1, ← h2, hxy]
      exact mul_left_cancel₀ hs.ne' this
    unfold squeeze at hxy
    rw [hnx] at hxy
    exact sub_left_inj.mp hxy
  -- Pick a target angle `φ = min Φ (π / 2) ∈ (0, π / 2]`, so `cos φ < 1`.
  set φ := min Φ (Real.pi / 2)
  have hφ_pos : 0 < φ := lt_min hΦ (by linarith [Real.pi_pos])
  have hφ_le_pi : φ ≤ Real.pi := le_trans (min_le_right _ _) (by linarith [Real.pi_pos])
  have hcos_lt1 : Real.cos φ < 1 := by
    have h1 : Real.cos φ < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hφ_pos.le, hφ_le_pi⟩ hφ_pos
    simpa using h1
  have hcos_nonneg : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], min_le_right _ _⟩
  have h1mcos : 0 < 1 - Real.cos φ ^ 2 := by nlinarith
  -- Per-face threshold `s_T > 0`.
  have hper : ∀ T : Finset E3, ∃ sT : ℝ, 0 < sT ∧
      (T ∈ capFaces S n c → ∀ s : ℝ, 0 < s → s ≤ sT →
        ∃ (ν' : E3) (b' : ℝ), ‖ν'‖ = 1 ∧
          (∀ p ∈ T.image (squeeze n s), inner ℝ ν' p = b') ∧
          (∀ p ∈ squeezed S n s, p ∉ T.image (squeeze n s) → inner ℝ ν' p < b') ∧
          InnerProductGeometry.angle ν' n < Φ) := by
    intro T
    by_cases hT : T ∈ capFaces S n c
    · obtain ⟨ν, b, hα, hTeq, hTlt⟩ := hup T hT
      set α := inner ℝ ν n
      set perp := ‖ν‖ ^ 2 - α ^ 2 + 1
      have hperp_pos : 0 < perp := by
        have hcs : α ^ 2 ≤ ‖ν‖ ^ 2 := by
          have := abs_real_inner_le_norm ν n
          rw [hn, mul_one] at this
          rw [← sq_abs α]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
        dsimp only [perp]; linarith
      set sT := Real.sqrt (α ^ 2 * (1 - Real.cos φ ^ 2) / (2 * perp))
      have hsT_pos : 0 < sT := Real.sqrt_pos.mpr (by positivity)
      refine ⟨sT, hsT_pos, fun _ s hs0 hs => ?_⟩
      set w := s • ν + ((1 - s) * α) • n
      have hw_n : inner ℝ w n = α := hinner_n ν s
      have hw_sq : ‖w‖ ^ 2 = α ^ 2 + s ^ 2 * (‖ν‖ ^ 2 - α ^ 2) := hnorm_sq ν s
      have hw_ge : α ^ 2 ≤ ‖w‖ ^ 2 := by
        have hcs : α ^ 2 ≤ ‖ν‖ ^ 2 := by
          have := abs_real_inner_le_norm ν n; rw [hn, mul_one] at this
          rw [← sq_abs α]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
        nlinarith [sq_nonneg s]
      have hw_pos : 0 < ‖w‖ := by nlinarith [norm_nonneg w]
      set ν' := ‖w‖⁻¹ • w
      set b' := ‖w‖⁻¹ * (s * b)
      refine ⟨ν', b', ?_, ?_, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
      · intro p hp
        obtain ⟨q, hqT, rfl⟩ := Finset.mem_image.mp hp
        dsimp only [ν', b']
        rw [real_inner_smul_left, hinner_sq, hTeq q hqT]
      · intro p hp hpnot
        obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hp
        have hqnot : q ∉ T := fun hqT => hpnot (Finset.mem_image_of_mem _ hqT)
        dsimp only [ν', b']
        rw [real_inner_smul_left, hinner_sq]
        exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (hTlt q hqS hqnot) hs0) (inv_pos.mpr hw_pos)
      · -- Show `angle ν' n < φ ≤ Φ` via `Real.cos φ < inner ν' n`!
        have hcos_gt : Real.cos φ < inner ℝ ν' n := by
          dsimp only [ν']
          rw [real_inner_smul_left, hw_n, inv_mul_eq_div, lt_div_iff₀ hw_pos]
          have hs2 : s ^ 2 ≤ α ^ 2 * (1 - Real.cos φ ^ 2) / (2 * perp) := by
            calc s ^ 2 ≤ sT ^ 2 := pow_le_pow_left₀ hs0.le hs 2
              _ = α ^ 2 * (1 - Real.cos φ ^ 2) / (2 * perp) := Real.sq_sqrt (by positivity)
          have hmul : s ^ 2 * perp ≤ α ^ 2 * (1 - Real.cos φ ^ 2) / 2 := by
            calc s ^ 2 * perp ≤ (α ^ 2 * (1 - Real.cos φ ^ 2) / (2 * perp)) * perp :=
                  mul_le_mul_of_nonneg_right hs2 hperp_pos.le
              _ = α ^ 2 * (1 - Real.cos φ ^ 2) / 2 := by field_simp [hperp_pos.ne']
          have hlt_sq : (Real.cos φ * ‖w‖) ^ 2 < α ^ 2 := by
            rw [mul_pow, hw_sq]
            have h1 : s ^ 2 * (‖ν‖ ^ 2 - α ^ 2) ≤ s ^ 2 * perp := by
              dsimp only [perp]; nlinarith [sq_nonneg s]
            have h2 : Real.cos φ ^ 2 ≤ 1 := by nlinarith
            nlinarith [sq_pos_of_pos hα]
          nlinarith [mul_nonneg hcos_nonneg hw_pos.le, hα]
        have hang_lt_φ : InnerProductGeometry.angle ν' n < φ := by
          unfold InnerProductGeometry.angle
          have hnorm1 : ‖ν'‖ = 1 := by
            dsimp only [ν']
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
          rw [hnorm1, hn, mul_one, div_one, ← Real.arccos_cos hφ_pos.le hφ_le_pi]
          exact Real.arccos_lt_arccos (Real.neg_one_le_cos φ) hcos_gt
            (by simpa [hnorm1, hn] using real_inner_le_norm ν' n)
        exact lt_of_lt_of_le hang_lt_φ (min_le_left _ _)
    · exact ⟨1, one_pos, fun h => absurd h hT⟩
  by_cases hemp : (capFaces S n c).Nonempty
  · let s₁ := (capFaces S n c).inf' hemp fun T => (hper T).choose
    have hs₁ : 0 < s₁ := (Finset.lt_inf'_iff hemp).mpr fun T _ => (hper T).choose_spec.1
    refine ⟨s₁, hs₁, fun s hs0 hs T' hT' => ?_⟩
    rw [hcap_eq s hs0] at hT'
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hT'
    exact (hper T).choose_spec.2 hT s hs0 (le_trans hs (Finset.inf'_le _ hT))
  · refine ⟨1, one_pos, fun s hs0 _ T' hT' => ?_⟩
    rw [hcap_eq s hs0] at hT'
    obtain ⟨T, hT, _⟩ := Finset.mem_image.mp hT'
    exact absurd ⟨T, hT⟩ hemp

/-- **Squeezed Open Cap Refutes `FlatCapUniform`:**
Any squeezed convex cap that remains a valid cap of a triangulated polytope with upward-pointing
cap normals and `HasNoNet` for all `0 < s ≤ s₀` refutes `FlatCapUniform`! -/
theorem not_flatCapUniform_of_squeezed_cap {S : Finset E3} {n : E3} {c : ℝ}
    (hn : ‖n‖ = 1)
    (hpoly : ∀ s : ℝ, 0 < s → IsTriangulatedPolytope (squeezed S n s))
    (hcap : ∀ s : ℝ, 0 < s → IsCap (squeezed S n s) n (s * c))
    (hcap_eq : ∀ s : ℝ, 0 < s →
      capFaces (squeezed S n s) n (s * c) = (capFaces S n c).image (Finset.image (squeeze n s)))
    (hup : ∀ T ∈ capFaces S n c, ∃ (ν : E3) (b : ℝ),
      0 < inner ℝ ν n ∧ (∀ p ∈ T, inner ℝ ν p = b) ∧ (∀ p ∈ S, p ∉ T → inner ℝ ν p < b))
    (hsq : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      HasNoNet (capFaces (squeezed S n s) n (s * c))) :
    ¬ FlatCapUniform := by
  apply not_flatCapUniform_of_arbitrarilyFlatCap
  intro Φ hΦ
  obtain ⟨s₀, hs₀, hno⟩ := hsq
  obtain ⟨s₁, hs₁, htilt⟩ := tiltLT_of_squeeze_cap hn hcap_eq hup Φ hΦ
  set s := min s₀ s₁
  have hs_pos : 0 < s := lt_min hs₀ hs₁
  exact ⟨squeezed S n s, n, s * c, hpoly s hs_pos, hn, hcap s hs_pos,
    htilt s hs_pos (min_le_right _ _), hno s hs_pos (min_le_left _ _)⟩

end Durer

end
