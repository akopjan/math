module

public import Durer.Lrat
public import Durer.Finite3DCapBridge.CapGeomCert

import Init.Data.Nat.Bitwise.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section

/-!
# Pure-Kernel Edge Clause Certificates & SAT/LRAT Cap Refutation Bridge

Connects `CapGeomCert` (`CapGeomSound`, `EdgeRefSound`), `RefUnfolding` (right-bank drift,
global fixed-point drift, fan fixed-point tightening, anti-wrapping), `CutTreeBuild`
(Theorem 1 rotation product), `Finite3DOverlap` (Theorem 3 linearization + 4 `Ival P` overlap
criteria), and `Durer.Cert` (pure-kernel LRAT refutation) to prove:

```lean
theorem cap_no_isNet_of_lrat : ∀ φ, ¬ IsNet (C.faceFinsets pts) φ
```

Also includes `ExtEdgeClauseCert` (`hinge_state_step_propagate` + `overlaps_of_ival_general_tri_witness`)
for reuse on extended-edge champions (e.g. `196v`).
-/

namespace Durer.Finite3DCapBridge

open Durer Durer.Interval Durer.Cert Durer.Finite3D

/-! ## 1. Auxiliary Interval & List Helpers -/

/-- Fast computable nodup checker for kernel evaluation. -/
@[expose] def listNodup {α : Type*} [BEq α] : List α → Bool
  | [] => true
  | a :: tl => !tl.contains a && listNodup tl

lemma nodup_of_listNodup {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, listNodup l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: tl, h => by
    simp only [listNodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_of_listNodup h.2⟩
    have hc := List.contains_iff_mem.mpr hm
    rw [h.1] at hc; exact Bool.false_ne_true hc

/-- Hull of `0` and an interval `I`: `⟨min 0 I.lo, max 0 I.hi⟩`. -/
@[expose] def hullZero {P : ℕ} (I : Ival P) : Ival P :=
  ⟨min 0 I.lo, max 0 I.hi⟩

lemma mem_hullZero_of_zero {P : ℕ} (I : Ival P) : Mem P 0 (hullZero I) := by
  refine ⟨?_, ?_⟩
  · have h : (min 0 I.lo : ℤ) ≤ 0 := min_le_left _ _
    have h' : ((min 0 I.lo : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h
    exact div_nonpos_of_nonpos_of_nonneg h' (scale_pos P).le
  · have h : (0 : ℤ) ≤ max 0 I.hi := le_max_left _ _
    have h' : (0 : ℝ) ≤ ((max 0 I.hi : ℤ) : ℝ) := by exact_mod_cast h
    exact div_nonneg h' (scale_pos P).le

lemma mem_hullZero_of_mem {P : ℕ} {x : ℝ} {I : Ival P} (hx : Mem P x I) :
    Mem P x (hullZero I) := by
  refine ⟨le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_right _ _)) (scale_pos P).le) hx.1,
    le_trans hx.2 (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right _ _)) (scale_pos P).le)⟩

/-- Lookup an entry in a `List (Fin n × ℤ)`, defaulting to `0`. -/
@[expose] def lookupInt {n : ℕ} : List (Fin n × ℤ) → Fin n → ℤ
  | [], _ => 0
  | (u, v) :: tl, x => if u == x then v else lookupInt tl x

/-- Symmetric lookup in an upper-triangular `dqPairs : List (Fin n × Fin n × ℤ)`. -/
@[expose] def lookupDq {n : ℕ} (pairs : List (Fin n × Fin n × ℤ)) (a b : Fin n) : ℤ :=
  if a == b then 0
  else
    let lo := if a.val < b.val then a else b
    let hi := if a.val < b.val then b else a
    match pairs.find? fun t => t.1 == lo && t.2.1 == hi with
    | some t => t.2.2
    | none => 0

/-- Maximum over a list of `ℤ`, starting from `acc`. -/
@[expose] def foldMaxInt (acc : ℤ) : List ℤ → ℤ
  | [] => acc
  | x :: xs => foldMaxInt (max acc x) xs

lemma le_foldMaxInt_acc (acc : ℤ) : ∀ l : List ℤ, acc ≤ foldMaxInt acc l
  | [] => le_rfl
  | x :: xs => le_trans (le_max_left acc x) (le_foldMaxInt_acc (max acc x) xs)

lemma le_foldMaxInt_mem : ∀ (l : List ℤ) (acc x : ℤ), x ∈ l → x ≤ foldMaxInt acc l
  | [], _, _, hx => by cases hx
  | a :: tl, acc, x, hx => by
    rcases List.mem_cons.mp hx with rfl | htl
    · exact le_trans (le_max_right acc x) (le_foldMaxInt_acc (max acc x) tl)
    · exact le_foldMaxInt_mem tl (max acc a) x htl

/-- Monotonicity of `(∑ f)^2 - ∑ f^2` for nonnegative `f` on `Finset`:
`(∑_{a ∈ s} f a)^2 - ∑_{a ∈ s} (f a)^2 ≤ (∑_{a ∈ t} f a)^2 - ∑_{a ∈ t} (f a)^2` when `s ⊆ t`. -/
lemma sum_sq_sub_sum_sq_mono {α : Type*} [DecidableEq α] {s t : Finset α} (hst : s ⊆ t)
    {f : α → ℝ} (hf : ∀ a ∈ t, 0 ≤ f a) :
    (∑ a ∈ s, f a) ^ 2 - ∑ a ∈ s, (f a) ^ 2 ≤ (∑ a ∈ t, f a) ^ 2 - ∑ a ∈ t, (f a) ^ 2 := by
  have hsplit : ∀ g : α → ℝ, ∑ a ∈ t, g a = (∑ a ∈ s, g a) + ∑ a ∈ t \ s, g a := fun g =>
    (Finset.sum_sdiff hst).symm.trans (add_comm _ _)
  rw [hsplit f, hsplit (fun a => (f a) ^ 2)]
  set A := ∑ a ∈ s, f a
  set B := ∑ a ∈ t \ s, f a
  have hA : 0 ≤ A := Finset.sum_nonneg fun a ha => hf a (hst ha)
  have hB : 0 ≤ B := Finset.sum_nonneg fun a ha => hf a (Finset.mem_sdiff.mp ha).1
  have hsq_le : ∑ a ∈ t \ s, (f a) ^ 2 ≤ B ^ 2 := by
    have haux : ∀ u : Finset α, (∀ a ∈ u, 0 ≤ f a) → ∑ a ∈ u, (f a) ^ 2 ≤ (∑ a ∈ u, f a) ^ 2 := by
      intro u
      refine Finset.induction_on u (by simp) ?_
      intro a u ha ih hu
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hfa : 0 ≤ f a := hu a (Finset.mem_insert_self a u)
      have hsu : 0 ≤ ∑ b ∈ u, f b := Finset.sum_nonneg fun b hb => hu b (Finset.mem_insert_of_mem hb)
      have hih := ih fun b hb => hu b (Finset.mem_insert_of_mem hb)
      nlinarith
    exact haux (t \ s) fun a ha => hf a (Finset.mem_sdiff.mp ha).1
  nlinarith

/-- Sum of `a ∈ L` (nodup) is bounded by sum over `barS` when `L.toFinset ⊆ barS` and terms are `≥ 0`. -/
lemma list_sum_le_of_sub {α : Type*} [DecidableEq α] (L barS : List α) (hL : L.Nodup) (hbar : barS.Nodup)
    (hsub : ∀ a ∈ L, a ∈ barS) {f : α → ℝ} (hf : ∀ a ∈ barS, 0 ≤ f a) :
    (L.map f).sum ≤ (barS.map f).sum := by
  rw [← List.sum_toFinset _ hL, ← List.sum_toFinset _ hbar]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => List.mem_toFinset.mpr (hsub a (List.mem_toFinset.mp ha)))
    (fun a ha _ => hf a (List.mem_toFinset.mp ha))

/-- Subset lower/upper enclosure of a sum `∑_{z ∈ L} f z` when `ins ⊆ L ⊆ barS` (all nodup). -/
lemma mem_subset_sumIval {P : ℕ} {α : Type*} [DecidableEq α]
    (L ins barS : List α) (hL : L.Nodup) (hbar : barS.Nodup)
    (hins_sub : ∀ z ∈ ins, z ∈ L) (hL_sub : ∀ z ∈ L, z ∈ barS)
    (f : α → ℝ) (I : α → Ival P) (hf : ∀ z ∈ barS, Mem P (f z) (I z)) :
    Mem P (L.map f).sum (sumIval (barS.map fun z => if ins.contains z then I z else hullZero (I z))) := by
  have hsum_eq : (L.map f).sum = (barS.map fun z => if z ∈ L then f z else 0).sum := by
    rw [← List.sum_toFinset _ hL, ← List.sum_toFinset _ hbar]
    rw [← Finset.sum_filter]
    have hfilt : barS.toFinset.filter (fun z => z ∈ L) = L.toFinset := by
      apply Finset.ext; intro z
      simp only [Finset.mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
      exact hL_sub z
    rw [hfilt]
  rw [hsum_eq]
  refine mem_sumIval (by simp) fun i hi => ?_
  simp only [List.length_map] at hi
  simp only [List.getElem_map]
  set z := barS[i]
  have hz_bar : z ∈ barS := List.getElem_mem hi
  by_cases hzi : ins.contains z = true
  · have hzL : z ∈ L := hins_sub z (List.contains_iff_mem.mp hzi)
    simp only [hzi, ↓reduceIte, hzL]
    exact hf z hz_bar
  · simp only [hzi, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hzL
    · exact mem_hullZero_of_mem (hf z hz_bar)
    · exact mem_hullZero_of_zero (I z)

/-! ## 2. Edge Overlap Criterion & Edge Clause Certificate Structures -/

/-- Which of the 4 exact `Ival P` overlap criteria certifies an edge clause. -/
inductive EdgeOverlapKind (P : ℕ) where
  | direct (t0 s0 : ℤ)
  | directAw (t0 : ℤ)
  | adapt (tc : ℤ)
  | base

/-- Optional fan fixed-point tightening witness on a subset `T ⊆ barS \ {x}` of fan spokes of `x`. -/
structure FanFpCert (P : ℕ) (C : CapComplex) where
  T : List (Fin C.n)
  M_try : List (Fin C.n × ℤ)

/-- Pure-kernel certificate for a single edge clause `(x, p, ins, outs)`. -/
structure EdgeClauseCert (P : ℕ) (C : CapComplex) where
  x : Fin C.n
  p : Fin C.n
  ins : List (Fin C.n)
  outs : List (Fin C.n)
  barS : List (Fin C.n)
  vacuous : Bool
  dqPairs : List (Fin C.n × Fin C.n × ℤ)
  useRb : Bool
  useGlob : Bool
  fanFp? : Option (FanFpCert P C)
  kind : EdgeOverlapKind P

/-- Compute right-bank drift bound `M_rb_hi` (so `M_rb z = M_rb_hi + S.δ0_hi z`) if valid. -/
@[expose] def computeRbBound {P : ℕ} (C : CapComplex) (G : CapGeomData P C)
    (S : EdgeRefSummary P C) (barS barS_no_x : List (Fin C.n))
    (dqPairs : List (Fin C.n × Fin C.n × ℤ)) : Option ℤ :=
  let intVerts := (List.finRange C.n).filter fun v => decide (C.nRim ≤ v.val)
  let inLocEdge (k : C.EdgeIdx) : Bool :=
    let e := C.intEdges[k]
    (barS.contains e.1 || barS.contains e.2) &&
    !((e.1 == S.x && e.2 == S.p) || (e.1 == S.p && e.2 == S.x))
  let Ω_loc_I := sumIval (intVerts.map fun w =>
    let cnt := ((S.f0Paths w).filter inLocEdge).length
    Ival.scaleNat cnt (G.K_I w))
  let Θ_S_I := sumIval (barS_no_x.map fun w => G.K_I w)
  let halfΩ := Ω_loc_I.divNat 2
  if decide (0 ≤ Ω_loc_I.lo ∧ Ω_loc_I.hi ≤ G.piI.lo ∧ 2 * halfΩ.hi ≤ G.piI.lo ∧
      0 ≤ Θ_S_I.lo ∧ 2 * Θ_S_I.hi < pow2 P) then
    let sinHalfΩ := Ival.scaleNat 2 (halfΩ.sinOnHalfPi G.m)
    let adjInt (u v : Fin C.n) : Bool :=
      C.intEdges.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)
    let bEdge (w : Fin C.n) : ℤ :=
      foldMaxInt 0 ((barS.filter fun q => adjInt w q).map fun q => (sinHalfΩ.mul (G.dist3I w q)).hi)
    let e_edge : ℤ := (barS_no_x.map bEdge).sum
    let e_d0 : ℤ := (barS.map fun u => 2 * S.δ0_hi u).sum
    let dJump (w : Fin C.n) : ℤ :=
      foldMaxInt 0 (barS.map fun u => lookupDq dqPairs w u + S.δ0_hi w + S.δ0_hi u)
    let e_jump_I := sumIval (barS_no_x.map fun w => (G.K_I w).mul (Ival.pt P (dJump w)))
    let num_I := Ival.pt P (e_edge + e_d0 + e_jump_I.hi)
    let den_I := (Ival.one P).sub (Ival.scaleNat 2 Θ_S_I)
    let m_rb := (num_I.div den_I).hi
    if decide (0 ≤ m_rb) then some m_rb else none
  else none

/-- Pure-kernel check for optional fan fixed-point tightening witness on `ffp.T ⊆ barS_no_x`. -/
@[expose] def checkFanFp {P : ℕ} (C : CapComplex) (FD : CapFanData C) (G : CapGeomData P C)
    (x p : Fin C.n) (barS_no_x : List (Fin C.n)) (dqPairs : List (Fin C.n × Fin C.n × ℤ))
    (M_init : Fin C.n → ℤ) (ffp : FanFpCert P C) : Bool :=
  let rotX := rotateAfter (FD.cwFan x) p
  let M_cand (z : Fin C.n) : ℤ :=
    if ffp.T.contains z then lookupInt ffp.M_try z else max 1 (M_init z)
  listNodup ffp.T &&
  ffp.T.all (fun z => barS_no_x.contains z && rotX.contains z) &&
  ffp.T.all (fun z =>
    let mz := lookupInt ffp.M_try z
    let others := barS_no_x.filter fun w => w != z
    let th_o_I := sumIval (others.map fun w => G.K_I w)
    let th_o_hi := th_o_I.hi
    let c1 := (Ival.pt P (pow2 P + th_o_hi)).mul ((G.K_I z).mul (Ival.pt P mz))
    let s_o := sumIval (others.map fun w =>
      (G.K_I w).mul (Ival.pt P (lookupDq dqPairs w z + M_cand w)))
    let c2 := (Ival.pt P (2 * pow2 P + th_o_hi)).mul s_o
    decide (0 ≤ th_o_I.lo ∧ 0 < mz ∧ (c1.add c2).hi < mz))

/-- Pure-kernel Theorem 3 linearization error `e_tot_hi = min erot1 erot2 + epos` (0 if `barS_no_x = []`). -/
@[expose] def computeEtot {P : ℕ} (C : CapComplex) (G : CapGeomData P C) (S : EdgeRefSummary P C)
    (barS_no_x : List (Fin C.n)) (M_final : Fin C.n → ℤ) : ℤ :=
  if barS_no_x.isEmpty then 0
  else
    let Θ_no_x := sumIval (barS_no_x.map fun z => G.K_I z)
    let epos_I := sumIval (barS_no_x.map fun z => (G.twoSinHalfK_I z).mul (Ival.pt P (M_final z)))
    let Rmax : ℤ := foldMaxInt 0 (barS_no_x.map fun z => S.piNorm_hi z + M_final z)
    let sumKsq_I := sumIval (barS_no_x.map fun z => (G.K_I z).sq)
    let erot1_I := ((Θ_no_x.sq.sub sumKsq_I).divNat 2).mul (Ival.pt P Rmax)
    let erot2Ok := barS_no_x.all fun z =>
      let rem := (Ival.pt P Θ_no_x.hi).sub (G.K_I z)
      let halfRem := rem.divNat 2
      decide (0 ≤ rem.lo ∧ 2 * halfRem.hi ≤ G.piI.lo)
    let erot2_I := sumIval (barS_no_x.map fun z =>
      let rem := (Ival.pt P Θ_no_x.hi).sub (G.K_I z)
      let s2 := Ival.scaleNat 2 ((rem.divNat 2).sinOnHalfPi G.m)
      ((G.twoSinHalfK_I z).mul s2).mul (Ival.pt P (S.piNorm_hi z + M_final z)))
    let erot_hi : ℤ := if erot2Ok then min erot1_I.hi erot2_I.hi else erot1_I.hi
    max 0 erot_hi + max 0 epos_I.hi

/-- Pure-kernel dispatch of the 4 overlap criteria (`direct`, `directAw`, `adapt`, `base`). -/
@[expose] def checkEdgeOverlapKind {P : ℕ} (C : CapComplex) (G : CapGeomData P C) (S : EdgeRefSummary P C)
    (barS_no_x ins : List (Fin C.n)) (th_I dx_I dp_I : Ival P) (e_tot_hi : ℤ)
    (kind : EdgeOverlapKind P) : Bool :=
  match kind with
  | .direct t0 s0 =>
    checkEdgeWitnessIval G.m G.piI S.L_I S.aR_I S.hR_I S.aL_I S.hL_I th_I dx_I dp_I (Ival.pt P t0) (Ival.pt P s0)
  | .directAw t0 =>
    let t0_I := Ival.pt P t0
    let u := t0_I.mul S.L_I
    let yj_I := ((u.mul (G.K_I S.x)).add (Ival.pt P e_tot_hi)).add
      (sumIval (barS_no_x.map fun z =>
        let cz := (u.mul (G.K_I z)).sub (S.dpEx_I z)
        if ins.contains z then cz else hullZero cz))
    checkEdgeWitnessAntiwrapIval G.m G.piI S.L_I S.aR_I S.hR_I S.hL_I th_I dx_I dp_I t0_I yj_I.hi
  | .adapt tc =>
    checkAdaptiveCrossingIval G.m G.piI S.L_I S.aR_I S.hR_I S.hL_I th_I dx_I dp_I (Ival.pt P tc)
  | .base =>
    let sinHi := sinPt P G.m th_I.hi
    let sinLo := sinPt P G.m th_I.lo
    let cosHi := cosPt P G.m th_I.hi
    let cosLo := cosPt P G.m th_I.lo
    let cotMin := cosHi.div sinHi
    let cotMax := cosLo.div sinLo
    let c_lo := cotMin.lo
    let c_hi := cotMax.hi
    let xs_lo_sum := sumIval (barS_no_x.map fun z =>
      let wz := (S.dxEx_I z).add ((Ival.pt P c_lo).mul (S.dpEx_I z))
      if ins.contains z then wz else hullZero wz)
    let xs_hi_sum := sumIval (barS_no_x.map fun z =>
      let wz := (S.dxEx_I z).add ((Ival.pt P c_hi).mul (S.dpEx_I z))
      if ins.contains z then wz else hullZero wz)
    let err_lo := (Ival.pt P e_tot_hi).mul (Ival.pt P (pow2 P + c_lo))
    let err_hi := (Ival.pt P e_tot_hi).mul (Ival.pt P (pow2 P + c_hi))
    let xs_I : Ival P := ⟨(xs_lo_sum.sub err_lo).lo, (xs_hi_sum.add err_hi).hi⟩
    decide (0 < sinHi.lo ∧ 0 < sinLo.lo ∧ 0 ≤ c_lo ∧ 0 ≤ c_hi) &&
    checkBaseCrossingIval G.m G.piI S.L_I S.hR_I S.hL_I th_I dp_I xs_I

/-- Pure-kernel checker for a single `EdgeClauseCert` (zero `Nat.sqrt`). -/
@[expose] def checkEdgeClauseCert {P : ℕ} (C : CapComplex) (FD : CapFanData C)
    (G : CapGeomData P C) (S : EdgeRefSummary P C) (cert : EdgeClauseCert P C) : Bool :=
  let barS := cert.barS
  let barS_no_x := barS.filter fun v => v != S.x
  let basicOk :=
    (cert.x == S.x) && (cert.p == S.p) &&
    listNodup cert.ins && listNodup barS && barS.contains S.x &&
    barS.all (fun v => decide (C.nRim ≤ v.val)) &&
    barS.all (fun v => (FD.cwFan v).all fun u =>
      decide (u.val < C.nRim ∨ u == S.p ∨ u == S.x ∨ cert.outs.contains u ∨ barS.contains u))
  if !basicOk then false
  else if cert.vacuous then
    cert.ins.any fun z => (z == S.x) || cert.outs.contains z || !barS.contains z
  else
    let insOk := cert.ins.all fun z => (z != S.x) && barS.contains z
    let dqOk :=
      if cert.useRb || cert.fanFp?.isSome then
        barS_no_x.all fun w =>
          barS.all fun u =>
            if w == u then true
            else
              let d := lookupDq cert.dqPairs w u
              decide (0 ≤ d) && checkDist2Le (S.q0_I w) (S.q0_I u) d
      else true
    let rbOpt : Option ℤ :=
      if cert.useRb then computeRbBound C G S barS barS_no_x cert.dqPairs else none
    let rbValid : Bool := if cert.useRb then rbOpt.isSome else true
    let globValid : Bool := if cert.useGlob then S.M_glob_hi?.isSome else true
    let hasBound : Bool := barS_no_x.isEmpty || cert.useRb || cert.useGlob
    let M_init (z : Fin C.n) : ℤ :=
      match rbOpt, (if cert.useGlob then S.M_glob_hi? else none) with
      | some m_rb, some m_g => min (m_rb + S.δ0_hi z) (m_g z)
      | some m_rb, none => m_rb + S.δ0_hi z
      | none, some m_g => m_g z
      | none, none => 0
    let initNonneg : Bool := barS_no_x.all fun z => decide (0 ≤ M_init z)
    let fanFpOk : Bool :=
      match cert.fanFp? with
      | none => true
      | some ffp => checkFanFp C FD G S.x S.p barS_no_x cert.dqPairs M_init ffp
    let M_final (z : Fin C.n) : ℤ :=
      match cert.fanFp? with
      | none => M_init z
      | some ffp =>
        if ffp.T.contains z then lookupInt ffp.M_try z else max 1 (M_init z)
    let Θ_no_x := sumIval (barS_no_x.map fun z => G.K_I z)
    let halfΘ := Θ_no_x.divNat 2
    let thetaOk := decide (0 ≤ Θ_no_x.lo ∧ Θ_no_x.hi ≤ G.piI.lo ∧ 2 * halfΘ.hi ≤ G.piI.lo)
    let e_tot_hi := computeEtot C G S barS_no_x M_final
    let th_lo_I := (G.K_I S.x).add (sumIval (cert.ins.map fun z => G.K_I z))
    let th_hi_I := (G.K_I S.x).add Θ_no_x
    let th_I : Ival P := ⟨th_lo_I.lo, th_hi_I.hi⟩
    let dx_sum_I := sumIval (barS_no_x.map fun z =>
      if cert.ins.contains z then S.dxEx_I z else hullZero (S.dxEx_I z))
    let dp_sum_I := sumIval (barS_no_x.map fun z =>
      if cert.ins.contains z then S.dpEx_I z else hullZero (S.dpEx_I z))
    let dx_I := dx_sum_I.add ⟨-e_tot_hi, e_tot_hi⟩
    let dp_I := dp_sum_I.add ⟨-e_tot_hi, e_tot_hi⟩
    let ovOk := checkEdgeOverlapKind C G S barS_no_x cert.ins th_I dx_I dp_I e_tot_hi cert.kind
    insOk && dqOk && rbValid && globValid && hasBound && initNonneg && fanFpOk && thetaOk && ovOk

/-! ## 3. Soundness of `checkEdgeClauseCert` -/

/-- `barS` closure lemma: if `x ∈ barS` and every interior neighbor of `barS` outside `outs ∪ {p, x}`
lies in `barS`, then every `z ∈ S_x` (under `par x = p`, `S_x \ {x}` disjoint from `outs`) lies in `barS`. -/
lemma isAncestor_mem_barS {C : CapComplex} {FD : CapFanData C} (hFD : checkCapFanData C FD = true)
    {par : Fin C.n → Fin C.n} (hrim : C.IsRimForest par)
    {x p : Fin C.n} (hx : C.nRim ≤ x.val) (hpx : par x = p)
    {outs barS : List (Fin C.n)}
    (hx_bar : x ∈ barS)
    (houts : ∀ u ∈ outs, ¬ (FinGraph.IsAncestor C.rimVerts par x u ∧ u ≠ x))
    (hclosed : ∀ v ∈ barS, ∀ u ∈ FD.cwFan v,
      u.val < C.nRim ∨ u = p ∨ u = x ∨ u ∈ outs ∨ u ∈ barS) :
    ∀ z : Fin C.n, FinGraph.IsAncestor C.rimVerts par x z → z ∈ barS := by
  have hFDspec := checkCapFanData_spec hFD
  intro z hanc
  refine Relation.ReflTransGen.head_induction_on hanc hx_bar ?_
  intro w u hwu hux ih
  -- `hwu : w ∉ C.rimVerts ∧ u = par w` and `hux : IsAncestor x u` (with `ih : u ∈ barS`)!
  obtain ⟨hw_not_rim, hpw⟩ := hwu
  have hw_int : C.nRim ≤ w.val := by
    simp only [CapComplex.rimVerts, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hw_not_rim
    exact hw_not_rim
  have hu_int : C.nRim ≤ u.val := isAncestor_int_of_int hrim hx hux
  have hadj : primalAdj C.intEdges u w := by
    have h1 := hrim.2.1 w hw_int
    rw [← hpw] at h1
    rcases h1 with h | h; exact Or.inr h; exact Or.inl h
  have hw_fan : w ∈ FD.cwFan u := ((hFDspec.1 u hu_int).2.2.1 w).mpr hadj
  have hw_anc : FinGraph.IsAncestor C.rimVerts par x w := Relation.ReflTransGen.head ⟨hw_not_rim, hpw⟩ hux
  have hw_ne_x : w ≠ x := by
    intro heq; subst heq
    have hd1 := isAncestor_depth_le hrim hux
    have hd2 := forestDepth_par hrim hw_int
    rw [← hpw] at hd2; omega
  have hw_ne_p : w ≠ p := by
    intro heq; subst heq
    have hd1 := isAncestor_depth_le hrim hw_anc
    have hd2 := forestDepth_par hrim hx
    rw [hpx] at hd2; omega
  rcases hclosed u ih w hw_fan with h1 | h2 | h3 | h4 | h5
  · omega
  · exact absurd h2 hw_ne_p
  · exact absurd h3 hw_ne_x
  · exact absurd ⟨hw_anc, hw_ne_x⟩ (houts w h4)
  · exact h5

/-- Coordinate-wise `sumRotDisp` identity matching `dxEx` and `dpEx`. -/
lemma sumRotDisp_coords (L : List (E2 × ℝ)) :
    (sumRotDisp L) 0 = (L.map fun uk => (1 - Real.cos uk.2) * (uk.1 0) + Real.sin uk.2 * (uk.1 1)).sum ∧
    -((sumRotDisp L) 1) = (L.map fun uk => Real.sin uk.2 * (uk.1 0) - (1 - Real.cos uk.2) * (uk.1 1)).sum := by
  induction L with
  | nil => simp [sumRotDisp]
  | cons uk tl ih =>
    have hcons : sumRotDisp (uk :: tl) = rotDisp uk.1 uk.2 + sumRotDisp tl := rfl
    rw [hcons]
    simp only [List.map_cons, List.sum_cons, PiLp.add_apply, rotDisp_zero_coord, rotDisp_one_coord]
    constructor <;> linarith [ih.1, ih.2]

private lemma computeRbBound_sound {P : ℕ}
    (C : CapComplex) (FD : CapFanData C) (hFD : checkCapFanData C FD = true)
    (pts : Fin C.n → E3) (G : CapGeomData P C) (hG : CapGeomSound C FD pts G)
    (S : EdgeRefSummary P C)
    {φ' : Finset E3 → E3 → E2} {par : Fin C.n → Fin C.n} {Tstar : Finset C.EdgeIdx}
    (hdev' : IsDevelopment (C.faceFinsets pts) φ')
    (hno' : ¬ Overlaps (C.faceFinsets pts) φ')
    (hpos_all' : ∀ fi : C.FaceIdx, 0 < det2 (φ' (C.faceFinset pts fi) (pts C.faces[fi].1))
      (φ' (C.faceFinset pts fi) (pts C.faces[fi].2.1))
      (φ' (C.faceFinset pts fi) (pts C.faces[fi].2.2)))
    (hrim : C.IsRimForest par) (hTconn : C.dualGraph.Connected Tstar)
    (hhinged' : ∀ k ∈ Tstar, Hinged φ' (C.faceFinset pts (C.face1 k)) (C.faceFinset pts (C.face2 k)))
    (hcompl : ∀ k : C.EdgeIdx, k ∉ Tstar ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1)
    (hdual : ∀ (u : Fin C.n), C.nRim ≤ u.val → ∀ (k₀ : C.EdgeIdx),
      (C.intEdges[k₀] = (u, par u) ∨ C.intEdges[k₀] = (par u, u)) →
      ∀ (P : List C.EdgeIdx), C.dualGraph.IsTrail Tstar (C.face1 k₀) (C.face2 k₀) P →
      ∀ k ∈ Tstar,
        (k ∈ P ↔
          (FinGraph.IsAncestor C.rimVerts par u C.intEdges[k].1 ↔
            ¬ FinGraph.IsAncestor C.rimVerts par u C.intEdges[k].2)))
    {par0 : Fin C.n → Fin C.n} (hrim0 : C.IsRimForest par0)
    {U0 : C.FaceIdx → Fin C.n → E2} (hU0_ref : IsRefUnfolding C FD pts par0 U0)
    (hx_int : C.nRim ≤ S.x.val) (hpar_x : par S.x = S.p)
    (hfR_def : FD.dirEdgeFace S.p S.x = some S.fR)
    (hanchor' : ∀ v : Fin C.n, memFace v C.faces[S.fR] → φ' (C.faceFinset pts S.fR) (pts v) = U0 S.fR v)
    {q0 : Fin C.n → E2}
    (hδ0_nn : ∀ v : Fin C.n, C.nRim ≤ v.val → 0 ≤ S.δ0_hi v)
    (hδ0_le : ∀ v : Fin C.n, C.nRim ≤ v.val → ∀ fi : C.FaceIdx, memFace v C.faces[fi] →
      ‖U0 fi v - q0 v‖ ≤ (S.δ0_hi v : ℝ) / (2 : ℝ) ^ P)
    (hf0_spec : ∀ w : Fin C.n, C.nRim ≤ w.val → ∀ k : C.EdgeIdx, isCutEdgeOnPath C par0 w k → k ∈ S.f0Paths w)
    {barS : List (Fin C.n)} {dqPairs : List (Fin C.n × Fin C.n × ℤ)}
    (hbar_nd : barS.Nodup) (hx_bar : S.x ∈ barS)
    (hbar_int : ∀ v ∈ barS, C.nRim ≤ v.val)
    (hbarS_sub : ∀ z : Fin C.n, FinGraph.IsAncestor C.rimVerts par S.x z → z ∈ barS)
    (hdq_valid : ∀ w ∈ barS.filter (fun v => v != S.x), ∀ u ∈ barS,
      ‖q0 w - q0 u‖ ≤ (lookupDq dqPairs w u : ℝ) / (2 : ℝ) ^ P)
    {m_rb : ℤ}
    (hrbEq : computeRbBound C G S barS (barS.filter fun v => v != S.x) dqPairs = some m_rb) :
    ∀ z : Fin C.n, FinGraph.IsAncestor C.rimVerts par S.x z → z ≠ S.x →
      ‖uPreOf C FD pts φ' par z - q0 z‖ ≤ ((m_rb + S.δ0_hi z : ℤ) : ℝ) / (2 : ℝ) ^ P := by
  classical
  let barS_no_x := barS.filter fun v => v != S.x
  have hbar_no_x_nd : barS_no_x.Nodup := hbar_nd.filter _
  have hbar_no_x_fin : barS_no_x.toFinset = barS.toFinset.erase S.x := by
    apply Finset.ext; intro v; simp [barS_no_x, bne_iff_ne, and_comm]
  let dqR : Fin C.n → Fin C.n → ℝ := fun w u =>
    if w ∈ barS_no_x ∧ u ∈ barS then (lookupDq dqPairs w u : ℝ) / (2 : ℝ) ^ P else ‖q0 w - q0 u‖
  intro z hanc hne
  unfold computeRbBound at hrbEq
  dsimp only at hrbEq
  split_ifs at hrbEq with hcond hm_nn
  · have hm_eq := Option.some.inj hrbEq
    simp only [decide_eq_true_eq] at hcond hm_nn
    obtain ⟨hΩ_lo, hΩ_pi, hhalfΩ_pi, hΘ_lo, hΘ_half⟩ := hcond
    let intList := (List.finRange C.n).filter fun v => decide (C.nRim ≤ v.val)
    let intFin : Finset (Fin C.n) := Finset.univ.filter fun v : Fin C.n => C.nRim ≤ v.val
    have hintList_nd : intList.Nodup := (List.nodup_finRange C.n).filter _
    have hintList_fin : intList.toFinset = intFin := by
      apply Finset.ext; intro v; simp [intList, intFin]
    let inLocEdge (k : C.EdgeIdx) : Bool :=
      let e := C.intEdges[k]
      (barS.contains e.1 || barS.contains e.2) &&
      !((e.1 == S.x && e.2 == S.p) || (e.1 == S.p && e.2 == S.x))
    let Ω_loc_I := sumIval (intList.map fun w =>
      Ival.scaleNat ((S.f0Paths w).filter inLocEdge).length (G.K_I w))
    let Θ_S_I := sumIval (barS_no_x.map fun w => G.K_I w)
    have hΩ_m : Mem P (intList.map fun w =>
        (((S.f0Paths w).filter inLocEdge).length : ℝ) * vertexDefect FD.cwFan pts w).sum Ω_loc_I := by
      refine mem_sumIval (by simp) fun i hi => ?_
      simp only [List.length_map] at hi
      have hw_int : C.nRim ≤ intList[i].val := by
        have := (List.mem_filter.mp (List.getElem_mem hi)).2; simpa using this
      simpa using (hG.hK_mem intList[i] hw_int).scaleNat _
    have hΩ_ge : ∑ w ∈ intFin,
        ((Finset.univ.filter (fun k : C.EdgeIdx =>
          (C.intEdges[k].1 ∈ barS.toFinset ∨ C.intEdges[k].2 ∈ barS.toFinset) ∧
          ¬ (C.intEdges[k] = (S.x, S.p) ∨ C.intEdges[k] = (S.p, S.x)) ∧
          isCutEdgeOnPath C par0 w k)).card : ℝ) * vertexDefect FD.cwFan pts w ≤
        (Ω_loc_I.hi : ℝ) / (2 : ℝ) ^ P := by
      refine le_trans ?_ hΩ_m.2
      rw [← List.sum_toFinset _ hintList_nd, hintList_fin]
      apply Finset.sum_le_sum; intro w hw
      have hw_int : C.nRim ≤ w.val := (Finset.mem_filter.mp hw).2
      apply mul_le_mul_of_nonneg_right _ (hG.hK_nn w hw_int)
      exact_mod_cast le_trans (Finset.card_le_card (s := Finset.univ.filter _)
        (t := ((S.f0Paths w).filter inLocEdge).toFinset) (fun k hk => by
          rcases (Finset.mem_filter.mp hk).2 with ⟨h1, h2, h3⟩
          refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hf0_spec w hw_int k h3, ?_⟩)
          dsimp only [inLocEdge]
          simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, Bool.not_eq_true',
            Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          refine ⟨by simpa using h1, ?_, ?_⟩
          · by_cases ha : C.intEdges[k].1 = S.x
            · right; intro hb; exact h2 (Or.inl (Prod.ext ha hb))
            · left; exact ha
          · by_cases ha : C.intEdges[k].1 = S.p
            · right; intro hb; exact h2 (Or.inr (Prod.ext ha hb))
            · left; exact ha))
        (List.toFinset_card_le _)
    have hΩ_pi_R : (Ω_loc_I.hi : ℝ) / (2 : ℝ) ^ P ≤ Real.pi :=
      le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hΩ_pi) (scale_pos P).le) hG.hpi.1
    have hΘ_m : Mem P (∑ w ∈ barS.toFinset.erase S.x, vertexDefect FD.cwFan pts w) Θ_S_I := by
      rw [← hbar_no_x_fin, List.sum_toFinset _ hbar_no_x_nd]
      refine mem_sumIval (by simp) fun i hi => ?_
      simp only [List.length_map] at hi
      have hw_int : C.nRim ≤ barS_no_x[i].val := hbar_int _ (List.mem_filter.mp (List.getElem_mem hi)).1
      simpa using hG.hK_mem barS_no_x[i] hw_int
    have hΘ_nn_R : 0 ≤ (Θ_S_I.hi : ℝ) / (2 : ℝ) ^ P :=
      div_nonneg (by exact_mod_cast le_trans hΘ_lo hΘ_m.lo_le_hi) (scale_pos P).le
    have hΘ_half_R : 2 * ((Θ_S_I.hi : ℝ) / (2 : ℝ) ^ P) < 1 := by
      have h1 : (2 * Θ_S_I.hi : ℝ) < (pow2 P : ℝ) := by exact_mod_cast hΘ_half
      rw [pow2_eq] at h1
      have h2 := div_lt_div_of_pos_right h1 (scale_pos P)
      rw [div_self (scale_pos P).ne'] at h2
      linarith [show (2 * (Θ_S_I.hi : ℝ)) / (2 : ℝ) ^ P = 2 * ((Θ_S_I.hi : ℝ) / (2 : ℝ) ^ P) by ring]
    let sinHalfΩ := Ival.scaleNat 2 ((Ω_loc_I.divNat 2).sinOnHalfPi G.m)
    have hsinHalfΩ_m : Mem P (2 * Real.sin (((Ω_loc_I.hi : ℝ) / (2 : ℝ) ^ P) / 2)) sinHalfΩ := by
      have hhi_m : Mem P ((Ω_loc_I.hi : ℝ) / (2 : ℝ) ^ P) Ω_loc_I :=
        ⟨div_le_div_of_nonneg_right (Int.cast_le.mpr hΩ_m.lo_le_hi) (scale_pos P).le, le_rfl⟩
      have hhalf_m : Mem P (((Ω_loc_I.hi : ℝ) / (2 : ℝ) ^ P) / 2) (Ω_loc_I.divNat 2) := by
        simpa using hhi_m.divNat (by norm_num : 0 < 2)
      have hhalf_lo : 0 ≤ (Ω_loc_I.divNat 2).lo := by
        unfold Ival.divNat fdiv; exact Int.ediv_nonneg hΩ_lo (by norm_num)
      have hhalf_le := hhalf_m.lo_le_hi
      simpa [sinHalfΩ] using (hhalf_m.sinOnHalfPi G.m hG.hpi (by linarith [hhalf_lo, hhalf_le, hhalfΩ_pi]) hhalfΩ_pi).scaleNat 2
    let adjInt (u v : Fin C.n) : Bool :=
      C.intEdges.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)
    let bEdge (w : Fin C.n) : ℤ :=
      foldMaxInt 0 ((barS.filter fun q => adjInt w q).map fun q => (sinHalfΩ.mul (G.dist3I w q)).hi)
    let dJump (w : Fin C.n) : ℤ :=
      foldMaxInt 0 (barS.map fun u => lookupDq dqPairs w u + S.δ0_hi w + S.δ0_hi u)
    let e_edge : ℤ := (barS_no_x.map bEdge).sum
    let e_d0 : ℤ := (barS.map fun u => 2 * S.δ0_hi u).sum
    let e_jump_I := sumIval (barS_no_x.map fun w => (G.K_I w).mul (Ival.pt P (dJump w)))
    have hb_nn : ∀ w ∈ barS.toFinset.erase S.x, 0 ≤ (bEdge w : ℝ) / (2 : ℝ) ^ P := fun w _ =>
      div_nonneg (by exact_mod_cast le_foldMaxInt_acc 0 _) (scale_pos P).le
    have hb_edge : ∀ w ∈ barS.toFinset.erase S.x, ∀ q ∈ barS.toFinset, primalAdj C.intEdges w q →
        2 * Real.sin (((Ω_loc_I.hi : ℝ) / (2 : ℝ) ^ P) / 2) * dist (pts w) (pts q) ≤
        (bEdge w : ℝ) / (2 : ℝ) ^ P := by
      intro w _ q hq hadj
      have hprod_m := hsinHalfΩ_m.mul (hG.hdist_adj_mem w q hadj).1
      refine le_trans hprod_m.2 (div_le_div_of_nonneg_right (Int.cast_le.mpr ?_) (scale_pos P).le)
      apply le_foldMaxInt_mem
      refine List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨List.mem_toFinset.mp hq, ?_⟩, rfl⟩
      dsimp only [adjInt]; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      rcases hadj with h | h
      · exact ⟨(w, q), h, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨(q, w), h, Or.inr ⟨rfl, rfl⟩⟩
    have he_edge_ge : ∑ w ∈ barS.toFinset.erase S.x, (bEdge w : ℝ) / (2 : ℝ) ^ P ≤ (e_edge : ℝ) / (2 : ℝ) ^ P := by
      rw [← hbar_no_x_fin, List.sum_toFinset _ hbar_no_x_nd]
      have hsum_cast : ∀ L : List (Fin C.n),
          (L.map fun w => (bEdge w : ℝ) / (2 : ℝ) ^ P).sum = (((L.map bEdge).sum : ℤ) : ℝ) / (2 : ℝ) ^ P := by
        intro L; induction L with
        | nil => simp
        | cons a tl ihL => simp [ihL, add_div]
      rw [hsum_cast]
    let δ0R : Fin C.n → ℝ := fun v => if C.nRim ≤ v.val then (S.δ0_hi v : ℝ) / (2 : ℝ) ^ P else 0
    have he_d0_ge : ∑ u ∈ barS.toFinset, 2 * δ0R u ≤ (e_d0 : ℝ) / (2 : ℝ) ^ P := by
      rw [List.sum_toFinset _ hbar_nd]
      have hsum_eq : (barS.map fun u => 2 * δ0R u).sum = (barS.map fun u => 2 * ((S.δ0_hi u : ℝ) / (2 : ℝ) ^ P)).sum := by
        congr 1; apply List.map_congr_left; intro u hu; simp [δ0R, hbar_int u hu]
      rw [hsum_eq]
      have hsum_cast : ∀ L : List (Fin C.n),
          (L.map fun u => 2 * ((S.δ0_hi u : ℝ) / (2 : ℝ) ^ P)).sum =
            (((L.map fun u => 2 * S.δ0_hi u).sum : ℤ) : ℝ) / (2 : ℝ) ^ P := by
        intro L; induction L with
        | nil => simp
        | cons a tl ihL => simp [ihL]; ring
      rw [hsum_cast]
    have hd_nn : ∀ w ∈ barS.toFinset.erase S.x, 0 ≤ (dJump w : ℝ) / (2 : ℝ) ^ P := fun w _ =>
      div_nonneg (by exact_mod_cast le_foldMaxInt_acc 0 _) (scale_pos P).le
    have hd_jump : ∀ w ∈ barS.toFinset.erase S.x, ∀ u ∈ barS.toFinset,
        dqR w u + δ0R w + δ0R u ≤ (dJump w : ℝ) / (2 : ℝ) ^ P := by
      intro w hw u hu
      have hwL : w ∈ barS_no_x := List.mem_toFinset.mp (hbar_no_x_fin.symm ▸ hw)
      have huL : u ∈ barS := List.mem_toFinset.mp hu
      have hw_int : C.nRim ≤ w.val := hbar_int w (List.mem_filter.mp hwL).1
      have hu_int : C.nRim ≤ u.val := hbar_int u huL
      have hle : lookupDq dqPairs w u + S.δ0_hi w + S.δ0_hi u ≤ dJump w :=
        le_foldMaxInt_mem _ 0 _ (List.mem_map.mpr ⟨u, huL, rfl⟩)
      have hcast := div_le_div_of_nonneg_right (Int.cast_le.mpr hle) (scale_pos P).le
      push_cast at hcast
      simp only [dqR, δ0R, hwL, huL, hw_int, hu_int, and_self, ↓reduceIte]
      linarith [add_div ((lookupDq dqPairs w u : ℝ) + (S.δ0_hi w : ℝ)) (S.δ0_hi u : ℝ) ((2 : ℝ) ^ P),
        add_div (lookupDq dqPairs w u : ℝ) (S.δ0_hi w : ℝ) ((2 : ℝ) ^ P)]
    have he_jump_ge : ∑ w ∈ barS.toFinset.erase S.x, vertexDefect FD.cwFan pts w * ((dJump w : ℝ) / (2 : ℝ) ^ P) ≤
        (e_jump_I.hi : ℝ) / (2 : ℝ) ^ P := by
      rw [← hbar_no_x_fin, List.sum_toFinset _ hbar_no_x_nd]
      exact (mem_sumIval (by simp) fun i hi => by
        simp only [List.length_map] at hi
        have hw_int : C.nRim ≤ barS_no_x[i].val := hbar_int _ (List.mem_filter.mp (List.getElem_mem hi)).1
        simpa using (hG.hK_mem barS_no_x[i] hw_int).mul (mem_pt P _)).2
    have hdq_rb : ∀ w u : Fin C.n, ‖q0 w - q0 u‖ ≤ dqR w u := by
      intro w u; dsimp only [dqR]; split_ifs with hwu
      · exact hdq_valid w hwu.1 u hwu.2
      · exact le_rfl
    have hrb := right_bank_vertex_drift_le C FD hFD pts hG.hpts_inj hG.hface_inj hG.hdist_pos
      hG.hheight_face hG.hheight_fan hG.hK_nn φ' hdev' hno' hpos_all' par Tstar hrim hTconn hhinged' hcompl hdual
      par0 hrim0 U0 hU0_ref S.x S.p hx_int hpar_x S.fR hfR_def hanchor'
      barS.toFinset (fun w hw => hbar_int w (List.mem_toFinset.mp hw))
      (fun w hw => List.mem_toFinset.mpr (hbarS_sub w hw))
      q0 δ0R dqR
      (fun v hv fi hfi => by simpa [δ0R, hv] using hδ0_le v hv fi hfi)
      (fun v => by dsimp only [δ0R]; split_ifs with hv; exact div_nonneg (by exact_mod_cast hδ0_nn v hv) (scale_pos P).le; exact le_rfl)
      hdq_rb
      ((Ω_loc_I.hi : ℝ) / (2 : ℝ) ^ P) ((Θ_S_I.hi : ℝ) / (2 : ℝ) ^ P)
      ((e_edge : ℝ) / (2 : ℝ) ^ P) ((e_d0 : ℝ) / (2 : ℝ) ^ P) ((e_jump_I.hi : ℝ) / (2 : ℝ) ^ P)
      (fun w => (bEdge w : ℝ) / (2 : ℝ) ^ P) (fun w => (dJump w : ℝ) / (2 : ℝ) ^ P)
      hΩ_ge hΩ_pi_R hΘ_m.2 hΘ_nn_R hΘ_half_R hb_nn hb_edge he_edge_ge he_d0_ge hd_nn hd_jump he_jump_ge
      z hanc hne
    have hdiv_m : Mem P (((e_edge : ℝ) / (2 : ℝ) ^ P + (e_d0 : ℝ) / (2 : ℝ) ^ P + (e_jump_I.hi : ℝ) / (2 : ℝ) ^ P) /
        (1 - 2 * ((Θ_S_I.hi : ℝ) / (2 : ℝ) ^ P)))
        ((Ival.pt P (e_edge + e_d0 + e_jump_I.hi)).div ((Ival.one P).sub (Ival.scaleNat 2 Θ_S_I))) := by
      have hnum : Mem P ((e_edge : ℝ) / (2 : ℝ) ^ P + (e_d0 : ℝ) / (2 : ℝ) ^ P + (e_jump_I.hi : ℝ) / (2 : ℝ) ^ P)
          (Ival.pt P (e_edge + e_d0 + e_jump_I.hi)) := by
        have heq : ((e_edge + e_d0 + e_jump_I.hi : ℤ) : ℝ) / (2 : ℝ) ^ P =
            (e_edge : ℝ) / (2 : ℝ) ^ P + (e_d0 : ℝ) / (2 : ℝ) ^ P + (e_jump_I.hi : ℝ) / (2 : ℝ) ^ P := by
          push_cast; ring
        rw [← heq]; exact mem_pt P _
      have hden : Mem P (1 - 2 * ((Θ_S_I.hi : ℝ) / (2 : ℝ) ^ P)) ((Ival.one P).sub (Ival.scaleNat 2 Θ_S_I)) := by
        have hth_hi : Mem P ((Θ_S_I.hi : ℝ) / (2 : ℝ) ^ P) Θ_S_I :=
          ⟨div_le_div_of_nonneg_right (Int.cast_le.mpr hΘ_m.lo_le_hi) (scale_pos P).le, le_rfl⟩
        simpa using (mem_one P).sub (hth_hi.scaleNat 2)
      have hden_pos : 0 < ((Ival.one P).sub (Ival.scaleNat 2 Θ_S_I)).lo := by
        show 0 < pow2 P - 2 * Θ_S_I.hi
        exact sub_pos.mpr hΘ_half
      exact hnum.div hden (Or.inl hden_pos)
    have hle_mrb : ((e_edge : ℝ) / (2 : ℝ) ^ P + (e_d0 : ℝ) / (2 : ℝ) ^ P + (e_jump_I.hi : ℝ) / (2 : ℝ) ^ P) /
        (1 - 2 * ((Θ_S_I.hi : ℝ) / (2 : ℝ) ^ P)) ≤ (m_rb : ℝ) / (2 : ℝ) ^ P := by
      rw [← hm_eq]; exact hdiv_m.2
    have hz_int : C.nRim ≤ z.val := hbar_int z (hbarS_sub z hanc)
    have hsum_cast : ((m_rb + S.δ0_hi z : ℤ) : ℝ) / (2 : ℝ) ^ P = (m_rb : ℝ) / (2 : ℝ) ^ P + δ0R z := by
      simp only [δ0R, hz_int, ↓reduceIte]; push_cast; ring
    rw [hsum_cast]; linarith

private lemma checkFanFp_sound {P : ℕ}
    (C : CapComplex) (FD : CapFanData C) (hFD : checkCapFanData C FD = true)
    (pts : Fin C.n → E3) (G : CapGeomData P C) (hG : CapGeomSound C FD pts G)
    (S : EdgeRefSummary P C)
    {φ' : Finset E3 → E3 → E2} {par : Fin C.n → Fin C.n} {Tstar : Finset C.EdgeIdx}
    (hdev' : IsDevelopment (C.faceFinsets pts) φ')
    (hno' : ¬ Overlaps (C.faceFinsets pts) φ')
    (hpos_all' : ∀ fi : C.FaceIdx, 0 < det2 (φ' (C.faceFinset pts fi) (pts C.faces[fi].1))
      (φ' (C.faceFinset pts fi) (pts C.faces[fi].2.1))
      (φ' (C.faceFinset pts fi) (pts C.faces[fi].2.2)))
    (hrim : C.IsRimForest par)
    (hhinged' : ∀ k ∈ Tstar, Hinged φ' (C.faceFinset pts (C.face1 k)) (C.faceFinset pts (C.face2 k)))
    (hcompl : ∀ k : C.EdgeIdx, k ∉ Tstar ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1)
    (hx_int : C.nRim ≤ S.x.val) (hpar_x : par S.x = S.p)
    (hfR_def : FD.dirEdgeFace S.p S.x = some S.fR)
    (hxR' : φ' (C.faceFinset pts S.fR) (pts S.x) = mkE2 0 0)
    (hpR' : φ' (C.faceFinset pts S.fR) (pts S.p) = mkE2 (dist (pts S.p) (pts S.x)) 0)
    {q0 : Fin C.n → E2}
    (hfan_q0 : ∀ pre rest z, rotateAfter (FD.cwFan S.x) S.p = pre ++ z :: rest → C.nRim ≤ z.val →
      q0 z = (fanWalkRay (pts S.x) (mkE2 0 0) (pts S.p) (mkE2 (dist (pts S.p) (pts S.x)) 0) (pre.map pts ++ [pts z])).2)
    {barS : List (Fin C.n)} {dqPairs : List (Fin C.n × Fin C.n × ℤ)}
    (hbar_nd : barS.Nodup)
    (hbar_int : ∀ v ∈ barS, C.nRim ≤ v.val)
    (hbarS_sub : ∀ z : Fin C.n, FinGraph.IsAncestor C.rimVerts par S.x z → z ∈ barS)
    (hdq_valid : ∀ w ∈ barS.filter (fun v => v != S.x), ∀ u ∈ barS,
      0 ≤ (lookupDq dqPairs w u : ℝ) / (2 : ℝ) ^ P ∧ ‖q0 w - q0 u‖ ≤ (lookupDq dqPairs w u : ℝ) / (2 : ℝ) ^ P)
    (M_init : Fin C.n → ℤ)
    (hinit_bound : ∀ z : Fin C.n, FinGraph.IsAncestor C.rimVerts par S.x z → z ≠ S.x →
      ‖uPreOf C FD pts φ' par z - q0 z‖ ≤ (M_init z : ℝ) / (2 : ℝ) ^ P)
    (ffp : FanFpCert P C)
    (hfanFpOk : checkFanFp C FD G S.x S.p (barS.filter fun v => v != S.x) dqPairs M_init ffp = true) :
    ∀ z : Fin C.n, FinGraph.IsAncestor C.rimVerts par S.x z → z ≠ S.x →
      ‖uPreOf C FD pts φ' par z - q0 z‖ ≤
        ((if ffp.T.contains z then lookupInt ffp.M_try z else max 1 (M_init z) : ℤ) : ℝ) / (2 : ℝ) ^ P := by
  let barS_no_x := barS.filter fun v => v != S.x
  let M_cand : Fin C.n → ℤ := fun z =>
    if ffp.T.contains z then lookupInt ffp.M_try z else max 1 (M_init z)
  let th_o_hi_fn : Fin C.n → ℤ := fun z =>
    (sumIval ((barS_no_x.filter fun w => w != z).map fun w => G.K_I w)).hi
  have hbar_no_x_nd : barS_no_x.Nodup := hbar_nd.filter _
  have hbar_no_x_fin : barS_no_x.toFinset = barS.toFinset.erase S.x := by
    apply Finset.ext; intro v; simp [barS_no_x, bne_iff_ne, and_comm]
  let dqR : Fin C.n → Fin C.n → ℝ := fun w u =>
    if w ∈ barS_no_x ∧ u ∈ barS then (lookupDq dqPairs w u : ℝ) / (2 : ℝ) ^ P else ‖q0 w - q0 u‖
  unfold checkFanFp at hfanFpOk
  dsimp only at hfanFpOk
  have ⟨hfan12, hT_ineq_b⟩ := Bool.and_eq_true_iff.mp hfanFpOk
  have ⟨_, hT_sub_rot_b⟩ := Bool.and_eq_true_iff.mp hfan12
  have hT_sub_rot : ∀ z ∈ ffp.T, z ∈ barS_no_x ∧ z ∈ rotateAfter (FD.cwFan S.x) S.p := by
    intro z hz
    have h := List.all_eq_true.mp hT_sub_rot_b z hz
    simpa only [Bool.and_eq_true, List.contains_iff_mem] using h
  have hT_ineq_ok := fun z hz => of_decide_eq_true (List.all_eq_true.mp hT_ineq_b z hz)
  have hM_pos : ∀ z ∈ barS.toFinset.erase S.x, 0 < (M_cand z : ℝ) / (2 : ℝ) ^ P := by
    intro z _
    apply div_pos _ (scale_pos P)
    exact_mod_cast (by
      dsimp only [M_cand]; split_ifs with hzT
      · exact (hT_ineq_ok z (List.contains_iff_mem.mp hzT)).2.1
      · omega : (0 : ℤ) < M_cand z)
  have hM_nonT : ∀ z ∈ barS.toFinset.erase S.x, z ∉ ffp.T.toFinset →
      FinGraph.IsAncestor C.rimVerts par S.x z → z ≠ S.x →
      ‖uPreOf C FD pts φ' par z - q0 z‖ ≤ (M_cand z : ℝ) / (2 : ℝ) ^ P := by
    intro z _ hzT hanc hne
    have hnot : ffp.T.contains z = false := by
      cases h : ffp.T.contains z
      · rfl
      · exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) hzT
    dsimp only [M_cand]; simp only [hnot, Bool.false_eq_true, ↓reduceIte]
    exact le_trans (hinit_bound z hanc hne) (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right _ _)) (scale_pos P).le)
  have hT_sub : ffp.T.toFinset ⊆ barS.toFinset.erase S.x := by
    intro z hz; rw [← hbar_no_x_fin, List.mem_toFinset]
    exact (hT_sub_rot z (List.mem_toFinset.mp hz)).1
  have hent_eq : entryFaceOf C FD pts par S.x = C.faceFinset pts S.fR := by
    obtain ⟨fiR, hfiR_def, hfiR_ent, _⟩ := entryFaceIdx_spec C FD hFD pts φ' hpos_all' par hrim hx_int
    rw [hpar_x] at hfiR_def
    have hfiR_eq : fiR = S.fR := Option.some.inj (hfiR_def.symm.trans hfR_def)
    exact hfiR_ent.symm.trans (congrArg _ hfiR_eq)
  have hT_fan : ∀ z ∈ ffp.T.toFinset, ∃ pre rest,
      rotateAfter (FD.cwFan S.x) S.p = pre ++ z :: rest ∧
      q0 z = (fanWalkRay (pts S.x) (uPreOf C FD pts φ' par S.x) (pts S.p)
        (φ' (entryFaceOf C FD pts par S.x) (pts S.p)) (pre.map pts ++ [pts z])).2 := by
    intro z hz
    have hz_rot : z ∈ rotateAfter (FD.cwFan S.x) S.p := (hT_sub_rot z (List.mem_toFinset.mp hz)).2
    have hz_int : C.nRim ≤ z.val := hbar_int z (List.mem_filter.mp (hT_sub_rot z (List.mem_toFinset.mp hz)).1).1
    obtain ⟨pre, rest, hsp⟩ := List.append_of_mem hz_rot
    have hupre_x : uPreOf C FD pts φ' par S.x = mkE2 0 0 := by
      unfold uPreOf; rw [hent_eq, hxR']
    have hφp_x : φ' (entryFaceOf C FD pts par S.x) (pts S.p) = mkE2 (dist (pts S.p) (pts S.x)) 0 := by
      rw [hent_eq, hpR']
    refine ⟨pre, rest, hsp, ?_⟩
    rw [hupre_x, hφp_x]
    exact hfan_q0 pre rest z hsp hz_int
  have hth_o_spec : ∀ z ∈ ffp.T.toFinset,
      (∑ w ∈ (barS.toFinset.erase S.x).erase z, vertexDefect FD.cwFan pts w ≤ (th_o_hi_fn z : ℝ) / (2 : ℝ) ^ P) ∧
      0 ≤ (th_o_hi_fn z : ℝ) / (2 : ℝ) ^ P ∧
      (1 + (th_o_hi_fn z : ℝ) / (2 : ℝ) ^ P) * vertexDefect FD.cwFan pts z * ((M_cand z : ℝ) / (2 : ℝ) ^ P) +
      (2 + (th_o_hi_fn z : ℝ) / (2 : ℝ) ^ P) *
        (∑ w ∈ (barS.toFinset.erase S.x).erase z, vertexDefect FD.cwFan pts w * (dqR w z + (M_cand w : ℝ) / (2 : ℝ) ^ P)) <
      (M_cand z : ℝ) / (2 : ℝ) ^ P := by
    intro z hz
    have hzL : z ∈ ffp.T := List.mem_toFinset.mp hz
    have hok := hT_ineq_ok z hzL
    have hz_bar : z ∈ barS_no_x := (hT_sub_rot z hzL).1
    have hz_barS : z ∈ barS := (List.mem_filter.mp hz_bar).1
    have hz_int : C.nRim ≤ z.val := hbar_int z hz_barS
    let others := barS_no_x.filter fun w => w != z
    have hoth_nd : others.Nodup := hbar_no_x_nd.filter _
    have hoth_fin : others.toFinset = (barS.toFinset.erase S.x).erase z := by
      apply Finset.ext; intro w; rw [← hbar_no_x_fin]; simp [others, bne_iff_ne, and_comm]
    have hth_m : Mem P (∑ w ∈ (barS.toFinset.erase S.x).erase z, vertexDefect FD.cwFan pts w)
        (sumIval (others.map fun w => G.K_I w)) := by
      rw [← hoth_fin, List.sum_toFinset _ hoth_nd]
      refine mem_sumIval (by simp) fun i hi => ?_
      simp only [List.length_map] at hi
      have hw_int : C.nRim ≤ others[i].val := hbar_int _ (List.mem_filter.mp (List.mem_filter.mp (List.getElem_mem hi)).1).1
      simpa using hG.hK_mem others[i] hw_int
    have hth_nn : 0 ≤ (th_o_hi_fn z : ℝ) / (2 : ℝ) ^ P :=
      div_nonneg (by exact_mod_cast le_trans hok.1 hth_m.lo_le_hi) (scale_pos P).le
    have hso_m : Mem P (∑ w ∈ (barS.toFinset.erase S.x).erase z, vertexDefect FD.cwFan pts w * (dqR w z + (M_cand w : ℝ) / (2 : ℝ) ^ P))
        (sumIval (others.map fun w => (G.K_I w).mul (Ival.pt P (lookupDq dqPairs w z + M_cand w)))) := by
      rw [← hoth_fin, List.sum_toFinset _ hoth_nd]
      refine mem_sumIval (by simp) fun i hi => ?_
      simp only [List.length_map] at hi
      have hw_bar : others[i] ∈ barS_no_x := (List.mem_filter.mp (List.getElem_mem hi)).1
      have hw_int : C.nRim ≤ others[i].val := hbar_int _ (List.mem_filter.mp hw_bar).1
      have heq : dqR others[i] z + (M_cand others[i] : ℝ) / (2 : ℝ) ^ P =
          ((lookupDq dqPairs others[i] z + M_cand others[i] : ℤ) : ℝ) / (2 : ℝ) ^ P := by
        simp only [dqR, hw_bar, hz_barS, and_self, ↓reduceIte]; push_cast; ring
      simp only [List.getElem_map]
      rw [heq]; exact (hG.hK_mem others[i] hw_int).mul (mem_pt P _)
    have h1p : Mem P (1 + (th_o_hi_fn z : ℝ) / (2 : ℝ) ^ P) (Ival.pt P (pow2 P + th_o_hi_fn z)) := by
      have heq : ((pow2 P + th_o_hi_fn z : ℤ) : ℝ) / (2 : ℝ) ^ P = 1 + (th_o_hi_fn z : ℝ) / (2 : ℝ) ^ P := by
        push_cast; rw [pow2_eq, add_div, div_self (scale_pos P).ne']
      rw [← heq]; exact mem_pt P _
    have h2p : Mem P (2 + (th_o_hi_fn z : ℝ) / (2 : ℝ) ^ P) (Ival.pt P (2 * pow2 P + th_o_hi_fn z)) := by
      have heq : ((2 * pow2 P + th_o_hi_fn z : ℤ) : ℝ) / (2 : ℝ) ^ P = 2 + (th_o_hi_fn z : ℝ) / (2 : ℝ) ^ P := by
        push_cast; rw [pow2_eq, add_div, mul_div_assoc, div_self (scale_pos P).ne', mul_one]
      rw [← heq]; exact mem_pt P _
    have hMz_eq : M_cand z = lookupInt ffp.M_try z := by
      simp only [M_cand, List.contains_iff_mem.mpr hzL, ↓reduceIte]
    have htot_m := (h1p.mul ((hG.hK_mem z hz_int).mul (mem_pt P (lookupInt ffp.M_try z)))).add (h2p.mul hso_m)
    refine ⟨hth_m.2, hth_nn, ?_⟩
    rw [hMz_eq]
    have hlt := htot_m.lt_of_hi_lt_lo (mem_pt P (lookupInt ffp.M_try z)) hok.2.2
    linarith [show (1 + (th_o_hi_fn z : ℝ) / (2 : ℝ) ^ P) * vertexDefect FD.cwFan pts z *
        ((lookupInt ffp.M_try z : ℝ) / (2 : ℝ) ^ P) =
        (1 + (th_o_hi_fn z : ℝ) / (2 : ℝ) ^ P) *
        (vertexDefect FD.cwFan pts z * ((lookupInt ffp.M_try z : ℝ) / (2 : ℝ) ^ P)) by ring]
  have hdq_all : ∀ w u : Fin C.n, ‖q0 w - q0 u‖ ≤ dqR w u := by
    intro w u; dsimp only [dqR]; split_ifs with hwu
    · exact (hdq_valid w hwu.1 u hwu.2).2
    · exact le_rfl
  exact fan_fp_tighten_le C FD hFD pts hG.hface_inj hG.hdist_pos hG.hheight_fan hG.hK_nn
    φ' hdev' hno' hpos_all' par Tstar hrim hhinged' hcompl S.x S.p hx_int hpar_x
    (barS.toFinset.erase S.x)
    (fun w hw => hbar_int w (List.mem_toFinset.mp (Finset.mem_of_mem_erase hw)))
    (fun w hw1 hw2 => Finset.mem_erase.mpr ⟨hw2, List.mem_toFinset.mpr (hbarS_sub w hw1)⟩)
    q0 dqR hdq_all
    ffp.T.toFinset hT_sub hT_fan
    (fun z => (M_cand z : ℝ) / (2 : ℝ) ^ P) hM_pos hM_nonT
    (fun z => (th_o_hi_fn z : ℝ) / (2 : ℝ) ^ P)
    (fun z hz => (hth_o_spec z hz).1) (fun z hz => (hth_o_spec z hz).2.1) (fun z hz => (hth_o_spec z hz).2.2)

private lemma computeEtot_sound {P : ℕ}
    (C : CapComplex) (FD : CapFanData C)
    (pts : Fin C.n → E3) (G : CapGeomData P C) (hG : CapGeomSound C FD pts G)
    (S : EdgeRefSummary P C)
    {φ' : Finset E3 → E3 → E2} {par : Fin C.n → Fin C.n}
    {q0 : Fin C.n → E2}
    (hq0Norm : ∀ v : Fin C.n, C.nRim ≤ v.val → ‖q0 v‖ ≤ (S.piNorm_hi v : ℝ) / (2 : ℝ) ^ P)
    {barS_no_x L_noRoot : List (Fin C.n)}
    (hbar_no_x_nd : barS_no_x.Nodup) (hL_nd : L_noRoot.Nodup)
    (hbar_no_x_int : ∀ v ∈ barS_no_x, C.nRim ≤ v.val)
    (hL_sub_bar : ∀ z ∈ L_noRoot, z ∈ barS_no_x)
    (M_final : Fin C.n → ℤ)
    (hfinal_nn : ∀ z ∈ barS_no_x, 0 ≤ M_final z)
    (hfinal_bound_L : ∀ z ∈ L_noRoot, ‖uPreOf C FD pts φ' par z - q0 z‖ ≤ (M_final z : ℝ) / (2 : ℝ) ^ P)
    (hthetaOk : (let Θ_no_x := sumIval (barS_no_x.map fun z => G.K_I z)
      let halfΘ := Θ_no_x.divNat 2
      decide (0 ≤ Θ_no_x.lo ∧ Θ_no_x.hi ≤ G.piI.lo ∧ 2 * halfΘ.hi ≤ G.piI.lo)) = true) :
    ‖(prodRot (toRotList C FD pts φ' par L_noRoot)).apply (mkE2 0 0) -
      sumRotDisp (L_noRoot.map fun z => (q0 z, vertexDefect FD.cwFan pts z))‖ ≤
      (computeEtot C G S barS_no_x M_final : ℝ) / (2 : ℝ) ^ P := by
  classical
  let Θ_no_x := sumIval (barS_no_x.map fun z => G.K_I z)
  have hΘ_no_x_m : Mem P (barS_no_x.map fun z => vertexDefect FD.cwFan pts z).sum Θ_no_x := by
    refine mem_sumIval (by simp) fun i hi => ?_
    simp only [List.length_map] at hi
    simpa using hG.hK_mem barS_no_x[i] (hbar_no_x_int _ (List.getElem_mem hi))
  let Lq : List (E2 × ℝ) := L_noRoot.map fun z => (q0 z, vertexDefect FD.cwFan pts z)
  unfold computeEtot
  by_cases hemp : barS_no_x.isEmpty = true
  · have hbar_nil : barS_no_x = [] := List.isEmpty_iff.mp hemp
    have hL_nil : L_noRoot = [] := by
      cases h : L_noRoot with
      | nil => rfl
      | cons a _ =>
        have := hL_sub_bar a (h ▸ List.mem_cons_self ..); rw [hbar_nil] at this; cases this
    simp only [hemp, ↓reduceIte, Int.cast_zero, zero_div]
    simp [Lq, hL_nil, toRotList, prodRot, sumRotDisp, Rigid2D.apply, Rigid2D.id,
      show mkE2 0 0 = 0 by apply e2_ext <;> simp]
  · simp only [Bool.not_eq_true] at hemp
    simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    simp only [decide_eq_true_eq] at hthetaOk
    obtain ⟨hΘ_lo, hΘ_pi, hhalfΘ_pi⟩ := hthetaOk
    let epos_I := sumIval (barS_no_x.map fun z => (G.twoSinHalfK_I z).mul (Ival.pt P (M_final z)))
    let Rmax : ℤ := foldMaxInt 0 (barS_no_x.map fun z => S.piNorm_hi z + M_final z)
    let sumKsq_I := sumIval (barS_no_x.map fun z => (G.K_I z).sq)
    let erot1_I := ((Θ_no_x.sq.sub sumKsq_I).divNat 2).mul (Ival.pt P Rmax)
    let erot2Ok := barS_no_x.all fun z =>
      let rem := (Ival.pt P Θ_no_x.hi).sub (G.K_I z)
      let halfRem := rem.divNat 2
      decide (0 ≤ rem.lo ∧ 2 * halfRem.hi ≤ G.piI.lo)
    let erot2_I := sumIval (barS_no_x.map fun z =>
      let rem := (Ival.pt P Θ_no_x.hi).sub (G.K_I z)
      let s2 := Ival.scaleNat 2 ((rem.divNat 2).sinOnHalfPi G.m)
      ((G.twoSinHalfK_I z).mul s2).mul (Ival.pt P (S.piNorm_hi z + M_final z)))
    let erot_hi : ℤ := if erot2Ok then min erot1_I.hi erot2_I.hi else erot1_I.hi
    let L4 : List (E2 × E2 × ℝ × ℝ) := L_noRoot.map fun z =>
      (uPreOf C FD pts φ' par z, q0 z, vertexDefect FD.cwFan pts z, (M_final z : ℝ) / (2 : ℝ) ^ P)
    have hL4_M : ∀ item ∈ L4, ‖item.1 - item.2.1‖ ≤ item.2.2.2 := by
      intro item hitem; rcases List.mem_map.mp hitem with ⟨z, hz, rfl⟩
      exact hfinal_bound_L z hz
    have hL4_k : ∀ item ∈ L4, 0 ≤ item.2.2.1 := by
      intro item hitem; rcases List.mem_map.mp hitem with ⟨z, hz, rfl⟩
      exact hG.hK_nn z (hbar_no_x_int z (hL_sub_bar z hz))
    have hL4_sum_le : (L4.map fun item => item.2.2.1).sum ≤ (Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P := by
      have hm : (L4.map fun item => item.2.2.1) = L_noRoot.map fun z => vertexDefect FD.cwFan pts z := by
        simp [L4, List.map_map, Function.comp_def]
      rw [hm]
      exact le_trans (list_sum_le_of_sub L_noRoot barS_no_x hL_nd hbar_no_x_nd hL_sub_bar fun z hz =>
        hG.hK_nn z (hbar_no_x_int z hz)) hΘ_no_x_m.2
    have hΘ_pi_R : (Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P ≤ Real.pi :=
      le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hΘ_pi) (scale_pos P).le) hG.hpi.1
    have hL4_Rmax : ∀ item ∈ L4, ‖item.2.1‖ + item.2.2.2 ≤ (Rmax : ℝ) / (2 : ℝ) ^ P := by
      intro item hitem; rcases List.mem_map.mp hitem with ⟨z, hz, rfl⟩
      have hz_bar := hL_sub_bar z hz
      have hz_int : C.nRim ≤ z.val := hbar_no_x_int z hz_bar
      have hq := hq0Norm z hz_int
      have hle : S.piNorm_hi z + M_final z ≤ Rmax :=
        le_foldMaxInt_mem _ 0 _ (List.mem_map.mpr ⟨z, hz_bar, rfl⟩)
      have hcast := div_le_div_of_nonneg_right (Int.cast_le.mpr hle) (scale_pos P).le
      push_cast at hcast; rw [add_div] at hcast; linarith
    have hthm3 := prodRot_apply_zero_linearization L4 ((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) ((Rmax : ℝ) / (2 : ℝ) ^ P)
      hL4_M hL4_k hL4_sum_le hΘ_pi_R hL4_Rmax
    have hLu_eq : (L4.map fun item => (item.1, item.2.2.1)) = toRotList C FD pts φ' par L_noRoot := by
      simp [L4, toRotList, List.map_map, Function.comp_def]
    have hLq_eq : (L4.map fun item => (item.2.1, item.2.2.1)) = Lq := by
      simp [L4, Lq, List.map_map, Function.comp_def]
    rw [hLu_eq, hLq_eq] at hthm3
    rw [show mkE2 0 0 = 0 by apply e2_ext <;> simp]
    have hepos_le : (L4.map fun item => 2 * Real.sin (item.2.2.1 / 2) * item.2.2.2).sum ≤
        ((max 0 epos_I.hi : ℤ) : ℝ) / (2 : ℝ) ^ P := by
      have hmap : (L4.map fun item => 2 * Real.sin (item.2.2.1 / 2) * item.2.2.2) =
          L_noRoot.map fun z => 2 * Real.sin (vertexDefect FD.cwFan pts z / 2) * ((M_final z : ℝ) / (2 : ℝ) ^ P) := by
        simp [L4, List.map_map, Function.comp_def]
      rw [hmap]
      have hle1 := list_sum_le_of_sub L_noRoot barS_no_x hL_nd hbar_no_x_nd hL_sub_bar
        (f := fun z => 2 * Real.sin (vertexDefect FD.cwFan pts z / 2) * ((M_final z : ℝ) / (2 : ℝ) ^ P)) fun z hz => by
        have hz_int : C.nRim ≤ z.val := hbar_no_x_int z hz
        have hK_nn := hG.hK_nn z hz_int
        have hK_le : vertexDefect FD.cwFan pts z ≤ Real.pi := by
          have h1 := List.single_le_sum (fun r hr => by
            rcases List.mem_map.mp hr with ⟨w, hw, rfl⟩; exact hG.hK_nn w (hbar_no_x_int w hw))
            _ (List.mem_map.mpr ⟨z, hz, rfl⟩)
          exact le_trans (le_trans h1 hΘ_no_x_m.2) hΘ_pi_R
        have hsin : 0 ≤ Real.sin (vertexDefect FD.cwFan pts z / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        have hM_nn : 0 ≤ (M_final z : ℝ) / (2 : ℝ) ^ P :=
          div_nonneg (by exact_mod_cast hfinal_nn z hz) (scale_pos P).le
        positivity
      have hm_epos : Mem P (barS_no_x.map fun z => 2 * Real.sin (vertexDefect FD.cwFan pts z / 2) * ((M_final z : ℝ) / (2 : ℝ) ^ P)).sum epos_I := by
        refine mem_sumIval (by simp) fun i hi => ?_
        simp only [List.length_map] at hi
        simpa using (hG.h2sinHalfK_mem barS_no_x[i] (hbar_no_x_int _ (List.getElem_mem hi))).mul (mem_pt P _)
      exact le_trans (le_trans hle1 hm_epos.2)
        (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right _ _)) (scale_pos P).le)
    have herot1_le : (1 / 2 : ℝ) * (((L4.map fun item => item.2.2.1).sum) ^ 2 -
        (L4.map fun item => item.2.2.1 ^ 2).sum) * ((Rmax : ℝ) / (2 : ℝ) ^ P) ≤
        (erot1_I.hi : ℝ) / (2 : ℝ) ^ P := by
      have h1 : (L4.map fun item => item.2.2.1).sum = (L_noRoot.map fun z => vertexDefect FD.cwFan pts z).sum := by
        simp [L4, List.map_map, Function.comp_def]
      have h2 : (L4.map fun item => item.2.2.1 ^ 2).sum = (L_noRoot.map fun z => (vertexDefect FD.cwFan pts z) ^ 2).sum := by
        simp [L4, List.map_map, Function.comp_def]
      rw [h1, h2]
      have hR_nn : 0 ≤ (Rmax : ℝ) / (2 : ℝ) ^ P :=
        div_nonneg (by exact_mod_cast le_foldMaxInt_acc 0 _) (scale_pos P).le
      have hmono : ((L_noRoot.map fun z => vertexDefect FD.cwFan pts z).sum) ^ 2 -
          (L_noRoot.map fun z => (vertexDefect FD.cwFan pts z) ^ 2).sum ≤
          ((barS_no_x.map fun z => vertexDefect FD.cwFan pts z).sum) ^ 2 -
          (barS_no_x.map fun z => (vertexDefect FD.cwFan pts z) ^ 2).sum := by
        rw [← List.sum_toFinset _ hL_nd, ← List.sum_toFinset _ hL_nd,
          ← List.sum_toFinset _ hbar_no_x_nd, ← List.sum_toFinset _ hbar_no_x_nd]
        exact sum_sq_sub_sum_sq_mono
          (fun z hz => List.mem_toFinset.mpr (hL_sub_bar z (List.mem_toFinset.mp hz)))
          (fun z hz => hG.hK_nn z (hbar_no_x_int z (List.mem_toFinset.mp hz)))
      have hsumKsq_m : Mem P (barS_no_x.map fun z => (vertexDefect FD.cwFan pts z) ^ 2).sum sumKsq_I := by
        refine mem_sumIval (by simp) fun i hi => ?_
        simp only [List.length_map] at hi
        simpa using (hG.hK_mem barS_no_x[i] (hbar_no_x_int _ (List.getElem_mem hi))).sq
      have her1_m : Mem P ((1 / 2 : ℝ) * (((barS_no_x.map fun z => vertexDefect FD.cwFan pts z).sum) ^ 2 -
          (barS_no_x.map fun z => (vertexDefect FD.cwFan pts z) ^ 2).sum) * ((Rmax : ℝ) / (2 : ℝ) ^ P)) erot1_I := by
        have hdiv := (hΘ_no_x_m.sq.sub hsumKsq_m).divNat (by norm_num : 0 < 2)
        have heq : (((barS_no_x.map fun z => vertexDefect FD.cwFan pts z).sum) ^ 2 -
            (barS_no_x.map fun z => (vertexDefect FD.cwFan pts z) ^ 2).sum) / (2 : ℕ) =
            (1 / 2 : ℝ) * (((barS_no_x.map fun z => vertexDefect FD.cwFan pts z).sum) ^ 2 -
            (barS_no_x.map fun z => (vertexDefect FD.cwFan pts z) ^ 2).sum) := by push_cast; ring
        rw [heq] at hdiv
        exact hdiv.mul (mem_pt P _)
      exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono (by positivity)) hR_nn) her1_m.2
    have herot_le : min ((1 / 2 : ℝ) * (((L4.map fun item => item.2.2.1).sum) ^ 2 -
          (L4.map fun item => item.2.2.1 ^ 2).sum) * ((Rmax : ℝ) / (2 : ℝ) ^ P))
        (L4.map fun item => (2 * Real.sin (item.2.2.1 / 2)) *
          (2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - item.2.2.1) / 2)) *
          (‖item.2.1‖ + item.2.2.2)).sum ≤ ((max 0 erot_hi : ℤ) : ℝ) / (2 : ℝ) ^ P := by
      dsimp only [erot_hi]
      by_cases he2 : erot2Ok = true
      · simp only [he2, ↓reduceIte]
        have herot2_le : (L4.map fun item => (2 * Real.sin (item.2.2.1 / 2)) *
            (2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - item.2.2.1) / 2)) *
            (‖item.2.1‖ + item.2.2.2)).sum ≤ (erot2_I.hi : ℝ) / (2 : ℝ) ^ P := by
          have hmap : (L4.map fun item => (2 * Real.sin (item.2.2.1 / 2)) *
              (2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - item.2.2.1) / 2)) *
              (‖item.2.1‖ + item.2.2.2)) =
              L_noRoot.map fun z => (2 * Real.sin (vertexDefect FD.cwFan pts z / 2)) *
                (2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts z) / 2)) *
                (‖q0 z‖ + (M_final z : ℝ) / (2 : ℝ) ^ P) := by
            simp [L4, List.map_map, Function.comp_def]
          rw [hmap]
          have hterm_le : ∀ z ∈ L_noRoot,
              (2 * Real.sin (vertexDefect FD.cwFan pts z / 2)) *
                (2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts z) / 2)) *
                (‖q0 z‖ + (M_final z : ℝ) / (2 : ℝ) ^ P) ≤
              (2 * Real.sin (vertexDefect FD.cwFan pts z / 2)) *
                (2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts z) / 2)) *
                ((S.piNorm_hi z + M_final z : ℤ) : ℝ) / (2 : ℝ) ^ P := by
            intro z hz
            have hz_bar := hL_sub_bar z hz
            have hz_int : C.nRim ≤ z.val := hbar_no_x_int z hz_bar
            have hz_ok := List.all_eq_true.mp he2 z hz_bar
            simp only [decide_eq_true_eq] at hz_ok
            have hKz_nn := hG.hK_nn z hz_int
            have hrem_m := (mem_pt P Θ_no_x.hi).sub (hG.hK_mem z hz_int)
            have hrem_nn : 0 ≤ (Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P - vertexDefect FD.cwFan pts z :=
              hrem_m.nonneg_of_lo_nonneg hz_ok.1
            have hKz_le_pi : vertexDefect FD.cwFan pts z ≤ Real.pi := by linarith
            have hrem_le_pi : (Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P - vertexDefect FD.cwFan pts z ≤ Real.pi := by linarith
            have hs1 : 0 ≤ Real.sin (vertexDefect FD.cwFan pts z / 2) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
            have hs2 : 0 ≤ Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts z) / 2) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
            have hq_le : ‖q0 z‖ + (M_final z : ℝ) / (2 : ℝ) ^ P ≤ ((S.piNorm_hi z + M_final z : ℤ) : ℝ) / (2 : ℝ) ^ P := by
              have := hq0Norm z hz_int; push_cast; rw [add_div]; linarith
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left hq_le (by positivity)
          have hsum1 : (L_noRoot.map fun z => (2 * Real.sin (vertexDefect FD.cwFan pts z / 2)) *
                (2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts z) / 2)) *
                (‖q0 z‖ + (M_final z : ℝ) / (2 : ℝ) ^ P)).sum ≤
              (L_noRoot.map fun z => (2 * Real.sin (vertexDefect FD.cwFan pts z / 2)) *
                (2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts z) / 2)) *
                (((S.piNorm_hi z + M_final z : ℤ) : ℝ) / (2 : ℝ) ^ P)).sum := by
            have haux : ∀ M : List (Fin C.n), (∀ z ∈ M, z ∈ L_noRoot) →
                (M.map fun z => (2 * Real.sin (vertexDefect FD.cwFan pts z / 2)) *
                  (2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts z) / 2)) *
                  (‖q0 z‖ + (M_final z : ℝ) / (2 : ℝ) ^ P)).sum ≤
                (M.map fun z => (2 * Real.sin (vertexDefect FD.cwFan pts z / 2)) *
                  (2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts z) / 2)) *
                  (((S.piNorm_hi z + M_final z : ℤ) : ℝ) / (2 : ℝ) ^ P)).sum := by
              intro M; induction M with
              | nil => intro _; simp
              | cons a tl ihM =>
                intro hM; simp only [List.map_cons, List.sum_cons]
                have ha := hterm_le a (hM a (List.mem_cons_self ..))
                rw [mul_div_assoc] at ha
                exact add_le_add ha (ihM fun z hz => hM z (List.mem_cons_of_mem a hz))
            exact haux L_noRoot fun _ h => h
          refine le_trans hsum1 ?_
          have hsum2 := list_sum_le_of_sub L_noRoot barS_no_x hL_nd hbar_no_x_nd hL_sub_bar
            (f := fun z => (2 * Real.sin (vertexDefect FD.cwFan pts z / 2)) *
              (2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts z) / 2)) *
              (((S.piNorm_hi z + M_final z : ℤ) : ℝ) / (2 : ℝ) ^ P)) fun z hz => by
            have hz_int : C.nRim ≤ z.val := hbar_no_x_int z hz
            have hz_ok := List.all_eq_true.mp he2 z hz
            simp only [decide_eq_true_eq] at hz_ok
            have hKz_nn := hG.hK_nn z hz_int
            have hrem_m := (mem_pt P Θ_no_x.hi).sub (hG.hK_mem z hz_int)
            have hrem_nn := hrem_m.nonneg_of_lo_nonneg hz_ok.1
            have hs1 : 0 ≤ Real.sin (vertexDefect FD.cwFan pts z / 2) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
            have hs2 : 0 ≤ Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts z) / 2) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
            have hqn : 0 ≤ ((S.piNorm_hi z + M_final z : ℤ) : ℝ) / (2 : ℝ) ^ P := by
              have h1 : 0 ≤ (S.piNorm_hi z : ℝ) / (2 : ℝ) ^ P := le_trans (norm_nonneg _) (hq0Norm z hz_int)
              have h2 : 0 ≤ (M_final z : ℝ) / (2 : ℝ) ^ P := div_nonneg (by exact_mod_cast hfinal_nn z hz) (scale_pos P).le
              push_cast; rw [add_div]; linarith
            positivity
          refine le_trans hsum2 ?_
          exact (mem_sumIval (by simp) fun i hi => by
            simp only [List.length_map] at hi
            set z := barS_no_x[i]
            have hz_bar : z ∈ barS_no_x := List.getElem_mem hi
            have hz_int : C.nRim ≤ z.val := hbar_no_x_int z hz_bar
            have hz_ok := List.all_eq_true.mp he2 z hz_bar
            simp only [decide_eq_true_eq] at hz_ok
            have hrem_m := (mem_pt P Θ_no_x.hi).sub (hG.hK_mem z hz_int)
            have hhalf_m : Mem P ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts z) / 2)
                (((Ival.pt P Θ_no_x.hi).sub (G.K_I z)).divNat 2) := by
              simpa using hrem_m.divNat (by norm_num : 0 < 2)
            have hhalf_lo : 0 ≤ (((Ival.pt P Θ_no_x.hi).sub (G.K_I z)).divNat 2).lo := by
              unfold Ival.divNat fdiv; exact Int.ediv_nonneg hz_ok.1 (by norm_num)
            have hhalf_le := hhalf_m.lo_le_hi
            have hs2_m : Mem P (2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts z) / 2))
                (Ival.scaleNat 2 ((((Ival.pt P Θ_no_x.hi).sub (G.K_I z)).divNat 2).sinOnHalfPi G.m)) := by
              simpa using (hhalf_m.sinOnHalfPi G.m hG.hpi (by linarith [hhalf_lo, hhalf_le, hz_ok.2]) hz_ok.2).scaleNat 2
            simp only [List.getElem_map]
            exact ((hG.h2sinHalfK_mem z hz_int).mul hs2_m).mul (mem_pt P (S.piNorm_hi z + M_final z))).2
        have hmin_le : min ((1 / 2 : ℝ) * (((L4.map fun item => item.2.2.1).sum) ^ 2 -
              (L4.map fun item => item.2.2.1 ^ 2).sum) * ((Rmax : ℝ) / (2 : ℝ) ^ P))
            (L4.map fun item => (2 * Real.sin (item.2.2.1 / 2)) *
              (2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - item.2.2.1) / 2)) *
              (‖item.2.1‖ + item.2.2.2)).sum ≤
            ((min erot1_I.hi erot2_I.hi : ℤ) : ℝ) / (2 : ℝ) ^ P := by
          rcases le_total erot1_I.hi erot2_I.hi with h | h
          · rw [min_eq_left h]; exact le_trans (min_le_left _ _) herot1_le
          · rw [min_eq_right h]; exact le_trans (min_le_right _ _) herot2_le
        exact le_trans hmin_le (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right _ _)) (scale_pos P).le)
      · simp only [he2, Bool.false_eq_true, ↓reduceIte]
        exact le_trans (min_le_left _ _) (le_trans herot1_le
          (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right _ _)) (scale_pos P).le))
    have hcast : ((max 0 erot_hi + max 0 epos_I.hi : ℤ) : ℝ) / (2 : ℝ) ^ P =
        ((max 0 erot_hi : ℤ) : ℝ) / (2 : ℝ) ^ P + ((max 0 epos_I.hi : ℤ) : ℝ) / (2 : ℝ) ^ P := by
      push_cast; rw [add_div]
    rw [hcast]; linarith

private lemma checkEdgeOverlapKind_sound {P : ℕ}
    (C : CapComplex) (FD : CapFanData C)
    (pts : Fin C.n → E3) (G : CapGeomData P C) (hG : CapGeomSound C FD pts G)
    (S : EdgeRefSummary P C)
    {φ' : Finset E3 → E3 → E2} {q0 : Fin C.n → E2}
    {barS_no_x ins L_noRoot : List (Fin C.n)}
    (hbar_no_x_nd : barS_no_x.Nodup) (hL_nd : L_noRoot.Nodup)
    (hbar_no_x_int : ∀ v ∈ barS_no_x, C.nRim ≤ v.val)
    (hins_sub_L : ∀ z ∈ ins, z ∈ L_noRoot)
    (hL_sub_bar : ∀ z ∈ L_noRoot, z ∈ barS_no_x)
    (hx_int : C.nRim ≤ S.x.val)
    (hdpdx_m : ∀ v : Fin C.n, C.nRim ≤ v.val →
      Mem P (Real.sin (vertexDefect FD.cwFan pts v) * (q0 v 0) -
             (1 - Real.cos (vertexDefect FD.cwFan pts v)) * (q0 v 1)) (S.dpEx_I v) ∧
      Mem P ((1 - Real.cos (vertexDefect FD.cwFan pts v)) * (q0 v 0) +
             Real.sin (vertexDefect FD.cwFan pts v) * (q0 v 1)) (S.dxEx_I v))
    (hfR_mem_F : C.faceFinset pts S.fR ∈ C.faceFinsets pts)
    (hfL_mem_F : C.faceFinset pts S.fL ∈ C.faceFinsets pts)
    (hfR_ne_fL : C.faceFinset pts S.fR ≠ C.faceFinset pts S.fL)
    (hfR_eq : C.faceFinset pts S.fR = {pts S.p, pts S.x, pts S.wR})
    (hfL_eq : C.faceFinset pts S.fL = {pts S.x, pts S.p, pts S.wL})
    (hL_pos : 0 < dist (pts S.p) (pts S.x))
    (hpR' : φ' (C.faceFinset pts S.fR) (pts S.p) = mkE2 (dist (pts S.p) (pts S.x)) 0)
    (hxR' : φ' (C.faceFinset pts S.fR) (pts S.x) = mkE2 0 0)
    {aR hR aL hL : ℝ}
    (hwR_mk : φ' (C.faceFinset pts S.fR) (pts S.wR) = mkE2 aR (-hR))
    (Φ_full : Rigid2D)
    (hxL' : φ' (C.faceFinset pts S.fL) (pts S.x) = Φ_full.apply (mkE2 0 0))
    (hpL' : φ' (C.faceFinset pts S.fL) (pts S.p) = Φ_full.apply (mkE2 (dist (pts S.p) (pts S.x)) 0))
    (hwL_mk : φ' (C.faceFinset pts S.fL) (pts S.wL) = Φ_full.apply (mkE2 aL hL))
    (hL_m : Mem P (dist (pts S.p) (pts S.x)) S.L_I)
    (haR_m : Mem P aR S.aR_I) (hhR_m : Mem P hR S.hR_I)
    (haL_m : Mem P aL S.aL_I) (hhL_m : Mem P hL S.hL_I)
    (hθ_eq : Φ_full.θ = vertexDefect FD.cwFan pts S.x + (L_noRoot.map fun z => vertexDefect FD.cwFan pts z).sum)
    {th_I dx_I dp_I : Ival P} {e_tot_hi : ℤ}
    (hth_m : Mem P Φ_full.θ th_I) (hdx_m : Mem P (Φ_full.t 0) dx_I) (hdp_m : Mem P (-(Φ_full.t 1)) dp_I)
    (hcoord0 : |Φ_full.t 0 - (sumRotDisp (L_noRoot.map fun z => (q0 z, vertexDefect FD.cwFan pts z))) 0| ≤
      (e_tot_hi : ℝ) / (2 : ℝ) ^ P)
    (hcoord1 : |-(Φ_full.t 1) - (-(sumRotDisp (L_noRoot.map fun z => (q0 z, vertexDefect FD.cwFan pts z))) 1)| ≤
      (e_tot_hi : ℝ) / (2 : ℝ) ^ P)
    (kind : EdgeOverlapKind P)
    (hovOk : checkEdgeOverlapKind C G S barS_no_x ins th_I dx_I dp_I e_tot_hi kind = true) :
    Overlaps (C.faceFinsets pts) φ' := by
  let θ := Φ_full.θ
  let dx := Φ_full.t 0
  let dp := -(Φ_full.t 1)
  have hdp_neg : Φ_full.t 1 = -dp := by dsimp only [dp]; ring
  let L_R := dist (pts S.p) (pts S.x)
  let Lq : List (E2 × ℝ) := L_noRoot.map fun z => (q0 z, vertexDefect FD.cwFan pts z)
  have hdx_ex_eq : (sumRotDisp Lq) 0 =
      (L_noRoot.map fun z => (1 - Real.cos (vertexDefect FD.cwFan pts z)) * (q0 z 0) +
        Real.sin (vertexDefect FD.cwFan pts z) * (q0 z 1)).sum := by
    rw [(sumRotDisp_coords Lq).1]; simp [Lq, List.map_map, Function.comp_def]
  have hdp_ex_eq : -(sumRotDisp Lq) 1 =
      (L_noRoot.map fun z => Real.sin (vertexDefect FD.cwFan pts z) * (q0 z 0) -
        (1 - Real.cos (vertexDefect FD.cwFan pts z)) * (q0 z 1)).sum := by
    rw [(sumRotDisp_coords Lq).2]; simp [Lq, List.map_map, Function.comp_def]
  unfold checkEdgeOverlapKind at hovOk
  cases kind with
  | direct t0 s0 =>
    exact overlaps_of_ival_edge_witness G.m hfR_mem_F hfL_mem_F hfR_ne_fL hfR_eq hfL_eq
      hpR' hxR' hwR_mk Φ_full rfl rfl hdp_neg hxL' hpL' hwL_mk
      hG.hpi hL_m haR_m hhR_m haL_m hhL_m hth_m hdx_m hdp_m
      (mem_pt P t0) (mem_pt P s0) hovOk
  | directAw t0 =>
    dsimp only at hovOk
    have ht0_nn : 0 ≤ (t0 : ℝ) / (2 : ℝ) ^ P := by
      have h := hovOk
      unfold checkEdgeWitnessAntiwrapIval at h; dsimp only at h; simp only [decide_eq_true_eq] at h
      exact div_nonneg (by exact_mod_cast h.2.2.2.2.2.2.1) (scale_pos P).le
    have hθ_nn : 0 ≤ θ := by
      have h := hovOk
      unfold checkEdgeWitnessAntiwrapIval at h; dsimp only at h; simp only [decide_eq_true_eq] at h
      exact hth_m.nonneg_of_lo_nonneg h.2.2.2.1
    have hy_ub : -dp + ((t0 : ℝ) / (2 : ℝ) ^ P) * L_R * Real.sin θ ≤
        ((((((Ival.pt P t0).mul S.L_I).mul (G.K_I S.x)).add (Ival.pt P e_tot_hi)).add
          (sumIval (barS_no_x.map fun z =>
            let cz := (((Ival.pt P t0).mul S.L_I).mul (G.K_I z)).sub (S.dpEx_I z)
            if ins.contains z then cz else hullZero cz))).hi : ℝ) / (2 : ℝ) ^ P := by
      set u_R := ((t0 : ℝ) / (2 : ℝ) ^ P) * L_R
      have hu_nn : 0 ≤ u_R := mul_nonneg ht0_nn hL_pos.le
      have hsin_le : Real.sin θ ≤ θ := Real.sin_le hθ_nn
      have hdp_ge : (-(sumRotDisp Lq) 1) - (e_tot_hi : ℝ) / (2 : ℝ) ^ P ≤ dp := by
        have := (abs_le.mp hcoord1).1; linarith
      have hsum_ident : u_R * (L_noRoot.map fun z => vertexDefect FD.cwFan pts z).sum -
          (-(sumRotDisp Lq) 1) =
          (L_noRoot.map fun z => u_R * vertexDefect FD.cwFan pts z -
            (Real.sin (vertexDefect FD.cwFan pts z) * (q0 z 0) -
             (1 - Real.cos (vertexDefect FD.cwFan pts z)) * (q0 z 1))).sum := by
        rw [hdp_ex_eq]
        have haux : ∀ (L : List (Fin C.n)) (f g : Fin C.n → ℝ),
            u_R * (L.map f).sum - (L.map g).sum = (L.map fun z => u_R * f z - g z).sum := by
          intro L f g; induction L with
          | nil => simp
          | cons a tl ihL => simp only [List.map_cons, List.sum_cons]; linarith
        exact haux L_noRoot _ _
      have hterm_m : Mem P (u_R * vertexDefect FD.cwFan pts S.x + (e_tot_hi : ℝ) / (2 : ℝ) ^ P +
          (L_noRoot.map fun z => u_R * vertexDefect FD.cwFan pts z -
            (Real.sin (vertexDefect FD.cwFan pts z) * (q0 z 0) -
             (1 - Real.cos (vertexDefect FD.cwFan pts z)) * (q0 z 1))).sum)
          (((((Ival.pt P t0).mul S.L_I).mul (G.K_I S.x)).add (Ival.pt P e_tot_hi)).add
            (sumIval (barS_no_x.map fun z =>
              let cz := (((Ival.pt P t0).mul S.L_I).mul (G.K_I z)).sub (S.dpEx_I z)
              if ins.contains z then cz else hullZero cz))) := by
        have hu_m : Mem P u_R ((Ival.pt P t0).mul S.L_I) := (mem_pt P t0).mul hL_m
        refine ((hu_m.mul (hG.hK_mem S.x hx_int)).add (mem_pt P e_tot_hi)).add ?_
        exact mem_subset_sumIval L_noRoot ins barS_no_x hL_nd hbar_no_x_nd hins_sub_L hL_sub_bar _ _ fun z hz =>
          (hu_m.mul (hG.hK_mem z (hbar_no_x_int z hz))).sub (hdpdx_m z (hbar_no_x_int z hz)).1
      have hstep1 : -dp + u_R * Real.sin θ ≤ -dp + u_R * θ := by
        linarith [mul_le_mul_of_nonneg_left hsin_le hu_nn]
      have hstep2 : -dp + u_R * θ ≤ u_R * vertexDefect FD.cwFan pts S.x + (e_tot_hi : ℝ) / (2 : ℝ) ^ P +
          (L_noRoot.map fun z => u_R * vertexDefect FD.cwFan pts z -
            (Real.sin (vertexDefect FD.cwFan pts z) * (q0 z 0) -
             (1 - Real.cos (vertexDefect FD.cwFan pts z)) * (q0 z 1))).sum := by
        dsimp only [θ]; rw [hθ_eq, mul_add, ← hsum_ident]; linarith
      exact le_trans (le_trans hstep1 hstep2) hterm_m.2
    exact overlaps_of_ival_edge_witness_antiwrap G.m hfR_mem_F hfL_mem_F hfR_ne_fL hfR_eq hfL_eq
      hpR' hxR' hwR_mk Φ_full rfl rfl hdp_neg hxL' hpL' hwL_mk
      hG.hpi hL_m haR_m hhR_m hhL_m hth_m hdx_m hdp_m (mem_pt P t0) hy_ub hovOk
  | adapt tc =>
    exact overlaps_of_ival_adaptive_crossing G.m hfR_mem_F hfL_mem_F hfR_ne_fL hfR_eq hfL_eq
      hpR' hxR' hwR_mk Φ_full rfl rfl hdp_neg hxL' hpL' hwL_mk
      hG.hpi hL_m haR_m hhR_m hhL_m hth_m hdx_m hdp_m (mem_pt P tc) hovOk
  | base =>
    dsimp only at hovOk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hovOk
    obtain ⟨⟨hsinHi0, hsinLo0, hc_lo_nn, hc_hi_nn⟩, hbaseOk⟩ := hovOk
    have hbc := hbaseOk
    unfold checkBaseCrossingIval at hbc; dsimp only at hbc; simp only [decide_eq_true_eq] at hbc
    obtain ⟨_, _, _, hth_lo_pos, hth_hi_half, hdp_lo_pos, _, _, _, _⟩ := hbc
    set sinHi := sinPt P G.m th_I.hi
    set sinLo := sinPt P G.m th_I.lo
    set cosHi := cosPt P G.m th_I.hi
    set cosLo := cosPt P G.m th_I.lo
    set c_lo := (cosHi.div sinHi).lo
    set c_hi := (cosLo.div sinLo).hi
    set c_lo_R := (c_lo : ℝ) / (2 : ℝ) ^ P
    set c_hi_R := (c_hi : ℝ) / (2 : ℝ) ^ P
    have hth_lo_R_pos : 0 < (th_I.lo : ℝ) / (2 : ℝ) ^ P := div_pos (Int.cast_pos.mpr hth_lo_pos) (scale_pos P)
    have hth_hi_R_lt : (th_I.hi : ℝ) / (2 : ℝ) ^ P < Real.pi / 2 := by
      have h1 : (2 * th_I.hi : ℝ) < (G.piI.lo : ℝ) := by exact_mod_cast hth_hi_half
      have h2 := div_lt_div_of_pos_right h1 (scale_pos P)
      linarith [hG.hpi.1, show (2 * (th_I.hi : ℝ)) / (2 : ℝ) ^ P = 2 * ((th_I.hi : ℝ) / (2 : ℝ) ^ P) by ring]
    have hsin_lo_pos : 0 < Real.sin ((th_I.lo : ℝ) / (2 : ℝ) ^ P) := (mem_sinPt P G.m th_I.lo).pos_of_lo_pos hsinLo0
    have hsin_hi_pos : 0 < Real.sin ((th_I.hi : ℝ) / (2 : ℝ) ^ P) := (mem_sinPt P G.m th_I.hi).pos_of_lo_pos hsinHi0
    have hsin_θ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith [hth_m.1]) (by linarith [hth_m.2, Real.pi_pos])
    have hcos_hi_nn : 0 ≤ Real.cos ((th_I.hi : ℝ) / (2 : ℝ) ^ P) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hth_m.1, hth_m.2], hth_hi_R_lt.le⟩
    have hcos_θ_nn : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hth_m.1, Real.pi_pos], by linarith [hth_m.2, hth_hi_R_lt]⟩
    have hcot_lo_le : c_lo_R ≤ Real.cos θ / Real.sin θ := by
      have h1 : c_lo_R ≤ Real.cos ((th_I.hi : ℝ) / (2 : ℝ) ^ P) / Real.sin ((th_I.hi : ℝ) / (2 : ℝ) ^ P) :=
        ((mem_cosPt P G.m th_I.hi).div (mem_sinPt P G.m th_I.hi) (Or.inl hsinHi0)).1
      have hcos_le : Real.cos ((th_I.hi : ℝ) / (2 : ℝ) ^ P) ≤ Real.cos θ :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hth_m.1]) (by linarith [Real.pi_pos]) hth_m.2
      have hsin_le : Real.sin θ ≤ Real.sin ((th_I.hi : ℝ) / (2 : ℝ) ^ P) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hth_m.1, Real.pi_pos]) hth_hi_R_lt.le hth_m.2
      have h2 : Real.cos ((th_I.hi : ℝ) / (2 : ℝ) ^ P) / Real.sin ((th_I.hi : ℝ) / (2 : ℝ) ^ P) ≤ Real.cos θ / Real.sin θ := by
        rw [div_le_div_iff₀ hsin_hi_pos hsin_θ_pos]
        exact mul_le_mul hcos_le hsin_le hsin_θ_pos.le hcos_θ_nn
      exact le_trans h1 h2
    have hcot_hi_ge : Real.cos θ / Real.sin θ ≤ c_hi_R := by
      have h1 : Real.cos ((th_I.lo : ℝ) / (2 : ℝ) ^ P) / Real.sin ((th_I.lo : ℝ) / (2 : ℝ) ^ P) ≤ c_hi_R :=
        ((mem_cosPt P G.m th_I.lo).div (mem_sinPt P G.m th_I.lo) (Or.inl hsinLo0)).2
      have hcos_le : Real.cos θ ≤ Real.cos ((th_I.lo : ℝ) / (2 : ℝ) ^ P) :=
        Real.cos_le_cos_of_nonneg_of_le_pi hth_lo_R_pos.le (by linarith [hth_m.2, Real.pi_pos]) hth_m.1
      have hsin_le : Real.sin ((th_I.lo : ℝ) / (2 : ℝ) ^ P) ≤ Real.sin θ :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [hth_m.2]) hth_m.1
      have h2 : Real.cos θ / Real.sin θ ≤ Real.cos ((th_I.lo : ℝ) / (2 : ℝ) ^ P) / Real.sin ((th_I.lo : ℝ) / (2 : ℝ) ^ P) := by
        rw [div_le_div_iff₀ hsin_θ_pos hsin_lo_pos]
        have hcos_lo_nn : 0 ≤ Real.cos ((th_I.lo : ℝ) / (2 : ℝ) ^ P) := le_trans hcos_θ_nn hcos_le
        exact mul_le_mul hcos_le hsin_le hsin_lo_pos.le hcos_lo_nn
      exact le_trans h2 h1
    have hdp_pos : 0 < dp := hdp_m.pos_of_lo_pos hdp_lo_pos
    have hclo_nn : 0 ≤ c_lo_R := div_nonneg (by exact_mod_cast hc_lo_nn) (scale_pos P).le
    have hchi_nn : 0 ≤ c_hi_R := div_nonneg (by exact_mod_cast hc_hi_nn) (scale_pos P).le
    have hxs_sum_ident : ∀ c : ℝ,
        (sumRotDisp Lq) 0 + c * (-(sumRotDisp Lq) 1) =
        (L_noRoot.map fun z =>
          ((1 - Real.cos (vertexDefect FD.cwFan pts z)) * (q0 z 0) +
            Real.sin (vertexDefect FD.cwFan pts z) * (q0 z 1)) +
          c * (Real.sin (vertexDefect FD.cwFan pts z) * (q0 z 0) -
            (1 - Real.cos (vertexDefect FD.cwFan pts z)) * (q0 z 1))).sum := by
      intro c; rw [hdx_ex_eq, hdp_ex_eq]
      have haux : ∀ (L : List (Fin C.n)) (f g : Fin C.n → ℝ),
          (L.map f).sum + c * (L.map g).sum = (L.map fun z => f z + c * g z).sum := by
        intro L f g; induction L with
        | nil => simp
        | cons a tl ihL => simp only [List.map_cons, List.sum_cons]; linarith
      exact haux L_noRoot _ _
    have hxstar_m : Mem P (dx + dp * (Real.cos θ / Real.sin θ))
        ⟨((sumIval (barS_no_x.map fun z =>
            let wz := (S.dxEx_I z).add ((Ival.pt P c_lo).mul (S.dpEx_I z))
            if ins.contains z then wz else hullZero wz)).sub
          ((Ival.pt P e_tot_hi).mul (Ival.pt P (pow2 P + c_lo)))).lo,
         ((sumIval (barS_no_x.map fun z =>
            let wz := (S.dxEx_I z).add ((Ival.pt P c_hi).mul (S.dpEx_I z))
            if ins.contains z then wz else hullZero wz)).add
          ((Ival.pt P e_tot_hi).mul (Ival.pt P (pow2 P + c_hi)))).hi⟩ := by
      have hlo_sum_m : Mem P ((sumRotDisp Lq) 0 + c_lo_R * (-(sumRotDisp Lq) 1))
          (sumIval (barS_no_x.map fun z =>
            let wz := (S.dxEx_I z).add ((Ival.pt P c_lo).mul (S.dpEx_I z))
            if ins.contains z then wz else hullZero wz)) := by
        rw [hxs_sum_ident]
        exact mem_subset_sumIval L_noRoot ins barS_no_x hL_nd hbar_no_x_nd hins_sub_L hL_sub_bar _ _ fun z hz =>
          (hdpdx_m z (hbar_no_x_int z hz)).2.add ((mem_pt P c_lo).mul (hdpdx_m z (hbar_no_x_int z hz)).1)
      have hhi_sum_m : Mem P ((sumRotDisp Lq) 0 + c_hi_R * (-(sumRotDisp Lq) 1))
          (sumIval (barS_no_x.map fun z =>
            let wz := (S.dxEx_I z).add ((Ival.pt P c_hi).mul (S.dpEx_I z))
            if ins.contains z then wz else hullZero wz)) := by
        rw [hxs_sum_ident]
        exact mem_subset_sumIval L_noRoot ins barS_no_x hL_nd hbar_no_x_nd hins_sub_L hL_sub_bar _ _ fun z hz =>
          (hdpdx_m z (hbar_no_x_int z hz)).2.add ((mem_pt P c_hi).mul (hdpdx_m z (hbar_no_x_int z hz)).1)
      have h1_lo : Mem P (1 + c_lo_R) (Ival.pt P (pow2 P + c_lo)) := by
        have heq : ((pow2 P + c_lo : ℤ) : ℝ) / (2 : ℝ) ^ P = 1 + c_lo_R := by
          dsimp only [c_lo_R]; push_cast; rw [pow2_eq, add_div, div_self (scale_pos P).ne']
        rw [← heq]; exact mem_pt P _
      have h1_hi : Mem P (1 + c_hi_R) (Ival.pt P (pow2 P + c_hi)) := by
        have heq : ((pow2 P + c_hi : ℤ) : ℝ) / (2 : ℝ) ^ P = 1 + c_hi_R := by
          dsimp only [c_hi_R]; push_cast; rw [pow2_eq, add_div, div_self (scale_pos P).ne']
        rw [← heq]; exact mem_pt P _
      have herr_lo_m := (mem_pt P e_tot_hi).mul h1_lo
      have herr_hi_m := (mem_pt P e_tot_hi).mul h1_hi
      have hlo_sub_m := hlo_sum_m.sub herr_lo_m
      have hhi_add_m := hhi_sum_m.add herr_hi_m
      have hdx_b := abs_le.mp hcoord0
      have hdp_b := abs_le.mp hcoord1
      refine ⟨le_trans hlo_sub_m.1 ?_, le_trans ?_ hhi_add_m.2⟩
      · have h1 : dx + dp * c_lo_R ≤ dx + dp * (Real.cos θ / Real.sin θ) := by
          linarith [mul_le_mul_of_nonneg_left hcot_lo_le hdp_pos.le]
        have h2 : c_lo_R * ((-(sumRotDisp Lq) 1) - (e_tot_hi : ℝ) / (2 : ℝ) ^ P) ≤ c_lo_R * dp :=
          mul_le_mul_of_nonneg_left (by linarith) hclo_nn
        linarith
      · have h1 : dx + dp * (Real.cos θ / Real.sin θ) ≤ dx + dp * c_hi_R := by
          linarith [mul_le_mul_of_nonneg_left hcot_hi_ge hdp_pos.le]
        have h2 : c_hi_R * dp ≤ c_hi_R * ((-(sumRotDisp Lq) 1) + (e_tot_hi : ℝ) / (2 : ℝ) ^ P) :=
          mul_le_mul_of_nonneg_left (by linarith) hchi_nn
        linarith
    exact overlaps_of_ival_base_crossing G.m hfR_mem_F hfL_mem_F hfR_ne_fL hfR_eq hfL_eq
      hpR' hxR' hwR_mk Φ_full rfl rfl hdp_neg hxL' hpL' hwL_mk
      hG.hpi hL_m hhR_m hhL_m hth_m hdp_m hxstar_m hbaseOk

private lemma isCyclicTriple_opposite_false {n : ℕ} {f : Fin n × Fin n × Fin n}
    {a b c d : Fin n} (h12 : f.1 ≠ f.2.1) (h23 : f.2.1 ≠ f.2.2) (h31 : f.2.2 ≠ f.1)
    (h1 : isCyclicTriple f a b c = true) (h2 : isCyclicTriple f d b a = true) : False := by
  unfold isCyclicTriple at h1 h2
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1 h2
  rcases h1 with (⟨⟨p1, p2⟩, p3⟩ | ⟨⟨p1, p2⟩, p3⟩) | ⟨⟨p1, p2⟩, p3⟩ <;>
    rcases h2 with (⟨⟨q1, q2⟩, q3⟩ | ⟨⟨q1, q2⟩, q3⟩) | ⟨⟨q1, q2⟩, q3⟩ <;>
    simp_all

private lemma isCyclicTriple_third_unique {n : ℕ} {f : Fin n × Fin n × Fin n}
    {a b c d : Fin n} (h12 : f.1 ≠ f.2.1) (h23 : f.2.1 ≠ f.2.2) (h31 : f.2.2 ≠ f.1)
    (h1 : isCyclicTriple f a b c = true) (h2 : isCyclicTriple f d a b = true) : d = c := by
  unfold isCyclicTriple at h1 h2
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1 h2
  rcases h1 with (⟨⟨p1, p2⟩, p3⟩ | ⟨⟨p1, p2⟩, p3⟩) | ⟨⟨p1, p2⟩, p3⟩ <;>
    rcases h2 with (⟨⟨q1, q2⟩, q3⟩ | ⟨⟨q1, q2⟩, q3⟩) | ⟨⟨q1, q2⟩, q3⟩ <;>
    simp_all

set_option maxHeartbeats 600000 in
/-- **Main Soundness Theorem for `checkEdgeClauseCert`**:
If `checkEdgeClauseCert C FD G S cert = true`, then for ANY non-overlapping development `φ` of
`C.faceFinsets pts` with dual spanning tree `Tstar` and rim forest `par`, it is IMPOSSIBLE for
`par cert.x = cert.p`, `cert.ins ⊆ S_x \ {x}`, and `cert.outs ∩ (S_x \ {x}) = ∅` to hold simultaneously! -/
theorem edgeClauseCert_sound {P : ℕ}
    (C : CapComplex) (FD : CapFanData C) (hFD : checkCapFanData C FD = true)
    (pts : Fin C.n → E3) (G : CapGeomData P C) (hG : CapGeomSound C FD pts G)
    (S : EdgeRefSummary P C) (hS : EdgeRefSound C FD pts G S)
    (cert : EdgeClauseCert P C)
    (hc : checkEdgeClauseCert C FD G S cert = true)
    {φ : Finset E3 → E3 → E2} {par : Fin C.n → Fin C.n} {Tstar : Finset C.EdgeIdx}
    (hdev : IsDevelopment (C.faceFinsets pts) φ)
    (hno : ¬ Overlaps (C.faceFinsets pts) φ)
    (hrim : C.IsRimForest par)
    (hTconn : C.dualGraph.Connected Tstar)
    (hhinged : ∀ k ∈ Tstar, Hinged φ (C.faceFinset pts (C.face1 k)) (C.faceFinset pts (C.face2 k)))
    (hcompl : ∀ k : C.EdgeIdx, k ∉ Tstar ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1)
    (hdual : ∀ (u : Fin C.n), C.nRim ≤ u.val → ∀ (k₀ : C.EdgeIdx),
      (C.intEdges[k₀] = (u, par u) ∨ C.intEdges[k₀] = (par u, u)) →
      ∀ (P : List C.EdgeIdx), C.dualGraph.IsTrail Tstar (C.face1 k₀) (C.face2 k₀) P →
      ∀ k ∈ Tstar,
        (k ∈ P ↔
          (FinGraph.IsAncestor C.rimVerts par u C.intEdges[k].1 ↔
            ¬ FinGraph.IsAncestor C.rimVerts par u C.intEdges[k].2)))
    (hpar_x : par cert.x = cert.p)
    (hins : ∀ z ∈ cert.ins, FinGraph.IsAncestor C.rimVerts par cert.x z ∧ z ≠ cert.x)
    (houts : ∀ u ∈ cert.outs, ¬ (FinGraph.IsAncestor C.rimVerts par cert.x u ∧ u ≠ cert.x)) :
    False := by
  classical
  have hFDspec := checkCapFanData_spec hFD
  unfold checkEdgeClauseCert at hc
  dsimp only at hc
  have hbasic : ((cert.x == S.x) && (cert.p == S.p) &&
      listNodup cert.ins && listNodup cert.barS && cert.barS.contains S.x &&
      cert.barS.all (fun v => decide (C.nRim ≤ v.val)) &&
      cert.barS.all (fun v => (FD.cwFan v).all fun u =>
        decide (u.val < C.nRim ∨ u == S.p ∨ u == S.x ∨ cert.outs.contains u ∨ cert.barS.contains u))) = true := by
    by_contra h
    have hf : ((cert.x == S.x) && (cert.p == S.p) &&
        listNodup cert.ins && listNodup cert.barS && cert.barS.contains S.x &&
        cert.barS.all (fun v => decide (C.nRim ≤ v.val)) &&
        cert.barS.all (fun v => (FD.cwFan v).all fun u =>
          decide (u.val < C.nRim ∨ u == S.p ∨ u == S.x ∨ cert.outs.contains u ∨ cert.barS.contains u))) = false :=
      Bool.eq_false_iff.mpr h
    rw [hf] at hc; simp only [Bool.not_false, ↓reduceIte] at hc; exact Bool.false_ne_true hc
  rw [hbasic] at hc
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
  have hbasic' := hbasic
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem,
    decide_eq_true_eq] at hbasic'
  obtain ⟨⟨⟨⟨⟨⟨hx_eq, hp_eq⟩, hins_nd_b⟩, hbar_nd_b⟩, hx_bar⟩, hbar_int⟩, hbar_closed⟩ := hbasic'
  have hins_nd : cert.ins.Nodup := nodup_of_listNodup hins_nd_b
  have hbar_nd : cert.barS.Nodup := nodup_of_listNodup hbar_nd_b
  rw [hx_eq] at hpar_x hins houts
  rw [hp_eq] at hpar_x
  have hx_int : C.nRim ≤ S.x.val := hbar_int S.x hx_bar
  have hbarS_sub : ∀ z : Fin C.n, FinGraph.IsAncestor C.rimVerts par S.x z → z ∈ cert.barS :=
    isAncestor_mem_barS hFD hrim hx_int hpar_x hx_bar houts fun v hv u hu => by
      simpa only [beq_iff_eq, List.contains_iff_mem] using hbar_closed v hv u hu
  cases hvac : cert.vacuous with
  | true =>
    rw [hvac] at hc
    simp only [↓reduceIte, List.any_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
      List.contains_iff_mem] at hc
    obtain ⟨z, hz_ins, hz_bad⟩ := hc
    obtain ⟨hanc, hne⟩ := hins z hz_ins
    rcases hz_bad with (rfl | hout) | hnotbar
    · exact hne rfl
    · exact houts z hout ⟨hanc, hne⟩
    · have hm := List.contains_iff_mem.mpr (hbarS_sub z hanc)
      rw [hnotbar] at hm; exact Bool.false_ne_true hm
  | false =>
    rw [hvac] at hc
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    have ⟨hc7, hovOk⟩ := Bool.and_eq_true_iff.mp hc
    have ⟨hc6, hthetaOk⟩ := Bool.and_eq_true_iff.mp hc7
    have ⟨hc5, hfanFpOk⟩ := Bool.and_eq_true_iff.mp hc6
    have ⟨hc4, hinitNonneg⟩ := Bool.and_eq_true_iff.mp hc5
    have ⟨hc3, hhasBound⟩ := Bool.and_eq_true_iff.mp hc4
    have ⟨hc2, hglobValid⟩ := Bool.and_eq_true_iff.mp hc3
    have ⟨hc1, hrbValid⟩ := Bool.and_eq_true_iff.mp hc2
    have ⟨_, hdqOk⟩ := Bool.and_eq_true_iff.mp hc1
    have hfR_def := hS.hfR
    have hfL_def := hS.hfL
    have hcycR := hS.hcycR
    have hcycL := hS.hcycL
    obtain ⟨par0, hrim0, U0, q0, hU0_ref, hU0_x, hU0_p, hU0_wR, hq0_m, hδ0_nn, hδ0_le, hq0Norm, hdpdx_m, hfan_q0, hf0_spec, hglob_spec⟩ := hS.hexists
    have hfR_mem_F : C.faceFinset pts S.fR ∈ C.faceFinsets pts := cap_faceFinset_mem C pts S.fR
    have hfL_mem_F : C.faceFinset pts S.fL ∈ C.faceFinsets pts := cap_faceFinset_mem C pts S.fL
    have hfR_eq : C.faceFinset pts S.fR = {pts S.p, pts S.x, pts S.wR} :=
      face3_eq_of_isCyclicTriple pts hcycR
    have hfL_eq : C.faceFinset pts S.fL = {pts S.x, pts S.p, pts S.wL} :=
      face3_eq_of_isCyclicTriple pts hcycL
    have hfR_ne_fL : C.faceFinset pts S.fR ≠ C.faceFinset pts S.fL := by
      intro heq
      have hfi : S.fR = S.fL := hG.hface_inj heq
      have hadj : primalAdj C.intEdges S.x S.p := hpar_x ▸ hrim.2.1 S.x hx_int
      rcases hadj with hm | hm
      · obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hm
        let ek : C.EdgeIdx := ⟨k, hk⟩
        obtain ⟨f1, f2, h1, h2, hpair⟩ := hFDspec.2 ek
        have he1 : C.intEdges[ek].1 = S.x := congrArg Prod.fst hkeq
        have he2 : C.intEdges[ek].2 = S.p := congrArg Prod.snd hkeq
        rw [he1, he2] at h1 h2
        have eq1 : S.fL = f1 := Option.some.inj (hfL_def.symm.trans h1)
        have eq2 : S.fR = f2 := Option.some.inj (hfR_def.symm.trans h2)
        have hne12 : C.face1 ek ≠ C.face2 ek := C.face1_ne_face2 ek
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne12 (eq1.symm.trans (hfi.symm.trans eq2))
        · exact hne12 (eq2.symm.trans (hfi.trans eq1))
      · obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hm
        let ek : C.EdgeIdx := ⟨k, hk⟩
        obtain ⟨f1, f2, h1, h2, hpair⟩ := hFDspec.2 ek
        have he1 : C.intEdges[ek].1 = S.p := congrArg Prod.fst hkeq
        have he2 : C.intEdges[ek].2 = S.x := congrArg Prod.snd hkeq
        rw [he1, he2] at h1 h2
        have eq1 : S.fR = f1 := Option.some.inj (hfR_def.symm.trans h1)
        have eq2 : S.fL = f2 := Option.some.inj (hfL_def.symm.trans h2)
        have hne12 : C.face1 ek ≠ C.face2 ek := C.face1_ne_face2 ek
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne12 (eq1.symm.trans (hfi.trans eq2))
        · exact hne12 (eq2.symm.trans (hfi.symm.trans eq1))
    have hL_pos : 0 < dist (pts S.p) (pts S.x) := by
      have hadj := hpar_x ▸ hrim.2.1 S.x hx_int
      rw [dist_comm]
      exact (hG.hdist_adj_mem S.x S.p hadj).1.pos_of_lo_pos (hG.hdist_adj_mem S.x S.p hadj).2
    have hhR_pos : 0 < triHeight3D (pts S.p) (pts S.x) (pts S.wR) := by
      have hh := hG.hheight_face S.fR
      unfold isCyclicTriple at hcycR; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcycR
      rcases hcycR with (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩
      · rw [← h1, ← h2, ← h3]; exact hh.1
      · rw [← h3, ← h1, ← h2]; exact hh.2.2
      · rw [← h2, ← h3, ← h1]; exact hh.2.1
    obtain ⟨φ', hdev', hhinged_iff, hov_iff, hxR', hpR', hwR', hdetR'⟩ :=
      exists_normalized_development hdev hfR_mem_F hfR_eq hL_pos hhR_pos
    have hno' : ¬ Overlaps (C.faceFinsets pts) φ' := fun h => hno (hov_iff.mpr h)
    have hhinged' : ∀ k ∈ Tstar, Hinged φ' (C.faceFinset pts (C.face1 k)) (C.faceFinset pts (C.face2 k)) :=
      fun k hk => (hhinged_iff _ _).mp (hhinged k hk)
    have hanchor' : ∀ v : Fin C.n, memFace v C.faces[S.fR] → φ' (C.faceFinset pts S.fR) (pts v) = U0 S.fR v := by
      intro v hv
      have hmem : v = S.p ∨ v = S.x ∨ v = S.wR := by
        unfold isCyclicTriple at hcycR; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcycR
        unfold memFace at hv
        rcases hcycR with (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩
        · rw [h1, h2, h3] at hv; exact hv
        · rw [h1, h2, h3] at hv; rcases hv with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h
        · rw [h1, h2, h3] at hv; rcases hv with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h)
      rcases hmem with rfl | rfl | rfl
      · rw [hpR', hU0_p]
      · rw [hxR', hU0_x]
      · rw [hwR', hU0_wR]
    have hpos_fR' : 0 < det2 (φ' (C.faceFinset pts S.fR) (pts C.faces[S.fR].1))
        (φ' (C.faceFinset pts S.fR) (pts C.faces[S.fR].2.1))
        (φ' (C.faceFinset pts S.fR) (pts C.faces[S.fR].2.2)) := by
      unfold isCyclicTriple at hcycR; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcycR
      rcases hcycR with (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩
      · rw [h1, h2, h3]; exact hdetR'
      · rw [h1, h2, h3, det2_cyclic, det2_cyclic]; exact hdetR'
      · rw [h1, h2, h3, det2_cyclic]; exact hdetR'
    have hpos_all' := all_faces_pos_det2 C FD hFD pts hG.hface_inj hG.hdist_face
      (fun fi => (hG.hheight_face fi).1) φ' hdev' hno' Tstar hTconn hhinged' S.fR hpos_fR'
    let barS := cert.barS
    let barS_no_x := barS.filter fun v => v != S.x
    have hbar_no_x_nd : barS_no_x.Nodup := hbar_nd.filter _
    have hbar_no_x_int : ∀ v ∈ barS_no_x, C.nRim ≤ v.val := fun v hv => hbar_int v (List.mem_filter.mp hv).1
    have hdq_valid : (cert.useRb || cert.fanFp?.isSome) = true →
        ∀ w ∈ barS_no_x, ∀ u ∈ barS,
          0 ≤ (lookupDq cert.dqPairs w u : ℝ) / (2 : ℝ) ^ P ∧
          ‖q0 w - q0 u‖ ≤ (lookupDq cert.dqPairs w u : ℝ) / (2 : ℝ) ^ P := by
      intro hneed w hw u hu
      simp only [hneed, ↓reduceIte, List.all_eq_true] at hdqOk
      have h := hdqOk w hw u hu
      by_cases hwu : w = u
      · subst hwu; simp [lookupDq]
      · have hne : (w == u) = false := beq_eq_false_iff_ne.mpr hwu
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
        refine ⟨div_nonneg (by exact_mod_cast h.1) (scale_pos P).le, ?_⟩
        exact norm_sub_le_of_checkDist2Le (hq0_m w (hbar_no_x_int w hw)) (hq0_m u (hbar_int u hu)) h.2
    let rbOpt : Option ℤ := if cert.useRb then computeRbBound C G S barS barS_no_x cert.dqPairs else none
    let M_init : Fin C.n → ℤ := fun z =>
      match rbOpt, (if cert.useGlob then S.M_glob_hi? else none) with
      | some m_rb, some m_g => min (m_rb + S.δ0_hi z) (m_g z)
      | some m_rb, none => m_rb + S.δ0_hi z
      | none, some m_g => m_g z
      | none, none => 0
    have hinit_bound : ∀ z : Fin C.n, FinGraph.IsAncestor C.rimVerts par S.x z → z ≠ S.x →
        ‖uPreOf C FD pts φ' par z - q0 z‖ ≤ (M_init z : ℝ) / (2 : ℝ) ^ P := by
      intro z hanc hne
      have hz_bar : z ∈ barS_no_x := List.mem_filter.mpr ⟨hbarS_sub z hanc, bne_iff_ne.mpr hne⟩
      have hz_int : C.nRim ≤ z.val := hbar_int z (hbarS_sub z hanc)
      dsimp only [M_init, rbOpt]
      by_cases huseR : cert.useRb = true
      · simp only [huseR, ↓reduceIte] at hrbValid ⊢
        cases hrb : computeRbBound C G S barS barS_no_x cert.dqPairs with
        | none =>
          have hrbV : (computeRbBound C G S barS barS_no_x cert.dqPairs).isSome = true := hrbValid
          rw [hrb] at hrbV; simp at hrbV
        | some m_rb =>
          have h1 := computeRbBound_sound C FD hFD pts G hG S hdev' hno' hpos_all' hrim hTconn hhinged' hcompl hdual
            hrim0 hU0_ref hx_int hpar_x hfR_def hanchor' hδ0_nn hδ0_le hf0_spec hbar_nd hx_bar hbar_int hbarS_sub
            (fun w hw u hu => (hdq_valid (by simp [huseR]) w hw u hu).2) hrb z hanc hne
          by_cases huseG : cert.useGlob = true
          · simp only [huseG, ↓reduceIte] at hglobValid ⊢
            cases hmg : S.M_glob_hi? with
            | none => rw [hmg] at hglobValid; simp at hglobValid
            | some m_g =>
              have h2 := hglob_spec m_g hmg φ' par Tstar hdev' hno' hpos_all' hrim hTconn hhinged' hcompl hanchor' z hz_int
              rcases le_total (m_rb + S.δ0_hi z) (m_g z) with hm | hm
              · dsimp only; rw [min_eq_left hm]; exact h1
              · dsimp only; rw [min_eq_right hm]; exact h2
          · simp only [huseG, Bool.false_eq_true, ↓reduceIte]; exact h1
      · simp only [huseR, Bool.false_eq_true, ↓reduceIte]
        have huseG : cert.useGlob = true := by
          have hne_bar : barS_no_x.isEmpty = false := by
            cases h : barS_no_x with
            | nil => rw [h] at hz_bar; cases hz_bar
            | cons _ _ => rfl
          have hb : (barS_no_x.isEmpty || cert.useRb || cert.useGlob) = true := hhasBound
          rw [hne_bar, Bool.eq_false_iff.mpr huseR] at hb; simpa using hb
        simp only [huseG, ↓reduceIte] at hglobValid ⊢
        cases hmg : S.M_glob_hi? with
        | none => rw [hmg] at hglobValid; simp at hglobValid
        | some m_g =>
          exact hglob_spec m_g hmg φ' par Tstar hdev' hno' hpos_all' hrim hTconn hhinged' hcompl hanchor' z hz_int
    let M_final : Fin C.n → ℤ := fun z =>
      match cert.fanFp? with
      | none => M_init z
      | some ffp => if ffp.T.contains z then lookupInt ffp.M_try z else max 1 (M_init z)
    have hfinal_nn : ∀ z ∈ barS_no_x, 0 ≤ M_final z := by
      intro z hz
      have h0 : 0 ≤ M_init z := by
        have := List.all_eq_true.mp hinitNonneg z hz; simpa using this
      dsimp only [M_final]
      cases hffp : cert.fanFp? with
      | none => exact h0
      | some ffp =>
        rw [hffp] at hfanFpOk
        unfold checkFanFp at hfanFpOk; dsimp only at hfanFpOk
        simp only [Bool.and_eq_true, List.all_eq_true] at hfanFpOk
        dsimp only
        split_ifs with hzT
        · have h := hfanFpOk.2 z (List.contains_iff_mem.mp hzT)
          simp only [decide_eq_true_eq] at h; omega
        · omega
    have hfinal_bound : ∀ z : Fin C.n, FinGraph.IsAncestor C.rimVerts par S.x z → z ≠ S.x →
        ‖uPreOf C FD pts φ' par z - q0 z‖ ≤ (M_final z : ℝ) / (2 : ℝ) ^ P := by
      cases hffp : cert.fanFp? with
      | none =>
        intro z hanc hne; dsimp only [M_final]; rw [hffp]; exact hinit_bound z hanc hne
      | some ffp =>
        rw [hffp] at hfanFpOk
        intro z hanc hne
        dsimp only [M_final]; rw [hffp]
        exact checkFanFp_sound C FD hFD pts G hG S hdev' hno' hpos_all' hrim hhinged' hcompl
          hx_int hpar_x hfR_def hxR' hpR' hfan_q0 hbar_nd hbar_int hbarS_sub
          (hdq_valid (by simp [hffp])) M_init hinit_bound ffp hfanFpOk z hanc hne
    obtain ⟨fiR, hfiR_def, hfiR_ent, _, _, hpos_x'⟩ :=
      entryFaceIdx_spec C FD hFD pts φ' hpos_all' par hrim hx_int
    have hent_eq : entryFaceOf C FD pts par S.x = C.faceFinset pts S.fR := by
      rw [hpar_x] at hfiR_def
      exact hfiR_ent.symm.trans (congrArg _ (Option.some.inj (hfiR_def.symm.trans hfR_def)))
    have hupre_x : uPreOf C FD pts φ' par S.x = mkE2 0 0 := by
      unfold uPreOf; rw [hent_eq, hxR']
    have hthm1 := (cap_cut_rotation_product_and_prefixes C FD hFD pts hG.hface_inj hG.hdist_pos hG.hheight_fan
      φ' hdev' hno' par Tstar hrim hhinged' hcompl C.n S.x hx_int (by omega) hpos_x').1
    let L_noRoot := cutVertsNoRootFuel C FD par (C.n + 1) S.x S.p
    have hL_spec := cutVertsNoRootFuel_spec C FD hFD par hrim (C.n + 1) S.x hx_int (by omega)
    rw [hpar_x] at hL_spec
    have hL_nd : L_noRoot.Nodup := hL_spec.1
    have hL_sub_bar : ∀ z ∈ L_noRoot, z ∈ barS_no_x := by
      intro z hz
      obtain ⟨hanc, hne⟩ := (hL_spec.2 z).mp hz
      exact List.mem_filter.mpr ⟨hbarS_sub z hanc, bne_iff_ne.mpr hne⟩
    have hins_sub_L : ∀ z ∈ cert.ins, z ∈ L_noRoot := fun z hz => (hL_spec.2 z).mpr (hins z hz)
    have hins_sub_bar : ∀ z ∈ cert.ins, z ∈ barS_no_x := fun z hz => hL_sub_bar z (hins_sub_L z hz)
    have hlast_eq : (rotateAfter (FD.cwFan S.x) S.p).getLast? = some S.wL := by
      have hx_spec := hFDspec.1 S.x hx_int
      have hp_mem : S.p ∈ FD.cwFan S.x := (hx_spec.2.2.1 S.p).mpr (hpar_x ▸ hrim.2.1 S.x hx_int)
      obtain ⟨pre_r, post_r, hfan_eq, hrot_eq⟩ := rotateAfter_spec hp_mem
      have hlen : (rotateAfter (FD.cwFan S.x) S.p).length + 1 = (FD.cwFan S.x).length := by
        rw [hrot_eq, hfan_eq, List.length_append, List.length_append, List.length_cons]; omega
      have hne_rot : rotateAfter (FD.cwFan S.x) S.p ≠ [] := by
        intro heq; rw [heq, List.length_nil] at hlen; have := hx_spec.1; omega
      have hgl_some : ∃ last, (rotateAfter (FD.cwFan S.x) S.p).getLast? = some last :=
        ⟨(rotateAfter (FD.cwFan S.x) S.p).getLast hne_rot, List.getLast?_eq_some_getLast hne_rot⟩
      obtain ⟨last, hlast⟩ := hgl_some
      have hpair : (last, S.p) ∈ cyclicPairs (FD.cwFan S.x) := by
        apply (cyclicPairs_rotateAfter_perm hp_mem).subset
        cases hrot : rotateAfter (FD.cwFan S.x) S.p with
        | nil => exact absurd hrot hne_rot
        | cons a tl =>
          rw [hrot] at hlast
          have hmem_gl : ∀ (l : List (Fin C.n)) (prev : Fin C.n) (b : Fin C.n),
              (prev :: l).getLast? = some b → (b, S.p) ∈ cyclicPairsGo S.p prev l := by
            intro l; induction l with
            | nil => intro prev b hb; simp at hb; subst hb; simp [cyclicPairsGo]
            | cons c t ihl =>
              intro prev b hb
              have : (c :: t).getLast? = some b := by simpa using hb
              exact List.mem_cons_of_mem _ (ihl c b this)
          exact List.mem_cons_of_mem _ (hmem_gl tl a last hlast)
      obtain ⟨fi, _, hfi_cyc⟩ := hx_spec.2.2.2.1 (last, S.p) hpair
      have hfi_eq : fi = S.fL := by
        have hadj := hpar_x ▸ hrim.2.1 S.x hx_int
        have hmem_fi : edgeInFace (S.x, S.p) C.faces[fi] :=
          ⟨memFace_of_isCyclicTriple hfi_cyc (Or.inr (Or.inl rfl)), memFace_of_isCyclicTriple hfi_cyc (Or.inr (Or.inr rfl))⟩
        have hfi_ne_fR : fi ≠ S.fR := by
          intro heq; subst heq
          have hd := hG.hdist_face S.fR; have hh := hG.hheight_face S.fR
          have hne_v := ne_of_triHeight3D_pos hd.1 hh.1
          have h12 : C.faces[S.fR].1 ≠ C.faces[S.fR].2.1 := fun h => hne_v.1 (congrArg pts h)
          have h23 : C.faces[S.fR].2.1 ≠ C.faces[S.fR].2.2 := fun h => hne_v.2.2 (congrArg pts h.symm)
          have h31 : C.faces[S.fR].2.2 ≠ C.faces[S.fR].1 := fun h => hne_v.2.1 (congrArg pts h)
          exact isCyclicTriple_opposite_false h12 h23 h31 hcycR hfi_cyc
        have hk_ex : ∃ k : C.EdgeIdx, C.intEdges[k] = (S.x, S.p) ∨ C.intEdges[k] = (S.p, S.x) := by
          rcases hadj with h | h <;> obtain ⟨k, hk⟩ := List.getElem_of_mem h
          · exact ⟨⟨k, hk.1⟩, Or.inl hk.2⟩
          · exact ⟨⟨k, hk.1⟩, Or.inr hk.2⟩
        obtain ⟨k, hk⟩ := hk_ex
        obtain ⟨f1, f2, h1, h2, hpair_k⟩ := hFDspec.2 k
        have hfRL_pair : (S.fR = C.face1 k ∧ S.fL = C.face2 k) ∨ (S.fR = C.face2 k ∧ S.fL = C.face1 k) := by
          rcases hk with hk | hk
          · rw [hk] at h1 h2
            have e1 := Option.some.inj (hfL_def.symm.trans h1)
            have e2 := Option.some.inj (hfR_def.symm.trans h2)
            rcases hpair_k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr ⟨e2, e1⟩
            · exact Or.inl ⟨e2, e1⟩
          · rw [hk] at h1 h2
            have e1 := Option.some.inj (hfR_def.symm.trans h1)
            have e2 := Option.some.inj (hfL_def.symm.trans h2)
            rcases hpair_k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨e1, e2⟩
            · exact Or.inr ⟨e1, e2⟩
        have hfi_in : edgeInFace C.intEdges[k] C.faces[fi] := by
          rcases hk with hk | hk
          · rw [hk]; exact hmem_fi
          · rw [hk]; exact ⟨hmem_fi.2, hmem_fi.1⟩
        have hfi_either := (C.edgeInFace_iff_eq_face1_or_face2 k fi).mp hfi_in
        rcases hfRL_pair with ⟨hR1, hL2⟩ | ⟨hR2, hL1⟩ <;> rcases hfi_either with h | h
        · exact absurd (h.trans hR1.symm) hfi_ne_fR
        · exact h.trans hL2.symm
        · exact h.trans hL1.symm
        · exact absurd (h.trans hR2.symm) hfi_ne_fR
      subst hfi_eq
      have hlast_eq_wL : last = S.wL := by
        have hd := hG.hdist_face S.fL; have hh := hG.hheight_face S.fL
        have hne_v := ne_of_triHeight3D_pos hd.1 hh.1
        have h12 : C.faces[S.fL].1 ≠ C.faces[S.fL].2.1 := fun h => hne_v.1 (congrArg pts h)
        have h23 : C.faces[S.fL].2.1 ≠ C.faces[S.fL].2.2 := fun h => hne_v.2.2 (congrArg pts h.symm)
        have h31 : C.faces[S.fL].2.2 ≠ C.faces[S.fL].1 := fun h => hne_v.2.1 (congrArg pts h)
        exact isCyclicTriple_third_unique h12 h23 h31 hcycL hfi_cyc
      rwa [hlast_eq_wL] at hlast
    have hfaceL_eq : CutTree.face3 pts S.wL S.x S.p = C.faceFinset pts S.fL := by
      rw [hfL_eq]; unfold CutTree.face3; ext y; simp; tauto
    let Φ_no := prodRot (toRotList C FD pts φ' par L_noRoot)
    let Φ_full := Φ_no.comp (Rigid2D.rotAbout (mkE2 0 0) (vertexDefect FD.cwFan pts S.x))
    rw [hpar_x, hlast_eq, Option.getD_some, hfaceL_eq, hent_eq, hupre_x, hpR'] at hthm1
    have hxL' : φ' (C.faceFinset pts S.fL) (pts S.x) = Φ_full.apply (mkE2 0 0) := hthm1.2.1
    have hpL' : φ' (C.faceFinset pts S.fL) (pts S.p) = Φ_full.apply (mkE2 (dist (pts S.p) (pts S.x)) 0) := hthm1.2.2.1
    have hwL' : φ' (C.faceFinset pts S.fL) (pts S.wL) =
        Φ_full.apply (placeThird2D (pts S.x) (pts S.p) (pts S.wL) (mkE2 0 0) (mkE2 (dist (pts S.p) (pts S.x)) 0)) := hthm1.2.2.2
    let pWR := placeThird2D (pts S.p) (pts S.x) (pts S.wR) (mkE2 (dist (pts S.p) (pts S.x)) 0) (mkE2 0 0)
    let pWL := placeThird2D (pts S.x) (pts S.p) (pts S.wL) (mkE2 0 0) (mkE2 (dist (pts S.p) (pts S.x)) 0)
    have hwR_mk : φ' (C.faceFinset pts S.fR) (pts S.wR) = mkE2 (pWR 0) (-(-(pWR 1))) := by
      rw [hwR']; apply e2_ext <;> simp [pWR]
    have hwL_mk : φ' (C.faceFinset pts S.fL) (pts S.wL) = Φ_full.apply (mkE2 (pWL 0) (pWL 1)) := by
      have hpWL_eq : pWL = mkE2 (pWL 0) (pWL 1) := by apply e2_ext <;> simp
      rw [hwL']; exact congrArg Φ_full.apply hpWL_eq
    have hθ_eq : Φ_full.θ = vertexDefect FD.cwFan pts S.x + (L_noRoot.map fun z => vertexDefect FD.cwFan pts z).sum := by
      change Φ_no.θ + vertexDefect FD.cwFan pts S.x = _
      dsimp only [Φ_no]
      rw [prodRot_theta]
      simp [toRotList, List.map_map, Function.comp_def, add_comm]
    have hΦt_eq : Φ_full.t = Φ_no.apply (mkE2 0 0) := by
      have h1 : Φ_full.apply (mkE2 0 0) = Φ_full.t := by
        unfold Rigid2D.apply; simp [show mkE2 0 0 = 0 by apply e2_ext <;> simp]
      rw [← h1]; dsimp only [Φ_full]
      rw [Rigid2D.apply_comp, Rigid2D.apply_rotAbout_center]
    let Θ_no_x := sumIval (barS_no_x.map fun z => G.K_I z)
    let th_lo_I := (G.K_I S.x).add (sumIval (cert.ins.map fun z => G.K_I z))
    let th_hi_I := (G.K_I S.x).add Θ_no_x
    let th_I : Ival P := ⟨th_lo_I.lo, th_hi_I.hi⟩
    have hΘ_no_x_m : Mem P (barS_no_x.map fun z => vertexDefect FD.cwFan pts z).sum Θ_no_x := by
      refine mem_sumIval (by simp) fun i hi => ?_
      simp only [List.length_map] at hi
      simpa using hG.hK_mem barS_no_x[i] (hbar_no_x_int _ (List.getElem_mem hi))
    have hth_m : Mem P Φ_full.θ th_I := by
      have hlo_m : Mem P (vertexDefect FD.cwFan pts S.x + (cert.ins.map fun z => vertexDefect FD.cwFan pts z).sum) th_lo_I :=
        (hG.hK_mem S.x hx_int).add (mem_sumIval (by simp) fun i hi => by
          simp only [List.length_map] at hi
          simpa using hG.hK_mem cert.ins[i] (hbar_no_x_int _ (hins_sub_bar _ (List.getElem_mem hi))))
      have hhi_m : Mem P (vertexDefect FD.cwFan pts S.x + (barS_no_x.map fun z => vertexDefect FD.cwFan pts z).sum) th_hi_I :=
        (hG.hK_mem S.x hx_int).add hΘ_no_x_m
      have hle1 := list_sum_le_of_sub cert.ins L_noRoot hins_nd hL_nd hins_sub_L
        (f := fun z => vertexDefect FD.cwFan pts z) fun z hz => hG.hK_nn z (hbar_no_x_int z (hL_sub_bar z hz))
      have hle2 := list_sum_le_of_sub L_noRoot barS_no_x hL_nd hbar_no_x_nd hL_sub_bar
        (f := fun z => vertexDefect FD.cwFan pts z) fun z hz => hG.hK_nn z (hbar_no_x_int z hz)
      rw [hθ_eq]
      exact ⟨le_trans hlo_m.1 (by linarith), le_trans (by linarith) hhi_m.2⟩
    let e_tot_hi := computeEtot C G S barS_no_x M_final
    let Lq : List (E2 × ℝ) := L_noRoot.map fun z => (q0 z, vertexDefect FD.cwFan pts z)
    have hlin_err : ‖Φ_full.t - sumRotDisp Lq‖ ≤ (e_tot_hi : ℝ) / (2 : ℝ) ^ P := by
      rw [hΦt_eq]
      exact computeEtot_sound C FD pts G hG S hq0Norm hbar_no_x_nd hL_nd hbar_no_x_int hL_sub_bar
        M_final hfinal_nn (fun z hz => by
          obtain ⟨hanc, hne⟩ := (hL_spec.2 z).mp hz
          exact hfinal_bound z hanc hne) hthetaOk
    have hcoord0 : |Φ_full.t 0 - (sumRotDisp Lq) 0| ≤ (e_tot_hi : ℝ) / (2 : ℝ) ^ P := by
      have hle : |(Φ_full.t - sumRotDisp Lq) 0| ≤ ‖Φ_full.t - sumRotDisp Lq‖ := by
        have hsq : ((Φ_full.t - sumRotDisp Lq) 0) ^ 2 ≤ ‖Φ_full.t - sumRotDisp Lq‖ ^ 2 := by
          rw [e2_norm_sq]; nlinarith [sq_nonneg ((Φ_full.t - sumRotDisp Lq) 1)]
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at this
      exact le_trans (by simpa using hle) hlin_err
    have hcoord1 : |-(Φ_full.t 1) - (-(sumRotDisp Lq) 1)| ≤ (e_tot_hi : ℝ) / (2 : ℝ) ^ P := by
      have hle : |(Φ_full.t - sumRotDisp Lq) 1| ≤ ‖Φ_full.t - sumRotDisp Lq‖ := by
        have hsq : ((Φ_full.t - sumRotDisp Lq) 1) ^ 2 ≤ ‖Φ_full.t - sumRotDisp Lq‖ ^ 2 := by
          rw [e2_norm_sq]; nlinarith [sq_nonneg ((Φ_full.t - sumRotDisp Lq) 0)]
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at this
      have hrew : |-(Φ_full.t 1) - (-(sumRotDisp Lq) 1)| = |(Φ_full.t - sumRotDisp Lq) 1| := by
        rw [PiLp.sub_apply, ← abs_neg]; congr 1; ring
      rw [hrew]; exact le_trans hle hlin_err
    have hdx_ex_eq : (sumRotDisp Lq) 0 =
        (L_noRoot.map fun z => (1 - Real.cos (vertexDefect FD.cwFan pts z)) * (q0 z 0) +
          Real.sin (vertexDefect FD.cwFan pts z) * (q0 z 1)).sum := by
      rw [(sumRotDisp_coords Lq).1]; simp [Lq, List.map_map, Function.comp_def]
    have hdp_ex_eq : -(sumRotDisp Lq) 1 =
        (L_noRoot.map fun z => Real.sin (vertexDefect FD.cwFan pts z) * (q0 z 0) -
          (1 - Real.cos (vertexDefect FD.cwFan pts z)) * (q0 z 1)).sum := by
      rw [(sumRotDisp_coords Lq).2]; simp [Lq, List.map_map, Function.comp_def]
    let dx_sum_I := sumIval (barS_no_x.map fun z =>
      if cert.ins.contains z then S.dxEx_I z else hullZero (S.dxEx_I z))
    let dp_sum_I := sumIval (barS_no_x.map fun z =>
      if cert.ins.contains z then S.dpEx_I z else hullZero (S.dpEx_I z))
    have hdx_sum_m : Mem P ((sumRotDisp Lq) 0) dx_sum_I := by
      rw [hdx_ex_eq]
      exact mem_subset_sumIval L_noRoot cert.ins barS_no_x hL_nd hbar_no_x_nd hins_sub_L hL_sub_bar _ _ fun z hz =>
        (hdpdx_m z (hbar_no_x_int z hz)).2
    have hdp_sum_m : Mem P (-(sumRotDisp Lq) 1) dp_sum_I := by
      rw [hdp_ex_eq]
      exact mem_subset_sumIval L_noRoot cert.ins barS_no_x hL_nd hbar_no_x_nd hins_sub_L hL_sub_bar _ _ fun z hz =>
        (hdpdx_m z (hbar_no_x_int z hz)).1
    have hdx_m : Mem P (Φ_full.t 0) (dx_sum_I.add ⟨-e_tot_hi, e_tot_hi⟩) := by
      have hδ : Mem P (Φ_full.t 0 - (sumRotDisp Lq) 0) ⟨-e_tot_hi, e_tot_hi⟩ := by
        rw [abs_le] at hcoord0
        refine ⟨?_, hcoord0.2⟩
        push_cast; rw [neg_div]; exact hcoord0.1
      simpa using hdx_sum_m.add hδ
    have hdp_m : Mem P (-(Φ_full.t 1)) (dp_sum_I.add ⟨-e_tot_hi, e_tot_hi⟩) := by
      have hδ : Mem P (-(Φ_full.t 1) - (-(sumRotDisp Lq) 1)) ⟨-e_tot_hi, e_tot_hi⟩ := by
        rw [abs_le] at hcoord1
        refine ⟨?_, hcoord1.2⟩
        push_cast; rw [neg_div]; exact hcoord1.1
      simpa using hdp_sum_m.add hδ
    exact hno' (checkEdgeOverlapKind_sound C FD pts G hG S hbar_no_x_nd hL_nd hbar_no_x_int
      hins_sub_L hL_sub_bar hx_int hdpdx_m hfR_mem_F hfL_mem_F hfR_ne_fL hfR_eq hfL_eq
      hL_pos hpR' hxR' hwR_mk Φ_full hxL' hpL' hwL_mk hS.hL_m hS.haR_m hS.hhR_m hS.haL_m hS.hhL_m
      hθ_eq hth_m hdx_m hdp_m hcoord0 hcoord1 cert.kind hovOk)

/-! ## 4. Compact SAT Variable Encoding & Structural Clauses -/

/-- Variable ID for `P(v, u)` where `u = (FD.cwFan v)[k]` (`1`-based). -/
@[expose] def varP (C : CapComplex) (maxDeg : ℕ) (v : Fin C.n) (k : ℕ) : ℕ :=
  1 + (v.val - C.nRim) * maxDeg + k

/-- Variable ID for `D(x, z)` (`x` strict ancestor of `z`, both interior). -/
@[expose] def varD (C : CapComplex) (maxDeg : ℕ) (x z : Fin C.n) : ℕ :=
  1 + (C.n - C.nRim) * maxDeg + (x.val - C.nRim) * (C.n - C.nRim) + (z.val - C.nRim)

/-- Positive literal `2 * v`. -/
@[expose] def litPos (v : ℕ) : ℕ := 2 * v

/-- Negative literal `2 * v + 1`. -/
@[expose] def litNeg (v : ℕ) : ℕ := 2 * v + 1

open Classical in
/-- Truth valuation induced by a rim forest `par` on the compact `(varP, varD)` encoding. -/
@[expose] noncomputable def valOfForest (C : CapComplex) (FD : CapFanData C) (maxDeg : ℕ)
    (par : Fin C.n → Fin C.n) (var : ℕ) : Bool :=
  let nInt := C.n - C.nRim
  let dBase := 1 + nInt * maxDeg
  if var = 0 then false
  else if var < dBase then
    let off := var - 1
    let vi := C.nRim + off / maxDeg
    let k := off % maxDeg
    if hvi : vi < C.n then
      match (FD.cwFan ⟨vi, hvi⟩)[k]? with
      | some u => decide (par ⟨vi, hvi⟩ = u)
      | none => false
    else false
  else
    let off := var - dBase
    let xi := C.nRim + off / nInt
    let zi := C.nRim + off % nInt
    if hxi : xi < C.n then
      if hzi : zi < C.n then
        decide (FinGraph.IsAncestor C.rimVerts par ⟨xi, hxi⟩ ⟨zi, hzi⟩ ∧ (⟨zi, hzi⟩ : Fin C.n) ≠ ⟨xi, hxi⟩)
      else false
    else false

lemma valOfForest_varP {C : CapComplex} {FD : CapFanData C} {maxDeg : ℕ} {par : Fin C.n → Fin C.n}
    {v u : Fin C.n} {k : ℕ} (hv : C.nRim ≤ v.val) (hk_lt : k < maxDeg)
    (hfan : (FD.cwFan v)[k]? = some u) :
    valOfForest C FD maxDeg par (varP C maxDeg v k) = decide (par v = u) := by
  have hmax_pos : 0 < maxDeg := by omega
  have h1 : varP C maxDeg v k ≠ 0 := by unfold varP; omega
  have h2 : varP C maxDeg v k < 1 + (C.n - C.nRim) * maxDeg := by
    unfold varP
    have hlt : v.val - C.nRim < C.n - C.nRim := by omega
    have hmul : (v.val - C.nRim + 1) * maxDeg ≤ (C.n - C.nRim) * maxDeg := Nat.mul_le_mul_right maxDeg hlt
    have : (v.val - C.nRim) * maxDeg + maxDeg = (v.val - C.nRim + 1) * maxDeg := by ring
    omega
  have hoff : varP C maxDeg v k - 1 = k + (v.val - C.nRim) * maxDeg := by unfold varP; omega
  have hdiv : (varP C maxDeg v k - 1) / maxDeg = v.val - C.nRim := by
    rw [hoff, Nat.add_mul_div_right _ _ hmax_pos, Nat.div_eq_of_lt hk_lt, Nat.zero_add]
  have hmod : (varP C maxDeg v k - 1) % maxDeg = k := by
    rw [hoff, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk_lt]
  unfold valOfForest
  simp only [h1, ↓reduceIte, h2, hdiv, hmod]
  have hvi : C.nRim + (v.val - C.nRim) = v.val := by omega
  have hlt_v : C.nRim + (v.val - C.nRim) < C.n := by omega
  have hv_fin : (⟨C.nRim + (v.val - C.nRim), hlt_v⟩ : Fin C.n) = v := Fin.ext hvi
  simp only [hlt_v, ↓reduceDIte, hv_fin, hfan]

open Classical in
lemma valOfForest_varD {C : CapComplex} {FD : CapFanData C} {maxDeg : ℕ} {par : Fin C.n → Fin C.n}
    {x z : Fin C.n} (hx : C.nRim ≤ x.val) (hz : C.nRim ≤ z.val) :
    valOfForest C FD maxDeg par (varD C maxDeg x z) =
      decide (FinGraph.IsAncestor C.rimVerts par x z ∧ z ≠ x) := by
  have hnInt_pos : 0 < C.n - C.nRim := by omega
  have h1 : varD C maxDeg x z ≠ 0 := by unfold varD; omega
  have h2 : ¬ (varD C maxDeg x z < 1 + (C.n - C.nRim) * maxDeg) := by unfold varD; omega
  have hz_lt : z.val - C.nRim < C.n - C.nRim := by omega
  have hoff : varD C maxDeg x z - (1 + (C.n - C.nRim) * maxDeg) =
      (z.val - C.nRim) + (x.val - C.nRim) * (C.n - C.nRim) := by unfold varD; omega
  have hdiv : (varD C maxDeg x z - (1 + (C.n - C.nRim) * maxDeg)) / (C.n - C.nRim) = x.val - C.nRim := by
    rw [hoff, Nat.add_mul_div_right _ _ hnInt_pos, Nat.div_eq_of_lt hz_lt, Nat.zero_add]
  have hmod : (varD C maxDeg x z - (1 + (C.n - C.nRim) * maxDeg)) % (C.n - C.nRim) = z.val - C.nRim := by
    rw [hoff, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hz_lt]
  unfold valOfForest
  simp only [h1, ↓reduceIte, h2, hdiv, hmod]
  have hxi : C.nRim + (x.val - C.nRim) = x.val := by omega
  have hzi : C.nRim + (z.val - C.nRim) = z.val := by omega
  have hlt_x : C.nRim + (x.val - C.nRim) < C.n := by omega
  have hlt_z : C.nRim + (z.val - C.nRim) < C.n := by omega
  have hx_fin : (⟨C.nRim + (x.val - C.nRim), hlt_x⟩ : Fin C.n) = x := Fin.ext hxi
  have hz_fin : (⟨C.nRim + (z.val - C.nRim), hlt_z⟩ : Fin C.n) = z := Fin.ext hzi
  simp only [hlt_x, hlt_z, ↓reduceDIte, hx_fin, hz_fin]

lemma litTrue_litPos (ν : ℕ → Bool) (v : ℕ) : LitTrue ν (litPos v) ↔ ν v = true := by
  unfold LitTrue litPos
  have h1 : 2 * v / 2 = v := by omega
  have h2 : 2 * v % 2 = 0 := by omega
  simp [h1, h2]

lemma litTrue_litNeg (ν : ℕ → Bool) (v : ℕ) : LitTrue ν (litNeg v) ↔ ν v = false := by
  unfold LitTrue litNeg
  have h1 : (2 * v + 1) / 2 = v := by omega
  have h2 : (2 * v + 1) % 2 = 1 := by omega
  simp [h1, h2]

/-- Pack a list of literals in base `2^16`, matching `Durer.Cert.unpack`. -/
@[expose] def packClause : List ℕ → ℕ
  | [] => 0
  | l :: ls => l + packClause ls * 65536

lemma unpack_packClause : ∀ (f : ℕ) (lits : List ℕ),
    lits.length ≤ f → (∀ l ∈ lits, 0 < l ∧ l < 65536) →
    Durer.Cert.unpack f (packClause lits) = lits
  | _, [], _, _ => by
    cases ‹ℕ› with
    | zero => rfl
    | succ f => rw [Durer.Cert.unpack_succ]; rfl
  | 0, _ :: _, hlen, _ => by simp at hlen
  | f + 1, l :: ls, hlen, hbounds => by
    have hl := hbounds l (List.mem_cons_self ..)
    have hpack_pos : packClause (l :: ls) ≠ 0 := by unfold packClause; omega
    have hbeq : Nat.beq (packClause (l :: ls)) 0 = false :=
      Bool.eq_false_iff.mpr fun h => hpack_pos (Nat.eq_of_beq_eq_true h)
    have hland : Nat.land (packClause (l :: ls)) 65535 = l := by
      unfold packClause
      change (l + packClause ls * 65536) &&& 65535 = l
      have hmask : (65535 : ℕ) = 2 ^ 16 - 1 := rfl
      rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
      have : 2 ^ 16 = 65536 := by norm_num
      rw [this]; omega
    have hshr : Nat.shiftRight (packClause (l :: ls)) 16 = packClause ls := by
      change (l + packClause ls * 65536) >>> 16 = packClause ls
      rw [Nat.shiftRight_eq_div_pow]
      have : 2 ^ 16 = 65536 := by norm_num
      rw [this]; omega
    rw [Durer.Cert.unpack_succ, hbeq, Bool.cond_false, hland, hshr]
    congr 1
    exact unpack_packClause f ls (by simp at hlen; omega) (fun m hm => hbounds m (List.mem_cons_of_mem l hm))

/-- Structural clause schema witness (compact tag checked directly against packed clause in `clauseDB`). -/
inductive StructClause (C : CapComplex) where
  | alo (v : Fin C.n)
  | amo (v : Fin C.n) (k1 k2 : ℕ)
  | anti (v : Fin C.n) (k1 : ℕ) (u : Fin C.n) (k2 : ℕ)
  | irref (x : Fin C.n)
  | parAnc (z : Fin C.n) (k : ℕ) (x : Fin C.n)
  | prop (x z w : Fin C.n) (kw : ℕ)
  | upProp (x z u : Fin C.n) (kz : ℕ)
  | upRim (x z u : Fin C.n) (kz : ℕ)
  | acycDD (x z : Fin C.n)
  | acycDP (x : Fin C.n) (k : ℕ) (z : Fin C.n)
  | trans (x y z : Fin C.n)

/-- Exact literal list of a `StructClause` (if well-formed under `FD` and `maxDeg`). -/
@[expose] def structClauseLits (C : CapComplex) (FD : CapFanData C) (maxDeg : ℕ) :
    StructClause C → Option (List ℕ)
  | .alo v =>
    if decide (C.nRim ≤ v.val ∧ (FD.cwFan v).length ≤ maxDeg) then
      some ((List.range (FD.cwFan v).length).map fun k => litPos (varP C maxDeg v k))
    else none
  | .amo v k1 k2 =>
    if decide (C.nRim ≤ v.val ∧ k1 < (FD.cwFan v).length ∧ k2 < (FD.cwFan v).length ∧
        k1 ≠ k2 ∧ (FD.cwFan v).length ≤ maxDeg) then
      some [litNeg (varP C maxDeg v k1), litNeg (varP C maxDeg v k2)]
    else none
  | .anti v k1 u k2 =>
    if decide (C.nRim ≤ v.val ∧ C.nRim ≤ u.val ∧ k1 < maxDeg ∧ k2 < maxDeg) &&
       ((FD.cwFan v)[k1]? == some u) && ((FD.cwFan u)[k2]? == some v) then
      some [litNeg (varP C maxDeg v k1), litNeg (varP C maxDeg u k2)]
    else none
  | .irref x =>
    if decide (C.nRim ≤ x.val) then
      some [litNeg (varD C maxDeg x x)]
    else none
  | .parAnc z k x =>
    if decide (C.nRim ≤ z.val ∧ C.nRim ≤ x.val ∧ z ≠ x ∧ k < maxDeg) &&
       ((FD.cwFan z)[k]? == some x) then
      some [litNeg (varP C maxDeg z k), litPos (varD C maxDeg x z)]
    else none
  | .prop x z w kw =>
    if decide (C.nRim ≤ x.val ∧ C.nRim ≤ z.val ∧ C.nRim ≤ w.val ∧ kw < maxDeg) &&
       ((FD.cwFan w)[kw]? == some z) then
      some [litNeg (varD C maxDeg x z), litNeg (varP C maxDeg w kw), litPos (varD C maxDeg x w)]
    else none
  | .upProp x z u kz =>
    if decide (C.nRim ≤ x.val ∧ C.nRim ≤ z.val ∧ C.nRim ≤ u.val ∧ u ≠ x ∧ kz < maxDeg) &&
       ((FD.cwFan z)[kz]? == some u) then
      some [litNeg (varD C maxDeg x z), litNeg (varP C maxDeg z kz), litPos (varD C maxDeg x u)]
    else none
  | .upRim x z u kz =>
    if decide (C.nRim ≤ x.val ∧ C.nRim ≤ z.val ∧ u.val < C.nRim ∧ kz < maxDeg) &&
       ((FD.cwFan z)[kz]? == some u) then
      some [litNeg (varD C maxDeg x z), litNeg (varP C maxDeg z kz)]
    else none
  | .acycDD x z =>
    if decide (C.nRim ≤ x.val ∧ C.nRim ≤ z.val) then
      some [litNeg (varD C maxDeg x z), litNeg (varD C maxDeg z x)]
    else none
  | .acycDP x k z =>
    if decide (C.nRim ≤ x.val ∧ C.nRim ≤ z.val ∧ k < maxDeg) &&
       ((FD.cwFan x)[k]? == some z) then
      some [litNeg (varD C maxDeg x z), litNeg (varP C maxDeg x k)]
    else none
  | .trans x y z =>
    if decide (C.nRim ≤ x.val ∧ C.nRim ≤ y.val ∧ C.nRim ≤ z.val) then
      some [litNeg (varD C maxDeg x y), litNeg (varD C maxDeg y z), litPos (varD C maxDeg x z)]
    else none

/-- Every well-formed `StructClause` is satisfied by `valOfForest` for ANY rim forest `par`! -/
theorem structClauseLits_sound {C : CapComplex} {FD : CapFanData C} (hFD : checkCapFanData C FD = true)
    {maxDeg : ℕ} {par : Fin C.n → Fin C.n} (hrim : C.IsRimForest par)
    (sc : StructClause C) (lits : List ℕ)
    (h : structClauseLits C FD maxDeg sc = some lits) :
    ClauseTrue (valOfForest C FD maxDeg par) lits := by
  have hFDspec := checkCapFanData_spec hFD
  cases sc with
  | alo v =>
    simp only [structClauseLits] at h; split_ifs at h with hc
    · have hEq := Option.some.inj h; subst hEq
      simp only [decide_eq_true_eq] at hc
      have hpar_mem : par v ∈ FD.cwFan v := ((hFDspec.1 v hc.1).2.2.1 (par v)).mpr (hrim.2.1 v hc.1)
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hpar_mem
      refine ⟨litPos (varP C maxDeg v k), List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, ?_⟩
      rw [litTrue_litPos, valOfForest_varP hc.1 (by omega) (by rw [List.getElem?_eq_getElem hk, hget])]
      simp
  | amo v k1 k2 =>
    simp only [structClauseLits] at h; split_ifs at h with hc
    · have hEq := Option.some.inj h; subst hEq
      simp only [decide_eq_true_eq] at hc
      obtain ⟨hv, hk1, hk2, hne, hmax⟩ := hc
      by_cases h1 : par v = (FD.cwFan v)[k1]
      · refine ⟨litNeg (varP C maxDeg v k2), by simp, ?_⟩
        rw [litTrue_litNeg, valOfForest_varP hv (by omega) (List.getElem?_eq_getElem hk2)]
        have hne_u : (FD.cwFan v)[k1] ≠ (FD.cwFan v)[k2] := fun heq =>
          hne ((List.Nodup.getElem_inj_iff (hFDspec.1 v hv).2.1).mp heq)
        simp [h1, hne_u]
      · refine ⟨litNeg (varP C maxDeg v k1), by simp, ?_⟩
        rw [litTrue_litNeg, valOfForest_varP hv (by omega) (List.getElem?_eq_getElem hk1)]
        simp [h1]
  | anti v k1 u k2 =>
    simp only [structClauseLits] at h; split_ifs at h with hc
    · have hEq := Option.some.inj h; subst hEq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨⟨hv, hu, hk1, hk2⟩, hf1⟩, hf2⟩ := hc
      by_cases h1 : par v = u
      · refine ⟨litNeg (varP C maxDeg u k2), by simp, ?_⟩
        rw [litTrue_litNeg, valOfForest_varP hu hk2 hf2]
        have hne : par u ≠ v := by
          intro h2
          have d1 := forestDepth_par hrim hv
          have d2 := forestDepth_par hrim hu
          rw [h1] at d1; rw [h2] at d2; omega
        simp [hne]
      · refine ⟨litNeg (varP C maxDeg v k1), by simp, ?_⟩
        rw [litTrue_litNeg, valOfForest_varP hv hk1 hf1]
        simp [h1]
  | irref x =>
    simp only [structClauseLits] at h; split_ifs at h with hc
    · have hEq := Option.some.inj h; subst hEq
      simp only [decide_eq_true_eq] at hc
      refine ⟨litNeg (varD C maxDeg x x), by simp, ?_⟩
      rw [litTrue_litNeg, valOfForest_varD hc hc]
      simp
  | parAnc z k x =>
    simp only [structClauseLits] at h; split_ifs at h with hc
    · have hEq := Option.some.inj h; subst hEq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨hz, hx, hne, hk⟩, hfz⟩ := hc
      by_cases hpar : par z = x
      · refine ⟨litPos (varD C maxDeg x z), by simp, ?_⟩
        rw [litTrue_litPos, valOfForest_varD hx hz]
        have hanc : FinGraph.IsAncestor C.rimVerts par x z := by
          apply Relation.ReflTransGen.single
          refine ⟨?_, hpar.symm⟩
          simp [CapComplex.rimVerts]; omega
        simp [hanc, hne]
      · refine ⟨litNeg (varP C maxDeg z k), by simp, ?_⟩
        rw [litTrue_litNeg, valOfForest_varP hz hk hfz]
        simp [hpar]
  | prop x z w kw =>
    simp only [structClauseLits] at h; split_ifs at h with hc
    · have hEq := Option.some.inj h; subst hEq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨hx, hz, hw, hkw⟩, hfw⟩ := hc
      by_cases h1 : FinGraph.IsAncestor C.rimVerts par x z ∧ z ≠ x
      · by_cases h2 : par w = z
        · refine ⟨litPos (varD C maxDeg x w), by simp, ?_⟩
          rw [litTrue_litPos, valOfForest_varD hx hw]
          have hanc : FinGraph.IsAncestor C.rimVerts par x w :=
            Relation.ReflTransGen.head ⟨by simp [CapComplex.rimVerts]; omega, h2.symm⟩ h1.1
          have hne : w ≠ x := by
            intro heq; subst heq
            have d1 := isAncestor_depth_le hrim h1.1
            have d2 := forestDepth_par hrim hw
            rw [h2] at d2; omega
          simp [hanc, hne]
        · refine ⟨litNeg (varP C maxDeg w kw), by simp, ?_⟩
          rw [litTrue_litNeg, valOfForest_varP hw hkw hfw]
          simp [h2]
      · refine ⟨litNeg (varD C maxDeg x z), by simp, ?_⟩
        rw [litTrue_litNeg, valOfForest_varD hx hz]
        simp [h1]
  | upProp x z u kz =>
    simp only [structClauseLits] at h; split_ifs at h with hc
    · have hEq := Option.some.inj h; subst hEq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨hx, hz, hu, hux, hkz⟩, hfz⟩ := hc
      by_cases h1 : FinGraph.IsAncestor C.rimVerts par x z ∧ z ≠ x
      · by_cases h2 : par z = u
        · refine ⟨litPos (varD C maxDeg x u), by simp, ?_⟩
          rw [litTrue_litPos, valOfForest_varD hx hu]
          have hanc : FinGraph.IsAncestor C.rimVerts par x u := by
            rcases Relation.ReflTransGen.cases_head h1.1 with rfl | ⟨v, ⟨_, hpz⟩, hvx⟩
            · exact absurd rfl h1.2
            · rw [h2] at hpz; rwa [← hpz]
          simp [hanc, hux]
        · refine ⟨litNeg (varP C maxDeg z kz), by simp, ?_⟩
          rw [litTrue_litNeg, valOfForest_varP hz hkz hfz]
          simp [h2]
      · refine ⟨litNeg (varD C maxDeg x z), by simp, ?_⟩
        rw [litTrue_litNeg, valOfForest_varD hx hz]
        simp [h1]
  | upRim x z u kz =>
    simp only [structClauseLits] at h; split_ifs at h with hc
    · have hEq := Option.some.inj h; subst hEq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨hx, hz, hu, hkz⟩, hfz⟩ := hc
      by_cases h1 : FinGraph.IsAncestor C.rimVerts par x z ∧ z ≠ x
      · refine ⟨litNeg (varP C maxDeg z kz), by simp, ?_⟩
        rw [litTrue_litNeg, valOfForest_varP hz hkz hfz]
        have hne : par z ≠ u := by
          intro h2
          rcases Relation.ReflTransGen.cases_head h1.1 with rfl | ⟨v, ⟨_, hpz⟩, hvx⟩
          · exact h1.2 rfl
          · rw [h2] at hpz; subst hpz
            have := isAncestor_int_of_int hrim hx hvx; omega
        simp [hne]
      · refine ⟨litNeg (varD C maxDeg x z), by simp, ?_⟩
        rw [litTrue_litNeg, valOfForest_varD hx hz]
        simp [h1]
  | acycDD x z =>
    simp only [structClauseLits] at h; split_ifs at h with hc
    · have hEq := Option.some.inj h; subst hEq
      simp only [decide_eq_true_eq] at hc
      by_cases h1 : FinGraph.IsAncestor C.rimVerts par x z ∧ z ≠ x
      · refine ⟨litNeg (varD C maxDeg z x), by simp, ?_⟩
        rw [litTrue_litNeg, valOfForest_varD hc.2 hc.1]
        have hnot : ¬ (FinGraph.IsAncestor C.rimVerts par z x ∧ x ≠ z) := by
          rintro ⟨h2, _⟩
          have d1 := isAncestor_strict_depth_lt hrim h1.1 h1.2
          have d2 := isAncestor_depth_le hrim h2
          omega
        simp [hnot]
      · refine ⟨litNeg (varD C maxDeg x z), by simp, ?_⟩
        rw [litTrue_litNeg, valOfForest_varD hc.1 hc.2]
        simp [h1]
  | acycDP x k z =>
    simp only [structClauseLits] at h; split_ifs at h with hc
    · have hEq := Option.some.inj h; subst hEq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨hx, hz, hk⟩, hfx⟩ := hc
      by_cases h1 : FinGraph.IsAncestor C.rimVerts par x z ∧ z ≠ x
      · refine ⟨litNeg (varP C maxDeg x k), by simp, ?_⟩
        rw [litTrue_litNeg, valOfForest_varP hx hk hfx]
        have hne : par x ≠ z := by
          intro h2
          have d1 := isAncestor_depth_le hrim h1.1
          have d2 := forestDepth_par hrim hx
          rw [h2] at d2; omega
        simp [hne]
      · refine ⟨litNeg (varD C maxDeg x z), by simp, ?_⟩
        rw [litTrue_litNeg, valOfForest_varD hx hz]
        simp [h1]
  | trans x y z =>
    simp only [structClauseLits] at h; split_ifs at h with hc
    · have hEq := Option.some.inj h; subst hEq
      simp only [decide_eq_true_eq] at hc
      by_cases h1 : FinGraph.IsAncestor C.rimVerts par x y ∧ y ≠ x
      · by_cases h2 : FinGraph.IsAncestor C.rimVerts par y z ∧ z ≠ y
        · refine ⟨litPos (varD C maxDeg x z), by simp, ?_⟩
          rw [litTrue_litPos, valOfForest_varD hc.1 hc.2.2]
          have hanc : FinGraph.IsAncestor C.rimVerts par x z := h2.1.trans h1.1
          have hne : z ≠ x := by
            intro heq; subst heq
            have d1 := isAncestor_strict_depth_lt hrim h1.1 h1.2
            have d2 := isAncestor_depth_le hrim h2.1
            omega
          simp [hanc, hne]
        · refine ⟨litNeg (varD C maxDeg y z), by simp, ?_⟩
          rw [litTrue_litNeg, valOfForest_varD hc.2.1 hc.2.2]
          simp [h2]
      · refine ⟨litNeg (varD C maxDeg x y), by simp, ?_⟩
        rw [litTrue_litNeg, valOfForest_varD hc.1 hc.2.1]
        simp [h1]

/-- Literal list of an edge clause `(x, p, ins, outs)` using fan index `kp` for `p ∈ FD.cwFan x`. -/
@[expose] def edgeClauseLits {P : ℕ} (C : CapComplex) (FD : CapFanData C) (maxDeg : ℕ)
    (kp : ℕ) (cert : EdgeClauseCert P C) : Option (List ℕ) :=
  if decide (C.nRim ≤ cert.x.val ∧ kp < maxDeg) &&
     ((FD.cwFan cert.x)[kp]? == some cert.p) &&
     cert.ins.all (fun z => decide (C.nRim ≤ z.val)) &&
     cert.outs.all (fun u => decide (C.nRim ≤ u.val)) then
    some (litNeg (varP C maxDeg cert.x kp) ::
      (cert.ins.map fun z => litNeg (varD C maxDeg cert.x z)) ++
      (cert.outs.map fun u => litPos (varD C maxDeg cert.x u)))
  else none

/-- Soundness of `edgeClauseLits` + `checkEdgeClauseCert`: the edge clause is satisfied by `valOfForest`! -/
theorem edgeClauseLits_sound {P : ℕ}
    (C : CapComplex) (FD : CapFanData C) (hFD : checkCapFanData C FD = true)
    (pts : Fin C.n → E3) (G : CapGeomData P C) (hG : CapGeomSound C FD pts G)
    (S : EdgeRefSummary P C) (hS : EdgeRefSound C FD pts G S)
    (maxDeg kp : ℕ) (cert : EdgeClauseCert P C) (lits : List ℕ)
    (hlits : edgeClauseLits C FD maxDeg kp cert = some lits)
    (hcert : checkEdgeClauseCert C FD G S cert = true)
    {φ : Finset E3 → E3 → E2} {par : Fin C.n → Fin C.n} {Tstar : Finset C.EdgeIdx}
    (hdev : IsDevelopment (C.faceFinsets pts) φ)
    (hno : ¬ Overlaps (C.faceFinsets pts) φ)
    (hrim : C.IsRimForest par)
    (hTconn : C.dualGraph.Connected Tstar)
    (hhinged : ∀ k ∈ Tstar, Hinged φ (C.faceFinset pts (C.face1 k)) (C.faceFinset pts (C.face2 k)))
    (hcompl : ∀ k : C.EdgeIdx, k ∉ Tstar ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1)
    (hdual : ∀ (u : Fin C.n), C.nRim ≤ u.val → ∀ (k₀ : C.EdgeIdx),
      (C.intEdges[k₀] = (u, par u) ∨ C.intEdges[k₀] = (par u, u)) →
      ∀ (P : List C.EdgeIdx), C.dualGraph.IsTrail Tstar (C.face1 k₀) (C.face2 k₀) P →
      ∀ k ∈ Tstar,
        (k ∈ P ↔
          (FinGraph.IsAncestor C.rimVerts par u C.intEdges[k].1 ↔
            ¬ FinGraph.IsAncestor C.rimVerts par u C.intEdges[k].2))) :
    ClauseTrue (valOfForest C FD maxDeg par) lits := by
  unfold edgeClauseLits at hlits
  split_ifs at hlits with hcond
  · have hEq := Option.some.inj hlits; subst hEq
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hcond
    obtain ⟨⟨⟨⟨hx_int, hkp⟩, hfan⟩, hins_int⟩, houts_int⟩ := hcond
    by_contra hfalse
    have hnot_lit : ∀ l ∈ litNeg (varP C maxDeg cert.x kp) ::
        (cert.ins.map fun z => litNeg (varD C maxDeg cert.x z)) ++
        (cert.outs.map fun u => litPos (varD C maxDeg cert.x u)),
        ¬ LitTrue (valOfForest C FD maxDeg par) l := fun l hl ht => hfalse ⟨l, hl, ht⟩
    have hpar_x : par cert.x = cert.p := by
      have h := hnot_lit _ (List.mem_cons_self ..)
      rw [litTrue_litNeg, valOfForest_varP hx_int hkp hfan] at h
      simpa using h
    have hins : ∀ z ∈ cert.ins, FinGraph.IsAncestor C.rimVerts par cert.x z ∧ z ≠ cert.x := by
      intro z hz
      have h := hnot_lit _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨z, hz, rfl⟩)))
      rw [litTrue_litNeg, valOfForest_varD hx_int (hins_int z hz)] at h
      simpa using h
    have houts : ∀ u ∈ cert.outs, ¬ (FinGraph.IsAncestor C.rimVerts par cert.x u ∧ u ≠ cert.x) := by
      intro u hu
      have h := hnot_lit _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨u, hu, rfl⟩)))
      rw [litTrue_litPos, valOfForest_varD hx_int (houts_int u hu)] at h
      simpa using h
    exact edgeClauseCert_sound C FD hFD pts G hG S hS cert hcert hdev hno hrim hTconn hhinged hcompl hdual hpar_x hins houts

/-! ## 5. Chunked Pure-Kernel Clause DB Checkers & Master Cap Refutation Theorem -/

/-- Check that a list of `StructClause` entries matches packed clauses `start, start + 1, ...` in `clauseDB`. -/
@[expose] noncomputable def checkStructChunk (C : CapComplex) (FD : CapFanData C) (maxDeg : ℕ)
    (clauseDB : ℕ → ℕ) : ℕ → List (StructClause C) → Bool
  | _, [] => true
  | i, sc :: rest =>
    let ok := match structClauseLits C FD maxDeg sc with
      | none => false
      | some lits =>
        decide (lits.length ≤ 256) &&
        lits.all (fun l => decide (0 < l ∧ l < 65536)) &&
        Nat.beq (packClause lits) (clauseDB i)
    ok && checkStructChunk C FD maxDeg clauseDB (i + 1) rest

theorem checkStructChunk_sound {C : CapComplex} {FD : CapFanData C} (hFD : checkCapFanData C FD = true)
    {maxDeg : ℕ} {clauseDB : ℕ → ℕ} {par : Fin C.n → Fin C.n} (hrim : C.IsRimForest par) :
    ∀ (start : ℕ) (scs : List (StructClause C)),
      checkStructChunk C FD maxDeg clauseDB start scs = true →
      ∀ j, start ≤ j → j < start + scs.length →
        ClauseTrue (valOfForest C FD maxDeg par) (clauseOf clauseDB j)
  | _, [], _, _, h1, h2 => by simp at h2; omega
  | i, sc :: rest, hc, j, h1, h2 => by
    unfold checkStructChunk at hc
    simp only [Bool.and_eq_true] at hc
    rcases hc with ⟨hok, hrest⟩
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · cases hl : structClauseLits C FD maxDeg sc with
      | none => rw [hl] at hok; exact absurd hok Bool.false_ne_true
      | some lits =>
        rw [hl] at hok
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.beq_eq] at hok
        have hcl : clauseOf clauseDB i = lits := by
          unfold clauseOf; rw [← hok.2]; exact unpack_packClause 256 lits hok.1.1 hok.1.2
        rw [hcl]; exact structClauseLits_sound hFD hrim sc lits hl
    · exact checkStructChunk_sound hFD hrim (i + 1) rest hrest j (by omega) (by simp at h2; omega)

/-- Check that a list of `(edgeIdx, kp, EdgeClauseCert)` entries matches packed clauses `start, start + 1, ...`
in `clauseDB` AND passes `checkEdgeClauseCert`. -/
@[expose] noncomputable def checkEdgeClauseChunk {P nEdges : ℕ}
    (C : CapComplex) (FD : CapFanData C) (maxDeg : ℕ)
    (G : CapGeomData P C) (refs : Fin nEdges → EdgeRefSummary P C) (clauseDB : ℕ → ℕ) :
    ℕ → List (Fin nEdges × ℕ × EdgeClauseCert P C) → Bool
  | _, [] => true
  | i, (eIdx, kp, cert) :: rest =>
    let ok := match edgeClauseLits C FD maxDeg kp cert with
      | none => false
      | some lits =>
        decide (lits.length ≤ 256) &&
        lits.all (fun l => decide (0 < l ∧ l < 65536)) &&
        Nat.beq (packClause lits) (clauseDB i) &&
        checkEdgeClauseCert C FD G (refs eIdx) cert
    ok && checkEdgeClauseChunk C FD maxDeg G refs clauseDB (i + 1) rest

theorem checkEdgeClauseChunk_sound {P nEdges : ℕ}
    (C : CapComplex) (FD : CapFanData C) (hFD : checkCapFanData C FD = true)
    (pts : Fin C.n → E3) (G : CapGeomData P C) (hG : CapGeomSound C FD pts G)
    (refs : Fin nEdges → EdgeRefSummary P C) (hrefs : ∀ e : Fin nEdges, EdgeRefSound C FD pts G (refs e))
    (maxDeg : ℕ) (clauseDB : ℕ → ℕ)
    {φ : Finset E3 → E3 → E2} {par : Fin C.n → Fin C.n} {Tstar : Finset C.EdgeIdx}
    (hdev : IsDevelopment (C.faceFinsets pts) φ)
    (hno : ¬ Overlaps (C.faceFinsets pts) φ)
    (hrim : C.IsRimForest par)
    (hTconn : C.dualGraph.Connected Tstar)
    (hhinged : ∀ k ∈ Tstar, Hinged φ (C.faceFinset pts (C.face1 k)) (C.faceFinset pts (C.face2 k)))
    (hcompl : ∀ k : C.EdgeIdx, k ∉ Tstar ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1)
    (hdual : ∀ (u : Fin C.n), C.nRim ≤ u.val → ∀ (k₀ : C.EdgeIdx),
      (C.intEdges[k₀] = (u, par u) ∨ C.intEdges[k₀] = (par u, u)) →
      ∀ (P : List C.EdgeIdx), C.dualGraph.IsTrail Tstar (C.face1 k₀) (C.face2 k₀) P →
      ∀ k ∈ Tstar,
        (k ∈ P ↔
          (FinGraph.IsAncestor C.rimVerts par u C.intEdges[k].1 ↔
            ¬ FinGraph.IsAncestor C.rimVerts par u C.intEdges[k].2))) :
    ∀ (start : ℕ) (entries : List (Fin nEdges × ℕ × EdgeClauseCert P C)),
      checkEdgeClauseChunk C FD maxDeg G refs clauseDB start entries = true →
      ∀ j, start ≤ j → j < start + entries.length →
        ClauseTrue (valOfForest C FD maxDeg par) (clauseOf clauseDB j)
  | _, [], _, _, h1, h2 => by simp at h2; omega
  | i, (eIdx, kp, cert) :: rest, hc, j, h1, h2 => by
    unfold checkEdgeClauseChunk at hc
    simp only [Bool.and_eq_true] at hc
    rcases hc with ⟨hok, hrest⟩
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · cases hl : edgeClauseLits C FD maxDeg kp cert with
      | none => rw [hl] at hok; exact absurd hok Bool.false_ne_true
      | some lits =>
        rw [hl] at hok
        have ⟨h123, hcert⟩ := Bool.and_eq_true_iff.mp hok
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.beq_eq] at h123
        have hcl : clauseOf clauseDB i = lits := by
          unfold clauseOf; rw [← h123.2]; exact unpack_packClause 256 lits h123.1.1 h123.1.2
        rw [hcl]
        exact edgeClauseLits_sound C FD hFD pts G hG (refs eIdx) (hrefs eIdx) maxDeg kp cert lits
          hl hcert hdev hno hrim hTconn hhinged hcompl hdual
    · exact checkEdgeClauseChunk_sound C FD hFD pts G hG refs hrefs maxDeg clauseDB
        hdev hno hrim hTconn hhinged hcompl hdual (i + 1) rest hrest j (by omega) (by simp at h2; omega)

/-- Helper checking every face pair `(fi, fj)` with `i < j` has any shared edge in `edges`. -/
@[expose] def checkFacePairsSharedEdges {n : ℕ} (edges : List (Fin n × Fin n)) :
    List (Fin n × Fin n × Fin n) → Bool
  | [] => true
  | fi :: rest =>
    let ok := rest.all fun fj =>
      let b1 := fi.1.val == fj.1.val || fi.1.val == fj.2.1.val || fi.1.val == fj.2.2.val
      let b2 := fi.2.1.val == fj.1.val || fi.2.1.val == fj.2.1.val || fi.2.1.val == fj.2.2.val
      let b3 := fi.2.2.val == fj.1.val || fi.2.2.val == fj.2.1.val || fi.2.2.val == fj.2.2.val
      let checkPair (u v : ℕ) :=
        let lo := if u < v then u else v
        let hi := if u < v then v else u
        edges.any fun e => e.1.val == lo && e.2.val == hi
      (!(b1 && b2) || checkPair fi.1.val fi.2.1.val) &&
      (!(b2 && b3) || checkPair fi.2.1.val fi.2.2.val) &&
      (!(b3 && b1) || checkPair fi.2.2.val fi.1.val)
    ok && checkFacePairsSharedEdges edges rest

private lemma checkFacePairsSharedEdges_spec {n : ℕ} (edges : List (Fin n × Fin n)) :
    ∀ (l : List (Fin n × Fin n × Fin n)), checkFacePairsSharedEdges edges l = true →
    ∀ (i j : Fin l.length), i.val < j.val → ∀ (u v : Fin n), u < v →
      edgeInFace (u, v) l[i] → edgeInFace (u, v) l[j] → (u, v) ∈ edges
  | [], _, i, _, _, _, _, _, _, _ => Fin.elim0 i
  | fi :: rest, hc, i, j, hlt, u, v, huv, hi, hj => by
    unfold checkFacePairsSharedEdges at hc
    rw [Bool.and_eq_true] at hc
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp at hlt
      | succ j' =>
        change edgeInFace (u, v) fi at hi
        change edgeInFace (u, v) rest[j'] at hj
        have hfj := List.all_eq_true.mp hc.1 rest[j'] (List.getElem_mem j'.isLt)
        rw [Bool.and_eq_true, Bool.and_eq_true] at hfj
        have hmem_b : ∀ w : Fin n, memFace w rest[j'] →
            (w.val == rest[j'].1.val || w.val == rest[j'].2.1.val || w.val == rest[j'].2.2.val) = true := by
          intro w hw
          simp only [Bool.or_eq_true, beq_iff_eq]
          rcases hw with rfl | rfl | rfl <;> tauto
        have hpair : ∀ (a b : Fin n),
            (u = a ∧ v = b ∨ u = b ∧ v = a) →
            (let lo := if a.val < b.val then a.val else b.val
             let hi := if a.val < b.val then b.val else a.val
             edges.any fun e => e.1.val == lo && e.2.val == hi) = true →
            (u, v) ∈ edges := by
          intro a b hab hok
          have hlo : (if a.val < b.val then a.val else b.val) = u.val := by
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact if_pos huv
            · exact if_neg (not_lt.mpr (le_of_lt huv))
          have hhi : (if a.val < b.val then b.val else a.val) = v.val := by
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact if_pos huv
            · exact if_neg (not_lt.mpr (le_of_lt huv))
          simp only [hlo, hhi, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hok
          obtain ⟨e, he, he1, he2⟩ := hok
          have : e = (u, v) := Prod.ext (Fin.ext he1) (Fin.ext he2)
          rwa [← this]
        have hne : u ≠ v := ne_of_lt huv
        dsimp only [edgeInFace, memFace] at hi
        rcases hi.1 with hu1 | hu2 | hu3 <;> rcases hi.2 with hv1 | hv2 | hv3
        · exact absurd (hu1.trans hv1.symm) hne
        · have hb1 := hu1 ▸ hmem_b u hj.1; have hb2 := hv2 ▸ hmem_b v hj.2
          have hk := hfj.1.1; simp only [hb1, hb2, Bool.and_true, Bool.not_true, Bool.false_or] at hk
          exact hpair fi.1 fi.2.1 (Or.inl ⟨hu1, hv2⟩) hk
        · have hb1 := hu1 ▸ hmem_b u hj.1; have hb3 := hv3 ▸ hmem_b v hj.2
          have hk := hfj.2; simp only [hb1, hb3, Bool.and_true, Bool.not_true, Bool.false_or] at hk
          exact hpair fi.2.2 fi.1 (Or.inr ⟨hu1, hv3⟩) hk
        · have hb2 := hu2 ▸ hmem_b u hj.1; have hb1 := hv1 ▸ hmem_b v hj.2
          have hk := hfj.1.1; simp only [hb1, hb2, Bool.and_true, Bool.not_true, Bool.false_or] at hk
          exact hpair fi.1 fi.2.1 (Or.inr ⟨hu2, hv1⟩) hk
        · exact absurd (hu2.trans hv2.symm) hne
        · have hb2 := hu2 ▸ hmem_b u hj.1; have hb3 := hv3 ▸ hmem_b v hj.2
          have hk := hfj.1.2; simp only [hb2, hb3, Bool.and_true, Bool.not_true, Bool.false_or] at hk
          exact hpair fi.2.1 fi.2.2 (Or.inl ⟨hu2, hv3⟩) hk
        · have hb3 := hu3 ▸ hmem_b u hj.1; have hb1 := hv1 ▸ hmem_b v hj.2
          have hk := hfj.2; simp only [hb3, hb1, Bool.and_true, Bool.not_true, Bool.false_or] at hk
          exact hpair fi.2.2 fi.1 (Or.inl ⟨hu3, hv1⟩) hk
        · have hb3 := hu3 ▸ hmem_b u hj.1; have hb2 := hv2 ▸ hmem_b v hj.2
          have hk := hfj.1.2; simp only [hb2, hb3, Bool.and_true, Bool.not_true, Bool.false_or] at hk
          exact hpair fi.2.1 fi.2.2 (Or.inr ⟨hu3, hv2⟩) hk
        · exact absurd (hu3.trans hv3.symm) hne
    | succ i' =>
      cases j using Fin.cases with
      | zero => simp at hlt
      | succ j' =>
        exact checkFacePairsSharedEdges_spec edges rest hc.2 i' j' (by simpa using hlt) u v huv hi hj

/-- Fast pure-kernel checker certifying that every edge shared by two distinct faces of `C` is in `C.intEdges`. -/
@[expose] def checkCapSharedEdgesInt (C : CapComplex) : Bool :=
  checkFacePairsSharedEdges C.intEdges C.faces

theorem capSharedEdgesInt_sound (C : CapComplex) (hc : checkCapSharedEdgesInt C = true) :
    ∀ (i j : C.FaceIdx), i ≠ j → ∀ (u v : Fin C.n), u < v →
      edgeInFace (u, v) C.faces[i] → edgeInFace (u, v) C.faces[j] → (u, v) ∈ C.intEdges := by
  intro i j hij u v huv hi hj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact checkFacePairsSharedEdges_spec C.intEdges C.faces hc i j hlt u v huv hi hj
  · exact checkFacePairsSharedEdges_spec C.intEdges C.faces hc j i hlt u v huv hj hi

/-- **Master Cap Non-Unfoldability Theorem (`cap_no_isNet_of_lrat`)**:
Combines `C.cap_rimForest_of_isConnected`, original clause soundness (structural + certified edge
clauses), and chunked pure-kernel LRAT replay (`Durer.Cert.checkR_sound` / `upTo_trans`) to prove
**`∀ φ, ¬ IsNet (C.faceFinsets pts) φ`**! -/
theorem cap_no_isNet_of_lrat
    (C : CapComplex) (FD : CapFanData C) (maxDeg : ℕ)
    (pts : Fin C.n → E3) (hpts_inj : Function.Injective pts)
    (hface_inj : Function.Injective (C.faceFinset pts))
    (hshared_int : ∀ (i j : C.FaceIdx), i ≠ j → ∀ (u v : Fin C.n), u < v →
      edgeInFace (u, v) C.faces[i] → edgeInFace (u, v) C.faces[j] → (u, v) ∈ C.intEdges)
    (clauseDB : ℕ → ℕ) (nOrig nTotal : ℕ) (hnTotal : 0 < nTotal)
    (hOrig : ∀ (φ : Finset E3 → E3 → E2) (par : Fin C.n → Fin C.n) (Tstar : Finset C.EdgeIdx),
      IsDevelopment (C.faceFinsets pts) φ → ¬ Overlaps (C.faceFinsets pts) φ →
      C.IsRimForest par → C.dualGraph.Connected Tstar →
      (∀ k ∈ Tstar, Hinged φ (C.faceFinset pts (C.face1 k)) (C.faceFinset pts (C.face2 k))) →
      (∀ k : C.EdgeIdx, k ∉ Tstar ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1) →
      (∀ (u : Fin C.n), C.nRim ≤ u.val → ∀ (k₀ : C.EdgeIdx),
        (C.intEdges[k₀] = (u, par u) ∨ C.intEdges[k₀] = (par u, u)) →
        ∀ (P : List C.EdgeIdx), C.dualGraph.IsTrail Tstar (C.face1 k₀) (C.face2 k₀) P →
        ∀ k ∈ Tstar,
          (k ∈ P ↔
            (FinGraph.IsAncestor C.rimVerts par u C.intEdges[k].1 ↔
              ¬ FinGraph.IsAncestor C.rimVerts par u C.intEdges[k].2))) →
      ∀ j, j < nOrig → ClauseTrue (valOfForest C FD maxDeg par) (clauseOf clauseDB j))
    (hReplay : ∀ (ν : ℕ → Bool),
      (∀ j, j < nOrig → ClauseTrue ν (clauseOf clauseDB j)) →
      ∀ j, j < nTotal → ClauseTrue ν (clauseOf clauseDB j))
    (hEmpty : clauseOf clauseDB (nTotal - 1) = []) :
    ∀ φ, ¬ IsNet (C.faceFinsets pts) φ := by
  intro φ hnet
  obtain ⟨hdev, hconn, hno⟩ := hnet
  obtain ⟨par, Tstar, hrim, _, hTconn, _, hhinged, hcompl, hdual⟩ :=
    C.cap_rimForest_of_isConnected pts hpts_inj hface_inj hshared_int φ hconn
  have h0 := hOrig φ par Tstar hdev hno hrim hTconn hhinged hcompl hdual
  have hLast := hReplay (valOfForest C FD maxDeg par) h0 (nTotal - 1) (by omega)
  rw [hEmpty] at hLast
  exact clauseTrue_nil hLast

end Durer.Finite3DCapBridge

end
