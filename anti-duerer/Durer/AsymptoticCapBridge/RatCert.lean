module

public import Durer.Defs
public import Durer.Forest
public import Durer.Lrat
public import Durer.Polytope
public import Durer.AsymptoticOverlap
public import Durer.Finite3DCapBridge

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-!
# Zero-GCD Exact-ℚ Anisotropic Asymptotic Cap & Auto-Verified LRAT Clause Engine

Provides a 100% GMP-native (`Int`/`Nat`, zero `Nat.gcd` in `decide +kernel`) certification layer
on top of `Durer.AsymptoticOverlap` for ANY strictly concave rational cap embedded with
anisotropic scaling `(√A, √B)` (`(1, 1)` for 2D planar caps; `(2, 6)` for regular tetrahedron faces):

1. **`RawRat` (`ℤ × ℕ`)**: zero-GCD exact rational arithmetic with exact cast-to-`ℝ` lemmas.
2. **`ofAnisoRatCap`**: builds `AsymptoticCap` from `RawRat` coordinates with fast pure-kernel
   `decide +kernel` checks for injectivity, positive face orientation, opposite edge orientation,
   witnessed exact face gradients `gradR`, and witnessed exact Gaussian curvatures `kapR`.
3. **Auto Structural + Mode A + Mode B Clause Checker (`checkOrigRange`)**: verifies arbitrary
   ranges of packed clauses in `clauseDB` directly against `varOf : ℕ → Option (AsymVar C nFans)`,
   using precomputed integer lower-bound tables `edgeWLo` (Mode A) and `fanSpecs` (Mode B).
4. **Master Chunked LRAT Bridge (`asymptotic_cap_hasNoNet_of_chunked_lrat`)**: combines `hOrig`,
   chunked `Durer.Cert.checkR` replay, and `hEmpty` into
   `∃ s₀ > 0, ∀ s ∈ (0, s₀], HasNoNet (ac.capFaceFinsets F s)`!
-/

namespace Durer.AsymptoticCapBridge

open Durer Durer.Cert Durer.Asymptotic Durer.Finite3D Durer.Finite3DCapBridge

/-! ## Section 1: Zero-GCD Exact Rational Arithmetic (`RawRat`) -/

/-- Unreduced exact rational `r.1 / r.2` (requiring `0 < r.2`), avoiding `Nat.gcd` in the kernel. -/
abbrev RawRat : Type := ℤ × ℕ

namespace RawRat

@[expose] noncomputable def toQ (r : RawRat) : ℚ := (r.1 : ℚ) / (r.2 : ℚ)

@[expose] noncomputable def toR (r : RawRat) : ℝ := (r.1 : ℝ) / (r.2 : ℝ)

lemma toQ_cast (r : RawRat) : (r.toQ : ℝ) = r.toR := by
  unfold toQ toR; push_cast; rfl

@[expose] def zero : RawRat := (0, 1)

@[expose] def ofNat (n : ℕ) : RawRat := (Int.ofNat n, 1)

@[expose] def neg (a : RawRat) : RawRat := (-a.1, a.2)

@[expose] def add (a b : RawRat) : RawRat :=
  (a.1 * Int.ofNat b.2 + b.1 * Int.ofNat a.2, a.2 * b.2)

@[expose] def sub (a b : RawRat) : RawRat :=
  (a.1 * Int.ofNat b.2 - b.1 * Int.ofNat a.2, a.2 * b.2)

@[expose] def mul (a b : RawRat) : RawRat :=
  (a.1 * b.1, a.2 * b.2)

@[expose] def pos (a : RawRat) : Bool := decide (0 < a.1 ∧ 0 < a.2)

@[expose] def eqB (a b : RawRat) : Bool :=
  decide (0 < a.2 ∧ 0 < b.2 ∧ a.1 * Int.ofNat b.2 = b.1 * Int.ofNat a.2)

@[expose] def leB (a b : RawRat) : Bool :=
  decide (0 < a.2 ∧ 0 < b.2 ∧ a.1 * Int.ofNat b.2 ≤ b.1 * Int.ofNat a.2)

@[expose] def ltB (a b : RawRat) : Bool :=
  decide (0 < a.2 ∧ 0 < b.2 ∧ a.1 * Int.ofNat b.2 < b.1 * Int.ofNat a.2)

lemma toR_zero : zero.toR = 0 := by simp [zero, toR]

lemma toR_ofNat (n : ℕ) : (ofNat n).toR = (n : ℝ) := by simp [ofNat, toR]

lemma toR_neg (a : RawRat) : a.neg.toR = -a.toR := by
  unfold neg toR; simp [neg_div]

lemma toR_add {a b : RawRat} (ha : 0 < a.2) (hb : 0 < b.2) :
    (add a b).toR = a.toR + b.toR := by
  unfold add toR
  have haR : (a.2 : ℝ) ≠ 0 := (Nat.cast_pos.mpr ha).ne'
  have hbR : (b.2 : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  simp only [Int.ofNat_eq_natCast]; push_cast; field_simp [haR, hbR]

lemma toR_sub {a b : RawRat} (ha : 0 < a.2) (hb : 0 < b.2) :
    (sub a b).toR = a.toR - b.toR := by
  unfold sub toR
  have haR : (a.2 : ℝ) ≠ 0 := (Nat.cast_pos.mpr ha).ne'
  have hbR : (b.2 : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  simp only [Int.ofNat_eq_natCast]; push_cast; field_simp [haR, hbR]

lemma toR_mul (a b : RawRat) : (mul a b).toR = a.toR * b.toR := by
  unfold mul toR; push_cast; ring

lemma pos_sound {a : RawRat} (h : a.pos = true) : 0 < a.toR := by
  simp only [pos, decide_eq_true_eq] at h
  unfold toR
  have h1 : (0 : ℝ) < a.1 := by exact_mod_cast h.1
  have h2 : (0 : ℝ) < a.2 := Nat.cast_pos.mpr h.2
  exact div_pos h1 h2

lemma eqB_sound {a b : RawRat} (h : eqB a b = true) : a.toR = b.toR := by
  simp only [eqB, decide_eq_true_eq] at h
  unfold toR
  have haR : (a.2 : ℝ) ≠ 0 := (Nat.cast_pos.mpr h.1).ne'
  have hbR : (b.2 : ℝ) ≠ 0 := (Nat.cast_pos.mpr h.2.1).ne'
  have heq : (a.1 : ℝ) * (b.2 : ℝ) = (b.1 : ℝ) * (a.2 : ℝ) := by
    have : ((a.1 * Int.ofNat b.2 : ℤ) : ℝ) = ((b.1 * Int.ofNat a.2 : ℤ) : ℝ) := by exact_mod_cast h.2.2
    simpa using this
  exact (div_eq_div_iff haR hbR).mpr heq

lemma eqB_complete {a b : RawRat} (ha : 0 < a.2) (hb : 0 < b.2) (h : a.toR = b.toR) :
    eqB a b = true := by
  simp only [eqB, decide_eq_true_eq]
  refine ⟨ha, hb, ?_⟩
  unfold toR at h
  have haR : (a.2 : ℝ) ≠ 0 := (Nat.cast_pos.mpr ha).ne'
  have hbR : (b.2 : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  have heq := (div_eq_div_iff haR hbR).mp h
  have : ((a.1 * Int.ofNat b.2 : ℤ) : ℝ) = ((b.1 * Int.ofNat a.2 : ℤ) : ℝ) := by simpa using heq
  exact_mod_cast this

lemma leB_sound {a b : RawRat} (h : leB a b = true) : a.toR ≤ b.toR := by
  simp only [leB, decide_eq_true_eq] at h
  unfold toR
  have haR : (0 : ℝ) < a.2 := Nat.cast_pos.mpr h.1
  have hbR : (0 : ℝ) < b.2 := Nat.cast_pos.mpr h.2.1
  have hle : (a.1 : ℝ) * (b.2 : ℝ) ≤ (b.1 : ℝ) * (a.2 : ℝ) := by
    have : ((a.1 * Int.ofNat b.2 : ℤ) : ℝ) ≤ ((b.1 * Int.ofNat a.2 : ℤ) : ℝ) := by exact_mod_cast h.2.2
    simpa using this
  exact (div_le_div_iff₀ haR hbR).mpr hle

lemma leB_complete {a b : RawRat} (ha : 0 < a.2) (hb : 0 < b.2) (h : a.toR ≤ b.toR) :
    leB a b = true := by
  simp only [leB, decide_eq_true_eq]
  refine ⟨ha, hb, ?_⟩
  unfold toR at h
  have haR : (0 : ℝ) < a.2 := Nat.cast_pos.mpr ha
  have hbR : (0 : ℝ) < b.2 := Nat.cast_pos.mpr hb
  have hle := (div_le_div_iff₀ haR hbR).mp h
  have : ((a.1 * Int.ofNat b.2 : ℤ) : ℝ) ≤ ((b.1 * Int.ofNat a.2 : ℤ) : ℝ) := by simpa using hle
  exact_mod_cast this

lemma ltB_sound {a b : RawRat} (h : ltB a b = true) : a.toR < b.toR := by
  simp only [ltB, decide_eq_true_eq] at h
  unfold toR
  have haR : (0 : ℝ) < a.2 := Nat.cast_pos.mpr h.1
  have hbR : (0 : ℝ) < b.2 := Nat.cast_pos.mpr h.2.1
  have hlt : (a.1 : ℝ) * (b.2 : ℝ) < (b.1 : ℝ) * (a.2 : ℝ) := by
    have : ((a.1 * Int.ofNat b.2 : ℤ) : ℝ) < ((b.1 * Int.ofNat a.2 : ℤ) : ℝ) := by exact_mod_cast h.2.2
    simpa using this
  exact (div_lt_div_iff₀ haR hbR).mpr hlt

end RawRat

/-- Zero-GCD 2D vector subtraction on `RawRat × RawRat`. -/
@[expose] def sub2Raw (a b : RawRat × RawRat) : RawRat × RawRat :=
  (RawRat.sub a.1 b.1, RawRat.sub a.2 b.2)

/-- Zero-GCD 2D signed area `det2Raw a b c`. -/
@[expose] def det2Raw (a b c : RawRat × RawRat) : RawRat :=
  RawRat.sub (RawRat.mul (RawRat.sub b.1 a.1) (RawRat.sub c.2 a.2))
             (RawRat.mul (RawRat.sub b.2 a.2) (RawRat.sub c.1 a.1))

/-- Zero-GCD 2D determinant from origin `det2Raw0 u v = u₁ v₂ - u₂ v₁`. -/
@[expose] def det2Raw0 (u v : RawRat × RawRat) : RawRat :=
  RawRat.sub (RawRat.mul u.1 v.2) (RawRat.mul u.2 v.1)

/-- Zero-GCD anisotropic dot product `A * a₁ * b₁ + B * a₂ * b₂`. -/
@[expose] def dot2AnisoRaw (A B : ℕ) (a b : RawRat × RawRat) : RawRat :=
  RawRat.add (RawRat.mul (RawRat.ofNat A) (RawRat.mul a.1 b.1))
             (RawRat.mul (RawRat.ofNat B) (RawRat.mul a.2 b.2))

lemma det2Raw_toR {a b c : RawRat × RawRat}
    (ha1 : 0 < a.1.2) (ha2 : 0 < a.2.2) (hb1 : 0 < b.1.2) (hb2 : 0 < b.2.2)
    (hc1 : 0 < c.1.2) (hc2 : 0 < c.2.2) :
    (det2Raw a b c).toR =
      (b.1.toR - a.1.toR) * (c.2.toR - a.2.toR) - (b.2.toR - a.2.toR) * (c.1.toR - a.1.toR) := by
  unfold det2Raw
  rw [RawRat.toR_sub (Nat.mul_pos (Nat.mul_pos hb1 ha1) (Nat.mul_pos hc2 ha2))
                     (Nat.mul_pos (Nat.mul_pos hb2 ha2) (Nat.mul_pos hc1 ha1)),
      RawRat.toR_mul, RawRat.toR_mul,
      RawRat.toR_sub hb1 ha1, RawRat.toR_sub hc2 ha2, RawRat.toR_sub hb2 ha2, RawRat.toR_sub hc1 ha1]

lemma det2Raw0_toR {u v : RawRat × RawRat}
    (hu1 : 0 < u.1.2) (hu2 : 0 < u.2.2) (hv1 : 0 < v.1.2) (hv2 : 0 < v.2.2) :
    (det2Raw0 u v).toR = u.1.toR * v.2.toR - u.2.toR * v.1.toR := by
  unfold det2Raw0
  rw [RawRat.toR_sub (Nat.mul_pos hu1 hv2) (Nat.mul_pos hu2 hv1), RawRat.toR_mul, RawRat.toR_mul]

lemma dot2AnisoRaw_toR (A B : ℕ) {a b : RawRat × RawRat}
    (ha1 : 0 < a.1.2) (ha2 : 0 < a.2.2) (hb1 : 0 < b.1.2) (hb2 : 0 < b.2.2) :
    (dot2AnisoRaw A B a b).toR =
      (A : ℝ) * a.1.toR * b.1.toR + (B : ℝ) * a.2.toR * b.2.toR := by
  unfold dot2AnisoRaw
  rw [RawRat.toR_add (Nat.mul_pos Nat.one_pos (Nat.mul_pos ha1 hb1))
                     (Nat.mul_pos Nat.one_pos (Nat.mul_pos ha2 hb2)),
      RawRat.toR_mul, RawRat.toR_mul, RawRat.toR_mul, RawRat.toR_mul,
      RawRat.toR_ofNat, RawRat.toR_ofNat]
  ring

/-! ## Section 2: Anisotropic `AsymptoticCap` Construction & Witnessed `grad` / `kappa` -/

/-- Embed `(x, y) : RawRat × RawRat` into `E2` with anisotropic scaling `(√A, √B)`. -/
@[expose] noncomputable def anisoRawToE2 (A B : ℕ) (p : RawRat × RawRat) : E2 :=
  mkE2 (Real.sqrt A * p.1.toR) (Real.sqrt B * p.2.toR)

/-- Boolean directed-edge test `u → v` in cyclic order of face `f`. -/
@[expose] def hasDirEdgeB {n : ℕ} (f : Fin n × Fin n × Fin n) (u v : Fin n) : Bool :=
  (f.1 == u && f.2.1 == v) || (f.2.1 == u && f.2.2 == v) || (f.2.2 == u && f.1 == v)

lemma hasDirEdgeB_iff {n : ℕ} (f : Fin n × Fin n × Fin n) (u v : Fin n) :
    hasDirEdgeB f u v = true ↔ Durer.Asymptotic.hasDirEdge f u v := by
  simp [hasDirEdgeB, Durer.Asymptotic.hasDirEdge, or_assoc]

/-- Fast `O(|E|·|F|)` pure-kernel check for `AsymptoticCap.edge_opp_orient`. -/
@[expose] def checkEdgeOppOrient (C : CapComplex) : Bool :=
  C.intEdges.all fun e =>
    let fs := C.faces.filter fun f =>
      (e.1.val == f.1.val || e.1.val == f.2.1.val || e.1.val == f.2.2.val) &&
      (e.2.val == f.1.val || e.2.val == f.2.1.val || e.2.val == f.2.2.val)
    match fs with
    | [f1, f2] =>
      (hasDirEdgeB f1 e.1 e.2 && hasDirEdgeB f2 e.2 e.1) ||
      (hasDirEdgeB f1 e.2 e.1 && hasDirEdgeB f2 e.1 e.2)
    | _ => false

theorem edgeOppOrient_sound (C : CapComplex) (hc : checkEdgeOppOrient C = true) :
    ∀ k : C.EdgeIdx,
      (Durer.Asymptotic.hasDirEdge C.faces[C.face1 k] C.intEdges[k].1 C.intEdges[k].2 ∧
       Durer.Asymptotic.hasDirEdge C.faces[C.face2 k] C.intEdges[k].2 C.intEdges[k].1) ∨
      (Durer.Asymptotic.hasDirEdge C.faces[C.face1 k] C.intEdges[k].2 C.intEdges[k].1 ∧
       Durer.Asymptotic.hasDirEdge C.faces[C.face2 k] C.intEdges[k].1 C.intEdges[k].2) := by
  intro k
  have hk := List.all_eq_true.mp hc C.intEdges[k] (List.getElem_mem k.isLt)
  dsimp only at hk
  let p : Fin C.n × Fin C.n × Fin C.n → Bool := fun f =>
    (C.intEdges[k].1.val == f.1.val || C.intEdges[k].1.val == f.2.1.val || C.intEdges[k].1.val == f.2.2.val) &&
    (C.intEdges[k].2.val == f.1.val || C.intEdges[k].2.val == f.2.1.val || C.intEdges[k].2.val == f.2.2.val)
  have hp_iff : ∀ f, p f = true ↔ edgeInFace C.intEdges[k] f := by
    intro f; simp [p, edgeInFace, memFace, Fin.ext_iff, or_assoc]
  cases hfs : C.faces.filter p with
  | nil => rw [hfs] at hk; cases hk
  | cons f1 rest =>
    cases rest with
    | nil => rw [hfs] at hk; cases hk
    | cons f2 rest2 =>
      cases rest2 with
      | cons _ _ => rw [hfs] at hk; cases hk
      | nil =>
        rw [hfs] at hk
        simp only [Bool.or_eq_true, Bool.and_eq_true, hasDirEdgeB_iff] at hk
        have hf1_mem : C.faces[C.face1 k] ∈ [f1, f2] := by
          rw [← hfs, List.mem_filter]
          exact ⟨List.getElem_mem _, (hp_iff _).mpr (C.face1_mem k)⟩
        have hf2_mem : C.faces[C.face2 k] ∈ [f1, f2] := by
          rw [← hfs, List.mem_filter]
          exact ⟨List.getElem_mem _, (hp_iff _).mpr (C.face2_mem k)⟩
        -- Since `C.face1 k ≠ C.face2 k`, `C.faces.filter p = [f1, f2]` has `f1 = C.faces[face1 k]` and
        -- `f2 = C.faces[face2 k]` or vice versa (wait: what if `f1 = f2`? Then `hasDirEdge f1 e1 e2 ∧ hasDirEdge f1 e2 e1`,
        -- which is actually STILL valid for the disjunction!).
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf1_mem hf2_mem
        -- Wait: if `f1 = f2`, both `faces[face1 k]` and `faces[face2 k]` equal `f1`, and `hk` gives both directions on `f1`!
        -- Wait: what if `C.faces[face1 k] = f1` and `C.faces[face2 k] = f1`? That can only happen if `f1 = f2`!
        -- Let's show `C.faces[face1 k] = f1 ∧ C.faces[face2 k] = f2 ∨ C.faces[face1 k] = f2 ∧ C.faces[face2 k] = f1`
        -- by counting indices in `List.finRange C.faces.length`!
        have hpair : (C.faces[C.face1 k] = f1 ∧ C.faces[C.face2 k] = f2) ∨
            (C.faces[C.face1 k] = f2 ∧ C.faces[C.face2 k] = f1) := by
          have hmap : ((List.finRange C.faces.length).filter fun i => p C.faces[i]).map
              (fun i => C.faces[i]) = C.faces.filter p := by
            have hmf : ∀ l : List (Fin C.faces.length),
                (l.filter (fun i => p C.faces[i])).map (fun i => C.faces[i]) =
                  (l.map (fun i => C.faces[i])).filter p := by
              intro l; induction l with
              | nil => rfl
              | cons a tl ih =>
                by_cases hpa : p C.faces[a] = true
                · simp only [List.filter_cons, List.map_cons, hpa, ↓reduceIte, ih]
                · have hpf : p C.faces[a] = false := Bool.eq_false_iff.mpr hpa
                  simp only [List.filter_cons, List.map_cons, hpf, Bool.false_eq_true, ↓reduceIte, ih]
            rw [hmf]
            have h1 : (List.finRange C.faces.length).map (fun i => C.faces[i]) = C.faces := by
              apply List.ext_getElem <;> simp
            rw [h1]
          rw [hfs] at hmap
          cases hfi : (List.finRange C.faces.length).filter (fun i => p C.faces[i]) with
          | nil => rw [hfi] at hmap; simp at hmap
          | cons i1 r1 =>
            cases r1 with
            | nil => rw [hfi] at hmap; simp at hmap
            | cons i2 r2 =>
              cases r2 with
              | cons _ _ => rw [hfi] at hmap; simp at hmap
              | nil =>
                rw [hfi] at hmap
                simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
                have h1in : C.face1 k ∈ [i1, i2] := by
                  rw [← hfi, List.mem_filter]
                  exact ⟨List.mem_finRange _, (hp_iff _).mpr (C.face1_mem k)⟩
                have h2in : C.face2 k ∈ [i1, i2] := by
                  rw [← hfi, List.mem_filter]
                  exact ⟨List.mem_finRange _, (hp_iff _).mpr (C.face2_mem k)⟩
                have hne := C.face1_ne_face2 k
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h1in h2in
                rcases h1in with h1a | h1b <;> rcases h2in with h2a | h2b
                · exact absurd (h1a.trans h2a.symm) hne
                · left; exact ⟨(congrArg (fun i : C.FaceIdx => C.faces[i]) h1a).trans hmap.1,
                               (congrArg (fun i : C.FaceIdx => C.faces[i]) h2b).trans hmap.2⟩
                · right; exact ⟨(congrArg (fun i : C.FaceIdx => C.faces[i]) h1b).trans hmap.2,
                                (congrArg (fun i : C.FaceIdx => C.faces[i]) h2a).trans hmap.1⟩
                · exact absurd (h1b.trans h2b.symm) hne
        rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; rw [ha, hb]; exact ⟨h1, h2⟩
        · right; rw [ha, hb]; exact ⟨h1, h2⟩
        · right; rw [ha, hb]; exact ⟨h2, h1⟩
        · left; rw [ha, hb]; exact ⟨h2, h1⟩

/-- Pure-kernel check that all `PR` and `ZR` denominators are strictly positive. -/
@[expose] def checkRawDenPos {n : ℕ} (PR : Fin n → RawRat × RawRat) (ZR : Fin n → RawRat) : Bool :=
  (List.finRange n).all fun v =>
    decide (0 < (PR v).1.2 ∧ 0 < (PR v).2.2 ∧ 0 < (ZR v).2)

/-- Pure-kernel check that all `PR` points are pairwise distinct (zero-GCD). -/
@[expose] def checkPRDistinct {n : ℕ} (PR : Fin n → RawRat × RawRat) : Bool :=
  (List.finRange n).all fun u =>
    (List.finRange n).all fun v =>
      if u.val < v.val then !(RawRat.eqB (PR u).1 (PR v).1 && RawRat.eqB (PR u).2 (PR v).2)
      else true

/-- Pure-kernel check that every face of `C` has strictly positive `det2Raw` (zero-GCD). -/
@[expose] def checkFacesPosRaw (C : CapComplex) (PR : Fin C.n → RawRat × RawRat) : Bool :=
  (List.finRange C.faces.length).all fun i =>
    (det2Raw (PR C.faces[i].1) (PR C.faces[i].2.1) (PR C.faces[i].2.2)).pos

/-- Construct an `AsymptoticCap` from anisotropic `(√A, √B)` `RawRat` coordinates with pure-kernel checks. -/
@[expose] noncomputable def ofAnisoRatCap (A B : ℕ) (hA : 0 < A) (hB : 0 < B)
    (C : CapComplex) (PR : Fin C.n → RawRat × RawRat) (ZR : Fin C.n → RawRat)
    (hden : checkRawDenPos PR ZR = true)
    (hdist : checkPRDistinct PR = true)
    (hpos : checkFacesPosRaw C PR = true)
    (hfdist : checkCapFacesDistinct C = true)
    (hshared : checkCapSharedEdgesInt C = true)
    (hopp : checkEdgeOppOrient C = true) :
    AsymptoticCap where
  C := C
  P := fun v => anisoRawToE2 A B (PR v)
  Z := fun v => (ZR v).toR
  P_inj := by
    have hden' : ∀ v : Fin C.n, 0 < (PR v).1.2 ∧ 0 < (PR v).2.2 ∧ 0 < (ZR v).2 := fun v =>
      of_decide_eq_true (List.all_eq_true.mp hden v (List.mem_finRange v))
    have hsqrtA : (Real.sqrt A : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hA)).ne'
    have hsqrtB : (Real.sqrt B : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hB)).ne'
    have hne_lt : ∀ u v : Fin C.n, u.val < v.val → anisoRawToE2 A B (PR u) ≠ anisoRawToE2 A B (PR v) := by
      intro u v hlt heq
      have h0 : (PR u).1.toR = (PR v).1.toR :=
        mul_left_cancel₀ hsqrtA (congrArg (fun x : E2 => x 0) heq)
      have h1 : (PR u).2.toR = (PR v).2.toR :=
        mul_left_cancel₀ hsqrtB (congrArg (fun x : E2 => x 1) heq)
      have hb1 := RawRat.eqB_complete (hden' u).1 (hden' v).1 h0
      have hb2 := RawRat.eqB_complete (hden' u).2.1 (hden' v).2.1 h1
      have hchk := List.all_eq_true.mp (List.all_eq_true.mp hdist u (List.mem_finRange u)) v (List.mem_finRange v)
      simp [hlt, hb1, hb2] at hchk
    intro u v heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hne_lt u v hlt heq
    · exact hne_lt v u hlt heq.symm
  face_pos := by
    have hden' : ∀ v : Fin C.n, 0 < (PR v).1.2 ∧ 0 < (PR v).2.2 ∧ 0 < (ZR v).2 := fun v =>
      of_decide_eq_true (List.all_eq_true.mp hden v (List.mem_finRange v))
    intro i
    have hpi := RawRat.pos_sound (List.all_eq_true.mp hpos i (List.mem_finRange i))
    rw [det2Raw_toR (hden' _).1 (hden' _).2.1 (hden' _).1 (hden' _).2.1 (hden' _).1 (hden' _).2.1] at hpi
    unfold det2 anisoRawToE2
    simp only [mkE2_apply_zero, mkE2_apply_one]
    have hfactor : (Real.sqrt A * (PR C.faces[i].2.1).1.toR - Real.sqrt A * (PR C.faces[i].1).1.toR) *
        (Real.sqrt B * (PR C.faces[i].2.2).2.toR - Real.sqrt B * (PR C.faces[i].1).2.toR) -
        (Real.sqrt B * (PR C.faces[i].2.1).2.toR - Real.sqrt B * (PR C.faces[i].1).2.toR) *
        (Real.sqrt A * (PR C.faces[i].2.2).1.toR - Real.sqrt A * (PR C.faces[i].1).1.toR) =
        (Real.sqrt A * Real.sqrt B) *
        (((PR C.faces[i].2.1).1.toR - (PR C.faces[i].1).1.toR) *
         ((PR C.faces[i].2.2).2.toR - (PR C.faces[i].1).2.toR) -
         ((PR C.faces[i].2.1).2.toR - (PR C.faces[i].1).2.toR) *
         ((PR C.faces[i].2.2).1.toR - (PR C.faces[i].1).1.toR)) := by ring
    rw [hfactor]
    have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hA)
    have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hB)
    exact mul_pos (mul_pos hsA hsB) hpi
  face_inj := capFacesDistinct_sound C hfdist
  shared_is_intEdge := capSharedEdgesInt_sound C hshared
  edge_opp_orient := edgeOppOrient_sound C hopp

/-- Pure-kernel zero-GCD check that witnessed `gradR i` solves the exact linear face equations. -/
@[expose] def checkGradsRaw (C : CapComplex) (PR : Fin C.n → RawRat × RawRat) (ZR : Fin C.n → RawRat)
    (gradR : Fin C.faces.length → RawRat × RawRat) : Bool :=
  (List.finRange C.faces.length).all fun i =>
    let f := C.faces[i]
    let g := gradR i
    let pa := PR f.1; let pb := PR f.2.1; let pc := PR f.2.2
    let za := ZR f.1; let zb := ZR f.2.1; let zc := ZR f.2.2
    decide (0 < g.1.2 ∧ 0 < g.2.2) &&
    RawRat.eqB (RawRat.add (RawRat.mul g.1 (RawRat.sub pb.1 pa.1))
                           (RawRat.mul g.2 (RawRat.sub pb.2 pa.2))) (RawRat.sub zb za) &&
    RawRat.eqB (RawRat.add (RawRat.mul g.1 (RawRat.sub pc.1 pa.1))
                           (RawRat.mul g.2 (RawRat.sub pc.2 pa.2))) (RawRat.sub zc za)

theorem grad_ofAnisoRatCap {A B : ℕ} {hA : 0 < A} {hB : 0 < B}
    {C : CapComplex} {PR : Fin C.n → RawRat × RawRat} {ZR : Fin C.n → RawRat}
    {hden hdist hpos hfdist hshared hopp}
    (gradR : Fin C.faces.length → RawRat × RawRat)
    (hgrad : checkGradsRaw C PR ZR gradR = true) (i : C.FaceIdx) :
    (ofAnisoRatCap A B hA hB C PR ZR hden hdist hpos hfdist hshared hopp).grad i =
      mkE2 ((gradR i).1.toR / Real.sqrt A) ((gradR i).2.toR / Real.sqrt B) := by
  set ac := ofAnisoRatCap A B hA hB C PR ZR hden hdist hpos hfdist hshared hopp
  have hden' : ∀ v : Fin C.n, 0 < (PR v).1.2 ∧ 0 < (PR v).2.2 ∧ 0 < (ZR v).2 := fun v =>
    of_decide_eq_true (List.all_eq_true.mp hden v (List.mem_finRange v))
  have hgi := List.all_eq_true.mp hgrad i (List.mem_finRange i)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hgi
  obtain ⟨⟨⟨hg1, hg2⟩, heq1⟩, heq2⟩ := hgi
  have h1 := RawRat.eqB_sound heq1
  have h2 := RawRat.eqB_sound heq2
  rw [RawRat.toR_add (Nat.mul_pos hg1 (Nat.mul_pos (hden' _).1 (hden' _).1))
                     (Nat.mul_pos hg2 (Nat.mul_pos (hden' _).2.1 (hden' _).2.1)),
      RawRat.toR_mul, RawRat.toR_mul,
      RawRat.toR_sub (hden' _).1 (hden' _).1, RawRat.toR_sub (hden' _).2.1 (hden' _).2.1,
      RawRat.toR_sub (hden' _).2.2 (hden' _).2.2] at h1
  rw [RawRat.toR_add (Nat.mul_pos hg1 (Nat.mul_pos (hden' _).1 (hden' _).1))
                     (Nat.mul_pos hg2 (Nat.mul_pos (hden' _).2.1 (hden' _).2.1)),
      RawRat.toR_mul, RawRat.toR_mul,
      RawRat.toR_sub (hden' _).1 (hden' _).1, RawRat.toR_sub (hden' _).2.1 (hden' _).2.1,
      RawRat.toR_sub (hden' _).2.2 (hden' _).2.2] at h2
  have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hA)).ne'
  have hsB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hB)).ne'
  have hD : det2 (ac.P C.faces[i].1) (ac.P C.faces[i].2.1) (ac.P C.faces[i].2.2) ≠ 0 :=
    (ac.face_pos i).ne'
  have hba := ac.inner_grad_eq i (Or.inr (Or.inl rfl)) (Or.inl rfl)
  have hca := ac.inner_grad_eq i (Or.inr (Or.inr rfl)) (Or.inl rfl)
  rw [e2_inner] at hba hca
  simp only [ac, ofAnisoRatCap, anisoRawToE2, PiLp.sub_apply, mkE2_apply_zero, mkE2_apply_one] at hba hca hD
  set d1x := Real.sqrt A * (PR C.faces[i].2.1).1.toR - Real.sqrt A * (PR C.faces[i].1).1.toR
  set d1y := Real.sqrt B * (PR C.faces[i].2.1).2.toR - Real.sqrt B * (PR C.faces[i].1).2.toR
  set d2x := Real.sqrt A * (PR C.faces[i].2.2).1.toR - Real.sqrt A * (PR C.faces[i].1).1.toR
  set d2y := Real.sqrt B * (PR C.faces[i].2.2).2.toR - Real.sqrt B * (PR C.faces[i].1).2.toR
  set ex := (ac.grad i) 0 - (gradR i).1.toR / Real.sqrt A
  set ey := (ac.grad i) 1 - (gradR i).2.toR / Real.sqrt B
  have hba' : (ac.grad i) 0 * d1x + (ac.grad i) 1 * d1y = (ZR C.faces[i].2.1).toR - (ZR C.faces[i].1).toR := hba
  have hca' : (ac.grad i) 0 * d2x + (ac.grad i) 1 * d2y = (ZR C.faces[i].2.2).toR - (ZR C.faces[i].1).toR := hca
  have he1 : ex * d1x + ey * d1y = 0 := by
    have hg1 : (gradR i).1.toR / Real.sqrt A * d1x + (gradR i).2.toR / Real.sqrt B * d1y =
        (ZR C.faces[i].2.1).toR - (ZR C.faces[i].1).toR := by
      dsimp only [d1x, d1y]; field_simp [hsA, hsB]; linarith
    have hexp : ex * d1x + ey * d1y =
        ((ac.grad i) 0 * d1x + (ac.grad i) 1 * d1y) -
        ((gradR i).1.toR / Real.sqrt A * d1x + (gradR i).2.toR / Real.sqrt B * d1y) := by
      dsimp only [ex, ey]; ring
    linarith
  have he2 : ex * d2x + ey * d2y = 0 := by
    have hg2 : (gradR i).1.toR / Real.sqrt A * d2x + (gradR i).2.toR / Real.sqrt B * d2y =
        (ZR C.faces[i].2.2).toR - (ZR C.faces[i].1).toR := by
      dsimp only [d2x, d2y]; field_simp [hsA, hsB]; linarith
    have hexp : ex * d2x + ey * d2y =
        ((ac.grad i) 0 * d2x + (ac.grad i) 1 * d2y) -
        ((gradR i).1.toR / Real.sqrt A * d2x + (gradR i).2.toR / Real.sqrt B * d2y) := by
      dsimp only [ex, ey]; ring
    linarith
  have hdet_ne : d1x * d2y - d1y * d2x ≠ 0 := by
    unfold det2 at hD; simpa [d1x, d1y, d2x, d2y] using hD
  have hex0 : ex = 0 := by
    have : ex * (d1x * d2y - d1y * d2x) = 0 := by linear_combination d2y * he1 - d1y * he2
    exact (mul_eq_zero.mp this).resolve_right hdet_ne
  have hey0 : ey = 0 := by
    have : ey * (d1x * d2y - d1y * d2x) = 0 := by linear_combination -d2x * he1 + d1x * he2
    exact (mul_eq_zero.mp this).resolve_right hdet_ne
  apply e2_ext
  · simp only [mkE2_apply_zero]; dsimp only [ex] at hex0; linarith
  · simp only [mkE2_apply_one]; dsimp only [ey] at hey0; linarith

/-- Pure-kernel check that `nbrs z` is the exact nodup list of interior-edge neighbors of `z`. -/
@[expose] def checkNbrs (C : CapComplex) (nbrs : Fin C.n → List (Fin C.n)) : Bool :=
  (List.finRange C.n).all fun z =>
    listNodup (nbrs z) &&
    (nbrs z).all (fun w => C.intEdges.any fun e => (e.1 == z && e.2 == w) || (e.1 == w && e.2 == z)) &&
    C.intEdges.all (fun e =>
      (!(e.1 == z) || (nbrs z).contains e.2) && (!(e.2 == z) || (nbrs z).contains e.1))

lemma nbrs_mem_iff {ac : AsymptoticCap} {nbrs : Fin ac.C.n → List (Fin ac.C.n)}
    (hnbrs : checkNbrs ac.C nbrs = true) (z : Fin ac.C.n) :
    (nbrs z).Nodup ∧ ∀ w : Fin ac.C.n, w ∈ nbrs z ↔ w ∈ ac.nbrsFinset z := by
  have hz := List.all_eq_true.mp hnbrs z (List.mem_finRange z)
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq] at hz
  refine ⟨nodup_of_listNodup hz.1.1, fun w => ?_⟩
  rw [ac.mem_nbrsFinset]
  constructor
  · intro hw
    obtain ⟨e, he, hcase⟩ := hz.1.2 w hw
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl he
    · exact Or.inr he
  · intro hadj
    rcases hadj with h1 | h2
    · have h := (hz.2 (z, w) h1).1
      rcases h with hne | hc
      · simp at hne
      · exact List.contains_iff_mem.mp hc
    · have h := (hz.2 (w, z) h2).2
      rcases h with hne | hc
      · simp at hne
      · exact List.contains_iff_mem.mp hc

/-- Pure-kernel check that `leftF u v` is the exact `leftFace u v` for all adjacent `(u, v)`. -/
@[expose] def checkLeftF (C : CapComplex) (nbrs : Fin C.n → List (Fin C.n))
    (leftF : Fin C.n → Fin C.n → Fin C.faces.length) : Bool :=
  (List.finRange C.n).all fun u =>
    (nbrs u).all fun v => hasDirEdgeB C.faces[leftF u v] u v

lemma leftF_eq {ac : AsymptoticCap} {nbrs : Fin ac.C.n → List (Fin ac.C.n)}
    {leftF : Fin ac.C.n → Fin ac.C.n → ac.C.FaceIdx}
    (hnbrs : checkNbrs ac.C nbrs = true) (hleftF : checkLeftF ac.C nbrs leftF = true)
    {u v : Fin ac.C.n} (hadj : primalAdj ac.C.intEdges u v) :
    leftF u v = ac.leftFace u v := by
  have hv_mem : v ∈ nbrs u := ((nbrs_mem_iff hnbrs u).2 v).mpr ((ac.mem_nbrsFinset u v).mpr hadj)
  have hdir := (hasDirEdgeB_iff _ _ _).mp
    (List.all_eq_true.mp (List.all_eq_true.mp hleftF u (List.mem_finRange u)) v hv_mem)
  exact (ac.leftFace_eq_of_hasDirEdge hadj hdir).symm

/-- Pure-kernel zero-GCD check that witnessed `kapR z` equals `kappa` for all interior vertices `z`,
using a per-vertex common denominator `kapDen z` (zero denominator blowup!). -/
@[expose] def checkKappasRaw (C : CapComplex)
    (gradR : Fin C.faces.length → RawRat × RawRat)
    (nbrs : Fin C.n → List (Fin C.n))
    (leftF : Fin C.n → Fin C.n → Fin C.faces.length)
    (kapR : Fin C.n → RawRat) (kapDen : Fin C.n → ℕ) : Bool :=
  (List.finRange C.n).all fun z =>
    if z.val < C.nRim then true
    else
      let D := kapDen z
      let kz := kapR z
      let terms := (nbrs z).map fun w => det2Raw0 (gradR (leftF w z)) (gradR (leftF z w))
      let divOk := terms.all fun t => decide (0 < t.2 ∧ D % t.2 = 0)
      let sumNum : ℤ := (terms.map fun t => t.1 * Int.ofNat (D / t.2)).sum
      decide (0 < D ∧ 0 < kz.2) && divOk &&
        decide (2 * kz.1 * Int.ofNat D = sumNum * Int.ofNat kz.2)

theorem kappa_ofAnisoRatCap {A B : ℕ} {hA : 0 < A} {hB : 0 < B}
    {C : CapComplex} {PR : Fin C.n → RawRat × RawRat} {ZR : Fin C.n → RawRat}
    {hden hdist hpos hfdist hshared hopp}
    (gradR : Fin C.faces.length → RawRat × RawRat)
    (nbrs : Fin C.n → List (Fin C.n))
    (leftF : Fin C.n → Fin C.n → Fin C.faces.length)
    (kapR : Fin C.n → RawRat) (kapDen : Fin C.n → ℕ)
    (hgrad : checkGradsRaw C PR ZR gradR = true)
    (hnbrs : checkNbrs C nbrs = true) (hleftF : checkLeftF C nbrs leftF = true)
    (hkap : checkKappasRaw C gradR nbrs leftF kapR kapDen = true)
    {z : Fin C.n} (hz : C.nRim ≤ z.val) :
    (ofAnisoRatCap A B hA hB C PR ZR hden hdist hpos hfdist hshared hopp).kappa z =
      (kapR z).toR / (Real.sqrt A * Real.sqrt B) := by
  let ac := ofAnisoRatCap A B hA hB C PR ZR hden hdist hpos hfdist hshared hopp
  have hchk := List.all_eq_true.mp hkap z (List.mem_finRange z)
  have hnotlt : ¬ z.val < C.nRim := by omega
  simp only [hnotlt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_map] at hchk
  obtain ⟨⟨⟨hD_pos, hkz_pos⟩, hdivOk⟩, hsumEq⟩ := hchk
  have hg_den : ∀ i : C.FaceIdx, 0 < (gradR i).1.2 ∧ 0 < (gradR i).2.2 := fun i => by
    have h := List.all_eq_true.mp hgrad i (List.mem_finRange i)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1
  have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hA)).ne'
  have hsB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hB)).ne'
  -- Rewrite `ac.kappa z` as `(1/2) * (∑ w ∈ nbrs z, (det2Raw0 ...).toR) / (√A * √B)`.
  have hnbrs_eq := nbrs_mem_iff (ac := ac) hnbrs z
  have htoFin : (nbrs z).toFinset = ac.nbrsFinset z := by
    ext w; rw [List.mem_toFinset]; exact hnbrs_eq.2 w
  have hsum_list : ∀ {α : Type} [DecidableEq α] (f : α → ℝ) (l : List α), l.Nodup →
      ∑ w ∈ l.toFinset, f w = (l.map f).sum := by
    intro α _ f l; induction l with
    | nil => intro _; simp
    | cons a tl ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      have hna : a ∉ tl.toFinset := fun hm => hnd.1 (List.mem_toFinset.mp hm)
      rw [List.toFinset_cons, Finset.sum_insert hna, List.map_cons, List.sum_cons, ih hnd.2]
  have hkappa_list : ac.kappa z =
      (1 / 2 : ℝ) * ((nbrs z).map fun w => det2 0 (ac.grad (ac.rightFace z w)) (ac.grad (ac.leftFace z w))).sum := by
    change (1 / 2 : ℝ) * ∑ w ∈ ac.nbrsFinset z, det2 0 (ac.grad (ac.rightFace z w)) (ac.grad (ac.leftFace z w)) = _
    congr 1
    rw [← htoFin]
    exact hsum_list (α := Fin C.n) (fun w : Fin C.n => det2 0 (ac.grad (ac.rightFace z w)) (ac.grad (ac.leftFace z w)))
      (nbrs z) hnbrs_eq.1
  rw [hkappa_list]
  have hmap_eq : ((nbrs z).map fun w => det2 0 (ac.grad (ac.rightFace z w)) (ac.grad (ac.leftFace z w))).sum =
      (((nbrs z).map fun w => (det2Raw0 (gradR (leftF w z)) (gradR (leftF z w))).toR).sum) /
        (Real.sqrt A * Real.sqrt B) := by
    have hpt : ∀ w ∈ nbrs z,
        det2 0 (ac.grad (ac.rightFace z w)) (ac.grad (ac.leftFace z w)) =
          (det2Raw0 (gradR (leftF w z)) (gradR (leftF z w))).toR / (Real.sqrt A * Real.sqrt B) := by
      intro w hw
      have hadj : primalAdj C.intEdges z w := (ac.mem_nbrsFinset z w).mp ((hnbrs_eq.2 w).mp hw)
      have hL : ac.leftFace z w = leftF z w := (leftF_eq (ac := ac) hnbrs hleftF hadj).symm
      have hR : ac.rightFace z w = leftF w z :=
        (leftF_eq (ac := ac) hnbrs hleftF (ac.primalAdj_symm hadj)).symm
      rw [hL, hR, grad_ofAnisoRatCap gradR hgrad, grad_ofAnisoRatCap gradR hgrad, det2_zero_eq,
        det2Raw0_toR (hg_den _).1 (hg_den _).2 (hg_den _).1 (hg_den _).2]
      simp only [mkE2_apply_zero, mkE2_apply_one]
      field_simp [hsA, hsB]
    have hsum_div : ∀ l : List (Fin C.n), (∀ w ∈ l,
        det2 0 (ac.grad (ac.rightFace z w)) (ac.grad (ac.leftFace z w)) =
          (det2Raw0 (gradR (leftF w z)) (gradR (leftF z w))).toR / (Real.sqrt A * Real.sqrt B)) →
        (l.map fun w => det2 0 (ac.grad (ac.rightFace z w)) (ac.grad (ac.leftFace z w))).sum =
          (l.map fun w => (det2Raw0 (gradR (leftF w z)) (gradR (leftF z w))).toR).sum /
            (Real.sqrt A * Real.sqrt B) := by
      intro l hl; induction l with
      | nil => show (0 : ℝ) = (0 : ℝ) / (Real.sqrt A * Real.sqrt B); exact (zero_div _).symm
      | cons a b ih =>
        simp only [List.map_cons, List.sum_cons, add_div]
        have ha := hl a (List.mem_cons_self ..)
        exact congrArg₂ (· + ·) ha (ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)))
    exact hsum_div (nbrs z) hpt
  rw [hmap_eq]
  -- Now prove `((nbrs z).map (fun w => (det2Raw0 ...).toR)).sum = 2 * (kapR z).toR`!
  have hsum_terms : ((nbrs z).map fun w => (det2Raw0 (gradR (leftF w z)) (gradR (leftF z w))).toR).sum =
      ((((nbrs z).map fun w => det2Raw0 (gradR (leftF w z)) (gradR (leftF z w))).map
        fun t => t.1 * Int.ofNat (kapDen z / t.2)).sum : ℝ) / (kapDen z : ℝ) := by
    have hD_ne : (kapDen z : ℝ) ≠ 0 := (Nat.cast_pos.mpr hD_pos).ne'
    have hgo : ∀ l : List RawRat, (∀ t ∈ l, 0 < t.2 ∧ kapDen z % t.2 = 0) →
        (l.map RawRat.toR).sum = ((l.map fun t => t.1 * Int.ofNat (kapDen z / t.2)).sum : ℝ) / (kapDen z : ℝ) := by
      intro l hl; induction l with
      | nil => simp
      | cons t tl ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div]
        have ht := hl t (List.mem_cons_self ..)
        rw [ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))]
        congr 1
        unfold RawRat.toR
        have ht2 : (t.2 : ℝ) ≠ 0 := (Nat.cast_pos.mpr ht.1).ne'
        have hmul : (kapDen z / t.2 : ℕ) * t.2 = kapDen z := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ht.2)
        have hmulR : ((kapDen z / t.2 : ℕ) : ℝ) * (t.2 : ℝ) = (kapDen z : ℝ) := by exact_mod_cast hmul
        push_cast
        rw [div_eq_div_iff ht2 hD_ne]
        calc (t.1 : ℝ) * (kapDen z : ℝ)
            = (t.1 : ℝ) * (((kapDen z / t.2 : ℕ) : ℝ) * (t.2 : ℝ)) := by rw [hmulR]
          _ = (t.1 : ℝ) * ((kapDen z / t.2 : ℕ) : ℝ) * (t.2 : ℝ) := by ring
    have hres := hgo ((nbrs z).map fun w => det2Raw0 (gradR (leftF w z)) (gradR (leftF z w)))
      (fun t ht => hdivOk t (List.mem_map.mp ht))
    simpa only [List.map_map, Function.comp_def] using hres
  rw [hsum_terms]
  unfold RawRat.toR
  have hD_ne : (kapDen z : ℝ) ≠ 0 := (Nat.cast_pos.mpr hD_pos).ne'
  have hkz_ne : ((kapR z).2 : ℝ) ≠ 0 := (Nat.cast_pos.mpr hkz_pos).ne'
  have hsumEqR : (2 : ℝ) * ((kapR z).1 : ℝ) * (kapDen z : ℝ) =
      ((((nbrs z).map fun w => det2Raw0 (gradR (leftF w z)) (gradR (leftF z w))).map
        fun t => t.1 * Int.ofNat (kapDen z / t.2)).sum : ℝ) * ((kapR z).2 : ℝ) := by
    have h : ((2 * (kapR z).1 * Int.ofNat (kapDen z) : ℤ) : ℝ) =
        (((((nbrs z).map fun w => det2Raw0 (gradR (leftF w z)) (gradR (leftF z w))).map
          fun t => t.1 * Int.ofNat (kapDen z / t.2)).sum * Int.ofNat (kapR z).2 : ℤ) : ℝ) := by
      exact_mod_cast hsumEq
    simpa [Int.cast_mul, Int.cast_ofNat] using h
  field_simp [hD_ne, hkz_ne, hsA, hsB]
  linarith

/-! ## Section 3: Mode A & Mode B Precomputed Integer Lower-Bound Tables -/

/-- Check that every `some ws` entry in the precomputed Mode A lower-bound table `edgeWLo` is a valid
integer lower bound (scaled by `edgeScale > 0`) on `kapR z * dot2AnisoRaw A B (P z - P x) (P y - P x)`. -/
@[expose] def checkEdgeWLoAll (A B edgeScale : ℕ) (C : CapComplex)
    (PR : Fin C.n → RawRat × RawRat) (kapR : Fin C.n → RawRat)
    (edgeWLo : Fin C.n → Fin C.n → Option (List ℤ)) : Bool :=
  decide (0 < edgeScale) &&
  (List.finRange C.n).all fun x =>
    (List.finRange C.n).all fun y =>
      match edgeWLo x y with
      | none => true
      | some ws =>
        (ws.length == C.n) &&
        (List.finRange C.n).all fun z =>
          if z.val < C.nRim || z == x then true
          else
            let wExact := RawRat.mul (kapR z) (dot2AnisoRaw A B (sub2Raw (PR z) (PR x)) (sub2Raw (PR y) (PR x)))
            RawRat.leB (ws.getD z.val 0, edgeScale) wExact

theorem checkEdgeWLoAll_sound {A B edgeScale : ℕ} {C : CapComplex}
    {PR : Fin C.n → RawRat × RawRat} {kapR : Fin C.n → RawRat}
    {edgeWLo : Fin C.n → Fin C.n → Option (List ℤ)}
    (h : checkEdgeWLoAll A B edgeScale C PR kapR edgeWLo = true) :
    0 < edgeScale ∧ ∀ (x y : Fin C.n) (ws : List ℤ), edgeWLo x y = some ws →
      ws.length = C.n ∧ ∀ z : Fin C.n, C.nRim ≤ z.val → z ≠ x →
        RawRat.leB (ws.getD z.val 0, edgeScale)
          (RawRat.mul (kapR z) (dot2AnisoRaw A B (sub2Raw (PR z) (PR x)) (sub2Raw (PR y) (PR x)))) = true := by
  unfold checkEdgeWLoAll at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, fun x y ws hxy => ?_⟩
  have hy := h.2 x (List.mem_finRange x) y (List.mem_finRange y)
  rw [hxy] at hy
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hy
  refine ⟨hy.1, fun z hz_int hz_ne => ?_⟩
  have hz := hy.2 z (List.mem_finRange z)
  have hcond : (z.val < C.nRim || z == x) = false := by
    simp [Nat.not_lt.mpr hz_int, hz_ne]
  simpa [hcond] using hz

/-- Combinatorial + numerical specification of a single Mode B vertex-fan overlap configuration. -/
structure FanSpecData (C : CapComplex) where
  v : Fin C.n
  fB : Fin C.faces.length
  fA : Fin C.faces.length
  arc : List (Fin C.n)
  rest : List (Fin C.n)
  r1Idx : Fin 4
  r2Idx : Fin 4
  fanScale : ℕ
  c1Lo : List ℤ
  c2Lo : List ℤ

/-- The 4 `RawRat × RawRat` cone-generating rays `[u1, u2, -v1, -v2]` for a `FanSpecData`. -/
@[expose] def FanSpecData.coneRayRaw {C : CapComplex} (PR : Fin C.n → RawRat × RawRat)
    (fs : FanSpecData C) : Fin 4 → RawRat × RawRat
  | ⟨0, _⟩ => sub2Raw (PR (succInFace C.faces[fs.fB] fs.v)) (PR fs.v)
  | ⟨1, _⟩ => sub2Raw (PR (predInFace C.faces[fs.fB] fs.v)) (PR fs.v)
  | ⟨2, _⟩ => sub2Raw (PR fs.v) (PR (succInFace C.faces[fs.fA] fs.v))
  | ⟨3, _⟩ => sub2Raw (PR fs.v) (PR (predInFace C.faces[fs.fA] fs.v))

/-- Pure-kernel check that a `FanSpecData` satisfies all `VertexFanSpec` axioms, has positive
`det2Raw0 r1 r2`, and has valid `c1Lo, c2Lo` integer lower bounds scaled by `fanScale > 0`. -/
@[expose] def checkFanSpecData (A B : ℕ) (C : CapComplex)
    (PR : Fin C.n → RawRat × RawRat) (kapR : Fin C.n → RawRat)
    (nbrs : Fin C.n → List (Fin C.n)) (leftF : Fin C.n → Fin C.n → Fin C.faces.length)
    (fs : FanSpecData C) : Bool :=
  let allSp := fs.arc ++ fs.rest
  let chainOk := (List.range fs.arc.length).all fun k =>
    if hk : k + 1 < fs.arc.length then
      let uk := fs.arc.getD k fs.v
      let uk1 := fs.arc.getD (k + 1) fs.v
      leftF fs.v uk == leftF uk1 fs.v
    else true
  let endpointsOk := match fs.arc with
    | [] => false
    | hd :: tl =>
      let lst := (hd :: tl).getLast (List.cons_ne_nil hd tl)
      (leftF hd fs.v == fs.fB) && (leftF fs.v lst == fs.fA)
  let r1 := fs.coneRayRaw PR fs.r1Idx
  let r2 := fs.coneRayRaw PR fs.r2Idx
  let memF (f : Fin C.n × Fin C.n × Fin C.n) (w : Fin C.n) : Bool :=
    w == f.1 || w == f.2.1 || w == f.2.2
  decide (C.nRim ≤ fs.v.val ∧ fs.fB ≠ fs.fA ∧ 0 < fs.fanScale) &&
  memF C.faces[fs.fB] fs.v && memF C.faces[fs.fA] fs.v &&
  listNodup allSp &&
  (List.finRange C.n).all (fun w => allSp.contains w == (nbrs fs.v).contains w) &&
  endpointsOk && chainOk &&
  (det2Raw0 r1 r2).pos &&
  (fs.c1Lo.length == C.n) && (fs.c2Lo.length == C.n) &&
  (List.finRange C.n).all fun z =>
    if z.val < C.nRim || z == fs.v then true
    else
      let dz := sub2Raw (PR z) (PR fs.v)
      let c1Ex := RawRat.mul (kapR z) (dot2AnisoRaw A B r1 dz)
      let c2Ex := RawRat.neg (RawRat.mul (kapR z) (dot2AnisoRaw A B r2 dz))
      RawRat.leB (fs.c1Lo.getD z.val 0, fs.fanScale) c1Ex &&
      RawRat.leB (fs.c2Lo.getD z.val 0, fs.fanScale) c2Ex

/-! ## Section 4: Auto Structural + Mode A + Mode B SAT Clause Checker & LRAT Bridge -/

/-- Semantic SAT variables matching `lrat_core.py`'s `var_table`: `P`, `D`, `PA`, `FA`. -/
inductive AsymVar (C : CapComplex) (nFans : ℕ) where
  | varP (z w : Fin C.n)
  | varD (z x : Fin C.n)
  | varPA (fi : Fin nFans)
  | varFA (fi : Fin nFans) (z : Fin C.n)
  deriving DecidableEq

/-- Forest valuation of an `AsymVar`. -/
@[expose] noncomputable def evalAsymVar (C : CapComplex) {nFans : ℕ}
    (fanSpecs : Fin nFans → FanSpecData C) (par : Fin C.n → Fin C.n) : AsymVar C nFans → Bool := by
  classical
  exact fun v => match v with
    | .varP z w => decide (par z = w)
    | .varD z x => decide (FinGraph.IsAncestor C.rimVerts par x z ∧ z ≠ x)
    | .varPA fi => decide (par (fanSpecs fi).v ∈ (fanSpecs fi).arc)
    | .varFA fi z => decide (∃ u ∈ (fanSpecs fi).arc, C.nRim ≤ u.val ∧ par u = (fanSpecs fi).v ∧
        FinGraph.IsAncestor C.rimVerts par u z)

/-- Valuation `ℕ → Bool` induced by a `varOf : ℕ → Option (AsymVar C nFans)` table and forest `par`. -/
@[expose] noncomputable def valOfAsymForest (C : CapComplex) {nFans : ℕ}
    (fanSpecs : Fin nFans → FanSpecData C) (varOf : ℕ → Option (AsymVar C nFans))
    (par : Fin C.n → Fin C.n) (vid : ℕ) : Bool :=
  match varOf vid with
  | some v => evalAsymVar C fanSpecs par v
  | none => false

/-- Sum of integer lower bounds over all interior vertices `z ≠ pivot` with `ins ⊆ S` and `outs ∩ S = ∅`. -/
@[expose] def minSetScoreInt (n nRim : ℕ) (pivot : Fin n) (ws : List ℤ)
    (ins outs : List (Fin n)) : ℤ :=
  ((List.finRange n).map fun z =>
    if z.val < nRim || z == pivot then 0
    else if ins.contains z then ws.getD z.val 0
    else if outs.contains z then 0
    else min 0 (ws.getD z.val 0)).sum

/-- Extract `(ins, outs)` from tail literals `[¬D(z, x), ..., +D(u, x), ...]`. -/
@[expose] def parseEdgeTail {C : CapComplex} {nFans : ℕ}
    (varOf : ℕ → Option (AsymVar C nFans)) (x : Fin C.n) :
    List ℕ → Option (List (Fin C.n) × List (Fin C.n))
  | [] => some ([], [])
  | l :: rest =>
    match parseEdgeTail varOf x rest with
    | none => none
    | some (ins, outs) =>
      match varOf (l / 2) with
      | some (.varD z x') =>
        if x' == x then
          if Nat.beq (l % 2) 0 then some (ins, z :: outs)
          else some (z :: ins, outs)
        else none
      | _ => none

/-- Extract `(ins, outs)` from tail literals `[¬FA(fi, z), ..., +FA(fi, u), ...]`. -/
@[expose] def parseFanTail {C : CapComplex} {nFans : ℕ}
    (varOf : ℕ → Option (AsymVar C nFans)) (fi : Fin nFans) :
    List ℕ → Option (List (Fin C.n) × List (Fin C.n))
  | [] => some ([], [])
  | l :: rest =>
    match parseFanTail varOf fi rest with
    | none => none
    | some (ins, outs) =>
      match varOf (l / 2) with
      | some (.varFA fi' z) =>
        if fi' == fi then
          if Nat.beq (l % 2) 0 then some (ins, z :: outs)
          else some (z :: ins, outs)
        else none
      | _ => none

/-- Structural 2-lit / 3-lit checker for a clause starting with `¬P(z, w)`. -/
@[expose] def checkStructRest (C : CapComplex) {nFans : ℕ}
    (fanSpecs : Fin nFans → FanSpecData C)
    (varOf : ℕ → Option (AsymVar C nFans))
    (z w : Fin C.n) (rest : List ℕ) : Bool :=
  match rest.map (fun l => (Nat.beq (l % 2) 0, varOf (l / 2))) with
  | [(false, some (.varP z' w'))] => z == z' && w != w'
  | [(false, some (.varD z' x))] =>
    (z == z' && decide (w.val < C.nRim) && decide (C.nRim ≤ x.val)) ||
    (decide (C.nRim ≤ z.val) && z' == w && x == z)
  | [(true, some (.varD z' w'))] =>
    decide (C.nRim ≤ z.val) && z == z' && w == w' && z != w
  | [(false, some (.varD z' x)), (true, some (.varD w' x'))] =>
    decide (C.nRim ≤ z.val) && z == z' && w == w' && x == x' && x != w
  | [(true, some (.varD z' x)), (false, some (.varD w' x'))] =>
    decide (C.nRim ≤ z.val) && z == z' && w == w' && x == x' && x != z
  | [(true, some (.varPA fi))] =>
    z == (fanSpecs fi).v && (fanSpecs fi).arc.contains w
  | [(false, some (.varPA fi))] =>
    z == (fanSpecs fi).v && !(fanSpecs fi).arc.contains w
  | [(true, some (.varFA fi z'))] =>
    decide (C.nRim ≤ z.val) && z == z' && w == (fanSpecs fi).v && (fanSpecs fi).arc.contains z
  | [(false, some (.varFA fi z'))] =>
    (z == z' && decide (w.val < C.nRim)) ||
    (decide (C.nRim ≤ z.val) && z == z' && w == (fanSpecs fi).v && !(fanSpecs fi).arc.contains z)
  | [(false, some (.varFA fi z')), (true, some (.varFA fi' w'))] =>
    decide (C.nRim ≤ z.val) && z == z' && w == w' && fi == fi' && w != (fanSpecs fi).v
  | [(true, some (.varFA fi z')), (false, some (.varFA fi' w'))] =>
    decide (C.nRim ≤ z.val) && z == z' && w == w' && fi == fi' && w != (fanSpecs fi).v
  | _ => false

/-- Automatic pure-kernel checker for ANY single original clause `lits` (recognizes all 14
structural clause rules + Mode A edge clauses + Mode B fan clauses directly from `lits`!). -/
@[expose] def checkOrigClauseAuto (C : CapComplex) {nFans : ℕ}
    (nbrs : Fin C.n → List (Fin C.n))
    (fanSpecs : Fin nFans → FanSpecData C)
    (varOf : ℕ → Option (AsymVar C nFans))
    (edgeWLo : Fin C.n → Fin C.n → Option (List ℤ))
    (lits : List ℕ) : Bool :=
  let dec (l : ℕ) : Bool × Option (AsymVar C nFans) := (Nat.beq (l % 2) 0, varOf (l / 2))
  match lits with
  | [] => false
  | l0 :: rest =>
    match dec l0 with
    | (true, some (.varP z _)) =>
      -- `struct_P_alo`: all neighbors `w ∈ nbrs z` appear positively as `+P(z, w)`.
      decide (C.nRim ≤ z.val) &&
      (nbrs z).all fun w => lits.any fun l =>
        Nat.beq (l % 2) 0 &&
          match varOf (l / 2) with
          | some (.varP z' w') => z == z' && w == w'
          | _ => false
    | (true, some (.varPA fi)) =>
      -- `ovl_fan`: `+PA(fi) ∨ ⋁_{z ∈ ins} ¬FA(fi, z) ∨ ⋁_{u ∈ outs} +FA(fi, u)`
      match parseFanTail varOf fi rest with
      | none => false
      | some (ins, outs) =>
        let fs := fanSpecs fi
        let disjoint := !(ins.any fun z => outs.contains z)
        !disjoint ||
        (decide (0 < minSetScoreInt C.n C.nRim fs.v fs.c1Lo ins outs) &&
         decide (0 < minSetScoreInt C.n C.nRim fs.v fs.c2Lo ins outs))
    | (false, some (.varP z w)) =>
      -- Try structural 2-lit / 3-lit rules first, then Mode A `ovl_edge`!
      if checkStructRest C fanSpecs varOf z w rest then true
      else
        -- Try Mode A `ovl_edge`: `¬P(z, w) ∨ ⋁_{u ∈ ins} ¬D(u, z) ∨ ⋁_{u ∈ outs} +D(u, z)`
        if decide (C.nRim ≤ z.val) then
          match edgeWLo z w, parseEdgeTail varOf z rest with
          | some ws, some (ins, outs) =>
            let disjoint := !(ins.any fun u => outs.contains u)
            !disjoint || decide (0 < minSetScoreInt C.n C.nRim z ws ins outs)
          | _, _ => false
        else false
    | _ => false

/-- Check all packed clauses `start, start + 1, ..., start + count - 1` in `clauseDB`! -/
@[expose] noncomputable def checkOrigRange (C : CapComplex) {nFans : ℕ}
    (nbrs : Fin C.n → List (Fin C.n))
    (fanSpecs : Fin nFans → FanSpecData C)
    (varOf : ℕ → Option (AsymVar C nFans))
    (edgeWLo : Fin C.n → Fin C.n → Option (List ℤ))
    (clauseDB : ℕ → ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | start, count + 1 =>
    checkOrigClauseAuto C nbrs fanSpecs varOf edgeWLo (clauseOf clauseDB start) &&
      checkOrigRange C nbrs fanSpecs varOf edgeWLo clauseDB (start + 1) count

/-! ### Forest Ancestor & Soundness Proofs -/

private lemma isAncestor_not_rim_of_int {C : CapComplex} {par : Fin C.n → Fin C.n}
    {x z : Fin C.n} (hx : C.nRim ≤ x.val) (hanc : FinGraph.IsAncestor C.rimVerts par x z) :
    C.nRim ≤ z.val := by
  cases hanc using Relation.ReflTransGen.head_induction_on with
  | refl => exact hx
  | head hstep _ _ =>
    have hnot := hstep.1; rw [C.mem_rimVerts] at hnot; omega

private lemma isAncestor_step_par {C : CapComplex} {par : Fin C.n → Fin C.n}
    {x z : Fin C.n} (hz : C.nRim ≤ z.val) (hanc : FinGraph.IsAncestor C.rimVerts par x (par z)) :
    FinGraph.IsAncestor C.rimVerts par x z :=
  Relation.ReflTransGen.head ⟨by rw [C.mem_rimVerts]; omega, rfl⟩ hanc

private lemma isAncestor_of_ne_par {C : CapComplex} {par : Fin C.n → Fin C.n}
    {x z : Fin C.n} (hanc : FinGraph.IsAncestor C.rimVerts par x z) (hne : z ≠ x) :
    FinGraph.IsAncestor C.rimVerts par x (par z) := by
  cases hanc using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hne
  | head hstep hrest _ => rwa [hstep.2] at hrest

private lemma isAncestor_not_cycle {C : CapComplex} {par : Fin C.n → Fin C.n}
    (hrim : C.IsRimForest par) {z : Fin C.n} (hz : C.nRim ≤ z.val) :
    ¬ FinGraph.IsAncestor C.rimVerts par z (par z) := by
  intro hanc
  -- Identical to `par_not_mem_subtree` via `FinGraph.forestDepth`!
  have h1 := isAncestor_depth_le hrim hanc
  have h2 := forestDepth_par hrim hz
  omega

private lemma isAncestor_unique_child {C : CapComplex} {par : Fin C.n → Fin C.n}
    (hrim : C.IsRimForest par) {v u1 u2 z : Fin C.n}
    (hu1 : C.nRim ≤ u1.val) (hu2 : C.nRim ≤ u2.val)
    (hp1 : par u1 = v) (hp2 : par u2 = v)
    (h1 : FinGraph.IsAncestor C.rimVerts par u1 z)
    (h2 : FinGraph.IsAncestor C.rimVerts par u2 z) : u1 = u2 := by
  -- Ancestor chains are linear: `u = par^[d] z` for `d = depth z - depth u`!
  have hiter : ∀ a b, FinGraph.IsAncestor C.rimVerts par a b →
      par^[forestDepth C par hrim b - forestDepth C par hrim a] b = a := by
    intro a b hab
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => simp
    | @head c d hstep hrest ih =>
      have hc : C.nRim ≤ c.val := by
        have hnot := hstep.1; rw [C.mem_rimVerts] at hnot; omega
      have hdc := forestDepth_par hrim hc
      have hle := isAncestor_depth_le hrim hrest
      rw [hstep.2] at hle ih
      have hsub : forestDepth C par hrim c - forestDepth C par hrim a =
          (forestDepth C par hrim (par c) - forestDepth C par hrim a) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply, ih]
  have hd1 := forestDepth_par hrim hu1
  have hd2 := forestDepth_par hrim hu2
  rw [hp1] at hd1; rw [hp2] at hd2
  have heq_d : forestDepth C par hrim u1 = forestDepth C par hrim u2 := by omega
  rw [← hiter u1 z h1, ← hiter u2 z h2, heq_d]

private lemma minSetScoreInt_le_sum {n nRim : ℕ} (pivot : Fin n)
    (S : Finset (Fin n)) (ws : List ℤ) (ins outs : List (Fin n))
    (S_int : ∀ z ∈ S, nRim ≤ z.val ∧ z ≠ pivot)
    (hins : ∀ z ∈ ins, z ∈ S)
    (houts : ∀ u ∈ outs, u ∉ S)
    (hdisj : ¬ ∃ z ∈ ins, z ∈ outs)
    (f : Fin n → ℝ) (scale : ℕ) (hscale : 0 < scale)
    (hlo : ∀ z : Fin n, nRim ≤ z.val → z ≠ pivot → ((ws.getD z.val 0 : ℝ) / (scale : ℝ)) ≤ f z) :
    ((minSetScoreInt n nRim pivot ws ins outs : ℝ) / (scale : ℝ)) ≤ ∑ z ∈ S, f z := by
  have hsc : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hscale
  unfold minSetScoreInt
  rw [← List.sum_toFinset _ (List.nodup_finRange n)]
  have hfin : (List.finRange n).toFinset = Finset.univ := by ext z; simp
  rw [hfin]
  let gZ : Fin n → ℤ := fun z =>
    if z.val < nRim || z == pivot then 0
    else if ins.contains z then ws.getD z.val 0
    else if outs.contains z then 0
    else min 0 (ws.getD z.val 0)
  change ((∑ z : Fin n, gZ z : ℤ) : ℝ) / (scale : ℝ) ≤ ∑ z ∈ S, f z
  rw [Int.cast_sum, Finset.sum_div]
  have hS_eq : ∑ z ∈ S, f z = ∑ z : Fin n, if z ∈ S then f z else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hS_eq]
  refine Finset.sum_le_sum fun z _ => ?_
  dsimp only [gZ]
  by_cases hskip : z.val < nRim ∨ z = pivot
  · have hcond : (z.val < nRim || z == pivot) = true := by
      rcases hskip with h | rfl
      · simp [h]
      · simp
    have hznot : z ∉ S := fun hzS => by
      have ⟨h1, h2⟩ := S_int z hzS
      rcases hskip with h | h <;> omega
    simp [hcond, hznot]
  · push Not at hskip
    have hge : nRim ≤ z.val := hskip.1
    have hcond : (z.val < nRim || z == pivot) = false := by
      simp [Nat.not_lt.mpr hge, hskip.2]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    by_cases hzi : ins.contains z = true
    · have hzS : z ∈ S := hins z (List.contains_iff_mem.mp hzi)
      simp only [hzi, ↓reduceIte, hzS]
      exact hlo z hge hskip.2
    · simp only [hzi, Bool.false_eq_true, ↓reduceIte]
      by_cases hzo : outs.contains z = true
      · have hznot : z ∉ S := houts z (List.contains_iff_mem.mp hzo)
        simp only [hzo, ↓reduceIte, hznot, Int.cast_zero, zero_div, le_refl]
      · simp only [hzo, Bool.false_eq_true, ↓reduceIte]
        split_ifs with hzS
        · have hle : ((min 0 (ws.getD z.val 0) : ℤ) : ℝ) / (scale : ℝ) ≤ (ws.getD z.val 0 : ℝ) / (scale : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast min_le_right _ _) hsc.le
          exact le_trans hle (hlo z hge hskip.2)
        · exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast min_le_left _ _) hsc.le

/-- Build a `VertexFanSpec ac` from a verified `FanSpecData C`. -/
private noncomputable def buildVertexFanSpec {A B : ℕ} {hA : 0 < A} {hB : 0 < B}
    {C : CapComplex} {PR : Fin C.n → RawRat × RawRat} {ZR : Fin C.n → RawRat}
    {hden hdist hpos hfdist hshared hopp}
    {kapR : Fin C.n → RawRat}
    {nbrs : Fin C.n → List (Fin C.n)} {leftF : Fin C.n → Fin C.n → Fin C.faces.length}
    (hnbrs : checkNbrs C nbrs = true) (hleftF : checkLeftF C nbrs leftF = true)
    (fs : FanSpecData C)
    (hfs : checkFanSpecData A B C PR kapR nbrs leftF fs = true) :
    (ofAnisoRatCap A B hA hB C PR ZR hden hdist hpos hfdist hshared hopp).VertexFanSpec := by
  let ac := ofAnisoRatCap A B hA hB C PR ZR hden hdist hpos hfdist hshared hopp
  unfold checkFanSpecData at hfs
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hfs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, hne, _⟩, hmemB⟩, hmemA⟩, hnd_all⟩, hall_eq⟩, hend⟩, hch⟩, _⟩, _⟩, _⟩, _⟩ := hfs
  have harc_ne : fs.arc ≠ [] := by
    intro hemp; rw [hemp] at hend; cases hend
  have hmem_face : ∀ {f : Fin C.n × Fin C.n × Fin C.n} {w : Fin C.n},
      (w == f.1 || w == f.2.1 || w == f.2.2) = true → memFace w f := by
    intro f w h; simp only [Bool.or_eq_true, beq_iff_eq] at h; unfold memFace; tauto
  have hall_mem : ∀ w : Fin C.n, w ∈ fs.arc ++ fs.rest ↔ w ∈ ac.nbrsFinset fs.v := by
    intro w
    have heq := hall_eq w (List.mem_finRange w)
    rw [← List.contains_iff_mem, heq, List.contains_iff_mem]
    exact (nbrs_mem_iff (ac := ac) hnbrs fs.v).2 w
  have harc_adj : ∀ u ∈ fs.arc, primalAdj C.intEdges fs.v u := fun u hu =>
    (ac.mem_nbrsFinset fs.v u).mp ((hall_mem u).mp (List.mem_append_left _ hu))
  have hstart : ac.leftFace (fs.arc.head harc_ne) fs.v = fs.fB := by
    match ha : fs.arc, harc_ne with
    | hd :: tl, _ =>
      rw [ha] at hend
      simp only [Bool.and_eq_true, beq_iff_eq] at hend
      have hadj : primalAdj C.intEdges hd fs.v :=
        ac.primalAdj_symm (harc_adj hd (ha ▸ List.mem_cons_self ..))
      show ac.leftFace hd fs.v = fs.fB
      rw [← leftF_eq (ac := ac) hnbrs hleftF hadj]
      exact hend.1
  have hend_pf : ac.leftFace fs.v (fs.arc.getLast harc_ne) = fs.fA := by
    match ha : fs.arc, harc_ne with
    | hd :: tl, _ =>
      rw [ha] at hend
      simp only [Bool.and_eq_true, beq_iff_eq] at hend
      have hlast_mem : (hd :: tl).getLast (List.cons_ne_nil hd tl) ∈ fs.arc := by
        rw [ha]; exact List.getLast_mem _
      have hadj : primalAdj C.intEdges fs.v ((hd :: tl).getLast (List.cons_ne_nil hd tl)) :=
        harc_adj _ hlast_mem
      show ac.leftFace fs.v ((hd :: tl).getLast (List.cons_ne_nil hd tl)) = fs.fA
      rw [← leftF_eq (ac := ac) hnbrs hleftF hadj]
      exact hend.2
  have hchain_pf : ∀ (k : ℕ) (hk : k + 1 < fs.arc.length),
      ac.leftFace fs.v fs.arc[k] = ac.leftFace fs.arc[k + 1] fs.v := by
    intro k hk
    have hck := hch k (List.mem_range.mpr (by omega))
    simp only [hk, ↓reduceDIte, beq_iff_eq] at hck
    have hk_eq : fs.arc.getD k fs.v = fs.arc[k]'(by omega) := list_getD_eq_getElem _ _ (by omega)
    have hk1_eq : fs.arc.getD (k + 1) fs.v = fs.arc[k + 1]'hk := list_getD_eq_getElem _ _ hk
    rw [hk_eq, hk1_eq] at hck
    have hadj1 : primalAdj C.intEdges fs.v (fs.arc[k]'(by omega)) := harc_adj _ (List.getElem_mem _)
    have hadj2 : primalAdj C.intEdges (fs.arc[k + 1]'hk) fs.v := ac.primalAdj_symm (harc_adj _ (List.getElem_mem _))
    rw [← leftF_eq (ac := ac) hnbrs hleftF hadj1, ← leftF_eq (ac := ac) hnbrs hleftF hadj2]
    exact hck
  have hnd_pf : (fs.arc ++ fs.rest).Nodup := nodup_of_listNodup hnd_all
  exact
    { v := fs.v
      hv := hv
      fB := fs.fB
      fA := fs.fA
      hf_ne := hne
      hfB := hmem_face hmemB
      hfA := hmem_face hmemA
      arc := fs.arc
      rest := fs.rest
      harc_ne := harc_ne
      hall_nodup := hnd_pf
      hall_mem := hall_mem
      harc_start := hstart
      harc_end := hend_pf
      harc_chain := hchain_pf }

/-- Soundness of `checkOrigClauseAuto`: any forest `par` with NO Mode A and NO Mode B witness
satisfies every clause passing `checkOrigClauseAuto`! -/
theorem checkOrigClauseAuto_sound {A B edgeScale nFans : ℕ} {hA : 0 < A} {hB : 0 < B}
    {C : CapComplex} {PR : Fin C.n → RawRat × RawRat} {ZR : Fin C.n → RawRat}
    {hden hdist hpos hfdist hshared hopp}
    (gradR : Fin C.faces.length → RawRat × RawRat)
    (nbrs : Fin C.n → List (Fin C.n))
    (leftF : Fin C.n → Fin C.n → Fin C.faces.length)
    (kapR : Fin C.n → RawRat) (kapDen : Fin C.n → ℕ)
    (fanSpecs : Fin nFans → FanSpecData C)
    (varOf : ℕ → Option (AsymVar C nFans))
    (edgeWLo : Fin C.n → Fin C.n → Option (List ℤ))
    (hgrad : checkGradsRaw C PR ZR gradR = true)
    (hnbrs : checkNbrs C nbrs = true) (hleftF : checkLeftF C nbrs leftF = true)
    (hkap : checkKappasRaw C gradR nbrs leftF kapR kapDen = true)
    (hscale_pos : 0 < edgeScale)
    (hedgeW : ∀ (x y : Fin C.n) (ws : List ℤ), edgeWLo x y = some ws →
      ws.length = C.n ∧ ∀ z : Fin C.n, C.nRim ≤ z.val → z ≠ x →
        RawRat.leB (ws.getD z.val 0, edgeScale)
          (RawRat.mul (kapR z) (dot2AnisoRaw A B (sub2Raw (PR z) (PR x)) (sub2Raw (PR y) (PR x)))) = true)
    (hfanSpecs : ∀ fi : Fin nFans, checkFanSpecData A B C PR kapR nbrs leftF (fanSpecs fi) = true)
    {par : Fin C.n → Fin C.n} (hrim : C.IsRimForest par)
    (hnoA : ¬ ∃ x : Fin C.n, C.nRim ≤ x.val ∧
      0 < (ofAnisoRatCap A B hA hB C PR ZR hden hdist hpos hfdist hshared hopp).edgeScoreLin par x)
    (hnoB : ¬ ∃ spec : (ofAnisoRatCap A B hA hB C PR ZR hden hdist hpos hfdist hshared hopp).VertexFanSpec,
      spec.HasOverlapCone par)
    (lits : List ℕ)
    (hchk : checkOrigClauseAuto C nbrs fanSpecs varOf edgeWLo lits = true) :
    ClauseTrue (valOfAsymForest C fanSpecs varOf par) lits := by
  classical
  let ac := ofAnisoRatCap A B hA hB C PR ZR hden hdist hpos hfdist hshared hopp
  set ν := valOfAsymForest C fanSpecs varOf par
  have hden' : ∀ v : Fin C.n, 0 < (PR v).1.2 ∧ 0 < (PR v).2.2 ∧ 0 < (ZR v).2 := fun v =>
    of_decide_eq_true (List.all_eq_true.mp hden v (List.mem_finRange v))
  have hlit_pos : ∀ {l : ℕ} {v : AsymVar C nFans},
      Nat.beq (l % 2) 0 = true → varOf (l / 2) = some v →
      (LitTrue ν l ↔ evalAsymVar C fanSpecs par v = true) := by
    intro l v hmod hvar
    unfold LitTrue ν valOfAsymForest
    rw [hvar, Nat.beq_eq.mp hmod]; simp
  have hlit_neg : ∀ {l : ℕ} {v : AsymVar C nFans},
      Nat.beq (l % 2) 0 = false → varOf (l / 2) = some v →
      (LitTrue ν l ↔ evalAsymVar C fanSpecs par v = false) := by
    intro l v hmod hvar
    unfold LitTrue ν valOfAsymForest
    have hne : l % 2 ≠ 0 := fun h => by rw [h] at hmod; cases hmod
    rw [hvar, decide_eq_false hne]
  have hevalP : ∀ z w, evalAsymVar C fanSpecs par (.varP z w) = true ↔ par z = w := by
    intro z w; simp [evalAsymVar]
  have hevalD : ∀ z x, evalAsymVar C fanSpecs par (.varD z x) = true ↔
      (FinGraph.IsAncestor C.rimVerts par x z ∧ z ≠ x) := by
    intro z x; simp [evalAsymVar]
  have hevalPA : ∀ fi, evalAsymVar C fanSpecs par (.varPA fi) = true ↔
      par (fanSpecs fi).v ∈ (fanSpecs fi).arc := by
    intro fi; simp [evalAsymVar]
  have hevalFA : ∀ fi z, evalAsymVar C fanSpecs par (.varFA fi z) = true ↔
      ∃ u ∈ (fanSpecs fi).arc, C.nRim ≤ u.val ∧ par u = (fanSpecs fi).v ∧
        FinGraph.IsAncestor C.rimVerts par u z := by
    intro fi z; simp [evalAsymVar]
  -- Unfold `checkOrigClauseAuto`!
  unfold checkOrigClauseAuto at hchk
  cases lits with
  | nil => cases hchk
  | cons l0 rest =>
    dsimp only at hchk
    cases hm0 : Nat.beq (l0 % 2) 0 <;> cases hv0 : varOf (l0 / 2)
    · rw [hm0, hv0] at hchk; cases hchk
    · rename_i v0
      rw [hm0, hv0] at hchk
      cases v0 with
      | varD _ _ => cases hchk
      | varPA _ => cases hchk
      | varFA _ _ => cases hchk
      | varP z w =>
        -- `l0` is `¬P(z, w)`. If `par z ≠ w`, `l0` is ALREADY true!
        by_cases hpzw : par z = w
        · -- So `l0` is false; dispatch between `isStruct` and `ovl_edge`!
          dsimp only at hchk
          -- Check if `isStruct` fired or `ovl_edge` fired.
          by_cases hst : checkStructRest C fanSpecs varOf z w rest = true
          · -- Structural 2-lit or 3-lit clause!
            unfold checkStructRest at hst
            cases rest with
            | nil => simp at hst
            | cons l1 rest1 =>
              cases rest1 with
              | nil =>
                simp only [List.map_cons, List.map_nil] at hst
                cases hm1 : Nat.beq (l1 % 2) 0 <;> cases hv1 : varOf (l1 / 2)
                · rw [hm1, hv1] at hst; cases hst
                · rename_i v1; rw [hm1, hv1] at hst
                  cases v1 with
                  | varP z' w' =>
                    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hst
                    rcases hst with ⟨rfl, hne⟩
                    refine ⟨l1, by simp, (hlit_neg hm1 hv1).mpr ?_⟩
                    simp [evalAsymVar, hpzw, hne]
                  | varD z' x =>
                    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hst
                    refine ⟨l1, by simp, (hlit_neg hm1 hv1).mpr ?_⟩
                    simp only [evalAsymVar, decide_eq_false_iff_not, not_and]
                    rcases hst with ⟨⟨rfl, hw_rim⟩, hx_int⟩ | ⟨⟨hz_int, rfl⟩, rfl⟩
                    · intro hanc hne
                      have hpar_anc := isAncestor_of_ne_par hanc hne
                      rw [hpzw] at hpar_anc
                      have := isAncestor_not_rim_of_int hx_int hpar_anc
                      omega
                    · intro hanc _
                      rw [← hpzw] at hanc
                      exact isAncestor_not_cycle hrim hz_int hanc
                  | varPA fi =>
                    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hst
                    rcases hst with ⟨rfl, hnot⟩
                    refine ⟨l1, by simp, (hlit_neg hm1 hv1).mpr ?_⟩
                    simp only [evalAsymVar, decide_eq_false_iff_not, hpzw]
                    intro hmem; have := List.contains_iff_mem.mpr hmem; rw [hnot] at this; cases this
                  | varFA fi z' =>
                    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                      Bool.not_eq_true'] at hst
                    refine ⟨l1, by simp, (hlit_neg hm1 hv1).mpr ?_⟩
                    simp only [evalAsymVar, decide_eq_false_iff_not]
                    rintro ⟨u, hu_arc, hu_int, hpu, hanc⟩
                    rcases hst with ⟨rfl, hw_rim⟩ | ⟨⟨⟨hz_int, rfl⟩, hw_v⟩, hnot_arc⟩
                    · by_cases hzu : z = u
                      · subst hzu
                        have h1 := hpu.symm.trans hpzw
                        -- wait: `u` has `par u = v = w < nRim` — need `C.nRim ≤ v` from `hfanSpecs fi`!
                        have hv_int : C.nRim ≤ (fanSpecs fi).v.val := by
                          have h := hfanSpecs fi; unfold checkFanSpecData at h
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
                          exact h.1.1.1.1.1.1.1.1.1.1.1
                        omega
                      · have hpz := isAncestor_of_ne_par hanc hzu
                        rw [hpzw] at hpz
                        have := isAncestor_not_rim_of_int hu_int hpz
                        omega
                    · by_cases hzu : z = u
                      · subst hzu
                        have := List.contains_iff_mem.mpr hu_arc
                        rw [hnot_arc] at this; cases this
                      · have hpz := isAncestor_of_ne_par hanc hzu
                        rw [hpzw, hw_v, ← hpu] at hpz
                        exact isAncestor_not_cycle hrim hu_int hpz
                · rw [hm1, hv1] at hst; cases hst
                · rename_i v1; rw [hm1, hv1] at hst
                  cases v1 with
                  | varP _ _ => cases hst
                  | varD z' w' =>
                    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hst
                    rcases hst with ⟨⟨⟨hz_int, rfl⟩, rfl⟩, hne⟩
                    refine ⟨l1, by simp, (hlit_pos hm1 hv1).mpr ?_⟩
                    rw [hevalD]; exact ⟨isAncestor_step_par hz_int (hpzw ▸ Relation.ReflTransGen.refl), hne⟩
                  | varPA fi =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at hst
                    rcases hst with ⟨rfl, hin⟩
                    refine ⟨l1, by simp, (hlit_pos hm1 hv1).mpr ?_⟩
                    rw [hevalPA, hpzw]; exact List.contains_iff_mem.mp hin
                  | varFA fi z' =>
                    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
                    rcases hst with ⟨⟨⟨hz_int, rfl⟩, rfl⟩, hin⟩
                    refine ⟨l1, by simp, (hlit_pos hm1 hv1).mpr ?_⟩
                    rw [hevalFA]
                    exact ⟨z, List.contains_iff_mem.mp hin, hz_int, hpzw, Relation.ReflTransGen.refl⟩
              | cons l2 rest2 =>
                cases rest2 with
                | cons _ _ => simp at hst
                | nil =>
                  simp only [List.map_cons, List.map_nil] at hst
                  cases hm1 : Nat.beq (l1 % 2) 0 <;> cases hm2 : Nat.beq (l2 % 2) 0
                  · rw [hm1, hm2] at hst
                    cases hv1 : varOf (l1 / 2) with
                    | none => simp [hv1] at hst
                    | some v1 =>
                      cases hv2 : varOf (l2 / 2) with
                      | none => simp [hv1, hv2] at hst
                      | some v2 => simp [hv1, hv2] at hst
                  · cases hv1 : varOf (l1 / 2) with
                    | none => simp [hm1, hm2, hv1] at hst
                    | some v1 =>
                      cases hv2 : varOf (l2 / 2) with
                      | none => simp [hm1, hm2, hv1, hv2] at hst
                      | some v2 =>
                        rw [hm1, hm2, hv1, hv2] at hst
                        cases v1 <;> cases v2 <;> try (dsimp only at hst; cases hst)
                        · -- `dUp`: `[¬P(z,w), ¬D(z,x), +D(w,x)]`
                          rename_i z' x w' x'
                          dsimp only at hst
                          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hst
                          rcases hst with ⟨⟨⟨⟨hz_int, rfl⟩, rfl⟩, rfl⟩, hne⟩
                          by_cases h1 : FinGraph.IsAncestor C.rimVerts par x z ∧ z ≠ x
                          · refine ⟨l2, by simp, (hlit_pos hm2 hv2).mpr ?_⟩
                            rw [hevalD]
                            have hwx := isAncestor_of_ne_par h1.1 h1.2
                            rw [hpzw] at hwx
                            exact ⟨hwx, hne.symm⟩
                          · refine ⟨l1, by simp, (hlit_neg hm1 hv1).mpr ?_⟩
                            simp [evalAsymVar, h1]
                        · -- `faUp`: `[¬P(z,w), ¬FA(fi,z), +FA(fi,w)]`
                          rename_i fi z' fi' w'
                          dsimp only at hst
                          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hst
                          rcases hst with ⟨⟨⟨⟨hz_int, rfl⟩, rfl⟩, rfl⟩, hw_nev⟩
                          by_cases h1 : ∃ u ∈ (fanSpecs fi).arc, C.nRim ≤ u.val ∧ par u = (fanSpecs fi).v ∧
                              FinGraph.IsAncestor C.rimVerts par u z
                          · obtain ⟨u, hu_arc, hu_int, hpu, hanc⟩ := h1
                            have hzu : z ≠ u := fun heq => by subst heq; exact hw_nev (hpzw.symm.trans hpu)
                            refine ⟨l2, by simp, (hlit_pos hm2 hv2).mpr ?_⟩
                            rw [hevalFA]
                            have hwu := isAncestor_of_ne_par hanc hzu
                            rw [hpzw] at hwu
                            exact ⟨u, hu_arc, hu_int, hpu, hwu⟩
                          · refine ⟨l1, by simp, (hlit_neg hm1 hv1).mpr ?_⟩
                            simp [evalAsymVar, h1]
                  · cases hv1 : varOf (l1 / 2) with
                    | none => simp [hm1, hm2, hv1] at hst
                    | some v1 =>
                      cases hv2 : varOf (l2 / 2) with
                      | none => simp [hm1, hm2, hv1, hv2] at hst
                      | some v2 =>
                        rw [hm1, hm2, hv1, hv2] at hst
                        cases v1 <;> cases v2 <;> try (dsimp only at hst; cases hst)
                        · -- `dDn`: `[¬P(z,w), +D(z,x), ¬D(w,x)]`
                          rename_i z' x w' x'
                          dsimp only at hst
                          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hst
                          rcases hst with ⟨⟨⟨⟨hz_int, rfl⟩, rfl⟩, rfl⟩, hne⟩
                          by_cases h2 : FinGraph.IsAncestor C.rimVerts par x w ∧ w ≠ x
                          · refine ⟨l1, by simp, (hlit_pos hm1 hv1).mpr ?_⟩
                            rw [hevalD]
                            exact ⟨isAncestor_step_par hz_int (hpzw.symm ▸ h2.1), hne.symm⟩
                          · refine ⟨l2, by simp, (hlit_neg hm2 hv2).mpr ?_⟩
                            simp [evalAsymVar, h2]
                        · -- `faDn`: `[¬P(z,w), +FA(fi,z), ¬FA(fi,w)]`
                          rename_i fi z' fi' w'
                          dsimp only at hst
                          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hst
                          rcases hst with ⟨⟨⟨⟨hz_int, rfl⟩, rfl⟩, rfl⟩, _⟩
                          by_cases h2 : ∃ u ∈ (fanSpecs fi).arc, C.nRim ≤ u.val ∧ par u = (fanSpecs fi).v ∧
                              FinGraph.IsAncestor C.rimVerts par u w
                          · obtain ⟨u, hu_arc, hu_int, hpu, hanc⟩ := h2
                            refine ⟨l1, by simp, (hlit_pos hm1 hv1).mpr ?_⟩
                            rw [hevalFA]
                            exact ⟨u, hu_arc, hu_int, hpu, isAncestor_step_par hz_int (hpzw.symm ▸ hanc)⟩
                          · refine ⟨l2, by simp, (hlit_neg hm2 hv2).mpr ?_⟩
                            simp [evalAsymVar, h2]
                  · rw [hm1, hm2] at hst
                    cases hv1 : varOf (l1 / 2) with
                    | none => simp [hv1] at hst
                    | some v1 =>
                      cases hv2 : varOf (l2 / 2) with
                      | none => simp [hv1, hv2] at hst
                      | some v2 => simp [hv1, hv2] at hst
          · -- Mode A `ovl_edge` clause!
            have hstf : checkStructRest C fanSpecs varOf z w rest = false := Bool.eq_false_iff.mpr hst
            rw [hstf] at hchk
            simp only [Bool.false_eq_true, ↓reduceIte] at hchk
            by_cases hz_int : C.nRim ≤ z.val
            · simp only [hz_int, decide_true, ↓reduceIte] at hchk
              cases hws : edgeWLo z w with
              | none => rw [hws] at hchk; cases hchk
              | some ws =>
                cases hpt : parseEdgeTail varOf z rest with
                | none => rw [hws, hpt] at hchk; cases hchk
                | some io =>
                  rcases io with ⟨ins, outs⟩
                  rw [hws, hpt] at hchk
                  -- Helper relating `parseEdgeTail` to literals in `rest`!
                  have htail_mem : ∀ (ls : List ℕ) (is os : List (Fin C.n)),
                      parseEdgeTail varOf z ls = some (is, os) →
                      (∀ u ∈ is, ∃ l ∈ ls, Nat.beq (l % 2) 0 = false ∧ varOf (l / 2) = some (.varD u z)) ∧
                      (∀ u ∈ os, ∃ l ∈ ls, Nat.beq (l % 2) 0 = true ∧ varOf (l / 2) = some (.varD u z)) := by
                    intro ls; induction ls with
                    | nil => intro is os h; simp [parseEdgeTail] at h; rcases h with ⟨rfl, rfl⟩; simp
                    | cons a tl ih =>
                      intro is os h
                      unfold parseEdgeTail at h
                      cases htl : parseEdgeTail varOf z tl with
                      | none => rw [htl] at h; cases h
                      | some io' =>
                        rcases io' with ⟨is', os'⟩
                        rw [htl] at h
                        have ⟨ih1, ih2⟩ := ih is' os' htl
                        cases hva : varOf (a / 2) with
                        | none => rw [hva] at h; cases h
                        | some va =>
                          rw [hva] at h
                          cases va with
                          | varP _ _ => cases h
                          | varPA _ => cases h
                          | varFA _ _ => cases h
                          | varD u x' =>
                            dsimp only at h
                            split_ifs at h with hx' hmod
                            · have hx_eq : x' = z := beq_iff_eq.mp hx'; subst hx_eq
                              have hpair := Option.some.inj h
                              rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
                              refine ⟨fun y hy => ?_, fun y hy => ?_⟩
                              · obtain ⟨l, hl, h1, h2⟩ := ih1 y hy
                                exact ⟨l, List.mem_cons_of_mem _ hl, h1, h2⟩
                              · rcases List.mem_cons.mp hy with rfl | hy'
                                · exact ⟨a, List.mem_cons_self .., hmod, hva⟩
                                · obtain ⟨l, hl, h1, h2⟩ := ih2 y hy'
                                  exact ⟨l, List.mem_cons_of_mem _ hl, h1, h2⟩
                            · have hx_eq : x' = z := beq_iff_eq.mp hx'; subst hx_eq
                              have hpair := Option.some.inj h
                              rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
                              have hmodf : Nat.beq (a % 2) 0 = false := Bool.eq_false_iff.mpr hmod
                              refine ⟨fun y hy => ?_, fun y hy => ?_⟩
                              · rcases List.mem_cons.mp hy with rfl | hy'
                                · exact ⟨a, List.mem_cons_self .., hmodf, hva⟩
                                · obtain ⟨l, hl, h1, h2⟩ := ih1 y hy'
                                  exact ⟨l, List.mem_cons_of_mem _ hl, h1, h2⟩
                              · obtain ⟨l, hl, h1, h2⟩ := ih2 y hy
                                exact ⟨l, List.mem_cons_of_mem _ hl, h1, h2⟩
                  obtain ⟨hins_l, houts_l⟩ := htail_mem rest ins outs hpt
                  by_contra hfalse
                  have hnot_rest : ∀ l ∈ rest, ¬ LitTrue ν l := fun l hl ht =>
                    hfalse ⟨l, List.mem_cons_of_mem _ hl, ht⟩
                  have hins_in : ∀ u ∈ ins, u ∈ (ac.subtree par z).erase z := by
                    intro u hu
                    obtain ⟨l, hl, hmf, hv⟩ := hins_l u hu
                    have hnt := hnot_rest l hl
                    rw [hlit_neg hmf hv, Bool.not_eq_false, hevalD] at hnt
                    exact Finset.mem_erase.mpr ⟨hnt.2, (ac.mem_subtree_iff par z u).mpr hnt.1⟩
                  have houts_out : ∀ u ∈ outs, u ∉ (ac.subtree par z).erase z := by
                    intro u hu hmem
                    obtain ⟨l, hl, hmt, hv⟩ := houts_l u hu
                    apply hnot_rest l hl
                    rw [hlit_pos hmt hv, hevalD]
                    have ⟨hne, hsub⟩ := Finset.mem_erase.mp hmem
                    exact ⟨(ac.mem_subtree_iff par z u).mp hsub, hne⟩
                  have hdisj : ¬ ∃ u ∈ ins, u ∈ outs := by
                    rintro ⟨u, hi, ho⟩; exact houts_out u ho (hins_in u hi)
                  have hdisj_b : (ins.any fun u => outs.contains u) = false := by
                    cases hc : ins.any (fun u => outs.contains u)
                    · rfl
                    · rw [List.any_eq_true] at hc
                      obtain ⟨u, hu, ho⟩ := hc
                      exact absurd ⟨u, hu, List.contains_iff_mem.mp ho⟩ hdisj
                  simp only [hdisj_b, Bool.not_false, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hchk
                  -- Derive `0 < ac.edgeScoreLin par z`, contradicting `hnoA`!
                  apply hnoA
                  refine ⟨z, hz_int, ?_⟩
                  rw [ac.edgeScoreLin_eq_erase_self par z, hpzw]
                  have hsAB : 0 < Real.sqrt A * Real.sqrt B :=
                    mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hA)) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hB))
                  have hterm_eq : ∀ u ∈ (ac.subtree par z).erase z,
                      ac.kappa u * inner ℝ (ac.P u - ac.P z) (ac.P w - ac.P z) =
                        ((RawRat.mul (kapR u) (dot2AnisoRaw A B (sub2Raw (PR u) (PR z)) (sub2Raw (PR w) (PR z)))).toR) /
                          (Real.sqrt A * Real.sqrt B) := by
                    intro u hu
                    have hu_int : C.nRim ≤ u.val := ac.mem_subtree_interior hz_int (Finset.mem_erase.mp hu).2
                    rw [kappa_ofAnisoRatCap gradR nbrs leftF kapR kapDen hgrad hnbrs hleftF hkap hu_int]
                    have hdot : inner ℝ (ac.P u - ac.P z) (ac.P w - ac.P z) =
                        (dot2AnisoRaw A B (sub2Raw (PR u) (PR z)) (sub2Raw (PR w) (PR z))).toR := by
                      rw [e2_inner, dot2AnisoRaw_toR A B (Nat.mul_pos (hden' u).1 (hden' z).1)
                        (Nat.mul_pos (hden' u).2.1 (hden' z).2.1) (Nat.mul_pos (hden' w).1 (hden' z).1)
                        (Nat.mul_pos (hden' w).2.1 (hden' z).2.1)]
                      simp only [sub2Raw,
                        RawRat.toR_sub (hden' u).1 (hden' z).1, RawRat.toR_sub (hden' w).1 (hden' z).1,
                        RawRat.toR_sub (hden' u).2.1 (hden' z).2.1, RawRat.toR_sub (hden' w).2.1 (hden' z).2.1,
                        ac, ofAnisoRatCap, anisoRawToE2, PiLp.sub_apply, mkE2_apply_zero, mkE2_apply_one]
                      have hsqA : Real.sqrt A * Real.sqrt A = (A : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg A)
                      have hsqB : Real.sqrt B * Real.sqrt B = (B : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg B)
                      calc (Real.sqrt A * (PR u).1.toR - Real.sqrt A * (PR z).1.toR) *
                            (Real.sqrt A * (PR w).1.toR - Real.sqrt A * (PR z).1.toR) +
                           (Real.sqrt B * (PR u).2.toR - Real.sqrt B * (PR z).2.toR) *
                            (Real.sqrt B * (PR w).2.toR - Real.sqrt B * (PR z).2.toR)
                          = (Real.sqrt A * Real.sqrt A) * ((PR u).1.toR - (PR z).1.toR) * ((PR w).1.toR - (PR z).1.toR) +
                            (Real.sqrt B * Real.sqrt B) * ((PR u).2.toR - (PR z).2.toR) * ((PR w).2.toR - (PR z).2.toR) := by ring
                        _ = (A : ℝ) * ((PR u).1.toR - (PR z).1.toR) * ((PR w).1.toR - (PR z).1.toR) +
                            (B : ℝ) * ((PR u).2.toR - (PR z).2.toR) * ((PR w).2.toR - (PR z).2.toR) := by rw [hsqA, hsqB]
                    rw [hdot, RawRat.toR_mul, div_mul_eq_mul_div]
                  rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_div]
                  apply div_pos _ hsAB
                  have hge := minSetScoreInt_le_sum z ((ac.subtree par z).erase z) ws ins outs
                    (fun u hu => ⟨ac.mem_subtree_interior hz_int (Finset.mem_erase.mp hu).2, (Finset.mem_erase.mp hu).1⟩)
                    hins_in houts_out hdisj
                    (fun u => (RawRat.mul (kapR u) (dot2AnisoRaw A B (sub2Raw (PR u) (PR z)) (sub2Raw (PR w) (PR z)))).toR)
                    edgeScale hscale_pos
                    (fun u hu_int hu_ne => RawRat.leB_sound ((hedgeW z w ws hws).2 u hu_int hu_ne))
                  have hpos_sc : (0 : ℝ) < (minSetScoreInt C.n C.nRim z ws ins outs : ℝ) / (edgeScale : ℝ) :=
                    div_pos (by exact_mod_cast hchk) (Nat.cast_pos.mpr hscale_pos)
                  exact lt_of_lt_of_le hpos_sc hge
            · simp [hz_int] at hchk
        · refine ⟨l0, List.mem_cons_self .., (hlit_neg hm0 hv0).mpr ?_⟩
          simp [evalAsymVar, hpzw]
    · rw [hm0, hv0] at hchk; cases hchk
    · rename_i v0
      rw [hm0, hv0] at hchk
      cases v0 with
      | varD _ _ => cases hchk
      | varFA _ _ => cases hchk
      | varP z _ =>
        -- `struct_P_alo`: `par z ∈ nbrs z`!
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at hchk
        have hadj : primalAdj ac.C.intEdges z (par z) := hrim.2.1 z hchk.1
        have hmem : par z ∈ nbrs z :=
          ((nbrs_mem_iff (ac := ac) hnbrs z).2 (par z)).mpr ((ac.mem_nbrsFinset z (par z)).mpr hadj)
        obtain ⟨l, hl, hml, hvl⟩ := hchk.2 (par z) hmem
        cases hvo : varOf (l / 2) with
        | none => rw [hvo] at hvl; cases hvl
        | some av =>
          rw [hvo] at hvl
          cases av with
          | varD _ _ => cases hvl
          | varPA _ => cases hvl
          | varFA _ _ => cases hvl
          | varP z' w' =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hvl
            rcases hvl with ⟨rfl, rfl⟩
            exact ⟨l, hl, (hlit_pos hml hvo).mpr (by simp [evalAsymVar])⟩
      | varPA fi =>
        dsimp only at hchk
        -- `ovl_fan`: `+PA(fi) ∨ ⋁ ¬FA(fi, z) ∨ ⋁ +FA(fi, u)`
        by_cases hpa : par (fanSpecs fi).v ∈ (fanSpecs fi).arc
        · exact ⟨l0, List.mem_cons_self .., (hlit_pos hm0 hv0).mpr (by simp [evalAsymVar, hpa])⟩
        · cases hpt : parseFanTail varOf fi rest with
          | none => rw [hpt] at hchk; cases hchk
          | some io =>
            rcases io with ⟨ins, outs⟩
            rw [hpt] at hchk
            have htail_mem : ∀ (ls : List ℕ) (is os : List (Fin C.n)),
                parseFanTail varOf fi ls = some (is, os) →
                (∀ u ∈ is, ∃ l ∈ ls, Nat.beq (l % 2) 0 = false ∧ varOf (l / 2) = some (.varFA fi u)) ∧
                (∀ u ∈ os, ∃ l ∈ ls, Nat.beq (l % 2) 0 = true ∧ varOf (l / 2) = some (.varFA fi u)) := by
              intro ls; induction ls with
              | nil => intro is os h; simp [parseFanTail] at h; rcases h with ⟨rfl, rfl⟩; simp
              | cons a tl ih =>
                intro is os h
                unfold parseFanTail at h
                cases htl : parseFanTail varOf fi tl with
                | none => rw [htl] at h; cases h
                | some io' =>
                  rcases io' with ⟨is', os'⟩
                  rw [htl] at h
                  have ⟨ih1, ih2⟩ := ih is' os' htl
                  cases hva : varOf (a / 2) with
                  | none => rw [hva] at h; cases h
                  | some va =>
                    rw [hva] at h
                    cases va with
                    | varP _ _ => cases h
                    | varD _ _ => cases h
                    | varPA _ => cases h
                    | varFA fi' u =>
                      dsimp only at h
                      split_ifs at h with hfi' hmod
                      · have hfi_eq : fi' = fi := beq_iff_eq.mp hfi'; subst hfi_eq
                        rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
                        refine ⟨fun y hy => ?_, fun y hy => ?_⟩
                        · obtain ⟨l, hl, h1, h2⟩ := ih1 y hy; exact ⟨l, List.mem_cons_of_mem _ hl, h1, h2⟩
                        · rcases List.mem_cons.mp hy with rfl | hy'
                          · exact ⟨a, List.mem_cons_self .., hmod, hva⟩
                          · obtain ⟨l, hl, h1, h2⟩ := ih2 y hy'; exact ⟨l, List.mem_cons_of_mem _ hl, h1, h2⟩
                      · have hfi_eq : fi' = fi := beq_iff_eq.mp hfi'; subst hfi_eq
                        rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
                        have hmodf : Nat.beq (a % 2) 0 = false := Bool.eq_false_iff.mpr hmod
                        refine ⟨fun y hy => ?_, fun y hy => ?_⟩
                        · rcases List.mem_cons.mp hy with rfl | hy'
                          · exact ⟨a, List.mem_cons_self .., hmodf, hva⟩
                          · obtain ⟨l, hl, h1, h2⟩ := ih1 y hy'; exact ⟨l, List.mem_cons_of_mem _ hl, h1, h2⟩
                        · obtain ⟨l, hl, h1, h2⟩ := ih2 y hy; exact ⟨l, List.mem_cons_of_mem _ hl, h1, h2⟩
            obtain ⟨hins_l, houts_l⟩ := htail_mem rest ins outs hpt
            set fs := fanSpecs fi
            let S_A : Finset (Fin C.n) := Finset.univ.filter fun z : Fin C.n =>
              ∃ u ∈ fs.arc, C.nRim ≤ u.val ∧ par u = fs.v ∧ FinGraph.IsAncestor C.rimVerts par u z
            by_contra hfalse
            have hnot_rest : ∀ l ∈ rest, ¬ LitTrue ν l := fun l hl ht =>
              hfalse ⟨l, List.mem_cons_of_mem _ hl, ht⟩
            have hins_in : ∀ z ∈ ins, z ∈ S_A := by
              intro z hz
              obtain ⟨l, hl, hmf, hv⟩ := hins_l z hz
              have hnt := hnot_rest l hl
              rw [hlit_neg hmf hv, Bool.not_eq_false, hevalFA] at hnt
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnt⟩
            have houts_out : ∀ z ∈ outs, z ∉ S_A := by
              intro z hz hmem
              obtain ⟨l, hl, hmt, hv⟩ := houts_l z hz
              apply hnot_rest l hl
              rw [hlit_pos hmt hv, hevalFA]
              exact (Finset.mem_filter.mp hmem).2
            have hdisj : ¬ ∃ z ∈ ins, z ∈ outs := by
              rintro ⟨z, hi, ho⟩; exact houts_out z ho (hins_in z hi)
            have hdisj_b : (ins.any fun z => outs.contains z) = false := by
              cases hc : ins.any (fun z => outs.contains z)
              · rfl
              · rw [List.any_eq_true] at hc
                obtain ⟨z, hz, ho⟩ := hc
                exact absurd ⟨z, hz, List.contains_iff_mem.mp ho⟩ hdisj
            simp only [hdisj_b, Bool.not_false, Bool.not_true, Bool.false_or, Bool.and_eq_true,
              decide_eq_true_eq] at hchk
            -- Construct `spec : ac.VertexFanSpec` and prove `spec.HasOverlapCone par`!
            let spec := buildVertexFanSpec (hA := hA) (hB := hB) (hden := hden) (hdist := hdist) (hpos := hpos)
              (hfdist := hfdist) (hshared := hshared) (hopp := hopp) hnbrs hleftF fs (hfanSpecs fi)
            apply hnoB
            refine ⟨spec, ?_⟩
            -- Unpack `hfanSpecs fi` for `fanScale > 0`, `det2Raw0 r1 r2 > 0`, and `c1Lo, c2Lo` bounds!
            have hfs_chk := hfanSpecs fi
            unfold checkFanSpecData at hfs_chk
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hfs_chk
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv_int, _, hfs_sc_pos⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hdet12_raw⟩, _⟩, _⟩, hc_lo⟩ := hfs_chk
            let rayOf : Fin 4 → E2 := fun k => anisoRawToE2 A B (fs.coneRayRaw PR k)
            have hray_mem : ∀ k : Fin 4, rayOf k ∈ spec.coneRays := by
              intro k
              have hsub_eq : ∀ a b : Fin C.n,
                  anisoRawToE2 A B (sub2Raw (PR a) (PR b)) = ac.P a - ac.P b := by
                intro a b; apply e2_ext <;>
                  simp only [anisoRawToE2, sub2Raw,
                    RawRat.toR_sub (hden' a).1 (hden' b).1, RawRat.toR_sub (hden' a).2.1 (hden' b).2.1,
                    ac, ofAnisoRatCap, PiLp.sub_apply, mkE2_apply_zero, mkE2_apply_one] <;> ring
              simp only [AsymptoticCap.VertexFanSpec.coneRays, List.mem_cons, List.not_mem_nil, or_false]
              fin_cases k
              · left; dsimp only [rayOf, FanSpecData.coneRayRaw, AsymptoticCap.VertexFanSpec.u1, spec, buildVertexFanSpec]
                exact hsub_eq _ _
              · right; left; dsimp only [rayOf, FanSpecData.coneRayRaw, AsymptoticCap.VertexFanSpec.u2, spec, buildVertexFanSpec]
                exact hsub_eq _ _
              · right; right; left; dsimp only [rayOf, FanSpecData.coneRayRaw, AsymptoticCap.VertexFanSpec.v1, spec, buildVertexFanSpec]
                rw [hsub_eq]; abel
              · right; right; right; dsimp only [rayOf, FanSpecData.coneRayRaw, AsymptoticCap.VertexFanSpec.v2, spec, buildVertexFanSpec]
                rw [hsub_eq]; abel
            have hray_den : ∀ k : Fin 4, 0 < (fs.coneRayRaw PR k).1.2 ∧ 0 < (fs.coneRayRaw PR k).2.2 := by
              intro k; fin_cases k <;>
                exact ⟨Nat.mul_pos (hden' _).1 (hden' _).1, Nat.mul_pos (hden' _).2.1 (hden' _).2.1⟩
            -- Prove `spec.disp par = rot90 (∑ z ∈ S_A, ac.kappa z • (ac.P z - ac.P fs.v))`!
            have hdisp_eq : spec.disp par = rot90 (∑ z ∈ S_A, ac.kappa z • (ac.P z - ac.P fs.v)) := by
              have hdisp_arc : spec.disp par = (fs.arc.map (ac.spokeMoment par fs.v)).sum := by
                unfold AsymptoticCap.VertexFanSpec.disp
                split_ifs with h
                · exact absurd h hpa
                · rfl
              rw [hdisp_arc]
              have hnd_arc : fs.arc.Nodup := (List.nodup_append.mp spec.hall_nodup).1
              let U_A : Finset (Fin C.n) := fs.arc.toFinset.filter fun u => par u = fs.v ∧ C.nRim ≤ u.val
              have hlist_sum : (fs.arc.map (ac.spokeMoment par fs.v)).sum =
                  ∑ u ∈ fs.arc.toFinset, ac.spokeMoment par fs.v u :=
                (List.sum_toFinset (ac.spokeMoment par fs.v) hnd_arc).symm
              have hsum_arc : (fs.arc.map (ac.spokeMoment par fs.v)).sum =
                  rot90 (∑ u ∈ U_A, ∑ z ∈ ac.subtree par u, ac.kappa z • (ac.P z - ac.P fs.v)) := by
                rw [hlist_sum, rot90_sum, Finset.sum_filter]
                refine Finset.sum_congr rfl fun u _ => ?_
                unfold AsymptoticCap.spokeMoment
                split_ifs with h1 h2 h2
                · rfl
                · exact absurd ⟨h1.1, h1.2⟩ h2
                · exact absurd ⟨h2.1, h2.2⟩ h1
                · rfl
              rw [hsum_arc]
              congr 1
              have hdisj_sub : (U_A : Set (Fin C.n)).PairwiseDisjoint (fun u => (ac.subtree par u : Finset (Fin C.n))) := by
                intro u1 hu1 u2 hu2 hne
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro z hz1 hz2
                have h1 := (Finset.mem_filter.mp hu1).2
                have h2 := (Finset.mem_filter.mp hu2).2
                exact hne (isAncestor_unique_child hrim h1.2 h2.2 h1.1 h2.1
                  ((ac.mem_subtree_iff par u1 z).mp hz1) ((ac.mem_subtree_iff par u2 z).mp hz2))
              have hbi : U_A.biUnion (fun u => (ac.subtree par u : Finset (Fin C.n))) = S_A := by
                apply Finset.ext
                intro (z : Fin C.n)
                have hzSA : z ∈ S_A ↔
                    ∃ u ∈ fs.arc, C.nRim ≤ u.val ∧ par u = fs.v ∧ FinGraph.IsAncestor C.rimVerts par u z :=
                  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ z))
                refine Finset.mem_biUnion.trans (Iff.trans ?_ hzSA.symm)
                constructor
                · rintro ⟨u, hu, hsub⟩
                  obtain ⟨hu_arc, hpu, hu_int⟩ := Finset.mem_filter.mp hu
                  exact ⟨u, List.mem_toFinset.mp hu_arc, hu_int, hpu, (ac.mem_subtree_iff par u z).mp hsub⟩
                · rintro ⟨u, hu_arc, hu_int, hpu, hanc⟩
                  exact ⟨u, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu_arc, hpu, hu_int⟩,
                    (ac.mem_subtree_iff par u z).mpr hanc⟩
              rw [← Finset.sum_biUnion hdisj_sub, hbi]
              rfl
            have hS_A_int : ∀ z ∈ S_A, C.nRim ≤ z.val ∧ z ≠ fs.v := by
              intro z hz
              obtain ⟨u, _, hu_int, hpu, hanc⟩ := (Finset.mem_filter.mp hz).2
              refine ⟨isAncestor_not_rim_of_int hu_int hanc, ?_⟩
              intro hzv; subst hzv
              have h1 := isAncestor_depth_le hrim hanc
              have h2 := forestDepth_par hrim hu_int
              rw [hpu] at h2; omega
            have hsAB : 0 < Real.sqrt A * Real.sqrt B :=
              mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hA)) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hB))
            have hinner_ray : ∀ (rk : Fin 4) (z : Fin C.n),
                inner ℝ (rayOf rk) (ac.P z - ac.P fs.v) =
                  (dot2AnisoRaw A B (fs.coneRayRaw PR rk) (sub2Raw (PR z) (PR fs.v))).toR := by
              intro rk z
              rw [e2_inner, dot2AnisoRaw_toR A B (hray_den rk).1 (hray_den rk).2
                (Nat.mul_pos (hden' z).1 (hden' fs.v).1) (Nat.mul_pos (hden' z).2.1 (hden' fs.v).2.1)]
              simp only [rayOf, sub2Raw, RawRat.toR_sub (hden' _).1 (hden' _).1,
                RawRat.toR_sub (hden' _).2.1 (hden' _).2.1, ac, ofAnisoRatCap, anisoRawToE2,
                PiLp.sub_apply, mkE2_apply_zero, mkE2_apply_one]
              have hsqA : Real.sqrt A * Real.sqrt A = (A : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg A)
              have hsqB : Real.sqrt B * Real.sqrt B = (B : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg B)
              calc (Real.sqrt A * (fs.coneRayRaw PR rk).1.toR) *
                    (Real.sqrt A * (PR z).1.toR - Real.sqrt A * (PR fs.v).1.toR) +
                   (Real.sqrt B * (fs.coneRayRaw PR rk).2.toR) *
                    (Real.sqrt B * (PR z).2.toR - Real.sqrt B * (PR fs.v).2.toR)
                  = (Real.sqrt A * Real.sqrt A) * (fs.coneRayRaw PR rk).1.toR * ((PR z).1.toR - (PR fs.v).1.toR) +
                    (Real.sqrt B * Real.sqrt B) * (fs.coneRayRaw PR rk).2.toR * ((PR z).2.toR - (PR fs.v).2.toR) := by ring
                _ = (A : ℝ) * (fs.coneRayRaw PR rk).1.toR * ((PR z).1.toR - (PR fs.v).1.toR) +
                    (B : ℝ) * (fs.coneRayRaw PR rk).2.toR * ((PR z).2.toR - (PR fs.v).2.toR) := by rw [hsqA, hsqB]
            refine ⟨rayOf fs.r1Idx, hray_mem fs.r1Idx, rayOf fs.r2Idx, hray_mem fs.r2Idx, ?_, ?_, ?_⟩
            · -- `0 < det2 0 r1 r2`
              have hpos12 := RawRat.pos_sound hdet12_raw
              rw [det2Raw0_toR (hray_den fs.r1Idx).1 (hray_den fs.r1Idx).2
                (hray_den fs.r2Idx).1 (hray_den fs.r2Idx).2] at hpos12
              rw [det2_zero_eq]
              simp only [rayOf, anisoRawToE2, mkE2_apply_zero, mkE2_apply_one]
              have hfac : (Real.sqrt A * (fs.coneRayRaw PR fs.r1Idx).1.toR) *
                  (Real.sqrt B * (fs.coneRayRaw PR fs.r2Idx).2.toR) -
                  (Real.sqrt B * (fs.coneRayRaw PR fs.r1Idx).2.toR) *
                  (Real.sqrt A * (fs.coneRayRaw PR fs.r2Idx).1.toR) =
                  (Real.sqrt A * Real.sqrt B) *
                  ((fs.coneRayRaw PR fs.r1Idx).1.toR * (fs.coneRayRaw PR fs.r2Idx).2.toR -
                   (fs.coneRayRaw PR fs.r1Idx).2.toR * (fs.coneRayRaw PR fs.r2Idx).1.toR) := by ring
              rw [hfac]; exact mul_pos hsAB hpos12
            · -- `0 < det2 0 r1 (spec.disp par)`
              rw [hdisp_eq, det2_zero_rot90, inner_sum]
              have hcongr : ∀ z ∈ S_A,
                  inner ℝ (rayOf fs.r1Idx) (ac.kappa z • (ac.P z - ac.P fs.v)) =
                    (RawRat.mul (kapR z) (dot2AnisoRaw A B (fs.coneRayRaw PR fs.r1Idx) (sub2Raw (PR z) (PR fs.v)))).toR /
                      (Real.sqrt A * Real.sqrt B) := by
                intro z hz
                rw [real_inner_smul_right, hinner_ray fs.r1Idx z,
                  kappa_ofAnisoRatCap gradR nbrs leftF kapR kapDen hgrad hnbrs hleftF hkap (hS_A_int z hz).1,
                  RawRat.toR_mul, div_mul_eq_mul_div]
              rw [Finset.sum_congr rfl hcongr, ← Finset.sum_div]
              apply div_pos _ hsAB
              have hge := minSetScoreInt_le_sum fs.v S_A fs.c1Lo ins outs hS_A_int hins_in houts_out hdisj
                (fun z => (RawRat.mul (kapR z) (dot2AnisoRaw A B (fs.coneRayRaw PR fs.r1Idx) (sub2Raw (PR z) (PR fs.v)))).toR)
                fs.fanScale hfs_sc_pos (fun z hz_int hz_ne => by
                  have hc := hc_lo z (List.mem_finRange z)
                  have hcond : (decide (z.val < C.nRim) || z == (fanSpecs fi).v) = false := by
                    simp [Nat.not_lt.mpr hz_int, hz_ne, fs]
                  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
                  exact RawRat.leB_sound hc.1)
              have hpos_sc : (0 : ℝ) < (minSetScoreInt C.n C.nRim fs.v fs.c1Lo ins outs : ℝ) / (fs.fanScale : ℝ) :=
                div_pos (by exact_mod_cast hchk.1) (Nat.cast_pos.mpr hfs_sc_pos)
              exact lt_of_lt_of_le hpos_sc hge
            · -- `0 < det2 0 (spec.disp par) r2`
              rw [hdisp_eq]
              have hanti : det2 0 (rot90 (∑ z ∈ S_A, ac.kappa z • (ac.P z - ac.P fs.v))) (rayOf fs.r2Idx) =
                  -det2 0 (rayOf fs.r2Idx) (rot90 (∑ z ∈ S_A, ac.kappa z • (ac.P z - ac.P fs.v))) := by
                simp [det2_zero_eq]; ring
              rw [hanti, det2_zero_rot90, inner_sum, ← Finset.sum_neg_distrib]
              have hcongr : ∀ z ∈ S_A,
                  -(inner ℝ (rayOf fs.r2Idx) (ac.kappa z • (ac.P z - ac.P fs.v))) =
                    (RawRat.neg (RawRat.mul (kapR z) (dot2AnisoRaw A B (fs.coneRayRaw PR fs.r2Idx) (sub2Raw (PR z) (PR fs.v))))).toR /
                      (Real.sqrt A * Real.sqrt B) := by
                intro z hz
                rw [real_inner_smul_right, hinner_ray fs.r2Idx z,
                  kappa_ofAnisoRatCap gradR nbrs leftF kapR kapDen hgrad hnbrs hleftF hkap (hS_A_int z hz).1,
                  RawRat.toR_neg, RawRat.toR_mul, div_mul_eq_mul_div, neg_div]
              rw [Finset.sum_congr rfl hcongr, ← Finset.sum_div]
              apply div_pos _ hsAB
              have hge := minSetScoreInt_le_sum fs.v S_A fs.c2Lo ins outs hS_A_int hins_in houts_out hdisj
                (fun z => (RawRat.neg (RawRat.mul (kapR z) (dot2AnisoRaw A B (fs.coneRayRaw PR fs.r2Idx) (sub2Raw (PR z) (PR fs.v))))).toR)
                fs.fanScale hfs_sc_pos (fun z hz_int hz_ne => by
                  have hc := hc_lo z (List.mem_finRange z)
                  have hcond : (decide (z.val < C.nRim) || z == (fanSpecs fi).v) = false := by
                    simp [Nat.not_lt.mpr hz_int, hz_ne, fs]
                  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
                  exact RawRat.leB_sound hc.2)
              have hpos_sc : (0 : ℝ) < (minSetScoreInt C.n C.nRim fs.v fs.c2Lo ins outs : ℝ) / (fs.fanScale : ℝ) :=
                div_pos (by exact_mod_cast hchk.2) (Nat.cast_pos.mpr hfs_sc_pos)
              exact lt_of_lt_of_le hpos_sc hge

theorem checkOrigRange_sound {A B edgeScale nFans : ℕ} {hA : 0 < A} {hB : 0 < B}
    {C : CapComplex} {PR : Fin C.n → RawRat × RawRat} {ZR : Fin C.n → RawRat}
    {hden hdist hpos hfdist hshared hopp}
    (gradR : Fin C.faces.length → RawRat × RawRat)
    (nbrs : Fin C.n → List (Fin C.n))
    (leftF : Fin C.n → Fin C.n → Fin C.faces.length)
    (kapR : Fin C.n → RawRat) (kapDen : Fin C.n → ℕ)
    (fanSpecs : Fin nFans → FanSpecData C)
    (varOf : ℕ → Option (AsymVar C nFans))
    (edgeWLo : Fin C.n → Fin C.n → Option (List ℤ))
    (clauseDB : ℕ → ℕ)
    (hgrad : checkGradsRaw C PR ZR gradR = true)
    (hnbrs : checkNbrs C nbrs = true) (hleftF : checkLeftF C nbrs leftF = true)
    (hkap : checkKappasRaw C gradR nbrs leftF kapR kapDen = true)
    (hscale_pos : 0 < edgeScale)
    (hedgeW : ∀ (x y : Fin C.n) (ws : List ℤ), edgeWLo x y = some ws →
      ws.length = C.n ∧ ∀ z : Fin C.n, C.nRim ≤ z.val → z ≠ x →
        RawRat.leB (ws.getD z.val 0, edgeScale)
          (RawRat.mul (kapR z) (dot2AnisoRaw A B (sub2Raw (PR z) (PR x)) (sub2Raw (PR y) (PR x)))) = true)
    (hfanSpecs : ∀ fi : Fin nFans, checkFanSpecData A B C PR kapR nbrs leftF (fanSpecs fi) = true)
    {par : Fin C.n → Fin C.n} (hrim : C.IsRimForest par)
    (hnoA : ¬ ∃ x : Fin C.n, C.nRim ≤ x.val ∧
      0 < (ofAnisoRatCap A B hA hB C PR ZR hden hdist hpos hfdist hshared hopp).edgeScoreLin par x)
    (hnoB : ¬ ∃ spec : (ofAnisoRatCap A B hA hB C PR ZR hden hdist hpos hfdist hshared hopp).VertexFanSpec,
      spec.HasOverlapCone par) :
    ∀ (count start : ℕ),
      checkOrigRange C nbrs fanSpecs varOf edgeWLo clauseDB start count = true →
      ∀ j, start ≤ j → j < start + count →
        ClauseTrue (valOfAsymForest C fanSpecs varOf par) (clauseOf clauseDB j) := by
  intro count
  induction count with
  | zero => intro start _ j h1 h2; omega
  | succ count ih =>
    intro start hc j h1 h2
    change (checkOrigClauseAuto C nbrs fanSpecs varOf edgeWLo (clauseOf clauseDB start) &&
      checkOrigRange C nbrs fanSpecs varOf edgeWLo clauseDB (start + 1) count) = true at hc
    rw [Bool.and_eq_true] at hc
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact checkOrigClauseAuto_sound gradR nbrs leftF kapR kapDen fanSpecs varOf edgeWLo
        hgrad hnbrs hleftF hkap hscale_pos hedgeW hfanSpecs hrim hnoA hnoB _ hc.1
    · exact ih (start + 1) hc.2 j (by omega) (by omega)

/-- **Master Chunked Asymptotic LRAT `HasNoNet` Theorem:**
Connects `checkOrigRange_sound` + chunked `Durer.Cert.checkR` replay (`upTo_trans`) + `hEmpty`
to `AsymptoticCap.asymptotic_cap_hasNoNet_of_forest_witness`! -/
theorem asymptotic_cap_hasNoNet_of_chunked_lrat (ac : AsymptoticCap) (F : CapFrame)
    (val : (Fin ac.C.n → Fin ac.C.n) → Nat → Bool)
    (clauseDB : Nat → Nat) (nOrig nTotal : Nat) (hnTotal : 0 < nTotal)
    (hOrig : ∀ par : Fin ac.C.n → Fin ac.C.n, ac.C.IsRimForest par →
      (¬ ∃ x : Fin ac.C.n, ac.C.nRim ≤ x.val ∧ 0 < ac.edgeScoreLin par x) →
      (¬ ∃ spec : ac.VertexFanSpec, spec.HasOverlapCone par) →
      ∀ j < nOrig, ClauseTrue (val par) (clauseOf clauseDB j))
    (hReplay : ∀ (ν : Nat → Bool),
      (∀ j < nOrig, ClauseTrue ν (clauseOf clauseDB j)) →
      ∀ j < nTotal, ClauseTrue ν (clauseOf clauseDB j))
    (hEmpty : clauseOf clauseDB (nTotal - 1) = []) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → HasNoNet (ac.capFaceFinsets F s) := by
  apply ac.asymptotic_cap_hasNoNet_of_forest_witness F
  intro par hrim
  by_contra hnone
  push Not at hnone
  have h0 := hOrig par hrim
    (fun ⟨x, hx, hs⟩ => not_le.mpr hs (hnone.1 x hx))
    (fun ⟨spec, hc⟩ => hnone.2 spec hc)
  have hlast := hReplay (val par) h0 (nTotal - 1) (by omega)
  rw [hEmpty] at hlast
  exact clauseTrue_nil hlast

end Durer.AsymptoticCapBridge

end
