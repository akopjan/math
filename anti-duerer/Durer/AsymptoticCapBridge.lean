module

public import Durer.AsymptoticCapBridge.SqueezeAndPoly
public import Durer.AsymptoticCapBridge.RatCert

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-!
# Reusable Exact-ℚ Asymptotic Cap Bridge (`Durer.AsymptoticCapBridge`)

Top-level glue connecting `SqueezeAndPoly` (vertical squeezing, `IntMesh` convexity/cap/ratio,
4-cap shallow vertical squeeze, and 4-cap regular tetrahedron `h → 0⁺` assembly) with `RatCert`
(zero-GCD `RawRat` anisotropic `AsymptoticCap`, auto-verified structural + Mode A + Mode B SAT
clauses, and chunked `Durer.Cert.checkR` LRAT replay).
-/

namespace Durer.AsymptoticCapBridge

open Durer Durer.Cert Durer.Asymptotic Durer.Finite3D Durer.Finite3DCapBridge

/-! ## Section 1: Pure-Kernel `IntMesh` ↔ `ofAnisoRatCap 1 1` Coordinate & Face Matching -/

/-- Pure-kernel check that `M.pt (vmap.getD v 0)` matches `(PR v, zSign * ZR v)` for all `v : Fin C.n`.
Use `zSign = 1` for `CapFrame.vertical` and `zSign = -1` for `verticalNeg`. -/
@[expose] def checkIntMeshCapMatch (zSign : ℤ) (M : IntMesh) (C : CapComplex)
    (vmap : List ℕ) (PR : Fin C.n → RawRat × RawRat) (ZR : Fin C.n → RawRat) : Bool :=
  (vmap.length == C.n) &&
  (List.finRange C.n).all fun v =>
    let u := vmap.getD v.val 0
    let p := M.ptZ u
    decide (u < M.verts.length) &&
    RawRat.eqB (p.1, M.scale) (PR v).1 &&
    RawRat.eqB (p.2.1, M.scale) (PR v).2 &&
    RawRat.eqB (zSign * p.2.2, M.scale) (ZR v)

lemma checkIntMeshCapMatch_vertical (M : IntMesh) (C : CapComplex)
    (vmap : List ℕ) (PR : Fin C.n → RawRat × RawRat) (ZR : Fin C.n → RawRat)
    {hden hdist hpos hfdist hshared hopp}
    (hm : checkIntMeshCapMatch 1 M C vmap PR ZR = true) :
    ∀ (s : ℝ) (v : Fin C.n),
      squeeze e₃ s (M.pt (vmap.getD v.val 0)) =
        (ofAnisoRatCap 1 1 (by decide) (by decide) C PR ZR hden hdist hpos hfdist hshared hopp).pts
          CapFrame.vertical s v := by
  unfold checkIntMeshCapMatch at hm
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hm
  intro s v
  have hv := hm.2 v (List.mem_finRange v)
  have hx := RawRat.eqB_sound hv.1.1.2
  have hy := RawRat.eqB_sound hv.1.2
  have hz := RawRat.eqB_sound hv.2
  simp only [RawRat.toR, one_mul] at hx hy hz
  have hsq := squeeze_e3_apply s (M.pt (vmap.getD v.val 0))
  have hve := CapFrame.vertical_embed_apply s (anisoRawToE2 1 1 (PR v)) (ZR v).toR
  rw [E3_ext_iff]
  have hpt : M.pt (vmap.getD v.val 0) 0 = ((M.ptZ (vmap.getD v.val 0)).1 : ℝ) / (M.scale : ℝ) ∧
             M.pt (vmap.getD v.val 0) 1 = ((M.ptZ (vmap.getD v.val 0)).2.1 : ℝ) / (M.scale : ℝ) ∧
             M.pt (vmap.getD v.val 0) 2 = ((M.ptZ (vmap.getD v.val 0)).2.2 : ℝ) / (M.scale : ℝ) := by
    unfold IntMesh.pt IntMesh.toE3
    simp [PiLp.smul_apply, smul_eq_mul, toE3Raw_zero, toE3Raw_one, toE3Raw_two, inv_mul_eq_div]
  refine ⟨?_, ?_, ?_⟩
  · change squeeze e₃ s (M.pt (vmap.getD v.val 0)) 0 = CapFrame.vertical.embed s (anisoRawToE2 1 1 (PR v)) (ZR v).toR 0
    rw [hsq.1, hve.1, hpt.1, hx]
    simp [anisoRawToE2, mkE2_apply_zero, RawRat.toR]
  · change squeeze e₃ s (M.pt (vmap.getD v.val 0)) 1 = CapFrame.vertical.embed s (anisoRawToE2 1 1 (PR v)) (ZR v).toR 1
    rw [hsq.2.1, hve.2.1, hpt.2.1, hy]
    simp [anisoRawToE2, mkE2_apply_one, RawRat.toR]
  · change squeeze e₃ s (M.pt (vmap.getD v.val 0)) 2 = CapFrame.vertical.embed s (anisoRawToE2 1 1 (PR v)) (ZR v).toR 2
    rw [hsq.2.2, hve.2.2, hpt.2.2, hz]
    simp [RawRat.toR]

lemma checkIntMeshCapMatch_verticalNeg (M : IntMesh) (C : CapComplex)
    (vmap : List ℕ) (PR : Fin C.n → RawRat × RawRat) (ZR : Fin C.n → RawRat)
    {hden hdist hpos hfdist hshared hopp}
    (hm : checkIntMeshCapMatch (-1) M C vmap PR ZR = true) :
    ∀ (s : ℝ) (v : Fin C.n),
      squeeze e₃ s (M.pt (vmap.getD v.val 0)) =
        (ofAnisoRatCap 1 1 (by decide) (by decide) C PR ZR hden hdist hpos hfdist hshared hopp).pts
          verticalNeg s v := by
  unfold checkIntMeshCapMatch at hm
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hm
  intro s v
  have hv := hm.2 v (List.mem_finRange v)
  have hx := RawRat.eqB_sound hv.1.1.2
  have hy := RawRat.eqB_sound hv.1.2
  have hz := RawRat.eqB_sound hv.2
  simp only [RawRat.toR, neg_mul, one_mul, Int.cast_neg, neg_div] at hx hy hz
  have hsq := squeeze_e3_apply s (M.pt (vmap.getD v.val 0))
  have hve := verticalNeg_embed_apply s (anisoRawToE2 1 1 (PR v)) (ZR v).toR
  rw [E3_ext_iff]
  have hpt : M.pt (vmap.getD v.val 0) 0 = ((M.ptZ (vmap.getD v.val 0)).1 : ℝ) / (M.scale : ℝ) ∧
             M.pt (vmap.getD v.val 0) 1 = ((M.ptZ (vmap.getD v.val 0)).2.1 : ℝ) / (M.scale : ℝ) ∧
             M.pt (vmap.getD v.val 0) 2 = ((M.ptZ (vmap.getD v.val 0)).2.2 : ℝ) / (M.scale : ℝ) := by
    unfold IntMesh.pt IntMesh.toE3
    simp [PiLp.smul_apply, smul_eq_mul, toE3Raw_zero, toE3Raw_one, toE3Raw_two, inv_mul_eq_div]
  refine ⟨?_, ?_, ?_⟩
  · change squeeze e₃ s (M.pt (vmap.getD v.val 0)) 0 = verticalNeg.embed s (anisoRawToE2 1 1 (PR v)) (ZR v).toR 0
    rw [hsq.1, hve.1, hpt.1, hx]
    simp [anisoRawToE2, mkE2_apply_zero, RawRat.toR]
  · change squeeze e₃ s (M.pt (vmap.getD v.val 0)) 1 = verticalNeg.embed s (anisoRawToE2 1 1 (PR v)) (ZR v).toR 1
    rw [hsq.2.1, hve.2.1, hpt.2.1, hy]
    simp [anisoRawToE2, mkE2_apply_one, RawRat.toR]
  · change squeeze e₃ s (M.pt (vmap.getD v.val 0)) 2 = verticalNeg.embed s (anisoRawToE2 1 1 (PR v)) (ZR v).toR 2
    rw [hsq.2.2, hve.2.2, hpt.2.2]
    have hz' : ((M.ptZ (vmap.getD v.val 0)).2.2 : ℝ) / (M.scale : ℝ) = -(((ZR v).1 : ℝ) / ((ZR v).2 : ℝ)) := by
      linarith
    rw [hz']; unfold RawRat.toR; ring

/-- Match an `AsymptoticCap`'s `capFaceFinsets CapFrame.vertical s` with the squeezed `capFaces`
of an `IntMesh M` at plane `inner e₃ p ≥ cZ / M.scale`. -/
theorem capFaceFinsets_eq_capFaces_squeezed (M : IntMesh) (cZ : ℤ)
    (ac : AsymptoticCap) (vmap : List ℕ)
    (hstruct : M.checkStructure = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true)
    (hmatch : ∀ (s : ℝ) (v : Fin ac.C.n),
      squeeze e₃ s (M.pt (vmap.getD v.val 0)) = ac.pts CapFrame.vertical s v)
    (htris : checkTrisSameSet (M.capTrisZ (0, 0, 1) cZ) (ac.C.faces.map (mapCapFace vmap)) = true)
    {s : ℝ} (hs : 0 < s) :
    capFaces (squeezed M.vertSet e₃ s) e₃ (s * ((cZ : ℝ) / (M.scale : ℝ))) =
      ac.capFaceFinsets CapFrame.vertical s := by
  classical
  have he3 : ‖e₃‖ = 1 := by simp [e₃]
  have hperm : ((M.capTrisZ (0, 0, 1) cZ).map sortTri).Perm
      ((ac.C.faces.map (mapCapFace vmap)).map sortTri) := by
    have heq : msort leTriNat ((M.capTrisZ (0, 0, 1) cZ).map sortTri) =
        msort leTriNat ((ac.C.faces.map (mapCapFace vmap)).map sortTri) := beq_iff_eq.mp htris
    exact (msort_perm leTriNat _).symm.trans (heq ▸ msort_perm leTriNat _)
  have htf_sort : ∀ t : ℕ × ℕ × ℕ, M.triFinset (sortTri t) = M.triFinset t := by
    intro t; unfold sortTri IntMesh.triFinset
    split_ifs <;> ext x <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto
  rw [capFaces_squeezed he3 hs M.vertSet ((cZ : ℝ) / (M.scale : ℝ))]
  have hcap_eq : capFaces M.vertSet e₃ ((cZ : ℝ) / (M.scale : ℝ)) =
      ((M.capTrisZ (0, 0, 1) cZ).map M.triFinset).toFinset := by
    have h := M.capFaces_eq_of_plane (0, 0, 1) cZ zero_lt_one hstruct hconv
    have htoE3 : (1 : ℝ) • toE3Raw (0, 0, 1) = e₃ := by
      rw [one_smul, E3_ext_iff]; simp [e₃, toE3Raw_zero, toE3Raw_one, toE3Raw_two]
    simpa [htoE3] using h
  rw [hcap_eq]
  ext T
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_map, AsymptoticCap.capFaceFinsets,
    CapComplex.faceFinsets, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨t', ht', heq⟩ := List.mem_map.mp (hperm.subset (List.mem_map_of_mem ht))
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht'
    obtain ⟨fi, hfi, rfl⟩ := List.mem_iff_getElem.mp hf
    refine ⟨⟨fi, hfi⟩, ?_⟩
    have htf : M.triFinset t = M.triFinset (mapCapFace vmap ac.C.faces[fi]) := by
      rw [← htf_sort t, ← htf_sort (mapCapFace vmap ac.C.faces[fi]), heq]
    rw [htf]
    simp only [CapComplex.faceFinset, mapCapFace, IntMesh.triFinset, Finset.image_insert,
      Finset.image_singleton, hmatch]
    rfl
  · rintro ⟨fi, rfl⟩
    have ht'_mem : mapCapFace vmap ac.C.faces[fi] ∈ ac.C.faces.map (mapCapFace vmap) :=
      List.mem_map_of_mem (List.getElem_mem fi.isLt)
    obtain ⟨t, ht, heq⟩ := List.mem_map.mp (hperm.symm.subset (List.mem_map_of_mem ht'_mem))
    refine ⟨M.triFinset t, ⟨t, ht, rfl⟩, ?_⟩
    have htf : M.triFinset t = M.triFinset (mapCapFace vmap ac.C.faces[fi]) := by
      rw [← htf_sort t, ← htf_sort (mapCapFace vmap ac.C.faces[fi]), heq]
    rw [htf]
    simp only [CapComplex.faceFinset, mapCapFace, IntMesh.triFinset, Finset.image_insert,
      Finset.image_singleton, hmatch]

/-- Prove `ac.capFaceFinsets CapFrame.vertical s ⊆ faces (squeezed M.vertSet e₃ s)` for a general
(non-flat-rim) cap embedded on an `IntMesh M`! -/
theorem capFaceFinsets_subset_faces_squeezed (M : IntMesh) (ac : AsymptoticCap) (vmap : List ℕ)
    (hstruct : M.checkStructure = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true)
    (hmatch : ∀ (s : ℝ) (v : Fin ac.C.n),
      squeeze e₃ s (M.pt (vmap.getD v.val 0)) = ac.pts CapFrame.vertical s v)
    (hsub : (ac.C.faces.map (mapCapFace vmap)).all (fun t =>
      M.tris.any (fun t' => sortTri t' == sortTri t)) = true)
    {s : ℝ} (hs : 0 < s) :
    ac.capFaceFinsets CapFrame.vertical s ⊆ faces (squeezed M.vertSet e₃ s) := by
  classical
  have he3 : ‖e₃‖ = 1 := by simp [e₃]
  have htf_sort : ∀ t : ℕ × ℕ × ℕ, M.triFinset (sortTri t) = M.triFinset t := by
    intro t; unfold sortTri IntMesh.triFinset
    split_ifs <;> ext x <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto
  rw [faces_squeezed he3 hs.ne', M.faces_eq_faceFinsets_of_checks hstruct hconv]
  intro T hT
  simp only [AsymptoticCap.capFaceFinsets, CapComplex.faceFinsets, Finset.mem_image,
    Finset.mem_univ, true_and] at hT
  obtain ⟨fi, rfl⟩ := hT
  have hmem := List.all_eq_true.mp hsub (mapCapFace vmap ac.C.faces[fi])
    (List.mem_map_of_mem (List.getElem_mem fi.isLt))
  rw [List.any_eq_true] at hmem
  obtain ⟨t', ht', hsort⟩ := hmem
  rw [Finset.mem_image]
  refine ⟨M.triFinset t', ?_, ?_⟩
  · exact List.mem_toFinset.mpr (List.mem_map_of_mem ht')
  · have htf : M.triFinset t' = M.triFinset (mapCapFace vmap ac.C.faces[fi]) := by
      rw [← htf_sort t', ← htf_sort (mapCapFace vmap ac.C.faces[fi]), beq_iff_eq.mp hsort]
    rw [htf]
    simp only [CapComplex.faceFinset, mapCapFace, IntMesh.triFinset, Finset.image_insert,
      Finset.image_singleton, hmatch]

/-! ## Section 2: Zero-GCD Regular-Tetrahedron Barycentric Cap-0 Checker -/

/-- Zero-GCD conversion from barycentric `RawRat` `(l0, l1, l2)` to anisotropic `(√2, √6)` coords
`(l2 - l1, l0 - 1/3)`. -/
@[expose] def baryToPQRaw (b : RawRat × RawRat × RawRat) : RawRat × RawRat :=
  (RawRat.sub b.2.2 b.2.1, RawRat.sub b.1 (1, 3))

/-- Zero-GCD 2D barycentric determinant `(l1_b - l1_a)(l2_c - l2_a) - (l2_b - l2_a)(l1_c - l1_a)`. -/
@[expose] def baryDet2Raw (a b c : RawRat × RawRat × RawRat) : RawRat :=
  RawRat.sub
    (RawRat.mul (RawRat.sub b.2.1 a.2.1) (RawRat.sub c.2.2 a.2.2))
    (RawRat.mul (RawRat.sub b.2.2 a.2.2) (RawRat.sub c.2.1 a.2.1))

/-- Zero-GCD 3D barycentric-height determinant matching `baryDet3`. -/
@[expose] def baryDet3Raw (a : RawRat × RawRat × RawRat) (za : RawRat)
    (b : RawRat × RawRat × RawRat) (zb : RawRat)
    (c : RawRat × RawRat × RawRat) (zc : RawRat)
    (q : RawRat × RawRat × RawRat) (zq : RawRat) : RawRat :=
  let b1 := RawRat.sub b.2.1 a.2.1; let b2 := RawRat.sub b.2.2 a.2.2; let bz := RawRat.sub zb za
  let c1 := RawRat.sub c.2.1 a.2.1; let c2 := RawRat.sub c.2.2 a.2.2; let cz := RawRat.sub zc za
  let q1 := RawRat.sub q.2.1 a.2.1; let q2 := RawRat.sub q.2.2 a.2.2; let qz := RawRat.sub zq za
  RawRat.add
    (RawRat.sub
      (RawRat.mul b1 (RawRat.sub (RawRat.mul c2 qz) (RawRat.mul cz q2)))
      (RawRat.mul b2 (RawRat.sub (RawRat.mul c1 qz) (RawRat.mul cz q1))))
    (RawRat.mul bz (RawRat.sub (RawRat.mul c1 q2) (RawRat.mul c2 q1)))

/-- Pure-kernel zero-GCD check of all barycentric + strict-concavity hypotheses for
`regTet_asymptotic_counterexample`! -/
@[expose] def checkBaryCap0Raw (C0 : CapComplex) (h3 : 3 < C0.n)
    (baryR : Fin C0.n → RawRat × RawRat × RawRat) (ZR : Fin C0.n → RawRat) : Bool :=
  let denOk := (List.finRange C0.n).all fun v =>
    decide (0 < (baryR v).1.2 ∧ 0 < (baryR v).2.1.2 ∧ 0 < (baryR v).2.2.2 ∧ 0 < (ZR v).2)
  let r0 := baryR ⟨0, by omega⟩; let r1 := baryR ⟨1, by omega⟩; let r2 := baryR ⟨2, by omega⟩
  let rimOk :=
    RawRat.eqB r0.1 (1, 1) && RawRat.eqB r0.2.1 (0, 1) && RawRat.eqB r0.2.2 (0, 1) &&
    RawRat.eqB r1.1 (0, 1) && RawRat.eqB r1.2.1 (1, 1) && RawRat.eqB r1.2.2 (0, 1) &&
    RawRat.eqB r2.1 (0, 1) && RawRat.eqB r2.2.1 (0, 1) && RawRat.eqB r2.2.2 (1, 1) &&
    RawRat.eqB (ZR ⟨0, by omega⟩) (0, 1) &&
    RawRat.eqB (ZR ⟨1, by omega⟩) (0, 1) &&
    RawRat.eqB (ZR ⟨2, by omega⟩) (0, 1)
  let sumOk := (List.finRange C0.n).all fun v =>
    RawRat.eqB (RawRat.add (RawRat.add (baryR v).1 (baryR v).2.1) (baryR v).2.2) (1, 1)
  let intOk := (List.finRange C0.n).all fun v =>
    if v.val < 3 then true
    else (baryR v).1.pos && (baryR v).2.1.pos && (baryR v).2.2.pos && (ZR v).pos
  let injOk := (List.finRange C0.n).all fun u =>
    (List.finRange C0.n).all fun v =>
      if u.val < v.val then
        !(RawRat.eqB (baryR u).1 (baryR v).1 &&
          RawRat.eqB (baryR u).2.1 (baryR v).2.1 &&
          RawRat.eqB (baryR u).2.2 (baryR v).2.2)
      else true
  let ccwOk := (List.finRange C0.faces.length).all fun i =>
    (baryDet2Raw (baryR C0.faces[i].1) (baryR C0.faces[i].2.1) (baryR C0.faces[i].2.2)).pos
  let concOk := (List.finRange C0.faces.length).all fun i =>
    let f := C0.faces[i]
    (List.finRange C0.n).all fun q =>
      if q == f.1 || q == f.2.1 || q == f.2.2 then true
      else (RawRat.neg (baryDet3Raw (baryR f.1) (ZR f.1) (baryR f.2.1) (ZR f.2.1)
        (baryR f.2.2) (ZR f.2.2) (baryR q) (ZR q))).pos
  denOk && rimOk && sumOk && intOk && injOk && ccwOk && concOk

private lemma rawRat_toQ_eq_of_eqB {a b : RawRat} (h : RawRat.eqB a b = true) :
    a.toQ = b.toQ := by
  apply Rat.cast_injective (α := ℝ)
  rw [RawRat.toQ_cast, RawRat.toQ_cast]
  exact RawRat.eqB_sound h

private lemma rawRat_toQ_pos_of_pos {a : RawRat} (h : a.pos = true) : 0 < a.toQ := by
  have hR : (0 : ℝ) < (a.toQ : ℝ) := by rw [RawRat.toQ_cast]; exact RawRat.pos_sound h
  exact_mod_cast hR

private lemma rawRat_toQ_add {a b : RawRat} (ha : 0 < a.2) (hb : 0 < b.2) :
    (RawRat.add a b).toQ = a.toQ + b.toQ := by
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_add, RawRat.toQ_cast, RawRat.toQ_cast, RawRat.toQ_cast]
  exact RawRat.toR_add ha hb

private lemma rawRat_toQ_sub {a b : RawRat} (ha : 0 < a.2) (hb : 0 < b.2) :
    (RawRat.sub a b).toQ = a.toQ - b.toQ := by
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_sub, RawRat.toQ_cast, RawRat.toQ_cast, RawRat.toQ_cast]
  exact RawRat.toR_sub ha hb

private lemma rawRat_toQ_mul (a b : RawRat) : (RawRat.mul a b).toQ = a.toQ * b.toQ := by
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_mul, RawRat.toQ_cast, RawRat.toQ_cast, RawRat.toQ_cast]
  exact RawRat.toR_mul a b

private lemma rawRat_toQ_neg (a : RawRat) : (RawRat.neg a).toQ = -a.toQ := by
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_neg, RawRat.toQ_cast, RawRat.toQ_cast]
  exact RawRat.toR_neg a

/-- Soundness of `checkBaryCap0Raw`: extracts all 11 exact-ℚ geometric hypotheses needed by
`regTet_asymptotic_counterexample`! -/
theorem checkBaryCap0Raw_sound (C0 : CapComplex) (h3 : 3 < C0.n)
    (baryR : Fin C0.n → RawRat × RawRat × RawRat) (ZR : Fin C0.n → RawRat)
    (hchk : checkBaryCap0Raw C0 h3 baryR ZR = true) :
    let baryQ : Fin C0.n → ℚ × ℚ × ℚ := fun v => ((baryR v).1.toQ, (baryR v).2.1.toQ, (baryR v).2.2.toQ)
    let ZQ : Fin C0.n → ℚ := fun v => (ZR v).toQ
    baryQ ⟨0, by omega⟩ = (1, 0, 0) ∧
    baryQ ⟨1, by omega⟩ = (0, 1, 0) ∧
    baryQ ⟨2, by omega⟩ = (0, 0, 1) ∧
    ZQ ⟨0, by omega⟩ = 0 ∧
    ZQ ⟨1, by omega⟩ = 0 ∧
    ZQ ⟨2, by omega⟩ = 0 ∧
    (∀ v : Fin C0.n, (baryQ v).1 + (baryQ v).2.1 + (baryQ v).2.2 = 1) ∧
    (∀ v : Fin C0.n, 3 ≤ v.val → 0 < (baryQ v).1 ∧ 0 < (baryQ v).2.1 ∧ 0 < (baryQ v).2.2 ∧ 0 < ZQ v) ∧
    Function.Injective baryQ ∧
    (∀ i : C0.FaceIdx, 0 < baryDet2 (baryQ C0.faces[i].1) (baryQ C0.faces[i].2.1) (baryQ C0.faces[i].2.2)) ∧
    (∀ i : C0.FaceIdx, ∀ q : Fin C0.n, q ≠ C0.faces[i].1 → q ≠ C0.faces[i].2.1 → q ≠ C0.faces[i].2.2 →
      baryDet3 (baryQ C0.faces[i].1) (ZQ C0.faces[i].1)
               (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1)
               (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2)
               (baryQ q) (ZQ q) < 0) := by
  intro baryQ ZQ
  unfold checkBaryCap0Raw at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hden, hrim⟩, hsum⟩, hint⟩, hinj⟩, hccw⟩, hconc⟩ := hchk
  have hden' : ∀ v : Fin C0.n, 0 < (baryR v).1.2 ∧ 0 < (baryR v).2.1.2 ∧ 0 < (baryR v).2.2.2 ∧ 0 < (ZR v).2 :=
    fun v => hden v (List.mem_finRange v)
  have h01 : RawRat.toQ (0, 1) = (0 : ℚ) := by simp [RawRat.toQ]
  have h11 : RawRat.toQ (1, 1) = (1 : ℚ) := by simp [RawRat.toQ]
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr00, hr01⟩, hr02⟩, hr10⟩, hr11⟩, hr12⟩, hr20⟩, hr21⟩, hr22⟩, hz0⟩, hz1⟩, hz2⟩ := hrim
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Prod.ext ((rawRat_toQ_eq_of_eqB hr00).trans h11)
      (Prod.ext ((rawRat_toQ_eq_of_eqB hr01).trans h01) ((rawRat_toQ_eq_of_eqB hr02).trans h01))
  · exact Prod.ext ((rawRat_toQ_eq_of_eqB hr10).trans h01)
      (Prod.ext ((rawRat_toQ_eq_of_eqB hr11).trans h11) ((rawRat_toQ_eq_of_eqB hr12).trans h01))
  · exact Prod.ext ((rawRat_toQ_eq_of_eqB hr20).trans h01)
      (Prod.ext ((rawRat_toQ_eq_of_eqB hr21).trans h01) ((rawRat_toQ_eq_of_eqB hr22).trans h11))
  · exact (rawRat_toQ_eq_of_eqB hz0).trans h01
  · exact (rawRat_toQ_eq_of_eqB hz1).trans h01
  · exact (rawRat_toQ_eq_of_eqB hz2).trans h01
  · intro v
    have hs := rawRat_toQ_eq_of_eqB (hsum v (List.mem_finRange v))
    rw [rawRat_toQ_add (Nat.mul_pos (hden' v).1 (hden' v).2.1) (hden' v).2.2.1,
      rawRat_toQ_add (hden' v).1 (hden' v).2.1, h11] at hs
    exact hs
  · intro v hv
    have hi := hint v (List.mem_finRange v)
    simp only [Nat.not_lt.mpr hv, ↓reduceIte, Bool.and_eq_true] at hi
    exact ⟨rawRat_toQ_pos_of_pos hi.1.1.1, rawRat_toQ_pos_of_pos hi.1.1.2,
           rawRat_toQ_pos_of_pos hi.1.2, rawRat_toQ_pos_of_pos hi.2⟩
  · intro u v huv
    by_contra hne
    have hneq_pair : ∀ x y : Fin C0.n, x.val < y.val → baryQ x ≠ baryQ y := by
      intro x y hlt heq
      have hne_b := hinj x (List.mem_finRange x) y (List.mem_finRange y)
      simp only [hlt, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff] at hne_b
      have h1 : (baryR x).1.toR = (baryR y).1.toR := by
        rw [← RawRat.toQ_cast, ← RawRat.toQ_cast]
        exact congrArg (fun q : ℚ => (q : ℝ)) (congrArg Prod.fst heq)
      have h2 : (baryR x).2.1.toR = (baryR y).2.1.toR := by
        rw [← RawRat.toQ_cast, ← RawRat.toQ_cast]
        exact congrArg (fun q : ℚ => (q : ℝ)) (congrArg (fun p => p.2.1) heq)
      have h3 : (baryR x).2.2.toR = (baryR y).2.2.toR := by
        rw [← RawRat.toQ_cast, ← RawRat.toQ_cast]
        exact congrArg (fun q : ℚ => (q : ℝ)) (congrArg (fun p => p.2.2) heq)
      have hb1 := RawRat.eqB_complete (hden' x).1 (hden' y).1 h1
      have hb2 := RawRat.eqB_complete (hden' x).2.1 (hden' y).2.1 h2
      have hb3 := RawRat.eqB_complete (hden' x).2.2.1 (hden' y).2.2.1 h3
      rcases hne_b with (h | h) | h <;> simp_all
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hneq_pair u v hlt huv
    · exact hneq_pair v u hgt huv.symm
  · intro i
    have hc := rawRat_toQ_pos_of_pos (hccw i (List.mem_finRange i))
    unfold baryDet2Raw at hc
    have hd := fun v => hden' v
    rw [rawRat_toQ_sub (Nat.mul_pos (Nat.mul_pos (hd _).2.1 (hd _).2.1) (Nat.mul_pos (hd _).2.2.1 (hd _).2.2.1))
          (Nat.mul_pos (Nat.mul_pos (hd _).2.2.1 (hd _).2.2.1) (Nat.mul_pos (hd _).2.1 (hd _).2.1)),
      rawRat_toQ_mul, rawRat_toQ_mul,
      rawRat_toQ_sub (hd _).2.1 (hd _).2.1, rawRat_toQ_sub (hd _).2.2.1 (hd _).2.2.1,
      rawRat_toQ_sub (hd _).2.2.1 (hd _).2.2.1, rawRat_toQ_sub (hd _).2.1 (hd _).2.1] at hc
    exact hc
  · intro i q hq1 hq2 hq3
    have hc := hconc i (List.mem_finRange i) q (List.mem_finRange q)
    have hcond : (q == C0.faces[i].1 || q == C0.faces[i].2.1 || q == C0.faces[i].2.2) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨⟨hq1, hq2⟩, hq3⟩
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hc
    have hpos := rawRat_toQ_pos_of_pos hc
    rw [rawRat_toQ_neg] at hpos
    have hdet_eq : (baryDet3Raw (baryR C0.faces[i].1) (ZR C0.faces[i].1)
        (baryR C0.faces[i].2.1) (ZR C0.faces[i].2.1)
        (baryR C0.faces[i].2.2) (ZR C0.faces[i].2.2)
        (baryR q) (ZR q)).toQ =
      baryDet3 (baryQ C0.faces[i].1) (ZQ C0.faces[i].1)
               (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1)
               (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2)
               (baryQ q) (ZQ q) := by
      have hd := fun v => hden' v
      have hpos_sub : ∀ {x y : RawRat}, 0 < x.2 → 0 < y.2 → 0 < (RawRat.sub x y).2 :=
        fun hx hy => Nat.mul_pos hx hy
      have hpos_mul : ∀ {x y : RawRat}, 0 < x.2 → 0 < y.2 → 0 < (RawRat.mul x y).2 :=
        fun hx hy => Nat.mul_pos hx hy
      unfold baryDet3Raw baryDet3
      dsimp only
      repeat first
        | rw [rawRat_toQ_add (hpos_sub (hpos_mul (hpos_sub (hd _).2.1 (hd _).2.1) (hpos_sub (hpos_mul (hpos_sub (hd _).2.2.1 (hd _).2.2.1) (hpos_sub (hd _).2.2.2 (hd _).2.2.2)) (hpos_mul (hpos_sub (hd _).2.2.2 (hd _).2.2.2) (hpos_sub (hd _).2.2.1 (hd _).2.2.1)))) (hpos_mul (hpos_sub (hd _).2.2.1 (hd _).2.2.1) (hpos_sub (hpos_mul (hpos_sub (hd _).2.1 (hd _).2.1) (hpos_sub (hd _).2.2.2 (hd _).2.2.2)) (hpos_mul (hpos_sub (hd _).2.2.2 (hd _).2.2.2) (hpos_sub (hd _).2.1 (hd _).2.1))))) (hpos_mul (hpos_sub (hd _).2.2.2 (hd _).2.2.2) (hpos_sub (hpos_mul (hpos_sub (hd _).2.1 (hd _).2.1) (hpos_sub (hd _).2.2.1 (hd _).2.2.1)) (hpos_mul (hpos_sub (hd _).2.2.1 (hd _).2.2.1) (hpos_sub (hd _).2.1 (hd _).2.1))))]
        | rw [rawRat_toQ_sub (hpos_mul (hpos_sub (hd _).2.1 (hd _).2.1) (hpos_sub (hpos_mul (hpos_sub (hd _).2.2.1 (hd _).2.2.1) (hpos_sub (hd _).2.2.2 (hd _).2.2.2)) (hpos_mul (hpos_sub (hd _).2.2.2 (hd _).2.2.2) (hpos_sub (hd _).2.2.1 (hd _).2.2.1)))) (hpos_mul (hpos_sub (hd _).2.2.1 (hd _).2.2.1) (hpos_sub (hpos_mul (hpos_sub (hd _).2.1 (hd _).2.1) (hpos_sub (hd _).2.2.2 (hd _).2.2.2)) (hpos_mul (hpos_sub (hd _).2.2.2 (hd _).2.2.2) (hpos_sub (hd _).2.1 (hd _).2.1))))]
        | rw [rawRat_toQ_sub (hpos_mul (hpos_sub (hd _).2.2.1 (hd _).2.2.1) (hpos_sub (hd _).2.2.2 (hd _).2.2.2)) (hpos_mul (hpos_sub (hd _).2.2.2 (hd _).2.2.2) (hpos_sub (hd _).2.2.1 (hd _).2.2.1))]
        | rw [rawRat_toQ_sub (hpos_mul (hpos_sub (hd _).2.1 (hd _).2.1) (hpos_sub (hd _).2.2.2 (hd _).2.2.2)) (hpos_mul (hpos_sub (hd _).2.2.2 (hd _).2.2.2) (hpos_sub (hd _).2.1 (hd _).2.1))]
        | rw [rawRat_toQ_sub (hpos_mul (hpos_sub (hd _).2.1 (hd _).2.1) (hpos_sub (hd _).2.2.1 (hd _).2.2.1)) (hpos_mul (hpos_sub (hd _).2.2.1 (hd _).2.2.1) (hpos_sub (hd _).2.1 (hd _).2.1))]
        | rw [rawRat_toQ_mul]
        | rw [rawRat_toQ_sub (hd _).2.1 (hd _).2.1]
        | rw [rawRat_toQ_sub (hd _).2.2.1 (hd _).2.2.1]
        | rw [rawRat_toQ_sub (hd _).2.2.2 (hd _).2.2.2]
    linarith

/-- Exact equality between `(ofAnisoRatCap 2 6 ... (baryToPQRaw ∘ baryR) ZR).capFaceFinsets regTetFrame0 s`
and `C0.faceFinsets (fun v => regTetCap0Pt (baryQ v) (ZQ v) (s / Real.sqrt 3))`! -/
theorem baryToPQRaw_capFaceFinsets_eq (C0 : CapComplex)
    (baryR : Fin C0.n → RawRat × RawRat × RawRat) (ZR : Fin C0.n → RawRat)
    {hden hdist hpos hfdist hshared hopp}
    (hbden : ∀ v : Fin C0.n, 0 < (baryR v).1.2 ∧ 0 < (baryR v).2.1.2 ∧ 0 < (baryR v).2.2.2)
    (hsum : ∀ v : Fin C0.n, (baryR v).1.toQ + (baryR v).2.1.toQ + (baryR v).2.2.toQ = 1)
    (s : ℝ) :
    (ofAnisoRatCap 2 6 (by decide) (by decide) C0 (fun v => baryToPQRaw (baryR v)) ZR
        hden hdist hpos hfdist hshared hopp).capFaceFinsets regTetFrame0 s =
      C0.faceFinsets (fun v =>
        regTetCap0Pt ((baryR v).1.toQ, (baryR v).2.1.toQ, (baryR v).2.2.toQ) (ZR v).toQ (s / Real.sqrt 3)) := by
  unfold AsymptoticCap.capFaceFinsets
  congr 1
  funext v
  change regTetFrame0.embed s (anisoRawToE2 2 6 (baryToPQRaw (baryR v))) (ZR v).toR =
    regTetCap0Pt ((baryR v).1.toQ, (baryR v).2.1.toQ, (baryR v).2.2.toQ) (ZR v).toQ (s / Real.sqrt 3)
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hpq : anisoRawToE2 2 6 (baryToPQRaw (baryR v)) =
      mkE2 (Real.sqrt 2 * ((baryToPQ ((baryR v).1.toQ, (baryR v).2.1.toQ, (baryR v).2.2.toQ)).1 : ℝ))
           (Real.sqrt 6 * ((baryToPQ ((baryR v).1.toQ, (baryR v).2.1.toQ, (baryR v).2.2.toQ)).2 : ℝ)) := by
    apply e2_ext
    · simp only [anisoRawToE2, baryToPQRaw, baryToPQ, mkE2_apply_zero,
        RawRat.toR_sub (hbden v).2.2 (hbden v).2.1, RawRat.toQ_cast, Rat.cast_sub]
      norm_num
    · simp only [anisoRawToE2, baryToPQRaw, baryToPQ, mkE2_apply_one]
      rw [RawRat.toR_sub (hbden v).1 (show 0 < ((1, 3) : RawRat).2 by decide),
        Rat.cast_sub, RawRat.toQ_cast]
      norm_num [RawRat.toR]
  rw [hpq, ← RawRat.toQ_cast (ZR v)]
  have he := regTetFrame0_embed_eq_cap0Pt ((baryR v).1.toQ, (baryR v).2.1.toQ, (baryR v).2.2.toQ)
    (ZR v).toQ (s / Real.sqrt 3) (hsum v)
  rwa [div_mul_cancel₀ s hs3] at he

/-! ## Section 3: Fast Pure-Integer Center-Radius `EdgeWLo` Verification

Instead of multiplying 200-to-1500-digit exact rational `kapR z` and `PR` inside the triple loop
over `(x, y, z)`, we bound `(PR v).1 * pScale ∈ [px v, px v + 1]`, `(PR v).2 * pScale ∈ [py v, py v + 1]`,
and `kapR v * kapScale ∈ [kap v, kap v + 1]` ONCE per vertex (`O(n)` checks), and then verify
`edgeWLo x y` using pure `Int` arithmetic with ZERO `min`/`max` (no kernel call-by-name blowup!).
-/

@[expose] def checkCoordKapFloor (pScale kapScale : ℕ) (C : CapComplex)
    (PR : Fin C.n → RawRat × RawRat) (kapR : Fin C.n → RawRat)
    (px py kap : Fin C.n → ℤ) : Bool :=
  decide (0 < pScale ∧ 0 < kapScale) &&
  (List.finRange C.n).all fun v =>
    decide (0 < (PR v).1.2 ∧ 0 < (PR v).2.2 ∧ 0 < (kapR v).2) &&
    RawRat.leB (px v, pScale) (PR v).1 && RawRat.leB (PR v).1 (px v + 1, pScale) &&
    RawRat.leB (py v, pScale) (PR v).2 && RawRat.leB (PR v).2 (py v + 1, pScale) &&
    (if C.nRim ≤ v.val then
      RawRat.leB (kap v, kapScale) (kapR v) && RawRat.leB (kapR v) (kap v + 1, kapScale)
     else true)

@[expose] def checkEdgeWLoRowInt (A B edgeScale pScale kapScale : ℕ) (C : CapComplex)
    (px py kap : Fin C.n → ℤ)
    (edgeWLo : Fin C.n → Fin C.n → Option (List ℤ)) (x : Fin C.n) : Bool :=
  let denom : ℤ := Int.ofNat kapScale * Int.ofNat pScale * Int.ofNat pScale
  let esc : ℤ := Int.ofNat edgeScale
  let pxX := px x
  let pyX := py x
  decide (0 < edgeScale) &&
  (List.finRange C.n).all fun y =>
    match edgeWLo x y with
    | none => true
    | some ws =>
      let dxy := px y - pxX
      let ey := py y - pyX
      let adxy : ℤ := Int.ofNat dxy.natAbs
      let aey : ℤ := Int.ofNat ey.natAbs
      (ws.length == C.n) &&
      (List.finRange C.n).all fun z =>
        if z.val < C.nRim || z == x then true
        else
          let dzx := px z - pxX
          let ez := py z - pyX
          let dot0 := Int.ofNat A * (dzx * dxy) + Int.ofNat B * (ez * ey)
          let dotErr := Int.ofNat A * (Int.ofNat dzx.natAbs + adxy + 1) +
            Int.ofNat B * (Int.ofNat ez.natAbs + aey + 1)
          let kz := kap z
          let prodLo := kz * dot0 - (Int.ofNat kz.natAbs + 1) * dotErr - Int.ofNat dot0.natAbs
          decide (ws.getD z.val 0 * denom ≤ prodLo * esc)

@[expose] def checkEdgeWLoSliceInt (A B edgeScale pScale kapScale : ℕ) (C : CapComplex)
    (px py kap : Fin C.n → ℤ)
    (edgeWLo : Fin C.n → Fin C.n → Option (List ℤ)) (xLo xHi : ℕ) : Bool :=
  (List.finRange C.n).all fun x =>
    if xLo ≤ x.val && x.val < xHi then
      checkEdgeWLoRowInt A B edgeScale pScale kapScale C px py kap edgeWLo x
    else true

private lemma abs_mul_pert_le {a0 b0 δa δb : ℝ} (ha : |δa| ≤ 1) (hb : |δb| ≤ 1) :
    |(a0 + δa) * (b0 + δb) - a0 * b0| ≤ |a0| + |b0| + 1 := by
  have heq : (a0 + δa) * (b0 + δb) - a0 * b0 = a0 * δb + δa * b0 + δa * δb := by ring
  rw [heq]
  calc |a0 * δb + δa * b0 + δa * δb|
      ≤ |a0 * δb + δa * b0| + |δa * δb| := abs_add_le _ _
    _ ≤ (|a0 * δb| + |δa * b0|) + |δa * δb| := by linarith [abs_add_le (a0 * δb) (δa * b0)]
    _ = |a0| * |δb| + |δa| * |b0| + |δa| * |δb| := by simp only [abs_mul]
    _ ≤ |a0| * 1 + 1 * |b0| + 1 * 1 := by
        have h1 : |a0| * |δb| ≤ |a0| * 1 := mul_le_mul_of_nonneg_left hb (abs_nonneg a0)
        have h2 : |δa| * |b0| ≤ 1 * |b0| := mul_le_mul_of_nonneg_right ha (abs_nonneg b0)
        have h3 : |δa| * |δb| ≤ 1 * 1 := mul_le_mul ha hb (abs_nonneg δb) zero_le_one
        linarith
    _ = |a0| + |b0| + 1 := by ring

theorem checkEdgeWLoSliceInt_sound {A B edgeScale pScale kapScale : ℕ} {C : CapComplex}
    {PR : Fin C.n → RawRat × RawRat} {kapR : Fin C.n → RawRat}
    {px py kap : Fin C.n → ℤ}
    {edgeWLo : Fin C.n → Fin C.n → Option (List ℤ)}
    (hbnd : checkCoordKapFloor pScale kapScale C PR kapR px py kap = true)
    (xLo xHi : ℕ)
    (hslice : checkEdgeWLoSliceInt A B edgeScale pScale kapScale C px py kap edgeWLo xLo xHi = true) :
    ∀ (x y : Fin C.n) (ws : List ℤ),
      xLo ≤ x.val → x.val < xHi → edgeWLo x y = some ws →
      ws.length = C.n ∧
      ∀ z : Fin C.n, C.nRim ≤ z.val → z ≠ x →
        RawRat.leB (ws.getD z.val 0, edgeScale)
          (RawRat.mul (kapR z) (dot2AnisoRaw A B (sub2Raw (PR z) (PR x)) (sub2Raw (PR y) (PR x)))) = true := by
  unfold checkCoordKapFloor at hbnd
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hbnd
  obtain ⟨⟨hpPos, hkPos⟩, hvb⟩ := hbnd
  have hpR : (0 : ℝ) < (pScale : ℝ) := Nat.cast_pos.mpr hpPos
  have hkR : (0 : ℝ) < (kapScale : ℝ) := Nat.cast_pos.mpr hkPos
  have hvb' : ∀ v : Fin C.n,
      (0 < (PR v).1.2 ∧ 0 < (PR v).2.2 ∧ 0 < (kapR v).2) ∧
      ((px v : ℝ) ≤ (PR v).1.toR * (pScale : ℝ) ∧ (PR v).1.toR * (pScale : ℝ) ≤ (px v : ℝ) + 1) ∧
      ((py v : ℝ) ≤ (PR v).2.toR * (pScale : ℝ) ∧ (PR v).2.toR * (pScale : ℝ) ≤ (py v : ℝ) + 1) ∧
      (C.nRim ≤ v.val → (kap v : ℝ) ≤ (kapR v).toR * (kapScale : ℝ) ∧ (kapR v).toR * (kapScale : ℝ) ≤ (kap v : ℝ) + 1) := by
    intro v
    have h := hvb v (List.mem_finRange v)
    obtain ⟨⟨⟨⟨⟨hden, hx1⟩, hx2⟩, hy1⟩, hy2⟩, hk⟩ := h
    have hx1' := RawRat.leB_sound hx1
    have hx2' := RawRat.leB_sound hx2
    have hy1' := RawRat.leB_sound hy1
    have hy2' := RawRat.leB_sound hy2
    simp only [RawRat.toR, Int.cast_add, Int.cast_one] at hx1' hx2' hy1' hy2'
    refine ⟨hden, ⟨(div_le_iff₀ hpR).mp hx1', (le_div_iff₀ hpR).mp hx2'⟩,
      ⟨(div_le_iff₀ hpR).mp hy1', (le_div_iff₀ hpR).mp hy2'⟩, fun hv => ?_⟩
    simp only [hv, ↓reduceIte, Bool.and_eq_true] at hk
    have hk1' := RawRat.leB_sound hk.1
    have hk2' := RawRat.leB_sound hk.2
    simp only [RawRat.toR, Int.cast_add, Int.cast_one] at hk1' hk2'
    exact ⟨(div_le_iff₀ hkR).mp hk1', (le_div_iff₀ hkR).mp hk2'⟩
  intro x y ws hx1 hx2 hxy
  unfold checkEdgeWLoSliceInt at hslice
  have hx := List.all_eq_true.mp hslice x (List.mem_finRange x)
  simp only [Bool.and_eq_true, decide_eq_true_eq, hx1, hx2, and_self, ↓reduceIte] at hx
  unfold checkEdgeWLoRowInt at hx
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hx
  obtain ⟨hescPos, hyall⟩ := hx
  have hescR : (0 : ℝ) < (edgeScale : ℝ) := Nat.cast_pos.mpr hescPos
  have hy := hyall y (List.mem_finRange y)
  rw [hxy] at hy
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hy
  refine ⟨hy.1, fun z hz_int hz_ne => ?_⟩
  have hz := hy.2 z (List.mem_finRange z)
  have hcondz : (decide (z.val < C.nRim) || z == x) = false := by
    simp [Nat.not_lt.mpr hz_int, hz_ne]
  simp only [hcondz, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hz
  have hden_sub : ∀ {a b : RawRat}, 0 < a.2 → 0 < b.2 → 0 < (RawRat.sub a b).2 :=
    fun ha hb => Nat.mul_pos ha hb
  have hdot_den : 0 < (dot2AnisoRaw A B (sub2Raw (PR z) (PR x)) (sub2Raw (PR y) (PR x))).2 := by
    unfold dot2AnisoRaw
    exact Nat.mul_pos
      (Nat.mul_pos Nat.zero_lt_one (Nat.mul_pos (hden_sub (hvb' z).1.1 (hvb' x).1.1) (hden_sub (hvb' y).1.1 (hvb' x).1.1)))
      (Nat.mul_pos Nat.zero_lt_one (Nat.mul_pos (hden_sub (hvb' z).1.2.1 (hvb' x).1.2.1) (hden_sub (hvb' y).1.2.1 (hvb' x).1.2.1)))
  apply RawRat.leB_complete hescPos (Nat.mul_pos (hvb' z).1.2.2 hdot_den)
  have hnatAbs_cast : ∀ m : ℤ, ((Int.ofNat m.natAbs : ℤ) : ℝ) = |(m : ℝ)| := by
    intro m; rw [Int.ofNat_eq_natCast, Int.cast_natCast, ← Int.cast_abs]; simp
  set δzx : ℝ := ((PR z).1.toR - (PR x).1.toR) * (pScale : ℝ) - ((px z - px x : ℤ) : ℝ)
  set δxy : ℝ := ((PR y).1.toR - (PR x).1.toR) * (pScale : ℝ) - ((px y - px x : ℤ) : ℝ)
  set ηzx : ℝ := ((PR z).2.toR - (PR x).2.toR) * (pScale : ℝ) - ((py z - py x : ℤ) : ℝ)
  set ηxy : ℝ := ((PR y).2.toR - (PR x).2.toR) * (pScale : ℝ) - ((py y - py x : ℤ) : ℝ)
  have hδzx : |δzx| ≤ 1 := abs_le.mpr (by dsimp only [δzx]; push_cast; constructor <;> linarith [(hvb' z).2.1.1, (hvb' z).2.1.2, (hvb' x).2.1.1, (hvb' x).2.1.2])
  have hδxy : |δxy| ≤ 1 := abs_le.mpr (by dsimp only [δxy]; push_cast; constructor <;> linarith [(hvb' y).2.1.1, (hvb' y).2.1.2, (hvb' x).2.1.1, (hvb' x).2.1.2])
  have hηzx : |ηzx| ≤ 1 := abs_le.mpr (by dsimp only [ηzx]; push_cast; constructor <;> linarith [(hvb' z).2.2.1.1, (hvb' z).2.2.1.2, (hvb' x).2.2.1.1, (hvb' x).2.2.1.2])
  have hηxy : |ηxy| ≤ 1 := abs_le.mpr (by dsimp only [ηxy]; push_cast; constructor <;> linarith [(hvb' y).2.2.1.1, (hvb' y).2.2.1.2, (hvb' x).2.2.1.1, (hvb' x).2.2.1.2])
  have hdot_eq : (dot2AnisoRaw A B (sub2Raw (PR z) (PR x)) (sub2Raw (PR y) (PR x))).toR =
      (A : ℝ) * (((PR z).1.toR - (PR x).1.toR) * ((PR y).1.toR - (PR x).1.toR)) +
      (B : ℝ) * (((PR z).2.toR - (PR x).2.toR) * ((PR y).2.toR - (PR x).2.toR)) := by
    rw [dot2AnisoRaw_toR A B (hden_sub (hvb' z).1.1 (hvb' x).1.1) (hden_sub (hvb' z).1.2.1 (hvb' x).1.2.1)
      (hden_sub (hvb' y).1.1 (hvb' x).1.1) (hden_sub (hvb' y).1.2.1 (hvb' x).1.2.1)]
    simp only [sub2Raw, RawRat.toR_sub (hvb' _).1.1 (hvb' _).1.1, RawRat.toR_sub (hvb' _).1.2.1 (hvb' _).1.2.1]
    ring
  set dotReal := (dot2AnisoRaw A B (sub2Raw (PR z) (PR x)) (sub2Raw (PR y) (PR x))).toR
  set dot0Z : ℤ := Int.ofNat A * ((px z - px x) * (px y - px x)) + Int.ofNat B * ((py z - py x) * (py y - py x))
  set dotErrZ : ℤ := Int.ofNat A * (Int.ofNat (px z - px x).natAbs + Int.ofNat (px y - px x).natAbs + 1) +
    Int.ofNat B * (Int.ofNat (py z - py x).natAbs + Int.ofNat (py y - py x).natAbs + 1)
  set δd : ℝ := dotReal * ((pScale : ℝ) * (pScale : ℝ)) - (dot0Z : ℝ)
  have hδd : |δd| ≤ (dotErrZ : ℝ) := by
    set ex : ℝ := (((px z - px x : ℤ) : ℝ) + δzx) * (((px y - px x : ℤ) : ℝ) + δxy) -
      ((px z - px x : ℤ) : ℝ) * ((px y - px x : ℤ) : ℝ)
    set ey : ℝ := (((py z - py x : ℤ) : ℝ) + ηzx) * (((py y - py x : ℤ) : ℝ) + ηxy) -
      ((py z - py x : ℤ) : ℝ) * ((py y - py x : ℤ) : ℝ)
    have hdiff : δd = (A : ℝ) * ex + (B : ℝ) * ey := by
      dsimp only [δd, dot0Z, ex, ey, δzx, δxy, ηzx, ηxy]
      rw [hdot_eq]; push_cast; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; ring
    rw [hdiff]
    have hA0 : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
    have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    have hx_err : |ex| ≤ |((px z - px x : ℤ) : ℝ)| + |((px y - px x : ℤ) : ℝ)| + 1 :=
      abs_mul_pert_le hδzx hδxy
    have hy_err : |ey| ≤ |((py z - py x : ℤ) : ℝ)| + |((py y - py x : ℤ) : ℝ)| + 1 :=
      abs_mul_pert_le hηzx hηxy
    have h1 := mul_le_mul_of_nonneg_left hx_err hA0
    have h2 := mul_le_mul_of_nonneg_left hy_err hB0
    have herr_cast : (dotErrZ : ℝ) =
        (A : ℝ) * (|((px z - px x : ℤ) : ℝ)| + |((px y - px x : ℤ) : ℝ)| + 1) +
        (B : ℝ) * (|((py z - py x : ℤ) : ℝ)| + |((py y - py x : ℤ) : ℝ)| + 1) := by
      dsimp only [dotErrZ]; push_cast
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; simp
    rw [herr_cast]
    calc |(A : ℝ) * ex + (B : ℝ) * ey|
        ≤ |(A : ℝ) * ex| + |(B : ℝ) * ey| := abs_add_le _ _
      _ = (A : ℝ) * |ex| + (B : ℝ) * |ey| := by rw [abs_mul, abs_mul, abs_of_nonneg hA0, abs_of_nonneg hB0]
      _ ≤ _ := by linarith
  have hk_bnd := (hvb' z).2.2.2 hz_int
  set δk : ℝ := (kapR z).toR * (kapScale : ℝ) - (kap z : ℝ)
  have hδk0 : 0 ≤ δk := by dsimp only [δk]; linarith [hk_bnd.1]
  have hδk1 : δk ≤ 1 := by dsimp only [δk]; linarith [hk_bnd.2]
  have hδk_abs : |δk| ≤ 1 := abs_le.mpr ⟨by linarith, hδk1⟩
  set prodLoZ : ℤ := kap z * dot0Z - (Int.ofNat (kap z).natAbs + 1) * dotErrZ - Int.ofNat dot0Z.natAbs
  have hprod_ge : (prodLoZ : ℝ) ≤ ((kapR z).toR * (kapScale : ℝ)) * (dotReal * ((pScale : ℝ) * (pScale : ℝ))) := by
    have hfac : ((kapR z).toR * (kapScale : ℝ)) * (dotReal * ((pScale : ℝ) * (pScale : ℝ))) -
        (kap z : ℝ) * (dot0Z : ℝ) = (kap z : ℝ) * δd + δk * (dot0Z : ℝ) + δk * δd := by
      dsimp only [δk, δd]; ring
    have h1 : -( |(kap z : ℝ)| * (dotErrZ : ℝ) ) ≤ (kap z : ℝ) * δd := by
      have habs : |(kap z : ℝ) * δd| ≤ |(kap z : ℝ)| * (dotErrZ : ℝ) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hδd (abs_nonneg _)
      exact (abs_le.mp habs).1
    have h2 : -|(dot0Z : ℝ)| ≤ δk * (dot0Z : ℝ) := by
      have habs : |δk * (dot0Z : ℝ)| ≤ 1 * |(dot0Z : ℝ)| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hδk_abs (abs_nonneg _)
      linarith [(abs_le.mp habs).1]
    have h3 : -(dotErrZ : ℝ) ≤ δk * δd := by
      have habs : |δk * δd| ≤ 1 * (dotErrZ : ℝ) := by
        rw [abs_mul]; exact mul_le_mul hδk_abs hδd (abs_nonneg _) zero_le_one
      linarith [(abs_le.mp habs).1]
    have hcast : (prodLoZ : ℝ) = (kap z : ℝ) * (dot0Z : ℝ) - (|(kap z : ℝ)| + 1) * (dotErrZ : ℝ) - |(dot0Z : ℝ)| := by
      dsimp only [prodLoZ]; push_cast; rw [hnatAbs_cast, hnatAbs_cast]
    rw [hcast]; linarith
  have hzR : ((ws.getD z.val 0 : ℤ) : ℝ) * ((kapScale : ℝ) * (pScale : ℝ) * (pScale : ℝ)) ≤
      (prodLoZ : ℝ) * (edgeScale : ℝ) := by
    have : ((ws.getD z.val 0 * (Int.ofNat kapScale * Int.ofNat pScale * Int.ofNat pScale) : ℤ) : ℝ) ≤
        ((prodLoZ * Int.ofNat edgeScale : ℤ) : ℝ) := by
      exact_mod_cast hz
    simpa [Int.ofNat_eq_natCast] using this
  have hdenom_pos : (0 : ℝ) < (kapScale : ℝ) * (pScale : ℝ) * (pScale : ℝ) :=
    mul_pos (mul_pos hkR hpR) hpR
  rw [RawRat.toR_mul]
  change ((ws.getD z.val 0 : ℤ) : ℝ) / (edgeScale : ℝ) ≤ (kapR z).toR * dotReal
  rw [div_le_iff₀ hescR]
  have hprod_eq : ((kapR z).toR * (kapScale : ℝ)) * (dotReal * ((pScale : ℝ) * (pScale : ℝ))) =
      ((kapR z).toR * dotReal) * ((kapScale : ℝ) * (pScale : ℝ) * (pScale : ℝ)) := by ring
  rw [hprod_eq] at hprod_ge
  have hcomb : ((ws.getD z.val 0 : ℤ) : ℝ) * ((kapScale : ℝ) * (pScale : ℝ) * (pScale : ℝ)) ≤
      ((kapR z).toR * dotReal * (edgeScale : ℝ)) * ((kapScale : ℝ) * (pScale : ℝ) * (pScale : ℝ)) := by
    calc ((ws.getD z.val 0 : ℤ) : ℝ) * ((kapScale : ℝ) * (pScale : ℝ) * (pScale : ℝ))
        ≤ (prodLoZ : ℝ) * (edgeScale : ℝ) := hzR
      _ ≤ (((kapR z).toR * dotReal) * ((kapScale : ℝ) * (pScale : ℝ) * (pScale : ℝ))) * (edgeScale : ℝ) :=
          mul_le_mul_of_nonneg_right hprod_ge (le_of_lt hescR)
      _ = ((kapR z).toR * dotReal * (edgeScale : ℝ)) * ((kapScale : ℝ) * (pScale : ℝ) * (pScale : ℝ)) := by ring
  exact le_of_mul_le_mul_right hcomb hdenom_pos

end Durer.AsymptoticCapBridge

end
