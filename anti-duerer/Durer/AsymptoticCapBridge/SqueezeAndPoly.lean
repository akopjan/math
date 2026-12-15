module

public import Durer.Defs
public import Durer.Polytope
public import Durer.Forest
public import Durer.AsymptoticOverlap
public import Durer.Finite3DCapBridge.TetCongruence

import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-!
# Squeeze Invariance, `msort` Strict-Sortedness, and 4-Cap Asymptotic Polytope Bridges

Provides three reusable geometric engines for asymptotic Dürer counterexamples:
1. **Exact `squeeze u s` Invariance:** For any unit vector `u` and `s > 0`, `squeeze u s` is a
   self-adjoint invertible linear homeomorphism (`⟪squeeze u s⁻¹ ν, squeeze u s x⟫ = ⟪ν, x⟫`),
   preserving `IsTriangulatedPolytope`, `faces`, `IsCap`, `capFaces`, `card`, `MinVertexDegreeGE`,
   and `IsRationalPolytope` (along `e₃` for rational `s`).
2. **`msort` Strict-Sortedness Lemma:** `isStrictlySorted ltVec3Z (msort leVec3Z l) = true`
   whenever `l.Nodup`, allowing analytical `IntMesh` families to invoke `IntMesh.isTriangulatedPolytope_of_checks`
   directly.
3. **4-Cap Shallow Vertical-Squeeze Bridge** (`shallow_four_cap_no_isNet_squeezed` &
   `not_strongFlatDurer_of_no_isNet`) and **4-Cap Regular Tetrahedron `h → 0⁺` Family Bridge**
   (`regTet_asymptotic_counterexample`).
-/

namespace Durer.AsymptoticCapBridge

open Durer Durer.Asymptotic Durer.Finite3D Durer.Finite3DCapBridge

/-! ## Section 1: Exact `squeeze u s` Invariance Theorems -/

section SqueezeInvariance

variable {u : E3}

lemma inner_u_self (hu : ‖u‖ = 1) : inner ℝ u u = 1 := by
  rw [real_inner_self_eq_norm_sq, hu]; norm_num

lemma inner_u_squeeze (hu : ‖u‖ = 1) (s : ℝ) (x : E3) :
    inner ℝ u (squeeze u s x) = s * inner ℝ u x := by
  unfold squeeze
  rw [inner_sub_right, real_inner_smul_right, inner_u_self hu]
  ring

lemma squeeze_comp_inv (hu : ‖u‖ = 1) {s : ℝ} (hs : s ≠ 0) (x : E3) :
    squeeze u s (squeeze u s⁻¹ x) = x := by
  unfold squeeze
  rw [inner_sub_right, real_inner_smul_right, inner_u_self hu]
  have hcoef : (1 - s⁻¹) * inner ℝ u x + (1 - s) * (inner ℝ u x - (1 - s⁻¹) * inner ℝ u x * 1) = 0 := by
    field_simp [hs]; ring
  calc x - ((1 - s⁻¹) * inner ℝ u x) • u -
        ((1 - s) * (inner ℝ u x - (1 - s⁻¹) * inner ℝ u x * 1)) • u
      = x - (((1 - s⁻¹) * inner ℝ u x) +
        ((1 - s) * (inner ℝ u x - (1 - s⁻¹) * inner ℝ u x * 1))) • u := by
          rw [add_smul, sub_sub]
    _ = x - (0 : ℝ) • u := by rw [hcoef]
    _ = x := by simp

lemma squeeze_inv_comp (hu : ‖u‖ = 1) {s : ℝ} (hs : s ≠ 0) (x : E3) :
    squeeze u s⁻¹ (squeeze u s x) = x := by
  have h := squeeze_comp_inv hu (inv_ne_zero hs) x
  simpa only [inv_inv] using h

lemma squeeze_injective (hu : ‖u‖ = 1) {s : ℝ} (hs : s ≠ 0) :
    Function.Injective (squeeze u s) :=
  Function.LeftInverse.injective (squeeze_inv_comp hu hs)

lemma squeeze_selfAdjoint (hu : ‖u‖ = 1) {s : ℝ} (hs : s ≠ 0) (ν x : E3) :
    inner ℝ (squeeze u s⁻¹ ν) (squeeze u s x) = inner ℝ ν x := by
  unfold squeeze
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    inner_u_self hu]
  have h1 : inner ℝ ν u = inner ℝ u ν := real_inner_comm u ν
  rw [h1]
  field_simp [hs]
  ring

lemma squeeze_add (s : ℝ) (x y : E3) :
    squeeze u s (x + y) = squeeze u s x + squeeze u s y := by
  unfold squeeze
  rw [inner_add_right, mul_add, add_smul]
  abel

lemma squeeze_smul (s c : ℝ) (x : E3) :
    squeeze u s (c • x) = c • squeeze u s x := by
  unfold squeeze
  rw [real_inner_smul_right, smul_sub, smul_smul]
  congr 2; ring

/-- `squeeze u s` as a linear equivalence `E3 ≃ₗ[ℝ] E3` for `s ≠ 0`. -/
@[expose] noncomputable def squeezeLinearEquiv (hu : ‖u‖ = 1) {s : ℝ} (hs : s ≠ 0) :
    E3 ≃ₗ[ℝ] E3 where
  toFun := squeeze u s
  invFun := squeeze u s⁻¹
  map_add' := squeeze_add s
  map_smul' := fun c x => by simp [squeeze_smul]
  left_inv := squeeze_inv_comp hu hs
  right_inv := squeeze_comp_inv hu hs

lemma continuous_squeeze (s : ℝ) : Continuous (squeeze u s) := by
  unfold squeeze
  fun_prop

/-- `squeeze u s` as a homeomorphism `E3 ≃ₜ E3` for `s ≠ 0`. -/
@[expose] noncomputable def squeezeHomeo (hu : ‖u‖ = 1) {s : ℝ} (hs : s ≠ 0) :
    E3 ≃ₜ E3 where
  toFun := squeeze u s
  invFun := squeeze u s⁻¹
  left_inv := squeeze_inv_comp hu hs
  right_inv := squeeze_comp_inv hu hs
  continuous_toFun := continuous_squeeze s
  continuous_invFun := continuous_squeeze s⁻¹

lemma squeezeHomeo_apply (hu : ‖u‖ = 1) {s : ℝ} (hs : s ≠ 0) (x : E3) :
    squeezeHomeo hu hs x = squeeze u s x := rfl

lemma convexHull_image_squeeze (hu : ‖u‖ = 1) {s : ℝ} (hs : s ≠ 0) (A : Set E3) :
    convexHull ℝ (squeeze u s '' A) = squeeze u s '' convexHull ℝ A :=
  ((squeezeLinearEquiv hu hs).toLinearMap.image_convexHull A).symm

lemma convexHull_finset_image_squeeze (hu : ‖u‖ = 1) {s : ℝ} (hs : s ≠ 0) (A : Finset E3) :
    convexHull ℝ ((A.image (squeeze u s) : Finset E3) : Set E3) =
      squeeze u s '' convexHull ℝ (A : Set E3) := by
  classical
  rw [Finset.coe_image]
  exact convexHull_image_squeeze hu hs (A : Set E3)

open Classical in
lemma isFace_squeezed_iff (hu : ‖u‖ = 1) {s : ℝ} (hs : s ≠ 0) (S T : Finset E3) :
    IsFace (squeezed S u s) (T.image (squeeze u s)) ↔ IsFace S T := by
  have hinj := squeeze_injective hu hs
  unfold IsFace squeezed
  constructor
  · rintro ⟨hsub, hcard, ν, c, heq, hlt⟩
    refine ⟨?_, ?_, squeeze u s ν, c, ?_, ?_⟩
    · intro p hp
      have hp' := hsub (Finset.mem_image_of_mem _ hp)
      obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hp'
      rwa [hinj hqp] at hq
    · rwa [Finset.card_image_of_injective _ hinj] at hcard
    · intro p hp
      have h1 : inner ℝ (squeeze u s ν) p = inner ℝ ν (squeeze u s p) := by
        have := squeeze_selfAdjoint hu (inv_ne_zero hs) ν (squeeze u s p)
        simpa [squeeze_inv_comp hu hs] using this
      rw [h1]
      exact heq _ (Finset.mem_image_of_mem _ hp)
    · intro p hp hpT
      have h1 : inner ℝ (squeeze u s ν) p = inner ℝ ν (squeeze u s p) := by
        have := squeeze_selfAdjoint hu (inv_ne_zero hs) ν (squeeze u s p)
        simpa [squeeze_inv_comp hu hs] using this
      rw [h1]
      apply hlt _ (Finset.mem_image_of_mem _ hp)
      intro hmem
      obtain ⟨q, hqT, hqp⟩ := Finset.mem_image.mp hmem
      exact hpT (hinj hqp ▸ hqT)
  · rintro ⟨hsub, hcard, ν, c, heq, hlt⟩
    refine ⟨Finset.image_subset_image hsub, ?_, squeeze u s⁻¹ ν, c, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj]; exact hcard
    · intro p hp
      obtain ⟨q, hqT, rfl⟩ := Finset.mem_image.mp hp
      rw [squeeze_selfAdjoint hu hs]
      exact heq q hqT
    · intro p hp hpT
      obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hp
      have hqnot : q ∉ T := fun hq => hpT (Finset.mem_image_of_mem _ hq)
      rw [squeeze_selfAdjoint hu hs]
      exact hlt q hqS hqnot

open Classical in
theorem faces_squeezed (hu : ‖u‖ = 1) {s : ℝ} (hs : s ≠ 0) (S : Finset E3) :
    faces (squeezed S u s) = (faces S).image (Finset.image (squeeze u s)) := by
  ext T'
  simp only [faces, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
  constructor
  · rintro ⟨hsub, hface⟩
    let T := T'.image (squeeze u s⁻¹)
    have hT_img : T.image (squeeze u s) = T' := by
      ext x
      simp only [T, Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        rwa [squeeze_comp_inv hu hs]
      · intro hx
        exact ⟨squeeze u s⁻¹ x, ⟨x, hx, rfl⟩, squeeze_comp_inv hu hs x⟩
    have hface' : IsFace S T := by
      rw [← isFace_squeezed_iff hu hs, hT_img]; exact hface
    exact ⟨T, ⟨hface'.1, hface'⟩, hT_img⟩
  · rintro ⟨T, ⟨hsub, hface⟩, rfl⟩
    exact ⟨Finset.image_subset_image hsub, (isFace_squeezed_iff hu hs S T).mpr hface⟩

open Classical in
theorem isTriangulatedPolytope_squeezed (hu : ‖u‖ = 1) {s : ℝ} (hs : s ≠ 0)
    {S : Finset E3} (hpoly : IsTriangulatedPolytope S) :
    IsTriangulatedPolytope (squeezed S u s) := by
  have hinj := squeeze_injective hu hs
  let H := squeezeHomeo hu hs
  have hconv : convexHull ℝ (squeezed S u s : Set E3) = H '' convexHull ℝ (S : Set E3) :=
    convexHull_finset_image_squeeze hu hs S
  refine ⟨?_, ?_, ?_⟩
  · intro p' hp'
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hp'
    have hex := hpoly.1 p hpS
    rw [hconv]
    refine ⟨⟨p, hex.1, rfl⟩, ?_⟩
    rintro x₁ ⟨y₁, hy₁, rfl⟩ x₂ ⟨y₂, hy₂, rfl⟩ hmem
    have hopen : p ∈ openSegment ℝ y₁ y₂ := by
      rcases hmem with ⟨a, b, ha, hb, hab, heq⟩
      refine ⟨a, b, ha, hb, hab, hinj ?_⟩
      rw [squeeze_add, squeeze_smul, squeeze_smul]
      exact heq
    have h12 := hex.2 hy₁ hy₂ hopen
    exact congrArg H h12
  · rw [hconv, ← H.image_interior]
    exact hpoly.2.1.image H
  · intro x' hx'
    rw [hconv, ← H.image_frontier] at hx'
    obtain ⟨x, hx_front, rfl⟩ := hx'
    obtain ⟨T, hT_face, hxT⟩ := hpoly.2.2 x hx_front
    refine ⟨T.image (squeeze u s), (isFace_squeezed_iff hu hs S T).mpr hT_face, ?_⟩
    rw [convexHull_finset_image_squeeze hu hs T]
    exact ⟨x, hxT, rfl⟩

open Classical in
theorem card_squeezed (hu : ‖u‖ = 1) {s : ℝ} (hs : s ≠ 0) (S : Finset E3) :
    (squeezed S u s).card = S.card :=
  Finset.card_image_of_injective S (squeeze_injective hu hs)

open Classical in
theorem card_faces_squeezed (hu : ‖u‖ = 1) {s : ℝ} (hs : s ≠ 0) (S : Finset E3) :
    (faces (squeezed S u s)).card = (faces S).card := by
  rw [faces_squeezed hu hs]
  apply Finset.card_image_of_injective
  intro A B hAB
  ext x
  have h := Finset.ext_iff.mp hAB (squeeze u s x)
  simp only [Finset.mem_image, (squeeze_injective hu hs).eq_iff, exists_eq_right] at h
  exact h

open Classical in
theorem minVertexDegreeGE_squeezed (hu : ‖u‖ = 1) {s : ℝ} (hs : s ≠ 0)
    {S : Finset E3} {d : ℕ} (hdeg : MinVertexDegreeGE S d) :
    MinVertexDegreeGE (squeezed S u s) d := by
  have hinj := squeeze_injective hu hs
  have himg_inj : Function.Injective (Finset.image (squeeze u s)) := by
    intro A B hAB
    ext x
    have h := Finset.ext_iff.mp hAB (squeeze u s x)
    simp only [Finset.mem_image, hinj.eq_iff, exists_eq_right] at h
    exact h
  intro p' hp'
  obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hp'
  have hfilt : (faces (squeezed S u s)).filter (fun T' => squeeze u s p ∈ T') =
      ((faces S).filter (fun T => p ∈ T)).image (Finset.image (squeeze u s)) := by
    rw [faces_squeezed hu hs]
    ext T'
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨T, hT, rfl⟩, hpT⟩
      obtain ⟨q, hqT, hqp⟩ := Finset.mem_image.mp hpT
      exact ⟨T, ⟨hT, hinj hqp ▸ hqT⟩, rfl⟩
    · rintro ⟨T, ⟨hT, hpT⟩, rfl⟩
      exact ⟨⟨T, hT, rfl⟩, Finset.mem_image_of_mem _ hpT⟩
  rw [hfilt, Finset.card_image_of_injective _ himg_inj]
  exact hdeg p hpS

open Classical in
theorem capFaces_squeezed (hu : ‖u‖ = 1) {s : ℝ} (hs : 0 < s) (S : Finset E3) (c : ℝ) :
    capFaces (squeezed S u s) u (s * c) = (capFaces S u c).image (Finset.image (squeeze u s)) := by
  ext T'
  simp only [capFaces, faces_squeezed hu hs.ne', Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨T, hT, rfl⟩, hall⟩
    refine ⟨T, ⟨hT, fun p hp => ?_⟩, rfl⟩
    have h1 := hall (squeeze u s p) (Finset.mem_image_of_mem _ hp)
    rw [inner_u_squeeze hu s p] at h1
    exact (mul_le_mul_iff_right₀ hs).mp h1
  · rintro ⟨T, ⟨hT, hall⟩, rfl⟩
    refine ⟨⟨T, hT, rfl⟩, fun p' hp' => ?_⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    rw [inner_u_squeeze hu s p]
    exact mul_le_mul_of_nonneg_left (hall p hp) hs.le

open Classical in
theorem isCap_squeezed (hu : ‖u‖ = 1) {s : ℝ} (hs : 0 < s)
    {S : Finset E3} {c : ℝ} (hcap : IsCap S u c) :
    IsCap (squeezed S u s) u (s * c) := by
  let H := squeezeHomeo hu hs.ne'
  have hconv : convexHull ℝ (squeezed S u s : Set E3) = H '' convexHull ℝ (S : Set E3) :=
    convexHull_finset_image_squeeze hu hs.ne' S
  unfold IsCap at hcap ⊢
  rw [hconv, ← H.image_frontier, capFaces_squeezed hu hs S c]
  ext x'
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨⟨x, hx_front, rfl⟩, hle⟩
    have hxc : c ≤ inner ℝ u x := by
      have h1 : s * c ≤ s * inner ℝ u x := by
        change s * c ≤ inner ℝ u (squeeze u s x) at hle
        rwa [inner_u_squeeze hu s x] at hle
      exact (mul_le_mul_iff_right₀ hs).mp h1
    have hx_rhs : x ∈ ⋃ T ∈ capFaces S u c, convexHull ℝ (T : Set E3) :=
      hcap ▸ ⟨hx_front, hxc⟩
    simp only [Set.mem_iUnion, exists_prop] at hx_rhs
    obtain ⟨T, hT, hxT⟩ := hx_rhs
    refine ⟨T.image (squeeze u s), Finset.mem_image_of_mem _ hT, ?_⟩
    rw [convexHull_finset_image_squeeze hu hs.ne' T]
    exact ⟨x, hxT, rfl⟩
  · rintro ⟨T', hT', hx'⟩
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hT'
    rw [convexHull_finset_image_squeeze hu hs.ne' T] at hx'
    obtain ⟨x, hxT, rfl⟩ := hx'
    have hx_lhs : x ∈ frontier (convexHull ℝ (S : Set E3)) ∩ {y | c ≤ inner ℝ u y} :=
      hcap.symm ▸ Set.mem_biUnion hT hxT
    refine ⟨⟨x, hx_lhs.1, rfl⟩, ?_⟩
    rw [inner_u_squeeze hu s x]
    exact mul_le_mul_of_nonneg_left hx_lhs.2 hs.le

lemma squeeze_e3_apply (s : ℝ) (p : E3) :
    squeeze e₃ s p 0 = p 0 ∧ squeeze e₃ s p 1 = p 1 ∧ squeeze e₃ s p 2 = s * p 2 := by
  have hinner : inner ℝ e₃ p = p 2 := by
    rw [inner_E3]; simp [e₃]
  unfold squeeze
  rw [hinner]
  refine ⟨?_, ?_, ?_⟩
  · simp [e₃]
  · simp [e₃]
  · simp [e₃]; ring

theorem isRationalPolytope_squeezed_e3 {S : Finset E3} {s : ℝ}
    (hrat : IsRationalPolytope S) (hs : ∃ q : ℚ, s = (q : ℝ)) :
    IsRationalPolytope (squeezed S e₃ s) := by
  classical
  obtain ⟨qs, rfl⟩ := hs
  intro p' hp' i
  obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hp'
  have ⟨h0, h1, h2⟩ := squeeze_e3_apply (qs : ℝ) p
  fin_cases i
  · change ∃ q : ℚ, (squeeze e₃ (qs : ℝ) p) 0 = (q : ℝ)
    simpa only [h0] using hrat p hpS 0
  · change ∃ q : ℚ, (squeeze e₃ (qs : ℝ) p) 1 = (q : ℝ)
    simpa only [h1] using hrat p hpS 1
  · change ∃ q : ℚ, (squeeze e₃ (qs : ℝ) p) 2 = (q : ℝ)
    obtain ⟨q2, hq2⟩ := hrat p hpS 2
    exact ⟨qs * q2, by rw [h2, hq2, Rat.cast_mul]⟩

/-- Upward-normal check for vertical cap faces of an `IntMesh`. -/
@[expose] def checkCapUpward (M : IntMesh) (cZ : ℤ) : Bool :=
  (M.capTrisZ (0, 0, 1) cZ).all fun t => decide (0 < (M.faceNormal t).2.2)

theorem capUpward_of_intMesh (M : IntMesh) (cZ : ℤ)
    (hstruct : M.checkStructure = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true)
    (hup : checkCapUpward M cZ = true) :
    ∀ T ∈ capFaces M.vertSet e₃ ((cZ : ℝ) / (M.scale : ℝ)),
      ∃ (ν : E3) (b : ℝ), 0 < inner ℝ ν e₃ ∧
        (∀ p ∈ T, inner ℝ ν p = b) ∧ (∀ p ∈ M.vertSet, p ∉ T → inner ℝ ν p < b) := by
  classical
  have he3 : (1 : ℝ) • toE3Raw (0, 0, 1) = e₃ := by
    rw [one_smul, E3_ext_iff]; simp [e₃]
  have hc : (1 : ℝ) * (cZ : ℝ) / (M.scale : ℝ) = (cZ : ℝ) / (M.scale : ℝ) := by ring
  have hcapF : capFaces M.vertSet e₃ ((cZ : ℝ) / (M.scale : ℝ)) =
      ((M.capTrisZ (0, 0, 1) cZ).map M.triFinset).toFinset := by
    rw [← he3, ← hc]
    exact M.capFaces_eq_of_plane (0, 0, 1) cZ zero_lt_one hstruct hconv
  intro T hT
  rw [hcapF, List.mem_toFinset, List.mem_map] at hT
  obtain ⟨t, ht_cap, rfl⟩ := hT
  have ht_tris : t ∈ M.tris := (List.mem_filter.mp ht_cap).1
  have hz_pos : 0 < (M.faceNormal t).2.2 := of_decide_eq_true (List.all_eq_true.mp hup t ht_cap)
  refine ⟨M.realNormal t, M.realOffset t, ?_, ?_, ?_⟩
  · rw [M.realNormal_eq_smul_faceNormal, real_inner_smul_left, inner_E3]
    have hsc : (0 : ℝ) < (M.scale : ℝ)⁻¹ * (M.scale : ℝ)⁻¹ :=
      mul_pos (inv_pos.mpr M.scale_pos_real) (inv_pos.mpr M.scale_pos_real)
    have hzR : (0 : ℝ) < ((M.faceNormal t).2.2 : ℝ) := by exact_mod_cast hz_pos
    have hsimp : (toE3Raw (M.faceNormal t)) 0 * e₃ 0 + (toE3Raw (M.faceNormal t)) 1 * e₃ 1 +
        (toE3Raw (M.faceNormal t)) 2 * e₃ 2 = ((M.faceNormal t).2.2 : ℝ) := by
      simp [e₃]
    rw [hsimp]
    exact mul_pos hsc hzR
  · intro p hp
    have heq := M.inner_realNormal_eq_realOffset t
    simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact heq.1
    · exact heq.2.1
    · exact heq.2.2
  · intro p hp hpnot
    exact M.inner_realNormal_lt_of_not_mem_tri (hconv t ht_tris) hp hpnot

/-- Refutation of `StrongFlatDurer` directly from `∀ φ, ¬ IsNet` on a squeezed polytope. -/
theorem not_strongFlatDurer_of_no_isNet {S : Finset E3} {u : E3}
    (hpoly : IsTriangulatedPolytope S) (hu : ‖u‖ = 1)
    (hsq : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ φ, ¬ IsNet (faces (squeezed S u s)) φ) :
    ¬ StrongFlatDurer := by
  intro h
  obtain ⟨s₁, hs₁, hnet⟩ := h S hpoly u hu
  obtain ⟨s₀, hs₀, hno⟩ := hsq
  set s := min s₀ s₁
  have hs_pos : 0 < s := lt_min hs₀ hs₁
  obtain ⟨φ, hφ⟩ := hnet s hs_pos (min_le_right _ _)
  exact hno s hs_pos (min_le_left _ _) φ hφ

end SqueezeInvariance

/-! ## Section 2: `msort` Sortedness & Strict-Sortedness of Nodup `Vec3Z` Lists -/

section MsortSorted

lemma leVec3Z_total (a b : Vec3Z) : leVec3Z a b = true ∨ leVec3Z b a = true := by
  simp only [leVec3Z, ltVec3Z, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
  · left; left; left; exact h1
  · rcases lt_trichotomy a.2.1 b.2.1 with h2 | h2 | h2
    · left; left; right; exact ⟨h1, Or.inl h2⟩
    · rcases lt_trichotomy a.2.2 b.2.2 with h3 | h3 | h3
      · left; left; right; exact ⟨h1, Or.inr ⟨h2, h3⟩⟩
      · left; right; exact Prod.ext h1 (Prod.ext h2 h3)
      · right; left; right; exact ⟨h1.symm, Or.inr ⟨h2.symm, h3⟩⟩
    · right; left; right; exact ⟨h1.symm, Or.inl h2⟩
  · right; left; left; exact h1

lemma leVec3Z_trans (a b c : Vec3Z)
    (hab : leVec3Z a b = true) (hbc : leVec3Z b c = true) : leVec3Z a c = true := by
  simp only [leVec3Z, Bool.or_eq_true, beq_iff_eq] at hab hbc ⊢
  rcases hab with h1 | rfl
  · rcases hbc with h2 | rfl
    · exact Or.inl (ltVec3Z_trans a b c h1 h2)
    · exact Or.inl h1
  · exact hbc

lemma ltVec3Z_of_le_ne {a b : Vec3Z} (hle : leVec3Z a b = true) (hne : a ≠ b) :
    ltVec3Z a b = true := by
  simp only [leVec3Z, Bool.or_eq_true, beq_iff_eq] at hle
  exact hle.resolve_right hne

private lemma pairwise_mmergeFuel {α : Type} (le : α → α → Bool)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true) :
    ∀ (fuel : ℕ) (xs ys : List α), xs.length + ys.length ≤ fuel →
      xs.Pairwise (fun a b => le a b = true) →
      ys.Pairwise (fun a b => le a b = true) →
      (mmergeFuel le fuel xs ys).Pairwise (fun a b => le a b = true)
  | 0, xs, ys, hlen, _, _ => by
    have h1 : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h1; subst h2; simp [mmergeFuel]
  | _ + 1, [], ys, _, _, hys => by simpa [mmergeFuel] using hys
  | _ + 1, x :: xs, [], _, hxs, _ => by simpa [mmergeFuel] using hxs
  | fuel + 1, x :: xs, y :: ys, hlen, hxs, hys => by
    unfold mmergeFuel
    rw [List.pairwise_cons] at hxs hys
    have hlen' : xs.length + (y :: ys).length ≤ fuel := by simp only [List.length_cons] at hlen ⊢; omega
    have hlen'' : (x :: xs).length + ys.length ≤ fuel := by simp only [List.length_cons] at hlen ⊢; omega
    by_cases hxy : le x y = true
    · simp only [hxy, ↓reduceIte, List.pairwise_cons]
      have hrec := pairwise_mmergeFuel le htotal htrans fuel xs (y :: ys)
        hlen' hxs.2 (List.pairwise_cons.mpr hys)
      refine ⟨fun z hz => ?_, hrec⟩
      have hz' := (mmergeFuel_perm le fuel xs (y :: ys)).subset hz
      rw [List.mem_append, List.mem_cons] at hz'
      rcases hz' with hzx | rfl | hzy
      · exact hxs.1 z hzx
      · exact hxy
      · exact htrans x y z hxy (hys.1 z hzy)
    · have hyx : le y x = true := (htotal x y).resolve_left hxy
      have hxyf : le x y = false := Bool.eq_false_iff.mpr hxy
      simp only [hxyf, Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
      have hrec := pairwise_mmergeFuel le htotal htrans fuel (x :: xs) ys
        hlen'' (List.pairwise_cons.mpr hxs) hys.2
      refine ⟨fun z hz => ?_, hrec⟩
      have hz' := (mmergeFuel_perm le fuel (x :: xs) ys).subset hz
      rw [List.mem_append, List.mem_cons] at hz'
      rcases hz' with (rfl | hzx) | hzy
      · exact hyx
      · exact htrans y x z hyx (hxs.1 z hzx)
      · exact hys.1 z hzy

private lemma mergePairs_length_lt {α : Type} (le : α → α → Bool) :
    ∀ runs : List (List α), 2 ≤ runs.length → (mergePairs le runs).length < runs.length
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_, _], _ => by simp [mergePairs]
  | [_, _, _], _ => by simp [mergePairs]
  | a :: b :: c :: d :: rest, _ => by
    change (mmergeFuel le (a.length + b.length) a b :: mergePairs le (c :: d :: rest)).length <
      (a :: b :: c :: d :: rest).length
    simp only [List.length_cons]
    have ih := mergePairs_length_lt le (c :: d :: rest) (by simp)
    simp only [List.length_cons] at ih
    omega

private lemma pairwise_mergePairs {α : Type} (le : α → α → Bool)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true) :
    ∀ rs : List (List α),
      (∀ r ∈ rs, r.Pairwise (fun a b => le a b = true)) →
      ∀ r ∈ mergePairs le rs, r.Pairwise (fun a b => le a b = true)
  | [], _, _, hr => by cases hr
  | [a], ha, r, hr => by
    simp only [mergePairs, List.mem_singleton] at hr; exact hr ▸ ha a (by simp)
  | a :: b :: tl, hab, r, hr => by
    simp only [mergePairs, List.mem_cons] at hr
    rcases hr with rfl | hr'
    · exact pairwise_mmergeFuel le htotal htrans _ a b (Nat.le_refl _)
        (hab a (by simp)) (hab b (by simp))
    · exact pairwise_mergePairs le htotal htrans tl (fun u hu => hab u (by simp [hu])) r hr'

private lemma pairwise_mergeAllFuel {α : Type} (le : α → α → Bool)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true) :
    ∀ (fuel : ℕ) (runs : List (List α)), runs.length ≤ fuel + 1 →
      (∀ r ∈ runs, r.Pairwise (fun a b => le a b = true)) →
      (mergeAllFuel le fuel runs).Pairwise (fun a b => le a b = true)
  | 0, [], _, _ => by simp [mergeAllFuel]
  | 0, [xs], _, h => by simpa [mergeAllFuel] using h xs (List.mem_cons_self ..)
  | 0, _ :: _ :: _, hlen, _ => by simp at hlen
  | fuel + 1, [], _, _ => by simp [mergeAllFuel]
  | fuel + 1, [xs], _, h => by simpa [mergeAllFuel] using h xs (List.mem_cons_self ..)
  | fuel + 1, xs :: ys :: rest, hlen, h => by
    simp only [mergeAllFuel]
    have hlt := mergePairs_length_lt le (xs :: ys :: rest) (by simp)
    exact pairwise_mergeAllFuel le htotal htrans fuel (mergePairs le (xs :: ys :: rest))
      (by omega) (pairwise_mergePairs le htotal htrans (xs :: ys :: rest) h)

private lemma isStrictlySorted_of_pairwise_nodup {α : Type} (le lt : α → α → Bool)
    (hstep : ∀ a b, le a b = true → a ≠ b → lt a b = true) :
    ∀ l : List α, l.Pairwise (fun a b => le a b = true) → l.Nodup →
      isStrictlySorted lt l = true
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | a :: b :: rest, hp, hnd => by
    rw [List.pairwise_cons] at hp
    rw [List.nodup_cons] at hnd
    have hne : a ≠ b := fun h => hnd.1 (h ▸ List.mem_cons_self ..)
    have hlt : lt a b = true := hstep a b (hp.1 b (List.mem_cons_self ..)) hne
    have htail := isStrictlySorted_of_pairwise_nodup le lt hstep (b :: rest) hp.2 hnd.2
    simp [isStrictlySorted, hlt, htail]

/-- Any `Nodup` list of `Vec3Z` passes `isStrictlySorted ltVec3Z (msort leVec3Z l) = true`. -/
theorem isStrictlySorted_msort_vec3Z_of_nodup (l : List Vec3Z) (hnd : l.Nodup) :
    isStrictlySorted ltVec3Z (msort leVec3Z l) = true := by
  have hp : (msort leVec3Z l).Pairwise (fun a b => leVec3Z a b = true) := by
    unfold msort
    apply pairwise_mergeAllFuel leVec3Z leVec3Z_total leVec3Z_trans l.length
      (l.map fun x => [x]) (by simp)
    intro r hr
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
    exact List.pairwise_singleton _ x
  have hnd' : (msort leVec3Z l).Nodup := (msort_perm leVec3Z l).nodup_iff.mpr hnd
  exact isStrictlySorted_of_pairwise_nodup leVec3Z ltVec3Z (fun _ _ => ltVec3Z_of_le_ne) _ hp hnd'

end MsortSorted

/-! ## Section 3: Vertical-Down `CapFrame` & 4-Cap Shallow Vertical-Squeeze Bridge -/

/-- Downward vertical orthonormal `CapFrame`: `(0, e₁, e₂, -e₃)`, mapping `(p, z)` at scale `s`
to `(p₀, p₁, -s * z) = squeeze e₃ s (p₀, p₁, -z)`! -/
@[expose] noncomputable def verticalNeg : CapFrame where
  origin := 0
  e1 := EuclideanSpace.single 0 1
  e2 := EuclideanSpace.single 1 1
  n := -e₃
  norm_e1 := by simp
  norm_e2 := by simp
  norm_n := by simp [e₃]
  inner_e1_e2 := by simp [EuclideanSpace.inner_single_left]
  inner_e1_n := by simp [e₃, EuclideanSpace.inner_single_left]
  inner_e2_n := by simp [e₃, EuclideanSpace.inner_single_left]

lemma verticalNeg_embed_apply (s : ℝ) (p : E2) (z : ℝ) :
    verticalNeg.embed s p z 0 = p 0 ∧
    verticalNeg.embed s p z 1 = p 1 ∧
    verticalNeg.embed s p z 2 = -(s * z) := by
  simp [CapFrame.embed, verticalNeg, e₃]

lemma squeeze_e3_verticalNeg (s : ℝ) (p : E2) (z : ℝ) :
    squeeze e₃ s (verticalNeg.embed 1 p z) = verticalNeg.embed s p z := by
  rw [E3_ext_iff]
  have hsq := squeeze_e3_apply s (verticalNeg.embed 1 p z)
  have h1 := verticalNeg_embed_apply 1 p z
  have hs := verticalNeg_embed_apply s p z
  refine ⟨by linarith, by linarith, by rw [hsq.2.2, h1.2.2, hs.2.2]; ring⟩

/-- Pure-kernel check that 4 caps `C k` with vertex maps `vmaps k` partition `tris`
pairwise disjointly with at most one shared edge pair between each distinct pair `i < j`. -/
@[expose] def checkFourCapPartitionTris (tris : List (ℕ × ℕ × ℕ)) (C : Fin 4 → CapComplex)
    (vmaps : Fin 4 → List ℕ) : Bool :=
  let capTris : Fin 4 → List (ℕ × ℕ × ℕ) := fun k => (C k).faces.map (mapCapFace (vmaps k))
  let allFour := capTris 0 ++ capTris 1 ++ capTris 2 ++ capTris 3
  let vmapsOk := ([0, 1, 2, 3] : List (Fin 4)).all fun k => (vmaps k).length == (C k).n
  let partOk := checkTrisSameSet tris allFour
  let disjOk := isStrictlySorted ltTriNat (msort leTriNat (allFour.map sortTri))
  let pairs6 : List (Fin 4 × Fin 4) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  let bridgeOk := pairs6.all fun (i, j) =>
    checkAtMostOneSharedEdgePairFast (vmaps i) (vmaps j) (capTris i) (capTris j)
  vmapsOk && partOk && disjOk && bridgeOk

private lemma nodup_of_sorted_tris (l : List (ℕ × ℕ × ℕ))
    (h : isStrictlySorted ltTriNat l = true) : l.Nodup := by
  refine nodup_of_isStrictlySorted ltTriNat ?_ ?_ l h
  · intro t; simp [ltTriNat]
  · intro a b c hab hbc
    simp only [ltTriNat, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hab hbc ⊢
    rcases hab with h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩ <;> rcases hbc with g1 | ⟨f1, g2 | ⟨f2, g3⟩⟩ <;> omega

private lemma disj_of_append4_nd {α : Type*} (L : Fin 4 → List α)
    (hnd : (L 0 ++ L 1 ++ L 2 ++ L 3).Nodup)
    {i j : Fin 4} (hij : i < j) {x : α} (hi : x ∈ L i) (hj : x ∈ L j) : False := by
  have h1 : (L 0 ++ L 1 ++ L 2).Nodup ∧ (L 3).Nodup ∧ ∀ a ∈ L 0 ++ L 1 ++ L 2, ∀ b ∈ L 3, a ≠ b :=
    List.nodup_append.mp hnd
  have h2 : (L 0 ++ L 1).Nodup ∧ (L 2).Nodup ∧ ∀ a ∈ L 0 ++ L 1, ∀ b ∈ L 2, a ≠ b :=
    List.nodup_append.mp h1.1
  have h3 : (L 0).Nodup ∧ (L 1).Nodup ∧ ∀ a ∈ L 0, ∀ b ∈ L 1, a ≠ b :=
    List.nodup_append.mp h2.1
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact h3.2.2 x hi x hj rfl
  · exact h2.2.2 x (List.mem_append_left _ hi) x hj rfl
  · exact h1.2.2 x (List.mem_append_left _ (List.mem_append_left _ hi)) x hj rfl
  · exact h2.2.2 x (List.mem_append_right _ hi) x hj rfl
  · exact h1.2.2 x (List.mem_append_left _ (List.mem_append_right _ hi)) x hj rfl
  · exact h1.2.2 x (List.mem_append_right _ hi) x hj rfl

private lemma triFinset_sortTri_loc (M : IntMesh) (t : ℕ × ℕ × ℕ) :
    M.triFinset (sortTri t) = M.triFinset t := by
  unfold sortTri IntMesh.triFinset
  split_ifs <;> ext x <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto

private lemma sortTri_mem_iff (t : ℕ × ℕ × ℕ) (x : ℕ) :
    (x = (sortTri t).1 ∨ x = (sortTri t).2.1 ∨ x = (sortTri t).2.2) ↔
      (x = t.1 ∨ x = t.2.1 ∨ x = t.2.2) := by
  unfold sortTri; split_ifs <;> tauto

private lemma sortTri_sorted (t : ℕ × ℕ × ℕ) :
    (sortTri t).1 ≤ (sortTri t).2.1 ∧ (sortTri t).2.1 ≤ (sortTri t).2.2 := by
  rcases t with ⟨a, b, c⟩
  unfold sortTri; split_ifs <;> simp only [Prod.fst, Prod.snd] at * <;> omega

private lemma sortTri_idemp (t : ℕ × ℕ × ℕ) : sortTri (sortTri t) = sortTri t := by
  rcases t with ⟨a, b, c⟩
  unfold sortTri; split_ifs <;> simp only [Prod.fst, Prod.snd] at * <;> first | rfl | omega

private lemma triValid_of_sortTri_eq_loc {n : ℕ} {t t' : ℕ × ℕ × ℕ}
    (hsort : sortTri t' = sortTri t)
    (hv : t'.1 < n ∧ t'.2.1 < n ∧ t'.2.2 < n ∧ t'.1 ≠ t'.2.1 ∧ t'.2.1 ≠ t'.2.2 ∧ t'.2.2 ≠ t'.1) :
    t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n ∧ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
  have hmem : ∀ x, (x = t.1 ∨ x = t.2.1 ∨ x = t.2.2) ↔ (x = t'.1 ∨ x = t'.2.1 ∨ x = t'.2.2) := fun x => by
    rw [← sortTri_mem_iff t, ← hsort, sortTri_mem_iff t']
  have h1 : t.1 < n := by rcases (hmem t.1).mp (Or.inl rfl) with h | h | h <;> omega
  have h2 : t.2.1 < n := by rcases (hmem t.2.1).mp (Or.inr (Or.inl rfl)) with h | h | h <;> omega
  have h3 : t.2.2 < n := by rcases (hmem t.2.2).mp (Or.inr (Or.inr rfl)) with h | h | h <;> omega
  have hcard : ({t.1, t.2.1, t.2.2} : Finset ℕ) = {t'.1, t'.2.1, t'.2.2} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; exact hmem x
  have hcard3 : ({t.1, t.2.1, t.2.2} : Finset ℕ).card = 3 := by
    rw [hcard, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hv.2.2.2.2.1]
    · simp [hv.2.2.2.1, hv.2.2.2.2.2.symm]
  have hne12 : t.1 ≠ t.2.1 := by
    intro heq; rw [heq] at hcard3
    have hle : ({t.2.1, t.2.1, t.2.2} : Finset ℕ).card ≤ 2 := by
      rw [Finset.insert_idem]; exact Finset.card_le_two
    omega
  have hne23 : t.2.1 ≠ t.2.2 := by
    intro heq; rw [heq] at hcard3
    have hsub : ({t.1, t.2.2, t.2.2} : Finset ℕ) = {t.1, t.2.2} := by ext x; simp
    rw [hsub] at hcard3; have := Finset.card_le_two (a := t.1) (b := t.2.2); omega
  have hne31 : t.2.2 ≠ t.1 := by
    intro heq; rw [heq] at hcard3
    have hsub : ({t.1, t.2.1, t.1} : Finset ℕ) = {t.1, t.2.1} := by ext x; simp; tauto
    rw [hsub] at hcard3; have := Finset.card_le_two (a := t.1) (b := t.2.1); omega
  exact ⟨h1, h2, h3, hne12, hne23, hne31⟩

private lemma sortTri_eq_of_triFinset_eq_loc (M : IntMesh) (hnd : M.verts.Nodup)
    {t1 t2 : ℕ × ℕ × ℕ}
    (hv1 : t1.1 < M.verts.length ∧ t1.2.1 < M.verts.length ∧ t1.2.2 < M.verts.length ∧
           t1.1 ≠ t1.2.1 ∧ t1.2.1 ≠ t1.2.2 ∧ t1.2.2 ≠ t1.1)
    (hv2 : t2.1 < M.verts.length ∧ t2.2.1 < M.verts.length ∧ t2.2.2 < M.verts.length ∧
           t2.1 ≠ t2.2.1 ∧ t2.2.1 ≠ t2.2.2 ∧ t2.2.2 ≠ t2.1)
    (heq : M.triFinset t1 = M.triFinset t2) : sortTri t1 = sortTri t2 := by
  have hmem : ∀ x, (x = (sortTri t1).1 ∨ x = (sortTri t1).2.1 ∨ x = (sortTri t1).2.2) ↔
      (x = (sortTri t2).1 ∨ x = (sortTri t2).2.1 ∨ x = (sortTri t2).2.2) := by
    intro x
    rw [sortTri_mem_iff, sortTri_mem_iff]
    constructor
    · rintro (rfl | rfl | rfl)
      · have hm : M.pt t1.1 ∈ M.triFinset t2 := heq ▸ by simp [IntMesh.triFinset]
        simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact Or.inl (M.pt_inj_of_nodup hnd hv1.1 hv2.1 h)
        · exact Or.inr (Or.inl (M.pt_inj_of_nodup hnd hv1.1 hv2.2.1 h))
        · exact Or.inr (Or.inr (M.pt_inj_of_nodup hnd hv1.1 hv2.2.2.1 h))
      · have hm : M.pt t1.2.1 ∈ M.triFinset t2 := heq ▸ by simp [IntMesh.triFinset]
        simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact Or.inl (M.pt_inj_of_nodup hnd hv1.2.1 hv2.1 h)
        · exact Or.inr (Or.inl (M.pt_inj_of_nodup hnd hv1.2.1 hv2.2.1 h))
        · exact Or.inr (Or.inr (M.pt_inj_of_nodup hnd hv1.2.1 hv2.2.2.1 h))
      · have hm : M.pt t1.2.2 ∈ M.triFinset t2 := heq ▸ by simp [IntMesh.triFinset]
        simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact Or.inl (M.pt_inj_of_nodup hnd hv1.2.2.1 hv2.1 h)
        · exact Or.inr (Or.inl (M.pt_inj_of_nodup hnd hv1.2.2.1 hv2.2.1 h))
        · exact Or.inr (Or.inr (M.pt_inj_of_nodup hnd hv1.2.2.1 hv2.2.2.1 h))
    · rintro (rfl | rfl | rfl)
      · have hm : M.pt t2.1 ∈ M.triFinset t1 := heq.symm ▸ by simp [IntMesh.triFinset]
        simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact Or.inl (M.pt_inj_of_nodup hnd hv2.1 hv1.1 h)
        · exact Or.inr (Or.inl (M.pt_inj_of_nodup hnd hv2.1 hv1.2.1 h))
        · exact Or.inr (Or.inr (M.pt_inj_of_nodup hnd hv2.1 hv1.2.2.1 h))
      · have hm : M.pt t2.2.1 ∈ M.triFinset t1 := heq.symm ▸ by simp [IntMesh.triFinset]
        simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact Or.inl (M.pt_inj_of_nodup hnd hv2.2.1 hv1.1 h)
        · exact Or.inr (Or.inl (M.pt_inj_of_nodup hnd hv2.2.1 hv1.2.1 h))
        · exact Or.inr (Or.inr (M.pt_inj_of_nodup hnd hv2.2.1 hv1.2.2.1 h))
      · have hm : M.pt t2.2.2 ∈ M.triFinset t1 := heq.symm ▸ by simp [IntMesh.triFinset]
        simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact Or.inl (M.pt_inj_of_nodup hnd hv2.2.2.1 hv1.1 h)
        · exact Or.inr (Or.inl (M.pt_inj_of_nodup hnd hv2.2.2.1 hv1.2.1 h))
        · exact Or.inr (Or.inr (M.pt_inj_of_nodup hnd hv2.2.2.1 hv1.2.2.1 h))
  have hs1 := sortTri_sorted t1
  have hs2 := sortTri_sorted t2
  have hnd1 : (sortTri t1).1 < (sortTri t1).2.1 ∧ (sortTri t1).2.1 < (sortTri t1).2.2 := by
    have := triValid_of_sortTri_eq_loc (t := sortTri t1) (t' := t1) (sortTri_idemp t1).symm hv1
    omega
  have hnd2 : (sortTri t2).1 < (sortTri t2).2.1 ∧ (sortTri t2).2.1 < (sortTri t2).2.2 := by
    have := triValid_of_sortTri_eq_loc (t := sortTri t2) (t' := t2) (sortTri_idemp t2).symm hv2
    omega
  have ha := (hmem (sortTri t1).1).mp (Or.inl rfl)
  have hb := (hmem (sortTri t1).2.1).mp (Or.inr (Or.inl rfl))
  have hc := (hmem (sortTri t1).2.2).mp (Or.inr (Or.inr rfl))
  have ha' := (hmem (sortTri t2).1).mpr (Or.inl rfl)
  have hb' := (hmem (sortTri t2).2.1).mpr (Or.inr (Or.inl rfl))
  have hc' := (hmem (sortTri t2).2.2).mpr (Or.inr (Or.inr rfl))
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

private lemma sharesEdgeIdx_of_hinged_loc (M : IntMesh) (hnd : M.verts.Nodup)
    {t1 t2 : ℕ × ℕ × ℕ}
    (hv1 : t1.1 < M.verts.length ∧ t1.2.1 < M.verts.length ∧ t1.2.2 < M.verts.length)
    (hv2 : t2.1 < M.verts.length ∧ t2.2.1 < M.verts.length ∧ t2.2.2 < M.verts.length)
    {φ : Finset E3 → E3 → E2} (hhing : Hinged φ (M.triFinset t1) (M.triFinset t2)) :
    sharesEdgeIdx t1 t2 = true := by
  rcases hhing with ⟨p, q, hpq, hp1, hq1, hp2, hq2, _, _⟩
  have hidx : ∀ r, r ∈ M.triFinset t1 → r ∈ M.triFinset t2 →
      ∃ u, (u = t1.1 ∨ u = t1.2.1 ∨ u = t1.2.2) ∧ (u = t2.1 ∨ u = t2.2.1 ∨ u = t2.2.2) ∧ M.pt u = r := by
    intro r hr1 hr2
    simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hr1 hr2
    rcases hr1 with rfl | rfl | rfl
    · refine ⟨t1.1, Or.inl rfl, ?_, rfl⟩
      rcases hr2 with h | h | h
      · exact Or.inl (M.pt_inj_of_nodup hnd hv1.1 hv2.1 h)
      · exact Or.inr (Or.inl (M.pt_inj_of_nodup hnd hv1.1 hv2.2.1 h))
      · exact Or.inr (Or.inr (M.pt_inj_of_nodup hnd hv1.1 hv2.2.2 h))
    · refine ⟨t1.2.1, Or.inr (Or.inl rfl), ?_, rfl⟩
      rcases hr2 with h | h | h
      · exact Or.inl (M.pt_inj_of_nodup hnd hv1.2.1 hv2.1 h)
      · exact Or.inr (Or.inl (M.pt_inj_of_nodup hnd hv1.2.1 hv2.2.1 h))
      · exact Or.inr (Or.inr (M.pt_inj_of_nodup hnd hv1.2.1 hv2.2.2 h))
    · refine ⟨t1.2.2, Or.inr (Or.inr rfl), ?_, rfl⟩
      rcases hr2 with h | h | h
      · exact Or.inl (M.pt_inj_of_nodup hnd hv1.2.2 hv2.1 h)
      · exact Or.inr (Or.inl (M.pt_inj_of_nodup hnd hv1.2.2 hv2.2.1 h))
      · exact Or.inr (Or.inr (M.pt_inj_of_nodup hnd hv1.2.2 hv2.2.2 h))
  obtain ⟨u, hu1, hu2, rfl⟩ := hidx p hp1 hp2
  obtain ⟨v, hv1', hv2', rfl⟩ := hidx q hq1 hq2
  have huv : u ≠ v := fun h => hpq (by rw [h])
  unfold sharesEdgeIdx
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  rcases hu1 with rfl | rfl | rfl <;> rcases hv1' with h | h | h
  all_goals first
    | exact absurd h.symm huv
    | (subst h; rcases hu2 with h1 | h1 | h1 <;> rcases hv2' with h2 | h2 | h2 <;> simp_all)

private lemma countVertsIn_ge2_of_hinged_loc (M : IntMesh) (hnd : M.verts.Nodup)
    {v1 v2 : List ℕ} {t1 t2 : ℕ × ℕ × ℕ}
    (hv1 : t1.1 < M.verts.length ∧ t1.2.1 < M.verts.length ∧ t1.2.2 < M.verts.length)
    (hv2 : t2.1 < M.verts.length ∧ t2.2.1 < M.verts.length ∧ t2.2.2 < M.verts.length)
    (hm1 : t1.1 ∈ v1 ∧ t1.2.1 ∈ v1 ∧ t1.2.2 ∈ v1)
    (hm2 : t2.1 ∈ v2 ∧ t2.2.1 ∈ v2 ∧ t2.2.2 ∈ v2)
    {φ : Finset E3 → E3 → E2} (hhing : Hinged φ (M.triFinset t1) (M.triFinset t2)) :
    let shared := v1.filter fun v => v2.any (fun w => w == v)
    2 ≤ countVertsIn shared t1 ∧ 2 ≤ countVertsIn shared t2 := by
  intro shared
  rcases hhing with ⟨p, q, hpq, hp1, hq1, hp2, hq2, _, _⟩
  have hidx : ∀ r, r ∈ M.triFinset t1 → r ∈ M.triFinset t2 →
      ∃ u, (u = t1.1 ∨ u = t1.2.1 ∨ u = t1.2.2) ∧ (u = t2.1 ∨ u = t2.2.1 ∨ u = t2.2.2) ∧ M.pt u = r := by
    intro r hr1 hr2
    simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hr1 hr2
    rcases hr1 with rfl | rfl | rfl
    · refine ⟨t1.1, Or.inl rfl, ?_, rfl⟩
      rcases hr2 with h | h | h
      · exact Or.inl (M.pt_inj_of_nodup hnd hv1.1 hv2.1 h)
      · exact Or.inr (Or.inl (M.pt_inj_of_nodup hnd hv1.1 hv2.2.1 h))
      · exact Or.inr (Or.inr (M.pt_inj_of_nodup hnd hv1.1 hv2.2.2 h))
    · refine ⟨t1.2.1, Or.inr (Or.inl rfl), ?_, rfl⟩
      rcases hr2 with h | h | h
      · exact Or.inl (M.pt_inj_of_nodup hnd hv1.2.1 hv2.1 h)
      · exact Or.inr (Or.inl (M.pt_inj_of_nodup hnd hv1.2.1 hv2.2.1 h))
      · exact Or.inr (Or.inr (M.pt_inj_of_nodup hnd hv1.2.1 hv2.2.2 h))
    · refine ⟨t1.2.2, Or.inr (Or.inr rfl), ?_, rfl⟩
      rcases hr2 with h | h | h
      · exact Or.inl (M.pt_inj_of_nodup hnd hv1.2.2 hv2.1 h)
      · exact Or.inr (Or.inl (M.pt_inj_of_nodup hnd hv1.2.2 hv2.2.1 h))
      · exact Or.inr (Or.inr (M.pt_inj_of_nodup hnd hv1.2.2 hv2.2.2 h))
  obtain ⟨u1, hu1_1, hu1_2, rfl⟩ := hidx p hp1 hp2
  obtain ⟨u2, hu2_1, hu2_2, rfl⟩ := hidx q hq1 hq2
  have hu_ne : u1 ≠ u2 := fun h => hpq (by rw [h])
  have hsh_mem : ∀ u, (u = t1.1 ∨ u = t1.2.1 ∨ u = t1.2.2) → (u = t2.1 ∨ u = t2.2.1 ∨ u = t2.2.2) →
      shared.any (fun w => w == u) = true := by
    intro u h1 h2
    have h1' : u ∈ v1 := by
      rcases h1 with h | h | h <;> rw [h]
      · exact hm1.1
      · exact hm1.2.1
      · exact hm1.2.2
    have h2' : u ∈ v2 := by
      rcases h2 with h | h | h <;> rw [h]
      · exact hm2.1
      · exact hm2.2.1
      · exact hm2.2.2
    rw [List.any_eq_true]
    exact ⟨u, List.mem_filter.mpr ⟨h1', List.any_eq_true.mpr ⟨u, h2', beq_self_eq_true u⟩⟩, beq_self_eq_true u⟩
  have hu1_s := hsh_mem u1 hu1_1 hu1_2
  have hu2_s := hsh_mem u2 hu2_1 hu2_2
  have hcnt : ∀ t : ℕ × ℕ × ℕ,
      (u1 = t.1 ∨ u1 = t.2.1 ∨ u1 = t.2.2) → (u2 = t.1 ∨ u2 = t.2.1 ∨ u2 = t.2.2) →
      2 ≤ countVertsIn shared t := by
    intro t h1 h2
    unfold countVertsIn
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
    all_goals first
      | exact absurd h.symm hu_ne
      | (subst h; simp only [hu1_s, hu2_s, ↓reduceIte]; split_ifs <;> omega)
  exact ⟨hcnt t1 hu1_1 hu2_1, hcnt t2 hu1_2 hu2_2⟩

/-- **4-Cap Shallow Vertical-Squeeze Non-Unfoldability Theorem:**
Given a verified `IntMesh M` partitioned into 4 caps `ac 0 .. ac 3` in vertical frames `F k`
(so `squeeze e₃ s (M.pt ((vmaps k).getD v.val 0)) = (ac k).pts (F k) s v`), if each cap `k`
admits no net for `0 < s ≤ s_k`, then there exists `s₀ > 0` such that
`∀ s ∈ (0, s₀], ∀ φ, ¬ IsNet (faces (squeezed M.vertSet e₃ s)) φ`! -/
theorem shallow_four_cap_no_isNet_squeezed
    (M : IntMesh)
    (ac : Fin 4 → AsymptoticCap) (F : Fin 4 → CapFrame) (vmaps : Fin 4 → List ℕ)
    (hstruct : M.checkStructure = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true)
    (hpart4 : checkFourCapPartitionTris M.tris (fun k => (ac k).C) vmaps = true)
    (hpts_match : ∀ (k : Fin 4) (s : ℝ) (v : Fin (ac k).C.n),
      squeeze e₃ s (M.pt ((vmaps k).getD v.val 0)) = (ac k).pts (F k) s v)
    (hcap_noNet : ∀ k : Fin 4, ∃ s_k : ℝ, 0 < s_k ∧
      ∀ s : ℝ, 0 < s → s ≤ s_k → HasNoNet ((ac k).capFaceFinsets (F k) s)) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ φ, ¬ IsNet (faces (squeezed M.vertSet e₃ s)) φ := by
  classical
  have he3_norm : ‖e₃‖ = 1 := by simp [e₃]
  let sk : Fin 4 → ℝ := fun k => (hcap_noNet k).choose
  have hsk_pos : ∀ k : Fin 4, 0 < sk k := fun k => (hcap_noNet k).choose_spec.1
  have hsk_no : ∀ k : Fin 4, ∀ s, 0 < s → s ≤ sk k → HasNoNet ((ac k).capFaceFinsets (F k) s) :=
    fun k => (hcap_noNet k).choose_spec.2
  have hne4 : (Finset.univ : Finset (Fin 4)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  let s₀ : ℝ := Finset.univ.inf' hne4 sk
  have hs₀_pos : 0 < s₀ := (Finset.lt_inf'_iff hne4).mpr fun k _ => hsk_pos k
  have hstruct' := hstruct
  simp only [IntMesh.checkStructure, Bool.and_eq_true, decide_eq_true_eq] at hstruct'
  obtain ⟨⟨⟨⟨⟨⟨_, hdist⟩, hval⟩, _⟩, _⟩, _⟩, _⟩ := hstruct'
  have hnd : M.verts.Nodup := M.verts_nodup_of_check hdist
  unfold checkFourCapPartitionTris at hpart4
  simp only [Bool.and_eq_true] at hpart4
  obtain ⟨⟨⟨hvmaps_ok, hpart_ok⟩, hdisj_ok⟩, hbridge_ok⟩ := hpart4
  have hmem4 : ∀ k : Fin 4, k ∈ ([0, 1, 2, 3] : List (Fin 4)) := by
    intro k; fin_cases k <;> simp
  have hmem6 : ∀ i j : Fin 4, i < j →
      (i, j) ∈ ([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : List (Fin 4 × Fin 4)) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  let capTris : Fin 4 → List (ℕ × ℕ × ℕ) := fun k => (ac k).C.faces.map (mapCapFace (vmaps k))
  have hperm_all : (M.tris.map sortTri).Perm
      ((capTris 0 ++ capTris 1 ++ capTris 2 ++ capTris 3).map sortTri) := by
    have heq_sort : msort leTriNat (M.tris.map sortTri) =
        msort leTriNat ((capTris 0 ++ capTris 1 ++ capTris 2 ++ capTris 3).map sortTri) :=
      beq_iff_eq.mp hpart_ok
    exact (msort_perm leTriNat _).symm.trans (heq_sort ▸ msort_perm leTriNat _)
  have htri_in_M : ∀ (k : Fin 4), ∀ t ∈ capTris k, ∃ t' ∈ M.tris, sortTri t' = sortTri t := by
    intro k t ht
    have ht_all : t ∈ capTris 0 ++ capTris 1 ++ capTris 2 ++ capTris 3 := by
      fin_cases k <;> simp only [List.mem_append] <;> tauto
    exact List.mem_map.mp (hperm_all.symm.subset (List.mem_map_of_mem ht_all))
  have hcap_valid : ∀ (k : Fin 4), ∀ t ∈ capTris k,
      t.1 < M.verts.length ∧ t.2.1 < M.verts.length ∧ t.2.2 < M.verts.length ∧
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro k t ht
    obtain ⟨t', ht', hsort⟩ := htri_in_M k t ht
    exact triValid_of_sortTri_eq_loc hsort (M.trisValid_spec hval ht')
  have hallFour_nd : ((capTris 0).map sortTri ++ (capTris 1).map sortTri ++
      (capTris 2).map sortTri ++ (capTris 3).map sortTri).Nodup := by
    have hnd_s := nodup_of_sorted_tris _ hdisj_ok
    have hnd_all := (msort_perm leTriNat ((capTris 0 ++ capTris 1 ++ capTris 2 ++ capTris 3).map sortTri)).nodup_iff.mp hnd_s
    simpa only [List.map_append] using hnd_all
  have hcap_verts_mem : ∀ (k : Fin 4), ∀ t ∈ capTris k,
      t.1 ∈ vmaps k ∧ t.2.1 ∈ vmaps k ∧ t.2.2 ∈ vmaps k := by
    intro k t ht
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp ht
    have hlen : (vmaps k).length = (ac k).C.n := beq_iff_eq.mp (List.all_eq_true.mp hvmaps_ok k (hmem4 k))
    have hget : ∀ v : Fin (ac k).C.n, (vmaps k).getD v.val 0 ∈ vmaps k := by
      intro v
      have hv : v.val < (vmaps k).length := by rw [hlen]; exact v.isLt
      rw [list_getD_eq_getElem (vmaps k) 0 hv]
      exact List.getElem_mem hv
    exact ⟨hget f.1, hget f.2.1, hget f.2.2⟩
  refine ⟨s₀, hs₀_pos, fun s hs0 hs => ?_⟩
  have hsq_inj := squeeze_injective he3_norm hs0.ne'
  have hfaces_sq : faces (squeezed M.vertSet e₃ s) =
      M.faceFinsets.image (Finset.image (squeeze e₃ s)) := by
    rw [faces_squeezed he3_norm hs0.ne', M.faces_eq_faceFinsets_of_checks hstruct hconv]
  let capF_M : Fin 4 → Finset (Finset E3) := fun k => ((capTris k).map M.triFinset).toFinset
  have hcapF_sq : ∀ k : Fin 4,
      (capF_M k).image (Finset.image (squeeze e₃ s)) = (ac k).capFaceFinsets (F k) s := by
    intro k
    ext T
    simp only [capF_M, capTris, AsymptoticCap.capFaceFinsets, CapComplex.faceFinsets,
      Finset.mem_image, List.mem_toFinset, List.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨fi, hfi, rfl⟩ := List.mem_iff_getElem.mp hf
      refine ⟨⟨fi, hfi⟩, ?_⟩
      simp only [CapComplex.faceFinset, mapCapFace, IntMesh.triFinset, Finset.image_insert,
        Finset.image_singleton, hpts_match]
      rfl
    · rintro ⟨fi, rfl⟩
      refine ⟨M.triFinset (mapCapFace (vmaps k) (ac k).C.faces[fi]),
        ⟨mapCapFace (vmaps k) (ac k).C.faces[fi],
          ⟨(ac k).C.faces[fi], List.getElem_mem fi.isLt, rfl⟩, rfl⟩, ?_⟩
      simp only [CapComplex.faceFinset, mapCapFace, IntMesh.triFinset, Finset.image_insert,
        Finset.image_singleton, hpts_match]
  apply not_isNet_of_four_caps (faces (squeezed M.vertSet e₃ s)) (fun k => (ac k).capFaceFinsets (F k) s)
  · rw [hfaces_sq]
    have hpart_M : M.faceFinsets = Finset.univ.biUnion capF_M := by
      ext T
      simp only [IntMesh.faceFinsets, Finset.mem_biUnion, Finset.mem_univ, true_and, capF_M,
        List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨t', ht', heq⟩ := List.mem_map.mp (hperm_all.subset (List.mem_map_of_mem ht))
        have htf : M.triFinset t' = M.triFinset t := by
          rw [← triFinset_sortTri_loc M t', ← triFinset_sortTri_loc M t, heq]
        simp only [List.mem_append] at ht'
        rcases ht' with ((h0 | h1) | h2) | h3
        · exact ⟨0, t', h0, htf⟩
        · exact ⟨1, t', h1, htf⟩
        · exact ⟨2, t', h2, htf⟩
        · exact ⟨3, t', h3, htf⟩
      · rintro ⟨k, t, ht, rfl⟩
        obtain ⟨t', ht', heq⟩ := htri_in_M k t ht
        refine ⟨t', ht', ?_⟩
        rw [← triFinset_sortTri_loc M t', ← triFinset_sortTri_loc M t, heq]
    rw [hpart_M]
    ext T
    simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨X, ⟨k, hkX⟩, rfl⟩
      exact ⟨k, (hcapF_sq k) ▸ Finset.mem_image_of_mem _ hkX⟩
    · rintro ⟨k, hTk⟩
      rw [← hcapF_sq k] at hTk
      obtain ⟨X, hkX, rfl⟩ := Finset.mem_image.mp hTk
      exact ⟨X, ⟨k, hkX⟩, rfl⟩
  · have himg_inj : Function.Injective (Finset.image (squeeze e₃ s)) := by
      intro A B hAB; ext x
      have h := Finset.ext_iff.mp hAB (squeeze e₃ s x)
      simp only [Finset.mem_image, hsq_inj.eq_iff, exists_eq_right] at h; exact h
    have hdisj_lt : ∀ i j : Fin 4, i < j → Disjoint (capF_M i) (capF_M j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro T hTi hTj
      rw [List.mem_toFinset, List.mem_map] at hTi hTj
      obtain ⟨t1, ht1, rfl⟩ := hTi
      obtain ⟨t2, ht2, heq⟩ := hTj
      have hsort : sortTri t1 = sortTri t2 :=
        sortTri_eq_of_triFinset_eq_loc M hnd (hcap_valid i t1 ht1) (hcap_valid j t2 ht2) heq.symm
      exact disj_of_append4_nd (fun k => (capTris k).map sortTri) hallFour_nd hij
        (List.mem_map_of_mem ht1) (hsort ▸ List.mem_map_of_mem ht2)
    intro i j hij
    rw [← hcapF_sq i, ← hcapF_sq j, Finset.disjoint_left]
    intro T' hTi hTj
    obtain ⟨T1, hT1, rfl⟩ := Finset.mem_image.mp hTi
    obtain ⟨T2, hT2, heq⟩ := Finset.mem_image.mp hTj
    have hT12 : T1 = T2 := himg_inj heq.symm
    subst hT12
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact Finset.disjoint_left.mp (hdisj_lt i j hlt) hT1 hT2
    · exact Finset.disjoint_left.mp (hdisj_lt j i hlt) hT2 hT1
  · intro k
    rw [← hcapF_sq k]
    let f0 := (ac k).C.faces[0]'(ac k).C.faces_nonempty
    refine ⟨(M.triFinset (mapCapFace (vmaps k) f0)).image (squeeze e₃ s),
      Finset.mem_image_of_mem _ ?_⟩
    simp only [capF_M, capTris, List.mem_toFinset, List.mem_map]
    exact ⟨mapCapFace (vmaps k) f0, ⟨f0, List.getElem_mem (ac k).C.faces_nonempty, rfl⟩, rfl⟩
  · intro φ i j hij
    let ψ : Finset E3 → E3 → E2 := fun T p => φ (T.image (squeeze e₃ s)) (squeeze e₃ s p)
    have hhing_pull : ∀ A B : Finset E3,
        Hinged φ (A.image (squeeze e₃ s)) (B.image (squeeze e₃ s)) → Hinged ψ A B := by
      rintro A B ⟨p', q', hpq', hpA, hqA, hpB, hqB, hφp, hφq⟩
      obtain ⟨p, hpA', rfl⟩ := Finset.mem_image.mp hpA
      obtain ⟨q, hqA', rfl⟩ := Finset.mem_image.mp hqA
      obtain ⟨p1, hpB', hp1⟩ := Finset.mem_image.mp hpB
      obtain ⟨q1, hqB', hq1⟩ := Finset.mem_image.mp hqB
      have hpe : p1 = p := hsq_inj hp1
      have hqe : q1 = q := hsq_inj hq1
      subst hpe; subst hqe
      exact ⟨p1, q1, fun h => hpq' (congrArg _ h), hpA', hqA', hpB', hqB', hφp, hφq⟩
    have hbr := List.all_eq_true.mp hbridge_ok (i, j) (hmem6 i j hij)
    unfold checkAtMostOneSharedEdgePairFast checkAtMostOneSharedEdgePair at hbr
    simp only [decide_eq_true_eq] at hbr
    set shared := (vmaps i).filter fun v => (vmaps j).any (fun w => w == v)
    set c1 := (capTris i).filter fun t => decide (2 ≤ countVertsIn shared t)
    set c2 := (capTris j).filter fun t => decide (2 ≤ countVertsIn shared t)
    set pairs := c1.flatMap fun t1 => (c2.filter fun t2 => sharesEdgeIdx t1 t2).map fun t2 => (t1, t2)
    have hmem_pairs : ∀ t1 ∈ capTris i, ∀ t2 ∈ capTris j,
        Hinged ψ (M.triFinset t1) (M.triFinset t2) → (t1, t2) ∈ pairs := by
      intro t1 ht1 t2 ht2 hhing
      have hv1 := hcap_valid i t1 ht1
      have hv2 := hcap_valid j t2 ht2
      have hsh := sharesEdgeIdx_of_hinged_loc M hnd ⟨hv1.1, hv1.2.1, hv1.2.2.1⟩ ⟨hv2.1, hv2.2.1, hv2.2.2.1⟩ hhing
      have ⟨hc1, hc2⟩ := countVertsIn_ge2_of_hinged_loc M hnd ⟨hv1.1, hv1.2.1, hv1.2.2.1⟩
        ⟨hv2.1, hv2.2.1, hv2.2.2.1⟩ (hcap_verts_mem i t1 ht1) (hcap_verts_mem j t2 ht2) hhing
      exact List.mem_flatMap.mpr ⟨t1, List.mem_filter.mpr ⟨ht1, decide_eq_true hc1⟩,
        List.mem_map.mpr ⟨t2, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨ht2, decide_eq_true hc2⟩, hsh⟩, rfl⟩⟩
    cases hp : pairs with
    | nil =>
      refine ⟨∅, ∅, fun a ha b hb hhing => ?_⟩
      exfalso
      rw [← hcapF_sq i] at ha; rw [← hcapF_sq j] at hb
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hb
      rw [List.mem_toFinset, List.mem_map] at hA hB
      obtain ⟨t1, ht1, rfl⟩ := hA; obtain ⟨t2, ht2, rfl⟩ := hB
      have hm := hmem_pairs t1 ht1 t2 ht2 (hhing_pull _ _ hhing)
      rw [hp] at hm; cases hm
    | cons hd tl =>
      have htl : tl = [] := by
        rw [hp, List.length_cons] at hbr
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst htl
      refine ⟨(M.triFinset hd.1).image (squeeze e₃ s), (M.triFinset hd.2).image (squeeze e₃ s),
        fun a ha b hb hhing => ?_⟩
      rw [← hcapF_sq i] at ha; rw [← hcapF_sq j] at hb
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hb
      rw [List.mem_toFinset, List.mem_map] at hA hB
      obtain ⟨t1, ht1, rfl⟩ := hA; obtain ⟨t2, ht2, rfl⟩ := hB
      have hm := hmem_pairs t1 ht1 t2 ht2 (hhing_pull _ _ hhing)
      rw [hp, List.mem_singleton] at hm
      rcases Prod.mk.inj hm with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  · intro k
    exact (hsk_no k s hs0 (le_trans hs (Finset.inf'_le sk (Finset.mem_univ k)))).2

/-! ## Section 4: 4-Cap Regular Tetrahedron `h → 0⁺` Family Bridge -/

/-- Canonical vertices of the regular tetrahedron `{(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)}`. -/
@[expose] def regTetVertZ : Fin 4 → Vec3Z
  | ⟨0, _⟩ => (1, 1, 1)
  | ⟨1, _⟩ => (1, -1, -1)
  | ⟨2, _⟩ => (-1, 1, -1)
  | ⟨3, _⟩ => (-1, -1, 1)

/-- Canonical vertices of the regular tetrahedron in `E3`. -/
@[expose] noncomputable def regTetVertE3 (i : Fin 4) : E3 := toE3Raw (regTetVertZ i)

/-- Outward normal `(1, 1, -1)` of face 0 of the regular tetrahedron. -/
@[expose] noncomputable def regTetN0 : E3 := toE3Raw (1, 1, -1)

@[expose] noncomputable def mkE3 (a b c : ℝ) : E3 :=
  WithLp.toLp 2 (fun i : Fin 3 => match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c)

@[simp] lemma mkE3_zero (a b c : ℝ) : mkE3 a b c 0 = a := rfl
@[simp] lemma mkE3_one (a b c : ℝ) : mkE3 a b c 1 = b := rfl
@[simp] lemma mkE3_two (a b c : ℝ) : mkE3 a b c 2 = c := rfl

/-- Canonical orthonormal `CapFrame` on face 0 (`(1,1,1), (1,-1,-1), (-1,1,-1)`) of the regular tetrahedron. -/
@[expose] noncomputable def regTetFrame0 : CapFrame where
  origin := mkE3 (1 / 3) (1 / 3) (-(1 / 3))
  e1 := mkE3 (-(1 / Real.sqrt 2)) (1 / Real.sqrt 2) 0
  e2 := mkE3 (1 / Real.sqrt 6) (1 / Real.sqrt 6) (2 / Real.sqrt 6)
  n := mkE3 (1 / Real.sqrt 3) (1 / Real.sqrt 3) (-(1 / Real.sqrt 3))
  norm_e1 := by
    have hsq : ‖mkE3 (-(1 / Real.sqrt 2)) (1 / Real.sqrt 2) 0‖ ^ 2 = 1 := by
      rw [norm_sq_E3]; simp only [mkE3_zero, mkE3_one, mkE3_two, div_pow, one_pow, neg_sq,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    nlinarith [norm_nonneg (mkE3 (-(1 / Real.sqrt 2)) (1 / Real.sqrt 2) 0)]
  norm_e2 := by
    have hsq : ‖mkE3 (1 / Real.sqrt 6) (1 / Real.sqrt 6) (2 / Real.sqrt 6)‖ ^ 2 = 1 := by
      rw [norm_sq_E3]; simp only [mkE3_zero, mkE3_one, mkE3_two, div_pow, one_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; ring
    nlinarith [norm_nonneg (mkE3 (1 / Real.sqrt 6) (1 / Real.sqrt 6) (2 / Real.sqrt 6))]
  norm_n := by
    have hsq : ‖mkE3 (1 / Real.sqrt 3) (1 / Real.sqrt 3) (-(1 / Real.sqrt 3))‖ ^ 2 = 1 := by
      rw [norm_sq_E3]; simp only [mkE3_zero, mkE3_one, mkE3_two, div_pow, one_pow, neg_sq,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    nlinarith [norm_nonneg (mkE3 (1 / Real.sqrt 3) (1 / Real.sqrt 3) (-(1 / Real.sqrt 3)))]
  inner_e1_e2 := by rw [inner_E3]; simp [mkE3]
  inner_e1_n := by rw [inner_E3]; simp [mkE3]
  inner_e2_n := by rw [inner_E3]; simp [mkE3]; ring

/-- Convert barycentric `(l0, l1, l2)` to anisotropic 2D rational coords `(l2 - l1, l0 - 1/3)`. -/
@[expose] def baryToPQ (b : ℚ × ℚ × ℚ) : ℚ × ℚ := (b.2.2 - b.2.1, b.1 - 1 / 3)

/-- 2D barycentric determinant `(l1_b - l1_a)(l2_c - l2_a) - (l2_b - l2_a)(l1_c - l1_a)`. -/
@[expose] def baryDet2 (a b c : ℚ × ℚ × ℚ) : ℚ :=
  (b.2.1 - a.2.1) * (c.2.2 - a.2.2) - (b.2.2 - a.2.2) * (c.2.1 - a.2.1)

/-- 3D barycentric-height determinant certifying strict 2D concavity on face `(a, b, c)` at vertex `q`. -/
@[expose] def baryDet3 (a : ℚ × ℚ × ℚ) (za : ℚ) (b : ℚ × ℚ × ℚ) (zb : ℚ)
    (c : ℚ × ℚ × ℚ) (zc : ℚ) (q : ℚ × ℚ × ℚ) (zq : ℚ) : ℚ :=
  let b1 := b.2.1 - a.2.1; let b2 := b.2.2 - a.2.2; let bz := zb - za
  let c1 := c.2.1 - a.2.1; let c2 := c.2.2 - a.2.2; let cz := zc - za
  let q1 := q.2.1 - a.2.1; let q2 := q.2.2 - a.2.2; let qz := zq - za
  b1 * (c2 * qz - cz * q2) - b2 * (c1 * qz - cz * q1) + bz * (c1 * q2 - c2 * q1)

/-- Base 3D point on face 0 of the regular tetrahedron from rational barycentric coords `b`. -/
@[expose] noncomputable def regTetBasePt (b : ℚ × ℚ × ℚ) : E3 :=
  (b.1 : ℝ) • regTetVertE3 0 + (b.2.1 : ℝ) • regTetVertE3 1 + (b.2.2 : ℝ) • regTetVertE3 2

/-- Lifted 3D point on face 0 of the regular tetrahedron at normal-lift height `h`. -/
@[expose] noncomputable def regTetCap0Pt (b : ℚ × ℚ × ℚ) (z : ℚ) (h : ℝ) : E3 :=
  regTetBasePt b + (h * (z : ℝ)) • regTetN0

/-- Exact match between `regTetFrame0.embed (h * √3)` on anisotropic `(√2, √6)` coords and `regTetCap0Pt`! -/
theorem regTetFrame0_embed_eq_cap0Pt (b : ℚ × ℚ × ℚ) (z : ℚ) (h : ℝ)
    (hsum : b.1 + b.2.1 + b.2.2 = 1) :
    regTetFrame0.embed (h * Real.sqrt 3)
      (mkE2 (Real.sqrt 2 * ((baryToPQ b).1 : ℝ)) (Real.sqrt 6 * ((baryToPQ b).2 : ℝ))) (z : ℝ) =
    regTetCap0Pt b z h := by
  have hsumR : (b.1 : ℝ) + (b.2.1 : ℝ) + (b.2.2 : ℝ) = 1 := by exact_mod_cast hsum
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hc2 : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 := by field_simp [hs2]
  have hc3 : Real.sqrt 3 * (1 / Real.sqrt 3) = 1 := by field_simp [hs3]
  have hc6 : Real.sqrt 6 * (1 / Real.sqrt 6) = 1 := by field_simp [hs6]
  have hc62 : Real.sqrt 6 * (2 / Real.sqrt 6) = 2 := by field_simp [hs6]
  rw [E3_ext_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp only [CapFrame.embed, regTetFrame0, regTetCap0Pt, regTetBasePt, regTetVertE3,
      regTetVertZ, regTetN0, baryToPQ, mkE2_apply_zero, mkE2_apply_one, mkE3_zero,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toE3Raw_zero]
    push_cast
    have hmul : Real.sqrt 2 * ((b.2.2 : ℝ) - (b.2.1 : ℝ)) * -(1 / Real.sqrt 2) = -((b.2.2 : ℝ) - (b.2.1 : ℝ)) := by
      calc _ = -((Real.sqrt 2 * (1 / Real.sqrt 2)) * ((b.2.2 : ℝ) - (b.2.1 : ℝ))) := by ring
        _ = -((b.2.2 : ℝ) - (b.2.1 : ℝ)) := by rw [hc2, one_mul]
    have hmul2 : Real.sqrt 6 * ((b.1 : ℝ) - 1 / 3) * (1 / Real.sqrt 6) = (b.1 : ℝ) - 1 / 3 := by
      calc _ = (Real.sqrt 6 * (1 / Real.sqrt 6)) * ((b.1 : ℝ) - 1 / 3) := by ring
        _ = (b.1 : ℝ) - 1 / 3 := by rw [hc6, one_mul]
    have hmul3 : h * Real.sqrt 3 * (z : ℝ) * (1 / Real.sqrt 3) = h * (z : ℝ) := by
      calc _ = (Real.sqrt 3 * (1 / Real.sqrt 3)) * (h * (z : ℝ)) := by ring
        _ = h * (z : ℝ) := by rw [hc3, one_mul]
    rw [hmul, hmul2, hmul3]; linarith
  · simp only [CapFrame.embed, regTetFrame0, regTetCap0Pt, regTetBasePt, regTetVertE3,
      regTetVertZ, regTetN0, baryToPQ, mkE2_apply_zero, mkE2_apply_one, mkE3_one,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toE3Raw_one]
    push_cast
    have hmul : Real.sqrt 2 * ((b.2.2 : ℝ) - (b.2.1 : ℝ)) * (1 / Real.sqrt 2) = (b.2.2 : ℝ) - (b.2.1 : ℝ) := by
      calc _ = (Real.sqrt 2 * (1 / Real.sqrt 2)) * ((b.2.2 : ℝ) - (b.2.1 : ℝ)) := by ring
        _ = (b.2.2 : ℝ) - (b.2.1 : ℝ) := by rw [hc2, one_mul]
    have hmul2 : Real.sqrt 6 * ((b.1 : ℝ) - 1 / 3) * (1 / Real.sqrt 6) = (b.1 : ℝ) - 1 / 3 := by
      calc _ = (Real.sqrt 6 * (1 / Real.sqrt 6)) * ((b.1 : ℝ) - 1 / 3) := by ring
        _ = (b.1 : ℝ) - 1 / 3 := by rw [hc6, one_mul]
    have hmul3 : h * Real.sqrt 3 * (z : ℝ) * (1 / Real.sqrt 3) = h * (z : ℝ) := by
      calc _ = (Real.sqrt 3 * (1 / Real.sqrt 3)) * (h * (z : ℝ)) := by ring
        _ = h * (z : ℝ) := by rw [hc3, one_mul]
    rw [hmul, hmul2, hmul3]; linarith
  · simp only [CapFrame.embed, regTetFrame0, regTetCap0Pt, regTetBasePt, regTetVertE3,
      regTetVertZ, regTetN0, baryToPQ, mkE2_apply_zero, mkE2_apply_one, mkE3_two,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toE3Raw_two]
    push_cast
    have hmul2 : Real.sqrt 6 * ((b.1 : ℝ) - 1 / 3) * (2 / Real.sqrt 6) = 2 * ((b.1 : ℝ) - 1 / 3) := by
      calc _ = (Real.sqrt 6 * (2 / Real.sqrt 6)) * ((b.1 : ℝ) - 1 / 3) := by ring
        _ = 2 * ((b.1 : ℝ) - 1 / 3) := by rw [hc62]
    have hmul3 : h * Real.sqrt 3 * (z : ℝ) * -(1 / Real.sqrt 3) = -(h * (z : ℝ)) := by
      calc _ = -((Real.sqrt 3 * (1 / Real.sqrt 3)) * (h * (z : ℝ))) := by ring
        _ = -(h * (z : ℝ)) := by rw [hc3, one_mul]
    rw [mul_zero, add_zero, hmul2, hmul3]; linarith

/-- Canonical rim-vertex lookup for face `k : Fin 4` of the regular tetrahedron. -/
@[expose] def canonTetRim : Fin 4 → List ℕ
  | ⟨0, _⟩ => [0, 1, 2]
  | ⟨1, _⟩ => [1, 0, 3]
  | ⟨2, _⟩ => [2, 3, 0]
  | ⟨3, _⟩ => [3, 2, 1]

/-- Canonical 4-cap vertex index mapping for a regular tetrahedron with `nCap` vertices per cap. -/
@[expose] def canonTetVmap (nCap : ℕ) (k : Fin 4) : List ℕ :=
  canonTetRim k ++ (List.range (nCap - 3)).map fun r => 4 + k.val * (nCap - 3) + r

/-- Canonical 4-cap triangle list for the `V_4`-symmetric regular tetrahedron. -/
@[expose] def canonTetTris (C0 : CapComplex) : List (ℕ × ℕ × ℕ) :=
  let vmaps := canonTetVmap C0.n
  C0.faces.map (mapCapFace (vmaps 0)) ++
  C0.faces.map (mapCapFace (vmaps 1)) ++
  C0.faces.map (mapCapFace (vmaps 2)) ++
  C0.faces.map (mapCapFace (vmaps 3))

/-- Exact 3D coordinates of all `4 + 4 * (nCap - 3)` vertices of the `V_4`-symmetric 4-cap
regular tetrahedron at normal-lift height `h : ℝ`. -/
@[expose] noncomputable def regTetFamilyPt {nCap : ℕ} (h3 : 3 ≤ nCap)
    (baryQ : Fin nCap → ℚ × ℚ × ℚ) (ZQ : Fin nCap → ℚ) (h : ℝ) (idx : ℕ) : E3 :=
  if h0 : idx < 4 then regTetVertE3 ⟨idx, h0⟩
  else
    let m := nCap - 3
    if hm : 0 < m then
      let off := idx - 4
      let k := off / m
      let r := off % m
      if hk : k < 4 then
        tetIso ⟨k, hk⟩ (regTetCap0Pt (baryQ ⟨3 + r, by have := Nat.mod_lt off hm; omega⟩)
          (ZQ ⟨3 + r, by have := Nat.mod_lt off hm; omega⟩) h)
      else 0
    else 0

lemma tetIso_crossR (k : Fin 4) (u v : E3) :
    crossR (tetIso k u) (tetIso k v) = tetIso k (crossR u v) := by
  fin_cases k <;> rw [E3_ext_iff] <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    simp [tetIso, tetSignTuple, signFlipIso, signFlipE3, crossR] <;> ring

lemma tetIso_inner (k : Fin 4) (u v : E3) :
    inner ℝ (tetIso k u) (tetIso k v) = inner ℝ u v := by
  fin_cases k <;> rw [inner_E3, inner_E3] <;>
    simp [tetIso, tetSignTuple, signFlipIso, signFlipE3] <;> ring

lemma tetIso_sub (k : Fin 4) (u v : E3) :
    tetIso k (u - v) = tetIso k u - tetIso k v := by
  fin_cases k <;> rw [E3_ext_iff] <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    simp [tetIso, tetSignTuple, signFlipIso, signFlipE3] <;> ring

lemma tetIso_zero (k : Fin 4) : tetIso k 0 = 0 := by
  fin_cases k <;> rw [E3_ext_iff] <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    simp [tetIso, tetSignTuple, signFlipIso, signFlipE3]

lemma tetIso_regTetVertE3 (k : Fin 4) (r : Fin 3) :
    tetIso k (regTetVertE3 ⟨r.val, by omega⟩) =
      regTetVertE3 ⟨(canonTetRim k).getD r.val 0, by fin_cases k <;> fin_cases r <;> decide⟩ := by
  fin_cases k <;> fin_cases r <;> rw [E3_ext_iff] <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    simp [tetIso, tetSignTuple, signFlipIso, signFlipE3, regTetVertE3, regTetVertZ, canonTetRim]

lemma regTetCap0Pt_sameCap_det (a b c q : ℚ × ℚ × ℚ) (za zb zc zq : ℚ) (h : ℝ)
    (ha : a.1 + a.2.1 + a.2.2 = 1) (hb : b.1 + b.2.1 + b.2.2 = 1)
    (hc : c.1 + c.2.1 + c.2.2 = 1) (hq : q.1 + q.2.1 + q.2.2 = 1) :
    inner ℝ (crossR (regTetCap0Pt b zb h - regTetCap0Pt a za h)
                    (regTetCap0Pt c zc h - regTetCap0Pt a za h))
            (regTetCap0Pt q zq h - regTetCap0Pt a za h) =
      12 * h * (baryDet3 a za b zb c zc q zq : ℝ) := by
  have haR : (a.1 : ℝ) + (a.2.1 : ℝ) + (a.2.2 : ℝ) = 1 := by exact_mod_cast ha
  have hbR : (b.1 : ℝ) + (b.2.1 : ℝ) + (b.2.2 : ℝ) = 1 := by exact_mod_cast hb
  have hcR : (c.1 : ℝ) + (c.2.1 : ℝ) + (c.2.2 : ℝ) = 1 := by exact_mod_cast hc
  have hqR : (q.1 : ℝ) + (q.2.1 : ℝ) + (q.2.2 : ℝ) = 1 := by exact_mod_cast hq
  rw [inner_E3]
  simp only [regTetCap0Pt, regTetBasePt, regTetVertE3, regTetVertZ, regTetN0, baryDet3,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    crossR_zero, crossR_one, crossR_two, toE3Raw_zero, toE3Raw_one, toE3Raw_two]
  push_cast
  have ha0 : (a.1 : ℝ) = 1 - (a.2.1 : ℝ) - (a.2.2 : ℝ) := by linarith
  have hb0 : (b.1 : ℝ) = 1 - (b.2.1 : ℝ) - (b.2.2 : ℝ) := by linarith
  have hc0 : (c.1 : ℝ) = 1 - (c.2.1 : ℝ) - (c.2.2 : ℝ) := by linarith
  have hq0 : (q.1 : ℝ) = 1 - (q.2.1 : ℝ) - (q.2.2 : ℝ) := by linarith
  rw [ha0, hb0, hc0, hq0]
  ring

lemma regTetCap0Pt_normal_zero (a b c : ℚ × ℚ × ℚ) (za zb zc : ℚ)
    (ha : a.1 + a.2.1 + a.2.2 = 1) (hb : b.1 + b.2.1 + b.2.2 = 1) (hc : c.1 + c.2.1 + c.2.2 = 1) :
    crossR (regTetCap0Pt b zb 0 - regTetCap0Pt a za 0)
           (regTetCap0Pt c zc 0 - regTetCap0Pt a za 0) =
      (4 * (baryDet2 a b c : ℝ)) • regTetN0 := by
  have haR : (a.1 : ℝ) + (a.2.1 : ℝ) + (a.2.2 : ℝ) = 1 := by exact_mod_cast ha
  have hbR : (b.1 : ℝ) + (b.2.1 : ℝ) + (b.2.2 : ℝ) = 1 := by exact_mod_cast hb
  have hcR : (c.1 : ℝ) + (c.2.1 : ℝ) + (c.2.2 : ℝ) = 1 := by exact_mod_cast hc
  have ha0 : (a.1 : ℝ) = 1 - (a.2.1 : ℝ) - (a.2.2 : ℝ) := by linarith
  have hb0 : (b.1 : ℝ) = 1 - (b.2.1 : ℝ) - (b.2.2 : ℝ) := by linarith
  have hc0 : (c.1 : ℝ) = 1 - (c.2.1 : ℝ) - (c.2.2 : ℝ) := by linarith
  rw [E3_ext_iff]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [regTetCap0Pt, regTetBasePt, regTetVertE3, regTetVertZ, regTetN0, baryDet2,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      crossR_zero, crossR_one, crossR_two, toE3Raw_zero, toE3Raw_one, toE3Raw_two] <;>
    (push_cast; rw [ha0, hb0, hc0]; ring)

lemma inner_regTetN0_basePt (b : ℚ × ℚ × ℚ) (hb : b.1 + b.2.1 + b.2.2 = 1) :
    inner ℝ regTetN0 (regTetBasePt b) = 1 := by
  have hbR : (b.1 : ℝ) + (b.2.1 : ℝ) + (b.2.2 : ℝ) = 1 := by exact_mod_cast hb
  rw [inner_E3]
  simp only [regTetN0, regTetBasePt, regTetVertE3, regTetVertZ,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toE3Raw_zero, toE3Raw_one, toE3Raw_two]
  push_cast; linarith

lemma inner_regTetN0_otherCap (k : Fin 4) (hk : k ≠ 0) (b : ℚ × ℚ × ℚ)
    (hb : b.1 + b.2.1 + b.2.2 = 1) (hb0 : 0 < b.1) (hb1 : 0 < b.2.1) (hb2 : 0 < b.2.2) :
    inner ℝ regTetN0 (tetIso k (regTetBasePt b)) < 1 := by
  have hbR : (b.1 : ℝ) + (b.2.1 : ℝ) + (b.2.2 : ℝ) = 1 := by exact_mod_cast hb
  have h0R : (0 : ℝ) < b.1 := by exact_mod_cast hb0
  have h1R : (0 : ℝ) < b.2.1 := by exact_mod_cast hb1
  have h2R : (0 : ℝ) < b.2.2 := by exact_mod_cast hb2
  fin_cases k
  · exact absurd rfl hk
  · rw [inner_E3]
    simp only [regTetN0, tetIso, tetSignTuple, signFlipIso, signFlipE3, regTetBasePt,
      regTetVertE3, regTetVertZ, IsometryEquiv.coe_mk, Equiv.coe_fn_mk,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toE3Raw_zero, toE3Raw_one, toE3Raw_two]
    push_cast; linarith
  · rw [inner_E3]
    simp only [regTetN0, tetIso, tetSignTuple, signFlipIso, signFlipE3, regTetBasePt,
      regTetVertE3, regTetVertZ, IsometryEquiv.coe_mk, Equiv.coe_fn_mk,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toE3Raw_zero, toE3Raw_one, toE3Raw_two]
    push_cast; linarith
  · rw [inner_E3]
    simp only [regTetN0, tetIso, tetSignTuple, signFlipIso, signFlipE3, regTetBasePt,
      regTetVertE3, regTetVertZ, IsometryEquiv.coe_mk, Equiv.coe_fn_mk,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toE3Raw_zero, toE3Raw_one, toE3Raw_two]
    push_cast; linarith

lemma inner_regTetN0_tetV3 : inner ℝ regTetN0 (regTetVertE3 3) = -3 := by
  rw [inner_E3]
  simp [regTetN0, regTetVertE3, regTetVertZ]
  norm_num

lemma det_regTetNormals :
    inner ℝ (crossR (tetIso 0 regTetN0) (tetIso 1 regTetN0)) (tetIso 2 regTetN0) ≠ 0 := by
  rw [inner_E3]
  simp [tetIso, tetSignTuple, signFlipIso, signFlipE3, regTetN0, crossR]
  norm_num

private lemma continuous_crossR_fn {f1 f2 : ℝ → E3} (hf1 : Continuous f1) (hf2 : Continuous f2) :
    Continuous (fun h => crossR (f1 h) (f2 h)) := by
  have hc : ∀ idx : Fin 3, Continuous (fun h => (crossR (f1 h) (f2 h)) idx) := by
    intro idx
    have hf1c : ∀ j : Fin 3, Continuous (fun h => f1 h j) := fun j => (PiLp.continuous_apply 2 _ j).comp hf1
    have hf2c : ∀ j : Fin 3, Continuous (fun h => f2 h j) := fun j => (PiLp.continuous_apply 2 _ j).comp hf2
    fin_cases idx <;> simp only [crossR_zero, crossR_one, crossR_two]
    · exact ((hf1c 1).mul (hf2c 2)).sub ((hf1c 2).mul (hf2c 1))
    · exact ((hf1c 2).mul (hf2c 0)).sub ((hf1c 0).mul (hf2c 2))
    · exact ((hf1c 0).mul (hf2c 1)).sub ((hf1c 1).mul (hf2c 0))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi hc)

private lemma exists_intMesh_of_rat_pts {n : ℕ} (pts : Fin n → E3)
    (hrat : ∀ i : Fin n, ∀ c : Fin 3, ∃ q : ℚ, pts i c = (q : ℝ))
    (tris : List (ℕ × ℕ × ℕ)) :
    ∃ M : IntMesh, M.verts.length = n ∧ M.q0 = (0, 0, 0) ∧ M.tris = tris ∧
      ∀ i : Fin n, M.pt i.val = pts i := by
  classical
  let qpt : Fin n → ℚ × ℚ × ℚ := fun i =>
    ((hrat i 0).choose, (hrat i 1).choose, (hrat i 2).choose)
  have hqpt : ∀ i : Fin n,
      pts i 0 = ((qpt i).1 : ℝ) ∧ pts i 1 = ((qpt i).2.1 : ℝ) ∧ pts i 2 = ((qpt i).2.2 : ℝ) :=
    fun i => ⟨(hrat i 0).choose_spec, (hrat i 1).choose_spec, (hrat i 2).choose_spec⟩
  let D : ℕ := ∏ i : Fin n, ((qpt i).1.den * (qpt i).2.1.den * (qpt i).2.2.den)
  have hD_pos : 0 < D := by
    apply Finset.prod_pos
    intro i _
    exact Nat.mul_pos (Nat.mul_pos (qpt i).1.pos (qpt i).2.1.pos) (qpt i).2.2.pos
  have hdvd : ∀ i : Fin n,
      (qpt i).1.den ∣ D ∧ (qpt i).2.1.den ∣ D ∧ (qpt i).2.2.den ∣ D := by
    intro i
    have hprod : (qpt i).1.den * (qpt i).2.1.den * (qpt i).2.2.den ∣ D :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact ⟨dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) hprod,
           dvd_trans (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _)) hprod,
           dvd_trans (dvd_mul_left _ _) hprod⟩
  let toZ (q : ℚ) : ℤ := q.num * Int.ofNat (D / q.den)
  have htoZ : ∀ (q : ℚ), q.den ∣ D → ((D : ℝ)⁻¹ * (toZ q : ℝ)) = (q : ℝ) := by
    intro q hdiv
    have hDR : (D : ℝ) ≠ 0 := (Nat.cast_pos.mpr hD_pos).ne'
    have hqR : (q.den : ℝ) ≠ 0 := (Nat.cast_pos.mpr q.pos).ne'
    have hmul : (D / q.den : ℕ) * q.den = D := Nat.div_mul_cancel hdiv
    have hmulR : ((D / q.den : ℕ) : ℝ) * (q.den : ℝ) = (D : ℝ) := by exact_mod_cast hmul
    rw [Rat.cast_def]
    dsimp only [toZ]
    push_cast
    rw [inv_mul_eq_div, div_eq_div_iff hDR hqR]
    calc (q.num : ℝ) * ((D / q.den : ℕ) : ℝ) * (q.den : ℝ)
        = (q.num : ℝ) * (((D / q.den : ℕ) : ℝ) * (q.den : ℝ)) := by ring
      _ = (q.num : ℝ) * (D : ℝ) := by rw [hmulR]
  let verts : List Vec3Z := (List.finRange n).map fun i =>
    (toZ (qpt i).1, toZ (qpt i).2.1, toZ (qpt i).2.2)
  refine ⟨⟨D, hD_pos, verts, (0, 0, 0), tris⟩, by simp [verts], rfl, rfl, fun i => ?_⟩
  have hptZ : verts.getD i.val (0, 0, 0) = (toZ (qpt i).1, toZ (qpt i).2.1, toZ (qpt i).2.2) := by
    rw [list_getD_eq_getElem _ _ (by simp [verts])]
    simp [verts]
  rw [E3_ext_iff]
  unfold IntMesh.pt IntMesh.toE3 IntMesh.ptZ
  simp only [hptZ, PiLp.smul_apply, smul_eq_mul, toE3Raw_zero, toE3Raw_one, toE3Raw_two]
  exact ⟨(htoZ _ (hdvd i).1).trans (hqpt i).1.symm,
         (htoZ _ (hdvd i).2.1).trans (hqpt i).2.1.symm,
         (htoZ _ (hdvd i).2.2).trans (hqpt i).2.2.symm⟩

private lemma canonTetRim_len (k : Fin 4) : (canonTetRim k).length = 3 := by
  fin_cases k <;> rfl

private lemma canonTetVmap_getD_lt3 {nCap : ℕ} (k : Fin 4) {v : ℕ} (hv : v < 3) :
    (canonTetVmap nCap k).getD v 0 = (canonTetRim k).getD v 0 := by
  unfold canonTetVmap
  have hlen := canonTetRim_len k
  rw [list_getD_eq_getElem _ _ (by simp [hlen]; omega),
      list_getD_eq_getElem _ _ (by omega),
      List.getElem_append_left (by omega)]

private lemma canonTetVmap_getD_ge3 {nCap : ℕ} (k : Fin 4) {v : ℕ} (hv3 : 3 ≤ v) (hvn : v < nCap) :
    (canonTetVmap nCap k).getD v 0 = 4 + k.val * (nCap - 3) + (v - 3) := by
  unfold canonTetVmap
  have hlen := canonTetRim_len k
  rw [list_getD_eq_getElem _ _ (by simp [hlen]; omega), List.getElem_append_right (by omega)]
  simp [hlen]

private lemma canonTetRim_getD_lt4 (k : Fin 4) {v : ℕ} (hv : v < 3) :
    (canonTetRim k).getD v 0 < 4 := by
  have : ∀ (k : Fin 4) (r : Fin 3), (canonTetRim k).getD r.val 0 < 4 := by decide
  exact this k ⟨v, hv⟩

private lemma canonTetVmap_lt {nCap : ℕ} (h3 : 3 < nCap) (k : Fin 4) (v : Fin nCap) :
    (canonTetVmap nCap k).getD v.val 0 < 4 + 4 * (nCap - 3) := by
  by_cases hv : v.val < 3
  · rw [canonTetVmap_getD_lt3 k hv]
    have := canonTetRim_getD_lt4 k hv; omega
  · rw [canonTetVmap_getD_ge3 k (Nat.le_of_not_lt hv) v.isLt]
    have hk : k.val ≤ 3 := by omega
    have hvn := v.isLt
    have hmul : k.val * (nCap - 3) ≤ 3 * (nCap - 3) := Nat.mul_le_mul_right _ hk
    omega

private lemma regTetFamilyPt_vmap {nCap : ℕ} (h3 : 3 < nCap)
    (baryQ : Fin nCap → ℚ × ℚ × ℚ) (ZQ : Fin nCap → ℚ)
    (hbary_rim0 : baryQ ⟨0, by omega⟩ = (1, 0, 0))
    (hbary_rim1 : baryQ ⟨1, by omega⟩ = (0, 1, 0))
    (hbary_rim2 : baryQ ⟨2, by omega⟩ = (0, 0, 1))
    (hZ_rim0 : ZQ ⟨0, by omega⟩ = 0)
    (hZ_rim1 : ZQ ⟨1, by omega⟩ = 0)
    (hZ_rim2 : ZQ ⟨2, by omega⟩ = 0)
    (h : ℝ) (k : Fin 4) (v : Fin nCap) :
    regTetFamilyPt (by omega) baryQ ZQ h ((canonTetVmap nCap k).getD v.val 0) =
      tetIso k (regTetCap0Pt (baryQ v) (ZQ v) h) := by
  have hm_pos : 0 < nCap - 3 := by omega
  by_cases hv : v.val < 3
  · have hrim_eq : regTetCap0Pt (baryQ v) (ZQ v) h = regTetVertE3 ⟨v.val, by omega⟩ := by
      rcases v with ⟨vv, hvv⟩
      dsimp only at hv
      match vv with
      | 0 => rw [hbary_rim0, hZ_rim0]; simp [regTetCap0Pt, regTetBasePt]
      | 1 => rw [hbary_rim1, hZ_rim1]; simp [regTetCap0Pt, regTetBasePt]
      | 2 => rw [hbary_rim2, hZ_rim2]; simp [regTetCap0Pt, regTetBasePt]
      | _ + 3 => omega
    rw [hrim_eq, canonTetVmap_getD_lt3 k hv]
    have hlt4 := canonTetRim_getD_lt4 k hv
    unfold regTetFamilyPt
    simp only [hlt4, ↓reduceDIte]
    exact (tetIso_regTetVertE3 k ⟨v.val, hv⟩).symm
  · rw [canonTetVmap_getD_ge3 k (Nat.le_of_not_lt hv) v.isLt]
    unfold regTetFamilyPt
    have hnot4 : ¬ (4 + k.val * (nCap - 3) + (v.val - 3) < 4) := by omega
    have hsub4 : 4 + k.val * (nCap - 3) + (v.val - 3) - 4 = k.val * (nCap - 3) + (v.val - 3) := by omega
    have hdiv : (k.val * (nCap - 3) + (v.val - 3)) / (nCap - 3) = k.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hmod : (k.val * (nCap - 3) + (v.val - 3)) % (nCap - 3) = v.val - 3 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    simp only [hnot4, ↓reduceDIte, hm_pos, hsub4, hdiv, hmod, k.isLt]
    have hv3 : 3 ≤ v.val := Nat.le_of_not_lt hv
    have hvn := v.isLt
    have hv_eq : (⟨3 + (v.val - 3), by omega⟩ : Fin nCap) = v := Fin.ext (by dsimp; omega)
    rw [hv_eq]

private lemma regTetFamilyPt_zero_inj {nCap : ℕ} (h3 : 3 < nCap)
    (baryQ : Fin nCap → ℚ × ℚ × ℚ) (ZQ : Fin nCap → ℚ)
    (hbary_sum : ∀ v : Fin nCap, (baryQ v).1 + (baryQ v).2.1 + (baryQ v).2.2 = 1)
    (hbary_int : ∀ v : Fin nCap, 3 ≤ v.val →
      0 < (baryQ v).1 ∧ 0 < (baryQ v).2.1 ∧ 0 < (baryQ v).2.2 ∧ 0 < ZQ v)
    (hbary_inj : Function.Injective baryQ)
    (j1 j2 : Fin (4 + 4 * (nCap - 3))) (hne : j1 ≠ j2) :
    regTetFamilyPt (by omega) baryQ ZQ 0 j1.val ≠ regTetFamilyPt (by omega) baryQ ZQ 0 j2.val := by
  have hm_pos : 0 < nCap - 3 := by omega
  have hchar_tet : ∀ (r : Fin 4) (k : Fin 4),
      inner ℝ (tetIso k regTetN0) (regTetVertE3 r) = if (r.val ∈ canonTetRim k) then 1 else -3 := by
    intro r k; fin_cases r <;> fin_cases k <;> rw [inner_E3] <;>
      simp [tetIso, tetSignTuple, signFlipIso, signFlipE3, regTetN0, regTetVertE3, regTetVertZ, canonTetRim] <;>
      norm_num
  have hchar_int : ∀ (k0 k : Fin 4) (v : Fin nCap), 3 ≤ v.val →
      (k = k0 → inner ℝ (tetIso k regTetN0) (tetIso k0 (regTetBasePt (baryQ v))) = 1) ∧
      (k ≠ k0 → inner ℝ (tetIso k regTetN0) (tetIso k0 (regTetBasePt (baryQ v))) < 1) := by
    intro k0 k v hv
    constructor
    · rintro rfl; rw [tetIso_inner]; exact inner_regTetN0_basePt _ (hbary_sum v)
    · intro hne_k
      have hinv : tetIso k (tetIso k0 (regTetBasePt (baryQ v))) =
          tetIso ⟨(k.val ^^^ k0.val) % 4, Nat.mod_lt _ (by decide)⟩ (regTetBasePt (baryQ v)) := by
        fin_cases k <;> fin_cases k0 <;> rw [E3_ext_iff] <;>
          refine ⟨?_, ?_, ?_⟩ <;> simp [tetIso, tetSignTuple, signFlipIso, signFlipE3]
      have hne_xor : (⟨(k.val ^^^ k0.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) ≠ 0 := by
        fin_cases k <;> fin_cases k0 <;> simp_all
      have h1 : inner ℝ (tetIso k regTetN0) (tetIso k0 (regTetBasePt (baryQ v))) =
          inner ℝ regTetN0 (tetIso k (tetIso k0 (regTetBasePt (baryQ v)))) := by
        have hself : tetIso k (tetIso k regTetN0) = regTetN0 := (tetIso k).left_inv regTetN0
        calc inner ℝ (tetIso k regTetN0) (tetIso k0 (regTetBasePt (baryQ v)))
            = inner ℝ (tetIso k (tetIso k regTetN0)) (tetIso k (tetIso k0 (regTetBasePt (baryQ v)))) :=
                (tetIso_inner k _ _).symm
          _ = inner ℝ regTetN0 (tetIso k (tetIso k0 (regTetBasePt (baryQ v)))) := by rw [hself]
      rw [h1, hinv]
      have hint := hbary_int v hv
      exact inner_regTetN0_otherCap _ hne_xor _ (hbary_sum v) hint.1 hint.2.1 hint.2.2.1
  have hbase_inj : Function.Injective (fun v : Fin nCap => regTetBasePt (baryQ v)) := by
    intro u v huv
    apply hbary_inj
    have h0 := congrArg (fun x : E3 => x 0) huv
    have h1 := congrArg (fun x : E3 => x 1) huv
    have h2 := congrArg (fun x : E3 => x 2) huv
    simp only [regTetBasePt, regTetVertE3, regTetVertZ, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, toE3Raw_zero, toE3Raw_one, toE3Raw_two] at h0 h1 h2
    push_cast at h0 h1 h2
    have hb0 : ((baryQ u).1 : ℝ) = ((baryQ v).1 : ℝ) := by linarith
    have hb1 : ((baryQ u).2.1 : ℝ) = ((baryQ v).2.1 : ℝ) := by linarith
    have hb2 : ((baryQ u).2.2 : ℝ) = ((baryQ v).2.2 : ℝ) := by linarith
    exact Prod.ext (Rat.cast_injective hb0) (Prod.ext (Rat.cast_injective hb1) (Rat.cast_injective hb2))
  have htet_ne : ∀ r1 r2 : Fin 4, r1 ≠ r2 → regTetVertE3 r1 ≠ regTetVertE3 r2 := by
    intro r1 r2 hne_r heq
    fin_cases r1 <;> fin_cases r2
    all_goals first
      | exact absurd rfl hne_r
      | (have h0 := congrArg (fun x : E3 => x 0) heq; have h1' := congrArg (fun x : E3 => x 1) heq;
         have h2' := congrArg (fun x : E3 => x 2) heq;
         simp [regTetVertE3, regTetVertZ] at h0 h1' h2'; linarith)
  intro heq
  by_cases h1 : j1.val < 4 <;> by_cases h2 : j2.val < 4
  · unfold regTetFamilyPt at heq
    simp only [h1, h2, ↓reduceDIte] at heq
    exact htet_ne ⟨j1.val, h1⟩ ⟨j2.val, h2⟩ (fun h => hne (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h))) heq
  · have hk2 : (j2.val - 4) / (nCap - 3) < 4 := Nat.div_lt_of_lt_mul (by have := j2.isLt; omega)
    unfold regTetFamilyPt at heq
    simp only [h1, h2, ↓reduceDIte, hm_pos, hk2, regTetCap0Pt, zero_mul, zero_smul, add_zero] at heq
    set r1 : Fin 4 := ⟨j1.val, h1⟩
    set k2 : Fin 4 := ⟨(j2.val - 4) / (nCap - 3), hk2⟩
    have hex_k : ∃ k : Fin 4, k ≠ k2 ∧ r1.val ∈ canonTetRim k := by
      have : ∀ r k2 : Fin 4, ∃ k : Fin 4, k ≠ k2 ∧ r.val ∈ canonTetRim k := by decide
      exact this r1 k2
    obtain ⟨k, hk_ne, hk_mem⟩ := hex_k
    have hL : inner ℝ (tetIso k regTetN0) (regTetVertE3 r1) = 1 := by
      rw [hchar_tet r1 k, if_pos hk_mem]
    have hR := (hchar_int k2 k ⟨3 + (j2.val - 4) % (nCap - 3), by have := Nat.mod_lt (j2.val - 4) hm_pos; omega⟩ (by simp)).2 hk_ne
    rw [heq] at hL; linarith
  · have hk1 : (j1.val - 4) / (nCap - 3) < 4 := Nat.div_lt_of_lt_mul (by have := j1.isLt; omega)
    unfold regTetFamilyPt at heq
    simp only [h1, h2, ↓reduceDIte, hm_pos, hk1, regTetCap0Pt, zero_mul, zero_smul, add_zero] at heq
    set r2 : Fin 4 := ⟨j2.val, h2⟩
    set k1 : Fin 4 := ⟨(j1.val - 4) / (nCap - 3), hk1⟩
    have hex_k : ∃ k : Fin 4, k ≠ k1 ∧ r2.val ∈ canonTetRim k := by
      have : ∀ r k1 : Fin 4, ∃ k : Fin 4, k ≠ k1 ∧ r.val ∈ canonTetRim k := by decide
      exact this r2 k1
    obtain ⟨k, hk_ne, hk_mem⟩ := hex_k
    have hR : inner ℝ (tetIso k regTetN0) (regTetVertE3 r2) = 1 := by
      rw [hchar_tet r2 k, if_pos hk_mem]
    have hL := (hchar_int k1 k ⟨3 + (j1.val - 4) % (nCap - 3), by have := Nat.mod_lt (j1.val - 4) hm_pos; omega⟩ (by simp)).2 hk_ne
    rw [← heq] at hR; linarith
  · have hk1 : (j1.val - 4) / (nCap - 3) < 4 := Nat.div_lt_of_lt_mul (by have := j1.isLt; omega)
    have hk2 : (j2.val - 4) / (nCap - 3) < 4 := Nat.div_lt_of_lt_mul (by have := j2.isLt; omega)
    unfold regTetFamilyPt at heq
    simp only [h1, h2, ↓reduceDIte, hm_pos, hk1, hk2, regTetCap0Pt, zero_mul, zero_smul, add_zero] at heq
    set k1 : Fin 4 := ⟨(j1.val - 4) / (nCap - 3), hk1⟩
    set k2 : Fin 4 := ⟨(j2.val - 4) / (nCap - 3), hk2⟩
    by_cases hk_eq : k1 = k2
    · rw [hk_eq] at heq
      have hv_eq := hbase_inj ((tetIso k2).injective heq)
      have hmod_eq : (j1.val - 4) % (nCap - 3) = (j2.val - 4) % (nCap - 3) := by
        have hval : 3 + (j1.val - 4) % (nCap - 3) = 3 + (j2.val - 4) % (nCap - 3) :=
          congrArg Fin.val hv_eq
        omega
      have hdiv_eq : (j1.val - 4) / (nCap - 3) = (j2.val - 4) / (nCap - 3) :=
        congrArg Fin.val hk_eq
      have h1_dm := Nat.div_add_mod (j1.val - 4) (nCap - 3)
      have h2_dm := Nat.div_add_mod (j2.val - 4) (nCap - 3)
      have hmul_eq : (nCap - 3) * ((j1.val - 4) / (nCap - 3)) = (nCap - 3) * ((j2.val - 4) / (nCap - 3)) :=
        congrArg (fun t => (nCap - 3) * t) hdiv_eq
      have h1_ge : 4 ≤ j1.val := Nat.le_of_not_lt h1
      have h2_ge : 4 ≤ j2.val := Nat.le_of_not_lt h2
      exact hne (Fin.ext (by omega))
    · have hL := (hchar_int k1 k1 ⟨3 + (j1.val - 4) % (nCap - 3), by have := Nat.mod_lt (j1.val - 4) hm_pos; omega⟩ (by dsimp; omega)).1 rfl
      have hR := (hchar_int k2 k1 ⟨3 + (j2.val - 4) % (nCap - 3), by have := Nat.mod_lt (j2.val - 4) hm_pos; omega⟩ (by dsimp; omega)).2 hk_eq
      rw [heq] at hL; linarith

private lemma tetIso_zero_apply (x : E3) : tetIso 0 x = x := by
  rw [E3_ext_iff]; refine ⟨?_, ?_, ?_⟩ <;> simp [tetIso, tetSignTuple, signFlipIso, signFlipE3]

private lemma tetIso_comp (k k0 : Fin 4) (x : E3) :
    tetIso k (tetIso k0 x) = tetIso ⟨(k.val ^^^ k0.val) % 4, Nat.mod_lt _ (by decide)⟩ x := by
  fin_cases k <;> fin_cases k0 <;> rw [E3_ext_iff] <;>
    refine ⟨?_, ?_, ?_⟩ <;> simp [tetIso, tetSignTuple, signFlipIso, signFlipE3]

private lemma tetIso_perm_vert (k r : Fin 4) : ∃ r' : Fin 4, tetIso k (regTetVertE3 r) = regTetVertE3 r' := by
  refine ⟨⟨(k.val ^^^ r.val) % 4, Nat.mod_lt _ (by decide)⟩, ?_⟩
  fin_cases k <;> fin_cases r <;> rw [E3_ext_iff] <;>
    refine ⟨?_, ?_, ?_⟩ <;> simp [tetIso, tetSignTuple, signFlipIso, signFlipE3, regTetVertE3, regTetVertZ]

private lemma tetIso_coord_sign (k : Fin 4) (x : E3) (c : Fin 3) :
    tetIso k x c = x c ∨ tetIso k x c = -(x c) := by
  fin_cases k <;> fin_cases c
  all_goals first
    | (left; simp [tetIso, tetSignTuple, signFlipIso, signFlipE3]; done)
    | (right; simp [tetIso, tetSignTuple, signFlipIso, signFlipE3]; done)

private lemma checkStrictlySortedTris_eq :
    ∀ l : List (ℕ × ℕ × ℕ), checkStrictlySortedTris l = isStrictlySorted ltTriNat l
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    simp only [checkStrictlySortedTris, isStrictlySorted, checkStrictlySortedTris_eq (y :: rest)]

set_option maxHeartbeats 800000 in
/-- **4-Cap Regular Tetrahedron `h → 0⁺` Asymptotic Counterexample Master Theorem:**
Given ANY 3-rim strictly concave rational cap `(C0, baryQ, ZQ)` on face 0 of the regular
tetrahedron together with combinatorial dual tree `dualTree` and an asymptotic `s → 0⁺`
non-unfoldability proof on cap 0, constructs an EXPLICIT rational strictly convex triangulated
polyhedron `S` with `S.card = 4 + 4 * (C0.n - 3)`, `(faces S).card = 4 * C0.faces.length`,
`MinVertexDegreeGE S d`, and `HasNoNet (faces S)`! -/
theorem regTet_asymptotic_counterexample
    (C0 : CapComplex) (hRim3 : C0.nRim = 3) (hIntPos : 3 < C0.n)
    (baryQ : Fin C0.n → ℚ × ℚ × ℚ) (ZQ : Fin C0.n → ℚ)
    (dualTree : List (ℕ × ℕ)) (d : ℕ) (hd3 : 3 ≤ d)
    (htrisValid : (canonTetTris C0).all (fun (a, b, c) =>
      let nV := 4 + 4 * (C0.n - 3)
      decide (a < nV) && decide (b < nV) && decide (c < nV) &&
      decide (a ≠ b) && decide (b ≠ c) && decide (c ≠ a)) = true)
    (hclosed : let sf := msort lePairNat (fwdEdges (canonTetTris C0))
      let sr := msort lePairNat (revEdges (canonTetTris C0))
      isStrictlySorted ltPairNat sf && (sf == sr) = true)
    (hminDeg : checkMinDegree (4 + 4 * (C0.n - 3)) (canonTetTris C0) d = true)
    (hdualTree : checkDualTree (canonTetTris C0) dualTree = true)
    (hpart4 : checkFourCapPartitionTris (canonTetTris C0) (fun _ => C0) (canonTetVmap C0.n) = true)
    (hbary_rim0 : baryQ ⟨0, by omega⟩ = (1, 0, 0))
    (hbary_rim1 : baryQ ⟨1, by omega⟩ = (0, 1, 0))
    (hbary_rim2 : baryQ ⟨2, by omega⟩ = (0, 0, 1))
    (hZ_rim0 : ZQ ⟨0, by omega⟩ = 0)
    (hZ_rim1 : ZQ ⟨1, by omega⟩ = 0)
    (hZ_rim2 : ZQ ⟨2, by omega⟩ = 0)
    (hbary_sum : ∀ v : Fin C0.n, (baryQ v).1 + (baryQ v).2.1 + (baryQ v).2.2 = 1)
    (hbary_int : ∀ v : Fin C0.n, 3 ≤ v.val →
      0 < (baryQ v).1 ∧ 0 < (baryQ v).2.1 ∧ 0 < (baryQ v).2.2 ∧ 0 < ZQ v)
    (hbary_inj : Function.Injective baryQ)
    (hface_ccw : ∀ i : C0.FaceIdx,
      0 < baryDet2 (baryQ C0.faces[i].1) (baryQ C0.faces[i].2.1) (baryQ C0.faces[i].2.2))
    (hconcave : ∀ i : C0.FaceIdx, ∀ q : Fin C0.n,
      q ≠ C0.faces[i].1 → q ≠ C0.faces[i].2.1 → q ≠ C0.faces[i].2.2 →
      baryDet3 (baryQ C0.faces[i].1) (ZQ C0.faces[i].1)
               (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1)
               (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2)
               (baryQ q) (ZQ q) < 0)
    (hcap0_noNet : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ∀ ψ, ¬ IsNet (C0.faceFinsets (fun v => regTetCap0Pt (baryQ v) (ZQ v) (s / Real.sqrt 3))) ψ) :
    ∃ S : Finset E3, S.card = 4 + 4 * (C0.n - 3) ∧ IsRationalPolytope S ∧
      IsTriangulatedPolytope S ∧ (faces S).card = 4 * C0.faces.length ∧
      MinVertexDegreeGE S d ∧ HasNoNet (faces S) := by
  classical
  let tris := canonTetTris C0
  let nV : ℕ := 4 + 4 * (C0.n - 3)
  let vmaps : Fin 4 → List ℕ := canonTetVmap C0.n
  let pts : ℝ → Fin nV → E3 := fun h j => regTetFamilyPt (by omega) baryQ ZQ h j.val
  have hm_pos : 0 < C0.n - 3 := by omega
  have htris_len : tris.length = 4 * C0.faces.length := by
    simp only [tris, canonTetTris, List.length_append, List.length_map]; ring
  have hvmap_lt : ∀ (k : Fin 4) (v : Fin C0.n), (vmaps k).getD v.val 0 < nV :=
    canonTetVmap_lt hIntPos
  have hpts_vmap : ∀ (h : ℝ) (k : Fin 4) (v : Fin C0.n),
      regTetFamilyPt (by omega) baryQ ZQ h ((vmaps k).getD v.val 0) =
        tetIso k (regTetCap0Pt (baryQ v) (ZQ v) h) :=
    regTetFamilyPt_vmap hIntPos baryQ ZQ hbary_rim0 hbary_rim1 hbary_rim2 hZ_rim0 hZ_rim1 hZ_rim2
  have hcont_cap0 : ∀ v : Fin C0.n, Continuous (fun h : ℝ => regTetCap0Pt (baryQ v) (ZQ v) h) := by
    intro v; unfold regTetCap0Pt; fun_prop
  have hcont_pt : ∀ j : Fin nV, Continuous (fun h : ℝ => pts h j) := by
    intro j; dsimp only [pts]; unfold regTetFamilyPt
    dsimp only
    split_ifs
    · exact continuous_const
    · exact (tetIso _).continuous.comp (hcont_cap0 _)
    · exact continuous_const
  -- Condition A: other-cap vertices strictly inside cap-0 faces for `0 < h ≤ h1`.
  have hcond_other : ∀ (i : C0.FaceIdx) (j : Fin nV),
      (¬ ∃ q : Fin C0.n, (vmaps 0).getD q.val 0 = j.val) →
      ∃ h1 > 0, ∀ h : ℝ, 0 < h → h ≤ h1 →
        inner ℝ (crossR (regTetCap0Pt (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1) h -
                         regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h)
                        (regTetCap0Pt (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2) h -
                         regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h))
                (pts h j - regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h) < 0 := by
    intro i j hj_not0
    let g : ℝ → ℝ := fun h =>
      inner ℝ (crossR (regTetCap0Pt (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1) h -
                       regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h)
                      (regTetCap0Pt (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2) h -
                       regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h))
              (pts h j - regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h)
    have hg_cont : Continuous g :=
      (continuous_crossR_fn ((hcont_cap0 _).sub (hcont_cap0 _)) ((hcont_cap0 _).sub (hcont_cap0 _))).inner
        ((hcont_pt j).sub (hcont_cap0 _))
    have hg0 : g 0 < 0 := by
      dsimp only [g]
      rw [regTetCap0Pt_normal_zero _ _ _ _ _ _ (hbary_sum _) (hbary_sum _) (hbary_sum _),
        real_inner_smul_left, inner_sub_right]
      have hpa0 : regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) 0 =
          regTetBasePt (baryQ C0.faces[i].1) := by simp [regTetCap0Pt]
      rw [hpa0, inner_regTetN0_basePt _ (hbary_sum _)]
      have hdet_pos : (0 : ℝ) < 4 * (baryDet2 (baryQ C0.faces[i].1) (baryQ C0.faces[i].2.1)
          (baryQ C0.faces[i].2.2) : ℝ) := by have := hface_ccw i; positivity
      have hj_lt1 : inner ℝ regTetN0 (pts 0 j) < 1 := by
        dsimp only [pts]
        by_cases hj4 : j.val < 4
        · have hj3 : j.val = 3 := by
            by_contra hne3
            apply hj_not0
            refine ⟨⟨j.val, by omega⟩, ?_⟩
            dsimp only
            rw [canonTetVmap_getD_lt3 0 (by omega)]
            have h012 : ∀ r : ℕ, r < 3 → (canonTetRim 0).getD r 0 = r := by decide
            exact h012 j.val (by omega)
          unfold regTetFamilyPt
          simp only [hj4, ↓reduceDIte]
          have hfin : (⟨j.val, hj4⟩ : Fin 4) = 3 := Fin.ext hj3
          rw [hfin, inner_regTetN0_tetV3]; norm_num
        · have hk_lt : (j.val - 4) / (C0.n - 3) < 4 := Nat.div_lt_of_lt_mul (by have := j.isLt; omega)
          have hk_ne0 : (⟨(j.val - 4) / (C0.n - 3), hk_lt⟩ : Fin 4) ≠ 0 := by
            intro hk0
            have hdiv0 : (j.val - 4) / (C0.n - 3) = 0 := congrArg Fin.val hk0
            have hlt_m : j.val - 4 < C0.n - 3 := by
              have hdm := Nat.div_add_mod (j.val - 4) (C0.n - 3)
              have hml := Nat.mod_lt (j.val - 4) hm_pos
              rw [hdiv0, mul_zero, zero_add] at hdm; omega
            apply hj_not0
            refine ⟨⟨3 + (j.val - 4), by omega⟩, ?_⟩
            dsimp only
            rw [canonTetVmap_getD_ge3 0 (by omega) (by omega)]
            simp; omega
          unfold regTetFamilyPt
          simp only [hj4, ↓reduceDIte, hm_pos, hk_lt, regTetCap0Pt, zero_mul, zero_smul, add_zero]
          have hint := hbary_int ⟨3 + (j.val - 4) % (C0.n - 3), by have := Nat.mod_lt (j.val - 4) hm_pos; omega⟩ (by simp)
          exact inner_regTetN0_otherCap _ hk_ne0 _ (hbary_sum _) hint.1 hint.2.1 hint.2.2.1
      exact mul_neg_of_pos_of_neg hdet_pos (by linarith)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hg_cont continuous_const) 0 hg0
    refine ⟨ε / 2, by positivity, fun h hh0 hh => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh0]; linarith
  -- Condition B: `q0 = 0` strictly inside every cap-0 face for `0 < h ≤ h1`.
  have hcond_q0 : ∀ i : C0.FaceIdx,
      ∃ h1 > 0, ∀ h : ℝ, 0 < h → h ≤ h1 →
        inner ℝ (crossR (regTetCap0Pt (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1) h -
                         regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h)
                        (regTetCap0Pt (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2) h -
                         regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h))
                (0 - regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h) < 0 := by
    intro i
    let g : ℝ → ℝ := fun h =>
      inner ℝ (crossR (regTetCap0Pt (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1) h -
                       regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h)
                      (regTetCap0Pt (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2) h -
                       regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h))
              (0 - regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h)
    have hg_cont : Continuous g :=
      (continuous_crossR_fn ((hcont_cap0 _).sub (hcont_cap0 _)) ((hcont_cap0 _).sub (hcont_cap0 _))).inner
        (continuous_const.sub (hcont_cap0 _))
    have hg0 : g 0 < 0 := by
      dsimp only [g]
      rw [regTetCap0Pt_normal_zero _ _ _ _ _ _ (hbary_sum _) (hbary_sum _) (hbary_sum _),
        real_inner_smul_left, zero_sub, inner_neg_right]
      have hpa0 : regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) 0 =
          regTetBasePt (baryQ C0.faces[i].1) := by simp [regTetCap0Pt]
      rw [hpa0, inner_regTetN0_basePt _ (hbary_sum _)]
      have hdet_pos : (0 : ℝ) < 4 * (baryDet2 (baryQ C0.faces[i].1) (baryQ C0.faces[i].2.1)
          (baryQ C0.faces[i].2.2) : ℝ) := by have := hface_ccw i; positivity
      linarith
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hg_cont continuous_const) 0 hg0
    refine ⟨ε / 2, by positivity, fun h hh0 hh => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh0]; linarith
  -- Condition C: pairwise distinct vertices for `0 < h ≤ h1`.
  have hcond_dist : ∀ j1 j2 : Fin nV, j1 ≠ j2 →
      ∃ h1 > 0, ∀ h : ℝ, 0 < h → h ≤ h1 → pts h j1 ≠ pts h j2 := by
    intro j1 j2 hne
    have h0_ne := regTetFamilyPt_zero_inj hIntPos baryQ ZQ hbary_sum hbary_int hbary_inj j1 j2 hne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_ne_fun (hcont_pt j1) (hcont_pt j2)) 0 h0_ne
    refine ⟨ε / 2, by positivity, fun h hh0 hh => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh0]; linarith
  -- Condition D: face-0 normals on caps 0, 1, 2 span `ℝ³` for `0 < h ≤ h1`.
  have hcond_span : ∃ h1 > 0, ∀ h : ℝ, 0 < h → h ≤ h1 →
      let f0 := C0.faces[0]'C0.faces_nonempty
      let n0h := crossR (regTetCap0Pt (baryQ f0.2.1) (ZQ f0.2.1) h - regTetCap0Pt (baryQ f0.1) (ZQ f0.1) h)
                        (regTetCap0Pt (baryQ f0.2.2) (ZQ f0.2.2) h - regTetCap0Pt (baryQ f0.1) (ZQ f0.1) h)
      inner ℝ (crossR (tetIso 0 n0h) (tetIso 1 n0h)) (tetIso 2 n0h) ≠ 0 := by
    let f0 := C0.faces[0]'C0.faces_nonempty
    let n0f : ℝ → E3 := fun h =>
      crossR (regTetCap0Pt (baryQ f0.2.1) (ZQ f0.2.1) h - regTetCap0Pt (baryQ f0.1) (ZQ f0.1) h)
             (regTetCap0Pt (baryQ f0.2.2) (ZQ f0.2.2) h - regTetCap0Pt (baryQ f0.1) (ZQ f0.1) h)
    let g : ℝ → ℝ := fun h => inner ℝ (crossR (tetIso 0 (n0f h)) (tetIso 1 (n0f h))) (tetIso 2 (n0f h))
    have hn0f_cont : Continuous n0f :=
      continuous_crossR_fn ((hcont_cap0 _).sub (hcont_cap0 _)) ((hcont_cap0 _).sub (hcont_cap0 _))
    have hg_cont : Continuous g :=
      (continuous_crossR_fn ((tetIso 0).continuous.comp hn0f_cont) ((tetIso 1).continuous.comp hn0f_cont)).inner
        ((tetIso 2).continuous.comp hn0f_cont)
    have hg0 : g 0 ≠ 0 := by
      dsimp only [g, n0f]
      rw [regTetCap0Pt_normal_zero _ _ _ _ _ _ (hbary_sum _) (hbary_sum _) (hbary_sum _)]
      set c := 4 * (baryDet2 (baryQ f0.1) (baryQ f0.2.1) (baryQ f0.2.2) : ℝ)
      have hc_pos : 0 < c := by
        dsimp only [c]
        have hpos : (0 : ℝ) < (baryDet2 (baryQ f0.1) (baryQ f0.2.1) (baryQ f0.2.2) : ℝ) := by
          exact_mod_cast hface_ccw ⟨0, C0.faces_nonempty⟩
        positivity
      have hsmul : ∀ (k : Fin 4) (r : ℝ) (v : E3), tetIso k (r • v) = r • tetIso k v := by
        intro k r v; fin_cases k <;> rw [E3_ext_iff] <;> refine ⟨?_, ?_, ?_⟩ <;>
          simp [tetIso, tetSignTuple, signFlipIso, signFlipE3]
      rw [hsmul, hsmul, hsmul, crossR_smul_left, crossR_smul_right, smul_smul,
        real_inner_smul_left, real_inner_smul_right]
      exact mul_ne_zero (mul_ne_zero hc_pos.ne' hc_pos.ne') (mul_ne_zero hc_pos.ne' det_regTetNormals)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_ne_fun hg_cont continuous_const) 0 hg0
    refine ⟨ε / 2, by positivity, fun h hh0 hh => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh0]; linarith
  -- Take a rational `hq > 0` below all thresholds!
  obtain ⟨s₀, hs₀_pos, hcap0_no⟩ := hcap0_noNet
  obtain ⟨h_sp, h_sp_pos, hsp_ok⟩ := hcond_span
  have hne_f : (Finset.univ : Finset C0.FaceIdx).Nonempty := ⟨⟨0, C0.faces_nonempty⟩, Finset.mem_univ _⟩
  let h_q0 : ℝ := Finset.univ.inf' hne_f fun i => (hcond_q0 i).choose
  have h_q0_pos : 0 < h_q0 := (Finset.lt_inf'_iff hne_f).mpr fun i _ => (hcond_q0 i).choose_spec.1
  let h_oth_fn : C0.FaceIdx × Fin nV → ℝ := fun p =>
    if h : ¬ ∃ q : Fin C0.n, (vmaps 0).getD q.val 0 = p.2.val then (hcond_other p.1 p.2 h).choose else 1
  have hne_fv : (Finset.univ : Finset (C0.FaceIdx × Fin nV)).Nonempty :=
    ⟨(⟨0, C0.faces_nonempty⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  let h_oth : ℝ := Finset.univ.inf' hne_fv h_oth_fn
  have h_oth_pos : 0 < h_oth := (Finset.lt_inf'_iff hne_fv).mpr fun p _ => by
    dsimp only [h_oth_fn]
    by_cases h : ¬ ∃ q : Fin C0.n, (vmaps 0).getD q.val 0 = p.2.val
    · rw [dif_pos h]; exact (hcond_other p.1 p.2 h).choose_spec.1
    · rw [dif_neg h]; exact one_pos
  let h_dst_fn : Fin nV × Fin nV → ℝ := fun p =>
    if h : p.1 ≠ p.2 then (hcond_dist p.1 p.2 h).choose else 1
  have hne_vv : (Finset.univ : Finset (Fin nV × Fin nV)).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  let h_dst : ℝ := Finset.univ.inf' hne_vv h_dst_fn
  have h_dst_pos : 0 < h_dst := (Finset.lt_inf'_iff hne_vv).mpr fun p _ => by
    dsimp only [h_dst_fn]
    by_cases h : p.1 ≠ p.2
    · rw [dif_pos h]; exact (hcond_dist p.1 p.2 h).choose_spec.1
    · rw [dif_neg h]; exact one_pos
  set h_bound := min (s₀ / Real.sqrt 3) (min h_sp (min h_q0 (min h_oth h_dst)))
  have hh_bound_pos : 0 < h_bound := by
    have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    exact lt_min (div_pos hs₀_pos hsqrt3) (lt_min h_sp_pos (lt_min h_q0_pos (lt_min h_oth_pos h_dst_pos)))
  obtain ⟨hq, hq_pos, hq_lt⟩ := exists_rat_btwn hh_bound_pos
  set h : ℝ := (hq : ℝ)
  have hh_pos : 0 < h := hq_pos
  have hh_le_s0 : h * Real.sqrt 3 ≤ s₀ := by
    have h1 : h ≤ s₀ / Real.sqrt 3 := le_trans hq_lt.le (min_le_left _ _)
    exact (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mp h1
  have hh_le_sp : h ≤ h_sp := le_trans hq_lt.le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hh_le_q0 : h ≤ h_q0 := le_trans hq_lt.le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hh_le_oth : h ≤ h_oth := le_trans hq_lt.le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hh_le_dst : h ≤ h_dst := le_trans hq_lt.le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  -- Construct exact `IntMesh M` at rational height `hq`!
  have hrat_pts : ∀ j : Fin nV, ∀ c : Fin 3, ∃ q : ℚ, pts h j c = (q : ℝ) := by
    have hrat_cap0 : ∀ (v : Fin C0.n) (c : Fin 3), ∃ q : ℚ, regTetCap0Pt (baryQ v) (ZQ v) h c = (q : ℝ) := by
      intro v c
      fin_cases c
      · refine ⟨(baryQ v).1 + (baryQ v).2.1 - (baryQ v).2.2 + hq * ZQ v, ?_⟩
        change regTetCap0Pt (baryQ v) (ZQ v) h 0 = _
        simp only [regTetCap0Pt, regTetBasePt, regTetVertE3, regTetVertZ, regTetN0,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toE3Raw_zero]
        push_cast; ring
      · refine ⟨(baryQ v).1 - (baryQ v).2.1 + (baryQ v).2.2 + hq * ZQ v, ?_⟩
        change regTetCap0Pt (baryQ v) (ZQ v) h 1 = _
        simp only [regTetCap0Pt, regTetBasePt, regTetVertE3, regTetVertZ, regTetN0,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toE3Raw_one]
        push_cast; ring
      · refine ⟨(baryQ v).1 - (baryQ v).2.1 - (baryQ v).2.2 - hq * ZQ v, ?_⟩
        change regTetCap0Pt (baryQ v) (ZQ v) h 2 = _
        simp only [regTetCap0Pt, regTetBasePt, regTetVertE3, regTetVertZ, regTetN0,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toE3Raw_two]
        push_cast; ring
    intro j c
    dsimp only [pts]; unfold regTetFamilyPt
    by_cases h4 : j.val < 4
    · simp only [h4, ↓reduceDIte]
      fin_cases c
      · exact ⟨(regTetVertZ ⟨j.val, h4⟩).1, by change regTetVertE3 _ 0 = _; simp [regTetVertE3]⟩
      · exact ⟨(regTetVertZ ⟨j.val, h4⟩).2.1, by change regTetVertE3 _ 1 = _; simp [regTetVertE3]⟩
      · exact ⟨(regTetVertZ ⟨j.val, h4⟩).2.2, by change regTetVertE3 _ 2 = _; simp [regTetVertE3]⟩
    · have hk : (j.val - 4) / (C0.n - 3) < 4 := Nat.div_lt_of_lt_mul (by have := j.isLt; omega)
      simp only [h4, ↓reduceDIte, hm_pos, hk]
      obtain ⟨q, hqc⟩ := hrat_cap0 _ c
      rcases tetIso_coord_sign ⟨(j.val - 4) / (C0.n - 3), hk⟩ _ c with hs | hs
      · exact ⟨q, hs.trans hqc⟩
      · exact ⟨-q, by rw [hs, hqc, Rat.cast_neg]⟩
  obtain ⟨M, hM_len, hM_q0, hM_tris, hM_pt⟩ := exists_intMesh_of_rat_pts (pts h) hrat_pts tris
  have hM_pt_eq : ∀ idx : ℕ, idx < nV → M.pt idx = regTetFamilyPt (by omega) baryQ ZQ h idx := fun idx hidx =>
    hM_pt ⟨idx, hidx⟩
  have hM_verts_nodup : M.verts.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    apply Fin.ext
    by_contra hne
    dsimp only at hab
    have hpt_eq : M.pt a = M.pt b := by
      unfold IntMesh.pt IntMesh.ptZ
      rw [list_getD_eq_getElem _ _ ha, list_getD_eq_getElem _ _ hb, hab]
    have ha' : a < nV := by omega
    have hb' : b < nV := by omega
    rw [hM_pt ⟨a, ha'⟩, hM_pt ⟨b, hb'⟩] at hpt_eq
    have hfin_ne : (⟨a, ha'⟩ : Fin nV) ≠ ⟨b, hb'⟩ := fun e => hne (congrArg (Fin.val : Fin nV → ℕ) e)
    have hle_p : h ≤ (hcond_dist ⟨a, ha'⟩ ⟨b, hb'⟩ hfin_ne).choose := by
      have h1 := Finset.inf'_le h_dst_fn (Finset.mem_univ ((⟨a, ha'⟩, ⟨b, hb'⟩) : Fin nV × Fin nV))
      change h_dst ≤ if h : (⟨a, ha'⟩ : Fin nV) ≠ ⟨b, hb'⟩ then (hcond_dist ⟨a, ha'⟩ ⟨b, hb'⟩ h).choose else 1 at h1
      rw [dif_pos hfin_ne] at h1
      exact le_trans hh_le_dst h1
    exact (hcond_dist ⟨a, ha'⟩ ⟨b, hb'⟩ hfin_ne).choose_spec.2 h hh_pos hle_p hpt_eq
  have hM_dist : M.checkVertsDistinct = true := isStrictlySorted_msort_vec3Z_of_nodup M.verts hM_verts_nodup
  have hM_tval : M.checkTrisValid = true := by
    unfold IntMesh.checkTrisValid; rw [hM_len, hM_tris]; exact htrisValid
  have hM_mani : M.checkClosedManifold = true := by
    unfold IntMesh.checkClosedManifold; rw [hM_tris]; exact hclosed
  have hM_mdeg3 : checkMinDegree M.verts.length M.tris 3 = true := by
    rw [hM_len, hM_tris]
    unfold checkMinDegree at hminDeg ⊢
    have hmono : ∀ (rem cur : ℕ) (l : List ℕ),
        checkSortedRunsGE d cur rem l = true → checkSortedRunsGE 3 cur rem l = true := by
      intro rem; induction rem with
      | zero => intro _ _ _; rfl
      | succ rem ih =>
        intro cur l hl
        unfold checkSortedRunsGE at hl ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hl ⊢
        exact ⟨by omega, ih (cur + 1) _ hl.2⟩
    exact hmono _ _ _ hminDeg
  have htetIso_perm : ∀ (k : Fin 4) (j : Fin nV), ∃ j' : Fin nV, tetIso k (pts h j) = pts h j' := by
    intro k j; dsimp only [pts]
    by_cases hj4 : j.val < 4
    · unfold regTetFamilyPt; simp only [hj4, ↓reduceDIte]
      obtain ⟨r', hr'⟩ := tetIso_perm_vert k ⟨j.val, hj4⟩
      refine ⟨⟨r'.val, by omega⟩, ?_⟩
      simp only [r'.isLt, ↓reduceDIte]; exact hr'
    · have hk_lt : (j.val - 4) / (C0.n - 3) < 4 := Nat.div_lt_of_lt_mul (by have := j.isLt; omega)
      set k0 : Fin 4 := ⟨(j.val - 4) / (C0.n - 3), hk_lt⟩
      set r := (j.val - 4) % (C0.n - 3)
      have hr_lt : r < C0.n - 3 := Nat.mod_lt _ hm_pos
      set k' : Fin 4 := ⟨(k.val ^^^ k0.val) % 4, Nat.mod_lt _ (by decide)⟩
      have hidx_lt : 4 + k'.val * (C0.n - 3) + r < nV := by
        have := k'.isLt; dsimp only [nV]; nlinarith
      refine ⟨⟨4 + k'.val * (C0.n - 3) + r, hidx_lt⟩, ?_⟩
      unfold regTetFamilyPt
      have hnot4' : ¬ (4 + k'.val * (C0.n - 3) + r < 4) := by omega
      have hsub4' : 4 + k'.val * (C0.n - 3) + r - 4 = k'.val * (C0.n - 3) + r := by omega
      have hdiv' : (k'.val * (C0.n - 3) + r) / (C0.n - 3) = k'.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt hr_lt, Nat.zero_add]
      have hmod' : (k'.val * (C0.n - 3) + r) % (C0.n - 3) = r := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
      simp only [hj4, hnot4', ↓reduceDIte, hm_pos, hk_lt, hsub4', hdiv', hmod', k'.isLt]
      exact tetIso_comp k k0 _
  have hmem_tris : ∀ t ∈ M.tris, ∃ (k : Fin 4) (i : C0.FaceIdx), t = mapCapFace (vmaps k) C0.faces[i] := by
    intro t ht; rw [hM_tris] at ht
    simp only [tris, canonTetTris, List.mem_append, List.mem_map] at ht
    rcases ht with ((⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩) | ⟨f, hf, rfl⟩) | ⟨f, hf, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf; exact ⟨0, ⟨i, hi⟩, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf; exact ⟨1, ⟨i, hi⟩, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf; exact ⟨2, ⟨i, hi⟩, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf; exact ⟨3, ⟨i, hi⟩, rfl⟩
  let cap0Normal : C0.FaceIdx → E3 := fun i =>
    crossR (regTetCap0Pt (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1) h -
            regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h)
           (regTetCap0Pt (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2) h -
            regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h)
  have hM_normal_cap : ∀ (k : Fin 4) (i : C0.FaceIdx),
      M.realNormal (mapCapFace (vmaps k) C0.faces[i]) = tetIso k (cap0Normal i) := by
    intro k i
    unfold IntMesh.realNormal mapCapFace
    rw [hM_pt_eq _ (hvmap_lt k C0.faces[i].1), hM_pt_eq _ (hvmap_lt k C0.faces[i].2.1),
      hM_pt_eq _ (hvmap_lt k C0.faces[i].2.2), hpts_vmap, hpts_vmap, hpts_vmap,
      ← tetIso_sub, ← tetIso_sub, tetIso_crossR]
  have hM_q0_in : M.checkQ0Inside = true := by
    unfold IntMesh.checkQ0Inside
    rw [List.all_eq_true]
    intro t ht
    simp only [BitTree.getD_ofList, decide_eq_true_eq]
    change dotZ (M.faceNormal t) (subZ M.q0 (M.ptZ t.1)) < 0
    rw [← M.inner_realNormal_lt_iff t M.q0]
    obtain ⟨k, i, rfl⟩ := hmem_tris t ht
    have hq0_zero : M.toE3 M.q0 = 0 := by
      rw [hM_q0]; unfold IntMesh.toE3; rw [E3_ext_iff]; simp
    have ht1 : M.pt (mapCapFace (vmaps k) C0.faces[i]).1 =
        tetIso k (regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h) := by
      unfold mapCapFace; rw [hM_pt_eq _ (hvmap_lt k _), hpts_vmap]
    unfold IntMesh.realOffset
    rw [hM_normal_cap k i, ht1, hq0_zero, ← sub_lt_zero, ← inner_sub_right, ← tetIso_zero k,
      ← tetIso_sub, tetIso_inner]
    exact (hcond_q0 i).choose_spec.2 h hh_pos (le_trans hh_le_q0 (Finset.inf'_le _ (Finset.mem_univ i)))
  have hM_span : M.checkNormalsSpan3 = true := by
    let fi0 : C0.FaceIdx := ⟨0, C0.faces_nonempty⟩
    let f0 := mapCapFace (vmaps 0) C0.faces[fi0]
    let g1 := mapCapFace (vmaps 1) C0.faces[fi0]
    let g2 := mapCapFace (vmaps 2) C0.faces[fi0]
    have hdet3 : inner ℝ (crossR (M.realNormal f0) (M.realNormal g1)) (M.realNormal g2) ≠ 0 := by
      rw [hM_normal_cap 0 fi0, hM_normal_cap 1 fi0, hM_normal_cap 2 fi0]
      exact hsp_ok h hh_pos hh_le_sp
    have htris_cons : ∃ rest : List (ℕ × ℕ × ℕ), M.tris = f0 :: rest ∧ g1 ∈ rest ∧ g2 ∈ rest := by
      cases hc : C0.faces with
      | nil => have := C0.faces_nonempty; rw [hc] at this; simp at this
      | cons hd tl =>
        have hf0_eq : f0 = mapCapFace (vmaps 0) hd := by simp [f0, fi0, hc]
        have hg1_eq : g1 = mapCapFace (vmaps 1) hd := by simp [g1, fi0, hc]
        have hg2_eq : g2 = mapCapFace (vmaps 2) hd := by simp [g2, fi0, hc]
        refine ⟨tl.map (mapCapFace (vmaps 0)) ++
          (hd :: tl).map (mapCapFace (vmaps 1)) ++
          (hd :: tl).map (mapCapFace (vmaps 2)) ++
          (hd :: tl).map (mapCapFace (vmaps 3)), ?_, ?_, ?_⟩
        · rw [hM_tris]; dsimp only [tris, canonTetTris]; rw [hc]; simp only [List.map_cons, List.cons_append, hf0_eq, vmaps]
        · simp [hg1_eq]
        · simp [hg2_eq]
    obtain ⟨rest, hM_cons, hg1_mem, hg2_mem⟩ := htris_cons
    have hsc_ne : ((M.scale : ℝ)⁻¹ * (M.scale : ℝ)⁻¹) ≠ 0 :=
      mul_ne_zero (inv_ne_zero M.scale_pos_real.ne') (inv_ne_zero M.scale_pos_real.ne')
    have hcrossZ_ne_iff : ∀ a b : ℕ × ℕ × ℕ,
        (crossZ (M.faceNormal a) (M.faceNormal b) != (0, 0, 0)) = true ↔
          crossR (M.realNormal a) (M.realNormal b) ≠ 0 := by
      intro a b
      rw [bne_iff_ne, M.realNormal_eq_smul_faceNormal a, M.realNormal_eq_smul_faceNormal b,
        crossR_smul_left, crossR_smul_right, smul_smul, crossR_toE3Raw]
      have hsc2 : (((M.scale : ℝ)⁻¹ * (M.scale : ℝ)⁻¹) * ((M.scale : ℝ)⁻¹ * (M.scale : ℝ)⁻¹)) ≠ 0 :=
        mul_ne_zero hsc_ne hsc_ne
      constructor
      · intro hne h0
        have hz : toE3Raw (crossZ (M.faceNormal a) (M.faceNormal b)) = toE3Raw (0, 0, 0) := by
          rw [(smul_eq_zero.mp h0).resolve_left hsc2, E3_ext_iff]; simp
        exact hne (toE3Raw_injective hz)
      · intro hne h0; apply hne; rw [h0]
        have : toE3Raw (0, 0, 0) = 0 := by rw [E3_ext_iff]; simp
        rw [this, smul_zero]
    have hdotZ_ne_iff : ∀ a b c : ℕ × ℕ × ℕ,
        (dotZ (crossZ (M.faceNormal a) (M.faceNormal b)) (M.faceNormal c) != 0) = true ↔
          inner ℝ (crossR (M.realNormal a) (M.realNormal b)) (M.realNormal c) ≠ 0 := by
      intro a b c
      rw [bne_iff_ne, M.realNormal_eq_smul_faceNormal a, M.realNormal_eq_smul_faceNormal b,
        M.realNormal_eq_smul_faceNormal c, crossR_smul_left, crossR_smul_right, smul_smul,
        crossR_toE3Raw, real_inner_smul_left, real_inner_smul_right, inner_toE3Raw]
      have hsc3 : (((M.scale : ℝ)⁻¹ * (M.scale : ℝ)⁻¹) * ((M.scale : ℝ)⁻¹ * (M.scale : ℝ)⁻¹)) ≠ 0 :=
        mul_ne_zero hsc_ne hsc_ne
      constructor
      · intro hne h0
        have h1 : (dotZ (crossZ (M.faceNormal a) (M.faceNormal b)) (M.faceNormal c) : ℝ) = 0 := by
          rcases mul_eq_zero.mp h0 with h | h
          · exact absurd h hsc3
          · exact (mul_eq_zero.mp h).resolve_left hsc_ne
        exact hne (Int.cast_eq_zero.mp h1)
      · intro hne h0; apply hne; rw [h0]; simp
    unfold IntMesh.checkNormalsSpan3
    rw [hM_cons]
    simp only [BitTree.getD_ofList]
    change (match rest.find? (fun f1 => crossZ (M.faceNormal f0) (M.faceNormal f1) != (0, 0, 0)) with
      | none => false
      | some f1 => rest.any (fun f2 => dotZ (crossZ (M.faceNormal f0) (M.faceNormal f1)) (M.faceNormal f2) != 0)) = true
    have hg1_cr : crossR (M.realNormal f0) (M.realNormal g1) ≠ 0 := by
      intro h0; rw [h0, inner_zero_left] at hdet3; exact hdet3 rfl
    cases hfind : rest.find? (fun f1 => crossZ (M.faceNormal f0) (M.faceNormal f1) != (0, 0, 0)) with
    | none =>
      exfalso
      have hfalse := List.find?_eq_none.mp hfind g1 hg1_mem
      exact hfalse ((hcrossZ_ne_iff f0 g1).mpr hg1_cr)
    | some f1 =>
      have hf1_cr : crossR (M.realNormal f0) (M.realNormal f1) ≠ 0 :=
        (hcrossZ_ne_iff f0 f1).mp (List.find?_some (p := fun x => crossZ (M.faceNormal f0) (M.faceNormal x) != (0, 0, 0)) hfind)
      rw [List.any_eq_true]
      set w := crossR (M.realNormal f0) (M.realNormal f1)
      have hw0 : inner ℝ (M.realNormal f0) w = 0 := by
        rw [real_inner_comm]; exact inner_crossR_left _ _
      by_cases h1 : inner ℝ w (M.realNormal g1) ≠ 0
      · exact ⟨g1, hg1_mem, (hdotZ_ne_iff f0 f1 g1).mpr h1⟩
      · by_cases h2 : inner ℝ w (M.realNormal g2) ≠ 0
        · exact ⟨g2, hg2_mem, (hdotZ_ne_iff f0 f1 g2).mpr h2⟩
        · exfalso
          push Not at h1 h2
          have hcr := cramer_crossR (M.realNormal f0) (M.realNormal g1) (M.realNormal g2) w
          have h1' : inner ℝ (M.realNormal g1) w = 0 := by rw [real_inner_comm]; exact h1
          have h2' : inner ℝ (M.realNormal g2) w = 0 := by rw [real_inner_comm]; exact h2
          rw [hw0, h1', h2'] at hcr
          simp only [zero_smul, add_zero] at hcr
          have hdet_eq : inner ℝ (M.realNormal f0) (crossR (M.realNormal g1) (M.realNormal g2)) =
              inner ℝ (crossR (M.realNormal f0) (M.realNormal g1)) (M.realNormal g2) := by
            rw [inner_E3, inner_E3]; simp [crossR]; ring
          rw [hdet_eq] at hcr
          exact hf1_cr ((smul_eq_zero.mp hcr).resolve_left hdet3)
  have hM_struct : M.checkStructure = true := by
    unfold IntMesh.checkStructure
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨by omega, hM_dist⟩, hM_tval⟩, hM_q0_in⟩, hM_mani⟩, hM_mdeg3⟩, hM_span⟩
  have hM_conv : ∀ t ∈ M.tris,
      checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true := by
    intro t ht
    obtain ⟨k, i, rfl⟩ := hmem_tris t ht
    unfold checkFaceConvexAt
    rw [List.all_eq_true]
    intro p hp
    obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hp
    have hj_nV : j < nV := by omega
    have hptZ_j : M.verts[j]'hj_lt = M.ptZ j := by unfold IntMesh.ptZ; rw [list_getD_eq_getElem _ _ hj_lt]
    rw [hptZ_j]
    set t0 := mapCapFace (vmaps k) C0.faces[i]
    by_cases hmem_t : M.ptZ j = M.ptZ t0.1 ∨ M.ptZ j = M.ptZ t0.2.1 ∨ M.ptZ j = M.ptZ t0.2.2
    · simp only [Bool.or_eq_true, beq_iff_eq]
      rcases hmem_t with h1 | h2 | h3
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inl (Or.inl (Or.inr h2))
      · exact Or.inl (Or.inr h3)
    · push Not at hmem_t
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      right
      change dotZ (M.faceNormal t0) (subZ (M.ptZ j) (M.ptZ t0.1)) < 0
      rw [← M.inner_realNormal_lt_iff t0 (M.ptZ j)]
      change inner ℝ (M.realNormal t0) (M.pt j) < inner ℝ (M.realNormal t0) (M.pt t0.1)
      rw [← sub_lt_zero, ← inner_sub_right, hM_normal_cap k i]
      have ht1 : M.pt t0.1 = tetIso k (regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h) := by
        dsimp only [t0, mapCapFace]; rw [hM_pt_eq _ (hvmap_lt k _), hpts_vmap]
      obtain ⟨j', hj'⟩ := htetIso_perm k ⟨j, hj_nV⟩
      have hMj : M.pt j = tetIso k (pts h j') := by
        have hinv : tetIso k (tetIso k (pts h ⟨j, hj_nV⟩)) = pts h ⟨j, hj_nV⟩ := by
          rw [tetIso_comp]
          have h0 : (⟨(k.val ^^^ k.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 0 := by
            fin_cases k <;> decide
          rw [h0, tetIso_zero_apply]
        rw [hM_pt ⟨j, hj_nV⟩, ← hinv, hj']
      rw [ht1, hMj, ← tetIso_sub, tetIso_inner]
      by_cases hcap0_mem : ∃ q : Fin C0.n, (vmaps 0).getD q.val 0 = j'.val
      · obtain ⟨q, hq_eq⟩ := hcap0_mem
        have hq_pt : pts h j' = regTetCap0Pt (baryQ q) (ZQ q) h := by
          dsimp only [pts]; rw [← hq_eq, hpts_vmap]
          rw [E3_ext_iff]; refine ⟨?_, ?_, ?_⟩ <;> simp [tetIso, tetSignTuple, signFlipIso, signFlipE3]
        have hq_ne : q ≠ C0.faces[i].1 ∧ q ≠ C0.faces[i].2.1 ∧ q ≠ C0.faces[i].2.2 := by
          have hne_pt : ∀ v : Fin C0.n, M.pt j ≠ tetIso k (regTetCap0Pt (baryQ v) (ZQ v) h) → q ≠ v := by
            intro v hv heq; subst heq; apply hv; rw [hMj, hq_pt]
          refine ⟨hne_pt _ ?_, hne_pt _ ?_, hne_pt _ ?_⟩
          · intro hEq; apply hmem_t.1; apply M.toE3_injective
            change M.pt j = M.pt t0.1; rw [hEq, ht1]
          · intro hEq; apply hmem_t.2.1; apply M.toE3_injective
            change M.pt j = M.pt t0.2.1
            have ht2 : M.pt t0.2.1 = tetIso k (regTetCap0Pt (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1) h) := by
              dsimp only [t0, mapCapFace]; rw [hM_pt_eq _ (hvmap_lt k _), hpts_vmap]
            rw [hEq, ht2]
          · intro hEq; apply hmem_t.2.2; apply M.toE3_injective
            change M.pt j = M.pt t0.2.2
            have ht3 : M.pt t0.2.2 = tetIso k (regTetCap0Pt (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2) h) := by
              dsimp only [t0, mapCapFace]; rw [hM_pt_eq _ (hvmap_lt k _), hpts_vmap]
            rw [hEq, ht3]
        rw [hq_pt]
        dsimp only [cap0Normal]
        rw [regTetCap0Pt_sameCap_det _ _ _ _ _ _ _ _ h (hbary_sum _) (hbary_sum _) (hbary_sum _) (hbary_sum _)]
        have hdet3_neg : (baryDet3 (baryQ C0.faces[i].1) (ZQ C0.faces[i].1)
            (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1)
            (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2) (baryQ q) (ZQ q) : ℝ) < 0 := by
          exact_mod_cast hconcave i q hq_ne.1 hq_ne.2.1 hq_ne.2.2
        exact mul_neg_of_pos_of_neg (by positivity) hdet3_neg
      · have hle_p : h ≤ (hcond_other i j' hcap0_mem).choose := by
          have h1 := Finset.inf'_le h_oth_fn (Finset.mem_univ (i, j'))
          change h_oth ≤ if h : ¬ ∃ q : Fin C0.n, (vmaps 0).getD q.val 0 = j'.val then (hcond_other i j' h).choose else 1 at h1
          rw [dif_pos hcap0_mem] at h1
          exact le_trans hh_le_oth h1
        exact (hcond_other i j' hcap0_mem).choose_spec.2 h hh_pos hle_p
  have hM_4cap : checkFourCapTet M C0 vmaps = true := by
    unfold checkFourCapTet
    unfold checkFourCapPartitionTris checkTrisSameSet at hpart4
    simp only [Bool.and_eq_true, BitTree.getD_ofList] at hpart4 ⊢
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hpart4.2⟩
    · rw [List.all_eq_true]
      intro k hk
      have hlen_k : (vmaps k).length = C0.n := beq_iff_eq.mp (List.all_eq_true.mp hpart4.1.1.1 k hk)
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq]
      refine ⟨⟨hlen_k, fun idx hidx => ?_⟩, fun v hv => ?_⟩
      · obtain ⟨vi, hvi, rfl⟩ := List.mem_iff_getElem.mp hidx
        rw [hM_len]
        have hlt := hvmap_lt k ⟨vi, by omega⟩
        rwa [list_getD_eq_getElem _ _ hvi] at hlt
      · apply M.toE3_injective
        change M.toE3 (tetIsoZ k (M.ptZ ((vmaps 0).getD v 0))) = M.pt ((vmaps k).getD v 0)
        rw [← tetIso_toE3]
        change tetIso k (M.pt ((vmaps 0).getD v 0)) = M.pt ((vmaps k).getD v 0)
        rw [hM_pt_eq _ (hvmap_lt 0 ⟨v, hv⟩), hM_pt_eq _ (hvmap_lt k ⟨v, hv⟩), hpts_vmap, hpts_vmap,
          tetIso_zero_apply]
    · rw [hM_tris]; exact hpart4.1.1.2
    · rw [checkStrictlySortedTris_eq]; exact hpart4.1.2
  refine ⟨M.vertSet, ?_, M.isRationalPolytope_vertSet,
    M.isTriangulatedPolytope_of_checks hM_struct hM_conv, ?_,
    M.minVertexDegreeGE_of_check d hM_struct hM_conv (by rw [hM_len, hM_tris]; exact hminDeg), ?_⟩
  · rw [M.vertSet_card_of_distinct hM_dist, hM_len]
  · rw [M.faces_card_of_checks hM_struct hM_conv, hM_tris, htris_len]
  · apply regtet_hasNoNet_of_cap0 M C0 vmaps dualTree hM_struct hM_conv (by rw [hM_tris]; exact hdualTree) hM_4cap
    have hpts0_eq : (fun v : Fin C0.n => M.pt ((vmaps 0).getD v.val 0)) =
        (fun v : Fin C0.n => regTetCap0Pt (baryQ v) (ZQ v) ((h * Real.sqrt 3) / Real.sqrt 3)) := by
      funext v
      have hsqrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      rw [mul_div_cancel_right₀ _ hsqrt3, hM_pt_eq _ (hvmap_lt 0 v), hpts_vmap, tetIso_zero_apply]
    rw [hpts0_eq]
    exact hcap0_no (h * Real.sqrt 3) (mul_pos hh_pos (Real.sqrt_pos.mpr (by norm_num))) hh_le_s0

end Durer.AsymptoticCapBridge

end
