module

public import Durer.Defs
public import Durer.Polytope
public import Durer.Forest

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-!
# 4-Cap Regular Tetrahedron Congruence Transfer

Proves `regtet_hasNoNet_of_cap0`: if a closed strictly convex triangulated `IntMesh M`
partitions into 4 pairwise-disjoint caps `capTris 0, 1, 2, 3`, each congruent to `C0 : CapComplex`
via a 3D Euclidean isometry (specifically the 4 Klein-4 sign-flip isometries in `SO(3)`),
and every pair of distinct caps `i < j` shares at most one edge-adjacent face pair, then:
`HasNoNet (C0.faceFinsets pts0)` (in fact, `∀ φ, ¬ IsNet (C0.faceFinsets pts0) φ`) together with
a dual spanning tree of `M` implies **`HasNoNet (faces M.vertSet)`**!
-/

namespace Durer.Finite3DCapBridge

/-! ## 1. 3D Sign-Flip Isometries (`V_4 ⊂ A_4 ⊂ SO(3)`) -/

/-- Exact integer sign-flip map on `Vec3Z`: `true` keeps sign `+1`, `false` negates `-1`. -/
@[expose] def signFlipZ (sx sy sz : Bool) (v : Vec3Z) : Vec3Z :=
  (if sx then v.1 else -v.1,
   if sy then v.2.1 else -v.2.1,
   if sz then v.2.2 else -v.2.2)

/-- The 4 `V_4 ⊂ A_4` regular-tetrahedron sign-flip patterns:
`(+,+,+)`, `(+,-,-)`, `(-,+,-)`, `(-,-,+)`. -/
@[expose] def tetSignTuple : Fin 4 → Bool × Bool × Bool
  | ⟨0, _⟩ => (true, true, true)
  | ⟨1, _⟩ => (true, false, false)
  | ⟨2, _⟩ => (false, true, false)
  | ⟨3, _⟩ => (false, false, true)

/-- Exact integer `V_4` map for cap `k : Fin 4`. -/
@[expose] def tetIsoZ (k : Fin 4) (v : Vec3Z) : Vec3Z :=
  let s := tetSignTuple k
  signFlipZ s.1 s.2.1 s.2.2 v

/-- Real sign-flip map on `E3 = EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def signFlipE3 (sx sy sz : Bool) (v : E3) : E3 :=
  WithLp.toLp 2 (fun i : Fin 3 =>
    match i with
    | ⟨0, _⟩ => if sx then v 0 else -(v 0)
    | ⟨1, _⟩ => if sy then v 1 else -(v 1)
    | ⟨2, _⟩ => if sz then v 2 else -(v 2))

lemma signFlipE3_involutive (sx sy sz : Bool) (v : E3) :
    signFlipE3 sx sy sz (signFlipE3 sx sy sz v) = v := by
  rw [E3_ext_iff]
  refine ⟨?_, ?_, ?_⟩ <;> (cases sx <;> cases sy <;> cases sz <;> simp [signFlipE3])

lemma signFlipE3_dist (sx sy sz : Bool) (u v : E3) :
    dist (signFlipE3 sx sy sz u) (signFlipE3 sx sy sz v) = dist u v := by
  have hsq : dist (signFlipE3 sx sy sz u) (signFlipE3 sx sy sz v) ^ 2 = dist u v ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, norm_sq_E3, norm_sq_E3]
    simp only [PiLp.sub_apply, signFlipE3]
    cases sx <;> cases sy <;> cases sz <;> simp <;> ring
  nlinarith [dist_nonneg (x := signFlipE3 sx sy sz u) (y := signFlipE3 sx sy sz v),
             dist_nonneg (x := u) (y := v)]

/-- Sign-flip map packaged as an isometric equivalence `E3 ≃ᵢ E3`. -/
@[expose] noncomputable def signFlipIso (sx sy sz : Bool) : E3 ≃ᵢ E3 where
  toFun := signFlipE3 sx sy sz
  invFun := signFlipE3 sx sy sz
  left_inv := signFlipE3_involutive sx sy sz
  right_inv := signFlipE3_involutive sx sy sz
  isometry_toFun := Isometry.of_dist_eq (signFlipE3_dist sx sy sz)

/-- The 4 regular-tetrahedron `V_4` 3D isometries `E3 ≃ᵢ E3`. -/
@[expose] noncomputable def tetIso (k : Fin 4) : E3 ≃ᵢ E3 :=
  let s := tetSignTuple k
  signFlipIso s.1 s.2.1 s.2.2

lemma signFlipIso_toE3 (M : IntMesh) (sx sy sz : Bool) (v : Vec3Z) :
    signFlipIso sx sy sz (M.toE3 v) = M.toE3 (signFlipZ sx sy sz v) := by
  rw [E3_ext_iff]
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [signFlipIso, IsometryEquiv.coe_mk, Equiv.coe_fn_mk, signFlipE3, signFlipZ,
      IntMesh.toE3, PiLp.smul_apply, smul_eq_mul, toE3Raw_zero, toE3Raw_one, toE3Raw_two];
     cases sx <;> cases sy <;> cases sz <;> simp)

lemma tetIso_toE3 (M : IntMesh) (k : Fin 4) (v : Vec3Z) :
    tetIso k (M.toE3 v) = M.toE3 (tetIsoZ k v) :=
  signFlipIso_toE3 M (tetSignTuple k).1 (tetSignTuple k).2.1 (tetSignTuple k).2.2 v

/-! ## 2. Pulling Back a Development Along Any 3D Isometry -/

open Classical in
/-- Pull back a planar development `φ` along a 3D isometry `iso : E3 ≃ᵢ E3`. -/
@[expose] noncomputable def pullbackDev (iso : E3 ≃ᵢ E3) (φ : Finset E3 → E3 → E2) :
    Finset E3 → E3 → E2 :=
  fun T p => φ (T.image iso) (iso p)

open Classical in
theorem pullbackDev_isDevelopment (iso : E3 ≃ᵢ E3)
    {F0 F : Finset (Finset E3)} {φ : Finset E3 → E3 → E2}
    (hsub : F0.image (Finset.image iso) ⊆ F)
    (hdev : IsDevelopment F φ) :
    IsDevelopment F0 (pullbackDev iso φ) := by
  intro T hT p hp q hq
  have hTi : T.image iso ∈ F := hsub (Finset.mem_image_of_mem _ hT)
  have hpi : iso p ∈ T.image iso := Finset.mem_image_of_mem _ hp
  have hqi : iso q ∈ T.image iso := Finset.mem_image_of_mem _ hq
  calc dist (pullbackDev iso φ T p) (pullbackDev iso φ T q)
      = dist (φ (T.image iso) (iso p)) (φ (T.image iso) (iso q)) := rfl
    _ = dist (iso p) (iso q) := hdev _ hTi _ hpi _ hqi
    _ = dist p q := iso.dist_eq p q

open Classical in
theorem pullbackDev_hinged_iff (iso : E3 ≃ᵢ E3) (φ : Finset E3 → E3 → E2) (A B : Finset E3) :
    Hinged (pullbackDev iso φ) A B ↔ Hinged φ (A.image iso) (B.image iso) := by
  constructor
  · rintro ⟨p, q, hpq, hpA, hqA, hpB, hqB, hφp, hφq⟩
    exact ⟨iso p, iso q, fun h => hpq (iso.injective h),
      Finset.mem_image_of_mem _ hpA, Finset.mem_image_of_mem _ hqA,
      Finset.mem_image_of_mem _ hpB, Finset.mem_image_of_mem _ hqB, hφp, hφq⟩
  · rintro ⟨p', q', hpq', hpA, hqA, hpB, hqB, hφp, hφq⟩
    obtain ⟨p, hpA', rfl⟩ := Finset.mem_image.mp hpA
    obtain ⟨q, hqA', rfl⟩ := Finset.mem_image.mp hqA
    obtain ⟨p1, hpB', hp1⟩ := Finset.mem_image.mp hpB
    obtain ⟨q1, hqB', hq1⟩ := Finset.mem_image.mp hqB
    have hpe : p1 = p := iso.injective hp1
    have hqe : q1 = q := iso.injective hq1
    subst hpe; subst hqe
    exact ⟨p1, q1, fun h => hpq' (congrArg iso h), hpA', hqA', hpB', hqB', hφp, hφq⟩

open Classical in
theorem pullbackDev_isConnected (iso : E3 ≃ᵢ E3)
    {F0 : Finset (Finset E3)} {φ : Finset E3 → E3 → E2}
    (hconn : IsConnected (F0.image (Finset.image iso)) φ) :
    IsConnected F0 (pullbackDev iso φ) := by
  have himg_inj : Function.Injective (Finset.image (iso : E3 → E3)) := by
    intro A B hAB
    ext x
    constructor
    · intro hx
      have : iso x ∈ B.image iso := hAB ▸ Finset.mem_image_of_mem _ hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
      rwa [iso.injective hyx] at hy
    · intro hx
      have : iso x ∈ A.image iso := hAB.symm ▸ Finset.mem_image_of_mem _ hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
      rwa [iso.injective hyx] at hy
  have hpull : ∀ X Y,
      Relation.ReflTransGen
        (fun U V => U ∈ F0.image (Finset.image iso) ∧ V ∈ F0.image (Finset.image iso) ∧ Hinged φ U V)
        X Y →
      ∀ A B, X = A.image iso → Y = B.image iso →
      Relation.ReflTransGen
        (fun U V => U ∈ F0 ∧ V ∈ F0 ∧ Hinged (pullbackDev iso φ) U V) A B := by
    intro X Y h
    induction h with
    | refl =>
      intro A B hA hB
      have : A = B := himg_inj (hA.symm.trans hB)
      subst this
      exact Relation.ReflTransGen.refl
    | @tail U V _ hUV ih =>
      intro A B hA hB
      obtain ⟨C, hCF0, rfl⟩ := Finset.mem_image.mp hUV.1
      obtain ⟨D, hDF0, hD_eq⟩ := Finset.mem_image.mp hUV.2.1
      have hDB : D = B := himg_inj (hD_eq.trans hB)
      subst hDB
      have hAC := ih A C hA rfl
      have hH : Hinged (pullbackDev iso φ) C D :=
        (pullbackDev_hinged_iff iso φ C D).mpr (by rw [← hB]; exact hUV.2.2)
      exact Relation.ReflTransGen.tail hAC ⟨hCF0, hDF0, hH⟩
  intro A hA B hB
  exact hpull _ _ (hconn _ (Finset.mem_image_of_mem _ hA) _ (Finset.mem_image_of_mem _ hB)) A B rfl rfl

open Classical in
theorem pullbackDev_overlaps_imp (iso : E3 ≃ᵢ E3)
    {F0 F : Finset (Finset E3)} {φ : Finset E3 → E3 → E2}
    (hsub : F0.image (Finset.image iso) ⊆ F)
    (hov : Overlaps F0 (pullbackDev iso φ)) :
    Overlaps F φ := by
  rcases hov with ⟨T, hT, T', hT', hne, hne_int⟩
  have htile : ∀ A : Finset E3, tile (pullbackDev iso φ) A = tile φ (A.image iso) := by
    intro A
    unfold tile pullbackDev
    congr 1
    ext y
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨iso p, ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨q, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, rfl⟩
  have hne_img : T.image iso ≠ T'.image iso := by
    intro h
    apply hne
    ext x
    constructor
    · intro hx
      have : iso x ∈ T'.image iso := h ▸ Finset.mem_image_of_mem _ hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
      rwa [iso.injective hyx] at hy
    · intro hx
      have : iso x ∈ T.image iso := h.symm ▸ Finset.mem_image_of_mem _ hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
      rwa [iso.injective hyx] at hy
  refine ⟨T.image iso, hsub (Finset.mem_image_of_mem _ hT),
          T'.image iso, hsub (Finset.mem_image_of_mem _ hT'), hne_img, ?_⟩
  rwa [← htile T, ← htile T']

/-! ## 3. Pure-Kernel Decidable 4-Cap Partition & Congruence Checker -/

/-- Canonical sorted triple key for comparing triangles as unordered 3-sets. -/
@[expose] def sortTri (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if t.1 ≤ t.2.1 then
    if t.2.1 ≤ t.2.2 then (t.1, t.2.1, t.2.2)
    else if t.1 ≤ t.2.2 then (t.1, t.2.2, t.2.1)
    else (t.2.2, t.1, t.2.1)
  else
    if t.1 ≤ t.2.2 then (t.2.1, t.1, t.2.2)
    else if t.2.1 ≤ t.2.2 then (t.2.1, t.2.2, t.1)
    else (t.2.2, t.2.1, t.1)

@[expose] def ltTriNat (t1 t2 : ℕ × ℕ × ℕ) : Bool :=
  decide (t1.1 < t2.1) ||
  (t1.1 == t2.1 && (decide (t1.2.1 < t2.2.1) ||
    (t1.2.1 == t2.2.1 && decide (t1.2.2 < t2.2.2))))

@[expose] def leTriNat (t1 t2 : ℕ × ℕ × ℕ) : Bool :=
  ltTriNat t1 t2 || t1 == t2

/-- Check that `l1` and `l2` have the exact same sorted unordered triangle list (hence equal finsets
under `M.triFinset`). -/
@[expose] def checkTrisSameSet (l1 l2 : List (ℕ × ℕ × ℕ)) : Bool :=
  msort leTriNat (l1.map sortTri) == msort leTriNat (l2.map sortTri)

/-- Check that two triangle lists share at most ONE edge-adjacent pair `(t1, t2)`. -/
@[expose] def checkAtMostOneSharedEdgePair (l1 l2 : List (ℕ × ℕ × ℕ)) : Bool :=
  let pairs := l1.flatMap fun t1 => (l2.filter fun t2 => sharesEdgeIdx t1 t2).map fun t2 => (t1, t2)
  decide (pairs.length ≤ 1)

/-- Check that two triangle lists have NO common triangle (comparing sorted vertex triples). -/
@[expose] def checkTrisDisjoint (l1 l2 : List (ℕ × ℕ × ℕ)) : Bool :=
  let s1 := l1.map sortTri
  let s2 := l2.map sortTri
  s1.all fun t1 => s2.all fun t2 => t1 != t2

/-- Map a `CapComplex` face through a vertex-index map `vmap : List ℕ`. -/
@[expose] def mapCapFace (vmap : List ℕ) (f : Fin n × Fin n × Fin n) : ℕ × ℕ × ℕ :=
  (vmap.getD f.1.val 0, vmap.getD f.2.1.val 0, vmap.getD f.2.2.val 0)

/-- `O(n)` check that a list of triples is strictly increasing under `ltTriNat` (hence `Nodup`). -/
@[expose] def checkStrictlySortedTris : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => ltTriNat x y && checkStrictlySortedTris (y :: rest)

private lemma ltTriNat_trans {a b c : ℕ × ℕ × ℕ}
    (h1 : ltTriNat a b = true) (h2 : ltTriNat b c = true) : ltTriNat a c = true := by
  unfold ltTriNat at h1 h2 ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2 ⊢
  omega

private lemma ltTriNat_irrefl (a : ℕ × ℕ × ℕ) : ltTriNat a a = false := by
  unfold ltTriNat
  simp

private lemma disjoint_of_append4_nodup {α : Type*} (L : Fin 4 → List α)
    (hnd : (L 0 ++ L 1 ++ L 2 ++ L 3).Nodup) {i j : Fin 4} (hij : i < j) {x : α}
    (hi : x ∈ L i) (hj : x ∈ L j) : False := by
  simp only [List.nodup_append, List.mem_append] at hnd
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact hnd.1.1.2.2 x hi x hj rfl
  · exact hnd.1.2.2 x (Or.inl hi) x hj rfl
  · exact hnd.2.2 x (Or.inl (Or.inl hi)) x hj rfl
  · exact hnd.1.2.2 x (Or.inr hi) x hj rfl
  · exact hnd.2.2 x (Or.inl (Or.inr hi)) x hj rfl
  · exact hnd.2.2 x (Or.inr hi) x hj rfl

private lemma triValid_of_sortTri_eq {n : ℕ} {t t' : ℕ × ℕ × ℕ}
    (hsort : sortTri t' = sortTri t)
    (hv' : t'.1 < n ∧ t'.2.1 < n ∧ t'.2.2 < n ∧
           t'.1 ≠ t'.2.1 ∧ t'.2.1 ≠ t'.2.2 ∧ t'.2.2 ≠ t'.1) :
    t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n ∧
    t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
  rcases t with ⟨a, b, c⟩
  rcases t' with ⟨a', b', c'⟩
  have hset : ∀ x, (x = a ∨ x = b ∨ x = c) ↔ (x = a' ∨ x = b' ∨ x = c') := by
    intro x
    have h1 : ∀ u v w, (x = (sortTri (u, v, w)).1 ∨ x = (sortTri (u, v, w)).2.1 ∨ x = (sortTri (u, v, w)).2.2) ↔
        (x = u ∨ x = v ∨ x = w) := by
      intro u v w; unfold sortTri; split_ifs <;> tauto
    rw [← h1 a b c, ← h1 a' b' c', hsort]
  have ha : a < n := by rcases (hset a).mp (Or.inl rfl) with rfl | rfl | rfl <;> tauto
  have hb : b < n := by rcases (hset b).mp (Or.inr (Or.inl rfl)) with rfl | rfl | rfl <;> tauto
  have hc : c < n := by rcases (hset c).mp (Or.inr (Or.inr rfl)) with rfl | rfl | rfl <;> tauto
  have hnodup_sort : ∀ u v w, u ≠ v → v ≠ w → w ≠ u →
      (sortTri (u, v, w)).1 ≠ (sortTri (u, v, w)).2.1 ∧
      (sortTri (u, v, w)).2.1 ≠ (sortTri (u, v, w)).2.2 ∧
      (sortTri (u, v, w)).2.2 ≠ (sortTri (u, v, w)).1 := by
    intro u v w h1 h2 h3; unfold sortTri; dsimp only; split_ifs <;> (dsimp only; refine ⟨?_, ?_, ?_⟩ <;> omega)
  have hnd_t : (sortTri (a, b, c)).1 ≠ (sortTri (a, b, c)).2.1 ∧
      (sortTri (a, b, c)).2.1 ≠ (sortTri (a, b, c)).2.2 ∧
      (sortTri (a, b, c)).2.2 ≠ (sortTri (a, b, c)).1 := by
    rw [← hsort]; exact hnodup_sort a' b' c' hv'.2.2.2.1 hv'.2.2.2.2.1 hv'.2.2.2.2.2
  have hdist_abc : a ≠ b ∧ b ≠ c ∧ c ≠ a := by
    unfold sortTri at hnd_t
    dsimp only at hnd_t
    split_ifs at hnd_t <;> (dsimp only at hnd_t; refine ⟨?_, ?_, ?_⟩ <;> omega)
  exact ⟨ha, hb, hc, hdist_abc.1, hdist_abc.2.1, hdist_abc.2.2⟩

private lemma nodup_of_checkStrictlySortedTris :
    ∀ l : List (ℕ × ℕ × ℕ), checkStrictlySortedTris l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | x :: y :: rest, hc => by
    unfold checkStrictlySortedTris at hc
    rw [Bool.and_eq_true] at hc
    have hnd := nodup_of_checkStrictlySortedTris (y :: rest) hc.2
    refine List.nodup_cons.mpr ⟨?_, hnd⟩
    have hlt_all : ∀ l' : List (ℕ × ℕ × ℕ), ∀ a,
        checkStrictlySortedTris (a :: l') = true → ∀ z ∈ l', ltTriNat a z = true := by
      intro l'
      induction l' with
      | nil => intro _ _ z hz; cases hz
      | cons b bs ih =>
        intro a hss z hz
        unfold checkStrictlySortedTris at hss
        rw [Bool.and_eq_true] at hss
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hss.1
        · exact ltTriNat_trans hss.1 (ih b hss.2 z hz')
    intro hmem
    have hlt := hlt_all (y :: rest) x (by unfold checkStrictlySortedTris; exact Bool.and_eq_true _ _ |>.mpr hc) x hmem
    rw [ltTriNat_irrefl] at hlt
    cases hlt

/-- Count how many vertices of triangle `t` belong to `S`. -/
@[expose] def countVertsIn (S : List ℕ) (t : ℕ × ℕ × ℕ) : ℕ :=
  (if S.any (fun w => w == t.1) then 1 else 0) +
  (if S.any (fun w => w == t.2.1) then 1 else 0) +
  (if S.any (fun w => w == t.2.2) then 1 else 0)

/-- Fast `O(|V_cap|^2 + |F_cap|)` check that two caps share at most one edge-adjacent pair,
prefiltering each cap to triangles with at least 2 vertices in `vm1 ∩ vm2`. -/
@[expose] def checkAtMostOneSharedEdgePairFast (vm1 vm2 : List ℕ)
    (l1 l2 : List (ℕ × ℕ × ℕ)) : Bool :=
  let shared := vm1.filter fun v => vm2.any (fun w => w == v)
  let c1 := l1.filter fun t => decide (2 ≤ countVertsIn shared t)
  let c2 := l2.filter fun t => decide (2 ≤ countVertsIn shared t)
  checkAtMostOneSharedEdgePair c1 c2

/-- Full pure-kernel checker certifying:
1. For each `k : Fin 4`, `vmap k` has length `C0.n`, all indices `< M.verts.length`,
   and `tetIsoZ k (M.ptZ (vmap 0 v)) = M.ptZ (vmap k v)` for all `v < C0.n`.
2. `capTris k = C0.faces.map (mapCapFace (vmap k))` (nonempty).
3. `M.tris` is partitioned into the 4 pairwise-disjoint lists `capTris 0, 1, 2, 3`.
4. Every pair `i < j : Fin 4` shares at most ONE edge-adjacent pair of faces. -/
@[expose] def checkFourCapTet (M : IntMesh) (C0 : CapComplex) (vmaps : Fin 4 → List ℕ) : Bool :=
  let vTree := BitTree.ofList M.verts
  let ptOf (i : ℕ) := vTree.getD i (0, 0, 0)
  let capTris (k : Fin 4) := C0.faces.map (mapCapFace (vmaps k))
  let allVmapsOk := ([0, 1, 2, 3] : List (Fin 4)).all fun k =>
    let vm := vmaps k
    let vm0 := vmaps 0
    (vm.length == C0.n) &&
    vm.all (fun idx => decide (idx < M.verts.length)) &&
    (List.range C0.n).all fun v =>
      tetIsoZ k (ptOf (vm0.getD v 0)) == ptOf (vm.getD v 0)
  let allFour := capTris 0 ++ capTris 1 ++ capTris 2 ++ capTris 3
  let allFourSorted := msort leTriNat (allFour.map sortTri)
  let partOk := (msort leTriNat (M.tris.map sortTri) == allFourSorted)
  let disjOk := checkStrictlySortedTris allFourSorted
  let pairs6 : List (Fin 4 × Fin 4) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  let bridgeOk := pairs6.all fun (i, j) =>
    checkAtMostOneSharedEdgePairFast (vmaps i) (vmaps j) (capTris i) (capTris j)
  allVmapsOk && partOk && disjOk && bridgeOk

/-! ## 4. Soundness of `checkFourCapTet` and Main 4-Cap Congruence Theorem -/

private lemma triFinset_sortTri (M : IntMesh) (t : ℕ × ℕ × ℕ) :
    M.triFinset (sortTri t) = M.triFinset t := by
  rcases t with ⟨a, b, c⟩
  unfold sortTri IntMesh.triFinset
  split_ifs <;> ext x <;> simp <;> tauto

private lemma sortTri_eq_of_triFinset_eq (M : IntMesh) (hnd : M.verts.Nodup)
    {t1 t2 : ℕ × ℕ × ℕ}
    (hv1 : t1.1 < M.verts.length ∧ t1.2.1 < M.verts.length ∧ t1.2.2 < M.verts.length ∧
           t1.1 ≠ t1.2.1 ∧ t1.2.1 ≠ t1.2.2 ∧ t1.2.2 ≠ t1.1)
    (hv2 : t2.1 < M.verts.length ∧ t2.2.1 < M.verts.length ∧ t2.2.2 < M.verts.length ∧
           t2.1 ≠ t2.2.1 ∧ t2.2.1 ≠ t2.2.2 ∧ t2.2.2 ≠ t2.1)
    (heq : M.triFinset t1 = M.triFinset t2) :
    sortTri t1 = sortTri t2 := by
  rcases t1 with ⟨a1, b1, c1⟩
  rcases t2 with ⟨a2, b2, c2⟩
  have hmem : ∀ x, x < M.verts.length →
      (M.pt x ∈ M.triFinset (a1, b1, c1) ↔ x = a1 ∨ x = b1 ∨ x = c1) := by
    intro x hx
    simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (M.pt_inj_of_nodup hnd hx hv1.1 h)
      · exact Or.inr (Or.inl (M.pt_inj_of_nodup hnd hx hv1.2.1 h))
      · exact Or.inr (Or.inr (M.pt_inj_of_nodup hnd hx hv1.2.2.1 h))
    · rintro (rfl | rfl | rfl) <;> tauto
  have ha2 : a2 = a1 ∨ a2 = b1 ∨ a2 = c1 :=
    (hmem a2 hv2.1).mp (heq ▸ by simp [IntMesh.triFinset])
  have hb2 : b2 = a1 ∨ b2 = b1 ∨ b2 = c1 :=
    (hmem b2 hv2.2.1).mp (heq ▸ by simp [IntMesh.triFinset])
  have hc2 : c2 = a1 ∨ c2 = b1 ∨ c2 = c1 :=
    (hmem c2 hv2.2.2.1).mp (heq ▸ by simp [IntMesh.triFinset])
  obtain ⟨_, _, _, hab1, hbc1, hca1⟩ := hv1
  obtain ⟨_, _, _, hab2, hbc2, hca2⟩ := hv2
  dsimp only at hab1 hbc1 hca1 hab2 hbc2 hca2
  rcases ha2 with rfl | rfl | rfl <;>
    rcases hb2 with rfl | rfl | rfl <;>
    rcases hc2 with rfl | rfl | rfl
  all_goals first
    | rfl
    | exact absurd rfl hab2
    | exact absurd rfl hbc2
    | exact absurd rfl hca2
    | (unfold sortTri; dsimp only; split_ifs <;> first | rfl | (exfalso; omega))

private lemma sharesEdgeIdx_of_hinged (M : IntMesh) (hnd : M.verts.Nodup)
    {φ : Finset E3 → E3 → E2} {t1 t2 : ℕ × ℕ × ℕ}
    (hv1 : t1.1 < M.verts.length ∧ t1.2.1 < M.verts.length ∧ t1.2.2 < M.verts.length)
    (hv2 : t2.1 < M.verts.length ∧ t2.2.1 < M.verts.length ∧ t2.2.2 < M.verts.length)
    (hhinged : Hinged φ (M.triFinset t1) (M.triFinset t2)) :
    sharesEdgeIdx t1 t2 = true := by
  rcases t1 with ⟨a1, b1, c1⟩
  rcases t2 with ⟨a2, b2, c2⟩
  rcases hhinged with ⟨p, q, hpq, hp1, hq1, hp2, hq2, _, _⟩
  simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hp1 hq1 hp2 hq2
  have hinj : ∀ {x y : ℕ}, x < M.verts.length → y < M.verts.length → M.pt x = M.pt y → x = y :=
    fun hx hy h => M.pt_inj_of_nodup hnd hx hy h
  have hmem2 : ∀ {x : ℕ}, x < M.verts.length →
      (M.pt x = M.pt a2 ∨ M.pt x = M.pt b2 ∨ M.pt x = M.pt c2) →
      ((x == a2) || (x == b2) || (x == c2)) = true := by
    intro x hx h
    simp only [Bool.or_eq_true, beq_iff_eq]
    rcases h with h | h | h
    · left; left; exact hinj hx hv2.1 h
    · left; right; exact hinj hx hv2.2.1 h
    · right; exact hinj hx hv2.2.2 h
  unfold sharesEdgeIdx
  dsimp only
  simp only [decide_eq_true_eq]
  obtain ⟨ha1, hb1, hc1⟩ := hv1
  dsimp only at ha1 hb1 hc1
  rcases hp1 with rfl | rfl | rfl <;> rcases hq1 with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hpq
    | (have h1 := hmem2 (by assumption) hp2; have h2 := hmem2 (by assumption) hq2;
       simp [h1, h2])

private lemma countVertsIn_ge2_of_hinged (M : IntMesh) (hnd : M.verts.Nodup)
    {φ : Finset E3 → E3 → E2} {vm1 vm2 : List ℕ} {t1 t2 : ℕ × ℕ × ℕ}
    (hv1 : t1.1 < M.verts.length ∧ t1.2.1 < M.verts.length ∧ t1.2.2 < M.verts.length)
    (hv2 : t2.1 < M.verts.length ∧ t2.2.1 < M.verts.length ∧ t2.2.2 < M.verts.length)
    (hvm1 : t1.1 ∈ vm1 ∧ t1.2.1 ∈ vm1 ∧ t1.2.2 ∈ vm1)
    (hvm2 : t2.1 ∈ vm2 ∧ t2.2.1 ∈ vm2 ∧ t2.2.2 ∈ vm2)
    (hhing : Hinged φ (M.triFinset t1) (M.triFinset t2)) :
    let shared := vm1.filter fun v => vm2.any (fun w => w == v)
    2 ≤ countVertsIn shared t1 ∧ 2 ≤ countVertsIn shared t2 := by
  intro shared
  rcases hhing with ⟨p, q, hpq, hp1, hq1, hp2, hq2, _, _⟩
  simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hp1 hq1 hp2 hq2
  have hmem_shared : ∀ u, u ∈ vm1 → u ∈ vm2 → (shared.any fun w => w == u) = true := by
    intro u hu1 hu2
    exact List.any_eq_true.mpr ⟨u, List.mem_filter.mpr ⟨hu1, List.any_eq_true.mpr ⟨u, hu2, by simp⟩⟩, by simp⟩
  have hinj : ∀ {x y : ℕ}, x < M.verts.length → y < M.verts.length → M.pt x = M.pt y → x = y :=
    fun hx hy h => M.pt_inj_of_nodup hnd hx hy h
  have hfind : ∀ r, (r = M.pt t1.1 ∨ r = M.pt t1.2.1 ∨ r = M.pt t1.2.2) →
      (r = M.pt t2.1 ∨ r = M.pt t2.2.1 ∨ r = M.pt t2.2.2) →
      ∃ u, r = M.pt u ∧ (u = t1.1 ∨ u = t1.2.1 ∨ u = t1.2.2) ∧
        (u = t2.1 ∨ u = t2.2.1 ∨ u = t2.2.2) ∧ (shared.any fun w => w == u) = true := by
    intro r hr1 hr2
    have h1 : ∃ u, r = M.pt u ∧ u < M.verts.length ∧ u ∈ vm1 ∧ (u = t1.1 ∨ u = t1.2.1 ∨ u = t1.2.2) := by
      rcases hr1 with rfl | rfl | rfl
      · exact ⟨t1.1, rfl, hv1.1, hvm1.1, Or.inl rfl⟩
      · exact ⟨t1.2.1, rfl, hv1.2.1, hvm1.2.1, Or.inr (Or.inl rfl)⟩
      · exact ⟨t1.2.2, rfl, hv1.2.2, hvm1.2.2, Or.inr (Or.inr rfl)⟩
    obtain ⟨u, rfl, hult, hui, hu1⟩ := h1
    have hu2 : u = t2.1 ∨ u = t2.2.1 ∨ u = t2.2.2 := by
      rcases hr2 with h | h | h
      · exact Or.inl (hinj hult hv2.1 h)
      · exact Or.inr (Or.inl (hinj hult hv2.2.1 h))
      · exact Or.inr (Or.inr (hinj hult hv2.2.2 h))
    have huj : u ∈ vm2 := by
      rcases hu2 with rfl | rfl | rfl <;> [exact hvm2.1; exact hvm2.2.1; exact hvm2.2.2]
    exact ⟨u, rfl, hu1, hu2, hmem_shared u hui huj⟩
  obtain ⟨u1, rfl, hu1_1, hu1_2, hu1_s⟩ := hfind p hp1 hp2
  obtain ⟨u2, rfl, hu2_1, hu2_2, hu2_s⟩ := hfind q hq1 hq2
  have hu_ne : u1 ≠ u2 := fun h => hpq (congrArg M.pt h)
  have hcnt : ∀ t : ℕ × ℕ × ℕ,
      (u1 = t.1 ∨ u1 = t.2.1 ∨ u1 = t.2.2) →
      (u2 = t.1 ∨ u2 = t.2.1 ∨ u2 = t.2.2) →
      2 ≤ countVertsIn shared t := by
    intro t h1 h2
    unfold countVertsIn
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
    all_goals first
      | exact absurd h.symm hu_ne
      | (subst h; simp only [hu1_s, hu2_s, ↓reduceIte]; split_ifs <;> omega)
  exact ⟨hcnt t1 hu1_1 hu2_1, hcnt t2 hu1_2 hu2_2⟩

/-- **Main 4-Cap Regular Tetrahedron Congruence Transfer Theorem (`regtet_hasNoNet_of_cap0`)**:
If `M` is a verified closed convex triangulated `IntMesh` with dual spanning tree `dualTree`,
partitioned into 4 `V_4`-congruent copies of `C0 : CapComplex` (certified by `checkFourCapTet`),
and Cap 0 admits no net (`∀ ψ, ¬ IsNet (C0.faceFinsets pts0) ψ`), then **`HasNoNet (faces M.vertSet)`**! -/
theorem regtet_hasNoNet_of_cap0
    (M : IntMesh) (C0 : CapComplex) (vmaps : Fin 4 → List ℕ) (dualTree : List (ℕ × ℕ))
    (hstruct : M.checkStructure = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true)
    (htree : checkDualTree M.tris dualTree = true)
    (h4cap : checkFourCapTet M C0 vmaps = true)
    (hnoCap0 : ∀ ψ, ¬ IsNet (C0.faceFinsets (fun v : Fin C0.n => M.pt ((vmaps 0).getD v.val 0))) ψ) :
    HasNoNet (faces M.vertSet) := by
  classical
  refine ⟨M.exists_connected_development_faces_of_checks dualTree hstruct hconv htree, ?_⟩
  intro φ ⟨hdev, hconn, hnoOv⟩
  have hfaces_eq : faces M.vertSet = M.faceFinsets :=
    M.faces_eq_faceFinsets_of_checks hstruct hconv
  rw [hfaces_eq] at hdev hconn hnoOv
  -- Unpack `hstruct`
  have hstruct' := hstruct
  simp only [IntMesh.checkStructure, Bool.and_eq_true, decide_eq_true_eq] at hstruct'
  obtain ⟨⟨⟨⟨⟨⟨_, hdist⟩, hval⟩, _⟩, _⟩, _⟩, _⟩ := hstruct'
  have hnd : M.verts.Nodup := M.verts_nodup_of_check hdist
  -- Unpack `h4cap`
  unfold checkFourCapTet at h4cap
  simp only [Bool.and_eq_true, BitTree.getD_ofList] at h4cap
  obtain ⟨⟨⟨hvmaps_ok, hpart_ok⟩, hdisj_ok⟩, hbridge_ok⟩ := h4cap
  let capTris : Fin 4 → List (ℕ × ℕ × ℕ) := fun k => C0.faces.map (mapCapFace (vmaps k))
  let pts0 : Fin C0.n → E3 := fun v => M.pt ((vmaps 0).getD v.val 0)
  let capF : Fin 4 → Finset (Finset E3) := fun k => ((capTris k).map M.triFinset).toFinset
  -- Helper: `k ∈ [0, 1, 2, 3]` for all `k : Fin 4`
  have hmem4 : ∀ k : Fin 4, k ∈ ([0, 1, 2, 3] : List (Fin 4)) := by
    intro k; fin_cases k <;> simp
  -- Step 1: `tetIso k (pts0 v) = M.pt ((vmaps k).getD v.val 0)` for all `k, v`
  have hiso_pt : ∀ (k : Fin 4) (v : Fin C0.n),
      tetIso k (pts0 v) = M.pt ((vmaps k).getD v.val 0) := by
    intro k v
    have hk := List.all_eq_true.mp hvmaps_ok k (hmem4 k)
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hk
    have hv_eq := hk.2 v.val (List.mem_range.mpr v.isLt)
    dsimp only [pts0, IntMesh.pt]
    rw [tetIso_toE3]
    change M.toE3 (tetIsoZ k (M.ptZ ((vmaps 0).getD v.val 0))) = M.toE3 (M.ptZ ((vmaps k).getD v.val 0))
    congr 1
  -- Step 2: `capF k = (C0.faceFinsets pts0).image (Finset.image (tetIso k))`!
  have hcapF_eq : ∀ k : Fin 4,
      capF k = (C0.faceFinsets pts0).image (Finset.image (tetIso k)) := by
    intro k
    ext T
    simp only [capF, capTris, List.mem_toFinset, List.mem_map, CapComplex.faceFinsets, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      obtain ⟨fi, hfi, rfl⟩ := List.mem_iff_getElem.mp hf
      refine ⟨C0.faceFinset pts0 ⟨fi, hfi⟩, ⟨⟨fi, hfi⟩, rfl⟩, ?_⟩
      simp only [CapComplex.faceFinset, mapCapFace, IntMesh.triFinset, Finset.image_insert,
        Finset.image_singleton, hiso_pt]
      rfl
    · rintro ⟨_, ⟨fi, rfl⟩, rfl⟩
      refine ⟨mapCapFace (vmaps k) C0.faces[fi], ⟨C0.faces[fi], List.getElem_mem fi.isLt, rfl⟩, ?_⟩
      simp only [CapComplex.faceFinset, mapCapFace, IntMesh.triFinset, Finset.image_insert,
        Finset.image_singleton, hiso_pt]
  -- Step 3: `M.faceFinsets = Finset.univ.biUnion capF`!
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
    have hmem_sort : sortTri t ∈ M.tris.map sortTri :=
      hperm_all.symm.subset (List.mem_map_of_mem ht_all)
    exact List.mem_map.mp hmem_sort
  have hpart : M.faceFinsets = Finset.univ.biUnion capF := by
    ext T
    simp only [IntMesh.faceFinsets, Finset.mem_biUnion, Finset.mem_univ, true_and, capF,
      List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hmem : sortTri t ∈ (capTris 0 ++ capTris 1 ++ capTris 2 ++ capTris 3).map sortTri :=
        hperm_all.subset (List.mem_map_of_mem ht)
      obtain ⟨t', ht', heq⟩ := List.mem_map.mp hmem
      have htf : M.triFinset t' = M.triFinset t := by
        rw [← triFinset_sortTri M t', ← triFinset_sortTri M t, heq]
      simp only [List.mem_append] at ht'
      rcases ht' with ((h0 | h1) | h2) | h3
      · exact ⟨0, t', h0, htf⟩
      · exact ⟨1, t', h1, htf⟩
      · exact ⟨2, t', h2, htf⟩
      · exact ⟨3, t', h3, htf⟩
    · rintro ⟨k, t, ht, rfl⟩
      obtain ⟨t', ht', heq⟩ := htri_in_M k t ht
      refine ⟨t', ht', ?_⟩
      rw [← triFinset_sortTri M t', ← triFinset_sortTri M t, heq]
  -- Helper: every triangle in `capTris k` has valid distinct vertices `< M.verts.length`
  have hcap_valid : ∀ (k : Fin 4), ∀ t ∈ capTris k,
      t.1 < M.verts.length ∧ t.2.1 < M.verts.length ∧ t.2.2 < M.verts.length ∧
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro k t ht
    obtain ⟨t', ht', hsort⟩ := htri_in_M k t ht
    exact triValid_of_sortTri_eq hsort (M.trisValid_spec hval ht')
  -- Helper: `(i, j) ∈ pairs6` for `i < j : Fin 4`
  have hmem6 : ∀ i j : Fin 4, i < j → (i, j) ∈ ([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : List (Fin 4 × Fin 4)) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  -- Step 4: Pairwise disjointness of `capF i` and `capF j` (from `Nodup` of `allFour.map sortTri`)
  have hallFour_nd : ((capTris 0).map sortTri ++ (capTris 1).map sortTri ++
      (capTris 2).map sortTri ++ (capTris 3).map sortTri).Nodup := by
    have hnd_s := nodup_of_checkStrictlySortedTris _ hdisj_ok
    have hnd_all := (msort_perm leTriNat ((capTris 0 ++ capTris 1 ++ capTris 2 ++ capTris 3).map sortTri)).nodup_iff.mp hnd_s
    simpa only [List.map_append] using hnd_all
  have hdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (capF i) (capF j) := by
    have hdisj_lt : ∀ i j : Fin 4, i < j → Disjoint (capF i) (capF j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro T hTi hTj
      rw [List.mem_toFinset, List.mem_map] at hTi hTj
      obtain ⟨t1, ht1, rfl⟩ := hTi
      obtain ⟨t2, ht2, heq⟩ := hTj
      have hsort : sortTri t1 = sortTri t2 :=
        sortTri_eq_of_triFinset_eq M hnd (hcap_valid i t1 ht1) (hcap_valid j t2 ht2) heq.symm
      exact disjoint_of_append4_nodup (fun k => (capTris k).map sortTri) hallFour_nd hij
        (List.mem_map_of_mem ht1) (hsort ▸ List.mem_map_of_mem ht2)
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact hdisj_lt i j hlt
    · exact (hdisj_lt j i hlt).symm
  -- Step 5: Each `capF k` is nonempty
  have hnonempty : ∀ k : Fin 4, (capF k).Nonempty := by
    intro k
    let f0 := C0.faces[0]'C0.faces_nonempty
    refine ⟨M.triFinset (mapCapFace (vmaps k) f0), ?_⟩
    simp only [capF, capTris, List.mem_toFinset, List.mem_map]
    exact ⟨mapCapFace (vmaps k) f0, ⟨f0, List.getElem_mem C0.faces_nonempty, rfl⟩, rfl⟩
  -- Step 6: At most one hinged pair between `capF i` and `capF j` for `i < j`
  have hcap_verts_mem : ∀ (k : Fin 4), ∀ t ∈ capTris k,
      t.1 ∈ vmaps k ∧ t.2.1 ∈ vmaps k ∧ t.2.2 ∈ vmaps k := by
    intro k t ht
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp ht
    have hlen : (vmaps k).length = C0.n := by
      have hk := List.all_eq_true.mp hvmaps_ok k (hmem4 k)
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      exact hk.1.1
    have hget : ∀ v : Fin C0.n, (vmaps k).getD v.val 0 ∈ vmaps k := by
      intro v
      have hv : v.val < (vmaps k).length := by rw [hlen]; exact v.isLt
      rw [list_getD_eq_getElem (vmaps k) 0 hv]
      exact List.getElem_mem hv
    exact ⟨hget f.1, hget f.2.1, hget f.2.2⟩
  have hcount_ge2_of_hinged : ∀ (i j : Fin 4), ∀ t1 ∈ capTris i, ∀ t2 ∈ capTris j,
      Hinged φ (M.triFinset t1) (M.triFinset t2) →
      let shared := (vmaps i).filter fun v => (vmaps j).any (fun w => w == v)
      2 ≤ countVertsIn shared t1 ∧ 2 ≤ countVertsIn shared t2 := by
    intro i j t1 ht1 t2 ht2 hhing
    have hv1 := hcap_valid i t1 ht1
    have hv2 := hcap_valid j t2 ht2
    exact countVertsIn_ge2_of_hinged M hnd ⟨hv1.1, hv1.2.1, hv1.2.2.1⟩ ⟨hv2.1, hv2.2.1, hv2.2.2.1⟩
      (hcap_verts_mem i t1 ht1) (hcap_verts_mem j t2 ht2) hhing
  have hedge : ∀ i j : Fin 4, i < j →
      ∃ A B : Finset E3, ∀ a ∈ capF i, ∀ b ∈ capF j, Hinged φ a b → a = A ∧ b = B := by
    intro i j hij
    have hbr := List.all_eq_true.mp hbridge_ok (i, j) (hmem6 i j hij)
    unfold checkAtMostOneSharedEdgePairFast checkAtMostOneSharedEdgePair at hbr
    simp only [decide_eq_true_eq] at hbr
    set shared := (vmaps i).filter fun v => (vmaps j).any (fun w => w == v)
    set c1 := (capTris i).filter fun t => decide (2 ≤ countVertsIn shared t)
    set c2 := (capTris j).filter fun t => decide (2 ≤ countVertsIn shared t)
    set pairs := c1.flatMap fun t1 => (c2.filter fun t2 => sharesEdgeIdx t1 t2).map fun t2 => (t1, t2)
    cases hp : pairs with
    | nil =>
      refine ⟨∅, ∅, fun a ha b hb hhing => ?_⟩
      exfalso
      rw [List.mem_toFinset, List.mem_map] at ha hb
      obtain ⟨t1, ht1, rfl⟩ := ha
      obtain ⟨t2, ht2, rfl⟩ := hb
      have hv1 := hcap_valid i t1 ht1
      have hv2 := hcap_valid j t2 ht2
      have hsh := sharesEdgeIdx_of_hinged M hnd ⟨hv1.1, hv1.2.1, hv1.2.2.1⟩ ⟨hv2.1, hv2.2.1, hv2.2.2.1⟩ hhing
      have ⟨hc1, hc2⟩ := hcount_ge2_of_hinged i j t1 ht1 t2 ht2 hhing
      have ht1c : t1 ∈ c1 := List.mem_filter.mpr ⟨ht1, decide_eq_true hc1⟩
      have ht2c : t2 ∈ c2 := List.mem_filter.mpr ⟨ht2, decide_eq_true hc2⟩
      have hmem : (t1, t2) ∈ pairs := List.mem_flatMap.mpr
        ⟨t1, ht1c, List.mem_map.mpr ⟨t2, List.mem_filter.mpr ⟨ht2c, hsh⟩, rfl⟩⟩
      rw [hp] at hmem; cases hmem
    | cons hd tl =>
      have htl : tl = [] := by
        rw [hp, List.length_cons] at hbr
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst htl
      refine ⟨M.triFinset hd.1, M.triFinset hd.2, fun a ha b hb hhing => ?_⟩
      rw [List.mem_toFinset, List.mem_map] at ha hb
      obtain ⟨t1, ht1, rfl⟩ := ha
      obtain ⟨t2, ht2, rfl⟩ := hb
      have hv1 := hcap_valid i t1 ht1
      have hv2 := hcap_valid j t2 ht2
      have hsh := sharesEdgeIdx_of_hinged M hnd ⟨hv1.1, hv1.2.1, hv1.2.2.1⟩ ⟨hv2.1, hv2.2.1, hv2.2.2.1⟩ hhing
      have ⟨hc1, hc2⟩ := hcount_ge2_of_hinged i j t1 ht1 t2 ht2 hhing
      have ht1c : t1 ∈ c1 := List.mem_filter.mpr ⟨ht1, decide_eq_true hc1⟩
      have ht2c : t2 ∈ c2 := List.mem_filter.mpr ⟨ht2, decide_eq_true hc2⟩
      have hmem : (t1, t2) ∈ pairs := List.mem_flatMap.mpr
        ⟨t1, ht1c, List.mem_map.mpr ⟨t2, List.mem_filter.mpr ⟨ht2c, hsh⟩, rfl⟩⟩
      rw [hp, List.mem_singleton] at hmem
      rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  -- Step 7: Apply 4-Cap Pigeonhole Theorem (`tet_exists_connected_cap`) & pull back to Cap 0!
  obtain ⟨k, hk_conn⟩ := tet_exists_connected_cap M.faceFinsets capF φ hpart hdisj hnonempty hconn hedge
  have hk_sub : (C0.faceFinsets pts0).image (Finset.image (tetIso k)) ⊆ M.faceFinsets := by
    rw [← hcapF_eq k, hpart]
    exact Finset.subset_biUnion_of_mem capF (Finset.mem_univ k)
  apply hnoCap0 (pullbackDev (tetIso k) φ)
  refine ⟨pullbackDev_isDevelopment (tetIso k) hk_sub hdev,
          pullbackDev_isConnected (tetIso k) (hcapF_eq k ▸ hk_conn), ?_⟩
  intro hov
  exact hnoOv (pullbackDev_overlaps_imp (tetIso k) hk_sub hov)

end Durer.Finite3DCapBridge

end
