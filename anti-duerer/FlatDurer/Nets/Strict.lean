module

public import FlatDurer.Nets.Layout

public section

set_option maxRecDepth 100000

/-!
# The layout is one-to-one on the cut surface

`Nets/Layout.lean` shows that two faces whose records pass `pairOK` have disjoint interiors.  The
test is strict (a corner of the other face is an end of the separating edge, with the same image
id, or lies strictly beyond its line), and this file draws the stronger conclusion:

* `meet_of_pairOK`: the closed tiles of two such faces meet only within the convex hull of the
  positions of the image ids that the two faces share (`sharedPos`): a common edge, one common
  point, or nothing.
* `rowOf_img`: an image id is a copy of one row of the solid.
* `same_corner`: two faces that use the same image id are joined by a chain of hinged faces that
  all use it; no two faces create the same id (`cid_inj`, from the kernel check `cidFresh_all`).

Together (`Nets/Net.lean`): the development `netMap` is a strict net.
-/

namespace FlatDurer
namespace Nets

open Reduction

/-! ## Two tiles meet only in the positions of the ids they share -/

/-- The positions of the image ids that the faces `g` and `g'` share. -/
@[expose] def sharedPos (g g' : ℕ) : Set E2 :=
  {x | ∃ i, (i = (imgAt g).1 ∨ i = (imgAt g).2.1 ∨ i = (imgAt g).2.2) ∧
    (i = (imgAt g').1 ∨ i = (imgAt g').2.1 ∨ i = (imgAt g').2.2) ∧ x = P2 (pos i).1 (pos i).2}

theorem sharedPos_comm (g g' : ℕ) : sharedPos g g' = sharedPos g' g := by
  ext x
  constructor <;> rintro ⟨i, h1, h2, e⟩ <;> exact ⟨i, h2, h1, e⟩

/-- A closed half-plane whose boundary line is replaced by a convex subset of it is convex. -/
theorem convex_face (a b c : ℝ) {K : Set E2} (hK : Convex ℝ K) :
    Convex ℝ {x : E2 | a * x 0 + b * x 1 ≤ c ∧ (a * x 0 + b * x 1 = c → x ∈ K)} := by
  intro x hx y hy s t hs ht hst
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have e : a * (s • x + t • y) 0 + b * (s • x + t • y) 1 =
      s * (a * x 0 + b * x 1) + t * (a * y 0 + b * y 1) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have e1 : 0 ≤ s * (c - (a * x 0 + b * x 1)) := mul_nonneg hs (by linarith)
  have e2 : 0 ≤ t * (c - (a * y 0 + b * y 1)) := mul_nonneg ht (by linarith)
  have hc : (s + t) * c = c := by rw [hst, one_mul]
  refine ⟨?_, fun h => ?_⟩
  · rw [e]; linarith
  · rw [e] at h
    have f1 : s * (c - (a * x 0 + b * x 1)) = 0 := by linarith
    have f2 : t * (c - (a * y 0 + b * y 1)) = 0 := by linarith
    rcases mul_eq_zero.1 f1 with s0 | gx
    · have t1 : t = 1 := by linarith
      rw [s0, t1, zero_smul, zero_add, one_smul]
      rw [t1, one_mul] at f2
      exact hy2 (by linarith)
    · rcases mul_eq_zero.1 f2 with t0 | gy
      · have s1 : s = 1 := by linarith
        rw [t0, s1, zero_smul, add_zero, one_smul]
        exact hx2 (by linarith)
      · exact hK (hx2 (by linarith)) (hy2 (by linarith)) hs ht hst

/-- Faces on the two sides of a strip of positive width do not meet. -/
theorem meet_of_strip {g g' : ℕ} (hg : g < 548) (hg' : g' < 548) (a b c c' : ℝ) (hcc : c < c')
    (hA : ∀ i, (i = (imgAt g).1 ∨ i = (imgAt g).2.1 ∨ i = (imgAt g).2.2) →
      a * (pos i).1 + b * (pos i).2 ≤ c)
    (hB : ∀ i, (i = (imgAt g').1 ∨ i = (imgAt g').2.1 ∨ i = (imgAt g').2.2) →
      c' ≤ a * (pos i).1 + b * (pos i).2) :
    tile netMap (faceSet 1 (faceAt g)) ∩ tile netMap (faceSet 1 (faceAt g')) ⊆
      convexHull ℝ (sharedPos g g') := by
  have tA : tile netMap (faceSet 1 (faceAt g)) ⊆ {p : E2 | a * p 0 + b * p 1 ≤ c} := by
    apply tile_sub hg (convex_le a b c)
    intro i hi; simp only [Set.mem_ofPred_eq, P2_0, P2_1]; exact hA i hi
  have tB : tile netMap (faceSet 1 (faceAt g')) ⊆ {p : E2 | c' ≤ a * p 0 + b * p 1} := by
    apply tile_sub hg' (convex_ge a b c')
    intro i hi; simp only [Set.mem_ofPred_eq, P2_0, P2_1]; exact hB i hi
  rintro x ⟨hxA, hxB⟩
  have h1 := tA hxA
  have h2 := tB hxB
  simp only [Set.mem_ofPred_eq] at h1 h2
  exact absurd (lt_of_lt_of_le hcc (h2.trans h1)) (lt_irrefl _)

/-- The line through the positions of the ids `p`, `q` of face `g` leaves face `g` on its closed
left side, and every corner of face `g'` is the id `p` or `q` or lies on its open right side: the
two tiles meet only in positions of shared ids. -/
theorem meet_of_line {g g' p q : ℕ} (hg : g < 548) (hg' : g' < 548)
    (hp : p = (imgAt g).1 ∨ p = (imgAt g).2.1 ∨ p = (imgAt g).2.2)
    (hq : q = (imgAt g).1 ∨ q = (imgAt g).2.1 ∨ q = (imgAt g).2.2)
    (hA : ∀ i, (i = (imgAt g).1 ∨ i = (imgAt g).2.1 ∨ i = (imgAt g).2.2) →
      0 ≤ det2 (pos p) (pos q) (pos i))
    (hB : ∀ i, (i = (imgAt g').1 ∨ i = (imgAt g').2.1 ∨ i = (imgAt g').2.2) →
      i = p ∨ i = q ∨ det2 (pos p) (pos q) (pos i) < 0) :
    tile netMap (faceSet 1 (faceAt g)) ∩ tile netMap (faceSet 1 (faceAt g')) ⊆
      convexHull ℝ (sharedPos g g') := by
  set a := -((pos q).2 - (pos p).2)
  set b := (pos q).1 - (pos p).1
  set c := a * (pos p).1 + b * (pos p).2
  have hL : ∀ z : ℝ × ℝ, det2 (pos p) (pos q) z = a * z.1 + b * z.2 - c := fun z => by
    simp only [det2, a, b, c]; ring
  have tA : tile netMap (faceSet 1 (faceAt g)) ⊆ {x : E2 | c ≤ a * x 0 + b * x 1} := by
    apply tile_sub hg (convex_ge a b c)
    intro i hi
    have := hA i hi; rw [hL] at this
    simp only [Set.mem_ofPred_eq, P2_0, P2_1]; linarith
  have tB : tile netMap (faceSet 1 (faceAt g')) ⊆
      {x : E2 | a * x 0 + b * x 1 ≤ c ∧ (a * x 0 + b * x 1 = c → x ∈ convexHull ℝ (sharedPos g g'))} := by
    apply tile_sub hg' (convex_face a b c (convex_convexHull ℝ _))
    intro i hi
    simp only [Set.mem_ofPred_eq, P2_0, P2_1]
    rcases hB i hi with h | h | h
    · have h0 := hL (pos p); rw [det2_left] at h0
      rw [h]
      exact ⟨by linarith, fun _ => subset_convexHull ℝ _ ⟨p, hp, h ▸ hi, rfl⟩⟩
    · have h0 := hL (pos q); rw [det2_right] at h0
      rw [h]
      exact ⟨by linarith, fun _ => subset_convexHull ℝ _ ⟨q, hq, h ▸ hi, rfl⟩⟩
    · rw [hL] at h
      exact ⟨by linarith, fun e => absurd e (by linarith)⟩
  rintro x ⟨hxA, hxB⟩
  have h1 := tA hxA
  obtain ⟨h2, h3⟩ := tB hxB
  simp only [Set.mem_ofPred_eq] at h1
  exact h3 (le_antisymm h2 h1)

theorem edgeOK_strict {g' p q : ℕ} (hg' : g' < 548) (hp : p < nIds) (hq : q < nIds)
    (h : edgeOK (p, encAt p) (q, encAt q) (recOf g').1 = true) :
    ∀ i, (i = (imgAt g').1 ∨ i = (imgAt g').2.1 ∨ i = (imgAt g').2.2) →
      i = p ∨ i = q ∨ det2 (pos p) (pos q) (pos i) < 0 := by
  obtain ⟨l1, l2, l3⟩ := img_lt hg'
  simp only [edgeOK, recOf, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rintro i (rfl | rfl | rfl)
  · exact cornerOK_strict hp hq l1 h1
  · exact cornerOK_strict hp hq l2 h2
  · exact cornerOK_strict hp hq l3 h3

theorem meet_of_sepBy {g g' : ℕ} (hg : g < 548) (hg' : g' < 548)
    (h : sepBy (recOf g).1 (recOf g').1 = true) :
    tile netMap (faceSet 1 (faceAt g)) ∩ tile netMap (faceSet 1 (faceAt g')) ⊆
      convexHull ℝ (sharedPos g g') := by
  obtain ⟨l1, l2, l3⟩ := img_lt hg
  have ho : OriF g := ori_face hg
  unfold OriF at ho
  have hdef : (recOf g).1 = (((imgAt g).1, encAt (imgAt g).1), ((imgAt g).2.1, encAt (imgAt g).2.1),
      ((imgAt g).2.2, encAt (imgAt g).2.2)) := rfl
  rw [hdef] at h
  simp only [sepBy, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · refine meet_of_line hg hg' (Or.inl rfl) (Or.inr (Or.inl rfl)) ?_ (edgeOK_strict hg' l1 l2 h)
    rintro i (rfl | rfl | rfl)
    · rw [det2_left]
    · rw [det2_right]
    · exact ho
  · refine meet_of_line hg hg' (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) ?_
      (edgeOK_strict hg' l2 l3 h)
    rintro i (rfl | rfl | rfl)
    · rw [det2_rot]; exact ho
    · rw [det2_left]
    · rw [det2_right]
  · refine meet_of_line hg hg' (Or.inr (Or.inr rfl)) (Or.inl rfl) ?_ (edgeOK_strict hg' l3 l1 h)
    rintro i (rfl | rfl | rfl)
    · rw [det2_right]
    · rw [← det2_rot]; exact ho
    · rw [det2_left]

/-- Faces whose records pass `pairOK` meet only in the positions of the image ids they share. -/
theorem meet_of_pairOK {g g' : ℕ} (hg : g < 548) (hg' : g' < 548)
    (h : pairOK (recOf g) (recOf g') = true) :
    tile netMap (faceSet 1 (faceAt g)) ∩ tile netMap (faceSet 1 (faceAt g')) ⊆
      convexHull ℝ (sharedPos g g') := by
  have bA := box_bounds hg
  have bB := box_bounds hg'
  have hD := Dn_pos
  have hdiv : ∀ {m n : ℤ}, m < n → (m : ℝ) / Dn < (n : ℝ) / Dn := fun {m n} hmn => by
    rw [div_lt_iff₀ hD, div_mul_cancel₀ _ hD.ne']; exact_mod_cast hmn
  simp only [pairOK, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · refine meet_of_strip hg hg' 1 0 _ _ (hdiv h) (fun i hi => ?_) (fun i hi => ?_)
    · rw [le_div_iff₀ hD]; linarith [(bA i hi).1]
    · rw [div_le_iff₀ hD]; linarith [(bB i hi).2.1]
  · rw [Set.inter_comm, sharedPos_comm]
    refine meet_of_strip hg' hg 1 0 _ _ (hdiv h) (fun i hi => ?_) (fun i hi => ?_)
    · rw [le_div_iff₀ hD]; linarith [(bB i hi).1]
    · rw [div_le_iff₀ hD]; linarith [(bA i hi).2.1]
  · refine meet_of_strip hg hg' 0 1 _ _ (hdiv h) (fun i hi => ?_) (fun i hi => ?_)
    · rw [le_div_iff₀ hD]; linarith [(bA i hi).2.2.1]
    · rw [div_le_iff₀ hD]; linarith [(bB i hi).2.2.2]
  · rw [Set.inter_comm, sharedPos_comm]
    refine meet_of_strip hg' hg 0 1 _ _ (hdiv h) (fun i hi => ?_) (fun i hi => ?_)
    · rw [le_div_iff₀ hD]; linarith [(bB i hi).2.2.1]
    · rw [div_le_iff₀ hD]; linarith [(bA i hi).2.2.2]
  · exact meet_of_sepBy hg hg' h
  · rw [Set.inter_comm, sharedPos_comm]; exact meet_of_sepBy hg' hg h

/-! ## An image id is one corner of the cut surface -/

theorem pairwise_of_fresh :
    ∀ l : List ℕ, l.tails.all freshHead = true → l.Pairwise fun a b => b ≠ a
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    rw [List.tails_cons, List.all_cons, Bool.and_eq_true] at h
    exact List.pairwise_cons.2
      ⟨fun b hb => by simpa using List.all_eq_true.1 h.1 b hb, pairwise_of_fresh l h.2⟩

theorem cidAt_eq {g : ℕ} (hg : g < 548) :
    cidAt g = cidList[g]'(by rw [tables_length.2.2.2.2.2.1]; exact hg) := by
  simp only [cidAt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show g < cidList.length by rw [tables_length.2.2.2.2.2.1]; exact hg),
    Option.getD_some]

theorem cid_ne {g g' : ℕ} (hgg : g < g') (hg' : g' < 548) : cidAt g' ≠ cidAt g := by
  have hp := List.pairwise_iff_getElem.1 (pairwise_of_fresh cidList cidFresh_all) g g'
    (by rw [tables_length.2.2.2.2.2.1]; omega) (by rw [tables_length.2.2.2.2.2.1]; exact hg') hgg
  rwa [← cidAt_eq (g := g) (by omega), ← cidAt_eq (g := g') hg'] at hp

/-- No two faces create the same image id. -/
theorem cid_inj {g g' : ℕ} (hg : g < 548) (hg' : g' < 548) (h : cidAt g = cidAt g') : g = g' := by
  rcases lt_trichotomy g g' with l | e | l
  · exact absurd h.symm (cid_ne l hg')
  · exact e
  · exact absurd h (cid_ne l hg)

/-- The rows and image ids of a face other than face 0: the hinge rows `v`, `u` have the ids of
the entry of the created id, and the third row `w` has the created id. -/
theorem face_ids {g : ℕ} (h1 : 1 ≤ g) (hg : g < 548) :
    tmem (genAt (cidAt g)).2.2.1 (faceAt g) ∧ tmem (genAt (cidAt g)).2.2.2.1 (faceAt g) ∧
      imgOf g (genAt (cidAt g)).2.2.1 = (genAt (cidAt g)).1 ∧
      imgOf g (genAt (cidAt g)).2.2.2.1 = (genAt (cidAt g)).2.1 ∧
      imgOf g (genAt (cidAt g)).2.2.2.2 = cidAt g ∧
      ∀ a, tmem a (faceAt g) → a = (genAt (cidAt g)).2.2.1 ∨ a = (genAt (cidAt g)).2.2.2.1 ∨
        a = (genAt (cidAt g)).2.2.2.2 := by
  obtain ⟨-, -, -, -, rot, -, -, -, -⟩ := faceOK_facts h1 hg
  obtain ⟨-, -, -, n1, n2, n3⟩ := rows_of hg
  rcases rot_cases rot with ⟨hF, hI⟩ | ⟨hF, hI⟩ | ⟨hF, hI⟩ <;>
    rw [hF] at n1 n2 n3 <;> simp only at n1 n2 n3 <;>
    refine ⟨by simp [tmem, hF], by simp [tmem, hF], ?_, ?_, ?_, ?_⟩
  all_goals first
    | (intro a ha
       rw [hF] at ha
       rcases ha with rfl | rfl | rfl <;> simp)
    | (simp only [imgOf, hF, hI]; split_ifs <;> first | rfl | omega)

/-- An image id of a face is the id of one of its rows. -/
theorem id_corner {g i : ℕ} (hg : g < 548)
    (hi : i = (imgAt g).1 ∨ i = (imgAt g).2.1 ∨ i = (imgAt g).2.2) :
    ∃ a, tmem a (faceAt g) ∧ i = imgOf g a := by
  obtain ⟨c1, c2, c3⟩ := imgOf_corners hg
  rcases hi with rfl | rfl | rfl
  · exact ⟨_, Or.inl rfl, c1.symm⟩
  · exact ⟨_, Or.inr (Or.inl rfl), c2.symm⟩
  · exact ⟨_, Or.inr (Or.inr rfl), c3.symm⟩

/-- The row of the solid that the image id `i` is a copy of. -/
@[expose] def rowOf (i : ℕ) : ℕ :=
  if i = 0 then rootRows.1 else if i = 1 then rootRows.2.1 else (genAt i).2.2.2.2

/-- An image id determines its row. -/
theorem rowOf_img : ∀ g, g < 548 → ∀ a, tmem a (faceAt g) → rowOf (imgOf g a) = a := by
  suffices H : ∀ n, ∀ g, g < 548 → cidAt g = n → ∀ a, tmem a (faceAt g) → rowOf (imgOf g a) = a from
    fun g hg => H _ g hg rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g hg hc a ha
    obtain ⟨r0, i0, c0, gen2, -, -, -, -⟩ := root_facts
    by_cases g0 : g = 0
    · subst g0
      obtain ⟨c1, c2, c3⟩ := imgOf_corners hg
      rcases ha with rfl | rfl | rfl
      · rw [c1, i0, r0]; rfl
      · rw [c2, i0, r0]; rfl
      · rw [c3, i0, r0]
        show (genAt 2).2.2.2.2 = rootRows.2.2
        rw [gen2]
    · obtain ⟨c2, cn, fl, cf, -, mv, mu, iv, iu⟩ := faceOK_facts (by omega) hg
      obtain ⟨-, -, jv, ju, jw, hall⟩ := face_ids (by omega) hg
      rcases hall a ha with rfl | rfl | rfl
      · rw [jv, ← iv]; exact ih _ (by omega) _ fl rfl _ mv
      · rw [ju, ← iu]; exact ih _ (by omega) _ fl rfl _ mu
      · rw [jw]
        have h0 : cidAt g ≠ 0 := by omega
        have h1 : cidAt g ≠ 1 := by omega
        simp only [rowOf, h0, h1, ite_false]

/-- From a face with the row `a`, a chain of hinged faces that all have the row `a` with the same
image id leads to face 0 or to the face that creates this id. -/
theorem fan_origin : ∀ g, g < 548 → ∀ a, tmem a (faceAt g) →
    ∃ h, h < 548 ∧ tmem a (faceAt h) ∧ imgOf h a = imgOf g a ∧
      (h = 0 ∨ (1 ≤ h ∧ cidAt h = imgOf g a)) ∧
      Relation.ReflTransGen
        (fun A B => A ∈ allFaces 1 ∧ B ∈ allFaces 1 ∧ spt a ∈ A ∧ spt a ∈ B ∧ Hinged netMap A B)
        (faceSet 1 (faceAt g)) (faceSet 1 (faceAt h)) := by
  suffices H : ∀ n, ∀ g, g < 548 → cidAt g = n → ∀ a, tmem a (faceAt g) →
      ∃ h, h < 548 ∧ tmem a (faceAt h) ∧ imgOf h a = imgOf g a ∧
        (h = 0 ∨ (1 ≤ h ∧ cidAt h = imgOf g a)) ∧
        Relation.ReflTransGen
          (fun A B => A ∈ allFaces 1 ∧ B ∈ allFaces 1 ∧ spt a ∈ A ∧ spt a ∈ B ∧ Hinged netMap A B)
          (faceSet 1 (faceAt g)) (faceSet 1 (faceAt h)) from fun g hg => H _ g hg rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g hg hc a ha
    by_cases g0 : g = 0
    · exact ⟨g, hg, ha, rfl, Or.inl g0, .refl⟩
    · obtain ⟨c2, cn, fl, cf, -, mv, mu, iv, iu⟩ := faceOK_facts (by omega) hg
      obtain ⟨gv, gu, jv, ju, jw, hall⟩ := face_ids (by omega) hg
      have step : ∀ r, tmem r (faceAt g) → tmem r (faceAt (parAt g)) →
          imgOf (parAt g) r = imgOf g r →
          ∃ h, h < 548 ∧ tmem r (faceAt h) ∧ imgOf h r = imgOf g r ∧
            (h = 0 ∨ (1 ≤ h ∧ cidAt h = imgOf g r)) ∧
            Relation.ReflTransGen
              (fun A B => A ∈ allFaces 1 ∧ B ∈ allFaces 1 ∧ spt r ∈ A ∧ spt r ∈ B ∧ Hinged netMap A B)
              (faceSet 1 (faceAt g)) (faceSet 1 (faceAt h)) := by
        intro r rg rf er
        obtain ⟨h, hh, hr, he, ho, hch⟩ := ih _ (by omega) _ fl rfl r rf
        rw [er] at he ho
        exact ⟨h, hh, hr, he, ho, .head ⟨mem_allFaces_iff.2 ⟨g, hg, rfl⟩,
          mem_allFaces_iff.2 ⟨_, fl, rfl⟩, tmem_face rg, tmem_face rf,
          hinged_parent (by omega) hg⟩ hch⟩
      rcases hall a ha with rfl | rfl | rfl
      · exact step _ gv mv (by rw [iv, jv])
      · exact step _ gu mu (by rw [iu, ju])
      · exact ⟨g, hg, ha, rfl, Or.inr ⟨by omega, jw.symm⟩, .refl⟩

/-- Two faces that use the same image id use it for the same row, and are joined by a chain of
hinged faces that all have this row: the id is one corner of the cut surface. -/
theorem same_corner {g g' a b : ℕ} (hg : g < 548) (hg' : g' < 548) (ha : tmem a (faceAt g))
    (hb : tmem b (faceAt g')) (e : imgOf g a = imgOf g' b) :
    a = b ∧ SameCorner (allFaces 1) netMap (spt a) (faceSet 1 (faceAt g)) (faceSet 1 (faceAt g')) := by
  have hab : a = b := by rw [← rowOf_img g hg a ha, ← rowOf_img g' hg' b hb, e]
  subst hab
  refine ⟨rfl, ?_⟩
  obtain ⟨h, hh, -, he, ho, hch⟩ := fan_origin g hg a ha
  obtain ⟨h', hh', -, he', ho', hch'⟩ := fan_origin g' hg' a hb
  have hsym : ∀ A B : Finset E3,
      (A ∈ allFaces 1 ∧ B ∈ allFaces 1 ∧ spt a ∈ A ∧ spt a ∈ B ∧ Hinged netMap A B) →
      (B ∈ allFaces 1 ∧ A ∈ allFaces 1 ∧ spt a ∈ B ∧ spt a ∈ A ∧ Hinged netMap B A) :=
    fun A B ⟨h1, h2, h3, h4, h5⟩ => ⟨h2, h1, h4, h3, hingedSymm h5⟩
  have hhh : h = h' := by
    obtain ⟨-, i0, -, -, -, -, -, -⟩ := root_facts
    have small : ∀ r, imgOf 0 r ≤ 2 := fun r => by
      rcases imgOf_mem 0 r with k | k | k <;> rw [k, i0] <;> simp
    rcases ho with h0 | ⟨p1, pc⟩
    · rcases ho' with h0' | ⟨p1', pc'⟩
      · rw [h0, h0']
      · exfalso
        obtain ⟨c2, -⟩ := faceOK_facts p1' hh'
        have := small a
        rw [h0] at he
        omega
    · rcases ho' with h0' | ⟨p1', pc'⟩
      · exfalso
        obtain ⟨c2, -⟩ := faceOK_facts p1 hh
        have := small a
        rw [h0'] at he'
        omega
      · exact cid_inj hh hh' (by rw [pc, pc', e])
  subst hhh
  exact hch.trans (rtg_symm hsym hch')

end Nets
end FlatDurer
