module

public import FlatDurer.Geometry.Fill

public section

/-!
# Geometry: the squeezed solid is a triangulated polytope with exactly the listed faces
-/

namespace FlatDurer

open Classical

theorem square_facts {d : ℤ × ℤ × ℤ} (hd : d ∈ solidTable) :
    0 ≤ d.1 ∧ d.1 ≤ 2 ^ 168 ∧ 0 ≤ d.2.1 ∧ d.2.1 ≤ 2 ^ 168 ∧
      (d.1 = 0 → d = solidRow 0 ∨ d = solidRow 2) ∧
      (d.1 = 2 ^ 168 → d = solidRow 1 ∨ d = solidRow 71) ∧
      (d.2.1 = 0 → d = solidRow 0 ∨ d = solidRow 1) ∧
      (d.2.1 = 2 ^ 168 → d = solidRow 2 ∨ d = solidRow 71) := by
  have h := List.all_eq_true.1 square_check d hd
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩
  · intro e; rcases h5 with (h5 | h5) | h5
    · exact absurd e h5
    · exact Or.inl h5
    · exact Or.inr h5
  · intro e; rcases h6 with (h6 | h6) | h6
    · exact absurd e h6
    · exact Or.inl h6
    · exact Or.inr h6
  · intro e; rcases h7 with (h7 | h7) | h7
    · exact absurd e h7
    · exact Or.inl h7
    · exact Or.inr h7
  · intro e; rcases h8 with (h8 | h8) | h8
    · exact absurd e h8
    · exact Or.inl h8
    · exact Or.inr h8

/-- A frontier point on a side of the square lies on the listed face `F` through that side. -/
theorem side_case {s : ℝ} {x : E3} (hx : x ∈ convexHull ℝ (squeezed solid e₃ s : Set E3))
    (n : E3) (c : ℝ) {F : ℕ × ℕ × ℕ} (hF : F ∈ solidFaces)
    (hle : ∀ d ∈ solidTable, inner ℝ n (sqp s d) ≤ c)
    (heq : ∀ d ∈ solidTable, inner ℝ n (sqp s d) = c → sqp s d ∈ faceSet s F)
    (hc : c ≤ inner ℝ n x) : ∃ F ∈ solidFaces, x ∈ convexHull ℝ (faceSet s F : Set E3) := by
  refine ⟨F, hF, mem_convexHull_of_filter_subset ?_ ?_ hx hc⟩
  · intro p hp
    obtain ⟨d, hd, rfl⟩ := (mem_squeezed_iff p).1 hp
    exact hle d hd
  · intro p hp he
    obtain ⟨d, hd, rfl⟩ := (mem_squeezed_iff p).1 hp
    exact heq d hd he

theorem sqp_mem_faceSet {s : ℝ} {d : ℤ × ℤ × ℤ} {F : ℕ × ℕ × ℕ}
    (h : d = solidRow F.1 ∨ d = solidRow F.2.1 ∨ d = solidRow F.2.2) : sqp s d ∈ faceSet s F := by
  rw [mem_faceSet]
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Every frontier point of the squeezed solid lies on a listed face. -/
theorem frontier_mem_listed {s : ℝ} (hs : 0 < s) {x : E3}
    (hx : x ∈ frontier (convexHull ℝ (squeezed solid e₃ s : Set E3))) :
    ∃ F ∈ solidFaces, x ∈ convexHull ℝ (faceSet s F : Set E3) := by
  have hxc := frontier_subset_convexHull _ hx
  obtain ⟨hA, hB, hD, hC, hBD⟩ := side_faces
  by_cases hF : ∃ F ∈ solidFaces, cF F ≤ inner ℝ (NF s F) x
  · obtain ⟨F, hF, hc⟩ := hF
    exact ⟨F, hF, mem_convexHull_of_filter_subset (listed_le hs.ne' hF) (listed_mem hs.ne' hF)
      hxc hc⟩
  push Not at hF
  by_cases h0 : x 0 ≤ 0
  · refine side_case hxc (mk3 (-1) 0 0) 0 hA ?_ ?_ (by rw [inner_mk3]; linarith)
    · intro d hd
      rw [inner_mk3, sqp_apply0]
      have := (square_facts hd).1
      have : (0 : ℝ) ≤ d.1 := by exact_mod_cast this
      have : (0 : ℝ) ≤ d.1 / 2 ^ 168 := by positivity
      linarith
    · intro d hd he
      rw [inner_mk3, sqp_apply0] at he
      have : (d.1 : ℝ) = 0 := by
        have : (d.1 : ℝ) / 2 ^ 168 = 0 := by linarith
        simpa using this
      have := (square_facts hd).2.2.2.2.1 (by exact_mod_cast this)
      apply sqp_mem_faceSet
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  by_cases h0' : 1 ≤ x 0
  · refine side_case hxc (mk3 1 0 0) 1 hB ?_ ?_ (by rw [inner_mk3]; linarith)
    · intro d hd
      rw [inner_mk3, sqp_apply0]
      have := (square_facts hd).2.1
      have : (d.1 : ℝ) ≤ 2 ^ 168 := by exact_mod_cast this
      have : (d.1 : ℝ) / 2 ^ 168 ≤ 1 := by rw [div_le_one (by positivity)]; exact this
      linarith
    · intro d hd he
      rw [inner_mk3, sqp_apply0] at he
      have : (d.1 : ℝ) = 2 ^ 168 := by
        have : (d.1 : ℝ) / 2 ^ 168 = 1 := by linarith
        field_simp at this; exact this
      have := (square_facts hd).2.2.2.2.2.1 (by exact_mod_cast this)
      apply sqp_mem_faceSet
      rcases this with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
  by_cases h1 : x 1 ≤ 0
  · refine side_case hxc (mk3 0 (-1) 0) 0 hD ?_ ?_ (by rw [inner_mk3]; linarith)
    · intro d hd
      rw [inner_mk3, sqp_apply1]
      have := (square_facts hd).2.2.1
      have : (0 : ℝ) ≤ d.2.1 := by exact_mod_cast this
      have : (0 : ℝ) ≤ d.2.1 / 2 ^ 168 := by positivity
      linarith
    · intro d hd he
      rw [inner_mk3, sqp_apply1] at he
      have : (d.2.1 : ℝ) = 0 := by
        have : (d.2.1 : ℝ) / 2 ^ 168 = 0 := by linarith
        simpa using this
      have := (square_facts hd).2.2.2.2.2.2.1 (by exact_mod_cast this)
      apply sqp_mem_faceSet
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  by_cases h1' : 1 ≤ x 1
  · refine side_case hxc (mk3 0 1 0) 1 hC ?_ ?_ (by rw [inner_mk3]; linarith)
    · intro d hd
      rw [inner_mk3, sqp_apply1]
      have := (square_facts hd).2.2.2.1
      have : (d.2.1 : ℝ) ≤ 2 ^ 168 := by exact_mod_cast this
      have : (d.2.1 : ℝ) / 2 ^ 168 ≤ 1 := by rw [div_le_one (by positivity)]; exact this
      linarith
    · intro d hd he
      rw [inner_mk3, sqp_apply1] at he
      have : (d.2.1 : ℝ) = 2 ^ 168 := by
        have : (d.2.1 : ℝ) / 2 ^ 168 = 1 := by linarith
        field_simp at this; exact this
      have := (square_facts hd).2.2.2.2.2.2.2 (by exact_mod_cast this)
      apply sqp_mem_faceSet
      rcases this with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
  push Not at h0 h0' h1 h1'
  exact absurd (mem_interior_of_strict hs h0 h0' h1 h1' hF) hx.2

/-- Extreme points via the vertex certificates. -/
theorem squeezed_extreme {s : ℝ} (hs : 0 < s) :
    ∀ p ∈ squeezed solid e₃ s, p ∈ (convexHull ℝ (squeezed solid e₃ s : Set E3)).extremePoints ℝ := by
  intro p hp
  obtain ⟨d, hd, rfl⟩ := (mem_squeezed_iff p).1 hp
  obtain ⟨i, hi, rfl⟩ := (mem_solidTable_iff d).1 hd
  obtain ⟨⟨F, G, H⟩, hc⟩ := vertexCert_ok i hi
  simp only [vcOK, Bool.and_eq_true, List.contains_iff_mem] at hc
  obtain ⟨⟨⟨⟨⟨⟨hF, hG⟩, hH⟩, iF⟩, iG⟩, iH⟩, hv⟩ := hc
  rw [tmemB_iff] at iF iG iH
  have hvF : solidRow i ∈ vals F := by
    rw [mem_vals]; rcases iF with rfl | rfl | rfl <;> simp
  have hvG : solidRow i ∈ vals G := by
    rw [mem_vals]; rcases iG with rfl | rfl | rfl <;> simp
  have hvH : solidRow i ∈ vals H := by
    rw [mem_vals]; rcases iH with rfl | rfl | rfl <;> simp
  have hv' : ∀ u ∈ vals F, u ∈ vals G → u ∈ vals H → u = solidRow i := by
    intro u hu hG' hH'
    have := List.all_eq_true.1 hv u hu
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at this
    rcases this with (h | h) | h
    · simp at h; exact absurd hG' h
    · simp at h; exact absurd hH' h
    · exact h
  apply mem_extremePoints_of_max hp (NF s F + NF s G + NF s H)
  intro q hq hne
  obtain ⟨d', hd', rfl⟩ := (mem_squeezed_iff q).1 hq
  simp only [inner_add_left, inner_NF_sqp hs.ne']
  rw [lin_eq_of_mem_vals F hvF, lin_eq_of_mem_vals G hvG, lin_eq_of_mem_vals H hvH]
  have l1 := lin_le hF hd'
  have l2 := lin_le hG hd'
  have l3 := lin_le hH hd'
  have : lin F d' + lin G d' + lin H d' < nOff F + nOff G + nOff H := by
    by_cases a : d' ∈ vals F
    · by_cases b : d' ∈ vals G
      · by_cases c : d' ∈ vals H
        · exact absurd (by rw [hv' d' a b c]) hne
        · have := lin_lt_of_not_mem_vals hH hd' c; omega
      · have := lin_lt_of_not_mem_vals hG hd' b; omega
    · have := lin_lt_of_not_mem_vals hF hd' a; omega
  exact_mod_cast this

theorem squeezed_interior_nonempty {s : ℝ} (hs : 0 < s) :
    (interior (convexHull ℝ (squeezed solid e₃ s : Set E3))).Nonempty := by
  refine ⟨sqp s (2 ^ 167, 2 ^ 167, 2 ^ 310), mem_interior_of_strict hs ?_ ?_ ?_ ?_ ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro F hF
    rw [inner_NF_sqp hs.ne', cF]
    have := List.all_eq_true.1 interior_check F hF
    simp only [below, decide_eq_true_eq] at this
    exact_mod_cast this

theorem geom_squeezed_isTriangulatedPolytope {s : ℝ} (hs : 0 < s) :
    IsTriangulatedPolytope (squeezed solid e₃ s) := by
  refine ⟨squeezed_extreme hs, squeezed_interior_nonempty hs, ?_⟩
  intro x hx
  obtain ⟨F, hF, hxF⟩ := frontier_mem_listed hs hx
  exact ⟨_, listed_isFace hs.ne' hF, hxF⟩

/-- A face with a nonzero normal: its hull lies in the frontier. -/
theorem isFace_normal_ne {S T : Finset E3} (hST : T.card < S.card) (hTne : T.Nonempty) {n : E3}
    {c : ℝ} (hT : ∀ p ∈ T, inner ℝ n p = c) (hS : ∀ p ∈ S, p ∉ T → inner ℝ n p < c) : n ≠ 0 := by
  rintro rfl
  obtain ⟨p, hp, hpT⟩ := Finset.exists_mem_notMem_of_card_lt_card hST
  have h1 := hS p hp hpT
  obtain ⟨a, ha⟩ := hTne
  have := hT a ha
  simp at this h1
  linarith

theorem isFace_le {S T : Finset E3} {n : E3} {c : ℝ} (hT : ∀ p ∈ T, inner ℝ n p = c)
    (hS : ∀ p ∈ S, p ∉ T → inner ℝ n p < c) : ∀ p ∈ S, inner ℝ n p ≤ c := by
  intro p hp
  by_cases h : p ∈ T
  · exact (hT p h).le
  · exact (hS p hp h).le

theorem face_hull_frontier {S T : Finset E3} (hTS : T ⊆ S) (hST : T.card < S.card)
    (hTne : T.Nonempty) {n : E3}
    {c : ℝ} (hT : ∀ p ∈ T, inner ℝ n p = c) (hS : ∀ p ∈ S, p ∉ T → inner ℝ n p < c) {x : E3}
    (hx : x ∈ convexHull ℝ (T : Set E3)) : x ∈ frontier (convexHull ℝ (S : Set E3)) := by
  have hn := isFace_normal_ne hST hTne hT hS
  have hxS : x ∈ convexHull ℝ (S : Set E3) := convexHull_mono (by exact_mod_cast hTS) hx
  refine mem_frontier_of_not_interior hxS (not_mem_interior_of_max (c := c) hn ?_ ?_)
  · intro y hy
    exact inner_le_of_mem_convexHull (fun p hp => isFace_le hT hS p hp) hy
  · exact (inner_eq_of_mem_convexHull hT hx).ge

theorem isFace_eq_listed {s : ℝ} (hs : 0 < s) {T : Finset E3}
    (hT : IsFace (squeezed solid e₃ s) T) : ∃ F ∈ solidFaces, faceSet s F = T := by
  obtain ⟨hTS, hcard, n, c, hTc, hSc⟩ := hT
  obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.1 hcard
  have hlt : ({a, b, d} : Finset E3).card < (squeezed solid e₃ s).card := by
    rw [hcard, squeezed_card hs]; norm_num
  set g : E3 := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • d with hg
  have hgT : g ∈ convexHull ℝ (({a, b, d} : Finset E3) : Set E3) :=
    combo3_mem (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hgf := face_hull_frontier hTS hlt (by simp) hTc hSc hgT
  obtain ⟨F, hF, hgF⟩ := frontier_mem_listed hs hgf
  have he := inner_eq_of_mem_convexHull (listed_eq hs.ne' F) hgF
  have haS : a ∈ squeezed solid e₃ s := hTS (by simp)
  have hbS : b ∈ squeezed solid e₃ s := hTS (by simp)
  have hdS : d ∈ squeezed solid e₃ s := hTS (by simp)
  have la := listed_le hs.ne' hF a haS
  have lb := listed_le hs.ne' hF b hbS
  have ld := listed_le hs.ne' hF d hdS
  rw [hg, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right] at he
  have ea : inner ℝ (NF s F) a = cF F := by linarith
  have eb : inner ℝ (NF s F) b = cF F := by linarith
  have ed : inner ℝ (NF s F) d = cF F := by linarith
  refine ⟨F, hF, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact listed_mem hs.ne' hF _ haS ea
    · exact listed_mem hs.ne' hF _ hbS eb
    · exact listed_mem hs.ne' hF _ hdS ed
  · rw [faceSet_card hs.ne' hF, hcard]

theorem geom_faces_squeezed {s : ℝ} (hs : 0 < s) : faces (squeezed solid e₃ s) = allFaces s := by
  ext T
  simp only [faces, allFaces, Finset.mem_filter, Finset.mem_powerset, List.mem_toFinset,
    List.mem_map]
  constructor
  · rintro ⟨-, hT⟩
    exact isFace_eq_listed hs hT
  · rintro ⟨F, hF, rfl⟩
    exact ⟨faceSet_subset hF, listed_isFace hs.ne' hF⟩

end FlatDurer
