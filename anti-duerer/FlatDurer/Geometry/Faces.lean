module

public import FlatDurer.Geometry.Cover
public import FlatDurer.Geometry.Convex

public section

/-!
# Geometry: the listed faces of the squeezed solid

For each listed face `F` the real normal `NF s F` and level `cF F`; every listed face is an
`IsFace` of the squeezed solid.
-/

namespace FlatDurer

open Classical

/-- The integer functional of the face `F` on the table row `d`. -/
@[expose] def lin (F : ℕ × ℕ × ℕ) (d : ℤ × ℤ × ℤ) : ℤ := nX F * d.1 + nY F * d.2.1 + nZ F * d.2.2

/-- Real outward normal of the listed face `F` of the solid squeezed by `s`. -/
@[expose] noncomputable def NF (s : ℝ) (F : ℕ × ℕ × ℕ) : E3 := realN s (nX F) (nY F) (nZ F)

/-- Level of the listed face `F`. -/
@[expose] noncomputable def cF (F : ℕ × ℕ × ℕ) : ℝ := (nOff F : ℝ)

theorem inner_NF_sqp {s : ℝ} (hs : s ≠ 0) (F : ℕ × ℕ × ℕ) (d : ℤ × ℤ × ℤ) :
    inner ℝ (NF s F) (sqp s d) = (lin F d : ℝ) :=
  inner_realN_sqp hs _ _ _ d

theorem mem_vals {F : ℕ × ℕ × ℕ} {d : ℤ × ℤ × ℤ} :
    d ∈ vals F ↔ d = solidRow F.1 ∨ d = solidRow F.2.1 ∨ d = solidRow F.2.2 := by
  simp [vals]

theorem lin_eq_of_mem_vals (F : ℕ × ℕ × ℕ) {d : ℤ × ℤ × ℤ} (hd : d ∈ vals F) : lin F d = nOff F := by
  rcases mem_vals.1 hd with rfl | rfl | rfl <;> simp only [lin, nX, nY, nZ, nOff] <;> ring

theorem lin_lt_of_not_mem_vals {F : ℕ × ℕ × ℕ} (hF : F ∈ solidFaces) {d : ℤ × ℤ × ℤ}
    (hd : d ∈ solidTable) (hn : d ∉ vals F) : lin F d < nOff F := by
  have h := List.all_eq_true.1 solidFaces_support F hF
  rw [faceSupport_eq, List.all_eq_true] at h
  have h2 := h d hd
  simp only [Bool.or_eq_true, beq_iff_eq, below, decide_eq_true_eq] at h2
  rcases h2 with ((h2 | h2) | h2) | h2
  · exact absurd (mem_vals.2 (Or.inl h2)) hn
  · exact absurd (mem_vals.2 (Or.inr (Or.inl h2))) hn
  · exact absurd (mem_vals.2 (Or.inr (Or.inr h2))) hn
  · exact h2

theorem lin_le {F : ℕ × ℕ × ℕ} (hF : F ∈ solidFaces) {d : ℤ × ℤ × ℤ} (hd : d ∈ solidTable) :
    lin F d ≤ nOff F := by
  by_cases h : d ∈ vals F
  · exact (lin_eq_of_mem_vals F h).le
  · exact (lin_lt_of_not_mem_vals hF hd h).le

theorem solidFaces_lt {F : ℕ × ℕ × ℕ} (hF : F ∈ solidFaces) :
    F.1 < 276 ∧ F.2.1 < 276 ∧ F.2.2 < 276 := by
  have h := List.all_eq_true.1 rows_used.2 F hF
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem mem_faceSet {s : ℝ} {F : ℕ × ℕ × ℕ} {p : E3} :
    p ∈ faceSet s F ↔ p = solidPoint s F.1 ∨ p = solidPoint s F.2.1 ∨ p = solidPoint s F.2.2 := by
  simp [faceSet]

/-- Every point of the squeezed solid is on the inner side of each listed face. -/
theorem listed_le {s : ℝ} (hs : s ≠ 0) {F : ℕ × ℕ × ℕ} (hF : F ∈ solidFaces) :
    ∀ p ∈ squeezed solid e₃ s, inner ℝ (NF s F) p ≤ cF F := by
  intro p hp
  obtain ⟨d, hd, rfl⟩ := (mem_squeezed_iff p).1 hp
  rw [inner_NF_sqp hs, cF]
  exact_mod_cast lin_le hF hd

/-- Only the corners of a listed face lie on its plane. -/
theorem listed_mem {s : ℝ} (hs : s ≠ 0) {F : ℕ × ℕ × ℕ} (hF : F ∈ solidFaces) :
    ∀ p ∈ squeezed solid e₃ s, inner ℝ (NF s F) p = cF F → p ∈ faceSet s F := by
  intro p hp he
  obtain ⟨d, hd, rfl⟩ := (mem_squeezed_iff p).1 hp
  rw [inner_NF_sqp hs, cF] at he
  have he' : lin F d = nOff F := by exact_mod_cast he
  by_cases h : d ∈ vals F
  · rw [mem_faceSet]
    rcases mem_vals.1 h with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · exact absurd he' (lin_lt_of_not_mem_vals hF hd h).ne

theorem listed_lt {s : ℝ} (hs : s ≠ 0) {F : ℕ × ℕ × ℕ} (hF : F ∈ solidFaces) :
    ∀ p ∈ squeezed solid e₃ s, p ∉ faceSet s F → inner ℝ (NF s F) p < cF F := by
  intro p hp hn
  rcases (listed_le hs hF p hp).lt_or_eq with h | h
  · exact h
  · exact absurd (listed_mem hs hF p hp h) hn

/-- The corners of a triple lie on its plane. -/
theorem listed_eq {s : ℝ} (hs : s ≠ 0) (F : ℕ × ℕ × ℕ) :
    ∀ p ∈ faceSet s F, inner ℝ (NF s F) p = cF F := by
  intro p hp
  have : ∃ d ∈ vals F, p = sqp s d := by
    rcases mem_faceSet.1 hp with rfl | rfl | rfl
    · exact ⟨_, mem_vals.2 (Or.inl rfl), rfl⟩
    · exact ⟨_, mem_vals.2 (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨_, mem_vals.2 (Or.inr (Or.inr rfl)), rfl⟩
  obtain ⟨d, hd, rfl⟩ := this
  rw [inner_NF_sqp hs, cF]
  exact_mod_cast lin_eq_of_mem_vals F hd

theorem faceSet_subset {s : ℝ} {F : ℕ × ℕ × ℕ} (hF : F ∈ solidFaces) :
    faceSet s F ⊆ squeezed solid e₃ s := by
  obtain ⟨h1, h2, h3⟩ := solidFaces_lt hF
  intro p hp
  rcases mem_faceSet.1 hp with rfl | rfl | rfl
  · exact solidPoint_mem h1
  · exact solidPoint_mem h2
  · exact solidPoint_mem h3

theorem faceSet_card {s : ℝ} (hs : s ≠ 0) {F : ℕ × ℕ × ℕ} (hF : F ∈ solidFaces) :
    (faceSet s F).card = 3 := by
  have h := List.all_eq_true.1 faces_distinct F hF
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h12, h23⟩, h13⟩ := h
  have i := sqp_injective hs
  rw [faceSet, Finset.card_eq_three]
  refine ⟨_, _, _, fun e => h12 (i e), fun e => h13 (i e), fun e => h23 (i e), rfl⟩

theorem listed_isFace {s : ℝ} (hs : s ≠ 0) {F : ℕ × ℕ × ℕ} (hF : F ∈ solidFaces) :
    IsFace (squeezed solid e₃ s) (faceSet s F) :=
  ⟨faceSet_subset hF, faceSet_card hs hF, NF s F, cF F, listed_eq hs F, listed_lt hs hF⟩

theorem squeezed_card {s : ℝ} (hs : 0 < s) : (squeezed solid e₃ s).card = 276 := by
  rw [geom_squeezed_solid_eq, List.toFinset_card_of_nodup, List.length_map, List.length_range]
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi j hj h
  exact geom_solidPoint_injOn hs (List.mem_range.1 hi) (List.mem_range.1 hj) h

end FlatDurer
