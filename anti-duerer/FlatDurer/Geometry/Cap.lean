module

public import FlatDurer.Geometry.Polytope
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

public section

/-!
# Geometry: the cap below `ABD`
-/

namespace FlatDurer

open Classical

theorem inner_capAxis (x : E3) : inner ℝ capAxis x = -(x 2) := by
  simp [capAxis, inner_neg_left, inner_e₃]

theorem inner_capAxis_sqp (s : ℝ) (u : ℤ × ℤ × ℤ) :
    inner ℝ capAxis (sqp s u) = -(s * ((u.2.2 : ℝ) / 2 ^ 312)) := by
  rw [inner_capAxis, sqp_apply2]

theorem mem_faceSet_vals {s : ℝ} {F : ℕ × ℕ × ℕ} {p : E3} (hp : p ∈ faceSet s F) :
    ∃ u ∈ vals F, p = sqp s u := by
  rcases mem_faceSet.1 hp with rfl | rfl | rfl
  · exact ⟨_, mem_vals.2 (Or.inl rfl), rfl⟩
  · exact ⟨_, mem_vals.2 (Or.inr (Or.inl rfl)), rfl⟩
  · exact ⟨_, mem_vals.2 (Or.inr (Or.inr rfl)), rfl⟩

theorem mem_cellFaces {k : ℕ} {s : ℝ} {T : Finset E3} :
    T ∈ cellFaces k s ↔ ∃ f ∈ templateFaces, faceSet s (cellEntry k f) = T := by
  rw [cellFaces_eq]
  simp

theorem capOK_of {k : ℕ} (hk1 : 1 ≤ k) (hk : k < 4) {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) :
    capOK (cellEntry k f) = true := by
  have h := List.all_eq_true.1 cap_check f hf
  simp only [Bool.and_eq_true] at h
  interval_cases k
  · exact h.1.1
  · exact h.1.2
  · exact h.2

theorem cap0_le {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) :
    ∀ u ∈ vals (cellEntry 0 f), u.2.2 ≤ 0 := by
  intro u hu
  have h := List.all_eq_true.1 (List.all_eq_true.1 cap_check0 f hf) u hu
  simpa using h

theorem allFaces_mem_iff {s : ℝ} {T : Finset E3} :
    T ∈ allFaces s ↔ ∃ k < 4, ∃ f ∈ templateFaces, faceSet s (cellEntry k f) = T := by
  simp only [allFaces, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨F, hF, rfl⟩
    obtain ⟨k, hk, f, hf, rfl⟩ := (mem_solidFaces_iff F).1 hF
    exact ⟨k, hk, f, hf, rfl⟩
  · rintro ⟨k, hk, f, hf, rfl⟩
    exact ⟨_, cellEntry_mem hk hf, rfl⟩

theorem geom_capFaces_squeezed {s : ℝ} (hs : 0 < s) :
    capFaces (squeezed solid e₃ s) capAxis 0 = cellFaces 0 s := by
  ext T
  simp only [capFaces, Finset.mem_filter, geom_faces_squeezed hs, allFaces_mem_iff, mem_cellFaces]
  constructor
  · rintro ⟨⟨k, hk, f, hf, rfl⟩, hz⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · exact ⟨f, hf, rfl⟩
    · exfalso
      have h := capOK_of hk1 hk hf
      simp only [capOK, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨-, u, hu, hpos⟩, -⟩ := h
      have hmem : sqp s u ∈ faceSet s (cellEntry k f) := by
        rcases mem_vals.1 hu with rfl | rfl | rfl <;> simp [faceSet, solidPoint_eq_sqp]
      have := hz _ hmem
      rw [inner_capAxis_sqp] at this
      have : (0 : ℝ) < u.2.2 := by exact_mod_cast hpos
      have : 0 < s * ((u.2.2 : ℝ) / 2 ^ 312) := by positivity
      linarith
  · rintro ⟨f, hf, rfl⟩
    refine ⟨⟨0, by norm_num, f, hf, rfl⟩, ?_⟩
    intro p hp
    obtain ⟨u, hu, rfl⟩ := mem_faceSet_vals hp
    rw [inner_capAxis_sqp]
    have : (u.2.2 : ℝ) ≤ 0 := by exact_mod_cast cap0_le hf u hu
    have : s * ((u.2.2 : ℝ) / 2 ^ 312) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs.le (div_nonpos_of_nonpos_of_nonneg this (by positivity))
    linarith

theorem rim_faces : (0, 1, 8) ∈ templateFaces ∧ (0, 3, 2) ∈ templateFaces ∧
    (1, 2, 12) ∈ templateFaces ∧ cellEntry 0 (0, 1, 8) = (0, 8, 1) ∧ cellEntry 0 (0, 3, 2) = (0, 2, 3) ∧
    cellEntry 0 (1, 2, 12) = (1, 12, 2) := by decide +kernel

theorem cap_rim {s : ℝ} (hs : 0 < s) {L : List (ℤ × ℤ × ℤ)} {F : ℕ × ℕ × ℕ} {g : ℕ × ℕ × ℕ}
    (hg : g ∈ templateFaces) (hL : ∀ u ∈ L, u ∈ vals (cellEntry 0 g))
    (hF : (vals F).all (zeroIn L) = true) {x : E3}
    (hpos : ∀ u ∈ vals F, 0 ≤ u.2.2) (hx : x ∈ convexHull ℝ (faceSet s F : Set E3))
    (hz : 0 ≤ inner ℝ capAxis x) :
    x ∈ ⋃ T ∈ capFaces (squeezed solid e₃ s) capAxis 0, convexHull ℝ (T : Set E3) := by
  simp only [Set.mem_iUnion]
  refine ⟨faceSet s (cellEntry 0 g), ?_, ?_⟩
  · rw [geom_capFaces_squeezed hs, mem_cellFaces]; exact ⟨g, hg, rfl⟩
  · refine mem_convexHull_of_filter_subset (n := capAxis) (c := 0) ?_ ?_ hx hz
    · intro p hp
      obtain ⟨u, hu, rfl⟩ := mem_faceSet_vals hp
      rw [inner_capAxis_sqp]
      have : (0 : ℝ) ≤ u.2.2 := by exact_mod_cast hpos u hu
      have : 0 ≤ s * ((u.2.2 : ℝ) / 2 ^ 312) := by positivity
      linarith
    · intro p hp he
      obtain ⟨u, hu, rfl⟩ := mem_faceSet_vals hp
      rw [inner_capAxis_sqp] at he
      have h0 : (u.2.2 : ℝ) = 0 := by
        have : s * ((u.2.2 : ℝ) / 2 ^ 312) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hs.ne'
        · simpa using h
      have h0' : u.2.2 = 0 := by exact_mod_cast h0
      have hin := List.all_eq_true.1 hF u hu
      simp only [zeroIn, Bool.or_eq_true, decide_eq_true_eq, h0', lt_self_iff_false, false_or,
        List.contains_iff_mem] at hin
      exact sqp_mem_faceSet (mem_vals.1 (hL u hin))

theorem geom_squeezed_isCap {s : ℝ} (hs : 0 < s) : IsCap (squeezed solid e₃ s) capAxis 0 := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hz⟩
    obtain ⟨F, hF, hxF⟩ := frontier_mem_listed hs hx
    obtain ⟨k, hk, f, hf, rfl⟩ := (mem_solidFaces_iff F).1 hF
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp only [Set.mem_iUnion]
      refine ⟨faceSet s (cellEntry 0 f), ?_, hxF⟩
      rw [geom_capFaces_squeezed hs, mem_cellFaces]; exact ⟨f, hf, rfl⟩
    · have h := capOK_of hk1 hk hf
      simp only [capOK, Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨hpos, -⟩, hz3⟩ := h
      have hpos' : ∀ u ∈ vals (cellEntry k f), 0 ≤ u.2.2 := by
        intro u hu; simpa using List.all_eq_true.1 hpos u hu
      obtain ⟨g1, g2, g3, e1, e2, e3⟩ := rim_faces
      rcases hz3 with (h | h) | h
      · refine cap_rim hs g1 ?_ h hpos' hxF hz
        intro u hu; rw [e1]; simp at hu; rcases hu with rfl | rfl <;> simp [vals]
      · refine cap_rim hs g2 ?_ h hpos' hxF hz
        intro u hu; rw [e2]; simp at hu; rcases hu with rfl | rfl <;> simp [vals]
      · refine cap_rim hs g3 ?_ h hpos' hxF hz
        intro u hu; rw [e3]; simp at hu; rcases hu with rfl | rfl <;> simp [vals]
  · intro hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨T, hT, hxT⟩ := hx
    have hT' := hT
    simp only [capFaces, Finset.mem_filter] at hT'
    obtain ⟨hTf, hTz⟩ := hT'
    simp only [faces, Finset.mem_filter, Finset.mem_powerset] at hTf
    obtain ⟨hTS, -, hcard, n, c, hTc, hSc⟩ := hTf
    refine ⟨face_hull_frontier hTS (by rw [hcard, squeezed_card hs]; norm_num)
      (by rw [← Finset.card_pos, hcard]; norm_num) hTc hSc hxT, ?_⟩
    exact inner_ge_of_mem_convexHull (fun p hp => hTz p hp) hxT

end FlatDurer
