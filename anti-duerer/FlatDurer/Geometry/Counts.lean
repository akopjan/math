module

public import FlatDurer.Geometry.Cap
public import FlatDurer.Geometry.CountsChecks

public section

/-!
# Geometry: vertex and face counts

The squeezed solid has exactly 548 faces, and its cap below `ABD` has 71 vertices and 137 faces.
Distinct listed row triples give distinct point sets: no listed triple has all three corners
among the corners of a later one (`CountsChecks`), and the squeeze is injective on the 276 rows.
-/

namespace FlatDurer

theorem pairwise_of_tails {l : List (ℕ × ℕ × ℕ)} (h : l.tails.all headOK = true) :
    l.Pairwise fun F G => ¬ (tmem F.1 G ∧ tmem F.2.1 G ∧ tmem F.2.2 G) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons F l ih =>
    rw [List.tails_cons, List.all_cons, Bool.and_eq_true] at h
    refine List.pairwise_cons.2 ⟨fun G hG hc => ?_, ih h.2⟩
    have hG' := List.all_eq_true.1 h.1 G hG
    rw [← tmemB_iff, ← tmemB_iff, ← tmemB_iff] at hc
    rw [hc.1, hc.2.1, hc.2.2] at hG'
    exact absurd hG' (by decide)

theorem solidFaces_pairwise :
    solidFaces.Pairwise fun F G => ¬ (tmem F.1 G ∧ tmem F.2.1 G ∧ tmem F.2.2 G) :=
  pairwise_of_tails solidFaces_tails_ok

theorem capFaceList_pairwise :
    capFaceList.Pairwise fun F G => ¬ (tmem F.1 G ∧ tmem F.2.1 G ∧ tmem F.2.2 G) :=
  pairwise_of_tails capFaceList_tails_ok

theorem capFaceList_lt' : ∀ F ∈ capFaceList, F.1 < 276 ∧ F.2.1 < 276 ∧ F.2.2 < 276 := by
  intro F hF
  have h := List.all_eq_true.1 capFaceList_lt F hF
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem map_cellEntry_zero : templateFaces.map (cellEntry 0) = capFaceList := by
  unfold capFaceList
  refine List.map_congr_left fun f _ => ?_
  simp [cellEntry]

open Classical in
/-- Equal faces from listed triples have the same corners. -/
theorem tmem_of_faceSet_eq {s : ℝ} (hs : 0 < s) {F G : ℕ × ℕ × ℕ}
    (hF : F.1 < 276 ∧ F.2.1 < 276 ∧ F.2.2 < 276) (hG : G.1 < 276 ∧ G.2.1 < 276 ∧ G.2.2 < 276)
    (h : faceSet s F = faceSet s G) : tmem F.1 G ∧ tmem F.2.1 G ∧ tmem F.2.2 G := by
  have key : ∀ i, i < 276 → solidPoint s i ∈ faceSet s G → tmem i G := by
    intro i hi hm
    rw [mem_faceSet] at hm
    rcases hm with e | e | e
    · exact Or.inl (geom_solidPoint_injOn hs hi hG.1 e)
    · exact Or.inr (Or.inl (geom_solidPoint_injOn hs hi hG.2.1 e))
    · exact Or.inr (Or.inr (geom_solidPoint_injOn hs hi hG.2.2 e))
  refine ⟨key _ hF.1 ?_, key _ hF.2.1 ?_, key _ hF.2.2 ?_⟩ <;> rw [← h, mem_faceSet] <;> simp

open Classical in
/-- A list of row triples that passes the corner check gives as many faces as triples. -/
theorem card_faceSets {s : ℝ} (hs : 0 < s) (l : List (ℕ × ℕ × ℕ))
    (hl : ∀ F ∈ l, F.1 < 276 ∧ F.2.1 < 276 ∧ F.2.2 < 276)
    (hp : l.Pairwise fun F G => ¬ (tmem F.1 G ∧ tmem F.2.1 G ∧ tmem F.2.2 G)) :
    (l.map (faceSet s)).toFinset.card = l.length := by
  have hnd : (l.map (faceSet s)).Nodup := by
    apply List.Pairwise.map
    · exact fun a b h => h
    · exact hp.imp_of_mem fun ha hb hab heq => hab (tmem_of_faceSet_eq hs (hl _ ha) (hl _ hb) heq)
  rw [List.toFinset_card_of_nodup hnd, List.length_map]

/-- The squeezed solid has exactly 548 faces. -/
theorem geom_faces_squeezed_card {s : ℝ} (hs : 0 < s) : (faces (squeezed solid e₃ s)).card = 548 := by
  rw [geom_faces_squeezed hs, allFaces,
    card_faceSets hs solidFaces (fun F hF => solidFaces_lt hF) solidFaces_pairwise, solidFaces_length]

/-- The cap below `ABD` has exactly 137 faces. -/
theorem geom_capFaces_card {s : ℝ} (hs : 0 < s) : (capFaces (squeezed solid e₃ s) capAxis 0).card = 137 := by
  rw [geom_capFaces_squeezed hs, cellFaces_eq]
  rw [map_cellEntry_zero, card_faceSets hs capFaceList capFaceList_lt' capFaceList_pairwise,
    capFaceList_length]

theorem solidPoint_apply2 (s : ℝ) (i : ℕ) :
    solidPoint s i 2 = s * (((solidRow i).2.2 : ℝ) / 2 ^ 312) := by
  rw [solidPoint_eq_sqp, sqp_apply2]

theorem cap_iff_row {s : ℝ} (hs : 0 < s) (i : ℕ) :
    (0 : ℝ) ≤ inner ℝ capAxis (solidPoint s i) ↔ (solidRow i).2.2 ≤ 0 := by
  rw [inner_capAxis, solidPoint_apply2]
  constructor
  · intro h
    have h1 : s * (((solidRow i).2.2 : ℝ) / 2 ^ 312) ≤ 0 := by linarith
    have h2 : ((solidRow i).2.2 : ℝ) / 2 ^ 312 ≤ 0 := by
      by_contra hc
      rw [not_le] at hc
      have := mul_pos hs hc
      linarith
    have h3 : ((solidRow i).2.2 : ℝ) ≤ 0 := by
      have hpos : (0 : ℝ) < 2 ^ 312 := by positivity
      have := (div_le_iff₀ hpos).1 h2
      simpa using this
    exact_mod_cast h3
  · intro h
    have h3 : ((solidRow i).2.2 : ℝ) ≤ 0 := by exact_mod_cast h
    have h2 : ((solidRow i).2.2 : ℝ) / 2 ^ 312 ≤ 0 := div_nonpos_of_nonpos_of_nonneg h3 (by positivity)
    have := mul_nonpos_of_nonneg_of_nonpos hs.le h2
    linarith

/-- The cap below `ABD` has exactly 71 vertices: the points of the squeezed solid in `z ≤ 0`. -/
theorem geom_cap_vertices_card {s : ℝ} (hs : 0 < s) :
    ((squeezed solid e₃ s).filter fun p => (0 : ℝ) ≤ inner ℝ capAxis p).card = 71 := by
  classical
  have hset : ((squeezed solid e₃ s).filter fun p => (0 : ℝ) ≤ inner ℝ capAxis p) =
      ((List.range 71).map (solidPoint s)).toFinset := by
    ext p
    rw [Finset.mem_filter, geom_squeezed_solid_eq, List.mem_toFinset, List.mem_toFinset,
      List.mem_map, List.mem_map]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hc⟩
      refine ⟨i, ?_, rfl⟩
      rw [← rows_nonpos, List.mem_filter]
      exact ⟨hi, decide_eq_true ((cap_iff_row hs i).1 hc)⟩
    · rintro ⟨i, hi, rfl⟩
      rw [← rows_nonpos, List.mem_filter] at hi
      exact ⟨⟨i, hi.1, rfl⟩, (cap_iff_row hs i).2 (of_decide_eq_true hi.2)⟩
  rw [hset]
  have hnd : ((List.range 71).map (solidPoint s)).Nodup := by
    refine (List.nodup_range).map_on ?_
    intro i hi j hj h
    rw [List.mem_range] at hi hj
    exact geom_solidPoint_injOn hs (by omega) (by omega) h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_range]

end FlatDurer
