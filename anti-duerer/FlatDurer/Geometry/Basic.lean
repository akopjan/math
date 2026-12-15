module

public import FlatDurer.Blueprint

public section

/-!
# Geometry: basic facts about the solid's coordinates

Coordinates of squeezed rows, inner products with integer normals, and the cheap
statements (`norm_capAxis`, `solid_card`, `solid_rational`, `squeezed_solid_eq`,
`solidPoint_injOn`, `allFaces_eq_cells`).
-/

namespace FlatDurer

open Classical

/-- A point of three-space by coordinates. -/
@[expose] noncomputable def mk3 (x y z : ℝ) : E3 := !₂[x, y, z]

@[simp] theorem mk3_apply0 (x y z : ℝ) : (mk3 x y z) 0 = x := by simp [mk3]
@[simp] theorem mk3_apply1 (x y z : ℝ) : (mk3 x y z) 1 = y := by simp [mk3]
@[simp] theorem mk3_apply2 (x y z : ℝ) : (mk3 x y z) 2 = z := by simp [mk3]

theorem inner_eq3 (u v : E3) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  ring

theorem ext3 {u v : E3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

theorem inner_e₃ (x : E3) : inner ℝ e₃ x = x 2 := by
  simp [e₃, EuclideanSpace.inner_single_left]

theorem squeeze_apply (s : ℝ) (x : E3) :
    squeeze e₃ s x = mk3 (x 0) (x 1) (s * x 2) := by
  rw [squeeze, inner_e₃]
  apply ext3 <;> simp [e₃]
  ring

/-- The squeezed point of the table row `d`. -/
@[expose] noncomputable def sqp (s : ℝ) (d : ℤ × ℤ × ℤ) : E3 := squeeze e₃ s (rowPoint d)

theorem rowPoint_eq (d : ℤ × ℤ × ℤ) :
    rowPoint d = mk3 ((d.1 : ℝ) / 2 ^ 168) ((d.2.1 : ℝ) / 2 ^ 168) ((d.2.2 : ℝ) / 2 ^ 312) := by
  unfold rowPoint mk3; rfl

theorem sqp_eq (s : ℝ) (d : ℤ × ℤ × ℤ) :
    sqp s d = mk3 ((d.1 : ℝ) / 2 ^ 168) ((d.2.1 : ℝ) / 2 ^ 168) (s * ((d.2.2 : ℝ) / 2 ^ 312)) := by
  simp [sqp, squeeze_apply, rowPoint_eq]

theorem solidPoint_eq_sqp (s : ℝ) (i : ℕ) : solidPoint s i = sqp s (solidRow i) := by
  unfold solidPoint sqp; rfl

@[simp] theorem sqp_apply0 (s : ℝ) (d : ℤ × ℤ × ℤ) : sqp s d 0 = (d.1 : ℝ) / 2 ^ 168 := by
  simp [sqp_eq]
@[simp] theorem sqp_apply1 (s : ℝ) (d : ℤ × ℤ × ℤ) : sqp s d 1 = (d.2.1 : ℝ) / 2 ^ 168 := by
  simp [sqp_eq]
@[simp] theorem sqp_apply2 (s : ℝ) (d : ℤ × ℤ × ℤ) : sqp s d 2 = s * ((d.2.2 : ℝ) / 2 ^ 312) := by
  simp [sqp_eq]

theorem sqp_injective {s : ℝ} (hs : s ≠ 0) : Function.Injective (sqp s) := by
  intro d d' h
  have h0 := congrArg (fun v : E3 => v 0) h
  have h1 := congrArg (fun v : E3 => v 1) h
  have h2 := congrArg (fun v : E3 => v 2) h
  simp only [sqp_apply0, sqp_apply1, sqp_apply2] at h0 h1 h2
  have e0 : (d.1 : ℝ) = d'.1 := by
    have := h0; field_simp at this; exact this
  have e1 : (d.2.1 : ℝ) = d'.2.1 := by
    have := h1; field_simp at this; exact this
  have e2 : (d.2.2 : ℝ) = d'.2.2 := by
    have := mul_left_cancel₀ hs h2
    field_simp at this; exact this
  have := Int.cast_injective (α := ℝ) e0
  have := Int.cast_injective (α := ℝ) e1
  have := Int.cast_injective (α := ℝ) e2
  ext <;> assumption

theorem rowPoint_injective : Function.Injective rowPoint := by
  intro d d' h
  have : sqp 1 d = sqp 1 d' := by simp [sqp, h]
  exact sqp_injective one_ne_zero this

/-- Real normal for an integer normal `(a, b, c)` of the table, adapted to the squeeze `s`. -/
@[expose] noncomputable def realN (s : ℝ) (a b c : ℤ) : E3 :=
  mk3 ((a : ℝ) * 2 ^ 168) ((b : ℝ) * 2 ^ 168) ((c : ℝ) * 2 ^ 312 / s)

theorem inner_realN_sqp {s : ℝ} (hs : s ≠ 0) (a b c : ℤ) (d : ℤ × ℤ × ℤ) :
    inner ℝ (realN s a b c) (sqp s d) = ((a * d.1 + b * d.2.1 + c * d.2.2 : ℤ) : ℝ) := by
  rw [inner_eq3]
  simp only [realN, mk3_apply0, mk3_apply1, mk3_apply2, sqp_apply0, sqp_apply1, sqp_apply2]
  push_cast
  field_simp

/-! ## Lists -/

theorem allDistinct_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ l : List α, allDistinct l = true → l.Nodup
  | [] => fun _ => List.nodup_nil
  | a :: l => by
    intro h
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.2 ⟨?_, allDistinct_nodup l h.2⟩
    intro ha
    have : l.contains a = true := List.contains_iff_mem.2 ha
    rw [this] at h
    exact absurd h.1 (by decide)

theorem solidTable_nodup : solidTable.Nodup := allDistinct_nodup _ solidTable_distinct

theorem solidRow_eq_getElem {i : ℕ} (hi : i < solidTable.length) :
    solidRow i = solidTable[i] := by
  simp [solidRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem solidRow_mem {i : ℕ} (hi : i < 276) : solidRow i ∈ solidTable := by
  have hi' : i < solidTable.length := by rw [solidTable_length]; exact hi
  rw [solidRow_eq_getElem hi']
  exact List.getElem_mem hi'

theorem solidRow_inj {i j : ℕ} (hi : i < 276) (hj : j < 276) (h : solidRow i = solidRow j) :
    i = j := by
  have hi' : i < solidTable.length := by rw [solidTable_length]; exact hi
  have hj' : j < solidTable.length := by rw [solidTable_length]; exact hj
  rw [solidRow_eq_getElem hi', solidRow_eq_getElem hj'] at h
  exact (solidTable_nodup.getElem_inj_iff).1 h

theorem range_map_solidRow : (List.range 276).map solidRow = solidTable := by
  apply List.ext_getElem
  · simp [solidTable_length]
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact solidRow_eq_getElem h2

theorem mem_solidTable_iff (d : ℤ × ℤ × ℤ) : d ∈ solidTable ↔ ∃ i < 276, solidRow i = d := by
  rw [← range_map_solidRow]
  simp

/-! ## Cheap statements -/

theorem geom_norm_capAxis : ‖capAxis‖ = 1 := by
  simp [capAxis, e₃]

theorem geom_solid_card : solid.card = 276 := by
  unfold solid
  rw [List.toFinset_card_of_nodup (solidTable_nodup.map rowPoint_injective), List.length_map,
    solidTable_length]

theorem geom_solidPoint_injOn {s : ℝ} (hs : 0 < s) {i j : ℕ} (hi : i < 276) (hj : j < 276)
    (h : solidPoint s i = solidPoint s j) : i = j :=
  solidRow_inj hi hj (sqp_injective hs.ne' h)

theorem squeezed_solid_eq_image (s : ℝ) :
    squeezed solid e₃ s = (solidTable.map (sqp s)).toFinset := by
  unfold squeezed solid
  ext p
  simp [sqp]

theorem geom_squeezed_solid_eq (s : ℝ) :
    squeezed solid e₃ s = ((List.range 276).map (solidPoint s)).toFinset := by
  rw [squeezed_solid_eq_image, ← range_map_solidRow, List.map_map]
  rfl

theorem mem_squeezed_iff {s : ℝ} (p : E3) :
    p ∈ squeezed solid e₃ s ↔ ∃ d ∈ solidTable, sqp s d = p := by
  rw [squeezed_solid_eq_image]
  simp

theorem solidPoint_mem {s : ℝ} {i : ℕ} (hi : i < 276) : solidPoint s i ∈ squeezed solid e₃ s :=
  (mem_squeezed_iff _).2 ⟨_, solidRow_mem hi, rfl⟩

theorem geom_solid_rational : ∀ p ∈ solid, ∀ i, ∃ q : ℚ, p i = (q : ℝ) := by
  intro p hp i
  unfold solid at hp
  simp only [List.mem_toFinset, List.mem_map] at hp
  obtain ⟨d, -, rfl⟩ := hp
  rw [rowPoint_eq]
  fin_cases i
  · exact ⟨(d.1 : ℚ) / 2 ^ 168, by simp⟩
  · exact ⟨(d.2.1 : ℚ) / 2 ^ 168, by simp⟩
  · exact ⟨(d.2.2 : ℚ) / 2 ^ 312, by simp⟩

/-! ## Cells -/

/-- The entry of `expandFaces` for the template face `f` in cell `k`. -/
@[expose] def cellEntry (k : ℕ) (f : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if k = 0 ∨ k = 2 then (cellIndex k f.1, cellIndex k f.2.2, cellIndex k f.2.1)
  else (cellIndex k f.1, cellIndex k f.2.1, cellIndex k f.2.2)

theorem faceSet_cellEntry (k : ℕ) (s : ℝ) (f : ℕ × ℕ × ℕ) :
    faceSet s (cellEntry k f) = cellFaceSet k s f := by
  unfold cellEntry
  split_ifs
  · ext p; simp only [faceSet, cellFaceSet, Finset.mem_insert, Finset.mem_singleton]; tauto
  · rfl

theorem expandFaces_eq :
    expandFaces = templateFaces.map (cellEntry 0) ++ templateFaces.map (cellEntry 1) ++
      templateFaces.map (cellEntry 2) ++ templateFaces.map (cellEntry 3) := by
  unfold expandFaces cellEntry
  simp

theorem cellFaces_eq (k : ℕ) (s : ℝ) :
    cellFaces k s = ((templateFaces.map (cellEntry k)).map (faceSet s)).toFinset := by
  unfold cellFaces
  rw [List.map_map]
  congr 2
  funext f
  exact (faceSet_cellEntry k s f).symm

theorem geom_allFaces_eq_cells (s : ℝ) :
    allFaces s = cellFaces 0 s ∪ cellFaces 1 s ∪ cellFaces 2 s ∪ cellFaces 3 s := by
  unfold allFaces
  rw [solidFaces_eq_expand, expandFaces_eq, cellFaces_eq, cellFaces_eq, cellFaces_eq,
    cellFaces_eq]
  simp only [List.map_append, List.toFinset_append]

theorem mem_solidFaces_iff (F : ℕ × ℕ × ℕ) :
    F ∈ solidFaces ↔ ∃ k < 4, ∃ f ∈ templateFaces, cellEntry k f = F := by
  rw [solidFaces_eq_expand, expandFaces_eq]
  simp only [List.mem_append, List.mem_map]
  constructor
  · rintro (((⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩) | ⟨f, hf, rfl⟩) | ⟨f, hf, rfl⟩)
    · exact ⟨0, by norm_num, f, hf, rfl⟩
    · exact ⟨1, by norm_num, f, hf, rfl⟩
    · exact ⟨2, by norm_num, f, hf, rfl⟩
    · exact ⟨3, by norm_num, f, hf, rfl⟩
  · rintro ⟨k, hk, f, hf, rfl⟩
    interval_cases k
    · exact Or.inl (Or.inl (Or.inl ⟨f, hf, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨f, hf, rfl⟩))
    · exact Or.inl (Or.inr ⟨f, hf, rfl⟩)
    · exact Or.inr ⟨f, hf, rfl⟩

end FlatDurer
