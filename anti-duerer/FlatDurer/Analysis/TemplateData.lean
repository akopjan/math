module

public import FlatDurer.Analysis.Flatten

public section

/-!
# Analysis: combinatorial and metric facts about the template

All facts are checked by evaluation in the kernel; the expensive ones are split into blocks.
-/

namespace FlatDurer
namespace Analysis

open Complex

/-- The template point of row `i` as a complex number. -/
@[expose] noncomputable def Pc (i : ℕ) : ℂ := ⟨((tP i).1 : ℝ), ((tP i).2 : ℝ)⟩

/-- `f` contains the directed edge `u → v` (in its counterclockwise order). -/
@[expose] def hasDEdge (f : ℕ × ℕ × ℕ) (u v : ℕ) : Bool :=
  (f.1 == u && f.2.1 == v) || (f.2.1 == u && f.2.2 == v) || (f.2.2 == u && f.1 == v)

/-- Neighbours of a vertex. -/
@[expose] def nbrs (z : ℕ) : List ℕ := (List.range 71).filter (fun w => tEdgeB z w)

/-- Faces at a vertex. -/
@[expose] def facesAt (z : ℕ) : List (ℕ × ℕ × ℕ) := templateFaces.filter (fun f => tmemB z f)

theorem tmem_of_hasDEdge {f : ℕ × ℕ × ℕ} {u v : ℕ} (h : hasDEdge f u v = true) :
    tmem u f ∧ tmem v f := by
  obtain ⟨a, b, c⟩ := f
  simp only [hasDEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  simp only [tmem]
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;> subst h1 h2 <;> simp

theorem succIn_of_hasDEdge {f : ℕ × ℕ × ℕ} {u v : ℕ} (h : hasDEdge f u v = true) (hf : f.1 ≠ f.2.1)
    (hf2 : f.2.1 ≠ f.2.2) (hf3 : f.1 ≠ f.2.2) : succIn u f = v := by
  obtain ⟨a, b, c⟩ := f
  simp only [hasDEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  simp only at hf hf2 hf3
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;> subst h1 h2 <;>
    simp [succIn, Ne.symm hf, Ne.symm hf2, Ne.symm hf3]

theorem tEdgeB_comm (u v : ℕ) : tEdgeB u v = tEdgeB v u := by
  rw [Bool.eq_iff_iff]
  simp only [tEdgeB, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor <;> rintro ⟨f, hf, h⟩ <;> exact ⟨f, hf, by tauto⟩

/-! ## Faces and points -/

/-- Faces are counterclockwise and not too thin: twice the area is at least `2⁻²⁸²`
(in table units `2⁵⁴`); their corners are distinct rows below 71. -/
theorem face_facts : ∀ f ∈ templateFaces,
    2 ^ 54 ≤ orient2 (templateRow f.1) (templateRow f.2.1) (templateRow f.2.2) ∧
    f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2 ∧ f.1 < 71 ∧ f.2.1 < 71 ∧ f.2.2 < 71 := by
  decide +kernel

/-- Face gradients are below 5. -/
theorem grad_small : ∀ f ∈ templateFaces, (grad f).1 ^ 2 + (grad f).2 ^ 2 < 25 := by
  decide +kernel

/-- All points lie in the unit triangle. -/
theorem row_in_triangle : ∀ i < 71, 0 ≤ (templateRow i).1 ∧ 0 ≤ (templateRow i).2.1 ∧
    (templateRow i).1 + (templateRow i).2.1 ≤ 2 ^ 168 := by
  decide +kernel

/-- Different rows have different plane positions. -/
theorem row_distinct : ∀ i < 71, ∀ j < 71, i ≠ j →
    ((templateRow i).1 ≠ (templateRow j).1 ∨ (templateRow i).2.1 ≠ (templateRow j).2.1) := by
  decide +kernel

theorem tEdgeB_lt {u v : ℕ} (h : tEdgeB u v = true) : u < 71 ∧ v < 71 ∧ u ≠ v := by
  simp only [tEdgeB, List.any_eq_true] at h
  obtain ⟨f, hf, h⟩ := h
  have := face_facts f hf
  obtain ⟨a, b, c⟩ := f
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  simp only at this
  omega

/-! ## Vertices and edges -/

/-- The checked facts about an edge `u v` with a given direction. -/
@[expose] def edgeOK (u v : ℕ) : Bool :=
  decide (leftFace u v ∈ templateFaces) && decide (leftFace v u ∈ templateFaces) &&
  hasDEdge (leftFace u v) u v && hasDEdge (leftFace v u) v u &&
  !tmemB (succIn v (leftFace u v)) (leftFace v u) &&
  !tmemB (succIn u (leftFace v u)) (leftFace u v) &&
  decide (2 ^ 104 ≤ ((templateRow u).1 - (templateRow v).1) ^ 2 +
    ((templateRow u).2.1 - (templateRow v).2.1) ^ 2)

/-- The checked facts about an interior vertex: both fans are bijections, and every edge is fine. -/
@[expose] def vertexOK (z : ℕ) : Bool :=
  ((nbrs z).map (leftFace z)).isPerm (facesAt z) &&
  ((nbrs z).map (fun w => leftFace w z)).isPerm (facesAt z) &&
  (nbrs z).all (fun w => edgeOK z w)
theorem vertexOK_0 : ∀ i < 4, vertexOK (i + 3) = true := by decide +kernel
theorem vertexOK_1 : ∀ i < 4, vertexOK (i + 7) = true := by decide +kernel
theorem vertexOK_2 : ∀ i < 4, vertexOK (i + 11) = true := by decide +kernel
theorem vertexOK_3 : ∀ i < 4, vertexOK (i + 15) = true := by decide +kernel
theorem vertexOK_4 : ∀ i < 4, vertexOK (i + 19) = true := by decide +kernel
theorem vertexOK_5 : ∀ i < 4, vertexOK (i + 23) = true := by decide +kernel
theorem vertexOK_6 : ∀ i < 4, vertexOK (i + 27) = true := by decide +kernel
theorem vertexOK_7 : ∀ i < 4, vertexOK (i + 31) = true := by decide +kernel
theorem vertexOK_8 : ∀ i < 4, vertexOK (i + 35) = true := by decide +kernel
theorem vertexOK_9 : ∀ i < 4, vertexOK (i + 39) = true := by decide +kernel
theorem vertexOK_10 : ∀ i < 4, vertexOK (i + 43) = true := by decide +kernel
theorem vertexOK_11 : ∀ i < 4, vertexOK (i + 47) = true := by decide +kernel
theorem vertexOK_12 : ∀ i < 4, vertexOK (i + 51) = true := by decide +kernel
theorem vertexOK_13 : ∀ i < 4, vertexOK (i + 55) = true := by decide +kernel
theorem vertexOK_14 : ∀ i < 4, vertexOK (i + 59) = true := by decide +kernel
theorem vertexOK_15 : ∀ i < 4, vertexOK (i + 63) = true := by decide +kernel
theorem vertexOK_16 : ∀ i < 4, vertexOK (i + 67) = true := by decide +kernel
theorem vertexOK_all : ∀ z, 3 ≤ z → z < 71 → vertexOK z = true := by
  intro z h1 h2
  have hk : (z - 3) / 4 < 17 := by omega
  have hi : (z - 3) % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hz : z = (z - 3) % 4 + (4 * ((z - 3) / 4) + 3) := by omega
  rw [hz]
  generalize (z - 3) / 4 = k at hk
  generalize (z - 3) % 4 = i at hi
  interval_cases k
  · exact vertexOK_0 i hi
  · exact vertexOK_1 i hi
  · exact vertexOK_2 i hi
  · exact vertexOK_3 i hi
  · exact vertexOK_4 i hi
  · exact vertexOK_5 i hi
  · exact vertexOK_6 i hi
  · exact vertexOK_7 i hi
  · exact vertexOK_8 i hi
  · exact vertexOK_9 i hi
  · exact vertexOK_10 i hi
  · exact vertexOK_11 i hi
  · exact vertexOK_12 i hi
  · exact vertexOK_13 i hi
  · exact vertexOK_14 i hi
  · exact vertexOK_15 i hi
  · exact vertexOK_16 i hi

/-! ## The hub -/

theorem hub_nbrs : (nbrs 3).isPerm hubSpokes = true := by decide +kernel

/-- Consecutive spokes of the hub fan: the face right of `r → s_{q+1}` is the face left of
`r → s_q`. -/
theorem hub_fan_0 : ∀ q < 8, leftFace (hubSpokes.getD ((q + 1) % 16) 0) 3 =
    leftFace 3 (hubSpokes.getD q 0) := by
  decide +kernel

theorem hub_fan_1 : ∀ q < 8, leftFace (hubSpokes.getD ((q + 9) % 16) 0) 3 =
    leftFace 3 (hubSpokes.getD (q + 8) 0) := by
  decide +kernel

theorem hub_fan : ∀ q < 16, leftFace (hubSpokes.getD ((q + 1) % 16) 0) 3 =
    leftFace 3 (hubSpokes.getD q 0) := by
  intro q hq
  by_cases h : q < 8
  · exact hub_fan_0 q h
  · have := hub_fan_1 (q - 8) (by omega)
    rwa [show q - 8 + 9 = q + 1 by omega, show q - 8 + 8 = q by omega] at this

theorem hub_faces : leftFace 3 0 = (0, 4, 3) ∧ leftFace 3 14 = (3, 14, 15) := by decide +kernel

/-! ## The dual graph is connected -/

/-- The faces in the order of a breadth-first search through interior edges. -/
@[expose] def bfsFaces : List (ℕ × ℕ × ℕ) := [(0, 1, 8), (1, 10, 8), (0, 8, 9), (1, 38, 10), (8, 10, 35), (8, 32, 9), (0, 9, 29), (1, 39, 38), (7, 10, 38), (7, 35, 10), (8, 35, 36), (8, 33, 32), (7, 9, 32), (7, 29, 9), (0, 29, 30), (1, 7, 39), (38, 39, 40), (7, 38, 40), (7, 37, 35), (35, 37, 36), (7, 8, 36), (7, 33, 8), (32, 33, 34), (7, 32, 34), (7, 31, 29), (29, 31, 30), (0, 30, 7), (1, 4, 7), (7, 40, 39), (7, 36, 37), (7, 34, 33), (7, 30, 31), (0, 7, 4), (1, 27, 4), (0, 4, 3), (1, 26, 27), (4, 27, 28), (3, 4, 5), (0, 3, 2), (1, 6, 26), (26, 28, 27), (4, 28, 26), (4, 24, 5), (1, 3, 5), (2, 3, 51), (1, 5, 6), (4, 26, 6), (4, 25, 24), (5, 24, 23), (1, 11, 3), (3, 52, 51), (2, 51, 50), (5, 23, 6), (4, 6, 23), (4, 23, 25), (23, 24, 25), (1, 12, 11), (3, 11, 17), (3, 50, 52), (50, 51, 52), (2, 50, 16), (1, 2, 12), (11, 12, 42), (11, 18, 17), (3, 17, 14), (3, 16, 50), (2, 16, 15), (2, 13, 12), (12, 41, 42), (11, 42, 43), (11, 56, 18), (17, 18, 53), (14, 17, 54), (3, 14, 15), (3, 47, 16), (15, 16, 47), (2, 15, 14), (2, 44, 13), (12, 13, 41), (41, 43, 42), (11, 43, 41), (11, 57, 56), (14, 18, 56), (14, 53, 18), (17, 53, 54), (14, 54, 55), (3, 15, 48), (3, 49, 47), (15, 47, 48), (2, 14, 19), (2, 45, 44), (11, 13, 44), (11, 41, 13), (11, 14, 57), (56, 57, 58), (14, 56, 58), (14, 55, 53), (53, 55, 54), (3, 48, 49), (47, 49, 48), (11, 19, 14), (2, 19, 60), (2, 11, 45), (44, 45, 46), (11, 44, 46), (14, 58, 57), (11, 69, 19), (19, 61, 60), (2, 60, 59), (2, 20, 11), (11, 46, 45), (11, 68, 69), (19, 69, 70), (19, 59, 61), (59, 60, 61), (2, 59, 21), (2, 21, 20), (11, 20, 22), (11, 22, 68), (68, 70, 69), (19, 70, 68), (19, 21, 59), (20, 21, 62), (20, 65, 22), (19, 68, 22), (19, 62, 21), (20, 62, 63), (20, 66, 65), (19, 22, 65), (19, 64, 62), (62, 64, 63), (19, 20, 63), (19, 66, 20), (65, 66, 67), (19, 65, 67), (19, 63, 64), (19, 67, 66)]

/-- The directed interior edges of the search: crossing `dualEdges[i]` from a face found earlier
reaches `bfsFaces[i + 1]`. -/
@[expose] def dualEdges : List (ℕ × ℕ) := [(1, 8), (8, 0), (1, 10), (10, 8), (8, 9), (9, 0), (1, 38), (38, 10), (10, 35), (35, 8), (8, 32), (32, 9), (9, 29), (29, 0), (1, 39), (39, 38), (38, 7), (7, 35), (35, 36), (36, 8), (8, 33), (33, 32), (32, 7), (7, 29), (29, 30), (30, 0), (1, 7), (7, 39), (7, 37), (7, 33), (7, 31), (7, 0), (1, 4), (4, 0), (1, 27), (27, 4), (4, 3), (3, 0), (1, 26), (26, 27), (28, 4), (4, 5), (5, 3), (3, 2), (1, 6), (6, 26), (4, 24), (24, 5), (1, 3), (3, 51), (51, 2), (5, 6), (6, 4), (4, 25), (25, 24), (1, 11), (11, 3), (3, 52), (52, 51), (50, 2), (1, 12), (12, 11), (11, 17), (17, 3), (3, 50), (16, 2), (2, 12), (12, 42), (42, 11), (11, 18), (18, 17), (17, 14), (14, 3), (3, 16), (16, 15), (15, 2), (2, 13), (13, 12), (41, 42), (43, 11), (11, 56), (56, 18), (18, 53), (53, 17), (54, 14), (15, 3), (3, 47), (47, 15), (14, 2), (2, 44), (44, 13), (13, 41), (11, 57), (57, 56), (56, 14), (14, 53), (53, 54), (48, 3), (49, 47), (14, 19), (19, 2), (2, 45), (45, 44), (44, 11), (14, 57), (11, 19), (19, 60), (60, 2), (2, 11), (11, 45), (11, 69), (69, 19), (19, 61), (61, 60), (59, 2), (2, 20), (20, 11), (11, 68), (68, 69), (70, 19), (19, 59), (21, 20), (20, 22), (22, 68), (19, 21), (62, 20), (20, 65), (65, 22), (19, 62), (62, 63), (63, 20), (20, 66), (66, 65), (65, 19), (19, 64), (19, 66)]

/-- The first face. -/
@[expose] def face0 : ℕ × ℕ × ℕ := (0, 1, 8)

theorem face0_mem : face0 ∈ templateFaces := by decide +kernel

theorem bfsFaces_facts : bfsFaces.getD 0 (0, 0, 0) = face0 ∧ bfsFaces.length = 137 ∧
    ∀ f ∈ templateFaces, f ∈ bfsFaces := by
  decide +kernel

/-- Step `i` of the search is legitimate. -/
@[expose] def bfsStepOK (i : ℕ) : Prop :=
  tIntEdgeB (dualEdges.getD i (0, 0)).1 (dualEdges.getD i (0, 0)).2 = true ∧
  leftFace (dualEdges.getD i (0, 0)).1 (dualEdges.getD i (0, 0)).2 ∈ bfsFaces.take (i + 1) ∧
  leftFace (dualEdges.getD i (0, 0)).2 (dualEdges.getD i (0, 0)).1 = bfsFaces.getD (i + 1) (0, 0, 0)

instance (i : ℕ) : Decidable (bfsStepOK i) := by unfold bfsStepOK; infer_instance
theorem bfsStepOK_0 : ∀ i < 17, bfsStepOK (i + 0) := by decide +kernel
theorem bfsStepOK_1 : ∀ i < 17, bfsStepOK (i + 17) := by decide +kernel
theorem bfsStepOK_2 : ∀ i < 17, bfsStepOK (i + 34) := by decide +kernel
theorem bfsStepOK_3 : ∀ i < 17, bfsStepOK (i + 51) := by decide +kernel
theorem bfsStepOK_4 : ∀ i < 17, bfsStepOK (i + 68) := by decide +kernel
theorem bfsStepOK_5 : ∀ i < 17, bfsStepOK (i + 85) := by decide +kernel
theorem bfsStepOK_6 : ∀ i < 17, bfsStepOK (i + 102) := by decide +kernel
theorem bfsStepOK_7 : ∀ i < 17, bfsStepOK (i + 119) := by decide +kernel
theorem bfsStepOK_all : ∀ i < 136, bfsStepOK i := by
  intro z h2
  have hk : z / 17 < 8 := by omega
  have hi : z % 17 < 17 := Nat.mod_lt _ (by norm_num)
  have hz : z = z % 17 + 17 * (z / 17) := by omega
  rw [hz]
  generalize z / 17 = k at hk
  generalize z % 17 = i at hi
  interval_cases k
  · exact bfsStepOK_0 i hi
  · exact bfsStepOK_1 i hi
  · exact bfsStepOK_2 i hi
  · exact bfsStepOK_3 i hi
  · exact bfsStepOK_4 i hi
  · exact bfsStepOK_5 i hi
  · exact bfsStepOK_6 i hi
  · exact bfsStepOK_7 i hi

end Analysis
end FlatDurer
