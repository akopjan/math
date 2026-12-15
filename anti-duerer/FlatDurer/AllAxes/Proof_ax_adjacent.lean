module

public import FlatDurer.AllAxes.PointInj

public section

/-!
# AllAxes: the faces of `axSolid` are connected through shared edges (`ax_adjacent`)

* inside a cell: the template faces are connected through shared template edges (a spanning tree
  checked by `decide +kernel`: every face after the first shares an edge with an earlier one), and
  distinct rows of a cell are distinct points (`PtInj.cellPoint_injOn`);
* consecutive cells of a square share the edge `centre – corner` (template faces `(0,3,2)` and
  `(0,1,8)`), cells of neighbouring squares share a lattice edge (template face `(1,2,12)` twice);
* the square grid is connected (induction on the indices);
* every apex face shares its lattice edge with a boundary cell, every polar face shares an edge
  with an apex face.
-/

namespace FlatDurer
namespace AllAxes
namespace AdjProof

open PtInj

/-! ## Template data -/

/-- The template faces `f`, `g` share two different rows. -/
@[expose] def tShare (f g : ℕ × ℕ × ℕ) : Bool :=
  [f.1, f.2.1, f.2.2].any fun u => [f.1, f.2.1, f.2.2].any fun v => (u != v) && tmemB u g && tmemB v g

/-- Template face number `n`. -/
@[expose] def tf (n : ℕ) : ℕ × ℕ × ℕ := templateFaces.getD n (0, 0, 0)

/-- A breadth-first order of the template faces (indices into `templateFaces`). -/
@[expose] def tord : List ℕ := [0, 4, 14, 5, 71, 19, 70, 6, 59, 57, 72, 20, 58, 65, 73, 7, 123, 61, 62, 63, 124, 13, 126, 68, 67, 56, 125, 3, 60, 64, 10, 69, 66, 2, 18, 1, 36, 17, 52, 21, 9, 49, 12, 122, 53, 33, 46, 11, 15, 50, 55, 51, 32, 130, 45, 54, 16, 37, 48, 121, 47, 26, 40, 8, 74, 41, 77, 25, 99, 42, 23, 82, 91, 38, 92, 86, 101, 24, 100, 44, 30, 90, 83, 127, 39, 95, 102, 87, 93, 94, 27, 78, 129, 43, 31, 75, 81, 96, 131, 76, 132, 97, 35, 107, 89, 22, 128, 84, 98, 34, 133, 106, 88, 115, 28, 85, 29, 104, 80, 136, 116, 79, 117, 108, 114, 119, 118, 110, 105, 120, 103, 134, 109, 111, 112, 135, 113]

/-- Face at position `p` of the breadth-first order. -/
@[expose] def tfo (p : ℕ) : ℕ × ℕ × ℕ := tf (tord.getD p 0)

theorem tf_parent_bool :
    (List.range 136).all (fun n => (List.range (n + 1)).any fun m => tShare (tfo m) (tfo (n + 1))) = true := by
  decide +kernel

theorem tord_all_bool :
    (List.range 137).all (fun n => (List.range 137).any fun p => tord.getD p 0 == n) = true := by
  decide +kernel

theorem tord_lt_bool : (List.range 137).all (fun p => decide (tord.getD p 0 < 137)) = true := by
  decide +kernel

theorem tord_zero : tfo 0 = tf 0 := rfl

theorem tf_len : templateFaces.length = 137 := by decide +kernel

theorem tf_vals : tf 0 = (0, 1, 8) ∧ tf 1 = (0, 3, 2) ∧ tf 8 = (1, 2, 12) := by decide +kernel

theorem tf_mem {n : ℕ} (hn : n < 137) : tf n ∈ templateFaces := by
  have h : n < templateFaces.length := by rw [tf_len]; exact hn
  unfold tf
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem exists_tf {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) : ∃ n < 137, tf n = f := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hf
  refine ⟨n, by rw [← tf_len]; exact hn, ?_⟩
  unfold tf
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]

theorem tfo_mem {p : ℕ} (hp : p < 137) : tfo p ∈ templateFaces := by
  have := List.all_eq_true.1 tord_lt_bool p (List.mem_range.2 hp)
  exact tf_mem (by simpa using this)

theorem exists_tfo {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) : ∃ p < 137, tfo p = f := by
  obtain ⟨n, hn, rfl⟩ := exists_tf hf
  have := List.all_eq_true.1 tord_all_bool n (List.mem_range.2 hn)
  rw [List.any_eq_true] at this
  obtain ⟨p, hp, e⟩ := this
  refine ⟨p, List.mem_range.1 hp, ?_⟩
  unfold tfo
  rw [beq_iff_eq.1 e]

theorem tShare_spec {f g : ℕ × ℕ × ℕ} (h : tShare f g = true) :
    ∃ u v, u ≠ v ∧ tmem u f ∧ tmem v f ∧ tmem u g ∧ tmem v g := by
  rw [tShare, List.any_eq_true] at h
  obtain ⟨u, hu, h⟩ := h
  rw [List.any_eq_true] at h
  obtain ⟨v, hv, h⟩ := h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, tmemB_iff] at h
  refine ⟨u, v, h.1.1, ?_, ?_, h.1.2, h.2⟩
  · simpa [tmem] using hu
  · simpa [tmem] using hv

theorem tf_parent {n : ℕ} (h0 : 0 < n) (hn : n < 137) : ∃ m < n, tShare (tfo m) (tfo n) = true := by
  have := List.all_eq_true.1 tf_parent_bool (n - 1) (List.mem_range.2 (by omega))
  rw [show n - 1 + 1 = n by omega, List.any_eq_true] at this
  obtain ⟨m, hm, h⟩ := this
  exact ⟨m, by rw [List.mem_range] at hm; omega, h⟩

/-! ## The relation -/

/-- Adjacency of faces of `axSolid`. -/
@[expose] def Adj (X Y : Finset E3) : Prop := X ∈ axFaces ∧ Y ∈ axFaces ∧ ShareEdge X Y

/-- Connectedness of faces. -/
@[expose] def Conn (X Y : Finset E3) : Prop := Relation.ReflTransGen Adj X Y

theorem adj_symm {X Y : Finset E3} (h : Adj X Y) : Adj Y X := by
  obtain ⟨hX, hY, p, q, hpq, h1, h2, h3, h4⟩ := h
  exact ⟨hY, hX, p, q, hpq, h3, h4, h1, h2⟩

theorem conn_symm {X Y : Finset E3} (h : Conn X Y) : Conn Y X := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (adj_symm hab) ih

theorem conn_trans {X Y Z : Finset E3} (h : Conn X Y) (h' : Conn Y Z) : Conn X Z :=
  Relation.ReflTransGen.trans h h'

theorem conn_of_adj {X Y : Finset E3} (h : Adj X Y) : Conn X Y := Relation.ReflTransGen.single h

/-- The face of cell `x` with template triple `f`. -/
noncomputable abbrev cf (x : CellIdx) (f : ℕ × ℕ × ℕ) : Finset E3 := genCellFaceSet (cellPoint x) f

theorem mem_cf {x : CellIdx} {f : ℕ × ℕ × ℕ} {u : ℕ} (hu : tmem u f) : cellPoint x u ∈ cf x f := by
  classical
  unfold cf genCellFaceSet
  rcases hu with rfl | rfl | rfl <;> simp

theorem cf_mem {x : CellIdx} (hx : x ∈ cellIdx) {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) :
    cf x f ∈ axFaces := by
  classical
  apply cellFaces_sub x hx
  unfold genCellFaces
  exact List.mem_toFinset.2 (List.mem_map.2 ⟨f, hf, rfl⟩)

/-! ## Inside a cell -/

theorem cell_conn {x : CellIdx} (hx : x ∈ cellIdx) {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) :
    Conn (cf x (tf 0)) (cf x f) := by
  obtain ⟨n, hn, rfl⟩ := exists_tfo hf
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · exact Relation.ReflTransGen.refl
    · obtain ⟨m, hm, hs⟩ := tf_parent h0 hn
      refine Relation.ReflTransGen.tail (ih m hm (by omega) (tfo_mem (by omega))) ?_
      obtain ⟨u, v, huv, hu, hv, hu', hv'⟩ := tShare_spec hs
      have hr := templateFaces_rows _ (tfo_mem hn)
      have hu71 : u < 71 := by rcases hu' with rfl | rfl | rfl <;> omega
      have hv71 : v < 71 := by rcases hv' with rfl | rfl | rfl <;> omega
      refine ⟨cf_mem hx (tfo_mem (by omega)), cf_mem hx (tfo_mem hn), cellPoint x u, cellPoint x v,
        fun h => huv (cellPoint_injOn hx hu71 hv71 h), mem_cf hu, mem_cf hv, mem_cf hu', mem_cf hv'⟩

/-! ## Inside a square -/

theorem tmem_tf0 : tmem 0 (tf 0) ∧ tmem 1 (tf 0) := by
  rw [tf_vals.1]; exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
theorem tmem_tf1 : tmem 0 (tf 1) ∧ tmem 2 (tf 1) := by
  rw [tf_vals.2.1]; exact ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩
theorem tmem_tf8 : tmem 1 (tf 8) ∧ tmem 2 (tf 8) := by
  rw [tf_vals.2.2]; exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩

theorem cell_mem {q : ℤ × ℤ} (hq : q ∈ squareIdx) {k : ℕ} (hk : k < 4) : (q, k) ∈ cellIdx :=
  mem_cellIdx.2 ⟨hq, hk⟩

theorem step_k {q : ℤ × ℤ} (hq : q ∈ squareIdx) {k : ℕ} (hk : k < 3) :
    Adj (cf (q, k) (tf 1)) (cf (q, k + 1) (tf 0)) := by
  refine ⟨cf_mem (cell_mem hq (by omega)) (tf_mem (by norm_num)),
    cf_mem (cell_mem hq (by omega)) (tf_mem (by norm_num)), cellPoint (q, k) 0, cellPoint (q, k) 2,
    ?_, mem_cf tmem_tf1.1, mem_cf tmem_tf1.2, ?_, ?_⟩
  · rw [cellPoint_zero, cellPoint_two]; exact cenPt_ne_latPt _ _ _ _
  · have e : cellPoint (q, k) 0 = cellPoint (q, k + 1) 0 := by rw [cellPoint_zero, cellPoint_zero]
    rw [e]; exact mem_cf tmem_tf0.1
  · have e : cellPoint (q, k) 2 = cellPoint (q, k + 1) 1 := by rw [cellPoint_two, cellPoint_one]
    rw [e]; exact mem_cf tmem_tf0.2

theorem square_conn {q : ℤ × ℤ} (hq : q ∈ squareIdx) {k : ℕ} (hk : k < 4) :
    Conn (cf (q, 0) (tf 0)) (cf (q, k) (tf 0)) := by
  induction k with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := cell_conn (cell_mem hq (show k < 4 by omega)) (tf_mem (show 1 < 137 by norm_num))
    exact Relation.ReflTransGen.tail (conn_trans h1 h2) (step_k hq (by omega))

/-! ## Neighbouring squares -/

theorem latPt_ne_succ2 (a b : ℤ) : latPt a b ≠ latPt a (b + 1) := by
  intro h; have := (latPt_inj h).2; omega

theorem latPt_ne_succ1 (a b : ℤ) : latPt a b ≠ latPt (a + 1) b := by
  intro h; have := (latPt_inj h).1; omega

theorem step_right {i j : ℤ} (hq : (i, j) ∈ squareIdx) (hq' : (i + 1, j) ∈ squareIdx) :
    Adj (cf ((i, j), 1) (tf 8)) (cf ((i + 1, j), 3) (tf 8)) := by
  have a1 : cellPoint ((i, j), 1) 1 = latPt (i + 1) j := by rw [cellPoint_one]; rfl
  have a2 : cellPoint ((i, j), 1) 2 = latPt (i + 1) (j + 1) := by rw [cellPoint_two]; rfl
  have b1 : cellPoint ((i + 1, j), 3) 1 = latPt (i + 1) (j + 1) := by rw [cellPoint_one]; rfl
  have b2 : cellPoint ((i + 1, j), 3) 2 = latPt (i + 1) j := by rw [cellPoint_two]; simp [sqCorner]
  refine ⟨cf_mem (cell_mem hq (by norm_num)) (tf_mem (by norm_num)),
    cf_mem (cell_mem hq' (by norm_num)) (tf_mem (by norm_num)), latPt (i + 1) j,
    latPt (i + 1) (j + 1), latPt_ne_succ2 _ _, ?_, ?_, ?_, ?_⟩
  · rw [← a1]; exact mem_cf tmem_tf8.1
  · rw [← a2]; exact mem_cf tmem_tf8.2
  · rw [← b2]; exact mem_cf tmem_tf8.2
  · rw [← b1]; exact mem_cf tmem_tf8.1

theorem step_up {i j : ℤ} (hq : (i, j) ∈ squareIdx) (hq' : (i, j + 1) ∈ squareIdx) :
    Adj (cf ((i, j), 2) (tf 8)) (cf ((i, j + 1), 0) (tf 8)) := by
  have a1 : cellPoint ((i, j), 2) 1 = latPt (i + 1) (j + 1) := by rw [cellPoint_one]; rfl
  have a2 : cellPoint ((i, j), 2) 2 = latPt i (j + 1) := by rw [cellPoint_two]; rfl
  have b1 : cellPoint ((i, j + 1), 0) 1 = latPt i (j + 1) := by rw [cellPoint_one]; rfl
  have b2 : cellPoint ((i, j + 1), 0) 2 = latPt (i + 1) (j + 1) := by rw [cellPoint_two]; rfl
  refine ⟨cf_mem (cell_mem hq (by norm_num)) (tf_mem (by norm_num)),
    cf_mem (cell_mem hq' (by norm_num)) (tf_mem (by norm_num)), latPt i (j + 1),
    latPt (i + 1) (j + 1), latPt_ne_succ1 _ _, ?_, ?_, ?_, ?_⟩
  · rw [← a2]; exact mem_cf tmem_tf8.2
  · rw [← a1]; exact mem_cf tmem_tf8.1
  · rw [← b1]; exact mem_cf tmem_tf8.1
  · rw [← b2]; exact mem_cf tmem_tf8.2

/-- Square `q` is reached from cell `k` of it, from face `f`. -/
theorem sq_to_cell {q : ℤ × ℤ} (hq : q ∈ squareIdx) {k : ℕ} (hk : k < 4) {f : ℕ × ℕ × ℕ}
    (hf : f ∈ templateFaces) : Conn (cf (q, 0) (tf 0)) (cf (q, k) f) :=
  conn_trans (square_conn hq hk) (cell_conn (cell_mem hq hk) hf)

theorem sq_right {i j : ℤ} (hq : (i, j) ∈ squareIdx) (hq' : (i + 1, j) ∈ squareIdx) :
    Conn (cf ((i, j), 0) (tf 0)) (cf ((i + 1, j), 0) (tf 0)) :=
  conn_trans (Relation.ReflTransGen.tail (sq_to_cell hq (by norm_num) (tf_mem (by norm_num)))
    (step_right hq hq')) (conn_symm (sq_to_cell hq' (by norm_num) (tf_mem (by norm_num))))

theorem sq_up {i j : ℤ} (hq : (i, j) ∈ squareIdx) (hq' : (i, j + 1) ∈ squareIdx) :
    Conn (cf ((i, j), 0) (tf 0)) (cf ((i, j + 1), 0) (tf 0)) :=
  conn_trans (Relation.ReflTransGen.tail (sq_to_cell hq (by norm_num) (tf_mem (by norm_num)))
    (step_up hq hq')) (conn_symm (sq_to_cell hq' (by norm_num) (tf_mem (by norm_num))))

/-- The base face. -/
noncomputable abbrev B0 : Finset E3 := cf ((-NN, -NN), 0) (tf 0)

theorem sq_reach {i j : ℤ} (hq : (i, j) ∈ squareIdx) : Conn B0 (cf ((i, j), 0) (tf 0)) := by
  rw [mem_squareIdx] at hq
  obtain ⟨⟨hi1, hi2⟩, hj1, hj2⟩ := hq
  dsimp only at hi1 hi2 hj1 hj2
  have col : ∀ j, -NN ≤ j → j < NN → Conn B0 (cf ((-NN, j), 0) (tf 0)) := by
    intro j hj
    refine Int.leInduction (m := -NN) (motive := fun j _ => j < NN → Conn B0 (cf ((-NN, j), 0) (tf 0)))
      ?_ ?_ j hj
    · intro _; exact Relation.ReflTransGen.refl
    · intro n hn ih hn'
      have hp := NN_pos
      refine conn_trans (ih (by omega)) (sq_up ?_ ?_)
      · rw [mem_squareIdx]; dsimp only; omega
      · rw [mem_squareIdx]; dsimp only; omega
  revert hi2
  refine Int.leInduction (m := -NN)
    (motive := fun i _ => i < NN → Conn B0 (cf ((i, j), 0) (tf 0))) ?_ ?_ i hi1
  · intro _; exact col j hj1 hj2
  · intro n hn ih hn'
    have hp := NN_pos
    refine conn_trans (ih (by omega)) (sq_right ?_ ?_)
    · rw [mem_squareIdx]; dsimp only; omega
    · rw [mem_squareIdx]; dsimp only; omega

theorem cell_reach {x : CellIdx} (hx : x ∈ cellIdx) {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) :
    Conn B0 (cf x f) := by
  obtain ⟨⟨i, j⟩, k⟩ := x
  obtain ⟨hq, hk⟩ := mem_cellIdx.1 hx
  exact conn_trans (sq_reach hq) (sq_to_cell hq hk hf)

/-! ## Apex faces -/

open Classical in
theorem apex_mem {F : Finset E3} (h : F ∈ apexFaces) : F ∈ axFaces := by
  unfold axFaces
  exact Finset.mem_union_left _ (Finset.mem_union_right _ h)

open Classical in
theorem apexE_mem {j : ℤ} (hj : -NN ≤ j ∧ j < NN) :
    ({apexE, latPt NN j, latPt NN (j + 1)} : Finset E3) ∈ axFaces := by
  apply apex_mem; unfold apexFaces
  refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
  exact Finset.mem_image.2 ⟨j, Finset.mem_Ico.2 hj, rfl⟩

open Classical in
theorem apexN_mem {i : ℤ} (hi : -NN ≤ i ∧ i < NN) :
    ({apexN, latPt i NN, latPt (i + 1) NN} : Finset E3) ∈ axFaces := by
  apply apex_mem; unfold apexFaces
  refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
  exact Finset.mem_image.2 ⟨i, Finset.mem_Ico.2 hi, rfl⟩

open Classical in
theorem apexW_mem {j : ℤ} (hj : -NN ≤ j ∧ j < NN) :
    ({apexW, latPt (-NN) j, latPt (-NN) (j + 1)} : Finset E3) ∈ axFaces := by
  apply apex_mem; unfold apexFaces
  refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
  exact Finset.mem_image.2 ⟨j, Finset.mem_Ico.2 hj, rfl⟩

open Classical in
theorem apexS_mem {i : ℤ} (hi : -NN ≤ i ∧ i < NN) :
    ({apexS, latPt i (-NN), latPt (i + 1) (-NN)} : Finset E3) ∈ axFaces := by
  apply apex_mem; unfold apexFaces
  refine Finset.mem_union_right _ ?_
  exact Finset.mem_image.2 ⟨i, Finset.mem_Ico.2 hi, rfl⟩

theorem adj_cell {x : CellIdx} (hx : x ∈ cellIdx) {T : Finset E3} (hT : T ∈ axFaces)
    (h1 : cellPoint x 1 ∈ T) (h2 : cellPoint x 2 ∈ T) (hne : cellPoint x 1 ≠ cellPoint x 2) :
    Adj (cf x (tf 8)) T :=
  ⟨cf_mem hx (tf_mem (by norm_num)), hT, cellPoint x 1, cellPoint x 2, hne, mem_cf tmem_tf8.1,
    mem_cf tmem_tf8.2, h1, h2⟩

theorem NN_sq {j : ℤ} (hj : -NN ≤ j ∧ j < NN) : (NN - 1, j) ∈ squareIdx ∧ (j, NN - 1) ∈ squareIdx ∧
    (-NN, j) ∈ squareIdx ∧ (j, -NN) ∈ squareIdx := by
  have := NN_pos
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [mem_squareIdx] <;> dsimp only <;> omega

open Classical in
theorem apexE_reach {j : ℤ} (hj : -NN ≤ j ∧ j < NN) :
    Conn B0 ({apexE, latPt NN j, latPt NN (j + 1)} : Finset E3) := by
  have hx : ((NN - 1, j), 1) ∈ cellIdx := cell_mem (NN_sq hj).1 (by norm_num)
  have e1 : cellPoint ((NN - 1, j), 1) 1 = latPt NN j := by
    rw [cellPoint_one]; show latPt (NN - 1 + 1) j = _; rw [sub_add_cancel]
  have e2 : cellPoint ((NN - 1, j), 1) 2 = latPt NN (j + 1) := by
    rw [cellPoint_two]; show latPt (NN - 1 + 1) (j + 1) = _; rw [sub_add_cancel]
  refine Relation.ReflTransGen.tail (cell_reach hx (tf_mem (by norm_num))) (adj_cell hx (apexE_mem hj)
    ?_ ?_ ?_)
  · rw [e1]; simp
  · rw [e2]; simp
  · rw [e1, e2]; exact latPt_ne_succ2 _ _

open Classical in
theorem apexN_reach {i : ℤ} (hi : -NN ≤ i ∧ i < NN) :
    Conn B0 ({apexN, latPt i NN, latPt (i + 1) NN} : Finset E3) := by
  have hx : ((i, NN - 1), 2) ∈ cellIdx := cell_mem (NN_sq hi).2.1 (by norm_num)
  have e1 : cellPoint ((i, NN - 1), 2) 1 = latPt (i + 1) NN := by
    rw [cellPoint_one]; show latPt (i + 1) (NN - 1 + 1) = _; rw [sub_add_cancel]
  have e2 : cellPoint ((i, NN - 1), 2) 2 = latPt i NN := by
    rw [cellPoint_two]; show latPt i (NN - 1 + 1) = _; rw [sub_add_cancel]
  refine Relation.ReflTransGen.tail (cell_reach hx (tf_mem (by norm_num))) (adj_cell hx (apexN_mem hi)
    ?_ ?_ ?_)
  · rw [e1]; simp
  · rw [e2]; simp
  · rw [e1, e2]; exact fun h => latPt_ne_succ1 _ _ h.symm

open Classical in
theorem apexW_reach {j : ℤ} (hj : -NN ≤ j ∧ j < NN) :
    Conn B0 ({apexW, latPt (-NN) j, latPt (-NN) (j + 1)} : Finset E3) := by
  have hx : ((-NN, j), 3) ∈ cellIdx := cell_mem (NN_sq hj).2.2.1 (by norm_num)
  have e1 : cellPoint ((-NN, j), 3) 1 = latPt (-NN) (j + 1) := by rw [cellPoint_one]; rfl
  have e2 : cellPoint ((-NN, j), 3) 2 = latPt (-NN) j := by rw [cellPoint_two]; simp [sqCorner]
  refine Relation.ReflTransGen.tail (cell_reach hx (tf_mem (by norm_num))) (adj_cell hx (apexW_mem hj)
    ?_ ?_ ?_)
  · rw [e1]; simp
  · rw [e2]; simp
  · rw [e1, e2]; exact fun h => latPt_ne_succ2 _ _ h.symm

open Classical in
theorem apexS_reach {i : ℤ} (hi : -NN ≤ i ∧ i < NN) :
    Conn B0 ({apexS, latPt i (-NN), latPt (i + 1) (-NN)} : Finset E3) := by
  have hx : ((i, -NN), 0) ∈ cellIdx := cell_mem (NN_sq hi).2.2.2 (by norm_num)
  have e1 : cellPoint ((i, -NN), 0) 1 = latPt i (-NN) := by rw [cellPoint_one]; rfl
  have e2 : cellPoint ((i, -NN), 0) 2 = latPt (i + 1) (-NN) := by rw [cellPoint_two]; rfl
  refine Relation.ReflTransGen.tail (cell_reach hx (tf_mem (by norm_num))) (adj_cell hx (apexS_mem hi)
    ?_ ?_ ?_)
  · rw [e1]; simp
  · rw [e2]; simp
  · rw [e1, e2]; exact latPt_ne_succ1 _ _

/-! ## Polar faces -/

theorem polar_mem (i : Fin 8) : polarFace i ∈ axFaces := by
  classical
  unfold axFaces
  exact Finset.mem_union_right _ (polarFaces_mem.2 ⟨i, rfl⟩)

theorem corner_ne {p : E3} (hp : IsSpecial p) {a b : ℤ} (ha : a = NN ∨ a = -NN) (hb : b = NN ∨ b = -NN) :
    p ≠ latPt a b := by
  have := NN_pos
  exact special_ne_latPt hp (by omega) (by omega) (by omega) (by omega)

theorem polar_reach (i : Fin 8) : Conn B0 (polarFace i) := by
  classical
  have hp := NN_pos
  have r1 : -NN ≤ NN - 1 ∧ NN - 1 < NN := by omega
  have r2 : -NN ≤ -NN ∧ -NN < NN := by omega
  have sE : IsSpecial apexE := Or.inr (Or.inl rfl)
  have sN : IsSpecial apexN := Or.inr (Or.inr (Or.inl rfl))
  have sW : IsSpecial apexW := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have sS : IsSpecial apexS := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  fin_cases i
  · refine Relation.ReflTransGen.tail (apexE_reach r1) ⟨apexE_mem r1, polar_mem 0, apexE, latPt NN NN,
      corner_ne sE (Or.inl rfl) (Or.inl rfl), by simp, by simp [sub_add_cancel], by simp [polarFace],
      by simp [polarFace]⟩
  · refine Relation.ReflTransGen.tail (apexN_reach r1) ⟨apexN_mem r1, polar_mem 1, apexN, latPt NN NN,
      corner_ne sN (Or.inl rfl) (Or.inl rfl), by simp, by simp [sub_add_cancel], by simp [polarFace],
      by simp [polarFace]⟩
  · refine Relation.ReflTransGen.tail (apexN_reach r2) ⟨apexN_mem r2, polar_mem 2, apexN, latPt (-NN) NN,
      corner_ne sN (Or.inr rfl) (Or.inl rfl), by simp, by simp, by simp [polarFace],
      by simp [polarFace]⟩
  · refine Relation.ReflTransGen.tail (apexW_reach r1) ⟨apexW_mem r1, polar_mem 3, apexW, latPt (-NN) NN,
      corner_ne sW (Or.inr rfl) (Or.inl rfl), by simp, by simp [sub_add_cancel], by simp [polarFace],
      by simp [polarFace]⟩
  · refine Relation.ReflTransGen.tail (apexW_reach r2) ⟨apexW_mem r2, polar_mem 4, apexW,
      latPt (-NN) (-NN), corner_ne sW (Or.inr rfl) (Or.inr rfl), by simp, by simp, by simp [polarFace],
      by simp [polarFace]⟩
  · refine Relation.ReflTransGen.tail (apexS_reach r2) ⟨apexS_mem r2, polar_mem 5, apexS,
      latPt (-NN) (-NN), corner_ne sS (Or.inr rfl) (Or.inr rfl), by simp, by simp, by simp [polarFace],
      by simp [polarFace]⟩
  · refine Relation.ReflTransGen.tail (apexS_reach r1) ⟨apexS_mem r1, polar_mem 6, apexS, latPt NN (-NN),
      corner_ne sS (Or.inl rfl) (Or.inr rfl), by simp, by simp [sub_add_cancel], by simp [polarFace],
      by simp [polarFace]⟩
  · refine Relation.ReflTransGen.tail (apexE_reach r2) ⟨apexE_mem r2, polar_mem 7, apexE, latPt NN (-NN),
      corner_ne sE (Or.inl rfl) (Or.inr rfl), by simp, by simp, by simp [polarFace],
      by simp [polarFace]⟩

/-! ## All faces -/

theorem reach {A : Finset E3} (hA : A ∈ axFaces) : Conn B0 A := by
  classical
  unfold axFaces at hA
  rw [Finset.mem_union, Finset.mem_union] at hA
  rcases hA with (hA | hA) | hA
  · unfold cellFacesAll at hA
    obtain ⟨x, hx, hA⟩ := Finset.mem_biUnion.1 hA
    unfold genCellFaces at hA
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hA)
    exact cell_reach hx hf
  · unfold apexFaces at hA
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union] at hA
    rcases hA with ((hA | hA) | hA) | hA <;> obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hA <;>
      rw [Finset.mem_Ico] at hj
    · exact apexE_reach hj
    · exact apexN_reach hj
    · exact apexW_reach hj
    · exact apexS_reach hj
  · obtain ⟨i, rfl⟩ := polarFaces_mem.1 hA
    exact polar_reach i

end AdjProof

/-- §7: the faces are connected through shared edges. -/
theorem ax_adjacent_proof : ∀ A ∈ axFaces, ∀ B ∈ axFaces,
    Relation.ReflTransGen (fun X Y => X ∈ axFaces ∧ Y ∈ axFaces ∧ ShareEdge X Y) A B := by
  intro A hA B hB
  exact AdjProof.conn_trans (AdjProof.conn_symm (AdjProof.reach hA)) (AdjProof.reach hB)

end AllAxes
end FlatDurer
