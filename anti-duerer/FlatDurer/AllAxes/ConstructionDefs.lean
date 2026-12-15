module

public import FlatDurer.AllAxes.Robust

public section

/-!
# AllAxes: the explicit polyhedron for every flattening axis (definitions and basic facts)

Parameters `h = 2⁻⁹⁰`, `N = 2⁹¹` (`N h = 2`),
`δ = h³`, gain `γ = 2⁻⁷⁰⁰⁰⁰`.

* lattice points `latPt i j = sig (h i) (h j)` on the unit sphere, `|i|, |j| ≤ N`;
* for each lattice square `(i, j)`, `-N ≤ i, j < N`, the centre point
  `cenPt i j = (1 - δ) · sig (h (i + ½)) (h (j + ½))`, slightly inside the sphere;
* four cells per square: cell `(i, j, k)` is the template placed affinely on the triangle
  (centre, corner `k`, corner `k+1`) with heights `γ` times the (unnormalized) outward normal;
* four apexes `sig (±3) 0`, `sig 0 (±3)` and the south pole.

Faces: all template faces of all cells, the apex fans over the four sides of the square, and the
eight polar faces through the south pole.
-/

namespace FlatDurer
namespace AllAxes

open Set

/-- Lattice spacing in the stereographic plane. -/
@[expose, irreducible] noncomputable def hh : ℝ := (1 / 2 : ℝ) ^ 90

/-- Half the number of lattice steps per side (`NN · hh = 2`). -/
@[expose, irreducible] def NN : ℤ := 2 ^ 91

/-- Relative pull of the centre points towards the origin. -/
@[expose, irreducible] noncomputable def dd : ℝ := hh ^ 3

/-- Height gain of the templates. -/
@[expose, irreducible] noncomputable def gg : ℝ := (1 / 2 : ℝ) ^ 70000

/-- Lattice point. -/
@[expose] noncomputable def latPt (i j : ℤ) : E3 := sig (hh * i) (hh * j)

/-- Centre point of the lattice square with lower left corner `(i, j)`. -/
@[expose] noncomputable def cenPt (i j : ℤ) : E3 :=
  (1 - dd) • sig (hh * (i + 1 / 2)) (hh * (j + 1 / 2))

/-- Corner `k` (counterclockwise, `k` mod 4) of the lattice square `(i, j)`. -/
@[expose] def sqCorner (i j : ℤ) (k : ℕ) : ℤ × ℤ :=
  match k % 4 with
  | 0 => (i, j)
  | 1 => (i + 1, j)
  | 2 => (i + 1, j + 1)
  | _ => (i, j + 1)

/-- The linear map with columns `a b c`. -/
@[expose] noncomputable def colMap (a b c : E3) : E3 →ₗ[ℝ] E3 where
  toFun y := y 0 • a + y 1 • b + y 2 • c
  map_add' x y := by
    simp only [PiLp.add_apply, add_smul]
    abel
  map_smul' r x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]

/-- A cell index: lattice square and triangle number. -/
abbrev CellIdx : Type := (ℤ × ℤ) × ℕ

/-- First leg of the coarse triangle of a cell (centre → corner `k`). -/
@[expose] noncomputable def cellA1 (x : CellIdx) : E3 :=
  latPt (sqCorner x.1.1 x.1.2 x.2).1 (sqCorner x.1.1 x.1.2 x.2).2 - cenPt x.1.1 x.1.2

/-- Second leg of the coarse triangle of a cell (centre → corner `k + 1`). -/
@[expose] noncomputable def cellA2 (x : CellIdx) : E3 :=
  latPt (sqCorner x.1.1 x.1.2 (x.2 + 1)).1 (sqCorner x.1.1 x.1.2 (x.2 + 1)).2 - cenPt x.1.1 x.1.2

/-- The linear part of the placement of the template in a cell. -/
@[expose] noncomputable def cellL (x : CellIdx) : E3 →ₗ[ℝ] E3 :=
  colMap (cellA1 x) (cellA2 x) (gg • crossE (cellA1 x) (cellA2 x))

/-- Template row `t` of cell `x`. -/
@[expose] noncomputable def cellPoint (x : CellIdx) : ℕ → E3 :=
  cellPt (cenPt x.1.1 x.1.2) (cellL x)

/-- Lattice squares. -/
@[expose, irreducible] def squareIdx : Finset (ℤ × ℤ) := Finset.Ico (-NN) NN ×ˢ Finset.Ico (-NN) NN

/-- Cells. -/
@[expose, irreducible] def cellIdx : Finset CellIdx := squareIdx ×ˢ Finset.range 4

@[expose] noncomputable def apexE : E3 := sig 3 0
@[expose] noncomputable def apexN : E3 := sig 0 3
@[expose] noncomputable def apexW : E3 := sig (-3) 0
@[expose] noncomputable def apexS : E3 := sig 0 (-3)

open Classical in
/-- The polyhedron. -/
@[expose] noncomputable def axSolid : Finset E3 :=
  ({southPole, apexE, apexN, apexW, apexS} : Finset E3) ∪
    (cellIdx ×ˢ Finset.range 71).image (fun y => cellPoint y.1 y.2)

open Classical in
/-- All template faces of all cells. -/
@[expose] noncomputable def cellFacesAll : Finset (Finset E3) :=
  cellIdx.biUnion fun x => genCellFaces (cellPoint x)

open Classical in
/-- The apex fans over the four sides. -/
@[expose] noncomputable def apexFaces : Finset (Finset E3) :=
  (Finset.Ico (-NN) NN).image (fun j => ({apexE, latPt NN j, latPt NN (j + 1)} : Finset E3)) ∪
  (Finset.Ico (-NN) NN).image (fun i => ({apexN, latPt i NN, latPt (i + 1) NN} : Finset E3)) ∪
  (Finset.Ico (-NN) NN).image (fun j => ({apexW, latPt (-NN) j, latPt (-NN) (j + 1)} : Finset E3)) ∪
  (Finset.Ico (-NN) NN).image (fun i => ({apexS, latPt i (-NN), latPt (i + 1) (-NN)} : Finset E3))

open Classical in
/-- The eight faces through the south pole (edges of the octagon `Ω₁` in the stereographic plane). -/
@[expose] noncomputable def polarFace (i : Fin 8) : Finset E3 :=
  match i with
  | 0 => {southPole, apexE, latPt NN NN}
  | 1 => {southPole, latPt NN NN, apexN}
  | 2 => {southPole, apexN, latPt (-NN) NN}
  | 3 => {southPole, latPt (-NN) NN, apexW}
  | 4 => {southPole, apexW, latPt (-NN) (-NN)}
  | 5 => {southPole, latPt (-NN) (-NN), apexS}
  | 6 => {southPole, apexS, latPt NN (-NN)}
  | 7 => {southPole, latPt NN (-NN), apexE}

/-- Normal of the polar face `i`: the plane through the south pole over the octagon line
`a · ξ = 6`; the face's half-space is `⟪polarNrm i, y⟫ ≤ 6`. -/
@[expose] noncomputable def polarNrm (i : Fin 8) : E3 :=
  match i with
  | 0 => lineNrm 2 1 6
  | 1 => lineNrm 1 2 6
  | 2 => lineNrm (-1) 2 6
  | 3 => lineNrm (-2) 1 6
  | 4 => lineNrm (-2) (-1) 6
  | 5 => lineNrm (-1) (-2) 6
  | 6 => lineNrm 1 (-2) 6
  | 7 => lineNrm 2 (-1) 6

open Classical in
@[expose] noncomputable def polarFaces : Finset (Finset E3) := Finset.univ.image polarFace

open Classical in
/-- The faces of the polyhedron. -/
@[expose] noncomputable def axFaces : Finset (Finset E3) := cellFacesAll ∪ apexFaces ∪ polarFaces


/-! ## Small explicit facts -/

theorem templateFaces_rows_bool :
    templateFaces.all (fun f => decide (f.1 < 71) && decide (f.2.1 < 71) && decide (f.2.2 < 71)) = true := by
  decide +kernel

theorem templateFaces_rows (f : ℕ × ℕ × ℕ) (hf : f ∈ templateFaces) :
    f.1 < 71 ∧ f.2.1 < 71 ∧ f.2.2 < 71 := by
  have := List.all_eq_true.1 templateFaces_rows_bool f hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem hh_NN : hh * (NN : ℝ) = 2 := by
  unfold hh NN; push_cast; norm_num

theorem latPt_corner (a b : ℤ) (ha : a = NN ∨ a = -NN) (hb : b = NN ∨ b = -NN) :
    latPt a b = sig (if a = NN then 2 else -2) (if b = NN then 2 else -2) := by
  have hpos : (0 : ℤ) < NN := by unfold NN; norm_num
  have hne : NN ≠ -NN := by omega
  unfold latPt
  congr 1
  · rcases ha with rfl | rfl
    · rw [if_pos rfl, hh_NN]
    · rw [if_neg (Ne.symm hne)]; push_cast; rw [mul_neg, hh_NN]
  · rcases hb with rfl | rfl
    · rw [if_pos rfl, hh_NN]
    · rw [if_neg (Ne.symm hne)]; push_cast; rw [mul_neg, hh_NN]

theorem sig_vals (x y : ℝ) : sig x y = !₂[2 * x / (1 + x ^ 2 + y ^ 2), 2 * y / (1 + x ^ 2 + y ^ 2),
    (1 - x ^ 2 - y ^ 2) / (1 + x ^ 2 + y ^ 2)] := rfl

theorem cellFaces_sub (x : CellIdx) (hx : x ∈ cellIdx) : genCellFaces (cellPoint x) ⊆ axFaces := by
  classical
  intro T hT
  unfold axFaces cellFacesAll
  rw [Finset.mem_union, Finset.mem_union]
  exact Or.inl (Or.inl (Finset.mem_biUnion.2 ⟨x, hx, hT⟩))

/-! ## Consequences (proved from the obligations and the generic lemmas) -/

theorem inner_vec (a b c : ℝ) (y : E3) :
    inner ℝ (!₂[a, b, c] : E3) y = a * y 0 + b * y 1 + c * y 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  ring

theorem inner_lineNrm (a₁ a₂ c : ℝ) (y : E3) :
    inner ℝ (lineNrm a₁ a₂ c) y = a₁ * y 0 + a₂ * y 1 - c * y 2 := by
  rw [lineNrm, inner_vec]; ring

/-- §4.5 (i): the polar half-spaces form a cone with apex the south pole. -/
theorem ax_cone : ∀ y : E3, (∀ i : Fin 8, inner ℝ (polarNrm i) y ≤ 6) →
    y = southPole ∨ -1 < y 2 := by
  intro y hy
  have h0 := hy 0; have h1 := hy 1; have h4 := hy 4; have h5 := hy 5
  simp only [polarNrm, inner_lineNrm] at h0 h1 h4 h5
  rcases lt_or_eq_of_le (show -1 ≤ y 2 by linarith) with h | h
  · exact Or.inr h
  · left
    have e0 : y 0 = 0 := by linarith
    have e1 : y 1 = 0 := by linarith
    ext i
    fin_cases i <;> simp [southPole, e0, e1, ← h]

theorem southPole_mem : southPole ∈ axSolid := by
  classical
  unfold axSolid
  exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)

theorem special_card : ({southPole, apexE, apexN, apexW, apexS} : Finset E3).card = 5 := by
  classical
  have hE : apexE = !₂[3 / 5, 0, -4 / 5] := by
    ext i; fin_cases i <;> simp [apexE, sig] <;> norm_num
  have hN : apexN = !₂[0, 3 / 5, -4 / 5] := by
    ext i; fin_cases i <;> simp [apexN, sig] <;> norm_num
  have hW : apexW = !₂[-3 / 5, 0, -4 / 5] := by
    ext i; fin_cases i <;> simp [apexW, sig] <;> norm_num
  have hS : apexS = !₂[0, -3 / 5, -4 / 5] := by
    ext i; fin_cases i <;> simp [apexS, sig] <;> norm_num
  have ne : ∀ a b c a' b' c' : ℝ, (a ≠ a' ∨ b ≠ b' ∨ c ≠ c') →
      (!₂[a, b, c] : E3) ≠ !₂[a', b', c'] := by
    intro a b c a' b' c' h e
    have h0 := congrArg (fun v : E3 => v 0) e
    have h1 := congrArg (fun v : E3 => v 1) e
    have h2 := congrArg (fun v : E3 => v 2) e
    simp at h0 h1 h2
    rcases h with h | h | h <;> contradiction
  have hs : southPole = !₂[0, 0, -1] := rfl
  have d1 : southPole ≠ apexE := by rw [hs, hE]; exact ne _ _ _ _ _ _ (by norm_num)
  have d2 : southPole ≠ apexN := by rw [hs, hN]; exact ne _ _ _ _ _ _ (by norm_num)
  have d3 : southPole ≠ apexW := by rw [hs, hW]; exact ne _ _ _ _ _ _ (by norm_num)
  have d4 : southPole ≠ apexS := by rw [hs, hS]; exact ne _ _ _ _ _ _ (by norm_num)
  have d5 : apexE ≠ apexN := by rw [hE, hN]; exact ne _ _ _ _ _ _ (by norm_num)
  have d6 : apexE ≠ apexW := by rw [hE, hW]; exact ne _ _ _ _ _ _ (by norm_num)
  have d7 : apexE ≠ apexS := by rw [hE, hS]; exact ne _ _ _ _ _ _ (by norm_num)
  have d8 : apexN ≠ apexW := by rw [hN, hW]; exact ne _ _ _ _ _ _ (by norm_num)
  have d9 : apexN ≠ apexS := by rw [hN, hS]; exact ne _ _ _ _ _ _ (by norm_num)
  have d10 : apexW ≠ apexS := by rw [hW, hS]; exact ne _ _ _ _ _ _ (by norm_num)
  rw [Finset.card_insert_of_notMem (by simp [d1, d2, d3, d4]),
    Finset.card_insert_of_notMem (by simp [d5, d6, d7]),
    Finset.card_insert_of_notMem (by simp [d8, d9]),
    Finset.card_insert_of_notMem (by simp [d10]), Finset.card_singleton]

theorem exists_off_face {F : Finset E3} (hF : F.card = 3) : ∃ q ∈ axSolid, q ∉ F := by
  classical
  have hsub : ({southPole, apexE, apexN, apexW, apexS} : Finset E3) ⊆ axSolid := by
    unfold axSolid; exact Finset.subset_union_left
  have : F.card < axSolid.card := by
    have := Finset.card_le_card hsub
    rw [special_card] at this
    omega
  obtain ⟨q, hq, hqF⟩ := Finset.exists_mem_notMem_of_card_lt_card this
  exact ⟨q, hq, hqF⟩

theorem polarFaces_mem {F : Finset E3} : F ∈ polarFaces ↔ ∃ i, polarFace i = F := by
  classical
  unfold polarFaces; simp

open Classical in
/-- Normals: explicit for the polar faces, chosen for the others. -/
@[expose] noncomputable def axNrm (F : Finset E3) : E3 :=
  if h : ∃ i, polarFace i = F then polarNrm (Classical.choose h)
  else if h' : IsFace axSolid F then Classical.choose h'.2.2 else 0

open Classical in
@[expose] noncomputable def axOff (F : Finset E3) : ℝ :=
  if h : ∃ i, polarFace i = F then 6
  else if h' : IsFace axSolid F then Classical.choose (Classical.choose_spec h'.2.2) else 0

theorem axFaces_split : axFaces = (cellFacesAll ∪ apexFaces) ∪ polarFaces := rfl

theorem axFaces_nonempty : axFaces.Nonempty := by
  classical
  refine ⟨polarFace 0, ?_⟩
  unfold axFaces
  exact Finset.mem_union_right _ (polarFaces_mem.2 ⟨0, rfl⟩)

end AllAxes
end FlatDurer
