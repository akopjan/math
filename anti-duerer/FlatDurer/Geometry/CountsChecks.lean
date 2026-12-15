module

public import FlatDurer.Blueprint

public section

/-!
# Kernel checks for the face and vertex counts

No listed face of the solid (and no face of the cap) has all three corners among the corners of
a later listed face; and the rows of non-positive height are exactly rows `0, …, 70`.
-/

namespace FlatDurer

/-- The first triple of the list has no later triple containing all its corners. -/
@[expose] def headOK : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | F :: l => l.all (fun G => !(tmemB F.1 G && tmemB F.2.1 G && tmemB F.2.2 G))

/-- The faces of the cap below `ABD`, as rows of the solid (planar order reversed). -/
@[expose] def capFaceList : List (ℕ × ℕ × ℕ) :=
  templateFaces.map (fun f => (cellIndex 0 f.1, cellIndex 0 f.2.2, cellIndex 0 f.2.1))

theorem solidFaces_tails_block0 :
    ((solidFaces.tails.drop (0 * 32)).take 32).all headOK = true := by decide +kernel

theorem solidFaces_tails_block1 :
    ((solidFaces.tails.drop (1 * 32)).take 32).all headOK = true := by decide +kernel

theorem solidFaces_tails_block2 :
    ((solidFaces.tails.drop (2 * 32)).take 32).all headOK = true := by decide +kernel

theorem solidFaces_tails_block3 :
    ((solidFaces.tails.drop (3 * 32)).take 32).all headOK = true := by decide +kernel

theorem solidFaces_tails_block4 :
    ((solidFaces.tails.drop (4 * 32)).take 32).all headOK = true := by decide +kernel

theorem solidFaces_tails_block5 :
    ((solidFaces.tails.drop (5 * 32)).take 32).all headOK = true := by decide +kernel

theorem solidFaces_tails_block6 :
    ((solidFaces.tails.drop (6 * 32)).take 32).all headOK = true := by decide +kernel

theorem solidFaces_tails_block7 :
    ((solidFaces.tails.drop (7 * 32)).take 32).all headOK = true := by decide +kernel

theorem solidFaces_tails_block8 :
    ((solidFaces.tails.drop (8 * 32)).take 32).all headOK = true := by decide +kernel

theorem solidFaces_tails_block9 :
    ((solidFaces.tails.drop (9 * 32)).take 32).all headOK = true := by decide +kernel

theorem solidFaces_tails_block10 :
    ((solidFaces.tails.drop (10 * 32)).take 32).all headOK = true := by decide +kernel

theorem solidFaces_tails_block11 :
    ((solidFaces.tails.drop (11 * 32)).take 32).all headOK = true := by decide +kernel

theorem solidFaces_tails_block12 :
    ((solidFaces.tails.drop (12 * 32)).take 32).all headOK = true := by decide +kernel

theorem solidFaces_tails_block13 :
    ((solidFaces.tails.drop (13 * 32)).take 32).all headOK = true := by decide +kernel

theorem solidFaces_tails_block14 :
    ((solidFaces.tails.drop (14 * 32)).take 32).all headOK = true := by decide +kernel

theorem solidFaces_tails_block15 :
    ((solidFaces.tails.drop (15 * 32)).take 32).all headOK = true := by decide +kernel

theorem solidFaces_tails_block16 :
    ((solidFaces.tails.drop (16 * 32)).take 32).all headOK = true := by decide +kernel

theorem solidFaces_tails_block17 :
    ((solidFaces.tails.drop (17 * 32)).take 32).all headOK = true := by decide +kernel

theorem solidFaces_tails_length : solidFaces.tails.length ≤ 18 * 32 := by decide +kernel

/-- The corner check for all listed faces. -/
theorem solidFaces_tails_ok : solidFaces.tails.all headOK = true := by
  apply all_of_blocks headOK 32 18 solidFaces.tails solidFaces_tails_length
  intro i hi
  match i, hi with

  | 0, _ => exact solidFaces_tails_block0

  | 1, _ => exact solidFaces_tails_block1

  | 2, _ => exact solidFaces_tails_block2

  | 3, _ => exact solidFaces_tails_block3

  | 4, _ => exact solidFaces_tails_block4

  | 5, _ => exact solidFaces_tails_block5

  | 6, _ => exact solidFaces_tails_block6

  | 7, _ => exact solidFaces_tails_block7

  | 8, _ => exact solidFaces_tails_block8

  | 9, _ => exact solidFaces_tails_block9

  | 10, _ => exact solidFaces_tails_block10

  | 11, _ => exact solidFaces_tails_block11

  | 12, _ => exact solidFaces_tails_block12

  | 13, _ => exact solidFaces_tails_block13

  | 14, _ => exact solidFaces_tails_block14

  | 15, _ => exact solidFaces_tails_block15

  | 16, _ => exact solidFaces_tails_block16

  | 17, _ => exact solidFaces_tails_block17

  | n + 18, h => exact absurd h (by omega)


/-- The corner check for the faces of the cap. -/
theorem capFaceList_tails_ok : capFaceList.tails.all headOK = true := by decide +kernel

theorem capFaceList_lt : capFaceList.all (fun F => decide (F.1 < 276) && decide (F.2.1 < 276) &&
    decide (F.2.2 < 276)) = true := by decide +kernel

theorem capFaceList_length : capFaceList.length = 137 := by decide +kernel

/-- The rows with non-positive height are exactly rows `0, …, 70`. -/
theorem rows_nonpos :
    (List.range 276).filter (fun i => decide ((solidRow i).2.2 ≤ 0)) = List.range 71 := by
  decide +kernel

end FlatDurer
