module

public import FlatDurer.Nets.Compute

public section

/-!
# Kernel checks of the net at `s = 1`

Every table of `Nets/Data.lean` is checked here by evaluation in the kernel (`decide +kernel`).
Each evaluation is one block of 8 to 16 entries (64 for the cheap test `freshHead`), combined by
`all_of_blocks`: the independent kernel con-ron keeps the whole evaluation of a declaration in memory.
-/

set_option maxRecDepth 100000

namespace FlatDurer
namespace Nets

theorem rootOK_eq : rootOK = true := by decide +kernel

theorem tables_length : genList.length = nIds - 2 ∧ zList.length = nIds - 2 ∧ encList.length = nIds ∧
    imgList.length = 548 ∧ parList.length = 548 ∧ cidList.length = 548 ∧ recList.length = 548 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The face record `g` is made of the enclosures. -/
@[expose] def recOK (g : ℕ) : Bool :=
  match recList[g]? with
  | some A => decR A == recOf g
  | none => false

theorem zOK_block0 : (((List.range' 2 (nIds - 2)).drop (0 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block1 : (((List.range' 2 (nIds - 2)).drop (1 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block2 : (((List.range' 2 (nIds - 2)).drop (2 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block3 : (((List.range' 2 (nIds - 2)).drop (3 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block4 : (((List.range' 2 (nIds - 2)).drop (4 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block5 : (((List.range' 2 (nIds - 2)).drop (5 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block6 : (((List.range' 2 (nIds - 2)).drop (6 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block7 : (((List.range' 2 (nIds - 2)).drop (7 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block8 : (((List.range' 2 (nIds - 2)).drop (8 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block9 : (((List.range' 2 (nIds - 2)).drop (9 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block10 : (((List.range' 2 (nIds - 2)).drop (10 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block11 : (((List.range' 2 (nIds - 2)).drop (11 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block12 : (((List.range' 2 (nIds - 2)).drop (12 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block13 : (((List.range' 2 (nIds - 2)).drop (13 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block14 : (((List.range' 2 (nIds - 2)).drop (14 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block15 : (((List.range' 2 (nIds - 2)).drop (15 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block16 : (((List.range' 2 (nIds - 2)).drop (16 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block17 : (((List.range' 2 (nIds - 2)).drop (17 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block18 : (((List.range' 2 (nIds - 2)).drop (18 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block19 : (((List.range' 2 (nIds - 2)).drop (19 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block20 : (((List.range' 2 (nIds - 2)).drop (20 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block21 : (((List.range' 2 (nIds - 2)).drop (21 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block22 : (((List.range' 2 (nIds - 2)).drop (22 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block23 : (((List.range' 2 (nIds - 2)).drop (23 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block24 : (((List.range' 2 (nIds - 2)).drop (24 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block25 : (((List.range' 2 (nIds - 2)).drop (25 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block26 : (((List.range' 2 (nIds - 2)).drop (26 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block27 : (((List.range' 2 (nIds - 2)).drop (27 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block28 : (((List.range' 2 (nIds - 2)).drop (28 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block29 : (((List.range' 2 (nIds - 2)).drop (29 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block30 : (((List.range' 2 (nIds - 2)).drop (30 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block31 : (((List.range' 2 (nIds - 2)).drop (31 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block32 : (((List.range' 2 (nIds - 2)).drop (32 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block33 : (((List.range' 2 (nIds - 2)).drop (33 * 16)).take 16).all zOK = true := by
  decide +kernel

theorem zOK_block34 : (((List.range' 2 (nIds - 2)).drop (34 * 16)).take 16).all zOK = true := by
  decide +kernel

/-- The numbers `x`, `y` of every step. -/
theorem zOK_all : (List.range' 2 (nIds - 2)).all zOK = true := by
  apply all_of_blocks zOK 16 35 (List.range' 2 (nIds - 2)) (by simp [nIds])
  intro i hi
  match i, hi with
  | 0, _ => exact zOK_block0
  | 1, _ => exact zOK_block1
  | 2, _ => exact zOK_block2
  | 3, _ => exact zOK_block3
  | 4, _ => exact zOK_block4
  | 5, _ => exact zOK_block5
  | 6, _ => exact zOK_block6
  | 7, _ => exact zOK_block7
  | 8, _ => exact zOK_block8
  | 9, _ => exact zOK_block9
  | 10, _ => exact zOK_block10
  | 11, _ => exact zOK_block11
  | 12, _ => exact zOK_block12
  | 13, _ => exact zOK_block13
  | 14, _ => exact zOK_block14
  | 15, _ => exact zOK_block15
  | 16, _ => exact zOK_block16
  | 17, _ => exact zOK_block17
  | 18, _ => exact zOK_block18
  | 19, _ => exact zOK_block19
  | 20, _ => exact zOK_block20
  | 21, _ => exact zOK_block21
  | 22, _ => exact zOK_block22
  | 23, _ => exact zOK_block23
  | 24, _ => exact zOK_block24
  | 25, _ => exact zOK_block25
  | 26, _ => exact zOK_block26
  | 27, _ => exact zOK_block27
  | 28, _ => exact zOK_block28
  | 29, _ => exact zOK_block29
  | 30, _ => exact zOK_block30
  | 31, _ => exact zOK_block31
  | 32, _ => exact zOK_block32
  | 33, _ => exact zOK_block33
  | 34, _ => exact zOK_block34
  | n + 35, h => omega

theorem encOK_block0 : (((List.range' 2 (nIds - 2)).drop (0 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block1 : (((List.range' 2 (nIds - 2)).drop (1 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block2 : (((List.range' 2 (nIds - 2)).drop (2 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block3 : (((List.range' 2 (nIds - 2)).drop (3 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block4 : (((List.range' 2 (nIds - 2)).drop (4 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block5 : (((List.range' 2 (nIds - 2)).drop (5 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block6 : (((List.range' 2 (nIds - 2)).drop (6 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block7 : (((List.range' 2 (nIds - 2)).drop (7 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block8 : (((List.range' 2 (nIds - 2)).drop (8 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block9 : (((List.range' 2 (nIds - 2)).drop (9 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block10 : (((List.range' 2 (nIds - 2)).drop (10 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block11 : (((List.range' 2 (nIds - 2)).drop (11 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block12 : (((List.range' 2 (nIds - 2)).drop (12 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block13 : (((List.range' 2 (nIds - 2)).drop (13 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block14 : (((List.range' 2 (nIds - 2)).drop (14 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block15 : (((List.range' 2 (nIds - 2)).drop (15 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block16 : (((List.range' 2 (nIds - 2)).drop (16 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block17 : (((List.range' 2 (nIds - 2)).drop (17 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block18 : (((List.range' 2 (nIds - 2)).drop (18 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block19 : (((List.range' 2 (nIds - 2)).drop (19 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block20 : (((List.range' 2 (nIds - 2)).drop (20 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block21 : (((List.range' 2 (nIds - 2)).drop (21 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block22 : (((List.range' 2 (nIds - 2)).drop (22 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block23 : (((List.range' 2 (nIds - 2)).drop (23 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block24 : (((List.range' 2 (nIds - 2)).drop (24 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block25 : (((List.range' 2 (nIds - 2)).drop (25 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block26 : (((List.range' 2 (nIds - 2)).drop (26 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block27 : (((List.range' 2 (nIds - 2)).drop (27 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block28 : (((List.range' 2 (nIds - 2)).drop (28 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block29 : (((List.range' 2 (nIds - 2)).drop (29 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block30 : (((List.range' 2 (nIds - 2)).drop (30 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block31 : (((List.range' 2 (nIds - 2)).drop (31 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block32 : (((List.range' 2 (nIds - 2)).drop (32 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block33 : (((List.range' 2 (nIds - 2)).drop (33 * 16)).take 16).all encOK = true := by
  decide +kernel

theorem encOK_block34 : (((List.range' 2 (nIds - 2)).drop (34 * 16)).take 16).all encOK = true := by
  decide +kernel

/-- The enclosures of every image id. -/
theorem encOK_all : (List.range' 2 (nIds - 2)).all encOK = true := by
  apply all_of_blocks encOK 16 35 (List.range' 2 (nIds - 2)) (by simp [nIds])
  intro i hi
  match i, hi with
  | 0, _ => exact encOK_block0
  | 1, _ => exact encOK_block1
  | 2, _ => exact encOK_block2
  | 3, _ => exact encOK_block3
  | 4, _ => exact encOK_block4
  | 5, _ => exact encOK_block5
  | 6, _ => exact encOK_block6
  | 7, _ => exact encOK_block7
  | 8, _ => exact encOK_block8
  | 9, _ => exact encOK_block9
  | 10, _ => exact encOK_block10
  | 11, _ => exact encOK_block11
  | 12, _ => exact encOK_block12
  | 13, _ => exact encOK_block13
  | 14, _ => exact encOK_block14
  | 15, _ => exact encOK_block15
  | 16, _ => exact encOK_block16
  | 17, _ => exact encOK_block17
  | 18, _ => exact encOK_block18
  | 19, _ => exact encOK_block19
  | 20, _ => exact encOK_block20
  | 21, _ => exact encOK_block21
  | 22, _ => exact encOK_block22
  | 23, _ => exact encOK_block23
  | 24, _ => exact encOK_block24
  | 25, _ => exact encOK_block25
  | 26, _ => exact encOK_block26
  | 27, _ => exact encOK_block27
  | 28, _ => exact encOK_block28
  | 29, _ => exact encOK_block29
  | 30, _ => exact encOK_block30
  | 31, _ => exact encOK_block31
  | 32, _ => exact encOK_block32
  | 33, _ => exact encOK_block33
  | 34, _ => exact encOK_block34
  | n + 35, h => omega

theorem rowsOK_block0 : (((List.range 548).drop (0 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block1 : (((List.range 548).drop (1 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block2 : (((List.range 548).drop (2 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block3 : (((List.range 548).drop (3 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block4 : (((List.range 548).drop (4 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block5 : (((List.range 548).drop (5 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block6 : (((List.range 548).drop (6 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block7 : (((List.range 548).drop (7 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block8 : (((List.range 548).drop (8 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block9 : (((List.range 548).drop (9 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block10 : (((List.range 548).drop (10 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block11 : (((List.range 548).drop (11 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block12 : (((List.range 548).drop (12 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block13 : (((List.range 548).drop (13 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block14 : (((List.range 548).drop (14 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block15 : (((List.range 548).drop (15 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block16 : (((List.range 548).drop (16 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block17 : (((List.range 548).drop (17 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block18 : (((List.range 548).drop (18 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block19 : (((List.range 548).drop (19 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block20 : (((List.range 548).drop (20 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block21 : (((List.range 548).drop (21 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block22 : (((List.range 548).drop (22 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block23 : (((List.range 548).drop (23 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block24 : (((List.range 548).drop (24 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block25 : (((List.range 548).drop (25 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block26 : (((List.range 548).drop (26 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block27 : (((List.range 548).drop (27 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block28 : (((List.range 548).drop (28 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block29 : (((List.range 548).drop (29 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block30 : (((List.range 548).drop (30 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block31 : (((List.range 548).drop (31 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block32 : (((List.range 548).drop (32 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block33 : (((List.range 548).drop (33 * 16)).take 16).all rowsOK = true := by
  decide +kernel

theorem rowsOK_block34 : (((List.range 548).drop (34 * 16)).take 16).all rowsOK = true := by
  decide +kernel

/-- The rows of every face are different. -/
theorem rowsOK_all : (List.range 548).all rowsOK = true := by
  apply all_of_blocks rowsOK 16 35 (List.range 548) (by simp)
  intro i hi
  match i, hi with
  | 0, _ => exact rowsOK_block0
  | 1, _ => exact rowsOK_block1
  | 2, _ => exact rowsOK_block2
  | 3, _ => exact rowsOK_block3
  | 4, _ => exact rowsOK_block4
  | 5, _ => exact rowsOK_block5
  | 6, _ => exact rowsOK_block6
  | 7, _ => exact rowsOK_block7
  | 8, _ => exact rowsOK_block8
  | 9, _ => exact rowsOK_block9
  | 10, _ => exact rowsOK_block10
  | 11, _ => exact rowsOK_block11
  | 12, _ => exact rowsOK_block12
  | 13, _ => exact rowsOK_block13
  | 14, _ => exact rowsOK_block14
  | 15, _ => exact rowsOK_block15
  | 16, _ => exact rowsOK_block16
  | 17, _ => exact rowsOK_block17
  | 18, _ => exact rowsOK_block18
  | 19, _ => exact rowsOK_block19
  | 20, _ => exact rowsOK_block20
  | 21, _ => exact rowsOK_block21
  | 22, _ => exact rowsOK_block22
  | 23, _ => exact rowsOK_block23
  | 24, _ => exact rowsOK_block24
  | 25, _ => exact rowsOK_block25
  | 26, _ => exact rowsOK_block26
  | 27, _ => exact rowsOK_block27
  | 28, _ => exact rowsOK_block28
  | 29, _ => exact rowsOK_block29
  | 30, _ => exact rowsOK_block30
  | 31, _ => exact rowsOK_block31
  | 32, _ => exact rowsOK_block32
  | 33, _ => exact rowsOK_block33
  | 34, _ => exact rowsOK_block34
  | n + 35, h => omega

theorem recOK_block0 : (((List.range 548).drop (0 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block1 : (((List.range 548).drop (1 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block2 : (((List.range 548).drop (2 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block3 : (((List.range 548).drop (3 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block4 : (((List.range 548).drop (4 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block5 : (((List.range 548).drop (5 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block6 : (((List.range 548).drop (6 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block7 : (((List.range 548).drop (7 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block8 : (((List.range 548).drop (8 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block9 : (((List.range 548).drop (9 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block10 : (((List.range 548).drop (10 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block11 : (((List.range 548).drop (11 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block12 : (((List.range 548).drop (12 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block13 : (((List.range 548).drop (13 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block14 : (((List.range 548).drop (14 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block15 : (((List.range 548).drop (15 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block16 : (((List.range 548).drop (16 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block17 : (((List.range 548).drop (17 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block18 : (((List.range 548).drop (18 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block19 : (((List.range 548).drop (19 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block20 : (((List.range 548).drop (20 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block21 : (((List.range 548).drop (21 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block22 : (((List.range 548).drop (22 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block23 : (((List.range 548).drop (23 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block24 : (((List.range 548).drop (24 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block25 : (((List.range 548).drop (25 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block26 : (((List.range 548).drop (26 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block27 : (((List.range 548).drop (27 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block28 : (((List.range 548).drop (28 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block29 : (((List.range 548).drop (29 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block30 : (((List.range 548).drop (30 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block31 : (((List.range 548).drop (31 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block32 : (((List.range 548).drop (32 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block33 : (((List.range 548).drop (33 * 16)).take 16).all recOK = true := by
  decide +kernel

theorem recOK_block34 : (((List.range 548).drop (34 * 16)).take 16).all recOK = true := by
  decide +kernel

/-- The face records are made of the enclosures. -/
theorem recOK_all : (List.range 548).all recOK = true := by
  apply all_of_blocks recOK 16 35 (List.range 548) (by simp)
  intro i hi
  match i, hi with
  | 0, _ => exact recOK_block0
  | 1, _ => exact recOK_block1
  | 2, _ => exact recOK_block2
  | 3, _ => exact recOK_block3
  | 4, _ => exact recOK_block4
  | 5, _ => exact recOK_block5
  | 6, _ => exact recOK_block6
  | 7, _ => exact recOK_block7
  | 8, _ => exact recOK_block8
  | 9, _ => exact recOK_block9
  | 10, _ => exact recOK_block10
  | 11, _ => exact recOK_block11
  | 12, _ => exact recOK_block12
  | 13, _ => exact recOK_block13
  | 14, _ => exact recOK_block14
  | 15, _ => exact recOK_block15
  | 16, _ => exact recOK_block16
  | 17, _ => exact recOK_block17
  | 18, _ => exact recOK_block18
  | 19, _ => exact recOK_block19
  | 20, _ => exact recOK_block20
  | 21, _ => exact recOK_block21
  | 22, _ => exact recOK_block22
  | 23, _ => exact recOK_block23
  | 24, _ => exact recOK_block24
  | 25, _ => exact recOK_block25
  | 26, _ => exact recOK_block26
  | 27, _ => exact recOK_block27
  | 28, _ => exact recOK_block28
  | 29, _ => exact recOK_block29
  | 30, _ => exact recOK_block30
  | 31, _ => exact recOK_block31
  | 32, _ => exact recOK_block32
  | 33, _ => exact recOK_block33
  | 34, _ => exact recOK_block34
  | n + 35, h => omega

theorem faceOK_block0 : (((List.range' 1 547).drop (0 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block1 : (((List.range' 1 547).drop (1 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block2 : (((List.range' 1 547).drop (2 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block3 : (((List.range' 1 547).drop (3 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block4 : (((List.range' 1 547).drop (4 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block5 : (((List.range' 1 547).drop (5 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block6 : (((List.range' 1 547).drop (6 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block7 : (((List.range' 1 547).drop (7 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block8 : (((List.range' 1 547).drop (8 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block9 : (((List.range' 1 547).drop (9 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block10 : (((List.range' 1 547).drop (10 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block11 : (((List.range' 1 547).drop (11 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block12 : (((List.range' 1 547).drop (12 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block13 : (((List.range' 1 547).drop (13 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block14 : (((List.range' 1 547).drop (14 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block15 : (((List.range' 1 547).drop (15 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block16 : (((List.range' 1 547).drop (16 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block17 : (((List.range' 1 547).drop (17 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block18 : (((List.range' 1 547).drop (18 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block19 : (((List.range' 1 547).drop (19 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block20 : (((List.range' 1 547).drop (20 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block21 : (((List.range' 1 547).drop (21 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block22 : (((List.range' 1 547).drop (22 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block23 : (((List.range' 1 547).drop (23 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block24 : (((List.range' 1 547).drop (24 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block25 : (((List.range' 1 547).drop (25 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block26 : (((List.range' 1 547).drop (26 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block27 : (((List.range' 1 547).drop (27 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block28 : (((List.range' 1 547).drop (28 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block29 : (((List.range' 1 547).drop (29 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block30 : (((List.range' 1 547).drop (30 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block31 : (((List.range' 1 547).drop (31 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block32 : (((List.range' 1 547).drop (32 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block33 : (((List.range' 1 547).drop (33 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block34 : (((List.range' 1 547).drop (34 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block35 : (((List.range' 1 547).drop (35 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block36 : (((List.range' 1 547).drop (36 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block37 : (((List.range' 1 547).drop (37 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block38 : (((List.range' 1 547).drop (38 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block39 : (((List.range' 1 547).drop (39 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block40 : (((List.range' 1 547).drop (40 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block41 : (((List.range' 1 547).drop (41 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block42 : (((List.range' 1 547).drop (42 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block43 : (((List.range' 1 547).drop (43 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block44 : (((List.range' 1 547).drop (44 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block45 : (((List.range' 1 547).drop (45 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block46 : (((List.range' 1 547).drop (46 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block47 : (((List.range' 1 547).drop (47 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block48 : (((List.range' 1 547).drop (48 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block49 : (((List.range' 1 547).drop (49 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block50 : (((List.range' 1 547).drop (50 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block51 : (((List.range' 1 547).drop (51 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block52 : (((List.range' 1 547).drop (52 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block53 : (((List.range' 1 547).drop (53 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block54 : (((List.range' 1 547).drop (54 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block55 : (((List.range' 1 547).drop (55 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block56 : (((List.range' 1 547).drop (56 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block57 : (((List.range' 1 547).drop (57 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block58 : (((List.range' 1 547).drop (58 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block59 : (((List.range' 1 547).drop (59 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block60 : (((List.range' 1 547).drop (60 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block61 : (((List.range' 1 547).drop (61 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block62 : (((List.range' 1 547).drop (62 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block63 : (((List.range' 1 547).drop (63 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block64 : (((List.range' 1 547).drop (64 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block65 : (((List.range' 1 547).drop (65 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block66 : (((List.range' 1 547).drop (66 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block67 : (((List.range' 1 547).drop (67 * 8)).take 8).all faceOK = true := by
  decide +kernel

theorem faceOK_block68 : (((List.range' 1 547).drop (68 * 8)).take 8).all faceOK = true := by
  decide +kernel

/-- The layout tree: every face other than face 0. -/
theorem faceOK_all : (List.range' 1 547).all faceOK = true := by
  apply all_of_blocks faceOK 8 69 (List.range' 1 547) (by simp)
  intro i hi
  match i, hi with
  | 0, _ => exact faceOK_block0
  | 1, _ => exact faceOK_block1
  | 2, _ => exact faceOK_block2
  | 3, _ => exact faceOK_block3
  | 4, _ => exact faceOK_block4
  | 5, _ => exact faceOK_block5
  | 6, _ => exact faceOK_block6
  | 7, _ => exact faceOK_block7
  | 8, _ => exact faceOK_block8
  | 9, _ => exact faceOK_block9
  | 10, _ => exact faceOK_block10
  | 11, _ => exact faceOK_block11
  | 12, _ => exact faceOK_block12
  | 13, _ => exact faceOK_block13
  | 14, _ => exact faceOK_block14
  | 15, _ => exact faceOK_block15
  | 16, _ => exact faceOK_block16
  | 17, _ => exact faceOK_block17
  | 18, _ => exact faceOK_block18
  | 19, _ => exact faceOK_block19
  | 20, _ => exact faceOK_block20
  | 21, _ => exact faceOK_block21
  | 22, _ => exact faceOK_block22
  | 23, _ => exact faceOK_block23
  | 24, _ => exact faceOK_block24
  | 25, _ => exact faceOK_block25
  | 26, _ => exact faceOK_block26
  | 27, _ => exact faceOK_block27
  | 28, _ => exact faceOK_block28
  | 29, _ => exact faceOK_block29
  | 30, _ => exact faceOK_block30
  | 31, _ => exact faceOK_block31
  | 32, _ => exact faceOK_block32
  | 33, _ => exact faceOK_block33
  | 34, _ => exact faceOK_block34
  | 35, _ => exact faceOK_block35
  | 36, _ => exact faceOK_block36
  | 37, _ => exact faceOK_block37
  | 38, _ => exact faceOK_block38
  | 39, _ => exact faceOK_block39
  | 40, _ => exact faceOK_block40
  | 41, _ => exact faceOK_block41
  | 42, _ => exact faceOK_block42
  | 43, _ => exact faceOK_block43
  | 44, _ => exact faceOK_block44
  | 45, _ => exact faceOK_block45
  | 46, _ => exact faceOK_block46
  | 47, _ => exact faceOK_block47
  | 48, _ => exact faceOK_block48
  | 49, _ => exact faceOK_block49
  | 50, _ => exact faceOK_block50
  | 51, _ => exact faceOK_block51
  | 52, _ => exact faceOK_block52
  | 53, _ => exact faceOK_block53
  | 54, _ => exact faceOK_block54
  | 55, _ => exact faceOK_block55
  | 56, _ => exact faceOK_block56
  | 57, _ => exact faceOK_block57
  | 58, _ => exact faceOK_block58
  | 59, _ => exact faceOK_block59
  | 60, _ => exact faceOK_block60
  | 61, _ => exact faceOK_block61
  | 62, _ => exact faceOK_block62
  | 63, _ => exact faceOK_block63
  | 64, _ => exact faceOK_block64
  | 65, _ => exact faceOK_block65
  | 66, _ => exact faceOK_block66
  | 67, _ => exact faceOK_block67
  | 68, _ => exact faceOK_block68
  | n + 69, h => omega

theorem faceOK_of {g : ℕ} (h1 : 1 ≤ g) (h2 : g < 548) : faceOK g = true :=
  List.all_eq_true.1 faceOK_all g (List.mem_range'_1.2 ⟨h1, by omega⟩)

theorem cidFresh_block0 : ((cidList.tails.drop (0 * 64)).take 64).all freshHead = true := by
  decide +kernel

theorem cidFresh_block1 : ((cidList.tails.drop (1 * 64)).take 64).all freshHead = true := by
  decide +kernel

theorem cidFresh_block2 : ((cidList.tails.drop (2 * 64)).take 64).all freshHead = true := by
  decide +kernel

theorem cidFresh_block3 : ((cidList.tails.drop (3 * 64)).take 64).all freshHead = true := by
  decide +kernel

theorem cidFresh_block4 : ((cidList.tails.drop (4 * 64)).take 64).all freshHead = true := by
  decide +kernel

theorem cidFresh_block5 : ((cidList.tails.drop (5 * 64)).take 64).all freshHead = true := by
  decide +kernel

theorem cidFresh_block6 : ((cidList.tails.drop (6 * 64)).take 64).all freshHead = true := by
  decide +kernel

theorem cidFresh_block7 : ((cidList.tails.drop (7 * 64)).take 64).all freshHead = true := by
  decide +kernel

theorem cidFresh_block8 : ((cidList.tails.drop (8 * 64)).take 64).all freshHead = true := by
  decide +kernel

/-- No two faces create the same image id. -/
theorem cidFresh_all : cidList.tails.all freshHead = true := by
  apply all_of_blocks freshHead 64 9 cidList.tails (by rw [List.length_tails, tables_length.2.2.2.2.2.1]; decide)
  intro i hi
  match i, hi with
  | 0, _ => exact cidFresh_block0
  | 1, _ => exact cidFresh_block1
  | 2, _ => exact cidFresh_block2
  | 3, _ => exact cidFresh_block3
  | 4, _ => exact cidFresh_block4
  | 5, _ => exact cidFresh_block5
  | 6, _ => exact cidFresh_block6
  | 7, _ => exact cidFresh_block7
  | 8, _ => exact cidFresh_block8
  | n + 9, h => omega

end Nets
end FlatDurer
