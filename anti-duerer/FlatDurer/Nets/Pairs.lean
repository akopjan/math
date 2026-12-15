module

public import FlatDurer.Nets.Checks

public section

/-!
# Kernel check that every two laid-out faces are separated by a line

The test `pairOK` is strict: two faces that pass it meet only in the images of ids they share.

`recList.tails.all pairHead`, in 69 blocks of 8 tails (as `Geometry/CountsChecks.lean` does for the
corner check).  The import of `Nets/Checks` only serializes the builds, to bound memory.
-/

set_option maxRecDepth 100000

namespace FlatDurer
namespace Nets

theorem pairs_block0 : ((recList.tails.drop (0 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block1 : ((recList.tails.drop (1 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block2 : ((recList.tails.drop (2 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block3 : ((recList.tails.drop (3 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block4 : ((recList.tails.drop (4 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block5 : ((recList.tails.drop (5 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block6 : ((recList.tails.drop (6 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block7 : ((recList.tails.drop (7 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block8 : ((recList.tails.drop (8 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block9 : ((recList.tails.drop (9 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block10 : ((recList.tails.drop (10 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block11 : ((recList.tails.drop (11 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block12 : ((recList.tails.drop (12 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block13 : ((recList.tails.drop (13 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block14 : ((recList.tails.drop (14 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block15 : ((recList.tails.drop (15 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block16 : ((recList.tails.drop (16 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block17 : ((recList.tails.drop (17 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block18 : ((recList.tails.drop (18 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block19 : ((recList.tails.drop (19 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block20 : ((recList.tails.drop (20 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block21 : ((recList.tails.drop (21 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block22 : ((recList.tails.drop (22 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block23 : ((recList.tails.drop (23 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block24 : ((recList.tails.drop (24 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block25 : ((recList.tails.drop (25 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block26 : ((recList.tails.drop (26 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block27 : ((recList.tails.drop (27 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block28 : ((recList.tails.drop (28 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block29 : ((recList.tails.drop (29 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block30 : ((recList.tails.drop (30 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block31 : ((recList.tails.drop (31 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block32 : ((recList.tails.drop (32 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block33 : ((recList.tails.drop (33 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block34 : ((recList.tails.drop (34 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block35 : ((recList.tails.drop (35 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block36 : ((recList.tails.drop (36 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block37 : ((recList.tails.drop (37 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block38 : ((recList.tails.drop (38 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block39 : ((recList.tails.drop (39 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block40 : ((recList.tails.drop (40 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block41 : ((recList.tails.drop (41 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block42 : ((recList.tails.drop (42 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block43 : ((recList.tails.drop (43 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block44 : ((recList.tails.drop (44 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block45 : ((recList.tails.drop (45 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block46 : ((recList.tails.drop (46 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block47 : ((recList.tails.drop (47 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block48 : ((recList.tails.drop (48 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block49 : ((recList.tails.drop (49 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block50 : ((recList.tails.drop (50 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block51 : ((recList.tails.drop (51 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block52 : ((recList.tails.drop (52 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block53 : ((recList.tails.drop (53 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block54 : ((recList.tails.drop (54 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block55 : ((recList.tails.drop (55 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block56 : ((recList.tails.drop (56 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block57 : ((recList.tails.drop (57 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block58 : ((recList.tails.drop (58 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block59 : ((recList.tails.drop (59 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block60 : ((recList.tails.drop (60 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block61 : ((recList.tails.drop (61 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block62 : ((recList.tails.drop (62 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block63 : ((recList.tails.drop (63 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block64 : ((recList.tails.drop (64 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block65 : ((recList.tails.drop (65 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block66 : ((recList.tails.drop (66 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block67 : ((recList.tails.drop (67 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem pairs_block68 : ((recList.tails.drop (68 * 8)).take 8).all pairHead = true := by
  decide +kernel

theorem recList_tails_length : recList.tails.length ≤ 69 * 8 := by
  rw [List.length_tails, tables_length.2.2.2.2.2.2]; decide

/-- Every two face records are separated. -/
theorem pairs_ok : recList.tails.all pairHead = true := by
  apply all_of_blocks pairHead 8 69 recList.tails recList_tails_length
  intro i hi
  match i, hi with
  | 0, _ => exact pairs_block0
  | 1, _ => exact pairs_block1
  | 2, _ => exact pairs_block2
  | 3, _ => exact pairs_block3
  | 4, _ => exact pairs_block4
  | 5, _ => exact pairs_block5
  | 6, _ => exact pairs_block6
  | 7, _ => exact pairs_block7
  | 8, _ => exact pairs_block8
  | 9, _ => exact pairs_block9
  | 10, _ => exact pairs_block10
  | 11, _ => exact pairs_block11
  | 12, _ => exact pairs_block12
  | 13, _ => exact pairs_block13
  | 14, _ => exact pairs_block14
  | 15, _ => exact pairs_block15
  | 16, _ => exact pairs_block16
  | 17, _ => exact pairs_block17
  | 18, _ => exact pairs_block18
  | 19, _ => exact pairs_block19
  | 20, _ => exact pairs_block20
  | 21, _ => exact pairs_block21
  | 22, _ => exact pairs_block22
  | 23, _ => exact pairs_block23
  | 24, _ => exact pairs_block24
  | 25, _ => exact pairs_block25
  | 26, _ => exact pairs_block26
  | 27, _ => exact pairs_block27
  | 28, _ => exact pairs_block28
  | 29, _ => exact pairs_block29
  | 30, _ => exact pairs_block30
  | 31, _ => exact pairs_block31
  | 32, _ => exact pairs_block32
  | 33, _ => exact pairs_block33
  | 34, _ => exact pairs_block34
  | 35, _ => exact pairs_block35
  | 36, _ => exact pairs_block36
  | 37, _ => exact pairs_block37
  | 38, _ => exact pairs_block38
  | 39, _ => exact pairs_block39
  | 40, _ => exact pairs_block40
  | 41, _ => exact pairs_block41
  | 42, _ => exact pairs_block42
  | 43, _ => exact pairs_block43
  | 44, _ => exact pairs_block44
  | 45, _ => exact pairs_block45
  | 46, _ => exact pairs_block46
  | 47, _ => exact pairs_block47
  | 48, _ => exact pairs_block48
  | 49, _ => exact pairs_block49
  | 50, _ => exact pairs_block50
  | 51, _ => exact pairs_block51
  | 52, _ => exact pairs_block52
  | 53, _ => exact pairs_block53
  | 54, _ => exact pairs_block54
  | 55, _ => exact pairs_block55
  | 56, _ => exact pairs_block56
  | 57, _ => exact pairs_block57
  | 58, _ => exact pairs_block58
  | 59, _ => exact pairs_block59
  | 60, _ => exact pairs_block60
  | 61, _ => exact pairs_block61
  | 62, _ => exact pairs_block62
  | 63, _ => exact pairs_block63
  | 64, _ => exact pairs_block64
  | 65, _ => exact pairs_block65
  | 66, _ => exact pairs_block66
  | 67, _ => exact pairs_block67
  | 68, _ => exact pairs_block68
  | n + 69, h => omega

end Nets
end FlatDurer
