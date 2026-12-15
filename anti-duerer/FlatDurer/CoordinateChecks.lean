module

public import FlatDurer.Coordinates

public section

/-!
# Checks of the coordinate tables

Facts about the integer tables of `FlatDurer.Coordinates`, each established by evaluation in the
kernel (`decide +kernel`: no compiled code and no axiom beyond the standard ones is involved).

* `template_stacked` — the template is a *stacked* triangulation: starting from the triangle of
  rows 0, 1, 2, each later row lies strictly inside a current face and is joined to its corners,
  and the faces obtained are the 137 faces of `templateFaces`.
* `template_slopes` — every face of the template has slope below 5.
* `solidTable_distinct` — the 276 rows of the solid are pairwise different.
* `solidFaces_support` — each of the 548 faces of the solid is a triangle with all other 273
  vertices strictly on its inner side (149,604 sign conditions).  The check is split into blocks of
  faces so that each kernel evaluation stays small.
* `rows_used`, `cap_section` — every row is a corner of a face; the half-space `z ≤ 0` contains
  exactly the first 71 rows and the first 137 faces.
-/

namespace FlatDurer

/-- A Boolean test holds on a whole list as soon as it holds on each block of `k` consecutive
entries. -/
theorem all_of_blocks {α : Type} (p : α → Bool) (k : ℕ) :
    ∀ (n : ℕ) (l : List α), l.length ≤ n * k →
      (∀ i, i < n → ((l.drop (i * k)).take k).all p = true) → l.all p = true := by
  intro n
  induction n with
  | zero =>
    intro l hl _
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst this; rfl
  | succ n ih =>
    intro l hl h
    have h0 := h 0 (Nat.succ_pos n)
    simp only [Nat.zero_mul, List.drop_zero] at h0
    have hrest : (l.drop k).all p = true := by
      apply ih
      · simp only [List.length_drop]
        have : (n + 1) * k = n * k + k := Nat.succ_mul n k
        omega
      · intro i hi
        have := h (i + 1) (Nat.succ_lt_succ hi)
        rw [List.drop_drop]
        have e : k + i * k = (i + 1) * k := by rw [Nat.succ_mul, Nat.add_comm]
        rw [e]; exact this
    have := List.take_append_drop k l
    rw [← this, List.all_append, h0, hrest]; rfl

/-! ## The template -/

/-- Row `i` of the template. -/
@[expose] def templateRow (i : ℕ) : ℤ × ℤ × ℤ := templateTable.getD i (0, 0, 0)

/-- Twice the signed area, in table units, of the planar triangle on the rows `a b c`:
positive exactly when they are counterclockwise. -/
@[expose] def orient2 (a b c : ℤ × ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (c.2.1 - a.2.1) - (b.2.1 - a.2.1) * (c.1 - a.1)

/-- Do two triples name the same oriented triangle? -/
@[expose] def sameTriangle (f g : ℕ × ℕ × ℕ) : Bool :=
  f == g || f == (g.2.1, g.2.2, g.1) || f == (g.2.2, g.1, g.2.1)

/-- One stacking step: row `t` is placed in the face `g`, which is replaced by three faces. -/
@[expose] def stackStep (fs : List (ℕ × ℕ × ℕ)) (t : ℕ) (g : ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ) :=
  fs.filter (fun f => !sameTriangle f g) ++ [(g.1, g.2.1, t), (g.2.1, g.2.2, t), (g.2.2, g.1, t)]

/-- The faces after placing rows `t, t + 1, …` in the listed faces. -/
@[expose] def stackFrom : List (ℕ × ℕ × ℕ) → ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | fs, _, [] => fs
  | fs, t, g :: gs => stackFrom (stackStep fs t g) (t + 1) gs

/-- Every step is legitimate: the face `g` is present, and row `t` lies strictly inside it. -/
@[expose] def stackValid : List (ℕ × ℕ × ℕ) → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, _, [] => true
  | fs, t, g :: gs =>
    fs.any (fun f => sameTriangle f g) &&
    decide (0 < orient2 (templateRow g.1) (templateRow g.2.1) (templateRow t)) &&
    decide (0 < orient2 (templateRow g.2.1) (templateRow g.2.2) (templateRow t)) &&
    decide (0 < orient2 (templateRow g.2.2) (templateRow g.1) (templateRow t)) &&
    stackValid (stackStep fs t g) (t + 1) gs

/-- The template is a stacked triangulation of the triangle of rows 0, 1, 2, and `templateFaces`
lists its faces. -/
theorem template_stacked :
    stackValid [(0, 1, 2)] 3 templateBirth = true ∧
    (stackFrom [(0, 1, 2)] 3 templateBirth).length = 137 ∧
    templateFaces.length = 137 ∧
    ((stackFrom [(0, 1, 2)] 3 templateBirth).all fun f => templateFaces.any (sameTriangle f)) = true := by
  decide +kernel

/-- The template face `f` is counterclockwise in the plane and its slope is below 5: with `n`
the cross product of two edge vectors of the lifted face, in table units, `n_z > 0` and
`n_x² + n_y² < 25 · 2²⁵⁶ · n_z²`.  The factor `2²⁵⁶` accounts for the table units: heights are
scaled by `2²⁹⁶`, plane coordinates by `2¹⁶⁸`. -/
@[expose] def templateFaceSlope (f : ℕ × ℕ × ℕ) : Bool :=
  let a := templateRow f.1
  let b := templateRow f.2.1
  let c := templateRow f.2.2
  let nx := (b.2.1 - a.2.1) * (c.2.2 - a.2.2) - (b.2.2 - a.2.2) * (c.2.1 - a.2.1)
  let ny := (b.2.2 - a.2.2) * (c.1 - a.1) - (b.1 - a.1) * (c.2.2 - a.2.2)
  let nz := (b.1 - a.1) * (c.2.1 - a.2.1) - (b.2.1 - a.2.1) * (c.1 - a.1)
  decide (0 < nz) && decide (nx * nx + ny * ny < 25 * 2 ^ 256 * (nz * nz))

/-- Every face of the template has slope below 5.  Hence, after a vertical squeeze by `s`, every
face normal of the cap is within `arctan (5 · 2⁻¹⁶ · s)` of the vertical. -/
theorem template_slopes : templateFaces.all templateFaceSlope = true := by decide +kernel

/-! ## The solid -/

/-- Row `i` of the solid. -/
@[expose] def solidRow (i : ℕ) : ℤ × ℤ × ℤ := solidTable.getD i (0, 0, 0)

/-- A list without repetitions. -/
@[expose] def allDistinct {α : Type} [BEq α] : List α → Bool
  | [] => true
  | a :: l => !l.contains a && allDistinct l

/-- The 276 rows are pairwise different. -/
theorem solidTable_distinct : allDistinct solidTable = true := by decide +kernel

/-- Is the point of row `d` strictly on the inner side of the plane `n · x = off`, where
`n = (nx, ny, nz)` is an outward normal in table units? -/
@[expose] def below (nx ny nz off : ℤ) (d : ℤ × ℤ × ℤ) : Bool :=
  decide (nx * d.1 + ny * d.2.1 + nz * d.2.2 < off)

/-- The face `f` is a triangle with every other vertex of the solid strictly on its inner side.
Here `n` is the cross product of the edge vectors `b - a` and `c - a`, which points outward because
faces are stored counterclockwise as seen from outside; a degenerate triple would give `n = 0`
and fail the test. -/
@[expose] def faceSupport (f : ℕ × ℕ × ℕ) : Bool :=
  let a := solidRow f.1
  let b := solidRow f.2.1
  let c := solidRow f.2.2
  let nx := (b.2.1 - a.2.1) * (c.2.2 - a.2.2) - (b.2.2 - a.2.2) * (c.2.1 - a.2.1)
  let ny := (b.2.2 - a.2.2) * (c.1 - a.1) - (b.1 - a.1) * (c.2.2 - a.2.2)
  let nz := (b.1 - a.1) * (c.2.1 - a.2.1) - (b.2.1 - a.2.1) * (c.1 - a.1)
  let off := nx * a.1 + ny * a.2.1 + nz * a.2.2
  solidTable.all fun d => d == a || d == b || d == c || below nx ny nz off d

theorem faceSupport_block0 :
    ((solidFaces.drop (0 * 32)).take 32).all faceSupport = true := by decide +kernel

theorem faceSupport_block1 :
    ((solidFaces.drop (1 * 32)).take 32).all faceSupport = true := by decide +kernel

theorem faceSupport_block2 :
    ((solidFaces.drop (2 * 32)).take 32).all faceSupport = true := by decide +kernel

theorem faceSupport_block3 :
    ((solidFaces.drop (3 * 32)).take 32).all faceSupport = true := by decide +kernel

theorem faceSupport_block4 :
    ((solidFaces.drop (4 * 32)).take 32).all faceSupport = true := by decide +kernel

theorem faceSupport_block5 :
    ((solidFaces.drop (5 * 32)).take 32).all faceSupport = true := by decide +kernel

theorem faceSupport_block6 :
    ((solidFaces.drop (6 * 32)).take 32).all faceSupport = true := by decide +kernel

theorem faceSupport_block7 :
    ((solidFaces.drop (7 * 32)).take 32).all faceSupport = true := by decide +kernel

theorem faceSupport_block8 :
    ((solidFaces.drop (8 * 32)).take 32).all faceSupport = true := by decide +kernel

theorem faceSupport_block9 :
    ((solidFaces.drop (9 * 32)).take 32).all faceSupport = true := by decide +kernel

theorem faceSupport_block10 :
    ((solidFaces.drop (10 * 32)).take 32).all faceSupport = true := by decide +kernel

theorem faceSupport_block11 :
    ((solidFaces.drop (11 * 32)).take 32).all faceSupport = true := by decide +kernel

theorem faceSupport_block12 :
    ((solidFaces.drop (12 * 32)).take 32).all faceSupport = true := by decide +kernel

theorem faceSupport_block13 :
    ((solidFaces.drop (13 * 32)).take 32).all faceSupport = true := by decide +kernel

theorem faceSupport_block14 :
    ((solidFaces.drop (14 * 32)).take 32).all faceSupport = true := by decide +kernel

theorem faceSupport_block15 :
    ((solidFaces.drop (15 * 32)).take 32).all faceSupport = true := by decide +kernel

theorem faceSupport_block16 :
    ((solidFaces.drop (16 * 32)).take 32).all faceSupport = true := by decide +kernel

theorem faceSupport_block17 :
    ((solidFaces.drop (17 * 32)).take 32).all faceSupport = true := by decide +kernel

/-- Each of the 548 faces has all other vertices strictly on its inner side. -/
theorem solidFaces_support : solidFaces.all faceSupport = true := by
  apply all_of_blocks faceSupport 32 18 solidFaces (by decide +kernel)
  intro i hi
  match i, hi with
  | 0, _ => exact faceSupport_block0
  | 1, _ => exact faceSupport_block1
  | 2, _ => exact faceSupport_block2
  | 3, _ => exact faceSupport_block3
  | 4, _ => exact faceSupport_block4
  | 5, _ => exact faceSupport_block5
  | 6, _ => exact faceSupport_block6
  | 7, _ => exact faceSupport_block7
  | 8, _ => exact faceSupport_block8
  | 9, _ => exact faceSupport_block9
  | 10, _ => exact faceSupport_block10
  | 11, _ => exact faceSupport_block11
  | 12, _ => exact faceSupport_block12
  | 13, _ => exact faceSupport_block13
  | 14, _ => exact faceSupport_block14
  | 15, _ => exact faceSupport_block15
  | 16, _ => exact faceSupport_block16
  | 17, _ => exact faceSupport_block17
  | n + 18, h => omega

/-- Every row is a corner of some face, and faces only use existing rows. -/
theorem rows_used :
    ((List.range 276).all fun i => solidFaces.any fun f => f.1 == i || f.2.1 == i || f.2.2 == i) = true ∧
    (solidFaces.all fun f => decide (f.1 < 276) && decide (f.2.1 < 276) && decide (f.2.2 < 276)) = true := by
  decide +kernel

/-- The half-space `z ≤ 0`: rows 0–70 have `z ≤ 0` and all later rows have `z > 0`; the first 137
faces use only rows 0–70, and every later face has a corner with `z > 0`. -/
theorem cap_section :
    ((solidTable.take 71).all fun r => decide (r.2.2 ≤ 0)) = true ∧
    ((solidTable.drop 71).all fun r => decide (0 < r.2.2)) = true ∧
    ((solidFaces.take 137).all fun f =>
      decide (f.1 < 71) && decide (f.2.1 < 71) && decide (f.2.2 < 71)) = true ∧
    ((solidFaces.drop 137).all fun f =>
      decide (71 ≤ f.1) || decide (71 ≤ f.2.1) || decide (71 ≤ f.2.2)) = true := by
  decide +kernel

end FlatDurer
