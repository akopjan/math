module

public import FlatDurer.Nets.Data
public import FlatDurer.CoordinateChecks

public section

/-!
# The computations behind the net at `s = 1`

Everything here is computable and is evaluated by the kernel in `Nets/Checks.lean`:

* exact integer coordinates of the rows, scaled by `2 ^ 312`;
* the enclosure step `encStep` (fixed point with `netPrec` bits), the enclosure of a determinant
  `det2UB`, and the test `pairOK` that two laid-out faces are separated by a line, strictly except
  for corners with a common image id;
* the table checks: the layout tree (`faceOK`), the numbers `x` and `y` of each step (`zOK`), the
  enclosures (`encOK`), the face records (`recOK`), all pairs of faces (`pairHead`), and that no
  two faces create the same image id (`freshHead`).
-/

namespace FlatDurer
namespace Nets

/-! ## Table access -/

/-- A stored signed value. -/
@[expose] def dec (n : ℕ) : ℤ := (n : ℤ) - offE

/-- The entry of `genList` for the image id `i ≥ 2`, as `(s1, s2, v, u, w)`. -/
@[expose] def genAt (i : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let e := genList.getD (i - 2) ⟨0, 0, 0, 0, 0⟩
  (e.s1, e.s2, e.v, e.u, e.w)

/-- The entry of `zList` for the image id `i ≥ 2`, as `(zx, zy)`. -/
@[expose] def zAt (i : ℕ) : ℤ × ℕ :=
  let e := zList.getD (i - 2) ⟨0, 0⟩
  (dec e.zx, e.zy)

/-- The enclosure of the image id `i`, as `(cx, cy, r)`. -/
@[expose] def encAt (i : ℕ) : ℤ × ℤ × ℕ :=
  let e := encList.getD i ⟨0, 0, 0⟩
  (dec e.x, dec e.y, e.r)

/-- The image ids of the corners of face `g`. -/
@[expose] def imgAt (g : ℕ) : ℕ × ℕ × ℕ := imgList.getD g (0, 0, 0)

/-- The rows of face `g`. -/
@[expose] def faceAt (g : ℕ) : ℕ × ℕ × ℕ := solidFaces.getD g (0, 0, 0)

/-- The parent of face `g`. -/
@[expose] def parAt (g : ℕ) : ℕ := parList.getD g 0

/-- The image id created by face `g`. -/
@[expose] def cidAt (g : ℕ) : ℕ := cidList.getD g 0

/-- A corner of a laid-out face: image id and enclosure `(id, cx, cy, r)`. -/
abbrev ICorner : Type := ℕ × ℤ × ℤ × ℕ

/-- A laid-out face: three corners and the box `(hiX, loX, hiY, loY)` of their enclosures. -/
abbrev IRec : Type := (ICorner × ICorner × ICorner) × (ℤ × ℤ × ℤ × ℤ)

/-- A stored corner. -/
@[expose] def decC (c : NCor) : ICorner := (c.i, dec c.x, dec c.y, c.r)

/-- A stored record. -/
@[expose] def decR (A : NRec) : IRec := ((decC A.a, decC A.b, decC A.c), (dec A.hx, dec A.lx, dec A.hy, dec A.ly))

/-- The image id of the row `r` in face `g` (meaningful when `r` is a corner of `g`). -/
@[expose] def imgOf (g r : ℕ) : ℕ :=
  if r = (faceAt g).1 then (imgAt g).1 else if r = (faceAt g).2.1 then (imgAt g).2.1 else (imgAt g).2.2

/-! ## Exact coordinates -/

/-- Row `i` of the solid, scaled by `2 ^ 312`: the point is this triple divided by `2 ^ 312`. -/
@[expose] def scI (i : ℕ) : ℤ × ℤ × ℤ :=
  ((solidRow i).1 * 2 ^ 144, (solidRow i).2.1 * 2 ^ 144, (solidRow i).2.2)

@[expose] def subI (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

@[expose] def dotI (a b : ℤ × ℤ × ℤ) : ℤ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- `‖u - v‖²`, scaled by `2 ^ 624`. -/
@[expose] def nnI (v u : ℕ) : ℤ := dotI (subI (scI u) (scI v)) (subI (scI u) (scI v))

/-- `⟪w - v, u - v⟫`, scaled by `2 ^ 624`. -/
@[expose] def ddI (v u w : ℕ) : ℤ := dotI (subI (scI w) (scI v)) (subI (scI u) (scI v))

/-- `‖u - v‖² ‖w - v‖² - ⟪w - v, u - v⟫²`, scaled by `2 ^ 1248`. -/
@[expose] def ccI (v u w : ℕ) : ℤ :=
  nnI v u * dotI (subI (scI w) (scI v)) (subI (scI w) (scI v)) - ddI v u w * ddI v u w

/-! ## Fixed-point arithmetic -/

/-- The enclosure of `pos s1 + (pos s2 - pos s1) * (x + i y)` from those of `pos s1`, `pos s2`, and
`zx ≤ 2 ^ netPrec x < zx + 1`, `zy ≤ 2 ^ netPrec y < zy + 1`. -/
@[expose] def encStep (e1 e2 : ℤ × ℤ × ℕ) (zx : ℤ) (zy : ℕ) : ℤ × ℤ × ℕ :=
  ( e1.1 + ((e2.1 - e1.1) * zx - (e2.2.1 - e1.2.1) * zy) / 2 ^ netPrec,
    e1.2.1 + ((e2.1 - e1.1) * zy + (e2.2.1 - e1.2.1) * zx) / 2 ^ netPrec,
    e1.2.2 + ((e1.2.2 + e2.2.2) * (zx.natAbs + 1) + (e2.1 - e1.1).natAbs +
      (e1.2.2 + e2.2.2) * (zy + 1) + (e2.2.1 - e1.2.1).natAbs + 2 ^ netPrec - 1) / 2 ^ netPrec + 1 )

/-- An upper bound for `2 ^ (2 netPrec) · det(q - p, r - p)` from the enclosures of `p, q, r`. -/
@[expose] def det2UB (p q r : ℤ × ℤ × ℕ) : ℤ :=
  (q.1 - p.1) * (r.2.1 - p.2.1) - (q.2.1 - p.2.1) * (r.1 - p.1) +
    ((q.2.2 + p.2.2 : ℕ) : ℤ) * (((r.2.1 - p.2.1).natAbs + (r.2.2 + p.2.2 : ℕ) : ℕ) : ℤ) +
    (((q.1 - p.1).natAbs * (r.2.2 + p.2.2) : ℕ) : ℤ) +
    ((q.2.2 + p.2.2 : ℕ) : ℤ) * (((r.1 - p.1).natAbs + (r.2.2 + p.2.2 : ℕ) : ℕ) : ℤ) +
    (((q.2.1 - p.2.1).natAbs * (r.2.2 + p.2.2) : ℕ) : ℤ)

/-- The corner `r` of another face is the image `p` or `q` itself (it has that image id), or it
lies on the open right side of the directed edge `p → q`: the determinant is certainly `< 0`. -/
@[expose] def cornerOK (p q r : ICorner) : Bool :=
  r.1 == p.1 || r.1 == q.1 || decide (det2UB p.2 q.2 r.2 < 0)

/-- Every corner of `B` is the image `p` or `q`, or lies on the open right side of `p → q`. -/
@[expose] def edgeOK (p q : ICorner) (B : ICorner × ICorner × ICorner) : Bool :=
  cornerOK p q B.1 && cornerOK p q B.2.1 && cornerOK p q B.2.2

/-- Some directed edge of `A` has all of `B` on its open right side, except for the corners of `B`
that are ends of that edge. -/
@[expose] def sepBy (A B : ICorner × ICorner × ICorner) : Bool :=
  edgeOK A.1 A.2.1 B || edgeOK A.2.1 A.2.2 B || edgeOK A.2.2 A.1 B

/-- The two faces are separated by a line: their boxes are strictly separated, or an edge line of
one of them leaves the other strictly on its far side, except for the ends of that edge. -/
@[expose] def pairOK (A B : IRec) : Bool :=
  decide (A.2.1 < B.2.2.1) || decide (B.2.1 < A.2.2.1) ||
    decide (A.2.2.2.1 < B.2.2.2.2) || decide (B.2.2.2.1 < A.2.2.2.2) ||
    sepBy A.1 B.1 || sepBy B.1 A.1

/-- The head of a list of stored records is separated from every later record. -/
@[expose] def pairHead : List NRec → Bool
  | [] => true
  | A :: rest => rest.all fun B => pairOK (decR A) (decR B)

/-- The head of a list of numbers differs from every later entry. -/
@[expose] def freshHead : List ℕ → Bool
  | [] => true
  | a :: rest => rest.all fun b => b != a

/-! ## Table checks -/

/-- The numbers `zx`, `zy` of the image id `i` enclose `2 ^ netPrec x` and `2 ^ netPrec y`. -/
@[expose] def zOK (i : ℕ) : Bool :=
  let g := genAt i
  let v := g.2.2.1
  let u := g.2.2.2.1
  let w := g.2.2.2.2
  let z := zAt i
  decide (0 < nnI v u) &&
    decide (z.1 * nnI v u ≤ ddI v u w * 2 ^ netPrec) &&
    decide (ddI v u w * 2 ^ netPrec < (z.1 + 1) * nnI v u) &&
    decide ((z.2 : ℤ) * z.2 * (nnI v u * nnI v u) ≤ ccI v u w * 2 ^ (2 * netPrec)) &&
    decide (ccI v u w * 2 ^ (2 * netPrec) < ((z.2 : ℤ) + 1) * ((z.2 : ℤ) + 1) * (nnI v u * nnI v u))

/-- The enclosure of the image id `i ≥ 2` is the enclosure step from those of `s1, s2 < i`. -/
@[expose] def encOK (i : ℕ) : Bool :=
  let g := genAt i
  decide (g.1 < i) && decide (g.2.1 < i) &&
    encAt i == encStep (encAt g.1) (encAt g.2.1) (zAt i).1 (zAt i).2

/-- The record of face `g` is made of the enclosures of its image ids. -/
@[expose] def recOf (g : ℕ) : IRec :=
  let i := imgAt g
  let c0 : ICorner := (i.1, encAt i.1)
  let c1 : ICorner := (i.2.1, encAt i.2.1)
  let c2 : ICorner := (i.2.2, encAt i.2.2)
  ((c0, c1, c2),
    (max (max (c0.2.1 + c0.2.2.2) (c1.2.1 + c1.2.2.2)) (c2.2.1 + c2.2.2.2),
     min (min (c0.2.1 - c0.2.2.2) (c1.2.1 - c1.2.2.2)) (c2.2.1 - c2.2.2.2),
     max (max (c0.2.2.1 + c0.2.2.2) (c1.2.2.1 + c1.2.2.2)) (c2.2.2.1 + c2.2.2.2),
     min (min (c0.2.2.1 - c0.2.2.2) (c1.2.2.1 - c1.2.2.2)) (c2.2.2.1 - c2.2.2.2)))

/-- `(a, b, c)` is one of the three rotations of `(x, y, z)`, together with the ids. -/
@[expose] def rotOK (r : ℕ × ℕ × ℕ) (i : ℕ × ℕ × ℕ) (v u w s1 s2 c : ℕ) : Bool :=
  (r == (v, u, w) && i == (s1, s2, c)) || (r == (u, w, v) && i == (s2, c, s1)) ||
    (r == (w, v, u) && i == (c, s1, s2))

/-- Face `g ≠ 0` is laid out by the entry of its created id, across a hinge `v u` that it shares with
its parent face, which was laid out earlier. -/
@[expose] def faceOK (g : ℕ) : Bool :=
  let c := cidAt g
  let e := genAt c
  let f := parAt g
  decide (2 < c) && decide (c < nIds) && decide (f < 548) && decide (cidAt f < c) &&
    rotOK (faceAt g) (imgAt g) e.2.2.1 e.2.2.2.1 e.2.2.2.2 e.1 e.2.1 c &&
    (e.2.2.1 == (faceAt f).1 || e.2.2.1 == (faceAt f).2.1 || e.2.2.1 == (faceAt f).2.2) &&
    (e.2.2.2.1 == (faceAt f).1 || e.2.2.2.1 == (faceAt f).2.1 || e.2.2.2.1 == (faceAt f).2.2) &&
    imgOf f e.2.2.1 == e.1 && imgOf f e.2.2.2.1 == e.2.1

/-- The rows of face `g` are three different rows of the solid. -/
@[expose] def rowsOK (g : ℕ) : Bool :=
  let r := faceAt g
  decide (r.1 < 276) && decide (r.2.1 < 276) && decide (r.2.2 < 276) &&
    r.1 != r.2.1 && r.2.1 != r.2.2 && r.2.2 != r.1

/-- Face 0 is the root: rows `rootRows`, ids `0, 1, 2`, laid out by the entry of id 2. -/
@[expose] def rootOK : Bool :=
  faceAt 0 == rootRows && imgAt 0 == (0, 1, 2) && cidAt 0 == 2 &&
    genAt 2 == (0, 1, rootRows.1, rootRows.2.1, rootRows.2.2) &&
    encAt 0 == (0, 0, 0) && encAt 1 == ((lenLo : ℤ), 0, 1) &&
    decide ((lenLo : ℤ) * 2 ^ 312 * ((lenLo : ℤ) * 2 ^ 312) ≤
      nnI rootRows.1 rootRows.2.1 * 2 ^ (2 * netPrec)) &&
    decide (nnI rootRows.1 rootRows.2.1 * 2 ^ (2 * netPrec) <
      ((lenLo : ℤ) + 1) * 2 ^ 312 * (((lenLo : ℤ) + 1) * 2 ^ 312))

end Nets
end FlatDurer
