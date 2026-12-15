module

public import FlatDurer.CoordinateChecks

public section

/-!
# Shared definitions

The objects the separate parts of the proof talk about: the squeezed solid and its cells, the
template combinatorics, the template geometry over `ℚ`, the edge score, and the hub witness.
The parts are `Geometry`, `Reduction`, `Forest`, `Certificate`, `Analysis` and `AllAxes`; they
are combined in `Final` and `Solution.lean`.
-/

namespace FlatDurer

/-! ## The squeezed solid and its cells -/

/-- Row `i` of the solid after the vertical squeeze by `s`. -/
@[expose] noncomputable def solidPoint (s : ℝ) (i : ℕ) : E3 := squeeze e₃ s (rowPoint (solidRow i))

open Classical in
/-- The face of the squeezed solid with row triple `f`. -/
@[expose] noncomputable def faceSet (s : ℝ) (f : ℕ × ℕ × ℕ) : Finset E3 :=
  {solidPoint s f.1, solidPoint s f.2.1, solidPoint s f.2.2}

open Classical in
/-- The 548 listed faces of the squeezed solid. -/
@[expose] noncomputable def allFaces (s : ℝ) : Finset (Finset E3) :=
  (solidFaces.map (faceSet s)).toFinset

open Classical in
/-- The face of cell `k` coming from the template face `f` (template row numbers). -/
@[expose] noncomputable def cellFaceSet (k : ℕ) (s : ℝ) (f : ℕ × ℕ × ℕ) : Finset E3 :=
  {solidPoint s (cellIndex k f.1), solidPoint s (cellIndex k f.2.1), solidPoint s (cellIndex k f.2.2)}

open Classical in
/-- The 137 faces of cell `k` (`k < 4`); cell 0 is the cap below `ABD`. -/
@[expose] noncomputable def cellFaces (k : ℕ) (s : ℝ) : Finset (Finset E3) :=
  (templateFaces.map (cellFaceSet k s)).toFinset

/-! ## Template combinatorics (rows 0–70; rows 0, 1, 2 are the rim) -/

/-- Interior vertex of the template. -/
@[expose] def tInterior (v : ℕ) : Prop := 3 ≤ v ∧ v < 71

/-- `u` is a corner of the triple `f`. -/
@[expose] def tmem (u : ℕ) (f : ℕ × ℕ × ℕ) : Prop := u = f.1 ∨ u = f.2.1 ∨ u = f.2.2

/-- Boolean version of `tmem`. -/
@[expose] def tmemB (u : ℕ) (f : ℕ × ℕ × ℕ) : Bool := u == f.1 || u == f.2.1 || u == f.2.2

theorem tmemB_iff (u : ℕ) (f : ℕ × ℕ × ℕ) : tmemB u f = true ↔ tmem u f := by
  simp [tmemB, tmem, or_assoc]

/-- `u v` is an edge of some template face. -/
@[expose] def tEdgeB (u v : ℕ) : Bool :=
  templateFaces.any fun f =>
    (f.1 == u && f.2.1 == v) || (f.2.1 == u && f.2.2 == v) || (f.2.2 == u && f.1 == v) ||
    (f.1 == v && f.2.1 == u) || (f.2.1 == v && f.2.2 == u) || (f.2.2 == v && f.1 == u)

/-- `u v` is an interior edge: an edge not joining two rim vertices. -/
@[expose] def tIntEdgeB (u v : ℕ) : Bool := tEdgeB u v && !(decide (u < 3) && decide (v < 3))

/-- One step towards the rim: rim vertices stay put. -/
@[expose] def pstep (par : ℕ → ℕ) (z : ℕ) : ℕ := if z < 3 then z else par z

/-- `x` is `z` or an ancestor of `z` in the forest `par`. -/
@[expose] def ancB (par : ℕ → ℕ) (x z : ℕ) : Bool :=
  (List.range 72).any fun n => (pstep par)^[n] z == x

/-- A cut forest of the template rooted on the rim: every interior vertex has a parent along a
template edge, and some height function decreases along parent edges. -/
@[expose] def IsRimForest (par : ℕ → ℕ) : Prop :=
  (∀ v, tInterior v → tEdgeB v (par v) = true ∧ par v < 71) ∧
    ∃ ht : ℕ → ℕ, ∀ v, tInterior v → ht (par v) < ht v

/-- The edge `u v` is the parent edge of one of its interior endpoints. -/
@[expose] def IsParentEdge (par : ℕ → ℕ) (u v : ℕ) : Prop :=
  (tInterior u ∧ par u = v) ∨ (tInterior v ∧ par v = u)

/-- The template faces are connected through shared edges `u v` with `T u v`. -/
@[expose] def FacesConnectedBy (T : ℕ → ℕ → Prop) : Prop :=
  ∀ f ∈ templateFaces, ∀ g ∈ templateFaces,
    Relation.ReflTransGen
      (fun a b => a ∈ templateFaces ∧ b ∈ templateFaces ∧
        ∃ u v, u ≠ v ∧ tmem u a ∧ tmem v a ∧ tmem u b ∧ tmem v b ∧ T u v) f g

/-! ## Template geometry over `ℚ` -/

/-- Plane position of template row `t`. -/
@[expose] def tP (t : ℕ) : ℚ × ℚ :=
  (((templateRow t).1 : ℚ) / 2 ^ 168, ((templateRow t).2.1 : ℚ) / 2 ^ 168)

/-- Height of template row `t`. -/
@[expose] def tZ (t : ℕ) : ℚ := ((templateRow t).2.2 : ℚ) / 2 ^ 296

@[expose] def sub2 (a b : ℚ × ℚ) : ℚ × ℚ := (a.1 - b.1, a.2 - b.2)
@[expose] def dot2 (a b : ℚ × ℚ) : ℚ := a.1 * b.1 + a.2 * b.2
@[expose] def det2 (a b : ℚ × ℚ) : ℚ := a.1 * b.2 - a.2 * b.1
@[expose] def smul2 (c : ℚ) (a : ℚ × ℚ) : ℚ × ℚ := (c * a.1, c * a.2)
@[expose] def add2 (a b : ℚ × ℚ) : ℚ × ℚ := (a.1 + b.1, a.2 + b.2)
/-- Quarter turn counterclockwise. -/
@[expose] def J2 (a : ℚ × ℚ) : ℚ × ℚ := (-a.2, a.1)

/-- Gradient of the template height on the face `f`. -/
@[expose] def grad (f : ℕ × ℕ × ℕ) : ℚ × ℚ :=
  let d1 := sub2 (tP f.2.1) (tP f.1)
  let d2 := sub2 (tP f.2.2) (tP f.1)
  let h1 := tZ f.2.1 - tZ f.1
  let h2 := tZ f.2.2 - tZ f.1
  let D := det2 d1 d2
  ((h1 * d2.2 - h2 * d1.2) / D, (h2 * d1.1 - h1 * d2.1) / D)

/-- The template face containing the directed edge `u → v` (faces are counterclockwise, so this
face lies to the left of `u → v`). -/
@[expose] def leftFace (u v : ℕ) : ℕ × ℕ × ℕ :=
  (templateFaces.find? fun f =>
    (f.1 == u && f.2.1 == v) || (f.2.1 == u && f.2.2 == v) || (f.2.2 == u && f.1 == v)).getD (0, 0, 0)

/-- The successor of `z` in the counterclockwise triple `f`. -/
@[expose] def succIn (z : ℕ) (f : ℕ × ℕ × ℕ) : ℕ :=
  if z = f.1 then f.2.1 else if z = f.2.1 then f.2.2 else f.1

/-- Curvature coefficient of the interior vertex `z`: the area of the polygon of the gradients of
its faces, `½ Σ det(g_right, g_left)` over the spokes `z → w`. -/
@[expose] def kappa (z : ℕ) : ℚ :=
  (1 / 2) * ((templateFaces.filter fun f => tmemB z f).map fun f =>
    det2 (grad (leftFace (succIn z f) z)) (grad f)).sum

/-- First-order opening score of the cut from `x` to its parent:
`(P_y − P_x) · Σ_{z ∈ S_x} κ_z (P_x − P_z)`. -/
@[expose] def edgeScore (par : ℕ → ℕ) (x : ℕ) : ℚ :=
  (((List.range 71).filter fun z => decide (3 ≤ z) && ancB par x z).map fun z =>
    kappa z * dot2 (sub2 (tP (par x)) (tP x)) (sub2 (tP x) (tP z))).sum

/-! ## The hub witness

The hub is row 3 (`r`).  Its sixteen spokes in counterclockwise order, starting at the spoke `0`
of the designated face `f = (3, 0, 4)`, are `hubSpokes`; face `q` of the fan is
`(3, s_q, s_{q+1})`.  The second designated face is `f' = (3, 14, 15)`, face 6 of the fan.
Going counterclockwise from `f` to `f'` crosses the spokes `hubArc = s_1, …, s_6`. -/

@[expose] def hub : ℕ := 3
@[expose] def hubSpokes : List ℕ := [0, 4, 5, 1, 11, 17, 14, 15, 48, 49, 47, 16, 50, 52, 51, 2]
@[expose] def hubArc : List ℕ := [4, 5, 1, 11, 17, 14]

/-- Moment `J Σ_{z ∈ S_v} κ_z (P_z − P_r)` of the subtree of `v`. -/
@[expose] def subtreeMoment (par : ℕ → ℕ) (v : ℕ) : ℚ × ℚ :=
  J2 ((((List.range 71).filter fun z => decide (3 ≤ z) && ancB par v z).map fun z =>
    smul2 (kappa z) (sub2 (tP z) (tP hub))).foldr add2 (0, 0))

/-- First-order displacement `U_{f'}(r) − U_f(r)` of the two copies of the hub. -/
@[expose] def hubD (par : ℕ → ℕ) : ℚ × ℚ :=
  if par hub ∈ hubArc then
    smul2 (-1) ((hubSpokes.filter fun v => !(hubArc.contains v) && par v == hub && decide (3 ≤ v)).map
      (subtreeMoment par) |>.foldr add2 (0, 0))
  else
    (hubArc.filter fun v => par v == hub && decide (3 ≤ v)).map (subtreeMoment par) |>.foldr add2 (0, 0)

/-- The hub witness: `hubD` lies in the open cone `K_f − K_{f'}`. -/
@[expose] def hubWitness (par : ℕ → ℕ) : Prop :=
  ∃ a b c d : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    hubD par = add2 (add2 (smul2 a (sub2 (tP 0) (tP hub))) (smul2 b (sub2 (tP 4) (tP hub))))
      (add2 (smul2 (-c) (sub2 (tP 14) (tP hub))) (smul2 (-d) (sub2 (tP 15) (tP hub))))

/-- The fan data are correct: consecutive spokes bound a template face, counterclockwise. -/
theorem hubFan_faces :
    (List.range 16).all (fun q =>
      let a := hubSpokes.getD q 0
      let b := hubSpokes.getD ((q + 1) % 16) 0
      templateFaces.any fun f =>
        (f.1 == 3 && f.2.1 == a && f.2.2 == b) || (f.2.1 == 3 && f.2.2 == a && f.1 == b) ||
        (f.2.2 == 3 && f.1 == a && f.2.1 == b)) = true := by decide +kernel

/-! ## Hinges of a cell -/

/-- The two faces of cell `k` on the template edge `u v` are hinged in `φ`. -/
@[expose] def HingedCellEdge (k : ℕ) (s : ℝ) (φ : Finset E3 → E3 → E2) (u v : ℕ) : Prop :=
  ∀ f ∈ templateFaces, ∀ g ∈ templateFaces, f ≠ g → tmem u f → tmem v f → tmem u g → tmem v g →
    Hinged φ (cellFaceSet k s f) (cellFaceSet k s g)

















end FlatDurer
