# Durer-Counterexample-Lean4: convex polyhedra with no edge unfolding

Author and maintainer: Robert D. Barish ([rbarish@ims.u-tokyo.ac.jp](mailto:rbarish@ims.u-tokyo.ac.jp)).

A Lean 4 development, built on Mathlib, of a negative answer to Dürer's problem: there are convex
polyhedra that cannot be cut along edges and unfolded into the plane as one piece without overlap.
All examples have triangular faces only, and no two adjacent faces are coplanar.

**Squeezes.** For a unit vector `u` (an *axis*; `u` and `−u` give the same squeezes) and a factor
`s > 0`, the *squeeze along `u` by `s`* is the linear map `x ↦ x − (1 − s)⟨u, x⟩ u` (`squeeze` in
`Challenge.lean`): it multiplies the component of `x` along `u` by `s` and keeps the components
orthogonal to `u`. For `0 < s < 1` it flattens the polyhedron along `u`, a smaller factor meaning
a stronger squeeze; `s = 1` is the identity. The *vertical* squeeze is the case `u = e₃`,
`(x, y, z) ↦ (x, y, s·z)`. A polyhedron has a net *after sufficiently strong squeezes along `u`* if
there is `s₀ > 0` such that the squeeze along `u` by every `s` with `0 < s ≤ s₀` has a net, and
*after arbitrarily strong squeezes along `u`* if for every `s₀ > 0` the squeeze by some `s` with
`0 < s ≤ s₀` has a net. A convex cap with axis `n`, cut off by the half-space `c ≤ ⟨n, x⟩`, is
flattened by squeezing along `n`; the squeeze by `s` maps this half-space to `s·c ≤ ⟨n, x⟩`.

The *strong flat Dürer conjecture* says that every convex polyhedron has a net after sufficiently
strong squeezes along **every** axis; the *weak flat Dürer conjecture* says this for **some** axis.
Both are stated in `Challenge.lean` (`StrongFlatDurer`, `WeakFlatDurer`), together with Dürer's
conjecture (`DurerConjecture`), and all three are proved false:

* **Strong flat Dürer, and Dürer.** A convex polyhedron with 276 vertices and 548 triangular faces,
  with rational coordinates, whose every vertical squeeze by a factor `0 < s ≤ 2⁻³²⁷⁶⁸` is again
  a convex polyhedron with 548 triangular faces and has no net. The squeezes by rational factors
  have rational coordinates again.
* **Weak flat Dürer.** One convex polyhedron with `274·2¹⁸⁴ + 2⁹³ + 6 ≈ 6.7·10⁵⁷` vertices with
  rational coordinates and `548·2¹⁸⁴ + 2⁹⁴ + 8 ≈ 1.3·10⁵⁸` triangular faces that has no net after
  a squeeze by any factor `0 < s ≤ 1` along any axis.
* **Nearly flat caps.** Refuting the folk conjecture, recorded by O'Rourke (SoCG 2018), that
  sufficiently flat convex caps unfold: for every `δ > 0` a convex cap with 71 vertices and 137
  triangular faces, all face normals within `δ` of its axis, with no net. The caps are the bottom
  caps of the squeezes above, with all face normals within `arctan(5 · 2⁻¹⁶ · s)` of the axis.

**Squeezing can destroy nets.** The 276-vertex polyhedron of the first item has a net itself, without
squeeze (`squeezingDestroysNets`): squeezing a convex polyhedron can destroy all of its nets. That
net is a *strict* net (`IsStrictNet`): its tiles meet only where the faces are joined, so it is an
edge unfolding to a simple polygon. Every statement is thus made in its stronger form: where a net
is shown not to exist, tiles would even be allowed to touch; where one is shown to exist, they do not.

The flat Dürer conjectures are also refuted in their weakest forms, which only ask for a net after
arbitrarily strong squeezes. For caps, no flatness threshold guarantees a net: neither one
threshold (an angle bound on the face normals) for all caps, nor squeezing a given cap along its
axis, sufficiently or arbitrarily strongly, nor a threshold that may depend on the numbers of
vertices and faces of the cap and on a given positive lower bound on all of its face angles.
The three statements that are refuted here are stated as definitions in `Challenge.lean`. The
cap behind the second one is exhibited by `squeezedOpenCap`: a cap with 71 of the 276 vertices
and 137 faces whose squeezes along its axis by every `0 < s ≤ 2⁻³²⁷⁶⁸` are convex caps without
a net.

**Status: all fifteen theorems of `Challenge.lean` are proved,** including every vertex and face
count above. `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for each of them;
there is no `sorry`, `native_decide`, `implemented_by` or custom axiom outside the statement file
`Challenge.lean`. In a local run of Comparator, the Lean kernel and the independent kernels NanoDa
and con-ron accept the solution (40,062 declarations; see [Checking](#checking)).

**This is a computer-assisted proof.** Its central step is a finite statement about one 71-vertex
surface (the *template*): every way of cutting it along a forest of edges forces an overlap. That
statement is settled by an exhaustive machine search, recorded as exact integer inequalities and a
propositional (LRAT) refutation, and the refutation is replayed by the Lean kernel itself
(`decide +kernel`, about 455,000 unit-propagation steps). No proof of this step that a person
could read through is known.

Additional details will be provided in a forthcoming publication, *Convex polyhedra without nets:
counterexamples to Dürer's conjecture and its flat variants*.

## Statements

All statements are in `Challenge.lean`, namespace `FlatDurer`. A polyhedron is given by its finite
vertex set `S`; `squeezed S u s` is the image of `S` under the squeeze along `u` by `s`.

| Theorem | Content | Status |
|---|---|---|
| `fixedAxisClosed` | A polyhedron with 276 rational vertices and only triangular faces: every vertical squeeze by `0 < s ≤ 2⁻³²⁷⁶⁸` is again a convex polyhedron with triangular faces, 548 of them, and has no net. A rational `s` gives a rational counterexample. | proved |
| `oneSolidAllAxes` | One polyhedron with `274·2¹⁸⁴ + 2⁹³ + 6` rational vertices and `548·2¹⁸⁴ + 2⁹⁴ + 8` triangular faces has no net after a squeeze by any `0 < s ≤ 1` along any axis. | proved |
| `arbitrarilyFlatOpenCap` | For every `δ > 0` there is a convex cap with 71 vertices and 137 triangular faces, all face normals within `δ` of its axis, with no net. | proved |
| `not_strongFlatDurer` | `¬ StrongFlatDurer`: not every polyhedron has a net after sufficiently strong squeezes along every axis. | proved |
| `not_weakFlatDurer` | `¬ WeakFlatDurer`: not every polyhedron has an axis along which sufficiently strong squeezes have a net. | proved |
| `not_durerConjecture` | `¬ DurerConjecture`: not every convex polyhedron with triangular faces has a net. | proved |
| `not_strongFlatDurerArbitrarilyFlat` | Some polyhedron has an axis along which no squeeze by `0 < s ≤ 2⁻³²⁷⁶⁸` has a net. | proved |
| `not_weakFlatDurerArbitrarilyFlat` | Some polyhedron has no net after any squeeze by `0 < s ≤ 1` along any axis. | proved |
| `not_flatCapUniform` | No single flatness threshold makes convex caps unfold. | proved |
| `not_flatCapSqueeze`, `not_flatCapSqueezeArbitrarilyFlat` | Flattening a convex cap along its axis need not produce a net, even at arbitrarily strong squeezes. The cap is exhibited by `squeezedOpenCap`. | proved |
| `not_flatCapShape` | No threshold depending on the numbers of vertices and faces and on a given positive lower bound on the face angles makes caps unfold. | proved |
| `exists_polytope_with_net` | Sanity: some polyhedron with triangular faces does have a net. | proved |
| `squeezingDestroysNets` | The 276-vertex polyhedron of `fixedAxisClosed` has a strict net, while its vertical squeezes by `0 < s ≤ 2⁻³²⁷⁶⁸` have no net at all. | proved |
| `squeezedOpenCap` | The 276-vertex polyhedron of `fixedAxisClosed` has a convex cap with 71 of its vertices and 137 triangular faces whose squeezes along its axis by `0 < s ≤ 2⁻³²⁷⁶⁸` are convex caps and have no net. | proved |

`HasNoNet F` says that a connected development of the faces `F` exists and that every connected
development has two faces with intersecting interiors. `IsStrictNet F φ` says that `φ` is a net and
that two different tiles meet only within the convex hull of the images of the corners that their
faces share as corners of the cut surface (`SameCorner`: the two faces are joined by a chain of
hinges between faces that all have that corner): a common hinge edge, one common corner, or nothing.

## The construction

### The solid

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="images/solid_dark.svg">
  <img src="images/solid_light.svg" alt="The 276-vertex solid seen from above and from below, and its vertical squeezes" width="900">
</picture>

The **solid** is the tetrahedron `A = (0,0,0)`, `B = (1,0,0)`, `D = (0,1,0)`, `C = (1,1,1)` with a
shallow relief on each of its four faces. Seen along the vertical axis, every face of the tetrahedron
is a right isosceles triangle, half of the unit square. Each face carries one copy of the same relief,
the **template**, raised outwards by `2⁻¹⁶` times the template's height. The result is a convex
polyhedron with `4 + 4·68 = 276` vertices and `548` triangular faces.

The **counterexamples** are the vertical squeezes of the solid, `(x, y, z) ↦ (x, y, s·z)`, for every
`0 < s ≤ 2⁻³²⁷⁶⁸`. The **nearly flat caps** are their parts in the half-space `z ≤ 0`: the copy of the
template below the face `ABD`, with 71 vertices, 137 faces and rim `ABD`. At squeeze `s` every face
normal of the cap is within `arctan(5 · 2⁻¹⁶ · s)` of the vertical, so the caps become arbitrarily flat.

The figure is not to scale. It has the vertices, edges and faces of the real solid, in convex
position, but the relief of the four copies (really `2⁻¹⁶`) and the spacing of their vertices
(really down to `2⁻¹¹⁵`) are enlarged so that every face can be seen. The orange copy is the cap.

### The template

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="images/template_dark.svg">
  <img src="images/template_light.svg" alt="Plan of the template with its 71 vertices and 137 faces, and the same roof in relief" width="900">
</picture>

The **template** is a concave piecewise linear roof over the triangle `X = (0,0)`, `U = (1,0)`,
`Y = (0,1)`, with 71 vertices and 137 triangular faces. It is zero on the rim and has its apex at the
vertex `r`.

The template is a *stacked* triangulation: after the three corners, each vertex is placed inside a
triangle of earlier vertices and joined to its corners. Twenty **anchor** vertices (rows 3–22 of the
coordinate table) come first. Then sixteen of the resulting faces each receive a **pocket** of three
further vertices (rows 23–70). The two faces at `r` shown in green are the ones whose overlap the
proof uses at that vertex.

This figure is not to scale either: the triangulation is the real one, but the vertices are moved
apart. At true scale the template is a pyramid with apex `r` and a second vertex `V` next to it, and
all 68 interior vertices lie within `0.002` of `r` or `V`.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="images/zoom_dark.svg">
  <img src="images/zoom_light.svg" alt="Seven exact magnifications of the template, from the whole triangle down to a window of width 2 to the power -113" width="900">
</picture>

The seven windows are drawn from the exact coordinates. Each one magnifies the dashed square of the
one before, following one chain of clusters from the whole template down to rows 23–25. The
vertices are spread over many length scales, down to `2⁻¹¹⁵`. This is why the coordinates need
denominators up to `2¹⁶⁸` in the plane and `2²⁹⁶` in height.

### How the argument runs

When a shallow roof is unfolded, the cut edges form a forest rooted on the rim. To first order in the
squared height, whether two faces overlap is decided by explicit sums over the subtrees of that
forest: an *edge test* at each cut and a *vertex test* at the vertex `r`. The finite statement is
that every such forest of the template fails one of the tests. Explicit second-order bounds turn
this into an actual overlap for every squeeze `0 < s ≤ 2⁻³²⁷⁶⁸`. On the solid, a counting argument
shows that in any connected layout of all 548 faces, one of the four copies of the template is
connected through its own edges: otherwise at least eight pieces would have to be joined through
the six edges of the tetrahedron. That copy is laid out like a free-standing roof, and overlaps.

### The net of the unsqueezed solid

The solid itself, the squeeze by `s = 1`, has a net (`squeezingDestroysNets`). The net was found by
a computer search. `FlatDurer/Nets/Data.lean` records it as a tree of the 548 faces, each face laid
out from its parent across a shared edge, together with 768-bit fixed-point enclosures of the 550
positions of laid-out vertices. The kernel checks by evaluation (`decide +kernel`) that the tree
uses the edges of the solid, that each enclosure follows from the exact rational coordinates and
from the enclosures before it, and that every two laid-out faces are separated by a coordinate
direction or by the line of an edge of one of them (149,878 pairs). `Nets/Layout.lean` turns these
checks into statements about the exact layout, and `Nets/Net.lean` concludes that it is a net.

The net is strict. The separation test is strict: the boxes of two faces are strictly apart, or the
line of an edge leaves every corner of the other face strictly on its far side, except for a corner
that is the same laid-out vertex (the same image id) as an end of that edge. The kernel also checks
that no laid-out vertex is created by two faces. `Nets/Strict.lean` concludes that two tiles meet
only in the positions of laid-out vertices that they share, and that two faces sharing a laid-out
vertex are joined by a chain of hinged faces around it; `Nets/Net.lean` assembles `IsStrictNet`.
Together with `fixedAxisClosed`, the same solid has a strict net and loses every net under every
vertical squeeze by `0 < s ≤ 2⁻³²⁷⁶⁸`.

### The polyhedron for every axis

`oneSolidAllAxes` uses a much larger polyhedron, also explicit and rational. Its coarse skeleton is
the inverse stereographic image on the unit sphere of the lattice points `2⁻⁹⁰·ℤ²` in `[−2, 2]²`.
Each lattice square gets a centre point slightly inside the sphere, which splits it into four
nearly right isosceles triangles, the **cells**. Each cell carries an exact affine copy of the
template with height factor `2⁻⁷⁰⁰⁰⁰`. Four apexes, the south pole and their fans close the
surface. The polyhedron has `274·2¹⁸⁴ + 2⁹³ + 6` vertices and `548·2¹⁸⁴ + 2⁹⁴ + 8` faces, so it is
defined by formulas in `FlatDurer/AllAxes/ConstructionDefs.lean`, not by a table.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="images/every_axis_dark.svg">
  <img src="images/every_axis_light.svg" alt="The polyhedron for every axis: a sphere tiled with cells, three axes with the cells that work for them, and why finitely many cells cover every axis" width="900">
</picture>

An axis is any unit vector, so finitely many cells have to deal with a continuum of axes. They do,
for three reasons.

1. **One cell works for a fan of axes.** After a squeeze along an axis `u`, a cell whose normal is
   close to `u` keeps its shape and only gets flatter, like the template under its vertical
   squeeze: it is an almost exactly similar copy of a squeezed template. A robust version of the
   certificate (each inequality holds with relative slack `2⁻⁷⁴`) and of the overlap analysis show
   that such a cell overlaps whenever it is unfolded in one piece. The proof establishes this for
   every squeeze `0 < s ≤ 1` along every axis that leaves the sphere within two lattice steps, in
   each stereographic coordinate, of the centre of the cell's lattice square (`prot_cell_good`,
   `cell_overlap_of_forest_linear`).
2. **So every axis is covered.** These sets of axes are four lattice steps wide, and the cells are
   one step apart. An axis and its opposite give the same squeezes, so every axis can be taken to
   leave the sphere through the upper half, which the lattice covers. Wherever it does, the cells
   of at least 16 lattice squares, 64 cells, work for it.
3. **One of its cells is unfolded in one piece.** An unfolding may cut cells into pieces. The proof
   takes ten of the cells that work for the axis: the four cells of the lattice square through
   which the axis leaves the sphere, and the six cells of the three neighbouring squares that touch
   one corner of it. Together these ten cells have only 19 edges. If all ten were cut into pieces,
   the unfolding would consist of at least 21 pieces and would need at least 20 hinges on those 19
   edges to stay connected (`exists_clean_cell_proof`). So one of the ten cells is unfolded in one
   piece, and it overlaps.

The figure is a schematic: it is drawn with a lattice step of `1/10` and with flat cells.

### 3D models

The directory `models/` contains the polyhedra as ASCII STL files. Opening one of them on GitHub
shows a model that can be turned and zoomed; the viewer's *Wireframe* mode shows the triangulation.

| File | Model |
|---|---|
| [`models/solid.stl`](models/solid.stl) | The solid: 276 vertices, 548 faces. |
| [`models/solid_squeezed.stl`](models/solid_squeezed.stl) | Its vertical squeeze by `s = 1/4`. |
| [`models/template.stl`](models/template.stl) | The template, closed by its base triangle: 71 vertices, 137 + 1 faces. |
| [`models/every_axis.stl`](models/every_axis.stl) | A coarse version of the polyhedron for every axis, with lattice step `1/6` and flat cells: 1206 vertices, 2408 faces. |

Like the figures, the first three models are not to scale. They have exactly the vertices, edges
and faces of the real polyhedra, in convex position, with the relief and the spacing of the
vertices enlarged. The true coordinates, listed below, cannot be shown in a floating-point model,
because neighbouring vertices are as close as `2⁻¹¹⁵`.

## Coordinates

Every coordinate is a dyadic rational. The tables give integer numerators in hexadecimal.

**Template.** Row `(X, Y, H)` is the point `(X/2¹⁶⁸, Y/2¹⁶⁸)` with height `H/2²⁹⁶`. The column
*in triangle* names the three earlier rows whose triangle contains the row; the faces arise by
joining each row to the corners of its triangle.

<details>
<summary>Template: 71 vertices</summary>

```
row  kind      in triangle  X                                             Y                                             H
0    corner X  -            0x0                                           0x0                                           0x0
1    corner U  -            0x1000000000000000000000000000000000000000000 0x0                                           0x0
2    corner Y  -            0x0                                           0x1000000000000000000000000000000000000000000 0x0
3    anchor r  0 1 2        0x3834ecf1cc25d8041750f8b0b0cf0e23090c946802  0x70fbef6f8c91d29fc4dcd1aac579762ce5e025343b  0x100000000000000000000000000000000000000000000000000000000000000000000000000
4    anchor    0 1 3        0x3834edc6b013e93aa3be50ea907772d57cbcb3ae7d  0x70fbeee7fd90cfdf7c5774cc87d9aed2874d3fe88c  0xfffffecfe491e75c579d73d111e461803b6292767274cbb64a936acb41eb1460fc7b831e0b
5    anchor    1 3 4        0x3834edc83ee2429a3562a44d4d1221f90c7e9d11a6  0x70fbeee71c09edfef0c266e02eefa20b225f5bb9aa  0xfffffecde591e9bc8fff0d2f39403a8ebacc1abcb4c1c747e87a94f773db91785c1fae4d85
6    anchor    1 5 4        0x3834edc83ee242996e5f5d257c8b8bfc1a8149a0c9  0x70fbeee71c09edff614d59d99e7ac1f88a8701a0e0  0xfffffecde591e9bd8eff0c011bae423f1ea47e500d74ae484ccb8d363e795ad0f9b5f22f95
7    anchor    0 1 4        0x38049b846d623f83669d42993b2aa7092cf92fa170  0x70875bf82bd8b9d2039bf9e239ef84f8350ca573b5  0xfef7e9f7e16e14c8e9c1dd283dde47f5cd6542ccba998a470c08c175f4eb63e95aeb76bdb4
8    anchor    0 1 7        0x3804c41b24eb242a392afc0dc63716ba1f914aa6af  0x70871b0b0a6c82f1bc6cb0f6092c69c346f3ac73cc  0xfef756dd9518990456658c5284c53cbf3bbd01e9a34747a222085c03c7ee393cdcb5a525f0
9    anchor    0 8 7        0x3804980e4957dae66c59af9dc423d6726ec542d89e  0x708754df7ad0dc06bfed0dd63f4530926f819be4ab  0xfef7d9e3a8a547b3e0243cce0a8279746bae984c050f06bf9a13026738a3246bcac77ca49d
10   anchor    1 7 8        0x3804a80e4957dae66c59af9dc423d6726ec542d89e  0x708754df7ad0dc06bfed0dd63f4530926f819be4ab  0xfef7d9e39c7ab005d67c6f3e8e432caadf94c35028887b27b6da5b58e6d2374756f27aa49d
11   anchor V  1 2 3        0x468fa949903d8c27fdf30d39685a82ed30d4520c81  0x77862fc8aed26fb8520e725eb71abcb9c1a9f7b5b8  0xd57dc43245041acc0babb3bb1adca432f1826d6ebc1a142f8238a2168e58644ba19d440000
12   anchor    1 2 11       0x466c6d0bf0e0d45e113193d39ad2bf26120d14d636  0x77ca6538677e7b934ee9e604a09943e9b8fd869f3d  0xd512fd73dce76d2d3f8b377a65b5b43c03bcd359bebb5187dc797637eab9a8e178f3330000
13   anchor    2 11 12      0x466c6d0ef46d8681c1107043e8c49c5345d2f3f18c  0x77ca652b16540badc286a49054235c7fd0076e9867  0xd512fd93dba1d688635cdc5c4d2a96d2946232cd21687384eb00060c36fb1e0ee3b9740000
14   anchor    2 3 11       0x3834edd1ae0bca14781eb3a417d1330818266ba85f  0x70fbefe40fb41b32310c3cc42fe2c11c12e48b4297  0xfffffd4ae4790e57796567f32c87c42addd33702096e85361f52eef00caf0d6f69b2960000
15   anchor    2 3 14       0x3834edb0b4e6ce9a75af8fd54808d5e13aacad2d1f  0x70fbf037f5dcf2a4f4b51316237ea3c15c9ab338a8  0xfffffcb4b655a3e159f813d3879f57af344456d206ed56ffe5134a45f64ea88ce6929a0000
16   anchor    2 3 15       0x3834edb0b4e66118d9c8176c6516a629b9d37c1219  0x70fbf037f5dcb23153171306fab4b0e5153e601da2  0xfffffcb4b65709862ff8f59122a268a1c3b767f8414359ec4ed20d323638e2243e2d010000
17   anchor    3 11 14      0x3834edd1e7732144eaf4b6052628f0d8381dc85f90  0x70fbefe429db7834973cfeb56dc84b1e02c81167ae  0xfffffd4a3a7aca83efc7fb427692def7742d134c8f2db6cbbaaaed9eb776451aebcc250000
18   anchor    11 14 17     0x3834edd1e7732144b190f582e3a697a26767a99058  0x70fbefe429db78347d174442b542a54a7242cc08f4  0xfffffd4a3a7aca8499bb9e89b456d0f8a19549db7e76c8cb93f9bef90275b6079fcd5e0000
19   anchor    2 14 11      0x380ef04d1db591370c231d8422d9ee393597ce6ce8  0x7174465bebb26a1ada2f5674c653b657a878661df6  0xff17b48484b47046460fcd997ca01d8061eb7eae036527c7b3541db18fcfa7cece66730000
20   anchor    2 19 11      0x380edf59e669b3b6540d161416323eb35c0221a44f  0x7174864129c801cf7e217a89945637515058bd7624  0xff17334df154fa7e6460231b4b2dd5e9380ae135d85e2e5dea717e5283300b01046fde0000
21   anchor    2 19 20      0x380eecc7f1e2ec6452e1a74014fe821fb53dd5a839  0x71744f54a09c30c5a0b6a55ad61fea92ab7ce3ac46  0xff17a472bcd81a92f8670aeff264636f556ec87a9320484cb64e55857a20886532ebad0000
22   anchor    11 20 19     0x380ef130ec7785682ba4271f45d218a55d6ca8b57e  0x717446cd0398bbb2c7b22a7bbd45d60457487fc6e5  0xff17b1ca987de9c82e07b0aa9ce998c01116cfdf206864d9a523810b7a21afc914e8e90000
23   pocket    4 6 5        0x3834edc83ee242996e5f5d25955f783021f8de5c57  0x70fbeee71c09edff614d59d9907073583054db54b4  0xfffffecde591e9bd8eff0c00fbde42649295ef374b8c7a83ae01f5e4ee66608ff5182753d2
24   pocket    4 23 5       0x3834edc83ee242996e5f5d25955f9452deb736bc92  0x70fbeee71c09edff614d59d99070a519021ec9415b  0xfffffecde591e9bd8eff0c00fbdea973b9987c4075163154334e042e42f9b76259ad4300e2
25   pocket    4 23 24      0x3834edc83ee242996e5f5d25955f864180580a8c73  0x70fbeee71c09edff614d59d990708c389939d24b09  0xfffffecde591e9bd8eff0c00fbde75ec261735bbe39ed45b49385acb894c474eccafbeb7f3
26   pocket    1 6 4        0x3834edc870d507275ea6cc7f0806cf1cceb455de14  0x70fbeee6ffcaf2459a4ade59d43fd9a02498f2d1ec  0xfffffecda591ea0a159a9191d7de7f18c445e0939e1bc2e3a00f5bcc78710c7955ade31e4d
27   pocket    1 26 4       0x3834edc870d507275b1eed07d008778aa1faf84d8c  0x70fbeee6ffcaf245940c85c817c681d95f8009b807  0xfffffecda591ea0a084893e9e69ae15e4e39e70f8c5b6c7cce3e2c2ae9b965cf5d0be954c7
28   pocket    4 27 26      0x3834edc870d507275ce2dcc36c07a353b850a41158  0x70fbeee6ffcaf245972bb210f6032dbcc210755c70  0xfffffecda591ea0a0ef192bddf3cb03b8948dfd18abdfb2dfd3aa20a467f3f08f03ff74566
29   pocket    0 9 7        0x3804948dffd6f65464cf533cc6243dc32cd522bce0  0x70874dd70582e460cadda9b539ab7b8a28731f40f7  0xfef7c9f42b070d399fe7fe0a0bd6b93172bc097b894069c25f1341697a0666f1c8afc6e125
30   pocket    0 29 7       0x3804948dff9eb2ad794c8aca032d0ef6f7a82f1d5d  0x70874dd7059ee6ab11dd871f7a230281aa25739426  0xfef7c9f42b4652012341c804cb8f313652ffb008b184a15024a330632b5b6dbd708be1faeb
31   pocket    7 30 29      0x3804948dffbad480ef0df0c10012811db0227dd295  0x70874dd70590e585ee5d9bf2a3793418ee9be1c886  0xfef7c9f42b26af9d6194eb085944ce7ec4e9e2972c108761baa1cbc1832ddc23d1c75a29e1
32   pocket    7 9 8        0x3804980e4c18a8a31711f6cf75e51a269e40c4b5f5  0x708754df77339507930cc57c04badc1cef0f53b032  0xfef7d9e3a074e68b29784370649be17dc687fd3759dfd29ef0663282de61a9e59053b1dfb3
33   pocket    7 32 8       0x3804980e4c18a8c001485a588652054b30ada18edc  0x708754df7733951d99792eb9c1115b06abf36173b2  0xfef7d9e3a074e6bd1145d484d8ae0900faba745acf365fd30fe857b8316d622f25298b4e2e
34   pocket    7 32 33      0x3804980e4c18a8b18c2d28940191b1027e490d9283  0x708754df773395129642fa1ae9fed036f240c7eaf2  0xfef7d9e3a074e6a41d5f0bfaaeb936388ec73ba5f2680af49a6ee1e94e4784943d157752d7
35   pocket    7 8 10       0x3804a80e4b18a8931711f6cf75e51a269e40c4b5f5  0x708754df77339507930cc57c04badc1cef0f53b032  0xfef7d9e3944a4f9fc9516a4126520644a3d215ba8cf04c743f99bc43adff9c2eefc9810715
36   pocket    7 8 35       0x3804a80e4b18a8762cdb93466e7b6556aab7b0634f  0x708754df773394f98c9fdc3e31ef42016da55044b4  0xfef7d9e3944a4f80038625304e81a4479f8ad2cb2a0d78eb9f7a2e49b4e480259261dd131c
37   pocket    7 36 35      0x3804a80e4b18a884a1f6c50aef0dc8510a3bebb642  0x708754df773395008fd650dd1d1b3c38778eaeebdd  0xfef7d9e3944a4f8fe66bc7b8be6ee88f12fcbaedc6c7e4f5c0a25282408dde74ebe3195f67
38   pocket    1 7 10       0x3804b48dfed6f64464cf533cc6243dc32cd522bce0  0x70874dd70582e460cadda9b539ab7b8a28731f40f7  0xfef7c9f41edc764e3fc124dacd8cddf8500621febc511b3468f4d57edcdc142720eca1e125
39   pocket    1 7 38       0x3804b48dff0f39eb50522dae5ff7ecb9a46efd288d  0x70874dd705e6e20683de30292dbe3329eda9983658  0xfef7c9f41fbefc5e30ee6294edb6f664587148bb06dbb26b9ea1168ed5fe84bbb3089c4336
40   pocket    7 38 39      0x3804b48dfef31817da90ba332ea9df194ba5307ba1  0x70874dd705b4e333a75df0777d3dcd01a21ddef869  0xfef7c9f41f4db9563857cbb8ce2a010b00963faf33123b26261ea8b7793eadab099e45514c
41   pocket    11 12 13     0x466c6d0ef46d7985308a054ba13a7a111d7fb69bc8  0x77ca652b16549c8b071d7bba92ca2914fce1048802  0xd512fd93dba04164ba13dea1a63babb939ff645c2f5502289e1b9c6dfbda0fdb4fefc20000
42   pocket    11 12 41     0x466c6d0ef46de40e7f21d5eeb713f5f45d2431ed90  0x77ca652b1654b4a76df0d9efb598759fa0a7e9e229  0xd512fd93db9ec47b3d457abaef38e5707ecb12465e05d4bd112708f1848e29bdcfdd010000
43   pocket    11 42 41     0x466c6d0ef46daec9d81c661263c6f2bf098c337d24  0x77ca652b1654a89939fec010552cdd987dd306483c  0xd512fd93db9f82effc823a26c9b012db3620092b56d81ebc443ab9a1c6b11b722b52330000
44   pocket    2 11 13      0x466c68a82d9cba772344243887fd4063f18d557af6  0x77ca6dae700116131f6446cbf469df0b68a268f82a  0xd512f042abc9039643410aa8f2c4055ddebba42062bf7b457fd9ce3437fd6c8e2d394f0000
45   pocket    2 11 44      0x466c64668101606a5b09d351fc1bbb27c7dd6f3051  0x77ca6b7b0cccdb58a6f8c0d2bc8bb4fb04b43a127f  0xd51301580dd924a6364563ffa1ec60eaafd86389f6eb0a69608bcf95daf9c7c14b34230000
46   pocket    11 44 45     0x466c66875751419ce2b5e3b0b5f93edd1f1a42a819  0x77ca6c94be62b4e922353b3f7f68c8ec2c9550b0bd  0xd512f8cd5cd7c0d48b4667eb18461b82ded9c61d9af3c56c42ba823c905dc843e4f5f50000
47   pocket    3 15 16      0x3834edb0b4e66118d9d2cbfcdfe1603c3b9e843116  0x70fbf037f5dcb231531bffd602f66c9145774ad1a1  0xfffffcb4b65709862fd96e1d0660182e7f9449ed5834d65d4a3509e65c89e5ca72cba80000
48   pocket    3 15 47      0x3834edb0b4e66118d9d2d40b5414837f42e74496bb  0x70fbf037f5dcb231531bf225cf7ad4971fb58e5131  0xfffffcb4b65709862fd981ce4b81ed27aaebccac29c35715fd3a7e6f1cf89fc1e520cc0000
49   pocket    3 48 47      0x3834edb0b4e66118d9d2d00419faf1ae0512c21eb8  0x70fbf037f5dcb231531bf8fde938a0621843b4ad05  0xfffffcb4b65709862fd977f5a8f1037de7aa48eb35e37f31cb80f0a3cdc0a69b6462020000
50   pocket    2 3 16       0x3834eda9ae48ab023cf8f8ae29ef65933a83c809c1  0x70fbf049d65eab32977dab376c5409ccd5a2d2a60d  0xfffffc94b65772ef6524f1f1c75d9dbd8ba95406d04471616536f799986831190d91c20000
51   pocket    2 3 50       0x3834eda99c68290b7754643929946a261a59fbe674  0x70fbf049cf580d7d62d29df6910f33fe606a95aa78  0xfffffc94e800314d633edfb6a7a8a3c6031a199ed193d428d42d7e24c7eae8e1ac9fd80000
52   pocket    3 50 51      0x3834eda9a5586a06d96ed54117bf2506f4abe90541  0x70fbf049d2db5c57fc4dde4d74f9669a481a7af01a  0xfffffc94cf2bd21e679d19a86564bc8fde8d7f4faf354145933bb9834ee8df1a8da5910000
53   pocket    14 17 18     0x3834edd1e7732144b190f582f1fea2177a4c45b38e  0x70fbefe429db78347d174442bbcbab433b82dd131b  0xfffffd4a3a7aca8499bb9e8989dc9049baa400ad399129c63f8deb061cf0626be422ff0000
54   pocket    14 17 53     0x3834edd1e7732144b190f582f1febc3d34bef7b04a  0x70fbefe429db78347d174442bbcb71df7b00a8e8d9  0xfffffd4a3a7aca8499bb9e8989dcda98147c354a54f6a80af031dd4cc76dbdbd53ea680000
55   pocket    14 54 53     0x3834edd1e7732144b190f582f1feaf2a57859eb1e5  0x70fbefe429db78347d174442bbcb8e915b41c2fdf7  0xfffffd4a3a7aca8499bb9e8989dcb570e7901afbdb94952278a57e99ae70bb88b1653f0000
56   pocket    11 14 18     0x3834edd1eea07f0085f62af47b7dcdb19b650ebe0a  0x70fbefe42d209826bf92c00499346517e02c15e0fa  0xfffffd4a2539adf89f0046ad97ce6c860cc8e34af9ee482dee94018dbe16a1267514be0000
57   pocket    11 14 56     0x3834edd1eea07f008524e2f7eb4792bf69324de9b6  0x70fbefe42d209826c15e17738d6806bccf38c6a961  0xfffffd4a2539adf89c75a2fe8ffc186b9671d05dd38e4432c4e7e6f205702241ad19d50000
58   pocket    14 56 57     0x3834edd1eea07f00858d86f63362b03882439bbd42  0x70fbefe42d209826c0786bbc134e35ea57aec0b58f  0xfffffd4a2539adf89dbaf4d613e54278d1b541c07362f14033d336a8437b5280e1f2450000
59   pocket    2 19 21      0x380ee94703166d49a94734b6cd43c2461129b5c075  0x7174583d5ba6e6b2e4f56188c103b5e1c6c3ecc03c  0xff1794814290eed5888640469a1a733d8ca339839b608d7a25c312f85ed574406eaa780000
60   pocket    2 19 59      0x380ee94702cf2775c7f50128498d5c987c3e4087a2  0x7174583d5b8adf3e4173e823912766d44efe387885  0xff17948143588e94ee73837a8d9f271a8d310c3dc7a67d2b24c093326528056db57aa10000
61   pocket    19 59 60     0x380ee94702f2ca5fb89e1cb1121941251b953bc931  0x7174583d5b98e2f89334a05dcd1bf0239c9fbf0408  0xff17948142f4beb53b7ce9e1644cb9904f8eeeee7c1901a3ff53bb3ffcacf45c58c4240000
62   pocket    19 20 21     0x380eecc7f10c0bb0448299f79ea503a93514eb8097  0x71744f54a40af94f6512596ad8ac4f272a3901c5c8  0xff17a472b5c5cdead82e268c9c4c27f06a01cd04493e1246005a6a965a2b5faadf11910000
63   pocket    19 20 62     0x380eecc7f10c0bcbbac5787bdd03c9e57971cb01ce  0x71744f54a40af9561c17aa96dc821aa0bd0cd2d9d2  0xff17a472b5c5cda818055635b4c291f6ea7a42045b3a6911f29eb36b55b43f6e758a610000
64   pocket    19 63 62     0x380eecc7f10c0bbdffa40939beb5b1f1b8a19e60f7  0x71744f54a40af952c0950200d85906cdcfd4f0b662  0xff17a472b5c5cdc97819be612c8bd0af52dd5211bfb45e27e28971e07f1507c28a195c0000
65   pocket    19 22 20     0x380ef130eb5a15066aba47b1a3a1e4a1c4aa907469  0x717446cd078ffe154afc0f911a5930a156665d383c  0xff17b1ca90961f5858ff845fc53da72abedf2fe940d7f97d900fbb8f2d90bcd0a913af0000
66   pocket    19 65 20     0x380ef130eb5a14e6b0a92bafc44d714e3c458abc7d  0x717446cd078ffe0c5f7997607a3c5e4f88177a821a  0xff17b1ca90961fa86fb91f02db3026602874730defb4e4bcc725f87a7ec052a9c5fcfa0000
67   pocket    19 65 66     0x380ef130eb5a14f68db1b9b0a5bad0afc47ff4aeb0  0x717446cd078ffe10d53ad378c339099f2fdf3b255b  0xff17b1ca90961f80645c51b17bd628aa8007f70d5f482a41e78473a34ab76b9ecb819c0000
68   pocket    11 22 19     0x380ef218f7f90fa3a8416250031439c448ee2dc18c  0x7174472e22287665f1da9ccfe9d682cd9ebce44d50  0xff17af30f9a464934b045ed47e47a425abc3cb80b8c0dad7c1f50092a91c6aa18749e00000
69   pocket    11 68 19     0x380ef218f7fc1897f587b91cc32a66b76f5615c052  0x7174472e2221360a598e7b53e4befb8ddd3a46b3f8  0xff17af30f9b10896bfe2c587d0d4da5fd7163336169ae956ab2eccbeec8011db496cd00000
70   pocket    19 69 68     0x380ef218f7fa941dcee48d436c8e0f842b71c5b45f  0x7174472e2224d63825b48bdd59ae24266b1a48195c  0xff17af30f9aab695057393830a50adaf11941577ae344b1376f25a3123192ad90627a80000
```

</details>

<details>
<summary>Template: 137 faces (triples of rows, counterclockwise)</summary>

```
(0,1,8) (0,3,2) (0,4,3) (0,7,4) (0,8,9) (0,9,29) (0,29,30) (0,30,7)
(1,2,12) (1,3,5) (1,4,7) (1,5,6) (1,6,26) (1,7,39) (1,10,8) (1,11,3)
(1,12,11) (1,26,27) (1,27,4) (1,38,10) (1,39,38) (2,3,51) (2,11,45) (2,13,12)
(2,14,19) (2,15,14) (2,16,15) (2,19,60) (2,20,11) (2,21,20) (2,44,13) (2,45,44)
(2,50,16) (2,51,50) (2,59,21) (2,60,59) (3,4,5) (3,11,17) (3,14,15) (3,15,48)
(3,16,50) (3,17,14) (3,47,16) (3,48,49) (3,49,47) (3,50,52) (3,52,51) (4,6,23)
(4,23,25) (4,24,5) (4,25,24) (4,26,6) (4,27,28) (4,28,26) (5,23,6) (5,24,23)
(7,8,36) (7,9,32) (7,10,38) (7,29,9) (7,30,31) (7,31,29) (7,32,34) (7,33,8)
(7,34,33) (7,35,10) (7,36,37) (7,37,35) (7,38,40) (7,40,39) (8,10,35) (8,32,9)
(8,33,32) (8,35,36) (11,12,42) (11,13,44) (11,14,57) (11,18,17) (11,19,14) (11,20,22)
(11,22,68) (11,41,13) (11,42,43) (11,43,41) (11,44,46) (11,46,45) (11,56,18) (11,57,56)
(11,68,69) (11,69,19) (12,13,41) (12,41,42) (14,17,54) (14,18,56) (14,53,18) (14,54,55)
(14,55,53) (14,56,58) (14,58,57) (15,16,47) (15,47,48) (17,18,53) (17,53,54) (19,20,63)
(19,21,59) (19,22,65) (19,59,61) (19,61,60) (19,62,21) (19,63,64) (19,64,62) (19,65,67)
(19,66,20) (19,67,66) (19,68,22) (19,69,70) (19,70,68) (20,21,62) (20,62,63) (20,65,22)
(20,66,65) (23,24,25) (26,28,27) (29,31,30) (32,33,34) (35,37,36) (38,39,40) (41,43,42)
(44,45,46) (47,49,48) (50,51,52) (53,55,54) (56,57,58) (59,60,61) (62,64,63) (65,66,67)
(68,70,69)
```

</details>

**Solid.** With `x = X/2¹⁶⁸`, `y = Y/2¹⁶⁸`, `h = H/2²⁹⁶`, a template row is placed at

| Cell | Point | Corners `X`, `U`, `Y` go to |
|---|---|---|
| below `ABD` | `(x, y, −h/2¹⁶)` | `A`, `B`, `D` |
| below `BCD` | `(1 − y, 1 − x, 1 − x − y − h/2¹⁶)` | `C`, `B`, `D` |
| above `ABC` | `(1 − x, y, y + h/2¹⁶)` | `B`, `A`, `C` |
| above `ADC` | `(y, 1 − x, y + h/2¹⁶)` | `D`, `A`, `C` |

In the table of the solid, row `(X, Y, Z)` is the point `(X/2¹⁶⁸, Y/2¹⁶⁸, Z/2³¹²)`. Rows 0–70 are the
cap. The vertical squeeze by `s` multiplies the third coordinate by `s`; for the largest factor
covered by the theorem, `s = 2⁻³²⁷⁶⁸` (the weakest such squeeze), the vertices are `(X/2¹⁶⁸, Y/2¹⁶⁸, Z/2³³⁰⁸⁰)`.

<details>
<summary>Solid: 276 vertices</summary>

```
row  cell  template  X                                             Y                                             Z
0    -     A         0x0                                           0x0                                           0x0
1    -     B         0x1000000000000000000000000000000000000000000 0x0                                           0x0
2    -     D         0x0                                           0x1000000000000000000000000000000000000000000 0x0
3    ABD   row 3     0x3834ecf1cc25d8041750f8b0b0cf0e23090c946802  0x70fbef6f8c91d29fc4dcd1aac579762ce5e025343b  -0x100000000000000000000000000000000000000000000000000000000000000000000000000
4    ABD   row 4     0x3834edc6b013e93aa3be50ea907772d57cbcb3ae7d  0x70fbeee7fd90cfdf7c5774cc87d9aed2874d3fe88c  -0xfffffecfe491e75c579d73d111e461803b6292767274cbb64a936acb41eb1460fc7b831e0b
5    ABD   row 5     0x3834edc83ee2429a3562a44d4d1221f90c7e9d11a6  0x70fbeee71c09edfef0c266e02eefa20b225f5bb9aa  -0xfffffecde591e9bc8fff0d2f39403a8ebacc1abcb4c1c747e87a94f773db91785c1fae4d85
6    ABD   row 6     0x3834edc83ee242996e5f5d257c8b8bfc1a8149a0c9  0x70fbeee71c09edff614d59d99e7ac1f88a8701a0e0  -0xfffffecde591e9bd8eff0c011bae423f1ea47e500d74ae484ccb8d363e795ad0f9b5f22f95
7    ABD   row 7     0x38049b846d623f83669d42993b2aa7092cf92fa170  0x70875bf82bd8b9d2039bf9e239ef84f8350ca573b5  -0xfef7e9f7e16e14c8e9c1dd283dde47f5cd6542ccba998a470c08c175f4eb63e95aeb76bdb4
8    ABD   row 8     0x3804c41b24eb242a392afc0dc63716ba1f914aa6af  0x70871b0b0a6c82f1bc6cb0f6092c69c346f3ac73cc  -0xfef756dd9518990456658c5284c53cbf3bbd01e9a34747a222085c03c7ee393cdcb5a525f0
9    ABD   row 9     0x3804980e4957dae66c59af9dc423d6726ec542d89e  0x708754df7ad0dc06bfed0dd63f4530926f819be4ab  -0xfef7d9e3a8a547b3e0243cce0a8279746bae984c050f06bf9a13026738a3246bcac77ca49d
10   ABD   row 10    0x3804a80e4957dae66c59af9dc423d6726ec542d89e  0x708754df7ad0dc06bfed0dd63f4530926f819be4ab  -0xfef7d9e39c7ab005d67c6f3e8e432caadf94c35028887b27b6da5b58e6d2374756f27aa49d
11   ABD   row 11    0x468fa949903d8c27fdf30d39685a82ed30d4520c81  0x77862fc8aed26fb8520e725eb71abcb9c1a9f7b5b8  -0xd57dc43245041acc0babb3bb1adca432f1826d6ebc1a142f8238a2168e58644ba19d440000
12   ABD   row 12    0x466c6d0bf0e0d45e113193d39ad2bf26120d14d636  0x77ca6538677e7b934ee9e604a09943e9b8fd869f3d  -0xd512fd73dce76d2d3f8b377a65b5b43c03bcd359bebb5187dc797637eab9a8e178f3330000
13   ABD   row 13    0x466c6d0ef46d8681c1107043e8c49c5345d2f3f18c  0x77ca652b16540badc286a49054235c7fd0076e9867  -0xd512fd93dba1d688635cdc5c4d2a96d2946232cd21687384eb00060c36fb1e0ee3b9740000
14   ABD   row 14    0x3834edd1ae0bca14781eb3a417d1330818266ba85f  0x70fbefe40fb41b32310c3cc42fe2c11c12e48b4297  -0xfffffd4ae4790e57796567f32c87c42addd33702096e85361f52eef00caf0d6f69b2960000
15   ABD   row 15    0x3834edb0b4e6ce9a75af8fd54808d5e13aacad2d1f  0x70fbf037f5dcf2a4f4b51316237ea3c15c9ab338a8  -0xfffffcb4b655a3e159f813d3879f57af344456d206ed56ffe5134a45f64ea88ce6929a0000
16   ABD   row 16    0x3834edb0b4e66118d9c8176c6516a629b9d37c1219  0x70fbf037f5dcb23153171306fab4b0e5153e601da2  -0xfffffcb4b65709862ff8f59122a268a1c3b767f8414359ec4ed20d323638e2243e2d010000
17   ABD   row 17    0x3834edd1e7732144eaf4b6052628f0d8381dc85f90  0x70fbefe429db7834973cfeb56dc84b1e02c81167ae  -0xfffffd4a3a7aca83efc7fb427692def7742d134c8f2db6cbbaaaed9eb776451aebcc250000
18   ABD   row 18    0x3834edd1e7732144b190f582e3a697a26767a99058  0x70fbefe429db78347d174442b542a54a7242cc08f4  -0xfffffd4a3a7aca8499bb9e89b456d0f8a19549db7e76c8cb93f9bef90275b6079fcd5e0000
19   ABD   row 19    0x380ef04d1db591370c231d8422d9ee393597ce6ce8  0x7174465bebb26a1ada2f5674c653b657a878661df6  -0xff17b48484b47046460fcd997ca01d8061eb7eae036527c7b3541db18fcfa7cece66730000
20   ABD   row 20    0x380edf59e669b3b6540d161416323eb35c0221a44f  0x7174864129c801cf7e217a89945637515058bd7624  -0xff17334df154fa7e6460231b4b2dd5e9380ae135d85e2e5dea717e5283300b01046fde0000
21   ABD   row 21    0x380eecc7f1e2ec6452e1a74014fe821fb53dd5a839  0x71744f54a09c30c5a0b6a55ad61fea92ab7ce3ac46  -0xff17a472bcd81a92f8670aeff264636f556ec87a9320484cb64e55857a20886532ebad0000
22   ABD   row 22    0x380ef130ec7785682ba4271f45d218a55d6ca8b57e  0x717446cd0398bbb2c7b22a7bbd45d60457487fc6e5  -0xff17b1ca987de9c82e07b0aa9ce998c01116cfdf206864d9a523810b7a21afc914e8e90000
23   ABD   row 23    0x3834edc83ee242996e5f5d25955f783021f8de5c57  0x70fbeee71c09edff614d59d9907073583054db54b4  -0xfffffecde591e9bd8eff0c00fbde42649295ef374b8c7a83ae01f5e4ee66608ff5182753d2
24   ABD   row 24    0x3834edc83ee242996e5f5d25955f9452deb736bc92  0x70fbeee71c09edff614d59d99070a519021ec9415b  -0xfffffecde591e9bd8eff0c00fbdea973b9987c4075163154334e042e42f9b76259ad4300e2
25   ABD   row 25    0x3834edc83ee242996e5f5d25955f864180580a8c73  0x70fbeee71c09edff614d59d990708c389939d24b09  -0xfffffecde591e9bd8eff0c00fbde75ec261735bbe39ed45b49385acb894c474eccafbeb7f3
26   ABD   row 26    0x3834edc870d507275ea6cc7f0806cf1cceb455de14  0x70fbeee6ffcaf2459a4ade59d43fd9a02498f2d1ec  -0xfffffecda591ea0a159a9191d7de7f18c445e0939e1bc2e3a00f5bcc78710c7955ade31e4d
27   ABD   row 27    0x3834edc870d507275b1eed07d008778aa1faf84d8c  0x70fbeee6ffcaf245940c85c817c681d95f8009b807  -0xfffffecda591ea0a084893e9e69ae15e4e39e70f8c5b6c7cce3e2c2ae9b965cf5d0be954c7
28   ABD   row 28    0x3834edc870d507275ce2dcc36c07a353b850a41158  0x70fbeee6ffcaf245972bb210f6032dbcc210755c70  -0xfffffecda591ea0a0ef192bddf3cb03b8948dfd18abdfb2dfd3aa20a467f3f08f03ff74566
29   ABD   row 29    0x3804948dffd6f65464cf533cc6243dc32cd522bce0  0x70874dd70582e460cadda9b539ab7b8a28731f40f7  -0xfef7c9f42b070d399fe7fe0a0bd6b93172bc097b894069c25f1341697a0666f1c8afc6e125
30   ABD   row 30    0x3804948dff9eb2ad794c8aca032d0ef6f7a82f1d5d  0x70874dd7059ee6ab11dd871f7a230281aa25739426  -0xfef7c9f42b4652012341c804cb8f313652ffb008b184a15024a330632b5b6dbd708be1faeb
31   ABD   row 31    0x3804948dffbad480ef0df0c10012811db0227dd295  0x70874dd70590e585ee5d9bf2a3793418ee9be1c886  -0xfef7c9f42b26af9d6194eb085944ce7ec4e9e2972c108761baa1cbc1832ddc23d1c75a29e1
32   ABD   row 32    0x3804980e4c18a8a31711f6cf75e51a269e40c4b5f5  0x708754df77339507930cc57c04badc1cef0f53b032  -0xfef7d9e3a074e68b29784370649be17dc687fd3759dfd29ef0663282de61a9e59053b1dfb3
33   ABD   row 33    0x3804980e4c18a8c001485a588652054b30ada18edc  0x708754df7733951d99792eb9c1115b06abf36173b2  -0xfef7d9e3a074e6bd1145d484d8ae0900faba745acf365fd30fe857b8316d622f25298b4e2e
34   ABD   row 34    0x3804980e4c18a8b18c2d28940191b1027e490d9283  0x708754df773395129642fa1ae9fed036f240c7eaf2  -0xfef7d9e3a074e6a41d5f0bfaaeb936388ec73ba5f2680af49a6ee1e94e4784943d157752d7
35   ABD   row 35    0x3804a80e4b18a8931711f6cf75e51a269e40c4b5f5  0x708754df77339507930cc57c04badc1cef0f53b032  -0xfef7d9e3944a4f9fc9516a4126520644a3d215ba8cf04c743f99bc43adff9c2eefc9810715
36   ABD   row 36    0x3804a80e4b18a8762cdb93466e7b6556aab7b0634f  0x708754df773394f98c9fdc3e31ef42016da55044b4  -0xfef7d9e3944a4f80038625304e81a4479f8ad2cb2a0d78eb9f7a2e49b4e480259261dd131c
37   ABD   row 37    0x3804a80e4b18a884a1f6c50aef0dc8510a3bebb642  0x708754df773395008fd650dd1d1b3c38778eaeebdd  -0xfef7d9e3944a4f8fe66bc7b8be6ee88f12fcbaedc6c7e4f5c0a25282408dde74ebe3195f67
38   ABD   row 38    0x3804b48dfed6f64464cf533cc6243dc32cd522bce0  0x70874dd70582e460cadda9b539ab7b8a28731f40f7  -0xfef7c9f41edc764e3fc124dacd8cddf8500621febc511b3468f4d57edcdc142720eca1e125
39   ABD   row 39    0x3804b48dff0f39eb50522dae5ff7ecb9a46efd288d  0x70874dd705e6e20683de30292dbe3329eda9983658  -0xfef7c9f41fbefc5e30ee6294edb6f664587148bb06dbb26b9ea1168ed5fe84bbb3089c4336
40   ABD   row 40    0x3804b48dfef31817da90ba332ea9df194ba5307ba1  0x70874dd705b4e333a75df0777d3dcd01a21ddef869  -0xfef7c9f41f4db9563857cbb8ce2a010b00963faf33123b26261ea8b7793eadab099e45514c
41   ABD   row 41    0x466c6d0ef46d7985308a054ba13a7a111d7fb69bc8  0x77ca652b16549c8b071d7bba92ca2914fce1048802  -0xd512fd93dba04164ba13dea1a63babb939ff645c2f5502289e1b9c6dfbda0fdb4fefc20000
42   ABD   row 42    0x466c6d0ef46de40e7f21d5eeb713f5f45d2431ed90  0x77ca652b1654b4a76df0d9efb598759fa0a7e9e229  -0xd512fd93db9ec47b3d457abaef38e5707ecb12465e05d4bd112708f1848e29bdcfdd010000
43   ABD   row 43    0x466c6d0ef46daec9d81c661263c6f2bf098c337d24  0x77ca652b1654a89939fec010552cdd987dd306483c  -0xd512fd93db9f82effc823a26c9b012db3620092b56d81ebc443ab9a1c6b11b722b52330000
44   ABD   row 44    0x466c68a82d9cba772344243887fd4063f18d557af6  0x77ca6dae700116131f6446cbf469df0b68a268f82a  -0xd512f042abc9039643410aa8f2c4055ddebba42062bf7b457fd9ce3437fd6c8e2d394f0000
45   ABD   row 45    0x466c64668101606a5b09d351fc1bbb27c7dd6f3051  0x77ca6b7b0cccdb58a6f8c0d2bc8bb4fb04b43a127f  -0xd51301580dd924a6364563ffa1ec60eaafd86389f6eb0a69608bcf95daf9c7c14b34230000
46   ABD   row 46    0x466c66875751419ce2b5e3b0b5f93edd1f1a42a819  0x77ca6c94be62b4e922353b3f7f68c8ec2c9550b0bd  -0xd512f8cd5cd7c0d48b4667eb18461b82ded9c61d9af3c56c42ba823c905dc843e4f5f50000
47   ABD   row 47    0x3834edb0b4e66118d9d2cbfcdfe1603c3b9e843116  0x70fbf037f5dcb231531bffd602f66c9145774ad1a1  -0xfffffcb4b65709862fd96e1d0660182e7f9449ed5834d65d4a3509e65c89e5ca72cba80000
48   ABD   row 48    0x3834edb0b4e66118d9d2d40b5414837f42e74496bb  0x70fbf037f5dcb231531bf225cf7ad4971fb58e5131  -0xfffffcb4b65709862fd981ce4b81ed27aaebccac29c35715fd3a7e6f1cf89fc1e520cc0000
49   ABD   row 49    0x3834edb0b4e66118d9d2d00419faf1ae0512c21eb8  0x70fbf037f5dcb231531bf8fde938a0621843b4ad05  -0xfffffcb4b65709862fd977f5a8f1037de7aa48eb35e37f31cb80f0a3cdc0a69b6462020000
50   ABD   row 50    0x3834eda9ae48ab023cf8f8ae29ef65933a83c809c1  0x70fbf049d65eab32977dab376c5409ccd5a2d2a60d  -0xfffffc94b65772ef6524f1f1c75d9dbd8ba95406d04471616536f799986831190d91c20000
51   ABD   row 51    0x3834eda99c68290b7754643929946a261a59fbe674  0x70fbf049cf580d7d62d29df6910f33fe606a95aa78  -0xfffffc94e800314d633edfb6a7a8a3c6031a199ed193d428d42d7e24c7eae8e1ac9fd80000
52   ABD   row 52    0x3834eda9a5586a06d96ed54117bf2506f4abe90541  0x70fbf049d2db5c57fc4dde4d74f9669a481a7af01a  -0xfffffc94cf2bd21e679d19a86564bc8fde8d7f4faf354145933bb9834ee8df1a8da5910000
53   ABD   row 53    0x3834edd1e7732144b190f582f1fea2177a4c45b38e  0x70fbefe429db78347d174442bbcbab433b82dd131b  -0xfffffd4a3a7aca8499bb9e8989dc9049baa400ad399129c63f8deb061cf0626be422ff0000
54   ABD   row 54    0x3834edd1e7732144b190f582f1febc3d34bef7b04a  0x70fbefe429db78347d174442bbcb71df7b00a8e8d9  -0xfffffd4a3a7aca8499bb9e8989dcda98147c354a54f6a80af031dd4cc76dbdbd53ea680000
55   ABD   row 55    0x3834edd1e7732144b190f582f1feaf2a57859eb1e5  0x70fbefe429db78347d174442bbcb8e915b41c2fdf7  -0xfffffd4a3a7aca8499bb9e8989dcb570e7901afbdb94952278a57e99ae70bb88b1653f0000
56   ABD   row 56    0x3834edd1eea07f0085f62af47b7dcdb19b650ebe0a  0x70fbefe42d209826bf92c00499346517e02c15e0fa  -0xfffffd4a2539adf89f0046ad97ce6c860cc8e34af9ee482dee94018dbe16a1267514be0000
57   ABD   row 57    0x3834edd1eea07f008524e2f7eb4792bf69324de9b6  0x70fbefe42d209826c15e17738d6806bccf38c6a961  -0xfffffd4a2539adf89c75a2fe8ffc186b9671d05dd38e4432c4e7e6f205702241ad19d50000
58   ABD   row 58    0x3834edd1eea07f00858d86f63362b03882439bbd42  0x70fbefe42d209826c0786bbc134e35ea57aec0b58f  -0xfffffd4a2539adf89dbaf4d613e54278d1b541c07362f14033d336a8437b5280e1f2450000
59   ABD   row 59    0x380ee94703166d49a94734b6cd43c2461129b5c075  0x7174583d5ba6e6b2e4f56188c103b5e1c6c3ecc03c  -0xff1794814290eed5888640469a1a733d8ca339839b608d7a25c312f85ed574406eaa780000
60   ABD   row 60    0x380ee94702cf2775c7f50128498d5c987c3e4087a2  0x7174583d5b8adf3e4173e823912766d44efe387885  -0xff17948143588e94ee73837a8d9f271a8d310c3dc7a67d2b24c093326528056db57aa10000
61   ABD   row 61    0x380ee94702f2ca5fb89e1cb1121941251b953bc931  0x7174583d5b98e2f89334a05dcd1bf0239c9fbf0408  -0xff17948142f4beb53b7ce9e1644cb9904f8eeeee7c1901a3ff53bb3ffcacf45c58c4240000
62   ABD   row 62    0x380eecc7f10c0bb0448299f79ea503a93514eb8097  0x71744f54a40af94f6512596ad8ac4f272a3901c5c8  -0xff17a472b5c5cdead82e268c9c4c27f06a01cd04493e1246005a6a965a2b5faadf11910000
63   ABD   row 63    0x380eecc7f10c0bcbbac5787bdd03c9e57971cb01ce  0x71744f54a40af9561c17aa96dc821aa0bd0cd2d9d2  -0xff17a472b5c5cda818055635b4c291f6ea7a42045b3a6911f29eb36b55b43f6e758a610000
64   ABD   row 64    0x380eecc7f10c0bbdffa40939beb5b1f1b8a19e60f7  0x71744f54a40af952c0950200d85906cdcfd4f0b662  -0xff17a472b5c5cdc97819be612c8bd0af52dd5211bfb45e27e28971e07f1507c28a195c0000
65   ABD   row 65    0x380ef130eb5a15066aba47b1a3a1e4a1c4aa907469  0x717446cd078ffe154afc0f911a5930a156665d383c  -0xff17b1ca90961f5858ff845fc53da72abedf2fe940d7f97d900fbb8f2d90bcd0a913af0000
66   ABD   row 66    0x380ef130eb5a14e6b0a92bafc44d714e3c458abc7d  0x717446cd078ffe0c5f7997607a3c5e4f88177a821a  -0xff17b1ca90961fa86fb91f02db3026602874730defb4e4bcc725f87a7ec052a9c5fcfa0000
67   ABD   row 67    0x380ef130eb5a14f68db1b9b0a5bad0afc47ff4aeb0  0x717446cd078ffe10d53ad378c339099f2fdf3b255b  -0xff17b1ca90961f80645c51b17bd628aa8007f70d5f482a41e78473a34ab76b9ecb819c0000
68   ABD   row 68    0x380ef218f7f90fa3a8416250031439c448ee2dc18c  0x7174472e22287665f1da9ccfe9d682cd9ebce44d50  -0xff17af30f9a464934b045ed47e47a425abc3cb80b8c0dad7c1f50092a91c6aa18749e00000
69   ABD   row 69    0x380ef218f7fc1897f587b91cc32a66b76f5615c052  0x7174472e2221360a598e7b53e4befb8ddd3a46b3f8  -0xff17af30f9b10896bfe2c587d0d4da5fd7163336169ae956ab2eccbeec8011db496cd00000
70   ABD   row 70    0x380ef218f7fa941dcee48d436c8e0f842b71c5b45f  0x7174472e2224d63825b48bdd59ae24266b1a48195c  -0xff17af30f9aab695057393830a50adaf11941577ae344b1376f25a3123192ad90627a80000
71   -     C         0x1000000000000000000000000000000000000000000 0x1000000000000000000000000000000000000000000 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000
72   BCD   row 3     0x8f041090736e2d603b232e553a8689d31a1fdacbc5  0xc7cb130e33da27fbe8af074f4f30f1dcf6f36b97fe  0x56ce239ea748555c23d235a489b77bb011134663c3000000000000000000000000000000000000
73   BCD   row 4     0x8f041118026f302083a88b337826512d78b2c01774  0xc7cb12394fec16c55c41af156f888d2a83434c5183  0x56ce2351538b6253f88de2ab73ddcc739a75d10664898d8b3449b56c9534be14eb9f03847ce1f5
74   BCD   row 5     0x8f041118e3f612010f3d991fd1105df4dda0a44656  0xc7cb1237c11dbd65ca9d5bb2b2edde06f38162ee5a  0x56ce2350a645e9d4f01e64d376cf02bb96934c6895434b3e38b817856b088c246e87a3e051b27b
75   BCD   row 6     0x8f041118e3f612009eb2a62661853e077578fe5f20  0xc7cb1237c11dbd6691a0a2da83747403e57eb65f37  0x56ce2350a645e9d54695ba01d8f8965d18b89619d8aff28b51b7b33472c9c186a52f064a0dd06b
76   BCD   row 7     0x8f78a407d427462dfc64061dc6107b07caf35a8c4b  0xc7fb647b929dc07c9962bd66c4d558f6d306d05e90  0x5773098b7ccd253c80fdd9c2adbd962056045d859833456675b8f3f73e8a0b149c16a51489424c
77   BCD   row 8     0x8f78e4f4f5937d0e43934f09f6d3963cb90c538c34  0xc7fb3be4db14dbd5c6d503f239c8e945e06eb55951  0x577321e279cac3cb7163fc96a449fabd5cbbcd2883165cb8b85dddf7a3fc3811c6c3234a5ada10
78   BCD   row 9     0x8f78ab20852f23f94012f229c0bacf6d907e641b55  0xc7fb67f1b6a8251993a650623bdc298d913abd2762  0x5773141a61f3a06d8c056267bfc8ee78a844b5941eb3faf0f94065ecfd98c75cdb943538835b63
79   BCD   row 10    0x8f78ab20852f23f94012f229c0bacf6d907e641b55  0xc7fb57f1b6a8251993a650623bdc298d913abd2762  0x5773041a61f3ac9823b36c0f8d586ab7f50e41adf3afd77784d84925a4a7192dc8b8a90d855b63
80   BCD   row 11    0x8879d037512d9047adf18da148e543463e56084a48  0xb97056b66fc273d8020cf2c697a57d12cf2badf37f  0x41e9516ffcbdbf1b953274bc2ccfa57c694ec4bb599143e5ebd07dc75de971a79bb45e62bc0000
81   BCD   row 12    0x88359ac79881846cb11619fb5f66bc1647027960c3  0xb99392f40f1f2ba1eece6c2c652d40d9edf2eb29ca  0x41c858a8aa2cd32732b7469c8d19973a80b960cdb9a64144ae78238689c81546571e870ccd0000
82   BCD   row 13    0x88359ad4e9abf4523d795b6fabdca3802ff8916799  0xb99392f10b92797e3eef8fbc173b63acba2d0c0e74  0x41c858b2f7aa922ea5e087cee6bbba0253530913da32de978c7b14fff9f3c904e1f11c468c0000
83   BCD   row 14    0x8f04101bf04be4cdcef3c33bd01d3ee3ed1b74bd69  0xc7cb122e51f435eb87e14c5be82eccf7e7d99457a1  0x56ce224a44f53640487d96325058df5410ca2b41d2fdf6917ac9e0ad110ff350f290964d6a0000
84   BCD   row 15    0x8f040fc80a230d5b0b4aece9dc815c3ea3654cc758  0xc7cb124f4b1931658a50702ab7f72a1ec55352d2e1  0x56ce22175887886af1ba031c80a4febe11096b55e22df912a9001aecb5ba09b15773196d660000
85   BCD   row 16    0x8f040fc80a234dceace8ecf9054b4f1aeac19fe25e  0xc7cb124f4b199ee72637e8939ae959d6462c83ede7  0x56ce22175888365ec99aa593aaa3864ec84c6018dd07bebca613b12df2cdc9c71ddbc1d2ff0000
86   BCD   row 17    0x8f04101bd62487cb68c3014a9237b4e1fd37ee9852  0xc7cb122e188cdebb150b49fad9d70f27c7e237a070  0x56ce2249f1672c0bb34a5b7d70cc4d76e622b20baeb370d24934455512614889bae51433db0000
87   BCD   row 18    0x8f04101bd62487cb82e8bbbd4abd5ab58dbd33f70c  0xc7cb122e188cdebb4e6f0a7d1c59685d9898566fa8  0x56ce2249f1672c0c06d32c7ec88d0ebc555ce8d16a24818937346c064106fd8a49f86032a20000
88   BCD   row 19    0x8e8bb9a4144d95e525d0a98b39ac49a8578799e20a  0xc7f10fb2e24a6ec8f3dce27bdd2611c6ca68319318  0x567bca3f42137ff9a96745f74938decf046f6989a351fc9ad8384cabe24e7030583131998d0000
89   BCD   row 20    0x8e8b79bed637fe3081de85766ba9c8aeafa74289dc  0xc7f120a619964c49abf2e9ebe9cdc14ca3fdde5bb1  0x567b9b4dbc80592533530b02325c3ecd7dbbe8daabca27a1d1a2158e81ad7ccff4fefb90220000
90   BCD   row 21    0x8e8bb0ab5f63cf3a5f495aa529e0156d54831c53ba  0xc7f113380e1d139bad1e58bfeb017de04ac22a57c7  0x567bc4cbc90e25fdf1d4bafe09f1a0e93bd5f13cb8856cdfb7b349b1aa7a85df779acd14530000
91   BCD   row 22    0x8e8bb932fc67444d384dd58442ba29fba8b780391b  0xc7f10ecf13887a97d45bd8e0ba2de75aa293574a82  0x567bc8ea5e25266722e1805d4c3d746cb28ac66ccd20df979b265adc7ef485de5036eb17170000
92   BCD   row 23    0x8f041118e3f612009eb2a6266f8f8ca7cfab24ab4c  0xc7cb1237c11dbd6691a0a2da6aa087cfde0721a3a9  0x56ce2350a645e9d54695ba01ce2f18996b4db3b905c8b473857c51fe0a1b11999f700ae7d8ac2e
93   BCD   row 24    0x8f041118e3f612009eb2a6266f8f5ae6fde136bea5  0xc7cb1237c11dbd6691a0a2da6aa06bad2148c9436e  0x56ce2350a645e9d54695ba01ce2ecab575b6466996bf8ae9ceabccb1fbd1bd06489da652bcff1e
94   BCD   row 25    0x8f041118e3f612009eb2a6266f8f73c766c62db4f7  0xc7cb1237c11dbd6691a0a2da6aa079be7fa7f5738d  0x56ce2350a645e9d54695ba01ce2ef1a77081fd114e441c612ba4b6c7a53476b3b8b1335041480d
95   BCD   row 26    0x8f04111900350dba65b521a62bc0265fdb670d2e14  0xc7cb12378f2af8d8a1593380f7f930e3314baa21ec  0x56ce2350909261011d043f8c92277f648d99f30a1f6c61e43d1c5ff0a433878ef386aa521ce1b3
96   BCD   row 27    0x8f04111900350dba6bf37a37e8397e26a07ff647f9  0xc7cb12378f2af8d8a4e112f82ff788755e0507b274  0x56ce23509092610126ca84e7844720011d26afc085f073a4938331c1d3d516469a30a2f416ab39
97   BCD   row 28    0x8f04111900350dba68d44def09fcd2433def8aa390  0xc7cb12378f2af8d8a31d233c93f85cac47af5beea8  0x56ce23509092610121e7623a0b374fb2d5635d49582e754204d202c55df5b980c0f70fc008ba9a
98   BCD   row 29    0x8f78b228fa7d1b9f3522564ac6548475d78ce0bf09  0xc7fb6b72002909ab9b30acc339dbc23cd32add4320  0x57731ea330b1fa43c319632602263adbf1864b461f8476bf963da0ecbe9685f9990e3750391edb
99   BCD   row 30    0x8f78b228fa611954ee2278e085dcfd7e55da8c6bda  0xc7fb6b7200614d5286b37535fcd2f1090857d0e2a3  0x57731ea330ce3b6122d4cad4baab22f82cfc0a4eccf74e7b5eafdb5ccf9cd4a492428f741e0515
100  BCD   row 31    0x8f78b228fa6f1a7a11a2640d5c86cbe711641e377a  0xc7fb6b7200452b7f10f20f3effed7ee24fdd822d6b  0x57731ea330c01ad272f711b7716bf18492c2db7b0268d3ef789e455e343e7cd223dc2e38a5d61f
101  BCD   row 32    0x8f78ab2088cc6af86cf33a83fb4523e310f0ac4fce  0xc7fb67f1b3e7575ce8ee09308a1ae5d961bf3b4a0b  0x5773141a62d021e06f561a3c41efa52091322111dbc8a6202d610f99cd7d219e561a6fac4e204d
102  BCD   row 33    0x8f78ab2088cc6ae26686d1463eeea4f9540c9e8c4e  0xc7fb67f1b3e7573ffeb7a5a779adfab4cf525e7124  0x5773141a62d021ad7e8165a7e417c7001a5e0242fda530c9a02cf017a847ce929dd0dad674b1d2
103  BCD   row 34    0x8f78ab2088cc6aed69bd05e516012fc90dbf38150e  0xc7fb67f1b3e7574e73d2d76bfe6e4efd81b6f26d7d  0x5773141a62d021c6f6ebbff20874d00d593d9bbb4f5a0d97f50b65911e16b1b87b6bc2ea88ad29
104  BCD   row 35    0x8f78ab2088cc6af86cf33a83fb4523e310f0ac4fce  0xc7fb57f1b4e7576ce8ee09308a1ae5d961bf3b4a0b  0x5773041a63d02e1b06417a631b1ee36a6c6b43c7c345730fb38bc06643bc520063d110367ef8eb
105  BCD   row 36    0x8f78ab2088cc6b06736023c1ce10bdfe925aafbb4c  0xc7fb57f1b4e75789d3246cb991849aa955484f9cb1  0x5773041a63d02e45f7048cf53a650a26435b5fcd2a34d5f287146085d1b64b1b7fda6d9e22ece4
106  BCD   row 37    0x8f78ab2088cc6aff7029af22e2e4c3c78871511423  0xc7fb57f1b4e7577b5e093af510f237aef5c41449be  0x5773041a63d02e307ea303ac2c1e3d0795a65261261239381b0a3f5dad7dbf72218b141ce6a099
107  BCD   row 38    0x8f78b228fa7d1b9f3522564ac6548475d78ce0bf09  0xc7fb4b72012909bb9b30acc339dbc23cd32add4320  0x5772fea331b2067e5a04c34cdb557925ccbf6dfc070143aee4cb970b2a812323ebd8df135e1edb
108  BCD   row 39    0x8f78b228fa191df97c21cfd6d241ccd6125667c9a8  0xc7fb4b7200f0c614afadd251a00813465b9102d773  0x5772fea33115c44f2f71713a0fb4f2657783122fd244f9244d94615ee9712a017b444cf763bcca
109  BCD   row 40    0x8f78b228fa4b1ccc58a20f8882c232fe5de2210797  0xc7fb4b72010ce7e8256f45ccd15620e6b45acf845f  0x5772fea33163e566c4bb1cfd885f85bb1131eff5b650ccedc4d9d9e1574886c15254f661baaeb4
110  BCD   row 41    0x88359ad4e9ab6374f8e284456d35d6eb031efb77fe  0xb99392f10b92867acf75fab45ec585eee280496438  0x41c858b2f7aa0e4f86f3c4e5ed59b69e39e60adcd1a3d0aafdd761e463920425f024b0103e0000
111  BCD   row 42    0x88359ad4e9ab4b58920f26104a678a605f58161dd7  0xb99392f10b921bf180de2a1148ec0a0ba2dbce1270  0x41c858b2f7a98bab4e7212dc1898a5331cc3656534b9a1fa2b42eed8f70e7b71d6423022ff0000
112  BCD   row 43    0x88359ad4e9ab5766c6013fefaad32267822cf9b7c4  0xb99392f10b92513627e399ed9c390d40f673cc82dc  0x41c858b2f7a9ccfd6af4dd5b0ce565f865c5901a96d4a927e143bbc5465e394ee48dd4adcd0000
113  BCD   row 44    0x883592518ffee9ece09bb9340b9620f4975d9707d6  0xb9939757d2634588dcbbdbc77802bf9c0e72aa850a  0x41c85496721f83acb9c151ba78efedcca07262d13bdf9d4084ba802631cbc8029371d2c6b10000
114  BCD   row 45    0x88359484f33324a759073f2d43744b04fb4bc5ed81  0xb9939b997efe9f95a4f62cae03e444d8382290cfaf  0x41c85b0b70d9b663d9573595e358edf0d283a6e4cc760914f5969f74306a2506383eb4cbdd0000
115  BCD   row 46    0x8835936b419d4b16ddcac4c080973713d36aaf4f43  0xb9939978a8aebe631d4a1c4f4a06c122e0e5bd57e7  0x41c857d0f17eaca23a4055c962b2dff098cd8dcd63e2650c3a93bd457dc36fa237bc1b0a0b0000
116  BCD   row 47    0x8f040fc80a234dceace40029fd09936eba88b52e5f  0xc7cb124f4b199ee7262d3403201e9fc3c4617bceea  0x56ce22175888365ec98b0453af0b2cd266bbb168ff12a7cb29a2b5caf619a3761a358d34580000
117  BCD   row 48    0x8f040fc80a234dceace40dda30852b68e04a71aecf  0xc7cb124f4b199ee7262d2bf4abeb7c80bd18bb6945  0x56ce22175888365ec98b09f55aa25c67b03b822c4753d63ca8ea02c58190e307603e1adf340000
118  BCD   row 49    0x8f040fc80a234dceace4070216c75f9de7bc4b52fb  0xc7cb124f4b199ee7262d2ffbe6050e51faed3de148  0x56ce22175888365ec98b072484d6c4fedf2ba189fa14ca1c80ce347f0f5c323f59649b9dfe0000
119  BCD   row 50    0x8f040fb629a154cd688254c893abf6332a5d2d59f3  0xc7cb125651b754fdc3070751d6109a6cc57c37f63f  0x56ce220c7ec3f373b899f6f577cac942521bd9a6ddf92fbb8e9e9ac908666797cee6f26e3e0000
120  BCD   row 51    0x8f040fb630a7f2829d2d62096ef0cc019f956a5588  0xc7cb12566397d6f488ab9bc6d66b95d9e5a604198c  0x56ce220c97aae176f48b9a9165a5ba32e1756b54fa612e6c2bd72bd281db3815171e5360280000
121  BCD   row 52    0x8f040fb62d24a3a803b221b28b069965b7e5850fe6  0xc7cb12565aa795f926912abee840daf90b5416fabf  0x56ce220c8b376a755824e4d4599f0efa06a9bd7d25b050cabeba6cc4467cb11720e5725a6f0000
122  BCD   row 53    0x8f04101bd62487cb82e8bbbd443454bcc47d22ece5  0xc7cb122e188cdebb4e6f0a7d0e015de885b3ba4c72  0x56ce2249f1672c0c06d32c7eb3ac28c8b9e722955652c66ed639c07214f9e30f9d941bdd010000
123  BCD   row 54    0x8f04101bd62487cb82e8bbbd44348e2084ff571727  0xc7cb122e188cdebb4e6f0a7d0e0143c2cb41084fb6  0x56ce2249f1672c0c06d32c7eb3ac480675a84aeaa7b5ab0957f50fce22b338924242ac15980000
124  BCD   row 55    0x8f04101bd62487cb82e8bbbd4434716ea4be3d0209  0xc7cb122e188cdebb4e6f0a7d0e0150d5a87a614e1b  0x56ce2249f1672c0c06d32c7eb3ac386797c7b6c00904246b6add875a8166518f44774e9ac10000
125  BCD   row 56    0x8f04101bd2df67d9406d3ffb66cb9ae81fd3ea1f06  0xc7cb122e115f80ff7a09d50b8482324e649af141f6  0x56ce2249e6f4c39f0c7e7606a4a0356817e8ce9818b50611b7d2116bfe7241e95ed98aeb420000
126  BCD   row 57    0x8f04101bd2df67d93ea1e88c7297f94330c739569f  0xc7cb122e115f80ff7adb1d0814b86d4096cdb2164a  0x56ce2249e6f4c39f0b84691ee451d687af2954fb18a22c71bbcd3b18190dfa8fddbe52e62b0000
127  BCD   row 58    0x8f04101bd2df67d93f879443ecb1ca15a8513f4a71  0xc7cb122e115f80ff7a727909cc9d4fc77dbc6442be  0x56ce2249e6f4c39f0c016f92c47905f7e394d1d7ed3f8c9d0ebfcc2cc957bc84ad7f1e0dbb0000
128  BCD   row 59    0x8e8ba7c2a459194d1b0a9e773efc4a1e393c133fc4  0xc7f116b8fce992b656b8cb4932bc3db9eed64a3f8b  0x567bbf640cc1697282ede13a3171edbdb4d4d0dc157c649f7285da3ced07a12a8bbf9155880000
129  BCD   row 60    0x8e8ba7c2a47520c1be8c17dc6ed8992bb101c7877b  0xc7f116b8fd30d88a380afed7b672a36783c1bf785e  0x567bbf640d24b5f368022840a1d0aef40da8f9ceccc2385982d4db3f6ccd9ad7fa924a855f0000
130  BCD   row 61    0x8e8ba7c2a4671d076ccb5fa232e40fdc636040fbf8  0xc7f116b8fd0d35a04761e34eede6bedae46ac436cf  0x567bbf640cf30fb2f578077436e96a6a8e3ab5a3d81183e6fe5c00ac44c003530ba3a73bdc0000
131  BCD   row 62    0x8e8bb0ab5bf506b09aeda6952753b0d8d5c6fe3a38  0xc7f113380ef3f44fbb7d6608615afc56caeb147f69  0x567bc4cbc676453a8880346f622210e378c1a8b7d3fbb6c1edb9ffa59569a5d4a05520ee6f0000
132  BCD   row 63    0x8e8bb0ab5bf506a9e3e85569237de55f42f32d262e  0xc7f113380ef3f434453a878422fc361a868e34fe32  0x567bc4cbc67645185b7ac4e7f04466b7378a77aa1dfba4c596ee0d614c94aa4bc0918a759f0000
133  BCD   row 64    0x8e8bb0ab5bf506ad3f6afdff27a6f932302b0f499e  0xc7f113380ef3f442005bf6c6414a4e0e475e619f09  0x567bc4cbc676452971fd7cabaa901ab4a6da1e0b54ee404ba1d81d768e1f80eaf83d75e6a40000
134  BCD   row 65    0x8e8bb932f87001eab503f06ee5a6cf5ea999a2c7c4  0xc7f10ecf14a5eaf99545b84e5c5e1b5e3b556f8b97  0x567bc8ea5b4b5c4e2af14fbdbda5257f3dc453742b16bf2806826ff04470d26f432f56ec510000
135  BCD   row 66    0x8e8bb932f87001f3a086689f85c3a1b077e8857de6  0xc7f10ecf14a5eb194f56d4503bb28eb1c3ba754383  0x567bc8ea5b4b5c76d034cd36a27355321542d24cf5f2104b1b4338da0785813fad563a03060000
136  BCD   row 67    0x8e8bb932f87001ef2ac52c873cc6f660d020c4daa5  0xc7f10ecf14a5eb09724e464f5a452f503b800b5150  0x567bc8ea5b4b5c627d930e7a455aa9dae2f65023fdf2a0b7d5be187b8c5cb5489461347e640000
137  BCD   row 68    0x8e8bb8d1ddd7899a0e25633016297d3261431bb2b0  0xc7f10de70806f05c57be9daffcebc63bb711d23e74  0x567bc7a136ad80520150b5dbb440c526742f422d587f473f25283e0aff6d56e3955e78b6200000
138  BCD   row 69    0x8e8bb8d1dddec9f5a67184ac1b41047222c5b94c08  0xc7f10de70803e7680a7846e33cd5994890a9ea3fae  0x567bc7a136b1b7aca8530bac928ecce5d90fcc7582c9e96516a954d13341137fee24b693300000
139  BCD   row 70    0x8e8bb8d1dddb29c7da4b7422a651dbd994e5b7e6a4  0xc7f10de708056be2311b72bc9371f07bd48e3a4ba1  0x567bc7a136af9bff54d1e16ba640c204bbc4e09e2f8851cbb4ec890da5cedce6d526f9d8580000
140  ABC   row 3     0xc7cb130e33da27fbe8af074f4f30f1dcf6f36b97fe  0x70fbef6f8c91d29fc4dcd1aac579762ce5e025343b  0x70fcef6f8c91d29fc4dcd1aac579762ce5e025343b000000000000000000000000000000000000
141  ABC   row 4     0xc7cb12394fec16c55c41af156f888d2a83434c5183  0x70fbeee7fd90cfdf7c5774cc87d9aed2874d3fe88c  0x70fceee7fc60b47163b3cc69fbaac0b6e8cd7b4b1e767274cbb64a936acb41eb1460fc7b831e0b
142  ABC   row 5     0xc7cb1237c11dbd65ca9d5bb2b2edde06f38162ee5a  0x70fbeee71c09edfef0c266e02eefa20b225f5bb9aa  0x70fceee71ad7d390da7ef6df3c1edb4b5cee1685c4bcb4c1c747e87a94f773db91785c1fae4d85
143  ABC   row 6     0xc7cb1237c11dbd6691a0a2da83747403e57eb65f37  0x70fbeee71c09edff614d59d99e7ac1f88a8701a0e0  0x70fceee71ad7d3914b0ae8d8aa7bdda6ccc620455e500d74ae484ccb8d363e795ad0f9b5f22f95
144  ABC   row 7     0xc7fb647b929dc07c9962bd66c4d558f6d306d05e90  0x70875bf82bd8b9d2039bf9e239ef84f8350ca573b5  0x70885af015d09b401864e3a41717c2d67d0272d8f7ccba998a470c08c175f4eb63e95aeb76bdb4
145  ABC   row 8     0xc7fb3be4db14dbd5c6d503f239c8e945e06eb55951  0x70871b0b0a6c82f1bc6cb0f6092c69c346f3ac73cc  0x70881a02614a180a5571075b957eee8883b2e830cde9a34747a222085c03c7ee393cdcb5a525f0
146  ABC   row 9     0xc7fb67f1b6a8251993a650623bdc298d913abd2762  0x708754df7ad0dc06bfed0dd63f4530926f819be4ab  0x708853d754b484ac07a0edfa7c133b14e8f60793434c050f06bf9a13026738a3246bcac77ca49d
147  ABC   row 10    0xc7fb57f1b6a8251993a650623bdc298d913abd2762  0x708754df7ad0dc06bfed0dd63f4530926f819be4ab  0x708853d754b478816ff2e452ae83bed59c2c7b796e5028887b27b6da5b58e6d2374756f27aa49d
148  ABC   row 11    0xb97056b66fc273d8020cf2c697a57d12cf2badf37f  0x77862fc8aed26fb8520e725eb71abcb9c1a9f7b5b8  0x778705467304b4bc6cda7e0a6ad5d79665dce938256ebc1a142f8238a2168e58644ba19d440000
149  ABC   row 12    0xb99392f40f1f2ba1eece6c2c652d40d9edf2eb29ca  0x77ca6538677e7b934ee9e604a09943e9b8fd869f3d  0x77cb3a4b64f2587abc17258fd813a99f6d398a5c1059bebb5187dc797637eab9a8e178f3330000
150  ABC   row 13    0xb99392f10b92797e3eef8fbc173b63acba2d0c0e74  0x77ca652b16540badc286a49054235c7fd0076e9867  0x77cb3a3e13e7e74f990f07ed307fa9aa66da02fa99cd21687384eb00060c36fb1e0ee3b9740000
151  ABC   row 14    0xc7cb122e51f435eb87e14c5be82eccf7e7d99457a1  0x70fbefe40fb41b32310c3cc42fe2c11c12e48b4297  0x70fcefe40cfeffab3f63b62997d5eda3d70f6915ce02096e85361f52eef00caf0d6f69b2960000
152  ABC   row 15    0xc7cb124f4b1931658a50702ab7f72a1ec55352d2e1  0x70fbf037f5dcf2a4f4b51316237ea3c15c9ab338a8  0x70fcf037f291a8fa98966d0e37522b60b449e77cfed206ed56ffe5134a45f64ea88ce6929a0000
153  ABC   row 16    0xc7cb124f4b199ee72637e8939ae959d6462c83ede7  0x70fbf037f5dcb23153171306fab4b0e5153e601da2  0x70fcf037f29168885c9d42fff045d3877de023d509f8414359ec4ed20d323638e2243e2d010000
154  ABC   row 17    0xc7cb122e188cdebb150b49fad9d70f27c7e237a070  0x70fbefe429db7834973cfeb56dc84b1e02c81167ae  0x70fcefe42725b2af61c0ee7d690ac1b0e1bf8594c14c8f2db6cbbaaaed9eb776451aebcc250000
155  ABC   row 18    0xc7cb122e188cdebb4e6f0a7d1c59685d9898566fa8  0x70fbefe429db78347d174442b542a54a7242cc08f4  0x70fcefe42725b2af479bddfe53cc59a1433b6d9e3ddb7e76c8cb93f9bef90275b6079fcd5e0000
156  ABC   row 19    0xc7f10fb2e24a6ec8f3dce27bdd2611c6ca68319318  0x7174465bebb26a1ada2f5674c653b657a878661df6  0x71754573a036eecf4a759c8493ed32f7c5f8c80974ae036527c7b3541db18fcfa7cece66730000
157  ABC   row 20    0xc7f120a619964c49abf2e9ebe9cdc14ca3fdde5bb1  0x7174864129c801cf7e217a89945637515058bd7624  0x717585585d15f324789fdee9b771827f2641f5810535d85e2e5dea717e5283300b01046fde0000
158  ABC   row 21    0xc7f113380e1d139bad1e58bfeb017de04ac22a57c7  0x71744f54a09c30c5a0b6a55ad61fea92ab7ce3ac46  0x71754e6c450eed9dbb499dc1e10fdcf70eec391b0e7a9320484cb64e55857a20886532ebad0000
159  ABC   row 22    0xc7f10ecf13887a97d45bd8e0ba2de75aa293574a82  0x717446cd0398bbb2c7b22a7bbd45d60457487fc6e5  0x717545e4b5635430b17a58836df072edf00890ddb4df206864d9a523810b7a21afc914e8e90000
160  ABC   row 23    0xc7cb1237c11dbd6691a0a2da6aa087cfde0721a3a9  0x70fbeee71c09edff614d59d9907073583054db54b4  0x70fceee71ad7d3914b0ae8d89c716f3672b96deaa3374b8c7a83ae01f5e4ee66608ff5182753d2
161  ABC   row 24    0xc7cb1237c11dbd6691a0a2da6aa06bad2148c9436e  0x70fbeee71c09edff614d59d99070a519021ec9415b  0x70fceee71ad7d3914b0ae8d89c71a0f7ab9282d9d74075163154334e042e42f9b76259ad4300e2
162  ABC   row 25    0xc7cb1237c11dbd6691a0a2da6aa079be7fa7f5738d  0x70fbeee71c09edff614d59d990708c389939d24b09  0x70fceee71ad7d3914b0ae8d89c7188170f25f8623ebbe39ed45b49385acb894c474eccafbeb7f3
163  ABC   row 26    0xc7cb12378f2af8d8a1593380f7f930e3314baa21ec  0x70fbeee6ffcaf2459a4ade59d43fd9a02498f2d1ec  0x70fceee6fe9897d78454f3f465d1b17ea3b1b717cc939e1bc2e3a00f5bcc78710c7955ade31e4d
164  ABC   row 27    0xc7cb12378f2af8d8a4e112f82ff788755e0507b274  0x70fbeee6ffcaf245940c85c817c681d95f8009b807  0x70fceee6fe9897d77e168e10abb0687440de57f1ee0f8c5b6c7cce3e2c2ae9b965cf5d0be954c7
165  ABC   row 28    0xc7cb12378f2af8d8a31d233c93f85cac47af5beea8  0x70fbeee6ffcaf245972bb210f6032dbcc210755c70  0x70fceee6fe9897d78135c10288c10cf9724bfea54fd18abdfb2dfd3aa20a467f3f08f03ff74566
166  ABC   row 29    0xc7fb6b72002909ab9b30acc339dbc23cd32add4320  0x70874dd70582e460cadda9b539ab7b8a28731f40f7  0x70884ccecf770f67d817499d37b58760e1a491fd007b894069c25f1341697a0666f1c8afc6e125
167  ABC   row 30    0xc7fb6b7200614d5286b37535fcd2f1090857d0e2a3  0x70874dd7059ee6ab11dd871f7a230281aa25739426  0x70884ccecf9311f163deaa614227ce10db5bc693d608b184a15024a330632b5b6dbd708be1faeb
168  ABC   row 31    0xc7fb6b7200452b7f10f20f3effed7ee24fdd822d6b  0x70874dd70590e585ee5d9bf2a3793418ee9be1c886  0x70884ccecf8510ac9dfafd878e818d5dbd1aa6b268972c108761baa1cbc1832ddc23d1c75a29e1
169  ABC   row 32    0xc7fb67f1b3e7575ce8ee09308a1ae5d961bf3b4a0b  0x708754df77339507930cc57c04badc1cef0f53b032  0x708853d75117357c7997eef4482b40b8d08d1a382f3759dfd29ef0663282de61a9e59053b1dfb3
170  ABC   row 33    0xc7fb67f1b3e7573ffeb7a5a779adfab4cf525e7124  0x708754df7733951d99792eb9c1115b06abf36173b2  0x708853d75117359280363fff959633b4b4f45c2e265acf365fd30fe857b8316d622f25298b4e2e
171  ABC   row 34    0xc7fb67f1b3e7574e73d2d76bfe6e4efd81b6f26d7d  0x708754df773395129642fa1ae9fed036f240c7eaf2  0x708853d7511735877ce71779f5f97ef0287956b22da5f2680af49a6ee1e94e4784943d157752d7
172  ABC   row 35    0xc7fb57f1b4e7576ce8ee09308a1ae5d961bf3b4a0b  0x708754df77339507930cc57c04badc1cef0f53b032  0x708853d751172951e2ac8ecd6efc026ef553f78247ba8cf04c743f99bc43adff9c2eefc9810715
173  ABC   row 36    0xc7fb57f1b4e75789d3246cb991849aa955484f9cb1  0x708754df773394f98c9fdc3e31ef42016da55044b4  0x708853d751172943dc1fdfc4571f908311ecefcf86cb2a0d78eb9f7a2e49b4e480259261dd131c
174  ABC   row 37    0xc7fb57f1b4e7577b5e093af510f237aef5c41449be  0x708754df773395008fd650dd1d1b3c38778eaeebdd  0x708853d75117294adf663748e4d3faa7601dc1e897edc6c7e4f5c0a25282408dde74ebe3195f67
175  ABC   row 38    0xc7fb4b72012909bb9b30acc339dbc23cd32add4320  0x70874dd70582e460cadda9b539ab7b8a28731f40f7  0x70884ccecf77033d412be9765e864917066b6f4718febc511b3468f4d57edcdc142720eca1e125
176  ABC   row 39    0xc7fb4b7200f0c614afadd251a00813465b9102d773  0x70874dd705e6e20683de30292dbe3329eda9983658  0x70884ccecfdb01c5803c6117905320e0e40df0a7a0bb06dbb26b9ea1168ed5fe84bbb3089c4336
177  ABC   row 40    0xc7fb4b72010ce7e8256f45ccd15620e6b45acf845f  0x70874dd705b4e333a75df0777d3dcd01a21ddef869  0x70884ccecfa9028160b428cf48f69b2ba328df8ea8af33123b26261ea8b7793eadab099e45514c
178  ABC   row 41    0xb99392f10b92867acf75fab45ec585eee280496438  0x77ca652b16549c8b071d7bba92ca2914fce1048802  0x77cb3a3e13e8782b488235ce716bcf50a89a3e87665c2f5502289e1b9c6dfbda0fdb4fefc20000
179  ABC   row 42    0xb99392f10b921bf180de2a1148ec0a0ba2dbce1270  0x77ca652b1654b4a76df0d9efb598759fa0a7e9e229  0x77cb3a3e13e89046326c1735305364d8861868ad3b465e05d4bd112708f1848e29bdcfdd010000
180  ABC   row 43    0xb99392f10b92513627e399ed9c390d40f673cc82dc  0x77ca652b1654a89939fec010552cdd987dd306483c  0x77cb3a3e13e88438bceebc928f53a74890ae3c68452b56d81ebc443ab9a1c6b11b722b52330000
181  ABC   row 44    0xb9939757d2634588dcbbdbc77802bf9c0e72aa850a  0x77ca6dae700116131f6446cbf469df0b68a268f82a  0x77cb42c16043c1dc22fa8a0cff12d1cf6e0047b3ce2062bf7b457fd9ce3437fd6c8e2d394f0000
182  ABC   row 45    0xb9939b997efe9f95a4f62cae03e444d8382290cfaf  0x77ca6b7b0cccdb58a6f8c0d2bc8bb4fb04b43a127f  0x77cb408e0e24e931cb9ef718208b56e7659ee9eae289f6eb0a69608bcf95daf9c7c14b34230000
183  ABC   row 46    0xb9939978a8aebe631d4a1c4f4a06c122e0e5bd57e7  0x77ca6c94be62b4e922353b3f7f68c8ec2c9550b0bd  0x77cb41a7b73011c0e309c685e753e13248182f8a831d9af3c56c42ba823c905dc843e4f5f50000
184  ABC   row 47    0xc7cb124f4b199ee7262d3403201e9fc3c4617bceea  0x70fbf037f5dcb231531bffd602f66c9145774ad1a1  0x70fcf037f29168885ca22faf711372f15da5ca65eaed5834d65d4a3509e65c89e5ca72cba80000
185  ABC   row 48    0xc7cb124f4b199ee7262d2bf4abeb7c80bd18bb6945  0x70fbf037f5dcb231531bf225cf7ad4971fb58e5131  0x70fcf037f29168885ca221ff514920190cdd393cfdac29c35715fd3a7e6f1cf89fc1e520cc0000
186  ABC   row 49    0xc7cb124f4b199ee7262d2ffbe6050e51faed3de148  0x70fbf037f5dcb231531bf8fde938a0621843b4ad05  0x70fcf037f29168885ca228d7612e49531bc19c574deb35e37f31cb80f0a3cdc0a69b6462020000
187  ABC   row 50    0xc7cb125651b754fdc3070751d6109a6cc57c37f63f  0x70fbf049d65eab32977dab376c5409ccd5a2d2a60d  0x70fcf049d2f3618a0a6d105c5e45d12a73605e4f6106d04471616536f799986831190d91c20000
188  ABC   row 51    0xc7cb12566397d6f488ab9bc6d66b95d9e5a604198c  0x70fbf049cf580d7d62d29df6910f33fe606a95aa78  0x70fcf049cbecf57d9420013570c5dba7043098c4919ed193d428d42d7e24c7eae8e1ac9fd80000
189  ABC   row 52    0xc7cb12565aa795f926912abee840daf90b5416fabf  0x70fbf049d2db5c57fc4dde4d74f9669a481a7af01a  0x70fcf049cf702b83ce6c45ea8ea1cbff04aa597d994faf354145933bb9834ee8df1a8da5910000
190  ABC   row 53    0xc7cb122e188cdebb4e6f0a7d0e015de885b3ba4c72  0x70fbefe429db78347d174442bbcbab433b82dd131b  0x70fcefe42725b2af479bddfe5a55351fcbcc97b71bad399129c63f8deb061cf0626be422ff0000
191  ABC   row 54    0xc7cb122e188cdebb4e6f0a7d0e0143c2cb41084fb6  0x70fbefe429db78347d174442bbcb71df7b00a8e8d9  0x70fcefe42725b2af479bddfe5a54fbbc5598bd650e4a54f6a80af031dd4cc76dbdbd53ea680000
192  ABC   row 55    0xc7cb122e188cdebb4e6f0a7d0e0150d5a87a614e1b  0x70fbefe429db78347d174442bbcb8e915b41c2fdf7  0x70fcefe42725b2af479bddfe5a55186e10b2aa8e11fbdb94952278a57e99ae70bb88b1653f0000
193  ABC   row 56    0xc7cb122e115f80ff7a09d50b8482324e649af141f6  0x70fbefe42d209826bf92c00499346517e02c15e0fa  0x70fcefe42a6abd606d8b5f04dfe1fce64cb222a9dd4af9ee482dee94018dbe16a1267514be0000
194  ABC   row 57    0xc7cb122e115f80ff7adb1d0814b86d4096cdb2164a  0x70fbefe42d209826c15e17738d6806bccf38c6a961  0x70fcefe42a6abd606f56b3e9306696b8e7a45d1b315dd38e4432c4e7e6f205702241ad19d50000
195  ABC   row 58    0xc7cb122e115f80ff7a727909cc9d4fc77dbc6442be  0x70fbefe42d209826c0786bbc134e35ea57aec0b58f  0x70fcefe42a6abd606e710977082449cf9a27926ad0c07362f14033d336a8437b5280e1f2450000
196  ABC   row 59    0xc7f116b8fce992b656b8cb4932bc3db9eed64a3f8b  0x7174583d5ba6e6b2e4f56188c103b5e1c6c3ecc03c  0x71755754f0282943d3caea0f014a4ffc3a01796375839b608d7a25c312f85ed574406eaa780000
197  ABC   row 60    0xc7f116b8fd30d88a380afed7b672a36783c1bf785e  0x7174583d5b8adf3e4173e823912766d44efe387885  0x71755754f00c2296d008d69714a1f4737618c5a9913dc7a67d2b24c093326528056db57aa10000
198  ABC   row 61    0xc7f116b8fd0d35a04761e34eede6bedae46ac436cf  0x7174583d5b98e2f89334a05dcd1bf0239c9fbf0408  0x71755754f01a25ed51e9dbdab6fd547056300e92f6ee7c1901a3ff53bb3ffcacf45c58c4240000
199  ABC   row 62    0xc7f113380ef3f44fbb7d6608615afc56caeb147f69  0x71744f54a40af94f6512596ad8ac4f272a3901c5c8  0x71754e6c487daf1532fd3198ff38eb7352296bc79504493e1246005a6a965a2b5faadf11910000
200  ABC   row 63    0xc7f113380ef3f434453a878422fc361a868e34fe32  0x71744f54a40af9561c17aa96dc821aa0bd0cd2d9d2  0x71754e6c487daf1be9bfc29c32b7cf634f03bd5414045b3a6911f29eb36b55b43f6e758a610000
201  ABC   row 64    0xc7f113380ef3f442005bf6c6414a4e0e475e619f09  0x71744f54a40af952c0950200d85906cdcfd4f0b662  0x71754e6c487daf188e5e7a1a96ba3359a0844393b411bfb45e27e28971e07f1507c28a195c0000
202  ABC   row 65    0xc7f10ecf14a5eaf99545b84e5c5e1b5e3b556f8b97  0x717446cd078ffe154afc0f911a5930a156665d383c  0x717545e4b95a8eab6a5468909eb8f5defd911c176be940d7f97d900fbb8f2d90bcd0a913af0000
203  ABC   row 66    0xc7f10ecf14a5eb194f56d4503bb28eb1c3ba754383  0x717446cd078ffe0c5f7997607a3c5e4f88177a821a  0x717545e4b95a8ea27f220719993f397fae77a2f68d0defb4e4bcc725f87a7ec052a9c5fcfa0000
204  ABC   row 67    0xc7f10ecf14a5eb09724e464f5a452f503b800b5150  0x717446cd078ffe10d53ad378c339099f2fdf3b255b  0x717545e4b95a8ea6f4bb37d514ea85755889bb2d520d5f482a41e78473a34ab76b9ecb819c0000
205  ABC   row 68    0xc7f10de70806f05c57be9daffcebc63bb711d23e74  0x7174472e22287665f1da9ccfe9d682cd9ebce44d50  0x71754645d159700a566de7d448ab011542e290111b80b8c0dad7c1f50092a91c6aa18749e00000
206  ABC   row 69    0xc7f10de70803e7680a7846e33cd5994890a9ea3fae  0x7174472e2221360a598e7b53e4befb8ddd3a46b3f8  0x71754645d1522fbb62253b36aa46cc62b79a1dca2b36169ae956ab2eccbeec8011db496cd00000
207  ABC   row 70    0xc7f10de708056be2311b72bc9371f07bd48e3a4ba1  0x7174472e2224d63825b48bdd59ae24266b1a48195c  0x71754645d155cfe2dc499150ed312e7718c959ad7177ae344b1376f25a3123192ad90627a80000
208  ADC   row 3     0x70fbef6f8c91d29fc4dcd1aac579762ce5e025343b  0xc7cb130e33da27fbe8af074f4f30f1dcf6f36b97fe  0x70fcef6f8c91d29fc4dcd1aac579762ce5e025343b000000000000000000000000000000000000
209  ADC   row 4     0x70fbeee7fd90cfdf7c5774cc87d9aed2874d3fe88c  0xc7cb12394fec16c55c41af156f888d2a83434c5183  0x70fceee7fc60b47163b3cc69fbaac0b6e8cd7b4b1e767274cbb64a936acb41eb1460fc7b831e0b
210  ADC   row 5     0x70fbeee71c09edfef0c266e02eefa20b225f5bb9aa  0xc7cb1237c11dbd65ca9d5bb2b2edde06f38162ee5a  0x70fceee71ad7d390da7ef6df3c1edb4b5cee1685c4bcb4c1c747e87a94f773db91785c1fae4d85
211  ADC   row 6     0x70fbeee71c09edff614d59d99e7ac1f88a8701a0e0  0xc7cb1237c11dbd6691a0a2da83747403e57eb65f37  0x70fceee71ad7d3914b0ae8d8aa7bdda6ccc620455e500d74ae484ccb8d363e795ad0f9b5f22f95
212  ADC   row 7     0x70875bf82bd8b9d2039bf9e239ef84f8350ca573b5  0xc7fb647b929dc07c9962bd66c4d558f6d306d05e90  0x70885af015d09b401864e3a41717c2d67d0272d8f7ccba998a470c08c175f4eb63e95aeb76bdb4
213  ADC   row 8     0x70871b0b0a6c82f1bc6cb0f6092c69c346f3ac73cc  0xc7fb3be4db14dbd5c6d503f239c8e945e06eb55951  0x70881a02614a180a5571075b957eee8883b2e830cde9a34747a222085c03c7ee393cdcb5a525f0
214  ADC   row 9     0x708754df7ad0dc06bfed0dd63f4530926f819be4ab  0xc7fb67f1b6a8251993a650623bdc298d913abd2762  0x708853d754b484ac07a0edfa7c133b14e8f60793434c050f06bf9a13026738a3246bcac77ca49d
215  ADC   row 10    0x708754df7ad0dc06bfed0dd63f4530926f819be4ab  0xc7fb57f1b6a8251993a650623bdc298d913abd2762  0x708853d754b478816ff2e452ae83bed59c2c7b796e5028887b27b6da5b58e6d2374756f27aa49d
216  ADC   row 11    0x77862fc8aed26fb8520e725eb71abcb9c1a9f7b5b8  0xb97056b66fc273d8020cf2c697a57d12cf2badf37f  0x778705467304b4bc6cda7e0a6ad5d79665dce938256ebc1a142f8238a2168e58644ba19d440000
217  ADC   row 12    0x77ca6538677e7b934ee9e604a09943e9b8fd869f3d  0xb99392f40f1f2ba1eece6c2c652d40d9edf2eb29ca  0x77cb3a4b64f2587abc17258fd813a99f6d398a5c1059bebb5187dc797637eab9a8e178f3330000
218  ADC   row 13    0x77ca652b16540badc286a49054235c7fd0076e9867  0xb99392f10b92797e3eef8fbc173b63acba2d0c0e74  0x77cb3a3e13e7e74f990f07ed307fa9aa66da02fa99cd21687384eb00060c36fb1e0ee3b9740000
219  ADC   row 14    0x70fbefe40fb41b32310c3cc42fe2c11c12e48b4297  0xc7cb122e51f435eb87e14c5be82eccf7e7d99457a1  0x70fcefe40cfeffab3f63b62997d5eda3d70f6915ce02096e85361f52eef00caf0d6f69b2960000
220  ADC   row 15    0x70fbf037f5dcf2a4f4b51316237ea3c15c9ab338a8  0xc7cb124f4b1931658a50702ab7f72a1ec55352d2e1  0x70fcf037f291a8fa98966d0e37522b60b449e77cfed206ed56ffe5134a45f64ea88ce6929a0000
221  ADC   row 16    0x70fbf037f5dcb23153171306fab4b0e5153e601da2  0xc7cb124f4b199ee72637e8939ae959d6462c83ede7  0x70fcf037f29168885c9d42fff045d3877de023d509f8414359ec4ed20d323638e2243e2d010000
222  ADC   row 17    0x70fbefe429db7834973cfeb56dc84b1e02c81167ae  0xc7cb122e188cdebb150b49fad9d70f27c7e237a070  0x70fcefe42725b2af61c0ee7d690ac1b0e1bf8594c14c8f2db6cbbaaaed9eb776451aebcc250000
223  ADC   row 18    0x70fbefe429db78347d174442b542a54a7242cc08f4  0xc7cb122e188cdebb4e6f0a7d1c59685d9898566fa8  0x70fcefe42725b2af479bddfe53cc59a1433b6d9e3ddb7e76c8cb93f9bef90275b6079fcd5e0000
224  ADC   row 19    0x7174465bebb26a1ada2f5674c653b657a878661df6  0xc7f10fb2e24a6ec8f3dce27bdd2611c6ca68319318  0x71754573a036eecf4a759c8493ed32f7c5f8c80974ae036527c7b3541db18fcfa7cece66730000
225  ADC   row 20    0x7174864129c801cf7e217a89945637515058bd7624  0xc7f120a619964c49abf2e9ebe9cdc14ca3fdde5bb1  0x717585585d15f324789fdee9b771827f2641f5810535d85e2e5dea717e5283300b01046fde0000
226  ADC   row 21    0x71744f54a09c30c5a0b6a55ad61fea92ab7ce3ac46  0xc7f113380e1d139bad1e58bfeb017de04ac22a57c7  0x71754e6c450eed9dbb499dc1e10fdcf70eec391b0e7a9320484cb64e55857a20886532ebad0000
227  ADC   row 22    0x717446cd0398bbb2c7b22a7bbd45d60457487fc6e5  0xc7f10ecf13887a97d45bd8e0ba2de75aa293574a82  0x717545e4b5635430b17a58836df072edf00890ddb4df206864d9a523810b7a21afc914e8e90000
228  ADC   row 23    0x70fbeee71c09edff614d59d9907073583054db54b4  0xc7cb1237c11dbd6691a0a2da6aa087cfde0721a3a9  0x70fceee71ad7d3914b0ae8d89c716f3672b96deaa3374b8c7a83ae01f5e4ee66608ff5182753d2
229  ADC   row 24    0x70fbeee71c09edff614d59d99070a519021ec9415b  0xc7cb1237c11dbd6691a0a2da6aa06bad2148c9436e  0x70fceee71ad7d3914b0ae8d89c71a0f7ab9282d9d74075163154334e042e42f9b76259ad4300e2
230  ADC   row 25    0x70fbeee71c09edff614d59d990708c389939d24b09  0xc7cb1237c11dbd6691a0a2da6aa079be7fa7f5738d  0x70fceee71ad7d3914b0ae8d89c7188170f25f8623ebbe39ed45b49385acb894c474eccafbeb7f3
231  ADC   row 26    0x70fbeee6ffcaf2459a4ade59d43fd9a02498f2d1ec  0xc7cb12378f2af8d8a1593380f7f930e3314baa21ec  0x70fceee6fe9897d78454f3f465d1b17ea3b1b717cc939e1bc2e3a00f5bcc78710c7955ade31e4d
232  ADC   row 27    0x70fbeee6ffcaf245940c85c817c681d95f8009b807  0xc7cb12378f2af8d8a4e112f82ff788755e0507b274  0x70fceee6fe9897d77e168e10abb0687440de57f1ee0f8c5b6c7cce3e2c2ae9b965cf5d0be954c7
233  ADC   row 28    0x70fbeee6ffcaf245972bb210f6032dbcc210755c70  0xc7cb12378f2af8d8a31d233c93f85cac47af5beea8  0x70fceee6fe9897d78135c10288c10cf9724bfea54fd18abdfb2dfd3aa20a467f3f08f03ff74566
234  ADC   row 29    0x70874dd70582e460cadda9b539ab7b8a28731f40f7  0xc7fb6b72002909ab9b30acc339dbc23cd32add4320  0x70884ccecf770f67d817499d37b58760e1a491fd007b894069c25f1341697a0666f1c8afc6e125
235  ADC   row 30    0x70874dd7059ee6ab11dd871f7a230281aa25739426  0xc7fb6b7200614d5286b37535fcd2f1090857d0e2a3  0x70884ccecf9311f163deaa614227ce10db5bc693d608b184a15024a330632b5b6dbd708be1faeb
236  ADC   row 31    0x70874dd70590e585ee5d9bf2a3793418ee9be1c886  0xc7fb6b7200452b7f10f20f3effed7ee24fdd822d6b  0x70884ccecf8510ac9dfafd878e818d5dbd1aa6b268972c108761baa1cbc1832ddc23d1c75a29e1
237  ADC   row 32    0x708754df77339507930cc57c04badc1cef0f53b032  0xc7fb67f1b3e7575ce8ee09308a1ae5d961bf3b4a0b  0x708853d75117357c7997eef4482b40b8d08d1a382f3759dfd29ef0663282de61a9e59053b1dfb3
238  ADC   row 33    0x708754df7733951d99792eb9c1115b06abf36173b2  0xc7fb67f1b3e7573ffeb7a5a779adfab4cf525e7124  0x708853d75117359280363fff959633b4b4f45c2e265acf365fd30fe857b8316d622f25298b4e2e
239  ADC   row 34    0x708754df773395129642fa1ae9fed036f240c7eaf2  0xc7fb67f1b3e7574e73d2d76bfe6e4efd81b6f26d7d  0x708853d7511735877ce71779f5f97ef0287956b22da5f2680af49a6ee1e94e4784943d157752d7
240  ADC   row 35    0x708754df77339507930cc57c04badc1cef0f53b032  0xc7fb57f1b4e7576ce8ee09308a1ae5d961bf3b4a0b  0x708853d751172951e2ac8ecd6efc026ef553f78247ba8cf04c743f99bc43adff9c2eefc9810715
241  ADC   row 36    0x708754df773394f98c9fdc3e31ef42016da55044b4  0xc7fb57f1b4e75789d3246cb991849aa955484f9cb1  0x708853d751172943dc1fdfc4571f908311ecefcf86cb2a0d78eb9f7a2e49b4e480259261dd131c
242  ADC   row 37    0x708754df773395008fd650dd1d1b3c38778eaeebdd  0xc7fb57f1b4e7577b5e093af510f237aef5c41449be  0x708853d75117294adf663748e4d3faa7601dc1e897edc6c7e4f5c0a25282408dde74ebe3195f67
243  ADC   row 38    0x70874dd70582e460cadda9b539ab7b8a28731f40f7  0xc7fb4b72012909bb9b30acc339dbc23cd32add4320  0x70884ccecf77033d412be9765e864917066b6f4718febc511b3468f4d57edcdc142720eca1e125
244  ADC   row 39    0x70874dd705e6e20683de30292dbe3329eda9983658  0xc7fb4b7200f0c614afadd251a00813465b9102d773  0x70884ccecfdb01c5803c6117905320e0e40df0a7a0bb06dbb26b9ea1168ed5fe84bbb3089c4336
245  ADC   row 40    0x70874dd705b4e333a75df0777d3dcd01a21ddef869  0xc7fb4b72010ce7e8256f45ccd15620e6b45acf845f  0x70884ccecfa9028160b428cf48f69b2ba328df8ea8af33123b26261ea8b7793eadab099e45514c
246  ADC   row 41    0x77ca652b16549c8b071d7bba92ca2914fce1048802  0xb99392f10b92867acf75fab45ec585eee280496438  0x77cb3a3e13e8782b488235ce716bcf50a89a3e87665c2f5502289e1b9c6dfbda0fdb4fefc20000
247  ADC   row 42    0x77ca652b1654b4a76df0d9efb598759fa0a7e9e229  0xb99392f10b921bf180de2a1148ec0a0ba2dbce1270  0x77cb3a3e13e89046326c1735305364d8861868ad3b465e05d4bd112708f1848e29bdcfdd010000
248  ADC   row 43    0x77ca652b1654a89939fec010552cdd987dd306483c  0xb99392f10b92513627e399ed9c390d40f673cc82dc  0x77cb3a3e13e88438bceebc928f53a74890ae3c68452b56d81ebc443ab9a1c6b11b722b52330000
249  ADC   row 44    0x77ca6dae700116131f6446cbf469df0b68a268f82a  0xb9939757d2634588dcbbdbc77802bf9c0e72aa850a  0x77cb42c16043c1dc22fa8a0cff12d1cf6e0047b3ce2062bf7b457fd9ce3437fd6c8e2d394f0000
250  ADC   row 45    0x77ca6b7b0cccdb58a6f8c0d2bc8bb4fb04b43a127f  0xb9939b997efe9f95a4f62cae03e444d8382290cfaf  0x77cb408e0e24e931cb9ef718208b56e7659ee9eae289f6eb0a69608bcf95daf9c7c14b34230000
251  ADC   row 46    0x77ca6c94be62b4e922353b3f7f68c8ec2c9550b0bd  0xb9939978a8aebe631d4a1c4f4a06c122e0e5bd57e7  0x77cb41a7b73011c0e309c685e753e13248182f8a831d9af3c56c42ba823c905dc843e4f5f50000
252  ADC   row 47    0x70fbf037f5dcb231531bffd602f66c9145774ad1a1  0xc7cb124f4b199ee7262d3403201e9fc3c4617bceea  0x70fcf037f29168885ca22faf711372f15da5ca65eaed5834d65d4a3509e65c89e5ca72cba80000
253  ADC   row 48    0x70fbf037f5dcb231531bf225cf7ad4971fb58e5131  0xc7cb124f4b199ee7262d2bf4abeb7c80bd18bb6945  0x70fcf037f29168885ca221ff514920190cdd393cfdac29c35715fd3a7e6f1cf89fc1e520cc0000
254  ADC   row 49    0x70fbf037f5dcb231531bf8fde938a0621843b4ad05  0xc7cb124f4b199ee7262d2ffbe6050e51faed3de148  0x70fcf037f29168885ca228d7612e49531bc19c574deb35e37f31cb80f0a3cdc0a69b6462020000
255  ADC   row 50    0x70fbf049d65eab32977dab376c5409ccd5a2d2a60d  0xc7cb125651b754fdc3070751d6109a6cc57c37f63f  0x70fcf049d2f3618a0a6d105c5e45d12a73605e4f6106d04471616536f799986831190d91c20000
256  ADC   row 51    0x70fbf049cf580d7d62d29df6910f33fe606a95aa78  0xc7cb12566397d6f488ab9bc6d66b95d9e5a604198c  0x70fcf049cbecf57d9420013570c5dba7043098c4919ed193d428d42d7e24c7eae8e1ac9fd80000
257  ADC   row 52    0x70fbf049d2db5c57fc4dde4d74f9669a481a7af01a  0xc7cb12565aa795f926912abee840daf90b5416fabf  0x70fcf049cf702b83ce6c45ea8ea1cbff04aa597d994faf354145933bb9834ee8df1a8da5910000
258  ADC   row 53    0x70fbefe429db78347d174442bbcbab433b82dd131b  0xc7cb122e188cdebb4e6f0a7d0e015de885b3ba4c72  0x70fcefe42725b2af479bddfe5a55351fcbcc97b71bad399129c63f8deb061cf0626be422ff0000
259  ADC   row 54    0x70fbefe429db78347d174442bbcb71df7b00a8e8d9  0xc7cb122e188cdebb4e6f0a7d0e0143c2cb41084fb6  0x70fcefe42725b2af479bddfe5a54fbbc5598bd650e4a54f6a80af031dd4cc76dbdbd53ea680000
260  ADC   row 55    0x70fbefe429db78347d174442bbcb8e915b41c2fdf7  0xc7cb122e188cdebb4e6f0a7d0e0150d5a87a614e1b  0x70fcefe42725b2af479bddfe5a55186e10b2aa8e11fbdb94952278a57e99ae70bb88b1653f0000
261  ADC   row 56    0x70fbefe42d209826bf92c00499346517e02c15e0fa  0xc7cb122e115f80ff7a09d50b8482324e649af141f6  0x70fcefe42a6abd606d8b5f04dfe1fce64cb222a9dd4af9ee482dee94018dbe16a1267514be0000
262  ADC   row 57    0x70fbefe42d209826c15e17738d6806bccf38c6a961  0xc7cb122e115f80ff7adb1d0814b86d4096cdb2164a  0x70fcefe42a6abd606f56b3e9306696b8e7a45d1b315dd38e4432c4e7e6f205702241ad19d50000
263  ADC   row 58    0x70fbefe42d209826c0786bbc134e35ea57aec0b58f  0xc7cb122e115f80ff7a727909cc9d4fc77dbc6442be  0x70fcefe42a6abd606e710977082449cf9a27926ad0c07362f14033d336a8437b5280e1f2450000
264  ADC   row 59    0x7174583d5ba6e6b2e4f56188c103b5e1c6c3ecc03c  0xc7f116b8fce992b656b8cb4932bc3db9eed64a3f8b  0x71755754f0282943d3caea0f014a4ffc3a01796375839b608d7a25c312f85ed574406eaa780000
265  ADC   row 60    0x7174583d5b8adf3e4173e823912766d44efe387885  0xc7f116b8fd30d88a380afed7b672a36783c1bf785e  0x71755754f00c2296d008d69714a1f4737618c5a9913dc7a67d2b24c093326528056db57aa10000
266  ADC   row 61    0x7174583d5b98e2f89334a05dcd1bf0239c9fbf0408  0xc7f116b8fd0d35a04761e34eede6bedae46ac436cf  0x71755754f01a25ed51e9dbdab6fd547056300e92f6ee7c1901a3ff53bb3ffcacf45c58c4240000
267  ADC   row 62    0x71744f54a40af94f6512596ad8ac4f272a3901c5c8  0xc7f113380ef3f44fbb7d6608615afc56caeb147f69  0x71754e6c487daf1532fd3198ff38eb7352296bc79504493e1246005a6a965a2b5faadf11910000
268  ADC   row 63    0x71744f54a40af9561c17aa96dc821aa0bd0cd2d9d2  0xc7f113380ef3f434453a878422fc361a868e34fe32  0x71754e6c487daf1be9bfc29c32b7cf634f03bd5414045b3a6911f29eb36b55b43f6e758a610000
269  ADC   row 64    0x71744f54a40af952c0950200d85906cdcfd4f0b662  0xc7f113380ef3f442005bf6c6414a4e0e475e619f09  0x71754e6c487daf188e5e7a1a96ba3359a0844393b411bfb45e27e28971e07f1507c28a195c0000
270  ADC   row 65    0x717446cd078ffe154afc0f911a5930a156665d383c  0xc7f10ecf14a5eaf99545b84e5c5e1b5e3b556f8b97  0x717545e4b95a8eab6a5468909eb8f5defd911c176be940d7f97d900fbb8f2d90bcd0a913af0000
271  ADC   row 66    0x717446cd078ffe0c5f7997607a3c5e4f88177a821a  0xc7f10ecf14a5eb194f56d4503bb28eb1c3ba754383  0x717545e4b95a8ea27f220719993f397fae77a2f68d0defb4e4bcc725f87a7ec052a9c5fcfa0000
272  ADC   row 67    0x717446cd078ffe10d53ad378c339099f2fdf3b255b  0xc7f10ecf14a5eb09724e464f5a452f503b800b5150  0x717545e4b95a8ea6f4bb37d514ea85755889bb2d520d5f482a41e78473a34ab76b9ecb819c0000
273  ADC   row 68    0x7174472e22287665f1da9ccfe9d682cd9ebce44d50  0xc7f10de70806f05c57be9daffcebc63bb711d23e74  0x71754645d159700a566de7d448ab011542e290111b80b8c0dad7c1f50092a91c6aa18749e00000
274  ADC   row 69    0x7174472e2221360a598e7b53e4befb8ddd3a46b3f8  0xc7f10de70803e7680a7846e33cd5994890a9ea3fae  0x71754645d1522fbb62253b36aa46cc62b79a1dca2b36169ae956ab2eccbeec8011db496cd00000
275  ADC   row 70    0x7174472e2224d63825b48bdd59ae24266b1a48195c  0xc7f10de708056be2311b72bc9371f07bd48e3a4ba1  0x71754645d155cfe2dc499150ed312e7718c959ad7177ae344b1376f25a3123192ad90627a80000
```

</details>

<details>
<summary>Solid: 548 faces (triples of rows, counterclockwise seen from outside; the first 137 are the cap)</summary>

```
(0,8,1) (0,2,3) (0,3,4) (0,4,7) (0,9,8) (0,29,9) (0,30,29) (0,7,30)
(1,12,2) (1,5,3) (1,7,4) (1,6,5) (1,26,6) (1,39,7) (1,8,10) (1,3,11)
(1,11,12) (1,27,26) (1,4,27) (1,10,38) (1,38,39) (2,51,3) (2,45,11) (2,12,13)
(2,19,14) (2,14,15) (2,15,16) (2,60,19) (2,11,20) (2,20,21) (2,13,44) (2,44,45)
(2,16,50) (2,50,51) (2,21,59) (2,59,60) (3,5,4) (3,17,11) (3,15,14) (3,48,15)
(3,50,16) (3,14,17) (3,16,47) (3,49,48) (3,47,49) (3,52,50) (3,51,52) (4,23,6)
(4,25,23) (4,5,24) (4,24,25) (4,6,26) (4,28,27) (4,26,28) (5,6,23) (5,23,24)
(7,36,8) (7,32,9) (7,38,10) (7,9,29) (7,31,30) (7,29,31) (7,34,32) (7,8,33)
(7,33,34) (7,10,35) (7,37,36) (7,35,37) (7,40,38) (7,39,40) (8,35,10) (8,9,32)
(8,32,33) (8,36,35) (11,42,12) (11,44,13) (11,57,14) (11,17,18) (11,14,19) (11,22,20)
(11,68,22) (11,13,41) (11,43,42) (11,41,43) (11,46,44) (11,45,46) (11,18,56) (11,56,57)
(11,69,68) (11,19,69) (12,41,13) (12,42,41) (14,54,17) (14,56,18) (14,18,53) (14,55,54)
(14,53,55) (14,58,56) (14,57,58) (15,47,16) (15,48,47) (17,53,18) (17,54,53) (19,63,20)
(19,59,21) (19,65,22) (19,61,59) (19,60,61) (19,21,62) (19,64,63) (19,62,64) (19,67,65)
(19,20,66) (19,66,67) (19,22,68) (19,70,69) (19,68,70) (20,62,21) (20,63,62) (20,22,65)
(20,65,66) (23,25,24) (26,27,28) (29,30,31) (32,34,33) (35,36,37) (38,40,39) (41,42,43)
(44,46,45) (47,48,49) (50,52,51) (53,54,55) (56,58,57) (59,61,60) (62,63,64) (65,67,66)
(68,69,70) (71,1,77) (71,72,2) (71,73,72) (71,76,73) (71,77,78) (71,78,98) (71,98,99)
(71,99,76) (1,2,81) (1,72,74) (1,73,76) (1,74,75) (1,75,95) (1,76,108) (1,79,77)
(1,80,72) (1,81,80) (1,95,96) (1,96,73) (1,107,79) (1,108,107) (2,72,120) (2,80,114)
(2,82,81) (2,83,88) (2,84,83) (2,85,84) (2,88,129) (2,89,80) (2,90,89) (2,113,82)
(2,114,113) (2,119,85) (2,120,119) (2,128,90) (2,129,128) (72,73,74) (72,80,86) (72,83,84)
(72,84,117) (72,85,119) (72,86,83) (72,116,85) (72,117,118) (72,118,116) (72,119,121) (72,121,120)
(73,75,92) (73,92,94) (73,93,74) (73,94,93) (73,95,75) (73,96,97) (73,97,95) (74,92,75)
(74,93,92) (76,77,105) (76,78,101) (76,79,107) (76,98,78) (76,99,100) (76,100,98) (76,101,103)
(76,102,77) (76,103,102) (76,104,79) (76,105,106) (76,106,104) (76,107,109) (76,109,108) (77,79,104)
(77,101,78) (77,102,101) (77,104,105) (80,81,111) (80,82,113) (80,83,126) (80,87,86) (80,88,83)
(80,89,91) (80,91,137) (80,110,82) (80,111,112) (80,112,110) (80,113,115) (80,115,114) (80,125,87)
(80,126,125) (80,137,138) (80,138,88) (81,82,110) (81,110,111) (83,86,123) (83,87,125) (83,122,87)
(83,123,124) (83,124,122) (83,125,127) (83,127,126) (84,85,116) (84,116,117) (86,87,122) (86,122,123)
(88,89,132) (88,90,128) (88,91,134) (88,128,130) (88,130,129) (88,131,90) (88,132,133) (88,133,131)
(88,134,136) (88,135,89) (88,136,135) (88,137,91) (88,138,139) (88,139,137) (89,90,131) (89,131,132)
(89,134,91) (89,135,134) (92,93,94) (95,97,96) (98,100,99) (101,102,103) (104,106,105) (107,108,109)
(110,112,111) (113,114,115) (116,118,117) (119,120,121) (122,124,123) (125,126,127) (128,129,130) (131,133,132)
(134,135,136) (137,139,138) (1,145,0) (1,71,140) (1,140,141) (1,141,144) (1,146,145) (1,166,146)
(1,167,166) (1,144,167) (0,149,71) (0,142,140) (0,144,141) (0,143,142) (0,163,143) (0,176,144)
(0,145,147) (0,140,148) (0,148,149) (0,164,163) (0,141,164) (0,147,175) (0,175,176) (71,188,140)
(71,182,148) (71,149,150) (71,156,151) (71,151,152) (71,152,153) (71,197,156) (71,148,157) (71,157,158)
(71,150,181) (71,181,182) (71,153,187) (71,187,188) (71,158,196) (71,196,197) (140,142,141) (140,154,148)
(140,152,151) (140,185,152) (140,187,153) (140,151,154) (140,153,184) (140,186,185) (140,184,186) (140,189,187)
(140,188,189) (141,160,143) (141,162,160) (141,142,161) (141,161,162) (141,143,163) (141,165,164) (141,163,165)
(142,143,160) (142,160,161) (144,173,145) (144,169,146) (144,175,147) (144,146,166) (144,168,167) (144,166,168)
(144,171,169) (144,145,170) (144,170,171) (144,147,172) (144,174,173) (144,172,174) (144,177,175) (144,176,177)
(145,172,147) (145,146,169) (145,169,170) (145,173,172) (148,179,149) (148,181,150) (148,194,151) (148,154,155)
(148,151,156) (148,159,157) (148,205,159) (148,150,178) (148,180,179) (148,178,180) (148,183,181) (148,182,183)
(148,155,193) (148,193,194) (148,206,205) (148,156,206) (149,178,150) (149,179,178) (151,191,154) (151,193,155)
(151,155,190) (151,192,191) (151,190,192) (151,195,193) (151,194,195) (152,184,153) (152,185,184) (154,190,155)
(154,191,190) (156,200,157) (156,196,158) (156,202,159) (156,198,196) (156,197,198) (156,158,199) (156,201,200)
(156,199,201) (156,204,202) (156,157,203) (156,203,204) (156,159,205) (156,207,206) (156,205,207) (157,199,158)
(157,200,199) (157,159,202) (157,202,203) (160,162,161) (163,164,165) (166,167,168) (169,171,170) (172,173,174)
(175,177,176) (178,179,180) (181,183,182) (184,185,186) (187,189,188) (190,191,192) (193,195,194) (196,198,197)
(199,200,201) (202,204,203) (205,206,207) (2,0,213) (2,208,71) (2,209,208) (2,212,209) (2,213,214)
(2,214,234) (2,234,235) (2,235,212) (0,71,217) (0,208,210) (0,209,212) (0,210,211) (0,211,231)
(0,212,244) (0,215,213) (0,216,208) (0,217,216) (0,231,232) (0,232,209) (0,243,215) (0,244,243)
(71,208,256) (71,216,250) (71,218,217) (71,219,224) (71,220,219) (71,221,220) (71,224,265) (71,225,216)
(71,226,225) (71,249,218) (71,250,249) (71,255,221) (71,256,255) (71,264,226) (71,265,264) (208,209,210)
(208,216,222) (208,219,220) (208,220,253) (208,221,255) (208,222,219) (208,252,221) (208,253,254) (208,254,252)
(208,255,257) (208,257,256) (209,211,228) (209,228,230) (209,229,210) (209,230,229) (209,231,211) (209,232,233)
(209,233,231) (210,228,211) (210,229,228) (212,213,241) (212,214,237) (212,215,243) (212,234,214) (212,235,236)
(212,236,234) (212,237,239) (212,238,213) (212,239,238) (212,240,215) (212,241,242) (212,242,240) (212,243,245)
(212,245,244) (213,215,240) (213,237,214) (213,238,237) (213,240,241) (216,217,247) (216,218,249) (216,219,262)
(216,223,222) (216,224,219) (216,225,227) (216,227,273) (216,246,218) (216,247,248) (216,248,246) (216,249,251)
(216,251,250) (216,261,223) (216,262,261) (216,273,274) (216,274,224) (217,218,246) (217,246,247) (219,222,259)
(219,223,261) (219,258,223) (219,259,260) (219,260,258) (219,261,263) (219,263,262) (220,221,252) (220,252,253)
(222,223,258) (222,258,259) (224,225,268) (224,226,264) (224,227,270) (224,264,266) (224,266,265) (224,267,226)
(224,268,269) (224,269,267) (224,270,272) (224,271,225) (224,272,271) (224,273,227) (224,274,275) (224,275,273)
(225,226,267) (225,267,268) (225,270,227) (225,271,270) (228,229,230) (231,233,232) (234,236,235) (237,238,239)
(240,242,241) (243,244,245) (246,248,247) (249,250,251) (252,254,253) (255,256,257) (258,260,259) (261,262,263)
(264,265,266) (267,269,268) (270,271,272) (273,275,274)
```

</details>

The same tables are in `FlatDurer/Coordinates.lean`, which the proofs use.
`FlatDurer/CoordinateChecks.lean` establishes, among others, the following by evaluation in the
Lean kernel (`decide +kernel`):

* the solid's tables are exactly what the template and the four placements produce
  (`solidTable_eq_expand`, `solidFaces_eq_expand`);
* the template is a stacked triangulation with the listed faces (`template_stacked`);
* every face of the template has slope below 5 (`template_slopes`);
* the 276 points are pairwise different (`solidTable_distinct`);
* each of the 548 faces has all other 273 vertices strictly on its inner side, which is 149,604
  sign conditions (`solidFaces_support`);
* the half-space `z ≤ 0` contains exactly rows 0–70 and faces 0–136 (`cap_section`).

## Comparison with the standard problem

Dürer's problem (Shephard 1975) asks whether every convex polyhedron can be cut along a spanning tree
of its edges and unfolded to a planar polygon without overlap. The formal statements differ from that
wording in the following ways, each of which makes them stronger or leaves them equivalent.

* **Layouts instead of cut trees.** A development is any placement of the faces in the plane that is
  an isometry on each face and is connected through shared edges. Every cut-tree unfolding is one.
  Developments may also keep cycles of hinges or turn faces over; the theorems exclude those too.
* **Strict overlap.** The conclusion is that two different faces have intersecting *interiors*.
  Layouts that only touch along boundaries count as nets.
* **Strict nets where a net is asserted.** The one statement that asserts a net of an explicit
  polyhedron (`squeezingDestroysNets`) asserts a *strict* net (`IsStrictNet`), in which tiles meet
  only where the faces are joined. This is the planar polygon of the standard problem; a net in the
  wider sense above need not be one.
* **Triangular faces only.** `IsFace` requires every other vertex strictly on one side of the face
  plane, so no two adjacent faces are coplanar and every hinge is a true edge.
* **Polyhedron as a finite point set.** `IsTriangulatedPolytope S`: every point of `S` is an extreme
  point of the hull, the hull has interior, and every boundary point lies in a triangular face.
* **Caps.** A cap is the part of the boundary of such a polyhedron in a closed half-space that is a
  union of faces.

## Provenance

AI assistance is acknowledged. Counterexample candidates were discovered by tasking Claude Fable
5.2 (Anthropic) and GPT-6.2 Astra (OpenAI) with finding nets for "nearly flat" convex polyhedral
geometries specified by the author. Both models were given instructions to use the graph generator
Plantri, the SMT solver Z3, and independent SAT solvers (CaDiCaL version 1.5.3, Glucose 4, and
MiniSat 2.2) as subroutines for identifying polyhedra without nets, and to then reduce the
non-existence of nets to the unsatisfiability of a propositional formula. Claude Fable 5.2 was
subsequently tasked with simplifying these geometries. The simplification yielded a common
71-vertex template underlying all counterexample constructions in this work. The Lean 4
formalization of each counterexample was conducted by Claude Fable 5.2 and Claude Opus 5.5
(Anthropic) under the direction of the author; both were also used to assist with the
documentation, including this README, `formalization.yaml` and the `Challenge.lean` header. For the
template, a common CaDiCaL proof was converted by drat-trim into an LRAT certificate, which is
checked by the Lean 4 kernel. The programs that produced the certificate data and coordinate tables
are not part of this repository; the files they produced are checked by the Lean kernel like all
other files. The net of the unsqueezed solid (`squeezingDestroysNets`) was found by a computer search
conducted by Claude Opus 5.5 at the request of the author, and formalized by Claude Opus 5.5.
That this net is strict (`IsStrictNet`, `FlatDurer/Nets/Strict.lean`) was formalized by Claude
Fable 5.2 at the request of the author.

## Literature

* G. C. Shephard, *Convex polytopes with convex nets*, Math. Proc. Cambridge Philos. Soc. 78 (1975),
  389–403, <https://doi.org/10.1017/S0305004100051860>.
* M. Ghomi, *Affine unfoldings of convex polyhedra*, Geom. Topol. 18 (2014), 3055–3090,
  <https://doi.org/10.2140/gt.2014.18.3055>. Suitable stretching makes every convex polyhedron
  unfoldable; the statements here concern the opposite deformation.
* J. O'Rourke, *Edge-unfolding nearly flat convex caps*, SoCG 2018,
  <https://doi.org/10.4230/LIPIcs.SoCG.2018.64>, with addendum arXiv:1709.02433. Nearly flat caps
  with acute triangles unfold; `arbitrarilyFlatOpenCap` concerns unrestricted triangles.
* A. S. Tarasov, arXiv:0806.2360, and N. Barvinok, M. Ghomi, *Pseudo-edge unfoldings of convex
  polyhedra*, Discrete Comput. Geom. (2019), arXiv:1709.04944. A polyhedron that cannot be unfolded
  along a *pseudo*-edge graph, by a first-order obstruction for nearly flat caps.
* E. D. Demaine, J. O'Rourke, *Updates to Chapter 22, Section 22.1* of *Geometric Folding Algorithms*
  (2025), <https://www.gfalop.org/updates/22.1.pdf>.
* The literature describes the problem as open, for instance J. O'Rourke, *Dürer's problem*, in
  *Shaping Space* (ed. M. Senechal), Springer, 2013, pp. 77–86,
  <https://doi.org/10.1007/978-0-387-92714-5_6>, and J. O'Rourke, *Unfolding polyhedra*, CCCG 2019.

## Repository

| Path | Content | Lines |
|---|---|---:|
| `Challenge.lean` | The statements and definitions. Imports Mathlib only. | 349 |
| `Solution.lean` | The same statements, proved. | 119 |
| `FlatDurer/Defs.lean`, `Coordinates.lean`, `CoordinateChecks.lean`, `Blueprint.lean`, `RobustDefs.lean` | Definitions, coordinate tables, kernel-checked table facts, shared definitions | 1,300 |
| `FlatDurer/Geometry/` | The squeezed solid is a triangulated polytope with exactly the listed 548 faces; the 71-vertex, 137-face cap and its face angles | 2,400 |
| `FlatDurer/Reduction/` | Counting argument, layouts exist, the simplex net | 1,800 |
| `FlatDurer/Forest/` | Cuts of a connected layout form a forest rooted on the rim | 900 |
| `FlatDurer/Certificate/` | Verified LRAT checker and the certificate data (exact and robust) | 70,800 |
| `FlatDurer/Analysis/` | First-order motion and explicit bounds: a witness forces an overlap | 3,800 |
| `FlatDurer/AllAxes/` | The polyhedron for every axis, its vertex and face counts and rational coordinates, and the robust analysis | 13,800 |
| `FlatDurer/Nets/` | A strict net of the unsqueezed solid: layout data, its exact checks in the kernel, and the proof that the layout is a net and that it is strict | 5,000 |
| `FlatDurer/Final.lean` | Assembly of the fixed-axis, cap and sanity theorems | 98 |
| `FlatDurer/ConjectureDefs.lean`, `FlatDurer/Conjectures.lean` | The further forms of the conjectures, and all conjectures refuted | 230 |
| `comparator.json`, `formalization.yaml` | Comparator configuration and project metadata | |
| `images/`, `models/` | The figures of this README (SVG) and the 3D models (ASCII STL) | |
| `scripts/verify-comparator.sh` | Runs Comparator with the toolchain's independent kernels | |

## Checking

The project pins Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib commit
`065356127b1dc0016f66b7283ce0ce2c4055aa55`.

```sh
lake exe cache get
lake build
./scripts/verify-comparator.sh                 # lake comparator with NanoDa and con-ron
```

The committed Lean files, including the certificate data, are the only inputs; no
source-generation step is needed. Most of the build time is kernel evaluation of the certificate
and of the table checks. `scripts/verify-comparator.sh` runs Comparator as Palomar does, with the
toolchain's NanoDa and con-ron kernels; it needs `bwrap`. In a local run on the committed sources,
the Lean kernel, NanoDa and con-ron accept the solution, con-ron reporting 40,062 accepted
declarations. With its default of one worker per hardware thread, con-ron needed about 5 GB of
memory on a machine with two threads.

Licence: Apache-2.0, see `LICENSE`.
