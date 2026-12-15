# Convex polyhedra requiring arbitrarily many sheets

Prepared by Arseniy Akopyan.

Let $P\subset\mathbb R^3$ be a bounded convex polyhedron with nonempty
interior. Let $K(P)\in\mathbb N$ denote the minimum number of connected
sheets under the convention in Section 1; distinct face interiors do not overlap.
The theorem is

$$
\forall n\in\mathbb N\quad\exists P\quad K(P)>n.
$$

The vertices can be chosen rational; Sections 6–7 give quantitative bounds
for their number. In particular,
$\sup_P K(P)=\infty$, establishing the unbounded branch of Dolbilin's
anti-Dürer alternative. The historical sources are listed in
[REFERENCES.md](REFERENCES.md).

The proof uses Robert D. Barish's formalized local obstruction, from
[Durer-Counterexample-Lean4](https://github.com/RBarish-UTokyo/Durer-Counterexample-Lean4/tree/132dd0d232c418237538c28371c514cc646e8d7a).
The 71-vertex template and its certificates belong to that source. The present
extension supplies the replication, convex realization, and component count.

## 1. What is counted

A sheet is a nonempty family of whole facets, each placed rigidly in
$\mathbb R^2$, connected through shared edges whose two placements agree.
Distinct facet interiors must be disjoint. An unfolding partitions **all**
facets into such sheets; different sheets may be moved independently.

Facets are the maximal proper exposed faces of the convex hull. They are
two-dimensional and may be arbitrary convex polygons. The finite-coordinate
definition of a development is equivalent to rigid affine placements of the
whole polygons; agreement at two distinct common points implies agreement
along the shared edge. Every ordinary edge unfolding gives these data. A
spanning tree can be extracted from each sheet's retained hinges.

Putting every facet on its own sheet proves that the minimum exists.
The Lean theorem `hasAtMostSheets_iff_K_le` identifies the partition predicate
with the corresponding inequality for `K`. The theorem `K_eq_of_hull_eq`
proves independence from the chosen finite generating set. The type
`Polyhedron` represents the geometric convex hull, and `P.vertices` consists
of its actual extreme points.

Boundary contacts are permitted in this definition of $K$. Let
$K_{\mathrm{strict}}(P)\in\mathbb N$ be the analogous minimum with the additional
requirement that distinct tiles meet only along the identifications of the
cut surface. Then $K(P)\leq K_{\mathrm{strict}}(P)$, so every lower bound
below also holds under that convention. Equality of the two minima is neither
assumed nor required. The formal predicate `IsStrictNet` does not impose that
the glued surface is a topological disk. Ordinary strict edge unfoldings into
disks satisfy it, which is all the lower-bound argument needs.

These interpretations are proved in `FacetDimension.lean`,
`RigidSheets.lean`, `HingeTransport.lean`, `NetForest.lean`,
`RepresentationInvariant.lean`, and `StrictMinimum.lean`.

## 2. The fixed local obstruction

Barish's template is a triangular cap with 71 vertices and 137 triangular
facets. Its checked geometric and propositional certificates imply that every
connected development of a suitable affine realization overlaps. For a real
parameter $s$, let $D_s:\mathbb R^3\to\mathbb R^3$ be the linear map
$D_s=\operatorname{diag}(1,1,s)$. The cells used here remain obstructions
after every vertical compression with $0<s\leq1$.
The absence of a positive lower bound on $s$ is essential.

The local theorem is `good_cell_overlaps`; the concrete compressed version is
`verticalCells_no_net`. The cut forest is extracted from an arbitrary connected
development. The finite certificate is replayed in Lean through its proved
soundness theorem; an unverified solver output is not a hypothesis.

Write $e_3=(0,0,1)\in\mathbb R^3$. Let $c,e,v$ be natural numbers.
Choose a finite protected block $B\subset\mathbb Q^3$ near $e_3$,
assembled from $c$ cells. Let
$E$ be its finite family of coarse interface edges, and suppose
$|E|\leq e$ and $|B|\leq v$. The construction uses the following facts:

- Different cells have disjoint facet families. Every cell remains an
  obstruction after every compression $D_s$, $0<s\leq1$.
- Every selected triangle $f$ has a strict supporting equation in the variable
  $x\in\mathbb R^3$: $\langle\nu_f,x\rangle=b_f$, where $\nu_f\in\mathbb R^3$,
  $b_f\in\mathbb R$, and $(\nu_f)_3>0$, in a finite ambient
  convex polyhedron containing $B$.
- An edge joining a cell to another cell or to the rest of the surface belongs
  to $E$. Internal template edges already belong to two template triangles.
- The convex hull of $B$ has nonempty interior, and every
  $x\in B$ satisfies $\|x-e_3\|\leq1/8$.

For integers $1\leq w,h\leq4$, use a $w\times h$ rectangle of squares,
each divided into four cells by its centre. There are $c=4wh$ cells,
$wh+(w+1)(h+1)$ coarse corners, and $e=6wh+w+h$ coarse edges.
Each cell adds 68 noncorner template vertices, so
$v=274wh+w+h+1$ is a bound for the number of protected points.
The first four template vertices already span affine three-space: three lie
at height zero and the fourth has height one before the nonsingular cell map.
Thus no auxiliary lower vertices are needed for full dimension.

The upward sign of each supporting normal follows from the four ambient points
$(\pm3/5,0,-4/5)$, $(0,\pm3/5,-4/5)$. For a triangle vertex
$x=(x_1,x_2,x_3)\in\mathbb R^3$, the point
$q=(x_1,x_2,-4/5)\in\mathbb R^3$ is their convex combination with positive coefficients $1/4\pm5x_1/6$ and
$1/4\pm5x_2/6$. All four points lie strictly below the supporting plane.
Hence $(\nu_f)_3(x_3+4/5)>0$; since $x_3\geq7/8$, the required sign
follows. See `patch_face_support`, `rectangleCells_rows_card_le`, and
`subpatchRows_has_interior`.

## 3. Replication on one convex surface

Fix a positive integer $m$. Choose distinct parameters
$a_1,\ldots,a_m\in\mathbb Q$. For each index $i\in\{1,\ldots,m\}$,
define the rational unit vector $p_i\in\mathbb Q^3$ by
$p_i=(2a_i/(1+a_i^2),0,(1-a_i^2)/(1+a_i^2))$.
These vectors are distinct. Let $R_i:\mathbb R^3\to\mathbb R^3$ be
the rotation about the second axis with $R_i e_3=p_i$; its matrix is rational.

For a real parameter $t$, define affine maps
$\Psi_i(t,\cdot):\mathbb R^3\to\mathbb R^3$ by

$$
\Psi_i(t,x)=p_i+tR_iD_t x,
\qquad D_t=\operatorname{diag}(1,1,t).
$$

Let $A_t:\mathbb R^3\to\mathbb R^3$ be the linear map
$A_t=\operatorname{diag}(t,t,1)$; for $t>0$, it equals $tD_t^{-T}$.
For a selected face $f$,
define the normal $\nu_{if}(t)\in\mathbb R^3$ and offset $b_{if}(t)\in\mathbb R$ by
$\nu_{if}(t)=R_iA_t\nu_f$ and
$b_{if}(t)=\langle\nu_{if}(t),p_i\rangle+t^2b_f$.
For every $x\in\mathbb R^3$, direct computation gives

$$
\langle\nu_{if}(t),\Psi_i(t,x)\rangle-b_{if}(t)
=t^2\bigl(\langle\nu_f,x\rangle-b_f\bigr).
$$

For $t>0$, every supporting equality and strict inequality within a copy survives.
For a point in a different copy $j\ne i$, the corresponding support gap at
$t=0$ is $(\nu_f)_3(\langle p_i,p_j\rangle-1)<0$.
Continuity and finiteness give a common sufficiently small $t>0$ for which
all cross-copy inequalities remain strict. We also require $t\leq1$ and
disjoint point sets for different copies. These conditions hold throughout
some interval $(0,\varepsilon)$ with $\varepsilon\in\mathbb R_{>0}$,
so $t$ can be chosen rational.

Consequently all selected triangles remain genuine facets of the final convex
hull. Each placed cell is a similarity of its vertically compressed version,
and therefore retains its obstruction. The formal results are
`replicate_supporting_faces_rational`, `subpatchCopies_selected_faces`,
`replicatedPatchCell_disjoint`, and `replicatedPatchCell_no_net`.

## 4. One additional exterior facet

Let $a=(0,3/5,-4/5)\in\mathbb Q^3$, the source point called `apexN`.
Retain just one placed copy of this point. Define the finite point set
$S_m\subset\mathbb Q^3$ by
$S_m=\bigcup_{i=1}^m\Psi_i(t,B)\cup\{\Psi_1(t,a)\}$,
and let $P_m=\operatorname{conv}(S_m)\subset\mathbb R^3$ be its convex hull.
Deleting the other ambient points preserves the supporting inequalities for
the retained triangles. The first protected copy already makes $P_m$
three-dimensional, and $|S_m|\leq vm+1$.

The rotations fix the second coordinate, so $(\Psi_i(t,x))_2=tx_2$.
Every protected point has second coordinate at most $t/8$, whereas the
auxiliary point has second coordinate $3t/5$. Its maximizing exposed face
is contained in a facet of $P_m$. That facet lies outside every protected
cell. This is `subpatchCopies_exterior_facet`; only one auxiliary point is
needed for the entire construction.

No new facet can attach to an internal template edge. Such an edge already
belongs to two retained triangular facets, and two distinct points of a convex
three-dimensional polyhedron lie on at most two distinct facets simultaneously.
Thus all connections leaving cells still use the specified coarse interfaces.
The key results are `facets_through_pair_card_le_two`,
`template_cross_pair_corners`, and `replicatedSubpatchEdges_cross`.

## 5. The component count

Let $k\in\mathbb N$ and consider any unfolding of $P_m$ into $k$ sheets.
Let $G$ be the finite graph whose vertices are **all facets** of $P_m$,
with edges the retained
hinges between facets of the same sheet. Its number of components is at most
$k$. Label each protected facet by its cell and every other facet by one
exterior label. Let $H$ be the spanning subgraph of $G$ retaining exactly
the edges joining equal labels. In particular, every edge between exterior
facets remains.

Each deleted graph edge uses a coarse interface. Distinct deleted graph edges
cannot use the same interface, because at most two facets contain its two
endpoints. Hence at most $em$ graph edges were deleted.

Each of the $cm$ cells contributes at least two components of $H$.
Otherwise its facets would form one connected, nonoverlapping development,
contradicting the local certificate. Components belonging to different labels
are distinct. The exterior facet contributes at least one more component.
For a finite graph $J$, let $\kappa(J)\in\mathbb N$ denote its number
of components. We obtain

$$
2cm+1\leq\kappa(H)\leq\kappa(G)+em\leq k+em,
\qquad K(P_m)\geq(2c-e)m+1.
$$

This argument is `partition_cells_count_with_exterior`, applied to the full
facet family by `no_at_most_sheets_of_cells_with_exterior`.

## 6. Quantitative conclusion

For each rectangle below, let $\delta\in\mathbb N_{>0}$ be its gain,
$\delta=2c-e=2wh-w-h$.
The verified parameters are:

| Rectangle $w\times h$ | Gain $\delta$ | Protected points $v$ |
|---|---:|---:|
| $1\times2$ | 1 | 552 |
| $1\times3$ | 2 | 827 |
| $2\times2$ | 4 | 1101 |
| $2\times3$ | 7 | 1650 |
| $2\times4$ | 10 | 2199 |
| $3\times3$ | 12 | 2473 |
| $3\times4$ | 17 | 3296 |
| $4\times4$ | 24 | 4393 |

Let $\mathcal B\subset\mathbb N_{>0}^2$ be the eight pairs $(\delta,v)$
in the table. Define a function $B_{\mathrm{rect}}:\mathbb N\to\mathbb N$ by

$$
B_{\mathrm{rect}}(n)
=1+\min_{(\delta,v)\in\mathcal B}
v\left\lceil\frac n\delta\right\rceil.
$$

For a positive integer $n$, choose $m=\lceil n/\delta\rceil\in\mathbb N$.
Then $m>0$ and
$K(P_m)\geq\delta m+1>n$. Every extreme point of a finite convex hull
belongs to its generating set, so the bound counts actual rational vertices.
Choosing the best of the eight rectangles gives
`AntiDurer.antiDurer_geometric_rectangles`;
`antiDurer_strict_geometric_rectangles` gives the same bound for
$K_{\mathrm{strict}}$. The common realization and counting theorem is
`subpatch_rational_witness`. The case $n=0$ follows from the case $n=1$.
The supremum statements are `antiDurer_geometric_sup` and
`antiDurer_strict_geometric_sup`.

## 7. Seventy vertices when one sheet is excluded

Demaine's [formalized counterexample](https://github.com/edemaine/ununfoldable-convex/blob/4b8b13921afae12db4207e5b34499f81e5137086/lean/Durer/Champions/Tet70ZeroDeg3.lean)
has 70 rational vertices, 136 triangular facets, and no connected nonoverlapping
development. The cap templates and Lean proof are Demaine's. The
two-strong/two-weak tetrahedral arrangement is due to Shiota and Kamata, as
acknowledged by Demaine. The minimal 68-module proof dependency has been
compiled unchanged under this project's Lean toolchain.

The shared net definitions agree by definitional reduction.
`K_gt_one_of_demaine_noNet` transfers the no-net statement to a sheet minimum
greater than one;
`antiDurer_vertices_seventy` gives a genuine vertex set of cardinality exactly
70. Thus define a function $B:\mathbb N\to\mathbb N$ by

$$
B(n)=
\begin{cases}
70,&n=1,\\
B_{\mathrm{rect}}(n),&n\ne1.
\end{cases}
$$

For every positive integer $n$, there is a rational convex polyhedron $P\subset\mathbb R^3$
with $K(P)>n$ and at most $B(n)$ vertices. The same witnesses satisfy
$K_{\mathrm{strict}}(P)>n$.

The amplification uses the compression stability of Barish's 71-vertex
template. It assumes no general principle that an arbitrary counterexample
can be amplified. Final build and independent-checker outcomes are recorded
separately in the verification logs.
