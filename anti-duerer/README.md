# The Anti-Dürer Theorem

[**Web Page**](https://akopjan.github.io/anti-duerer/) · [**Interactive 3D Viewer**](https://akopjan.github.io/anti-duerer/site/viewer/)

Prepared by Arseniy Akopyan.

This repository contains a Lean 4 proof of the [Anti-Dürer conjecture](https://en.etudes.ru/etudes/durer-conjecture/6/), proposed by Nikolai Dolbilin in 2006:

> For every natural number $n$, there exists a convex polyhedron whose edge unfolding requires more than $n$ connected, nonoverlapping pieces.

An analogous result for nonconvex polyhedra with convex faces was proved by [Alexey Glazyrin and Alexey Tarasov (2009)](https://doi.org/10.1070/RM2009v064n03ABEH004623).

Building on [Robert D. Barish's counterexample to Dürer's conjecture (2026)](https://github.com/RBarish-UTokyo/Durer-Counterexample-Lean4), we prove that

$$4393\left\lceil\frac{n}{24}\right\rceil+1$$

vertices suffice for every $n\geq1$. For $n=1$, [Erik D. Demaine's construction](https://github.com/edemaine/ununfoldable-convex) improves the bound to 70 vertices. All vertices can be chosen to have rational coordinates.

---

## Examples

### Case n = 2: Requiring at Least 3 Pieces (828 vertices, 1,652 faces)

For $n=2$, placing one protected $1\times 3$ block ($c=12$ Barish cells, $e=22$ coarse interface edges, sheet gain $\delta = 2c - e = 2$, $827$ vertices) together with one auxiliary exterior vertex `apexN` produces a rational convex polyhedron with $828$ vertices and $K(P)\ge 3>2$ ([3D viewer](https://akopjan.github.io/anti-duerer/site/viewer/?model=polyhedron_n2_828v) · [SVG](figures/examples/polyhedron_n2_828v.svg) · [Lean 4](AntiDurer/RectangleBound.lean); see also the sphere-replicated two-block realization using $m=2$ copies of a $1\times 2$ block with $1{,}105$ vertices: [3D viewer](https://akopjan.github.io/anti-duerer/site/viewer/?model=polyhedron_n2_2blocks_1105v) · [SVG](figures/examples/polyhedron_n2_2blocks_1105v.svg)).

![Case n = 2: Convex Polyhedron Requiring at Least 3 Sheets](figures/examples/polyhedron_n2_828v.svg)

![Case n = 2: Two Replicated 1×2 Blocks](figures/examples/polyhedron_n2_2blocks_1105v.svg)

### Case n = 3: Requiring at Least 4 Pieces (1,102 vertices, 2,200 faces)

For $n=3$, one protected $2\times 2$ block ($c=16$ Barish cells, $e=28$ coarse interface edges, sheet gain $\delta = 2c - e = 4$, $1{,}101$ vertices) plus one auxiliary exterior vertex `apexN` gives a rational convex polyhedron with $1{,}102$ vertices and $K(P)\ge 5>3$, covering $n=3$ and $n=4$ ([3D viewer](https://akopjan.github.io/anti-duerer/site/viewer/?model=polyhedron_n3_1102v) · [SVG](figures/examples/polyhedron_n3_1102v.svg) · [Lean 4](AntiDurer/RectangleBound.lean); see also the sphere-replicated three-block realization using $m=3$ copies of a $1\times 2$ block with $1{,}657$ vertices and $K(P)\ge 4$: [3D viewer](https://akopjan.github.io/anti-duerer/site/viewer/?model=polyhedron_n3_3blocks_1657v) · [SVG](figures/examples/polyhedron_n3_3blocks_1657v.svg)).

![Case n = 3: Convex Polyhedron Requiring at Least 4 Sheets](figures/examples/polyhedron_n3_1102v.svg)

![Case n = 3: Three Replicated 1×2 Blocks](figures/examples/polyhedron_n3_3blocks_1657v.svg)

For $n=1$, Demaine's 70-vertex, 136-triangle tetrahedron gives $K(P)\ge 2$ ([3D viewer](https://akopjan.github.io/anti-duerer/site/viewer/?model=polyhedron_n1_70v_demaine) · [SVG](figures/examples/polyhedron_n1_70v_demaine.svg) · [Lean 4](Durer/Champions/Tet70ZeroDeg3.lean)).

---

## Repository

- [`Challenge.lean`](Challenge.lean) — formal statements.
- [`Solution.lean`](Solution.lean) — formal proofs.
- [`PROOF.md`](PROOF.md) — mathematical exposition.
- [`REFERENCES.md`](REFERENCES.md) — bibliography and attribution.
- [`figures/`](figures/) — vector figures and generator script ([`render_example_figures.py`](figures/render_example_figures.py)).
- [`site/`](site/) — static web page and Three.js interactive 3D viewer ([`export_viewer_data.py`](site/export_viewer_data.py)).

The proof has been verified by the Lean kernel and the independent `con-ron` kernel, without additional axioms or `sorry` in the proof.
