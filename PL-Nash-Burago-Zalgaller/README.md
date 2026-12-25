# Isometric PL approximation in positive codimension

**Arseniy Akopyan** · [Challenge](Challenge.lean) · [Solution](Solution.lean) · [Project metadata](formalization.yaml)

Can the surface of a unit cube fit into an arbitrarily thin neighborhood of
the surface of a cube of side $1/2$, without stretching, shrinking, or
intersecting itself? [Burago and Zalgaller][bz] showed that it can.
Finitely many new creases suffice.

Now take the boundary of a **four-dimensional** cube centered at the origin.
Given $\varepsilon>0$, can we subdivide its eight cubical facets into
tetrahedra and place them rigidly in $\mathbb R^4$, keeping the pieces joined
and the whole boundary embedded, so that every point $x$ ends up within
$\varepsilon$ of $x/2$?

Only the final placement matters. We do not ask for a continuous folding
motion. This repository contains a complete Lean 4 proof of the generalization
of the Burago–Zalgaller approximation theorem to arbitrary positive codimension.

## The statement

**Theorem.** Let $X$ be a finite piecewise Euclidean simplicial complex of
dimension at most $n$, and let $N>n$. Suppose that $f_0\colon X\to\mathbb R^N$
is a short piecewise linear (PL) immersion. For every $\varepsilon>0$ there
exists a PL immersion $f\colon X\to\mathbb R^N$ such that

$$
\sup_{x\in X}\lVert f(x)-f_0(x)\rVert < \varepsilon
$$

and, on each simplex $\sigma$ of some finite subdivision of $X$,

$$
\lVert f(x)-f(y)\rVert=|x-y|_\sigma
\qquad(x,y\in\sigma).
$$

**If $f_0$ is an embedding, $f$ can be chosen to be an embedding.**

Here $|x-y|_\sigma$ is the Euclidean distance in the simplex. Shortness
means that the corresponding inequality $\leq$ holds on each simplex of
a subdivision on which $f_0$ is affine. The two subdivisions may differ.
Thus the error tolerance applies only to the positions of points.

An immersion is a locally injective map, including at points where several
simplices meet. To see why this matters, fold two congruent triangles sharing
an edge onto the same triangle. Each triangle retains its metric, yet every
neighborhood of an interior point of the common edge contains two distinct
points with the same image.

## From surfaces to polyhedra

In [**Theorem 1.4**][bz], Burago and Zalgaller start with a strictly short
$C^2$ immersion of a compact polyhedral surface into $\mathbb R^3$.
They obtain uniform approximation by isometric PL immersions, with the
same embedding clause as above. Their Example 1.11 is the cube.
The theorem proved here starts with a PL map and allows Lipschitz constant
one. It establishes the same conclusion in every positive codimension, even
when the complex has singularities that prevent it from being a manifold.

Two other approximation results help locate the difficulty:

- [**Akopyan, Theorem 3.7**][thesis] ([Lean 4 formalization][palomar-pl];
  building on piecewise isometric extensions of finite short maps due to
  [Brehm][brehm] and [Akopyan and Tarasov][at]) treats arbitrary short maps of
  finite Euclidean polyhedra into $\mathbb R^N$ for $N\ge n$. The approximants
  are isometric on the pieces, but may fold one piece onto another. See also
  the [2011 research proposal][proposal].
- [**Minemyer, Theorem 1.2**][min-preprint] also starts with an arbitrary
  short map. He obtains PL intrinsic isometric embeddings for $N\ge 3n$
  and continuous intrinsic isometric embeddings for $N\ge 2n+1$.
  Here the initial map already has the required local or global injectivity,
  and it is retained even when $N=n+1$.

In the smooth setting [Nash][nash] proved the $C^1$ approximation theorem
in codimension at least two, and [Kuiper][kuiper1] reached codimension one.
[Gromov's rumpling theorem][gromov] allows a short map from a Riemannian
$n$-manifold to $\mathbb R^n$ to be approximated by maps preserving the
length of every curve. See also [Petrunin][petrunin], [Minemyer][pro], and
[Petrunin and Yashinski][lectures] for intrinsic isometries and folding
constructions.

## Reading the Lean statement

[`PL.isometric_approximation`](Challenge.lean#L70) is stated in
[Challenge.lean](Challenge.lean) and proved in [Solution.lean](Solution.lean):

```lean
theorem isometric_approximation {n N : ℕ} (hcodim : n < N)
    (X : Polyhedron n) (f₀ : C(X, 𝔼 N))
    (hshort : X.PiecewiseAffine (LipschitzWith 1) f₀)
    (himm : IsLocallyInjective f₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C(X, 𝔼 N), ‖f - f₀‖ < ε ∧
      X.PiecewiseAffine Isometry f ∧
      IsLocallyInjective f ∧
      (IsEmbedding f₀ → IsEmbedding f)
```

`Polyhedron n` uses a [Mathlib simplicial complex][complex] to specify the
topology and the gluing. Each face has its own affine chart into
$\mathbb R^n$, and the charts induce identical distances on overlaps.
The dimension of the auxiliary realization plays no role in the inequality
$n<N$.

`PiecewiseAffine` quantifies over a finite subdivision and an affine map
on each piece in these coordinates. On lower-dimensional pieces, a short
affine map extends by orthogonal projection onto the affine span, while an
isometric one extends by completing orthonormal frames.

## Verification

The proof is verified with Lean 4 and Mathlib `v4.37.0`:

```sh
lake exe cache get
bash verify.sh
```

`verify.sh` builds [Solution.lean](Solution.lean) and checks via
[AuditSolution.lean](AuditSolution.lean) that `PL.isometric_approximation`
depends only on the standard axioms `propext`, `Classical.choice`, and
`Quot.sound`. The placeholder `sorry` in [Challenge.lean](Challenge.lean) is
intentional for `lake comparator` ([comparator.json](comparator.json)) and is
not a dependency of the solution. Sandboxed Comparator verification from a clean
build runs in [comparator.yml](.github/workflows/comparator.yml).

The proof modules import [MathlibImports.lean](MathlibImports.lean) so that each
Lean process uses about 3 GB of RAM; on machines with limited memory, set
`LEAN_NUM_THREADS=1`.

## References

1. Yu. D. Burago and V. A. Zalgaller,
   [*Isometric piecewise linear immersions of two-dimensional manifolds with polyhedral metrics into $\mathbb R^3$*][bz].
   Algebra i Analiz **7** (1995), no. 3, 76–95;
   English translation, St. Petersburg Math. J. **7** (1996), no. 3, 369–385.
2. U. Brehm,
   [*Extensions of distance reducing mappings to piecewise congruent mappings on $\mathbb R^m$*][brehm].
   J. Geom. **16** (1981), no. 1, 187–193.
3. A. V. Akopyan and A. S. Tarasov,
   [*A constructive proof of Kirszbraun's theorem*][at].
   Mat. Zametki **84** (2008), no. 5, 781–784 ([Math-Net.Ru][at-ru]);
   English translation, Math. Notes **84** (2008), no. 5, 725–728.
4. A. V. Akopyan, [*Discrete Transversals of Convex Sets*][thesis].
   Candidate of Sciences dissertation, Moscow, 2010, in Russian, Chapter 3, Theorem 3.7.
   [Thesis reader][reader] · [Dissertation abstract][abstract] · [2011 research proposal][proposal].
5. A. Akopyan, [*Akopyan's PL Nash–Kuiper–Gromov theorem*][palomar-pl]
   (Lean 4 formalization), Palomar Registry, `PALOMAR-2026-11-26-000055` (v1), 2026.
6. B. Minemyer, [*Isometric embeddings of polyhedra into Euclidean space*][min].
   J. Topol. Anal. **7** (2015), no. 4, 677–692 ([preprint][min-preprint]).
7. J. Nash, [*$C^1$ isometric imbeddings*][nash].
   Ann. of Math. (2) **60** (1954), no. 3, 383–396.
8. N. H. Kuiper, *On $C^1$-isometric imbeddings*, [I][kuiper1] and [II][kuiper2].
   Proc. K. Ned. Akad. Wet. Ser. A **58** (1955), 545–556 and 683–689.
9. M. Gromov, [*Partial Differential Relations*][gromov].
   Ergebnisse der Mathematik und ihrer Grenzgebiete (3), vol. 9, Springer, 1986, §2.4.11.
10. A. Petrunin, [*On intrinsic isometries to Euclidean space*][petrunin].
    St. Petersburg Math. J. **22** (2011), no. 5, 803–812 ([preprint][petrunin-preprint]).
11. A. Petrunin and A. Yashinski, [*Piecewise distance preserving maps*][py].
    St. Petersburg Math. J. **27** (2016), no. 1, 155–175 ([lecture notes][lectures]).
12. B. Minemyer, [*Isometric embeddings of pro-Euclidean spaces*][pro].
    Anal. Geom. Metr. Spaces **3** (2015), 317–324 ([preprint][pro-preprint]).

License: [Apache-2.0](LICENSE).

[bz]: https://www.mathnet.ru/eng/aa555
[brehm]: https://doi.org/10.1007/BF01917587
[at]: https://doi.org/10.1134/S000143460811014X
[at-ru]: https://doi.org/10.4213/mzm4438
[thesis]: https://search.rsl.ru/ru/record/01004895074
[reader]: https://dlib.rsl.ru/viewer/01004895074
[abstract]: https://search.rsl.ru/ru/record/01004615038
[proposal]: https://old.mccme.ru/dfc/2011/Program2/Akopyan_Summary.pdf
[palomar-pl]: https://palomar-registry.org/entry?id=PALOMAR-2026-11-26-000055&version=1
[min]: https://doi.org/10.1142/S179352531550020X
[min-preprint]: https://arxiv.org/pdf/1211.0586#page=2
[nash]: https://doi.org/10.2307/1969840
[kuiper1]: https://doi.org/10.1016/S1385-7258(55)50075-8
[kuiper2]: https://doi.org/10.1016/S1385-7258(55)50093-X
[gromov]: https://doi.org/10.1007/978-3-662-02267-2
[petrunin]: https://doi.org/10.1090/S1061-0022-2011-01169-0
[petrunin-preprint]: https://arxiv.org/abs/1003.5621
[py]: https://doi.org/10.1090/spmj/1381
[lectures]: https://arxiv.org/abs/1405.6606
[pro]: https://doi.org/10.1515/agms-2015-0019
[pro-preprint]: https://arxiv.org/abs/1312.0145
[complex]: https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Convex/SimplicialComplex/Basic.html#Geometry.SimplicialComplex
