# Piercing boxes in high dimension

**Arseniy Akopyan**

Take a finite family of axis-parallel boxes in $\mathbb R^d$. Suppose that among any three of them, two meet.
How many points might we need to hit every box? In the worst case the answer
grows as $d^{1+o(1)}$. Allowing three pairwise disjoint boxes leaves the
exponent unchanged. Allowing four raises it to two.

More generally, **the exponent increases by one each time the packing bound
reaches a power of two**.

## The theorem

A box is a product of closed intervals $[a_i,b_i]$ with real endpoints
$a_i\le b_i$. A side may have length zero. Boxes that touch at the boundary
intersect. For a finite family $\mathcal F$ of such boxes, let

- $\nu(\mathcal F)$ be the largest size of a pairwise disjoint subfamily,
- $\tau(\mathcal F)$ be the fewest points needed to meet every box.

Write $f(k,d)$ for the maximum of $\tau(\mathcal F)$ over families in
$\mathbb R^d$ with $\nu(\mathcal F)\le k$. For every **fixed** integer $k\ge1$,

$$
f(k,d)=d^{\lfloor\log_2 k\rfloor+o(1)}
\qquad\text{as }d\to\infty.
$$

Here is exactly what [`piercing_boxes`](Challenge.lean) says. Put
$r=\lfloor\log_2 k\rfloor$. For every real $\varepsilon>0$ there is a threshold
$D=D(k,\varepsilon)$ such that **both** of the following hold in **every**
dimension $d\ge D$.

1. Every family with $\nu(\mathcal F)\le k$ can be pierced by at most
   $d^{r+\varepsilon}$ points.
2. There exists a family with $\nu(\mathcal F)\le k$ for which every piercing
   set has at least $d^{r-\varepsilon}$ points.

The family in the lower bound may depend on the dimension. Equivalently,
$\log f(k,d)/\log d$ tends to $r$. This determines the exponent and leaves
open the size of any subpolynomial factor. When $k=1$, pairwise intersection
gives a common point by taking the largest lower endpoint in each coordinate,
so $f(1,d)=1$.

In the Hadwiger–Debrunner notation for boxes, $f(k,d)=\mathrm{HD}_d(k+1,2)$.
The shift by one matters. Asking that every $p$ boxes include an intersecting
pair forbids a packing of size $p$, so the exponent is
$\lfloor\log_2(p-1)\rfloor$.

## Where the exponent comes from

**The upper bound.** [Fon-Der-Flaass and Kostochka](https://doi.org/10.1016/0012-365X(93)90587-J)
introduced the cutting argument used here. Its recurrence also appears in
[Akopyan, Proposition 1](https://arxiv.org/pdf/0706.3405v4#page=2).
If the packing number is less than $2^{r+1}$, a cut perpendicular to an axis
can leave fewer than $2^r$ pairwise disjoint boxes strictly on either side.
The boxes that meet the cut can be pierced in dimension $d-1$.
Induction in [Slicing.lean](Slicing.lean) gives $f(k,d)\le 2^r(d+1)^r$.
This finite bound also shows that the maximum defining $f$ exists, since
the possible piercing numbers are integers.

**The lower bound.** The challenge is to make every point miss most boxes
while preventing a large packing. For $k=2$, the 1993 bounds were
$\Omega(\sqrt d/\log d)$ and $d+1$ (see [Tomon, §1.1](https://arxiv.org/pdf/2209.09887#page=2)).
The construction here reaches the exponent of the upper bound for every $k$.
It suffices to construct examples with packing number at most $2^r$.

- [Encoding.lean](Encoding.lean) represents a box by a word over $0,1,*$,
  standing for $[0,1]$, $[2,3]$ and $[0,3]$. Two boxes are disjoint exactly
  when their words specify opposite bits somewhere. Rounding each coordinate
  to $0$ or $3$ preserves every box containing the point. It therefore suffices
  to control how many boxes contain each corner.
- To bound a packing, give each disjoint pair a color witnessing a conflict.
  Each box has a distinct [polynomial](PolynomialLabels.lean) of degree at most $r$
  and a sign for each color. At the evaluation point for the witnessing
  color, the two polynomials agree and the signs are opposite.
  [Auxiliary sets](Masks.lean) and the [tests](Clique.lean) rule out triangles
  of three different colors. A [monochromatic connected spanning subgraph](Gallai.lean)
  then gives one evaluation common to the whole packing. Split by its sign
  and repeat inside each part. Each split uses a fresh color along its branch.
  If two boxes remained together after $r$ splits, their own conflict
  would give one more common evaluation. Agreement at $r+1$ distinct
  points forces equal polynomials. Thus the packing has at most $2^r$ members.
- To bound the depth at a corner, first choose the auxiliary sets by
  [finite sampling](MaskRows.lean). For a fixed corner, either many signs
  are forced or many auxiliary symbols can be recovered from the remaining
  ones. The [recovery lemma](Witnesses.lean) makes this simultaneous, and
  [counting the compatible choices](LocalCounting.lean) makes each corner
  sufficiently unlikely to hit many boxes. A [second sampling argument](SampledFamily.lean)
  bounds the depth at every corner at once.

Concretely, [Lower.lean](Lower.lean) gives $n^{r+1}$ boxes of depth at most
$d$ in selected dimensions $d$, so at least $n^{r+1}/d$ points are needed.
The ratio $\log n/\log d$ can be made arbitrarily close to one. The logarithms
of successive selected dimensions have ratio tending to one.
[Extension.lean](Extension.lean) adds zero coordinates, and
[Asymptotic.lean](Asymptotic.lean) uses this to fill all gaps between the
selected dimensions.

## Further reading

**The same function in the other limit.** When $d\ge2$ is fixed and $k$ grows,
the constants in the estimates may depend on $d$. This is why a tight estimate
in that setting does not determine the exponent above.

- [Gyárfás and Lehel (1985)](https://doi.org/10.1016/0012-365X(85)90045-7)
  studied covering and coloring for relatives of intervals.
  [Károlyi (1991)](https://doi.org/10.1007/BF02280661) gave a recursive upper bound.
  See also [Akopyan (2007, revised 2008)](https://arxiv.org/abs/0706.3405v4)
  and the [journal version](https://doi.org/10.1134/S0001434608010161).
- [Chudnovsky, Spirkl and Zerbib (2018)](https://arxiv.org/abs/1705.00089)
  treat families with additional geometric structure.
  [Tomon (2023)](https://doi.org/10.1016/j.aim.2023.109360)
  proved superlinear lower bounds in fixed dimensions at least three
  ([open version](https://arxiv.org/abs/2209.09887)).
- [Rao, Eom and Kim (October 2026)](https://arxiv.org/abs/2610.16703)
  improved the upper bounds and studied products of trees.
  [Zerbib (December 2026)](https://arxiv.org/abs/2612.25000)
  obtained a linear upper bound in the plane.
- The [18 December 2026 preprint by Keller and Zerbib](https://hexagonmath.org/2612.03695v1)
  gives $\mathrm{HD}_d(p,2)=\Theta_d(p(\log p)^{d-2})$ for fixed $d\ge2$
  as $p$ grows ([PDF](https://hexagonmath.org/pdf/2612.03695v1)).

**The planar problem.** For the general setting see
[Hadwiger and Debrunner (1957)](https://doi.org/10.1007/BF01898794)
and [Eckhoff's survey](https://doi.org/10.1007/978-3-642-55566-4_16).
[Wegner's proposed bound](https://doi.org/10.1007/BF03008396) motivated
[Chen and Dumitrescu (2020)](https://doi.org/10.1016/j.disc.2020.112091)
and the 2026 counterexamples of
[Ajwani, Gajjala, Raman and Ray](https://arxiv.org/abs/2606.17854v2) and
[Bal](https://arxiv.org/abs/2607.11318v2).
Recent lower bounds include [Keller (18 December)](https://hexagonmath.org/2612.03824v1)
for general rectangles and [Wu and Yao (19 December)](https://hexagonmath.org/2612.04225v1)
for triangle-free families. See also [Govindarajan and Sreesankar](https://hexagonmath.org/pdf/2612.04234v1)
for algorithms that approximate the minimum piercing number.

**Graph theory behind the construction.** See
[Gyárfás and Simonyi](https://doi.org/10.1002/jgt.20001) on colorings without
rainbow triangles, [Johnson and Markström](https://arxiv.org/abs/1110.4283)
on subcube intersection graphs and [Pinto](https://arxiv.org/abs/1307.6363)
on biclique covers.

## Checking the proof

The project pins Lean 4.37.0 and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a).
From the project root, with Lean and Lake installed, run

```sh
lake exe cache get
lake build Challenge Solution
lake env lean Solution.lean
```

[Challenge.lean](Challenge.lean) contains just the statement and the deliberate
`sorry` used for comparison. [Solution.lean](Solution.lean) proves the same
statement independently of Challenge. It imports the proof modules and prints
the three standard axiom dependencies, `propext`, `Classical.choice` and
`Quot.sound`. The solution contains no proof holes or extra axioms.

In Lean, `Set.Icc a b` uses the coordinatewise order on `Fin d → ℝ`.
Every subfamily is finite, so `G.ncard` counts its boxes. Finite piercing sets
suffice because from any piercing set one can keep just one witness per box.

[Local verification](verification.txt) includes a comparison of the two
exports with Lake Comparator and an independent replay with con-ron.
The [manual GitHub workflow](.github/workflows/palomar-preflight.yml)
runs Palomar's full mechanical preflight on a public commit when triggered
by an authorized maintainer. It does not submit the project for registration.

## Provenance

Arseniy Akopyan supplied the fixed-packing question in his research notes and
directed the investigation. The general lower-bound argument was developed in
discussion with OpenAI ChatGPT, which also wrote and revised the Lean proofs.
The slicing argument is adapted from the literature above. All mathematical
steps needed here are proved in Lean using Mathlib.

[Zerbib's account](https://hexagonmath.org/2612.01301v2) reports a separate
Lean verification of the planar result. This project uses no code from that
development. We know of no earlier formalization of the fixed-packing exponent.
Priority remains unverified. The project has not had independent human peer review.

[Formalization metadata](formalization.yaml) · [MIT license](LICENSE)
