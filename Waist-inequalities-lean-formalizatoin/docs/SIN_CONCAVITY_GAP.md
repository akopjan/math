# What goes wrong with the paper's `sin`-concavity argument

> **Update.** The key lemma `sphereMeasure_inter_tube_quasiconcave` is now proved in Lean (`HemisphereCase.lean` for `r = π/2`, `CapQuasiconcave.lean` for `0 ≤ r < π/2`); the project contains no `sorry`. The text below describes an earlier stage.

## What the paper does

Each piece of the partition is a thin convex "pancake" near a great `k`-sphere. Its mass,
projected onto that `k`-sphere, has a density that is `sin^{n-k}`-concave (Brunn's principle).
The center of the piece is the point where this density is largest. Lemmas `compa` and `imp`
then give the local estimate

    W(r) · vol P ≤ vol 𝕊ⁿ · vol(P ∩ cap(c, r)) (+ small error).

The topological step (Borsuk–Ulam for partitions) needs every piece to have centers with
equal values of `f`.

## What is correct

Taken one piece at a time, the argument works. It is formalized and proved:

* `SinPowConcaveOn.compa`, `SinPowConcaveOn.imp`;
* `local_estimate_cone`;
* `thin_piece_local_estimate`;
* `thin_pancake_centers`.

The only flaw found in the lemmas themselves is small: lemma `minima` is false for the zero
function. A corrected version is proved.

## What is missing: continuity of the center

The topological step uses a test map built from `f(center(piece))`. This map has to be
continuous in the cutting parameters. The paper takes this for granted, but the
maximal-density center is not continuous, for two reasons.

1. **It depends on a choice of subspace.** The density is defined only after picking a
   `(k+1)`-dimensional subspace `F` near which the piece lies. For a fixed `F` the maximum is
   unique and stable (`CenterUniqueness.lean`). A degenerate piece, however, may lie close to
   many different `F` at once, for example when it is nearly `(k-1)`-dimensional. The
   transversal section functions for two such `F` can peak at far-apart points, and no
   canonical continuous choice of `F` exists.
2. **`sin`-concavity is the wrong kind of concavity for a selection argument.** It makes the
   *density* quasi-concave. A continuous selection, as in Klartag's Euclidean proof, instead
   needs the set of good centers to be convex. Klartag gets this from Prékopa–Leindler:
   `x ↦ ν(x + rB)` is a convolution of log-concave functions, hence log-concave. On the sphere,
   the corresponding statement is that `x ↦ vol(P ∩ cap(x, r))` is quasi-concave along
   geodesics. This is `sphereMeasure_inter_tube_quasiconcave`, and it does not follow from
   `sin`-concavity, because caps around different centers are not translates of one another
   in any chart.

## Natural proof attempts that fail

* **Geodesic interpolation (spherical Brunn–Minkowski).** Take two points at transverse offset
  `δ` from `x` and from `y`. The geodesic midpoint between them lies at distance about
  `δ / cos(L/2)` from the midpoint of `[x, y]`, where `L` is the distance from `x` to `y`.
  So the midpoint set of `cap(x, δ)` and `cap(y, δ)` is not inside `cap(midpoint, δ)`, even
  when `P` is the whole hemisphere.
* **Gnomonic chart with Minkowski averages.** In the chart, the average of the images of the
  two caps sticks out of the middle cap, because `tan` is convex:
  `(tan(r - L/2) + tan(r + L/2)) / 2 ≥ tan r`.
* **Cylindrical coordinates around the great circle through `x` and `y`, plus
  Borell–Brascamp–Lieb.** Here rotations become translations and the cap windows form a convex
  set. The image of `P` is convex only over the arc of that great circle which lies in `P`.
  So this approach proves the lemma only when that arc reaches at least `r` beyond both `x`
  and `y`. That is not the general case.

## Historical Status (Now Resolved)

At the time this note was originally drafted, the key lemma was the only remaining `sorry` in the
proof of Theorem 1.1 for `1 < k < n`. As noted at the top of this file, `sphereMeasure_inter_tube_quasiconcave`
has since been completely proved in Lean (`HemisphereCase.lean` and `CapQuasiconcave.lean`), and the
project is now `sorry`-free.

Prior to the formal proof, numerical searches for counterexamples on 𝕊² (exact 1-D quadrature with local
optimization) and on 𝕊³ (Monte Carlo) found none; apparent violations from coarse grids
turned out to be numerical artifacts.
