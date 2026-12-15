# The Anti-Dürer Theorem

Prepared by Arseniy Akopyan.

This repository contains a Lean 4 proof of the [Anti-Dürer conjecture](https://en.etudes.ru/etudes/durer-conjecture/6/), proposed by Nikolai Dolbilin in 2006:

> For every natural number $n$, there exists a convex polyhedron whose edge unfolding requires more than $n$ connected, nonoverlapping pieces.

An analogous result for nonconvex polyhedra with convex faces was proved by [Alexey Glazyrin and Alexey Tarasov (2009)](https://doi.org/10.1070/RM2009v064n03ABEH004623).

Building on [Robert D. Barish's counterexample to Dürer's conjecture (2026)](https://github.com/RBarish-UTokyo/Durer-Counterexample-Lean4), we prove that

$$4393\left\lceil\frac{n}{24}\right\rceil+1$$

vertices suffice for every $n\geq1$. For $n=1$, [Erik D. Demaine's construction](https://github.com/edemaine/ununfoldable-convex) improves the bound to 70 vertices. All vertices can be chosen to have rational coordinates.

## Repository

- [`Challenge.lean`](Challenge.lean) — formal statements.
- [`Solution.lean`](Solution.lean) — formal proofs.
- [`PROOF.md`](PROOF.md) — mathematical exposition.
- [`REFERENCES.md`](REFERENCES.md) — bibliography and attribution.

The proof has been verified by the Lean kernel and the independent `con-ron` kernel, without additional axioms or `sorry` in the proof.
