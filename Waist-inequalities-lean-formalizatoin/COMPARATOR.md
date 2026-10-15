# Verification with Comparator

This repository uses [Comparator](https://github.com/leanprover/comparator) to mechanically verify the formal statements and axiom hygiene of the main results.

## Overview of Comparator Files

* **`Challenge.lean`** — Formal statements of the nine headline waist inequalities, stated with `sorry`.
  Crucially, `Challenge.lean` imports **only Mathlib** (`public import Mathlib`), containing no dependencies on local project code. This guarantees to external reviewers that the challenge statements are self-contained and standard.
* **`Solution.lean`** — The same nine theorems with complete formal proofs, exported from `RequestProject/Waists/Main.lean`, `RequestProject/Waists/Ellipsoid.lean`, and `RequestProject/Waists/SphereHausdorff.lean`.
* **`comparator.json`** — Configuration specifying the compared theorems and restricting permitted axioms strictly to the classical foundations (`propext`, `Quot.sound`, `Classical.choice`).

## Compared Theorems

| # | Declaration in `namespace Waists` | Mathematical Statement | Classical Reference |
|---|---|---|---|
| 1 | `sphere_waist` | Waist of the round sphere $\mathbb{S}^n$ (tubular volume) | Gromov (2003); Memarian (arXiv:0911.3972) based on Klartag |
| 2 | `sphere_hausdorff_waist` | Hausdorff waist of the sphere $\mathbb{S}^n$ ($\mathcal{H}^{n-k} \ge \frac{1}{12 \cdot 4^n \cdot 3^k}$) | Gromov (2003, conjecture); Akopyan modification of Klartag's argument |
| 3 | `gauss_waist` | Gaussian waist inequality on $(\mathbb{R}^n, \gamma_n)$ | Gromov (2003); Klartag (arXiv:1608.04121) |
| 4 | `cube_waist` | Waist of the unit cube $(0,1)^n$ (Minkowski content $\ge 1$) | Klartag (arXiv:1608.04121) |
| 5 | `ball_waist` | Waist of the Euclidean ball $B^n(R)$ | Akopyan–Karasev (arXiv:1608.06279) |
| 6 | `sphere_ball_waist` | Waist of a spherical ball ($R < \pi$ in $\mathbb{S}^n$) | Akopyan–Karasev (arXiv:1702.07513) |
| 7 | `hyp_ball_waist` | Waist of a hyperbolic ball in $\mathbb{H}^n$ | Akopyan–Karasev (arXiv:1702.07513) |
| 8 | `ellipsoid_waist` | Waist of an ellipsoid ($\mathcal{M}_*^k \ge a_1 \cdots a_{n-k} \operatorname{vol} B^{n-k}(1)$) | Akopyan–Karasev (arXiv:1608.06279, Corollary 1) |
| 9 | `box_waist` | Waist of a box / parallelotope ($\mathcal{M}_*^k \ge a_1 \cdots a_{n-k}$) | Akopyan–Karasev (arXiv:1608.06279, Corollary 2) |

## Running the Verification

Verification requires [Comparator](https://github.com/leanprover/comparator), `lean4export`, and a sandbox environment (`landrun`) in `PATH`:

```sh
lake build Challenge Solution
lake env /path/to/comparator comparator.json
```

Expected result:
```text
Your solution is okay!
```

### Axiom Verification

Every theorem in `Solution.lean` is mechanically checked to ensure zero unproven sorries and no non-standard axioms. Checking `#print axioms` verifies:
```lean
'Waists.sphere_waist' depends on axioms: [propext, Classical.choice, Quot.sound]
'Waists.sphere_hausdorff_waist' depends on axioms: [propext, Classical.choice, Quot.sound]
...
```
No custom axioms, unverified external axioms, or inconsistent hypotheses are introduced.

