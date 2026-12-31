# Phase 2 verification record

Lean and Mathlib are pinned to 4.37.1. The SHA-256 of the frozen Challenge is
`7043053ffdeddb3ec3ced3e88175285b86e2f003d35c0f9ee0a7e99251f5a950`.
This repository is a standalone Lean 4 package.

## Proof dependencies

| Stage | Checked implementation |
|---|---|
| Euclidean ball image | `BiLipschitzExtension/Topology/Sperner.lean` derives no retraction and the ball image estimate. It uses an MIT-licensed Lean proof of Kuhn's cubical Sperner lemma, ported from [harfe/fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c). Each vendored source carries the notice and revision. The affine-ball step uses Mathlib's Rademacher theorem. |
| Bounded smooth charts | `Charts/Initial.lean` provides the initial field. `Charts/TangentialKernel.lean` constructs each oscillation, bounds the slow error independently of the frequency, and preserves the unaffected columns. `Charts/NormalKernel.lean` completes the normal derivative and preserves the old regular region. `Charts/WindowGeometry.lean` proves local finiteness and pairwise disjointness of the dyadic windows, and `Charts/WindowBounds.lean` transfers the all-order estimates to the whole half-space. `Charts/Assembly.lean` and `Charts/Charts.lean` produce uniform inverse charts. |
| Cubical holes and the product | `Collar/Fill.lean` implements cutoff dilations and finite exact collar correction, then controls all shrinking annuli. `Product/FilledLift.lean` normalizes and fills each box, proves agreement across nonconforming faces, preserves the end collar and obtains the exact pole conjugacy. `Product/Correction.lean` transfers the lifted estimates through the tapered inversion and uses the ball image theorem for global surjectivity. |
| Finite and lattice gluing | `Grid/Boundary.lean` uses the trimmed coordinate products to build finite boundary corrections. `Grid/Faces.lean` and `Grid/Skeleton.lean` give the equal-dimensional overlap geometry and global induction. The compactness of local models is in `Compact/Models.lean`, and `Grid/Approximation.lean` performs the final rescaling. |
| Exact extension | `Points/Matching.lean` proves matching via uniform packing, clearance, coloring and supported short moves. `Points/ExtensionBridge.lean` controls the coarse nearest-point extension and composes the resulting maps with a distortion bound independent of the input net and map. |

The normal step puts its small scalar cutoff directly into the displacement and
matrix update. On its core that scalar equals the normalized normal
coordinate. Away from the core the exact derivative equation is required only
on previously regular open sets, where the deviation and its derivative
vanish. The build uses no Lipschitz deformation, annulus, immersion, or
h-principle theorem.

## Reproduction

Run these commands at the repository root with the pinned toolchain.

```sh
lake exe cache get
lake build Challenge Solution
lake env lean Challenge.lean
python3 scripts/check.py
python3 scripts/check_signatures.py
python3 scripts/check_axioms.py
```

For the additional metadata and source checks, pass the pinned upstream schema
and verifier checkout described in [Build.md](Build.md) to `scripts/check.py`.
See [Implementation.md](Implementation.md) for the original 29-signature plan
and [Manuscript.md](Manuscript.md) for the informal proof.

## Verified results

- `lake build Challenge Solution` completed successfully with 6,132 jobs.
- `lake env lean Challenge.lean` reported the one intentional statement hole.
- `lake env leanchecker Solution` replayed the solution declaration successfully.
- The axiom audit passed for 408 public declarations, including the complete
  `BiLipschitzExtension.extension`. All 138 prior axiom closures match v0.2.0. The extension
  uses only `propext`, `Classical.choice` and `Quot.sound`.
- Direct `leanexport` completed with the exact `BiLipschitzExtension.extension` theorem as
  the final record and no exporter errors (pre-rename verification; re-verified after
  renaming to `BiLipschitzExtension` via `lake build Challenge Solution` (6,132 jobs),
  `lake env lean Challenge.lean`, `lake env leanchecker Solution`,
  `scripts/check.py`, `scripts/check_signatures.py`, and `scripts/check_axioms.py`
  (408 public declarations) on macOS arm64).
- The original 29 signature types elaborate. The pinned Palomar metadata,
  Comparator configuration, and source checks passed for 67 Lean files.

The Comparator verdict remains unverified. Previous attempts in this cloud
environment reached bubblewrap but failed during its sandbox setup. The final
invocation under the read-only profile stopped earlier because the driver
could not create its temporary directory. Run `python3 scripts/compare.py`
on a supported Linux host. No sandbox fallback was used.
