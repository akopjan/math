# Verification record

Prepared by Arseniy Akopyan.

This record distinguishes source compilation, comparison of the mathematical
statements, proof-data checking, and the complete Palomar submission workflow.
One successful check does not stand for all four.

## Fixed sources

| Component | Exact revision |
|---|---|
| Lean source toolchain | `4.35.0-rc2`, commit `11acb17ec6b07a8f9e9173e6845197929540936b` |
| Mathlib | `065356127b1dc0016f66b7283ce0ce2c4055aa55` |
| Barish local obstruction | `132dd0d232c418237538c28371c514cc646e8d7a` |
| Demaine smaller counterexample | `4b8b13921afae12db4207e5b34499f81e5137086` |
| Palomar verifier and checker manifest | `e54accd4d2753bddebc7a485cad6f6ca73ec6df5` |
| Formalization metadata schema | `99c678e569c7c4c0772db297c5ddd5e4c9b6322e` |

The 172 files in `FlatDurer/` and the root `FlatDurer.lean` match their
pinned upstream Git blobs byte for byte. The receipt is
`verification/barish_source_receipt.json`. Mathlib has no tracked source
changes. The smaller-counterexample port retains the upstream mathematical
source; its final source receipt is recorded with the build evidence.

## The statement that is compared

`Challenge.lean` contains the definitions and three intentional theorem
placeholders. `Solution.lean` proves these same declarations:

- `AntiDurer.unbounded_sheet_number`;
- `AntiDurer.rational_vertex_bound`;
- `AntiDurer.finite_sheet_number`.

The Solution does not import the Challenge. The Comparator configuration has
an empty `definition_names` list. In this API, names listed there would be
definition holes; leaving the list empty ensures that the fixed definition
bodies in the statement dependency closure are compared. The permitted proof
axioms are exactly `propext`, `Classical.choice`, and `Quot.sound`.

## Earlier complete proof checks

Before the final publication refinements, the unboundedness proof and its
geometric interpretation passed the following independent runs:

| Check | Result | Evidence |
|---|---|---|
| Full source build of the core theorem | Exit 0 | `verification/build_core.log` |
| Full source build including geometric polyhedra | Exit 0 | `verification/build_geometric.log` |
| Full source build including the strict-contact convention | Exit 0 | `verification/build_strict.log` |
| Fresh Lean kernel replay of the core export | Accepted, exit 0 | `verification/kernel_recheck.log` |
| NanoDa replay of the core export | 34,516 declarations checked, exit 0 | `verification/nanoda_recheck.log` |
| Fresh Lean kernel replay including the geometric theorem | Accepted, exit 0 | `verification/kernel_geometric.log` |

NanoDa reported one pretty-printer warning, `Unable to print axioms`, and no
typechecker errors. The separate axiom inspection supplies the axiom record.
These earlier runs do not, by themselves, certify later quantitative additions.

The core export had SHA-256
`6d280ffffc076e5a1a22bbc9fd5518e028b10fe5cb1389d70f6ed089c4507fa6`.
The geometric export had SHA-256
`0a2c00b1e8702e43c33eeff81f365c65ab71049f15cb22dd93230667c77632e2`.
Raw proof exports are generated from source and are excluded from the source
archive because of their size.

## Final publication checks

The final source includes all eight rectangular estimates, the seventy-vertex
case, the fixed publication budget, and the three standalone challenge results.

| Check | Result | Evidence |
|---|---|---|
| Consolidated `lake build Challenge Solution AntiDurer Durer` | Exit 0; 3,679 jobs | `verification/build_final_publication.log` |
| Final theorem and axiom inspection | Exit 0; only the three standard axioms | `verification/axioms_final_publication.log` |
| Export of the consolidated Challenge and Solution | Both exit 0 | `verification/final_export_receipt.json` |
| Comparison of the three theorem types, fixed definitions, primitives, and permitted-axiom dependencies | Passed, exit 0 | `verification/comparison_final_publication.log` |
| Identity of isolated and consolidated exports | Both files have identical SHA-256 hashes and target order | `verification/final_export_identity.json` |
| Final source preflight | Passed for 306 Lean files | `verification/source_preflight.json` |
| Metadata schema and Palomar metadata validation (earlier pre-publication snapshot `475be26c...`) | Passed on the `2026-12-15T18:37:27Z` metadata snapshot (`475be26c9fdb286af3643f9261a1f677cf33cd9378ad9328319f5a41379ed24b`) prior to post-audit `README.md` and `formalization.yaml` edits; current metadata is validated by the official Palomar submission pipeline | `verification/metadata_validation.json` |
| Fresh Lean kernel replay of the final Solution export | Accepted, exit 0 | `verification/kernel_final_publication_sequential.log` |
| Independent con-ron replay in verified mode, one worker | Accepted all 40,227 declarations, exit 0 | `verification/con_ron_final_publication_retry.log` |

The first final-publication replay sessions were lost before either recorded
a verdict or exit status. Their incomplete logs are retained as
`verification/kernel_final_publication.log` and
`verification/con_ron_final_publication.log`; neither acceptance nor rejection
is inferred from them. The observations are recorded in
`verification/kernel_first_attempt_interruption.json` and
`verification/con_ron_first_attempt_interruption.json`. The retries listed
above check the unchanged consolidated Solution export directly.

A second Lean replay was deliberately interrupted with Ctrl-C as available
memory fell during concurrent checking. Its execution session returned status 1
and no proof verdict. This resource-scheduling interruption is recorded in
`verification/kernel_second_attempt_interruption.json`; it is not a proof
rejection. The final Lean replay then ran alone and accepted the export, with exit status 0, in 2411.92 seconds.

The successful independent replay took 862.36 seconds and completed at
19:24:32 UTC on 15 December 2026. Its explicit conclusion was
`accepted 40227 declarations (--verified)`. The resource log records the
concurrent-to-sequential scheduling change; it does not substitute for a
checker verdict. No con-leche fallback was needed.

The machine-readable local build-and-replay receipt is `verification/final_checks.json`. It binds the completed Lean compilation, export comparison, and kernel replay checks to the unchanged 306 Lean source files, `comparator.json`, proof exports, and checker binary from the `2026-12-15T20:05:12Z` verification snapshot. The local metadata validation receipt `verification/metadata_validation.json` (for `formalization.yaml` digest `475be26c9fdb286af3643f9261a1f677cf33cd9378ad9328319f5a41379ed24b`) and the prose/source audit receipt `verification/publication_source_audit.json` (which also records the earlier `README.md` digest `8acc31f8de123ffbd7536b635d6d264be8698a8b14a220cfed29d365c257bf84`) check that earlier pre-publication snapshot rather than subsequent edits to `README.md` and `formalization.yaml`. None of the 306 Lean files or `comparator.json` changed after those checks, and `SOURCE_MANIFEST.json` records the current SHA-256 digests of all distributed files.

The final Challenge export is 82,781,061 bytes, with SHA-256
`dec1d3e0b16530ca6dc479e1a4a8f45789b1a8e5a6726383b42d1937cc736677`.
The final Solution export is 472,462,951 bytes, with SHA-256
`15302e341da0ab668212dfd164fe3d38b93cf611ca6bd01713a202f308ffe512`.
It includes the three challenge results and nine additional interpretation
and supremum results listed by `scripts/export_proofs.py`.

To overlap validation with the last source build, the six publication modules
were also compiled from an exact source snapshot in an isolated object
directory. The isolated and consolidated Lake-build exports were independently
hashed and found identical, with the same target order. The initial fresh
kernel attempt read the isolated Solution export; the two final replay retries
read the consolidated Solution export directly.
The snapshot, compilation, and export receipts are preserved as
`verification/isolated_*` files. No cached build trace was substituted for a
source build.

The standalone Challenge is 182 lines and 8,151 bytes. A separate source audit
checks all 17 definition bodies against their proof-library counterparts and
reviews the interpretation of the minima and vertex bounds. This source audit
is distinct from the successful proof-export comparison. See
`verification/publication_source_audit.json`.

## The sandbox limitation

The normal command `lake comparator --config comparator.json` was attempted.
Its Linux sandbox failed before compilation or comparison:

```text
bwrap: Failed to mount tmpfs: No such file or directory
error: Child exited with 1
```

The recorded exit status is 1. See `verification/comparator_sandbox.log`.
The sandbox was not disabled or replaced. Accordingly, **the complete
sandboxed Comparator pipeline has not passed in this environment**.

For the comparison phase alone, `scripts/CompareExports.lean` calls the
installed, pinned `Lake.Check.compareAt` and `Lake.Check.checkAxioms` APIs.
It imports only trusted installed Lake/Lean code and reads the two exports
as data. It does not import project modules or evaluate the project Lake
configuration. It checks the selected theorem types, the permitted-axiom
types, the fixed definition bodies in the relevant closure, the installed
primitive targets, and the Solution's axiom dependencies.

The helper was tested on identical trusted exports and seven negative controls,
including changed theorem types, changed fixed definition bodies, malformed
input, definition holes, and an unexpected axiom. All controls produced the
expected outcomes. See `verification/compare_exports_validation.json` and
the accompanying log. This is a comparison check, not a replacement verdict
for the blocked sandboxed workflow. Kernel replay is recorded separately.

## Reproduce the checks

Install the toolchain named in `lean-toolchain`. From the project root:

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build
lake env lean VerifyAntiDurer.lean
python3 scripts/preflight.py --report source_preflight.json
python3 scripts/export_proofs.py --output exports
LEAN_NUM_THREADS=1 lake env leanchecker --from-export exports/solution.ndjson
lake comparator --config comparator.json
```

The last command needs a functioning `bubblewrap` environment. A normal
Palomar run also downloads the independent checker selected for this source
toolchain. At the pinned verifier revision, its binary is distributed in the
Lean `v4.37.0-rc2` release, commit
`97c12b4b3a30da846df0acb6ea9bedffa21428ea`. This checker release is distinct
from the source compilation toolchain. Its authenticated binary hashes and
download provenance are in `verification/checker_receipt.json`.

To replay an existing export with that independent checker:

```sh
con-ron --verified --jobs=1 --progress=10s exports/solution.ndjson
```

The data-only comparison helper can be run with a trusted-only search path,
where `TRUSTED_LEAN_PREFIX` denotes the installation directory of the pinned
source toolchain:

```sh
LEAN_NUM_THREADS=1 LEAN_PATH="$TRUSTED_LEAN_PREFIX/lib/lean" \
  "$TRUSTED_LEAN_PREFIX/bin/lean" \
  --load-dynlib "$TRUSTED_LEAN_PREFIX/lib/lean/libLake_shared.so" \
  --run scripts/CompareExports.lean comparator.json \
  exports/challenge.ndjson exports/solution.ndjson
```

At the time the local verification receipts in `verification/` were recorded
(15 December 2026), no public repository push or Palomar registration had yet
been performed. Subsequent post-receipt edits modified only documentation and
metadata (`README.md`, `formalization.yaml`, `VERIFICATION.md`, the snapshot
annotations in `verification/final_checks.json` and
`verification/publication_source_audit.json`, and `SOURCE_MANIFEST.json`); all
306 Lean source files and `comparator.json` remain byte-for-byte identical to
the verified build and kernel-replay snapshot.
