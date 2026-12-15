# Demaine seventy-vertex port record

Prepared by Arseniy Akopyan.

## Source

The source is Erik D. Demaine's `ununfoldable-convex`, commit
`4b8b13921afae12db4207e5b34499f81e5137086` (14 December 2026):
https://github.com/edemaine/ununfoldable-convex/tree/4b8b13921afae12db4207e5b34499f81e5137086.

The selected target is `Durer.Champions.Tet70ZeroDeg3`. Its minimal local
closure contains 68 Lean modules and 5,598,987 source bytes. Every copied
module matches the pinned Git tree blob; SHA-256 hashes and the full import
graph are in `verification/demaine_source_receipt.json` in the project root.
All 68 upstream Lean files are unchanged. The upstream Apache 2.0 license is
preserved in `provenance/Demaine_LICENSE.txt`.

The cap templates and Lean proof are Demaine's. The two-strong/two-weak
arrangement is due to Takumi Shiota and Tonan Kamata, as acknowledged by
Demaine. The local `Bridge` modules transfer that result to the sheet minimum
and geometric polyhedron types of the Anti-Dürer project.

## Verified local build

The upstream project specifies Lean 4.35.0. This isolated port uses Lean
4.35.0-rc2 and Mathlib revision
`065356127b1dc0016f66b7283ce0ce2c4055aa55`. Existing Mathlib package objects
were read through `LEAN_PATH`; no shared package build or source mutation
was performed. Each source was compiled directly with:

```
lean --threads=1 --memory=3072 -Dpp.unicode.fun=true -DrelaxedAutoImplicit=false
```

All 68 module compilations completed with exit 0, followed by successful
compilation of `Bridge.DemaineCompatibility`, `Bridge.Demaine70`, and
`Audit70`. The bundled records are `verification/demaine_port_build.log`,
`verification/demaine_port_status.json`, and
`verification/demaine_seventy_axioms.log`. They retain the build progress,
per-module source hashes and exit statuses, and the final axiom output.

The axiom audit reports exactly `[propext, Classical.choice, Quot.sound]` for
all five checked statements:

- `Durer.Champions.Tet70ZeroDeg3.tet70_zerodeg3_counterexample`;
- `AntiDurer.K_gt_one_of_demaine_noNet`;
- `AntiDurer.antiDurer_vertices_seventy`;
- `AntiDurer.antiDurer_geometric_seventy`;
- `AntiDurer.antiDurer_strict_geometric_seventy`.

In particular, the first local witness theorem proves the existence of a
finite set consisting of exactly 70 genuine rational vertices with `1 < K S`.
The geometric and strict-sheet versions give the corresponding polyhedron
witness with at most 70 actual vertices. The predicate conversion uses
judgmental equality of the shared geometric definitions, followed by the
existing triangulated-face compatibility theorem and positivity of `K`.

This record certifies the local Lean compilation and axiom inspection.
Consolidated root builds, independent second-kernel checks, the official
Palomar sandbox gate, and public submission are separate operations; no
outcome for them is asserted by this port record.

## Integration

The 68-module `Durer/` tree is included unchanged. The two local adapters
were renamed to `AntiDurer/DemaineCompatibility.lean` and
`AntiDurer/Demaine70.lean`; only the latter's import was changed from
`Bridge.DemaineCompatibility` to `AntiDurer.DemaineCompatibility`.
The four exported theorem names are unchanged. The root Lake project
registers the `Durer` library with the options above. The source receipt and
upstream license are preserved at the paths given in this record. The
isolated project configuration, package symlink, and build cache are not
part of the source package.
