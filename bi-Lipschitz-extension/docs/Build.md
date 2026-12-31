# Verification record · Phase 1 checkpoint v0.1.0

Test platform: Linux x86-64, Debian 13, 2026-12-31 UTC. This record concerns the package root containing `comparator.json`. The package is separate from all other projects. The build directory and the downloads are disposable.

## Provenance and reproducibility

| Component | Value |
|---|---|
| Lean release | `leanprover/lean4:v4.37.1` |
| Lean commit | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| Linux release archive | [lean-4.37.1-linux.tar.zst](https://github.com/leanprover/lean4/releases/tag/v4.37.1) |
| SHA-256 checked against the [official release API](https://api.github.com/repos/leanprover/lean4/releases/tags/v4.37.1) | `dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1` |
| Lake | `5.0.0-src+6be762c` |
| Mathlib | [v4.37.1](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) |
| Mathlib's own [toolchain file](https://raw.githubusercontent.com/leanprover-community/mathlib4/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lean-toolchain) | exact match |
| PalomarSubmission source | [e6254aed82dfc3bace3b4a7109c2c29a1cca56e8](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8) |
| Frozen Challenge SHA-256 | `7043053ffdeddb3ec3ced3e88175285b86e2f003d35c0f9ee0a7e99251f5a950` (Phase 1 originally used `04fe985df820e14a57316871408c6cabc3dcce776a5e0bbe03d60d240c081ddf` before renaming `Delone` to `BiLipschitzExtension`) |

The [policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) requires distinct Challenge and Solution modules, a small auditable Challenge, a comparator configuration and structured metadata. Every regular Lean source uses the module system with at most 10,000 physical lines. The Challenge limit is 1,000 lines and 100 KiB. Its single deliberate hole is permitted. Only `propext`, `Quot.sound` and `Classical.choice` are permitted for the final proof. The committed configuration omits external kernels. The registry supplies its own protected configuration and reruns trusted builds. It currently requires Lean's kernel and con-ron. NanoDa is advisory in the hosted process.

At the checked revision the [minimum](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/toolchains.json) was 4.35.0-rc2, excluding 4.38.0-rc1. The [rendering window](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/verso-toolchains.json) included 4.37.0, 4.37.1 and 4.38.0-rc2. The [official template](https://github.com/PalomarRegistry/PalomarTemplate) provided the package pattern, version-matched manifest and unmodified Apache-2.0 license text. The root package name in the manifest was changed. The project is distributed under the MIT License (see LICENSE and NOTICE), matching the parent repository. No unrelated project was migrated.

## Checks

The static gates passed on the checked sources. `scripts/check.py` checks the frozen digest, root configuration, source layout, version and revision pins, and scans for common forbidden tokens. It is a convenience guard, not a proof checker. Its optional validators were run against the PalomarSubmission revision above and the [upstream v0.4 metadata schema](https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json) with SHA-256 `25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce`. The upstream JSON schema, Palomar's metadata loader, Comparator configuration loader and module/line scanner all passed.

To reproduce those optional checks, use Python 3.11+ with PyYAML and jsonschema, and run from the package root with the external files in a temporary sibling directory. The script checks the validator Git commit and schema digest. If the upstream schema changes, retrieve the version with the recorded digest or review the new rules in a later release.

```sh
git clone https://github.com/PalomarRegistry/PalomarSubmission.git ../palomar-checks
git -C ../palomar-checks checkout --detach e6254aed82dfc3bace3b4a7109c2c29a1cca56e8
curl -fsSL https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json -o ../v0.4.schema.json
python3 scripts/check.py --schema ../v0.4.schema.json --palomar ../palomar-checks
```

The informal proof was typeset with Pandoc and pdfLaTeX. The PDF has 13 A4 pages. Its extractable text, page coverage and representative layouts were checked. The LaTeX log contained no overfull boxes or missing characters. To render locally with a full TeX Live installation:

```sh
mkdir -p ../bi-lipschitz-extension-pdf
cp scripts/manuscript.tex ../bi-lipschitz-extension-pdf/
tail -n +5 docs/Manuscript.md | pandoc -f markdown+tex_math_dollars -t latex --top-level-division=chapter --wrap=none > ../bi-lipschitz-extension-pdf/body.tex
(cd ../bi-lipschitz-extension-pdf && pdflatex -no-shell-escape -halt-on-error manuscript.tex)
```

## Lean checks performed

From the package root the following commands ran on the pinned toolchain. The nine checked-out dependency revisions matched every entry in `lake-manifest.json`, including the exact Mathlib commit.

```sh
lake exe cache get Mathlib.Analysis.InnerProductSpace.PiL2
lake build Challenge Solution
lake env lean Challenge.lean
lake exe cache get Mathlib.Analysis.Calculus.ContDiff.Basic
python3 scripts/check_signatures.py
```

The first cache retrieval obtained all 2,524 files requested. The second obtained the additional 53 files required for the signature checks. The root build and independent statement elaboration exited 0. The build reported:

```text
⚠ [5075/5084] Built Challenge (13s)
warning: Challenge.lean:19:8: declaration uses `sorry`
✔ [5078/5084] Built BiLipschitzExtension.Contracts (13s)
✔ [5080/5084] Built BiLipschitzExtension (1.6s)
✔ [5082/5084] Built Solution (1.8s)
Build completed successfully (5084 jobs).
Challenge.lean:19:8: warning: declaration uses `sorry`
```

The warning is intentional and confined to the trusted statement file. The current Solution root is an import and documentation module only. The successful build gives **no proof of BiLipschitzExtension.extension**.

The signature test exited 0. It converts all 29 proposed theorem headers from the implementation plan into definitions of propositions in a fresh temporary module, elaborating their types and the helper definitions. It derives the exact target conclusion from the frozen Challenge text and checks its equivalence by `Iff.rfl` with the proposed assembly conclusion for arbitrary approximation and matching witnesses. An unused-binder warning for hn is expected in that temporary equivalence. No mathematical obligation is discharged by this test. No proof hole or extra axiom is introduced into Solution.

## Comparator and negative controls

The selected root entry is `comparator.json`, comparing exactly `BiLipschitzExtension.extension` in Challenge and Solution. The local script registers the installed toolchain's independent kernels in a temporary configuration following [PalomarTemplate's check](https://github.com/PalomarRegistry/PalomarTemplate/blob/main/scripts/verify-comparator.sh). It invokes the standard `lake comparator --config` entry point with sandboxing enabled. On this cloud computer it exited 1 during dependency resolution:

```text
bwrap: Can't create file /root: Read-only file system
error: Child exited with 1
Resolving dependencies
```

The machine lacks a /root mount point. A second attempt in an additional read-only container with empty mount points and network isolation stopped before the checker with `bwrap: loopback: Failed to create NETLINK_ROUTE socket: Operation not permitted`. The local diagnostic never reached a comparison verdict. No sandbox was disabled. No official submission, remote CI job, review or registration was initiated.

Two independent checks distinguish this infrastructure problem from the incomplete proof. A fresh temporary module importing only Solution and asking `#check BiLipschitzExtension.extension` failed with `Unknown identifier BiLipschitzExtension.extension`, as required at this checkpoint. Running the toolchain's exporter directly on the configured name gave:

| Command | Observed output |
|---|---|
| `lake env leanexport Challenge -- BiLipschitzExtension.extension` | 1,582,141 lines, 84,233,657 bytes, exit 0 |
| `lake env leanexport Solution -- BiLipschitzExtension.extension` | Header only (173 bytes), diagnostic `Constant BiLipschitzExtension.extension not found in environment.` |

The second exporter process reported exit status 0 despite that diagnostic. Its one-line header is not proof evidence. A future check must inspect the actual export and run Comparator. Neither the independent proof replay nor the final axiom closure could be verified without a Solution theorem. These local commands do not reproduce Palomar's isolated recompilation of the Challenge or hosted kernel checks.

## Handoff

This Phase 1 verification record was superseded by Phase 2 ([Phase2.md](Phase2.md)), which completed the full Lean proof. Historical checksums and build records reflect the pre-rename Phase 1 checkpoint; current checksums are in `SHA256SUMS`.
