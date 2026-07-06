# Publication Status

Date: 2026-07-06

## Verdict

**VERDICT: PASS (Publication-Ready)**

The repository contains a Lean-checked formal proof of:
- The odd-degree theorem for odd self-maps of spheres.
- The Borsuk-Ulam theorem.
- The measure-theoretic Ham-Sandwich theorem under a hyperplane-null assumption.
- The discrete point-set Ham-Sandwich bisection theorem.

The project compiles cleanly from a clean state and passes all automated checks. It has been refactored under the library name `HamSandwich`, has had all `.DS_Store` files removed, includes an Apache 2.0 LICENSE, and features a complete GitHub Actions CI configuration.

---

## Verification Commands

Run the following test, audit, and scanning commands to verify the integrity of the project:

```bash
# Get mathlib cache and build the project
lake exe cache get
lake build

# Run the placeholder scans
python3 scripts/check_no_active_placeholders.py
python3 scripts/check_final_cone_no_placeholders.py

# Run the theorem and definition audits
lake env lean Audit/TargetAudit.lean
lake env lean Audit/DefinitionAudit.lean

# Run the axiom checks
lake env lean test/OddDegreeAxiomCheck.lean
lake env lean test/HamSandwichAxiomCheck.lean
```

---

## Audit Findings Summary

* **Build**: Successfully compiles all 8212 jobs.
* **Proof Placeholders**: Zero active occurrences of `sorry`, `admit`, `axiom`, `constant`, `unsafe`, `implemented_by`, `extern`, or `opaque` in the Lean source files.
* **Axiom Verification**: Both the odd-degree and Ham-Sandwich theorem endpoints depend strictly on Lean's standard axioms:
  ```text
  [propext, Classical.choice, Quot.sound]
  ```
  The files in `test/` print axiom dependencies for manual/publication audit. The expected output should list only `[propext, Classical.choice, Quot.sound]`.
* **Definitional Integrity**: Custom definitions (e.g. `Sphere`, `IsOddMap`, `degreeOfIso`, `posHalf`) have been printed and verified to represent mathematically honest structures. The nonexistent `negHalf` check was corrected to check the valid negative-halfspace API lemma `posHalf_neg`.
* **CI Integration**: The repository is equipped with a GitHub Actions workflow `.github/workflows/lean.yml` that performs all verification steps automatically on push/pull requests.
* **Licensing**: Configured under the Apache License 2.0.
