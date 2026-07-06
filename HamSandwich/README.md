# HamSandwich — A Formalization of Sphere Odd Degree, Borsuk-Ulam, and the Ham-Sandwich Theorem in Lean 4

This repository contains a Lean 4 / Mathlib formalization of several theorems and constructions in topology and algebraic topology, including:
1. **Odd-Degree Theorem for Spheres**: For `n ≥ 1`, every odd continuous self-map `f : S^n → S^n` has odd topological degree.
2. **Borsuk-Ulam Theorem**: For any continuous function `f : S^n → ℝ^n`, there exists an antipodal pair `x, -x ∈ S^n` such that `f(x) = f(-x)`.
3. **Measure-Theoretic Ham-Sandwich Theorem**: Given `n` finite Borel measures on `ℝ^n` satisfying the **hyperplane-null** condition, there exists a hyperplane that bisects all `n` measures simultaneously.
4. **Discrete Point-Set Ham-Sandwich Theorem**: Given `n` finite point sets in `ℝ^n`, there exists a hyperplane that bisects all of them simultaneously.

The active Lean library is `HamSandwich`. The root import `HamSandwich.lean` exposes the main modules.

---

## ⚠️ Important Note: Hyperplane-Null Assumption

The measure-theoretic Ham-Sandwich theorem in this repository assumes that every relevant affine hyperplane has measure zero for each input measure. Specifically:
```lean
hnull : ∀ j w c, w ≠ 0 → μ j {x | ⟪w, x⟫ = c} = 0
```
This is the **hyperplane-null hypothesis** used to obtain the continuity of bisections needed for the topological proof. This is not advertised as the most general measure-theoretic Ham-Sandwich theorem for arbitrary Borel measures with atoms on the cutting hyperplane (which would require an additional approximation or weak-convergence layer). 

---

## Formalized Theorems

The public mathematical endpoints verified in this library are:

* **Odd-Degree theorem**:
  ```lean
  SphereOddDegree.odd_degree_of_odd_sphere_self_map
  SphereOddDegree.odd_canonical_degree_of_odd_sphere_self_map
  ```
* **Borsuk-Ulam**:
  ```lean
  SphereOddDegree.borsuk_ulam
  ```
* **Measure bisections**:
  ```lean
  SphereOddDegree.HamSandwich.ham_sandwich_measure_hyperplane_null
  SphereOddDegree.HamSandwich.ham_sandwich_measure
  SphereOddDegree.HamSandwich.ham_sandwich_measure_param
  ```
* **Finite point-set bisections**:
  ```lean
  SphereOddDegree.HamSandwich.ham_sandwich_point_set_all
  SphereOddDegree.HamSandwich.ham_sandwich_point_set
  ```

---

## Repository Layout

* **`HamSandwich.lean`**: Main entry point file.
* **`HamSandwich/`**: Library source code.
  * `SphereOddDegree/Basic.lean`: Definitions of spheres and antipodal maps.
  * `SphereOddDegree/BorsukUlam.lean`: Proof of the Borsuk-Ulam theorem.
  * `SphereOddDegree/HamSandwich.lean`: Proof of the measure bisection theorem.
  * `SphereOddDegree/HamSandwichPointSet.lean`: Proof of the point-set bisection theorem.
  * `Theorems/`: Module namespace wrappers.
  * `Topology/` & `AlgebraicTopology/`: Homology/cohomology machinery, covering spaces, MV-sequences, cup products, degree theory, and projective space properties.
* **`Audit/`**: Dedicated audit scripts.
  * `TargetAudit.lean`: Typechecks targets and prints their axioms.
  * `DefinitionAudit.lean`: Verifies the mathematical content of project definitions.
* **`test/`**: Test checking files.
* **`scripts/`**: Automation scanners to verify the absence of placeholders.
* **`.github/workflows/lean.yml`**: GitHub Actions CI workflow config.

---

## How to Build

First, ensure you have Lean 4 and `elan` installed.

1. **Retrieve the Mathlib build cache**:
   ```bash
   lake exe cache get
   ```
2. **Build the project**:
   ```bash
   lake build
   ```

---

## Verification and Audit

To perform a complete verification of proof honesty and statement integrity, run the following commands:

1. **Run the theorem statement and axiom audit**:
   ```bash
   lake env lean Audit/TargetAudit.lean
   ```
2. **Run the definition content audit**:
   ```bash
   lake env lean Audit/DefinitionAudit.lean
   ```
3. **Run the odd-degree axiom check**:
   ```bash
   lake env lean test/OddDegreeAxiomCheck.lean
   ```
4. **Run the ham-sandwich axiom check**:
   ```bash
   lake env lean test/HamSandwichAxiomCheck.lean
   ```
   *Note: The files in `test/` print axiom dependencies for manual/publication audit. The expected output should list only `[propext, Classical.choice, Quot.sound]`.*
5. **Run the active placeholder scanner**:
   ```bash
   python3 scripts/check_no_active_placeholders.py
   ```
6. **Run the final-cone placeholder scanner**:
   ```bash
   python3 scripts/check_final_cone_no_placeholders.py
   ```

All Lean components compile with `set_option warningAsError true` and are verified to depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## License

This project is licensed under the Apache License, Version 2.0. See the `LICENSE` file for details.
