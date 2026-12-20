module

public import HamSandwich.SphereOddDegree.HamSandwichPointSet

@[expose] public section

/-!
Small publication audit for the Ham-Sandwich endpoints.

Run with:

```bash
lake env lean test/HamSandwichAxiomCheck.lean
```
-/

#print axioms SphereOddDegree.HamSandwich.ham_sandwich_measure
#print axioms SphereOddDegree.HamSandwich.ham_sandwich_measure_hyperplane_null
#print axioms SphereOddDegree.HamSandwich.ham_sandwich_measure_param
#print axioms SphereOddDegree.HamSandwich.ham_sandwich_point_set
#print axioms SphereOddDegree.HamSandwich.ham_sandwich_point_set_all
