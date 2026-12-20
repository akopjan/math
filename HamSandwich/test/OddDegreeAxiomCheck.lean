module

public import HamSandwich.SphereOddDegree.Final

@[expose] public section

/-!
Small publication audit for the odd-degree endpoints.

Run with:

```bash
lake env lean test/OddDegreeAxiomCheck.lean
```
-/

#print axioms SphereOddDegree.odd_degree_of_odd_sphere_self_map
#print axioms SphereOddDegree.odd_canonical_degree_of_odd_sphere_self_map
