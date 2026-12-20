module

public import HamSandwich.Topology.Spheres
public import HamSandwich.Topology.RealProjectiveSpace
public import HamSandwich.AlgebraicTopology.SingularTheory
public import HamSandwich.AlgebraicTopology.Degree
public import HamSandwich.AlgebraicTopology.ProjectiveSpaceCohomology
public import HamSandwich.Theorems.OddDegree
public import HamSandwich.Theorems.BorsukUlam
public import HamSandwich.Theorems.HamSandwich

@[expose] public section

/-!
# Borsuk-Ulam and Ham-Sandwich

This is the public umbrella import for the project.

It provides:

* the supporting topology of spheres and real projective spaces;
* the singular homology/cohomology and degree constructions used here;
* the odd-degree theorem for odd self-maps of spheres;
* Borsuk-Ulam;
* the finite-measure Ham-Sandwich theorem under the hyperplane-null hypothesis;
* the finite point-set Ham-Sandwich theorem.
-/
