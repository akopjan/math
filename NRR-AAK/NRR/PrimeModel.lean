module

public import NRR.PrimeModel.PhaseInterfaces
public import NRR.PrimeModel.ZeroSumAlgebra
public import NRR.PrimeModel.CoordinateDecomposition
public import NRR.PrimeModel.PrimeSymmetry
public import NRR.PrimeModel.Actions
public import NRR.PrimeModel.FixedVectors
public import NRR.PrimeModel.EquivariantMap
public import NRR.PrimeModel.Model
public import NRR.PrimeModel.ModelSites
public import NRR.PrimeModel.ChildEquivariance
public import NRR.PrimeModel.ChildTestMap
public import NRR.PrimeModel.BoundaryOrthants
public import NRR.PrimeModel.AugmentedReference

@[expose] public section

/-!
# Prime configuration-model interface

This public aggregator exposes the algebraic and equivariant layer used by the prime-refinement
argument: the prime symmetry subgroup, zero-sum coordinate decomposition, abstract compact
configuration models, equivariant power-diagram children, child-evaluation test maps, endpoint
orthants, and the bounded augmented reference map.

It does not assert existence of the concrete polyhedral model and does not contain a PL
transversality, orbit-count, or separation theorem.
-/
