module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import NRR.BodySpace
public import NRR.EMP.VariableBody
public import NRR.Multivalued
public import NRR.TestMap.EquivarianceCore

@[expose] public section

/-!
# Phase interfaces for the prime configuration model

This module collects the stable APIs established before the prime-equivariant layer.  It contains
no new mathematical assertion; later `PrimeModel` modules import this file rather than depending on
implementation details of the hyperspace, variable-body, or multivalued-function developments.
-/

namespace NRR

namespace PrimeModel

abbrev SiteFamily := EMP.VariableBody.SiteFamily

end PrimeModel

end NRR
