module

public import AntiDurer.Assemble
public import AntiDurer.Minimum
public import AntiDurer.FacetGeometry

public section

namespace AntiDurer

open FlatDurer

/-- For every natural bound there is a bounded three-dimensional convex
polyhedron whose minimum number of edge-unfolding sheets exceeds that bound. -/
theorem antiDurer_K :
    ∀ n : ℕ, ∃ S : Finset E3, IsPolyhedron S ∧ n < K S :=
  antiDurer_iff_K_unbounded.mp antiDurer

end AntiDurer
