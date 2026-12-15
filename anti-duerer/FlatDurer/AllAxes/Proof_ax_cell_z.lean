module

public import FlatDurer.AllAxes.PointInj

public section

/-!
# AllAxes: every cell point lies strictly above the tangent plane at the south pole

Corner rows are lattice points (on the unit sphere, `z > -1`) or centre points (`z ≥ -(1 - dd)`);
interior rows are barycentric combinations up to `64 gg` (`PtInj.cellPoint_z`).
-/

namespace FlatDurer
namespace AllAxes

/-- Every cell point lies strictly above the tangent plane at the south pole. -/
theorem ax_cell_z_proof : ∀ x ∈ cellIdx, ∀ t, t < 71 → -1 < cellPoint x t 2 :=
  fun _ hx _ ht => PtInj.cellPoint_z hx ht

end AllAxes
end FlatDurer
