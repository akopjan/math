module

public import FlatDurer.AllAxes.PointInj

public section

/-!
# AllAxes: injectivity of the template placement in each cell

The legs `cellA1 x`, `cellA2 x` of a cell are independent (Lagrange identity with the two diagonal
functionals of the square), so the placement `y ↦ cenPt + cellL x y` is injective, and the template
rows are distinct (`PtInj.cellPoint_injOn`).
-/

namespace FlatDurer
namespace AllAxes

/-- Injectivity of the template placement in each cell. -/
theorem ax_cell_inj_proof (x : CellIdx) (hx : x ∈ cellIdx) :
    ∀ i, i < 71 → ∀ j, j < 71 → cellPoint x i = cellPoint x j → i = j :=
  fun _ hi _ hj h => PtInj.cellPoint_injOn hx hi hj h

end AllAxes
end FlatDurer
