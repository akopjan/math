module

public import FlatDurer.AllAxes.ExtremeOf
public import FlatDurer.AllAxes.Proof_ax_isFace_cells
public import FlatDurer.AllAxes.Proof_ax_cell_inj

public section

/-! # `ax_extreme` from the face and injectivity facts -/

namespace FlatDurer
namespace AllAxes

theorem ax_extreme_proof : ∀ p ∈ axSolid, p ∈ (convexHull ℝ (axSolid : Set E3)).extremePoints ℝ :=
  ax_extreme_of ax_isFace_cells_proof ax_cell_inj_proof

end AllAxes
end FlatDurer
