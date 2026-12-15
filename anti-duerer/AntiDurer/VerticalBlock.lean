module

public import AntiDurer.VerticalGeometry
public import AntiDurer.LocalObstruction

public section

/-!
# The concrete vertical block has no connected development on each cell
-/

namespace AntiDurer

open Classical FlatDurer FlatDurer.AllAxes

theorem verticalCells_no_net (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (k : Fin 10)
    (φ : Finset E3 → E3 → E2) :
    ¬ IsNet (genCellFaces (fun t => squeeze e₃ s (cellPoint (verticalCells k) t))) φ := by
  let o : E3 := squeeze e₃ s (cenPt (verticalCells k).1.1 (verticalCells k).1.2)
  let L : E3 →ₗ[ℝ] E3 := (squeezeLin e₃ s).comp (cellL (verticalCells k))
  have hq : (fun t => squeeze e₃ s (cellPoint (verticalCells k) t)) = cellPt o L := by
    funext t
    show squeezeLin e₃ s (cellPt (cenPt (verticalCells k).1.1 (verticalCells k).1.2)
      (cellL (verticalCells k)) t) = cellPt o L t
    rw [cellPt_comp]
    rfl
  have hinj : ∀ i, i < 71 → ∀ j, j < 71 →
      cellPt o L i = cellPt o L j → i = j := by
    intro i hi j hj h
    rw [← hq] at h
    have hunit : ‖e₃‖ = 1 := by simp [e₃]
    exact ax_cell_inj_proof (verticalCells k) (verticalCells_mem k) i hi j hj
      ((squeezeEquiv hunit hs0.ne').injective h)
  rw [hq]
  exact no_net_good_cell L o (verticalCells_good s hs0 hs1 k) hinj φ

end AntiDurer
