module

public import FlatDurer.Analysis.Template

public section

/-!
# Analysis: bounds on the curvatures (`0 ≤ κ_z ≤ 16`), checked in blocks
-/

namespace FlatDurer
namespace Analysis

theorem kappa_bounds_0 : ∀ i < 17, 0 ≤ kappa (i + 3) ∧ kappa (i + 3) ≤ 16 := by
  decide +kernel

theorem kappa_bounds_1 : ∀ i < 17, 0 ≤ kappa (i + 20) ∧ kappa (i + 20) ≤ 16 := by
  decide +kernel

theorem kappa_bounds_2 : ∀ i < 17, 0 ≤ kappa (i + 37) ∧ kappa (i + 37) ≤ 16 := by
  decide +kernel

theorem kappa_bounds_3 : ∀ i < 17, 0 ≤ kappa (i + 54) ∧ kappa (i + 54) ≤ 16 := by
  decide +kernel

theorem kappa_bounds {z : ℕ} (hz : 3 ≤ z) (hz' : z < 71) : 0 ≤ kappa z ∧ kappa z ≤ 16 := by
  have hk : (z - 3) / 17 < 4 := by omega
  have hi : (z - 3) % 17 < 17 := Nat.mod_lt _ (by norm_num)
  have e : z = (z - 3) % 17 + (17 * ((z - 3) / 17) + 3) := by omega
  rw [e]
  generalize (z - 3) / 17 = k at hk
  generalize (z - 3) % 17 = i at hi
  interval_cases k
  · exact kappa_bounds_0 i hi
  · exact kappa_bounds_1 i hi
  · exact kappa_bounds_2 i hi
  · exact kappa_bounds_3 i hi

end Analysis
end FlatDurer
