module

public import AntiDurer.Compatibility
public import AntiDurer.Positive
public import Durer.Defs

public section

namespace AntiDurer

open FlatDurer

/-- Demaine's triangulated no-net predicate gives more than one sheet in the
maximal-facet definition of `K`. The shared geometric definitions agree by
definitional reduction, without a new assumption. -/
theorem K_gt_one_of_demaine_noNet {S : Finset E3}
    (htri : Durer.IsTriangulatedPolytope S)
    (hno : Durer.HasNoNet (Durer.faces S)) : 1 < K S := by
  have htri' : FlatDurer.IsTriangulatedPolytope S := htri
  have hno' : FlatDurer.HasNoNet (FlatDurer.faces S) := hno
  have hpos : 0 < K S := K_pos htri'.2.1
  have hne : K S ≠ 1 := by
    intro hK
    obtain ⟨φ, hφ⟩ := (net_faces_iff_K_eq_one_triangulated htri').mpr hK
    exact hno'.2 φ hφ
  omega

end AntiDurer
