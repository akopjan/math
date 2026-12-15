module

public import AntiDurer.Final
public import Mathlib.Data.ENat.Lattice

public section

/-! # The real-bound and supremum formulations of anti-Dürer -/

namespace AntiDurer

open FlatDurer

/-- The natural-number theorem also exceeds every prescribed real bound. -/
theorem antiDurer_real (r : ℝ) :
    ∃ S : Finset E3, IsPolyhedron S ∧ r < (K S : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt r
  obtain ⟨S, hS, hK⟩ := antiDurer_K n
  refine ⟨S, hS, hn.trans ?_⟩
  exact_mod_cast hK

/-- The supremum is infinity, in the complete lattice of extended naturals. -/
theorem antiDurer_sup :
    (⨆ P : {S : Finset E3 // IsPolyhedron S}, (K P.val : ℕ∞)) = ⊤ := by
  apply iSup_eq_top.mpr
  intro b hb
  obtain ⟨n, hn⟩ := ENat.exists_nat_gt (ne_of_lt hb)
  obtain ⟨S, hS, hK⟩ := antiDurer_K n
  refine ⟨⟨S, hS⟩, hn.trans ?_⟩
  exact_mod_cast hK

end AntiDurer
