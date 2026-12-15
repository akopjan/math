module

public import FlatDurer.AllAxes.PolarAux

public section

namespace FlatDurer
namespace AllAxes

theorem polarFace_injective_proof : Function.Injective polarFace := by
  intro i j h
  by_contra hne
  have on := polar_on i
  rw [h] at on
  have m1 : sig (pX1 j) (pY1 j) ∈ polarFace j := by rw [polarFace_eq]; simp
  have m2 : sig (pX2 j) (pY2 j) ∈ polarFace j := by rw [polarFace_eq]; simp
  have e1 := (polar_sig_eq_iff i _ _).1 (on _ m1)
  have e2 := (polar_sig_eq_iff i _ _).1 (on _ m2)
  rcases polar_data.2 i j hne with h1 | h1
  · exact h1 (by exact_mod_cast e1)
  · exact h1 (by exact_mod_cast e2)

end AllAxes
end FlatDurer
