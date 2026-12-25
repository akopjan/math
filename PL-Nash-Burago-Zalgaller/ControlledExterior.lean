module

public import MaximalExteriorCore
public import ShortExtension

@[expose] public section

noncomputable section
open Set Metric
namespace PL

/-- Use any chosen short approximation on the reserve, preserving all
its values and rigid pieces there. In particular a flat-lemma output
with controlled differentials is not replaced by an arbitrary
interpolation when invoking automatic coverage. -/
theorem MaximalExteriorFamily.approx_of_short_on_reserve {n N : ℕ} {X : Polyhedron n}
    {σ : X.K.faces} {axis : Option (Finset (PL.𝔼 X.m))}
    {st : SkeletonState X N axis} (f : MaximalExteriorFamily σ st)
    (hn : 0 < n) (hle : n ≤ N) (δ : ℝ)
    (W : PL.𝔼 n → PL.𝔼 N) (hW : LipschitzOnWith 1 W f.D)
    (k : ℕ) (Q : Fin k → Set (PL.𝔼 n))
    (hcov : f.D ⊆ ⋃ i,Q i)
    (hiso : ∀ i, ∀ x ∈ Q i ∩ f.D, ∀ y ∈ Q i ∩ f.D, ‖W x-W y‖ = ‖x-y‖)
    (hκ : ∀ x ∈ f.D, ‖W x-st.extMap σ x‖ < f.κ)
    (hδ : ∀ x ∈ f.D, ‖W x-st.extMap σ x‖ ≤ δ/2*Real.sqrt (1-f.c^2)) :
    ∃ a : f.Approx δ, EqOn a.U W f.D ∧
      a.numPieces = k := by
  obtain ⟨U,hU,hUW⟩ := extend_short_on_subset hn hle f.D W hW
  let Q' (i : Fin k) := Q i ∩ f.D
  have hcov' : f.D ⊆ ⋃ i,Q' i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov hx)
    exact mem_iUnion.mpr ⟨i,hi,hx⟩
  refine ⟨⟨U,hU,k,Q',?_,hcov',?_,?_⟩,hUW,rfl⟩
  · intro i x hx y hy
    change x ∈ Q i ∩ f.D at hx
    change y ∈ Q i ∩ f.D at hy
    rw [hUW hx.2,hUW hy.2]
    exact hiso i x hx y hy
  · intro x hx
    rw [hUW hx]
    exact hκ x hx
  · intro x hx
    rw [hUW hx]
    exact hδ x hx

end PL
