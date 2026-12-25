module

public import MaximalExteriorCore

@[expose] public section

noncomputable section
open Set Metric Topology
namespace PL

/-- The covered reserve may be chosen inside an arbitrarily small open
neighborhood of the old admissible exterior. This permits all uniform
polar and contact estimates to be arranged before the approximation
accuracy is selected. -/
theorem exists_maximal_exterior_family_inside {n N : ℕ} {X : Polyhedron n}
    {axis : Option (Finset (PL.𝔼 X.m))} (st : SkeletonState X N axis)
    (σ : X.K.faces) (hσ : σ.val ∉ st.S)
    (hbdry : ∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S)
    (G : Set (PL.𝔼 n)) (hG : IsOpen G) (hAG : st.extAdm σ ⊆ G) :
    ∃ f : MaximalExteriorFamily σ st, f.D ⊆ G := by
  obtain ⟨K,O,hK,hO,hKO,hAO,hreturn,hloc⟩ := st.exists_exterior_relative_reserve σ hσ hbdry
  obtain ⟨r,hr,hrG⟩ := (st.extAdm_compact σ hσ).exists_cthickening_subset_open hG hAG
  let K' := K ∩ cthickening r (st.extAdm σ)
  let O' := O ∩ thickening r (st.extAdm σ)
  have hK' : IsCompact K' := hK.inter_right isClosed_cthickening
  have hO' : IsOpen O' := hO.inter isOpen_thickening
  have hKO' : K' ⊆ (X.chart σ '' simplex σ.val) ∩ st.extDom σ := inter_subset_left.trans hKO
  have hAO' : st.extAdm σ ⊆ O' := subset_inter hAO (self_subset_thickening hr _)
  have hreturn' : O' ∩ (affineSpan ℝ (X.chart σ '' simplex σ.val) : Set (PL.𝔼 n)) ⊆ K' := by
    intro y hy
    exact ⟨hreturn ⟨hy.1.1,hy.2⟩,thickening_subset_cthickening _ _ hy.1.2⟩
  obtain ⟨κ,hκ,hcov⟩ := st.coverage_of_short_exterior_approx σ hσ K' hK' O' hO' hKO' hAO' hreturn'
  obtain ⟨c,hc,hc1,hshort⟩ := st.extMap_strict_short σ hσ
  refine ⟨⟨K',hK',fun y hy => hloc y hy.1,c,hc,hc1,hshort,κ,hκ,hcov⟩,?_⟩
  exact inter_subset_right.trans hrG

end PL
