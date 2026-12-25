module

public import TangentGeometry
public import FaceStepBase

@[expose] public section

noncomputable section
open Set
namespace PL

/-- All differentiation hypotheses of a usual state restrict to the
regular exterior with a temporary axis. The other fields are unchanged. -/
def SkeletonState.withAxis {n N : ℕ} {X : Polyhedron n}
    (st : SkeletonState X N) (τ : Finset (PL.𝔼 X.m)) :
    SkeletonState X N (some τ) := by
  classical
  have hreg (σ : X.K.faces) : regularExterior X (some τ) σ (st.extDom σ) ⊆ st.extDom σ := by
    simp only [regularExterior]
    split_ifs
    · exact sdiff_subset
    · exact Subset.rfl
  exact
    { st with
      extMap_smooth := fun σ hσ => (st.extMap_smooth σ hσ).mono (hreg σ)
      extMap_imm := fun σ hσ x hx => st.extMap_imm σ hσ x (hreg σ (immExterior_sub X (some τ) σ _ hx))
      diff_contact_cond := fun σ hσ y hy hreg_y => st.diff_contact_cond σ hσ y hy (hreg σ hreg_y)
      diff_fan_injective := fun σ θ hσ hθ x hx hxt hy hyt hr hrt =>
        st.diff_fan_injective σ θ hσ hθ x hx hxt hy hyt (hreg σ hr) (hreg θ hrt)
      diff_fan_bound := fun σ θ hσ hθ x hx hxt hy hyt hr hrt =>
        st.diff_fan_bound σ θ hσ hθ x hx hxt hy hyt (hreg σ hr) (hreg θ hrt) }

/-- No corrugation is needed whenever the input state already has the
required longitudinal metric defect. This includes all vertex steps. -/
theorem prepare_of_longitudinal_bound {n N : ℕ} {X : Polyhedron n}
    (st : SkeletonState X N) (τ : Finset (PL.𝔼 X.m)) (hτ : τ ∈ X.K.faces)
    (ζ tol : ℝ) (htol : 0 < tol)
    (hdef : ∀ x ∈ st.extAdm ⟨τ,hτ⟩, ∀ v : PL.𝔼 n,
      v ∈ (affineSpan ℝ (X.chart ⟨τ,hτ⟩ '' (τ : Set (PL.𝔼 X.m)))).direction →
      ‖v‖^2-‖fderiv ℝ (st.extMap ⟨τ,hτ⟩) x v‖^2 ≤ ζ^2*‖v‖^2) :
    ∃ prep : PreparedFaceState X st τ hτ ζ tol,
      prep.state.P = st.P ∧ prep.state.maxActiveMarks = st.maxActiveMarks ∧
        prep.state.η₀ = st.η₀ := by
  refine ⟨⟨st.withAxis τ,rfl,?_,id,hdef⟩,rfl,rfl,rfl⟩
  change ‖st.P-st.P‖ < tol
  simpa using htol

theorem prepare_vertex {n N : ℕ} {X : Polyhedron n}
    (st : SkeletonState X N) (τ : Finset (PL.𝔼 X.m)) (hτ : τ ∈ X.K.faces)
    (hcard : τ.card = 1) (ζ tol : ℝ) (htol : 0 < tol) :
    ∃ prep : PreparedFaceState X st τ hτ ζ tol,
      prep.state.P = st.P ∧ prep.state.maxActiveMarks = st.maxActiveMarks ∧
        prep.state.η₀ = st.η₀ := by
  apply prepare_of_longitudinal_bound st τ hτ ζ tol htol
  intro x hx v hv
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hcard
  subst τ
  have hv0 : v = 0 := by
    simpa [Finset.coe_singleton,AffineSubspace.affineSpan_singleton,AffineSubspace.direction_singleton] using hv
  subst v
  simp

end PL
