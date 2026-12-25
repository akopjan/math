module

public import SolutionAssembly
public import FaceStep

@[expose] public section

open Set Topology

namespace PL

/-- Every short PL immersion can be uniformly approximated by piecewise
isometric PL immersions. For an embedding the approximant is an embedding. -/
theorem isometric_approximation {n N : ℕ} (hcodim : n < N)
    (X : Polyhedron n) (f₀ : C(X, PL.𝔼 N))
    (hshort : X.PiecewiseAffine (LipschitzWith 1) f₀)
    (himm : IsLocallyInjective f₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C(X, PL.𝔼 N), ‖f - f₀‖ < ε ∧
      X.PiecewiseAffine Isometry f ∧
      IsLocallyInjective f ∧
      (IsEmbedding f₀ → IsEmbedding f) :=
  isometric_approximation_of_face_step hcodim X f₀ hshort himm hε
    (faceStep_markStepBound n N)
    (fun m_in η_out hη_out ↦ faceStep_addFace hcodim m_in η_out hη_out)

end PL
