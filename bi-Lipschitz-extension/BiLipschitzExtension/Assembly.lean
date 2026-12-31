module

public import BiLipschitzExtension.Charts.Initial
public import BiLipschitzExtension.Charts.NormalKernel
public import BiLipschitzExtension.Charts.TangentialKernel
public import BiLipschitzExtension.Charts.Charts
public import BiLipschitzExtension.Collar.Fill
public import BiLipschitzExtension.Grid.Approximation
public import BiLipschitzExtension.Grid.Boundary
public import BiLipschitzExtension.Grid.Skeleton
public import BiLipschitzExtension.Topology.Sperner
public import BiLipschitzExtension.Product.FilledLift

@[expose] public section
noncomputable section
open Set
namespace BiLipschitzExtension

theorem charts_of_tangentKernel (m : ℕ) (hT : TangentKernel m) : Charts m := by
  obtain ⟨F₀,b,hb,hsmall,heq,hreg⟩ := initialFields m
  obtain ⟨F,c,b,hc,hc',hb,heq,hsmall,hreg⟩ :=
    regularSkeleton_of_kernels m hT (normalKernel m) F₀ b hb hsmall heq hreg
  exact charts_of_regular m F c b hc hc' hb heq hsmall hreg

theorem productCorrection_of_charts (m k : ℕ) (hC : Charts m) : ProductCorrection m k :=
  productCorrection_of_filledLift (ballImage (m+1+k) (by omega))
    (filledLift m k hC (fill_of_ballImage (ballImage (m+1+k) (by omega))))

theorem approximation_of_tangentKernels (n : ℕ) (hn : 1 ≤ n) (hT : ∀ m < n, TangentKernel m) :
    Approximation n := by
  have hI := ballImage n hn
  have hB : BoundaryCorrection n :=
    boundaryCorrection_of_products n (fun m k he => productCorrection_of_charts m k
      (charts_of_tangentKernel m (hT m (by omega))))
  exact approximation_of_top_skeleton n hI (onSkeleton_of_models_boundary (models_of_ballImage n hI) hB n)

theorem approximation (n : ℕ) (hn : 2 ≤ n) : Approximation n :=
  approximation_of_tangentKernels n (by omega) (fun m _ => tangentKernel m)

end BiLipschitzExtension
end
