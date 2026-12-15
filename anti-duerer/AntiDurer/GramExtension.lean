module

public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Isomorphisms

public section

noncomputable section

namespace AntiDurerGram

open scoped InnerProductSpace

variable {ι E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Equality of all pairwise inner products extends to a linear isometry on the span.
The indexing type need not be finite. -/
theorem exists_span_linearIsometry_of_inner_eq (v : ι → E) (w : ι → F)
    (hGram : ∀ i j, inner ℝ (w i) (w j) = inner ℝ (v i) (v j)) :
    ∃ A : (Submodule.span ℝ (Set.range v)) →ₗᵢ[ℝ] F,
      ∀ i, A ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩ = w i := by
  classical
  let V : (ι →₀ ℝ) →ₗ[ℝ] E := Finsupp.linearCombination ℝ v
  let W : (ι →₀ ℝ) →ₗ[ℝ] F := Finsupp.linearCombination ℝ w
  have hInner (a b : ι →₀ ℝ) : inner ℝ (W a) (W b) = inner ℝ (V a) (V b) := by
    simp only [V, W, Finsupp.linearCombination_apply, Finsupp.sum,
      sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hGram]
  have hKer : LinearMap.ker V ≤ LinearMap.ker W := by
    intro a ha
    apply LinearMap.mem_ker.mpr
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [hInner, LinearMap.mem_ker.mp ha, inner_zero_left]
  let B : LinearMap.range V →ₗ[ℝ] F :=
    ((LinearMap.ker V).liftQ W hKer).comp V.quotKerEquivRange.symm.toLinearMap
  have hB (a : ι →₀ ℝ) (ha : V a ∈ LinearMap.range V) : B ⟨V a, ha⟩ = W a := by
    simp [B]
  have hBInner (x y : LinearMap.range V) :
      inner ℝ (B x) (B y) = inner ℝ x y := by
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp x.property
    obtain ⟨b, hb⟩ := LinearMap.mem_range.mp y.property
    have hax : x = ⟨V a, LinearMap.mem_range_self V a⟩ := Subtype.ext ha.symm
    have hby : y = ⟨V b, LinearMap.mem_range_self V b⟩ := Subtype.ext hb.symm
    rw [hax, hby, hB, hB]
    exact hInner a b
  have hSpan : Submodule.span ℝ (Set.range v) ≤ LinearMap.range V := by
    change Submodule.span ℝ (Set.range v) ≤
      LinearMap.range (Finsupp.linearCombination ℝ v)
    rw [Finsupp.range_linearCombination]
  let C : Submodule.span ℝ (Set.range v) →ₗ[ℝ] F := B.comp (Submodule.inclusion hSpan)
  have hCInner (x y : Submodule.span ℝ (Set.range v)) :
      inner ℝ (C x) (C y) = inner ℝ x y :=
    hBInner (Submodule.inclusion hSpan x) (Submodule.inclusion hSpan y)
  refine ⟨C.isometryOfInner hCInner, ?_⟩
  intro i
  change B ⟨v i, _⟩ = w i
  have hi := hB (Finsupp.single i 1) (LinearMap.mem_range_self V _)
  simpa [V, W] using hi

theorem exists_span_linearMap_of_inner_eq (v : ι → E) (w : ι → F)
    (hGram : ∀ i j, inner ℝ (w i) (w j) = inner ℝ (v i) (v j)) :
    ∃ A : (Submodule.span ℝ (Set.range v)) →ₗ[ℝ] F,
      (∀ i, A ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩ = w i) ∧
      ∀ x, ‖A x‖ = ‖(x : E)‖ := by
  obtain ⟨A, hA⟩ := exists_span_linearIsometry_of_inner_eq v w hGram
  exact ⟨A.toLinearMap, hA, A.norm_map⟩

end AntiDurerGram
