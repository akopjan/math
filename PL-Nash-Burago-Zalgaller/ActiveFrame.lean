module

public import MathlibImports

@[expose] public section

open Set
open scoped BigOperators RealInnerProductSpace
namespace PL
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*} [Fintype ι]

/-- Rigid finite configurations, possibly with dependent vectors, determine
a linear isometry on their entire linear span. The proof factors the
linear combination map through its kernel and uses a linear right
inverse on the span. -/
theorem exists_isometry_on_span_of_gram (p : ι → E) (q : ι → F)
    (hGram : ∀ i j, inner ℝ (p i) (p j) = inner ℝ (q i) (q j)) :
    let H := Submodule.span ℝ (range p)
    ∃ V : H →ₗᵢ[ℝ] F, ∀ i, V ⟨p i,Submodule.subset_span ⟨i,rfl⟩⟩ = q i := by
  classical
  intro H
  let P : (ι → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ p
  let Q : (ι → ℝ) →ₗ[ℝ] F := Fintype.linearCombination ℝ q
  have hPH : LinearMap.range P = H := Fintype.range_linearCombination ℝ p
  let P' : (ι → ℝ) →ₗ[ℝ] H := P.codRestrict H fun w => by
    rw [← hPH]
    exact ⟨w,rfl⟩
  have hsurj : Function.Surjective P' := by
    intro x
    have hx : (x:E) ∈ LinearMap.range P := by
      rw [hPH]
      exact x.property
    obtain ⟨w,hw⟩ := hx
    exact ⟨w,Subtype.ext hw⟩
  obtain ⟨R,hR⟩ := P'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  have hR' (x : H) : P (R x) = (x:E) := by
    have h := LinearMap.congr_fun hR x
    exact congrArg Subtype.val h
  have hnorm (w : ι → ℝ) : ‖P w‖ = ‖Q w‖ := by
    have hs : ‖P w‖^2 = ‖Q w‖^2 := by
      rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
      simp only [P,Q,Fintype.linearCombination_apply,sum_inner,inner_sum,
        inner_smul_left,inner_smul_right,conj_trivial,hGram]
    nlinarith [norm_nonneg (P w),norm_nonneg (Q w)]
  let V : H →ₗᵢ[ℝ] F :=
    { toLinearMap := Q.comp R
      norm_map' := fun x => by
        change ‖Q (R x)‖ = ‖x‖
        rw [← hnorm,hR']
        rfl }
  refine ⟨V,?_⟩
  intro i
  let x : H := ⟨p i,Submodule.subset_span ⟨i,rfl⟩⟩
  let w : ι → ℝ := Pi.single i 1
  have hp : P w = p i := by simp [P,w,Fintype.linearCombination_apply,Pi.single_apply]
  have hq : Q w = q i := by simp [Q,w,Fintype.linearCombination_apply,Pi.single_apply]
  have he : P (R x-w) = 0 := by rw [map_sub,hR',hp]; exact sub_self _
  have h := hnorm (R x-w)
  rw [he,norm_zero,map_sub,hq] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp h.symm)

/-- Polarization of the mark contact equalities, including coincident or
dependent marks. -/
theorem exists_isometry_on_span_of_dist (p : ι → E) (q : ι → F)
    (hn : ∀ i, ‖p i‖ = ‖q i‖)
    (hd : ∀ i j, ‖p i-p j‖ = ‖q i-q j‖) :
    let H := Submodule.span ℝ (range p)
    ∃ V : H →ₗᵢ[ℝ] F, ∀ i, V ⟨p i,Submodule.subset_span ⟨i,rfl⟩⟩ = q i := by
  apply exists_isometry_on_span_of_gram
  intro i j
  have h := congrArg (fun t : ℝ => t^2) (hd i j)
  rw [norm_sub_sq_real,norm_sub_sq_real,hn,hn] at h
  linarith

end PL

namespace PL
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]

/-- A separating affine hyperplane gives the mass functional in (15).
Its Riesz vector belongs to the linear span of the active displacements. -/
theorem exists_mass_vector (p : ι → E) (ell : E →ₗ[ℝ] ℝ)
    (he : ∀ i, ell (p i) = 1) :
    let H := Submodule.span ℝ (range p)
    ∃ s : H, ∀ i, inner ℝ s (⟨p i,Submodule.subset_span ⟨i,rfl⟩⟩ : H) = 1 := by
  intro H
  let l : H →L[ℝ] ℝ := (ell.comp H.subtype).toContinuousLinearMap
  let s : H := (InnerProductSpace.toDual ℝ H).symm l
  refine ⟨s,?_⟩
  intro i
  rw [show s = (InnerProductSpace.toDual ℝ H).symm l from rfl,InnerProductSpace.toDual_symm_apply]
  exact he i

end PL
