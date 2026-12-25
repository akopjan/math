module

public import MathlibImports

@[expose] public section

/-! Projective phases: a function with prescribed differential at one point
which is constant along all the lines through given points. -/

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace PL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_projective_phase (y₀ : E) (β ell : E →L[ℝ] ℝ) :
    ∃ ψ : E → ℝ, ContDiff ℝ 2 ψ ∧ fderiv ℝ ψ y₀ = β ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ y ∈ ball y₀ ρ, ∀ p : E,
      β (p-y₀) = 0 → ell (p-y₀) = 1 → fderiv ℝ ψ y (p-y) = 0 := by
  let r := 1/(4*(‖ell‖+1))
  have hr : 0 < r := by positivity
  let χ : ContDiffBump y₀ := ⟨r,2*r,hr,by linarith⟩
  let l₁ : E → ℝ := fun y => β (y-y₀)
  let l₂ : E → ℝ := fun y => 1-ell (y-y₀)
  have hl₁ (y) : HasFDerivAt l₁ β y := β.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const y₀)
  have hl₂ (y) : HasFDerivAt l₂ (-ell) y :=
    (ell.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const y₀)).const_sub 1
  have hpos (y) (hy : ‖y-y₀‖ ≤ 2*r) : 0 < l₂ y := by
    have h1 := (le_abs_self _).trans (ell.le_opNorm (y-y₀))
    have h2 : ‖ell‖*‖y-y₀‖ ≤ ‖ell‖*(2*r) := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
    have h3 : (‖ell‖+1)*(2*r) = 1/2 := by simp only [r]; field_simp; norm_num
    simp only [l₂]
    nlinarith
  have h1s : ContDiff ℝ 2 l₁ := β.contDiff.comp (contDiff_id.sub contDiff_const)
  have h2s : ContDiff ℝ 2 l₂ := contDiff_const.sub (ell.contDiff.comp (contDiff_id.sub contDiff_const))
  let ψ : E → ℝ := fun y => χ y*(l₁ y*(l₂ y)⁻¹)
  have hψ : ContDiff ℝ 2 ψ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : ‖y-y₀‖ ≤ 2*r
    · exact χ.contDiffAt.mul (h1s.contDiffAt.mul (h2s.contDiffAt.inv (hpos y hy).ne'))
    · have hy' : y ∉ tsupport χ := by
        rw [χ.tsupport_eq,mem_closedBall,dist_eq_norm]; exact hy
      have h0 : ψ =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy'] with z hz
        simp only [ψ,image_eq_zero_of_notMem_tsupport hz,zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have hd (y) (hy : y ∈ ball y₀ r) : fderiv ℝ ψ y =
      l₁ y • ((-(l₂ y^2)⁻¹) • (-ell))+(l₂ y)⁻¹ • β := by
    have hy' : ‖y-y₀‖ ≤ 2*r := by rw [mem_ball,dist_eq_norm] at hy; linarith
    have h0 : ψ =ᶠ[𝓝 y] fun z => l₁ z*(l₂ z)⁻¹ := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      simp only [ψ,χ.one_of_mem_closedBall (ball_subset_closedBall hz),one_mul]
    rw [h0.fderiv_eq]
    exact ((hl₁ y).mul ((hasDerivAt_inv (hpos y hy').ne').comp_hasFDerivAt y (hl₂ y))).fderiv
  refine ⟨ψ,hψ,?_,r,hr,?_⟩
  · rw [hd y₀ (mem_ball_self hr)]
    have h1 : l₁ y₀ = 0 := by simp [l₁]
    have h2 : l₂ y₀ = 1 := by simp [l₂]
    rw [h1,h2,zero_smul,zero_add,inv_one,one_smul]
  · intro y hy p hβ hell
    have hy' : ‖y-y₀‖ ≤ 2*r := by rw [mem_ball,dist_eq_norm] at hy; linarith
    have hne := (hpos y hy').ne'
    have e0 : p-y = (p-y₀)-(y-y₀) := by abel
    have e1 : β (p-y) = -l₁ y := by rw [e0,map_sub,hβ,zero_sub]
    have e2 : ell (p-y) = l₂ y := by rw [e0,map_sub,hell]
    rw [hd y hy]
    change l₁ y*((-(l₂ y^2)⁻¹)*(-(ell (p-y))))+(l₂ y)⁻¹*β (p-y) = 0
    rw [e1,e2]
    field_simp
    ring

end PL