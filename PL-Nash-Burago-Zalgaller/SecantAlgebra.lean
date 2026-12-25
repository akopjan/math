module

public import JoinGeometry

@[expose] public section

/-! The secant criterion (30)-(32) in the limit.

Two joined points with exterior arguments tending to one old admissible
point have, after normalization by the distance of the arguments, limiting
secants. The contact equations and the equality of the images pass to the
limit exactly, so that no error terms have to be carried through the
algebra. -/

noncomputable section
open Set Filter Topology Metric
open scoped BigOperators RealInnerProductSpace
namespace PL

section Algebra
variable {T F : Type*}
  [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem psd_cauchy (x y b : ℝ) (hy : 0 ≤ y) (h : ∀ t : ℝ, 0 ≤ x+2*t*b+t^2*y) : b^2 ≤ x*y := by
  rcases hy.eq_or_lt with h0 | hp
  · subst h0
    by_contra hn
    have hb : b ≠ 0 := by rintro rfl; simp at hn
    have h1 := h (-(x+1)/(2*b))
    have h2 : 2*(-(x+1)/(2*b))*b = -(x+1) := by field_simp
    rw [h2] at h1
    linarith
  · have h1 := h (-b/y)
    have h2 : x+2*(-b/y)*b+(-b/y)^2*y = (x*y-b^2)/y := by field_simp; ring
    rw [h2] at h1
    have h3 := (div_nonneg_iff.mp h1)
    rcases h3 with h3 | h3 <;> linarith [h3.1,h3.2]

/-- Algebraic core of the secant criterion for a limiting pair. -/
theorem limit_secant_algebra (V₀ : T →ₗᵢ[ℝ] F) (D : T →ₗ[ℝ] F) (a β : T) (u : F)
    (hdef : ∀ z, ‖z‖^2-‖D z‖^2 ≤ (1/4)^2*‖z‖^2)
    (hpos : ∀ z, z ≠ 0 → ‖D z‖ < ‖z‖)
    (hslope : ‖V₀ β-D β‖^2 ≤ (1/4)^2*(‖β‖^2-‖D β‖^2))
    (hcross : ∀ z s, |⟪D z,u⟫| ≤ Real.sqrt (‖z‖^2-‖D z‖^2)*((1/4)*‖u-D s‖))
    (heq : V₀ β = D a+u) (hcomp : ⟪β,a⟫ ≤ ‖β‖^2) : β = 0 := by
  have hnn (z) : 0 ≤ ‖z‖^2-‖D z‖^2 := by
    by_cases hz : z = 0
    · simp [hz]
    · have := hpos z hz
      nlinarith [norm_nonneg (D z),norm_nonneg z]
  let c := a-β
  let g := ‖β‖^2-‖D β‖^2
  let G := Real.sqrt g
  let κ := ‖V₀ β-D β‖
  let e := ‖c‖^2-‖D c‖^2
  have hg : 0 ≤ g := hnn β
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hG2 : G^2 = g := Real.sq_sqrt hg
  have hκ : 0 ≤ κ := norm_nonneg _
  have hκG : κ ≤ G/4 := by
    apply le_of_sq_le_sq _ (by positivity)
    have h : κ^2 ≤ (1/4)^2*g := hslope
    rw [← hG2] at h
    nlinarith
  have he : 0 ≤ e := hnn c
  have hE : Real.sqrt e ≤ ‖c‖/4 := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have := hdef c
    change e ≤ _
    nlinarith
  have hE0 := Real.sqrt_nonneg e
  have hE2 : (Real.sqrt e)^2 = e := Real.sq_sqrt he
  have hK : V₀ β-D β = D c+u := by
    rw [heq]; simp only [c,map_sub]; abel
  have hKu : u-D (-c) = V₀ β-D β := by rw [hK,map_neg]; abel
  have h1 : |⟪D β,u⟫| ≤ G*((1/4)*κ) := by
    have := hcross β (-c); rwa [hKu] at this
  have h2 : |⟪D c,u⟫| ≤ Real.sqrt e*((1/4)*κ) := by
    have := hcross c (-c); rwa [hKu] at this
  let b := ⟪β,c⟫-⟪D β,D c⟫
  have hb : b^2 ≤ g*e := by
    apply psd_cauchy g e b he
    intro t
    have h := hnn (β+t • c)
    rw [map_add,map_smul,norm_add_sq_real,norm_add_sq_real,norm_smul,norm_smul,
      inner_smul_right,inner_smul_right,mul_pow,mul_pow,Real.norm_eq_abs,sq_abs] at h
    simp only [g,e,b]
    linarith
  have hb' : |b| ≤ G*(‖c‖/4) := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc b^2 ≤ g*e := hb
      _ = G^2*(Real.sqrt e)^2 := by rw [hG2,hE2]
      _ ≤ G^2*(‖c‖/4)^2 := by gcongr
      _ = _ := by ring
  have hP : ⟪β,c⟫ ≤ 0 := by
    simp only [c,inner_sub_right,real_inner_self_eq_norm_sq]
    linarith
  -- twice the inner product of the slope and its error
  have hi : ⟪D β,V₀ β-D β⟫ = (g-κ^2)/2 := by
    have h := norm_add_sq_real (D β) (V₀ β-D β)
    rw [add_sub_cancel,V₀.norm_map] at h
    simp only [g,κ]
    linarith
  have hii : ⟪D β,V₀ β-D β⟫ = ⟪β,c⟫-b+⟪D β,u⟫ := by
    rw [hK,inner_add_right]; simp only [b]; ring
  have hDc : ‖D c‖^2 ≤ ‖D c‖*κ+Real.sqrt e*((1/4)*κ) := by
    have h : ‖D c‖^2 = ⟪D c,V₀ β-D β⟫-⟪D c,u⟫ := by
      rw [hK,inner_add_right,real_inner_self_eq_norm_sq]; ring
    rw [h]
    have := real_inner_le_norm (D c) (V₀ β-D β)
    have := (abs_le.mp h2).1
    linarith
  have hDc1 : ‖D c‖ ≤ ‖c‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith
  have hc0 : 0 ≤ ‖c‖ := norm_nonneg _
  have hγ : ‖c‖ ≤ 17/60*G := by
    rcases hc0.eq_or_lt with h0 | hp
    · rw [← h0]; positivity
    have h3 : (15/16)*‖c‖^2 ≤ ‖c‖*(G/4)+‖c‖/4*((1/4)*(G/4)) := by
      have h4 := hdef c
      calc (15/16)*‖c‖^2 ≤ ‖D c‖^2 := by linarith
        _ ≤ _ := hDc
        _ ≤ _ := by gcongr
    have h5 : ‖c‖*((15/16)*‖c‖) ≤ ‖c‖*(17/64*G) := by nlinarith
    have := le_of_mul_le_mul_left h5 hp
    linarith
  have hfin : g ≤ 0 := by
    have h4 := (abs_le.mp h1).2
    have h5 := (abs_le.mp hb').1
    have h6 : G*((1/4)*κ) ≤ g/16 := by
      rw [← hG2]; nlinarith
    have h7 : G*(‖c‖/4) ≤ 17/240*g := by
      rw [← hG2]; nlinarith
    have h8 : κ^2 ≤ g/16 := by
      rw [← hG2]; nlinarith
    linarith
  by_contra hne
  have := hpos β hne
  have : 0 < g := by simp only [g]; nlinarith [norm_nonneg (D β)]
  linarith

end Algebra

end PL
