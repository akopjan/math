module

public import SimplifiedStep
public import JoinNormalization

@[expose] public section

open Set
open scoped BigOperators
namespace PL
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι : Type*} [Fintype ι]

/-- The exterior-to-exterior term of the variance identity directly
bounds the distance between two actual exterior arguments. The
strictly short comparison formula is only needed on this pair.
No limiting active lists, frozen representations or inverses are used. -/
theorem actual_join_exterior_localization {p : ι → E} {q : ι → F} {U : E → F}
    (J M : MarkedJoin p q U)
    (hmarks : ∀ i j, ‖q i-q j‖ ≤ ‖p i-p j‖)
    (hU : ‖U J.y-U M.y‖ ≤ ‖J.y-M.y‖)
    (c a : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ a)
    (hstrict : ‖U J.y-U M.y‖ ≤ c*‖J.y-M.y‖+a)
    (b e : ℝ) (hb : 0 < b) (he : 0 ≤ e) (hρ : 0 < J.weight none)
    (hmass : b*J.weight none ≤ M.weight none)
    (hsecant : ‖J.point-M.point‖ ≤ e*J.weight none) :
    ‖J.y-M.y‖ ≤ (a+e/Real.sqrt b)/(1-c) := by
  have hdef := frozen_join_localization J M hmarks hU hρ b e hb he hmass hsecant
  let r := e/Real.sqrt b
  have hr : 0 ≤ r := div_nonneg he (Real.sqrt_nonneg _)
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hrs : b*r^2 = e^2 := by
    dsimp [r]
    rw [div_pow]
    field_simp [hs.ne']
    rw [Real.sq_sqrt hb.le]
    ring
  have hsq : ‖J.y-M.y‖^2 ≤ ‖U J.y-U M.y‖^2 + r^2 := by
    rw [← hrs] at hdef
    nlinarith only [hdef, show 0 < b from hb]
  have hnorm : ‖J.y-M.y‖ ≤ ‖U J.y-U M.y‖+r := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [mul_nonneg (norm_nonneg (U J.y-U M.y)) hr]
  rw [le_div_iff₀ (sub_pos.mpr hc1)]
  nlinarith [hnorm,hstrict]

/-- The exterior mass of any actual representation of a point on a
segment is bounded below by a fixed multiple of a common reference
mass at the two endpoints. Affine heights suffice: the minimum height
is concave on the segment. -/
theorem segment_mass_lower {κ : Type*} [Fintype κ]
    (h : κ → E →ᵃ[ℝ] ℝ)
    (x y z : E) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hz : z = (1-t) • x+t • y)
    (a M ρ r : ℝ) (hM : 0 < M)
    (hx : ∀ j, a*ρ ≤ h j x) (hy : ∀ j, a*ρ ≤ h j y)
    (hupper : ∃ j, h j z ≤ M*r) :
    (a/M)*ρ ≤ r := by
  obtain ⟨j,hj⟩ := hupper
  have hlin : h j z = (1-t)*h j x+t*h j y := by
    have h' := grouped_height (h j) x (fun _ : Unit => y) (1-t) (fun _ => t)
      (by simp)
    simpa [hz] using h'
  have hlow : a*ρ ≤ h j z := by
    rw [hlin]
    nlinarith [mul_le_mul_of_nonneg_left (hx j) (sub_nonneg.mpr ht1),
      mul_le_mul_of_nonneg_left (hy j) ht]
  rw [div_mul_eq_mul_div,div_le_iff₀ hM]
  nlinarith

/-- Quantitative localization of all actual join representations along
a short source segment. In the final maximal-face step this replaces
interpolating formal weights and then taking limits of new active sets. -/
theorem segment_exterior_localization {p : ι → E} {q : ι → F} {U : E → F}
    (J L M : MarkedJoin p q U)
    (hmarks : ∀ i j, ‖q i-q j‖ ≤ ‖p i-p j‖)
    (hU : ‖U J.y-U M.y‖ ≤ ‖J.y-M.y‖)
    (c a : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ a)
    (hstrict : ‖U J.y-U M.y‖ ≤ c*‖J.y-M.y‖+a)
    {κ : Type*} [Fintype κ] (h : κ → E →ᵃ[ℝ] ℝ)
    (d H e : ℝ) (hd : 0 < d) (hH : 0 < H) (he : 0 ≤ e)
    (hρ : 0 < J.weight none)
    (hx : ∀ j, d*J.weight none ≤ h j J.point)
    (hy : ∀ j, d*J.weight none ≤ h j L.point)
    (hupper : ∃ j, h j M.point ≤ H*M.weight none)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hseg : M.point = (1-t) • J.point+t • L.point)
    (hshort : ‖J.point-L.point‖ ≤ e*J.weight none) :
    ‖J.y-M.y‖ ≤ (a+e/Real.sqrt (d/H))/(1-c) := by
  apply actual_join_exterior_localization J M hmarks hU c a hc hc1 ha hstrict
    (d/H) e (div_pos hd hH) he hρ
  · exact segment_mass_lower h J.point L.point M.point t ht ht1 hseg d H
      (J.weight none) (M.weight none) hH hx hy hupper
  · have hdiff : J.point-M.point = t • (J.point-L.point) := by rw [hseg]; module
    rw [hdiff,norm_smul,Real.norm_of_nonneg ht]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans hshort

end PL
