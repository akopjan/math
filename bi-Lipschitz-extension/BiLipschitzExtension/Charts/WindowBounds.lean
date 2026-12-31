module

public import BiLipschitzExtension.Charts.HeightDerivative
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section
noncomputable section
open Set Filter Topology Classical
namespace BiLipschitzExtension

variable {m : ℕ}

/-- Piecewise field with zero outside the windows. The disjointness and
neighborhood conditions ensure agreement with a single smooth piece locally. -/
def localizedField {I Y : Type} [Zero Y] (C : I → Set (E (m+1)))
    (g : I → E (m+1) → Y) (x : E (m+1)) : Y :=
  if h : ∃ i, x ∈ C i then g h.choose x else 0

theorem localizedField_inside {I Y : Type} [Zero Y] {C : I → Set (E (m+1))}
    (hC : Pairwise (fun i j => Disjoint (C i) (C j))) (g : I → E (m+1) → Y) {i x} (hx : x ∈ C i) :
    localizedField C g x = g i x := by
  classical
  unfold localizedField
  have he : ∃ j, x ∈ C j := ⟨i,hx⟩
  rw [dite_eq_left he]
  have hj : he.choose = i := by
    by_contra hh
    exact Set.disjoint_left.mp (hC hh) he.choose_spec hx
  rw [hj]

theorem localizedField_outside {I Y : Type} [Zero Y] {C : I → Set (E (m+1))}
    (g : I → E (m+1) → Y) {x} (hx : ∀ i, x ∉ C i) : localizedField C g x = 0 := by
  classical
  unfold localizedField
  rw [dite_eq_right (fun ⟨i,hi⟩ => hx i hi)]

theorem localizedField_eventuallyEq {I Y : Type} [Zero Y] {C : I → Set (E (m+1))}
    (hC : Pairwise (fun i j => Disjoint (C i) (C j))) (g : I → E (m+1) → Y) {i x} (hx : x ∈ C i)
    (ho : ∀ j, EqOn (g j) (fun _ => 0) (C j)ᶜ)
    (hN : ∀ᶠ y in 𝓝 x, ∀ j, y ∈ C j → x ∈ C j) :
    localizedField C g =ᶠ[𝓝 x] g i := by
  classical
  filter_upwards [hN] with y hy
  by_cases h : y ∈ C i
  · exact localizedField_inside hC g h
  · rw [localizedField_outside g (fun j hj => by
      by_cases hji : j = i
      · exact h (hji ▸ hj)
      · exact Set.disjoint_left.mp (hC hji) (hy j hj) hx),ho i h]

theorem scaled_localizedField {I Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : I → Set (E (m+1))} (hC : Pairwise (fun i j => Disjoint (C i) (C j))) (g : I → E (m+1) → Y)
    (ho : ∀ j, EqOn (g j) (fun _ => 0) (C j)ᶜ)
    (hN : ∀ x ∈ half m, ∀ᶠ y in 𝓝 x, ∀ j, y ∈ C j → x ∈ C j)
    (hs : ∀ j (l : ℕ) x, x ∈ C j → ContDiffAt ℝ l (g j) x)
    (hB : ∀ l : ℕ, ∃ B : ℝ, ∀ j x, x ∈ C j → x ∈ half m →
      height x ^ l * ‖iteratedFDeriv ℝ l (g j) x‖ ≤ B) :
    scaled (localizedField C g) := by
  classical
  have hz {x : E (m+1)} (hx : x ∈ half m) (hc : ∀ i, x ∉ C i) :
      localizedField C g =ᶠ[𝓝 x] fun _ => 0 :=
    (hN x hx).mono fun y hy => localizedField_outside g fun i hi => hc i (hy i hi)
  constructor
  · intro l x hx
    by_cases h : ∃ i, x ∈ C i
    · obtain ⟨i,hi⟩ := h
      exact ((hs i l x hi).congr_of_eventuallyEq (localizedField_eventuallyEq hC g hi ho (hN x hx))).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq (hz hx fun i hi => h ⟨i,hi⟩)).contDiffWithinAt
  · intro l
    obtain ⟨B,hB'⟩ := hB l
    refine ⟨max 0 B,fun x hx => ?_⟩
    by_cases h : ∃ i, x ∈ C i
    · obtain ⟨i,hi⟩ := h
      rw [(localizedField_eventuallyEq hC g hi ho (hN x hx)).iteratedFDeriv ℝ l |>.eq_of_nhds]
      exact (hB' i x hi hx).trans (le_max_right _ _)
    · rw [((hz hx fun i hi => h ⟨i,hi⟩).iteratedFDeriv ℝ l).eq_of_nhds]
      by_cases hh : l = 0
      · subst l
        simp
      · simp [iteratedFDeriv_const_of_ne hh]

theorem affine_scale_deriv {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : E (m+1) →L[ℝ] X) (a : ℝ)
    (p : X) (g : X → Y) (l : ℕ) (hg : ContDiff ℝ l g) (x : E (m+1)) :
    ‖iteratedFDeriv ℝ l (fun u => g (a⁻¹ • L u + p)) x‖ ≤
      ‖iteratedFDeriv ℝ l g (a⁻¹ • L x+p)‖ * (|a⁻¹| * ‖L‖)^l := by
  let M := a⁻¹ • L
  have hg' : ContDiff ℝ l (fun z : X => g (z+p)) := hg.comp (contDiff_id.add contDiff_const)
  change ‖iteratedFDeriv ℝ l ((fun z : X => g (z+p)) ∘ M) x‖ ≤ _
  rw [M.iteratedFDeriv_comp_right hg' x le_rfl,iteratedFDeriv_comp_add_right]
  have h := (iteratedFDeriv ℝ l g (M x+p)).norm_compContinuousLinearMap_le (fun _ => M)
  change ‖(iteratedFDeriv ℝ l g ((a⁻¹ • L) x + p)).compContinuousLinearMap (fun _ => a⁻¹ • L)‖ ≤
    ‖iteratedFDeriv ℝ l g ((a⁻¹ • L) x+p)‖ * (|a⁻¹| * ‖L‖)^l
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,M,norm_smul,Real.norm_eq_abs] using h

theorem affine_scale_weighted_deriv {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : E (m+1) →L[ℝ] X) {a c B : ℝ}
    (ha : 0 < a) (p : X) (g : X → Y) (l : ℕ) (hg : ContDiff ℝ l g) (x : E (m+1))
    (ht : 0 ≤ height x) (hc : height x ≤ c*a) (_hB : 0 ≤ B)
    (hb : ‖iteratedFDeriv ℝ l g (a⁻¹ • L x+p)‖ ≤ B) :
    height x ^ l * ‖iteratedFDeriv ℝ l (fun u => g (a⁻¹ • L u+p)) x‖ ≤ (c*‖L‖)^l * B := by
  have hi : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
  have hch : height x * (a⁻¹ * ‖L‖) ≤ c*‖L‖ := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rwa [← div_eq_mul_inv,div_le_iff₀ ha]
  have hbound := affine_scale_deriv L a p g l hg x
  rw [abs_of_nonneg hi] at hbound
  apply (mul_le_mul_of_nonneg_left hbound (pow_nonneg ht _)).trans
  calc
    _ = (height x * (a⁻¹ * ‖L‖))^l * ‖iteratedFDeriv ℝ l g (a⁻¹ • L x+p)‖ := by
      rw [mul_pow]
      ring
    _ ≤ (c*‖L‖)^l * B := mul_le_mul (pow_le_pow_left₀ (by positivity) hch _) hb (norm_nonneg _) (by positivity [show 0 ≤ c from (mul_nonneg_iff_of_pos_right ha).mp (ht.trans hc)])

theorem derivative_bound_compact {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set X} (hU : IsCompact U)
    {g : X → Y} {l : ℕ} (hg : ContDiff ℝ l g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ U, ‖iteratedFDeriv ℝ l g x‖ ≤ B := by
  by_cases hn : U.Nonempty
  · obtain ⟨x,_,hx⟩ := hU.exists_isMaxOn hn ((hg.continuous_iteratedFDeriv le_rfl).norm.continuousOn)
    exact ⟨_,norm_nonneg _,fun y hy => hx hy⟩
  · exact ⟨0,le_rfl,fun x hx => (hn ⟨x,hx⟩).elim⟩

end BiLipschitzExtension
end
