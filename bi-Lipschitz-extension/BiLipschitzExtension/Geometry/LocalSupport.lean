module

public import BiLipschitzExtension.Geometry.Paste

@[expose] public section
noncomputable section
open Set Classical
namespace BiLipschitzExtension

/-- A map on an open set that fixes the complement of a smaller closed
set has the same Lipschitz bound after extension by the identity. -/
theorem extendIdentity_upper {n : ℕ} {U K : Set (E n)} (ho : IsOpen U)
    (hc : IsClosed K) (hKU : K ⊆ U) (L : ℝ) (hL : 1 ≤ L)
    (f : E n → E n) (hf : ∀ x ∈ U, ∀ y ∈ U, dist (f x) (f y) ≤ L * dist x y)
    (hfix : EqOn f id (U \ K)) (x y : E n) :
    dist (U.piecewise f id x) (U.piecewise f id y) ≤ L * dist x y := by
  classical
  have hcross (u : E n) (hu : u ∈ U) (v : E n) (hv : v ∉ U) :
      dist (f u) v ≤ L * dist u v := by
    obtain ⟨z,hz,hzU,he⟩ := segment_frontier U ho u v hu hv
    have hnK : z ∉ K := fun hk => hzU (hKU hk)
    obtain ⟨r,hr,hrK⟩ := Metric.isOpen_iff.mp hc.isOpen_compl z hnK
    have hfz : dist (f u) z ≤ L * dist u z := by
      apply le_of_forall_pos_le_add
      intro ε hε
      let a := min r (ε / (L+1))
      have ha : 0 < a := lt_min hr (div_pos hε (by linarith))
      obtain ⟨w,hw,hd⟩ := Metric.mem_closure_iff.mp hz a ha
      have hwK : w ∉ K := hrK (Metric.mem_ball.mpr (by rw [dist_comm]; exact hd.trans_le (min_le_left _ _)))
      have heq : f w = w := hfix ⟨hw,hwK⟩
      have h1 := hf u hu w hw
      rw [heq] at h1
      have h2 := dist_triangle (f u) w z
      have h3 := dist_triangle u z w
      have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ L)
      have h5 : dist z w * (L+1) ≤ ε :=
        (le_div_iff₀ (by linarith : 0 < L+1)).mp (hd.le.trans (min_le_right _ _))
      rw [dist_comm w z] at h2
      linarith
    calc
      _ ≤ dist (f u) z + dist z v := dist_triangle _ _ _
      _ ≤ L * dist u z + L * dist z v :=
        add_le_add hfz (le_mul_of_one_le_left dist_nonneg hL)
      _ = _ := by rw [← mul_add,he]
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
  · simpa [piecewise, hx,hy] using hf x hx y hy
  · simpa [piecewise, hx,hy] using hcross x hx y hy
  · simpa [piecewise, hx,hy,dist_comm] using hcross y hy x hx
  · simp [piecewise, hx,hy,le_mul_of_one_le_left dist_nonneg hL]

theorem extendIdentity {n : ℕ} {U K : Set (E n)} (ho : IsOpen U)
    (hc : IsClosed K) (hKU : K ⊆ U) (L : ℝ) (hL : 1 ≤ L)
    (f g : E n → E n) (hfU : MapsTo f U U) (hgU : MapsTo g U U)
    (hf : ∀ x ∈ U, ∀ y ∈ U, dist (f x) (f y) ≤ L * dist x y)
    (hg : ∀ x ∈ U, ∀ y ∈ U, dist (g x) (g y) ≤ L * dist x y)
    (hgf : EqOn (g ∘ f) id U) (hfg : EqOn (f ∘ g) id U)
    (hfix : EqOn f id (U \ K)) :
    ∃ T : E n ≃ₜ E n, BL L univ T ∧ EqOn T f U ∧ EqOn T id (U \ K) ∧ EqOn T id Uᶜ := by
  classical
  let F := U.piecewise f id
  let G := U.piecewise g id
  have hfix' : EqOn g id (U \ K) := by
    intro x hx
    have he : g (f x) = x := hgf hx.1
    have he' : f x = x := hfix hx
    rwa [he'] at he
  have h1 : ∀ x, G (F x) = x := by
    intro x
    by_cases hx : x ∈ U
    · simpa [G,F,piecewise,hx,hfU hx] using hgf hx
    · simp [G,F,hx]
  have h2 : ∀ x, F (G x) = x := by
    intro x
    by_cases hx : x ∈ U
    · simpa [G,F,piecewise,hx,hgU hx] using hfg hx
    · simp [G,F,piecewise,hx]
  have hb : BL L univ F := by
    intro x _ y _
    have hh := extendIdentity_upper ho hc hKU L hL g hg hfix' (F x) (F y)
    change dist (G (F x)) (G (F y)) ≤ L * dist (F x) (F y) at hh
    exact ⟨by simpa only [h1] using hh,
      extendIdentity_upper ho hc hKU L hL f hf hfix x y⟩
  refine ⟨homeomorphOfBL (by linarith) hb (fun y => ⟨G y,h2 y⟩),hb,?_,?_,?_⟩
  · intro x hx
    change F x = f x
    simp [F,hx]
  · intro x hx
    change F x = id x
    simp [F,hx.1,hfix hx]
  · intro x hx
    change F x = id x
    exact piecewise_eq_of_notMem U f id hx

end BiLipschitzExtension
end
