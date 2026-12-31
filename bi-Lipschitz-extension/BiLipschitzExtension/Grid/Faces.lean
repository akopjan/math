module

public import BiLipschitzExtension.Contracts

@[expose] public section

noncomputable section

open Set

namespace BiLipschitzExtension

/-- Replacing one varying coordinate of the witness by a nearby endpoint
makes it a witness for the tube of the face boundary. -/
theorem tube_boundary_of_near_endpoint {n : ℕ} (F : Face n) {a : ℝ} {x : E n}
    (hx : x ∈ tube a F.carrier) {i : Fin n} (hi : i ∈ F.axes) {b : ℝ}
    (hb : b = (F.base i : ℝ) ∨ b = (F.base i : ℝ) + 1)
    (hd : |x i - b| < a) : x ∈ tube a F.boundary := by
  classical
  obtain ⟨y, hy, hxy⟩ := hx
  let z : E n := WithLp.toLp 2 (fun j => if j = i then b else y j)
  have hz₁ : z i = b := by simp [z]
  have hz₂ (j : Fin n) (hj : j ≠ i) : z j = y j := by simp [z, hj]
  refine ⟨z, ⟨?_, i, hi, ?_⟩, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left hi, hz₁]
      rcases hb with rfl | rfl <;> constructor <;> linarith
    · rw [hz₂ j hj]
      exact hy j
  · rwa [hz₁]
  · intro j
    change |x j - z j| < a
    by_cases hj : j = i
    · simpa [hj, hz₁] using hd
    · rw [hz₂ j hj]
      exact hxy j

/-- At distance below one, the only integer values near a closed unit
interval with integer endpoints are its endpoints. -/
private theorem int_eq_endpoint_of_near_unit_interval {b c : ℤ} {y : ℝ}
    (hy₀ : (b : ℝ) ≤ y) (hy₁ : y ≤ (b : ℝ) + 1)
    (hc : |y - (c : ℝ)| < 1) : c = b ∨ c = b + 1 := by
  have h := abs_lt.mp hc
  have hlo : b ≤ c := by
    by_contra! hh
    have h' : ((c : ℝ) + 1) ≤ (b : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hh)
    linarith
  have hup : c ≤ b + 1 := by
    by_contra! hh
    have h' : ((b : ℝ) + 2) ≤ (c : ℝ) := by
      have hi : b + 2 ≤ c := by omega
      exact_mod_cast hi
    linarith
  omega

private theorem close_face_boundary {n : ℕ} (F G : Face n) (hne : F ≠ G)
    (hcard : F.axes.card = G.axes.card) {a : ℝ} (ha : a < 1/4) {x : E n}
    (hF : x ∈ tube a F.carrier) (hG : x ∈ tube a G.carrier) :
    x ∈ tube a F.boundary := by
  classical
  obtain ⟨y, hy, hxy⟩ := hF
  obtain ⟨z, hz, hxz⟩ := hG
  have hYZ (i : Fin n) : |y i - z i| < 2*a := by
    have h1 : |x i - y i| < a := hxy i
    have h2 : |x i - z i| < a := hxz i
    exact abs_lt.mpr (by have := abs_lt.mp h1; have := abs_lt.mp h2; constructor <;> linarith)
  by_cases hFG : F.axes = G.axes
  · have hdiff : ∃ i, F.base i ≠ G.base i := by
      by_contra! h
      exact hne (by
        have hbase := funext h
        cases F
        cases G
        cases hbase
        cases hFG
        rfl)
    obtain ⟨i, hi⟩ := hdiff
    have hiF : i ∈ F.axes := by
      by_contra h
      have hG' : i ∉ G.axes := by simpa [← hFG] using h
      have htry := hYZ i
      rw [show y i = (F.base i : ℝ) from by simpa only [ite_eq_right h] using hy i,
        show z i = (G.base i : ℝ) from by simpa only [ite_eq_right hG'] using hz i] at htry
      have hlt : |F.base i - G.base i| < (1 : ℤ) := by
        have hlt' : |(F.base i : ℝ) - (G.base i : ℝ)| < 1 := htry.trans (by linarith)
        exact_mod_cast hlt'
      have hEq : F.base i = G.base i := by
        have := abs_lt.mp hlt
        omega
      exact hi hEq
    have hiG : i ∈ G.axes := by simpa [← hFG] using hiF
    have hy' : (F.base i : ℝ) ≤ y i ∧ y i ≤ (F.base i : ℝ) + 1 :=
      by simpa only [ite_eq_left hiF] using hy i
    have hz' : (G.base i : ℝ) ≤ z i ∧ z i ≤ (G.base i : ℝ) + 1 :=
      by simpa only [ite_eq_left hiG] using hz i
    have h1 : |x i - y i| < a := hxy i
    have h2 : |x i - z i| < a := hxz i
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have hnext : (F.base i : ℝ) + 1 ≤ (G.base i : ℝ) := by
        exact_mod_cast (Int.add_one_le_iff.mpr hlt)
      exact tube_boundary_of_near_endpoint F ⟨y, hy, hxy⟩ hiF (Or.inr rfl)
        (abs_lt.mpr (by have := abs_lt.mp h1; have := abs_lt.mp h2; constructor <;> linarith))
    · have hnext : (G.base i : ℝ) + 1 ≤ (F.base i : ℝ) := by
        exact_mod_cast (Int.add_one_le_iff.mpr hgt)
      exact tube_boundary_of_near_endpoint F ⟨y, hy, hxy⟩ hiF (Or.inl rfl)
        (abs_lt.mpr (by have := abs_lt.mp h1; have := abs_lt.mp h2; constructor <;> linarith))
  · obtain ⟨i, hiF, hiG⟩ : ∃ i, i ∈ F.axes ∧ i ∉ G.axes := by
      by_contra! h
      exact hFG (Finset.eq_of_subset_of_card_le (fun i hi => h i hi) hcard.ge)
    have hy' : (F.base i : ℝ) ≤ y i ∧ y i ≤ (F.base i : ℝ) + 1 :=
      by simpa only [ite_eq_left hiF] using hy i
    have hz' : z i = (G.base i : ℝ) := by simpa only [ite_eq_right hiG] using hz i
    have hclose : |y i - (G.base i : ℝ)| < 1 := by rw [← hz']; exact (hYZ i).trans (by linarith)
    have he := int_eq_endpoint_of_near_unit_interval hy'.1 hy'.2 hclose
    have hEnd : (G.base i : ℝ) = (F.base i : ℝ) ∨
        (G.base i : ℝ) = (F.base i : ℝ) + 1 := by
      rcases he with h | h
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr (by exact_mod_cast h)
    apply tube_boundary_of_near_endpoint F ⟨y, hy, hxy⟩ hiF hEnd
    rw [← hz']
    exact hxz i

/-- Two distinct same-dimensional lattice faces with overlapping thin tubes
can overlap only within the tubes of their boundaries. -/
theorem close_faces {n : ℕ} (F G : Face n) (hne : F ≠ G)
    (hcard : F.axes.card = G.axes.card) {a : ℝ} (ha : a < 1/4) {x : E n}
    (hF : x ∈ tube a F.carrier) (hG : x ∈ tube a G.carrier) :
    x ∈ tube a F.boundary ∧ x ∈ tube a G.boundary :=
  ⟨close_face_boundary F G hne hcard ha hF hG,
    close_face_boundary G F hne.symm hcard.symm ha hG hF⟩

end BiLipschitzExtension

end
