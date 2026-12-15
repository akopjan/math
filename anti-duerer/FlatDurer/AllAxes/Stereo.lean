module

public import FlatDurer.AllAxes.Pencil

public section

/-!
# AllAxes: stereographic coordinates and the circle-power identities

`sig x y` is the inverse stereographic projection from the south pole `s = (0,0,-1)`:
`sig x y = (2x, 2y, 1 - x² - y²) / (1 + x² + y²)`, a point of the unit sphere; `proj` (central
projection from `s` to `z = 0`) inverts it.  Planes and circles correspond:

* for a circle with centre `(m₁, m₂)` and squared radius `ρ`, the plane `⟪circNrm, x⟫ = circOff`
  satisfies `⟪circNrm, sig x y⟫ - circOff = -pow(x, y) / (1 + x² + y²)` where
  `pow = (x-m₁)² + (y-m₂)² - ρ`; at the south pole the value is `-1`;
* for a line `a₁ x + a₂ y = c`, the plane through `s` gives `2 (a₁ x + a₂ y - c) / (1 + x² + y²)`.

These exact identities certify all supporting planes of the explicit polyhedron.
The last part is the *axis cover*: every axis has a representative `u'` in the closed upper
hemisphere, whose stereographic coordinate lies in the closed unit disk and maps back to `u'`.
-/

namespace FlatDurer
namespace AllAxes

open Set

/-- Inverse stereographic projection. -/
@[expose] noncomputable def sig (x y : ℝ) : E3 :=
  !₂[2 * x / (1 + x ^ 2 + y ^ 2), 2 * y / (1 + x ^ 2 + y ^ 2), (1 - x ^ 2 - y ^ 2) / (1 + x ^ 2 + y ^ 2)]

theorem one_add_sq_pos (x y : ℝ) : 0 < 1 + x ^ 2 + y ^ 2 := by positivity

theorem inner_coords (n : E3) (a b c : ℝ) :
    inner ℝ n (!₂[a, b, c] : E3) = n 0 * a + n 1 * b + n 2 * c := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  ring

theorem sig_two (x y : ℝ) : 1 + sig x y 2 = 2 / (1 + x ^ 2 + y ^ 2) := by
  have := one_add_sq_pos x y
  simp [sig]
  field_simp
  ring

theorem proj_sig (x y : ℝ) : proj (sig x y) = !₂[x, y, 0] := by
  have h := one_add_sq_pos x y
  have h2 := sig_two x y
  ext i
  fin_cases i <;> simp [proj, h2] <;> simp [sig] <;> field_simp

theorem norm_sig (x y : ℝ) : ‖sig x y‖ = 1 := by
  have h := one_add_sq_pos x y
  have hsq : ‖sig x y‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, sig, inner_coords]
    simp
    field_simp
    ring
  have := norm_nonneg (sig x y)
  nlinarith [sq_nonneg (‖sig x y‖ - 1)]

/-- Normal of the plane of a circle (centre `(m₁, m₂)`, squared radius `ρ`). -/
@[expose] noncomputable def circNrm (m₁ m₂ ρ : ℝ) : E3 := !₂[m₁, m₂, (1 + ρ - m₁ ^ 2 - m₂ ^ 2) / 2]

/-- Offset of the plane of a circle. -/
@[expose] noncomputable def circOff (m₁ m₂ ρ : ℝ) : ℝ := (1 - ρ + m₁ ^ 2 + m₂ ^ 2) / 2

/-- Power of a point with respect to a circle. -/
@[expose] def cpow (m₁ m₂ ρ x y : ℝ) : ℝ := (x - m₁) ^ 2 + (y - m₂) ^ 2 - ρ

theorem circ_sig (m₁ m₂ ρ x y : ℝ) :
    inner ℝ (circNrm m₁ m₂ ρ) (sig x y) - circOff m₁ m₂ ρ =
      -cpow m₁ m₂ ρ x y / (1 + x ^ 2 + y ^ 2) := by
  have h := one_add_sq_pos x y
  rw [sig, inner_coords]
  simp [circNrm, circOff, cpow]
  field_simp
  ring

theorem circ_pole (m₁ m₂ ρ : ℝ) :
    inner ℝ (circNrm m₁ m₂ ρ) southPole - circOff m₁ m₂ ρ = -1 := by
  rw [southPole, inner_coords]
  simp [circNrm, circOff]
  ring

/-- Normal of the plane through the south pole over the line `a₁ x + a₂ y = c`. -/
@[expose] noncomputable def lineNrm (a₁ a₂ c : ℝ) : E3 := !₂[a₁, a₂, -c]

theorem line_sig (a₁ a₂ c x y : ℝ) :
    inner ℝ (lineNrm a₁ a₂ c) (sig x y) - c = 2 * (a₁ * x + a₂ * y - c) / (1 + x ^ 2 + y ^ 2) := by
  have h := one_add_sq_pos x y
  rw [sig, inner_coords]
  simp [lineNrm]
  field_simp
  ring

theorem line_pole (a₁ a₂ c : ℝ) : inner ℝ (lineNrm a₁ a₂ c) southPole - c = 0 := by
  rw [southPole, inner_coords]
  simp [lineNrm]

/-- Chordal distance. -/
theorem chord_sq (x y x' y' : ℝ) :
    ‖sig x y - sig x' y'‖ ^ 2 =
      4 * ((x - x') ^ 2 + (y - y') ^ 2) / ((1 + x ^ 2 + y ^ 2) * (1 + x' ^ 2 + y' ^ 2)) := by
  have h := one_add_sq_pos x y
  have h' := one_add_sq_pos x' y'
  rw [← real_inner_self_eq_norm_sq]
  have : sig x y - sig x' y' =
      !₂[2 * x / (1 + x ^ 2 + y ^ 2) - 2 * x' / (1 + x' ^ 2 + y' ^ 2),
         2 * y / (1 + x ^ 2 + y ^ 2) - 2 * y' / (1 + x' ^ 2 + y' ^ 2),
         (1 - x ^ 2 - y ^ 2) / (1 + x ^ 2 + y ^ 2) - (1 - x' ^ 2 - y' ^ 2) / (1 + x' ^ 2 + y' ^ 2)] := by
    ext i; fin_cases i <;> simp [sig]
  rw [this, inner_coords]
  simp
  field_simp
  ring

/-! ## The axis cover -/

/-- Every unit vector, up to sign, has its stereographic coordinate in the closed unit disk. -/
theorem axis_cover {u : E3} (hu : ‖u‖ = 1) :
    ∃ u' : E3, (u' = u ∨ u' = -u) ∧ 0 ≤ u' 2 ∧
      (proj u' 0) ^ 2 + (proj u' 1) ^ 2 ≤ 1 ∧ sig (proj u' 0) (proj u' 1) = u' := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq u
    rw [hu] at h
    have hu3 : (!₂[u 0, u 1, u 2] : E3) = u := by ext i; fin_cases i <;> simp
    have e := inner_coords u (u 0) (u 1) (u 2)
    rw [hu3] at e
    nlinarith
  have main : ∀ v : E3, v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 → 0 ≤ v 2 →
      (proj v 0) ^ 2 + (proj v 1) ^ 2 ≤ 1 ∧ sig (proj v 0) (proj v 1) = v := by
    intro v hv hv2
    have hpos : 0 < 1 + v 2 := by linarith
    have p0 : proj v 0 = v 0 / (1 + v 2) := by simp [proj]
    have p1 : proj v 1 = v 1 / (1 + v 2) := by simp [proj]
    rw [p0, p1]
    have hdisk : (v 0 / (1 + v 2)) ^ 2 + (v 1 / (1 + v 2)) ^ 2 = (1 - v 2) / (1 + v 2) := by
      field_simp
      nlinarith
    refine ⟨?_, ?_⟩
    · rw [hdisk, div_le_one hpos]; linarith
    · have hden : 1 + (v 0 / (1 + v 2)) ^ 2 + (v 1 / (1 + v 2)) ^ 2 = 2 / (1 + v 2) := by
        rw [add_assoc, hdisk]; field_simp; ring
      ext i
      fin_cases i <;> simp only [sig] <;> simp [hden] <;> field_simp <;> nlinarith
  by_cases h2 : 0 ≤ u 2
  · exact ⟨u, Or.inl rfl, h2, main u hsq h2⟩
  · have h2' : 0 ≤ (-u) 2 := by simp; linarith
    have hsq' : (-u) 0 ^ 2 + (-u) 1 ^ 2 + (-u) 2 ^ 2 = 1 := by simpa using hsq
    exact ⟨-u, Or.inr rfl, h2', main (-u) hsq' h2'⟩

end AllAxes
end FlatDurer
