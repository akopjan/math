module

public import FlatDurer.Certificate.Ineq

public section

/-!
# From the cone functionals to the hub witness

`hubWitness` asks for `hubD` in the open cone spanned by `P₀ − P_r`, `P₄ − P_r`, `−(P₁₄ − P_r)`,
`−(P₁₅ − P_r)`.  Of these, `hubU = −(P₁₄ − P_r)` and `hubV = P₄ − P_r` are the extreme rays and
the other two lie strictly between them (checked in the kernel), so a vector with
`det(hubU, D) > 0` and `det(D, hubV) > 0` is a strictly positive combination of all four.
-/

namespace FlatDurer.Cert

open FlatDurer

theorem cone_gen (g0 g1 g2 g3 D : ℚ × ℚ)
    (hδ : 0 < det2 (smul2 (-1) g2) g1) (hp0 : 0 < det2 g0 g1) (hq0 : 0 < det2 (smul2 (-1) g2) g0)
    (hp3 : 0 < det2 (smul2 (-1) g3) g1) (hq3 : 0 < det2 (smul2 (-1) g2) (smul2 (-1) g3))
    (h0 : 0 < det2 (smul2 (-1) g2) D) (h1 : 0 < det2 D g1) :
    ∃ a b c d : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      D = add2 (add2 (smul2 a g0) (smul2 b g1)) (add2 (smul2 (-c) g2) (smul2 (-d) g3)) := by
  set δ := det2 (smul2 (-1) g2) g1 with hδdef
  set P := det2 D g1 with hP
  set Q := det2 (smul2 (-1) g2) D with hQ
  set p0 := det2 g0 g1 with hp0d
  set q0 := det2 (smul2 (-1) g2) g0 with hq0d
  set p3 := det2 (smul2 (-1) g3) g1 with hp3d
  set q3 := det2 (smul2 (-1) g2) (smul2 (-1) g3) with hq3d
  set ε := min (P / (2 * (p0 + p3))) (Q / (2 * (q0 + q3))) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : ε * (p0 + p3) ≤ P / 2 := by
    have := min_le_left (P / (2 * (p0 + p3))) (Q / (2 * (q0 + q3)))
    rw [← hε] at this
    calc ε * (p0 + p3) ≤ P / (2 * (p0 + p3)) * (p0 + p3) := by gcongr
      _ = P / 2 := by field_simp
  have hε2 : ε * (q0 + q3) ≤ Q / 2 := by
    have := min_le_right (P / (2 * (p0 + p3))) (Q / (2 * (q0 + q3)))
    rw [← hε] at this
    calc ε * (q0 + q3) ≤ Q / (2 * (q0 + q3)) * (q0 + q3) := by gcongr
      _ = Q / 2 := by field_simp
  refine ⟨ε, (Q - ε * (q0 + q3)) / δ, (P - ε * (p0 + p3)) / δ, ε, hε0, ?_, ?_, hε0, ?_⟩
  · apply div_pos _ hδ; linarith
  · apply div_pos _ hδ; linarith
  · have hδ0 : δ ≠ 0 := hδ.ne'
    clear_value ε δ P Q p0 q0 p3 q3
    obtain ⟨x0, y0⟩ := g0
    obtain ⟨x1, y1⟩ := g1
    obtain ⟨x2, y2⟩ := g2
    obtain ⟨x3, y3⟩ := g3
    obtain ⟨d1, d2⟩ := D
    simp only [add2, smul2, Prod.mk.injEq]
    constructor
    · field_simp
      subst hδdef hP hQ hp0d hq0d hp3d hq3d
      simp only [det2, smul2]; ring
    · field_simp
      subst hδdef hP hQ hp0d hq0d hp3d hq3d
      simp only [det2, smul2]; ring

theorem cone_facts :
    0 < det2 (smul2 (-1) (sub2 (tP 14) (tP hub))) (sub2 (tP 4) (tP hub)) ∧
    0 < det2 (sub2 (tP 0) (tP hub)) (sub2 (tP 4) (tP hub)) ∧
    0 < det2 (smul2 (-1) (sub2 (tP 14) (tP hub))) (sub2 (tP 0) (tP hub)) ∧
    0 < det2 (smul2 (-1) (sub2 (tP 15) (tP hub))) (sub2 (tP 4) (tP hub)) ∧
    0 < det2 (smul2 (-1) (sub2 (tP 14) (tP hub))) (smul2 (-1) (sub2 (tP 15) (tP hub))) := by
  decide +kernel

/-- The hub witness from the two cone functionals. -/
theorem hubWitness_of_Phi {par : ℕ → ℕ} (h0 : 0 < Phi 0 (hubD par)) (h1 : 0 < Phi 1 (hubD par)) :
    hubWitness par := by
  unfold Phi at h0 h1
  simp only [ite_true, one_ne_zero, ite_false] at h0 h1
  obtain ⟨c1, c2, c3, c4, c5⟩ := cone_facts
  exact cone_gen _ _ _ _ _ c1 c2 c3 c4 c5 h0 h1

/-- A valid hub inequality forces the hub witness. -/
theorem hub_bound {par : ℕ → ℕ} (hpar : IsRimForest par) {s : ℕ} {ins outs : List ℕ}
    (hs : (s = 1 ∧ par hub ∉ hubArc) ∨ (s = 2 ∧ par hub ∈ hubArc))
    (hin : ∀ z ∈ ins, avia par s z = true) (hout : ∀ z ∈ outs, avia par s z = false)
    (h0 : 0 < hubWorst 0 s ins outs) (h1 : 0 < hubWorst 1 s ins outs) : hubWitness par := by
  have hS := scaleS_pos
  apply hubWitness_of_Phi
  · refine lt_of_lt_of_le ?_ (hub_lower hpar 0 s hs hin hout)
    apply div_pos _ hS; exact_mod_cast h0
  · refine lt_of_lt_of_le ?_ (hub_lower hpar 1 s hs hin hout)
    apply div_pos _ hS; exact_mod_cast h1

end FlatDurer.Cert
