module

public import FlatDurer.RobustDefs
public import FlatDurer.Certificate.Witness

public section

/-!
# Robust inequality clauses

The same edge and hub clauses as in `Ineq.lean`, justified for the robust witnesses
`edgeScoreR δR` and `hubWitnessR δR` (`δR = 2⁻⁷⁴`): every coefficient is worsened by
`δ κ_z ‖e‖₁ ‖d_z‖₁`.  In table units (scale `kappaDen · 2⁴¹⁰`) the worsened coefficients are the
integers `eCoefR` and `hCoefR`.
-/

namespace FlatDurer.Cert

open FlatDurer AllAxes

theorem δR_eq : δR = 1 / 2 ^ 74 := by unfold δR; rfl

/-- The robust scale `kappaDen · 2⁴¹⁰`. -/
@[expose] def scaleR : ℚ := (kappaDen : ℚ) * 2 ^ 410

theorem scaleR_pos : 0 < scaleR := by
  unfold scaleR; have := kappaDen_pos; positivity

theorem abs_sub_tbl (a b : ℤ) :
    |(a : ℚ) / 2 ^ 168 - (b : ℚ) / 2 ^ 168| = ((|a - b| : ℤ) : ℚ) / 2 ^ 168 := by
  rw [div_sub_div_same, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ 168)]
  push_cast; rfl

theorem l1_sub (s t : ℕ) : l1 (sub2 (tP s) (tP t)) =
    ((|tX s - tX t| + |tY s - tY t| : ℤ) : ℚ) / 2 ^ 168 := by
  unfold l1 sub2
  rw [tP_eq, tP_eq]
  simp only
  rw [abs_sub_tbl, abs_sub_tbl]
  push_cast; ring

/-! ## Edges -/

/-- Robust edge coefficient in table units. -/
@[expose] def eCoefR (x y : ℕ) (e : ℕ × ℤ × ℤ × ℤ) : ℤ :=
  e.2.2.2 * (2 ^ 74 * ((tX y - tX x) * (tX x - e.2.1) + (tY y - tY x) * (tY x - e.2.2.1)) +
    (|tX y - tX x| + |tY y - tY x|) * (|tX x - e.2.1| + |tY x - e.2.2.1|))

@[expose] def eBoundR (x y : ℕ) (ins outs : List ℕ) (e : ℕ × ℤ × ℤ × ℤ) : ℤ :=
  if e.1 = x then 0 else if ins.contains e.1 = true then eCoefR x y e
  else if outs.contains e.1 = true then 0 else max (eCoefR x y e) 0

@[expose] def edgeWorstR (x y : ℕ) (ins outs : List ℕ) : ℤ := (rowData.map (eBoundR x y ins outs)).sum

theorem edge_termR (x y : ℕ) {e : ℕ × ℤ × ℤ × ℤ} (he : e ∈ rowData) :
    kappa e.1 * (dot2 (sub2 (tP y) (tP x)) (sub2 (tP x) (tP e.1)) +
      δR * l1 (sub2 (tP y) (tP x)) * l1 (sub2 (tP x) (tP e.1))) = (eCoefR x y e : ℚ) / scaleR := by
  obtain ⟨_, _, h1, h2, h3⟩ := rowData_spec he
  have hk : (kappaDen : ℚ) ≠ 0 := by have := kappaDen_pos; positivity
  rw [l1_sub, l1_sub, h3, δR_eq, tP_eq, tP_eq, tP_eq]
  unfold eCoefR scaleR dot2 sub2
  rw [h1, h2]
  unfold tX tY
  push_cast
  field_simp
  ring

theorem edge_boundR {par : ℕ → ℕ} (hpar : IsRimForest par) {x y : ℕ} {ins outs : List ℕ}
    (hy : par x = y) (hin : ∀ z ∈ ins, z ≠ x ∧ Anc par x z)
    (hout : ∀ z ∈ outs, ¬ (z ≠ x ∧ Anc par x z)) :
    edgeScoreR δR par x ≤ (edgeWorstR x y ins outs : ℚ) / scaleR := by
  unfold edgeScoreR
  rw [sum_interior, hy, edgeWorstR, ← sum_map_div]
  apply List.sum_le_sum
  intro e he
  have hS := scaleR_pos
  have h71 := (rowData_spec he).2.1
  rw [edge_termR x y he]
  unfold eBoundR
  by_cases h0 : e.1 = x
  · rw [ite_eq_left h0]
    have : (eCoefR x y e : ℚ) = 0 := by
      unfold eCoefR; rw [(rowData_spec he).2.2.1, (rowData_spec he).2.2.2.1, h0]; unfold tX tY; simp
    rw [this]; split_ifs <;> simp
  rw [ite_eq_right h0]
  by_cases hi : ins.contains e.1 = true
  · rw [ite_eq_left hi]
    have ha := (hin e.1 (by simpa using hi)).2
    rw [ite_eq_left ((ancB_iff hpar h71).2 ha)]
  rw [ite_eq_right hi]
  by_cases ho : outs.contains e.1 = true
  · rw [ite_eq_left ho]
    have ha := hout e.1 (by simpa using ho)
    have : ancB par x e.1 ≠ true := fun h => ha ⟨h0, (ancB_iff hpar h71).1 h⟩
    rw [ite_eq_right this]; simp
  rw [ite_eq_right ho]
  push_cast
  rw [← max_div_div_right hS.le, zero_div]
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

/-! ## The hub -/

/-- Robust hub coefficient of functional `t` in case `s`, in table units. -/
@[expose] def hCoefR (t s : ℕ) (e : ℕ × ℤ × ℤ × ℤ) : ℤ :=
  if t = 0 then
    e.2.2.2 * ((if s = 1 then 1 else -1) * 2 ^ 74 *
        ((tX 3 - tX 14) * (e.2.1 - tX 3) + (tY 3 - tY 14) * (e.2.2.1 - tY 3)) -
      (|tX 3 - tX 14| + |tY 3 - tY 14|) * (|e.2.1 - tX 3| + |e.2.2.1 - tY 3|))
  else
    e.2.2.2 * (-(if s = 1 then 1 else -1) * 2 ^ 74 *
        ((tX 4 - tX 3) * (e.2.1 - tX 3) + (tY 4 - tY 3) * (e.2.2.1 - tY 3)) -
      (|tX 4 - tX 3| + |tY 4 - tY 3|) * (|e.2.1 - tX 3| + |e.2.2.1 - tY 3|))

@[expose] def hBoundR (t s : ℕ) (ins outs : List ℕ) (e : ℕ × ℤ × ℤ × ℤ) : ℤ :=
  if ins.contains e.1 = true then hCoefR t s e
  else if outs.contains e.1 = true then 0 else min (hCoefR t s e) 0

@[expose] def hubWorstR (t s : ℕ) (ins outs : List ℕ) : ℤ := (rowData.map (hBoundR t s ins outs)).sum

/-- The robust hub term of row `z` for functional `t`, with sign `σ`. -/
@[expose] def hubTermR (t : ℕ) (σ : ℚ) (z : ℕ) : ℚ :=
  if t = 0 then kappa z * (σ * dot2 hubE1 (sub2 (tP z) (tP hub)) - δR * l1 hubE1 * l1 (sub2 (tP z) (tP hub)))
  else kappa z * (-σ * dot2 hubE2 (sub2 (tP z) (tP hub)) - δR * l1 hubE2 * l1 (sub2 (tP z) (tP hub)))

theorem hub_termR (t s : ℕ) {e : ℕ × ℤ × ℤ × ℤ} (he : e ∈ rowData) :
    hubTermR t (if s = 1 then 1 else -1) e.1 = (hCoefR t s e : ℚ) / scaleR := by
  obtain ⟨_, _, h1, h2, h3⟩ := rowData_spec he
  have hk : (kappaDen : ℚ) ≠ 0 := by have := kappaDen_pos; positivity
  unfold hubTermR hCoefR hubE1 hubE2
  rw [l1_sub, l1_sub, l1_sub, h3, δR_eq, hub, tP_eq, tP_eq, tP_eq, tP_eq]
  unfold scaleR dot2 sub2
  rw [h1, h2]
  unfold tX tY
  split_ifs <;> push_cast <;> field_simp <;> ring

theorem sum_flatMap {α : Type} (L : List α) (g : α → List ℕ) (f : ℕ → ℚ) :
    ((L.flatMap g).map f).sum = (L.map fun v => ((g v).map f).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons]

theorem hubSel_sum {par : ℕ → ℕ} (hpar : IsRimForest par) (s : ℕ)
    (hs : (s = 1 ∧ par hub ∉ hubArc) ∨ (s = 2 ∧ par hub ∈ hubArc)) (f : ℕ → ℚ) :
    ((hubSel par).map f).sum = (rowData.map fun e => if avia par s e.1 = true then f e.1 else 0).sum := by
  have hc : hubSelChildren par = children par s := by
    unfold hubSelChildren children
    rcases hs with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rw [ite_eq_right h, ite_eq_left rfl]
    · rw [ite_eq_left h, ite_eq_right (by decide)]
  unfold hubSel
  rw [sum_flatMap, hc]
  have : (children par s).map (fun v => ((((List.range 71).filter fun z =>
      decide (3 ≤ z) && ancB par v z)).map f).sum) = (children par s).map fun c =>
      (rowData.map fun e => if ancB par c e.1 = true then f e.1 else 0).sum := by
    apply List.map_congr_left; intro c _; exact sum_interior (ancB par c) f
  rw [this, sum_comm']
  congr 1
  apply List.map_congr_left
  intro e he
  have h71 := (rowData_spec he).2.1
  rw [sum_unique _ (children_nodup par s) (fun c => ancB par c e.1)]
  · rfl
  · intro c₁ h₁ c₂ h₂ a₁ a₂
    obtain ⟨p₁, i₁⟩ := children_spec h₁
    obtain ⟨p₂, i₂⟩ := children_spec h₂
    exact child_unique hpar i₁ i₂ p₁ p₂ ((ancB_iff hpar h71).1 a₁) ((ancB_iff hpar h71).1 a₂)

theorem hub_lowerR {par : ℕ → ℕ} (hpar : IsRimForest par) (t s : ℕ) {ins outs : List ℕ}
    (hs : (s = 1 ∧ par hub ∉ hubArc) ∨ (s = 2 ∧ par hub ∈ hubArc))
    (hin : ∀ z ∈ ins, avia par s z = true) (hout : ∀ z ∈ outs, avia par s z = false) :
    (hubWorstR t s ins outs : ℚ) / scaleR ≤
      ((hubSel par).map (hubTermR t (if s = 1 then 1 else -1))).sum := by
  rw [hubSel_sum hpar s hs, hubWorstR, ← sum_map_div]
  have hS := scaleR_pos
  apply List.sum_le_sum
  intro e he
  rw [hub_termR t s he]
  unfold hBoundR
  by_cases hi : ins.contains e.1 = true
  · rw [ite_eq_left hi, ite_eq_left (hin e.1 (by simpa using hi))]
  rw [ite_eq_right hi]
  by_cases ho : outs.contains e.1 = true
  · have hav : avia par s e.1 = false := hout e.1 (by simpa using ho)
    rw [ite_eq_left ho]; simp [hav]
  rw [ite_eq_right ho]
  push_cast
  rw [← min_div_div_right hS.le, zero_div]
  split_ifs
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem hub_boundR {par : ℕ → ℕ} (hpar : IsRimForest par) {s : ℕ} {ins outs : List ℕ}
    (hs : (s = 1 ∧ par hub ∉ hubArc) ∨ (s = 2 ∧ par hub ∈ hubArc))
    (hin : ∀ z ∈ ins, avia par s z = true) (hout : ∀ z ∈ outs, avia par s z = false)
    (h0 : 0 < hubWorstR 0 s ins outs) (h1 : 0 < hubWorstR 1 s ins outs) : hubWitnessR δR par := by
  have hS := scaleR_pos
  have hsg : hubSign par = if s = 1 then 1 else -1 := by
    unfold hubSign
    rcases hs with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rw [ite_eq_right h, ite_eq_left rfl]
    · rw [ite_eq_left h, ite_eq_right (by decide)]
  have l0 := hub_lowerR hpar 0 s hs hin hout
  have l1' := hub_lowerR hpar 1 s hs hin hout
  have p0 : (0 : ℚ) < (hubWorstR 0 s ins outs : ℚ) / scaleR := div_pos (by exact_mod_cast h0) hS
  have p1 : (0 : ℚ) < (hubWorstR 1 s ins outs : ℚ) / scaleR := div_pos (by exact_mod_cast h1) hS
  unfold hubWitnessR
  rw [hsg]
  unfold hubTermR at l0 l1'
  simp only [ite_true, one_ne_zero, ite_false] at l0 l1'
  exact ⟨lt_of_lt_of_le p0 l0, lt_of_lt_of_le p1 l1'⟩

end FlatDurer.Cert
