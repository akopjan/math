module

public import FlatDurer.Certificate.TablesCheck

public section

/-!
# The inequality clauses

An *edge clause* `edge x y ins outs` says: if `x` has parent `y`, every `z ∈ ins` is a proper
descendant of `x` and no `z ∈ outs` is, then the edge score at `x` is negative.  It is justified by
the worst case integer bound `edgeWorst x y ins outs < 0` (`edge_bound`).

A *hub clause* `hubW s ins outs` (`s = 1`: the hub's parent is not in `hubArc`, the children in
`hubArc` count; `s = 2`: the mirror case) says: if every `z ∈ ins` and no `z ∈ outs` descends from
the hub through a counted child, then `hubD` lies in the open cone of the hub witness.  It is
justified by two worst case integer bounds (`hub_bound`).
-/

namespace FlatDurer.Cert

open FlatDurer

/-! ## Sums over lists -/

theorem sum_map_filter {α : Type} (l : List α) (p : α → Bool) (f : α → ℚ) :
    ((l.filter p).map f).sum = (l.map fun a => if p a = true then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a = true <;> simp [h, ih]

theorem sum_map_div {α : Type} (l : List α) (b : α → ℤ) (S : ℚ) :
    (l.map fun a => (b a : ℚ) / S).sum = ((l.map b).sum : ℚ) / S := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, add_div]

theorem sum_comm' {α β : Type} (L : List α) (M : List β) (F : α → β → ℚ) :
    (L.map fun c => (M.map fun e => F c e).sum).sum = (M.map fun e => (L.map fun c => F c e).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]

theorem sum_unique {α : Type} [DecidableEq α] (L : List α) (hL : L.Nodup) (P : α → Bool) (a : ℚ)
    (hu : ∀ c₁ ∈ L, ∀ c₂ ∈ L, P c₁ = true → P c₂ = true → c₁ = c₂) :
    (L.map fun c => if P c = true then a else 0).sum = if L.any P = true then a else 0 := by
  induction L with
  | nil => simp
  | cons c L ih =>
    rw [List.nodup_cons] at hL
    have ih' := ih hL.2 (fun c₁ h₁ c₂ h₂ => hu c₁ (List.mem_cons_of_mem _ h₁) c₂ (List.mem_cons_of_mem _ h₂))
    simp only [List.map_cons, List.sum_cons, List.any_cons, ih']
    by_cases hc : P c = true
    · have : L.any P = false := by
        rw [Bool.eq_false_iff]
        intro hh
        obtain ⟨c', hc', hP⟩ := List.any_eq_true.1 hh
        have := hu c (List.mem_cons_self ..) c' (List.mem_cons_of_mem _ hc') hc hP
        exact hL.1 (this ▸ hc')
      simp [hc, this]
    · simp [hc]

/-- Sums over the interior rows, as in the blueprint, are sums over `rowData`. -/
theorem sum_interior (q : ℕ → Bool) (f : ℕ → ℚ) :
    (((List.range 71).filter fun z => decide (3 ≤ z) && q z).map f).sum =
      (rowData.map fun e => if q e.1 = true then f e.1 else 0).sum := by
  rw [sum_map_filter]
  have h : List.range 71 = [0, 1, 2] ++ List.range' 3 68 := by decide
  rw [h, List.map_append, List.sum_append, ← rowData_fst, List.map_map]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have e : ∀ z, (decide (3 ≤ z) && q z) = true → q z = true := by
    intro z hz; simp only [Bool.and_eq_true] at hz; exact hz.2
  have hz : (rowData.map ((fun a => if (decide (3 ≤ a) && q a) = true then f a else 0) ∘ Prod.fst)) =
      rowData.map fun e => if q e.1 = true then f e.1 else 0 := by
    apply List.map_congr_left
    intro e he
    have h3 := (rowData_spec he).1
    simp only [Function.comp, h3, decide_true, Bool.true_and]
  rw [hz]
  simp

/-! ## Edge inequalities -/

@[expose] def tX (t : ℕ) : ℤ := (templateRow t).1
@[expose] def tY (t : ℕ) : ℤ := (templateRow t).2.1

/-- `K_z (y − x)·(x − z)` in table units. -/
@[expose] def eCoef (x y : ℕ) (e : ℕ × ℤ × ℤ × ℤ) : ℤ :=
  e.2.2.2 * ((tX y - tX x) * (tX x - e.2.1) + (tY y - tY x) * (tY x - e.2.2.1))

/-- Worst case contribution of the row `e` to the edge score at `x → y`. -/
@[expose] def eBound (x y : ℕ) (ins outs : List ℕ) (e : ℕ × ℤ × ℤ × ℤ) : ℤ :=
  if e.1 = x then 0 else if ins.contains e.1 = true then eCoef x y e
  else if outs.contains e.1 = true then 0 else max (eCoef x y e) 0

@[expose] def edgeWorst (x y : ℕ) (ins outs : List ℕ) : ℤ := (rowData.map (eBound x y ins outs)).sum

/-- The common scale `kappaDen · 2³³⁶`. -/
@[expose] def scaleS : ℚ := (kappaDen : ℚ) * 2 ^ 336

theorem scaleS_pos : 0 < scaleS := by
  unfold scaleS; have := kappaDen_pos; positivity

theorem tP_eq (t : ℕ) : tP t = ((tX t : ℚ) / 2 ^ 168, (tY t : ℚ) / 2 ^ 168) := rfl

theorem edge_term (x y : ℕ) {e : ℕ × ℤ × ℤ × ℤ} (he : e ∈ rowData) :
    kappa e.1 * dot2 (sub2 (tP y) (tP x)) (sub2 (tP x) (tP e.1)) = (eCoef x y e : ℚ) / scaleS := by
  obtain ⟨_, _, h1, h2, h3⟩ := rowData_spec he
  have hk : (kappaDen : ℚ) ≠ 0 := by have := kappaDen_pos; positivity
  rw [h3, tP_eq, tP_eq, tP_eq]
  unfold eCoef scaleS dot2 sub2
  rw [h1, h2]
  unfold tX tY
  push_cast
  field_simp
  try ring

theorem edgeScore_eq (par : ℕ → ℕ) (x : ℕ) : edgeScore par x =
    (rowData.map fun e => if ancB par x e.1 = true then
      kappa e.1 * dot2 (sub2 (tP (par x)) (tP x)) (sub2 (tP x) (tP e.1)) else 0).sum := by
  unfold edgeScore
  exact sum_interior (ancB par x) _

theorem edge_bound {par : ℕ → ℕ} (hpar : IsRimForest par) {x y : ℕ} {ins outs : List ℕ}
    (hy : par x = y) (hin : ∀ z ∈ ins, z ≠ x ∧ Anc par x z)
    (hout : ∀ z ∈ outs, ¬ (z ≠ x ∧ Anc par x z)) :
    edgeScore par x ≤ (edgeWorst x y ins outs : ℚ) / scaleS := by
  rw [edgeScore_eq, hy, edgeWorst, ← sum_map_div]
  apply List.sum_le_sum
  intro e he
  have hS := scaleS_pos
  have h71 := (rowData_spec he).2.1
  rw [edge_term x y he]
  unfold eBound
  by_cases h0 : e.1 = x
  · rw [ite_eq_left h0]
    have : (eCoef x y e : ℚ) = 0 := by
      unfold eCoef; rw [(rowData_spec he).2.2.1, (rowData_spec he).2.2.2.1, h0]; unfold tX tY; simp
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

/-! ## Hub inequalities -/

/-- The children of the hub counted in case `s` (exactly as in `hubD`). -/
@[expose] def children (par : ℕ → ℕ) (s : ℕ) : List ℕ :=
  if s = 1 then hubArc.filter fun v => par v == hub && decide (3 ≤ v)
  else hubSpokes.filter fun v => !(hubArc.contains v) && par v == hub && decide (3 ≤ v)

/-- `z` descends from the hub through a child counted in case `s`. -/
@[expose] def avia (par : ℕ → ℕ) (s z : ℕ) : Bool := (children par s).any fun c => ancB par c z

theorem children_spec {par : ℕ → ℕ} {s c : ℕ} (h : c ∈ children par s) :
    par c = hub ∧ tInterior c := by
  unfold children at h
  have hl : ∀ v ∈ hubSpokes, v < 71 := by decide
  have hl' : ∀ v ∈ hubArc, v < 71 := by decide
  split_ifs at h
  · rw [List.mem_filter] at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨h.2.1, h.2.2, hl' c h.1⟩
  · rw [List.mem_filter] at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨h.2.1.2, h.2.2, hl c h.1⟩

theorem children_nodup (par : ℕ → ℕ) (s : ℕ) : (children par s).Nodup := by
  unfold children
  have h1 : hubArc.Nodup := by decide
  have h2 : hubSpokes.Nodup := by decide
  split_ifs
  · exact h1.filter _
  · exact h2.filter _

@[expose] def hubU : ℚ × ℚ := smul2 (-1) (sub2 (tP 14) (tP hub))
@[expose] def hubV : ℚ × ℚ := sub2 (tP 4) (tP hub)

/-- The two cone functionals. -/
@[expose] def Phi (t : ℕ) (D : ℚ × ℚ) : ℚ := if t = 0 then det2 hubU D else det2 D hubV

theorem Phi_add (t : ℕ) (D E : ℚ × ℚ) : Phi t (add2 D E) = Phi t D + Phi t E := by
  unfold Phi det2 add2; split_ifs <;> ring

theorem Phi_zero (t : ℕ) : Phi t (0, 0) = 0 := by unfold Phi det2; split_ifs <;> simp

theorem Phi_smul (t : ℕ) (c : ℚ) (D : ℚ × ℚ) : Phi t (smul2 c D) = c * Phi t D := by
  unfold Phi det2 smul2; split_ifs <;> ring

theorem Phi_foldr (t : ℕ) (L : List (ℚ × ℚ)) : Phi t (L.foldr add2 (0, 0)) = (L.map (Phi t)).sum := by
  induction L with
  | nil => exact Phi_zero t
  | cons D L ih => rw [List.foldr_cons, Phi_add, ih]; rfl

theorem J2_add (D E : ℚ × ℚ) : J2 (add2 D E) = add2 (J2 D) (J2 E) := by
  unfold J2 add2; ext <;> simp; ring

theorem J2_foldr (L : List (ℚ × ℚ)) : J2 (L.foldr add2 (0, 0)) = (L.map J2).foldr add2 (0, 0) := by
  induction L with
  | nil => unfold J2; simp
  | cons D L ih => rw [List.foldr_cons, J2_add, ih]; rfl

/-- The moment term of row `z`. -/
@[expose] def mom (z : ℕ) : ℚ × ℚ := smul2 (kappa z) (sub2 (tP z) (tP hub))

theorem Phi_moment (par : ℕ → ℕ) (t v : ℕ) : Phi t (subtreeMoment par v) =
    (rowData.map fun e => if ancB par v e.1 = true then Phi t (J2 (mom e.1)) else 0).sum := by
  unfold subtreeMoment
  rw [J2_foldr, Phi_foldr, List.map_map, List.map_map]
  exact sum_interior (ancB par v) _

theorem Phi_children (hpar : IsRimForest par) (t s : ℕ) :
    Phi t (((children par s).map (subtreeMoment par)).foldr add2 (0, 0)) =
      (rowData.map fun e => if avia par s e.1 = true then Phi t (J2 (mom e.1)) else 0).sum := by
  rw [Phi_foldr, List.map_map]
  have : (children par s).map (Phi t ∘ subtreeMoment par) = (children par s).map fun c =>
      (rowData.map fun e => if ancB par c e.1 = true then Phi t (J2 (mom e.1)) else 0).sum := by
    apply List.map_congr_left; intro c _; exact Phi_moment par t c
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

/-- `hubD` through the cone functionals. -/
theorem Phi_hubD (hpar : IsRimForest par) (t s : ℕ)
    (hs : (s = 1 ∧ par hub ∉ hubArc) ∨ (s = 2 ∧ par hub ∈ hubArc)) :
    Phi t (hubD par) = (if s = 1 then 1 else -1) *
      (rowData.map fun e => if avia par s e.1 = true then Phi t (J2 (mom e.1)) else 0).sum := by
  rw [← Phi_children hpar]
  unfold hubD
  rcases hs with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [ite_eq_right h, ite_eq_left rfl, one_mul]; unfold children; rw [ite_eq_left rfl]
  · rw [ite_eq_left h, Phi_smul, ite_eq_right (by decide)]; unfold children; rw [ite_eq_right (by decide)]

/-- `Φ_t (J (κ_z (P_z − P_r)))` in table units. -/
@[expose] def hCoef (t : ℕ) (e : ℕ × ℤ × ℤ × ℤ) : ℤ :=
  if t = 0 then e.2.2.2 * ((-(tX 14 - tX 3)) * (e.2.1 - tX 3) - (-(tY 14 - tY 3)) * (-(e.2.2.1 - tY 3)))
  else e.2.2.2 * ((-(e.2.2.1 - tY 3)) * (tY 4 - tY 3) - (e.2.1 - tX 3) * (tX 4 - tX 3))

theorem hub_term (t : ℕ) {e : ℕ × ℤ × ℤ × ℤ} (he : e ∈ rowData) :
    Phi t (J2 (mom e.1)) = (hCoef t e : ℚ) / scaleS := by
  obtain ⟨_, _, h1, h2, h3⟩ := rowData_spec he
  have hk : (kappaDen : ℚ) ≠ 0 := by have := kappaDen_pos; positivity
  unfold Phi hCoef mom hubU hubV
  rw [h3, tP_eq, tP_eq, tP_eq, hub, tP_eq]
  unfold scaleS det2 sub2 smul2 J2
  rw [h1, h2]
  unfold tX tY
  split_ifs
  · push_cast; field_simp; try ring
  · push_cast; field_simp; try ring

/-- Worst case contribution of row `e` to the cone functional `t` in case `s`. -/
@[expose] def hBound (t s : ℕ) (ins outs : List ℕ) (e : ℕ × ℤ × ℤ × ℤ) : ℤ :=
  if ins.contains e.1 = true then (if s = 1 then hCoef t e else -hCoef t e)
  else if outs.contains e.1 = true then 0 else min (if s = 1 then hCoef t e else -hCoef t e) 0

@[expose] def hubWorst (t s : ℕ) (ins outs : List ℕ) : ℤ := (rowData.map (hBound t s ins outs)).sum

theorem hub_lower (hpar : IsRimForest par) (t s : ℕ) {ins outs : List ℕ}
    (hs : (s = 1 ∧ par hub ∉ hubArc) ∨ (s = 2 ∧ par hub ∈ hubArc))
    (hin : ∀ z ∈ ins, avia par s z = true) (hout : ∀ z ∈ outs, avia par s z = false) :
    (hubWorst t s ins outs : ℚ) / scaleS ≤ Phi t (hubD par) := by
  rw [Phi_hubD hpar t s hs, hubWorst, ← sum_map_div]
  have hS := scaleS_pos
  have key : ∀ e ∈ rowData, (hBound t s ins outs e : ℚ) / scaleS ≤ (if s = 1 then 1 else -1) *
      (if avia par s e.1 = true then Phi t (J2 (mom e.1)) else 0) := by
    intro e he
    rw [hub_term t he]
    unfold hBound
    have hc : ((if s = 1 then hCoef t e else -hCoef t e : ℤ) : ℚ) / scaleS =
        (if s = 1 then 1 else -1) * ((hCoef t e : ℚ) / scaleS) := by
      split_ifs <;> push_cast <;> ring
    by_cases hi : ins.contains e.1 = true
    · rw [ite_eq_left hi, ite_eq_left (hin e.1 (by simpa using hi)), hc]
    rw [ite_eq_right hi]
    by_cases ho : outs.contains e.1 = true
    · have hav : avia par s e.1 = false := hout e.1 (by simpa using ho)
      rw [ite_eq_left ho]; simp [hav]
    rw [ite_eq_right ho]
    push_cast
    rw [← min_div_div_right hS.le, zero_div]
    split_ifs <;> simp_all
  calc ((rowData.map fun e => (hBound t s ins outs e : ℚ) / scaleS)).sum
      ≤ (rowData.map fun e => (if s = 1 then 1 else -1) *
          (if avia par s e.1 = true then Phi t (J2 (mom e.1)) else 0)).sum := List.sum_le_sum key
    _ = _ := by rw [List.sum_map_mul_left]

end FlatDurer.Cert
