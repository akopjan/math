module

public import FlatDurer.Certificate.Witness
public import FlatDurer.Certificate.Lrat

public section

/-!
# The Boolean encoding of rim forests and the input clauses

Variables (`nu par` is the valuation defined by a forest `par`):
* `vP z w` — the parent of `z` is `w`;
* `vD z x` — `x` is a proper ancestor of `z`;
* `vPS` — the parent of the hub lies in `hubArc`;
* `vA s z` — `z` descends from the hub through a child counted in case `s` (`avia`).

Every input clause of the certificate carries a tag (`Tag`); `gen t` is the clause of the tag and
`valid t` a Boolean side condition.  `gen_true`: for a rim forest without edge or hub witness, every
valid tag gives a clause true under `nu par`.
-/

namespace FlatDurer.Cert

open FlatDurer

@[expose] def vP (z w : ℕ) : ℕ := 71 * z + w
@[expose] def vD (z x : ℕ) : ℕ := 5041 + 71 * z + x
@[expose] def vPS : ℕ := 10082
@[expose] def vA (s z : ℕ) : ℕ := (if s = 1 then 10083 else 10154) + z
/-- Positive and negative literal of a variable. -/
@[expose] def lp (v : ℕ) : ℕ := 2 * v
@[expose] def ln (v : ℕ) : ℕ := 2 * v + 1

theorem litTrue_lp (ν : ℕ → Bool) (v : ℕ) : LitTrue ν (lp v) ↔ ν v = true := by
  unfold LitTrue lp
  have h1 : 2 * v / 2 = v := by omega
  have h2 : 2 * v % 2 = 0 := by omega
  simp [h1, h2]

theorem litTrue_ln (ν : ℕ → Bool) (v : ℕ) : LitTrue ν (ln v) ↔ ν v = false := by
  unfold LitTrue ln
  have h1 : (2 * v + 1) / 2 = v := by omega
  have h2 : (2 * v + 1) % 2 = 1 := by omega
  simp [h1, h2]

/-- The valuation of a forest. -/
@[expose] def nu (par : ℕ → ℕ) (v : ℕ) : Bool :=
  if v < 5041 then par (v / 71) == v % 71
  else if v < 10082 then
    !((v - 5041) / 71 == (v - 5041) % 71) && ancB par ((v - 5041) % 71) ((v - 5041) / 71)
  else if v = 10082 then hubArc.contains (par hub)
  else if v < 10154 then avia par 1 (v - 10083)
  else avia par 2 (v - 10154)

section nu

variable {par : ℕ → ℕ}

theorem nu_P {z w : ℕ} (hz : z < 71) (hw : w < 71) : nu par (vP z w) = (par z == w) := by
  unfold nu vP
  have h1 : 71 * z + w < 5041 := by omega
  have h2 : (71 * z + w) / 71 = z := by omega
  have h3 : (71 * z + w) % 71 = w := by omega
  rw [ite_eq_left h1, h2, h3]

theorem nu_D {z x : ℕ} (hz : z < 71) (hx : x < 71) :
    nu par (vD z x) = (!(z == x) && ancB par x z) := by
  unfold nu vD
  have h1 : ¬ (5041 + 71 * z + x < 5041) := by omega
  have h2 : 5041 + 71 * z + x < 10082 := by omega
  have h3 : (5041 + 71 * z + x - 5041) / 71 = z := by omega
  have h4 : (5041 + 71 * z + x - 5041) % 71 = x := by omega
  rw [ite_eq_right h1, ite_eq_left h2, h3, h4]

theorem nu_PS : nu par vPS = hubArc.contains (par hub) := by
  unfold nu vPS
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

theorem nu_A {s z : ℕ} (hs : s = 1 ∨ s = 2) (hz : z < 71) : nu par (vA s z) = avia par s z := by
  rcases hs with rfl | rfl
  · have e : vA 1 z = 10083 + z := by unfold vA; simp
    rw [e]; unfold nu
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), show 10083 + z - 10083 = z by omega]
  · have e : vA 2 z = 10154 + z := by unfold vA; simp
    rw [e]; unfold nu
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), show 10154 + z - 10154 = z by omega]

theorem nu_D_iff (hpar : IsRimForest par) {z x : ℕ} (hz : z < 71) (hx : x < 71) :
    nu par (vD z x) = true ↔ z ≠ x ∧ Anc par x z := by
  rw [nu_D hz hx, Bool.and_eq_true, ancB_iff hpar hz]
  simp

end nu

/-! ## Tags -/

/-- Justification of an input clause. -/
inductive Tag where
  /-- some parent -/
  | alo (z : ℕ) (ws : List ℕ)
  /-- at most one parent -/
  | amo (z a b : ℕ)
  /-- the parent is not a descendant -/
  | acyc (z w : ℕ)
  /-- parent on the rim: no proper ancestor `x` -/
  | ancR (z w x : ℕ)
  /-- the parent is a proper ancestor -/
  | ancS (z x : ℕ)
  /-- interior parent `w`: proper ancestors of `z` are those of `w` and `w` -/
  | ancI (z w x : ℕ) (pol : Bool)
  /-- the variable `vPS` -/
  | hubP (w : ℕ)
  /-- descent through the hub, parent on the rim -/
  | arcR (s z w : ℕ)
  /-- descent through the hub, parent the hub -/
  | arcH (s z : ℕ)
  /-- descent through the hub, interior parent -/
  | arcI (s z w : ℕ) (pol : Bool)
  /-- edge inequality -/
  | edge (x y : ℕ) (ins outs : List ℕ)
  /-- hub inequality -/
  | hubW (s : ℕ) (ins outs : List ℕ)

/-- Spoke `v` lies in the arc of case `s`. -/
@[expose] def inArc (s v : ℕ) : Bool :=
  if s = 1 then hubArc.contains v else hubSpokes.contains v && !(hubArc.contains v)

/-- The clause of a tag. -/
@[expose] def gen : Tag → List ℕ
  | .alo z ws => ws.map fun w => lp (vP z w)
  | .amo z a b => [ln (vP z a), ln (vP z b)]
  | .acyc z w => [ln (vP z w), ln (vD w z)]
  | .ancR z w x => [ln (vP z w), ln (vD z x)]
  | .ancS z x => [ln (vP z x), lp (vD z x)]
  | .ancI z w x pol =>
    if pol then [ln (vP z w), ln (vD z x), lp (vD w x)] else [ln (vP z w), lp (vD z x), ln (vD w x)]
  | .hubP w => [ln (vP 3 w), if hubArc.contains w then lp vPS else ln vPS]
  | .arcR s z w => [ln (vP z w), ln (vA s z)]
  | .arcH s z => [ln (vP z 3), if inArc s z then lp (vA s z) else ln (vA s z)]
  | .arcI s z w pol =>
    if pol then [ln (vP z w), ln (vA s z), lp (vA s w)] else [ln (vP z w), lp (vA s z), ln (vA s w)]
  | .edge x y ins outs =>
    ln (vP x y) :: ((ins.map fun z => ln (vD z x)) ++ outs.map fun z => lp (vD z x))
  | .hubW s ins outs =>
    (if s = 1 then lp vPS else ln vPS) :: ((ins.map fun z => ln (vA s z)) ++ outs.map fun z => lp (vA s z))

@[expose] def isInt (v : ℕ) : Bool := decide (3 ≤ v) && decide (v < 71)
@[expose] def isS (s : ℕ) : Bool := s == 1 || s == 2
@[expose] def allLt (l : List ℕ) : Bool := l.all fun z => decide (z < 71)

/-- Every corner of a face at `z`, other than `z`, is in `ws`. -/
@[expose] def nbrsIn (z : ℕ) (ws : List ℕ) : Bool :=
  templateFaces.all fun f => !(tmemB z f) ||
    ((f.1 == z || ws.contains f.1) && (f.2.1 == z || ws.contains f.2.1) &&
      (f.2.2 == z || ws.contains f.2.2))

/-- Side conditions of a tag. -/
@[expose] def valid : Tag → Bool
  | .alo z ws => isInt z && allLt ws && nbrsIn z ws
  | .amo z a b => decide (z < 71) && decide (a < 71) && decide (b < 71) && !(a == b)
  | .acyc z w => isInt z && decide (w < 71)
  | .ancR z w x => isInt z && decide (w < 3) && isInt x
  | .ancS z x => isInt z && decide (x < 71) && !(z == x)
  | .ancI z w x _ => isInt z && isInt w && isInt x && !(z == x) && !(w == x)
  | .hubP w => decide (w < 71)
  | .arcR s z w => isS s && isInt z && decide (w < 3)
  | .arcH s z => isS s && isInt z
  | .arcI s z w _ => isS s && isInt z && isInt w && !(w == 3)
  | .edge x y ins outs =>
    isInt x && decide (y < 71) && allLt ins && allLt outs && decide (edgeWorst x y ins outs < 0)
  | .hubW s ins outs => isS s && allLt ins && allLt outs &&
    decide (0 < hubWorst 0 s ins outs) && decide (0 < hubWorst 1 s ins outs)

/-! ## Soundness of the tags -/

theorem clauseTrue_cons {ν : ℕ → Bool} {l : ℕ} {c : List ℕ} :
    ClauseTrue ν (l :: c) ↔ LitTrue ν l ∨ ClauseTrue ν c := by
  unfold ClauseTrue; simp

theorem clauseTrue_append {ν : ℕ → Bool} {c d : List ℕ} :
    ClauseTrue ν (c ++ d) ↔ ClauseTrue ν c ∨ ClauseTrue ν d := by
  unfold ClauseTrue; simp only [List.mem_append]
  constructor
  · rintro ⟨l, hl | hl, h⟩
    · exact Or.inl ⟨l, hl, h⟩
    · exact Or.inr ⟨l, hl, h⟩
  · rintro (⟨l, hl, h⟩ | ⟨l, hl, h⟩)
    · exact ⟨l, Or.inl hl, h⟩
    · exact ⟨l, Or.inr hl, h⟩

theorem clauseTrue_map {ν : ℕ → Bool} {f : ℕ → ℕ} {L : List ℕ} :
    ClauseTrue ν (L.map f) ↔ ∃ a ∈ L, LitTrue ν (f a) := by
  unfold ClauseTrue; simp

theorem clauseTrue_nil {ν : ℕ → Bool} : ¬ ClauseTrue ν [] := by
  unfold ClauseTrue; simp

theorem tEdgeB_mem {u v : ℕ} (h : tEdgeB u v = true) :
    ∃ f ∈ templateFaces, tmem u f ∧ tmem v f := by
  unfold tEdgeB at h
  obtain ⟨f, hf, h⟩ := List.any_eq_true.1 h
  refine ⟨f, hf, ?_⟩
  unfold tmem
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  omega

theorem par_ne {par : ℕ → ℕ} (hpar : IsRimForest par) {z : ℕ} (hz : tInterior z) : par z ≠ z := by
  intro h
  obtain ⟨ht, hht⟩ := hpar.2
  have := hht z hz
  rw [h] at this
  omega

theorem avia_par {par : ℕ → ℕ} (hpar : IsRimForest par) {s z : ℕ} (hz : tInterior z)
    (hw : par z ≠ hub) (hz71 : par z < 71) : avia par s z = avia par s (par z) := by
  unfold avia
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true]
  apply exists_congr
  intro c
  apply and_congr_right
  intro hc
  rw [ancB_iff hpar hz.2, ancB_iff hpar hz71, anc_par_iff hz.1]
  obtain ⟨hpc, _⟩ := children_spec hc
  constructor
  · rintro (rfl | h)
    · exact absurd hpc hw
    · exact h
  · exact Or.inr

theorem gen_true {par : ℕ → ℕ} (hpar : IsRimForest par)
    (hE : ∀ x, tInterior x → 0 ≤ edgeScore par x) (hH : ¬ hubWitness par) :
    ∀ t, valid t = true → ClauseTrue (nu par) (gen t) := by
  intro t ht
  cases t with
  | alo z ws =>
    simp only [valid, isInt, allLt, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨hz3, hz71⟩, hws⟩, hn⟩ := ht
    have hzI : tInterior z := ⟨hz3, hz71⟩
    obtain ⟨he, hlt⟩ := hpar.1 z hzI
    obtain ⟨f, hf, hzf, hwf⟩ := tEdgeB_mem he
    have hne := par_ne hpar hzI
    have hmem : par z ∈ ws := by
      have := List.all_eq_true.1 hn f hf
      have hzf' : tmemB z f = true := (tmemB_iff z f).2 hzf
      rw [hzf'] at this
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        List.contains_iff_mem] at this
      unfold tmem at hwf
      rcases hwf with h | h | h
      · rw [h] at hne ⊢; exact this.1.1.resolve_left hne
      · rw [h] at hne ⊢; exact this.1.2.resolve_left hne
      · rw [h] at hne ⊢; exact this.2.resolve_left hne
    simp only [gen]
    rw [clauseTrue_map]
    exact ⟨par z, hmem, (litTrue_lp _ _).2 (by rw [nu_P hz71 hlt]; simp)⟩
  | amo z a b =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at ht
    obtain ⟨⟨⟨hz, ha⟩, hb⟩, hab⟩ := ht
    simp only [gen, clauseTrue_cons, litTrue_ln, nu_P hz ha, nu_P hz hb]
    by_cases h : par z = a
    · right; left; rw [h]; simpa using hab
    · left; simpa using h
  | acyc z w =>
    simp only [valid, isInt, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨hz3, hz71⟩, hw⟩ := ht
    simp only [gen, clauseTrue_cons, litTrue_ln, nu_P hz71 hw]
    by_cases h : par z = w
    · right; left
      rw [Bool.eq_false_iff]
      intro hd
      rw [nu_D_iff hpar hw hz71] at hd
      rw [← h] at hd
      exact not_anc_par hpar ⟨hz3, hz71⟩ hd.2
    · left; simpa using h
  | ancR z w x =>
    simp only [valid, isInt, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨hz3, hz71⟩, hw⟩, hx3, hx71⟩ := ht
    simp only [gen, clauseTrue_cons, litTrue_ln, nu_P hz71 (by omega : w < 71)]
    by_cases h : par z = w
    · right; left
      rw [Bool.eq_false_iff]
      intro hd
      rw [nu_D_iff hpar hz71 hx71, anc_par_iff hz3, h, anc_rim_iff hw] at hd
      omega
    · left; simpa using h
  | ancS z x =>
    simp only [valid, isInt, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      beq_eq_false_iff_ne] at ht
    obtain ⟨⟨⟨hz3, hz71⟩, hx⟩, hzx⟩ := ht
    simp only [gen, clauseTrue_cons, litTrue_ln, litTrue_lp, nu_P hz71 hx]
    by_cases h : par z = x
    · right; left
      rw [nu_D_iff hpar hz71 hx, anc_par_iff hz3, h]
      exact ⟨hzx, Or.inr (anc_self _ _)⟩
    · left; simpa using h
  | ancI z w x pol =>
    simp only [valid, isInt, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      beq_eq_false_iff_ne] at ht
    obtain ⟨⟨⟨⟨⟨hz3, hz71⟩, hw3, hw71⟩, hx3, hx71⟩, hzx⟩, hwx⟩ := ht
    have key : par z = w → (nu par (vD z x) = nu par (vD w x)) := by
      intro h
      apply Bool.eq_iff_iff.2
      rw [nu_D_iff hpar hz71 hx71, nu_D_iff hpar hw71 hx71, anc_par_iff hz3, h]
      constructor
      · rintro ⟨_, h1 | h1⟩
        · exact absurd h1.symm hzx
        · exact ⟨hwx, h1⟩
      · rintro ⟨_, h1⟩; exact ⟨hzx, Or.inr h1⟩
    by_cases h : par z = w
    · have k := key h
      cases pol
      · simp only [gen, Bool.false_eq_true, ite_false, clauseTrue_cons, litTrue_ln, litTrue_lp, k]
        right
        cases nu par (vD w x) <;> simp
      · simp only [gen, ite_true, clauseTrue_cons, litTrue_ln, litTrue_lp, k]
        right
        cases nu par (vD w x) <;> simp
    · cases pol <;>
      · simp only [gen, Bool.false_eq_true, ite_false, ite_true, clauseTrue_cons, litTrue_ln,
          nu_P hz71 hw71]
        left; simpa using h
  | hubP w =>
    simp only [valid, decide_eq_true_eq] at ht
    simp only [gen, clauseTrue_cons, litTrue_ln, nu_P (by decide : 3 < 71) ht]
    by_cases h : par 3 = w
    · right; left
      have h' : par hub = w := h
      split_ifs with hc
      · rw [litTrue_lp, nu_PS, h', hc]
      · rw [litTrue_ln, nu_PS, h']; simpa using hc
    · left; simpa using h
  | arcR s z w =>
    simp only [valid, isS, isInt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at ht
    obtain ⟨⟨hs, hz3, hz71⟩, hw⟩ := ht
    simp only [gen, clauseTrue_cons, litTrue_ln, nu_P hz71 (by omega : w < 71)]
    by_cases h : par z = w
    · right; left
      rw [nu_A hs hz71, Bool.eq_false_iff]
      intro ha
      unfold avia at ha
      obtain ⟨c, hc, hac⟩ := List.any_eq_true.1 ha
      obtain ⟨hpc, hcI⟩ := children_spec hc
      rw [ancB_iff hpar hz71, anc_par_iff hz3, h, anc_rim_iff hw] at hac
      rcases hac with rfl | rfl
      · rw [hpc] at h; unfold hub at h; omega
      · exact absurd hcI.1 (by omega)
    · left; simpa using h
  | arcH s z =>
    simp only [valid, isS, isInt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at ht
    obtain ⟨hs, hz3, hz71⟩ := ht
    simp only [gen, clauseTrue_cons, litTrue_ln, nu_P hz71 (by decide : 3 < 71)]
    by_cases h : par z = 3
    · right; left
      have key : avia par s z = inArc s z := by
        apply Bool.eq_iff_iff.2
        unfold avia
        rw [List.any_eq_true]
        constructor
        · rintro ⟨c, hc, hac⟩
          obtain ⟨hpc, hcI⟩ := children_spec hc
          rw [ancB_iff hpar hz71, anc_par_iff hz3, h] at hac
          rcases hac with rfl | hac
          · unfold children at hc; unfold inArc
            rcases hs with rfl | rfl
            · simp only [ite_true, List.mem_filter] at hc; simpa using hc.1
            · simp only [ite_eq_right (by decide : ¬ (2 = 1)), List.mem_filter, Bool.and_eq_true,
                Bool.not_eq_true'] at hc
              simp only [ite_eq_right (by decide : ¬ (2 = 1)), Bool.and_eq_true, Bool.not_eq_true']
              exact ⟨List.contains_iff_mem.2 hc.1, hc.2.1.1⟩
          · have h3 : (3 : ℕ) = par c := by rw [hpc]; rfl
            rw [h3] at hac
            exact absurd hac (not_anc_par hpar hcI)
        · intro hin
          refine ⟨z, ?_, (ancB_iff hpar hz71).2 (anc_self _ _)⟩
          unfold children; unfold inArc at hin
          rcases hs with rfl | rfl
          · simp only [ite_true, List.mem_filter, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
            exact ⟨List.contains_iff_mem.1 hin, h, hz3⟩
          · simp only [ite_eq_right (by decide : ¬ (2 = 1)), Bool.and_eq_true, Bool.not_eq_true'] at hin
            simp only [ite_eq_right (by decide : ¬ (2 = 1)), List.mem_filter, Bool.and_eq_true,
              Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq]
            exact ⟨List.contains_iff_mem.1 hin.1, ⟨hin.2, h⟩, hz3⟩
      split_ifs with hc
      · rw [litTrue_lp, nu_A hs hz71, key, hc]
      · rw [litTrue_ln, nu_A hs hz71, key]; simpa using hc
    · left; simpa using h
  | arcI s z w pol =>
    simp only [valid, isS, isInt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at ht
    obtain ⟨⟨⟨hs, hz3, hz71⟩, hw3, hw71⟩, hw⟩ := ht
    by_cases h : par z = w
    · have k : nu par (vA s z) = nu par (vA s w) := by
        rw [nu_A hs hz71, nu_A hs hw71, ← h]
        exact avia_par hpar ⟨hz3, hz71⟩ (by rw [h]; exact hw) (by rw [h]; exact hw71)
      cases pol
      · simp only [gen, Bool.false_eq_true, ite_false, clauseTrue_cons, litTrue_ln, litTrue_lp, k]
        right
        cases nu par (vA s w) <;> simp
      · simp only [gen, ite_true, clauseTrue_cons, litTrue_ln, litTrue_lp, k]
        right
        cases nu par (vA s w) <;> simp
    · cases pol <;>
      · simp only [gen, Bool.false_eq_true, ite_false, ite_true, clauseTrue_cons, litTrue_ln,
          nu_P hz71 hw71]
        left; simpa using h
  | edge x y ins outs =>
    simp only [valid, isInt, allLt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
    obtain ⟨⟨⟨⟨⟨hx3, hx71⟩, hy⟩, hins⟩, houts⟩, hw⟩ := ht
    refine Classical.byContradiction fun hc => ?_
    simp only [gen, clauseTrue_cons, clauseTrue_append, clauseTrue_map, litTrue_ln, litTrue_lp,
      not_or, not_exists, not_and, Bool.not_eq_false] at hc
    obtain ⟨h1, h2, h3⟩ := hc
    rw [nu_P hx71 hy] at h1
    have hpy : par x = y := by simpa using h1
    have hin : ∀ z ∈ ins, z ≠ x ∧ Anc par x z := fun z hz =>
      (nu_D_iff hpar (hins z hz) hx71).1 (h2 z hz)
    have hout : ∀ z ∈ outs, ¬ (z ≠ x ∧ Anc par x z) := by
      intro z hz hh
      have := h3 z hz
      rw [← nu_D_iff hpar (houts z hz) hx71] at hh
      rw [hh] at this; exact this rfl
    have hb := edge_bound hpar hpy hin hout
    have hneg : (edgeWorst x y ins outs : ℚ) / scaleS < 0 :=
      div_neg_of_neg_of_pos (by exact_mod_cast hw) scaleS_pos
    have := hE x ⟨hx3, hx71⟩
    linarith
  | hubW s ins outs =>
    simp only [valid, isS, allLt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.all_eq_true] at ht
    obtain ⟨⟨⟨⟨hs, hins⟩, houts⟩, hw0⟩, hw1⟩ := ht
    refine Classical.byContradiction fun hc => ?_
    simp only [gen, clauseTrue_cons, clauseTrue_append, clauseTrue_map, litTrue_ln, litTrue_lp,
      not_or, not_exists, not_and, Bool.not_eq_false] at hc
    obtain ⟨h1, h2, h3⟩ := hc
    have hcase : (s = 1 ∧ par hub ∉ hubArc) ∨ (s = 2 ∧ par hub ∈ hubArc) := by
      rcases hs with rfl | rfl
      · left; refine ⟨rfl, ?_⟩
        rw [ite_eq_left rfl, litTrue_lp, nu_PS] at h1
        simpa using h1
      · right; refine ⟨rfl, ?_⟩
        rw [ite_eq_right (by decide), litTrue_ln, nu_PS] at h1
        simpa using h1
    have hin : ∀ z ∈ ins, avia par s z = true := fun z hz => by
      rw [← nu_A hs (hins z hz)]; exact h2 z hz
    have hout : ∀ z ∈ outs, avia par s z = false := fun z hz => by
      rw [← nu_A hs (houts z hz)]; simpa using h3 z hz
    exact hH (hub_bound hpar hcase hin hout hw0 hw1)

/-! ## Checking the input clauses of a database -/

/-- Clauses `i, i + 1, …` of `G` are the clauses of the valid tags `ts`. -/
@[expose] noncomputable def checkInputs (G : ℕ → ℕ) (i : ℕ) (ts : List Tag) : Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun t _ ih i => valid t && decide (clauseOf G i = gen t) && ih (Nat.add i 1)) ts i

theorem checkInputs_sound (G : ℕ → ℕ) {par : ℕ → ℕ} (hpar : IsRimForest par)
    (hE : ∀ x, tInterior x → 0 ≤ edgeScore par x) (hH : ¬ hubWitness par) :
    ∀ (ts : List Tag) (i : ℕ), checkInputs G i ts = true →
      ∀ j, i ≤ j → j < i + ts.length → ClauseTrue (nu par) (clauseOf G j) := by
  intro ts
  induction ts with
  | nil => intro i _ j h1 h2; simp at h2; omega
  | cons t ts ih =>
    intro i hc j h1 h2
    change (valid t && decide (clauseOf G i = gen t) && checkInputs G (Nat.add i 1) ts) = true at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hv, he⟩, hr⟩ := hc
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · rw [he]; exact gen_true hpar hE hH t hv
    · exact ih (i + 1) hr j h1 (by simp at h2; omega)

end FlatDurer.Cert
