module

public import FlatDurer.Certificate.RobustIneq
public import FlatDurer.Certificate.Main

public section

/-!
# The robust template lemma

The input clauses of the certificate are also true for a rim forest without *robust* witness:
the structural clauses as in `Encoding.lean`, the edge and hub clauses by the robust worst case
bounds (`validR`, checked in the kernel for the inequality tags; the structural tags are checked in
`Inputs*.lean`).  The LRAT replay is the same as for the exact certificate.
-/

namespace FlatDurer.Cert

open FlatDurer AllAxes

/-- Side conditions of a tag for the robust witnesses. -/
@[expose] def validR : Tag → Bool
  | .edge x y ins outs =>
    isInt x && decide (y < 71) && allLt ins && allLt outs && decide (edgeWorstR x y ins outs < 0)
  | .hubW s ins outs => isS s && allLt ins && allLt outs &&
    decide (0 < hubWorstR 0 s ins outs) && decide (0 < hubWorstR 1 s ins outs)
  | t => valid t

/-- The robust test of the inequality tags (structural tags pass). -/
@[expose] def ineqOK : Tag → Bool
  | .edge x y ins outs => validR (.edge x y ins outs)
  | .hubW s ins outs => validR (.hubW s ins outs)
  | _ => true

theorem validR_of {t : Tag} (h1 : valid t = true) (h2 : ineqOK t = true) : validR t = true := by
  cases t <;> first | exact h2 | exact h1

theorem gen_trueR {par : ℕ → ℕ} (hpar : IsRimForest par)
    (hE : ∀ x, tInterior x → 0 ≤ edgeScoreR δR par x) (hH : ¬ hubWitnessR δR par) :
    ∀ t, validR t = true → ClauseTrue (nu par) (gen t) := by
  intro t ht
  cases t with
  | alo z ws =>
    simp only [validR, valid, isInt, allLt, Bool.and_eq_true, decide_eq_true_eq] at ht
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
    simp only [validR, valid, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at ht
    obtain ⟨⟨⟨hz, ha⟩, hb⟩, hab⟩ := ht
    simp only [gen, clauseTrue_cons, litTrue_ln, nu_P hz ha, nu_P hz hb]
    by_cases h : par z = a
    · right; left; rw [h]; simpa using hab
    · left; simpa using h
  | acyc z w =>
    simp only [validR, valid, isInt, Bool.and_eq_true, decide_eq_true_eq] at ht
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
    simp only [validR, valid, isInt, Bool.and_eq_true, decide_eq_true_eq] at ht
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
    simp only [validR, valid, isInt, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      beq_eq_false_iff_ne] at ht
    obtain ⟨⟨⟨hz3, hz71⟩, hx⟩, hzx⟩ := ht
    simp only [gen, clauseTrue_cons, litTrue_ln, litTrue_lp, nu_P hz71 hx]
    by_cases h : par z = x
    · right; left
      rw [nu_D_iff hpar hz71 hx, anc_par_iff hz3, h]
      exact ⟨hzx, Or.inr (anc_self _ _)⟩
    · left; simpa using h
  | ancI z w x pol =>
    simp only [validR, valid, isInt, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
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
    simp only [validR, valid, decide_eq_true_eq] at ht
    simp only [gen, clauseTrue_cons, litTrue_ln, nu_P (by decide : 3 < 71) ht]
    by_cases h : par 3 = w
    · right; left
      have h' : par hub = w := h
      split_ifs with hc
      · rw [litTrue_lp, nu_PS, h', hc]
      · rw [litTrue_ln, nu_PS, h']; simpa using hc
    · left; simpa using h
  | arcR s z w =>
    simp only [validR, valid, isS, isInt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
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
    simp only [validR, valid, isS, isInt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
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
    simp only [validR, valid, isS, isInt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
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
    simp only [validR, isInt, allLt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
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
    have hb := edge_boundR hpar hpy hin hout
    have hneg : (edgeWorstR x y ins outs : ℚ) / scaleR < 0 :=
      div_neg_of_neg_of_pos (by exact_mod_cast hw) scaleR_pos
    have := hE x ⟨hx3, hx71⟩
    linarith
  | hubW s ins outs =>
    simp only [validR, isS, allLt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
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
    exact hH (hub_boundR hpar hcase hin hout hw0 hw1)

/-- The tags of a checked input block, clause by clause. -/
theorem checkInputs_tags (G : ℕ → ℕ) :
    ∀ (ts : List Tag) (i : ℕ), checkInputs G i ts = true →
      ∀ j, i ≤ j → j < i + ts.length → ∃ t ∈ ts, valid t = true ∧ clauseOf G j = gen t := by
  intro ts
  induction ts with
  | nil => intro i _ j h1 h2; simp at h2; omega
  | cons t ts ih =>
    intro i hc j h1 h2
    change (valid t && decide (clauseOf G i = gen t) && checkInputs G (Nat.add i 1) ts) = true at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hv, he⟩, hr⟩ := hc
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact ⟨t, List.mem_cons_self .., hv, he⟩
    · obtain ⟨t', ht', h⟩ := ih (i + 1) hr j h1 (by simp at h2; omega)
      exact ⟨t', List.mem_cons_of_mem _ ht', h⟩

/-- A checked input block whose inequality tags pass the robust test. -/
theorem robust_block (G : ℕ → ℕ) {par : ℕ → ℕ} (hpar : IsRimForest par)
    (hE : ∀ x, tInterior x → 0 ≤ edgeScoreR δR par x) (hH : ¬ hubWitnessR δR par)
    (ts : List Tag) (i : ℕ) (h1 : checkInputs G i ts = true) (h2 : ts.all ineqOK = true) :
    ∀ j, i ≤ j → j < i + ts.length → ClauseTrue (nu par) (clauseOf G j) := by
  intro j hj1 hj2
  obtain ⟨t, ht, hv, he⟩ := checkInputs_tags G ts i h1 j hj1 hj2
  rw [he]
  exact gen_trueR hpar hE hH t (validR_of hv (List.all_eq_true.1 h2 t ht))

end FlatDurer.Cert
