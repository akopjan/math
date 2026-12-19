module

public import Mathlib

/-!
# Contracting the centres of intervals does not increase the length of their union

**Lemma.**  Let `(cᵢ - ρᵢ, cᵢ + ρᵢ)` be any family of open intervals and `0 < b ≤ 1`.  Then
`|⋃ (b cᵢ - ρᵢ, b cᵢ + ρᵢ)| ≤ |⋃ (cᵢ - ρᵢ, cᵢ + ρᵢ)|`.

This is the one-dimensional step of Lemma 3 ("shrink") of Akopyan–Karasev, arXiv:1608.06279
(the argument there is due to I. Bogdanov).  For finitely many intervals we merge overlapping
intervals one pair at a time, keeping track of the inequality
`q'ᵤ - p'ᵥ ≤ max (qᵤ - pᵥ) (qᵥ - pᵤ)` between an interval `(pᵤ, qᵤ)` of the first family and the
intervals `(p'ᵥ, q'ᵥ)` of the second one; the general case follows by compactness.
-/

@[expose] public section

open MeasureTheory Set

namespace Waists

/-- The merging argument for finitely many intervals. -/
theorem volume_biUnion_Ioo_le_of_merge : ∀ (N : ℕ) (s : Finset ℕ), s.card = N →
    ∀ (p q p' q' : ℕ → ℝ), (∀ u ∈ s, p u < q u) →
    (∀ u ∈ s, ∀ v ∈ s, q' u - p' v ≤ max (q u - p v) (q v - p u)) →
    volume (⋃ u ∈ s, Ioo (p' u) (q' u)) ≤ volume (⋃ u ∈ s, Ioo (p u) (q u)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro s hs p q p' q' hpq hstar
  by_cases hov : ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ p u < q v ∧ p v < q u
  · obtain ⟨u, hu, v, hv, huv, h1, h2⟩ := hov
    -- merge `u` and `v` into a fresh index `w`
    set w := s.sup id + 1
    have hw : w ∉ s := fun h => by
      have := Finset.le_sup (f := id) h; simp only [id] at this; omega
    set s' := insert w ((s.erase u).erase v)
    have hcard : s'.card < N := by
      rw [Finset.card_insert_of_notMem (fun h => hw (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase h))), Finset.card_erase_of_mem
        (Finset.mem_erase.2 ⟨huv.symm, hv⟩), Finset.card_erase_of_mem hu, ← hs]
      have : 2 ≤ s.card := by
        rw [← Finset.card_pair huv]; exact Finset.card_le_card (by simp [Finset.insert_subset_iff, hu, hv])
      omega
    set P := Function.update p w (min (p u) (p v))
    set Q := Function.update q w (max (q u) (q v))
    set P' := Function.update p' w (min (p' u) (p' v))
    set Q' := Function.update q' w (max (q' u) (q' v))
    have hne : ∀ x ∈ s, x ≠ w := fun x hx h => hw (h ▸ hx)
    have hmem : ∀ x ∈ s', x = w ∨ x ∈ s := by
      intro x hx
      rcases Finset.mem_insert.1 hx with h | h
      · exact Or.inl h
      · exact Or.inr (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    have hval : ∀ x ∈ s, P x = p x ∧ Q x = q x ∧ P' x = p' x ∧ Q' x = q' x := fun x hx => by
      simp [P, Q, P', Q', Function.update_of_ne (hne x hx)]
    have hPw : P w = min (p u) (p v) := by simp [P]
    have hQw : Q w = max (q u) (q v) := by simp [Q]
    have hP'w : P' w = min (p' u) (p' v) := by simp [P']
    have hQ'w : Q' w = max (q' u) (q' v) := by simp [Q']
    -- the merged interval is the union of the two intervals
    have hIw : Ioo (P w) (Q w) = Ioo (p u) (q u) ∪ Ioo (p v) (q v) := by
      rw [hPw, hQw]
      ext x
      simp only [mem_Ioo, mem_union, min_lt_iff, lt_max_iff]
      constructor
      · rintro ⟨h3 | h3, h4 | h4⟩
        · left; exact ⟨h3, h4⟩
        · by_cases hx : x < q u
          · left; exact ⟨h3, hx⟩
          · right; exact ⟨by linarith, h4⟩
        · by_cases hx : x < q v
          · right; exact ⟨h3, hx⟩
          · left; exact ⟨by linarith, h4⟩
        · right; exact ⟨h3, h4⟩
      · rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
        · exact ⟨Or.inl h3, Or.inl h4⟩
        · exact ⟨Or.inr h3, Or.inr h4⟩
    have hWw : Ioo (p' u) (q' u) ∪ Ioo (p' v) (q' v) ⊆ Ioo (P' w) (Q' w) := by
      rw [hP'w, hQ'w]
      rintro x (⟨h3, h4⟩ | ⟨h3, h4⟩)
      · exact ⟨(min_le_left _ _).trans_lt h3, h4.trans_le (le_max_left _ _)⟩
      · exact ⟨(min_le_right _ _).trans_lt h3, h4.trans_le (le_max_right _ _)⟩
    have hI : (⋃ x ∈ s', Ioo (P x) (Q x)) = ⋃ x ∈ s, Ioo (p x) (q x) := by
      ext y
      simp only [mem_iUnion]
      constructor
      · rintro ⟨x, hx, hy⟩
        rcases hmem x hx with rfl | hxs
        · rw [hIw] at hy
          rcases hy with hy | hy
          · exact ⟨u, hu, hy⟩
          · exact ⟨v, hv, hy⟩
        · rw [(hval x hxs).1, (hval x hxs).2.1] at hy; exact ⟨x, hxs, hy⟩
      · rintro ⟨x, hx, hy⟩
        by_cases hxu : x = u
        · subst hxu; exact ⟨w, Finset.mem_insert_self _ _, by rw [hIw]; exact Or.inl hy⟩
        by_cases hxv : x = v
        · subst hxv; exact ⟨w, Finset.mem_insert_self _ _, by rw [hIw]; exact Or.inr hy⟩
        refine ⟨x, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hxv, Finset.mem_erase.2 ⟨hxu, hx⟩⟩), ?_⟩
        rw [(hval x hx).1, (hval x hx).2.1]; exact hy
    have hW : (⋃ x ∈ s, Ioo (p' x) (q' x)) ⊆ ⋃ x ∈ s', Ioo (P' x) (Q' x) := by
      intro y hy
      simp only [mem_iUnion] at hy ⊢
      obtain ⟨x, hx, hy⟩ := hy
      by_cases hxu : x = u
      · subst hxu; exact ⟨w, Finset.mem_insert_self _ _, hWw (Or.inl hy)⟩
      by_cases hxv : x = v
      · subst hxv; exact ⟨w, Finset.mem_insert_self _ _, hWw (Or.inr hy)⟩
      refine ⟨x, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hxv, Finset.mem_erase.2 ⟨hxu, hx⟩⟩), ?_⟩
      rw [(hval x hx).2.2.1, (hval x hx).2.2.2]; exact hy
    -- the merged family still satisfies the hypotheses
    have hpq' : ∀ x ∈ s', P x < Q x := by
      intro x hx
      rcases hmem x hx with rfl | hxs
      · rw [hPw, hQw]; exact (min_le_left _ _).trans_lt ((hpq u hu).trans_le (le_max_left _ _))
      · rw [(hval x hxs).1, (hval x hxs).2.1]; exact hpq x hxs
    have key : ∀ a ∈ s, ∀ b ∈ s, a = u ∨ a = v → b = u ∨ b = v →
        max (q a - p b) (q b - p a) ≤ max (q u) (q v) - min (p u) (p v) := by
      intro a _ b _ ha hb
      have hqa : q a ≤ max (q u) (q v) := by rcases ha with rfl | rfl <;> simp
      have hqb : q b ≤ max (q u) (q v) := by rcases hb with rfl | rfl <;> simp
      have hpa : min (p u) (p v) ≤ p a := by rcases ha with rfl | rfl <;> simp
      have hpb : min (p u) (p v) ≤ p b := by rcases hb with rfl | rfl <;> simp
      exact max_le (by linarith) (by linarith)
    have hstar' : ∀ x ∈ s', ∀ y ∈ s', Q' x - P' y ≤ max (Q x - P y) (Q y - P x) := by
      intro x hx y hy
      rcases hmem x hx with rfl | hxs <;> rcases hmem y hy with rfl | hys
      · rw [hQ'w, hP'w, hQw, hPw, max_self, ← max_sub_sub_right, ← max_sub_sub_left,
          ← max_sub_sub_left]
        exact max_le (max_le ((hstar u hu u hu).trans (key u hu u hu (Or.inl rfl) (Or.inl rfl)))
          ((hstar u hu v hv).trans (key u hu v hv (Or.inl rfl) (Or.inr rfl))))
          (max_le ((hstar v hv u hu).trans (key v hv u hu (Or.inr rfl) (Or.inl rfl)))
          ((hstar v hv v hv).trans (key v hv v hv (Or.inr rfl) (Or.inr rfl))))
      · obtain ⟨h1, h2, -, -⟩ := hval y hys
        rw [hQ'w, (hval y hys).2.2.1, hQw, hPw, h1, h2, ← max_sub_sub_right]
        exact max_le ((hstar u hu y hys).trans (max_le_max (by linarith [le_max_left (q u) (q v)])
            (by linarith [min_le_left (p u) (p v)])))
          ((hstar v hv y hys).trans (max_le_max (by linarith [le_max_right (q u) (q v)])
            (by linarith [min_le_right (p u) (p v)])))
      · obtain ⟨h1, h2, -, h4⟩ := hval x hxs
        rw [hP'w, h4, hQw, hPw, h1, h2, ← max_sub_sub_left]
        exact max_le ((hstar x hxs u hu).trans (max_le_max (by linarith [min_le_left (p u) (p v)])
            (by linarith [le_max_left (q u) (q v)])))
          ((hstar x hxs v hv).trans (max_le_max (by linarith [min_le_right (p u) (p v)])
            (by linarith [le_max_right (q u) (q v)])))
      · obtain ⟨h1, h2, -, h4⟩ := hval x hxs
        obtain ⟨h1', h2', h3', -⟩ := hval y hys
        rw [h4, h3', h1, h2, h1', h2']
        exact hstar x hxs y hys
    calc volume (⋃ x ∈ s, Ioo (p' x) (q' x)) ≤ volume (⋃ x ∈ s', Ioo (P' x) (Q' x)) :=
          measure_mono hW
      _ ≤ volume (⋃ x ∈ s', Ioo (P x) (Q x)) := ih _ hcard s' rfl P Q P' Q' hpq' hstar'
      _ = _ := by rw [hI]
  · -- the intervals of the first family are pairwise disjoint
    push_neg at hov
    have hdisj : (s : Set ℕ).PairwiseDisjoint fun u => Ioo (p u) (q u) := by
      intro u hu v hv huv
      rw [Function.onFun, Set.disjoint_iff]
      rintro x ⟨⟨h1, h2⟩, h3, h4⟩
      exact absurd (hov u hu v hv huv (by linarith)) (not_le.2 (by linarith))
    calc volume (⋃ u ∈ s, Ioo (p' u) (q' u)) ≤ ∑ u ∈ s, volume (Ioo (p' u) (q' u)) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ u ∈ s, volume (Ioo (p u) (q u)) := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [Real.volume_Ioo, Real.volume_Ioo]
          refine ENNReal.ofReal_le_ofReal ?_
          have := hstar u hu u hu
          rw [max_self] at this
          exact this
      _ = _ := (measure_biUnion_finset hdisj fun _ _ => measurableSet_Ioo).symm

/-- **Contracting the centres of open intervals does not increase the length of their union.** -/
theorem volume_iUnion_Ioo_smul_le {ι : Type*} (c ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) {b : ℝ}
    (hb0 : 0 < b) (hb1 : b ≤ 1) :
    volume (⋃ i, Ioo (b * c i - ρ i) (b * c i + ρ i)) ≤ volume (⋃ i, Ioo (c i - ρ i) (c i + ρ i)) := by
  rw [(isOpen_iUnion fun i => isOpen_Ioo).measure_eq_iSup_isCompact]
  refine iSup₂_le fun K hK => iSup_le fun hKc => ?_
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover _ (fun i => isOpen_Ioo) hK
  -- re-index the finite subfamily by natural numbers
  set l := t.toList
  let c' : ℕ → ℝ := fun m => (l[m]?.map c).getD 0
  let ρ' : ℕ → ℝ := fun m => (l[m]?.map ρ).getD 1
  have hc' : ∀ m (h : m < l.length), c' m = c l[m] ∧ ρ' m = ρ l[m] := fun m h => by
    simp [c', ρ', List.getElem?_eq_getElem h]
  have hU : ∀ f : ℝ → ℝ → Set ℝ,
      (⋃ i ∈ t, f (c i) (ρ i)) = ⋃ m ∈ Finset.range l.length, f (c' m) (ρ' m) := by
    intro f
    ext y
    simp only [mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, hy⟩
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hi)
      exact ⟨m, hm, by rw [(hc' m hm).1, (hc' m hm).2]; exact hy⟩
    · rintro ⟨m, hm, hy⟩
      refine ⟨l[m], Finset.mem_toList.1 (List.getElem_mem hm), ?_⟩
      rw [(hc' m hm).1, (hc' m hm).2] at hy; exact hy
  have hpos : ∀ m ∈ Finset.range l.length, 0 < ρ' m := fun m hm => by
    rw [(hc' m (Finset.mem_range.1 hm)).2]; exact hρ _
  calc volume K ≤ volume (⋃ i ∈ t, Ioo (b * c i - ρ i) (b * c i + ρ i)) := measure_mono ht
    _ = volume (⋃ m ∈ Finset.range l.length, Ioo (b * c' m - ρ' m) (b * c' m + ρ' m)) := by
        rw [hU fun c ρ => Ioo (b * c - ρ) (b * c + ρ)]
    _ ≤ volume (⋃ m ∈ Finset.range l.length, Ioo (c' m - ρ' m) (c' m + ρ' m)) := by
        refine volume_biUnion_Ioo_le_of_merge _ _ rfl _ _ _ _
          (fun m hm => by linarith [hpos m hm]) fun u hu v hv => ?_
        have h1 := hpos u hu
        have h2 := hpos v hv
        rcases le_total (c' v) (c' u) with h | h
        · refine le_max_of_le_left ?_
          nlinarith
        · refine le_max_of_le_right ?_
          nlinarith
    _ = volume (⋃ i ∈ t, Ioo (c i - ρ i) (c i + ρ i)) := by
        rw [hU fun c ρ => Ioo (c - ρ) (c + ρ)]
    _ ≤ _ := measure_mono (iUnion₂_subset fun i _ => subset_iUnion (fun i => Ioo (c i - ρ i) (c i + ρ i)) i)

end Waists
