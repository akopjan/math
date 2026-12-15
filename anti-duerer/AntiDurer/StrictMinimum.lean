module

public import AntiDurer.Polyhedron

public section

/-! # The minimum number of strict sheets

Strict sheets impose the additional boundary-contact condition of
`FlatDurer.IsStrictNet`.  They form a subclass of the sheets used to define `K`.
The same quantitative witnesses therefore give unbounded strict sheet number.
-/

namespace AntiDurer

open FlatDurer

/-- A partition into connected strict nets, with at most `n` parts. -/
@[expose] def HasAtMostStrictSheets (S : Finset E3) (n : ℕ) : Prop :=
  ∃ k : ℕ, k ≤ n ∧ ∃ part : Fin k → Finset (Finset E3),
    (∀ i, (part i).Nonempty) ∧
    (∀ i, part i ⊆ facets S) ∧
    (∀ i j, i ≠ j → Disjoint (part i) (part j)) ∧
    (∀ F ∈ facets S, ∃ i, F ∈ part i) ∧
    ∀ i, ∃ φ : Finset E3 → E3 → E2, IsStrictNet (part i) φ

theorem HasAtMostStrictSheets.mono {S : Finset E3} {m n : ℕ}
    (h : HasAtMostStrictSheets S m) (hmn : m ≤ n) : HasAtMostStrictSheets S n := by
  obtain ⟨k, hkm, part, hp⟩ := h
  exact ⟨k, hkm.trans hmn, part, hp⟩

theorem HasAtMostStrictSheets.hasAtMostSheets {S : Finset E3} {n : ℕ}
    (h : HasAtMostStrictSheets S n) : HasAtMostSheets S n := by
  obtain ⟨k, hkn, part, hne, hsub, hdisj, hcover, hnets⟩ := h
  refine ⟨k, hkn, part, hne, hsub, hdisj, hcover, ?_⟩
  intro i
  obtain ⟨φ, hφ⟩ := hnets i
  exact ⟨φ, hφ.1⟩

/-- With a single facet the condition on pairs of different tiles is vacuous. -/
theorem singleton_facet_strict_net {S F : Finset E3} (hF : IsFacet S F) :
    ∃ φ : Finset E3 → E3 → E2, IsStrictNet {F} φ := by
  classical
  obtain ⟨φ, hφ⟩ := singleton_facet_net hF
  refine ⟨φ, hφ, ?_⟩
  intro A hA B hB hAB
  exact (hAB ((Finset.mem_singleton.mp hA).trans
    (Finset.mem_singleton.mp hB).symm)).elim

/-- Cutting every adjacency produces a strict net for each individual facet. -/
theorem hasAtMostStrictSheets_facets_card (S : Finset E3) :
    HasAtMostStrictSheets S (facets S).card := by
  classical
  let e : Fin (facets S).card ≃ {F // F ∈ facets S} := (facets S).equivFin.symm
  let part : Fin (facets S).card → Finset (Finset E3) := fun i => {(e i).val}
  refine ⟨(facets S).card, le_rfl, part, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact Finset.singleton_nonempty _
  · intro i F hF
    have heq : F = (e i).val := Finset.mem_singleton.mp hF
    exact heq ▸ (e i).property
  · intro i j hij
    apply Finset.disjoint_singleton.mpr
    intro heq
    exact hij (e.injective (Subtype.ext heq))
  · intro F hF
    refine ⟨e.symm ⟨F, hF⟩, ?_⟩
    simp only [part, e.apply_symm_apply, Finset.mem_singleton]
  · intro i
    exact singleton_facet_strict_net (mem_facets.mp (e i).property)

theorem exists_strict_sheet_bound (S : Finset E3) :
    ∃ n : ℕ, HasAtMostStrictSheets S n :=
  ⟨(facets S).card, hasAtMostStrictSheets_facets_card S⟩

open Classical in
/-- The minimum number of connected sheets satisfying the strict contact condition. -/
@[expose] noncomputable def KStrict (S : Finset E3) : ℕ :=
  Nat.find (exists_strict_sheet_bound S)

theorem KStrict_spec (S : Finset E3) : HasAtMostStrictSheets S (KStrict S) := by
  classical
  exact Nat.find_spec (exists_strict_sheet_bound S)

theorem KStrict_le_of_hasAtMostStrictSheets {S : Finset E3} {n : ℕ}
    (h : HasAtMostStrictSheets S n) : KStrict S ≤ n := by
  classical
  exact Nat.find_min' (exists_strict_sheet_bound S) h

theorem hasAtMostStrictSheets_iff_KStrict_le {S : Finset E3} {n : ℕ} :
    HasAtMostStrictSheets S n ↔ KStrict S ≤ n :=
  ⟨KStrict_le_of_hasAtMostStrictSheets, fun h => (KStrict_spec S).mono h⟩

theorem not_hasAtMostStrictSheets_iff_lt_KStrict {S : Finset E3} {n : ℕ} :
    ¬ HasAtMostStrictSheets S n ↔ n < KStrict S := by
  rw [hasAtMostStrictSheets_iff_KStrict_le, not_le]

theorem KStrict_le_facets_card (S : Finset E3) : KStrict S ≤ (facets S).card :=
  KStrict_le_of_hasAtMostStrictSheets (hasAtMostStrictSheets_facets_card S)

/-- The strict boundary-contact condition can only increase the minimum. -/
theorem K_le_KStrict (S : Finset E3) : K S ≤ KStrict S :=
  K_le_of_hasAtMostSheets (KStrict_spec S).hasAtMostSheets

namespace Polyhedron

/-- The strict minimum uses the canonical, genuine vertex set. -/
@[expose] noncomputable def KStrict (P : Polyhedron) : ℕ := AntiDurer.KStrict P.vertices

@[expose] def HasAtMostStrictSheets (P : Polyhedron) (n : ℕ) : Prop :=
  AntiDurer.HasAtMostStrictSheets P.vertices n

theorem hasAtMostStrictSheets_iff_KStrict_le (P : Polyhedron) (n : ℕ) :
    P.HasAtMostStrictSheets n ↔ P.KStrict ≤ n :=
  AntiDurer.hasAtMostStrictSheets_iff_KStrict_le

theorem KStrict_spec (P : Polyhedron) : P.HasAtMostStrictSheets P.KStrict :=
  AntiDurer.KStrict_spec P.vertices

theorem K_le_KStrict (P : Polyhedron) : P.K ≤ P.KStrict :=
  AntiDurer.K_le_KStrict P.vertices

theorem KStrict_pos (P : Polyhedron) : 0 < P.KStrict :=
  P.K_pos.trans_le P.K_le_KStrict

end Polyhedron

/-- The same rational polyhedra require arbitrarily many strict sheets. -/
theorem antiDurer_strict_geometric (n : ℕ) :
    ∃ P : Polyhedron, n < P.KStrict ∧ P.vertices.card ≤ 715 * (n + 1) ∧
      ∀ p ∈ P.vertices, ∀ j, ∃ q : ℚ, p j = (q : ℝ) := by
  obtain ⟨P, hP, hcard, hrat⟩ := antiDurer_geometric n
  exact ⟨P, hP.trans_le P.K_le_KStrict, hcard, hrat⟩

theorem antiDurer_strict_geometric_unbounded :
    ∀ n : ℕ, ∃ P : Polyhedron, n < P.KStrict := by
  intro n
  obtain ⟨P, hP, _⟩ := antiDurer_strict_geometric n
  exact ⟨P, hP⟩

theorem antiDurer_strict_geometric_sup :
    (⨆ P : Polyhedron, (P.KStrict : ℕ∞)) = ⊤ := by
  apply iSup_eq_top.mpr
  intro b hb
  obtain ⟨n, hn⟩ := ENat.exists_nat_gt (ne_of_lt hb)
  obtain ⟨P, hP⟩ := antiDurer_strict_geometric_unbounded n
  refine ⟨P, hn.trans ?_⟩
  exact_mod_cast hP

end AntiDurer
