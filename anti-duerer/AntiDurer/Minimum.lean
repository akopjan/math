module

public import AntiDurer.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Fintype.EquivFin

public section

/-!
# The minimum number of sheets

Every facet has an isometric planar copy: its supporting plane is a
translate of the two-dimensional kernel of a nonzero linear functional.
Putting each facet in its own sheet gives a finite upper bound.  Thus the
minimum below is defined by an actual nonempty set of admissible bounds.
-/

namespace AntiDurer

open FlatDurer

/-- Each single facet has a connected non-overlapping planar development. -/
theorem singleton_facet_net {S F : Finset E3} (hF : IsFacet S F) :
    ∃ φ : Finset E3 → E3 → E2, IsNet {F} φ := by
  classical
  obtain ⟨hne, hFS, n, b, hon, hlt⟩ := hF.1
  obtain ⟨p₀, hp₀⟩ := hne
  let L : E3 →ₗ[ℝ] ℝ :=
    { toFun := fun x => inner ℝ n x
      map_add' := fun x y => inner_add_right _ _ _
      map_smul' := fun c x => by simp [real_inner_smul_right] }
  have hL : L ≠ 0 := by
    intro hzero
    have hnot : ¬ S ⊆ F := fun h => hF.2.1 (Finset.Subset.antisymm hFS h)
    obtain ⟨x, hx, hxF⟩ := Finset.not_subset.mp hnot
    have h := congrArg (fun f : E3 →ₗ[ℝ] ℝ => f (x - p₀)) hzero
    change inner ℝ n (x - p₀) = 0 at h
    rw [inner_sub_right, hon p₀ hp₀] at h
    have := hlt x hx hxF
    linarith
  have hdim : Module.finrank ℝ (LinearMap.ker L) = 2 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hL
    have hE3 : Module.finrank ℝ E3 = 3 := by simp [E3]
    rw [hE3] at h
    omega
  let basis : OrthonormalBasis (Fin 2) ℝ (LinearMap.ker L) :=
    (stdOrthonormalBasis ℝ (LinearMap.ker L)).reindex (finCongr hdim)
  let chart : E3 → E2 := fun x =>
    if h : x - p₀ ∈ LinearMap.ker L then basis.repr ⟨x - p₀, h⟩ else 0
  have hker : ∀ x ∈ F, x - p₀ ∈ LinearMap.ker L := by
    intro x hx
    change inner ℝ n (x - p₀) = 0
    rw [inner_sub_right, hon x hx, hon p₀ hp₀, sub_self]
  have hdist : ∀ x ∈ F, ∀ y ∈ F, dist (chart x) (chart y) = dist x y := by
    intro x hx y hy
    simp only [chart, dif_pos (hker x hx), dif_pos (hker y hy)]
    rw [basis.repr.isometry.dist_eq]
    change dist (x - p₀) (y - p₀) = dist x y
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    abel
  refine ⟨fun _ => chart, ?_, ?_, ?_⟩
  · intro T hT
    have hTF : T = F := Finset.mem_singleton.mp hT
    subst T
    exact hdist
  · intro T hT U hU
    have hTF : T = F := Finset.mem_singleton.mp hT
    have hUF : U = F := Finset.mem_singleton.mp hU
    subst T
    subst U
    exact Relation.ReflTransGen.refl
  · rintro ⟨T, hT, U, hU, hTU, _⟩
    exact hTU ((Finset.mem_singleton.mp hT).trans (Finset.mem_singleton.mp hU).symm)

/-- Cutting all facet adjacencies gives at most one sheet for each facet. -/
theorem hasAtMostSheets_facets_card (S : Finset E3) :
    HasAtMostSheets S (facets S).card := by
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
    exact singleton_facet_net (mem_facets.mp (e i).property)

/-- The collection of finite admissible sheet bounds is nonempty. -/
theorem exists_sheet_bound (S : Finset E3) : ∃ n : ℕ, HasAtMostSheets S n :=
  ⟨(facets S).card, hasAtMostSheets_facets_card S⟩

open Classical in
/-- The minimum number of connected, non-overlapping edge-development sheets. -/
@[expose] noncomputable def K (S : Finset E3) : ℕ := Nat.find (exists_sheet_bound S)

theorem K_spec (S : Finset E3) : HasAtMostSheets S (K S) := by
  classical
  exact Nat.find_spec (exists_sheet_bound S)

theorem K_le_of_hasAtMostSheets {S : Finset E3} {n : ℕ} (h : HasAtMostSheets S n) :
    K S ≤ n := by
  classical
  exact Nat.find_min' (exists_sheet_bound S) h

/-- Exact equivalence between the minimum and the existence formulation. -/
theorem hasAtMostSheets_iff_K_le {S : Finset E3} {n : ℕ} :
    HasAtMostSheets S n ↔ K S ≤ n :=
  ⟨K_le_of_hasAtMostSheets, fun h => (K_spec S).mono h⟩

theorem not_hasAtMostSheets_iff_lt_K {S : Finset E3} {n : ℕ} :
    ¬ HasAtMostSheets S n ↔ n < K S := by
  rw [hasAtMostSheets_iff_K_le, not_le]

theorem K_le_facets_card (S : Finset E3) : K S ≤ (facets S).card :=
  K_le_of_hasAtMostSheets (hasAtMostSheets_facets_card S)

/-- The target proposition is precisely unboundedness of the true minimum. -/
theorem antiDurer_iff_K_unbounded :
    AntiDurerConjecture ↔ ∀ n : ℕ, ∃ S : Finset E3, IsPolyhedron S ∧ n < K S := by
  simp only [AntiDurerConjecture, not_hasAtMostSheets_iff_lt_K]

end AntiDurer
