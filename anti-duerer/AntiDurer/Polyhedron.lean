module

public import AntiDurer.Compact
public import AntiDurer.Positive
public import AntiDurer.RepresentationInvariant
public import AntiDurer.Rational
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Data.ENat.Lattice

public section

/-! # Convex polyhedra as geometric subsets of Euclidean space -/

namespace AntiDurer

open FlatDurer

/-- A bounded, full-dimensional convex polyhedron, independent of any representation. -/
structure Polyhedron where
  carrier : Set E3
  finite_hull : ∃ S : Finset E3, convexHull ℝ (S : Set E3) = carrier
  interior_nonempty : (interior carrier).Nonempty

namespace Polyhedron

@[ext] theorem ext {P Q : Polyhedron} (h : P.carrier = Q.carrier) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

@[expose] noncomputable def generators (P : Polyhedron) : Finset E3 := P.finite_hull.choose

theorem generators_hull (P : Polyhedron) :
    convexHull ℝ (P.generators : Set E3) = P.carrier := P.finite_hull.choose_spec

theorem generators_isPolyhedron (P : Polyhedron) : IsPolyhedron P.generators := by
  unfold IsPolyhedron
  rw [P.generators_hull]
  exact P.interior_nonempty

theorem convex (P : Polyhedron) : Convex ℝ P.carrier := by
  rw [← P.generators_hull]
  exact convex_convexHull ℝ _

theorem isCompact (P : Polyhedron) : IsCompact P.carrier := by
  rw [← P.generators_hull]
  exact P.generators.finite_toSet.isCompact_convexHull ℝ

theorem extremePoints_finite (P : Polyhedron) : (P.carrier.extremePoints ℝ).Finite := by
  rw [← P.generators_hull]
  exact finiteHull_extremePoints_finite _

/-- The canonical finite generating set consists of the genuine vertices. -/
@[expose] noncomputable def vertices (P : Polyhedron) : Finset E3 := P.extremePoints_finite.toFinset

@[simp] theorem coe_vertices (P : Polyhedron) :
    (P.vertices : Set E3) = P.carrier.extremePoints ℝ := Set.Finite.coe_toFinset _

/-- A bounded polyhedron is the convex hull of its vertices. -/
theorem vertices_hull (P : Polyhedron) :
    convexHull ℝ (P.vertices : Set E3) = P.carrier := by
  rw [P.coe_vertices]
  have hc := P.extremePoints_finite.isClosed_convexHull ℝ
  rw [← hc.closure_eq]
  exact closure_convexHull_extremePoints P.isCompact P.convex

theorem vertices_isPolyhedron (P : Polyhedron) : IsPolyhedron P.vertices := by
  unfold IsPolyhedron
  rw [P.vertices_hull]
  exact P.interior_nonempty

/-- The minimum number of sheets, computed using the canonical vertex set. -/
@[expose] noncomputable def K (P : Polyhedron) : ℕ := AntiDurer.K P.vertices

@[expose] def HasAtMostSheets (P : Polyhedron) (n : ℕ) : Prop :=
  AntiDurer.HasAtMostSheets P.vertices n

theorem hasAtMostSheets_iff_K_le (P : Polyhedron) (n : ℕ) :
    P.HasAtMostSheets n ↔ P.K ≤ n := AntiDurer.hasAtMostSheets_iff_K_le

theorem K_spec (P : Polyhedron) : P.HasAtMostSheets P.K := AntiDurer.K_spec P.vertices

theorem K_pos (P : Polyhedron) : 0 < P.K := AntiDurer.K_pos P.vertices_isPolyhedron

theorem K_eq_of_generators (P : Polyhedron) (S : Finset E3)
    (hS : convexHull ℝ (S : Set E3) = P.carrier) : P.K = AntiDurer.K S :=
  K_eq_of_hull_eq (P.vertices_hull.trans hS.symm)

theorem vertices_card_le_generators (P : Polyhedron) (S : Finset E3)
    (hS : convexHull ℝ (S : Set E3) = P.carrier) : P.vertices.card ≤ S.card := by
  have h := finiteHull_extremePoints_ncard_le S
  rw [hS, ← P.coe_vertices, Set.ncard_coe_finset] at h
  exact h

theorem vertices_subset_generators (P : Polyhedron) (S : Finset E3)
    (hS : convexHull ℝ (S : Set E3) = P.carrier) : P.vertices ⊆ S := by
  intro p hp
  have hp' : p ∈ (convexHull ℝ (S : Set E3)).extremePoints ℝ := by
    rw [hS, ← P.coe_vertices]
    exact hp
  exact extremePoints_convexHull_subset hp'

/-- Form a geometric polyhedron from a full-dimensional finite convex hull. -/
@[expose] def ofGenerators (S : Finset E3) (hS : IsPolyhedron S) : Polyhedron where
  carrier := convexHull ℝ (S : Set E3)
  finite_hull := ⟨S, rfl⟩
  interior_nonempty := hS

@[simp] theorem ofGenerators_K (S : Finset E3) (hS : IsPolyhedron S) :
    (ofGenerators S hS).K = AntiDurer.K S :=
  (ofGenerators S hS).K_eq_of_generators S rfl

end Polyhedron

/-- The quantitative anti-Dürer theorem stated for geometric polyhedra,
with their actual vertices rather than an auxiliary generating set. -/
theorem antiDurer_geometric (n : ℕ) :
    ∃ P : Polyhedron, n < P.K ∧ P.vertices.card ≤ 715 * (n + 1) ∧
      ∀ p ∈ P.vertices, ∀ j, ∃ q : ℚ, p j = (q : ℝ) := by
  obtain ⟨S, hS, hK, hcard, hrat⟩ := antiDurer_rational n
  let P := Polyhedron.ofGenerators S hS
  refine ⟨P, ?_, ?_, ?_⟩
  · simpa only [P, Polyhedron.ofGenerators_K] using hK
  · exact (P.vertices_card_le_generators S rfl).trans hcard
  · intro p hp j
    exact hrat p (P.vertices_subset_generators S rfl hp) j

theorem antiDurer_geometric_unbounded : ∀ n : ℕ, ∃ P : Polyhedron, n < P.K := by
  intro n
  obtain ⟨P, hP, _⟩ := antiDurer_geometric n
  exact ⟨P, hP⟩

theorem antiDurer_geometric_real (r : ℝ) :
    ∃ P : Polyhedron, r < (P.K : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt r
  obtain ⟨P, hP⟩ := antiDurer_geometric_unbounded n
  refine ⟨P, hn.trans ?_⟩
  exact_mod_cast hP

/-- The supremum over geometric convex polyhedra is infinity. -/
theorem antiDurer_geometric_sup : (⨆ P : Polyhedron, (P.K : ℕ∞)) = ⊤ := by
  apply iSup_eq_top.mpr
  intro b hb
  obtain ⟨n, hn⟩ := ENat.exists_nat_gt (ne_of_lt hb)
  obtain ⟨P, hP⟩ := antiDurer_geometric_unbounded n
  refine ⟨P, hn.trans ?_⟩
  exact_mod_cast hP

end AntiDurer
