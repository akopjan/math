module

public import FlatDurer.Defs
public import Mathlib.Tactic

public section

/-!
# The anti-Dürer statement, allowing polygonal facets

The ambient polyhedron is the convex hull of a finite subset of Euclidean three-space,
with nonempty interior. Its facets are maximal proper exposed faces. No hypothesis about
unfoldings or amplification is built into the definition of a polyhedron.

`HasAtMostSheets S n` means that all facets can be partitioned into at most `n` connected,
non-overlapping developments. Different sheets can be translated apart independently.
The development and overlap definitions are those of `FlatDurer.Defs`; they make sense
for arbitrary finite planar polygons as well as triangles.

This file states the target. It does not prove the anti-Dürer conjecture.
-/

namespace AntiDurer

open FlatDurer

/-- A nonempty exposed face, specified by its points in the finite generating set. -/
@[expose] def Supported (S F : Finset E3) : Prop :=
  F.Nonempty ∧ F ⊆ S ∧
    ∃ (n : E3) (b : ℝ), (∀ p ∈ F, inner ℝ n p = b) ∧
      ∀ p ∈ S, p ∉ F → inner ℝ n p < b

/-- A facet is an inclusion-maximal proper exposed face. -/
@[expose] def IsFacet (S F : Finset E3) : Prop :=
  Supported S F ∧ F ≠ S ∧
    ∀ G : Finset E3, Supported S G → G ≠ S → F ⊆ G → F = G

open Classical in
/-- The finite family of facets of the convex hull. -/
@[expose] noncomputable def facets (S : Finset E3) : Finset (Finset E3) :=
  S.powerset.filter (IsFacet S)

/-- A bounded three-dimensional convex polyhedron, represented by a finite generating set. -/
@[expose] def IsPolyhedron (S : Finset E3) : Prop :=
  (interior (convexHull ℝ (S : Set E3))).Nonempty

/-- A partition into connected sheets, each admitting an overlap-free planar development. -/
@[expose] def HasAtMostSheets (S : Finset E3) (n : ℕ) : Prop :=
  ∃ k : ℕ, k ≤ n ∧ ∃ part : Fin k → Finset (Finset E3),
    (∀ i, (part i).Nonempty) ∧
    (∀ i, part i ⊆ facets S) ∧
    (∀ i j, i ≠ j → Disjoint (part i) (part j)) ∧
    (∀ F ∈ facets S, ∃ i, F ∈ part i) ∧
    ∀ i, ∃ φ : Finset E3 → E3 → E2, IsNet (part i) φ

/-- Unboundedness of the minimum number of sheets in edge unfoldings. -/
@[expose] def AntiDurerConjecture : Prop :=
  ∀ n : ℕ, ∃ S : Finset E3, IsPolyhedron S ∧ ¬ HasAtMostSheets S n

theorem mem_facets {S F : Finset E3} : F ∈ facets S ↔ IsFacet S F := by
  classical
  simp only [facets, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1.2.1, h⟩⟩

theorem facet_subset {S F : Finset E3} (h : IsFacet S F) : F ⊆ S := h.1.2.1

theorem facet_eq_of_subset {S F G : Finset E3} (hF : IsFacet S F)
    (hG : IsFacet S G) (h : F ⊆ G) : F = G :=
  hF.2.2 G hG.1 hG.2.1 h

theorem supported_le {S F : Finset E3} {n : E3} {b : ℝ}
    (hon : ∀ p ∈ F, inner ℝ n p = b)
    (hlt : ∀ p ∈ S, p ∉ F → inner ℝ n p < b) :
    ∀ p ∈ S, inner ℝ n p ≤ b := by
  intro p hp
  by_cases h : p ∈ F
  · exact (hon p h).le
  · exact (hlt p hp h).le

theorem HasAtMostSheets.mono {S : Finset E3} {m n : ℕ}
    (h : HasAtMostSheets S m) (hmn : m ≤ n) : HasAtMostSheets S n := by
  obtain ⟨k, hkm, part, hp⟩ := h
  exact ⟨k, hkm.trans hmn, part, hp⟩

end AntiDurer
