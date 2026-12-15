module

public import AntiDurer.Defs
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Dual

public section

/-!
# Geometric meaning of the finite face representation

The equality below identifies `Supported S F` with an actual exposed face
of the full convex hull.  This file is an independent statement audit of
the geometric definitions used in the main theorem.
-/

namespace AntiDurer

open FlatDurer
open scoped BigOperators

theorem inner_le_on_convexHull (S : Finset E3) (n : E3) (b : ℝ)
    (hle : ∀ p ∈ S, inner ℝ n p ≤ b) :
    ∀ x ∈ convexHull ℝ (S : Set E3), inner ℝ n x ≤ b := by
  classical
  intro x hx
  obtain ⟨w, hw, hw1, hwx⟩ := Finset.mem_convexHull'.mp hx
  have hlin : inner ℝ n x = ∑ y ∈ S, w y * inner ℝ n y := by
    rw [← hwx]
    simp only [inner_sum, real_inner_smul_right]
  rw [hlin]
  calc
    _ ≤ ∑ y ∈ S, w y * b := Finset.sum_le_sum fun y hy =>
      mul_le_mul_of_nonneg_left (hle y hy) (hw y hy)
    _ = b := by rw [← Finset.sum_mul, hw1, one_mul]

theorem inner_eq_on_convexHull (F : Finset E3) (n : E3) (b : ℝ)
    (hon : ∀ p ∈ F, inner ℝ n p = b) :
    ∀ x ∈ convexHull ℝ (F : Set E3), inner ℝ n x = b := by
  classical
  intro x hx
  obtain ⟨w, _, hw1, hwx⟩ := Finset.mem_convexHull'.mp hx
  rw [← hwx]
  simp only [inner_sum, real_inner_smul_right]
  calc
    _ = ∑ y ∈ F, w y * b := Finset.sum_congr rfl fun y hy => by rw [hon y hy]
    _ = b := by rw [← Finset.sum_mul, hw1, one_mul]

/-- Strict support on a finite generating set cuts out precisely the
convex hull of the generators lying in the supporting plane. -/
theorem supported_hull_eq_inter {S F : Finset E3} (hFS : F ⊆ S)
    (n : E3) (b : ℝ) (hon : ∀ p ∈ F, inner ℝ n p = b)
    (hlt : ∀ p ∈ S, p ∉ F → inner ℝ n p < b) :
    convexHull ℝ (F : Set E3) =
      convexHull ℝ (S : Set E3) ∩ {x : E3 | inner ℝ n x = b} := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    exact ⟨convexHull_mono hFS hx, inner_eq_on_convexHull F n b hon x hx⟩
  · rintro x ⟨hx, hxb⟩
    obtain ⟨w, hw, hw1, hwx⟩ := Finset.mem_convexHull'.mp hx
    have hle : ∀ p ∈ S, inner ℝ n p ≤ b := supported_le hon hlt
    have hlin : inner ℝ n x = ∑ y ∈ S, w y * inner ℝ n y := by
      rw [← hwx]
      simp only [inner_sum, real_inner_smul_right]
    have hnonneg : ∀ y ∈ S, 0 ≤ w y * (b - inner ℝ n y) :=
      fun y hy => mul_nonneg (hw y hy) (sub_nonneg.mpr (hle y hy))
    have hsum : ∑ y ∈ S, w y * (b - inner ℝ n y) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, ← hlin, hxb, sub_self]
    have hzero : ∀ y ∈ S, y ∉ F → w y = 0 := by
      intro y hy hyF
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum y hy
      exact (mul_eq_zero.mp hz).resolve_right (ne_of_gt (sub_pos.mpr (hlt y hy hyF)))
    have hsumF : ∑ y ∈ F, w y = ∑ y ∈ S, w y := Finset.sum_subset hFS hzero
    have hpoints : ∑ y ∈ F, w y • y = ∑ y ∈ S, w y • y := by
      apply Finset.sum_subset hFS
      intro y hy hyF
      rw [hzero y hy hyF, zero_smul]
    exact Finset.mem_convexHull'.mpr
      ⟨w, fun y hy => hw y (hFS hy), hsumF.trans hw1, hpoints.trans hwx⟩

/-- The finite face definition produces an exposed set in Mathlib's
standard convex-geometric sense. -/
theorem Supported.isExposed {S F : Finset E3} (h : Supported S F) :
    IsExposed ℝ (convexHull ℝ (S : Set E3)) (convexHull ℝ (F : Set E3)) := by
  obtain ⟨hne, hFS, n, b, hon, hlt⟩ := h
  obtain ⟨p, hp⟩ := hne
  intro _
  refine ⟨innerSL ℝ n, ?_⟩
  rw [supported_hull_eq_inter hFS n b hon hlt]
  ext x
  change (x ∈ convexHull ℝ (S : Set E3) ∧ inner ℝ n x = b) ↔
    x ∈ convexHull ℝ (S : Set E3) ∧
      ∀ y ∈ convexHull ℝ (S : Set E3), inner ℝ n y ≤ inner ℝ n x
  constructor
  · rintro ⟨hx, hxb⟩
    refine ⟨hx, ?_⟩
    intro y hy
    rw [hxb]
    exact inner_le_on_convexHull S n b (supported_le hon hlt) y hy
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, le_antisymm (inner_le_on_convexHull S n b (supported_le hon hlt) x hx) ?_⟩
    have hmaxp := hmax p (subset_convexHull ℝ (S : Set E3) (hFS hp))
    rwa [hon p hp] at hmaxp

theorem Supported.hull_ne {S F : Finset E3} (h : Supported S F) (hproper : F ≠ S) :
    convexHull ℝ (F : Set E3) ≠ convexHull ℝ (S : Set E3) := by
  obtain ⟨_, hFS, n, b, hon, hlt⟩ := h
  intro heq
  have hnot : ¬ S ⊆ F := fun hSF => hproper (Finset.Subset.antisymm hFS hSF)
  obtain ⟨p, hp, hpF⟩ := Finset.not_subset.mp hnot
  have hpHull : p ∈ convexHull ℝ (F : Set E3) :=
    heq.symm ▸ subset_convexHull ℝ (S : Set E3) hp
  have hpb := inner_eq_on_convexHull F n b hon p hpHull
  exact (ne_of_lt (hlt p hp hpF)) hpb

theorem Supported.mem_hull_iff_of_mem {S F : Finset E3} (h : Supported S F)
    {p : E3} (hp : p ∈ S) : p ∈ convexHull ℝ (F : Set E3) ↔ p ∈ F := by
  constructor
  · intro hpHull
    obtain ⟨_, _, n, b, hon, hlt⟩ := h
    by_contra hpF
    exact (ne_of_lt (hlt p hp hpF)) (inner_eq_on_convexHull F n b hon p hpHull)
  · intro hpF
    exact subset_convexHull ℝ (F : Set E3) hpF

/-- Every nonempty exposed face of a finite convex hull has the finite
representation used by `Supported`. -/
theorem exists_supported_of_isExposed {S : Finset E3} {B : Set E3}
    (hB : IsExposed ℝ (convexHull ℝ (S : Set E3)) B) (hne : B.Nonempty) :
    ∃ F : Finset E3, Supported S F ∧ B = convexHull ℝ (F : Set E3) := by
  classical
  have hSne : S.Nonempty := by
    exact Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp (hne.mono hB.subset))
  obtain ⟨l, hlexpose⟩ := hB hne
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image l hSne
  let n : E3 := (InnerProductSpace.toDual ℝ E3).symm l
  have hn : ∀ x : E3, inner ℝ n x = l x := fun _ =>
    InnerProductSpace.toDual_symm_apply
  let F : Finset E3 := S.filter fun x => l x = l p
  have hFS : F ⊆ S := Finset.filter_subset _ _
  have hon : ∀ x ∈ F, inner ℝ n x = l p := by
    intro x hx
    rw [hn x]
    exact (Finset.mem_filter.mp hx).2
  have hlt : ∀ x ∈ S, x ∉ F → inner ℝ n x < l p := by
    intro x hx hxF
    rw [hn x]
    exact lt_of_le_of_ne (hmax x hx) (fun heq =>
      hxF (Finset.mem_filter.mpr ⟨hx, heq⟩))
  have hsup : Supported S F :=
    ⟨⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩, hFS, n, l p, hon, hlt⟩
  refine ⟨F, hsup, ?_⟩
  rw [hlexpose, supported_hull_eq_inter hFS n (l p) hon hlt]
  ext x
  change (x ∈ convexHull ℝ (S : Set E3) ∧
    ∀ y ∈ convexHull ℝ (S : Set E3), l y ≤ l x) ↔
    x ∈ convexHull ℝ (S : Set E3) ∧ inner ℝ n x = l p
  constructor
  · rintro ⟨hx, hm⟩
    refine ⟨hx, le_antisymm
      (inner_le_on_convexHull S n (l p) (supported_le hon hlt) x hx) ?_⟩
    rw [hn x]
    exact hm p (subset_convexHull ℝ (S : Set E3) hp)
  · rintro ⟨hx, hxp⟩
    refine ⟨hx, ?_⟩
    intro y hy
    rw [← hn y, ← hn x, hxp]
    exact inner_le_on_convexHull S n (l p) (supported_le hon hlt) y hy

/-- A finite facet is exactly a maximal proper nonempty exposed face,
with the set interpreted by taking its convex hull. -/
theorem IsFacet.maximal_proper_exposed {S F : Finset E3} (hF : IsFacet S F) :
    IsExposed ℝ (convexHull ℝ (S : Set E3)) (convexHull ℝ (F : Set E3)) ∧
      convexHull ℝ (F : Set E3) ≠ convexHull ℝ (S : Set E3) ∧
      ∀ B : Set E3, IsExposed ℝ (convexHull ℝ (S : Set E3)) B →
        B ≠ convexHull ℝ (S : Set E3) → convexHull ℝ (F : Set E3) ⊆ B →
        convexHull ℝ (F : Set E3) = B := by
  refine ⟨hF.1.isExposed, hF.1.hull_ne hF.2.1, ?_⟩
  intro B hB hproper hFB
  have hne : B.Nonempty := by
    obtain ⟨p, hp⟩ := hF.1.1
    exact ⟨p, hFB (subset_convexHull ℝ (F : Set E3) hp)⟩
  obtain ⟨G, hG, hBG⟩ := exists_supported_of_isExposed hB hne
  have hGproper : G ≠ S := by
    intro heq
    apply hproper
    simpa [heq] using hBG
  have hFG : F ⊆ G := by
    intro p hp
    apply (hG.mem_hull_iff_of_mem (hF.1.2.1 hp)).mp
    rw [← hBG]
    exact hFB (subset_convexHull ℝ (F : Set E3) hp)
  have heq := hF.2.2 G hG hGproper hFG
  exact (congrArg (fun T : Finset E3 => convexHull ℝ (T : Set E3)) heq).trans hBG.symm

theorem isFacet_of_maximal_proper_exposed {S F : Finset E3}
    (hF : Supported S F)
    (hproper : convexHull ℝ (F : Set E3) ≠ convexHull ℝ (S : Set E3))
    (hmax : ∀ B : Set E3, IsExposed ℝ (convexHull ℝ (S : Set E3)) B →
      B ≠ convexHull ℝ (S : Set E3) → convexHull ℝ (F : Set E3) ⊆ B →
      convexHull ℝ (F : Set E3) = B) : IsFacet S F := by
  refine ⟨hF, ?_, ?_⟩
  · intro heq
    exact hproper (congrArg (fun T : Finset E3 => convexHull ℝ (T : Set E3)) heq)
  · intro G hG hGproper hFG
    have hhull := hmax (convexHull ℝ (G : Set E3)) hG.isExposed
      (hG.hull_ne hGproper) (convexHull_mono hFG)
    apply Finset.Subset.antisymm hFG
    intro p hp
    apply (hF.mem_hull_iff_of_mem (hG.2.1 hp)).mp
    rw [hhull]
    exact subset_convexHull ℝ (G : Set E3) hp

theorem isFacet_iff_maximal_proper_exposed {S F : Finset E3}
    (hF : Supported S F) : IsFacet S F ↔
      convexHull ℝ (F : Set E3) ≠ convexHull ℝ (S : Set E3) ∧
      ∀ B : Set E3, IsExposed ℝ (convexHull ℝ (S : Set E3)) B →
        B ≠ convexHull ℝ (S : Set E3) → convexHull ℝ (F : Set E3) ⊆ B →
        convexHull ℝ (F : Set E3) = B :=
  ⟨fun h => h.maximal_proper_exposed.2,
    fun h => isFacet_of_maximal_proper_exposed hF h.1 h.2⟩

end AntiDurer
