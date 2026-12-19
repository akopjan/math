module

public import RequestProject.Waist.Partitions

/-!
# Two steps of the corrected localization argument

The pancake step of the paper (Theorem 4, Lemma `knet`) is repaired in B. Klartag,
*Convex geometry and waist inequalities* (arXiv:1608.04121), §3: all cutting hyperplanes of a
given level `j` are required to contain a fixed linear subspace `L_j`, and the equal-volume
condition is dropped.  This file formalizes two ingredients of that argument which do not need
any topology:

* `Waist.piece_avoids_levels` — if at every level `j` all cutting hyperplanes contain `L_j`,
  then every (open) piece avoids every `L_j`.  This is the step that makes the pieces thin
  (Klartag, proof of Proposition 3.2): a piece meets the cutting hyperplane of each level of
  its path only on its boundary.
* `Waist.measure_le_tube_of_local` — the assembly step of §6 of the paper: if the centers of
  all pieces lie in one fibre and every piece satisfies a local estimate with ratio `ρ`, then
  the `ε`-neighbourhood of that fibre has measure at least `ρ · vol(𝕊ⁿ)`.  The pieces need not
  have equal volumes.
-/

@[expose] public section

noncomputable section

namespace Waist

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

theorem not_mem_of_mem_pieceE (q : List Bool → E n) (L : Submodule ℝ (E n)) :
    ∀ (w pre : List Bool) (j : ℕ), j < w.length →
      (∀ y ∈ L, ⟪q (pre ++ w.take j), y⟫ = 0) →
      ∀ y : E n, y ∈ pieceE q pre w → y ∉ L := by
  intro w
  induction w with
  | nil => intro pre j hj; simp at hj
  | cons b w ih =>
    intro pre j hj hL y hy hyL
    cases j with
    | zero =>
      have h0 : ⟪q pre, y⟫ = 0 := by simpa using hL y hyL
      have h1 := hy.1
      simp only [mem_setOf_eq, side, h0] at h1
      cases b <;> simp at h1
    | succ j =>
      refine ih (pre ++ [b]) j (by simpa using hj) (fun y' hy' => ?_) y hy.2 hyL
      simpa [List.append_assoc] using hL y' hy'

/-- A piece avoids a linear subspace `L` as soon as one of the cutting hyperplanes along its path
contains `L` (i.e. its normal is orthogonal to `L`). -/
theorem piece_avoid_of_orth {i : ℕ} (p : PartitionSpace n i) {w : List Bool}
    (hw : w.length = i) {j : ℕ} (hj : j < i) (L : Submodule ℝ (E n))
    (hL : ∀ y ∈ L, ⟪(p ⟨w.take j, by simp; omega⟩ : E n), y⟫ = 0) :
    ∀ x ∈ piece p w, (x : E n) ∉ L := by
  intro x hx
  refine not_mem_of_mem_pieceE p.ext L w [] j (by omega) (fun y hy => ?_) _ hx
  have hlt : (w.take j).length < i := by simp; omega
  simp only [List.nil_append, PartitionSpace.ext, dif_pos hlt]
  exact hL y hy

/-- **Level-wise constrained cuts produce pieces avoiding all the `L_j`.**  If for every level
`j < i` all the cutting hyperplanes at depth `j` contain the linear subspace `L j`, then every
piece of the partition is disjoint from every `L j`. -/
theorem piece_avoids_levels {i : ℕ} (p : PartitionSpace n i) (L : ℕ → Submodule ℝ (E n))
    (hL : ∀ l : {l : List Bool // l.length < i}, ∀ y ∈ L l.1.length, ⟪(p l : E n), y⟫ = 0)
    {w : List Bool} (hw : w.length = i) {x : Sph n} (hx : x ∈ piece p w) {j : ℕ}
    (hj : j < i) : (x : E n) ∉ L j := by
  refine piece_avoid_of_orth p hw hj (L j) (fun y hy => ?_) x hx
  have hlen : (w.take j).length = j := by simp; omega
  exact hL ⟨w.take j, by omega⟩ y (by simpa [hlen] using hy)

/-- **Assembly of local estimates (end of §6 of the paper).**  Let `p ∈ P_i` and let
`ctr w` be a point attached to each piece (its center).  If all these centers lie in the same
fibre `f⁻¹(z)` and each piece satisfies the local estimate
`ρ · vol(piece) ≤ vol(piece ∩ (ctr + ε))`, then `ρ · vol(𝕊ⁿ) ≤ vol(f⁻¹(z) + ε)`.
No equality of the volumes of the pieces is needed. -/
theorem measure_le_tube_of_local {k i : ℕ} (f : C(Sph n, EuclideanSpace ℝ (Fin k)))
    (p : PartitionSpace n i) (ctr : List Bool → Sph n) (z : EuclideanSpace ℝ (Fin k))
    (hz : ∀ w ∈ leaves i, f (ctr w) = z) {ε : ℝ} {ρ : ℝ≥0∞}
    (hloc : ∀ w ∈ leaves i,
      ρ * sphereMeasure n (piece p w) ≤ sphereMeasure n (piece p w ∩ tube {ctr w} ε)) :
    ρ * sphereMeasure n univ ≤ sphereMeasure n (tube (f ⁻¹' {z}) ε) := by
  set T := tube (f ⁻¹' {z}) ε
  have hT : MeasurableSet T :=
    (isClosed_tube ((isClosed_singleton).preimage f.continuous) ε).measurableSet
  have hdisj : (leaves i : Set (List Bool)).PairwiseDisjoint fun w => piece p w ∩ T := by
    intro w hw w' hw' hne
    exact (disjoint_piece p ((mem_leaves.1 hw).trans (mem_leaves.1 hw').symm) hne).mono
      inter_subset_left inter_subset_left
  calc ρ * sphereMeasure n univ = ∑ w ∈ leaves i, ρ * sphereMeasure n (piece p w) := by
        rw [← sum_sphereMeasure_piece p, Finset.mul_sum]
    _ ≤ ∑ w ∈ leaves i, sphereMeasure n (piece p w ∩ T) := by
        refine Finset.sum_le_sum fun w hw => (hloc w hw).trans (measure_mono ?_)
        refine inter_subset_inter_right _ (tube_mono ?_ ε)
        rintro _ rfl
        exact hz w hw
    _ = sphereMeasure n (⋃ w ∈ leaves i, piece p w ∩ T) :=
        (measure_biUnion_finset hdisj fun w _ =>
          (isOpen_piece p w).measurableSet.inter hT).symm
    _ ≤ sphereMeasure n T := measure_mono (iUnion₂_subset fun _ _ => inter_subset_right)

end Waist
