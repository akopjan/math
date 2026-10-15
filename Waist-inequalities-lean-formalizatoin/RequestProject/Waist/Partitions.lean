module

public import RequestProject.Waist.Sphere

/-!
# Convex subsets of the sphere and the partition space `P_i` (Section 2.3)

A point `p ∈ P_i = (𝕊ⁿ)^{2^i - 1}` assigns a unit vector (an oriented hyperplane) to each
internal node of the rooted binary tree of depth `i`; nodes are encoded as lists of booleans
(the path from the root).  The piece of the partition attached to a leaf `w` (a list of `i`
booleans) is obtained by following the path from the root to `w`: at the node `pre` one keeps
the open hemisphere `⟪p pre, x⟫ > 0` for the left edge (`false`) and `⟪p pre, x⟫ < 0` for the
right edge (`true`).

We prove that the `2^i` pieces are open, pairwise disjoint, convex in the sense of the paper
(for `i ≥ 1`), and that they cover the sphere up to a null set, so that their volumes add up to
the volume of the sphere.
-/

@[expose] public section

noncomputable section

namespace Waist

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace Pointwise

variable {n : ℕ}

/-- The cone `{t x | t > 0, x ∈ S}` over a subset of the sphere. -/
def cone (S : Set (Sph n)) : Set (E n) :=
  {y | ∃ t : ℝ, 0 < t ∧ ∃ x ∈ S, y = t • (x : E n)}

/-- A subset of the sphere is *convex* if it is contained in a (closed) hemisphere and the cone
over it is convex. -/
def SphConvex (S : Set (Sph n)) : Prop :=
  (∃ v : Sph n, ∀ x ∈ S, 0 ≤ ⟪(v : E n), (x : E n)⟫) ∧ Convex ℝ (cone S)

/-- The space `P_i` of `i`-step oriented partitions: one unit vector for each internal node of
the rooted binary tree of depth `i` (nodes = lists of booleans of length `< i`). -/
abbrev PartitionSpace (n i : ℕ) := {l : List Bool // l.length < i} → Sph n

/-- The open side of an oriented hyperplane: `false` ↦ positive side, `true` ↦ negative side. -/
def side (b : Bool) (t : ℝ) : Prop := if b then t < 0 else 0 < t

/-- The (homogeneous) region of `ℝ^{n+1}` cut out along the path `w` starting at node `pre`,
for an assignment `q` of vectors to all nodes. -/
def pieceE (q : List Bool → E n) : List Bool → List Bool → Set (E n)
  | _, [] => univ
  | pre, b :: w => {y | side b ⟪q pre, y⟫} ∩ pieceE q (pre ++ [b]) w

/-- Extension of `p ∈ P_i` to all nodes (nodes of depth `≥ i` are never used). -/
def PartitionSpace.ext {i : ℕ} (p : PartitionSpace n i) (l : List Bool) : E n :=
  if h : l.length < i then (p ⟨l, h⟩ : E n) else 0

/-- The piece of the partition defined by `p ∈ P_i` attached to the leaf `w`. -/
def piece {i : ℕ} (p : PartitionSpace n i) (w : List Bool) : Set (Sph n) :=
  Subtype.val ⁻¹' pieceE p.ext [] w

theorem isOpen_side_set (b : Bool) (v : E n) : IsOpen {y : E n | side b ⟪v, y⟫} := by
  cases b
  · exact isOpen_lt continuous_const (continuous_const.inner continuous_id)
  · exact isOpen_lt (continuous_const.inner continuous_id) continuous_const

theorem convex_side_set (b : Bool) (v : E n) : Convex ℝ {y : E n | side b ⟪v, y⟫} := by
  cases b
  · simpa [side] using convex_halfSpace_gt (f := fun y : E n => ⟪v, y⟫)
      ⟨fun x y => inner_add_right _ _ _, fun c x => real_inner_smul_right _ _ _⟩ 0
  · simpa [side] using convex_halfSpace_lt (f := fun y : E n => ⟪v, y⟫)
      ⟨fun x y => inner_add_right _ _ _, fun c x => real_inner_smul_right _ _ _⟩ 0

theorem side_smul {b : Bool} {t s : ℝ} (ht : 0 < t) : side b (t * s) ↔ side b s := by
  cases b <;> simp [side, mul_pos_iff_of_pos_left ht, mul_neg_iff, ht, not_lt_of_gt ht]

theorem isOpen_pieceE (q : List Bool → E n) (pre w : List Bool) : IsOpen (pieceE q pre w) := by
  induction w generalizing pre with
  | nil => exact isOpen_univ
  | cons b w ih => exact (isOpen_side_set b _).inter (ih _)

theorem convex_pieceE (q : List Bool → E n) (pre w : List Bool) :
    Convex ℝ (pieceE q pre w) := by
  induction w generalizing pre with
  | nil => exact convex_univ
  | cons b w ih => exact (convex_side_set b _).inter (ih _)

theorem smul_mem_pieceE_iff (q : List Bool → E n) (pre w : List Bool) {t : ℝ} (ht : 0 < t)
    (y : E n) : t • y ∈ pieceE q pre w ↔ y ∈ pieceE q pre w := by
  induction w generalizing pre with
  | nil => simp [pieceE]
  | cons b w ih =>
    simp only [pieceE, mem_inter_iff, mem_setOf_eq, real_inner_smul_right, ih]
    rw [side_smul ht]

/-- Pieces attached to different leaves of the same depth are disjoint. -/
theorem disjoint_pieceE (q : List Bool → E n) (pre : List Bool) :
    ∀ w w' : List Bool, w.length = w'.length → w ≠ w' →
      Disjoint (pieceE q pre w) (pieceE q pre w') := by
  intro w
  induction w generalizing pre with
  | nil => intro w' h hne; cases w' with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at h
  | cons b w ih =>
    intro w' h hne
    cases w' with
    | nil => simp at h
    | cons b' w' =>
      simp only [List.length_cons, add_left_inj] at h
      by_cases hb : b = b'
      · subst hb
        have hw : w ≠ w' := fun hw => hne (by rw [hw])
        exact Disjoint.mono inter_subset_right inter_subset_right (ih (pre ++ [b]) w' h hw)
      · rw [Set.disjoint_left]
        rintro y ⟨hy1, -⟩ ⟨hy2, -⟩
        simp only [mem_setOf_eq] at hy1 hy2
        cases b <;> cases b' <;> simp_all [side] <;> linarith

/-- Points off all the cutting hyperplanes lie in some piece. -/
theorem exists_mem_pieceE (q : List Bool → E n) (y : E n) :
    ∀ (m : ℕ) (pre : List Bool), (∀ u : List Bool, u.length < m → ⟪q (pre ++ u), y⟫ ≠ 0) →
      ∃ w : List Bool, w.length = m ∧ y ∈ pieceE q pre w := by
  intro m
  induction m with
  | zero => intro pre _; exact ⟨[], rfl, mem_univ _⟩
  | succ m ih =>
    intro pre hy
    have h0 : ⟪q pre, y⟫ ≠ 0 := by simpa using hy [] (by simp)
    set b : Bool := decide (⟪q pre, y⟫ < 0) with hb
    obtain ⟨w, hw, hyw⟩ := ih (pre ++ [b]) (fun u hu => by
      simpa [List.append_assoc] using hy (b :: u) (by simp; omega))
    refine ⟨b :: w, by simp [hw], ?_, hyw⟩
    simp only [mem_setOf_eq, side]
    by_cases hlt : ⟪q pre, y⟫ < 0
    · simp [hb, hlt]
    · have : 0 < ⟪q pre, y⟫ := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm h0)
      simp [hb, hlt, this]

theorem isOpen_piece {i : ℕ} (p : PartitionSpace n i) (w : List Bool) : IsOpen (piece p w) :=
  (isOpen_pieceE _ _ _).preimage continuous_subtype_val

theorem disjoint_piece {i : ℕ} (p : PartitionSpace n i) {w w' : List Bool}
    (h : w.length = w'.length) (hne : w ≠ w') : Disjoint (piece p w) (piece p w') :=
  (disjoint_pieceE _ [] w w' h hne).preimage _

theorem cone_preimage_pieceE (q : List Bool → E n) (b : Bool) (w : List Bool) :
    cone (Subtype.val ⁻¹' pieceE q [] (b :: w) : Set (Sph n)) = pieceE q [] (b :: w) := by
  ext y
  constructor
  · rintro ⟨t, ht, x, hx, rfl⟩
    exact (smul_mem_pieceE_iff q [] (b :: w) ht _).2 hx
  · intro hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      have := hy.1
      cases b <;> simp [side] at this
    have hn : 0 < ‖y‖ := norm_pos_iff.2 hy0
    refine ⟨‖y‖, hn, ⟨‖y‖⁻¹ • y, ?_⟩, ?_, ?_⟩
    · simp [norm_smul, hn.ne']
    · show ‖y‖⁻¹ • y ∈ pieceE q [] (b :: w)
      exact (smul_mem_pieceE_iff q [] (b :: w) (inv_pos.2 hn) y).2 hy
    · simp [smul_smul, hn.ne']

/-- For `i ≥ 1`, every piece attached to a leaf (of any depth `≥ 1`) is convex in the sense of
the paper. -/
theorem sphConvex_piece {i : ℕ} (hi : 0 < i) (p : PartitionSpace n i) {w : List Bool}
    (hw : w ≠ []) : SphConvex (piece p w) := by
  obtain ⟨b, w, rfl⟩ := List.exists_cons_of_ne_nil hw
  set v : Sph n := p ⟨[], hi⟩
  have hext : p.ext [] = (v : E n) := by simp [PartitionSpace.ext, hi, v]
  refine ⟨?_, ?_⟩
  · cases b
    · refine ⟨v, fun x hx => ?_⟩
      have := hx.1
      simp only [mem_setOf_eq, side, hext] at this
      exact this.le
    · refine ⟨-v, fun x hx => ?_⟩
      have := hx.1
      simp [side, hext] at this
      show 0 ≤ ⟪-(v : E n), (x : E n)⟫
      rw [inner_neg_left]; linarith
  · unfold piece
    rw [cone_preimage_pieceE]
    exact convex_pieceE _ _ _

/-- A cutting hyperplane through the origin meets the sphere in a null set. -/
theorem sphereMeasure_hyperplane_eq_zero (v : E n) (hv : v ≠ 0) :
    sphereMeasure n {x : Sph n | ⟪v, (x : E n)⟫ = 0} = 0 := by
  have hmeas : MeasurableSet {x : Sph n | ⟪v, (x : E n)⟫ = 0} :=
    (isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const).measurableSet
  unfold sphereMeasure
  rw [Measure.toSphere_apply' _ hmeas]
  have hsub : Ioo (0 : ℝ) 1 • (Subtype.val '' {x : Sph n | ⟪v, (x : E n)⟫ = 0}) ⊆
      ((LinearMap.ker (innerₛₗ ℝ v) : Submodule ℝ (E n)) : Set (E n)) := by
    rintro _ ⟨t, -, _, ⟨x, hx, rfl⟩, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, innerₛₗ_apply_apply]
    rw [real_inner_smul_right, hx.out, mul_zero]
  have hne : (LinearMap.ker (innerₛₗ ℝ v) : Submodule ℝ (E n)) ≠ ⊤ := by
    intro h
    have : v ∈ LinearMap.ker (innerₛₗ ℝ v) := h ▸ Submodule.mem_top
    simp only [LinearMap.mem_ker, innerₛₗ_apply_apply, real_inner_self_eq_norm_sq] at this
    exact hv (norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 this))
  rw [measure_mono_null hsub (Measure.addHaar_submodule _ _ hne), mul_zero]

/-- The leaves of the tree of depth `i`, as lists. -/
def leaves (i : ℕ) : Finset (List Bool) :=
  (Finset.univ : Finset (Fin i → Bool)).image List.ofFn

theorem mem_leaves {i : ℕ} {w : List Bool} : w ∈ leaves i ↔ w.length = i := by
  constructor
  · simp only [leaves, Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨f, rfl⟩; simp
  · intro h
    simp only [leaves, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun j => w.get (Fin.cast h.symm j), by subst h; simp⟩

theorem card_leaves (i : ℕ) : (leaves i).card = 2 ^ i := by
  rw [leaves, Finset.card_image_of_injective _ List.ofFn_injective]
  simp

/-- **The pieces of `p ∈ P_i` form a partition of the sphere up to a null set**: the volumes of
the `2^i` pieces add up to the volume of the sphere. -/
theorem sum_sphereMeasure_piece {i : ℕ} (p : PartitionSpace n i) :
    ∑ w ∈ leaves i, sphereMeasure n (piece p w) = sphereMeasure n univ := by
  have hdisj : (leaves i : Set (List Bool)).PairwiseDisjoint (piece p) := by
    intro w hw w' hw' hne
    exact disjoint_piece p ((mem_leaves.1 hw).trans (mem_leaves.1 hw').symm) hne
  rw [← measure_biUnion_finset hdisj (fun w _ => (isOpen_piece p w).measurableSet)]
  refine le_antisymm (measure_mono (subset_univ _)) ?_
  -- the complement of the union of the pieces lies in the union of the hyperplanes
  set N : Set (Sph n) := ⋃ l : {l : List Bool // l.length < i},
    {x : Sph n | ⟪(p l : E n), (x : E n)⟫ = 0}
  have hN : sphereMeasure n N = 0 := by
    refine measure_iUnion_null fun l => sphereMeasure_hyperplane_eq_zero _ (coe_sph_ne_zero _)
  have hcov : (univ : Set (Sph n)) ⊆ (⋃ w ∈ leaves i, piece p w) ∪ N := by
    intro x _
    by_cases hx : x ∈ N
    · exact Or.inr hx
    · left
      simp only [N, mem_iUnion, mem_setOf_eq, not_exists] at hx
      obtain ⟨w, hw, hxw⟩ := exists_mem_pieceE p.ext (x : E n) i [] (fun u hu => by
        simp only [List.nil_append, PartitionSpace.ext, hu, dite_true]
        exact hx ⟨u, hu⟩)
      exact mem_biUnion (mem_leaves.2 hw) hxw
  calc sphereMeasure n univ ≤ sphereMeasure n ((⋃ w ∈ leaves i, piece p w) ∪ N) :=
        measure_mono hcov
    _ ≤ sphereMeasure n (⋃ w ∈ leaves i, piece p w) + sphereMeasure n N := measure_union_le _ _
    _ = sphereMeasure n (⋃ w ∈ leaves i, piece p w) := by rw [hN, add_zero]

end Waist
