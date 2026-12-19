module

public import RequestProject.Waist.Main

/-!
# Theorems 3 and 4 of the paper fail for `k = n`

The paper states Theorem 3 (Gromov–Borsuk–Ulam) and Theorem 4 (pancake partitions) for
`k ≤ n`.  For `k = n` the dimension count fails: every cut has `n` degrees of freedom, but must
satisfy `1` volume condition and `k = n` center conditions.  Here is an explicit
counterexample for `n = k = 1`, valid for every depth `i ≥ 2`.

* The center map `ctrMap` sends a set `S ⊆ 𝕊¹` to the point of angle `m(S)` on the circle, where
  `m(S) = sup_{x ∈ S} x₀` (`supFst`).  This is continuous for the Hausdorff distance (`m` is
  `1`-Lipschitz), so it is a center map in the sense of the paper (the paper explicitly allows the
  center to lie outside the set).
* The map is `f(x) = x₁`, so `f(ctrMap S) = sin (m S)`, and `sin` is injective on `[-1, 1]`.
* If all `2^i` pieces had equal volume and the same value of `f ∘ ctrMap`, all values `m(piece)`
  would be equal; since the pieces cover the circle up to a null set, the common value is `1`, so
  the point `e₀ = (1, 0)` lies in the closure of every piece.  This forces the root normal and the
  normal at the node `[false]` to be orthogonal to `e₀`, hence equal up to sign, and then one of
  the pieces below `[false]` is empty — contradicting the volume condition.

Consequently Theorems 3 and 4, as stated in the paper (with
`k ≤ n`), are false; see `not_gromov_borsuk_ulam` and `not_pancake_partition`.
-/

@[expose] public section

noncomputable section

namespace Waist

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal

/-- `e₀ = (1, 0)`. -/
def ce0 : E 1 := EuclideanSpace.single 0 1

/-- `e₁ = (0, 1)`. -/
def ce1 : E 1 := EuclideanSpace.single 1 1

/-- `m(S) = sup_{x ∈ S} x₀`. -/
def supFst (S : Set (Sph 1)) : ℝ := sSup ((fun x : Sph 1 => ⟪ce0, (x : E 1)⟫) '' S)

theorem norm_ce0 : ‖ce0‖ = 1 := by simp [ce0]

theorem inner_ce0_le_one (x : Sph 1) : ⟪ce0, (x : E 1)⟫ ≤ 1 := by
  have := real_inner_le_norm ce0 (x : E 1)
  rwa [norm_ce0, norm_coe_sph, one_mul] at this

theorem neg_one_le_inner_ce0 (x : Sph 1) : -1 ≤ ⟪ce0, (x : E 1)⟫ := by
  have := abs_real_inner_le_norm ce0 (x : E 1)
  rw [norm_ce0, norm_coe_sph, one_mul] at this
  linarith [neg_abs_le ⟪ce0, (x : E 1)⟫]

theorem bddAbove_supFst (S : Set (Sph 1)) :
    BddAbove ((fun x : Sph 1 => ⟪ce0, (x : E 1)⟫) '' S) :=
  ⟨1, by rintro _ ⟨x, -, rfl⟩; exact inner_ce0_le_one x⟩

theorem le_supFst {S : Set (Sph 1)} {x : Sph 1} (hx : x ∈ S) : ⟪ce0, (x : E 1)⟫ ≤ supFst S :=
  le_csSup (bddAbove_supFst S) ⟨x, hx, rfl⟩

theorem supFst_le_one {S : Set (Sph 1)} (hS : S.Nonempty) : supFst S ≤ 1 :=
  csSup_le (hS.image _) (by rintro _ ⟨x, -, rfl⟩; exact inner_ce0_le_one x)

theorem neg_one_le_supFst {S : Set (Sph 1)} (hS : S.Nonempty) : -1 ≤ supFst S := by
  obtain ⟨x, hx⟩ := hS
  exact (neg_one_le_inner_ce0 x).trans (le_supFst hx)

/-- `m` is `1`-Lipschitz for the Hausdorff distance. -/
theorem supFst_le_of_hausdorffDist_lt {S T : Set (Sph 1)} (hS : S.Nonempty) (hT : T.Nonempty)
    {δ : ℝ} (h : hausdorffDist (Subtype.val '' S : Set (E 1)) (Subtype.val '' T) < δ) :
    supFst S ≤ supFst T + δ := by
  have hfin : hausdorffEDist (Subtype.val '' S : Set (E 1)) (Subtype.val '' T) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (hS.image _) (hT.image _)
      (isBounded_sphere.subset (by rintro _ ⟨x, -, rfl⟩; exact x.2))
      (isBounded_sphere.subset (by rintro _ ⟨x, -, rfl⟩; exact x.2))
  refine csSup_le (hS.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, ⟨y', hy', rfl⟩, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt (mem_image_of_mem _ hx) h hfin
  have h1 : ⟪ce0, (x : E 1)⟫ - ⟪ce0, (y' : E 1)⟫ ≤ dist (x : E 1) (y' : E 1) := by
    rw [← inner_sub_right, dist_eq_norm]
    have := real_inner_le_norm ce0 ((x : E 1) - y')
    rwa [norm_ce0, one_mul] at this
  have h2 := le_supFst hy'
  linarith

/-- The point of angle `t` on the circle. -/
def circlePt (t : ℝ) : Sph 1 :=
  ⟨Real.cos t • ce0 + Real.sin t • ce1, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [ce0, ce1]⟩

theorem continuous_circlePt : Continuous circlePt := by
  apply Continuous.subtype_mk
  fun_prop

theorem inner_ce1_circlePt (t : ℝ) : ⟪ce1, (circlePt t : E 1)⟫ = Real.sin t := by
  simp [circlePt, ce0, ce1, inner_add_right, inner_smul_right, EuclideanSpace.inner_single_left]

/-- The center map of the counterexample. -/
def ctrMap : CenterMap 1 where
  toFun S := circlePt (supFst S)
  continuous_hausdorff := by
    intro S _ _ hS η hη
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuous_iff.1 continuous_circlePt (supFst S) η hη
    refine ⟨δ / 2, by positivity, fun T _ _ hT hST => ?_⟩
    have h1 := supFst_le_of_hausdorffDist_lt hS hT hST
    have h2 := supFst_le_of_hausdorffDist_lt hT hS (by rwa [hausdorffDist_comm])
    rw [dist_comm]
    refine hδ' _ ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- The map of the counterexample: `f(x) = x₁`. -/
def ctrFun : C(Sph 1, EuclideanSpace ℝ (Fin 1)) :=
  ⟨fun x => ⟪ce1, (x : E 1)⟫ • EuclideanSpace.single 0 1, by fun_prop⟩

theorem supFst_eq_of_ctrFun_eq {S T : Set (Sph 1)} (hS : S.Nonempty) (hT : T.Nonempty)
    (h : ctrFun (ctrMap.toFun S) = ctrFun (ctrMap.toFun T)) : supFst S = supFst T := by
  have h' : Real.sin (supFst S) = Real.sin (supFst T) := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
    simpa [ctrFun, ctrMap, inner_ce1_circlePt] using this
  have hpi : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  refine Real.injOn_sin ⟨?_, ?_⟩ ⟨?_, ?_⟩ h'
  · linarith [neg_one_le_supFst hS]
  · linarith [supFst_le_one hS]
  · linarith [neg_one_le_supFst hT]
  · linarith [supFst_le_one hT]

theorem isOpenPosMeasure_sphereMeasure (n : ℕ) : (sphereMeasure n).IsOpenPosMeasure := by
  unfold sphereMeasure; infer_instance

/-- If `m(S) = 1`, then `e₀` lies in the closure of `S`. -/
theorem ce0_mem_closure {S : Set (Sph 1)} (hS : S.Nonempty) (h : supFst S = 1) :
    ce0 ∈ closure (Subtype.val '' S : Set (E 1)) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hlt : 1 - ε ^ 2 / 2 < supFst S := by rw [h]; linarith [pow_pos hε 2]
  obtain ⟨_, ⟨x, hx, rfl⟩, hxlt⟩ := exists_lt_of_lt_csSup (hS.image _) hlt
  refine ⟨x, mem_image_of_mem _ hx, ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖ce0 - (x : E 1)‖ ^ 2 < ε ^ 2 := by
    rw [norm_sub_sq_real, norm_ce0, norm_coe_sph]
    linarith
  nlinarith [norm_nonneg (ce0 - (x : E 1))]

/-- A closed half-plane condition holding on `S` passes to `e₀` if `e₀ ∈ closure S`. -/
theorem le_inner_ce0_of_closure {S : Set (Sph 1)} (h : ce0 ∈ closure (Subtype.val '' S : Set (E 1)))
    (v : E 1) (hv : ∀ x ∈ S, 0 < ⟪v, (x : E 1)⟫) : 0 ≤ ⟪v, ce0⟫ := by
  have : closure (Subtype.val '' S : Set (E 1)) ⊆ {y | 0 ≤ ⟪v, y⟫} :=
    closure_minimal (by rintro _ ⟨x, hx, rfl⟩; exact (hv x hx).le)
      (isClosed_le continuous_const (continuous_const.inner continuous_id))
  exact this h

/-- The sign condition at depth `j` along a leaf `w` passes to `e₀`. -/
theorem side_ce0 {i : ℕ} (p : PartitionSpace 1 i) {w : List Bool}
    (hcl : ce0 ∈ closure (Subtype.val '' piece p w : Set (E 1))) (j : ℕ) (hj : j < w.length) :
    (w[j] = false → 0 ≤ ⟪p.ext (w.take j), ce0⟫) ∧ (w[j] = true → ⟪p.ext (w.take j), ce0⟫ ≤ 0) := by
  have hmem : ∀ x ∈ piece p w, side w[j] ⟪p.ext (w.take j), (x : E 1)⟫ := by
    intro x hx
    have := (mem_pieceE_iff p.ext (x : E 1) w []).1 hx j hj
    simpa using this
  constructor
  · intro hb
    refine le_inner_ce0_of_closure hcl _ fun x hx => ?_
    have := hmem x hx
    rwa [hb, side, if_neg (by simp)] at this
  · intro hb
    have := le_inner_ce0_of_closure hcl (-p.ext (w.take j)) fun x hx => by
      have := hmem x hx
      rw [hb, side, if_pos rfl] at this
      rw [inner_neg_left]; linarith
    rw [inner_neg_left] at this; linarith

theorem ext_norm {i : ℕ} (p : PartitionSpace 1 i) {l : List Bool} (hl : l.length < i) :
    ‖p.ext l‖ = 1 := by
  simp [PartitionSpace.ext, hl]

/-- Two unit vectors of `ℝ²` orthogonal to `e₀` are equal up to sign. -/
theorem eq_or_eq_neg_of_orth {a b : E 1} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ha0 : ⟪a, ce0⟫ = 0)
    (hb0 : ⟪b, ce0⟫ = 0) : b = a ∨ b = -a := by
  have ha0' : a 0 = 0 := by simpa [ce0, EuclideanSpace.inner_single_right] using ha0
  have hb0' : b 0 = 0 := by simpa [ce0, EuclideanSpace.inner_single_right] using hb0
  have hna : a 0 ^ 2 + a 1 ^ 2 = 1 := by
    have := congrArg (· ^ 2) ha
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] at this
    rw [Real.sq_sqrt (by positivity)] at this
    simpa using this
  have hnb : b 0 ^ 2 + b 1 ^ 2 = 1 := by
    have := congrArg (· ^ 2) hb
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] at this
    rw [Real.sq_sqrt (by positivity)] at this
    simpa using this
  have h1 : b 1 ^ 2 = a 1 ^ 2 := by rw [ha0'] at hna; rw [hb0'] at hnb; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
  · left; ext k; fin_cases k
    · simp [ha0', hb0']
    · simpa using h
  · right; ext k; fin_cases k
    · simp [ha0', hb0']
    · simpa using h

/-- **Key lemma.**  For `i ≥ 2`, no partition `p ∈ P_i` of `𝕊¹` into `2^i` pieces of equal
volume has the same value of `m` on all pieces. -/
theorem no_equal_supFst_partition {i : ℕ} (hi : 2 ≤ i) (p : PartitionSpace 1 i)
    (hvol : ∀ w ∈ leaves i, sphereMeasure 1 (piece p w) = sphereMeasure 1 univ / 2 ^ i)
    (m : ℝ) (hm : ∀ w ∈ leaves i, supFst (piece p w) = m) : False := by
  haveI := isOpenPosMeasure_sphereMeasure 1
  -- all pieces are nonempty
  have hne : ∀ w ∈ leaves i, (piece p w).Nonempty := by
    intro w hw
    apply nonempty_of_measure_ne_zero (μ := sphereMeasure 1)
    rw [hvol w hw]
    exact (ENNReal.div_pos_iff.2 ⟨sphereMeasure_univ_ne_zero, by simp⟩).ne'
  have hw₀l : List.replicate i false ∈ leaves i := mem_leaves.2 (by simp)
  -- the common value is `1`
  have hm1 : m = 1 := by
    have hle : m ≤ 1 := hm _ hw₀l ▸ supFst_le_one (hne _ hw₀l)
    by_contra hne1
    have hlt : m < 1 := lt_of_le_of_ne hle hne1
    set U : Set (Sph 1) := {x | m < ⟪ce0, (x : E 1)⟫} with hU
    have hUo : IsOpen U := isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)
    have hUne : U.Nonempty := ⟨basePoint 1, by
      simp only [hU, mem_setOf_eq, basePoint, ce0]; simpa using hlt⟩
    have hUpos : sphereMeasure 1 U ≠ 0 := (hUo.measure_pos _ hUne).ne'
    have hsub : (⋃ w ∈ leaves i, piece p w) ⊆ Uᶜ := by
      intro x hx
      simp only [mem_iUnion] at hx
      obtain ⟨w, hw, hxw⟩ := hx
      simp only [hU, mem_compl_iff, mem_setOf_eq, not_lt]
      exact (le_supFst hxw).trans (hm w hw).le
    have hdisj : (leaves i : Set (List Bool)).PairwiseDisjoint (piece p) := by
      intro w hw w' hw' hne'
      exact disjoint_piece p ((mem_leaves.1 hw).trans (mem_leaves.1 hw').symm) hne'
    have hsum : sphereMeasure 1 (⋃ w ∈ leaves i, piece p w) = sphereMeasure 1 univ := by
      rw [measure_biUnion_finset hdisj (fun w _ => (isOpen_piece p w).measurableSet)]
      exact sum_sphereMeasure_piece p
    have hc := measure_mono (μ := sphereMeasure 1) hsub
    rw [hsum, measure_compl hUo.measurableSet (measure_ne_top _ _)] at hc
    exact absurd hc (not_le.2 (ENNReal.sub_lt_self (measure_ne_top _ _)
      sphereMeasure_univ_ne_zero hUpos))
  -- `e₀` lies in the closure of every piece
  have hcl : ∀ w ∈ leaves i, ce0 ∈ closure (Subtype.val '' piece p w : Set (E 1)) :=
    fun w hw => ce0_mem_closure (hne w hw) ((hm w hw).trans hm1)
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  -- the root normal is orthogonal to `e₀`
  have hroot : ⟪p.ext [], ce0⟫ = 0 := by
    have hl0 : (false :: List.replicate (j + 1) false) ∈ leaves (j + 2) :=
      mem_leaves.2 (by simp)
    have hl1 : (true :: List.replicate (j + 1) false) ∈ leaves (j + 2) :=
      mem_leaves.2 (by simp)
    have h0 := (side_ce0 p (hcl _ hl0) 0 (by simp)).1 rfl
    have h1 := (side_ce0 p (hcl _ hl1) 0 (by simp)).2 rfl
    simp only [List.take_zero] at h0 h1
    linarith
  -- the normal at `[false]` is orthogonal to `e₀`
  have hleft : ⟪p.ext [false], ce0⟫ = 0 := by
    have hl0 : (false :: false :: List.replicate j false) ∈ leaves (j + 2) :=
      mem_leaves.2 (by simp)
    have hl1 : (false :: true :: List.replicate j false) ∈ leaves (j + 2) :=
      mem_leaves.2 (by simp)
    have h0 := (side_ce0 p (hcl _ hl0) 1 (by simp)).1 rfl
    have h1 := (side_ce0 p (hcl _ hl1) 1 (by simp)).2 rfl
    simp only [List.take_succ_cons, List.take_zero] at h0 h1
    linarith
  have hroot1 : ‖p.ext []‖ = 1 := ext_norm p (by simp)
  have hleft1 : ‖p.ext [false]‖ = 1 := ext_norm p (by simp)
  -- one of the two pieces below `[false]` is empty
  set c : Bool := decide (p.ext [false] = p.ext []) with hc
  set w₃ : List Bool := false :: c :: List.replicate j false
  have hw₃l : w₃ ∈ leaves (j + 2) := mem_leaves.2 (by simp [w₃])
  obtain ⟨x, hx⟩ := hne w₃ hw₃l
  have hx' := (mem_pieceE_iff p.ext (x : E 1) w₃ []).1 hx
  have hx0 := hx' 0 (by simp [w₃])
  have hx1 := hx' 1 (by simp [w₃])
  simp only [w₃, List.nil_append, List.take_zero, List.take_succ_cons,
    List.getElem_cons_zero, List.getElem_cons_succ] at hx0 hx1
  simp only [side, Bool.false_eq_true, if_false] at hx0
  rcases eq_or_eq_neg_of_orth hroot1 hleft1 hroot hleft with h | h
  · have hct : c = true := by simp [hc, h]
    rw [hct, side, if_pos rfl, h] at hx1
    linarith
  · have hcf : c = false := by
      simp only [hc, decide_eq_false_iff_not, h]
      intro h'
      have : p.ext [] = 0 := by
        have := congrArg (· + p.ext []) h'
        simp only [neg_add_cancel] at this
        have h2 : (2 : ℝ) • p.ext [] = 0 := by rw [two_smul]; exact this.symm
        simpa using h2
      rw [this, norm_zero] at hroot1
      exact zero_ne_one hroot1
    rw [hcf, side, if_neg (by simp), h, inner_neg_left] at hx1
    linarith

/-- **Theorem 3 of the paper is false for `k = n`.**  For `n = k = 1`, `i = 2`, the map
`ctrFun` and the center map `ctrMap`, no partition into four pieces of equal volume has all
centers in one fibre.  Hence the statement of `gromov_borsuk_ulam` (with `k ≤ n`) does not
hold. -/
theorem not_gromov_borsuk_ulam :
    ¬ ∀ (n k : ℕ), k ≤ n → ∀ (f : C(Sph n, EuclideanSpace ℝ (Fin k))) (c : CenterMap n) (i : ℕ),
      ∃ p : PartitionSpace n i,
        (∀ w ∈ leaves i, sphereMeasure n (piece p w) = sphereMeasure n univ / 2 ^ i) ∧
        ∃ z, ∀ w ∈ leaves i, f (c.toFun (piece p w)) = z := by
  intro H
  obtain ⟨p, hvol, z, hz⟩ := H 1 1 le_rfl ctrFun ctrMap 2
  have hne : ∀ w ∈ leaves 2, (piece p w).Nonempty := by
    intro w hw
    haveI := isOpenPosMeasure_sphereMeasure 1
    apply nonempty_of_measure_ne_zero (μ := sphereMeasure 1)
    rw [hvol w hw]
    exact (ENNReal.div_pos_iff.2 ⟨sphereMeasure_univ_ne_zero, by simp⟩).ne'
  have hw₀ : [false, false] ∈ leaves 2 := mem_leaves.2 rfl
  refine no_equal_supFst_partition le_rfl p hvol (supFst (piece p [false, false])) fun w hw => ?_
  exact supFst_eq_of_ctrFun_eq (hne w hw) (hne _ hw₀) ((hz w hw).trans (hz _ hw₀).symm)

/-- **Theorem 4 of the paper is false for `k = n`.**  For `n = k = 1`, every depth `i ≥ 2`
already fails the conditions "same image of the centers" and "equal volumes", whatever `ε`. -/
theorem not_pancake_partition :
    ¬ ∀ (n k : ℕ), k ≤ n → ∀ (f : C(Sph n, EuclideanSpace ℝ (Fin k))) (c : CenterMap n) (ε : ℝ),
      0 < ε → ∃ i₀ : ℕ, ∀ i ≥ i₀, ∃ p : PartitionSpace n i,
        (∀ w ∈ leaves i, IsPancake k ε (piece p w)) ∧
        (∃ z, ∀ w ∈ leaves i, f (c.toFun (piece p w)) = z) ∧
        (∀ w ∈ leaves i, sphereMeasure n (piece p w) = sphereMeasure n univ / 2 ^ i) := by
  intro H
  obtain ⟨i₀, hi₀⟩ := H 1 1 le_rfl ctrFun ctrMap 1 one_pos
  set i := max i₀ 2
  obtain ⟨p, -, ⟨z, hz⟩, hvol⟩ := hi₀ i (le_max_left _ _)
  have hi : 2 ≤ i := le_max_right _ _
  have hne : ∀ w ∈ leaves i, (piece p w).Nonempty := by
    intro w hw
    haveI := isOpenPosMeasure_sphereMeasure 1
    apply nonempty_of_measure_ne_zero (μ := sphereMeasure 1)
    rw [hvol w hw]
    exact (ENNReal.div_pos_iff.2 ⟨sphereMeasure_univ_ne_zero, by simp⟩).ne'
  have hw₀ : List.replicate i false ∈ leaves i := mem_leaves.2 (by simp)
  refine no_equal_supFst_partition hi p hvol (supFst (piece p (List.replicate i false)))
    fun w hw => ?_
  exact supFst_eq_of_ctrFun_eq (hne w hw) (hne _ hw₀) ((hz w hw).trans (hz _ hw₀).symm)

end Waist
