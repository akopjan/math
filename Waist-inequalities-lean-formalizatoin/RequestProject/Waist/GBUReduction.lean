module

public import RequestProject.Waist.KlartagSphere
public import RequestProject.Waist.ThinPiece

/-!
# Theorem 3 (corrected) from the tree Borsuk–Ulam theorem

The pieces of a partition depend continuously, in the Hausdorff metric, on the configuration as
long as they are nonempty (`eventually_hausdorffDist_piece_lt`).  Hence a center map that is
continuous for the Hausdorff distance gives continuous functions of the configuration, and
Theorem 3 of the paper (for `k < n`) follows from the tree Borsuk–Ulam theorem applied with the
`ℝ^{k+1}`-valued test function `P ↦ (vol P, f(c(P)))`, all normals being taken in one
`(k+2)`-dimensional subspace (`gromov_borsuk_ulam_of_tree`).
-/

@[expose] public section

noncomputable section

namespace Waist

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

/-- The sign attached to a letter of a path. -/
def sgnB (b : Bool) : ℝ := if b then -1 else 1

theorem side_iff_sgnB (b : Bool) (t : ℝ) : side b t ↔ 0 < sgnB b * t := by
  cases b <;> simp [side, sgnB]

theorem abs_sgnB (b : Bool) : |sgnB b| = 1 := by cases b <;> simp [sgnB]

/-- The signed margin of `y` with respect to the `j`-th cut along the path `w`. -/
def margin {i : ℕ} (p : PartitionSpace n i) (w : List Bool) (j : ℕ) (y : E n) : ℝ :=
  sgnB (w.getD j false) * ⟪p.ext (w.take j), y⟫

theorem mem_piece_iff_margin {i : ℕ} (p : PartitionSpace n i) (w : List Bool) (y : Sph n) :
    y ∈ piece p w ↔ ∀ j < w.length, 0 < margin p w j (y : E n) := by
  unfold piece
  rw [mem_preimage, mem_pieceE_iff]
  simp only [List.nil_append]
  refine forall₂_congr fun j hj => ?_
  rw [side_iff_sgnB, margin, List.getD_eq_getElem _ _ hj]

theorem margin_add_smul {i : ℕ} (p : PartitionSpace n i) (w : List Bool) (j : ℕ) (a b : ℝ)
    (x z : E n) : margin p w j (a • x + b • z) = a * margin p w j x + b * margin p w j z := by
  simp only [margin, inner_add_right, real_inner_smul_right]; ring

theorem continuous_ext_apply {i : ℕ} (l : List Bool) :
    Continuous fun p : PartitionSpace n i => p.ext l := by
  unfold PartitionSpace.ext
  by_cases h : l.length < i
  · simp only [h, dite_true]
    exact continuous_subtype_val.comp (continuous_apply _)
  · simp only [h, dite_false]
    exact continuous_const

theorem exists_pos_le_of_pos (L : ℕ) (g : ℕ → ℝ) (h : ∀ j < L, 0 < g j) :
    ∃ m > 0, ∀ j < L, m ≤ g j := by
  induction L with
  | zero => exact ⟨1, one_pos, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ L ih =>
    obtain ⟨m, hm, hmL⟩ := ih fun j hj => h j (by omega)
    refine ⟨min m (g L), lt_min hm (h L (by omega)), fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact (min_le_left _ _).trans (hmL j hj)
    · exact min_le_right _ _

/-- Points almost satisfying the cutting inequalities are close to the piece, provided the piece
contains a point satisfying them with a margin. -/
theorem exists_near_piece {i : ℕ} (p : PartitionSpace n i) (w : List Bool) {z0 x : Sph n}
    {m θ s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 4) (hθ0 : 0 ≤ θ) (hθ : θ < s * m)
    (hz : ∀ j < w.length, m ≤ margin p w j (z0 : E n))
    (hx : ∀ j < w.length, -θ ≤ margin p w j (x : E n)) :
    ∃ y ∈ piece p w, dist x y ≤ 4 * s := by
  set v : E n := (1 - s) • (x : E n) + s • (z0 : E n) with hv_def
  have hxv : ‖v - x‖ ≤ 2 * s := by
    have : v - x = s • ((z0 : E n) - x) := by rw [hv_def]; module
    rw [this, norm_smul, Real.norm_of_nonneg hs0.le]
    have := norm_sub_le (z0 : E n) (x : E n)
    rw [norm_coe_sph, norm_coe_sph] at this
    nlinarith
  have hv : 1 / 2 ≤ ‖v‖ := by
    have h1 := norm_sub_norm_le (x : E n) v
    rw [norm_coe_sph, norm_sub_rev] at h1
    linarith
  have hvpos : 0 < ‖v‖ := by linarith
  have hy1 : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvpos.ne']
  refine ⟨⟨‖v‖⁻¹ • v, by simpa using hy1⟩, ?_, ?_⟩
  · rw [mem_piece_iff_margin]
    intro j hj
    have h1 : margin p w j (‖v‖⁻¹ • v) = ‖v‖⁻¹ * margin p w j v := by
      simp only [margin, real_inner_smul_right]; ring
    show 0 < margin p w j (‖v‖⁻¹ • v)
    rw [h1, hv_def, margin_add_smul]
    refine mul_pos (inv_pos.2 hvpos) ?_
    have := hz j hj
    have := hx j hj
    nlinarith
  · show ‖(x : E n) - ‖v‖⁻¹ • v‖ ≤ 4 * s
    have h2 : ‖v - ‖v‖⁻¹ • v‖ ≤ 2 * s := by
      have : v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v := by module
      rw [this, norm_smul, Real.norm_eq_abs]
      have h3 : |1 - ‖v‖⁻¹| * ‖v‖ = |‖v‖ - 1| := by
        rw [← abs_of_pos hvpos, ← abs_mul, abs_of_pos hvpos]
        congr 1; field_simp
      rw [h3]
      have := abs_norm_sub_norm_le v (x : E n)
      rw [norm_coe_sph] at this
      linarith
    calc ‖(x : E n) - ‖v‖⁻¹ • v‖ = ‖((x : E n) - v) + (v - ‖v‖⁻¹ • v)‖ := by congr 1; abel
      _ ≤ ‖(x : E n) - v‖ + ‖v - ‖v‖⁻¹ • v‖ := norm_add_le _ _
      _ ≤ 2 * s + 2 * s := by
          refine add_le_add ?_ h2
          rw [← norm_neg, neg_sub]; exact hxv
      _ = 4 * s := by ring

/-- **Hausdorff continuity of the pieces.**  Near a configuration whose piece at `w` is
nonempty, the piece at `w` is nonempty and Hausdorff-close to it. -/
theorem eventually_hausdorffDist_piece_lt {i : ℕ} {p₀ : PartitionSpace n i} {w : List Bool}
    (hne : (piece p₀ w).Nonempty) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p in 𝓝 p₀, (piece p w).Nonempty ∧
      hausdorffDist ((↑) '' piece p w : Set (E n)) ((↑) '' piece p₀ w) < η := by
  obtain ⟨z0, hz0⟩ := hne
  obtain ⟨m, hm, hmz⟩ := exists_pos_le_of_pos w.length (fun j => margin p₀ w j (z0 : E n))
    ((mem_piece_iff_margin p₀ w z0).1 hz0)
  set s : ℝ := min (1 / 4) (η / 8) with hs_def
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have hs14 : s ≤ 1 / 4 := min_le_left _ _
  have hsη : s ≤ η / 8 := min_le_right _ _
  set θ : ℝ := s * m / 4 with hθ_def
  have hθpos : 0 < θ := by positivity
  have hθ1 : θ < s * m := by rw [hθ_def]; nlinarith [mul_pos hs0 hm]
  have hθ2 : θ < s * (m / 2) := by rw [hθ_def]; nlinarith [mul_pos hs0 hm]
  have hθm : θ ≤ m / 2 := by rw [hθ_def]; nlinarith
  have hev : ∀ᶠ p in 𝓝 p₀, ∀ j ∈ Finset.range w.length,
      dist (p.ext (w.take j)) (p₀.ext (w.take j)) < θ := by
    rw [Filter.eventually_all_finset]
    intro j _
    exact Metric.tendsto_nhds.1 ((continuous_ext_apply (w.take j)).tendsto p₀) θ hθpos
  filter_upwards [hev] with p hp
  have hclose : ∀ j < w.length, ∀ y : Sph n,
      |margin p w j (y : E n) - margin p₀ w j (y : E n)| < θ := by
    intro j hj y
    have h1 : margin p w j (y : E n) - margin p₀ w j (y : E n) =
        sgnB (w.getD j false) * ⟪p.ext (w.take j) - p₀.ext (w.take j), (y : E n)⟫ := by
      simp only [margin, inner_sub_left]; ring
    rw [h1, abs_mul, abs_sgnB, one_mul]
    calc |⟪p.ext (w.take j) - p₀.ext (w.take j), (y : E n)⟫|
        ≤ ‖p.ext (w.take j) - p₀.ext (w.take j)‖ * ‖(y : E n)‖ := abs_real_inner_le_norm _ _
      _ < θ := by
          rw [norm_coe_sph, mul_one, ← dist_eq_norm]
          exact hp j (Finset.mem_range.2 hj)
  have hz0p : ∀ j < w.length, m / 2 ≤ margin p w j (z0 : E n) := by
    intro j hj
    have h1 := hclose j hj z0
    have h2 := hmz j hj
    rw [abs_lt] at h1
    linarith
  refine ⟨⟨z0, (mem_piece_iff_margin p w z0).2 fun j hj => by linarith [hz0p j hj]⟩, ?_⟩
  refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (r := 4 * s) (by positivity) ?_ ?_)
    (by linarith)
  · rintro _ ⟨x, hx, rfl⟩
    have hxm := (mem_piece_iff_margin p w x).1 hx
    obtain ⟨y, hy, hd⟩ := exists_near_piece p₀ w hs0 hs14 hθpos.le hθ1 hmz (fun j hj => by
      have h1 := hclose j hj x
      have h2 := hxm j hj
      rw [abs_lt] at h1
      linarith)
    exact ⟨y, ⟨y, hy, rfl⟩, hd⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hxm := (mem_piece_iff_margin p₀ w x).1 hx
    obtain ⟨y, hy, hd⟩ := exists_near_piece p w hs0 hs14 hθpos.le hθ2 hz0p (fun j hj => by
      have h1 := hclose j hj x
      have h2 := hxm j hj
      rw [abs_lt] at h1
      linarith)
    exact ⟨y, ⟨y, hy, rfl⟩, hd⟩

/-- A center map continuous for the Hausdorff distance on nonempty open convex sets is a
continuous function of the configuration at every configuration where the piece is nonempty. -/
theorem continuousAt_center_piece {i : ℕ} (hi : 0 < i) {w : List Bool} (hw : w ≠ [])
    (c : Set (Sph n) → Sph n)
    (hc : ∀ S : Set (Sph n), IsOpen S → SphConvex S → S.Nonempty →
      ∀ η > 0, ∃ δ > 0, ∀ T : Set (Sph n), IsOpen T → SphConvex T → T.Nonempty →
        hausdorffDist (Subtype.val '' S : Set (E n)) (Subtype.val '' T) < δ →
          dist (c S) (c T) < η)
    {p₀ : PartitionSpace n i} (hne : (piece p₀ w).Nonempty) :
    ContinuousAt (fun p : PartitionSpace n i => c (piece p w)) p₀ := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hT⟩ := hc (piece p₀ w) (isOpen_piece _ _) (sphConvex_piece hi p₀ hw) hne ε hε
  filter_upwards [eventually_hausdorffDist_piece_lt hne hδ] with p hp
  rw [dist_comm]
  exact hT _ (isOpen_piece _ _) (sphConvex_piece hi p hw) hp.1
    (by rw [hausdorffDist_comm]; exact hp.2)

/-- **Theorem 3 (corrected, `k < n`) from the tree Borsuk–Ulam theorem.**  For a continuous
`f : 𝕊ⁿ → ℝᵏ`, `k < n`, and a center map `c` continuous for the Hausdorff distance on nonempty
open convex sets, every depth `i` admits a partition into `2^i` pieces of equal volume whose
centers have the same image under `f`.  The proof applies the tree Borsuk–Ulam theorem (for
`ℝ^{k+1}`, all normals in a fixed `(k+2)`-dimensional subspace) to the test function
`P ↦ (vol P, cutoff(vol P) · f(c(P)))`. -/
theorem gromov_borsuk_ulam_of_tree {k : ℕ} (hk : k < n) (f : C(Sph n, EuclideanSpace ℝ (Fin k)))
    (c : Set (Sph n) → Sph n)
    (hc : ∀ S : Set (Sph n), IsOpen S → SphConvex S → S.Nonempty →
      ∀ η > 0, ∃ δ > 0, ∀ T : Set (Sph n), IsOpen T → SphConvex T → T.Nonempty →
        hausdorffDist (Subtype.val '' S : Set (E n)) (Subtype.val '' T) < δ →
          dist (c S) (c T) < η)
    (i : ℕ) :
    ∃ p : PartitionSpace n i,
      (∀ w ∈ leaves i, sphereMeasure n (piece p w) = sphereMeasure n univ / 2 ^ i) ∧
      ∃ z, ∀ w ∈ leaves i, f (c (piece p w)) = z := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · refine ⟨fun l => absurd l.2 (Nat.not_lt_zero _), fun w hw => ?_, f (c univ), fun w hw => ?_⟩
    · have : w = [] := List.eq_nil_of_length_eq_zero (mem_leaves.1 hw)
      subst this
      have hu : piece (fun l : {l : List Bool // l.length < 0} => (absurd l.2 (Nat.not_lt_zero _) :
          Sph n)) [] = univ := by ext; simp [piece, pieceE]
      rw [hu, pow_zero, div_one]
    · have : w = [] := List.eq_nil_of_length_eq_zero (mem_leaves.1 hw)
      subst this
      have hu : piece (fun l : {l : List Bool // l.length < 0} => (absurd l.2 (Nat.not_lt_zero _) :
          Sph n)) [] = univ := by ext; simp [piece, pieceE]
      rw [hu]
  obtain ⟨V0, -, hV0⟩ := exists_le_finrank_eq_add (k + 2) (⊥ : Submodule ℝ (E n)) (by
    rw [finrank_bot, finrank_euclideanSpace_fin]; omega)
  rw [finrank_bot, zero_add] at hV0
  set V : ℕ → Submodule ℝ (E n) := fun _ => V0 with hV_def
  have hV : ∀ j, Module.finrank ℝ (V j) = (k + 1) + 1 := fun _ => hV0
  set σu := sphereMeasure n univ with hσu
  have hσt : σu ≠ ⊤ := measure_ne_top _ _
  have hσ0 : σu ≠ 0 := sphereMeasure_univ_ne_zero
  have h2t : ∀ m : ℕ, (2 : ℝ≥0∞) ^ m ≠ ⊤ := fun m => ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have h20 : ∀ m : ℕ, (2 : ℝ≥0∞) ^ m ≠ 0 := fun m => pow_ne_zero _ two_ne_zero
  set a : ℝ := (σu / 2 ^ (i + 1)).toReal with ha_def
  have ha : 0 < a := ENNReal.toReal_pos (ENNReal.div_ne_zero.2 ⟨hσ0, h2t _⟩)
    (ENNReal.div_ne_top hσt (h20 _))
  set J : Set (Sph n) → E k := fun P =>
    (sphereMeasure n P).toReal • eHead k +
      embTail k (cutoff a (sphereMeasure n P).toReal • f (c P)) with hJ_def
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  have hJ : ∀ w ∈ leaves i,
      Continuous fun p : {p : PartitionSpace n i // IsConstrained V p} => J (piece p.1 w) := by
    intro w hw
    have hw0 : w ≠ [] := by
      intro h; rw [h, mem_leaves] at hw; simp at hw; omega
    have hs : Continuous fun p : {p : PartitionSpace n i // IsConstrained V p} =>
        sphereMeasure n (piece p.1 w) :=
      (continuous_sphereMeasure_piece (mem_leaves.1 hw)).comp continuous_subtype_val
    have ht : Continuous fun p : {p : PartitionSpace n i // IsConstrained V p} =>
        (sphereMeasure n (piece p.1 w)).toReal :=
      ENNReal.continuousOn_toReal.comp_continuous hs fun p => measure_ne_top _ _
    have hα : Continuous fun p : {p : PartitionSpace n i // IsConstrained V p} =>
        cutoff a (sphereMeasure n (piece p.1 w)).toReal := (continuous_cutoff a).comp ht
    have hg : Continuous fun p : {p : PartitionSpace n i // IsConstrained V p} =>
        cutoff a (sphereMeasure n (piece p.1 w)).toReal • f (c (piece p.1 w)) := by
      rw [continuous_iff_continuousAt]
      intro p₀
      by_cases h : a < (sphereMeasure n (piece p₀.1 w)).toReal
      · have hne : (piece p₀.1 w).Nonempty := by
          by_contra hemp
          rw [not_nonempty_iff_eq_empty] at hemp
          rw [hemp, measure_empty, ENNReal.toReal_zero] at h
          linarith
        have hcc := (continuousAt_center_piece hi hw0 c hc hne).comp
          continuous_subtype_val.continuousAt
        exact hα.continuousAt.smul (f.continuous.continuousAt.comp hcc)
      · push_neg at h
        have h0 : cutoff a (sphereMeasure n (piece p₀.1 w)).toReal = 0 := cutoff_eq_zero ha.le h
        show Tendsto (fun p : {p // IsConstrained V p} =>
            cutoff a (sphereMeasure n (piece p.1 w)).toReal • f (c (piece p.1 w))) (𝓝 p₀)
          (𝓝 (cutoff a (sphereMeasure n (piece p₀.1 w)).toReal • f (c (piece p₀.1 w))))
        rw [h0, zero_smul]
        refine squeeze_zero_norm
          (a := fun p => cutoff a (sphereMeasure n (piece p.1 w)).toReal * M) (fun p => ?_) ?_
        · rw [norm_smul, Real.norm_of_nonneg (cutoff_nonneg _ _)]
          exact mul_le_mul_of_nonneg_left (hM _ trivial) (cutoff_nonneg _ _)
        · simpa [h0] using (hα.tendsto p₀).mul_const M
    exact (ht.smul continuous_const).add ((continuous_embTail k).comp hg)
  obtain ⟨p, -, z, hz⟩ := klartag_partition_of_tree_borsuk_ulam V
    (fun F hF hodd hswap => tree_borsuk_ulam V hV F hF hodd hswap) J hJ
  have hJ0 : ∀ P, J P 0 = (sphereMeasure n P).toReal := by
    intro P
    simp [hJ_def, eHead, embTail_apply_zero]
  have hJs : ∀ P (j : Fin k), J P j.succ =
      (cutoff a (sphereMeasure n P).toReal • f (c P)) j := by
    intro P j
    simp [hJ_def, eHead, embTail_apply_succ]
  have hvol : ∀ w ∈ leaves i, sphereMeasure n (piece p w) = ENNReal.ofReal (z 0) := by
    intro w hw
    rw [← hz w hw, hJ0, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hvol' : ∀ w ∈ leaves i, sphereMeasure n (piece p w) = σu / 2 ^ i := by
    intro w hw
    have hsum := sum_sphereMeasure_piece p
    rw [Finset.sum_congr rfl hvol, Finset.sum_const, card_leaves, nsmul_eq_mul] at hsum
    rw [hvol w hw, ENNReal.eq_div_iff (h20 i) (h2t i)]
    exact_mod_cast hsum
  refine ⟨p, hvol', WithLp.toLp 2 (fun j => z j.succ), fun w hw => ?_⟩
  have hcut : cutoff a (sphereMeasure n (piece p w)).toReal = 1 := by
    refine cutoff_eq_one ha ?_
    rw [hvol' w hw, ha_def, ENNReal.toReal_div, ENNReal.toReal_div, pow_succ,
      ENNReal.toReal_mul]
    have h2i : (0 : ℝ) < ((2 : ℝ≥0∞) ^ i).toReal := ENNReal.toReal_pos (h20 i) (h2t i)
    simp only [ENNReal.toReal_ofNat]
    apply le_of_eq
    field_simp
  ext j
  have := hJs (piece p w) j
  rw [hz w hw, hcut, one_smul] at this
  simp [this]

end Waist
