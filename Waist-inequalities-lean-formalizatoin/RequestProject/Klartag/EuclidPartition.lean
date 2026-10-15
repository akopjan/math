module

public import RequestProject.Waist.KlartagSphere
public import RequestProject.Klartag.Embed

/-!
# Klartag's convex partitions of `ℝⁿ` (Theorem 3.1 and Proposition 3.2)

The cuts `H(u) = {x ∈ ℝⁿ ; u_{n+1} + Σ uᵢ xᵢ ≥ 0}`, `u ∈ Sⁿ`, of Klartag's Section 3 are the
preimages of hemispheres of `Sⁿ` under the central projection `x ↦ (x, 1)/|(x, 1)|`.  So the
partitions of `ℝⁿ` are pulled back from the partitions of the sphere (`Waist.piece`), and the
topological step (`Waist.klartag_partition_sphere`) and the pancake net
(`Waist.klartag_pancake_net`) transfer to `ℝⁿ`.

* `eucl P` : the subset of `ℝⁿ` corresponding to `P ⊆ Sⁿ`.
* The pieces `eucl (piece p w)` are open, convex, pairwise disjoint and cover `ℝⁿ` up to a null set
  (`sum_measure_eucl_piece_inter`), and they depend continuously on the cuts, in measure
  (`tendsto_measure_symmDiff_eucl_piece`).
* `euclid_pancake_net` : **Proposition 3.2** — for suitable constraints, every piece intersected
  with `R Bⁿ` is an `(ℓ, δ)`-pancake.
-/

@[expose] public section

noncomputable section

namespace Klartag

open MeasureTheory Metric Set Filter Topology Waist
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

/-- `x ↦ (x, 1) ∈ ℝ^{n+1}`. -/
def lift (x : EE n) : Waist.E n := WithLp.toLp 2 (Fin.snoc (fun i => x i) 1)

theorem lift_ne_zero (x : EE n) : lift x ≠ 0 := by
  intro h
  have := congrArg (fun v : Waist.E n => v (Fin.last n)) h
  simp [lift] at this

/-- The central projection of `x ∈ ℝⁿ` to the upper hemisphere of `Sⁿ`. -/
def normLift (x : EE n) : Sph n :=
  ⟨‖lift x‖⁻¹ • lift x, by
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 (lift_ne_zero x))]⟩

/-- The subset of `ℝⁿ` corresponding to a subset of `Sⁿ`. -/
def eucl (P : Set (Sph n)) : Set (EE n) := normLift ⁻¹' P

theorem lift_castSucc (x : EE n) (i : Fin n) : lift x (Fin.castSucc i) = x i := by
  simp [lift]

theorem lift_last (x : EE n) : lift x (Fin.last n) = 1 := by
  simp [lift]

theorem continuous_lift : Continuous (lift (n := n)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Fin.snoc_last]; exact continuous_const
  · simp only [Fin.snoc_castSucc]
    exact (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)

theorem lift_combo (x y : EE n) {a b : ℝ} (hab : a + b = 1) :
    lift (a • x + b • y) = a • lift x + b • lift y := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [lift_last, hab]
  · simp [lift_castSucc]

/-- The first `n` coordinates of a vector of `ℝ^{n+1}`. -/
def trunc (q : Waist.E n) : EE n := WithLp.toLp 2 fun i => q (Fin.castSucc i)

theorem inner_lift (q : Waist.E n) (x : EE n) : ⟪q, lift x⟫ = ⟪trunc q, x⟫ + q (Fin.last n) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_castSucc, lift_castSucc, lift_last, trunc]
  simp [mul_comm]

theorem volume_hyperplane_eq_zero {a : EE n} (ha : a ≠ 0) (c : ℝ) :
    volume {x : EE n | ⟪a, x⟫ = c} = 0 := by
  rcases Set.eq_empty_or_nonempty {x : EE n | ⟪a, x⟫ = c} with h | ⟨x₀, hx₀⟩
  · rw [h, measure_empty]
  set s := AffineSubspace.mk' x₀ (LinearMap.ker (innerₛₗ ℝ a))
  have hsub : {x : EE n | ⟪a, x⟫ = c} ⊆ s := by
    intro x hx
    rw [SetLike.mem_coe, AffineSubspace.mem_mk']
    simp only [LinearMap.mem_ker, innerₛₗ_apply_apply, vsub_eq_sub, inner_sub_right]
    rw [show ⟪a, x⟫ = c from hx, show ⟪a, x₀⟫ = c from hx₀, sub_self]
  have hne : s ≠ ⊤ := by
    intro h
    have : x₀ + a ∈ s := h ▸ AffineSubspace.mem_top ℝ _ _
    rw [AffineSubspace.mem_mk'] at this
    simp only [LinearMap.mem_ker, innerₛₗ_apply_apply, vsub_eq_sub, add_sub_cancel_left,
      inner_self_eq_zero] at this
    exact ha this
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume s hne)

/-- The cutting hyperplanes are Lebesgue-null in `ℝⁿ`. -/
theorem volume_cut_eq_zero (q : Sph n) : volume {x : EE n | ⟪(q : Waist.E n), lift x⟫ = 0} = 0 := by
  by_cases ht : trunc (q : Waist.E n) = 0
  · have hl : (q : Waist.E n) (Fin.last n) ≠ 0 := by
      intro hl
      apply coe_sph_ne_zero q
      ext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa using hl
      · have := congrArg (fun v : EE n => v i) ht
        simpa [trunc] using this
    have : {x : EE n | ⟪(q : Waist.E n), lift x⟫ = 0} = ∅ := by
      ext x; simp [inner_lift, ht, hl]
    rw [this, measure_empty]
  · have : {x : EE n | ⟪(q : Waist.E n), lift x⟫ = 0} =
        {x : EE n | ⟪trunc (q : Waist.E n), x⟫ = -(q : Waist.E n) (Fin.last n)} := by
      ext x; simp only [mem_setOf_eq, inner_lift]; constructor <;> intro h <;> linarith
    rw [this]; exact volume_hyperplane_eq_zero ht _

theorem mem_eucl_piece {N : ℕ} (p : PartitionSpace n N) (w : List Bool) (x : EE n) :
    x ∈ eucl (piece p w) ↔ lift x ∈ pieceE p.ext [] w := by
  show (‖lift x‖⁻¹ • lift x : Waist.E n) ∈ pieceE p.ext [] w ↔ _
  exact smul_mem_pieceE_iff _ _ _ (inv_pos.2 (norm_pos_iff.2 (lift_ne_zero x))) _

theorem eucl_piece_eq {N : ℕ} (p : PartitionSpace n N) (w : List Bool) :
    eucl (piece p w) = lift ⁻¹' pieceE p.ext [] w := by
  ext x; exact mem_eucl_piece p w x

theorem isOpen_eucl_piece {N : ℕ} (p : PartitionSpace n N) (w : List Bool) :
    IsOpen (eucl (piece p w)) := by
  rw [eucl_piece_eq]; exact (isOpen_pieceE _ _ _).preimage continuous_lift

theorem convex_eucl_piece {N : ℕ} (p : PartitionSpace n N) (w : List Bool) :
    Convex ℝ (eucl (piece p w)) := by
  rw [eucl_piece_eq]
  intro x hx y hy a b ha hb hab
  show lift (a • x + b • y) ∈ pieceE p.ext [] w
  rw [lift_combo x y hab]
  exact convex_pieceE _ _ _ hx hy ha hb hab

/-- The union of the cutting hyperplanes of `p`. -/
def cuts {N : ℕ} (p : PartitionSpace n N) : Set (EE n) :=
  ⋃ l : {l : List Bool // l.length < N}, {x : EE n | ⟪(p l : Waist.E n), lift x⟫ = 0}

theorem volume_cuts {N : ℕ} (p : PartitionSpace n N) : volume (cuts p) = 0 :=
  measure_iUnion_null fun _ => volume_cut_eq_zero _

theorem sum_measure_eucl_piece_inter {N : ℕ} (p : PartitionSpace n N) {μ : Measure (EE n)}
    [SFinite μ] (hμ : μ ≪ volume) (A : Set (EE n)) :
    ∑ w ∈ leaves N, μ (eucl (piece p w) ∩ A) = μ A := by
  have hcov : A ⊆ (⋃ w ∈ leaves N, eucl (piece p w) ∩ A) ∪ cuts p := by
    intro x hx
    by_cases hc : x ∈ cuts p
    · exact Or.inr hc
    · left
      simp only [cuts, mem_iUnion, mem_setOf_eq, not_exists] at hc
      obtain ⟨w, hw, hxw⟩ := exists_mem_pieceE p.ext (lift x) N [] (fun u hu => by
        simp only [List.nil_append, PartitionSpace.ext, hu, dite_true]
        exact hc ⟨u, hu⟩)
      exact mem_biUnion (mem_leaves.2 hw) ⟨(mem_eucl_piece p w x).2 hxw, hx⟩
  have hnull : μ (cuts p) = 0 := hμ (volume_cuts p)
  refine le_antisymm ?_ ?_
  · calc ∑ w ∈ leaves N, μ (eucl (piece p w) ∩ A)
        = ∑ w ∈ leaves N, μ (eucl (piece p w) ∩ toMeasurable μ A) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [inter_comm (eucl (piece p w)) (toMeasurable μ A),
            Measure.measure_toMeasurable_inter_of_sFinite (isOpen_eucl_piece p w).measurableSet,
            inter_comm]
      _ = μ (⋃ w ∈ leaves N, eucl (piece p w) ∩ toMeasurable μ A) := by
          refine (measure_biUnion_finset ?_ fun w _ =>
            (isOpen_eucl_piece p w).measurableSet.inter (measurableSet_toMeasurable _ _)).symm
          intro w hw w' hw' hne
          have h := disjoint_pieceE p.ext [] w w'
            ((mem_leaves.1 hw).trans (mem_leaves.1 hw').symm) hne
          simp only [Function.onFun]
          rw [eucl_piece_eq, eucl_piece_eq]
          exact (h.preimage lift).mono inter_subset_left inter_subset_left
      _ ≤ μ (toMeasurable μ A) := measure_mono (iUnion₂_subset fun _ _ => inter_subset_right)
      _ = μ A := measure_toMeasurable A
  · calc μ A ≤ μ ((⋃ w ∈ leaves N, eucl (piece p w) ∩ A) ∪ cuts p) := measure_mono hcov
      _ ≤ μ (⋃ w ∈ leaves N, eucl (piece p w) ∩ A) + μ (cuts p) := measure_union_le _ _
      _ = μ (⋃ w ∈ leaves N, eucl (piece p w) ∩ A) := by rw [hnull, add_zero]
      _ ≤ ∑ w ∈ leaves N, μ (eucl (piece p w) ∩ A) := measure_biUnion_finset_le _ _

/-- Almost every point is, for all configurations close to `p₀`, in the piece `w` iff it is in
the piece `w` of `p₀`. -/
theorem ae_eventually_mem_eucl_piece_iff {N : ℕ} {w : List Bool} (hw : w.length = N)
    (p₀ : PartitionSpace n N) :
    ∀ᵐ x ∂(volume : Measure (EE n)), ∀ᶠ p in 𝓝 p₀,
      (x ∈ eucl (piece p w) ↔ x ∈ eucl (piece p₀ w)) := by
  have hidx : ∀ j < N, (w.take j).length < N := fun j hj => by simp; omega
  have hae : ∀ᵐ x ∂(volume : Measure (EE n)), x ∉ cuts p₀ :=
    measure_eq_zero_iff_ae_notMem.1 (volume_cuts p₀)
  filter_upwards [hae] with x hx
  have hev : ∀ j : Fin N, ∀ᶠ p in 𝓝 p₀,
      (0 < ⟪(p ⟨w.take j, hidx j j.2⟩ : Waist.E n), lift x⟫ ↔
        0 < ⟪(p₀ ⟨w.take j, hidx j j.2⟩ : Waist.E n), lift x⟫) ∧
      (⟪(p ⟨w.take j, hidx j j.2⟩ : Waist.E n), lift x⟫ < 0 ↔
        ⟪(p₀ ⟨w.take j, hidx j j.2⟩ : Waist.E n), lift x⟫ < 0) := by
    intro j
    have hne : ⟪(p₀ ⟨w.take j, hidx j j.2⟩ : Waist.E n), lift x⟫ ≠ 0 := fun h =>
      hx (mem_iUnion.2 ⟨_, h⟩)
    have hcont : Continuous fun p : PartitionSpace n N =>
        ⟪(p ⟨w.take j, hidx j j.2⟩ : Waist.E n), lift x⟫ :=
      (continuous_subtype_val.comp (continuous_apply _)).inner continuous_const
    rcases hne.lt_or_gt with hlt | hgt
    · filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hlt)] with p hp
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun _ => hlt, fun _ => hp⟩⟩ <;> linarith
    · filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hgt)] with p hp
      refine ⟨⟨fun _ => hgt, fun _ => hp⟩, ⟨fun h => ?_, fun h => ?_⟩⟩ <;> linarith
  filter_upwards [eventually_all.2 hev] with p hp
  rw [mem_eucl_piece, mem_eucl_piece]
  refine pieceE_congr _ _ _ w [] fun j hj => ?_
  have hjN : j < N := hw ▸ hj
  simp only [List.nil_append, PartitionSpace.ext, hidx j hjN, dite_true]
  exact hp ⟨j, hjN⟩

theorem tendsto_measure_symmDiff_eucl_piece {N : ℕ} {w : List Bool} (hw : w.length = N)
    {μ : Measure (EE n)} [IsFiniteMeasure μ] (hμ : μ ≪ volume) (p₀ : PartitionSpace n N) :
    Tendsto (fun p => μ (symmDiff (eucl (piece p w)) (eucl (piece p₀ w)))) (𝓝 p₀) (𝓝 0) := by
  have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ)
    (L := 𝓝 p₀) (A := ∅) MeasurableSet.empty
    (fun p => ((isOpen_eucl_piece p w).measurableSet.symmDiff
      (isOpen_eucl_piece p₀ w).measurableSet)) ?_
  · simpa using h
  filter_upwards [hμ.ae_le (ae_eventually_mem_eucl_piece_iff hw p₀)] with x hx
  filter_upwards [hx] with p hp
  simp [symmDiff, hp]

theorem tendsto_measure_eucl_piece_inter {N : ℕ} {w : List Bool} (hw : w.length = N)
    {μ : Measure (EE n)} [IsFiniteMeasure μ] (hμ : μ ≪ volume) {A : Set (EE n)}
    (hA : MeasurableSet A) (p₀ : PartitionSpace n N) :
    Tendsto (fun p => μ (eucl (piece p w) ∩ A)) (𝓝 p₀) (𝓝 (μ (eucl (piece p₀ w) ∩ A))) := by
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ)
    (L := 𝓝 p₀) ((isOpen_eucl_piece p₀ w).measurableSet.inter hA)
    (fun p => (isOpen_eucl_piece p w).measurableSet.inter hA) ?_
  filter_upwards [hμ.ae_le (ae_eventually_mem_eucl_piece_iff hw p₀)] with x hx
  filter_upwards [hx] with p hp
  simp [hp]

theorem chord_le_geoDist (u y : Sph n) : ‖(u : Waist.E n) - y‖ ≤ geoDist u y := by
  have hθ : 0 ≤ geoDist u y := InnerProductGeometry.angle_nonneg _ _
  have hc := InnerProductGeometry.cos_angle_mul_norm_mul_norm (u : Waist.E n) y
  rw [norm_coe_sph, norm_coe_sph, mul_one, mul_one] at hc
  have hsq : ‖(u : Waist.E n) - y‖ ^ 2 ≤ geoDist u y ^ 2 := by
    rw [norm_sub_sq_real, norm_coe_sph, norm_coe_sph, ← hc]
    have := Real.one_sub_sq_div_two_le_cos (x := geoDist u y)
    unfold geoDist at this ⊢
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hθ two_ne_zero).1 hsq

theorem norm_lift_sub (x z : EE n) : ‖lift x - lift z‖ = ‖x - z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [Fin.sum_univ_castSucc]
  simp [lift_castSucc, lift_last]

theorem norm_lift_zero : ‖lift (0 : EE n)‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
  simp [lift_castSucc, lift_last]

theorem norm_lift_le (x : EE n) : ‖lift x‖ ≤ ‖x‖ + 1 := by
  calc ‖lift x‖ = ‖(lift x - lift 0) + lift 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖lift x - lift 0‖ + ‖lift (0 : EE n)‖ := norm_add_le _ _
    _ = ‖x‖ + 1 := by rw [norm_lift_sub, sub_zero, norm_lift_zero]

theorem lift_trunc {v : Waist.E n} (hv : v (Fin.last n) = 1) : lift (trunc v) = v := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [lift_last, hv]
  · rw [lift_castSucc]; simp [trunc]

/-- `h ↦ (h, 0)`. -/
def liftLin : EE n →ₗ[ℝ] Waist.E n where
  toFun h := WithLp.toLp 2 (Fin.snoc (fun i => h i) 0)
  map_add' x y := by
    ext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
  map_smul' c x := by
    ext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp

theorem lift_sub_lift (z z₀ : EE n) : lift z - lift z₀ = liftLin (z - z₀) := by
  ext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [lift, liftLin]

theorem liftLin_last (h : EE n) : liftLin h (Fin.last n) = 0 := by simp [liftLin]

theorem liftLin_injective : Function.Injective (liftLin (n := n)) := by
  intro x y hxy
  ext i
  have := congrArg (fun v : Waist.E n => v (Fin.castSucc i)) hxy
  simpa [liftLin] using this

/-- **Klartag's Proposition 3.2.** -/
theorem euclid_pancake_net {ℓ : ℕ} (hℓ : ℓ < n) {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∃ (N : ℕ) (V : ℕ → Submodule ℝ (Waist.E n)), (∀ j, Module.finrank ℝ (V j) = ℓ + 1) ∧
      ∀ p : PartitionSpace n N, IsConstrained V p → ∀ w ∈ leaves N,
        IsPancake ℓ δ (closure (eucl (piece p w)) ∩ closedBall 0 R) := by
  set L : ℝ := |R| + 2 with hL_def
  have hL : 2 ≤ L := by have := abs_nonneg R; linarith
  have hL0 : 0 < L := by linarith
  set δ' : ℝ := min (δ / (L * (3 + 2 * L))) (1 / (2 * L)) with hδ'_def
  have hδ' : 0 < δ' := lt_min (by positivity) (by positivity)
  obtain ⟨N, V, hV, hpan⟩ := klartag_pancake_net hℓ hδ'
  refine ⟨N, V, hV, fun p hp w hw => ?_⟩
  obtain ⟨F, hF, hFx⟩ := hpan p hp w hw
  set d : ℝ := L * δ' with hd_def
  have hd0 : 0 ≤ d := by positivity
  have hd1 : d ≤ 1 / 2 := by
    have : δ' ≤ 1 / (2 * L) := min_le_right _ _
    calc d = L * δ' := rfl
      _ ≤ L * (1 / (2 * L)) := by gcongr
      _ = 1 / 2 := by field_simp
  have hdδ : d * (3 + 2 * L) ≤ δ := by
    have : δ' ≤ δ / (L * (3 + 2 * L)) := min_le_left _ _
    calc d * (3 + 2 * L) = L * δ' * (3 + 2 * L) := rfl
      _ ≤ L * (δ / (L * (3 + 2 * L))) * (3 + 2 * L) := by gcongr
      _ = δ := by field_simp
  have hFc : IsClosed (F : Set (Waist.E n)) := F.closed_of_finiteDimensional
  have hlx : ∀ x : EE n, ‖x‖ < |R| + 1 → ‖lift x‖ ≤ L := fun x hx => by
    have := norm_lift_le x; linarith
  -- points of the piece in a ball have lifts close to `F`
  have hstep1 : ∀ x ∈ ball (0 : EE n) (|R| + 1) ∩ eucl (piece p w),
      infDist (lift x) (F : Set (Waist.E n)) ≤ d := by
    rintro x ⟨hxb, hx⟩
    obtain ⟨y, hyF, hyd⟩ := hFx (normLift x) hx
    have hchord : ‖((normLift x : Sph n) : Waist.E n) - y‖ ≤ δ' :=
      (chord_le_geoDist _ _).trans hyd
    have hxb' : ‖x‖ < |R| + 1 := by simpa using hxb
    have hnz : ‖lift x‖ ≠ 0 := norm_ne_zero_iff.2 (lift_ne_zero x)
    calc infDist (lift x) (F : Set (Waist.E n))
        ≤ dist (lift x) (‖lift x‖ • (y : Waist.E n)) := infDist_le_dist_of_mem (F.smul_mem _ hyF)
      _ = ‖‖lift x‖ • (((normLift x : Sph n) : Waist.E n) - y)‖ := by
          have hu : ((normLift x : Sph n) : Waist.E n) = ‖lift x‖⁻¹ • lift x := rfl
          rw [hu, smul_sub, smul_smul, mul_inv_cancel₀ hnz, one_smul, dist_eq_norm]
      _ = ‖lift x‖ * ‖((normLift x : Sph n) : Waist.E n) - y‖ := by
          rw [norm_smul, norm_norm]
      _ ≤ L * δ' := mul_le_mul (hlx x hxb') hchord (norm_nonneg _) hL0.le
  have hstep2 : ∀ x ∈ closure (eucl (piece p w)) ∩ closedBall (0 : EE n) R,
      infDist (lift x) (F : Set (Waist.E n)) ≤ d := by
    rintro x ⟨hxc, hxR⟩
    have hxb : x ∈ ball (0 : EE n) (|R| + 1) := by
      have : ‖x‖ ≤ R := by simpa using hxR
      have := le_abs_self R
      simp only [mem_ball, dist_zero_right]; linarith
    have hmem := isOpen_ball.inter_closure ⟨hxb, hxc⟩
    have hcl : IsClosed {x : EE n | infDist (lift x) (F : Set (Waist.E n)) ≤ d} :=
      isClosed_le ((continuous_infDist_pt _).comp continuous_lift) continuous_const
    exact closure_minimal (fun y hy => hstep1 y hy) hcl hmem
  -- every point of the set is `δ`-close to the affine subspace `{z ; (z, 1) ∈ F}`
  have hkey : ∀ x ∈ closure (eucl (piece p w)) ∩ closedBall (0 : EE n) R,
      ∃ z : EE n, lift z ∈ F ∧ dist x z ≤ δ := by
    intro x hx
    obtain ⟨v, hvF, hvd⟩ := hFc.exists_infDist_eq_dist ⟨0, F.zero_mem⟩ (lift x)
    have hv : ‖lift x - v‖ ≤ d := by rw [← dist_eq_norm, ← hvd]; exact hstep2 x hx
    have hlast : |1 - v (Fin.last n)| ≤ d := by
      have := PiLp.norm_apply_le (lift x - v) (Fin.last n)
      simp only [PiLp.sub_apply, lift_last, Real.norm_eq_abs] at this
      exact this.trans hv
    set c := v (Fin.last n) with hc_def
    have hc : 1 / 2 ≤ c := by linarith [abs_le.1 hlast]
    have hc0 : c ≠ 0 := by linarith
    set v' := c⁻¹ • v with hv'_def
    have hv'F : v' ∈ F := F.smul_mem _ hvF
    have hv'last : v' (Fin.last n) = 1 := by
      simp only [hv'_def, PiLp.smul_apply, smul_eq_mul, ← hc_def, inv_mul_cancel₀ hc0]
    refine ⟨trunc v', by rw [lift_trunc hv'last]; exact hv'F, ?_⟩
    have hxR : ‖x‖ < |R| + 1 := by
      have : ‖x‖ ≤ R := by simpa using hx.2
      linarith [le_abs_self R]
    have hvn : ‖v‖ ≤ L + d := by
      have := norm_sub_norm_le v (lift x)
      rw [norm_sub_rev] at this
      linarith [hlx x hxR]
    have hcinv : |1 - c⁻¹| ≤ 2 * d := by
      rw [show 1 - c⁻¹ = (c - 1) / c by field_simp, abs_div, abs_of_pos (by linarith : 0 < c),
        div_le_iff₀ (by linarith : 0 < c)]
      have : |c - 1| ≤ d := by rw [abs_sub_comm]; exact hlast
      nlinarith
    have hvv' : ‖v - v'‖ = |1 - c⁻¹| * ‖v‖ := by
      rw [hv'_def, show v - c⁻¹ • v = (1 - c⁻¹) • v by rw [sub_smul, one_smul], norm_smul,
        Real.norm_eq_abs]
    rw [dist_eq_norm, ← norm_lift_sub, lift_trunc hv'last]
    calc ‖lift x - v'‖ ≤ ‖lift x - v‖ + ‖v - v'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ d + 2 * d * (L + d) := by
          rw [hvv']
          exact add_le_add hv (mul_le_mul hcinv hvn (norm_nonneg _) (by positivity))
      _ ≤ d * (3 + 2 * L) := by nlinarith
      _ ≤ δ := hdδ
  by_cases hQ : (closure (eucl (piece p w)) ∩ closedBall (0 : EE n) R).Nonempty
  swap
  · obtain ⟨e, -⟩ := exists_affineIsometry_cover (⊥ : Submodule ℝ (EE n)) 0 (by simp) hℓ.le
    exact ⟨e, fun x hx => absurd ⟨x, hx⟩ hQ⟩
  obtain ⟨x₀, hx₀⟩ := hQ
  obtain ⟨z₀, hz₀F, -⟩ := hkey x₀ hx₀
  set W : Submodule ℝ (EE n) := F.comap liftLin with hW_def
  have hWlt : W.map liftLin < F := by
    refine lt_of_le_of_ne (Submodule.map_comap_le _ _) fun h => ?_
    have : lift z₀ ∈ W.map liftLin := h ▸ hz₀F
    obtain ⟨y, -, hy⟩ := this
    have := congrArg (fun v : Waist.E n => v (Fin.last n)) hy
    simp only [liftLin_last, lift_last] at this
    exact zero_ne_one this
  have hWr : Module.finrank ℝ W ≤ ℓ := by
    have h1 := Submodule.finrank_lt_finrank_of_lt hWlt
    have h2 := (Submodule.equivMapOfInjective _ liftLin_injective W).finrank_eq
    omega
  obtain ⟨e, he⟩ := exists_affineIsometry_cover W z₀ hWr hℓ.le
  refine ⟨e, fun x hx => ?_⟩
  obtain ⟨z, hzF, hzd⟩ := hkey x hx
  have hzW : z - z₀ ∈ W := by
    show liftLin (z - z₀) ∈ F
    rw [← lift_sub_lift]; exact F.sub_mem hzF hz₀F
  obtain ⟨s, hs⟩ := he z hzW
  exact ⟨s, hs ▸ hzd⟩

end Klartag
