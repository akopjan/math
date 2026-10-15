module

public import RequestProject.Waist.ConeLocalEstimate
public import RequestProject.Waist.WaistProfile
public import RequestProject.Waist.PancakeNet
public import RequestProject.Waist.BorsukUlam

/-!
# The local estimate for thin convex pieces of the sphere

-/

@[expose] public section

noncomputable section

namespace Waist

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal Pointwise

variable {n k b : ℕ}

theorem unsplitPQ_splitPQ {p q : ℕ} (h : p + q = n + 1)
    (x : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :
    unsplitPQ h (splitPQ h x) = x := by
  rcases x with ⟨x1, x2⟩
  ext j <;> simp [unsplitPQ, splitPQ_apply]

theorem unsplitPQ_smul {p q : ℕ} (h : p + q = n + 1) (t : ℝ) (z : E n) :
    unsplitPQ h (t • z) = t • unsplitPQ h z := by
  ext j <;> simp [unsplitPQ]

theorem continuous_unsplitPQ {p q : ℕ} (h : p + q = n + 1) : Continuous (unsplitPQ h) := by
  unfold unsplitPQ; fun_prop

theorem norm_sq_unsplitPQ {p q : ℕ} (h : p + q = n + 1) (z : E n) :
    ‖z‖ ^ 2 = ‖(unsplitPQ h z).1‖ ^ 2 + ‖(unsplitPQ h z).2‖ ^ 2 := by
  conv_lhs => rw [← splitPQ_unsplitPQ h z]
  exact norm_splitPQ_sq h _

/-- The volume-preserving identification `ℝ^{k+1} × ℝ^b ≃ ℝ^{n+1}`. -/
def splitMap (h : (k + 1) + b = n + 1) (q : E k × (Fin b → ℝ)) : E n :=
  splitPQ h (q.1, WithLp.toLp 2 q.2)

theorem measurePreserving_splitMap (h : (k + 1) + b = n + 1) :
    MeasurePreserving (splitMap h) volume volume := by
  have h1 : MeasurePreserving (Prod.map (id : E k → E k) (WithLp.toLp 2 : (Fin b → ℝ) → _))
      ((volume : Measure (E k)).prod (volume : Measure (Fin b → ℝ)))
      ((volume : Measure (E k)).prod (volume : Measure (EuclideanSpace ℝ (Fin b)))) :=
    (MeasurePreserving.id _).prod (PiLp.volume_preserving_toLp _)
  exact (measurePreserving_splitPQ h).comp h1

theorem unsplitPQ_splitMap (h : (k + 1) + b = n + 1) (q : E k × (Fin b → ℝ)) :
    (unsplitPQ h (splitMap h q)).1 = q.1 ∧ (unsplitPQ h (splitMap h q)).2 = WithLp.toLp 2 q.2 := by
  simp [splitMap, unsplitPQ_splitPQ]

theorem splitMap_add (h : (k + 1) + b = n + 1) (q q' : E k × (Fin b → ℝ)) :
    splitMap h (q + q') = splitMap h q + splitMap h q' := by
  ext i
  simp only [splitMap, splitPQ_apply, PiLp.add_apply, Prod.fst_add, Prod.snd_add]
  rcases (sumFinEquiv h).symm i with j | j <;> simp

theorem splitMap_smul (h : (k + 1) + b = n + 1) (t : ℝ) (q : E k × (Fin b → ℝ)) :
    splitMap h (t • q) = t • splitMap h q := by
  ext i
  simp only [splitMap, splitPQ_apply, PiLp.smul_apply, Prod.smul_fst, Prod.smul_snd]
  rcases (sumFinEquiv h).symm i with j | j <;> simp

theorem continuous_splitMap (h : (k + 1) + b = n + 1) : Continuous (splitMap h) := by
  unfold splitMap splitPQ
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  rcases (sumFinEquiv h).symm i with j | j
  · simp only [Sum.elim_inl]; fun_prop
  · simp only [Sum.elim_inr]; fun_prop

/-- Upper semicontinuity of the volume of sections of a closed set with locally bounded
sections. -/
theorem upperSemicontinuous_volume_section {K : Set (E k × (Fin b → ℝ))} (hK : IsClosed K)
    {s : ℝ} (hthin : ∀ q ∈ K, ‖WithLp.toLp 2 q.2‖ ≤ s * ‖q.1‖) :
    UpperSemicontinuous fun x : E k => volume (Prod.mk x ⁻¹' K) := by
  intro x y hy
  by_contra hne
  rw [not_eventually] at hne
  obtain ⟨u, hux, hu⟩ := exists_seq_forall_of_frequently hne
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.1 hux) 1 one_pos
  set v : ℕ → E k := fun j => u (j + J) with hv_def
  have hvx : Tendsto v atTop (𝓝 x) := hux.comp (tendsto_add_atTop_nat J)
  set R : ℝ := |s| * (‖x‖ + 1) with hR_def
  set B : Set (Fin b → ℝ) := WithLp.toLp 2 ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin b)) R
    with hB_def
  have hBm : MeasurableSet B :=
    measurableSet_closedBall.preimage (PiLp.continuous_toLp 2 _).measurable
  have hBfin : volume B ≠ ⊤ := by
    rw [hB_def, (PiLp.volume_preserving_toLp (Fin b)).measure_preimage
      measurableSet_closedBall.nullMeasurableSet]
    exact measure_closedBall_lt_top.ne
  have hsec_sub : ∀ j, Prod.mk (v j) ⁻¹' K ⊆ B := by
    intro j w hw
    have h1 := hthin _ hw
    have h2 : ‖v j‖ ≤ ‖x‖ + 1 := by
      have := hJ (j + J) (by omega)
      have := norm_le_norm_add_norm_sub' (v j) x
      rw [dist_eq_norm] at *
      linarith
    simp only [hB_def, mem_preimage, mem_closedBall, dist_zero_right]
    calc ‖WithLp.toLp 2 w‖ ≤ s * ‖v j‖ := h1
      _ ≤ |s| * ‖v j‖ := mul_le_mul_of_nonneg_right (le_abs_self s) (norm_nonneg _)
      _ ≤ R := mul_le_mul_of_nonneg_left h2 (abs_nonneg s)
  have hKm : MeasurableSet K := hK.measurableSet
  set f : ℕ → (Fin b → ℝ) → ℝ≥0∞ := fun j => (Prod.mk (v j) ⁻¹' K).indicator 1 with hf_def
  have hfm : ∀ j, Measurable (f j) := fun j =>
    measurable_one.indicator (measurable_prodMk_left hKm)
  have hfg : ∀ j, f j ≤ᵐ[volume] B.indicator 1 := fun j =>
    Eventually.of_forall fun w => indicator_le_indicator_of_subset (hsec_sub j)
      (fun _ => zero_le _) w
  have hlim := limsup_lintegral_le (B.indicator 1) hfm hfg
    (by rw [lintegral_indicator_one hBm]; exact hBfin)
  have hptw : ∀ w, limsup (fun j => f j w) atTop ≤ (Prod.mk x ⁻¹' K).indicator 1 w := by
    intro w
    by_cases hw : w ∈ Prod.mk x ⁻¹' K
    · rw [indicator_of_mem hw]
      refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun j => ?_)
      simp only [hf_def]
      exact indicator_le_self' (fun _ _ => zero_le _) w |>.trans (by simp)
    · rw [indicator_of_notMem hw]
      have hopen : IsOpen Kᶜ := hK.isOpen_compl
      have hev : ∀ᶠ j in atTop, (v j, w) ∈ Kᶜ :=
        (hvx.prodMk_nhds tendsto_const_nhds).eventually (hopen.mem_nhds hw)
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [hev] with j hj
      simp only [hf_def]
      rw [indicator_of_notMem (show w ∉ Prod.mk (v j) ⁻¹' K from hj)]
  have hint : ∫⁻ w, limsup (fun j => f j w) atTop ≤ volume (Prod.mk x ⁻¹' K) := by
    rw [← lintegral_indicator_one (measurable_prodMk_left hKm)]
    exact lintegral_mono hptw
  have hge : y ≤ limsup (fun j => ∫⁻ w, f j w) atTop := by
    refine le_limsup_of_frequently_le (Frequently.of_forall fun j => ?_) (by isBoundedDefault)
    simp only [hf_def]
    rw [lintegral_indicator_one (measurable_prodMk_left hKm)]
    exact not_lt.1 (hu (j + J))
  exact absurd (hge.trans (hlim.trans hint)) (not_le.2 hy)

theorem isClosed_proj_of_thin {K : Set (E k × (Fin b → ℝ))} (hK : IsClosed K)
    {s : ℝ} (hthin : ∀ q ∈ K, ‖WithLp.toLp 2 q.2‖ ≤ s * ‖q.1‖) :
    IsClosed {x : E k | (Prod.mk x ⁻¹' K).Nonempty} := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.1 hx
  choose y hy using hu
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto u hux)
  have hbd : Bornology.IsBounded (range fun j => WithLp.toLp 2 (y j)) := by
    refine isBounded_iff_forall_norm_le.2 ⟨|s| * C, ?_⟩
    rintro _ ⟨j, rfl⟩
    have hyj : (u j, y j) ∈ K := hy j
    calc ‖WithLp.toLp 2 (y j)‖ ≤ s * ‖u j‖ := hthin (u j, y j) hyj
      _ ≤ |s| * ‖u j‖ := mul_le_mul_of_nonneg_right (le_abs_self s) (norm_nonneg _)
      _ ≤ |s| * C := mul_le_mul_of_nonneg_left (hC _ (mem_range_self j)) (abs_nonneg s)
  obtain ⟨w, -, φ, hφ, hw⟩ := tendsto_subseq_of_bounded hbd (fun j => mem_range_self j)
  refine ⟨WithLp.ofLp w, ?_⟩
  have h2 : Tendsto (fun j => y (φ j)) atTop (𝓝 (WithLp.ofLp w)) :=
    ((PiLp.continuous_ofLp 2 _).tendsto w).comp hw
  have h3 : Tendsto (fun j => (u (φ j), y (φ j))) atTop (𝓝 (x, WithLp.ofLp w)) :=
    (hux.comp hφ.tendsto_atTop).prodMk_nhds h2
  have hmem : ∀ j, (u (φ j), y (φ j)) ∈ K := fun j => hy (φ j)
  exact hK.mem_of_tendsto h3 (Eventually.of_forall hmem)

/-- **The local estimate for thin closed convex cones in standard position.** -/
theorem thin_cone_estimate (hk0 : 0 < k) (hb : 0 < b) (h : (k + 1) + b = n + 1)
    {K : Set (E n)} (hKcl : IsClosed K) (hKconv : Convex ℝ K)
    (hKcone : ∀ z ∈ K, ∀ t : ℝ, 0 < t → t • z ∈ K) {s : ℝ}
    (hthin : ∀ z ∈ K, ‖(unsplitPQ h z).2‖ ≤ s * ‖(unsplitPQ h z).1‖) :
    ∃ c : E k, ‖c‖ = 1 ∧ ∀ r : ℝ, 0 ≤ r →
      ENNReal.ofReal (capFraction b k r) * volume (K ∩ (fun z => (unsplitPQ h z).1) ⁻¹' ball 0 1) ≤
        volume (K ∩ (fun z => (unsplitPQ h z).1) ⁻¹'
          (ball 0 1 ∩ {x | InnerProductGeometry.angle x c ≤ r})) := by
  set K' : Set (E k × (Fin b → ℝ)) := splitMap h ⁻¹' K with hK'_def
  have hK'cl : IsClosed K' := hKcl.preimage (continuous_splitMap h)
  have hK'm : MeasurableSet K' := hK'cl.measurableSet
  have hK'conv : Convex ℝ K' := by
    intro q hq q' hq' a c ha hc hac
    show splitMap h (a • q + c • q') ∈ K
    rw [splitMap_add, splitMap_smul, splitMap_smul]
    exact hKconv hq hq' ha hc hac
  have hK'cone : ∀ q ∈ K', ∀ t : ℝ, 0 < t → t • q ∈ K' := by
    intro q hq t ht
    show splitMap h (t • q) ∈ K
    rw [splitMap_smul]; exact hKcone _ hq t ht
  have hthin' : ∀ q ∈ K', ‖WithLp.toLp 2 q.2‖ ≤ s * ‖q.1‖ := by
    intro q hq
    have := hthin _ hq
    rwa [(unsplitPQ_splitMap h q).1, (unsplitPQ_splitMap h q).2] at this
  have hfin : ∀ x, volume (Prod.mk x ⁻¹' K') ≠ ⊤ := by
    intro x
    have hsub : Prod.mk x ⁻¹' K' ⊆
        WithLp.toLp 2 ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin b)) (s * ‖x‖) := by
      intro y hy
      simpa using hthin' (x, y) hy
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
    rw [(PiLp.volume_preserving_toLp (Fin b)).measure_preimage
      measurableSet_closedBall.nullMeasurableSet]
    exact measure_closedBall_lt_top.ne
  have hCcl := isClosed_proj_of_thin hK'cl hthin'
  have hπm : Measurable fun z : E n => (unsplitPQ h z).1 :=
    (continuous_fst.comp (continuous_unsplitPQ h)).measurable
  have htrans : ∀ S : Set (E k), MeasurableSet S →
      volume (K ∩ (fun z => (unsplitPQ h z).1) ⁻¹' S) = volume (K' ∩ S ×ˢ univ) := by
    intro S hS
    rw [← (measurePreserving_splitMap h).measure_preimage
      (hKcl.measurableSet.inter (hπm hS)).nullMeasurableSet]
    congr 1
    ext q
    simp [hK'_def, (unsplitPQ_splitMap h q).1]
  have hcapm : ∀ c : E k, ∀ r : ℝ,
      MeasurableSet (ball (0 : E k) 1 ∩ {x | InnerProductGeometry.angle x c ≤ r}) := fun c r =>
    measurableSet_ball.inter
      (measurableSet_le (by unfold InnerProductGeometry.angle; fun_prop) measurable_const)
  by_cases h0 : volume (K' ∩ ball (0 : E k) 1 ×ˢ univ) = 0
  · refine ⟨EuclideanSpace.single 0 1, by simp, fun r _ => ?_⟩
    rw [htrans _ measurableSet_ball, h0, mul_zero]
    exact zero_le _
  · rw [volume_inter_prod_univ hK'm measurableSet_ball] at h0
    have hex : ∃ x, volume (Prod.mk x ⁻¹' K') ≠ 0 := by
      by_contra hne
      push_neg at hne
      exact h0 (by simp [hne])
    obtain ⟨x, hx⟩ := hex
    have hx0 : x ≠ 0 := by
      rintro rfl
      haveI : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
      have hsub : Prod.mk (0 : E k) ⁻¹' K' ⊆ {0} := by
        intro y hy
        have := hthin' (0, y) hy
        simp only [norm_zero, mul_zero, norm_le_zero_iff] at this
        simpa using congrArg WithLp.ofLp this
      exact hx (measure_mono_null hsub (measure_singleton 0))
    set u : E k := ‖x‖⁻¹ • x with hu_def
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hu1 : ‖u‖ = 1 := by
      rw [hu_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxpos.ne']
    have hu0 : volume (Prod.mk u ⁻¹' K') ≠ 0 := by
      rw [hu_def, volume_section_smul hK'cone (inv_pos.2 hxpos)]
      exact mul_ne_zero (by simp [hxpos]) hx
    obtain ⟨c, hcS, hcmax⟩ := (upperSemicontinuous_volume_section hK'cl hthin').upperSemicontinuousOn
      (sphere (0 : E k) 1) |>.exists_isMaxOn ⟨u, by simpa using hu1⟩ (isCompact_sphere 0 1)
    have hc1 : ‖c‖ = 1 := by simpa using hcS
    have hmax : ∀ x : E k, ‖x‖ = 1 → volume (Prod.mk x ⁻¹' K') ≤ volume (Prod.mk c ⁻¹' K') :=
      fun x hx1 => hcmax (by simpa using hx1)
    have hc0 : volume (Prod.mk c ⁻¹' K') ≠ 0 := fun h0' =>
      hu0 (le_antisymm ((hmax u hu1).trans h0'.le) (zero_le _))
    refine ⟨c, hc1, fun r hr => ?_⟩
    rw [htrans _ measurableSet_ball, htrans _ (hcapm c r)]
    exact local_estimate_convex_cone hk0 hb hK'conv hK'm hK'cone hfin hCcl hc1 hc0 hmax hr

theorem angle_splitPQ_zero {p q : ℕ} (h : p + q = n + 1) (u v : EuclideanSpace ℝ (Fin p)) :
    InnerProductGeometry.angle (splitPQ h (u, (0 : EuclideanSpace ℝ (Fin q))))
      (splitPQ h (v, 0)) = InnerProductGeometry.angle u v := by
  have hn : ∀ w : EuclideanSpace ℝ (Fin p), ‖splitPQ h (w, (0 : EuclideanSpace ℝ (Fin q)))‖ = ‖w‖ := by
    intro w
    have := norm_splitPQ_sq h (w, (0 : EuclideanSpace ℝ (Fin q)))
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  simp only [InnerProductGeometry.angle, inner_splitPQ, inner_zero_left, add_zero, hn]

/-- A unit vector whose component orthogonal to `ℝ^{k+1} × 0` has norm `≤ sin δ` makes an angle
`≤ δ` with its projection. -/
theorem angle_proj_le {p q : ℕ} (h : p + q = n + 1) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ < Real.pi / 2) {x : E n} (hx : ‖x‖ = 1) (hthin : ‖(unsplitPQ h x).2‖ ≤ Real.sin δ) :
    InnerProductGeometry.angle x (splitPQ h ((unsplitPQ h x).1, 0)) ≤ δ := by
  set u := (unsplitPQ h x).1
  set w := (unsplitPQ h x).2
  have hxs : x = splitPQ h (u, w) := (splitPQ_unsplitPQ h x).symm
  have hsq : ‖u‖ ^ 2 + ‖w‖ ^ 2 = 1 := by
    have := norm_splitPQ_sq h (u, w); rw [← hxs, hx] at this; linarith
  have hcos0 : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδ⟩
  have hsin0 : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith [Real.pi_pos])
  have hw2 : ‖w‖ ^ 2 ≤ Real.sin δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hthin 2
  have hu : Real.cos δ ≤ ‖u‖ := by
    have : Real.cos δ ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq δ]
    exact (pow_le_pow_iff_left₀ hcos0.le (norm_nonneg _) two_ne_zero).1 this
  have hupos : 0 < ‖u‖ := hcos0.trans_le hu
  have hn : ‖splitPQ h (u, (0 : EuclideanSpace ℝ (Fin q)))‖ = ‖u‖ := by
    have := norm_splitPQ_sq h (u, (0 : EuclideanSpace ℝ (Fin q)))
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  have hinner : ⟪x, splitPQ h (u, (0 : EuclideanSpace ℝ (Fin q)))⟫ = ‖u‖ ^ 2 := by
    rw [hxs, inner_splitPQ, inner_zero_right, add_zero, real_inner_self_eq_norm_sq]
  unfold InnerProductGeometry.angle
  rw [hinner, hn, hx, one_mul, sq, mul_div_assoc, div_self hupos.ne', mul_one]
  calc Real.arccos ‖u‖ ≤ Real.arccos (Real.cos δ) := Real.arccos_le_arccos hu
    _ = δ := Real.arccos_cos hδ0 (by linarith [Real.pi_pos])

/-- **The local estimate for thin convex pieces in standard position.** -/
theorem thin_piece_estimate_std (hk0 : 0 < k) (hk : k < n) (h : (k + 1) + (n - k) = n + 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < Real.pi / 2) {P : Set (Sph n)} (hPm : MeasurableSet P)
    (hPc : Convex ℝ (cone P))
    (hthin : ∀ x ∈ P, ‖(unsplitPQ h (x : E n)).2‖ ≤ Real.sin δ) :
    ∃ c : Sph n, ∀ r : ℝ,
      ENNReal.ofReal (Real.cos δ ^ (n + 1)) * (sphereMeasure n (tube (equator n k) r) * sphereMeasure n P) ≤
        sphereMeasure n univ * sphereMeasure n (P ∩ tube {c} (r + δ)) := by
  have hb : 0 < n - k := by omega
  have hcos0 : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδ⟩
  have hsin0 : 0 ≤ Real.sin δ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith [Real.pi_pos])
  set π1 : E n → E k := fun z => (unsplitPQ h z).1 with hπ1
  set π2 : E n → EuclideanSpace ℝ (Fin (n - k)) := fun z => (unsplitPQ h z).2 with hπ2
  have hπ1c : Continuous π1 := continuous_fst.comp (continuous_unsplitPQ h)
  have hπ2c : Continuous π2 := continuous_snd.comp (continuous_unsplitPQ h)
  have hπ1s : ∀ (t : ℝ) z, π1 (t • z) = t • π1 z := fun t z => by
    simp [hπ1, unsplitPQ_smul]
  have hπ2s : ∀ (t : ℝ) z, π2 (t • z) = t • π2 z := fun t z => by
    simp [hπ2, unsplitPQ_smul]
  have hnsq : ∀ z, ‖z‖ ^ 2 = ‖π1 z‖ ^ 2 + ‖π2 z‖ ^ 2 := norm_sq_unsplitPQ h
  set K0 : Set (E n) := cone P with hK0
  set Kc : Set (E n) := closure K0 with hKc
  -- thinness of the closed cone
  set T : Set (E n) := {z | ‖π2 z‖ ≤ Real.sin δ * ‖z‖} with hT
  have hTcl : IsClosed T := isClosed_le hπ2c.norm (continuous_const.mul continuous_norm)
  have hK0T : K0 ⊆ T := by
    rintro _ ⟨t, ht, x, hx, rfl⟩
    simp only [hT, mem_setOf_eq, hπ2s, norm_smul, Real.norm_of_nonneg ht.le, norm_coe_sph,
      mul_one]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hthin x hx) ht.le
  have hKcT : Kc ⊆ T := closure_minimal hK0T hTcl
  have hπ1ge : ∀ z ∈ Kc, Real.cos δ * ‖z‖ ≤ ‖π1 z‖ := by
    intro z hz
    have h1 : ‖π2 z‖ ≤ Real.sin δ * ‖z‖ := hKcT hz
    have h2 : ‖π2 z‖ ^ 2 ≤ (Real.sin δ * ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (Real.cos δ * ‖z‖) ^ 2 ≤ ‖π1 z‖ ^ 2 := by
      have := hnsq z
      nlinarith [Real.sin_sq_add_cos_sq δ]
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 h3
  have hthinK : ∀ z ∈ Kc, ‖π2 z‖ ≤ Real.tan δ * ‖π1 z‖ := by
    intro z hz
    have h1 : ‖π2 z‖ ≤ Real.sin δ * ‖z‖ := hKcT hz
    have h2 := hπ1ge z hz
    rw [Real.tan_eq_sin_div_cos]
    calc ‖π2 z‖ ≤ Real.sin δ * ‖z‖ := h1
      _ = Real.sin δ / Real.cos δ * (Real.cos δ * ‖z‖) := by field_simp
      _ ≤ Real.sin δ / Real.cos δ * ‖π1 z‖ :=
          mul_le_mul_of_nonneg_left h2 (div_nonneg hsin0 hcos0.le)
  have hKcconv : Convex ℝ Kc := hPc.closure
  have hK0cone : ∀ z ∈ K0, ∀ t : ℝ, 0 < t → t • z ∈ K0 := by
    rintro _ ⟨u, hu, x, hx, rfl⟩ t ht
    exact ⟨t * u, mul_pos ht hu, x, hx, by rw [smul_smul]⟩
  have hKccone : ∀ z ∈ Kc, ∀ t : ℝ, 0 < t → t • z ∈ Kc := by
    intro z hz t ht
    have hcont : Continuous fun w : E n => t • w := continuous_const_smul t
    exact map_mem_closure hcont hz fun w hw => hK0cone w hw t ht
  obtain ⟨c0, hc01, hest⟩ := thin_cone_estimate hk0 hb h isClosed_closure hKcconv hKccone hthinK
  set cE : E n := splitPQ h (c0, 0) with hcE
  have hcE1 : ‖cE‖ = 1 := by
    have := norm_splitPQ_sq h (c0, (0 : EuclideanSpace ℝ (Fin (n - k))))
    rw [hc01] at this
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      one_pow] at this
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [this]; norm_num)
  refine ⟨⟨cE, by simpa using hcE1⟩, fun r => ?_⟩
  rcases lt_or_ge r 0 with hr | hr
  · have he : tube (equator n k) r = ∅ := by
      ext x
      simp only [tube, mem_setOf_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro y _ hd
      have : 0 ≤ geoDist x y := InnerProductGeometry.angle_nonneg _ _
      linarith
    simp [he]
  have hTm : MeasurableSet (P ∩ tube {(⟨cE, by simpa using hcE1⟩ : Sph n)} (r + δ)) :=
    hPm.inter (isClosed_tube isClosed_singleton _).measurableSet
  rw [sphereMeasure_tube_equator hk0 hk.le hr, sphereMeasure_eq_volume_cone hPm,
    sphereMeasure_eq_volume_cone hTm]
  set capS : Set (E k) := ball 0 1 ∩ {x | InnerProductGeometry.angle x c0 ≤ r} with hcapS
  -- the piece is inside the cylinder part of the closed cone
  have hP1 : (Ioo (0 : ℝ) 1 • ((↑) '' P) : Set (E n)) ⊆ Kc ∩ π1 ⁻¹' ball 0 1 := by
    rintro _ ⟨a, ha, _, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨subset_closure ⟨a, ha.1, x, hx, rfl⟩, ?_⟩
    simp only [mem_preimage, mem_ball, dist_zero_right]
    calc ‖π1 (a • (x : E n))‖ ≤ ‖a • (x : E n)‖ := by
          have := hnsq (a • (x : E n))
          nlinarith [norm_nonneg (π1 (a • (x : E n))), norm_nonneg (a • (x : E n)),
            sq_nonneg (‖π2 (a • (x : E n))‖)]
      _ < 1 := by
          rw [norm_smul, norm_coe_sph, mul_one, Real.norm_of_nonneg ha.1.le]; exact ha.2
  -- the scaled cylinder part lies in the cone over `P ∩ tube`, up to a null set
  have hsub : Real.cos δ • (Kc ∩ π1 ⁻¹' capS) ⊆
      (Ioo (0 : ℝ) 1 • ((↑) '' (P ∩ tube {(⟨cE, by simpa using hcE1⟩ : Sph n)} (r + δ))) :
        Set (E n)) ∪ frontier K0 ∪ {0} := by
    rintro _ ⟨z, ⟨hzK, hzc⟩, rfl⟩
    by_cases hz0 : Real.cos δ • z = 0
    · exact Or.inr hz0
    by_cases hzf : Real.cos δ • z ∈ frontier K0
    · exact Or.inl (Or.inr hzf)
    refine Or.inl (Or.inl ?_)
    have hzK' : Real.cos δ • z ∈ Kc := hKccone z hzK _ hcos0
    have hint : Real.cos δ • z ∈ K0 := by
      have : Real.cos δ • z ∈ closure K0 \ frontier K0 := ⟨hzK', hzf⟩
      rw [closure_diff_frontier] at this
      exact interior_subset this
    obtain ⟨t, ht, x, hx, hxz⟩ := hint
    have hzc1 : ‖π1 z‖ < 1 := by simpa using hzc.1
    have htn : t = Real.cos δ * ‖z‖ := by
      have := congrArg norm hxz
      rw [norm_smul, norm_smul, norm_coe_sph, mul_one, Real.norm_of_nonneg ht.le,
        Real.norm_of_nonneg hcos0.le] at this
      exact this.symm
    have ht1 : t < 1 := by
      rw [htn]; exact (hπ1ge z hzK).trans_lt hzc1
    refine ⟨t, ⟨ht, ht1⟩, (x : E n), ⟨x, ⟨hx, ?_⟩, rfl⟩, hxz.symm⟩
    refine ⟨_, rfl, ?_⟩
    show InnerProductGeometry.angle (x : E n) cE ≤ r + δ
    have hpx : π1 (Real.cos δ • z) = t • π1 (x : E n) := by rw [hxz, hπ1s]
    have hang : InnerProductGeometry.angle (π1 (x : E n)) c0 ≤ r := by
      have h1 : InnerProductGeometry.angle (π1 z) c0 ≤ r := hzc.2
      rw [hπ1s] at hpx
      have h2 : π1 (x : E n) = (t⁻¹ * Real.cos δ) • π1 z := by
        rw [mul_smul, hpx, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      rw [h2, InnerProductGeometry.angle_smul_left_of_pos _ _
        (mul_pos (inv_pos.2 ht) hcos0)]
      exact h1
    calc InnerProductGeometry.angle (x : E n) cE ≤
          InnerProductGeometry.angle (x : E n) (splitPQ h (π1 (x : E n), 0)) +
            InnerProductGeometry.angle (splitPQ h (π1 (x : E n), 0)) cE :=
          InnerProductGeometry.angle_le_angle_add_angle _ _ _
      _ ≤ δ + r := by
          refine add_le_add (angle_proj_le h hδ0 hδ (norm_coe_sph x) (hthin x hx)) ?_
          rw [hcE, angle_splitPQ_zero]
          exact hang
      _ = r + δ := add_comm _ _
  have hnull : volume (frontier K0 ∪ {(0 : E n)}) = 0 :=
    measure_union_null (hPc.addHaar_frontier volume) (measure_singleton 0)
  have hA : volume (Real.cos δ • (Kc ∩ π1 ⁻¹' capS)) ≤
      volume (Ioo (0 : ℝ) 1 • ((↑) '' (P ∩ tube {(⟨cE, by simpa using hcE1⟩ : Sph n)} (r + δ))) :
        Set (E n)) := by
    calc _ ≤ volume ((Ioo (0 : ℝ) 1 • ((↑) '' (P ∩ tube {(⟨cE, by simpa using hcE1⟩ : Sph n)}
          (r + δ))) : Set (E n)) ∪ (frontier K0 ∪ {0})) := by
          rw [← union_assoc]; exact measure_mono hsub
      _ ≤ _ + volume (frontier K0 ∪ {(0 : E n)}) := measure_union_le _ _
      _ = _ := by rw [hnull, add_zero]
  rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_of_pos (pow_pos hcos0 _)] at hA
  have hmain : ENNReal.ofReal (Real.cos δ ^ (n + 1)) *
      (ENNReal.ofReal (capFraction ((n - k : ℕ) : ℝ) k r) *
        volume (Ioo (0 : ℝ) 1 • ((↑) '' P) : Set (E n))) ≤
      volume (Ioo (0 : ℝ) 1 • ((↑) '' (P ∩ tube {(⟨cE, by simpa using hcE1⟩ : Sph n)} (r + δ))) :
        Set (E n)) := by
    refine le_trans ?_ hA
    gcongr
    exact (mul_le_mul_right (measure_mono hP1) _).trans (hest r hr)
  calc ENNReal.ofReal (Real.cos δ ^ (n + 1)) *
        (ENNReal.ofReal (capFraction ((n - k : ℕ) : ℝ) k r) * sphereMeasure n univ *
          ((n + 1 : ℝ≥0∞) * volume (Ioo (0 : ℝ) 1 • ((↑) '' P) : Set (E n))))
      = sphereMeasure n univ * ((n + 1 : ℝ≥0∞) * (ENNReal.ofReal (Real.cos δ ^ (n + 1)) *
        (ENNReal.ofReal (capFraction ((n - k : ℕ) : ℝ) k r) *
          volume (Ioo (0 : ℝ) 1 • ((↑) '' P) : Set (E n))))) := by ring
    _ ≤ _ := by gcongr

theorem exists_le_finrank_eq_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] : ∀ (d : ℕ) (F : Submodule ℝ V),
      Module.finrank ℝ F + d ≤ Module.finrank ℝ V →
        ∃ U : Submodule ℝ V, F ≤ U ∧ Module.finrank ℝ U = Module.finrank ℝ F + d
  | 0, F, _ => ⟨F, le_rfl, rfl⟩
  | d + 1, F, hd => by
    have hlt : F < ⊤ := Submodule.lt_top_of_finrank_lt_finrank (by omega)
    obtain ⟨v, -, hv⟩ := SetLike.exists_of_lt hlt
    have hv0 : v ≠ 0 := fun h0 => hv (h0 ▸ F.zero_mem)
    have hinf : F ⊓ (ℝ ∙ v) = ⊥ := disjoint_iff.1 ((Submodule.disjoint_span_singleton' hv0).2 hv)
    have hF' : Module.finrank ℝ ↥(F ⊔ ℝ ∙ v) = Module.finrank ℝ F + 1 := by
      have := Submodule.finrank_sup_add_finrank_inf_eq F (ℝ ∙ v)
      rw [hinf, finrank_bot, finrank_span_singleton hv0] at this
      omega
    obtain ⟨U, hU1, hU2⟩ := exists_le_finrank_eq_add d (F ⊔ ℝ ∙ v) (by omega)
    exact ⟨U, le_sup_left.trans hU1, by omega⟩

/-- The standard isometric embedding `ℝ^{k+1} → ℝ^{n+1}`, `x ↦ (x, 0)`. -/
def embStd (h : (k + 1) + (n - k) = n + 1) : E k →ₗᵢ[ℝ] E n where
  toFun x := splitPQ h (x, 0)
  map_add' x y := by
    have := splitMap_add (b := n - k) h (x, 0) (y, 0)
    simpa [splitMap] using this
  map_smul' t x := by
    have := splitMap_smul (b := n - k) h t (x, 0)
    simpa [splitMap] using this
  norm_map' x := by
    have := norm_splitPQ_sq h (x, (0 : EuclideanSpace ℝ (Fin (n - k))))
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

/-- Every subspace of dimension `≤ k + 1` is rotated into the standard `ℝ^{k+1} × 0`. -/
theorem exists_rotation_std (h : (k + 1) + (n - k) = n + 1) (F : Submodule ℝ (E n))
    (hF : Module.finrank ℝ F ≤ k + 1) :
    ∃ R : E n ≃ₗᵢ[ℝ] E n, ∀ v ∈ F, (unsplitPQ h (R v)).2 = 0 := by
  obtain ⟨U, hFU, hU⟩ := exists_le_finrank_eq_add (k + 1 - Module.finrank ℝ F) F (by
    rw [finrank_euclideanSpace_fin]; omega)
  have hU' : Module.finrank ℝ U = k + 1 := by rw [hU]; omega
  set e : U ≃ₗᵢ[ℝ] E k := ((stdOrthonormalBasis ℝ U).reindex (finCongr hU')).repr
  set L : U →ₗᵢ[ℝ] E n := (embStd h).comp e.toLinearIsometry
  refine ⟨L.extend.toLinearIsometryEquiv rfl, fun v hv => ?_⟩
  have : L.extend.toLinearIsometryEquiv rfl v = L ⟨v, hFU hv⟩ := by
    show L.extend ((⟨v, hFU hv⟩ : U) : E n) = _
    exact LinearIsometry.extend_apply L _
  rw [this]
  simp [L, embStd, unsplitPQ_splitPQ]

/-- **The local estimate for thin convex pieces of the sphere.**  Let `P ⊆ 𝕊ⁿ` be a measurable
set whose cone is convex and which lies in the geodesic `δ`-neighbourhood of a great `k`-sphere
(`0 < k < n`, `0 ≤ δ < π/2`).  Then there is a center `c ∈ 𝕊ⁿ` such that for every `r`
`cos^{n+1} δ · vol(𝕊^{n-k} + r) · vol(P) ≤ vol(𝕊ⁿ) · vol(P ∩ (c + (r + δ)))`. -/
theorem thin_piece_local_estimate (hk0 : 0 < k) (hk : k < n) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ < Real.pi / 2) {P : Set (Sph n)} (hPm : MeasurableSet P) (hPc : Convex ℝ (cone P))
    (hP : SphPancake k δ P) :
    ∃ c : Sph n, ∀ r : ℝ,
      ENNReal.ofReal (Real.cos δ ^ (n + 1)) * (sphereMeasure n (tube (equator n k) r) * sphereMeasure n P) ≤
        sphereMeasure n univ * sphereMeasure n (P ∩ tube {c} (r + δ)) := by
  obtain ⟨F, hF, hPF⟩ := hP
  have h : (k + 1) + (n - k) = n + 1 := by omega
  obtain ⟨R, hR⟩ := exists_rotation_std h F hF
  set P' : Set (Sph n) := rotSph R.symm ⁻¹' P with hP'_def
  have hP'm : MeasurableSet P' := (continuous_rotSph _).measurable hPm
  have hcone : cone P' = R.symm ⁻¹' cone P := by
    ext y
    constructor
    · rintro ⟨t, ht, x, hx, rfl⟩
      exact ⟨t, ht, rotSph R.symm x, hx, by simp⟩
    · rintro ⟨t, ht, x, hx, hy⟩
      refine ⟨t, ht, rotSph R x, ?_, ?_⟩
      · show rotSph R.symm (rotSph R x) ∈ P
        convert hx using 1
        ext1; simp
      · have := congrArg R hy
        simpa using this
  have hP'c : Convex ℝ (cone P') := by
    rw [hcone]; exact hPc.linear_preimage R.symm.toLinearEquiv.toLinearMap
  have hcos0 : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδ⟩
  have hsin0 : 0 ≤ Real.sin δ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith [Real.pi_pos])
  have hthin : ∀ y ∈ P', ‖(unsplitPQ h (y : E n)).2‖ ≤ Real.sin δ := by
    intro y hy
    obtain ⟨z, hzF, hzd⟩ := hPF _ hy
    set w : Sph n := rotSph R z
    have hw2 : (unsplitPQ h (w : E n)).2 = 0 := hR _ hzF
    have hyw : geoDist y w ≤ δ := by
      have := geoDist_rotSph R.symm y w
      rw [show rotSph R.symm w = z from Subtype.ext (by simp [w])] at this
      rw [← this]; exact hzd
    set u := (unsplitPQ h (y : E n)).1
    set v := (unsplitPQ h (y : E n)).2
    set u' := (unsplitPQ h (w : E n)).1
    have hys : (y : E n) = splitPQ h (u, v) := (splitPQ_unsplitPQ h _).symm
    have hws : (w : E n) = splitPQ h (u', 0) := by
      rw [← hw2]; exact (splitPQ_unsplitPQ h _).symm
    have hsq : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1 := by
      have := norm_splitPQ_sq h (u, v); rw [← hys, norm_coe_sph] at this; linarith
    have hu'1 : ‖u'‖ = 1 := by
      have := norm_splitPQ_sq h (u', (0 : EuclideanSpace ℝ (Fin (n - k))))
      rw [← hws, norm_coe_sph] at this
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, one_pow] at this
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [← this]; norm_num)
    have hinner : ⟪(y : E n), (w : E n)⟫ = ⟪u, u'⟫ := by
      rw [hys, hws, inner_splitPQ, inner_zero_right, add_zero]
    have hcosd : Real.cos (geoDist y w) = ⟪(y : E n), (w : E n)⟫ := by
      rw [geoDist, InnerProductGeometry.cos_angle, norm_coe_sph, norm_coe_sph]; simp
    have h1 : Real.cos δ ≤ Real.cos (geoDist y w) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
        (by linarith [Real.pi_pos]) hyw
    have h2 : ⟪u, u'⟫ ≤ ‖u‖ := by
      have := real_inner_le_norm u u'; rwa [hu'1, mul_one] at this
    have hu : Real.cos δ ≤ ‖u‖ := by linarith
    have hv2 : ‖v‖ ^ 2 ≤ Real.sin δ ^ 2 := by
      have := pow_le_pow_left₀ hcos0.le hu 2
      nlinarith [Real.sin_sq_add_cos_sq δ]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hsin0 two_ne_zero).1 hv2
  obtain ⟨c', hc'⟩ := thin_piece_estimate_std hk0 hk h hδ0 hδ hP'm hP'c hthin
  refine ⟨rotSph R.symm c', fun r => ?_⟩
  have hTm : MeasurableSet (P ∩ tube {rotSph R.symm c'} (r + δ)) :=
    hPm.inter (isClosed_tube isClosed_singleton _).measurableSet
  have hpre : P' ∩ tube {c'} (r + δ) = rotSph R.symm ⁻¹' (P ∩ tube {rotSph R.symm c'} (r + δ)) := by
    ext y
    simp only [hP'_def, mem_inter_iff, mem_preimage, tube, mem_singleton_iff, exists_eq_left,
      mem_setOf_eq, geoDist_rotSph]
  have := hc' r
  rwa [hpre, sphereMeasure_preimage_rot _ hTm, hP'_def, sphereMeasure_preimage_rot _ hPm] at this

end Waist
