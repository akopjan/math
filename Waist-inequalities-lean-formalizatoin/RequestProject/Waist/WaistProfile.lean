module

public import RequestProject.Waist.LocalEstimate

/-!
# The waist profile `vol(𝕊^{n-k} + r)` in polar coordinates

Splitting `ℝ^{n+1} = ℝ^{n-k+1} × ℝ^k` and using polar coordinates in both factors
(`lintegral_double_polar`), the volume of the `r`-neighbourhood of the equatorial
`(n-k)`-sphere is computed: it is the fraction `capFraction (n - k) k r` of the volume of `𝕊ⁿ`
(`sphereMeasure_tube_equator`).  Together with `local_estimate_cone` this identifies the
model fraction of the local estimate with `W(r) / vol(𝕊ⁿ)`.
-/

@[expose] public section

noncomputable section

namespace Waist

open MeasureTheory Metric Set Filter Topology Real
open scoped RealInnerProductSpace ENNReal Pointwise


/-- The equivalence `Fin p ⊕ Fin q ≃ Fin (n + 1)` for `p + q = n + 1`. -/
def sumFinEquiv {n p q : ℕ} (h : p + q = n + 1) : Fin p ⊕ Fin q ≃ Fin (n + 1) :=
  finSumFinEquiv.trans (finCongr h)

/-- Splitting `ℝ^{n+1} = ℝ^p × ℝ^q` (first `p`, last `q` coordinates). -/
def splitPQ {n p q : ℕ} (h : p + q = n + 1)
    (x : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) : E n :=
  WithLp.toLp 2 (fun i => Sum.elim (WithLp.ofLp x.1) (WithLp.ofLp x.2) ((sumFinEquiv h).symm i))

theorem measurePreserving_splitPQ {n p q : ℕ} (h : p + q = n + 1) :
    MeasurePreserving (splitPQ h) (volume.prod volume) volume := by
  have h1 : MeasurePreserving (Prod.map (WithLp.ofLp (p := 2) (V := Fin p → ℝ))
      (WithLp.ofLp (p := 2) (V := Fin q → ℝ)))
      ((volume : Measure (EuclideanSpace ℝ (Fin p))).prod (volume : Measure (EuclideanSpace ℝ (Fin q))))
      ((volume : Measure (Fin p → ℝ)).prod (volume : Measure (Fin q → ℝ))) :=
    (PiLp.volume_preserving_ofLp _).prod (PiLp.volume_preserving_ofLp _)
  have h2 := (measurePreserving_sumPiEquivProdPi (fun _ : Fin p ⊕ Fin q => (volume : Measure ℝ))).symm
  have h3 := measurePreserving_piCongrLeft (fun _ : Fin (n + 1) => (volume : Measure ℝ)) (sumFinEquiv h)
  have h4 := PiLp.volume_preserving_toLp (Fin (n+1))
  convert h4.comp (h3.comp (h2.comp h1)) using 1
  funext x
  ext i
  simp [splitPQ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rcases (sumFinEquiv h).symm i with j | j <;> rfl

@[simp] theorem val_sumFinEquiv_inl {n p q : ℕ} (h : p + q = n + 1) (j : Fin p) :
    ((sumFinEquiv h (Sum.inl j) : Fin (n + 1)) : ℕ) = j := by
  simp [sumFinEquiv]

@[simp] theorem val_sumFinEquiv_inr {n p q : ℕ} (h : p + q = n + 1) (j : Fin q) :
    ((sumFinEquiv h (Sum.inr j) : Fin (n + 1)) : ℕ) = p + j := by
  simp [sumFinEquiv]

theorem splitPQ_apply {n p q : ℕ} (h : p + q = n + 1)
    (x : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) (i : Fin (n + 1)) :
    splitPQ h x i = Sum.elim x.1 x.2 ((sumFinEquiv h).symm i) := rfl

theorem inner_splitPQ {n p q : ℕ} (h : p + q = n + 1)
    (x x' : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :
    ⟪splitPQ h x, splitPQ h x'⟫ = ⟪x.1, x'.1⟫ + ⟪x.2, x'.2⟫ := by
  simp only [PiLp.inner_apply, splitPQ_apply]
  rw [(sumFinEquiv h).symm.sum_comp (fun s => ⟪Sum.elim x.1.ofLp x.2.ofLp s,
    Sum.elim x'.1.ofLp x'.2.ofLp s⟫), Fintype.sum_sum_type]
  simp

theorem splitPQ_smul {n p q : ℕ} (h : p + q = n + 1) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :
    splitPQ h (c • x) = c • splitPQ h x := by
  ext i
  simp only [splitPQ_apply, PiLp.smul_apply, Prod.smul_fst, Prod.smul_snd]
  rcases (sumFinEquiv h).symm i with j | j <;> simp

theorem norm_splitPQ_sq {n p q : ℕ} (h : p + q = n + 1)
    (x : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :
    ‖splitPQ h x‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_splitPQ, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- The two components of a vector of `ℝ^{n+1}` in the splitting `ℝ^p × ℝ^q`. -/
def unsplitPQ {n p q : ℕ} (h : p + q = n + 1) (x : E n) :
    EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) :=
  (WithLp.toLp 2 (fun j => x (sumFinEquiv h (Sum.inl j))),
    WithLp.toLp 2 (fun j => x (sumFinEquiv h (Sum.inr j))))

theorem splitPQ_unsplitPQ {n p q : ℕ} (h : p + q = n + 1) (x : E n) :
    splitPQ h (unsplitPQ h x) = x := by
  ext i
  rw [splitPQ_apply]
  have hi := (sumFinEquiv h).apply_symm_apply i
  rcases hj : (sumFinEquiv h).symm i with j | j
  · rw [hj] at hi; simp [unsplitPQ, hi]
  · rw [hj] at hi; simp [unsplitPQ, hi]


theorem unsplitPQ_snd_eq_zero {n k : ℕ} (h : (n - k + 1) + k = n + 1) {x : Sph n}
    (hx : x ∈ equator n k) : (unsplitPQ h (x : E n)).2 = 0 := by
  ext j
  simp only [unsplitPQ, PiLp.zero_apply]
  apply hx
  simp only [val_sumFinEquiv_inr]
  omega

theorem mem_equator_of_eq_splitPQ {n k : ℕ} (h : (n - k + 1) + k = n + 1) {x : Sph n}
    {y : EuclideanSpace ℝ (Fin (n - k + 1))} (hx : (x : E n) = splitPQ h (y, 0)) :
    x ∈ equator n k := by
  intro i hi
  rw [hx, splitPQ_apply]
  have hi' := (sumFinEquiv h).apply_symm_apply i
  rcases hj : (sumFinEquiv h).symm i with j | j
  · rw [hj] at hi'
    have : ((sumFinEquiv h (Sum.inl j) : Fin (n + 1)) : ℕ) = j := val_sumFinEquiv_inl h j
    rw [hi'] at this
    omega
  · simp

theorem mem_tube_equator_iff {n k : ℕ} (h : (n - k + 1) + k = n + 1)
    {w : EuclideanSpace ℝ (Fin (n - k + 1))} (hw : ‖w‖ = 1) {u : EuclideanSpace ℝ (Fin k)}
    {t r : ℝ} (ht0 : 0 ≤ t) (htπ : t ≤ π / 2) (ξ : Sph n)
    (hξ : (ξ : E n) = splitPQ h (Real.cos t • w, Real.sin t • u)) :
    ξ ∈ tube (equator n k) r ↔ t ≤ r := by
  have hcos : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], htπ⟩
  constructor
  · rintro ⟨y, hy, hd⟩
    refine le_trans ?_ hd
    rw [geoDist_eq_arccos]
    have hsplit := splitPQ_unsplitPQ h (y : E n)
    have hy2 := unsplitPQ_snd_eq_zero h hy
    have hnorm : ‖(unsplitPQ h (y : E n)).1‖ ≤ 1 := by
      have := norm_splitPQ_sq h (unsplitPQ h (y : E n))
      rw [hsplit, norm_coe_sph] at this
      nlinarith [norm_nonneg (unsplitPQ h (y : E n)).2, norm_nonneg (unsplitPQ h (y : E n)).1]
    have hinner : ⟪(ξ : E n), (y : E n)⟫ ≤ Real.cos t := by
      rw [hξ, ← hsplit, inner_splitPQ, hy2, inner_zero_right, add_zero, inner_smul_left]
      simp only [conj_trivial]
      have h1 : ⟪w, (unsplitPQ h (y : E n)).1⟫ ≤ 1 := by
        calc ⟪w, (unsplitPQ h (y : E n)).1⟫ ≤ ‖w‖ * ‖(unsplitPQ h (y : E n)).1‖ :=
              real_inner_le_norm _ _
          _ ≤ 1 := by rw [hw, one_mul]; exact hnorm
      nlinarith
    calc t = Real.arccos (Real.cos t) := (Real.arccos_cos ht0 (by linarith [Real.pi_pos])).symm
      _ ≤ Real.arccos ⟪(ξ : E n), (y : E n)⟫ := Real.arccos_le_arccos hinner
  · intro htr
    have hyn : ‖splitPQ h (w, 0)‖ = 1 := by
      have := norm_splitPQ_sq h (w, 0)
      simp only [hw, norm_zero] at this
      have h0 := norm_nonneg (splitPQ h (w, 0))
      nlinarith
    let y : Sph n := ⟨splitPQ h (w, 0), by simpa using hyn⟩
    refine ⟨y, mem_equator_of_eq_splitPQ h rfl, ?_⟩
    rw [geoDist_eq_arccos]
    have : ⟪(ξ : E n), (y : E n)⟫ = Real.cos t := by
      show ⟪(ξ : E n), splitPQ h (w, 0)⟫ = Real.cos t
      rw [hξ, inner_splitPQ]
      simp [inner_smul_left, hw]
    rw [this, Real.arccos_cos ht0 (by linarith [Real.pi_pos])]
    exact htr


theorem lintegral_quadrant_polar (a b : ℕ) (H : ℝ × ℝ → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), H (x, y) * ENNReal.ofReal (x ^ a * y ^ b) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioo 0 (π / 2),
        H (s * Real.cos t, s * Real.sin t) *
          ENNReal.ofReal (s ^ (a + b + 1) * (Real.cos t ^ a * Real.sin t ^ b)) := by
  set F : ℝ × ℝ → ℝ≥0∞ := indicator {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}
    (fun p => H p * ENNReal.ofReal (p.1 ^ a * p.2 ^ b)) with hF_def
  have hmeasS : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hFm : Measurable F := (hH.mul (by fun_prop)).indicator hmeasS
  have h1 : ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), H (x, y) * ENNReal.ofReal (x ^ a * y ^ b) =
      ∫⁻ x, ∫⁻ y, F (x, y) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hx, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hy, hF_def, indicator_of_mem (show (x, y) ∈ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}
          from ⟨hx, hy⟩)]
      · rw [indicator_of_notMem hy, hF_def, indicator_of_notMem (show (x, y) ∉
          {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} from fun h => hy h.2)]
    · rw [indicator_of_notMem hx]
      symm
      refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun y => ?_)
      show F (x, y) = 0
      rw [hF_def, indicator_of_notMem (show (x, y) ∉ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}
        from fun h => hx h.1)]
  rw [h1, ← lintegral_prod _ hFm.aemeasurable, ← Measure.volume_eq_prod,
    ← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod ℝ ℝ,
    ← Measure.prod_restrict, lintegral_prod _ (by
      refine (Measurable.aemeasurable ?_)
      exact (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1).smul
        (hFm.comp (by
        have : (⇑polarCoord.symm) = fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2) :=
          funext polarCoord_symm_apply
        rw [this]; fun_prop)))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : (0 : ℝ) < s := hs
  set G : ℝ → ℝ≥0∞ := fun t => H (s * Real.cos t, s * Real.sin t) *
    ENNReal.ofReal (s ^ (a + b + 1) * (Real.cos t ^ a * Real.sin t ^ b)) with hG_def
  have hpt : EqOn (fun y => ENNReal.ofReal (s, y).1 • F (polarCoord.symm (s, y)))
      (indicator (Ioo 0 (π / 2)) G) (Ioo (-π) π) := by
    intro t ht
    simp only [polarCoord_symm_apply, smul_eq_mul, hF_def]
    by_cases h : t ∈ Ioo 0 (π / 2)
    · have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2, Real.pi_pos])
      have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1, Real.pi_pos], h.2⟩
      rw [indicator_of_mem (show (s * Real.cos t, s * Real.sin t) ∈ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}
        from ⟨mul_pos hs' hcos, mul_pos hs' hsin⟩), indicator_of_mem h]
      simp only [hG_def]
      rw [mul_left_comm, ← ENNReal.ofReal_mul hs'.le]
      congr 2
      ring
    · have hnp : ¬ (0 < s * Real.cos t ∧ 0 < s * Real.sin t) := by
        rintro ⟨h1, h2⟩
        have hsin : 0 < Real.sin t := pos_of_mul_pos_right h2 hs'.le
        have hcos : 0 < Real.cos t := pos_of_mul_pos_right h1 hs'.le
        apply h
        have ht0 : 0 < t := by
          by_contra hle
          push_neg at hle
          have := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle ht.1.le
          linarith
        refine ⟨ht0, ?_⟩
        by_contra hle
        push_neg at hle
        have := Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [ht.2, Real.pi_pos])
        linarith
      rw [indicator_of_notMem (show (s * Real.cos t, s * Real.sin t) ∉
        {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} from hnp), indicator_of_notMem h]
      simp
  rw [setLIntegral_congr_fun measurableSet_Ioo hpt, setLIntegral_indicator measurableSet_Ioo]
  congr 1
  rw [inter_eq_left.2 (Ioo_subset_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))]


theorem lintegral_double_polar {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (G : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ x, G x ∂(volume.prod volume) =
      ∫⁻ w : sphere (0 : EuclideanSpace ℝ (Fin p)) 1, (∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin q)) 1,
        (∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioo 0 (π / 2),
          G ((s * Real.cos t) • (w : EuclideanSpace ℝ (Fin p)),
            (s * Real.sin t) • (u : EuclideanSpace ℝ (Fin q))) *
          ENNReal.ofReal (s ^ (p - 1 + (q - 1) + 1) *
            (Real.cos t ^ (p - 1) * Real.sin t ^ (q - 1))))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin q))).toSphere))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin p))).toSphere) := by
  rw [lintegral_prod _ hG.aemeasurable, lintegral_euclid_polar hp _ hG.lintegral_prod_right']
  refine lintegral_congr fun w => ?_
  have hX : ∀ a : ℝ, Measurable fun z : EuclideanSpace ℝ (Fin q) =>
      G (a • (w : EuclideanSpace ℝ (Fin p)), z) := fun a => hG.comp (by fun_prop)
  dsimp only
  have h1 : ∀ a : ℝ,
      (∫⁻ z, G (a • (w : EuclideanSpace ℝ (Fin p)), z)) * ENNReal.ofReal (a ^ (p - 1)) =
      ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin q)) 1, (∫⁻ b in Ioi (0 : ℝ),
        G (a • (w : EuclideanSpace ℝ (Fin p)), b • (u : EuclideanSpace ℝ (Fin q))) *
          ENNReal.ofReal (a ^ (p - 1) * b ^ (q - 1)))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin q))).toSphere) := by
    intro a
    rw [lintegral_euclid_polar hq _ (hX a), ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun u => ?_
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun b hb => ?_
    have hb' : (0 : ℝ) ≤ b ^ (q - 1) := pow_nonneg (le_of_lt hb) _
    rw [mul_assoc, ← ENNReal.ofReal_mul hb', mul_comm (b ^ (q - 1))]
  simp only [h1]
  have hK : Measurable fun x : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin q)) 1) × ℝ =>
      G (x.1.1 • (w : EuclideanSpace ℝ (Fin p)), x.2 • (x.1.2 : EuclideanSpace ℝ (Fin q))) *
        ENNReal.ofReal (x.1.1 ^ (p - 1) * x.2 ^ (q - 1)) :=
    (hG.comp (by fun_prop)).mul (by fun_prop)
  rw [lintegral_lintegral_swap (hK.lintegral_prod_right' (ν := volume.restrict (Ioi 0))).aemeasurable]
  refine lintegral_congr fun u => ?_
  exact lintegral_quadrant_polar (p - 1) (q - 1)
    (fun x => G (x.1 • (w : EuclideanSpace ℝ (Fin p)), x.2 • (u : EuclideanSpace ℝ (Fin q))))
    (hG.comp (by fun_prop))


theorem isClosed_equator (n k : ℕ) : IsClosed (equator n k) := by
  have : equator n k = ⋂ i : Fin (n + 1), ⋂ (_ : n - k < (i : ℕ)),
      {x : Sph n | (x : E n) i = 0} := by
    ext x; simp [equator]
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val) continuous_const

theorem cone_eq {n : ℕ} (T : Set (Sph n)) :
    (Ioo (0 : ℝ) 1 • ((↑) '' T) : Set (E n)) =
      {x : E n | 0 < ‖x‖ ∧ ‖x‖ < 1} ∩ (fun x : E n => ‖x‖⁻¹ • x) ⁻¹' ((↑) '' T) := by
  ext x
  simp only [Set.mem_smul, mem_image, mem_Ioo, mem_inter_iff, mem_setOf_eq, mem_preimage]
  constructor
  · rintro ⟨c, ⟨hc0, hc1⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    have hn : ‖c • (y : E n)‖ = c := by
      rw [norm_smul, norm_coe_sph, mul_one, Real.norm_eq_abs, abs_of_pos hc0]
    refine ⟨⟨by rw [hn]; exact hc0, by rw [hn]; exact hc1⟩, y, hy, ?_⟩
    rw [hn, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
  · rintro ⟨⟨h0, h1⟩, y, hy, hyx⟩
    refine ⟨‖x‖, ⟨h0, h1⟩, _, ⟨y, hy, rfl⟩, ?_⟩
    rw [hyx, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]

theorem measurableSet_cone {n : ℕ} {T : Set (Sph n)} (hT : IsClosed T) :
    MeasurableSet (Ioo (0 : ℝ) 1 • ((↑) '' T) : Set (E n)) := by
  rw [cone_eq]
  have hS : IsClosed ((↑) '' T : Set (E n)) :=
    (isClosed_sphere.isClosedEmbedding_subtypeVal).isClosedMap _ hT
  refine MeasurableSet.inter ?_ ?_
  · exact (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  · exact (by fun_prop : Measurable fun x : E n => ‖x‖⁻¹ • x) hS.measurableSet

theorem smul_mem_cone_iff {n : ℕ} (T : Set (Sph n)) (ξ : Sph n) {s : ℝ} (hs : 0 < s) :
    s • (ξ : E n) ∈ (Ioo (0 : ℝ) 1 • ((↑) '' T) : Set (E n)) ↔ s < 1 ∧ ξ ∈ T := by
  rw [cone_eq]
  have hn : ‖s • (ξ : E n)‖ = s := by
    rw [norm_smul, norm_coe_sph, mul_one, Real.norm_eq_abs, abs_of_pos hs]
  simp only [mem_inter_iff, mem_setOf_eq, mem_preimage, hn, smul_smul, inv_mul_cancel₀ hs.ne',
    one_smul, mem_image, Subtype.coe_inj, exists_eq_right]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hs, h.1⟩, h.2⟩⟩


/-- The constant `σ_{n-k}(𝕊^{n-k}) · σ_{k-1}(𝕊^{k-1}) · ∫₀¹ sⁿ ds` of the double polar
coordinates. -/
noncomputable def polarConst (n k : ℕ) : ℝ≥0∞ :=
  (volume : Measure (EuclideanSpace ℝ (Fin (n - k + 1)))).toSphere univ *
    (volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere univ *
    ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ n)

theorem norm_splitPQ_polar {n p q : ℕ} (h : p + q = n + 1) {w : EuclideanSpace ℝ (Fin p)}
    (hw : ‖w‖ = 1) {u : EuclideanSpace ℝ (Fin q)} (hu : ‖u‖ = 1) (t : ℝ) :
    ‖splitPQ h (Real.cos t • w, Real.sin t • u)‖ = 1 := by
  have h1 := norm_splitPQ_sq h (Real.cos t • w, Real.sin t • u)
  simp only [norm_smul, hw, hu, mul_one, Real.norm_eq_abs, sq_abs] at h1
  have h2 := norm_nonneg (splitPQ h (Real.cos t • w, Real.sin t • u))
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem volume_cone_polar {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (h : (n - k + 1) + k = n + 1)
    {T : Set (Sph n)} (hT : IsClosed T) {P : Set ℝ} (hP : MeasurableSet P)
    (hTP : ∀ w : EuclideanSpace ℝ (Fin (n - k + 1)), ‖w‖ = 1 →
      ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → ∀ t ∈ Ioo 0 (π / 2), ∀ ξ : Sph n,
        (ξ : E n) = splitPQ h (Real.cos t • w, Real.sin t • u) → (ξ ∈ T ↔ t ∈ P)) :
    volume (Ioo (0 : ℝ) 1 • ((↑) '' T) : Set (E n)) =
      polarConst n k * ∫⁻ t in Ioo 0 (π / 2) ∩ P,
        ENNReal.ofReal (Real.cos t ^ (n - k) * Real.sin t ^ (k - 1)) := by
  have hC := measurableSet_cone hT
  set C : Set (E n) := (Ioo (0 : ℝ) 1 • ((↑) '' T) : Set (E n)) with hC_def
  have hmp := measurePreserving_splitPQ h
  rw [← lintegral_indicator_one hC, ← hmp.lintegral_comp (measurable_one.indicator hC),
    lintegral_double_polar (by omega) hk
      (fun y => C.indicator 1 (splitPQ h y))
      ((measurable_one.indicator hC).comp hmp.measurable)]
  have hexp1 : n - k + 1 - 1 = n - k := by omega
  have hexp2 : n - k + (k - 1) + 1 = n := by omega
  simp only [hexp1, hexp2]
  have key : ∀ w : sphere (0 : EuclideanSpace ℝ (Fin (n - k + 1))) 1,
      ∀ u : sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioo 0 (π / 2),
        C.indicator 1
          (splitPQ h ((s * Real.cos t) • (w : EuclideanSpace ℝ (Fin (n - k + 1))),
            (s * Real.sin t) • (u : EuclideanSpace ℝ (Fin k)))) *
        ENNReal.ofReal (s ^ n * (Real.cos t ^ (n - k) * Real.sin t ^ (k - 1))) =
      (∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ n)) *
        ∫⁻ t in Ioo 0 (π / 2) ∩ P, ENNReal.ofReal (Real.cos t ^ (n - k) * Real.sin t ^ (k - 1)) := by
    intro w u
    have hw : ‖(w : EuclideanSpace ℝ (Fin (n - k + 1)))‖ = 1 := by simp
    have hu : ‖(u : EuclideanSpace ℝ (Fin k))‖ = 1 := by simp
    have hpt : ∀ s ∈ Ioi (0 : ℝ), ∀ t ∈ Ioo 0 (π / 2),
        C.indicator 1
          (splitPQ h ((s * Real.cos t) • (w : EuclideanSpace ℝ (Fin (n - k + 1))),
            (s * Real.sin t) • (u : EuclideanSpace ℝ (Fin k)))) *
        ENNReal.ofReal (s ^ n * (Real.cos t ^ (n - k) * Real.sin t ^ (k - 1))) =
        indicator (Iio 1) (fun s : ℝ => ENNReal.ofReal (s ^ n)) s *
          indicator P (fun t => ENNReal.ofReal (Real.cos t ^ (n - k) * Real.sin t ^ (k - 1))) t := by
      intro s hs t ht
      have hs' : (0 : ℝ) < s := hs
      let ξ : Sph n := ⟨splitPQ h (Real.cos t • (w : EuclideanSpace ℝ (Fin (n - k + 1))),
        Real.sin t • (u : EuclideanSpace ℝ (Fin k))), by simpa using norm_splitPQ_polar h hw hu t⟩
      have hξ : splitPQ h ((s * Real.cos t) • (w : EuclideanSpace ℝ (Fin (n - k + 1))),
          (s * Real.sin t) • (u : EuclideanSpace ℝ (Fin k))) = s • (ξ : E n) := by
        rw [← splitPQ_smul]
        simp [Prod.smul_mk, smul_smul]
      have hcos : 0 ≤ Real.cos t ^ (n - k) :=
        pow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2.le⟩) _
      have hsin : 0 ≤ Real.sin t ^ (k - 1) :=
        pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2, Real.pi_pos])) _
      have hiff := hTP _ hw _ hu t ht ξ rfl
      rw [hξ]
      by_cases h1 : s < 1
      · by_cases h2 : t ∈ P
        · rw [indicator_of_mem ((smul_mem_cone_iff T ξ hs').2 ⟨h1, hiff.2 h2⟩),
            indicator_of_mem (show s ∈ Iio 1 from h1), indicator_of_mem h2, Pi.one_apply, one_mul,
            ← ENNReal.ofReal_mul (pow_nonneg hs'.le _)]
        · rw [indicator_of_notMem (fun hm => h2 (hiff.1 ((smul_mem_cone_iff T ξ hs').1 hm).2)),
            indicator_of_notMem h2]
          simp
      · rw [indicator_of_notMem (fun hm => h1 ((smul_mem_cone_iff T ξ hs').1 hm).1),
          indicator_of_notMem (show s ∉ Iio 1 from h1)]
        simp
    rw [setLIntegral_congr_fun measurableSet_Ioi fun s hs =>
      setLIntegral_congr_fun measurableSet_Ioo fun t ht => hpt s hs t ht]
    have hgm : Measurable (indicator P
        (fun t => ENNReal.ofReal (Real.cos t ^ (n - k) * Real.sin t ^ (k - 1)))) :=
      (by fun_prop : Measurable fun t : ℝ =>
        ENNReal.ofReal (Real.cos t ^ (n - k) * Real.sin t ^ (k - 1))).indicator hP
    have hfm : Measurable (indicator (Iio (1 : ℝ)) (fun s : ℝ => ENNReal.ofReal (s ^ n))) :=
      (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal (s ^ n)).indicator measurableSet_Iio
    simp_rw [lintegral_const_mul _ hgm]
    rw [lintegral_mul_const _ hfm, setLIntegral_indicator measurableSet_Iio,
      setLIntegral_indicator hP, inter_comm P, Iio_inter_Ioi]
  simp only [key, lintegral_const, polarConst]
  ring


theorem setLIntegral_ofReal_eq_intervalIntegral {f : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hf : ContinuousOn f (Icc 0 a)) (hf0 : ∀ t ∈ Icc 0 a, 0 ≤ f t) {S : Set ℝ}
    (h1 : Ioo 0 a ⊆ S) (h2 : S ⊆ Ioc 0 a) :
    ∫⁻ t in S, ENNReal.ofReal (f t) = ENNReal.ofReal (∫ t in (0 : ℝ)..a, f t) := by
  have hae : S =ᵐ[volume] Ioc 0 a := by
    refine (ae_eq_set).2 ⟨by simp [diff_eq_empty.2 h2], ?_⟩
    refine measure_mono_null (t := {a}) ?_ (measure_singleton a)
    intro t ⟨ht, htS⟩
    by_contra hta
    exact htS (h1 ⟨ht.1, lt_of_le_of_ne ht.2 hta⟩)
  rw [Measure.restrict_congr_set hae, intervalIntegral.integral_of_le ha,
    ofReal_integral_eq_lintegral_ofReal]
  · exact (hf.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hf0 t (Ioc_subset_Icc_self ht)

theorem sphereMeasure_eq_volume_cone {n : ℕ} {T : Set (Sph n)} (hT : MeasurableSet T) :
    sphereMeasure n T = (n + 1 : ℝ≥0∞) * volume (Ioo (0 : ℝ) 1 • ((↑) '' T) : Set (E n)) := by
  rw [sphereMeasure, Measure.toSphere_apply' _ hT, finrank_euclideanSpace_fin]
  push_cast
  rfl

/-- **The waist profile.**  For `0 < k ≤ n` and `r ≥ 0`, the `r`-neighbourhood of the
equatorial `(n-k)`-sphere has volume `capFraction (n - k) k r · vol(𝕊ⁿ)`, i.e.
`vol(𝕊^{n-k} + r) / vol(𝕊ⁿ) = ∫₀^{min r (π/2)} cos^{n-k} sin^{k-1} / ∫₀^{π/2} cos^{n-k} sin^{k-1}`. -/
theorem sphereMeasure_tube_equator {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    sphereMeasure n (tube (equator n k) r) =
      ENNReal.ofReal (capFraction ((n - k : ℕ) : ℝ) k r) * sphereMeasure n univ := by
  have h : (n - k + 1) + k = n + 1 := by omega
  set f : ℝ → ℝ := fun t => Real.cos t ^ (n - k) * Real.sin t ^ (k - 1) with hf_def
  have hfc : Continuous f := by simp only [hf_def]; fun_prop
  have hf0 : ∀ t ∈ Icc (0 : ℝ) (π / 2), 0 ≤ f t := fun t ht =>
    mul_nonneg (pow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩) _)
      (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_pos])) _)
  have hT := isClosed_tube (isClosed_equator n k) r
  have htube := volume_cone_polar hk hkn h hT (P := Iic r) measurableSet_Iic
    (fun w hw u _ t ht ξ hξ => mem_tube_equator_iff h hw ht.1.le ht.2.le ξ hξ)
  have huniv := volume_cone_polar hk hkn h (T := univ) isClosed_univ (P := univ)
    MeasurableSet.univ (fun _ _ _ _ _ _ _ _ => by simp)
  rw [sphereMeasure_eq_volume_cone hT.measurableSet,
    sphereMeasure_eq_volume_cone MeasurableSet.univ, htube, huniv]
  set a := min r (π / 2) with ha_def
  have ha0 : 0 ≤ a := le_min hr (by positivity)
  have haπ : a ≤ π / 2 := min_le_right _ _
  have hJr : ∫⁻ t in Ioo 0 (π / 2) ∩ Iic r, ENNReal.ofReal (f t) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..a, f t) := by
    refine setLIntegral_ofReal_eq_intervalIntegral ha0 hfc.continuousOn
      (fun t ht => hf0 t ⟨ht.1, ht.2.trans haπ⟩) ?_ ?_
    · intro t ht
      exact ⟨⟨ht.1, ht.2.trans_le haπ⟩, (ht.2.trans_le (min_le_left _ _)).le⟩
    · intro t ht
      exact ⟨ht.1.1, le_min ht.2 ht.1.2.le⟩
  have hJu : ∫⁻ t in Ioo 0 (π / 2) ∩ univ, ENNReal.ofReal (f t) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..π / 2, f t) := by
    refine setLIntegral_ofReal_eq_intervalIntegral (by positivity) hfc.continuousOn hf0 ?_ ?_
    · intro t ht; exact ⟨ht, trivial⟩
    · intro t ht; exact ⟨ht.1.1, ht.1.2.le⟩
  rw [hJr, hJu]
  have hcap : capFraction ((n - k : ℕ) : ℝ) k r =
      (∫ t in (0 : ℝ)..a, f t) / ∫ t in (0 : ℝ)..π / 2, f t := by
    have hfe : ∀ t, Real.cos t ^ (((n - k : ℕ) : ℝ)) * Real.sin t ^ ((k : ℝ) - 1) = f t := by
      intro t
      have hk1 : ((k : ℝ) - 1) = ((k - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hk1, Real.rpow_natCast, Real.rpow_natCast]
    simp only [capFraction, hfe, ha_def]
  have hIu : 0 < ∫ t in (0 : ℝ)..π / 2, f t := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hfc.intervalIntegrable _ _)
      (fun t ht => ?_) (by positivity)
    exact mul_pos (pow_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩) _)
      (pow_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])) _)
  have hIr : 0 ≤ ∫ t in (0 : ℝ)..a, f t :=
    intervalIntegral.integral_nonneg ha0 fun t ht => hf0 t ⟨ht.1, ht.2.trans haπ⟩
  have hkey : ENNReal.ofReal (capFraction ((n - k : ℕ) : ℝ) k r) *
      ENNReal.ofReal (∫ t in (0 : ℝ)..π / 2, f t) = ENNReal.ofReal (∫ t in (0 : ℝ)..a, f t) := by
    rw [← ENNReal.ofReal_mul (by rw [hcap]; positivity), hcap, div_mul_cancel₀ _ hIu.ne']
  rw [← hkey]
  ring

end Waist
