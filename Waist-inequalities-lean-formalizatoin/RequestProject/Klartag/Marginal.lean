module

public import RequestProject.Klartag.LogConcave
public import RequestProject.Waist.Brunn

/-!
# Marginals of convex bodies (Brunn's principle)

For a compact convex set `Q ⊆ ℝⁿ` and an affine isometric embedding `e : ℝˡ → ℝⁿ`, the push-forward
of the Lebesgue measure on `Q` under the orthogonal projection onto `e(ℝˡ)` has a log-concave,
upper semicontinuous density `ψ` with bounded support (`exists_marginal`).
-/

@[expose] public section

noncomputable section

namespace Klartag

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

/-- Orthonormal coordinates adapted to an affine isometric embedding `e : ℝˡ → ℝⁿ`:
`ℝⁿ ≅ ℝˡ × ℝⁿ⁻ˡ`, with `e(ℝˡ)` corresponding to `ℝˡ × {0}`. -/
theorem exists_coords {ℓ n : ℕ} (hℓn : ℓ ≤ n) (e : EE ℓ →ᵃⁱ[ℝ] EE n) :
    ∃ (Φ : EE ℓ × (Fin (n - ℓ) → ℝ) → EE n) (Ψ : EE n → EE ℓ × (Fin (n - ℓ) → ℝ)),
      MeasurePreserving Φ volume volume ∧ Continuous Φ ∧ Continuous Ψ ∧
      (∀ x, Φ (Ψ x) = x) ∧ (∀ s, Φ (s, 0) = e s) ∧
      (∀ p q : EE ℓ × (Fin (n - ℓ) → ℝ), ∀ l : ℝ,
        Φ ((1 - l) • p + l • q) = (1 - l) • Φ p + l • Φ q) ∧
      (∀ p q : EE ℓ × (Fin (n - ℓ) → ℝ),
        ‖Φ p - Φ q‖ ^ 2 = ‖p.1 - q.1‖ ^ 2 + ∑ j, (p.2 j - q.2 j) ^ 2) := by
  set m := n - ℓ
  set L := e.linearIsometry
  set a := e 0
  have he : ∀ s, e s = L s + a := fun s => by simpa using e.map_vadd 0 s
  set W : Submodule ℝ (EE n) := LinearMap.range L.toLinearMap
  have hW : Module.finrank ℝ W = ℓ := by
    rw [LinearMap.finrank_range_of_inj L.injective, finrank_euclideanSpace_fin]
  have hWp : Module.finrank ℝ Wᗮ = m := by
    have := W.finrank_add_finrank_orthogonal
    rw [hW, finrank_euclideanSpace_fin] at this
    omega
  set bp : OrthonormalBasis (Fin m) ℝ Wᗮ := (stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hWp)
  set v : Fin ℓ ⊕ Fin m → EE n :=
    Sum.elim (fun i => L (EuclideanSpace.single i 1)) (fun j => (bp j : EE n)) with hv_def
  have hLW : ∀ s, L s ∈ W := fun s => LinearMap.mem_range_self _ s
  have hv : Orthonormal ℝ v := by
    classical
    rw [orthonormal_iff_ite]
    rintro (i | j) (i' | j')
    · simp only [hv_def, Sum.elim_inl, LinearIsometry.inner_map_map, Sum.inl.injEq]
      exact (orthonormal_iff_ite.1 EuclideanSpace.orthonormal_single) i i'
    · simp only [hv_def, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, if_false]
      exact Submodule.inner_right_of_mem_orthogonal (hLW _) (bp j').2
    · simp only [hv_def, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, if_false]
      exact Submodule.inner_left_of_mem_orthogonal (hLW _) (bp j).2
    · simp only [hv_def, Sum.elim_inr, Sum.inr.injEq]
      rw [← Submodule.coe_inner]
      exact (orthonormal_iff_ite.1 bp.orthonormal) j j'
  have hcard : Fintype.card (Fin ℓ ⊕ Fin m) = Module.finrank ℝ (EE n) := by
    simp [m]; omega
  set B : OrthonormalBasis (Fin ℓ ⊕ Fin m) ℝ (EE n) :=
    OrthonormalBasis.mk hv (hv.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  have hB : ∀ i, B i = v i := fun i => by simp [B]
  set Φ : EE ℓ × (Fin m → ℝ) → EE n := fun p =>
    a + B.repr.symm (WithLp.toLp 2 (Sum.elim (WithLp.ofLp p.1) p.2)) with hΦ_def
  set Ψ : EE n → EE ℓ × (Fin m → ℝ) := fun x =>
    (WithLp.toLp 2 (fun i => B.repr (x - a) (Sum.inl i)), fun j => B.repr (x - a) (Sum.inr j))
    with hΨ_def
  have hrepr : ∀ s, B.repr (L s) = WithLp.toLp 2 (Sum.elim (WithLp.ofLp s) (0 : Fin m → ℝ)) := by
    intro s
    ext k
    rw [B.repr_apply_apply, hB]
    rcases k with i | j
    · simp [hv_def, EuclideanSpace.inner_single_left]
    · simp only [hv_def, Sum.elim_inr, Pi.zero_apply]
      exact Submodule.inner_left_of_mem_orthogonal (hLW s) (bp j).2
  set Λ : EE ℓ × (Fin m → ℝ) → EE n := fun p =>
    B.repr.symm (WithLp.toLp 2 (Sum.elim (WithLp.ofLp p.1) p.2)) with hΛ_def
  have hΦΛ : ∀ p, Φ p = a + Λ p := fun p => rfl
  have hΛadd : ∀ p q, Λ (p + q) = Λ p + Λ q := by
    intro p q
    simp only [hΛ_def, ← map_add]
    congr 1; ext k; rcases k with i | j <;> simp
  have hΛsmul : ∀ (c : ℝ) p, Λ (c • p) = c • Λ p := by
    intro c p
    simp only [hΛ_def, ← map_smul]
    congr 1; ext k; rcases k with i | j <;> simp
  have hΛsub : ∀ p q, Λ (p - q) = Λ p - Λ q := by
    intro p q
    have := hΛadd q (p - q)
    rw [add_sub_cancel] at this
    rw [this]; abel
  refine ⟨Φ, Ψ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : MeasurePreserving (Prod.map (WithLp.ofLp : EE ℓ → (Fin ℓ → ℝ))
        (id : (Fin m → ℝ) → (Fin m → ℝ))) volume volume :=
      (PiLp.volume_preserving_ofLp (Fin ℓ)).prod (MeasurePreserving.id volume)
    have h2 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : Fin ℓ ⊕ Fin m => ℝ)).symm volume volume :=
      (volume_measurePreserving_sumPiEquivProdPi _).symm
    have h3 : MeasurePreserving (WithLp.toLp 2 : (Fin ℓ ⊕ Fin m → ℝ) →
        EuclideanSpace ℝ (Fin ℓ ⊕ Fin m)) volume volume := PiLp.volume_preserving_toLp _
    have h4 := B.repr.symm.measurePreserving
    have h5 := measurePreserving_add_left (volume : Measure (EE n)) a
    convert h5.comp (h4.comp (h3.comp (h2.comp h1))) using 1
    ext p <;> rfl
  · have hin : Continuous fun p : EE ℓ × (Fin m → ℝ) => Sum.elim (WithLp.ofLp p.1) p.2 := by
      refine continuous_pi fun k => ?_
      rcases k with i | j
      · exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
      · exact (continuous_apply j).comp continuous_snd
    exact continuous_const.add (B.repr.symm.continuous.comp ((PiLp.continuous_toLp 2 _).comp hin))
  · have hc : Continuous fun x : EE n => B.repr (x - a) :=
      B.repr.continuous.comp (continuous_id.sub continuous_const)
    refine Continuous.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
      (continuous_pi fun j => ?_)
    · exact (continuous_apply _).comp ((PiLp.continuous_ofLp 2 _).comp hc)
    · exact (continuous_apply _).comp ((PiLp.continuous_ofLp 2 _).comp hc)
  · intro x
    have : WithLp.toLp 2 (Sum.elim (WithLp.ofLp (Ψ x).1) (Ψ x).2) = B.repr (x - a) := by
      ext k; rcases k with i | j <;> rfl
    rw [hΦ_def]
    simp only
    rw [this, LinearIsometryEquiv.symm_apply_apply, add_sub_cancel]
  · intro s
    rw [hΦ_def]
    simp only
    rw [← hrepr, LinearIsometryEquiv.symm_apply_apply, he, add_comm]
  · intro p q l
    rw [hΦΛ, hΦΛ, hΦΛ, hΛadd, hΛsmul, hΛsmul]
    module
  · intro p q
    rw [hΦΛ, hΦΛ, add_sub_add_left_eq_sub, ← hΛsub, hΛ_def]
    simp only
    rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_sum_type]
    simp [Real.norm_eq_abs, sq_abs]

/-- For a compact set `K`, the volume of the sections `s ↦ |K_s|` is upper semicontinuous. -/
theorem section_volume_usc {X : Type*} [TopologicalSpace X] [T2Space X] {m : ℕ}
    {K : Set (X × (Fin m → ℝ))} (hK : IsCompact K) (s0 : X) {T : ℝ≥0∞}
    (hT : volume (Prod.mk s0 ⁻¹' K) < T) :
    ∀ᶠ s in 𝓝 s0, volume (Prod.mk s ⁻¹' K) < T := by
  obtain ⟨U, hsub, hU, hUT⟩ := Set.exists_isOpen_lt_of_lt _ _ hT
  have hC : IsCompact (K ∩ (univ ×ˢ Uᶜ)) :=
    hK.inter_right (isClosed_univ.prod hU.isClosed_compl)
  have hCl : IsClosed (Prod.fst '' (K ∩ (univ ×ˢ Uᶜ))) := (hC.image continuous_fst).isClosed
  have hs0 : s0 ∉ Prod.fst '' (K ∩ (univ ×ˢ Uᶜ)) := by
    rintro ⟨⟨s, y⟩, ⟨hK', -, hy⟩, rfl⟩
    exact hy (hsub hK')
  filter_upwards [hCl.isOpen_compl.mem_nhds hs0] with s hs
  refine lt_of_le_of_lt (measure_mono fun y hy => ?_) hUT
  by_contra hyU
  exact hs ⟨(s, y), ⟨hy, mem_univ _, hyU⟩, rfl⟩

/-- **Marginal of a convex body.** -/
theorem exists_marginal {ℓ n : ℕ} (hℓn : ℓ ≤ n) (e : EE ℓ →ᵃⁱ[ℝ] EE n) {Q : Set (EE n)}
    (hQc : IsCompact Q) (hQv : Convex ℝ Q) :
    ∃ (proj : EE n → EE ℓ) (ψ : EE ℓ → ℝ), Measurable proj ∧
      (∀ x s, dist x (e (proj x)) ≤ dist x (e s)) ∧ (∀ s, 0 ≤ ψ s) ∧ LogConcave ψ ∧
      UpperSemicontinuous ψ ∧ Bornology.IsBounded (Function.support ψ) ∧
      ∀ G : EE ℓ → ℝ≥0∞, Measurable G →
        ∫⁻ x in Q, G (proj x) = ∫⁻ s, G s * ENNReal.ofReal (ψ s) := by
  obtain ⟨Φ, Ψ, hΦm, hΦc, hΨc, hΦΨ, hΦ0, hΦaff, hΦn⟩ := exists_coords hℓn e
  have hinj : Function.Injective Φ := by
    intro p q h
    have h2 := hΦn p q
    rw [h, sub_self, norm_zero] at h2
    have h3 : ‖p.1 - q.1‖ ^ 2 = 0 ∧ ∑ j, (p.2 j - q.2 j) ^ 2 = 0 := by
      constructor <;> nlinarith [sq_nonneg ‖p.1 - q.1‖,
        Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => sq_nonneg (p.2 j - q.2 j))]
    have h4 : p.1 = q.1 := by
      have := h3.1; rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at this; exact this
    have h5 : p.2 = q.2 := by
      funext j
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j (_ : j ∈ Finset.univ) => sq_nonneg (p.2 j - q.2 j))).1 h3.2 j (Finset.mem_univ _)
      rw [sq_eq_zero_iff, sub_eq_zero] at this; exact this
    exact Prod.ext h4 h5
  have hΨΦ : ∀ p, Ψ (Φ p) = p := fun p => hinj (hΦΨ (Φ p))
  set Q' := Φ ⁻¹' Q with hQ'_def
  have hQ'eq : Q' = Ψ '' Q := by
    ext p; constructor
    · intro hp; exact ⟨Φ p, hp, hΨΦ p⟩
    · rintro ⟨x, hx, rfl⟩; show Φ (Ψ x) ∈ Q; rw [hΦΨ]; exact hx
  have hQ'c : IsCompact Q' := hQ'eq ▸ hQc.image hΨc
  have hQ'm : MeasurableSet Q' := hQ'c.isClosed.measurableSet
  have hQ'v : Convex ℝ Q' := by
    intro p hp q hq a b ha hb hab
    have : a = 1 - b := by linarith
    subst this
    show Φ _ ∈ Q
    rw [hΦaff]; exact hQv hp hq ha hb hab
  set ψ : EE ℓ → ℝ := fun s => (volume (Prod.mk s ⁻¹' Q')).toReal with hψ_def
  have hfin : ∀ s, volume (Prod.mk s ⁻¹' Q') ≠ ∞ := by
    intro s
    refine ne_top_of_le_ne_top ((hQ'c.image continuous_snd).measure_lt_top).ne
      (measure_mono ?_)
    intro y hy; exact ⟨(s, y), hy, rfl⟩
  refine ⟨fun x => (Ψ x).1, ψ, (continuous_fst.comp hΨc).measurable, ?_, fun s => ENNReal.toReal_nonneg,
    ?_, ?_, ?_, ?_⟩
  · intro x s
    have h1 := hΦn (Ψ x) ((Ψ x).1, 0)
    have h2 := hΦn (Ψ x) (s, 0)
    rw [hΦΨ, hΦ0] at h1 h2
    simp only [sub_self, norm_zero, Pi.zero_apply, sub_zero] at h1 h2
    rw [dist_eq_norm, dist_eq_norm]
    have : ‖x - e (Ψ x).1‖ ^ 2 ≤ ‖x - e s‖ ^ 2 := by
      rw [h1, h2]; nlinarith [sq_nonneg ‖(Ψ x).1 - s‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  · intro x y l hl0 hl1
    have h := Waist.brunn_section_logConcave hQ'v hQ'm hl0 hl1 x y
    have h' := ENNReal.toReal_mono (hfin _) h
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h'
    exact h'
  · intro s0 y hy
    have hT : volume (Prod.mk s0 ⁻¹' Q') < ENNReal.ofReal y := by
      rw [← ENNReal.ofReal_toReal (hfin s0)]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hy)).2 hy
    filter_upwards [section_volume_usc hQ'c s0 hT] with s hs
    exact (ENNReal.toReal_lt_of_lt_ofReal hs)
  · refine (hQ'c.image continuous_fst).isBounded.subset ?_
    intro s hs
    by_contra hns
    apply hs
    have : Prod.mk s ⁻¹' Q' = ∅ := by
      ext y; simp only [mem_preimage, mem_empty_iff_false, iff_false]
      intro hy; exact hns ⟨(s, y), hy, rfl⟩
    simp [ψ, this]
  · intro G hG
    have hfm : Measurable (Q.indicator fun x => G (Ψ x).1) :=
      (hG.comp (continuous_fst.comp hΨc).measurable).indicator hQc.isClosed.measurableSet
    rw [← lintegral_indicator hQc.isClosed.measurableSet, ← hΦm.lintegral_comp hfm]
    have hcomp : (fun p => Q.indicator (fun x => G (Ψ x).1) (Φ p)) =
        Q'.indicator (fun p => G p.1) := by
      funext p
      by_cases hp : p ∈ Q'
      · rw [indicator_of_mem hp, indicator_of_mem (show Φ p ∈ Q from hp), hΨΦ]
      · rw [indicator_of_notMem hp, indicator_of_notMem (show Φ p ∉ Q from hp)]
    have hgm : Measurable (Q'.indicator fun p : EE ℓ × (Fin (n - ℓ) → ℝ) => G p.1) :=
      (hG.comp measurable_fst).indicator hQ'm
    rw [hcomp, Measure.volume_eq_prod, lintegral_prod _ hgm.aemeasurable]
    refine lintegral_congr fun s => ?_
    have : (fun y => Q'.indicator (fun p => G p.1) (s, y)) =
        (Prod.mk s ⁻¹' Q').indicator (fun _ => G s) := by
      funext y
      by_cases hy : (s, y) ∈ Q'
      · rw [indicator_of_mem hy, indicator_of_mem (show y ∈ Prod.mk s ⁻¹' Q' from hy)]
      · rw [indicator_of_notMem hy, indicator_of_notMem (show y ∉ Prod.mk s ⁻¹' Q' from hy)]
    rw [this, lintegral_indicator (measurable_prodMk_left hQ'm), setLIntegral_const,
      ENNReal.ofReal_toReal (hfin s)]

end Klartag

end
