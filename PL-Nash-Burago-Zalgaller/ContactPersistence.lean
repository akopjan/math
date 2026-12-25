module

public import WaveNoCollision

@[expose] public section

/-! Persistence of the differential conditions (27) and (28), with an
arbitrarily small loss, for exterior maps whose derivatives cluster only at
values comparable with the old derivative. -/

noncomputable section
open Set Filter Topology Metric Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

/-- Linear isometries from a fixed Euclidean space have convergent
subsequences whose limits are isometries. -/
theorem isometry_subseq {r : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (L : ℕ → PL.𝔼 r →ₗᵢ[ℝ] F) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L₀ : PL.𝔼 r →ₗᵢ[ℝ] F,
      Tendsto (fun j => (L (φ j)).toContinuousLinearMap) atTop (𝓝 L₀.toContinuousLinearMap) := by
  obtain ⟨B,_,φ,hφ,hB⟩ := (isCompact_closedBall (0 : PL.𝔼 r →L[ℝ] F) 1).tendsto_subseq
    (x := fun j => (L j).toContinuousLinearMap)
    (fun j => by rw [mem_closedBall_zero_iff]; exact (L j).norm_toContinuousLinearMap_le)
  have hn (z) : ‖B z‖ = ‖z‖ := by
    have h1 : Tendsto (fun j => ‖(L (φ j)).toContinuousLinearMap z‖) atTop (𝓝 ‖B z‖) :=
      (((ContinuousLinearMap.apply ℝ F z).continuous.tendsto B).comp hB).norm
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun j => ((L (φ j)).norm_map z).symm)
  exact ⟨φ,hφ,⟨B.toLinearMap,hn⟩,hB⟩

/-- A family of vectors `p i - y` cannot lose rank in the limit when the limit
point is separated from the `p i` by a functional. -/
theorem span_finrank_limit {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (p : ι → E) (y y₀ : E) (ell : E →ₗ[ℝ] ℝ)
    (hell : ∀ i, ell (p i-y₀) = 1) :
    Module.finrank ℝ (Submodule.span ℝ (range fun i => p i-y)) ≤
      Module.finrank ℝ (Submodule.span ℝ (range fun i => p i-y₀)) := by
  let P (z : E) : (ι → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ (fun i => p i-z)
  have hr (z) : LinearMap.range (P z) = Submodule.span ℝ (range fun i => p i-z) :=
    Fintype.range_linearCombination ℝ _
  have hk : LinearMap.ker (P y₀) ≤ LinearMap.ker (P y) := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    have hc' : ∑ i, c i • (p i-y₀) = 0 := hc
    have hs : ∑ i, c i = 0 := by
      have := congrArg ell hc'
      simpa [map_sum,hell] using this
    change ∑ i, c i • (p i-y) = 0
    have h1 : ∀ i, c i • (p i-y) = c i • (p i-y₀)+c i • (y₀-y) := fun i => by
      rw [← smul_add]; congr 1; abel
    rw [Finset.sum_congr rfl fun i _ => h1 i,Finset.sum_add_distrib,hc',← Finset.sum_smul,hs,
      zero_smul,add_zero]
  have h1 := (P y).finrank_range_add_finrank_ker
  have h2 := (P y₀).finrank_range_add_finrank_ker
  have h3 := Submodule.finrank_mono hk
  rw [hr] at h1 h2
  omega

variable {n N : ℕ} {X : Polyhedron n} {st : SkeletonState X N} {σ : X.K.faces}
  {V : ℕ → PL.𝔼 n → PL.𝔼 N} {G : Set (PL.𝔼 n)}

namespace SkeletonState.ExteriorSequence

/-- Contact frames at admissible points of the new maps converge to contact
frames at an old admissible point. -/
theorem frame_limit (A : st.ExteriorSequence σ V G) (hσ : σ.val ∉ st.S)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (I : Finset (Fin st.numMarks))
    (y : ℕ → PL.𝔼 n) (hy : ∀ j, y j ∈ st.adm σ (V (k j)))
    (hact : ∀ j, ∀ i ∈ I, (st.marks i).p ∈ simplex σ.val ∧
      contactDefect X σ (V (k j)) (st.marks i) (y j) = 0)
    (r : ℕ) (L : ℕ → PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n)
    (hL : ∀ j, LinearMap.range (L j).toLinearMap = Submodule.span ℝ
      {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart σ (st.marks i).p-y j}) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y₀ ∈ st.extAdm σ, ∃ L₀ : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n,
      Tendsto (fun j => y (φ j)) atTop (𝓝 y₀) ∧
      Tendsto (fun j => V (k (φ j)) (y (φ j))) atTop (𝓝 (st.extMap σ y₀)) ∧
      Tendsto (fun j => (L (φ j)).toContinuousLinearMap) atTop (𝓝 L₀.toContinuousLinearMap) ∧
      (∀ i ∈ I, (st.marks i).p ∈ simplex σ.val ∧
        contactDefect X σ (st.extMap σ) (st.marks i) y₀ = 0) ∧
      LinearMap.range L₀.toLinearMap = Submodule.span ℝ
        {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart σ (st.marks i).p-y₀} := by
  classical
  obtain ⟨φ₁,hφ₁,y₀,hy₀,hlim,hV,hact₀⟩ := A.adm_limit hσ k hk y hy
  obtain ⟨φ₂,hφ₂,L₀,hL₀⟩ := isometry_subseq fun j => L (φ₁ j)
  have hφ₂' := hφ₂.tendsto_atTop
  have hI₀ : ∀ i ∈ I, (st.marks i).p ∈ simplex σ.val ∧
      contactDefect X σ (st.extMap σ) (st.marks i) y₀ = 0 := by
    obtain ⟨j,hj⟩ := hact₀.exists
    exact fun i hi => ⟨(hact (φ₁ j) i hi).1,hj i (hact (φ₁ j) i hi).1 (hact (φ₁ j) i hi).2⟩
  have hset (z : PL.𝔼 n) : {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart σ (st.marks i).p-z} =
      range fun i : I => X.chart σ (st.marks i.val).p-z := by
    ext v
    constructor
    · rintro ⟨i,hi,rfl⟩; exact ⟨⟨i,hi⟩,rfl⟩
    · rintro ⟨i,rfl⟩; exact ⟨i.val,i.property,rfl⟩
  refine ⟨φ₁ ∘ φ₂,hφ₁.comp hφ₂,y₀,hy₀,L₀,hlim.comp hφ₂',hV.comp hφ₂',hL₀,hI₀,?_⟩
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Submodule.span_le]
    rintro v ⟨i,hi,rfl⟩
    -- the preimages of the contact directions are bounded, hence converge
    have hmem (j) : ∃ z, L (φ₁ (φ₂ j)) z = X.chart σ (st.marks i).p-y (φ₁ (φ₂ j)) := by
      have : X.chart σ (st.marks i).p-y (φ₁ (φ₂ j)) ∈ LinearMap.range (L (φ₁ (φ₂ j))).toLinearMap := by
        rw [hL]; exact Submodule.subset_span ⟨i,hi,rfl⟩
      exact this
    choose z hz using hmem
    have hyl : Tendsto (fun j => X.chart σ (st.marks i).p-y (φ₁ (φ₂ j))) atTop
        (𝓝 (X.chart σ (st.marks i).p-y₀)) := tendsto_const_nhds.sub (hlim.comp hφ₂')
    obtain ⟨R,hR⟩ := hyl.norm.bddAbove_range
    obtain ⟨z₀,_,ψ,hψ,hz₀⟩ := (isCompact_closedBall (0 : PL.𝔼 r) R).tendsto_subseq (x := z)
      (fun j => by
        rw [mem_closedBall_zero_iff,← (L (φ₁ (φ₂ j))).norm_map,hz]
        exact hR ⟨j,rfl⟩)
    refine ⟨z₀,?_⟩
    have h1 := ((isBoundedBilinearMap_apply (𝕜 := ℝ).continuous.tendsto
      (L₀.toContinuousLinearMap,z₀)).comp
        ((hL₀.comp hψ.tendsto_atTop).prodMk_nhds hz₀))
    exact tendsto_nhds_unique h1 ((hyl.comp hψ.tendsto_atTop).congr fun j => (hz (ψ j)).symm)
  · obtain ⟨ell,hell⟩ := st.active_mass_functional σ hσ y₀ hy₀
    have h1 := span_finrank_limit (fun i : I => X.chart σ (st.marks i.val).p) (y 0) y₀ ell
      (fun i => hell i.val (hI₀ i.val i.property).1 (hI₀ i.val i.property).2)
    have h2 (M : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n) : Module.finrank ℝ (LinearMap.range M.toLinearMap) = r := by
      rw [LinearMap.finrank_range_of_inj M.injective]; simp
    rw [h2,hset,← h2 (L 0),hL 0,hset]
    exact h1

/-- The old derivative does not reach unit speed. -/
theorem old_deriv_lt (_ : st.ExteriorSequence σ V G) (hσ : σ.val ∉ st.S)
    (y : PL.𝔼 n) (hy : y ∈ st.extDom σ) (v : PL.𝔼 n) (hv : v ≠ 0) :
    ‖fderiv ℝ (st.extMap σ) y v‖ < ‖v‖ := by
  obtain ⟨c,hc,hc1,hs⟩ := st.extMap_strict_short σ hσ
  have h1 : ‖fderiv ℝ (st.extMap σ) y‖ ≤ (⟨c,hc⟩ : NNReal) :=
    norm_fderiv_le_of_lipschitzOn ℝ ((st.extDom_open σ hσ).mem_nhds hy)
      (LipschitzOnWith.of_dist_le_mul hs)
  have h2 := (fderiv ℝ (st.extMap σ) y).le_opNorm v
  have h3 := norm_pos_iff.mpr hv
  have h4 : ‖fderiv ℝ (st.extMap σ) y‖ ≤ c := h1
  nlinarith

theorem new_deriv_lt (A : st.ExteriorSequence σ V G) (hσ : σ.val ∉ st.S) (m : ℕ)
    (y : PL.𝔼 n) (hy : y ∈ st.extDom σ) (v : PL.𝔼 n) (hv : v ≠ 0) :
    ‖fderiv ℝ (V m) y v‖ < ‖v‖ := by
  obtain ⟨c,hc,hc1,hs⟩ := A.short m
  have h1 : ‖fderiv ℝ (V m) y‖ ≤ (⟨c,hc⟩ : NNReal) :=
    norm_fderiv_le_of_lipschitzOn ℝ ((st.extDom_open σ hσ).mem_nhds hy)
      (LipschitzOnWith.of_dist_le_mul hs)
  have h2 := (fderiv ℝ (V m) y).le_opNorm v
  have h3 := norm_pos_iff.mpr hv
  have h4 : ‖fderiv ℝ (V m) y‖ ≤ c := h1
  nlinarith

theorem tendsto_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {M : ℕ → E →L[ℝ] F} {M₀ : E →L[ℝ] F}
    {z : ℕ → E} {z₀ : E} (hM : Tendsto M atTop (𝓝 M₀)) (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun j => M j (z j)) atTop (𝓝 (M₀ z₀)) :=
  (isBoundedBilinearMap_apply (𝕜 := ℝ).continuous.tendsto (M₀,z₀)).comp (hM.prodMk_nhds hz)

theorem contactSpan_of_subset {y₀ : PL.𝔼 n} {I : Finset (Fin st.numMarks)}
    (hI : ∀ i ∈ I, (st.marks i).p ∈ simplex σ.val ∧
      contactDefect X σ (st.extMap σ) (st.marks i) y₀ = 0) {r : ℕ} {L : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n}
    (hL : LinearMap.range L.toLinearMap = Submodule.span ℝ
      {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart σ (st.marks i).p-y₀}) (z : PL.𝔼 r) :
    L z ∈ st.contactSpan σ y₀ := by
  have h1 : L z ∈ LinearMap.range L.toLinearMap := ⟨z,rfl⟩
  rw [hL] at h1
  refine Submodule.span_mono ?_ h1
  rintro v ⟨i,hi,rfl⟩
  exact ⟨i,(hI i hi).1,(hI i hi).2,rfl⟩

set_option maxHeartbeats 1000000 in
/-- Condition (27) survives with any larger tolerance. -/
theorem contact_eventually (A : st.ExteriorSequence σ V G) (hσ : σ.val ∉ st.S)
    (hW : st.WaveLimit σ V) (η : ℝ) (hη : st.η₀ < η) :
    ∀ᶠ m in atTop, st.ContactOK σ (V m) η := by
  classical
  have hη0 := st.η₀_pos
  have hmain (I : Finset (Fin st.numMarks)) (r : Fin (n+1)) : ∀ᶠ m in atTop,
      ∀ y ∈ st.adm σ (V m), I.Nonempty →
      (∀ i ∈ I, (st.marks i).p ∈ simplex σ.val ∧ contactDefect X σ (V m) (st.marks i) y = 0) →
      ∀ (L : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n) (W : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 N),
        LinearMap.range L.toLinearMap = Submodule.span ℝ
          {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart σ (st.marks i).p-y} →
        (∀ i ∈ I, ∀ u : PL.𝔼 r, L u = X.chart σ (st.marks i).p-y →
          W u = (st.marks i).q-V m y) →
        DiffContactCond η (fderiv ℝ (V m) y) L W := by
    by_contra hn
    obtain ⟨k,hk,h⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
    push_neg at h
    choose y hy hI hact L W hL hW' hbad using h
    obtain ⟨φ₁,hφ₁,y₀,hy₀,L₀,hylim,hVlim,hLlim,hI₀,hL₀⟩ :=
      A.frame_limit hσ k hk.tendsto_atTop I y hy hact r L hL
    obtain ⟨φ₂,hφ₂,W₀,hWlim⟩ := isometry_subseq fun j => W (φ₁ j)
    have hφ₂' := hφ₂.tendsto_atTop
    obtain ⟨S,_,_,_,hcl⟩ := hW y₀ hy₀
    obtain ⟨φ₃,hφ₃,B,_,hBc,hBlim⟩ := hcl (fun j => k (φ₁ (φ₂ j)))
      (hk.tendsto_atTop.comp (hφ₁.tendsto_atTop.comp hφ₂')) (fun j => y (φ₁ (φ₂ j)))
      (hylim.comp hφ₂')
    have hφ₃' := hφ₃.tendsto_atTop
    let χ (j : ℕ) := φ₁ (φ₂ (φ₃ j))
    have hy3 : Tendsto (fun j => y (χ j)) atTop (𝓝 y₀) := (hylim.comp hφ₂').comp hφ₃'
    have hV3 : Tendsto (fun j => V (k (χ j)) (y (χ j))) atTop (𝓝 (st.extMap σ y₀)) :=
      (hVlim.comp hφ₂').comp hφ₃'
    have hL3 : Tendsto (fun j => (L (χ j)).toContinuousLinearMap) atTop
        (𝓝 L₀.toContinuousLinearMap) := (hLlim.comp hφ₂').comp hφ₃'
    have hW3 : Tendsto (fun j => (W (χ j)).toContinuousLinearMap) atTop
        (𝓝 W₀.toContinuousLinearMap) := hWlim.comp hφ₃'
    let D₀ := fderiv ℝ (st.extMap σ) y₀
    have hLT := contactSpan_of_subset hI₀ hL₀
    have hold := st.old_contact σ hσ y₀ (by have := hy₀; rwa [st.extAdm_eq σ hσ] at this) I (hI 0) hI₀
      r L₀ W₀ hL₀ (by
        intro i hi u hu
        have hmem (j) : ∃ z, L (χ j) z = X.chart σ (st.marks i).p-y (χ j) := by
          have : X.chart σ (st.marks i).p-y (χ j) ∈ LinearMap.range (L (χ j)).toLinearMap := by
            rw [hL]; exact Submodule.subset_span ⟨i,hi,rfl⟩
          exact this
        choose z hz using hmem
        have hzu : Tendsto z atTop (𝓝 u) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          have h1 : Tendsto (fun j => ‖(X.chart σ (st.marks i).p-y (χ j))-
              (L (χ j)).toContinuousLinearMap u‖) atTop
              (𝓝 ‖(X.chart σ (st.marks i).p-y₀)-L₀.toContinuousLinearMap u‖) :=
            ((tendsto_const_nhds.sub hy3).sub (tendsto_apply hL3 tendsto_const_nhds)).norm
          have h2 : ‖(X.chart σ (st.marks i).p-y₀)-L₀.toContinuousLinearMap u‖ = 0 := by
            change ‖_-L₀ u‖ = 0
            rw [hu,sub_self,norm_zero]
          rw [h2] at h1
          refine h1.congr fun j => ?_
          rw [← hz j]
          change ‖L (χ j) (z j)-L (χ j) u‖ = _
          rw [← map_sub,(L (χ j)).norm_map]
        have h1 := tendsto_apply hW3 hzu
        exact tendsto_nhds_unique h1 ((tendsto_const_nhds.sub hV3).congr fun j =>
          (hW' (χ j) i hi (z j) (hz j)).symm))
    have hdom (j) : y j ∈ st.extDom σ := (hy j).1
    -- a unit vector violating one of the two inequalities
    have hviol (j) : ∃ u : PL.𝔼 r, ‖u‖ = 1 ∧
        (η^2 ≤ 1-‖fderiv ℝ (V (k j)) (y j) (L j u)‖^2 ∨
          η^2*(1-‖fderiv ℝ (V (k j)) (y j) (L j u)‖^2) ≤
            ‖W j u-fderiv ℝ (V (k j)) (y j) (L j u)‖^2) := by
      by_contra hno
      push_neg at hno
      let M : PL.𝔼 r →ₗ[ℝ] PL.𝔼 N := (fderiv ℝ (V (k j)) (y j)).toLinearMap ∘ₗ (L j).toLinearMap
      have hscale (u : PL.𝔼 r) (hu : u ≠ 0) : ∃ v : PL.𝔼 r, ‖v‖ = 1 ∧ u = ‖u‖ • v :=
        ⟨‖u‖⁻¹ • u,norm_smul_inv_norm hu,by
          rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu),one_smul]⟩
      apply hbad j
      refine ⟨fun u => ?_,fun u hu => ?_,fun u => ?_⟩
      · by_cases hu : u = 0
        · simp [hu]
        obtain ⟨v,hv,he⟩ := hscale u hu
        have h1 := (hno v hv).1.le
        have h2 : ‖fderiv ℝ (V (k j)) (y j) (L j u)‖ =
            ‖u‖*‖fderiv ℝ (V (k j)) (y j) (L j v)‖ := by
          conv_lhs => rw [he]
          rw [map_smul,map_smul,norm_smul,norm_norm]
        rw [h2,mul_pow]
        nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖u‖)]
      · have := A.new_deriv_lt hσ (k j) (y j) (hdom j) (L j u)
          (fun h => hu ((L j).injective (h.trans (L j).map_zero.symm)))
        rwa [(L j).norm_map] at this
      · by_cases hu : u = 0
        · simp [hu]
        obtain ⟨v,hv,he⟩ := hscale u hu
        have h1 := (hno v hv).2.le
        have h2 : ‖fderiv ℝ (V (k j)) (y j) (L j u)‖ =
            ‖u‖*‖fderiv ℝ (V (k j)) (y j) (L j v)‖ := by
          conv_lhs => rw [he]
          rw [map_smul,map_smul,norm_smul,norm_norm]
        have h3 : ‖W j u-fderiv ℝ (V (k j)) (y j) (L j u)‖ =
            ‖u‖*‖W j v-fderiv ℝ (V (k j)) (y j) (L j v)‖ := by
          conv_lhs => rw [he]
          rw [map_smul,map_smul,map_smul,← smul_sub,norm_smul,norm_norm]
        rw [h2,h3,mul_pow,mul_pow]
        nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖u‖)]
    choose u hu hor using hviol
    obtain ⟨u₀,hu₀,ψ,hψ,hulim⟩ := (isCompact_sphere (0 : PL.𝔼 r) 1).tendsto_subseq
      (x := fun j => u (χ j)) (fun j => by rw [mem_sphere_zero_iff_norm]; exact hu _)
    have hψ' := hψ.tendsto_atTop
    have hu₀' : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀
    have hM : Tendsto (fun j => fderiv ℝ (V (k (χ (ψ j)))) (y (χ (ψ j))) (L (χ (ψ j)) (u (χ (ψ j)))))
        atTop (𝓝 (D₀ (L₀ u₀))) := by
      have h1 := tendsto_apply (hBlim.comp hψ') (tendsto_apply (hL3.comp hψ') hulim)
      have h2 : B (L₀.toContinuousLinearMap u₀) = D₀ (L₀ u₀) := hBc.same _ (hLT u₀)
      rw [h2] at h1
      exact h1
    have hWu : Tendsto (fun j => W (χ (ψ j)) (u (χ (ψ j)))) atTop (𝓝 (W₀ u₀)) :=
      tendsto_apply (hW3.comp hψ') hulim
    have hu0ne : u₀ ≠ 0 := by rintro rfl; simp at hu₀'
    have hd0 := hold.defect_pos u₀ hu0ne
    have h1 := hold.defect_bound u₀
    have h2 := hold.slope_bound u₀
    rw [hu₀'] at hd0 h1 h2
    have hdpos : 0 < 1-‖D₀ (L₀ u₀)‖^2 := by nlinarith [norm_nonneg (D₀ (L₀ u₀))]
    have hηsq : st.η₀^2 < η^2 := pow_lt_pow_left₀ hη hη0.le two_ne_zero
    have hfr := (Eventually.of_forall fun j => hor (χ (ψ j))).frequently (f := atTop)
    rw [frequently_or_distrib] at hfr
    rcases hfr with hfr | hfr
    · have := le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds
        (tendsto_const_nhds.sub (hM.norm.pow 2)) hfr
      have h1' : 1^2-‖D₀ (L₀ u₀)‖^2 ≤ st.η₀^2*1^2 := h1
      linarith
    · have := le_of_tendsto_of_tendsto_of_frequently
        ((tendsto_const_nhds.sub (hM.norm.pow 2)).const_mul (η^2)) ((hWu.sub hM).norm.pow 2) hfr
      have h2' : ‖W₀ u₀-D₀ (L₀ u₀)‖^2 ≤ st.η₀^2*(1^2-‖D₀ (L₀ u₀)‖^2) := h2
      nlinarith
  filter_upwards [eventually_all.mpr fun I => eventually_all.mpr fun r => hmain I r] with m hm
  intro y hy I hI hact r L W hL hW'
  have hr : r < n+1 := by
    have := LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) L.injective
    simp only [finrank_euclideanSpace_fin] at this
    omega
  exact hm I ⟨r,hr⟩ y hy hI hact L W hL hW'

set_option maxHeartbeats 1000000 in
/-- Condition (28) survives with any larger tolerance. -/
theorem fan_eventually (A : st.ExteriorSequence σ V G) (hσ : σ.val ∉ st.S)
    (hbdry : ∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S)
    (hW : st.WaveLimit σ V) (η : ℝ) (hη : st.η₀ < η) :
    ∀ᶠ m in atTop, st.FanOK σ (V m) η := by
  classical
  have hη0 := st.η₀_pos
  have hmain (I : Finset (Fin st.numMarks)) (r : Fin (n+1)) : ∀ᶠ m in atTop,
      ∀ y ∈ st.adm σ (V m), I.Nonempty →
      (∀ i ∈ I, (st.marks i).p ∈ simplex σ.val ∧ contactDefect X σ (V m) (st.marks i) y = 0) →
      ∀ (L : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n),
        LinearMap.range L.toLinearMap = Submodule.span ℝ
          {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart σ (st.marks i).p-y} →
        ∀ h ∈ X.faceDir σ, (∀ z, ⟪L z,h⟫ = 0) → ∀ z s,
          |⟪fderiv ℝ (V m) y (L z),fderiv ℝ (V m) y h⟫| ≤
            Real.sqrt (‖z‖^2-‖fderiv ℝ (V m) y (L z)‖^2)*
              (η*‖fderiv ℝ (V m) y h-fderiv ℝ (V m) y (L s)‖) := by
    by_contra hn
    obtain ⟨k,hk,h⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
    push_neg at h
    choose y hy hI hact L hL h hh hLh z s hbad using h
    -- normalization
    have hz0 (j) : z j ≠ 0 := by
      intro h0
      have := hbad j
      rw [h0] at this
      simp at this
    have hq0 (j) : 0 < ‖h j‖+‖s j‖ := by
      by_contra hq
      have h1 : ‖h j‖ = 0 := by linarith [norm_nonneg (h j),norm_nonneg (s j)]
      have h2 : ‖s j‖ = 0 := by linarith [norm_nonneg (h j),norm_nonneg (s j)]
      have := hbad j
      rw [norm_eq_zero.mp h1,norm_eq_zero.mp h2] at this
      simp at this
    let z' (j) := ‖z j‖⁻¹ • z j
    let h' (j) := (‖h j‖+‖s j‖)⁻¹ • h j
    let s' (j) := (‖h j‖+‖s j‖)⁻¹ • s j
    have hz' (j) : ‖z' j‖ = 1 := norm_smul_inv_norm (hz0 j)
    have hnh (j) : ‖h' j‖ = (‖h j‖+‖s j‖)⁻¹*‖h j‖ := by
      rw [norm_smul,norm_inv,Real.norm_of_nonneg (hq0 j).le]
    have hns (j) : ‖s' j‖ = (‖h j‖+‖s j‖)⁻¹*‖s j‖ := by
      rw [norm_smul,norm_inv,Real.norm_of_nonneg (hq0 j).le]
    have hsum (j) : ‖h' j‖+‖s' j‖ = 1 := by
      rw [hnh,hns,← mul_add,inv_mul_cancel₀ (hq0 j).ne']
    have hbad' (j) : Real.sqrt (1-‖fderiv ℝ (V (k j)) (y j) (L j (z' j))‖^2)*
        (η*‖fderiv ℝ (V (k j)) (y j) (h' j)-fderiv ℝ (V (k j)) (y j) (L j (s' j))‖) ≤
        |⟪fderiv ℝ (V (k j)) (y j) (L j (z' j)),fderiv ℝ (V (k j)) (y j) (h' j)⟫| := by
      have hzp := norm_pos_iff.mpr (hz0 j)
      have hb := mul_le_mul_of_nonneg_left (hbad j).le
        (mul_pos (inv_pos.mpr hzp) (inv_pos.mpr (hq0 j))).le
      have e1 : 1-‖fderiv ℝ (V (k j)) (y j) (L j (z' j))‖^2 =
          (‖z j‖⁻¹)^2*(‖z j‖^2-‖fderiv ℝ (V (k j)) (y j) (L j (z j))‖^2) := by
        simp only [z',map_smul,norm_smul,norm_inv,norm_norm]
        field_simp
      have e2 : ‖fderiv ℝ (V (k j)) (y j) (h' j)-fderiv ℝ (V (k j)) (y j) (L j (s' j))‖ =
          (‖h j‖+‖s j‖)⁻¹*‖fderiv ℝ (V (k j)) (y j) (h j)-fderiv ℝ (V (k j)) (y j) (L j (s j))‖ := by
        simp only [h',s',map_smul]
        rw [← smul_sub,norm_smul,norm_inv,Real.norm_of_nonneg (hq0 j).le]
      have e3 : |⟪fderiv ℝ (V (k j)) (y j) (L j (z' j)),fderiv ℝ (V (k j)) (y j) (h' j)⟫| =
          ‖z j‖⁻¹*(‖h j‖+‖s j‖)⁻¹*
            |⟪fderiv ℝ (V (k j)) (y j) (L j (z j)),fderiv ℝ (V (k j)) (y j) (h j)⟫| := by
        simp only [z',h',map_smul,inner_smul_left,inner_smul_right,conj_trivial]
        rw [← mul_assoc,abs_mul,abs_of_pos (mul_pos (inv_pos.mpr (hq0 j)) (inv_pos.mpr hzp))]
        ring
      rw [e1,e2,e3,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_pos.mpr hzp).le]
      calc _ = ‖z j‖⁻¹*(‖h j‖+‖s j‖)⁻¹*(Real.sqrt (‖z j‖^2-
              ‖fderiv ℝ (V (k j)) (y j) (L j (z j))‖^2)*
              (η*‖fderiv ℝ (V (k j)) (y j) (h j)-fderiv ℝ (V (k j)) (y j) (L j (s j))‖)) := by ring
        _ ≤ _ := hb
    obtain ⟨φ₁,hφ₁,y₀,hy₀,L₀,hylim,hVlim,hLlim,hI₀,hL₀⟩ :=
      A.frame_limit hσ k hk.tendsto_atTop I y hy hact r L hL
    have hφ₁' := hφ₁.tendsto_atTop
    have hcpt := (isCompact_closedBall (0 : PL.𝔼 r) 1).prod
      ((isCompact_closedBall (0 : PL.𝔼 n) 1).prod (isCompact_closedBall (0 : PL.𝔼 r) 1))
    obtain ⟨⟨z₀,h₀,s₀⟩,_,φ₂,hφ₂,hlim⟩ := hcpt.tendsto_subseq
      (x := fun j => (z' (φ₁ j),h' (φ₁ j),s' (φ₁ j))) (fun j => by
        refine ⟨?_,?_,?_⟩ <;> simp only [mem_closedBall_zero_iff]
        · exact (hz' _).le
        · linarith [hsum (φ₁ j),norm_nonneg (s' (φ₁ j))]
        · linarith [hsum (φ₁ j),norm_nonneg (h' (φ₁ j))])
    have hφ₂' := hφ₂.tendsto_atTop
    have hzl : Tendsto (fun j => z' (φ₁ (φ₂ j))) atTop (𝓝 z₀) :=
      (continuous_fst.tendsto (z₀,h₀,s₀)).comp hlim
    have hhl : Tendsto (fun j => h' (φ₁ (φ₂ j))) atTop (𝓝 h₀) :=
      ((continuous_fst.comp continuous_snd).tendsto (z₀,h₀,s₀)).comp hlim
    have hsl : Tendsto (fun j => s' (φ₁ (φ₂ j))) atTop (𝓝 s₀) :=
      ((continuous_snd.comp continuous_snd).tendsto (z₀,h₀,s₀)).comp hlim
    obtain ⟨S,_,_,_,hcl⟩ := hW y₀ hy₀
    obtain ⟨φ₃,hφ₃,B,_,hBc,hBlim⟩ := hcl (fun j => k (φ₁ (φ₂ j)))
      (hk.tendsto_atTop.comp (hφ₁'.comp hφ₂')) (fun j => y (φ₁ (φ₂ j))) (hylim.comp hφ₂')
    have hφ₃' := hφ₃.tendsto_atTop
    have hL3 := (hLlim.comp hφ₂').comp hφ₃'
    let D₀ := fderiv ℝ (st.extMap σ) y₀
    have hLT := contactSpan_of_subset hI₀ hL₀
    have hBL (z) : B (L₀ z) = D₀ (L₀ z) := hBc.same _ (hLT z)
    have hz3 := hzl.comp hφ₃'
    have hh3 := hhl.comp hφ₃'
    have hs3 := hsl.comp hφ₃'
    have hz1 : ‖z₀‖ = 1 := tendsto_nhds_unique hzl.norm (tendsto_const_nhds.congr fun j => (hz' _).symm)
    have hsum0 : ‖h₀‖+‖s₀‖ = 1 := tendsto_nhds_unique (hhl.norm.add hsl.norm)
      (tendsto_const_nhds.congr fun j => (hsum _).symm)
    have hhdir : h₀ ∈ X.faceDir σ := ((X.faceDir σ).closed_of_finiteDimensional).mem_of_tendsto hhl
      (Eventually.of_forall fun j => (X.faceDir σ).smul_mem _ (hh _))
    have hperp (z) : ⟪L₀ z,h₀⟫ = 0 := by
      have h1 : Tendsto (fun j => ⟪L (φ₁ (φ₂ j)) z,h' (φ₁ (φ₂ j))⟫) atTop (𝓝 ⟪L₀ z,h₀⟫) :=
        Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_apply (hLlim.comp hφ₂') tendsto_const_nhds) hhl
      refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun j => ?_)
      simp only [h',inner_smul_right,hLh,mul_zero]
    have hold := st.old_fan σ hσ hbdry y₀ (by have := hy₀; rwa [st.extAdm_eq σ hσ] at this) I (hI 0) hI₀
      r L₀ hL₀ h₀ hhdir hperp z₀ s₀
    have hMz := tendsto_apply hBlim (tendsto_apply hL3 hz3)
    have hMh := tendsto_apply hBlim hh3
    have hMs := tendsto_apply hBlim (tendsto_apply hL3 hs3)
    have hin := le_of_tendsto_of_tendsto
      ((Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub (hMz.norm.pow 2)) |>.mul
        ((hMh.sub hMs).norm.const_mul η))
      (Filter.Tendsto.inner (𝕜 := ℝ) hMz hMh).abs
      (Eventually.of_forall fun j => hbad' (φ₁ (φ₂ (φ₃ j))))
    have hin' : Real.sqrt (1-‖B (L₀ z₀)‖^2)*(η*‖B h₀-B (L₀ s₀)‖) ≤ |⟪B (L₀ z₀),B h₀⟫| := hin
    rw [hBc.inner _ (hLT z₀),hBL z₀] at hin'
    rw [hz1,one_pow] at hold
    have hz₀ne : L₀ z₀ ≠ 0 := by
      intro h0
      have := L₀.norm_map z₀
      rw [h0,norm_zero,hz1] at this
      exact zero_ne_one this
    have hd := A.old_deriv_lt hσ y₀ (st.extAdm_sub σ hσ hy₀) (L₀ z₀) hz₀ne
    rw [L₀.norm_map,hz1] at hd
    have hsq : 0 < Real.sqrt (1-‖D₀ (L₀ z₀)‖^2) := Real.sqrt_pos.mpr (by
      nlinarith [norm_nonneg (D₀ (L₀ z₀))])
    have hvne : h₀-L₀ s₀ ≠ 0 := by
      intro h0
      have h1 : h₀ = L₀ s₀ := sub_eq_zero.mp h0
      have h2 : ⟪L₀ s₀,L₀ s₀⟫ = 0 := by have := hperp s₀; rwa [h1] at this
      have h3 : L₀ s₀ = 0 := inner_self_eq_zero.mp h2
      have h4 := L₀.norm_map s₀
      rw [h3,norm_zero] at h4
      rw [h1,h3,norm_zero,← h4] at hsum0
      norm_num at hsum0
    have hXpos : 0 < ‖D₀ h₀-D₀ (L₀ s₀)‖ := by
      rw [← map_sub]
      apply norm_pos_iff.mpr
      intro h0
      exact hvne (st.extMap_imm σ hσ y₀ (st.extAdm_sub σ hσ hy₀) (h0.trans (map_zero _).symm))
    have hlow : ‖D₀ h₀-D₀ (L₀ s₀)‖ ≤ ‖B h₀-B (L₀ s₀)‖ := by
      have := hBc.lower (h₀-L₀ s₀)
      rwa [one_mul,map_sub,map_sub] at this
    have h5 := (hin'.trans hold)
    have h6 := le_of_mul_le_mul_left h5 hsq
    nlinarith
  filter_upwards [eventually_all.mpr fun I => eventually_all.mpr fun r => hmain I r] with m hm
  intro y hy I hI hact r L hL
  have hr : r < n+1 := by
    have := LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) L.injective
    simp only [finrank_euclideanSpace_fin] at this
    omega
  exact hm I ⟨r,hr⟩ y hy hI hact L hL

/-- One converging sequence of waves can be committed: every late member is
the exterior map of a new state, with an arbitrarily small loss in the
differential tolerance. -/
theorem commit_wave (A : st.ExteriorSequence σ V G) (hn : 0 < n) (hle : n ≤ N)
    (hσ : σ.val ∉ st.S) (hbdry : ∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S)
    (hmax : ∀ ω ∈ X.K.faces, σ.val ⊆ ω → ω = σ.val)
    (hW : st.WaveLimit σ V) (hη₀ : st.η₀ ≤ 1/8) (η : ℝ) (hη : st.η₀ < η)
    (tol : ℝ) (htol : 0 < tol) :
    ∀ᶠ m in atTop, ∃ st' : SkeletonState X N, st.Replaced st' σ (V m) η tol :=
  A.commit hn hle hσ hbdry hmax (A.noCollision hσ hbdry hW hη₀) η hη.le
    (A.contact_eventually hσ hW η hη) (A.fan_eventually hσ hbdry hW η hη) tol htol

end SkeletonState.ExteriorSequence
end PL
