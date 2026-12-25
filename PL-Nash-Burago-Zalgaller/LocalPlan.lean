module

public import ContactPersistence
public import MetricSplit
public import ProjectivePhase

@[expose] public section

/-! The phases of a wave plan near one admissible exterior point. -/

noncomputable section
open Set Filter Topology Metric Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

theorem finite_pos_lower {ι : Type*} [Finite ι] (f : ι → ℝ) (h : ∀ i, 0 < f i) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ i, κ ≤ f i := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨1,one_pos,fun i => isEmptyElim i⟩
  · obtain ⟨i,hi⟩ := Finite.exists_min f
    exact ⟨f i,h i,hi⟩

variable {n N : ℕ} {X : Polyhedron n}

theorem SkeletonState.deriv_strict (st : SkeletonState X N) (σ : X.K.faces) (hσ : σ.val ∉ st.S) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ y ∈ st.extDom σ, ∀ v,
      ‖fderiv ℝ (st.extMap σ) y v‖^2 ≤ c*‖v‖^2 := by
  obtain ⟨c,hc,hc1,hs⟩ := st.extMap_strict_short σ hσ
  refine ⟨c^2,sq_nonneg _,pow_lt_one₀ hc hc1 two_ne_zero,fun y hy v => ?_⟩
  have h1 : ‖fderiv ℝ (st.extMap σ) y‖ ≤ (⟨c,hc⟩ : NNReal) :=
    norm_fderiv_le_of_lipschitzOn ℝ ((st.extDom_open σ hσ).mem_nhds hy)
      (LipschitzOnWith.of_dist_le_mul hs)
  have h4 : ‖fderiv ℝ (st.extMap σ) y‖ ≤ c := h1
  have h2 := ((fderiv ℝ (st.extMap σ) y).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h2 2

/-- Conditions (27) and (28) of a state on its whole contact space. -/
theorem SkeletonState.contact_conditions (st : SkeletonState X N) (σ : X.K.faces)
    (hσ : σ.val ∉ st.S) (hbdry : ∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S)
    (y₀ : PL.𝔼 n) (hy₀ : y₀ ∈ st.extAdm σ) :
    (∀ a ∈ st.contactSpan σ y₀,
      ‖a‖^2-‖fderiv ℝ (st.extMap σ) y₀ a‖^2 ≤ st.η₀^2*‖a‖^2) ∧
    ∀ a ∈ st.contactSpan σ y₀, ∀ h ∈ X.faceDir σ, (∀ s ∈ st.contactSpan σ y₀, ⟪s,h⟫ = 0) →
      |⟪fderiv ℝ (st.extMap σ) y₀ a,fderiv ℝ (st.extMap σ) y₀ h⟫| ≤
        Real.sqrt (‖a‖^2-‖fderiv ℝ (st.extMap σ) y₀ a‖^2)*
          (st.η₀*‖fderiv ℝ (st.extMap σ) y₀ h‖) := by
  classical
  have hy₀' : y₀ ∈ st.adm σ (st.extMap σ) := by
    have h := hy₀
    rw [st.extAdm_eq σ hσ] at h
    exact h
  obtain ⟨r,L,W,α,hLr,hα⟩ := st.exists_contact_frame σ hσ y₀ hy₀
  let I : Finset (Fin st.numMarks) := Finset.univ.filter fun i =>
    (st.marks i).p ∈ simplex σ.val ∧ contactDefect X σ (st.extMap σ) (st.marks i) y₀ = 0
  have hIact : ∀ i ∈ I, (st.marks i).p ∈ simplex σ.val ∧
      contactDefect X σ (st.extMap σ) (st.marks i) y₀ = 0 := fun i hi => (Finset.mem_filter.mp hi).2
  have hspan : st.contactSpan σ y₀ = Submodule.span ℝ
      {v : PL.𝔼 n | ∃ i ∈ I, v = X.chart σ (st.marks i).p-y₀} := by
    unfold SkeletonState.contactSpan
    congr 1
    ext v
    constructor
    · rintro ⟨i,h1,h2,rfl⟩
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1,h2⟩,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i,(hIact i hi).1,(hIact i hi).2,rfl⟩
  have hL (a) (ha : a ∈ st.contactSpan σ y₀) : ∃ z, L z = a := by
    rw [← hLr] at ha; exact ha
  have hLT (z) : L z ∈ st.contactSpan σ y₀ := by rw [← hLr]; exact ⟨z,rfl⟩
  by_cases hI : I.Nonempty
  · have h1 := st.old_contact σ hσ y₀ hy₀' I hI hIact r L W (hLr.trans hspan)
      (fun i hi u hu => by
        have : u = α i := L.injective (hu.trans (hα i (hIact i hi).1 (hIact i hi).2).1.symm)
        rw [this]; exact (hα i (hIact i hi).1 (hIact i hi).2).2)
    refine ⟨fun a ha => ?_,fun a ha h hh hperp => ?_⟩
    · obtain ⟨z,rfl⟩ := hL a ha
      rw [L.norm_map]; exact h1.defect_bound z
    · obtain ⟨z,rfl⟩ := hL a ha
      have h2 := st.old_fan σ hσ hbdry y₀ hy₀' I hI hIact r L (hLr.trans hspan) h hh
        (fun z => hperp _ (hLT z)) z 0
      rw [map_zero,map_zero,sub_zero] at h2
      rw [L.norm_map]; exact h2
  · have hbot : st.contactSpan σ y₀ = ⊥ := by
      rw [hspan,Finset.not_nonempty_iff_eq_empty.mp hI]
      simp
    refine ⟨fun a ha => ?_,fun a ha h _ _ => ?_⟩
    · rw [hbot,Submodule.mem_bot] at ha
      simp [ha]
    · rw [hbot,Submodule.mem_bot] at ha
      simp [ha]

set_option maxHeartbeats 1000000 in
/-- Phases near an old admissible point: they annihilate the directions to all
the marks which can become active there, and complete the metric. -/
theorem SkeletonState.local_plan (st : SkeletonState X N) (σ : X.K.faces)
    (hσ : σ.val ∉ st.S) (hbdry : ∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S)
    (ζ₁ : ℝ) (hζ₁ : (2*st.η₀)^2 < ζ₁) (y₀ : PL.𝔼 n) (hy₀ : y₀ ∈ st.extAdm σ) :
    ∃ (k : ℕ) (ψ : Fin k → PL.𝔼 n → ℝ) (r c κ μ : ℝ), 0 < r ∧ c < 1 ∧ 0 < κ ∧ 0 < μ ∧
      (∀ j, ContDiff ℝ 2 (ψ j)) ∧ closedBall y₀ r ⊆ st.extDom σ ∧
      (∀ x ∈ simplex σ.val, X.chart σ x ∈ closedBall y₀ r → ∀ ω ∈ st.S, x ∉ simplex ω) ∧
      (∀ y ∈ closedBall y₀ r, ∀ i : Fin st.numMarks, (st.marks i).p ∈ simplex σ.val →
        (∀ j, fderiv ℝ (ψ j) y (X.chart σ (st.marks i).p-y) = 0) ∨
          ‖st.extMap σ y-(st.marks i).q‖+κ ≤ ‖y-X.chart σ (st.marks i).p‖) ∧
      (∀ y ∈ closedBall y₀ r, ∀ v, μ*‖v‖^2 ≤ ‖fderiv ℝ (st.extMap σ) y v‖^2) ∧
      (∀ y ∈ closedBall y₀ r, ∀ v,
        ‖fderiv ℝ (st.extMap σ) y v‖^2+∑ j,(fderiv ℝ (ψ j) y v)^2 ≤ c*‖v‖^2) ∧
      ∀ y ∈ closedBall y₀ r, ∀ v ∈ X.faceDir σ,
        ‖v‖^2-(‖fderiv ℝ (st.extMap σ) y v‖^2+∑ j,(fderiv ℝ (ψ j) y v)^2) ≤ ζ₁*‖v‖^2 := by
  classical
  have hη0 := st.η₀_pos
  have hd₀ := st.extAdm_sub σ hσ hy₀
  have hOn := (st.extDom_open σ hσ).mem_nhds hd₀
  let A : PL.𝔼 n → PL.𝔼 n →L[ℝ] PL.𝔼 N := fun y => fderiv ℝ (st.extMap σ) y
  have hsm : ContDiffOn ℝ 2 (st.extMap σ) (st.extDom σ) := st.extMap_smooth σ hσ
  have hA : ContinuousAt A y₀ :=
    (hsm.continuousOn_fderiv_of_isOpen (st.extDom_open σ hσ) (by norm_num)).continuousAt hOn
  obtain ⟨cₑ,_,hcₑ,hAs⟩ := st.deriv_strict σ hσ
  have hAlt (x) (hx : x ≠ 0) : ‖A y₀ x‖ < ‖x‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    refine (hAs y₀ hd₀ x).trans_lt ?_
    have := sq_pos_of_pos (norm_pos_iff.mpr hx)
    nlinarith
  obtain ⟨hc1,hc2⟩ := st.contact_conditions σ hσ hbdry y₀ hy₀
  let ξ := min 1 ((ζ₁-(2*st.η₀)^2)/2)
  have hξ : 0 < ξ := lt_min one_pos (by linarith)
  obtain ⟨k,ell,hell0,hell1,hell2⟩ := contact_metric_split (st.contactSpan σ y₀) (X.faceDir σ)
    (st.contactSpan_le_faceDir σ hσ y₀ hy₀) (A y₀) hAlt st.η₀ ξ hη0.le hξ (min_le_left _ _) hc1
    (fun a ha x hx hperp => (hc2 a ha x hx hperp).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by
        by_cases h : x = 0
        · simp [h]
        · exact (hAlt x h).le) hη0.le) (Real.sqrt_nonneg _)))
  obtain ⟨m,hm⟩ := st.active_mass_functional σ hσ y₀ hy₀
  choose ψ hψ hψ₀ ρ hρ hkill using fun j => exists_projective_phase y₀ (ell j) m.toContinuousLinearMap
  have hψc (j) : Continuous fun y => fderiv ℝ (ψ j) y := (hψ j).continuous_fderiv (by norm_num)
  let G : PL.𝔼 n → PL.𝔼 n →L[ℝ] PL.𝔼 n := fun y => gramOp (A y)+∑ j, gramOp (fderiv ℝ (ψ j) y)
  have hG (y v) : ⟪G y v,v⟫ = ‖A y v‖^2+∑ j,(fderiv ℝ (ψ j) y v)^2 := by
    have h1 : G y v = gramOp (A y) v+∑ j, gramOp (fderiv ℝ (ψ j) y) v := by
      simp only [G,FunLike.coe_add,Pi.add_apply,FunLike.coe_sum,Finset.sum_apply]
    rw [h1,inner_add_left,sum_inner,gramOp_self]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [gramOp_self,Real.norm_eq_abs,sq_abs]
  have hgA : ContinuousAt (fun y => gramOp (A y)) y₀ := by
    rw [← continuousWithinAt_univ]
    have := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := PL.𝔼 n) (F := PL.𝔼 N)).continuous.continuousAt
      (x := A y₀)
    exact ((this.comp (f := A) hA).clm_comp hA).continuousWithinAt
  have hGc : ContinuousAt G y₀ := hgA.add (tendsto_finsetSum _ fun j _ =>
    ((continuousOn_univ.mp (continuousOn_gramOp _ (hψc j).continuousOn)).tendsto y₀))
  obtain ⟨c₁,_,hc₁,hgap⟩ := quadratic_gap (G y₀) (fun x hx => by
    rw [hG]; simp only [hψ₀]; exact hell1 x hx)
  obtain ⟨c₂,_,hc₂,hgap'⟩ := quadratic_gap (ContinuousLinearMap.id ℝ (PL.𝔼 n)-gramOp (A y₀))
    (fun x hx => by
      have h1 : ⟪(ContinuousLinearMap.id ℝ (PL.𝔼 n)-gramOp (A y₀)) x,x⟫ = ‖x‖^2-‖A y₀ x‖^2 := by
        change ⟪x-gramOp (A y₀) x,x⟫ = _
        rw [inner_sub_left,gramOp_self,real_inner_self_eq_norm_sq]
      rw [h1]
      have h2 : A y₀ x ≠ 0 := fun h => hx (st.extMap_imm σ hσ y₀ hd₀ (h.trans (map_zero _).symm))
      have := sq_pos_of_pos (norm_pos_iff.mpr h2)
      linarith)
  let ε := min ((1-c₁)/2) ((ζ₁-(2*st.η₀)^2)/2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  let ε' := (1-c₂)/2
  have hε' : 0 < ε' := by simp only [ε']; linarith
  have e1 : ∀ᶠ y in 𝓝 y₀, ‖G y-G y₀‖ ≤ ε := by
    filter_upwards [hGc.eventually (closedBall_mem_nhds _ hε)] with y hy
    have hy' : dist _ _ ≤ _ := hy
    rwa [dist_eq_norm] at hy'
  have e2 : ∀ᶠ y in 𝓝 y₀, ‖gramOp (A y)-gramOp (A y₀)‖ ≤ ε' := by
    filter_upwards [hgA.eventually (closedBall_mem_nhds _ hε')] with y hy
    have hy' : dist _ _ ≤ _ := hy
    rwa [dist_eq_norm] at hy'
  have e3 : ∀ᶠ y in 𝓝 y₀, ∀ j, y ∈ ball y₀ (ρ j) :=
    eventually_all.mpr fun j => ball_mem_nhds y₀ (hρ j)
  -- inactive marks stay inactive
  have hy₀' := hy₀
  rw [st.extAdm_eq σ hσ] at hy₀'
  let gap : Fin st.numMarks → ℝ := fun i => ‖y₀-X.chart σ (st.marks i).p‖-‖st.extMap σ y₀-(st.marks i).q‖
  obtain ⟨κ,hκ,hκg⟩ := finite_pos_lower (fun i => if 0 < gap i then gap i else 1) (fun i => by
    split_ifs with h
    · exact h
    · exact one_pos)
  have hFc : ContinuousAt (st.extMap σ) y₀ := hsm.continuousOn.continuousAt hOn
  have e4 : ∀ᶠ y in 𝓝 y₀, ∀ i, 0 < gap i →
      ‖st.extMap σ y-(st.marks i).q‖+κ/2 ≤ ‖y-X.chart σ (st.marks i).p‖ := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : 0 < gap i
    · have h1 : ContinuousAt (fun y => ‖y-X.chart σ (st.marks i).p‖-‖st.extMap σ y-(st.marks i).q‖) y₀ :=
        (continuousAt_id.sub continuousAt_const).norm.sub (hFc.sub continuousAt_const).norm
      have h2 : κ/2 < ‖y₀-X.chart σ (st.marks i).p‖-‖st.extMap σ y₀-(st.marks i).q‖ := by
        have h3 := hκg i
        rw [if_pos h] at h3
        exact (by linarith : κ/2 < κ).trans_le h3
      filter_upwards [h1.eventually (lt_mem_nhds h2)] with y hy _
      linarith
    · exact Eventually.of_forall fun _ h' => (h h').elim
  -- processed faces stay away
  let Z : Set (PL.𝔼 n) := ⋃ ω ∈ st.S, X.chart σ '' (simplex σ.val ∩ simplex ω)
  have hZ : IsClosed Z := by
    apply st.S.finite_toSet.isClosed_biUnion
    intro ω _
    exact (((σ.val.finite_toSet.isCompact_convexHull ℝ).inter
      (ω.finite_toSet.isCompact_convexHull ℝ)).image
        (X.chart σ).continuous_of_finiteDimensional).isClosed
  have hyZ : y₀ ∉ Z := by
    intro h
    obtain ⟨ω,hω,x,⟨hx,hxω⟩,he⟩ := mem_iUnion₂.mp h
    exact st.extAdm_disjoint_S σ hσ x hx (by rw [he]; exact hy₀) ω hω hxω
  have e5 : ∀ᶠ y in 𝓝 y₀, y ∉ Z := hZ.isOpen_compl.mem_nhds hyZ
  have e6 : ∀ᶠ y in 𝓝 y₀, y ∈ st.extDom σ := hOn
  obtain ⟨r,hr,hall⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (e1.and (e2.and (e3.and (e4.and (e5.and e6)))))
  refine ⟨k,ψ,r,c₁+ε,κ/2,ε',hr,?_,by positivity,hε',hψ,fun y hy => (hall hy).2.2.2.2.2,?_,?_,?_,?_,?_⟩
  · have : ε ≤ (1-c₁)/2 := min_le_left _ _
    linarith
  · intro x hx hy ω hω hxω
    exact (hall hy).2.2.2.2.1 (mem_iUnion₂.mpr ⟨ω,hω,x,⟨hx,hxω⟩,rfl⟩)
  · intro y hy i hi
    by_cases h : 0 < gap i
    · exact Or.inr ((hall hy).2.2.2.1 i h)
    · left
      intro j
      have h1 := contactDefect_nonpos_iff.mp (hy₀'.2.2 i hi)
      have h2 : ‖st.extMap σ y₀-(st.marks i).q‖ = ‖y₀-X.chart σ (st.marks i).p‖ :=
        le_antisymm h1 (by simp only [gap] at h; linarith)
      have h3 := contactDefect_zero_iff.mpr h2
      exact hkill j y ((hall hy).2.2.1 j) _ (hell0 _ (st.contactSpan_mem σ y₀ i hi h3) j) (hm i hi h3)
  · intro y hy v
    have h1 := (_root_.abs_le.mp (quadratic_near _ _ ε' (hall hy).2.1 v)).1
    rw [gramOp_self,gramOp_self] at h1
    have h2 := hgap' v
    have h3 : ⟪(ContinuousLinearMap.id ℝ (PL.𝔼 n)-gramOp (A y₀)) v,v⟫ = ‖v‖^2-‖A y₀ v‖^2 := by
      change ⟪v-gramOp (A y₀) v,v⟫ = _
      rw [inner_sub_left,gramOp_self,real_inner_self_eq_norm_sq]
    rw [h3] at h2
    change ε'*‖v‖^2 ≤ ‖A y v‖^2
    have h4 : c₂*‖v‖^2+2*(ε'*‖v‖^2) = ‖v‖^2 := by simp only [ε']; ring
    linarith
  · intro y hy v
    have h1 := (_root_.abs_le.mp (quadratic_near _ _ ε (hall hy).1 v)).2
    have h2 := hgap v
    change ‖A y v‖^2+_ ≤ _
    rw [← hG]
    linarith
  · intro y hy v hv
    have h1 := (_root_.abs_le.mp (quadratic_near _ _ ε (hall hy).1 v)).1
    have h2 := hell2 v hv
    have h3 := hG y₀ v
    simp only [hψ₀] at h3
    rw [← h3] at h2
    change ‖v‖^2-(‖A y v‖^2+_) ≤ _
    rw [← hG]
    have h4 : (ξ+(2*st.η₀)^2)*‖v‖^2+ε*‖v‖^2 ≤ ζ₁*‖v‖^2 := by
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have h5 : ξ ≤ (ζ₁-(2*st.η₀)^2)/2 := min_le_right _ _
      have h6 : ε ≤ (ζ₁-(2*st.η₀)^2)/2 := min_le_right _ _
      linarith
    linarith

end PL