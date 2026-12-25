module

public import WaveRun
public import LocalPlan
public import FacePreparationCommit

@[expose] public section

/-! Preparation of a maximal face: the metric defect in the face directions
becomes small on the whole admissible exterior set. -/

noncomputable section
open Set Filter Topology Metric Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {n N : ℕ} {X : Polyhedron n}

/-- The admissible set of a uniformly close exterior map is near the old one. -/
theorem SkeletonState.adm_near (st : SkeletonState X N) (σ : X.K.faces) (hσ : σ.val ∉ st.S)
    (K₀ : Set (PL.𝔼 n)) (hK₀ : IsCompact K₀) (hKD : K₀ ⊆ st.extDom σ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ V : PL.𝔼 n → PL.𝔼 N, (∀ y, ‖V y-st.extMap σ y‖ ≤ κ) →
      (∀ y, y ∉ K₀ → V y = st.extMap σ y) → st.adm σ V ⊆ thickening ρ (st.extAdm σ) := by
  classical
  have hsm : ContDiffOn ℝ 2 (st.extMap σ) (st.extDom σ) := st.extMap_smooth σ hσ
  let C := X.chart σ '' simplex σ.val
  have hC : IsCompact C := (σ.val.finite_toSet.isCompact_convexHull ℝ).image
    (X.chart σ).continuous_of_finiteDimensional
  let C' := (K₀ ∩ C) \ thickening ρ (st.extAdm σ)
  have hC' : IsCompact C' := (hK₀.inter hC).diff isOpen_thickening
  let h : PL.𝔼 n → ℝ := fun y => ∑ i ∈ st.faceMarks σ,
    max 0 (‖st.extMap σ y-(st.marks i).q‖-‖y-X.chart σ (st.marks i).p‖)
  have hc : ContinuousOn h C' := by
    apply continuousOn_finsetSum
    intro i _
    have hF : ContinuousOn (st.extMap σ) C' := hsm.continuousOn.mono fun y hy => hKD hy.1.1
    have h1 : ContinuousOn (fun y => ‖st.extMap σ y-(st.marks i).q‖) C' :=
      (hF.sub continuousOn_const).norm
    have h2 : ContinuousOn (fun y : PL.𝔼 n => ‖y-X.chart σ (st.marks i).p‖) C' :=
      (continuousOn_id.sub continuousOn_const).norm
    exact ContinuousOn.sup continuousOn_const (h1.sub h2)
  have hpos (y) (hy : y ∈ C') : 0 < h y := by
    have hyE : y ∉ st.extAdm σ := fun hh => hy.2 (self_subset_thickening hρ _ hh)
    rw [st.extAdm_eq σ hσ] at hyE
    have hex : ∃ i : Fin st.numMarks, (st.marks i).p ∈ simplex σ.val ∧
        0 < contactDefect X σ (st.extMap σ) (st.marks i) y := by
      by_contra hno
      push_neg at hno
      exact hyE ⟨hKD hy.1.1,hy.1.2,hno⟩
    obtain ⟨i,hi,h1⟩ := hex
    have h2 : ‖y-X.chart σ (st.marks i).p‖ < ‖st.extMap σ y-(st.marks i).q‖ := by
      by_contra h3
      exact absurd (contactDefect_nonpos_iff.mpr (not_lt.mp h3)) (not_le.mpr h1)
    apply Finset.sum_pos' (fun j _ => le_max_left _ _)
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,lt_max_of_lt_right (sub_pos.mpr h2)⟩
  have hout (V : PL.𝔼 n → PL.𝔼 N) (hV : ∀ y, y ∉ K₀ → V y = st.extMap σ y) (y)
      (hy : y ∈ st.adm σ V) (hyT : y ∉ thickening ρ (st.extAdm σ)) : y ∈ C' := by
    by_cases hyK : y ∈ K₀
    · exact ⟨⟨hyK,hy.2.1⟩,hyT⟩
    · exfalso
      apply hyT
      apply self_subset_thickening hρ
      rw [st.extAdm_eq σ hσ]
      refine ⟨hy.1,hy.2.1,fun i hi => contactDefect_nonpos_iff.mpr ?_⟩
      have := contactDefect_nonpos_iff.mp (hy.2.2 i hi)
      rwa [hV y hyK] at this
  by_cases hne : C'.Nonempty
  · obtain ⟨z,hz,hmin⟩ := hC'.exists_isMinOn hne hc
    have hz0 := hpos z hz
    let m : ℝ := ((st.faceMarks σ).card:ℝ)+1
    have hm : 0 < m := by positivity
    refine ⟨h z/m,by positivity,fun V hV hVo y hy => ?_⟩
    by_contra hyT
    have hyC := hout V hVo y hy hyT
    have h1 : h z ≤ h y := hmin hyC
    have h2 : h y ≤ ((st.faceMarks σ).card:ℝ)*(h z/m) := by
      rw [← nsmul_eq_mul]
      apply Finset.sum_le_card_nsmul
      intro i hi
      apply max_le (by positivity)
      have h3 := contactDefect_nonpos_iff.mp (hy.2.2 i (st.faceMarks_mem σ ⟨i,hi⟩))
      have h4 := norm_sub_le_norm_sub_add_norm_sub (st.extMap σ y) (V y) (st.marks i).q
      rw [norm_sub_rev (st.extMap σ y) (V y)] at h4
      linarith [hV y]
    have h5 : m*(h z/m) = h z := by field_simp
    have h6 : 0 < h z/m := by positivity
    simp only [m] at h5 h6 h2
    nlinarith
  · refine ⟨1,one_pos,fun V _ hVo y hy => ?_⟩
    by_contra hyT
    exact hne ⟨y,hout V hVo y hy hyT⟩

set_option maxHeartbeats 2000000 in
/-- Lemma A on a maximal face, before the choice of the tolerances. -/
theorem SkeletonState.prepare_maximal (st : SkeletonState X N) (σ : X.K.faces)
    (hn : 0 < n) (hcodim : n < N) (hσ : σ.val ∉ st.S)
    (hbdry : ∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S)
    (hmax : ∀ ω ∈ X.K.faces, σ.val ⊆ ω → ω = σ.val) (hη : st.η₀ ≤ 1/16)
    (ζ₁ : ℝ) (hζ₁ : (2*st.η₀)^2 < ζ₁) (θ : ℝ) (hθ : 0 < θ) :
    ∃ st' : SkeletonState X N, st'.S = st.S ∧ st'.maxActiveMarks = st.maxActiveMarks ∧
      st'.η₀ ≤ st.η₀+θ ∧ ‖st'.P-st.P‖ ≤ θ ∧ (IsEmbedding st.P → IsEmbedding st'.P) ∧
      ∀ y ∈ st'.extAdm σ, ∀ v ∈ X.faceDir σ,
        ‖v‖^2-‖fderiv ℝ (st'.extMap σ) y v‖^2 ≤ (ζ₁+θ)*‖v‖^2 := by
  classical
  have hE := st.extAdm_compact σ hσ
  choose k ψ r c κ μ hr hc hκ hμ hψ hsub hav hkill hlow hcap hT using
    fun y : st.extAdm σ => st.local_plan σ hσ hbdry ζ₁ hζ₁ y.val y.property
  obtain ⟨T,hTcov⟩ := hE.elim_nhds_subcover' (fun y hy => ball y (r ⟨y,hy⟩))
    (fun y hy => ball_mem_nhds y (hr ⟨y,hy⟩))
  let O : T → Set (PL.𝔼 n) := fun i => ball i.val.val (r i.val)
  let B : T → Set (PL.𝔼 n) := fun i => closedBall i.val.val (r i.val)
  have hOB (i) : O i ⊆ B i := ball_subset_closedBall
  have hcov : st.extAdm σ ⊆ ⋃ i, O i := by
    intro y hy
    obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp (hTcov hy)
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,h⟩
  obtain ⟨ρ,hρ,hρO⟩ := hE.exists_cthickening_subset_open (isOpen_iUnion fun i => isOpen_ball) hcov
  obtain ⟨f,hf⟩ := PartitionOfUnity.exists_isSubordinate
    (isClosed_cthickening (δ := ρ) (E := st.extAdm σ)) O (fun i => isOpen_ball) hρO
  have hfsum (y) : ∑ᶠ i, f i y = ∑ i, f i y := finsum_eq_sum_of_fintype _
  have hf1 (y) : ∑ i, f i y ≤ 1 := by rw [← hfsum]; exact f.sum_le_one y
  have hf0 (i y) (hy : y ∉ B i) : f i y = 0 := by
    by_contra h
    exact hy (hOB i (hf i (subset_tsupport _ h)))
  let K₀ : Set (PL.𝔼 n) := ⋃ i, B i
  have hK₀ : IsCompact K₀ := isCompact_iUnion fun i => isCompact_closedBall _ _
  obtain ⟨κ₀,hκ₀,hnear⟩ := st.adm_near σ hσ K₀ hK₀ (iUnion_subset fun i => hsub i.val) ρ hρ
  obtain ⟨κ₁,hκ₁,hκ₁'⟩ := finite_pos_lower (fun i : T => κ i.val) fun i => hκ i.val
  obtain ⟨μ₁,hμ₁,hμ₁'⟩ := finite_pos_lower (fun i : T => μ i.val) fun i => hμ i.val
  obtain ⟨g₁,hg₁,hg₁'⟩ := finite_pos_lower (fun i : T => 1-c i.val) fun i => sub_pos.mpr (hc i.val)
  obtain ⟨cₑ,hcₑ0,hcₑ,hAs⟩ := st.deriv_strict σ hσ
  let c₀ := max (1-g₁) cₑ
  have hc₀0 : 0 ≤ c₀ := hcₑ0.trans (le_max_right _ _)
  have hc₀1 : c₀ < 1 := max_lt (by linarith) hcₑ
  have hcc (i : T) : c i.val ≤ c₀ := (by linarith [hg₁' i] : c i.val ≤ 1-g₁).trans (le_max_left _ _)
  let θ₁ := min (min θ (κ₁/2)) (min (min κ₀ (μ₁/2)) (min ((1-c₀)/2) (1/16)))
  have hθ₁ : 0 < θ₁ := lt_min (lt_min hθ (by positivity))
    (lt_min (lt_min hκ₀ (by positivity)) (lt_min (by linarith) (by norm_num)))
  have t1 : θ₁ ≤ θ := (min_le_left _ _).trans (min_le_left _ _)
  have t2 : θ₁ ≤ κ₁/2 := (min_le_left _ _).trans (min_le_right _ _)
  have t3 : θ₁ ≤ κ₀ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have t4 : θ₁ ≤ μ₁/2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have t5 : θ₁ ≤ (1-c₀)/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have t6 : θ₁ ≤ 1/16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let J := Σ i : T, Fin (k i.val)
  let L₀ : ℝ := (Fintype.card J:ℝ)+1
  have hL₀ : 0 < L₀ := by positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (8/μ₁+4*L₀/(μ₁^2*θ₁)+1)
  have hM0 : (0:ℝ) < M := lt_trans (by positivity) hM
  have hM1 : 8/μ₁ < M := lt_trans (by
    have : 0 < 4*L₀/(μ₁^2*θ₁) := by positivity
    linarith) hM
  have hM2 : 4*L₀/(μ₁^2*θ₁) < M := lt_trans (by
    have : 0 < 8/μ₁ := by positivity
    linarith) hM
  let δ := Real.sqrt (2/(M*μ₁))
  have hδ2 : δ^2 = 2/(M*μ₁) := Real.sq_sqrt (by positivity)
  let t := θ₁/(L₀*M)
  have hδ1 : δ ≤ 1/2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [hδ2,div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hμ₁] at hM1
    linarith
  have hδt : δ^4 < t := by
    have e : δ^4 = (δ^2)^2 := by ring
    rw [e,hδ2,div_pow,div_lt_div_iff₀ (by positivity) (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hM2
    have := mul_lt_mul_of_pos_right hM2 hM0
    nlinarith
  let wave : J × Fin M → st.PlanWave σ κ₁ := fun j =>
    { ψ := ψ j.1.1.val j.1.2
      a := fun y => Real.sqrt (f j.1.1 y)/Real.sqrt M
      K := B j.1.1
      smooth := hψ _ _
      cont := (Real.continuous_sqrt.comp (f j.1.1).continuous).div_const _
      compact := isCompact_closedBall _ _
      convex := convex_closedBall _ _
      nonempty := ⟨_,mem_closedBall_self (hr _).le⟩
      sub := hsub _
      supp := by
        have h1 : tsupport (fun y => Real.sqrt (f j.1.1 y)/Real.sqrt M) ⊆ tsupport (f j.1.1) :=
          closure_mono fun y hy h0 => hy (by
            change Real.sqrt (f j.1.1 y)/Real.sqrt M = 0
            rw [h0,Real.sqrt_zero,zero_div])
        exact h1.trans ((hf j.1.1).trans ball_subset_interior_closedBall)
      avoid := hav _
      kill := fun y hy i hi => (hkill _ y hy i hi).imp (fun h => h _)
        (fun h => by linarith [hκ₁' j.1.1]) }
  have hform (j : J × Fin M) (y v) : (wave j).form y v =
      f j.1.1 y/M*(fderiv ℝ (ψ j.1.1.val j.1.2) y v)^2 := by
    change (Real.sqrt (f j.1.1 y)/Real.sqrt M*fderiv ℝ (ψ j.1.1.val j.1.2) y v)^2 = _
    rw [mul_pow,div_pow,Real.sq_sqrt (f.nonneg _ _),Real.sq_sqrt hM0.le]
  let q : T → PL.𝔼 n → PL.𝔼 n → ℝ := fun i y v => ∑ l, (fderiv ℝ (ψ i.val l) y v)^2
  let ws := (Finset.univ : Finset (J × Fin M)).toList.map wave
  have hplan (y v) : planForm ws y v = ∑ i, f i y*q i y v := by
    have h1 : planForm ws y v = ∑ j : J × Fin M, (wave j).form y v := by
      simp only [planForm,ws,List.map_map]
      exact Finset.sum_map_toList _ _
    rw [h1,Fintype.sum_prod_type]
    have h2 (j : J) : ∑ m : Fin M, (wave (j,m)).form y v =
        f j.1 y*(fderiv ℝ (ψ j.1.val j.2) y v)^2 := by
      simp only [hform,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
    simp only [h2]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have hlen : (ws.length:ℝ)*t ≤ θ₁ := by
    have h1 : (ws.length:ℝ) = (Fintype.card J:ℝ)*M := by
      simp only [ws,List.length_map,Finset.length_toList,Finset.card_univ,Fintype.card_prod,
        Fintype.card_fin,Nat.cast_mul]
    have h2 : (Fintype.card J:ℝ)*M*t = ((Fintype.card J:ℝ)/L₀)*θ₁ := by
      simp only [t]; field_simp
    rw [h1,h2]
    apply mul_le_of_le_one_left hθ₁.le
    rw [div_le_one hL₀]; simp only [L₀]; linarith
  have hq (i : T) (y) (hy : y ∈ B i) (v) :
      ‖fderiv ℝ (st.extMap σ) y v‖^2+q i y v ≤ c₀*‖v‖^2 :=
    (hcap i.val y hy v).trans (mul_le_mul_of_nonneg_right (hcc i) (sq_nonneg _))
  have hmix (y v) (s : ℝ) (hs : ‖fderiv ℝ (st.extMap σ) y v‖^2 ≤ s)
      (h : ∀ i, y ∈ B i → ‖fderiv ℝ (st.extMap σ) y v‖^2+q i y v ≤ s) :
      ‖fderiv ℝ (st.extMap σ) y v‖^2+planForm ws y v ≤ s := by
    rw [hplan]
    let a := ‖fderiv ℝ (st.extMap σ) y v‖^2
    have h1 : ∑ i, f i y*q i y v ≤ ∑ i, f i y*(s-a) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hy : y ∈ B i
      · exact mul_le_mul_of_nonneg_left (by have := h i hy; simp only [a]; linarith) (f.nonneg _ _)
      · rw [hf0 i y hy,zero_mul,zero_mul]
    rw [← Finset.sum_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right (hf1 y) (by simp only [a]; linarith : 0 ≤ s-a)
    change a+_ ≤ s
    linarith
  have hws (w) (hw : w ∈ ws) : ∃ j, wave j = w := by
    obtain ⟨j,_,h⟩ := List.mem_map.mp hw; exact ⟨j,h⟩
  obtain ⟨st',R⟩ := st.run_plan σ κ₁ hn hcodim hσ hbdry hmax t θ₁ (by linarith) (by linarith)
    δ (Real.sqrt_nonneg _) hδ1 hδt μ₁ hμ₁ t4 c₀ hc₀0 (by linarith) ws
    (fun w hw y hy v => by
      obtain ⟨j,rfl⟩ := hws w hw
      exact (mul_le_mul_of_nonneg_right (hμ₁' j.1.1) (sq_nonneg _)).trans (hlow _ y hy v))
    (fun w hw y hy v => by
      obtain ⟨j,rfl⟩ := hws w hw
      rw [hform,hδ2]
      have h1 : (fderiv ℝ (ψ j.1.1.val j.1.2) y v)^2 ≤ ‖v‖^2 := by
        have h2 := hq j.1.1 y hy v
        have h3 : (fderiv ℝ (ψ j.1.1.val j.1.2) y v)^2 ≤ q j.1.1 y v :=
          Finset.single_le_sum (f := fun l => (fderiv ℝ (ψ j.1.1.val l) y v)^2)
            (fun l _ => sq_nonneg _) (Finset.mem_univ _)
        have h4 := mul_le_of_le_one_left (sq_nonneg ‖v‖) hc₀1.le
        linarith [sq_nonneg ‖fderiv ℝ (st.extMap σ) y v‖]
      have h5 : f j.1.1 y/M ≤ 1/M := div_le_div_of_nonneg_right (f.le_one _ _) hM0.le
      have h6 : 2/(M*μ₁)*(μ₁/2) = 1/(M:ℝ) := by field_simp
      rw [h6]
      exact mul_le_mul h5 h1 (sq_nonneg _) (by positivity))
    (fun w hw y hy v => by
      obtain ⟨j,rfl⟩ := hws w hw
      exact hmix y v _ ((hAs y (hsub _ hy) v).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))) fun i hi => hq i y hi v)
    hlen
  refine ⟨st',R.same_S,R.same_max,by linarith [R.eta],R.close.trans (hlen.trans t1),R.emb,?_⟩
  intro y hy v hv
  have hσ' : σ.val ∉ st'.S := by rw [R.same_S]; exact hσ
  have hyA : y ∈ st.adm σ (st'.extMap σ) := by
    rw [st'.extAdm_eq σ hσ'] at hy
    refine ⟨by rw [← R.dom]; exact hy.1,hy.2.1,fun i hi => ?_⟩
    obtain ⟨j,hjp,hjq⟩ := (R.marks _ _).mpr ⟨i,rfl,rfl⟩
    have h1 := contactDefect_nonpos_iff.mp (hy.2.2 j (by rw [hjp]; exact hi))
    rw [hjp,hjq] at h1
    exact contactDefect_nonpos_iff.mpr h1
  have hyK := thickening_subset_cthickening _ _ (hnear (st'.extMap σ)
    (fun z => (R.near z).trans (hlen.trans t3))
    (fun z hz => R.far z fun w hw => by
      obtain ⟨j,rfl⟩ := hws w hw
      exact fun h => hz (mem_iUnion.mpr ⟨j.1.1,h⟩)) hyA)
  have hs1 : ∑ i, f i y = 1 := by rw [← hfsum]; exact f.sum_eq_one hyK
  have h1 := R.lower y hyA.1 v
  rw [hplan] at h1
  let a := ‖fderiv ℝ (st.extMap σ) y v‖^2
  have h2 : ∑ i, f i y*(‖v‖^2-(a+q i y v)) ≤ ∑ i, f i y*(ζ₁*‖v‖^2) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hyi : y ∈ B i
    · exact mul_le_mul_of_nonneg_left (hT i.val y hyi v hv) (f.nonneg _ _)
    · rw [hf0 i y hyi,zero_mul,zero_mul]
  rw [← Finset.sum_mul,hs1,one_mul] at h2
  have h3 : ∑ i, f i y*(‖v‖^2-(a+q i y v)) = ‖v‖^2-a-∑ i, f i y*q i y v := by
    have e (i) : f i y*(‖v‖^2-(a+q i y v)) = f i y*(‖v‖^2-a)-f i y*q i y v := by ring
    rw [Finset.sum_congr rfl fun i _ => e i,Finset.sum_sub_distrib,← Finset.sum_mul,hs1,one_mul]
  rw [h3] at h2
  have h4 := mul_le_mul_of_nonneg_right (hlen.trans t1) (sq_nonneg ‖v‖)
  change a+_-_ ≤ _ at h1
  linarith

/-- **Lemma A (§7) on a maximal face.** -/
theorem maximal_face_preparation {n N : ℕ} (hcodim : n < N) (m_in : ℕ) (ζ η_prep : ℝ)
    (hζ : 0 < ζ) (hη_prep : 0 < η_prep) :
    ∃ η_in : ℝ, 0 < η_in ∧
      ∀ (X : Polyhedron n) (st : SkeletonState X N) (τ : Finset (PL.𝔼 X.m)) (hτ_face : τ ∈ X.K.faces),
        st.maxActiveMarks ≤ m_in → st.η₀ ≤ η_in → τ ∉ st.S →
        (∀ η : Finset (PL.𝔼 X.m), η ⊂ τ → η ∈ X.K.faces → η ∈ st.S) →
        (∀ σ ∈ X.K.faces, τ ⊆ σ → σ = τ) →
        2 ≤ τ.card → ∀ (tol : ℝ), 0 < tol →
          ∃ prep : PreparedFaceState X st τ hτ_face ζ tol,
            prep.state.maxActiveMarks ≤ m_in ∧ prep.state.η₀ ≤ η_prep := by
  let η_in := min (min (1/16) (η_prep/2)) (ζ/4)
  have hη_in : 0 < η_in := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  refine ⟨η_in,hη_in,?_⟩
  intro X st τ hτ hm hη hnot hbdry hmax hcard tol htol
  have hη0 := st.η₀_pos
  have h1 : st.η₀ ≤ 1/16 := hη.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : st.η₀ ≤ η_prep/2 := hη.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : st.η₀ ≤ ζ/4 := hη.trans (min_le_right _ _)
  have hn : 0 < n := by
    by_contra hn0
    have hn0 : n = 0 := by omega
    subst hn0
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hcard
    exact hab (X.faithful ⟨τ,hτ⟩ (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb)
      (Subsingleton.elim _ _))
  let θ := min (min (tol/2) (η_prep/2)) (ζ^2/2)
  have hθ : 0 < θ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  obtain ⟨st',hS,hM,hE,hP,hemb,hdef⟩ := st.prepare_maximal ⟨τ,hτ⟩ hn hcodim hnot hbdry hmax h1
    (ζ^2/2) (by
      have := pow_le_pow_left₀ (by positivity) (by linarith : 2*st.η₀ ≤ ζ/2) 2
      nlinarith [sq_pos_of_pos hζ]) θ hθ
  obtain ⟨prep,hprepP,hprepM,hprepE⟩ := prepare_of_longitudinal_bound st' τ hτ ζ (tol/2)
    (by positivity) (fun x hx v hv => by
      have hv' : v ∈ X.faceDir ⟨τ,hτ⟩ := by
        refine AffineSubspace.direction_le (affineSpan_mono ℝ (image_mono ?_)) hv
        exact subset_convexHull ℝ _
      refine (hdef x hx v hv').trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      have : θ ≤ ζ^2/2 := min_le_right _ _
      linarith)
  have hθ1 : θ ≤ tol/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hθ2 : θ ≤ η_prep/2 := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨⟨prep.state,prep.same_S.trans hS,?_,?_,prep.defect_bound⟩,?_,?_⟩
  · rw [hprepP]; linarith
  · intro h; rw [hprepP]; exact hemb h
  · change prep.state.maxActiveMarks ≤ m_in
    rw [hprepM,hM]; exact hm
  · change prep.state.η₀ ≤ η_prep
    rw [hprepE]; linarith

end PL