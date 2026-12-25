module

public import AxisRun
public import LocalPlan

@[expose] public section

/-! The metric defect along a face with cofaces becomes small on the whole
admissible exterior set of the face. -/

noncomputable section
open Set Filter Topology Metric Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

local notation "∞ₛ" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {n N : ℕ} {X : Polyhedron n}

/-- The local plan on balls contained in a given open set. -/
theorem SkeletonState.local_plan_in (st : SkeletonState X N) (σ : X.K.faces)
    (hσ : σ.val ∉ st.S) (hbdry : ∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S) {D₁ : Set (PL.𝔼 n)}
    (hD : IsOpen D₁) (ζ₁ : ℝ) (hζ₁ : (2*st.η₀)^2 < ζ₁) (y₀ : PL.𝔼 n) (hy₀ : y₀ ∈ st.extAdm σ)
    (hy₁ : y₀ ∈ D₁) :
    ∃ (k : ℕ) (ψ : Fin k → PL.𝔼 n → ℝ) (r c κ μ : ℝ), 0 < r ∧ c < 1 ∧ 0 < κ ∧ 0 < μ ∧
      (∀ j, ContDiff ℝ 2 (ψ j)) ∧ closedBall y₀ r ⊆ D₁ ∧
      (∀ x ∈ simplex σ.val, X.chart σ x ∈ closedBall y₀ r → ∀ ω ∈ st.S, x ∉ simplex ω) ∧
      (∀ y ∈ closedBall y₀ r, ∀ i : Fin st.numMarks, (st.marks i).p ∈ simplex σ.val →
        (∀ j, fderiv ℝ (ψ j) y (X.chart σ (st.marks i).p-y) = 0) ∨
          ‖st.extMap σ y-(st.marks i).q‖+κ ≤ ‖y-X.chart σ (st.marks i).p‖) ∧
      (∀ y ∈ closedBall y₀ r, ∀ v, μ*‖v‖^2 ≤ ‖fderiv ℝ (st.extMap σ) y v‖^2) ∧
      (∀ y ∈ closedBall y₀ r, ∀ v,
        ‖fderiv ℝ (st.extMap σ) y v‖^2+∑ j,(fderiv ℝ (ψ j) y v)^2 ≤ c*‖v‖^2) ∧
      ∀ y ∈ closedBall y₀ r, ∀ v ∈ X.faceDir σ,
        ‖v‖^2-(‖fderiv ℝ (st.extMap σ) y v‖^2+∑ j,(fderiv ℝ (ψ j) y v)^2) ≤ ζ₁*‖v‖^2 := by
  obtain ⟨k,ψ,r,c,κ,μ,hr,hc,hκ,hμ,hψ,-,hav,hkill,hlow,hcap,hT⟩ := st.local_plan σ hσ hbdry ζ₁ hζ₁ y₀ hy₀
  obtain ⟨r',hr',hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds hy₁)
  have hle : closedBall y₀ (min r r') ⊆ closedBall y₀ r := closedBall_subset_closedBall (min_le_left _ _)
  exact ⟨k,ψ,min r r',c,κ,μ,lt_min hr hr',hc,hκ,hμ,hψ,
    (closedBall_subset_closedBall (min_le_right _ _)).trans hsub,fun x hx h => hav x hx (hle h),
    fun y hy => hkill y (hle hy),fun y hy => hlow y (hle hy),fun y hy => hcap y (hle hy),
    fun y hy => hT y (hle hy)⟩

set_option maxHeartbeats 2000000 in
/-- Lemma A along a face with cofaces, before the conical step. -/
theorem SkeletonState.prepare_axis (st : SkeletonState X N) (σ : X.K.faces)
    (hn : 0 < n) (hcodim : n < N) (hR : st.AxisReady σ) (hσ : σ.val ∉ st.S)
    (hbdry : ∀ ω, ω ⊂ σ.val → ω ∈ X.K.faces → ω ∈ st.S) {D₁ : Set (PL.𝔼 n)} (hDo : IsOpen D₁)
    (hD₁ : D₁ ⊆ st.extDom σ) (hsm : ContDiffOn ℝ ∞ₛ (st.extMap σ) D₁) (hED : st.extAdm σ ⊆ D₁)
    (hη : st.η₀ ≤ 1/64) (ζ₁ : ℝ) (hζ₁ : (2*st.η₀)^2 < ζ₁) (θ : ℝ) (hθ : 0 < θ) :
    ∃ st' : SkeletonState X N, st'.S = st.S ∧ st'.maxActiveMarks = st.maxActiveMarks ∧
      st'.η₀ ≤ 2*st.η₀+θ ∧ st'.extDom = st.extDom ∧ ‖st'.P-st.P‖ ≤ θ ∧
      (IsEmbedding st.P → IsEmbedding st'.P) ∧ ContDiffOn ℝ ∞ₛ (st'.extMap σ) D₁ ∧
      st'.extAdm σ ⊆ D₁ ∧
      ∀ y ∈ st'.extAdm σ, ∀ v ∈ X.faceDir σ,
        ‖v‖^2-‖fderiv ℝ (st'.extMap σ) y v‖^2 ≤ (ζ₁+θ)*‖v‖^2 := by
  classical
  have hE := st.extAdm_compact σ hσ
  choose k ψ r c κ μ hr hc hκ hμ hψ hsub hav hkill hlow hcap hT using
    fun y : st.extAdm σ => st.local_plan_in σ hσ hbdry hDo ζ₁ hζ₁ y.val y.property (hED y.property)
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
  obtain ⟨κ₀,hκ₀,hnear⟩ := st.adm_near σ hσ K₀ hK₀ (iUnion_subset fun i => (hsub i.val).trans hD₁) ρ hρ
  obtain ⟨κ₁,hκ₁,hκ₁'⟩ := finite_pos_lower (fun i : T => κ i.val) fun i => hκ i.val
  obtain ⟨μ₁,hμ₁,hμ₁'⟩ := finite_pos_lower (fun i : T => μ i.val) fun i => hμ i.val
  obtain ⟨g₁,hg₁,hg₁'⟩ := finite_pos_lower (fun i : T => 1-c i.val) fun i => sub_pos.mpr (hc i.val)
  obtain ⟨cₑ,hcₑ0,hcₑ,hAs⟩ := st.deriv_strict σ hσ
  let c₀ := max (1-g₁) cₑ
  have hc₀0 : 0 ≤ c₀ := hcₑ0.trans (le_max_right _ _)
  have hc₀1 : c₀ < 1 := max_lt (by linarith) hcₑ
  have hcc (i : T) : c i.val ≤ c₀ := (by linarith [hg₁' i] : c i.val ≤ 1-g₁).trans (le_max_left _ _)
  let θ₁ := min (min (θ/3) (κ₁/2)) (min (min κ₀ (μ₁/2)) (min ((1-c₀)/4) (1/64)))
  have hθ₁ : 0 < θ₁ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (lt_min hκ₀ (by positivity)) (lt_min (by linarith) (by norm_num)))
  have t1 : θ₁ ≤ θ/3 := (min_le_left _ _).trans (min_le_left _ _)
  have t2 : θ₁ ≤ κ₁/2 := (min_le_left _ _).trans (min_le_right _ _)
  have t3 : θ₁ ≤ κ₀ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have t4 : θ₁ ≤ μ₁/2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have t5 : θ₁ ≤ (1-c₀)/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have t6 : θ₁ ≤ 1/64 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let J := Σ i : T, Fin (k i.val)
  let L₀ : ℝ := (Fintype.card J:ℝ)+1
  have hL₀ : 0 < L₀ := by positivity
  let d := (1-c₀)/16
  have hd : 0 < d := by simp only [d]; linarith
  have hd1 : d ≤ 1/16 := by simp only [d]; linarith
  obtain ⟨M,hM⟩ := exists_nat_gt (2/(d^2*μ₁)+4*L₀/(μ₁^2*θ₁)+1)
  have hM0 : (0:ℝ) < M := lt_trans (by positivity) hM
  have hM3 : (1:ℝ) < M := lt_trans' hM (by
    have : 0 < 2/(d^2*μ₁)+4*L₀/(μ₁^2*θ₁) := by positivity
    linarith)
  have hM1 : 2/(d^2*μ₁) < M := lt_trans (by
    have : 0 < 4*L₀/(μ₁^2*θ₁) := by positivity
    linarith) hM
  have hM2 : 4*L₀/(μ₁^2*θ₁) < M := lt_trans (by
    have : 0 < 2/(d^2*μ₁) := by positivity
    linarith) hM
  let δ := Real.sqrt (2/(M*μ₁))
  have hδ2 : δ^2 = 2/(M*μ₁) := Real.sq_sqrt (by positivity)
  let t := θ₁/(L₀*M)
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hδd : δ ≤ d := by
    apply le_of_sq_le_sq _ hd.le
    rw [hδ2,div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hM1
    linarith
  have hδ1 : δ ≤ 1/4 := by linarith
  have hδc : (1+2*δ)^2*(c₀+θ₁) < 1 := by
    have e1 : (1+2*δ)^2 ≤ 1+5*δ := by nlinarith
    have e2 : c₀+θ₁ ≤ 1 := by linarith
    have e3 : 0 ≤ c₀+θ₁ := by linarith
    have e4 := mul_le_mul_of_nonneg_right e1 e3
    have e5 : 5*δ*(c₀+θ₁) ≤ 5*δ := mul_le_of_le_one_right (by positivity) e2
    have e6 : δ ≤ (1-c₀)/16 := hδd
    linarith
  have htt : t ≤ 1/32 := by
    have e1 : 1 ≤ L₀*M := by
      have : 1 ≤ L₀ := by simp only [L₀]; linarith [(Nat.cast_nonneg (Fintype.card J) : (0:ℝ) ≤ _)]
      nlinarith
    have e2 : t ≤ θ₁ := div_le_self hθ₁.le e1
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
      sub := (hsub _).trans hD₁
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
  obtain ⟨st',R⟩ := st.run_axis_plan σ κ₁ hn hcodim hR hσ hbdry hDo hD₁ hsm t θ₁ htt (by linarith) (by linarith)
    δ hδ0 hδ1 hδt μ₁ hμ₁ t4 c₀ hc₀0 hδc ws
    (fun w hw => by
      obtain ⟨j,rfl⟩ := hws w hw
      exact ⟨hsub _,_,mem_closedBall_self (hr _).le,st.adm_plane hσ j.1.1.val.property⟩)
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
      exact hmix y v _ ((hAs y (hD₁ (hsub _ hy)) v).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))) fun i hi => hq i y hi v)
    hlen
  have hσ' : σ.val ∉ st'.S := by rw [R.same_S]; exact hσ
  have hθθ : (ws.length:ℝ)*t ≤ θ := hlen.trans (t1.trans (by linarith))
  let V' : PL.𝔼 n → PL.𝔼 N := fun y => if y ∈ X.axPlane σ then st'.extMap σ y else st.extMap σ y
  have hV' (y) (hy : y ∈ X.axPlane σ) : V' y = st'.extMap σ y := if_pos hy
  have hadm (y) (hy : y ∈ st'.extAdm σ) : y ∈ st.extDom σ ∧ y ∈ cthickening ρ (st.extAdm σ) := by
    have hyA : y ∈ st.adm σ V' := by
      rw [st'.extAdm_eq σ hσ'] at hy
      have hyp : y ∈ X.axPlane σ := simplex_plane hy.2.1
      refine ⟨by rw [← R.dom]; exact hy.1,hy.2.1,fun i hi => ?_⟩
      obtain ⟨j,hjp,hjq⟩ := (R.marks _ _).mpr ⟨i,rfl,rfl⟩
      have h1 := contactDefect_nonpos_iff.mp (hy.2.2 j (by rw [hjp]; exact hi))
      rw [hjp,hjq] at h1
      exact contactDefect_nonpos_iff.mpr (by rw [hV' y hyp]; exact h1)
    refine ⟨hyA.1,thickening_subset_cthickening _ _ (hnear V' (fun z => ?_) (fun z hz => ?_) hyA)⟩
    · by_cases h : z ∈ X.axPlane σ
      · rw [hV' z h]; exact (R.near z h).trans (hlen.trans t3)
      · have : V' z = st.extMap σ z := if_neg h
        rw [this,sub_self,norm_zero]; exact hκ₀.le
    · by_cases h : z ∈ X.axPlane σ
      · rw [hV' z h]
        refine R.far z h fun w hw => ?_
        obtain ⟨j,rfl⟩ := hws w hw
        exact fun h => hz (mem_iUnion.mpr ⟨j.1.1,h⟩)
      · exact if_neg h
  refine ⟨st',R.same_S,R.same_max,by linarith [R.eta],R.dom,R.close.trans hθθ,R.emb,R.smooth,?_,?_⟩
  · intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hρO (hadm y hy).2)
    exact hsub i.val (hOB i hi)
  intro y hy v hv
  have hyD := (hadm y hy).1
  have hyK := (hadm y hy).2
  have hyp := st'.adm_plane hσ' hy
  have hs1 : ∑ i, f i y = 1 := by rw [← hfsum]; exact f.sum_eq_one hyK
  have h1 := R.lower y hyD hyp v (by rw [← faceDir_eq_axSub]; exact hv)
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
  have h4 := mul_le_mul_of_nonneg_right hθθ (sq_nonneg ‖v‖)
  change a+_-_ ≤ _ at h1
  linarith

end PL