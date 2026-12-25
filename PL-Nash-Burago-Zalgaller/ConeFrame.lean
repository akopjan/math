module

public import ConeProfile

@[expose] public section

/-! The normal frame along the strip `A(s)+λ r e(s)`, the corresponding
rotations of the normal space, and uniform bounds of the angular map. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

local notation "∞ₛ" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {n N : ℕ} {X : Polyhedron n} {τ σ θ : X.K.faces}

/-- Dimension of the plane of a face. -/
theorem finrank_axSub (τ : X.K.faces) : Module.finrank ℝ (X.axSub τ τ)+1 = τ.val.card := by
  have hne := X.K.nonempty_of_mem_faces τ.property
  obtain ⟨k,hk⟩ : ∃ k, τ.val.card = k+1 := ⟨τ.val.card-1,by have := hne.card_pos; omega⟩
  have h1 : Module.finrank ℝ (faceSpan τ.val) = k := by
    have hi := X.K.indep τ.property
    have hr : Set.range (fun v : τ.val => v.val) = (τ.val : Set (PL.𝔼 X.m)) := by ext v; simp
    have e : faceSpan τ.val = vectorSpan ℝ (Set.range (fun v : τ.val => v.val)) := by
      have h2 : affineSpan ℝ (simplex τ.val) = affineSpan ℝ (τ.val : Set (PL.𝔼 X.m)) :=
        affineSpan_convexHull _
      unfold faceSpan
      rw [h2,direction_affineSpan,hr]
    rw [e]
    exact hi.finrank_vectorSpan (by rw [Fintype.card_coe]; exact hk)
  have h2 : Module.finrank ℝ (X.axSub τ τ) ≤ Module.finrank ℝ (faceSpan τ.val) :=
    Submodule.finrank_map_le _ _
  have h3 : Module.finrank ℝ (faceSpan τ.val) ≤ Module.finrank ℝ (X.axSub τ τ) := by
    have e : (X.axSub τ τ).map (X.lift τ).toLinearMap = faceSpan τ.val := by
      ext w
      constructor
      · rintro ⟨z,-,rfl⟩; exact lift_mem z
      · intro hw; exact ⟨X.lin τ w,lin_mem_axSub hw,lift_lin hw⟩
    rw [← e]; exact Submodule.finrank_map_le _ _
  omega

namespace SkeletonState
variable {st : SkeletonState X N} {T : PL.𝔼 n → X.Fam N} {O : Set (PL.𝔼 n)} {e : PL.𝔼 n → PL.𝔼 N}
  {c κ R₀ : ℝ} {Rf : PL.𝔼 n × ℝ → PL.𝔼 N →L[ℝ] PL.𝔼 N}

theorem ConeBase.restrict (B : st.ConeBase τ T O) {O' : Set (PL.𝔼 n)} (h1 : IsOpen O')
    (h2 : st.extAdm τ ⊆ O') (h3 : O' ⊆ O) : st.ConeBase τ T O' where
  open_ := h1
  adm := h2
  dom := h3.trans B.dom
  axis := B.axis.mono h3
  smooth := B.smooth
  coh := B.coh
  small := B.small
  normal := fun s hs => B.normal s (h3 hs)
  deriv := fun s hs => B.deriv s (h3 hs)

theorem ConePole.restrict (Q : st.ConePole τ T e O c κ) {O' : Set (PL.𝔼 n)} (h3 : O' ⊆ O) :
    st.ConePole τ T e O' c κ where
  smooth := Q.smooth.mono h3
  unit := fun s hs => Q.unit s (h3 hs)
  perp := fun s hs => Q.perp s (h3 hs)
  c_pos := Q.c_pos
  κ_pos := Q.κ_pos
  κ_le := Q.κ_le
  low := fun s hs => Q.low s (h3 hs)
  pole := fun s hs => Q.pole s (h3 hs)

/-- Derivative of the strip `A(s)+λ r e(s)`. -/
def stripB (st : SkeletonState X N) (τ : X.K.faces) (e : PL.𝔼 n → PL.𝔼 N) (lam : ℝ) {k : ℕ}
    (j : PL.𝔼 k ≃L[ℝ] (X.axSub τ τ × ℝ)) (x : PL.𝔼 n × ℝ) : PL.𝔼 k →L[ℝ] PL.𝔼 N :=
  (((fderiv ℝ (st.extMap τ) x.1+(lam*x.2) • fderiv ℝ e x.1).comp (X.axSub τ τ).subtypeL).coprod
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (e x.1))).comp j.toContinuousLinearMap

theorem stripB_apply (lam : ℝ) {k : ℕ} (j : PL.𝔼 k ≃L[ℝ] (X.axSub τ τ × ℝ)) (s : PL.𝔼 n) (r : ℝ)
    (v : PL.𝔼 k) : stripB st τ e lam j (s,r) v =
      (fderiv ℝ (st.extMap τ) s (j v).1.val+(lam*r) • fderiv ℝ e s (j v).1.val)+(j v).2 • e s := rfl

set_option maxHeartbeats 800000 in
/-- Orthonormal frame of the complement to the strip. -/
theorem ConeBase.exists_coneFrame (B : st.ConeBase τ T O) (Q : st.ConePole τ T e O c κ)
    (hcodim : n < N) (hτ : τ.val ∉ st.S) (hbdry : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ st.S)
    (lam : ℝ) :
    ∃ (I : PL.𝔼 n × ℝ → (PL.𝔼 (N-τ.val.card) →ₗᵢ[ℝ] PL.𝔼 N)) (O' : Set (PL.𝔼 n)) (R₀ : ℝ),
      0 < R₀ ∧ IsOpen O' ∧ st.extAdm τ ⊆ O' ∧ O' ⊆ O ∧
      ContDiffOn ℝ ∞ₛ (fun x => (I x).toContinuousLinearMap) (O' ×ˢ Ioo (-R₀) R₀) ∧
      (∀ s ∈ O', ∀ r ∈ Ioo (-R₀) R₀, ∀ h, ⟪I (s,r) h,e s⟫ = 0 ∧ ∀ w ∈ X.axSub τ τ,
        ⟪I (s,r) h,fderiv ℝ (st.extMap τ) s w+(lam*r) • fderiv ℝ e s w⟫ = 0) ∧
      ∀ s ∈ O', ∀ p, (∀ w ∈ X.axSub τ τ, ⟪p,fderiv ℝ (st.extMap τ) s w⟫ = 0) → ⟪p,e s⟫ = 0 →
        I (s,0) (ContinuousLinearMap.adjoint (I (s,0)).toContinuousLinearMap p) = p := by
  classical
  have hfr := finrank_axSub τ
  have hle : Module.finrank ℝ (X.axSub τ τ) ≤ n := by
    have := Submodule.finrank_le (X.axSub τ τ)
    rwa [finrank_euclideanSpace_fin] at this
  have hcard : τ.val.card ≤ N := by omega
  let j : PL.𝔼 τ.val.card ≃L[ℝ] (X.axSub τ τ × ℝ) := ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_euclideanSpace_fin,Module.finrank_prod,Module.finrank_self]; exact hfr.symm)
  let B₂ : PL.𝔼 n × ℝ → PL.𝔼 τ.val.card →L[ℝ] PL.𝔼 N := stripB st τ e lam j
  have hEs : ContDiffOn ℝ ∞ₛ e O := Q.smooth
  have hB₂ : ContDiffOn ℝ ∞ₛ B₂ (O ×ˢ (univ : Set ℝ)) := by
    refine contDiffOn_clm_apply.mpr fun v => ?_
    have p1 : ContDiffOn ℝ ∞ₛ (fun x : PL.𝔼 n × ℝ => x.1) (O ×ˢ (univ : Set ℝ)) :=
      contDiff_fst.contDiffOn
    have p2 : ContDiffOn ℝ ∞ₛ (fun x : PL.𝔼 n × ℝ => x.2) (O ×ˢ (univ : Set ℝ)) :=
      contDiff_snd.contDiffOn
    have q1 : ContDiffOn ℝ ∞ₛ (fun x : PL.𝔼 n × ℝ => fderiv ℝ (st.extMap τ) x.1)
        (O ×ˢ (univ : Set ℝ)) :=
      (B.axis.fderiv_of_isOpen (m := ∞ₛ) B.open_ (by simp)).comp p1 fun x hx => hx.1
    have q2 : ContDiffOn ℝ ∞ₛ (fun x : PL.𝔼 n × ℝ => fderiv ℝ e x.1) (O ×ˢ (univ : Set ℝ)) :=
      (hEs.fderiv_of_isOpen (m := ∞ₛ) B.open_ (by simp)).comp p1 fun x hx => hx.1
    have q3 : ContDiffOn ℝ ∞ₛ (fun x : PL.𝔼 n × ℝ => e x.1) (O ×ˢ (univ : Set ℝ)) :=
      hEs.comp p1 fun x hx => hx.1
    exact ((q1.clm_apply contDiffOn_const).add
      ((contDiffOn_const.mul p2).smul (q2.clm_apply contDiffOn_const))).add
        (contDiffOn_const.smul q3)
  have hinj0 (s) (hs : s ∈ O) : Function.Injective (B₂ (s,0)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    change stripB st τ e lam j (s,0) v = 0 at hv
    rw [stripB_apply,mul_zero,zero_smul,add_zero] at hv
    have h1 : (j v).2 = 0 := by
      have h2 := congrArg (fun z => ⟪e s,z⟫) hv
      simp only [inner_add_right,inner_smul_right,Q.perp s hs _ (j v).1.property,inner_zero_right,
        zero_add,real_inner_self_eq_norm_sq,Q.unit s hs,one_pow,mul_one] at h2
      exact h2
    rw [h1,zero_smul,add_zero] at hv
    have h2 : (j v).1 = 0 := axB_inj hτ (B.dom hs) (hv.trans (map_zero (st.axB τ s)).symm)
    exact j.injective ((Prod.ext h2 h1 : j v = 0).trans (map_zero j).symm)
  let D : Set (PL.𝔼 n × ℝ) := (O ×ˢ (univ : Set ℝ)) ∩ B₂ ⁻¹' {L | Function.Injective L}
  have hD : IsOpen D := hB₂.continuousOn.isOpen_inter_preimage (B.open_.prod isOpen_univ)
    ContinuousLinearMap.isOpen_injective
  obtain ⟨K',y₀,ρ,hy₀,hK',hy₀',hstar,hKK,hρ,hρK,hρi⟩ := st.adm_retraction hτ hbdry
  have hK := st.extAdm_compact τ hτ
  have hB0 : ContinuousOn (fun s => B₂ (s,0)) (st.extAdm τ) :=
    hB₂.continuousOn.comp (by fun_prop) fun s hs => ⟨B.adm hs,mem_univ _⟩
  obtain ⟨f,hf,hf'⟩ := exists_normal_frame_retract (r := N-τ.val.card) (G := PL.𝔼 τ.val.card)
    (F := PL.𝔼 N) (by rw [finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]; omega)
    hK' hy₀' hstar hKK ρ hρ hρK hρi (fun s => B₂ (s,0)) hB0 (fun s hs => hinj0 s (B.adm hs))
  have hKD : st.extAdm τ ×ˢ ({0} : Set ℝ) ⊆ D := by
    rintro ⟨s,r⟩ ⟨hs,hr⟩
    have hr' : r = 0 := hr
    subst hr'
    exact ⟨⟨B.adm hs,mem_univ _⟩,hinj0 s (B.adm hs)⟩
  obtain ⟨g,O₂,hO₂,hKO₂,hO₂D,hg,hg',-⟩ := smooth_normal_frame (r := N-τ.val.card)
    (hK.prod isCompact_singleton) hD hKD B₂ (hB₂.mono inter_subset_left) (fun x hx => hx.2)
    (fun x => f x.1) (hf.comp continuousOn_fst fun x hx => hx.1)
    (fun x hx => (hf' x.1 hx.1).1)
    (fun x hx i v => by
      have h1 : x = (x.1,0) := Prod.ext rfl hx.2
      rw [h1]; exact (hf' x.1 hx.1).2 i v) one_pos
  obtain ⟨U,W,hU,hW,hKU,h0W,hUW⟩ := generalized_tube_lemma hK isCompact_singleton hO₂ hKO₂
  obtain ⟨R₀,hR₀,hRW⟩ := Metric.isOpen_iff.mp hW 0 (h0W rfl)
  rw [Real.ball_eq_Ioo,zero_sub,zero_add] at hRW
  have hg0 : Orthonormal ℝ (g (y₀,0)) := (hg' _ (hKO₂ (mk_mem_prod hy₀ (mem_singleton (0:ℝ))))).1
  let I : PL.𝔼 n × ℝ → (PL.𝔼 (N-τ.val.card) →ₗᵢ[ℝ] PL.𝔼 N) := fun x =>
    if h : Orthonormal ℝ (g x) then frameIso (g x) h else frameIso _ hg0
  have hI (x) (hx : x ∈ O₂) : ∃ h : Orthonormal ℝ (g x), I x = frameIso (g x) h :=
    ⟨(hg' x hx).1,dif_pos _⟩
  have hsub (s) (hs : s ∈ U ∩ O) (r) (hr : r ∈ Ioo (-R₀) R₀) : (s,r) ∈ O₂ := hUW ⟨hs.1,hRW hr⟩
  have h00 : (0:ℝ) ∈ Ioo (-R₀) R₀ := ⟨by linarith,hR₀⟩
  refine ⟨I,U ∩ O,R₀,hR₀,hU.inter B.open_,fun s hs => ⟨hKU hs,B.adm hs⟩,inter_subset_right,
    ?_,?_,?_⟩
  · have hgm : ContDiffOn ℝ ∞ₛ g ((U ∩ O) ×ˢ Ioo (-R₀) R₀) :=
      hg.mono fun x hx => hsub x.1 hx.1 x.2 hx.2
    refine frameIso_contDiffOn (f := g) hgm I
      fun x hx => ?_
    obtain ⟨h,e1⟩ := hI x (hsub x.1 hx.1 x.2 hx.2)
    rw [e1]; exact frameIso_clm _ h
  · intro s hs r hr h
    obtain ⟨ho,e1⟩ := hI _ (hsub s hs r hr)
    have hp := (hg' _ (hsub s hs r hr)).2
    rw [e1]
    refine ⟨frameIso_perp _ ho (fun i => ?_) h,fun w hw => frameIso_perp _ ho (fun i => ?_) h⟩
    · have h1 := hp i (j.symm (0,1))
      have h2 : B₂ (s,r) (j.symm (0,1)) = e s := by
        change stripB st τ e lam j (s,r) _ = _
        rw [stripB_apply,ContinuousLinearEquiv.apply_symm_apply]
        simp
      rwa [h2] at h1
    · have h1 := hp i (j.symm (⟨w,hw⟩,0))
      have h2 : B₂ (s,r) (j.symm (⟨w,hw⟩,0)) =
          fderiv ℝ (st.extMap τ) s w+(lam*r) • fderiv ℝ e s w := by
        change stripB st τ e lam j (s,r) _ = _
        rw [stripB_apply,ContinuousLinearEquiv.apply_symm_apply]
        simp
      rwa [h2] at h1
  · intro s hs p hp hpe
    obtain ⟨ho,e1⟩ := hI _ (hsub s hs 0 h00)
    rw [e1]
    refine frameIso_surj _ ho (hinj0 s hs.2) ?_ (hg' _ (hsub s hs 0 h00)).2 fun v => ?_
    · rw [finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]; omega
    · change ⟪p,stripB st τ e lam j (s,0) v⟫ = 0
      rw [stripB_apply,mul_zero,zero_smul,add_zero,inner_add_right,inner_smul_right,
        hp _ (j v).1.property,hpe,mul_zero,add_zero]

theorem adj_norm_le {k : ℕ} (I : PL.𝔼 k →ₗᵢ[ℝ] PL.𝔼 N) (p : PL.𝔼 N) :
    ‖ContinuousLinearMap.adjoint I.toContinuousLinearMap p‖ ≤ ‖p‖ := by
  have h1 := (ContinuousLinearMap.adjoint I.toContinuousLinearMap).le_opNorm p
  have h2 : ‖ContinuousLinearMap.adjoint I.toContinuousLinearMap‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact I.norm_toContinuousLinearMap_le
  exact h1.trans (mul_le_of_le_one_left (norm_nonneg _) h2)

/-- The rotation from the normal space at radius zero. -/
def coneRf {k : ℕ} (I : PL.𝔼 n × ℝ → (PL.𝔼 k →ₗᵢ[ℝ] PL.𝔼 N)) (x : PL.𝔼 n × ℝ) :
    PL.𝔼 N →L[ℝ] PL.𝔼 N :=
  (I x).toContinuousLinearMap.comp
    (ContinuousLinearMap.adjoint (I (x.1,0)).toContinuousLinearMap)

theorem coneRot_of_frame {k : ℕ} {I : PL.𝔼 n × ℝ → (PL.𝔼 k →ₗᵢ[ℝ] PL.𝔼 N)} {lam : ℝ} (hR₀ : 0 < R₀)
    (h1 : ContDiffOn ℝ ∞ₛ (fun x => (I x).toContinuousLinearMap) (O ×ˢ Ioo (-R₀) R₀))
    (h2 : ∀ s ∈ O, ∀ r ∈ Ioo (-R₀) R₀, ∀ h, ⟪I (s,r) h,e s⟫ = 0 ∧ ∀ w ∈ X.axSub τ τ,
      ⟪I (s,r) h,fderiv ℝ (st.extMap τ) s w+(lam*r) • fderiv ℝ e s w⟫ = 0)
    (h3 : ∀ s ∈ O, ∀ p, (∀ w ∈ X.axSub τ τ, ⟪p,fderiv ℝ (st.extMap τ) s w⟫ = 0) → ⟪p,e s⟫ = 0 →
      I (s,0) (ContinuousLinearMap.adjoint (I (s,0)).toContinuousLinearMap p) = p) :
    st.ConeRot τ e O R₀ (coneRf I) := by
  have h00 : (0:ℝ) ∈ Ioo (-R₀) R₀ := ⟨by linarith,hR₀⟩
  refine ⟨hR₀,?_,fun s hs => ?_,fun s hs p hp hpe => h3 s hs p hp hpe,fun s hs p w hw => ?_⟩
  · have h4 : ContDiffOn ℝ ∞ₛ (fun x : PL.𝔼 n × ℝ => (I (x.1,0)).toContinuousLinearMap)
        (O ×ˢ Ioo (-R₀) R₀) :=
      h1.comp (g := fun x => (I x).toContinuousLinearMap) (f := fun x : PL.𝔼 n × ℝ => (x.1,(0:ℝ)))
        (contDiff_fst.prodMk contDiff_const).contDiffOn fun x hx => ⟨hx.1,h00⟩
    exact h1.clm_comp (contDiff_adjoint.comp_contDiffOn h4)
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
    rw [one_mul]
    change ‖I (s,0) (ContinuousLinearMap.adjoint (I (s,0)).toContinuousLinearMap p)‖ ≤ _
    rw [(I (s,0)).norm_map]
    exact adj_norm_le _ p
  · have h4 := (h2 s hs 0 h00 (ContinuousLinearMap.adjoint (I (s,0)).toContinuousLinearMap p)).2 w hw
    rw [mul_zero,zero_smul,add_zero] at h4
    exact h4

theorem cutPole_dir {ρ : PL.𝔼 N → ℝ} {ψ : ℝ → ℝ} {e₁ : PL.𝔼 N} {L : PL.𝔼 n →L[ℝ] PL.𝔼 N} {cT κ' : ℝ}
    (hρ' : ∀ w, cT ≤ ‖w‖ → ρ w = ‖w‖) (hψ' : ∀ h, κ'*cT ≤ h → ψ h = h⁻¹) (hκ' : 0 ≤ κ')
    {ζ : PL.𝔼 n} (h0 : ζ ≠ 0) (h1 : cT ≤ ‖L (dirOf ζ)‖) (hh : κ'*‖L ζ‖ ≤ poleHeight e₁ (L ζ)) :
    cutPole ρ ψ e₁ (L (dirOf ζ)) = poleCoord e₁ (L ζ) := by
  have hζ : 0 < ‖ζ‖ := norm_pos_iff.mpr h0
  set v := L (dirOf ζ) with hv
  have h2 : L ζ = ‖ζ‖ • v := by rw [hv,← map_smul,smul_dirOf]
  rw [h2,poleCoord_smul _ _ _ hζ]
  refine cutPole_eq (hρ' _ h1) (hψ' _ ?_)
  rw [h2] at hh
  unfold poleHeight at hh ⊢
  rw [norm_smul,norm_norm,inner_smul_right] at hh
  have h5 : κ'*‖v‖ ≤ ‖v‖+⟪e₁,v⟫ := by
    refine le_of_mul_le_mul_left ?_ hζ
    linarith
  exact (mul_le_mul_of_nonneg_left h1 hκ').trans h5

/-- The angular coordinate in the frame, as a smooth function with bounded
values and derivatives. -/
theorem ConeBase.exists_angular (B : st.ConeBase τ T O) (Q : st.ConePole τ T e O c κ)
    (R : st.AxisReady τ) (hτ : τ.val ∉ st.S) {k : ℕ} {I : PL.𝔼 n × ℝ → (PL.𝔼 k →ₗᵢ[ℝ] PL.𝔼 N)}
    (hR₀ : 0 < R₀)
    (h1 : ContDiffOn ℝ ∞ₛ (fun x => (I x).toContinuousLinearMap) (O ×ˢ Ioo (-R₀) R₀))
    {C : Set (PL.𝔼 n)} (hC : IsCompact C) (hCO : C ⊆ O) :
    ∃ (W : X.K.faces → PL.𝔼 n × PL.𝔼 n → PL.𝔼 k) (M : ℝ), 0 ≤ M ∧ (∀ σ, ContDiff ℝ ∞ₛ (W σ)) ∧
      (∀ σ x, ‖W σ x‖ ≤ M ∧ ‖fderiv ℝ (W σ) x‖ ≤ M) ∧
      ∀ s ∈ C, s ∈ X.axPlane τ → ∀ σ : X.K.faces, τ.val ⊆ σ.val → ∀ z, X.perpLin τ σ z ≠ 0 →
        κ/2*‖T s σ (X.perpLin τ σ z)‖ ≤ poleHeight (e s) (T s σ (X.perpLin τ σ z)) →
        W σ (s,dirOf (X.perpLin τ σ z)) =
          ContinuousLinearMap.adjoint (I (s,0)).toContinuousLinearMap
            (poleCoord (e s) (T s σ (X.perpLin τ σ z))) := by
  classical
  have hκ := Q.κ_pos
  obtain ⟨cT,hcT,hlow⟩ := B.perp_low_compact R hτ hC hCO
  obtain ⟨ρ,hρ,hρ'⟩ := exists_smooth_norm (PL.𝔼 N) hcT
  obtain ⟨ψ,hψ,hψ'⟩ := exists_inv_cut (a := κ/2*cT) (by positivity)
  obtain ⟨k₃,b1,-,b3,-,W₃,-,b6,b7⟩ := smooth_cutoff (isCompact_closedBall (0 : PL.𝔼 n) 1)
    isOpen_univ (subset_univ _)
  obtain ⟨k₂,d1,-,d3,d4,W₂,-,d6,d7⟩ := smooth_cutoff hC B.open_ hCO
  have h00 : (0:ℝ) ∈ Ioo (-R₀) R₀ := ⟨by linarith,hR₀⟩
  have hTs (σ : X.K.faces) : ContDiff ℝ ∞ₛ fun s => T s σ := contDiff_pi.mp B.smooth σ
  have hI0 : ContDiffOn ℝ ∞ₛ (fun s : PL.𝔼 n =>
      ContinuousLinearMap.adjoint (I (s,0)).toContinuousLinearMap) O :=
    contDiff_adjoint.comp_contDiffOn (h1.comp (g := fun x => (I x).toContinuousLinearMap)
      (f := fun s : PL.𝔼 n => (s,(0:ℝ))) (contDiff_id.prodMk contDiff_const).contDiffOn
        fun s hs => ⟨hs,h00⟩)
  let W (σ : X.K.faces) (x : PL.𝔼 n × PL.𝔼 n) : PL.𝔼 k := (k₂ x.1*k₃ x.2) •
    ContinuousLinearMap.adjoint (I (x.1,0)).toContinuousLinearMap
      (cutPole ρ ψ (e x.1) (T x.1 σ x.2))
  have hWs (σ : X.K.faces) : ContDiff ℝ ∞ₛ (W σ) := by
    refine contDiff_cut (κ := fun x : PL.𝔼 n × PL.𝔼 n => k₂ x.1*k₃ x.2)
      (U := Prod.fst ⁻¹' O) ((d1.comp contDiff_fst).mul (b1.comp contDiff_snd))
      (B.open_.preimage continuous_fst) ?_ ?_
    · refine (closure_minimal ?_ ((isClosed_tsupport k₂).preimage continuous_fst)).trans
        (preimage_mono d4)
      intro x hx
      exact subset_tsupport _ (left_ne_zero_of_mul hx)
    · exact (hI0.comp contDiff_fst.contDiffOn fun x hx => hx).clm_apply
        (cutPole_smooth hρ hψ (Q.smooth.comp contDiff_fst.contDiffOn fun x hx => hx)
          (((hTs σ).comp contDiff_fst).clm_apply contDiff_snd).contDiffOn)
  have hWc (σ : X.K.faces) : HasCompactSupport (W σ) := by
    refine HasCompactSupport.intro (d3.prod b3) fun x hx => ?_
    have h0 : k₂ x.1*k₃ x.2 = 0 := by
      by_contra h
      exact hx ⟨subset_tsupport _ (left_ne_zero_of_mul h),subset_tsupport _ (right_ne_zero_of_mul h)⟩
    simp only [W]; rw [h0,zero_smul]
  choose M' hM' using fun σ => exists_profile (hWs σ) (hWc σ)
  have hle (σ) : M' σ ≤ ∑ σ,M' σ :=
    Finset.single_le_sum (f := M') (fun i _ => (hM' i).nonneg) (Finset.mem_univ σ)
  have hM (σ) := (hM' σ).mono (hle σ)
  have hM0 : 0 ≤ ∑ σ,M' σ := Finset.sum_nonneg fun σ _ => (hM' σ).nonneg
  refine ⟨W,∑ σ,M' σ,hM0,hWs,fun σ x => ⟨(hM σ).bound x,
    norm_fderiv_le_of_lip' ℝ hM0 (Eventually.of_forall fun z => (hM σ).lip z x)⟩,?_⟩
  intro s hs hp σ hσ z h0 hh
  have h2 := cutPole_dir (e₁ := e s) (L := T s σ) hρ' hψ' (by positivity) h0
    (perpLow_dir (hlow s hs hp) hσ h0) hh
  simp only [W]
  rw [d7 _ (d6 hs),b7 _ (b6 (mem_closedBall_zero_iff.mpr (dirOf_norm_le _))),one_mul,one_smul,h2]

end SkeletonState
end PL
