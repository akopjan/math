module

public import ConeFrame
public import ConeTubePert
public import TubeCoherence

@[expose] public section

/-! The conical form (34) around a face `τ` of positive dimension with
cofaces, from a state whose exterior maps have orthogonal tube form. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

local notation "∞ₛ" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {n N : ℕ} {X : Polyhedron n} {τ σ θ : X.K.faces}

/-! ### Feet and transverse directions -/

theorem isFoot_data (h : τ.val ⊆ σ.val) {t x : PL.𝔼 X.m} (hf : X.IsFoot σ τ.val t x) :
    X.foot τ σ (X.chart σ x) = X.chart τ t ∧
      X.perp τ σ (X.chart σ x) = X.chart σ x-X.chart σ t ∧
      X.trv τ σ (x-t) = X.chart σ x-X.chart σ t ∧ X.tr τ σ (x-t) = x-t ∧ x-t ∈ X.sec τ σ := by
  set d := X.chart σ x-X.chart σ t with hd
  have h1 (w) (hw : w ∈ X.axSub τ σ) : ⟪d,w⟫ = 0 := hf.perp w (by rw [X.axisDir_eq]; exact hw)
  have h2 : X.axProj τ σ d = 0 := by
    have h3 := h1 _ (axProj_mem (τ := τ) (σ := σ) d)
    have h4 : ⟪d,X.axProj τ σ d⟫ = ‖X.axProj τ σ d‖^2 := by
      have h5 : ⟪X.axProj τ σ d+X.perpLin τ σ d,X.axProj τ σ d⟫ = ‖X.axProj τ σ d‖^2 := by
        rw [inner_add_left,inner_perpLin d (axProj_mem d),add_zero,real_inner_self_eq_norm_sq]
      rwa [ax_add_perp] at h5
    rw [h4] at h3
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3)
  have h3 : X.perpLin τ σ d = d := by rw [perpLin_apply,h2,sub_zero]
  have h4 : X.footLin τ σ d = 0 := by rw [footLin_apply,h2,map_zero]
  have hl : X.lin σ (x-t) = d := X.lin_sub σ x t
  have h5 : X.trv τ σ (x-t) = d := by unfold Polyhedron.trv; rw [hl,h3]
  refine ⟨?_,?_,h5,?_,?_⟩
  · have h6 := foot_sub (X := X) (τ := τ) (σ := σ) (X.chart σ x) (X.chart σ t)
    rw [← hd,h4,foot_axis h hf.mem_axis,sub_eq_zero] at h6
    exact h6
  · have h6 := perp_sub (X := X) (τ := τ) (σ := σ) (X.chart σ x) (X.chart σ t)
    rwa [← hd,h3,perp_axis hf.mem_axis,sub_zero] at h6
  · have h6 : X.axPart τ σ (x-t) = 0 := by
      change X.lift τ (X.footLin τ σ (X.lin σ (x-t))) = 0
      rw [hl,h4,map_zero]
    unfold Polyhedron.tr; rw [h6,sub_zero]
  · have h6 := sector_add_axis h (ctr_interior τ)
      (sub_mem_sector (simplex_mono h (X.ctr_mem τ)) hf.mem_face)
      (sub_mem_faceSpan (X.ctr_mem τ) hf.mem_axis)
    rwa [sub_add_sub_cancel] at h6

theorem coh_sec (h1 : τ.val ⊆ σ.val) (h2 : τ.val ⊆ θ.val) {u : PL.𝔼 X.m} (hu : u ∈ X.sec τ σ)
    (hu' : u ∈ X.sec τ θ) {P : X.Fam N} (hP : P ∈ X.coherent N τ) :
    P σ (X.trv τ σ u) = P θ (X.trv τ θ u) := by
  obtain ⟨ε₁,hε₁,k1⟩ := hu
  obtain ⟨ε₂,hε₂,k2⟩ := hu'
  have hm : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  have ht : 0 < min ε₁ ε₂/2 := half_pos hm
  have htm : min ε₁ ε₂/2 < min ε₁ ε₂ := half_lt_self hm
  have h := hP σ θ h1 h2 _ (k1 _ ⟨ht,htm.trans_le (min_le_left _ _)⟩)
    (k2 _ ⟨ht,htm.trans_le (min_le_right _ _)⟩)
  rw [perp_chart,perp_chart,add_sub_cancel_left,trv_smul,trv_smul,map_smul,map_smul] at h
  exact smul_right_injective _ ht.ne' h

theorem chart_dist_axis (h : τ.val ⊆ σ.val) {x y : PL.𝔼 X.m} (hx : x ∈ simplex τ.val)
    (hy : y ∈ simplex τ.val) : ‖X.chart σ x-X.chart σ y‖ = ‖X.chart τ x-X.chart τ y‖ := by
  have h1 := X.trans_sub (σ := σ) (θ := τ) (simplex_mono h hx) hx (simplex_mono h hy) hy
  rw [X.lin_sub,X.lin_sub] at h1
  rw [← h1,(X.trans σ τ).norm_map]

/-- Derivative of the normalized ray. -/
theorem ray_deriv_gen {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (ℓ : E →L[ℝ] F) (e : F) (p u : E) (h0 : ℓ p ≠ 0)
    (hH : poleHeight e (ℓ p) ≠ 0) :
    ∃ r : ℝ, HasDerivAt (fun ε : ℝ => (poleHeight e (ℓ (p+ε • u)))⁻¹ • (p+ε • u))
      ((poleHeight e (ℓ p))⁻¹ • u+r • p) 0 := by
  have hline : HasDerivAt (fun t : ℝ => p+t • u) u 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add p
  have h1 : DifferentiableAt ℝ (fun z : F => poleHeight e z) (ℓ p) := by
    unfold poleHeight
    exact ((contDiffAt_norm ℝ h0 (n := 1)).differentiableAt (by norm_num)).add
      ((differentiableAt_const e).inner ℝ differentiableAt_id)
  have h2 : HasDerivAt (fun t : ℝ => ℓ (p+t • u)) (ℓ u) 0 := ℓ.hasFDerivAt.comp_hasDerivAt 0 hline
  have h3 : HasDerivAt (fun t : ℝ => poleHeight e (ℓ (p+t • u))) _ 0 :=
    h1.hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp)
  have hne : poleHeight e (ℓ (p+(0:ℝ) • u)) ≠ 0 := by rwa [zero_smul,add_zero]
  have h4 := (h3.fun_inv hne).fun_smul hline
  simp only [zero_smul,add_zero] at h4
  exact ⟨_,h4⟩

namespace SkeletonState

/-! ### The angular map -/

section Angle
variable (T : PL.𝔼 n → X.Fam N) (e : PL.𝔼 n → PL.𝔼 N) {k : ℕ}
  (I : PL.𝔼 n × ℝ → (PL.𝔼 k →ₗᵢ[ℝ] PL.𝔼 N)) (a : ℝ)

/-- The angular coordinate of a direction of a coface. -/
def angOn (τ σ : X.K.faces) (s : PL.𝔼 n) (u : PL.𝔼 X.m) : PL.𝔼 k :=
  a • ContinuousLinearMap.adjoint (I (s,0)).toContinuousLinearMap
    (poleCoord (e s) (T s σ (X.trv τ σ u)))

open Classical in
/-- The angular map of the conical form. -/
def ang (τ : X.K.faces) (s : PL.𝔼 n) (u : PL.𝔼 X.m) : PL.𝔼 k :=
  if h : ∃ σ : X.K.faces, τ.val ⊆ σ.val ∧ u ∈ X.sec τ σ then angOn T e I a τ h.choose s u else 0

variable {T e I a}

theorem ang_eq (hT : ∀ s, T s ∈ X.coherent N τ) (h : τ.val ⊆ σ.val) (s : PL.𝔼 n) {u : PL.𝔼 X.m}
    (hu : u ∈ X.sec τ σ) : ang T e I a τ s u = angOn T e I a τ σ s u := by
  have hex : ∃ σ : X.K.faces, τ.val ⊆ σ.val ∧ u ∈ X.sec τ σ := ⟨σ,h,hu⟩
  unfold ang angOn
  rw [dif_pos hex,coh_sec hex.choose_spec.1 h hex.choose_spec.2 hu (hT s)]

theorem angOn_smul (s : PL.𝔼 n) (u : PL.𝔼 X.m) {c : ℝ} (hc : 0 < c) :
    angOn T e I a τ σ s (c • u) = angOn T e I a τ σ s u := by
  unfold angOn; rw [trv_smul,map_smul,poleCoord_smul _ _ _ hc]

theorem ang_smul (hT : ∀ s, T s ∈ X.coherent N τ) (s : PL.𝔼 n) (u : PL.𝔼 X.m) {c : ℝ} (hc : 0 < c) :
    ang T e I a τ s (c • u) = ang T e I a τ s u := by
  by_cases h : ∃ σ : X.K.faces, τ.val ⊆ σ.val ∧ u ∈ X.sec τ σ
  · obtain ⟨σ,hσ,hu⟩ := h
    rw [ang_eq hT hσ s hu,ang_eq hT hσ s (sector_scale hσ (ctr_interior τ) hu hc.le),
      angOn_smul s u hc]
  · have h' : ¬∃ σ : X.K.faces, τ.val ⊆ σ.val ∧ c • u ∈ X.sec τ σ := by
      rintro ⟨σ,hσ,hu⟩
      have := sector_scale hσ (ctr_interior τ) hu (inv_pos.mpr hc).le
      rw [smul_smul,inv_mul_cancel₀ hc.ne',one_smul] at this
      exact h ⟨σ,hσ,this⟩
    unfold ang; rw [dif_neg h,dif_neg h']

end Angle

variable {st : SkeletonState X N} {T : PL.𝔼 n → X.Fam N} {O : Set (PL.𝔼 n)} {e : PL.𝔼 n → PL.𝔼 N}
  {c κ : ℝ} {k : ℕ} {I : PL.𝔼 n × ℝ → (PL.𝔼 k →ₗᵢ[ℝ] PL.𝔼 N)} {a : ℝ}

/-- Heights of transverse directions are positive. -/
theorem ConePole.height_pos (Q : st.ConePole τ T e O c κ) {s : PL.𝔼 n} (hs : s ∈ O)
    (h : τ.val ⊆ σ.val) {u : PL.𝔼 X.m} (hu : u ∈ X.sec τ σ) (ht : X.tr τ σ u = u) (h0 : u ≠ 0) :
    T s σ (X.trv τ σ u) ≠ 0 ∧ 0 < poleHeight (e s) (T s σ (X.trv τ σ u)) := by
  have h1 := (Q.low s hs).single h hu
  rw [ht] at h1
  have h2 : 0 < ‖T s σ (X.trv τ σ u)‖ :=
    (mul_pos Q.c_pos (norm_pos_iff.mpr h0)).trans_le h1
  exact ⟨norm_pos_iff.mp h2,(mul_pos Q.κ_pos h2).trans_le (Q.pole s hs σ h u hu)⟩

/-- The angular map separates transverse directions, with a linear bound. -/
theorem ConePole.ang_lower (Q : st.ConePole τ T e O c κ) (hT : ∀ s, T s ∈ X.coherent N τ)
    (hN : ∀ s ∈ O, s ∈ X.axPlane τ → ∀ σ z, ∀ w ∈ X.axSub τ τ,
      ⟪T s σ z,fderiv ℝ (st.extMap τ) s w⟫ = 0)
    (hI : ∀ s ∈ O, ∀ p, (∀ w ∈ X.axSub τ τ, ⟪p,fderiv ℝ (st.extMap τ) s w⟫ = 0) → ⟪p,e s⟫ = 0 →
      I (s,0) (ContinuousLinearMap.adjoint (I (s,0)).toContinuousLinearMap p) = p) (ha : 0 < a)
    {s : PL.𝔼 n} (hs : s ∈ O) (hp : s ∈ X.axPlane τ) (h1 : τ.val ⊆ σ.val) (h2 : τ.val ⊆ θ.val)
    {u v : PL.𝔼 X.m} (hu : u ∈ X.sec τ σ) (hv : v ∈ X.sec τ θ) (tu : X.tr τ σ u = u)
    (tv : X.tr τ θ v = v) (u0 : u ≠ 0) (v0 : v ≠ 0) :
    ‖(poleHeight (e s) (T s σ (X.trv τ σ u)))⁻¹ • u-
        (poleHeight (e s) (T s θ (X.trv τ θ v)))⁻¹ • v‖ ≤
      1/c*((1+1/κ)*(1/a))*‖ang T e I a τ s u-ang T e I a τ s v‖ := by
  have hc := Q.c_pos
  have hκ := Q.κ_pos
  obtain ⟨w0,hH⟩ := Q.height_pos hs h1 hu tu u0
  obtain ⟨w0',hH'⟩ := Q.height_pos hs h2 hv tv v0
  set w := T s σ (X.trv τ σ u) with hw
  set w' := T s θ (X.trv τ θ v) with hw'
  set H := poleHeight (e s) w
  set H' := poleHeight (e s) w'
  have b1 := Q.low s hs σ θ h1 h2 _ (sector_scale h1 (ctr_interior τ) hu (inv_pos.mpr hH).le)
    _ (sector_scale h2 (ctr_interior τ) hv (inv_pos.mpr hH').le)
  rw [tr_smul,tr_smul,tu,tv,trv_smul,trv_smul,map_smul,map_smul] at b1
  have b2 := direction_lip (Q.unit s hs) hκ w w' w0 w0' (Q.pole s hs σ h1 u hu) (Q.pole s hs θ h2 v hv)
  have fixp (σ : X.K.faces) (z : PL.𝔼 n) :
      I (s,0) (ContinuousLinearMap.adjoint (I (s,0)).toContinuousLinearMap
        (poleCoord (e s) (T s σ z))) = poleCoord (e s) (T s σ z) := by
    apply hI s hs
    · intro q hq
      unfold poleCoord
      rw [perpPart_apply,inner_smul_left,inner_sub_left,inner_smul_left,hN s hs hp σ z q hq,
        Q.perp s hs q hq]
      simp
    · rw [real_inner_comm]; exact inner_poleCoord (Q.unit s hs) _
  have b3 : ‖poleCoord (e s) w-poleCoord (e s) w'‖ =
      1/a*‖ang T e I a τ s u-ang T e I a τ s v‖ := by
    rw [ang_eq hT h1 s hu,ang_eq hT h2 s hv]
    unfold angOn
    rw [← smul_sub,← map_sub,norm_smul,Real.norm_of_nonneg ha.le,← mul_assoc,one_div,
      inv_mul_cancel₀ ha.ne',one_mul,← (I (s,0)).norm_map]
    congr 1
    rw [map_sub,map_sub]
    change _ = I (s,0) _-I (s,0) _
    rw [fixp,fixp]
  have b4 : ‖H⁻¹ • u-H'⁻¹ • v‖ ≤ ‖H⁻¹ • w-H'⁻¹ • w'‖/c := by
    rw [le_div_iff₀ hc,mul_comm]; exact b1
  refine b4.trans ?_
  rw [b3] at b2
  calc _ ≤ ((1+1/κ)*(1/a*‖ang T e I a τ s u-ang T e I a τ s v‖))/c :=
        div_le_div_of_nonneg_right b2 hc.le
    _ = _ := by ring

/-- Values of the conical maps in the inner tube. -/
theorem newMap_inner {κ' : PL.𝔼 n → ℝ} {χ : ℕ → ℝ → ℝ}
    {Ψ : X.K.faces → ConePar n × PL.𝔼 n → PL.𝔼 N} {m : ℕ} (h : τ.val ⊂ σ.val) {y : PL.𝔼 n}
    (h1 : κ' (X.foot τ σ y) = 1) (h2 : χ m ‖X.perp τ σ y‖ = 0) :
    st.newMap (coneMap τ κ' χ Ψ) m σ y =
      st.extMap σ y+coneVal (Ψ σ) (1,X.foot τ σ y,‖X.perp τ σ y‖) (X.perp τ σ y) := by
  unfold newMap
  rw [coneMap_coface h]
  unfold conePre conePar orthWeight
  rw [h1,h2,sub_zero,one_mul]

theorem inner_unit_deriv {O : Set (PL.𝔼 n)} (hO : IsOpen O) (he : ContDiffOn ℝ ∞ₛ e O)
    (h1 : ∀ s ∈ O, ‖e s‖ = 1) {s : PL.𝔼 n} (hs : s ∈ O) (w : PL.𝔼 n) :
    ⟪fderiv ℝ e s w,e s⟫ = 0 := by
  have hd : HasFDerivAt e (fderiv ℝ e s) s :=
    ((he.contDiffAt (hO.mem_nhds hs)).differentiableAt (by simp)).hasFDerivAt
  have h2 := hd.norm_sq
  have h3 : HasFDerivAt (fun x => ‖e x‖^2) (0 : PL.𝔼 n →L[ℝ] ℝ) s := by
    refine (hasFDerivAt_const (1:ℝ) s).congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hs] with z hz
    rw [h1 z hz,one_pow]
  have h4 := congrArg (fun L : PL.𝔼 n →L[ℝ] ℝ => L w) (h2.unique h3)
  have h5 : (2:ℝ)*⟪e s,fderiv ℝ e s w⟫ = 0 := by simpa using h4
  rw [real_inner_comm]; linarith

theorem poleHeight_smul {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e w : F) {c : ℝ}
    (hc : 0 < c) : poleHeight e (c • w) = c*poleHeight e w := by
  unfold poleHeight
  rw [norm_smul,inner_smul_right,Real.norm_eq_abs,abs_of_pos hc]; ring

/-- The set of directions on which the stereographic coordinate is smooth. -/
def poleSet (T : PL.𝔼 n → X.Fam N) (e : PL.𝔼 n → PL.𝔼 N) (O : Set (PL.𝔼 n)) (κ : ℝ) (τ σ : X.K.faces) :
    Set (PL.𝔼 n × PL.𝔼 n) :=
  (O ×ˢ univ) ∩ (fun q => poleHeight (e q.1) (T q.1 σ (X.perpLin τ σ q.2))-
    κ*‖T q.1 σ (X.perpLin τ σ q.2)‖) ⁻¹' Ioi 0

theorem poleSet_open (B : st.ConeBase τ T O) (he : ContDiffOn ℝ ∞ₛ e O) (κ : ℝ) (σ : X.K.faces) :
    IsOpen (poleSet T e O κ τ σ) := by
  have h1 : Continuous fun q : PL.𝔼 n × PL.𝔼 n => T q.1 σ (X.perpLin τ σ q.2) :=
    (((contDiff_pi.mp B.smooth σ).continuous.comp continuous_fst)).clm_apply
      ((X.perpLin τ σ).continuous.comp continuous_snd)
  have h2 : ContinuousOn (fun q : PL.𝔼 n × PL.𝔼 n => e q.1) (O ×ˢ univ) :=
    he.continuousOn.comp continuous_fst.continuousOn fun q hq => hq.1
  refine ContinuousOn.isOpen_inter_preimage ?_ (B.open_.prod isOpen_univ) isOpen_Ioi
  unfold poleHeight
  exact (h1.norm.continuousOn.add (ContinuousOn.inner (𝕜 := ℝ) h2 h1.continuousOn)).sub
    (h1.norm.continuousOn.const_mul κ)

set_option maxHeartbeats 1000000 in
/-- The angular map is an immersion of the link of `τ`. -/
theorem ConePole.ang_imm (B : st.ConeBase τ T O) (Q : st.ConePole τ T e O c κ) {C : Set (PL.𝔼 n)}
    (hCO : C ⊆ O) {cT : ℝ} (hcT : 0 < cT) (hlow : ∀ s ∈ C, s ∈ X.axPlane τ → PerpLow τ (T s) cT)
    (hI : ∀ s ∈ O, ∀ p, (∀ w ∈ X.axSub τ τ, ⟪p,fderiv ℝ (st.extMap τ) s w⟫ = 0) → ⟪p,e s⟫ = 0 →
      I (s,0) (ContinuousLinearMap.adjoint (I (s,0)).toContinuousLinearMap p) = p) (ha : 0 < a)
    {W : PL.𝔼 n × PL.𝔼 n → PL.𝔼 k} (hW : Differentiable ℝ W) (h : τ.val ⊆ σ.val)
    (hWe : ∀ s ∈ C, s ∈ X.axPlane τ → ∀ z, X.perpLin τ σ z ≠ 0 →
        κ/2*‖T s σ (X.perpLin τ σ z)‖ ≤ poleHeight (e s) (T s σ (X.perpLin τ σ z)) →
        W (s,dirOf (X.perpLin τ σ z)) =
          ContinuousLinearMap.adjoint (I (s,0)).toContinuousLinearMap
            (poleCoord (e s) (T s σ (X.perpLin τ σ z))))
    {s u w : PL.𝔼 n} (hs : s ∈ C) (hp : s ∈ X.axPlane τ) (hu1 : ‖u‖ = 1) (hup : X.perpLin τ σ u = u)
    (hwp : X.perpLin τ σ w = w) (huw : ⟪u,w⟫ = 0) (huO : (s,u) ∈ poleSet T e O (κ/2) τ σ)
    (hd : fderiv ℝ (fun x => a • W x) (s,u) (0,w) = 0) : w = 0 := by
  have hκ := Q.κ_pos
  have hsO := hCO hs
  have hd1 : DifferentiableAt ℝ (fun x => a • W x) (s,u) := (hW _).const_smul a
  have ne0 {z : PL.𝔼 n} (h : ‖z‖ = 1) : z ≠ 0 := by
    rintro rfl; rw [norm_zero] at h; exact zero_ne_one h
  have hu0 := ne0 hu1
  have dir1 {z : PL.𝔼 n} (h : ‖z‖ = 1) : dirOf z = z := by
    unfold dirOf; rw [h,inv_one,one_smul]
  have hcT0 {z : PL.𝔼 n} (h1 : X.perpLin τ σ z = z) (h2 : ‖z‖ = 1) : T s σ z ≠ 0 := by
    have h3 := hlow s hs hp σ h z
    rw [h1,h2,mul_one] at h3
    exact norm_pos_iff.mp (hcT.trans_le h3)
  have pole1 {z : PL.𝔼 n} (h1 : X.perpLin τ σ z = z) (h2 : (s,z) ∈ poleSet T e O (κ/2) τ σ) :
      κ/2*‖T s σ z‖ ≤ poleHeight (e s) (T s σ z) := by
    have h3 : 0 < poleHeight (e s) (T s σ (X.perpLin τ σ z))-κ/2*‖T s σ (X.perpLin τ σ z)‖ := h2.2
    rw [h1] at h3; linarith
  have fixp (z : PL.𝔼 n) :
      I (s,0) (ContinuousLinearMap.adjoint (I (s,0)).toContinuousLinearMap
        (poleCoord (e s) (T s σ z))) = poleCoord (e s) (T s σ z) := by
    apply hI s hsO
    · intro q hq
      unfold poleCoord
      rw [perpPart_apply,inner_smul_left,inner_sub_left,inner_smul_left,B.normal s hsO hp σ z q hq,
        Q.perp s hsO q hq]
      simp
    · rw [real_inner_comm]; exact inner_poleCoord (Q.unit s hsO) _
  have hcurve : ContinuousAt (fun q : ℝ => (s,‖u+q • w‖⁻¹ • (u+q • w))) 0 := by
    have h1 : ContinuousAt (fun q : ℝ => u+q • w) 0 := by fun_prop
    exact continuousAt_const.prodMk ((h1.norm.inv₀ (by simp [hu1])).smul h1)
  have hev : ∀ᶠ q in 𝓝[>] (0:ℝ), (s,‖u+q • w‖⁻¹ • (u+q • w)) ∈ poleSet T e O (κ/2) τ σ := by
    refine (hcurve.eventually_mem ?_).filter_mono nhdsWithin_le_nhds
    refine (poleSet_open B Q.smooth (κ/2) σ).mem_nhds ?_
    simpa [hu1] using huO
  refine dir_deriv_inj hu1 huw hd1.hasFDerivAt hd (C := 1/cT*((1+1/(κ/2))*(1/a)))
    (K := 2*‖T s σ‖) (h := fun z => poleHeight (e s) (T s σ z)) ?_
  filter_upwards [hev] with q hq
  have hne1 : u+q • w ≠ 0 := by
    intro h0
    have h1 : ⟪u,u+q • w⟫ = 1 := by
      rw [inner_add_right,inner_smul_right,huw,mul_zero,add_zero,real_inner_self_eq_norm_sq,hu1,
        one_pow]
    rw [h0,inner_zero_right] at h1; exact zero_ne_one h1
  set u' := ‖u+q • w‖⁻¹ • (u+q • w) with hu'
  have hu'1 : ‖u'‖ = 1 := by
    rw [hu',norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_pos_iff.mpr hne1).ne']
  have hu'p : X.perpLin τ σ u' = u' := by rw [hu',map_smul,map_add,map_smul,hup,hwp]
  clear_value u'
  have a1 := pole1 hup huO
  have a2 := pole1 hu'p hq
  have p1 := poleHeight_pos (half_pos hκ) (hcT0 hu'p hu'1) a2
  refine ⟨p1,?_,?_⟩
  · refine (poleHeight_le (Q.unit s hsO) _).trans ?_
    have := (T s σ).le_opNorm u'
    rw [hu'1,mul_one] at this
    linarith
  · have p2 := direction_lip (Q.unit s hsO) (half_pos hκ) _ _ (hcT0 hup hu1) (hcT0 hu'p hu'1) a1 a2
    have p3 := hlow s hs hp σ h ((poleHeight (e s) (T s σ u))⁻¹ • u-
      (poleHeight (e s) (T s σ u'))⁻¹ • u')
    rw [map_sub,map_smul,map_smul,hup,hu'p,map_sub,map_smul,map_smul] at p3
    have w1 := hWe s hs hp u (by rw [hup]; exact hu0) (by rw [hup]; exact a1)
    have w2 := hWe s hs hp u' (by rw [hu'p]; exact ne0 hu'1) (by rw [hu'p]; exact a2)
    rw [hup,dir1 hu1] at w1
    rw [hu'p,dir1 hu'1] at w2
    have p4 : ‖poleCoord (e s) (T s σ u)-poleCoord (e s) (T s σ u')‖ =
        1/a*‖a • W (s,u)-a • W (s,u')‖ := by
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg ha.le,← mul_assoc,one_div,
        inv_mul_cancel₀ ha.ne',one_mul,w1,w2,← (I (s,0)).norm_map,map_sub,fixp,fixp]
    have p5 : ‖(poleHeight (e s) (T s σ u))⁻¹ • u-(poleHeight (e s) (T s σ u'))⁻¹ • u'‖ ≤
        1/cT*((1+1/(κ/2))*‖poleCoord (e s) (T s σ u)-poleCoord (e s) (T s σ u')‖) := by
      rw [one_div,← div_eq_inv_mul,le_div_iff₀ hcT,mul_comm]
      exact p3.trans p2
    refine p5.trans (le_of_eq ?_)
    rw [p4]; ring

set_option maxHeartbeats 6000000 in
/-- The conical step: from orthogonal tube form to the conical form (34). -/
theorem ConeBase.exists_conical {st₀ : SkeletonState X N} (B : st.ConeBase τ T O) (hn : 0 < n)
    (hcodim : n < N) (R : st.AxisReady τ) (hτ : τ.val ∉ st.S)
    (hbdry : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ st.S) (hcof : ∃ σ : X.K.faces, τ.val ⊂ σ.val)
    (hsmall : ∀ s σ, ‖T s σ‖ ≤ 1/2) {ρt : ℝ} (hρt : 0 < ρt)
    (htube : ∀ σ : X.K.faces, τ.val ⊆ σ.val → ∀ y, X.foot τ σ y ∈ O → ‖X.perp τ σ y‖ ≤ ρt →
      st.extMap σ y = st.extMap τ (X.foot τ σ y)+T (X.foot τ σ y) σ (X.perp τ σ y))
    (hS : st.S = st₀.S) {tol₁ tol : ℝ} (hP : ‖st.P-st₀.P‖ ≤ tol₁) (htol : tol₁ < tol)
    (hemb : IsEmbedding st₀.P → IsEmbedding st.P) {ζ : ℝ}
    (hdef : ∀ y ∈ st.extAdm τ, ∀ v ∈ X.axSub τ τ,
      ‖v‖^2-‖fderiv ℝ (st.extMap τ) y v‖^2 ≤ ζ^2*‖v‖^2)
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1) (hlamζ : 1-ζ < lam) {amp : ℝ → ℝ}
    (hamp : ∀ g, 0 < g → 0 < amp g) (h4 : st.η₀ ≤ 1/4) {η : ℝ} (hη : st.η₀ < η) :
    ∃ prep : ConicalFaceState X st₀ τ.val τ.property ζ amp tol, prep.OpenForm ∧
      prep.state.maxActiveMarks = st.maxActiveMarks ∧ prep.state.η₀ = η := by
  classical
  have hrefl : τ.val ⊆ τ.val := Finset.Subset.refl _
  -- pole and frame
  obtain ⟨e,O₁,hO₁,hAO₁,hO₁O,he,he1,hed,c,hc,κ,hκ,hκ1,hpole⟩ := B.exists_pole hcodim R hτ hbdry hcof
  have B₁ := B.restrict hO₁ hAO₁ hO₁O
  have Q₁ : st.ConePole τ T e O₁ c κ :=
    ⟨he,he1,hed,hc,hκ,hκ1,fun s hs => (hpole s hs).1,fun s hs => (hpole s hs).2⟩
  obtain ⟨I,O₂,R₀,hR₀,hO₂,hAO₂,hO₂O,hIs,hIp,hIf⟩ := B₁.exists_coneFrame Q₁ hcodim hτ hbdry lam
  have B₂ := B₁.restrict hO₂ hAO₂ hO₂O
  have Q₂ := Q₁.restrict hO₂O
  have V := coneRot_of_frame (st := st) hR₀ hIs hIp hIf
  have hE := st.extAdm_compact τ hτ
  obtain ⟨kk,k1,k2,k3,k4,O₃,k5,k6,k7⟩ := smooth_cutoff hE hO₂ hAO₂
  let C := tsupport kk
  have hC : IsCompact C := k3
  have hO₃C : O₃ ⊆ C := fun s hs => subset_tsupport _ (by
    change kk s ≠ 0; rw [k7 s hs]; exact one_ne_zero)
  obtain ⟨W,M,hM0,hWs,hWb,hWe⟩ := B₂.exists_angular Q₂ R hτ hR₀ hIs hC k4
  obtain ⟨cT,hcT,hTlow⟩ := B₂.perp_low_compact R hτ hC k4
  -- the gap
  obtain ⟨c₂,hc₂0,hc₂1,hc₂⟩ := st.deriv_strict τ hτ
  let cA := √c₂
  have hcA0 : 0 ≤ cA := Real.sqrt_nonneg _
  have hcA2 : cA^2 = c₂ := Real.sq_sqrt hc₂0
  have hcA1 : cA < 1 := by
    by_contra h
    push_neg at h
    nlinarith
  have hAw (s) (hs : s ∈ O₂) (w) : ‖fderiv ℝ (st.extMap τ) s w‖ ≤ cA*‖w‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,hcA2]; exact hc₂ s (B₂.dom hs) w
  have hdec : ContinuousOn (fderiv ℝ e) C :=
    ((Q₂.smooth.continuousOn_fderiv_of_isOpen hO₂ (by simp))).mono k4
  obtain ⟨Me,hMe⟩ := hC.exists_bound_of_continuousOn hdec
  let Me' := max Me 0+1
  have hMe' : 0 < Me' := by have := le_max_right Me 0; simp only [Me']; linarith
  have hMeb (s) (hs : s ∈ C) : ‖fderiv ℝ e s‖ ≤ Me' :=
    (hMe s hs).trans ((le_max_left _ _).trans (by simp only [Me']; linarith))
  let gap := 1-max (((1+cA)/2)^2) (lam^2)
  have hgap : 0 < gap := by
    have h1 : ((1+cA)/2)^2 < 1 := by nlinarith
    have h2 : lam^2 < 1 := by nlinarith
    have := max_lt h1 h2
    simp only [gap]; linarith
  have hgap1 : ((1+cA)/2)^2 ≤ 1-gap := by simp only [gap]; linarith [le_max_left (((1+cA)/2)^2) (lam^2)]
  have hgap2 : lam^2 ≤ 1-gap := by simp only [gap]; linarith [le_max_right (((1+cA)/2)^2) (lam^2)]
  have ha := hamp gap hgap
  obtain ⟨τ',hτ',hτa,Ψ,F,hfin⟩ := B₂.exists_coneFam Q₂ R hτ V hC k4 hsmall hlam hlam1
    (a := amp gap/(M+1)) (by positivity)
  have hampM : lam*τ'*M ≤ amp gap := by
    have h1 : τ'*(M+1) ≤ amp gap := by rwa [← le_div_iff₀ (by positivity)]
    have h2 : lam*(τ'*M) ≤ τ'*M := mul_le_of_le_one_left (by positivity) hlam1.le
    nlinarith
  -- replacement of the state
  have hCD : ∀ s ∈ C, s ∈ X.axPlane τ → s ∈ st.extDom τ := fun s hs _ => B₂.dom (k4 hs)
  obtain ⟨r₀,hr₀,hr⟩ := R.tube_radius hτ hbdry hC hCD
  obtain ⟨χ,L,Ocut,hL⟩ := exists_orthCut k1 k2 k3 (Λ := fun _ => 0) (fun _ => le_rfl) hr₀
  have TP := F.tubePert Ocut R hτ hbdry hL k1 (subset_refl _) hCD
  obtain ⟨m,st',H⟩ := (TP.replace hτ hbdry hC hCD hr hn hcodim.le le_rfl le_rfl h4 hη (tol-tol₁)
    (sub_pos.mpr htol)).exists
  obtain ⟨ρm,hρm,hχ⟩ := Ocut.χ_zero m
  obtain ⟨δ,hδ,hoff⟩ := st.uniform_off_face_mark_gap τ
  have hτ'' : τ.val ∉ st'.S := by rw [H.same_S]; exact hτ
  have hmapτ : st'.extMap τ = st.extMap τ := by
    rw [H.map]; funext y
    change st.extMap τ y+coneMap τ kk χ Ψ m τ y = _
    rw [coneMap_off (fun h => h.ne rfl),add_zero]
  have hadmτ : st'.extAdm τ = st.extAdm τ := by
    rw [H.adm τ hτ,← H.map,hmapτ,st.extAdm_eq τ hτ]; rfl
  let Re := (1-cA)/(2*Me')
  have hRe : 0 < Re := div_pos (by linarith) (by positivity)
  let rad := min (min (min (R₀/2) r₀) (min ρm ρt)) (min (δ/8) Re)
  have hrad : 0 < rad := lt_min (lt_min (lt_min (half_pos hR₀) hr₀) (lt_min hρm hρt))
    (lt_min (by positivity) hRe)
  have r1 : rad ≤ R₀/2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have r2 : rad ≤ r₀ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have r3 : rad ≤ ρm := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have r4 : rad ≤ ρt := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have r5 : rad ≤ δ/8 := (min_le_right _ _).trans (min_le_left _ _)
  have r6 : rad ≤ Re := (min_le_right _ _).trans (min_le_right _ _)
  have hIoo (r : ℝ) (h : r ∈ Ioo (-rad) rad) : r ∈ Ioo (-R₀) R₀ :=
    ⟨by linarith [h.1],by linarith [h.2]⟩
  let base : Set (PL.𝔼 n) := (O₃ ∩ O₂) ∩ thickening (δ/8) (st.extAdm τ)
  have hbO₂ : base ⊆ O₂ := fun s hs => hs.1.2
  have hbC : base ⊆ C := fun s hs => hO₃C hs.1.1
  -- geometry of a foot over the base
  have hgeo (σ : X.K.faces) (h : τ.val ⊂ σ.val) (t x : PL.𝔼 X.m) (hf : X.IsFoot σ τ.val t x)
      (ht : X.chart τ t ∈ base) (hx : ‖X.chart σ x-X.chart σ t‖ < rad) :
      X.chart σ x ∈ st'.extDom σ ∧ st'.extMap σ (X.chart σ x) = st.extMap τ (X.chart τ t)+
        (T (X.chart τ t) σ (X.chart σ x-X.chart σ t)+
          coneVal (Ψ σ) (1,X.chart τ t,‖X.chart σ x-X.chart σ t‖) (X.chart σ x-X.chart σ t)) := by
    obtain ⟨d1,d2,-,-,-⟩ := isFoot_data h.subset hf
    constructor
    · rw [H.dom]
      refine (hr σ h.subset).1 ⟨?_,?_⟩
      · rw [d2]; exact hx.le.trans r2
      · rw [d1]; exact hbC ht
    · rw [H.map,newMap_inner h (by rw [d1]; exact k7 _ ht.1.1)
        (by rw [d2]; exact hχ _ (hx.le.trans r3)),
        htube σ h.subset _ (by rw [d1]; exact hO₁O (hO₂O (hbO₂ ht)))
          (by rw [d2]; exact hx.le.trans r4),d1,d2,add_assoc]
  have hgeoY (σ : X.K.faces) (h : τ.val ⊂ σ.val) (y : PL.𝔼 n) (ht : X.foot τ σ y ∈ base)
      (hy : ‖X.perp τ σ y‖ < rad) :
      y ∈ st'.extDom σ ∧ st'.extMap σ y = st.extMap τ (X.foot τ σ y)+
        (T (X.foot τ σ y) σ (X.perp τ σ y)+
          coneVal (Ψ σ) (1,X.foot τ σ y,‖X.perp τ σ y‖) (X.perp τ σ y)) := by
    constructor
    · rw [H.dom]
      exact (hr σ h.subset).1 ⟨hy.le.trans r2,hbC ht⟩
    · rw [H.map,newMap_inner h (k7 _ ht.1.1) (hχ _ (hy.le.trans r3)),
        htube σ h.subset _ (hO₁O (hO₂O (hbO₂ ht))) (hy.le.trans r4),add_assoc]
  have hang (σ : X.K.faces) (h : τ.val ⊂ σ.val) (t x : PL.𝔼 X.m) (hf : X.IsFoot σ τ.val t x) :
      ang T e I (lam*τ') τ (X.chart τ t) (x-t) =
        (lam*τ') • ContinuousLinearMap.adjoint (I (X.chart τ t,0)).toContinuousLinearMap
          (poleCoord (e (X.chart τ t)) (T (X.chart τ t) σ (X.chart σ x-X.chart σ t))) := by
    obtain ⟨-,-,d3,-,d5⟩ := isFoot_data h.subset hf
    rw [ang_eq B.coh h.subset _ d5]
    unfold angOn
    rw [d3]
  have hpl {t : PL.𝔼 X.m} (ht : t ∈ simplex τ.val) : X.chart τ t ∈ X.axPlane τ := chart_mem_plane ht
  have hne {σ : X.K.faces} (h : τ.val ⊂ σ.val) {t x : PL.𝔼 X.m} (hf : X.IsFoot σ τ.val t x)
      (hxt : x ≠ t) : X.chart σ x-X.chart σ t ≠ 0 := by
    intro h0
    apply hxt
    exact X.faithful σ hf.mem_face (simplex_mono h.subset hf.mem_axis) (sub_eq_zero.mp h0)
  have hweak (σ : X.K.faces) (h : τ.val ⊂ σ.val) (t x : PL.𝔼 X.m) (hf : X.IsFoot σ τ.val t x)
      (ht : X.chart τ t ∈ base) : κ/2*‖T (X.chart τ t) σ (X.chart σ x-X.chart σ t)‖ ≤
        poleHeight (e (X.chart τ t)) (T (X.chart τ t) σ (X.chart σ x-X.chart σ t)) := by
    obtain ⟨-,-,d3,-,d5⟩ := isFoot_data h.subset hf
    have h1 := Q₂.pole _ (hbO₂ ht) σ h.subset _ d5
    rw [d3] at h1
    have h2 := mul_nonneg hκ.le (norm_nonneg (T (X.chart τ t) σ (X.chart σ x-X.chart σ t)))
    linarith
  have hlt : 0 < lam*τ' := mul_pos hlam hτ'
  have hperp {σ : X.K.faces} (h : τ.val ⊂ σ.val) {t x : PL.𝔼 X.m} (hf : X.IsFoot σ τ.val t x) :
      X.perpLin τ σ (X.lin σ (x-t)) = X.chart σ x-X.chart σ t := (isFoot_data h.subset hf).2.2.1
  have hW1 (σ : X.K.faces) (hσ : τ.val ⊂ σ.val) (t x : PL.𝔼 X.m) (hf : X.IsFoot σ τ.val t x)
      (hxt : x ≠ t) (ht : X.chart τ t ∈ base) :
      (lam*τ') • W σ (X.chart τ t,X.transverseUnit σ t x) =
        ang T e I (lam*τ') τ (X.chart τ t) (x-t) ∧
      ‖(lam*τ') • W σ (X.chart τ t,X.transverseUnit σ t x)‖ ≤ amp gap ∧
      ‖fderiv ℝ (fun x => (lam*τ') • W σ x) (X.chart τ t,X.transverseUnit σ t x)‖ ≤ amp gap := by
    have hz : X.transverseUnit σ t x = dirOf (X.perpLin τ σ (X.lin σ (x-t))) := by
      rw [hperp hσ hf]; rfl
    have h1 := hWe _ (hbC ht) (hpl hf.mem_axis) σ hσ.subset (X.lin σ (x-t))
      (by rw [hperp hσ hf]; exact hne hσ hf hxt) (by rw [hperp hσ hf]; exact hweak σ hσ t x hf ht)
    refine ⟨?_,?_,?_⟩
    · rw [hang σ hσ t x hf,hz,h1,hperp hσ hf]
    · rw [norm_smul,Real.norm_of_nonneg hlt.le]
      exact (mul_le_mul_of_nonneg_left (hWb σ _).1 hlt.le).trans hampM
    · have h2 : fderiv ℝ (fun x => (lam*τ') • W σ x) (X.chart τ t,X.transverseUnit σ t x) =
          (lam*τ') • fderiv ℝ (W σ) (X.chart τ t,X.transverseUnit σ t x) :=
        fderiv_fun_const_smul ((hWs σ).differentiable (by simp) _) _
      rw [h2,norm_smul,Real.norm_of_nonneg hlt.le]
      exact (mul_le_mul_of_nonneg_left (hWb σ _).2 hlt.le).trans hampM
  -- unit directions of points of the cofaces
  have hunit (σ : X.K.faces) (hσ : τ.val ⊂ σ.val) (t x : PL.𝔼 X.m) (hf : X.IsFoot σ τ.val t x)
      (hxt : x ≠ t) (ht : X.chart τ t ∈ base) : ‖X.transverseUnit σ t x‖ = 1 ∧
        X.perpLin τ σ (X.transverseUnit σ t x) = X.transverseUnit σ t x ∧
        (X.chart τ t,X.transverseUnit σ t x) ∈ poleSet T e O₂ (κ/2) τ σ := by
    have h0 := hne hσ hf hxt
    have h1 : 0 < ‖X.chart σ x-X.chart σ t‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr h0)
    have h2 : X.perpLin τ σ (X.chart σ x-X.chart σ t) = X.chart σ x-X.chart σ t := by
      rw [← hperp hσ hf,perpLin_perpLin]
    have h3 : X.perpLin τ σ (X.transverseUnit σ t x) = X.transverseUnit σ t x := by
      unfold Polyhedron.transverseUnit; rw [map_smul,h2]
    refine ⟨dirOf_norm h0,h3,⟨hbO₂ ht,mem_univ _⟩,?_⟩
    obtain ⟨-,-,d3,d4,d5⟩ := isFoot_data hσ.subset hf
    obtain ⟨q1,q2⟩ := Q₂.height_pos (hbO₂ ht) hσ.subset d5 d4 (sub_ne_zero.mpr hxt)
    have q3 := Q₂.pole _ (hbO₂ ht) σ hσ.subset _ d5
    rw [d3] at q1 q2 q3
    change 0 < poleHeight (e (X.chart τ t)) (T (X.chart τ t) σ
      (X.perpLin τ σ (X.transverseUnit σ t x)))-κ/2*‖T (X.chart τ t) σ
        (X.perpLin τ σ (X.transverseUnit σ t x))‖
    rw [h3]
    unfold Polyhedron.transverseUnit
    rw [map_smul,poleHeight_smul _ _ h1,norm_smul,Real.norm_of_nonneg h1.le]
    have q4 : 0 < κ/2*‖T (X.chart τ t) σ (X.chart σ x-X.chart σ t)‖ :=
      mul_pos (half_pos hκ) (norm_pos_iff.mpr q1)
    have q5 : 0 < poleHeight (e (X.chart τ t)) (T (X.chart τ t) σ (X.chart σ x-X.chart σ t))-
        κ/2*‖T (X.chart τ t) σ (X.chart σ x-X.chart σ t)‖ := by linarith
    have q6 := mul_pos h1 q5
    linarith
  refine ⟨{
    state := st'
    same_S := H.same_S.trans hS
    close := by
      have h1 : st'.P-st₀.P = (st'.P-st.P)+(st.P-st₀.P) := by abel
      rw [h1]
      exact (norm_add_le _ _).trans_lt (by linarith [H.close])
    preserve_emb := fun h => H.emb (hemb h)
    defect_bound := fun x hx v hv => by
      have h1 : v ∈ X.axSub τ τ := by rw [← X.axisDir_eq]; exact hv
      have h2 : x ∈ st.extAdm τ := by rw [← hadmτ]; exact hx
      have h3 := hdef x h2 v h1
      rw [← hmapτ] at h3
      exact h3
    radius := rad
    radius_pos := hrad
    lam := lam
    lam_pos := hlam
    lam_lt_one := hlam1
    lam_near_one := hlamζ
    base := base
    base_open := (k5.inter hO₂).inter isOpen_thickening
    adm_sub_base := by
      change st'.extAdm τ ⊆ base
      rw [hadmτ]
      exact fun s hs => ⟨⟨k6 hs,hAO₂ hs⟩,self_subset_thickening (by positivity) _ hs⟩
    base_sub_dom := by
      change base ⊆ st'.extDom τ
      rw [H.dom]
      exact fun s hs => B₂.dom (hbO₂ hs)
    axis_smooth := by
      change ContDiffOn ℝ ∞ₛ (st'.extMap τ) base
      rw [hmapτ]; exact B₂.axis.mono hbO₂
    normal := e
    normal_smooth := Q₂.smooth.mono hbO₂
    normal_unit := fun s hs => Q₂.unit s (hbO₂ hs)
    normal_perp := fun s hs w hw => by
      change ⟪e s,fderiv ℝ (st'.extMap τ) s w⟫ = 0
      rw [hmapτ]
      exact Q₂.perp s (hbO₂ hs) w (by rw [← X.axisDir_eq]; exact hw)
    frame := fun s r => I (s,r)
    frame_smooth := hIs.mono (prod_mono hbO₂ fun r hr => hIoo r hr)
    frame_perp_normal := fun s hs r hr h => (hIp s (hbO₂ hs) r (hIoo r hr) h).1
    frame_perp_axis := fun s hs r hr h w hw => by
      change ⟪I (s,r) h,fderiv ℝ (st'.extMap τ) s w+(lam*r) • fderiv ℝ e s w⟫ = 0
      rw [hmapτ]
      exact (hIp s (hbO₂ hs) r (hIoo r hr) h).2 w (by rw [← X.axisDir_eq]; exact hw)
    gap := gap
    gap_pos := hgap
    strip_short := ?_
    angle := fun s u => ang T e I (lam*τ') τ s u
    angle_ray := fun s u c hc => ang_smul B.coh s u hc
    angle_smooth := ?_
    angle_injective := ?_
    angle_fan := ?_
    conical := ?_
    off_axis_inactive := ?_ },?_,H.same_max,H.eta⟩
  · -- strip
    intro s hs r hr w hw ρ
    change ‖fderiv ℝ (st'.extMap τ) s w+(lam*r) • fderiv ℝ e s w+(lam*ρ) • e s‖^2 ≤ _
    rw [hmapτ]
    have hw' : w ∈ X.axSub τ τ := by rw [← X.axisDir_eq]; exact hw
    have p1 := Q₂.perp s (hbO₂ hs) w hw'
    have p2 := inner_unit_deriv hO₂ Q₂.smooth Q₂.unit (hbO₂ hs) w
    have p3 : ⟪(lam*ρ) • e s,fderiv ℝ (st.extMap τ) s w+(lam*r) • fderiv ℝ e s w⟫ = 0 := by
      rw [inner_smul_left,inner_add_right,inner_smul_right,p1,real_inner_comm,p2]; simp
    rw [norm_sq_orth p3,norm_smul,Q₂.unit s (hbO₂ hs),mul_one,Real.norm_eq_abs,sq_abs]
    have p4 : ‖fderiv ℝ (st.extMap τ) s w+(lam*r) • fderiv ℝ e s w‖ ≤ (1+cA)/2*‖w‖ := by
      refine (norm_add_le _ _).trans ?_
      have q1 := hAw s (hbO₂ hs) w
      have q2 : ‖(lam*r) • fderiv ℝ e s w‖ ≤ (1-cA)/2*‖w‖ := by
        rw [norm_smul,Real.norm_eq_abs]
        have q3 : |lam*r| ≤ Re := by
          rw [abs_mul,abs_of_pos hlam]
          have q4 : |r| ≤ rad := (abs_lt.mpr hr).le
          exact ((mul_le_of_le_one_left (abs_nonneg _) hlam1.le).trans q4).trans r6
        have q5 : ‖fderiv ℝ e s w‖ ≤ Me'*‖w‖ := ((fderiv ℝ e s).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right (hMeb s (hbC hs)) (norm_nonneg _))
        calc _ ≤ Re*(Me'*‖w‖) := mul_le_mul q3 q5 (norm_nonneg _) hRe.le
          _ = _ := by simp only [Re]; field_simp
      linarith
    have p5 := pow_le_pow_left₀ (norm_nonneg _) p4 2
    rw [mul_pow] at p5
    have p6 := mul_le_mul_of_nonneg_right hgap1 (sq_nonneg ‖w‖)
    have p7 := mul_le_mul_of_nonneg_right hgap2 (sq_nonneg ρ)
    rw [mul_pow]
    linarith
  · -- bounds of the angular map
    intro σ hσ
    exact ⟨univ,fun x => (lam*τ') • W σ x,isOpen_univ,
      ((hWs σ).const_smul (lam*τ')).contDiffOn,fun t x hf hxt ht =>
        ⟨mem_univ _,hW1 σ hσ t x hf hxt ht⟩⟩
  · -- injectivity
    intro σ θ hσ hθ t x y hx hy hxt hyt ht hxy
    obtain ⟨-,-,d3,d4,d5⟩ := isFoot_data hσ.subset hx
    obtain ⟨-,-,g3,g4,g5⟩ := isFoot_data hθ.subset hy
    have hs := hbO₂ ht
    have h1 := Q₂.ang_lower B.coh B₂.normal hIf hlt hs (hpl hx.mem_axis) hσ.subset hθ.subset d5 g5
      d4 g4 (sub_ne_zero.mpr hxt) (sub_ne_zero.mpr hyt)
    have hxy' : ang T e I (lam*τ') τ (X.chart τ t) (x-t) =
      ang T e I (lam*τ') τ (X.chart τ t) (y-t) := hxy
    rw [hxy',sub_self,norm_zero,mul_zero] at h1
    have h2 := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _)))
    have H1 := (Q₂.height_pos hs hσ.subset d5 d4 (sub_ne_zero.mpr hxt)).2
    have H2 := (Q₂.height_pos hs hθ.subset g5 g4 (sub_ne_zero.mpr hyt)).2
    refine ⟨_,mul_pos H2 (inv_pos.mpr H1),?_⟩
    rw [← smul_smul,h2,smul_smul,mul_inv_cancel₀ H2.ne',one_smul]
  · -- fan
    intro σ θ hσ hθ t x u w hxt ht hu hw d hdu hdw
    obtain ⟨ε₁,hε₁,f1⟩ := hu
    obtain ⟨ε₂,hε₂,f2⟩ := hw
    have hs := hbO₂ ht
    have x1 : X.IsFoot σ τ.val t x := by simpa using f1 0 ⟨le_rfl,hε₁.le⟩
    have x2 : X.IsFoot θ τ.val t x := by simpa using f2 0 ⟨le_rfl,hε₂.le⟩
    set s := X.chart τ t
    set p := x-t with hp
    have p0 : p ≠ 0 := sub_ne_zero.mpr hxt
    have ex (z : PL.𝔼 X.m) (ε : ℝ) : x+ε • z-t = p+ε • z := by rw [hp]; abel
    obtain ⟨-,-,-,d4,d5⟩ := isFoot_data hσ.subset x1
    obtain ⟨-,-,-,g4,g5⟩ := isFoot_data hθ.subset x2
    have H1 := Q₂.height_pos hs hσ.subset d5 d4 p0
    have H2 := Q₂.height_pos hs hθ.subset g5 g4 p0
    let ℓ (σ : X.K.faces) : PL.𝔼 X.m →L[ℝ] PL.𝔼 N :=
      (T s σ).comp ((X.perpLin τ σ).comp (X.lin σ))
    obtain ⟨ra,hra⟩ := ray_deriv_gen (ℓ σ) (e s) p u H1.1 H1.2.ne'
    obtain ⟨rb,hrb⟩ := ray_deriv_gen (ℓ θ) (e s) p w H2.1 H2.2.ne'
    have hh : ℓ θ p = ℓ σ p := (coh_sec hσ.subset hθ.subset d5 g5 (B.coh s)).symm
    have hne0 (z : PL.𝔼 X.m) : ∀ᶠ t in 𝓝[>] (0:ℝ), p+t • z ≠ 0 := by
      have hc : Continuous fun t : ℝ => p+t • z := by fun_prop
      have h3 : {t : ℝ | p+t • z ≠ 0} ∈ 𝓝 (0:ℝ) :=
        (isOpen_ne_fun hc continuous_const).mem_nhds (by simpa using p0)
      exact mem_nhdsWithin_of_mem_nhds h3
    simp only [ex] at hdu hdw
    have h4 := deriv_zero_of_le (M := 1/c*((1+1/κ)*(1/(lam*τ'))))
      ((hra.sub hrb).hasDerivWithinAt (s := Ici 0)) (by simpa using hdu.sub hdw)
      (by simp [hh]) (by simp) (by
        filter_upwards [hne0 u,hne0 w,Ioo_mem_nhdsGT hε₁,Ioo_mem_nhdsGT hε₂] with q a1 a2 a3 a4
        have k1 := f1 q ⟨a3.1.le,a3.2.le⟩
        have k2 := f2 q ⟨a4.1.le,a4.2.le⟩
        obtain ⟨-,-,-,m4,m5⟩ := isFoot_data hσ.subset k1
        obtain ⟨-,-,-,n4,n5⟩ := isFoot_data hθ.subset k2
        rw [ex] at m4 m5 n4 n5
        exact Q₂.ang_lower B.coh B₂.normal hIf hlt hs (hpl x1.mem_axis) hσ.subset hθ.subset m5 n5
          m4 n4 a1 a2)
    rw [hh] at h4
    set Hp := poleHeight (e s) (ℓ σ p) with hHp
    have hH : 0 < Hp := H1.2
    refine ⟨Hp*(ra-rb),?_⟩
    have h5 : Hp⁻¹ • (w-u) = (ra-rb) • p := by
      rw [smul_sub,sub_smul]
      have h6 : Hp⁻¹ • u+ra • p = Hp⁻¹ • w+rb • p := sub_eq_zero.mp h4
      have h7 : Hp⁻¹ • w = Hp⁻¹ • u+ra • p-rb • p := by rw [h6]; abel
      rw [h7]; abel
    rw [← smul_smul,← h5,smul_smul,mul_inv_cancel₀ hH.ne',one_smul]
  · -- formula (34)
    intro σ hσ t x hf ht hx
    obtain ⟨g1,g2⟩ := hgeo σ hσ t x hf ht hx
    refine ⟨g1,?_⟩
    change st'.extMap σ (X.chart σ x) = st'.extMap τ (X.chart τ t)+
      (lam*‖X.chart σ x-X.chart σ t‖) • e (X.chart τ t)+‖X.chart σ x-X.chart σ t‖ •
        I (X.chart τ t,‖X.chart σ x-X.chart σ t‖) (ang T e I (lam*τ') τ (X.chart τ t) (x-t))
    rw [g2,hmapτ,hang σ hσ t x hf]
    by_cases hxt : x = t
    · rw [hxt,sub_self,map_zero,coneVal_zero,norm_zero]; simp
    · have h1 := hfin _ (hbC ht) (hpl hf.mem_axis) σ hσ.subset (X.lin σ (x-t))
        (by rw [hperp hσ hf]; exact hne hσ hf hxt) (by rw [hperp hσ hf]; exact hx.le.trans r1)
        (by rw [hperp hσ hf]; exact hweak σ hσ t x hf ht)
      rw [hperp hσ hf] at h1
      rw [h1]
      change _+(lam*_) • (e (X.chart τ t)+τ' • I (X.chart τ t,_)
        (ContinuousLinearMap.adjoint (I (X.chart τ t,0)).toContinuousLinearMap _)) = _
      rw [map_smul]
      module
  · -- marks outside `τ`
    intro σ hσ t x hf ht hx i hi hiτ
    obtain ⟨g1,-⟩ := hgeo σ hσ t x hf ht hx
    obtain ⟨j,hjp,hjq⟩ := (H.marks _ _).mp ⟨i,rfl,rfl⟩
    have hσS := st.coface_not_mem hτ hσ.subset
    have hσS' : σ.val ∉ st'.S := by rw [H.same_S]; exact hσS
    obtain ⟨s₀,hs₀,hss⟩ := mem_thickening_iff.mp ht.2
    have hp₀ := st.adm_plane hτ hs₀
    have hx₀ := (R s₀ (st.extAdm_sub τ hτ hs₀) hp₀).1
    have hd₀ := (R s₀ (st.extAdm_sub τ hτ hs₀) hp₀).2.2 σ hσ.subset
    set x₀ := X.axPt τ s₀
    have hc₀ : X.chart τ x₀ = s₀ := chart_axPt hp₀
    have h1 : dist (X.chart σ x) (X.chart σ x₀) < δ/4 := by
      have e1 : X.chart σ x-X.chart σ x₀ = (X.chart σ x-X.chart σ t)+(X.chart σ t-X.chart σ x₀) := by
        abel
      rw [dist_eq_norm,e1]
      refine (norm_add_le _ _).trans_lt ?_
      rw [chart_dist_axis hσ.subset hf.mem_axis hx₀,hc₀,← dist_eq_norm (X.chart τ t)]
      linarith
    have h2 : st'.extMap σ (X.chart σ x₀) = st.extMap σ (X.chart σ x₀) := by
      rw [H.map]
      change st.extMap σ _+coneMap τ kk χ Ψ m σ _ = _
      rw [coneMap_coface hσ]
      unfold conePre
      rw [perp_axis hx₀,coneVal_zero,add_zero]
    obtain ⟨c',hc'0,hc'1,hsh⟩ := st'.extMap_strict_short σ hσS'
    have h3 : dist (st'.extMap σ (X.chart σ x)) (st.extMap σ (X.chart σ x₀)) < δ/4 := by
      rw [← h2]
      refine (hsh _ g1 _ (by rw [H.dom]; exact hd₀)).trans_lt ?_
      exact (mul_le_of_le_one_left dist_nonneg hc'1.le).trans_lt h1
    have h4 := hoff σ hσS hσ.subset j (by rw [hjp]; exact hi) (by rw [hjp]; exact hiτ) x₀ hx₀
      (by rw [hc₀]; exact hs₀) (X.chart σ x) (st'.extMap σ (X.chart σ x)) (by linarith)
    rw [hjp,hjq,dist_eq_norm,dist_eq_norm] at h4
    exact contactDefect_neg_iff.mpr h4
  · -- the open form
    intro σ hσ
    refine ⟨poleSet T e O₂ (κ/2) τ σ,fun x => (lam*τ') • W σ x,poleSet_open B₂ Q₂.smooth _ σ,
      ((hWs σ).const_smul (lam*τ')).contDiffOn,?_,?_,?_,?_,?_,?_⟩
    · intro t x hf hxt ht
      exact (hunit σ hσ t x hf hxt ht).2.2
    · intro t x hf hxt ht
      exact (hW1 σ hσ t x hf hxt ht).1
    · intro t x hf hxt ht
      exact (hW1 σ hσ t x hf hxt ht).2.1
    · intro t x hf hxt ht
      exact (hW1 σ hσ t x hf hxt ht).2.2
    · intro t x hf hxt ht w hw huw hd
      obtain ⟨g1,g2,g3⟩ := hunit σ hσ t x hf hxt ht
      have hwp : X.perpLin τ σ w = w := by
        have h1 : ⟪X.axProj τ σ w,X.axProj τ σ w⟫ = 0 := by
          have h2 := hw (X.axProj τ σ w) (by rw [X.axisDir_eq]; exact axProj_mem w)
          have h3 := inner_perpLin (τ := τ) (σ := σ) w (axProj_mem w)
          rw [perpLin_apply,inner_sub_left,h2] at h3
          linarith
        rw [perpLin_apply,inner_self_eq_zero.mp h1,sub_zero]
      exact ConePole.ang_imm B₂ Q₂ k4 hcT hTlow hIf hlt ((hWs σ).differentiable (by simp))
        hσ.subset (fun s hs hp z => hWe s hs hp σ hσ.subset z) (hbC ht) (hpl hf.mem_axis) g1 g2 hwp
        huw g3 hd
    · intro y ht hy0 hyr hO
      obtain ⟨g1,g2⟩ := hgeoY σ hσ y ht hyr
      refine ⟨g1,?_⟩
      change st'.extMap σ y = st'.extMap τ (X.foot τ σ y)+
        (lam*‖X.perp τ σ y‖) • e (X.foot τ σ y)+‖X.perp τ σ y‖ •
          I (X.foot τ σ y,‖X.perp τ σ y‖) ((lam*τ') • W σ (X.foot τ σ y,dirOf (X.perp τ σ y)))
      have hs := hbC ht
      have hp := foot_mem_plane hσ.subset y
      have hpp : X.perpLin τ σ (X.perp τ σ y) = X.perp τ σ y := perpLin_perpLin _
      have hn1 : 0 < ‖X.perp τ σ y‖ := norm_pos_iff.mpr hy0
      have hκ2 : κ/2*‖T (X.foot τ σ y) σ (X.perp τ σ y)‖ ≤
          poleHeight (e (X.foot τ σ y)) (T (X.foot τ σ y) σ (X.perp τ σ y)) := by
        have h1 : 0 < poleHeight (e (X.foot τ σ y)) (T (X.foot τ σ y) σ
            (X.perpLin τ σ (‖X.perp τ σ y‖⁻¹ • X.perp τ σ y)))-κ/2*‖T (X.foot τ σ y) σ
              (X.perpLin τ σ (‖X.perp τ σ y‖⁻¹ • X.perp τ σ y))‖ := hO.2
        rw [map_smul,hpp,map_smul,poleHeight_smul _ _ (inv_pos.mpr hn1),norm_smul,
          Real.norm_of_nonneg (inv_pos.mpr hn1).le] at h1
        have h2 : 0 < ‖X.perp τ σ y‖⁻¹*(poleHeight (e (X.foot τ σ y))
            (T (X.foot τ σ y) σ (X.perp τ σ y))-κ/2*‖T (X.foot τ σ y) σ (X.perp τ σ y)‖) := by
          linarith
        have h3 := (mul_pos_iff_of_pos_left (inv_pos.mpr hn1)).mp h2
        linarith
      have h1 := hfin _ hs hp σ hσ.subset (X.perp τ σ y) (by rw [hpp]; exact hy0)
        (by rw [hpp]; exact hyr.le.trans r1) (by rw [hpp]; exact hκ2)
      have h2 := hWe _ hs hp σ hσ.subset (X.perp τ σ y) (by rw [hpp]; exact hy0)
        (by rw [hpp]; exact hκ2)
      rw [hpp] at h1 h2
      rw [g2,hmapτ,h1,h2]
      change _+(lam*_) • (e (X.foot τ σ y)+τ' • I (X.foot τ σ y,_)
        (ContinuousLinearMap.adjoint (I (X.foot τ σ y,0)).toContinuousLinearMap _)) = _
      rw [map_smul]
      module

end SkeletonState
end PL
