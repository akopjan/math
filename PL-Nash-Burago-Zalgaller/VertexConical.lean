module

public import VertexCommit
public import ConicalOpen

@[expose] public section

/-! Lemma A (§7) for a vertex with cofaces: after the modification the exterior
maps are exact cones `A + λ r (e + τ k)` near the vertex, which is the conical
form (34) with `v = λ τ k`. -/

noncomputable section
open Set Metric Topology Geometry Filter
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL

variable {n N : ℕ} {X : Polyhedron n}

/-- Orthonormal frame of the complement to a unit vector. -/
theorem exists_unit_frame {N m : ℕ} (e : PL.𝔼 N) (he : ‖e‖ = 1) (hm : N = m+1) :
    ∃ (B : PL.𝔼 m →ₗᵢ[ℝ] PL.𝔼 N) (P : PL.𝔼 N →L[ℝ] PL.𝔼 m), (∀ h, ⟪B h,e⟫ = 0) ∧
      (∀ w, ⟪e,w⟫ = 0 → B (P w) = w) ∧ ∀ w, ‖P w‖ ≤ ‖w‖ := by
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  haveI : Fact (Module.finrank ℝ (PL.𝔼 N) = m+1) := ⟨by simpa using hm⟩
  let W : Submodule ℝ (PL.𝔼 N) := (ℝ ∙ e)ᗮ
  have hW : Module.finrank ℝ W = m := Submodule.finrank_orthogonal_span_singleton he0
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  let B : PL.𝔼 m →ₗᵢ[ℝ] PL.𝔼 N := W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  let P := ContinuousLinearMap.adjoint B.toContinuousLinearMap
  have hPB (h : PL.𝔼 m) : P (B h) = h := by
    refine ext_inner_left ℝ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact B.inner_map_map x h
  refine ⟨B,P,fun h => ?_,fun w hw => ?_,fun w => ?_⟩
  · have h1 : B h ∈ W := (b.repr.symm h).property
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp h1
  · have h1 : w ∈ W := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hw
    have h2 : B (b.repr ⟨w,h1⟩) = w := by
      change ((b.repr.symm (b.repr ⟨w,h1⟩) : W) : PL.𝔼 N) = w
      rw [LinearIsometryEquiv.symm_apply_apply]
    rw [← h2,hPB]
  · have h1 := P.le_opNorm w
    have h2 : ‖P‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]
      exact B.norm_toContinuousLinearMap_le
    exact h1.trans (mul_le_of_le_one_left (norm_nonneg _) h2)

theorem deriv_zero_of_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → E} {f : ℝ → F} {g' : E} {M : ℝ}
    (hg : HasDerivWithinAt g g' (Ici 0) 0) (hf : HasDerivWithinAt f 0 (Ici 0) 0)
    (hg0 : g 0 = 0) (hf0 : f 0 = 0) (h : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖g t‖ ≤ M*‖f t‖) : g' = 0 := by
  have h1 := ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hg.Ioi_of_Ici).norm
  have h2 := (((hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hf.Ioi_of_Ici).norm).const_mul M
  rw [norm_zero,mul_zero] at h2
  have h3 : ‖g'‖ ≤ 0 := by
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [h,self_mem_nhdsWithin] with t ht ht0
    have ht0' : (0:ℝ) < t := ht0
    rw [slope_def_module,slope_def_module,hg0,hf0,sub_zero,sub_zero,sub_zero,norm_smul,norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht0')]
    have := mul_le_mul_of_nonneg_left ht (inv_pos.mpr ht0').le
    calc t⁻¹*‖g t‖ ≤ t⁻¹*(M*‖f t‖) := this
      _ = M*(t⁻¹*‖f t‖) := by ring
  exact norm_eq_zero.mp (le_antisymm h3 (norm_nonneg _))

theorem poleCoord_smul {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e w : F) (c : ℝ)
    (hc : 0 < c) : poleCoord e (c • w) = poleCoord e w := by
  have h : poleHeight e (c • w) = c*poleHeight e w := by
    unfold poleHeight
    rw [norm_smul,inner_smul_right,Real.norm_eq_abs,abs_of_pos hc]; ring
  unfold poleCoord
  rw [h,map_smul,smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ hc.ne',mul_one]

theorem axisDir_vertex {v : PL.𝔼 X.m} (σ : X.K.faces) {w : PL.𝔼 n}
    (hw : w ∈ X.axisDir σ {v}) : w = 0 := by
  unfold Polyhedron.axisDir at hw
  rw [Finset.coe_singleton,image_singleton,direction_affineSpan,vectorSpan_singleton] at hw
  exact (Submodule.mem_bot ℝ).mp hw

namespace VertexMove
variable {st : SkeletonState X N} {v : PL.𝔼 X.m} {lam a tol : ℝ} (D : VertexMove st v lam a tol)

/-- Height of a tangent direction. -/
def height (i : X.Star v) (u : PL.𝔼 X.m) : ℝ := poleHeight D.e (D.V.h i (D.V.ℓ i u))

/-- Stereographic coordinate of a tangent direction. -/
def dir (i : X.Star v) (u : PL.𝔼 X.m) : PL.𝔼 N := poleCoord D.e (D.V.h i (D.V.ℓ i u))

theorem zero_sector (i : X.Star v) : (0:PL.𝔼 X.m) ∈ D.V.T i := by
  simpa using D.sector i (vertex_mem_simplex i.property)

theorem chart_ne (i : X.Star v) {u : PL.𝔼 X.m} (hu : u ∈ D.V.T i) (h0 : u ≠ 0) :
    D.V.ℓ i u ≠ 0 := by
  intro h
  have := D.V.norm_le_chart i u hu (D.zero_sector i)
  rw [h,norm_zero,mul_zero] at this
  exact h0 (norm_eq_zero.mp (le_antisymm this (norm_nonneg _)))

theorem height_pos (i : X.Star v) {u : PL.𝔼 X.m} (hu : u ∈ D.V.T i) (h0 : u ≠ 0) :
    0 < D.height i u :=
  poleHeight_pos D.κ_pos (D.V.h_ne i (D.chart_ne i hu h0)) (D.pole i _)

theorem dir_perp (i : X.Star v) (u : PL.𝔼 X.m) : ⟪D.e,D.dir i u⟫ = 0 := inner_poleCoord D.unit _

/-- Normalized directions in the common realization are controlled by the
stereographic coordinate. -/
theorem ray_lip (i j : X.Star v) {u w : PL.𝔼 X.m} (hu : u ∈ D.V.T i) (hw : w ∈ D.V.T j)
    (hu0 : u ≠ 0) (hw0 : w ≠ 0) :
    ‖(D.height i u)⁻¹ • u-(D.height j w)⁻¹ • w‖ ≤
      D.V.K*(1+1/D.κ)*‖D.dir i u-D.dir j w‖ := by
  have h1 := D.V.cross i j _ (D.V.cone i u hu _ (inv_pos.mpr (D.height_pos i hu hu0)))
    _ (D.V.cone j w hw _ (inv_pos.mpr (D.height_pos j hw hw0)))
  rw [map_smul,map_smul,map_smul,map_smul] at h1
  have h2 := direction_lip D.unit D.κ_pos _ _ (D.V.h_ne i (D.chart_ne i hu hu0))
    (D.V.h_ne j (D.chart_ne j hw hw0)) (D.pole i _) (D.pole j _)
  refine h1.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 D.V.K_pos.le

theorem ray_deriv (i : X.Star v) (p u : PL.𝔼 X.m) (hp : p ∈ D.V.T i) (h0 : p ≠ 0) :
    ∃ r : ℝ, HasDerivAt (fun ε : ℝ => (D.height i (p+ε • u))⁻¹ • (p+ε • u))
      ((D.height i p)⁻¹ • u+r • p) 0 := by
  have hline : HasDerivAt (fun t : ℝ => p+t • u) u 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add p
  have h1 : DifferentiableAt ℝ (fun z => poleHeight D.e (D.V.h i z)) (D.V.ℓ i p) :=
    (D.V.poleHeight_contDiffAt D.e i (D.chart_ne i hp h0)).differentiableAt (by simp)
  have h2 : HasDerivAt (fun t : ℝ => D.V.ℓ i (p+t • u)) (D.V.ℓ i u) 0 :=
    (D.V.ℓ i).hasFDerivAt.comp_hasDerivAt 0 hline
  have h3 : HasDerivAt (fun t : ℝ => D.height i (p+t • u)) _ 0 :=
    h1.hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp)
  have hne : D.height i (p+(0:ℝ) • u) ≠ 0 := by
    rw [zero_smul,add_zero]; exact (D.height_pos i hp h0).ne'
  have h4 := (h3.fun_inv hne).fun_smul hline
  simp only [zero_smul,add_zero] at h4
  exact ⟨_,h4⟩

section Angle
variable {m : ℕ} (P : PL.𝔼 N →L[ℝ] PL.𝔼 m)

/-- The angular map in the chart of a coface. -/
def angleVec (i : X.Star v) (z : PL.𝔼 n) : PL.𝔼 m := (lam*D.τ) • P (poleCoord D.e (D.V.h i z))

open scoped Classical in
/-- The angular map in the common realization. -/
def angle (u : PL.𝔼 X.m) : PL.𝔼 m :=
  if h : ∃ i : X.Star v, u ∈ D.V.T i then D.angleVec P h.choose (D.V.ℓ h.choose u) else 0

theorem angle_eq (i : X.Star v) {u : PL.𝔼 X.m} (hu : u ∈ D.V.T i) :
    D.angle P u = D.angleVec P i (D.V.ℓ i u) := by
  have h : ∃ i : X.Star v, u ∈ D.V.T i := ⟨i,hu⟩
  unfold angle angleVec
  rw [dif_pos h,D.V.map_agree _ i u h.choose_spec hu]

theorem lamτ_pos : 0 < lam*D.τ := mul_pos D.lam_pos D.τ_pos

theorem angleVec_smul (i : X.Star v) (z : PL.𝔼 n) (c : ℝ) (hc : 0 < c) :
    D.angleVec P i (c • z) = D.angleVec P i z := by
  unfold angleVec; rw [map_smul,poleCoord_smul _ _ _ hc]

theorem angle_smul (u : PL.𝔼 X.m) (c : ℝ) (hc : 0 < c) : D.angle P (c • u) = D.angle P u := by
  by_cases h : ∃ i : X.Star v, u ∈ D.V.T i
  · obtain ⟨i,hi⟩ := h
    rw [D.angle_eq P i hi,D.angle_eq P i (D.V.cone i u hi c hc),map_smul,D.angleVec_smul P i _ c hc]
  · have h' : ¬∃ i : X.Star v, c • u ∈ D.V.T i := by
      rintro ⟨i,hi⟩
      have := D.V.cone i _ hi c⁻¹ (inv_pos.mpr hc)
      rw [smul_smul,inv_mul_cancel₀ hc.ne',one_smul] at this
      exact h ⟨i,this⟩
    unfold angle
    rw [dif_neg h,dif_neg h']

variable {P} (hP1 : ∀ w, ‖P w‖ ≤ ‖w‖) {B : PL.𝔼 m →ₗᵢ[ℝ] PL.𝔼 N}
  (hBP : ∀ w, ⟪D.e,w⟫ = 0 → B (P w) = w)

theorem angleVec_contDiffAt (i : X.Star v) {z : PL.𝔼 n} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (D.angleVec P i) z := by
  unfold angleVec
  exact ContDiffAt.const_smul (lam*D.τ) (P.contDiff.contDiffAt.comp z
    (D.V.poleCoord_contDiffAt D.κ_pos D.pole i hz))

include hP1

theorem angleVec_norm_le (i : X.Star v) (z : PL.𝔼 n) : ‖D.angleVec P i z‖ ≤ a := by
  unfold angleVec
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos D.lamτ_pos]
  exact (mul_le_mul_of_nonneg_left ((hP1 _).trans (norm_poleCoord_le D.unit D.κ_pos _ (D.pole i z)))
    D.lamτ_pos.le).trans D.amp_val

theorem angleVec_lip (i : X.Star v) {z z₀ : PL.𝔼 n} (hz : z ≠ 0) (hz₀ : ‖z₀‖ = 1) :
    ‖D.angleVec P i z-D.angleVec P i z₀‖ ≤ a*‖z-z₀‖ := by
  have h0 : z₀ ≠ 0 := by rintro rfl; simp at hz₀
  have hκ := D.κ_pos
  have hK := D.V.K_pos
  have h1 := poleCoord_lip D.unit D.κ_pos (D.V.h i z) (D.V.h i z₀) (D.V.h_ne i hz) (D.V.h_ne i h0)
    (D.pole i z) (D.pole i z₀)
  have h2 : D.κ/D.V.K ≤ poleHeight D.e (D.V.h i z₀) := by
    refine le_trans ?_ (D.pole i z₀)
    have := D.V.single i z₀
    rw [hz₀] at this
    rw [div_le_iff₀ hK]
    nlinarith
  have h3 := D.V.h_dist_le i z z₀
  set k := poleCoord D.e (D.V.h i z)
  set k₀ := poleCoord D.e (D.V.h i z₀)
  have h4 : D.κ/D.V.K*‖k-k₀‖ ≤ (1+2/D.κ)*‖z-z₀‖ :=
    ((mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans h1).trans
      (mul_le_mul_of_nonneg_left h3 (by positivity))
  have h5 : ‖k-k₀‖ ≤ (1+2/D.κ)*D.V.K/D.κ*‖z-z₀‖ := by
    have e1 : ‖k-k₀‖ = D.V.K/D.κ*(D.κ/D.V.K*‖k-k₀‖) := by field_simp
    rw [e1]
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_)
    ring
  have h6 : D.angleVec P i z-D.angleVec P i z₀ = (lam*D.τ) • P (k-k₀) := by
    unfold angleVec; rw [map_sub,smul_sub]
  rw [h6,norm_smul,Real.norm_eq_abs,abs_of_pos D.lamτ_pos]
  calc lam*D.τ*‖P (k-k₀)‖ ≤ lam*D.τ*((1+2/D.κ)*D.V.K/D.κ*‖z-z₀‖) :=
        mul_le_mul_of_nonneg_left ((hP1 _).trans h5) D.lamτ_pos.le
    _ = lam*D.τ*((1+2/D.κ)*D.V.K/D.κ)*‖z-z₀‖ := by ring
    _ ≤ a*‖z-z₀‖ := mul_le_mul_of_nonneg_right D.amp_deriv (norm_nonneg _)

omit hP1
include hBP

/-- The angular map separates directions, with a linear bound. -/
theorem angle_lower (i j : X.Star v) {u w : PL.𝔼 X.m} (hu : u ∈ D.V.T i) (hw : w ∈ D.V.T j)
    (hu0 : u ≠ 0) (hw0 : w ≠ 0) :
    ‖(D.height i u)⁻¹ • u-(D.height j w)⁻¹ • w‖ ≤
      D.V.K*(1+1/D.κ)*(lam*D.τ)⁻¹*‖D.angle P u-D.angle P w‖ := by
  have h1 : D.dir i u-D.dir j w = (lam*D.τ)⁻¹ • B (D.angle P u-D.angle P w) := by
    rw [D.angle_eq P i hu,D.angle_eq P j hw]
    unfold angleVec
    rw [← smul_sub,map_smul,smul_smul,inv_mul_cancel₀ D.lamτ_pos.ne',one_smul,map_sub]
    change D.dir i u-D.dir j w = B (P (D.dir i u))-B (P (D.dir j w))
    rw [hBP _ (D.dir_perp i u),hBP _ (D.dir_perp j w)]
  have h2 := D.ray_lip i j hu hw hu0 hw0
  rw [h1,norm_smul,B.norm_map,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr D.lamτ_pos)] at h2
  refine h2.trans (le_of_eq ?_)
  ring

theorem angle_inj (i j : X.Star v) {u w : PL.𝔼 X.m} (hu : u ∈ D.V.T i) (hw : w ∈ D.V.T j)
    (hu0 : u ≠ 0) (hw0 : w ≠ 0) (h : D.angle P u = D.angle P w) : ∃ c : ℝ, 0 < c ∧ w = c • u := by
  have h1 := D.angle_lower hBP i j hu hw hu0 hw0
  rw [h,sub_self,norm_zero,mul_zero] at h1
  have h2 := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _)))
  have hj := D.height_pos j hw hw0
  refine ⟨D.height j w*(D.height i u)⁻¹,mul_pos hj (inv_pos.mpr (D.height_pos i hu hu0)),?_⟩
  rw [← smul_smul,h2,smul_smul,mul_inv_cancel₀ hj.ne',one_smul]

theorem angle_fan_vertex (i j : X.Star v) {p u w : PL.𝔼 X.m} (hp0 : p ≠ 0)
    (hu : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Icc (0:ℝ) ε₀, p+ε • u ∈ D.V.T i)
    (hw : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Icc (0:ℝ) ε₀, p+ε • w ∈ D.V.T j) (d : PL.𝔼 m)
    (hdu : HasDerivWithinAt (fun ε : ℝ => D.angle P (p+ε • u)) d (Ici 0) 0)
    (hdw : HasDerivWithinAt (fun ε : ℝ => D.angle P (p+ε • w)) d (Ici 0) 0) :
    ∃ c : ℝ, w-u = c • p := by
  obtain ⟨ε₁,hε₁,h1⟩ := hu
  obtain ⟨ε₂,hε₂,h2⟩ := hw
  have hpi : p ∈ D.V.T i := by simpa using h1 0 ⟨le_rfl,hε₁.le⟩
  have hpj : p ∈ D.V.T j := by simpa using h2 0 ⟨le_rfl,hε₂.le⟩
  obtain ⟨r₁,hr₁⟩ := D.ray_deriv i p u hpi hp0
  obtain ⟨r₂,hr₂⟩ := D.ray_deriv j p w hpj hp0
  have hh : D.height j p = D.height i p := by
    unfold height; rw [D.V.map_agree j i p hpj hpi]
  have hH := D.height_pos i hpi hp0
  have hne (z : PL.𝔼 X.m) : ∀ᶠ t in 𝓝[>] (0:ℝ), p+t • z ≠ 0 := by
    have hc : Continuous fun t : ℝ => p+t • z := by fun_prop
    have h3 : {t : ℝ | p+t • z ≠ 0} ∈ 𝓝 (0:ℝ) :=
      (isOpen_ne_fun hc continuous_const).mem_nhds (by simpa using hp0)
    exact mem_nhdsWithin_of_mem_nhds h3
  have h4 := deriv_zero_of_le (M := D.V.K*(1+1/D.κ)*(lam*D.τ)⁻¹)
    ((hr₁.sub hr₂).hasDerivWithinAt (s := Ici 0)) (by simpa using hdu.sub hdw)
    (by simp [hh]) (by simp) (by
      filter_upwards [hne u,hne w,Ioo_mem_nhdsGT hε₁,Ioo_mem_nhdsGT hε₂] with t a1 a2 a3 a4
      exact D.angle_lower hBP i j (h1 t ⟨a3.1.le,a3.2.le⟩) (h2 t ⟨a4.1.le,a4.2.le⟩) a1 a2)
  rw [hh] at h4
  refine ⟨D.height i p*(r₁-r₂),?_⟩
  have h5 : (D.height i p)⁻¹ • (w-u) = (r₁-r₂) • p := by
    rw [smul_sub,sub_smul]
    have h6 : (D.height i p)⁻¹ • u+r₁ • p = (D.height i p)⁻¹ • w+r₂ • p := sub_eq_zero.mp h4
    have h7 : (D.height i p)⁻¹ • w = (D.height i p)⁻¹ • u+r₁ • p-r₂ • p := by rw [h6]; abel
    rw [h7]; abel
  rw [← smul_smul,← h5,smul_smul,mul_inv_cancel₀ hH.ne',one_smul]

end Angle

theorem foot_vertex {σ : X.K.faces} {t x : PL.𝔼 X.m} (h : X.IsFoot σ {v} t x) : t = v :=
  simplex_singleton_iff.mp h.mem_axis

set_option maxHeartbeats 1000000 in
/-- The prepared state with the conical form (34) at a vertex. -/
theorem exists_conical {amp : ℝ → ℝ} (D : VertexMove st v lam (amp (1-lam^2)) tol)
    (hcodim : n < N) (ζ : ℝ) (hζ : 1-ζ < lam) (ha : 0 < amp (1-lam^2)) :
    ∃ prep : ConicalFaceState X st {v} D.face ζ amp tol, prep.OpenForm ∧
      prep.state.maxActiveMarks = st.maxActiveMarks ∧ prep.state.η₀ = st.η₀ := by
  classical
  let i₀ : X.Star v := ⟨⟨{v},D.face⟩,by simp⟩
  have hi₀ : i₀.val.val = {v} := rfl
  have hcard : N = (N-({v} : Finset (PL.𝔼 X.m)).card)+1 := by
    rw [Finset.card_singleton]; omega
  obtain ⟨B,P,hBe,hBP,hP1⟩ := exists_unit_frame D.e D.unit hcard
  have hstar (σ : X.K.faces) (h : ({v} : Finset (PL.𝔼 X.m)) ⊂ σ.val) : v ∈ σ.val :=
    Finset.singleton_subset_iff.mp h.subset
  have hball (i : X.Star v) (x : PL.𝔼 X.m) (hr : ‖X.starCoord i x‖ < D.ρ₂) :
      ‖X.starCoord i x‖ ≤ D.ρ := (hr.trans (D.germ.lt.trans D.ρ₁_lt)).le
  refine ⟨{
    state := D.state
    same_S := rfl
    close := D.map_close
    preserve_emb := D.map_emb
    defect_bound := fun x _ w hw => by
      have : w = 0 := axisDir_vertex ⟨{v},D.face⟩ hw
      subst this; simp
    radius := D.ρ₂
    radius_pos := D.germ.pos
    lam := lam
    lam_pos := D.lam_pos
    lam_lt_one := D.lam_lt
    lam_near_one := hζ
    base := ball (X.chart ⟨{v},D.face⟩ v) D.ρ
    base_open := isOpen_ball
    adm_sub_base := by
      have := D.adm_sub i₀.val (D.not_mem_S i₀)
      rw [D.extDom_vertex i₀.val hi₀] at this
      exact this
    base_sub_dom := by
      change _ ⊆ D.extDom i₀.val
      rw [D.extDom_vertex i₀.val hi₀]
    axis_smooth := by
      change ContDiffOn ℝ ∞ (D.ext i₀.val) _
      have h3 : D.ext i₀.val = fun y => D.A+D.V.h i₀ (y-X.chart i₀.val v) :=
        funext (D.ext_vertex i₀ hi₀)
      rw [h3]
      exact (contDiff_const.add ((D.V.h i₀).contDiff.comp
        (contDiff_id.sub contDiff_const))).contDiffOn
    normal := fun _ => D.e
    normal_smooth := contDiffOn_const
    normal_unit := fun _ _ => D.unit
    normal_perp := fun s _ w hw => by
      rw [axisDir_vertex _ hw,map_zero,inner_zero_right]
    frame := fun _ _ => B
    frame_smooth := contDiffOn_const
    frame_perp_normal := fun _ _ _ _ h => hBe h
    frame_perp_axis := fun s _ r _ h w hw => by
      rw [axisDir_vertex _ hw,map_zero,map_zero,smul_zero,add_zero,inner_zero_right]
    gap := 1-lam^2
    gap_pos := by nlinarith [D.lam_pos,D.lam_lt]
    strip_short := fun s _ r _ w hw ρ => by
      rw [axisDir_vertex _ hw,map_zero,map_zero,smul_zero,add_zero,zero_add,norm_smul,D.unit,
        mul_one,norm_zero,Real.norm_eq_abs,sq_abs]
      exact le_of_eq (by ring)
    angle := fun _ u => D.angle P u
    angle_ray := fun _ u c hc => D.angle_smul P u c hc
    angle_smooth := ?_
    angle_injective := ?_
    angle_fan := ?_
    conical := ?_
    off_axis_inactive := ?_ },?_,rfl,rfl⟩
  · intro σ hσ
    let i : X.Star v := ⟨σ,hstar σ hσ⟩
    refine ⟨{q | q.2 ≠ 0},fun q => D.angleVec P i q.2,
      isOpen_ne_fun continuous_snd continuous_const,?_,?_⟩
    · intro q hq
      exact ((D.angleVec_contDiffAt (P := P) i hq).comp q contDiffAt_snd).contDiffWithinAt
    · intro t x hf hxt _ z
      have ht := foot_vertex hf
      subst ht
      have hc : X.starCoord i x ≠ 0 := X.starCoord_ne i hf.mem_face hxt
      have hn := norm_pos_iff.mpr hc
      have hz2 : z.2 = ‖X.starCoord i x‖⁻¹ • X.starCoord i x := rfl
      have hz1 : ‖z.2‖ = 1 := by
        rw [hz2,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hn.ne']
      have hz0 : z.2 ≠ 0 := by
        intro h; rw [h,norm_zero] at hz1; exact zero_ne_one hz1
      refine ⟨hz0,?_,D.angleVec_norm_le hP1 i _,?_⟩
      · change D.angleVec P i z.2 = D.angle P (x-t)
        rw [hz2,D.angleVec_smul P i _ _ (inv_pos.mpr hn),D.angle_eq P i (D.sector i hf.mem_face),
          D.coord_eq]
      · refine norm_fderiv_le_of_lip' ℝ ha.le ?_
        have hO : {q : PL.𝔼 n × PL.𝔼 n | q.2 ≠ 0} ∈ 𝓝 z :=
          (isOpen_ne_fun continuous_snd continuous_const).mem_nhds hz0
        filter_upwards [hO] with q hq
        exact (D.angleVec_lip hP1 i hq hz1).trans
          (mul_le_mul_of_nonneg_left (norm_snd_le (q-z)) ha.le)
  · intro σ θ hσ hθ t x y hx hy hxt hyt _ h
    have ht := foot_vertex hx
    subst ht
    exact D.angle_inj hBP ⟨σ,hstar σ hσ⟩ ⟨θ,hstar θ hθ⟩ (D.sector ⟨σ,hstar σ hσ⟩ hx.mem_face)
      (D.sector ⟨θ,hstar θ hθ⟩ hy.mem_face) (sub_ne_zero.mpr hxt) (sub_ne_zero.mpr hyt) h
  · intro σ θ hσ hθ t x u w hxt _ hu hw d hdu hdw
    obtain ⟨ε₁,hε₁,h1⟩ := hu
    obtain ⟨ε₂,hε₂,h2⟩ := hw
    have ht := foot_vertex (h1 0 ⟨le_rfl,hε₁.le⟩)
    subst ht
    have e (z : PL.𝔼 X.m) (ε : ℝ) : x+ε • z-t = x-t+ε • z := by abel
    simp only [e] at hdu hdw
    exact D.angle_fan_vertex hBP ⟨σ,hstar σ hσ⟩ ⟨θ,hstar θ hθ⟩ (sub_ne_zero.mpr hxt)
      ⟨ε₁,hε₁,fun ε hε => by rw [← e]; exact D.sector ⟨σ,hstar σ hσ⟩ (h1 ε hε).mem_face⟩
      ⟨ε₂,hε₂,fun ε hε => by rw [← e]; exact D.sector ⟨θ,hstar θ hθ⟩ (h2 ε hε).mem_face⟩ d hdu hdw
  · intro σ hσ t x hf _ hr
    have ht := foot_vertex hf
    subst ht
    let i : X.Star t := ⟨σ,hstar σ hσ⟩
    have hne : i.val.val ≠ {t} := hσ.ne'
    have hr' : ‖X.starCoord i x‖ < D.ρ₂ := hr
    refine ⟨D.adm_sub σ (D.not_mem_S i) (D.adm_ball i x hf.mem_face (hball i x hr')),?_⟩
    change D.ext i.val (X.chart i.val x) = D.ext i₀.val (X.chart i₀.val t)+
      (lam*‖X.starCoord i x‖) • D.e+‖X.starCoord i x‖ • B (D.angle P (x-t))
    rw [D.ext_center i₀,D.ext_star i hne]
    change D.A+D.G i (X.starCoord i x) = _
    rw [D.germ.inner i _ hr'.le,D.angle_eq P i (D.sector i hf.mem_face),← D.coord_eq]
    unfold angleVec endCone
    rw [map_smul,hBP _ (inner_poleCoord D.unit _)]
    module
  · intro σ hσ t x hf _ hr k hk _
    have ht := foot_vertex hf
    subst ht
    let i : X.Star t := ⟨σ,hstar σ hσ⟩
    have hr' := hball i x hr
    exact D.inactive i (D.ext i.val) _ hr' (D.ext_norm_le i _ hr') k hk
  · -- the open form
    intro σ hσ
    let i : X.Star v := ⟨σ,hstar σ hσ⟩
    have hne : i.val.val ≠ {v} := hσ.ne'
    have hax : X.axSub ⟨{v},D.face⟩ σ = ⊥ := by
      rw [← Polyhedron.axisDir_eq]
      exact (Submodule.eq_bot_iff _).mpr fun w hw => axisDir_vertex σ hw
    have hctr : X.ctr ⟨{v},D.face⟩ = v := simplex_singleton_iff.mp (X.ctr_mem ⟨{v},D.face⟩)
    have hproj (z : PL.𝔼 n) : X.axProj ⟨{v},D.face⟩ σ z = 0 := by
      have h1 := axProj_mem (τ := ⟨{v},D.face⟩) (σ := σ) z
      rw [hax] at h1
      exact (Submodule.mem_bot ℝ).mp h1
    have hperp (y : PL.𝔼 n) : X.perp ⟨{v},D.face⟩ σ y = y-X.chart σ v := by
      unfold Polyhedron.perp
      rw [perpLin_apply,hproj,sub_zero,hctr]
    have hfoot (y : PL.𝔼 n) : X.foot ⟨{v},D.face⟩ σ y = X.chart ⟨{v},D.face⟩ v := by
      unfold Polyhedron.foot
      rw [footLin_apply,hproj,map_zero,add_zero,hctr]
    have key : ∀ t x, X.IsFoot σ {v} t x → x ≠ t → t = v ∧ X.starCoord i x ≠ 0 ∧
        X.transverseUnit σ t x = ‖X.starCoord i x‖⁻¹ • X.starCoord i x ∧
        ‖X.transverseUnit σ t x‖ = 1 := by
      intro t x hf hxt
      have ht := foot_vertex hf
      subst ht
      have hc : X.starCoord i x ≠ 0 := X.starCoord_ne i hf.mem_face hxt
      have hz2 : X.transverseUnit σ t x = ‖X.starCoord i x‖⁻¹ • X.starCoord i x := rfl
      refine ⟨rfl,hc,hz2,?_⟩
      rw [hz2,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_pos_iff.mpr hc).ne']
    have ne0 {z : PL.𝔼 n} (h : ‖z‖ = 1) : z ≠ 0 := by
      rintro rfl; rw [norm_zero] at h; exact zero_ne_one h
    have hO : IsOpen {q : PL.𝔼 n × PL.𝔼 n | q.2 ≠ 0} :=
      isOpen_ne_fun continuous_snd continuous_const
    refine ⟨{q | q.2 ≠ 0},fun q => D.angleVec P i q.2,hO,?_,?_,?_,?_,?_,?_,?_⟩
    · intro q hq
      exact ((D.angleVec_contDiffAt (P := P) i hq).comp q contDiffAt_snd).contDiffWithinAt
    · intro t x hf hxt _
      exact ne0 (key t x hf hxt).2.2.2
    · intro t x hf hxt _
      obtain ⟨ht,hc,hz2,hz1⟩ := key t x hf hxt
      subst ht
      change D.angleVec P i (X.transverseUnit σ t x) = D.angle P (x-t)
      rw [hz2,D.angleVec_smul P i _ _ (inv_pos.mpr (norm_pos_iff.mpr hc)),
        D.angle_eq P i (D.sector i hf.mem_face),D.coord_eq]
    · intro t x hf hxt _
      exact D.angleVec_norm_le hP1 i _
    · intro t x hf hxt _
      have hz1 := (key t x hf hxt).2.2.2
      let q₀ : PL.𝔼 n × PL.𝔼 n := (X.chart ⟨{v},D.face⟩ t,X.transverseUnit σ t x)
      have hq₀ : q₀ ∈ {q : PL.𝔼 n × PL.𝔼 n | q.2 ≠ 0} := ne0 hz1
      have hlip : ∀ᶠ q in 𝓝 q₀, ‖D.angleVec P i q.2-D.angleVec P i q₀.2‖ ≤ amp (1-lam^2)*‖q-q₀‖ := by
        filter_upwards [hO.mem_nhds hq₀] with q hq
        have h1 : ‖D.angleVec P i q.2-D.angleVec P i q₀.2‖ ≤ amp (1-lam^2)*‖q.2-q₀.2‖ :=
          D.angleVec_lip hP1 i hq hz1
        exact h1.trans (mul_le_mul_of_nonneg_left (norm_snd_le (q-q₀)) ha.le)
      exact norm_fderiv_le_of_lip' (f := fun q : PL.𝔼 n × PL.𝔼 n => D.angleVec P i q.2) (x₀ := q₀) ℝ
        ha.le hlip
    · intro t x hf hxt _ w _ huw hd
      have hz1 := (key t x hf hxt).2.2.2
      set u := X.transverseUnit σ t x
      have hu0 : u ≠ 0 := ne0 hz1
      have hdiff : DifferentiableAt ℝ (fun q : PL.𝔼 n × PL.𝔼 n => D.angleVec P i q.2)
          (X.chart ⟨{v},D.face⟩ t,u) :=
        ((D.angleVec_contDiffAt (P := P) i hu0).comp
          (X.chart ⟨{v},D.face⟩ t,u) contDiffAt_snd).differentiableAt (by simp)
      have hK := D.V.K_pos
      refine dir_deriv_inj hz1 huw hdiff.hasFDerivAt hd (C := D.V.K*((1+1/D.κ)*(1/(lam*D.τ))))
        (K := 2*‖D.V.h i‖) (h := fun z => poleHeight D.e (D.V.h i z)) (Eventually.of_forall fun q => ?_)
      have hne1 : u+q • w ≠ 0 := by
        intro h0
        have h1 : ⟪u,u+q • w⟫ = 1 := by
          rw [inner_add_right,inner_smul_right,huw,mul_zero,add_zero,real_inner_self_eq_norm_sq,hz1,
            one_pow]
        rw [h0,inner_zero_right] at h1; exact zero_ne_one h1
      set u' := ‖u+q • w‖⁻¹ • (u+q • w) with hu'
      have hu'1 : ‖u'‖ = 1 := by
        rw [hu',norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_pos_iff.mpr hne1).ne']
      have hu'0 : u' ≠ 0 := ne0 hu'1
      have p1 := poleHeight_pos D.κ_pos (D.V.h_ne i hu'0) (D.pole i u')
      refine ⟨p1,?_,?_⟩
      · refine (poleHeight_le D.unit _).trans ?_
        have := (D.V.h i).le_opNorm u'
        rw [hu'1,mul_one] at this
        linarith
      · have p2 := direction_lip D.unit D.κ_pos _ _ (D.V.h_ne i hu0) (D.V.h_ne i hu'0)
          (D.pole i u) (D.pole i u')
        have p3 := D.V.single i ((poleHeight D.e (D.V.h i u))⁻¹ • u-
          (poleHeight D.e (D.V.h i u'))⁻¹ • u')
        have p5 (a b : ℝ) (x y : PL.𝔼 n) : D.V.h i (a • x-b • y) = a • D.V.h i x-b • D.V.h i y := by
          rw [map_sub,map_smul,map_smul]
        rw [p5] at p3
        have p4 : ‖poleCoord D.e (D.V.h i u)-poleCoord D.e (D.V.h i u')‖ =
            1/(lam*D.τ)*‖D.angleVec P i u-D.angleVec P i u'‖ := by
          have q1 := D.lamτ_pos
          have q2 : ‖P (poleCoord D.e (D.V.h i u))-P (poleCoord D.e (D.V.h i u'))‖ =
              ‖poleCoord D.e (D.V.h i u)-poleCoord D.e (D.V.h i u')‖ := by
            rw [← B.norm_map,map_sub,hBP _ (inner_poleCoord D.unit _),
              hBP _ (inner_poleCoord D.unit _)]
          unfold angleVec
          rw [← smul_sub,norm_smul,Real.norm_of_nonneg q1.le,q2,← mul_assoc,one_div,
            inv_mul_cancel₀ q1.ne',one_mul]
        refine p3.trans ?_
        calc _ ≤ D.V.K*((1+1/D.κ)*‖poleCoord D.e (D.V.h i u)-poleCoord D.e (D.V.h i u')‖) :=
              mul_le_mul_of_nonneg_left p2 hK.le
          _ = _ := by rw [p4]; ring
    · intro y _ hy0 hyr _
      rw [hperp] at hy0 hyr ⊢
      rw [hfoot]
      have hyr' : ‖y-X.chart σ v‖ < D.ρ₂ := hyr
      refine ⟨?_,?_⟩
      · change y ∈ D.extDom i.val
        rw [D.extDom_ne i.val hne]
        exact D.dom i (by
          rw [mem_closedBall,dist_eq_norm]
          exact (hyr'.trans (D.germ.lt.trans D.ρ₁_lt)).le)
      · change D.ext i.val y = D.ext i₀.val (X.chart i₀.val v)+
          (lam*‖y-X.chart σ v‖) • D.e+‖y-X.chart σ v‖ • B (D.angleVec P i
            (‖y-X.chart σ v‖⁻¹ • (y-X.chart σ v)))
        rw [D.ext_center i₀,D.ext_star i hne,D.germ.inner i _ hyr'.le,
          D.angleVec_smul P i _ _ (inv_pos.mpr (norm_pos_iff.mpr hy0))]
        unfold angleVec endCone
        rw [map_smul,hBP _ (inner_poleCoord D.unit _)]
        module

end VertexMove

/-- **Lemma A (§7) for a vertex with cofaces.** The hypotheses on proper
faces and on the existence of a coface are not used. -/
theorem vertex_conical_preparation {n N : ℕ} (hcodim : n < N) (m_in : ℕ) (ζ η_prep : ℝ)
    (hζ : 0 < ζ) (hη_prep : 0 < η_prep) (amp : ℝ → ℝ) (hamp : ∀ g, 0 < g → 0 < amp g) :
    ∃ η_in : ℝ, 0 < η_in ∧
      ∀ (X : Polyhedron n) (st : SkeletonState X N) (τ : Finset (PL.𝔼 X.m))
        (hτ_face : τ ∈ X.K.faces), τ.card = 1 →
        st.maxActiveMarks ≤ m_in → st.η₀ ≤ η_in → τ ∉ st.S →
        ∀ (tol : ℝ), 0 < tol →
          ∃ prep : ConicalFaceState X st τ hτ_face ζ amp tol, prep.OpenForm ∧
            prep.state.maxActiveMarks ≤ m_in ∧ prep.state.η₀ ≤ η_prep := by
  refine ⟨η_prep,hη_prep,fun X st τ hτ hcard hm hη hS tol htol => ?_⟩
  obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp hcard
  obtain ⟨lam,hlam,hlam1,hlamζ⟩ : ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ 1-ζ < lam :=
    ⟨max (1/2) (1-ζ/2),lt_max_of_lt_left (by norm_num),max_lt (by norm_num) (by linarith),
      lt_max_of_lt_right (by linarith)⟩
  have ha : 0 < amp (1-lam^2) := hamp _ (by nlinarith)
  obtain ⟨D⟩ := st.exists_vertexMove hcodim hτ hS lam (amp (1-lam^2)) tol hlam hlam1 ha htol
  obtain ⟨prep,h0,h1,h2⟩ := D.exists_conical hcodim ζ hlamζ ha
  exact ⟨prep,h0,h1.trans_le hm,h2.trans_le hη⟩

end PL
