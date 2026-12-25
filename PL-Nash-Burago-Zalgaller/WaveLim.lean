module

public import PlaneWave
public import LongConditions

@[expose] public section

/-! Waves along `τ` keep the secant conditions on all cofaces when the
exterior maps have orthogonal transverse parts along `τ`. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {n N : ℕ} {X : Polyhedron n} {τ σ θ : X.K.faces}

theorem faceDir_eq_axSub (τ : X.K.faces) : X.faceDir τ = X.axSub τ τ := by
  unfold Polyhedron.faceDir Polyhedron.axSub faceSpan
  rw [← AffineSubspace.map_span,AffineSubspace.map_direction]
  rfl

/-- `footLin` preserves scalar products with longitudinal vectors. -/
theorem inner_footLin (h : τ.val ⊆ σ.val) {w : PL.𝔼 X.m} (hw : w ∈ faceSpan τ.val) (z : PL.𝔼 n) :
    ⟪X.lin τ w,X.footLin τ σ z⟫ = ⟪X.lin σ w,z⟫ := by
  rw [← footLin_lin h hw,footLin_apply,footLin_apply,(X.trans σ τ).inner_map_map,
    axProj_of_mem (lin_mem_axSub hw)]
  conv_rhs => rw [← ax_add_perp (τ := τ) (σ := σ) z,inner_add_right]
  rw [real_inner_comm (X.perpLin τ σ z),inner_perpLin z (lin_mem_axSub hw),add_zero]

theorem lin_norm_common (h : τ.val ⊆ σ.val) {w : PL.𝔼 X.m} (hw : w ∈ faceSpan τ.val) :
    ‖X.lin τ w‖ = ‖X.lin σ w‖ := by
  rw [← footLin_lin h hw,footLin_norm,axProj_of_mem (lin_mem_axSub hw)]

namespace SkeletonState
variable {st : SkeletonState X N}

/-- At the point `s₀` of the plane of `τ` the transverse derivatives on all
cofaces are orthogonal to the longitudinal ones and small. -/
def OrthAt (st : SkeletonState X N) (τ : X.K.faces) (ν : ℝ) (s₀ : PL.𝔼 n) : Prop :=
  ∀ σ : X.K.faces, τ.val ⊆ σ.val → ∃ Q : PL.𝔼 n →L[ℝ] PL.𝔼 N, (∀ z, ‖Q z‖ ≤ ν*‖z‖) ∧
    (∀ z, ∀ w ∈ X.axSub τ τ, ⟪Q z,fderiv ℝ (st.extMap τ) s₀ w⟫ = 0) ∧
    ∀ z, fderiv ℝ (st.extMap σ) (X.chart σ (X.axPt τ s₀)) z =
      fderiv ℝ (st.extMap τ) s₀ (X.footLin τ σ z)+Q (X.perpLin τ σ z)

/-- Derivatives `D` which behave like waves with respect to `A`: small on the
directions `E`, zero and orthogonal on `T`. -/
structure WaveLike {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : E →L[ℝ] F) (E₀ T : Submodule ℝ E) (β : ℝ)
    (D : E →L[ℝ] F) : Prop where
  size : ∀ v ∈ E₀, ‖D v‖ ≤ β*‖A v‖
  kill : ∀ z ∈ T, D z = 0
  perp : ∀ z ∈ T, ∀ v, ⟪D v,A z⟫ = 0

section Vectors
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A small perturbation of the longitudinal part does not destroy the norm. -/
theorem norm_ge_of_orth {a q d : F} {β t : ℝ} (hβ : 0 ≤ β) (ht : t ∈ Icc (0:ℝ) 1)
    (h : ⟪a,q⟫ = 0) (hd : ‖d‖ ≤ β*‖a‖) :
    (1-β)*‖a+q‖ ≤ ‖a+q+t • d‖ ∧ ‖a‖ ≤ ‖a+q‖ := by
  have h1 : ‖a‖ ≤ ‖a+q‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_add_sq_real,h]; nlinarith [sq_nonneg ‖q‖]
  refine ⟨?_,h1⟩
  have h2 : ‖t • d‖ ≤ β*‖a+q‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    calc _ ≤ ‖d‖ := mul_le_of_le_one_left (norm_nonneg _) ht.2
      _ ≤ β*‖a‖ := hd
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hβ
  have h3 := norm_sub_le (a+q+t • d) (t • d)
  rw [add_sub_cancel_right] at h3
  linarith

theorem norm_le_of_orth {a q d : F} {β t c₁ ν p z s : ℝ} (hβ : 0 ≤ β) (ht : t ∈ Icc (0:ℝ) 1)
    (h : ⟪a,q⟫ = 0) (h' : ⟪d,q⟫ = 0 ∨ True) (hd : ‖d‖ ≤ β*‖a‖) (ha : ‖a‖ ≤ c₁*p) (hq : ‖q‖ ≤ ν*s)
    (hν : 0 ≤ ν) (hc : 0 ≤ c₁) (hp : 0 ≤ p) (hs : 0 ≤ s) (hz : 0 ≤ z) (hps : z^2 = p^2+s^2) :
    ‖a+q+t • d‖ ≤ Real.sqrt (((1+β)*c₁)^2+ν^2)*z := by
  have h1 : ‖a+q+t • d‖ ≤ ((1+β)*c₁)*p+ν*s := by
    refine (norm_add_le _ _).trans ?_
    have e1 := norm_add_le a q
    have e2 : ‖t • d‖ ≤ β*‖a‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hd
    have e3 := mul_le_mul_of_nonneg_left ha hβ
    linarith
  refine h1.trans ?_
  set k := (1+β)*c₁
  have hk : 0 ≤ k := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),hps]
  nlinarith [sq_nonneg (k*s-ν*p)]

end Vectors

section Base
variable (R : st.AxisReady τ) (hτ : τ.val ∉ st.S)
  (hbdry : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ st.S)

/-- The secant condition in terms of the longitudinal components. -/
theorem wave_pair (hτ : τ.val ∉ st.S) (h1 : τ.val ⊆ σ.val) (h2 : τ.val ⊆ θ.val)
    {x : PL.𝔼 X.m} (hx : x ∈ simplex τ.val) (hd : ∀ ω : X.K.faces, τ.val ⊆ ω.val → X.chart ω x ∈ st.extDom ω)
    (had : X.chart τ x ∈ st.extAdm τ) {β η₁ : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) (hη : 0 ≤ η₁)
    (hF : st.FanOK τ (st.extMap τ) η₁) {D : PL.𝔼 n →L[ℝ] PL.𝔼 N}
    (hD : WaveLike (fderiv ℝ (st.extMap τ) (X.chart τ x)) (X.axSub τ τ)
      (st.contactSpan τ (X.chart τ x)) β D) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (u v : PL.𝔼 X.m)
    {q : PL.𝔼 N} (hq : ∀ w ∈ X.axSub τ τ, ⟪q,fderiv ℝ (st.extMap τ) (X.chart τ x) w⟫ = 0) :
    st.PairBound σ θ x (η₁/(1-β)) u v
      (fderiv ℝ (st.extMap τ) (X.chart τ x) (X.footLin τ σ (X.lin σ u)-X.footLin τ θ (X.lin θ v))+q+
        t • D (X.footLin τ σ (X.lin σ u)-X.footLin τ θ (X.lin θ v))) := by
  intro I r L hL z s
  have hσ := st.coface_not_mem hτ h1
  have hθ := st.coface_not_mem hτ h2
  have hxσ := simplex_mono h1 hx
  have hxθ := simplex_mono h2 hx
  have haσ := (st.adm_face_trace σ τ hσ h1 x hx).mpr had
  have hpos : 0 < 1-β := by linarith
  set A := fderiv ℝ (st.extMap τ) (X.chart τ x) with hA
  set Δ := X.footLin τ σ (X.lin σ u)-X.footLin τ θ (X.lin θ v) with hΔ
  have hLm (z) : L z ∈ faceSpan τ.val := hL.mem_carrier hσ haσ τ hx h1 z
  by_cases hI : I.Nonempty
  swap
  · rw [hL.eq_zero hI z,map_zero,map_zero,inner_zero_left,abs_zero]; positivity
  have hΔm : Δ ∈ X.axSub τ τ := Submodule.sub_mem _ (footLin_mem h1 _) (footLin_mem h2 _)
  have hiso (z) : ‖X.lin τ (L z)‖ = ‖z‖ := by rw [lin_norm_common h1 (hLm z)]; exact hL.iso₁ z
  let ℓ : PL.𝔼 r →ₗᵢ[ℝ] PL.𝔼 n := ⟨(X.lin τ).toLinearMap ∘ₗ L,hiso⟩
  have hℓ (z) : ℓ z = X.lin τ (L z) := rfl
  have hℓm (z) : ℓ z ∈ X.axSub τ τ := lin_mem_axSub (hLm z)
  have hact (i) (hi : i ∈ I) : (st.marks i).p ∈ simplex τ.val ∧
      contactDefect X τ (st.extMap τ) (st.marks i) (X.chart τ x) = 0 :=
    st.contact_transfer hσ hτ hxσ hx haσ τ hx h1 (Finset.Subset.refl _) i (hL.act i hi).1
      (hL.act i hi).2.2.1
  have hrange : LinearMap.range ℓ.toLinearMap = Submodule.span ℝ
      {w | ∃ i ∈ I, w = X.chart τ (st.marks i).p-X.chart τ x} := by
    change LinearMap.range ((X.lin τ).toLinearMap ∘ₗ L) = _
    rw [LinearMap.range_comp,hL.range,Submodule.map_span]
    congr 1
    ext w
    constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
      exact ⟨i,hi,X.lin_sub τ _ _⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨_,⟨i,hi,rfl⟩,X.lin_sub τ _ _⟩
  have hℓT (z) : ℓ z ∈ st.contactSpan τ (X.chart τ x) := by
    have h3 : ℓ z ∈ LinearMap.range ℓ.toLinearMap := ⟨z,rfl⟩
    rw [hrange] at h3
    refine Submodule.span_le.mpr ?_ h3
    rintro w ⟨i,hi,rfl⟩
    exact st.contactSpan_mem τ _ i (hact i hi).1 (hact i hi).2
  -- the contact component of the displacement
  set z₀ := X.comp σ L u-X.comp θ L v with hz₀
  have hcomp (z) : ⟪ℓ z,Δ⟫ = ⟪z,z₀⟫ := by
    rw [hΔ,inner_sub_right,hℓ,inner_footLin h1 (hLm z),inner_footLin h2 (hLm z),X.comp_inner,
      X.comp_inner,← inner_sub_right]
  let h := Δ-ℓ z₀
  have hhm : h ∈ X.axSub τ τ := Submodule.sub_mem _ hΔm (hℓm _)
  have hh (z) : ⟪ℓ z,h⟫ = 0 := by
    simp only [h]; rw [inner_sub_right,hcomp,ℓ.inner_map_map,sub_self]
  have hL1 (z) : st.dext σ x (L z) = A (ℓ z) :=
    st.deriv_axis hτ h1 hx (hd τ (Finset.Subset.refl _)) (hd σ h1) (hLm z)
  have hDℓ (z) : D (ℓ z) = 0 := hD.kill _ (hℓT z)
  have had' : X.chart τ x ∈ st.adm τ (st.extMap τ) := by
    have h3 := had; rw [st.extAdm_eq τ hτ] at h3; exact h3
  have hF' := hF (X.chart τ x) had' I hI hact r ℓ hrange h (by rw [faceDir_eq_axSub]; exact hhm) hh z (s-z₀)
  have e1 (s) : A Δ+q+t • D Δ-A (ℓ s) = A (h-ℓ (s-z₀))+q+t • D (h-ℓ (s-z₀)) := by
    have e2 : Δ = h+ℓ z₀ := by simp only [h]; abel
    have e3 : D Δ = D h := by rw [e2,map_add,hDℓ,add_zero]
    have e4 : D (h-ℓ (s-z₀)) = D h := by rw [map_sub,hDℓ,sub_zero]
    rw [e3,e4,e2]; simp only [map_sub,map_add]; abel
  rw [hL1,hL1,hL1,e1,e1,sub_self,map_zero,sub_zero,inner_add_right,inner_add_right,inner_smul_right,
    real_inner_comm q,hq _ (hℓm z),real_inner_comm (D h),hD.perp _ (hℓT z),mul_zero,add_zero,add_zero]
  refine hF'.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [div_mul_eq_mul_div,le_div_iff₀ hpos,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hη
  rw [← map_sub]
  have hg : h-ℓ (s-z₀) ∈ X.axSub τ τ := Submodule.sub_mem _ hhm (hℓm _)
  have h3 := norm_ge_of_orth (a := A (h-ℓ (s-z₀))) (q := q) (d := D (h-ℓ (s-z₀))) hβ ht
    (by rw [real_inner_comm]; exact hq _ hg) (hD.size _ hg)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left h3.2 hpos.le).trans h3.1

include R hτ in
/-- Waves along `τ` as limits of derivatives on the cofaces. -/
theorem wave_base_lim {C : Set (PL.𝔼 n)} (hC : ∀ s ∈ C, s ∈ X.axPlane τ → s ∈ st.extDom τ)
    {β η₁ c₁ ν : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) (hη : 0 ≤ η₁) (hν : 0 ≤ ν) (hc₁ : 0 ≤ c₁)
    (hF : st.FanOK τ (st.extMap τ) η₁) (hA : ∀ s ∈ C, ∀ v ∈ X.axSub τ τ, ‖fderiv ℝ (st.extMap τ) s v‖ ≤ c₁*‖v‖)
    (hs : ((1+β)*c₁)^2+ν^2 < 1) (hO : ∀ s ∈ C, st.OrthAt τ ν s)
    {S : PL.𝔼 n → Set (PL.𝔼 n →L[ℝ] PL.𝔼 N)}
    (hS : ∀ s ∈ C, s ∈ X.axPlane τ → ∀ D ∈ S s, ∀ v ∈ X.axSub τ τ,
      ‖D v‖ ≤ β*‖fderiv ℝ (st.extMap τ) s v‖)
    (hS' : ∀ s ∈ C, s ∈ st.extAdm τ → s ∈ X.axPlane τ → ∀ D ∈ S s,
      WaveLike (fderiv ℝ (st.extMap τ) s) (X.axSub τ τ) (st.contactSpan τ s) β D) :
    st.BaseLim τ C S (η₁/(1-β)) := by
  have hpos : 0 < 1-β := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · intro σ h
    refine ⟨Real.sqrt (((1+β)*c₁)^2+ν^2),Real.sqrt_nonneg _,?_,fun s hs hsp t ht D hD => ?_⟩
    · exact (Real.sqrt_lt_sqrt (by positivity) hs).trans_eq Real.sqrt_one
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun z => ?_
    obtain ⟨Q,q1,q2,q3⟩ := hO s hs σ h
    change ‖fderiv ℝ (st.extMap σ) (X.chart σ (X.axPt τ s)) z+t • D (X.footLin τ σ z)‖ ≤ _
    rw [q3]
    exact norm_le_of_orth hβ ht (by rw [real_inner_comm]; exact q2 _ _ (footLin_mem h z)) (Or.inr trivial)
      (hS s hs hsp D hD _ (footLin_mem h z))
      (hA s hs _ (footLin_mem h z))
      (q1 _) hν hc₁ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (tube_pythag z)
  · intro σ h s hs hsp t ht D hD
    obtain ⟨Q,q1,q2,q3⟩ := hO s hs σ h
    rw [injective_iff_map_eq_zero]
    intro z hz
    have h3 := (norm_ge_of_orth (a := fderiv ℝ (st.extMap τ) s (X.footLin τ σ z))
      (q := Q (X.perpLin τ σ z)) (d := D (X.footLin τ σ z)) hβ ht
      (by rw [real_inner_comm]; exact q2 _ _ (footLin_mem h z)) (hS s hs hsp D hD _ (footLin_mem h z))).1
    have h4 : fderiv ℝ (st.extMap τ) s (X.footLin τ σ z)+Q (X.perpLin τ σ z)+t • D (X.footLin τ σ z) = 0 := by
      rw [← q3]; exact hz
    rw [h4,norm_zero,← q3] at h3
    have h5 : ‖fderiv ℝ (st.extMap σ) (X.chart σ (X.axPt τ s)) z‖ ≤ 0 :=
      le_of_mul_le_mul_left (by rwa [mul_zero]) hpos
    have hdσ := (R s (hC s hs hsp) hsp).2.2 σ h
    apply st.extMap_imm σ (st.coface_not_mem hτ h) _ hdσ
    rw [norm_le_zero_iff.mp h5,map_zero]
  · intro x hx had hxC D hD i hi hc
    refine (hS' _ hxC had (chart_mem_plane hx) D hD).kill _ ?_
    rw [X.lin_sub]
    exact st.contactSpan_mem τ _ i hi hc
  · intro σ θ h1 h2 x hx had hxC
    have hp : X.axPt τ (X.chart τ x) = x := axPt_chart hx
    have hd : ∀ ω : X.K.faces, τ.val ⊆ ω.val → X.chart ω x ∈ st.extDom ω := fun ω ho => by
      have := (R _ (hC _ hxC (chart_mem_plane hx)) (chart_mem_plane hx)).2.2 ω ho
      rwa [hp] at this
    have hσ := st.coface_not_mem hτ h1
    have hθ := st.coface_not_mem hτ h2
    obtain ⟨c,hc,hlow⟩ := st.incident_secant_lower x
    refine ⟨(1-β)*c,by positivity,fun t ht D hD u hu v hv => ?_⟩
    obtain ⟨Q₁,-,q2,q3⟩ := hO _ hxC σ h1
    obtain ⟨Q₂,-,r2,r3⟩ := hO _ hxC θ h2
    rw [hp] at q3 r3
    have e1 : st.dext σ x u-st.dext θ x v =
        fderiv ℝ (st.extMap τ) (X.chart τ x) (X.footLin τ σ (X.lin σ u)-X.footLin τ θ (X.lin θ v))+
          (Q₁ (X.perpLin τ σ (X.lin σ u))-Q₂ (X.perpLin τ θ (X.lin θ v))) := by
      change fderiv ℝ (st.extMap σ) (X.chart σ x) (X.lin σ u)-
        fderiv ℝ (st.extMap θ) (X.chart θ x) (X.lin θ v) = _
      rw [q3,r3,map_sub]; abel
    have hq : ∀ w ∈ X.axSub τ τ, ⟪Q₁ (X.perpLin τ σ (X.lin σ u))-Q₂ (X.perpLin τ θ (X.lin θ v)),
        fderiv ℝ (st.extMap τ) (X.chart τ x) w⟫ = 0 := fun w hw => by
      rw [inner_sub_left,q2 _ w hw,r2 _ w hw,sub_zero]
    have hΔm : X.footLin τ σ (X.lin σ u)-X.footLin τ θ (X.lin θ v) ∈ X.axSub τ τ :=
      Submodule.sub_mem _ (footLin_mem h1 _) (footLin_mem h2 _)
    have hW := hS' _ hxC had (chart_mem_plane hx) D hD
    constructor
    · have h3 := (norm_ge_of_orth hβ ht (by rw [real_inner_comm]; exact hq _ hΔm) (hW.size _ hΔm)).1
      rw [← e1] at h3
      refine le_trans ?_ h3
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hpos.le
      exact hlow σ θ hσ hθ (simplex_mono h1 hx) (simplex_mono h2 hx)
        ((st.adm_face_trace σ τ hσ h1 x hx).mpr had) ((st.adm_face_trace θ τ hθ h2 x hx).mpr had)
        (hd σ h1) (hd θ h2) u hu v hv
    · rw [e1]
      exact wave_pair hτ h1 h2 hx hd had hβ hβ1 hη hF hW ht u v hq

include R hτ in
/-- Perturbations with vanishing derivatives. -/
theorem zero_base_lim {C : Set (PL.𝔼 n)} (hC : ∀ s ∈ C, s ∈ X.axPlane τ → s ∈ st.extDom τ) :
    st.BaseLim τ C (fun _ => {0}) st.η₀ := by
  have h0 (σ : X.K.faces) (a : PL.𝔼 n →L[ℝ] PL.𝔼 N) (t : ℝ) :
      a+t • (0 : PL.𝔼 n →L[ℝ] PL.𝔼 N).comp (X.footLin τ σ) = a := by
    ext1 v
    change a v+t • (0 : PL.𝔼 N) = a v
    rw [smul_zero,add_zero]
  refine ⟨?_,?_,?_,?_⟩
  · intro σ h
    obtain ⟨c,c0,c1,hc⟩ := st.fderiv_short (st.coface_not_mem hτ h)
    refine ⟨c,c0,c1,?_⟩
    rintro s hs hsp t ht _ rfl
    rw [h0]; exact hc _ ((R s (hC s hs hsp) hsp).2.2 σ h)
  · rintro σ h s hs hsp t ht _ rfl
    rw [h0]; exact st.extMap_imm σ (st.coface_not_mem hτ h) _ ((R s (hC s hs hsp) hsp).2.2 σ h)
  · rintro x hx had hxC _ rfl i hi hc; rfl
  · intro σ θ h1 h2 x hx had hxC
    have hp : X.axPt τ (X.chart τ x) = x := axPt_chart hx
    have hd : ∀ ω : X.K.faces, τ.val ⊆ ω.val → X.chart ω x ∈ st.extDom ω := fun ω ho => by
      have := (R _ (hC _ hxC (chart_mem_plane hx)) (chart_mem_plane hx)).2.2 ω ho
      rwa [hp] at this
    have hσ := st.coface_not_mem hτ h1
    have hθ := st.coface_not_mem hτ h2
    have haσ := (st.adm_face_trace σ τ hσ h1 x hx).mpr had
    obtain ⟨c,hc,hlow⟩ := st.incident_secant_lower x
    refine ⟨c,hc,?_⟩
    rintro t ht _ rfl u hu v hv
    have e1 : st.dext σ x u-st.dext θ x v+t • (0 : PL.𝔼 n →L[ℝ] PL.𝔼 N)
        (X.footLin τ σ (X.lin σ u)-X.footLin τ θ (X.lin θ v)) = st.dext σ x u-st.dext θ x v := by
      rw [zero_apply,smul_zero,add_zero]
    rw [e1]
    exact ⟨hlow σ θ hσ hθ (simplex_mono h1 hx) (simplex_mono h2 hx) haσ
        ((st.adm_face_trace θ τ hθ h2 x hx).mpr had) (hd σ h1) (hd θ h2) u hu v hv,
      st.pair_bound hσ hθ (simplex_mono h1 hx) (simplex_mono h2 hx) haσ hu hv⟩

end Base
end SkeletonState
end PL