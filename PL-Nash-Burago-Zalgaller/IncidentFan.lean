module

public import TangentGeometry
public import SectorBounds

@[expose] public section

open Set
open scoped RealInnerProductSpace
namespace PL

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

/-- The actual incident derivative of a skeleton state admits a common
positive lower secant bound. Generator sets are the vertices of each
incident simplex; they need not have equal size. The bound is in the
common realization, so it compares different intrinsic charts. -/
theorem SkeletonState.incident_secant_lower {n N : ℕ} {X : Polyhedron n}
    {axis : Option (Finset (PL.𝔼 X.m))} (st : SkeletonState X N axis) (x : PL.𝔼 X.m) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ θ : X.K.faces, σ.val ∉ st.S → θ.val ∉ st.S →
      x ∈ simplex σ.val → x ∈ simplex θ.val →
      X.chart σ x ∈ st.extAdm σ → X.chart θ x ∈ st.extAdm θ →
      X.chart σ x ∈ regularExterior X axis σ (st.extDom σ) →
      X.chart θ x ∈ regularExterior X axis θ (st.extDom θ) →
      ∀ u ∈ tangentSector σ.val x, ∀ v ∈ tangentSector θ.val x,
        c * ‖u-v‖ ≤
          ‖fderiv ℝ (st.extMap σ) (X.chart σ x) ((X.chart σ).linear u) -
            fderiv ℝ (st.extMap θ) (X.chart θ x) ((X.chart θ).linear v)‖ := by
  classical
  letI : Fintype X.K.faces := X.finite.fintype
  let I := {σ : X.K.faces // σ.val ∉ st.S ∧ x ∈ simplex σ.val ∧
    X.chart σ x ∈ st.extAdm σ ∧ X.chart σ x ∈ regularExterior X axis σ (st.extDom σ)}
  let p (σ : I) (v : σ.val.val) : PL.𝔼 X.m := v.val-x
  let A (σ : I) : PL.𝔼 X.m →L[ℝ] PL.𝔼 N :=
    (fderiv ℝ (st.extMap σ.val) (X.chart σ.val x)).comp (X.chart σ.val).linear.toContinuousLinearMap
  let W := EuclideanSpace ℝ (Fin X.m ⊕ Fin N)
  let J₀ : (PL.𝔼 X.m × PL.𝔼 N) ≃ₗ[ℝ] W :=
    (((WithLp.linearEquiv 2 ℝ (Fin X.m → ℝ)).prodCongr
      (WithLp.linearEquiv 2 ℝ (Fin N → ℝ))).trans
      (LinearEquiv.sumArrowLequivProdArrow (Fin X.m) (Fin N) ℝ ℝ).symm).trans
      (WithLp.linearEquiv 2 ℝ (Fin X.m ⊕ Fin N → ℝ)).symm
  let J : (PL.𝔼 X.m × PL.𝔼 N) →L[ℝ] W := J₀.toLinearMap.toContinuousLinearMap
  have hJ : Function.Injective J := J₀.injective
  have hcone (σ : I) : tangentSector σ.val.val x = polyhedralCone (p σ) :=
    tangentSector_eq_cone _ _ σ.property.2.1
  obtain ⟨c,hc,hl⟩ := finite_sector_secant_lower p A J hJ (by
    intro σ θ u hu v hv he
    rw [← hcone] at hu hv
    exact st.diff_fan_injective σ.val θ.val σ.property.1 θ.property.1 x
      σ.property.2.1 θ.property.2.1 σ.property.2.2.1 θ.property.2.2.1
      σ.property.2.2.2 θ.property.2.2.2 u hu v hv he)
  refine ⟨c,hc,?_⟩
  intro σ θ hσ hθ hxσ hxθ haσ haθ hrσ hrθ u hu v hv
  let i : I := ⟨σ,hσ,hxσ,haσ,hrσ⟩
  let j : I := ⟨θ,hθ,hxθ,haθ,hrθ⟩
  apply hl i j u (by rw [← hcone i]; exact hu) v (by rw [← hcone j]; exact hv)

end PL

namespace PL
open Metric Topology Filter
set_option maxHeartbeats 1000000
/-- On the intersection of two regular incident sectors the two
homogeneous derivatives agree. This follows by taking the derivative of
the identical exterior trace along one common ray. -/
theorem SkeletonState.incident_deriv_agree {n N : ℕ} {X : Polyhedron n}
    {axis : Option (Finset (PL.𝔼 X.m))} (st : SkeletonState X N axis)
    (σ θ : X.K.faces) (hσ : σ.val ∉ st.S) (hθ : θ.val ∉ st.S)
    (x : PL.𝔼 X.m) (hxσ : x ∈ simplex σ.val) (hxθ : x ∈ simplex θ.val)
    (hrσ : X.chart σ x ∈ regularExterior X axis σ (st.extDom σ))
    (hrθ : X.chart θ x ∈ regularExterior X axis θ (st.extDom θ))
    (u : PL.𝔼 X.m) (huσ : u ∈ tangentSector σ.val x) (huθ : u ∈ tangentSector θ.val x) :
    fderiv ℝ (st.extMap σ) (X.chart σ x) ((X.chart σ).linear u) =
      fderiv ℝ (st.extMap θ) (X.chart θ x) ((X.chart θ).linear u) := by
  let ray (ω : X.K.faces) (t : ℝ) := X.chart ω x + t • (X.chart ω).linear u
  have hray (ω : X.K.faces) (t : ℝ) : ray ω t = X.chart ω (x+t • u) := by
    have h := (X.chart ω).map_vadd x (t • u)
    simpa [ray,vadd_eq_add,add_comm,map_smul] using h.symm
  have hray₀ (ω : X.K.faces) : ray ω 0 = X.chart ω x := by simp [ray]
  have hraycont (ω : X.K.faces) : Continuous (ray ω) := by
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hsub (ω : X.K.faces) (hω : ω.val ∉ st.S)
      (h : X.chart ω x ∈ regularExterior X axis ω (st.extDom ω)) :
      ∃ ε > 0, ∀ t ∈ ball (0:ℝ) ε, ray ω t ∈ st.extDom ω := by
    have hreg : IsOpen (regularExterior X axis ω (st.extDom ω)) :=
      regularExterior_isOpen X axis ω _ (st.extDom_open ω hω)
    have hpre := hreg.preimage (hraycont ω)
    have hmem : 0 ∈ ray ω ⁻¹' regularExterior X axis ω (st.extDom ω) := by
      simpa [hray₀] using h
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (hpre.mem_nhds hmem)
    refine ⟨ε,hε,fun t ht => ?_⟩
    have hh := he ht
    change ray ω t ∈ regularExterior X axis ω (st.extDom ω) at hh
    classical
    cases axis with
    | none => exact hh
    | some τ =>
      simp only [regularExterior] at hh
      split_ifs at hh
      · exact hh.1
      · exact hh
  have hd (ω : X.K.faces) (hω : ω.val ∉ st.S)
      (h : X.chart ω x ∈ regularExterior X axis ω (st.extDom ω)) :
      HasDerivAt (fun t => st.extMap ω (ray ω t))
        (fderiv ℝ (st.extMap ω) (X.chart ω x) ((X.chart ω).linear u)) 0 := by
    have hreg : IsOpen (regularExterior X axis ω (st.extDom ω)) :=
      regularExterior_isOpen X axis ω _ (st.extDom_open ω hω)
    have hc := (st.extMap_smooth ω hω).contDiffAt (hreg.mem_nhds h)
    have hf := (hc.differentiableAt (by norm_num)).hasFDerivAt
    have hg : HasDerivAt (ray ω) ((X.chart ω).linear u) 0 := by
      simpa only [ray,id_eq,one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const ((X.chart ω).linear u)).const_add (X.chart ω x))
    exact hf.comp_hasDerivAt_of_eq 0 hg (hray₀ ω).symm
  obtain ⟨a,ha,hab⟩ := huσ
  obtain ⟨b,hb,hbb⟩ := huθ
  obtain ⟨c,hc,hcb⟩ := hsub σ hσ hrσ
  obtain ⟨d,hd₀,hdb⟩ := hsub θ hθ hrθ
  let δ := min (min a b) (min c d)/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδa : δ < a := by dsimp [δ]; linarith [min_le_left (min a b) (min c d),min_le_left a b]
  have hδb : δ < b := by dsimp [δ]; linarith [min_le_left (min a b) (min c d),min_le_right a b]
  have hδc : δ < c := by dsimp [δ]; linarith [min_le_right (min a b) (min c d),min_le_left c d]
  have hδd : δ < d := by dsimp [δ]; linarith [min_le_right (min a b) (min c d),min_le_right c d]
  have heq (t : ℝ) (ht : t ∈ Icc (0:ℝ) δ) :
      st.extMap σ (ray σ t) = st.extMap θ (ray θ t) := by
    have hs : x+t • u ∈ simplex σ.val := by
      rcases eq_or_lt_of_le ht.1 with h | h
      · simpa [← h] using hxσ
      · exact hab t ⟨h,ht.2.trans_lt hδa⟩
    have hθ' : x+t • u ∈ simplex θ.val := by
      rcases eq_or_lt_of_le ht.1 with h | h
      · simpa [← h] using hxθ
      · exact hbb t ⟨h,ht.2.trans_lt hδb⟩
    have h₁ := hcb t (by simpa [mem_ball,Real.dist_eq,abs_of_nonneg ht.1] using ht.2.trans_lt hδc)
    have h₂ := hdb t (by simpa [mem_ball,Real.dist_eq,abs_of_nonneg ht.1] using ht.2.trans_lt hδd)
    simp only [hray] at h₁ h₂ ⊢
    exact st.extMap_compat σ θ hσ hθ _ hs hθ' h₁ h₂
  have hzero : (0:ℝ) ∈ Icc (0:ℝ) δ := ⟨le_rfl,hδ.le⟩
  have hσ' := (hd σ hσ hrσ).hasDerivWithinAt.congr
    (fun t (ht : t ∈ Icc (0:ℝ) δ) => (heq t ht).symm) (heq 0 hzero).symm
  exact (hσ'.derivWithin (uniqueDiffOn_Icc hδ 0 hzero)).symm.trans
    ((hd θ hθ hrθ).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hδ 0 hzero))

end PL
