module

public import IncidentFan
public import TubeCoherence
public import Mathlib.Analysis.Convex.Intrinsic

@[expose] public section

open Set Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL
noncomputable section

/-- Every longitudinal vector is a tangent ray at a point in the
relative interior of the base simplex. -/
theorem longitudinal_mem_tangentSector {m : ℕ}
    (τ : Finset (PL.𝔼 m)) (x : PL.𝔼 m)
    (hx : x ∈ intrinsicInterior ℝ (simplex τ))
    (h : PL.𝔼 m) (hh : h ∈ (affineSpan ℝ (simplex τ)).direction) :
    h ∈ tangentSector τ x := by
  obtain ⟨x₀,hx₀,rfl⟩ := mem_intrinsicInterior.mp hx
  let B := affineSpan ℝ (simplex τ)
  let ray (t : ℝ) : B := ⟨x₀.val+t • h,by
    have hdir : t • h ∈ B.direction := B.direction.smul_mem t hh
    simpa [vadd_eq_add,add_comm] using AffineSubspace.vadd_mem_of_mem_direction hdir x₀.property⟩
  have hray : Continuous ray := Continuous.subtype_mk (continuous_const.add (continuous_id.smul continuous_const)) _
  have hzero : ray 0 = x₀ := Subtype.ext (by simp [ray])
  have hopen : IsOpen (ray ⁻¹' interior ((↑) ⁻¹' simplex τ : Set B)) := isOpen_interior.preimage hray
  have hmem : (0:ℝ) ∈ ray ⁻¹' interior ((↑) ⁻¹' simplex τ : Set B) := by simpa [hzero] using hx₀
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hmem)
  refine ⟨r,hr,fun t ht => ?_⟩
  have hball : t ∈ ball (0:ℝ) r := by simpa [mem_ball,Real.dist_eq,abs_of_pos ht.1] using ht.2
  have hm : ray t ∈ ((↑) ⁻¹' simplex τ : Set B) := interior_subset (hrsub hball)
  exact hm

/-- A coface's tangent cone contains the tangent cone of its base face. -/
theorem tangentSector_mono {m : ℕ} {σ τ : Finset (PL.𝔼 m)} (h : τ ⊆ σ)
    (x : PL.𝔼 m) : tangentSector τ x ⊆ tangentSector σ x :=
  fun _ ⟨r,hr,ht⟩ => ⟨r,hr,fun t ht' => convexHull_mono (Finset.coe_subset.mpr h) (ht t ht')⟩

/-- Addition of directions stays in a simplex's tangent cone. -/
theorem tangentSector_add {m : ℕ} (σ : Finset (PL.𝔼 m)) (x : PL.𝔼 m)
    (hx : x ∈ simplex σ) {u v : PL.𝔼 m}
    (hu : u ∈ tangentSector σ x) (hv : v ∈ tangentSector σ x) :
    u+v ∈ tangentSector σ x := by
  rw [tangentSector_eq_cone σ x hx] at hu hv ⊢
  obtain ⟨a,ha,rfl⟩ := hu
  obtain ⟨b,hb,rfl⟩ := hv
  exact ⟨fun i => a i+b i,fun i => add_nonneg (ha i) (hb i),by simp [add_smul,Finset.sum_add_distrib]⟩

/-- At a regular relative-interior point, normal projection of the
incident derivative fan controls the difference of transverse vectors.
The common realization is used for the source complement: it need not
be isometric to an intrinsic chart. -/
theorem SkeletonState.transverse_fan_lower_of_secant_lower {n N : ℕ} {X : Polyhedron n}
    (st : SkeletonState X N) (τ : X.K.faces) (hτ : τ.val ∉ st.S)
    (x : PL.𝔼 X.m) (hx : x ∈ intrinsicInterior ℝ (simplex τ.val))
    (hxa : X.chart τ x ∈ st.extAdm τ) (c : ℝ) (hc : 0 < c)
    (hl : ∀ σ θ : X.K.faces, σ.val ∉ st.S → θ.val ∉ st.S →
      τ.val ⊆ σ.val → τ.val ⊆ θ.val →
      x ∈ simplex σ.val → x ∈ simplex θ.val →
      X.chart σ x ∈ st.extAdm σ → X.chart θ x ∈ st.extAdm θ →
      X.chart σ x ∈ regularExterior X none σ (st.extDom σ) →
      X.chart θ x ∈ regularExterior X none θ (st.extDom θ) →
      ∀ u ∈ tangentSector σ.val x, ∀ v ∈ tangentSector θ.val x,
        c * ‖u-v‖ ≤
          ‖fderiv ℝ (st.extMap σ) (X.chart σ x) ((X.chart σ).linear u) -
            fderiv ℝ (st.extMap θ) (X.chart θ x) ((X.chart θ).linear v)‖) :
    let H := (affineSpan ℝ (simplex τ.val)).direction
    let A (σ : X.K.faces) : PL.𝔼 X.m →L[ℝ] PL.𝔼 N :=
      (fderiv ℝ (st.extMap σ) (X.chart σ x)).comp (X.chart σ).linear.toContinuousLinearMap
    let D := H.map (A τ).toLinearMap
    ∀ σ θ : X.K.faces, σ.val ∉ st.S → θ.val ∉ st.S →
      τ.val ⊆ σ.val → τ.val ⊆ θ.val →
      ∀ u ∈ tangentSector σ.val x, ∀ v ∈ tangentSector θ.val x,
      u-v ∈ Hᗮ →
      c * ‖u-v‖ ≤ ‖Dᗮ.orthogonalProjectionOnto (A σ u-A θ v)‖ := by
  intro H A D
  have hxτ : x ∈ simplex τ.val := intrinsicInterior_subset hx
  have hrτ : X.chart τ x ∈ regularExterior X none τ (st.extDom τ) := st.extAdm_sub τ hτ hxa
  intro σ θ hσ hθ hs ht u hu v hv huv
  have hxσ : x ∈ simplex σ.val := convexHull_mono (Finset.coe_subset.mpr hs) hxτ
  have hxθ : x ∈ simplex θ.val := convexHull_mono (Finset.coe_subset.mpr ht) hxτ
  have haσ : X.chart σ x ∈ st.extAdm σ := (st.adm_face_trace σ τ hσ hs x hxτ).mpr hxa
  have haθ : X.chart θ x ∈ st.extAdm θ := (st.adm_face_trace θ τ hθ ht x hxτ).mpr hxa
  have hrσ : X.chart σ x ∈ regularExterior X none σ (st.extDom σ) := st.extAdm_sub σ hσ haσ
  have hrθ : X.chart θ x ∈ regularExterior X none θ (st.extDom θ) := st.extAdm_sub θ hθ haθ
  let w := A σ u-A θ v
  let p : PL.𝔼 N := D.orthogonalProjectionOnto w
  have hp : p ∈ D := (D.orthogonalProjectionOnto w).property
  obtain ⟨b,hb,hbp⟩ := Submodule.mem_map.mp hp
  have hbτ : b ∈ tangentSector τ.val x := longitudinal_mem_tangentSector τ.val x hx b hb
  have hbθ : b ∈ tangentSector θ.val x := tangentSector_mono ht x hbτ
  have hAb : A θ b = A τ b := st.incident_deriv_agree θ τ hθ hτ x hxθ hxτ hrθ hrτ b hbθ hbτ
  have hvb : v+b ∈ tangentSector θ.val x := tangentSector_add θ.val x hxθ hv hbθ
  have h := hl σ θ hσ hθ hs ht hxσ hxθ haσ haθ hrσ hrθ u hu (v+b) hvb
  change c * ‖u-(v+b)‖ ≤ ‖A σ u-A θ (v+b)‖ at h
  rw [map_add,hAb,show A τ b = p from hbp] at h
  have horth : inner ℝ (u-v) b = 0 := by
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal H _ |>.mp huv b hb
  have hnorm : ‖u-v‖ ≤ ‖u-(v+b)‖ := by
    rw [show u-(v+b) = (u-v)-b by abel]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sub_sq_real (u-v) b,horth]
    nlinarith [sq_nonneg ‖b‖]
  have hp' : w-p = (Dᗮ.orthogonalProjectionOnto w : PL.𝔼 N) := by
    exact (D.starProjection_orthogonal_val w).symm
  have h' : c * ‖u-v‖ ≤ ‖w-p‖ := by
    apply (mul_le_mul_of_nonneg_left hnorm hc.le).trans
    convert h using 2 <;> dsimp [w] <;> abel
  rw [hp'] at h'
  exact h'

/-- The pointwise version follows from the incident secant estimate. -/
theorem SkeletonState.transverse_fan_lower {n N : ℕ} {X : Polyhedron n}
    (st : SkeletonState X N) (τ : X.K.faces) (hτ : τ.val ∉ st.S)
    (x : PL.𝔼 X.m) (hx : x ∈ intrinsicInterior ℝ (simplex τ.val))
    (hxa : X.chart τ x ∈ st.extAdm τ) :
    let H := (affineSpan ℝ (simplex τ.val)).direction
    let A (σ : X.K.faces) : PL.𝔼 X.m →L[ℝ] PL.𝔼 N :=
      (fderiv ℝ (st.extMap σ) (X.chart σ x)).comp (X.chart σ).linear.toContinuousLinearMap
    let D := H.map (A τ).toLinearMap
    ∃ c > (0 : ℝ), ∀ σ θ : X.K.faces, σ.val ∉ st.S → θ.val ∉ st.S →
      τ.val ⊆ σ.val → τ.val ⊆ θ.val →
      ∀ u ∈ tangentSector σ.val x, ∀ v ∈ tangentSector θ.val x,
      u-v ∈ Hᗮ →
      c * ‖u-v‖ ≤ ‖Dᗮ.orthogonalProjectionOnto (A σ u-A θ v)‖ := by
  intro H A D
  obtain ⟨c,hc,hl⟩ := st.incident_secant_lower x
  refine ⟨c,hc,?_⟩
  exact st.transverse_fan_lower_of_secant_lower τ hτ x hx hxa c hc
    (fun σ θ hσ hθ _ _ hxσ hxθ haσ haθ hrσ hrθ =>
      hl σ θ hσ hθ hxσ hxθ haσ haθ hrσ hrθ)

end
end PL

namespace PL
noncomputable section

/-- The tangent cone of a coface is constant as the vertex of the cone
varies in the relative interior of a fixed base face. This permits
all fan estimates on the compact admissible trace to use fixed cones. -/
theorem tangentSector_eq_of_same_relative_face {m : ℕ}
    (τ σ : Finset (PL.𝔼 m)) (hsub : τ ⊆ σ) (x y : PL.𝔼 m)
    (hx : x ∈ intrinsicInterior ℝ (simplex τ)) (hy : y ∈ intrinsicInterior ℝ (simplex τ)) :
    tangentSector σ x = tangentSector σ y := by
  have hinc (a b : PL.𝔼 m) (ha : a ∈ intrinsicInterior ℝ (simplex τ))
      (hb : b ∈ intrinsicInterior ℝ (simplex τ)) : tangentSector σ a ⊆ tangentSector σ b := by
    have haτ : a ∈ simplex τ := intrinsicInterior_subset ha
    have hbτ : b ∈ simplex τ := intrinsicInterior_subset hb
    have haσ : a ∈ simplex σ := convexHull_mono (Finset.coe_subset.mpr hsub) haτ
    have hbσ : b ∈ simplex σ := convexHull_mono (Finset.coe_subset.mpr hsub) hbτ
    intro u hu
    rw [tangentSector_eq_cone σ a haσ] at hu
    obtain ⟨w,hw,rfl⟩ := hu
    let z := ∑ i : σ, w i • (i.val-b)
    have hz : z ∈ tangentSector σ b := by
      rw [tangentSector_eq_cone σ b hbσ]
      exact ⟨w,hw,rfl⟩
    let M := ∑ i : σ, w i
    have hba : b-a ∈ (affineSpan ℝ (simplex τ)).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hbτ) (subset_affineSpan ℝ _ haτ)
    have hshift : M • (b-a) ∈ tangentSector σ b :=
      tangentSector_mono hsub b (longitudinal_mem_tangentSector τ b hb _
        ((affineSpan ℝ (simplex τ)).direction.smul_mem M hba))
    have hsum : ∑ i : σ, w i • (i.val-a) = z + M • (b-a) := by
      dsimp [z,M]
      rw [Finset.sum_smul]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← smul_add]
      congr 1
      abel
    rw [hsum]
    exact tangentSector_add σ b hbσ hz hshift
  exact Subset.antisymm (hinc x y hx hy) (hinc y x hy hx)

end
end PL
