module

public import SmoothJoinLocal
public import PLJoinCoercive

@[expose] public section

open Set Metric Topology
open scoped RealInnerProductSpace
namespace PL
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- Local coverage for a homogeneous piecewise-isometric fan in shifted
coordinates. Equation (17) is just (18) scaled by the positive exterior
mass. The solver uses coercivity of the full contact matrix and does
not regularize at the faces of the active cone. -/
theorem pl_join_local_coverage {ι : Type*} [Fintype ι]
    (H : Submodule ℝ E) (V : H →ₗᵢ[ℝ] F) (s : H)
    (p : ι → H) (hp : ∀ i, inner ℝ s (p i) = 1)
    (U : E → F) (hU : LipschitzWith 1 U) (hUnorm : ∀ y, ‖U y‖ = ‖y‖)
    (hUhom : ∀ t : ℝ, 0 < t → ∀ y, U (t • y) = t • U y)
    {k : ℕ} (Q : Fin k → Set E) (A : Fin k → E →L[ℝ] F)
    (hQ : ∀ i, IsClosed (Q i)) (hcov : (univ : Set E) ⊆ ⋃ i,Q i)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hUA : ∀ i, ∀ y ∈ Q i, U y = A i y)
    (hinj : ∀ i, Function.Injective (ContinuousLinearMap.id ℝ H -
      V.toLinearMap.adjoint.toContinuousLinearMap.comp ((A i).comp H.subtypeL)))
    (a₀ : H) (ha₀ : a₀ ∈ polyhedralCone p) (hρ : 0 < 1-inner ℝ s a₀)
    (K : Set E) (R : ℝ) (hR : 0 < R)
    (hK : ∀ y ∈ ball (0:E) R, (∀ i, ‖U y-V (p i)‖ ≤ ‖y-(p i:E)‖) → y ∈ K) :
    ∃ δ > 0, ∀ x ∈ ball (a₀:E) δ,
      ∃ J : MarkedJoin (fun i => (p i:E)) (fun i => V (p i)) U,
        J.y ∈ K ∧ 0 < J.weight none ∧ J.point = x := by
  classical
  apply local_coverage_from_joinVI H V s p hp U a₀ ha₀ hρ _ K R hR hK
  intro r hr
  have hU₀ : U 0 = 0 := by simpa using hUnorm 0
  obtain ⟨δ,hδ,sol,_,_,hsol⟩ := pl_join_model_solver H V (polyhedralCone p)
    (convex_polyhedralCone p) (isClosed_polyhedralCone_general p) a₀ ha₀
    U hU hU₀ Q A hQ hcov hA hUA hinj r hr
  refine ⟨δ,hδ,sol,fun x hx => ⟨(hsol x hx).1,?_⟩⟩
  intro hρ' b hb
  let t := (1-inner ℝ s (sol x))⁻¹
  have ht : 0 < t := inv_pos.mpr hρ'
  have he : smoothJoinVI H V s U x (sol x) =
      t • (V.toLinearMap.adjoint (U (x-(sol x:E))) -
        H.orthogonalProjectionOnto (x-(sol x:E))) := by
    unfold smoothJoinVI
    change V.toLinearMap.adjoint (U (t • (x-(sol x:E)))) -
      H.orthogonalProjectionOnto (t • (x-(sol x:E))) -
      ((‖U (t • (x-(sol x:E)))‖^2-‖t • (x-(sol x:E))‖^2)/2) • s = _
    rw [hUnorm,sub_self,zero_div,zero_smul,sub_zero,hUhom t ht,map_smul,map_smul,smul_sub]
  rw [he,inner_smul_left,conj_trivial]
  exact mul_nonneg ht.le ((hsol x hx).2 b hb)

end PL

namespace PL
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {ι : Type*} [Fintype ι]

/-- Transfer the PL local solver from the homogeneous tangent fan to an
arbitrary join, without requiring global homogeneity of the exterior.
As in the smooth proof, only initially active marks enter the VI. -/
theorem MarkedJoin.pl_local_exists
    {p : ι → E} {q : ι → F} {U : E → F} (J : MarkedJoin p q U)
    (hJ : 0 < J.weight none) (I : Finset ι)
    (hI : ∀ i, i ∈ I ↔ ‖U J.y-q i‖ = ‖J.y-p i‖)
    (H : Submodule ℝ E) (b : I → H) (V : H →ₗᵢ[ℝ] F) (s : H)
    (hb : ∀ i, (b i:E) = p i.val-J.y)
    (hV : ∀ i, V (b i) = q i.val-U J.y)
    (hs : ∀ i, inner ℝ s (b i) = 1)
    (G : E → F) (hG : LipschitzWith 1 G) (hGnorm : ∀ y, ‖G y‖ = ‖y‖)
    (hGhom : ∀ t : ℝ, 0 < t → ∀ y, G (t • y) = t • G y)
    {k : ℕ} (Q : Fin k → Set E) (A : Fin k → E →L[ℝ] F)
    (hQ : ∀ i, IsClosed (Q i)) (hcov : (univ : Set E) ⊆ ⋃ i,Q i)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hGA : ∀ i, ∀ y ∈ Q i, G y = A i y)
    (hinj : ∀ i, Function.Injective (ContinuousLinearMap.id ℝ H -
      V.toLinearMap.adjoint.toContinuousLinearMap.comp ((A i).comp H.subtypeL)))
    (r : ℝ) (hr : 0 < r) (hUG : ∀ y ∈ ball (0:E) r, U (y+J.y)-U J.y = G y)
    (K : Set E) (R : ℝ) (hR : 0 < R)
    (hK : ∀ y ∈ ball J.y R, (∀ i, ‖U y-q i‖ ≤ ‖y-p i‖) → y ∈ K) :
    ∃ δ > 0, ∀ x ∈ ball J.point δ,
      ∃ L : MarkedJoin p q U, L.y ∈ K ∧ 0 < L.weight none ∧ L.point = x := by
  classical
  have hG0 : G 0 = 0 := by simpa using hGnorm 0
  have hUcont : ContinuousAt U J.y := by
    have he : U =ᶠ[𝓝 J.y] (fun y => G (y-J.y)+U J.y) := by
      filter_upwards [Metric.ball_mem_nhds J.y hr] with y hy
      have hy' : y-J.y ∈ ball (0:E) r := by simpa [dist_eq_norm] using hy
      have h := hUG (y-J.y) hy'
      rw [sub_add_cancel] at h
      rw [← h,sub_add_cancel]
    exact ((hG.continuous.comp (continuous_id.sub continuous_const)).add
      continuous_const).continuousAt.congr he.symm
  apply J.local_exists_of_shifted hJ hUcont I hI H b V s hb hV hs _ K R hR hK
  intro a₀ ha hρ K' R' hR' hK'
  let R'' := min r R'
  let K'' := K' ∩ ball (0:E) r
  have hK'' : ∀ y ∈ ball (0:E) R'', (∀ i : I, ‖G y-V (b i)‖ ≤ ‖y-(b i:E)‖) → y ∈ K'' := by
    intro y hy hadm
    have h'ab := ball_subset_ball (min_le_left r R') hy
    refine ⟨hK' y (ball_subset_ball (min_le_right r R') hy) ?_,h'ab⟩
    simpa only [hUG y h'ab] using hadm
  obtain ⟨δ,hδ,hex⟩ := pl_join_local_coverage H V s b hs G hG hGnorm hGhom
    Q A hQ hcov hA hGA hinj a₀ ha hρ K'' R'' (lt_min hr hR') hK''
  refine ⟨δ,hδ,fun x hx => ?_⟩
  obtain ⟨L,hLK,hLρ,hLx⟩ := hex x hx
  have hL := hUG L.y hLK.2
  let M : MarkedJoin (fun i : I => (b i:E)) (fun i => V (b i))
      (fun y => U (y+J.y)-U J.y) :=
    { y := L.y
      weight := L.weight
      nonneg := L.nonneg
      total := L.total
      admissible := by simpa only [hL] using L.admissible
      contact := by simpa only [hL] using L.contact
      rigid := L.rigid }
  exact ⟨M,hLK.1,hLρ,hLx⟩

end PL
