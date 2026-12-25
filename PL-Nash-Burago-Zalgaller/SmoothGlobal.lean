module

public import SmoothJoinLocal
public import JoinCoverage
public import ActiveFrame

@[expose] public section

open Set
open scoped RealInnerProductSpace
namespace PL
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {ι : Type*} [Fintype ι]

/-- Smooth local Lemma 2 on actual marked configurations. The active
marks must be a rigid set on a hyperplane not passing through the exterior
point. No choice of independent sublist or frame is required as input. -/
theorem MarkedJoin.smooth_local_exists_rigid
    {p : ι → E} {q : ι → F} {U : E → F} (J : MarkedJoin p q U)
    (hJ : 0 < J.weight none) (A : E →L[ℝ] F)
    (hU : HasStrictFDerivAt U A J.y) (hA : ‖A‖ < 1)
    (hRigid : ∀ i j, ‖U J.y-q i‖ = ‖J.y-p i‖ →
      ‖U J.y-q j‖ = ‖J.y-p j‖ → ‖p i-p j‖ = ‖q i-q j‖)
    (ell : E →ₗ[ℝ] ℝ)
    (hEll : ∀ i, ‖U J.y-q i‖ = ‖J.y-p i‖ → ell (p i-J.y) = 1)
    (K : Set E) (R : ℝ) (hR : 0 < R)
    (hK : ∀ y ∈ Metric.ball J.y R, (∀ i, ‖U y-q i‖ ≤ ‖y-p i‖) → y ∈ K) :
    ∃ δ > 0, ∀ x ∈ Metric.ball J.point δ,
      ∃ L : MarkedJoin p q U, L.y ∈ K ∧ 0 < L.weight none ∧ L.point = x := by
  classical
  let I := Finset.univ.filter (fun i => ‖U J.y-q i‖ = ‖J.y-p i‖)
  have hI (i : ι) : i ∈ I ↔ ‖U J.y-q i‖ = ‖J.y-p i‖ := by simp [I]
  let p' : I → E := fun i => p i.val-J.y
  let q' : I → F := fun i => q i.val-U J.y
  let H := Submodule.span ℝ (range p')
  let b (i : I) : H := ⟨p' i,Submodule.subset_span ⟨i,rfl⟩⟩
  have hn : ∀ i, ‖p' i‖ = ‖q' i‖ := by
    intro i
    simpa [p',q',norm_sub_rev] using ((hI i.val).mp i.property).symm
  have hd : ∀ i j, ‖p' i-p' j‖ = ‖q' i-q' j‖ := by
    intro i j
    have h := hRigid i.val j.val ((hI _).mp i.property) ((hI _).mp j.property)
    dsimp [p',q']
    convert h using 2 <;> abel
  obtain ⟨V,hV⟩ := exists_isometry_on_span_of_dist p' q' hn hd
  obtain ⟨s,hs⟩ := exists_mass_vector p' ell fun i => hEll _ ((hI _).mp i.property)
  exact J.smooth_local_exists hJ A hU hA I hI H b V s (fun _ => rfl) hV hs K R hR hK

/-- Global smooth Lemma 3 on a relative face, from its admissible exterior.
All local existence hypotheses are expressed directly in terms of marks
and the exterior map. Uniqueness of the result follows from the
shortness of the exterior and the variance identity. -/
theorem lemma3_smooth_relative_extension {p : ι → E} {q : ι → F} {U : E → F}
    (hmarks : ∀ i j, ‖q i-q j‖ ≤ ‖p i-p j‖)
    (K : Set E) (hK : IsCompact K) (hU : LipschitzOnWith 1 U K)
    (S : Set E) (hS : IsPreconnected S)
    (hbase : ∃ J : MarkedJoin p q U, J.y ∈ K ∧ J.point ∈ S)
    (hlocal : ∀ J : MarkedJoin p q U, J.y ∈ K → J.point ∈ S →
      0 < J.weight none ∧
      (∃ A : E →L[ℝ] F, HasStrictFDerivAt U A J.y ∧ ‖A‖ < 1) ∧
      (∀ i j, ‖U J.y-q i‖ = ‖J.y-p i‖ →
        ‖U J.y-q j‖ = ‖J.y-p j‖ → ‖p i-p j‖ = ‖q i-q j‖) ∧
      (∃ ell : E →ₗ[ℝ] ℝ, ∀ i, ‖U J.y-q i‖ = ‖J.y-p i‖ → ell (p i-J.y) = 1) ∧
      (∃ R > 0, ∀ y ∈ Metric.ball J.y R, (∀ i, ‖U y-q i‖ ≤ ‖y-p i‖) → y ∈ K)) :
    ∃ P : closure S → F, LipschitzWith 1 P ∧
      (∀ x ∈ closure S, ∃ J : MarkedJoin p q U, J.y ∈ K ∧ J.point = x) ∧
      ∀ (J : MarkedJoin p q U) (_hy : J.y ∈ K) (hx : J.point ∈ closure S),
        P ⟨J.point,hx⟩ = J.image := by
  apply lemma3_relative_extension hmarks K hK hU S hS hbase
  intro J hJK hJS
  obtain ⟨hρ,⟨A,hA,hAshort⟩,hRigid,⟨ell,hEll⟩,R,hR,hRspec⟩ := hlocal J hJK hJS
  obtain ⟨δ,hδ,hex⟩ := J.smooth_local_exists_rigid hρ A hA hAshort hRigid ell hEll K R hR hRspec
  exact ⟨Metric.ball J.point δ,Metric.isOpen_ball,Metric.mem_ball_self hδ,fun x hx => by
    obtain ⟨L,hLK,_,hLx⟩ := hex x hx.2
    exact ⟨L,hLK,hLx⟩⟩

end PL
