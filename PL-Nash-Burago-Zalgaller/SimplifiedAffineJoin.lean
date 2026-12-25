module

public import SimultaneousJoin
public import PieceSecant

@[expose] public section

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Set
namespace PL

section Affine

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- The difference of two contact equalities on a single affine isometric
exterior piece is a homogeneous linear equation. -/
theorem same_piece_contact_linear (A : E →ₗᵢ[ℝ] F)
    (y t p : E) (c q : F)
    (hy : ‖A y+c-q‖ = ‖y-p‖)
    (ht : ‖A t+c-q‖ = ‖t-p‖) :
    inner ℝ (q-(A y+c)) (A (t-y)) = inner ℝ (p-y) (t-y) := by
  have hy2 := congrArg (fun a : ℝ ↦ a^2) hy
  have ht2 := congrArg (fun a : ℝ ↦ a^2) ht
  rw [show A t+c-q = (A y+c-q)+A (t-y) by rw [map_sub]; abel,
    show t-p = (y-p)+(t-y) by abel, norm_add_sq_real, norm_add_sq_real,
    A.norm_map] at ht2
  rw [show q-(A y+c) = -(A y+c-q) by abel,
    show p-y = -(y-p) by abel, inner_neg_left, inner_neg_left]
  linarith

/-- On one affine isometric piece, the squared contact defect is affine.
This is the pointwise derivative identity for the squared-density estimate. -/
theorem affine_contact_defect_deriv (A : E →ₗᵢ[ℝ] F) (p x : E) (c q : F) :
    let g : E → ℝ := fun t ↦ ‖t-p‖^2-‖A t+c-q‖^2
    ∃ L : E →L[ℝ] ℝ, HasFDerivAt g L x ∧
      L (x-p) = g x+‖A p+c-q‖^2 := by
  intro g
  let L : E →L[ℝ] ℝ := (-2:ℝ) • (innerSL ℝ (A p+c-q)).comp A.toContinuousLinearMap
  have heq : ∀ t : E, g t = L (t-p)-‖A p+c-q‖^2 := by
    intro t
    change ‖t-p‖^2-‖A t+c-q‖^2 =
      -2*inner ℝ (A p+c-q) (A (t-p))-‖A p+c-q‖^2
    rw [show A t+c-q = A (t-p)+(A p+c-q) by rw [map_sub]; abel,
      norm_add_sq_real,A.norm_map,real_inner_comm (A (t-p)) (A p+c-q)]
    ring
  refine ⟨L, ?_, ?_⟩
  · have h : HasFDerivAt (fun t ↦ L t - (L p+‖A p+c-q‖^2)) L x :=
      (L.hasFDerivAt (x := x)).sub_const _
    convert h using 1
    ext t
    rw [heq,map_sub]
    ring
  · rw [heq]
    ring

/-- An isometric continuation produced by (20) on a contact frame agrees on
the entire rigid affine piece. The equality is tested on generating marked
directions, so no triangulation or subdivision by active cones is needed. -/
theorem affine_piece_join_agrees
    {ι : Type*} [Fintype ι]
    (H : Submodule ℝ E) (V : H →ₗᵢ[ℝ] F)
    (A : E →ₗᵢ[ℝ] F)
    (Dinv : H →ₗ[ℝ] H)
    (y t : E) (c : F) (p : ι → E) (q : ι → F) (v : ι → H)
    (hv : ∀ i, (v i : E) = p i-y)
    (hV : ∀ i, V (v i) = q i-(A y+c))
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (hy : ∀ i, ‖A y+c-q i‖ = ‖y-p i‖)
    (ht : ∀ i, ‖A t+c-q i‖ = ‖t-p i‖) :
    let K : H →ₗ[ℝ] F := V.toLinearMap - A.toLinearMap ∘ₗ H.subtype
    let Astar : E →ₗ[ℝ] F := (LinearMap.id - K ∘ₗ Dinv ∘ₗ K.adjoint) ∘ₗ A.toLinearMap
    Astar (t-y) = A (t-y) := by
  intro K Astar
  have hzero : K.adjoint (A (t-y)) = 0 := by
    apply ext_inner_left ℝ
    intro w
    have hw : w ∈ Submodule.span ℝ (Set.range v) := by rw [hspan]; trivial
    rw [inner_zero_right]
    induction hw using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      rw [LinearMap.adjoint_inner_right]
      change inner ℝ (V (v i)- A (v i : E)) (A (t-y)) = 0
      rw [inner_sub_left,hV,hv,A.inner_map_map]
      linarith [same_piece_contact_linear A y t (p i) c (q i) (hy i) (ht i)]
    | zero => simp
    | add a b ha hb ia ib => rw [inner_add_left,ia,ib,add_zero]
    | smul a b hb ih => rw [inner_smul_left,ih,mul_zero]
  change A (t-y) - K (Dinv (K.adjoint (A (t-y)))) = A (t-y)
  rw [hzero,map_zero,map_zero,sub_zero]

/-- A single explicit isometry realizes every join with a fixed exterior
affine formula and a fixed active support, including zero exterior mass. -/
theorem affine_piece_join_isometry
    {ι : Type*} [Fintype ι]
    (H : Submodule ℝ E) (V : H →ₗᵢ[ℝ] F)
    (A : E →ₗᵢ[ℝ] F)
    (Dinv : H →ₗ[ℝ] H)
    (hD_left : Dinv ∘ₗ (LinearMap.id - V.toLinearMap.adjoint ∘ₗ A.toLinearMap ∘ₗ H.subtype) = LinearMap.id)
    (hD_right : (LinearMap.id - V.toLinearMap.adjoint ∘ₗ A.toLinearMap ∘ₗ H.subtype) ∘ₗ Dinv = LinearMap.id)
    (y : E) (c : F) (p : ι → E) (q : ι → F) (v : ι → H)
    (hv : ∀ i, (v i : E) = p i-y)
    (hV : ∀ i, V (v i) = q i-(A y+c))
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (hy : ∀ i, ‖A y+c-q i‖ = ‖y-p i‖) :
    ∃ P : E →ᵃ[ℝ] F, Isometry P ∧
      (∀ i, P (p i) = q i) ∧
      (∀ t, (∀ i, ‖A t+c-q i‖ = ‖t-p i‖) → P t = A t+c) ∧
      ∀ t r (w : ι → ℝ), (∀ i, ‖A t+c-q i‖ = ‖t-p i‖) →
        r+∑ i,w i = 1 →
        P (r • t+∑ i,w i • p i) = r • (A t+c)+∑ i,w i • q i := by
  let K : H →ₗ[ℝ] F := V.toLinearMap - A.toLinearMap ∘ₗ H.subtype
  let Astar : E →ₗ[ℝ] F := (LinearMap.id - K ∘ₗ Dinv ∘ₗ K.adjoint) ∘ₗ A.toLinearMap
  obtain ⟨hnorm,hL⟩ := join_isometry_formula H.subtypeₗᵢ V A Dinv hD_left hD_right
  change (∀ x : E, ‖Astar x‖ = ‖x‖) at hnorm
  change Astar ∘ₗ H.subtype = V.toLinearMap at hL
  let P : E →ᵃ[ℝ] F := ⟨fun x ↦ Astar (x-y)+(A y+c),Astar, by
    intro p u
    simp only [vadd_eq_add]
    rw [show u+p-y = u+(p-y) by abel, map_add]
    abel⟩
  have hPf : ∀ x, P x = Astar (x-y)+(A y+c) := fun _ ↦ rfl
  have hp : ∀ i, P (p i) = q i := by
    intro i
    rw [hPf,← hv i]
    have hh := LinearMap.congr_fun hL (v i)
    change Astar (v i : E) = V (v i) at hh
    rw [hh,hV]; abel
  have ht : ∀ t, (∀ i, ‖A t+c-q i‖ = ‖t-p i‖) → P t = A t+c := by
    intro t ht
    rw [hPf]
    have hh := affine_piece_join_agrees H V A Dinv y t c p q v hv hV hspan hy ht
    change Astar (t-y) = A (t-y) at hh
    rw [hh,map_sub]; abel
  refine ⟨P,Isometry.of_dist_eq ?_,hp,ht,?_⟩
  · intro x z
    rw [dist_eq_norm,dist_eq_norm,hPf,hPf,show
      Astar (x-y)+(A y+c)-(Astar (z-y)+(A y+c)) = Astar (x-z) by
        rw [map_sub,map_sub,map_sub]; abel, hnorm]
  · intro t r w hcontact hsum
    let vv : Option ι → E := fun i ↦ i.elim t p
    let ww : Option ι → ℝ := fun i ↦ i.elim r w
    have hw : ∑ i,ww i = 1 := by rw [Fintype.sum_option]; exact hsum
    have he := Finset.map_affineCombination (s := Finset.univ) vv ww hw P
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw,
      Finset.affineCombination_eq_linear_combination _ _ _ hw] at he
    simpa [Fintype.sum_option,vv,ww,Function.comp_def,ht t hcontact,hp] using he

end Affine
end PL
