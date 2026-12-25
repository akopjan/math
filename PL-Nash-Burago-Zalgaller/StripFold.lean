module

public import StripPieces
public import JoinSecantTransfer

@[expose] public section

/-! The joined map near `t₀` is piecewise affine isometric with full-dimensional
convex pieces. The classes of joins which span a proper affine subspace are
null sets and can be omitted. -/

noncomputable section
open Set Metric Topology Filter MeasureTheory
open scoped BigOperators RealInnerProductSpace Classical
namespace PL
namespace ContactCenter
variable {n N : ℕ} {ι : Type} [Fintype ι] (Z : ContactCenter n N ι)

/-- Finite convex pieces of the joined map near `t₀`. The gap `c` does not
depend on the short map. -/
theorem exists_foldCover (hle : n ≤ N) {κ : ℝ} (hκ : 0 < κ) : ∃ c > 0, ∃ θ > 0,
    ∀ (U : PL.𝔼 n → PL.𝔼 N) (num : ℕ) (Q : Fin num → Set (PL.𝔼 n))
      (M : Fin num → (PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N)), (∀ a, Isometry (M a)) →
      (∀ a, ∀ y ∈ Q a, U y = M a y) → ∀ ρ : ℝ, ball Z.t₀ ρ ⊆ ⋃ a,Q a →
      (∀ a, (Q a ∩ ball Z.t₀ ρ).Nonempty → ∀ z ∈ Z.span, κ*‖z‖ ≤ ‖(M a).linear z-Z.V z‖) →
      ∀ (P : PL.𝔼 n → PL.𝔼 N) (ρ₁ : ℝ), 0 < ρ₁ → LipschitzOnWith 1 P (closedBall Z.t₀ ρ₁) →
      (∀ x ∈ closedBall Z.t₀ ρ₁, ∃ J : MarkedJoin Z.p Z.q U, J.y ∈ ball Z.t₀ ρ ∧ J.point = x ∧
        J.image = P x ∧ (∀ j, 0 < J.weight (some j) → Z.Act j) ∧
        ‖J.y-Z.t₀‖+‖U J.y-Z.z₀‖ ≤ θ) →
      ∃ f : FoldCover P (closedBall Z.t₀ ρ₁), (∀ i, Z.Act i → f.Gap c (Z.p i) (Z.q i)) ∧
        ∀ m, ∃ a, ∃ I : Finset ι, (∃ y ∈ Q a ∩ ball Z.t₀ ρ, ∀ i ∈ I, ‖U y-Z.q i‖ = ‖y-Z.p i‖) ∧
          ∀ B : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N, (∀ i ∈ I, B (Z.p i) = Z.q i) →
            (∀ y ∈ Q a ∩ ball Z.t₀ ρ, (∀ i ∈ I, ‖U y-Z.q i‖ = ‖y-Z.p i‖) → B y = U y) → f.B m = B := by
  obtain ⟨c,hc,θ,hθ,hgap⟩ := Z.exists_piece_gap hκ
  refine ⟨c,hc,θ,hθ,?_⟩
  intro U num Q M hM hUQ ρ hcov hinv P ρ₁ hρ₁ hP hrep
  let K := closedBall Z.t₀ ρ₁
  have hK : IsClosed K := isClosed_closedBall
  have hconv : Convex ℝ K := convex_closedBall _ _
  let supp (J : MarkedJoin Z.p Z.q U) : Finset ι := Finset.univ.filter fun i => 0 < J.weight (some i)
  have hsupp (J : MarkedJoin Z.p Z.q U) (j) : 0 < J.weight (some j) ↔ j ∈ supp J := by simp [supp]
  let D (a : Fin num × Finset ι) : Set (PL.𝔼 n) := {x ∈ K | ∃ J : MarkedJoin Z.p Z.q U,
    J.y ∈ Q a.1 ∩ ball Z.t₀ ρ ∧ supp J = a.2 ∧ J.point = x ∧ J.image = P x ∧
      (∀ j, 0 < J.weight (some j) → Z.Act j) ∧ ‖J.y-Z.t₀‖+‖U J.y-Z.z₀‖ ≤ θ}
  have hdist (a) : ∀ x ∈ D a, ∀ y ∈ D a, ‖P x-P y‖ = ‖x-y‖ := by
    rintro x ⟨hx,J,hJ,hsJ,rfl,hPx,_⟩ y ⟨hy,L,hL,hsL,rfl,hPy,_⟩
    rw [← hPx,← hPy]
    refine J.same_support_distance L (fun i => ?_) ?_
    · rw [hsupp,hsupp,hsJ,hsL]
    · rw [hUQ _ _ hJ.1,hUQ _ _ hL.1,← dist_eq_norm,← dist_eq_norm,(hM _).dist_eq]
  choose A hA hAeq using fun a => affine_isometry_of_isometric_set hle P (D a) (hdist a)
  let Good := {a : Fin num × Finset ι // affineSpan ℝ (D a) = ⊤}
  let e := Fintype.equivFin Good
  let C (m : Fin (Fintype.card Good)) : Set (PL.𝔼 n) := {x ∈ K | P x = A (e.symm m).val x}
  have hDC (a : Good) : D a.val ⊆ C (e a) := by
    intro x hx
    refine ⟨hx.1,?_⟩
    rw [Equiv.symm_apply_apply]; exact hAeq _ x hx
  have hCc (m) : IsClosed (C m) := hK.isClosed_eq hP.continuousOn
    (A _).continuous_of_finiteDimensional.continuousOn
  have hCv (m) : Convex ℝ (C m) := by
    apply convexHull_eq_self.mp
    apply Subset.antisymm _ (subset_convexHull ℝ _)
    intro x hx
    obtain ⟨κ,_,w,v,hn,ht,hv,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
    exact ⟨hconv.sum_mem (fun j _ => hn j) ht (fun j _ => (hv j).1),
      short_eq_affine_on_combination K hconv P hP (A _) (hA _) w v ht hn
        (fun j => (hv j).1) (fun j => (hv j).2)⟩
  have hfat (m) : (interior (C m)).Nonempty := by
    rw [(hCv m).interior_nonempty_iff_affineSpan_eq_top,eq_top_iff,← (e.symm m).property]
    have := hDC (e.symm m)
    rw [Equiv.apply_symm_apply] at this
    exact affineSpan_mono ℝ this
  have hcover : K ⊆ ⋃ m,C m := by
    by_contra hnot
    obtain ⟨x,hxK,hxW⟩ := not_subset.mp hnot
    have hW : IsClosed (⋃ m,C m) := isClosed_iUnion_of_finite hCc
    let O := ball Z.t₀ ρ₁ ∩ (⋃ m,C m)ᶜ
    have hO : IsOpen O := isOpen_ball.inter hW.isOpen_compl
    have hOn : O.Nonempty := by
      have h1 : x ∈ closure (ball Z.t₀ ρ₁) := by rw [closure_ball _ hρ₁.ne']; exact hxK
      obtain ⟨y,h2,h3⟩ := mem_closure_iff.mp h1 _ hW.isOpen_compl hxW
      exact ⟨y,h3,h2⟩
    have hnull : (Measure.addHaar : Measure (PL.𝔼 n)) O = 0 := by
      refine measure_mono_null (t := ⋃ a : {a : Fin num × Finset ι // affineSpan ℝ (D a) ≠ ⊤},
        (affineSpan ℝ (D a.val) : Set (PL.𝔼 n))) ?_ (measure_iUnion_null fun a =>
          Measure.addHaar_affineSubspace _ _ a.property)
      intro y hy
      have hyK : y ∈ K := ball_subset_closedBall hy.1
      obtain ⟨J,hJy,hJx,hJP,hJa,hJθ⟩ := hrep y hyK
      obtain ⟨a,ha⟩ := mem_iUnion.mp (hcov hJy)
      have hyD : y ∈ D (a,supp J) := ⟨hyK,J,⟨ha,hJy⟩,rfl,hJx,hJP,hJa,hJθ⟩
      have hbad : affineSpan ℝ (D (a,supp J)) ≠ ⊤ := fun h =>
        hy.2 (mem_iUnion.mpr ⟨_,hDC ⟨_,h⟩ hyD⟩)
      exact mem_iUnion.mpr ⟨⟨_,hbad⟩,subset_affineSpan ℝ _ hyD⟩
    exact (hO.measure_pos _ hOn).ne' hnull
  refine ⟨⟨_,C,fun m => A (e.symm m).val,hCc,hCv,hfat,fun m => sep_subset _ _,fun m => hA _,
    fun m x hx => hx.2,hcover⟩,?_,?_⟩
  swap
  · intro m
    set a := e.symm m with ha
    obtain ⟨x₀,hx₀⟩ : (D a.val).Nonempty := by
      by_contra h
      have h1 := a.property
      rw [not_nonempty_iff_eq_empty.mp h,AffineSubspace.span_empty] at h1
      exact AffineSubspace.bot_ne_top ℝ _ _ h1
    have hx₁ := hx₀
    obtain ⟨_,J₀,hJ₀,hs₀,_,_,_,_⟩ := hx₀
    refine ⟨a.val.1,a.val.2,⟨J₀.y,hJ₀,fun i hi => J₀.contact i ((hsupp _ _).mpr (by rw [hs₀]; exact hi))⟩,
      fun B hBp hBU => ?_⟩
    change A (e.symm m).val = B
    rw [← ha]
    refine AffineMap.ext_on a.property fun x hx => ?_
    rw [← hAeq a.val x hx]
    obtain ⟨_,J,hJ,hs,rfl,hJP,_,_⟩ := hx
    have h2 (i) : 0 < J.weight (some i) ↔ i ∈ a.val.2 := by rw [hsupp,hs]
    rw [← hJP]
    exact (J.affine_eval B (hBU J.y hJ fun i hi => J.contact i ((h2 i).mpr hi))
      fun i hi => hBp i ((h2 i).mp hi)).symm
  intro i hi m
  set a := e.symm m
  obtain ⟨x₀,hx₀⟩ : (D a.val).Nonempty := by
    by_contra h
    have h1 := a.property
    rw [not_nonempty_iff_eq_empty.mp h,AffineSubspace.span_empty] at h1
    exact AffineSubspace.bot_ne_top ℝ _ _ h1
  obtain ⟨_,J₀,hJ₀,hs₀,_,_,hact₀,_⟩ := hx₀
  refine hgap U (M a.val.1) (Q a.val.1) (hM _) (hUQ _) (hinv _ ⟨_,hJ₀⟩) a.val.2
    (fun j hj => hact₀ j ((hsupp _ _).mpr (by rw [hs₀]; exact hj))) (D a.val) (A a.val) a.property
    ?_ i hi
  intro x hx
  have hxA := hAeq a.val x hx
  obtain ⟨_,J,hJ,hs,hJx,hJP,_,hJθ⟩ := hx
  exact ⟨J,hJ.1,fun j => by rw [hsupp,hs],hJx,hJP.trans hxA,hJθ⟩

end ContactCenter
end PL