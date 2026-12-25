module

public import JoinedSlope
public import JoinedFaceCommit
public import PieceSecant

@[expose] public section

noncomputable section
open Set
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι]

/-- An affine formula which is correct on the exterior argument and all
positively weighted marks is correct on the whole join. -/
theorem MarkedJoin.affine_eval {p : ι → E} {q : ι → F} {U : E → F}
    (J : MarkedJoin p q U) (B : E →ᵃ[ℝ] F)
    (hU : B J.y = U J.y)
    (hq : ∀ i, 0 < J.weight (some i) → B (p i) = q i) :
    B J.point = J.image := by
  have h := Finset.map_affineCombination (s := Finset.univ) J.source J.weight J.total B
  rw [Finset.affineCombination_eq_linear_combination _ _ _ J.total,
    Finset.affineCombination_eq_linear_combination _ _ _ J.total] at h
  change B (∑ i,J.weight i • J.source i) = ∑ i,J.weight i • J.target i
  rw [h]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hpos : 0 < J.weight i
  · cases i with
    | none => simp [MarkedJoin.source,MarkedJoin.target,hU,Function.comp_def]
    | some i => simp [MarkedJoin.source,MarkedJoin.target,hq i hpos,Function.comp_def]
  · have hz : J.weight i = 0 := le_antisymm (le_of_not_gt hpos) (J.nonneg i)
    simp [hz]

/-- Eq. (22) combined with the explicit correction gives the affine
extension with controlled slope, rather than merely an unspecified
isometric extension. It applies simultaneously to the entire common
active list and all exterior points of the same affine piece. -/
theorem affine_piece_join_controlled
    (H : Submodule ℝ E) (V : H →ₗᵢ[ℝ] F) (A J : E →ₗᵢ[ℝ] F)
    (Dinv : H →ₗ[ℝ] H)
    (hDleft : Dinv ∘ₗ (LinearMap.id-V.toLinearMap.adjoint ∘ₗ A.toLinearMap ∘ₗ H.subtype) = LinearMap.id)
    (hDright : (LinearMap.id-V.toLinearMap.adjoint ∘ₗ A.toLinearMap ∘ₗ H.subtype) ∘ₗ Dinv = LinearMap.id)
    (y : E) (c : F) (p : ι → E) (q : ι → F) (v : ι → H)
    (hv : ∀ i, (v i : E) = p i-y) (hV : ∀ i, V (v i) = q i-(A y+c))
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (hcontact : ∀ i, ‖A y+c-q i‖ = ‖y-p i‖)
    (ε : ℝ)
    (hslope : let K : H →ₗ[ℝ] F := V.toLinearMap-A.toLinearMap ∘ₗ H.subtype
      let B := (LinearMap.id-K ∘ₗ Dinv ∘ₗ K.adjoint) ∘ₗ A.toLinearMap
      ∀ x, ‖B x-J x‖ ≤ ε*‖x‖) :
    ∃ B : E →ᵃ[ℝ] F, Isometry B ∧
      (∀ x, ‖B.linear x-J x‖ ≤ ε*‖x‖) ∧
      (∀ i, B (p i) = q i) ∧
      ∀ t, (∀ i, ‖A t+c-q i‖ = ‖t-p i‖) → B t = A t+c := by
  let K : H →ₗ[ℝ] F := V.toLinearMap-A.toLinearMap ∘ₗ H.subtype
  let L := (LinearMap.id-K ∘ₗ Dinv ∘ₗ K.adjoint) ∘ₗ A.toLinearMap
  obtain ⟨hLnorm,hLV⟩ := join_isometry_formula H.subtypeₗᵢ V A Dinv hDleft hDright
  change (∀ x : E, ‖L x‖ = ‖x‖) at hLnorm
  change L ∘ₗ H.subtype = V.toLinearMap at hLV
  let B : E →ᵃ[ℝ] F := ⟨fun x => L (x-y)+(A y+c),L,by
    intro p u
    simp only [vadd_eq_add]
    rw [show u+p-y = u+(p-y) by abel,map_add]; abel⟩
  have hB (x : E) : B x = L (x-y)+(A y+c) := rfl
  refine ⟨B,Isometry.of_dist_eq ?_,hslope,?_,?_⟩
  · intro x z
    rw [dist_eq_norm,dist_eq_norm,hB,hB,show
      L (x-y)+(A y+c)-(L (z-y)+(A y+c)) = L (x-z) by
        simp only [map_sub]; abel,hLnorm]
  · intro i
    rw [hB,← hv i]
    have h := LinearMap.congr_fun hLV (v i)
    change L (v i : E) = V (v i) at h
    rw [h,hV]; abel
  · intro t ht
    rw [hB]
    have h := affine_piece_join_agrees H V A Dinv y t c p q v hv hV hspan hcontact ht
    change L (t-y) = A (t-y) at h
    rw [h,map_sub]; abel

/-- A finite collection of not necessarily closed classes of actual join
representations suffices for the lower secant estimate. For every class
encountered along the comparing segment one may choose its controlled
affine extension using any one actual representation of that segment.
No coherence of the extensions outside the segment is needed. -/
theorem joined_secant_of_controlled_classes
    {α : Type*} [Fintype α]
    (p : ι → E) (q : ι → F) (U P : E → F)
    (D : Set E) (hD : IsClosed D) (hc : Convex ℝ D) (hP : ContinuousOn P D)
    (Q : α → Set E)
    (hrep : ∀ x ∈ D, ∃ I : MarkedJoin p q U,
      I.y ∈ ⋃ a,Q a ∧ I.point = x ∧ I.image = P x)
    (J : E →ₗᵢ[ℝ] F) (ε : ℝ) (hε : 0 < ε)
    (hclass : ∀ a (I : MarkedJoin p q U), I.y ∈ Q a → I.point ∈ D →
      ∃ B : E →ᵃ[ℝ] F,
        (∀ v, ‖B.linear v-J v‖ ≤ ε*‖v‖) ∧
        ∀ K : MarkedJoin p q U, K.y ∈ Q a →
          (∀ i, 0 < I.weight (some i) ↔ 0 < K.weight (some i)) →
          B K.point = K.image) :
    ∀ x ∈ D, ∀ y ∈ D, (1-ε)*‖x-y‖ ≤ ‖P x-P y‖ := by
  classical
  let support (I : MarkedJoin p q U) : Finset ι := Finset.univ.filter
    (fun i => 0 < I.weight (some i))
  let C (a : α × Finset ι) : Set E := {x ∈ D | ∃ I : MarkedJoin p q U,
    I.y ∈ Q a.1 ∧ I.point = x ∧ I.image = P x ∧ support I = a.2}
  have hchoose (a : α × Finset ι) : ∃ B : E →ᵃ[ℝ] F,
      (∀ v, ‖B.linear v-J v‖ ≤ ε*‖v‖) ∧ EqOn P B (C a) := by
    by_cases hne : (C a).Nonempty
    · obtain ⟨x,hx,I,hIQ,hIx,hIP,hIs⟩ := hne
      obtain ⟨B,hB,hr⟩ := hclass a.1 I hIQ (hIx ▸ hx)
      refine ⟨B,hB,?_⟩
      rintro z ⟨hz,K,hKQ,rfl,hKP,hKs⟩
      rw [← hKP]
      symm
      apply hr K hKQ
      intro i
      have hh : i ∈ support I ↔ i ∈ support K := by rw [hIs,hKs]
      simpa [support] using hh
    · let B : E →ᵃ[ℝ] F := J.toLinearMap.toAffineMap
      exact ⟨B,fun v => by change ‖J v-J v‖ ≤ _; simp; positivity,fun x hx => (hne ⟨x,hx⟩).elim⟩
  choose B hB hBC using hchoose
  let e := Fintype.equivFin (α × Finset ι)
  let C' (i : Fin (Fintype.card (α × Finset ι))) : Set E :=
    {x ∈ D | P x = B (e.symm i) x}
  have hcov : D ⊆ ⋃ i,C' i := by
    intro x hx
    obtain ⟨I,hI,rfl,hIP⟩ := hrep x hx
    obtain ⟨a,ha⟩ := mem_iUnion.mp hI
    exact mem_iUnion.mpr ⟨e (a,support I),hx,by
      simpa using hBC (a,support I) ⟨hx,I,ha,rfl,hIP,rfl⟩⟩
  let L (i : Fin (Fintype.card (α × Finset ι))) : E →L[ℝ] F :=
    (B (e.symm i)).linear.toContinuousLinearMap
  let b (i : Fin (Fintype.card (α × Finset ι))) := B (e.symm i) 0
  have hCclosed (i) : IsClosed (C' i) :=
    hD.isClosed_eq hP (B (e.symm i)).continuous_of_finiteDimensional.continuousOn
  have hformula (i) (x) (hx : x ∈ C' i ∩ D) : P x = L i x+b i := by
    rw [hx.1.2]
    have hh := (B (e.symm i)).map_vadd (0:E) x
    change B (e.symm i) (x+0) = (B (e.symm i)).linear x+B (e.symm i) 0 at hh
    simpa [L,b] using hh
  have hbound (i) : ‖L i-J.toContinuousLinearMap‖ ≤ ε := by
    apply ContinuousLinearMap.opNorm_le_bound _ hε.le
    exact hB (e.symm i)
  exact piecewiseAffine_secant_lower D hc P hP C' hCclosed hcov L b hformula
    J.toContinuousLinearMap J.norm_map ε hε (fun i _ => hbound i)

end PL
