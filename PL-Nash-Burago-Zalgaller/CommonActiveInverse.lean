module

public import OldActiveNormalization
public import ActiveFrame

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped BigOperators
namespace PL.OldActiveConfig
variable {n N : ℕ} {X : Polyhedron n} {axis : Option (Finset (PL.𝔼 X.m))}
    {st : SkeletonState X N axis} {σ : X.K.faces}
    {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The inverse of a rigid finite old contact configuration extends to
a linear map in homogeneous coordinates, with no independence assumption
on the marks. This inverse is in intrinsic chart coordinates. -/
theorem exists_inverse_chart (G : OldActiveConfig st σ ι) :
    ∃ B : HomTarget N →L[ℝ] PL.𝔼 n,
      ∀ i, B (homLift (G.q i)) = X.chart σ (G.p i) := by
  classical
  let p : ι → PL.𝔼 n := fun i => X.chart σ (G.p i) - X.chart σ G.y.val
  let q : ι → PL.𝔼 N := fun i => G.q i - G.Y
  have hn (i : ι) : ‖p i‖ = ‖q i‖ := by
    have h := G.mark_active i
    unfold contactDefect at h
    rw [dist_eq_norm,dist_eq_norm] at h
    change 1/2*(‖G.Y-G.q i‖^2-‖X.chart σ G.y.val-X.chart σ (G.p i)‖^2)=0 at h
    rw [norm_sub_rev G.Y (G.q i),norm_sub_rev (X.chart σ G.y.val) (X.chart σ (G.p i))] at h
    change 1/2*(‖q i‖^2-‖p i‖^2)=0 at h
    nlinarith [norm_nonneg (q i),norm_nonneg (p i)]
  let I := Finset.univ.filter (fun i : Fin st.numMarks =>
      (st.marks i).p ∈ simplex σ.val ∧
      contactDefect X σ (st.extMap σ) (st.marks i) (X.chart σ G.y.val) = 0)
  have hI (i : ι) : G.idx i ∈ I := by simp [I,G.mark_face i,G.mark_active i]
  have hd (i j : ι) : ‖p i-p j‖ = ‖q i-q j‖ := by
    obtain ⟨_,_,_,_,h⟩ := st.active_in_processed_face σ G.unprocessed _ G.y_adm ⟨G.idx i,hI i⟩
    dsimp [p,q]
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    simpa [OldActiveConfig.p,OldActiveConfig.q,dist_eq_norm] using (h _ (hI i) _ (hI j)).symm
  let A := Submodule.span ℝ (range p)
  obtain ⟨V,hV⟩ := exists_isometry_on_span_of_dist p q hn hd
  let L : A →ₗᵢ[ℝ] PL.𝔼 n := A.subtypeₗᵢ
  obtain ⟨B,hB⟩ := exists_homogeneous_inverse L V (homProj N) (homMass N)
    (X.chart σ G.y.val) G.Y
  refine ⟨B,fun i => ?_⟩
  let z : A := ⟨p i,Submodule.subset_span ⟨i,rfl⟩⟩
  have hv : V z = q i := hV i
  have hq : homProj N (homLift (G.q i)) = G.Y + V z := by
    rw [hv]
    change G.q i = G.Y + (G.q i-G.Y)
    abel
  rw [hB _ z rfl hq]
  change X.chart σ G.y.val + (X.chart σ (G.p i)-X.chart σ G.y.val) = _
  abel

/-- A single inverse works for both lists when the limiting exterior
point is the same. The lists themselves need not be identical. -/
theorem exists_common_inverse_chart (G : OldActiveConfig st σ ι)
    (H : OldActiveConfig st σ κ) (he : G.y = H.y) :
    ∃ B : HomTarget N →L[ℝ] PL.𝔼 n,
      (∀ i,B (homLift (G.q i)) = X.chart σ (G.p i)) ∧
      (∀ j,B (homLift (H.q j)) = X.chart σ (H.p j)) := by
  let K : OldActiveConfig st σ (Sum ι κ) := {
    unprocessed := G.unprocessed
    y := G.y
    y_face := G.y_face
    y_adm := G.y_adm
    idx := Sum.elim G.idx H.idx
    mark_face := fun i => by cases i with
      | inl i => exact G.mark_face i
      | inr j => exact H.mark_face j
    mark_active := fun i => by cases i with
      | inl i => exact G.mark_active i
      | inr j => rw [he]; exact H.mark_active j }
  obtain ⟨B,hB⟩ := K.exists_inverse_chart
  exact ⟨B,fun i => hB (.inl i),fun j => hB (.inr j)⟩

/-- The first normalized source displacement in (56) tends to zero.
The only limiting data are the common exterior point, the ratio of
masses, and the two fixed active lists. Individual ratios of old
coefficients need not be bounded. -/
theorem grouped_chart_normalization (G : OldActiveConfig st σ ι)
    (H : OldActiveConfig st σ κ) (hext : G.y = H.y)
    (y z : ℕ → PL.𝔼 n) (Y Z : ℕ → PL.𝔼 N)
    (ρ s : ℕ → ℝ) (a : ℕ → ι → ℝ) (b : ℕ → κ → ℝ)
    (hy : Tendsto y atTop (𝓝 (X.chart σ G.y.val)))
    (hz : Tendsto z atTop (𝓝 (X.chart σ G.y.val)))
    (hY : Tendsto Y atTop (𝓝 G.Y)) (hZ : Tendsto Z atTop (𝓝 G.Y))
    (ht : Tendsto (fun n => s n / ρ n) atTop (𝓝 1))
    (hpos : ∀ n, 0 < ρ n)
    (hva : ∀ n, JoinSide.Valid (ρ n) (a n)) (hvb : ∀ n, JoinSide.Valid (s n) (b n))
    (he : ∀ n, ρ n • Y n + ∑ i, a n i • G.q i =
      s n • Z n + ∑ j, b n j • H.q j) :
    Tendsto (fun n => (ρ n)⁻¹ •
      ((ρ n • y n + ∑ i, a n i • X.chart σ (G.p i)) -
        (s n • z n + ∑ j, b n j • X.chart σ (H.p j)))) atTop (𝓝 0) := by
  obtain ⟨B,hB,hB'⟩ := G.exists_common_inverse_chart H hext
  apply grouped_source_normalization _ _ _ _ B hB hB' y z (homLift ∘ Y) (homLift ∘ Z)
    _ _ _ _ _ _ hy hz
    (homLift_continuous.continuousAt.tendsto.comp hY)
    (homLift_continuous.continuousAt.tendsto.comp hZ) ht hpos
  intro n
  change ρ n • homLift (Y n) + ∑ i,a n i • homLift (G.q i) =
    s n • homLift (Z n) + ∑ i,b n i • homLift (H.q i)
  rw [← homLift_sum _ _ _ _ (hva n),← homLift_sum _ _ _ _ (hvb n),he n]


end PL.OldActiveConfig
