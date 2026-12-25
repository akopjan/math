module

public import FaceStepBase

@[expose] public section

open Set Topology

namespace PL

/-- Final assembly from a family of geometrically constructed maps.
The fixed-cover hypothesis is the part still to be established by the
skeleton construction of §§8–12. This theorem is NOT the Comparator target. -/
theorem approximation_of_common_cover {n N : ℕ} (X : Polyhedron n)
    (f₀ : C(X, PL.𝔼 N)) {ι : Type*} (U : ι → Set X)
    (hopen : ∀ i, IsOpen (U i)) (hcover : (univ : Set X) ⊆ ⋃ i, U i)
    (hconstruct : ∀ η : ℝ, 0 < η → ∃ f : C(X, PL.𝔼 N),
      ‖f-f₀‖ < η ∧ X.PiecewiseAffine Isometry f ∧
      ∀ i, (U i).InjOn f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C(X, PL.𝔼 N), ‖f-f₀‖ < ε ∧ X.PiecewiseAffine Isometry f ∧
      IsLocallyInjective f ∧ (IsEmbedding f₀ → IsEmbedding f) := by
  by_cases he : IsEmbedding f₀
  · obtain ⟨δ,hδ,hδ'⟩ := embedding_of_close_cover U hopen hcover
      f₀ f₀.continuous he.injective
    obtain ⟨f,hf,hiso,hinj⟩ := hconstruct (min ε δ) (lt_min hε hδ)
    have hc : ∀ x, dist (f x) (f₀ x) < δ := by
      intro x
      have hx := (f-f₀).norm_coe_le_norm x
      change ‖f x-f₀ x‖ ≤ ‖f-f₀‖ at hx
      rw [dist_eq_norm]
      exact hx.trans_lt (hf.trans_le (min_le_right _ _))
    exact ⟨f,hf.trans_le (min_le_left _ _),hiso,
      local_injection_of_cover U hopen hcover f hinj,
      fun _ => hδ' f f.continuous hc hinj⟩
  · obtain ⟨f,hf,hiso,hinj⟩ := hconstruct ε hε
    exact ⟨f,hf,hiso,local_injection_of_cover U hopen hcover f hinj,
      fun h => (he h).elim⟩

/-- Finite induction over all faces of `X.K` with §13 backward tolerance selection:
mark bounds propagate forward via `markStepBound : ℕ → ℕ`, while differential tolerances
`η_in` are pulled backward from the terminal target `η_out = 1 / 20` to the base state `S = ∅`. -/
theorem skeleton_induction_complete {n N : ℕ} (X : Polyhedron n)
    (markStepBound : ℕ → ℕ)
    (hstep : ∀ (m_in : ℕ) (η_out : ℝ), 0 < η_out →
      ∃ (η_in : ℝ), 0 < η_in ∧
        ∀ (st : SkeletonState X N) (τ : Finset (PL.𝔼 X.m)),
          st.maxActiveMarks ≤ m_in → st.η₀ ≤ η_in →
          τ ∈ X.K.faces → τ ∉ st.S →
          (∀ η : Finset (PL.𝔼 X.m), η ⊂ τ → η ∈ X.K.faces → η ∈ st.S) →
          ∀ (tol : ℝ), 0 < tol →
            ∃ st' : SkeletonState X N,
              st'.S = insert τ st.S ∧
              st'.maxActiveMarks ≤ markStepBound m_in ∧
              st'.η₀ ≤ η_out ∧
              ‖st'.P - st.P‖ < tol ∧
              (IsEmbedding st.P → IsEmbedding st'.P))
    (st₀ : ∀ (η : ℝ), 0 < η → SkeletonState X N)
    (hst₀_S : ∀ η hη, (st₀ η hη).S = ∅)
    (hst₀_m : ∀ η hη, (st₀ η hη).maxActiveMarks = 0)
    (hst₀_η : ∀ η hη, (st₀ η hη).η₀ = η)
    (hst₀_P : ∀ η₁ hη₁ η₂ hη₂, (st₀ η₁ hη₁).P = (st₀ η₂ hη₂).P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ st : SkeletonState X N,
      (∀ σ : X.K.faces, σ.val ∈ st.S) ∧
      ‖st.P - (st₀ 1 zero_lt_one).P‖ < ε ∧
      (IsEmbedding (st₀ 1 zero_lt_one).P → IsEmbedding st.P) := by
  classical
  let allFaces : Finset (Finset (PL.𝔼 X.m)) := X.finite.toFinset
  have hall_mem : ∀ σ, σ ∈ allFaces ↔ σ ∈ X.K.faces := fun σ ↦ X.finite.mem_toFinset
  suffices h : ∀ (k m_in : ℕ) (η_out : ℝ), 0 < η_out →
      ∃ (η_in : ℝ), 0 < η_in ∧
        ∀ (st : SkeletonState X N),
          (allFaces \ st.S).card = k →
          st.maxActiveMarks ≤ m_in →
          st.η₀ ≤ η_in →
          ∀ {δ : ℝ}, 0 < δ →
            ∃ st' : SkeletonState X N,
              (∀ σ : X.K.faces, σ.val ∈ st'.S) ∧
              st'.η₀ ≤ η_out ∧
              ‖st'.P - st.P‖ < δ ∧
              (IsEmbedding st.P → IsEmbedding st'.P) by
    obtain ⟨η_in, hη_in, hrun⟩ := h allFaces.card 0 (1 / 20) (by norm_num)
    let base := st₀ η_in hη_in
    have hcard : (allFaces \ base.S).card = allFaces.card := by simp [base, hst₀_S]
    obtain ⟨st, hall, _, hdist, hemb⟩ :=
      hrun base hcard (by simp [base, hst₀_m]) (by simp [base, hst₀_η]) hε
    rw [hst₀_P η_in hη_in 1 zero_lt_one] at hdist hemb
    exact ⟨st, hall, hdist, hemb⟩
  intro k
  induction k with
  | zero =>
    intro _ η_out hη_out
    refine ⟨η_out, hη_out, fun st hk _ hη δ hδ ↦ ⟨st, fun σ ↦ ?_, hη, by simp [hδ], id⟩⟩
    have hempty : allFaces \ st.S = ∅ := Finset.card_eq_zero.mp hk
    by_contra hnot
    have hmem : σ.val ∈ allFaces \ st.S :=
      Finset.mem_sdiff.mpr ⟨(hall_mem σ.val).mpr σ.2, hnot⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty _ hmem
  | succ k ih =>
    intro m_in η_out hη_out
    obtain ⟨η_mid, hη_mid, hrun_tail⟩ := ih (markStepBound m_in) η_out hη_out
    obtain ⟨η_in, hη_in, hrun_step⟩ := hstep m_in η_mid hη_mid
    refine ⟨η_in, hη_in, fun st hk hm hη δ hδ ↦ ?_⟩
    have hne : (allFaces \ st.S).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨τ, hτ_sdiff, hτ_min⟩ := (allFaces \ st.S).exists_min_image Finset.card hne
    have hτ_face : τ ∈ X.K.faces := (hall_mem τ).mp (Finset.mem_sdiff.mp hτ_sdiff).1
    have hτ_notS : τ ∉ st.S := (Finset.mem_sdiff.mp hτ_sdiff).2
    have hτ_bdry : ∀ η : Finset (PL.𝔼 X.m), η ⊂ τ → η ∈ X.K.faces → η ∈ st.S := by
      intro η hη_sub hη_face
      by_contra hη_notS
      have hη_sdiff : η ∈ allFaces \ st.S :=
        Finset.mem_sdiff.mpr ⟨(hall_mem η).mpr hη_face, hη_notS⟩
      have hcard_le : τ.card ≤ η.card := hτ_min η hη_sdiff
      have hcard_lt : η.card < τ.card := Finset.card_lt_card hη_sub
      omega
    obtain ⟨st₁, hst₁_S, hst₁_m, hst₁_η, hst₁_dist, hst₁_emb⟩ :=
      hrun_step st τ hm hη hτ_face hτ_notS hτ_bdry (δ / 2) (by linarith)
    have hcard₁ : (allFaces \ st₁.S).card = k := by
      rw [hst₁_S]
      have hsdiff : allFaces \ insert τ st.S = (allFaces \ st.S).erase τ := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
      rw [hsdiff, Finset.card_erase_of_mem hτ_sdiff, hk]
      omega
    obtain ⟨st₂, hst₂_all, hst₂_η, hst₂_dist, hst₂_emb⟩ :=
      hrun_tail st₁ hcard₁ hst₁_m hst₁_η (by linarith : 0 < δ / 2)
    refine ⟨st₂, hst₂_all, hst₂_η, ?_, fun h ↦ hst₂_emb (hst₁_emb h)⟩
    calc ‖st₂.P - st.P‖
        = ‖(st₂.P - st₁.P) + (st₁.P - st.P)‖ := by congr 1; abel
      _ ≤ ‖st₂.P - st₁.P‖ + ‖st₁.P - st.P‖ := norm_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add hst₂_dist hst₁_dist
      _ = δ := by ring

/-- Complete §13 assembly of `PL.isometric_approximation` from the single-face
skeleton transition step with backward tolerance selection on refined polyhedra. -/
theorem isometric_approximation_of_face_step {n N : ℕ} (hcodim : n < N)
    (X : Polyhedron n) (f₀ : C(X, PL.𝔼 N))
    (hshort : X.PiecewiseAffine (LipschitzWith 1) f₀)
    (himm : IsLocallyInjective f₀)
    {ε : ℝ} (hε : 0 < ε)
    (markStepBound : ℕ → ℕ)
    (hstep : ∀ (m_in : ℕ) (η_out : ℝ), 0 < η_out →
      ∃ (η_in : ℝ), 0 < η_in ∧
        ∀ (X' : Polyhedron n) (st : SkeletonState X' N) (τ : Finset (PL.𝔼 X'.m)),
          st.maxActiveMarks ≤ m_in → st.η₀ ≤ η_in →
          τ ∈ X'.K.faces → τ ∉ st.S →
          (∀ η : Finset (PL.𝔼 X'.m), η ⊂ τ → η ∈ X'.K.faces → η ∈ st.S) →
          ∀ (tol : ℝ), 0 < tol →
            ∃ st' : SkeletonState X' N,
              st'.S = insert τ st.S ∧
              st'.maxActiveMarks ≤ markStepBound m_in ∧
              st'.η₀ ≤ η_out ∧
              ‖st'.P - st.P‖ < tol ∧
              (IsEmbedding st.P → IsEmbedding st'.P)) :
    ∃ f : C(X, PL.𝔼 N), ‖f - f₀‖ < ε ∧
      X.PiecewiseAffine Isometry f ∧
      IsLocallyInjective f ∧
      (IsEmbedding f₀ → IsEmbedding f) := by
  obtain ⟨T, hTfin, hTsp, hTaff⟩ := hshort
  let parent : T.faces → X.K.faces := fun τ ↦ (hTaff τ.val τ.2).choose
  have hparent_sub : ∀ τ : T.faces, simplex τ.val ⊆ simplex (parent τ).val :=
    fun τ ↦ (hTaff τ.val τ.2).choose_spec.1
  let X' : Polyhedron n :=
    { m := X.m
      K := T
      finite := hTfin
      chart := fun τ ↦ X.chart (parent τ)
      faithful := fun τ ↦ (X.faithful (parent τ)).mono (hparent_sub τ)
      compatible := fun τ₁ τ₂ x hx y hy ↦
        X.compatible (parent τ₁) (parent τ₂) x
          ⟨hparent_sub τ₁ hx.1, hparent_sub τ₂ hx.2⟩
          y ⟨hparent_sub τ₁ hy.1, hparent_sub τ₂ hy.2⟩ }
  haveI : CompactSpace X' := Polyhedron.compactSpace X'
  let e : X' ≃ₜ X := Homeomorph.setCongr hTsp
  let f₀' : C(X', PL.𝔼 N) := f₀.comp e.toContinuousMap
  have hface : ∀ τ : X'.K.faces, ∃ A : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N, LipschitzWith 1 A ∧
      ∀ x : X', x.val ∈ simplex τ.val → f₀' x = A (X'.chart τ x.val) := by
    intro τ
    obtain ⟨A, hlip, hAeq⟩ := (hTaff τ.val τ.2).choose_spec.2
    refine ⟨A, hlip, fun x hx ↦ ?_⟩
    exact hAeq (e x) hx
  have himm' : IsLocallyInjective f₀' := by
    intro x
    obtain ⟨U, hUopen, hxU, hUinj⟩ := himm (e x)
    refine ⟨e ⁻¹' U, hUopen.preimage e.continuous, hxU, fun a ha b hb hab ↦ ?_⟩
    exact e.injective (hUinj ha hb hab)
  obtain ⟨δ, f₁', hδ0, hδ1, hdist1, hface1, himm1, hemb1⟩ :=
    homothety_strict_short X' f₀' hface himm' hε
  let st₀ : ∀ (η : ℝ), 0 < η → SkeletonState X' N := fun η hη ↦
    SkeletonState.base hcodim X' f₁' δ hδ0 (hδ1.trans (by norm_num)) hface1 himm1 η hη
  obtain ⟨st_end, hall, hdist2, hemb2⟩ :=
    skeleton_induction_complete X' markStepBound
      (fun m_in η_out hη_out ↦
        let ⟨η_in, hη_in, hrun⟩ := hstep m_in η_out hη_out
        ⟨η_in, hη_in, fun st τ ↦ hrun X' st τ⟩)
      st₀ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
      (by linarith : 0 < ε / 2)
  let f : C(X, PL.𝔼 N) := st_end.P.comp e.symm.toContinuousMap
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · have hnorm_eq : ‖f - f₀‖ = ‖st_end.P - f₀'‖ := by
      have hle1 : ‖f - f₀‖ ≤ ‖st_end.P - f₀'‖ := by
        rw [ContinuousMap.norm_le _ (norm_nonneg _)]
        intro x
        have hx := (st_end.P - f₀').norm_coe_le_norm (e.symm x)
        simpa [f, f₀', e] using hx
      have hle2 : ‖st_end.P - f₀'‖ ≤ ‖f - f₀‖ := by
        rw [ContinuousMap.norm_le _ (norm_nonneg _)]
        intro x
        have hx := (f - f₀).norm_coe_le_norm (e x)
        simpa [f, f₀', e] using hx
      exact le_antisymm hle1 hle2
    rw [hnorm_eq]
    calc ‖st_end.P - f₀'‖
        = ‖(st_end.P - (st₀ 1 zero_lt_one).P) + (f₁' - f₀')‖ := by
            congr 1; change _ = (st_end.P - f₁') + (f₁' - f₀'); abel
      _ ≤ ‖st_end.P - (st₀ 1 zero_lt_one).P‖ + ‖f₁' - f₀'‖ := norm_add_le _ _
      _ < ε / 2 + ε / 4 := add_lt_add hdist2 hdist1
      _ < ε := by linarith
  · have hiso' : X'.PiecewiseAffine Isometry st_end.P :=
      st_end.piecewiseAffine_isometry_of_all_processed hall
    obtain ⟨T', hT'fin, hT'sp, hT'aff⟩ := hiso'
    refine ⟨T', hT'fin, hT'sp.trans hTsp, fun η hη ↦ ?_⟩
    obtain ⟨τ, hητ, A, hAiso, hAeq⟩ := hT'aff η hη
    refine ⟨parent τ, hητ.trans (hparent_sub τ), A, hAiso, fun x hx ↦ ?_⟩
    exact hAeq (e.symm x) hx
  · intro x
    obtain ⟨U, hUopen, hxU, hUinj⟩ := st_end.P_locInj (e.symm x)
    refine ⟨e.symm ⁻¹' U, hUopen.preimage e.symm.continuous, hxU, fun a ha b hb hab ↦ ?_⟩
    exact e.symm.injective (hUinj ha hb hab)
  · intro hemb₀
    have hemb₀' : IsEmbedding f₀' := hemb₀.comp e.isEmbedding
    have hemb_end : IsEmbedding st_end.P := hemb2 (hemb1 hemb₀')
    exact hemb_end.comp e.symm.isEmbedding

end PL
