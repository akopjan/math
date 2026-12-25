module

public import MathlibImports
public import SimplicialRefinement
public import SkeletonState

@[expose] public section

/-!
# Polyhedral-to-Hyperplane Bridge (Module A)

Bridges finite covers of a compact convex domain by closed convex pieces on which
a continuous map `U` is affine isometric (such as the output of
`Lemma1.lemma1_flat_with_constraints`) to finite hyperplane arrangements compatible
with `SimplicialRefinement.piecewiseAffine_isometry_of_hyperplanes`.
-/

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Set Metric Topology

namespace PL

section HyperplaneSeparation

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two affine maps that agree on a nonempty open set are globally equal. -/
theorem affineMap_eq_of_eqOn_open {A₁ A₂ : E →ᵃ[ℝ] F} {U : Set E}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) (heq : EqOn A₁ A₂ U) :
    A₁ = A₂ := by
  obtain ⟨x₀, hx₀⟩ := hU_ne
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀
  ext x
  by_cases hx : x = x₀
  · subst hx; exact heq hx₀
  · have hnorm_pos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    let t : ℝ := (r / 2) / ‖x - x₀‖
    have ht_pos : 0 < t := div_pos (by linarith) hnorm_pos
    let y : E := x₀ + t • (x - x₀)
    have hy_ball : y ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : y - x₀ = t • (x - x₀) := by dsimp [y]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le]
      dsimp only [t]
      rw [div_mul_cancel₀ _ hnorm_pos.ne']
      linarith
    have hy_eq : A₁ y = A₂ y := heq (hball hy_ball)
    have hx₀_eq : A₁ x₀ = A₂ x₀ := heq hx₀
    have hlin : A₁.linear (t • (x - x₀)) = A₂.linear (t • (x - x₀)) := by
      have h1 : A₁ y = A₁.linear (t • (x - x₀)) + A₁ x₀ := by
        simpa [y, vadd_eq_add, add_comm] using A₁.map_vadd x₀ (t • (x - x₀))
      have h2 : A₂ y = A₂.linear (t • (x - x₀)) + A₂ x₀ := by
        simpa [y, vadd_eq_add, add_comm] using A₂.map_vadd x₀ (t • (x - x₀))
      rw [h1, h2, hx₀_eq] at hy_eq
      exact add_right_cancel hy_eq
    rw [map_smul, map_smul] at hlin
    have hlin' : A₁.linear (x - x₀) = A₂.linear (x - x₀) :=
      smul_right_injective F ht_pos.ne' hlin
    have h1 : A₁ x = A₁.linear (x - x₀) + A₁ x₀ := by
      have := A₁.map_vadd x₀ (x - x₀)
      simpa [vadd_eq_add] using this
    have h2 : A₂ x = A₂.linear (x - x₀) + A₂ x₀ := by
      have := A₂.map_vadd x₀ (x - x₀)
      simpa [vadd_eq_add] using this
    rw [h1, h2, hlin', hx₀_eq]

/-- If two convex sets `Q₁, Q₂ ⊆ E` have disjoint nonempty interiors, there exists a
nonconstant affine functional `h : E →ᵃ[ℝ] ℝ` with `h ≤ 0` on `Q₁` and `0 ≤ h` on `Q₂`,
and strictly `h < 0` on `interior Q₁`. -/
theorem exists_separating_affine_of_disjoint_interior
    {Q₁ Q₂ : Set E} (hQ₁_conv : Convex ℝ Q₁) (hQ₂_conv : Convex ℝ Q₂)
    (hQ₁_closed : IsClosed Q₁) (hQ₂_closed : IsClosed Q₂)
    (hQ₁_int : (interior Q₁).Nonempty) (hQ₂_int : (interior Q₂).Nonempty)
    (hdisj : Disjoint (interior Q₁) (interior Q₂)) :
    ∃ h : E →ᵃ[ℝ] ℝ,
      (∀ x ∈ Q₁, h x ≤ 0) ∧
      (∀ x ∈ interior Q₁, h x < 0) ∧
      (∀ x ∈ Q₂, 0 ≤ h x) := by
  obtain ⟨f, u, hlt, hle⟩ :=
    geometric_hahn_banach_open hQ₁_conv.interior isOpen_interior hQ₂_conv.interior hdisj
  let h : E →ᵃ[ℝ] ℝ :=
    { toFun := fun x ↦ f x - u
      linear := f.toLinearMap
      map_vadd' := fun x v ↦ by
        simp only [vadd_eq_add, ContinuousLinearMap.coe_coe, map_add]
        ring }
  have hQ₁_cl : Q₁ = closure (interior Q₁) := by
    rw [hQ₁_conv.closure_interior_eq_closure_of_nonempty_interior hQ₁_int, hQ₁_closed.closure_eq]
  have hQ₂_cl : Q₂ = closure (interior Q₂) := by
    rw [hQ₂_conv.closure_interior_eq_closure_of_nonempty_interior hQ₂_int, hQ₂_closed.closure_eq]
  refine ⟨h, ?_, ?_, ?_⟩
  · intro x hx
    rw [hQ₁_cl] at hx
    have hclosed : IsClosed {y : E | h y ≤ 0} :=
      isClosed_le (f.continuous.sub continuous_const) continuous_const
    have hsub : interior Q₁ ⊆ {y : E | h y ≤ 0} := fun y hy ↦ by
      show f y - u ≤ 0; linarith [hlt y hy]
    exact closure_minimal hsub hclosed hx
  · intro x hx
    show f x - u < 0; linarith [hlt x hx]
  · intro x hx
    rw [hQ₂_cl] at hx
    have hclosed : IsClosed {y : E | 0 ≤ h y} :=
      isClosed_le continuous_const (f.continuous.sub continuous_const)
    have hsub : interior Q₂ ⊆ {y : E | 0 ≤ h y} := fun y hy ↦ by
      show 0 ≤ f y - u; linarith [hle y hy]
    exact closure_minimal hsub hclosed hx

/-- A closed convex set `Q ⊆ E` with empty interior is contained in an affine hyperplane
`{x | h x = 0}` with `h.linear ≠ 0` (when `Nontrivial E`). -/
theorem exists_hyperplane_containing_of_empty_interior [Nontrivial E]
    {Q : Set E} (hQ_conv : Convex ℝ Q) (hQ_empty : interior Q = ∅) :
    ∃ h : E →ᵃ[ℝ] ℝ, h.linear ≠ 0 ∧ ∀ x ∈ Q, h x = 0 := by
  by_cases hne : Q.Nonempty
  · -- The affine span `affineSpan ℝ Q` must be a proper affine subspace of `E`;
    -- otherwise `Q` would contain a full-dimensional simplex and have nonempty interior.
    have hproper : affineSpan ℝ Q ≠ ⊤ := by
      intro htop
      have hne_int : (interior Q).Nonempty :=
        hQ_conv.interior_nonempty_iff_affineSpan_eq_top.mpr htop
      rw [hQ_empty] at hne_int
      exact hne_int.ne_empty rfl
    -- Since `affineSpan ℝ Q ≠ ⊤`, its direction is a proper submodule `V ≠ ⊤`.
    obtain ⟨p₀, hp₀⟩ := hne
    let V : Submodule ℝ E := (affineSpan ℝ Q).direction
    have hV_ne_top : V ≠ ⊤ := by
      intro hVtop
      apply hproper
      ext x
      simp only [AffineSubspace.mem_top, iff_true]
      have hmem : x - p₀ ∈ V := hVtop ▸ Submodule.mem_top
      have hp₀_mem : p₀ ∈ affineSpan ℝ Q := subset_affineSpan ℝ Q hp₀
      have := AffineSubspace.vadd_mem_of_mem_direction hmem hp₀_mem
      simpa [vadd_eq_add] using this
    -- Pick a nonzero vector `w ∈ Vᗮ`!
    have hVperp : ∃ w ∈ Vᗮ, w ≠ 0 := by
      by_contra h
      push Not at h
      have hbot : Vᗮ = ⊥ := by
        ext w; simp only [Submodule.mem_bot]
        exact ⟨fun hw ↦ h w hw, fun hw ↦ hw ▸ Vᗮ.zero_mem⟩
      have hadd := V.finrank_add_finrank_orthogonal
      rw [hbot, finrank_bot, add_zero] at hadd
      exact hV_ne_top (Submodule.eq_top_of_finrank_eq hadd)
    obtain ⟨w, hw_orth, hw_ne⟩ := hVperp
    let f : E →ₗ[ℝ] ℝ := (innerSL ℝ w).toLinearMap
    let h : E →ᵃ[ℝ] ℝ :=
      { toFun := fun x ↦ inner ℝ w (x - p₀)
        linear := f
        map_vadd' := fun x v ↦ by
          simp only [vadd_eq_add, f, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
          have : v + x - p₀ = v + (x - p₀) := by abel
          rw [this, inner_add_right] }
    refine ⟨h, ?_, fun x hx ↦ ?_⟩
    · intro h0
      have hfw : f w = 0 := by
        have := LinearMap.congr_fun h0 w
        simpa [h] using this
      simp only [f, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        real_inner_self_eq_norm_sq] at hfw
      exact hw_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hfw))
    · have hsub : x - p₀ ∈ V :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ Q hx) (subset_affineSpan ℝ Q hp₀)
      have := (Submodule.mem_orthogonal V w).mp hw_orth (x - p₀) hsub
      simpa [h, real_inner_comm] using this
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    obtain ⟨w, hw⟩ := exists_ne (0 : E)
    let f : E →ₗ[ℝ] ℝ := (innerSL ℝ w).toLinearMap
    let h : E →ᵃ[ℝ] ℝ :=
      { toFun := fun x ↦ inner ℝ w x
        linear := f
        map_vadd' := fun x v ↦ by
          simp only [vadd_eq_add, f, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
            inner_add_right] }
    refine ⟨h, ?_, fun x hx ↦ by rw [hne] at hx; exact hx.elim⟩
    intro h0
    have hfw : f w = 0 := by
      have := LinearMap.congr_fun h0 w
      simpa [h] using this
    simp only [f, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      real_inner_self_eq_norm_sq] at hfw
    exact hw (norm_eq_zero.mp (sq_eq_zero_iff.mp hfw))

/-- Main polyhedral-to-hyperplane theorem on a full-dimensional domain `E`:
if `U : E → F` is continuous on `K`, `pieces : Finset (Set E)` covers `K` by closed
convex sets on each of which `U = aff Q`, then there is a finite hyperplane arrangement
`H : Finset (E →ᵃ[ℝ] ℝ)` such that on every cell `C` of `H` with nonempty interior
(and `C = closure (interior C)`), `U` agrees with `aff Q` for a single `Q ∈ pieces`! -/
theorem hyperplanes_of_convex_pieces [Nontrivial E]
    (K : Set E) (U : E → F) (hU : ContinuousOn U K)
    (pieces : Finset (Set E))
    (aff : Set E → (E →ᵃ[ℝ] F))
    (hcov : K ⊆ ⋃ Q ∈ pieces, Q)
    (hpieces : ∀ Q ∈ pieces, IsClosed Q ∧ Convex ℝ Q ∧ ∀ x ∈ Q, U x = aff Q x) :
    ∃ H : Finset (E →ᵃ[ℝ] ℝ),
      ∀ s : H → Bool,
        let C := {x ∈ K | ∀ h : H, if s h then h.1 x ≤ 0 else 0 ≤ h.1 x}
        (interior C).Nonempty → C ⊆ closure (interior C) →
        ∃ Q ∈ pieces, ∀ x ∈ C, U x = aff Q x := by
  classical
  -- Step 1: Collect separating hyperplanes for all pairs `(Q₁, Q₂)` with nonempty interiors
  -- and `aff Q₁ ≠ aff Q₂`.
  let fullPieces : Finset (Set E) := pieces.filter (fun Q ↦ (interior Q).Nonempty)
  let thinPieces : Finset (Set E) := pieces.filter (fun Q ↦ ¬ (interior Q).Nonempty)
  have hsep_ex : ∀ p ∈ fullPieces ×ˢ fullPieces,
      aff p.1 ≠ aff p.2 →
      ∃ h : E →ᵃ[ℝ] ℝ,
        (∀ x ∈ p.1, h x ≤ 0) ∧ (∀ x ∈ interior p.1, h x < 0) ∧ (∀ x ∈ p.2, 0 ≤ h x) := by
    intro p hp hne
    have hp1 : p.1 ∈ fullPieces := (Finset.mem_product.mp hp).1
    have hp2 : p.2 ∈ fullPieces := (Finset.mem_product.mp hp).2
    have h1 := hpieces p.1 (Finset.mem_filter.mp hp1).1
    have h2 := hpieces p.2 (Finset.mem_filter.mp hp2).1
    have hint1 : (interior p.1).Nonempty := (Finset.mem_filter.mp hp1).2
    have hint2 : (interior p.2).Nonempty := (Finset.mem_filter.mp hp2).2
    have hdisj : Disjoint (interior p.1) (interior p.2) := by
      rw [Set.disjoint_iff]
      intro x ⟨hx1, hx2⟩
      apply hne
      apply affineMap_eq_of_eqOn_open (isOpen_interior.inter isOpen_interior) ⟨x, hx1, hx2⟩
      intro y ⟨hy1, hy2⟩
      rw [← h1.2.2 y (interior_subset hy1), ← h2.2.2 y (interior_subset hy2)]
    exact exists_separating_affine_of_disjoint_interior h1.2.1 h2.2.1 h1.1 h2.1 hint1 hint2 hdisj
  have hthin_ex : ∀ Q ∈ thinPieces, ∃ h : E →ᵃ[ℝ] ℝ, h.linear ≠ 0 ∧ ∀ x ∈ Q, h x = 0 := by
    intro Q hQ
    have hQ_mem : Q ∈ pieces := (Finset.mem_filter.mp hQ).1
    have hQ_empty : interior Q = ∅ := Set.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hQ).2
    exact exists_hyperplane_containing_of_empty_interior (hpieces Q hQ_mem).2.1 hQ_empty
  let diffPairs := (fullPieces ×ˢ fullPieces).filter (fun p ↦ aff p.1 ≠ aff p.2)
  let H_sep : Finset (E →ᵃ[ℝ] ℝ) :=
    diffPairs.attach.image fun p ↦
      (hsep_ex p.1 (Finset.mem_filter.mp (show p.1 ∈ (fullPieces ×ˢ fullPieces).filter (fun q ↦ aff q.1 ≠ aff q.2) from p.2)).1
        (Finset.mem_filter.mp (show p.1 ∈ (fullPieces ×ˢ fullPieces).filter (fun q ↦ aff q.1 ≠ aff q.2) from p.2)).2).choose
  let H_thin : Finset (E →ᵃ[ℝ] ℝ) :=
    thinPieces.attach.image fun Q ↦ (hthin_ex Q.1 Q.2).choose
  refine ⟨H_sep ∪ H_thin, ?_⟩
  intro s C hC_int hC_cl
  -- Step 2: `interior C` is a nonempty open set covered by `pieces`.
  -- Every thin piece `Q ∈ thinPieces` has empty interior, so `interior C` cannot be covered
  -- solely by `thinPieces` (by Baire category / nowhere dense finite union).
  have hfull_meets : ∃ Q ∈ fullPieces, (interior C ∩ interior Q).Nonempty := by
    -- If `interior C ⊆ ⋃ Q ∈ thinPieces, Q`, since each `Q ∈ thinPieces` is closed with
    -- empty interior, their finite union has empty interior!
    -- Even simpler: every `Q ∈ pieces` is closed; `interior C ⊆ ⋃ Q ∈ pieces, Q`, so by
    -- induction on a finite set of closed sets, some `Q ∈ pieces` has `(interior C ∩ interior Q).Nonempty`!
    have hbaire : ∀ (S : Finset (Set E)) (V : Set E), IsOpen V → V.Nonempty →
        (∀ Q ∈ S, IsClosed Q) → V ⊆ ⋃ Q ∈ S, Q →
        ∃ Q ∈ S, (V ∩ interior Q).Nonempty := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro V _ hVne _ hVsub
        obtain ⟨x, hx⟩ := hVne
        have := hVsub hx
        simp at this
      | @insert Q₀ S' hnot ih =>
        intro V hVopen hVne hScl hVsub
        by_cases hmeet : (V ∩ interior Q₀).Nonempty
        · exact ⟨Q₀, Finset.mem_insert_self _ _, hmeet⟩
        · have hV'open : IsOpen (V \ Q₀) := hVopen.sdiff (hScl Q₀ (Finset.mem_insert_self _ _))
          have hV'ne : (V \ Q₀).Nonempty := by
            by_contra hempty
            rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hempty
            obtain ⟨x, hx⟩ := hVne
            exact hmeet ⟨x, hx, interior_maximal hempty hVopen hx⟩
          have hV'sub : V \ Q₀ ⊆ ⋃ Q ∈ S', Q := by
            intro x ⟨hxV, hxnotQ₀⟩
            have := hVsub hxV
            simp only [Set.mem_iUnion, Finset.mem_insert] at this ⊢
            obtain ⟨Q, hQ | hQ, hxQ⟩ := this
            · exact (hxnotQ₀ (hQ ▸ hxQ)).elim
            · exact ⟨Q, hQ, hxQ⟩
          obtain ⟨Q, hQmem, x, ⟨hxV, _⟩, hxQ⟩ :=
            ih (V \ Q₀) hV'open hV'ne (fun R hR ↦ hScl R (Finset.mem_insert_of_mem hR)) hV'sub
          exact ⟨Q, Finset.mem_insert_of_mem hQmem, x, hxV, hxQ⟩
    have hCsub : interior C ⊆ ⋃ Q ∈ pieces, Q :=
      (interior_subset.trans (fun _ (hx : _ ∈ C) ↦ hx.1)).trans hcov
    obtain ⟨Q, hQmem, hQmeet⟩ :=
      hbaire pieces (interior C) isOpen_interior hC_int (fun R hR ↦ (hpieces R hR).1) hCsub
    have hQint : (interior Q).Nonempty := hQmeet.mono Set.inter_subset_right
    exact ⟨Q, Finset.mem_filter.mpr ⟨hQmem, hQint⟩, hQmeet⟩
  obtain ⟨Q₀, hQ₀_full, x₀, hx₀C, hx₀Q₀⟩ := hfull_meets
  have hQ₀_mem : Q₀ ∈ pieces := (Finset.mem_filter.mp hQ₀_full).1
  refine ⟨Q₀, hQ₀_mem, ?_⟩
  -- Step 3: Show `U y = aff Q₀ y` for all `y ∈ interior C \ ⋃ Q ∈ thinPieces, Q`
  -- (which is dense in `interior C`), hence by continuity for all `y ∈ closure (interior C) ⊇ C`!
  let badSet : Set E := ⋃ Q ∈ thinPieces, Q
  have hbad_closed : IsClosed badSet :=
    thinPieces.finite_toSet.isClosed_biUnion fun Q hQ ↦ (hpieces Q (Finset.mem_filter.mp hQ).1).1
  have hgood_eq : ∀ y ∈ interior C \ badSet, U y = aff Q₀ y := by
    intro y ⟨hyC, hynotbad⟩
    have hyK : y ∈ K := (interior_subset hyC).1
    obtain ⟨Q₁, hQ₁_mem, hyQ₁⟩ := Set.mem_iUnion₂.mp (hcov hyK)
    have hQ₁_full : Q₁ ∈ fullPieces := by
      rw [Finset.mem_filter]
      refine ⟨hQ₁_mem, ?_⟩
      by_contra hnot
      apply hynotbad
      exact Set.mem_iUnion₂.mpr ⟨Q₁, Finset.mem_filter.mpr ⟨hQ₁_mem, hnot⟩, hyQ₁⟩
    rw [(hpieces Q₁ hQ₁_mem).2.2 y hyQ₁]
    by_cases haff : aff Q₀ = aff Q₁
    · rw [haff]
    · -- Contradiction: the separating hyperplane `h ∈ H_sep` has `h x₀ < 0` and `0 ≤ h y`,
      -- yet both `x₀, y ∈ interior C`!
      have hp_mem : (Q₀, Q₁) ∈ diffPairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hQ₀_full, hQ₁_full⟩, haff⟩
      let h := (hsep_ex (Q₀, Q₁) (Finset.mem_filter.mp hp_mem).1 haff).choose
      have hh_spec := (hsep_ex (Q₀, Q₁) (Finset.mem_filter.mp hp_mem).1 haff).choose_spec
      have hh_mem : h ∈ H_sep ∪ H_thin :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨(Q₀, Q₁), hp_mem⟩, Finset.mem_attach _ _, rfl⟩)
      have hx₀_lt : h x₀ < 0 := hh_spec.2.1 x₀ hx₀Q₀
      have hy_ge : 0 ≤ h y := hh_spec.2.2 y hyQ₁
      have hs_x₀ := (interior_subset hx₀C).2 ⟨h, hh_mem⟩
      have hs_y := (interior_subset hyC).2 ⟨h, hh_mem⟩
      cases hs : s ⟨h, hh_mem⟩
      · rw [hs] at hs_x₀; dsimp at hs_x₀; linarith
      · rw [hs] at hs_y; dsimp at hs_y
        -- `h y ≤ 0` and `0 ≤ h y`, so `h y = 0`. Since `y ∈ interior C` and `h ≤ 0` on `C`,
        -- `h` attains a local maximum at `y ∈ interior C`, forcing `h` to be constant `0`,
        -- contradicting `h x₀ < 0`!
        have hhy0 : h y = 0 := le_antisymm hs_y hy_ge
        obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hyC
        have hlin0 : h.linear = 0 := by
          ext v
          by_cases hv : v = 0
          · simp [hv]
          · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
            let t := (r / 2) / ‖v‖
            have ht : 0 < t := div_pos (by linarith) hvn
            have hp_ball : y + t • v ∈ Metric.ball y r := by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg ht.le]
              dsimp only [t]; rw [div_mul_cancel₀ _ hvn.ne']; linarith
            have hm_ball : y + (-t) • v ∈ Metric.ball y r := by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_eq_abs, abs_neg, abs_of_pos ht]
              dsimp only [t]; rw [div_mul_cancel₀ _ hvn.ne']; linarith
            have hle1 : h (y + t • v) ≤ 0 := by
              have := (interior_subset (hball hp_ball)).2 ⟨h, hh_mem⟩
              rw [hs] at this; exact this
            have hle2 : h (y + (-t) • v) ≤ 0 := by
              have := (interior_subset (hball hm_ball)).2 ⟨h, hh_mem⟩
              rw [hs] at this; exact this
            have hv1 : h (y + t • v) = t * h.linear v := by
              have := h.map_vadd y (t • v)
              simp only [vadd_eq_add, add_comm (t • v), map_smul, smul_eq_mul, hhy0, add_zero] at this
              exact this
            have hv2 : h (y + (-t) • v) = -t * h.linear v := by
              have := h.map_vadd y ((-t) • v)
              simp only [vadd_eq_add, add_comm ((-t) • v), map_smul, smul_eq_mul, hhy0, add_zero] at this
              linarith
            have hmul0 : t * h.linear v = 0 := by linarith
            exact (mul_eq_zero.mp hmul0).resolve_left ht.ne'
        have hx₀_eq : h x₀ = h y := by
          have := h.map_vadd y (x₀ - y)
          simp only [vadd_eq_add, sub_add_cancel, hlin0, LinearMap.zero_apply, zero_add] at this
          exact this
        linarith
  -- Step 4: `interior C \ badSet` is dense in `interior C` because `badSet` has empty interior!
  have hbad_empty_int : interior badSet = ∅ := by
    by_contra hne
    have hne' : (interior badSet).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    have hbaire : ∀ (S : Finset (Set E)) (V : Set E), IsOpen V → V.Nonempty →
        (∀ Q ∈ S, IsClosed Q) → V ⊆ ⋃ Q ∈ S, Q →
        ∃ Q ∈ S, (V ∩ interior Q).Nonempty := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro V _ hVne _ hVsub
        obtain ⟨x, hx⟩ := hVne
        have := hVsub hx; simp at this
      | @insert Q₀ S' _ ih =>
        intro V hVopen hVne hScl hVsub
        by_cases hmeet : (V ∩ interior Q₀).Nonempty
        · exact ⟨Q₀, Finset.mem_insert_self _ _, hmeet⟩
        · have hV'open : IsOpen (V \ Q₀) := hVopen.sdiff (hScl Q₀ (Finset.mem_insert_self _ _))
          have hV'ne : (V \ Q₀).Nonempty := by
            by_contra hempty
            rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hempty
            obtain ⟨x, hx⟩ := hVne
            exact hmeet ⟨x, hx, interior_maximal hempty hVopen hx⟩
          have hV'sub : V \ Q₀ ⊆ ⋃ Q ∈ S', Q := by
            intro x ⟨hxV, hxnotQ₀⟩
            have := hVsub hxV
            simp only [Set.mem_iUnion, Finset.mem_insert] at this ⊢
            obtain ⟨Q, hQ | hQ, hxQ⟩ := this
            · exact (hxnotQ₀ (hQ ▸ hxQ)).elim
            · exact ⟨Q, hQ, hxQ⟩
          obtain ⟨Q, hQmem, x, ⟨hxV, _⟩, hxQ⟩ :=
            ih (V \ Q₀) hV'open hV'ne (fun R hR ↦ hScl R (Finset.mem_insert_of_mem hR)) hV'sub
          exact ⟨Q, Finset.mem_insert_of_mem hQmem, x, hxV, hxQ⟩
    obtain ⟨Q, hQthin, hQmeet⟩ :=
      hbaire thinPieces (interior badSet) isOpen_interior hne'
        (fun R hR ↦ (hpieces R (Finset.mem_filter.mp hR).1).1) interior_subset
    exact (Finset.mem_filter.mp hQthin).2 (hQmeet.mono Set.inter_subset_right)
  have hdense : interior C ⊆ closure (interior C \ badSet) := by
    intro y hy
    rw [Metric.mem_closure_iff]
    intro r hr
    have hVopen : IsOpen (interior C ∩ Metric.ball y r) := isOpen_interior.inter Metric.isOpen_ball
    have hVne : (interior C ∩ Metric.ball y r).Nonempty := ⟨y, hy, Metric.mem_ball_self hr⟩
    have hnot_sub : ¬ (interior C ∩ Metric.ball y r ⊆ badSet) := by
      intro hsub
      have := interior_maximal hsub hVopen
      rw [hbad_empty_int] at this
      obtain ⟨z, hz⟩ := hVne
      exact this hz
    rw [Set.not_subset] at hnot_sub
    obtain ⟨z, ⟨hzC, hzball⟩, hznotbad⟩ := hnot_sub
    exact ⟨z, ⟨hzC, hznotbad⟩, by rwa [dist_comm]⟩
  intro x hxC
  have hxcl : x ∈ closure (interior C \ badSet) :=
    (closure_minimal hdense isClosed_closure) (hC_cl hxC)
  have hcontA : ContinuousOn (fun y ↦ aff Q₀ y) K :=
    (aff Q₀).continuous_of_finiteDimensional.continuousOn
  have hsubK : interior C \ badSet ⊆ K :=
    Set.diff_subset.trans (interior_subset.trans fun _ h ↦ h.1)
  have hclosed_eq : IsClosed {y : K | U y.1 = aff Q₀ y.1} :=
    isClosed_eq (continuousOn_iff_continuous_restrict.mp hU)
      (continuousOn_iff_continuous_restrict.mp hcontA)
  -- Use sequential limit in `interior C \ badSet` converging to `x`:
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hxcl
  have hU_lim : Filter.Tendsto (fun n ↦ U (u n)) Filter.atTop (nhds (U x)) :=
    (hU x hxC.1).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
        (Filter.Eventually.of_forall fun n ↦ hsubK (hu_mem n)))
  have hA_lim : Filter.Tendsto (fun n ↦ aff Q₀ (u n)) Filter.atTop (nhds (aff Q₀ x)) :=
    (aff Q₀).continuous_of_finiteDimensional.continuousAt.tendsto.comp hu_lim
  have hfun_eq : (fun n ↦ U (u n)) = (fun n ↦ aff Q₀ (u n)) :=
    funext fun n ↦ hgood_eq (u n) (hu_mem n)
  rw [hfun_eq] at hU_lim
  exact tendsto_nhds_unique hU_lim hA_lim

/-- Strong induction over `dim E`: eliminates the `(interior C).Nonempty` hypothesis from
`hyperplanes_of_convex_pieces` so that EVERY nonempty cell `C` of `H` (including thin faces
and boundary pieces of lower dimension) lies on a single affine piece `aff i`. -/
theorem hyperplanes_for_all_cells_indexed {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} [Fintype ι] :
    ∀ (d : ℕ) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = d →
      ∀ (K : Set E), IsClosed K → Convex ℝ K →
      ∀ (U : E → F), ContinuousOn U K →
      ∀ (Q : ι → Set E) (aff : ι → (E →ᵃ[ℝ] F)),
      (K ⊆ ⋃ i : ι, Q i) →
      (∀ i : ι, IsClosed (Q i) ∧ Convex ℝ (Q i) ∧ ∀ x ∈ Q i, U x = aff i x) →
      ∃ H : Finset (E →ᵃ[ℝ] ℝ),
        ∀ s : H → Bool,
          let C := {x ∈ K | ∀ h : H, if s h then h.1 x ≤ 0 else 0 ≤ h.1 x}
          C.Nonempty → ∃ i : ι, ∀ x ∈ C, U x = aff i x := by
  intro d
  induction d with
  | zero =>
    intro E _ _ _ hd K _ _ U _ Q aff hcov hQ
    have hbot : (⊥ : Submodule ℝ E) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_bot, hd])
    have : Subsingleton E := ⟨fun x y ↦ by
      have hx : x ∈ (⊥ : Submodule ℝ E) := hbot.symm ▸ Submodule.mem_top
      have hy : y ∈ (⊥ : Submodule ℝ E) := hbot.symm ▸ Submodule.mem_top
      rw [(Submodule.mem_bot ℝ).mp hx, (Submodule.mem_bot ℝ).mp hy]⟩
    refine ⟨∅, fun s hne ↦ ?_⟩
    obtain ⟨x₀, hx₀C⟩ := hne
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx₀C.1)
    refine ⟨i, fun x _ ↦ ?_⟩
    rw [Subsingleton.elim x x₀]
    exact (hQ i).2.2 x₀ hi
  | succ k ih =>
    intro E _ _ _ hd K hK_closed hK_conv U hU Q aff hcov hQ
    classical
    have : Nontrivial E := by
      by_contra hnot
      rw [not_nontrivial_iff_subsingleton] at hnot
      have htop_bot : (⊤ : Submodule ℝ E) = ⊥ := by
        ext x; simp [Subsingleton.elim x 0]
      have h0 : Module.finrank ℝ E = 0 := by
        rw [← finrank_top, htop_bot, finrank_bot]
      omega
    let pieces : Finset (Set E) := Finset.univ.image Q
    let affSet : Set E → (E →ᵃ[ℝ] F) := fun P ↦
      if h : ∃ i : ι, Q i = P then aff h.choose else AffineMap.const ℝ E 0
    have hcov' : K ⊆ ⋃ P ∈ pieces, P := by
      intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx)
      exact Set.mem_biUnion (Finset.mem_image_of_mem Q (Finset.mem_univ i)) hi
    have hpieces' : ∀ P ∈ pieces, IsClosed P ∧ Convex ℝ P ∧ ∀ x ∈ P, U x = affSet P x := by
      intro P hP
      have hex : ∃ i : ι, Q i = P := by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hP
        exact ⟨i, hi⟩
      have hch := hex.choose_spec
      refine ⟨hch ▸ (hQ hex.choose).1, hch ▸ (hQ hex.choose).2.1, fun x hx ↦ ?_⟩
      simp only [affSet, dite_eq_left hex]
      exact (hQ hex.choose).2.2 x (hch.symm ▸ hx)
    obtain ⟨H₀, hH₀⟩ := hyperplanes_of_convex_pieces K U hU pieces affSet hcov' hpieces'
    let C₀ : (H₀ → Bool) → Set E := fun s ↦
      {x ∈ K | ∀ h : H₀, if s h then h.1 x ≤ 0 else 0 ≤ h.1 x}
    have hC₀_closed : ∀ s, IsClosed (C₀ s) := fun s ↦ by
      have heq : C₀ s = K ∩ ⋂ h : H₀, {x : E | if s h then h.1 x ≤ 0 else 0 ≤ h.1 x} := by
        ext x; simp [C₀]
      rw [heq]
      refine hK_closed.inter (isClosed_iInter fun h ↦ ?_)
      have hc : Continuous h.1 := h.1.continuous_of_finiteDimensional
      cases s h <;> simp [isClosed_le continuous_const hc, isClosed_le hc continuous_const]
    have hC₀_conv : ∀ s, Convex ℝ (C₀ s) := fun s ↦ by
      rintro x ⟨hxK, hxs⟩ y ⟨hyK, hys⟩ a b ha hb hab
      refine ⟨hK_conv hxK hyK ha hb hab, fun h ↦ ?_⟩
      have haff : h.1 (a • x + b • y) = a * h.1 x + b * h.1 y := by
        have hline := AffineMap.apply_lineMap h.1 x y b
        have heq : AffineMap.lineMap x y b = a • x + b • y := by
          rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith]
        rw [heq] at hline
        rw [hline, AffineMap.lineMap_apply_module, show 1 - b = a by linarith, smul_eq_mul, smul_eq_mul]
      rw [haff]
      have hx' := hxs h; have hy' := hys h
      cases hs : s h <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hx' hy' ⊢ <;> nlinarith
    have hthin_refine : ∀ s : H₀ → Bool,
        (C₀ s).Nonempty → ¬ (interior (C₀ s)).Nonempty →
        ∃ H_s : Finset (E →ᵃ[ℝ] ℝ),
          ∀ t : H_s → Bool,
            let C' := {x ∈ C₀ s | ∀ h : H_s, if t h then h.1 x ≤ 0 else 0 ≤ h.1 x}
            C'.Nonempty → ∃ i : ι, ∀ x ∈ C', U x = aff i x := by
      intro s hne hnotint
      have hempty : interior (C₀ s) = ∅ := Set.not_nonempty_iff_eq_empty.mp hnotint
      obtain ⟨h_s, h_s_ne, h_s_zero⟩ :=
        exists_hyperplane_containing_of_empty_interior (hC₀_conv s) hempty
      obtain ⟨x_s, hx_s⟩ := hne
      let W : Submodule ℝ E := LinearMap.ker h_s.linear
      have hW_dim : Module.finrank ℝ W = k := by
        have hrk := LinearMap.finrank_range_add_finrank_ker h_s.linear
        have hrange_top : LinearMap.range h_s.linear = ⊤ := by
          obtain ⟨v, hv⟩ : ∃ v : E, h_s.linear v ≠ 0 := by
            by_contra hall; push Not at hall; exact h_s_ne (LinearMap.ext hall)
          rw [eq_top_iff]
          intro r _
          exact ⟨(r / h_s.linear v) • v, by simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
        rw [hrange_top, finrank_top, Module.finrank_self, hd] at hrk
        dsimp only [W]
        omega
      let τ_s : W →ᵃ[ℝ] E :=
        { toFun := fun w ↦ x_s + (w : E)
          linear := W.subtype
          map_vadd' := fun w v ↦ by simp [vadd_eq_add]; abel }
      let π_s : E →ᵃ[ℝ] W :=
        { toFun := fun x ↦ W.orthogonalProjectionOnto (x - x_s)
          linear := W.orthogonalProjectionOnto.toLinearMap
          map_vadd' := fun x v ↦ by
            simp only [vadd_eq_add, add_sub_assoc, map_add]; rfl }
      have hτ_π : ∀ x ∈ C₀ s, τ_s (π_s x) = x := by
        intro x hx
        have hmemW : x - x_s ∈ W := by
          show h_s.linear (x - x_s) = 0
          have h1 := h_s.map_vadd x_s (x - x_s)
          simp only [vadd_eq_add, sub_add_cancel] at h1
          rw [h_s_zero x hx, h_s_zero x_s hx_s] at h1
          linarith
        dsimp only [τ_s, π_s]
        have hproj : (W.orthogonalProjectionOnto (x - x_s) : E) = x - x_s :=
          congrArg Subtype.val
            (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x - x_s, hmemW⟩)
        change x_s + (W.orthogonalProjectionOnto (x - x_s) : E) = x
        rw [hproj]; abel
      have hτ_cont : Continuous τ_s := τ_s.continuous_of_finiteDimensional
      have hτ_aff : ∀ (w₁ w₂ : W) (a b : ℝ), a + b = 1 →
          τ_s (a • w₁ + b • w₂) = a • τ_s w₁ + b • τ_s w₂ := fun w₁ w₂ a b hab ↦ by
        have hline := AffineMap.apply_lineMap τ_s w₁ w₂ b
        have h1 : AffineMap.lineMap w₁ w₂ b = a • w₁ + b • w₂ := by
          rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith]
        rw [h1] at hline
        rw [hline, AffineMap.lineMap_apply_module, show 1 - b = a by linarith]
      let K_W : Set W := τ_s ⁻¹' (C₀ s)
      have hK_W_closed : IsClosed K_W := (hC₀_closed s).preimage hτ_cont
      have hK_W_conv : Convex ℝ K_W := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
        show τ_s (a • w₁ + b • w₂) ∈ C₀ s
        rw [hτ_aff w₁ w₂ a b hab]
        exact hC₀_conv s hw₁ hw₂ ha hb hab
      have hU_W : ContinuousOn (U ∘ τ_s) K_W :=
        (hU.mono (show C₀ s ⊆ K from fun _ h ↦ h.1)).comp hτ_cont.continuousOn (Set.mapsTo_preimage τ_s (C₀ s))
      have hcov_W : K_W ⊆ ⋃ i : ι, τ_s ⁻¹' (Q i) := by
        intro w hw
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hw.1)
        exact Set.mem_iUnion.mpr ⟨i, hi⟩
      have hQ_W : ∀ i : ι, IsClosed (τ_s ⁻¹' (Q i)) ∧ Convex ℝ (τ_s ⁻¹' (Q i)) ∧
          ∀ w ∈ τ_s ⁻¹' (Q i), (U ∘ τ_s) w = ((aff i).comp τ_s) w := fun i ↦
        ⟨(hQ i).1.preimage hτ_cont,
          fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
            show τ_s (a • w₁ + b • w₂) ∈ Q i
            rw [hτ_aff w₁ w₂ a b hab]
            exact (hQ i).2.1 hw₁ hw₂ ha hb hab,
          fun w hw ↦ (hQ i).2.2 (τ_s w) hw⟩
      obtain ⟨H_W, hH_W⟩ := ih hW_dim K_W hK_W_closed hK_W_conv (U ∘ τ_s) hU_W
        (fun i ↦ τ_s ⁻¹' (Q i)) (fun i ↦ (aff i).comp τ_s) hcov_W hQ_W
      refine ⟨H_W.image (fun g ↦ g.comp π_s), fun t hne' ↦ ?_⟩
      let t_W : H_W → Bool := fun g ↦
        t ⟨g.1.comp π_s, Finset.mem_image_of_mem _ g.2⟩
      obtain ⟨x₀, hx₀⟩ := hne'
      have hne_W : ({w ∈ K_W | ∀ g : H_W, if t_W g then g.1 w ≤ 0 else 0 ≤ g.1 w}).Nonempty := by
        refine ⟨π_s x₀, ?_, fun g ↦ ?_⟩
        · show τ_s (π_s x₀) ∈ C₀ s; rw [hτ_π x₀ hx₀.1]; exact hx₀.1
        · simpa [t_W, AffineMap.comp_apply] using hx₀.2 ⟨g.1.comp π_s, Finset.mem_image_of_mem _ g.2⟩
      obtain ⟨i, hi⟩ := hH_W t_W hne_W
      refine ⟨i, fun x hx ↦ ?_⟩
      have hw_mem : π_s x ∈ {w ∈ K_W | ∀ g : H_W, if t_W g then g.1 w ≤ 0 else 0 ≤ g.1 w} := by
        refine ⟨by show τ_s (π_s x) ∈ C₀ s; rw [hτ_π x hx.1]; exact hx.1, fun g ↦ ?_⟩
        simpa [t_W, AffineMap.comp_apply] using hx.2 ⟨g.1.comp π_s, Finset.mem_image_of_mem _ g.2⟩
      have heq := hi (π_s x) hw_mem
      simp only [Function.comp_apply, AffineMap.comp_apply, hτ_π x hx.1] at heq
      exact heq
    let H_thin : (H₀ → Bool) → Finset (E →ᵃ[ℝ] ℝ) := fun s ↦
      if h : (C₀ s).Nonempty ∧ ¬ (interior (C₀ s)).Nonempty then
        (hthin_refine s h.1 h.2).choose
      else ∅
    let H : Finset (E →ᵃ[ℝ] ℝ) := H₀ ∪ Finset.univ.biUnion H_thin
    refine ⟨H, fun s hne ↦ ?_⟩
    let s₀ : H₀ → Bool := fun h ↦ s ⟨h.1, Finset.mem_union_left _ h.2⟩
    have hsub₀ : {x ∈ K | ∀ h : H, if s h then h.1 x ≤ 0 else 0 ≤ h.1 x} ⊆ C₀ s₀ :=
      fun x hx ↦ ⟨hx.1, fun h ↦ hx.2 ⟨h.1, Finset.mem_union_left _ h.2⟩⟩
    have hne₀ : (C₀ s₀).Nonempty := hne.mono hsub₀
    by_cases hint : (interior (C₀ s₀)).Nonempty
    · have hcl : C₀ s₀ ⊆ closure (interior (C₀ s₀)) := by
        rw [(hC₀_conv s₀).closure_interior_eq_closure_of_nonempty_interior hint,
          (hC₀_closed s₀).closure_eq]
      obtain ⟨P, hP_mem, hP_eq⟩ := hH₀ s₀ hint hcl
      obtain ⟨i, _, hiP⟩ := Finset.mem_image.mp hP_mem
      have hex : ∃ j : ι, Q j = P := ⟨i, hiP⟩
      refine ⟨hex.choose, fun x hx ↦ ?_⟩
      have hx' := hP_eq x (hsub₀ hx)
      simpa only [affSet, dite_eq_left hex] using hx'
    · have hcond : (C₀ s₀).Nonempty ∧ ¬ (interior (C₀ s₀)).Nonempty := ⟨hne₀, hint⟩
      have hHs_sub : H_thin s₀ ⊆ H :=
        (Finset.subset_biUnion_of_mem H_thin (Finset.mem_univ s₀)).trans Finset.subset_union_right
      let t_s : H_thin s₀ → Bool := fun h ↦ s ⟨h.1, hHs_sub h.2⟩
      have hsub_s : {x ∈ K | ∀ h : H, if s h then h.1 x ≤ 0 else 0 ≤ h.1 x} ⊆
          {x ∈ C₀ s₀ | ∀ h : H_thin s₀, if t_s h then h.1 x ≤ 0 else 0 ≤ h.1 x} :=
        fun x hx ↦ ⟨hsub₀ hx, fun h ↦ hx.2 ⟨h.1, hHs_sub h.2⟩⟩
      have hspec := (hthin_refine s₀ hcond.1 hcond.2).choose_spec
      have hEqH : H_thin s₀ = (hthin_refine s₀ hcond.1 hcond.2).choose := dite_eq_left hcond
      revert hspec t_s hsub_s
      rw [← hEqH]
      intro t_s hsub_s hspec
      obtain ⟨i, hi⟩ := hspec t_s (hne.mono hsub_s)
      exact ⟨i, fun x hx ↦ hi x (hsub_s hx)⟩

/-- Direct bridge to `SkeletonState.S_isom` on any face `σ : X.K.faces`:
pulls back the chart-space hyperplane arrangement of `hyperplanes_for_all_cells_indexed`
along `X.chart σ : 𝔼 X.m →ᵃ[ℝ] 𝔼 n`. -/
theorem hyperplanes_for_simplex_isom {n N : ℕ} (X : Polyhedron n) (σ : X.K.faces)
    (P : C(X, PL.𝔼 N)) {ι : Type*} [Fintype ι]
    (U : PL.𝔼 n → PL.𝔼 N) (hU_cont : ContinuousOn U ((X.chart σ) '' simplex σ.val))
    (hP_eq : ∀ x : X, x.val ∈ simplex σ.val → P x = U (X.chart σ x.val))
    (Q : ι → Set (PL.𝔼 n)) (aff : ι → (PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N))
    (hcov : (X.chart σ) '' simplex σ.val ⊆ ⋃ i : ι, Q i)
    (hQ : ∀ i : ι, IsClosed (Q i) ∧ Convex ℝ (Q i) ∧ Isometry (aff i) ∧ ∀ y ∈ Q i, U y = aff i y) :
    ∃ H : Finset (PL.𝔼 X.m →ᵃ[ℝ] ℝ),
      ∀ s : H → Bool,
        let C := {x ∈ simplex σ.val | ∀ h : H, if s h then h.1 x ≤ 0 else 0 ≤ h.1 x}
        C.Nonempty → ∃ A : PL.𝔼 n →ᵃ[ℝ] PL.𝔼 N, Isometry A ∧
          ∀ x : X, x.val ∈ C → P x = A (X.chart σ x.val) := by
  classical
  let K : Set (PL.𝔼 n) := (X.chart σ) '' simplex σ.val
  have hK_comp : IsCompact K :=
    (σ.val.finite_toSet.isCompact_convexHull ℝ).image (X.chart σ).continuous_of_finiteDimensional
  have hK_conv : Convex ℝ K := (convex_convexHull ℝ _).affine_image (X.chart σ)
  obtain ⟨H_n, hH_n⟩ := hyperplanes_for_all_cells_indexed (Module.finrank ℝ (PL.𝔼 n)) rfl
    K hK_comp.isClosed hK_conv U hU_cont Q aff hcov (fun i ↦ ⟨(hQ i).1, (hQ i).2.1, (hQ i).2.2.2⟩)
  refine ⟨H_n.image (fun h ↦ h.comp (X.chart σ)), fun s hne ↦ ?_⟩
  let s_n : H_n → Bool := fun h ↦ s ⟨h.1.comp (X.chart σ), Finset.mem_image_of_mem _ h.2⟩
  obtain ⟨x₀, hx₀⟩ := hne
  have hne_n : ({y ∈ K | ∀ h : H_n, if s_n h then h.1 y ≤ 0 else 0 ≤ h.1 y}).Nonempty :=
    ⟨X.chart σ x₀, ⟨x₀, hx₀.1, rfl⟩, fun h ↦ by
      simpa [s_n, AffineMap.comp_apply] using hx₀.2 ⟨h.1.comp (X.chart σ), Finset.mem_image_of_mem _ h.2⟩⟩
  obtain ⟨i, hi⟩ := hH_n s_n hne_n
  refine ⟨aff i, (hQ i).2.2.1, fun x hx ↦ ?_⟩
  rw [hP_eq x hx.1]
  exact hi (X.chart σ x.val) ⟨⟨x.val, hx.1, rfl⟩, fun h ↦ by
    simpa [s_n, AffineMap.comp_apply] using hx.2 ⟨h.1.comp (X.chart σ), Finset.mem_image_of_mem _ h.2⟩⟩

end HyperplaneSeparation

end PL
