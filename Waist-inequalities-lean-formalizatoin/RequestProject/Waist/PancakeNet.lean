module

public import RequestProject.Waist.Localization
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Ring.Units

/-!
# Klartag's pancake proposition on the sphere
-/

@[expose] public section

noncomputable section

namespace Waist

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace

variable {n : ℕ}

/-- A configuration `p ∈ P_N` is *constrained* by the subspaces `V j` if every cutting normal at
depth `j` lies in `V j`. -/
def IsConstrained {N : ℕ} (V : ℕ → Submodule ℝ (E n)) (p : PartitionSpace n N) : Prop :=
  ∀ l, (p l : E n) ∈ V l.1.length

/-- A subset of `𝕊ⁿ` is a spherical `(k, δ)`-pancake if it lies in the geodesic `δ`-neighbourhood
of a great `k`-sphere (the unit sphere of a subspace of dimension `≤ k + 1`). -/
def SphPancake (k : ℕ) (δ : ℝ) (P : Set (Sph n)) : Prop :=
  ∃ F : Submodule ℝ (E n), Module.finrank ℝ F ≤ k + 1 ∧
    ∀ x ∈ P, ∃ y : Sph n, (y : E n) ∈ F ∧ geoDist x y ≤ δ

/-- A point of `𝕊ⁿ`. -/
def basePoint (n : ℕ) : Sph n := ⟨EuclideanSpace.single 0 1, by simp⟩

theorem SphPancake.mono {k : ℕ} {δ δ' : ℝ} {P : Set (Sph n)} (h : SphPancake k δ P)
    (hδ : δ ≤ δ') : SphPancake k δ' P := by
  obtain ⟨F, hF, hP⟩ := h
  exact ⟨F, hF, fun x hx => let ⟨y, hy, hd⟩ := hP x hx; ⟨y, hy, hd.trans hδ⟩⟩

/-- A point at geodesic distance `> δ` from every unit vector of `F` is at Euclidean distance
`≥ sin δ` from `F` (for `δ < π/2`). -/
theorem sin_le_norm_sub_of_far (F : Submodule ℝ (E n)) {x : Sph n} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < Real.pi / 2) (hx : ∀ y : Sph n, (y : E n) ∈ F → δ < geoDist x y) :
    ∀ v ∈ F, Real.sin δ ≤ ‖(x : E n) - v‖ := by
  intro v hv
  set P : E n := F.starProjection (x : E n) with hP_def
  have hPmem : P ∈ F := by simp [hP_def]
  have horth : (x : E n) - P ∈ Fᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have pyth : ∀ u ∈ F, ‖(x : E n) - u‖ ^ 2 = ‖(x : E n) - P‖ ^ 2 + ‖P - u‖ ^ 2 := by
    intro u hu
    have h0 : inner ℝ ((x : E n) - P) (P - u) = 0 := by
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal (F.sub_mem hPmem hu) horth
    have := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
    rw [show (x : E n) - P + (P - u) = (x : E n) - u by abel] at this
    rw [sq, sq, sq, this]
  have hx1 : ‖(x : E n)‖ = 1 := norm_coe_sph x
  have hsum : ‖(x : E n) - P‖ ^ 2 + ‖P‖ ^ 2 = 1 := by
    have := pyth 0 F.zero_mem
    simp only [sub_zero, hx1] at this
    linarith
  have hs0 : 0 ≤ Real.sin δ := (Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)).le
  have hmain : Real.sin δ ^ 2 ≤ ‖(x : E n) - P‖ ^ 2 := by
    by_cases hP0 : P = 0
    · have h' : ‖(x : E n) - P‖ = 1 := by rw [hP0, sub_zero, hx1]
      rw [h', one_pow]
      exact Real.sin_sq_le_one δ
    · have hPn : 0 < ‖P‖ := norm_pos_iff.2 hP0
      set y : Sph n := ⟨‖P‖⁻¹ • P, by simp [norm_smul, hPn.ne']⟩ with hy_def
      have hyF : (y : E n) ∈ F := F.smul_mem _ hPmem
      have hd := hx y hyF
      have hinner : inner ℝ (x : E n) P = ‖P‖ ^ 2 := by
        have h0 : inner ℝ ((x : E n) - P) P = 0 := by
          rw [real_inner_comm]; exact Submodule.inner_right_of_mem_orthogonal hPmem horth
        rw [inner_sub_left, real_inner_self_eq_norm_sq] at h0
        linarith
      have hxy : inner ℝ (x : E n) (y : E n) = ‖P‖ := by
        simp only [hy_def, inner_smul_right, hinner]
        field_simp
      rw [geoDist_eq_arccos, hxy] at hd
      have hP1 : ‖P‖ ≤ 1 := by nlinarith
      have hcos : ‖P‖ < Real.cos δ := by
        have := Real.cos_lt_cos_of_nonneg_of_le_pi hδ0.le (Real.arccos_le_pi _) hd
        rwa [Real.cos_arccos (by linarith) hP1] at this
      have := Real.sin_sq_add_cos_sq δ
      nlinarith [norm_nonneg P]
  have h2 := pyth v hv
  have h3 : Real.sin δ ^ 2 ≤ ‖(x : E n) - v‖ ^ 2 := by nlinarith [sq_nonneg ‖P - v‖]
  exact (pow_le_pow_iff_left₀ hs0 (norm_nonneg _) two_ne_zero).1 h3

/-- Spread configurations: `X i` is at distance `≥ s` from the span of `X 0, …, X (i-1)`. -/
def Spread (k : ℕ) (s : ℝ) (X : ℕ → Sph n) : Prop :=
  ∀ i ≤ k + 1, ∀ v ∈ Submodule.span ℝ ((fun j => (X j : E n)) '' Iio i), s ≤ ‖(X i : E n) - v‖

theorem image_Iio_eq_range (X : ℕ → Sph n) (i : ℕ) :
    (fun j => (X j : E n)) '' Iio i = Set.range (fun j : Fin i => (X j : E n)) := by
  ext v
  simp only [mem_image, mem_Iio, mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩
  · rintro ⟨j, rfl⟩; exact ⟨j, j.2, rfl⟩

theorem exists_spread_of_not_pancake {k : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2)
    {P : Set (Sph n)} (hP : ¬ SphPancake k δ P) :
    ∃ X : ℕ → Sph n, (∀ i ≤ k + 1, X i ∈ P) ∧ Spread k (Real.sin δ) X := by
  have key : ∀ m : ℕ, m ≤ k + 2 → ∃ X : ℕ → Sph n, ∀ i < m, X i ∈ P ∧
      ∀ v ∈ Submodule.span ℝ ((fun j => (X j : E n)) '' Iio i),
        Real.sin δ ≤ ‖(X i : E n) - v‖ := by
    intro m
    induction m with
    | zero => intro _; exact ⟨fun _ => basePoint n, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨X, hX⟩ := ih (by omega)
      set F := Submodule.span ℝ ((fun j => (X j : E n)) '' Iio m) with hF_def
      have hF : Module.finrank ℝ F ≤ k + 1 := by
        have himg : (fun j => (X j : E n)) '' Iio m =
            ↑((Finset.range m).image fun j => (X j : E n)) := by
          ext v; simp
        calc Module.finrank ℝ F
            ≤ ((Finset.range m).image fun j => (X j : E n)).card := by
              rw [hF_def, himg]; exact finrank_span_finset_le_card _
          _ ≤ (Finset.range m).card := Finset.card_image_le
          _ = m := Finset.card_range m
          _ ≤ k + 1 := by omega
      have hex : ∃ x ∈ P, ∀ y : Sph n, (y : E n) ∈ F → δ < geoDist x y := by
        by_contra hc
        push_neg at hc
        exact hP ⟨F, hF, hc⟩
      obtain ⟨x, hxP, hxfar⟩ := hex
      refine ⟨Function.update X m x, fun i hi => ?_⟩
      have himg : ∀ i ≤ m, (fun j => ((Function.update X m x j : Sph n) : E n)) '' Iio i =
          (fun j => (X j : E n)) '' Iio i := by
        intro i hi
        refine image_congr fun j hj => ?_
        rw [Function.update_of_ne (show j ≠ m by simp at hj; omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [himg i hi.le, Function.update_of_ne hi.ne]
        exact hX i hi
      · rw [himg i le_rfl, Function.update_self]
        exact ⟨hxP, sin_le_norm_sub_of_far F hδ0 hδ hxfar⟩
  obtain ⟨X, hX⟩ := key (k + 2) le_rfl
  exact ⟨X, fun i hi => (hX i (by omega)).1, fun i hi => (hX i (by omega)).2⟩

theorem isClosed_spread (k : ℕ) (s : ℝ) : IsClosed {X : ℕ → Sph n | Spread k s X} := by
  have h : {X : ℕ → Sph n | Spread k s X} = ⋂ i ∈ Iic (k + 1), ⋂ c : Fin i → ℝ,
      {X : ℕ → Sph n | s ≤ ‖(X i : E n) - ∑ j : Fin i, c j • (X j : E n)‖} := by
    ext X
    simp only [mem_setOf_eq, mem_iInter, mem_Iic, Spread]
    constructor
    · intro hX i hi c
      exact hX i hi _ (by
        rw [image_Iio_eq_range]
        exact (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨c, rfl⟩)
    · intro hX i hi v hv
      rw [image_Iio_eq_range, Submodule.mem_span_range_iff_exists_fun] at hv
      obtain ⟨c, rfl⟩ := hv
      exact hX i hi c
  rw [h]
  refine isClosed_biInter fun i _ => isClosed_iInter fun c => isClosed_le continuous_const ?_
  have hc : Continuous fun (X : ℕ → Sph n) => (X i : E n) - ∑ j : Fin i, c j • (X j : E n) := by
    refine (continuous_subtype_val.comp (continuous_apply i)).sub ?_
    refine continuous_finsetSum _ fun (j : Fin i) _ => ?_
    exact (continuous_subtype_val.comp (continuous_apply (j : ℕ))).const_smul (c j)
  exact hc.norm

theorem linearIndependent_of_spread {k : ℕ} {s : ℝ} (hs : 0 < s) {X : ℕ → Sph n}
    (hX : Spread k s X) : LinearIndependent ℝ (fun i : Fin (k + 2) => (X i : E n)) := by
  have key : ∀ m ≤ k + 2, LinearIndependent ℝ (fun i : Fin m => (X i : E n)) := by
    intro m
    induction m with
    | zero => intro _; exact linearIndependent_empty_type
    | succ m ih =>
      intro hm
      have heq : (fun i : Fin (m + 1) => (X i : E n)) =
          Fin.snoc (fun i : Fin m => (X i : E n)) (X m : E n) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc]
      rw [heq, linearIndependent_finSnoc]
      refine ⟨ih (by omega), fun hmem => ?_⟩
      rw [← image_Iio_eq_range] at hmem
      have := hX m (by omega) _ hmem
      simp only [sub_self, norm_zero] at this
      linarith
  exact key (k + 2) le_rfl

theorem local_net_of_spread {k : ℕ} {s : ℝ} (hs : 0 < s) {X : ℕ → Sph n}
    (hX : Spread k s X) :
    ∃ U : Submodule ℝ (E n), Module.finrank ℝ U = k + 1 ∧
      ∀ᶠ X' in 𝓝 X, ∃ c : Fin (k + 2) → ℝ, (∀ i, 0 < c i) ∧
        ∑ i, c i • (X' i : E n) ∈ Uᗮ := by
  set x : Fin (k + 2) → E n := fun i => (X i : E n) with hx_def
  have hli : LinearIndependent ℝ x := linearIndependent_of_spread hs hX
  set W := Submodule.span ℝ (Set.range x) with hW_def
  set b : E n := ∑ i, x i with hb_def
  have hbW : b ∈ W := W.sum_mem fun i _ => Submodule.subset_span ⟨i, rfl⟩
  have hb0 : b ≠ 0 := by
    intro h
    have := linearIndependent_iff'.1 hli Finset.univ (fun _ => 1) (by simpa [hb_def] using h)
      ⟨0, by omega⟩ (Finset.mem_univ _)
    exact one_ne_zero this
  set U := (ℝ ∙ b)ᗮ ⊓ W with hU_def
  have hUr : Module.finrank ℝ U = k + 1 := by
    have h1 : Module.finrank ℝ (ℝ ∙ b) + Module.finrank ℝ U = Module.finrank ℝ W :=
      Submodule.finrank_add_inf_finrank_orthogonal ((Submodule.span_singleton_le_iff_mem _ _).2 hbW)
    have hWr : Module.finrank ℝ W = k + 2 := by
      rw [hW_def, finrank_span_eq_card hli, Fintype.card_fin]
    rw [finrank_span_singleton hb0, hWr] at h1
    omega
  refine ⟨U, hUr, ?_⟩
  have hbU : b ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self b)
      (Submodule.mem_inf.1 hu).1
  have : FiniteDimensional ℝ U := inferInstance
  have : CompleteSpace U := inferInstance
  have : CompleteSpace (U →L[ℝ] U) := ContinuousLinearMap.instCompleteSpace
  have : HasSummableGeomSeries (U →L[ℝ] U) := inferInstance
  set Q : E n →L[ℝ] U := U.orthogonalProjectionOnto with hQ_def
  set Φ : (Fin (k + 2) → E n) → (Fin (k + 2) → ℝ) →L[ℝ] U := fun y =>
    ∑ i, (ContinuousLinearMap.proj i).smulRight (Q (y i)) with hΦ_def
  have hΦ : ∀ y c, Φ y c = ∑ i, c i • Q (y i) := by
    intro y c
    simp [hΦ_def, sum_apply]
  -- surjectivity of `Φ x`
  have hsurj : (Φ x : (Fin (k + 2) → ℝ) →ₗ[ℝ] U).range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro u
    have huW : (u : E n) ∈ W := (Submodule.mem_inf.1 u.2).2
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 huW
    refine ⟨c, ?_⟩
    change Φ x c = u
    rw [hΦ]
    simp_rw [← map_smul, ← map_sum, hc]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective _ hsurj
  set Rc : U →L[ℝ] (Fin (k + 2) → ℝ) := LinearMap.toContinuousLinearMap R with hRc_def
  have hΦR : ∀ u, Φ x (Rc u) = u := fun u => by
    have := congrArg (fun g => g u) hR
    simpa [hRc_def] using this
  set M : (Fin (k + 2) → E n) → (U →L[ℝ] U) := fun y => (Φ y).comp Rc with hM_def
  have hMx : M x = 1 := by
    ext1 u
    simp [hM_def, hΦR]
  have hMc : Continuous M := by
    rw [continuous_clm_apply]
    intro u
    simp only [hM_def, ContinuousLinearMap.comp_apply, hΦ]
    exact continuous_finsetSum _ fun i _ =>
      (Q.continuous.comp (continuous_apply i)).const_smul (Rc u i)
  set one : Fin (k + 2) → ℝ := fun _ => 1 with hone
  have hv : Continuous fun y => Φ y one := by
    simp only [hΦ]
    exact continuous_finsetSum _ fun i _ =>
      (Q.continuous.comp (continuous_apply i)).const_smul (one i)
  set lam : (Fin (k + 2) → E n) → (Fin (k + 2) → ℝ) := fun y =>
    one - Rc (Ring.inverse (M y) (Φ y one)) with hlam_def
  have hinv : ContinuousAt (fun y => Ring.inverse (M y)) x := by
    have h1 := NormedRing.inverse_continuousAt (R := U →L[ℝ] U) 1
    rw [Units.val_one, ← hMx] at h1
    exact h1.comp hMc.continuousAt
  have hlamc : ContinuousAt lam x :=
    continuousAt_const.sub (Rc.continuous.continuousAt.comp (hinv.clm_apply hv.continuousAt))
  have hΦx1 : Φ x one = 0 := by
    rw [hΦ]
    simp only [hone, one_smul]
    rw [← map_sum, Submodule.orthogonalProjectionOnto_eq_zero_iff]
    exact hbU
  have hlamx : lam x = one := by
    simp [hlam_def, hΦx1]
  have hev : ∀ᶠ y in 𝓝 x, IsUnit (M y) ∧ ∀ i, 0 < lam y i := by
    have hu : ∀ᶠ y in 𝓝 x, IsUnit (M y) :=
      hMc.continuousAt.eventually (Units.isOpen (R := U →L[ℝ] U).mem_nhds (by rw [hMx]; exact isUnit_one))
    refine hu.and ?_
    · refine eventually_all.2 fun i => ?_
      have hi : ContinuousAt (fun y => lam y i) x := (continuous_apply i).continuousAt.comp hlamc
      have : (0 : ℝ) < lam x i := by rw [hlamx]; simp [hone]
      exact hi.eventually (lt_mem_nhds this)
  have hπ : Continuous fun X' : ℕ → Sph n => fun i : Fin (k + 2) => (X' i : E n) :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply (i : ℕ))
  have hev' := hπ.continuousAt.eventually (show ∀ᶠ y in 𝓝 x, _ from hev)
  filter_upwards [hev'] with X' hX'
  obtain ⟨hunit, hpos⟩ := hX'
  set y : Fin (k + 2) → E n := fun i => (X' i : E n)
  refine ⟨lam y, hpos, ?_⟩
  rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff]
  have h1 : Q (∑ i, lam y i • (X' i : E n)) = Φ y (lam y) := by
    rw [hΦ, map_sum]; simp [y]
  have h2 : Φ y (lam y) = 0 := by
    have hMy : M y * Ring.inverse (M y) = 1 := Ring.mul_inverse_cancel _ hunit
    have : Φ y (Rc (Ring.inverse (M y) (Φ y one))) = Φ y one := by
      have := congrArg (fun g : U →L[ℝ] U => g (Φ y one)) hMy
      simpa [hM_def] using this
    simp only [hlam_def, map_sub, this, sub_self]
  rw [← hQ_def, h1, h2]

theorem exists_submodule_finrank {k : ℕ} (hk : k ≤ n) :
    ∃ U : Submodule ℝ (E n), Module.finrank ℝ U = k + 1 := by
  have hle : k + 1 ≤ n + 1 := by omega
  have hli : LinearIndependent ℝ (fun i : Fin (k + 1) =>
      EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.castLE hle i)) :=
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).orthonormal.linearIndependent.comp _ (Fin.castLE_injective hle)
  exact ⟨_, (finrank_span_eq_card hli).trans (Fintype.card_fin _)⟩

/-- **Klartag's Proposition 3.2 on the sphere.** -/
theorem klartag_pancake_net {k : ℕ} (hk : k < n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (V : ℕ → Submodule ℝ (E n)), (∀ j, Module.finrank ℝ (V j) = k + 1) ∧
      ∀ p : PartitionSpace n N, IsConstrained V p →
        ∀ w ∈ leaves N, SphPancake k δ (piece p w) := by
  set δ' : ℝ := min δ 1 with hδ'_def
  have hδ'0 : 0 < δ' := lt_min hδ one_pos
  have hδ'π : δ' < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three])
  have hs : 0 < Real.sin δ' := Real.sin_pos_of_pos_of_lt_pi hδ'0 (by linarith)
  set K := {X : ℕ → Sph n | Spread k (Real.sin δ') X}
  have hK : IsCompact K := (isClosed_spread k _).isCompact
  choose! U hU hO using fun X (hX : X ∈ K) => local_net_of_spread hs hX
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover _ hO
  obtain ⟨U₀, hU₀⟩ := exists_submodule_finrank hk.le
  set N := t.card
  set e := t.equivFin
  set V : ℕ → Submodule ℝ (E n) := fun j =>
    if h : j < N then U (e.symm ⟨j, h⟩).1 else U₀ with hV_def
  have hVr : ∀ j, Module.finrank ℝ (V j) = k + 1 := by
    intro j
    by_cases h : j < N
    · rw [show V j = U (e.symm ⟨j, h⟩).1 from dif_pos h]
      exact hU _ (htK _ (e.symm ⟨j, h⟩).2)
    · rw [show V j = U₀ from dif_neg h]
      exact hU₀
  refine ⟨N, V, hVr, fun p hp w hw => ?_⟩
  by_contra hnot
  have hnot' : ¬ SphPancake k δ' (piece p w) := fun h => hnot (h.mono (min_le_left _ _))
  obtain ⟨X, hXP, hXs⟩ := exists_spread_of_not_pancake hδ'0 hδ'π hnot'
  obtain ⟨X₀, hX₀t, hXX₀⟩ := mem_iUnion₂.1 (hcov hXs)
  obtain ⟨c, hc, hcU⟩ := hXX₀
  set j : ℕ := (e ⟨X₀, hX₀t⟩ : ℕ) with hj_def
  have hjN : j < N := (e ⟨X₀, hX₀t⟩).2
  have hVj : V j = U X₀ := by
    rw [show V j = U (e.symm ⟨j, hjN⟩).1 from dif_pos hjN]
    have : (⟨j, hjN⟩ : Fin N) = e ⟨X₀, hX₀t⟩ := Fin.ext rfl
    rw [this, Equiv.symm_apply_apply]
  have hw' : w.length = N := mem_leaves.1 hw
  have hN0 : 0 < N := by omega
  -- the convex combination of the `X i` is a point of the cone over the piece
  have hcone := (sphConvex_piece hN0 p (w := w) (by
    rintro rfl; simp at hw'; omega)).2
  set Λ := ∑ i, c i with hΛ
  have hΛ0 : 0 < Λ := Finset.sum_pos (fun i _ => hc i) Finset.univ_nonempty
  have hmem : ∑ i, (c i / Λ) • (X i : E n) ∈ cone (piece p w) := by
    refine hcone.sum_mem (fun i _ => div_nonneg (hc i).le hΛ0.le) ?_ ?_
    · rw [← Finset.sum_div, div_self hΛ0.ne']
    · intro i _
      exact ⟨1, one_pos, X i, hXP i (by omega), by simp⟩
  obtain ⟨τ, hτ, x, hx, hxeq⟩ := hmem
  have hxL : (x : E n) ∈ (V j)ᗮ := by
    rw [hVj]
    have h1 : ∑ i, (c i / Λ) • (X i : E n) = Λ⁻¹ • ∑ i, c i • (X i : E n) := by
      rw [Finset.smul_sum]; congr 1; ext i; rw [smul_smul, div_eq_inv_mul]
    have h2 : (x : E n) = τ⁻¹ • (Λ⁻¹ • ∑ i, c i • (X i : E n)) := by
      rw [← h1, hxeq, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hcU)
  refine piece_avoids_levels p (fun j => (V j)ᗮ) (fun l y hy => ?_) hw' hx hjN hxL
  exact Submodule.inner_right_of_mem_orthogonal (hp l) hy

end Waist
