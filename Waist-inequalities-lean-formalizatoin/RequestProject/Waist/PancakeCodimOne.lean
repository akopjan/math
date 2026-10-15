module

public import RequestProject.Waist.Main
public import RequestProject.Waist.PancakeNet

/-!
# Theorem 4 in codimension one (`k = n - 1`)

For `k = n - 1` Theorem 4 of the paper follows from Theorem 3 (`gromov_borsuk_ulam`):
an open convex subset of `𝕊ⁿ` of small volume is automatically an `(n - 1, ε)`-pancake.

* `exists_measure_lower_bound_of_spread`: if a set with convex cone contains `n + 1` points that
  are `s`-spread (each at distance `≥ s` from the span of the previous ones), then its volume is
  at least a positive constant `v(s)`.  Proof: the open spherical simplex spanned by the points
  is contained in the set; by Cramer's rule it contains a ball whose radius is locally uniform in
  the points, and the set of spread tuples is compact.
* `sphPancake_of_measure_lt`: sets with convex cone and small volume are spherical
  `(n - 1, δ)`-pancakes.
* `isPancake_of_sphPancake`: an open set with convex cone which is a spherical `(k, δ)`-pancake
  is a `(k, ε)`-pancake in the sense of the paper (`IsPancake`) for `δ ≤ ε`, `δ < π / 2`.
* `pancake_partition_codim_one`: Theorem 4 for `n = k + 1`.
-/

@[expose] public section

noncomputable section

namespace Waist

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal

/-! ### Cramer's rule and open simplices -/

/-- The standard basis of `E (k + 1) = ℝ^{k+2}`. -/
abbrev stdBasisE (k : ℕ) : Module.Basis (Fin (k + 2)) ℝ (E (k + 1)) :=
  (EuclideanSpace.basisFun (Fin (k + 2)) ℝ).toBasis

/-- `det(X with column i replaced by y) · det X`; by Cramer's rule, if it is positive for all
`i`, then `y` lies in the open cone spanned by the columns of `X`. -/
def cramerFn {k : ℕ} (X : Fin (k + 2) → E (k + 1)) (i : Fin (k + 2)) (y : E (k + 1)) : ℝ :=
  (stdBasisE k).det (Function.update X i y) * (stdBasisE k).det X

theorem continuous_det_stdBasisE (k : ℕ) :
    Continuous fun X : Fin (k + 2) → E (k + 1) => (stdBasisE k).det X := by
  simp only [Module.Basis.det_apply]
  apply Continuous.matrix_det
  refine continuous_matrix fun i j => ?_
  simp only [Module.Basis.toMatrix_apply]
  have : Continuous fun v : E (k + 1) => (stdBasisE k).repr v i :=
    (((Finsupp.lapply i).comp (stdBasisE k).repr.toLinearMap)).continuous_of_finiteDimensional
  exact this.comp (continuous_apply j)

theorem Continuous.cramerFn' {α : Type*} [TopologicalSpace α] {k : ℕ}
    {X : α → Fin (k + 2) → E (k + 1)} {y : α → E (k + 1)} (hX : Continuous X)
    (hy : Continuous y) (i : Fin (k + 2)) :
    Continuous fun a => cramerFn (X a) i (y a) := by
  have hd := continuous_det_stdBasisE k
  unfold cramerFn
  exact (hd.comp (hX.update i hy)).mul (hd.comp hX)

/-- If all `cramerFn X i y` are positive, `y` is a positive combination of the `X i`. -/
theorem exists_pos_combination_of_cramerFn_pos {k : ℕ} {X : Fin (k + 2) → E (k + 1)}
    {y : E (k + 1)} (hy : ∀ i, 0 < cramerFn X i y) :
    ∃ t : Fin (k + 2) → ℝ, (∀ i, 0 < t i) ∧ y = ∑ i, t i • X i := by
  set e := stdBasisE k
  have hdet : e.det X ≠ 0 := by
    intro h; have := hy 0; simp [cramerFn, e, h] at this
  have hb := (Module.Basis.is_basis_iff_det e).2 (Ne.isUnit hdet)
  set b := Module.Basis.mk hb.1 (by rw [hb.2]) with hb_def
  have key := fun i =>
    congrArg (fun g => g y) (e.det_smul_mk_coord_eq_det_update hb.1 (by rw [hb.2]) i)
  refine ⟨fun i => b.coord i y, fun i => ?_, ?_⟩
  · have h1 : e.det X * b.coord i y = e.det (Function.update X i y) := by
      simpa using key i
    have h2 := hy i
    unfold cramerFn at h2
    rw [← h1] at h2
    have : 0 < (e.det X) ^ 2 * b.coord i y := by nlinarith
    exact pos_of_mul_pos_right this (sq_nonneg _)
  · conv_lhs => rw [← b.sum_repr y]
    simp [b, Module.Basis.mk_apply]

/-- A unit vector which is a positive combination of points of `S` lies in `S`, if the cone over
`S` is convex. -/
theorem mem_of_pos_combination {k : ℕ} {S : Set (Sph (k + 1))} (hS : Convex ℝ (cone S))
    {X : Fin (k + 2) → Sph (k + 1)} (hX : ∀ i, X i ∈ S) {y : Sph (k + 1)}
    {t : Fin (k + 2) → ℝ} (ht : ∀ i, 0 < t i)
    (hy : (y : E (k + 1)) = ∑ i, t i • (X i : E (k + 1))) : y ∈ S := by
  set T := ∑ i, t i
  have hT : 0 < T := Finset.sum_pos (fun i _ => ht i) Finset.univ_nonempty
  have hmem : ∑ i, (t i / T) • (X i : E (k + 1)) ∈ cone S := by
    refine hS.sum_mem (fun i _ => div_nonneg (ht i).le hT.le) ?_ ?_
    · rw [← Finset.sum_div, div_self hT.ne']
    · intro i _
      exact ⟨1, one_pos, X i, hX i, by simp⟩
  obtain ⟨τ, hτ, x, hx, hxeq⟩ := hmem
  have h1 : (y : E (k + 1)) = (T * τ) • (x : E (k + 1)) := by
    rw [hy, mul_smul, ← hxeq, Finset.smul_sum]
    congr 1; ext1 i; rw [smul_smul, mul_div_cancel₀ _ hT.ne']
  have hn : T * τ = 1 := by
    have := congrArg norm h1
    simp only [norm_smul, Real.norm_eq_abs] at this
    have hy1 : ‖(y : E (k + 1))‖ = 1 := by simp
    have hx1 : ‖(x : E (k + 1))‖ = 1 := by simp
    rw [hy1, hx1, mul_one, abs_of_pos (mul_pos hT hτ)] at this
    exact this.symm
  rw [hn, one_smul] at h1
  rwa [Subtype.ext h1]

theorem mem_of_cramerFn_pos {k : ℕ} {S : Set (Sph (k + 1))} (hS : Convex ℝ (cone S))
    {X : Fin (k + 2) → Sph (k + 1)} (hX : ∀ i, X i ∈ S) {y : Sph (k + 1)}
    (hy : ∀ i, 0 < cramerFn (fun j => (X j : E (k + 1))) i y) : y ∈ S := by
  obtain ⟨t, ht, hyt⟩ := exists_pos_combination_of_cramerFn_pos hy
  exact mem_of_pos_combination hS hX ht hyt

theorem cramerFn_sum_pos {k : ℕ} {X : Fin (k + 2) → E (k + 1)} (hX : LinearIndependent ℝ X)
    (i : Fin (k + 2)) {t : ℝ} (ht : 0 < t) : 0 < cramerFn X i (t • ∑ j, X j) := by
  set e := stdBasisE k
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range X) := by
    rw [hX.span_eq_top_of_card_eq_finrank (by simp)]
  have hdet : e.det X ≠ 0 := by
    have := (Module.Basis.is_basis_iff_det e).1 ⟨hX, top_le_iff.1 hsp⟩
    exact this.ne_zero
  have key := congrArg (fun g => g (t • ∑ j, X j)) (e.det_smul_mk_coord_eq_det_update hX hsp i)
  simp only [LinearMap.smul_apply, smul_eq_mul, MultilinearMap.toLinearMap_apply] at key
  have hc : (Module.Basis.mk hX hsp).coord i (t • ∑ j, X j) = t := by
    have : ∑ j, X j = ∑ j, (Module.Basis.mk hX hsp) j := by simp
    rw [this, map_smul, map_sum]
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp
  rw [hc] at key
  have key2 : e.det X * t = e.det (Function.update X i (t • ∑ j, X j)) := key
  show 0 < e.det (Function.update X i (t • ∑ j, X j)) * e.det X
  rw [← key2]
  have : 0 < (e.det X) ^ 2 := by positivity
  nlinarith

/-- Locally uniform ball in the open simplex spanned by a linearly independent tuple. -/
theorem exists_ball_cramerFn_pos {k : ℕ} (X₀ : Fin (k + 2) → Sph (k + 1))
    (hX₀ : LinearIndependent ℝ (fun i => (X₀ i : E (k + 1)))) :
    ∃ c : Sph (k + 1), ∃ r > 0, ∀ᶠ X in 𝓝 X₀, ∀ y : Sph (k + 1), dist y c < r →
      ∀ i, 0 < cramerFn (fun j => (X j : E (k + 1))) i y := by
  obtain ⟨s₀, hs₀def⟩ : ∃ s₀ : E (k + 1), s₀ = ∑ j, (X₀ j : E (k + 1)) := ⟨_, rfl⟩
  have hs₀ : s₀ ≠ 0 := by
    intro h
    rw [hs₀def] at h
    have := Fintype.linearIndependent_iff.1 hX₀ (fun _ => 1) (by simpa using h) 0
    simp at this
  have hn : 0 < ‖s₀‖ := norm_pos_iff.2 hs₀
  have hcmem : ‖s₀‖⁻¹ • s₀ ∈ Sph (k + 1) := by simp [norm_smul, hn.ne']
  refine ⟨⟨_, hcmem⟩, ?_⟩
  have h0 : ∀ i, 0 < cramerFn (fun j => (X₀ j : E (k + 1))) i (‖s₀‖⁻¹ • s₀) := by
    intro i; rw [hs₀def]; exact cramerFn_sum_pos hX₀ i (inv_pos.2 (hs₀def ▸ hn))
  have hev : ∀ᶠ q in 𝓝 (X₀, (⟨_, hcmem⟩ : Sph (k + 1))), ∀ i,
      0 < cramerFn (fun j => (q.1 j : E (k + 1))) i (q.2 : E (k + 1)) := by
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous fun q : (Fin (k + 2) → Sph (k + 1)) × Sph (k + 1) =>
        cramerFn (fun j => (q.1 j : E (k + 1))) i (q.2 : E (k + 1)) :=
      Continuous.cramerFn' (by fun_prop) (by fun_prop) i
    exact hc.continuousAt.eventually (lt_mem_nhds (h0 i))
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := hev
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.1 hpb
  exact ⟨r, hr, hpa.mono fun X hX y hy => hp hX (hrb hy)⟩

/-! ### Volume of sets containing spread tuples -/

/-- A set of `𝕊^{k+1}` with convex cone containing an `s`-spread tuple of `k + 2` points has
volume at least `v(s) > 0`. -/
theorem exists_measure_lower_bound_of_spread {k : ℕ} {s : ℝ} (hs : 0 < s) :
    ∃ v : ℝ≥0∞, 0 < v ∧ ∀ S : Set (Sph (k + 1)), Convex ℝ (cone S) →
      ∀ X : ℕ → Sph (k + 1), Spread k s X → (∀ i ≤ k + 1, X i ∈ S) →
        v ≤ sphereMeasure (k + 1) S := by
  set K := {X : ℕ → Sph (k + 1) | Spread k s X}
  have hK : IsCompact K := (isClosed_spread k s).isCompact
  let res : (ℕ → Sph (k + 1)) → Fin (k + 2) → Sph (k + 1) := fun X i => X i
  have hres : Continuous res := continuous_pi fun i => continuous_apply _
  have hloc : ∀ X : ℕ → Sph (k + 1), ∃ c : Sph (k + 1), ∃ r > 0, X ∈ K →
      ∀ᶠ Y in 𝓝 X, ∀ y : Sph (k + 1), dist y c < r →
        ∀ i, 0 < cramerFn (fun j => (res Y j : E (k + 1))) i y := by
    intro X
    by_cases hX : X ∈ K
    · obtain ⟨c, r, hr, h⟩ := exists_ball_cramerFn_pos (res X) (linearIndependent_of_spread hs hX)
      exact ⟨c, r, hr, fun _ => hres.continuousAt.eventually h⟩
    · exact ⟨X 0, 1, one_pos, fun h => absurd h hX⟩
  choose c r hr hU using hloc
  obtain ⟨t, -, hcov⟩ := hK.elim_nhds_subcover (fun X => {Y | ∀ y : Sph (k + 1),
    dist y (c X) < r X → ∀ i, 0 < cramerFn (fun j => (res Y j : E (k + 1))) i y})
    (fun X hX => hU X hX)
  haveI : (sphereMeasure (k + 1)).IsOpenPosMeasure := by unfold sphereMeasure; infer_instance
  refine ⟨t.inf fun X => sphereMeasure (k + 1) (Metric.ball (c X) (r X)), ?_, ?_⟩
  · rw [Finset.lt_inf_iff ENNReal.zero_lt_top]
    intro X _
    exact Metric.isOpen_ball.measure_pos _ ⟨c X, Metric.mem_ball_self (hr X)⟩
  · intro S hS X hX hXS
    obtain ⟨X₀, hX₀t, hXU⟩ := mem_iUnion₂.1 (hcov hX)
    refine (Finset.inf_le hX₀t).trans (measure_mono ?_)
    intro y hy
    exact mem_of_cramerFn_pos hS (X := res X) (fun i => hXS i (by omega)) (hXU y hy)

/-- Sets of small volume with convex cone are spherical `(n - 1, δ)`-pancakes. -/
theorem sphPancake_of_measure_lt {k : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2) :
    ∃ v : ℝ≥0∞, 0 < v ∧ ∀ S : Set (Sph (k + 1)), Convex ℝ (cone S) →
      sphereMeasure (k + 1) S < v → SphPancake k δ S := by
  obtain ⟨v, hv, hvS⟩ := exists_measure_lower_bound_of_spread (k := k)
    (Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos]))
  refine ⟨v, hv, fun S hS hSv => ?_⟩
  by_contra hnot
  obtain ⟨X, hXS, hX⟩ := exists_spread_of_not_pancake hδ0 hδ hnot
  exact absurd (hvS S hS X hX hXS) (not_le.2 hSv)

/-! ### From spherical pancakes to pancakes in the sense of the paper -/

/-- An open set with convex cone which is a spherical `(k, δ)`-pancake (`δ < π / 2`) is a
`(k, ε)`-pancake in the sense of the paper for every `ε ≥ δ`.  The convex set `T` is the open
half `{y ∈ F : ⟪w, y⟫ > 0}` of the great sphere of `F`, where `w ∈ F` separates the cone over the
set from `Fᗮ`; the point of `T` near `x` is the normalized orthogonal projection of `x` to `F`. -/
theorem isPancake_of_sphPancake {n k : ℕ} {δ ε : ℝ} (hδε : δ ≤ ε) (hδ : δ < Real.pi / 2)
    {S : Set (Sph n)} (hSo : IsOpen S) (hSc : Convex ℝ (cone S)) (h : SphPancake k δ S) :
    IsPancake k ε S := by
  obtain ⟨F, hF, hFS⟩ := h
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨∅, ⟨⟨basePoint n, by simp⟩, by simp [cone, convex_empty]⟩, ?_, by simp⟩
    rw [Set.image_empty, Submodule.span_empty, finrank_bot]; omega
  have hpos : ∀ x ∈ S, ∃ y : Sph n, (y : E n) ∈ F ∧ Real.cos δ ≤ ⟪(x : E n), (y : E n)⟫ := by
    intro x hx
    obtain ⟨y, hyF, hxy⟩ := hFS x hx
    refine ⟨y, hyF, ?_⟩
    rw [geoDist_eq_arccos] at hxy
    have h1 : |⟪(x : E n), (y : E n)⟫| ≤ 1 := by
      have := abs_real_inner_le_norm (x : E n) (y : E n); simpa using this
    have := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
      (by linarith [Real.pi_pos]) hxy
    rwa [Real.cos_arccos (abs_le.1 h1).1 (abs_le.1 h1).2] at this
  have hδ0 : 0 ≤ δ := by
    obtain ⟨y, -, hxy⟩ := hFS x₀ hx₀
    exact le_trans (InnerProductGeometry.angle_nonneg _ _) hxy
  have hcos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ⟩
  have hdisj : Disjoint (cone S) (Fᗮ : Set (E n)) := by
    rw [Set.disjoint_left]
    rintro z ⟨t, ht, x, hx, rfl⟩ hz
    obtain ⟨y, hyF, hxy⟩ := hpos x hx
    have h0 := Submodule.inner_right_of_mem_orthogonal hyF hz
    rw [real_inner_smul_right, real_inner_comm] at h0
    have : 0 < t * ⟪(x : E n), (y : E n)⟫ := mul_pos ht (hcos.trans_le hxy)
    linarith
  obtain ⟨f, u, hfs, hft⟩ := geometric_hahn_banach_open hSc (isOpen_cone hSo) (Fᗮ).convex hdisj
  have hf0 : ∀ b ∈ Fᗮ, f b = 0 := by
    intro b hb
    by_contra hne
    have := hft (((u - 1) / f b) • b) (Fᗮ.smul_mem _ hb)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this
    linarith
  set g : E n := (InnerProductSpace.toDual ℝ (E n)).symm f
  have hg : ∀ z, ⟪g, z⟫ = f z := fun z => InnerProductSpace.toDual_symm_apply
  have hgF : g ∈ F := by
    rw [← Submodule.orthogonal_orthogonal F, Submodule.mem_orthogonal]
    intro b hb
    rw [real_inner_comm, hg, hf0 b hb]
  set w : E n := -g
  have hwF : w ∈ F := F.neg_mem hgF
  have hu : u ≤ 0 := by simpa using hft 0 (Fᗮ.zero_mem)
  have hwS : ∀ x ∈ S, 0 < ⟪w, (x : E n)⟫ := by
    intro x hx
    have := hfs x ⟨1, one_pos, x, hx, (one_smul _ _).symm⟩
    simp only [w, inner_neg_left, hg]
    linarith
  have hw0 : w ≠ 0 := by
    intro h; have := hwS x₀ hx₀; rw [h, inner_zero_left] at this; exact lt_irrefl _ this
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  set T : Set (Sph n) := {y | (y : E n) ∈ F ∧ 0 < ⟪w, (y : E n)⟫}
  have hcone1 : ∀ z ∈ cone T, z ∈ F ∧ 0 < ⟪w, z⟫ := by
    rintro z ⟨t, ht, y, hy, rfl⟩
    exact ⟨F.smul_mem _ hy.1, by rw [real_inner_smul_right]; exact mul_pos ht hy.2⟩
  have hcone2 : ∀ z, z ∈ F → 0 < ⟪w, z⟫ → z ∈ cone T := by
    intro z hzF hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    refine ⟨‖z‖, hzn, ⟨‖z‖⁻¹ • z, by simp [norm_smul, hzn.ne']⟩,
      ⟨F.smul_mem _ hzF, ?_⟩, ?_⟩
    · rw [real_inner_smul_right]; exact mul_pos (inv_pos.2 hzn) hz
    · simp [smul_smul, hzn.ne']
  refine ⟨T, ⟨⟨⟨‖w‖⁻¹ • w, by simp [norm_smul, hwn.ne']⟩, fun y hy => ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [real_inner_smul_left]; exact (mul_pos (inv_pos.2 hwn) hy.2).le
  · intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    obtain ⟨h1F, h1⟩ := hcone1 z₁ hz₁
    obtain ⟨h2F, h2⟩ := hcone1 z₂ hz₂
    refine hcone2 _ (F.add_mem (F.smul_mem _ h1F) (F.smul_mem _ h2F)) ?_
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rcases ha.lt_or_eq with ha' | ha'
    · nlinarith [mul_nonneg hb h2.le]
    · subst ha'; simp at hab; subst hab; simpa using h2
  · refine le_trans (Submodule.finrank_mono ?_) hF
    rw [Submodule.span_le]
    rintro z ⟨y, hy, rfl⟩
    exact hy.1
  · intro x hx
    set p : E n := F.starProjection (x : E n)
    have hpF : p ∈ F := Submodule.starProjection_apply_mem F _
    have horth : (x : E n) - p ∈ Fᗮ := Submodule.sub_starProjection_mem_orthogonal _
    have hwp : ⟪w, p⟫ = ⟪w, (x : E n)⟫ := by
      have := Submodule.inner_right_of_mem_orthogonal hwF horth
      rw [inner_sub_right] at this; linarith
    have hp0 : p ≠ 0 := by
      intro h; have := hwS x hx; rw [← hwp, h, inner_zero_right] at this
      exact lt_irrefl _ this
    have hpn : 0 < ‖p‖ := norm_pos_iff.2 hp0
    refine ⟨⟨‖p‖⁻¹ • p, by simp [norm_smul, hpn.ne']⟩, ⟨F.smul_mem _ hpF, ?_⟩, ?_⟩
    · show 0 < ⟪w, ‖p‖⁻¹ • p⟫
      rw [real_inner_smul_right, hwp]; exact mul_pos (inv_pos.2 hpn) (hwS x hx)
    · rw [geoDist_eq_arccos]
      show Real.arccos ⟪(x : E n), ‖p‖⁻¹ • p⟫ ≤ ε
      have hxp : ⟪(x : E n), p⟫ = ‖p‖ ^ 2 := by
        have := Submodule.inner_right_of_mem_orthogonal hpF horth
        rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm] at this; linarith
      have hval : ⟪(x : E n), ‖p‖⁻¹ • p⟫ = ‖p‖ := by
        rw [real_inner_smul_right, hxp]; field_simp
      rw [hval]
      obtain ⟨y, hyF, hxy⟩ := hpos x hx
      have hle : Real.cos δ ≤ ‖p‖ := by
        have h1 := Submodule.inner_right_of_mem_orthogonal hyF horth
        rw [inner_sub_right] at h1
        have h2 := real_inner_le_norm p (y : E n)
        have hy1 : ‖(y : E n)‖ = 1 := by simp
        rw [hy1, mul_one] at h2
        have hc1 : ⟪(x : E n), (y : E n)⟫ = ⟪(y : E n), (x : E n)⟫ := real_inner_comm _ _
        have hc2 : ⟪p, (y : E n)⟫ = ⟪(y : E n), p⟫ := real_inner_comm _ _
        linarith
      calc Real.arccos ‖p‖ ≤ Real.arccos (Real.cos δ) := Real.arccos_le_arccos hle
        _ = δ := Real.arccos_cos hδ0 (by linarith [Real.pi_pos])
        _ ≤ ε := hδε

/-! ### Theorem 4 for `n = k + 1` -/

/-- **Theorem 4 in codimension one.**  For `n = k + 1`, every `ε > 0` and every center map `c`,
for all sufficiently large `i` there is a partition of `𝕊ⁿ` into `2^i` open convex pieces which
are `(k, ε)`-pancakes, have the same volume, and whose centers have the same image under `f`.
Derived from Theorem 3 (`gromov_borsuk_ulam`): pieces of volume `vol(𝕊ⁿ) / 2^i` are thin. -/
theorem pancake_partition_codim_one {k : ℕ} (f : C(Sph (k + 1), EuclideanSpace ℝ (Fin k)))
    (c : CenterMap (k + 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ i₀ : ℕ, ∀ i ≥ i₀, ∃ p : PartitionSpace (k + 1) i,
      (∀ w ∈ leaves i, IsPancake k ε (piece p w)) ∧
      (∃ z, ∀ w ∈ leaves i, f (c.toFun (piece p w)) = z) ∧
      (∀ w ∈ leaves i, sphereMeasure (k + 1) (piece p w) =
        sphereMeasure (k + 1) univ / 2 ^ i) := by
  set δ := min ε (Real.pi / 4)
  have hδ0 : 0 < δ := lt_min hε (by positivity)
  have hδ : δ < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  obtain ⟨v, hv, hvS⟩ := sphPancake_of_measure_lt (k := k) hδ0 hδ
  have hlim : Tendsto (fun i : ℕ => sphereMeasure (k + 1) univ / 2 ^ i) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i : ℕ => (2⁻¹ : ℝ≥0∞) ^ i) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)
    have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr (measure_ne_top (sphereMeasure (k + 1)) univ))
    rw [mul_zero] at h2
    refine h2.congr fun i => ?_
    rw [div_eq_mul_inv, ENNReal.inv_pow]
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 ((hlim.eventually (gt_mem_nhds hv)).and
    (eventually_ge_atTop 1))
  refine ⟨i₀, fun i hi => ?_⟩
  obtain ⟨hlt, hi1⟩ := hi₀ i hi
  obtain ⟨p, hvol, hz⟩ := gromov_borsuk_ulam (Nat.lt_succ_self k) f c i
  refine ⟨p, fun w hw => ?_, hz, hvol⟩
  have hw' : w ≠ [] := by
    rintro rfl; rw [mem_leaves] at hw; simp at hw; omega
  have hconv := (sphConvex_piece (by omega) p hw').2
  exact isPancake_of_sphPancake (min_le_left _ _) hδ (isOpen_piece p w) hconv
    (hvS _ hconv (by rw [hvol w hw]; exact hlt))

end Waist
