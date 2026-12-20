module

public import HamSandwich.SphereOddDegree.HamSandwich
public import Mathlib

@[expose] public section

/-!
# The ham sandwich theorem for finite point sets in `ℝ^{n+1}`

We derive the discrete ham sandwich theorem from the continuous-measure form
(`SphereOddDegree.HamSandwich.ham_sandwich_measure_param`) by a perturbation/limit
argument: replace each point `a` of a finite set by (Lebesgue measure restricted to) a
small closed ε-ball around `a`, apply the continuous theorem to obtain a bisecting
hyperplane parameter `pₖ` for each `ε = 1/(k+1)`, extract a convergent subsequence
`pₖ → p⋆` from the compact sphere, and read off the discrete bisection at `p⋆`.

## Main result

`ham_sandwich_point_set`: for finite point sets `A₀, …, Aₙ ⊆ ℝ^{n+1}` with at least one
nonempty, there is an affine hyperplane `{x | ⟪w, x⟫ = c}` (with `w ≠ 0`) such that each
open half-space contains at most half of each `Aⱼ`:
`2 * #{a ∈ Aⱼ | c < ⟪w,a⟫} ≤ #Aⱼ` and `2 * #{a ∈ Aⱼ | ⟪w,a⟫ < c} ≤ #Aⱼ`.
-/

open scoped RealInnerProductSpace
open MeasureTheory Metric Filter Topology

noncomputable section

namespace SphereOddDegree.HamSandwich

variable {n : ℕ}

/-
A hyperplane in `ℝ^{n+1}` is Lebesgue-null.
-/
lemma volume_hyperplane_null (w : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ) (hw : w ≠ 0) :
    volume {x : EuclideanSpace ℝ (Fin (n + 1)) | ⟪w, x⟫ = c} = 0 := by
  by_contra h_nonzero;
  -- The set {x | ⟪w, x⟫ = c} is a translate of the kernel of the linear functional ⟪w, ·⟫.
  have h_translate : {x : EuclideanSpace ℝ (Fin (n + 1)) | ⟪w, x⟫ = c} = (fun y => (c / ‖w‖^2) • w + y) '' {x | ⟪w, x⟫ = 0} := by
    ext x; simp;
    simp +decide [ inner_add_right, inner_smul_right, hw, norm_eq_zero ];
    constructor <;> intro h <;> linarith;
  -- The kernel of the linear functional ⟪w, ·⟫ is a subspace of dimension n.
  have h_kernel_dim : ∃ s : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))), s ≠ ⊤ ∧ {x : EuclideanSpace ℝ (Fin (n + 1)) | ⟪w, x⟫ = 0} = s := by
    refine' ⟨ LinearMap.ker ( innerₛₗ ℝ w ), _, _ ⟩;
    · simp_all +decide [ Submodule.eq_top_iff', LinearMap.mem_ker ];
      exact ⟨ w, by simp [ hw ] ⟩;
    · aesop;
  obtain ⟨ s, hs₁, hs₂ ⟩ := h_kernel_dim; simp_all +decide [ Set.image_add_left ] ;
  exact h_nonzero <| by simpa using MeasureTheory.Measure.addHaar_submodule volume s hs₁;

/-
The norm of the spatial part of `p` is at most the norm of `p`.
-/
lemma norm_spatial_le (p : EuclideanSpace ℝ (Fin (n + 2))) : ‖spatial p‖ ≤ ‖p‖ := by
  norm_num [ EuclideanSpace.norm_eq, Fin.sum_univ_succ ];
  exact Real.sqrt_le_sqrt <| le_add_of_nonneg_left <| sq_nonneg _

/-- The perturbed measure of a finite point set: Lebesgue measure restricted to the union
of closed `ε`-balls around its points (as a sum of restrictions). -/
def pmeas (A : Finset (EuclideanSpace ℝ (Fin (n + 1)))) (ε : ℝ) :
    Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
  ∑ a ∈ A, volume.restrict (closedBall a ε)

instance instIsFiniteMeasure_pmeas (A : Finset (EuclideanSpace ℝ (Fin (n + 1)))) (ε : ℝ) :
    IsFiniteMeasure (pmeas A ε) := by
  constructor;
  simp +decide [ pmeas ];
  exact fun x hx => MeasureTheory.measure_closedBall_lt_top

lemma pmeas_apply (A : Finset (EuclideanSpace ℝ (Fin (n + 1)))) (ε : ℝ)
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hS : MeasurableSet S) :
    pmeas A ε S = ∑ a ∈ A, volume (S ∩ closedBall a ε) := by
  unfold pmeas; rw [ MeasureTheory.Measure.finset_sum_apply ] ; aesop;

lemma pmeas_hyperplane_null (A : Finset (EuclideanSpace ℝ (Fin (n + 1)))) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ) (hw : w ≠ 0) :
    pmeas A ε {x | ⟪w, x⟫ = c} = 0 := by
  rw [ pmeas_apply, Finset.sum_eq_zero ];
  · exact fun x hx => MeasureTheory.measure_mono_null ( fun y hy => hy.1 ) ( volume_hyperplane_null w c hw );
  · exact measurableSet_eq_fun ( by exact Continuous.measurable ( by exact Continuous.inner continuous_const continuous_id' ) ) measurable_const

lemma pmeas_univ (A : Finset (EuclideanSpace ℝ (Fin (n + 1)))) (ε : ℝ) :
    pmeas A ε Set.univ
      = A.card • volume (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ε) := by
  rw [ pmeas_apply ];
  · simp +decide [ Set.inter_eq_right.mpr, MeasureTheory.Measure.addHaar_closedBall_center ];
  · exact MeasurableSet.univ

lemma pmeas_ne_zero (A : Finset (EuclideanSpace ℝ (Fin (n + 1)))) {ε : ℝ} (hε : 0 < ε)
    (hA : A.Nonempty) : pmeas A ε ≠ 0 := by
  contrapose! hA with hA_nonempty;
  have := congr_arg ( fun μ => μ Set.univ ) hA_nonempty; norm_num [ pmeas_univ ] at this;
  exact this.resolve_right ( by exact ne_of_gt ( by exact ( Metric.measure_closedBall_pos _ _ hε ) ) )

/-
If `μ` bisects the two closed half-spaces of `p` and the boundary hyperplane is null,
then each closed half-space has exactly half the total mass.
-/
lemma two_mul_measure_posHalf (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (p : EuclideanSpace ℝ (Fin (n + 2)))
    (hb : μ {x | affFun p x = 0} = 0)
    (hbis : μ (posHalf p) = μ {x | affFun p x ≤ 0}) :
    2 * μ (posHalf p) = μ Set.univ ∧ 2 * μ {x | affFun p x ≤ 0} = μ Set.univ := by
  have h_union : μ Set.univ = μ (posHalf p) + μ {x | affFun p x < 0} := by
    convert MeasureTheory.measure_union ?_ ?_ using 1;
    · congr with x ; by_cases hx : affFun p x = 0 <;> simp +decide [ hx, or_comm ];
      · exact hx.ge;
      · exact lt_or_ge _ _ |> Or.imp id fun h => by exact Set.mem_setOf.mpr h;
    · exact Set.disjoint_left.mpr fun x hx₁ hx₂ => hx₂.out.not_ge hx₁.out;
    · exact measurableSet_lt ( continuous_affFun_right p |> Continuous.measurable ) measurable_const;
  have h_eq : μ {x | affFun p x ≤ 0} = μ {x | affFun p x < 0} + μ {x | affFun p x = 0} := by
    rw [ ← MeasureTheory.measure_union ];
    · exact congr_arg _ ( by ext; simp +decide [ le_iff_lt_or_eq, eq_comm ] );
    · exact Set.disjoint_left.mpr fun x hx₁ hx₂ => hx₁.out.ne hx₂.out;
    · exact measurableSet_eq_fun ( by exact Continuous.measurable ( by exact continuous_affFun_right p ) ) measurable_const;
  simp_all +decide [ two_mul ]

/-
If `a` is more than `ε` above the hyperplane of `p` (with `‖p‖ = 1`), then the whole
closed `ε`-ball around `a` lies in the positive half-space.
-/
lemma closedBall_subset_posHalf (p : EuclideanSpace ℝ (Fin (n + 2))) (hp : ‖p‖ = 1)
    (ε : ℝ) (a : EuclideanSpace ℝ (Fin (n + 1))) (ha : ε < affFun p a) :
    closedBall a ε ⊆ posHalf p := by
  intro x hx;
  -- Using `affFun_eq_inner`, `affFun p x - affFun p a = ⟪spatial p, x⟫ - ⟪spatial p, a⟫ = ⟪spatial p, x - a⟫`.
  have h_inner : affFun p x - affFun p a = ⟪spatial p, x - a⟫ := by
    simp +decide [ affFun_eq_inner, inner_sub_right ];
  -- By Cauchy–Schwarz `real_inner_le_norm` / `abs_real_inner_le_norm`, `|⟪spatial p, x - a⟫| ≤ ‖spatial p‖ * ‖x - a‖ ≤ ‖p‖ * ε = ε` (using `norm_spatial_le` and `hp : ‖p‖ = 1`, and `‖x-a‖ ≤ ε`).
  have h_cauchy_schwarz : |⟪spatial p, x - a⟫| ≤ ‖p‖ * ε := by
    refine' le_trans ( abs_real_inner_le_norm _ _ ) _;
    exact mul_le_mul ( norm_spatial_le p ) ( by simpa using hx ) ( by positivity ) ( by positivity );
  exact Set.mem_setOf.mpr ( by nlinarith [ abs_le.mp h_cauchy_schwarz ] )

/-
If `a` is more than `ε` below the hyperplane of `p` (with `‖p‖ = 1`), then the whole
closed `ε`-ball around `a` lies in the (closed) negative half-space.
-/
lemma closedBall_subset_negHalf (p : EuclideanSpace ℝ (Fin (n + 2))) (hp : ‖p‖ = 1)
    (ε : ℝ) (a : EuclideanSpace ℝ (Fin (n + 1))) (ha : affFun p a < -ε) :
    closedBall a ε ⊆ {x | affFun p x ≤ 0} := by
  intro x hx
  have h_inner : affFun p x - affFun p a = ⟪spatial p, x - a⟫ := by
    simp +decide [ affFun_eq_inner, inner_sub_right ]
  have h_cauchy_schwarz : |⟪spatial p, x - a⟫| ≤ ‖p‖ * ε := by
    exact le_trans ( abs_real_inner_le_norm _ _ ) ( mul_le_mul ( norm_spatial_le p ) ( by simpa using hx ) ( by positivity ) ( by positivity ) )
  simp_all +decide [ Set.mem_setOf_eq, abs_le ];
  linarith

/-
Counting bound for a single perturbed problem (positive side): at most half the points
are more than `ε` above a bisecting hyperplane.
-/
lemma count_le_pos (p : Sphere (n + 1)) {ε : ℝ} (hε : 0 < ε)
    (A : Finset (EuclideanSpace ℝ (Fin (n + 1))))
    (hbis : pmeas A ε (posHalf p.val) = pmeas A ε {x | affFun p.val x ≤ 0}) :
    2 * (A.filter (fun a => ε < affFun p.val a)).card ≤ A.card := by
  have h_half : 2 * ∑ a ∈ Finset.filter (fun a => ε < affFun p.val a) A, (volume (closedBall a ε)) ≤ A.card * volume (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ε) := by
    have h_half : ∑ a ∈ Finset.filter (fun a => ε < affFun p.val a) A, (volume (closedBall a ε)) ≤ (pmeas A ε) (posHalf p.val) := by
      rw [ pmeas_apply, Finset.sum_filter ];
      · gcongr;
        split_ifs <;> simp_all +decide [ Set.inter_eq_right.mpr, closedBall_subset_posHalf ];
      · exact measurableSet_posHalf _;
    have h_half : 2 * (pmeas A ε) (posHalf p.val) = (pmeas A ε) Set.univ := by
      apply (two_mul_measure_posHalf (pmeas A ε) p.val (boundary_null (pmeas A ε) (pmeas_hyperplane_null A ε) p.val (by simp)) hbis).left;
    convert mul_le_mul_right ‹∑ a ∈ A with ε < affFun p.val a, volume ( closedBall a ε ) ≤ ( pmeas A ε ) ( posHalf p.val ) › 2 |> le_trans <| h_half.le using 1;
    rw [ pmeas_univ ] ; norm_num [ nsmul_eq_mul ];
  contrapose! h_half; simp_all +decide [ MeasureTheory.Measure.addHaar_closedBall_center ] ;
  rw [ ← mul_assoc ] ; gcongr ; norm_cast;
  · exact ne_of_gt ( Metric.measure_closedBall_pos _ _ hε );
  · exact ne_of_lt ( IsCompact.measure_lt_top ( ProperSpace.isCompact_closedBall _ _ ) );
  · norm_cast

/-
Counting bound for a single perturbed problem (negative side).
-/
lemma count_le_neg (p : Sphere (n + 1)) {ε : ℝ} (hε : 0 < ε)
    (A : Finset (EuclideanSpace ℝ (Fin (n + 1))))
    (hbis : pmeas A ε (posHalf p.val) = pmeas A ε {x | affFun p.val x ≤ 0}) :
    2 * (A.filter (fun a => affFun p.val a < -ε)).card ≤ A.card := by
  have := count_le_pos ( ⟨ -p.val, by simp [ norm_neg ] ⟩ : Sphere ( n + 1 ) ) hε A ?_;
  · convert this using 3 ; simp +decide [ affFun_neg ];
    exact Finset.filter_congr fun x hx => by constructor <;> intro h <;> linarith;
  · simp_all +decide [ posHalf, affFun_neg ]

/-
Limit counting bound (positive side): if bisecting parameters `pₖ` converge to `p⋆` and
the ball radii `εₖ → 0`, then at most half the points are strictly above the limiting
hyperplane.
-/
lemma count_bound_of_limit_pos (A : Finset (EuclideanSpace ℝ (Fin (n + 1))))
    (p : ℕ → Sphere (n + 1)) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (hεlim : Tendsto ε atTop (𝓝 0))
    (pstar : Sphere (n + 1)) (hlim : Tendsto (fun k => (p k).val) atTop (𝓝 pstar.val))
    (hbis : ∀ k, pmeas A (ε k) (posHalf (p k).val)
      = pmeas A (ε k) {x | affFun (p k).val x ≤ 0}) :
    2 * (A.filter (fun a => 0 < affFun pstar.val a)).card ≤ A.card := by
  -- By assumption, $p_k \to p^*$, so for each $a \in A$, $affFun (p_k).val a \to affFun pstar.val a$.
  have h_affFun_conv : ∀ a ∈ A, Filter.Tendsto (fun k => affFun (p k).val a) Filter.atTop (nhds (affFun pstar.val a)) := by
    exact fun a ha => ContinuousAt.tendsto ( show ContinuousAt ( fun p : EuclideanSpace ℝ ( Fin ( n + 2 ) ) => affFun p a ) pstar.val from Continuous.continuousAt <| continuous_affFun_left a ) |> fun h => h.comp hlim;
  -- For each $a \in A$ such that $0 < affFun pstar.val a$, there exists $k₀$ such that for all $k ≥ k₀$, $ε k < affFun (p k).val a$.
  have h_affFun_bound : ∀ a ∈ A, 0 < affFun pstar.val a → ∃ k₀, ∀ k ≥ k₀, ε k < affFun (p k).val a := by
    intro a ha ha_pos
    have h_affFun_bound : Filter.Tendsto (fun k => affFun (p k).val a - ε k) Filter.atTop (nhds (affFun pstar.val a)) := by
      simpa using Filter.Tendsto.sub ( h_affFun_conv a ha ) hεlim;
    exact Filter.eventually_atTop.mp ( h_affFun_bound.eventually ( lt_mem_nhds ha_pos ) ) |> fun ⟨ k₀, hk₀ ⟩ => ⟨ k₀, fun k hk => by linarith [ hk₀ k hk ] ⟩;
  -- Choose $k₀$ covering all $a \in Ppos$.
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, ∀ a ∈ A, 0 < affFun pstar.val a → ∀ k ≥ k₀, ε k < affFun (p k).val a := by
    choose! k₀ hk₀ using h_affFun_bound;
    exact ⟨ Finset.sup A k₀, fun a ha ha' k hk => hk₀ a ha ha' k ( le_trans ( Finset.le_sup ha ) hk ) ⟩;
  exact le_trans ( by exact mul_le_mul_of_nonneg_left ( Finset.card_le_card <| show A.filter ( fun a => 0 < affFun pstar.val a ) ⊆ A.filter ( fun a => ε k₀ < affFun ( p k₀ ).val a ) from fun x hx => Finset.mem_filter.mpr ⟨ Finset.mem_filter.mp hx |>.1, hk₀ x ( Finset.mem_filter.mp hx |>.1 ) ( Finset.mem_filter.mp hx |>.2 ) k₀ le_rfl ⟩ ) zero_le_two ) ( count_le_pos ( p k₀ ) ( hε k₀ ) A ( hbis k₀ ) )

/-
Limit counting bound (negative side).
-/
lemma count_bound_of_limit_neg (A : Finset (EuclideanSpace ℝ (Fin (n + 1))))
    (p : ℕ → Sphere (n + 1)) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (hεlim : Tendsto ε atTop (𝓝 0))
    (pstar : Sphere (n + 1)) (hlim : Tendsto (fun k => (p k).val) atTop (𝓝 pstar.val))
    (hbis : ∀ k, pmeas A (ε k) (posHalf (p k).val)
      = pmeas A (ε k) {x | affFun (p k).val x ≤ 0}) :
    2 * (A.filter (fun a => affFun pstar.val a < 0)).card ≤ A.card := by
  -- Let `Nneg := A.filter (fun a => affFun pstar.val a < 0)`. By `count_le_neg`, we have `2 * Nneg.card ≤ A.card`.
  set Nneg := A.filter (fun a => affFun pstar.val a < 0) with hNneg;
  -- By `Finset.eventually_all` over finite `Nneg` and `Filter.Eventually.exists`, get `k₀` with `∀ a ∈ Nneg, affFun (p k₀).val a < -ε k₀`.
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, ∀ a ∈ Nneg, affFun (p k₀).val a < -ε k₀ := by
    have h_eventually : ∀ a ∈ Nneg, ∀ᶠ k in Filter.atTop, affFun (p k).val a < -ε k := by
      intro a ha
      have h_cont : Filter.Tendsto (fun k => affFun (p k).val a + ε k) Filter.atTop (nhds (affFun pstar.val a + 0)) := by
        exact Filter.Tendsto.add ( continuous_affFun_left a |> Continuous.continuousAt |> fun h => h.tendsto.comp hlim ) hεlim;
      filter_upwards [ h_cont.eventually ( gt_mem_nhds <| show affFun ( pstar : EuclideanSpace ℝ ( Fin ( n + 2 ) ) ) a + 0 < 0 by aesop ) ] with k hk using by linarith;
    simp +zetaDelta at *;
    choose! k₀ hk₀ using h_eventually;
    exact ⟨ Finset.sup Nneg k₀, fun a ha ha' => hk₀ a ha ha' _ <| Finset.le_sup ( f := k₀ ) <| Finset.mem_filter.mpr ⟨ ha, ha' ⟩ ⟩;
  exact le_trans ( Nat.mul_le_mul_left _ ( Finset.card_le_card fun x hx => by aesop ) ) ( count_le_neg ( p k₀ ) ( hε k₀ ) A ( hbis k₀ ) )

/-
Existence of a limiting bisector parameter `p⋆` for a family of finite point sets,
obtained from the continuous theorem applied to shrinking `ε`-ball perturbations and a
subsequence limit on the compact sphere.
-/
lemma exists_limit_bisector
    (A : Fin (n + 1) → Finset (EuclideanSpace ℝ (Fin (n + 1)))) :
    ∃ pstar : Sphere (n + 1),
      (∀ j, 2 * ((A j).filter (fun a => 0 < affFun pstar.val a)).card ≤ (A j).card) ∧
      (∀ j, 2 * ((A j).filter (fun a => affFun pstar.val a < 0)).card ≤ (A j).card) := by
  -- Define the sequence of perturbations ε and the sequence of bisectors p.
  set ε : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
  have hε : ∀ k, 0 < ε k := by
    exact fun k => by positivity;
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp <| Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop;
  by_cases h_empty : ∀ j, A j = ∅;
  · exact ⟨ ⟨ EuclideanSpace.single 0 1, by simp +decide ⟩, by simp +decide [ h_empty ] ⟩;
  · -- Choose a sequence `p : ℕ → Sphere (n+1)` with `hbis : ∀ k j, pmeas (A j)(ε k) (posHalf (p k).val) = pmeas (A j)(ε k) {x | affFun (p k).val x ≤ 0}`.
    obtain ⟨p, hp⟩ : ∃ p : ℕ → Sphere (n + 1), ∀ k j, pmeas (A j) (ε k) (posHalf (p k).val) = pmeas (A j) (ε k) {x | affFun (p k).val x ≤ 0} := by
      have := fun k => ham_sandwich_measure_param ( fun j => pmeas ( A j ) ( ε k ) ) ( fun j w c hw => pmeas_hyperplane_null ( A j ) ( ε k ) w c hw ) ?_;
      · exact ⟨ fun k => Classical.choose ( this k ), fun k j => Classical.choose_spec ( this k ) |>.2 j ⟩;
      · exact not_forall.mp fun h => h_empty fun j => Finset.eq_empty_of_forall_notMem fun x hx => pmeas_ne_zero ( A j ) ( hε k ) ⟨ x, hx ⟩ <| h j;
    -- Extract a convergent subsequence: `isCompact_sphere (0 : EuclideanSpace ℝ (Fin (n+2))) 1 |>.tendsto_subseq (x := fun k => (p k).val) (fun k => (p k).2)` yields `pstarv`, `hmem : pstarv ∈ sphere 0 1`, `φ`, `hφ : StrictMono φ`, and `htend : Tendsto ((fun k => (p k).val) ∘ φ) atTop (𝓝 pstarv)`.
    obtain ⟨pstarv, hmem, φ, hφ, htend⟩ : ∃ pstarv : EuclideanSpace ℝ (Fin (n + 2)), pstarv ∈ Metric.sphere 0 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (fun k => (p (φ k)).val) Filter.atTop (nhds pstarv) := by
      have := isCompact_sphere ( 0 : EuclideanSpace ℝ ( Fin ( n + 2 ) ) ) 1 |>.isSeqCompact fun k => ( p k |>.2 );
      exact this;
    refine' ⟨ ⟨ pstarv, hmem ⟩, _, _ ⟩;
    · intro j; exact count_bound_of_limit_pos ( A j ) ( fun k => p ( φ k ) ) ( fun k => ε ( φ k ) ) ( fun k => hε ( φ k ) ) ( hεlim.comp hφ.tendsto_atTop ) ⟨ pstarv, hmem ⟩ htend ( fun k => hp ( φ k ) j ) ;
    · intro j; exact count_bound_of_limit_neg ( A j ) ( fun k => p ( φ k ) ) ( fun k => ε ( φ k ) ) ( fun k => hε _ ) ( hεlim.comp hφ.tendsto_atTop ) ⟨ pstarv, hmem ⟩ htend ( fun k => hp _ _ ) ;

/-
**Ham sandwich theorem (finite point-set form).**
Given `n+1` finite point sets in `ℝ^{n+1}`, at least one nonempty, there is an affine
hyperplane `{x | ⟪w,x⟫ = c}` with `w ≠ 0` such that each open half-space contains at most
half of every set.
-/
theorem ham_sandwich_point_set
    (A : Fin (n + 1) → Finset (EuclideanSpace ℝ (Fin (n + 1))))
    (hne : ∃ j, (A j).Nonempty) :
    ∃ (w : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ), w ≠ 0 ∧
      ∀ j, 2 * ((A j).filter (fun x => c < ⟪w, x⟫)).card ≤ (A j).card ∧
           2 * ((A j).filter (fun x => ⟪w, x⟫ < c)).card ≤ (A j).card := by
  obtain ⟨ pstar, hcp, hcn ⟩ := exists_limit_bisector A;
  refine' ⟨ spatial pstar.val, -pstar.val 0, _, _ ⟩;
  · intro h;
    -- Since `spatial pstar.val = 0`, we have `pstar.val 0 = ±1`.
    have h_pstar_val_zero : pstar.val 0 = 1 ∨ pstar.val 0 = -1 := by
      have h_pstar_val_zero : ‖pstar.val‖ = 1 := by
        grind +suggestions;
      rw [ EuclideanSpace.norm_eq ] at h_pstar_val_zero;
      unfold spatial at h; simp_all +decide [ Fin.sum_univ_succ ] ;
      simp_all +decide [ funext_iff, Fin.forall_fin_succ ];
    cases' h_pstar_val_zero with h_pstar_val_zero h_pstar_val_zero <;> simp_all +decide [ affFun_eq_inner ];
    · exact absurd ( hcp hne.choose ) ( by linarith [ Finset.card_pos.mpr hne.choose_spec ] );
    · exact hne.elim fun j hj => by linarith [ hcn j, Finset.card_pos.mpr hj ] ;
  · intro j; convert And.intro ( hcp j ) ( hcn j ) using 4 <;> simp +decide [ affFun_eq_inner ] ;
    · exact Finset.filter_congr fun x hx => by constructor <;> intro h <;> linarith;
    · grind

/-- Finite point-set Ham-Sandwich theorem, including the case where every input
set is empty. -/
theorem ham_sandwich_point_set_all
    (A : Fin (n + 1) → Finset (EuclideanSpace ℝ (Fin (n + 1)))) :
    ∃ (w : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ), w ≠ 0 ∧
      ∀ j, 2 * ((A j).filter (fun x => c < ⟪w, x⟫)).card ≤ (A j).card ∧
           2 * ((A j).filter (fun x => ⟪w, x⟫ < c)).card ≤ (A j).card := by
  by_cases hne : ∃ j, (A j).Nonempty
  · exact ham_sandwich_point_set A hne
  · refine ⟨EuclideanSpace.single 0 1, 0, by simp, fun j => ?_⟩
    have hj : A j = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hne ⟨j, ⟨x, hx⟩⟩
    simp [hj]

end SphereOddDegree.HamSandwich
