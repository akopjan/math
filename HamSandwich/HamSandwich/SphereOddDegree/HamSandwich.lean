module

public import HamSandwich.SphereOddDegree.BorsukUlam
public import Mathlib

@[expose] public section

/-!
# The ham sandwich theorem for continuous (finite) measures

Building on the project's `borsuk_ulam` (every continuous `f : Sⁿ⁺¹ → ℝⁿ⁺¹` identifies
some antipodal pair), we prove the **ham sandwich theorem** for finite Borel measures
on `ℝ^{n+1}` whose affine hyperplanes are null:

Given `n+1` finite measures `μ₀, …, μₙ` on `ℝ^{n+1}`, each of which gives measure zero to
every affine hyperplane, and at least one of which is nonzero, there is an affine
hyperplane `{x | ⟪w, x⟫ = c}` (with `w ≠ 0`) that simultaneously bisects all of them:
`μⱼ {x | ⟪w,x⟫ ≤ c} = μⱼ {x | c ≤ ⟪w,x⟫}` for every `j`.

## Strategy

Parametrise oriented affine half-spaces of `ℝ^{n+1}` by the unit sphere
`Sⁿ⁺¹ ⊂ ℝ^{n+2}`: a point `p = (p₀, p₁, …, p_{n+1})` gives the affine functional
`affFun p x = p₀ + ∑ i, p (i+1) · xᵢ` and the closed half-space
`posHalf p = {x | 0 ≤ affFun p x}`.  The map `f : Sⁿ⁺¹ → ℝⁿ⁺¹`,
`f p = (μⱼ (posHalf p)).toReal` is continuous (dominated convergence / a.e. indicator
convergence, using that boundary hyperplanes are null).  Borsuk–Ulam yields a `p` with
`f p = f (-p)`, and since `posHalf (-p) = {x | affFun p x ≤ 0}`, this bisects each `μⱼ`.
The nontriviality hypothesis forces the spatial part of `p` to be nonzero, so the
bisector is a genuine hyperplane.
-/

open scoped RealInnerProductSpace
open MeasureTheory Metric Filter Topology

noncomputable section

namespace SphereOddDegree.HamSandwich

variable {n : ℕ}

/-- The affine functional on `ℝ^{n+1}` determined by a parameter `p ∈ ℝ^{n+2}`:
coordinate `0` is the constant term and coordinates `1 … n+1` the linear part. -/
def affFun (p : EuclideanSpace ℝ (Fin (n + 2))) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  p 0 + ∑ i, p i.succ * x i

/-- The spatial (linear) part of a parameter `p`, as a vector in `ℝ^{n+1}`. -/
def spatial (p : EuclideanSpace ℝ (Fin (n + 2))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (WithLp.equiv 2 _).symm (fun i => p i.succ)

/-- The closed positive half-space `{x | 0 ≤ affFun p x}`. -/
def posHalf (p : EuclideanSpace ℝ (Fin (n + 2))) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | 0 ≤ affFun p x}

@[simp] lemma spatial_apply (p : EuclideanSpace ℝ (Fin (n + 2))) (i : Fin (n + 1)) :
    spatial p i = p i.succ := rfl

lemma affFun_eq_inner (p : EuclideanSpace ℝ (Fin (n + 2)))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    affFun p x = p 0 + ⟪spatial p, x⟫ := by
  simp only [affFun, PiLp.inner_apply, spatial_apply, RCLike.inner_apply, conj_trivial,
    mul_comm]

/-
`affFun p` is continuous in `x` (it is affine).
-/
lemma continuous_affFun_right (p : EuclideanSpace ℝ (Fin (n + 2))) :
    Continuous (fun x => affFun p x) := by
  unfold affFun;
  fun_prop

/-
`affFun · x` is continuous in the parameter `p`.
-/
lemma continuous_affFun_left (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Continuous (fun p => affFun p x) := by
  refine' Continuous.add _ _;
  · exact continuous_apply _ |> Continuous.comp <| continuous_induced_dom;
  · fun_prop

/-
The positive half-space is a measurable set.
-/
lemma measurableSet_posHalf (p : EuclideanSpace ℝ (Fin (n + 2))) :
    MeasurableSet (posHalf p) := by
  convert measurableSet_le measurable_const ( continuous_affFun_right p |> Continuous.measurable ) using 1

/-
Reflecting the parameter negates the affine functional.
-/
lemma affFun_neg (p : EuclideanSpace ℝ (Fin (n + 2))) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    affFun (-p) x = - affFun p x := by
  unfold affFun; simp +decide [ Fin.sum_univ_succ ] ; ring;

/-
The half-space of `-p` is the closed *negative* half-space of `p`.
-/
lemma posHalf_neg (p : EuclideanSpace ℝ (Fin (n + 2))) :
    posHalf (-p) = {x | affFun p x ≤ 0} := by
  ext x; simp [posHalf, affFun_neg]

/-
On the unit sphere, the boundary hyperplane `{x | affFun p x = 0}` is null for any
measure that gives measure zero to every affine hyperplane.
-/
lemma boundary_null (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (hnull : ∀ (w : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ), w ≠ 0 → μ {x | ⟪w, x⟫ = c} = 0)
    (p : EuclideanSpace ℝ (Fin (n + 2))) (hp : ‖p‖ = 1) :
    μ {x | affFun p x = 0} = 0 := by
  by_cases hspatial : spatial p = 0;
  · -- From spatial_apply, p i.succ = 0 for all i. Using ‖p‖ = 1 and EuclideanSpace.norm_eq together with Fin.sum_univ_succ, ‖p‖^2 = (p 0)^2 + ∑ i, (p i.succ)^2 = (p 0)^2, so (p 0)^2 = 1, hence p 0 ≠ 0.
    have hp0_ne_zero : p 0 ≠ 0 := by
      intro h0; have := hp; simp_all +decide [ EuclideanSpace.norm_eq ] ;
      rw [ Fin.sum_univ_succ ] at this ; simp_all +decide;
      simp_all +decide [ funext_iff, spatial ];
    rw [ show { x : EuclideanSpace ℝ ( Fin ( n + 1 ) ) | affFun p x = 0 } = ∅ from Set.eq_empty_of_forall_notMem fun x hx => hp0_ne_zero <| by simpa [ affFun_eq_inner, hspatial ] using hx ] ; norm_num;
  · convert hnull ( spatial p ) ( -p 0 ) hspatial using 3 ; simp +decide [ affFun_eq_inner ];
    exact funext fun x => by rw [ eq_neg_iff_add_eq_zero, add_comm ] ;

/-
The measure of the positive half-space is continuous in the parameter at any point of
the unit sphere.
-/
lemma tendsto_measure_posHalf (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    [IsFiniteMeasure μ]
    (hnull : ∀ (w : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ), w ≠ 0 → μ {x | ⟪w, x⟫ = c} = 0)
    (p₀ : EuclideanSpace ℝ (Fin (n + 2))) (hp₀ : ‖p₀‖ = 1) :
    Tendsto (fun p => μ (posHalf p)) (𝓝 p₀) (𝓝 (μ (posHalf p₀))) := by
  apply_rules [ MeasureTheory.tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure ];
  · exact measurableSet_posHalf p₀;
  · exact fun p => measurableSet_posHalf p;
  · -- Since $p₀$ is a unit vector, $affFun p₀ x = 0$ implies $x$ lies in the hyperplane defined by $p₀$.
    have h_hyperplane : ∀ᵐ x ∂μ, affFun p₀ x ≠ 0 := by
      convert MeasureTheory.measure_eq_zero_iff_ae_notMem.mp ( boundary_null μ hnull p₀ hp₀ ) using 1;
    filter_upwards [ h_hyperplane ] with x hx;
    cases lt_or_gt_of_ne hx <;> simp_all +decide [ posHalf ];
    · filter_upwards [ ( continuous_affFun_left x |> Continuous.continuousAt |> fun h => h.eventually ( gt_mem_nhds ‹_› ) ) ] with p hp using iff_of_false ( by linarith ) ( by linarith );
    · filter_upwards [ ( continuous_affFun_left x |> Continuous.continuousAt |> fun h => h.eventually ( lt_mem_nhds ‹_› ) ) ] with p hp using iff_of_true hp.le ( by linarith )

/-
The real-valued measure of the positive half-space is continuous on the sphere.
-/
lemma continuous_measure_posHalf (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    [IsFiniteMeasure μ]
    (hnull : ∀ (w : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ), w ≠ 0 → μ {x | ⟪w, x⟫ = c} = 0) :
    Continuous (fun p : Sphere (n + 1) => (μ (posHalf p.val)).toReal) := by
  refine' continuous_iff_continuousAt.mpr _;
  intro p₀
  have hp₀ : ‖p₀.val‖ = 1 := by
    simp +decide
  have htend := tendsto_measure_posHalf μ hnull p₀.val hp₀
  have h_cont : ContinuousAt (fun p : EuclideanSpace ℝ (Fin (n + 2)) => (μ (posHalf p)).toReal) p₀.val := by
    convert ENNReal.continuousAt_toReal ( show ( μ ( posHalf p₀.val ) ) ≠ ⊤ from MeasureTheory.measure_ne_top μ _ ) |> Filter.Tendsto.comp <| htend using 1;
  exact h_cont.comp ( continuous_subtype_val.continuousAt )

/-
Continuity of the assembled half-space-measure map.
-/
lemma continuous_hsMap (μ : Fin (n + 1) → Measure (EuclideanSpace ℝ (Fin (n + 1))))
    [∀ j, IsFiniteMeasure (μ j)]
    (hnull : ∀ j (w : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ), w ≠ 0 → μ j {x | ⟪w, x⟫ = c} = 0) :
    Continuous (fun p : Sphere (n + 1) =>
      ((WithLp.equiv 2 _).symm (fun j => (μ j (posHalf p.val)).toReal) :
        EuclideanSpace ℝ (Fin (n + 1)))) := by
  refine' continuous_induced_rng.mpr _;
  refine' continuous_pi _;
  intro j;
  convert continuous_measure_posHalf ( μ j ) ( hnull j ) using 1

/-- The `ℝⁿ⁺¹`-valued Borsuk–Ulam map assembling the half-space measures. -/
def hsMap (μ : Fin (n + 1) → Measure (EuclideanSpace ℝ (Fin (n + 1))))
    [∀ j, IsFiniteMeasure (μ j)]
    (hnull : ∀ j (w : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ), w ≠ 0 → μ j {x | ⟪w, x⟫ = c} = 0) :
    C(Sphere (n + 1), EuclideanSpace ℝ (Fin (n + 1))) :=
  ⟨fun p => (WithLp.equiv 2 _).symm (fun j => (μ j (posHalf p.val)).toReal),
    continuous_hsMap μ hnull⟩

/-
**Ham sandwich theorem (continuous measure form).**
Given `n+1` finite measures on `ℝ^{n+1}`, each vanishing on every affine hyperplane, at
least one of which is nonzero, there is an affine hyperplane `{x | ⟪w,x⟫ = c}` with
`w ≠ 0` bisecting all of them.
-/
theorem ham_sandwich_measure
    (μ : Fin (n + 1) → Measure (EuclideanSpace ℝ (Fin (n + 1))))
    [∀ j, IsFiniteMeasure (μ j)]
    (hnull : ∀ j (w : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ), w ≠ 0 → μ j {x | ⟪w, x⟫ = c} = 0)
    (hne : ∃ j, μ j ≠ 0) :
    ∃ (w : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ), w ≠ 0 ∧
      ∀ j, μ j {x | ⟪w, x⟫ ≤ c} = μ j {x | c ≤ ⟪w, x⟫} := by
  obtain ⟨ p, hp ⟩ := borsuk_ulam ( hsMap μ hnull );
  -- By definition of `hsMap`, we have `hsMap μ hnull p = hsMap μ hnull (-p)` implies `μ j (posHalf p.val) = μ j {x | affFun p.val x ≤ 0}` for all `j`.
  have h_eq : ∀ j, (μ j (posHalf p.val)) = (μ j {x | affFun p.val x ≤ 0}) := by
    intro j
    have h_eq : (μ j (posHalf p.val)).toReal = (μ j (posHalf (-p.val))).toReal := by
      convert congr_arg ( fun x : EuclideanSpace ℝ ( Fin ( n + 1 ) ) => x j ) hp using 1;
    rw [ ENNReal.toReal_eq_toReal_iff ] at h_eq;
    cases h_eq <;> simp_all +decide [ posHalf_neg ];
  by_cases hw : spatial p.val = 0 <;> simp_all +decide [ posHalf, affFun_eq_inner ];
  · -- Since `spatial p.val = 0`, we have `p.val 0 = ±1`.
    have hp0 : p.val 0 = 1 ∨ p.val 0 = -1 := by
      have hp0 : (p.val 0)^2 = 1 := by
        have hp0 : ‖p.val‖^2 = (p.val 0)^2 + ∑ i : Fin (n + 1), (spatial p.val i)^2 := by
          rw [ EuclideanSpace.norm_eq ] ; simp +decide [ Fin.sum_univ_succ, spatial ] ; ring_nf!;
          rw [ Real.sq_sqrt ( add_nonneg ( add_nonneg ( sq_nonneg _ ) ( sq_nonneg _ ) ) ( Finset.sum_nonneg fun _ _ => sq_nonneg _ ) ) ];
        simp_all +decide;
      exact sq_eq_one_iff.mp hp0;
    cases hp0 <;> simp_all +decide;
    · obtain ⟨ j, hj ⟩ := hne; specialize h_eq j; norm_num at h_eq;
      contradiction;
    · obtain ⟨ j, hj ⟩ := hne; specialize h_eq j; norm_num at h_eq;
      exact False.elim <| hj <| MeasureTheory.Measure.ext fun s => by rw [ eq_comm ] at h_eq; aesop;
  · refine' ⟨ spatial p, hw, -p.val 0, fun j => _ ⟩;
    convert h_eq j |> Eq.symm using 4;
    · constructor <;> intro <;> linarith;
    · constructor <;> intro <;> linarith!

/-- Ham-Sandwich theorem for hyperplane-null finite measures, including the case
where all measures are zero. -/
theorem ham_sandwich_measure_hyperplane_null
    (μ : Fin (n + 1) → Measure (EuclideanSpace ℝ (Fin (n + 1))))
    [∀ j, IsFiniteMeasure (μ j)]
    (hnull : ∀ j (w : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ),
      w ≠ 0 → μ j {x | ⟪w, x⟫ = c} = 0) :
    ∃ (w : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ), w ≠ 0 ∧
      ∀ j, μ j {x | ⟪w, x⟫ ≤ c} = μ j {x | c ≤ ⟪w, x⟫} := by
  by_cases hne : ∃ j, μ j ≠ 0
  · exact ham_sandwich_measure μ hnull hne
  · refine ⟨EuclideanSpace.single 0 1, 0, by simp, fun j => ?_⟩
    have hj : μ j = 0 := by
      by_contra hj
      exact hne ⟨j, hj⟩
    simp [hj]

/-
**Ham sandwich theorem, sphere-parametrised form.**  Under the same hypotheses as
`ham_sandwich_measure`, there is a unit parameter `p` with nonzero spatial part such that
the closed positive and negative half-spaces of `p` have equal measure under every `μ j`.
This is the form used to derive the discrete (point-set) ham sandwich theorem.
-/
theorem ham_sandwich_measure_param
    (μ : Fin (n + 1) → Measure (EuclideanSpace ℝ (Fin (n + 1))))
    [∀ j, IsFiniteMeasure (μ j)]
    (hnull : ∀ j (w : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ), w ≠ 0 → μ j {x | ⟪w, x⟫ = c} = 0)
    (hne : ∃ j, μ j ≠ 0) :
    ∃ p : Sphere (n + 1), spatial p.val ≠ 0 ∧
      ∀ j, μ j (posHalf p.val) = μ j {x | affFun p.val x ≤ 0} := by
  obtain ⟨ p, hp ⟩ := borsuk_ulam ( hsMap μ hnull );
  refine' ⟨ p, _, _ ⟩ <;> simp_all +decide [ funext_iff, hsMap ];
  · contrapose! hne; have := p.2; simp_all +decide ;
    -- Since `spatial p = 0`, we have `p.val = (p.val 0) • e₀` for some scalar `p.val 0`.
    obtain ⟨c, hc⟩ : ∃ c : ℝ, p.val = c • EuclideanSpace.single 0 1 := by
      use p.val 0; ext i; by_cases hi : i = 0 <;> simp_all +decide [ spatial ] ;
      induction i using Fin.inductionOn <;> simp_all +decide [ funext_iff ];
    -- Since `p` is a unit vector, we have `|c| = 1`, so `c = 1` or `c = -1`.
    have hc_abs : |c| = 1 := by
      have := p.2; simp_all +decide [ norm_smul ] ;
    have hc_cases : c = 1 ∨ c = -1 := by
      exact eq_or_eq_neg_of_abs_eq hc_abs
    cases' hc_cases with hc_pos hc_neg;
    · simp_all +decide [ posHalf ];
      intro j; specialize hp j; simp_all +decide [ affFun ] ;
      norm_num at hp;
      rw [ ENNReal.toReal_eq_zero_iff ] at hp ; aesop;
    · intro j; specialize hp j; simp_all +decide [ posHalf ] ;
      simp_all +decide [ affFun ];
      norm_num at hp;
      rw [ eq_comm, ENNReal.toReal_eq_zero_iff ] at hp ; aesop;
  · intro j; specialize hp j; rw [ ENNReal.toReal_eq_toReal_iff' ] at hp <;> simp_all +decide [ posHalf_neg ] ;

end SphereOddDegree.HamSandwich
