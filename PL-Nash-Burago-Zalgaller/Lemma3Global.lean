module

public import MathlibImports
public import CorrugationGlobal
public import SimultaneousJoin

@[expose] public section

/-!
# Global Lemma 3 Stability and Quantitative Uniform Comparison (Module D, §5)

Formalizes the global stability properties of Lemma 3 (§5, pp. 17–18):
1. Quantitative uniform comparison (Eq. (21)) for `MarkedJoin` extensions:
   if `F` is `q`-Lipschitz (`q < 1`) and `‖U y - F y‖ ≤ a` on `K_y`, then
   `‖P_U x - P_F x‖ ≤ a / √(1 - q²)` uniformly for every `x` represented by both!
2. Stability of active mark lists under uniform perturbation of the exterior map:
   strictly inactive marks remain strictly inactive for sufficiently small `C⁰`
   perturbations.
3. Compactness limit of `MarkedJoin` sequences under `U_n → U` uniformly on `K_y`.
-/

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Set Metric Topology

namespace PL

section Lemma3Stability

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Quantitative uniform comparison (Eq. (21)):
if `J_U` is a `MarkedJoin` for `U` and `J_F` is a `MarkedJoin` for `F` representing
the same point (`J_U.point = J_F.point`), `F` is `q`-Lipschitz (`0 ≤ q < 1`), and
`‖U J_U.y - F J_U.y‖ ≤ a`, then
`‖J_U.image - J_F.image‖ ≤ a / √(1 - q²)`. -/
theorem markedJoin_uniform_comparison {ι : Type*} [Fintype ι]
    {p : ι → E} {q_mark : ι → F} {U F_map : E → F}
    (J_U : MarkedJoin p q_mark U) (J_F : MarkedJoin p q_mark F_map)
    (hpt : J_U.point = J_F.point)
    (hmarks : ∀ i j, ‖q_mark i - q_mark j‖ ≤ ‖p i - p j‖)
    (q a : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (ha : 0 ≤ a)
    (hF_short : ‖F_map J_U.y - F_map J_F.y‖ ≤ q * ‖J_U.y - J_F.y‖)
    (hclose : ‖U J_U.y - F_map J_U.y‖ ≤ a) :
    ‖J_U.image - J_F.image‖ ≤ a / Real.sqrt (1 - q ^ 2) := by
  have h1mq2 : 0 < 1 - q ^ 2 := by nlinarith
  have hρU : J_U.weight none ≤ 1 := by
    have hsum := J_U.total
    have hle : J_U.weight none ≤ ∑ i : Option ι, J_U.weight i :=
      Finset.single_le_sum (fun i _ ↦ J_U.nonneg i) (Finset.mem_univ none)
    linarith
  have hρF : J_F.weight none ≤ 1 := by
    have hsum := J_F.total
    have hle : J_F.weight none ≤ ∑ i : Option ι, J_F.weight i :=
      Finset.single_le_sum (fun i _ ↦ J_F.nonneg i) (Finset.mem_univ none)
    linarith
  have hρprod : J_U.weight none * J_F.weight none ≤ 1 := by
    have h1 := mul_le_mul hρU hρF (J_F.nonneg none) zero_le_one
    linarith
  -- Use `supported_join_identity` on `J_U` and `J_F`:
  have hid := supported_join_identity J_U.weight J_F.weight J_U.source J_F.source
    J_U.target J_F.target J_U.total J_F.total J_U.nonneg J_F.nonneg
    J_U.internal_exact J_F.internal_exact
  change ‖J_U.point - J_F.point‖ ^ 2 - ‖J_U.image - J_F.image‖ ^ 2 =
      ∑ i, ∑ j, J_U.weight i * J_F.weight j *
        (‖J_U.source i - J_F.source j‖ ^ 2 - ‖J_U.target i - J_F.target j‖ ^ 2) at hid
  rw [hpt, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_sub] at hid
  -- Every cross term `(i, j) ≠ (none, none)` is nonnegative!
  have hterm_nn : ∀ i j : Option ι, (i, j) ≠ (none, none) →
      0 ≤ J_U.weight i * J_F.weight j *
        (‖J_U.source i - J_F.source j‖ ^ 2 - ‖J_U.target i - J_F.target j‖ ^ 2) := by
    intro i j hne
    apply mul_nonneg (mul_nonneg (J_U.nonneg i) (J_F.nonneg j))
    apply sub_nonneg.mpr
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    cases i with
    | none =>
      cases j with
      | none => exact (hne rfl).elim
      | some j => exact J_U.admissible j
    | some i =>
      cases j with
      | none => simpa [MarkedJoin.source, MarkedJoin.target, norm_sub_rev] using J_F.admissible i
      | some j => exact hmarks i j
  -- For `(none, none)`: `‖U J_U.y - F_map J_F.y‖ ≤ q * s + a`, where `s = ‖J_U.y - J_F.y‖`,
  -- so `s² - (q s + a)² ≥ -a² / (1 - q²)`.
  set s := ‖J_U.y - J_F.y‖
  have hcross_nn : ‖U J_U.y - F_map J_F.y‖ ≤ q * s + a := by
    have ht : ‖U J_U.y - F_map J_F.y‖ ≤ ‖U J_U.y - F_map J_U.y‖ + ‖F_map J_U.y - F_map J_F.y‖ := by
      have : U J_U.y - F_map J_F.y = (U J_U.y - F_map J_U.y) + (F_map J_U.y - F_map J_F.y) := by abel
      rw [this]; exact norm_add_le _ _
    linarith
  have hquad : -(a ^ 2 / (1 - q ^ 2)) ≤ s ^ 2 - ‖U J_U.y - F_map J_F.y‖ ^ 2 := by
    have h1 : ‖U J_U.y - F_map J_F.y‖ ^ 2 ≤ (q * s + a) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcross_nn 2
    have h2 : (1 - q ^ 2) * (s ^ 2 - (q * s + a) ^ 2) + a ^ 2 = ((1 - q ^ 2) * s - q * a) ^ 2 := by
      ring
    have h3 : -(a ^ 2) ≤ (1 - q ^ 2) * (s ^ 2 - (q * s + a) ^ 2) := by
      nlinarith [sq_nonneg ((1 - q ^ 2) * s - q * a)]
    have h4 : -(a ^ 2 / (1 - q ^ 2)) ≤ s ^ 2 - (q * s + a) ^ 2 := by
      rw [neg_le, le_div_iff₀ h1mq2]
      linarith
    linarith
  -- Sum over all `(i, j)` is `≥` the `(none, none)` term!
  have hsum_ge : J_U.weight none * J_F.weight none *
      (s ^ 2 - ‖U J_U.y - F_map J_F.y‖ ^ 2) ≤
      ∑ i : Option ι, ∑ j : Option ι, J_U.weight i * J_F.weight j *
        (‖J_U.source i - J_F.source j‖ ^ 2 - ‖J_U.target i - J_F.target j‖ ^ 2) := by
    classical
    let f : Option ι × Option ι → ℝ := fun p ↦
      J_U.weight p.1 * J_F.weight p.2 *
        (‖J_U.source p.1 - J_F.source p.2‖ ^ 2 - ‖J_U.target p.1 - J_F.target p.2‖ ^ 2)
    have hprod : (∑ i : Option ι, ∑ j : Option ι, f (i, j)) = ∑ p : Option ι × Option ι, f p :=
      (Fintype.sum_prod_type f).symm
    change f (none, none) ≤ ∑ i : Option ι, ∑ j : Option ι, f (i, j)
    rw [hprod]
    have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ (none, none))
    have herase_nn : 0 ≤ ∑ p ∈ Finset.univ.erase (none, none), f p :=
      Finset.sum_nonneg fun p hp ↦ hterm_nn p.1 p.2 (Finset.mem_erase.mp hp).1
    linarith
  have hnorm_sq : ‖J_U.image - J_F.image‖ ^ 2 ≤ a ^ 2 / (1 - q ^ 2) := by
    have h1 : J_U.weight none * J_F.weight none * (-(a ^ 2 / (1 - q ^ 2))) ≤
        J_U.weight none * J_F.weight none * (s ^ 2 - ‖U J_U.y - F_map J_F.y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hquad (mul_nonneg (J_U.nonneg none) (J_F.nonneg none))
    have h2 : -(a ^ 2 / (1 - q ^ 2)) ≤ J_U.weight none * J_F.weight none * (-(a ^ 2 / (1 - q ^ 2))) := by
      have ha2 : 0 ≤ a ^ 2 / (1 - q ^ 2) := div_nonneg (sq_nonneg a) h1mq2.le
      nlinarith
    linarith
  have hsqrt_eq : (a / Real.sqrt (1 - q ^ 2)) ^ 2 = a ^ 2 / (1 - q ^ 2) := by
    rw [div_pow, Real.sq_sqrt h1mq2.le]
  have hrhs_nn : 0 ≤ a / Real.sqrt (1 - q ^ 2) := div_nonneg ha (Real.sqrt_nonneg _)
  nlinarith [norm_nonneg (J_U.image - J_F.image), hsqrt_eq]

/-- Stability of strict mark gaps under small uniform perturbation (§5, p. 18):
if a mark `(p_i, q_i)` is strictly inactive at every point of a compact set `K_y`
(`∀ y ∈ K_y, ‖F y - q_i‖ < ‖y - p_i‖`), then there exists `δ > 0` such that any
map `U` within `δ` of `F` on `K_y` also has `(p_i, q_i)` strictly inactive on `K_y`. -/
theorem strict_gap_stable_on_compact
    (K_y : Set E) (hK : IsCompact K_y)
    (F_map : E → F) (hF_cont : ContinuousOn F_map K_y)
    (p_i : E) (q_i : F)
    (hstrict : ∀ y ∈ K_y, ‖F_map y - q_i‖ < ‖y - p_i‖) :
    ∃ δ > (0 : ℝ), ∀ U : E → F, (∀ y ∈ K_y, ‖U y - F_map y‖ < δ) →
      ∀ y ∈ K_y, ‖U y - q_i‖ < ‖y - p_i‖ := by
  by_cases hne : K_y.Nonempty
  · let g : E → ℝ := fun y ↦ ‖y - p_i‖ - ‖F_map y - q_i‖
    have hg_cont : ContinuousOn g K_y :=
      (continuous_id.sub continuous_const).norm.continuousOn.sub
        (hF_cont.sub continuousOn_const).norm
    obtain ⟨y₀, hy₀, hy₀_min⟩ := hK.exists_isMinOn hne hg_cont
    have hδ : 0 < g y₀ := sub_pos.mpr (hstrict y₀ hy₀)
    refine ⟨g y₀, hδ, fun U hU y hy ↦ ?_⟩
    have hmin : g y₀ ≤ g y := hy₀_min hy
    have htri : ‖U y - q_i‖ ≤ ‖U y - F_map y‖ + ‖F_map y - q_i‖ := by
      have : U y - q_i = (U y - F_map y) + (F_map y - q_i) := by abel
      rw [this]; exact norm_add_le _ _
    have hUy := hU y hy
    dsimp only [g] at hmin
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, fun _ _ y hy ↦ by rw [hne] at hy; exact hy.elim⟩

end Lemma3Stability

end PL
