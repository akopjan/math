module

public import MathlibImports
public import SimultaneousJoin

@[expose] public section

/-!
# Local Lemma 2 (Smooth & PL Cases) and Global Lemma 3 Existence (§§4–5)

Closes the gap between the abstract VI / covering theorems in `SimultaneousJoin.lean`
and the actual local-to-global marked-join existence required by Lemma 3:
1. Exact equivalence between cone VI (17)/(18) and contact + complementary slackness.
2. Smooth Local Lemma 2 (Eq. (18)): local strong monotonicity on `C ∩ closedBall a₀ r`
   gives an interior solution `a(x) ∈ C ∩ ball a₀ r`, upgraded to the full cone `C`
   with quantitative Lipschitz continuity.
3. PL Local Lemma 2 (Eq. (17)): Minty convexity of the solution set + finite face-system
   candidates + `τ → 0⁺` regularization limit gives global existence, uniqueness, and
   continuity of `a(x)` on the local fan.
4. Global Lemma 3 existence via `proper_localHomeo_bijective_of_singleton_fiber` and
   `SimultaneousJoin.lemma3_extension`.
-/

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Set Metric Topology

namespace PL

section ConeVariationalInequality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
/-- Equivalence between the cone variational inequality on `C = polyhedralCone p`
and nonnegativity on generators plus orthogonality to `a` (complementary slackness). -/
theorem vi_polyhedralCone_iff {ι : Type*} [Fintype ι] (p : ι → H)
    {a : H} (ha : a ∈ polyhedralCone p) (v : H) :
    (∀ u ∈ polyhedralCone p, 0 ≤ inner ℝ v (u - a)) ↔
      (∀ i : ι, 0 ≤ inner ℝ v (p i)) ∧ inner ℝ v a = 0 := by
  constructor
  · intro hvi
    have h0 : 0 ≤ inner ℝ v (0 - a) := hvi 0 (zero_mem_polyhedralCone p)
    have hle : inner ℝ v a ≤ 0 := by
      rw [zero_sub, inner_neg_right] at h0; linarith
    have h2a_mem : (2 : ℝ) • a ∈ polyhedralCone p := by
      obtain ⟨lam, hlam, rfl⟩ := ha
      refine ⟨fun i ↦ 2 * lam i, fun i ↦ by linarith [hlam i], ?_⟩
      simp only [mul_smul, ← Finset.smul_sum]
    have h2 : 0 ≤ inner ℝ v ((2 : ℝ) • a - a) := hvi _ h2a_mem
    have hge : 0 ≤ inner ℝ v a := by
      have heq : (2 : ℝ) • a - a = a := by module
      rwa [heq] at h2
    have hzero : inner ℝ v a = 0 := le_antisymm hle hge
    refine ⟨fun i ↦ ?_, hzero⟩
    have hap_mem : a + p i ∈ polyhedralCone p := by
      classical
      obtain ⟨lam, hlam, rfl⟩ := ha
      refine ⟨fun j ↦ lam j + if j = i then 1 else 0, fun j ↦ by
        dsimp only; split_ifs <;> linarith [hlam j], ?_⟩
      simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hi := hvi _ hap_mem
    have heq : a + p i - a = p i := by abel
    rwa [heq] at hi
  · rintro ⟨hgen, hzero⟩ u ⟨lam, hlam, rfl⟩
    rw [inner_sub_right, hzero, sub_zero, inner_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [inner_smul_right]
    exact mul_nonneg (hlam i) (hgen i)

omit [FiniteDimensional ℝ H] in
/-- Upgrade lemma: if `a ∈ C ∩ ball a₀ r` solves the VI on the truncated convex set
`C ∩ closedBall a₀ r`, then `a` solves the VI on the entire convex set `C`. -/
theorem vi_ball_interior_to_full {C : Set H} (hC_conv : Convex ℝ C)
    {a₀ a : H} {r : ℝ} (haC : a ∈ C) (ha_ball : a ∈ Metric.ball a₀ r)
    (v : H) (hvi : ∀ u ∈ C ∩ Metric.closedBall a₀ r, 0 ≤ inner ℝ v (u - a)) :
    ∀ u ∈ C, 0 ≤ inner ℝ v (u - a) := by
  intro u huC
  by_cases hua : u = a
  · rw [hua, sub_self, inner_zero_right]
  · have hpos_norm : 0 < ‖u - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hua)
    have hdist_lt : ‖a - a₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using ha_ball
    let t : ℝ := min 1 ((r - ‖a - a₀‖) / (2 * ‖u - a‖))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (sub_pos.mpr hdist_lt) (by positivity))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    let w : H := (1 - t) • a + t • u
    have hwC : w ∈ C := hC_conv haC huC (sub_nonneg.mpr ht_le1) ht_pos.le (by ring)
    have hw_ball : w ∈ Metric.closedBall a₀ r := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : w - a₀ = (a - a₀) + t • (u - a) := by dsimp [w]; module
      rw [hsub]
      calc ‖(a - a₀) + t • (u - a)‖
          ≤ ‖a - a₀‖ + ‖t • (u - a)‖ := norm_add_le _ _
        _ = ‖a - a₀‖ + t * ‖u - a‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        _ ≤ ‖a - a₀‖ + ((r - ‖a - a₀‖) / (2 * ‖u - a‖)) * ‖u - a‖ := by
            gcongr; exact min_le_right _ _
        _ = ‖a - a₀‖ + (r - ‖a - a₀‖) / 2 := by field_simp [hpos_norm.ne']
        _ ≤ r := by linarith
    have hw_vi := hvi w ⟨hwC, hw_ball⟩
    have hwa : w - a = t • (u - a) := by dsimp [w]; module
    rw [hwa, inner_smul_right] at hw_vi
    exact nonneg_of_mul_nonneg_right hw_vi ht_pos

/-- Smooth Local Lemma 2 (Eq. (18)): given a family `F : E → H → H` that is uniformly
`μ`-strongly monotone and `L_F`-Lipschitz on `C ∩ closedBall a₀ r` for `x ∈ ball x₀ δ`,
Lipschitz in `x` with constant `L_x`, and vanishes at `(x₀, a₀)`, there is a neighborhood
`W = ball x₀ δ'` on which the full cone VI has a unique solution `a(x) ∈ C ∩ ball a₀ r`,
and `x ↦ a(x)` is `(L_x / μ)`-Lipschitz on `W`. -/
theorem smooth_local_vi_existence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set H) (hC_conv : Convex ℝ C) (hC_closed : IsClosed C)
    (F : E → H → H) (x₀ : E) (a₀ : H) (ha₀ : a₀ ∈ C)
    (r δ μ L_F L_x : ℝ) (hr : 0 < r) (hδ : 0 < δ) (hμ : 0 < μ) (hμL : μ ≤ L_F) (hLx : 0 ≤ L_x)
    (hF0 : F x₀ a₀ = 0)
    (hmono : ∀ x ∈ Metric.ball x₀ δ, ∀ a ∈ C ∩ Metric.closedBall a₀ r,
      ∀ b ∈ C ∩ Metric.closedBall a₀ r, μ * ‖a - b‖ ^ 2 ≤ inner ℝ (F x a - F x b) (a - b))
    (hlip : ∀ x ∈ Metric.ball x₀ δ, ∀ a ∈ C ∩ Metric.closedBall a₀ r,
      ∀ b ∈ C ∩ Metric.closedBall a₀ r, ‖F x a - F x b‖ ≤ L_F * ‖a - b‖)
    (hlip_x : ∀ x ∈ Metric.ball x₀ δ, ∀ y ∈ Metric.ball x₀ δ,
      ∀ a ∈ C ∩ Metric.closedBall a₀ r, ‖F x a - F y a‖ ≤ L_x * ‖x - y‖) :
    let δ' := min δ (μ * r / (2 * (L_x + 1)))
    0 < δ' ∧
    ∃ sol : E → H,
      sol x₀ = a₀ ∧
      (∀ x ∈ Metric.ball x₀ δ', sol x ∈ C ∧ sol x ∈ Metric.ball a₀ r ∧
        ∀ u ∈ C, 0 ≤ inner ℝ (F x (sol x)) (u - sol x)) ∧
      (∀ x ∈ Metric.ball x₀ δ', ∀ y ∈ Metric.ball x₀ δ',
        ‖sol x - sol y‖ ≤ (L_x / μ) * ‖x - y‖) := by
  intro δ'
  have hδ'_pos : 0 < δ' := lt_min hδ (div_pos (mul_pos hμ hr) (by linarith))
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  let K : Set H := C ∩ Metric.closedBall a₀ r
  have hK_ne : K.Nonempty := ⟨a₀, ha₀, Metric.mem_closedBall_self hr.le⟩
  have hK_conv : Convex ℝ K := hC_conv.inter (convex_closedBall a₀ r)
  have hK_closed : IsClosed K := hC_closed.inter Metric.isClosed_closedBall
  have hex : ∀ x ∈ Metric.ball x₀ δ, ∃! a ∈ K, ∀ u ∈ K, 0 ≤ inner ℝ (F x a) (u - a) :=
    fun x hx ↦ vi_unique_solution_of_stronglyMonotone K hK_ne hK_conv hK_closed
      (F x) μ L_F hμ hμL (hmono x hx) (hlip x hx)
  classical
  let sol : E → H := fun x ↦ if hx : x ∈ Metric.ball x₀ δ then (hex x hx).choose else a₀
  have hsol_K : ∀ x ∈ Metric.ball x₀ δ, sol x ∈ K := fun x hx ↦ by
    simp only [sol, dite_eq_left hx]; exact (hex x hx).choose_spec.1.1
  have hsol_viK : ∀ x ∈ Metric.ball x₀ δ, ∀ u ∈ K, 0 ≤ inner ℝ (F x (sol x)) (u - sol x) :=
    fun x hx ↦ by simp only [sol, dite_eq_left hx]; exact (hex x hx).choose_spec.1.2
  have hsol_x0 : sol x₀ = a₀ := by
    have hx₀ : x₀ ∈ Metric.ball x₀ δ := Metric.mem_ball_self hδ
    have huniq := (hex x₀ hx₀).choose_spec.2 a₀
      ⟨⟨ha₀, Metric.mem_closedBall_self hr.le⟩, fun u _ ↦ by rw [hF0, inner_zero_left]⟩
    simp only [sol, dite_eq_left hx₀]
    exact huniq.symm
  have hlip_sol : ∀ x ∈ Metric.ball x₀ δ, ∀ y ∈ Metric.ball x₀ δ,
      ‖sol x - sol y‖ ≤ (L_x / μ) * ‖x - y‖ := by
    intro x hx y hy
    have hstab := vi_lipschitz_stability K (F x) (F y) μ hμ (hmono x hx)
      (hsol_K x hx) (hsol_K y hy) (hsol_viK x hx) (hsol_viK y hy)
    have hxy := hlip_x x hx y hy (sol y) (hsol_K y hy)
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ, mul_comm]; linarith
  refine ⟨hδ'_pos, sol, hsol_x0, fun x hx ↦ ?_, fun x hx y hy ↦
    hlip_sol x (Metric.ball_subset_ball hδ'_le hx) y (Metric.ball_subset_ball hδ'_le hy)⟩
  have hxδ : x ∈ Metric.ball x₀ δ := Metric.ball_subset_ball hδ'_le hx
  have hball : sol x ∈ Metric.ball a₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, ← hsol_x0]
    have h1 := hlip_sol x hxδ x₀ (Metric.mem_ball_self hδ)
    have hx_lt : ‖x - x₀‖ < μ * r / (2 * (L_x + 1)) :=
      (dist_eq_norm x x₀ ▸ ((Metric.mem_ball.mp hx).trans_le (min_le_right _ _)))
    have h2 : (L_x / μ) * ‖x - x₀‖ ≤ (L_x / μ) * (μ * r / (2 * (L_x + 1))) :=
      mul_le_mul_of_nonneg_left hx_lt.le (div_nonneg hLx hμ.le)
    have h3 : (L_x / μ) * (μ * r / (2 * (L_x + 1))) < r / 2 := by
      have hsimp : (L_x / μ) * (μ * r / (2 * (L_x + 1))) = (L_x / (L_x + 1)) * (r / 2) := by
        field_simp [hμ.ne', (show L_x + 1 ≠ 0 by linarith)]
      rw [hsimp]
      have hfrac : L_x / (L_x + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      nlinarith
    linarith
  exact ⟨(hsol_K x hxδ).1, hball,
    vi_ball_interior_to_full hC_conv (hsol_K x hxδ).1 hball (F x (sol x)) (hsol_viK x hxδ)⟩

/-- Exact algebraic equivalence for Eq. (18) in shifted coordinates (`y₀ = 0, U 0 = 0`):
if `‖q_i‖ = ‖p_i‖`, `V₀ (p_i) = q_i`, `s (p_i) = 1`, `l y = pr_H y - V₀ᵀ (U y)`,
`e y = (‖U y‖² - ‖y‖²) / 2`, and `F_val = -l y - e y • s_*`, then for every `i`,
`½ (‖U y - q_i‖² - ‖y - p_i‖²) = -inner ℝ F_val (p_i)`. -/
theorem smooth_vi_contact_identity {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (S : Submodule ℝ E) (V₀ : S →ₗᵢ[ℝ] F) (s_star : S)
    (p_i : S) (q_i : F) (hq_eq : V₀ p_i = q_i) (hs_one : inner ℝ s_star p_i = 1)
    (y : E) (Uy : F) :
    let l : S := S.orthogonalProjectionOnto y - V₀.toLinearMap.adjoint Uy
    let e : ℝ := (‖Uy‖ ^ 2 - ‖y‖ ^ 2) / 2
    let F_val : S := -l - e • s_star
    (1 / 2 : ℝ) * (‖Uy - q_i‖ ^ 2 - ‖y - (p_i : E)‖ ^ 2) = -inner ℝ F_val p_i := by
  intro l e F_val
  have hnorm_q : ‖q_i‖ = ‖(p_i : E)‖ := by rw [← hq_eq, V₀.norm_map]; rfl
  have hproj : inner ℝ (S.orthogonalProjectionOnto y) p_i = inner ℝ y (p_i : E) := by
    have hdiff : y - (S.orthogonalProjectionOnto y : E) ∈ Sᗮ := by
      rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff, map_sub,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, sub_self]
    have horth : inner ℝ (y - (S.orthogonalProjectionOnto y : E)) (p_i : E) = 0 := by
      rw [real_inner_comm]; exact (Submodule.mem_orthogonal S _).mp hdiff p_i p_i.2
    rw [inner_sub_left] at horth
    change inner ℝ (S.orthogonalProjectionOnto y : E) (p_i : E) = inner ℝ y (p_i : E)
    linarith
  have hadj : inner ℝ (V₀.toLinearMap.adjoint Uy) p_i = inner ℝ Uy q_i := by
    rw [LinearMap.adjoint_inner_left, LinearIsometry.coe_toLinearMap, hq_eq]
  rw [norm_sub_sq_real, norm_sub_sq_real, hnorm_q]
  dsimp only [F_val, l, e]
  rw [inner_sub_left, inner_neg_left, inner_sub_left, inner_smul_left, conj_trivial,
    hproj, hadj, hs_one]
  ring

/-- Minty's lemma for a continuous monotone operator on a convex set `C`:
the solution set of the VI is convex. -/
theorem vi_solution_set_convex {C : Set H} (hC_conv : Convex ℝ C)
    (F : H → H) (hF_cont : ContinuousOn F C)
    (hmono : ∀ a ∈ C, ∀ b ∈ C, 0 ≤ inner ℝ (F a - F b) (a - b)) :
    Convex ℝ {a ∈ C | ∀ u ∈ C, 0 ≤ inner ℝ (F a) (u - a)} := by
  have hminty : ∀ a ∈ C,
      (∀ u ∈ C, 0 ≤ inner ℝ (F a) (u - a)) ↔ (∀ u ∈ C, 0 ≤ inner ℝ (F u) (u - a)) := by
    intro a ha
    constructor
    · intro hvi u hu
      have hm := hmono u hu a ha
      rw [inner_sub_left] at hm
      linarith [hvi u hu]
    · intro hM u hu
      by_contra hneg
      push Not at hneg
      have hpath : ContinuousOn (fun t : ℝ ↦ inner ℝ (F ((1 - t) • a + t • u)) (u - a))
          (Set.Icc 0 1) := by
        have hmap : ContinuousOn (fun t : ℝ ↦ (1 - t) • a + t • u) (Set.Icc 0 1) := by fun_prop
        have hmaps : Set.MapsTo (fun t : ℝ ↦ (1 - t) • a + t • u) (Set.Icc 0 1) C :=
          fun t ht ↦ hC_conv ha hu (sub_nonneg.mpr ht.2) ht.1 (by ring)
        exact (hF_cont.comp hmap hmaps).inner continuousOn_const
      have hlim : Filter.Tendsto (fun t : ℝ ↦ inner ℝ (F ((1 - t) • a + t • u)) (u - a))
          (𝓝[Set.Icc 0 1] 0) (𝓝 (inner ℝ (F a) (u - a))) := by
        simpa only [sub_zero, one_smul, zero_smul, add_zero] using (hpath 0 ⟨le_rfl, zero_le_one⟩).tendsto
      have hev : ∀ᶠ (t : ℝ) in 𝓝[Set.Icc 0 1] 0, inner ℝ (F ((1 - t) • a + t • u)) (u - a) < 0 :=
        hlim.eventually (gt_mem_nhds hneg)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨ε, hε, hball⟩ := hev
      let t : ℝ := min (1 / 2) (ε / 2)
      have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
      have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, (min_le_left _ _).trans (by norm_num)⟩
      have ht_lt : inner ℝ (F ((1 - t) • a + t • u)) (u - a) < 0 :=
        hball (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)) ht_Icc
      have hwC : (1 - t) • a + t • u ∈ C := hC_conv ha hu (sub_nonneg.mpr ht_Icc.2) ht_pos.le (by ring)
      have hge := hM _ hwC
      have hdiff : ((1 - t) • a + t • u) - a = t • (u - a) := by module
      rw [hdiff, inner_smul_right] at hge
      have := nonneg_of_mul_nonneg_right hge ht_pos
      linarith
  rintro a ⟨haC, ha⟩ b ⟨hbC, hb⟩ s t hs ht hst
  have hcC : s • a + t • b ∈ C := hC_conv haC hbC hs ht hst
  refine ⟨hcC, (hminty _ hcC).mpr fun u hu ↦ ?_⟩
  have hsplit : u - (s • a + t • b) = s • (u - a) + t • (u - b) := by
    have : u = (s + t) • u := by rw [hst, one_smul]
    conv_lhs => rw [this]
    module
  rw [hsplit, inner_add_right, inner_smul_right, inner_smul_right]
  exact add_nonneg (mul_nonneg hs ((hminty a haC).mp ha u hu))
    (mul_nonneg ht ((hminty b hbC).mp hb u hu))

/-- PL Local Lemma 2 (Eq. (17)): for a monotone `L_F`-Lipschitz operator `F` on a closed
convex cone `C` whose regularized solutions `a_τ` (`0 < τ ≤ τ₀`) stay uniformly bounded
by `M_bd` and whose `τ = 0` solution set is finite (from the finitely many invertible
face-piece linear systems), there exists a UNIQUE `a ∈ C` solving the VI with `‖a‖ ≤ M_bd`. -/
theorem pl_local_vi_existence_unique
    (C : Set H) (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) (hC_closed : IsClosed C)
    (F : H → H) (L_F τ₀ M_bd : ℝ) (hLF : 0 ≤ L_F) (hτ₀ : 0 < τ₀) (hM : 0 ≤ M_bd)
    (hmono : ∀ a ∈ C, ∀ b ∈ C, 0 ≤ inner ℝ (F a - F b) (a - b))
    (hlip : ∀ a ∈ C, ∀ b ∈ C, ‖F a - F b‖ ≤ L_F * ‖a - b‖)
    (hreg_bd : ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ a ∈ C,
      (∀ u ∈ C, 0 ≤ inner ℝ (F a + τ • a) (u - a)) → ‖a‖ ≤ M_bd)
    (hfin : ({a ∈ C | ∀ u ∈ C, 0 ≤ inner ℝ (F a) (u - a)}).Finite) :
    ∃! a ∈ C, (∀ u ∈ C, 0 ≤ inner ℝ (F a) (u - a)) ∧ ‖a‖ ≤ M_bd := by
  have hreg : ∀ k : ℕ, ∃ a ∈ C, ‖a‖ ≤ M_bd ∧
      ∀ u ∈ C, 0 ≤ inner ℝ (F a + (τ₀ / ((k : ℝ) + 1)) • a) (u - a) := by
    intro k
    let τ : ℝ := τ₀ / ((k : ℝ) + 1)
    have hτ_pos : 0 < τ := div_pos hτ₀ (by positivity)
    have hτ_le : τ ≤ τ₀ := div_le_self hτ₀.le (by linarith)
    have hG_mono : ∀ a ∈ C, ∀ b ∈ C,
        τ * ‖a - b‖ ^ 2 ≤ inner ℝ ((F a + τ • a) - (F b + τ • b)) (a - b) := by
      intro a ha b hb
      have hsub : (F a + τ • a) - (F b + τ • b) = (F a - F b) + τ • (a - b) := by module
      rw [hsub, inner_add_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
      linarith [hmono a ha b hb]
    have hG_lip : ∀ a ∈ C, ∀ b ∈ C,
        ‖(F a + τ • a) - (F b + τ • b)‖ ≤ (L_F + τ) * ‖a - b‖ := by
      intro a ha b hb
      have hsub : (F a + τ • a) - (F b + τ • b) = (F a - F b) + τ • (a - b) := by module
      rw [hsub]
      calc ‖(F a - F b) + τ • (a - b)‖
          ≤ ‖F a - F b‖ + ‖τ • (a - b)‖ := norm_add_le _ _
        _ ≤ L_F * ‖a - b‖ + τ * ‖a - b‖ := by
            rw [norm_smul, Real.norm_of_nonneg hτ_pos.le]; linarith [hlip a ha b hb]
        _ = (L_F + τ) * ‖a - b‖ := by ring
    obtain ⟨a, ⟨haC, hvi⟩, _⟩ := vi_unique_solution_of_stronglyMonotone C hC_ne hC_conv hC_closed
      (fun z ↦ F z + τ • z) τ (L_F + τ) hτ_pos (by linarith) hG_mono hG_lip
    exact ⟨a, haC, hreg_bd τ hτ_pos hτ_le a haC hvi, hvi⟩
  choose seq hseqC hseq_bd hseq_vi using hreg
  have hcomp : IsCompact (C ∩ Metric.closedBall (0 : H) M_bd) :=
    (isCompact_closedBall 0 M_bd).inter_left hC_closed
  obtain ⟨a₀, ⟨ha₀C, ha₀_ball⟩, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq (fun k ↦ ⟨hseqC k, by simpa [Metric.mem_closedBall, dist_eq_norm] using hseq_bd k⟩)
  have ha₀_bd : ‖a₀‖ ≤ M_bd := by simpa [Metric.mem_closedBall, dist_eq_norm] using ha₀_ball
  have hF_cont : ContinuousOn F C := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (L_F + 1), div_pos hε (by linarith), fun y hy hxy ↦ ?_⟩
    rw [dist_eq_norm] at hxy ⊢
    calc ‖F y - F x‖ ≤ L_F * ‖y - x‖ := hlip y hy x hx
      _ ≤ L_F * (ε / (L_F + 1)) := mul_le_mul_of_nonneg_left hxy.le hLF
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith : (0 : ℝ) < L_F + 1)]; nlinarith
  have ha₀_vi : ∀ u ∈ C, 0 ≤ inner ℝ (F a₀) (u - a₀) := by
    intro u huC
    have hτ_lim : Filter.Tendsto (fun k ↦ τ₀ / ((φ k : ℝ) + 1)) Filter.atTop (𝓝 0) := by
      have hnat : Filter.Tendsto (fun k ↦ (φ k : ℝ) + 1) Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_add (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
          tendsto_const_nhds
      simpa using tendsto_const_nhds.div_atTop hnat
    have hF_lim : Filter.Tendsto (fun k ↦ F (seq (φ k))) Filter.atTop (𝓝 (F a₀)) :=
      (hF_cont a₀ ha₀C).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
          (Filter.Eventually.of_forall fun k ↦ hseqC (φ k)))
    have hterm_lim : Filter.Tendsto
        (fun k ↦ inner ℝ (F (seq (φ k)) + (τ₀ / ((φ k : ℝ) + 1)) • seq (φ k)) (u - seq (φ k)))
        Filter.atTop (𝓝 (inner ℝ (F a₀) (u - a₀))) := by
      have h1 : Filter.Tendsto (fun k ↦ F (seq (φ k)) + (τ₀ / ((φ k : ℝ) + 1)) • seq (φ k))
          Filter.atTop (𝓝 (F a₀ + (0 : ℝ) • a₀)) :=
        hF_lim.add (hτ_lim.smul hφ_lim)
      rw [zero_smul, add_zero] at h1
      exact h1.inner (tendsto_const_nhds.sub hφ_lim)
    exact ge_of_tendsto hterm_lim (Filter.Eventually.of_forall fun k ↦ hseq_vi (φ k) u huC)
  refine ⟨a₀, ⟨ha₀C, ha₀_vi, ha₀_bd⟩, ?_⟩
  intro b ⟨hbC, hb_vi, _⟩
  by_contra hne
  have hconv := vi_solution_set_convex hC_conv F hF_cont hmono
  have hinj : Set.InjOn (fun t : ℝ ↦ (1 - t) • a₀ + t • b) (Set.Icc 0 1) := by
    intro s _ t _ heq
    have hdiff : (s - t) • (b - a₀) = 0 := by
      have : ((1 - s) • a₀ + s • b) - ((1 - t) • a₀ + t • b) = (s - t) • (b - a₀) := by module
      dsimp only at heq; rw [← this, heq, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hne))
  have hmaps : Set.MapsTo (fun t : ℝ ↦ (1 - t) • a₀ + t • b) (Set.Icc 0 1)
      {a ∈ C | ∀ u ∈ C, 0 ≤ inner ℝ (F a) (u - a)} :=
    fun t ht ↦ hconv ⟨ha₀C, ha₀_vi⟩ ⟨hbC, hb_vi⟩ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hinf : (Set.Icc (0 : ℝ) 1).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) ?_ ?_
    · intro i j hij
      have heq : (i : ℝ) + 1 = (j : ℝ) + 1 := by simpa only [one_div, inv_inj] using hij
      exact_mod_cast add_right_cancel heq
    · intro k
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      linarith
  exact hinf ((hfin.subset hmaps.image_subset).of_finite_image hinj)

end ConeVariationalInequality

/-!
## Global Lemma 3 Existence via `proper_localHomeo_bijective_of_singleton_fiber` (§5)
-/

section GlobalLemma3

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Global Lemma 3 existence theorem (§5):
given a preconnected open interior `S_int ⊆ E`, compact admissible exterior `K_y`,
marks `(p, q)` and `1`-Lipschitz `U`, if the positive-weight join manifold
`M = {(x, y) ∈ S_int × K_y | ∃ J : MarkedJoin p q U, J.y = y ∧ 0 < J.weight none ∧ J.point = x}`
has a singleton fiber over a basepoint `b₀ ∈ S_int`, has proper projection `π : M → S_int`,
and admits a local homeomorphism at every `m ∈ M` (supplied by smooth or PL Local Lemma 2),
then EVERY `x ∈ S_int` is represented by a `MarkedJoin`, and `SimultaneousJoin.lemma3_extension`
produces the global `1`-Lipschitz extension `P : closure S_int → F`. -/
theorem lemma3_global_existence_of_local_homeo {ι : Type*} [Fintype ι]
    {p : ι → E} {q : ι → F} {U : E → F}
    (hmarks : ∀ i j, ‖q i - q j‖ ≤ ‖p i - p j‖)
    (hU_lip : LipschitzWith 1 U)
    (K_y : Set E) (hK_y : IsCompact K_y)
    (S_int : Set E) (hS_open : IsOpen S_int) (hS_conn : IsPreconnected S_int)
    (b₀ : E) (hb₀ : b₀ ∈ S_int)
    (hno_bdry : ∀ z ∈ joinParameters p q U K_y, joinProjection p z ∈ S_int → 0 < z.2 none)
    (huniq_b₀ : ∃! y ∈ K_y, ∃ J : MarkedJoin p q U, J.y = y ∧ 0 < J.weight none ∧ J.point = b₀)
    (hloc : ∀ (x₀ : S_int) (y₀ : E),
      (∃ J : MarkedJoin p q U, J.y = y₀ ∧ y₀ ∈ K_y ∧ 0 < J.weight none ∧ J.point = x₀.1) →
      ∃ (V : Set (S_int × E)) (W : Set S_int),
        IsOpen V ∧ IsOpen W ∧ (x₀, y₀) ∈ V ∧ x₀ ∈ W ∧
        (∀ x ∈ W, ∃! y : E, (x, y) ∈ V ∧
          ∃ J : MarkedJoin p q U, J.y = y ∧ y ∈ K_y ∧ 0 < J.weight none ∧ J.point = x.1) ∧
        ∃ sec : S_int → E, ContinuousOn sec W ∧
          ∀ x ∈ W, (x, sec x) ∈ V ∧
            ∃ J : MarkedJoin p q U, J.y = sec x ∧ sec x ∈ K_y ∧ 0 < J.weight none ∧ J.point = x.1) :
    (∀ x ∈ S_int, ∃ J : MarkedJoin p q U, J.y ∈ K_y ∧ 0 < J.weight none ∧ J.point = x) ∧
    ∃ P : closure S_int → F,
      LipschitzWith 1 P ∧
      (∀ x : S_int, ∀ J : MarkedJoin p q U, J.point = x.1 →
        P ⟨x.1, subset_closure x.2⟩ = J.image) := by
  let M_set : Set (S_int × E) :=
    {m | ∃ J : MarkedJoin p q U, J.y = m.2 ∧ m.2 ∈ K_y ∧ 0 < J.weight none ∧ J.point = m.1.1}
  let π : M_set → S_int := fun m ↦ m.1.1
  have : PreconnectedSpace S_int := by
    refine ⟨?_⟩
    intro U₁ U₂ hU₁ hU₂ hcov ⟨a, ha⟩ ⟨b, hb⟩
    rw [isOpen_induced_iff] at hU₁ hU₂
    obtain ⟨V₁, hV₁_open, hV₁_eq⟩ := hU₁
    obtain ⟨V₂, hV₂_open, hV₂_eq⟩ := hU₂
    have hcov_E : S_int ⊆ V₁ ∪ V₂ := by
      intro x hx
      rcases hcov (Set.mem_univ (⟨x, hx⟩ : S_int)) with h1 | h2
      · left; exact (Set.ext_iff.mp hV₁_eq ⟨x, hx⟩).mpr h1
      · right; exact (Set.ext_iff.mp hV₂_eq ⟨x, hx⟩).mpr h2
    obtain ⟨x, hxS, hx1, hx2⟩ := hS_conn V₁ V₂ hV₁_open hV₂_open hcov_E
      ⟨a.1, a.2, (Set.ext_iff.mp hV₁_eq a).mpr ha.2⟩
      ⟨b.1, b.2, (Set.ext_iff.mp hV₂_eq b).mpr hb.2⟩
    exact ⟨⟨x, hxS⟩, Set.mem_univ _, (Set.ext_iff.mp hV₁_eq ⟨x, hxS⟩).mp hx1,
      (Set.ext_iff.mp hV₂_eq ⟨x, hxS⟩).mp hx2⟩
  have : LocallyCompactSpace S_int := by
    refine ⟨fun x n hn ↦ ?_⟩
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hn
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hS_open x.1 x.2
    let r : ℝ := min (r₁ / 2) (r₂ / 2)
    have hr : 0 < r := lt_min (by linarith) (by linarith)
    let s : Set S_int := Metric.closedBall x r
    refine ⟨s, Metric.closedBall_mem_nhds x hr, ?_, ?_⟩
    · intro y hy
      apply hball₁
      rw [Metric.mem_ball]
      have hle : dist y x ≤ r := Metric.mem_closedBall.mp hy
      have hr_lt : r < r₁ := (min_le_left _ _).trans_lt (by linarith)
      exact hle.trans_lt hr_lt
    · have himg_eq : Subtype.val '' s = Metric.closedBall x.1 r := by
        ext z
        constructor
        · rintro ⟨y, hy, rfl⟩; exact Metric.mem_closedBall.mp hy
        · intro hz
          have hzS : z ∈ S_int := hball₂ (lt_of_le_of_lt (Metric.mem_closedBall.mp hz)
            ((min_le_right _ _).trans_lt (by linarith)))
          exact ⟨⟨z, hzS⟩, hz, rfl⟩
      rw [IsEmbedding.subtypeVal.isCompact_iff, himg_eq]
      exact isCompact_closedBall x.1 r
  have : Nonempty M_set := by
    obtain ⟨y₀, hy₀K, J, rfl, hρ, hpt⟩ := huniq_b₀.exists
    exact ⟨⟨(⟨b₀, hb₀⟩, J.y), J, rfl, hy₀K, hρ, hpt⟩⟩
  have hπ_cont : Continuous π := continuous_fst.comp continuous_subtypeVal
  have hπ_proper : ∀ K : Set S_int, IsCompact K → IsCompact (π ⁻¹' K) := by
    intro K hK
    let K_E : Set E := Subtype.val '' K
    have hKE_closed : IsClosed K_E := (hK.image continuous_subtypeVal).isClosed
    let Z_K : Set (E × (Option ι → ℝ)) :=
      joinParameters p q U K_y ∩ joinProjection p ⁻¹' K_E
    have hZK_comp : IsCompact Z_K :=
      (joinParameters_compact p q U K_y hK_y hU_lip.continuous).inter_right
        (hKE_closed.preimage (joinProjection_continuous p))
    have hZK_sub : ∀ z ∈ Z_K, joinProjection p z ∈ S_int := fun z hz ↦ by
      obtain ⟨x, _, hxe⟩ := hz.2; exact hxe ▸ x.2
    let mapZ : Z_K → M_set := fun z ↦
      let J := joinOfParameters p q U K_y z.1 z.2.1
      ⟨(⟨joinProjection p z.1, hZK_sub z.1 z.2⟩, z.1.1),
        J, rfl, z.2.1.1, hno_bdry z.1 z.2.1 (hZK_sub z.1 z.2), J.projection_eq.symm⟩
    have hmapZ_cont : Continuous mapZ := by
      refine Continuous.subtype_mk ?_ _
      refine Continuous.prodMk ?_ (continuous_fst.comp continuous_subtypeVal)
      exact Continuous.subtype_mk ((joinProjection_continuous p).comp continuous_subtypeVal) _
    have himage : π ⁻¹' K = Set.range mapZ := by
      ext m
      constructor
      · intro hm
        obtain ⟨J, hJy, hyK, hρ, hJpt⟩ := m.2
        have hz_mem : (J.y, J.weight) ∈ Z_K :=
          ⟨J.mem_joinParameters K_y (by rwa [hJy]), ⟨m.1.1, hm, by rw [J.projection_eq, hJpt]⟩⟩
        refine ⟨⟨(J.y, J.weight), hz_mem⟩, Subtype.ext (Prod.ext (Subtype.ext ?_) hJy)⟩
        exact J.projection_eq.trans hJpt
      · rintro ⟨z, rfl⟩
        obtain ⟨x, hxK, hxe⟩ := z.2.2
        have : (⟨joinProjection p z.1, hZK_sub z.1 z.2⟩ : S_int) = x := Subtype.ext hxe.symm
        simpa [π, mapZ, this] using hxK
    rw [himage]
    have : CompactSpace Z_K := isCompact_iff_compactSpace.mp hZK_comp
    exact isCompact_range hmapZ_cont
  have hπ_loc : ∀ m : M_set, ∃ (V : Set M_set) (W : Set S_int),
      IsOpen V ∧ IsOpen W ∧ m ∈ V ∧ π m ∈ W ∧
      Set.BijOn π V W ∧ ContinuousOn (Function.invFunOn π V) W := by
    intro m
    classical
    obtain ⟨V₀, W, hV₀, hW, hmV₀, hxW, huniq, sec, hsec_cont, hsec_spec⟩ :=
      hloc m.1.1 m.1.2 m.2
    let V : Set M_set := {a : M_set | a.1 ∈ V₀ ∧ a.1.1 ∈ W}
    have hV_open : IsOpen V :=
      (hV₀.preimage continuous_subtypeVal).inter (hW.preimage hπ_cont)
    have hbij : Set.BijOn π V W := by
      refine ⟨fun a ha ↦ ha.2, fun a ha b hb hab ↦ ?_, fun x hx ↦ ?_⟩
      · have hxa : a.1.1 = b.1.1 := hab
        have ha_eq : a.1 = (b.1.1, a.1.2) := Prod.ext hxa rfl
        have h1 := (huniq b.1.1 hb.2).unique
          ⟨ha_eq ▸ ha.1, ha_eq ▸ a.2⟩ ⟨hb.1, b.2⟩
        exact Subtype.ext (Prod.ext hxa h1)
      · obtain ⟨hsecV, hsecM⟩ := hsec_spec x hx
        exact ⟨⟨(x, sec x), hsecM⟩, ⟨hsecV, hx⟩, rfl⟩
    refine ⟨V, W, hV_open, hW, ⟨hmV₀, hxW⟩, hxW, hbij, ?_⟩
    have hinv_eq : Set.EqOn (Function.invFunOn π V)
        (fun x ↦ if hx : x ∈ W then ⟨(x, sec x), (hsec_spec x hx).2⟩ else m) W := by
      intro x hx
      simp only [dite_eq_left hx]
      have hmem : (⟨(x, sec x), (hsec_spec x hx).2⟩ : M_set) ∈ V := ⟨(hsec_spec x hx).1, hx⟩
      exact Set.InjOn.leftInvOn_invFunOn hbij.2.1 hmem
    refine ContinuousOn.congr ?_ hinv_eq
    have hcont' : ContinuousOn (fun x : S_int ↦ (x, sec x)) W :=
      continuousOn_id.prodMk hsec_cont
    rw [continuousOn_iff_continuous_domRestrict]
    have hsub : Continuous (fun x : W ↦
        (⟨(x.1, sec x.1), (hsec_spec x.1 x.2).2⟩ : M_set)) :=
      Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hcont') _
    refine hsub.congr fun x ↦ by simp only [Set.domRestrict_apply, dite_eq_left x.2]
  have huniq_b₀' : ∃! m₀ : M_set, π m₀ = ⟨b₀, hb₀⟩ := by
    obtain ⟨y₀, ⟨hy₀K, J₀, rfl, hρ₀, hpt₀⟩, hy₀_uniq⟩ := huniq_b₀
    refine ⟨⟨(⟨b₀, hb₀⟩, J₀.y), J₀, rfl, hy₀K, hρ₀, hpt₀⟩, rfl, fun m hm ↦ ?_⟩
    obtain ⟨J, hJy, hyK, hρ, hpt⟩ := m.2
    have hpt' : J.point = b₀ := hpt.trans (congrArg Subtype.val hm)
    have hy_eq : m.1.2 = J₀.y := hy₀_uniq m.1.2 ⟨hyK, J, hJy, hρ, hpt'⟩
    exact Subtype.ext (Prod.ext hm hy_eq)
  have hbij := proper_localHomeo_bijective_of_singleton_fiber π hπ_cont hπ_proper hπ_loc
    ⟨b₀, hb₀⟩ huniq_b₀'
  have hex : ∀ x ∈ S_int, ∃ J : MarkedJoin p q U, J.y ∈ K_y ∧ 0 < J.weight none ∧ J.point = x := by
    intro x hx
    obtain ⟨m, hm⟩ := hbij.2 ⟨x, hx⟩
    obtain ⟨J, hJy, hyK, hρ, hpt⟩ := m.2
    exact ⟨J, hJy ▸ hyK, hρ, hpt.trans (congrArg Subtype.val hm)⟩
  exact ⟨hex, lemma3_extension hmarks hU_lip K_y hK_y S_int
    (fun x hx ↦ let ⟨J, hyK, _, hpt⟩ := hex x hx; ⟨J, hyK, hpt⟩)⟩

end GlobalLemma3

end PL
