module

public import MathlibImports

@[expose] public section

open Set Topology Metric
namespace PL

/-- **Step 8.4b (B5 helper)**: A continuous map on a convex set that is `1`-Lipschitz on each piece
of a finite closed cover is globally `1`-Lipschitz on the convex set. -/
theorem lipschitzOn_of_finite_closed_cover {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Set E} (hB : Convex ℝ B) {U : E → F} (hU : ContinuousOn U B)
    {k : ℕ} {Q : Fin k → Set E} (hQ_closed : ∀ j, IsClosed (Q j))
    (hcov : B ⊆ ⋃ j, Q j)
    (hlip : ∀ j, ∀ x ∈ Q j ∩ B, ∀ y ∈ Q j ∩ B, ‖U x - U y‖ ≤ ‖x - y‖) :
    ∀ x ∈ B, ∀ y ∈ B, ‖U x - U y‖ ≤ ‖x - y‖ := by
  intro x hx y hy
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ B := fun t ht ↦
    hB hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
  have hγ_dist : ∀ s t : ℝ, ‖γ t - γ s‖ = |t - s| * ‖y - x‖ := fun s t ↦ by
    have heq : γ t - γ s = (t - s) • (y - x) := by dsimp only [γ]; module
    rw [heq, norm_smul, Real.norm_eq_abs]
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | ‖U (γ t) - U x‖ ≤ t * ‖y - x‖}
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    have : γ 0 = x := by simp [γ]
    simp [this]
  have hS_bdd : BddAbove S := ⟨1, fun t ht ↦ ht.1.2⟩
  let s : ℝ := sSup S
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_csSup hS_bdd h0S, csSup_le ⟨0, h0S⟩ fun t ht ↦ ht.1.2⟩
  have hUγ_cont : ContinuousOn (fun t ↦ U (γ t)) (Set.Icc 0 1) :=
    hU.comp hγ_cont.continuousOn fun t ht ↦ hγ_mem t ht
  have hS_closed : IsClosed S := by
    have h1 : IsClosed (Set.Icc (0 : ℝ) 1) := isClosed_Icc
    have h2 : ContinuousOn (fun t ↦ ‖U (γ t) - U x‖ - t * ‖y - x‖) (Set.Icc 0 1) :=
      (hUγ_cont.sub continuousOn_const).norm.sub (continuousOn_id.mul continuousOn_const)
    have h3 : S = {t ∈ Set.Icc (0 : ℝ) 1 | (fun t ↦ ‖U (γ t) - U x‖ - t * ‖y - x‖) t ≤ 0} := by
      ext t; simp [S]
    rw [h3]
    exact h2.preimage_isClosed_of_isClosed h1 isClosed_Iic
  have hs_S : s ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
  by_cases hs1 : s = 1
  · have h1S : (1 : ℝ) ∈ S := hs1 ▸ hs_S
    have hγ1 : γ 1 = y := by simp [γ]
    have hle : ‖U y - U x‖ ≤ ‖y - x‖ := by simpa [S, hγ1] using h1S.2
    rwa [norm_sub_rev (U y) (U x), norm_sub_rev y x] at hle
  · exfalso
    have hs_lt : s < 1 := lt_of_le_of_ne hs_mem.2 hs1
    -- For every `m : ℕ`, `t_m = s + (1 - s) / (m + 2) ∈ (s, 1]` lies in some `Q (j m)`.
    let tseq : ℕ → ℝ := fun m ↦ s + (1 - s) / ((m : ℝ) + 2)
    have htseq_mem : ∀ m, tseq m ∈ Set.Icc (0 : ℝ) 1 := fun m ↦ by
      have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hdiv : (1 - s) / ((m : ℝ) + 2) ≤ 1 - s := div_le_self (by linarith) (by linarith)
      exact ⟨by linarith [hs_mem.1, div_pos (sub_pos.mpr hs_lt) hm], by linarith⟩
    have htseq_gt : ∀ m, s < tseq m := fun m ↦ by
      have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      linarith [div_pos (sub_pos.mpr hs_lt) hm]
    have htseq_tendsto : Filter.Tendsto tseq Filter.atTop (nhds s) := by
      have h0 : Filter.Tendsto (fun m : ℕ ↦ (1 - s) / ((m : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa [tseq] using tendsto_const_nhds.add h0
    -- By pigeonhole over `Fin k`, some `j₀` contains infinitely many `γ (tseq m)`.
    have hpick : ∀ m, ∃ j : Fin k, γ (tseq m) ∈ Q j := fun m ↦
      Set.mem_iUnion.mp (hcov (hγ_mem (tseq m) (htseq_mem m)))
    choose jseq hjseq using hpick
    obtain ⟨j₀, hj₀_inf⟩ := Finite.exists_infinite_fiber jseq
    have hfreq : ∃ᶠ m in Filter.atTop, jseq m = j₀ := by
      rw [Filter.frequently_atTop]
      intro M
      have hne : ((jseq ⁻¹' {j₀}) \ Set.Iio M).Nonempty :=
        ((Set.infinite_coe_iff.mp hj₀_inf).diff (Set.finite_lt_nat M)).nonempty
      obtain ⟨m, hm1, hm2⟩ := hne
      exact ⟨m, not_lt.mp hm2, hm1⟩
    -- Since `Q j₀` is closed and `γ (tseq m) → γ s`, we get `γ s ∈ Q j₀`.
    have hγs_Q : γ s ∈ Q j₀ :=
      (hQ_closed j₀).mem_of_frequently_of_tendsto
        (hfreq.mono fun m hm ↦ hm ▸ hjseq m) (hγ_cont.continuousAt.tendsto.comp htseq_tendsto)
    -- Pick any `m` with `jseq m = j₀`: then `tseq m ∈ S`, contradicting `s = sSup S`.
    obtain ⟨m, _, hm⟩ := (Filter.frequently_atTop.mp hfreq) 0
    have htm_Q : γ (tseq m) ∈ Q j₀ := hm ▸ hjseq m
    have hstep := hlip j₀ (γ (tseq m)) ⟨htm_Q, hγ_mem _ (htseq_mem m)⟩
      (γ s) ⟨hγs_Q, hγ_mem s hs_mem⟩
    rw [hγ_dist, abs_of_pos (sub_pos.mpr (htseq_gt m))] at hstep
    have htm_S : tseq m ∈ S := by
      refine ⟨htseq_mem m, ?_⟩
      calc ‖U (γ (tseq m)) - U x‖
          ≤ ‖U (γ (tseq m)) - U (γ s)‖ + ‖U (γ s) - U x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (tseq m - s) * ‖y - x‖ + s * ‖y - x‖ := add_le_add hstep hs_S.2
        _ = tseq m * ‖y - x‖ := by ring
    exact not_lt.mpr (le_csSup hS_bdd htm_S) (htseq_gt m)


end PL

namespace PL
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A sufficiently close local short approximation of a uniformly
strictly short map is short on the entire compact set, even when the
compact set is disconnected or nonconvex. -/
theorem short_on_compact_buffer
    (K : Set E) (hK : IsCompact K) (O : Set E) (hO : IsOpen O) (hKO : K ⊆ O)
    (F₀ : E → F) (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1)
    (hF : ∀ x ∈ K, ∀ y ∈ K, dist (F₀ x) (F₀ y) ≤ c*dist x y) :
    ∃ ε > 0, ∀ U : E → F,
      (∀ x ∈ K, dist (U x) (F₀ x) ≤ ε) →
      (∀ B : Set E, Convex ℝ B → B ⊆ O → LipschitzOnWith 1 U B) →
      LipschitzOnWith 1 U K := by
  obtain ⟨r,hr,hsub⟩ := hK.exists_cthickening_subset_open hO hKO
  refine ⟨(1-c)*r/2,by positivity,?_⟩
  intro U hU hloc
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  simp only [NNReal.coe_one,one_mul]
  by_cases h : dist x y ≤ r
  · let B := closedBall x r
    have hB : B ⊆ O := (closedBall_subset_cthickening hx r).trans hsub
    have h₁ := (hloc B (convex_closedBall x r) hB).dist_le_mul x (mem_closedBall_self hr.le)
      y (by rw [mem_closedBall,dist_comm]; exact h)
    simpa using h₁
  · calc
      dist (U x) (U y) ≤ dist (U x) (F₀ x) + dist (F₀ x) (F₀ y) + dist (F₀ y) (U y) :=
        (dist_triangle (U x) (F₀ x) (U y)).trans (by linarith [dist_triangle (F₀ x) (F₀ y) (U y)])
      _ ≤ (1-c)*r + c*dist x y := by linarith [hU x hx,hU y hy,hF x hx y hy,dist_comm (F₀ y) (U y)]
      _ ≤ dist x y := by nlinarith [mul_nonneg (sub_nonneg.mpr hc'.le) (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))]

/-- The finite convex-piece output of the flat lemma has the shortness
required by Lemma 3 on a smaller compact admissible set. -/
theorem flat_approx_short_on_compact {ι : Type*} [Fintype ι]
    (K : Set E) (hK : IsCompact K) (O : Set E) (hO : IsOpen O) (hKO : K ⊆ O)
    (F₀ : E → F) (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1)
    (hF : ∀ x ∈ K, ∀ y ∈ K, dist (F₀ x) (F₀ y) ≤ c*dist x y) :
    ∃ ε > 0, ∀ (U : E → F) (Q : ι → Set E) (aff : ι → E →ᵃ[ℝ] F),
      ContinuousOn U O → O ⊆ ⋃ i, Q i → (∀ i, IsClosed (Q i)) →
      (∀ i, Isometry (aff i) ∧ ∀ x ∈ Q i, U x = aff i x) →
      (∀ x ∈ K, dist (U x) (F₀ x) ≤ ε) →
      LipschitzOnWith 1 U K := by
  obtain ⟨ε,hε,h⟩ := short_on_compact_buffer K hK O hO hKO F₀ c hc hc' hF
  refine ⟨ε,hε,?_⟩
  intro U Q aff hU hcov hQc hQa hclose
  apply h U hclose
  intro B hB hBO
  classical
  let e := Fintype.equivFin ι
  let Q' : Fin (Fintype.card ι) → Set E := fun i => Q (e.symm i)
  have hcov' : B ⊆ ⋃ i, Q' i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov (hBO hx))
    exact mem_iUnion.mpr ⟨e i,by simpa [Q'] using hi⟩
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x hx y hy
  simpa using lipschitzOn_of_finite_closed_cover hB (hU.mono hBO)
    (fun i => hQc (e.symm i)) hcov' (by
      intro i u hu v hv
      rw [(hQa (e.symm i)).2 u hu.1,(hQa (e.symm i)).2 v hv.1]
      simpa only [dist_eq_norm] using le_of_eq ((hQa (e.symm i)).1.dist_eq u v)) x hx y hy

end PL
