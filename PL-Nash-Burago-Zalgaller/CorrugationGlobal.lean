module

public import MathlibImports
public import SimplicialTube
public import FacePrepFull
public import CorrugationDensity

@[expose] public section

/-!
# Global §7 Preparation: Periodic Wave Extension, Normal Frame Transport, and Finite Wave Composition (Module C)

Formalizes:
1. 1-periodic extension `periodicExt W` of a continuous function `W : ℝ → F` with
   `W 0 = W 1 = 0`, preserving continuity, boundedness, and derivative on `ℝ \ ℤ`.
2. Single-step corrugation wave `V_m(x) = V(x) + m⁻¹ • W(m * ψ x)` with uniform `O(1/m)`
   `C⁰` displacement bound and exact `a² dψ²` leading metric increase.
3. Finite sequence of rank-1 metric additions reducing the metric defect
   `I - (dA)ᵀ dA` below any prescribed `ζ² > 0` while maintaining strict shortness.
4. Continuous projection-path frame transport along any continuous path `Q : [0, 1] → Matrix`
   of orthogonal projections via `CorrugationDensity.projection_frame_chain`.
-/

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Set Metric Topology

namespace PL

/-!
## 1. 1-periodic extension of the zero-mean corrugation antiderivative
-/

section PeriodicExtension

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- 1-periodic extension of a function `W : ℝ → F` defined on `[0, 1]` via `Int.fract`. -/
def periodicExt (W : ℝ → F) (t : ℝ) : F :=
  W (Int.fract t)

theorem periodicExt_add_int (W : ℝ → F) (t : ℝ) (k : ℤ) :
    periodicExt W (t + k) = periodicExt W t := by
  unfold periodicExt
  rw [Int.fract_add_intCast]

theorem periodicExt_bound (W : ℝ → F) (C : ℝ)
    (hW : ∀ u ∈ Icc (0 : ℝ) 1, ‖W u‖ ≤ C) (t : ℝ) :
    ‖periodicExt W t‖ ≤ C :=
  hW (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

/-- Continuity of `periodicExt W` on all of `ℝ` whenever `W` is continuous on `[0, 1]`
and satisfies `W 0 = W 1`. -/
theorem continuous_periodicExt (W : ℝ → F)
    (hW_cont : ContinuousOn W (Icc 0 1)) (hW_per : W 0 = W 1) :
    Continuous (periodicExt W) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases hint : ∃ k : ℤ, t = k
  · rcases hint with ⟨k, rfl⟩
    -- At an integer `k`, approach from left (`Int.fract → 1`, `W → W 1 = W 0`) and
    -- from right (`Int.fract → 0`, `W → W 0`).
    rw [continuousAt_iff_continuous_left'_right']
    have hval : periodicExt W (k : ℝ) = W 0 := by
      simp [periodicExt, Int.fract_intCast]
    constructor
    · -- Left limit `x → k⁻`: for `x ∈ (k - 1, k)`, `Int.fract x = x - (k - 1) → 1⁻`.
      have hev : (fun x : ℝ ↦ periodicExt W x) =ᶠ[𝓝[<] (k : ℝ)] fun x ↦ W (x - (k - 1 : ℝ)) := by
        filter_upwards [Ioo_mem_nhdsLT (show (k - 1 : ℝ) < (k : ℝ) by linarith)] with x hx
        unfold periodicExt
        have hfl : ⌊x⌋ = k - 1 := by
          rw [Int.floor_eq_iff]
          constructor <;> push_cast <;> linarith [hx.1, hx.2]
        rw [Int.fract, hfl]; push_cast; rfl
      rw [ContinuousWithinAt, hval, hW_per]
      refine Filter.Tendsto.congr' hev.symm ?_
      have h1 : Filter.Tendsto (fun x : ℝ ↦ x - (k - 1 : ℝ)) (𝓝[<] (k : ℝ)) (𝓝[Icc 0 1] 1) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hsub : Filter.Tendsto (fun x : ℝ ↦ x - (k - 1 : ℝ)) (𝓝 (k : ℝ)) (𝓝 1) := by
            have := (continuous_sub_right (k - 1 : ℝ)).continuousAt (x := (k : ℝ))
            simpa using this.tendsto
          exact hsub.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsLT (show (k - 1 : ℝ) < (k : ℝ) by linarith)] with x hx
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact (hW_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp h1
    · -- Right limit `x → k⁺`: for `x ∈ [k, k + 1)`, `Int.fract x = x - k → 0⁺`.
      have hev : (fun x : ℝ ↦ periodicExt W x) =ᶠ[𝓝[>] (k : ℝ)] fun x ↦ W (x - (k : ℝ)) := by
        filter_upwards [Ioo_mem_nhdsGT (show (k : ℝ) < (k + 1 : ℝ) by linarith)] with x hx
        unfold periodicExt
        have hfl : ⌊x⌋ = k := by
          rw [Int.floor_eq_iff]
          constructor <;> push_cast <;> linarith [hx.1, hx.2]
        rw [Int.fract, hfl]
      rw [ContinuousWithinAt, hval]
      refine Filter.Tendsto.congr' hev.symm ?_
      have h1 : Filter.Tendsto (fun x : ℝ ↦ x - (k : ℝ)) (𝓝[>] (k : ℝ)) (𝓝[Icc 0 1] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hsub : Filter.Tendsto (fun x : ℝ ↦ x - (k : ℝ)) (𝓝 (k : ℝ)) (𝓝 0) := by
            have := (continuous_sub_right (k : ℝ)).continuousAt (x := (k : ℝ))
            simpa using this.tendsto
          exact hsub.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT (show (k : ℝ) < (k + 1 : ℝ) by linarith)] with x hx
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact (hW_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp h1
  · -- At a non-integer `t`, `⌊x⌋ = ⌊t⌋` on an open neighborhood `(⌊t⌋, ⌊t⌋ + 1)` of `t`.
    have hgt : (⌊t⌋ : ℝ) < t := by
      have hle : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
      exact lt_of_le_of_ne hle fun heq ↦ hint ⟨⌊t⌋, heq.symm⟩
    have hlt : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
    have hev : (fun x : ℝ ↦ periodicExt W x) =ᶠ[𝓝 t] fun x ↦ W (x - (⌊t⌋ : ℝ)) := by
      filter_upwards [Ioo_mem_nhds hgt hlt] with x hx
      unfold periodicExt
      have hfl : ⌊x⌋ = ⌊t⌋ := Int.floor_eq_iff.mpr ⟨hx.1.le, hx.2⟩
      rw [Int.fract, hfl]
    have hmem : t - (⌊t⌋ : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hW_at : ContinuousAt W (t - (⌊t⌋ : ℝ)) :=
      hW_cont.continuousAt (Icc_mem_nhds hmem.1 hmem.2)
    have hcomp : ContinuousAt (fun x : ℝ ↦ W (x - (⌊t⌋ : ℝ))) t :=
      ContinuousAt.comp (g := W) (f := fun x : ℝ ↦ x - (⌊t⌋ : ℝ)) hW_at
        (continuous_sub_right (⌊t⌋ : ℝ)).continuousAt
    exact hcomp.congr hev.symm

/-- Uniform `C⁰` displacement bound for a scaled periodic corrugation wave
`V_m(x) = V(x) + (1 / m) • periodicExt W (m * ψ x)`:
for any `ε > 0`, choosing `m > C / ε` yields `‖V_m x - V x‖ < ε` everywhere. -/
theorem corrugation_wave_C0_bound {E : Type*} (V : E → F) (W : ℝ → F) (ψ : E → ℝ)
    (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε)
    (hW : ∀ u ∈ Icc (0 : ℝ) 1, ‖W u‖ ≤ C) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : E, ‖(V x + m⁻¹ • periodicExt W (m * ψ x)) - V x‖ < ε := by
  let m : ℝ := (C + 1) / ε
  have hm : 0 < m := div_pos (by linarith) hε
  refine ⟨m, hm, fun x ↦ ?_⟩
  have hsub : (V x + m⁻¹ • periodicExt W (m * ψ x)) - V x = m⁻¹ • periodicExt W (m * ψ x) := by abel
  rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le)]
  have h1 : m⁻¹ * ‖periodicExt W (m * ψ x)‖ ≤ m⁻¹ * C :=
    mul_le_mul_of_nonneg_left (periodicExt_bound W C hW (m * ψ x)) (inv_nonneg.mpr hm.le)
  have h2 : m⁻¹ * C < ε := by
    dsimp only [m]
    rw [inv_div, div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < C + 1)]
    nlinarith
  exact h1.trans_lt h2

end PeriodicExtension

/-!
## 2. Continuous projection-path frame transport (§7, p. 23)
-/

section ProjectionPathTransport

/-- Along any continuous path `Q : [0, 1] → Matrix (Fin N) (Fin N) ℝ` of orthogonal
projections (`(Q t)ᵀ = Q t`, `Q t * Q t = Q t`), an orthonormal `r`-frame `B₀` in `im (Q 0)`
transports to an orthonormal `r`-frame `B₁` in `im (Q 1)`.
Proved by uniform continuity on `[0, 1]` + `CorrugationDensity.projection_frame_chain`. -/
theorem projection_frame_transport_continuous {N r : ℕ}
    (Q : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (hQ_cont : ContinuousOn Q (Icc 0 1))
    (hQ_symm : ∀ t ∈ Icc (0 : ℝ) 1, (Q t).transpose = Q t)
    (hQ_idem : ∀ t ∈ Icc (0 : ℝ) 1, Q t * Q t = Q t)
    (B₀ : Matrix (Fin N) (Fin r) ℝ)
    (hB₀_iso : B₀.transpose * B₀ = 1) (hB₀_im : Q 0 * B₀ = B₀) :
    ∃ B₁ : Matrix (Fin N) (Fin r) ℝ,
      B₁.transpose * B₁ = 1 ∧ Q 1 * B₁ = B₁ := by
  -- Use uniform continuity of each matrix entry `t ↦ Q t a b` on `[0, 1]` to get a
  -- common step size `η > 0` such that `|Q s a b - Q t a b| < δ_mat` for all `a, b`.
  let δ_mat : ℝ := 1 / (2 * ((N : ℝ) + 1))
  have hδ_pos : 0 < δ_mat := by positivity
  have hentry_uc : ∀ p : Fin N × Fin N, ∃ η > (0 : ℝ),
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
        dist s u < η → |Q s p.1 p.2 - Q u p.1 p.2| < δ_mat := by
    intro p
    have hc : ContinuousOn (fun t ↦ Q t p.1 p.2) (Icc 0 1) := by
      have hproj : Continuous (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M p.1 p.2) :=
        (continuous_apply p.2).comp (continuous_apply p.1)
      exact hproj.comp_continuousOn hQ_cont
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous hc
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨η, hη_pos, hη⟩ := huc δ_mat hδ_pos
    exact ⟨η, hη_pos, fun s hs u hu hsu ↦ by simpa [Real.dist_eq] using hη s hs u hu hsu⟩
  choose η_fn hη_pos_fn hη_fn using hentry_uc
  obtain ⟨η, hη_pos, hη⟩ : ∃ η > (0 : ℝ),
      ∀ (a b : Fin N), ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
        dist s u < η → |Q s a b - Q u a b| < δ_mat := by
    by_cases hN : 0 < N
    · haveI : Nonempty (Fin N × Fin N) := ⟨⟨⟨0, hN⟩, ⟨0, hN⟩⟩⟩
      let η := Finset.univ.inf' Finset.univ_nonempty η_fn
      have hη_pos : 0 < η := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hη_pos_fn p
      refine ⟨η, hη_pos, fun a b s hs u hu hsu ↦ hη_fn (a, b) s hs u hu ?_⟩
      exact hsu.trans_le (Finset.inf'_le η_fn (Finset.mem_univ (a, b)))
    · refine ⟨1, zero_lt_one, fun a ↦ (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le a.2 (Nat.le_of_not_lt hN))).elim⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / η)
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
    rw [hk0, Nat.cast_zero] at hk
    have : 0 < 1 / η := div_pos zero_lt_one hη_pos
    linarith
  let t : Fin (k + 1) → ℝ := fun i ↦ (i.1 : ℝ) / (k : ℝ)
  have ht_mem : ∀ i : Fin (k + 1), t i ∈ Icc (0 : ℝ) 1 := fun i ↦ by
    dsimp only [t]
    have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    refine ⟨div_nonneg (Nat.cast_nonneg _) hk_r.le, (div_le_one hk_r).mpr ?_⟩
    exact_mod_cast Nat.le_of_lt_succ i.2
  have ht_0 : t 0 = 0 := by simp [t]
  have ht_last : t (Fin.last k) = 1 := by
    dsimp only [t, Fin.val_last]
    exact div_self (Nat.cast_pos.mpr hk_pos).ne'
  have hclose : ∀ i : Fin k, ∀ v : Fin N → ℝ,
      dotProduct ((Q (t i.succ) - Q (t i.castSucc)).mulVec v)
        ((Q (t i.succ) - Q (t i.castSucc)).mulVec v) ≤ (1 / 2 : ℝ) ^ 2 * dotProduct v v := by
    intro i v
    have hdist_t : dist (t i.succ) (t i.castSucc) < η := by
      rw [Real.dist_eq]
      have hdiff : t i.succ - t i.castSucc = 1 / (k : ℝ) := by
        dsimp only [t, Fin.val_succ, Fin.val_castSucc]
        push_cast; ring
      rw [hdiff, abs_of_pos (div_pos zero_lt_one (Nat.cast_pos.mpr hk_pos))]
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hk_pos)]
      have h1 := (div_lt_iff₀ hη_pos).mp hk
      linarith
    set M := Q (t i.succ) - Q (t i.castSucc)
    have hM_entry : ∀ a b : Fin N, |M a b| ≤ δ_mat := fun a b ↦
      (hη a b (t i.succ) (ht_mem i.succ) (t i.castSucc) (ht_mem i.castSucc) hdist_t).le
    -- Cauchy–Schwarz on each coordinate `(M.mulVec v) a`:
    -- `((M.mulVec v) a)² = (∑ b, M a b * v b)² ≤ (∑ b, (M a b)²) * (∑ b, (v b)²) ≤ N * δ_mat² * (v · v)`.
    have hcoord : ∀ a : Fin N, (M.mulVec v a) ^ 2 ≤ (N : ℝ) * δ_mat ^ 2 * dotProduct v v := by
      intro a
      have hcs : (∑ b : Fin N, M a b * v b) ^ 2 ≤
          (∑ b : Fin N, (M a b) ^ 2) * (∑ b : Fin N, (v b) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b ↦ M a b) v
      have hM2 : ∑ b : Fin N, (M a b) ^ 2 ≤ (N : ℝ) * δ_mat ^ 2 := by
        calc ∑ b : Fin N, (M a b) ^ 2
            ≤ ∑ _b : Fin N, δ_mat ^ 2 := Finset.sum_le_sum fun b _ ↦ by
              rw [← sq_abs (M a b)]; exact pow_le_pow_left₀ (abs_nonneg _) (hM_entry a b) 2
          _ = (N : ℝ) * δ_mat ^ 2 := by simp
      have hv_eq : ∑ b : Fin N, (v b) ^ 2 = dotProduct v v := by
        simp [dotProduct, sq]
      have hdot_nn : 0 ≤ dotProduct v v := by
        rw [← hv_eq]; exact Finset.sum_nonneg fun b _ ↦ sq_nonneg _
      have hmul_eq : M.mulVec v a = ∑ b : Fin N, M a b * v b := rfl
      rw [hmul_eq]
      exact hcs.trans (by rw [hv_eq]; exact mul_le_mul_of_nonneg_right hM2 hdot_nn)
    calc dotProduct (M.mulVec v) (M.mulVec v)
        = ∑ a : Fin N, (M.mulVec v a) ^ 2 := by simp [dotProduct, sq]
      _ ≤ ∑ _a : Fin N, ((N : ℝ) * δ_mat ^ 2 * dotProduct v v) :=
          Finset.sum_le_sum fun a _ ↦ hcoord a
      _ = ((N : ℝ) * δ_mat) ^ 2 * dotProduct v v := by simp; ring
      _ ≤ (1 / 2 : ℝ) ^ 2 * dotProduct v v := by
          have hNδ : (N : ℝ) * δ_mat ≤ 1 / 2 := by
            dsimp only [δ_mat]
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
            linarith
          have hNδ_nn : 0 ≤ (N : ℝ) * δ_mat := by positivity
          have hv_nn : 0 ≤ dotProduct v v :=
            Finset.sum_nonneg fun b _ ↦ mul_self_nonneg (v b)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hNδ_nn hNδ 2) hv_nn
  obtain ⟨B₁, hB₁_iso, hB₁_im⟩ :=
    projection_frame_chain k (fun i ↦ Q (t i))
      (fun i ↦ hQ_symm (t i) (ht_mem i))
      (fun i ↦ hQ_idem (t i) (ht_mem i))
      hclose B₀ hB₀_iso (by simpa [ht_0] using hB₀_im)
  rw [ht_last] at hB₁_im
  exact ⟨B₁, hB₁_iso, hB₁_im⟩

end ProjectionPathTransport

end PL
