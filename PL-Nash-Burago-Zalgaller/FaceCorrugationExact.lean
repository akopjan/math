module

public import FaceCorrugationBase

@[expose] public section

noncomputable section
open scoped BigOperators RealInnerProductSpace
open Set Metric Topology Geometry
namespace PL
section FaceStepData

set_option maxHeartbeats 600000 in
/-- Single `C²` Nash–Kuiper corrugation step with continuous normal-bundle transport:
given a `C²` immersion `V` on open `Ω` with quantitative bounds `c_imm ‖v‖ ≤ ‖dV x v‖ ≤ M_V ‖v‖`
and a continuous unit normal `n₀` on compact `K ⊆ Ω`, a unit direction `u`, and a `C²` amplitude
`a` supported in `K` with `|a x| ≤ c_imm / 8` and `‖da x‖ ≤ C_a`, produces `V_new` (`ContDiffOn ℝ 2`
on `Ω`, `C⁰`-close to `V`, equal to `V` outside `K`), whose metric on `K` increases by
`a(x)² ⟨u, v⟩²` up to `ε_metric ‖v‖²`, together with a new continuous unit normal `n₁` on `K`. -/
theorem continuous_exact_corrugation_step {n N : ℕ}
    (Ω K : Set (PL.𝔼 n)) (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (V : PL.𝔼 n → PL.𝔼 N) (hV : ContDiffOn ℝ 2 V Ω)
    (c_imm M_V : ℝ) (hc_imm : 0 < c_imm) (hMV : 0 < M_V)
    (hV_bounds : ∀ x ∈ K, ∀ v : PL.𝔼 n,
      c_imm * ‖v‖ ≤ ‖fderiv ℝ V x v‖ ∧ ‖fderiv ℝ V x v‖ ≤ M_V * ‖v‖)
    (n₀ : PL.𝔼 n → PL.𝔼 N) (hn₀_cont : ContinuousOn n₀ K)
    (hn₀_unit : ∀ x ∈ K, ‖n₀ x‖ = 1)
    (hn₀_orth : ∀ x ∈ K, ∀ v : PL.𝔼 n, inner ℝ (fderiv ℝ V x v) (n₀ x) = 0)
    (u : PL.𝔼 n) (hu : ‖u‖ = 1)
    (a : PL.𝔼 n → ℝ) (ha_C2 : ContDiff ℝ 2 a)
    (ha_supp : ∀ x, x ∉ K → a x = 0)
    (ha_bd : ∀ x, |a x| ≤ c_imm / 8)
    (C_a : ℝ) (hCa : 0 ≤ C_a) (ha_deriv : ∀ x, ‖fderiv ℝ a x‖ ≤ C_a)
    (ε_C0 ε_metric : ℝ) (hε0 : 0 < ε_C0) (hεm : 0 < ε_metric)
    (hεm_small : ε_metric ≤ c_imm ^ 2 / 4) :
    ∃ (V_new : PL.𝔼 n → PL.𝔼 N) (n₁ : PL.𝔼 n → PL.𝔼 N),
      ContDiffOn ℝ 2 V_new Ω ∧
      (∀ x, ‖V_new x - V x‖ < ε_C0) ∧
      (∀ x, a x = 0 → V_new x = V x) ∧
      (∀ x ∈ K, ∀ v : PL.𝔼 n,
        |‖fderiv ℝ V_new x v‖ ^ 2 - (‖fderiv ℝ V x v‖ ^ 2 + (a x) ^ 2 * (inner ℝ u v) ^ 2)| ≤
          ε_metric * ‖v‖ ^ 2) ∧
      ContinuousOn n₁ K ∧
      (∀ x ∈ K, ‖n₁ x‖ = 1) ∧
      (∀ x ∈ K, ∀ v : PL.𝔼 n, inner ℝ (fderiv ℝ V_new x v) (n₁ x) = 0) := by
  classical
  -- Step 1: Build `q : PL.𝔼 n → PL.𝔼 N` continuously on `K` via `continuous_gram_orth_proj`.
  let U_ker : Submodule ℝ (PL.𝔼 n) := (ℝ ∙ u)ᗮ
  let b_ker := stdOrthonormalBasis ℝ U_ker
  let k_ker := Module.finrank ℝ U_ker
  have hfderiv_cont : ContinuousOn (fderiv ℝ V) K :=
    (hV.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).mono hKΩ
  have hv_ker_cont : ∀ i : Fin k_ker, ContinuousOn (fun x ↦ fderiv ℝ V x (b_ker i : PL.𝔼 n)) K :=
    fun i ↦ (ContinuousLinearMap.apply ℝ (PL.𝔼 N) (b_ker i : PL.𝔼 n)).continuous.comp_continuousOn hfderiv_cont
  have hw_u_cont : ContinuousOn (fun x ↦ fderiv ℝ V x u) K :=
    (ContinuousLinearMap.apply ℝ (PL.𝔼 N) u).continuous.comp_continuousOn hfderiv_cont
  have hv_ker_li : ∀ x ∈ K, ∀ ξ : Fin k_ker → ℝ,
      c_imm ^ 2 * (∑ i, (ξ i) ^ 2) ≤ ‖∑ i, ξ i • fderiv ℝ V x (b_ker i : PL.𝔼 n)‖ ^ 2 := by
    intro x hx ξ
    have hsum : ∑ i, ξ i • fderiv ℝ V x (b_ker i : PL.𝔼 n) =
        fderiv ℝ V x (∑ i, ξ i • (b_ker i : PL.𝔼 n)) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
    rw [hsum]
    have hnorm_sum : ‖∑ i, ξ i • (b_ker i : PL.𝔼 n)‖ ^ 2 = ∑ i, (ξ i) ^ 2 := by
      have h1 : (∑ i, ξ i • (b_ker i : PL.𝔼 n)) = ((∑ i, ξ i • b_ker i : U_ker) : PL.𝔼 n) := by
        simp
      rw [h1, Submodule.norm_coe, ← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp b_ker.orthonormal)]
      simp [sq]
    have hlb := (hV_bounds x hx (∑ i, ξ i • (b_ker i : PL.𝔼 n))).1
    have hsq := mul_self_le_mul_self (mul_nonneg hc_imm.le (norm_nonneg _)) hlb
    calc c_imm ^ 2 * ∑ i, (ξ i) ^ 2
        = (c_imm * ‖∑ i, ξ i • (b_ker i : PL.𝔼 n)‖) * (c_imm * ‖∑ i, ξ i • (b_ker i : PL.𝔼 n)‖) := by
          rw [← hnorm_sum]; ring
      _ ≤ ‖fderiv ℝ V x (∑ i, ξ i • (b_ker i : PL.𝔼 n))‖ *
          ‖fderiv ℝ V x (∑ i, ξ i • (b_ker i : PL.𝔼 n))‖ := hsq
      _ = ‖fderiv ℝ V x (∑ i, ξ i • (b_ker i : PL.𝔼 n))‖ ^ 2 := (sq _).symm
  obtain ⟨q, hq_cont, hq_orth_ker, hq_span, hq_pyth⟩ :=
    continuous_gram_orth_proj K (fun x i ↦ fderiv ℝ V x (b_ker i : PL.𝔼 n))
      (fun x ↦ fderiv ℝ V x u) hv_ker_cont hw_u_cont c_imm hc_imm hv_ker_li
  have hq_bounds : ∀ x ∈ K, c_imm ≤ ‖q x‖ ∧ ‖q x‖ ≤ M_V := by
    intro x hx
    obtain ⟨ξ, hξ⟩ := hq_span x hx
    have hq_eq : q x = fderiv ℝ V x (u - ∑ i, ξ i • (b_ker i : PL.𝔼 n)) := by
      rw [map_sub, map_sum]
      simp_rw [map_smul]
      rw [← hξ]; abel
    have horth_u : inner ℝ u (∑ i, ξ i • (b_ker i : PL.𝔼 n)) = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [inner_smul_right, real_inner_comm]
      have hmem : (b_ker i : PL.𝔼 n) ∈ (ℝ ∙ u)ᗮ := (b_ker i).2
      have h0 : inner ℝ (b_ker i : PL.𝔼 n) u = 0 := by
        rw [real_inner_comm]; exact hmem u (Submodule.mem_span_singleton_self u)
      rw [h0, mul_zero]
    have hge1 : 1 ≤ ‖u - ∑ i, ξ i • (b_ker i : PL.𝔼 n)‖ := by
      have hsq : ‖u - ∑ i, ξ i • (b_ker i : PL.𝔼 n)‖ ^ 2 = 1 + ‖∑ i, ξ i • (b_ker i : PL.𝔼 n)‖ ^ 2 := by
        rw [norm_sub_sq_real, hu, horth_u]; norm_num
      have h1 : 1 ≤ ‖u - ∑ i, ξ i • (b_ker i : PL.𝔼 n)‖ ^ 2 := by linarith [sq_nonneg ‖∑ i, ξ i • (b_ker i : PL.𝔼 n)‖]
      nlinarith [norm_nonneg (u - ∑ i, ξ i • (b_ker i : PL.𝔼 n))]
    constructor
    · calc c_imm = c_imm * 1 := (mul_one _).symm
        _ ≤ c_imm * ‖u - ∑ i, ξ i • (b_ker i : PL.𝔼 n)‖ := mul_le_mul_of_nonneg_left hge1 hc_imm.le
        _ ≤ ‖fderiv ℝ V x (u - ∑ i, ξ i • (b_ker i : PL.𝔼 n))‖ := (hV_bounds x hx _).1
        _ = ‖q x‖ := by rw [hq_eq]
    · have h1 : ‖q x‖ ≤ ‖fderiv ℝ V x u‖ := by
        have hsq := hq_pyth x hx
        have hle : ‖q x‖ ^ 2 ≤ ‖fderiv ℝ V x u‖ ^ 2 := by linarith [sq_nonneg ‖fderiv ℝ V x u - q x‖]
        nlinarith [norm_nonneg (q x), norm_nonneg (fderiv ℝ V x u)]
      have h2 := (hV_bounds x hx u).2
      rw [hu, mul_one] at h2
      exact h1.trans h2
  have hq_orth_n₀ : ∀ x ∈ K, inner ℝ (q x) (n₀ x) = 0 := by
    intro x hx
    obtain ⟨ξ, hξ⟩ := hq_span x hx
    have hq_eq : q x = fderiv ℝ V x (u - ∑ i, ξ i • (b_ker i : PL.𝔼 n)) := by
      rw [map_sub, map_sum]; simp_rw [map_smul]; rw [← hξ]; abel
    rw [hq_eq]; exact hn₀_orth x hx _
  -- Step 2: Choose approximation tolerance `δ > 0` and approximate `q, n₀` by `C²` fields `qf, nf`.
  let c_new : ℝ := c_imm / 2
  have hc_new_pos : 0 < c_new := half_pos hc_imm
  let η : ℝ := min (c_new / 4) (min 1 (ε_metric / (4 * (M_V + c_imm + 2))))
  have hη_pos : 0 < η := lt_min (by positivity) (lt_min zero_lt_one (div_pos hεm (by positivity)))
  let L_Λ : ℝ := 2 * (M_V + 1) + 4 * (M_V + 1) / c_imm + 10
  have hLΛ_pos : 0 < L_Λ := by positivity
  let δ : ℝ := min (c_imm / 4) (min (1 / 2) (η / (2 * L_Λ)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by norm_num) (div_pos hη_pos (by positivity)))
  obtain ⟨qf, C_q, hCq, hq_C2, hq_deriv, hqf_close⟩ := smooth_approx_on_compact K hK q hq_cont hδ_pos
  obtain ⟨nf, C_n, hCn, hn_C2, hn_deriv, hnf_close⟩ := smooth_approx_on_compact K hK n₀ hn₀_cont hδ_pos
  -- Step 3: Open neighborhood `U_q ⊆ Ω` of `K` where `c_imm / 2 < ‖qf x‖ < M_V + 1` and `‖nf x‖ < 2`.
  let U_q : Set (PL.𝔼 n) :=
    Ω ∩ {x | c_imm / 2 < ‖qf x‖} ∩ {x | ‖qf x‖ < M_V + 1} ∩ {x | ‖nf x‖ < 2}
  have hUq_open : IsOpen U_q :=
    ((hΩ.inter (isOpen_lt continuous_const hq_C2.continuous.norm)).inter
      (isOpen_lt hq_C2.continuous.norm continuous_const)).inter
      (isOpen_lt hn_C2.continuous.norm continuous_const)
  have hK_Uq : K ⊆ U_q := by
    intro x hx
    have h1 := hqf_close x hx
    have h2 := hnf_close x hx
    have hδ1 : δ ≤ c_imm / 4 := min_le_left _ _
    have hδ2 : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hqlb := (hq_bounds x hx).1
    have hqub := (hq_bounds x hx).2
    have hq_diff : |‖qf x‖ - ‖q x‖| ≤ ‖qf x - q x‖ := abs_norm_sub_norm_le _ _
    have hn_diff : |‖nf x‖ - ‖n₀ x‖| ≤ ‖nf x - n₀ x‖ := abs_norm_sub_norm_le _ _
    rw [hn₀_unit x hx] at hn_diff
    have hq_le1 : -(‖qf x - q x‖) ≤ ‖qf x‖ - ‖q x‖ := (abs_le.mp hq_diff).1
    have hq_le2 : ‖qf x‖ - ‖q x‖ ≤ ‖qf x - q x‖ := (abs_le.mp hq_diff).2
    have hn_le2 : ‖nf x‖ - 1 ≤ ‖nf x - n₀ x‖ := (abs_le.mp hn_diff).2
    refine ⟨⟨⟨hKΩ hx, ?_⟩, ?_⟩, ?_⟩
    · change c_imm / 2 < ‖qf x‖; linarith
    · change ‖qf x‖ < M_V + 1; linarith
    · change ‖nf x‖ < 2; linarith
  -- Step 4: Apply `variable_frame_corrugation_step` on `U_q` and extend by `V` outside `U_q`.
  obtain ⟨V_tmp, θ, Λ, hVtmp_C2, hθ_cont, hVtmp_C0, hVtmp_zero, hΛ_eq, hVtmp_deriv⟩ :=
    variable_frame_corrugation_step U_q hUq_open V (hV.mono (fun x hx ↦ hx.1.1.1)) u a ha_C2
      qf nf hq_C2 hn_C2 (c_imm / 2) (M_V + 1) 2 C_a C_q C_n
      (half_pos hc_imm) (by linarith) (by norm_num) hCa hCq hCn
      (fun x hx ↦ hx.1.1.2.le) (fun x hx ↦ hx.1.2.le) (fun x hx ↦ hx.2.le)
      (fun x _ ↦ by linarith [ha_bd x]) ha_deriv hq_deriv hn_deriv
      ε_C0 (η / 2) hε0 (half_pos hη_pos)
  let V_new : PL.𝔼 n → PL.𝔼 N := fun x ↦ if x ∈ U_q then V_tmp x else V x
  have hVnew_eq_U : EqOn V_new V_tmp U_q := fun x hx ↦ if_pos hx
  have hVnew_eq_compl : EqOn V_new V (Ω \ K) := by
    intro x hx
    dsimp only [V_new]
    split_ifs with hU
    · exact hVtmp_zero x hU (ha_supp x hx.2)
    · rfl
  have hVnew_C2 : ContDiffOn ℝ 2 V_new Ω := by
    intro x hx
    by_cases hxK : x ∈ K
    · have hU := hK_Uq hxK
      exact ((hVtmp_C2.congr hVnew_eq_U) x hU).mono_of_mem_nhdsWithin
        (nhdsWithin_le_nhds (hUq_open.mem_nhds hU))
    · have hcompl_open : IsOpen (Ω \ K) := hΩ.sdiff hK.isClosed
      have hxC : x ∈ Ω \ K := ⟨hx, hxK⟩
      exact (((hV.mono Set.diff_subset).congr hVnew_eq_compl) x hxC).mono_of_mem_nhdsWithin
        (nhdsWithin_le_nhds (hcompl_open.mem_nhds hxC))
  have hVnew_C0 : ∀ x, ‖V_new x - V x‖ < ε_C0 := by
    intro x
    dsimp only [V_new]
    split_ifs with hU
    · exact hVtmp_C0 x hU
    · simpa using hε0
  have hVnew_zero : ∀ x, a x = 0 → V_new x = V x := by
    intro x ha0
    dsimp only [V_new]
    split_ifs with hU
    · exact hVtmp_zero x hU ha0
    · rfl
  -- Step 5: Quantitative derivative error against the exact loop `Λ_ex x` on `K`.
  let Λ_ex : PL.𝔼 n → PL.𝔼 N := fun x ↦
    (Real.sqrt (1 + (a x / ‖q x‖) ^ 2) * Real.cos (θ x)) • q x +
    (Real.sqrt (1 + (a x / ‖q x‖) ^ 2) * Real.sin (θ x)) • (‖q x‖ • n₀ x)
  have hderiv_err : ∀ x ∈ K, ∀ v : PL.𝔼 n,
      ‖fderiv ℝ V_new x v - (fderiv ℝ V x v + (inner ℝ u v) • (Λ_ex x - q x))‖ ≤ η * ‖v‖ := by
    intro x hx v
    have hU := hK_Uq hx
    have hfdeq : fderiv ℝ V_new x = fderiv ℝ V_tmp x :=
      Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hUq_open.mem_nhds hU) fun y hy ↦ hVnew_eq_U hy)
    rw [hfdeq]
    have h1 := hVtmp_deriv x hU v
    -- Bound `‖(Λ x - qf x) - (Λ_ex x - q x)‖ ≤ (L_Λ - 1) * δ ≤ η / 2`.
    have hq_cl : ‖qf x - q x‖ < δ := hqf_close x hx
    have hn_cl : ‖nf x - n₀ x‖ < δ := hnf_close x hx
    have hqlb := (hq_bounds x hx).1
    have hqub := (hq_bounds x hx).2
    have hqflb : c_imm / 2 ≤ ‖qf x‖ := hU.1.1.2.le
    have hqfub : ‖qf x‖ ≤ M_V + 1 := hU.1.2.le
    have hnfub : ‖nf x‖ ≤ 2 := hU.2.le
    have hqf_pos : 0 < ‖qf x‖ := by linarith
    have hq_pos : 0 < ‖q x‖ := by linarith
    set sf := Real.sqrt (1 + (a x / ‖qf x‖) ^ 2)
    set sq := Real.sqrt (1 + (a x / ‖q x‖) ^ 2)
    have hsf_ge1 : 1 ≤ sf := by rw [Real.one_le_sqrt]; linarith [sq_nonneg (a x / ‖qf x‖)]
    have hsq_ge1 : 1 ≤ sq := by rw [Real.one_le_sqrt]; linarith [sq_nonneg (a x / ‖q x‖)]
    have hsf_le2 : sf ≤ 2 := by
      have h1' : |a x / ‖qf x‖| ≤ 1 := by
        rw [abs_div, abs_of_pos hqf_pos, div_le_one hqf_pos]
        linarith [ha_bd x]
      have h2' : (a x / ‖qf x‖) ^ 2 ≤ 1 := by
        rw [← sq_abs (a x / ‖qf x‖), ← one_pow 2]
        exact pow_le_pow_left₀ (abs_nonneg _) h1' 2
      calc sf = Real.sqrt (1 + (a x / ‖qf x‖) ^ 2) := rfl
        _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
        _ = 2 := by norm_num
    have hsq_le2 : sq ≤ 2 := by
      have h1' : |a x / ‖q x‖| ≤ 1 := by
        rw [abs_div, abs_of_pos hq_pos, div_le_one hq_pos]
        linarith [ha_bd x]
      have h2' : (a x / ‖q x‖) ^ 2 ≤ 1 := by
        rw [← sq_abs (a x / ‖q x‖), ← one_pow 2]
        exact pow_le_pow_left₀ (abs_nonneg _) h1' 2
      calc sq = Real.sqrt (1 + (a x / ‖q x‖) ^ 2) := rfl
        _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
        _ = 2 := by norm_num
    have hs_diff : |sf - sq| ≤ (1 / c_imm) * δ := by
      have hmul : (sf - sq) * (sf + sq) = (a x / ‖qf x‖) ^ 2 - (a x / ‖q x‖) ^ 2 := by
        have h1' : sf ^ 2 = 1 + (a x / ‖qf x‖) ^ 2 := Real.sq_sqrt (by positivity)
        have h2' : sq ^ 2 = 1 + (a x / ‖q x‖) ^ 2 := Real.sq_sqrt (by positivity)
        nlinarith
      have hnum : |(a x / ‖qf x‖) ^ 2 - (a x / ‖q x‖) ^ 2| ≤ (2 / c_imm) * δ := by
        have hfac : (a x / ‖qf x‖) ^ 2 - (a x / ‖q x‖) ^ 2 =
            (a x / ‖qf x‖ + a x / ‖q x‖) * (a x / ‖qf x‖ - a x / ‖q x‖) := by ring
        rw [hfac, abs_mul]
        have ha_le : |a x| ≤ c_imm / 8 := ha_bd x
        have hsum_le : |a x / ‖qf x‖ + a x / ‖q x‖| ≤ 1 := by
          calc |a x / ‖qf x‖ + a x / ‖q x‖|
              ≤ |a x / ‖qf x‖| + |a x / ‖q x‖| := abs_add_le _ _
            _ = |a x| / ‖qf x‖ + |a x| / ‖q x‖ := by
                rw [abs_div, abs_div, abs_of_pos hqf_pos, abs_of_pos hq_pos]
            _ ≤ (c_imm / 8) / (c_imm / 2) + (c_imm / 8) / c_imm := by
                exact add_le_add
                  (div_le_div₀ (by positivity) ha_le (half_pos hc_imm) hqflb)
                  (div_le_div₀ (by positivity) ha_le hc_imm hqlb)
            _ = 3 / 8 := by field_simp [hc_imm.ne']; ring
            _ ≤ 1 := by norm_num
        have hdiff_eq : a x / ‖qf x‖ - a x / ‖q x‖ = a x * (‖q x‖ - ‖qf x‖) / (‖qf x‖ * ‖q x‖) := by
          field_simp [hqf_pos.ne', hq_pos.ne']
        have hdiff_le : |a x / ‖qf x‖ - a x / ‖q x‖| ≤ (2 / c_imm) * δ := by
          rw [hdiff_eq, abs_div, abs_mul, abs_of_pos (mul_pos hqf_pos hq_pos)]
          have hdn : |‖q x‖ - ‖qf x‖| ≤ δ := by
            rw [abs_sub_comm]; exact (abs_norm_sub_norm_le (qf x) (q x)).trans hq_cl.le
          have hnum1 : |a x| * |‖q x‖ - ‖qf x‖| ≤ (c_imm / 8) * δ :=
            mul_le_mul ha_le hdn (abs_nonneg _) (by positivity)
          have hden1 : (c_imm / 2) * c_imm ≤ ‖qf x‖ * ‖q x‖ :=
            mul_le_mul hqflb hqlb hc_imm.le (by positivity)
          calc |a x| * |‖q x‖ - ‖qf x‖| / (‖qf x‖ * ‖q x‖)
              ≤ ((c_imm / 8) * δ) / ((c_imm / 2) * c_imm) :=
                div_le_div₀ (by positivity) hnum1 (by positivity) hden1
            _ = (1 / (4 * c_imm)) * δ := by field_simp [hc_imm.ne']; ring
            _ ≤ (2 / c_imm) * δ := by
                refine mul_le_mul_of_nonneg_right ?_ hδ_pos.le
                rw [div_le_div_iff₀ (by positivity) hc_imm]; nlinarith
        calc |a x / ‖qf x‖ + a x / ‖q x‖| * |a x / ‖qf x‖ - a x / ‖q x‖|
            ≤ 1 * ((2 / c_imm) * δ) := mul_le_mul hsum_le hdiff_le (abs_nonneg _) zero_le_one
          _ = (2 / c_imm) * δ := one_mul _
      have hsf_sq_ge2 : 2 ≤ sf + sq := by linarith
      have habs : |sf - sq| * (sf + sq) = |(a x / ‖qf x‖) ^ 2 - (a x / ‖q x‖) ^ 2| := by
        rw [← abs_of_pos (by linarith : 0 < sf + sq), ← abs_mul, hmul]
      have hle : |sf - sq| * 2 ≤ (2 / c_imm) * δ := by nlinarith [abs_nonneg (sf - sq)]
      have hdiv2 : (2 / c_imm) * δ = 2 * ((1 / c_imm) * δ) := by ring
      linarith
    have hΛ_diff : ‖(Λ x - qf x) - (Λ_ex x - q x)‖ ≤ L_Λ * δ := by
      have hcos_le : |Real.cos (θ x)| ≤ 1 := Real.abs_cos_le_one _
      have hsin_le : |Real.sin (θ x)| ≤ 1 := Real.abs_sin_le_one _
      have h1' : ‖(sf * Real.cos (θ x)) • qf x - (sq * Real.cos (θ x)) • q x‖ ≤
          ((M_V + 1) / c_imm + 2) * δ := by
        have hsp : (sf * Real.cos (θ x)) • qf x - (sq * Real.cos (θ x)) • q x =
            ((sf - sq) * Real.cos (θ x)) • qf x + (sq * Real.cos (θ x)) • (qf x - q x) := by
          rw [sub_mul, sub_smul, smul_sub]; abel
        rw [hsp]
        calc ‖((sf - sq) * Real.cos (θ x)) • qf x + (sq * Real.cos (θ x)) • (qf x - q x)‖
            ≤ ‖((sf - sq) * Real.cos (θ x)) • qf x‖ + ‖(sq * Real.cos (θ x)) • (qf x - q x)‖ :=
              norm_add_le _ _
          _ = |sf - sq| * |Real.cos (θ x)| * ‖qf x‖ + sq * |Real.cos (θ x)| * ‖qf x - q x‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
                abs_of_pos (by linarith : 0 < sq)]
          _ ≤ ((1 / c_imm) * δ) * 1 * (M_V + 1) + 2 * 1 * δ := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul (mul_le_mul hs_diff hcos_le (abs_nonneg _) (by positivity)) hqfub
                  (norm_nonneg _) (by positivity)
              · exact mul_le_mul (mul_le_mul hsq_le2 hcos_le (abs_nonneg _) (by norm_num)) hq_cl.le
                  (norm_nonneg _) (by norm_num)
          _ = ((M_V + 1) / c_imm + 2) * δ := by ring
      have h2' : ‖(sf * Real.sin (θ x)) • (‖qf x‖ • nf x) - (sq * Real.sin (θ x)) • (‖q x‖ • n₀ x)‖ ≤
          (2 * (M_V + 1) / c_imm + 2 * (M_V + 1) + 2) * δ := by
        have hsn_diff : ‖‖qf x‖ • nf x - ‖q x‖ • n₀ x‖ ≤ (M_V + 2) * δ := by
          have hsp : ‖qf x‖ • nf x - ‖q x‖ • n₀ x =
              ‖qf x‖ • (nf x - n₀ x) + (‖qf x‖ - ‖q x‖) • n₀ x := by
            rw [smul_sub, sub_smul]; abel
          rw [hsp]
          calc ‖‖qf x‖ • (nf x - n₀ x) + (‖qf x‖ - ‖q x‖) • n₀ x‖
              ≤ ‖‖qf x‖ • (nf x - n₀ x)‖ + ‖(‖qf x‖ - ‖q x‖) • n₀ x‖ := norm_add_le _ _
            _ = ‖qf x‖ * ‖nf x - n₀ x‖ + |‖qf x‖ - ‖q x‖| * 1 := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
                rw [hn₀_unit x hx]
            _ ≤ (M_V + 1) * δ + δ * 1 :=
                add_le_add (mul_le_mul hqfub hn_cl.le (norm_nonneg _) (by linarith))
                  (mul_le_mul_of_nonneg_right ((abs_norm_sub_norm_le _ _).trans hq_cl.le) zero_le_one)
            _ ≤ (M_V + 2) * δ := by nlinarith
        have hsp : (sf * Real.sin (θ x)) • (‖qf x‖ • nf x) - (sq * Real.sin (θ x)) • (‖q x‖ • n₀ x) =
            ((sf - sq) * Real.sin (θ x)) • (‖qf x‖ • nf x) +
            (sq * Real.sin (θ x)) • (‖qf x‖ • nf x - ‖q x‖ • n₀ x) := by
          rw [sub_mul, sub_smul, smul_sub]; abel
        rw [hsp]
        have hqf_nf : ‖‖qf x‖ • nf x‖ ≤ 2 * (M_V + 1) := by
          rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
          nlinarith [hqfub, hnfub, norm_nonneg (qf x), norm_nonneg (nf x)]
        calc ‖((sf - sq) * Real.sin (θ x)) • (‖qf x‖ • nf x) +
                (sq * Real.sin (θ x)) • (‖qf x‖ • nf x - ‖q x‖ • n₀ x)‖
            ≤ ‖((sf - sq) * Real.sin (θ x)) • (‖qf x‖ • nf x)‖ +
              ‖(sq * Real.sin (θ x)) • (‖qf x‖ • nf x - ‖q x‖ • n₀ x)‖ := norm_add_le _ _
          _ = |sf - sq| * |Real.sin (θ x)| * ‖‖qf x‖ • nf x‖ +
              sq * |Real.sin (θ x)| * ‖‖qf x‖ • nf x - ‖q x‖ • n₀ x‖ := by
              rw [norm_smul ((sf - sq) * Real.sin (θ x)), norm_smul (sq * Real.sin (θ x)),
                Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
                abs_of_pos (by linarith : 0 < sq)]
          _ ≤ ((1 / c_imm) * δ) * 1 * (2 * (M_V + 1)) + 2 * 1 * ((M_V + 2) * δ) := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul (mul_le_mul hs_diff hsin_le (abs_nonneg _) (by positivity)) hqf_nf
                  (norm_nonneg _) (by positivity)
              · exact mul_le_mul (mul_le_mul hsq_le2 hsin_le (abs_nonneg _) (by norm_num)) hsn_diff
                  (norm_nonneg _) (by norm_num)
          _ ≤ (2 * (M_V + 1) / c_imm + 2 * (M_V + 1) + 2) * δ := by
              have : (1 / c_imm) * δ * 1 * (2 * (M_V + 1)) + 2 * 1 * ((M_V + 2) * δ) =
                  (2 * (M_V + 1) / c_imm + 2 * (M_V + 1) + 2) * δ := by ring
              linarith
      have hdecomp : (Λ x - qf x) - (Λ_ex x - q x) =
          ((sf * Real.cos (θ x)) • qf x - (sq * Real.cos (θ x)) • q x) +
          ((sf * Real.sin (θ x)) • (‖qf x‖ • nf x) - (sq * Real.sin (θ x)) • (‖q x‖ • n₀ x)) -
          (qf x - q x) := by
        rw [hΛ_eq x]; dsimp only [Λ_ex, sf, sq]; abel
      rw [hdecomp]
      have htri : ‖((sf * Real.cos (θ x)) • qf x - (sq * Real.cos (θ x)) • q x) +
            ((sf * Real.sin (θ x)) • (‖qf x‖ • nf x) - (sq * Real.sin (θ x)) • (‖q x‖ • n₀ x)) -
            (qf x - q x)‖ ≤
          ((M_V + 1) / c_imm + 2) * δ + (2 * (M_V + 1) / c_imm + 2 * (M_V + 1) + 2) * δ + δ := by
        have ht1 := norm_sub_le
          (((sf * Real.cos (θ x)) • qf x - (sq * Real.cos (θ x)) • q x) +
            ((sf * Real.sin (θ x)) • (‖qf x‖ • nf x) - (sq * Real.sin (θ x)) • (‖q x‖ • n₀ x)))
          (qf x - q x)
        have ht2 := norm_add_le
          ((sf * Real.cos (θ x)) • qf x - (sq * Real.cos (θ x)) • q x)
          ((sf * Real.sin (θ x)) • (‖qf x‖ • nf x) - (sq * Real.sin (θ x)) • (‖q x‖ • n₀ x))
        linarith [hq_cl]
      have hL_ge : ((M_V + 1) / c_imm + 2) + (2 * (M_V + 1) / c_imm + 2 * (M_V + 1) + 2) + 1 ≤ L_Λ := by
        dsimp only [L_Λ]
        have hpos : 0 ≤ (M_V + 1) / c_imm := by positivity
        ring_nf at hpos ⊢
        linarith
      exact htri.trans (by
        calc
          _ = (((M_V+1)/c_imm+2)+(2*(M_V+1)/c_imm+2*(M_V+1)+2)+1)*δ := by ring
          _ ≤ L_Λ*δ := mul_le_mul_of_nonneg_right hL_ge hδ_pos.le)
    have hδ_le : L_Λ * δ ≤ η / 2 := by
      have h1' : δ ≤ η / (2 * L_Λ) := (min_le_right _ _).trans (min_le_right _ _)
      calc L_Λ * δ ≤ L_Λ * (η / (2 * L_Λ)) := mul_le_mul_of_nonneg_left h1' hLΛ_pos.le
        _ = η / 2 := by field_simp [hLΛ_pos.ne']
    have hcs_uv : |inner ℝ u v| ≤ ‖v‖ := by
      calc |inner ℝ u v| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
        _ = ‖v‖ := by rw [hu, one_mul]
    have hsplit : fderiv ℝ V_tmp x v - (fderiv ℝ V x v + (inner ℝ u v) • (Λ_ex x - q x)) =
        (fderiv ℝ V_tmp x v - (fderiv ℝ V x v + (inner ℝ u v) • (Λ x - qf x))) +
        (inner ℝ u v) • ((Λ x - qf x) - (Λ_ex x - q x)) := by
      simp only [smul_sub]; abel
    rw [hsplit]
    calc ‖(fderiv ℝ V_tmp x v - (fderiv ℝ V x v + (inner ℝ u v) • (Λ x - qf x))) +
            (inner ℝ u v) • ((Λ x - qf x) - (Λ_ex x - q x))‖
        ≤ ‖fderiv ℝ V_tmp x v - (fderiv ℝ V x v + (inner ℝ u v) • (Λ x - qf x))‖ +
          ‖(inner ℝ u v) • ((Λ x - qf x) - (Λ_ex x - q x))‖ := norm_add_le _ _
      _ ≤ (η / 2) * ‖v‖ + |inner ℝ u v| * ‖(Λ x - qf x) - (Λ_ex x - q x)‖ := by
          rw [norm_smul, Real.norm_eq_abs]; exact add_le_add h1 le_rfl
      _ ≤ (η / 2) * ‖v‖ + ‖v‖ * (η / 2) :=
          add_le_add le_rfl (mul_le_mul hcs_uv (hΛ_diff.trans hδ_le) (norm_nonneg _) (norm_nonneg v))
      _ = η * ‖v‖ := by ring
  -- Exact metric identity for `fderiv ℝ V x v + ⟨u, v⟩ (Λ_ex x - q x)` on `K`.
  have hexact_metric : ∀ x ∈ K, ∀ v : PL.𝔼 n,
      ‖fderiv ℝ V x v + (inner ℝ u v) • (Λ_ex x - q x)‖ ^ 2 =
        ‖fderiv ℝ V x v‖ ^ 2 + (a x) ^ 2 * (inner ℝ u v) ^ 2 := by
    intro x hx v
    have hqlb := (hq_bounds x hx).1
    have hq_pos : 0 < ‖q x‖ := lt_of_lt_of_le hc_imm hqlb
    have hΛex_norm : ‖Λ_ex x‖ ^ 2 = ‖q x‖ ^ 2 + (a x) ^ 2 := by
      dsimp only [Λ_ex]
      have horth : inner ℝ
          ((Real.sqrt (1 + (a x / ‖q x‖) ^ 2) * Real.cos (θ x)) • q x)
          ((Real.sqrt (1 + (a x / ‖q x‖) ^ 2) * Real.sin (θ x)) • (‖q x‖ • n₀ x)) = 0 := by
        rw [inner_smul_left, inner_smul_right, inner_smul_right, hq_orth_n₀ x hx]; simp
      rw [norm_add_sq_real, horth, norm_smul, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg hq_pos.le,
        hn₀_unit x hx, mul_one, mul_pow, mul_pow, sq_abs, sq_abs]
      have hsc : Real.cos (θ x) ^ 2 + Real.sin (θ x) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
      have hsq : Real.sqrt (1 + (a x / ‖q x‖) ^ 2) ^ 2 = 1 + (a x / ‖q x‖) ^ 2 :=
        Real.sq_sqrt (by positivity)
      have h1 : (Real.sqrt (1 + (a x / ‖q x‖) ^ 2) * Real.cos (θ x)) ^ 2 * ‖q x‖ ^ 2 +
          (Real.sqrt (1 + (a x / ‖q x‖) ^ 2) * Real.sin (θ x)) ^ 2 * ‖q x‖ ^ 2 =
          (1 + (a x / ‖q x‖) ^ 2) * ‖q x‖ ^ 2 := by
        calc _ = Real.sqrt (1 + (a x / ‖q x‖) ^ 2) ^ 2 *
              (Real.cos (θ x) ^ 2 + Real.sin (θ x) ^ 2) * ‖q x‖ ^ 2 := by ring
          _ = (1 + (a x / ‖q x‖) ^ 2) * ‖q x‖ ^ 2 := by rw [hsq, hsc, mul_one]
      have h2 : (1 + (a x / ‖q x‖) ^ 2) * ‖q x‖ ^ 2 = ‖q x‖ ^ 2 + (a x) ^ 2 := by
        field_simp [hq_pos.ne']
      linarith
    -- Decompose `v = v_ker + ⟨u, v⟩ u` with `v_ker ∈ U_ker`.
    let v_ker : PL.𝔼 n := v - (inner ℝ u v) • u
    have hv_ker_mem : v_ker ∈ U_ker := by
      intro w hw
      rw [Submodule.mem_span_singleton] at hw
      obtain ⟨c, rfl⟩ := hw
      rw [inner_smul_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]
      simp
    obtain ⟨ξ, hξ⟩ := hq_span x hx
    let w_ker : PL.𝔼 N := fderiv ℝ V x v_ker + (inner ℝ u v) • (fderiv ℝ V x u - q x)
    have hdV_eq : fderiv ℝ V x v = w_ker + (inner ℝ u v) • q x := by
      have hv_eq : v = v_ker + (inner ℝ u v) • u := by dsimp only [v_ker]; abel
      conv_lhs => rw [hv_eq, map_add, map_smul]
      dsimp only [w_ker]; rw [smul_sub]; abel
    have hw_ker_orth_q : inner ℝ w_ker (q x) = 0 := by
      have hv_ker_span : v_ker = ∑ i : Fin k_ker, (b_ker.repr ⟨v_ker, hv_ker_mem⟩ i) • (b_ker i : PL.𝔼 n) := by
        have h1 := b_ker.sum_repr ⟨v_ker, hv_ker_mem⟩
        simpa using congrArg Subtype.val h1.symm
      dsimp only [w_ker]
      rw [inner_add_left, inner_smul_left, hξ, hv_ker_span, map_sum, sum_inner, sum_inner]
      simp_rw [map_smul, inner_smul_left, hq_orth_ker x hx]
      simp
    have hw_ker_orth_n₀ : inner ℝ w_ker (n₀ x) = 0 := by
      dsimp only [w_ker]
      rw [inner_add_left, inner_smul_left, inner_sub_left, hn₀_orth x hx, hn₀_orth x hx, hq_orth_n₀ x hx]
      simp
    have hw_ker_orth_Λ : inner ℝ w_ker (Λ_ex x) = 0 := by
      dsimp only [Λ_ex]
      rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
        hw_ker_orth_q, hw_ker_orth_n₀]
      simp
    have h1 := (localized_wave_leading_metric_bound w_ker (q x) (Λ_ex x) (inner ℝ u v) (a x) 1
      zero_le_one le_rfl hw_ker_orth_q hw_ker_orth_Λ hΛex_norm).2 rfl
    rw [one_mul] at h1
    rw [hdV_eq]; exact h1
  -- Deduce the metric bound on `K`.
  have hmetric_bd : ∀ x ∈ K, ∀ v : PL.𝔼 n,
      |‖fderiv ℝ V_new x v‖ ^ 2 - (‖fderiv ℝ V x v‖ ^ 2 + (a x) ^ 2 * (inner ℝ u v) ^ 2)| ≤
        ε_metric * ‖v‖ ^ 2 := by
    intro x hx v
    rw [← hexact_metric x hx v]
    set w1 := fderiv ℝ V_new x v
    set w2 := fderiv ℝ V x v + (inner ℝ u v) • (Λ_ex x - q x)
    have hdiff : ‖w1 - w2‖ ≤ η * ‖v‖ := hderiv_err x hx v
    have hw2_ub : ‖w2‖ ≤ (M_V + c_imm) * ‖v‖ := by
      have hsq : ‖w2‖ ^ 2 = ‖fderiv ℝ V x v‖ ^ 2 + (a x) ^ 2 * (inner ℝ u v) ^ 2 :=
        hexact_metric x hx v
      have h1 : ‖fderiv ℝ V x v‖ ≤ M_V * ‖v‖ := (hV_bounds x hx v).2
      have h2 : |a x| * |inner ℝ u v| ≤ c_imm * ‖v‖ := by
        have hcs : |inner ℝ u v| ≤ ‖v‖ := by
          calc |inner ℝ u v| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
            _ = ‖v‖ := by rw [hu, one_mul]
        have ha1 : |a x| ≤ c_imm := by linarith [ha_bd x]
        exact mul_le_mul ha1 hcs (abs_nonneg _) hc_imm.le
      have hsq_le : ‖w2‖ ^ 2 ≤ ((M_V + c_imm) * ‖v‖) ^ 2 := by
        rw [hsq]
        have ha_sq : (a x) ^ 2 * (inner ℝ u v) ^ 2 ≤ (c_imm * ‖v‖) ^ 2 := by
          have h := mul_self_le_mul_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h2
          calc (a x) ^ 2 * (inner ℝ u v) ^ 2
              = (|a x| * |inner ℝ u v|) * (|a x| * |inner ℝ u v|) := by rw [← sq_abs (a x), ← sq_abs (inner ℝ u v)]; ring
            _ ≤ (c_imm * ‖v‖) * (c_imm * ‖v‖) := h
            _ = (c_imm * ‖v‖) ^ 2 := (sq _).symm
        have hv_sq : ‖fderiv ℝ V x v‖ ^ 2 ≤ (M_V * ‖v‖) ^ 2 := by
          have h := mul_self_le_mul_self (norm_nonneg _) h1
          simpa [sq] using h
        nlinarith [sq_nonneg ‖v‖, mul_nonneg hMV.le hc_imm.le]
      exact le_of_sq_le_sq hsq_le (mul_nonneg (by positivity) (norm_nonneg v))
    have hw1_ub : ‖w1‖ ≤ (M_V + c_imm + η) * ‖v‖ := by
      calc ‖w1‖ = ‖(w1 - w2) + w2‖ := by congr 1; abel
        _ ≤ ‖w1 - w2‖ + ‖w2‖ := norm_add_le _ _
        _ ≤ η * ‖v‖ + (M_V + c_imm) * ‖v‖ := add_le_add hdiff hw2_ub
        _ = (M_V + c_imm + η) * ‖v‖ := by ring
    have hη_le1 : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hsum_ub : ‖w1‖ + ‖w2‖ ≤ 2 * (M_V + c_imm + 2) * ‖v‖ := by
      nlinarith [norm_nonneg v]
    have hsub_le : |‖w1‖ - ‖w2‖| ≤ η * ‖v‖ := (abs_norm_sub_norm_le w1 w2).trans hdiff
    have hfac : |‖w1‖ ^ 2 - ‖w2‖ ^ 2| = |‖w1‖ - ‖w2‖| * (‖w1‖ + ‖w2‖) := by
      rw [show ‖w1‖ ^ 2 - ‖w2‖ ^ 2 = (‖w1‖ - ‖w2‖) * (‖w1‖ + ‖w2‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [hfac]
    have hη_bd : η * (2 * (M_V + c_imm + 2)) ≤ ε_metric := by
      have h1 : η ≤ ε_metric / (4 * (M_V + c_imm + 2)) := (min_le_right _ _).trans (min_le_right _ _)
      calc η * (2 * (M_V + c_imm + 2))
          ≤ (ε_metric / (4 * (M_V + c_imm + 2))) * (2 * (M_V + c_imm + 2)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ε_metric / 2 := by field_simp [(by positivity : (M_V + c_imm + 2 : ℝ) ≠ 0)]; ring
        _ ≤ ε_metric := by linarith
    calc |‖w1‖ - ‖w2‖| * (‖w1‖ + ‖w2‖)
        ≤ (η * ‖v‖) * (2 * (M_V + c_imm + 2) * ‖v‖) :=
          mul_le_mul hsub_le hsum_ub (add_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hη_pos.le (norm_nonneg v))
      _ = (η * (2 * (M_V + c_imm + 2))) * ‖v‖ ^ 2 := by ring
      _ ≤ ε_metric * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hη_bd (sq_nonneg _)
  -- Step 6: Construct the new continuous unit normal `n₁` on `K` via normal rotation + Gram projection.
  have hVnew_lb : ∀ x ∈ K, ∀ v : PL.𝔼 n, c_new * ‖v‖ ≤ ‖fderiv ℝ V_new x v‖ := by
    intro x hx v
    have h1 := (abs_le.mp (hmetric_bd x hx v)).1
    have h2 : c_imm ^ 2 * ‖v‖ ^ 2 ≤ ‖fderiv ℝ V x v‖ ^ 2 := by
      have h := mul_self_le_mul_self (mul_nonneg hc_imm.le (norm_nonneg v)) (hV_bounds x hx v).1
      calc c_imm ^ 2 * ‖v‖ ^ 2 = (c_imm * ‖v‖) * (c_imm * ‖v‖) := by ring
        _ ≤ ‖fderiv ℝ V x v‖ * ‖fderiv ℝ V x v‖ := h
        _ = ‖fderiv ℝ V x v‖ ^ 2 := (sq _).symm
    have hsq : (c_new * ‖v‖) ^ 2 ≤ ‖fderiv ℝ V_new x v‖ ^ 2 := by
      dsimp only [c_new]
      nlinarith [sq_nonneg (a x * inner ℝ u v), sq_nonneg ‖v‖]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  let w_rot : PL.𝔼 n → PL.𝔼 N := fun x ↦
    (-Real.sin (θ x)) • (‖q x‖⁻¹ • q x) + Real.cos (θ x) • n₀ x
  have hw_rot_cont : ContinuousOn w_rot K := by
    have hθK : ContinuousOn θ K := hθ_cont.mono hK_Uq
    have hqne : ∀ x ∈ K, ‖q x‖ ≠ 0 := fun x hx ↦ (lt_of_lt_of_le hc_imm (hq_bounds x hx).1).ne'
    exact ((Real.continuous_sin.comp_continuousOn hθK).neg.smul
      ((hq_cont.norm.inv₀ hqne).smul hq_cont)).add
      ((Real.continuous_cos.comp_continuousOn hθK).smul hn₀_cont)
  have hw_rot_unit : ∀ x ∈ K, ‖w_rot x‖ = 1 := by
    intro x hx
    have hq_pos : 0 < ‖q x‖ := lt_of_lt_of_le hc_imm (hq_bounds x hx).1
    have horth : inner ℝ ((-Real.sin (θ x)) • (‖q x‖⁻¹ • q x)) (Real.cos (θ x) • n₀ x) = 0 := by
      rw [inner_smul_left, inner_smul_left, inner_smul_right, hq_orth_n₀ x hx]; simp
    have hsq : ‖w_rot x‖ ^ 2 = 1 := by
      dsimp only [w_rot]
      rw [norm_add_sq_real, horth, norm_smul, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hq_pos.le), Real.norm_eq_abs,
        hn₀_unit x hx, inv_mul_cancel₀ hq_pos.ne', mul_one, mul_one]
      simp only [sq_abs,neg_sq,mul_zero,add_zero]
      linarith [Real.sin_sq_add_cos_sq (θ x)]
    nlinarith [norm_nonneg (w_rot x)]
  have hw_rot_orth_exact : ∀ x ∈ K, ∀ v : PL.𝔼 n,
      inner ℝ (fderiv ℝ V x v + (inner ℝ u v) • (Λ_ex x - q x)) (w_rot x) = 0 := by
    intro x hx v
    have hq_pos : 0 < ‖q x‖ := lt_of_lt_of_le hc_imm (hq_bounds x hx).1
    let v_ker : PL.𝔼 n := v - (inner ℝ u v) • u
    have hv_ker_mem : v_ker ∈ U_ker := by
      intro w hw
      rw [Submodule.mem_span_singleton] at hw
      obtain ⟨c, rfl⟩ := hw
      rw [inner_smul_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]
      simp
    obtain ⟨ξ, hξ⟩ := hq_span x hx
    let w_ker : PL.𝔼 N := fderiv ℝ V x v_ker + (inner ℝ u v) • (fderiv ℝ V x u - q x)
    have hdV_eq : fderiv ℝ V x v = w_ker + (inner ℝ u v) • q x := by
      have hv_eq : v = v_ker + (inner ℝ u v) • u := by dsimp only [v_ker]; abel
      conv_lhs => rw [hv_eq, map_add, map_smul]
      dsimp only [w_ker]; rw [smul_sub]; abel
    have hcomb : fderiv ℝ V x v + (inner ℝ u v) • (Λ_ex x - q x) =
        w_ker + (inner ℝ u v) • Λ_ex x := by
      rw [hdV_eq, smul_sub]; abel
    rw [hcomb, inner_add_left, inner_smul_left]
    have hw_ker_q : inner ℝ w_ker (q x) = 0 := by
      have hv_ker_span : v_ker = ∑ i : Fin k_ker, (b_ker.repr ⟨v_ker, hv_ker_mem⟩ i) • (b_ker i : PL.𝔼 n) := by
        have h1 := b_ker.sum_repr ⟨v_ker, hv_ker_mem⟩
        simpa using congrArg Subtype.val h1.symm
      dsimp only [w_ker]
      rw [inner_add_left, inner_smul_left, hξ, hv_ker_span, map_sum, sum_inner, sum_inner]
      simp_rw [map_smul, inner_smul_left, hq_orth_ker x hx]
      simp
    have hw_ker_n : inner ℝ w_ker (n₀ x) = 0 := by
      dsimp only [w_ker]
      rw [inner_add_left, inner_smul_left, inner_sub_left, hn₀_orth x hx, hn₀_orth x hx, hq_orth_n₀ x hx]
      simp
    have h1 : inner ℝ w_ker (w_rot x) = 0 := by
      dsimp only [w_rot]
      rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, hw_ker_q, hw_ker_n]
      simp
    have h2 : inner ℝ (Λ_ex x) (w_rot x) = 0 := by
      have hnq : inner ℝ (n₀ x) (q x) = 0 := by rw [real_inner_comm, hq_orth_n₀ x hx]
      dsimp only [Λ_ex, w_rot]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hq_orth_n₀ x hx, hnq, hn₀_unit x hx,
        one_pow, mul_zero, zero_add]
      field_simp [hq_pos.ne']
      ring
    rw [h1, h2, mul_zero, add_zero]
  -- Project `w_rot` onto `(range (fderiv ℝ V_new x))ᗮ` continuously via `continuous_gram_orth_proj`.
  let b_full := EuclideanSpace.basisFun (Fin n) ℝ
  have hfderiv_new_cont : ContinuousOn (fderiv ℝ V_new) K :=
    (hVnew_C2.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).mono hKΩ
  have hv_full_cont : ∀ i : Fin n, ContinuousOn (fun x ↦ fderiv ℝ V_new x (b_full i)) K :=
    fun i ↦ (ContinuousLinearMap.apply ℝ (PL.𝔼 N) (b_full i)).continuous.comp_continuousOn hfderiv_new_cont
  have hv_full_li : ∀ x ∈ K, ∀ ξ : Fin n → ℝ,
      c_new ^ 2 * (∑ i, (ξ i) ^ 2) ≤ ‖∑ i, ξ i • fderiv ℝ V_new x (b_full i)‖ ^ 2 := by
    intro x hx ξ
    have hsum : ∑ i, ξ i • fderiv ℝ V_new x (b_full i) =
        fderiv ℝ V_new x (∑ i, ξ i • b_full i) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
    rw [hsum]
    have hnorm_sum : ‖∑ i, ξ i • b_full i‖ ^ 2 = ∑ i, (ξ i) ^ 2 := by
      have h1 : ∀ i j : Fin n, inner ℝ (b_full i) (b_full j) = if i = j then 1 else 0 := by
        intro i j
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl, real_inner_self_eq_norm_sq, b_full.orthonormal.1 i, one_pow]
        · rw [if_neg hij]; exact b_full.orthonormal.2 hij
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, h1]
      simp [sq]
    have hlb := hVnew_lb x hx (∑ i, ξ i • b_full i)
    have hsq := mul_self_le_mul_self (mul_nonneg hc_new_pos.le (norm_nonneg _)) hlb
    calc c_new ^ 2 * ∑ i, (ξ i) ^ 2
        = (c_new * ‖∑ i, ξ i • b_full i‖) * (c_new * ‖∑ i, ξ i • b_full i‖) := by
          rw [← hnorm_sum]; ring
      _ ≤ ‖fderiv ℝ V_new x (∑ i, ξ i • b_full i)‖ * ‖fderiv ℝ V_new x (∑ i, ξ i • b_full i)‖ := hsq
      _ = ‖fderiv ℝ V_new x (∑ i, ξ i • b_full i)‖ ^ 2 := (sq _).symm
  obtain ⟨p_rot, hp_cont, hp_orth_b, hp_span, hp_pyth⟩ :=
    continuous_gram_orth_proj K (fun x i ↦ fderiv ℝ V_new x (b_full i)) w_rot
      hv_full_cont hw_rot_cont c_new hc_new_pos hv_full_li
  have hp_pos : ∀ x ∈ K, 1 / 2 ≤ ‖p_rot x‖ := by
    intro x hx
    obtain ⟨ξ, hξ⟩ := hp_span x hx
    let z : PL.𝔼 n := ∑ i, ξ i • b_full i
    have hsub_eq : w_rot x - p_rot x = fderiv ℝ V_new x z := by
      rw [hξ, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
    have hsub_orth_p : inner ℝ (w_rot x - p_rot x) (p_rot x) = 0 := by
      rw [hξ, sum_inner]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [inner_smul_left, hp_orth_b x hx i, mul_zero]
    have hsub_sq : ‖w_rot x - p_rot x‖ ^ 2 ≤ (η / c_new) * ‖w_rot x - p_rot x‖ := by
      have h1 : ‖w_rot x - p_rot x‖ ^ 2 = inner ℝ (w_rot x - p_rot x) (w_rot x) := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_right, hsub_orth_p, sub_zero]
      conv_lhs => rw [h1, hsub_eq]
      have h2 : inner ℝ (fderiv ℝ V_new x z) (w_rot x) =
          inner ℝ (fderiv ℝ V_new x z - (fderiv ℝ V x z + (inner ℝ u z) • (Λ_ex x - q x))) (w_rot x) := by
        rw [inner_sub_left, hw_rot_orth_exact x hx z, sub_zero]
      rw [h2]
      have h3 : inner ℝ (fderiv ℝ V_new x z - (fderiv ℝ V x z + (inner ℝ u z) • (Λ_ex x - q x))) (w_rot x) ≤
          η * ‖z‖ := by
        calc _ ≤ ‖fderiv ℝ V_new x z - (fderiv ℝ V x z + (inner ℝ u z) • (Λ_ex x - q x))‖ * ‖w_rot x‖ :=
              real_inner_le_norm _ _
          _ ≤ (η * ‖z‖) * 1 := by
              rw [hw_rot_unit x hx]; exact mul_le_mul_of_nonneg_right (hderiv_err x hx z) zero_le_one
          _ = η * ‖z‖ := mul_one _
      have h4 : ‖z‖ ≤ ‖w_rot x - p_rot x‖ / c_new := by
        rw [le_div_iff₀ hc_new_pos, mul_comm, hsub_eq]
        exact hVnew_lb x hx z
      calc inner ℝ (fderiv ℝ V_new x z - (fderiv ℝ V x z + (inner ℝ u z) • (Λ_ex x - q x))) (w_rot x)
          ≤ η * ‖z‖ := h3
        _ ≤ η * (‖w_rot x - p_rot x‖ / c_new) := mul_le_mul_of_nonneg_left h4 hη_pos.le
        _ = (η / c_new) * ‖w_rot x - p_rot x‖ := by ring
    have hsub_le : ‖w_rot x - p_rot x‖ ≤ 1 / 4 := by
      have hηc : η / c_new ≤ 1 / 4 := by
        rw [div_le_iff₀ hc_new_pos]
        exact (min_le_left _ _).trans (by ring_nf; exact le_rfl)
      by_cases h0 : ‖w_rot x - p_rot x‖ = 0
      · rw [h0]; norm_num
      · have hpos : 0 < ‖w_rot x - p_rot x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have hle : ‖w_rot x - p_rot x‖ ≤ η / c_new := by nlinarith
        exact hle.trans hηc
    have hpy := hp_pyth x hx
    rw [hw_rot_unit x hx, one_pow] at hpy
    have hsq_ge : (1 / 2 : ℝ) ^ 2 ≤ ‖p_rot x‖ ^ 2 := by nlinarith [norm_nonneg (w_rot x - p_rot x)]
    nlinarith [norm_nonneg (p_rot x)]
  let n₁ : PL.𝔼 n → PL.𝔼 N := fun x ↦ ‖p_rot x‖⁻¹ • p_rot x
  refine ⟨V_new, n₁, hVnew_C2, hVnew_C0, hVnew_zero, hmetric_bd, ?_, ?_, ?_⟩
  · exact (hp_cont.norm.inv₀ (fun x hx ↦ (lt_of_lt_of_le (by norm_num) (hp_pos x hx)).ne')).smul hp_cont
  · intro x hx
    have hpos : 0 < ‖p_rot x‖ := lt_of_lt_of_le (by norm_num) (hp_pos x hx)
    dsimp only [n₁]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  · intro x hx v
    have hv_span : v = ∑ i : Fin n, (b_full.repr v i) • b_full i := (b_full.sum_repr v).symm
    dsimp only [n₁]
    rw [inner_smul_right, hv_span, map_sum, sum_inner]
    simp_rw [map_smul, inner_smul_left, hp_orth_b x hx]
    simp


end FaceStepData
end PL
