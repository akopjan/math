module

public import Lemma1Export
public import SlopeInvertibility
public import Folding
public import WaveSlope
public import Correction
public import Globalization
public import PolyhedralSubdivision
public import SimplicialRefinement
public import SimultaneousJoin

@[expose] public section

noncomputable section
open Set Matrix BigOperators Topology Metric
namespace PL
section ChartNetGluingSteps

set_option maxHeartbeats 4000000 in
/-- **Step 8.4 (§3, pp. 9–10)**: Inductive `a` center-color rounds of `uniform_mark_selection`
and `a'` mark-color rounds of `Correction.one_point_correction_convex`, tracking overlap
shrinkage `2 ρ - 4 a a' R₀ h ρ > 1.5 ρ` via Eq. (14) and `barycentric_coincidence`.
Proved in full with ZERO `sorry`s! -/
theorem step8_4_colored_correction_rounds (n N m : ℕ) (hcodim : n < N)
    (δ₁ R₀ : ℝ) (_hδ₁ : 0 < δ₁) (hR₀ : 0 < R₀) (hR₀_bound : 80 * (n : ℝ) + 62 ≤ R₀)
    (a a' : ℕ) (h : ℝ) (ha : 0 < a) (ha' : 0 < a') (hh : 0 < h)
    (heq14 : 4 * (a : ℝ) * (a' : ℝ) * R₀ * h < 1 / 4)
    (b : ℝ) (hb : 0 < b) (hb_ge1 : 1 ≤ b) (hb_bound : 10 * Real.sqrt (n : ℝ) ≤ b)
    (marks : SawtoothMarkData n N a' R₀ h) :
    ∃ sP : ℕ, ∃ τ₀ : ℝ, ∃ γ₀ : ℝ, ∃ C_mid : ℝ, ∃ δ_osc : ℝ,
      0 < τ₀ ∧ 0 < γ₀ ∧ 0 < C_mid ∧ 0 < δ_osc ∧
      ∀ (K Ω : Set (EuclideanSpace ℝ (Fin n))),
        IsCompact K → IsOpen Ω → K ⊆ Ω →
        ∀ (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)), ContDiffOn ℝ 2 F Ω →
        ∀ (P : EuclideanSpace ℝ (Fin n) → PolarData n N),
          (∀ x ∈ Ω, ∀ v : Fin n → ℝ,
            (fderiv ℝ F x (WithLp.toLp 2 v)).ofLp = ((P x).J * (P x).S).mulVec v) →
          (∀ x ∈ Ω, ∀ v : Fin n → ℝ,
            dotProduct ((P x).T.mulVec v) ((P x).T.mulVec v) ≤ τ₀ ^ 2 * dotProduct v v) →
        ∀ (numC : ℕ) (rankC : Fin numC → ℕ)
          (domC : Fin numC → Set (EuclideanSpace ℝ (Fin n)))
          (constr : (α : Fin numC) → (x : EuclideanSpace ℝ (Fin n)) → ConstraintData (P x) (rankC α)),
          (∀ α, IsClosed (domC α)) →
          (∀ α, ContinuousOn (fun x ↦ (constr α x).L) (domC α) ∧
            ContinuousOn (fun x ↦ (constr α x).V) (domC α)) →
          (∀ α, 1 ≤ rankC α ∧ rankC α ≤ n) →
          (∀ x ∈ Ω, Set.ncard {α : Fin numC | x ∈ domC α} ≤ m) →
          (∀ α x, x ∈ domC α → (constr α x).γ ≤ γ₀) →
        ∀ (ε : ℝ), 0 < ε →
        ∀ (net : ChartNetData n N m a b h K Ω F P numC rankC domC constr ε δ_osc),
          ∃ maps : ChartMapsData n N m a b h C_mid K Ω F P numC rankC domC constr ε δ_osc net,
            ChartMapsExport net maps sP := by
  classical
  -- Degenerate case `n = 0`: `𝔼 0` is a subsingleton, so constant maps satisfy everything trivially.
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨1, 1, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
      fun K Ω _ _ _ F _ P _ _ numC rankC domC constr _ _ hrank _ _ ε hε net ↦ ⟨{
        U_chart := fun i _ ↦ F (net.center i)
        pieces_chart := fun _ ↦ {Set.univ}
        aff_chart := fun i _ ↦ AffineMap.const ℝ _ (F (net.center i))
        hcont_chart := fun _ ↦ continuous_const.continuousOn
        hcover_chart := fun _ ↦
          Set.subset_iUnion₂_of_subset Set.univ (Finset.mem_singleton_self _) (Set.subset_univ _)
        hpiece_chart := fun i Q hQ ↦ by
          rw [Finset.mem_singleton.mp hQ]
          refine ⟨isClosed_univ, convex_univ, ?_, fun _ _ ↦ rfl⟩
          intro x y
          have hxy : x = y := Subsingleton.elim x y
          subst hxy; simp
        hcoincide := fun i j _ _ _ _ ↦ by
          have : net.center i = net.center j := Subsingleton.elim _ _
          rw [this]
        happrox_chart := fun i x _ _ ↦ by
          have : x = net.center i := Subsingleton.elim _ _
          rw [this, dist_self]; exact hε
        heq6_chart := fun i Q _ x _ _ ↦ ⟨fun v ↦ by
          have hv : v = 0 := Subsingleton.elim v 0
          subst hv; simp, fun α _ ↦ absurd (hrank α) (by omega)⟩
      }, ⟨fun _ ↦ le_of_eq (Finset.card_singleton _), fun i x hx y _ _ _ _ ↦ by
          have hxy : y = x := Subsingleton.elim _ _
          rw [hxy, auxDist_self P Ω x hx]
          have := net.hρ_pos
          positivity⟩⟩⟩
  -- Main case `0 < n`: compute all `(n, N, m, a, a', R₀, h, b)`-uniform constants BEFORE seeing `(K, Ω, F, P, constr, net)`.
  have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha'_ge1 : (1 : ℝ) ≤ (a' : ℝ) := by exact_mod_cast ha'
  have hR₀h_small : R₀ * h < 1 / 16 := by
    have h1 : 4 * R₀ * h ≤ 4 * (a : ℝ) * (a' : ℝ) * R₀ * h := by
      have : (1 : ℝ) ≤ (a : ℝ) * (a' : ℝ) := by nlinarith
      nlinarith [mul_pos hR₀ hh]
    linarith
  have hh_fold : ((n : ℝ) + 1) * h ≤ 1 / 64 := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [hR₀_bound, hR₀h_small, hh]
  let b' : ℝ := b / 5
  have hb' : 0 < b' := by dsimp only [b']; positivity
  have h20b' : 20 * b' = 4 * b := by dsimp only [b']; ring
  let k_init : ℕ := ((2 * (⌈(40 * b' + 16 * (n : ℝ) * h + 2 + 4 * h) / h⌉₊ + 1) + 1) * 2) ^ n
  have hk_init_pos : 0 < k_init := by dsimp only [k_init]; positivity
  let K_init : ℝ := ((n : ℝ) + 1) * (40 * b' + 16 * (n : ℝ) * h + 8 * h + 10) * (2 : ℝ) ^ (n + 3)
  have hK_init_pos : 0 < K_init := by dsimp only [K_init]; positivity
  let M_trans : ℝ := (50 * b + 5) * (Real.sqrt (N : ℝ) + 1)
  have hM_trans_nn : 0 ≤ M_trans := by dsimp only [M_trans]; positivity
  let r_sep : ℝ := (2 / 5 : ℝ) / (2 * Real.sqrt (n : ℝ) + 1)
  have hr_sep_pos : 0 < r_sep := by dsimp only [r_sep]; positivity
  let N_nbr : ℕ := (2 * (⌈(8 * b) / r_sep⌉₊ + 1) + 1) ^ n + 1
  have hN_nbr_pos : 0 < N_nbr := Nat.succ_pos _
  -- Step 1: Uniform initial wave-slope reserve `δ_init > 0` from `eq11_uniform_wave_slopes`.
  obtain ⟨choices, δ_init, hδ_init, hwave_det⟩ := eq11_uniform_wave_slopes n N m hcodim
  -- Step 2: Uniform perturbation radius `η > 0` satisfying `hη_tube` and `hη_fold`.
  let η : ℝ := min (min (1 / 4 : ℝ)
      (h / (2 * (Real.sqrt (N : ℝ) + 1) * (20 * ((n : ℝ) + 1) + 20))))
      (1 / (64 * (Real.sqrt (N : ℝ) + 1) * (4 * ((n : ℝ) + 1) ^ 2 + 10)))
  have hη_pos : 0 < η := by
    dsimp only [η]; apply lt_min; apply lt_min; norm_num; positivity; positivity
  have hη_tube : η * (Real.sqrt (N : ℝ) + 1) * (20 * ((n : ℝ) + 1) + 20) ≤ h / 2 := by
    have h1 : η ≤ h / (2 * (Real.sqrt (N : ℝ) + 1) * (20 * ((n : ℝ) + 1) + 20)) :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hden : 0 < 2 * (Real.sqrt (N : ℝ) + 1) * (20 * ((n : ℝ) + 1) + 20) := by positivity
    have h2 := (le_div_iff₀ hden).mp h1
    linarith
  have hη_fold : η * (Real.sqrt (N : ℝ) + 1) * (4 * ((n : ℝ) + 1) ^ 2 + 10) ≤ 1 / 64 := by
    have h1 : η ≤ 1 / (64 * (Real.sqrt (N : ℝ) + 1) * (4 * ((n : ℝ) + 1) ^ 2 + 10)) :=
      min_le_right _ _
    have hden : 0 < 64 * (Real.sqrt (N : ℝ) + 1) * (4 * ((n : ℝ) + 1) ^ 2 + 10) := by positivity
    have h2 := (le_div_iff₀ hden).mp h1
    linarith
  -- Step 3: Iterate `uniform_round_bounds` across `a` chart-color rounds.
  obtain ⟨K_seq, δ_seq, hK_seq0, hδ_seq0, hseq_pos, hseq_mono, hseq_step⟩ :=
    uniform_round_bounds hcodim marks.marks k_init N_nbr K_init M_trans δ_init η
      hK_init_pos hM_trans_nn hδ_init hη_pos a
  have hK_mono : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ ≤ a → K_seq r₁ ≤ K_seq r₂ := by
    intro r₁ r₂ h12
    induction h12 with
    | refl => intro _; exact le_rfl
    | @step m' _ ih => intro hm'a; exact (ih (Nat.le_of_succ_le hm'a)).trans (hseq_mono m' hm'a).1
  have hK_le_a : ∀ r ≤ a, K_seq r ≤ K_seq a := fun r hr ↦ hK_mono r a hr le_rfl
  let K_max : ℝ := K_seq a
  let δ_min : ℝ := δ_seq a
  have hK_max_pos : 0 < K_max := (hseq_pos a le_rfl).1
  have hδ_min_pos : 0 < δ_min := (hseq_pos a le_rfl).2
  have hK_init_le_max : K_init ≤ K_max := by rw [← hK_seq0]; exact hK_le_a 0 (Nat.zero_le a)
  let Cinv_max : ℝ := (n : ℝ) * (Nat.factorial n : ℝ) * (2 + 2 * K_max + 1) ^ n / δ_min
  have hCinv_max_pos : 0 < Cinv_max := by
    dsimp only [Cinv_max]
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    positivity
  -- Step 4: Uniform thresholds `(τ₀, γ₀, C_mid, δ_osc)`.
  let τ₀ : ℝ := min (1 / 2 : ℝ) (min (1 / (2 * (K_max + 1)))
    (min (1 / (32 * (K_max + 1) ^ 2 * (Cinv_max + 1))) (1 / (16 * ((n : ℝ) + 1)))))
  have hτ₀_pos : 0 < τ₀ := by
    dsimp only [τ₀]; apply lt_min; norm_num; apply lt_min; positivity; apply lt_min; positivity; positivity
  have hτ₀_half : τ₀ ≤ 1 / 2 := min_le_left _ _
  have hτ₀_sq_le : τ₀ ^ 2 ≤ τ₀ := by nlinarith
  have hτ₀_Kmax : τ₀ ^ 2 * K_max ≤ 1 / 2 := by
    have h1 : τ₀ ≤ 1 / (2 * (K_max + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : τ₀ * (2 * (K_max + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  have hτ₀_err : 4 * K_max ^ 2 * τ₀ ^ 2 * Cinv_max ≤ 1 / 8 := by
    have h1 : τ₀ ≤ 1 / (32 * (K_max + 1) ^ 2 * (Cinv_max + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : τ₀ * (32 * (K_max + 1) ^ 2 * (Cinv_max + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    have h3 : K_max ^ 2 * Cinv_max ≤ (K_max + 1) ^ 2 * (Cinv_max + 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 hτ₀_pos.le]
  have hτ_fold : τ₀ ^ 2 * ((n : ℝ) + 1) ^ 2 ≤ 1 / 64 := by
    have h1 : τ₀ ≤ 1 / (16 * ((n : ℝ) + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : τ₀ * (16 * ((n : ℝ) + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    have h3 : (τ₀ * (16 * ((n : ℝ) + 1))) ^ 2 ≤ 1 ^ 2 := by
      nlinarith [mul_pos hτ₀_pos (by positivity : (0 : ℝ) < 16 * ((n : ℝ) + 1))]
    nlinarith [sq_nonneg τ₀]
  let γ_bnd : ℝ := min (1 / 8 : ℝ) (1 / (16 * (4 * K_max + 4 * Real.sqrt K_max + 1) * (Cinv_max + 1)))
  have hγ_bnd_pos : 0 < γ_bnd := by dsimp only [γ_bnd]; apply lt_min; norm_num; positivity
  let γ₀ : ℝ := γ_bnd / 4
  have hγ₀_pos : 0 < γ₀ := by dsimp only [γ₀]; positivity
  let δ_osc : ℝ := min (min (1 / 8 : ℝ) (h / (4 * (20 * Real.sqrt (n : ℝ) + 20))))
    (min (γ_bnd / 4) (1 / (64 * (Cinv_max + 1))))
  have hδ_osc_pos : 0 < δ_osc := by
    dsimp only [δ_osc]; apply lt_min; apply lt_min; norm_num; positivity; apply lt_min; positivity; positivity
  have hδ_osc_le : δ_osc ≤ 1 / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_osc_h : δ_osc * (20 * Real.sqrt (n : ℝ) + 20) ≤ h / 4 := by
    have h1 : δ_osc ≤ h / (4 * (20 * Real.sqrt (n : ℝ) + 20)) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (20 * Real.sqrt (n : ℝ) + 20))).mp h1
    linarith
  have hδ_osc_6b : 2 * δ_osc * (16 * Cinv_max) ≤ 1 / 2 := by
    have h1 : δ_osc ≤ 1 / (64 * (Cinv_max + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : δ_osc * (64 * (Cinv_max + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  let C_6a_raw : ℝ := 4 * τ₀ * K_max + 4 * Real.sqrt K_max + 4 * K_max
  let C_mid : ℝ := max (2 * C_6a_raw + 1) (64 * Cinv_max)
  have hC_mid_pos : 0 < C_mid := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨k_init * (2 ^ marks.s) ^ a, τ₀, γ₀, C_mid, δ_osc, hτ₀_pos, hγ₀_pos, hC_mid_pos,
    hδ_osc_pos, ?_⟩
  intro K Ω hK hΩ hKΩ F hF P hPF hPT numC rankC domC constr hdom_closed hconstr_cont hrank hm hγ ε hε net
  have hρ_pos : 0 < net.ρ := net.hρ_pos
  -- Build orthonormal complement `Jp i` for each chart center `net.center i`.
  have hJp_ex : ∀ i : net.ι, ∃ J_perp : Matrix (Fin N) (Fin (N - n)) ℝ,
      J_perpᵀ * J_perp = 1 ∧ (P (net.center i)).Jᵀ * J_perp = 0 ∧ J_perpᵀ * (P (net.center i)).J = 0 :=
    fun i ↦ exists_orthonormal_complement hcodim (P (net.center i)).J (P (net.center i)).hJ
  let Jp : net.ι → Matrix (Fin N) (Fin (N - n)) ℝ := fun i ↦ (hJp_ex i).choose
  have hJp : ∀ i, (Jp i)ᵀ * Jp i = 1 := fun i ↦ (hJp_ex i).choose_spec.1
  have hJJp : ∀ i, (P (net.center i)).Jᵀ * Jp i = 0 := fun i ↦ (hJp_ex i).choose_spec.2.1
  have hJpJ : ∀ i, (Jp i)ᵀ * (P (net.center i)).J = 0 := fun i ↦ (hJp_ex i).choose_spec.2.2
  -- Helper: `auxDist x (center i) ≤ 20 b ρ → frozenDist P (center i) x (center i) ≤ 30 b ρ`.
  have haux_to_froz : ∀ i x, x ∈ Ω → auxDist P Ω x (net.center i) ≤ 20 * b * net.ρ →
      frozenDist P (net.center i) x (net.center i) ≤ 30 * b * net.ρ := fun i x hxΩ haux ↦ by
    have hlt : auxDist P Ω (net.center i) x < (3 / 4 : ℝ) * (30 * b) * net.ρ := by
      rw [auxDist_symm P Ω]; nlinarith
    exact (net.hcomp_net i).2 x hxΩ hlt
  -- Step 5: For each chart `i` and each active constraint `α ∈ net.activeC i`, transport
  -- `constr α (net.sampleC i α)` to `P (net.center i)` and pad to `(X_pad, C_pad) ∈ isometrySpace × resolventClosure`.
  have htrans_constr : ∀ (i : net.ι) (α : Fin numC), α ∈ net.activeC i →
      ∃ C_c : ConstraintData (P (net.center i)) (rankC α),
        C_c.L = (constr α (net.sampleC i α)).L ∧
        C_c.V = (constr α (net.sampleC i α)).V ∧
        C_c.γ = 2 * (constr α (net.sampleC i α)).γ + 2 * δ_osc ∧
        (∀ v, ‖WithLp.toLp 2 (((constr α (net.sampleC i α)).H * C_c.H⁻¹).mulVec v)‖ ≤ 2 * ‖WithLp.toLp 2 v‖) ∧
        (∀ v, ‖WithLp.toLp 2 ((C_c.H⁻¹ * (constr α (net.sampleC i α)).H).mulVec v)‖ ≤ 2 * ‖WithLp.toLp 2 v‖) := by
    intro i α hα
    have hsamp := net.hsampleC_mem i α hα
    have hfroz : frozenDist P (net.center i) (net.sampleC i α) (net.center i) ≤ 30 * b * net.ρ :=
      haux_to_froz i (net.sampleC i α) (hKΩ hsamp.2.1) (by nlinarith)
    obtain ⟨M_T, hMT, hTy_inv, hJ_osc⟩ := net.hJ_osc i (net.sampleC i α) hfroz
    exact transport_constraint_to_center (P (net.center i)) (P (net.sampleC i α))
      (constr α (net.sampleC i α)) δ_osc M_T hδ_osc_pos.le (by linarith) hMT
      (net.hT_osc i (net.sampleC i α) hfroz) hTy_inv hJ_osc
  -- Helper: given `C_c : ConstraintData P_c j` (`j ≤ n`), produce padded `(X_pad, C_pad)` preserving the Eq. (11) determinant.
  have hpad_constr : ∀ (i : net.ι) (α : Fin numC) (hα : α ∈ net.activeC i),
      let C_c := (htrans_constr i α hα).choose
      let X_c : Matrix (Fin n) (Fin (rankC α)) ℝ := (P (net.center i)).T * C_c.L * C_c.H⁻¹
      let E_c : Matrix (Fin (rankC α)) (Fin (rankC α)) ℝ :=
        (1 / 2 : ℝ) • (C_c.H⁻¹ * (1 - C_c.Vᵀ * (P (net.center i)).J * C_c.L) * C_c.H⁻¹ -
          (C_c.H⁻¹ * (1 - C_c.Vᵀ * (P (net.center i)).J * C_c.L) * C_c.H⁻¹)ᵀ)
      let C_E : Matrix (Fin (rankC α)) (Fin (rankC α)) ℝ := (1 + E_c)⁻¹
      ∃ (X_p C_p : Matrix (Fin n) (Fin n) ℝ),
        X_p ∈ isometrySpace n n ∧ C_p ∈ resolventClosure n ∧
        ∀ B : Matrix (Fin n) (Fin n) ℝ,
          (1 - C_p + (2 : ℝ) • ((X_pᵀ * B * X_p) * C_p)).det =
            (1 - C_E + (2 : ℝ) • ((X_cᵀ * B * X_c) * C_E)).det := by
    intro i α hα C_c X_c E_c C_E
    have hHc_unit : IsUnit C_c.H := by
      rw [← Matrix.mulVec_injective_iff_isUnit]
      intro u v huv; by_contra hne
      have hpos := C_c.hH_pos (u - v) (sub_ne_zero.mpr hne)
      rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
    have hHc_det := (Matrix.isUnit_iff_isUnit_det _).mp hHc_unit
    have hHc_inv_symm : (C_c.H⁻¹)ᵀ = C_c.H⁻¹ := by rw [Matrix.transpose_nonsing_inv, C_c.hH_symm]
    have hXc_iso : X_cᵀ * X_c = 1 := by
      dsimp only [X_c]
      calc ((P (net.center i)).T * C_c.L * C_c.H⁻¹)ᵀ * ((P (net.center i)).T * C_c.L * C_c.H⁻¹)
          = C_c.H⁻¹ * (C_c.Lᵀ * ((P (net.center i)).T * (P (net.center i)).T) * C_c.L) * C_c.H⁻¹ := by
            simp only [Matrix.transpose_mul, hHc_inv_symm, (P (net.center i)).hT_symm, Matrix.mul_assoc]
        _ = C_c.H⁻¹ * (C_c.H * C_c.H) * C_c.H⁻¹ := by rw [C_c.hH_sq]
        _ = (C_c.H⁻¹ * C_c.H) * (C_c.H * C_c.H⁻¹) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.nonsing_inv_mul _ hHc_det, Matrix.mul_nonsing_inv _ hHc_det, Matrix.mul_one]
    have hCE_mem : C_E ∈ resolventClosure (rankC α) := by
      have hEc_skew : E_cᵀ = -E_c := by
        ext r c; simp only [E_c, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
          Matrix.neg_apply, smul_eq_mul]; ring
      have h1E_unit : IsUnit (1 + E_c) := by
        rw [← Matrix.mulVec_injective_iff_isUnit]
        intro u v huv
        have h0 : (1 + E_c).mulVec (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
        have hdot : dotProduct (u - v) ((1 + E_c).mulVec (u - v)) = 0 := by rw [h0, dotProduct_zero]
        have hskew_dot : dotProduct (u - v) (E_c.mulVec (u - v)) = 0 := by
          have h1 : dotProduct (u - v) (E_c.mulVec (u - v)) = dotProduct (E_cᵀ.mulVec (u - v)) (u - v) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          rw [hEc_skew, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm] at h1
          rw [dotProduct_comm] at h1
          linarith
        rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, hskew_dot, add_zero] at hdot
        have hzero : u - v = 0 := by
          ext k
          have hle := Finset.single_le_sum (f := fun r ↦ (u - v) r * (u - v) r)
            (fun r _ ↦ mul_self_nonneg _) (Finset.mem_univ k)
          change ∑ r, (u - v) r * (u - v) r = 0 at hdot
          have : (u - v) k * (u - v) k = 0 := le_antisymm (hle.trans hdot.le) (mul_self_nonneg _)
          exact mul_self_eq_zero.mp this
        exact sub_eq_zero.mp hzero
      have h1E_det := (Matrix.isUnit_iff_isUnit_det _).mp h1E_unit
      have hCE_mul : (1 + E_c) * C_E = 1 := Matrix.mul_nonsing_inv _ h1E_det
      have hCEt_mul : C_Eᵀ * (1 - E_c) = 1 := by
        have h1 := congrArg Matrix.transpose hCE_mul
        rw [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_one, hEc_skew, ← sub_eq_add_neg] at h1
        exact h1
      change C_Eᵀ + C_E = (2 : ℝ) • (C_Eᵀ * C_E)
      calc C_Eᵀ + C_E
          = C_Eᵀ * ((1 + E_c) * C_E) + (C_Eᵀ * (1 - E_c)) * C_E := by rw [hCE_mul, hCEt_mul, Matrix.mul_one, Matrix.one_mul]
        _ = C_Eᵀ * ((1 + E_c) + (1 - E_c)) * C_E := by simp only [Matrix.mul_assoc, ← Matrix.mul_add, ← Matrix.add_mul]
        _ = C_Eᵀ * ((2 : ℝ) • (1 : Matrix (Fin (rankC α)) (Fin (rankC α)) ℝ)) * C_E := by
            congr 2; ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
        _ = (2 : ℝ) • (C_Eᵀ * C_E) := by simp
    exact pad_constraint_to_n (hrank α).2 X_c hXc_iso C_E hCE_mem
  -- Pack active constraints of chart `i` into `Fin m` slots (`X_pad i, C_pad i`).
  have hslot_ex : ∀ i : net.ι, ∃ e : {α // α ∈ net.activeC i} ↪ Fin m, True := fun i ↦ by
    have hle : Fintype.card {α // α ∈ net.activeC i} ≤ Fintype.card (Fin m) := by
      rw [Fintype.card_coe, Fintype.card_fin]; exact net.hactiveC_card i
    exact ⟨Function.Embedding.nonempty_of_card_le hle |>.some, trivial⟩
  let slotOf : (i : net.ι) → {α // α ∈ net.activeC i} ↪ Fin m := fun i ↦ (hslot_ex i).choose
  let X_pad : net.ι → Fin m → Matrix (Fin n) (Fin n) ℝ := fun i s ↦
    if hs : ∃ a : {α // α ∈ net.activeC i}, slotOf i a = s then
      (hpad_constr i hs.choose.1 hs.choose.2).choose
    else 1
  let C_pad : net.ι → Fin m → Matrix (Fin n) (Fin n) ℝ := fun i s ↦
    if hs : ∃ a : {α // α ∈ net.activeC i}, slotOf i a = s then
      (hpad_constr i hs.choose.1 hs.choose.2).choose_spec.choose
    else 1
  have hX_pad : ∀ i s, X_pad i s ∈ isometrySpace n n := fun i s ↦ by
    dsimp only [X_pad]; split_ifs with hs
    · exact (hpad_constr i hs.choose.1 hs.choose.2).choose_spec.choose_spec.1
    · change (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * 1 = 1; simp
  have hC_pad : ∀ i s, C_pad i s ∈ resolventClosure n := fun i s ↦ by
    dsimp only [C_pad]; split_ifs with hs
    · exact (hpad_constr i hs.choose.1 hs.choose.2).choose_spec.choose_spec.2.1
    · change (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ + 1 = (2 : ℝ) • ((1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * 1)
      simp [two_smul]
  have hpad_det_eq : ∀ (i : net.ι) (α : Fin numC) (hα : α ∈ net.activeC i) (B : Matrix (Fin n) (Fin n) ℝ),
      let s := slotOf i ⟨α, hα⟩
      let C_c := (htrans_constr i α hα).choose
      let X_c : Matrix (Fin n) (Fin (rankC α)) ℝ := (P (net.center i)).T * C_c.L * C_c.H⁻¹
      let E_c : Matrix (Fin (rankC α)) (Fin (rankC α)) ℝ :=
        (1 / 2 : ℝ) • (C_c.H⁻¹ * (1 - C_c.Vᵀ * (P (net.center i)).J * C_c.L) * C_c.H⁻¹ -
          (C_c.H⁻¹ * (1 - C_c.Vᵀ * (P (net.center i)).J * C_c.L) * C_c.H⁻¹)ᵀ)
      let C_E : Matrix (Fin (rankC α)) (Fin (rankC α)) ℝ := (1 + E_c)⁻¹
      (1 - C_pad i s + (2 : ℝ) • ((X_pad i s)ᵀ * B * X_pad i s) * C_pad i s).det =
        (1 - C_E + (2 : ℝ) • ((X_cᵀ * B * X_c) * C_E)).det := by
    intro i α hα B
    have hex : ∃ a : {α // α ∈ net.activeC i}, slotOf i a = slotOf i ⟨α, hα⟩ := ⟨⟨α, hα⟩, rfl⟩
    have hch : hex.choose = ⟨α, hα⟩ := (slotOf i).injective hex.choose_spec
    dsimp only [X_pad, C_pad]
    rw [dite_eq_left hex, dite_eq_left hex]
    have haux : ∀ a' : {α // α ∈ net.activeC i}, a' = ⟨α, hα⟩ →
        (1 - (hpad_constr i a'.1 a'.2).choose_spec.choose +
          (2 : ℝ) • (((hpad_constr i a'.1 a'.2).choose)ᵀ * B * (hpad_constr i a'.1 a'.2).choose) *
            (hpad_constr i a'.1 a'.2).choose_spec.choose).det =
        (1 - (1 + (1 / 2 : ℝ) • ((htrans_constr i α hα).choose.H⁻¹ *
            (1 - (htrans_constr i α hα).choose.Vᵀ * (P (net.center i)).J * (htrans_constr i α hα).choose.L) *
            (htrans_constr i α hα).choose.H⁻¹ -
          ((htrans_constr i α hα).choose.H⁻¹ *
            (1 - (htrans_constr i α hα).choose.Vᵀ * (P (net.center i)).J * (htrans_constr i α hα).choose.L) *
            (htrans_constr i α hα).choose.H⁻¹)ᵀ))⁻¹ +
          (2 : ℝ) • ((((P (net.center i)).T * (htrans_constr i α hα).choose.L * (htrans_constr i α hα).choose.H⁻¹)ᵀ *
            B * ((P (net.center i)).T * (htrans_constr i α hα).choose.L * (htrans_constr i α hα).choose.H⁻¹)) *
            (1 + (1 / 2 : ℝ) • ((htrans_constr i α hα).choose.H⁻¹ *
              (1 - (htrans_constr i α hα).choose.Vᵀ * (P (net.center i)).J * (htrans_constr i α hα).choose.L) *
              (htrans_constr i α hα).choose.H⁻¹ -
            ((htrans_constr i α hα).choose.H⁻¹ *
              (1 - (htrans_constr i α hα).choose.Vᵀ * (P (net.center i)).J * (htrans_constr i α hα).choose.L) *
              (htrans_constr i α hα).choose.H⁻¹)ᵀ))⁻¹)).det := by
      rintro _ rfl
      simpa only [smul_mul_assoc] using (hpad_constr i α hα).choose_spec.choose_spec.2.2 B
    exact haux hex.choose hch
  -- Step 6: Prove neighbor count bound `hN_nbr` via `finset_packing_bound`.
  have hN_nbr : ∀ j : net.ι,
      (Finset.univ.filter fun i : net.ι ↦ auxDist P Ω (net.center i) (net.center j) ≤ 2 * b * net.ρ).card ≤ N_nbr := by
    intro j
    let S_j := Finset.univ.filter fun i : net.ι ↦ auxDist P Ω (net.center i) (net.center j) ≤ 2 * b * net.ρ
    let v_of : net.ι → EuclideanSpace ℝ (Fin n) := fun i ↦
      WithLp.toLp 2 ((1 / net.ρ) • (P (net.center j)).T.mulVec (net.center i - net.center j).ofLp)
    have hv_froz : ∀ i ∈ S_j, frozenDist P (net.center j) (net.center i) (net.center j) ≤ 30 * b * net.ρ := fun i hi ↦
      haux_to_froz j (net.center i) (net.hcenter_mem i) (by have := (Finset.mem_filter.mp hi).2; nlinarith)
    have hv_norm : ∀ i ∈ S_j, ‖v_of i‖ ≤ 8 * b := fun i hi ↦ by
      have hcomp := ((net.hcomp_net j).1 (net.center i) (net.center j) (hv_froz i hi) (by simp [frozenDist]; positivity)).2.2.1
      have haux : auxDist P Ω (net.center i) (net.center j) ≤ 2 * b * net.ρ := (Finset.mem_filter.mp hi).2
      have hnorm : ‖v_of i‖ = (1 / net.ρ) * frozenDist P (net.center j) (net.center i) (net.center j) := by
        dsimp only [v_of, frozenDist]; rw [l2_norm_smul, abs_of_pos (by positivity)]; rfl
      rw [hnorm, one_div_mul_eq_div, div_le_iff₀ hρ_pos]; nlinarith
    have hv_sep : ∀ i₁ ∈ S_j, ∀ i₂ ∈ S_j, i₁ ≠ i₂ → (2 / 5 : ℝ) ≤ ‖v_of i₁ - v_of i₂‖ := fun i₁ hi₁ i₂ hi₂ hne ↦ by
      have hsep := net.hsep i₁ i₂ hne
      have hcomp := ((net.hcomp_net j).1 (net.center i₁) (net.center i₂) (hv_froz i₁ hi₁) (hv_froz i₂ hi₂)).2.2.2
      have hsub : v_of i₁ - v_of i₂ =
          WithLp.toLp 2 ((1 / net.ρ) • (P (net.center j)).T.mulVec (net.center i₁ - net.center i₂).ofLp) := by
        ext k
        simp only [v_of, PiLp.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [← mul_sub]; congr 1
        change ((P (net.center j)).T.mulVec (net.center i₁ - net.center j).ofLp -
          (P (net.center j)).T.mulVec (net.center i₂ - net.center j).ofLp) k = _
        rw [← Matrix.mulVec_sub]
        have hd : (net.center i₁ - net.center j).ofLp - (net.center i₂ - net.center j).ofLp =
            (net.center i₁ - net.center i₂).ofLp := by ext r; simp
        rw [hd]
      rw [hsub, l2_norm_smul, abs_of_pos (by positivity), one_div_mul_eq_div, le_div_iff₀ hρ_pos]
      change (2 / 5 : ℝ) * net.ρ ≤ frozenDist P (net.center j) (net.center i₁) (net.center i₂)
      linarith
    have hpack := finset_packing_bound S_j v_of (8 * b) (2 / 5) (by positivity) (by norm_num) hv_norm hv_sep
    exact hpack.trans (Nat.le_succ _)
  -- Step 7: Build initial `ChartRoundState` `st_0` via `eq11_uniform_wave_slopes` + `initial_chart_map_of_slopes`.
  have hτ₀_init : τ₀ ^ 2 * (((n : ℝ) + (n : ℝ)) * (2 : ℝ) ^ (n + 2)) ≤ 1 / 2 := by
    have hle : ((n : ℝ) + (n : ℝ)) * (2 : ℝ) ^ (n + 2) ≤ K_init := by
      dsimp only [K_init]
      have hpow : (2 : ℝ) ^ (n + 3) = 2 * (2 : ℝ) ^ (n + 2) := by rw [pow_succ]; ring
      rw [hpow]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 2) := by positivity
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hcoef : (n : ℝ) + (n : ℝ) ≤ ((n : ℝ) + 1) * (40 * b' + 16 * (n : ℝ) * h + 8 * h + 10) * 2 := by
        nlinarith
      calc ((n : ℝ) + (n : ℝ)) * (2 : ℝ) ^ (n + 2)
          ≤ (((n : ℝ) + 1) * (40 * b' + 16 * (n : ℝ) * h + 8 * h + 10) * 2) * (2 : ℝ) ^ (n + 2) :=
            mul_le_mul_of_nonneg_right hcoef h2pos.le
        _ = ((n : ℝ) + 1) * (40 * b' + 16 * (n : ℝ) * h + 8 * h + 10) * (2 * (2 : ℝ) ^ (n + 2)) := by ring
    exact (mul_le_mul_of_nonneg_left (hle.trans hK_init_le_max) (sq_nonneg τ₀)).trans hτ₀_Kmax
  have hst0_i : ∀ i : net.ι,
      ∃ (U_i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
        (Q_i : Fin k_init → Set (EuclideanSpace ℝ (Fin n)))
        (G_i : Fin k_init → NullGraph n N),
        let B_i : Set (EuclideanSpace ℝ (Fin n)) :=
          {x | ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec (x - net.center i).ofLp)‖ ≤ 4 * b * net.ρ}
        (∀ x ∈ B_i, ∀ y ∈ B_i, ‖U_i x - U_i y‖ ≤ ‖x - y‖) ∧
        (∀ p, IsClosed (Q_i p) ∧ Convex ℝ (Q_i p)) ∧
        B_i ⊆ ⋃ p, Q_i p ∧
        (∀ p, ∀ x ∈ Q_i p ∩ B_i,
          U_i x = nullGraphAff (net.center i) (F (net.center i)) (P (net.center i)) (Jp i) net.ρ (G_i p) x) ∧
        (∀ x ∈ B_i,
          let q := chartPhysToQ (net.center i) (F (net.center i)) (P (net.center i)) (Jp i) net.ρ (x, U_i x)
          ‖WithLp.toLp 2 (q.2.1 - (1 / 2 : ℝ) • q.1)‖ ≤ (8 * (n : ℝ) + 6) * h ∧
          ‖WithLp.toLp 2 q.2.2‖ ≤ (8 * (n : ℝ) + 6) * h) ∧
        (∀ p,
          (∀ r c, |(G_i p).B r c| ≤ K_seq 0) ∧ (∀ r, |(G_i p).b r| ≤ K_seq 0) ∧
          (∀ r c, |(G_i p).Z r c| ≤ K_seq 0) ∧ (∀ r, |(G_i p).e r| ≤ K_seq 0)) ∧
        (∀ p v, dotProduct ((G_i p).B.mulVec v) ((G_i p).B.mulVec v) ≤ K_seq 0 ^ 2 * dotProduct v v) ∧
        (∀ p α, δ_seq 0 ≤ |(1 - C_pad i α + (2 : ℝ) • ((X_pad i α)ᵀ * (G_i p).B * X_pad i α) * C_pad i α).det|) := by
    intro i
    obtain ⟨a_vec, _, ha_det⟩ := hwave_det (X_pad i) (C_pad i) (hX_pad i) (hC_pad i)
    obtain ⟨U₀, hlip, ⟨k, Q, G, hk_le, hQ_cc, hQ_cov, hU_aff, hG_wave, hG_ent, hG_op⟩, hU_tube⟩ :=
      initial_chart_map_of_slopes hcodim b' h hb' hh a_vec.val a_vec.property
        (P (net.center i)) (Jp i) (hJp i) (hJJp i) (hJpJ i) (net.center i) (F (net.center i))
        net.ρ hρ_pos τ₀ hτ₀_pos.le (hPT (net.center i) (net.hcenter_mem i)) hτ₀_init
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      subst hk_eq
      have hmem : net.center i ∈ {x | ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec (x - net.center i).ofLp)‖ ≤ 20 * b' * net.ρ} := by
        simp; positivity
      obtain ⟨p, _⟩ := Set.mem_iUnion.mp (hQ_cov hmem)
      exact Fin.elim0 p
    let p0 : Fin k := ⟨0, hk_pos⟩
    let Q_pad : Fin k_init → Set (EuclideanSpace ℝ (Fin n)) := fun idx ↦
      if hlt : idx.val < k then Q ⟨idx.val, hlt⟩ else ∅
    let G_pad : Fin k_init → NullGraph n N := fun idx ↦
      if hlt : idx.val < k then G ⟨idx.val, hlt⟩ else G p0
    have hBeq : ({x | ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec (x - net.center i).ofLp)‖ ≤ 4 * b * net.ρ} :
        Set (EuclideanSpace ℝ (Fin n))) =
        {x | ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec (x - net.center i).ofLp)‖ ≤ 20 * b' * net.ρ} := by
      simp [h20b']
    refine ⟨U₀, Q_pad, G_pad, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hBeq]; exact hlip
    · intro idx; dsimp only [Q_pad]; split_ifs with hlt
      · exact hQ_cc ⟨idx.val, hlt⟩
      · exact ⟨isClosed_empty, convex_empty⟩
    · rw [hBeq]; intro x hx
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hQ_cov hx)
      exact Set.mem_iUnion.mpr ⟨⟨p.val, lt_of_lt_of_le p.isLt hk_le⟩, by dsimp only [Q_pad]; rw [dite_eq_left p.isLt]; exact hp⟩
    · intro idx x hx
      rw [hBeq] at hx; dsimp only [Q_pad, G_pad] at hx ⊢; split_ifs at hx ⊢ with hlt
      · exact hU_aff ⟨idx.val, hlt⟩ x hx
      · exact False.elim hx.1
    · rw [hBeq]; exact hU_tube
    · intro idx; rw [hK_seq0]; dsimp only [G_pad]; split_ifs with hlt
      · exact hG_ent ⟨idx.val, hlt⟩
      · exact hG_ent p0
    · intro idx v; rw [hK_seq0]; dsimp only [G_pad]; split_ifs with hlt
      · exact hG_op ⟨idx.val, hlt⟩ v
      · exact hG_op p0 v
    · intro idx α; rw [hδ_seq0]; dsimp only [G_pad]; split_ifs with hlt
      · obtain ⟨σ, hB, _⟩ := hG_wave ⟨idx.val, hlt⟩; rw [hB]; exact (ha_det α σ).le
      · obtain ⟨σ, hB, _⟩ := hG_wave p0; rw [hB]; exact (ha_det α σ).le
  let st_0 : ChartRoundState net Jp X_pad C_pad k_init (K_seq 0) (δ_seq 0) :=
    { U := fun i ↦ (hst0_i i).choose
      Q := fun i ↦ (hst0_i i).choose_spec.choose
      G := fun i ↦ (hst0_i i).choose_spec.choose_spec.choose
      hlip := fun i ↦ (hst0_i i).choose_spec.choose_spec.choose_spec.1
      hQ_cc := fun i ↦ (hst0_i i).choose_spec.choose_spec.choose_spec.2.1
      hQ_cov := fun i ↦ (hst0_i i).choose_spec.choose_spec.choose_spec.2.2.1
      hU_aff := fun i ↦ (hst0_i i).choose_spec.choose_spec.choose_spec.2.2.2.1
      hU_tube := fun i ↦ (hst0_i i).choose_spec.choose_spec.choose_spec.2.2.2.2.1
      hG_entry := fun i ↦ (hst0_i i).choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
      hG_op := fun i ↦ (hst0_i i).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1
      hG_det := fun i ↦ (hst0_i i).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2 }
  -- Step 8: Induct `r = 0, ..., a` calling `step8_4_single_color_round` for each color `⟨r, hr⟩ : Fin a`.
  have hind : ∀ r ≤ a,
      ∃ st_r : ChartRoundState net Jp X_pad C_pad (k_init * (2 ^ marks.s) ^ r) (K_seq r) (δ_seq r),
        ∀ j₀ : net.ι, (net.color j₀).val < r →
          ∀ i₁ i₂ : net.ι,
            auxDist P Ω (net.center i₁) (net.center j₀) ≤ 4 * net.ρ →
            auxDist P Ω (net.center i₂) (net.center j₀) ≤ 4 * net.ρ →
            ∀ x ∈ Ω, auxDist P Ω x (net.center j₀) ≤ 2 * net.ρ - 4 * (r : ℝ) * (a' : ℝ) * R₀ * h * net.ρ →
            st_r.U i₁ x = st_r.U i₂ x := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨?_, fun j₀ hj₀ ↦ False.elim (Nat.not_lt_zero _ hj₀)⟩
      simpa only [pow_zero, mul_one] using st_0
    | succ r ih =>
      obtain ⟨st_r, hcoinc_r⟩ := ih (Nat.le_of_succ_le hr)
      have hr_lt : r < a := hr
      have hk_r_pos : 0 < k_init * (2 ^ marks.s) ^ r := by positivity
      have hsmall_next : τ₀ ^ 2 * K_seq (r + 1) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (hK_le_a (r + 1) hr) (sq_nonneg τ₀)).trans hτ₀_Kmax
      obtain ⟨st_next, hcoinc_next⟩ :=
        step8_4_single_color_round hn_pos hcodim ha' R₀ h b hh hR₀_bound hb_ge1 hb_bound hR₀h_small
          marks net hPF hPT Jp hJp hJJp hJpJ X_pad C_pad hX_pad hC_pad
          hτ₀_pos.le hτ₀_half hδ_osc_pos.le hδ_osc_le hη_pos.le
          hτ_fold hh_fold hη_fold hη_tube hδ_osc_h
          (k_init * (2 ^ marks.s) ^ r) N_nbr hk_r_pos hN_nbr
          (K_seq r) (δ_seq r) (K_seq (r + 1)) (δ_seq (r + 1))
          (hseq_mono r hr_lt).1 (hseq_mono r hr_lt).2 (hseq_pos (r + 1) hr).1.le hsmall_next
          (hseq_step r hr_lt) st_r ⟨r, hr_lt⟩ r rfl hcoinc_r
      have hpow_eq : k_init * (2 ^ marks.s) ^ r * 2 ^ marks.s = k_init * (2 ^ marks.s) ^ (r + 1) := by
        rw [pow_succ]; ring
      let eP : Fin (k_init * (2 ^ marks.s) ^ (r + 1)) ≃ Fin (k_init * (2 ^ marks.s) ^ r * 2 ^ marks.s) :=
        finCongr hpow_eq.symm
      let st_next' : ChartRoundState net Jp X_pad C_pad (k_init * (2 ^ marks.s) ^ (r + 1)) (K_seq (r + 1)) (δ_seq (r + 1)) :=
        { U := st_next.U
          Q := fun i p ↦ st_next.Q i (eP p)
          G := fun i p ↦ st_next.G i (eP p)
          hlip := st_next.hlip
          hQ_cc := fun i p ↦ st_next.hQ_cc i (eP p)
          hQ_cov := fun i x hx ↦ by
            obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (st_next.hQ_cov i hx)
            exact Set.mem_iUnion.mpr ⟨eP.symm p, by simpa using hp⟩
          hU_aff := fun i p ↦ st_next.hU_aff i (eP p)
          hU_tube := st_next.hU_tube
          hG_entry := fun i p ↦ st_next.hG_entry i (eP p)
          hG_op := fun i p ↦ st_next.hG_op i (eP p)
          hG_det := fun i p ↦ st_next.hG_det i (eP p) }
      exact ⟨st_next', hcoinc_next⟩
  obtain ⟨st_a, hcoinc_a⟩ := hind a le_rfl
  -- Step 9: Package `st_a` into `ChartMapsData`!
  let B_of : net.ι → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦
    {x | ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec (x - net.center i).ofLp)‖ ≤ 4 * b * net.ρ}
  have h15_sub_B : ∀ i x, x ∈ Ω → auxDist P Ω x (net.center i) ≤ 1.5 * net.ρ → x ∈ B_of i := fun i x hxΩ haux ↦ by
    have hfr := haux_to_froz i x hxΩ (by nlinarith)
    have hcomp := ((net.hcomp_net i).1 x (net.center i) hfr (by simp [frozenDist]; positivity)).2.2.1
    change frozenDist P (net.center i) x (net.center i) ≤ 4 * b * net.ρ
    nlinarith
  let pieces_i : net.ι → Finset (Set (EuclideanSpace ℝ (Fin n))) := fun i ↦
    Finset.univ.image fun p : Fin (k_init * (2 ^ marks.s) ^ a) ↦ st_a.Q i p ∩ B_of i
  have hpiece_src : ∀ i, ∀ Q ∈ pieces_i i,
      ∃ p : Fin (k_init * (2 ^ marks.s) ^ a), Q = st_a.Q i p ∩ B_of i := fun i Q hQ ↦ by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hQ; exact ⟨p, rfl⟩
  let aff_i : net.ι → Set (EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N)) := fun i Q ↦
    if hQ : Q ∈ pieces_i i then
      nullGraphAff (net.center i) (F (net.center i)) (P (net.center i)) (Jp i) net.ρ
        (st_a.G i (hpiece_src i Q hQ).choose)
    else AffineMap.const ℝ _ 0
  have hB_closed : ∀ i, IsClosed (B_of i) := fun i ↦
    isClosed_le (((Matrix.toEuclideanLin (P (net.center i)).T).continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const)).norm) continuous_const
  have hB_convex : ∀ i, Convex ℝ (B_of i) := fun i x hx y hy u v hu hv huv ↦ by
    change ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec ((u • x + v • y) - net.center i).ofLp)‖ ≤ 4 * b * net.ρ
    have hsub : ((u • x + v • y) - net.center i).ofLp =
        u • (x - net.center i).ofLp + v • (y - net.center i).ofLp := by
      ext k; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : (net.center i).ofLp k = (u + v) * (net.center i).ofLp k := by rw [huv, one_mul]
      linarith
    rw [hsub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have h1 := l2_norm_add_le (u • (P (net.center i)).T.mulVec (x - net.center i).ofLp)
      (v • (P (net.center i)).T.mulVec (y - net.center i).ofLp)
    rw [l2_norm_smul, l2_norm_smul, abs_of_nonneg hu, abs_of_nonneg hv] at h1
    have hx' : ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec (x - net.center i).ofLp)‖ ≤ 4 * b * net.ρ := hx
    have hy' : ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec (y - net.center i).ofLp)‖ ≤ 4 * b * net.ρ := hy
    have h1' : u * ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec (x - net.center i).ofLp)‖ ≤ u * (4 * b * net.ρ) :=
      mul_le_mul_of_nonneg_left hx' hu
    have h2' : v * ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec (y - net.center i).ofLp)‖ ≤ v * (4 * b * net.ρ) :=
      mul_le_mul_of_nonneg_left hy' hv
    have huv_mul : u * (4 * b * net.ρ) + v * (4 * b * net.ρ) = 4 * b * net.ρ := by rw [← add_mul, huv, one_mul]
    linarith
  refine ⟨{
    U_chart := st_a.U
    pieces_chart := pieces_i
    aff_chart := aff_i
    hcont_chart := fun i ↦ by
      have hlip_sub : LipschitzOnWith 1 (st_a.U i) {x ∈ Ω | auxDist P Ω x (net.center i) ≤ 1.5 * net.ρ} := by
        rw [lipschitzOnWith_iff_dist_le_mul]
        intro x hx y hy
        simp only [NNReal.coe_one, one_mul, dist_eq_norm]
        exact st_a.hlip i x (h15_sub_B i x hx.1 hx.2) y (h15_sub_B i y hy.1 hy.2)
      exact hlip_sub.continuousOn
    hcover_chart := fun i x hx ↦ by
      have hxB : x ∈ B_of i := h15_sub_B i x hx.1 hx.2
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (st_a.hQ_cov i hxB)
      exact Set.mem_biUnion (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩) ⟨hp, hxB⟩
    hpiece_chart := fun i Q hQ ↦ by
      let p := (hpiece_src i Q hQ).choose
      have hQeq : Q = st_a.Q i p ∩ B_of i := (hpiece_src i Q hQ).choose_spec
      have haff_eq : aff_i i Q =
          nullGraphAff (net.center i) (F (net.center i)) (P (net.center i)) (Jp i) net.ρ (st_a.G i p) := by
        simp only [aff_i, dite_eq_left hQ]; rfl
      rw [haff_eq]
      refine ⟨hQeq ▸ (st_a.hQ_cc i p).1.inter (hB_closed i),
        hQeq ▸ (st_a.hQ_cc i p).2.inter (hB_convex i), ?_, fun x hxQ ↦ st_a.hU_aff i p x (hQeq ▸ hxQ)⟩
      -- `Isometry (nullGraphAff ...)`: follows from `nullGraph_to_isometry_eq6a` (`Aᵀ * A = 1`).
      have hA_iso := (nullGraph_to_isometry_eq6a (P (net.center i)) (Jp i) (hJp i) (hJJp i) (hJpJ i)
        (st_a.G i p) K_max τ₀ hK_max_pos.le hτ₀_pos.le (st_a.hG_op i p)
        (hPT (net.center i) (net.hcenter_mem i)) hτ₀_Kmax).1
      rw [isometry_iff_dist_eq]
      intro x y
      rw [dist_eq_norm_vsub, dist_eq_norm_vsub, ← AffineMap.linear_apply_vsub, vsub_eq_sub]
      have hlin_mat : ∀ z : EuclideanSpace ℝ (Fin n),
          ((nullGraphAff (net.center i) (F (net.center i)) (P (net.center i)) (Jp i) net.ρ (st_a.G i p)).linear z).ofLp =
          ((P (net.center i)).J * ((1 - (P (net.center i)).T * (st_a.G i p).B * (P (net.center i)).T) *
              (1 + (P (net.center i)).T * (st_a.G i p).B * (P (net.center i)).T)⁻¹) +
            Jp i * (((st_a.G i p).Z * (P (net.center i)).T) *
              (1 + (P (net.center i)).T * (st_a.G i p).B * (P (net.center i)).T)⁻¹)).mulVec z.ofLp := fun z ↦ rfl
      have hsq : ‖(nullGraphAff (net.center i) (F (net.center i)) (P (net.center i)) (Jp i) net.ρ (st_a.G i p)).linear (x - y)‖ ^ 2 =
          ‖x - y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have hdot : ∀ {d : ℕ} (w : EuclideanSpace ℝ (Fin d)), ∑ k : Fin d, ‖w.ofLp k‖ ^ 2 = dotProduct w.ofLp w.ofLp :=
          fun w ↦ by simp [dotProduct, Real.norm_eq_abs, sq]
        rw [hdot, hdot, hlin_mat, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          hA_iso, Matrix.one_mulVec, dotProduct_comm]
      nlinarith [norm_nonneg ((nullGraphAff (net.center i) (F (net.center i)) (P (net.center i)) (Jp i) net.ρ (st_a.G i p)).linear (x - y)),
        norm_nonneg (x - y)]
    hcoincide := fun i j x hxΩ hxi hxj ↦ by
      have htri : auxDist P Ω (net.center i) (net.center j) ≤ 4 * net.ρ := by
        have ht := auxDist_triangle P Ω (net.hcenter_mem i) hxΩ (net.hcenter_mem j)
        rw [auxDist_symm P Ω (net.center i) x] at ht; linarith
      have hj_self : auxDist P Ω (net.center j) (net.center j) ≤ 4 * net.ρ := by
        rw [auxDist_self P Ω (net.center j) (net.hcenter_mem j)]; positivity
      have hx_le : auxDist P Ω x (net.center j) ≤ 2 * net.ρ - 4 * (a : ℝ) * (a' : ℝ) * R₀ * h * net.ρ := by
        nlinarith [heq14, hρ_pos]
      exact hcoinc_a j (net.color j).isLt i j htri hj_self x hxΩ hx_le
    happrox_chart := fun i x hxK hxi ↦ by
      have hxΩ : x ∈ Ω := hKΩ hxK
      have hfr_x : frozenDist P (net.center i) x (net.center i) ≤ 30 * b * net.ρ :=
        haux_to_froz i x hxΩ (by nlinarith)
      have hxB : x ∈ B_of i := h15_sub_B i x hxΩ hxi
      have hcB : net.center i ∈ B_of i := by change ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec (net.center i - net.center i).ofLp)‖ ≤ _; simp; positivity
      -- Term 1: `‖U i x - U i (center i)‖ ≤ dist x (center i) < ε / 4`.
      have h1 : dist (st_a.U i x) (st_a.U i (net.center i)) < ε / 4 := by
        rw [dist_eq_norm]
        exact (st_a.hlip i x hxB (net.center i) hcB).trans_lt (by simpa [dist_eq_norm] using net.hdist_eps i x hfr_x)
      -- Term 2: `‖U i (center i) - F (center i)‖ ≤ 3 * (8 n + 6) * h * ρ ≤ 30 * b * ρ < ε / 4`.
      have h2 : dist (st_a.U i (net.center i)) (F (net.center i)) < ε / 4 := by
        let q := chartPhysToQ (net.center i) (F (net.center i)) (P (net.center i)) (Jp i) net.ρ
          (net.center i, st_a.U i (net.center i))
        have hinv := chartQToPhys_right_inv hcodim (net.center i) (F (net.center i)) (P (net.center i))
          (Jp i) (hJp i) (hJJp i) (hJpJ i) net.ρ hρ_pos.ne' (net.center i, st_a.U i (net.center i))
        have htube := st_a.hU_tube i (net.center i) hcB
        have hTi_unit : IsUnit (P (net.center i)).T := by
          rw [← Matrix.mulVec_injective_iff_isUnit]
          intro u v huv; by_contra hne
          have hpos := (P (net.center i)).hT_pos (u - v) (sub_ne_zero.mpr hne)
          rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
        have hTi_mul_inv : (P (net.center i)).T * (P (net.center i)).T⁻¹ = 1 :=
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hTi_unit)
        have hq1_eq : q.1 = -((P (net.center i)).T * (P (net.center i)).T).mulVec q.2.1 := by
          have hx0 : chartQToX (net.center i) (P (net.center i)) net.ρ q = net.center i := congrArg Prod.fst hinv
          dsimp only [chartQToX] at hx0
          have h0 : (P (net.center i)).T⁻¹.mulVec (q.1 + ((P (net.center i)).T * (P (net.center i)).T).mulVec q.2.1) = 0 := by
            have h1' : net.ρ • WithLp.toLp 2 ((P (net.center i)).T⁻¹.mulVec (q.1 + ((P (net.center i)).T * (P (net.center i)).T).mulVec q.2.1)) = 0 := by
              simpa using hx0
            have h2' : WithLp.toLp 2 ((P (net.center i)).T⁻¹.mulVec (q.1 + ((P (net.center i)).T * (P (net.center i)).T).mulVec q.2.1)) = 0 :=
              (smul_eq_zero.mp h1').resolve_left hρ_pos.ne'
            ext k; exact congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp k) h2'
          have hsum0 : q.1 + ((P (net.center i)).T * (P (net.center i)).T).mulVec q.2.1 = 0 := by
            have := congrArg (P (net.center i)).T.mulVec h0
            rwa [Matrix.mulVec_mulVec, hTi_mul_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
          exact eq_neg_of_add_eq_zero_left hsum0
        have hT_le : ∀ w : Fin n → ℝ, ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec w)‖ ≤ τ₀ * ‖WithLp.toLp 2 w‖ := fun w ↦ by
          have hsq : ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec w)‖ ^ 2 ≤ (τ₀ * ‖WithLp.toLp 2 w‖) ^ 2 := by
            rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            simpa [dotProduct, Real.norm_eq_abs, sq] using hPT (net.center i) (net.hcenter_mem i) w
          nlinarith [norm_nonneg (WithLp.toLp 2 ((P (net.center i)).T.mulVec w)), mul_nonneg hτ₀_pos.le (norm_nonneg (WithLp.toLp 2 w))]
        have hq21_le : ‖WithLp.toLp 2 q.2.1‖ ≤ 2 * (8 * (n : ℝ) + 6) * h := by
          have hsplit : q.2.1 - (1 / 2 : ℝ) • q.1 =
              q.2.1 + (1 / 2 : ℝ) • ((P (net.center i)).T * (P (net.center i)).T).mulVec q.2.1 := by
            rw [hq1_eq, smul_neg, sub_neg_eq_add]
          have hT2_le : ‖WithLp.toLp 2 ((1 / 2 : ℝ) • ((P (net.center i)).T * (P (net.center i)).T).mulVec q.2.1)‖ ≤
              (1 / 8 : ℝ) * ‖WithLp.toLp 2 q.2.1‖ := by
            rw [l2_norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← Matrix.mulVec_mulVec]
            have h1' := hT_le ((P (net.center i)).T.mulVec q.2.1)
            have h2' := hT_le q.2.1
            nlinarith [norm_nonneg (WithLp.toLp 2 q.2.1), norm_nonneg (WithLp.toLp 2 ((P (net.center i)).T.mulVec q.2.1))]
          have hsub_le := l2_norm_sub_le (q.2.1 - (1 / 2 : ℝ) • q.1)
            ((1 / 2 : ℝ) • ((P (net.center i)).T * (P (net.center i)).T).mulVec q.2.1)
          have heq : q.2.1 - (1 / 2 : ℝ) • q.1 - (1 / 2 : ℝ) • ((P (net.center i)).T * (P (net.center i)).T).mulVec q.2.1 = q.2.1 := by
            rw [hsplit]; abel
          rw [heq] at hsub_le
          have ht1 : ‖WithLp.toLp 2 (q.2.1 - (1 / 2 : ℝ) • q.1)‖ ≤ (8 * (n : ℝ) + 6) * h := htube.1
          have hpos8 : 0 ≤ (8 * (n : ℝ) + 6) * h := by positivity
          linarith
        have hy_eq : st_a.U i (net.center i) - F (net.center i) =
            net.ρ • WithLp.toLp 2 ((P (net.center i)).J.mulVec ((-2 : ℝ) • (P (net.center i)).T.mulVec q.2.1) +
              (Jp i).mulVec q.2.2) := by
          have hy0 : chartQToY (F (net.center i)) (P (net.center i)) (Jp i) net.ρ q = st_a.U i (net.center i) :=
            congrArg Prod.snd hinv
          rw [← hy0]; dsimp only [chartQToY]; rw [add_sub_cancel_left]
          congr 2; ext k
          have hqsub : q.1 - ((P (net.center i)).T * (P (net.center i)).T).mulVec q.2.1 =
              (-2 : ℝ) • ((P (net.center i)).T * (P (net.center i)).T).mulVec q.2.1 := by
            rw [hq1_eq]; ext r; simp; ring
          rw [hqsub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc,
            ← Matrix.mul_assoc (P (net.center i)).T⁻¹,
            Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hTi_unit),
            Matrix.one_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul]
        rw [dist_eq_norm, hy_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
        have hadd := l2_norm_add_le ((P (net.center i)).J.mulVec ((-2 : ℝ) • (P (net.center i)).T.mulVec q.2.1))
          ((Jp i).mulVec q.2.2)
        have hJ_iso := (isometric_matrix_norm_le (P (net.center i)).J (P (net.center i)).hJ).1
          ((-2 : ℝ) • (P (net.center i)).T.mulVec q.2.1)
        have hJp_iso := (isometric_matrix_norm_le (Jp i) (hJp i)).1 q.2.2
        rw [l2_norm_smul, show |(-2 : ℝ)| = 2 by norm_num] at hJ_iso
        have hTq := hT_le q.2.1
        have h3 : 3 * (8 * (n : ℝ) + 6) * h ≤ 30 * b := by
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith [hR₀_bound, hR₀h_small, hb_ge1]
        have htot : net.ρ * ‖WithLp.toLp 2 ((P (net.center i)).J.mulVec ((-2 : ℝ) • (P (net.center i)).T.mulVec q.2.1) +
            (Jp i).mulVec q.2.2)‖ ≤ 30 * b * net.ρ := by
          have hnorm_le : ‖WithLp.toLp 2 ((P (net.center i)).J.mulVec ((-2 : ℝ) • (P (net.center i)).T.mulVec q.2.1) +
              (Jp i).mulVec q.2.2)‖ ≤ 3 * (8 * (n : ℝ) + 6) * h := by
            have ht2 : ‖WithLp.toLp 2 q.2.2‖ ≤ (8 * (n : ℝ) + 6) * h := htube.2
            have h2Tq : 2 * ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec q.2.1)‖ ≤ 2 * (8 * (n : ℝ) + 6) * h := by
              nlinarith [norm_nonneg (WithLp.toLp 2 q.2.1)]
            linarith
          nlinarith
        exact htot.trans_lt net.hρ_eps
      -- Term 3: `dist (F (center i)) (F x) < ε / 4`.
      have h3 : dist (F (net.center i)) (F x) < ε / 4 := by
        rw [dist_comm]; exact net.hF_osc i x hfr_x
      have htri1 := dist_triangle (st_a.U i x) (st_a.U i (net.center i)) (F x)
      have htri2 := dist_triangle (st_a.U i (net.center i)) (F (net.center i)) (F x)
      linarith
    heq6_chart := fun i Q hQ x ⟨_, hxK⟩ hxi ↦ by
      let p := (hpiece_src i Q hQ).choose
      have haff_eq : aff_i i Q =
          nullGraphAff (net.center i) (F (net.center i)) (P (net.center i)) (Jp i) net.ρ (st_a.G i p) := by
        simp only [aff_i, dite_eq_left hQ]; rfl
      let G_p := st_a.G i p
      let M_p := (P (net.center i)).T * G_p.B * (P (net.center i)).T
      let A_p : Matrix (Fin N) (Fin n) ℝ :=
        (P (net.center i)).J * ((1 - M_p) * (1 + M_p)⁻¹) +
          Jp i * ((G_p.Z * (P (net.center i)).T) * (1 + M_p)⁻¹)
      have hA_eq : (fun r c ↦ ((aff_i i Q).linear (EuclideanSpace.single c 1)).ofLp r) = A_p := by
        ext r c; rw [haff_eq]
        change (A_p.mulVec (EuclideanSpace.single c (1 : ℝ)).ofLp) r = A_p r c
        simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]
      rw [hA_eq]
      have h6a_c := nullGraph_to_isometry_eq6a (P (net.center i)) (Jp i) (hJp i) (hJJp i) (hJpJ i)
        G_p K_max τ₀ hK_max_pos.le hτ₀_pos.le (st_a.hG_op i p)
        (hPT (net.center i) (net.hcenter_mem i)) hτ₀_Kmax
      have hfr_x : frozenDist P (net.center i) x (net.center i) ≤ 30 * b * net.ρ :=
        haux_to_froz i x (hKΩ hxK) (by nlinarith)
      obtain ⟨M_T, hMT, hTx_inv, hJ_osc⟩ := net.hJ_osc i x hfr_x
      refine ⟨?_, ?_⟩
      · -- Eq. (6a) at `x`: `nullGraph_to_isometry_eq6a` at `center i` + `eq6a_transfer_osc` to `x`.
        have h6a_x := eq6a_transfer_osc (P (net.center i)) (P x) A_p h6a_c.1
          C_6a_raw δ_osc M_T (by dsimp only [C_6a_raw]; positivity) hδ_osc_pos.le (by linarith) hMT
          h6a_c.2 (net.hT_osc i x hfr_x).2 hTx_inv hJ_osc
        intro v
        exact (h6a_x v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
      · -- Eq. (6b) at `x` for active constraint `α`: `transport_constraint_to_center` + `nullGraph_to_isometry_eq6b` + `eq6b_transfer_osc`.
        intro α hxdom
        have hα_act : α ∈ net.activeC i := net.hactiveC_mem i α x hxK (by linarith) hxdom
        let C_y := constr α (net.sampleC i α)
        let C_c := (htrans_constr i α hα_act).choose
        have hCc_L : C_c.L = C_y.L := (htrans_constr i α hα_act).choose_spec.1
        have hCc_V : C_c.V = C_y.V := (htrans_constr i α hα_act).choose_spec.2.1
        have hCc_γ : C_c.γ = 2 * C_y.γ + 2 * δ_osc := (htrans_constr i α hα_act).choose_spec.2.2.1
        have hHyHcinv := (htrans_constr i α hα_act).choose_spec.2.2.2.1
        have hHcinvHy := (htrans_constr i α hα_act).choose_spec.2.2.2.2
        have hCy_γ : C_y.γ ≤ γ₀ := hγ α (net.sampleC i α) (net.hsampleC_mem i α hα_act).1
        have hCc_γ_le : C_c.γ ≤ γ_bnd := by
          have h1 : δ_osc ≤ γ_bnd / 4 := (min_le_right _ _).trans (min_le_left _ _)
          dsimp only [γ₀] at hCy_γ; linarith
        have hdet_Cc : δ_min / 2 <
            |(1 - (1 + (1 / 2 : ℝ) • (C_c.H⁻¹ * (1 - C_c.Vᵀ * (P (net.center i)).J * C_c.L) * C_c.H⁻¹ -
              (C_c.H⁻¹ * (1 - C_c.Vᵀ * (P (net.center i)).J * C_c.L) * C_c.H⁻¹)ᵀ))⁻¹ +
              (2 : ℝ) • ((((P (net.center i)).T * C_c.L * C_c.H⁻¹)ᵀ * G_p.B *
                ((P (net.center i)).T * C_c.L * C_c.H⁻¹)) *
                (1 + (1 / 2 : ℝ) • (C_c.H⁻¹ * (1 - C_c.Vᵀ * (P (net.center i)).J * C_c.L) * C_c.H⁻¹ -
                  (C_c.H⁻¹ * (1 - C_c.Vᵀ * (P (net.center i)).J * C_c.L) * C_c.H⁻¹)ᵀ))⁻¹)).det| := by
          rw [← hpad_det_eq i α hα_act G_p.B]
          have hge := st_a.hG_det i p (slotOf i ⟨α, hα_act⟩)
          have hδ_pos' : 0 < δ_seq a := hδ_min_pos
          dsimp only [δ_min]; linarith
        have hCinv_le : (rankC α : ℝ) * (Nat.factorial (rankC α) : ℝ) * (2 + 2 * K_max + 1) ^ rankC α / (δ_min / 2) ≤
            2 * Cinv_max := by
          have hj_le : rankC α ≤ n := (hrank α).2
          have h1 : (rankC α : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj_le
          have h2 : (Nat.factorial (rankC α) : ℝ) ≤ (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_le hj_le
          have h3 : (2 + 2 * K_max + 1) ^ rankC α ≤ (2 + 2 * K_max + 1) ^ n :=
            pow_le_pow_right₀ (by linarith) hj_le
          have hnum : (rankC α : ℝ) * (Nat.factorial (rankC α) : ℝ) * (2 + 2 * K_max + 1) ^ rankC α ≤
              (n : ℝ) * (Nat.factorial n : ℝ) * (2 + 2 * K_max + 1) ^ n := by
            refine mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity)
          dsimp only [Cinv_max]
          rw [div_div_eq_mul_div, show (2 : ℝ) * ((n : ℝ) * (Nat.factorial n : ℝ) * (2 + 2 * K_max + 1) ^ n / δ_min) =
            (n : ℝ) * (Nat.factorial n : ℝ) * (2 + 2 * K_max + 1) ^ n * 2 / δ_min by ring]
          exact div_le_div_of_nonneg_right (by linarith) hδ_min_pos.le
        have hsmall_err :
            ((1 / 2 : ℝ) * γ_bnd ^ 2 + 4 * K_max ^ 2 * τ₀ ^ 2 + γ_bnd * (4 * τ₀ * K_max + 4 * Real.sqrt K_max)) *
              ((rankC α : ℝ) * (Nat.factorial (rankC α) : ℝ) * (2 + 2 * K_max + 1) ^ rankC α / (δ_min / 2)) ≤ 1 / 2 := by
          have hγ_le1 : γ_bnd ≤ 1 / 8 := min_le_left _ _
          have hγ_le2 : γ_bnd * (16 * (4 * K_max + 4 * Real.sqrt K_max + 1) * (Cinv_max + 1)) ≤ 1 :=
            (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
          have hterm1 : (1 / 2 : ℝ) * γ_bnd ^ 2 * (2 * Cinv_max) ≤ 1 / 8 := by nlinarith [Real.sqrt_nonneg K_max]
          have hterm2 : 4 * K_max ^ 2 * τ₀ ^ 2 * (2 * Cinv_max) ≤ 1 / 4 := by linarith [hτ₀_err]
          have hterm3 : γ_bnd * (4 * τ₀ * K_max + 4 * Real.sqrt K_max) * (2 * Cinv_max) ≤ 1 / 8 := by
            have hle : 4 * τ₀ * K_max + 4 * Real.sqrt K_max ≤ 4 * K_max + 4 * Real.sqrt K_max + 1 := by nlinarith
            have h1 := mul_le_mul_of_nonneg_left hle hγ_bnd_pos.le
            have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * Cinv_max)
            nlinarith [Real.sqrt_nonneg K_max]
          have hbase : 0 ≤ (1 / 2 : ℝ) * γ_bnd ^ 2 + 4 * K_max ^ 2 * τ₀ ^ 2 +
              γ_bnd * (4 * τ₀ * K_max + 4 * Real.sqrt K_max) := by positivity
          exact (mul_le_mul_of_nonneg_left hCinv_le hbase).trans (by linarith)
        have h6b_c := nullGraph_to_isometry_eq6b (P (net.center i)) (Jp i) (hJp i) (hJJp i) (hJpJ i)
          G_p C_c K_max τ₀ γ_bnd (δ_min / 2) hK_max_pos.le hτ₀_pos.le hγ_bnd_pos.le (half_pos hδ_min_pos)
          (st_a.hG_op i p) (hPT (net.center i) (net.hcenter_mem i)) hCc_γ_le hτ₀_Kmax hdet_Cc hsmall_err
        -- Convert `C_c` bound to `C_y` bound (`C_c.L = C_y.L, C_c.V = C_y.V`, `‖H_y H_c⁻¹‖ ≤ 2`, `‖H_c⁻¹ H_y‖ ≤ 2`).
        have hDy_unit : IsUnit (1 - C_y.Vᵀ * A_p * C_y.L) := by rw [← hCc_V, ← hCc_L]; exact h6b_c.1
        have hDy_bound : ∀ v : Fin (rankC α) → ℝ,
            dotProduct ((C_y.H * (1 - C_y.Vᵀ * A_p * C_y.L)⁻¹ * C_y.H).mulVec v)
              ((C_y.H * (1 - C_y.Vᵀ * A_p * C_y.L)⁻¹ * C_y.H).mulVec v) ≤
              (16 * Cinv_max) ^ 2 * dotProduct v v := by
          intro v
          have hCc_unit : IsUnit C_c.H := by
            rw [← Matrix.mulVec_injective_iff_isUnit]
            intro u w huw; by_contra hne
            have hpos := C_c.hH_pos (u - w) (sub_ne_zero.mpr hne)
            rw [Matrix.mulVec_sub, huw, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
          have hCc_det := (Matrix.isUnit_iff_isUnit_det _).mp hCc_unit
          have hsplit : (C_y.H * (1 - C_y.Vᵀ * A_p * C_y.L)⁻¹ * C_y.H).mulVec v =
              (C_y.H * C_c.H⁻¹).mulVec ((C_c.H * (1 - C_c.Vᵀ * A_p * C_c.L)⁻¹ * C_c.H).mulVec ((C_c.H⁻¹ * C_y.H).mulVec v)) := by
            rw [hCc_V, hCc_L, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
            congr 1
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc C_c.H⁻¹ C_c.H, Matrix.nonsing_inv_mul _ hCc_det, Matrix.one_mul]
            rw [← Matrix.mul_assoc C_c.H C_c.H⁻¹, Matrix.mul_nonsing_inv _ hCc_det, Matrix.one_mul]
          have hnorm_sq : ∀ {d : ℕ} (w : Fin d → ℝ), dotProduct w w = ‖WithLp.toLp 2 w‖ ^ 2 := fun w ↦ by
            rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
          rw [hsplit, hnorm_sq, hnorm_sq]
          have h1 := hHyHcinv ((C_c.H * (1 - C_c.Vᵀ * A_p * C_c.L)⁻¹ * C_c.H).mulVec ((C_c.H⁻¹ * C_y.H).mulVec v))
          have h2 : ‖WithLp.toLp 2 ((C_c.H * (1 - C_c.Vᵀ * A_p * C_c.L)⁻¹ * C_c.H).mulVec ((C_c.H⁻¹ * C_y.H).mulVec v))‖ ≤
              (2 * (2 * Cinv_max)) * ‖WithLp.toLp 2 ((C_c.H⁻¹ * C_y.H).mulVec v)‖ := by
            have hsq := h6b_c.2 ((C_c.H⁻¹ * C_y.H).mulVec v)
            rw [hnorm_sq, hnorm_sq] at hsq
            have hle' : (2 * ((rankC α : ℝ) * (Nat.factorial (rankC α) : ℝ) * (2 + 2 * K_max + 1) ^ rankC α / (δ_min / 2))) ^ 2 ≤
                (2 * (2 * Cinv_max)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
            have hsq2 : ‖WithLp.toLp 2 ((C_c.H * (1 - C_c.Vᵀ * A_p * C_c.L)⁻¹ * C_c.H).mulVec ((C_c.H⁻¹ * C_y.H).mulVec v))‖ ^ 2 ≤
                ((2 * (2 * Cinv_max)) * ‖WithLp.toLp 2 ((C_c.H⁻¹ * C_y.H).mulVec v)‖) ^ 2 := by
              rw [mul_pow]; exact hsq.trans (mul_le_mul_of_nonneg_right hle' (sq_nonneg _))
            have hnn_rhs : 0 ≤ (2 * (2 * Cinv_max)) * ‖WithLp.toLp 2 ((C_c.H⁻¹ * C_y.H).mulVec v)‖ :=
              mul_nonneg (by positivity) (norm_nonneg _)
            nlinarith [norm_nonneg (WithLp.toLp 2 ((C_c.H * (1 - C_c.Vᵀ * A_p * C_c.L)⁻¹ * C_c.H).mulVec ((C_c.H⁻¹ * C_y.H).mulVec v)))]
          have h3 := hHcinvHy v
          have hcomb : ‖WithLp.toLp 2 ((C_y.H * C_c.H⁻¹).mulVec ((C_c.H * (1 - C_c.Vᵀ * A_p * C_c.L)⁻¹ * C_c.H).mulVec ((C_c.H⁻¹ * C_y.H).mulVec v)))‖ ≤
              (16 * Cinv_max) * ‖WithLp.toLp 2 v‖ := by
            dsimp only [C_y, C_c] at h1 h2 h3 ⊢
            nlinarith [norm_nonneg (WithLp.toLp 2 v), hCinv_max_pos]
          have hsq3 := pow_le_pow_left₀ (norm_nonneg _) hcomb 2
          rwa [mul_pow] at hsq3
        obtain ⟨M_H, hMH, hHy_inv, hH_osc, hV_osc, hL_osc⟩ := net.hconstr_osc i α hα_act x hxK (by linarith [hρ_pos]) hxdom
        have h6b_x := eq6b_transfer_osc C_y (constr α x) A_p h6a_c.1 (16 * Cinv_max) M_H δ_osc
          (by positivity) hMH hδ_osc_pos.le (by linarith) hδ_osc_6b
          hDy_unit hDy_bound hHy_inv hH_osc hV_osc hL_osc
        refine ⟨h6b_x.1, fun v ↦ (h6b_x.2 v).trans ?_⟩
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
        have hle : 4 * (16 * Cinv_max) ≤ C_mid := by
          have : 64 * Cinv_max ≤ C_mid := le_max_right _ _
          linarith
        exact pow_le_pow_left₀ (by positivity) hle 2
  }, ⟨fun i ↦ Finset.card_image_le.trans (by simp), fun i x hxΩ y hyΩ hx hy hxy ↦ ?_⟩⟩
  -- exact chords are short
  have hT_le : ∀ w : Fin n → ℝ, ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec w)‖ ≤
      τ₀ * ‖WithLp.toLp 2 w‖ := fun w ↦ by
    have hsq : ‖WithLp.toLp 2 ((P (net.center i)).T.mulVec w)‖ ^ 2 ≤ (τ₀ * ‖WithLp.toLp 2 w‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simpa [dotProduct, Real.norm_eq_abs, sq] using hPT (net.center i) (net.hcenter_mem i) w
    nlinarith [norm_nonneg (WithLp.toLp 2 ((P (net.center i)).T.mulVec w)),
      mul_nonneg hτ₀_pos.le (norm_nonneg (WithLp.toLp 2 w))]
  have h1 := exact_chord_frozen hcodim P (net.center i) (F (net.center i)) (Jp i) (hJp i) (hJJp i)
    (hJpJ i) net.ρ τ₀ ((8 * (n : ℝ) + 6) * h) hρ_pos hτ₀_pos.le hτ₀_half hT_le x y _ _ hxy
    (st_a.hU_tube i x (h15_sub_B i x hxΩ hx)) (st_a.hU_tube i y (h15_sub_B i y hyΩ hy))
  have h2 := ((net.hcomp_net i).1 x y (haux_to_froz i x hxΩ (by nlinarith))
    (haux_to_froz i y hyΩ (by nlinarith))).2.2.2
  have h3 : (60 * (n : ℝ) + 45) * h ≤ 1 / 16 := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [hR₀_bound, hR₀h_small, hh]
  have h4 := mul_le_mul_of_nonneg_right h3 hρ_pos.le
  nlinarith

/-- **Step 8.5 (§3, p. 10, "Совпадение карт")**: Glue coinciding overlap maps `U_chart i`
on the `1.5 ρ` balls (which cover `K`) into a global `ContinuousOn U K` piecewise-isometric
PL map and transfer Eq. (7) + Eq. (10) + Eq. (11) bounds to Eq. (6).
Proved in full with ZERO `sorry`s! -/
theorem step8_5_glue_and_transfer_eq6 (n N m a sP : ℕ) (b h C_mid : ℝ) (hb1 : 1 ≤ b)
    (hC_mid : 0 < C_mid) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K Ω : Set (EuclideanSpace ℝ (Fin n))),
        IsCompact K → IsOpen Ω → K ⊆ Ω →
        ∀ (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)), ContDiffOn ℝ 2 F Ω →
        ∀ (P : EuclideanSpace ℝ (Fin n) → PolarData n N),
          (∀ x ∈ Ω, ∀ v : Fin n → ℝ,
            (fderiv ℝ F x (WithLp.toLp 2 v)).ofLp = ((P x).J * (P x).S).mulVec v) →
        ∀ (numC : ℕ) (rankC : Fin numC → ℕ)
          (domC : Fin numC → Set (EuclideanSpace ℝ (Fin n)))
          (constr : (α : Fin numC) → (x : EuclideanSpace ℝ (Fin n)) → ConstraintData (P x) (rankC α)),
          (∀ α, IsClosed (domC α)) →
          (∀ α, ContinuousOn (fun x ↦ (constr α x).L) (domC α) ∧
            ContinuousOn (fun x ↦ (constr α x).V) (domC α)) →
          (∀ α, 1 ≤ rankC α ∧ rankC α ≤ n) →
          (∀ x ∈ Ω, Set.ncard {α : Fin numC | x ∈ domC α} ≤ m) →
        ∀ (ε : ℝ), 0 < ε → ∀ (δ_osc : ℝ),
        ∀ (net : ChartNetData n N m a b h K Ω F P numC rankC domC constr ε δ_osc),
        ∀ (_maps : ChartMapsData n N m a b h C_mid K Ω F P numC rankC domC constr ε δ_osc net),
          ChartMapsExport net _maps sP →
          ∃ (U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)),
            ∃ (pieces : Finset (Set (EuclideanSpace ℝ (Fin n)))),
            ∃ (aff : Set (EuclideanSpace ℝ (Fin n)) →
              (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N))),
            (∀ x ∈ K, ∃ B : Finset (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N)),
              B.card ≤ sP ∧ (∀ f ∈ B, Isometry f) ∧ ∀ y ∈ K, segment ℝ x y ⊆ K →
                (∀ z ∈ segment ℝ x y, dist (U x) (U z) = dist x z) →
                ∀ᶠ z in 𝓝 y, ∃ f ∈ B, U z = f z) ∧
            ContinuousOn U K ∧
            K ⊆ ⋃ Q ∈ pieces, Q ∧
            (∀ Q ∈ pieces, IsClosed Q ∧ Convex ℝ Q ∧
              Isometry (aff Q) ∧ ∀ x ∈ Q, U x = aff Q x) ∧
            (∀ x ∈ K, dist (U x) (F x) < ε) ∧
            (∀ Q ∈ pieces, ∀ x ∈ Q ∩ K,
              let A : Matrix (Fin N) (Fin n) ℝ :=
                fun r c ↦ ((aff Q).linear (EuclideanSpace.single c 1)).ofLp r
              (∀ v : Fin n → ℝ,
                Real.sqrt (dotProduct (((A - (P x).J) * (P x).T⁻¹).mulVec v)
                  (((A - (P x).J) * (P x).T⁻¹).mulVec v)) +
                Real.sqrt (dotProduct (((P x).T⁻¹ * (1 - (P x).Jᵀ * A) * (P x).T⁻¹).mulVec v)
                  (((P x).T⁻¹ * (1 - (P x).Jᵀ * A) * (P x).T⁻¹).mulVec v)) ≤
                  C * Real.sqrt (dotProduct v v)) ∧
              ∀ α : Fin numC, x ∈ domC α →
                let D := 1 - (constr α x).Vᵀ * A * (constr α x).L
                IsUnit D ∧
                ∀ v : Fin (rankC α) → ℝ,
                  dotProduct (((constr α x).H * D⁻¹ * (constr α x).H).mulVec v)
                    (((constr α x).H * D⁻¹ * (constr α x).H).mulVec v) ≤
                    C ^ 2 * dotProduct v v) := by
  classical
  refine ⟨C_mid, hC_mid, fun K Ω hK hΩ hKΩ F _hF P _hPF numC rankC domC constr
      _hdom _hcc _hrank _hm ε _hε _δ_osc net maps hexp ↦ ?_⟩
  -- Glued global map `U`: agrees with `maps.U_chart i` on every `1.5 * net.ρ`-ball inside `Ω`.
  let U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N) := fun x ↦
    if hx : x ∈ Ω ∧ ∃ i : net.ι, auxDist P Ω x (net.center i) ≤ 1.5 * net.ρ then
      maps.U_chart hx.2.choose x
    else F x
  have hU_eq : ∀ i : net.ι, ∀ x ∈ Ω,
      auxDist P Ω x (net.center i) ≤ 1.5 * net.ρ → U x = maps.U_chart i x := by
    intro i x hxΩ hxi
    have hex : x ∈ Ω ∧ ∃ j : net.ι, auxDist P Ω x (net.center j) ≤ 1.5 * net.ρ := ⟨hxΩ, i, hxi⟩
    simp only [U, dite_eq_left hex]
    exact maps.hcoincide hex.2.choose i x hxΩ hex.2.choose_spec hxi
  -- For each `p ∈ K`, pick a chart `i_p` covering `p` within `net.ρ` and a closed Euclidean ball
  -- `Metric.closedBall p r_p ⊆ Ω` sitting inside `{x ∈ Ω | auxDist P Ω x (net.center i_p) ≤ 1.5 * net.ρ}`.
  have hlocal : ∀ p ∈ K, ∃ (i : net.ι) (r : ℝ), 0 < r ∧
      ∀ x ∈ Metric.closedBall p r, x ∈ Ω ∧ auxDist P Ω x (net.center i) ≤ 1.5 * net.ρ := by
    intro p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (net.hcover hp)
    obtain ⟨r₁, hr₁, hball₁⟩ := net.hball_open p hp i hi
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hΩ p (hKΩ hp)
    refine ⟨i, min r₁ (r₂ / 2), lt_min hr₁ (half_pos hr₂), fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall] at hx
    exact ⟨hball₂ (Metric.mem_ball.mpr (lt_of_le_of_lt (hx.trans (min_le_right _ _)) (half_lt_self hr₂))),
      hball₁ x (Metric.mem_closedBall.mpr (hx.trans (min_le_left _ _)))⟩
  -- Finite open subcover of compact `K` by `Metric.ball p r_p`.
  let rOf : EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦
    if hp : p ∈ K then (hlocal p hp).choose_spec.choose else 1
  have hrOf_pos : ∀ p, 0 < rOf p := fun p ↦ by
    dsimp only [rOf]; split_ifs with hp
    · exact (hlocal p hp).choose_spec.choose_spec.1
    · exact zero_lt_one
  obtain ⟨F_p_set, hF_p_sub_set, hF_p_fin, hF_p_cov_set⟩ := hK.elim_finite_subcover_image
    (c := fun p ↦ Metric.ball p (rOf p))
    (fun _ _ ↦ Metric.isOpen_ball)
    (fun p hp ↦ Set.mem_biUnion hp (Metric.mem_ball_self (hrOf_pos p)))
  let F_p : Finset (EuclideanSpace ℝ (Fin n)) := hF_p_fin.toFinset
  have hF_p_sub : ∀ p ∈ F_p, p ∈ K := fun p hp ↦ hF_p_sub_set (hF_p_fin.mem_toFinset.mp hp)
  have hF_p_cov : K ⊆ ⋃ p ∈ F_p, Metric.ball p (rOf p) := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp (hF_p_cov_set hx)
    exact Set.mem_biUnion (hF_p_fin.mem_toFinset.mpr hp) hxp
  -- For each `p ∈ F_p`, record its chart `i_p` and ball containment.
  have hFp_spec : ∀ p ∈ F_p, ∃ i : net.ι,
      ∀ x ∈ Metric.closedBall p (rOf p), x ∈ Ω ∧ auxDist P Ω x (net.center i) ≤ 1.5 * net.ρ := by
    intro p hp
    have hpK : p ∈ K := hF_p_sub p hp
    refine ⟨(hlocal p hpK).choose, ?_⟩
    simpa only [rOf, dite_eq_left hpK] using (hlocal p hpK).choose_spec.choose_spec.2
  let iOf : {p // p ∈ F_p} → net.ι := fun p ↦ (hFp_spec p.1 p.2).choose
  have hiOf_ball : ∀ p : {p // p ∈ F_p}, ∀ x ∈ Metric.closedBall p.1 (rOf p.1),
      x ∈ Ω ∧ auxDist P Ω x (net.center (iOf p)) ≤ 1.5 * net.ρ := fun p ↦ (hFp_spec p.1 p.2).choose_spec
  -- Build the finite refined convex closed cover `pieces` by intersecting each chart's pieces
  -- with the closed Euclidean ball `Metric.closedBall p.1 (rOf p.1)`.
  let pieces : Finset (Set (EuclideanSpace ℝ (Fin n))) :=
    F_p.attach.biUnion fun p ↦
      (maps.pieces_chart (iOf p)).image fun Q ↦ Q ∩ Metric.closedBall p.1 (rOf p.1)
  have hpiece_src : ∀ R ∈ pieces,
      ∃ (p : {p // p ∈ F_p}) (Q : Set (EuclideanSpace ℝ (Fin n))),
        Q ∈ maps.pieces_chart (iOf p) ∧ R = Q ∩ Metric.closedBall p.1 (rOf p.1) := by
    intro R hR
    rw [Finset.mem_biUnion] at hR
    obtain ⟨p, _, hR'⟩ := hR
    rw [Finset.mem_image] at hR'
    obtain ⟨Q, hQ, rfl⟩ := hR'
    exact ⟨p, Q, hQ, rfl⟩
  let aff : Set (EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N)) := fun R ↦
    if hR : R ∈ pieces then
      maps.aff_chart (iOf (hpiece_src R hR).choose) (hpiece_src R hR).choose_spec.choose
    else AffineMap.const ℝ _ 0
  refine ⟨U, pieces, aff, glued_chord_export hb1 hKΩ net maps hexp U hU_eq, ?_, ?_, ?_, ?_, ?_⟩
  · -- `ContinuousOn U K`: locally agrees with `maps.U_chart (iOf p)` on `Metric.ball p (rOf p)`.
    intro x hx
    obtain ⟨p, hpF, hxp⟩ := Set.mem_iUnion₂.mp (hF_p_cov hx)
    have hball_sub : Metric.ball p (rOf p) ⊆ {y ∈ Ω | auxDist P Ω y (net.center (iOf ⟨p, hpF⟩)) ≤ 1.5 * net.ρ} :=
      fun y hy ↦ hiOf_ball ⟨p, hpF⟩ y (Metric.ball_subset_closedBall hy)
    have hcont_at : ContinuousAt (maps.U_chart (iOf ⟨p, hpF⟩)) x :=
      (maps.hcont_chart (iOf ⟨p, hpF⟩)).continuousAt
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hxp) hball_sub)
    have hEq : U =ᶠ[nhds x] maps.U_chart (iOf ⟨p, hpF⟩) :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hxp) fun y hy ↦
        hU_eq (iOf ⟨p, hpF⟩) y (hball_sub hy).1 (hball_sub hy).2
    exact (hcont_at.congr hEq.symm).continuousWithinAt
  · -- `K ⊆ ⋃ R ∈ pieces, R`
    intro x hx
    obtain ⟨p, hpF, hxp⟩ := Set.mem_iUnion₂.mp (hF_p_cov hx)
    have hxcb : x ∈ Metric.closedBall p (rOf p) := Metric.ball_subset_closedBall hxp
    have haux := hiOf_ball ⟨p, hpF⟩ x hxcb
    obtain ⟨Q, hQ, hxQ⟩ := Set.mem_iUnion₂.mp (maps.hcover_chart (iOf ⟨p, hpF⟩) haux)
    refine Set.mem_biUnion (show Q ∩ Metric.closedBall p (rOf p) ∈ pieces from ?_) ⟨hxQ, hxcb⟩
    rw [Finset.mem_biUnion]
    exact ⟨⟨p, hpF⟩, Finset.mem_attach _ _, Finset.mem_image.mpr ⟨Q, hQ, rfl⟩⟩
  · -- Piece geometry & exact agreement `U x = aff R x` on `R ∈ pieces`.
    intro R hR
    let p := (hpiece_src R hR).choose
    let Q := (hpiece_src R hR).choose_spec.choose
    have hQ : Q ∈ maps.pieces_chart (iOf p) := (hpiece_src R hR).choose_spec.choose_spec.1
    have hReq : R = Q ∩ Metric.closedBall p.1 (rOf p.1) := (hpiece_src R hR).choose_spec.choose_spec.2
    have hp_geom := maps.hpiece_chart (iOf p) Q hQ
    have haff_eq : aff R = maps.aff_chart (iOf p) Q := by simp only [aff, dite_eq_left hR]; rfl
    rw [haff_eq]
    refine ⟨?_, ?_, hp_geom.2.2.1, fun x hxR ↦ ?_⟩
    · rw [hReq]; exact hp_geom.1.inter Metric.isClosed_closedBall
    · rw [hReq]; exact hp_geom.2.1.inter (convex_closedBall p.1 (rOf p.1))
    · rw [hReq] at hxR
      rw [hU_eq (iOf p) x (hiOf_ball p x hxR.2).1 (hiOf_ball p x hxR.2).2]
      exact hp_geom.2.2.2 x hxR.1
  · -- Uniform `ε`-approximation on `K`.
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (net.hcover hx)
    have hi' : auxDist P Ω x (net.center i) ≤ net.ρ := hi
    have hle : auxDist P Ω x (net.center i) ≤ 1.5 * net.ρ := by linarith [net.hρ_pos]
    rw [hU_eq i x (hKΩ hx) hle]
    exact maps.happrox_chart i x hx hle
  · -- Eq. (6) bounds transferred directly from `maps.heq6_chart`.
    intro R hR x ⟨hxR, hxK⟩
    let p := (hpiece_src R hR).choose
    let Q := (hpiece_src R hR).choose_spec.choose
    have hQ : Q ∈ maps.pieces_chart (iOf p) := (hpiece_src R hR).choose_spec.choose_spec.1
    have hReq : R = Q ∩ Metric.closedBall p.1 (rOf p.1) := (hpiece_src R hR).choose_spec.choose_spec.2
    have haff_eq : aff R = maps.aff_chart (iOf p) Q := by simp only [aff, dite_eq_left hR]; rfl
    rw [hReq] at hxR
    have haux : auxDist P Ω x (net.center (iOf p)) ≤ 1.5 * net.ρ := (hiOf_ball p x hxR.2).2
    have heq6 := maps.heq6_chart (iOf p) Q hQ x ⟨hxR.1, hxK⟩ haux
    simpa only [haff_eq] using heq6

end ChartNetGluingSteps

section Lemma1Main

/-- Routine chart-net assembly step for §3 (pp. 9–10): given the dimension-and-`m`-only
Eq. (11) reserve `δ₁ > 0`, coloring parameters `(a, a', h)` satisfying Eq. (14)
(`4 * a * a' * R₀ * h < 1 / 4`), and smooth immersion data `(K, Ω, F, P, constr)` with
`‖T‖ ≤ τ₀` and `γ ≤ γ₀`, choose the chart scale `ρ > 0` small enough to cover `K` by a
maximal `ρ`-separated net of charts, build local sawtooth folds (`sawtooth_graph_projection_bijective`,
`sawtooth_eq9_bound`), run `a` rounds of colored mark corrections (`uniform_mark_selection`,
`correction_locality_radius`), glue coinciding overlap maps (`barycentric_coincidence`), and
transfer Eq. (7) + Eq. (10) to the derivative/constraint bounds of Eq. (6). -/
theorem chart_net_gluing_step (n N m : ℕ) (hcodim : n < N)
    (δ₁ R₀ : ℝ) (hδ₁ : 0 < δ₁) (hR₀ : 0 < R₀) (hR₀_bound : 80 * (n : ℝ) + 62 ≤ R₀)
    (a a' : ℕ) (h : ℝ)
    (ha_bound : chartColorBound n (max 1 (10 * Real.sqrt (n : ℝ))) ≤ a)
    (ha'_bound : markColorBound n R₀ ≤ a')
    (ha : 0 < a) (ha' : 0 < a') (hh : 0 < h)
    (heq14 : 4 * (a : ℝ) * (a' : ℝ) * R₀ * h < 1 / 4) :
    ∃ sP : ℕ, ∃ τ₀ : ℝ, ∃ γ₀ : ℝ, ∃ C : ℝ, 0 < τ₀ ∧ 0 < γ₀ ∧ 0 < C ∧
      (∀ (K : Set (EuclideanSpace ℝ (Fin n))) (Ω : Set (EuclideanSpace ℝ (Fin n))),
        IsCompact K → IsOpen Ω → K ⊆ Ω →
        ∀ (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)), ContDiffOn ℝ 2 F Ω →
        ∀ (P : EuclideanSpace ℝ (Fin n) → PolarData n N),
          (∀ x ∈ Ω, ∀ v : Fin n → ℝ,
            (fderiv ℝ F x (WithLp.toLp 2 v)).ofLp = ((P x).J * (P x).S).mulVec v) →
          (∀ x ∈ Ω, ∀ v : Fin n → ℝ,
            dotProduct ((P x).T.mulVec v) ((P x).T.mulVec v) ≤ τ₀ ^ 2 * dotProduct v v) →
        ∀ (numC : ℕ) (rankC : Fin numC → ℕ)
          (domC : Fin numC → Set (EuclideanSpace ℝ (Fin n)))
          (constr : (α : Fin numC) → (x : EuclideanSpace ℝ (Fin n)) → ConstraintData (P x) (rankC α)),
          (∀ α, IsClosed (domC α)) →
          (∀ α, ContinuousOn (fun x ↦ (constr α x).L) (domC α) ∧
            ContinuousOn (fun x ↦ (constr α x).V) (domC α)) →
          (∀ α, 1 ≤ rankC α ∧ rankC α ≤ n) →
          (∀ x ∈ Ω, Set.ncard {α : Fin numC | x ∈ domC α} ≤ m) →
          (∀ α x, x ∈ domC α → (constr α x).γ ≤ γ₀) →
        ∀ {ε : ℝ}, 0 < ε →
          ∃ (U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)),
            ∃ (pieces : Finset (Set (EuclideanSpace ℝ (Fin n)))),
            ∃ (aff : Set (EuclideanSpace ℝ (Fin n)) →
              (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N))),
            (∀ x ∈ K, ∃ B : Finset (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N)),
              B.card ≤ sP ∧ (∀ f ∈ B, Isometry f) ∧ ∀ y ∈ K, segment ℝ x y ⊆ K →
                (∀ z ∈ segment ℝ x y, dist (U x) (U z) = dist x z) →
                ∀ᶠ z in 𝓝 y, ∃ f ∈ B, U z = f z) ∧
            ContinuousOn U K ∧
            K ⊆ ⋃ Q ∈ pieces, Q ∧
            (∀ Q ∈ pieces, IsClosed Q ∧ Convex ℝ Q ∧
              Isometry (aff Q) ∧ ∀ x ∈ Q, U x = aff Q x) ∧
            (∀ x ∈ K, dist (U x) (F x) < ε) ∧
            (∀ Q ∈ pieces, ∀ x ∈ Q ∩ K,
              let A : Matrix (Fin N) (Fin n) ℝ :=
                fun r c ↦ ((aff Q).linear (EuclideanSpace.single c 1)).ofLp r
              (∀ v : Fin n → ℝ,
                Real.sqrt (dotProduct (((A - (P x).J) * (P x).T⁻¹).mulVec v)
                  (((A - (P x).J) * (P x).T⁻¹).mulVec v)) +
                Real.sqrt (dotProduct (((P x).T⁻¹ * (1 - (P x).Jᵀ * A) * (P x).T⁻¹).mulVec v)
                  (((P x).T⁻¹ * (1 - (P x).Jᵀ * A) * (P x).T⁻¹).mulVec v)) ≤
                  C * Real.sqrt (dotProduct v v)) ∧
              ∀ α : Fin numC, x ∈ domC α →
                let D := 1 - (constr α x).Vᵀ * A * (constr α x).L
                IsUnit D ∧
                ∀ v : Fin (rankC α) → ℝ,
                  dotProduct (((constr α x).H * D⁻¹ * (constr α x).H).mulVec v)
                    (((constr α x).H * D⁻¹ * (constr α x).H).mulVec v) ≤
                    C ^ 2 * dotProduct v v)) := by
  let b : ℝ := max 1 (10 * Real.sqrt (n : ℝ))
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨marks⟩ := step8_3_sawtooth_polytopes_and_marks n N hcodim a' R₀ h ha'_bound ha' hR₀ hh
  obtain ⟨sP, τ₀, γ₀, C_mid, δ_osc, hτ₀, hγ₀, hC_mid, hδ_osc, hrounds⟩ :=
    step8_4_colored_correction_rounds n N m hcodim δ₁ R₀ hδ₁ hR₀ hR₀_bound a a' h ha ha' hh heq14
      b hb (le_max_left _ _) (le_max_right _ _) marks
  obtain ⟨C, hC, hglue⟩ := step8_5_glue_and_transfer_eq6 n N m a sP b h C_mid (le_max_left _ _) hC_mid
  refine ⟨sP, τ₀, γ₀, C, hτ₀, hγ₀, hC, fun K Ω hK hΩ hKΩ F hF P hPF hPT numC rankC domC constr
      hdom_closed hconstr_cont hrank hm hγ {ε} hε ↦ ?_⟩
  obtain ⟨hT_cont, K₁, l_min, l_max, hK₁_comp, hK_int, hK₁_sub, hl_min, hl_le, hstretch, hcomp⟩ :=
    step8_1_auxiliary_finsler_comparison K Ω hK hΩ hKΩ F hF P hPF τ₀ hτ₀.le hPT
  obtain ⟨net⟩ :=
    step8_2_chart_net_and_transitions n N m K Ω hK hΩ hKΩ F hF P hPF numC rankC domC constr
      hdom_closed hconstr_cont hrank hm b hb a h ha_bound ha hh hT_cont K₁ l_min l_max
      hK₁_comp hK_int hK₁_sub hl_min hl_le hstretch hcomp ε hε δ_osc hδ_osc
  obtain ⟨maps, hexp⟩ :=
    hrounds K Ω hK hΩ hKΩ F hF P hPF hPT numC rankC domC constr
      hdom_closed hconstr_cont hrank hm hγ ε hε net
  exact hglue K Ω hK hΩ hKΩ F hF P hPF numC rankC domC constr
    hdom_closed hconstr_cont hrank hm ε hε δ_osc net maps hexp

/-- Lemma 1 together with a dimensional bound for the number of affine
formulas which can occur along exact chords from one point. -/
theorem lemma1_flat_with_export (n N m : ℕ) (hcodim : n < N) :
    ∃ sP : ℕ, ∃ τ₀ : ℝ, ∃ γ₀ : ℝ, ∃ C : ℝ, 0 < τ₀ ∧ 0 < γ₀ ∧ 0 < C ∧
      (∀ (K : Set (EuclideanSpace ℝ (Fin n))) (Ω : Set (EuclideanSpace ℝ (Fin n))),
        IsCompact K → IsOpen Ω → K ⊆ Ω →
        ∀ (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)), ContDiffOn ℝ 2 F Ω →
        ∀ (P : EuclideanSpace ℝ (Fin n) → PolarData n N),
          (∀ x ∈ Ω, ∀ v : Fin n → ℝ,
            (fderiv ℝ F x (WithLp.toLp 2 v)).ofLp = ((P x).J * (P x).S).mulVec v) →
          (∀ x ∈ Ω, ∀ v : Fin n → ℝ,
            dotProduct ((P x).T.mulVec v) ((P x).T.mulVec v) ≤ τ₀ ^ 2 * dotProduct v v) →
        ∀ (numC : ℕ) (rankC : Fin numC → ℕ)
          (domC : Fin numC → Set (EuclideanSpace ℝ (Fin n)))
          (constr : (α : Fin numC) → (x : EuclideanSpace ℝ (Fin n)) → ConstraintData (P x) (rankC α)),
          (∀ α, IsClosed (domC α)) →
          (∀ α, ContinuousOn (fun x ↦ (constr α x).L) (domC α) ∧
            ContinuousOn (fun x ↦ (constr α x).V) (domC α)) →
          (∀ α, 1 ≤ rankC α ∧ rankC α ≤ n) →
          (∀ x ∈ Ω, Set.ncard {α : Fin numC | x ∈ domC α} ≤ m) →
          (∀ α x, x ∈ domC α → (constr α x).γ ≤ γ₀) →
        ∀ {ε : ℝ}, 0 < ε →
          ∃ (U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)),
            ∃ (pieces : Finset (Set (EuclideanSpace ℝ (Fin n)))),
            ∃ (aff : Set (EuclideanSpace ℝ (Fin n)) →
              (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N))),
            (∀ x ∈ K, ∃ B : Finset (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N)),
              B.card ≤ sP ∧ (∀ f ∈ B, Isometry f) ∧ ∀ y ∈ K, segment ℝ x y ⊆ K →
                (∀ z ∈ segment ℝ x y, dist (U x) (U z) = dist x z) →
                ∀ᶠ z in 𝓝 y, ∃ f ∈ B, U z = f z) ∧
            ContinuousOn U K ∧
            K ⊆ ⋃ Q ∈ pieces, Q ∧
            (∀ Q ∈ pieces, IsClosed Q ∧ Convex ℝ Q ∧
              Isometry (aff Q) ∧ ∀ x ∈ Q, U x = aff Q x) ∧
            (∀ x ∈ K, dist (U x) (F x) < ε) ∧
            (∀ Q ∈ pieces, ∀ x ∈ Q ∩ K,
              let A : Matrix (Fin N) (Fin n) ℝ :=
                fun r c ↦ ((aff Q).linear (EuclideanSpace.single c 1)).ofLp r
              -- First bound of Eq. (6): `‖(A - J) T⁻¹‖ + ‖T⁻¹ (I - Jᵀ A) T⁻¹‖ ≤ C`
              (∀ v : Fin n → ℝ,
                Real.sqrt (dotProduct (((A - (P x).J) * (P x).T⁻¹).mulVec v)
                  (((A - (P x).J) * (P x).T⁻¹).mulVec v)) +
                Real.sqrt (dotProduct (((P x).T⁻¹ * (1 - (P x).Jᵀ * A) * (P x).T⁻¹).mulVec v)
                  (((P x).T⁻¹ * (1 - (P x).Jᵀ * A) * (P x).T⁻¹).mulVec v)) ≤
                  C * Real.sqrt (dotProduct v v)) ∧
              -- Second bound of Eq. (6): `D = I - Vᵀ A L` invertible and `‖H D⁻¹ H‖ ≤ C`
              ∀ α : Fin numC, x ∈ domC α →
                let D := 1 - (constr α x).Vᵀ * A * (constr α x).L
                IsUnit D ∧
                ∀ v : Fin (rankC α) → ℝ,
                  dotProduct (((constr α x).H * D⁻¹ * (constr α x).H).mulVec v)
                    (((constr α x).H * D⁻¹ * (constr α x).H).mulVec v) ≤
                    C ^ 2 * dotProduct v v)) := by
  -- Step 1: obtain the universal Eq. (11) reserve `δ₁ > 0` for the canonical lower-triangular
  -- wave matrix `B₀` with diagonal `1/2` (from `SlopeInvertibility.eq11_uniform_invertibility`).
  let B₀ : Fin m → Matrix (Fin n) (Fin n) ℝ := fun _ ↦ (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hB₀ : ∀ α, (B₀ α).IsLowerTriangular := fun _ i j hij ↦ by
    have hne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hij
    simp [B₀, hne]
  have hd : ∀ α i, B₀ α i i ≠ 0 := fun _ i ↦ by
    simp [B₀]
  obtain ⟨_choices, δ₁, hδ₁, _hinv⟩ :=
    eq11_uniform_invertibility (n := n) (j := n) (m := m) B₀ (fun _ _ ↦ false) hB₀ hd
  -- Step 2: fix chart radius parameter `b = max 1 (10 * √n)` and locality radius `R₀ = 80 n + 62`,
  -- then extract greedy coloring parameters `(a, a', h)` satisfying Eq. (14) and packing bounds.
  let b : ℝ := max 1 (10 * Real.sqrt (n : ℝ))
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let R₀ : ℝ := 80 * (n : ℝ) + 62
  have hR₀ : 0 < R₀ := by dsimp only [R₀]; positivity
  obtain ⟨a, a', h, ha_bound, ha'_bound, ha, ha', hh, heq14⟩ :=
    greedy_coloring_charts_and_marks n b R₀ 1 hb hR₀ zero_lt_one
  -- Step 3: assemble the global chart net and transfer Eq. (7)/(10) bounds to Eq. (6).
  exact chart_net_gluing_step n N m hcodim δ₁ R₀ hδ₁ hR₀ le_rfl a a' h ha_bound ha'_bound ha ha' hh heq14

/-- **Lemma 1** (§2, p. 5, Eqs. (4)–(6) of `PL-joint-reviewed.tex`):
Let `F : 𝔼 n → 𝔼 N` (`n < N`) be a smooth strictly short immersion on a neighborhood `Ω`
of a compact set `K ⊆ 𝔼 n`, with polar decomposition `P(x) : PolarData n N` (Eq. (4))
and finitely many continuous local constraints `(L_α, V_α)` (`1 ≤ j_α ≤ n`) with at most
`m` active near each point and `‖(V_α - J L_α) H_α⁻¹‖ ≤ γ` (Eq. (5)).

There exist thresholds `τ₀(n, N, m) > 0`, `γ₀(n, N, m) > 0`, and a constant `C(n, N, m) > 0`
depending ONLY on `(n, N, m)` such that whenever `sup_{x ∈ Ω} ‖T(x)‖ ≤ τ₀` and `γ ≤ γ₀`,
for every `ε > 0` there exists a finite piecewise-isometric PL map `U : 𝔼 n → 𝔼 N` on a
neighborhood of `K` with `sup_{x ∈ K} ‖U x - F x‖ < ε` and satisfying the derivative and
constraint-invertibility bounds of Eq. (6) on every affine piece meeting a constraint.
Proved with zero `sorry` in body by assembling `SlopeInvertibility.eq11_uniform_invertibility`,
`greedy_coloring_charts_and_marks` (Eq. (14)), and `chart_net_gluing_step`. -/
theorem lemma1_flat_with_constraints (n N m : ℕ) (hcodim : n < N) :
    ∃ τ₀ : ℝ, ∃ γ₀ : ℝ, ∃ C : ℝ, 0 < τ₀ ∧ 0 < γ₀ ∧ 0 < C ∧
      (∀ (K : Set (EuclideanSpace ℝ (Fin n))) (Ω : Set (EuclideanSpace ℝ (Fin n))),
        IsCompact K → IsOpen Ω → K ⊆ Ω →
        ∀ (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)), ContDiffOn ℝ 2 F Ω →
        ∀ (P : EuclideanSpace ℝ (Fin n) → PolarData n N),
          (∀ x ∈ Ω, ∀ v : Fin n → ℝ,
            (fderiv ℝ F x (WithLp.toLp 2 v)).ofLp = ((P x).J * (P x).S).mulVec v) →
          (∀ x ∈ Ω, ∀ v : Fin n → ℝ,
            dotProduct ((P x).T.mulVec v) ((P x).T.mulVec v) ≤ τ₀ ^ 2 * dotProduct v v) →
        ∀ (numC : ℕ) (rankC : Fin numC → ℕ)
          (domC : Fin numC → Set (EuclideanSpace ℝ (Fin n)))
          (constr : (α : Fin numC) → (x : EuclideanSpace ℝ (Fin n)) → ConstraintData (P x) (rankC α)),
          (∀ α, IsClosed (domC α)) →
          (∀ α, ContinuousOn (fun x ↦ (constr α x).L) (domC α) ∧
            ContinuousOn (fun x ↦ (constr α x).V) (domC α)) →
          (∀ α, 1 ≤ rankC α ∧ rankC α ≤ n) →
          (∀ x ∈ Ω, Set.ncard {α : Fin numC | x ∈ domC α} ≤ m) →
          (∀ α x, x ∈ domC α → (constr α x).γ ≤ γ₀) →
        ∀ {ε : ℝ}, 0 < ε →
          ∃ (U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)),
            ∃ (pieces : Finset (Set (EuclideanSpace ℝ (Fin n)))),
            ∃ (aff : Set (EuclideanSpace ℝ (Fin n)) →
              (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N))),
            ContinuousOn U K ∧
            K ⊆ ⋃ Q ∈ pieces, Q ∧
            (∀ Q ∈ pieces, IsClosed Q ∧ Convex ℝ Q ∧
              Isometry (aff Q) ∧ ∀ x ∈ Q, U x = aff Q x) ∧
            (∀ x ∈ K, dist (U x) (F x) < ε) ∧
            (∀ Q ∈ pieces, ∀ x ∈ Q ∩ K,
              let A : Matrix (Fin N) (Fin n) ℝ :=
                fun r c ↦ ((aff Q).linear (EuclideanSpace.single c 1)).ofLp r
              -- First bound of Eq. (6): `‖(A - J) T⁻¹‖ + ‖T⁻¹ (I - Jᵀ A) T⁻¹‖ ≤ C`
              (∀ v : Fin n → ℝ,
                Real.sqrt (dotProduct (((A - (P x).J) * (P x).T⁻¹).mulVec v)
                  (((A - (P x).J) * (P x).T⁻¹).mulVec v)) +
                Real.sqrt (dotProduct (((P x).T⁻¹ * (1 - (P x).Jᵀ * A) * (P x).T⁻¹).mulVec v)
                  (((P x).T⁻¹ * (1 - (P x).Jᵀ * A) * (P x).T⁻¹).mulVec v)) ≤
                  C * Real.sqrt (dotProduct v v)) ∧
              -- Second bound of Eq. (6): `D = I - Vᵀ A L` invertible and `‖H D⁻¹ H‖ ≤ C`
              ∀ α : Fin numC, x ∈ domC α →
                let D := 1 - (constr α x).Vᵀ * A * (constr α x).L
                IsUnit D ∧
                ∀ v : Fin (rankC α) → ℝ,
                  dotProduct (((constr α x).H * D⁻¹ * (constr α x).H).mulVec v)
                    (((constr α x).H * D⁻¹ * (constr α x).H).mulVec v) ≤
                    C ^ 2 * dotProduct v v)) := by
  obtain ⟨_, τ₀, γ₀, C, hτ₀, hγ₀, hC, H⟩ := lemma1_flat_with_export n N m hcodim
  refine ⟨τ₀, γ₀, C, hτ₀, hγ₀, hC, ?_⟩
  intro K Ω hK hΩ hKΩ F hF P hPF hPT numC rankC domC constr h1 h2 h3 h4 h5 ε hε
  obtain ⟨U, pieces, aff, -, h⟩ :=
    H K Ω hK hΩ hKΩ F hF P hPF hPT numC rankC domC constr h1 h2 h3 h4 h5 hε
  exact ⟨U, pieces, aff, h⟩

end Lemma1Main

end PL
