module

public import Lemma1Head2

@[expose] public section

noncomputable section
open Set Matrix BigOperators Topology Metric
namespace PL
section ChartNetGluingSteps

/-- Two points of one null tube at zero `QForm`-distance are close in the
frozen metric of the chart. -/
lemma null_chord_bound {n N : ℕ} (P : PolarData n N) (τ κ : ℝ) (hτ : 0 ≤ τ)
    (hτ2 : τ ≤ 1 / 2)
    (hT : ∀ w : Fin n → ℝ, ‖WithLp.toLp 2 (P.T.mulVec w)‖ ≤ τ * ‖WithLp.toLp 2 w‖)
    (p₁ p₂ : QSpace n N) (h0 : QForm (p₁ - p₂) = 0)
    (h1 : ‖WithLp.toLp 2 (p₁.2.1 - (1 / 2 : ℝ) • p₁.1)‖ ≤ κ) (h1' : ‖WithLp.toLp 2 p₁.2.2‖ ≤ κ)
    (h2 : ‖WithLp.toLp 2 (p₂.2.1 - (1 / 2 : ℝ) • p₂.1)‖ ≤ κ) (h2' : ‖WithLp.toLp 2 p₂.2.2‖ ≤ κ) :
    ‖WithLp.toLp 2 ((p₁ - p₂).1 + (P.T * P.T).mulVec (p₁ - p₂).2.1)‖ ≤ 6 * κ := by
  have hκ : 0 ≤ κ := (norm_nonneg _).trans h1'
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (p₁ - p₂).1
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (p₁ - p₂).2.1
  let w : EuclideanSpace ℝ (Fin (N - n)) := WithLp.toLp 2 (p₁ - p₂).2.2
  have hw : ‖w‖ ≤ 2 * κ := by
    have : w = WithLp.toLp 2 p₁.2.2 - WithLp.toLp 2 p₂.2.2 := rfl
    rw [this]; exact (norm_sub_le _ _).trans (by linarith)
  have he : ‖v - (1 / 2 : ℝ) • u‖ ≤ 2 * κ := by
    have : v - (1 / 2 : ℝ) • u = WithLp.toLp 2 (p₁.2.1 - (1 / 2 : ℝ) • p₁.1) -
        WithLp.toLp 2 (p₂.2.1 - (1 / 2 : ℝ) • p₂.1) := by
      ext k
      simp only [u, v, PiLp.sub_apply, PiLp.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub]
      ring
    rw [this]; exact (norm_sub_le _ _).trans (by linarith)
  have hQ : 4 * inner ℝ u v = ‖w‖ ^ 2 := by
    have h3 : dotProduct (p₁ - p₂).1 (p₁ - p₂).2.1 = inner ℝ u v := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp [u, v]
    have h4 : dotProduct (p₁ - p₂).2.2 (p₁ - p₂).2.2 = ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; simp [w]
    unfold QForm at h0
    rw [h3, h4] at h0; linarith
  have h5 : inner ℝ u v = 1 / 2 * ‖u‖ ^ 2 + inner ℝ u (v - (1 / 2 : ℝ) • u) := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have h6 := abs_le.mp (abs_real_inner_le_norm u (v - (1 / 2 : ℝ) • u))
  have h7 : ‖u‖ * ‖v - (1 / 2 : ℝ) • u‖ ≤ ‖u‖ * (2 * κ) :=
    mul_le_mul_of_nonneg_left he (norm_nonneg _)
  have h8 : ‖w‖ ^ 2 ≤ (2 * κ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  have hu : ‖u‖ ≤ 9 / 2 * κ := by
    by_contra hcon
    push_neg at hcon
    nlinarith [norm_nonneg u, h6.1]
  have hv : ‖v‖ ≤ 17 / 4 * κ := by
    have h9 : v = (v - (1 / 2 : ℝ) • u) + (1 / 2 : ℝ) • u := by abel
    rw [h9]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hTT : ‖WithLp.toLp 2 ((P.T * P.T).mulVec (p₁ - p₂).2.1)‖ ≤ 1 / 4 * ‖v‖ := by
    rw [← Matrix.mulVec_mulVec]
    have h9 := hT (P.T.mulVec (p₁ - p₂).2.1)
    have h10 : ‖WithLp.toLp 2 (P.T.mulVec (p₁ - p₂).2.1)‖ ≤ τ * ‖v‖ := hT _
    have h11 := mul_le_mul_of_nonneg_left h10 hτ
    have h12 : τ * (τ * ‖v‖) ≤ 1 / 4 * ‖v‖ := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
    linarith
  have h13 : WithLp.toLp 2 ((p₁ - p₂).1 + (P.T * P.T).mulVec (p₁ - p₂).2.1) =
      u + WithLp.toLp 2 ((P.T * P.T).mulVec (p₁ - p₂).2.1) := rfl
  rw [h13]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- Exact chords inside one chart are short. -/
lemma exact_chord_frozen {n N : ℕ} (hcodim : n < N) (P : EuclideanSpace ℝ (Fin n) → PolarData n N)
    (c : EuclideanSpace ℝ (Fin n)) (y₀ : EuclideanSpace ℝ (Fin N))
    (Jp : Matrix (Fin N) (Fin (N - n)) ℝ)
    (hJp : Jpᵀ * Jp = 1) (hJJp : (P c).Jᵀ * Jp = 0) (hJpJ : Jpᵀ * (P c).J = 0)
    (ρ τ κ : ℝ) (hρ : 0 < ρ) (hτ : 0 ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hT : ∀ w : Fin n → ℝ, ‖WithLp.toLp 2 ((P c).T.mulVec w)‖ ≤ τ * ‖WithLp.toLp 2 w‖)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (z₁ z₂ : EuclideanSpace ℝ (Fin N))
    (hd : ‖z₁ - z₂‖ = ‖x₁ - x₂‖)
    (h1 : let q := chartPhysToQ c y₀ (P c) Jp ρ (x₁, z₁)
      ‖WithLp.toLp 2 (q.2.1 - (1 / 2 : ℝ) • q.1)‖ ≤ κ ∧ ‖WithLp.toLp 2 q.2.2‖ ≤ κ)
    (h2 : let q := chartPhysToQ c y₀ (P c) Jp ρ (x₂, z₂)
      ‖WithLp.toLp 2 (q.2.1 - (1 / 2 : ℝ) • q.1)‖ ≤ κ ∧ ‖WithLp.toLp 2 q.2.2‖ ≤ κ) :
    frozenDist P c x₁ x₂ ≤ 6 * κ * ρ := by
  let q₁ := chartPhysToQ c y₀ (P c) Jp ρ (x₁, z₁)
  let q₂ := chartPhysToQ c y₀ (P c) Jp ρ (x₂, z₂)
  have e₁ := chartQToPhys_right_inv hcodim c y₀ (P c) Jp hJp hJJp hJpJ ρ hρ.ne' (x₁, z₁)
  have e₂ := chartQToPhys_right_inv hcodim c y₀ (P c) Jp hJp hJJp hJpJ ρ hρ.ne' (x₂, z₂)
  have a₁ : chartQToX c (P c) ρ q₁ = x₁ := congrArg Prod.fst e₁
  have a₂ : chartQToX c (P c) ρ q₂ = x₂ := congrArg Prod.fst e₂
  have b₁ : chartQToY y₀ (P c) Jp ρ q₁ = z₁ := congrArg Prod.snd e₁
  have b₂ : chartQToY y₀ (P c) Jp ρ q₂ = z₂ := congrArg Prod.snd e₂
  have h3 := chartQToPhys_dist_sq c y₀ (P c) Jp hJp hJJp ρ q₁ q₂
  rw [a₁, a₂, b₁, b₂, hd, sub_self] at h3
  have h4 : QForm (q₁ - q₂) = 0 := by
    rcases mul_eq_zero.mp h3.symm with h | h
    · exact absurd h (pow_ne_zero 2 hρ.ne')
    · exact h
  have h5 := null_chord_bound (P c) τ κ hτ hτ2 hT q₁ q₂ h4 h1.1 h1.2 h2.1 h2.2
  have hTi : (P c).T * (P c).T⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (P c).T_isUnit)
  have h6 : (P c).T.mulVec (x₁.ofLp - x₂.ofLp) =
      ρ • ((q₁ - q₂).1 + ((P c).T * (P c).T).mulVec (q₁ - q₂).2.1) := by
    have h7 : x₁.ofLp - x₂.ofLp =
        ρ • (P c).T⁻¹.mulVec ((q₁ - q₂).1 + ((P c).T * (P c).T).mulVec (q₁ - q₂).2.1) := by
      rw [← a₁, ← a₂]
      ext k
      simp only [chartQToX, PiLp.add_apply, PiLp.smul_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Prod.fst_sub, Prod.snd_sub, Matrix.mulVec_sub, Matrix.mulVec_add, Pi.add_apply]
      ring
    rw [h7, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hTi, Matrix.one_mulVec]
  unfold frozenDist
  rw [h6, l2_norm_smul, abs_of_pos hρ]
  nlinarith

variable {n N m a : ℕ} {b h C_mid : ℝ} {K Ω : Set (EuclideanSpace ℝ (Fin n))}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
  {P : EuclideanSpace ℝ (Fin n) → PolarData n N}
  {numC : ℕ} {rankC : Fin numC → ℕ} {domC : Fin numC → Set (EuclideanSpace ℝ (Fin n))}
  {constr : (α : Fin numC) → (x : EuclideanSpace ℝ (Fin n)) → ConstraintData (P x) (rankC α)}
  {ε δ_osc : ℝ}

/-- Uniform bound for the number of pieces of one chart, and shortness of
exact chords inside one chart. -/
structure ChartMapsExport (net : ChartNetData n N m a b h K Ω F P numC rankC domC constr ε δ_osc)
    (maps : ChartMapsData n N m a b h C_mid K Ω F P numC rankC domC constr ε δ_osc net)
    (s : ℕ) : Prop where
  card : ∀ i, (maps.pieces_chart i).card ≤ s
  chord : ∀ i, ∀ x ∈ Ω, ∀ y ∈ Ω, auxDist P Ω x (net.center i) ≤ 1.5 * net.ρ →
    auxDist P Ω y (net.center i) ≤ 1.5 * net.ρ →
    ‖maps.U_chart i x - maps.U_chart i y‖ = ‖x - y‖ → auxDist P Ω x y ≤ net.ρ / 8

/-- The auxiliary distance is continuous near points of `K`. -/
lemma auxDist_near (hb : 1 ≤ b)
    (net : ChartNetData n N m a b h K Ω F P numC rankC domC constr ε δ_osc)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ K) (hyΩ : y ∈ Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ z ∈ closedBall y r, z ∈ Ω ∧ auxDist P Ω z y ≤ δ := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (net.hcover hy)
  have hj' : auxDist P Ω y (net.center j) ≤ net.ρ := hj
  have hρ := net.hρ_pos
  have hfy : frozenDist P (net.center j) y (net.center j) ≤ 30 * b * net.ρ := by
    apply (net.hcomp_net j).2 y hyΩ
    rw [auxDist_symm P Ω]; nlinarith
  -- the frozen metric is comparable to the auxiliary one as long as the
  -- point stays in the chart ball
  let T := (Matrix.toEuclideanLin (P (net.center j)).T).toContinuousLinearMap
  have hfr (z : EuclideanSpace ℝ (Fin n)) (z' : EuclideanSpace ℝ (Fin n)) :
      frozenDist P (net.center j) z z' = ‖T (z - z')‖ := rfl
  have hfy' : frozenDist P (net.center j) y (net.center j) ≤ 4 / 3 * net.ρ := by
    have h1 := ((net.hcomp_net j).1 y (net.center j) hfy (by simp [frozenDist]; positivity)).2.2.1
    linarith
  obtain ⟨r, hr, hr1⟩ : ∃ r > 0, ∀ z ∈ closedBall y r, ‖T (z - y)‖ ≤ min (4 / 5 * δ) net.ρ := by
    have hε : 0 < min (4 / 5 * δ) net.ρ := lt_min (by positivity) hρ
    refine ⟨min (4 / 5 * δ) net.ρ / (‖T‖ + 1), by positivity, fun z hz => ?_⟩
    rw [mem_closedBall, dist_eq_norm, le_div_iff₀ (by positivity)] at hz
    have h1 := T.le_opNorm (z - y)
    nlinarith [norm_nonneg (z - y), norm_nonneg T]
  refine ⟨r, hr, fun z hz => ?_⟩
  have h1 := hr1 z hz
  have hfz : frozenDist P (net.center j) z (net.center j) ≤ 30 * b * net.ρ := by
    have h2 : T (z - net.center j) = T (z - y) + T (y - net.center j) := by
      rw [← map_add]; congr 1; abel
    rw [hfr, h2]
    refine (norm_add_le _ _).trans ?_
    rw [hfr] at hfy'
    have := h1.trans (min_le_right _ _)
    nlinarith
  obtain ⟨hzΩ, _, _, h3⟩ := (net.hcomp_net j).1 z y hfz hfy
  refine ⟨hzΩ, h3.trans ?_⟩
  have := h1.trans (min_le_left _ _)
  rw [hfr]; linarith

/-- Along exact chords starting at `x`, a glued map uses only the pieces of
one chart. -/
theorem glued_chord_export (hb : 1 ≤ b) (hKΩ : K ⊆ Ω)
    (net : ChartNetData n N m a b h K Ω F P numC rankC domC constr ε δ_osc)
    (maps : ChartMapsData n N m a b h C_mid K Ω F P numC rankC domC constr ε δ_osc net)
    {s : ℕ} (E : ChartMapsExport net maps s)
    (U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (hU : ∀ i : net.ι, ∀ x ∈ Ω, auxDist P Ω x (net.center i) ≤ 1.5 * net.ρ →
      U x = maps.U_chart i x) :
    ∀ x ∈ K, ∃ B : Finset (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N)),
      B.card ≤ s ∧ (∀ f ∈ B, Isometry f) ∧ ∀ y ∈ K, segment ℝ x y ⊆ K →
        (∀ z ∈ segment ℝ x y, dist (U x) (U z) = dist x z) →
        ∀ᶠ z in 𝓝 y, ∃ f ∈ B, U z = f z := by
  classical
  intro x hx
  have hρ := net.hρ_pos
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (net.hcover hx)
  have hi' : auxDist P Ω x (net.center i) ≤ net.ρ := hi
  refine ⟨(maps.pieces_chart i).image (maps.aff_chart i), Finset.card_image_le.trans (E.card i),
    ?_, ?_⟩
  · intro f hf
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hf
    exact (maps.hpiece_chart i Q hQ).2.2.1
  intro y hy hseg hex
  -- the auxiliary distance to `x` along the chord
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t => x + t • (y - x)
  have hγ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : γ t ∈ segment ℝ x y := by
    rw [segment_eq_image']; exact ⟨t, ht, rfl⟩
  have hγc : Continuous γ := by fun_prop
  let f : ℝ → ℝ := fun t => auxDist P Ω (γ t) x
  have hf : ContinuousOn f (Icc 0 1) := by
    intro t ht
    rw [Metric.continuousWithinAt_iff']
    intro e he
    have hK := hseg (hγ t ht)
    obtain ⟨r, hr, h1⟩ := auxDist_near hb net hK (hKΩ hK) (half_pos he)
    have h2 : ∀ᶠ u in 𝓝 t, γ u ∈ closedBall (γ t) r :=
      hγc.continuousAt.eventually_mem (closedBall_mem_nhds _ hr)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h2] with u hu
    obtain ⟨h3, h4⟩ := h1 _ hu
    have h5 := auxDist_triangle P Ω h3 (hKΩ hK) (hKΩ hx)
    have h6 := auxDist_triangle P Ω (hKΩ hK) h3 (hKΩ hx)
    rw [auxDist_symm P Ω (γ t) (γ u)] at h6
    rw [Real.dist_eq, abs_lt]
    constructor <;> simp only [f] <;> linarith
  have h0 : f 0 = 0 := by simp [f, γ, auxDist_self P Ω x (hKΩ hx)]
  have hgap (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (h : f t ≤ net.ρ / 4) : f t ≤ net.ρ / 8 := by
    have hz := hγ t ht
    have hzΩ := hKΩ (hseg hz)
    have h1 : auxDist P Ω (γ t) (net.center i) ≤ 1.5 * net.ρ := by
      have := auxDist_triangle P Ω hzΩ (hKΩ hx) (net.hcenter_mem i)
      have h' : auxDist P Ω (γ t) x ≤ net.ρ / 4 := h
      linarith
    have h2 : auxDist P Ω x (net.center i) ≤ 1.5 * net.ρ := by linarith
    apply E.chord i (γ t) hzΩ x (hKΩ hx) h1 h2
    rw [← hU i _ hzΩ h1, ← hU i _ (hKΩ hx) h2, ← dist_eq_norm, ← dist_eq_norm, dist_comm,
      dist_comm (γ t)]
    exact hex _ hz
  have h1 : f 1 ≤ net.ρ / 8 := by
    by_contra hcon
    push_neg at hcon
    let v := min (f 1) (net.ρ / 4)
    have hv : net.ρ / 8 < v := lt_min hcon (by linarith)
    obtain ⟨t, ht, htv⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1) hf
      (show v ∈ Icc (f 0) (f 1) from ⟨by rw [h0]; linarith, min_le_left _ _⟩)
    have := hgap t ht (htv ▸ min_le_right _ _)
    rw [htv] at this; linarith
  have h1' : auxDist P Ω y x ≤ net.ρ / 8 := by
    have : γ 1 = y := by simp [γ]
    rw [← this]; exact h1
  obtain ⟨r, hr, h2⟩ := auxDist_near hb net hy (hKΩ hy) (show 0 < net.ρ / 8 by positivity)
  filter_upwards [closedBall_mem_nhds y hr] with z hz
  obtain ⟨hzΩ, h3⟩ := h2 z hz
  have h4 : auxDist P Ω z (net.center i) ≤ 1.5 * net.ρ := by
    have h5 := auxDist_triangle P Ω hzΩ (hKΩ hy) (hKΩ hx)
    have h6 := auxDist_triangle P Ω hzΩ (hKΩ hx) (net.hcenter_mem i)
    linarith
  obtain ⟨Q, hQ, hzQ⟩ := Set.mem_iUnion₂.mp (maps.hcover_chart i ⟨hzΩ, h4⟩)
  exact ⟨_, Finset.mem_image_of_mem _ hQ, by
    rw [hU i z hzΩ h4]; exact (maps.hpiece_chart i Q hQ).2.2.2 z hzQ⟩

end ChartNetGluingSteps
end PL
