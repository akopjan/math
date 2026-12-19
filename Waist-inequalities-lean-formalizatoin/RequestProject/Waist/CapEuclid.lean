module

public import RequestProject.Waist.Brunn

/-!
# A Euclidean single-crossing lemma for balls sliding through a polyhedron

Let `K ⊆ ℝ × ℝ^q` be an open convex polyhedron and let `B_c` be the open ball of radius `R`
centred at `(c, 0)`.  The function `f(c) = vol(K ∩ B_c)` is log-concave (Brunn's principle), and
its derivative is `vol(F(c)) - vol(B(c))`, where `F(c)` (resp. `B(c)`) is the set of `p` with
`|p| < R` whose front (resp. back) boundary point `(c ± √(R² - |p|²), p)` of `B_c` lies in `K`.
Concavity of `log f` then gives the single-crossing property `frontVol_le_backVol_of_le`:
if `vol F(-τ) ≤ vol B(-τ)` and the centres `(c, 0)`, `|c| ≤ τ`, lie in `K`, then
`vol F(τ) ≤ vol B(τ)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace

namespace Waist.CapEuclid

variable {q : ℕ}

/-- The open polyhedron cut out by finitely many affine functionals on `ℝ × ℝ^q`. -/
def polyK {ι : Type*} (A : Finset ι) (a : ι → ℝ) (L : ι → EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ)
    (κ : ι → ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin q)) :=
  {v | ∀ i ∈ A, 0 < a i * v.1 + L i v.2 + κ i}

/-- Front section: the `p`, `|p| < R`, whose front point `(c + √(R²-|p|²), p)` lies in `K`. -/
def frontSec (K : Set (ℝ × EuclideanSpace ℝ (Fin q))) (R c : ℝ) : Set (EuclideanSpace ℝ (Fin q)) :=
  {p | ‖p‖ < R ∧ (c + √(R ^ 2 - ‖p‖ ^ 2), p) ∈ K}

/-- Back section: the `p`, `|p| < R`, whose back point `(c - √(R²-|p|²), p)` lies in `K`. -/
def backSec (K : Set (ℝ × EuclideanSpace ℝ (Fin q))) (R c : ℝ) : Set (EuclideanSpace ℝ (Fin q)) :=
  {p | ‖p‖ < R ∧ (c - √(R ^ 2 - ‖p‖ ^ 2), p) ∈ K}

/-- The open ball of radius `R` around `(c, 0)` in `ℝ × ℝ^q` (Euclidean norm). -/
def eBall (R c : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin q)) :=
  {v | (v.1 - c) ^ 2 + ‖v.2‖ ^ 2 < R ^ 2}

/-- `f(c) = vol(K ∩ B_c)`. -/
def ballVol (K : Set (ℝ × EuclideanSpace ℝ (Fin q))) (R c : ℝ) : ℝ≥0∞ :=
  volume (K ∩ eBall R c)

/-! ### The window identity -/

theorem volume_inter_Icc_add_Ioc {S : Set ℝ} (hS : MeasurableSet S) {a b d : ℝ} (hab : a ≤ b)
    (hbd : b ≤ d) : volume (S ∩ Icc a b) + volume (S ∩ Ioc b d) = volume (S ∩ Icc a d) := by
  rw [← measure_union (disjoint_left.2 fun x hx hx' => by
      exact (not_lt.2 hx.2.2) hx'.2.1) (hS.inter measurableSet_Ioc), ← inter_union_distrib_left,
    Icc_union_Ioc_eq_Icc hab hbd]

theorem window_identity_1d {S : Set ℝ} (hS : MeasurableSet S) {h : ℝ} (hh : 0 ≤ h)
    {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    volume (S ∩ Ioo (c₂ - h) (c₂ + h)) + ∫⁻ c in Icc c₁ c₂, S.indicator 1 (c - h) =
      volume (S ∩ Ioo (c₁ - h) (c₁ + h)) + ∫⁻ c in Icc c₁ c₂, S.indicator 1 (c + h) := by
  have htr : ∀ s : ℝ, ∫⁻ c in Icc c₁ c₂, S.indicator 1 (c + s) = volume (S ∩ Icc (c₁ + s) (c₂ + s)) := by
    intro s
    have hm : MeasurableSet ((fun c => c + s) ⁻¹' S) := measurable_add_const s hS
    rw [show (fun c => S.indicator (1 : ℝ → ℝ≥0∞) (c + s)) = ((fun c => c + s) ⁻¹' S).indicator 1
      from rfl, lintegral_indicator_one hm, Measure.restrict_apply hm,
      show (fun c => c + s) ⁻¹' S ∩ Icc c₁ c₂ = (fun c => c + s) ⁻¹' (S ∩ Icc (c₁ + s) (c₂ + s)) by
        ext c; simp,
      measure_preimage_add_right]
  have h1 := htr (-h)
  have h2 := htr h
  simp only [← sub_eq_add_neg] at h1
  rw [h1, h2]
  rw [measure_congr (Filter.EventuallyEqSet.inter (ae_eq_refl S) (Ioo_ae_eq_Ioc (a := c₂ - h) (b := c₂ + h))),
    measure_congr (Filter.EventuallyEqSet.inter (ae_eq_refl S) (Ioo_ae_eq_Icc (a := c₁ - h) (b := c₁ + h))),
    measure_congr (Filter.EventuallyEqSet.inter (ae_eq_refl S) (Ioc_ae_eq_Icc (a := c₁ + h) (b := c₂ + h))).symm,
    add_comm, volume_inter_Icc_add_Ioc hS (by linarith) (by linarith),
    volume_inter_Icc_add_Ioc hS (by linarith) (by linarith)]

theorem measurableSet_eBall (R c : ℝ) : MeasurableSet (eBall (q := q) R c) :=
  measurableSet_lt (by fun_prop) measurable_const

theorem measurableSet_frontSec {K : Set (ℝ × EuclideanSpace ℝ (Fin q))} (hK : MeasurableSet K)
    (R c : ℝ) : MeasurableSet (frontSec K R c) :=
  (measurableSet_lt measurable_norm measurable_const).inter
    (hK.preimage (by fun_prop))

theorem measurableSet_backSec {K : Set (ℝ × EuclideanSpace ℝ (Fin q))} (hK : MeasurableSet K)
    (R c : ℝ) : MeasurableSet (backSec K R c) :=
  (measurableSet_lt measurable_norm measurable_const).inter
    (hK.preimage (by fun_prop))

theorem ballVol_fiber {K : Set (ℝ × EuclideanSpace ℝ (Fin q))} (hK : MeasurableSet K) {R : ℝ}
    (hR : 0 ≤ R) (c : ℝ) :
    ballVol K R c = ∫⁻ p, (ball (0 : EuclideanSpace ℝ (Fin q)) R).indicator (fun p =>
      volume ((fun t => (t, p)) ⁻¹' K ∩ Ioo (c - √(R ^ 2 - ‖p‖ ^ 2)) (c + √(R ^ 2 - ‖p‖ ^ 2)))) p := by
  rw [ballVol, Measure.volume_eq_prod, Measure.prod_apply_symm (hK.inter (measurableSet_eBall R c))]
  refine lintegral_congr fun p => ?_
  by_cases hp : ‖p‖ < R
  · rw [indicator_of_mem (mem_ball_zero_iff.2 hp)]
    congr 1; ext t
    simp only [eBall, mem_preimage, mem_inter_iff, mem_setOf_eq, mem_Ioo]
    have hX : 0 ≤ R ^ 2 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
    rw [and_congr_right_iff]
    intro _
    rw [show c - √(R ^ 2 - ‖p‖ ^ 2) < t ∧ t < c + √(R ^ 2 - ‖p‖ ^ 2) ↔
        |t - c| < √(R ^ 2 - ‖p‖ ^ 2) by
      rw [abs_sub_lt_iff]; constructor <;> (rintro ⟨_, _⟩; constructor <;> linarith),
      Real.lt_sqrt (abs_nonneg _), sq_abs]
    constructor <;> intro h <;> linarith
  · rw [indicator_of_notMem (fun h => hp (mem_ball_zero_iff.1 h))]
    convert measure_empty (μ := (volume : Measure ℝ))
    ext t
    simp only [eBall, mem_preimage, mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false,
      not_and, not_lt]
    intro _
    nlinarith [sq_nonneg (t - c), norm_nonneg p]

theorem ballVol_window {K : Set (ℝ × EuclideanSpace ℝ (Fin q))} (hK : MeasurableSet K)
    {R : ℝ} (hR : 0 ≤ R) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    ballVol K R c₂ + ∫⁻ c in Icc c₁ c₂, volume (backSec K R c) =
      ballVol K R c₁ + ∫⁻ c in Icc c₁ c₂, volume (frontSec K R c) := by
  have hsec : ∀ (s : ℝ), Measurable fun x : ℝ × EuclideanSpace ℝ (Fin q) =>
      {x : ℝ × EuclideanSpace ℝ (Fin q) | ‖x.2‖ < R ∧
        (x.1 + s * √(R ^ 2 - ‖x.2‖ ^ 2), x.2) ∈ K}.indicator
          (1 : ℝ × EuclideanSpace ℝ (Fin q) → ℝ≥0∞) x := by
    intro s
    have hM : MeasurableSet {x : ℝ × EuclideanSpace ℝ (Fin q) | ‖x.2‖ < R ∧
        (x.1 + s * √(R ^ 2 - ‖x.2‖ ^ 2), x.2) ∈ K} :=
      (measurableSet_lt (f := fun x : ℝ × EuclideanSpace ℝ (Fin q) => ‖x.2‖) (g := fun _ => R)
        (by fun_prop) measurable_const).inter
      (hK.preimage (by fun_prop : Continuous fun x : ℝ × EuclideanSpace ℝ (Fin q) =>
        (x.1 + s * √(R ^ 2 - ‖x.2‖ ^ 2), x.2)).measurable)
    exact measurable_one.indicator hM
  have hvol : ∀ (s c : ℝ), volume {p : EuclideanSpace ℝ (Fin q) | ‖p‖ < R ∧
      (c + s * √(R ^ 2 - ‖p‖ ^ 2), p) ∈ K} =
      ∫⁻ p, {x : ℝ × EuclideanSpace ℝ (Fin q) | ‖x.2‖ < R ∧
        (x.1 + s * √(R ^ 2 - ‖x.2‖ ^ 2), x.2) ∈ K}.indicator 1 (c, p) := by
    intro s c
    have hm : MeasurableSet {p : EuclideanSpace ℝ (Fin q) | ‖p‖ < R ∧
        (c + s * √(R ^ 2 - ‖p‖ ^ 2), p) ∈ K} :=
      (measurableSet_lt measurable_norm measurable_const).inter
        (hK.preimage (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin q) =>
          (c + s * √(R ^ 2 - ‖p‖ ^ 2), p)).measurable)
    rw [← lintegral_indicator_one hm]
    rfl
  have hB : ∀ c, volume (backSec K R c) = volume {p : EuclideanSpace ℝ (Fin q) | ‖p‖ < R ∧
      (c + (-1) * √(R ^ 2 - ‖p‖ ^ 2), p) ∈ K} := fun c => by
    simp only [backSec, neg_one_mul, ← sub_eq_add_neg]
  have hF : ∀ c, volume (frontSec K R c) = volume {p : EuclideanSpace ℝ (Fin q) | ‖p‖ < R ∧
      (c + 1 * √(R ^ 2 - ‖p‖ ^ 2), p) ∈ K} := fun c => by
    simp only [frontSec, one_mul]
  simp only [hB, hF, hvol]
  rw [lintegral_lintegral_swap (f := fun c p => {x : ℝ × EuclideanSpace ℝ (Fin q) | ‖x.2‖ < R ∧
        (x.1 + (-1) * √(R ^ 2 - ‖x.2‖ ^ 2), x.2) ∈ K}.indicator 1 (c, p))
      (by exact (hsec (-1)).aemeasurable),
    lintegral_lintegral_swap (f := fun c p => {x : ℝ × EuclideanSpace ℝ (Fin q) | ‖x.2‖ < R ∧
        (x.1 + 1 * √(R ^ 2 - ‖x.2‖ ^ 2), x.2) ∈ K}.indicator 1 (c, p))
      (by exact (hsec 1).aemeasurable), ballVol_fiber hK hR, ballVol_fiber hK hR,
    ← lintegral_add_right' _ ((hsec (-1)).lintegral_prod_left').aemeasurable,
    ← lintegral_add_right' _ ((hsec 1).lintegral_prod_left').aemeasurable]
  refine lintegral_congr fun p => ?_
  by_cases hp : ‖p‖ < R
  · rw [indicator_of_mem (mem_ball_zero_iff.2 hp), indicator_of_mem (mem_ball_zero_iff.2 hp)]
    have hS : MeasurableSet ((fun t => (t, p)) ⁻¹' K) := measurable_prodMk_right hK
    have key := window_identity_1d hS (Real.sqrt_nonneg (R ^ 2 - ‖p‖ ^ 2)) hc
    convert key using 3 <;> funext c <;> simp only [indicator] <;> split_ifs <;>
      simp_all [sub_eq_add_neg]
  · rw [indicator_of_notMem (fun h => hp (mem_ball_zero_iff.1 h)),
      indicator_of_notMem (fun h => hp (mem_ball_zero_iff.1 h))]
    simp [indicator, hp]

/-! ### Continuity of the section volumes -/

theorem volume_level_null (hq : 0 < q) {R α κ : ℝ} {L : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ}
    (hαL : α ≠ 0 ∨ L ≠ 0) :
    volume {p : EuclideanSpace ℝ (Fin q) | ‖p‖ < R ∧ α * √(R ^ 2 - ‖p‖ ^ 2) + L p + κ = 0} = 0 := by
  set g : EuclideanSpace ℝ (Fin q) → ℝ := fun p => α ^ 2 * ‖p‖ ^ 2 + (L p + κ) ^ 2 with hg
  set c := α ^ 2 * R ^ 2
  have hpar : ∀ p v : EuclideanSpace ℝ (Fin q), ∀ t : ℝ,
      g (p + t • v) + g (p - t • v) = 2 * g p + 2 * t ^ 2 * (α ^ 2 * ‖v‖ ^ 2 + (L v) ^ 2) := by
    intro p v t
    simp only [hg, map_add, map_sub, map_smul, smul_eq_mul]
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  have hconv : Convex ℝ {p | g p ≤ c} := by
    intro x hx y hy a b ha hb hab
    simp only [mem_setOf_eq] at *
    have hid : a * g x + b * g y - g (a • x + b • y) =
        a * b * (α ^ 2 * ‖x - y‖ ^ 2 + (L (x - y)) ^ 2) := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      simp only [hg, map_add, map_sub, map_smul, smul_eq_mul]
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
        real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
        sq_abs]
      ring
    have h3 := mul_nonneg (mul_nonneg ha hb) (add_nonneg (mul_nonneg (sq_nonneg α)
      (sq_nonneg ‖x - y‖)) (sq_nonneg (L (x - y))))
    have h4 := mul_le_mul_of_nonneg_left hx ha
    have h5 := mul_le_mul_of_nonneg_left hy hb
    have h6 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin q), 0 < α ^ 2 * ‖v‖ ^ 2 + (L v) ^ 2 := by
    rcases hαL with hα | hL
    · haveI : Nontrivial (EuclideanSpace ℝ (Fin q)) := by
        have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
        infer_instance
      obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin q))
      exact ⟨v, by positivity⟩
    · obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
        by_contra h; push_neg at h; exact hL (ContinuousLinearMap.ext h)
      exact ⟨v, by positivity⟩
  have hsub : {p : EuclideanSpace ℝ (Fin q) | ‖p‖ < R ∧ α * √(R ^ 2 - ‖p‖ ^ 2) + L p + κ = 0} ⊆
      frontier {p | g p ≤ c} := by
    rintro p ⟨hpR, hp⟩
    have hX : 0 ≤ R ^ 2 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
    have hgp : g p = c := by
      have : L p + κ = -(α * √(R ^ 2 - ‖p‖ ^ 2)) := by linarith
      simp only [hg, c, this, neg_sq, mul_pow, Real.sq_sqrt hX]; ring
    have hcl : IsClosed {p | g p ≤ c} := isClosed_le (by fun_prop) continuous_const
    rw [frontier, hcl.closure_eq]
    refine ⟨le_of_eq hgp, fun hint => ?_⟩
    have hev : ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ interior {p | g p ≤ c} ∧
        p - t • v ∈ interior {p | g p ≤ c} := by
      have h1 : Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 p) := by
        have : Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 (p + (0 : ℝ) • v)) :=
          tendsto_const_nhds.add (tendsto_id.smul tendsto_const_nhds)
        simpa using this
      have h2 : Tendsto (fun t : ℝ => p - t • v) (𝓝 0) (𝓝 p) := by
        have : Tendsto (fun t : ℝ => p - t • v) (𝓝 0) (𝓝 (p - (0 : ℝ) • v)) :=
          tendsto_const_nhds.sub (tendsto_id.smul tendsto_const_nhds)
        simpa using this
      exact (h1.eventually (isOpen_interior.mem_nhds hint)).and
        (h2.eventually (isOpen_interior.mem_nhds hint))
    obtain ⟨t, ⟨h1, h2⟩, ht⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : {t : ℝ | t ≠ 0} ∈ 𝓝[≠] (0 : ℝ))).exists
    have e1 := interior_subset h1
    have e2 := interior_subset h2
    simp only [mem_setOf_eq] at e1 e2
    have := hpar p v t
    have : 0 < t ^ 2 := by have ht' : t ≠ 0 := ht; positivity
    nlinarith
  exact measure_mono_null hsub (hconv.addHaar_frontier volume)

theorem continuous_secVol (hq : 0 < q) {ι : Type*} {A : Finset ι} {a : ι → ℝ}
    {L : ι → EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ} {κ : ι → ℝ} (hne : (polyK A a L κ).Nonempty)
    (R : ℝ) {s : ℝ} (hs : s ≠ 0) :
    Continuous fun c => (volume {p : EuclideanSpace ℝ (Fin q) | ‖p‖ < R ∧
      (c + s * √(R ^ 2 - ‖p‖ ^ 2), p) ∈ polyK A a L κ}).toReal := by
  set S : ℝ → Set (EuclideanSpace ℝ (Fin q)) := fun c => {p | ‖p‖ < R ∧
      (c + s * √(R ^ 2 - ‖p‖ ^ 2), p) ∈ polyK A a L κ} with hS
  have hmeas : ∀ c, MeasurableSet (S c) := by
    intro c
    have hK : MeasurableSet (polyK A a L κ) := by
      have : polyK A a L κ = ⋂ i ∈ A, {v : ℝ × EuclideanSpace ℝ (Fin q) |
          0 < a i * v.1 + L i v.2 + κ i} := by ext v; simp [polyK]
      rw [this]
      exact Finset.measurableSet_biInter _ fun i _ => measurableSet_lt measurable_const
        (by fun_prop)
    exact (measurableSet_lt measurable_norm measurable_const).inter
      (hK.preimage (by fun_prop))
  have hrep : ∀ c, (volume (S c)).toReal = ∫ p, (S c).indicator (1 : EuclideanSpace ℝ (Fin q) → ℝ) p := by
    intro c
    rw [integral_indicator_one (hmeas c), measureReal_def]
  show Continuous fun c => (volume (S c)).toReal
  simp only [hrep]
  rw [continuous_iff_continuousAt]
  intro c₀
  have hbad : ∀ᵐ p : EuclideanSpace ℝ (Fin q), ∀ i ∈ A,
      ¬ (‖p‖ < R ∧ (a i * s) * √(R ^ 2 - ‖p‖ ^ 2) + L i p + (a i * c₀ + κ i) = 0) := by
    refine (eventually_all_finset A).2 fun i _ => ?_
    by_cases hz : a i = 0 ∧ L i = 0
    · obtain ⟨v, hv⟩ := hne
      have hκ : 0 < κ i := by have := hv i ‹_›; simpa [hz.1, hz.2] using this
      exact Eventually.of_forall fun p hp => by
        have := hp.2; simp [hz.1, hz.2] at this; linarith
    · have hαL : a i * s ≠ 0 ∨ L i ≠ 0 := by
        by_cases ha : a i = 0
        · exact Or.inr fun h => hz ⟨ha, h⟩
        · exact Or.inl (mul_ne_zero ha hs)
      exact measure_eq_zero_iff_ae_notMem.1 (volume_level_null hq hαL)
  refine continuousAt_of_dominated (bound := (ball (0 : EuclideanSpace ℝ (Fin q)) R).indicator 1)
    (Eventually.of_forall fun c => (measurable_one.indicator (hmeas c)).aestronglyMeasurable)
    (Eventually.of_forall fun c => Eventually.of_forall fun p => ?_) ?_ ?_
  · by_cases hp : p ∈ S c
    · have : p ∈ ball (0 : EuclideanSpace ℝ (Fin q)) R := mem_ball_zero_iff.2 hp.1
      simp [indicator_of_mem hp, indicator_of_mem this]
    · simp only [indicator_of_notMem hp, norm_zero]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  · exact (integrable_indicator_iff measurableSet_ball).2
      (integrableOn_const (measure_ball_lt_top).ne)
  · filter_upwards [hbad] with p hp
    by_cases hpR : ‖p‖ < R
    · have hp' : ∀ i ∈ A, a i * (c₀ + s * √(R ^ 2 - ‖p‖ ^ 2)) + L i p + κ i ≠ 0 := by
        intro i hi h; exact hp i hi ⟨hpR, by linarith⟩
      have hcont : ∀ i, Continuous fun c => a i * (c + s * √(R ^ 2 - ‖p‖ ^ 2)) + L i p + κ i :=
        fun i => by fun_prop
      by_cases hall : ∀ i ∈ A, 0 < a i * (c₀ + s * √(R ^ 2 - ‖p‖ ^ 2)) + L i p + κ i
      · have hev : ∀ᶠ c in 𝓝 c₀, p ∈ S c := by
          have : ∀ᶠ c in 𝓝 c₀, ∀ i ∈ A, 0 < a i * (c + s * √(R ^ 2 - ‖p‖ ^ 2)) + L i p + κ i :=
            (eventually_all_finset A).2 fun i hi =>
              (hcont i).continuousAt.eventually (lt_mem_nhds (hall i hi))
          filter_upwards [this] with c hc using ⟨hpR, hc⟩
        refine (continuousAt_const (y := (1 : ℝ))).congr ?_
        filter_upwards [hev] with c hc using by simp [indicator_of_mem hc]
      · push_neg at hall
        obtain ⟨i, hi, hle⟩ := hall
        have hlt := lt_of_le_of_ne hle (hp' i hi)
        have hev : ∀ᶠ c in 𝓝 c₀, p ∉ S c := by
          filter_upwards [(hcont i).continuousAt.eventually (gt_mem_nhds hlt)] with c hc hmem
          exact absurd (hmem.2 i hi) (not_lt.2 hc.le)
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [hev] with c hc using (indicator_of_notMem hc _).symm
    · refine (continuousAt_const (y := (0 : ℝ))).congr (Eventually.of_forall fun c => ?_)
      exact (indicator_of_notMem (fun h => hpR h.1) _).symm

theorem continuous_frontVol (hq : 0 < q) {ι : Type*} {A : Finset ι} {a : ι → ℝ}
    {L : ι → EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ} {κ : ι → ℝ} (hne : (polyK A a L κ).Nonempty)
    (R : ℝ) : Continuous fun c => (volume (frontSec (polyK A a L κ) R c)).toReal := by
  simpa [frontSec, one_mul] using continuous_secVol hq hne R one_ne_zero

theorem continuous_backVol (hq : 0 < q) {ι : Type*} {A : Finset ι} {a : ι → ℝ}
    {L : ι → EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ} {κ : ι → ℝ} (hne : (polyK A a L κ).Nonempty)
    (R : ℝ) : Continuous fun c => (volume (backSec (polyK A a L κ) R c)).toReal := by
  simpa [backSec, neg_one_mul, ← sub_eq_add_neg] using
    continuous_secVol hq hne R (neg_ne_zero.2 one_ne_zero)

/-! ### Log-concavity -/

/-- Coordinates `ℝ^{q+1} → ℝ × ℝ^q`. -/
def splitHead (v : Fin (q + 1) → ℝ) : ℝ × EuclideanSpace ℝ (Fin q) :=
  (v 0, WithLp.toLp 2 fun j => v j.succ)

theorem measurePreserving_splitHead :
    MeasurePreserving (splitHead (q := q)) volume volume := by
  have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0
  have h2 : MeasurePreserving (Prod.map id (WithLp.toLp 2 (V := Fin q → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin q → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin q)))) :=
    (MeasurePreserving.id _).prod (PiLp.volume_preserving_toLp _)
  convert h2.comp h1 using 1
  ext v <;> rfl

theorem splitHead_add (v w : Fin (q + 1) → ℝ) : splitHead (v + w) = splitHead v + splitHead w := rfl
theorem splitHead_smul (a : ℝ) (v : Fin (q + 1) → ℝ) : splitHead (a • v) = a • splitHead v := rfl

theorem ballVol_logConcave {K : Set (ℝ × EuclideanSpace ℝ (Fin q))} (hKc : Convex ℝ K)
    (hKm : MeasurableSet K) (R : ℝ) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (x y : ℝ) :
    ballVol K R x ^ (1 - l) * ballVol K R y ^ l ≤ ballVol K R ((1 - l) * x + l * y) := by
  set M : Set (ℝ × (Fin (q + 1) → ℝ)) := {z | splitHead z.2 ∈ K ∩ eBall R z.1} with hM
  have hmp := measurePreserving_splitHead (q := q)
  have hsec : ∀ c, volume (Prod.mk c ⁻¹' M) = ballVol K R c := by
    intro c
    rw [ballVol, ← hmp.measure_preimage (hKm.inter (measurableSet_eBall R c)).nullMeasurableSet]
    rfl
  have hMm : MeasurableSet M := by
    have hs : Measurable fun z : ℝ × (Fin (q + 1) → ℝ) => (z.1, splitHead z.2) :=
      measurable_fst.prodMk (hmp.measurable.comp measurable_snd)
    have : M = (fun z : ℝ × (Fin (q + 1) → ℝ) => (z.1, splitHead z.2)) ⁻¹'
        {w : ℝ × (ℝ × EuclideanSpace ℝ (Fin q)) | w.2 ∈ K ∧ (w.2.1 - w.1) ^ 2 + ‖w.2.2‖ ^ 2 < R ^ 2} := by
      ext z; simp [hM, eBall]
    rw [this]
    exact hs ((hKm.preimage measurable_snd).inter (measurableSet_lt
      (f := fun w : ℝ × (ℝ × EuclideanSpace ℝ (Fin q)) => (w.2.1 - w.1) ^ 2 + ‖w.2.2‖ ^ 2)
      (by fun_prop) measurable_const))
  have hMc : Convex ℝ M := by
    rintro ⟨c₁, v₁⟩ ⟨h₁K, h₁B⟩ ⟨c₂, v₂⟩ ⟨h₂K, h₂B⟩ a b ha hb hab
    show splitHead (a • v₁ + b • v₂) ∈ K ∩ eBall R (a * c₁ + b * c₂)
    simp only [mem_setOf_eq, mem_inter_iff, eBall] at h₁B h₂B ⊢
    rw [splitHead_add, splitHead_smul, splitHead_smul]
    refine ⟨hKc h₁K h₂K ha hb hab, ?_⟩
    set u₁ := splitHead v₁
    set u₂ := splitHead v₂
    simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    have hn : ‖a • u₁.2 + b • u₂.2‖ ≤ a * ‖u₁.2‖ + b * ‖u₂.2‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hn0 := norm_nonneg (a • u₁.2 + b • u₂.2)
    have hsq : ‖a • u₁.2 + b • u₂.2‖ ^ 2 ≤ (a * ‖u₁.2‖ + b * ‖u₂.2‖) ^ 2 := by
      exact pow_le_pow_left₀ hn0 hn 2
    have hb' : b = 1 - a := by linarith
    subst hb'
    have e1 : (a * u₁.1 + (1 - a) * u₂.1 - (a * c₁ + (1 - a) * c₂)) ^ 2 =
        a * (u₁.1 - c₁) ^ 2 + (1 - a) * (u₂.1 - c₂) ^ 2 -
          a * (1 - a) * (u₁.1 - c₁ - (u₂.1 - c₂)) ^ 2 := by ring
    have e2 : (a * ‖u₁.2‖ + (1 - a) * ‖u₂.2‖) ^ 2 = a * ‖u₁.2‖ ^ 2 + (1 - a) * ‖u₂.2‖ ^ 2 -
        a * (1 - a) * (‖u₁.2‖ - ‖u₂.2‖) ^ 2 := by ring
    have hab0 : 0 ≤ a * (1 - a) := mul_nonneg ha hb
    have hconv : a * ((u₁.1 - c₁) ^ 2 + ‖u₁.2‖ ^ 2) + (1 - a) * ((u₂.1 - c₂) ^ 2 + ‖u₂.2‖ ^ 2)
        < R ^ 2 := by
      rcases ha.eq_or_lt with ha0 | ha0
      · rw [← ha0]; linarith
      · have := mul_lt_mul_of_pos_left h₁B ha0
        have := mul_le_mul_of_nonneg_left h₂B.le hb
        nlinarith
    nlinarith [mul_nonneg hab0 (sq_nonneg (u₁.1 - c₁ - (u₂.1 - c₂))),
      mul_nonneg hab0 (sq_nonneg (‖u₁.2‖ - ‖u₂.2‖))]
  have := brunn_section_logConcave hMc hMm hl0 hl1 x y
  simp only [hsec, smul_eq_mul] at this
  exact this

theorem ballVol_pos {K : Set (ℝ × EuclideanSpace ℝ (Fin q))} (hKo : IsOpen K) {R c : ℝ}
    (hR : 0 < R) (hc : (c, 0) ∈ K) : 0 < ballVol K R c := by
  obtain ⟨ε, hε, hεK⟩ := Metric.isOpen_iff.1 hKo _ hc
  set δ := min ε (R / 2) with hδ
  have hδ0 : 0 < δ := lt_min hε (by linarith)
  have hsub : Ioo (c - δ) (c + δ) ×ˢ ball (0 : EuclideanSpace ℝ (Fin q)) δ ⊆ K ∩ eBall R c := by
    rintro ⟨t, p⟩ ⟨ht, hp⟩
    rw [mem_ball_zero_iff] at hp
    have htc : |t - c| < δ := abs_sub_lt_iff.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨hεK ?_, ?_⟩
    · rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_zero_right]
      exact ⟨htc.trans_le (min_le_left _ _), hp.trans_le (min_le_left _ _)⟩
    · simp only [eBall, mem_setOf_eq]
      have h1 : |t - c| < R / 2 := htc.trans_le (min_le_right _ _)
      have h2 : ‖p‖ < R / 2 := hp.trans_le (min_le_right _ _)
      have h1' : (t - c) ^ 2 < (R / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero
      have h2' : ‖p‖ ^ 2 < (R / 2) ^ 2 := pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero
      nlinarith
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  exact ENNReal.mul_pos (by simp; linarith) (measure_ball_pos _ _ hδ0).ne'

theorem ballVol_lt_top (K : Set (ℝ × EuclideanSpace ℝ (Fin q))) (R c : ℝ) :
    ballVol K R c < ∞ := by
  refine (measure_mono (inter_subset_right.trans (show eBall R c ⊆
      Icc (c - |R|) (c + |R|) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin q)) |R| from ?_))).trans_lt ?_
  · intro v hv
    simp only [eBall, mem_setOf_eq] at hv
    have h1 : (v.1 - c) ^ 2 < |R| ^ 2 := by rw [sq_abs]; nlinarith [norm_nonneg v.2]
    have h2 : ‖v.2‖ ^ 2 < |R| ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg (v.1 - c)]
    have h1' := abs_lt_of_sq_lt_sq' h1 (abs_nonneg R)
    refine ⟨⟨by linarith [h1'.1], by linarith [h1'.2]⟩, ?_⟩
    rw [mem_closedBall_zero_iff]
    exact (abs_lt_of_sq_lt_sq' h2 (abs_nonneg R)).2.le
  · rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_closedBall_lt_top

theorem single_crossing_real {f vF vB : ℝ → ℝ} {τ c₀ : ℝ} (hτ : 0 < τ) (hc₀ : c₀ < -τ)
    (hF : Continuous vF) (hB : Continuous vB)
    (hf : ∀ c, c₀ ≤ c → f c = f c₀ + ∫ x in c₀..c, (vF x - vB x))
    (hpos : ∀ c ∈ Icc (-τ) τ, 0 < f c)
    (hlog : ∀ x ∈ Icc (-τ) τ, ∀ y ∈ Icc (-τ) τ, ∀ l : ℝ, 0 < l → l < 1 →
      f x ^ (1 - l) * f y ^ l ≤ f ((1 - l) * x + l * y))
    (h : vF (-τ) ≤ vB (-τ)) : vF τ ≤ vB τ := by
  have hderiv : ∀ c, c₀ < c → HasDerivAt f (vF c - vB c) c := by
    intro c hc
    have h1 := ((hF.sub hB).integral_hasStrictDerivAt c₀ c).hasDerivAt.const_add (f c₀)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ge_nhds hc] with x hx
    exact hf x hx
  have hconc : ConcaveOn ℝ (Icc (-τ) τ) (fun c => Real.log (f c)) := by
    refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · simp only [zero_mul, zero_add] at *; rw [hab, one_mul, one_mul]
    rcases hb.eq_or_lt with rfl | hb'
    · simp only [zero_mul, add_zero] at *; rw [hab, one_mul, one_mul]
    have hb1 : b < 1 := by linarith
    have key := hlog x hx y hy b hb' hb1
    rw [show 1 - b = a by linarith] at key
    have hfx := hpos x hx
    have hfy := hpos y hy
    have hlhs : 0 < f x ^ a * f y ^ b := mul_pos (Real.rpow_pos_of_pos hfx _) (Real.rpow_pos_of_pos hfy _)
    have := Real.log_le_log hlhs key
    rw [Real.log_mul (Real.rpow_pos_of_pos hfx _).ne' (Real.rpow_pos_of_pos hfy _).ne',
      Real.log_rpow hfx, Real.log_rpow hfy] at this
    exact this
  have hmτ : -τ ∈ Icc (-τ) τ := ⟨le_rfl, by linarith⟩
  have hpτ : τ ∈ Icc (-τ) τ := ⟨by linarith, le_rfl⟩
  have hd1 := (hderiv (-τ) hc₀).log (hpos _ hmτ).ne'
  have hd2 := (hderiv τ (by linarith)).log (hpos _ hpτ).ne'
  have s1 := hconc.slope_le_of_hasDerivAt hmτ hpτ (by linarith) hd1
  have s2 := hconc.le_slope_of_hasDerivAt hmτ hpτ (by linarith) hd2
  have hq : (vF τ - vB τ) / f τ ≤ (vF (-τ) - vB (-τ)) / f (-τ) := s2.trans s1
  have hneg : (vF (-τ) - vB (-τ)) / f (-τ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (hpos _ hmτ).le
  have := (div_nonpos_iff.1 (hq.trans hneg))
  rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact absurd h2 (not_le.2 (hpos _ hpτ))
  · linarith

theorem isOpen_polyK {ι : Type*} (A : Finset ι) (a : ι → ℝ)
    (L : ι → EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ) (κ : ι → ℝ) : IsOpen (polyK A a L κ) := by
  have : polyK A a L κ = ⋂ i ∈ A, {v : ℝ × EuclideanSpace ℝ (Fin q) | 0 < a i * v.1 + L i v.2 + κ i} := by
    ext v; simp [polyK]
  rw [this]
  exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (by fun_prop)

theorem convex_polyK {ι : Type*} (A : Finset ι) (a : ι → ℝ)
    (L : ι → EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ) (κ : ι → ℝ) : Convex ℝ (polyK A a L κ) := by
  intro v hv w hw s t hs ht hst i hi
  have h1 := hv i hi
  have h2 := hw i hi
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul, map_add,
    map_smul]
  have : a i * (s * v.1 + t * w.1) + (s * L i v.2 + t * L i w.2) + κ i =
      s * (a i * v.1 + L i v.2 + κ i) + t * (a i * w.1 + L i w.2 + κ i) := by
    linear_combination (-(κ i)) * hst
  rw [this]
  rcases hs.eq_or_lt with rfl | hs'
  · rw [zero_add] at hst; subst hst; simp [h2]
  · exact add_pos_of_pos_of_nonneg (mul_pos hs' h1) (mul_nonneg ht h2.le)

theorem volume_frontSec_lt_top (K : Set (ℝ × EuclideanSpace ℝ (Fin q))) (R c : ℝ) :
    volume (frontSec K R c) < ∞ :=
  (measure_mono fun _ hp => mem_ball_zero_iff.2 hp.1).trans_lt measure_ball_lt_top

theorem volume_backSec_lt_top (K : Set (ℝ × EuclideanSpace ℝ (Fin q))) (R c : ℝ) :
    volume (backSec K R c) < ∞ :=
  (measure_mono fun _ hp => mem_ball_zero_iff.2 hp.1).trans_lt measure_ball_lt_top

theorem lintegral_Icc_eq_ofReal {g : ℝ → ℝ≥0∞} (hg : Continuous fun x => (g x).toReal)
    (hfin : ∀ x, g x ≠ ∞) {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ x in Icc a b, g x = ENNReal.ofReal (∫ x in a..b, (g x).toReal) := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal (hg.continuousOn.integrableOn_Icc)
      (Eventually.of_forall fun x => ENNReal.toReal_nonneg)]
  exact lintegral_congr fun x => (ENNReal.ofReal_toReal (hfin x)).symm

/-! ### The single-crossing lemma -/

/-- **Euclidean single crossing.**  For an open polyhedron `K ⊆ ℝ × ℝ^q` (`q ≥ 1`) containing the
centres `(c, 0)`, `|c| ≤ τ`: if the front section at `-τ` is not larger than the back section, the
same holds at `τ`. -/
theorem frontVol_le_backVol_of_le (hq : 0 < q) {ι : Type*} {A : Finset ι} {a : ι → ℝ}
    {L : ι → EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ} {κ : ι → ℝ} {R τ : ℝ} (hτ : 0 ≤ τ)
    (hcen : ∀ c ∈ Icc (-τ) τ, (c, (0 : EuclideanSpace ℝ (Fin q))) ∈ polyK A a L κ)
    (h : volume (frontSec (polyK A a L κ) R (-τ)) ≤ volume (backSec (polyK A a L κ) R (-τ))) :
    volume (frontSec (polyK A a L κ) R τ) ≤ volume (backSec (polyK A a L κ) R τ) := by
  set K := polyK A a L κ with hKdef
  rcases le_or_gt R 0 with hR | hR
  · have : frontSec K R τ = ∅ := by
      ext p
      simp only [frontSec, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
      intro hp; exact absurd (hp.trans_le hR) (not_lt.2 (norm_nonneg p))
    rw [this, measure_empty]; exact zero_le
  rcases hτ.eq_or_lt with hτ0 | hτ0
  · subst hτ0; simpa using h
  have hKo : IsOpen K := isOpen_polyK A a L κ
  have hKc : Convex ℝ K := convex_polyK A a L κ
  have hKm := hKo.measurableSet
  have hne : K.Nonempty := ⟨_, hcen 0 ⟨by linarith, by linarith⟩⟩
  have hFc := continuous_frontVol hq hne R
  have hBc := continuous_backVol hq hne R
  set vF := fun c => (volume (frontSec K R c)).toReal with hvF
  set vB := fun c => (volume (backSec K R c)).toReal with hvB
  set f := fun c => (ballVol K R c).toReal with hf
  set c₀ := -τ - 1 with hc₀
  have hfeq : ∀ c, c₀ ≤ c → f c = f c₀ + ∫ x in c₀..c, (vF x - vB x) := by
    intro c hc
    have W := ballVol_window hKm hR.le hc
    rw [lintegral_Icc_eq_ofReal hBc (fun x => (volume_backSec_lt_top K R x).ne) hc,
      lintegral_Icc_eq_ofReal hFc (fun x => (volume_frontSec_lt_top K R x).ne) hc] at W
    have W' := congrArg ENNReal.toReal W
    rw [ENNReal.toReal_add (ballVol_lt_top K R c).ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_add (ballVol_lt_top K R c₀).ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hc fun x _ => ENNReal.toReal_nonneg),
      ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hc fun x _ => ENNReal.toReal_nonneg)]
      at W'
    rw [intervalIntegral.integral_sub (hFc.intervalIntegrable _ _) (hBc.intervalIntegrable _ _)]
    simp only [hf, hvF, hvB] at W' ⊢
    linarith
  have hpos : ∀ c ∈ Icc (-τ) τ, 0 < f c := fun c hc =>
    ENNReal.toReal_pos (ballVol_pos hKo hR (hcen c hc)).ne' (ballVol_lt_top K R c).ne
  have hlog : ∀ x ∈ Icc (-τ) τ, ∀ y ∈ Icc (-τ) τ, ∀ l : ℝ, 0 < l → l < 1 →
      f x ^ (1 - l) * f y ^ l ≤ f ((1 - l) * x + l * y) := by
    intro x _ y _ l hl0 hl1
    have := ENNReal.toReal_mono (ballVol_lt_top K R _).ne (ballVol_logConcave hKc hKm R hl0 hl1 x y)
    rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at this
  have key := single_crossing_real hτ0 (by linarith) hFc hBc hfeq hpos hlog
    ((ENNReal.toReal_le_toReal (volume_frontSec_lt_top K R _).ne
      (volume_backSec_lt_top K R _).ne).2 h)
  exact (ENNReal.toReal_le_toReal (volume_frontSec_lt_top K R _).ne
    (volume_backSec_lt_top K R _).ne).1 key

end Waist.CapEuclid
