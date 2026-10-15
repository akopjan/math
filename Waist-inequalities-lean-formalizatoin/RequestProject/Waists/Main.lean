module

public import RequestProject.Waists.EuclideanBall
public import RequestProject.Klartag.Main
public import RequestProject.BallWaist.Statements

/-!
# Waist inequalities: the six theorems of `Challenge.lean`

Each theorem is obtained from the corresponding result proved in the project, by translating the
statement into the common language of `RequestProject/Waists/Defs.lean`.

| theorem | proved in |
|---|---|
| `sphere_waist`      | `Waist.gromov_waist` (`RequestProject/Waist/`) |
| `gauss_waist`       | `Klartag.gaussian_waist` (`RequestProject/Klartag/`) |
| `cube_waist`        | `Klartag.cube_waist` (`RequestProject/Klartag/`) |
| `ball_waist`        | `Waists.ball_waist_of_pos` (`RequestProject/Waists/EuclideanBall.lean`) |
| `sphere_ball_waist` | `BallWaist.waist_spherical_ball` (`RequestProject/BallWaist/`) |
| `hyp_ball_waist`    | `BallWaist.waist_hyperbolic_ball` (`RequestProject/BallWaist/`) |
-/

@[expose] public section

noncomputable section

namespace Waists

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal Pointwise

/-! ### Generalities -/

theorem add_closedBall_eq_nbhd {n : ℕ} (A : Set (E n)) (t : ℝ) :
    A + closedBall 0 t = nbhd dist A t := by
  ext x
  simp only [Set.mem_add, mem_closedBall_zero_iff, nbhd, mem_setOf_eq, dist_eq_norm]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, by simpa using hb⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, x - a, h, by abel⟩

theorem subset_nbhd {X : Type*} {d : X → X → ℝ} (hd : ∀ x, d x x = 0) (A : Set X) {t : ℝ}
    (ht : 0 ≤ t) : A ⊆ nbhd d A t :=
  fun x hx => ⟨x, hx, by rw [hd]; exact ht⟩

/-- In codimension `0` the Minkowski content is at least the measure. -/
theorem le_minkowski_zero {X : Type*} [MeasurableSpace X] (μ : Measure X) {d : X → X → ℝ}
    (hd : ∀ x, d x x = 0) (A : Set X) : μ A ≤ minkowski μ d 0 A := by
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have h1 : volume (closedBall (0 : E 0) t) = 1 := by
    rw [volume_closedBall_E _ ht.le, volume_unitBall_E]; simp
  rw [h1, div_one]
  exact measure_mono (subset_nbhd hd A ht.le)

/-- A nonempty set has Minkowski content `≥ 1` in full codimension. -/
theorem one_le_minkowski_top {n : ℕ} {A : Set (E n)} (hA : A.Nonempty) :
    1 ≤ minkowski volume dist n A := by
  obtain ⟨a, ha⟩ := hA
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have h0 : volume (closedBall (0 : E n) t) ≠ 0 := (measure_closedBall_pos _ _ ht).ne'
  have h1 : volume (closedBall (0 : E n) t) ≠ ⊤ := measure_closedBall_lt_top.ne
  rw [ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl h1), one_mul]
  calc volume (closedBall (0 : E n) t) = volume (closedBall a t) := by
        rw [volume_closedBall_E _ ht.le, volume_closedBall_E _ ht.le]
    _ ≤ _ := measure_mono fun x (hx : x ∈ closedBall a t) =>
        (⟨a, ha, mem_closedBall.1 hx⟩ : x ∈ nbhd dist A t)

/-- The Minkowski content of `Akopyan–Karasev` (normalized by `v_{n-j} t^{n-j}`). -/
theorem minkowski_eq_lowerMink {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (d : X → X → ℝ) {n j k : ℕ} (h : n - j = k) (A : Set X) :
    BallWaist.lowerMink μ d n j A = minkowski μ d k A := by
  subst h
  refine liminf_congr ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [BallWaist.minkRatio, volume_closedBall_E _ ht.le, BallWaist.unitBallVol,
    ENNReal.ofReal_pow ht.le, mul_comm]
  rfl

/-- Changing the target dimension along an equality. -/
theorem exists_fibre_cast {X : Type*} [TopologicalSpace X] {j k : ℕ} (h : j = k) (s : Set X)
    (P : Set X → Prop) (H : ∀ g : X → E j, ContinuousOn g s → ∃ y, P (s ∩ g ⁻¹' {y}))
    (f : X → E k) (hf : ContinuousOn f s) : ∃ y, P (s ∩ f ⁻¹' {y}) := by
  subst h; exact H f hf

/-! ### The sphere and the Gaussian space -/

theorem sphere_waist {n k : ℕ} (hk : k ≤ n) (f : S n → E k) (hf : Continuous f) :
    ∃ y, ∀ t > 0, sphereVol n (nbhd angle (equator n k) t) ≤ sphereVol n (nbhd angle (f ⁻¹' {y}) t) :=
  Waist.gromov_waist hk ⟨f, hf⟩

theorem gauss_univ (n : ℕ) : gauss n univ = 1 :=
  measure_univ (μ := Klartag.gaussMeasure n)

theorem gauss_waist {n k : ℕ} (hk : k ≤ n) (f : E n → E k) (hf : Continuous f) :
    ∃ y, ∀ t > 0, gauss k (closedBall 0 t) ≤ gauss n (nbhd dist (f ⁻¹' {y}) t) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine ⟨0, fun t ht => ?_⟩
    have : f ⁻¹' {0} = univ := eq_univ_of_forall fun x => Subsingleton.elim _ _
    rw [this, eq_univ_of_univ_subset (subset_nbhd (fun x => dist_self x) univ ht.le), gauss_univ]
    exact (measure_mono (subset_univ _)).trans_eq (gauss_univ 0)
  obtain ⟨y, hy⟩ := Klartag.gaussian_waist hk0 hk f hf
  have hg : ∀ m, gauss m = Klartag.gaussMeasure m := fun _ => rfl
  exact ⟨y, fun t ht => by simpa [hg, add_closedBall_eq_nbhd] using hy t ht⟩

/-! ### The cube -/

theorem volume_cube (n : ℕ) : volume (cube n) = 1 := by
  have hpre : WithLp.toLp 2 ⁻¹' cube n = Set.pi univ fun _ => Ioo (0 : ℝ) 1 := by
    ext x; simp [cube]
  have hm : MeasurableSet (cube n) := by
    have : cube n = ⋂ i, (fun x : E n => x i) ⁻¹' Ioo 0 1 := by ext; simp [cube]
    rw [this]
    exact (isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)).measurableSet
  rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage hm.nullMeasurableSet, hpre,
    volume_pi_pi]
  simp

theorem cube_waist {n k : ℕ} (hk : k ≤ n) (f : E n → E k) (hf : ContinuousOn f (cube n)) :
    ∃ y, 1 ≤ minkowski volume dist k (cube n ∩ f ⁻¹' {y}) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine ⟨0, ?_⟩
    have : f ⁻¹' {0} = univ := eq_univ_of_forall fun x => Subsingleton.elim _ _
    rw [this, inter_univ, ← volume_cube n]
    exact le_minkowski_zero _ (fun x => dist_self x) _
  obtain ⟨y, hy⟩ := Klartag.cube_waist hk0 hk ((cube n).domRestrict f)
    (continuousOn_iff_continuous_domRestrict.1 hf)
  refine ⟨y, ?_⟩
  have hy' : 1 ≤ Klartag.lowerMinkowski k (cube n ∩ f ⁻¹' {y}) := by
    convert hy using 2
    ext x
    constructor
    · rintro ⟨h, e⟩; exact ⟨⟨x, h⟩, e, rfl⟩
    · rintro ⟨⟨x, h⟩, e, rfl⟩; exact ⟨h, e⟩
  simpa [Klartag.lowerMinkowski, minkowski, add_closedBall_eq_nbhd] using hy'

/-! ### The Euclidean ball -/

theorem ball_waist {n k : ℕ} (hk : k ≤ n) (c : E n) (R : ℝ) (f : E n → E k)
    (hf : ContinuousOn f (closedBall c R)) :
    ∃ y, volume (closedBall (0 : E (n - k)) R) ≤ minkowski volume dist k (closedBall c R ∩ f ⁻¹' {y}) := by
  rcases lt_trichotomy R 0 with hR | rfl | hR
  · exact ⟨0, by simp [closedBall_eq_empty.2 hR]⟩
  · rcases Nat.eq_zero_or_pos (n - k) with h0 | h0
    · obtain rfl : k = n := by omega
      refine ⟨f c, le_trans ?_ (one_le_minkowski_top ⟨c, mem_closedBall_self le_rfl, rfl⟩)⟩
      rw [volume_closedBall_E _ le_rfl, h0, volume_unitBall_E]; simp
    · refine ⟨0, ?_⟩
      rw [volume_closedBall_E _ le_rfl, zero_pow h0.ne', ENNReal.ofReal_zero, zero_mul]
      exact zero_le
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine ⟨0, ?_⟩
    have : f ⁻¹' {0} = univ := eq_univ_of_forall fun x => Subsingleton.elim _ _
    rw [this, inter_univ, Nat.sub_zero, volume_closedBall_E _ hR.le, ← volume_closedBall_E c hR.le]
    exact le_minkowski_zero _ (fun x => dist_self x) _
  exact ball_waist_of_pos hk0 hk c hR f hf

/-! ### The spherical ball -/

theorem sphereVol_cap_eq {m : ℕ} (c c' : S m) (R : ℝ) :
    sphereVol m (cap c R) = sphereVol m (cap c' R) := by
  show Waist.sphereMeasure m _ = Waist.sphereMeasure m _
  obtain ⟨T, hT⟩ := Waist.exists_rot c' c
  have hpre : Waist.rotSph T ⁻¹' cap c R = cap c' R := by
    ext x
    simp only [mem_preimage, cap, mem_setOf_eq]
    change Waist.geoDist _ c ≤ R ↔ Waist.geoDist x c' ≤ R
    rw [← hT, Waist.geoDist_rotSph]
  rw [← hpre]
  exact (Waist.sphereMeasure_preimage_rot T
    (BallWaist.SphMap.isClosed_capClosed c R).measurableSet).symm

/-- A closed cap and the open cap of the same radius have the same volume. -/
theorem sphereVol_cap_eq_capOpen {m : ℕ} (hm : 0 < m) (R : ℝ) :
    sphereVol m (cap (BallWaist.pole m) R) =
      Waist.sphereMeasure m (BallWaist.capOpen (BallWaist.pole m) R) := by
  show Waist.sphereMeasure m _ = _
  have hdiff : cap (BallWaist.pole m) R ⊆
      BallWaist.capOpen (BallWaist.pole m) R ∪ BallWaist.d0 ⁻¹' {R} := by
    intro x (hx : Waist.geoDist x _ ≤ R)
    rcases hx.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hnull : Waist.sphereMeasure m (BallWaist.d0 ⁻¹' {R}) = 0 := by
    have hmeas : MeasurableSet (BallWaist.d0 (n := m) ⁻¹' {R}) :=
      BallWaist.measurable_d0 (measurableSet_singleton R)
    rw [← lintegral_indicator_one hmeas]
    have : ∀ x : Waist.Sph m, (BallWaist.d0 ⁻¹' {R}).indicator (1 : Waist.Sph m → ℝ≥0∞) x =
        ({R} : Set ℝ).indicator 1 (BallWaist.d0 x) := fun x => rfl
    simp_rw [this]
    rw [BallWaist.lintegral_radial hm _ (measurable_one.indicator (measurableSet_singleton R))]
    have h0 : ∫⁻ t in Ioo 0 Real.pi, ({R} : Set ℝ).indicator 1 t *
        ENNReal.ofReal (Real.sin t ^ (m - 1)) = 0 := by
      have : ∀ t, ({R} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) t * ENNReal.ofReal (Real.sin t ^ (m - 1)) =
          ({R} : Set ℝ).indicator (fun t => ENNReal.ofReal (Real.sin t ^ (m - 1))) t := by
        intro t; by_cases h : t ∈ ({R} : Set ℝ) <;> simp [h]
      simp_rw [this]
      refine le_antisymm ((setLIntegral_le_lintegral _ _).trans_eq ?_) zero_le
      rw [lintegral_indicator (measurableSet_singleton R),
        setLIntegral_measure_zero _ _ Real.volume_singleton]
    rw [h0, mul_zero]
  refine le_antisymm ?_ (measure_mono fun x (hx : _ < R) => (le_of_lt hx : _ ≤ R))
  exact (measure_mono hdiff).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))

theorem sphere_ball_waist {n k : ℕ} (hk : k < n) (c : S n) (c' : S (n - k)) {R : ℝ} (hR : R < Real.pi)
    (f : S n → E k) (hf : ContinuousOn f (cap c R)) :
    ∃ y, sphereVol (n - k) (cap c' R) ≤ minkowski (sphereVol n) angle k (cap c R ∩ f ⁻¹' {y}) := by
  rw [sphereVol_cap_eq c' (BallWaist.pole _), sphereVol_cap_eq_capOpen (by omega)]
  refine exists_fibre_cast (by omega : n - (n - k) = k) (cap c R)
    (fun A => Waist.sphereMeasure (n - k) (BallWaist.capOpen (BallWaist.pole (n - k)) R) ≤
      minkowski (sphereVol n) angle k A) (fun g hg => ?_) f hf
  obtain ⟨y, hy⟩ := BallWaist.waist_spherical_ball (by omega : 0 < n - k) (Nat.sub_le n k) c hR g hg
  exact ⟨y, hy.trans_eq (minkowski_eq_lowerMink _ _ (by omega) _)⟩

/-! ### The hyperbolic ball -/

theorem hypVol_hypBall_eq {m : ℕ} (hm : 0 < m) (R : ℝ) :
    hypVol m (hypBall m R) = BallWaist.hypVolume m (BallWaist.hypBall m R) := by
  change BallWaist.hypVolume m (BallWaist.hypClosedBall m R) = _
  haveI : Nontrivial (E m) := by
    haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    infer_instance
  rw [BallWaist.HypMap.hypClosedBall_eq, BallWaist.HypMap.hypBall_eq]
  have hac : BallWaist.hypVolume m ≪ volume :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  refine le_antisymm ?_ (measure_mono ball_subset_closedBall)
  calc BallWaist.hypVolume m (closedBall 0 (BallWaist.HypMap.sig R))
      ≤ BallWaist.hypVolume m (ball 0 (BallWaist.HypMap.sig R) ∪
          sphere 0 (BallWaist.HypMap.sig R)) := by
        refine measure_mono fun x hx => ?_
        rcases (mem_closedBall.1 hx).lt_or_eq with h | h
        · exact Or.inl h
        · exact Or.inr h
    _ ≤ _ := (measure_union_le _ _).trans (by rw [hac (Measure.addHaar_sphere _ _ _), add_zero])

theorem hyp_ball_waist {n k : ℕ} (hk : k < n) (R : ℝ) (f : E n → E k) (hf : ContinuousOn f (hypBall n R)) :
    ∃ y, hypVol (n - k) (hypBall (n - k) R) ≤ minkowski (hypVol n) hypDist k (hypBall n R ∩ f ⁻¹' {y}) := by
  rw [hypVol_hypBall_eq (by omega)]
  refine exists_fibre_cast (by omega : n - (n - k) = k) (hypBall n R)
    (fun A => BallWaist.hypVolume (n - k) (BallWaist.hypBall (n - k) R) ≤
      minkowski (hypVol n) hypDist k A) (fun g hg => ?_) f hf
  obtain ⟨y, hy⟩ := BallWaist.waist_hyperbolic_ball (by omega : 0 < n - k) (Nat.sub_le n k) R g hg
  exact ⟨y, hy.trans_eq (minkowski_eq_lowerMink _ _ (by omega) _)⟩

end Waists
