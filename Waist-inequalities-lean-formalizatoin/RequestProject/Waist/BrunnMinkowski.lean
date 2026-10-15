module

public import Mathlib

/-!
# One-dimensional Brunn–Minkowski and Prékopa–Leindler inequalities

Infrastructure towards Brunn's concavity principle (used in the analytic step of the waist
argument: the density of a thin convex piece is a power of a concave function).

* `volume_add_le_of_isCompact`, `volume_add_le`: `|A| + |B| ≤ |A + B|` for nonempty
  (compact, resp. measurable) subsets of `ℝ`.
* `prekopa_leindler_one`: if `f, g, h ≥ 0` are measurable on `ℝ`, `0 < λ < 1` and
  `f(x)^{1-λ} g(y)^λ ≤ h((1-λ)x + λy)` for all `x, y`, then
  `(∫f)^{1-λ} (∫g)^λ ≤ ∫h`; `prekopa_leindler_one_ennreal` is the version for
  `ℝ≥0∞`-valued functions.
* `prekopa_leindler_pi`: the same inequality on `ℝⁿ = Fin n → ℝ` (induction on `n` via Fubini).
* `brunn_minkowski_mul_pi`: `|A|^{1-λ} |B|^λ ≤ |(1-λ)A + λB|` for measurable `A, B ⊆ ℝⁿ`.

The proof of Prékopa–Leindler: normalise `sup f = sup g = 1`, compare the super-level sets
with the one-dimensional Brunn–Minkowski inequality, integrate over the levels (layer cake)
and conclude with the weighted AM–GM inequality; the general case follows by scaling and
truncation (monotone convergence).
-/

@[expose] public section

open MeasureTheory Set
open scoped Pointwise ENNReal

namespace Waist

/-- One-dimensional Brunn–Minkowski for nonempty compact sets. -/
theorem volume_add_le_of_isCompact {K L : Set ℝ} (hK : IsCompact K) (hL : IsCompact L)
    (hK0 : K.Nonempty) (hL0 : L.Nonempty) : volume K + volume L ≤ volume (K + L) := by
  set a := sSup K
  set b := sInf L
  have ha : a ∈ K := hK.sSup_mem hK0
  have hb : b ∈ L := hL.sInf_mem hL0
  have haK : ∀ x ∈ K, x ≤ a := fun x hx => le_csSup hK.bddAbove hx
  have hbL : ∀ y ∈ L, b ≤ y := fun y hy => csInf_le hL.bddBelow hy
  have h1 : (fun y => a + y) '' L ⊆ K + L := by
    rintro _ ⟨y, hy, rfl⟩; exact Set.add_mem_add ha hy
  have h2 : (fun x => x + b) '' K ⊆ K + L := by
    rintro _ ⟨x, hx, rfl⟩; exact Set.add_mem_add hx hb
  have hinter : (fun x => x + b) '' K ∩ (fun y => a + y) '' L ⊆ {a + b} := by
    rintro z ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
    have := haK x hx
    have := hbL y hy
    simp only [mem_singleton_iff]
    linarith
  have hmL : MeasurableSet ((fun y => a + y) '' L) :=
    (hL.image (continuous_const.add continuous_id)).isClosed.measurableSet
  have hvolL : volume ((fun y => a + y) '' L) = volume L := by
    simp [Set.image_add_left, measure_preimage_add]
  have hvolK : volume ((fun x => x + b) '' K) = volume K := by
    simp [Set.image_add_right, measure_preimage_add_right]
  have hnull : volume ((fun x => x + b) '' K ∩ (fun y => a + y) '' L) = 0 :=
    measure_mono_null hinter (measure_singleton _)
  calc volume K + volume L
      = volume ((fun x => x + b) '' K) + volume ((fun y => a + y) '' L) := by rw [hvolK, hvolL]
    _ = volume ((fun x => x + b) '' K ∪ (fun y => a + y) '' L) +
          volume ((fun x => x + b) '' K ∩ (fun y => a + y) '' L) :=
        (measure_union_add_inter _ hmL).symm
    _ = volume ((fun x => x + b) '' K ∪ (fun y => a + y) '' L) := by rw [hnull, add_zero]
    _ ≤ volume (K + L) := measure_mono (union_subset h2 h1)

/-- One-dimensional Brunn–Minkowski inequality for nonempty measurable sets (the sum set need
not be measurable; its outer measure is used). -/
theorem volume_add_le {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : A.Nonempty) (hB0 : B.Nonempty) : volume A + volume B ≤ volume (A + B) := by
  obtain ⟨a0, ha0⟩ := hA0
  obtain ⟨b0, hb0⟩ := hB0
  have key : ∀ K, K ⊆ A → IsCompact K → ∀ L, L ⊆ B → IsCompact L →
      volume K + volume L ≤ volume (A + B) := by
    intro K hKA hK L hLB hL
    calc volume K + volume L ≤ volume (insert a0 K) + volume (insert b0 L) :=
          add_le_add (measure_mono (subset_insert _ _)) (measure_mono (subset_insert _ _))
      _ ≤ volume (insert a0 K + insert b0 L) :=
          volume_add_le_of_isCompact (hK.insert a0) (hL.insert b0) (insert_nonempty _ _)
            (insert_nonempty _ _)
      _ ≤ volume (A + B) := measure_mono (Set.add_subset_add (insert_subset ha0 hKA)
          (insert_subset hb0 hLB))
  have e : ∀ {C : Set ℝ}, MeasurableSet C →
      volume C = ⨆ K : {K : Set ℝ // K ⊆ C ∧ IsCompact K}, volume K.1 := by
    intro C hC
    rw [hC.measure_eq_iSup_isCompact, iSup_subtype]
    simp_rw [iSup_and]
  haveI : ∀ C : Set ℝ, Nonempty {K : Set ℝ // K ⊆ C ∧ IsCompact K} :=
    fun C => ⟨⟨∅, empty_subset _, isCompact_empty⟩⟩
  rw [e hA, e hB]
  exact ENNReal.iSup_add_iSup_le fun K L => key K.1 K.2.1 K.2.2 L.1 L.2.1 L.2.2

theorem pl_level_subset {f g h : ℝ → ℝ} {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (H : ∀ x y, f x ^ (1 - l) * g y ^ l ≤ h ((1 - l) * x + l * y)) {t : ℝ} (ht : 0 < t) :
    (1 - l) • {x | t < f x} + l • {y | t < g y} ⊆ {z | t < h z} := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  simp only [mem_setOf_eq, smul_eq_mul] at hx hy ⊢
  refine lt_of_lt_of_le ?_ (H x y)
  calc t = t ^ (1 - l) * t ^ l := by rw [← Real.rpow_add ht]; simp
    _ < f x ^ (1 - l) * g y ^ l :=
      mul_lt_mul'' (Real.rpow_lt_rpow ht.le hx (by linarith))
        (Real.rpow_lt_rpow ht.le hy hl0) (by positivity) (by positivity)

theorem pl_level_measure {f g h : ℝ → ℝ} {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hf : Measurable f) (hg : Measurable g)
    (H : ∀ x y, f x ^ (1 - l) * g y ^ l ≤ h ((1 - l) * x + l * y)) {t : ℝ} (ht : 0 < t)
    (hft : ∃ x, t < f x) (hgt : ∃ y, t < g y) :
    ENNReal.ofReal (1 - l) * volume {x | t < f x} + ENNReal.ofReal l * volume {y | t < g y}
      ≤ volume {z | t < h z} := by
  have hA : MeasurableSet {x | t < f x} := measurableSet_lt measurable_const hf
  have hB : MeasurableSet {y | t < g y} := measurableSet_lt measurable_const hg
  have h1 : (1 - l) ≠ 0 := by linarith
  have h2 : l ≠ 0 := hl0.ne'
  calc ENNReal.ofReal (1 - l) * volume {x | t < f x} + ENNReal.ofReal l * volume {y | t < g y}
      = volume ((1 - l) • {x | t < f x}) + volume (l • {y | t < g y}) := by
        rw [Measure.addHaar_smul, Measure.addHaar_smul]
        simp [abs_of_pos hl0, abs_of_pos (show 0 < 1 - l by linarith)]
    _ ≤ volume ((1 - l) • {x | t < f x} + l • {y | t < g y}) :=
        volume_add_le (hA.const_smul₀ _) (hB.const_smul₀ _)
          (hft.elim fun x hx => ⟨_, smul_mem_smul_set (a := 1 - l) (show x ∈ {x | t < f x} from hx)⟩)
          (hgt.elim fun y hy => ⟨_, smul_mem_smul_set (a := l) (show y ∈ {y | t < g y} from hy)⟩)
    _ ≤ volume {z | t < h z} := measure_mono (pl_level_subset hl0 hl1 H ht)

/-- Weighted AM–GM in `ℝ≥0∞`. -/
theorem ennreal_geom_le_arith {a b : ℝ≥0∞} {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    a ^ (1 - l) * b ^ l ≤ ENNReal.ofReal (1 - l) * a + ENNReal.ofReal l * b := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · rw [ENNReal.mul_top (by simp; linarith)]; simp
  rcases eq_or_ne b ⊤ with rfl | hb
  · rw [ENNReal.mul_top (by simpa using hl0)]; simp
  lift a to NNReal using ha
  lift b to NNReal using hb
  have key := NNReal.geom_mean_le_arith_mean2_weighted (1 - l).toNNReal l.toNNReal a b
    (by rw [← Real.toNNReal_add (by linarith) hl0.le]; simp)
  rw [Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ hl0.le] at key
  rw [← ENNReal.coe_rpow_of_nonneg _ (by linarith), ← ENNReal.coe_rpow_of_nonneg _ hl0.le]
  refine (ENNReal.coe_le_coe.mpr key).trans (le_of_eq ?_)
  push_cast
  rfl

theorem antitone_volume_lt {f : ℝ → ℝ} : Antitone fun t : ℝ => volume {x | t < f x} :=
  fun _ _ hst => measure_mono fun _ hx => lt_of_le_of_lt hst hx

theorem lintegral_ofReal_eq_Ioo {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (f x) = ∫⁻ t in Ioo 0 1, volume {x | t < f x} := by
  rw [lintegral_eq_lintegral_meas_lt volume (ae_of_all _ hf0) hf.aemeasurable]
  refine le_antisymm ?_ (lintegral_mono_set Ioo_subset_Ioi_self)
  have hsub : Ioi (0 : ℝ) ⊆ Ioo 0 1 ∪ Ici 1 := fun t ht => by
    rcases lt_or_ge t 1 with h | h
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr h
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
  have : ∫⁻ t in Ici (1 : ℝ), volume {x | t < f x} = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ici (g := fun _ => 0) (fun t ht => ?_)]
    · simp
    · have : {x | t < f x} = ∅ := by
        ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
        exact (hf1 x).trans ht
      simp [this]
  rw [this, add_zero]

theorem prekopa_leindler_normalized {f g h : ℝ → ℝ} {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x)
    (hf1 : ∀ x, f x ≤ 1) (hg1 : ∀ x, g x ≤ 1)
    (hfs : ∀ t < 1, ∃ x, t < f x) (hgs : ∀ t < 1, ∃ y, t < g y)
    (H : ∀ x y, f x ^ (1 - l) * g y ^ l ≤ h ((1 - l) * x + l * y)) :
    ENNReal.ofReal (1 - l) * (∫⁻ x, ENNReal.ofReal (f x))
      + ENNReal.ofReal l * (∫⁻ x, ENNReal.ofReal (g x)) ≤ ∫⁻ x, ENNReal.ofReal (h x) := by
  rw [lintegral_ofReal_eq_Ioo hf hf0 hf1, lintegral_ofReal_eq_Ioo hg hg0 hg1,
    lintegral_eq_lintegral_meas_lt volume (ae_of_all _ hh0) hh.aemeasurable,
    ← lintegral_const_mul _ antitone_volume_lt.measurable,
    ← lintegral_const_mul _ antitone_volume_lt.measurable,
    ← lintegral_add_left (antitone_volume_lt.measurable.const_mul _)]
  refine le_trans ?_ (lintegral_mono_set (Ioo_subset_Ioi_self : Ioo (0 : ℝ) 1 ⊆ Ioi 0))
  refine setLIntegral_mono antitone_volume_lt.measurable fun t ht => ?_
  exact pl_level_measure hl0 hl1 hf hg H ht.1 (hfs t ht.2) (hgs t ht.2)

theorem prekopa_leindler_normalized' {f g h : ℝ → ℝ} {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x)
    (hf1 : ∀ x, f x ≤ 1) (hg1 : ∀ x, g x ≤ 1)
    (hfs : ∀ t < 1, ∃ x, t < f x) (hgs : ∀ t < 1, ∃ y, t < g y)
    (H : ∀ x y, f x ^ (1 - l) * g y ^ l ≤ h ((1 - l) * x + l * y)) :
    (∫⁻ x, ENNReal.ofReal (f x)) ^ (1 - l) * (∫⁻ x, ENNReal.ofReal (g x)) ^ l
      ≤ ∫⁻ x, ENNReal.ofReal (h x) :=
  (ennreal_geom_le_arith hl0 hl1).trans
    (prekopa_leindler_normalized hl0 hl1 hf hg hh hf0 hg0 hh0 hf1 hg1 hfs hgs H)

theorem lintegral_ofReal_div {f : ℝ → ℝ} (hf : Measurable f) {c : ℝ} (hc : 0 < c) :
    ∫⁻ x, ENNReal.ofReal (f x / c) = ENNReal.ofReal c⁻¹ * ∫⁻ x, ENNReal.ofReal (f x) := by
  rw [← lintegral_const_mul _ hf.ennreal_ofReal]
  congr 1; ext x
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), div_eq_mul_inv, mul_comm]

theorem lintegral_ofReal_eq_zero_of_sSup {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hfb : BddAbove (range f)) (hM : sSup (range f) ≤ 0) : ∫⁻ x, ENNReal.ofReal (f x) = 0 := by
  have : ∀ x, f x = 0 := fun x =>
    le_antisymm ((le_csSup hfb (mem_range_self x)).trans hM) (hf0 x)
  simp [this]

theorem prekopa_leindler_bounded {f g h : ℝ → ℝ} {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x)
    (hfb : BddAbove (range f)) (hgb : BddAbove (range g))
    (H : ∀ x y, f x ^ (1 - l) * g y ^ l ≤ h ((1 - l) * x + l * y)) :
    (∫⁻ x, ENNReal.ofReal (f x)) ^ (1 - l) * (∫⁻ x, ENNReal.ofReal (g x)) ^ l
      ≤ ∫⁻ x, ENNReal.ofReal (h x) := by
  have hl1' : 0 < 1 - l := by linarith
  set M := sSup (range f)
  set N := sSup (range g)
  rcases le_or_gt M 0 with hM | hM
  · rw [lintegral_ofReal_eq_zero_of_sSup hf0 hfb hM, ENNReal.zero_rpow_of_pos hl1']; simp
  rcases le_or_gt N 0 with hN | hN
  · rw [lintegral_ofReal_eq_zero_of_sSup hg0 hgb hN, ENNReal.zero_rpow_of_pos hl0]; simp
  set c := M ^ (1 - l) * N ^ l
  have hc : 0 < c := by positivity
  have key := prekopa_leindler_normalized' (f := fun x => f x / M) (g := fun x => g x / N)
    (h := fun x => h x / c) hl0 hl1 (hf.div_const _) (hg.div_const _) (hh.div_const _)
    (fun x => div_nonneg (hf0 x) hM.le) (fun x => div_nonneg (hg0 x) hN.le)
    (fun x => div_nonneg (hh0 x) hc.le)
    (fun x => (div_le_one hM).2 (le_csSup hfb (mem_range_self x)))
    (fun x => (div_le_one hN).2 (le_csSup hgb (mem_range_self x)))
    (fun t ht => by
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (range_nonempty f)
        (show t * M < M by nlinarith)
      exact ⟨x, (lt_div_iff₀ hM).2 hx⟩)
    (fun t ht => by
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (range_nonempty g)
        (show t * N < N by nlinarith)
      exact ⟨x, (lt_div_iff₀ hN).2 hx⟩)
    (fun x y => by
      rw [Real.div_rpow (hf0 x) hM.le, Real.div_rpow (hg0 y) hN.le, div_mul_div_comm]
      exact div_le_div_of_nonneg_right (H x y) hc.le)
  rw [lintegral_ofReal_div hf hM, lintegral_ofReal_div hg hN, lintegral_ofReal_div hh hc,
    ENNReal.mul_rpow_of_nonneg _ _ hl1'.le, ENNReal.mul_rpow_of_nonneg _ _ hl0.le] at key
  have hce : ENNReal.ofReal c⁻¹ = ENNReal.ofReal M⁻¹ ^ (1 - l) * ENNReal.ofReal N⁻¹ ^ l := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hl1'.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hl0.le, ← ENNReal.ofReal_mul (by positivity),
      Real.inv_rpow hM.le, Real.inv_rpow hN.le, mul_inv]
  rw [hce, mul_mul_mul_comm] at key
  have h0 : ENNReal.ofReal M⁻¹ ^ (1 - l) * ENNReal.ofReal N⁻¹ ^ l ≠ 0 := by
    apply mul_ne_zero <;> apply ne_of_gt <;> apply ENNReal.rpow_pos <;> simp [hM, hN]
  have ht : ENNReal.ofReal M⁻¹ ^ (1 - l) * ENNReal.ofReal N⁻¹ ^ l ≠ ⊤ := by
    apply ENNReal.mul_ne_top <;> apply ENNReal.rpow_ne_top_of_nonneg (by linarith) <;> simp
  exact (ENNReal.mul_le_mul_iff_right h0 ht).1 key

theorem lintegral_ofReal_min_iSup {f : ℝ → ℝ} (hf : Measurable f) :
    ∫⁻ x, ENNReal.ofReal (f x) = ⨆ n : ℕ, ∫⁻ x, ENNReal.ofReal (min (f x) n) := by
  rw [← lintegral_iSup (fun n => (hf.min measurable_const).ennreal_ofReal)]
  · congr 1; ext x
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨n, hn⟩ := exists_nat_ge (f x)
    exact le_iSup_of_le n (by rw [min_eq_left hn])
  · intro n m hnm x
    exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hnm))

/-- **Prékopa–Leindler inequality** on the real line. -/
theorem prekopa_leindler_one {f g h : ℝ → ℝ} {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x)
    (H : ∀ x y, f x ^ (1 - l) * g y ^ l ≤ h ((1 - l) * x + l * y)) :
    (∫⁻ x, ENNReal.ofReal (f x)) ^ (1 - l) * (∫⁻ x, ENNReal.ofReal (g x)) ^ l
      ≤ ∫⁻ x, ENNReal.ofReal (h x) := by
  have hl1' : 0 < 1 - l := by linarith
  rw [lintegral_ofReal_min_iSup hf, lintegral_ofReal_min_iSup hg]
  have e1 := (ENNReal.orderIsoRpow (1 - l) hl1').map_iSup
    (fun n : ℕ => ∫⁻ x, ENNReal.ofReal (min (f x) n))
  have e2 := (ENNReal.orderIsoRpow l hl0).map_iSup
    (fun n : ℕ => ∫⁻ x, ENNReal.ofReal (min (g x) n))
  simp only [ENNReal.orderIsoRpow_apply] at e1 e2
  rw [e1, e2, ENNReal.iSup_mul]
  refine iSup_le fun n => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun m => ?_
  refine prekopa_leindler_bounded hl0 hl1 (hf.min measurable_const) (hg.min measurable_const) hh
    (fun x => le_min (hf0 x) (Nat.cast_nonneg _)) (fun x => le_min (hg0 x) (Nat.cast_nonneg _))
    hh0 ⟨n, by rintro _ ⟨x, rfl⟩; exact min_le_right _ _⟩
    ⟨m, by rintro _ ⟨x, rfl⟩; exact min_le_right _ _⟩ fun x y => le_trans ?_ (H x y)
  exact mul_le_mul
    (Real.rpow_le_rpow (le_min (hf0 x) (Nat.cast_nonneg _)) (min_le_left _ _) hl1'.le)
    (Real.rpow_le_rpow (le_min (hg0 y) (Nat.cast_nonneg _)) (min_le_left _ _) hl0.le)
    (Real.rpow_nonneg (le_min (hg0 y) (Nat.cast_nonneg _)) _) (Real.rpow_nonneg (hf0 x) _)

theorem lintegral_min_natCast_iSup {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂μ = ⨆ n : ℕ, ∫⁻ x, min (F x) n ∂μ := by
  rw [← lintegral_iSup (fun n => hF.min measurable_const)]
  · congr 1; ext x
    rw [← inf_iSup_eq, ENNReal.iSup_natCast]; simp
  · intro n m hnm x
    exact min_le_min_left _ (by exact_mod_cast hnm)

theorem prekopa_leindler_one_ennreal {F G K : ℝ → ℝ≥0∞} {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hF : Measurable F) (hG : Measurable G) (hK : Measurable K)
    (H : ∀ x y, F x ^ (1 - l) * G y ^ l ≤ K ((1 - l) * x + l * y)) :
    (∫⁻ x, F x) ^ (1 - l) * (∫⁻ x, G x) ^ l ≤ ∫⁻ x, K x := by
  have hl1' : 0 < 1 - l := by linarith
  rw [lintegral_min_natCast_iSup hF, lintegral_min_natCast_iSup hG]
  have e1 := (ENNReal.orderIsoRpow (1 - l) hl1').map_iSup
    (fun n : ℕ => ∫⁻ x, min (F x) n)
  have e2 := (ENNReal.orderIsoRpow l hl0).map_iSup
    (fun n : ℕ => ∫⁻ x, min (G x) n)
  simp only [ENNReal.orderIsoRpow_apply] at e1 e2
  rw [e1, e2, ENNReal.iSup_mul]
  refine iSup_le fun n => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun m => ?_
  set N : ℕ := n + m + 1
  have fin : ∀ (a : ℝ≥0∞) (k : ℕ), min a k ≠ ⊤ := fun a k =>
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top k) (min_le_right _ _)
  have key := prekopa_leindler_one (f := fun x => (min (F x) n).toReal)
    (g := fun y => (min (G y) m).toReal) (h := fun z => (min (K z) N).toReal) hl0 hl1
    (hF.min measurable_const).ennreal_toReal (hG.min measurable_const).ennreal_toReal
    (hK.min measurable_const).ennreal_toReal (fun _ => ENNReal.toReal_nonneg)
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg) (fun x y => by
      rw [ENNReal.toReal_rpow, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
      refine ENNReal.toReal_mono (fin _ _) (le_min ?_ ?_)
      · exact (mul_le_mul' (ENNReal.rpow_le_rpow (min_le_left _ _) hl1'.le)
          (ENNReal.rpow_le_rpow (min_le_left _ _) hl0.le)).trans (H x y)
      · calc min (F x) n ^ (1 - l) * min (G y) m ^ l ≤ (N : ℝ≥0∞) ^ (1 - l) * (N : ℝ≥0∞) ^ l :=
              mul_le_mul' (ENNReal.rpow_le_rpow ((min_le_right _ _).trans
                (by simp only [N]; exact_mod_cast (by omega : n ≤ n + m + 1))) hl1'.le)
                (ENNReal.rpow_le_rpow ((min_le_right _ _).trans
                (by simp only [N]; exact_mod_cast (by omega : m ≤ n + m + 1))) hl0.le)
          _ = N := by
              rw [← ENNReal.rpow_add _ _ (by simp [N]) (ENNReal.natCast_ne_top _)]
              simp)
  simp only [ENNReal.ofReal_toReal (fin _ _)] at key
  exact key.trans (lintegral_mono fun z => min_le_left _ _)

theorem piFinSuccAbove_symm_comb {n : ℕ} (l : ℝ) (a b : ℝ) (v w : Fin n → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
        ((1 - l) * a + l * b, (1 - l) • v + l • w) =
      (1 - l) • (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (a, v) +
        l • (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (b, w) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

/-- **Prékopa–Leindler inequality** on `ℝⁿ` (for `ℝ≥0∞`-valued functions). -/
theorem prekopa_leindler_pi {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) : ∀ (n : ℕ)
    {f g h : (Fin n → ℝ) → ℝ≥0∞}, Measurable f → Measurable g → Measurable h →
    (∀ x y, f x ^ (1 - l) * g y ^ l ≤ h ((1 - l) • x + l • y)) →
    (∫⁻ x, f x) ^ (1 - l) * (∫⁻ x, g x) ^ l ≤ ∫⁻ x, h x
  | 0, f, g, h, _, _, _, H => by
    rw [volume_pi, Measure.pi_of_empty, lintegral_dirac, lintegral_dirac, lintegral_dirac]
    convert H isEmptyElim isEmptyElim using 2
  | n + 1, f, g, h, hf, hg, hh, H => by
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have red : ∀ {k : (Fin (n + 1) → ℝ) → ℝ≥0∞}, Measurable k →
        ∫⁻ x, k x = ∫⁻ a : ℝ, ∫⁻ v : Fin n → ℝ, k (e.symm (a, v)) := by
      intro k hk
      rw [← hp.lintegral_comp hk]
      exact lintegral_prod _ (hk.comp e.symm.measurable).aemeasurable
    rw [red hf, red hg, red hh]
    refine prekopa_leindler_one_ennreal hl0 hl1 ?_ ?_ ?_ fun a b => ?_
    · exact (hf.comp e.symm.measurable).lintegral_prod_right'
    · exact (hg.comp e.symm.measurable).lintegral_prod_right'
    · exact (hh.comp e.symm.measurable).lintegral_prod_right'
    · refine prekopa_leindler_pi hl0 hl1 n ((hf.comp e.symm.measurable).comp measurable_prodMk_left)
        ((hg.comp e.symm.measurable).comp measurable_prodMk_left)
        ((hh.comp e.symm.measurable).comp measurable_prodMk_left) fun v w => ?_
      rw [piFinSuccAbove_symm_comb]
      exact H _ _

/-- **Brunn–Minkowski inequality** (multiplicative form) on `ℝⁿ`, for measurable sets; the
combination `(1-λ)A + λB` need not be measurable (its outer measure is used). -/
theorem brunn_minkowski_mul_pi {n : ℕ} {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    {A B : Set (Fin n → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    volume A ^ (1 - l) * volume B ^ l ≤ volume ((1 - l) • A + l • B) := by
  set S := (1 - l) • A + l • B
  have key := prekopa_leindler_pi hl0 hl1 n (f := A.indicator 1) (g := B.indicator 1)
    (h := (toMeasurable volume S).indicator 1) (measurable_one.indicator hA)
    (measurable_one.indicator hB) (measurable_one.indicator (measurableSet_toMeasurable _ _))
    (fun x y => by
      by_cases hx : x ∈ A
      · by_cases hy : y ∈ B
        · have : (1 - l) • x + l • y ∈ toMeasurable volume S :=
            subset_toMeasurable _ _ (Set.add_mem_add (smul_mem_smul_set hx) (smul_mem_smul_set hy))
          simp [hx, hy, this]
        · simp [hy, ENNReal.zero_rpow_of_pos hl0]
      · simp [hx, ENNReal.zero_rpow_of_pos (show 0 < 1 - l by linarith)])
  simpa [lintegral_indicator_one hA, lintegral_indicator_one hB,
    lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable] using key

end Waist
