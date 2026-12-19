module

public import RequestProject.Waist.BrunnMinkowski

/-!
# The Brunn–Minkowski inequality and Brunn's concavity principle

* `brunn_minkowski_pi`: `|A|^{1/n} + |B|^{1/n} ≤ |A + B|^{1/n}` for nonempty measurable
  `A, B ⊆ ℝⁿ` (`n ≥ 1`), deduced from the multiplicative form `brunn_minkowski_mul_pi` by
  rescaling.
* `brunn_section_logConcave`: for a measurable convex `K ⊆ V × ℝᵇ` (`V` a real vector space), the section volumes
  `x ↦ |K_x|` form a log-concave function.
* `brunn_concaveOn_cone`: if `K` is moreover a cone with sections of finite volume, then
  `ψ(x) = |K_x|^{1/b}` is concave on the projection of `K` and positively `1`-homogeneous.
  This is exactly the kind of density `ψ^{b}` to which the `k`-dimensional local estimate
  `local_estimate_cone` applies.
-/

@[expose] public section

open MeasureTheory Set
open scoped Pointwise ENNReal

namespace Waist

theorem volume_smul_pi {n : ℕ} (r : ℝ) (S : Set (Fin n → ℝ)) :
    volume (r • S) = ENNReal.ofReal (|r| ^ n) * volume S := by
  rw [Measure.addHaar_smul]; simp

/-- **Brunn–Minkowski inequality** (additive form) for real normalisations: the key case
`0 < |A|, |B| < ∞`. -/
theorem brunn_minkowski_pi_pos {n : ℕ} (hn : 0 < n) {A B : Set (Fin n → ℝ)}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : volume A ≠ 0) (hB0 : volume B ≠ 0) (hAt : volume A ≠ ⊤) (hBt : volume B ≠ ⊤) :
    ENNReal.ofReal (((volume A).toReal ^ (1 / n : ℝ) + (volume B).toReal ^ (1 / n : ℝ)) ^ n)
      ≤ volume (A + B) := by
  set a := (volume A).toReal ^ (1 / n : ℝ)
  set b := (volume B).toReal ^ (1 / n : ℝ)
  have hAr : 0 < (volume A).toReal := ENNReal.toReal_pos hA0 hAt
  have hBr : 0 < (volume B).toReal := ENNReal.toReal_pos hB0 hBt
  have ha : 0 < a := Real.rpow_pos_of_pos hAr _
  have hb : 0 < b := Real.rpow_pos_of_pos hBr _
  have han : a ^ n = (volume A).toReal := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hAr.le]; field_simp; simp
  have hbn : b ^ n = (volume B).toReal := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hBr.le]; field_simp; simp
  set l := b / (a + b)
  have hl0 : 0 < l := by positivity
  have hl1 : l < 1 := by rw [div_lt_one (by positivity)]; linarith
  have h1l : 1 - l = a / (a + b) := by
    show 1 - b / (a + b) = _
    field_simp; ring
  have hvA : volume (a⁻¹ • A) = 1 := by
    rw [volume_smul_pi, abs_of_pos (inv_pos.2 ha), inv_pow, han,
      ENNReal.ofReal_inv_of_pos hAr, ENNReal.ofReal_toReal hAt, ENNReal.inv_mul_cancel hA0 hAt]
  have hvB : volume (b⁻¹ • B) = 1 := by
    rw [volume_smul_pi, abs_of_pos (inv_pos.2 hb), inv_pow, hbn,
      ENNReal.ofReal_inv_of_pos hBr, ENNReal.ofReal_toReal hBt, ENNReal.inv_mul_cancel hB0 hBt]
  have key := brunn_minkowski_mul_pi hl0 hl1 (hA.const_smul₀ a⁻¹) (hB.const_smul₀ b⁻¹)
  rw [hvA, hvB, ENNReal.one_rpow, ENNReal.one_rpow, one_mul, smul_smul, smul_smul, h1l] at key
  have e1 : a / (a + b) * a⁻¹ = (a + b)⁻¹ := by field_simp
  have e2 : b / (a + b) * b⁻¹ = (a + b)⁻¹ := by field_simp
  rw [e1, e2, ← smul_add, volume_smul_pi, abs_of_pos (by positivity)] at key
  have hpos : 0 < (a + b) ^ n := by positivity
  calc ENNReal.ofReal ((a + b) ^ n) = ENNReal.ofReal ((a + b) ^ n) * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal ((a + b) ^ n) * (ENNReal.ofReal (((a + b)⁻¹) ^ n) * volume (A + B)) :=
        mul_le_mul_right key _
    _ = volume (A + B) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hpos.le, inv_pow, mul_inv_cancel₀ hpos.ne',
          ENNReal.ofReal_one, one_mul]

theorem volume_le_volume_add_left {n : ℕ} {A B : Set (Fin n → ℝ)} (hA : A.Nonempty) :
    volume B ≤ volume (A + B) := by
  obtain ⟨a, ha⟩ := hA
  calc volume B = volume (a +ᵥ B) := (measure_vadd _ _ _).symm
    _ ≤ volume (A + B) := measure_mono (by
        rintro _ ⟨b, hb, rfl⟩; exact Set.add_mem_add ha hb)

theorem volume_le_volume_add_right {n : ℕ} {A B : Set (Fin n → ℝ)} (hB : B.Nonempty) :
    volume A ≤ volume (A + B) := by
  rw [add_comm]; exact volume_le_volume_add_left hB

/-- **Brunn–Minkowski inequality** on `ℝⁿ`: `|A|^{1/n} + |B|^{1/n} ≤ |A + B|^{1/n}` for
nonempty measurable `A, B` (outer measure on the right). -/
theorem brunn_minkowski_pi {n : ℕ} (hn : 0 < n) {A B : Set (Fin n → ℝ)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hA0 : A.Nonempty) (hB0 : B.Nonempty) :
    volume A ^ (1 / n : ℝ) + volume B ^ (1 / n : ℝ) ≤ volume (A + B) ^ (1 / n : ℝ) := by
  have hn' : (0 : ℝ) < 1 / n := by positivity
  rcases eq_or_ne (volume A) ⊤ with hAt | hAt
  · have : volume (A + B) = ⊤ := top_le_iff.1 (hAt ▸ volume_le_volume_add_right hB0)
    rw [this, ENNReal.top_rpow_of_pos hn']; exact le_top
  rcases eq_or_ne (volume B) ⊤ with hBt | hBt
  · have : volume (A + B) = ⊤ := top_le_iff.1 (hBt ▸ volume_le_volume_add_left hA0)
    rw [this, ENNReal.top_rpow_of_pos hn']; exact le_top
  rcases eq_or_ne (volume A) 0 with hAz | hAz
  · rw [hAz, ENNReal.zero_rpow_of_pos hn', zero_add]
    exact ENNReal.rpow_le_rpow (volume_le_volume_add_left hA0) hn'.le
  rcases eq_or_ne (volume B) 0 with hBz | hBz
  · rw [hBz, ENNReal.zero_rpow_of_pos hn', add_zero]
    exact ENNReal.rpow_le_rpow (volume_le_volume_add_right hB0) hn'.le
  have key := ENNReal.rpow_le_rpow (brunn_minkowski_pi_pos hn hA hB hAz hBz hAt hBt) hn'.le
  have hab : 0 ≤ (volume A).toReal ^ (1 / n : ℝ) + (volume B).toReal ^ (1 / n : ℝ) := by
    positivity
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hn'.le, ← Real.rpow_natCast,
    ← Real.rpow_mul hab, mul_one_div_cancel (by positivity), Real.rpow_one,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hn'.le,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hn'.le,
    ENNReal.ofReal_toReal hAt, ENNReal.ofReal_toReal hBt] at key
  exact key

/-! ### Brunn's principle for sections of convex cones -/

section Brunn

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [MeasurableSpace V] {b : ℕ}
  {K : Set (V × (Fin b → ℝ))}

omit [MeasurableSpace V] in
/-- Sections of a convex set: `(1-λ) K_x + λ K_y ⊆ K_{(1-λ)x + λy}`. -/
theorem section_comb_subset (hK : Convex ℝ K) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (x y : V) :
    (1 - l) • (Prod.mk x ⁻¹' K) + l • (Prod.mk y ⁻¹' K) ⊆ Prod.mk ((1 - l) • x + l • y) ⁻¹' K := by
  rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
  have := hK hu hv (by linarith : 0 ≤ 1 - l) hl0 (by ring)
  simpa using this

/-- **Brunn's principle** (multiplicative form): the volumes of the sections of a measurable
convex set form a log-concave function. -/
theorem brunn_section_logConcave (hK : Convex ℝ K) (hKm : MeasurableSet K) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1) (x y : V) :
    volume (Prod.mk x ⁻¹' K) ^ (1 - l) * volume (Prod.mk y ⁻¹' K) ^ l ≤
      volume (Prod.mk ((1 - l) • x + l • y) ⁻¹' K) :=
  (brunn_minkowski_mul_pi hl0 hl1 (measurable_prodMk_left hKm) (measurable_prodMk_left hKm)).trans
    (measure_mono (section_comb_subset hK hl0.le hl1.le x y))

omit [MeasurableSpace V] in
/-- Sections of a convex cone: `K_x + K_y ⊆ K_{x+y}`. -/
theorem section_add_subset (hK : Convex ℝ K) (hKc : ∀ p ∈ K, ∀ t : ℝ, 0 < t → t • p ∈ K)
    (x y : V) : (Prod.mk x ⁻¹' K) + (Prod.mk y ⁻¹' K) ⊆ Prod.mk (x + y) ⁻¹' K := by
  rintro _ ⟨u, hu, v, hv, rfl⟩
  have h := hKc _ (hK hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)) 2 (by norm_num)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_add, smul_smul] at h
  norm_num at h
  simpa using h

/-- **Brunn's principle for cones** (additive form): `x ↦ |K_x|^{1/b}` is superadditive on the
points with nonempty sections. -/
theorem brunn_section_superadditive (hb : 0 < b) (hK : Convex ℝ K) (hKm : MeasurableSet K)
    (hKc : ∀ p ∈ K, ∀ t : ℝ, 0 < t → t • p ∈ K) {x y : V}
    (hx : (Prod.mk x ⁻¹' K).Nonempty) (hy : (Prod.mk y ⁻¹' K).Nonempty) :
    volume (Prod.mk x ⁻¹' K) ^ (1 / b : ℝ) + volume (Prod.mk y ⁻¹' K) ^ (1 / b : ℝ) ≤
      volume (Prod.mk (x + y) ⁻¹' K) ^ (1 / b : ℝ) :=
  (brunn_minkowski_pi hb (measurable_prodMk_left hKm) (measurable_prodMk_left hKm) hx hy).trans
    (ENNReal.rpow_le_rpow (measure_mono (section_add_subset hK hKc x y)) (by positivity))

omit [MeasurableSpace V] in
/-- Sections of a cone scale: `K_{t x} = t K_x`. -/
theorem section_smul_eq (hKc : ∀ p ∈ K, ∀ t : ℝ, 0 < t → t • p ∈ K) {t : ℝ} (ht : 0 < t)
    (x : V) : Prod.mk (t • x) ⁻¹' K = t • (Prod.mk x ⁻¹' K) := by
  ext y
  constructor
  · intro hy
    refine ⟨t⁻¹ • y, ?_, by simp [smul_smul, ht.ne']⟩
    have := hKc _ hy t⁻¹ (inv_pos.2 ht)
    simpa [smul_smul, ht.ne'] using this
  · rintro ⟨z, hz, rfl⟩
    simpa using hKc _ hz t ht

omit [MeasurableSpace V] in
theorem volume_section_smul (hKc : ∀ p ∈ K, ∀ t : ℝ, 0 < t → t • p ∈ K) {t : ℝ} (ht : 0 < t)
    (x : V) :
    volume (Prod.mk (t • x) ⁻¹' K) = ENNReal.ofReal (t ^ b) * volume (Prod.mk x ⁻¹' K) := by
  rw [section_smul_eq hKc ht, volume_smul_pi, abs_of_pos ht]

omit [MeasurableSpace V] in
theorem section_smul_nonempty (hKc : ∀ p ∈ K, ∀ t : ℝ, 0 < t → t • p ∈ K) {t : ℝ} (ht : 0 < t)
    {x : V} (hx : (Prod.mk x ⁻¹' K).Nonempty) : (Prod.mk (t • x) ⁻¹' K).Nonempty := by
  rw [section_smul_eq hKc ht]; exact hx.smul_set

omit [MeasurableSpace V] in
/-- The domain of the section function (the projection of `K`) is convex. -/
theorem convex_section_nonempty (hK : Convex ℝ K) :
    Convex ℝ {x : V | (Prod.mk x ⁻¹' K).Nonempty} := by
  intro x hx y hy s t hs ht hst
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  exact ⟨s • u + t • v, by simpa using hK hu hv hs ht hst⟩

/-- **Brunn's concavity principle for convex cones.**  Let `K ⊆ V × ℝᵇ` (`V` a real vector space) be a measurable
convex cone all of whose sections `K_x = {y | (x, y) ∈ K}` have finite volume.  Then
`ψ(x) = |K_x|^{1/b}` is concave on the projection `{x | K_x ≠ ∅}` of `K`, and positively
`1`-homogeneous. -/
theorem brunn_concaveOn_cone (hb : 0 < b) (hK : Convex ℝ K) (hKm : MeasurableSet K)
    (hKc : ∀ p ∈ K, ∀ t : ℝ, 0 < t → t • p ∈ K)
    (hfin : ∀ x, volume (Prod.mk x ⁻¹' K) ≠ ⊤) :
    ConcaveOn ℝ {x : V | (Prod.mk x ⁻¹' K).Nonempty}
        (fun x => (volume (Prod.mk x ⁻¹' K)).toReal ^ (1 / b : ℝ)) ∧
      ∀ x, ∀ t : ℝ, 0 < t → (volume (Prod.mk (t • x) ⁻¹' K)).toReal ^ (1 / b : ℝ) =
        t * (volume (Prod.mk x ⁻¹' K)).toReal ^ (1 / b : ℝ) := by
  have hb' : (0 : ℝ) < 1 / b := by positivity
  have hom : ∀ x, ∀ t : ℝ, 0 < t → (volume (Prod.mk (t • x) ⁻¹' K)).toReal ^ (1 / b : ℝ) =
      t * (volume (Prod.mk x ⁻¹' K)).toReal ^ (1 / b : ℝ) := by
    intro x t ht
    rw [volume_section_smul hKc ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      Real.mul_rpow (by positivity) ENNReal.toReal_nonneg, ← Real.rpow_natCast,
      ← Real.rpow_mul ht.le, mul_one_div_cancel (by positivity), Real.rpow_one]
  refine ⟨⟨convex_section_nonempty hK, ?_⟩, hom⟩
  have sup : ∀ x y, (Prod.mk x ⁻¹' K).Nonempty → (Prod.mk y ⁻¹' K).Nonempty →
      (volume (Prod.mk x ⁻¹' K)).toReal ^ (1 / b : ℝ) +
        (volume (Prod.mk y ⁻¹' K)).toReal ^ (1 / b : ℝ) ≤
        (volume (Prod.mk (x + y) ⁻¹' K)).toReal ^ (1 / b : ℝ) := by
    intro x y hx hy
    rw [ENNReal.toReal_rpow, ENNReal.toReal_rpow, ENNReal.toReal_rpow,
      ← ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg hb'.le (hfin x))
        (ENNReal.rpow_ne_top_of_nonneg hb'.le (hfin y))]
    exact ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hb'.le (hfin _))
      (brunn_section_superadditive hb hK hKm hKc hx hy)
  intro x hx y hy s t hs ht hst
  rcases hs.eq_or_lt with rfl | hs'
  · simp only [zero_add] at hst; subst hst; simp
  rcases ht.eq_or_lt with rfl | ht'
  · simp only [add_zero] at hst; subst hst; simp
  simp only [smul_eq_mul]
  rw [← hom x s hs', ← hom y t ht']
  exact sup _ _ (section_smul_nonempty hKc hs' hx) (section_smul_nonempty hKc ht' hy)

end Brunn

end Waist
