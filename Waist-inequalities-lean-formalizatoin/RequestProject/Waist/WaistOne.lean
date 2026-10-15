module

public import RequestProject.Waist.Levy

/-!
# Gromov's waist inequality for maps `𝕊ⁿ → ℝ` (the case `k = 1`)

For `k = 1` the waist inequality follows from Lévy's isoperimetric inequality
(`levy_hemi`, `Levy.lean`).  Let `z` be a median of `f`, `A = {f ≤ z}`, `B = {f ≥ z}`; both have
measure at least half of the sphere.  Every point that is `ε`-close to both `A` and `B` is
`ε`-close to the fibre `f⁻¹(z)` (intermediate value theorem along a great circle arc,
`exists_zero_on_arc`).  The equatorial `(n-1)`-sphere is the common boundary of two closed
hemispheres `H₊, H₋`, and in the same way its `ε`-neighbourhood is `(H₊ + ε) ∩ (H₋ + ε)`.  Hence
`vol(f⁻¹(z) + ε) ≥ vol(A + ε) + vol(B + ε) - vol(𝕊ⁿ) ≥ vol(H₊ + ε) + vol(H₋ + ε) - vol(𝕊ⁿ)
  = vol(𝕊^{n-1} + ε)`.

* `gromov_waist_one` — Theorem 1.1 for `k = 1`, with one point `z` for all `ε > 0`.
-/

@[expose] public section

noncomputable section

namespace Waist

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

local notation "σ" => sphereMeasure _

theorem connectedSpace_sph (hn : 1 ≤ n) : ConnectedSpace (Sph n) := by
  have hrank : 1 < Module.rank ℝ (E n) := by
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis]
    simp
    exact_mod_cast Nat.lt_succ_of_le hn
  exact isConnected_iff_connectedSpace.1 (isConnected_sphere hrank 0 zero_le_one)

theorem geoDist_self (x : Sph n) : geoDist x x = 0 :=
  InnerProductGeometry.angle_self (coe_sph_ne_zero x)

/-- **Intermediate value theorem along a great circle arc.**  If `g x ≤ 0 ≤ g y`, then `g`
vanishes at some point at geodesic distance at most `d(x, y)` from `x`. -/
theorem exists_zero_on_arc (hn : 1 ≤ n) {g : Sph n → ℝ} (hg : Continuous g) {x y : Sph n}
    (hx : g x ≤ 0) (hy : 0 ≤ g y) : ∃ w, g w = 0 ∧ geoDist x w ≤ geoDist x y := by
  by_cases hxy : y = -x
  · subst hxy
    haveI := connectedSpace_sph hn
    obtain ⟨w, -, hw⟩ := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ (-x))
      hg.continuousOn ⟨hx, hy⟩
    refine ⟨w, hw, ?_⟩
    rw [geoDist_neg_right, geoDist_self, sub_zero]
    exact geoDist_le_pi x w
  by_cases hxy' : y = x
  · subst hxy'
    exact ⟨y, le_antisymm hx hy, le_rfl⟩
  have hx1 : ‖(x : E n)‖ = 1 := norm_coe_sph x
  have hy1 : ‖(y : E n)‖ = 1 := norm_coe_sph y
  set c : ℝ := ⟪(x : E n), (y : E n)⟫ with hc
  have hc1 : c < 1 := by
    refine lt_of_le_of_ne ?_ fun h => hxy' ?_
    · have := real_inner_le_norm (x : E n) (y : E n)
      rwa [hx1, hy1, one_mul] at this
    · exact (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one hx1 hy1).1 h)).symm
  have hc2 : -1 < c := by
    refine lt_of_le_of_ne ?_ fun h => hxy ?_
    · have := neg_le_of_abs_le (abs_real_inner_le_norm (x : E n) (y : E n))
      rwa [hx1, hy1, one_mul] at this
    · have h' : ⟪(x : E n), -(y : E n)⟫ = 1 := by rw [inner_neg_right, ← hc, ← h, neg_neg]
      have := (inner_eq_one_iff_of_norm_eq_one hx1 (by rw [norm_neg, hy1])).1 h'
      apply Subtype.ext
      show (y : E n) = -(x : E n)
      rw [this, neg_neg]
  set v : E n := (y : E n) - c • (x : E n) with hv
  have hv2 : ‖v‖ ^ 2 = 1 - c ^ 2 := by
    rw [hv, norm_sub_sq_real, norm_smul, real_inner_smul_right, hy1, Real.norm_eq_abs, hx1,
      mul_one, sq_abs, real_inner_comm, ← hc]
    ring
  have hvpos : 0 < ‖v‖ := by
    have : 0 < ‖v‖ ^ 2 := by rw [hv2]; nlinarith
    refine norm_pos_iff.2 fun h0 => ?_
    rw [h0, norm_zero] at this
    norm_num at this
  set u : E n := ‖v‖⁻¹ • v with hu
  have hxu : ⟪(x : E n), u⟫ = 0 := by
    rw [hu, real_inner_smul_right, hv, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hx1, ← hc]
    ring
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvpos.ne']
  set θ := geoDist x y with hθ
  have hθc : θ = Real.arccos c := geoDist_eq_arccos x y
  have hθ0 : 0 ≤ θ := geoDist_nonneg x y
  have hcos : Real.cos θ = c := by rw [hθc]; exact Real.cos_arccos hc2.le hc1.le
  have hsin : Real.sin θ = ‖v‖ := by
    rw [hθc, Real.sin_arccos, ← hv2, Real.sqrt_sq (norm_nonneg v)]
  -- the great circle through `x` and `y`
  have hpnorm : ∀ t : ℝ, ‖Real.cos t • (x : E n) + Real.sin t • u‖ = 1 := by
    intro t
    have h2 : ‖Real.cos t • (x : E n) + Real.sin t • u‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        hxu, hx1, hu1, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
      nlinarith [Real.sin_sq_add_cos_sq t]
    have h0 := norm_nonneg (Real.cos t • (x : E n) + Real.sin t • u)
    exact le_antisymm (by nlinarith) (by nlinarith)
  let p : ℝ → Sph n := fun t => ⟨Real.cos t • (x : E n) + Real.sin t • u, by
    rw [mem_sphere_zero_iff_norm]; exact hpnorm t⟩
  have hp : Continuous p := by
    apply Continuous.subtype_mk
    fun_prop
  have hp0 : p 0 = x := Subtype.ext (by simp [p])
  have hpθ : p θ = y := by
    apply Subtype.ext
    show Real.cos θ • (x : E n) + Real.sin θ • u = y
    rw [hcos, hsin, hu, smul_smul, mul_inv_cancel₀ hvpos.ne', one_smul, hv]
    abel
  have hdist : ∀ t ∈ Icc 0 θ, geoDist x (p t) = t := by
    intro t ht
    rw [geoDist_eq_arccos]
    show Real.arccos ⟪(x : E n), Real.cos t • (x : E n) + Real.sin t • u⟫ = t
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hxu,
      real_inner_self_eq_norm_sq, hx1]
    simp only [one_pow, mul_one, mul_zero, add_zero]
    exact Real.arccos_cos ht.1 (ht.2.trans (geoDist_le_pi x y))
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc hθ0 (hg.comp hp).continuousOn
    (show (0 : ℝ) ∈ Icc ((g ∘ p) 0) ((g ∘ p) θ) by
      simp only [Function.comp, hp0, hpθ]; exact ⟨hx, hy⟩)
  exact ⟨p t, hgt, (hdist t ht).le.trans ht.2⟩

/-- Points close to both `{g ≤ 0}` and `{g ≥ 0}` are close to the zero set of `g`. -/
theorem tube_inter_tube_subset (hn : 1 ≤ n) {g : Sph n → ℝ} (hg : Continuous g) (ε : ℝ) :
    tube {x | g x ≤ 0} ε ∩ tube {x | 0 ≤ g x} ε ⊆ tube (g ⁻¹' {0}) ε := by
  rintro x ⟨⟨y₁, hy₁, hd₁⟩, ⟨y₂, hy₂, hd₂⟩⟩
  by_cases hgx : g x ≤ 0
  · obtain ⟨w, hw, hdw⟩ := exists_zero_on_arc hn hg hgx hy₂
    exact ⟨w, hw, hdw.trans hd₂⟩
  · push_neg at hgx
    have hy₁' : 0 ≤ (-g) y₁ := by
      show 0 ≤ -g y₁
      linarith [show g y₁ ≤ 0 from hy₁]
    have hx' : (-g) x ≤ 0 := by
      show -g x ≤ 0
      linarith
    obtain ⟨w, hw, hdw⟩ := exists_zero_on_arc hn hg.neg hx' hy₁'
    exact ⟨w, neg_eq_zero.1 hw, hdw.trans hd₁⟩

/-- A median of a continuous function on the sphere. -/
theorem exists_median (f : Sph n → ℝ) (hf : Continuous f) :
    ∃ z, sphereMeasure n univ / 2 ≤ σ {x | f x ≤ z} ∧ sphereMeasure n univ / 2 ≤ σ {x | z ≤ f x} := by
  set F : ℝ → ℝ≥0∞ := fun t => σ {x | f x ≤ t}
  have hFmono : Monotone F := fun s t hst => measure_mono fun x hx => le_trans hx hst
  set S : Set ℝ := {t | sphereMeasure n univ / 2 ≤ F t}
  have hσ0 : sphereMeasure n univ ≠ 0 := by
    haveI : (sphereMeasure n).IsOpenPosMeasure := by unfold sphereMeasure; infer_instance
    exact (isOpen_univ.measure_pos _ ⟨⟨EuclideanSpace.single 0 1, by simp⟩, trivial⟩).ne'
  have hσt : sphereMeasure n univ ≠ ⊤ := measure_ne_top _ _
  haveI : Nonempty (Sph n) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨M, hM⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuousOn
  obtain ⟨m, hm⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
  have hMS : f M ∈ S := by
    show sphereMeasure n univ / 2 ≤ σ {x | f x ≤ f M}
    rw [show {x | f x ≤ f M} = univ from eq_univ_of_forall fun x => hM.2 (mem_univ x)]
    exact ENNReal.half_le_self
  have hlow : ∀ t < f m, t ∉ S := by
    intro t ht htS
    have : {x | f x ≤ t} = (∅ : Set (Sph n)) :=
      eq_empty_of_forall_notMem fun x hx => absurd (lt_of_le_of_lt hx ht) (not_lt.2 (hm.2 (mem_univ x)))
    have h2 : sphereMeasure n univ / 2 ≤ σ {x | f x ≤ t} := htS
    rw [this, measure_empty] at h2
    exact (ENNReal.half_pos hσ0).ne' (le_antisymm h2 (zero_le _))
  have hbdd : BddBelow S := ⟨f m, fun t ht => le_of_not_gt fun h => hlow t h ht⟩
  set z := sInf S
  refine ⟨z, ?_, ?_⟩
  · -- right continuity of `F`
    have hcl : {x | f x ≤ z} = ⋂ k : ℕ, {x | f x ≤ z + 1 / ((k : ℝ) + 1)} := by
      ext x
      simp only [mem_setOf_eq, mem_iInter]
      constructor
      · intro h k; exact h.trans (le_add_of_nonneg_right (by positivity))
      · intro h
        refine le_of_forall_pos_lt_add fun δ hδ => ?_
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
        exact lt_of_le_of_lt (h k) (by linarith)
    have hanti : Antitone fun k : ℕ => {x : Sph n | f x ≤ z + 1 / ((k : ℝ) + 1)} := by
      intro k k' hkk' x hx
      exact le_trans (show f x ≤ _ from hx) (by gcongr)
    show sphereMeasure n univ / 2 ≤ σ {x | f x ≤ z}
    rw [hcl, hanti.measure_iInter (fun k => (measurableSet_le hf.measurable measurable_const).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    refine le_iInf fun k => ?_
    obtain ⟨s, hsS, hs⟩ := exists_lt_of_csInf_lt ⟨f M, hMS⟩
      (show sInf S < z + 1 / ((k : ℝ) + 1) by
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith)
    exact hsS.trans (hFmono hs.le)
  · have hU : {x | f x < z} = ⋃ k : ℕ, {x | f x ≤ z - 1 / ((k : ℝ) + 1)} := by
      ext x
      simp only [mem_setOf_eq, mem_iUnion]
      constructor
      · intro h
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h)
        exact ⟨k, by linarith⟩
      · rintro ⟨k, hk⟩
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
    have hmono : Monotone fun k : ℕ => {x : Sph n | f x ≤ z - 1 / ((k : ℝ) + 1)} := by
      intro k k' hkk' x hx
      exact le_trans (show f x ≤ _ from hx) (by gcongr)
    have hlt : σ {x | f x < z} ≤ sphereMeasure n univ / 2 := by
      rw [hU, hmono.measure_iUnion]
      refine iSup_le fun k => ?_
      have hk : z - 1 / ((k : ℝ) + 1) ∉ S := by
        intro hS
        have := csInf_le hbdd hS
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      exact (not_le.1 hk).le
    have hc : {x | z ≤ f x} = {x | f x < z}ᶜ := by ext x; simp
    rw [hc, measure_compl (measurableSet_lt hf.measurable measurable_const) (measure_ne_top _ _)]
    calc sphereMeasure n univ / 2 = sphereMeasure n univ - sphereMeasure n univ / 2 := (ENNReal.sub_half hσt).symm
      _ ≤ sphereMeasure n univ - σ {x | f x < z} := tsub_le_tsub_left hlt _

theorem closedHemi_neg_eq_preimage (a : Sph n) :
    closedHemi (-a) = rotSph (LinearIsometryEquiv.neg ℝ) ⁻¹' closedHemi a := by
  ext x
  simp [closedHemi, inner_neg_left, inner_neg_right]

/-- A closed hemisphere has half the volume of the sphere. -/
theorem measure_closedHemi (a : Sph n) : σ (closedHemi a) = sphereMeasure n univ / 2 := by
  have hH := (isClosed_closedHemi a).measurableSet
  have hneg : σ (closedHemi (-a)) = σ (closedHemi a) := by
    rw [closedHemi_neg_eq_preimage, sphereMeasure_preimage_rot _ hH]
  have hU : closedHemi a ∪ closedHemi (-a) = univ := by
    refine eq_univ_of_forall fun x => ?_
    rcases le_total 0 ⟪(a : E n), (x : E n)⟫ with h | h
    · exact Or.inl h
    · right
      show 0 ≤ ⟪((-a : Sph n) : E n), (x : E n)⟫
      rw [show ((-a : Sph n) : E n) = -(a : E n) from rfl, inner_neg_left]
      linarith
  have hI : σ (closedHemi a ∩ closedHemi (-a)) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (sphereMeasure_hyperplane_eq_zero (a : E n)
      (coe_sph_ne_zero a))
    obtain ⟨h1, h2⟩ := hx
    have h2' : 0 ≤ -⟪(a : E n), (x : E n)⟫ := by
      have : 0 ≤ ⟪((-a : Sph n) : E n), (x : E n)⟫ := h2
      rwa [show ((-a : Sph n) : E n) = -(a : E n) from rfl, inner_neg_left] at this
    show ⟪(a : E n), (x : E n)⟫ = 0
    exact le_antisymm (by linarith) h1
  have h := measure_union_add_inter (μ := sphereMeasure n) (closedHemi a)
    (isClosed_closedHemi (-a)).measurableSet
  rw [hU, hI, add_zero, hneg, ← two_mul] at h
  rw [h, mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]

/-- For `X ∪ Y = 𝕊ⁿ`, `vol(X) + vol(Y) = vol(𝕊ⁿ) + vol(X ∩ Y)`. -/
theorem measure_add_of_union_eq_univ {X Y : Set (Sph n)} (hY : MeasurableSet Y)
    (h : X ∪ Y = univ) : σ X + σ Y = sphereMeasure n univ + σ (X ∩ Y) := by
  rw [← h, measure_union_add_inter _ hY]

/-- The north pole `eₙ` (last coordinate). -/
def lastPole (n : ℕ) : Sph n := ⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩

theorem equator_one_eq (hn : 1 ≤ n) :
    equator n 1 = (fun x : Sph n => ⟪((lastPole n : Sph n) : E n), (x : E n)⟫) ⁻¹' {0} := by
  ext x
  simp only [equator, mem_setOf_eq, mem_preimage, mem_singleton_iff, lastPole,
    EuclideanSpace.inner_single_left, map_one, one_mul]
  constructor
  · intro h
    exact h (Fin.last n) (by simp; omega)
  · intro h i hi
    have : i = Fin.last n := Fin.ext (by have := i.2; simp; omega)
    rw [this]; exact h

/-- **Gromov's waist inequality for `k = 1`.** -/
theorem gromov_waist_one (hn : 1 ≤ n) (f : C(Sph n, EuclideanSpace ℝ (Fin 1))) :
    ∃ z, ∀ ε > 0,
      sphereMeasure n (tube (equator n 1) ε) ≤ sphereMeasure n (tube (f ⁻¹' {z}) ε) := by
  set f₀ : Sph n → ℝ := fun x => f x 0
  have hf₀ : Continuous f₀ := by fun_prop
  obtain ⟨z₀, hA, hB⟩ := exists_median f₀ hf₀
  refine ⟨EuclideanSpace.single 0 z₀, fun ε hε => ?_⟩
  -- the fibre
  have hfib : f ⁻¹' {EuclideanSpace.single 0 z₀} = (fun x => f₀ x - z₀) ⁻¹' {0} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, sub_eq_zero, f₀]
    constructor
    · intro h; rw [h]; simp
    · intro h; ext i; fin_cases i; simpa using h
  set A : Set (Sph n) := {x | f₀ x - z₀ ≤ 0}
  set B : Set (Sph n) := {x | 0 ≤ f₀ x - z₀}
  have hAc : IsClosed A := isClosed_le (hf₀.sub continuous_const) continuous_const
  have hBc : IsClosed B := isClosed_le continuous_const (hf₀.sub continuous_const)
  have hAμ : sphereMeasure n univ / 2 ≤ σ A := by
    convert hA using 2; ext x; simp [A]
  have hBμ : sphereMeasure n univ / 2 ≤ σ B := by
    convert hB using 2; ext x; simp [B, sub_nonneg]
  -- the two hemispheres bounded by the equator
  set e := lastPole n
  set g : Sph n → ℝ := fun x => ⟪(e : E n), (x : E n)⟫
  have hg : Continuous g := continuous_const.inner continuous_subtype_val
  have hHp : closedHemi e = {x | 0 ≤ g x} := rfl
  have hHm : closedHemi (-e) = {x | g x ≤ 0} := by
    ext x
    simp only [closedHemi, mem_setOf_eq, g]
    rw [show ((-e : Sph n) : E n) = -(e : E n) from rfl, inner_neg_left, neg_nonneg]
  have hLp := levy_hemi e hBc (by rw [measure_closedHemi]; exact hBμ) hε
  have hLm := levy_hemi (-e) hAc (by rw [measure_closedHemi]; exact hAμ) hε
  -- `vol(Eq + ε) = vol(H₋ + ε) + vol(H₊ + ε) - vol(𝕊ⁿ)`
  have hEq : tube (equator n 1) ε = tube (closedHemi (-e)) ε ∩ tube (closedHemi e) ε := by
    apply subset_antisymm
    · intro x hx
      refine ⟨tube_mono (fun y hy => ?_) ε hx, tube_mono (fun y hy => ?_) ε hx⟩
      · rw [equator_one_eq hn] at hy
        rw [hHm]
        exact (mem_singleton_iff.1 hy).le
      · rw [equator_one_eq hn] at hy
        rw [hHp]
        exact (mem_singleton_iff.1 hy).symm.le
    · rw [hHm, hHp, equator_one_eq hn]
      exact tube_inter_tube_subset hn hg ε
  have hcover : ∀ {X Y : Set (Sph n)}, X ∪ Y = univ → tube X ε ∪ tube Y ε = univ := by
    intro X Y hXY
    refine eq_univ_of_forall fun x => ?_
    have hx : x ∈ X ∪ Y := hXY ▸ mem_univ x
    rcases hx with hx | hx
    · exact Or.inl ⟨x, hx, by rw [geoDist_self]; exact hε.le⟩
    · exact Or.inr ⟨x, hx, by rw [geoDist_self]; exact hε.le⟩
  have hHU : closedHemi (-e) ∪ closedHemi e = univ := by
    rw [hHm, hHp]; exact eq_univ_of_forall fun x => le_total (g x) 0
  have hABU : A ∪ B = univ := eq_univ_of_forall fun x => le_total (f₀ x - z₀) 0
  have e1 := measure_add_of_union_eq_univ (isClosed_tube (isClosed_closedHemi e) ε).measurableSet
    (hcover hHU)
  have e2 := measure_add_of_union_eq_univ (isClosed_tube hBc ε).measurableSet (hcover hABU)
  have hle : sphereMeasure n univ + σ (tube (closedHemi (-e)) ε ∩ tube (closedHemi e) ε) ≤
      sphereMeasure n univ + σ (tube A ε ∩ tube B ε) := by
    rw [← e1, ← e2]; exact add_le_add hLm hLp
  rw [ENNReal.add_le_add_iff_left (measure_ne_top _ _)] at hle
  rw [hEq, hfib]
  exact hle.trans (measure_mono (tube_inter_tube_subset hn (hf₀.sub continuous_const) ε))

end Waist
