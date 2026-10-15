module

public import RequestProject.Waist.BorsukUlam
public import RequestProject.Waist.Partitions

/-!
# Lévy's isoperimetric inequality on the sphere (half-measure case)

We prove, by Benyamini's two-point symmetrization argument, that among closed subsets of `𝕊ⁿ`
of measure at least half of the sphere, the closed hemisphere has the smallest
`ε`-neighbourhoods:

`levy_hemi`: if `A ⊆ 𝕊ⁿ` is closed and `vol(A) ≥ vol(H)` for a closed hemisphere `H`, then
`vol(A + ε) ≥ vol(H + ε)` for every `ε > 0`.

This is used in `WaistOne.lean` to prove Gromov's waist inequality for maps `𝕊ⁿ → ℝ`.
-/

@[expose] public section

noncomputable section

namespace Waist

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

local notation "σ" => sphereMeasure _

/-! ### Elementary facts on the geodesic distance -/

theorem geoDist_le_of_inner_le {x y y' : Sph n} (h : ⟪(x : E n), (y' : E n)⟫ ≤ ⟪(x : E n), (y : E n)⟫) :
    geoDist x y ≤ geoDist x y' := by
  rw [geoDist_eq_arccos, geoDist_eq_arccos]
  exact Real.arccos_le_arccos h

theorem geoDist_triangle (x y z : Sph n) : geoDist x z ≤ geoDist x y + geoDist y z :=
  InnerProductGeometry.angle_le_angle_add_angle _ _ _

theorem geoDist_nonneg (x y : Sph n) : 0 ≤ geoDist x y :=
  InnerProductGeometry.angle_nonneg _ _

theorem geoDist_le_pi (x y : Sph n) : geoDist x y ≤ Real.pi :=
  InnerProductGeometry.angle_le_pi _ _

theorem eq_of_geoDist_le_zero {x y : Sph n} (h : geoDist x y ≤ 0) : x = y := by
  have h0 : geoDist x y = 0 := le_antisymm h (geoDist_nonneg x y)
  obtain ⟨-, r, hr, hy⟩ := InnerProductGeometry.angle_eq_zero_iff.1 h0
  have hn : ‖(y : E n)‖ = r * ‖(x : E n)‖ := by rw [hy, norm_smul, Real.norm_of_nonneg hr.le]
  rw [norm_coe_sph, norm_coe_sph, mul_one] at hn
  apply Subtype.ext
  rw [hy, ← hn, one_smul]

/-- Closed tubes shrink to the tube: `⋂ₘ (A + (ε + 1/(m+1))) = A + ε` for closed `A`. -/
theorem iInter_tube_eq {A : Set (Sph n)} (hA : IsClosed A) (ε : ℝ) :
    ⋂ m : ℕ, tube A (ε + 1 / ((m : ℝ) + 1)) = tube A ε := by
  apply subset_antisymm
  · intro x hx
    have hx' : ∀ m : ℕ, ∃ y ∈ A, geoDist x y ≤ ε + 1 / ((m : ℝ) + 1) := fun m =>
      mem_iInter.1 hx m
    choose y hyA hyd using hx'
    obtain ⟨a, haA, φ, hφ, hlim⟩ := hA.isCompact.tendsto_subseq hyA
    refine ⟨a, haA, ?_⟩
    have h2 : Tendsto (fun m => (x, (y ∘ φ) m)) atTop (𝓝 (x, a)) :=
      (tendsto_const_nhds (x := x)).prodMk_nhds hlim
    have hc := (continuous_geoDist.tendsto (x, a)).comp h2
    have hb : Tendsto (fun m : ℕ => ε + 1 / ((φ m : ℝ) + 1)) atTop (𝓝 ε) := by
      have h1 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds (x := ε)).add (h1.comp hφ.tendsto_atTop)
    exact le_of_tendsto_of_tendsto' hc hb fun m => hyd (φ m)
  · intro x ⟨y, hy, hd⟩
    simp only [mem_iInter]
    intro m
    exact ⟨y, hy, hd.trans (le_add_of_nonneg_right (by positivity))⟩

theorem tube_zero_eq (A : Set (Sph n)) : tube A 0 = A := by
  ext x
  constructor
  · rintro ⟨y, hy, hd⟩
    rwa [eq_of_geoDist_le_zero hd]
  · intro hx
    exact ⟨x, hx, (InnerProductGeometry.angle_self (coe_sph_ne_zero x)).le⟩

theorem antitone_tube_seq (A : Set (Sph n)) (ε : ℝ) :
    Antitone fun m : ℕ => tube A (ε + 1 / ((m : ℝ) + 1)) := by
  intro m m' h x ⟨y, hy, hd⟩
  refine ⟨y, hy, hd.trans ?_⟩
  gcongr

/-- `vol(A + ε) = infₘ vol(A + (ε + 1/(m+1)))` for closed `A`. -/
theorem measure_tube_eq_iInf {A : Set (Sph n)} (hA : IsClosed A) (ε : ℝ) :
    σ (tube A ε) = ⨅ m : ℕ, σ (tube A (ε + 1 / ((m : ℝ) + 1))) := by
  rw [← iInter_tube_eq hA ε]
  exact (antitone_tube_seq A ε).measure_iInter
    (fun m => (isClosed_tube hA _).measurableSet.nullMeasurableSet) ⟨0, measure_ne_top _ _⟩

theorem measure_inter_tube_eq_iInf {A C : Set (Sph n)} (hA : IsClosed A) (hC : MeasurableSet C) :
    σ (A ∩ C) = ⨅ m : ℕ, σ (tube A (0 + 1 / ((m : ℝ) + 1)) ∩ C) := by
  have : A ∩ C = ⋂ m : ℕ, (tube A (0 + 1 / ((m : ℝ) + 1)) ∩ C) := by
    rw [← iInter_inter, iInter_tube_eq hA, tube_zero_eq A]
  rw [this]
  exact (show Antitone fun m : ℕ => tube A (0 + 1 / ((m : ℝ) + 1)) ∩ C from
      fun m m' h => inter_subset_inter_left _ (antitone_tube_seq A 0 h)).measure_iInter
    (fun m => ((isClosed_tube hA _).measurableSet.inter hC).nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩

/-! ### Reflections -/

/-- The reflection of `ℝ^{n+1}` in the hyperplane orthogonal to `w`. -/
def reflE (w : E n) : E n ≃ₗᵢ[ℝ] E n := (ℝ ∙ w)ᗮ.reflection

/-- The reflection acting on the sphere. -/
def reflS (w : E n) : Sph n → Sph n := rotSph (reflE w)

theorem reflE_apply (w v : E n) :
    reflE w v = v - (2 * (⟪w, v⟫ / ‖w‖ ^ 2)) • w := by
  rw [reflE, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  module

theorem reflS_reflS (w : E n) (z : Sph n) : reflS w (reflS w z) = z := by
  apply Subtype.ext
  simp [reflS, reflE, Submodule.reflection_reflection]

theorem inner_reflS_left (w : E n) (z : Sph n) : ⟪w, (reflS w z : E n)⟫ = -⟪w, (z : E n)⟫ := by
  simp only [reflS, coe_rotSph]
  have h := Submodule.reflection_orthogonalComplement_singleton_eq_neg (𝕜 := ℝ) w
  rw [show ⟪w, reflE w (z : E n)⟫ = ⟪reflE w w, reflE w (reflE w (z : E n))⟫ from
      (LinearIsometryEquiv.inner_map_map _ _ _).symm, reflE, h,
    Submodule.reflection_reflection, inner_neg_left]

theorem inner_reflS (w : E n) (z v : Sph n) :
    ⟪(z : E n), (reflS w v : E n)⟫ =
      ⟪(z : E n), (v : E n)⟫ - 2 * ⟪w, (v : E n)⟫ * ⟪w, (z : E n)⟫ / ‖w‖ ^ 2 := by
  simp only [reflS, coe_rotSph, reflE_apply, inner_sub_right, inner_smul_right,
    real_inner_comm w (z : E n)]
  ring

theorem geoDist_reflS (w : E n) (z v : Sph n) : geoDist (reflS w z) (reflS w v) = geoDist z v :=
  geoDist_rotSph _ _ _

theorem continuous_reflS (w : E n) : Continuous (reflS w) := continuous_rotSph _

theorem measure_reflS_preimage (w : E n) {s : Set (Sph n)} (hs : MeasurableSet s) :
    σ (reflS w ⁻¹' s) = σ s :=
  sphereMeasure_preimage_rot _ hs

/-! ### Two-point symmetrization -/

/-- The closed hemisphere centred at `a`. -/
def closedHemi (a : Sph n) : Set (Sph n) := {x | 0 ≤ ⟪(a : E n), (x : E n)⟫}

theorem isClosed_closedHemi (a : Sph n) : IsClosed (closedHemi a) :=
  isClosed_le continuous_const (continuous_const.inner continuous_subtype_val)

/-- Two-point symmetrization of `B` with respect to the reflection `reflS w`, moving mass to the
side `⟪w, ·⟫ ≥ 0`. -/
def tps (w : E n) (B : Set (Sph n)) : Set (Sph n) :=
  {z | (0 ≤ ⟪w, (z : E n)⟫ ∧ (z ∈ B ∨ reflS w z ∈ B)) ∨ (z ∈ B ∧ reflS w z ∈ B)}

theorem isClosed_tps (w : E n) {B : Set (Sph n)} (hB : IsClosed B) : IsClosed (tps w B) := by
  have h1 : IsClosed {z : Sph n | 0 ≤ ⟪w, (z : E n)⟫} :=
    isClosed_le continuous_const (continuous_const.inner continuous_subtype_val)
  have h2 : IsClosed (reflS w ⁻¹' B) := hB.preimage (continuous_reflS w)
  have : tps w B = ({z : Sph n | 0 ≤ ⟪w, (z : E n)⟫} ∩ (B ∪ reflS w ⁻¹' B)) ∪ (B ∩ reflS w ⁻¹' B) := by
    ext z; simp [tps]
  rw [this]
  exact (h1.inter (hB.union h2)).union (hB.inter h2)

theorem geoDist_reflS_right (w : E n) (z v : Sph n) :
    geoDist z (reflS w v) = geoDist (reflS w z) v := by
  rw [← geoDist_reflS w (reflS w z) v, reflS_reflS]

/-- Points on opposite sides: reflecting the point on the positive side brings it closer. -/
theorem geoDist_reflS_le (w : E n) {z v : Sph n} (hv : 0 ≤ ⟪w, (v : E n)⟫)
    (hz : ⟪w, (z : E n)⟫ ≤ 0) : geoDist z (reflS w v) ≤ geoDist z v := by
  apply geoDist_le_of_inner_le
  rw [inner_reflS]
  have : ⟪w, (v : E n)⟫ * ⟪w, (z : E n)⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv hz
  have : 0 ≤ -(2 * ⟪w, (v : E n)⟫ * ⟪w, (z : E n)⟫) / ‖w‖ ^ 2 :=
    div_nonneg (by linarith) (by positivity)
  rw [neg_div] at this
  linarith

/-- Two-point symmetrization does not increase neighbourhoods. -/
theorem tube_tps_subset (w : E n) (B : Set (Sph n)) (ε : ℝ) :
    tube (tps w B) ε ⊆ tps w (tube B ε) := by
  rintro z ⟨v, hv, hd⟩
  have hdR : geoDist (reflS w z) (reflS w v) ≤ ε := by rwa [geoDist_reflS]
  rcases hv with ⟨hsv, hvB | hvB⟩ | ⟨hvB, hRvB⟩
  · by_cases hsz : 0 ≤ ⟪w, (z : E n)⟫
    · exact Or.inl ⟨hsz, Or.inl ⟨v, hvB, hd⟩⟩
    · push_neg at hsz
      have h1 : geoDist z (reflS w v) ≤ ε := (geoDist_reflS_le w hsv hsz.le).trans hd
      refine Or.inr ⟨⟨v, hvB, hd⟩, ⟨v, hvB, ?_⟩⟩
      rwa [← geoDist_reflS_right]
  · by_cases hsz : 0 ≤ ⟪w, (z : E n)⟫
    · exact Or.inl ⟨hsz, Or.inr ⟨reflS w v, hvB, hdR⟩⟩
    · push_neg at hsz
      have h1 : geoDist z (reflS w v) ≤ ε := (geoDist_reflS_le w hsv hsz.le).trans hd
      exact Or.inr ⟨⟨reflS w v, hvB, h1⟩, ⟨reflS w v, hvB, hdR⟩⟩
  · exact Or.inr ⟨⟨v, hvB, hd⟩, ⟨reflS w v, hRvB, hdR⟩⟩

/-- The open positive side of the reflection hyperplane. -/
def posSide (w : E n) : Set (Sph n) := {z | 0 < ⟪w, (z : E n)⟫}

theorem measurableSet_posSide (w : E n) : MeasurableSet (posSide w) :=
  (isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)).measurableSet

theorem reflS_preimage_negSide (w : E n) :
    reflS w ⁻¹' {z | ⟪w, (z : E n)⟫ < 0} = posSide w := by
  ext z; simp [posSide, inner_reflS_left]

/-- Every set splits into its positive part and the reflection of its negative part. -/
theorem measure_split {w : E n} (hw : w ≠ 0) {X : Set (Sph n)} (hX : MeasurableSet X) :
    σ X = σ (X ∩ posSide w) + σ (reflS w ⁻¹' X ∩ posSide w) := by
  have hneg : MeasurableSet {z : Sph n | ⟪w, (z : E n)⟫ < 0} :=
    (isOpen_lt (continuous_const.inner continuous_subtype_val) continuous_const).measurableSet
  have h0 := sphereMeasure_hyperplane_eq_zero w hw
  have e1 : σ (reflS w ⁻¹' X ∩ posSide w) = σ (X ∩ {z | ⟪w, (z : E n)⟫ < 0}) := by
    rw [← reflS_preimage_negSide, ← preimage_inter, measure_reflS_preimage w (hX.inter hneg)]
  rw [e1, ← measure_inter_add_diff X (measurableSet_posSide w)]
  congr 1
  apply le_antisymm
  · calc σ (X \ posSide w) ≤ σ (X ∩ {z | ⟪w, (z : E n)⟫ < 0} ∪ {x : Sph n | ⟪w, (x : E n)⟫ = 0}) := by
          apply measure_mono
          intro z ⟨hzX, hz⟩
          simp only [posSide, mem_setOf_eq, not_lt] at hz
          rcases hz.lt_or_eq with h | h
          · exact Or.inl ⟨hzX, h⟩
          · exact Or.inr h
      _ ≤ _ := (measure_union_le _ _).trans (by rw [h0, add_zero])
  · apply measure_mono
    intro z ⟨hzX, hz⟩
    exact ⟨hzX, fun h => lt_asymm (show (0:ℝ) < _ from h) (show _ < (0:ℝ) from hz)⟩

theorem measurableSet_tps (w : E n) {B : Set (Sph n)} (hB : MeasurableSet B) :
    MeasurableSet (tps w B) := by
  have hRB : MeasurableSet (reflS w ⁻¹' B) := (continuous_reflS w).measurable hB
  have : tps w B = ({z : Sph n | 0 ≤ ⟪w, (z : E n)⟫} ∩ (B ∪ reflS w ⁻¹' B)) ∪ (B ∩ reflS w ⁻¹' B) := by
    ext z; simp [tps]
  rw [this]
  exact ((isClosed_le continuous_const (continuous_const.inner continuous_subtype_val)).measurableSet.inter
    (hB.union hRB)).union (hB.inter hRB)

theorem measure_tps {w : E n} (hw : w ≠ 0) {B : Set (Sph n)} (hB : MeasurableSet B) :
    σ (tps w B) = σ B := by
  have hRB : MeasurableSet (reflS w ⁻¹' B) := (continuous_reflS w).measurable hB
  have hT : MeasurableSet (tps w B) := measurableSet_tps w hB
  rw [measure_split hw hT, measure_split hw hB]
  have e1 : tps w B ∩ posSide w = (B ∩ posSide w) ∪ (reflS w ⁻¹' B ∩ posSide w) := by
    ext z
    simp only [tps, posSide, mem_inter_iff, mem_setOf_eq, mem_union, mem_preimage]
    by_cases hz : 0 < ⟪w, (z : E n)⟫
    · have h'' : 0 ≤ ⟪w, (z : E n)⟫ := hz.le
      tauto
    · tauto
  have e2 : reflS w ⁻¹' tps w B ∩ posSide w = (B ∩ posSide w) ∩ (reflS w ⁻¹' B ∩ posSide w) := by
    ext z
    simp only [tps, posSide, mem_inter_iff, mem_setOf_eq, mem_preimage, reflS_reflS,
      inner_reflS_left]
    by_cases hz : 0 < ⟪w, (z : E n)⟫
    · have h' : ¬ (0 ≤ -⟪w, (z : E n)⟫) := by linarith
      tauto
    · tauto
  rw [e1, e2, measure_union_add_inter _ (hRB.inter (measurableSet_posSide w))]

theorem mem_closedHemi_of_reflS {w : E n} {a z : Sph n} (ha : 0 < ⟪w, (a : E n)⟫)
    (hz : 0 ≤ ⟪w, (z : E n)⟫) (h : reflS w z ∈ closedHemi a) : z ∈ closedHemi a := by
  simp only [closedHemi, mem_setOf_eq] at h ⊢
  rw [inner_reflS] at h
  have : 0 ≤ 2 * ⟪w, (z : E n)⟫ * ⟪w, (a : E n)⟫ / ‖w‖ ^ 2 := by positivity
  linarith

/-- The gain of a symmetrization towards `a`. -/
def tpsGain (w : E n) (a : Sph n) (B : Set (Sph n)) : Set (Sph n) :=
  {z | z ∈ closedHemi a ∧ z ∉ B ∧ reflS w z ∈ B ∧ reflS w z ∉ closedHemi a}

theorem tpsGain_subset_posSide {w : E n} {a : Sph n} (ha : 0 < ⟪w, (a : E n)⟫)
    (B : Set (Sph n)) : tpsGain w a B ⊆ posSide w := by
  rintro z ⟨hz, -, -, hRz⟩
  simp only [closedHemi, mem_setOf_eq, not_le] at hz hRz
  rw [inner_reflS] at hRz
  simp only [posSide, mem_setOf_eq]
  by_contra hneg
  push_neg at hneg
  have : 2 * ⟪w, (z : E n)⟫ * ⟪w, (a : E n)⟫ / ‖w‖ ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  linarith

/-- **Symmetrizing towards `a` increases the mass in the hemisphere of `a`** by the measure of
the gain set. -/
theorem measure_tps_inter_closedHemi {w : E n} (hw : w ≠ 0) {a : Sph n}
    (ha : 0 < ⟪w, (a : E n)⟫) {B : Set (Sph n)} (hB : MeasurableSet B) :
    σ (B ∩ closedHemi a) + σ (tpsGain w a B) ≤ σ (tps w B ∩ closedHemi a) := by
  set R := reflS w
  set H := closedHemi a
  have hH : MeasurableSet H := (isClosed_closedHemi a).measurableSet
  have hR : Measurable R := (continuous_reflS w).measurable
  have hP := measurableSet_posSide w
  have hT : MeasurableSet (tps w B) := measurableSet_tps w hB
  -- the four pieces
  set L1 := (B ∪ R ⁻¹' B) ∩ H ∩ posSide w
  set L2 := B ∩ R ⁻¹' B ∩ R ⁻¹' H ∩ posSide w
  set R1 := B ∩ H ∩ posSide w
  set R2 := R ⁻¹' B ∩ R ⁻¹' H ∩ posSide w
  set D := Bᶜ ∩ R ⁻¹' B ∩ H ∩ posSide w
  set D' := Bᶜ ∩ R ⁻¹' B ∩ R ⁻¹' H ∩ posSide w
  set G := tpsGain w a B
  have mL1 : MeasurableSet L1 := ((hB.union (hR hB)).inter hH).inter hP
  have mL2 : MeasurableSet L2 := ((hB.inter (hR hB)).inter (hR hH)).inter hP
  have mR1 : MeasurableSet R1 := (hB.inter hH).inter hP
  have mD : MeasurableSet D := ((hB.compl.inter (hR hB)).inter hH).inter hP
  have mD' : MeasurableSet D' := ((hB.compl.inter (hR hB)).inter (hR hH)).inter hP
  have mG : MeasurableSet G := hH.inter (hB.compl.inter ((hR hB).inter (hR hH).compl))
  have eT : σ (tps w B ∩ H) = σ L1 + σ L2 := by
    rw [measure_split hw (hT.inter hH)]
    congr 1
    · congr 1
      ext z
      simp only [L1, tps, posSide, mem_inter_iff, mem_setOf_eq, mem_union, mem_preimage]
      by_cases hz : 0 < ⟪w, (z : E n)⟫
      · have h'' : 0 ≤ ⟪w, (z : E n)⟫ := hz.le
        tauto
      · tauto
    · congr 1
      ext z
      simp only [L2, tps, posSide, mem_inter_iff, mem_setOf_eq, mem_preimage, R, reflS_reflS,
        inner_reflS_left]
      by_cases hz : 0 < ⟪w, (z : E n)⟫
      · have h' : ¬ (0 ≤ -⟪w, (z : E n)⟫) := by linarith
        tauto
      · tauto
  have eB : σ (B ∩ H) = σ R1 + σ R2 := by
    rw [measure_split hw (hB.inter hH)]
    rfl
  have e1 : σ L1 = σ R1 + σ D := by
    rw [← measure_union _ mD]
    · congr 1
      ext z
      simp only [L1, R1, D, mem_inter_iff, mem_union, mem_preimage, mem_compl_iff]
      tauto
    · rw [Set.disjoint_left]
      rintro z ⟨⟨hzB, -⟩, -⟩ ⟨⟨⟨hzB', -⟩, -⟩, -⟩
      exact hzB' hzB
  have e2 : σ D = σ D' + σ G := by
    rw [← measure_union _ mG]
    · congr 1
      ext z
      simp only [D, D', G, tpsGain, mem_inter_iff, mem_union, mem_preimage, mem_compl_iff,
        mem_setOf_eq]
      constructor
      · rintro ⟨⟨⟨hzB, hRB⟩, hzH⟩, hz⟩
        by_cases hRH : R z ∈ H
        · exact Or.inl ⟨⟨⟨hzB, hRB⟩, hRH⟩, hz⟩
        · exact Or.inr ⟨hzH, hzB, hRB, hRH⟩
      · rintro (⟨⟨⟨hzB, hRB⟩, hRH⟩, hz⟩ | ⟨hzH, hzB, hRB, hRH⟩)
        · exact ⟨⟨⟨hzB, hRB⟩, mem_closedHemi_of_reflS ha hz.le hRH⟩, hz⟩
        · exact ⟨⟨⟨hzB, hRB⟩, hzH⟩, tpsGain_subset_posSide ha B ⟨hzH, hzB, hRB, hRH⟩⟩
    · rw [Set.disjoint_left]
      rintro z ⟨⟨-, hRH⟩, -⟩ ⟨-, -, -, hRH'⟩
      exact hRH' hRH
  have e3 : σ R2 = σ L2 + σ D' := by
    rw [← measure_union _ mD']
    · congr 1
      ext z
      simp only [R2, L2, D', mem_inter_iff, mem_union, mem_preimage, mem_compl_iff]
      tauto
    · rw [Set.disjoint_left]
      rintro z ⟨⟨⟨hzB, -⟩, -⟩, -⟩ ⟨⟨⟨hzB', -⟩, -⟩, -⟩
      exact hzB' hzB
  rw [eT, eB, e1, e2, e3]
  exact le_of_eq (by ring)

/-! ### Density points -/

/-- The sphere measure, pushed forward to `ℝ^{n+1}`. -/
def sphMeasE (n : ℕ) : Measure (E n) := (sphereMeasure n).map Subtype.val

theorem measurableEmbedding_coe_sph : MeasurableEmbedding (Subtype.val : Sph n → E n) :=
  MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet

instance : IsFiniteMeasure (sphMeasE n) := by unfold sphMeasE; infer_instance

theorem sphMeasE_apply (s : Set (E n)) : sphMeasE n s = σ (Subtype.val ⁻¹' s) :=
  measurableEmbedding_coe_sph.map_apply _ _

/-- Almost every point of a set of positive measure is a density point. -/
theorem exists_density_point {P : Set (Sph n)} (hP : MeasurableSet P) (hP0 : σ P ≠ 0) :
    ∃ x ∈ P, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      σ (Subtype.val ⁻¹' closedBall (x : E n) r) <
        2 * σ (P ∩ Subtype.val ⁻¹' closedBall (x : E n) r) := by
  set μ := sphMeasE n
  set s : Set (E n) := Subtype.val '' P
  have hs : MeasurableSet s := measurableEmbedding_coe_sph.measurableSet_image.2 hP
  have hpre : Subtype.val ⁻¹' s = P := Subtype.val_injective.preimage_image P
  have hμs : μ.restrict s ≠ 0 := by
    intro h
    have := congrArg (fun ν : Measure (E n) => ν univ) h
    simp only [Measure.restrict_apply MeasurableSet.univ, univ_inter, Measure.coe_zero,
      Pi.zero_apply] at this
    rw [sphMeasE_apply, hpre] at this
    exact hP0 this
  haveI : (ae (μ.restrict s)).NeBot := ae_neBot.2 hμs
  obtain ⟨x₀, hlim, hx₀⟩ := ((Besicovitch.ae_tendsto_measure_inter_div μ s).and
    (ae_restrict_mem hs)).exists
  obtain ⟨x, hxP, rfl⟩ := hx₀
  refine ⟨x, hxP, ?_⟩
  filter_upwards [(tendsto_order.1 hlim).1 (1 / 2) (by norm_num)] with r hr
  have hsub : μ (s ∩ closedBall (x : E n) r) ≤ μ (closedBall (x : E n) r) :=
    measure_mono inter_subset_right
  have hb0 : μ (closedBall (x : E n) r) ≠ 0 := by
    intro h0
    have hs0 : μ (s ∩ closedBall (x : E n) r) = 0 := le_antisymm (h0 ▸ hsub) (zero_le _)
    rw [h0, hs0, ENNReal.zero_div] at hr
    exact absurd hr (by norm_num)
  have hbt : μ (closedBall (x : E n) r) ≠ ⊤ := measure_ne_top _ _
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl hb0) (Or.inl hbt)] at hr
  have e1 : μ (closedBall (x : E n) r) = σ (Subtype.val ⁻¹' closedBall (x : E n) r) :=
    sphMeasE_apply _
  have e2 : μ (s ∩ closedBall (x : E n) r) = σ (P ∩ Subtype.val ⁻¹' closedBall (x : E n) r) := by
    rw [sphMeasE_apply, preimage_inter, hpre]
  rw [e1, e2] at hr
  calc σ (Subtype.val ⁻¹' closedBall (x : E n) r)
      = 2 * (1 / 2 * σ (Subtype.val ⁻¹' closedBall (x : E n) r)) := by
        rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ < 2 * σ (P ∩ Subtype.val ⁻¹' closedBall (x : E n) r) :=
        ENNReal.mul_lt_mul_right two_ne_zero ENNReal.ofNat_ne_top hr

theorem reflS_sub_self (x y : Sph n) : reflS ((x : E n) - (y : E n)) x = y := by
  apply Subtype.ext
  simp only [reflS, coe_rotSph, reflE]
  exact Submodule.reflection_sub (by simp)

theorem reflS_preimage_ball (w : E n) (x : Sph n) (r : ℝ) :
    reflS w ⁻¹' (Subtype.val ⁻¹' closedBall (reflS w x : E n) r) =
      Subtype.val ⁻¹' closedBall (x : E n) r := by
  ext z
  simp only [mem_preimage, mem_closedBall, reflS, coe_rotSph]
  rw [LinearIsometryEquiv.dist_map]

/-- **Density argument.**  If `P` and `Q` have positive measure, some reflection exchanging a
point of `P` with a point of `Q` maps a part of `P` of positive measure into `Q`. -/
theorem exists_reflS_pos {P Q : Set (Sph n)} (hP : MeasurableSet P) (hQ : MeasurableSet Q)
    (hP0 : σ P ≠ 0) (hQ0 : σ Q ≠ 0) :
    ∃ x ∈ P, ∃ y ∈ Q, σ (P ∩ reflS ((x : E n) - (y : E n)) ⁻¹' Q) ≠ 0 := by
  obtain ⟨x, hxP, hx⟩ := exists_density_point hP hP0
  obtain ⟨y, hyQ, hy⟩ := exists_density_point hQ hQ0
  obtain ⟨r, hrx, hry⟩ := (hx.and hy).exists
  refine ⟨x, hxP, y, hyQ, fun h0 => ?_⟩
  set w : E n := (x : E n) - (y : E n)
  set R := reflS w
  set Bx := Subtype.val ⁻¹' closedBall (x : E n) r
  set By := Subtype.val ⁻¹' closedBall (y : E n) r
  have hball : ∀ z : E n, MeasurableSet (Subtype.val ⁻¹' closedBall z r : Set (Sph n)) :=
    fun z => measurableSet_closedBall.preimage measurable_subtype_coe
  have hRB : R ⁻¹' By = Bx := by
    have := reflS_preimage_ball w x r
    rwa [reflS_sub_self] at this
  have hR : Measurable R := (continuous_reflS w).measurable
  set X := P ∩ Bx
  set Y := R ⁻¹' (Q ∩ By)
  have hY : σ Y = σ (Q ∩ By) := measure_reflS_preimage w (hQ.inter (hball _))
  have hBy : σ By = σ Bx := by rw [← hRB, measure_reflS_preimage w (hball _)]
  have hXY : X ∩ Y ⊆ P ∩ R ⁻¹' Q := by
    rintro z ⟨⟨hz, -⟩, hz', -⟩
    exact ⟨hz, hz'⟩
  have hXY0 : σ (X ∩ Y) = 0 := measure_mono_null hXY h0
  have hU : X ∪ Y ⊆ Bx := by
    rintro z (⟨-, hz⟩ | ⟨-, hz⟩)
    · exact hz
    · rw [← hRB]; exact hz
  have hsum : σ X + σ Y ≤ σ Bx := by
    rw [← measure_union_add_inter _ (hR (hQ.inter (hball _))), hXY0, add_zero]
    exact measure_mono hU
  have h1 : σ Bx < 2 * σ X := hrx
  have h2 : σ Bx < 2 * σ Y := by rw [hY, ← hBy]; exact hry
  have := ENNReal.add_lt_add h1 h2
  rw [← mul_add] at this
  have h3 : 2 * (σ X + σ Y) ≤ 2 * σ Bx := mul_le_mul_right hsum 2
  rw [← two_mul] at this
  exact lt_irrefl _ (this.trans_le h3)

/-! ### Compactness and the extremal argument -/

/-- Chordally close points are geodesically close. -/
theorem exists_dist_lt_geoDist_lt {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x y : Sph n, dist x y < δ → geoDist x y < η := by
  have hu := CompactSpace.uniformContinuous_of_continuous (continuous_geoDist (n := n))
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 hu η hη
  refine ⟨δ, hδ, fun x y hxy => ?_⟩
  have := @h (x, y) (y, y) (by simpa [Prod.dist_eq] using hxy)
  have hyy : geoDist y y = 0 := InnerProductGeometry.angle_self (coe_sph_ne_zero y)
  simp only [hyy, Real.dist_eq, sub_zero] at this
  exact (le_abs_self _).trans_lt this

theorem tube_subset_tube_add {K K' : Set (Sph n)} {η : ℝ} (h : K ⊆ tube K' η) (ε : ℝ) :
    tube K ε ⊆ tube K' (ε + η) := by
  rintro x ⟨y, hy, hxy⟩
  obtain ⟨z, hz, hyz⟩ := h hy
  exact ⟨z, hz, (geoDist_triangle x y z).trans (add_le_add hxy hyz)⟩

/-- Hausdorff convergence of compact sets, in terms of geodesic tubes. -/
theorem eventually_subset_tube {K : ℕ → TopologicalSpace.NonemptyCompacts (Sph n)}
    {K₀ : TopologicalSpace.NonemptyCompacts (Sph n)} (h : Tendsto K atTop (𝓝 K₀)) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ j in atTop, (K j : Set (Sph n)) ⊆ tube K₀ η ∧ (K₀ : Set (Sph n)) ⊆ tube (K j) η := by
  obtain ⟨δ, hδ, hgeo⟩ := exists_dist_lt_geoDist_lt (n := n) hη
  filter_upwards [Metric.tendsto_nhds.1 h δ hδ] with j hj
  rw [Metric.NonemptyCompacts.dist_eq] at hj
  have hfin : hausdorffEDist (K j : Set (Sph n)) (K₀ : Set (Sph n)) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (K j).nonempty K₀.nonempty
      (K j).isCompact.isBounded K₀.isCompact.isBounded
  constructor
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hx hj hfin
    exact ⟨y, hy, (hgeo x y hxy).le⟩
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt' hy hj hfin
    exact ⟨x, hx, (hgeo y x (by rwa [dist_comm])).le⟩

/-- The compact sets that are at least as large as the hemisphere and have neighbourhoods no
larger than those of `A`. -/
def goodSet (A : Set (Sph n)) (a : Sph n) : Set (TopologicalSpace.NonemptyCompacts (Sph n)) :=
  {K | σ (closedHemi a) ≤ σ (K : Set (Sph n)) ∧ ∀ ε > 0, σ (tube (K : Set (Sph n)) ε) ≤ σ (tube A ε)}

theorem isClosed_goodSet {A : Set (Sph n)} (hA : IsClosed A) (a : Sph n) :
    IsClosed (goodSet A a) := by
  refine IsSeqClosed.isClosed fun K K₀ hK hlim => ⟨?_, fun ε hε => ?_⟩
  · rw [← tube_zero_eq (K₀ : Set (Sph n)), measure_tube_eq_iInf K₀.isCompact.isClosed]
    refine le_iInf fun m => ?_
    obtain ⟨j, hj, -⟩ := (eventually_subset_tube hlim (η := 0 + 1 / ((m : ℝ) + 1))
      (by positivity)).exists
    exact (hK j).1.trans (measure_mono hj)
  · rw [measure_tube_eq_iInf hA]
    refine le_iInf fun m => ?_
    obtain ⟨j, -, hj⟩ := (eventually_subset_tube hlim (η := 1 / ((m : ℝ) + 1))
      (by positivity)).exists
    exact (measure_mono (tube_subset_tube_add hj ε)).trans ((hK j).2 _ (by positivity))

/-- The extremal set: a member of `goodSet` with the largest mass in the hemisphere. -/
theorem exists_max_goodSet {A : Set (Sph n)} (hA : IsClosed A) (a : Sph n)
    (hne : (goodSet A a).Nonempty) :
    ∃ K ∈ goodSet A a, ∀ K' ∈ goodSet A a,
      σ ((K' : Set (Sph n)) ∩ closedHemi a) ≤ σ ((K : Set (Sph n)) ∩ closedHemi a) := by
  set S := goodSet A a
  set f : TopologicalSpace.NonemptyCompacts (Sph n) → ℝ≥0∞ :=
    fun K => σ ((K : Set (Sph n)) ∩ closedHemi a)
  have hS : IsCompact S := (isClosed_goodSet hA a).isCompact
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sSup (hne.image f) (OrderTop.bddAbove _)
  choose K hKS hKu using huS
  obtain ⟨K₀, hK₀S, φ, hφ, hlim⟩ := hS.tendsto_subseq hKS
  refine ⟨K₀, hK₀S, fun K' hK' => ?_⟩
  have hsup : f K' ≤ sSup (f '' S) := le_sSup ⟨K', hK', rfl⟩
  refine hsup.trans ?_
  rw [measure_inter_tube_eq_iInf K₀.isCompact.isClosed (isClosed_closedHemi a).measurableSet]
  refine le_iInf fun m => ?_
  have hlim' : Tendsto (fun j => f (K (φ j))) atTop (𝓝 (sSup (f '' S))) := by
    have : (fun j => f (K (φ j))) = u ∘ φ := funext fun j => hKu (φ j)
    rw [this]
    exact hu.comp hφ.tendsto_atTop
  refine le_of_tendsto hlim' ?_
  filter_upwards [eventually_subset_tube hlim (η := 0 + 1 / ((m : ℝ) + 1)) (by positivity)]
    with j hj
  exact measure_mono (inter_subset_inter_left _ hj.1)

/-- The open hemisphere. -/
def openHemi (a : Sph n) : Set (Sph n) := {x | 0 < ⟪(a : E n), (x : E n)⟫}

theorem isOpen_openHemi (a : Sph n) : IsOpen (openHemi a) :=
  isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)

theorem openHemi_subset_closedHemi (a : Sph n) : openHemi a ⊆ closedHemi a :=
  fun _ hx => le_of_lt (show (0 : ℝ) < _ from hx)

theorem closedHemi_subset_closure (a : Sph n) : closedHemi a ⊆ closure (openHemi a) := by
  intro z hz
  rcases (show 0 ≤ ⟪(a : E n), (z : E n)⟫ from hz).lt_or_eq with h | h
  · exact subset_closure h
  · -- move along the great circle from `z` towards `a`
    have hza : ⟪(z : E n), (a : E n)⟫ = 0 := by rw [real_inner_comm]; exact h.symm
    have hnorm : ∀ t : ℝ, ‖Real.cos t • (z : E n) + Real.sin t • (a : E n)‖ = 1 := by
      intro t
      have h2 : ‖Real.cos t • (z : E n) + Real.sin t • (a : E n)‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
          hza, norm_coe_sph, norm_coe_sph, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one,
          sq_abs, sq_abs]
        nlinarith [Real.sin_sq_add_cos_sq t]
      have h0 := norm_nonneg (Real.cos t • (z : E n) + Real.sin t • (a : E n))
      exact le_antisymm (by nlinarith) (by nlinarith)
    let c : ℝ → Sph n := fun t => ⟨Real.cos t • (z : E n) + Real.sin t • (a : E n), by
      rw [mem_sphere_zero_iff_norm]; exact hnorm t⟩
    have hc : Continuous c := by
      apply Continuous.subtype_mk
      fun_prop
    have hc0 : c 0 = z := Subtype.ext (by simp [c])
    have hlim : Tendsto c (𝓝[>] 0) (𝓝 z) := hc0 ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    show 0 < ⟪(a : E n), Real.cos t • (z : E n) + Real.sin t • (a : E n)⟫
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ← h,
      real_inner_self_eq_norm_sq, norm_coe_sph]
    have := Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (by linarith [Real.pi_gt_three]))
    simpa using this

theorem measure_closedHemi_ne_zero (a : Sph n) : σ (closedHemi a) ≠ 0 := by
  haveI : (sphereMeasure n).IsOpenPosMeasure := by unfold sphereMeasure; infer_instance
  refine ne_of_gt (lt_of_lt_of_le ((isOpen_openHemi a).measure_pos _ ⟨a, ?_⟩)
    (measure_mono (openHemi_subset_closedHemi a)))
  show 0 < ⟪(a : E n), (a : E n)⟫
  rw [real_inner_self_eq_norm_sq, norm_coe_sph]; norm_num

/-- **Lévy's isoperimetric inequality on the sphere (half-measure case).**  A closed set of
measure at least that of a hemisphere has `ε`-neighbourhoods at least as large as those of the
hemisphere. -/
theorem levy_hemi (a : Sph n) {A : Set (Sph n)} (hA : IsClosed A)
    (hAH : σ (closedHemi a) ≤ σ A) {ε : ℝ} (hε : 0 < ε) :
    σ (tube (closedHemi a) ε) ≤ σ (tube A ε) := by
  haveI : (sphereMeasure n).IsOpenPosMeasure := by unfold sphereMeasure; infer_instance
  set H := closedHemi a
  have hH : MeasurableSet H := (isClosed_closedHemi a).measurableSet
  have hH0 := measure_closedHemi_ne_zero a
  have hAne : A.Nonempty := nonempty_of_measure_ne_zero (ne_bot_of_le_ne_bot hH0 hAH)
  set KA : TopologicalSpace.NonemptyCompacts (Sph n) := ⟨⟨A, hA.isCompact⟩, hAne⟩
  have hKA : KA ∈ goodSet A a := ⟨hAH, fun ε _ => le_rfl⟩
  obtain ⟨K, ⟨hKH, hKt⟩, hKmax⟩ := exists_max_goodSet hA a ⟨KA, hKA⟩
  have hKc : IsClosed (K : Set (Sph n)) := K.isCompact.isClosed
  have hKm : MeasurableSet (K : Set (Sph n)) := hKc.measurableSet
  -- the hemisphere is contained in `K` up to a null set
  have hnull : σ (H \ K) = 0 := by
    by_contra hP0
    set P := H \ (K : Set (Sph n))
    set Q := (K : Set (Sph n)) \ H
    have hPm : MeasurableSet P := hH.diff hKm
    have hQm : MeasurableSet Q := hKm.diff hH
    have hQ0 : σ Q ≠ 0 := by
      have e1 := measure_inter_add_diff (μ := sphereMeasure n) (K : Set (Sph n)) hH
      have e2 := measure_inter_add_diff (μ := sphereMeasure n) H hKm
      rw [inter_comm] at e2
      have hle : σ ((K : Set (Sph n)) ∩ H) + σ P ≤ σ ((K : Set (Sph n)) ∩ H) + σ Q := by
        rw [e1, e2]; exact hKH
      exact ne_bot_of_le_ne_bot hP0
        ((ENNReal.add_le_add_iff_left (measure_ne_top _ _)).1 hle)
    obtain ⟨x, hxP, y, hyQ, hpos⟩ := exists_reflS_pos hPm hQm hP0 hQ0
    set w : E n := (x : E n) - (y : E n)
    have ha : 0 < ⟪w, (a : E n)⟫ := by
      have hx : 0 ≤ ⟪(x : E n), (a : E n)⟫ := by rw [real_inner_comm]; exact hxP.1
      have hy : ⟪(y : E n), (a : E n)⟫ < 0 := by
        rw [real_inner_comm]; exact lt_of_not_ge hyQ.2
      show 0 < ⟪(x : E n) - (y : E n), (a : E n)⟫
      rw [inner_sub_left]; linarith
    have hw : w ≠ 0 := by
      intro h0
      rw [h0, inner_zero_left] at ha
      exact lt_irrefl _ ha
    set T := tps w (K : Set (Sph n))
    have hTc : IsClosed T := isClosed_tps w hKc
    have hTμ : σ T = σ (K : Set (Sph n)) := measure_tps hw hKm
    have hTne : T.Nonempty :=
      nonempty_of_measure_ne_zero (by rw [hTμ]; exact ne_bot_of_le_ne_bot hH0 hKH)
    set KT : TopologicalSpace.NonemptyCompacts (Sph n) := ⟨⟨T, hTc.isCompact⟩, hTne⟩
    have hKT : KT ∈ goodSet A a := by
      refine ⟨hTμ ▸ hKH, fun ε hε => ?_⟩
      calc σ (tube T ε) ≤ σ (tps w (tube (K : Set (Sph n)) ε)) :=
            measure_mono (tube_tps_subset w _ ε)
        _ = σ (tube (K : Set (Sph n)) ε) := measure_tps hw (isClosed_tube hKc ε).measurableSet
        _ ≤ σ (tube A ε) := hKt ε hε
    have hgain := measure_tps_inter_closedHemi hw ha hKm
    have hmax := hKmax KT hKT
    have hG : tpsGain w a (K : Set (Sph n)) = P ∩ reflS w ⁻¹' Q := by
      ext z
      simp only [tpsGain, P, Q, mem_inter_iff, mem_diff, mem_preimage, mem_setOf_eq]
      tauto
    rw [hG] at hgain
    have h3 : σ ((K : Set (Sph n)) ∩ H) + σ (P ∩ reflS w ⁻¹' Q) ≤ σ ((K : Set (Sph n)) ∩ H) + 0 :=
      by rw [add_zero]; exact hgain.trans hmax
    exact hpos (nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left (measure_ne_top _ _)).1 h3))
  -- hence the hemisphere is contained in `K`
  have hsub : H ⊆ K := by
    have hopen : openHemi a ⊆ K := by
      intro z hz
      by_contra hzK
      have hV : IsOpen (openHemi a ∩ (K : Set (Sph n))ᶜ) := (isOpen_openHemi a).inter hKc.isOpen_compl
      have := hV.measure_pos (sphereMeasure n) ⟨z, hz, hzK⟩
      exact (ne_of_gt this) (measure_mono_null
        (show openHemi a ∩ (K : Set (Sph n))ᶜ ⊆ H \ K from
          fun x hx => ⟨openHemi_subset_closedHemi a hx.1, hx.2⟩) hnull)
    exact (closedHemi_subset_closure a).trans (closure_minimal hopen hKc)
  exact (measure_mono (tube_mono hsub ε)).trans (hKt ε hε)

end Waist
