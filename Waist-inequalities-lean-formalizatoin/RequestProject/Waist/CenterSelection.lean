module

public import RequestProject.Waist.ThinCenters
public import RequestProject.Waist.Levy
public import RequestProject.Waist.HemisphereCase
public import RequestProject.Waist.CapQuasiconcave

/-!
# Continuous choice of centers (Klartag's §4, on the sphere)

This file proves the analytic step `klartag_centers_sphere` of the localization argument,
following Klartag's choice of centers for log-concave measures (arXiv:1608.04121, §4), with the
`sin`-concave structure of the sphere in place of log-concavity.

* **Center sets.**  For a piece `S` (open, with convex cone) the set of *good centers*
  `C(S)` consists of the points `x ∈ S` with the local waist estimate
  `W(r) · vol S ≤ vol 𝕊ⁿ · vol(S ∩ (x + min (r + a) (π/2))) + b · vol S` for all `r`
  (`IsGoodCenter`).  The cone over `C(S)` is convex (`convex_centerCone`): each condition is a
  superlevel set of `x ↦ vol(S ∩ (x + ρ))` with `ρ ≤ π/2`, and these superlevel sets are convex
  by the key lemma `sphereMeasure_inter_tube_quasiconcave` (the spherical counterpart of the
  Prékopa–Leindler step `x ↦ ν(x + rV)` log-concave in Klartag's proof).
* **Non-empty, stable center sets.**  The center from the `sin`-concave maximum
  (`thin_pancake_centers`, i.e. the maximum of the `sin^{n-k}`-concave section function, as for
  the maximum of a log-concave density in Klartag's Lemma 5.1) is moved to a nearby point of the
  piece, which is then a good center with room to spare (`exists_good_center_params`); good
  centers with room to spare stay good centers for all pieces close in measure
  (`isGoodCenter_of_measure_symmDiff_le`, `mem_of_measure_diff_lt`).
* **Selection.**  The pieces are topologized by the pseudometric `vol(S ∆ T)` (`VolSets`); the
  partition-of-unity selection theorem (Michael's theorem for open-graph maps,
  `exists_continuous_forall_mem_convex_of_local_const`) gives a continuous selection of the
  center cones, hence a continuous center map.
-/

@[expose] public section

noncomputable section

namespace Waist

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

/-! ### The key lemma -/

/-- A *polyhedral piece*: the intersection of finitely many open hemispheres.  All pieces of the
partitions used here are of this form (`isPolyPiece_piece`). -/
def IsPolyPiece (P : Set (Sph n)) : Prop :=
  ∃ A : Finset (E n), P = {u : Sph n | ∀ a ∈ A, 0 < ⟪a, (u : E n)⟫}

theorem exists_finset_pieceE (q : List Bool → E n) :
    ∀ (w pre : List Bool), ∃ A : Finset (E n), pieceE q pre w = {y | ∀ a ∈ A, 0 < ⟪a, y⟫}
  | [], pre => ⟨∅, by ext y; simp [pieceE]⟩
  | b :: w, pre => by
    classical
    obtain ⟨A, hA⟩ := exists_finset_pieceE q w (pre ++ [b])
    refine ⟨insert (if b then -q pre else q pre) A, ?_⟩
    ext y
    simp only [pieceE, hA, Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_insert,
      forall_eq_or_imp]
    cases b <;> simp [side, inner_neg_left]

theorem isPolyPiece_piece {i : ℕ} (p : PartitionSpace n i) (w : List Bool) :
    IsPolyPiece (piece p w) := by
  obtain ⟨A, hA⟩ := exists_finset_pieceE p.ext w []
  exact ⟨A, by ext u; simp [piece, hA]⟩

theorem IsPolyPiece.isOpen {P : Set (Sph n)} (h : IsPolyPiece P) : IsOpen P := by
  obtain ⟨A, rfl⟩ := h
  have : {u : Sph n | ∀ a ∈ A, 0 < ⟪a, (u : E n)⟫} =
      ⋂ a ∈ A, {u : Sph n | 0 < ⟪a, (u : E n)⟫} := by
    ext; simp
  rw [this]
  exact isOpen_biInter_finset fun a _ =>
    isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)

/-- **Quasi-concavity of cap volumes on a thin polyhedral piece, radii `0 ≤ r < π/2`.**  This is
the only remaining unproved step (the case `r = π/2` is
`sphereMeasure_inter_hemisphere_quasiconcave`, and `r < 0` is trivial).  There is `δ₀ > 0` such that
for every polyhedral `P ⊆ 𝕊ⁿ` with convex cone lying in the geodesic `δ₀`-neighbourhood of a great
`k`-sphere (`k < n`), every `x, y ∈ P`, every `z` on the geodesic segment from `x` to `y` and every
radius `0 ≤ r < π/2`, the cap of radius `r` around `z` carries at least as much of `P` as the
smaller of the caps around `x` and `y`. -/
theorem sphereMeasure_inter_tube_quasiconcave_lt {k : ℕ} (hk0 : 0 < k) (hk : k < n) :
    ∃ δ₀ > 0, ∀ {P : Set (Sph n)}, IsPolyPiece P → Convex ℝ (cone P) → SphPancake k δ₀ P →
      ∀ {x y z : Sph n}, x ∈ P → y ∈ P →
      (∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ (z : E n) = s • (x : E n) + t • (y : E n)) →
      ∀ {r : ℝ}, 0 ≤ r → r < Real.pi / 2 →
      min (sphereMeasure n (P ∩ tube {x} r)) (sphereMeasure n (P ∩ tube {y} r)) ≤
        sphereMeasure n (P ∩ tube {z} r) := by
  refine ⟨1, one_pos, fun hP hc _ x y z hx hy hz r hr0 hr => ?_⟩
  obtain ⟨A, hA⟩ := hP
  exact CapQC.sphereMeasure_inter_cap_quasiconcave_poly (by omega) hA hc hx hy hz hr0 hr

theorem tube_singleton_of_neg {x : Sph n} {r : ℝ} (hr : r < 0) : tube {x} r = ∅ := by
  ext u
  simp only [tube, mem_singleton_iff, exists_eq_left, mem_setOf_eq, mem_empty_iff_false,
    iff_false, not_le]
  exact hr.trans_le (InnerProductGeometry.angle_nonneg _ _)

/-- **Quasi-concavity of cap volumes on a thin polyhedral piece** (the spherical counterpart of the
Prékopa–Leindler step in Klartag's choice of centers).  Only thin polyhedral pieces are needed
(the pieces of the partitions are finite intersections of open hemispheres): there is
`δ₀ > 0` such that for every polyhedral `P ⊆ 𝕊ⁿ` with convex cone lying in the geodesic `δ₀`-neighbourhood
of a great `k`-sphere (`k < n`), every `x, y ∈ P`, every `z` on the geodesic segment from `x` to `y`
and every radius `r ≤ π/2`, the cap of radius `r` around `z` carries at least as much of `P` as the
smaller of the caps around `x` and `y`.

The case `r = π/2` is proved in `sphereMeasure_inter_hemisphere_quasiconcave` (for every measurable
piece with convex cone), the case `r < 0` is trivial, and the case `0 ≤ r < π/2` is
`sphereMeasure_inter_tube_quasiconcave_lt`. -/
theorem sphereMeasure_inter_tube_quasiconcave {k : ℕ} (hk0 : 0 < k) (hk : k < n) :
    ∃ δ₀ > 0, ∀ {P : Set (Sph n)}, IsPolyPiece P → Convex ℝ (cone P) → SphPancake k δ₀ P →
      ∀ {x y z : Sph n}, x ∈ P → y ∈ P →
      (∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ (z : E n) = s • (x : E n) + t • (y : E n)) →
      ∀ {r : ℝ}, r ≤ Real.pi / 2 →
      min (sphereMeasure n (P ∩ tube {x} r)) (sphereMeasure n (P ∩ tube {y} r)) ≤
        sphereMeasure n (P ∩ tube {z} r) := by
  obtain ⟨δ₀, hδ₀, hlt⟩ := sphereMeasure_inter_tube_quasiconcave_lt (n := n) hk0 hk
  refine ⟨δ₀, hδ₀, fun hP hc hp x y z hx hy hz r hr => ?_⟩
  rcases lt_or_ge r 0 with hr0 | hr0
  · simp [tube_singleton_of_neg hr0]
  rcases hr.lt_or_eq with hr | rfl
  · exact hlt hP hc hp hx hy hz hr0 hr
  · exact sphereMeasure_inter_hemisphere_quasiconcave hP.isOpen.measurableSet hc hx hy hz

/-! ### Good centers -/

/-- `x` is a good center of `S` with radius slack `a` and error `b`. -/
def IsGoodCenter (k : ℕ) (a b : ℝ) (S : Set (Sph n)) (x : Sph n) : Prop :=
  ∀ r : ℝ, waistProfile n k r * sphereMeasure n S ≤
    sphereMeasure n univ * sphereMeasure n (S ∩ tube {x} (min (r + a) (Real.pi / 2))) +
      ENNReal.ofReal b * sphereMeasure n S

/-- The cone over the good centers of `S` lying in `S`. -/
def centerCone (k : ℕ) (a b : ℝ) (S : Set (Sph n)) : Set (E n) :=
  {v | ∃ t : ℝ, 0 < t ∧ ∃ x ∈ S, IsGoodCenter k a b S x ∧ v = t • (x : E n)}

theorem convex_centerCone {k : ℕ} (hk0 : 0 < k) (hk : k < n) {a b : ℝ} {S : Set (Sph n)} (hSpoly : IsPolyPiece S)
    (hSc : Convex ℝ (cone S))
    (hSp : SphPancake k (sphereMeasure_inter_tube_quasiconcave hk0 hk).choose S) :
    Convex ℝ (centerCone k a b S) := by
  rintro _ ⟨t, ht, x, hx, hgx, rfl⟩ _ ⟨s, hs, y, hy, hgy, rfl⟩ α β hα hβ hαβ
  have hxc : t • (x : E n) ∈ cone S := ⟨t, ht, x, hx, rfl⟩
  have hyc : s • (y : E n) ∈ cone S := ⟨s, hs, y, hy, rfl⟩
  obtain ⟨τ, hτ, z, hz, hzeq⟩ := hSc hxc hyc hα hβ hαβ
  refine ⟨τ, hτ, z, hz, fun r => ?_, hzeq⟩
  have hzxy : (z : E n) = (α * t / τ) • (x : E n) + (β * s / τ) • (y : E n) := by
    have := congrArg (fun v => τ⁻¹ • v) hzeq
    simp only [smul_smul, inv_mul_cancel₀ hτ.ne', one_smul, smul_add] at this
    rw [← this]
    congr 1 <;> ring_nf
  have hq := (sphereMeasure_inter_tube_quasiconcave hk0 hk).choose_spec.2 hSpoly hSc hSp hx hy
    ⟨α * t / τ, β * s / τ, by positivity, by positivity, hzxy⟩
    (r := min (r + a) (Real.pi / 2)) (min_le_right _ _)
  rcases le_total (sphereMeasure n (S ∩ tube {x} (min (r + a) (Real.pi / 2))))
      (sphereMeasure n (S ∩ tube {y} (min (r + a) (Real.pi / 2)))) with h | h
  · rw [min_eq_left h] at hq
    exact (hgx r).trans (by gcongr)
  · rw [min_eq_right h] at hq
    exact (hgy r).trans (by gcongr)

theorem isOpenPosMeasure_sphereMeasure' (n : ℕ) : (sphereMeasure n).IsOpenPosMeasure := by
  unfold sphereMeasure; infer_instance

/-- Normalization of a vector to the unit sphere (`basePoint` for the zero vector). -/
def sphNormalize (v : E n) : Sph n :=
  if hv : v = 0 then basePoint n else ⟨‖v‖⁻¹ • v, by simp [norm_smul, hv]⟩

theorem coe_sphNormalize {v : E n} (hv : v ≠ 0) : (sphNormalize v : E n) = ‖v‖⁻¹ • v := by
  simp [sphNormalize, hv]

theorem continuousAt_sphNormalize {v : E n} (hv : v ≠ 0) : ContinuousAt sphNormalize v := by
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  have hev : (fun u : E n => ‖u‖⁻¹ • u) =ᶠ[𝓝 v] (Subtype.val ∘ sphNormalize) := by
    filter_upwards [isOpen_ne.mem_nhds hv] with u hu
    simp [coe_sphNormalize hu]
  refine ContinuousAt.congr ?_ hev
  exact (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 hv)).smul continuousAt_id

theorem sphNormalize_smul {t : ℝ} (ht : 0 < t) (x : Sph n) :
    sphNormalize (t • (x : E n)) = x := by
  have hne : t • (x : E n) ≠ 0 := smul_ne_zero ht.ne' (coe_sph_ne_zero x)
  ext1
  rw [coe_sphNormalize hne, norm_smul, norm_coe_sph, Real.norm_eq_abs, abs_of_pos ht, mul_one,
    smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

theorem centerCone_ne_zero {k : ℕ} {a b : ℝ} {S : Set (Sph n)} {v : E n}
    (hv : v ∈ centerCone k a b S) : v ≠ 0 := by
  obtain ⟨t, ht, x, -, -, rfl⟩ := hv
  exact smul_ne_zero ht.ne' (coe_sph_ne_zero x)

theorem sphNormalize_mem_of_mem_centerCone {k : ℕ} {a b : ℝ} {S : Set (Sph n)} {v : E n}
    (hv : v ∈ centerCone k a b S) :
    sphNormalize v ∈ S ∧ IsGoodCenter k a b S (sphNormalize v) := by
  obtain ⟨t, ht, x, hx, hg, rfl⟩ := hv
  rw [sphNormalize_smul ht]
  exact ⟨hx, hg⟩

/-! ### Stability of good centers -/

theorem isGoodCenter_of_measure_symmDiff_le {k : ℕ} {a b₀ b : ℝ} (hb₀ : 0 ≤ b₀) (hb : b₀ ≤ b)
    {S S₀ : Set (Sph n)} {x : Sph n}
    (h₀ : IsGoodCenter k a b₀ S₀ x)
    (hD : (2 * sphereMeasure n univ + ENNReal.ofReal b₀) * sphereMeasure n (symmDiff S S₀) ≤
      ENNReal.ofReal (b - b₀) * sphereMeasure n S) :
    IsGoodCenter k a b S x := by
  intro r
  set T := tube {x} (min (r + a) (Real.pi / 2))
  set D := sphereMeasure n (symmDiff S S₀)
  set σu := sphereMeasure n univ
  have hW : waistProfile n k r ≤ σu := measure_mono (subset_univ _)
  have hsub : ∀ A B : Set (Sph n), A ⊆ B ∪ symmDiff S S₀ →
      sphereMeasure n A ≤ sphereMeasure n B + D := fun A B h =>
    (measure_mono h).trans (measure_union_le _ _)
  have h1 : sphereMeasure n S ≤ sphereMeasure n S₀ + D :=
    hsub _ _ (fun y hy => by by_cases h : y ∈ S₀ <;> simp_all [symmDiff, mem_union, mem_diff])
  have h2 : sphereMeasure n S₀ ≤ sphereMeasure n S + D :=
    hsub _ _ (fun y hy => by by_cases h : y ∈ S <;> simp_all [symmDiff, mem_union, mem_diff])
  have h3 : sphereMeasure n (S₀ ∩ T) ≤ sphereMeasure n (S ∩ T) + D :=
    hsub _ _ (fun y hy => by
      by_cases h : y ∈ S <;> simp_all [symmDiff, mem_union, mem_diff, mem_inter_iff])
  have hsplit : ENNReal.ofReal b = ENNReal.ofReal b₀ + ENNReal.ofReal (b - b₀) := by
    rw [← ENNReal.ofReal_add hb₀ (by linarith)]; ring_nf
  calc waistProfile n k r * sphereMeasure n S
      ≤ waistProfile n k r * (sphereMeasure n S₀ + D) := by gcongr
    _ = waistProfile n k r * sphereMeasure n S₀ + waistProfile n k r * D := by ring
    _ ≤ (σu * sphereMeasure n (S₀ ∩ T) + ENNReal.ofReal b₀ * sphereMeasure n S₀) + σu * D :=
        add_le_add (h₀ r) (by gcongr)
    _ ≤ (σu * (sphereMeasure n (S ∩ T) + D) + ENNReal.ofReal b₀ * (sphereMeasure n S + D)) +
          σu * D := by gcongr
    _ = σu * sphereMeasure n (S ∩ T) + ENNReal.ofReal b₀ * sphereMeasure n S +
          (2 * σu + ENNReal.ofReal b₀) * D := by ring
    _ ≤ σu * sphereMeasure n (S ∩ T) + ENNReal.ofReal b₀ * sphereMeasure n S +
          ENNReal.ofReal (b - b₀) * sphereMeasure n S := by gcongr
    _ = σu * sphereMeasure n (S ∩ T) + ENNReal.ofReal b * sphereMeasure n S := by
        rw [hsplit]; ring

theorem isOpen_cone {S : Set (Sph n)} (hS : IsOpen S) : IsOpen (cone S) := by
  have heq : cone S = {v : E n | v ≠ 0} ∩ sphNormalize ⁻¹' S := by
    ext v
    constructor
    · rintro ⟨t, ht, y, hy, rfl⟩
      exact ⟨smul_ne_zero ht.ne' (coe_sph_ne_zero y), by simp [sphNormalize_smul ht, hy]⟩
    · rintro ⟨hv, hvS⟩
      refine ⟨‖v‖, norm_pos_iff.2 hv, _, hvS, ?_⟩
      rw [coe_sphNormalize hv, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]
  rw [heq]
  exact ContinuousOn.isOpen_inter_preimage
    (fun v hv => (continuousAt_sphNormalize hv).continuousWithinAt) isOpen_ne hS

theorem inner_pos_of_norm_sub_lt_one {x y : Sph n} (h : ‖(y : E n) - x‖ < 1) :
    0 < ⟪(x : E n), (y : E n)⟫ := by
  have h2 := norm_sub_sq_real (y : E n) (x : E n)
  rw [norm_coe_sph, norm_coe_sph, real_inner_comm] at h2
  have : ‖(y : E n) - x‖ ^ 2 < 1 := by
    have h0 := norm_nonneg ((y : E n) - x)
    nlinarith
  linarith

/-- A deep point of `S₀` belongs to every open set with convex cone which is close to `S₀` in
measure. -/
theorem mem_of_measure_diff_lt {S₀ : Set (Sph n)} (hS₀ : IsOpen S₀) {x : Sph n} (hx : x ∈ S₀)
    (hn : 0 < n) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ S : Set (Sph n), IsOpen S → Convex ℝ (cone S) →
      sphereMeasure n (S₀ \ S) < ENNReal.ofReal τ → x ∈ S := by
  haveI := isOpenPosMeasure_sphereMeasure' n
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.isOpen_iff.1 hS₀ x hx
  set ρ := min ρ₁ 1 with hρ_def
  have hρ : 0 < ρ := lt_min hρ₁ one_pos
  have hB : ∀ y : Sph n, ‖(y : E n) - x‖ < ρ → y ∈ S₀ := fun y hy => hball (by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]; exact hy.trans_le (min_le_left _ _))
  -- a unit vector orthogonal to `x`
  obtain ⟨e, he1, hex⟩ : ∃ e : E n, ‖e‖ = 1 ∧ ⟪e, (x : E n)⟫ = 0 := by
    have hdim := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (x : E n))
    rw [finrank_euclideanSpace_fin, finrank_span_singleton (coe_sph_ne_zero x)] at hdim
    have hpos : 0 < Module.finrank ℝ (ℝ ∙ (x : E n))ᗮ := by omega
    obtain ⟨u, huF, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Submodule.one_le_finrank_iff.1 hpos)
    refine ⟨‖u‖⁻¹ • u, by simp [norm_smul, hu0], ?_⟩
    rw [real_inner_smul_left, real_inner_comm,
      Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self _) huF, mul_zero]
  set B : E n → Set (Sph n) := fun u => {y | ‖(y : E n) - x‖ < ρ ∧ 0 < ⟪u, (y : E n)⟫}
    with hB_def
  have hBopen : ∀ u, IsOpen (B u) := fun u => by
    show IsOpen ({y : Sph n | ‖(y : E n) - x‖ < ρ} ∩ {y : Sph n | 0 < ⟪u, (y : E n)⟫})
    exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt continuous_const (by fun_prop))
  have hBsub : ∀ u, B u ⊆ S₀ := fun u y hy => hB y hy.1
  have hBne : (B e).Nonempty := by
    have hxe : ∀ s : ℝ, (x : E n) + s • e ≠ 0 := by
      intro s h
      have := congrArg (fun v => ⟪(x : E n), v⟫) h
      simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_coe_sph,
        real_inner_comm e, hex, inner_zero_right] at this
      norm_num at this
    have hcont : ContinuousAt (fun s : ℝ => sphNormalize ((x : E n) + s • e)) 0 := by
      refine ContinuousAt.comp (g := sphNormalize) ?_ (by fun_prop)
      simpa using continuousAt_sphNormalize (hxe 0)
    have h0 : sphNormalize ((x : E n) + (0 : ℝ) • e) = x := by
      simpa using sphNormalize_smul one_pos x
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ‖(sphNormalize ((x : E n) + s • e) : E n) - x‖ < ρ := by
      have := hcont.eventually (Metric.ball_mem_nhds (sphNormalize ((x : E n) + (0 : ℝ) • e)) hρ)
      filter_upwards [this] with s hs
      rw [h0, Subtype.dist_eq, dist_eq_norm] at hs
      exact hs
    obtain ⟨s, hs, hs0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] (0 : ℝ), _ ∧ 0 < s).exists
    refine ⟨sphNormalize ((x : E n) + s • e), hs, ?_⟩
    rw [coe_sphNormalize (hxe s), real_inner_smul_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he1, hex]
    have := norm_pos_iff.2 (hxe s)
    simp only [one_pow, mul_one, zero_add]
    exact mul_pos (inv_pos.2 this) (mem_Ioi.1 hs0)
  have hBpos : 0 < sphereMeasure n (B e) := (hBopen e).measure_pos _ hBne
  have hBrot : ∀ u : E n, ‖u‖ = 1 → ⟪u, (x : E n)⟫ = 0 →
      sphereMeasure n (B u) = sphereMeasure n (B e) := by
    intro u hu1 hux
    set R : E n ≃ₗᵢ[ℝ] E n := Submodule.reflection (ℝ ∙ (e - u))ᗮ with hR
    have hRe : R e = u := Submodule.reflection_sub (by rw [he1, hu1])
    have hRx : R (x : E n) = x := by
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, hex, hux, sub_zero]
    have hpre : rotSph R ⁻¹' B u = B e := by
      ext y
      simp only [hB_def, mem_preimage, mem_setOf_eq, coe_rotSph]
      have hn : ‖R (y : E n) - x‖ = ‖(y : E n) - x‖ := by
        conv_lhs => rw [← hRx]
        rw [← map_sub, LinearIsometryEquiv.norm_map]
      rw [hn, ← hRe, LinearIsometryEquiv.inner_map_map]
    rw [← hpre, sphereMeasure_preimage_rot R (hBopen u).measurableSet]
  refine ⟨(sphereMeasure n (B e)).toReal, ENNReal.toReal_pos hBpos.ne' (measure_ne_top _ _),
    fun S hSo hSc hlt => ?_⟩
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)] at hlt
  by_contra hxS
  have hdisj : ∃ u : E n, ‖u‖ = 1 ∧ ⟪u, (x : E n)⟫ = 0 ∧ ∀ y ∈ B u, y ∉ S := by
    rcases S.eq_empty_or_nonempty with hSe | ⟨y₀, hy₀⟩
    · exact ⟨e, he1, hex, fun y _ => by simp [hSe]⟩
    have hxc : (x : E n) ∉ cone S := by
      rintro ⟨t, ht, y, hy, hxy⟩
      have hn := congrArg norm hxy
      rw [norm_coe_sph, norm_smul, norm_coe_sph, Real.norm_eq_abs, abs_of_pos ht, mul_one] at hn
      rw [← hn, one_smul] at hxy
      exact hxS (Subtype.ext hxy ▸ hy)
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hSc (isOpen_cone hSo) hxc
    have hsmul : ∀ a ∈ cone S, ∀ t : ℝ, 0 < t → t • a ∈ cone S := by
      rintro _ ⟨s, hs, y, hy, rfl⟩ t ht
      exact ⟨t * s, mul_pos ht hs, y, hy, by rw [smul_smul]⟩
    have hf0 : ∀ a ∈ cone S, f a ≤ 0 := by
      intro a ha
      by_contra hpos
      push_neg at hpos
      have := hf _ (hsmul a ha ((|f x| + 1) / f a) (by positivity))
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at this
      linarith [le_abs_self (f x)]
    have hy₀c : (y₀ : E n) ∈ cone S := ⟨1, one_pos, y₀, hy₀, by simp⟩
    have hfx : 0 ≤ f x := by
      by_contra hneg
      push_neg at hneg
      have h1 : f y₀ < 0 := (hf _ hy₀c).trans hneg
      have := hf _ (hsmul _ hy₀c (f x / (2 * f y₀)) (div_pos_of_neg_of_neg hneg (by linarith)))
      rw [map_smul, smul_eq_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ h1.ne] at this
      linarith
    set h : E n := (InnerProductSpace.toDual ℝ (E n)).symm f with hh
    have hfh : ∀ y, f y = ⟪h, y⟫ := fun y => by
      rw [hh, InnerProductSpace.toDual_symm_apply]
    set h' : E n := h - ⟪h, (x : E n)⟫ • (x : E n) with hh'
    have hdecomp : h = ⟪h, (x : E n)⟫ • (x : E n) + h' := by rw [hh']; abel
    have hh'x : ⟪h', (x : E n)⟫ = 0 := by
      rw [hh', inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_coe_sph]
      ring
    have hyS : ∀ y : Sph n, y ∈ S → f y ≤ 0 := fun y hy => hf0 _ ⟨1, one_pos, y, hy, by simp⟩
    by_cases hh0 : h' = 0
    · refine ⟨e, he1, hex, fun y hy hyS' => ?_⟩
      have hxy := inner_pos_of_norm_sub_lt_one (hy.1.trans_le (min_le_right _ _))
      have hfy : f y = ⟪h, (x : E n)⟫ * ⟪(x : E n), (y : E n)⟫ := by
        conv_lhs => rw [hfh, hdecomp]
        rw [inner_add_left, real_inner_smul_left, hh0, inner_zero_left, add_zero]
      have hfx' : f x = ⟪h, (x : E n)⟫ := hfh _
      have h1 := hyS y hyS'
      have h2 := hf (y : E n) ⟨1, one_pos, y, hyS', by simp⟩
      rw [hfy] at h1 h2
      rw [hfx'] at hfx h2
      have hc : 0 < ⟪h, (x : E n)⟫ := by nlinarith [mul_nonneg hfx hxy.le]
      exact absurd h1 (not_le.2 (mul_pos hc hxy))
    · have hn0 : 0 < ‖h'‖ := norm_pos_iff.2 hh0
      refine ⟨‖h'‖⁻¹ • h', by simp [norm_smul, hh0], ?_, fun y hy hyS' => ?_⟩
      · rw [real_inner_smul_left, hh'x, mul_zero]
      have hxy := inner_pos_of_norm_sub_lt_one (hy.1.trans_le (min_le_right _ _))
      have hu := hy.2
      rw [real_inner_smul_left] at hu
      have hu' : 0 < ⟪h', (y : E n)⟫ := by
        have := (mul_pos_iff_of_pos_left (inv_pos.2 hn0)).1 hu
        exact this
      have hfy : f y = ⟪h, (x : E n)⟫ * ⟪(x : E n), (y : E n)⟫ + ⟪h', (y : E n)⟫ := by
        conv_lhs => rw [hfh, hdecomp]
        rw [inner_add_left, real_inner_smul_left]
      have hfx' : f x = ⟪h, (x : E n)⟫ := hfh _
      have h1 := hyS y hyS'
      rw [hfy] at h1
      rw [hfx'] at hfx
      nlinarith
  obtain ⟨u, hu1, hux, hdisj⟩ := hdisj
  have hle : sphereMeasure n (B u) ≤ sphereMeasure n (S₀ \ S) :=
    measure_mono fun y hy => ⟨hBsub u hy, hdisj y hy⟩
  rw [hBrot u hu1 hux] at hle
  exact absurd hlt (not_lt.2 hle)

theorem basePoint_mem_equator (n k : ℕ) : basePoint n ∈ equator n k := by
  intro i hi
  have : i ≠ 0 := by rintro rfl; simp at hi
  simp [basePoint, EuclideanSpace.single_apply, this]

theorem neg_basePoint_mem_equator (n k : ℕ) : -basePoint n ∈ equator n k := by
  intro i hi
  have : i ≠ 0 := by rintro rfl; simp at hi
  simp [basePoint, EuclideanSpace.single_apply, this]

theorem inner_sph_le_one (x y : Sph n) : ⟪(x : E n), (y : E n)⟫ ≤ 1 := by
  have := real_inner_le_norm (x : E n) (y : E n)
  rwa [norm_coe_sph, norm_coe_sph, mul_one] at this

theorem neg_one_le_inner_sph (x y : Sph n) : -1 ≤ ⟪(x : E n), (y : E n)⟫ := by
  have := abs_real_inner_le_norm (x : E n) (y : E n)
  rw [norm_coe_sph, norm_coe_sph, mul_one] at this
  linarith [neg_abs_le ⟪(x : E n), (y : E n)⟫]

/-- The waist profile is positive at positive radii. -/
theorem waistProfile_pos {k : ℕ} {r : ℝ} (hr : 0 < r) : 0 < waistProfile n k r := by
  haveI := isOpenPosMeasure_sphereMeasure' n
  set r' := min r 1 with hr'
  have hr'0 : 0 < r' := lt_min hr one_pos
  have hr'π : r' ≤ Real.pi := (min_le_right _ _).trans (by linarith [Real.pi_gt_three])
  have hsub : {x : Sph n | Real.cos r' < ⟪(x : E n), (basePoint n : E n)⟫} ⊆
      tube (equator n k) r := by
    intro x hx
    refine ⟨basePoint n, basePoint_mem_equator n k, ?_⟩
    rw [geoDist_eq_arccos]
    by_contra hcon
    push_neg at hcon
    have h1 : r' ≤ Real.arccos ⟪(x : E n), (basePoint n : E n)⟫ :=
      (min_le_left _ _).trans hcon.le
    have h2 := Real.cos_le_cos_of_nonneg_of_le_pi hr'0.le (Real.arccos_le_pi _) h1
    rw [Real.cos_arccos (neg_one_le_inner_sph _ _) (inner_sph_le_one _ _)] at h2
    exact absurd hx (not_lt.2 h2)
  have hopen : IsOpen {x : Sph n | Real.cos r' < ⟪(x : E n), (basePoint n : E n)⟫} :=
    isOpen_lt continuous_const (by fun_prop)
  have hne : ({x : Sph n | Real.cos r' < ⟪(x : E n), (basePoint n : E n)⟫}).Nonempty := by
    refine ⟨basePoint n, ?_⟩
    show Real.cos r' < ⟪(basePoint n : E n), (basePoint n : E n)⟫
    rw [real_inner_self_eq_norm_sq, norm_coe_sph, one_pow, ← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hr'π hr'0
  exact (hopen.measure_pos _ hne).trans_le (measure_mono hsub)

/-- `W(π/2 - a)` is close to the full measure for small `a`. -/
theorem exists_waistProfile_near_top {k : ℕ} {θ : ℝ} (hθ : 0 < θ) :
    ∃ a > 0, sphereMeasure n univ ≤ waistProfile n k (Real.pi / 2 - a) + ENNReal.ofReal θ := by
  set A : ℕ → Set (Sph n) := fun m => tube (equator n k) (Real.pi / 2 - 1 / ((m : ℝ) + 1))
    with hA
  have hmono : Monotone A := fun m m' h => tube_mono_radius (by
    have : (1 : ℝ) / ((m' : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
    linarith)
  have hlim := tendsto_measure_iUnion_atTop (μ := sphereMeasure n) hmono
  have hcov : univ ⊆ (⋃ m, A m) ∪ {x : Sph n | ⟪(basePoint n : E n), (x : E n)⟫ = 0} := by
    intro x _
    by_cases hx0 : ⟪(basePoint n : E n), (x : E n)⟫ = 0
    · exact Or.inr hx0
    left
    obtain ⟨y, hy, hxy⟩ : ∃ y ∈ equator n k, 0 < ⟪(x : E n), (y : E n)⟫ := by
      rcases lt_or_gt_of_ne hx0 with h | h
      · refine ⟨-basePoint n, neg_basePoint_mem_equator n k, ?_⟩
        rw [coe_neg_sphere, inner_neg_right, real_inner_comm]
        linarith
      · exact ⟨basePoint n, basePoint_mem_equator n k, by rw [real_inner_comm]; exact h⟩
    have hlt : geoDist x y < Real.pi / 2 := by
      rw [geoDist_eq_arccos]; exact Real.arccos_lt_pi_div_two.2 hxy
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
    exact mem_iUnion.2 ⟨m, y, hy, by linarith⟩
  have hge : sphereMeasure n univ ≤ sphereMeasure n (⋃ m, A m) := by
    calc sphereMeasure n univ
        ≤ sphereMeasure n ((⋃ m, A m) ∪ {x : Sph n | ⟪(basePoint n : E n), (x : E n)⟫ = 0}) :=
          measure_mono hcov
      _ ≤ sphereMeasure n (⋃ m, A m) +
            sphereMeasure n {x : Sph n | ⟪(basePoint n : E n), (x : E n)⟫ = 0} :=
          measure_union_le _ _
      _ = sphereMeasure n (⋃ m, A m) := by
          rw [sphereMeasure_hyperplane_eq_zero _ (coe_sph_ne_zero _), add_zero]
  have hlt : sphereMeasure n univ < sphereMeasure n (⋃ m, A m) + ENNReal.ofReal θ :=
    lt_of_lt_of_le (ENNReal.lt_add_right (measure_ne_top _ _)
      (ENNReal.ofReal_pos.2 hθ).ne')
      (by gcongr)
  obtain ⟨m, hm⟩ := ((hlim.add tendsto_const_nhds).eventually (lt_mem_nhds hlt)).exists
  exact ⟨1 / ((m : ℝ) + 1), by positivity, hm.le⟩

/-- Good centers with room to spare exist for thin pancakes. -/
theorem exists_good_center_params {k : ℕ} (hk0 : 0 < k) (hk : k < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ ε ∧ ∃ δ > 0, δ < Real.pi / 2 ∧
      ∀ S : Set (Sph n), MeasurableSet S → Convex ℝ (cone S) → SphPancake k δ S →
        0 < sphereMeasure n S → ∃ x ∈ S, IsGoodCenter k a (ε / 2) S x := by
  set σu := sphereMeasure n univ with hσu
  obtain ⟨a₀, ha₀, hW₀⟩ := exists_waistProfile_near_top (n := n) (k := k) (θ := ε / 4)
    (by linarith)
  set a := min a₀ ε with ha_def
  have ha : 0 < a := lt_min ha₀ hε
  have hWa : σu ≤ waistProfile n k (Real.pi / 2 - a) + ENNReal.ofReal (ε / 4) :=
    hW₀.trans (by
      unfold waistProfile
      gcongr
      exact tube_mono_radius (by linarith [min_le_left a₀ ε]))
  set r₁ := a / 3 with hr₁
  have hW1 : 0 < waistProfile n k r₁ := waistProfile_pos (by positivity)
  have hW1t : waistProfile n k r₁ ≠ ⊤ := measure_ne_top _ _
  have hW1r : 0 < (waistProfile n k r₁).toReal := ENNReal.toReal_pos hW1.ne' hW1t
  set ε' := min (a / 3) (min (ε / 4) ((waistProfile n k r₁).toReal / 2)) with hε'_def
  have hε' : 0 < ε' := lt_min (by positivity) (lt_min (by positivity) (half_pos hW1r))
  have hε'a : ε' ≤ a / 3 := min_le_left _ _
  have hε'4 : ε' ≤ ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε'W : ENNReal.ofReal ε' < waistProfile n k r₁ := by
    rw [← ENNReal.ofReal_toReal hW1t]
    exact (ENNReal.ofReal_lt_ofReal_iff hW1r).2
      (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hW1r))
  obtain ⟨δ, hδ0, hδ⟩ := thin_pancake_centers hk0 hk hε'
  refine ⟨a, ha, min_le_right _ _, min δ (Real.pi / 4), lt_min hδ0 (by positivity),
    (min_le_right _ _).trans_lt (by linarith [Real.pi_pos]), fun S hSm hSc hSp hS0 => ?_⟩
  obtain ⟨c, hc⟩ := hδ S hSm hSc (hSp.mono (min_le_left _ _))
  have hSt : sphereMeasure n S ≠ ⊤ := measure_ne_top _ _
  obtain ⟨x, hxS, hxc⟩ : ∃ x ∈ S, geoDist x c ≤ r₁ + ε' := by
    by_contra hcon
    push_neg at hcon
    have hempty : S ∩ tube {c} (r₁ + ε') = ∅ := by
      ext y
      simp only [mem_inter_iff, tube, mem_singleton_iff, exists_eq_left, mem_setOf_eq,
        mem_empty_iff_false, iff_false, not_and, not_le]
      exact fun hy => hcon y hy
    have h1 := hc r₁
    rw [hempty, measure_empty, mul_zero, zero_add] at h1
    have := (ENNReal.mul_le_mul_iff_left hS0.ne' hSt).1 h1
    exact absurd this (not_le.2 hε'W)
  refine ⟨x, hxS, ?_⟩
  have hcase1 : ∀ r, waistProfile n k r * sphereMeasure n S ≤
      σu * sphereMeasure n (S ∩ tube {x} (r + a)) + ENNReal.ofReal ε' * sphereMeasure n S := by
    intro r
    refine (hc r).trans ?_
    gcongr
    rintro y ⟨z, hz, hyz⟩
    rw [mem_singleton_iff] at hz
    subst hz
    refine ⟨x, rfl, ?_⟩
    have := geoDist_triangle y z x
    rw [geoDist_comm z x] at this
    linarith
  intro r
  by_cases hr : r + a ≤ Real.pi / 2
  · rw [min_eq_left hr]
    refine (hcase1 r).trans ?_
    gcongr
    linarith
  · push_neg at hr
    rw [min_eq_right hr.le]
    have h2 := hcase1 (Real.pi / 2 - a)
    rw [show Real.pi / 2 - a + a = Real.pi / 2 by ring] at h2
    have hW : waistProfile n k r ≤ σu := measure_mono (subset_univ _)
    calc waistProfile n k r * sphereMeasure n S
        ≤ (waistProfile n k (Real.pi / 2 - a) + ENNReal.ofReal (ε / 4)) * sphereMeasure n S := by
          gcongr; exact hW.trans hWa
      _ = waistProfile n k (Real.pi / 2 - a) * sphereMeasure n S +
            ENNReal.ofReal (ε / 4) * sphereMeasure n S := add_mul _ _ _
      _ ≤ (σu * sphereMeasure n (S ∩ tube {x} (Real.pi / 2)) +
            ENNReal.ofReal ε' * sphereMeasure n S) +
            ENNReal.ofReal (ε / 4) * sphereMeasure n S := by gcongr
      _ = σu * sphereMeasure n (S ∩ tube {x} (Real.pi / 2)) +
            (ENNReal.ofReal ε' + ENNReal.ofReal (ε / 4)) * sphereMeasure n S := by ring
      _ ≤ σu * sphereMeasure n (S ∩ tube {x} (Real.pi / 2)) +
            ENNReal.ofReal (ε / 2) * sphereMeasure n S := by
          gcongr
          rw [← ENNReal.ofReal_add hε'.le (by linarith)]
          exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The whole sphere is not a thin pancake. -/
theorem not_sphPancake_univ {k : ℕ} (hk : k < n) {δ : ℝ} (hδ : δ < Real.pi / 2) :
    ¬ SphPancake k δ (univ : Set (Sph n)) := by
  rintro ⟨F, hF, hFP⟩
  have hdim := Submodule.finrank_add_finrank_orthogonal F
  rw [finrank_euclideanSpace_fin] at hdim
  have hpos : 0 < Module.finrank ℝ Fᗮ := by omega
  obtain ⟨u, huF, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.1 hpos)
  set x : Sph n := ⟨‖u‖⁻¹ • u, by simp [norm_smul, hu0]⟩
  obtain ⟨y, hyF, hxy⟩ := hFP x (mem_univ _)
  have hinner : ⟪(x : E n), (y : E n)⟫ = 0 := by
    have : ⟪u, (y : E n)⟫ = 0 := Submodule.inner_left_of_mem_orthogonal hyF huF
    simp [x, real_inner_smul_left, this]
  have hang : geoDist x y = Real.pi / 2 :=
    InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _ |>.1 hinner
  linarith

/-! ### Sets with the symmetric-difference pseudometric -/

/-- Subsets of the sphere, with the pseudometric `vol(S ∆ T)`. -/
structure VolSets (n : ℕ) where
  /-- A set, as an element of `VolSets`. -/
  ofSet ::
  /-- The underlying set. -/
  toSet : Set (Sph n)

theorem normalSpace_of_pseudoMetricSpace (X : Type*) [PseudoMetricSpace X] : NormalSpace X :=
  inferInstance

instance : PseudoMetricSpace (VolSets n) where
  dist S T := (sphereMeasure n (symmDiff S.toSet T.toSet)).toReal
  dist_self S := by simp
  dist_comm S T := by simp only [symmDiff_comm]
  dist_triangle S T U := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (measure_symmDiff_le _ _ _)

theorem VolSets.dist_def (S T : VolSets n) :
    dist S T = (sphereMeasure n (symmDiff S.toSet T.toSet)).toReal := rfl

/-- Almost every point is, for all configurations close to `p₀`, in the piece `w` iff it is in
the piece `w` of `p₀` (the cutting hyperplanes are null sets). -/
theorem ae_eventually_mem_piece_iff {N : ℕ} {w : List Bool} (hw : w.length = N)
    (p₀ : PartitionSpace n N) :
    ∀ᵐ x ∂(sphereMeasure n), ∀ᶠ p in 𝓝 p₀, (x ∈ piece p w ↔ x ∈ piece p₀ w) := by
  have hidx : ∀ j < N, (w.take j).length < N := fun j hj => by simp; omega
  set Z : Set (Sph n) := ⋃ j : Fin N,
    {x : Sph n | ⟪(p₀ ⟨w.take j, hidx j j.2⟩ : E n), (x : E n)⟫ = 0} with hZ_def
  have hZ : sphereMeasure n Z = 0 :=
    measure_iUnion_null fun j => sphereMeasure_hyperplane_eq_zero _ (coe_sph_ne_zero _)
  have hae : ∀ᵐ x ∂(sphereMeasure n), x ∉ Z := measure_eq_zero_iff_ae_notMem.1 hZ
  filter_upwards [hae] with x hx
  have hev : ∀ j : Fin N, ∀ᶠ p in 𝓝 p₀,
      (0 < ⟪(p ⟨w.take j, hidx j j.2⟩ : E n), (x : E n)⟫ ↔
        0 < ⟪(p₀ ⟨w.take j, hidx j j.2⟩ : E n), (x : E n)⟫) ∧
      (⟪(p ⟨w.take j, hidx j j.2⟩ : E n), (x : E n)⟫ < 0 ↔
        ⟪(p₀ ⟨w.take j, hidx j j.2⟩ : E n), (x : E n)⟫ < 0) := by
    intro j
    have hne : ⟪(p₀ ⟨w.take j, hidx j j.2⟩ : E n), (x : E n)⟫ ≠ 0 := fun h =>
      hx (mem_iUnion.2 ⟨j, h⟩)
    have hcont : Continuous fun p : PartitionSpace n N =>
        ⟪(p ⟨w.take j, hidx j j.2⟩ : E n), (x : E n)⟫ :=
      (continuous_subtype_val.comp (continuous_apply _)).inner continuous_const
    rcases hne.lt_or_gt with hlt | hgt
    · filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hlt)] with p hp
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun _ => hlt, fun _ => hp⟩⟩ <;> linarith
    · filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hgt)] with p hp
      refine ⟨⟨fun _ => hgt, fun _ => hp⟩, ⟨fun h => ?_, fun h => ?_⟩⟩ <;> linarith
  filter_upwards [eventually_all.2 hev] with p hp
  show (x : E n) ∈ pieceE p.ext [] w ↔ (x : E n) ∈ pieceE p₀.ext [] w
  refine pieceE_congr _ _ _ w [] fun j hj => ?_
  have hjN : j < N := hw ▸ hj
  simp only [List.nil_append, PartitionSpace.ext, hidx j hjN, dite_true]
  exact hp ⟨j, hjN⟩

/-- The pieces of a partition depend continuously on the configuration, in measure. -/
theorem tendsto_measure_symmDiff_piece {N : ℕ} {w : List Bool} (hw : w.length = N)
    (p₀ : PartitionSpace n N) :
    Tendsto (fun p => sphereMeasure n (symmDiff (piece p w) (piece p₀ w))) (𝓝 p₀) (𝓝 0) := by
  have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := sphereMeasure n)
    (L := 𝓝 p₀) (A := ∅) MeasurableSet.empty
    (fun p => ((isOpen_piece p w).measurableSet.symmDiff (isOpen_piece p₀ w).measurableSet)) ?_
  · simpa using h
  filter_upwards [ae_eventually_mem_piece_iff hw p₀] with x hx
  filter_upwards [hx] with p hp
  simp [symmDiff, hp]

/-! ### The analytic step -/

/-- **Centers of thin pancakes (analytic step).**  For every `ε > 0` there is `δ > 0` such that,
whenever all constrained pieces are `(k, δ)`-pancakes, for every volume threshold `η > 0` there
is a center map `c`, continuous on pieces of volume `> η / 2`, with the local waist estimate
`W(r) · vol(P) ≤ vol(𝕊ⁿ) · vol(P ∩ (c(P) + (r + ε))) + ε · vol(P)` for pieces of volume `≥ η`.
The centers are chosen as in Klartag's §4: a continuous selection of the (convex) cones of good
centers. -/
theorem klartag_centers_sphere {k : ℕ} (hk0 : 0 < k) (hk : k < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (N : ℕ) (V : ℕ → Submodule ℝ (E n)), (∀ j, Module.finrank ℝ (V j) = k + 1) →
      (∀ p : PartitionSpace n N, IsConstrained V p →
        ∀ w ∈ leaves N, SphPancake k δ (piece p w)) →
      ∀ η : ℝ≥0∞, 0 < η → ∃ c : Set (Sph n) → Sph n,
        (∀ w ∈ leaves N,
          ContinuousOn (fun p : {p : PartitionSpace n N // IsConstrained V p} => c (piece p.1 w))
            {p | η / 2 < sphereMeasure n (piece p.1 w)}) ∧
        ∀ p : PartitionSpace n N, IsConstrained V p → ∀ w ∈ leaves N,
          η ≤ sphereMeasure n (piece p w) → ∀ r : ℝ,
            waistProfile n k r * sphereMeasure n (piece p w) ≤
              sphereMeasure n univ * sphereMeasure n (piece p w ∩ tube {c (piece p w)} (r + ε)) +
                ENNReal.ofReal ε * sphereMeasure n (piece p w) := by
  obtain ⟨a, ha0, haε, δ, hδ0, hδπ, hgood⟩ := exists_good_center_params hk0 hk hε
  set δ₀ := (sphereMeasure_inter_tube_quasiconcave (n := n) hk0 hk).choose with hδ₀_def
  have hδ₀ : 0 < δ₀ := (sphereMeasure_inter_tube_quasiconcave (n := n) hk0 hk).choose_spec.1
  refine ⟨min δ δ₀, lt_min hδ0 hδ₀, fun N V hV hpan η hη => ?_⟩
  have hn : 0 < n := by omega
  set σu := sphereMeasure n univ with hσu
  -- the admissible pieces
  set X : Set (VolSets n) := {S | IsPolyPiece S.toSet ∧ Convex ℝ (cone S.toSet) ∧
      SphPancake k (min δ δ₀) S.toSet ∧ η / 2 < sphereMeasure n S.toSet} with hX_def
  set t : X → Set (E n) := fun S => centerCone k a ε S.1.toSet with ht_def
  have ht : ∀ S, Convex ℝ (t S) := fun S =>
    convex_centerCone hk0 hk S.2.1 S.2.2.1 (S.2.2.2.1.mono (min_le_right _ _))
  have hloc : ∀ S : X, ∃ v, ∀ᶠ T in 𝓝 S, v ∈ t T := by
    rintro ⟨S₀, hSpoly, hSc, hSp, hSη⟩
    have hSo := hSpoly.isOpen
    have hS0pos : 0 < sphereMeasure n S₀.toSet := lt_of_le_of_lt zero_le hSη
    obtain ⟨x, hxS, hxg⟩ := hgood S₀.toSet hSo.measurableSet hSc
      (hSp.mono (min_le_left _ _)) hS0pos
    obtain ⟨τ, hτ, hmem⟩ := mem_of_measure_diff_lt hSo hxS hn
    have hSη' : η / 2 < sphereMeasure n S₀.toSet := hSη
    have hηt : η / 2 ≠ ⊤ := ne_top_of_lt (hSη'.trans (measure_lt_top _ _))
    have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
    have hC : 2 * σu + ENNReal.ofReal (ε / 2) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top _ _),
        ENNReal.ofReal_ne_top⟩
    have hR : 0 < ENNReal.ofReal (ε - ε / 2) * (η / 2) :=
      ENNReal.mul_pos (by simp; linarith) hη2.ne'
    obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ (2 * σu + ENNReal.ofReal (ε / 2)) * ENNReal.ofReal ρ ≤
        ENNReal.ofReal (ε - ε / 2) * (η / 2) := by
      have hlim : Tendsto (fun ρ : ℝ => (2 * σu + ENNReal.ofReal (ε / 2)) * ENNReal.ofReal ρ)
          (𝓝 0) (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.tendsto 0) (Or.inr hC)
        simpa using this
      obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually (gt_mem_nhds hR))
      exact ⟨ρ₁ / 2, half_pos hρ₁, (hball (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hρ₁)]; linarith)).le⟩
    refine ⟨(x : E n), ?_⟩
    rw [Metric.eventually_nhds_iff]
    refine ⟨min ρ τ, lt_min hρ0 hτ, ?_⟩
    rintro ⟨T, hTo, hTc, hTp, hTη⟩ hdist
    rw [Subtype.dist_eq, VolSets.dist_def] at hdist
    set D := sphereMeasure n (symmDiff T.toSet S₀.toSet) with hD_def
    have hDlt : D < ENNReal.ofReal (min ρ τ) := by
      rw [hD_def, ← ENNReal.ofReal_toReal (measure_ne_top (sphereMeasure n)
        (symmDiff T.toSet S₀.toSet))]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_min hρ0 hτ)).2 hdist
    have hxT : x ∈ T.toSet := by
      refine hmem T.toSet hTo.isOpen hTc ?_
      calc sphereMeasure n (S₀.toSet \ T.toSet) ≤ D :=
            measure_mono (by intro y hy; exact Or.inr hy)
        _ < ENNReal.ofReal (min ρ τ) := hDlt
        _ ≤ ENNReal.ofReal τ := ENNReal.ofReal_le_ofReal (min_le_right _ _)
    have hgT : IsGoodCenter k a ε T.toSet x := by
      refine isGoodCenter_of_measure_symmDiff_le (by linarith) (by linarith) hxg ?_
      calc (2 * σu + ENNReal.ofReal (ε / 2)) * D
          ≤ (2 * σu + ENNReal.ofReal (ε / 2)) * ENNReal.ofReal ρ := by
            gcongr
            exact hDlt.le.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
        _ ≤ ENNReal.ofReal (ε - ε / 2) * (η / 2) := hρ
        _ ≤ ENNReal.ofReal (ε - ε / 2) * sphereMeasure n T.toSet := by gcongr
    exact ⟨1, one_pos, x, hxT, hgT, by simp⟩
  haveI := normalSpace_of_pseudoMetricSpace X
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const ht hloc
  classical
  set c : Set (Sph n) → Sph n := fun S =>
    if h : VolSets.ofSet S ∈ X then sphNormalize (g ⟨VolSets.ofSet S, h⟩) else basePoint n
    with hc_def
  -- constrained pieces of large volume are admissible
  have hcone : ∀ p : PartitionSpace n N, IsConstrained V p → ∀ w ∈ leaves N,
      Convex ℝ (cone (piece p w)) := by
    intro p hp w hw
    rw [mem_leaves] at hw
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      have hw' : w = [] := List.eq_nil_of_length_eq_zero hw
      subst hw'
      have hu : piece p [] = univ := by ext y; simp [piece, pieceE]
      exact absurd (hu ▸ hpan p hp [] (mem_leaves.2 rfl)) (not_sphPancake_univ hk ((min_le_left _ _).trans_lt hδπ))
    · have hw' : w ≠ [] := by rintro rfl; simp at hw; omega
      exact (sphConvex_piece hN p hw').2
  have hmemX : ∀ p : PartitionSpace n N, IsConstrained V p → ∀ w ∈ leaves N,
      η / 2 < sphereMeasure n (piece p w) → VolSets.ofSet (piece p w) ∈ X :=
    fun p hp w hw hlt => ⟨isPolyPiece_piece p w, hcone p hp w hw, hpan p hp w hw, hlt⟩
  have hcgood : ∀ S : Set (Sph n), (h : VolSets.ofSet S ∈ X) →
      IsGoodCenter k a ε S (c S) := by
    intro S h
    have := sphNormalize_mem_of_mem_centerCone (hg ⟨VolSets.ofSet S, h⟩)
    simp only [hc_def, dif_pos h]
    exact this.2
  refine ⟨c, fun w hw => ?_, fun p hp w hw hηle r => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    set U := {p : {p : PartitionSpace n N // IsConstrained V p} |
      η / 2 < sphereMeasure n (piece p.1 w)}
    have hφ : Continuous fun q : U => VolSets.ofSet (piece q.1.1 w) := by
      rw [continuous_iff_continuousAt]
      intro q₀
      rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
      have h1 := tendsto_measure_symmDiff_piece (mem_leaves.1 hw) q₀.1.1
      have h2 : Continuous fun q : U => q.1.1 := continuous_subtype_val.comp continuous_subtype_val
      have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h1.comp h2.continuousAt)
      simpa [VolSets.dist_def, Function.comp_def] using h3
    have hφX : Continuous fun q : U => (⟨VolSets.ofSet (piece q.1.1 w),
        hmemX q.1.1 q.1.2 w hw q.2⟩ : X) := hφ.subtype_mk _
    have heq : U.domRestrict (fun p : {p : PartitionSpace n N // IsConstrained V p} =>
        c (piece p.1 w)) = fun q : U => sphNormalize (g ⟨VolSets.ofSet (piece q.1.1 w),
          hmemX q.1.1 q.1.2 w hw q.2⟩) := by
      funext q
      simp only [Set.domRestrict_apply, hc_def, dif_pos (hmemX q.1.1 q.1.2 w hw q.2)]
    rw [heq, continuous_iff_continuousAt]
    intro q
    exact ContinuousAt.comp (g := sphNormalize)
      (continuousAt_sphNormalize (centerCone_ne_zero (hg _))) (g.continuous.comp hφX).continuousAt
  · have hηt : η ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top _ _) hηle
    have hlt : η / 2 < sphereMeasure n (piece p w) :=
      (ENNReal.half_lt_self hη.ne' hηt).trans_le hηle
    have hgd := hcgood _ (hmemX p hp w hw hlt) r
    refine hgd.trans ?_
    gcongr
    exact tube_mono_radius ((min_le_left _ _).trans (by linarith))

end Waist
