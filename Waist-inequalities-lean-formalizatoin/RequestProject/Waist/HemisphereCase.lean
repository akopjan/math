module

public import RequestProject.Waist.Levy
public import RequestProject.Waist.WaistProfile
public import RequestProject.Waist.CenterUniqueness

/-!
# Hemispheres: the key lemma for `r = π/2`

Let `P ⊆ 𝕊ⁿ` have convex cone `K`, let `x, y ∈ P` and let `z` lie on the arc `[x, y]`.  Then
`σ(P ∩ H_z) ≥ min (σ(P ∩ H_x)) (σ(P ∩ H_y))`, where `H_z = {u : ⟪u, z⟫ ≥ 0}` is the closed
hemisphere centred at `z` (the cap of radius `π/2`).

Proof.  Write `e(t) = cos t • e₁ + sin t • e₂` for the arc (`e(0) = x`, `e(L) = y`), and let
`f(t) = vol(Q ∩ H_t)` with `Q = K ∩ B(0,1)`.  The increment `f(a+w) - f(a)` is the difference of
the volumes of two wedges `Q ∩ (H_{a+w} \ H_a)` and `Q ∩ (H_a \ H_{a+w})`.  The rotation of the
plane `span(e₁, e₂)` by `-Δ` maps the first wedge at `a + Δ` into the first wedge at `a`: it moves
every point of the wedge by a nonnegative combination of `e(a)` and `e(a+Δ+w)`, which lie in `K`
(`rot_mem_of_wedge`).  Hence the first wedge volume is antitone in `a`, and symmetrically the
second one is monotone.  So the increments of `f` are antitone, and together with the continuity
estimate for thin wedges this gives `f(θ) ≥ min (f 0) (f L)`.
-/

@[expose] public section

noncomputable section

namespace Waist

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal Pointwise

variable {n : ℕ}

namespace Hemi

/-- The unit vector at angle `t` in the plane of the orthonormal pair `e₁, e₂`. -/
def ee (e₁ e₂ : E n) (t : ℝ) : E n := Real.cos t • e₁ + Real.sin t • e₂

/-- The closed half-space `{v : ⟪v, e(t)⟫ ≥ 0}`. -/
def halfSp (e₁ e₂ : E n) (t : ℝ) : Set (E n) := {v | 0 ≤ ⟪v, ee e₁ e₂ t⟫}

/-- An orthonormal pair. -/
structure Ortho (e₁ e₂ : E n) : Prop where
  norm₁ : ‖e₁‖ = 1
  norm₂ : ‖e₂‖ = 1
  inner₁₂ : ⟪e₁, e₂⟫ = 0

/-- The rotation by the angle `β` of the plane `span(e₁, e₂)`, fixing its orthogonal complement. -/
def rotL (e₁ e₂ : E n) (β : ℝ) : E n →ₗ[ℝ] E n where
  toFun v := v + ((Real.cos β - 1) * ⟪v, e₁⟫ - Real.sin β * ⟪v, e₂⟫) • e₁ +
    (Real.sin β * ⟪v, e₁⟫ + (Real.cos β - 1) * ⟪v, e₂⟫) • e₂
  map_add' u v := by
    simp only [inner_add_left]
    module
  map_smul' c v := by
    simp only [real_inner_smul_left, RingHom.id_apply]
    module

theorem rotL_apply (e₁ e₂ : E n) (β : ℝ) (v : E n) :
    rotL e₁ e₂ β v = v + ((Real.cos β - 1) * ⟪v, e₁⟫ - Real.sin β * ⟪v, e₂⟫) • e₁ +
      (Real.sin β * ⟪v, e₁⟫ + (Real.cos β - 1) * ⟪v, e₂⟫) • e₂ := rfl

theorem inner_ee (e₁ e₂ v : E n) (t : ℝ) :
    ⟪v, ee e₁ e₂ t⟫ = ⟪v, e₁⟫ * Real.cos t + ⟪v, e₂⟫ * Real.sin t := by
  simp only [ee, inner_add_right, real_inner_smul_right]
  ring

theorem inner_rotL_ee {e₁ e₂ : E n} (h : Ortho e₁ e₂) (β t : ℝ) (v : E n) :
    ⟪rotL e₁ e₂ β v, ee e₁ e₂ t⟫ = ⟪v, ee e₁ e₂ (t - β)⟫ := by
  have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.norm₁]; norm_num
  have h22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.norm₂]; norm_num
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h.inner₁₂
  rw [inner_ee, inner_ee, rotL_apply]
  simp only [inner_add_left, real_inner_smul_left, h11, h22, h.inner₁₂, h21, Real.cos_sub,
    Real.sin_sub]
  ring

theorem norm_rotL {e₁ e₂ : E n} (h : Ortho e₁ e₂) (β : ℝ) (v : E n) :
    ‖rotL e₁ e₂ β v‖ = ‖v‖ := by
  have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.norm₁]; norm_num
  have h22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.norm₂]; norm_num
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h.inner₁₂
  have hsq : ‖rotL e₁ e₂ β v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, rotL_apply]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      h11, h22, h.inner₁₂, h21, real_inner_comm v e₁, real_inner_comm v e₂]
    have hcs := Real.sin_sq_add_cos_sq β
    linear_combination (⟪v, e₁⟫ ^ 2 + ⟪v, e₂⟫ ^ 2) * hcs
  nlinarith [norm_nonneg (rotL e₁ e₂ β v), norm_nonneg v, sq_nonneg (‖rotL e₁ e₂ β v‖ - ‖v‖),
    sq_nonneg (‖rotL e₁ e₂ β v‖ + ‖v‖)]

/-- The rotation as a linear isometry equivalence. -/
def rot {e₁ e₂ : E n} (h : Ortho e₁ e₂) (β : ℝ) : E n ≃ₗᵢ[ℝ] E n :=
  LinearIsometry.toLinearIsometryEquiv
    { toLinearMap := rotL e₁ e₂ β, norm_map' := norm_rotL h β } rfl

theorem rot_apply {e₁ e₂ : E n} (h : Ortho e₁ e₂) (β : ℝ) (v : E n) :
    rot h β v = rotL e₁ e₂ β v := rfl

theorem add_nonneg_smul_mem {K : Set (E n)} (hK : Convex ℝ K)
    (hKc : ∀ x ∈ K, ∀ t : ℝ, 0 < t → t • x ∈ K) {v u : E n} (hv : v ∈ K) (hu : u ∈ K)
    {t : ℝ} (ht : 0 ≤ t) : v + t • u ∈ K := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa using hv
  · exact add_smul_mem_cone hK hKc hv hu ht

/-- **The wedge lemma.**  Let `v ∈ K` lie in the wedge `⟪v, e₁⟫ < 0 ≤ ⟪v, e(w)⟫`.  Rotating `v`
by `-Δ` adds a nonnegative combination of `e(-Δ)` and `e(w)`; if these lie in the convex cone `K`,
then so does the rotated vector. -/
theorem rot_mem_of_wedge {e₁ e₂ : E n} {K : Set (E n)} (hK : Convex ℝ K)
    (hKc : ∀ x ∈ K, ∀ t : ℝ, 0 < t → t • x ∈ K) {Δ w : ℝ} (hΔ : 0 ≤ Δ) (hw : 0 < w)
    (hΔw : Δ + w < Real.pi) (h1 : ee e₁ e₂ (-Δ) ∈ K) (h2 : ee e₁ e₂ w ∈ K) {v : E n}
    (hv : v ∈ K) (hv1 : ⟪v, e₁⟫ < 0) (hv2 : 0 ≤ ⟪v, ee e₁ e₂ w⟫) :
    rotL e₁ e₂ (-Δ) v ∈ K := by
  set a := ⟪v, e₁⟫ with ha
  set b := ⟪v, e₂⟫ with hb
  rw [inner_ee] at hv2
  have hsw : 0 < Real.sin w := Real.sin_pos_of_pos_of_lt_pi hw (by linarith)
  have hs : 0 < Real.sin (Δ + w) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hΔw
  have hsΔ : 0 ≤ Real.sin Δ := Real.sin_nonneg_of_nonneg_of_le_pi hΔ (by linarith)
  have hcΔ : Real.cos Δ ≤ 1 := Real.cos_le_one Δ
  have hcw : Real.cos (Δ + w) ≤ Real.cos w :=
    Real.cos_le_cos_of_nonneg_of_le_pi hw.le hΔw.le (by linarith)
  set q₁ := (Real.cos Δ - 1) * a + Real.sin Δ * b with hq₁
  set q₂ := -(Real.sin Δ * a) + (Real.cos Δ - 1) * b with hq₂
  set α := (q₁ * Real.sin w - q₂ * Real.cos w) / Real.sin (Δ + w) with hα
  set β := (q₁ * Real.sin Δ + q₂ * Real.cos Δ) / Real.sin (Δ + w) with hβ
  have hsum : Real.sin (Δ + w) = Real.sin Δ * Real.cos w + Real.cos Δ * Real.sin w :=
    Real.sin_add Δ w
  have hcsum : Real.cos (Δ + w) = Real.cos Δ * Real.cos w - Real.sin Δ * Real.sin w :=
    Real.cos_add Δ w
  have hα0 : 0 ≤ α := by
    apply div_nonneg _ hs.le
    have key : Real.sin w * (q₁ * Real.sin w - q₂ * Real.cos w) =
        (1 - Real.cos Δ) * (-a) + (Real.cos w - Real.cos (Δ + w)) *
          (a * Real.cos w + b * Real.sin w) := by
      rw [hcsum, hq₁, hq₂]
      have := Real.sin_sq_add_cos_sq w
      linear_combination (-a + a * Real.cos Δ) * this
    have : 0 ≤ Real.sin w * (q₁ * Real.sin w - q₂ * Real.cos w) := by
      rw [key]
      have := mul_nonneg (sub_nonneg.2 hcw) hv2
      nlinarith
    exact (mul_nonneg_iff_of_pos_left hsw).1 this
  have hβ0 : 0 ≤ β := by
    apply div_nonneg _ hs.le
    have key : q₁ * Real.sin Δ + q₂ * Real.cos Δ = -(a * Real.sin Δ) + b * (1 - Real.cos Δ) := by
      rw [hq₁, hq₂]
      have := Real.sin_sq_add_cos_sq Δ
      linear_combination b * this
    rw [key]
    have h3 : 0 ≤ Real.sin w * (-(a * Real.sin Δ) + b * (1 - Real.cos Δ)) := by
      have e1 : Real.sin w * (-(a * Real.sin Δ) + b * (1 - Real.cos Δ)) =
          (-a) * (Real.cos w - Real.cos (Δ + w)) +
            (1 - Real.cos Δ) * (a * Real.cos w + b * Real.sin w) := by
        rw [hcsum]; ring
      rw [e1]
      have := mul_nonneg (sub_nonneg.2 hcΔ) hv2
      have := mul_nonneg (neg_nonneg.2 hv1.le) (sub_nonneg.2 hcw)
      linarith
    exact (mul_nonneg_iff_of_pos_left hsw).1 h3
  have hid : rotL e₁ e₂ (-Δ) v = v + α • ee e₁ e₂ (-Δ) + β • ee e₁ e₂ w := by
    rw [rotL_apply, ee, ee, Real.cos_neg, Real.sin_neg]
    have c1 : (Real.cos Δ - 1) * a - -Real.sin Δ * b = α * Real.cos Δ + β * Real.cos w := by
      rw [hα, hβ]; field_simp; rw [hsum]; ring
    have c2 : -Real.sin Δ * a + (Real.cos Δ - 1) * b = α * -Real.sin Δ + β * Real.sin w := by
      rw [hα, hβ]; field_simp; rw [hsum]; ring
    rw [← ha, ← hb, c1, c2]
    module
  rw [hid]
  exact add_nonneg_smul_mem hK hKc (add_nonneg_smul_mem hK hKc hv h1 hα0) h2 hβ0


theorem inner_ee_ee {e₁ e₂ : E n} (h : Ortho e₁ e₂) (s t : ℝ) :
    ⟪ee e₁ e₂ s, ee e₁ e₂ t⟫ = Real.cos (s - t) := by
  have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.norm₁]; norm_num
  have h22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.norm₂]; norm_num
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h.inner₁₂
  rw [inner_ee, ee]
  simp only [inner_add_left, real_inner_smul_left, h11, h22, h.inner₁₂, h21, Real.cos_sub]
  ring

theorem norm_ee {e₁ e₂ : E n} (h : Ortho e₁ e₂) (t : ℝ) : ‖ee e₁ e₂ t‖ = 1 := by
  have h1 := inner_ee_ee h t t
  rw [sub_self, Real.cos_zero, real_inner_self_eq_norm_sq] at h1
  have := norm_nonneg (ee e₁ e₂ t)
  nlinarith

/-- The frame `e(t₀), e(t₀ + π/2)` is orthonormal and parametrizes the same circle. -/
theorem ortho_frame {e₁ e₂ : E n} (h : Ortho e₁ e₂) (t₀ : ℝ) :
    Ortho (ee e₁ e₂ t₀) (ee e₁ e₂ (t₀ + Real.pi / 2)) :=
  ⟨norm_ee h _, norm_ee h _, by
    rw [inner_ee_ee h, show t₀ - (t₀ + Real.pi / 2) = -(Real.pi / 2) by ring, Real.cos_neg,
      Real.cos_pi_div_two]⟩

theorem ee_frame (e₁ e₂ : E n) (t₀ s : ℝ) :
    ee (ee e₁ e₂ t₀) (ee e₁ e₂ (t₀ + Real.pi / 2)) s = ee e₁ e₂ (t₀ + s) := by
  simp only [ee, Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
    smul_add, smul_smul]
  module

/-- The reversed frame `e(t₀), e(t₀ - π/2)`. -/
theorem ortho_frame' {e₁ e₂ : E n} (h : Ortho e₁ e₂) (t₀ : ℝ) :
    Ortho (ee e₁ e₂ t₀) (ee e₁ e₂ (t₀ - Real.pi / 2)) :=
  ⟨norm_ee h _, norm_ee h _, by
    rw [inner_ee_ee h, show t₀ - (t₀ - Real.pi / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]⟩

theorem ee_frame' (e₁ e₂ : E n) (t₀ s : ℝ) :
    ee (ee e₁ e₂ t₀) (ee e₁ e₂ (t₀ - Real.pi / 2)) s = ee e₁ e₂ (t₀ - s) := by
  simp only [ee, Real.cos_sub, Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two,
    smul_add, smul_smul]
  module

/-- The truncated cone. -/
def trunc (K : Set (E n)) : Set (E n) := K ∩ ball 0 1

/-- **Monotonicity of the forward wedges.**  The volume of `Q ∩ (H_{θ+w} \ H_θ)` is antitone in
`θ ∈ [0, L - w]`. -/
theorem volume_wedge_antitone {e₁ e₂ : E n} (h : Ortho e₁ e₂) {K : Set (E n)} (hK : Convex ℝ K)
    (hKc : ∀ x ∈ K, ∀ t : ℝ, 0 < t → t • x ∈ K) {L : ℝ} (hL : L < Real.pi)
    (hcurve : ∀ t ∈ Icc 0 L, ee e₁ e₂ t ∈ K) {θ θ' w : ℝ} (hθ : 0 ≤ θ) (hθθ' : θ ≤ θ')
    (hw : 0 < w) (hθ'w : θ' + w ≤ L) :
    volume (trunc K ∩ (halfSp e₁ e₂ (θ' + w) \ halfSp e₁ e₂ θ')) ≤
      volume (trunc K ∩ (halfSp e₁ e₂ (θ + w) \ halfSp e₁ e₂ θ)) := by
  set f₁ := ee e₁ e₂ θ' with hf₁
  set f₂ := ee e₁ e₂ (θ' + Real.pi / 2) with hf₂
  have hf : Ortho f₁ f₂ := ortho_frame h θ'
  have hfr : ∀ t, ee e₁ e₂ t = ee f₁ f₂ (t - θ') := fun t => by
    rw [hf₁, hf₂, ee_frame]; congr 1; ring
  set Δ := θ' - θ with hΔ
  set R := rot hf (-Δ) with hR
  have hsub : trunc K ∩ (halfSp e₁ e₂ (θ' + w) \ halfSp e₁ e₂ θ') ⊆
      R ⁻¹' (trunc K ∩ (halfSp e₁ e₂ (θ + w) \ halfSp e₁ e₂ θ)) := by
    rintro v ⟨⟨hvK, hvB⟩, hv1, hv2⟩
    simp only [halfSp, mem_setOf_eq, not_le] at hv1 hv2
    have hv2' : ⟪v, f₁⟫ < 0 := by
      have : ee e₁ e₂ θ' = f₁ := rfl
      rwa [this] at hv2
    have hv1' : 0 ≤ ⟪v, ee f₁ f₂ w⟫ := by rwa [hfr, add_sub_cancel_left] at hv1
    have hmem : rotL f₁ f₂ (-Δ) v ∈ K := by
      refine rot_mem_of_wedge hK hKc (by linarith) hw (by linarith) ?_ ?_ hvK hv2' hv1'
      · rw [show -Δ = θ - θ' by ring, ← hfr]; exact hcurve θ ⟨hθ, by linarith⟩
      · rw [show w = θ' + w - θ' by ring, ← hfr]; exact hcurve _ ⟨by linarith, hθ'w⟩
    refine ⟨⟨hmem, ?_⟩, ?_, ?_⟩
    · rw [mem_ball_zero_iff, rot_apply, norm_rotL hf]; exact mem_ball_zero_iff.1 hvB
    · show 0 ≤ ⟪rotL f₁ f₂ (-Δ) v, ee e₁ e₂ (θ + w)⟫
      rw [hfr, inner_rotL_ee hf, show θ + w - θ' - -Δ = w by ring]; exact hv1'
    · show ¬ 0 ≤ ⟪rotL f₁ f₂ (-Δ) v, ee e₁ e₂ θ⟫
      rw [hfr, inner_rotL_ee hf, show θ - θ' - -Δ = 0 by ring, ee, Real.cos_zero,
        Real.sin_zero, one_smul, zero_smul, add_zero]
      exact not_le.2 hv2'
  calc volume (trunc K ∩ (halfSp e₁ e₂ (θ' + w) \ halfSp e₁ e₂ θ'))
      ≤ volume (R ⁻¹' (trunc K ∩ (halfSp e₁ e₂ (θ + w) \ halfSp e₁ e₂ θ))) := measure_mono hsub
    _ = _ := (R.measurePreserving).measure_preimage_emb R.toHomeomorph.measurableEmbedding _

theorem halfSp_frame' (e₁ e₂ : E n) (t₀ s : ℝ) :
    halfSp (ee e₁ e₂ t₀) (ee e₁ e₂ (t₀ - Real.pi / 2)) s = halfSp e₁ e₂ (t₀ - s) := by
  ext v; simp only [halfSp, mem_setOf_eq, ee_frame']

/-- **Monotonicity of the backward wedges.**  The volume of `Q ∩ (H_θ \ H_{θ+w})` is monotone in
`θ ∈ [0, L - w]` (the forward statement for the reversed arc). -/
theorem volume_wedge_monotone {e₁ e₂ : E n} (h : Ortho e₁ e₂) {K : Set (E n)} (hK : Convex ℝ K)
    (hKc : ∀ x ∈ K, ∀ t : ℝ, 0 < t → t • x ∈ K) {L : ℝ} (hL : L < Real.pi)
    (hcurve : ∀ t ∈ Icc 0 L, ee e₁ e₂ t ∈ K) {θ θ' w : ℝ} (hθ : 0 ≤ θ) (hθθ' : θ ≤ θ')
    (hw : 0 < w) (hθ'w : θ' + w ≤ L) :
    volume (trunc K ∩ (halfSp e₁ e₂ θ \ halfSp e₁ e₂ (θ + w))) ≤
      volume (trunc K ∩ (halfSp e₁ e₂ θ' \ halfSp e₁ e₂ (θ' + w))) := by
  have hg := ortho_frame' h L
  have hcurve' : ∀ t ∈ Icc 0 L, ee (ee e₁ e₂ L) (ee e₁ e₂ (L - Real.pi / 2)) t ∈ K := by
    intro t ht
    rw [ee_frame']
    exact hcurve _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have := volume_wedge_antitone hg hK hKc hL hcurve' (θ := L - θ' - w) (θ' := L - θ - w)
    (w := w) (by linarith) (by linarith) hw (by linarith)
  simp only [halfSp_frame'] at this
  rwa [show L - (L - θ - w + w) = θ by ring, show L - (L - θ - w) = θ + w by ring,
    show L - (L - θ' - w + w) = θ' by ring, show L - (L - θ' - w) = θ' + w by ring] at this


/-- `f(t) = vol(Q ∩ H_t)`. -/
def fH (K : Set (E n)) (e₁ e₂ : E n) (t : ℝ) : ℝ := (volume (trunc K ∩ halfSp e₁ e₂ t)).toReal

/-- The volume of the forward wedge `Q ∩ (H_{a+w} \ H_a)`. -/
def wA (K : Set (E n)) (e₁ e₂ : E n) (a w : ℝ) : ℝ :=
  (volume (trunc K ∩ (halfSp e₁ e₂ (a + w) \ halfSp e₁ e₂ a))).toReal

/-- The volume of the backward wedge `Q ∩ (H_a \ H_{a+w})`. -/
def wB (K : Set (E n)) (e₁ e₂ : E n) (a w : ℝ) : ℝ :=
  (volume (trunc K ∩ (halfSp e₁ e₂ a \ halfSp e₁ e₂ (a + w)))).toReal

theorem measurableSet_halfSp (e₁ e₂ : E n) (t : ℝ) : MeasurableSet (halfSp e₁ e₂ t) :=
  measurableSet_le measurable_const (continuous_id.inner continuous_const).measurable

theorem volume_trunc_inter_ne_top (K : Set (E n)) (S : Set (E n)) :
    volume (trunc K ∩ S) ≠ ∞ :=
  ((measure_mono (inter_subset_left.trans inter_subset_right)).trans_lt
    measure_ball_lt_top).ne

theorem fH_add_sub (K : Set (E n)) (e₁ e₂ : E n) (a w : ℝ) :
    fH K e₁ e₂ (a + w) - fH K e₁ e₂ a = wA K e₁ e₂ a w - wB K e₁ e₂ a w := by
  have h1 := measure_inter_add_diff (trunc K ∩ halfSp e₁ e₂ (a + w))
    (measurableSet_halfSp e₁ e₂ a) (μ := volume)
  have h0 := measure_inter_add_diff (trunc K ∩ halfSp e₁ e₂ a)
    (measurableSet_halfSp e₁ e₂ (a + w)) (μ := volume)
  rw [Set.inter_diff_assoc] at h1 h0
  rw [Set.inter_assoc, Set.inter_comm (halfSp e₁ e₂ (a + w)), ← Set.inter_assoc] at h1
  unfold fH wA wB
  rw [← h1, ← h0, ENNReal.toReal_add, ENNReal.toReal_add]
  · ring
  all_goals first
    | exact volume_trunc_inter_ne_top K _
    | exact (by rw [Set.inter_assoc]; exact volume_trunc_inter_ne_top K _)

theorem wA_antitone {e₁ e₂ : E n} (h : Ortho e₁ e₂) {K : Set (E n)} (hK : Convex ℝ K)
    (hKc : ∀ x ∈ K, ∀ t : ℝ, 0 < t → t • x ∈ K) {L : ℝ} (hL : L < Real.pi)
    (hcurve : ∀ t ∈ Icc 0 L, ee e₁ e₂ t ∈ K) {θ θ' w : ℝ} (hθ : 0 ≤ θ) (hθθ' : θ ≤ θ')
    (hw : 0 < w) (hθ'w : θ' + w ≤ L) : wA K e₁ e₂ θ' w ≤ wA K e₁ e₂ θ w :=
  ENNReal.toReal_mono (volume_trunc_inter_ne_top K _)
    (volume_wedge_antitone h hK hKc hL hcurve hθ hθθ' hw hθ'w)

theorem wB_monotone {e₁ e₂ : E n} (h : Ortho e₁ e₂) {K : Set (E n)} (hK : Convex ℝ K)
    (hKc : ∀ x ∈ K, ∀ t : ℝ, 0 < t → t • x ∈ K) {L : ℝ} (hL : L < Real.pi)
    (hcurve : ∀ t ∈ Icc 0 L, ee e₁ e₂ t ∈ K) {θ θ' w : ℝ} (hθ : 0 ≤ θ) (hθθ' : θ ≤ θ')
    (hw : 0 < w) (hθ'w : θ' + w ≤ L) : wB K e₁ e₂ θ w ≤ wB K e₁ e₂ θ' w :=
  ENNReal.toReal_mono (volume_trunc_inter_ne_top K _)
    (volume_wedge_monotone h hK hKc hL hcurve hθ hθθ' hw hθ'w)

/-- The increments of `f` are antitone. -/
theorem fH_incr_antitone {e₁ e₂ : E n} (h : Ortho e₁ e₂) {K : Set (E n)} (hK : Convex ℝ K)
    (hKc : ∀ x ∈ K, ∀ t : ℝ, 0 < t → t • x ∈ K) {L : ℝ} (hL : L < Real.pi)
    (hcurve : ∀ t ∈ Icc 0 L, ee e₁ e₂ t ∈ K) {θ θ' w : ℝ} (hθ : 0 ≤ θ) (hθθ' : θ ≤ θ')
    (hw : 0 < w) (hθ'w : θ' + w ≤ L) :
    fH K e₁ e₂ (θ' + w) - fH K e₁ e₂ θ' ≤ fH K e₁ e₂ (θ + w) - fH K e₁ e₂ θ := by
  rw [fH_add_sub, fH_add_sub]
  linarith [wA_antitone h hK hKc hL hcurve hθ hθθ' hw hθ'w,
    wB_monotone h hK hKc hL hcurve hθ hθθ' hw hθ'w]

/-- Thin wedges have small volume. -/
theorem wA_zero_small {e₁ e₂ : E n} (K : Set (E n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ r, 0 < r → r < η → wA K e₁ e₂ 0 r < ε := by
  set s : ℝ → Set (E n) := fun r => ball 0 1 ∩ (halfSp e₁ e₂ (min r 1) \ halfSp e₁ e₂ 0)
    with hs
  have hnest : ∀ i j : ℝ, 0 < i → i ≤ j → s i ⊆ s j := by
    rintro i j hi hij v ⟨hvB, hv1, hv0⟩
    refine ⟨hvB, ?_, hv0⟩
    simp only [halfSp, mem_setOf_eq, inner_ee] at hv1 ⊢
    set a := min i 1
    set b := min j 1
    have ha0 : 0 < a := lt_min hi one_pos
    have hab : a ≤ b := min_le_min_right 1 hij
    have hb1 : b ≤ 1 := min_le_right _ _
    have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith [Real.pi_gt_three])
    have hsb : 0 ≤ Real.sin (b - a) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
    have hsb' : 0 < Real.sin b :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])
    simp only [halfSp, mem_setOf_eq, inner_ee, Real.cos_zero, Real.sin_zero, mul_one,
      mul_zero, add_zero, not_le] at hv0
    have key : Real.sin a * (⟪v, e₁⟫ * Real.cos b + ⟪v, e₂⟫ * Real.sin b) =
        Real.sin b * (⟪v, e₁⟫ * Real.cos a + ⟪v, e₂⟫ * Real.sin a) -
          Real.sin (b - a) * ⟪v, e₁⟫ := by
      rw [Real.sin_sub]; ring
    have : 0 ≤ Real.sin a * (⟪v, e₁⟫ * Real.cos b + ⟪v, e₂⟫ * Real.sin b) := by
      rw [key]
      have := mul_nonneg hsb'.le hv1
      have := mul_nonneg hsb (neg_nonneg.2 hv0.le)
      linarith
    exact (mul_nonneg_iff_of_pos_left hsa).1 this
  have hinter : (⋂ r > (0 : ℝ), s r) = ∅ := by
    ext v
    simp only [mem_iInter, mem_empty_iff_false, iff_false]
    intro hall
    have h0 := (hall 1 one_pos).2.2
    simp only [halfSp, mem_setOf_eq, inner_ee, Real.cos_zero, Real.sin_zero, mul_one,
      mul_zero, add_zero, not_le] at h0
    have hlim : Tendsto (fun r : ℝ => ⟪v, e₁⟫ * Real.cos r + ⟪v, e₂⟫ * Real.sin r)
        (𝓝[>] 0) (𝓝 (⟪v, e₁⟫ * Real.cos 0 + ⟪v, e₂⟫ * Real.sin 0)) :=
      ((continuous_const.mul Real.continuous_cos).add
        (continuous_const.mul Real.continuous_sin)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero] at hlim
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ ⟪v, e₁⟫ * Real.cos r + ⟪v, e₂⟫ * Real.sin r := by
      have : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
      filter_upwards [this] with r hr
      have := (hall r hr.1).2.1
      simp only [halfSp, mem_setOf_eq, inner_ee, min_eq_left hr.2.le] at this
      exact this
    have := ge_of_tendsto hlim hev
    linarith
  have hT := tendsto_measure_biInter_gt (μ := volume) (s := s) (a := (0 : ℝ))
    (fun r _ => (measurableSet_ball.inter ((measurableSet_halfSp _ _ _).diff
      (measurableSet_halfSp _ _ _))).nullMeasurableSet)
    hnest ⟨1, one_pos, ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne⟩
  rw [hinter, measure_empty] at hT
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), volume (s r) < ENNReal.ofReal ε :=
    hT.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))
  obtain ⟨η₀, hη₀, hη⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  refine ⟨min η₀ 1, lt_min hη₀ one_pos, fun r hr0 hrη => ?_⟩
  have hr1 : r < 1 := hrη.trans_le (min_le_right _ _)
  have hdist : dist r 0 < η₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr0]; exact hrη.trans_le (min_le_left _ _)
  have hlt := hη hdist hr0
  simp only [hs, min_eq_left hr1.le] at hlt
  unfold wA
  rw [zero_add]
  have hle : volume (trunc K ∩ (halfSp e₁ e₂ r \ halfSp e₁ e₂ 0)) ≤
      volume (ball (0 : E n) 1 ∩ (halfSp e₁ e₂ r \ halfSp e₁ e₂ 0)) :=
    measure_mono (inter_subset_inter_left _ inter_subset_right)
  exact (ENNReal.toReal_lt_of_lt_ofReal (hle.trans_lt hlt))


/-- **Quasi-concavity of `t ↦ vol(Q ∩ H_t)` along the arc.** -/
theorem fH_min_le {e₁ e₂ : E n} (h : Ortho e₁ e₂) {K : Set (E n)} (hK : Convex ℝ K)
    (hKc : ∀ x ∈ K, ∀ t : ℝ, 0 < t → t • x ∈ K) {L : ℝ} (hL : L < Real.pi)
    (hcurve : ∀ t ∈ Icc 0 L, ee e₁ e₂ t ∈ K) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθL : θ ≤ L) :
    min (fH K e₁ e₂ 0) (fH K e₁ e₂ L) ≤ fH K e₁ e₂ θ := by
  by_contra hcon
  push_neg at hcon
  have h0 : fH K e₁ e₂ θ < fH K e₁ e₂ 0 := hcon.trans_le (min_le_left _ _)
  have hLt : fH K e₁ e₂ θ < fH K e₁ e₂ L := hcon.trans_le (min_le_right _ _)
  have hθpos : 0 < θ := lt_of_le_of_ne hθ0 (by rintro rfl; exact lt_irrefl _ h0)
  set f := fH K e₁ e₂ with hf
  have hε : 0 < f L - f θ := sub_pos.2 hLt
  obtain ⟨η, hη, hsmall⟩ := wA_zero_small (e₁ := e₁) (e₂ := e₂) K hε
  obtain ⟨N, hN⟩ := exists_nat_gt (θ / η)
  have hNpos : (0 : ℝ) < N := lt_trans (div_pos hθpos hη) hN
  set hh := θ / N with hhh
  have hhpos : 0 < hh := div_pos hθpos hNpos
  have hhη : hh < η := by
    rw [hhh, div_lt_iff₀ hNpos]; rw [div_lt_iff₀ hη] at hN; linarith
  have hNhh : (N : ℝ) * hh = θ := by rw [hhh]; field_simp
  have hN1 : 1 ≤ N := by exact_mod_cast hNpos
  -- the last increment before `θ` is negative
  set a₀ := ((N : ℝ) - 1) * hh with ha₀
  have ha₀θ : a₀ + hh = θ := by rw [ha₀]; linarith
  have ha₀0 : 0 ≤ a₀ := by
    rw [ha₀]; apply mul_nonneg _ hhpos.le; have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    linarith
  have hsum1 : ∑ j ∈ Finset.range N, (f ((j : ℝ) * hh + hh) - f ((j : ℝ) * hh)) =
      f θ - f 0 := by
    have := Finset.sum_range_sub (fun j : ℕ => f ((j : ℝ) * hh)) N
    simp only [Nat.cast_succ, add_mul, one_mul, Nat.cast_zero, zero_mul] at this
    rw [this, hNhh]
  have hD0 : f (a₀ + hh) - f a₀ < 0 := by
    have hle : ∀ j ∈ Finset.range N, f (a₀ + hh) - f a₀ ≤
        f ((j : ℝ) * hh + hh) - f ((j : ℝ) * hh) := by
      intro j hj
      have hjN : (j : ℝ) + 1 ≤ N := by
        have := Finset.mem_range.1 hj; exact_mod_cast this
      exact fH_incr_antitone h hK hKc hL hcurve (by positivity)
        (by rw [ha₀]; exact mul_le_mul_of_nonneg_right (by linarith) hhpos.le) hhpos
        (by rw [ha₀θ]; exact hθL)
    have := Finset.card_nsmul_le_sum (Finset.range N) _ _ hle
    rw [Finset.card_range, hsum1, nsmul_eq_mul] at this
    have hlt : (N : ℝ) * (f (a₀ + hh) - f a₀) < 0 := by linarith
    by_contra hge; push_neg at hge
    nlinarith
  -- after `θ` all increments are negative
  set M := ⌊(L - θ) / hh⌋₊ with hM
  have hMle : (M : ℝ) * hh ≤ L - θ := by
    have := Nat.floor_le (div_nonneg (sub_nonneg.2 hθL) hhpos.le)
    rw [← hM] at this
    rwa [le_div_iff₀ hhpos] at this
  have hMlt : L - θ < ((M : ℝ) + 1) * hh := by
    have := Nat.lt_floor_add_one ((L - θ) / hh)
    rw [← hM, div_lt_iff₀ hhpos] at this
    exact this
  have hsum2 : f (θ + (M : ℝ) * hh) - f θ ≤ 0 := by
    have := Finset.sum_range_sub (fun j : ℕ => f (θ + (j : ℝ) * hh)) M
    simp only [Nat.cast_succ, add_mul, one_mul, Nat.cast_zero, zero_mul, add_zero] at this
    rw [← this]
    apply Finset.sum_nonpos
    intro j hj
    have hjM : (j : ℝ) + 1 ≤ M := by
      have := Finset.mem_range.1 hj; exact_mod_cast this
    have hD := fH_incr_antitone h hK hKc hL hcurve ha₀0
      (θ' := θ + (j : ℝ) * hh) (w := hh) (by rw [← ha₀θ]; nlinarith [hhpos]) hhpos
      (by nlinarith)
    have : θ + (j : ℝ) * hh + hh = θ + ((j : ℝ) * hh + hh) := by ring
    rw [this] at hD
    linarith
  -- the remaining short piece
  set g := θ + (M : ℝ) * hh with hg
  set r := L - g with hr
  have hr0 : 0 ≤ r := by rw [hr, hg]; linarith
  have hrh : r < hh := by rw [hr, hg]; linarith
  rcases hr0.eq_or_lt with hr0 | hr0
  · have : g = L := by linarith
    rw [this] at hsum2
    linarith
  · have hgL : g + r = L := by rw [hr]; ring
    have hinc := fH_add_sub K e₁ e₂ g r
    rw [hgL] at hinc
    have hA := wA_antitone h hK hKc hL hcurve le_rfl (by rw [hg]; positivity) hr0 hgL.le
    have hB : 0 ≤ wB K e₁ e₂ g r := ENNReal.toReal_nonneg
    have hs := hsmall r hr0 (hrh.trans hhη)
    rw [hf] at hsum2
    linarith


end Hemi

open Hemi in
theorem tube_pi_div_two (c : Sph n) :
    tube {c} (Real.pi / 2) = {u : Sph n | 0 ≤ ⟪(u : E n), (c : E n)⟫} := by
  ext u
  simp [tube, geoDist, InnerProductGeometry.angle, Real.arccos_le_pi_div_two]

theorem cone_smul_mem {P : Set (Sph n)} {v : E n} (hv : v ∈ cone P) {t : ℝ} (ht : 0 < t) :
    t • v ∈ cone P := by
  obtain ⟨s, hs, u, hu, rfl⟩ := hv
  exact ⟨t * s, mul_pos ht hs, u, hu, by rw [smul_smul]⟩

theorem cone_hemi_eq (P : Set (Sph n)) (c : Sph n) :
    (Ioo (0 : ℝ) 1 • (((↑) : Sph n → E n) '' (P ∩ {u : Sph n | 0 ≤ ⟪(u : E n), (c : E n)⟫})) :
      Set (E n)) =
      Hemi.trunc (cone P) ∩ {v | 0 ≤ ⟪v, (c : E n)⟫} := by
  ext v
  simp only [Set.mem_smul, mem_image, mem_Ioo, mem_inter_iff, mem_setOf_eq, Hemi.trunc,
    mem_ball_zero_iff]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, _, ⟨u, ⟨huP, huc⟩, rfl⟩, rfl⟩
    refine ⟨⟨⟨t, ht0, u, huP, rfl⟩, ?_⟩, ?_⟩
    · rw [norm_smul, norm_coe_sph, mul_one, Real.norm_eq_abs, abs_of_pos ht0]; exact ht1
    · rw [real_inner_smul_left]; exact mul_nonneg ht0.le huc
  · rintro ⟨⟨⟨t, ht0, u, huP, rfl⟩, hn⟩, hc⟩
    rw [norm_smul, norm_coe_sph, mul_one, Real.norm_eq_abs, abs_of_pos ht0] at hn
    rw [real_inner_smul_left] at hc
    exact ⟨t, ⟨ht0, hn⟩, _, ⟨u, ⟨huP, nonneg_of_mul_nonneg_right
      (by linarith) ht0 |> fun h => (by nlinarith [h] : 0 ≤ ⟪(u : E n), (c : E n)⟫)⟩, rfl⟩, rfl⟩



theorem sphereMeasure_hemi_eq {P : Set (Sph n)} (hPm : MeasurableSet P) (c : Sph n) :
    sphereMeasure n (P ∩ tube {c} (Real.pi / 2)) =
      (n + 1 : ℝ≥0∞) * volume (Hemi.trunc (cone P) ∩ {v | 0 ≤ ⟪v, (c : E n)⟫}) := by
  have hm : MeasurableSet {u : Sph n | 0 ≤ ⟪(u : E n), (c : E n)⟫} :=
    measurableSet_le measurable_const (continuous_subtype_val.inner continuous_const).measurable
  rw [tube_pi_div_two, sphereMeasure_eq_volume_cone (hPm.inter hm), cone_hemi_eq]

/-- An arc frame: for `x ≠ y` in a piece with convex cone, the arc from `x` to `y` through `z` is
`t ↦ e(t)`, `t ∈ [0, L]`, with `L < π`, and it stays in the cone. -/
theorem exists_arc_frame {P : Set (Sph n)} (hPc : Convex ℝ (cone P)) {x y z : Sph n}
    (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y)
    (hz : ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ (z : E n) = s • (x : E n) + t • (y : E n)) :
    ∃ e₁ e₂ : E n, ∃ L θ : ℝ, Hemi.Ortho e₁ e₂ ∧ L < Real.pi ∧
      (∀ t ∈ Icc 0 L, Hemi.ee e₁ e₂ t ∈ cone P) ∧ 0 ≤ θ ∧ θ ≤ L ∧
      Hemi.ee e₁ e₂ 0 = x ∧ Hemi.ee e₁ e₂ L = y ∧ Hemi.ee e₁ e₂ θ = z := by
  obtain ⟨s, t, hs, ht, hzeq⟩ := hz
  have hxK : (x : E n) ∈ cone P := ⟨1, one_pos, x, hx, by simp⟩
  have hyK : (y : E n) ∈ cone P := ⟨1, one_pos, y, hy, by simp⟩
  have hKc : ∀ v ∈ cone P, ∀ r : ℝ, 0 < r → r • v ∈ cone P := fun v hv r hr =>
    cone_smul_mem hv hr
  have hxn := norm_coe_sph x
  have hyn := norm_coe_sph y
  have hzn := norm_coe_sph z
  set c := ⟪(x : E n), (y : E n)⟫ with hc
  have hxx : ⟪(x : E n), (x : E n)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hxn]; norm_num
  have hyy : ⟪(y : E n), (y : E n)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hyn]; norm_num
  -- `c < 1` and `-1 < c`
  have hc1 : c < 1 := by
    by_contra h1
    have hle : c ≤ 1 := by
      have := real_inner_le_norm (x : E n) (y : E n); rw [hxn, hyn] at this; linarith
    have : ‖(x : E n) - y‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hxn, hyn, ← hc]; nlinarith
    exact hxy (Subtype.ext (sub_eq_zero.1 (by simpa using this)))
  have hcm1 : -1 < c := by
    by_contra h1
    have hle : -1 ≤ c := by
      have := neg_le_of_abs_le (abs_real_inner_le_norm (x : E n) (y : E n))
      rw [hxn, hyn] at this; linarith
    have h0 : ‖(x : E n) + y‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hxn, hyn, ← hc]; nlinarith
    have hsum : (x : E n) + y = 0 := by simpa using h0
    have hmid : (1 / 2 : ℝ) • (x : E n) + (1 / 2 : ℝ) • (y : E n) ∈ cone P :=
      hPc hxK hyK (by norm_num) (by norm_num) (by norm_num)
    rw [← smul_add, hsum, smul_zero] at hmid
    obtain ⟨r, hr, u, -, hu⟩ := hmid
    exact smul_ne_zero hr.ne' (coe_sph_ne_zero u) hu.symm
  -- the frame
  set u : E n := (y : E n) - c • (x : E n) with hu
  have hun2 : ‖u‖ ^ 2 = 1 - c ^ 2 := by
    rw [hu, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hxx, hyy, real_inner_comm (x : E n) (y : E n), ← hc]
    ring
  have hunpos : 0 < ‖u‖ := by
    have : 0 < ‖u‖ ^ 2 := by rw [hun2]; nlinarith
    by_contra hle
    push_neg at hle
    have h0 : ‖u‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0] at this; norm_num at this
  have hun : ‖u‖ = √(1 - c ^ 2) := by
    rw [← hun2, Real.sqrt_sq (norm_nonneg _)]
  set e₂ : E n := ‖u‖⁻¹ • u with he₂
  have hxu : ⟪(x : E n), u⟫ = 0 := by
    rw [hu, inner_sub_right, real_inner_smul_right, hxx, ← hc]; ring
  have hortho : Hemi.Ortho (x : E n) e₂ := by
    refine ⟨hxn, ?_, ?_⟩
    · rw [he₂, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hunpos.ne']
    · rw [he₂, real_inner_smul_right, hxu, mul_zero]
  set L := Real.arccos c with hL
  have hLpi : L < Real.pi := Real.arccos_lt_pi.2 hcm1
  have hL0 : 0 < L := Real.arccos_pos.2 hc1
  have hcosL : Real.cos L = c := Real.cos_arccos hcm1.le hc1.le
  have hsinL : Real.sin L = ‖u‖ := by rw [hL, Real.sin_arccos, hun]
  have hyee : Hemi.ee (x : E n) e₂ L = y := by
    rw [Hemi.ee, hcosL, hsinL, he₂, smul_smul, mul_inv_cancel₀ hunpos.ne', one_smul, hu]
    abel
  have hx0 : Hemi.ee (x : E n) e₂ 0 = x := by simp [Hemi.ee]
  -- the point `z`
  set p := s + t * c with hp
  set q := t * ‖u‖ with hq
  have hzpq : (z : E n) = p • (x : E n) + q • e₂ := by
    rw [hzeq, hp, hq, he₂, smul_smul, mul_assoc, mul_inv_cancel₀ hunpos.ne', mul_one,
      show (y : E n) = c • (x : E n) + u by rw [hu]; abel]
    module
  have hpq : p ^ 2 + q ^ 2 = 1 := by
    have h1 : ‖(z : E n)‖ ^ 2 = 1 := by rw [hzn]; norm_num
    rw [hzpq, ← real_inner_self_eq_norm_sq] at h1
    have h22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hortho.norm₂]; norm_num
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hxx, h22, hortho.inner₁₂, real_inner_comm (x : E n) e₂] at h1
    linarith
  have hq0 : 0 ≤ q := mul_nonneg ht hunpos.le
  have hp1 : p ≤ 1 := by nlinarith
  have hpm1 : -1 ≤ p := by nlinarith
  set θ := Real.arccos p with hθ
  have hcosθ : Real.cos θ = p := Real.cos_arccos hpm1 hp1
  have hsinθ : Real.sin θ = q := by
    rw [hθ, Real.sin_arccos, show 1 - p ^ 2 = q ^ 2 by linarith, Real.sqrt_sq hq0]
  have hzee : Hemi.ee (x : E n) e₂ θ = z := by rw [Hemi.ee, hcosθ, hsinθ, hzpq]
  have hθL : θ ≤ L := by
    by_contra hlt
    push_neg at hlt
    have hsin : Real.sin (L - θ) = s * ‖u‖ := by
      rw [Real.sin_sub, hcosθ, hsinθ, hcosL, hsinL, hp, hq]; ring
    have hneg : Real.sin (L - θ) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith)
        (by linarith [Real.arccos_le_pi p])
    have : 0 ≤ s * ‖u‖ := mul_nonneg hs hunpos.le
    linarith
  refine ⟨x, e₂, L, θ, hortho, hLpi, ?_, Real.arccos_nonneg _, hθL, hx0, hyee, hzee⟩
  -- the arc lies in the cone
  intro r hr
  rcases hr.1.eq_or_lt with hr0 | hr0
  · rw [← hr0, hx0]; exact hxK
  have hsL : 0 < Real.sin L := Real.sin_pos_of_pos_of_lt_pi hL0 hLpi
  have hsr : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith [hr.2])
  have hsLr : 0 ≤ Real.sin (L - r) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hr.2]) (by linarith)
  have hid : Hemi.ee (x : E n) e₂ r =
      (Real.sin L)⁻¹ • (Real.sin r • (y : E n) + Real.sin (L - r) • (x : E n)) := by
    have h2 : Real.sin L • Hemi.ee (x : E n) e₂ r =
        Real.sin r • Hemi.ee (x : E n) e₂ L + Real.sin (L - r) • Hemi.ee (x : E n) e₂ 0 := by
      simp only [Hemi.ee, Real.sin_sub, Real.cos_zero, Real.sin_zero, smul_add, smul_smul,
        one_smul, zero_smul, add_zero]
      module
    rw [hyee, hx0] at h2
    rw [← h2, smul_smul, inv_mul_cancel₀ hsL.ne', one_smul]
  rw [hid]
  exact hKc _ (Hemi.add_nonneg_smul_mem hPc hKc (hKc _ hyK _ hsr) hxK hsLr) _
    (inv_pos.2 hsL)

/-- **The key lemma for hemispheres (`r = π/2`).**  For a measurable `P ⊆ 𝕊ⁿ` with convex cone,
`x, y ∈ P` and `z` on the arc `[x, y]`, the closed hemisphere around `z` carries at least as much of
`P` as the smaller of the hemispheres around `x` and `y`. -/
theorem sphereMeasure_inter_hemisphere_quasiconcave {P : Set (Sph n)} (hPm : MeasurableSet P)
    (hPc : Convex ℝ (cone P)) {x y z : Sph n} (hx : x ∈ P) (hy : y ∈ P)
    (hz : ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ (z : E n) = s • (x : E n) + t • (y : E n)) :
    min (sphereMeasure n (P ∩ tube {x} (Real.pi / 2)))
        (sphereMeasure n (P ∩ tube {y} (Real.pi / 2))) ≤
      sphereMeasure n (P ∩ tube {z} (Real.pi / 2)) := by
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨s, t, hs, ht, hzeq⟩ := hz
    have hzx : z = x := by
      have h1 : ‖(z : E n)‖ = 1 := norm_coe_sph z
      rw [hzeq, ← add_smul, norm_smul, norm_coe_sph, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (add_nonneg hs ht)] at h1
      exact Subtype.ext (by rw [hzeq, ← add_smul, h1, one_smul])
    rw [hzx, min_self]
  obtain ⟨e₁, e₂, L, θ, hor, hLpi, hcurve, hθ0, hθL, hx0, hyL, hzθ⟩ :=
    exists_arc_frame hPc hx hy hxy hz
  have hKc : ∀ v ∈ cone P, ∀ r : ℝ, 0 < r → r • v ∈ cone P := fun v hv r hr =>
    cone_smul_mem hv hr
  have key := Hemi.fH_min_le hor hPc hKc hLpi hcurve hθ0 hθL
  have hrepr : ∀ (τ : ℝ) (c : Sph n), Hemi.ee e₁ e₂ τ = c →
      sphereMeasure n (P ∩ tube {c} (Real.pi / 2)) =
        (n + 1 : ℝ≥0∞) * ENNReal.ofReal (Hemi.fH (cone P) e₁ e₂ τ) := by
    intro τ c hτ
    rw [sphereMeasure_hemi_eq hPm, Hemi.fH, ENNReal.ofReal_toReal
      (Hemi.volume_trunc_inter_ne_top _ _)]
    congr 2
    ext v; simp [Hemi.halfSp, hτ]
  rw [hrepr 0 x hx0, hrepr L y hyL, hrepr θ z hzθ]
  rcases min_le_iff.1 key with h | h
  · exact min_le_of_left_le (by gcongr)
  · exact min_le_of_right_le (by gcongr)

end Waist
