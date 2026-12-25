module

public import JoinNormalization
public import PieceSecant
public import MathlibImports

@[expose] public section

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Set Filter Topology

namespace PL

section Wave

def harmonicX (s b u : ℝ) : ℝ :=
  s + b^2 / (2*s) * Real.cos (4*Real.pi*u)

def harmonicY (b u : ℝ) : ℝ :=
  Real.sqrt 2 * b * Real.sin (2*Real.pi*u)

def harmonicPrimitiveX (s b u : ℝ) : ℝ :=
  b^2 / (8*Real.pi*s) * Real.sin (4*Real.pi*u)

def harmonicPrimitiveY (b u : ℝ) : ℝ :=
  -(Real.sqrt 2 * b / (2*Real.pi)) * Real.cos (2*Real.pi*u)

theorem harmonic_primitiveX_deriv (s b u : ℝ) (hs : s ≠ 0) :
    HasDerivAt (harmonicPrimitiveX s b) (harmonicX s b u - s) u := by
  have h := (((hasDerivAt_id u).const_mul (4*Real.pi)).sin).const_mul
    (b^2 / (8*Real.pi*s))
  convert h using 1
  · rfl
  · simp only [id_eq]
    unfold harmonicX
    field_simp [hs, Real.pi_ne_zero]
    ring

theorem harmonic_primitiveY_deriv (b u : ℝ) :
    HasDerivAt (harmonicPrimitiveY b) (harmonicY b u) u := by
  have h := (((hasDerivAt_id u).const_mul (2*Real.pi)).cos).const_mul
    (-(Real.sqrt 2 * b / (2*Real.pi)))
  convert h using 1
  · rfl
  · simp only [id_eq]
    unfold harmonicY
    field_simp [Real.pi_ne_zero]


theorem harmonic_metric (s b u : ℝ) (hs : s ≠ 0) :
    harmonicX s b u ^ 2 + harmonicY b u ^ 2 =
      s^2 + b^2 + b^4 / (4*s^2) * Real.cos (4*Real.pi*u)^2 := by
  have hc : Real.cos (4*Real.pi*u) = 1 - 2 * Real.sin (2*Real.pi*u)^2 := by
    rw [show 4*Real.pi*u = 2*(2*Real.pi*u) by ring, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (2*Real.pi*u)]
  unfold harmonicX harmonicY
  have ht : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hs]
  rw [hc]
  ring_nf
  rw [ht]
  ring

theorem harmonic_forward (s b u : ℝ) (hs : 0 < s) (hb : 0 ≤ b) (hbs : b ≤ s) :
    s/2 ≤ harmonicX s b u := by
  unfold harmonicX
  have hcoef : 0 ≤ b^2/(2*s) := by positivity
  have h := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (4*Real.pi*u)) hcoef
  have h1 : b^2 / (2*s) ≤ s/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*s)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hbs) (add_nonneg hs.le hb)]
  linarith

theorem harmonic_metric_error (s b u : ℝ) (hs : 0 < s) :
    s^2+b^2 ≤ harmonicX s b u^2 + harmonicY b u^2 ∧
      harmonicX s b u^2 + harmonicY b u^2 ≤ s^2+b^2+b^4/(4*s^2) := by
  rw [harmonic_metric s b u hs.ne']
  have hc : Real.cos (4*Real.pi*u)^2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (4*Real.pi*u), sq_nonneg (Real.sin (4*Real.pi*u))]
  have hp : 0 ≤ b^4/(4*s^2) := by positivity
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hp (sq_nonneg _))
  · linarith [mul_le_mul_of_nonneg_left hc hp]

/-- The primitive of the two-harmonic wave with variable orthogonal frame.
Here the frame vectors are fixed for differentiation in the fast variable. -/
theorem harmonic_vector_primitive {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (e₁ e₂ : F) (s b u : ℝ) (hs : s ≠ 0) :
    HasDerivAt (fun v ↦ harmonicPrimitiveX s b v • e₁ +
      harmonicPrimitiveY b v • e₂)
      ((harmonicX s b u-s) • e₁+harmonicY b u • e₂) u :=
  ((harmonic_primitiveX_deriv s b u hs).smul_const e₁).add
    ((harmonic_primitiveY_deriv b u).smul_const e₂)

/-- Vector version of (A3) on an orthonormal frame, with all other
longitudinal columns kept fixed. -/
theorem harmonic_frame_metric {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (e₁ e₂ w : F) (s b u a : ℝ) (hs : s ≠ 0)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (h12 : inner ℝ e₁ e₂ = 0)
    (hw1 : inner ℝ w e₁ = 0) (hw2 : inner ℝ w e₂ = 0) :
    ‖w + a • (harmonicX s b u • e₁ + harmonicY b u • e₂)‖^2 =
      ‖w + (a*s) • e₁‖^2+
        a^2*(b^2+b^4/(4*s^2)*Real.cos (4*Real.pi*u)^2) := by
  have h := harmonic_metric s b u hs
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_smul_left, inner_smul_right, inner_add_right, conj_trivial, h12,
    hw1,hw2,he₁,he₂] at *
  linear_combination a^2*h

end Wave

section PrimitiveMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Projective phase centered at the affine hull of a contact list. Its
derivative is explicit, so no smooth choice of basis in the annihilator
is needed. -/
theorem projective_phase_deriv (α h : E →L[ℝ] ℝ) (p x : E)
    (hnz : h (x-p) ≠ 0) :
    HasFDerivAt (fun t ↦ α (t-p)/h (t-p))
      ((h (x-p))⁻¹ • α - (α (x-p)/(h (x-p))^2) • h) x := by
  have hα : HasFDerivAt (fun t ↦ α (t-p)) α x := by
    simpa only [map_sub] using (α.hasFDerivAt (x := x)).sub_const (α p)
  have hh : HasFDerivAt (fun t ↦ h (t-p)) h x := by
    simpa only [map_sub] using (h.hasFDerivAt (x := x)).sub_const (h p)
  have hi := (hasDerivAt_inv hnz).hasFDerivAt.comp x hh
  have hf := hα.mul hi
  convert hf using 1
  · ext t
    simp [div_eq_mul_inv]
  · ext v
    change (h (x-p))⁻¹ * α v - (α (x-p)/(h (x-p))^2)*h v = _
    simp [ContinuousLinearMap.comp_apply]
    field_simp [hnz] <;> ring

theorem projective_phase_annihilates (α h : E →L[ℝ] ℝ) (p pᵢ x : E)
    (hnz : h (x-p) ≠ 0) (hα : α (pᵢ-p) = 0) (hh : h (pᵢ-p) = 0) :
    ((h (x-p))⁻¹ • α - (α (x-p)/(h (x-p))^2) • h) (x-pᵢ) = 0 := by
  have he : x-pᵢ = (x-p)-(pᵢ-p) := by abel
  change (h (x-p))⁻¹ * α (x-pᵢ) - (α (x-p)/(h (x-p))^2)*h (x-pᵢ) = 0
  have hA : α (x-pᵢ) = α (x-p) := by rw [he, map_sub, hα, sub_zero]
  have hH : h (x-pᵢ) = h (x-p) := by rw [he, map_sub, hh, sub_zero]
  rw [hA,hH]
  field_simp [hnz] <;> ring

end PrimitiveMetric

section Contact
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The contact estimate describes a closed ball, including zero defect. -/
theorem contact_ball_iff (v w : F) (η : ℝ) :
    ‖v-w‖^2 ≤ η^2*(‖w‖^2-‖v‖^2) ↔
      ‖(1+η^2) • v-w‖^2 ≤ η^4*‖w‖^2 := by
  have h : ‖(1+η^2) • v-w‖^2 - η^4*‖w‖^2 =
      (1+η^2)*(‖v-w‖^2-η^2*(‖w‖^2-‖v‖^2)) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, inner_smul_left, conj_trivial]
    ring
  have hp : 0 < 1+η^2 := by positivity
  constructor
  · intro hle
    linarith [mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hle)]
  · intro hle
    apply le_of_not_gt
    intro hn
    linarith [mul_pos hp (sub_pos.mpr hn)]

/-- Exact identity replacing the tangent estimate (42). -/
theorem barycentric_defect_two_points (y p w : E) (Y q W : F) (u : ℝ)
    (hcontact : ‖y-p‖ = ‖Y-q‖) :
    (1-u)*(‖w-y‖^2-‖W-Y‖^2)+u*(‖w-p‖^2-‖W-q‖^2) =
      ‖w-((1-u) • y+u • p)‖^2-‖W-((1-u) • Y+u • q)‖^2 := by
  have h := congrArg (fun r : ℝ ↦ r^2) hcontact
  simp only [norm_sub_sq_real, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, inner_add_right, inner_smul_left, inner_smul_right,
    conj_trivial] at *
  linear_combination (u*(1-u))*h

theorem barycentric_defect_upper (y p w : E) (Y q W : F) (u : ℝ)
    (hu : 0 < u) (hu1 : u ≤ 1) (hcontact : ‖y-p‖ = ‖Y-q‖)
    (hY : ‖W-Y‖ ≤ ‖w-y‖) :
    ‖w-p‖^2-‖W-q‖^2 ≤ ‖w-((1-u) • y+u • p)‖^2/u := by
  have h := barycentric_defect_two_points y p w Y q W u hcontact
  apply (le_div_iff₀ hu).mpr
  have hnon : 0 ≤ (1-u)*(‖w-y‖^2-‖W-Y‖^2) :=
    mul_nonneg (sub_nonneg.mpr hu1)
      (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hY 2))
  linarith [sq_nonneg ‖W-((1-u) • Y+u • q)‖]

/-- Scalar version of the improved collision test (A2).
The right side is strictly positive for sufficiently small tolerances. -/
theorem simplified_collision_lower (D K : F) (g a η δ error : ℝ)
    (hg : 0 ≤ g) (_hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hdef : 2*inner ℝ D K = g-‖K‖^2)
    (hK : ‖K‖ ≤ η*Real.sqrt g)
    (hsec : |a-inner ℝ D K| ≤ δ*Real.sqrt g*‖K‖ + error) :
    ((1-η^2)/2-δ*η)*g-error ≤ a := by
  have hs := Real.sq_sqrt hg
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hK 2
  rw [mul_pow,hs] at hsq
  have hcross := mul_le_mul_of_nonneg_left hK
    (mul_nonneg hδ (Real.sqrt_nonneg g))
  have he : δ*Real.sqrt g*(η*Real.sqrt g) = δ*η*g := by
    rw [show δ*Real.sqrt g*(η*Real.sqrt g) = δ*η*(Real.sqrt g)^2 by ring,hs]
  rw [he] at hcross
  have hl : -(δ*Real.sqrt g*‖K‖+error) ≤ a-inner ℝ D K :=
    (abs_le.mp hsec).1
  linarith

/-- Formula (C5) in a form using a displacement in the active subspace.
Any lower bound for the full contact defect transfers to the joined slope. -/
theorem joined_contact_gap
    (T A : E →ₗ[ℝ] F) (z v : E) (target : F) (c h : ℝ)
    (hc : 0 ≤ c) (hsep : h ≤ ‖z-v‖)
    (hlower : ∀ x, c * ‖x‖ ≤ ‖T x-A x‖)
    (hformula : target = A (z-v)+T v) :
    c*h ≤ ‖T z-target‖ := by
  rw [hformula,show T z-(A (z-v)+T v) = T (z-v)-A (z-v) by simp only [map_sub]; abel]
  exact (mul_le_mul_of_nonneg_left hsep hc).trans (hlower _)

/-- The defect of any partial affine contact transfer is bounded on the
whole contact space by convexity, without solving a Schur complement. -/
theorem partial_join_contact_ball
    (T A : E →ₗ[ℝ] F) (z v : E) (target : F) (η : ℝ)
    (hformula : target = A (z-v)+T v)
    (hdef : ‖z‖^2-‖target‖^2 = ‖z-v‖^2-‖A (z-v)‖^2)
    (hbound : ∀ x, ‖T x-A x‖^2 ≤ η^2*(‖x‖^2-‖A x‖^2)) :
    ‖T z-target‖^2 ≤ η^2*(‖z‖^2-‖target‖^2) := by
  rw [hdef,hformula, show T z-(A (z-v)+T v) = T (z-v)-A (z-v) by simp only [map_sub]; abel]
  exact hbound _

end Contact
section Localization

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι : Type*} [Fintype ι]

/-- Quantitative form of the source localization lemma. Both joins can be
formed using frozen exterior points and the original (possibly tiny) weights.
The error is measured relative to the larger exterior mass. -/
theorem frozen_join_localization {p : ι → E} {q : ι → F} {U : E → F}
    (J K : MarkedJoin p q U)
    (hmarks : ∀ i j, ‖q i-q j‖ ≤ ‖p i-p j‖)
    (hext : ‖U J.y-U K.y‖ ≤ ‖J.y-K.y‖)
    (hr : 0 < J.weight none) (δ ε : ℝ)
    (_hδ : 0 < δ) (_hε : 0 ≤ ε)
    (hmass : δ * J.weight none ≤ K.weight none)
    (hclose : ‖J.point-K.point‖ ≤ ε * J.weight none) :
    δ * (‖J.y-K.y‖^2-‖U J.y-U K.y‖^2) ≤ ε^2 := by
  -- Use the unsimplified version, retaining the old exterior defect.
  have h := supported_join_defect J.weight K.weight J.source K.source
    J.target K.target J.total K.total J.nonneg K.nonneg
    J.internal_exact K.internal_exact
    (fun i j _ _ => J.cross_short K hmarks hext i j) none none
  change J.weight none*K.weight none*(‖J.y-K.y‖^2-‖U J.y-U K.y‖^2) ≤
    ‖J.point-K.point‖^2-‖J.image-K.image‖^2 at h
  have hg : 0 ≤ ‖J.y-K.y‖^2-‖U J.y-U K.y‖^2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hext 2)
  have hprod : J.weight none * (δ * J.weight none) ≤ J.weight none * K.weight none :=
    mul_le_mul_of_nonneg_left hmass hr.le
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hclose 2
  have hfinal : J.weight none^2 * (δ * (‖J.y-K.y‖^2-‖U J.y-U K.y‖^2)) ≤
      J.weight none^2 * ε^2 := by
    calc
      _ = (J.weight none*(δ*J.weight none))*(‖J.y-K.y‖^2-‖U J.y-U K.y‖^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hprod hg
      _ ≤ ‖J.point-K.point‖^2 := h.trans (sub_le_self _ (sq_nonneg _))
      _ ≤ _ := hsq.trans (by ring_nf; exact le_rfl)
  exact le_of_mul_le_mul_left hfinal (sq_pos_of_pos hr)

/-- A useful consequence when the frozen arguments are strictly short.
No cone closure or interpolation of representations enters the result. -/
theorem frozen_join_separation {p : ι → E} {q : ι → F} {U : E → F}
    (J K : MarkedJoin p q U)
    (hmarks : ∀ i j, ‖q i-q j‖ ≤ ‖p i-p j‖)
    (hext : ‖U J.y-U K.y‖ < ‖J.y-K.y‖)
    (hr : 0 < J.weight none) (δ : ℝ) (hδ : 0 < δ)
    (hmass : δ * J.weight none ≤ K.weight none) :
    Real.sqrt (δ*(‖J.y-K.y‖^2-‖U J.y-U K.y‖^2)) * J.weight none ≤
      ‖J.point-K.point‖ := by
  let ε := ‖J.point-K.point‖ / J.weight none
  have hε : 0 ≤ ε := div_nonneg (norm_nonneg _) hr.le
  have he : ε * J.weight none = ‖J.point-K.point‖ :=
    div_mul_cancel₀ _ hr.ne'
  have hh := frozen_join_localization J K hmarks hext.le hr δ ε hδ hε hmass he.ge
  have hs : 0 ≤ δ*(‖J.y-K.y‖^2-‖U J.y-U K.y‖^2) :=
    mul_nonneg hδ.le (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hext.le 2))
  have hs' : Real.sqrt (δ*(‖J.y-K.y‖^2-‖U J.y-U K.y‖^2)) ≤ ε := by
    exact (Real.sqrt_le_iff).mpr ⟨hε, hh⟩
  exact (mul_le_mul_of_nonneg_right hs' hr.le).trans he.le

/-- Freezing the exterior point preserves exact old contacts if the support
is active at the limit. Other weights remain unchanged. -/
def MarkedJoin.freeze {p : ι → E} {q : ι → F} {U V : E → F}
    (J : MarkedJoin p q U) (y₀ : E)
    (hadm : ∀ i, ‖V y₀-q i‖ ≤ ‖y₀-p i‖)
    (hact : ∀ i, 0 < J.weight (some i) → ‖V y₀-q i‖ = ‖y₀-p i‖) :
    MarkedJoin p q V :=
  ⟨y₀,J.weight,J.nonneg,J.total,hadm,hact,J.rigid⟩

theorem MarkedJoin.freeze_point_sub {p : ι → E} {q : ι → F} {U V : E → F}
    (J : MarkedJoin p q U) (y₀ : E)
    (hadm : ∀ i, ‖V y₀-q i‖ ≤ ‖y₀-p i‖)
    (hact : ∀ i, 0 < J.weight (some i) → ‖V y₀-q i‖ = ‖y₀-p i‖) :
    (J.freeze y₀ hadm hact).point-J.point = J.weight none • (y₀-J.y) := by
  simp [MarkedJoin.point, barycenter, Fintype.sum_option, MarkedJoin.freeze,
    MarkedJoin.source, smul_sub]

/-- Quantitative comparison after replacing exterior points by exact old
arguments. In applications the three errors tend to zero. -/
theorem freeze_comparison {p : ι → E} {q : ι → F} {U V : E → F}
    (J K : MarkedJoin p q U) (y₀ z₀ : E)
    (ha : ∀ i, ‖V y₀-q i‖ ≤ ‖y₀-p i‖)
    (hb : ∀ i, ‖V z₀-q i‖ ≤ ‖z₀-p i‖)
    (hc : ∀ i, 0 < J.weight (some i) → ‖V y₀-q i‖ = ‖y₀-p i‖)
    (hd : ∀ i, 0 < K.weight (some i) → ‖V z₀-q i‖ = ‖z₀-p i‖)
    (hmarks : ∀ i j, ‖q i-q j‖ ≤ ‖p i-p j‖)
    (hext : ‖V y₀-V z₀‖ ≤ ‖y₀-z₀‖)
    (hr : 0 < J.weight none)
    (δ M e : ℝ) (hδ : 0 < δ) (he : 0 ≤ e)
    (hlower : δ*J.weight none ≤ K.weight none)
    (hupper : K.weight none ≤ M*J.weight none)
    (hclose : ‖J.point-K.point‖ ≤ e*J.weight none) :
    δ*(‖y₀-z₀‖^2-‖V y₀-V z₀‖^2) ≤
      (e+‖y₀-J.y‖+M*‖z₀-K.y‖)^2 := by
  let J' := J.freeze y₀ ha hc
  let K' := K.freeze z₀ hb hd
  have hJ := J.freeze_point_sub y₀ ha hc
  have hK := K.freeze_point_sub z₀ hb hd
  change J'.point-J.point = _ at hJ
  change K'.point-K.point = _ at hK
  have hdiff : J'.point-K'.point =
      (J'.point-J.point)+(J.point-K.point)-(K'.point-K.point) := by abel
  have hM : 0 ≤ M := by
    by_contra! h
    have hm := mul_neg_of_neg_of_pos h hr
    linarith [K.nonneg none]
  have hh : ‖J'.point-K'.point‖ ≤ (e+‖y₀-J.y‖+M*‖z₀-K.y‖)*J.weight none := by
    rw [hdiff]
    calc
      _ ≤ ‖J'.point-J.point‖+‖J.point-K.point‖+‖K'.point-K.point‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ _ := by
        rw [hJ,hK,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
          abs_of_nonneg hr.le,abs_of_nonneg (K.nonneg none)]
        have hh := mul_le_mul_of_nonneg_right hupper (norm_nonneg (z₀-K.y))
        nlinarith only [hclose,hh]
  exact frozen_join_localization J' K' hmarks hext hr δ _
    hδ (by positivity) hlower hh

/-- The affine heights control relative exterior masses when the source
points differ by much less than the first mass. This works even if the
two supports lie in different proper faces. -/
theorem mass_comparison_of_heights {κ : Type*} [Fintype κ]
    (h : κ → E →ᵃ[ℝ] ℝ) (x x' : E) (r r' δ e : ℝ)
    (hr : 0 ≤ r) (hδ : 0 < δ) (he : 0 ≤ e)
    (h₁ : ∀ j, δ*r ≤ h j x) (h₂ : ∃ j, h j x ≤ r)
    (h₁' : ∀ j, δ*r' ≤ h j x') (h₂' : ∃ j, h j x' ≤ r')
    (hclose : ∀ j, |h j x-h j x'| ≤ e*r) :
    (δ-e)*r ≤ r' ∧ r' ≤ ((1+e)/δ)*r := by
  obtain ⟨i,hi⟩ := h₂
  obtain ⟨j,hj⟩ := h₂'
  refine ⟨?_,?_⟩
  · have hh := (abs_le.mp (hclose j)).2
    linarith [h₁ j]
  · have hh := (abs_le.mp (hclose i)).1
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hδ).mpr
    linarith [h₁' i]

/-- Limit conclusion for the comparison from §12 and §13. Only old
admissibility of the two limits, support stability, and a relative mass
bound are used. The two new exterior maps may vary along the sequence. -/
theorem frozen_join_limit_eq {p : ι → E} {q : ι → F}
    {U : ℕ → E → F} {V : E → F} (J K : (n : ℕ) → MarkedJoin p q (U n))
    (y₀ z₀ : E)
    (hy : Tendsto (fun n ↦ (J n).y) atTop (𝓝 y₀))
    (hz : Tendsto (fun n ↦ (K n).y) atTop (𝓝 z₀))
    (ha : ∀ i, ‖V y₀-q i‖ ≤ ‖y₀-p i‖)
    (hb : ∀ i, ‖V z₀-q i‖ ≤ ‖z₀-p i‖)
    (hc : ∀ᶠ n in atTop, ∀ i, 0 < (J n).weight (some i) → ‖V y₀-q i‖ = ‖y₀-p i‖)
    (hd : ∀ᶠ n in atTop, ∀ i, 0 < (K n).weight (some i) → ‖V z₀-q i‖ = ‖z₀-p i‖)
    (hmarks : ∀ i j, ‖q i-q j‖ ≤ ‖p i-p j‖)
    (hshort : y₀ ≠ z₀ → ‖V y₀-V z₀‖ < ‖y₀-z₀‖)
    (δ M : ℝ) (hδ : 0 < δ)
    (he : ℕ → ℝ) (he₀ : ∀ n, 0 ≤ he n)
    (helim : Tendsto he atTop (𝓝 0))
    (hweight : ∀ᶠ n in atTop, 0 < (J n).weight none ∧
      δ*(J n).weight none ≤ (K n).weight none ∧
      (K n).weight none ≤ M*(J n).weight none)
    (hclose : ∀ᶠ n in atTop, ‖(J n).point-(K n).point‖ ≤ he n*(J n).weight none) :
    y₀ = z₀ := by
  by_contra hne
  have hpos : 0 < δ*(‖y₀-z₀‖^2-‖V y₀-V z₀‖^2) :=
    mul_pos hδ (sub_pos.mpr (pow_lt_pow_left₀ (hshort hne) (norm_nonneg _) (by norm_num)))
  have hy' : Tendsto (fun n ↦ ‖y₀-(J n).y‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := y₀)).sub hy |>.norm
  have hz' : Tendsto (fun n ↦ ‖z₀-(K n).y‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := z₀)).sub hz |>.norm
  have hlim : Tendsto (fun n ↦ (he n+‖y₀-(J n).y‖+M*‖z₀-(K n).y‖)^2)
      atTop (𝓝 0) := by
    simpa using ((helim.add hy').add (tendsto_const_nhds.mul hz')).pow 2
  have hup := hlim.eventually (gt_mem_nhds hpos)
  have hall : ∀ᶠ _ in (atTop : Filter ℕ), False := by
    filter_upwards [hc,hd,hweight,hclose,hup] with n hcn hdn hwn hxn hlt
    exact (not_lt_of_ge (freeze_comparison (J n) (K n) y₀ z₀ ha hb hcn hdn
      hmarks (hshort hne).le hwn.1 δ M (he n) hδ (he₀ n) hwn.2.1 hwn.2.2 hxn)) hlt
  obtain ⟨_,hf⟩ := hall.exists
  exact hf

end Localization

end PL
