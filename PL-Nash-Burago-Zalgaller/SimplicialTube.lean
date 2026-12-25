module

public import MathlibImports
public import PolyhedralBridge

@[expose] public section

/-!
# Simplicial Tubular Coordinates on Cofaces (Module B)

Formalizes the simplicial geometry around a face `τ ∈ X.K.faces`:
1. Barycenter of a simplex `simplexBarycenter τ` and its membership in `simplex τ`.
2. Orthogonal tubular decomposition `(proj_τ x, z_τ x, r_τ x)` around `aff(X.chart σ '' τ)`
   inside each coface `σ ⊇ τ`.
3. Compatibility of the longitudinal projection and transverse radius `r_τ` across
   any two cofaces `σ₁, σ₂ ⊇ τ` sharing a point `x ∈ simplex σ₁ ∩ simplex σ₂`, derived
   directly from `X.compatible`.
4. Convexity of the §8 wedge domain `D = {(t, z) | ∀ i, |z| < c₀ * h_i(t)}` (Eq. (38)).
-/

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Set Metric Topology Geometry

namespace PL

section BarycenterAndTube

/-- The barycenter `(τ.card : ℝ)⁻¹ • ∑ v ∈ τ, v` of a nonempty finite set of vertices. -/
def simplexBarycenter {m : ℕ} (τ : Finset (PL.𝔼 m)) : PL.𝔼 m :=
  (τ.card : ℝ)⁻¹ • ∑ v ∈ τ, v

theorem simplexBarycenter_mem_simplex {m : ℕ} {τ : Finset (PL.𝔼 m)} (hne : τ.Nonempty) :
    simplexBarycenter τ ∈ simplex τ := by
  have hcard_pos : (0 : ℝ) < (τ.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  unfold simplexBarycenter simplex
  rw [Finset.convexHull_eq]
  refine ⟨fun _ ↦ (τ.card : ℝ)⁻¹, fun _ _ ↦ inv_nonneg.mpr hcard_pos.le, ?_, ?_⟩
  · simp [hcard_pos.ne']
  · simp [Finset.centerMass, Finset.smul_sum, hcard_pos.ne']

/-- Orthogonal projection onto an affine subspace `A ⊆ E` with a basepoint `p₀ ∈ A`,
computed via `A.direction.orthogonalProjectionOnto`. -/
def affineOrthProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) (p₀ : E) (x : E) : E :=
  p₀ + (A.direction.orthogonalProjectionOnto (x - p₀) : E)

theorem affineOrthProj_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : AffineSubspace ℝ E} {p₀ : E} (hp₀ : p₀ ∈ A) (x : E) :
    affineOrthProj A p₀ x ∈ A := by
  unfold affineOrthProj
  have h := AffineSubspace.vadd_mem_of_mem_direction
    (A.direction.orthogonalProjectionOnto (x - p₀)).2 hp₀
  simpa [vadd_eq_add, add_comm] using h

theorem affineOrthProj_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) (p₀ x : E)
    {v : E} (hv : v ∈ A.direction) :
    inner ℝ (x - affineOrthProj A p₀ x) v = 0 := by
  unfold affineOrthProj
  have hsub : x - (p₀ + (A.direction.orthogonalProjectionOnto (x - p₀) : E)) =
      (x - p₀) - (A.direction.orthogonalProjectionOnto (x - p₀) : E) := by abel
  rw [hsub]
  have hmem : (x - p₀) - (A.direction.orthogonalProjectionOnto (x - p₀) : E) ∈ A.directionᗮ := by
    rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff, map_sub,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, sub_self]
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal A.direction _).mp hmem v hv

theorem affineOrthProj_pythagoras {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : AffineSubspace ℝ E} {p₀ : E} (hp₀ : p₀ ∈ A)
    (x y : E) (hy : y ∈ A) :
    ‖x - y‖ ^ 2 = ‖x - affineOrthProj A p₀ x‖ ^ 2 + ‖affineOrthProj A p₀ x - y‖ ^ 2 := by
  have hdir : affineOrthProj A p₀ x - y ∈ A.direction :=
    AffineSubspace.vsub_mem_direction (affineOrthProj_mem hp₀ x) hy
  have horth : inner ℝ (x - affineOrthProj A p₀ x) (affineOrthProj A p₀ x - y) = 0 :=
    affineOrthProj_orth A p₀ x hdir
  have hsplit : x - y = (x - affineOrthProj A p₀ x) + (affineOrthProj A p₀ x - y) := by abel
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]

/-- Distance minimization characterization of `affineOrthProj`: for every `y ∈ A`,
`‖x - affineOrthProj A p₀ x‖ ≤ ‖x - y‖`. -/
theorem affineOrthProj_min_dist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : AffineSubspace ℝ E} {p₀ : E} (hp₀ : p₀ ∈ A)
    (x y : E) (hy : y ∈ A) :
    ‖x - affineOrthProj A p₀ x‖ ≤ ‖x - y‖ := by
  have hsq := affineOrthProj_pythagoras hp₀ x y hy
  nlinarith [sq_nonneg ‖affineOrthProj A p₀ x - y‖, norm_nonneg (x - affineOrthProj A p₀ x),
    norm_nonneg (x - y)]

/-- Independence of `affineOrthProj` from the choice of basepoint `p₀ ∈ A`. -/
theorem affineOrthProj_eq_of_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : AffineSubspace ℝ E} {p₀ p₁ : E}
    (hp₀ : p₀ ∈ A) (hp₁ : p₁ ∈ A) (x : E) :
    affineOrthProj A p₀ x = affineOrthProj A p₁ x := by
  have h1 := affineOrthProj_pythagoras hp₀ x (affineOrthProj A p₁ x) (affineOrthProj_mem hp₁ x)
  have h2 := affineOrthProj_pythagoras hp₁ x (affineOrthProj A p₀ x) (affineOrthProj_mem hp₀ x)
  have hsq0 : ‖affineOrthProj A p₀ x - affineOrthProj A p₁ x‖ ^ 2 = 0 := by
    rw [norm_sub_rev (affineOrthProj A p₁ x) (affineOrthProj A p₀ x)] at h2
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

/-- Expansion of `‖p - ∑ w_i q_i‖²` (`∑ w_i = 1`) solely in terms of pairwise squared
distances `‖p - q_i‖²` and `‖q_i - q_j‖²`. -/
theorem norm_sub_affineCombination_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (p : E) (q : ι → E) (w : ι → ℝ) (hw : ∑ v, w v = 1) :
    ‖p - ∑ v, w v • q v‖ ^ 2 =
      ∑ v, w v * ‖p - q v‖ ^ 2 -
      (1 / 2 : ℝ) * ∑ u, ∑ v, w u * w v * ‖q u - q v‖ ^ 2 := by
  have hsub : p - ∑ v, w v • q v = ∑ v, w v • (p - q v) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]
  rw [hsub, ← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
  have hpol : ∀ u v : ι,
      inner ℝ (p - q u) (p - q v) =
        (1 / 2 : ℝ) * (‖p - q u‖ ^ 2 + ‖p - q v‖ ^ 2 - ‖q u - q v‖ ^ 2) := by
    intro u v
    have h := norm_sub_sq_real (p - q u) (p - q v)
    have hd : (p - q u) - (p - q v) = -(q u - q v) := by abel
    rw [hd, norm_neg] at h
    linarith
  have hsum_pol : ∑ u, ∑ v, w u * (w v * inner ℝ (p - q u) (p - q v)) =
      ∑ u, ∑ v,
        ((1 / 2 : ℝ) * (w u * ‖p - q u‖ ^ 2) * w v +
         (1 / 2 : ℝ) * w u * (w v * ‖p - q v‖ ^ 2) -
         (1 / 2 : ℝ) * (w u * w v * ‖q u - q v‖ ^ 2)) := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hpol u v]; ring
  rw [hsum_pol]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h2 : ∑ u, ∑ v, (1 / 2 : ℝ) * (w u * ‖p - q u‖ ^ 2) * w v =
      (1 / 2 : ℝ) * ∑ u, w u * ‖p - q u‖ ^ 2 := by
    simp_rw [← Finset.mul_sum, hw, mul_one, ← Finset.mul_sum]
  have h3 : ∑ u, ∑ v, (1 / 2 : ℝ) * w u * (w v * ‖p - q v‖ ^ 2) =
      (1 / 2 : ℝ) * ∑ v, w v * ‖p - q v‖ ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, hw, mul_one]
  have h4 : ∑ u, ∑ v, (1 / 2 : ℝ) * (w u * w v * ‖q u - q v‖ ^ 2) =
      (1 / 2 : ℝ) * ∑ u, ∑ v, w u * w v * ‖q u - q v‖ ^ 2 := by
    simp_rw [← Finset.mul_sum]
  rw [h2, h3, h4]
  linarith

/-- Compatibility of transverse radius across two cofaces `σ₁, σ₂ ⊇ τ` of a `Polyhedron n`:
for any point `x ∈ simplex σ₁ ∩ simplex σ₂`, the orthogonal distance from `X.chart σ₁ x`
to `aff(X.chart σ₁ '' τ)` equals the orthogonal distance from `X.chart σ₂ x` to
`aff(X.chart σ₂ '' τ)`. -/
theorem tube_radius_compatible {n : ℕ} (X : Polyhedron n)
    (τ : Finset (PL.𝔼 X.m)) (hτ_ne : τ.Nonempty)
    (σ₁ σ₂ : X.K.faces) (h₁ : τ ⊆ σ₁.val) (h₂ : τ ⊆ σ₂.val)
    (x : PL.𝔼 X.m) (hx₁ : x ∈ simplex σ₁.val) (hx₂ : x ∈ simplex σ₂.val) :
    let A₁ := affineSpan ℝ ((X.chart σ₁) '' (τ : Set (PL.𝔼 X.m)))
    let A₂ := affineSpan ℝ ((X.chart σ₂) '' (τ : Set (PL.𝔼 X.m)))
    let v₀ := hτ_ne.choose
    ‖X.chart σ₁ x - affineOrthProj A₁ (X.chart σ₁ v₀) (X.chart σ₁ x)‖ =
    ‖X.chart σ₂ x - affineOrthProj A₂ (X.chart σ₂ v₀) (X.chart σ₂ x)‖ := by
  intro A₁ A₂ v₀
  have hv₀ : v₀ ∈ τ := hτ_ne.choose_spec
  have hdist_vert : ∀ v ∈ τ,
      dist (X.chart σ₁ x) (X.chart σ₁ v) = dist (X.chart σ₂ x) (X.chart σ₂ v) := by
    intro v hv
    have hv₁ : v ∈ simplex σ₁.val := subset_convexHull ℝ _ (h₁ hv)
    have hv₂ : v ∈ simplex σ₂.val := subset_convexHull ℝ _ (h₂ hv)
    exact X.compatible σ₁ σ₂ x ⟨hx₁, hx₂⟩ v ⟨hv₁, hv₂⟩
  have hdist_vv : ∀ u ∈ τ, ∀ v ∈ τ,
      dist (X.chart σ₁ u) (X.chart σ₁ v) = dist (X.chart σ₂ u) (X.chart σ₂ v) := by
    intro u hu v hv
    exact X.compatible σ₁ σ₂ u ⟨subset_convexHull ℝ _ (h₁ hu), subset_convexHull ℝ _ (h₂ hu)⟩
      v ⟨subset_convexHull ℝ _ (h₁ hv), subset_convexHull ℝ _ (h₂ hv)⟩
  have hdist_aff : ∀ (w : τ → ℝ), (∑ v : τ, w v = 1) →
      ‖X.chart σ₁ x - ∑ v : τ, w v • X.chart σ₁ v.1‖ =
      ‖X.chart σ₂ x - ∑ v : τ, w v • X.chart σ₂ v.1‖ := by
    intro w hw
    have hsq_eq : ‖X.chart σ₁ x - ∑ v : τ, w v • X.chart σ₁ v.1‖ ^ 2 =
        ‖X.chart σ₂ x - ∑ v : τ, w v • X.chart σ₂ v.1‖ ^ 2 := by
      have e1 := norm_sub_affineCombination_sq (X.chart σ₁ x) (fun v : τ ↦ X.chart σ₁ v.1) w hw
      have e2 := norm_sub_affineCombination_sq (X.chart σ₂ x) (fun v : τ ↦ X.chart σ₂ v.1) w hw
      rw [e1, e2]
      have hS1 : ∑ v : τ, w v * ‖X.chart σ₁ x - X.chart σ₁ v.1‖ ^ 2 =
          ∑ v : τ, w v * ‖X.chart σ₂ x - X.chart σ₂ v.1‖ ^ 2 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have h := hdist_vert v.1 v.2
        rw [dist_eq_norm, dist_eq_norm] at h; rw [h]
      have hS2 : ∑ u : τ, ∑ v : τ, w u * w v * ‖X.chart σ₁ u.1 - X.chart σ₁ v.1‖ ^ 2 =
          ∑ u : τ, ∑ v : τ, w u * w v * ‖X.chart σ₂ u.1 - X.chart σ₂ v.1‖ ^ 2 := by
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        have h := hdist_vv u.1 u.2 v.1 v.2
        rw [dist_eq_norm, dist_eq_norm] at h; rw [h]
      rw [hS1, hS2]
    nlinarith [norm_nonneg (X.chart σ₁ x - ∑ v : τ, w v • X.chart σ₁ v.1),
      norm_nonneg (X.chart σ₂ x - ∑ v : τ, w v • X.chart σ₂ v.1)]
  -- Every point `y ∈ A₁` is an affine combination `∑ w_v • chart σ₁ v`, giving the same
  -- distance in `σ₂` to a point in `A₂`, hence `r₁ ≥ r₂` and symmetrically `r₂ ≥ r₁`!
  have hmem_comb : ∀ (σ : X.K.faces) (y : PL.𝔼 n),
      y ∈ affineSpan ℝ ((X.chart σ) '' (τ : Set (PL.𝔼 X.m))) →
      ∃ w : τ → ℝ, (∑ v : τ, w v = 1) ∧ y = ∑ v : τ, w v • X.chart σ v.1 := by
    intro σ y hy
    have hfin : (X.chart σ) '' (τ : Set (PL.𝔼 X.m)) =
        Set.range (fun v : τ ↦ X.chart σ v.1) := by
      ext z; simp [Set.mem_image, Set.mem_range]
    rw [hfin, mem_affineSpan_iff_eq_affineCombination] at hy
    obtain ⟨s, w, hw_sum, rfl⟩ := hy
    refine ⟨fun v ↦ if v ∈ s then w v else 0, ?_, ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ s) (fun v _ hv ↦ by simp [hv])]
      exact (Finset.sum_congr rfl fun v hv ↦ by simp [hv]).trans hw_sum
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ s) (fun v _ hv ↦ by simp [hv])]
      exact Finset.sum_congr rfl fun v hv ↦ by simp [hv]
  have hp₁ : X.chart σ₁ v₀ ∈ A₁ := subset_affineSpan ℝ _ ⟨v₀, hv₀, rfl⟩
  have hp₂ : X.chart σ₂ v₀ ∈ A₂ := subset_affineSpan ℝ _ ⟨v₀, hv₀, rfl⟩
  have hle₁ : ‖X.chart σ₂ x - affineOrthProj A₂ (X.chart σ₂ v₀) (X.chart σ₂ x)‖ ≤
      ‖X.chart σ₁ x - affineOrthProj A₁ (X.chart σ₁ v₀) (X.chart σ₁ x)‖ := by
    obtain ⟨w, hw, hcomb⟩ := hmem_comb σ₁ _ (affineOrthProj_mem hp₁ (X.chart σ₁ x))
    rw [hcomb, hdist_aff w hw]
    have hy₂ : ∑ v : τ, w v • X.chart σ₂ v.1 ∈ A₂ := by
      have hfin : (X.chart σ₂) '' (τ : Set (PL.𝔼 X.m)) =
          Set.range (fun v : τ ↦ X.chart σ₂ v.1) := by
        ext z; simp [Set.mem_image, Set.mem_range]
      rw [show A₂ = affineSpan ℝ (Set.range (fun v : τ ↦ X.chart σ₂ v.1)) by rw [← hfin]]
      rw [mem_affineSpan_iff_eq_affineCombination]
      exact ⟨Finset.univ, w, hw, (Finset.affineCombination_eq_linear_combination _ _ _ hw).symm⟩
    exact affineOrthProj_min_dist hp₂ (X.chart σ₂ x) _ hy₂
  have hle₂ : ‖X.chart σ₁ x - affineOrthProj A₁ (X.chart σ₁ v₀) (X.chart σ₁ x)‖ ≤
      ‖X.chart σ₂ x - affineOrthProj A₂ (X.chart σ₂ v₀) (X.chart σ₂ x)‖ := by
    obtain ⟨w, hw, hcomb⟩ := hmem_comb σ₂ _ (affineOrthProj_mem hp₂ (X.chart σ₂ x))
    rw [hcomb, ← hdist_aff w hw]
    have hy₁ : ∑ v : τ, w v • X.chart σ₁ v.1 ∈ A₁ := by
      have hfin : (X.chart σ₁) '' (τ : Set (PL.𝔼 X.m)) =
          Set.range (fun v : τ ↦ X.chart σ₁ v.1) := by
        ext z; simp [Set.mem_image, Set.mem_range]
      rw [show A₁ = affineSpan ℝ (Set.range (fun v : τ ↦ X.chart σ₁ v.1)) by rw [← hfin]]
      rw [mem_affineSpan_iff_eq_affineCombination]
      exact ⟨Finset.univ, w, hw, (Finset.affineCombination_eq_linear_combination _ _ _ hw).symm⟩
    exact affineOrthProj_min_dist hp₁ (X.chart σ₁ x) _ hy₁
  exact le_antisymm hle₂ hle₁

/-- Convexity of the §8 wedge domain Eq. (38):
`{(t, z) ∈ E × ℝ | ∀ i, |z| < c₀ * h_i(t)}` is convex for any family of affine height
functionals `h_i : E →ᵃ[ℝ] ℝ` and `c₀ > 0`. -/
theorem wedge_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} (h : ι → (E →ᵃ[ℝ] ℝ)) (c₀ : ℝ) :
    Convex ℝ {p : E × ℝ | ∀ i, |p.2| < c₀ * h i p.1} := by
  rintro ⟨p₁, p₂⟩ hp ⟨q₁, q₂⟩ hq a b ha hb hab i
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hp hq ⊢
  have haff : h i (a • p₁ + b • q₁) = a * h i p₁ + b * h i q₁ := by
    have := AffineMap.apply_lineMap (h i) p₁ q₁ b
    have hline : AffineMap.lineMap p₁ q₁ b = a • p₁ + b • q₁ := by
      rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith]
    rw [hline] at this
    rw [this, AffineMap.lineMap_apply_module, show 1 - b = a by linarith, smul_eq_mul, smul_eq_mul]
  rw [haff]
  have habs : |a * p₂ + b * q₂| ≤ a * |p₂| + b * |q₂| := by
    calc |a * p₂ + b * q₂|
        ≤ |a * p₂| + |b * q₂| := abs_add_le _ _
      _ = a * |p₂| + b * |q₂| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hstrict : a * |p₂| + b * |q₂| < c₀ * (a * h i p₁ + b * h i q₁) := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hq i
    · have h1 : a * |p₂| < a * (c₀ * h i p₁) := mul_lt_mul_of_pos_left (hp i) ha_pos
      have h2 : b * |q₂| ≤ b * (c₀ * h i q₁) := mul_le_mul_of_nonneg_left (hq i).le hb
      linarith
  exact habs.trans_lt hstrict

end BarycenterAndTube

end PL
