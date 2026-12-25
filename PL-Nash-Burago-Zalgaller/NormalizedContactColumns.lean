module

public import ContactFrameFixed

@[expose] public section

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace PL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- Normalize the orthogonal component of a moving vector relative to
a fixed contact span. This is an orthonormal frame on the entire open
set where the moving vector is outside the span, not just at contacts. -/
def contactColumns {α : Type*} [Fintype α]
    (S : Submodule ℝ E) (b : OrthonormalBasis α ℝ S) (d : E) : Option α → E
  | none => ‖d-S.starProjection d‖⁻¹ • (d-S.starProjection d)
  | some i => (b i : E)

theorem contactColumns_orthonormal {α : Type*} [Fintype α]
    (S : Submodule ℝ E) (b : OrthonormalBasis α ℝ S) (d : E)
    (hd : d ∉ S) : Orthonormal ℝ (contactColumns S b d) := by
  classical
  let u := d-S.starProjection d
  have hu : ‖u‖ ≠ 0 := by
    intro h
    have h' : d-S.starProjection d=0 := norm_eq_zero.mp h
    exact hd ((sub_eq_zero.mp h').symm ▸ S.starProjection_apply_mem d)
  have hnorm : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ hu]
  have horth (i : α) : inner ℝ u (b i : E) = 0 :=
    S.starProjection_inner_eq_zero d (b i) (b i).property
  rw [orthonormal_iff_ite]
  intro i j
  cases i with
  | none =>
    cases j with
    | none =>
      change inner ℝ (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) = _
      rw [real_inner_self_eq_norm_sq,hnorm]
      simp
    | some j =>
      change inner ℝ (‖u‖⁻¹ • u) (b j : E) = _
      simp [inner_smul_left,horth]
  | some i =>
    cases j with
    | none =>
      change inner ℝ (b i : E) (‖u‖⁻¹ • u) = _
      rw [real_inner_comm,inner_smul_left,horth]
      simp
    | some j =>
      simpa [contactColumns] using (orthonormal_iff_ite.mp b.orthonormal) i j

theorem contactColumns_continuousOn {α : Type*} [Fintype α]
    (S : Submodule ℝ E) (b : OrthonormalBasis α ℝ S) :
    ContinuousOn (contactColumns S b) (S : Set E)ᶜ := by
  rw [continuousOn_pi]
  intro i
  cases i with
  | some j => exact continuousOn_const
  | none =>
    have hu : Continuous (fun d : E => d-S.starProjection d) :=
      continuous_id.sub S.starProjection.continuous
    have hne : ∀ d ∈ (S : Set E)ᶜ, ‖d-S.starProjection d‖ ≠ 0 := by
      intro d hd he
      exact hd ((sub_eq_zero.mp (norm_eq_zero.mp he)).symm ▸ S.starProjection_apply_mem d)
    exact (hu.norm.continuousOn.inv₀ hne).smul hu.continuousOn

/-- At an exact contact the extra orthogonal direction has the correct
length and projection. Independent normalization on the two sides
therefore agrees with the isometry of the actual contact span. -/
theorem contact_projection_matches
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]
    (S : Submodule ℝ E) (T : S →ₗᵢ[ℝ] F)
    (d : E) (e : F) (hinner : ∀ s : S, inner ℝ d (s : E) = inner ℝ e (T s)) :
    (LinearMap.range T.toLinearMap).starProjection e = T (S.orthogonalProjectionOnto d) := by
  let R := LinearMap.range T.toLinearMap
  have hmem : T (S.orthogonalProjectionOnto d) ∈ R := ⟨_,rfl⟩
  have horth (v : R) : inner ℝ (e-T (S.orthogonalProjectionOnto d)) (v : F) = 0 := by
    obtain ⟨s,hs⟩ := v.property
    change T s = (v : F) at hs
    rw [← hs,inner_sub_left,← hinner,T.inner_map_map]
    have h := S.inner_orthogonalProjectionOnto_eq_of_mem_right s d
    rw [h,sub_self]
  have hzero : R.starProjection e-T (S.orthogonalProjectionOnto d) = 0 := by
    let v : R := ⟨_,R.sub_mem (R.starProjection_apply_mem e) hmem⟩
    have h1 := horth v
    have h2 := R.starProjection_inner_eq_zero e v v.property
    have h3 : inner ℝ (v : F) (v : F) = 0 := by
      change inner ℝ (R.starProjection e-T (S.orthogonalProjectionOnto d)) (v : F) = 0
      rw [inner_sub_left] at h1 h2 ⊢
      linarith
    exact norm_eq_zero.mp (by rw [real_inner_self_eq_norm_sq] at h3; nlinarith)
  exact sub_eq_zero.mp hzero

end PL
