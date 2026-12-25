module

public import ActiveFrame
public import MathlibImports

@[expose] public section

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace PL

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- At a contact configuration the Gram data on the fixed affine span
of the marks extend by just one orthogonal direction. The moving
direction is obtained by projection and normalization, not by a
point-dependent choice of an orthonormal basis. -/
theorem contact_frame_extend_fixed
    (S : Submodule ℝ E) (T : S →ₗᵢ[ℝ] F)
    (d : E) (e : F) (hd : d ∉ S)
    (hnorm : ‖d‖ = ‖e‖)
    (hinner : ∀ s : S, inner ℝ d (s : E) = inner ℝ e (T s)) :
    let u := d-S.starProjection d
    let v := e-T (S.orthogonalProjectionOnto d)
    0 < ‖u‖ ∧ ‖u‖ = ‖v‖ ∧
    (∀ s : S, inner ℝ u (s : E) = 0) ∧
    (∀ s : S, inner ℝ v (T s) = 0) := by
  intro u v
  have hu : 0 < ‖u‖ := by
    apply norm_pos_iff.mpr
    intro he
    apply hd
    have he' : d-S.starProjection d = 0 := he
    rw [sub_eq_zero.mp he']
    exact S.starProjection_apply_mem d
  have huorth (s : S) : inner ℝ u (s : E) = 0 :=
    S.starProjection_inner_eq_zero d s s.property
  have hvorth (s : S) : inner ℝ v (T s) = 0 := by
    change inner ℝ (e-T (S.orthogonalProjectionOnto d)) (T s) = 0
    rw [inner_sub_left,← hinner,T.inner_map_map]
    have h := S.inner_orthogonalProjectionOnto_eq_of_mem_right s d
    rw [h,sub_self]
  have hsq : ‖u‖^2 = ‖v‖^2 := by
    change ‖d-S.starProjection d‖^2 = ‖e-T (S.orthogonalProjectionOnto d)‖^2
    rw [norm_sub_sq_real,norm_sub_sq_real,hnorm,T.norm_map]
    have h := hinner (S.orthogonalProjectionOnto d)
    change inner ℝ d (S.starProjection d) =
      inner ℝ e (T (S.orthogonalProjectionOnto d)) at h
    rw [h]
    rfl
  exact ⟨hu,by nlinarith [norm_nonneg u,norm_nonneg v],huorth,hvorth⟩

/-- The inner product condition is precisely the polarization of the
contact equations with a fixed base mark and spanning differences.
This is useful when defining continuous frames on compact sets of
actual or limiting contacts. -/
theorem contact_frame_inner_of_dist {ι : Type*}
    (S : Submodule ℝ E) (T : S →ₗᵢ[ℝ] F)
    (a : ι → S) (hspan : Submodule.span ℝ (Set.range a) = ⊤)
    (d : E) (e : F) (hbase : ‖d‖ = ‖e‖)
    (hc : ∀ i, ‖d-(a i : E)‖ = ‖e-T (a i)‖) :
    ∀ s : S, inner ℝ d (s : E) = inner ℝ e (T s) := by
  intro s
  have hs : s ∈ Submodule.span ℝ (Set.range a) := by rw [hspan]; trivial
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    have h := congrArg (fun t : ℝ => t^2) (hc i)
    rw [norm_sub_sq_real,norm_sub_sq_real,hbase,T.norm_map] at h
    rw [← Submodule.norm_coe] at h
    linarith
  | zero => simp
  | add x y _ _ hx hy => simpa [inner_add_right,map_add,hx,hy]
  | smul r x _ hx => simpa [inner_smul_right,map_smul,hx]

/-- The additional source and target directions depend continuously on
the contact configuration wherever the exterior point is outside the
fixed affine span. The target direction is normalized by the source
length, which equals its own length at actual contacts. -/
theorem continuous_contact_frame_fixed
    (S : Submodule ℝ E) (T : S →ₗᵢ[ℝ] F) :
    ContinuousOn (fun z : E × F =>
      (‖z.1-S.starProjection z.1‖⁻¹ • (z.1-S.starProjection z.1),
        ‖z.1-S.starProjection z.1‖⁻¹ • (z.2-T (S.orthogonalProjectionOnto z.1))))
      {z | z.1 ∉ S} := by
  have hu : Continuous (fun z : E × F => z.1-S.starProjection z.1) :=
    continuous_fst.sub (S.starProjection.continuous.comp continuous_fst)
  have hv : Continuous (fun z : E × F => z.2-T (S.orthogonalProjectionOnto z.1)) :=
    continuous_snd.sub (T.continuous.comp (S.orthogonalProjectionOnto.continuous.comp continuous_fst))
  have hnonzero : ∀ z : E × F, z.1 ∉ S → ‖z.1-S.starProjection z.1‖ ≠ 0 := by
    intro z hz he
    have h := norm_eq_zero.mp he
    exact hz ((sub_eq_zero.mp h).symm ▸ S.starProjection_apply_mem z.1)
  have hi : ContinuousOn (fun z : E × F => ‖z.1-S.starProjection z.1‖⁻¹) {z | z.1 ∉ S} :=
    hu.norm.continuousOn.inv₀ hnonzero
  exact (hi.smul hu.continuousOn).prodMk (hi.smul hv.continuousOn)

end PL
