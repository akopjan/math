module

public import NormalTransport
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-! Continuous wave directions: the vector representing the phase covector on
the image of an immersion, and a unit normal on a compact convex set. -/

noncomputable section
open Set Filter Topology Metric
open scoped RealInnerProductSpace
namespace PL

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The Gram operator of a linear map. -/
def gramOp (A : E →L[ℝ] F) : E →L[ℝ] E := (ContinuousLinearMap.adjoint A).comp A

theorem gramOp_isUnit (A : E →L[ℝ] F) (hA : Function.Injective A) : IsUnit (gramOp A) := by
  have hinj : Function.Injective (gramOp A) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : ⟪v,gramOp A v⟫ = (0:ℝ) := by rw [hv,inner_zero_right]
    have h2 : ⟪v,gramOp A v⟫ = ⟪A v,A v⟫ := ContinuousLinearMap.adjoint_inner_right A v (A v)
    rw [h2] at h1
    exact hA ((inner_self_eq_zero.mp h1).trans (map_zero A).symm)
  let e := LinearEquiv.ofInjectiveEndo (gramOp A).toLinearMap hinj
  let e' := e.toContinuousLinearEquiv
  have he : (gramOp A) = (e' : E →L[ℝ] E) := by ext v; rfl
  rw [he]
  exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ E |>.symm e',rfl⟩

/-- Pseudoinverse of an injective map. -/
def pseudoInv (A : E →L[ℝ] F) : F →L[ℝ] E :=
  (Ring.inverse (gramOp A)).comp (ContinuousLinearMap.adjoint A)

theorem pseudoInv_apply (A : E →L[ℝ] F) (hA : Function.Injective A) (v : E) :
    pseudoInv A (A v) = v := by
  have h := Ring.inverse_mul_cancel _ (gramOp_isUnit A hA)
  exact congrArg (fun T : E →L[ℝ] E => T v) h

theorem gram_pseudoInv (A : E →L[ℝ] F) (hA : Function.Injective A) (w : F) :
    ContinuousLinearMap.adjoint A (A (pseudoInv A w)) = ContinuousLinearMap.adjoint A w := by
  have h := Ring.mul_inverse_cancel _ (gramOp_isUnit A hA)
  exact congrArg (fun T : E →L[ℝ] E => T (ContinuousLinearMap.adjoint A w)) h

theorem continuousOn_pseudoInv {K : Set E} (A : E → E →L[ℝ] F) (hA : ContinuousOn A K)
    (hinj : ∀ y ∈ K, Function.Injective (A y)) : ContinuousOn (fun y => pseudoInv (A y)) K := by
  have h1 : ContinuousOn (fun y => ContinuousLinearMap.adjoint (A y)) K :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := F)).continuous.comp_continuousOn hA
  have h2 : ContinuousOn (fun y => gramOp (A y)) K := h1.clm_comp hA
  have h3 : ContinuousOn (fun y => Ring.inverse (gramOp (A y))) K := by
    intro y hy
    obtain ⟨u,hu⟩ := gramOp_isUnit (A y) (hinj y hy)
    have := NormedRing.inverse_continuousAt u
    rw [hu] at this
    exact ContinuousAt.comp_continuousWithinAt (f := fun y => gramOp (A y)) this (h2 y hy)
  exact h3.clm_comp h1

/-- The vector of the image representing a covector. -/
def phaseVec (A : E →L[ℝ] F) (α : E →L[ℝ] ℝ) : F :=
  A (Ring.inverse (gramOp A) ((InnerProductSpace.toDual ℝ E).symm α))

theorem phaseVec_rep (A : E →L[ℝ] F) (hA : Function.Injective A) (α : E →L[ℝ] ℝ) (v : E) :
    ⟪phaseVec A α,A v⟫ = α v := by
  let a := (InnerProductSpace.toDual ℝ E).symm α
  have h := Ring.mul_inverse_cancel _ (gramOp_isUnit A hA)
  have h1 : gramOp A (Ring.inverse (gramOp A) a) = a := congrArg (fun T : E →L[ℝ] E => T a) h
  have h2 : ⟪phaseVec A α,A v⟫ = ⟪gramOp A (Ring.inverse (gramOp A) a),v⟫ :=
    (ContinuousLinearMap.adjoint_inner_left A v _).symm
  rw [h2,h1]
  exact InnerProductSpace.toDual_symm_apply

theorem continuousOn_phaseVec {K : Set E} (A : E → E →L[ℝ] F) (hA : ContinuousOn A K)
    (hinj : ∀ y ∈ K, Function.Injective (A y)) (α : E → E →L[ℝ] ℝ) (hα : ContinuousOn α K) :
    ContinuousOn (fun y => phaseVec (A y) (α y)) K := by
  have h1 : ContinuousOn (fun y => ContinuousLinearMap.adjoint (A y)) K :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := F)).continuous.comp_continuousOn hA
  have h2 : ContinuousOn (fun y => gramOp (A y)) K := h1.clm_comp hA
  have h3 : ContinuousOn (fun y => Ring.inverse (gramOp (A y))) K := by
    intro y hy
    obtain ⟨u,hu⟩ := gramOp_isUnit (A y) (hinj y hy)
    have := NormedRing.inverse_continuousAt u
    rw [hu] at this
    exact ContinuousAt.comp_continuousWithinAt (f := fun y => gramOp (A y)) this (h2 y hy)
  exact hA.clm_apply (h3.clm_apply
    ((InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn hα))

/-- The size of the representing vector is controlled by the covector. -/
theorem phaseVec_norm (A : E →L[ℝ] F) (hA : Function.Injective A) (α : E →L[ℝ] ℝ) (b δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ v, |b*α v| ≤ δ*‖A v‖) : |b| * ‖phaseVec A α‖ ≤ δ := by
  let v := Ring.inverse (gramOp A) ((InnerProductSpace.toDual ℝ E).symm α)
  have h1 : phaseVec A α = A v := rfl
  have h2 : ‖phaseVec A α‖^2 = α v := by
    rw [← real_inner_self_eq_norm_sq]
    exact phaseVec_rep A hA α v
  have h3 := h v
  rw [abs_mul,← h1] at h3
  have h4 : |α v| = ‖phaseVec A α‖^2 := by rw [← h2,abs_of_nonneg (sq_nonneg _)]
  rw [h4] at h3
  rcases (norm_nonneg (phaseVec A α)).eq_or_lt with h0 | hp
  · rw [← h0,mul_zero]; exact hδ
  · have h5 : |b| * ‖phaseVec A α‖*‖phaseVec A α‖ ≤ δ*‖phaseVec A α‖ := by
      calc _ = |b| * ‖phaseVec A α‖^2 := by ring
        _ ≤ _ := h3
    exact le_of_mul_le_mul_right h5 hp

/-- A continuous family of immersions of positive codimension on a compact
star-shaped set has a continuous unit normal. -/
theorem exists_unit_normal (hdim : Module.finrank ℝ E < Module.finrank ℝ F)
    (K : Set E) (hK : IsCompact K) (y₀ : E) (hy₀ : y₀ ∈ K) (hstar : StarConvex ℝ y₀ K)
    (A : E → E →L[ℝ] F) (hA : ContinuousOn A K) (hinj : ∀ y ∈ K, Function.Injective (A y)) :
    ∃ e : E → F, ContinuousOn e K ∧ ∀ y ∈ K, ‖e y‖ = 1 ∧ ∀ v, ⟪e y,A y v⟫ = 0 := by
  classical
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let T (y : E) : F →L[ℝ] F := ContinuousLinearMap.id ℝ F-(A y).comp (pseudoInv (A y))
  have hTc : ContinuousOn T K :=
    continuousOn_const.sub (hA.clm_comp (continuousOn_pseudoInv A hA hinj))
  have hTA (y) (hy : y ∈ K) (v) : T y (A y v) = 0 := by
    change A y v-A y (pseudoInv (A y) (A y v)) = 0
    rw [pseudoInv_apply _ (hinj y hy),sub_self]
  have hTi (y) (hy : y ∈ K) (w) : T y (T y w) = T y w := by
    change T y (w-A y (pseudoInv (A y) w)) = _
    rw [map_sub,hTA y hy,sub_zero]
  let clamp (t : ℝ) : ℝ := max 0 (min 1 t)
  have hcl (t) : 0 ≤ clamp t ∧ clamp t ≤ 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have hclc : Continuous clamp := by fun_prop
  let path (z : ℝ × K) : E := y₀+clamp z.1 • (z.2.val-y₀)
  have hpath (z) : path z ∈ K := by
    have h := hstar z.2.property (sub_nonneg.mpr (hcl z.1).2) (hcl z.1).1 (by ring)
    have he : path z = (1-clamp z.1) • y₀+clamp z.1 • z.2.val := by simp only [path]; module
    rw [he]; exact h
  have hpc : Continuous path := continuous_const.add
    ((hclc.comp continuous_fst).smul ((continuous_subtype_val.comp continuous_snd).sub continuous_const))
  let Q (z : ℝ × K) : F →L[ℝ] F := T (path z)
  have hQ : Continuous Q := hTc.comp_continuous hpc hpath
  let S := (LinearMap.range (A y₀).toLinearMap)ᗮ
  have hS : 0 < Module.finrank ℝ S := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (LinearMap.range (A y₀).toLinearMap)
    have h2 := LinearMap.finrank_range_of_inj (f := (A y₀).toLinearMap) (hinj y₀ hy₀)
    change 0 < Module.finrank ℝ (LinearMap.range (A y₀).toLinearMap)ᗮ
    omega
  haveI := Module.finrank_pos_iff.mp hS
  obtain ⟨w,hw⟩ := exists_ne (0 : S)
  have hadj (y : E) (f : F) (h : ∀ v, ⟪A y v,f⟫ = (0:ℝ)) : T y f = f := by
    have h0 : ContinuousLinearMap.adjoint (A y) f = 0 := by
      apply ext_inner_left ℝ
      intro v
      rw [ContinuousLinearMap.adjoint_inner_right,h v,inner_zero_right]
    change f-A y (Ring.inverse (gramOp (A y)) (ContinuousLinearMap.adjoint (A y) f)) = f
    rw [h0,map_zero,map_zero,sub_zero]
  obtain ⟨f,hf1,hf2,hf3⟩ := continuous_orthonormal_projection_transport Q hQ
    (fun t _ y v => hTi _ (hpath _) v) S.subtypeL Subtype.val_injective
    (fun y v => by
      have hp : path (0,y) = y₀ := by simp [path,clamp]
      change T (path (0,y)) v.val = v.val
      rw [hp]
      exact hadj y₀ v.val fun u => (Submodule.mem_orthogonal _ _).mp v.property _ ⟨u,rfl⟩)
    (fun _ : Fin 1 => w) (LinearIndependent.of_subsingleton 0 hw)
  let e (y : E) : F := if h : y ∈ K then f ⟨y,h⟩ 0 else 0
  have he (y : K) : e y.val = f y 0 := dif_pos y.property
  refine ⟨e,?_,fun y hy => ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    exact (hf1 0).congr fun y => (he y).symm
  · rw [he ⟨y,hy⟩]
    refine ⟨(hf2 _).1 0,fun v => ?_⟩
    have h1 := hf3 ⟨y,hy⟩ 0
    have hp : path (1,⟨y,hy⟩) = y := by simp [path,clamp]
    have h2 : T y (f ⟨y,hy⟩ 0) = f ⟨y,hy⟩ 0 := by
      have h1' : T (path (1,⟨y,hy⟩)) (f ⟨y,hy⟩ 0) = f ⟨y,hy⟩ 0 := h1
      rwa [hp] at h1'
    have h3 : A y (pseudoInv (A y) (f ⟨y,hy⟩ 0)) = 0 := by
      have : f ⟨y,hy⟩ 0-A y (pseudoInv (A y) (f ⟨y,hy⟩ 0)) = f ⟨y,hy⟩ 0 := h2
      exact sub_eq_self.mp this
    have h4 := gram_pseudoInv (A y) (hinj y hy) (f ⟨y,hy⟩ 0)
    rw [h3,map_zero] at h4
    rw [← ContinuousLinearMap.adjoint_inner_left,← h4,inner_zero_left]

end PL