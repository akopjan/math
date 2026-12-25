module

public import WaveFields
public import NormalProjection

@[expose] public section

/-! Orthonormal normal frames along a compact set: a continuous frame of the
complement to a family of injective maps, and its smooth version on a
neighbourhood. -/

noncomputable section
open Set Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace
namespace PL

local notation "∞ₛ" => ((⊤ : ℕ∞) : WithTop ℕ∞)

section Smooth
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem contDiffAt_gramSchmidt {r : ℕ} {k : WithTop ℕ∞} {g : Fin r → F}
    (hg : LinearIndependent ℝ g) (i : Fin r) :
    ContDiffAt ℝ k (fun g : Fin r → F => gramSchmidt ℝ g i) g := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have he : (fun g : Fin r → F => gramSchmidt ℝ g i) = fun g =>
        g i-∑ j ∈ Finset.Iio i, (inner ℝ (gramSchmidt ℝ g j) (g i)/
          ‖gramSchmidt ℝ g j‖^2) • gramSchmidt ℝ g j := by
      ext1 g
      exact eq_sub_of_add_eq (gramSchmidt_def'' ℝ g i).symm
    have hi (i : Fin r) : ContDiffAt ℝ k (fun g : Fin r → F => g i) g :=
      (contDiff_apply ℝ (fun _ : Fin r => F) i).contDiffAt
    rw [he]
    refine (hi i).sub (ContDiffAt.sum fun j hj => ?_)
    have h1 := ih j (Finset.mem_Iio.mp hj)
    have h2 : ‖gramSchmidt ℝ g j‖^2 ≠ 0 :=
      pow_ne_zero _ (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero j hg))
    exact ((h1.inner ℝ (hi i)).div (h1.norm_sq ℝ) h2).smul h1

theorem contDiffAt_gramSchmidtNormed {r : ℕ} {k : WithTop ℕ∞} {g : Fin r → F}
    (hg : LinearIndependent ℝ g) (i : Fin r) :
    ContDiffAt ℝ k (fun g : Fin r → F => gramSchmidtNormed ℝ g i) g := by
  have h1 := contDiffAt_gramSchmidt (k := k) hg i
  have h2 : gramSchmidt ℝ g i ≠ 0 := gramSchmidt_ne_zero i hg
  exact ((h1.norm ℝ h2).inv (norm_ne_zero_iff.mpr h2)).smul h1

end Smooth

variable {E P G F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
theorem finite_tietze [FiniteDimensional ℝ F] : TietzeExtension F := by
  let e := (stdOrthonormalBasis ℝ F).repr.toHomeomorph.trans
    (PiLp.homeomorph 2 (fun _ : Fin (Module.finrank ℝ F) => ℝ))
  exact TietzeExtension.of_retract e.toContinuousMap e.symm.toContinuousMap
    (by ext1 x; exact e.symm_apply_apply x)

theorem orthQ_fix {B : G →L[ℝ] F} {f : F} (h : ∀ v, ⟪B v,f⟫ = (0:ℝ)) : orthQ B f = f := by
  have h0 : ContinuousLinearMap.adjoint B f = 0 := by
    apply ext_inner_left ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right,h v,inner_zero_right]
  change f-B (Ring.inverse (gramOp B) (ContinuousLinearMap.adjoint B f)) = f
  rw [h0,map_zero,map_zero,sub_zero]

theorem orthQ_continuousAt {B : G →L[ℝ] F} (hB : Function.Injective B) :
    ContinuousAt (fun B : G →L[ℝ] F => orthQ B) B :=
  (contDiffAt_orthQ (k := 0) (B := fun B : G →L[ℝ] F => B) contDiffAt_id hB).continuousAt

/-- A continuous orthonormal frame of the complement on a star-shaped set. -/
theorem exists_normal_frame {r : ℕ} (hdim : Module.finrank ℝ G+r ≤ Module.finrank ℝ F)
    (K : Set E) (hK : IsCompact K) (y₀ : E) (hy₀ : y₀ ∈ K) (hstar : StarConvex ℝ y₀ K)
    (A : E → G →L[ℝ] F) (hA : ContinuousOn A K) (hinj : ∀ y ∈ K, Function.Injective (A y)) :
    ∃ f : E → Fin r → F, ContinuousOn f K ∧
      ∀ y ∈ K, Orthonormal ℝ (f y) ∧ ∀ i v, ⟪f y i,A y v⟫ = 0 := by
  classical
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let T (y : E) : F →L[ℝ] F := orthQ (A y)
  have hTc : ContinuousOn T K := fun y hy =>
    ContinuousAt.comp_continuousWithinAt (f := A) (orthQ_continuousAt (hinj y hy)) (hA y hy)
  have hTi (y) (hy : y ∈ K) (w) : T y (T y w) = T y w := orthQ_idem (hinj y hy) w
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
    ((hclc.comp continuous_fst).smul ((continuous_subtype_val.comp continuous_snd).sub
      continuous_const))
  let Q (z : ℝ × K) : F →L[ℝ] F := T (path z)
  have hQ : Continuous Q := hTc.comp_continuous hpc hpath
  let S := (LinearMap.range (A y₀).toLinearMap)ᗮ
  have hS : r ≤ Module.finrank ℝ S := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (LinearMap.range (A y₀).toLinearMap)
    have h2 := LinearMap.finrank_range_of_inj (f := (A y₀).toLinearMap) (hinj y₀ hy₀)
    change r ≤ Module.finrank ℝ (LinearMap.range (A y₀).toLinearMap)ᗮ
    omega
  obtain ⟨w,hw⟩ := exists_linearIndependent_of_le_finrank hS
  obtain ⟨f,hf1,hf2,hf3⟩ := continuous_orthonormal_projection_transport Q hQ
    (fun t _ y v => hTi _ (hpath _) v) S.subtypeL Subtype.val_injective
    (fun y v => by
      have hp : path (0,y) = y₀ := by simp [path,clamp]
      change T (path (0,y)) v.val = v.val
      rw [hp]
      exact orthQ_fix fun u => (Submodule.mem_orthogonal _ _).mp v.property _ ⟨u,rfl⟩)
    w hw
  let e (y : E) : Fin r → F := if h : y ∈ K then f ⟨y,h⟩ else 0
  have he (y : K) : e y.val = f y := dif_pos y.property
  refine ⟨e,?_,fun y hy => ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    exact (continuous_pi hf1).congr fun y => (he y).symm
  · rw [he ⟨y,hy⟩]
    refine ⟨hf2 _,fun i v => ?_⟩
    have h1 := hf3 ⟨y,hy⟩ i
    have hp : path (1,⟨y,hy⟩) = y := by simp [path,clamp]
    have h2 : T y (f ⟨y,hy⟩ i) = f ⟨y,hy⟩ i := by
      have h1' : T (path (1,⟨y,hy⟩)) (f ⟨y,hy⟩ i) = f ⟨y,hy⟩ i := h1
      rwa [hp] at h1'
    rw [← h2]
    exact inner_orthQ (hinj y hy) _ v

/-- The same for a compact retract of a compact star-shaped set. -/
theorem exists_normal_frame_retract {r : ℕ} (hdim : Module.finrank ℝ G+r ≤ Module.finrank ℝ F)
    {K K' : Set E} (hK' : IsCompact K') {y₀ : E} (hy₀ : y₀ ∈ K') (hc : StarConvex ℝ y₀ K') (hKK : K ⊆ K')
    (ρ : E → E) (hρ : ContinuousOn ρ K') (hρK : ∀ y ∈ K', ρ y ∈ K) (hρid : ∀ y ∈ K, ρ y = y)
    (A : E → G →L[ℝ] F) (hA : ContinuousOn A K) (hinj : ∀ y ∈ K, Function.Injective (A y)) :
    ∃ f : E → Fin r → F, ContinuousOn f K ∧
      ∀ y ∈ K, Orthonormal ℝ (f y) ∧ ∀ i v, ⟪f y i,A y v⟫ = 0 := by
  obtain ⟨f,h1,h2⟩ := exists_normal_frame hdim K' hK' y₀ hy₀ hc
    (fun y => A (ρ y)) (hA.comp hρ hρK) (fun y hy => hinj _ (hρK y hy))
  refine ⟨f,h1.mono hKK,fun y hy => ⟨(h2 y (hKK hy)).1,fun i v => ?_⟩⟩
  have := (h2 y (hKK hy)).2 i v
  rwa [hρid y hy] at this

/-- A continuous normal frame on a compact set is approximated by a smooth one
on a neighbourhood. -/
theorem smooth_normal_frame {r : ℕ} {K D : Set P} (hK : IsCompact K) (hD : IsOpen D) (hKD : K ⊆ D)
    (B : P → G →L[ℝ] F) (hB : ContDiffOn ℝ ∞ₛ B D) (hinj : ∀ y ∈ D, Function.Injective (B y))
    (f : P → Fin r → F) (hf : ContinuousOn f K) (hfo : ∀ y ∈ K, Orthonormal ℝ (f y))
    (hfB : ∀ y ∈ K, ∀ i v, ⟪f y i,B y v⟫ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : P → Fin r → F) (O : Set P), IsOpen O ∧ K ⊆ O ∧ O ⊆ D ∧ ContDiffOn ℝ ∞ₛ g O ∧
      (∀ y ∈ O, Orthonormal ℝ (g y) ∧ ∀ i v, ⟪g y i,B y v⟫ = 0) ∧
      ∀ y ∈ K, ∀ i, ‖g y i-f y i‖ ≤ ε := by
  classical
  haveI := finite_tietze (F := F)
  let fK : C(K,Fin r → F) := ⟨fun y => f y.val,continuousOn_iff_continuous_restrict.mp hf⟩
  obtain ⟨f₁,hf₁⟩ := fK.exists_restrict_eq hK.isClosed
  have hf₁' (y) (hy : y ∈ K) : f₁ y = f y := congrArg (fun k : C(K,Fin r → F) => k ⟨y,hy⟩) hf₁
  -- the projected family and its orthonormalization
  let q : P × (Fin r → F) → Fin r → F := fun z i => orthQ (B z.1) (z.2 i)
  have hQ (y) (hy : y ∈ D) : ContDiffAt ℝ ∞ₛ (fun y => orthQ (B y)) y :=
    contDiffAt_orthQ (hB.contDiffAt (hD.mem_nhds hy)) (hinj y hy)
  have hq (z : P × (Fin r → F)) (hz : z.1 ∈ D) : ContDiffAt ℝ ∞ₛ q z := by
    refine contDiffAt_pi.mpr fun i => ?_
    exact ((hQ z.1 hz).comp z contDiffAt_fst).clm_apply
      ((contDiff_apply ℝ (fun _ : Fin r => F) i).contDiffAt.comp z contDiffAt_snd)
  let W₀ : Set (P × (Fin r → F)) := {z | z.1 ∈ D ∧ LinearIndependent ℝ (q z)}
  have hW₀ : IsOpen W₀ := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz1,hz2⟩
    exact Filter.inter_mem ((hD.preimage continuous_fst).mem_nhds hz1)
      ((hq z hz1).continuousAt.preimage_mem_nhds (isOpen_setOf_linearIndependent.mem_nhds hz2))
  let g₀ : P × (Fin r → F) → Fin r → F := fun z => gramSchmidtNormed ℝ (q z)
  have hg₀ (z) (hz : z ∈ W₀) : ContDiffAt ℝ ∞ₛ g₀ z := by
    refine contDiffAt_pi.mpr fun i => ?_
    exact (contDiffAt_gramSchmidtNormed hz.2 i).comp z (hq z hz.1)
  let W : Set (P × (Fin r → F)) := {z | z ∈ W₀ ∧ ‖g₀ z-f₁ z.1‖ < ε}
  have hW : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz1,hz2⟩
    have h1 : ContinuousAt (fun z : P × (Fin r → F) => ‖g₀ z-f₁ z.1‖) z :=
      ((hg₀ z hz1).continuousAt.sub (f₁.continuous.comp continuous_fst).continuousAt).norm
    exact Filter.inter_mem (hW₀.mem_nhds hz1) (h1.preimage_mem_nhds (Iio_mem_nhds hz2))
  let Γ : P → P × (Fin r → F) := fun y => (y,f₁ y)
  have hΓ : Continuous Γ := continuous_id.prodMk f₁.continuous
  have hΓW : Γ '' K ⊆ W := by
    rintro _ ⟨y,hy,rfl⟩
    have h1 : q (Γ y) = f y := by
      ext1 i
      change orthQ (B y) (f₁ y i) = _
      rw [hf₁' y hy]
      exact orthQ_fix fun v => by rw [real_inner_comm]; exact hfB y hy i v
    have h2 : g₀ (Γ y) = f y := by
      change gramSchmidtNormed ℝ (q (Γ y)) = _
      rw [h1]
      ext1 i
      have h3 : gramSchmidt ℝ (f y) = f y := gramSchmidt_of_orthogonal ℝ (hfo y hy).2
      unfold gramSchmidtNormed
      rw [h3,(hfo y hy).1 i]
      simp
    refine ⟨⟨hKD hy,?_⟩,?_⟩
    · rw [h1]; exact (hfo y hy).linearIndependent
    · rw [h2]
      change ‖f y-f₁ y‖ < ε
      rw [hf₁' y hy,sub_self,norm_zero]; exact hε
  obtain ⟨δ,hδ,hδW⟩ := (hK.image hΓ).exists_thickening_subset_open hW hΓW
  obtain ⟨f₂,hf₂,hf₂'⟩ := smooth_approx_infty f₁ f₁.continuous (δ/2) (half_pos hδ)
  let Γ₂ : P → P × (Fin r → F) := fun y => (y,f₂ y)
  have hΓ₂ : ContDiff ℝ ∞ₛ Γ₂ := contDiff_id.prodMk hf₂
  have hsub : ∀ y ∈ K, Γ₂ y ∈ W := by
    intro y hy
    apply hδW
    rw [mem_thickening_iff]
    refine ⟨Γ y,mem_image_of_mem _ hy,?_⟩
    rw [Prod.dist_eq]
    change max (dist y y) (dist (f₂ y) (f₁ y)) < δ
    rw [dist_self,dist_eq_norm]
    exact max_lt hδ ((hf₂' y).trans_lt (half_lt_self hδ))
  refine ⟨fun y => g₀ (Γ₂ y),Γ₂ ⁻¹' W,hW.preimage hΓ₂.continuous,hsub,fun y hy => hy.1.1,
    fun y hy => ((hg₀ _ hy.1).comp y hΓ₂.contDiffAt).contDiffWithinAt,fun y hy => ⟨?_,?_⟩,
    fun y hy i => ?_⟩
  · exact gramSchmidtNormed_orthonormal hy.1.2
  · intro i v
    let S : Submodule ℝ F := (LinearMap.range (B y).toLinearMap)ᗮ
    have h1 : Submodule.span ℝ (range (q (Γ₂ y))) ≤ S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      refine (Submodule.mem_orthogonal' _ _).mpr ?_
      rintro _ ⟨u,rfl⟩
      exact inner_orthQ (hinj y hy.1.1) _ u
    have h2 : g₀ (Γ₂ y) i ∈ Submodule.span ℝ (range (q (Γ₂ y))) := by
      rw [← span_gramSchmidt ℝ (q (Γ₂ y)),← span_gramSchmidtNormed_range (𝕜 := ℝ) (q (Γ₂ y))]
      exact Submodule.subset_span ⟨i,rfl⟩
    exact (Submodule.mem_orthogonal' _ _).mp (h1 h2) _ ⟨v,rfl⟩
  · have h1 := (hsub y hy).2
    change ‖g₀ (Γ₂ y)-f₁ y‖ < ε at h1
    rw [hf₁' y hy] at h1
    exact (norm_le_pi_norm (g₀ (Γ₂ y)-f y) i).trans h1.le

theorem clm_sum_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} [Fintype ι]
    (L : ι → V →L[ℝ] F) (h : V) : (∑ i, L i) h = ∑ i, L i h :=
  map_sum (ContinuousLinearMap.apply ℝ F h) L Finset.univ

/-- An orthonormal family as an isometry. -/
def frameIso {r : ℕ} (f : Fin r → F) (hf : Orthonormal ℝ f) : EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ] F :=
  (LinearMap.isometryOfOrthonormal
    ((∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).smulRight (f i)) : EuclideanSpace ℝ (Fin r) →L[ℝ] F).toLinearMap
    (v := (EuclideanSpace.basisFun (Fin r) ℝ).toBasis)
    (by simpa using (EuclideanSpace.basisFun (Fin r) ℝ).orthonormal)
    (by
      have : (((∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).smulRight (f i)) :
          EuclideanSpace ℝ (Fin r) →L[ℝ] F).toLinearMap ∘ (EuclideanSpace.basisFun (Fin r) ℝ).toBasis) = f := by
        ext1 j
        change (∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).smulRight (f i))
          ((EuclideanSpace.basisFun (Fin r) ℝ).toBasis j) = f j
        rw [clm_sum_apply,Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
        · simp
      rw [this]; exact hf))

theorem frameIso_clm {r : ℕ} (f : Fin r → F) (hf : Orthonormal ℝ f) :
    (frameIso f hf).toContinuousLinearMap =
      ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).smulRight (f i) := by
  ext1 x; rfl

theorem frameIso_apply {r : ℕ} (f : Fin r → F) (hf : Orthonormal ℝ f) (h : EuclideanSpace ℝ (Fin r)) :
    frameIso f hf h = ∑ i, h i • f i := by
  have h1 : frameIso f hf h = (frameIso f hf).toContinuousLinearMap h := rfl
  rw [h1,frameIso_clm,clm_sum_apply]
  rfl

theorem frameIso_perp {r : ℕ} (f : Fin r → F) (hf : Orthonormal ℝ f) {a : F}
    (ha : ∀ i, ⟪f i,a⟫ = 0) (h : EuclideanSpace ℝ (Fin r)) : ⟪frameIso f hf h,a⟫ = 0 := by
  rw [frameIso_apply,sum_inner]
  exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_left,ha i,mul_zero]

/-- The frame spans the complement when the dimensions agree. -/
theorem frameIso_surj {r : ℕ} (f : Fin r → F) (hf : Orthonormal ℝ f) {B : G →L[ℝ] F}
    (hB : Function.Injective B) (hd : Module.finrank ℝ G+r = Module.finrank ℝ F)
    (hfB : ∀ i v, ⟪f i,B v⟫ = 0) {w : F} (hw : ∀ v, ⟪w,B v⟫ = 0) :
    frameIso f hf (ContinuousLinearMap.adjoint (frameIso f hf).toContinuousLinearMap w) = w := by
  let I := frameIso f hf
  let S : Submodule ℝ F := (LinearMap.range B.toLinearMap)ᗮ
  have h1 : LinearMap.range I.toLinearMap ≤ S := by
    rintro _ ⟨h,rfl⟩
    refine (Submodule.mem_orthogonal' _ _).mpr ?_
    rintro _ ⟨v,rfl⟩
    exact frameIso_perp f hf (fun i => hfB i v) h
  have h2 : LinearMap.range I.toLinearMap = S := by
    apply Submodule.eq_of_le_of_finrank_eq h1
    have a1 := Submodule.finrank_add_finrank_orthogonal (LinearMap.range B.toLinearMap)
    have a2 := LinearMap.finrank_range_of_inj (f := B.toLinearMap) hB
    have a3 := LinearMap.finrank_range_of_inj (f := I.toLinearMap) I.injective
    rw [finrank_euclideanSpace_fin] at a3
    change Module.finrank ℝ (LinearMap.range I.toLinearMap) =
      Module.finrank ℝ (LinearMap.range B.toLinearMap)ᗮ
    omega
  have h3 : w ∈ S := (Submodule.mem_orthogonal' _ _).mpr (by rintro _ ⟨v,rfl⟩; exact hw v)
  rw [← h2] at h3
  obtain ⟨h,rfl⟩ := h3
  have h4 : ContinuousLinearMap.adjoint I.toContinuousLinearMap (I h) = h := by
    refine ext_inner_left ℝ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact I.inner_map_map x h
  exact congrArg I h4

theorem frameIso_adj_le {r : ℕ} (f : Fin r → F) (hf : Orthonormal ℝ f) (w : F) :
    ‖ContinuousLinearMap.adjoint (frameIso f hf).toContinuousLinearMap w‖ ≤ ‖w‖ := by
  have h1 := (ContinuousLinearMap.adjoint (frameIso f hf).toContinuousLinearMap).le_opNorm w
  have h2 : ‖ContinuousLinearMap.adjoint (frameIso f hf).toContinuousLinearMap‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact (frameIso f hf).norm_toContinuousLinearMap_le
  exact h1.trans (mul_le_of_le_one_left (norm_nonneg _) h2)

theorem frameIso_contDiffOn {r : ℕ} {D : Set P} {k : WithTop ℕ∞} {f : P → Fin r → F}
    (hf : ContDiffOn ℝ k f D) (I : P → (EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ] F))
    (hI : ∀ y ∈ D, (I y).toContinuousLinearMap =
      ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).smulRight (f y i)) :
    ContDiffOn ℝ k (fun y => (I y).toContinuousLinearMap) D := by
  refine ContDiffOn.congr ?_ hI
  refine ContDiffOn.sum fun i _ => ?_
  exact contDiffOn_const.smulRight ((contDiff_apply ℝ (fun _ : Fin r => F) i).comp_contDiffOn hf)

end PL
