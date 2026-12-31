module

public import BiLipschitzExtension.Charts.Assembly
public import BiLipschitzExtension.Charts.Normal
public import BiLipschitzExtension.Charts.NormalRatio
public import BiLipschitzExtension.Charts.TangentialKernel.Bounds

@[expose] public section
noncomputable section
open Set Filter Topology
namespace BiLipschitzExtension

variable {m : ℕ}

theorem scaled_neg_field {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E (m+1) → Y} (hf : scaled f) : scaled (fun x => -f x) := by
  simpa only [neg_one_smul] using scaled_smul (scaled_const (-1:ℝ)) hf

theorem scaled_sub_fields {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : E (m+1) → Y} (hf : scaled f) (hg : scaled g) : scaled (fun x => f x-g x) := by
  simpa only [sub_eq_add_neg] using scaled_add hf (scaled_neg_field hg)

theorem scaled_right_height {V : E (m+1) → E (m+1)} (hV : scaled V) :
    scaled (fun x => (EuclideanSpace.proj (𝕜:=ℝ) (Fin.last m)).smulRight (V x)) := by
  let L : E (m+1) →L[ℝ] Frame m :=
    StrongDual.smulRightL ℝ (E (m+1)) (E (m+1))
      (EuclideanSpace.proj (𝕜:=ℝ) (Fin.last m))
  obtain ⟨B,_,hB⟩ := scaled_norm_bound hV
  have hs : scaled (L ∘ V) := scaled_comp hV (fun _ => L.contDiff) (Metric.closedBall 0 B)
    (isCompact_closedBall _ _) (fun x hx => by simpa [Metric.mem_closedBall,dist_zero_right] using hB x hx)
  exact hs

def normalDeviation (F : Fields m) (q : Fin (m+1)) (x : E (m+1)) : E (m+1) :=
  F.A x (basisVec q) - jac F x (basisVec q)

theorem normalDeviation_scaled (F : Fields m) (q : Fin (m+1)) :
    scaled (normalDeviation F q) :=
  scaled_sub_fields (scaled_clm_apply F.aBound (scaled_const _))
    (scaled_clm_apply (scaled_jac F) (scaled_const _))

theorem normalDeviation_zero (F : Fields m) (q : Fin (m+1)) :
    EqOn (normalDeviation F q) (fun _ => 0) (regular F) := by
  intro x hx
  simp [normalDeviation,(interior_subset hx).2]

theorem normalDeviation_rank (F : Fields m) (q : Fin (m+1)) {x : E (m+1)}
    (hcol : ∀ j, j ≠ q → column F j x) :
    F.A x - jac F x = (EuclideanSpace.proj (𝕜:=ℝ) q).smulRight (normalDeviation F q x) := by
  apply ContinuousLinearMap.coe_injective
  apply (PiLp.basisFun 2 ℝ (Fin (m+1))).ext
  intro j
  rw [PiLp.basisFun_apply]
  have he : PiLp.single 2 j (1:ℝ) = basisVec j := rfl
  rw [he]
  change F.A x (basisVec j) - jac F x (basisVec j) = (basisVec j) q • normalDeviation F q x
  by_cases hj : j = q
  · subst j
    simp [basisVec,normalDeviation]
  · have ht : jac F x (basisVec j) = F.A x (basisVec j) := hcol j hj
    rw [ht]
    simp [basisVec,Ne.symm hj]

theorem normalJac_formula (F : Fields m) (q : Fin (m+1)) (c : ℝ)
    {x : E (m+1)} (hx : x ∈ half m) (hcol : ∀ j, j ≠ q → column F j x)
    (V : E (m+1) → E (m+1)) (hV : scaled V) (hVx : V x = normalDeviation F q x) :
    let r := fun y : E (m+1) => (y q-c)/height y
    height x • fderiv ℝ (fun y => F.P y + r y • V y) x =
      F.A x + r x • ((height x • fderiv ℝ V x) -
        (EuclideanSpace.proj (𝕜:=ℝ) (Fin.last m)).smulRight (V x)) := by
  let r := fun y : E (m+1) => (y q-c)/height y
  change height x • fderiv ℝ (fun y => F.P y + r y • V y) x = _
  have ht : 0 < height x := hx
  have hn := (isOpen_half m).mem_nhds hx
  have hdp := ((F.pBound.1 1).contDiffAt hn).differentiableAt (by norm_num)
  have hdv := ((hV.1 1).contDiffAt hn).differentiableAt (by norm_num)
  have hS : ContDiffAt ℝ 1 (fun y : E (m+1) => y q-c) x :=
    (EuclideanSpace.proj (𝕜:=ℝ) q).contDiff.contDiffAt.sub contDiffAt_const
  have hT : ContDiffAt ℝ 1 height x :=
    (EuclideanSpace.proj (𝕜:=ℝ) (Fin.last m)).contDiff.contDiffAt
  have hdr : DifferentiableAt ℝ r x := (hS.div hT ht.ne').differentiableAt (by norm_num)
  have hd := hdp.add (hdr.smul hdv)
  have hRank := normalDeviation_rank F q hcol
  rw [← hVx] at hRank
  apply ContinuousLinearMap.ext
  intro v
  let line := fun s : ℝ => x+s • v
  have hline : HasDerivAt line v 0 := by
    simpa [line] using (HasDerivAt.const_add x ((hasDerivAt_id (0:ℝ)).smul_const v))
  have hx0 : line 0 = x := by simp [line]
  have onLine {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {g : E (m+1) → Y} {L : E (m+1) →L[ℝ] Y} (hL : HasFDerivAt g L x) :
      HasDerivAt (g ∘ line) (L v) 0 := by
    rw [← hx0] at hL
    exact hL.comp_hasDerivAt 0 hline
  have hnorm := normalDerivative (F.P ∘ line) (V ∘ line) (height ∘ line)
    ((fun y => y q) ∘ line) 0 c (height v) (v q) (fderiv ℝ F.P x v) (fderiv ℝ V x v)
    (by change height (line 0) ≠ 0; rw [hx0]; exact ht.ne')
    (onLine hdp.hasFDerivAt) (onLine hdv.hasFDerivAt)
    (onLine (EuclideanSpace.proj (𝕜:=ℝ) (Fin.last m)).hasFDerivAt)
    (onLine (EuclideanSpace.proj (𝕜:=ℝ) q).hasFDerivAt)
  have hcomp := (onLine hd.hasFDerivAt).unique hnorm
  simp only [Function.comp_apply,hx0] at hcomp
  have hBase : F.A x v - jac F x v = v q • V x := DFunLike.congr_fun hRank v
  change F.A x v - height x • fderiv ℝ F.P x v = v q • V x at hBase
  have hBase' : F.A x v = height x • fderiv ℝ F.P x v + v q • V x :=
    by simpa only [add_comm] using eq_add_of_sub_eq hBase
  change height x • fderiv ℝ (F.P + r • V) x v =
    F.A x v + ((x q-c)/height x) • (height x • fderiv ℝ V x v - height v • V x)
  rw [hcomp,hBase',smul_add,smul_add,smul_sub,smul_smul,smul_smul,smul_smul]
  have hh : height x * (v q/height x - ((x q-c)/height x)*height v/height x) =
      v q - ((x q-c)/height x)*height v := by
    field_simp [ht.ne']
  rw [hh,sub_smul,mul_comm (height x) ((x q-c)/height x)]
  simp only [smul_smul]
  abel

theorem normalKernel (m : ℕ) : NormalKernel m := by
  intro F q l l' h' h e hl hl' hm hh' hh he hcol
  let V := normalDeviation F q
  let R := fun x : E (m+1) => (height x • fderiv ℝ V x) -
    (EuclideanSpace.proj (𝕜:=ℝ) (Fin.last m)).smulRight (V x)
  have hV : scaled V := normalDeviation_scaled F q
  have hR : scaled R := scaled_sub_fields (scaled_height_fderiv hV) (scaled_right_height hV)
  obtain ⟨B,hB,hBV⟩ := scaled_norm_bound hV
  obtain ⟨D,hD,hDR⟩ := scaled_norm_bound hR
  obtain ⟨μ,hμ,hμA⟩ := F.lower
  let d := min (1/4) (min (l*e/B) (l*(μ/2)/D))
  have hB₀ : 0 < B := by linarith
  have hD₀ : 0 < D := by linarith
  have hd : 0 < d := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hd' : d < 1/2 := (min_le_left _ _).trans_lt (by norm_num)
  have hde : (d/l)*B ≤ e := by
    have hb : d ≤ l*e/B := (min_le_right _ _).trans (min_le_left _ _)
    have hb' := (le_div_iff₀ hB₀).mp hb
    rw [div_mul_eq_mul_div,div_le_iff₀ hl]
    simpa only [mul_comm e l] using hb'
  have hdμ : (d/l)*D ≤ μ/2 := by
    have hb : d ≤ l*(μ/2)/D := (min_le_right _ _).trans (min_le_right _ _)
    have hb' := (le_div_iff₀ hD₀).mp hb
    rw [div_mul_eq_mul_div,div_le_iff₀ hl]
    simpa only [mul_comm (μ/2) l] using hb'
  let r := normalRatio q l l' h' h d
  have hr : scaled r := normalRatio_scaled q hl hl' hh' hh (by linarith) hd hd'
  have hrB (x : E (m+1)) : ‖r x‖ ≤ d/l := normalRatio_bound q hl hh hd hd' x
  let C : Set (E (m+1)) := ⋃ j : ℤ, ⋃ a : ℤ,
    {x | l'*dyadicScale j < height x ∧ height x < h'*dyadicScale j ∧
      |x q-(a:ℝ)*dyadicScale j| < (d/2)*dyadicScale j}
  have hOpen (j a : ℤ) : IsOpen
      {x : E (m+1) | l'*dyadicScale j < height x ∧ height x < h'*dyadicScale j ∧
        |x q-(a:ℝ)*dyadicScale j| < (d/2)*dyadicScale j} := by
    have ht : Continuous (height (m:=m)) := (EuclideanSpace.proj (𝕜:=ℝ) (Fin.last m)).continuous
    have hq := (EuclideanSpace.proj (𝕜:=ℝ) q).continuous
    exact (isOpen_lt continuous_const ht).inter ((isOpen_lt ht continuous_const).inter
      (isOpen_lt (hq.sub continuous_const).abs continuous_const))
  have hC : IsOpen C := isOpen_iUnion fun j => isOpen_iUnion (hOpen j)
  have hch : C ⊆ half m := by
    intro x hx
    obtain ⟨j,a,hj,_,_⟩ := mem_iUnion₂.mp hx
    exact (mul_pos (hl.trans hl') (dyadicScale_pos j)).trans hj
  have hVr : EqOn V (fun _ => 0) (regular F) := normalDeviation_zero F q
  have hRr : EqOn R (fun _ => 0) (regular F) := by
    intro x hx
    have hloc : V =ᶠ[𝓝 x] fun _ => 0 := (isOpen_interior.eventually_mem hx).mono hVr
    have heq := hloc.fderiv_eq (𝕜:=ℝ)
    change (height x • fderiv ℝ V x) - (EuclideanSpace.proj (𝕜:=ℝ) (Fin.last m)).smulRight (V x) = 0
    rw [heq,show V x = 0 from hVr hx]
    apply ContinuousLinearMap.ext
    intro v
    simp
  have hcore : ∀ x ∈ C, height x • fderiv ℝ (fun y => F.P y + r y • V y) x =
      F.A x + r x • R x := by
    intro x hx
    obtain ⟨j,a,hj⟩ := mem_iUnion₂.mp hx
    have hloc : r =ᶠ[𝓝 x] fun y => (y q-(a:ℝ)*dyadicScale j) / height y :=
      ((hOpen j a).eventually_mem hj).mono (fun y hy =>
        normalRatio_core q hl hl' hh' hh hd hd' ⟨⟨hy.1.le,hy.2.1.le⟩,hy.2.2.le⟩)
    have hp : (fun y => F.P y + r y • V y) =ᶠ[𝓝 x]
        fun y => F.P y + ((y q-(a:ℝ)*dyadicScale j) / height y) • V y :=
      hloc.mono fun y hy => by simpa only using congrArg (fun t : ℝ => F.P y + t • V y) hy
    have hs : x ∈ strip m l h :=
      ⟨j,(mul_lt_mul_of_pos_right hl' (dyadicScale_pos j)).trans hj.1,
        hj.2.1.trans (mul_lt_mul_of_pos_right hh' (dyadicScale_pos j))⟩
    rw [hp.fderiv_eq (𝕜:=ℝ),hloc.eq_of_nhds]
    exact normalJac_formula F q ((a:ℝ)*dyadicScale j) (hch hx)
      (fun i hi => hcol i hi x hs) V hV rfl

  obtain ⟨G,hG,hGC⟩ := normalUpdate F (fun _ => 1)
    (fun x => r x • V x) (fun x => r x • R x)
    (scaled_const _) (scaled_smul hr hV) (scaled_smul hr hR)
    (fun _ _ => ⟨zero_le_one,le_rfl⟩) hμ hμA
    (fun x hx => by
      rw [norm_smul]
      exact (mul_le_mul (hrB x) (hDR x hx) (norm_nonneg _) (by positivity)).trans hdμ)
    (fun x hx => by
      rw [norm_smul]
      exact (mul_le_mul (hrB x) (hBV x hx) (norm_nonneg _) (by positivity)).trans hde)
    (fun x hx => by change r x • V x = 0; rw [show V x = 0 from hVr hx,smul_zero])
    (fun x hx => by
      change r x • R x = 0
      rw [show R x = 0 from hRr hx]
      apply ContinuousLinearMap.ext
      intro v
      change r x • (0 : E (m+1)) = 0
      simp)
    C hC hch (fun _ _ => rfl) hcore
  · refine ⟨G,d/2,by positivity,hG,?_⟩
    intro j a x h₁ h₂ h₃
    exact hGC (mem_iUnion₂.mpr ⟨j,a,h₁,h₂,h₃⟩)

end BiLipschitzExtension
end
