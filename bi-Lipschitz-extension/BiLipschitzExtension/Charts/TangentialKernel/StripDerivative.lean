module
public import BiLipschitzExtension.Charts.TangentialKernel.Bounds
public import BiLipschitzExtension.Charts.Tangent
@[expose] public section
noncomputable section
open Set Filter Topology
namespace BiLipschitzExtension

variable {m : ℕ}

def tangentialPhase (j : Fin (m+1)) (a N : ℝ) : E (m+1) →L[ℝ] ℝ :=
  (N/a) • EuclideanSpace.proj (𝕜:=ℝ) j

def tangentialFast (j : Fin (m+1)) (v : E (m+1)) : Frame m :=
  (EuclideanSpace.proj (𝕜:=ℝ) j).smulRight v

theorem tangentialFast_basis (j i : Fin (m+1)) (v : E (m+1)) :
    tangentialFast j v (basisVec i) = if i = j then v else 0 := by
  by_cases h : i = j
  · subst i
    simp [tangentialFast,basisVec]
  · simp [tangentialFast,basisVec,h,Ne.symm h]

theorem tangentialPhase_norm (j : Fin (m+1)) (a N : ℝ) :
    ‖tangentialPhase j a N‖ ≤ |N/a| := by
  rw [tangentialPhase,norm_smul,Real.norm_eq_abs]
  have h : ‖EuclideanSpace.proj (𝕜:=ℝ) j‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun v => by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p:=2) v j)
  exact mul_le_of_le_one_right (abs_nonneg _) h

theorem periodic_profile_value {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X × ℝ → Y}
    (hp : ∀ w, Function.Periodic (fun s => f (w,s)) 1)
    (w : X) (s : ℝ) : ∃ t ∈ Icc (0:ℝ) 1, f (w,s) = f (w,t) := by
  let t := s-(⌊s⌋:ℝ)
  refine ⟨t,⟨sub_nonneg.mpr (Int.floor_le s),
    (sub_le_iff_le_add').mpr (Int.lt_floor_add_one s).le⟩,?_⟩
  simpa [t,sub_add_cancel] using (hp w).int_mul ⌊s⌋ t

theorem primitive_zero_at_fixed_parameter {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U W : X × ℝ → Y} (v : X) (z : Y) (hU : ∀ s, U (v,s) = z)
    (hW : ∀ s, HasDerivAt (fun t => W (v,t)) (U (v,s) - z) s)
    (h0 : W (v,0) = 0) (s : ℝ) : W (v,s) = 0 := by
  have hc (t : ℝ) : HasDerivAt (fun t => W (v,t)) 0 t := by simpa [hU] using hW t
  exact (is_const_of_deriv_eq_zero (fun t => (hc t).differentiableAt)
    (fun t => (hc t).deriv) s 0).trans h0

/-- The fast phase derivative is exactly the desired rank-one column. -/
theorem tangential_difference
    (j : Fin (m+1)) (a N : ℝ) (ha : 0 < a) (hN : 0 < N)
    (x : E (m+1)) (hx : x ∈ half m)
    (M : E (m+1) → Frame m) (w : E (m+1) → E (m+1))
    (W : E (m+1) × ℝ → E (m+1))
    (A : Frame m) (χ : ℝ) (value : E (m+1))
    (hM : DifferentiableAt ℝ M x) (hw : DifferentiableAt ℝ w x)
    (hW : DifferentiableAt ℝ W (w x,tangentialPhase j a N x))
    (hline : HasDerivAt (fun s => W (w x,s)) value (tangentialPhase j a N x))
    (hMA : M x = (a*χ/height x) • A) (v : E (m+1)) :
    let p := tangentialPhase j a N
    let L := fderiv ℝ W (w x,p x)
    ((height x • fderiv ℝ (fun y => N⁻¹ • M y (W (w y,p y))) x) -
        tangentialFast j (χ • A value)) v =
      N⁻¹ • (((height x • fderiv ℝ M x) v) (W (w x,p x)) +
        M x (L ((height x • fderiv ℝ w x) v,0))) := by
  let p := tangentialPhase j a N
  let z := W (w x,p x)
  let L := fderiv ℝ W (w x,p x)
  let Dw := fderiv ℝ w x
  let DM := fderiv ℝ M x
  have ht : 0 < height x := hx
  have hphase : L (0,1) = value := phaseDerivative W (w x) (p x) L value hW.hasFDerivAt hline
  have hd := (hM.hasFDerivAt.clm_apply
    (hW.hasFDerivAt.comp x (hw.hasFDerivAt.prodMk (p.hasFDerivAt (x:=x))))).const_smul N⁻¹
  change ((height x • fderiv ℝ (fun y => N⁻¹ • M y (W (w y,p y))) x) -
          tangentialFast j (χ • A value)) v =
        N⁻¹ • ((height x • DM) v z + M x (L ((height x • Dw) v,0)))
  have hd' : HasFDerivAt (fun y => N⁻¹ • M y (W (w y,p y)))
      (N⁻¹ • ((M x).comp (L.comp (Dw.prod p)) + DM.flip z)) x := hd
  rw [hd'.fderiv]
  change height x • (N⁻¹ • (M x (L (Dw v,p v)) + DM v z)) - v j • (χ • A value) =
    N⁻¹ • (height x • DM v z + M x (L (height x • Dw v,0)))
  have hp : (Dw v,p v) = (Dw v,0) + p v • ((0:E (m+1)),(1:ℝ)) := by simp
  have ho : (height x • Dw v,0) = height x • ((Dw v,0) : E (m+1) × ℝ) := by simp
  have hf : height x • (N⁻¹ • M x (p v • value)) = v j • (χ • A value) := by
    rw [map_smul,hMA]
    change height x • (N⁻¹ • ((N/a*v j) • ((a*χ/height x) • A value))) = _
    simp only [smul_smul]
    congr 1
    field_simp
  rw [ho,hp,map_add,map_smul,hphase,map_add,map_smul,map_smul,
    smul_add,smul_add,smul_add]
  have hf' : height x • (N⁻¹ • (p v • M x value)) = v j • (χ • A value) := by
    rw [← map_smul,hf]
  simp only [smul_add,map_smul]
  rw [hf']
  module

/-- The remaining derivative is uniformly bounded independently of phase
speed after the common reciprocal frequency is removed. -/
theorem tangential_slow_error
    (j : Fin (m+1)) (a N : ℝ) (ha : 0 < a) (hN : 0 < N)
    (x : E (m+1)) (hx : x ∈ half m)
    (M : E (m+1) → Frame m) (w : E (m+1) → E (m+1))
    (W : E (m+1) × ℝ → E (m+1))
    (A : Frame m) (χ : ℝ) (value : E (m+1)) (B₀ B₁ C₀ C₁ D₁ : ℝ)
    (hM : DifferentiableAt ℝ M x) (hw : DifferentiableAt ℝ w x)
    (hW : DifferentiableAt ℝ W (w x,tangentialPhase j a N x))
    (hline : HasDerivAt (fun s => W (w x,s)) value (tangentialPhase j a N x))
    (hMA : M x = (a*χ/height x) • A)
    (hB₀ : ‖M x‖ ≤ B₀) (hB₁ : ‖height x • fderiv ℝ M x‖ ≤ B₁)
    (hC₀ : ‖W (w x,tangentialPhase j a N x)‖ ≤ C₀)
    (hC₁ : ‖fderiv ℝ W (w x,tangentialPhase j a N x)‖ ≤ C₁)
    (hD₁ : ‖height x • fderiv ℝ w x‖ ≤ D₁) :
    ‖(height x • fderiv ℝ (fun y => N⁻¹ • M y (W (w y,tangentialPhase j a N y))) x) -
        tangentialFast j (χ • A value)‖ ≤ (B₁*C₀ + B₀*C₁*D₁)/N := by
  let p := tangentialPhase j a N
  let z := W (w x,p x)
  let L := fderiv ℝ W (w x,p x)
  let Dw := fderiv ℝ w x
  let DM := fderiv ℝ M x
  have hC₀' : 0 ≤ C₀ := (norm_nonneg _).trans hC₀
  have hC₁' : 0 ≤ C₁ := (norm_nonneg _).trans hC₁
  have hB₀' : 0 ≤ B₀ := (norm_nonneg _).trans hB₀
  have hB₁' : 0 ≤ B₁ := (norm_nonneg (height x • DM)).trans hB₁
  have hD₁' : 0 ≤ D₁ := (norm_nonneg (height x • Dw)).trans hD₁
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hDv : ‖(height x • Dw) v‖ ≤ D₁*‖v‖ :=
    ((height x • Dw).le_opNorm v).trans (mul_le_mul_of_nonneg_right hD₁ (norm_nonneg _))
  have hDMv : ‖(height x • DM) v‖ ≤ B₁*‖v‖ :=
    ((height x • DM).le_opNorm v).trans (mul_le_mul_of_nonneg_right hB₁ (norm_nonneg _))
  have hLv : ‖L ((height x • Dw) v,0)‖ ≤ C₁*(D₁*‖v‖) := by
    refine (L.le_opNorm _).trans ?_
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact mul_le_mul hC₁ hDv (norm_nonneg _) hC₁'
  have h1 : ‖(height x • DM) v z‖ ≤ B₁*C₀*‖v‖ := by
    refine (((height x • DM) v).le_opNorm z).trans ?_
    calc
      _ ≤ (B₁*‖v‖)*C₀ := mul_le_mul hDMv hC₀ (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h2 : ‖M x (L ((height x • Dw) v,0))‖ ≤ B₀*C₁*D₁*‖v‖ := by
    refine ((M x).le_opNorm _).trans ?_
    calc
      _ ≤ B₀*(C₁*(D₁*‖v‖)) := mul_le_mul hB₀ hLv (norm_nonneg _) hB₀'
      _ = _ := by ring
  rw [tangential_difference j a N ha hN x hx M w W A χ value hM hw hW hline hMA v,
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hN)]
  calc
    _ ≤ N⁻¹ * (‖(height x • DM) v z‖ + ‖M x (L ((height x • Dw) v,0))‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ N⁻¹ * (B₁*C₀*‖v‖ + B₀*C₁*D₁*‖v‖) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    _ = _ := by ring

end BiLipschitzExtension
end
