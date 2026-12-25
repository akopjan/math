module

public import MathlibImports

@[expose] public section

/-! Smooth high-frequency waves with prescribed continuous directions. The
directions are mollified first; the frequency is chosen afterwards. -/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff
namespace PL

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem smooth_bounded_approx (P : E → F) (hP : Continuous P) (G : Set E) (hG : IsCompact G)
    (hPG : support P ⊆ G) (ε : ℝ) (hε : 0 < ε) :
    ∃ P' : E → F, ContDiff ℝ 2 P' ∧ (∀ x, ‖P' x-P x‖ ≤ ε) ∧ support P' ⊆ G ∧
      ∃ C, 0 ≤ C ∧ (∀ x, ‖P' x‖ ≤ C) ∧ ∀ x, ‖fderiv ℝ P' x‖ ≤ C := by
  obtain ⟨P',h1,h2,h3⟩ := hP.exists_contDiff_approx 2 (ε := fun _ => ε) continuous_const (fun _ => hε)
  have hs := h3.trans hPG
  have hc : HasCompactSupport P' := HasCompactSupport.of_support_subset_isCompact hG hs
  have h1' : ContDiff ℝ 2 P' := h1
  obtain ⟨C,hC⟩ := h1'.continuous.bounded_above_of_compact_support hc
  obtain ⟨C',hC'⟩ := (h1'.continuous_fderiv (by norm_num)).bounded_above_of_compact_support (hc.fderiv (𝕜 := ℝ))
  refine ⟨P',h1',fun x => ?_,hs,max C C',?_,fun x => (hC x).trans (le_max_left _ _),
    fun x => (hC' x).trans (le_max_right _ _)⟩
  · rw [← dist_eq_norm]; exact (h2 x).le
  · exact ((norm_nonneg _).trans (hC 0)).trans (le_max_left _ _)

/-- One smooth wave. -/
theorem exists_wave (ψ : E → ℝ) (hψ : ContDiff ℝ 2 ψ) (P Q : E → F) (hP : Continuous P)
    (hQ : Continuous Q) (G : Set E) (hG : IsCompact G) (hPG : support P ⊆ G) (hQG : support Q ⊆ G)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (W : E → F) (d : E → ℝ), ContDiff ℝ 2 W ∧ (∀ y, y ∉ G → W y = 0) ∧ (∀ y, ‖W y‖ ≤ ε) ∧
      (∀ y, |d y| ≤ 1) ∧
      ∀ y, ‖fderiv ℝ W y-(fderiv ℝ ψ y).smulRight ((1-2*(d y)^2) • P y+d y • Q y)‖ ≤ ε := by
  obtain ⟨D₀,hD₀⟩ := hG.exists_bound_of_continuousOn
    (hψ.continuous_fderiv (by norm_num)).norm.continuousOn
  let D := max D₀ 0
  have hD0 : 0 ≤ D := le_max_right _ _
  have hD (y) (hy : y ∈ G) : ‖fderiv ℝ ψ y‖ ≤ D := by
    have := hD₀ y hy
    rw [norm_norm] at this
    exact this.trans (le_max_left _ _)
  let ε₁ := ε/(4*(D+1))
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨P',hP',hPP,hPG',C₁,hC₁0,hC₁,hC₁'⟩ := smooth_bounded_approx P hP G hG hPG ε₁ hε₁
  obtain ⟨Q',hQ',hQQ,hQG',C₂,hC₂0,hC₂,hC₂'⟩ := smooth_bounded_approx Q hQ G hG hQG ε₁ hε₁
  let l := (C₁+C₂+1)*(2/ε)
  have hl : 0 < l := by positivity
  have hlinv : l⁻¹*(C₁+C₂) ≤ ε/2 := by
    rw [inv_mul_le_iff₀ hl]
    have : l*(ε/2) = C₁+C₂+1 := by simp only [l]; field_simp
    linarith
  let W : E → F := fun y => l⁻¹ • ((1/2*Real.sin (2*(l*ψ y))) • P' y-Real.cos (l*ψ y) • Q' y)
  let d : E → ℝ := fun y => Real.sin (l*ψ y)
  have hzero (y) (hy : y ∉ G) : P' y = 0 ∧ Q' y = 0 ∧ P y = 0 ∧ Q y = 0 :=
    ⟨notMem_support.mp fun h => hy (hPG' h),notMem_support.mp fun h => hy (hQG' h),
      notMem_support.mp fun h => hy (hPG h),notMem_support.mp fun h => hy (hQG h)⟩
  have hlψ : ContDiff ℝ 2 (fun y => l*ψ y) := contDiff_const.mul hψ
  refine ⟨W,d,?_,?_,?_,fun y => Real.abs_sin_le_one _,?_⟩
  · exact contDiff_const.smul (((contDiff_const.mul (Real.contDiff_sin.comp
      (contDiff_const.mul hlψ))).smul hP').sub ((Real.contDiff_cos.comp hlψ).smul hQ'))
  · intro y hy
    obtain ⟨h1,h2,_,_⟩ := hzero y hy
    simp only [W,h1,h2,smul_zero,sub_zero]
  · intro y
    simp only [W]
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hl).le]
    have h1 : ‖(1/2*Real.sin (2*(l*ψ y))) • P' y-Real.cos (l*ψ y) • Q' y‖ ≤ C₁+C₂ := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul,Real.norm_eq_abs,abs_mul]
        have := Real.abs_sin_le_one (2*(l*ψ y))
        have h2 : |(1/2:ℝ)| * |Real.sin (2*(l*ψ y))| ≤ 1 := by
          rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; linarith
        exact (mul_le_mul h2 (hC₁ y) (norm_nonneg _) zero_le_one).trans (one_mul _).le
      · rw [norm_smul,Real.norm_eq_abs]
        exact (mul_le_mul (Real.abs_cos_le_one _) (hC₂ y) (norm_nonneg _) zero_le_one).trans
          (one_mul _).le
    have := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hl).le
    linarith
  · intro y
    have hψd : HasFDerivAt ψ (fderiv ℝ ψ y) y := (hψ.differentiable (by norm_num) y).hasFDerivAt
    have hPd : HasFDerivAt P' (fderiv ℝ P' y) y := (hP'.differentiable (by norm_num) y).hasFDerivAt
    have hQd : HasFDerivAt Q' (fderiv ℝ Q' y) y := (hQ'.differentiable (by norm_num) y).hasFDerivAt
    have h1 : HasFDerivAt (fun y => l*ψ y) (l • fderiv ℝ ψ y) y := hψd.const_mul l
    have h2 : HasFDerivAt (fun y => 2*(l*ψ y)) ((2:ℝ) • (l • fderiv ℝ ψ y)) y := h1.const_mul 2
    have h3 := ((h2.sin.const_mul (1/2)).smul hPd).sub (h1.cos.smul hQd)
    have h4 := (h3.const_smul l⁻¹).fderiv
    have h5 : fderiv ℝ W y = _ := h4
    have hc : Real.cos (2*(l*ψ y)) = 1-2*(d y)^2 := by
      simp only [d]; rw [Real.cos_two_mul,Real.cos_sq']; ring
    have h6 : fderiv ℝ W y = (fderiv ℝ ψ y).smulRight ((1-2*(d y)^2) • P' y+d y • Q' y)+
        l⁻¹ • ((1/2*Real.sin (2*(l*ψ y))) • fderiv ℝ P' y-Real.cos (l*ψ y) • fderiv ℝ Q' y) := by
      rw [h5,← hc]
      ext v
      simp only [d,FunLike.coe_add,FunLike.coe_sub,FunLike.coe_smul,Pi.add_apply,Pi.sub_apply,
        Pi.smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
      have hl' := hl.ne'
      match_scalars <;> field_simp
    have h7 : fderiv ℝ W y-(fderiv ℝ ψ y).smulRight ((1-2*(d y)^2) • P y+d y • Q y) =
        (fderiv ℝ ψ y).smulRight ((1-2*(d y)^2) • (P' y-P y)+d y • (Q' y-Q y))+
        l⁻¹ • ((1/2*Real.sin (2*(l*ψ y))) • fderiv ℝ P' y-Real.cos (l*ψ y) • fderiv ℝ Q' y) := by
      rw [h6]
      ext v
      simp only [FunLike.coe_add,FunLike.coe_sub,FunLike.coe_smul,Pi.add_apply,Pi.sub_apply,
        Pi.smul_apply,ContinuousLinearMap.smulRight_apply]
      module
    rw [h7]
    have hd1 : |d y| ≤ 1 := Real.abs_sin_le_one _
    have hd2 : |1-2*(d y)^2| ≤ 1 := by
      rw [← hc]; exact Real.abs_cos_le_one _
    have h8 : ‖(fderiv ℝ ψ y).smulRight ((1-2*(d y)^2) • (P' y-P y)+d y • (Q' y-Q y))‖ ≤ ε/2 := by
      by_cases hy : y ∈ G
      · rw [ContinuousLinearMap.norm_smulRight_apply]
        have h9 : ‖(1-2*(d y)^2) • (P' y-P y)+d y • (Q' y-Q y)‖ ≤ 2*ε₁ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
          have a1 := mul_le_mul hd2 (hPP y) (norm_nonneg _) zero_le_one
          have a2 := mul_le_mul hd1 (hQQ y) (norm_nonneg _) zero_le_one
          linarith
        have h10 := mul_le_mul (hD y hy) h9 (norm_nonneg _) hD0
        have h11 : D*(2*ε₁) ≤ ε/2 := by
          simp only [ε₁]
          rw [show D*(2*(ε/(4*(D+1)))) = (D/(D+1))*(ε/2) by field_simp; ring]
          have : D/(D+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          exact mul_le_of_le_one_left (by positivity) this
        exact h10.trans h11
      · obtain ⟨a1,a2,a3,a4⟩ := hzero y hy
        rw [a1,a2,a3,a4]
        simp
        positivity
    have h9 : ‖l⁻¹ • ((1/2*Real.sin (2*(l*ψ y))) • fderiv ℝ P' y-
        Real.cos (l*ψ y) • fderiv ℝ Q' y)‖ ≤ ε/2 := by
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hl).le]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hl).le) hlinv
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul,Real.norm_eq_abs,abs_mul]
        have := Real.abs_sin_le_one (2*(l*ψ y))
        have h2 : |(1/2:ℝ)| * |Real.sin (2*(l*ψ y))| ≤ 1 := by
          rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; linarith
        exact (mul_le_mul h2 (hC₁' y) (norm_nonneg _) zero_le_one).trans (one_mul _).le
      · rw [norm_smul,Real.norm_eq_abs]
        exact (mul_le_mul (Real.abs_cos_le_one _) (hC₂' y) (norm_nonneg _) zero_le_one).trans
          (one_mul _).le
    exact (norm_add_le _ _).trans (by linarith)

end PL