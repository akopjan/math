module

public import BiLipschitzExtension.Charts.Assembly
public import BiLipschitzExtension.Charts.TangentialKernel.StripProfiles

@[expose] public section
noncomputable section

open Set Filter Topology
namespace BiLipschitzExtension

variable {m : ℕ}

private theorem smulRight_smooth (j : Fin (m+1)) :
    Velocity.Smooth (tangentialFast j) := by
  intro k
  exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E (m+1)) (E (m+1))
    (EuclideanSpace.proj (𝕜:=ℝ) j)).contDiff

private theorem columnUpdateL_smooth (j q : Fin (m+1)) :
    Velocity.Smooth (fun p : E (m+1) × ℝ => columnUpdateL j q p.1 p.2) := by
  intro k
  have hU : ContDiff ℝ k (fun p : E (m+1) × ℝ => p.1 - basisVec j) :=
    contDiff_fst.sub contDiff_const
  have hj := ((EuclideanSpace.proj (𝕜:=ℝ) j).contDiff.comp
    (contDiff_fst : ContDiff ℝ k (Prod.fst : E (m+1) × ℝ → E (m+1))))
  have hq := ((EuclideanSpace.proj (𝕜:=ℝ) q).contDiff.comp
    (contDiff_fst : ContDiff ℝ k (Prod.fst : E (m+1) × ℝ → E (m+1))))
  have hV : ContDiff ℝ k (fun p : E (m+1) × ℝ =>
      -(p.1 q) • basisVec j + (p.1 j) • basisVec q - basisVec q) :=
    ((hq.neg.smul contDiff_const).add (hj.smul contDiff_const)).sub contDiff_const
  exact (contDiff_const.add (contDiff_snd.smul ((smulRight_smooth j k).comp hU))).add
    (contDiff_snd.smul ((smulRight_smooth q k).comp hV))

private theorem columnUpdateL_zero (j q : Fin (m+1)) (v : E (m+1)) :
    columnUpdateL j q v 0 = ContinuousLinearMap.id ℝ (E (m+1)) := by
  ext v
  simp [columnUpdateL]

private theorem scaled_sub_local {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : E (m+1) → Y} (hf : scaled f) (hg : scaled g) : scaled (fun x => f x-g x) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using scaled_add hf (scaled_smul (scaled_const (-1:ℝ)) hg)

/-- A single tangential corrugation on the disjoint dyadic strips, with global
scaled bounds and exact preservation on the old regular set. -/
theorem tangentKernel (m : ℕ) : TangentKernel m := by
  classical
  intro F j q hjq l h e hl hlh hh he
  let l₀ := (h/2+l)/2
  let h₀ := (h+2*l₀)/2
  have hl₀ : 0 < l₀ := by dsimp [l₀]; linarith
  have hll : l₀ < l := by dsimp [l₀]; linarith
  have hhh : h < h₀ := by dsimp [h₀,l₀]; linarith
  have hh₀ : 0 < h₀ := by linarith
  have hsep : h₀ < 2*l₀ := by dsimp [h₀,l₀]; linarith
  let C := heightCell m l₀ h₀
  have hC (i : ℤ) : C i ⊆ half m := heightCell_subset_half hl₀ i
  have hd : Pairwise (fun i j => Disjoint (C i) (C j)) := heightCell_pairwise m hl₀ hsep
  have hNe (x : E (m+1)) (hx : x ∈ half m) :
      ∀ᶠ y in 𝓝 x, ∀ i, y ∈ C i → x ∈ C i := eventually_heightCell_subset hl₀ hh₀ hx
  let χp (i : ℤ) (x : E (m+1)) := intervalPlateau l₀ l h h₀ (height x / dyadicScale i)
  let χ := heightCutoff m l₀ l h h₀
  have hχeq (i : ℤ) (x : E (m+1)) (hx : x ∈ C i) : χ x = χp i x :=
    (heightCutoff_eventuallyEq hl₀ hll hhh hsep hx).eq_of_nhds
  have hχout (x : E (m+1)) (hx : ∀ i, x ∉ C i) : χ x = 0 :=
    localizedField_outside χp hx
  have hχpout (i : ℤ) (x : E (m+1)) (hx : x ∉ C i) : χp i x = 0 := by
    apply intervalPlateau_zero hll hhh
    have hs := dyadicScale_pos i
    change ¬ (l₀*dyadicScale i ≤ height x ∧ height x ≤ h₀*dyadicScale i) at hx
    push Not at hx
    by_cases hlx : l₀*dyadicScale i ≤ height x
    · exact Or.inr ((le_div_iff₀ hs).mpr (hx hlx).le)
    · exact Or.inl ((div_le_iff₀ hs).mpr (lt_of_not_ge hlx).le)
  have hχrange (x : E (m+1)) : χ x ∈ Icc (0:ℝ) 1 := heightCutoff_bounds m l₀ l h h₀ x
  have hχws : WindowScaled C χp := WindowScaled.height_profile l₀ h₀ hl₀ hh₀ _
    (intervalPlateau_smooth l₀ l h h₀)
  let R (i : ℤ) (x : E (m+1)) := χp i x / (height x / dyadicScale i)
  have hR : WindowScaled C R := WindowScaled.height_profile l₀ h₀ hl₀ hh₀ _
    (intervalPlateau_div_smooth hl₀ hll hhh)
  let M (i : ℤ) (x : E (m+1)) := R i x • F.A x
  have hM : WindowScaled C M := hR.bilinear (WindowScaled.of_scaled F.aBound hC) hC
    (fun p : ℝ × Frame m => p.1 • p.2) (fun _ => contDiff_fst.smul contDiff_snd)
  obtain ⟨B₀,hB₀,hM₀⟩ := hM.norm_bound
  obtain ⟨B₁,hB₁,hM₁⟩ := hM.norm_jac_bound hC
  obtain ⟨μ,hμ,hFA⟩ := F.lower
  obtain ⟨w,hw,hwA,hwReg⟩ := scaled_tangent_parameter F j
  obtain ⟨K,hK,hKw⟩ := scaled_norm_bound hw
  obtain ⟨D₁,hD₁,hw₁⟩ := scaled_norm_bound (scaled_height_fderiv hw)
  obtain ⟨U,W,hU,hW,hper,hline,hW0,hUe,hUslit⟩ := velocity (m+1) j q hjq K hK
  have hUfix (s : ℝ) : U (basisVec j,s) = basisVec j := hUe s
  have hU' (k : ℕ) : ContDiff ℝ k U := contDiffOn_univ.mp (hU k)
  have hW' (k : ℕ) : ContDiff ℝ k W := contDiffOn_univ.mp (hW k)
  have hWreg (s : ℝ) : W (basisVec j,s) = 0 :=
    primitive_zero_at_fixed_parameter (basisVec j) (basisVec j) hUfix (hline _) (hW0 _) s
  let K₀ := Metric.closedBall (0 : E (m+1)) K
  have hk_mem (x : E (m+1)) (hx : x ∈ half m) : w x ∈ K₀ := by simpa [K₀] using hKw x hx
  have hej : basisVec j ∈ K₀ := by simpa [K₀,basisVec] using hK
  let S := U '' (K₀ ×ˢ Icc (0:ℝ) 1)
  have hS : IsCompact S := ((isCompact_closedBall _ _).prod isCompact_Icc).image (hU' 0).continuous
  have hSU (v : E (m+1)) (hv : v ∈ K₀) (s : ℝ) : U (v,s) ∈ S := by
    obtain ⟨t,ht,heq⟩ := periodic_profile_value (fun w => (hper w).1) v s
    exact ⟨(v,t),⟨hv,ht⟩,heq.symm⟩
  obtain ⟨ν,hν,hνU⟩ := columnUpdate_uniform j q hjq S hS (by
    rintro _ ⟨⟨v,s⟩,⟨hv,_⟩,rfl⟩
    exact hUslit v s (by simpa [K₀] using hv))
  obtain ⟨K₁,hK₁,hWBound⟩ := smooth_periodic_bounds hW' (fun w => (hper w).2)
    K₀ (isCompact_closedBall _ _) 1
  have hWval (x : E (m+1)) (hx : x ∈ half m) (s : ℝ) : ‖W (w x,s)‖ ≤ K₁ := by
    simpa using hWBound 0 (by omega) _ (hk_mem x hx) s
  have hWd (x : E (m+1)) (hx : x ∈ half m) (s : ℝ) : ‖fderiv ℝ W (w x,s)‖ ≤ K₁ := by
    simpa only [norm_iteratedFDeriv_one] using hWBound 1 le_rfl _ (hk_mem x hx) s
  let c := B₁*K₁+B₀*K₁*D₁
  let N := 1 + B₀*K₁/e + c/(μ*ν/2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have hNve : B₀*K₁/N ≤ e := by
    rw [div_le_iff₀ hN]
    have hh : B₀*K₁/e ≤ N := by dsimp [N]; linarith only [show 0 ≤ c/(μ*ν/2) by positivity]
    exact mul_comm e N ▸ (div_le_iff₀ he).mp hh
  have hNee : c/N ≤ μ*ν/2 := by
    rw [div_le_iff₀ hN]
    have hh : c/(μ*ν/2) ≤ N := by dsimp [N]; linarith only [show 0 ≤ B₀*K₁/e by positivity]
    exact mul_comm (μ*ν/2) N ▸ (div_le_iff₀ (by positivity : 0 < μ*ν/2)).mp hh
  let p (i : ℤ) := tangentialPhase j (dyadicScale i) N
  let Up (i : ℤ) (x : E (m+1)) := U (w x,p i x)
  let Wp (i : ℤ) (x : E (m+1)) := W (w x,p i x)
  have hUp : WindowScaled C Up := WindowScaled.periodic_phase hC j dyadicScale dyadicScale_pos N h₀
    hN hh₀ (fun _ _ hx => hx.2) hw K hKw U hU' (fun w => (hper w).1)
  have hWp : WindowScaled C Wp := WindowScaled.periodic_phase hC j dyadicScale dyadicScale_pos N h₀
    hN hh₀ (fun _ _ hx => hx.2) hw K hKw W hW' (fun w => (hper w).2)
  let Vp (i : ℤ) (x : E (m+1)) := N⁻¹ • M i x (Wp i x)
  have hVp : WindowScaled C Vp := hM.bilinear hWp hC
    (fun z : Frame m × E (m+1) => N⁻¹ • z.1 z.2)
    (fun _ => (contDiff_fst.clm_apply contDiff_snd).const_smul _)
  have hVpOut (i : ℤ) : EqOn (Vp i) (fun _ => 0) (C i)ᶜ := by
    intro x hx
    have h0 := hχpout i x hx
    simp [Vp,M,R,h0]
  let V := localizedField C Vp
  have hV := hVp.localize hd hVpOut hNe
  let Fp (i : ℤ) (x : E (m+1)) := tangentialFast j (χp i x • F.A x (Up i x-w x))
  have hUpDiff : WindowScaled C (fun i x => Up i x-w x) := hUp.bilinear (WindowScaled.of_scaled hw hC) hC
    (fun z : E (m+1) × E (m+1) => z.1-z.2) (fun _ => contDiff_fst.sub contDiff_snd)
  have hFad : WindowScaled C (fun i x => F.A x (Up i x-w x)) :=
    (WindowScaled.of_scaled F.aBound hC).bilinear hUpDiff hC
      (fun z : Frame m × E (m+1) => z.1 z.2) (fun _ => contDiff_fst.clm_apply contDiff_snd)
  have hFp : WindowScaled C Fp := hχws.bilinear hFad hC
    (fun z : ℝ × E (m+1) => tangentialFast j (z.1 • z.2))
    (fun k => (smulRight_smooth j k).comp (contDiff_fst.smul contDiff_snd))
  have hFpOut (i : ℤ) : EqOn (Fp i) (fun _ => 0) (C i)ᶜ := by
    intro x hx
    have hz := hχpout i x hx
    simp [Fp,hz,tangentialFast]
  let Fast := localizedField C Fp
  have hFast := hFp.localize hd hFpOut hNe
  let Eb (x : E (m+1)) := height x • fderiv ℝ V x - Fast x
  have hEb : scaled Eb := scaled_sub_local (scaled_height_fderiv hV) hFast
  let Ua (x : E (m+1)) := if H : ∃ i, x ∈ C i then Up H.choose x else basisVec j
  have hUaIn (i : ℤ) (x : E (m+1)) (hx : x ∈ C i) : Ua x = Up i x := by
    have H : ∃ k, x ∈ C k := ⟨i,hx⟩
    have hi : H.choose = i := by
      by_contra h
      exact Set.disjoint_left.mp (hd h) H.choose_spec hx
    change (if H : ∃ i, x ∈ C i then Up H.choose x else basisVec j) = _
    rw [dite_eq_left H,hi]
  have hUaOut (x : E (m+1)) (hx : ∀ i, x ∉ C i) : Ua x = basisVec j :=
    dite_eq_right (fun ⟨i,hi⟩ => hx i hi)
  have hUaS (x : E (m+1)) (hx : x ∈ half m) : Ua x ∈ S := by
    by_cases h : ∃ i, x ∈ C i
    · obtain ⟨i,hi⟩ := h
      rw [hUaIn i x hi]
      exact hSU (w x) (hk_mem x hx) (p i x)
    · rw [hUaOut x (fun i hi => h ⟨i,hi⟩),← hUfix 0]
      exact hSU _ hej _
  let AP (i : ℤ) (x : E (m+1)) := (F.A x).comp (columnUpdateL j q (Up i x) (χp i x)) - F.A x
  have hAP : WindowScaled C AP := (WindowScaled.of_scaled F.aBound hC).bilinear
    (hUp.prod hχws hC) hC
    (fun z : Frame m × (E (m+1) × ℝ) => z.1.comp (columnUpdateL j q z.2.1 z.2.2) - z.1)
    (fun k => (contDiff_fst.clm_comp ((columnUpdateL_smooth j q k).comp contDiff_snd)).sub contDiff_fst)
  have hAPOut (i : ℤ) : EqOn (AP i) (fun _ => 0) (C i)ᶜ := by
    intro x hx
    have hz := hχpout i x hx
    simp [AP,hz,columnUpdateL_zero]
  have hA' : scaled (fun x => (F.A x).comp (columnUpdateL j q (Ua x) (χ x))) := by
    have heq : (fun x => (F.A x).comp (columnUpdateL j q (Ua x) (χ x))) =
        fun x => F.A x + localizedField C AP x := by
      funext x
      by_cases hi : ∃ i, x ∈ C i
      · obtain ⟨i,hi⟩ := hi
        rw [localizedField_inside hd AP hi,hUaIn i x hi,hχeq i x hi]
        dsimp [AP]
        abel
      · have hn (i : ℤ) : x ∉ C i := fun hx => hi ⟨i,hx⟩
        rw [localizedField_outside AP hn,hχout x hn,columnUpdateL_zero]
        simp
    rw [heq]
    exact scaled_add F.aBound (hAP.localize hd hAPOut hNe)
  have hFast_eq (x : E (m+1)) : Fast x = tangentialFast j (χ x • F.A x (Ua x-w x)) := by
    by_cases hi : ∃ i, x ∈ C i
    · obtain ⟨i,hi⟩ := hi
      rw [hUaIn i x hi,hχeq i x hi]
      exact localizedField_inside hd Fp hi
    · have hn (i : ℤ) : x ∉ C i := fun hx => hi ⟨i,hx⟩
      rw [show Fast x = 0 from localizedField_outside Fp hn,hχout x hn]
      simp [tangentialFast]
  have hVreg : EqOn V (fun _ => 0) (regular F) := by
    intro x hx
    by_cases hi : ∃ i, x ∈ C i
    · obtain ⟨i,hi⟩ := hi
      rw [show V x = Vp i x from localizedField_inside hd Vp hi]
      simp [Vp,Wp,show w x = basisVec j from hwReg hx,hWreg]
    · exact localizedField_outside Vp (fun i hx => hi ⟨i,hx⟩)
  have hUreg : EqOn Ua (fun _ => basisVec j) (regular F) := by
    intro x hx
    by_cases hi : ∃ i, x ∈ C i
    · obtain ⟨i,hi⟩ := hi
      rw [hUaIn i x hi]
      simpa [Up,show w x = basisVec j from hwReg hx] using hUfix (p i x)
    · exact hUaOut x (fun i hx => hi ⟨i,hx⟩)
  have hEbreg : EqOn Eb (fun _ => 0) (regular F) := by
    intro x hx
    have ho : IsOpen (regular F) := isOpen_interior
    have hV' : V =ᶠ[𝓝 x] (fun _ => 0) := (ho.eventually_mem hx).mono hVreg
    dsimp [Eb]
    rw [hV'.fderiv_eq (𝕜:=ℝ),fderiv_const_apply,hFast_eq x,
      show Ua x = basisVec j from hUreg hx,show w x = basisVec j from hwReg hx]
    simp [tangentialFast,smul_zero]
    apply ContinuousLinearMap.ext
    intro v
    change height x • (0 : E (m+1)) = 0
    exact smul_zero _
  have hVsmall (x : E (m+1)) (hx : x ∈ half m) : ‖V x‖ ≤ e := by
    by_cases hi : ∃ i, x ∈ C i
    · obtain ⟨i,hi⟩ := hi
      rw [show V x = Vp i x from localizedField_inside hd Vp hi]
      dsimp [Vp]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hN)]
      have hB := ((M i x).le_opNorm (Wp i x)).trans
        (mul_le_mul (hM₀ i x hi) (hWval x hx (p i x)) (norm_nonneg _) (by positivity))
      refine (mul_le_mul_of_nonneg_left hB (by positivity)).trans ?_
      rwa [← div_eq_inv_mul]
    · rw [show V x = 0 from localizedField_outside Vp (fun i hx => hi ⟨i,hx⟩),norm_zero]
      exact he.le
  have hEsmall (x : E (m+1)) (hx : x ∈ half m) : ‖Eb x‖ ≤ μ*ν/2 := by
    by_cases hi : ∃ i, x ∈ C i
    · obtain ⟨i,hi⟩ := hi
      have heV := localizedField_eventuallyEq hd Vp hi hVpOut (hNe x hx)
      have hMx : M i x = (dyadicScale i*χp i x/height x) • F.A x := by
        change (χp i x/(height x/dyadicScale i)) • F.A x = _
        congr 1
        have ht : 0 < height x := hx
        field_simp [ht.ne', (dyadicScale_pos i).ne']
      change ‖height x • fderiv ℝ V x - Fast x‖ ≤ _
      rw [heV.fderiv_eq (𝕜:=ℝ),show Fast x = Fp i x from localizedField_inside hd Fp hi]
      refine (tangential_slow_error j (dyadicScale i) N (dyadicScale_pos i) hN x hx (M i) w W
        (F.A x) (χp i x) (Up i x - w x) B₀ B₁ K₁ K₁ D₁
        ((hM.1 i 1 x hi).differentiableAt_one)
        (((hw.1 1).contDiffAt ((isOpen_half m).mem_nhds hx)).differentiableAt_one)
        ((hW' 1).differentiable (by simp) _) (hline (w x) (p i x)) hMx
        (hM₀ i x hi) (hM₁ i x hi) (hWval x hx (p i x)) (hWd x hx (p i x)) (hw₁ x hx)).trans hNee
    · have hz : V =ᶠ[𝓝 x] (fun _ => 0) :=
        (hNe x hx).mono fun y hy => localizedField_outside Vp (fun i hyi => hi ⟨i,hy i hyi⟩)
      change ‖height x • fderiv ℝ V x - Fast x‖ ≤ _
      rw [hz.fderiv_eq (𝕜:=ℝ),fderiv_const_apply,show Fast x = 0 from localizedField_outside Fp
        (fun i hx => hi ⟨i,hx⟩)]
      simpa only [sub_zero,norm_smul,norm_zero,mul_zero] using (show 0 ≤ μ*ν/2 by positivity)
  have hderiv (x : E (m+1)) (hx : x ∈ half m) (i : Fin (m+1)) :
      (height x • fderiv ℝ (fun z => F.P z + V z) x) (basisVec i) =
        jac F x (basisVec i) + (if i = j then χ x • F.A x (Ua x-w x) else 0) + Eb x (basisVec i) := by
    have hD := (isOpen_half m).mem_nhds hx
    rw [fderiv_fun_add ((F.pBound.1 1).contDiffAt hD).differentiableAt_one
      ((hV.1 1).contDiffAt hD).differentiableAt_one, ← tangentialFast_basis, ← hFast_eq]
    change height x • ((fderiv ℝ F.P x) (basisVec i) + (fderiv ℝ V x) (basisVec i)) =
      height x • (fderiv ℝ F.P x) (basisVec i) + Fast x (basisVec i) +
        (height x • (fderiv ℝ V x) (basisVec i) - Fast x (basisVec i))
    rw [smul_add]
    abel
  obtain ⟨G,hG,hcol,hprev⟩ := tangentUpdate F j q hjq χ V Ua w Eb hV hEb hA' hμ hν hFA
    (fun x hx v => by rw [columnUpdateL_apply]; exact hνU _ (hUaS x hx) _ (hχrange x) v)
    hEsmall hVsmall hVreg hEbreg hUreg hwA hderiv
  exact ⟨G,hG,fun x hx => hcol x (strip_subset_half hl hx)
    (heightCutoff_eq_one_on_strip hl₀ hll hhh hsep hx),hprev⟩

end BiLipschitzExtension
end
