module

public import BiLipschitzExtension.Charts.Assembly
public import BiLipschitzExtension.Product.Correction
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section
noncomputable section
open Set Filter Topology
namespace BiLipschitzExtension

variable {m : ℕ}

theorem scaled_of_const_off_closedBall {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E (m+1) → Y} (hf : Velocity.Smooth f) (x₀ : E (m+1)) (r : ℝ) (y₀ : Y)
    (ho : EqOn f (fun _ => y₀) (Metric.closedBall x₀ r)ᶜ) : scaled f := by
  refine ⟨fun l => (hf l).contDiffOn,?_⟩
  intro l
  let g := fun x => height x ^ l * ‖iteratedFDeriv ℝ l f x‖
  have hH : Continuous (height (m:=m)) := (EuclideanSpace.proj (𝕜:=ℝ) (Fin.last m)).continuous
  have hc : Continuous g := (hH.pow l).mul ((hf l).continuous_iteratedFDeriv le_rfl).norm
  by_cases hn : (Metric.closedBall x₀ r).Nonempty
  · obtain ⟨p,_,hp⟩ := (isCompact_closedBall x₀ r).exists_isMaxOn hn hc.continuousOn
    refine ⟨max (g p) ‖y₀‖,?_⟩
    intro x _ 
    by_cases hx : x ∈ Metric.closedBall x₀ r
    · exact (hp hx).trans (le_max_left _ _)
    · have he : f =ᶠ[𝓝 x] fun _ => y₀ := (isOpen_compl_iff.mpr Metric.isClosed_closedBall).eventually_mem hx |>.mono ho
      have h' := (he.iteratedFDeriv (𝕜:=ℝ) l).eq_of_nhds
      rw [h']
      by_cases hl : l = 0
      · subst l
        simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero]
        exact le_max_right _ _
      · rw [iteratedFDeriv_const_of_ne hl,Pi.zero_apply,norm_zero,mul_zero]
        exact (norm_nonneg y₀).trans (le_max_right _ _)
  · have h : f = fun _ => y₀ := funext fun x => ho (fun hx => hn ⟨x,hx⟩)
    rw [h]
    refine ⟨‖y₀‖,fun x _ => ?_⟩
    by_cases hl : l = 0
    · subst l
      simp [norm_iteratedFDeriv_zero]
    · rw [iteratedFDeriv_const_of_ne hl,Pi.zero_apply,norm_zero,mul_zero]
      positivity

theorem invBall_smooth_at {u : E (m+1)} (hu : u ≠ -pole m) (l : ℕ) :
    ContDiffAt ℝ l invBall u := by
  have h₁ : ContDiffAt ℝ l (fun x : E (m+1) => x + pole m) u :=
    contDiffAt_id.add contDiffAt_const
  have h₂ : ‖u+pole m‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr
    (fun h => hu (eq_neg_of_add_eq_zero_left h)))
  unfold invBall
  have ht : ContDiffAt ℝ l (fun _ : E (m+1) => (2 : ℝ)) u := contDiffAt_const
  have hd : ContDiffAt ℝ l (fun x : E (m+1) => ‖x + pole m‖^2) u := ContDiffAt.norm_sq (𝕜:=ℝ) h₁
  have hd' : ContDiffAt ℝ l (fun x : E (m+1) => (2 : ℝ) / ‖x + pole m‖^2) u := ht.div hd h₂
  exact (hd'.smul h₁).sub contDiffAt_const

theorem pole_ne_neg_pole (m : ℕ) : pole m ≠ -pole m := by
  intro h
  have hh := congrArg height h
  norm_num [height,pole] at hh

theorem invBall_pole (m : ℕ) : invBall (pole m) = 0 := by
  rw [← invBall_zero m,invBall_involutive]

theorem invBall_deriv_pole_lower (m : ℕ) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ v, μ*‖v‖ ≤ ‖fderiv ℝ invBall (pole m) v‖ := by
  have h0 : (0 : E (m+1)) ≠ -pole m := by
    intro he
    have hh := congrArg norm he
    simp [norm_pole] at hh
  have hp := (invBall_smooth_at (pole_ne_neg_pole m) 1).differentiableAt (by norm_num)
  have hz := (invBall_smooth_at h0 1).differentiableAt (by norm_num)
  let A := fderiv ℝ invBall (pole m)
  let B := fderiv ℝ invBall (0 : E (m+1))
  have h := hz.hasFDerivAt
  rw [← invBall_pole m] at h
  have hc := h.comp (pole m) hp.hasFDerivAt
  rw [show @invBall m ∘ invBall = id from funext (invBall_involutive m)] at hc
  have hBA : B.comp A = ContinuousLinearMap.id ℝ (E (m+1)) :=
    by simpa only [invBall_pole,A,B] using hc.unique (hasFDerivAt_id _)
  let C := max 1 ‖B‖
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C⁻¹,inv_pos.mpr hC,fun v => ?_⟩
  rw [inv_mul_eq_div,div_le_iff₀ hC]
  have hv : B (A v) = v := DFunLike.congr_fun hBA v
  change ‖v‖ ≤ ‖A v‖*C
  rw [mul_comm]
  calc
    ‖v‖ = ‖B (A v)‖ := congrArg norm hv.symm
    _ ≤ ‖B‖ * ‖A v‖ := B.le_opNorm _
    _ ≤ C * ‖A v‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

theorem initialFields (m : ℕ) :
    ∃ (F : Fields m) (b : ℝ), 0 < b ∧
      (∀ u ∈ half m, ‖F.P u‖ < 1/4) ∧
      EqOn F.P invBall (Metric.ball (pole m) b) ∧
      Metric.ball (pole m) b ⊆ regular F := by
  let p := pole m
  let h := fun x : E (m+1) => height x • fderiv ℝ invBall x
  let A₀ := fderiv ℝ invBall p
  have hp : p ≠ -p := pole_ne_neg_pole m
  obtain ⟨μ,hμ,hA₀⟩ := invBall_deriv_pole_lower m
  have hh₀ : h p = A₀ := by simp [h,A₀,p,height_pole]
  have hs (l : ℕ) {x : E (m+1)} (hx : x ≠ -p) : ContDiffAt ℝ l h x := by
    exact ((EuclideanSpace.proj (𝕜:=ℝ) (Fin.last m)).contDiff.contDiffAt).smul
      ((invBall_smooth_at hx (l+1)).fderiv_right_succ)
  have hP₀ : ∀ᶠ x in 𝓝 p, ‖invBall x‖ < 1/4 := by
    apply (invBall_smooth_at hp 0).continuousAt.norm.eventually_lt continuousAt_const
    change ‖invBall (pole m)‖ < 1/4
    rw [invBall_pole,norm_zero]
    norm_num
  have hA : ∀ᶠ x in 𝓝 p, ‖h x-A₀‖ < μ/2 := by
    apply ((hs 0 hp).continuousAt.sub continuousAt_const).norm.eventually_lt continuousAt_const
    change ‖h p-A₀‖ < μ/2
    rw [hh₀,sub_self,norm_zero]
    positivity
  have hHalf : ∀ᶠ x in 𝓝 p, x ∈ half m :=
    (isOpen_half m).eventually_mem (by change 0 < height (pole m); rw [height_pole]; norm_num)
  obtain ⟨R,hR,hsub₀⟩ := Metric.mem_nhds_iff.mp (hP₀.and (hA.and hHalf))
  let r := min R (1/2)
  have hr : 0 < r := lt_min hR (by norm_num)
  have hr' : r ≤ 1/2 := min_le_right _ _
  have hsub := (Metric.ball_subset_ball (min_le_left R (1/2))).trans hsub₀
  let β : ContDiffBump p := ⟨r/2,r,by positivity,by linarith⟩
  let P := fun x : E (m+1) => β x • invBall x
  let V := fun x : E (m+1) => β x • (h x-A₀)
  have hβ {x : E (m+1)} (hx : x ∉ Metric.ball p r) : β x = 0 :=
    β.zero_of_le_dist (le_of_not_gt hx)
  have hPo : EqOn P (fun _ => 0) (Metric.ball p r)ᶜ := by
    intro x hx
    simp [P,hβ hx]
  have hVo : EqOn V (fun _ => 0) (Metric.ball p r)ᶜ := by
    intro x hx
    rw [show V x = β x • (h x-A₀) from rfl,hβ hx]
    apply ContinuousLinearMap.ext
    intro v
    change (0:ℝ) • (h x-A₀) v = (0 : E (m+1))
    simp
  have hneg : -p ∉ Metric.closedBall p r := by
    intro hc
    have hdist := Metric.mem_closedBall.mp hc
    have hl := (height_dist (-p) p).trans hdist
    norm_num [p,height,pole] at hl
    linarith
  have hnear := (isOpen_compl_iff.mpr Metric.isClosed_closedBall).eventually_mem hneg
  have hsub' : (Metric.ball p r)ᶜ ⊇ (Metric.closedBall p r)ᶜ :=
    compl_subset_compl.mpr Metric.ball_subset_closedBall
  have hPs : Velocity.Smooth P := by
    intro l
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x = -p
    · subst x
      exact contDiffAt_const.congr_of_eventuallyEq (hnear.mono fun _ hu => hPo (hsub' hu))
    · exact β.contDiff.contDiffAt.smul (invBall_smooth_at hx l)
  have hVs : Velocity.Smooth V := by
    intro l
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x = -p
    · subst x
      exact contDiffAt_const.congr_of_eventuallyEq (hnear.mono fun _ hu => hVo (hsub' hu))
    · exact β.contDiff.contDiffAt.smul ((hs l hx).sub contDiffAt_const)
  have hV : ∀ x, ‖V x‖ ≤ μ/2 := by
    intro x
    by_cases hx : x ∈ Metric.ball p r
    · change ‖β x • (h x-A₀)‖ ≤ μ/2
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg β.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) β.le_one).trans (hsub hx).2.1.le
    · rw [show V x = 0 from hVo hx,norm_zero]
      positivity
  have hConst : scaled (fun _ : E (m+1) => A₀) :=
    scaled_of_const_off_closedBall (fun _ => contDiff_const) p r A₀ (fun _ _ => rfl)
  let F : Fields m := ⟨P,fun x => A₀+V x,
    scaled_of_const_off_closedBall hPs p r 0 (fun _ hx => hPo (hsub' hx)),
    scaled_add hConst (scaled_of_const_off_closedBall hVs p r 0 (fun _ hx => hVo (hsub' hx))),
    ⟨μ/2,by positivity,fun x _ v => lower_perturbation A₀ (V x) hA₀ (hV x) v⟩⟩
  have hP : EqOn F.P invBall (Metric.ball p (r/2)) := by
    intro x hx
    change β x • invBall x = invBall x
    rw [β.one_of_mem_closedBall (Metric.ball_subset_closedBall hx),one_smul]
  refine ⟨F,r/2,by positivity,?_,hP,?_⟩
  · intro x _
    by_cases hx : x ∈ Metric.ball p r
    · change ‖β x • invBall x‖ < 1/4
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg β.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) β.le_one).trans_lt (hsub hx).1
    · change ‖P x‖ < 1/4
      rw [hPo hx,norm_zero]
      norm_num
  · apply interior_maximal _ Metric.isOpen_ball
    intro x hx
    refine ⟨(hsub ((Metric.ball_subset_ball (by linarith)) hx)).2.2,?_⟩
    have hEq : F.P =ᶠ[𝓝 x] invBall := (Metric.isOpen_ball.eventually_mem hx).mono hP
    change height x • fderiv ℝ F.P x = A₀ + β x • (h x-A₀)
    rw [hEq.fderiv_eq (𝕜:=ℝ),β.one_of_mem_closedBall (Metric.ball_subset_closedBall hx),one_smul]
    change h x = A₀ + (h x-A₀)
    abel

end BiLipschitzExtension
end
