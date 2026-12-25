module

public import VertexBlend
public import NormalProjection
public import AxisTube

@[expose] public section

/-! Homogeneous maps `ζ ↦ ‖ζ‖ Ψ(p,ζ/‖ζ‖)` with a smooth compactly supported
profile `Ψ`: two-point comparison with the map with frozen parameters, and the
smooth cutoffs which are used to produce such profiles. -/

noncomputable section
open Set Filter Metric Topology
open scoped RealInnerProductSpace
namespace PL

local notation "∞ₛ" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- A map which is smooth on an open set, cut off inside this set. -/
theorem contDiff_cut {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : WithTop ℕ∞} {κ : E → ℝ} {f : E → F} {U : Set E}
    (hκ : ContDiff ℝ k κ) (hU : IsOpen U) (hs : tsupport κ ⊆ U) (hf : ContDiffOn ℝ k f U) :
    ContDiff ℝ k (fun x => κ x • f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport κ
  · exact hκ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds (hs hx)))
  · have : (fun x => κ x • f x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport κ).isOpen_compl.mem_nhds hx] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz,zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq this

theorem half_cut_zero {a r : ℝ} (ha : 0 < a) (hr : r ≤ a/2) :
    Real.smoothTransition (2*r/a-1) = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    have : 2*r/a ≤ 1 := by rw [div_le_one ha]; linarith
    linarith)

theorem half_cut_one {a r : ℝ} (ha : 0 < a) (hr : a ≤ r) :
    Real.smoothTransition (2*r/a-1) = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have : 2 ≤ 2*r/a := by rw [le_div_iff₀ ha]; linarith
    linarith)

theorem half_cut_smooth (a : ℝ) : ContDiff ℝ ∞ₛ fun r : ℝ => Real.smoothTransition (2*r/a-1) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const a).sub contDiff_const)

/-- A smooth function equal to the inverse from `a` on. -/
theorem exists_inv_cut {a : ℝ} (ha : 0 < a) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ₛ ψ ∧ ∀ h, a ≤ h → ψ h = h⁻¹ := by
  refine ⟨fun h => Real.smoothTransition (2*h/a-1)*h⁻¹,?_,fun h hh => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro h
    by_cases h0 : h = 0
    · have : (fun h : ℝ => Real.smoothTransition (2*h/a-1)*h⁻¹) =ᶠ[𝓝 h] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (show h < a/2 by rw [h0]; positivity)] with z hz
        rw [half_cut_zero ha (le_of_lt hz),zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq this
    · exact (half_cut_smooth a).contDiffAt.mul (contDiffAt_inv ℝ h0)
  · beta_reduce; rw [half_cut_one ha hh,one_mul]

/-- A smooth function equal to the norm outside a ball. -/
theorem exists_smooth_norm (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {c : ℝ} (hc : 0 < c) : ∃ ρ : F → ℝ, ContDiff ℝ ∞ₛ ρ ∧ ∀ w, c ≤ ‖w‖ → ρ w = ‖w‖ := by
  refine ⟨fun w => Real.smoothTransition (2*‖w‖/c-1)*‖w‖,?_,fun w hw => ?_⟩
  · refine contDiff_radial (χ := fun r => Real.smoothTransition (2*r/c-1)*r) (half_pos hc) ?_ ?_
    · intro r hr; rw [half_cut_zero hc hr,zero_mul]
    · exact ((half_cut_smooth c).mul contDiff_id).contDiffOn
  · beta_reduce; rw [half_cut_one hc hw,one_mul]

section Freeze
variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Constants of a smooth compactly supported profile. -/
structure Profile (Ψ : P × E → F) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bound : ∀ a, ‖Ψ a‖ ≤ C
  lip : ∀ a b, ‖Ψ a-Ψ b‖ ≤ C*‖a-b‖
  mixed : ∀ p p₀ ω ω', ‖(Ψ (p,ω)-Ψ (p₀,ω))-(Ψ (p,ω')-Ψ (p₀,ω'))‖ ≤ C*‖p-p₀‖*‖ω-ω'‖

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] in
theorem Profile.mono {Ψ : P × E → F} {C C' : ℝ} (h : Profile Ψ C) (hC : C ≤ C') : Profile Ψ C' where
  nonneg := h.nonneg.trans hC
  bound := fun a => (h.bound a).trans hC
  lip := fun a b => (h.lip a b).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  mixed := fun p p₀ ω ω' => (h.mixed p p₀ ω ω').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (norm_nonneg _)) (norm_nonneg _))

theorem exists_profile {Ψ : P × E → F} (h : ContDiff ℝ ∞ₛ Ψ) (hc : HasCompactSupport Ψ) :
    ∃ C, Profile Ψ C := by
  obtain ⟨C₀,h0⟩ := hc.exists_bound_of_continuous h.continuous
  obtain ⟨C₁,h1⟩ := h.lipschitzWith_of_hasCompactSupport hc (by simp)
  have hd : ContDiff ℝ ∞ₛ (fderiv ℝ Ψ) := h.fderiv_right (by simp)
  obtain ⟨C₂,h2⟩ := hd.lipschitzWith_of_hasCompactSupport (hc.fderiv ℝ) (by simp)
  have h3 (p p₀ : P) (ω ω' : E) :
      ‖(Ψ (p,ω)-Ψ (p₀,ω))-(Ψ (p,ω')-Ψ (p₀,ω'))‖ ≤ C₂*‖p-p₀‖*‖ω-ω'‖ := by
    have hp (q : P) (ω : E) : HasFDerivAt (fun ω => Ψ (q,ω))
        ((fderiv ℝ Ψ (q,ω)).comp (ContinuousLinearMap.inr ℝ P E)) ω :=
      ((h.differentiable (by simp)) (q,ω)).hasFDerivAt.comp ω (hasFDerivAt_prodMk_right q ω)
    have hn (ω : E) : ‖(fderiv ℝ Ψ (p,ω)).comp (ContinuousLinearMap.inr ℝ P E)-
        (fderiv ℝ Ψ (p₀,ω)).comp (ContinuousLinearMap.inr ℝ P E)‖ ≤ C₂*‖p-p₀‖ := by
      rw [← ContinuousLinearMap.sub_comp]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have e1 := h2.dist_le_mul (p,ω) (p₀,ω)
      rw [dist_eq_norm,dist_eq_norm,Prod.mk_sub_mk,sub_self,Prod.norm_mk,norm_zero,
        max_eq_left (norm_nonneg _)] at e1
      calc _ ≤ (C₂*‖p-p₀‖)*1 := mul_le_mul e1 (ContinuousLinearMap.norm_inr_le_one ℝ P E)
            (norm_nonneg _) (by positivity)
        _ = _ := mul_one _
    exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
      (f := fun ω => Ψ (p,ω)-Ψ (p₀,ω))
      (fun w _ => ((hp p w).sub (hp p₀ w)).hasFDerivWithinAt) (fun w _ => hn w)
      (mem_univ ω') (mem_univ ω)
  have hC₁ : (0:ℝ) ≤ C₁ := C₁.2
  have hC₂ : (0:ℝ) ≤ C₂ := C₂.2
  have hC₀ : 0 ≤ C₀ := (norm_nonneg _).trans (h0 0)
  refine ⟨C₀+C₁+C₂,by positivity,fun a => (h0 a).trans (by linarith),fun a b => ?_,
    fun p p₀ ω ω' => (h3 p p₀ ω ω').trans ?_⟩
  · have := h1.dist_le_mul a b
    rw [dist_eq_norm,dist_eq_norm] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      (norm_nonneg _)

end Freeze

section Cone
variable {P E F : Type*} [NormedAddCommGroup P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Direction of a vector; zero for the zero vector. -/
def dirOf (ζ : E) : E := ‖ζ‖⁻¹ • ζ

theorem smul_dirOf (ζ : E) : ‖ζ‖ • dirOf ζ = ζ := by
  unfold dirOf
  by_cases h : ζ = 0
  · rw [h,norm_zero,zero_smul]
  · rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]

theorem dirOf_norm {ζ : E} (h : ζ ≠ 0) : ‖dirOf ζ‖ = 1 := by
  unfold dirOf
  rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem dirOf_norm_le (ζ : E) : ‖dirOf ζ‖ ≤ 1 := by
  by_cases h : ζ = 0
  · rw [h]; unfold dirOf; rw [smul_zero,norm_zero]; exact zero_le_one
  · exact (dirOf_norm h).le

theorem dirOf_smul {c : ℝ} (hc : 0 < c) (ζ : E) : dirOf (c • ζ) = dirOf ζ := by
  unfold dirOf
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,smul_smul,mul_inv,mul_right_comm,
    inv_mul_cancel₀ hc.ne',one_mul]

theorem dirOf_scaled (ζ ζ' : E) : ‖ζ'‖*‖dirOf ζ-dirOf ζ'‖ ≤ 2*‖ζ-ζ'‖ := by
  have e : ‖ζ'‖ • (dirOf ζ-dirOf ζ') = (‖ζ'‖-‖ζ‖) • dirOf ζ+(ζ-ζ') := by
    rw [smul_sub,sub_smul,smul_dirOf ζ,smul_dirOf ζ']; abel
  have h1 : ‖ζ'‖*‖dirOf ζ-dirOf ζ'‖ = ‖‖ζ'‖ • (dirOf ζ-dirOf ζ')‖ := by
    rw [norm_smul,norm_norm]
  rw [h1,e]
  refine (norm_add_le _ _).trans ?_
  have h2 : ‖(‖ζ'‖-‖ζ‖) • dirOf ζ‖ ≤ ‖ζ-ζ'‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) (dirOf_norm_le ζ)).trans (abs_norm_sub_norm_le _ _)
  linarith

/-- A homogeneous map with bounded Lipschitz profile is Lipschitz. -/
theorem cone_lip {g : E → F} {C : ℝ} {ζ ζ' : E} (h1 : ‖g (dirOf ζ)‖ ≤ C)
    (h2 : ‖g (dirOf ζ)-g (dirOf ζ')‖ ≤ C*‖dirOf ζ-dirOf ζ'‖) (hC : 0 ≤ C) :
    ‖‖ζ‖ • g (dirOf ζ)-‖ζ'‖ • g (dirOf ζ')‖ ≤ 3*C*‖ζ-ζ'‖ := by
  have e : ‖ζ‖ • g (dirOf ζ)-‖ζ'‖ • g (dirOf ζ') =
      (‖ζ‖-‖ζ'‖) • g (dirOf ζ)+‖ζ'‖ • (g (dirOf ζ)-g (dirOf ζ')) := by module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have a1 : ‖(‖ζ‖-‖ζ'‖) • g (dirOf ζ)‖ ≤ ‖ζ-ζ'‖*C := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (abs_norm_sub_norm_le _ _) h1 (norm_nonneg _) (norm_nonneg _)
  have a2 : ‖‖ζ'‖ • (g (dirOf ζ)-g (dirOf ζ'))‖ ≤ C*(2*‖ζ-ζ'‖) := by
    rw [norm_smul,norm_norm]
    calc _ ≤ ‖ζ'‖*(C*‖dirOf ζ-dirOf ζ'‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = C*(‖ζ'‖*‖dirOf ζ-dirOf ζ'‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (dirOf_scaled _ _) hC
  linarith

/-- Value of the homogeneous map with profile `Ψ` and parameter `p`. -/
def coneVal (Ψ : P × E → F) (p : P) (ζ : E) : F := ‖ζ‖ • Ψ (p,dirOf ζ)

theorem coneVal_zero (Ψ : P × E → F) (p : P) : coneVal Ψ p 0 = 0 := by
  unfold coneVal; rw [norm_zero,zero_smul]

variable [NormedSpace ℝ P]

theorem coneVal_norm_le {Ψ : P × E → F} {C : ℝ} (h : Profile Ψ C) (p : P) (ζ : E) :
    ‖coneVal Ψ p ζ‖ ≤ C*‖ζ‖ := by
  unfold coneVal
  rw [norm_smul,norm_norm,mul_comm]
  exact mul_le_mul_of_nonneg_right (h.bound _) (norm_nonneg _)

theorem coneVal_param {Ψ : P × E → F} {C : ℝ} (h : Profile Ψ C) (p p' : P) (ζ : E) :
    ‖coneVal Ψ p ζ-coneVal Ψ p' ζ‖ ≤ C*(‖ζ‖*‖p-p'‖) := by
  unfold coneVal
  rw [← smul_sub,norm_smul,norm_norm]
  have := h.lip (p,dirOf ζ) (p',dirOf ζ)
  rw [Prod.mk_sub_mk,sub_self,Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _)] at this
  calc _ ≤ ‖ζ‖*(C*‖p-p'‖) := mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = _ := by ring

/-- Two-point comparison with the map with frozen parameter `p₀`. -/
theorem coneVal_freeze {Ψ : P × E → F} {C : ℝ} (h : Profile Ψ C) (p p' p₀ : P) (ζ ζ' : E) :
    ‖(coneVal Ψ p ζ-coneVal Ψ p' ζ')-(coneVal Ψ p₀ ζ-coneVal Ψ p₀ ζ')‖ ≤
      C*(3*‖p-p₀‖*‖ζ-ζ'‖+‖ζ'‖*‖p-p'‖) := by
  have hC := h.nonneg
  let g : E → F := fun ω => Ψ (p,ω)-Ψ (p₀,ω)
  have e : (coneVal Ψ p ζ-coneVal Ψ p' ζ')-(coneVal Ψ p₀ ζ-coneVal Ψ p₀ ζ') =
      (‖ζ‖ • g (dirOf ζ)-‖ζ'‖ • g (dirOf ζ'))+(coneVal Ψ p ζ'-coneVal Ψ p' ζ') := by
    simp only [g,coneVal]; module
  rw [e]
  have a1 : ‖g (dirOf ζ)‖ ≤ C*‖p-p₀‖ := by
    have := h.lip (p,dirOf ζ) (p₀,dirOf ζ)
    rwa [Prod.mk_sub_mk,sub_self,Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _)] at this
  have a2 := cone_lip (g := g) (ζ := ζ) (ζ' := ζ') a1 (h.mixed p p₀ _ _) (by positivity)
  refine (norm_add_le _ _).trans ?_
  have a3 := coneVal_param h p p' ζ'
  calc _ ≤ 3*(C*‖p-p₀‖)*‖ζ-ζ'‖+C*(‖ζ'‖*‖p-p'‖) := add_le_add a2 a3
    _ = _ := by ring

end Cone
end PL
