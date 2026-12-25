module

public import SecantAlgebra

@[expose] public section

/-! The secant criterion (30)-(32) for two joined points whose exterior
arguments lie in two different charts.

Only the contact components of the source displacement occur. The distance by
which the secants are normalized is a parameter, so that no common Euclidean
chart of the two sources is needed. -/

noncomputable section
open Set Filter Topology Metric
open scoped BigOperators RealInnerProductSpace
namespace PL

section Core
variable {F T : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  {ι : Type*} [Fintype ι]

set_option maxHeartbeats 1000000 in
/-- Two sequences of joins over one limiting exterior point with the contact
directions `α` do not have equal images. `Y`, `Z` are the exterior values, `a`
is the contact component of the displacement of the exterior points, `e₀` the
difference of the squared distances to the limiting point, `d` the scale. -/
theorem secant_core (V : T →ₗᵢ[ℝ] F) (D : T →ₗ[ℝ] F) (α : ι → T) (ell : T →ₗ[ℝ] ℝ)
    (hell : ∀ i, ell (α i) = 1) (Y₀ : F)
    (hdef : ∀ z, ‖z‖^2-‖D z‖^2 ≤ (1/4)^2*‖z‖^2) (hlt : ∀ z, z ≠ 0 → ‖D z‖ < ‖z‖)
    (hslope : ∀ z, ‖V z-D z‖^2 ≤ (1/4)^2*(‖z‖^2-‖D z‖^2))
    (Y Z : ℕ → F) (a : ℕ → T) (e₀ r s : ℕ → ℝ) (w v cY cZ : ℕ → ι → ℝ) (d : ℕ → ℝ) (C : ℝ)
    (hY : Tendsto Y atTop (𝓝 Y₀)) (hZ : Tendsto Z atTop (𝓝 Y₀))
    (hr : ∀ j, 0 < r j) (hw : ∀ j i, 0 ≤ w j i) (hv : ∀ j i, 0 ≤ v j i)
    (hsw : ∀ j, r j+∑ i,w j i = 1) (hsv : ∀ j, s j+∑ i,v j i = 1)
    (heq : ∀ j, r j • Y j+∑ i,w j i • (Y₀+V (α i)) = s j • Z j+∑ i,v j i • (Y₀+V (α i)))
    (hcY : ∀ j i, cY j i ≤ 0) (hcZ : ∀ j i, cZ j i ≤ 0)
    (hwY : ∀ j i, w j i*cY j i = 0) (hvZ : ∀ j i, v j i*cZ j i = 0)
    (hc : ∀ j i, cY j i-cZ j i =
      ‖Y j-Y₀‖^2-‖Z j-Y₀‖^2-e₀ j-2*⟪V (α i),Y j-Z j⟫+2*⟪α i,a j⟫)
    (hd0 : ∀ j, 0 ≤ d j) (hdY : ∀ j, ‖Y j-Z j‖ ≤ C*d j) (hda : ∀ j, ‖a j‖ ≤ C*d j)
    (hde : Tendsto (fun j => (d j)⁻¹*e₀ j) atTop (𝓝 0))
    (hne : ∀ j, d j = 0 → r j = s j → ∑ i,(v j i-w j i) • α i = 0 → False)
    (hsec : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (a₀ : T) (u : F),
      Tendsto (fun j => (d (φ j))⁻¹ • a (φ j)) atTop (𝓝 a₀) →
      Tendsto (fun j => (d (φ j))⁻¹ • (Y (φ j)-Z (φ j))) atTop (𝓝 u) →
      (∀ j, 0 < d (φ j)) →
      u ≠ 0 ∧ ∀ z t, |⟪D z,u-D a₀⟫| ≤ Real.sqrt (‖z‖^2-‖D z‖^2)*((1/4)*‖u-D t‖)) : False := by
  classical
  let μ (j : ℕ) (i : ι) : ℝ := (r j)⁻¹*(v j i-w j i)
  let b (j : ℕ) : T := ∑ i,μ j i • α i
  let ν (j : ℕ) : ℝ := ell (b j)
  let ΔU (j : ℕ) : F := Y j-Z j
  have hν (j) : ν j = 1-s j/r j := by
    have h1 : ν j = ∑ i,μ j i := by
      simp only [ν,b,map_sum,map_smul,smul_eq_mul,hell,mul_one]
    rw [h1]
    simp only [μ]
    rw [← Finset.mul_sum,Finset.sum_sub_distrib]
    have h2 := hsw j; have h3 := hsv j
    have hr' := (hr j).ne'
    field_simp
    linarith
  -- the image equation (30)
  have h30 (j) : ΔU j = V (b j)-ν j • (Z j-Y₀) := by
    have hr' := (hr j).ne'
    have hVb : r j • V (b j) = ∑ i,v j i • (Y₀+V (α i))-∑ i,w j i • (Y₀+V (α i))-
        (r j-s j) • Y₀ := by
      simp only [b,map_sum,map_smul,Finset.smul_sum]
      have h1 : ∀ i, r j • μ j i • V (α i) = (v j i • (Y₀+V (α i))-w j i • (Y₀+V (α i)))-
          (v j i-w j i) • Y₀ := by
        intro i
        rw [smul_smul]
        simp only [μ]
        rw [mul_inv_cancel_left₀ hr']
        module
      rw [Finset.sum_congr rfl fun i _ => h1 i,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
        ← Finset.sum_smul,Finset.sum_sub_distrib]
      have h2 : ∑ i,v j i-∑ i,w j i = r j-s j := by linarith [hsw j,hsv j]
      rw [h2]
    have h3 : ∑ i,v j i • (Y₀+V (α i))-∑ i,w j i • (Y₀+V (α i)) = r j • Y j-s j • Z j := by
      rw [sub_eq_sub_iff_add_eq_add,add_comm,← heq j,add_comm]
    rw [h3] at hVb
    have h4 := congrArg (fun x => (r j)⁻¹ • x) hVb
    simp only [smul_sub,smul_smul,inv_mul_cancel₀ hr',one_smul] at h4
    rw [h4,hν]
    have e1 : (r j)⁻¹*s j = s j/r j := by rw [div_eq_inv_mul]
    have e2 : (r j)⁻¹*(r j-s j) = 1-s j/r j := by field_simp
    rw [e1,e2]
    simp only [ΔU]
    module
  -- the mark displacement is controlled by the exterior secant
  obtain ⟨Cl,hCl,hCl'⟩ : ∃ C > 0, ∀ z, |ell z| ≤ C*‖z‖ := by
    refine ⟨‖ell.toContinuousLinearMap‖+1,by positivity,fun z => ?_⟩
    have := ell.toContinuousLinearMap.le_opNorm z
    simp only [LinearMap.coe_toContinuousLinearMap',Real.norm_eq_abs] at this
    nlinarith [norm_nonneg z]
  have hsm : ∀ᶠ j in atTop, ‖Z j-Y₀‖ < 1/(2*Cl) := by
    have := (hZ.sub_const Y₀).norm
    rw [sub_self,norm_zero] at this
    exact this.eventually_lt_const (by positivity)
  have hbU : ∀ᶠ j in atTop, ‖b j‖ ≤ 2*‖ΔU j‖ := by
    filter_upwards [hsm] with j hs
    have h1 : V (b j) = ΔU j+ν j • (Z j-Y₀) := by rw [h30]; abel
    have h2 : ‖b j‖ ≤ ‖ΔU j‖+|ν j| * ‖Z j-Y₀‖ := by
      rw [← V.norm_map,h1]
      exact (norm_add_le _ _).trans (by rw [norm_smul,Real.norm_eq_abs])
    have h3 : |ν j| * ‖Z j-Y₀‖ ≤ Cl*‖b j‖*(1/(2*Cl)) :=
      mul_le_mul (hCl' _) hs.le (norm_nonneg _) (by positivity)
    have h4 : Cl*‖b j‖*(1/(2*Cl)) = ‖b j‖/2 := by field_simp
    linarith
  -- the scale is positive
  have hδ : ∀ᶠ j in atTop, 0 < d j := by
    filter_upwards [hbU] with j h1
    refine lt_of_le_of_ne (hd0 j) (Ne.symm fun h0 => ?_)
    have hU0 : ΔU j = 0 := by
      have := hdY j
      rw [h0,mul_zero] at this
      exact norm_le_zero_iff.mp this
    have hb0 : b j = 0 := by
      rw [hU0,norm_zero,mul_zero] at h1
      exact norm_le_zero_iff.mp h1
    have hr' := (hr j).ne'
    refine hne j h0 ?_ ?_
    · have h2 := hν j
      have : ν j = 0 := by simp only [ν,hb0,map_zero]
      rw [this] at h2
      field_simp at h2
      linarith
    · have h2 := congrArg (fun x => r j • x) hb0
      simp only [b,Finset.smul_sum,smul_zero] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
      simp only [μ]
      rw [mul_inv_cancel_left₀ hr']
  -- complementarity (31)
  let e (j : ℕ) : ℝ := ⟪Y j-Z j,(Y j-Y₀)+(Z j-Y₀)⟫-e₀ j
  have he (j) : ‖Y j-Y₀‖^2-‖Z j-Y₀‖^2-e₀ j = e j := by
    have h1 : Y j-Z j = (Y j-Y₀)-(Z j-Y₀) := by abel
    simp only [e]
    rw [h1]
    generalize Y j-Y₀ = A
    generalize Z j-Y₀ = B
    rw [inner_add_right,inner_sub_left,inner_sub_left,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,real_inner_comm A B]
    ring
  have h31 (j) : ν j*e j-2*⟪V (b j),ΔU j⟫+2*⟪b j,a j⟫ ≤ 0 := by
    have hterm (i) : μ j i*(cY j i-cZ j i) ≤ 0 := by
      have hr' := inv_pos.mpr (hr j)
      have h1 := mul_nonpos_of_nonneg_of_nonpos (hv j i) (hcY j i)
      have h2 := mul_nonpos_of_nonneg_of_nonpos (hw j i) (hcZ j i)
      have h3 : μ j i*(cY j i-cZ j i) = (r j)⁻¹*(v j i*cY j i+w j i*cZ j i) := by
        simp only [μ]
        linear_combination (-(r j)⁻¹)*hwY j i-(r j)⁻¹*hvZ j i
      rw [h3]
      exact mul_nonpos_of_nonneg_of_nonpos hr'.le (by linarith)
    have hs := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hterm i
    have h1 : ν j*e j-2*⟪V (b j),ΔU j⟫+2*⟪b j,a j⟫ = ∑ i,μ j i*(cY j i-cZ j i) := by
      simp only [ν,b,ΔU,map_sum,map_smul,sum_inner,inner_smul_left,conj_trivial,smul_eq_mul,
        Finset.sum_mul,Finset.mul_sum]
      rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc,he,hell]; ring
    rw [h1]; exact hs
  -- normalized limits
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (hbU.and hδ)
  have hC : 0 ≤ C := by
    have h1 := (norm_nonneg _).trans (hdY N₀)
    exact nonneg_of_mul_nonneg_left h1 (hN₀ N₀ le_rfl).2
  let z (j : ℕ) : T × F × T :=
    ((d (j+N₀))⁻¹ • a (j+N₀),(d (j+N₀))⁻¹ • ΔU (j+N₀),(d (j+N₀))⁻¹ • b (j+N₀))
  have hz (j) : z j ∈ closedBall (0:T) C ×ˢ closedBall (0:F) C ×ˢ closedBall (0:T) (2*C) := by
    have hp := (hN₀ (j+N₀) (Nat.le_add_left _ _)).2
    have hb := (hN₀ (j+N₀) (Nat.le_add_left _ _)).1
    have hl : ‖ΔU (j+N₀)‖ ≤ C*d (j+N₀) := hdY _
    have ha := hda (j+N₀)
    refine ⟨?_,?_,?_⟩ <;> simp only [z,mem_closedBall_zero_iff,norm_smul,norm_inv,
      Real.norm_of_nonneg hp.le] <;> rw [inv_mul_le_iff₀ hp] <;> linarith
  obtain ⟨⟨h,u,β⟩,_,ψ,hψ,hlim⟩ := ((isCompact_closedBall (0:T) C).prod
    ((isCompact_closedBall (0:F) C).prod (isCompact_closedBall (0:T) (2*C)))).tendsto_subseq hz
  let φ (j : ℕ) := ψ j+N₀
  have hφ : StrictMono φ := fun a b hab => Nat.add_lt_add_right (hψ hab) _
  have hφ' := hφ.tendsto_atTop
  have hp (j) : 0 < d (φ j) := (hN₀ _ (Nat.le_add_left _ _)).2
  have hh : Tendsto (fun j => (d (φ j))⁻¹ • a (φ j)) atTop (𝓝 h) :=
    (continuous_fst.tendsto (h,u,β)).comp hlim
  have hu : Tendsto (fun j => (d (φ j))⁻¹ • ΔU (φ j)) atTop (𝓝 u) :=
    ((continuous_fst.comp continuous_snd).tendsto (h,u,β)).comp hlim
  have hβ : Tendsto (fun j => (d (φ j))⁻¹ • b (φ j)) atTop (𝓝 β) :=
    ((continuous_snd.comp continuous_snd).tendsto (h,u,β)).comp hlim
  have hellc : Continuous ell := ell.continuous_of_finiteDimensional
  have hνlim : Tendsto (fun j => (d (φ j))⁻¹*ν (φ j)) atTop (𝓝 (ell β)) := by
    refine ((hellc.tendsto β).comp hβ).congr fun j => ?_
    simp only [Function.comp_apply,map_smul,smul_eq_mul,ν]
  have huV : u = V β := by
    have h1 : Tendsto (fun j => V ((d (φ j))⁻¹ • b (φ j))-
        ((d (φ j))⁻¹*ν (φ j)) • (Z (φ j)-Y₀)) atTop (𝓝 (V β-ell β • (Y₀-Y₀))) :=
      ((V.continuous.tendsto β).comp hβ).sub (hνlim.smul ((hZ.comp hφ').sub_const Y₀))
    rw [sub_self,smul_zero,sub_zero] at h1
    refine tendsto_nhds_unique hu (h1.congr fun j => ?_)
    rw [h30,map_smul]
    module
  have helim : Tendsto (fun j => (d (φ j))⁻¹*e (φ j)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => (Y (φ j)-Y₀)+(Z (φ j)-Y₀)) atTop (𝓝 0) := by
      have := ((hY.comp hφ').sub_const Y₀).add ((hZ.comp hφ').sub_const Y₀)
      rwa [sub_self,add_zero] at this
    have h3 := (Filter.Tendsto.inner (𝕜 := ℝ) hu h1).sub (hde.comp hφ')
    rw [inner_zero_right,sub_zero] at h3
    refine h3.congr fun j => ?_
    simp only [e,ΔU,inner_smul_left,conj_trivial,Function.comp_apply]
    ring
  have hcomp : ⟪β,h⟫ ≤ ‖β‖^2 := by
    have h1 := ((hνlim.mul helim).sub ((Filter.Tendsto.inner (𝕜 := ℝ)
      ((V.continuous.tendsto β).comp hβ) hu).const_mul 2)).add
      ((Filter.Tendsto.inner (𝕜 := ℝ) hβ hh).const_mul 2)
    have h2 := le_of_tendsto h1 (Eventually.of_forall fun j => by
      have hp' := inv_pos.mpr (hp j)
      have h3 := h31 (φ j)
      have h4 : (d (φ j))⁻¹*ν (φ j)*((d (φ j))⁻¹*e (φ j))-
          2*⟪(V ∘ fun j => (d (φ j))⁻¹ • b (φ j)) j,(d (φ j))⁻¹ • ΔU (φ j)⟫+
          2*⟪(d (φ j))⁻¹ • b (φ j),(d (φ j))⁻¹ • a (φ j)⟫ =
          (d (φ j))⁻¹*(d (φ j))⁻¹*
            (ν (φ j)*e (φ j)-2*⟪V (b (φ j)),ΔU (φ j)⟫+2*⟪b (φ j),a (φ j)⟫) := by
        simp only [Function.comp_apply,map_smul,inner_smul_left,inner_smul_right,conj_trivial]
        ring
      rw [h4]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h3)
    rw [mul_zero,huV,real_inner_self_eq_norm_sq,V.norm_map] at h2
    linarith
  obtain ⟨hu0,hcross⟩ := hsec φ hφ h u hh hu hp
  have hβ0 := limit_secant_algebra V D h β (u-D h) hdef hlt (hslope β)
    (fun z t => by
      have := hcross z (h+t)
      rwa [map_add,← sub_sub] at this)
    (by rw [← huV]; abel) hcomp
  exact hu0 (by rw [huV,hβ0,map_zero])

end Core
end PL
