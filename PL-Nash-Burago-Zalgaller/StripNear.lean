module

public import StripParams
public import StripContact

@[expose] public section

/-! Strictness of the derivative of the blended map in the layer, and its
distance to a fixed isometry. -/

noncomputable section
open Set Metric Topology Filter MeasureTheory
open scoped BigOperators RealInnerProductSpace Classical
namespace PL

namespace RandomIsom
variable {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {n N : ℕ}
  {A : Ω → (PL.𝔼 n →L[ℝ] PL.𝔼 N)} (h : RandomIsom ℙ A)
  {Z : Ω → PL.𝔼 n} (hZ : AEStronglyMeasurable Z ℙ) (hZ1 : ∀ᵐ ω ∂ℙ, ‖Z ω‖ ≤ 1)
include h hZ hZ1

/-- If all the slopes are close to one isometry then so is the blended slope. -/
theorem layer_near (J₀ : PL.𝔼 n →ₗᵢ[ℝ] PL.𝔼 N) {lam s χ ω₀ b zr : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hA : ∀ᵐ ω ∂ℙ, ∀ v, ‖A ω v-J₀ v‖ ≤ lam*‖v‖) {z z' : PL.𝔼 n} {g w : PL.𝔼 N}
    (hz : ‖z'-z‖ ≤ s*‖z‖) (hg : ‖g-J₀ z‖ ≤ (lam+s)*‖z‖) (hb0 : 0 ≤ b) (hb : b ≤ s) (hω0 : 0 ≤ ω₀)
    (hω : ω₀ ≤ s) (hzr : |zr| ≤ ‖z‖) (hw : ‖w‖ ≤ s) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) :
    ‖layerD ℙ A Z χ ω₀ b zr z' g w-J₀ z‖ ≤ (lam+9*s)*‖z‖ := by
  have hz0 := norm_nonneg z
  have hsz : 0 ≤ s*‖z‖ := by positivity
  set a := ∫ ω, A ω z' ∂ℙ with ha
  set c := ∫ ω, A ω (Z ω) ∂ℙ
  have hc : ‖c‖ ≤ 1 := h.cross_norm_le hZ hZ1
  have hz' : ‖z'‖ ≤ ‖z‖+s*‖z‖ := by
    have e : z' = z+(z'-z) := by abel
    rw [e]; exact (norm_add_le _ _).trans (by linarith)
  have h1 : ‖a-J₀ z'‖ ≤ lam*‖z'‖ := by
    have e : a-J₀ z' = ∫ ω, (A ω z'-J₀ z') ∂ℙ := by
      rw [integral_sub (h.integrable_apply z') (integrable_const _)]; simp [ha]
    rw [e]
    simpa using norm_integral_le_of_norm_le_const (μ := ℙ) (hA.mono fun ω hω => hω z')
  have h1' : lam*‖z'‖ ≤ lam*‖z‖+s*‖z‖ := by
    have e1 := mul_le_mul_of_nonneg_left hz' hlam0
    have e2 : lam*(s*‖z‖) ≤ s*‖z‖ := mul_le_of_le_one_left hsz hlam1
    linarith
  have h2 : ‖J₀ z'-J₀ z‖ ≤ s*‖z‖ := by rw [← map_sub,J₀.norm_map]; exact hz
  have h3 : ‖(b*zr) • c‖ ≤ s*‖z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hb0]
    exact (mul_le_of_le_one_right (by positivity) hc).trans (mul_le_mul hb hzr (abs_nonneg _) hs0)
  have h4 : ‖a‖ ≤ 2*‖z‖ := by
    have e1 := h.mean_norm_le z'
    have e2 : s*‖z‖ ≤ ‖z‖ := mul_le_of_le_one_left hz0 hs1
    linarith
  have h5 : ‖ω₀ • (a+(b*zr) • c)‖ ≤ 3*(s*‖z‖) := by
    rw [norm_smul,Real.norm_of_nonneg hω0]
    have e1 : ‖a+(b*zr) • c‖ ≤ 3*‖z‖ := by
      have e2 : s*‖z‖ ≤ ‖z‖ := mul_le_of_le_one_left hz0 hs1
      exact (norm_add_le _ _).trans (by linarith)
    have := mul_le_mul hω e1 (norm_nonneg _) hs0
    linarith
  have h6 : ‖zr • w‖ ≤ s*‖z‖ := by
    rw [norm_smul,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul hw hzr (abs_nonneg _) hs0
  have e : layerD ℙ A Z χ ω₀ b zr z' g w-J₀ z =
      (1-χ) • (((a-J₀ z')+(J₀ z'-J₀ z))+(b*zr) • c-ω₀ • (a+(b*zr) • c))+χ • (g-J₀ z)+zr • w := by
    change ((1-χ) • ((1-ω₀) • (a+(b*zr) • c))+χ • g+zr • w)-J₀ z = _
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h7 := norm_add_le ((1-χ) • (((a-J₀ z')+(J₀ z'-J₀ z))+(b*zr) • c-ω₀ • (a+(b*zr) • c)))
    (χ • (g-J₀ z))
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hχ0,Real.norm_of_nonneg (by linarith : 0 ≤ 1-χ)] at h7
  have h8 : ‖((a-J₀ z')+(J₀ z'-J₀ z))+(b*zr) • c-ω₀ • (a+(b*zr) • c)‖ ≤ lam*‖z‖+6*(s*‖z‖) := by
    have q1 := norm_sub_le (((a-J₀ z')+(J₀ z'-J₀ z))+(b*zr) • c) (ω₀ • (a+(b*zr) • c))
    have q2 := norm_add_le ((a-J₀ z')+(J₀ z'-J₀ z)) ((b*zr) • c)
    have q3 := norm_add_le (a-J₀ z') (J₀ z'-J₀ z)
    linarith
  have h9 := mul_le_mul_of_nonneg_left h8 (by linarith : 0 ≤ 1-χ)
  have h10 := mul_le_mul_of_nonneg_left hg hχ0
  have h11 : 0 ≤ χ*(s*‖z‖) := by positivity
  linarith

end RandomIsom

namespace ContactCenter
variable {n N : ℕ} {ι : Type} [Fintype ι] {Z : ContactCenter n N ι}

theorem Scale.shrink {κ ρ ρ' ρ₁ L θ : ℝ} (h : Z.Scale κ ρ ρ₁ L θ) (h1 : θ < ρ') :
    Z.Scale κ ρ' ρ₁ L θ := { h with θ_lt := h1 }

theorem StepLocal.shrink {κ ρ ρ' ρ₁ θ c₀ : ℝ} {U P : PL.𝔼 n → PL.𝔼 N}
    (h : Z.StepLocal κ ρ ρ₁ θ c₀ U P) (h1 : ρ' ≤ ρ) : Z.StepLocal κ ρ' ρ₁ θ c₀ U P :=
  { h with inv := fun s hs y w τ hτ hy hyw =>
      h.inv s hs y w τ hτ (ball_subset_ball h1 hy) (ball_subset_ball h1 hyw) }

variable {S : StripStep n} {U P G : PL.𝔼 n → PL.𝔼 N}
  {κ ρ ρ₁ L θ c₀ Cχ ε : ℝ} {W : PL.𝔼 n}

namespace BlendAt
variable (h : Z.BlendAt S U P G κ ρ ρ₁ L θ c₀ ε W) (k : Kernel n)
include h

theorem randomIsom : RandomIsom (k.mixLaw S.β) (Kernel.slope P U (S.ctr W) (S.b*S.r W)) := by
  have hμ := h.μ_pos
  refine k.slope_isom _ hμ ?_ ?_
  · filter_upwards [h.loc.isoP] with Y hY hYb using hY (h.ball' (ball_subset_closedBall hYb))
  · filter_upwards [h.loc.isoU] with Y hY hYb using hY (h.ball' (ball_subset_closedBall hYb))

/-- The random slopes inherit every almost sure property of both maps. -/
theorem slope_ae {p : (PL.𝔼 n →L[ℝ] PL.𝔼 N) → Prop}
    (hU : ∀ᵐ Y, Y ∈ Metric.ball Z.t₀ ρ₁ → p (fderiv ℝ U Y))
    (hP : ∀ᵐ Y, Y ∈ Metric.ball Z.t₀ ρ₁ → p (fderiv ℝ P Y)) :
    ∀ᵐ ω ∂k.mixLaw S.β, p (Kernel.slope P U (S.ctr W) (S.b*S.r W) ω) := by
  have hμ := h.μ_pos
  have hb (z : PL.𝔼 n) (hz : ‖z‖ < 1) : S.ctr W+(S.b*S.r W) • z ∈ Metric.ball Z.t₀ ρ₁ := by
    refine h.ball' ?_
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hμ.le]
    nlinarith
  refine k.mix_ae fun b => ?_
  cases b
  · filter_upwards [k.law_ball,k.ae_shift hP (S.ctr W) hμ] with z h1 h2
    simpa [Kernel.slope] using h2 (hb z h1)
  · filter_upwards [k.law_ball,k.ae_shift hU (S.ctr W) hμ] with z h1 h2
    simpa [Kernel.slope] using h2 (hb z h1)

omit h in
theorem ball_ae (β : ℝ) : ∀ᵐ ω ∂k.mixLaw β, ‖ω.1‖ ≤ 1 := k.mix_ae fun b => by
  filter_upwards [k.law_ball] with x hx using hx.le

/-- The value of the blended map near the centre. -/
theorem map_value (hG : ‖G (S.ctr W)-Z.z₀‖ ≤ θ) (hω : S.ω₀*L ≤ θ) :
    ‖S.map k P U G W-Z.z₀‖ ≤ 5*θ := by
  have hθ := h.scale.θ_pos
  have hr := h.rad
  have h1 := k.avg_sub_le h.loc.lipP (S.ctr W) h.μ_pos.le
  have h2 := k.avg_sub_le h.loc.lipU (S.ctr W) h.μ_pos.le
  have h3 := value_P h.scale h.loc h.mem
  have h4 := value_U h.scale h.loc h.mem
  have h5 := h.blend_norm k
  have hχ0 := S.χ_nonneg (S.r W)
  have hχ1 := S.χ_le (S.r W)
  set μ := S.b*S.r W
  set X := S.ctr W
  set χ := S.χ (S.r W)
  have e1 : ‖k.avg P X μ-Z.z₀‖ ≤ 4*θ := by
    have := norm_sub_le_norm_sub_add_norm_sub (k.avg P X μ) (P X) Z.z₀; linarith
  have e2 : ‖k.avg U X μ-Z.z₀‖ ≤ 4*θ := by
    have := norm_sub_le_norm_sub_add_norm_sub (k.avg U X μ) (U X) Z.z₀; linarith
  have e3 : ‖S.core k P U W-Z.z₀‖ ≤ 5*θ := by
    have e : S.core k P U W-Z.z₀ = ((1-S.β) • (k.avg P X μ-Z.z₀)+S.β • (k.avg U X μ-Z.z₀))-
        S.ω₀ • k.blend P U S.β X μ := by
      change (1-S.ω₀) • k.blend P U S.β X μ-Z.z₀ = _
      unfold Kernel.blend; module
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have q1 := norm_add_le ((1-S.β) • (k.avg P X μ-Z.z₀)) (S.β • (k.avg U X μ-Z.z₀))
    rw [norm_smul,norm_smul,Real.norm_of_nonneg S.β_nonneg,
      Real.norm_of_nonneg (by linarith [S.β_le] : 0 ≤ 1-S.β)] at q1
    have q2 := mul_le_mul_of_nonneg_left e1 (by linarith [S.β_le] : 0 ≤ 1-S.β)
    have q3 := mul_le_mul_of_nonneg_left e2 S.β_nonneg
    rw [norm_smul,Real.norm_of_nonneg S.ω_nonneg]
    have q4 := mul_le_mul_of_nonneg_left h5 S.ω_nonneg
    linarith
  have e : S.map k P U G W-Z.z₀ = (1-χ) • (S.core k P U W-Z.z₀)+χ • (G X-Z.z₀) := by
    change (1-χ) • S.core k P U W+χ • G X-Z.z₀ = _
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hχ0,Real.norm_of_nonneg (by linarith : 0 ≤ 1-χ)]
  have q1 := mul_le_mul_of_nonneg_left e3 (by linarith : 0 ≤ 1-χ)
  have q2 := mul_le_mul_of_nonneg_left hG hχ0
  have q3 : 0 ≤ χ*θ := by positivity
  linarith

end BlendAt

namespace LowAt
variable (h : Z.LowAt S U P G κ ρ ρ₁ L θ c₀ Cχ ε W) (k : Kernel n)
include h

/-- The derivative in the layer is strictly short. -/
theorem defect {g₀ : ℝ} (hg0 : 0 < g₀) (hg1 : g₀ ≤ 1) (hCχ : 0 ≤ Cχ)
    (hsmall : 3456*Cχ^2*Z.distK κ L^2*ε ≤ g₀) (hχ : S.χ (S.r W) ≤ 1/2)
    (hadm : Z.AdmAt (S.map k P U G) W) {D G' : PL.𝔼 n →L[ℝ] PL.𝔼 N}
    (hG' : ∀ v, ‖G' v‖^2 ≤ (1-g₀)*‖v‖^2)
    (hD : ∀ z, D z = RandomIsom.layerD (k.mixLaw S.β) (Kernel.slope P U (S.ctr W) (S.b*S.r W))
      (fun ω => ω.1) (S.χ (S.r W)) S.ω₀ S.b (S.r z) (S.dctr W z) (G' (S.dctr W z))
      (deriv S.χ (S.r W) • (G (S.ctr W)-S.core k P U W))) (z : PL.𝔼 n) :
    (1/32)*(S.ω₀*‖z‖^2) ≤ ‖z‖^2-‖D z‖^2 := by
  have hε := h.ε_pos
  have hεh := h.ε_half
  have hε1 := h.ε_le
  have := k.mixLaw_prob S.β_nonneg S.β_le
  have hRI := h.randomIsom k
  have hZ : AEStronglyMeasurable (fun ω : PL.𝔼 n × Bool => ω.1) (k.mixLaw S.β) :=
    measurable_fst.aestronglyMeasurable
  have hw := h.weight_term k hadm hCχ
  set d := Z.distK κ L with hd
  have hdef := hRI.layer_defect hZ (BlendAt.ball_ae k S.β) (k.mix_mean S.β_nonneg S.β_le) (z := z)
    (z' := S.dctr W z) (zr := S.r z)
    (δ := ε^2) (b := S.b) (ω₀ := S.ω₀) (χ := S.χ (S.r W)) (g₀ := g₀) (e₂ := 6*Cχ*d*ε^5)
    (by positivity) (by nlinarith)
    (by
      rw [h.b_eq]
      have h1 : (ε^6)^2 = ε^2*ε^10 := by ring
      have h2 : ε^10 ≤ (1/2:ℝ)^10 := pow_le_pow_left₀ hε.le hεh 10
      norm_num at h2
      rw [h1]; nlinarith [sq_nonneg ε])
    S.ω_nonneg S.ω_le (LowAt.r_sq_le z) (h.dctr_sq z) (S.χ_nonneg _) hχ hg0 hg1
    ((hG' _).trans (mul_le_mul_of_nonneg_left (by
      rw [h.dctr_sq]
      have he2 : ε^2 ≤ 1 := pow_le_one₀ hε.le hε1
      have he4 := mul_le_mul_of_nonneg_left he2 (sq_nonneg ε)
      have : 0 ≤ (2*ε^2-(ε^2)^2)*(S.r z)^2 :=
        mul_nonneg (by nlinarith [sq_nonneg ε]) (sq_nonneg _)
      linarith) (by linarith)))
    hw
    (by
      have h1 : 96*(6*Cχ*d*ε^5)^2 = (3456*Cχ^2*d^2*ε)*ε^7*ε^2 := by ring
      rw [h1]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h2 : ε^7 ≤ 1 := pow_le_one₀ hε.le hε1
      exact (mul_le_of_le_one_right (by positivity) h2).trans hsmall)
  rw [hD z]
  refine le_trans ?_ hdef
  have h1 := hRI.dev_nonneg (S.dctr W z)
  have h2 : 0 ≤ ε^2*(S.r z)^2 := by positivity
  have h3 : 0 ≤ S.χ (S.r W)*g₀*‖z‖^2 := by have := S.χ_nonneg (S.r W); positivity
  linarith

end LowAt
end ContactCenter
end PL
