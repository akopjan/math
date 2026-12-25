module

public import StripBlend

@[expose] public section

/-! Condition (27) for the blended map (§10): below the transition layer and in
the part of the layer where the smooth strip has a small weight. -/

noncomputable section
open Set Metric Topology Filter MeasureTheory
open scoped BigOperators RealInnerProductSpace Classical
namespace PL
namespace ContactCenter
variable {n N : ℕ} {ι : Type} [Fintype ι]

/-- A point below the upper end of the transition layer. -/
structure LowAt (Z : ContactCenter n N ι) (S : StripStep n) (U P G : PL.𝔼 n → PL.𝔼 N)
    (κ ρ ρ₁ L θ c₀ Cχ ε : ℝ) (W : PL.𝔼 n) : Prop extends Z.BlendAt S U P G κ ρ ρ₁ L θ c₀ ε W where
  small : S.r W ≤ 2*ε^8
  ε_half : ε ≤ 1/2
  σ_eq : S.σ (S.r W) = ε^2
  σ_deriv : deriv S.σ (S.r W) = 0
  R_nonneg : 0 ≤ S.R
  R_le : S.R ≤ 2*S.r W
  χ_deriv : (deriv S.χ (S.r W))^2 ≤ Cχ^2*S.χ (S.r W)/ε^16
  D_small : Z.distK κ L*θ ≤ 1/2
  axis : ∀ i, ⟪S.ν,Z.p i⟫ = 0

variable {Z : ContactCenter n N ι} {S : StripStep n} {U P G : PL.𝔼 n → PL.𝔼 N}
  {κ ρ ρ₁ L θ c₀ Cχ ε : ℝ} {W : PL.𝔼 n}
  (h : Z.LowAt S U P G κ ρ ρ₁ L θ c₀ Cχ ε W) (k : Kernel n)

namespace LowAt
include h

theorem r_one : S.r W ≤ 1/2 := by
  have h1 := h.ε_half
  have h0 := h.ε_pos
  have h2 : ε^8 ≤ (1/2:ℝ)^8 := pow_le_pow_left₀ h0.le h1 8
  norm_num at h2
  linarith [h.small]

/-- Squared distances to points of the axis plane from the contracted centre. -/
theorem ctr_sq {p : PL.𝔼 n} (hp : ⟪S.ν,p⟫ = 0) : ‖S.ctr W-p‖^2 = ‖W-p‖^2+
    2*(ε^2*(S.R-S.r W))*S.r W+(ε^2*(S.R-S.r W))^2 := by
  have h1 : S.ctr W-p = (W-p)+(ε^2*(S.R-S.r W)) • S.ν := by
    unfold StripStep.ctr; rw [h.σ_eq]; abel
  have h2 : ⟪W-p,S.ν⟫ = S.r W := by
    rw [real_inner_comm,inner_sub_right,hp,sub_zero]; rfl
  rw [h1,norm_add_sq_real,inner_smul_right,h2,norm_smul,S.unit,mul_one,Real.norm_eq_abs,sq_abs]
  ring

theorem ctr_lower {p : PL.𝔼 n} (hp : ⟪S.ν,p⟫ = 0) :
    ‖W-p‖^2-2*(S.β*(S.b*S.r W)) ≤ ‖S.ctr W-p‖^2 := by
  rw [h.ctr_sq hp,h.β_eq,h.b_eq]
  have hr := h.r_pos
  have h1 := h.small
  have hε := h.ε_pos
  have h2 : (S.r W)^2 ≤ ε^6*S.r W := by
    have h3 : 2*ε^8 ≤ ε^6 := by
      have h4 := h.ε_half
      have h5 : ε^2 ≤ 1/4 := by nlinarith
      have h6 : 0 < ε^6 := by positivity
      nlinarith
    nlinarith
  have h3 : 0 ≤ ε^2*(S.R*S.r W) := by have := h.R_nonneg; positivity
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ε^2)
  nlinarith [sq_nonneg (ε^2*(S.R-S.r W))]

theorem ctr_upper {p : PL.𝔼 n} (hp : ⟪S.ν,p⟫ = 0) :
    ‖S.ctr W-p‖^2 ≤ ‖W-p‖^2+3*ε^2*(S.r W)^2 := by
  rw [h.ctr_sq hp]
  have hr := h.r_pos
  have hε := h.ε_pos
  have h2 : S.R-S.r W ≤ S.r W := by linarith [h.R_le]
  have h3 : |S.R-S.r W| ≤ S.r W := abs_le.mpr ⟨by linarith [h.R_nonneg],h2⟩
  have h4 : (S.R-S.r W)^2 ≤ (S.r W)^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  have h5 : ε^2 ≤ 1 := by nlinarith [h.ε_half]
  have h6 : (ε^2*(S.R-S.r W))^2 ≤ ε^2*(S.r W)^2 := by
    rw [mul_pow]
    have h7 : (ε^2)^2 ≤ ε^2 := by nlinarith [sq_nonneg ε]
    exact mul_le_mul h7 h4 (sq_nonneg _) (sq_nonneg _)
  have h7 : (ε^2*(S.R-S.r W))*S.r W ≤ ε^2*(S.r W)^2 := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hr.le) (sq_nonneg ε)
    linarith
  linarith

theorem dctr_eq (z : PL.𝔼 n) : S.dctr W z = z-(ε^2*S.r z) • S.ν := by
  rw [S.dctr_apply,h.σ_eq,h.σ_deriv]; module

theorem dctr_sq (z : PL.𝔼 n) :
    ‖S.dctr W z‖^2 = ‖z‖^2-(2*ε^2-(ε^2)^2)*(S.r z)^2 := by
  rw [h.dctr_eq,norm_sub_sq_real,inner_smul_right,norm_smul,S.unit,mul_one,Real.norm_eq_abs,sq_abs,
    real_inner_comm]
  change _-2*(ε^2*S.r z*S.r z)+_ = _
  ring

omit h in
theorem r_sq_le (z : PL.𝔼 n) : (S.r z)^2 ≤ ‖z‖^2 := by
  have h1 := abs_real_inner_le_norm S.ν z
  rw [S.unit,one_mul] at h1
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2

/-- Admissibility for the marks active at the centre. -/
def _root_.PL.ContactCenter.AdmAt (Z : ContactCenter n N ι) (f : PL.𝔼 n → PL.𝔼 N) (W : PL.𝔼 n) : Prop :=
  ∀ i, Z.Act i → ‖f W-Z.q i‖ ≤ ‖W-Z.p i‖

theorem adm_ctr (hadm : Z.AdmAt (S.map k P U G) W) (i : ι) (hi : Z.Act i) :
    -(2*(S.β*(S.b*S.r W))) ≤ ‖S.ctr W-Z.p i‖^2-‖S.map k P U G W-Z.q i‖^2 := by
  have h1 := h.ctr_lower (h.axis i)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (hadm i hi) 2
  linarith

theorem dist (hadm : Z.AdmAt (S.map k P U G) W) :
    ‖S.map k P U G W-k.avg P (S.ctr W) (S.b*S.r W)‖ ≤
      Z.distK κ L*(Real.sqrt (S.wt W)*(S.b*S.r W)) := by
  obtain ⟨J,hJ⟩ := h.loc.joins _ h.mem
  exact h.dist_P k hJ (h.adm_ctr k hadm)

/-- The derivative of the weight does not matter for the contact condition. -/
theorem weight_term (hadm : Z.AdmAt (S.map k P U G) W) (hCχ : 0 ≤ Cχ) :
    ‖deriv S.χ (S.r W) • (G (S.ctr W)-S.core k P U W)‖^2 ≤
      (6*Cχ*Z.distK κ L*ε^5)^2*S.χ (S.r W) := by
  have hε := h.ε_pos
  have hχ0 := S.χ_nonneg (S.r W)
  have h1 := h.χ_deriv
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  by_cases h0 : S.χ (S.r W) = 0
  · rw [h0,mul_zero,zero_div] at h1
    have h2 : (deriv S.χ (S.r W))^2 = 0 := le_antisymm h1 (sq_nonneg _)
    rw [h2,h0]; simp
  obtain ⟨J,hJ⟩ := h.loc.joins _ h.mem
  have h2 := h.jump k hJ (h.adm_ctr k hadm) h0
  have hD := h.scale.distK_ge
  set D := Z.distK κ L
  set T := ‖G (S.ctr W)-S.core k P U W‖
  have h3 : T ≤ 6*D*ε^13 := by
    have h4 : S.b*S.r W ≤ 2*ε^14 := by
      rw [h.b_eq]
      calc ε^6*S.r W ≤ ε^6*(2*ε^8) := mul_le_mul_of_nonneg_left h.small (by positivity)
        _ = _ := by ring
    have h5 : ε*T ≤ ε*(6*D*ε^13) := by
      calc _ ≤ _ := h2
        _ ≤ 3*D*(2*ε^14) := mul_le_mul_of_nonneg_left h4 (by linarith)
        _ = _ := by ring
    exact le_of_mul_le_mul_left h5 hε
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  calc _ ≤ (Cχ^2*S.χ (S.r W)/ε^16)*(6*D*ε^13)^2 := mul_le_mul h1 h4 (sq_nonneg _) (by positivity)
    _ = _ := by field_simp

set_option maxHeartbeats 2000000 in
/-- The condition for a list of marks which are exact on most pieces. -/
theorem slope {g₀ m : ℝ} (hg0 : 0 < g₀) (hg1 : g₀ ≤ 1) (hCχ : 0 ≤ Cχ)
    (hsmall : 3456*Cχ^2*Z.distK κ L^2*ε ≤ g₀) (hχ : S.χ (S.r W) ≤ 1/2)
    (hadm : Z.AdmAt (S.map k P U G) W) {D G' : PL.𝔼 n →L[ℝ] PL.𝔼 N}
    (hG' : ∀ v, ‖G' v‖^2 ≤ (1-g₀)*‖v‖^2)
    (hD : ∀ z, D z = RandomIsom.layerD (k.mixLaw S.β) (Kernel.slope P U (S.ctr W) (S.b*S.r W))
      (fun ω => ω.1) (S.χ (S.r W)) S.ω₀ S.b (S.r z) (S.dctr W z) (G' (S.dctr W z))
      (deriv S.χ (S.r W) • (G (S.ctr W)-S.core k P U W)))
    {J : Type} (I : Finset J) (p : J → PL.𝔼 n) (q : J → PL.𝔼 N) (haxis : ∀ i ∈ I, ⟪S.ν,p i⟫ = 0)
    (hm : k.law.real {x | ∃ i ∈ I, Kernel.miss P (p i) (q i) (S.ctr W+(S.b*S.r W) • x) ≠ 0} ≤ m)
    (hm1 : ε^2+m ≤ 1/4) (c : J → ℝ) {z : PL.𝔼 n} {v : PL.𝔼 N} (hz : z = ∑ i ∈ I, c i • (p i-W))
    (hv : v = ∑ i ∈ I, c i • (q i-S.map k P U G W)) (hvz : ‖v‖ = ‖z‖) :
    ‖v-D z‖^2 ≤ 512*(((11+2*Z.distK κ L+6*Cχ*Z.distK κ L)^2+2)*ε+m+S.χ (S.r W)/g₀)*
      (‖z‖^2-‖D z‖^2) := by
  have hε := h.ε_pos
  have hεh := h.ε_half
  have hε1 := h.ε_le
  have hr := h.r_pos
  have hμ := h.μ_pos
  have hDD := h.scale.distK_ge
  have := k.mixLaw_prob S.β_nonneg S.β_le
  have hRI : RandomIsom (k.mixLaw S.β) (Kernel.slope P U (S.ctr W) (S.b*S.r W)) := by
    refine k.slope_isom _ hμ ?_ ?_
    · filter_upwards [h.loc.isoP] with Y hY hYb using hY (h.ball' (ball_subset_closedBall hYb))
    · filter_upwards [h.loc.isoU] with Y hY hYb using hY (h.ball' (ball_subset_closedBall hYb))
  have hZ : AEStronglyMeasurable (fun ω : PL.𝔼 n × Bool => ω.1) (k.mixLaw S.β) :=
    measurable_fst.aestronglyMeasurable
  have hZ1 : ∀ᵐ ω ∂k.mixLaw S.β, ‖ω.1‖ ≤ 1 := k.mix_ae fun b => by
    filter_upwards [k.law_ball] with x hx using hx.le
  have hZ0 := k.mix_mean S.β_nonneg S.β_le
  have hdist := h.dist k hadm
  have hw := h.weight_term k hadm hCχ
  set d := Z.distK κ L with hd
  set μ := S.b*S.r W with hμdef
  set X := S.ctr W with hX
  set F := S.map k P U G W with hF
  set S' := {x : PL.𝔼 n | ∃ i ∈ I, Kernel.miss P (p i) (q i) (X+μ • x) ≠ 0} with hS'
  let B := {ω : PL.𝔼 n × Bool | ω.2 = true ∨ ω.1 ∈ S'}
  have hS'm : MeasurableSet S' := by
    have h1 : S' = ⋃ i ∈ I, {x | Kernel.miss P (p i) (q i) (X+μ • x) ≠ 0} := by
      ext x; simp [hS']
    rw [h1]
    refine I.measurableSet_biUnion fun i _ => ?_
    exact (((Kernel.measurable_miss h.loc.lipP.continuous (p i) (q i)).comp
      (by fun_prop : Measurable fun x : PL.𝔼 n => X+μ • x)) (measurableSet_singleton 0)).compl
  have hB : MeasurableSet B := (measurable_snd (measurableSet_singleton true)).union
    (measurable_fst hS'm)
  have hBm : (k.mixLaw S.β).real B ≤ ε^2+m := by
    have h1 := k.mix_real_le S.β_nonneg S.β_le (S := S')
    rw [h.β_eq] at h1
    have h2 : (k.mixLaw S.β).real B = (k.mixLaw (ε^2)).real B := by rw [h.β_eq]
    rw [h2]; linarith
  have hwt1 : Real.sqrt (S.wt W) ≤ 1 := Real.sqrt_le_one.mpr (S.wt_le_one W)
  have hFP : ‖F-k.avg P X μ‖ ≤ d*μ := by
    refine hdist.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact mul_le_of_le_one_left hμ.le hwt1
  -- exact pieces
  have hgood : ∀ᵐ ω ∂k.mixLaw S.β, ω ∉ B →
      ‖Kernel.slope P U X μ ω (S.dctr W z)-v‖ ≤ (2*ε^2+(3+d)*ε^6)*|S.r z| := by
    filter_upwards [hRI.isom,hZ1] with ω hω hω1 hωB
    simp only [B,mem_ofPred_eq,not_or] at hωB
    have h2 : ω.2 = false := by simpa using hωB.1
    have h3 : ∀ i ∈ I, Kernel.miss P (p i) (q i) (X+μ • ω.1) = 0 := by
      intro i hi; by_contra hne; exact hωB.2 ⟨i,hi,hne⟩
    set Y := X+μ • ω.1 with hY
    have hA : Kernel.slope P U X μ ω = fderiv ℝ P Y := by simp [Kernel.slope,h2,hY]
    have h4 := RandomIsom.good_vector I (p := p) (q := q) c (W := W) (Y := Y) (Zω := ω.1) (ν := S.ν)
      (F := F) (PY := P Y) (r := S.r W) (δ := ε^2) (R := S.R) (b := ε^6)
      (A := Kernel.slope P U X μ ω) S.unit hr
      (by rw [abs_of_nonneg h.R_nonneg]; exact h.R_le) (by positivity) (by positivity)
      (fun i hi => by
        rw [inner_sub_left,real_inner_comm,haxis i hi,zero_sub,real_inner_comm]; rfl)
      (by
        rw [hY,hX,hμdef,h.b_eq]; unfold StripStep.ctr; rw [h.σ_eq]) hω1 hω
      (fun i hi => by
        have h5 := h3 i hi
        unfold Kernel.miss at h5
        rw [hA,← neg_sub Y,map_neg,sub_eq_zero.mp h5,neg_sub]) hz
    have h5 : ⟪z,S.ν⟫ = S.r z := real_inner_comm _ _
    rw [h5,← h.dctr_eq,← hv] at h4
    refine h4.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h6 : ‖P Y-F‖ ≤ (2+d)*μ := by
      have e1 : ‖P Y-P X‖ ≤ μ := by
        refine (lip_norm h.loc.lipP _ _).trans ?_
        rw [hY,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hμ.le]
        exact mul_le_of_le_one_right hμ.le hω1
      have e2 := k.avg_sub_le h.loc.lipP X hμ.le
      have e3 : P Y-F = (P Y-P X)-(k.avg P X μ-P X)-(F-k.avg P X μ) := by abel
      rw [e3]
      have e4 := norm_sub_le ((P Y-P X)-(k.avg P X μ-P X)) (F-k.avg P X μ)
      have e5 := norm_sub_le (P Y-P X) (k.avg P X μ-P X)
      linarith
    have h7 : ‖P Y-F‖/S.r W ≤ (2+d)*ε^6 := by
      rw [div_le_iff₀ hr]
      refine h6.trans (le_of_eq ?_)
      rw [hμdef,h.b_eq]; ring
    linarith
  have hω : S.ω₀ ≤ ε := by
    have h1 := h.ω_small
    have h2 := h.rad
    have h3 := h.scale.θ_le
    have h4 : S.β*(S.b*S.r W) ≤ S.β*1 := mul_le_mul_of_nonneg_left (by linarith) S.β_nonneg
    rw [h.β_eq] at h1 h4
    nlinarith
  have hε5 : ε^5 ≤ ε^2 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
  have hε6 : ε^6 ≤ ε^2 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
  have hmain := hRI.layer_slope hZ hZ1 hZ0 (z := z) (z' := S.dctr W z) (v := v) (zr := S.r z)
    (δ := ε^2) (b := S.b) (ω₀ := S.ω₀) (χ := S.χ (S.r W)) (g₀ := g₀) (ε := ε^2+m)
    (e₁ := 2*ε^2+(3+d)*ε^6) (e₂ := 6*Cχ*d*ε^5) (by positivity) (by nlinarith) S.b_pos.le
    (by
      rw [h.b_eq]
      have h1 : (ε^6)^2 = ε^2*ε^10 := by ring
      have h2 : ε^10 ≤ (1/2:ℝ)^10 := pow_le_pow_left₀ hε.le hεh 10
      norm_num at h2
      rw [h1]; nlinarith [sq_nonneg ε])
    S.ω_nonneg S.ω_le (r_sq_le z) (h.dctr_sq z) (S.χ_nonneg _) hχ hg0 hg1
    ((hG' _).trans (mul_le_mul_of_nonneg_left (by
      rw [h.dctr_sq]
      have : 0 ≤ (2*ε^2-(ε^2)^2)*(S.r z)^2 := mul_nonneg (by nlinarith [sq_nonneg ε]) (sq_nonneg _)
      linarith) (by linarith)))
    (by positivity) hw
    (by
      have h1 : 96*(6*Cχ*d*ε^5)^2 = (3456*Cχ^2*d^2*ε)*ε^7*ε^2 := by ring
      rw [h1]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h2 : ε^7 ≤ 1 := pow_le_one₀ hε.le hε1
      exact (mul_le_of_le_one_right (by positivity) h2).trans hsmall)
    hvz hB hBm hm1 (by positivity) hgood
  rw [hD z]
  have hdef := hRI.layer_defect hZ hZ1 hZ0 (z := z) (z' := S.dctr W z) (zr := S.r z)
    (δ := ε^2) (b := S.b) (ω₀ := S.ω₀) (χ := S.χ (S.r W)) (g₀ := g₀) (e₂ := 6*Cχ*d*ε^5)
    (by positivity) (by nlinarith)
    (by
      rw [h.b_eq]
      have h1 : (ε^6)^2 = ε^2*ε^10 := by ring
      have h2 : ε^10 ≤ (1/2:ℝ)^10 := pow_le_pow_left₀ hε.le hεh 10
      norm_num at h2
      rw [h1]; nlinarith [sq_nonneg ε])
    S.ω_nonneg S.ω_le (r_sq_le z) (h.dctr_sq z) (S.χ_nonneg _) hχ hg0 hg1
    ((hG' _).trans (mul_le_mul_of_nonneg_left (by
      rw [h.dctr_sq]
      have : 0 ≤ (2*ε^2-(ε^2)^2)*(S.r z)^2 := mul_nonneg (by nlinarith [sq_nonneg ε]) (sq_nonneg _)
      linarith) (by linarith)))
    hw
    (by
      have h1 : 96*(6*Cχ*d*ε^5)^2 = (3456*Cχ^2*d^2*ε)*ε^7*ε^2 := by ring
      rw [h1]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h2 : ε^7 ≤ 1 := pow_le_one₀ hε.le hε1
      exact (mul_le_of_le_one_right (by positivity) h2).trans hsmall)
  have hdev := hRI.dev_nonneg (S.dctr W z)
  have hχ0 := S.χ_nonneg (S.r W)
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h1 : 2*(2*ε^2+(3+d)*ε^6)+S.b+6*Cχ*d*ε^5 ≤ (11+2*d+6*Cχ*d)*ε^2 := by
      rw [h.b_eq]
      have e1 := mul_le_mul_of_nonneg_left hε6 (by linarith : 0 ≤ 7+2*d)
      have e2 := mul_le_mul_of_nonneg_left hε5 (by positivity : 0 ≤ 6*Cχ*d)
      linarith
    have h2 := pow_le_pow_left₀ (by have := S.b_pos; positivity) h1 2
    have h3 : (2*(2*ε^2+(3+d)*ε^6)+S.b+6*Cχ*d*ε^5)^2/ε^2 ≤ (11+2*d+6*Cχ*d)^2*ε := by
      rw [div_le_iff₀ (by positivity)]
      refine h2.trans ?_
      have e1 : ((11+2*d+6*Cχ*d)*ε^2)^2 = (11+2*d+6*Cχ*d)^2*ε*ε^2*ε := by ring
      rw [e1]
      exact mul_le_of_le_one_right (by positivity) hε1
    have h4 : ε^2 ≤ ε := by nlinarith
    linarith
  · refine le_trans ?_ hdef
    have := S.ω_nonneg
    positivity

/-- The share of inexact pieces for active old marks. -/
theorem old_bad (hc₀ : 0 < c₀) (hsmall : (2+Z.distK κ L)*Real.sqrt (S.wt W) ≤ 1)
    (hadm : Z.AdmAt (S.map k P U G) W) (I : Finset ι) (hI : ∀ i ∈ I, Z.Act i)
    (hcon : ∀ i ∈ I, ‖S.map k P U G W-Z.q i‖ = ‖W-Z.p i‖) :
    k.law.real {x | ∃ i ∈ I, Kernel.miss P (Z.p i) (Z.q i) (S.ctr W+(S.b*S.r W) • x) ≠ 0} ≤
      Fintype.card ι*(8*k.radC*L^2/c₀^2*Real.sqrt ((2+Z.distK κ L)*Real.sqrt (S.wt W))) := by
  have hε := h.ε_pos
  have hr := h.r_pos
  have hμ := h.μ_pos
  have hL := h.scale.L_one
  have hD := h.scale.distK_ge
  have hdist := h.dist k hadm
  have hs := Real.sqrt_pos.mpr h.wt_pos
  have hs1 : Real.sqrt (S.wt W) ≤ 1 := Real.sqrt_le_one.mpr (S.wt_le_one W)
  have hsε : ε ≤ Real.sqrt (S.wt W) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← h.β_eq]; exact S.wt_ge W
  refine bad_share h.scale h.loc k hc₀ hμ h.rad h.ball (by positivity) hsmall I hI fun i hi => ?_
  have hd1 : Z.distK κ L*(Real.sqrt (S.wt W)*(S.b*S.r W)) ≤ 1/2 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) h.D_small
    exact (mul_le_of_le_one_left hμ.le hs1).trans h.rad
  have h1 := mean_active (i := i) h.scale h.loc k hμ h.ball' hdist hd1 (tol := 3*ε^2*(S.r W)^2) (by
    have := h.ctr_upper (h.axis i)
    rw [hcon i hi]; linarith)
  refine h1.trans ?_
  set s := Real.sqrt (S.wt W)
  set d := Z.distK κ L
  have h2 : 3*ε^2*(S.r W)^2 ≤ s*(S.b*S.r W) := by
    rw [h.b_eq]
    have e1 : 3*ε^2*(S.r W)^2 ≤ 3*ε^2*(S.r W*(2*ε^8)) := by
      rw [sq (S.r W)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.small hr.le) (by positivity)
    have e2 : 3*ε^2*(S.r W*(2*ε^8)) = (6*ε^3)*(ε*(ε^6*S.r W)) := by ring
    have e3 : 6*ε^3 ≤ 1 := by
      have := pow_le_pow_left₀ hε.le h.ε_half 3
      norm_num at this; linarith
    have e4 : (6*ε^3)*(ε*(ε^6*S.r W)) ≤ ε*(ε^6*S.r W) := mul_le_of_le_one_left (by positivity) e3
    have e5 : ε*(ε^6*S.r W) ≤ s*(ε^6*S.r W) := mul_le_mul_of_nonneg_right hsε (by positivity)
    linarith
  have h3 : (S.b*S.r W)^2 ≤ s*(S.b*S.r W) := by
    rw [sq]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hsε) hμ.le
    rw [h.b_eq]
    have e1 : ε^6 ≤ ε := by
      calc ε^6 ≤ ε^1 := pow_le_pow_of_le_one hε.le h.ε_le (by norm_num)
        _ = ε := pow_one _
    have := h.r_one
    nlinarith
  have h4 : 0 ≤ s*(S.b*S.r W) := by positivity
  have h5 : (2+d)*s*(4*L*(S.b*S.r W)) = 8*(L*(s*(S.b*S.r W)))+4*(L*(d*(s*(S.b*S.r W)))) := by ring
  have h6 : s*(S.b*S.r W) ≤ L*(s*(S.b*S.r W)) := le_mul_of_one_le_left h4 hL
  have h7 : 0 ≤ L*(d*(s*(S.b*S.r W))) := by positivity
  rw [h5]
  linarith

end LowAt
end ContactCenter
end PL
