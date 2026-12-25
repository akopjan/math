module

public import StripFar

@[expose] public section

/-! The blended strip map (§9): below the transition layer it is the average
of the joined and the short map around a contracted centre, above the layer it
is the smooth strip. Its derivative and its distance to the joined map. -/

noncomputable section
open Set Metric Topology Filter MeasureTheory
open scoped BigOperators RealInnerProductSpace Classical
namespace PL

/-- Parameters of one blended strip map. -/
structure StripStep (n : ℕ) where
  ν : PL.𝔼 n
  unit : ‖ν‖ = 1
  R : ℝ
  b : ℝ
  β : ℝ
  ω₀ : ℝ
  σ : ℝ → ℝ
  χ : ℝ → ℝ
  σ_diff : Differentiable ℝ σ
  χ_diff : Differentiable ℝ χ
  b_pos : 0 < b
  β_nonneg : 0 ≤ β
  β_le : β ≤ 1
  ω_nonneg : 0 ≤ ω₀
  ω_le : ω₀ ≤ 1/2
  χ_nonneg : ∀ r, 0 ≤ χ r
  χ_le : ∀ r, χ r ≤ 1

namespace StripStep
variable {n N : ℕ} (S : StripStep n) (k : Kernel n) (P U G : PL.𝔼 n → PL.𝔼 N)

/-- Radial coordinate. -/
def r (W : PL.𝔼 n) : ℝ := ⟪S.ν,W⟫

/-- Contracted centre. -/
def ctr (W : PL.𝔼 n) : PL.𝔼 n := W+(S.σ (S.r W)*(S.R-S.r W)) • S.ν

/-- The mollified part. -/
def core (W : PL.𝔼 n) : PL.𝔼 N := (1-S.ω₀) • k.blend P U S.β (S.ctr W) (S.b*S.r W)

/-- The blended strip map. -/
def map (W : PL.𝔼 n) : PL.𝔼 N :=
  (1-S.χ (S.r W)) • S.core k P U W+S.χ (S.r W) • G (S.ctr W)

def dctr (W : PL.𝔼 n) : PL.𝔼 n →L[ℝ] PL.𝔼 n :=
  ContinuousLinearMap.id ℝ _+(deriv S.σ (S.r W)*(S.R-S.r W)-S.σ (S.r W)) •
    (innerSL ℝ S.ν).smulRight S.ν

theorem dctr_apply (W z : PL.𝔼 n) : S.dctr W z =
    z+((deriv S.σ (S.r W)*(S.R-S.r W)-S.σ (S.r W))*S.r z) • S.ν := by
  change z+(deriv S.σ (S.r W)*(S.R-S.r W)-S.σ (S.r W)) • (⟪S.ν,z⟫ • S.ν) = _
  rw [smul_smul]; rfl

theorem hasFDerivAt_r (W : PL.𝔼 n) : HasFDerivAt S.r (innerSL ℝ S.ν) W :=
  (innerSL ℝ S.ν).hasFDerivAt

theorem hasFDerivAt_ctr (W : PL.𝔼 n) : HasFDerivAt S.ctr (S.dctr W) W := by
  have h1 := (S.σ_diff (S.r W)).hasDerivAt.comp_hasFDerivAt W (S.hasFDerivAt_r W)
  have h2 := (S.hasFDerivAt_r W).const_sub S.R
  have h3 := (h1.mul h2).smul_const S.ν
  refine ((hasFDerivAt_id W).add h3).congr_fderiv ?_
  ext1 z
  rw [dctr_apply]
  change z+(S.σ (S.r W)*(-⟪S.ν,z⟫)+(S.R-S.r W)*(deriv S.σ (S.r W)*⟪S.ν,z⟫)) • S.ν = _
  congr 2
  change _ = (deriv S.σ (S.r W)*(S.R-S.r W)-S.σ (S.r W))*⟪S.ν,z⟫
  ring

variable {P U G}

/-- Derivative of the blended map. -/
theorem hasFDerivAt_map (hP : LipschitzWith 1 P) (hU : LipschitzWith 1 U) {W : PL.𝔼 n}
    (hW : 0 < S.r W) {G' : PL.𝔼 n →L[ℝ] PL.𝔼 N} (hG : HasFDerivAt G G' (S.ctr W)) :
    ∃ D : PL.𝔼 n →L[ℝ] PL.𝔼 N, HasFDerivAt (S.map k P U G) D W ∧ ∀ z, D z =
      RandomIsom.layerD (k.mixLaw S.β) (Kernel.slope P U (S.ctr W) (S.b*S.r W)) (fun ω => ω.1)
        (S.χ (S.r W)) S.ω₀ S.b (S.r z) (S.dctr W z) (G' (S.dctr W z))
        (deriv S.χ (S.r W) • (G (S.ctr W)-S.core k P U W)) := by
  obtain ⟨D₁,h1,h2⟩ := k.hasFDerivAt_blend hP hU (S.ctr W) (mul_pos S.b_pos hW) S.β_nonneg S.β_le
  have h3 : HasFDerivAt (fun W => (S.ctr W,S.b*S.r W)) ((S.dctr W).prod (S.b • innerSL ℝ S.ν)) W :=
    (S.hasFDerivAt_ctr W).prodMk ((S.hasFDerivAt_r W).const_mul S.b)
  have h4 := (HasFDerivAt.comp W (g := fun q : PL.𝔼 n × ℝ => k.blend P U S.β q.1 q.2) h1 h3).const_smul
    (1-S.ω₀)
  have h5 := (S.χ_diff (S.r W)).hasDerivAt.comp_hasFDerivAt W (S.hasFDerivAt_r W)
  have h6 := HasFDerivAt.comp W hG (S.hasFDerivAt_ctr W)
  have h7 := ((h5.const_sub 1).smul h4).add (h5.smul h6)
  refine ⟨_,h7,fun z => ?_⟩
  change ((1-S.χ (S.r W)) • ((1-S.ω₀) • D₁ (S.dctr W z,S.b*⟪S.ν,z⟫))+
    (-(deriv S.χ (S.r W)*⟪S.ν,z⟫)) • S.core k P U W)+
    (S.χ (S.r W) • G' (S.dctr W z)+(deriv S.χ (S.r W)*⟪S.ν,z⟫) • G (S.ctr W)) = _
  rw [h2]
  unfold RandomIsom.layerD
  change _ = (1-S.χ (S.r W)) • ((1-S.ω₀) • (_+(S.b*⟪S.ν,z⟫) • _))+_+
    ⟪S.ν,z⟫ • (deriv S.χ (S.r W) • (G (S.ctr W)-S.core k P U W))
  module

/-- Weight of the short maps in the blend. -/
def wt (W : PL.𝔼 n) : ℝ := (1-S.χ (S.r W))*S.β+S.χ (S.r W)

theorem wt_ge (W : PL.𝔼 n) : S.β ≤ S.wt W := by
  unfold wt
  nlinarith [S.χ_nonneg (S.r W),S.β_le]

theorem wt_le (W : PL.𝔼 n) : S.wt W ≤ S.β+S.χ (S.r W) := by
  unfold wt
  nlinarith [mul_nonneg (S.χ_nonneg (S.r W)) S.β_nonneg]

theorem wt_le_one (W : PL.𝔼 n) : S.wt W ≤ 1 := by
  unfold wt
  nlinarith [S.χ_le (S.r W),S.β_le]

end StripStep

namespace ContactCenter
variable {n N : ℕ} {ι : Type} [Fintype ι]

/-- A point near the contact centre where the blended map is defined. -/
structure BlendAt (Z : ContactCenter n N ι) (S : StripStep n) (U P G : PL.𝔼 n → PL.𝔼 N)
    (κ ρ ρ₁ L θ c₀ ε : ℝ) (W : PL.𝔼 n) : Prop where
  scale : Z.Scale κ ρ ρ₁ L θ
  loc : Z.StepLocal κ ρ ρ₁ θ c₀ U P
  ε_pos : 0 < ε
  ε_le : ε ≤ 1
  β_eq : S.β = ε^2
  b_eq : S.b = ε^6
  r_pos : 0 < S.r W
  rad : S.b*S.r W ≤ θ
  ball : closedBall (S.ctr W) (2*(S.b*S.r W)) ⊆ ball Z.t₀ ρ₁
  ω_small : S.ω₀ ≤ S.β*(S.b*S.r W)
  close : S.χ (S.r W) ≠ 0 → ‖G (S.ctr W)-U (S.ctr W)‖ ≤ S.b*S.r W

variable {Z : ContactCenter n N ι} {S : StripStep n} {U P G : PL.𝔼 n → PL.𝔼 N}
  {κ ρ ρ₁ L θ c₀ ε : ℝ} {W : PL.𝔼 n} (h : Z.BlendAt S U P G κ ρ ρ₁ L θ c₀ ε W) (k : Kernel n)

namespace BlendAt
include h

theorem μ_pos : 0 < S.b*S.r W := mul_pos S.b_pos h.r_pos

theorem β_pos : 0 < S.β := by rw [h.β_eq]; have := h.ε_pos; positivity

theorem wt_pos : 0 < S.wt W := h.β_pos.trans_le (S.wt_ge W)

theorem ball' : closedBall (S.ctr W) (S.b*S.r W) ⊆ Metric.ball Z.t₀ ρ₁ :=
  (closedBall_subset_closedBall (by linarith [h.μ_pos])).trans h.ball

theorem mem : S.ctr W ∈ Metric.ball Z.t₀ ρ₁ := h.ball' (mem_closedBall_self h.μ_pos.le)

theorem blend_norm : ‖k.blend P U S.β (S.ctr W) (S.b*S.r W)‖ ≤ L := by
  have hθ := h.scale.θ_le
  have hz := h.scale.L_z
  have h1 := k.avg_sub_le h.loc.lipP (S.ctr W) h.μ_pos.le
  have h2 := k.avg_sub_le h.loc.lipU (S.ctr W) h.μ_pos.le
  have h3 := value_P h.scale h.loc h.mem
  have h4 := value_U h.scale h.loc h.mem
  have hr := h.rad
  have key (a c : PL.𝔼 N) (h1 : ‖a-c‖ ≤ S.b*S.r W) (h3 : ‖c-Z.z₀‖ ≤ 3*θ) : ‖a‖ ≤ L := by
    have h5 : a = (a-c)+(c-Z.z₀)+Z.z₀ := by abel
    rw [h5]
    have := norm_add_le ((a-c)+(c-Z.z₀)) Z.z₀
    have := norm_add_le (a-c) (c-Z.z₀)
    linarith
  unfold Kernel.blend
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by linarith [S.β_le] : 0 ≤ 1-S.β),
    Real.norm_of_nonneg S.β_nonneg]
  have h5 := mul_le_mul_of_nonneg_left (key _ _ h1 h3) (by linarith [S.β_le] : 0 ≤ 1-S.β)
  have h6 := mul_le_mul_of_nonneg_left (key _ _ h2 h4) S.β_nonneg
  linarith

/-- The core compared with the joined map and the jump at the centre. -/
theorem core_near : ‖S.core k P U W-(k.avg P (S.ctr W) (S.b*S.r W)+
    S.β • (U (S.ctr W)-P (S.ctr W)))‖ ≤ 3*L*(S.β*(S.b*S.r W)) := by
  have h1 := k.avg_sub_le h.loc.lipP (S.ctr W) h.μ_pos.le
  have h2 := k.avg_sub_le h.loc.lipU (S.ctr W) h.μ_pos.le
  have h3 := h.blend_norm k
  have hL := h.scale.L_one
  set μ := S.b*S.r W
  set X := S.ctr W
  have h4 : S.core k P U W-(k.avg P X μ+S.β • (U X-P X)) =
      S.β • ((k.avg U X μ-U X)-(k.avg P X μ-P X))-S.ω₀ • k.blend P U S.β X μ := by
    change (1-S.ω₀) • k.blend P U S.β X μ-_ = _
    rw [sub_smul,one_smul]
    unfold Kernel.blend; module
  rw [h4]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg S.β_nonneg,Real.norm_of_nonneg S.ω_nonneg]
  have h5 : ‖(k.avg U X μ-U X)-(k.avg P X μ-P X)‖ ≤ 2*μ := by
    have := norm_sub_le (k.avg U X μ-U X) (k.avg P X μ-P X); linarith
  have h6 := mul_le_mul_of_nonneg_left h5 S.β_nonneg
  have h7 : S.ω₀*‖k.blend P U S.β X μ‖ ≤ (S.β*μ)*L :=
    mul_le_mul h.ω_small h3 (norm_nonneg _) (mul_nonneg S.β_nonneg h.μ_pos.le)
  have h8 : 0 ≤ S.β*μ := mul_nonneg S.β_nonneg h.μ_pos.le
  nlinarith

/-- The blended map compared with the joined map and the jump at the centre. -/
theorem map_near : ‖S.map k P U G W-(k.avg P (S.ctr W) (S.b*S.r W)+
    S.wt W • (U (S.ctr W)-P (S.ctr W)))‖ ≤ 3*L*(S.wt W*(S.b*S.r W)) := by
  have h1 := k.avg_sub_le h.loc.lipP (S.ctr W) h.μ_pos.le
  have h2 := h.core_near k
  have hL := h.scale.L_one
  have hμ := h.μ_pos
  have hχ0 := S.χ_nonneg (S.r W)
  have hχ1 := S.χ_le (S.r W)
  have h3 : S.χ (S.r W)*‖G (S.ctr W)-U (S.ctr W)‖ ≤ S.χ (S.r W)*(S.b*S.r W) := by
    by_cases h0 : S.χ (S.r W) = 0
    · rw [h0,zero_mul,zero_mul]
    · exact mul_le_mul_of_nonneg_left (h.close h0) hχ0
  set μ := S.b*S.r W
  set X := S.ctr W
  set χ := S.χ (S.r W)
  have h4 : S.map k P U G W-(k.avg P X μ+S.wt W • (U X-P X)) =
      (1-χ) • (S.core k P U W-(k.avg P X μ+S.β • (U X-P X)))+
        χ • ((G X-U X)-(k.avg P X μ-P X)) := by
    change (1-χ) • S.core k P U W+χ • G X-(k.avg P X μ+((1-χ)*S.β+χ) • (U X-P X)) = _
    module
  rw [h4]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ 1-χ),Real.norm_of_nonneg hχ0]
  have h5 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1-χ)
  have h6 := mul_le_mul_of_nonneg_left (norm_sub_le (G X-U X) (k.avg P X μ-P X)) hχ0
  have h7 := mul_le_mul_of_nonneg_left h1 hχ0
  have h8 : 3*L*(S.wt W*μ) = (1-χ)*(3*L*(S.β*μ))+3*L*(χ*μ) := by
    change 3*L*(((1-χ)*S.β+χ)*μ) = _; ring
  have h9 : 0 ≤ χ*μ := mul_nonneg hχ0 hμ.le
  rw [h8]
  nlinarith

/-- Constant of the cut estimate. -/
def _root_.PL.ContactCenter.cutK (Z : ContactCenter n N ι) (κ L : ℝ) : ℝ :=
  1/Real.sqrt (Z.cutC κ)+14*L^2/Z.cutC κ

omit h in
theorem _root_.PL.ContactCenter.Scale.cutK_pos (hS : Z.Scale κ ρ ρ₁ L θ) : 0 < Z.cutK κ L := by
  have := hS.cutC_pos
  have := hS.L_one
  unfold ContactCenter.cutK; positivity

/-- Position of an admissible point relative to the cut (43). -/
theorem cut {J : MarkedJoin Z.p Z.q U} (hJ : NearJoin Z θ U P (S.ctr W) J)
    (hadm : ∀ i, Z.Act i → -(2*(S.β*(S.b*S.r W))) ≤
      ‖S.ctr W-Z.p i‖^2-‖S.map k P U G W-Z.q i‖^2) :
    Real.sqrt (S.wt W)*(1-J.weight none) ≤ Z.cutK κ L*(S.b*S.r W) := by
  have hμ := h.μ_pos
  have hw := h.wt_pos
  have hc := h.scale.cutC_pos
  have hL := h.scale.L_one
  have h1 := cut_le h.scale h.loc k hJ hμ h.rad h.ball' hw (S.wt_le_one W)
    (by have := h.β_pos; positivity) (h.map_near k) hadm
  set μ := S.b*S.r W
  set w := S.wt W
  set c := Z.cutC κ
  set u := 1-J.weight none
  have hs := Real.sqrt_pos.mpr hw
  have hss := Real.mul_self_sqrt hw.le
  have hs1 : Real.sqrt w ≤ 1 := Real.sqrt_le_one.mpr (S.wt_le_one W)
  have h2 := mul_le_mul_of_nonneg_left h1 hs.le
  refine h2.trans ?_
  rw [Real.sqrt_mul hw.le,mul_add]
  have h3 : Real.sqrt w*(μ/(Real.sqrt w*Real.sqrt c)) = 1/Real.sqrt c*μ := by
    have := Real.sqrt_pos.mpr hc; field_simp
  have h4 : (4*L*(3*L*(w*μ))+2*(S.β*μ))/(w*c) ≤ 14*L^2/c*μ := by
    rw [div_le_iff₀ (by positivity)]
    have h5 : 14*L^2/c*μ*(w*c) = 14*L^2*(w*μ) := by field_simp
    rw [h5]
    have h6 : S.β*μ ≤ w*μ := mul_le_mul_of_nonneg_right (S.wt_ge W) hμ.le
    have h7 : 0 ≤ w*μ := by positivity
    have h8 : 1 ≤ L^2 := by nlinarith
    have h9 := mul_le_mul_of_nonneg_right h8 h7
    linarith
  have h5 : Real.sqrt w*((4*L*(3*L*(w*μ))+2*(S.β*μ))/(w*c)) ≤ 14*L^2/c*μ := by
    refine (mul_le_of_le_one_left ?_ hs1).trans h4
    have := h.β_pos; positivity
  rw [h3]
  unfold ContactCenter.cutK
  change _ ≤ (1/Real.sqrt c+14*L^2/c)*μ
  linarith

/-- Constant of the distance to the joined map. -/
def _root_.PL.ContactCenter.distK (Z : ContactCenter n N ι) (κ L : ℝ) : ℝ := 2*L*Z.cutK κ L+3*L

omit h in
theorem _root_.PL.ContactCenter.Scale.distK_ge (hS : Z.Scale κ ρ ρ₁ L θ) : 3 ≤ Z.distK κ L := by
  have := hS.cutK_pos
  have := hS.L_one
  unfold ContactCenter.distK
  have : 0 ≤ 2*L*Z.cutK κ L := by positivity
  linarith

theorem dist_P {J : MarkedJoin Z.p Z.q U} (hJ : NearJoin Z θ U P (S.ctr W) J)
    (hadm : ∀ i, Z.Act i → -(2*(S.β*(S.b*S.r W))) ≤
      ‖S.ctr W-Z.p i‖^2-‖S.map k P U G W-Z.q i‖^2) :
    ‖S.map k P U G W-k.avg P (S.ctr W) (S.b*S.r W)‖ ≤
      Z.distK κ L*(Real.sqrt (S.wt W)*(S.b*S.r W)) := by
  have h1 := value_dist h.scale h.loc hJ h.mem h.wt_pos.le (h.map_near k)
  have h2 := h.cut k hJ hadm
  have hs := Real.sqrt_nonneg (S.wt W)
  have hss := Real.mul_self_sqrt h.wt_pos.le
  have hs1 : Real.sqrt (S.wt W) ≤ 1 := Real.sqrt_le_one.mpr (S.wt_le_one W)
  have hL := h.scale.L_one
  have hμ := h.μ_pos
  set s := Real.sqrt (S.wt W)
  set μ := S.b*S.r W
  refine h1.trans ?_
  have h3 : S.wt W*(1-J.weight none) ≤ s*(Z.cutK κ L*μ) := by
    rw [← hss,mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hs
  have h4 : S.wt W*μ ≤ s*μ := by
    rw [← hss,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hμ.le hs1) hs
  have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2*L)
  have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 3*L)
  unfold ContactCenter.distK
  linarith

/-- The two parts of the blended map are close at admissible points. -/
theorem jump {J : MarkedJoin Z.p Z.q U} (hJ : NearJoin Z θ U P (S.ctr W) J)
    (hadm : ∀ i, Z.Act i → -(2*(S.β*(S.b*S.r W))) ≤
      ‖S.ctr W-Z.p i‖^2-‖S.map k P U G W-Z.q i‖^2) (hχ : S.χ (S.r W) ≠ 0) :
    ε*‖G (S.ctr W)-S.core k P U W‖ ≤ 3*Z.distK κ L*(S.b*S.r W) := by
  have h1 := h.close hχ
  have h2 := h.core_near k
  have h3 := k.avg_sub_le h.loc.lipP (S.ctr W) h.μ_pos.le
  have h4 := jump_le h.scale h.loc hJ h.mem
  have h5 := h.cut k hJ hadm
  have hL := h.scale.L_one
  have hμ := h.μ_pos
  have hε := h.ε_pos
  have hε1 := h.ε_le
  have h6 : ε*(1-J.weight none) ≤ Z.cutK κ L*(S.b*S.r W) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (weight_le_one J))) h5
    refine Real.le_sqrt_of_sq_le ?_
    rw [← h.β_eq]; exact S.wt_ge W
  set μ := S.b*S.r W
  set X := S.ctr W
  have h7 : G X-S.core k P U W = (G X-U X)+(U X-P X)-(k.avg P X μ-P X)-S.β • (U X-P X)-
      (S.core k P U W-(k.avg P X μ+S.β • (U X-P X))) := by abel
  have h8 : ‖G X-S.core k P U W‖ ≤ 2*‖U X-P X‖+5*L*μ := by
    rw [h7]
    have e1 := norm_sub_le ((G X-U X)+(U X-P X)-(k.avg P X μ-P X)-S.β • (U X-P X))
      (S.core k P U W-(k.avg P X μ+S.β • (U X-P X)))
    have e2 := norm_sub_le ((G X-U X)+(U X-P X)-(k.avg P X μ-P X)) (S.β • (U X-P X))
    have e3 := norm_sub_le ((G X-U X)+(U X-P X)) (k.avg P X μ-P X)
    have e4 := norm_add_le (G X-U X) (U X-P X)
    have e5 : ‖S.β • (U X-P X)‖ ≤ ‖U X-P X‖ := by
      rw [norm_smul,Real.norm_of_nonneg S.β_nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) S.β_le
    have e6 : 3*L*(S.β*μ) ≤ 3*L*μ :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hμ.le S.β_le) (by positivity)
    nlinarith
  have h9 := mul_le_mul_of_nonneg_left h8 hε.le
  refine h9.trans ?_
  have h10 : ε*‖U X-P X‖ ≤ 2*L*(Z.cutK κ L*μ) := by
    have e1 := mul_le_mul_of_nonneg_left h4 hε.le
    have e2 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 2*L)
    linarith
  have h11 : ε*(5*L*μ) ≤ 5*L*μ := mul_le_of_le_one_left (by positivity) hε1
  have h12 : 0 ≤ 2*L*(Z.cutK κ L*μ) := by have := h.scale.cutK_pos; positivity
  have h13 : 0 ≤ L*μ := by positivity
  unfold ContactCenter.distK
  linarith

end BlendAt
end ContactCenter
end PL
