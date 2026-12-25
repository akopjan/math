module

public import StripMix
public import StripFold

@[expose] public section

/-! Position of an admissible point of the blended map relative to the cut
and the share of bad pieces there (§§9–10, (41)–(47)). -/

noncomputable section
open Set Metric Topology Filter MeasureTheory
open scoped BigOperators RealInnerProductSpace Classical
namespace PL
namespace ContactCenter
variable {n N : ℕ} {ι : Type} [Fintype ι]

/-- Constants of one contact centre. -/
structure Scale (Z : ContactCenter n N ι) (κ ρ ρ₁ L θ : ℝ) : Prop where
  κ_pos : 0 < κ
  θ_pos : 0 < θ
  θ_le : θ ≤ 1/16
  θ_lt : θ < ρ
  ρ₁_pos : 0 < ρ₁
  ρ₁_le : ρ₁ ≤ θ
  θ_height : 4*θ ≤ Z.height
  θ_gap : 5*θ ≤ κ*Z.height/2
  θ_cut : θ*(16*L) ≤ κ*Z.height^2
  L_one : 1 ≤ L
  L_p : ∀ i, ‖Z.t₀-Z.p i‖+1 ≤ L
  L_q : ∀ i, ‖Z.z₀-Z.q i‖+1 ≤ L
  L_z : ‖Z.z₀‖+1 ≤ L

/-- The joins used for the joined map near the centre. -/
structure NearJoin (Z : ContactCenter n N ι) (θ : ℝ) (U P : PL.𝔼 n → PL.𝔼 N) (X : PL.𝔼 n)
    (J : MarkedJoin Z.p Z.q U) : Prop where
  point : J.point = X
  image : J.image = P X
  act : ∀ i, 0 < J.weight (some i) → Z.Act i
  near : ‖J.y-Z.t₀‖ ≤ θ
  value : ‖U J.y-Z.z₀‖ ≤ θ
  half : 1/2 ≤ J.weight none

/-- The short map and the joined map near one contact centre. -/
structure StepLocal (Z : ContactCenter n N ι) (κ ρ ρ₁ θ c₀ : ℝ) (U P : PL.𝔼 n → PL.𝔼 N) : Prop where
  lipU : LipschitzWith 1 U
  lipP : LipschitzWith 1 P
  inv : Z.Inv κ ρ U
  joins : ∀ X ∈ ball Z.t₀ ρ₁, ∃ J, NearJoin Z θ U P X J
  isoU : ∀ᵐ Y, Y ∈ ball Z.t₀ ρ₁ → ∀ v, ‖fderiv ℝ U Y v‖ = ‖v‖
  isoP : ∀ᵐ Y, Y ∈ ball Z.t₀ ρ₁ → ∀ v, ‖fderiv ℝ P Y v‖ = ‖v‖
  gap : ∀ i, Z.Act i → ∀ᵐ Y, Y ∈ ball Z.t₀ ρ₁ →
    Kernel.miss P (Z.p i) (Z.q i) Y = 0 ∨ c₀ ≤ ‖Kernel.miss P (Z.p i) (Z.q i) Y‖

theorem lip_norm {f : PL.𝔼 n → PL.𝔼 N} (hf : LipschitzWith 1 f) (x y : PL.𝔼 n) :
    ‖f x-f y‖ ≤ ‖x-y‖ := by
  have h := hf.dist_le_mul x y
  rwa [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul] at h

section Avg
variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι] {p : ι → E} {q : ι → F} {f : E → F}
  (J : MarkedJoin p q f) (hu : 0 < 1-J.weight none)
include hu

/-- The contact inequality of the averaged mark is the average of the inequalities. -/
theorem avg_defect (X : E) (V : F) : ‖X-J.avgP‖^2-‖V-J.avgQ‖^2 =
    ∑ i, (1-J.weight none)⁻¹*J.weight (some i)*(‖X-p i‖^2-‖V-q i‖^2) := by
  have h1 := supported_join_identity (fun i => (1-J.weight none)⁻¹*J.weight (some i))
    (fun _ : Unit => (1:ℝ)) p (fun _ => X) q (fun _ => V) (J.avg_sum hu) (by simp)
    (J.avg_nonneg hu) (by simp) (fun i j hi hj => J.rigid i j (J.avg_pos hu hi) (J.avg_pos hu hj))
    (by simp)
  have h3 : barycenter (fun _ : Unit => (1:ℝ)) (fun _ => X) = X := by simp [barycenter]
  have h4 : barycenter (fun _ : Unit => (1:ℝ)) (fun _ => V) = V := by simp [barycenter]
  rw [h3,h4] at h1
  change ‖J.avgP-X‖^2-‖J.avgQ-V‖^2 = _ at h1
  rw [norm_sub_rev,norm_sub_rev V,h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.univ_unique,Finset.sum_singleton,mul_one]
  rw [norm_sub_rev (p i),norm_sub_rev (q i)]

theorem avgP_near (a : E) {B : ℝ} (h : ∀ i, 0 < J.weight (some i) → ‖a-p i‖ ≤ B) :
    ‖a-J.avgP‖ ≤ B := by
  have h1 : a-J.avgP = ∑ i, ((1-J.weight none)⁻¹*J.weight (some i)) • (a-p i) := by
    simp only [MarkedJoin.avgP,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,J.avg_sum hu,one_smul]
  rw [h1]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ i, ((1-J.weight none)⁻¹*J.weight (some i))*B := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul,Real.norm_of_nonneg (J.avg_nonneg hu i)]
        rcases (J.nonneg (some i)).eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · exact mul_le_mul_of_nonneg_left (h i h0) (J.avg_nonneg hu i)
    _ = B := by rw [← Finset.sum_mul,J.avg_sum hu,one_mul]

theorem avgQ_near (a : F) {B : ℝ} (h : ∀ i, 0 < J.weight (some i) → ‖a-q i‖ ≤ B) :
    ‖a-J.avgQ‖ ≤ B := by
  have h1 : a-J.avgQ = ∑ i, ((1-J.weight none)⁻¹*J.weight (some i)) • (a-q i) := by
    simp only [MarkedJoin.avgQ,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,J.avg_sum hu,one_smul]
  rw [h1]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ i, ((1-J.weight none)⁻¹*J.weight (some i))*B := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul,Real.norm_of_nonneg (J.avg_nonneg hu i)]
        rcases (J.nonneg (some i)).eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · exact mul_le_mul_of_nonneg_left (h i h0) (J.avg_nonneg hu i)
    _ = B := by rw [← Finset.sum_mul,J.avg_sum hu,one_mul]

end Avg

variable {Z : ContactCenter n N ι} {κ ρ ρ₁ L θ c₀ : ℝ} {U P : PL.𝔼 n → PL.𝔼 N}

/-- Lower bound in (41). -/
def cutC (Z : ContactCenter n N ι) (κ : ℝ) : ℝ := κ*Z.height^2/4

theorem Scale.cutC_pos (hS : Z.Scale κ ρ ρ₁ L θ) : 0 < Z.cutC κ := by
  have := Z.height_pos
  have := hS.κ_pos
  unfold cutC; positivity

section
variable (hS : Z.Scale κ ρ ρ₁ L θ) (h : Z.StepLocal κ ρ ρ₁ θ c₀ U P) (k : Kernel n)
include hS

theorem near_p {Y : PL.𝔼 n} (hY : ‖Y-Z.t₀‖ ≤ 1) (i : ι) : ‖Y-Z.p i‖ ≤ L := by
  have h1 := norm_sub_le_norm_sub_add_norm_sub Y Z.t₀ (Z.p i)
  linarith [hS.L_p i]

theorem near_q {V : PL.𝔼 N} (hV : ‖V-Z.z₀‖ ≤ 1) (i : ι) : ‖V-Z.q i‖ ≤ L := by
  have h1 := norm_sub_le_norm_sub_add_norm_sub V Z.z₀ (Z.q i)
  linarith [hS.L_q i]

include h

theorem value_P {X : PL.𝔼 n} (hX : X ∈ ball Z.t₀ ρ₁) : ‖P X-Z.z₀‖ ≤ 3*θ := by
  obtain ⟨J,hJ⟩ := h.joins X hX
  have h1 := J.exterior_bound J.y (U J.y) J.admissible
  rw [sub_self,sub_self,norm_zero,norm_zero,sub_self,mul_zero,hJ.point,hJ.image] at h1
  have h2 : ‖P X-U J.y‖ ≤ ‖X-J.y‖ := le_of_sq_le_sq (by linarith) (norm_nonneg _)
  have h3 := norm_sub_le_norm_sub_add_norm_sub (P X) (U J.y) Z.z₀
  have h4 := norm_sub_le_norm_sub_add_norm_sub X Z.t₀ J.y
  rw [norm_sub_rev Z.t₀] at h4
  rw [mem_ball,dist_eq_norm] at hX
  linarith [hJ.near,hJ.value,hS.ρ₁_le]

theorem value_U {X : PL.𝔼 n} (hX : X ∈ ball Z.t₀ ρ₁) : ‖U X-Z.z₀‖ ≤ 3*θ := by
  obtain ⟨J,hJ⟩ := h.joins X hX
  have h2 := lip_norm h.lipU X J.y
  have h3 := norm_sub_le_norm_sub_add_norm_sub (U X) (U J.y) Z.z₀
  have h4 := norm_sub_le_norm_sub_add_norm_sub X Z.t₀ J.y
  rw [norm_sub_rev Z.t₀] at h4
  rw [mem_ball,dist_eq_norm] at hX
  linarith [hJ.near,hJ.value,hS.ρ₁_le]

omit hS in
theorem P_short_mark {X : PL.𝔼 n} (hX : X ∈ ball Z.t₀ ρ₁) (i : ι) : ‖P X-Z.q i‖ ≤ ‖X-Z.p i‖ := by
  obtain ⟨J,hJ⟩ := h.joins X hX
  rw [← hJ.image]
  conv_rhs => rw [← hJ.point]
  exact J.short_mark Z.short i

section Join
variable {X : PL.𝔼 n} {J : MarkedJoin Z.p Z.q U} (hJ : NearJoin Z θ U P X J)
include hJ

/-- The gap between both maps at one point. -/
theorem jump_le (hX : X ∈ ball Z.t₀ ρ₁) : ‖U X-P X‖ ≤ 2*(1-J.weight none)*L := by
  have hx : J.weight none ≤ 1 := by
    have h1 := J.sum_some
    have h2 : 0 ≤ ∑ i, J.weight (some i) := Finset.sum_nonneg fun i _ => J.nonneg _
    linarith
  rcases (sub_nonneg.mpr hx).eq_or_lt with h0 | h0
  · have h1 := J.exterior_bound J.y (U J.y) J.admissible
    have h2 := J.point_sub J.y
    have h3 : ∀ i, J.weight (some i) = 0 := by
      have h4 := J.sum_some
      rw [← h0] at h4
      exact fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => J.nonneg _).mp h4 i (Finset.mem_univ i)
    simp only [h3,zero_smul,Finset.sum_const_zero,add_zero,sub_self,smul_zero] at h2
    rw [h2,norm_zero,sub_self,sub_self,norm_zero,norm_zero,sub_self,mul_zero] at h1
    have h5 : ‖J.image-U J.y‖ = 0 := by nlinarith [sq_nonneg ‖J.image-U J.y‖]
    have h6 : X = J.y := by rw [← hJ.point]; exact sub_eq_zero.mp h2
    have h7 : P X = U X := by
      rw [← hJ.image]; conv_rhs => rw [h6]
      exact sub_eq_zero.mp (norm_eq_zero.mp h5)
    rw [h7,sub_self,norm_zero,← h0]; simp
  · have h1 := value_close J h0 (lip_norm h.lipU J.point J.y)
    rw [hJ.point,hJ.image] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact avgP_near J h0 J.y fun i _ => near_p hS (hJ.near.trans (by linarith [hS.θ_le])) i

/-- The signed estimate of the averaged old contact. -/
theorem signed_defect (hu : 0 < 1-J.weight none) {μ : ℝ} (hμ : 0 < μ) (hμθ : μ ≤ θ)
    (hX : closedBall X μ ⊆ ball Z.t₀ ρ₁) {V : PL.𝔼 N} {β₁ e : ℝ} (hβ : 0 ≤ β₁) (hβ1 : β₁ ≤ 1)
    (he : ‖V-(k.avg P X μ+β₁ • (U X-P X))‖ ≤ e) :
    ‖X-J.avgP‖^2-‖V-J.avgQ‖^2 ≤ μ^2/(1-J.weight none)-β₁*Z.cutC κ*(1-J.weight none)+4*L*e := by
  set u := 1-J.weight none with hudef
  have hXb : X ∈ ball Z.t₀ ρ₁ := hX (mem_closedBall_self hμ.le)
  have hy1 : ‖J.y-Z.t₀‖ ≤ 1 := hJ.near.trans (by linarith [hS.θ_le])
  have hσ := Z.height_pos
  have hLp : ‖J.y-J.avgP‖ ≤ L := avgP_near J hu _ fun i _ => near_p hS hy1 i
  -- the averaged mark is far from the exterior point
  have hfar : 3*θ ≤ ‖J.y-J.avgP‖ := by
    have h1 := Z.height_le (avg_height J hu hJ.act)
    have h2 := norm_sub_le_norm_sub_add_norm_sub J.avgP J.y Z.t₀
    rw [norm_sub_rev J.avgP J.y] at h2
    linarith [hJ.near,hS.θ_height]
  -- the mean defect of the joined map
  have hg : ∫ z, (‖X+μ • z-J.avgP‖^2-‖P (X+μ • z)-J.avgQ‖^2) ∂k.law ≤ μ^2/u := by
    have h1 : ∫ _z : PL.𝔼 n, μ^2/u ∂k.law = μ^2/u := by simp
    rw [← h1]
    refine integral_mono_ae (k.integrable_defect h.lipP _ _ X μ) (integrable_const _) ?_
    filter_upwards [k.law_ball] with z hz
    have hzμ : ‖μ • z‖ ≤ μ := by
      rw [norm_smul,Real.norm_of_nonneg hμ.le]; nlinarith
    have hYb : X+μ • z ∈ ball Z.t₀ ρ₁ := hX (by simpa using hzμ)
    obtain ⟨J',hJ'⟩ := h.joins _ hYb
    have h2 := J'.exterior_bound J.y (U J.y) J.admissible
    rw [hJ'.point,hJ'.image] at h2
    have h3 : 0 ≤ J'.weight none*(‖J'.y-J.y‖^2-‖U J'.y-U J.y‖^2) :=
      mul_nonneg (J'.nonneg _) (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _)
        (lip_norm h.lipU _ _) 2))
    have h4 : ‖P (X+μ • z)-U J.y‖ ≤ ‖X+μ • z-J.y‖ := le_of_sq_le_sq (by linarith) (norm_nonneg _)
    have h5 := J'.short_marks Z.short (fun i => (1-J.weight none)⁻¹*J.weight (some i))
      (J.avg_nonneg hu) (J.avg_sum hu)
      (fun i j hi hj => J.rigid i j (J.avg_pos hu hi) (J.avg_pos hu hj))
    rw [hJ'.point,hJ'.image] at h5
    have h6 := defect_le J hu h4 h5 (by
      rw [hJ.point,add_sub_cancel_left]
      nlinarith [hJ.half,norm_nonneg (J.y-J.avgP)])
    rw [hJ.point,add_sub_cancel_left] at h6
    refine h6.trans (div_le_div_of_nonneg_right ?_ hu.le)
    exact pow_le_pow_left₀ (norm_nonneg _) hzμ 2
  have hPm := k.mean_defect_ge h.lipP J.avgP J.avgQ X μ
  -- the gap of both maps
  have hgap := value_gap J hu hJ.act hS.κ_pos h.inv
    (by rw [mem_ball,dist_eq_norm]; linarith [hJ.near,hS.θ_lt])
    (by
      rw [hJ.point]
      exact ball_subset_ball (hS.ρ₁_le.trans hS.θ_lt.le) hXb)
    (lip_norm h.lipU _ _) (hJ.near.trans (by linarith [hS.θ_height,hS.θ_pos]))
    (by linarith [hJ.near,hJ.value,hS.θ_gap])
  rw [hJ.point,hJ.image] at hgap
  set Δ := U X-P X
  have hc : Z.cutC κ*u ≤ ⟪P X-J.avgQ,Δ⟫ := by
    refine le_trans ?_ hgap
    have h1 : 0 ≤ κ*Z.height^2/2 := by have := hS.κ_pos; positivity
    have h2 := hJ.half
    have h3 : Z.cutC κ*u = 1/2*u*(κ*Z.height^2/2) := by unfold cutC; ring
    rw [h3]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hu.le) h1
  have hΔ := jump_le hS h hJ hXb
  have hu2 : u ≤ 1/2 := by linarith [hJ.half]
  have hPμ := k.avg_sub_le h.lipP X hμ.le
  set m := k.avg P X μ
  have hc2 : Z.cutC κ*u-μ*(2*u*L) ≤ ⟪m-J.avgQ,Δ⟫ := by
    have h1 : m-J.avgQ = (P X-J.avgQ)+(m-P X) := by abel
    rw [h1,inner_add_left]
    have h2 := abs_real_inner_le_norm (m-P X) Δ
    have h3 : ‖m-P X‖*‖Δ‖ ≤ μ*(2*u*L) := mul_le_mul hPμ hΔ (norm_nonneg _) hμ.le
    linarith [neg_abs_le ⟪m-P X,Δ⟫]
  have hθL : μ*(2*L) ≤ Z.cutC κ/2 := by
    have h1 := hS.θ_cut
    have h2 := hS.L_one
    unfold cutC
    nlinarith
  have hmq : ‖m-J.avgQ‖ ≤ L := by
    refine avgQ_near J hu _ fun i _ => near_q hS ?_ i
    have h1 := norm_sub_le_norm_sub_add_norm_sub m (P X) Z.z₀
    linarith [value_P hS h hXb,hS.θ_le]
  set w := V-(m+β₁ • Δ)
  have hV : V-J.avgQ = ((m-J.avgQ)+β₁ • Δ)+w := by simp only [w]; abel
  have hL := hS.L_one
  have h1 : ‖m-J.avgQ‖^2+2*β₁*⟪m-J.avgQ,Δ⟫-4*L*e ≤ ‖V-J.avgQ‖^2 := by
    rw [hV,norm_add_sq_real,norm_add_sq_real,inner_smul_right]
    have h2 := abs_real_inner_le_norm ((m-J.avgQ)+β₁ • Δ) w
    have h3 : ‖(m-J.avgQ)+β₁ • Δ‖ ≤ 2*L := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_of_nonneg hβ]
      have h4 : ‖Δ‖ ≤ L := hΔ.trans (by nlinarith)
      nlinarith [norm_nonneg Δ]
    have h4 : ‖(m-J.avgQ)+β₁ • Δ‖*‖w‖ ≤ 2*L*e :=
      mul_le_mul h3 he (norm_nonneg _) (by linarith)
    nlinarith [neg_abs_le ⟪(m-J.avgQ)+β₁ • Δ,w⟫,sq_nonneg ‖β₁ • Δ‖,sq_nonneg ‖w‖]
  have h2 : β₁*(Z.cutC κ*u)/2 ≤ β₁*⟪m-J.avgQ,Δ⟫ := by
    have h3 : Z.cutC κ*u/2 ≤ ⟪m-J.avgQ,Δ⟫ := by nlinarith
    nlinarith
  linarith

/-- The distance to the cut (43). -/
theorem cut_le {μ : ℝ} (hμ : 0 < μ) (hμθ : μ ≤ θ) (hX : closedBall X μ ⊆ ball Z.t₀ ρ₁) {V : PL.𝔼 N}
    {β₁ e tol : ℝ} (hβ : 0 < β₁) (hβ1 : β₁ ≤ 1) (htol : 0 ≤ tol)
    (he : ‖V-(k.avg P X μ+β₁ • (U X-P X))‖ ≤ e)
    (hadm : ∀ i, Z.Act i → -tol ≤ ‖X-Z.p i‖^2-‖V-Z.q i‖^2) :
    1-J.weight none ≤ μ/Real.sqrt (β₁*Z.cutC κ)+(4*L*e+tol)/(β₁*Z.cutC κ) := by
  have hc := hS.cutC_pos
  have hbc : 0 < β₁*Z.cutC κ := mul_pos hβ hc
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  have hL := hS.L_one
  have hQ : 0 ≤ 4*L*e+tol := by positivity
  rcases le_or_gt (1-J.weight none) 0 with hu | hu
  · exact hu.trans (by positivity)
  have h1 := signed_defect hS h k hJ hu hμ hμθ hX hβ.le hβ1 he
  have h2 : -tol ≤ ‖X-J.avgP‖^2-‖V-J.avgQ‖^2 := by
    rw [avg_defect J hu]
    have h3 : -tol = ∑ i, (1-J.weight none)⁻¹*J.weight (some i)*(-tol) := by
      rw [← Finset.sum_mul,J.avg_sum hu,one_mul]
    rw [h3]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases (J.nonneg (some i)).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · exact mul_le_mul_of_nonneg_left (hadm i (hJ.act i h0)) (J.avg_nonneg hu i)
  set u := 1-J.weight none
  have h3 : u^2 ≤ (μ/Real.sqrt (β₁*Z.cutC κ))^2+(4*L*e+tol)/(β₁*Z.cutC κ)*u := by
    rw [div_pow,Real.sq_sqrt hbc.le,div_mul_eq_mul_div,← add_div,le_div_iff₀ hbc]
    have h4 : β₁*Z.cutC κ*u ≤ μ^2/u+(4*L*e+tol) := by linarith
    have h5 := mul_le_mul_of_nonneg_right h4 hu.le
    rw [add_mul,div_mul_cancel₀ _ hu.ne'] at h5
    nlinarith
  exact quadratic_cut_bound u _ _ hu.le (by positivity) (by positivity) h3

omit k in
/-- The value of the blended map is close to the joined map. -/
theorem value_dist (hX : X ∈ ball Z.t₀ ρ₁) {V m : PL.𝔼 N} {β₁ e : ℝ} (hβ : 0 ≤ β₁)
    (he : ‖V-(m+β₁ • (U X-P X))‖ ≤ e) : ‖V-m‖ ≤ 2*L*(β₁*(1-J.weight none))+e := by
  have h1 : V-m = (V-(m+β₁ • (U X-P X)))+β₁ • (U X-P X) := by abel
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg hβ]
  have h2 := mul_le_mul_of_nonneg_left (jump_le hS h hJ hX) hβ
  linarith

end Join

/-- The mean contact defect of an active old mark (45). -/
theorem mean_active {X : PL.𝔼 n} {μ : ℝ} (hμ : 0 < μ) (hX : closedBall X μ ⊆ ball Z.t₀ ρ₁)
    {V : PL.𝔼 N} {i : ι} {tol d : ℝ} (hV : ‖V-k.avg P X μ‖ ≤ d) (hd : d ≤ 1/2)
    (hcon : ‖X-Z.p i‖^2-‖V-Z.q i‖^2 ≤ tol) :
    ∫ z, (‖X+μ • z-Z.p i‖^2-‖P (X+μ • z)-Z.q i‖^2) ∂k.law ≤ tol+2*L*d+μ^2 := by
  have hXb : X ∈ ball Z.t₀ ρ₁ := hX (mem_closedBall_self hμ.le)
  refine (k.mean_defect_le h.lipP _ _ X μ).trans ?_
  set m := k.avg P X μ
  have hbm : ‖m-Z.z₀‖ ≤ 3*θ := by
    -- the average stays in the convex ball of values
    have h1 : m-Z.z₀ = ∫ z, (P (X+μ • z)-Z.z₀) ∂k.law := by
      rw [integral_sub (k.integrable_avg h.lipP X μ) (integrable_const _)]; simp [m,Kernel.avg]
    rw [h1]
    have h2 := norm_integral_le_of_norm_le_const (μ := k.law) (C := 3*θ)
      (f := fun z => P (X+μ • z)-Z.z₀) (by
        filter_upwards [k.law_ball] with z hz
        refine value_P hS h (hX ?_)
        rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hμ.le]
        nlinarith)
    simpa using h2
  have h1 : ‖m-Z.q i‖ ≤ L := near_q hS (by linarith [hS.θ_le]) i
  have h2 : ‖V-Z.q i‖ ≤ L := by
    refine near_q hS ?_ i
    have := norm_sub_le_norm_sub_add_norm_sub V m Z.z₀
    linarith [hS.θ_le]
  have h3 : ‖V-Z.q i‖ ≤ ‖m-Z.q i‖+d := by
    have := norm_sub_le_norm_sub_add_norm_sub V m (Z.q i); linarith
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hV
  have h4 : ‖V-Z.q i‖^2-‖m-Z.q i‖^2 ≤ 2*L*d := by
    nlinarith [norm_nonneg (V-Z.q i),norm_nonneg (m-Z.q i)]
  linarith

/-- The share of pieces on which some active old mark is not exact. -/
theorem bad_share (hc₀ : 0 < c₀) {X : PL.𝔼 n} {μ : ℝ} (hμ : 0 < μ) (hμθ : μ ≤ θ)
    (hX : closedBall X (2*μ) ⊆ ball Z.t₀ ρ₁) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (S : Finset ι)
    (hS' : ∀ i ∈ S, Z.Act i)
    (hm : ∀ i ∈ S, ∫ z, (‖X+μ • z-Z.p i‖^2-‖P (X+μ • z)-Z.q i‖^2) ∂k.law ≤ ε*(4*L*μ)) :
    k.law.real {z | ∃ i ∈ S, Kernel.miss P (Z.p i) (Z.q i) (X+μ • z) ≠ 0} ≤
      Fintype.card ι*(8*k.radC*L^2/c₀^2*Real.sqrt ε) := by
  have hsub : closedBall X μ ⊆ closedBall X (2*μ) := closedBall_subset_closedBall (by linarith)
  have hL := hS.L_one
  have hμL : μ ≤ L := by linarith [hS.θ_le]
  have hball : ball X μ ⊆ ball Z.t₀ ρ₁ := ball_subset_closedBall.trans (hsub.trans hX)
  have hset : {z | ∃ i ∈ S, Kernel.miss P (Z.p i) (Z.q i) (X+μ • z) ≠ 0} =
      ⋃ i ∈ S, {z | Kernel.miss P (Z.p i) (Z.q i) (X+μ • z) ≠ 0} := by
    ext z; simp
  have hB : 0 ≤ 8*k.radC*L^2/c₀^2*Real.sqrt ε := by
    have := k.radC_pos; positivity
  rw [hset]
  refine (measureReal_biUnion_finset_le S _).trans ?_
  calc _ ≤ ∑ _i ∈ S, 8*k.radC*L^2/c₀^2*Real.sqrt ε := by
        refine Finset.sum_le_sum fun i hi => ?_
        refine k.bad_mass h.lipP (Z.p i) (Z.q i) X hμ hμL hc₀ hε hε1 ?_ ?_ ?_ ?_ (hm i hi)
        · filter_upwards [h.isoP] with Y hY hYb using hY (hball hYb)
        · filter_upwards [h.gap i (hS' i hi)] with Y hY hYb using hY (hball hYb)
        · intro Y hY
          have hYb := hX hY
          refine ⟨near_p hS ?_ i,near_q hS ?_ i⟩
          · rw [mem_ball,dist_eq_norm] at hYb
            linarith [hS.ρ₁_le,hS.θ_le]
          · linarith [value_P hS h hYb,hS.θ_le]
        · exact fun Y hY => P_short_mark h (hX (hsub hY)) i
    _ = S.card*(8*k.radC*L^2/c₀^2*Real.sqrt ε) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ S) hB

end
end ContactCenter
end PL
