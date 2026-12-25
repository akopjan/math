module

public import StripAt

@[expose] public section

/-! New marks for the strip map (§9). A new mark `a` lies on the processed face
and has the value `U a`. Just below the cut `R` some new mark is violated, well
above it all new marks are inactive, and near the cut an active new mark is exact
on almost all pieces of the joined map. -/

noncomputable section
open Set Metric Topology Filter MeasureTheory
open scoped BigOperators RealInnerProductSpace Classical
namespace PL

section Join
variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι] {p : ι → E} {q : ι → F} {f : E → F}

/-- The defect of a join relative to one pair of points. -/
theorem MarkedJoin.defect_at (J : MarkedJoin p q f) (t : E) (z : F) :
    ‖J.point-t‖^2-‖J.image-z‖^2 = J.weight none*(‖J.y-t‖^2-‖f J.y-z‖^2)+
      ∑ i, J.weight (some i)*(‖p i-t‖^2-‖q i-z‖^2) := by
  have h := supported_join_identity J.weight (fun _ : Unit => (1:ℝ)) J.source (fun _ => t) J.target
    (fun _ => z) J.total (by simp) J.nonneg (by simp) J.internal_exact (by simp)
  have h1 : barycenter (fun _ : Unit => (1:ℝ)) (fun _ => t) = t := by simp [barycenter]
  have h2 : barycenter (fun _ : Unit => (1:ℝ)) (fun _ => z) = z := by simp [barycenter]
  rw [h1,h2] at h
  change ‖J.point-t‖^2-‖J.image-z‖^2 = _ at h
  rw [h,Fintype.sum_option]
  simp only [Finset.univ_unique,Finset.sum_singleton,mul_one]
  rfl

/-- A pair which is exact at the exterior point and at the marks in use is exact for the join. -/
theorem MarkedJoin.exact_at (J : MarkedJoin p q f) {t : E} {z : F} (h0 : ‖f J.y-z‖ = ‖J.y-t‖)
    (h1 : ∀ i, 0 < J.weight (some i) → ‖q i-z‖ = ‖p i-t‖) : ‖J.image-z‖ = ‖J.point-t‖ := by
  have h := J.defect_at t z
  have h2 : ∑ i, J.weight (some i)*(‖p i-t‖^2-‖q i-z‖^2) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases (J.nonneg (some i)).eq_or_lt with h3 | h3
    · rw [← h3,zero_mul]
    · rw [h1 i h3,sub_self,mul_zero]
  rw [h2,h0,sub_self,mul_zero,add_zero,sub_eq_zero] at h
  exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h).symm
end Join

namespace Kernel
variable {n N : ℕ} (k : Kernel n) {P U : PL.𝔼 n → PL.𝔼 N} (hP : LipschitzWith 1 P)
  (hU : LipschitzWith 1 U)
include hP hU

theorem blend_sub {β : ℝ} (X : PL.𝔼 n) (μ : ℝ) (b : PL.𝔼 N) : k.blend P U β X μ-b =
    (1-β) • (k.avg P X μ-b)+β • (k.avg U X μ-b) := by
  clear hP hU
  unfold Kernel.blend; module

omit hP hU in
theorem combo_sq (x y : PL.𝔼 N) (β : ℝ) : ‖(1-β) • x+β • y‖^2 =
    (1-β)*‖x‖^2+β*‖y‖^2-β*(1-β)*‖x-y‖^2 := by
  rw [norm_add_sq_real,norm_sub_sq_real,norm_smul,norm_smul,inner_smul_left,inner_smul_right,mul_pow,
    mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  simp only [conj_trivial]
  ring

omit hU in
theorem mean_exact {a : PL.𝔼 n} {b : PL.𝔼 N} {X : PL.𝔼 n} {μ : ℝ} (hμ : 0 < μ)
    (h : ∀ Y ∈ ball X μ, ‖P Y-b‖ = ‖Y-a‖) : ‖X-a‖^2 ≤ ‖k.avg P X μ-b‖^2 := by
  have h1 := k.mean_defect_ge hP a b X μ
  have h2 : ∫ z, (‖X+μ • z-a‖^2-‖P (X+μ • z)-b‖^2) ∂k.law = 0 := by
    rw [← integral_zero (PL.𝔼 n) ℝ (μ := k.law)]
    refine integral_congr_ae ?_
    filter_upwards [k.law_ball] with z hz
    rw [h _ (by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hμ.le]
      nlinarith),sub_self]
  linarith

omit hU in
theorem mean_nonneg {a : PL.𝔼 n} {b : PL.𝔼 N} (X : PL.𝔼 n) (μ : ℝ)
    (h : ∀ Y, ‖P Y-b‖ ≤ ‖Y-a‖) :
    0 ≤ ∫ z, (‖X+μ • z-a‖^2-‖P (X+μ • z)-b‖^2) ∂k.law :=
  integral_nonneg fun z => sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (h _) 2)

/-- Lower bound at a mark which is exact for both maps. -/
theorem blend_lower {a : PL.𝔼 n} {b : PL.𝔼 N} {X : PL.𝔼 n} {μ β : ℝ} (hμ : 0 < μ) (h0 : 0 ≤ β)
    (h1 : β ≤ 1) (hPa : ∀ Y ∈ ball X μ, ‖P Y-b‖ = ‖Y-a‖) (hUa : ∀ Y ∈ ball X μ, ‖U Y-b‖ = ‖Y-a‖) :
    ‖X-a‖^2-β*‖k.avg P X μ-k.avg U X μ‖^2 ≤ ‖k.blend P U β X μ-b‖^2 := by
  have e1 := mul_le_mul_of_nonneg_left (k.mean_exact hP hμ hPa) (by linarith : 0 ≤ 1-β)
  have e2 := mul_le_mul_of_nonneg_left (k.mean_exact hU hμ hUa) h0
  rw [k.blend_sub hP hU,combo_sq,sub_sub_sub_cancel_right]
  have e3 : β*(1-β)*‖k.avg P X μ-k.avg U X μ‖^2 ≤ β*‖k.avg P X μ-k.avg U X μ‖^2 :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h0 (by linarith)) (sq_nonneg _)
  linarith

/-- The mean defect of the joined map at a mark which both maps keep admissible. -/
theorem blend_upper {a : PL.𝔼 n} {b : PL.𝔼 N} (X : PL.𝔼 n) (μ : ℝ) {β : ℝ} (h0 : 0 ≤ β)
    (h1 : β ≤ 1) (hPa : ∀ Y, ‖P Y-b‖ ≤ ‖Y-a‖) (hUa : ∀ Y, ‖U Y-b‖ ≤ ‖Y-a‖) :
    (1-β)*(∫ z, (‖X+μ • z-a‖^2-‖P (X+μ • z)-b‖^2) ∂k.law)+‖k.blend P U β X μ-b‖^2 ≤
      ‖X-a‖^2+μ^2 := by
  have e1 := mul_le_mul_of_nonneg_left (k.mean_defect_le hP a b X μ) (by linarith : 0 ≤ 1-β)
  have e2 := mul_le_mul_of_nonneg_left
    ((k.mean_nonneg hU X μ hUa).trans (k.mean_defect_le hU a b X μ)) h0
  rw [k.blend_sub hP hU,combo_sq]
  have e3 : 0 ≤ β*(1-β)*‖(k.avg P X μ-b)-(k.avg U X μ-b)‖^2 :=
    mul_nonneg (mul_nonneg h0 (by linarith)) (sq_nonneg _)
  linarith

end Kernel

namespace ContactCenter
variable {n N : ℕ} {ι : Type} [Fintype ι] {Z : ContactCenter n N ι} {U P G : PL.𝔼 n → PL.𝔼 N}
  {κ ρ ρ₁ L θ c₀ : ℝ}

section Near
variable (hS : Z.Scale κ ρ ρ₁ L θ) (h : Z.StepLocal κ ρ ρ₁ θ c₀ U P)
include hS

/-- The exterior part of a join is close to one where both maps almost agree. -/
theorem NearJoin.mass_gap (h : Z.StepLocal κ ρ ρ₁ θ c₀ U P) {X : PL.𝔼 n} {J : MarkedJoin Z.p Z.q U}
    (hJ : NearJoin Z θ U P X J) (hX : X ∈ ball Z.t₀ ρ₁) :
    (1-J.weight none)*Z.cutC κ ≤ L*‖U X-P X‖ := by
  have hL := hS.L_one
  rcases (sub_nonneg.mpr (weight_le_one J)).eq_or_lt with hu | hu
  · rw [← hu,zero_mul]; positivity
  have hσ := Z.height_pos
  have hκ := hS.κ_pos
  have hgap := value_gap J hu hJ.act hS.κ_pos h.inv
    (by rw [mem_ball,dist_eq_norm]; linarith [hJ.near,hS.θ_lt])
    (by
      rw [hJ.point]
      exact ball_subset_ball (hS.ρ₁_le.trans hS.θ_lt.le) hX)
    (lip_norm h.lipU _ _) (hJ.near.trans (by linarith [hS.θ_height,hS.θ_pos]))
    (by linarith [hJ.near,hJ.value,hS.θ_gap])
  rw [hJ.point,hJ.image] at hgap
  have h1 : (1-J.weight none)*Z.cutC κ ≤ J.weight none*(1-J.weight none)*(κ*Z.height^2/2) := by
    have e : (1-J.weight none)*Z.cutC κ = 1/2*(1-J.weight none)*(κ*Z.height^2/2) := by
      unfold cutC; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJ.half hu.le) (by positivity)
  have h2 : ‖P X-J.avgQ‖ ≤ L := avgQ_near J hu _ fun i _ =>
    near_q hS ((value_P hS h hX).trans (by linarith [hS.θ_le])) i
  refine (h1.trans hgap).trans ((real_inner_le_norm _ _).trans ?_)
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

theorem NearJoin.ext_near {X : PL.𝔼 n} {J : MarkedJoin Z.p Z.q U}
    (hJ : NearJoin Z θ U P X J) : ‖X-J.y‖ ≤ (1-J.weight none)*L := by
  have hL := hS.L_one
  rcases (sub_nonneg.mpr (weight_le_one J)).eq_or_lt with hu | hu
  · have h2 := J.point_sub J.y
    have h3 : ∀ i, J.weight (some i) = 0 := by
      have h4 := J.sum_some
      rw [← hu] at h4
      exact fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => J.nonneg _).mp h4 i (Finset.mem_univ i)
    simp only [h3,zero_smul,Finset.sum_const_zero,add_zero,sub_self,smul_zero] at h2
    rw [← hJ.point,h2,norm_zero,← hu,zero_mul]
  · have h1 := J.point_avg hu J.y
    rw [sub_self,smul_zero,zero_add,hJ.point] at h1
    rw [h1,norm_smul,Real.norm_of_nonneg hu.le,norm_sub_rev]
    refine mul_le_mul_of_nonneg_left ?_ hu.le
    exact avgP_near J hu J.y fun i _ => near_p hS (hJ.near.trans (by linarith [hS.θ_le])) i

/-- Near a point where both maps agree the joined map is exact at every mark which is
exact for `U` near this point and is compatible with the old marks. -/
theorem exact_near_clean (h : Z.StepLocal κ ρ ρ₁ θ c₀ U P) {x₀ : PL.𝔼 n} (hx₀ : x₀ ∈ ball Z.t₀ ρ₁)
    (hclean : U x₀ = P x₀) {a : PL.𝔼 n} (hU : ∀ᶠ z in 𝓝 x₀, ‖U z-U a‖ = ‖z-a‖)
    (hact : ∀ i, ‖U x₀-Z.q i‖ = ‖x₀-Z.p i‖ → ‖U a-Z.q i‖ = ‖a-Z.p i‖) :
    ∀ᶠ z in 𝓝 x₀, ‖P z-U a‖ = ‖z-a‖ := by
  have hUc := h.lipU.continuous
  have hPc := h.lipP.continuous
  have h1 : ∀ᶠ z in 𝓝 x₀, ∀ i, ‖U z-Z.q i‖ = ‖z-Z.p i‖ → ‖U a-Z.q i‖ = ‖a-Z.p i‖ := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : ‖U x₀-Z.q i‖ = ‖x₀-Z.p i‖
    · exact Eventually.of_forall fun _ _ => hact i hi
    · have h2 : IsOpen {z | ‖U z-Z.q i‖ ≠ ‖z-Z.p i‖} :=
        isOpen_ne_fun (hUc.sub continuous_const).norm (continuous_id.sub continuous_const).norm
      filter_upwards [h2.mem_nhds hi] with z hz hz' using (hz hz').elim
  obtain ⟨δ,hδ,h2⟩ := Metric.eventually_nhds_iff_ball.mp (hU.and h1)
  have hc := hS.cutC_pos
  have hL := hS.L_one
  have h3 : Tendsto (fun z => ‖z-x₀‖+L*‖U z-P z‖/Z.cutC κ*L) (𝓝 x₀) (𝓝 0) := by
    have h4 : Continuous fun z => ‖z-x₀‖+L*‖U z-P z‖/Z.cutC κ*L := by fun_prop
    have h5 := h4.tendsto x₀
    simpa [hclean] using h5
  filter_upwards [h3.eventually_lt_const hδ,isOpen_ball.mem_nhds hx₀] with z hz hzb
  obtain ⟨J,hJ⟩ := h.joins z hzb
  have h4 := hJ.ext_near hS
  have h5 : 1-J.weight none ≤ L*‖U z-P z‖/Z.cutC κ := by
    rw [le_div_iff₀ hc]; exact hJ.mass_gap hS h hzb
  have h6 : J.y ∈ ball x₀ δ := by
    rw [mem_ball,dist_eq_norm]
    have h7 := norm_sub_le_norm_sub_add_norm_sub J.y z x₀
    rw [norm_sub_rev J.y z] at h7
    have h8 := mul_le_mul_of_nonneg_right h5 (by linarith : 0 ≤ L)
    linarith
  obtain ⟨h7,h8⟩ := h2 _ h6
  have h9 := J.exact_at h7 fun i hi => by
    rw [norm_sub_rev,norm_sub_rev (Z.p i)]
    exact h8 i (J.contact i hi)
  rwa [hJ.point,hJ.image] at h9

end Near

/-- Squares and small perturbations. -/
theorem sq_shift {v w : PL.𝔼 N} {t M : ℝ} (ht : 0 ≤ t) (hM : ‖v‖*‖w‖ ≤ M) :
    ‖v‖^2-2*t*M ≤ ‖v-t • w‖^2 := by
  rw [norm_sub_sq_real,inner_smul_right]
  have h1 := mul_le_mul_of_nonneg_left ((real_inner_le_norm v w).trans hM) ht
  nlinarith [sq_nonneg ‖t • w‖]

section Marks
variable {ν : PL.𝔼 n} {hν : ‖ν‖ = 1} {ε R : ℝ} {hε : 0 < ε} {hε1 : ε ≤ 1/2} {hR : 0 < R}
  {hR1 : R ≤ 1/2}

local notation "𝒮" => mkStep ν hν ε R hε hε1 hR hR1

/-- Squared distances of the centre to points of the face plane. -/
theorem ctr_sq' {W a : PL.𝔼 n} (ha : ⟪ν,a⟫ = 0) : ‖(𝒮).ctr W-a‖^2 = ‖W-a‖^2+
    2*((𝒮).σ (⟪ν,W⟫)*(R-⟪ν,W⟫))*⟪ν,W⟫+((𝒮).σ (⟪ν,W⟫)*(R-⟪ν,W⟫))^2 := by
  have h1 : (𝒮).ctr W-a = (W-a)+((𝒮).σ (⟪ν,W⟫)*(R-⟪ν,W⟫)) • ν := by
    change W+((𝒮).σ (⟪ν,W⟫)*(R-⟪ν,W⟫)) • ν-a = _
    abel
  have h2 : ⟪W-a,ν⟫ = ⟪ν,W⟫ := by rw [real_inner_comm,inner_sub_right,ha,sub_zero]
  rw [h1,norm_add_sq_real,inner_smul_right,h2,norm_smul,hν,mul_one,Real.norm_eq_abs,sq_abs]
  ring

variable (k : Kernel n) (hP : LipschitzWith 1 P) (hU : LipschitzWith 1 U) {W a : PL.𝔼 n}
include hP hU

theorem map_blend (h8 : ⟪ν,W⟫ ≤ ε^8) (b : PL.𝔼 N) : (𝒮).map k P U G W-b =
    (k.blend P U (ε^2) ((𝒮).ctr W) (ε^6*⟪ν,W⟫)-b)-
      R^3 • k.blend P U (ε^2) ((𝒮).ctr W) (ε^6*⟪ν,W⟫) := by
  clear hP hU
  rw [mkStep.map_low k P U G h8]
  change (1-R^3) • k.blend P U (ε^2) ((𝒮).ctr W) (ε^6*⟪ν,W⟫)-b = _
  module

/-- Below the cut an exact new mark is violated. -/
theorem new_violated (h8 : ⟪ν,W⟫ ≤ ε^8) (h1 : 17/20*R ≤ ⟪ν,W⟫) (h2 : ⟪ν,W⟫ ≤ 19/20*R)
    (ha : ⟪ν,a⟫ = 0) {b : PL.𝔼 N}
    (hPa : ∀ Y ∈ ball ((𝒮).ctr W) (ε^6*⟪ν,W⟫), ‖P Y-b‖ = ‖Y-a‖)
    (hUa : ∀ Y ∈ ball ((𝒮).ctr W) (ε^6*⟪ν,W⟫), ‖U Y-b‖ = ‖Y-a‖) {C M : ℝ} (hC : 0 ≤ C)
    (hgap : ε*‖U ((𝒮).ctr W)-P ((𝒮).ctr W)‖ ≤ C*(ε^6*⟪ν,W⟫)) (hε2 : (C+2)^2*ε^10 ≤ 1/25)
    (hM : ‖k.blend P U (ε^2) ((𝒮).ctr W) (ε^6*⟪ν,W⟫)-b‖*
      ‖k.blend P U (ε^2) ((𝒮).ctr W) (ε^6*⟪ν,W⟫)‖ ≤ M) (hRM : 2*M*R ≤ ε^2/50) :
    ‖W-a‖ < ‖(𝒮).map k P U G W-b‖ := by
  set r := ⟪ν,W⟫ with hr
  have hr0 : 0 < r := by linarith
  set X := (𝒮).ctr W with hX
  set μ := ε^6*r with hμ
  have hμ0 : 0 < μ := by positivity
  have hβ1 : ε^2 ≤ 1 := pow_le_one₀ hε.le (by linarith)
  have e1 := k.blend_lower hP hU hμ0 (by positivity : 0 ≤ ε^2) hβ1 hPa hUa
  have e2 := sq_shift (by positivity : 0 ≤ R^3) hM
  rw [← map_blend k hP hU (hν := hν) (hε := hε) (hε1 := hε1) (hR := hR) (hR1 := hR1) (G := G) h8 b] at e2
  have e3 : ‖k.avg P X μ-k.avg U X μ‖ ≤ ‖U X-P X‖+2*μ := by
    have q1 := k.avg_sub_le hP X hμ0.le
    have q2 := k.avg_sub_le hU X hμ0.le
    have q3 : k.avg P X μ-k.avg U X μ = (k.avg P X μ-P X)-(k.avg U X μ-U X)-(U X-P X) := by abel
    rw [q3]
    have q4 := norm_sub_le ((k.avg P X μ-P X)-(k.avg U X μ-U X)) (U X-P X)
    have q5 := norm_sub_le (k.avg P X μ-P X) (k.avg U X μ-U X)
    linarith
  have e4 : ε^2*‖k.avg P X μ-k.avg U X μ‖^2 ≤ ((C+2)*μ)^2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have q1 := mul_le_mul_of_nonneg_left e3 hε.le
    have q2 : ε*(2*μ) ≤ 2*μ := mul_le_of_le_one_left (by positivity) (by linarith)
    linarith
  have e5 : ((C+2)*μ)^2 ≤ 1/25*(ε^2*r^2) := by
    have q1 : ((C+2)*μ)^2 = (C+2)^2*ε^10*(ε^2*r^2) := by rw [hμ]; ring
    rw [q1]; exact mul_le_mul_of_nonneg_right hε2 (by positivity)
  have e6 := ctr_sq' (hν := hν) (hε := hε) (hε1 := hε1) (hR := hR) (hR1 := hR1) (W := W) ha
  rw [← hr,mkStep.σ_low (by have : 0 < ε^8 := by positivity
                            linarith),← hX] at e6
  have e7 : 17/200*(ε^2*R^2) ≤ 2*(ε^2*(R-r))*r := by
    have q1 : (1/20*R)*(17/20*R) ≤ (R-r)*r := mul_le_mul (by linarith) h1 (by positivity) (by linarith)
    have q2 := mul_le_mul_of_nonneg_left q1 (by positivity : 0 ≤ ε^2)
    linarith
  have e8 : r^2 ≤ R^2 := pow_le_pow_left₀ hr0.le (by linarith) 2
  have e9 := mul_le_mul_of_nonneg_left e8 (by positivity : 0 ≤ ε^2)
  have e10 : 2*R^3*M ≤ ε^2*R^2/50 := by
    have q1 := mul_le_mul_of_nonneg_right hRM (by positivity : 0 ≤ R^2)
    have q2 : 2*R^3*M = 2*M*R*R^2 := by ring
    rw [q2]; linarith
  have e11 : 0 < ε^2*R^2 := by positivity
  have e12 := sq_nonneg (ε^2*(R-r))
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  linarith

/-- Well above the cut new marks are inactive. -/
theorem new_inactive (h1 : 11/10*R ≤ ⟪ν,W⟫) (ha : ⟪ν,a⟫ = 0) {b : PL.𝔼 N}
    (hPa : ∀ Y, ‖P Y-b‖ ≤ ‖Y-a‖) (hUa : ∀ Y, ‖U Y-b‖ ≤ ‖Y-a‖) {c M : ℝ} (hc0 : 0 ≤ c) (hc : c < 1)
    (hG : ‖G ((𝒮).ctr W)-b‖ ≤ c*‖(𝒮).ctr W-a‖+ε^20) (hε2 : 5*ε^2 < 1-c)
    (hM : ‖b‖^2 ≤ M) (hRM : 2*M*R ≤ ε^2/50) : ‖(𝒮).map k P U G W-b‖ < ‖W-a‖ := by
  set r := ⟪ν,W⟫ with hr
  have hr0 : 0 < r := by linarith
  set X := (𝒮).ctr W with hX
  have hβ1 : ε^2 ≤ 1/4 := by nlinarith
  have hε8 : 0 < ε^8 := by positivity
  have hM0 : 0 ≤ M := (sq_nonneg _).trans hM
  have hWa : r ≤ ‖W-a‖ := by
    have q := abs_real_inner_le_norm ν (W-a)
    rw [hν,one_mul,inner_sub_right,ha,sub_zero] at q
    exact (le_abs_self _).trans q
  have hε20 : ε^20 ≤ ε^2*ε^8 := by
    have : ε^2*ε^8 = ε^10 := by ring
    rw [this]; exact pow_le_pow_of_le_one hε.le (by linarith) (by norm_num)
  rcases le_or_gt (2*ε^8) r with h2 | h2
  · -- above the layer
    have q1 := mkStep.ctr_sub (hν := hν) (hε := hε) (hε1 := hε1) (hR := hR) (hR1 := hR1) (W := W)
      hr0 (by change R ≤ 2*r; linarith)
    have q2 := norm_sub_le_norm_sub_add_norm_sub X W a
    rw [mkStep.map_high k P U G h2]
    refine hG.trans_lt ?_
    have q3 : c*‖X-a‖ ≤ c*‖W-a‖+4*ε^10 := by
      have := mul_le_mul_of_nonneg_left q2 hc0
      have q4 : c*‖X-W‖ ≤ ‖X-W‖ := mul_le_of_le_one_left (norm_nonneg _) hc.le
      linarith
    have q5 : 5*ε^2*ε^8 < (1-c)*‖W-a‖ :=
      mul_lt_mul' hε2.le (by linarith) hε8.le (by linarith)
    have q6 : ε^10 = ε^2*ε^8 := by ring
    linarith
  -- the squared distance of the centre
  have e6 := ctr_sq' (hν := hν) (hε := hε) (hε1 := hε1) (hR := hR) (hR1 := hR1) (W := W) ha
  rw [← hr,mkStep.σ_low h2.le,← hX] at e6
  have e7 : ‖X-a‖^2 ≤ ‖W-a‖^2-ε^2*r^2/11 := by
    have q1 : r/11 ≤ r-R := by linarith
    have q2 : (ε^2*(R-r))^2 = ε^2*(ε^2*((r-R)*(r-R))) := by ring
    have q3 : (r-R)*(r-R) ≤ (r-R)*r := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have q4 : 0 ≤ (r-R)*r := mul_nonneg (by linarith) hr0.le
    have q5 : ε^2*((r-R)*(r-R)) ≤ (r-R)*r :=
      (mul_le_mul_of_nonneg_left q3 (by positivity)).trans (mul_le_of_le_one_left q4 (by linarith))
    have q6 := mul_le_mul_of_nonneg_left q5 (by positivity : 0 ≤ ε^2)
    have q7 : r/11*r ≤ (r-R)*r := mul_le_mul_of_nonneg_right q1 hr0.le
    have q8 := mul_le_mul_of_nonneg_left q7 (by positivity : 0 ≤ ε^2)
    rw [e6,q2]
    have q9 : 2*(ε^2*(R-r))*r = -(2*(ε^2*((r-R)*r))) := by ring
    rw [q9]
    have q10 : ε^2*(r/11*r) = ε^2*r^2/11 := by ring
    linarith
  -- the mollified part
  set μ := ε^6*r with hμ
  set B := k.blend P U (ε^2) X μ with hB
  have e1 := k.blend_upper hP hU X μ (by positivity : 0 ≤ ε^2) (by linarith : ε^2 ≤ 1) hPa hUa
  have e2 := mul_nonneg (by linarith : 0 ≤ 1-ε^2) (k.mean_nonneg hP X μ hPa)
  have e3 : ‖B-b‖^2 ≤ ‖X-a‖^2+μ^2 := by linarith
  have hR3 : 0 ≤ R^3 := by positivity
  have hR31 : R^3 ≤ 1 := pow_le_one₀ hR.le (by linarith)
  have e4 : ‖(1-R^3) • B-b‖^2 ≤ ‖X-a‖^2+μ^2+R^3*M := by
    have q1 : (1-R^3) • B-b = (1-R^3) • (B-b)+R^3 • (0-b) := by module
    rw [q1]
    refine (RandomIsom.norm_combo_sq (B-b) (0-b) hR3 hR31).trans ?_
    rw [zero_sub,norm_neg]
    have q2 := mul_le_mul_of_nonneg_left hM hR3
    have q3 := mul_le_mul_of_nonneg_left e3 (by linarith : 0 ≤ 1-R^3)
    have q4 : 0 ≤ R^3*(‖X-a‖^2+μ^2) := by positivity
    linarith
  have e8 : μ^2 ≤ ε^2*r^2/100 := by
    have q1 : μ^2 = ε^10*(ε^2*r^2) := by rw [hμ]; ring
    have q2 : ε^10 ≤ (1/2:ℝ)^10 := pow_le_pow_left₀ hε.le hε1 10
    norm_num at q2
    have q3 : 0 ≤ ε^2*r^2 := by positivity
    rw [q1]; nlinarith
  have e9 : R^3*M ≤ ε^2*r^2/100 := by
    have q1 : R^3*M = (2*M*R)*R^2/2 := by ring
    have q2 : R^2 ≤ r^2 := pow_le_pow_left₀ hR.le (by linarith) 2
    have q3 := mul_le_mul hRM q2 (sq_nonneg _) (by positivity)
    rw [q1]; linarith
  have e10 : 0 < ε^2*r^2 := by positivity
  -- the smooth strip
  set χ := (𝒮).χ r with hχdef
  have hχ0 : 0 ≤ χ := (𝒮).χ_nonneg _
  have hχ1 : χ ≤ 1 := (𝒮).χ_le _
  have e11 : χ*‖G X-b‖^2 ≤ χ*(‖X-a‖^2+μ^2+R^3*M) := by
    rcases hχ0.eq_or_lt with h0 | h0
    · rw [← h0,zero_mul,zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ hχ0
    have q0 : ε^8 < r := by
      by_contra hh
      exact h0.ne' (mkStep.χ_low (not_lt.mp hh))
    have q1 : (1-ε^2)*r ≤ ‖X-a‖ := by
      have q := abs_real_inner_le_norm ν (X-a)
      rw [hν,one_mul,inner_sub_right,ha,sub_zero] at q
      refine le_trans ?_ ((le_abs_self _).trans q)
      have q2 : ⟪ν,X⟫ = r+ε^2*(R-r) := by
        rw [hX]
        change ⟪ν,W+((𝒮).σ (⟪ν,W⟫)*(R-⟪ν,W⟫)) • ν⟫ = _
        rw [inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,hν,← hr,mkStep.σ_low h2.le]
        ring
      rw [q2]
      have : 0 ≤ ε^2*R := by positivity
      linarith
    have q3 : 1/2*ε^8 ≤ ‖X-a‖ := by
      refine le_trans ?_ q1
      exact mul_le_mul (by linarith) q0.le hε8.le (by linarith)
    have q4 : ε^20 ≤ (1-c)*‖X-a‖ := by
      have q5 : 5*ε^2*(1/2*ε^8) ≤ (1-c)*‖X-a‖ := mul_le_mul hε2.le q3 (by positivity) (by linarith)
      have q6 : 0 ≤ ε^2*ε^8 := by positivity
      linarith
    have q5 : ‖G X-b‖ ≤ ‖X-a‖ := by linarith
    have q6 := pow_le_pow_left₀ (norm_nonneg _) q5 2
    have q7 : 0 ≤ R^3*M := by positivity
    linarith [sq_nonneg μ]
  have e12 : ‖(𝒮).map k P U G W-b‖^2 ≤ ‖X-a‖^2+μ^2+R^3*M := by
    have q1 : (𝒮).map k P U G W-b = (1-χ) • ((1-R^3) • B-b)+χ • (G X-b) := by
      change (1-χ) • ((1-R^3) • B)+χ • G X-b = _
      module
    rw [q1]
    refine (RandomIsom.norm_combo_sq _ _ hχ0 hχ1).trans ?_
    have q2 := mul_le_mul_of_nonneg_left e4 (by linarith : 0 ≤ 1-χ)
    linarith
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  linarith

/-- The mean defect of an active new mark near the cut. -/
theorem new_defect (h8 : ⟪ν,W⟫ ≤ ε^8) (h1 : 17/20*R ≤ ⟪ν,W⟫) (h2 : ⟪ν,W⟫ ≤ 11/10*R)
    (ha : ⟪ν,a⟫ = 0) {b : PL.𝔼 N} (hPa : ∀ Y, ‖P Y-b‖ ≤ ‖Y-a‖) (hUa : ∀ Y, ‖U Y-b‖ ≤ ‖Y-a‖)
    {M : ℝ} (hM : ‖b‖^2 ≤ M)
    (hact : ‖W-a‖ ≤ ‖(𝒮).map k P U G W-b‖) :
    ∫ z, (‖(𝒮).ctr W+(ε^6*⟪ν,W⟫) • z-a‖^2-‖P ((𝒮).ctr W+(ε^6*⟪ν,W⟫) • z)-b‖^2) ∂k.law ≤
      (10+4*M)*R*(ε^6*⟪ν,W⟫)/ε^6 := by
  set r := ⟪ν,W⟫ with hr
  have hr0 : 0 < r := by linarith
  set X := (𝒮).ctr W with hX
  set μ := ε^6*r with hμ
  have hβ1 : ε^2 ≤ 1/4 := by nlinarith
  have hM0 : 0 ≤ M := (sq_nonneg _).trans hM
  have e1 := k.blend_upper hP hU X μ (by positivity : 0 ≤ ε^2) (by linarith : ε^2 ≤ 1) hPa hUa
  have e2 := k.mean_nonneg hP X μ hPa
  have hR3 : 0 ≤ R^3 := by positivity
  have hR31 : R^3 ≤ 1 := pow_le_one₀ hR.le (by linarith)
  have e3 : ‖(𝒮).map k P U G W-b‖^2 ≤ ‖k.blend P U (ε^2) X μ-b‖^2+R^3*M := by
    rw [mkStep.map_low k P U G h8]
    have q1 : (𝒮).core k P U W-b = (1-R^3) • (k.blend P U (ε^2) X μ-b)+R^3 • (0-b) := by
      change (1-R^3) • k.blend P U (ε^2) X μ-b = _
      module
    rw [q1]
    refine (RandomIsom.norm_combo_sq _ (0-b) hR3 hR31).trans ?_
    rw [zero_sub,norm_neg]
    have q2 := mul_le_mul_of_nonneg_left hM hR3
    have q3 : (1-R^3)*‖k.blend P U (ε^2) X μ-b‖^2 ≤ ‖k.blend P U (ε^2) X μ-b‖^2 :=
      mul_le_of_le_one_left (sq_nonneg _) (by linarith)
    linarith
  have e4 := pow_le_pow_left₀ (norm_nonneg _) hact 2
  have e6 := ctr_sq' (hν := hν) (hε := hε) (hε1 := hε1) (hR := hR) (hR1 := hR1) (W := W) ha
  rw [← hr,mkStep.σ_low (by have : 0 < ε^8 := by positivity
                            linarith),← hX] at e6
  have e7 : 2*(ε^2*(R-r))*r+(ε^2*(R-r))^2 ≤ 2*(r*R) := by
    have q0 : |R-r| ≤ R := by rw [abs_le]; constructor <;> linarith
    have q1 : (R-r)*r ≤ r*R := by nlinarith
    have q2 : (R-r)^2 ≤ R^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) q0 2
    have q3 : R^2 ≤ 2*(r*R) := by nlinarith
    have q4 : 0 ≤ r*R := by positivity
    have q5 : ε^2*((R-r)*r) ≤ 1/4*(r*R) :=
      (mul_le_mul_of_nonneg_left q1 (by positivity)).trans (mul_le_mul_of_nonneg_right hβ1 q4)
    have q6 : (ε^2)^2*(R-r)^2 ≤ 1/4*(2*(r*R)) := by
      refine mul_le_mul ?_ (q2.trans q3) (sq_nonneg _) (by norm_num)
      nlinarith [sq_nonneg ε]
    have q7 : (ε^2*(R-r))^2 = (ε^2)^2*(R-r)^2 := by ring
    rw [q7]; linarith
  have e8 : μ^2 ≤ 2*(r*R) := by
    have q1 : μ^2 = ε^12*(r*r) := by rw [hμ]; ring
    have q2 : ε^12 ≤ 1 := pow_le_one₀ hε.le (by linarith)
    have q3 : r*r ≤ 2*(r*R) := by nlinarith
    rw [q1]
    exact (mul_le_of_le_one_left (by positivity) q2).trans q3
  have e9 : R^3*M ≤ M*(r*R) := by
    have q1 : R^2 ≤ r := by nlinarith
    have q2 : 0 ≤ M*R := by positivity
    have q3 := mul_le_mul_of_nonneg_left q1 q2
    have q4 : R^3*M = M*R*R^2 := by ring
    rw [q4]; linarith
  have e10 : (10+4*M)*R*μ/ε^6 = (10+4*M)*(r*R) := by rw [hμ]; field_simp
  rw [e10]
  have e11 : 0 ≤ (r*R) := by positivity
  have e13 : 0 ≤ M*(r*R) := by positivity
  have e12 : 1/2*(∫ z, (‖X+μ • z-a‖^2-‖P (X+μ • z)-b‖^2) ∂k.law) ≤
      (1-ε^2)*(∫ z, (‖X+μ • z-a‖^2-‖P (X+μ • z)-b‖^2) ∂k.law) :=
    mul_le_mul_of_nonneg_right (by linarith) e2
  linarith

end Marks
end ContactCenter
end PL
