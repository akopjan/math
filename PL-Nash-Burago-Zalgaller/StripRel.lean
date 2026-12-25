module

public import StripCover

@[expose] public section

/-! The value of a join relative to the short map itself (§9, (41)–(42)). The
slopes of the map near `t₀` stay away from the contact isometry on the span of
the active marks. -/

noncomputable section
open Set Metric Topology Filter
open scoped BigOperators RealInnerProductSpace
namespace PL
namespace ContactCenter
variable {n N : ℕ} {ι : Type} [Fintype ι] (Z : ContactCenter n N ι)

/-- Span of the active marks seen from `t₀`. -/
def span : Submodule ℝ (PL.𝔼 n) := Submodule.span ℝ {v | ∃ i, Z.Act i ∧ v = Z.p i-Z.t₀}

/-- Integrated form of the lower bound for the difference of the slopes of `U`
and the contact isometry. -/
def Inv (κ ρ : ℝ) (U : PL.𝔼 n → PL.𝔼 N) : Prop :=
  ∀ s ∈ Z.span, ∀ y w : PL.𝔼 n, ∀ τ : ℝ, 0 ≤ τ → y ∈ ball Z.t₀ ρ → y+τ • w ∈ ball Z.t₀ ρ →
    ⟪Z.V s,U (y+τ • w)-U y⟫ ≤ τ*((1-κ)*‖s‖^2+‖s‖*‖w-s‖)

/-- Lower bound for vectors on which the functional equals one. -/
def height : ℝ := 1/(‖Z.ell‖+1)

theorem height_pos : 0 < Z.height := by unfold height; positivity

theorem height_le {s : PL.𝔼 n} (h : Z.ell s = 1) : Z.height ≤ ‖s‖ := by
  have h1 := Z.ell.le_opNorm s
  rw [h,norm_one] at h1
  unfold height
  rw [div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg s]

variable {Z} {f : PL.𝔼 n → PL.𝔼 N}

section
variable (J : MarkedJoin Z.p Z.q f) (hu : 0 < 1-J.weight none)
  (hact : ∀ i, 0 < J.weight (some i) → Z.Act i)
include hu hact

theorem avg_sub_center : J.avgP-Z.t₀ = ∑ i, ((1-J.weight none)⁻¹*J.weight (some i)) • (Z.p i-Z.t₀) := by
  unfold MarkedJoin.avgP
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,J.avg_sum hu,one_smul]

theorem avg_mem_span : J.avgP-Z.t₀ ∈ Z.span := by
  rw [avg_sub_center J hu hact]
  refine Submodule.sum_mem _ fun i _ => ?_
  rcases (J.nonneg (some i)).eq_or_lt with h | h
  · rw [← h,mul_zero,zero_smul]; exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hact i h,rfl⟩)

theorem avg_isometry : Z.V (J.avgP-Z.t₀) = J.avgQ-Z.z₀ := by
  rw [avg_sub_center J hu hact,map_sum]
  have h1 : J.avgQ-Z.z₀ = ∑ i, ((1-J.weight none)⁻¹*J.weight (some i)) • (Z.q i-Z.z₀) := by
    unfold MarkedJoin.avgQ
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,J.avg_sum hu,one_smul]
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  rcases (J.nonneg (some i)).eq_or_lt with h | h
  · rw [← h,mul_zero,zero_smul,zero_smul]
  · rw [Z.V_eq i (hact i h)]

theorem avg_height : Z.ell (J.avgP-Z.t₀) = 1 := by
  rw [avg_sub_center J hu hact,map_sum]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (J.avg_sum hu)
  rw [map_smul,smul_eq_mul]
  rcases (J.nonneg (some i)).eq_or_lt with h | h
  · rw [← h,mul_zero,zero_mul]
  · rw [Z.ell_eq i (hact i h),mul_one]

/-- The second inequality of (41). -/
theorem value_gap {κ ρ : ℝ} (hκ : 0 < κ) (hf : Z.Inv κ ρ f) (hy : J.y ∈ ball Z.t₀ ρ)
    (hx : J.point ∈ ball Z.t₀ ρ) (hfl : ‖f J.point-f J.y‖ ≤ ‖J.point-J.y‖)
    (ha : ‖J.y-Z.t₀‖ ≤ Z.height)
    (hab : 3*‖J.y-Z.t₀‖+2*‖f J.y-Z.z₀‖ ≤ κ*Z.height/2) :
    J.weight none*(1-J.weight none)*(κ*Z.height^2/2) ≤ ⟪J.image-J.avgQ,f J.point-J.image⟫ := by
  set u := 1-J.weight none with hudef
  set s := J.avgP-Z.t₀
  have hs := avg_mem_span J hu hact
  have hsσ : Z.height ≤ ‖s‖ := Z.height_le (avg_height J hu hact)
  have hV := avg_isometry J hu hact
  have hσ := Z.height_pos
  let w := J.avgP-J.y
  have hpy : J.point-J.y = u • w := by
    have h := J.point_avg hu J.y
    rw [sub_self,smul_zero,zero_add] at h; exact h
  have hiy : J.image-f J.y = u • (J.avgQ-f J.y) := by
    have h := J.image_avg hu (f J.y)
    rw [sub_self,smul_zero,zero_add] at h; exact h
  have hd : ‖J.avgQ-f J.y‖ = ‖w‖ := by
    have h := J.avg_contact hu
    rw [norm_sub_rev,h,norm_sub_rev]
  have h1 := hf s hs J.y w u hu.le hy (by rw [← hpy]; simpa using hx)
  rw [← hpy,add_sub_cancel] at h1
  have hws : ‖w-s‖ = ‖J.y-Z.t₀‖ := by
    have : w-s = -(J.y-Z.t₀) := by change J.avgP-J.y-(J.avgP-Z.t₀) = _; abel
    rw [this,norm_neg]
  rw [hws] at h1
  set a := ‖J.y-Z.t₀‖
  set b := ‖f J.y-Z.z₀‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have h2 : ⟪J.avgQ-f J.y,f J.point-f J.y⟫ ≤ u*((1-κ)*‖s‖^2+‖s‖*a)+b*(u*‖w‖) := by
    have h3 : J.avgQ-f J.y = Z.V s-(f J.y-Z.z₀) := by rw [hV]; abel
    rw [h3,inner_sub_left]
    have h4 := abs_real_inner_le_norm (f J.y-Z.z₀) (f J.point-f J.y)
    have h5 : ‖f J.point-f J.y‖ ≤ u*‖w‖ := by
      refine hfl.trans ?_
      rw [hpy,norm_smul,Real.norm_of_nonneg hu.le]
    have h6 := mul_le_mul_of_nonneg_left h5 hb0
    linarith [neg_abs_le ⟪f J.y-Z.z₀,f J.point-f J.y⟫]
  have h3 : J.image-J.avgQ = -(J.weight none) • (J.avgQ-f J.y) := by
    have h4 : J.image-J.avgQ = (J.image-f J.y)-(J.avgQ-f J.y) := by abel
    rw [h4,hiy,hudef,sub_smul,one_smul,neg_smul]; abel
  have h4 : f J.point-J.image = (f J.point-f J.y)-u • (J.avgQ-f J.y) := by rw [← hiy]; abel
  rw [h3,h4,inner_smul_left,inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,hd]
  simp only [conj_trivial]
  have hw1 : ‖s‖-a ≤ ‖w‖ := by
    have h5 : s = w-(w-s) := by abel
    have h6 := norm_sub_le w (w-s)
    rw [← h5,hws] at h6; linarith
  have hw2 : ‖w‖ ≤ ‖s‖+a := by
    have h6 := norm_add_le s (w-s)
    rw [add_sub_cancel,hws] at h6; exact h6
  have hsa : a ≤ ‖s‖ := ha.trans hsσ
  have hw3 : ‖s‖^2-2*‖s‖*a ≤ ‖w‖^2 := by nlinarith
  have hw4 : b*‖w‖ ≤ 2*b*‖s‖ := by nlinarith
  have hab' : 3*a+2*b ≤ κ*‖s‖/2 := hab.trans (by nlinarith)
  have hs2 : κ*Z.height^2/2 ≤ κ*‖s‖^2/2 := by nlinarith
  have h5 : κ*‖s‖^2/2 ≤ ‖w‖^2-((1-κ)*‖s‖^2+‖s‖*a)-b*‖w‖ := by nlinarith [norm_nonneg s]
  have h6 : u*(κ*Z.height^2/2) ≤ u*‖w‖^2-⟪J.avgQ-f J.y,f J.point-f J.y⟫ := by
    have := mul_le_mul_of_nonneg_left (hs2.trans h5) hu.le
    nlinarith
  have h7 := mul_le_mul_of_nonneg_left h6 (J.nonneg none)
  nlinarith

end

section
variable {E F κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype κ] {p : κ → E} {q : κ → F} {g : E → F}
  (J : MarkedJoin p q g) (hu : 0 < 1-J.weight none)
include hu

/-- The first inequality of (41). -/
theorem value_close (hfl : ‖g J.point-g J.y‖ ≤ ‖J.point-J.y‖) :
    ‖g J.point-J.image‖ ≤ 2*(1-J.weight none)*‖J.y-J.avgP‖ := by
  have hpy : J.point-J.y = (1-J.weight none) • (J.avgP-J.y) := by
    have h := J.point_avg hu J.y
    rw [sub_self,smul_zero,zero_add] at h; exact h
  have hiy : J.image-g J.y = (1-J.weight none) • (J.avgQ-g J.y) := by
    have h := J.image_avg hu (g J.y)
    rw [sub_self,smul_zero,zero_add] at h; exact h
  have h1 : g J.point-J.image = (g J.point-g J.y)-(J.image-g J.y) := by abel
  have h2 : ‖J.image-g J.y‖ = (1-J.weight none)*‖J.y-J.avgP‖ := by
    rw [hiy,norm_smul,Real.norm_of_nonneg hu.le,norm_sub_rev,J.avg_contact hu]
  have h3 : ‖J.point-J.y‖ = (1-J.weight none)*‖J.y-J.avgP‖ := by
    rw [hpy,norm_smul,Real.norm_of_nonneg hu.le,norm_sub_rev]
  rw [h1]
  have := norm_sub_le (g J.point-g J.y) (J.image-g J.y)
  linarith

/-- Estimate (42). -/
theorem defect_le {x' : E} {Y : F} (h1 : ‖Y-g J.y‖ ≤ ‖x'-J.y‖) (h2 : ‖Y-J.avgQ‖ ≤ ‖x'-J.avgP‖)
    (hs : ‖x'-J.point‖ ≤ J.weight none*‖J.y-J.avgP‖) :
    ‖x'-J.avgP‖^2-‖Y-J.avgQ‖^2 ≤ ‖x'-J.point‖^2/(1-J.weight none) := by
  set u := 1-J.weight none with hudef
  have hpp : J.point-J.avgP = (1-u) • (J.y-J.avgP) := by
    have h := J.point_avg hu J.avgP
    rw [sub_self,smul_zero,add_zero] at h
    rw [h,hudef,sub_sub_cancel]
  have hx : (1-u) • (J.y-J.avgP)+(x'-J.point) = x'-J.avgP := by rw [← hpp]; abel
  have hy : x'-J.y = -(u • (J.y-J.avgP)-(x'-J.point)) := by
    have h3 : x'-J.y = (x'-J.point)+(J.point-J.avgP)-(J.y-J.avgP) := by abel
    rw [h3,hpp,sub_smul,one_smul]; abel
  have h := contact_defect_quadratic J.avgP J.y (x'-J.point) J.avgQ Y u hu (by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul,Real.norm_of_nonneg hu.le]
      have : u*‖J.y-J.avgP‖+J.weight none*‖J.y-J.avgP‖ = ‖J.y-J.avgP‖ := by rw [hudef]; ring
      linarith)
    (by
      rw [hy,norm_neg] at h1
      have h3 := norm_sub_le_norm_sub_add_norm_sub (g J.y) Y J.avgQ
      rw [J.avg_contact hu,norm_sub_rev (g J.y)] at h3
      linarith)
    (by rw [hx]; exact h2)
  rw [hx] at h
  exact h.2

end
end ContactCenter
end PL