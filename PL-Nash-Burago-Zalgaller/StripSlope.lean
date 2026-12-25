module

public import StripPosition

@[expose] public section

/-! Condition (27) for the blended map where most random pieces are exact
(§10). The blended map is `(1-χ) 𝓑+χ G`; the weight `χ` is small here. -/

noncomputable section
open Set Metric Topology Filter MeasureTheory
open scoped BigOperators RealInnerProductSpace
namespace PL
namespace RandomIsom

/-- A contact vector on one exact piece. -/
theorem good_vector {n N : ℕ} {ι : Type*} (s : Finset ι) {p : ι → PL.𝔼 n} {q : ι → PL.𝔼 N}
    (c : ι → ℝ) {W Y Zω ν : PL.𝔼 n} {F PY : PL.𝔼 N} {r δ R b : ℝ} {A : PL.𝔼 n →L[ℝ] PL.𝔼 N}
    (hν : ‖ν‖ = 1) (hr : 0 < r) (hR : |R| ≤ 2*r) (hδ : 0 ≤ δ) (hb : 0 ≤ b)
    (hp : ∀ i ∈ s, ⟪p i-W,ν⟫ = -r) (hY : Y = W+(δ*(R-r)) • ν+(b*r) • Zω) (hZ : ‖Zω‖ ≤ 1)
    (hA : ∀ v, ‖A v‖ = ‖v‖) (hg : ∀ i ∈ s, A (p i-Y) = q i-PY) {z : PL.𝔼 n}
    (hz : z = ∑ i ∈ s, c i • (p i-W)) :
    ‖A (z-(δ*⟪z,ν⟫) • ν)-∑ i ∈ s, c i • (q i-F)‖ ≤ |⟪z,ν⟫| * (2*δ+b+‖PY-F‖/r) := by
  set S := ∑ i ∈ s, c i with hS
  have h1 : ⟪z,ν⟫ = -(S*r) := by
    rw [hz,sum_inner,hS,Finset.sum_mul,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [real_inner_smul_left,hp i hi]; ring
  have h2 : ∑ i ∈ s, c i • (p i-Y) = z-S • (Y-W) := by
    rw [hz,hS,Finset.sum_smul,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_sub]; congr 1; abel
  have h3 : ∑ i ∈ s, c i • (q i-PY) = (∑ i ∈ s, c i • (q i-F))-S • (PY-F) := by
    rw [hS,Finset.sum_smul,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_sub]; congr 1; abel
  have h4 : A (z-S • (Y-W)) = (∑ i ∈ s, c i • (q i-F))-S • (PY-F) := by
    rw [← h2,← h3,map_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [map_smul,hg i hi]
  have h5 : A (z-(δ*⟪z,ν⟫) • ν)-∑ i ∈ s, c i • (q i-F) =
      A ((S*(δ*R)) • ν+(S*(b*r)) • Zω)-S • (PY-F) := by
    have h6 : z-(δ*⟪z,ν⟫) • ν = (z-S • (Y-W))+((S*(δ*R)) • ν+(S*(b*r)) • Zω) := by
      rw [hY,h1]; module
    rw [h6,map_add,h4]; abel
  rw [h5]
  have h7 : |⟪z,ν⟫| = |S| * r := by rw [h1,abs_neg,abs_mul,abs_of_pos hr]
  refine (norm_sub_le _ _).trans ?_
  rw [hA,norm_smul,Real.norm_eq_abs,h7]
  have h8 : ‖(S*(δ*R)) • ν+(S*(b*r)) • Zω‖ ≤ |S| * (δ*(2*r))+|S| * (b*r) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,hν,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul S (δ*R),abs_mul δ,abs_mul S (b*r),
      abs_of_nonneg hδ,abs_of_nonneg (mul_nonneg hb hr.le)]
    refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR hδ) (abs_nonneg _)) ?_
    exact mul_le_of_le_one_right (by positivity) hZ
  have h9 : |S| * r*(2*δ+b+‖PY-F‖/r) = |S| * (δ*(2*r))+|S| * (b*r)+|S| * ‖PY-F‖ := by
    field_simp
  rw [h9]
  linarith

theorem slope_real {E t a d s χ g₀ δ ω₀ : ℝ} (hE : 0 ≤ E) (hδ : 0 < δ) (hω : 0 ≤ ω₀) (hχ : 0 ≤ χ)
    (hg : 0 < g₀) : (E*t+2*s*d+ω₀*a+2*χ*a)^2 ≤
      16*((E^2/δ+s^2+ω₀+χ/g₀)*(d^2+δ*t^2+ω₀*a^2+χ*g₀*a^2)) := by
  have h3 : (E*t+2*s*d+ω₀*a+2*χ*a)^2 ≤ 4*((E*t)^2+(2*s*d)^2+(ω₀*a)^2+(2*χ*a)^2) := by
    nlinarith [sq_nonneg (E*t-2*s*d),sq_nonneg (E*t-ω₀*a),sq_nonneg (E*t-2*χ*a),
      sq_nonneg (2*s*d-ω₀*a),sq_nonneg (2*s*d-2*χ*a),sq_nonneg (ω₀*a-2*χ*a)]
  have e1 : (E*t)^2 = (E^2/δ)*(δ*t^2) := by field_simp
  have e2 : (2*s*d)^2 = 4*(s^2*d^2) := by ring
  have e3 : (ω₀*a)^2 = ω₀*(ω₀*a^2) := by ring
  have e4 : (2*χ*a)^2 = 4*((χ/g₀)*(χ*g₀*a^2)) := by field_simp; ring
  rw [e1,e2,e3,e4] at h3
  have a1 : 0 ≤ E^2/δ := by positivity
  have a2 : 0 ≤ s^2 := by positivity
  have a4 : 0 ≤ χ/g₀ := by positivity
  have b1 : 0 ≤ d^2 := by positivity
  have b2 : 0 ≤ δ*t^2 := by positivity
  have b3 : 0 ≤ ω₀*a^2 := by positivity
  have b4 : 0 ≤ χ*g₀*a^2 := by positivity
  generalize E^2/δ = A1 at *
  generalize s^2 = A2 at *
  generalize χ/g₀ = A4 at *
  generalize d^2 = B1 at *
  generalize δ*t^2 = B2 at *
  generalize ω₀*a^2 = B3 at *
  generalize χ*g₀*a^2 = B4 at *
  have m1 := mul_nonneg a1 b1
  have m2 := mul_nonneg a1 b2
  have m3 := mul_nonneg a1 b3
  have m4 := mul_nonneg a1 b4
  have m5 := mul_nonneg a2 b1
  have m6 := mul_nonneg a2 b2
  have m7 := mul_nonneg a2 b3
  have m8 := mul_nonneg a2 b4
  have m9 := mul_nonneg hω b1
  have m10 := mul_nonneg hω b2
  have m11 := mul_nonneg hω b3
  have m12 := mul_nonneg hω b4
  have m13 := mul_nonneg a4 b1
  have m14 := mul_nonneg a4 b2
  have m15 := mul_nonneg a4 b3
  have m16 := mul_nonneg a4 b4
  refine h3.trans ?_
  have e : (A1+A2+ω₀+A4)*(B1+B2+B3+B4) = (A1*B1+A1*B2+A1*B3+A1*B4)+(A2*B1+A2*B2+A2*B3+A2*B4)+
      (ω₀*B1+ω₀*B2+ω₀*B3+ω₀*B4)+(A4*B1+A4*B2+A4*B3+A4*B4) := by ring
  rw [e]
  linarith

theorem cross_real {t a c χ g₀ δ e₂ : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hc : 0 ≤ c) (hχ0 : 0 ≤ χ)
    (hg0 : 0 < g₀) (hw : c^2 ≤ e₂^2*χ) (he : 96*e₂^2 ≤ g₀*δ) :
    2*(t*(a*c)) ≤ χ*g₀*a^2/2+δ*t^2/48 := by
  have h7 : g₀*(2*(t*(a*c))) ≤ g₀*(χ*g₀*a^2/2+δ*t^2/48) := by
    rcases hχ0.eq_or_lt with h0 | h0
    · have hw0 : c = 0 := by
        rw [← h0,mul_zero] at hw
        exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hw (sq_nonneg _))
      have h1 : 0 ≤ g₀*δ := (by positivity : 0 ≤ 96*e₂^2).trans he
      rw [hw0,← h0]
      have h2 : 0 ≤ g₀*δ*t^2 := mul_nonneg h1 (sq_nonneg _)
      linarith
    · have h8 : 2*(g₀*a)*(t*c) ≤ (g₀*a)^2*(χ/2)+(t*c)^2*(2/χ) := by
        have h9 : (g₀*a)^2*(χ/2)+(t*c)^2*(2/χ)-2*(g₀*a)*(t*c) = (χ*(g₀*a)-2*(t*c))^2/(2*χ) := by
          field_simp; ring
        have : 0 ≤ (χ*(g₀*a)-2*(t*c))^2/(2*χ) := by positivity
        linarith
      have h9 : (t*c)^2*(2/χ) ≤ g₀*(δ*t^2/48) := by
        rw [mul_pow,mul_div_assoc',div_le_iff₀ h0]
        have h10 := mul_le_mul_of_nonneg_left hw (sq_nonneg t)
        have h11 := mul_le_mul_of_nonneg_left he (mul_nonneg (sq_nonneg t) hχ0)
        linarith
      have h10 : (g₀*a)^2*(χ/2) = g₀*(χ*g₀*a^2/2) := by ring
      linarith
  exact le_of_mul_le_mul_left h7 hg0

variable {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {n N : ℕ}
  {A : Ω → (PL.𝔼 n →L[ℝ] PL.𝔼 N)} (h : RandomIsom ℙ A)
  {Z : Ω → PL.𝔼 n} (hZ : AEStronglyMeasurable Z ℙ) (hZ1 : ∀ᵐ ω ∂ℙ, ‖Z ω‖ ≤ 1)

/-- Derivative of the blended map in the direction `z`. -/
def layerD (ℙ : Measure Ω) (A : Ω → (PL.𝔼 n →L[ℝ] PL.𝔼 N)) (Z : Ω → PL.𝔼 n) (χ ω₀ b zr : ℝ)
    (z' : PL.𝔼 n) (g w : PL.𝔼 N) : PL.𝔼 N :=
  (1-χ) • ((1-ω₀) • ((∫ ω, A ω z' ∂ℙ)+(b*zr) • ∫ ω, A ω (Z ω) ∂ℙ))+χ • g+zr • w

theorem norm_combo_sq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (a g : F) {χ : ℝ}
    (h0 : 0 ≤ χ) (h1 : χ ≤ 1) :
    ‖(1-χ) • a+χ • g‖^2 ≤ (1-χ)*‖a‖^2+χ*‖g‖^2 := by
  have h2 : (1-χ)*‖a‖^2+χ*‖g‖^2-‖(1-χ) • a+χ • g‖^2 = χ*(1-χ)*‖a-g‖^2 := by
    rw [norm_add_sq_real,norm_sub_sq_real,norm_smul,norm_smul,inner_smul_left,inner_smul_right,
      Real.norm_of_nonneg h0,Real.norm_of_nonneg (by linarith : 0 ≤ 1-χ)]
    simp only [conj_trivial]; ring
  have h3 : 0 ≤ χ*(1-χ)*‖a-g‖^2 := mul_nonneg (mul_nonneg h0 (by linarith)) (sq_nonneg _)
  linarith

include h hZ hZ1

/-- Lower bound for the deficit of the blended derivative. -/
theorem layer_defect (hZ0 : ∫ ω, Z ω ∂ℙ = 0) {z z' : PL.𝔼 n} {zr δ b ω₀ χ g₀ e₂ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hb : b^2 ≤ δ/8) (hω0 : 0 ≤ ω₀) (hω1 : ω₀ ≤ 1/2)
    (hzr : zr^2 ≤ ‖z‖^2) (hz' : ‖z'‖^2 = ‖z‖^2-(2*δ-δ^2)*zr^2) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1/2)
    (hg0 : 0 < g₀) (hg1 : g₀ ≤ 1) {g w : PL.𝔼 N} (hg : ‖g‖^2 ≤ (1-g₀)*‖z‖^2)
    (hw : ‖w‖^2 ≤ e₂^2*χ) (he : 96*e₂^2 ≤ g₀*δ) :
    (1/32)*(h.dev z'+δ*zr^2+ω₀*‖z‖^2+χ*g₀*‖z‖^2) ≤ ‖z‖^2-‖layerD ℙ A Z χ ω₀ b zr z' g w‖^2 := by
  have h1 := h.blend_defect hZ hZ1 hZ0 z z' zr δ b ω₀ hδ0 hδ1 hb hω0 hω1 hzr hz'
  set a := (1-ω₀) • ((∫ ω, A ω z' ∂ℙ)+(b*zr) • ∫ ω, A ω (Z ω) ∂ℙ) with ha
  have hdev := h.dev_nonneg z'
  have hz0 := sq_nonneg ‖z‖
  have hzr0 := sq_nonneg zr
  set T := h.dev z'+δ*zr^2+ω₀*‖z‖^2 with hT
  have hT0 : 0 ≤ T := by positivity
  have h2 := norm_combo_sq a g hχ0 (by linarith : χ ≤ 1)
  set m := (1-χ) • a+χ • g with hm
  have h3 : ‖m‖^2 ≤ ‖z‖^2-(1-χ)*((1/8)*T)-χ*g₀*‖z‖^2 := by
    have h4 : (1-χ)*‖a‖^2 ≤ (1-χ)*(‖z‖^2-(1/8)*T) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h5 := mul_le_mul_of_nonneg_left hg hχ0
    nlinarith
  have hmz : ‖m‖ ≤ ‖z‖ := by
    refine le_of_sq_le_sq (h3.trans ?_) (norm_nonneg _)
    have : 0 ≤ (1-χ)*((1/8)*T) := mul_nonneg (by linarith) (by positivity)
    have : 0 ≤ χ*g₀*‖z‖^2 := by positivity
    linarith
  have hD : layerD ℙ A Z χ ω₀ b zr z' g w = m+zr • w := rfl
  rw [hD,norm_add_sq_real,inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have h4 : 2*(zr*⟪m,w⟫) ≤ χ*g₀*‖z‖^2/2+δ*zr^2/48 := by
    have h5 := abs_real_inner_le_norm m w
    have h6 : zr*⟪m,w⟫ ≤ |zr| * (‖z‖*‖w‖) := by
      calc _ ≤ |zr*⟪m,w⟫| := le_abs_self _
        _ = |zr| * |⟪m,w⟫| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (h5.trans (mul_le_mul_of_nonneg_right hmz (norm_nonneg _))) (abs_nonneg _)
    have h7 := cross_real (abs_nonneg zr) (norm_nonneg z) (norm_nonneg w) hχ0 hg0 hw he
    rw [sq_abs] at h7
    linarith
  have h5 : zr^2*‖w‖^2 ≤ δ*zr^2/96 := by
    have h6 : ‖w‖^2 ≤ δ/96 := by nlinarith [sq_nonneg e₂]
    nlinarith
  have h6 : (1/16)*T ≤ (1-χ)*((1/8)*T) := by nlinarith
  have h7 : δ*zr^2 ≤ T := by
    have : 0 ≤ ω₀*‖z‖^2 := by positivity
    linarith
  have h8 : 0 ≤ χ*g₀*‖z‖^2 := by positivity
  linarith

/-- Condition (27) for a contact vector `z` with image `v`. -/
theorem layer_slope (hZ0 : ∫ ω, Z ω ∂ℙ = 0) {z z' : PL.𝔼 n} {v : PL.𝔼 N} {zr δ b ω₀ χ g₀ ε e₁ e₂ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hb0 : 0 ≤ b) (hb : b^2 ≤ δ/8) (hω0 : 0 ≤ ω₀) (hω1 : ω₀ ≤ 1/2)
    (hzr : zr^2 ≤ ‖z‖^2) (hz' : ‖z'‖^2 = ‖z‖^2-(2*δ-δ^2)*zr^2) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1/2)
    (hg0 : 0 < g₀) (hg1 : g₀ ≤ 1) {g w : PL.𝔼 N} (hg : ‖g‖^2 ≤ (1-g₀)*‖z‖^2)
    (he2 : 0 ≤ e₂) (hw : ‖w‖^2 ≤ e₂^2*χ) (he : 96*e₂^2 ≤ g₀*δ) (hv : ‖v‖ = ‖z‖)
    {B : Set Ω} (hB : MeasurableSet B) (hBε : ℙ.real B ≤ ε) (hε1 : ε ≤ 1/4) (he1 : 0 ≤ e₁)
    (hgood : ∀ᵐ ω ∂ℙ, ω ∉ B → ‖A ω z'-v‖ ≤ e₁*|zr|) :
    ‖v-layerD ℙ A Z χ ω₀ b zr z' g w‖^2 ≤ 512*((2*e₁+b+e₂)^2/δ+ε+ω₀+χ/g₀)*
      (‖z‖^2-‖layerD ℙ A Z χ ω₀ b zr z' g w‖^2) := by
  have hdef := h.layer_defect hZ hZ1 hZ0 hδ0 hδ1 hb hω0 hω1 hzr hz' hχ0 hχ1 hg0 hg1 hg hw he
  have hε0 : 0 ≤ ε := measureReal_nonneg.trans hBε
  have h1 := h.slope_of_good z' v hB hBε hε1 (mul_nonneg he1 (abs_nonneg zr)) hgood
  have hdev := h.dev_nonneg z'
  set d := Real.sqrt (h.dev z') with hd
  have hd2 : d^2 = h.dev z' := Real.sq_sqrt hdev
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  set s := Real.sqrt ε with hs
  have hs2 : s^2 = ε := Real.sq_sqrt hε0
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hc := h.cross_norm_le hZ hZ1
  set a₀ := ∫ ω, A ω z' ∂ℙ
  set c₀ := ∫ ω, A ω (Z ω) ∂ℙ
  have hw1 : ‖w‖ ≤ e₂ := by
    refine le_of_sq_le_sq (hw.trans ?_) he2
    nlinarith [sq_nonneg e₂]
  have hgz : ‖g‖ ≤ ‖z‖ := by
    refine le_of_sq_le_sq (hg.trans ?_) (norm_nonneg _)
    nlinarith [sq_nonneg ‖z‖]
  set D := layerD ℙ A Z χ ω₀ b zr z' g w with hD
  have hvD : v-D = (1-χ) • ((1-ω₀) • ((v-a₀)-(b*zr) • c₀)+ω₀ • v)+χ • (v-g)-zr • w := by
    rw [hD]; unfold layerD; module
  have hzr0 := abs_nonneg zr
  have h2 : ‖v-D‖ ≤ (2*e₁+b+e₂)*|zr|+2*s*d+ω₀*‖z‖+2*χ*‖z‖ := by
    rw [hvD]
    refine (norm_sub_le _ _).trans ?_
    have h3 : ‖(1-χ) • ((1-ω₀) • ((v-a₀)-(b*zr) • c₀)+ω₀ • v)‖ ≤
        2*(e₁*|zr|)+2*s*d+b*|zr|+ω₀*‖z‖ := by
      rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ 1-χ)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans ?_
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ 1-ω₀),
        Real.norm_of_nonneg hω0,hv]
      have h4 : ‖(v-a₀)-(b*zr) • c₀‖ ≤ 2*(e₁*|zr|)+2*s*d+b*|zr| := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_sub_rev v,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hb0]
        have := mul_le_of_le_one_right (mul_nonneg hb0 hzr0) hc
        linarith
      have h5 := mul_le_of_le_one_left (norm_nonneg ((v-a₀)-(b*zr) • c₀))
        (by linarith : 1-ω₀ ≤ 1)
      linarith
    have h4 : ‖χ • (v-g)‖ ≤ 2*χ*‖z‖ := by
      rw [norm_smul,Real.norm_of_nonneg hχ0]
      have := norm_sub_le v g
      nlinarith
    have h5 : ‖zr • w‖ ≤ e₂*|zr| := by
      rw [norm_smul,Real.norm_eq_abs,mul_comm]
      exact mul_le_mul_of_nonneg_right hw1 hzr0
    have h6 := norm_add_le ((1-χ) • ((1-ω₀) • ((v-a₀)-(b*zr) • c₀)+ω₀ • v)) (χ • (v-g))
    linarith
  set E := 2*e₁+b+e₂ with hE
  have hE0 : 0 ≤ E := by positivity
  set T := h.dev z'+δ*zr^2+ω₀*‖z‖^2+χ*g₀*‖z‖^2 with hT
  set K := E^2/δ+ε+ω₀+χ/g₀ with hK
  have hK0 : 0 ≤ K := by positivity
  have h3 : ‖v-D‖^2 ≤ 16*(K*T) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    have h4 := slope_real (t := |zr|) (a := ‖z‖) (d := d) (s := s) hE0 hδ0 hω0 hχ0 hg0
    rwa [sq_abs,hd2,hs2] at h4
  have h5 : K*T ≤ K*(32*(‖z‖^2-‖D‖^2)) := mul_le_mul_of_nonneg_left (by linarith) hK0
  calc _ ≤ 16*(K*T) := h3
    _ ≤ 16*(K*(32*(‖z‖^2-‖D‖^2))) := by linarith
    _ = _ := by ring

end RandomIsom
end PL
