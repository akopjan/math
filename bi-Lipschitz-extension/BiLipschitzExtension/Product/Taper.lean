module

public import BiLipschitzExtension.Product.Compactify
public import BiLipschitzExtension.Compact.Models

@[expose] public section
noncomputable section
open Set
namespace BiLipschitzExtension

def ballDepth {n : ℕ} (a : E n) : ℝ := 1 - ‖a‖
def taper {n : ℕ} (a : E n) : ℝ := min 1 (2 * ballDepth a)

def tapered {m k : ℕ} : Set (ProdE m k) :=
  {x | x.1 ∈ Metric.ball 0 1 ∧ x.2 ∈ cube k (taper x.1)}

def compactify {m k : ℕ} (x : ProdE m k) : ProdE m k :=
  (invBall x.1, taper (invBall x.1) • x.2)

def uncompactify {m k : ℕ} (x : ProdE m k) : ProdE m k :=
  (invBall x.1, (taper x.1)⁻¹ • x.2)

theorem depth_pos {n : ℕ} {a : E n} (ha : a ∈ Metric.ball 0 1) : 0 < ballDepth a := by
  change 0 < 1 - ‖a‖
  exact sub_pos.mpr (by simpa using ha)

theorem depth_lip {n : ℕ} (a b : E n) : |ballDepth a - ballDepth b| ≤ dist a b := by
  unfold ballDepth
  rw [show 1-‖a‖-(1-‖b‖) = -(‖a‖-‖b‖) by ring,abs_neg,dist_eq_norm]
  exact abs_norm_sub_norm_le _ _

theorem taper_bounds {n : ℕ} {a : E n} (ha : a ∈ Metric.ball 0 1) :
    ballDepth a ≤ taper a ∧ taper a ≤ 2*ballDepth a := by
  unfold taper
  exact ⟨le_min (by unfold ballDepth; linarith [norm_nonneg a])
    (by linarith [depth_pos ha]),min_le_right _ _⟩

theorem taper_pos {n : ℕ} {a : E n} (ha : a ∈ Metric.ball 0 1) : 0 < taper a :=
  (depth_pos ha).trans_le (taper_bounds ha).1

theorem taper_lip {n : ℕ} (a b : E n) : |taper a-taper b| ≤ 2*dist a b := by
  have h := depth_lip a b
  obtain ⟨h1,h2⟩ := abs_le.mp h
  unfold taper
  apply abs_le.mpr
  constructor
  · by_cases h3 : 2 * ballDepth a ≤ 1 <;> by_cases h4 : 2 * ballDepth b ≤ 1
    all_goals (first | rw [min_eq_right h3,min_eq_right h4] |
        rw [min_eq_right h3,min_eq_left (le_of_not_ge h4)] |
        rw [min_eq_left (le_of_not_ge h3),min_eq_right h4] |
        rw [min_eq_left (le_of_not_ge h3),min_eq_left (le_of_not_ge h4)]) <;>
      linarith [dist_nonneg (x:=a) (y:=b)]
  · by_cases h3 : 2 * ballDepth a ≤ 1 <;> by_cases h4 : 2 * ballDepth b ≤ 1
    all_goals (first | rw [min_eq_right h3,min_eq_right h4] |
        rw [min_eq_right h3,min_eq_left (le_of_not_ge h4)] |
        rw [min_eq_left (le_of_not_ge h3),min_eq_right h4] |
        rw [min_eq_left (le_of_not_ge h3),min_eq_left (le_of_not_ge h4)]) <;>
      linarith [dist_nonneg (x:=a) (y:=b)]

variable {m k : ℕ}

theorem compactify_mem {x : ProdE m k} (hx : x ∈ upper m k) :
    compactify x ∈ tapered := by
  have ha := half_invBall hx.1
  refine ⟨ha,?_⟩
  intro i
  have hi := hx.2 i
  change |taper (invBall x.1) * x.2 i| < taper (invBall x.1)
  rw [abs_mul,abs_of_pos (taper_pos ha)]
  exact (mul_lt_mul_of_pos_left hi (taper_pos ha)).trans_eq (mul_one _)

theorem uncompactify_mem {x : ProdE m k} (hx : x ∈ tapered) :
    uncompactify x ∈ upper m k := by
  refine ⟨ball_invBall hx.1,?_⟩
  intro i
  have hi := hx.2 i
  have ht := taper_pos hx.1
  change |(taper x.1)⁻¹ * x.2 i| < 1
  rw [abs_mul,abs_of_pos (inv_pos.mpr ht),inv_mul_eq_div,div_lt_one ht]
  exact hi

theorem uncompactify_compactify {x : ProdE m k} (hx : x ∈ upper m k) :
    uncompactify (compactify x) = x := by
  have ht := taper_pos (half_invBall hx.1)
  exact Prod.ext (invBall_involutive m _) (by
    change (taper (invBall x.1))⁻¹ • taper (invBall x.1) • x.2 = x.2
    rw [smul_smul,inv_mul_cancel₀ ht.ne',one_smul])

theorem compactify_uncompactify {x : ProdE m k} (hx : x ∈ tapered) :
    compactify (uncompactify x) = x := by
  have ht := taper_pos hx.1
  exact Prod.ext (invBall_involutive m _) (by
    change taper (invBall (invBall x.1)) • (taper x.1)⁻¹ • x.2 = x.2
    rw [invBall_involutive m,smul_smul,mul_inv_cancel₀ ht.ne',one_smul])

theorem cube_norm_bound {k : ℕ} {z : E k} (hz : z ∈ cube k 1) : ‖z‖ ≤ (k:ℝ)+1 := by
  have h : ∑ i : Fin k, (z i)^2 ≤ ∑ _i : Fin k, (1:ℝ) :=
    Finset.sum_le_sum fun i _ => by
      have ha := abs_lt.mp (hz i)
      nlinarith [mul_nonneg (sub_nonneg.mpr ha.2.le) (by linarith [ha.1] : 0 ≤ 1+z i)]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  have hn := EuclideanSpace.real_norm_sq_eq z
  rw [← hn] at h
  by_contra! hn'
  have hp : 0 ≤ (k:ℝ) := by positivity
  nlinarith [mul_pos (sub_pos.mpr hn') (show 0 < ‖z‖ + ((k:ℝ)+1) by positivity)]

/-- Comparison in the longitudinal variables. The height restriction plays no role. -/
theorem taper_longitudinal {z w : E k} (a b : E (m+1)) (hw : w ∈ cube k 1)
    (ha : a ∈ Metric.ball 0 1) :
    ballDepth a * dist z w ≤ dist (taper a • z) (taper b • w)+
      2*((k:ℝ)+1)*dist a b ∧
    dist (taper a • z) (taper b • w) ≤
      2*ballDepth a * dist z w+2*((k:ℝ)+1)*dist a b := by
  have ht := taper_pos ha
  have hw' := cube_norm_bound hw
  have hdelta : dist (taper a • w) (taper b • w) ≤ 2*((k:ℝ)+1)*dist a b := by
    rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs]
    have hmul := mul_le_mul (taper_lip a b) hw' (norm_nonneg w) (by positivity : 0 ≤ 2*dist a b)
    linarith only [hmul]
  have h₁ := dist_triangle (taper a • z) (taper b • w) (taper a • w)
  rw [dist_comm (taper b • w) (taper a • w),dist_smul₀,Real.norm_eq_abs,abs_of_pos ht] at h₁
  have h₂ := dist_triangle (taper a • z) (taper a • w) (taper b • w)
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos ht] at h₂
  obtain ⟨hl,hu⟩ := taper_bounds ha
  constructor
  · linarith [mul_le_mul_of_nonneg_right hl (dist_nonneg (x:=z) (y:=w))]
  · linarith [mul_le_mul_of_nonneg_right hu (dist_nonneg (x:=z) (y:=w))]

/-- Estimates for the compactification in the product metric. -/
theorem compactify_near {x y : ProdE m k} (hx : x ∈ upper m k) (hy : y ∈ upper m k)
    (h : dist x.1 y.1 ≤ height x.1/2) :
    ballDepth (compactify x).1 * sd x x y ≤ (2*(k:ℝ)+4) * dist (compactify x) (compactify y) ∧
    dist (compactify x) (compactify y) ≤ (4*(k:ℝ)+6)*ballDepth (compactify x).1 * sd x x y := by
  let d := ballDepth (invBall x.1)
  let a := dist (invBall x.1) (invBall y.1)
  let b := dist (taper (invBall x.1) • x.2) (taper (invBall y.1) • y.2)
  let s := sd x x y
  have hd : 0 ≤ d := (depth_pos (half_invBall hx.1)).le
  obtain ⟨ha₁,ha₂⟩ := invBall_near hx.1 hy.1 h
  obtain ⟨hb₁,hb₂⟩ := taper_longitudinal _ _ hy.2 (half_invBall hx.1)
  change d * (dist x.1 y.1 / height x.1) / 3 ≤ a at ha₁
  change a ≤ 2*d*(dist x.1 y.1 / height x.1) at ha₂
  change d * dist x.2 y.2 ≤ b+2*((k:ℝ)+1)*a at hb₁
  change b ≤ 2*d*dist x.2 y.2+2*((k:ℝ)+1)*a at hb₂
  change d*s ≤ (2*(k:ℝ)+4)*max a b ∧ max a b ≤ (4*(k:ℝ)+6)*d*s
  have ha : a ≤ max a b := le_max_left _ _
  have hb : b ≤ max a b := le_max_right _ _
  have hmax : 0 ≤ max a b := dist_nonneg.trans ha
  have hk : 0 ≤ (k:ℝ) := by positivity
  constructor
  · unfold s sd
    have hfirst : d * (dist x.1 y.1 / height x.1) ≤ (2*(k:ℝ)+4)*max a b := by
      nlinarith [mul_nonneg hk hmax]
    have hsecond : d * dist x.2 y.2 ≤ (2*(k:ℝ)+4)*max a b := by
      have ht := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*((k:ℝ)+1))
      nlinarith
    rcases le_total (dist x.1 y.1 / height x.1) (dist x.2 y.2) with h' | h'
    · rwa [max_eq_right h']
    · rwa [max_eq_left h']
  · have hs₁ := mul_le_mul_of_nonneg_left
      (show dist x.1 y.1/height x.1 ≤ s from le_max_left _ _) hd
    have hs₂ := mul_le_mul_of_nonneg_left
      (show dist x.2 y.2 ≤ s from le_max_right _ _) hd
    have hs : 0 ≤ s := dist_nonneg.trans (le_max_right _ _)
    apply max_le
    · nlinarith [mul_nonneg hk (mul_nonneg hd hs)]
    · have hle : a ≤ 2*(d*s) := by nlinarith only [ha₂,hs₁]
      have hh := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2*((k:ℝ)+1))
      nlinarith only [hh,hb₂,hs₂]

theorem uncompactify_near {x y : ProdE m k} (hx : x ∈ tapered) (hy : y ∈ tapered)
    (h : dist x y ≤ ballDepth x.1 / 2) :
    sd (uncompactify x) (uncompactify x) (uncompactify y) ≤
      (2*(k:ℝ)+4)*dist x y / ballDepth x.1 := by
  let X := uncompactify x
  let Y := uncompactify y
  have hd : 0 < ballDepth x.1 := depth_pos hx.1
  have h₁ : dist x.1 y.1 ≤ dist x y := le_max_left _ _
  have h₂ : dist x.2 y.2 ≤ dist x y := le_max_right _ _
  have hI := invBall_inverse_near hx.1 hy.1 (h₁.trans h)
  have hu : X ∈ upper m k := uncompactify_mem hx
  have hv : Y ∈ upper m k := uncompactify_mem hy
  have hk : 0 ≤ (k:ℝ) := by positivity
  have hnm : 0 ≤ dist x y := dist_nonneg
  have hh := (taper_longitudinal (z:=X.2) (invBall X.1) (invBall Y.1) hv.2 (half_invBall hu.1)).1
  change ballDepth (compactify X).1 * dist X.2 Y.2 ≤
    dist (compactify X).2 (compactify Y).2+2*((k:ℝ)+1)*dist (compactify X).1 (compactify Y).1 at hh
  rw [show compactify X = x from compactify_uncompactify hx,
    show compactify Y = y from compactify_uncompactify hy] at hh
  change sd X X Y ≤ _
  unfold sd
  apply max_le
  · change dist (invBall x.1) (invBall y.1) / height (invBall x.1) ≤ _
    apply hI.trans
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hk hnm]) hd.le
  · rw [le_div_iff₀ hd]
    have h₃ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*((k:ℝ)+1))
    nlinarith [mul_nonneg hk hnm]

end BiLipschitzExtension
end
