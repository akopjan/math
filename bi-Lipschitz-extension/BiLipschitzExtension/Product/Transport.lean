module

public import BiLipschitzExtension.Product.Taper

@[expose] public section
noncomputable section
open Set
namespace BiLipschitzExtension

theorem pair_of_small_displacement {X : Type} [MetricSpace X] {F : X → X}
    (x y : X) (a b : ℝ) (hx : dist (F x) x ≤ a) (hy : dist (F y) y ≤ b)
    (hab : a+b ≤ dist x y/2) : Pair 2 F x y := by
  have h1 := dist_triangle (F x) x (F y)
  have h2 := dist_triangle x y (F y)
  rw [dist_comm y (F y)] at h2
  have h3 := dist_triangle x (F x) y
  rw [dist_comm x (F x)] at h3
  have h4 := dist_triangle (F x) (F y) y
  unfold Pair
  constructor <;> linarith [dist_nonneg (x:=x) (y:=y)]

theorem pair_comm {X Y : Type} [MetricSpace X] [MetricSpace Y] {K : ℝ}
    {F : X → Y} {x y : X} : Pair K F x y ↔ Pair K F y x := by
  unfold Pair
  rw [dist_comm x y, dist_comm (F x) (F y)]

theorem pair_mono {X Y : Type} [MetricSpace X] [MetricSpace Y] {K L : ℝ}
    {F : X → Y} {x y : X} (h : Pair K F x y) (hKL : K ≤ L) : Pair L F x y :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hKL dist_nonneg),
    h.2.trans (mul_le_mul_of_nonneg_right hKL dist_nonneg)⟩

/-- Unite local and long-range comparisons when displacement is controlled by
distance to the boundary. The weight is zero off the active region. -/
theorem bl_of_relative_displacement {X : Type} [MetricSpace X] {F : X → X}
    (d : X → ℝ) (C e γ K : ℝ) (_hγ : 0 < γ) (hsmall : C*e ≤ γ/4)
    (hd : ∀ x, 0 ≤ d x) (hdisp : ∀ x, dist (F x) x ≤ C*e*d x)
    (hloc : ∀ x y, dist x y < γ*d x → Pair K F x y) : BL (max 2 K) univ F := by
  intro x _ y _
  by_cases hxy : dist x y < γ*d x
  · exact pair_mono (hloc x y hxy) (le_max_right _ _)
  by_cases hyx : dist y x < γ*d y
  · exact pair_mono (pair_comm.mp (hloc y x hyx)) (le_max_right _ _)
  · have h1 := le_of_not_gt hxy
    have h2 := le_of_not_gt hyx
    rw [dist_comm y x] at h2
    have hx' := mul_le_mul_of_nonneg_right hsmall (hd x)
    have hy' := mul_le_mul_of_nonneg_right hsmall (hd y)
    exact pair_mono (pair_of_small_displacement x y _ _ (hdisp x) (hdisp y) (by linarith))
      (le_max_left _ _)

variable {m k : ℕ}

theorem sd_nonneg (x y z : ProdE m k) : 0 ≤ sd x y z :=
  dist_nonneg.trans (le_max_right _ _)

theorem sd_rebase {x p y z : ProdE m k} (hx : x ∈ upper m k) (hp : p ∈ upper m k)
    (h1 : height x.1/2 ≤ height p.1) (h2 : height p.1 ≤ 2*height x.1) :
    sd p y z ≤ 2*sd x y z ∧ sd x y z ≤ 2*sd p y z := by
  have ht : 0 < height x.1 := hx.1
  have ht' : 0 < height p.1 := hp.1
  constructor
  · apply max_le
    · have hh : dist y.1 z.1 / (height x.1/2) = 2*(dist y.1 z.1/height x.1) := by
        field_simp
      have h := div_le_div_of_nonneg_left (dist_nonneg (x:=y.1) (y:=z.1)) (half_pos ht) h1
      rw [hh] at h
      exact h.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    · exact (show dist y.2 z.2 ≤ sd x y z from le_max_right _ _).trans (by linarith [sd_nonneg x y z])
  · apply max_le
    · have hh : dist y.1 z.1 / height x.1 = 2*(dist y.1 z.1/(2*height x.1)) := by
        field_simp
      have h := div_le_div_of_nonneg_left (dist_nonneg (x:=y.1) (y:=z.1)) ht' h2
      rw [hh]
      exact mul_le_mul_of_nonneg_left (h.trans (le_max_left _ _)) (by norm_num)
    · exact (show dist y.2 z.2 ≤ sd p y z from le_max_right _ _).trans (by linarith [sd_nonneg p y z])

theorem height_rebase_of_sd {x p : ProdE m k} (hx : x ∈ upper m k)
    (h : sd x x p ≤ 1/2) :
    height x.1/2 ≤ height p.1 ∧ height p.1 ≤ 2*height x.1 := by
  have ht : 0 < height x.1 := hx.1
  have hh := (le_max_left _ _).trans h
  have hn := (div_le_iff₀ ht).mp hh
  have hdiff := (height_dist x.1 p.1).trans hn
  obtain ⟨hlo,hup⟩ := abs_le.mp hdiff
  exact ⟨by linarith,by linarith⟩

theorem uncompactify_near_end {x y : ProdE m k} {γ ρ : ℝ} (hγ : 0 < γ)
    (hγ' : γ ≤ 1/2) (hγρ : 3*γ ≤ ρ)
    (hx : x ∈ tapered) (hy : y ∉ tapered) (hxy : dist x y < γ * ballDepth x.1) :
    uncompactify x ∈ tubeEnds m k ρ := by
  have hd := depth_pos hx.1
  have h₁ := (le_max_left _ _).trans_lt hxy
  have h₂ := (le_max_right _ _).trans_lt hxy
  have hn : ‖y.1‖ < 1 := by
    have ha := abs_le.mp (depth_lip x.1 y.1)
    have hp := mul_le_mul_of_nonneg_right hγ' hd.le
    unfold ballDepth at *
    linarith
  have hbad : y.2 ∉ cube k (taper y.1) := fun he =>
    hy ⟨by simpa [Metric.mem_ball,dist_zero_right] using hn,he⟩
  obtain ⟨i,hi⟩ : ∃ i, taper y.1 ≤ |y.2 i| := by
    by_contra! hh
    exact hbad hh
  have hc : |x.2 i-y.2 i| ≤ dist x.2 y.2 := by
    simpa only [dist_eq_norm,Real.norm_eq_abs,PiLp.sub_apply] using
      (PiLp.norm_apply_le (p:=2) (x.2-y.2) i)
  have ht := taper_pos hx.1
  have hu := (taper_bounds hx.1).1
  have hz : (1-ρ)*taper x.1 < |x.2 i| := by
    have hl := (abs_le.mp (taper_lip x.1 y.1)).2
    have ha : |y.2 i| ≤ |x.2 i| + |x.2 i-y.2 i| := by
      have h := abs_sub_abs_le_abs_sub (y.2 i) (x.2 i)
      rw [abs_sub_comm (y.2 i) (x.2 i)] at h
      linarith
    have hD : 3*γ*ballDepth x.1 ≤ ρ*taper x.1 :=
      mul_le_mul hγρ hu hd.le (by linarith)
    nlinarith
  refine ⟨uncompactify_mem hx,i,?_⟩
  change 1-ρ < |(taper x.1)⁻¹ * x.2 i|
  rwa [abs_mul,abs_of_pos (inv_pos.mpr ht),inv_mul_eq_div,lt_div_iff₀ ht]

end BiLipschitzExtension
end
