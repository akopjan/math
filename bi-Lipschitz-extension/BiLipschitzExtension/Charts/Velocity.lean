module
public import BiLipschitzExtension.Contracts
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Interval
namespace BiLipschitzExtension
namespace Velocity

def Smooth {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) : Prop :=
  ∀ l : ℕ, ContDiff ℝ l f

def phase (s : ℝ) : ℝ := Real.sin (2 * Real.pi * s)

def plus (s : ℝ) : ℝ := Real.smoothTransition (4 * phase s - 1)

def minus (s : ℝ) : ℝ := Real.smoothTransition (-4 * phase s - 1)

def dx (s : ℝ) : ℝ := 1 - 2 * (plus s + minus s)

def dy (s : ℝ) : ℝ := plus s - minus s

def bump0 (s : ℝ) : ℝ := Real.smoothTransition (1 - 16 * phase s ^ 2)

def bumpPlus (s : ℝ) : ℝ := Real.smoothTransition (4 * phase s - 3)

def bumpMinus (s : ℝ) : ℝ := Real.smoothTransition (-4 * phase s - 3)

theorem phase_periodic : Function.Periodic phase 1 := by
  intro s
  unfold phase
  rw [show 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi by ring]
  exact Real.sin_periodic _

theorem dx_periodic : Function.Periodic dx 1 := by
  intro s
  simp only [dx, plus, minus, phase_periodic s]

theorem dy_periodic : Function.Periodic dy 1 := by
  intro s
  simp only [dy, plus, minus, phase_periodic s]

theorem dx_smooth : Smooth dx := by
  intro l
  unfold dx plus minus phase
  fun_prop

theorem dy_smooth : Smooth dy := by
  intro l
  unfold dy plus minus phase
  fun_prop

theorem bump0_periodic : Function.Periodic bump0 1 := fun s => by
  simp only [bump0, phase_periodic s]

theorem bumpPlus_periodic : Function.Periodic bumpPlus 1 := fun s => by
  simp only [bumpPlus, phase_periodic s]

theorem bumpMinus_periodic : Function.Periodic bumpMinus 1 := fun s => by
  simp only [bumpMinus, phase_periodic s]

theorem bump0_smooth : Smooth bump0 := by
  intro l
  unfold bump0 phase
  fun_prop

theorem bumpPlus_smooth : Smooth bumpPlus := by
  intro l
  unfold bumpPlus phase
  fun_prop

theorem bumpMinus_smooth : Smooth bumpMinus := by
  intro l
  unfold bumpMinus phase
  fun_prop

theorem bump0_pos : 0 < ∫ s in (0:ℝ)..1, bump0 s := by
  refine intervalIntegral.integral_pos zero_lt_one (bump0_smooth 0).continuous.continuousOn
    (fun s _ => Real.smoothTransition.nonneg _) ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  simp [bump0, phase]

theorem bumpPlus_pos : 0 < ∫ s in (0:ℝ)..1, bumpPlus s := by
  refine intervalIntegral.integral_pos zero_lt_one (bumpPlus_smooth 0).continuous.continuousOn
    (fun s _ => Real.smoothTransition.nonneg _) ⟨1/4, ⟨by norm_num, by norm_num⟩, ?_⟩
  have h : phase (1/4) = 1 := by
    unfold phase
    rw [show 2 * Real.pi * (1/4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num [bumpPlus, h]

theorem bumpMinus_pos : 0 < ∫ s in (0:ℝ)..1, bumpMinus s := by
  refine intervalIntegral.integral_pos zero_lt_one (bumpMinus_smooth 0).continuous.continuousOn
    (fun s _ => Real.smoothTransition.nonneg _) ⟨3/4, ⟨by norm_num, by norm_num⟩, ?_⟩
  have h : phase (3/4) = -1 := by
    unfold phase
    rw [show 2 * Real.pi * (3/4) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  norm_num [bumpMinus, h]

def avg (f : ℝ → ℝ) : ℝ := ∫ s in (0:ℝ)..1, f s

def normalized (f : ℝ → ℝ) (s : ℝ) : ℝ := f s / avg f

theorem normalized_smooth {f : ℝ → ℝ} (hf : Smooth f) : Smooth (normalized f) := by
  intro l
  exact (hf l).div_const _

theorem normalized_periodic {f : ℝ → ℝ} (hf : Function.Periodic f 1) :
    Function.Periodic (normalized f) 1 := by
  intro s
  simp only [normalized, hf s]

theorem avg_normalized {f : ℝ → ℝ} (h : 0 < avg f) : avg (normalized f) = 1 := by
  change (∫ s in (0:ℝ)..1, f s / avg f) = 1
  rw [intervalIntegral.integral_div]
  exact div_self (ne_of_gt h)


def primitive (f : ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in 0..s, f t - avg f

theorem primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (primitive f) (f s - avg f) s := by
  have hc : Continuous (fun t => f t - avg f) := hf.sub continuous_const
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem primitive_smooth {f : ℝ → ℝ} (hf : Smooth f) : Smooth (primitive f) := by
  intro l
  induction l with
  | zero =>
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun s =>
        (primitive_deriv (hf 0).continuous s).continuousAt)
  | succ l _ =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      have hd : deriv (primitive f) = fun s => f s - avg f :=
        funext fun s => (primitive_deriv (hf 0).continuous s).deriv
      rw [hd]
      exact ⟨fun s => (primitive_deriv (hf 0).continuous s).differentiableAt,
        by simp, (hf l).sub contDiff_const⟩

theorem primitive_periodic {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f 1) : Function.Periodic (primitive f) 1 := by
  intro s
  let g := fun t => f t - avg f
  have hg : Continuous g := hf.sub continuous_const
  have havg : (∫ t in (0:ℝ)..1, g t) = 0 := by
    simp [g, intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), avg]
  have hshift : (∫ t in (1:ℝ)..s+1, g t) = ∫ t in (0:ℝ)..s, g t := by
    calc
      (∫ t in (1:ℝ)..s+1, g t) = ∫ t in (0:ℝ)..s, g (t+1) := by
        simpa only [zero_add] using
          (intervalIntegral.integral_comp_add_right (f:=g) (a:=0) (b:=s) 1).symm
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro t _
        simp only [g, hp t]
  change (∫ t in (0:ℝ)..s+1, g t) = ∫ t in (0:ℝ)..s, g t
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable 0 1) (hg.intervalIntegrable 1 (s+1)), havg, zero_add, hshift]

def cutoff (x y : ℝ) := Real.smoothTransition (1 - 16 * ((x-1)^2+y^2))

def coeff0 (K x : ℝ) := 2 * K + x - avg dx
def coeffPlus (K y : ℝ) := K + (y - avg dy) / 2
def coeffMinus (K y : ℝ) := K - (y - avg dy) / 2

def vx (K x y s : ℝ) := dx s + coeff0 K x * normalized bump0 s
    - coeffPlus K y * normalized bumpPlus s - coeffMinus K y * normalized bumpMinus s
def vy (K y s : ℝ) := dy s + coeffPlus K y * normalized bumpPlus s
    - coeffMinus K y * normalized bumpMinus s

def ux (K x y s : ℝ) := x + (1 - cutoff x y) * (vx K x y s - x)
def uy (K x y s : ℝ) := y + (1 - cutoff x y) * (vy K y s - y)

def wx (K x y s : ℝ) := (1 - cutoff x y) *
    (primitive dx s + coeff0 K x * primitive (normalized bump0) s
    - coeffPlus K y * primitive (normalized bumpPlus) s
    - coeffMinus K y * primitive (normalized bumpMinus) s)
def wy (K x y s : ℝ) := (1 - cutoff x y) *
    (primitive dy s + coeffPlus K y * primitive (normalized bumpPlus) s
    - coeffMinus K y * primitive (normalized bumpMinus) s)

theorem wx_deriv (K x y s : ℝ) : HasDerivAt (wx K x y) (ux K x y s - x) s := by
  have h := (((primitive_deriv (dx_smooth 0).continuous s).add
    ((primitive_deriv (normalized_smooth bump0_smooth 0).continuous s).const_mul (coeff0 K x))).sub
    ((primitive_deriv (normalized_smooth bumpPlus_smooth 0).continuous s).const_mul (coeffPlus K y))).sub
    ((primitive_deriv (normalized_smooth bumpMinus_smooth 0).continuous s).const_mul (coeffMinus K y))
  convert h.const_mul (1 - cutoff x y) using 1
  · rfl
  rw [avg_normalized bump0_pos, avg_normalized bumpPlus_pos, avg_normalized bumpMinus_pos]
  unfold ux vx coeff0 coeffPlus coeffMinus
  ring

theorem wy_deriv (K x y s : ℝ) : HasDerivAt (wy K x y) (uy K x y s - y) s := by
  have h := ((primitive_deriv (dy_smooth 0).continuous s).add
    ((primitive_deriv (normalized_smooth bumpPlus_smooth 0).continuous s).const_mul (coeffPlus K y))).sub
    ((primitive_deriv (normalized_smooth bumpMinus_smooth 0).continuous s).const_mul (coeffMinus K y))
  convert h.const_mul (1 - cutoff x y) using 1
  · rfl
  rw [avg_normalized bumpPlus_pos, avg_normalized bumpMinus_pos]
  unfold uy vy coeffPlus coeffMinus
  ring

theorem ux_periodic (K x y : ℝ) : Function.Periodic (ux K x y) 1 := fun s => by
  simp only [ux, vx, dx_periodic s, normalized_periodic bump0_periodic s,
    normalized_periodic bumpPlus_periodic s, normalized_periodic bumpMinus_periodic s]

theorem uy_periodic (K x y : ℝ) : Function.Periodic (uy K x y) 1 := fun s => by
  simp only [uy, vy, dy_periodic s, normalized_periodic bumpPlus_periodic s,
    normalized_periodic bumpMinus_periodic s]

theorem wx_periodic (K x y : ℝ) : Function.Periodic (wx K x y) 1 := fun s => by
  simp only [wx, primitive_periodic (dx_smooth 0).continuous dx_periodic s,
    primitive_periodic (normalized_smooth bump0_smooth 0).continuous (normalized_periodic bump0_periodic) s,
    primitive_periodic (normalized_smooth bumpPlus_smooth 0).continuous (normalized_periodic bumpPlus_periodic) s,
    primitive_periodic (normalized_smooth bumpMinus_smooth 0).continuous (normalized_periodic bumpMinus_periodic) s]

theorem wy_periodic (K x y : ℝ) : Function.Periodic (wy K x y) 1 := fun s => by
  simp only [wy, primitive_periodic (dy_smooth 0).continuous dy_periodic s,
    primitive_periodic (normalized_smooth bumpPlus_smooth 0).continuous (normalized_periodic bumpPlus_periodic) s,
    primitive_periodic (normalized_smooth bumpMinus_smooth 0).continuous (normalized_periodic bumpMinus_periodic) s]


theorem dir_bounds (s : ℝ) : -1 ≤ dx s ∧ (dx s ≤ 0 → (1/2 ≤ dy s ∨ dy s ≤ -1/2)) := by
  have hp := Real.smoothTransition.nonneg (4 * phase s - 1)
  have hq := Real.smoothTransition.nonneg (-4 * phase s - 1)
  have hp' := Real.smoothTransition.le_one (4 * phase s - 1)
  have hq' := Real.smoothTransition.le_one (-4 * phase s - 1)
  change 0 ≤ plus s at hp
  change 0 ≤ minus s at hq
  change plus s ≤ 1 at hp'
  change minus s ≤ 1 at hq'
  rcases le_or_gt (phase s) 0 with hs | hs
  · have h : plus s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    unfold dx dy
    rw [h]
    exact ⟨by linarith, fun ht => Or.inr (by linarith)⟩
  · have h : minus s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    unfold dx dy
    rw [h]
    exact ⟨by linarith, fun ht => Or.inl (by linarith)⟩

theorem bump0_plateau {s : ℝ} (h : bump0 s ≠ 0) : dx s = 1 ∧ dy s = 0 := by
  have ht : 0 < 1 - 16 * phase s ^ 2 := lt_of_not_ge
    (fun ht => h (Real.smoothTransition.zero_of_nonpos ht))
  have ha : -1/4 < phase s := by nlinarith [sq_nonneg (phase s+1/4)]
  have hb : phase s < 1/4 := by nlinarith [sq_nonneg (phase s-1/4)]
  have hp : plus s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hq : minus s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [dx, dy, hp, hq]

theorem bumpPlus_plateau {s : ℝ} (h : bumpPlus s ≠ 0) : dx s = -1 ∧ dy s = 1 := by
  have ht : 0 < 4 * phase s - 3 := lt_of_not_ge
    (fun ht => h (Real.smoothTransition.zero_of_nonpos ht))
  have hp : plus s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hq : minus s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  norm_num [dx, dy, hp, hq]

theorem bumpMinus_plateau {s : ℝ} (h : bumpMinus s ≠ 0) : dx s = -1 ∧ dy s = -1 := by
  have ht : 0 < -4 * phase s - 3 := lt_of_not_ge
    (fun ht => h (Real.smoothTransition.zero_of_nonpos ht))
  have hp : plus s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hq : minus s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  norm_num [dx, dy, hp, hq]

theorem normalized_plateau {f : ℝ → ℝ} {s a b : ℝ}
    (h : f s ≠ 0 → dx s = a ∧ dy s = b) :
    dx s * normalized f s = a * normalized f s ∧
    dy s * normalized f s = b * normalized f s := by
  by_cases h0 : f s = 0
  · simp [normalized, h0]
  · rcases h h0 with ⟨hx,hy⟩
    simp [hx, hy]

theorem scaled_dir (K x y s : ℝ) :
    let a := 1 + coeff0 K x * normalized bump0 s +
      coeffPlus K y * normalized bumpPlus s + coeffMinus K y * normalized bumpMinus s
    vx K x y s = a * dx s ∧ vy K y s = a * dy s := by
  have h0 := normalized_plateau (s:=s) bump0_plateau
  have hp := normalized_plateau (s:=s) bumpPlus_plateau
  have hq := normalized_plateau (s:=s) bumpMinus_plateau
  dsimp
  constructor
  · unfold vx
    simp only [add_mul, one_mul, mul_assoc, mul_comm (normalized _ _) (dx _)]
    rw [h0.1, hp.1, hq.1]
    ring
  · unfold vy
    simp only [add_mul, one_mul, mul_assoc, mul_comm (normalized _ _) (dy _)]
    rw [h0.2, hp.2, hq.2]
    ring

theorem slit_blend {x y p q a γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (ha : 0 < a)
    (hpmin : -1 ≤ p) (hq : p ≤ 0 → 1/2 ≤ q ∨ q ≤ -1/2)
    (hnear : 0 < γ → 3/4 < x ∧ -1/4 < y ∧ y < 1/4)
    (hy : (1-γ)*a*q + γ*y = 0) :
    0 < (1-γ)*a*p + γ*x := by
  let t := (1-γ)*a
  have ht : 0 ≤ t := mul_nonneg (by linarith) ha.le
  change t*q + γ*y = 0 at hy
  change 0 < t*p + γ*x
  by_cases hz : γ = 0
  · rw [hz, zero_mul, add_zero] at hy ⊢
    have ht' : 0 < t := by simpa [t, hz] using ha
    have hq0 : q = 0 := (mul_eq_zero.mp hy).resolve_left ht'.ne'
    apply mul_pos ht'
    by_contra! hn
    rcases hq hn with h | h <;> linarith
  · have hg : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hz)
    obtain ⟨hx, hymin, hymax⟩ := hnear hg
    by_cases hpos : 0 < p
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ht hpos.le) (mul_pos hg (by linarith))
    · have hbound : t/2 ≤ γ/4 := by
        rcases hq (le_of_not_gt hpos) with h | h
        · have := mul_le_mul_of_nonneg_left h ht
          have := mul_le_mul_of_nonneg_left hymin.le hγ
          linarith
        · have := mul_le_mul_of_nonneg_left h ht
          have := mul_le_mul_of_nonneg_left hymax.le hγ
          linarith
      have := mul_le_mul_of_nonneg_left hpmin ht
      have := mul_lt_mul_of_pos_left hx hg
      linarith

def scale (K : ℝ) := K + |avg dx| + |avg dy| + 1

theorem slit (K x y s : ℝ) (hK : 1 ≤ K) (hx : |x| ≤ K) (hy : |y| ≤ K)
    (hz : uy (scale K) x y s = 0) : 0 < ux (scale K) x y s := by
  have hx' := (abs_le.mp hx).1
  have hy' := abs_le.mp hy
  let L := scale K
  have hc0 : 0 ≤ coeff0 L x := by
    unfold coeff0 L scale
    linarith only [hx', hK, abs_nonneg (avg dx), abs_nonneg (avg dy),
      le_abs_self (avg dx)]
  have hcp : 0 ≤ coeffPlus L y := by
    unfold coeffPlus L scale
    linarith only [hy'.1, hK, le_abs_self (avg dy), abs_nonneg (avg dy), abs_nonneg (avg dx)]
  have hcm : 0 ≤ coeffMinus L y := by
    unfold coeffMinus L scale
    linarith only [hy'.2, hK, neg_abs_le (avg dy), abs_nonneg (avg dy), abs_nonneg (avg dx)]
  let a := 1 + coeff0 L x * normalized bump0 s +
      coeffPlus L y * normalized bumpPlus s + coeffMinus L y * normalized bumpMinus s
  have ha : 0 < a := by
    have h1 := mul_nonneg hc0 (div_nonneg (Real.smoothTransition.nonneg _) bump0_pos.le :
      0 ≤ normalized bump0 s)
    have h2 := mul_nonneg hcp (div_nonneg (Real.smoothTransition.nonneg _) bumpPlus_pos.le :
      0 ≤ normalized bumpPlus s)
    have h3 := mul_nonneg hcm (div_nonneg (Real.smoothTransition.nonneg _) bumpMinus_pos.le :
      0 ≤ normalized bumpMinus s)
    dsimp only [a]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg zero_lt_one h1) h2) h3
  obtain ⟨hax,hay⟩ := scaled_dir L x y s
  change vx L x y s = a * dx s at hax
  change vy L y s = a * dy s at hay
  change uy L x y s = 0 at hz
  change 0 < ux L x y s
  unfold ux
  unfold uy at hz
  rw [hax]
  rw [hay] at hz
  have hnear : 0 < cutoff x y → 3/4 < x ∧ -1/4 < y ∧ y < 1/4 := by
    intro h
    have ht : 0 < 1 - 16*((x-1)^2+y^2) := lt_of_not_ge fun ht =>
      (ne_of_gt h) (Real.smoothTransition.zero_of_nonpos ht)
    constructor
    · nlinarith [sq_nonneg (x-3/4), sq_nonneg y]
    · exact ⟨by nlinarith [sq_nonneg (y+1/4), sq_nonneg (x-1)],
        by nlinarith [sq_nonneg (y-1/4), sq_nonneg (x-1)]⟩
  have he : (1 - cutoff x y) * a * dy s + cutoff x y * y = 0 := by linear_combination hz
  have hp := slit_blend (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
    ha (dir_bounds s).1 (dir_bounds s).2 hnear he
  have hp' : 0 < (1 - cutoff x y) * a * dx s + cutoff x y * x := hp
  convert hp' using 1; ring

theorem ux_smooth (K : ℝ) : Smooth (fun v : ℝ × ℝ × ℝ => ux K v.1 v.2.1 v.2.2) := by
  intro l
  have hd := dx_smooth l
  have h0 := normalized_smooth bump0_smooth l
  have hp := normalized_smooth bumpPlus_smooth l
  have hq := normalized_smooth bumpMinus_smooth l
  unfold ux vx coeff0 coeffPlus coeffMinus cutoff
  fun_prop

theorem uy_smooth (K : ℝ) : Smooth (fun v : ℝ × ℝ × ℝ => uy K v.1 v.2.1 v.2.2) := by
  intro l
  have hd := dy_smooth l
  have hp := normalized_smooth bumpPlus_smooth l
  have hq := normalized_smooth bumpMinus_smooth l
  unfold uy vy coeffPlus coeffMinus cutoff
  fun_prop

theorem wx_smooth (K : ℝ) : Smooth (fun v : ℝ × ℝ × ℝ => wx K v.1 v.2.1 v.2.2) := by
  intro l
  have hd := primitive_smooth dx_smooth l
  have h0 := primitive_smooth (normalized_smooth bump0_smooth) l
  have hp := primitive_smooth (normalized_smooth bumpPlus_smooth) l
  have hq := primitive_smooth (normalized_smooth bumpMinus_smooth) l
  unfold wx coeff0 coeffPlus coeffMinus cutoff
  fun_prop

theorem wy_smooth (K : ℝ) : Smooth (fun v : ℝ × ℝ × ℝ => wy K v.1 v.2.1 v.2.2) := by
  intro l
  have hd := primitive_smooth dy_smooth l
  have hp := primitive_smooth (normalized_smooth bumpPlus_smooth) l
  have hq := primitive_smooth (normalized_smooth bumpMinus_smooth) l
  unfold wy coeffPlus coeffMinus cutoff
  fun_prop

end Velocity

def allSmooth {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) (S : Set X) : Prop :=
  ∀ l : ℕ, ContDiffOn ℝ l f S

open Velocity in
/-- Construct a periodic velocity and its periodic mean-zero primitive. -/
theorem velocity (d : ℕ) (j q : Fin d) (hjq : j ≠ q) (K : ℝ) (hK : 1 ≤ K) :
    ∃ U W : E d × ℝ → E d, allSmooth U univ ∧ allSmooth W univ ∧
      (∀ w, Function.Periodic (fun s => U (w,s)) 1 ∧
            Function.Periodic (fun s => W (w,s)) 1) ∧
      (∀ w s, HasDerivAt (fun t => W (w,t)) (U (w,s) - w) s) ∧
      (∀ w, W (w,0) = 0) ∧
      (∀ s, U (EuclideanSpace.single j 1,s) = EuclideanSpace.single j 1) ∧
      (∀ w s, ‖w‖ ≤ K → U (w,s) q = 0 → 0 < U (w,s) j) := by
  let ej := EuclideanSpace.single j (1:ℝ)
  let eq := EuclideanSpace.single q (1:ℝ)
  let L := scale K
  let U := fun v : E d × ℝ =>
    v.1 + (ux L (v.1 j) (v.1 q) v.2 - v.1 j) • ej +
      (uy L (v.1 j) (v.1 q) v.2 - v.1 q) • eq
  let W := fun v : E d × ℝ =>
    wx L (v.1 j) (v.1 q) v.2 • ej + wy L (v.1 j) (v.1 q) v.2 • eq
  have hej : ∀ i, ej i = if i = j then 1 else 0 := fun i => PiLp.single_apply _ _ _ _ i
  have heq : ∀ i, eq i = if i = q then 1 else 0 := fun i => PiLp.single_apply _ _ _ _ i
  have hj : ∀ w s, U (w,s) j = ux L (w j) (w q) s := by
    intro w s
    change (w + (ux L (w j) (w q) s - w j) • ej + (uy L (w j) (w q) s - w q) • eq) j = _
    simp [hej, heq, hjq]
  have hq : ∀ w s, U (w,s) q = uy L (w j) (w q) s := by
    intro w s
    change (w + (ux L (w j) (w q) s - w j) • ej + (uy L (w j) (w q) s - w q) • eq) q = _
    simp [hej, heq, hjq.symm]
  refine ⟨U,W,?_,?_,?_,?_,?_,?_,?_⟩
  · intro l
    have hcoord : ContDiff ℝ l (fun v : E d × ℝ => (v.1 j, v.1 q, v.2)) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_fst).prodMk
        (((EuclideanSpace.proj (𝕜 := ℝ) q).contDiff.comp contDiff_fst).prodMk contDiff_snd))
    have h1 := (ux_smooth L l).comp hcoord
    have h2 := (uy_smooth L l).comp hcoord
    have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (contDiff_fst : ContDiff ℝ l (Prod.fst : E d × ℝ → E d))
    have hp2 := (EuclideanSpace.proj (𝕜 := ℝ) q).contDiff.comp (contDiff_fst : ContDiff ℝ l (Prod.fst : E d × ℝ → E d))
    exact ((contDiff_fst.add ((h1.sub hp1).smul contDiff_const)).add
      ((h2.sub hp2).smul contDiff_const)).contDiffOn
  · intro l
    have hcoord : ContDiff ℝ l (fun v : E d × ℝ => (v.1 j, v.1 q, v.2)) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_fst).prodMk
        (((EuclideanSpace.proj (𝕜 := ℝ) q).contDiff.comp contDiff_fst).prodMk contDiff_snd))
    exact ((((wx_smooth L l).comp hcoord).smul contDiff_const).add
      (((wy_smooth L l).comp hcoord).smul contDiff_const)).contDiffOn
  · intro w
    exact ⟨fun s => by simp only [U, ux_periodic L (w j) (w q) s, uy_periodic L (w j) (w q) s],
      fun s => by simp only [W, wx_periodic L (w j) (w q) s, wy_periodic L (w j) (w q) s]⟩
  · intro w s
    have h := ((wx_deriv L (w j) (w q) s).smul_const ej).add
      ((wy_deriv L (w j) (w q) s).smul_const eq)
    convert h using 1
    dsimp [U]
    abel
  · intro w
    simp [W, wx, wy, primitive]
  · intro s
    change U (ej,s) = ej
    simp [U, ux, uy, cutoff, hej, hjq.symm]
  · intro w s hw hs
    rw [hj]
    apply slit K (w j) (w q) s hK
    · exact (PiLp.norm_apply_le (p:=2) w j).trans hw
    · exact (PiLp.norm_apply_le (p:=2) w q).trans hw
    · exact (hq w s).symm ▸ hs

end BiLipschitzExtension
end
