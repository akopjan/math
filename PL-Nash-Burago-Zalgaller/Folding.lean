module

public import Partial
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

open scoped BigOperators RealInnerProductSpace
open Set

namespace PL

noncomputable section

/-! ## The explicit null-graph oscillation, equation (8)

The two branches of the triangular oscillation have slopes `-a` and
`b`. The relation `a*b=2` gives the required mean metric. -/

/-- The position in the current period of a scalar wave. -/
def foldPhase (h w : ℝ) : ℝ := h * Int.fract (w/h)

/-- The two-branch periodic function in (8). -/
def foldP (a b h w : ℝ) : ℝ :=
  max (-a * foldPhase h w) (b * (foldPhase h w - h))

/-- The companion wave, whose average slope is 1/2 when a*b=2. -/
def foldQ (a b h w : ℝ) : ℝ := w/2 + (b-a)/4 * foldP a b h w

/-- A cell label specifies a period and a branch of the wave. -/
def foldCell (a b h w : ℝ) : ℤ × Bool :=
  (⌊w/h⌋, decide (-a * foldPhase h w ≤ b * (foldPhase h w - h)))

theorem foldPhase_bounds (h w : ℝ) (hh : 0 < h) :
    0 ≤ foldPhase h w ∧ foldPhase h w ≤ h := by
  exact ⟨mul_nonneg hh.le (Int.fract_nonneg _),
    by simpa [foldPhase] using mul_le_mul_of_nonneg_left (Int.fract_lt_one (w/h)).le hh.le⟩

theorem continuous_foldP (a b h : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h) :
    Continuous (foldP a b h) := by
  have hc : Continuous (fun w : ℝ => max (-a * (h*w)) (b*(h*w-h))) := by fun_prop
  have hmatch : max (-a*(h*0)) (b*(h*0-h)) =
      max (-a*(h*1)) (b*(h*1-h)) := by
    have h₁ : 0 ≤ b*h := mul_nonneg hb hh
    have h₂ : 0 ≤ a*h := mul_nonneg ha hh
    simp [max_eq_left (neg_nonpos.mpr h₁), max_eq_right (neg_nonpos.mpr h₂)]
  exact (hc.continuousOn.comp_fract'' hmatch).comp (continuous_id.div_const h)

theorem foldP_bounds (a b h w : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ 2) (_hb' : b ≤ 2) (hh : 0 < h) :
    |foldP a b h w| ≤ 2*h := by
  obtain ⟨h₀,h₁⟩ := foldPhase_bounds h w hh
  have hf₀ : -a * foldPhase h w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) h₀
  have hf₁ : b * (foldPhase h w-h) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr h₁)
  rw [foldP, abs_of_nonpos (max_le hf₀ hf₁)]
  have hle : -a * foldPhase h w ≤ max (-a * foldPhase h w) (b * (foldPhase h w-h)) := le_max_left _ _
  have hup : a * foldPhase h w ≤ 2*h :=
    mul_le_mul ha' h₁ h₀ (by norm_num)
  linarith

theorem foldPhase_sub (h x y : ℝ) (hh : h ≠ 0)
    (hc : ⌊x/h⌋ = ⌊y/h⌋) : foldPhase h x-foldPhase h y = x-y := by
  simp only [foldPhase, Int.fract, hc]
  field_simp
  ring

/-- On one labelled cell the graph in the null coordinates has one
of the two prescribed slopes. -/
theorem foldP_sub (a b h x y : ℝ) (hh : h ≠ 0)
    (hc : foldCell a b h x = foldCell a b h y) :
    foldP a b h x-foldP a b h y =
      (if (foldCell a b h x).2 then b else -a)*(x-y) := by
  have hf := foldPhase_sub h x y hh (congrArg Prod.fst hc)
  have hb := congrArg Prod.snd hc
  simp only [foldCell] at hb
  have hiff : (-a * foldPhase h x ≤ b*(foldPhase h x-h)) ↔
      (-a * foldPhase h y ≤ b*(foldPhase h y-h)) := by
    by_cases hx : -a * foldPhase h x ≤ b*(foldPhase h x-h) <;>
      by_cases hy : -a * foldPhase h y ≤ b*(foldPhase h y-h) <;>
      simp_all only [decide_true, decide_false, Bool.true_eq_false, Bool.false_eq_true]
  by_cases hx : -a * foldPhase h x ≤ b*(foldPhase h x-h)
  · have hy := hiff.mp hx
    simp only [foldP, max_eq_right hx, max_eq_right hy, foldCell, hx, decide_true, ite_true]
    linarith [congrArg (fun z : ℝ => b*z) hf]
  · have hy := mt hiff.mpr hx
    simp only [foldP, max_eq_left (le_of_lt (lt_of_not_ge hx)),
      max_eq_left (le_of_lt (lt_of_not_ge hy)), foldCell, hx, decide_false, Bool.false_eq_true, ite_false]
    linarith [congrArg (fun z : ℝ => -a*z) hf]

/-- A period and branch label is a convex condition, and the wave is affine
there, including the choice of a branch at the junction. -/
theorem foldP_interpolate (a b h x y t : ℝ) (_hh : 0 < h)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hc : foldCell a b h x = foldCell a b h y) :
    foldCell a b h ((1-t)*x+t*y) = foldCell a b h x ∧
      foldP a b h ((1-t)*x+t*y) =
        (1-t)*foldP a b h x+t*foldP a b h y := by
  let w := (1-t)*x+t*y
  let k : ℤ := ⌊x/h⌋
  have hkx : ⌊x/h⌋ = k := rfl
  have hky : ⌊y/h⌋ = k := (congrArg Prod.fst hc).symm
  have hx := Int.floor_eq_iff.mp hkx
  have hy := Int.floor_eq_iff.mp hky
  have hw : w/h = (1-t)*(x/h)+t*(y/h) := by dsimp [w]; ring
  have hkw : ⌊w/h⌋ = k := by
    rw [Int.floor_eq_iff, hw]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hx.1),
        mul_nonneg ht (sub_nonneg.mpr hy.1)]
    · by_cases hz : t = 0
      · simpa [hz] using hx.2
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hx.2.le),
          mul_pos (lt_of_le_of_ne ht (Ne.symm hz)) (sub_pos.mpr hy.2)]
  have hpw : foldPhase h w = (1-t)*foldPhase h x+t*foldPhase h y := by
    simp only [foldPhase, Int.fract]
    rw [hkw, hkx, hky, hw]
    ring
  have hiff : (-a*foldPhase h x ≤ b*(foldPhase h x-h)) ↔
      (-a*foldPhase h y ≤ b*(foldPhase h y-h)) := by
    have hcb := congrArg Prod.snd hc
    by_cases hx : -a*foldPhase h x ≤ b*(foldPhase h x-h) <;>
      by_cases hy : -a*foldPhase h y ≤ b*(foldPhase h y-h) <;>
      simp only [foldCell, hx, hy, decide_true, decide_false] at hcb <;> simp only [hx, hy] <;> contradiction
  by_cases hbx : -a*foldPhase h x ≤ b*(foldPhase h x-h)
  · have hby := hiff.mp hbx
    have hbw : -a*foldPhase h w ≤ b*(foldPhase h w-h) := by
      rw [hpw]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hbx),
        mul_nonneg ht (sub_nonneg.mpr hby)]
    constructor
    · change foldCell a b h w = _
      simp only [foldCell, hkw, hkx, hbw, hbx, decide_true]
    · change foldP a b h w = _
      rw [foldP, foldP, foldP, max_eq_right hbw, max_eq_right hbx, max_eq_right hby, hpw]
      ring
  · have hby := mt hiff.mpr hbx
    have hbx' := lt_of_not_ge hbx
    have hby' := lt_of_not_ge hby
    have hbw : b*(foldPhase h w-h) < -a*foldPhase h w := by
      rw [hpw]
      by_cases hz : t = 0
      · simpa [hz] using hbx'
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hbx'.le),
          mul_pos (lt_of_le_of_ne ht (Ne.symm hz)) (sub_pos.mpr hby')]
    constructor
    · change foldCell a b h w = _
      simp only [foldCell, hkw, hkx, hbw.not_ge, hbx, decide_false]
    · change foldP a b h w = _
      rw [foldP, foldP, foldP, max_eq_left hbw.le, max_eq_left hbx'.le, max_eq_left hby'.le, hpw]
      ring

/-- A single step in the recursive formula (8). -/
def foldStep (a b h u z : ℝ) : ℝ × ℝ :=
  let w := u-2*z/(a+b)
  (foldP a b h w + (b-a)/(a+b)*z,
    foldQ a b h w-a*b/(2*(a+b))*z)

def foldStepCell (a b h u z : ℝ) : ℤ × Bool :=
  foldCell a b h (u-2*z/(a+b))

/-- Interpolation on the two-coordinate input to a single fold. -/
theorem foldStep_interpolate (a b h u u' z z' t : ℝ) (hh : 0 < h)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hc : foldStepCell a b h u z = foldStepCell a b h u' z') :
    foldStepCell a b h ((1-t)*u+t*u') ((1-t)*z+t*z') = foldStepCell a b h u z ∧
    (foldStep a b h ((1-t)*u+t*u') ((1-t)*z+t*z')).1 =
      (1-t)*(foldStep a b h u z).1+t*(foldStep a b h u' z').1 ∧
    (foldStep a b h ((1-t)*u+t*u') ((1-t)*z+t*z')).2 =
      (1-t)*(foldStep a b h u z).2+t*(foldStep a b h u' z').2 := by
  have he : (1-t)*u+t*u'-2*((1-t)*z+t*z')/(a+b) =
      (1-t)*(u-2*z/(a+b))+t*(u'-2*z'/(a+b)) := by ring
  have hi := foldP_interpolate a b h (u-2*z/(a+b)) (u'-2*z'/(a+b)) t hh ht ht' hc
  refine ⟨?_, ?_, ?_⟩
  · unfold foldStepCell
    rw [he, hi.1]
  · simp only [foldStep, he, hi.2]
    ring
  · simp only [foldStep, foldQ, he, hi.2]
    ring

/-- Exact secant energy of a single recursive fold on a common branch.
The proof is algebraic and uses a*b=2. -/
theorem foldStep_energy (a b h u u' z z' : ℝ)
    (hab : a*b = 2) (hs : a+b ≠ 0) (hh : h ≠ 0)
    (hc : foldStepCell a b h u z = foldStepCell a b h u' z') :
    ((foldStep a b h u z).1-(foldStep a b h u' z').1)^2-(z-z')^2 =
      4*(u-u')*((foldStep a b h u z).2-(foldStep a b h u' z').2) := by
  let w := u-2*z/(a+b)
  let w' := u'-2*z'/(a+b)
  have hp := foldP_sub a b h w w' hh hc
  change ((foldP a b h w+(b-a)/(a+b)*z)-
    (foldP a b h w'+(b-a)/(a+b)*z'))^2-(z-z')^2 =
    4*(u-u')*((foldQ a b h w-a*b/(2*(a+b))*z)-
    (foldQ a b h w'-a*b/(2*(a+b))*z'))
  unfold foldQ
  have hP : foldP a b h w = foldP a b h w'+
    (if (foldCell a b h w).2 then b else -a)*(w-w') := by linarith
  rw [hP]
  have ha : a ≠ 0 := by intro ha; simp [ha] at hab
  have hb : b = 2/a := (eq_div_iff ha).2 (by rw [mul_comm]; exact hab)
  split <;> dsimp [w,w'] <;> field_simp [hs] <;> rw [hb] <;> field_simp [ha] <;> ring

/-- The previous normal coordinate is contracted by at least a factor two,
so the amplitude is uniform even after repeated folds. -/
theorem foldStep_bounds (a b h u z : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ha' : a ≤ 2) (hb' : b ≤ 2) (hab : a*b = 2) (hh : 0 < h)
    (hz : |z| ≤ 4*h) :
    |(foldStep a b h u z).1| ≤ 4*h ∧
      |(foldStep a b h u z).2-u/2| ≤ 8*h := by
  have hs : 0 < a+b := by linarith
  have hd : |b-a| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hr : |(b-a)/(a+b)| ≤ 1/2 := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    linarith
  let w := u-2*z/(a+b)
  have hp := foldP_bounds a b h w (by linarith) (by linarith) ha' hb' hh
  have hc : |(b-a)/(a+b)*z| ≤ 2*h := by
    rw [abs_mul]
    nlinarith [mul_le_mul hr hz (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)]
  constructor
  · change |foldP a b h w+(b-a)/(a+b)*z| ≤ _
    exact (abs_add_le ..).trans (by linarith)
  · change |foldQ a b h w-a*b/(2*(a+b))*z-u/2| ≤ _
    have he : foldQ a b h w-a*b/(2*(a+b))*z-u/2 =
        (b-a)/4*foldP a b h w - (2/(a+b))*z := by
      unfold foldQ w
      rw [hab]
      field_simp [ne_of_gt hs]
      ring
    rw [he]
    have hq : |(b-a)/4*foldP a b h w| ≤ h/2 := by
      rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
      have hm := mul_le_mul hd hp (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      nlinarith
    have hf : |2/(a+b)*z| ≤ 4*h := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (by norm_num) hs.le)]
      have hle : 2/(a+b) ≤ 1 := (div_le_iff₀ hs).mpr (by linarith)
      exact (mul_le_mul hle hz (abs_nonneg _) (by norm_num)).trans (by simp)
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)

/-- Scalar normal coordinate after the first k folds. -/
def foldZ (a b : ℕ → ℝ) (h : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => (foldStep (a k) (b k) h (u k) (foldZ a b h u k)).1

def foldV (a b : ℕ → ℝ) (h : ℝ) (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  (foldStep (a k) (b k) h (u k) (foldZ a b h u k)).2

def foldLabel (a b : ℕ → ℝ) (h : ℝ) (u : ℕ → ℝ) (k : ℕ) : ℤ × Bool :=
  foldStepCell (a k) (b k) h (u k) (foldZ a b h u k)

/-- The recursive construction stays in the same labelled cell on the
whole chord, and every output coordinate is affine along that chord. -/
theorem fold_interpolate (a b u u' : ℕ → ℝ) (h t : ℝ) (hh : 0 < h)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (n : ℕ)
    (hc : ∀ k < n, foldLabel a b h u k = foldLabel a b h u' k) :
    let w := fun k => (1-t)*u k+t*u' k
    foldZ a b h w n = (1-t)*foldZ a b h u n+t*foldZ a b h u' n ∧
    ∀ k < n, foldLabel a b h w k = foldLabel a b h u k ∧
      foldV a b h w k = (1-t)*foldV a b h u k+t*foldV a b h u' k := by
  dsimp only
  induction n with
  | zero => simp [foldZ]
  | succ n ih =>
    have hi := ih (fun k hk => hc k (Nat.lt_succ_of_lt hk))
    have hf := foldStep_interpolate (a n) (b n) h (u n) (u' n)
      (foldZ a b h u n) (foldZ a b h u' n) t hh ht ht' (hc n (Nat.lt_succ_self n))
    constructor
    · simp only [foldZ, hi.1]
      exact hf.2.1
    · intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact hi.2 k hlt
      · simp only [foldLabel, foldV, hi.1]
        exact ⟨hf.1, hf.2.2⟩

/-- The complete null secant identity on every common labelled cell in (8). -/
theorem fold_null_secant (a b u u' : ℕ → ℝ) (h : ℝ) (hh : h ≠ 0)
    (hab : ∀ k, a k*b k = 2) (hs : ∀ k, a k+b k ≠ 0) (n : ℕ)
    (hc : ∀ k < n, foldLabel a b h u k = foldLabel a b h u' k) :
    (foldZ a b h u n-foldZ a b h u' n)^2 =
      4 * ∑ k ∈ Finset.range n, (u k-u' k)*(foldV a b h u k-foldV a b h u' k) := by
  induction n with
  | zero => simp [foldZ]
  | succ n ih =>
    have he := foldStep_energy (a n) (b n) h (u n) (u' n)
      (foldZ a b h u n) (foldZ a b h u' n) (hab n) (hs n) hh
      (hc n (Nat.lt_succ_self n))
    have hi := ih (fun k hk => hc k (Nat.lt_succ_of_lt hk))
    rw [Finset.sum_range_succ, mul_add]
    change ((foldStep (a n) (b n) h (u n) (foldZ a b h u n)).1 -
      (foldStep (a n) (b n) h (u' n) (foldZ a b h u' n)).1)^2 =
      4 * (∑ k ∈ Finset.range n, (u k-u' k)*(foldV a b h u k-foldV a b h u' k)) +
      4*((u n-u' n)*((foldStep (a n) (b n) h (u n) (foldZ a b h u n)).2 -
      (foldStep (a n) (b n) h (u' n) (foldZ a b h u' n)).2))
    linarith

theorem continuous_foldStep (a b h : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : 0 ≤ h) : Continuous (fun p : ℝ × ℝ => foldStep a b h p.1 p.2) := by
  have hp := continuous_foldP a b h ha hb hh
  have hq : Continuous (foldQ a b h) := by unfold foldQ; fun_prop
  unfold foldStep
  fun_prop

theorem continuous_foldZ (a b : ℕ → ℝ) (h : ℝ) (ha : ∀ k, 0 ≤ a k)
    (hb : ∀ k, 0 ≤ b k) (hh : 0 ≤ h) (n : ℕ) :
    Continuous (fun u : ℕ → ℝ => foldZ a b h u n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact continuous_fst.comp ((continuous_foldStep (a n) (b n) h (ha n) (hb n) hh).comp
      ((continuous_apply n).prodMk ih))

theorem continuous_foldV (a b : ℕ → ℝ) (h : ℝ) (ha : ∀ k, 0 ≤ a k)
    (hb : ∀ k, 0 ≤ b k) (hh : 0 ≤ h) (n : ℕ) :
    Continuous (fun u : ℕ → ℝ => foldV a b h u n) :=
  continuous_snd.comp ((continuous_foldStep (a n) (b n) h (ha n) (hb n) hh).comp
    ((continuous_apply n).prodMk (continuous_foldZ a b h ha hb hh n)))

theorem foldZ_bounds (a b u : ℕ → ℝ) (h : ℝ) (hh : 0 < h)
    (ha : ∀ k, 1 ≤ a k) (hb : ∀ k, 1 ≤ b k)
    (ha' : ∀ k, a k ≤ 2) (hb' : ∀ k, b k ≤ 2)
    (hab : ∀ k, a k*b k = 2) (n : ℕ) : |foldZ a b h u n| ≤ 4*h := by
  induction n with
  | zero => simp [foldZ, hh.le]
  | succ n ih =>
    exact (foldStep_bounds (a n) (b n) h (u n) (foldZ a b h u n)
      (ha n) (hb n) (ha' n) (hb' n) (hab n) hh ih).1

theorem foldV_bounds (a b u : ℕ → ℝ) (h : ℝ) (hh : 0 < h)
    (ha : ∀ k, 1 ≤ a k) (hb : ∀ k, 1 ≤ b k)
    (ha' : ∀ k, a k ≤ 2) (hb' : ∀ k, b k ≤ 2)
    (hab : ∀ k, a k*b k = 2) (n : ℕ) : |foldV a b h u n-u n/2| ≤ 8*h :=
  (foldStep_bounds (a n) (b n) h (u n) (foldZ a b h u n)
    (ha n) (hb n) (ha' n) (hb' n) (hab n) hh
    (foldZ_bounds a b u h hh ha hb ha' hb' hab n)).2

/-- On a bounded domain only finitely many period/branch labels occur.
This uses the scale-independent amplitude bound for the preceding folds. -/
theorem finite_foldLabel (a b : ℕ → ℝ) (h R : ℝ) (hh : 0 < h)
    (ha : ∀ k, 1 ≤ a k) (hb : ∀ k, 1 ≤ b k)
    (ha' : ∀ k, a k ≤ 2) (hb' : ∀ k, b k ≤ 2)
    (hab : ∀ k, a k*b k = 2) (n : ℕ) :
    Set.Finite ((fun u => foldLabel a b h u n) '' {u : ℕ → ℝ | |u n| ≤ R}) := by
  apply ((Set.finite_Icc ⌊(-R-4*h)/h⌋ ⌊(R+4*h)/h⌋).prod (Set.toFinite (Set.univ : Set Bool))).subset
  rintro c ⟨u, hu, rfl⟩
  have hz := foldZ_bounds a b u h hh ha hb ha' hb' hab n
  have hs : 0 < a n+b n := by linarith [ha n, hb n]
  have hc : |2*foldZ a b h u n/(a n+b n)| ≤ 4*h := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith [mul_nonneg hh.le (show 0 ≤ a n+b n-2 by linarith [ha n,hb n])]
  have hu' : |u n| ≤ R := hu
  have hd := abs_le.mp hc
  have he := abs_le.mp hu'
  refine ⟨⟨?_, ?_⟩, Set.mem_univ _⟩
  · exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith [hd.2, he.1]) hh.le)
  · exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith [hd.1, he.2]) hh.le)

end
end PL
