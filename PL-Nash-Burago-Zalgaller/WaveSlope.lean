module

public import Slope

@[expose] public section

open scoped BigOperators Matrix
namespace PL

noncomputable section

/-- The two branch derivatives of (8), in secant form. -/
theorem foldStep_secants (a b h u u' z z' : ℝ)
    (hab : a*b = 2) (_hs : a+b ≠ 0) (hh : h ≠ 0)
    (hc : foldStepCell a b h u z = foldStepCell a b h u' z') :
    let branch := (foldStepCell a b h u z).2
    let r := if branch then b else a
    let σ : ℝ := if branch then -1 else 1
    (foldStep a b h u z).1-(foldStep a b h u' z').1 =
      σ*((z-z')-r*(u-u')) ∧
    (foldStep a b h u z).2-(foldStep a b h u' z').2 =
      r^2/4*(u-u')-r/2*(z-z') := by
  let w := u-2*z/(a+b)
  let w' := u'-2*z'/(a+b)
  have hp := foldP_sub a b h w w' hh hc
  have hP : foldP a b h w = foldP a b h w'+
    (if (foldCell a b h w).2 then b else -a)*(w-w') := by linarith
  have ha : a ≠ 0 := by intro ha; simp [ha] at hab
  have hb : b = 2/a := (eq_div_iff ha).2 (by rw [mul_comm]; exact hab)
  dsimp only
  change (foldP a b h w+(b-a)/(a+b)*z)-
    (foldP a b h w'+(b-a)/(a+b)*z') =
    (if (foldCell a b h w).2 then -1 else 1)*((z-z')-(if (foldCell a b h w).2 then b else a)*(u-u')) ∧
    (foldQ a b h w-a*b/(2*(a+b))*z)-
    (foldQ a b h w'-a*b/(2*(a+b))*z') =
    (if (foldCell a b h w).2 then b else a)^2/4*(u-u')-
      (if (foldCell a b h w).2 then b else a)/2*(z-z')
  unfold foldQ
  rw [hP]
  split <;> simp_all only [ite_true] <;> constructor <;>
    dsimp [w,w'] <;> field_simp [_hs] <;> rw [hb] <;> field_simp [ha] <;> ring

/-- The dimension-independent linear recurrence with the factors r_i
removed from the input directions. -/
def coreZ (σ v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => σ i*(coreZ σ v i-v i)

/-- Coefficients in the preceding triangular recurrence. -/
def coreCoeff (σ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | i+1, j => σ i*(coreCoeff σ i j - if i=j then 1 else 0)

theorem coreCoeff_zero (σ : ℕ → ℝ) (i j : ℕ) (h : i ≤ j) :
    coreCoeff σ i j = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hh : i < j := Nat.lt_of_succ_le h
    simp [coreCoeff, ih hh.le, hh.ne]

theorem coreZ_sum (σ v : ℕ → ℝ) (i : ℕ) :
    coreZ σ v i = ∑ j ∈ Finset.range i, coreCoeff σ i j * v j := by
  induction i with
  | zero => simp [coreZ]
  | succ i ih =>
    rw [coreZ, ih, Finset.sum_range_succ]
    have hprev : ∑ j ∈ Finset.range i, coreCoeff σ (i+1) j * v j =
        σ i * ∑ j ∈ Finset.range i, coreCoeff σ i j*v j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j < i := Finset.mem_range.mp hj
      simp [coreCoeff, hj'.ne.symm]
      ring
    rw [hprev, coreCoeff, coreCoeff_zero σ i i le_rfl]
    simp
    ring

/-- The triangular matrix from (8) after extracting the two diagonal
slope factors: 2B = R B₀ R. -/
def waveTriangular (σ : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (if i=j then 1/2 else 0)-coreCoeff σ i j

theorem waveTriangular_lower (σ : ℕ → ℝ) (n : ℕ) :
    (Matrix.of fun i j : Fin n => waveTriangular σ i.val j.val).IsLowerTriangular := by
  intro i j hij
  exact show waveTriangular σ i.val j.val = 0 by
    have h : i.val < j.val := hij
    simp [waveTriangular, h.ne, coreCoeff_zero σ _ _ h.le]

theorem waveTriangular_diag (σ : ℕ → ℝ) (i : ℕ) :
    waveTriangular σ i i = 1/2 := by
  simp [waveTriangular, coreCoeff_zero σ i i le_rfl]

/-- Along a common labelled cell, the exact secants obey the unfactored
linear recurrence with branch slopes and signs determined by that cell. -/
theorem foldZ_core (a b u u' : ℕ → ℝ) (h : ℝ) (hh : h ≠ 0)
    (hab : ∀ i, a i*b i = 2) (hs : ∀ i, a i+b i ≠ 0) (n : ℕ)
    (hc : ∀ i < n, foldLabel a b h u i = foldLabel a b h u' i) :
    let r := fun i => if (foldLabel a b h u i).2 then b i else a i
    let σ : ℕ → ℝ := fun i => if (foldLabel a b h u i).2 then -1 else 1
    foldZ a b h u n-foldZ a b h u' n =
      coreZ σ (fun i => r i*(u i-u' i)) n := by
  dsimp only
  induction n with
  | zero => simp [foldZ, coreZ]
  | succ n ih =>
    have he := foldStep_secants (a n) (b n) h (u n) (u' n)
      (foldZ a b h u n) (foldZ a b h u' n) (hab n) (hs n) hh
      (hc n (Nat.lt_succ_self n))
    have hi := ih (fun i hi => hc i (Nat.lt_succ_of_lt hi))
    rw [foldZ, foldZ, coreZ]
    change _ = _
    rw [← hi]
    exact he.1

/-- Direct relation between the recursive wave and the normalized
lower-triangular slope matrix used in the polynomial argument. -/
theorem foldV_core (a b u u' : ℕ → ℝ) (h : ℝ) (hh : h ≠ 0)
    (hab : ∀ i, a i*b i = 2) (hs : ∀ i, a i+b i ≠ 0) (n : ℕ)
    (hc : ∀ i ≤ n, foldLabel a b h u i = foldLabel a b h u' i) :
    let r := fun i => if (foldLabel a b h u i).2 then b i else a i
    let σ : ℕ → ℝ := fun i => if (foldLabel a b h u i).2 then -1 else 1
    2*(foldV a b h u n-foldV a b h u' n) =
      r n*(∑ j ∈ Finset.range (n+1), waveTriangular σ n j * (r j*(u j-u' j))) := by
  dsimp only
  let r := fun i => if (foldLabel a b h u i).2 then b i else a i
  let σ : ℕ → ℝ := fun i => if (foldLabel a b h u i).2 then -1 else 1
  have he := foldStep_secants (a n) (b n) h (u n) (u' n)
    (foldZ a b h u n) (foldZ a b h u' n) (hab n) (hs n) hh (hc n le_rfl)
  have hi := foldZ_core a b u u' h hh hab hs n (fun i hi => hc i hi.le)
  have hV : foldV a b h u n-foldV a b h u' n =
      (r n)^2/4*(u n-u' n)-r n/2*(foldZ a b h u n-foldZ a b h u' n) := he.2
  rw [hV, hi, coreZ_sum]
  change _ = r n*(∑ j ∈ Finset.range (n+1), waveTriangular σ n j * (r j*(u j-u' j)))
  rw [Finset.sum_range_succ, waveTriangular_diag]
  have hsum : ∑ j ∈ Finset.range n, waveTriangular σ n j * (r j*(u j-u' j)) =
      -(∑ j ∈ Finset.range n, coreCoeff σ n j*(r j*(u j-u' j))) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := (Finset.mem_range.mp hj).ne.symm
    simp [waveTriangular,hj']
  rw [hsum]
  ring

end
end PL
