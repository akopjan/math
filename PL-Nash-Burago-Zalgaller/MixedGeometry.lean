module

public import Globalization

@[expose] public section

open scoped BigOperators RealInnerProductSpace
namespace PL

section Mixing

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [InnerProductSpace ℝ F] in
/-- The quadratic contact defect estimate (42). The two metric assumptions
are precisely the triangle inequalities at the contact endpoint and mark:
the joined map is short there and takes the exterior endpoint to distance d
from the marked image. No differentiability is needed. -/
theorem contact_defect_quadratic
    (p y h : E) (q v : F) (u : ℝ) (hu : 0 < u)
    (hsmall : ‖u • (y-p)-h‖ ≤ ‖y-p‖)
    (hlo : ‖y-p‖-‖u • (y-p)-h‖ ≤ ‖v-q‖)
    (hhi : ‖v-q‖ ≤ ‖(1-u) • (y-p)+h‖) :
    0 ≤ ‖(1-u) • (y-p)+h‖^2-‖v-q‖^2 ∧
    ‖(1-u) • (y-p)+h‖^2-‖v-q‖^2 ≤ ‖h‖^2/u := by
  let d := ‖y-p‖
  let s := ‖u • (y-p)-h‖
  let m := ⟪y-p,h⟫
  have hs : s^2 = u^2*d^2-2*u*m+‖h‖^2 := by
    dsimp [s,d,m]
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hu.le, real_inner_smul_left]
    ring
  have hx : ‖(1-u) • (y-p)+h‖^2 =
      (1-u)^2*d^2+2*(1-u)*m+‖h‖^2 := by
    dsimp [d,m]
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_left]
    rw [mul_pow, sq_abs]
    ring
  have hv := pow_le_pow_left₀ (sub_nonneg.mpr hsmall) hlo 2
  have hd : ‖(1-u) • (y-p)+h‖^2-‖v-q‖^2 ≤ 2*d*(s-u*d)+2*m := by
    change (d-s)^2 ≤ ‖v-q‖^2 at hv
    rw [hx]
    nlinarith only [hs,hv]
  have ht : u*(2*d*(s-u*d)+2*m) ≤ ‖h‖^2 := by
    nlinarith only [hs, sq_nonneg (s-u*d)]
  refine ⟨sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hhi 2),?_⟩
  apply (le_div_iff₀ hu).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hd hu.le).trans ht

/-- The exact contact estimate applied to a short joined map, rather than
only to the metric inequalities used in its proof. -/
theorem contact_defect_of_short
    (P : E → F) (hP : LipschitzWith 1 P) (p y h : E)
    (u : ℝ) (hu : 0 < u) (he : ‖P y-P p‖ = ‖y-p‖)
    (hs : ‖u • (y-p)-h‖ ≤ ‖y-p‖) :
    let X := (1-u) • y+u • p+h
    0 ≤ ‖X-p‖^2-‖P X-P p‖^2 ∧
      ‖X-p‖^2-‖P X-P p‖^2 ≤ ‖h‖^2/u := by
  dsimp only
  let X := (1-u) • y+u • p+h
  have hx : X-p = (1-u) • (y-p)+h := by
    dsimp [X]
    module
  have hy : y-X = u • (y-p)-h := by
    dsimp [X]
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hshort (x z : E) : ‖P x-P z‖ ≤ ‖x-z‖ := by
    simpa [dist_eq_norm] using hP.dist_le_mul x z
  have ht := norm_sub_norm_le (P y-P p) (P X-P p)
  have ht' : (P y-P p)-(P X-P p) = P y-P X := by abel
  rw [ht',he] at ht
  have hlo : ‖y-p‖-‖u • (y-p)-h‖ ≤ ‖P X-P p‖ := by
    have hh := hshort y X
    rw [hy] at hh
    linarith
  have hhi := hshort X p
  rw [hx] at hhi
  change 0 ≤ ‖X-p‖^2-‖P X-P p‖^2 ∧
    ‖X-p‖^2-‖P X-P p‖^2 ≤ ‖h‖^2/u
  rw [hx]
  exact contact_defect_quadratic p y h (P p) (P X) u hu hs hlo hhi

/-- Positive quadratic inequality used when bounding the distance to the
cut in (43). -/
theorem quadratic_cut_bound (u A B : ℝ) (_hu : 0 ≤ u) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (h : u^2 ≤ A^2+B*u) : u ≤ A+B := by
  by_contra! hn
  have h₁ : 0 < u-A-B := by linarith
  have h₂ : 0 < u+A := by linarith
  have hp := mul_pos h₁ h₂
  have hAB := mul_nonneg hA hB
  nlinarith

/-- Solving the mixed estimate in (43), with constants kept explicit. -/
theorem cut_distance_bound (u μ β C r : ℝ)
    (hu : 0 < u) (hμ : 0 ≤ μ) (hβ : 0 < β)
    (hC : 0 ≤ C) (_hr : 0 ≤ r)
    (h : β*u ≤ C*(μ^2/u+β*μ+r^2)) :
    u ≤ Real.sqrt (C/β)*μ+C*μ+C*r^2/β := by
  have hs : 0 ≤ C/β := div_nonneg hC hβ.le
  have hmul := mul_le_mul_of_nonneg_right h hu.le
  have hden : μ^2/u*u = μ^2 := div_mul_cancel₀ _ hu.ne'
  have hq : β*u^2 ≤ C*μ^2+(C*β*μ+C*r^2)*u := by
    calc
      β*u^2 = β*u*u := by ring
      _ ≤ C*(μ^2/u+β*μ+r^2)*u := hmul
      _ = C*μ^2+(C*β*μ+C*r^2)*u := by
        field_simp [hu.ne'] ; ring
  have hq' : u^2 ≤ (Real.sqrt (C/β)*μ)^2+(C*μ+C*r^2/β)*u := by
    apply le_of_mul_le_mul_left _ hβ
    rw [mul_pow, Real.sq_sqrt hs]
    calc
      β*u^2 ≤ C*μ^2+(C*β*μ+C*r^2)*u := hq
      _ = β*(C/β*μ^2+(C*μ+C*r^2/β)*u) := by
        field_simp [hβ.ne']
  have hb := quadratic_cut_bound u (Real.sqrt (C/β)*μ) (C*μ+C*r^2/β)
    hu.le (by positivity) (by positivity) hq'
  linarith

/-- Strict negative radial margin above the new contact strip (44). -/
theorem upper_strip_margin (δ R r : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hR : 0 ≤ R)
    (hr : 11*R ≤ 10*r) :
    (r+δ*(R-r))^2-r^2 ≤ -(δ*r^2/11) := by
  have hr₀ : 0 ≤ r := by linarith
  let s := r+δ*(R-r)
  have hs : 0 ≤ s := by
    dsimp [s]
    nlinarith [mul_nonneg (sub_nonneg.mpr hδ') hr₀, mul_nonneg hδ.le hR]
  have h₁ : δ*r/11 ≤ r-s := by
    dsimp [s]
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hr)]
  have h₂ : r ≤ r+s := by linarith
  have hm := mul_le_mul h₁ h₂ hr₀ (by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hr)] : 0 ≤ r-s)
  change s^2-r^2 ≤ -(δ*r^2/11)
  nlinarith only [hm]

end Mixing

section Complementarity
variable {ι : Type*} [Fintype ι]

/-- Complementarity of changing active contact lists, used in (31).
There is no condition on the differences of individual weights. -/
theorem contact_complementarity (lam μ c d : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hμ : ∀ i, 0 ≤ μ i)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i)
    (hlamc : ∀ i, lam i*c i = 0) (hμd : ∀ i, μ i*d i = 0) :
    0 ≤ ∑ i, (μ i-lam i)*(c i-d i) := by
  apply Finset.sum_nonneg
  intro i hi
  nlinarith only [hlamc i,hμd i,mul_nonneg (hμ i) (hc i),mul_nonneg (hlam i) (hd i)]

end Complementarity
end PL
