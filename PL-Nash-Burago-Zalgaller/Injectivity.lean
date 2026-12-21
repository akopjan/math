module

public import Folding

@[expose] public section

open scoped RealInnerProductSpace
open Set
set_option linter.unusedSectionVars false

namespace PL

variable {E H F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Absorption of the mixed term in (48), before the uniform shortening
factor is applied. The variables m and z are the metric defect and radial
component, respectively. -/
theorem mixed_defect (p q : F) (d m z b δ : ℝ)
    (_hm : 0 ≤ m) (_hδ : 0 ≤ δ) (_hδ' : δ ≤ 1)
    (hq : ‖q‖ ≤ 1) (hi : |⟪p, q⟫| ≤ m)
    (hp : ‖p‖^2 = d^2-m^2-(2*δ-δ^2)*z^2) :
    ‖p+(b*z) • q‖^2 ≤ d^2-m^2/2-(2*δ-δ^2-3*b^2)*z^2 := by
  have hc : (b*z)*⟪p, q⟫ ≤ |b*z| *m := by
    calc
      _ ≤ |(b*z)*⟪p, q⟫| := le_abs_self _
      _ = |b*z| *|⟪p, q⟫| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (abs_nonneg _)
  have hq2 : ‖q‖^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg q) hq 2
  have hs : ‖(b*z) • q‖^2 ≤ (b*z)^2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith [mul_le_mul_of_nonneg_left hq2 (sq_nonneg (b*z))]
  have ht : 2*|b*z| *m ≤ m^2/2 + 2*(b*z)^2 := by
    nlinarith [sq_nonneg (m-2*|b*z|), sq_abs (b*z)]
  rw [norm_add_sq_real, real_inner_smul_right]
  nlinarith

/-- The precise 1/8 lower bound in (49), including the strictly positive
uniform metric defect. -/
theorem shortened_defect (p q : F) (d m z b δ ω : ℝ)
    (hm : 0 ≤ m) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hb : b^2 ≤ δ/8) (hω : 0 ≤ ω) (hω' : ω ≤ 1/2)
    (hq : ‖q‖ ≤ 1) (hi : |⟪p, q⟫| ≤ m)
    (hp : ‖p‖^2 = d^2-m^2-(2*δ-δ^2)*z^2) :
    (m^2+δ*z^2+ω*d^2)/8 ≤ d^2-‖(1-ω) • (p+(b*z) • q)‖^2 := by
  have hmix := mixed_defect p q d m z b δ hm hδ hδ' hq hi hp
  have hcoef : δ/2 ≤ 2*δ-δ^2-3*b^2 := by
    nlinarith [mul_nonneg hδ (sub_nonneg.mpr hδ')]
  have hmix' : ‖p+(b*z) • q‖^2 ≤ d^2-m^2/2-δ*z^2/2 := by
    nlinarith [mul_le_mul_of_nonneg_right hcoef (sq_nonneg z)]
  have hfac : (1-ω)^2 ≤ 1-ω := by nlinarith [mul_nonneg hω (show 0 ≤ 1-ω by linarith)]
  have hfac' : (1:ℝ)/4 ≤ (1-ω)^2 := by nlinarith [sq_nonneg (ω-1/2)]
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hmul := mul_le_mul_of_nonneg_left hmix' (sq_nonneg (1-ω))
  have h1 := mul_le_mul_of_nonneg_right hfac (sq_nonneg d)
  have h2 := mul_le_mul_of_nonneg_right hfac' (sq_nonneg m)
  have h3 := mul_le_mul_of_nonneg_right hfac' (mul_nonneg hδ (sq_nonneg z))
  nlinarith [mul_nonneg hω (sq_nonneg d)]

/-- Quantitative separation of the two orthogonal main increments in §12. -/
theorem orthogonal_secant_lower (p q w : F) (a b γ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ : γ ≤ 1/20)
    (hp : a/2 ≤ ‖p‖) (hq : b ≤ ‖q‖)
    (ho : ⟪p, q⟫ = 0) (he : ‖w-(p+q)‖ ≤ γ*(a+b)) :
    (a+b)/4 ≤ ‖w‖ := by
  have hp2 : (a/2)^2 ≤ ‖p‖^2 := by
    exact pow_le_pow_left₀ (by positivity) hp 2
  have hq2 : b^2 ≤ ‖q‖^2 := pow_le_pow_left₀ hb hq 2
  have hm := norm_add_sq_real p q
  rw [ho, mul_zero, add_zero] at hm
  have hh : (a+b)^2 ≤ 5*‖p+q‖^2 := by
    nlinarith [sq_nonneg (a/2-2*b)]
  have hl : (a+b)/3 ≤ ‖p+q‖ := by
    by_contra! hh'
    have hsq := pow_lt_pow_left₀ hh' (norm_nonneg _) (by norm_num : (2:ℕ) ≠ 0)
    nlinarith [sq_nonneg (a+b)]
  have ht := norm_sub_norm_le (p+q) w
  rw [norm_sub_rev] at ht
  have herr := mul_le_mul_of_nonneg_right hγ (add_nonneg ha hb)
  linarith

/-- The meridional and height secant estimates imply (60) on any two
sets, without requiring a lower bound on the positive radius. -/
theorem meridional_secant_lower (P : E → H → F) (A : E →L[ℝ] F)
    (B : H →L[ℝ] F) (r : E → ℝ) (s : Set E) (t : Set H)
    (γ : ℝ) (hγ : γ ≤ 1/20)
    (hr : ∀ x ∈ s, 0 ≤ r x)
    (hA : ∀ e, ‖e‖/2 ≤ ‖A e‖) (hB : ∀ v, ‖v‖ ≤ ‖B v‖)
    (ho : ∀ e v, ⟪A e, B v⟫ = 0)
    (hx : ∀ x ∈ s, ∀ y ∈ s, ∀ v ∈ t,
      ‖P y v-P x v-A (y-x)‖ ≤ γ*‖y-x‖)
    (hv : ∀ y ∈ s, ∀ v ∈ t, ∀ v' ∈ t,
      ‖P y v'-P y v-r y • B (v'-v)‖ ≤ γ*(r y*‖v'-v‖))
    {x y : E} {v v' : H} (xs : x ∈ s) (ys : y ∈ s)
    (vs : v ∈ t) (v's : v' ∈ t) :
    (‖y-x‖+max (r x) (r y)*‖v'-v‖)/4 ≤ ‖P y v'-P x v‖ := by
  have hordered : ∀ (x y : E) (v v' : H), x ∈ s → y ∈ s → v ∈ t → v' ∈ t →
      r x ≤ r y →
      (‖y-x‖+r y*‖v'-v‖)/4 ≤ ‖P y v'-P x v‖ := by
    intro x y v v' xs ys vs v's _
    have h1 := hx x xs y ys v vs
    have h2 := hv y ys v vs v' v's
    apply orthogonal_secant_lower (A (y-x)) (r y • B (v'-v)) _ _ _ γ
      (norm_nonneg _) (mul_nonneg (hr y ys) (norm_nonneg _)) hγ (hA _)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr y ys)]
      exact mul_le_mul_of_nonneg_left (hB _) (hr y ys)
    · rw [real_inner_smul_right, ho, mul_zero]
    · have he : P y v'-P x v-(A (y-x)+r y • B (v'-v)) =
          (P y v-P x v-A (y-x))+(P y v'-P y v-r y • B (v'-v)) := by abel
      rw [he]
      calc
        _ ≤ ‖P y v-P x v-A (y-x)‖+‖P y v'-P y v-r y • B (v'-v)‖ := norm_add_le _ _
        _ ≤ _ := by linarith
  rcases le_total (r x) (r y) with h | h
  · rw [max_eq_right h]
    exact hordered x y v v' xs ys vs v's h
  · rw [max_eq_left h]
    simpa only [norm_sub_rev y x, norm_sub_rev v' v, norm_sub_rev (P y v') (P x v)] using
      hordered y x v' v ys xs v's vs h

/-- Separation identifies the meridional point and, at a positive radius,
the independent height. At zero radius no height identification is needed. -/
theorem meridional_eq_of_image_eq (P : E → H → F) (r : E → ℝ)
    {x y : E} {v v' : H} (hr : 0 ≤ r x) (hr' : 0 ≤ r y)
    (hl : (‖y-x‖+max (r x) (r y)*‖v'-v‖)/4 ≤ ‖P y v'-P x v‖)
    (he : P y v' = P x v) :
    y = x ∧ (0 < r x → v' = v) := by
  rw [he, sub_self, norm_zero] at hl
  have hm : 0 ≤ max (r x) (r y)*‖v'-v‖ :=
    mul_nonneg (hr.trans (le_max_left _ _)) (norm_nonneg _)
  have hxy : ‖y-x‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  have hy : y = x := sub_eq_zero.mp (norm_eq_zero.mp hxy)
  subst y
  simp only [sub_self, norm_zero, max_self, zero_add] at hl
  refine ⟨rfl, fun hpos => ?_⟩
  have hn : ‖v'-v‖ ≤ 0 := nonpos_of_mul_nonpos_left (by linarith) hpos
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))

/-- Summing the error along finitely many consecutive pieces. No differentiability
is required at the break points. -/
theorem chain_secant_error (f : E → F) (A : E →L[ℝ] F)
    (x : ℕ → E) (γ : ℝ) (n : ℕ)
    (h : ∀ i < n, ‖f (x (i+1))-f (x i)-A (x (i+1)-x i)‖ ≤
      γ*‖x (i+1)-x i‖) :
    ‖f (x n)-f (x 0)-A (x n-x 0)‖ ≤
      γ*∑ i ∈ Finset.range n, ‖x (i+1)-x i‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hn := h n (Nat.lt_succ_self n)
    have he : f (x (n+1))-f (x 0)-A (x (n+1)-x 0) =
        (f (x n)-f (x 0)-A (x n-x 0)) +
          (f (x (n+1))-f (x n)-A (x (n+1)-x n)) := by
      simp only [map_sub]
      abel
    rw [he, Finset.sum_range_succ, mul_add]
    exact (norm_add_le _ _).trans (add_le_add hi hn)

/-- The conclusion for a finite piecewise smooth or affine path after each
piece has been estimated: the total secant is close to the same linear map. -/
theorem chain_injective_bound (f : E → F) (A : E →L[ℝ] F)
    (x : ℕ → E) (γ : ℝ) (n : ℕ)
    (hA : ∀ v, ‖v‖ ≤ ‖A v‖)
    (hl : (∑ i ∈ Finset.range n, ‖x (i+1)-x i‖) = ‖x n-x 0‖)
    (h : ∀ i < n, ‖f (x (i+1))-f (x i)-A (x (i+1)-x i)‖ ≤
      γ*‖x (i+1)-x i‖) :
    (1-γ)*‖x n-x 0‖ ≤ ‖f (x n)-f (x 0)‖ := by
  have he := chain_secant_error f A x γ n h
  rw [hl] at he
  have ht := norm_sub_norm_le (A (x n-x 0)) (f (x n)-f (x 0))
  rw [norm_sub_rev (A (x n-x 0)) (f (x n)-f (x 0))] at ht
  linarith [hA (x n-x 0)]

/-- Smooth version: (59) implies (60) by the mean value inequality on
convex sets of meridional points and independent heights. -/
theorem meridional_derivative_lower (P : E → H → F) (A : E →L[ℝ] F)
    (B : H →L[ℝ] F) (r : E → ℝ) (s : Set E) (t : Set H)
    (γ : ℝ) (hγ : γ ≤ 1/20)
    (hr : ∀ x ∈ s, 0 ≤ r x) (cs : Convex ℝ s) (ct : Convex ℝ t)
    (hA : ∀ e, ‖e‖/2 ≤ ‖A e‖) (hB : ∀ v, ‖v‖ ≤ ‖B v‖)
    (ho : ∀ e v, ⟪A e, B v⟫ = 0)
    (Dx : E → H → E →L[ℝ] F) (Dv : E → H → H →L[ℝ] F)
    (hdx : ∀ x ∈ s, ∀ v ∈ t,
      HasFDerivWithinAt (fun y => P y v) (Dx x v) s x)
    (hdv : ∀ x ∈ s, ∀ v ∈ t,
      HasFDerivWithinAt (P x) (Dv x v) t v)
    (hx : ∀ x ∈ s, ∀ v ∈ t, ‖Dx x v-A‖ ≤ γ)
    (hv : ∀ x ∈ s, ∀ v ∈ t, ‖Dv x v-r x • B‖ ≤ γ*r x)
    {x y : E} {v v' : H} (xs : x ∈ s) (ys : y ∈ s) (vs : v ∈ t) (v's : v' ∈ t) :
    (‖y-x‖+max (r x) (r y)*‖v'-v‖)/4 ≤ ‖P y v'-P x v‖ := by
  apply meridional_secant_lower P A B r s t γ hγ hr hA hB ho _ _ xs ys vs v's
  · intro x xs y ys v vs
    exact cs.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z zs => hdx z zs v vs) (fun z zs => hx z zs v vs) xs ys
  · intro y ys v vs v' v's
    have h := ct.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z zs => hdv y ys z zs) (fun z zs => hv y ys z zs) vs v's
    change ‖P y v' - P y v - r y • B (v'-v)‖ ≤ γ*r y*‖v'-v‖ at h
    simpa only [mul_assoc] using h

/-- On a compact source, globally separated pairs cannot collide under
a sufficiently small uniform perturbation. Local separation within a fixed
distance is the only additional condition needed to preserve embeddings. -/
theorem compact_injective_perturbation {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    (f : X → Y) (hf : Continuous f) (hi : Function.Injective f)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε > 0, ∀ g : X → Y,
      (∀ x, dist (g x) (f x) < ε) →
      (∀ x y, dist x y < δ → g x = g y → x = y) →
      Function.Injective g := by
  let s : Set (X × X) := {p | δ ≤ dist p.1 p.2}
  have hs : IsCompact s := (isClosed_le continuous_const
    (continuous_fst.dist continuous_snd)).isCompact
  by_cases hne : s.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hs.exists_isMinOn hne
      ((hf.comp continuous_fst).dist (hf.comp continuous_snd)).continuousOn
    have hd : 0 < dist (f p.1) (f p.2) := by
      apply dist_pos.mpr
      intro he
      have hxy := hi he
      change δ ≤ dist p.1 p.2 at hp
      rw [hxy, dist_self] at hp
      linarith
    refine ⟨dist (f p.1) (f p.2)/3, by positivity, ?_⟩
    intro g hg hl x y he
    by_cases hxy : dist x y < δ
    · exact hl x y hxy he
    · have hmem : (x,y) ∈ s := le_of_not_gt hxy
      have hsep : dist (f p.1) (f p.2) ≤ dist (f x) (f y) := hmin hmem
      have ht := dist_triangle (f x) (g x) (f y)
      rw [he, dist_comm (f x) (g y)] at ht
      have hx := hg x
      have hy := hg y
      rw [he] at hx
      linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro g hg hl x y he
    apply hl x y _ he
    by_contra! h
    exact hne ⟨(x,y), h⟩

end PL
