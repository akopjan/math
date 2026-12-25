module
public import SecantGeometry

@[expose] public section
open scoped RealInnerProductSpace
namespace PL

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Dual form of (28). Testing every translate avoids choosing a projection
or a square root of a matrix. The two directions may come from different sectors. -/
def FanBound (A : E →L[ℝ] F) (L : G →ₗᵢ[ℝ] E) (η : ℝ) (w : F) : Prop :=
  ∀ z s : G, |⟪A (L z), w⟫| ≤
    Real.sqrt (‖z‖^2 - ‖A (L z)‖^2) * (η * ‖w - A (L s)‖)

/-- Cauchy-Schwarz for the deficit, including singular contractions. -/
theorem deficit_cross (A : E →L[ℝ] F) (hs : ∀ x, ‖A x‖ ≤ ‖x‖)
    (u v : E) (ho : ⟪u,v⟫ = 0) :
    |⟪A u,A v⟫| ≤ Real.sqrt (‖u‖^2 - ‖A u‖^2) * Real.sqrt (‖v‖^2 - ‖A v‖^2) := by
  have hp (x : E) := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hs x) 2)
  have h : discrim (‖u‖^2 - ‖A u‖^2) (-2*⟪A u,A v⟫) (‖v‖^2 - ‖A v‖^2) ≤ 0 := by
    apply discrim_le_zero
    intro t
    have h := hp (t • u + v)
    rw [map_add, map_smul, norm_add_sq_real, norm_add_sq_real,
      real_inner_smul_left, real_inner_smul_left, ho, norm_smul, norm_smul,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs] at h
    linarith only [h]
  unfold discrim at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (hp u), Real.sq_sqrt (hp v)]
  linarith only [h]

/-- §11. Uniform separation for independent heights. No inverse angular
Lipschitz constant occurs, even when the angular amplitude tends to zero. -/
theorem height_lower (A : E →L[ℝ] F) (Q : E →ₗᵢ[ℝ] F)
    (hc : ∀ x, ‖Q x - A x‖ ≤ ‖x‖ / 2)
    (h : F) (hn : ∀ x, ⟪Q x,h⟫ = 0) (x : E) :
    ‖x‖ ≤ 2 * ‖A x + h‖ ∧ ‖h‖ ≤ 2 * ‖A x + h‖ := by
  have he := norm_add_sq_real (Q x) h
  rw [hn, Q.norm_map] at he
  have hx : ‖x‖ ≤ ‖Q x + h‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith [sq_nonneg ‖h‖]
  have hh : ‖h‖ ≤ ‖Q x + h‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith [sq_nonneg ‖x‖]
  have ht := norm_sub_norm_le (Q x + h) (A x + h)
  rw [add_sub_add_right_eq_sub] at ht
  constructor <;> linarith only [ht,hx,hh,hc x]

/-- Return layer in (54). Only the restriction of the perturbation to L
needs to be small on the scale of the fixed deficit. -/
theorem restored_fan_bound (A B : E →L[ℝ] F) (Q : E →ₗᵢ[ℝ] F)
    (L : G →ₗᵢ[ℝ] E) (δ μ : ℝ) (hd : 0 ≤ δ) (hm : 0 ≤ μ)
    (hs : ∀ x, ‖A x‖ ≤ ‖x‖)
    (hc : ∀ x, ‖Q x - A x‖ ≤ ‖x‖ / 2)
    (hf : ∀ x, Real.sqrt (‖x‖^2 - ‖A x‖^2) ≤ δ * ‖x‖)
    (hp : ∀ z, ‖A (L z) - B (L z)‖ ≤
      μ * Real.sqrt (‖z‖^2 - ‖A (L z)‖^2))
    (v : E) (hv : ∀ z, ⟪L z,v⟫ = 0)
    (h : F) (hn : ∀ x, ⟪Q x,h⟫ = 0) (hb : ∀ z, ⟪B (L z),h⟫ = 0) :
    FanBound A L (2*(δ+μ)) (A v + h) := by
  intro z s
  have hx := height_lower A Q hc h hn (v - L s)
  rw [map_sub, sub_add_eq_add_sub] at hx
  have ht : ‖v‖ ≤ ‖v - L s‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sub_sq_real, real_inner_comm, hv]
    linarith [sq_nonneg ‖L s‖]
  have h₁ := deficit_cross A hs (L z) v (hv z)
  rw [L.norm_map] at h₁
  have h₂ := (abs_real_inner_le_norm (A (L z) - B (L z)) h).trans
    (mul_le_mul_of_nonneg_right (hp z) (norm_nonneg h))
  rw [inner_sub_left, hb, sub_zero] at h₂
  rw [inner_add_right]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have h₃ := mul_le_mul_of_nonneg_left (ht.trans hx.1) hd
  have h₄ := mul_le_mul_of_nonneg_left hx.2 hm
  rw [mul_assoc, mul_left_comm μ, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  linarith only [h₃,h₄,hf v]

/-- Equations (30)–(32) with a common normalized error. The error may
initially depend on both secant coordinates. We absorb it before dividing
by any scale, so the degenerate case b = 0 is included. -/
theorem fan_secant_rigidity [CompleteSpace G] [CompleteSpace F]
    (D K : G →L[ℝ] F) (H : G →L[ℝ] G) (a b : G) (w : F) (ε : ℝ)
    (metric : ∀ x, ‖D x‖^2 + ‖H x‖^2 = ‖x‖^2)
    (iso : ‖D b + K b‖ = ‖b‖)
    (hH : ∀ x, ‖H x‖ ≤ ‖x‖ / 4) (hinj : Function.Injective H)
    (hK : ‖K b‖ ≤ ‖H b‖ / 8)
    (eq : D (a-b) = K b - w)
    (fan : ∀ x s, |⟪D x,w⟫| ≤ ‖H x‖ * (‖w - D s‖ / 4 + ε))
    (hε : 0 ≤ ε) (comp : ⟪b,a-b⟫ ≤ ‖H b‖ * ε)
    (small : 256 * ε ≤ ‖H b‖ + ‖a-b‖) :
    a = b ∧ b = 0 ∧ w = 0 := by
  let z := a-b
  let t := ‖H b‖
  have ht : 0 ≤ t := norm_nonneg _
  have hr (x : G) : |⟪D x,w⟫| ≤ ‖H x‖ * (t / 32 + ε) := by
    have h := fan x (-(a-b))
    rw [map_neg, eq, show w - -(K b - w) = K b by abel] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by unfold t; linarith only [hK]) (norm_nonneg _))
  have hc : ‖D z‖ ≤ ‖z‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith only [metric z, sq_nonneg ‖H z‖]
  have hk := (real_inner_le_norm (D z) (K b)).trans
    (mul_le_mul hc hK (norm_nonneg _) (norm_nonneg _))
  have hw := (neg_le_abs _).trans (hr z)
  have he : ‖D z‖^2 = ⟪D z,K b⟫ - ⟪D z,w⟫ := by
    rw [← inner_sub_right, ← eq, show a-b = z from rfl, real_inner_self_eq_norm_sq]
  have hz : ‖z‖ ≤ t / 2 := by
    have hm : t/32 + ε ≤ (9*t + ‖z‖)/256 := by
      unfold z t
      linarith only [small]
    have hu := mul_le_mul (hH z) hm (by positivity) (by positivity)
    change ⟪D z,K b⟫ ≤ ‖z‖ * (t / 8) at hk
    by_contra! h
    have hp := mul_pos (by linarith : 0 < ‖z‖) (by linarith : 0 < 2*‖z‖ - t)
    nlinarith only [hp, metric z, he, hk, hw, hu,
      pow_le_pow_left₀ (norm_nonneg _) (hH z) 2, sq_nonneg ‖z‖]
  have heps : ε ≤ t/64 := by
    change 256*ε ≤ t + ‖z‖ at small
    linarith only [small,hz,ht]
  have hw' (x : G) : ⟪D x,w⟫ ≤ ‖H x‖ * (t/16) :=
    (le_abs_self _).trans ((hr x).trans
      (mul_le_mul_of_nonneg_left (by linarith only [heps,ht]) (norm_nonneg _)))
  have had : ‖D.adjoint w‖ ≤ t/64 := by
    have ha := hw' (D.adjoint w)
    rw [← ContinuousLinearMap.adjoint_inner_right,real_inner_self_eq_norm_sq] at ha
    have hu := mul_le_mul_of_nonneg_right (hH (D.adjoint w)) (by positivity : 0 ≤ t/16)
    by_contra! hn
    nlinarith only [ha,hu,mul_pos (by linarith : 0 < ‖D.adjoint w‖)
      (sub_pos.mpr hn)]
  have hsep := normalized_secant_separation D K H a b w metric iso hH
    (by linarith [norm_nonneg (H b)]) had (by unfold t at *; linarith only [hw' b]) eq
  change 161/480*t^2 ≤ _ at hsep
  change _ ≤ t*ε at comp
  have ht0 : t = 0 := by
    nlinarith only [hsep,comp,mul_le_mul_of_nonneg_left heps ht,sq_nonneg t]
  have hb : b = 0 := hinj (by rw [map_zero]; exact norm_eq_zero.mp ht0)
  have hab := sub_eq_zero.mp (norm_eq_zero.mp (show ‖a-b‖ = 0 by
    change ‖z‖ = 0
    linarith [norm_nonneg z]))
  rw [hab,hb,sub_zero,map_zero,map_zero,zero_sub] at eq
  exact ⟨hab,hb,neg_eq_zero.mp eq.symm⟩

/-- Quantitative large-radius contradiction (§12). Here d is the geometric
secant length. M and C may depend on the fixed old fan. The error ε is
measured against d, not against the unknown weight difference. -/
theorem large_radius_no_collision [CompleteSpace G] [CompleteSpace F]
    (D K : G →L[ℝ] F) (H : G →L[ℝ] G) (a b : G) (w e : F)
    (d ε M C : ℝ) (hd : 0 < d) (hε : 0 ≤ ε) (hm : 1 ≤ M) (hc : 1 ≤ C)
    (metric : ∀ x, ‖D x‖^2 + ‖H x‖^2 = ‖x‖^2)
    (iso : ‖D b + K b‖ = ‖b‖)
    (hH : ∀ x, ‖H x‖ ≤ ‖x‖ / 4) (low : ∀ x, ‖x‖ ≤ M * ‖H x‖)
    (hK : ‖K b‖ ≤ ‖H b‖ / 8)
    (eq : D (a-b) = K b - (w-e)) (he : ‖e‖ ≤ ε)
    (fan : ∀ x s, |⟪D x,w⟫| ≤ ‖H x‖ * (‖w - D s‖ / 4 + ε))
    (comp : ⟪b,a-b⟫ ≤ ‖b‖ * ε)
    (scale : ∀ s, d ≤ C * (‖a‖ + ‖w - D s‖) + ε)
    (small : 1024 * C * (M+2)^2 * ε ≤ d) : False := by
  have hM : 0 < M := by linarith
  have hC : 0 < C := by linarith
  have hinj : Function.Injective H := by
    intro x y h
    have p := low (x-y)
    rw [map_sub,h,sub_self,norm_zero,mul_zero] at p
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm p (norm_nonneg _)))
  have hf (x s : G) :
      |⟪D x,w-e⟫| ≤ ‖H x‖ * (‖w-e-D s‖/4 + (M+2)*ε) := by
    have hx : ‖D x‖ ≤ M * ‖H x‖ := by
      refine le_trans ?_ (low x)
      apply le_of_sq_le_sq _ (norm_nonneg _)
      linarith only [metric x,sq_nonneg ‖H x‖]
    have ht := norm_sub_norm_le (w-D s) (w-e-D s)
    rw [show w-D s-(w-e-D s) = e by abel] at ht
    rw [inner_sub_right]
    refine (abs_sub _ _).trans ((add_le_add (fan x s)
      ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul hx he (norm_nonneg _) (by positivity)))).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left
      (show ‖w-D s‖ ≤ ‖w-e-D s‖ + 4*ε by linarith only [ht,he,hε]) (norm_nonneg (H x))]
  have hs := scale (-(a-b))
  rw [map_neg,eq,show w - -(K b - (w-e)) = K b + e by abel] at hs
  let T := ‖H b‖ + ‖a-b‖
  have ht : 0 ≤ T := by unfold T; positivity
  have ha : ‖a‖ + ‖K b + e‖ ≤ (M+2)*T + ε := by
    have h := norm_add_le (a-b) b
    rw [sub_add_cancel] at h
    unfold T
    linarith only [h,low b,norm_add_le (K b) e,hK,he,norm_nonneg (H b),
      norm_nonneg (a-b),mul_nonneg hM.le (norm_nonneg (a-b))]
  have hd' : d ≤ C*((M+2)*T + 2*ε) := by
    linarith only [hs,mul_le_mul_of_nonneg_left ha hC.le,
      mul_le_mul_of_nonneg_right hc hε]
  have hsmall : 256*((M+2)*ε) ≤ T := by
    apply le_of_mul_le_mul_left _ (show 0 < C*(M+2) by positivity)
    have h₁ : 2 ≤ 768*(M+2)^2 := by nlinarith
    linarith only [small,hd',mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ C*ε by positivity)]
  have hcomp : ⟪b,a-b⟫ ≤ ‖H b‖ * ((M+2)*ε) := by
    linarith only [comp,mul_le_mul_of_nonneg_right (low b) hε,
      mul_nonneg (norm_nonneg (H b)) hε]
  obtain ⟨hab,hb,_⟩ := fan_secant_rigidity D K H a b (w-e) ((M+2)*ε)
    metric iso hH hinj hK eq hf (by positivity) hcomp hsmall
  have ht0 : T = 0 := by simp [T,hab,hb]
  rw [ht0] at hsmall hd'
  have hz : ε = 0 := by nlinarith [mul_nonneg hM.le hε]
  rw [hz] at hd'
  linarith

/-- Signed coefficients are essential here. A distance bound from the convex
hull alone would not suffice. No bound on individual coefficients is used. -/
theorem active_sum_bound {ι : Type*} [Fintype ι] (p : ι → E) (t : E)
    (d : ℝ) (gap : ∀ q ∈ affineSpan ℝ (Set.range p), d ≤ ‖t-q‖)
    (c : ι → ℝ) :
    |∑ i, c i| * d ≤ ‖∑ i, c i • (t - p i)‖ := by
  let m := ∑ i, c i
  by_cases hz : m = 0
  · change |m| * d ≤ _
    rw [hz,abs_zero,zero_mul]
    exact norm_nonneg _
  let a : ι → ℝ := fun i => m⁻¹ * c i
  have ha : ∑ i, a i = 1 := by
    unfold a
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hz
  have hq := affineCombination_mem_affineSpan ha p
  rw [Finset.affineCombination_eq_linear_combination _ _ _ ha] at hq
  have he : ∑ i, c i • (t - p i) = m • (t - ∑ i, a i • p i) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,Finset.smul_sum,
      smul_smul,a,← mul_assoc,mul_inv_cancel₀ hz,one_mul]
    rfl
  rw [he,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (gap _ hq) (abs_nonneg _)

/-- §11, return of the link. T is longitudinal projection. The radial
derivative may be merely bounded. The affine gap supplies the missing r. -/
theorem return_layer_estimate {ι : Type*} [Fintype ι]
    (p : ι → E) (t : E) (A B : E →L[ℝ] F) (L : G →ₗᵢ[ℝ] E)
    (T : E →L[ℝ] E) (rad : E →L[ℝ] ℝ)
    (d r l C M : ℝ) (hd : 0 < d) (hr : 0 ≤ r) (hl : r ≤ 2 * Real.sqrt l)
    (hc : 0 ≤ C) 
    (gap : ∀ q ∈ affineSpan ℝ (Set.range p), d ≤ ‖t-q‖)
    (split : ∀ z, ∃ c : ι → ℝ,
      T (L z) = ∑ i, c i • (t-p i) ∧ rad (L z) = r * ∑ i, c i)
    (ht : ∀ x, ‖T x‖ ≤ ‖x‖)
    (diff : ∀ x, ‖A x - B x‖ ≤ C * (r * ‖T x‖ + |rad x|))
    (low : ∀ z, ‖z‖ ≤ M * Real.sqrt (‖z‖^2 - ‖A (L z)‖^2)) (z : G) :
    ‖A (L z) - B (L z)‖ ≤ (2 * C * (1 + 1/d) * M * Real.sqrt l) *
      Real.sqrt (‖z‖^2 - ‖A (L z)‖^2) := by
  obtain ⟨c,htc,hrc⟩ := split z
  have h := active_sum_bound p t d gap c
  rw [← htc] at h
  have htz := ht (L z)
  rw [L.norm_map] at htz
  have hsum := (le_div_iff₀ hd).mpr (h.trans htz)
  refine (diff _).trans ?_
  rw [hrc,abs_mul,abs_of_nonneg hr]
  calc
    _ ≤ C * (r * ‖z‖ + r * (‖z‖/d)) := by gcongr
    _ = C * (1 + 1/d) * r * ‖z‖ := by ring
    _ ≤ C * (1 + 1/d) * (2 * Real.sqrt l) *
        (M * Real.sqrt (‖z‖^2 - ‖A (L z)‖^2)) := by
      have := low z
      gcongr
    _ = _ := by ring

end PL

namespace PL
open scoped RealInnerProductSpace
variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- §12. The radial and angular increments can be added at once. Their
combined magnitude need not be small relative to the longitudinal one. -/
theorem FanBound.add_normal {A : E →L[ℝ] F} {L : G →ₗᵢ[ℝ] E}
    {η : ℝ} {w : F} (h : FanBound A L η w) (hη : 0 ≤ η)
    (v : F) (hw : ⟪w,v⟫ = 0) (hv : ∀ z, ⟪A (L z),v⟫ = 0) :
    FanBound A L η (w+v) := by
  intro z s
  rw [inner_add_right,hv,add_zero,add_sub_right_comm]
  refine (h z s).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ hη) (Real.sqrt_nonneg _))
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_add_sq_real,inner_sub_left,hw,hv]
  linarith [sq_nonneg ‖v‖]
end PL
