module

public import BiLipschitzExtension.Product.Lift
public import Mathlib.Geometry.Euclidean.Inversion.Basic

@[expose] public section
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace BiLipschitzExtension

theorem height_pole (m : ℕ) : height (pole m) = 1 := by simp [height,pole]

theorem norm_pole (m : ℕ) : ‖pole m‖ = 1 := by simp [pole]

theorem invBall_eq_inversion {m : ℕ} (u : E (m+1)) :
    invBall u = EuclideanGeometry.inversion (-pole m) (Real.sqrt 2) u := by
  unfold invBall EuclideanGeometry.inversion
  change _ = (Real.sqrt 2 / dist u (-pole m))^2 • (u - -pole m) + -pole m
  rw [dist_eq_norm,sub_neg_eq_add, div_pow, Real.sq_sqrt (by norm_num)]
  abel

theorem invBall_involutive (m : ℕ) : Function.Involutive (@invBall m) := by
  intro u
  simp only [invBall_eq_inversion]
  exact EuclideanGeometry.inversion_inversion _ (Real.sqrt_ne_zero'.mpr (by norm_num)) u

theorem invBall_dist {m : ℕ} {u v : E (m+1)}
    (hu : u ≠ -pole m) (hv : v ≠ -pole m) :
    dist (invBall u) (invBall v) = 2 / (‖u+pole m‖ * ‖v+pole m‖) * dist u v := by
  rw [invBall_eq_inversion,invBall_eq_inversion,
    EuclideanGeometry.dist_inversion_inversion hu hv, Real.sq_sqrt (by norm_num)]
  simp [dist_eq_norm]

theorem invBall_norm_identity {m : ℕ} {u : E (m+1)} (hu : u ≠ -pole m) :
    1 - ‖invBall u‖^2 = 4 * height u / ‖u+pole m‖^2 := by
  have hn : ‖u+pole m‖ ≠ 0 := fun h => hu (eq_neg_of_add_eq_zero_left (norm_eq_zero.mp h))
  have hi : @inner ℝ (E (m+1)) _ (u+pole m) (pole m) = height u + 1 := by
    simp [pole,height, EuclideanSpace.inner_single_right]
  unfold invBall
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 2 / ‖u+pole m‖^2), real_inner_smul_left,
    hi,norm_pole]
  field_simp
  <;> ring

theorem half_invBall {m : ℕ} {u : E (m+1)} (hu : u ∈ half m) :
    invBall u ∈ Metric.ball 0 1 := by
  have hn : u ≠ -pole m := by
    intro ha
    have h0 : height u = -1 := by rw [ha]; simp [height,pole]
    have hh : 0 < height u := hu
    linarith
  have ht : 0 < height u := hu
  have hp : 0 < 4*height u/‖u+pole m‖^2 := by
    suffices h : 0 < ‖u+pole m‖ by positivity
    exact norm_pos_iff.mpr (fun h => hn (eq_neg_of_add_eq_zero_left h))
  have hn' := invBall_norm_identity hn
  rw [Metric.mem_ball,dist_zero_right]
  nlinarith [norm_nonneg (invBall u)]

theorem ball_invBall {m : ℕ} {u : E (m+1)} (hu : u ∈ Metric.ball 0 1) :
    invBall u ∈ half m := by
  have hb : ‖u‖ < 1 := by simpa [Metric.mem_ball,dist_zero_right] using hu
  have h1 : invBall u ≠ -pole m := by
    intro hh
    have hp : invBall (-pole m) = -pole m := by
      rw [invBall_eq_inversion,EuclideanGeometry.inversion_self]
    have he : u = -pole m := by
      rw [← invBall_involutive m u,hh,hp]
    rw [he,norm_neg,norm_pole] at hb
    exact lt_irrefl _ hb
  have h := invBall_norm_identity h1
  rw [invBall_involutive m u] at h
  have ht : 0 < 1 - ‖u‖^2 := by nlinarith [norm_nonneg u]
  have hb' : 0 < ‖invBall u + pole m‖ ^ 2 := by
    apply sq_pos_of_ne_zero
    exact fun h => h1 (eq_neg_of_add_eq_zero_left (norm_eq_zero.mp h))
  have he : 0 < 4 * height (invBall u) := (div_pos_iff_of_pos_right hb').mp (h ▸ ht)
  change 0 < height (invBall u)
  linarith


/-- Normalize by the height before inversion, and by distance to the
unit sphere afterwards. -/
theorem invBall_near {m : ℕ} {u v : E (m+1)} (hu : u ∈ half m) (hv : v ∈ half m)
    (h : dist u v ≤ height u / 2) :
    (1-‖invBall u‖) * (dist u v / height u) / 3 ≤ dist (invBall u) (invBall v) ∧
    dist (invBall u) (invBall v) ≤ 2*(1-‖invBall u‖) * (dist u v / height u) := by
  have ht : 0 < height u := hu
  have ht' : 0 < height v := hv
  have hu' : u ≠ -pole m := by
    intro hh
    rw [hh] at ht
    norm_num [height,pole] at ht
  have hv' : v ≠ -pole m := by
    intro hh
    rw [hh] at ht'
    norm_num [height,pole] at ht'
  let a := ‖u+pole m‖
  let b := ‖v+pole m‖
  let d := 1-‖invBall u‖
  have ha : 0 < a := norm_pos_iff.mpr fun h => hu' (eq_neg_of_add_eq_zero_left h)
  have hb : 0 < b := norm_pos_iff.mpr fun h => hv' (eq_neg_of_add_eq_zero_left h)
  have hcap : height u ≤ a := by
    have hA := PiLp.norm_apply_le (p:=2) (u+pole m) (Fin.last m)
    change |height u + height (pole m)| ≤ a at hA
    rw [height_pole,abs_of_pos (by linarith)] at hA
    linarith
  have hdiff : |a-b| ≤ dist u v := by
    have h0 := abs_norm_sub_norm_le (u+pole m) (v+pole m)
    rw [dist_eq_norm]
    simpa only [a,b, show u+pole m-(v+pole m)=u-v by abel] using h0
  have hab := abs_le.mp hdiff
  have hba : a/2 ≤ b := by linarith
  have hbb : b ≤ 3*a/2 := by linarith
  have huB : ‖invBall u‖ < 1 := by
    simpa [Metric.mem_ball,dist_zero_right] using half_invBall hu
  have hd : 0 < d := by dsimp [d]; linarith
  have hnt := invBall_norm_identity hu'
  have hnt' : d * (1+‖invBall u‖) = 4*height u/a^2 := by
    rw [← hnt]
    dsimp [d]
    ring
  have hcoef : 2 / (a*b) = d * ((1+‖invBall u‖)*a/(2*b)) / height u := by
    have hq : d * (1+‖invBall u‖) * a^2 = 4 * height u :=
      (eq_div_iff (pow_ne_zero 2 ha.ne')).mp hnt'
    field_simp
    nlinarith only [hq]
  have hqlo : 1/3 ≤ (1+‖invBall u‖)*a/(2*b) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (norm_nonneg (invBall u)) ha.le]
  have hqhi : (1+‖invBall u‖)*a/(2*b) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr huB.le) ha.le]
  rw [invBall_dist hu' hv']
  change d * (dist u v / height u) / 3 ≤ 2/(a*b)*dist u v ∧
    2/(a*b)*dist u v ≤ 2*d*(dist u v/height u)
  rw [hcoef,show d * ((1+‖invBall u‖)*a/(2*b)) / height u * dist u v =
    (d*(dist u v/height u))*((1+‖invBall u‖)*a/(2*b)) by ring]
  exact ⟨by
    rw [div_eq_mul_inv, show (3:ℝ)⁻¹ = 1/3 by norm_num]
    exact mul_le_mul_of_nonneg_left hqlo (by positivity),by
    rw [show 2*d*(dist u v/height u) = d*(dist u v/height u)*2 by ring]
    exact mul_le_mul_of_nonneg_left hqhi (by positivity)⟩


theorem invBall_inverse_near {m : ℕ} {u v : E (m+1)}
    (hu : u ∈ Metric.ball 0 1) (hv : v ∈ Metric.ball 0 1)
    (h : dist u v ≤ (1-‖u‖)/2) :
    dist (invBall u) (invBall v) / height (invBall u) ≤ 4 * dist u v / (1-‖u‖) := by
  have hu1 : ‖u‖ < 1 := by simpa [Metric.mem_ball,dist_zero_right] using hu
  have hv1 : ‖v‖ < 1 := by simpa [Metric.mem_ball,dist_zero_right] using hv
  have hu' : u ≠ -pole m := by
    intro he
    rw [he,norm_neg,norm_pole] at hu1
    exact (lt_irrefl _) hu1
  have hv' : v ≠ -pole m := by
    intro he
    rw [he,norm_neg,norm_pole] at hv1
    exact (lt_irrefl _) hv1
  let a := ‖u+pole m‖
  let b := ‖v+pole m‖
  let d := 1-‖u‖
  have ha : 0 < a := norm_pos_iff.mpr fun h => hu' (eq_neg_of_add_eq_zero_left h)
  have hb : 0 < b := norm_pos_iff.mpr fun h => hv' (eq_neg_of_add_eq_zero_left h)
  have hd : 0 < d := by dsimp [d]; linarith
  have hda : d ≤ a := by
    have ht := norm_sub_le (u+pole m) u
    rw [add_sub_cancel_left,norm_pole] at ht
    dsimp [a,d]
    linarith
  have hdiff : |a-b| ≤ dist u v := by
    have h0 := abs_norm_sub_norm_le (u+pole m) (v+pole m)
    rw [dist_eq_norm]
    simpa only [a,b, show u+pole m-(v+pole m)=u-v by abel] using h0
  have hb' : a ≤ 2*b := by linarith [(abs_le.mp hdiff).2]
  have ht : 0 < height (invBall u) := ball_invBall hu
  have heq := invBall_norm_identity (u:=invBall u) (by
    intro he
    have hp := invBall_involutive m u
    rw [he] at hp
    have hh : invBall (-pole m) = -pole m := by
      rw [invBall_eq_inversion,EuclideanGeometry.inversion_self]
    exact hu' (hp.symm.trans hh))
  rw [invBall_involutive m u] at heq
  have hrad : ‖invBall u+pole m‖ = 2/a := by
    have h0 := EuclideanGeometry.dist_inversion_center (-pole m) u (Real.sqrt 2)
    rw [← invBall_eq_inversion, Real.sq_sqrt (by norm_num)] at h0
    simpa [dist_eq_norm,a] using h0
  have hh : d * (1+‖u‖) * (2/a)^2 = 4*height (invBall u) := by
    rw [hrad] at heq
    have h' := (eq_div_iff (pow_ne_zero 2 (div_ne_zero (by norm_num) ha.ne'))).mp heq
    rw [← h']
    dsimp [d]
    ring
  have ht' : height (invBall u) = d*(1+‖u‖)/a^2 := by
    field_simp at hh ⊢
    nlinarith only [hh]
  rw [invBall_dist hu' hv']
  change 2 / (a*b) * dist u v / height (invBall u) ≤ 4 * dist u v / d
  rw [ht']
  have hfactor : 2/(a*b)*dist u v/(d*(1+‖u‖)/a^2) =
      (2*(a/b)/(1+‖u‖)) * (dist u v/d) := by
    have hp : 0 < 1+‖u‖ := by positivity
    field_simp
  rw [hfactor,show 4*dist u v/d = 4*(dist u v/d) by ring]
  apply mul_le_mul_of_nonneg_right _ (div_nonneg dist_nonneg hd.le)
  rw [div_le_iff₀ (by positivity)]
  have hcut : a/b ≤ 2 := (div_le_iff₀ hb).mpr hb'
  linarith [norm_nonneg u]

end BiLipschitzExtension
end
