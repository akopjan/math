module

public import BiLipschitzExtension.Contracts

@[expose] public section
noncomputable section
open Set
namespace BiLipschitzExtension

variable {m k : ℕ}

def half (m : ℕ) := {u : E (m+1) | 0 < height u}

def sd (x y z : ProdE m k) : ℝ :=
  max (dist y.1 z.1 / height x.1) (dist y.2 z.2)

def liftEst (U : Set (ProdE m k)) (H : ProdE m k → ProdE m k)
    (A e b K : ℝ) : Prop :=
  (∀ x ∈ U, sd x x (H x) ≤ A*e) ∧
    ∀ x ∈ U, ∀ y ∈ U, sd x x y < b →
      sd x x y ≤ K*sd x (H x) (H y) ∧ sd x (H x) (H y) ≤ K*sd x x y

def upper (m k : ℕ) := Set.prod (half m) (cube k 1)
def Psi (P : E (m+1) → E (m+1)) (x : ProdE m k) := (P x.1, x.2)
def tubeEnds (m k : ℕ) (ρ : ℝ) : Set (ProdE m k) :=
  {x | x ∈ upper m k ∧ ∃ i, 1-ρ < |x.2 i|}

theorem height_dist (u v : E (m+1)) : |height u - height v| ≤ dist u v := by
  simpa [height, dist_eq_norm, Real.norm_eq_abs] using
    (PiLp.norm_apply_le (p:=2) (u-v) (Fin.last m))

theorem scaled_chart_pair (P : E (m+1) → E (m+1)) (x : ProdE m k)
    (b M : ℝ) (ht : 0 < height x.1) (hM : 1 ≤ M)
    (h : BL M (Metric.closedBall 0 b) fun v => P (x.1 + height x.1 • v))
    (y z : ProdE m k)
    (hy : dist y.1 x.1 ≤ b * height x.1) (hz : dist z.1 x.1 ≤ b * height x.1) :
    sd x y z ≤ M * dist (Psi P y) (Psi P z) ∧
      dist (Psi P y) (Psi P z) ≤ M * sd x y z := by
  let t := height x.1
  let y' := t⁻¹ • (y.1-x.1)
  let z' := t⁻¹ • (z.1-x.1)
  have hy' : y' ∈ Metric.closedBall 0 b := by
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [show y' = t⁻¹ • (y.1-x.1) by rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_eq_div, ← dist_eq_norm]
    exact (div_le_iff₀ ht).mpr hy
  have hz' : z' ∈ Metric.closedBall 0 b := by
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [show z' = t⁻¹ • (z.1-x.1) by rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_eq_div, ← dist_eq_norm]
    exact (div_le_iff₀ ht).mpr hz
  have h1 : x.1 + t • y' = y.1 := by simp [y',smul_smul,ht.ne',t]
  have h2 : x.1 + t • z' = z.1 := by simp [z',smul_smul,ht.ne',t]
  have hd : dist y' z' = dist y.1 z.1 / t := by
    dsimp [y',z']
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ht.le),
      inv_mul_eq_div, dist_sub_right]
  have hs := h y' hy' z' hz'
  unfold Pair at hs
  change dist y' z' ≤ M * dist (P (x.1+t • y')) (P (x.1+t • z')) ∧
    dist (P (x.1+t • y')) (P (x.1+t • z')) ≤ M * dist y' z' at hs
  rw [h1,h2,hd] at hs
  simp only [sd, Psi, Prod.dist_eq]
  constructor
  · apply max_le
    · exact hs.1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
    · exact (le_mul_of_one_le_left dist_nonneg hM).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
  · apply max_le
    · exact hs.2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
    · exact (le_mul_of_one_le_left dist_nonneg hM).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))

/-- The lift uses one choice at each point, then tests both choices in the
same chart when comparing nearby inputs. -/
theorem lift (m k : ℕ) (hc : Charts m) (L ρ : ℝ) (hl : 1 ≤ L)
    (hr : 0 < ρ) (hr' : ρ < 1) :
    ∃ (P : E (m+1) → E (m+1)) (c b K A e₀ : ℝ),
      0 < c ∧ c < 1/8 ∧ 0 < b ∧ 1 ≤ K ∧ 1 ≤ A ∧ 0 < e₀ ∧
      EqOn P invBall (Metric.ball (pole m) b) ∧
      ∀ (e : ℝ) (h : ProdE m k → ProdE m k), 0 ≤ e → e ≤ e₀ →
        BL L (cylinder m k 1) h → Close e (cylinder m k 1) h id →
        EqOn h id (ends m k ρ) →
        ∃ H : ProdE m k → ProdE m k,
          let U := Set.prod (halo m c) (cube k 1)
          liftEst U H A e b K ∧ EqOn (Psi P ∘ H) (h ∘ Psi P) U ∧
            EqOn H id (tubeEnds m k ρ) := by
  classical
  obtain ⟨P,c,b,M,hc,hc',hb,hb',hM,heq,hP,hchart⟩ := hc
  let U := Set.prod (halo m c) (cube k 1)
  have hM0 : 0 < M := by linarith
  let e₀ := b / (16*M*M)
  have hsmall : 0 < e₀ := by dsimp [e₀]; positivity
  refine ⟨P,c,b/4,M*L*M,M,e₀,hc,hc',by positivity,?_,hM,hsmall,?_,?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM hl) hM
  · exact heq.mono (Metric.ball_subset_ball (by linarith))
  intro e h he he' hL hd hend
  have hMe : M*e ≤ b/16 := by
    have hh := (le_div_iff₀ (show 0 < 16*M*M by positivity)).mp he'
    nlinarith [mul_nonneg (sub_nonneg.mpr hM) (mul_nonneg hM0.le he)]
  have heB : e < b/M := by
    apply (lt_div_iff₀ hM0).mpr
    rw [mul_comm]
    linarith
  have hU : ∀ x ∈ U, Psi P x ∈ cylinder m k 1 := by
    intro x hx
    exact ⟨Metric.mem_ball.mpr (by
      change dist (P x.1) 0 < 1
      rw [dist_zero_right]
      linarith [hP x.1 (hchart _ hx.1).1]),
      hx.2⟩
  have hex : ∀ x ∈ U, ∃ y : E (m+1), dist y x.1 ≤ M*e*height x.1 ∧
      P y = (h (Psi P x)).1 := by
    intro x hx
    obtain ⟨ht,hB,hR⟩ := hchart _ hx.1
    have hcoord : dist (h (Psi P x)).1 (P x.1) ≤ e := by
      exact (le_max_left _ _).trans (hd _ (hU x hx))
    obtain ⟨v,hv,hv'⟩ := hR (Metric.mem_ball.mpr (hcoord.trans_lt heB))
    refine ⟨x.1+height x.1 • v, ?_,hv'⟩
    have h0 : (0 : E (m+1)) ∈ Metric.closedBall 0 b := by simp [hb.le]
    have hbv := (hB v hv 0 h0).1
    change dist v 0 ≤ M * dist (P (x.1+height x.1 • v)) (P (x.1+height x.1 • 0)) at hbv
    change P (x.1+height x.1 • v) = _ at hv'
    rw [smul_zero,add_zero,hv'] at hbv
    rw [dist_zero_right] at hbv
    have hvb := hbv.trans (mul_le_mul_of_nonneg_left hcoord hM0.le)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    nlinarith [mul_le_mul_of_nonneg_left hvb ht.le]
  let lifted (x : ProdE m k) (hx : x ∈ U) : ProdE m k :=
    ((hex x hx).choose, (h (Psi P x)).2)
  let H := fun x : ProdE m k => if hx : x ∈ U then lifted x hx else x
  have hH (x : ProdE m k) (hx : x ∈ U) : H x = lifted x hx := dite_eq_left hx
  have hproj (x : ProdE m k) (hx : x ∈ U) : Psi P (H x) = h (Psi P x) := by
    rw [hH x hx]
    exact Prod.ext (hex x hx).choose_spec.2 rfl
  have hdisp1 (x : ProdE m k) (hx : x ∈ U) :
      dist (H x).1 x.1 ≤ M*e*height x.1 := by
    rw [hH x hx]
    exact (hex x hx).choose_spec.1
  have hdisp2 (x : ProdE m k) (hx : x ∈ U) : dist (H x).2 x.2 ≤ e := by
    rw [hH x hx]
    exact (le_max_right _ _).trans (hd _ (hU x hx))
  refine ⟨H,⟨?_,?_⟩,hproj,?_⟩
  · intro x hx
    have ht := (hchart _ hx.1).1
    apply max_le
    · rw [dist_comm,div_le_iff₀ ht]
      exact hdisp1 x hx
    · rw [dist_comm]
      exact (hdisp2 x hx).trans (le_mul_of_one_le_left he hM)
  · intro x hx y hy hxy
    obtain ⟨ht,hB,_⟩ := hchart _ hx.1
    have ht' := (hchart _ hy.1).1
    have hxy1 : dist y.1 x.1 ≤ (b/4)*height x.1 := by
      have hh := (le_max_left _ _).trans_lt hxy
      rw [div_lt_iff₀ ht,dist_comm] at hh
      exact hh.le
    have hty : height y.1 ≤ 2 * height x.1 := by
      have hh := (le_abs_self (height y.1 - height x.1)).trans (height_dist y.1 x.1)
      nlinarith [mul_le_mul_of_nonneg_right (show b/4 ≤ 1 by linarith) ht.le]
    have hX : dist (H x).1 x.1 ≤ b*height x.1 :=
      (hdisp1 x hx).trans (mul_le_mul_of_nonneg_right (by linarith) ht.le)
    have hY : dist (H y).1 x.1 ≤ b*height x.1 := by
      calc
        _ ≤ dist (H y).1 y.1 + dist y.1 x.1 := dist_triangle _ _ _
        _ ≤ (M*e)*height y.1 + (b/4)*height x.1 := add_le_add (hdisp1 y hy) hxy1
        _ ≤ b*height x.1 := by
          have hh := mul_le_mul hMe hty ht'.le (by positivity : 0 ≤ b/16)
          nlinarith
    have i := scaled_chart_pair P x b M ht hM hB x y
      (by simp [mul_nonneg hb.le ht.le])
      (hxy1.trans (mul_le_mul_of_nonneg_right (by linarith) ht.le))
    have o := scaled_chart_pair P x b M ht hM hB (H x) (H y) hX hY
    rw [hproj x hx,hproj y hy] at o
    have hh := hL _ (hU x hx) _ (hU y hy)
    unfold Pair at hh
    constructor
    · calc
        _ ≤ M*dist (Psi P x) (Psi P y) := i.1
        _ ≤ M*(L*dist (h (Psi P x)) (h (Psi P y))) :=
          mul_le_mul_of_nonneg_left hh.1 hM0.le
        _ ≤ M*L*M*sd x (H x) (H y) := by
          rw [show M*L*M*sd x (H x) (H y) = M*(L*(M*sd x (H x) (H y))) by ring]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left o.2 (by linarith)) hM0.le
    · calc
        _ ≤ M*dist (h (Psi P x)) (h (Psi P y)) := o.1
        _ ≤ M*(L*dist (Psi P x) (Psi P y)) := mul_le_mul_of_nonneg_left hh.2 hM0.le
        _ ≤ M*L*M*sd x x y := by
          rw [show M*L*M*sd x x y = M*(L*(M*sd x x y)) by ring]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left i.2 (by linarith)) hM0.le
  · intro x hx
    by_cases hxU : x ∈ U
    · have hfixed := hend (show Psi P x ∈ ends m k ρ from ⟨hU x hxU,hx.2⟩)
      have hh := hproj x hxU
      rw [hfixed] at hh
      have ht := (hchart _ hxU.1).1
      have hdist := scaled_chart_pair P x b M ht hM (hchart _ hxU.1).2.1
        (H x) x ((hdisp1 x hxU).trans (mul_le_mul_of_nonneg_right (by linarith) ht.le))
        (by simp [mul_nonneg hb.le ht.le])
      change Psi P (H x) = Psi P x at hh
      rw [hh,dist_self,mul_zero] at hdist
      unfold sd at hdist
      have h1 := (le_max_left _ _).trans hdist.1
      rw [div_le_iff₀ ht,zero_mul] at h1
      change H x = x
      have h2 : (Psi P (H x)).2 = (Psi P x).2 := congrArg Prod.snd hh
      exact Prod.ext (dist_le_zero.mp h1) h2
    · exact dite_eq_right hxU

end BiLipschitzExtension
end
