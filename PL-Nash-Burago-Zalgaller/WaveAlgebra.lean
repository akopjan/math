module

public import WaveNoCollision

@[expose] public section

/-! Linear algebra of one harmonic wave (36). At a point the derivative of the
wave is `A + α ⊗ (c P + d Q)` with `P = (b²/2) g` and `Q = √2 b e`, where `g`
represents the phase covector `α` on the image of `A` and `e` is a unit
normal. For the wave itself `c = 1 - 2 d²`; for averages only `|c| ≤ 1`. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace PL

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The derivative of a wave with coefficients `c, d`. -/
def waveDeriv (A : E →L[ℝ] F) (α : E →L[ℝ] ℝ) (P Q : F) (c d : ℝ) : E →L[ℝ] F :=
  A+α.smulRight (c • P+d • Q)

theorem waveDeriv_apply (A : E →L[ℝ] F) (α : E →L[ℝ] ℝ) (P Q : F) (c d : ℝ) (v : E) :
    waveDeriv A α P Q c d v = A v+α v • (c • P+d • Q) := rfl

/-- Wave data at a point: the two directions of a wave of amplitude `b`. -/
structure WavePoint (A : E →L[ℝ] F) (α : E →L[ℝ] ℝ) (b : ℝ) (g e : F) : Prop where
  rep : ∀ v, ⟪g,A v⟫ = α v
  normal : ∀ v, ⟪e,A v⟫ = 0
  perp : ⟪g,e⟫ = 0
  unit : ‖e‖ = 1

namespace WavePoint
variable {A : E →L[ℝ] F} {α : E →L[ℝ] ℝ} {b : ℝ} {g e : F}

theorem norm_sq (h : WavePoint A α b g e) (c d : ℝ) (v : E) :
    ‖waveDeriv A α ((b^2/2) • g) ((Real.sqrt 2*b) • e) c d v‖^2 =
      ‖A v‖^2+(α v)^2*(b^2*(c+2*d^2)+c^2*b^4*‖g‖^2/4) := by
  have h2 : Real.sqrt 2^2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 := h.rep v
  have h3 := h.normal v
  rw [waveDeriv_apply,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  have h4 : ⟪e,e⟫ = (1:ℝ) := by rw [real_inner_self_eq_norm_sq,h.unit]; norm_num
  have h5 := h.perp
  have h1' : ⟪A v,g⟫ = α v := by rw [real_inner_comm]; exact h1
  have h3' : ⟪A v,e⟫ = (0:ℝ) := by rw [real_inner_comm]; exact h3
  have h5' : ⟪e,g⟫ = (0:ℝ) := by rw [real_inner_comm]; exact h5
  simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,conj_trivial,
    h1,h1',h3,h3',h4,h5,h5']
  linear_combination ((α v)^2*d^2*b^2)*h2

theorem abs_le (h : WavePoint A α b g e) (v : E) : |α v| ≤ ‖g‖*‖A v‖ := by
  rw [← h.rep]; exact abs_real_inner_le_norm _ _

theorem same (T : Submodule ℝ E) (P Q : F) (c d : ℝ) (hT : ∀ z ∈ T, α z = 0) :
    ∀ z ∈ T, waveDeriv A α P Q c d z = A z := by
  intro z hz
  rw [waveDeriv_apply,hT z hz,zero_smul,add_zero]

theorem inner_eq (h : WavePoint A α b g e) (T : Submodule ℝ E) (hT : ∀ z ∈ T, α z = 0) (c d : ℝ) :
    ∀ z ∈ T, ∀ w, ⟪waveDeriv A α ((b^2/2) • g) ((Real.sqrt 2*b) • e) c d z,
      waveDeriv A α ((b^2/2) • g) ((Real.sqrt 2*b) • e) c d w⟫ = ⟪A z,A w⟫ := by
  intro z hz w
  rw [same T _ _ c d hT z hz,waveDeriv_apply]
  have h1 : ⟪A z,g⟫ = (0:ℝ) := by rw [real_inner_comm,h.rep,hT z hz]
  have h2 : ⟪A z,e⟫ = (0:ℝ) := by rw [real_inner_comm,h.normal]
  simp only [inner_add_right,inner_smul_right,h1,h2]
  ring

/-- All averages of the wave derivative keep at least half of every length. -/
theorem cluster_two (h : WavePoint A α b g e) (T : Submodule ℝ E) (hT : ∀ z ∈ T, α z = 0)
    (hb : |b| * ‖g‖ ≤ 1/2) (c d : ℝ) (hc : |c| ≤ 1) :
    DerivCluster A T 2 (waveDeriv A α ((b^2/2) • g) ((Real.sqrt 2*b) • e) c d) where
  same := same T _ _ c d hT
  inner := h.inner_eq T hT c d
  lower := fun v => by
    have h1 := h.norm_sq c d v
    have h2 := h.abs_le v
    have h3 : (b*α v)^2 ≤ (1/4)*‖A v‖^2 := by
      have : |b*α v| ≤ 1/2*‖A v‖ := by
        rw [abs_mul]
        calc |b| * |α v| ≤ |b| * (‖g‖*‖A v‖) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
          _ = |b| * ‖g‖*‖A v‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      have := pow_le_pow_left₀ (abs_nonneg _) this 2
      rw [sq_abs] at this
      linarith
    have hc' := (_root_.abs_le.mp hc).1
    have h4 : (α v)^2*(b^2*(c+2*d^2)+c^2*b^4*‖g‖^2/4) ≥ -(b*α v)^2 := by
      have e1 : (α v)^2*(b^2*(c+2*d^2)+c^2*b^4*‖g‖^2/4) =
        (b*α v)^2*c+2*(b*α v*d)^2+(α v*c*b^2*‖g‖/2)^2 := by ring
      rw [e1]
      nlinarith [sq_nonneg (b*α v),sq_nonneg (b*α v*d),sq_nonneg (α v*c*b^2*‖g‖/2)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,h1]
    nlinarith [sq_nonneg ‖A v‖]

/-- The wave derivative itself does not shorten anything. -/
theorem cluster_one (h : WavePoint A α b g e) (T : Submodule ℝ E) (hT : ∀ z ∈ T, α z = 0) (d : ℝ) :
    DerivCluster A T 1 (waveDeriv A α ((b^2/2) • g) ((Real.sqrt 2*b) • e) (1-2*d^2) d) where
  same := same T _ _ _ d hT
  inner := h.inner_eq T hT _ d
  lower := fun v => by
    have h1 := h.norm_sq (1-2*d^2) d v
    apply le_of_sq_le_sq _ (by positivity)
    rw [one_mul,h1]
    have e1 : (α v)^2*(b^2*(1-2*d^2+2*d^2)+(1-2*d^2)^2*b^4*‖g‖^2/4) =
      (b*α v)^2+(α v*(1-2*d^2)*b^2*‖g‖/2)^2 := by ring
    rw [e1]
    nlinarith [sq_nonneg (b*α v),sq_nonneg (α v*(1-2*d^2)*b^2*‖g‖/2)]

/-- Metric of the wave: the prescribed rank-one term up to fourth order. -/
theorem metric (h : WavePoint A α b g e) (d : ℝ) (hd : |d| ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ)
    (hb : |b| * ‖g‖ ≤ δ) (v : E) :
    ‖A v‖^2+(b*α v)^2 ≤
        ‖waveDeriv A α ((b^2/2) • g) ((Real.sqrt 2*b) • e) (1-2*d^2) d v‖^2 ∧
      ‖waveDeriv A α ((b^2/2) • g) ((Real.sqrt 2*b) • e) (1-2*d^2) d v‖^2 ≤
        ‖A v‖^2+(b*α v)^2+δ^4*‖A v‖^2 := by
  have h1 := h.norm_sq (1-2*d^2) d v
  have e1 : (α v)^2*(b^2*(1-2*d^2+2*d^2)+(1-2*d^2)^2*b^4*‖g‖^2/4) =
    (b*α v)^2+(α v*(1-2*d^2)*b^2*‖g‖/2)^2 := by ring
  rw [h1,e1]
  refine ⟨by nlinarith [sq_nonneg (α v*(1-2*d^2)*b^2*‖g‖/2)],?_⟩
  have h2 := h.abs_le v
  have hd2 : d^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hd
  have h3 : |1-2*d^2| ≤ 1 := _root_.abs_le.mpr ⟨by linarith,by nlinarith [sq_nonneg d]⟩
  have h4 : |α v*(1-2*d^2)*b^2*‖g‖/2| ≤ δ^2*‖A v‖ := by
    have e2 : |α v*(1-2*d^2)*b^2*‖g‖/2| = |α v| * |1-2*d^2| * (|b|^2*‖g‖)/2 := by
      rw [abs_div,abs_mul,abs_mul,abs_mul,abs_norm,abs_pow]; norm_num; ring
    rw [e2]
    have h5 : |α v| * |1-2*d^2| ≤ ‖g‖*‖A v‖*1 :=
      mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
    have h6 : |α v| * |1-2*d^2| * (|b|^2*‖g‖) ≤ ‖g‖*‖A v‖*1*(|b|^2*‖g‖) :=
      mul_le_mul_of_nonneg_right h5 (by positivity)
    have h7 : (|b| * ‖g‖)^2 ≤ δ^2 := pow_le_pow_left₀ (by positivity) hb 2
    have h8 : ‖g‖*‖A v‖*1*(|b|^2*‖g‖) = (|b| * ‖g‖)^2*‖A v‖ := by ring
    have h9 := mul_le_mul_of_nonneg_right h7 (norm_nonneg (A v))
    have h10 : 0 ≤ δ^2*‖A v‖ := by positivity
    linarith
  have h5 := pow_le_pow_left₀ (abs_nonneg _) h4 2
  rw [sq_abs] at h5
  have h6 : (δ^2*‖A v‖)^2 = δ^4*‖A v‖^2 := by ring
  linarith

end WavePoint
end PL