module

public import SimplifiedStep

@[expose] public section

noncomputable section
open Set
namespace PL

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A chart making every desired contact-annihilating projective phase
linear. The open half-space condition ensures smooth invertibility. -/
def projectiveChart (h : E →L[ℝ] ℝ) (p v x : E) : E :=
  (h (x-p))⁻¹ • (x-p+v)

def projectiveChartInv (h : E →L[ℝ] ℝ) (p v z : E) : E :=
  p + (h z-1)⁻¹ • z-v

theorem projectiveChart_height (h : E →L[ℝ] ℝ) (p v x : E)
    (hv : h v = 1) (hx : h (x-p) ≠ 0) :
    h (projectiveChart h p v x) = 1+(h (x-p))⁻¹ := by
  simp only [projectiveChart,map_smul,map_add,hv,smul_eq_mul]
  field_simp [hx]

theorem projectiveChartInv_height (h : E →L[ℝ] ℝ) (p v z : E)
    (hv : h v = 1) (hz : h z-1 ≠ 0) :
    h (projectiveChartInv h p v z-p) = (h z-1)⁻¹ := by
  simp only [projectiveChartInv,map_sub,map_add,map_smul,smul_eq_mul,hv]
  field_simp [hz] <;> ring

theorem projectiveChart_left_inv (h : E →L[ℝ] ℝ) (p v x : E)
    (hv : h v = 1) (hx : h (x-p) ≠ 0) :
    projectiveChartInv h p v (projectiveChart h p v x) = x := by
  have hh := projectiveChart_height h p v x hv hx
  rw [projectiveChartInv,hh,add_sub_cancel_left,inv_inv,projectiveChart,smul_smul,
    mul_inv_cancel₀ hx,one_smul]
  abel

theorem projectiveChart_right_inv (h : E →L[ℝ] ℝ) (p v z : E)
    (hv : h v = 1) (hz : h z-1 ≠ 0) :
    projectiveChart h p v (projectiveChartInv h p v z) = z := by
  rw [projectiveChart,projectiveChartInv_height h p v z hv hz,inv_inv,
    projectiveChartInv,show p+(h z-1)⁻¹ • z-v-p+v = (h z-1)⁻¹ • z by abel,
    smul_smul,mul_inv_cancel₀ hz,one_smul]

/-- The chart is C² on its source half-space, including all projective
coordinates at once. -/
theorem projectiveChart_smooth (h : E →L[ℝ] ℝ) (p v : E) :
    ContDiffOn ℝ 2 (projectiveChart h p v) {x | 0 < h (x-p)} := by
  have hh : ContDiff ℝ 2 (fun x => h (x-p)) :=
    h.contDiff.comp (contDiff_id.sub contDiff_const)
  exact (hh.contDiffOn.inv (fun x hx => ne_of_gt hx)).smul
    ((contDiff_id.sub contDiff_const).add contDiff_const).contDiffOn

theorem projectiveChartInv_smooth (h : E →L[ℝ] ℝ) (p v : E) :
    ContDiffOn ℝ 2 (projectiveChartInv h p v) {z | 1 < h z} := by
  have hh : ContDiff ℝ 2 (fun z => h z-1) := h.contDiff.sub contDiff_const
  have hf := (hh.contDiffOn.inv (s := {z | 1 < h z})
    (fun z hz => sub_ne_zero.mpr (ne_of_gt hz))).smul contDiff_id.contDiffOn
  exact (contDiffOn_const.add hf).sub contDiffOn_const

theorem projectiveChart_phase (h α : E →L[ℝ] ℝ) (p v x : E)
    (hv : α v = 0) :
    α (projectiveChart h p v x) = α (x-p)/h (x-p) := by
  rw [projectiveChart,map_smul,map_add,hv,add_zero,smul_eq_mul,div_eq_mul_inv,mul_comm]

/-- An ordinary rank-one wave in chart coordinates pulls back to a
projective phase. Only the error bound is multiplied by the chart
derivative norm. In particular the leading perturbation is exactly zero
on each contact direction annihilated by the phase. -/
theorem pullback_rank_one_error
    (Φ : E → E) (V W : E → F)
    (x : E) (B : E →L[ℝ] E) (A A' : E →L[ℝ] F)
    (hΦ : HasFDerivAt Φ B x) (hV : HasFDerivAt V A (Φ x))
    (hW : HasFDerivAt W A' (Φ x))
    (α : E →L[ℝ] ℝ) (w : F) (ε : ℝ) (hε : 0 ≤ ε)
    (herr : ∀ v, ‖A' v-(A v+α v • w)‖ ≤ ε*‖v‖) :
    ∀ v, ‖fderiv ℝ (W ∘ Φ) x v -
      (fderiv ℝ (V ∘ Φ) x v+α (B v) • w)‖ ≤ ε*‖B‖*‖v‖ := by
  intro v
  rw [(hW.comp x hΦ).fderiv,(hV.comp x hΦ).fderiv]
  change ‖A' (B v)-(A (B v)+α (B v) • w)‖ ≤ _
  calc
    _ ≤ ε*‖B v‖ := herr _
    _ ≤ ε*(‖B‖*‖v‖) := mul_le_mul_of_nonneg_left (B.le_opNorm v) hε
    _ = _ := by ring

end PL
