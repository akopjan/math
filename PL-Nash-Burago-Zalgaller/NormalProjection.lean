module

public import WaveFields
public import WaveAnalysis

@[expose] public section

/-! The projection orthogonal to the image of an injective operator, and its
smooth dependence on the operator. -/

noncomputable section
open Set Filter Topology Metric
open scoped BigOperators RealInnerProductSpace ContDiff
namespace PL

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Projection orthogonal to the image of `B`. -/
def orthQ (B : E →L[ℝ] F) : F →L[ℝ] F := ContinuousLinearMap.id ℝ F-B.comp (pseudoInv B)

theorem orthQ_apply (B : E →L[ℝ] F) (w : F) : orthQ B w = w-B (pseudoInv B w) := rfl

theorem orthQ_range {B : E →L[ℝ] F} (hB : Function.Injective B) (v : E) : orthQ B (B v) = 0 := by
  rw [orthQ_apply,pseudoInv_apply B hB,sub_self]

theorem inner_orthQ {B : E →L[ℝ] F} (hB : Function.Injective B) (w : F) (v : E) :
    ⟪orthQ B w,B v⟫ = 0 := by
  have h := gram_pseudoInv B hB w
  rw [orthQ_apply,inner_sub_left,← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.adjoint_inner_left,h,sub_self]

theorem orthQ_idem {B : E →L[ℝ] F} (hB : Function.Injective B) (w : F) :
    orthQ B (orthQ B w) = orthQ B w := by
  conv_lhs => rw [orthQ_apply B w,map_sub,orthQ_range hB,sub_zero]

theorem orthQ_pythag {B : E →L[ℝ] F} (hB : Function.Injective B) (w : F) :
    ‖w‖^2 = ‖orthQ B w‖^2+‖B (pseudoInv B w)‖^2 := by
  have h1 : w = orthQ B w+B (pseudoInv B w) := by rw [orthQ_apply]; abel
  conv_lhs => rw [h1]
  rw [norm_add_sq_real,inner_orthQ hB]; ring

theorem orthQ_norm_le {B : E →L[ℝ] F} (hB : Function.Injective B) (w : F) : ‖orthQ B w‖ ≤ ‖w‖ :=
  le_of_sq_le_sq (by have := orthQ_pythag hB w; nlinarith [sq_nonneg ‖B (pseudoInv B w)‖])
    (norm_nonneg _)

theorem contDiff_adjoint {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun A : E →L[ℝ] F => ContinuousLinearMap.adjoint A) := by
  have h : IsBoundedLinearMap ℝ (fun A : E →L[ℝ] F => ContinuousLinearMap.adjoint A) := by
    refine ⟨⟨fun a b => map_add _ a b,fun c a => ?_⟩,1,one_pos,fun a => ?_⟩
    · rw [map_smulₛₗ]; rfl
    · rw [one_mul]; exact (LinearIsometryEquiv.norm_map _ a).le
  exact h.contDiff

theorem contDiffAt_orthQ {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {k : WithTop ℕ∞}
    {B : G → E →L[ℝ] F} {s : G} (hB : ContDiffAt ℝ k B s) (hi : Function.Injective (B s)) :
    ContDiffAt ℝ k (fun s => orthQ (B s)) s := by
  have h1 : ContDiffAt ℝ k (fun s => ContinuousLinearMap.adjoint (B s)) s :=
    contDiff_adjoint.contDiffAt.comp s hB
  have h2 : ContDiffAt ℝ k (fun s => gramOp (B s)) s := h1.clm_comp hB
  have h3 : ContDiffAt ℝ k (fun s => Ring.inverse (gramOp (B s))) s := by
    obtain ⟨u,hu⟩ := gramOp_isUnit (B s) hi
    have h4 : ContDiffAt ℝ k Ring.inverse ((u : E →L[ℝ] E)) := contDiffAt_ringInverse ℝ u
    rw [hu] at h4
    exact h4.comp s h2
  exact contDiffAt_const.sub (hB.clm_comp (h3.clm_comp h1))

/-- Smooth approximation of a continuous map with compact support. -/
theorem smooth_approx_infty {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (hP : Continuous P) (ε : ℝ) (hε : 0 < ε) :
    ∃ P' : E → F, ContDiff ℝ ∞ P' ∧ ∀ x, ‖P' x-P x‖ ≤ ε := by
  obtain ⟨P',h1,h2,-⟩ := hP.exists_contDiff_approx ⊤ (ε := fun _ => ε) continuous_const (fun _ => hε)
  exact ⟨P',h1,fun x => by rw [← dist_eq_norm]; exact (h2 x).le⟩

/-- Smoothness of a radial cutoff which is constant near zero. -/
theorem contDiff_radial {χ : ℝ → ℝ} {ρ₀ : ℝ} (hρ : 0 < ρ₀) (h0 : ∀ r, r ≤ ρ₀ → χ r = 0)
    (hs : ContDiffOn ℝ ∞ χ (Ioi 0)) : ContDiff ℝ ∞ (fun y : E => χ ‖y‖) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · have h1 : (fun y : E => χ ‖y‖) =ᶠ[𝓝 y] fun _ => (0:ℝ) := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const
        (show ‖y‖ < ρ₀ by rw [hy,norm_zero]; exact hρ)] with z hz
      exact h0 _ hz.le
    exact contDiffAt_const.congr_of_eventuallyEq h1
  · exact (hs.contDiffAt (Ioi_mem_nhds (norm_pos_iff.mpr hy))).comp y (contDiffAt_norm ℝ hy)

/-- Difference of two blended values. `r' ≤ r` are the radii, `Θ`, `Θ'` the
linear models of `R`, `R'`. -/
theorem blend_pair {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R R' Θ Θ' : F} {κ κ' x x' r r' d C C₁ L δ ε : ℝ}
    (hκ : κ ∈ Icc (0:ℝ) 1) (hκ' : κ' ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) (hx' : x' ∈ Icc (0:ℝ) 1)
    (hr' : 0 ≤ r') (hL₀ : 0 ≤ L) (hle : r' ≤ r) (hd : 0 ≤ d) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (h1 : |κ-κ'| ≤ C*d) (h2 : r-r' ≤ C*d) (h3 : r'*|x-x'| ≤ δ*(r-r'))
    (hout : L < r → x = 1) (hout' : L < r' → x' = 1)
    (h4 : r ≤ L → ‖(R-Θ)-(R'-Θ')‖ ≤ ε*d) (h5 : r' ≤ L → ‖R'‖ ≤ C₁*r') :
    ‖((κ*(1-x)) • R-(κ'*(1-x')) • R')-(κ*(1-x)) • (Θ-Θ')‖ ≤ (ε+C₁*C*L+C₁*δ*C)*d := by
  have hdC : 0 ≤ C*d := mul_nonneg hC hd
  by_cases hL' : r' ≤ L
  swap
  · rw [hout (by linarith),hout' (by linarith)]
    simp only [sub_self,mul_zero,zero_smul,norm_zero]
    positivity
  have hL0 : 0 ≤ L := hr'.trans hL'
  have e1 : ((κ*(1-x)) • R-(κ'*(1-x')) • R')-(κ*(1-x)) • (Θ-Θ') =
      (κ*(1-x)) • ((R-Θ)-(R'-Θ'))+((κ-κ')*(1-x)+κ'*(x'-x)) • R' := by module
  rw [e1]
  have a1 : |κ*(1-x)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hκ.1 (by linarith [hx.2]))]
    exact mul_le_one₀ hκ.2 (by linarith [hx.2]) (by linarith [hx.1])
  have a2 : ‖(κ*(1-x)) • ((R-Θ)-(R'-Θ'))‖ ≤ ε*d := by
    rw [norm_smul,Real.norm_eq_abs]
    by_cases hL : r ≤ L
    · exact (mul_le_of_le_one_left (norm_nonneg _) a1).trans (h4 hL)
    · rw [hout (by linarith)]; simp only [sub_self,mul_zero,abs_zero,zero_mul]; positivity
  have a3 : |(κ-κ')*(1-x)+κ'*(x'-x)| ≤ C*d+|x-x'| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg (show 0 ≤ 1-x by linarith [hx.2])]
      exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith [hx.1])).trans h1
    · rw [abs_mul,abs_of_nonneg hκ'.1,abs_sub_comm x' x]
      exact mul_le_of_le_one_left (abs_nonneg _) hκ'.2
  have a4 : ‖((κ-κ')*(1-x)+κ'*(x'-x)) • R'‖ ≤ (C₁*C*L+C₁*δ*C)*d := by
    rw [norm_smul,Real.norm_eq_abs]
    calc _ ≤ (C*d+|x-x'|)*(C₁*r') := mul_le_mul a3 (h5 hL') (norm_nonneg _) (by positivity)
      _ = C₁*(C*d)*r'+C₁*(r'*|x-x'|) := by ring
      _ ≤ C₁*(C*d)*L+C₁*(δ*(C*d)) := by
          refine add_le_add (mul_le_mul_of_nonneg_left hL' (by positivity))
            (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h2 hδ)) hC₁)
      _ = _ := by ring
  refine (norm_add_le _ _).trans ?_
  linarith

end PL
