module

public import BiLipschitzExtension.Charts.Scaled

@[expose] public section
noncomputable section
open Set
namespace BiLipschitzExtension

variable {m : ℕ}

theorem height_weighted_deriv (u : E (m+1)) (hu : u ∈ half m) (i : ℕ) :
    height u ^ i * ‖iteratedFDeriv ℝ i height u‖ ≤ height u := by
  have ht : 0 < height u := hu
  let L := EuclideanSpace.proj (𝕜:=ℝ) (Fin.last m)
  have hL : norm L ≤ 1 := L.opNorm_le_bound (by norm_num) fun x => by
    simpa [L,Real.norm_eq_abs] using (PiLp.norm_apply_le (p:=2) x (Fin.last m))
  have hf : fderiv ℝ (height (m:=m)) = fun _ => L :=
    funext fun x => L.fderiv
  cases i with
  | zero => simp [norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_of_pos ht]
  | succ i =>
    rw [norm_iteratedFDeriv_fderiv.symm,hf]
    cases i with
    | zero =>
      simp only [Nat.zero_add,norm_iteratedFDeriv_zero,pow_one]
      exact mul_le_of_le_one_right ht.le hL
    | succ i =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _) L,Pi.zero_apply,norm_zero,mul_zero]
      exact ht.le

/-- Multiplication by the height compensates for the loss of one scaled
derivative. This holds for arbitrary normed targets. -/
theorem scaled_height_fderiv {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E (m+1) → Y} (hf : scaled f) : scaled (fun u => height u • fderiv ℝ f u) := by
  have hH (l : ℕ) : ContDiff ℝ l (height (m:=m)) :=
    (EuclideanSpace.proj (𝕜:=ℝ) (Fin.last m)).contDiff
  have hF (l : ℕ) : ContDiffOn ℝ l (fderiv ℝ f) (half m) := by
    intro u hu
    exact (((hf.1 (l+1)).contDiffAt ((isOpen_half m).mem_nhds hu)).fderiv_right_succ).contDiffWithinAt
  refine ⟨fun l => (hH l).contDiffOn.smul (hF l),?_⟩
  intro l
  obtain ⟨B,hB,hB'⟩ := scaled_bound hf (l+1)
  refine ⟨∑ i ∈ Finset.range (l+1), (l.choose i : ℝ)*B,?_⟩
  intro u hu
  have ht : 0 < height u := hu
  have ho := isOpen_half m
  have hn := ho.mem_nhds hu
  have hd := norm_iteratedFDerivWithin_smul_le (hH l).contDiffOn (hF l)
    ho.uniqueDiffOn hu (n:=l) le_rfl
  have hp : ContDiffAt ℝ l (fun y => height y • fderiv ℝ f y) u :=
    ((hH l).contDiffOn.smul (hF l)).contDiffAt hn
  rw [iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn hp hu] at hd
  have h₁ (i : ℕ) : iteratedFDerivWithin ℝ i height (half m) u = iteratedFDeriv ℝ i height u :=
    iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn (hH i).contDiffAt hu
  have h₂ (i : ℕ) : iteratedFDerivWithin ℝ i (fderiv ℝ f) (half m) u =
      iteratedFDeriv ℝ i (fderiv ℝ f) u :=
    iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn ((hF i).contDiffAt hn) hu
  simp only [h₁,h₂,norm_iteratedFDeriv_fderiv] at hd
  refine (mul_le_mul_of_nonneg_left hd (pow_nonneg ht.le _)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have he : height u ^ i * height u ^ (l-i) = height u ^ l := by
    rw [← pow_add,Nat.add_sub_of_le hi']
  rw [← he]
  have hbound := height_weighted_deriv u hu i
  have hbound' := hB' (l-i+1) (by omega) u hu
  calc
    _ = (l.choose i : ℝ) * (height u^i * ‖iteratedFDeriv ℝ i height u‖) *
        (height u^(l-i) * ‖iteratedFDeriv ℝ (l-i+1) f u‖) := by ring
    _ ≤ (l.choose i : ℝ) * height u *
        (height u^(l-i) * ‖iteratedFDeriv ℝ (l-i+1) f u‖) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (by positivity)) (by positivity)
    _ = (l.choose i : ℝ) * (height u^(l-i+1) * ‖iteratedFDeriv ℝ (l-i+1) f u‖) := by
      rw [pow_succ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound' (by positivity)

theorem scaled_jac (F : Fields m) : scaled (jac F) := scaled_height_fderiv F.pBound

end BiLipschitzExtension
end
