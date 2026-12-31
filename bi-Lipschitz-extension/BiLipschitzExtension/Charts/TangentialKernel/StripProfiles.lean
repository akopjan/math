module

public import BiLipschitzExtension.Charts.TangentialKernel.StripBounds
public import BiLipschitzExtension.Charts.TangentialKernel.StripDerivative
public import BiLipschitzExtension.Charts.HeightCutoff

@[expose] public section
noncomputable section
open Set Filter Topology
namespace BiLipschitzExtension

variable {m : ℕ}

namespace WindowScaled

theorem of_order {I Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : I → Set (E (m+1))} {f : I → E (m+1) → Y}
    (hs : ∀ i l x, x ∈ C i → ContDiffAt ℝ (l:ℕ) (f i) x)
    (hB : ∀ l : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ i x, x ∈ C i →
      height x ^ l * ‖iteratedFDeriv ℝ l (f i) x‖ ≤ B) : WindowScaled C f := by
  refine ⟨hs,?_⟩
  intro l
  choose B hB0 hB' using hB
  let J := 1 + ∑ j ∈ Finset.range (l+1), B j
  refine ⟨J,le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hB0 j),?_⟩
  intro j hj i x hx
  have hh := Finset.single_le_sum (fun k (_ : k ∈ Finset.range (l+1)) => hB0 k)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact (hB' j i x hx).trans (hh.trans (by dsimp [J]; linarith))

theorem height_profile (l h : ℝ) (hl : 0 < l) (hh : 0 < h)
    (g : ℝ → ℝ) (hg : Velocity.Smooth g) :
    WindowScaled (heightCell m l h) (fun i x => g (height x / dyadicScale i)) := by
  let L := EuclideanSpace.proj (𝕜:=ℝ) (Fin.last m)
  have he (i : ℤ) : (fun x : E (m+1) => g (height x / dyadicScale i)) =
      fun x => g ((dyadicScale i)⁻¹ • L x+0) := by
    funext x
    simp [L,height,div_eq_inv_mul,smul_eq_mul]
  apply of_order
  · intro i l x _
    rw [he]
    exact ((hg l).comp (((dyadicScale i)⁻¹ • L).contDiff.add contDiff_const)).contDiffAt
  · intro k
    obtain ⟨B,hB,hBd⟩ := derivative_bound_compact (isCompact_Icc (a:=l) (b:=h)) (hg k)
    refine ⟨(h*‖L‖)^k*B,by positivity,?_⟩
    intro i x hx
    rw [he]
    have hs := dyadicScale_pos i
    have hw : height x / dyadicScale i ∈ Icc l h :=
      ⟨(le_div_iff₀ hs).mpr hx.1,(div_le_iff₀ hs).mpr hx.2⟩
    have hcompact : ‖iteratedFDeriv ℝ k g ((dyadicScale i)⁻¹ • L x+0)‖ ≤ B := by
      simpa [L,height,div_eq_inv_mul,smul_eq_mul] using hBd _ hw
    exact affine_scale_weighted_deriv L hs 0 g k (hg k) x
      (show 0 ≤ height x from (heightCell_subset_half hl i hx).le) hx.2 hB hcompact

theorem periodic_phase {I Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : I → Set (E (m+1))} (hC : ∀ i, C i ⊆ half m)
    (j : Fin (m+1)) (a : I → ℝ) (ha : ∀ i, 0 < a i)
    (N H : ℝ) (hN : 0 < N) (hH : 0 < H) (hh : ∀ i x, x ∈ C i → height x ≤ H*a i)
    {w : E (m+1) → E (m+1)} (hw : scaled w)
    (K : ℝ) (hK : ∀ x ∈ half m, ‖w x‖ ≤ K)
    (U : E (m+1) × ℝ → Y) (hU : Velocity.Smooth U)
    (hper : ∀ w, Function.Periodic (fun s => U (w,s)) 1) :
    WindowScaled C (fun i x => U (w x,tangentialPhase j (a i) N x)) := by
  let p (i : I) := tangentialPhase j (a i) N
  have hphase : ∀ i (k : ℕ), ContDiff ℝ k (p i) := fun i _ => (p i).contDiff
  have hwC := of_scaled hw hC
  apply comp_bounded (f:=fun i x => (w x,p i x))
    (fun i l x hx => (hwC.1 i l x hx).prodMk (hphase i l).contDiffAt) hU hC
  · intro l
    obtain ⟨B,hB,hBw⟩ := hwC.2 l
    refine ⟨max B (H*N),hB.trans (le_max_left _ _),?_⟩
    intro k hk hkl i x hx
    have ht : 0 < height x := hC i hx
    have hP : height x^k * ‖iteratedFDeriv ℝ k (p i) x‖ ≤ H*N := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hp' : fderiv ℝ (fun x => p i x) = fun _ => p i := funext fun _ => (p i).fderiv
      rw [norm_iteratedFDeriv_fderiv.symm,hp']
      cases k with
      | zero =>
        simp only [pow_one,norm_iteratedFDeriv_zero]
        have h := tangentialPhase_norm j (a i) N
        rw [abs_of_pos (div_pos hN (ha i))] at h
        refine (mul_le_mul_of_nonneg_left h ht.le).trans ?_
        calc
          height x * (N/a i) = (height x/a i)*N := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ (ha i)).mpr (hh i x hx)) hN.le
      | succ k =>
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _) (p i),Pi.zero_apply,norm_zero,mul_zero]
        positivity
    have hpow := pow_nonneg ht.le k
    refine (mul_le_mul_of_nonneg_left
      (prod_jet (hwC.1 i k x hx) (hphase i k).contDiffAt) hpow).trans ?_
    rw [mul_max_of_nonneg _ _ hpow]
    exact max_le_max (hBw k hkl i x hx) hP
  · intro l
    obtain ⟨B,hB,hBound⟩ := smooth_periodic_bounds hU hper (Metric.closedBall 0 K)
      (isCompact_closedBall _ _) l
    exact ⟨B,hB,fun k hk i x hx => hBound k hk _ (by simpa using hK x (hC i hx)) _⟩

end WindowScaled

theorem intervalPlateau_div_smooth {l l' h' h : ℝ} (hl : 0 < l) (hl' : l < l')
    (hh' : h' < h) : Velocity.Smooth (fun t => intervalPlateau l l' h' h t / t) := by
  intro k
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const : ContDiffAt ℝ k (fun _ : ℝ => (0:ℝ)) 0).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hl] with y hy
    have hz := intervalPlateau_zero hl' hh' (Or.inl (le_of_lt hy))
    simp [hz]
  · exact (intervalPlateau_smooth l l' h' h k).contDiffAt.div contDiffAt_id hx

end BiLipschitzExtension
end
