module

public import MathlibImports

@[expose] public section

/-! A `C¹` map is Lipschitz on compact sets, convex or not. -/

noncomputable section
open Set Metric Topology Filter
namespace PL

section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A `C¹` map is Lipschitz on compact sets. -/
theorem lip_on_compact {K O : Set E} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) {f : E → F}
    (hf : ContDiffOn ℝ 1 f O) : ∃ L ≥ (0:ℝ), ∀ x ∈ K, ∀ y ∈ K, ‖f x-f y‖ ≤ L*‖x-y‖ := by
  by_contra hcon
  push_neg at hcon
  have hj (j : ℕ) : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
  choose x hx y hy hlt using fun j : ℕ => hcon (j:ℝ) (hj j)
  have hc : ContinuousOn f K := hf.continuousOn.mono hKO
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hc
  obtain ⟨a,ha,φ,hφ,hxa⟩ := hK.tendsto_subseq hx
  have hφ' := hφ.tendsto_atTop
  have hd : Tendsto (fun j => ‖x (φ j)-y (φ j)‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => 2*M/((φ j:ℕ):ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp hφ'
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
    filter_upwards [hφ'.eventually_ge_atTop 1] with j hj1
    have h2 : (0:ℝ) < ((φ j:ℕ):ℝ) := by exact_mod_cast hj1
    rw [le_div_iff₀ h2,mul_comm]
    have h3 := norm_sub_le (f (x (φ j))) (f (y (φ j)))
    linarith [hlt (φ j),hM _ (hx (φ j)),hM _ (hy (φ j))]
  have hya : Tendsto (fun j => y (φ j)) atTop (𝓝 a) := by
    have h1 : Tendsto (fun j => x (φ j)-y (φ j)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hd
    have h2 := hxa.sub h1
    rw [sub_zero] at h2
    exact h2.congr fun j => by simp
  obtain ⟨L,t,ht,hL⟩ := (hf.contDiffAt (hO.mem_nhds (hKO ha))).exists_lipschitzOnWith
  obtain ⟨j,⟨h1,h2⟩,h3⟩ := ((hxa.eventually ht).and (hya.eventually ht) |>.and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ' |>.eventually_ge_atTop (L:ℝ))).exists
  have h4 := hL.dist_le_mul _ h1 _ h2
  rw [dist_eq_norm,dist_eq_norm] at h4
  have h5 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (x (φ j)-y (φ j)))
  exact absurd (h4.trans h5) (not_le.mpr (hlt (φ j)))

end General

end PL
