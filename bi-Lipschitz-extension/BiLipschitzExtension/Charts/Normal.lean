module

public import BiLipschitzExtension.Charts.Scaled

@[expose] public section
noncomputable section
open Set Filter Topology
namespace BiLipschitzExtension

/-- Assemble a normal correction from its cutoff and displacement fields.
The bound on the matrix correction is separate from the derivative of the
cutoff. In the transition region the full equation is only required at
previously regular points. -/
theorem normalUpdate {m : ℕ} (F : Fields m) (χ : E (m+1) → ℝ)
    (V : E (m+1) → E (m+1)) (B : E (m+1) → Frame m)
    (hχ : scaled χ) (hV : scaled V) (hB : scaled B)
    (hχ01 : ∀ u ∈ half m, χ u ∈ Icc (0:ℝ) 1)
    {μ e : ℝ} (hμ : 0 < μ) (hμA : ∀ u ∈ half m, ∀ v, μ*‖v‖ ≤ ‖F.A u v‖)
    (hBe : ∀ u ∈ half m, ‖B u‖ ≤ μ/2) (hVe : ∀ u ∈ half m, ‖V u‖ ≤ e)
    (hVreg : EqOn V (fun _ => 0) (regular F))
    (hBreg : EqOn B (fun _ => 0) (regular F))
    (C : Set (E (m+1))) (hC : IsOpen C) (hC' : C ⊆ half m)
    (hχC : EqOn χ (fun _ => 1) C)
    (hBC : ∀ u ∈ C, height u • fderiv ℝ (fun x => F.P x + V x) u = F.A u+B u) :
    ∃ G : Fields m, preserve F G e ∧ C ⊆ regular G := by
  let G : Fields m :=
    ⟨fun x => F.P x+χ x • V x,fun x => F.A x+χ x • B x,
      scaled_add F.pBound (scaled_smul hχ hV),
      scaled_add F.aBound (scaled_smul hχ hB),
      ⟨μ/2,by positivity,fun u hu v => lower_perturbation (F.A u) (χ u • B u)
        (hμA u hu) (by
          rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hχ01 u hu).1]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hχ01 u hu).2).trans (hBe u hu)) v⟩⟩
  have hp : EqOn G.P F.P (regular F) := by
    intro u hu
    change F.P u + χ u • V u = F.P u
    rw [show V u = 0 from hVreg hu, smul_zero,add_zero]
  have hA : EqOn G.A F.A (regular F) := by
    intro u hu
    change F.A u + χ u • B u = F.A u
    rw [show B u = 0 from hBreg hu]
    ext v
    simp
  refine ⟨G,⟨?_,hp,hA,regular_preserved hp hA⟩,?_⟩
  · intro u hu
    change dist (F.P u + χ u • V u) (F.P u) ≤ e
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (hχ01 _ hu).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ01 _ hu).2).trans (hVe u hu)
  · apply interior_maximal _ hC
    intro u hu
    have hN : ∀ᶠ z in 𝓝 u, z ∈ C := hC.mem_nhds hu
    have he : G.P =ᶠ[𝓝 u] fun z => F.P z + V z := hN.mono fun z hz => by
      change F.P z + χ z • V z = _
      simp [hχC hz]
    have hAe : G.A u = F.A u+B u := by
      change F.A u + χ u • B u = _
      simp [hχC hu]
    exact ⟨hC' hu,by rw [jac,he.fderiv_eq,hAe,hBC u hu]⟩

end BiLipschitzExtension
end
