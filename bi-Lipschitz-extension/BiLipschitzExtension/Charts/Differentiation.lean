module

public import BiLipschitzExtension.Charts.Frame

@[expose] public section
noncomputable section
open Set Filter Topology
namespace BiLipschitzExtension

/-- Exact directional derivative identity for the normal completion, including
the case in which the normal coordinate is the height coordinate. -/
theorem normalDerivative {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p v : ℝ → V) (t u : ℝ → ℝ) (s c p'height u' : ℝ) (p' v' : V)
    (ht0 : t s ≠ 0) (hp : HasDerivAt p p' s) (hv : HasDerivAt v v' s)
    (ht : HasDerivAt t p'height s) (hu : HasDerivAt u u' s) :
    HasDerivAt (fun z => p z + ((u z-c)/t z) • v z)
      (p' + (u' / t s - ((u s-c)/t s)*p'height / t s) • v s +
        ((u s-c)/t s) • v') s := by
  have h := hp.add (((hu.sub_const c).div ht ht0).smul hv)
  convert h using 1
  have he : u' / t s - ((u s-c)/t s)*p'height / t s =
      (u' * t s - (u s-c)*p'height) / t s^2 := by
    field_simp
  change _ = p' + (((u s-c)/t s) • v' + _) 
  rw [he]
  abel

/-- Restricting a smooth map to the phase line differentiates in the
phase coordinate only. -/
theorem phaseDerivative {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (W : X × ℝ → Y) (w : X) (s : ℝ) (A : X × ℝ →L[ℝ] Y) (b : Y)
    (hA : HasFDerivAt W A (w,s))
    (hb : HasDerivAt (fun z => W (w,z)) b s) :
    A (0,1) = b := by
  have hline : HasDerivAt (fun z : ℝ => (w,z)) (0,1) s :=
    (hasDerivAt_const s w).prodMk (hasDerivAt_id s)
  exact (hA.comp_hasDerivAt s hline).unique hb

/-- Chain rule for the oscillation with a slow parameter and a fast phase.
The term multiplied by the phase speed is exact. -/
theorem oscillationDerivative {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (W : X × ℝ → Y) (w : ℝ → X) (phase χ : ℝ → ℝ)
    (s speed χ' : ℝ) (w' : X) (value : Y) (A : X × ℝ →L[ℝ] Y)
    (hW : HasFDerivAt W A (w s,phase s))
    (hPhaseLine : HasDerivAt (fun z => W (w s,z)) value (phase s))
    (hw : HasDerivAt w w' s) (hphase : HasDerivAt phase speed s)
    (hχ : HasDerivAt χ χ' s) :
    HasDerivAt (fun z => χ z • W (w z, phase z))
      ((χ s * speed) • value + (χ' • W (w s,phase s) + χ s • A (w',0))) s := by
  have hA := phaseDerivative W (w s) (phase s) A value hW hPhaseLine
  have hwp : HasDerivAt (fun z => (w z, phase z)) (w',speed) s :=
    hw.prodMk hphase
  have h := hχ.smul (hW.comp_hasDerivAt s hwp)
  convert h using 1
  · rfl
  have ht : (w',speed) = (w',0) + speed • ((0:X),(1:ℝ)) := by simp
  rw [ht,map_add,map_smul,hA,smul_add,smul_smul]
  simp only [Function.comp_apply]
  abel

/-- The uniform singular-value bound survives a small operator perturbation. -/
theorem lower_perturbation {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A E : X →L[ℝ] Y) {μ : ℝ} (hA : ∀ v, μ * ‖v‖ ≤ ‖A v‖)
    (hE : ‖E‖ ≤ μ/2) (v : X) : (μ/2) * ‖v‖ ≤ ‖(A+E) v‖ := by
  have h1 := (E.le_opNorm v).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
  have h2 := norm_sub_le ((A+E) v) (E v)
  change ‖(A v + E v) - E v‖ ≤ _ at h2
  rw [add_sub_cancel_right] at h2
  linarith [hA v]

end BiLipschitzExtension
end
