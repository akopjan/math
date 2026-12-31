module

public import BiLipschitzExtension.Collar.Fill.Annuli

@[expose] public section
noncomputable section
namespace BiLipschitzExtension

/-- A shell map sufficiently close to the identity fills the cube with uniform
bi-Lipschitz and displacement bounds. The metric ball-image estimate is the
topological input to the supported dilation corrections. -/
theorem fill_of_ballImage {n : ℕ} (hI : BallImage n) : Fill n := by
  intro b L hb hb' hL
  let σ := b/100
  let lam := 1-25*σ
  let N : ℕ := 1024*(n+1)
  let M := L*(L*2*L*2)^N
  let a : ℝ := 6*(N:ℝ)+1
  have ha : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α:=ℝ) N]
  have ha' : 0 < a := by linarith
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hL' : 0 ≤ L := by linarith
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨min (σ/(L+1)) (σ/(128*a)), max M 2, 4*a, ?_,
    (show 1 ≤ (2:ℝ) by norm_num).trans (le_max_right _ _), by linarith, ?_⟩
  · exact lt_min (by positivity) (by positivity)
  · intro e g he he' hg hge
    obtain ⟨G,hGb,hGc,hout,hin⟩ := Filling.correctedCollar hI hb hb'
      (show σ = b/100 by rfl) (show lam = 1-25*σ by rfl) hL he
      (he'.trans (min_le_left _ _)) g hg hge
    exact Filling.glueAnnuli hb hb' rfl rfl hM ha' he (he'.trans (min_le_right _ _))
      hGb hGc hout hin

end BiLipschitzExtension
end
