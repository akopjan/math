module

public import BiLipschitzExtension.Compact.LocalLimit
public import BiLipschitzExtension.Geometry.Moving

@[expose] public section
noncomputable section
open Set Filter Topology
namespace BiLipschitzExtension

theorem surj_of_ballImage {n : ℕ} (hI : BallImage n) {L : ℝ} (hL : 1 ≤ L)
    {f : E n → E n} (hf : BL L univ f) : Function.Surjective f := by
  intro y
  let r := L*dist y (f 0)+1
  have hr : 0 < r := by dsimp [r]; positivity
  have h := hI univ f L isOpen_univ hL hf 0 r hr (subset_univ _)
  have hy : y ∈ Metric.ball (f 0) (r/L) := by
    rw [Metric.mem_ball,lt_div_iff₀ (by linarith)]
    dsimp [r]
    linarith [mul_comm (dist y (f 0)) L]
  obtain ⟨x,_,hx⟩ := h hy
  exact ⟨x,hx⟩

/-- Local compactness produces models on all of Euclidean space. The
ball image estimate is the only topological input to their surjectivity. -/
theorem models_of_ballImage (n : ℕ) (hI : BallImage n) : Models n := by
  classical
  intro H A e hH hA he
  by_contra! h
  have ht : ∀ i : ℕ, ∃ (d : ℝ) (θ : E n → E n), 0 ≤ d ∧ d ≤ 1/(i+1) ∧
      Coarse H d θ ∧ ∃ x : E n, ∀ G : E n ≃ₜ E n,
        BL H univ G → ¬ Close e (Metric.closedBall x A) G θ := by
    intro i
    have hp : 0 < 1/((i:ℝ)+1) := by positivity
    obtain ⟨d,θ,hd,hd',hθ,x,hx⟩ := h _ hp
    exact ⟨d,θ,hd,hd',hθ,x,hx⟩
  choose d θ hd hd' hθ x hx using ht
  let f := fun i (y : E n) => θ i (y+x i) - θ i (x i)
  have hf : ∀ i, Coarse H (d i) (f i) := by
    intro i a b
    have h := hθ i (a+x i) (b+x i)
    unfold Coarse at *
    simp only [dist_eq_norm,add_sub_add_right_eq_sub] at h
    simpa only [f,dist_sub_right,dist_eq_norm,sub_sub_sub_cancel_right] using h
  have hd0 : Tendsto d atTop (𝓝 0) := by
    have hi : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hj : Tendsto (fun i : ℕ => 1/((i:ℝ)+1)) atTop (𝓝 0) := by
      simp only [one_div]
      exact (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hi
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hj hd hd'
  obtain ⟨φ,g,hφ,hg,hlim⟩ := localLimit H hH f d hd0 (fun i => by simp [f])
    (fun _ _ => Eventually.of_forall fun i a _ b _ => hf i a b)
  let G := homeomorphOfBL (by linarith) hg (surj_of_ballImage hI hH hg)
  obtain ⟨i,hi⟩ := (Metric.tendstoUniformlyOn_iff.mp (hlim A hA) e he).exists
  let i₀ := φ i
  let F := fun y => g (y-x i₀) + θ i₀ (x i₀)
  have hF : BL H univ F := by
    intro y _ z _
    simpa only [Pair,F,dist_sub_right,dist_eq_norm,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right] using
      hg (y-x i₀) (mem_univ _) (z-x i₀) (mem_univ _)
  have hsur : Function.Surjective F := by
    intro y
    obtain ⟨z,hz⟩ := G.surjective (y-θ i₀ (x i₀))
    refine ⟨z+x i₀,?_⟩
    change g (z+x i₀-x i₀) + θ i₀ (x i₀) = y
    change g z = _ at hz
    rw [add_sub_cancel_right,hz,sub_add_cancel]
  apply hx i₀ (homeomorphOfBL (by linarith) hF hsur) hF
  intro y hy
  have hy' : y-x i₀ ∈ Metric.closedBall (0 : E n) A := by
    simpa [Metric.mem_closedBall,dist_eq_norm] using hy
  have h := (hi _ hy').le
  change dist (g (y-x i₀)) (θ i₀ (y-x i₀+x i₀) - θ i₀ (x i₀)) ≤ e at h
  rw [sub_add_cancel] at h
  change dist (g (y-x i₀)+θ i₀ (x i₀)) (θ i₀ y) ≤ e
  rw [← dist_sub_right _ _ (θ i₀ (x i₀)), add_sub_cancel_right]
  exact h

end BiLipschitzExtension
end
