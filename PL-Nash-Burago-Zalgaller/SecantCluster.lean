module

public import MathlibImports

@[expose] public section

/-! Limiting secants of a sequence of maps lie in every compact convex set
containing the cluster values of their derivatives. -/

noncomputable section
open Set Filter Topology Metric
namespace PL

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem secant_cluster (g : ℕ → E → F) (S : Set (E →L[ℝ] F)) (hSc : Convex ℝ S)
    (hSk : IsCompact S) (O : Set E) (hO : IsOpen O) (hd : ∀ j, DifferentiableOn ℝ (g j) O)
    (y₀ : E) (hy₀ : y₀ ∈ O)
    (hcl : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ x : ℕ → E, Tendsto x atTop (𝓝 y₀) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ B ∈ S,
        Tendsto (fun j => fderiv ℝ (g (φ (ψ j))) (x (ψ j))) atTop (𝓝 B))
    (y y' : ℕ → E) (hy : Tendsto y atTop (𝓝 y₀)) (hy' : Tendsto y' atTop (𝓝 y₀))
    (h : E) (u : F)
    (hh : Tendsto (fun j => ‖y j-y' j‖⁻¹ • (y j-y' j)) atTop (𝓝 h))
    (hu : Tendsto (fun j => ‖y j-y' j‖⁻¹ • (g j (y j)-g j (y' j))) atTop (𝓝 u)) :
    ∃ B ∈ S, u = B h := by
  by_contra hn
  push_neg at hn
  let ev : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F h
  have hSh : IsClosed (ev '' S) := (hSk.image ev.continuous).isClosed
  have huS : u ∉ ev '' S := by
    rintro ⟨B,hB,he⟩
    exact hn B hB he.symm
  obtain ⟨f,c,hfu,hfS⟩ := geometric_hahn_banach_point_closed
    (hSc.linear_image ev.toLinearMap) hSh huS
  obtain ⟨r,hr,hrO⟩ := Metric.isOpen_iff.mp hO y₀ hy₀
  obtain ⟨J,hJ⟩ := eventually_atTop.mp
    ((hy.eventually (ball_mem_nhds y₀ hr)).and (hy'.eventually (ball_mem_nhds y₀ hr)))
  have hz (j : ℕ) : ∃ z ∈ segment ℝ (y' (j+J)) (y (j+J)),
      f (g (j+J) (y (j+J)))-f (g (j+J) (y' (j+J))) =
        f (fderiv ℝ (g (j+J)) z (y (j+J)-y' (j+J))) := by
    have hj := hJ (j+J) (Nat.le_add_left _ _)
    obtain ⟨z,hz,he⟩ := domain_mvt (f := fun x => f (g (j+J) x)) (s := ball y₀ r)
      (f' := fun x => f.comp (fderiv ℝ (g (j+J)) x))
      (fun x hx => ((f.hasFDerivAt.comp x
        ((hd (j+J)).differentiableAt (hO.mem_nhds (hrO hx))).hasFDerivAt)).hasFDerivWithinAt)
      (convex_ball y₀ r) hj.2 hj.1
    exact ⟨z,hz,he⟩
  choose z hzs hzv using hz
  have hzl : Tendsto z atTop (𝓝 y₀) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := (hy.comp (tendsto_add_atTop_nat J)).eventually (ball_mem_nhds y₀ hε)
    have h2 := (hy'.comp (tendsto_add_atTop_nat J)).eventually (ball_mem_nhds y₀ hε)
    filter_upwards [h1,h2] with j h1 h2
    exact (convex_ball y₀ ε).segment_subset h2 h1 (hzs j)
  obtain ⟨ψ,hψ,B,hB,hlim⟩ := hcl (fun j => j+J) (fun a b hab => Nat.add_lt_add_right hab J) z hzl
  have hs : Tendsto (fun j => ψ j+J) atTop atTop := (tendsto_add_atTop_nat J).comp hψ.tendsto_atTop
  have h1 : Tendsto (fun j => f (fderiv ℝ (g (ψ j+J)) (z (ψ j))
      (‖y (ψ j+J)-y' (ψ j+J)‖⁻¹ • (y (ψ j+J)-y' (ψ j+J))))) atTop (𝓝 (f (B h))) :=
    (f.continuous.tendsto _).comp ((isBoundedBilinearMap_apply (𝕜 := ℝ).continuous.tendsto (B,h)).comp
      (hlim.prodMk_nhds (hh.comp hs)))
  have h2 : Tendsto (fun j => f (‖y (ψ j+J)-y' (ψ j+J)‖⁻¹ •
      (g (ψ j+J) (y (ψ j+J))-g (ψ j+J) (y' (ψ j+J))))) atTop (𝓝 (f u)) :=
    (f.continuous.tendsto _).comp (hu.comp hs)
  have he : f (B h) = f u := tendsto_nhds_unique h1 (h2.congr fun j => by
    rw [map_smul,map_smul,map_smul,map_sub,hzv (ψ j)])
  have := hfS _ ⟨B,hB,rfl⟩
  change c < f (B h) at this
  linarith

end PL