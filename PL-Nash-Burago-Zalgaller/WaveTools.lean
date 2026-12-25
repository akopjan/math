module

public import WaveNoCollision
public import WaveAlgebra

@[expose] public section

/-! General tools for one wave step: gluing short maps, perturbation of a
metric, the compact convex set of averaged wave derivatives. -/

noncomputable section
open Set Filter Topology Metric Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

section General
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Replacing a contraction inside a convex set, without changing the values
near its boundary, keeps the Lipschitz constant. -/
theorem short_glue (D K : Set E) (hK : IsClosed K) (f g : E → F) (c : ℝ)
    (hf : ∀ x ∈ D, ∀ y ∈ D, dist (f x) (f y) ≤ c*dist x y)
    (hg : ∀ x ∈ K, ∀ y ∈ K, dist (g x) (g y) ≤ c*dist x y) (hKD : K ⊆ D)
    (hfg : ∀ x, x ∉ interior K → g x = f x) :
    ∀ x ∈ D, ∀ y ∈ D, dist (g x) (g y) ≤ c*dist x y := by
  have key (x) (hx : x ∈ K) (y) (hyD : y ∈ D) (hy : y ∉ K) : dist (g x) (g y) ≤ c*dist x y := by
    obtain ⟨z,hz,hzK,hzi⟩ : ∃ z ∈ segment ℝ x y, z ∈ K ∧ z ∉ interior K := by
      by_contra hno
      push_neg at hno
      by_cases hxi : x ∈ interior K
      · obtain ⟨z,_,hz1,hz2⟩ := (convex_segment x y).isPreconnected (interior K) Kᶜ isOpen_interior
          hK.isOpen_compl (fun z hz => by
            by_cases h : z ∈ K
            · exact Or.inl (hno z hz h)
            · exact Or.inr h)
          ⟨x,left_mem_segment ℝ x y,hxi⟩ ⟨y,right_mem_segment ℝ x y,hy⟩
        exact hz2 (interior_subset hz1)
      · exact hxi (hno x (left_mem_segment ℝ x y) hx)
    have h1 := hg x hx z hzK
    have h2 := hf z (hKD hzK) y hyD
    rw [← hfg z hzi,← hfg y fun h => hy (interior_subset h)] at h2
    have h3 := dist_add_dist_of_mem_segment hz
    have h4 := dist_triangle (g x) (g z) (g y)
    rw [← h3,mul_add]
    linarith
  intro x hx y hy
  by_cases h1 : x ∈ K <;> by_cases h2 : y ∈ K
  · exact hg x h1 y h2
  · exact key x h1 y hy h2
  · rw [dist_comm,dist_comm x y]; exact key y h2 x hx h1
  · rw [hfg x fun h => h1 (interior_subset h),hfg y fun h => h2 (interior_subset h)]
    exact hf x hx y hy

theorem continuous_cutoff (b : E → ℝ) (hb : Continuous b) (f : E → F) (K : Set E)
    (hf : ContinuousOn f K) (hs : tsupport b ⊆ interior K) : Continuous fun y => b y • f y := by
  apply continuous_of_tsupport
  intro x hx
  have h := hs (tsupport_smul_subset_left b f hx)
  exact hb.continuousAt.smul (hf.continuousAt (mem_interior_iff_mem_nhds.mp h))

theorem norm_sq_perturb (B M : E →L[ℝ] F) (v : E) (ε : ℝ) (hε1 : ε ≤ 1)
    (hB : ‖B v‖ ≤ ‖v‖) (hR : ‖M-B‖ ≤ ε) :
    ‖B v‖^2-3*ε*‖v‖^2 ≤ ‖M v‖^2 ∧ ‖M v‖^2 ≤ ‖B v‖^2+3*ε*‖v‖^2 := by
  have h1 : ‖M v-B v‖ ≤ ε*‖v‖ := ((M-B).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
  have hε0 := (norm_nonneg _).trans hR
  have h2 : ‖M v‖ ≤ ‖B v‖+ε*‖v‖ := by
    have := norm_add_le (B v) (M v-B v)
    rw [add_sub_cancel] at this; linarith
  have h3 : ‖B v‖ ≤ ‖M v‖+ε*‖v‖ := by
    have := norm_sub_le (M v) (M v-B v)
    rw [sub_sub_cancel] at this; linarith
  have h4 := norm_nonneg v
  have h5 := norm_nonneg (B v)
  have h6 := norm_nonneg (M v)
  have h7 : ε*‖v‖*‖B v‖ ≤ ε*‖v‖^2 := by
    rw [pow_two,← mul_assoc]; exact mul_le_mul_of_nonneg_left hB (by positivity)
  have h8 : (ε*‖v‖)^2 ≤ ε*‖v‖^2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  constructor
  · have h12 : 0 ≤ ε*‖v‖^2 := by positivity
    have h11 : (‖B v‖-ε*‖v‖)^2 = ‖B v‖^2-2*(ε*‖v‖*‖B v‖)+(ε*‖v‖)^2 := by ring
    by_cases h : ‖B v‖ ≤ ε*‖v‖
    · have h10 := pow_le_pow_left₀ h5 h 2
      linarith [sq_nonneg ‖M v‖]
    · push_neg at h
      have h10 := pow_le_pow_left₀ (by linarith) (by linarith : ‖B v‖-ε*‖v‖ ≤ ‖M v‖) 2
      linarith [sq_nonneg (ε*‖v‖)]
  · have h9 := pow_le_pow_left₀ h6 h2 2
    have h10 : (‖B v‖+ε*‖v‖)^2 = ‖B v‖^2+2*(ε*‖v‖*‖B v‖)+(ε*‖v‖)^2 := by ring
    linarith

theorem DerivCluster.refl (A : E →L[ℝ] F) (T : Submodule ℝ E) (κ : ℝ) (hκ : 1 ≤ κ) :
    DerivCluster A T κ A :=
  ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ => le_mul_of_one_le_left (norm_nonneg _) hκ⟩

theorem tendsto_waveDeriv {A : ℕ → E →L[ℝ] F} {α : ℕ → E →L[ℝ] ℝ} {P Q : ℕ → F} {c d : ℕ → ℝ}
    {A₀ : E →L[ℝ] F} {α₀ : E →L[ℝ] ℝ} {P₀ Q₀ : F} {c₀ d₀ : ℝ}
    (hA : Tendsto A atTop (𝓝 A₀)) (hα : Tendsto α atTop (𝓝 α₀)) (hP : Tendsto P atTop (𝓝 P₀))
    (hQ : Tendsto Q atTop (𝓝 Q₀)) (hc : Tendsto c atTop (𝓝 c₀)) (hd : Tendsto d atTop (𝓝 d₀)) :
    Tendsto (fun j => waveDeriv (A j) (α j) (P j) (Q j) (c j) (d j)) atTop
      (𝓝 (waveDeriv A₀ α₀ P₀ Q₀ c₀ d₀)) := by
  have h1 := (hc.smul hP).add (hd.smul hQ)
  have h2 := ((isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := E) (F := F)).continuous.tendsto
    (α₀,c₀ • P₀+d₀ • Q₀)).comp (hα.prodMk_nhds h1)
  exact hA.add h2

/-- All averages of wave derivatives at one point. -/
def waveSet (A : E →L[ℝ] F) (α : E →L[ℝ] ℝ) (P Q : F) : Set (E →L[ℝ] F) :=
  (fun q : ℝ × ℝ => waveDeriv A α P Q q.1 q.2) '' (Icc (-1) 1 ×ˢ Icc (-1) 1)

theorem waveSet_compact (A : E →L[ℝ] F) (α : E →L[ℝ] ℝ) (P Q : F) : IsCompact (waveSet A α P Q) := by
  apply (isCompact_Icc.prod isCompact_Icc).image
  have h1 : Continuous fun q : ℝ × ℝ => q.1 • P+q.2 • Q :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have h2 := (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := E) (F := F)).continuous.comp
    ((continuous_const (y := α)).prodMk h1)
  exact (continuous_const (y := A)).add h2

theorem waveSet_convex (A : E →L[ℝ] F) (α : E →L[ℝ] ℝ) (P Q : F) : Convex ℝ (waveSet A α P Q) := by
  rintro _ ⟨q,hq,rfl⟩ _ ⟨q',hq',rfl⟩ s t hs ht hst
  refine ⟨s • q+t • q',(convex_Icc (-1:ℝ) 1).prod (convex_Icc (-1:ℝ) 1) hq hq' hs ht hst,?_⟩
  have ht' : t = 1-s := by linarith
  subst ht'
  ext1 v
  change A v+α v • ((s*q.1+(1-s)*q'.1) • P+(s*q.2+(1-s)*q'.2) • Q) =
    s • (A v+α v • (q.1 • P+q.2 • Q))+(1-s) • (A v+α v • (q'.1 • P+q'.2 • Q))
  module

theorem waveDeriv_zero (A : E →L[ℝ] F) (α : E →L[ℝ] ℝ) (c d : ℝ) : waveDeriv A α 0 0 c d = A := by
  ext1 v
  rw [waveDeriv_apply,smul_zero,smul_zero,add_zero,smul_zero,add_zero]

end General
end PL
