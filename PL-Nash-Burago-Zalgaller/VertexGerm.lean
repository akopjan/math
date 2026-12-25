module

public import VertexFan

@[expose] public section

/-! Existence of the deformation at a vertex, for an abstract finite fan.
The constants are chosen first; the two stages are then estimated separately
and glued. -/

noncomputable section
open Set
open scoped RealInnerProductSpace ContDiff
namespace PL

theorem two_le_smooth : (2 : WithTop ℕ∞) ≤ ∞ := by
  exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)

/-- Constants of the deformation. `cA`, `cB` are the lower constants of the two
linear paths, `K` the comparison constant of the fan. -/
structure GermConst (c₀ lam κ K cA cB : ℝ) where
  ε : ℝ
  δ : ℝ
  η : ℝ
  M : ℝ
  c : ℝ
  cw : ℝ
  ε_pos : 0 < ε
  ε_one : ε ≤ 1
  δ_pos : 0 < δ
  η_pos : 0 < η
  η_half : η ≤ 1/2
  M_chart : c₀+ε ≤ M
  M_mid : 3/8 ≤ M
  M_lam : (1+lam)/2 ≤ M
  c_first : M+3*δ ≤ c
  c_second : M+(2+1/κ)*δ ≤ c
  c_lt : c < 1
  low_first : cA/2 ≤ cA-ε*K-3*δ*K
  low_second : cB/2 ≤ cB-(2+1/κ)*δ*K
  η_far : η ≤ cA/(4*K)
  cw_pos : 0 < cw
  cw_first : cw ≤ cA/2
  cw_second : cw ≤ cB/2
  cw_far : cw ≤ cA/(8*K)

theorem germConst_bounds (t K : ℝ) (ht : 0 < t) (hK : 1 ≤ K) :
    3 ≤ (3+t)*K ∧ 3*K ≤ (3+t)*K ∧ 2+t ≤ (3+t)*K ∧ (2+t)*K ≤ (3+t)*K := by
  have h1 : 3+t ≤ (3+t)*K := le_mul_of_one_le_right (by linarith) hK
  have hK0 : 0 ≤ K := by linarith
  exact ⟨by linarith,mul_le_mul_of_nonneg_right (by linarith) hK0,by linarith,
    mul_le_mul_of_nonneg_right (by linarith) hK0⟩

theorem exists_germConst (c₀ lam κ K cA cB : ℝ) (hc₀ : c₀ < 1) (hlam1 : lam < 1) (hκ : 0 < κ)
    (hK : 1 ≤ K) (hcA : 0 < cA) (hcB : 0 < cB) : Nonempty (GermConst c₀ lam κ K cA cB) := by
  have hK0 : 0 < K := by linarith
  obtain ⟨M,hM1,hMc,hM38,hMl⟩ : ∃ M : ℝ, M < 1 ∧ c₀ ≤ M ∧ 3/8 ≤ M ∧ (1+lam)/2 ≤ M :=
    ⟨max c₀ (max (3/8) ((1+lam)/2)),max_lt hc₀ (max_lt (by norm_num) (by linarith)),
      le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨g,hg,hgM⟩ : ∃ g : ℝ, 0 < g ∧ M+g = 1 := ⟨1-M,by linarith,by ring⟩
  obtain ⟨ε,hε,hεg,hεA⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ g/4 ∧ ε ≤ cA/(4*K) :=
    ⟨min (g/4) (cA/(4*K)),lt_min (by positivity) (by positivity),min_le_left _ _,
      min_le_right _ _⟩
  have hεA' : ε*K ≤ cA/4 := by
    have h1 := mul_le_mul_of_nonneg_right hεA hK0.le
    have h2 : cA/(4*K)*K = cA/4 := by field_simp
    linarith
  obtain ⟨q,hq,hqg,hqA,hqB⟩ : ∃ q : ℝ, 0 < q ∧ q ≤ g/4 ∧ q ≤ cA/4 ∧ q ≤ cB/2 :=
    ⟨min (g/4) (min (cA/4) (cB/2)),lt_min (by positivity) (lt_min (by positivity) (by positivity)),
      min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hκi : 0 < 1/κ := by positivity
  obtain ⟨b1,b2,b3,b4⟩ := germConst_bounds (1/κ) K hκi hK
  have hB0 : 0 < (3+1/κ)*K := by positivity
  obtain ⟨δ,hδ,hδB⟩ : ∃ δ : ℝ, 0 < δ ∧ (3+1/κ)*K*δ = q :=
    ⟨q/((3+1/κ)*K),div_pos hq hB0,mul_div_cancel₀ _ hB0.ne'⟩
  have d1 := mul_le_mul_of_nonneg_right b1 hδ.le
  have d2 := mul_le_mul_of_nonneg_right b2 hδ.le
  have d3 := mul_le_mul_of_nonneg_right b3 hδ.le
  have d4 := mul_le_mul_of_nonneg_right b4 hδ.le
  rw [hδB] at d1 d2 d3 d4
  have d2' : 3*δ*K ≤ q := by rw [mul_right_comm]; exact d2
  have d4' : (2+1/κ)*δ*K ≤ q := by rw [mul_right_comm]; exact d4
  have hA4 : 0 < cA/(4*K) := by positivity
  have hA8 : 0 < cA/(8*K) := by positivity
  exact ⟨{
    ε := ε
    δ := δ
    η := min (1/2) (cA/(4*K))
    M := M+g/4
    c := M+g/2
    cw := min (min (cA/2) (cB/2)) (cA/(8*K))
    ε_pos := hε
    ε_one := by linarith
    δ_pos := hδ
    η_pos := lt_min (by norm_num) hA4
    η_half := min_le_left _ _
    M_chart := by linarith
    M_mid := by linarith
    M_lam := by linarith
    c_first := by linarith
    c_second := by linarith
    c_lt := by linarith
    low_first := by linarith
    low_second := by linarith
    η_far := min_le_right _ _
    cw_pos := lt_min (lt_min (by linarith) (by linarith)) hA8
    cw_first := (min_le_left _ _).trans (min_le_left _ _)
    cw_second := (min_le_left _ _).trans (min_le_right _ _)
    cw_far := min_le_right _ _ }⟩

/-- Two Lipschitz estimates, on a ball and on an overlapping annulus, combine. -/
theorem annulus_glue {E' F : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] {g : E' → F} {c R₁ R₂ ρ : ℝ} (h12 : R₁ ≤ R₂) (hRρ : R₂ ≤ ρ)
    (h1 : ∀ z z', ‖z‖ ≤ R₂ → ‖z'‖ ≤ R₂ → ‖g z-g z'‖ ≤ c*‖z-z'‖)
    (h2 : ∀ z z', R₁ ≤ ‖z‖ → R₁ ≤ ‖z'‖ → ‖z‖ ≤ ρ → ‖z'‖ ≤ ρ → ‖g z-g z'‖ ≤ c*‖z-z'‖)
    (z z' : E') (hz : ‖z‖ ≤ ρ) (hz' : ‖z'‖ ≤ ρ) : ‖g z-g z'‖ ≤ c*‖z-z'‖ := by
  have key : ∀ z z' : E', ‖z‖ ≤ ρ → ‖z'‖ ≤ ‖z‖ → ‖g z-g z'‖ ≤ c*‖z-z'‖ := by
    intro z z' hz hle
    rcases le_or_gt ‖z‖ R₂ with a | a
    · exact h1 z z' a (hle.trans a)
    rcases le_or_gt R₁ ‖z'‖ with b | b
    · exact h2 z z' (b.trans hle) b hz (hle.trans hz)
    obtain ⟨y,hy,hyn⟩ : ∃ y ∈ segment ℝ z' z, ‖y‖ = R₂ := by
      have := (convex_segment (𝕜 := ℝ) z' z).isPreconnected.intermediate_value
        (left_mem_segment ℝ z' z) (right_mem_segment ℝ z' z) continuous_norm.continuousOn
      obtain ⟨y,hy,h⟩ := this (show R₂ ∈ Icc ‖z'‖ ‖z‖ from ⟨by linarith,a.le⟩)
      exact ⟨y,hy,h⟩
    have h3 := h1 y z' hyn.le (by linarith)
    have h4 := h2 z y (by linarith) (by linarith) hz (by linarith)
    have h5 := dist_add_dist_of_mem_segment hy
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,norm_sub_rev z' y,norm_sub_rev y z,
      norm_sub_rev z' z] at h5
    have h6 := norm_sub_le_norm_sub_add_norm_sub (g z) (g y) (g z')
    rw [← h5,mul_add]
    linarith
  rcases le_total ‖z'‖ ‖z‖ with h | h
  · exact key z z' hz h
  · rw [norm_sub_rev,norm_sub_rev z z']; exact key z' z hz' h

/-- The two cutoffs of the deformation. -/
structure GermCutoffs (δ η ρ₁ R ρ₂ : ℝ) (χ₁ χ₂ : ℝ → ℝ) : Prop where
  pos : 0 < R
  lt : R < ρ₁
  range₁ : ∀ r, χ₁ r ∈ Icc (0:ℝ) 1
  one₁ : ∀ r, ρ₁ ≤ r → χ₁ r = 1
  zero₁ : ∀ r, r ≤ R → χ₁ r = 0
  slow₁ : ∀ r r', 0 ≤ r' → r' ≤ r → r'*|χ₁ r-χ₁ r'| ≤ δ*(r-r')
  smooth₁ : ContDiffOn ℝ ∞ χ₁ (Ioi 0)
  pos₂ : 0 < ρ₂
  lt₂ : ρ₂ < η*R
  range₂ : ∀ r, χ₂ r ∈ Icc (0:ℝ) 1
  one₂ : ∀ r, η*R ≤ r → χ₂ r = 1
  zero₂ : ∀ r, r ≤ ρ₂ → χ₂ r = 0
  slow₂ : ∀ r r', 0 ≤ r' → r' ≤ r → r'*|χ₂ r-χ₂ r'| ≤ δ*(r-r')
  smooth₂ : ContDiffOn ℝ ∞ χ₂ (Ioi 0)

theorem exists_germCutoffs (δ η ρ₁ : ℝ) (hδ : 0 < δ) (hη : 0 < η) (hρ₁ : 0 < ρ₁) :
    ∃ (R ρ₂ : ℝ) (χ₁ χ₂ : ℝ → ℝ), GermCutoffs δ η ρ₁ R ρ₂ χ₁ χ₂ := by
  obtain ⟨R,χ₁,a1,a2,a3,a4,a5,a6,a7⟩ := exists_log_cutoff δ ρ₁ hδ hρ₁
  obtain ⟨ρ₂,χ₂,b1,b2,b3,b4,b5,b6,b7⟩ := exists_log_cutoff δ (η*R) hδ (mul_pos hη a1)
  exact ⟨R,ρ₂,χ₁,χ₂,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7⟩

variable {ι E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

namespace VertexFan
variable (V : VertexFan ι E E' F)

/-- The outer stage. -/
def stageA (e : F) (ν τ : ℝ) (χ : ℝ → ℝ) (f : ι → E' → F) (i : ι) (z : E') : F :=
  χ ‖z‖ • f i z+(1-χ ‖z‖) • midCone e ν τ (V.h i z)

/-- The inner stage. -/
def stageB (e : F) (ν τ lam : ℝ) (χ : ℝ → ℝ) (i : ι) (z : E') : F :=
  χ ‖z‖ • midCone e ν τ (V.h i z)+(1-χ ‖z‖) • endCone e lam τ ‖z‖ (V.h i z)

/-- The deformed map. -/
def germMap (e : F) (ν τ lam : ℝ) (χ₁ χ₂ : ℝ → ℝ) (f : ι → E' → F) (i : ι) (z : E') : F :=
  χ₁ ‖z‖ • f i z+(1-χ₁ ‖z‖) • V.stageB e ν τ lam χ₂ i z

/-- Parameters for which the estimates of the two stages hold. -/
structure Stages (e : F) (κ lam ν τ cA cB : ℝ) : Prop where
  unit : ‖e‖ = 1
  κ_pos : 0 < κ
  pole : V.Pole e κ
  lam_pos : 0 < lam
  lam_lt : lam < 1
  ν_pos : 0 < ν
  τ_pos : 0 < τ
  τ_le : τ ≤ 1
  mid : ν*(2+τ) ≤ 3/8
  cone_short : ∀ (r r' d : ℝ) (w w' : F), κ*‖w‖ ≤ poleHeight e w → κ*‖w'‖ ≤ poleHeight e w' →
      0 ≤ r → 0 ≤ r' → r ≤ V.K^3*‖w‖ → r' ≤ V.K^3*‖w'‖ → |r-r'| ≤ d → ‖w-w'‖ ≤ d →
      ‖endCone e lam τ r w-endCone e lam τ r' w'‖ ≤ (1+lam)/2*d
  cA_pos : 0 < cA
  first : ∀ (K r r' : ℝ) (w w' R R' : F), ConePair e κ K r r' w w' → 0 ≤ r' →
      ∀ (ε δ s s' : ℝ), 0 ≤ δ → s ∈ Icc (0:ℝ) 1 → ‖R-R'‖ ≤ ε*‖w-w'‖ → ‖R'‖ ≤ r' →
        r'*|s-s'| ≤ δ*(r-r') →
        (cA-ε-3*δ*K)*‖w-w'‖ ≤ ‖(s • (w+R)+(1-s) • midCone e ν τ w)-
          (s' • (w'+R')+(1-s') • midCone e ν τ w')‖
  cB_pos : 0 < cB
  second : ∀ (r r' : ℝ) (w w' : F), ConePair e κ (V.K^3) r r' w w' → 0 ≤ r → 0 ≤ r' →
      ∀ (δ s s' : ℝ), 0 ≤ δ → s ∈ Icc (0:ℝ) 1 → r'*|s-s'| ≤ δ*(r-r') →
        (cB-(2+1/κ)*δ*V.K^3)*‖w-w'‖ ≤ ‖(s • midCone e ν τ w+(1-s) • endCone e lam τ r w)-
          (s' • midCone e ν τ w'+(1-s') • endCone e lam τ r' w')‖

theorem one_le_cube : 1 ≤ V.K^3 := one_le_pow₀ V.one_le

theorem exists_stages {e : F} (he : ‖e‖ = 1) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hP : V.Pole e κ) (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1) (τ₁ : ℝ) (hτ₁ : 0 < τ₁) :
    ∃ ν τ cA cB : ℝ, τ ≤ τ₁ ∧ V.Stages e κ lam ν τ cA cB := by
  have hK₁ : 0 < V.K^3 := zero_lt_one.trans_le V.one_le_cube
  obtain ⟨τ₀,hτ₀,hEs⟩ := endCone_short he lam κ (V.K^3) hlam hlam1 hκ hK₁.le
  obtain ⟨τ,hτ,hτ1,hττ₀,hττ₁⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ ≤ τ₀ ∧ τ ≤ τ₁ :=
    ⟨min 1 (min τ₀ τ₁),lt_min one_pos (lt_min hτ₀ hτ₁),min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩
  have hν38 : (1/8:ℝ)*(2+τ) ≤ 3/8 := by linarith
  have hν3 : (1/8:ℝ)*(2+τ) ≤ 1 := by linarith
  obtain ⟨cA,hcA,hA⟩ := first_stage he (1/8) τ κ (by norm_num) hτ hτ1 hν3 hκ hκ1
  obtain ⟨cB,hcB,hB⟩ := second_stage he (1/8) τ lam κ (V.K^3) (by norm_num) hτ hτ1 hν3 hlam
    hlam1.le hκ hK₁
  exact ⟨1/8,τ,cA,cB,hττ₁,he,hκ,hP,hlam,hlam1,by norm_num,hτ,hτ1,hν38,hEs τ hτ hττ₀,hcA,hA,
    hcB,hB⟩

/-- The maps to be deformed, relative to their common value at the vertex. -/
structure GermInput (ε ρ : ℝ) (f : ι → E' → F) : Prop where
  zero : ∀ i, f i 0 = 0
  lip : ∀ i z z', ‖z‖ ≤ 3*V.K^3*ρ → ‖z'‖ ≤ 3*V.K^3*ρ →
    ‖(f i z-V.h i z)-(f i z'-V.h i z')‖ ≤ ε*‖z-z'‖
  agree : ∀ i j w, w ∈ V.T i → w ∈ V.T j → ‖V.ℓ i w‖ ≤ 3*V.K^3*ρ →
    f i (V.ℓ i w) = f j (V.ℓ j w)

variable {V}

theorem le_three (V : VertexFan ι E E' F) {ρ x : ℝ} (hρ : 0 ≤ ρ) (hx : x ≤ ρ) :
    x ≤ 3*V.K^3*ρ := by
  have h1 : 1 ≤ 3*V.K^3 := by linarith [V.one_le_cube]
  exact hx.trans (le_mul_of_one_le_left hρ h1)

theorem GermInput.remainder_le {ε ρ : ℝ} {f : ι → E' → F} (I : V.GermInput ε ρ f) (hρ : 0 ≤ ρ)
    (i : ι) (z : E') (hz : ‖z‖ ≤ ρ) : ‖f i z-V.h i z‖ ≤ ε*‖z‖ := by
  have := I.lip i z 0 (V.le_three hρ hz) (V.le_three hρ (by rw [norm_zero]; exact hρ))
  simpa [I.zero] using this

theorem GermInput.map_lip {ε ρ M : ℝ} {f : ι → E' → F} (I : V.GermInput ε ρ f) (hρ : 0 ≤ ρ)
    (hM : V.c₀+ε ≤ M) (i : ι) (z z' : E') (hz : ‖z‖ ≤ ρ) (hz' : ‖z'‖ ≤ ρ) :
    ‖f i z-f i z'‖ ≤ M*‖z-z'‖ := by
  have h1 : f i z-f i z' = V.h i (z-z')+((f i z-V.h i z)-(f i z'-V.h i z')) := by
    rw [map_sub]; abel
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  have h2 := V.short i (z-z')
  have h3 := I.lip i z z' (V.le_three hρ hz) (V.le_three hρ hz')
  have h4 := mul_le_mul_of_nonneg_right hM (norm_nonneg (z-z'))
  rw [add_mul] at h4
  linarith

theorem h_dist_le (V : VertexFan ι E E' F) (i : ι) (z z' : E') :
    ‖V.h i z-V.h i z'‖ ≤ ‖z-z'‖ := by rw [← map_sub]; exact V.h_le i _

/-- A symmetric estimate follows from the case of decreasing radii. -/
theorem radius_wlog {g : E' → F} {c ρ : ℝ}
    (h : ∀ z z', ‖z‖ ≤ ρ → ‖z'‖ ≤ ‖z‖ → ‖g z-g z'‖ ≤ c*‖z-z'‖) (z z' : E') (hz : ‖z‖ ≤ ρ)
    (hz' : ‖z'‖ ≤ ρ) : ‖g z-g z'‖ ≤ c*‖z-z'‖ := by
  rcases le_total ‖z'‖ ‖z‖ with h' | h'
  · exact h z z' hz h'
  · rw [norm_sub_rev,norm_sub_rev z z']; exact h z' z hz' h'

section Estimates
variable {e : F} {κ lam ν τ cA cB : ℝ} (S : V.Stages e κ lam ν τ cA cB)
  (C : GermConst V.c₀ lam κ (V.K^3) cA cB) {ρ : ℝ} {f : ι → E' → F}
include S

theorem stageA_short (hρ : 0 ≤ ρ) (I : V.GermInput C.ε ρ f) {χ : ℝ → ℝ}
    (hr : ∀ r, χ r ∈ Icc (0:ℝ) 1)
    (hs : ∀ r r', 0 ≤ r' → r' ≤ r → r'*|χ r-χ r'| ≤ C.δ*(r-r')) (i : ι) (z z' : E')
    (hz : ‖z‖ ≤ ρ) (hz' : ‖z'‖ ≤ ρ) :
    ‖V.stageA e ν τ χ f i z-V.stageA e ν τ χ f i z'‖ ≤ C.c*‖z-z'‖ := by
  refine radius_wlog (g := V.stageA e ν τ χ f i) (ρ := ρ) ?_ z z' hz hz'
  intro z z' hz hle
  have hz' := hle.trans hz
  have h0 : ‖f i z'‖ ≤ 2*‖z'‖ := by
    have e1 : f i z' = V.h i z'+(f i z'-V.h i z') := by abel
    rw [e1]
    have e2 := norm_add_le (V.h i z') (f i z'-V.h i z')
    have e3 := I.remainder_le hρ i z' hz'
    have e4 := mul_le_mul_of_nonneg_right C.ε_one (norm_nonneg z')
    linarith [V.h_le i z']
  have h1 := first_stage_short S.unit ν τ S.ν_pos S.τ_pos (by linarith [S.mid]) C.M ‖z-z'‖ ‖z‖
    ‖z'‖ (S.mid.trans C.M_mid) (f i z) (f i z') (V.h i z) (V.h i z')
    (I.map_lip hρ C.M_chart i z z' hz hz') (V.h_dist_le i z z') (V.h_le i z') h0 C.δ (χ ‖z‖)
    (χ ‖z'‖) C.δ_pos.le (hr _) (hs _ _ (norm_nonneg _) hle) (norm_sub_norm_le z z')
  exact h1.trans (mul_le_mul_of_nonneg_right C.c_first (norm_nonneg _))

theorem stageB_short {χ : ℝ → ℝ} (hr : ∀ r, χ r ∈ Icc (0:ℝ) 1)
    (hs : ∀ r r', 0 ≤ r' → r' ≤ r → r'*|χ r-χ r'| ≤ C.δ*(r-r')) (i : ι) (z z' : E')
    (hz : ‖z‖ ≤ ρ) (hz' : ‖z'‖ ≤ ρ) :
    ‖V.stageB e ν τ lam χ i z-V.stageB e ν τ lam χ i z'‖ ≤ C.c*‖z-z'‖ := by
  refine radius_wlog (g := V.stageB e ν τ lam χ i) (ρ := ρ) ?_ z z' hz hz'
  intro z z' _ hle
  have P := S.pole.pair_single i z z'
  have hE := (S.cone_short ‖z‖ ‖z'‖ ‖z-z'‖ (V.h i z) (V.h i z') P.pole P.pole' (norm_nonneg _)
    (norm_nonneg _) P.ge P.ge' (abs_norm_sub_norm_le _ _) (V.h_dist_le i z z')).trans
    (mul_le_mul_of_nonneg_right C.M_lam (norm_nonneg _))
  have h1 := second_stage_short S.unit ν τ lam κ S.ν_pos S.τ_pos S.τ_le (by linarith [S.mid])
    S.lam_pos S.lam_lt.le S.κ_pos C.M ‖z-z'‖ ‖z‖ ‖z'‖ (S.mid.trans C.M_mid) (V.h i z) (V.h i z')
    (V.h_dist_le i z z') P.le' P.pole' hE C.δ (χ ‖z‖) (χ ‖z'‖) C.δ_pos.le (hr _)
    (hs _ _ (norm_nonneg _) hle) (norm_sub_norm_le z z')
  exact h1.trans (mul_le_mul_of_nonneg_right C.c_second (norm_nonneg _))

theorem stageB_lower {χ : ℝ → ℝ} (hr : ∀ r, χ r ∈ Icc (0:ℝ) 1)
    (hs : ∀ r r', 0 ≤ r' → r' ≤ r → r'*|χ r-χ r'| ≤ C.δ*(r-r')) (i j : ι) (z z' : E')
    (hle : ‖z'‖ ≤ ‖z‖) (P : ConePair e κ (V.K^3) ‖z‖ ‖z'‖ (V.h i z) (V.h j z')) :
    cB/2*‖V.h i z-V.h j z'‖ ≤ ‖V.stageB e ν τ lam χ i z-V.stageB e ν τ lam χ j z'‖ :=
  (mul_le_mul_of_nonneg_right C.low_second (norm_nonneg _)).trans
    (S.second ‖z‖ ‖z'‖ _ _ P (norm_nonneg _) (norm_nonneg _) C.δ (χ ‖z‖) (χ ‖z'‖) C.δ_pos.le
      (hr _) (hs _ _ (norm_nonneg _) hle))

theorem stageA_lower (hρ : 0 ≤ ρ) (I : V.GermInput C.ε ρ f) {χ : ℝ → ℝ}
    (hr : ∀ r, χ r ∈ Icc (0:ℝ) 1)
    (hs : ∀ r r', 0 ≤ r' → r' ≤ r → r'*|χ r-χ r'| ≤ C.δ*(r-r')) (i j : ι) (z z' : E')
    (hz' : ‖z'‖ ≤ ρ) (hle : ‖z'‖ ≤ ‖z‖)
    (P : ConePair e κ (V.K^3) ‖z‖ ‖z'‖ (V.h i z) (V.h j z'))
    (hRR : ‖(f i z-V.h i z)-(f j z'-V.h j z')‖ ≤ C.ε*V.K^3*‖V.h i z-V.h j z'‖) :
    cA/2*‖V.h i z-V.h j z'‖ ≤ ‖V.stageA e ν τ χ f i z-V.stageA e ν τ χ f j z'‖ := by
  have hR' : ‖f j z'-V.h j z'‖ ≤ ‖z'‖ := (I.remainder_le hρ j z' hz').trans
    (mul_le_of_le_one_left (norm_nonneg _) C.ε_one)
  have h := S.first (V.K^3) ‖z‖ ‖z'‖ _ _ _ _ P (norm_nonneg _) (C.ε*V.K^3) C.δ (χ ‖z‖) (χ ‖z'‖)
    C.δ_pos.le (hr _) hRR hR' (hs _ _ (norm_nonneg _) hle)
  rw [add_sub_cancel,add_sub_cancel] at h
  exact (mul_le_mul_of_nonneg_right C.low_first (norm_nonneg _)).trans h

/-- Lower bound for the outer stage from the vertex. -/
theorem stageA_lower_zero (hρ : 0 ≤ ρ) (I : V.GermInput C.ε ρ f) {χ : ℝ → ℝ}
    (hr : ∀ r, χ r ∈ Icc (0:ℝ) 1)
    (hs : ∀ r r', 0 ≤ r' → r' ≤ r → r'*|χ r-χ r'| ≤ C.δ*(r-r')) (i : ι) (z : E')
    (hz : ‖z‖ ≤ ρ) : cA/2*‖V.h i z‖ ≤ ‖V.stageA e ν τ χ f i z‖ := by
  have h0 : ‖(0:E')‖ ≤ ρ := by rw [norm_zero]; exact hρ
  have hle : ‖(0:E')‖ ≤ ‖z‖ := by rw [norm_zero]; exact norm_nonneg _
  have P := S.pole.pair_single i z 0
  have h := stageA_lower S C hρ I hr hs i i z 0 h0 hle P (by
    refine (I.lip i z 0 (V.le_three hρ hz) (V.le_three hρ h0)).trans ?_
    rw [map_zero,sub_zero,sub_zero,mul_assoc]
    exact mul_le_mul_of_nonneg_left P.ge C.ε_pos.le)
  have h1 : V.stageA e ν τ χ f i 0 = 0 := by
    unfold stageA; rw [I.zero,map_zero,midCone_zero,smul_zero,smul_zero,add_zero]
  rwa [h1,map_zero,sub_zero,sub_zero] at h

end Estimates

theorem germMap_eq_stageA {e : F} {ν τ lam δ η ρ₁ R ρ₂ : ℝ} {χ₁ χ₂ : ℝ → ℝ} {f : ι → E' → F}
    (H : GermCutoffs δ η ρ₁ R ρ₂ χ₁ χ₂) (i : ι) (z : E') (hz : η*R ≤ ‖z‖) :
    V.germMap e ν τ lam χ₁ χ₂ f i z = V.stageA e ν τ χ₁ f i z := by
  unfold germMap stageA stageB
  rw [H.one₂ _ hz,one_smul,sub_self,zero_smul,add_zero]

theorem germMap_eq_stageB {e : F} {ν τ lam δ η ρ₁ R ρ₂ : ℝ} {χ₁ χ₂ : ℝ → ℝ} {f : ι → E' → F}
    (H : GermCutoffs δ η ρ₁ R ρ₂ χ₁ χ₂) (i : ι) (z : E') (hz : ‖z‖ ≤ R) :
    V.germMap e ν τ lam χ₁ χ₂ f i z = V.stageB e ν τ lam χ₂ i z := by
  unfold germMap
  rw [H.zero₁ _ hz,zero_smul,sub_zero,one_smul,zero_add]

section Glued
variable {e : F} {κ lam ν τ cA cB : ℝ} (S : V.Stages e κ lam ν τ cA cB)
  (C : GermConst V.c₀ lam κ (V.K^3) cA cB) {ρ ρ₁ R ρ₂ : ℝ} {χ₁ χ₂ : ℝ → ℝ} {f : ι → E' → F}
  (H : GermCutoffs C.δ C.η ρ₁ R ρ₂ χ₁ χ₂)
include S H

omit S in
theorem η_mul_le : C.η*R ≤ R := by
  have := mul_le_mul_of_nonneg_right C.η_half H.pos.le
  linarith [H.pos]

theorem germMap_short (hρ : ρ₁ < ρ) (I : V.GermInput C.ε ρ f) (i : ι) (z z' : E')
    (hz : ‖z‖ ≤ ρ) (hz' : ‖z'‖ ≤ ρ) :
    ‖V.germMap e ν τ lam χ₁ χ₂ f i z-V.germMap e ν τ lam χ₁ χ₂ f i z'‖ ≤ C.c*‖z-z'‖ := by
  have hρ0 : 0 ≤ ρ := by linarith [H.pos,H.lt]
  refine annulus_glue (g := V.germMap e ν τ lam χ₁ χ₂ f i) (η_mul_le C H)
    (by linarith [H.lt]) ?_ ?_ z z' hz hz'
  · intro z z' h h'
    rw [germMap_eq_stageB H i z h,germMap_eq_stageB H i z' h']
    exact stageB_short S C H.range₂ H.slow₂ i z z' h h'
  · intro z z' h h' a a'
    rw [germMap_eq_stageA H i z h,germMap_eq_stageA H i z' h']
    exact stageA_short S C hρ0 I H.range₁ H.slow₁ i z z' a a'

theorem germMap_zero (i : ι) : V.germMap e ν τ lam χ₁ χ₂ f i 0 = 0 := by
  rw [germMap_eq_stageB H i 0 (by rw [norm_zero]; exact H.pos.le)]
  unfold stageB
  rw [map_zero,midCone_zero,norm_zero]
  simp [endCone]

theorem germMap_norm_le (hρ : ρ₁ < ρ) (I : V.GermInput C.ε ρ f) (i : ι) (z : E')
    (hz : ‖z‖ ≤ ρ) : ‖V.germMap e ν τ lam χ₁ χ₂ f i z‖ ≤ ‖z‖ := by
  have := germMap_short S C H hρ I i z 0 hz (by rw [norm_zero]; linarith [H.pos,H.lt])
  rw [germMap_zero S C H,sub_zero,sub_zero] at this
  exact this.trans (mul_le_of_le_one_left (norm_nonneg _) C.c_lt.le)

/-- Points of very different radii are separated. -/
theorem germMap_far (hρ : ρ₁ < ρ) (I : V.GermInput C.ε ρ f) (i j : ι) (z z' : E')
    (hz : ‖z‖ ≤ ρ) (h1 : R ≤ ‖z‖) (h2 : ‖z'‖ ≤ C.η*R)
    (hge : ‖z‖ ≤ V.K^3*‖V.h i z‖) : C.cw*‖V.h i z-V.h j z'‖ ≤
      ‖V.germMap e ν τ lam χ₁ χ₂ f i z-V.germMap e ν τ lam χ₁ χ₂ f j z'‖ := by
  have hρ0 : 0 ≤ ρ := by linarith [H.pos,H.lt]
  have hK : 0 < V.K^3 := zero_lt_one.trans_le V.one_le_cube
  have hR := η_mul_le C H
  have hcA := S.cA_pos
  have h3 := stageA_lower_zero S C hρ0 I H.range₁ H.slow₁ i z hz
  rw [← germMap_eq_stageA (lam := lam) (χ₂ := χ₂) H i z (hR.trans h1)] at h3
  have h4 : ‖z‖/V.K^3 ≤ ‖V.h i z‖ := by rw [div_le_iff₀ hK,mul_comm]; exact hge
  have h5 : ‖z'‖ ≤ cA/(4*V.K^3)*‖z‖ :=
    (h2.trans (mul_le_mul_of_nonneg_left h1 C.η_pos.le)).trans
      (mul_le_mul_of_nonneg_right C.η_far (norm_nonneg _))
  have hz' : ‖z'‖ ≤ ‖z‖ := h2.trans (hR.trans h1)
  have h6 := germMap_norm_le S C H hρ I j z' (hz'.trans hz)
  have h7 := norm_sub_norm_le (V.germMap e ν τ lam χ₁ χ₂ f i z)
    (V.germMap e ν τ lam χ₁ χ₂ f j z')
  have h8 : C.cw*‖V.h i z-V.h j z'‖ ≤ cA/(8*V.K^3)*(2*‖z‖) := by
    refine mul_le_mul C.cw_far ?_ (norm_nonneg _) (by positivity)
    linarith [norm_sub_le (V.h i z) (V.h j z'),V.h_le i z,V.h_le j z']
  have h9 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ cA/2)
  have e2 : cA/2*(‖z‖/V.K^3) = cA/(4*V.K^3)*‖z‖+cA/(8*V.K^3)*(2*‖z‖) := by field_simp; ring
  linarith

/-- The lower bound for a pair of points of the fan. -/
theorem germMap_lower (hρ : ρ₁ < ρ) (I : V.GermInput C.ε ρ f) (i j : ι) (z z' : E')
    (hz : ‖z‖ ≤ ρ) (hz' : ‖z'‖ ≤ ρ)
    (P : ConePair e κ (V.K^3) ‖z‖ ‖z'‖ (V.h i z) (V.h j z'))
    (hRR : ‖(f i z-V.h i z)-(f j z'-V.h j z')‖ ≤ C.ε*V.K^3*‖V.h i z-V.h j z'‖) :
    C.cw*‖V.h i z-V.h j z'‖ ≤
      ‖V.germMap e ν τ lam χ₁ χ₂ f i z-V.germMap e ν τ lam χ₁ χ₂ f j z'‖ := by
  have hρ0 : 0 ≤ ρ := by linarith [H.pos,H.lt]
  have key : ∀ i j z z', ‖z‖ ≤ ρ → ‖z'‖ ≤ ‖z‖ →
      ConePair e κ (V.K^3) ‖z‖ ‖z'‖ (V.h i z) (V.h j z') →
      ‖(f i z-V.h i z)-(f j z'-V.h j z')‖ ≤ C.ε*V.K^3*‖V.h i z-V.h j z'‖ →
      C.cw*‖V.h i z-V.h j z'‖ ≤
        ‖V.germMap e ν τ lam χ₁ χ₂ f i z-V.germMap e ν τ lam χ₁ χ₂ f j z'‖ := by
    intro i j z z' hz hle P hRR
    rcases le_or_gt ‖z‖ R with h1 | h1
    · rw [germMap_eq_stageB H i z h1,germMap_eq_stageB H j z' (hle.trans h1)]
      exact (mul_le_mul_of_nonneg_right C.cw_second (norm_nonneg _)).trans
        (stageB_lower S C H.range₂ H.slow₂ i j z z' hle P)
    rcases le_or_gt (C.η*R) ‖z'‖ with h2 | h2
    · rw [germMap_eq_stageA H i z (h2.trans hle),germMap_eq_stageA H j z' h2]
      exact (mul_le_mul_of_nonneg_right C.cw_first (norm_nonneg _)).trans
        (stageA_lower S C hρ0 I H.range₁ H.slow₁ i j z z' (hle.trans hz) hle P hRR)
    exact germMap_far S C H hρ I i j z z' hz h1.le h2.le P.ge
  rcases le_total ‖z'‖ ‖z‖ with h | h
  · exact key i j z z' hz h P hRR
  · rw [norm_sub_rev (V.h i z),norm_sub_rev (V.germMap e ν τ lam χ₁ χ₂ f i z)]
    refine key j i z' z hz' h P.symm ?_
    rw [norm_sub_rev,norm_sub_rev (V.h j z')]; exact hRR

theorem germMap_single (hρ : ρ₁ < ρ) (I : V.GermInput C.ε ρ f) (i : ι) (z z' : E')
    (hz : ‖z‖ ≤ ρ) (hz' : ‖z'‖ ≤ ρ) : C.cw/V.K*‖z-z'‖ ≤
      ‖V.germMap e ν τ lam χ₁ χ₂ f i z-V.germMap e ν τ lam χ₁ χ₂ f i z'‖ := by
  have hρ0 : 0 ≤ ρ := by linarith [H.pos,H.lt]
  have h1 := V.single i (z-z')
  rw [map_sub] at h1
  have h2 := germMap_lower S C H hρ I i i z z' hz hz' (S.pole.pair_single i z z') (by
    refine (I.lip i z z' (V.le_three hρ0 hz) (V.le_three hρ0 hz')).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1.trans
      (mul_le_mul_of_nonneg_right V.K_le_cube (norm_nonneg _))) C.ε_pos.le)
  refine le_trans ?_ h2
  rw [div_mul_eq_mul_div,div_le_iff₀ V.K_pos,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ C.cw_pos.le
  rw [mul_comm]; exact h1

theorem germMap_cross (hρ : ρ₁ < ρ) (I : V.GermInput C.ε ρ f) (i j : ι) (u v : E)
    (hu : u ∈ V.T i) (hv : v ∈ V.T j) (hz : ‖V.ℓ i u‖ ≤ ρ) (hz' : ‖V.ℓ j v‖ ≤ ρ) :
    C.cw/V.K*‖u-v‖ ≤ ‖V.germMap e ν τ lam χ₁ χ₂ f i (V.ℓ i u)-
      V.germMap e ν τ lam χ₁ χ₂ f j (V.ℓ j v)‖ := by
  have hρ0 : 0 ≤ ρ := by linarith [H.pos,H.lt]
  obtain ⟨w,hw,hw',hd⟩ := V.radius_cross i j u v hu hv
  have hwρ : ‖V.ℓ i w‖ ≤ 3*V.K^3*ρ := by
    have hW : ‖V.h i (V.ℓ i u)-V.h j (V.ℓ j v)‖ ≤ 2*ρ := by
      linarith [norm_sub_le (V.h i (V.ℓ i u)) (V.h j (V.ℓ j v)),V.h_le i (V.ℓ i u),
        V.h_le j (V.ℓ j v)]
    have e1 := norm_sub_norm_le (V.ℓ i w) (V.ℓ i u)
    rw [norm_sub_rev] at e1
    have e2 := mul_le_mul_of_nonneg_left hW (zero_le_one.trans V.one_le_cube)
    have e3 : ρ ≤ V.K^3*ρ := le_mul_of_one_le_left hρ0 V.one_le_cube
    linarith [norm_nonneg (V.ℓ j v-V.ℓ j w)]
  have hwρ' : ‖V.ℓ j w‖ ≤ 3*V.K^3*ρ := by rwa [← V.norm_agree i j w hw hw']
  have h2 := germMap_lower S C H hρ I i j (V.ℓ i u) (V.ℓ j v) hz hz'
    (S.pole.pair_cross i j u v hu hv) (by
      have e1 := I.lip i (V.ℓ i u) (V.ℓ i w) (V.le_three hρ0 hz) hwρ
      have e2 := I.lip j (V.ℓ j v) (V.ℓ j w) (V.le_three hρ0 hz') hwρ'
      have e3 : (f i (V.ℓ i u)-V.h i (V.ℓ i u))-(f j (V.ℓ j v)-V.h j (V.ℓ j v)) =
          ((f i (V.ℓ i u)-V.h i (V.ℓ i u))-(f i (V.ℓ i w)-V.h i (V.ℓ i w)))-
          ((f j (V.ℓ j v)-V.h j (V.ℓ j v))-(f j (V.ℓ j w)-V.h j (V.ℓ j w))) := by
        rw [I.agree i j w hw hw' hwρ,V.map_agree i j w hw hw']; abel
      rw [e3]
      refine (norm_sub_le _ _).trans ((add_le_add e1 e2).trans ?_)
      rw [← mul_add,mul_assoc]
      exact mul_le_mul_of_nonneg_left hd C.ε_pos.le)
  refine le_trans ?_ h2
  rw [div_mul_eq_mul_div,div_le_iff₀ V.K_pos,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ C.cw_pos.le
  rw [mul_comm]; exact V.cross i j u hu v hv

theorem germMap_smooth (i : ι) (z : E') (hz : z ≠ 0) (hf : ContDiffAt ℝ 2 (f i) z) :
    ContDiffAt ℝ 2 (V.germMap e ν τ lam χ₁ χ₂ f i) z := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnd : ContDiffAt ℝ 2 (fun z : E' => ‖z‖) z := contDiffAt_norm ℝ hz
  have c1 : ContDiffAt ℝ 2 (fun z : E' => χ₁ ‖z‖) z :=
    ((H.smooth₁.contDiffAt (Ioi_mem_nhds hn)).of_le two_le_smooth).comp z hnd
  have c2 : ContDiffAt ℝ 2 (fun z : E' => χ₂ ‖z‖) z :=
    ((H.smooth₂.contDiffAt (Ioi_mem_nhds hn)).of_le two_le_smooth).comp z hnd
  have hh1 : ContDiffAt ℝ 2 (fun z => V.h i z) z := (V.h i).contDiff.contDiffAt
  have hp : ContDiffAt ℝ 2 (fun z => poleHeight e (V.h i z)) z :=
    (V.poleHeight_contDiffAt e i hz).of_le two_le_smooth
  have hs : ContDiffAt ℝ 2 (fun z => poleCoord e (V.h i z)) z :=
    (V.poleCoord_contDiffAt S.κ_pos S.pole i hz).of_le two_le_smooth
  have hq : ContDiffAt ℝ 2 (fun z => perpPart e (V.h i z)) z :=
    (perpPart e).contDiff.contDiffAt.comp z hh1
  have hU : ContDiffAt ℝ 2 (fun z => midCone e ν τ (V.h i z)) z := by
    unfold midCone
    exact contDiffAt_const.smul ((hp.smul contDiffAt_const).add (contDiffAt_const.smul hq))
  have hE : ContDiffAt ℝ 2 (fun z => endCone e lam τ ‖z‖ (V.h i z)) z := by
    unfold endCone
    exact (contDiffAt_const.mul hnd).smul (contDiffAt_const.add (contDiffAt_const.smul hs))
  exact (c1.smul hf).add ((contDiffAt_const.sub c1).smul
    ((c2.smul hU).add ((contDiffAt_const.sub c2).smul hE)))

end Glued

theorem exists_germ (V : VertexFan ι E E' F) {e : F} (he : ‖e‖ = 1) {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) (hP : V.Pole e κ) (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1) (τ₁ : ℝ)
    (hτ₁ : 0 < τ₁) :
    ∃ ε τ c cl : ℝ, 0 < ε ∧ 0 < τ ∧ τ ≤ τ₁ ∧ c < 1 ∧ 0 < cl ∧
      ∀ (f : ι → E' → F) (ρ ρ₁ : ℝ), 0 < ρ₁ → ρ₁ < ρ → V.GermInput ε ρ f →
        ∃ (G : ι → E' → F) (ρ₂ : ℝ), V.Germ e lam τ c cl ρ ρ₁ ρ₂ f G := by
  obtain ⟨ν,τ,cA,cB,hττ₁,S⟩ := V.exists_stages he hκ hκ1 hP lam hlam hlam1 τ₁ hτ₁
  obtain ⟨C⟩ := exists_germConst V.c₀ lam κ (V.K^3) cA cB V.c₀_lt hlam1 hκ V.one_le_cube S.cA_pos
    S.cB_pos
  refine ⟨C.ε,τ,C.c,C.cw/V.K,C.ε_pos,S.τ_pos,hττ₁,C.c_lt,div_pos C.cw_pos V.K_pos,?_⟩
  intro f ρ ρ₁ hρ₁ hρ I
  obtain ⟨R,ρ₂,χ₁,χ₂,H⟩ := exists_germCutoffs C.δ C.η ρ₁ C.δ_pos C.η_pos hρ₁
  have hR := η_mul_le C H
  exact ⟨V.germMap e ν τ lam χ₁ χ₂ f,ρ₂,{
    pos := H.pos₂
    lt := by linarith [H.lt₂,H.lt]
    outer := fun i z hz => by
      unfold germMap; rw [H.one₁ _ hz,one_smul,sub_self,zero_smul,add_zero]
    inner := fun i z hz => by
      rw [germMap_eq_stageB H i z (by linarith [H.lt₂])]
      unfold stageB
      rw [H.zero₂ _ hz,zero_smul,sub_zero,one_smul,zero_add]
    short := germMap_short S C H hρ I
    single := germMap_single S C H hρ I
    cross := fun i j u hu v hv => germMap_cross S C H hρ I i j u v hu hv
    agree := fun i j w hw hw' hwρ => by
      unfold germMap stageB
      rw [V.norm_agree i j w hw hw',V.map_agree i j w hw hw',
        I.agree i j w hw hw' (V.le_three (hρ₁.le.trans hρ.le) hwρ)]
    smooth := germMap_smooth S C H }⟩

end VertexFan
end PL
