module

public import OrthogonalRest

@[expose] public section

/-! The orthogonalized state. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

local notation "∞ₛ" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {n N : ℕ} {X : Polyhedron n} {τ σ θ : X.K.faces}

/-- Cutoffs for the orthogonalization. -/
structure OrthCut (κ : PL.𝔼 n → ℝ) (χ : ℕ → ℝ → ℝ) (L Λ : ℕ → ℝ) : Prop where
  κ_mem : ∀ s, κ s ∈ Icc (0:ℝ) 1
  κ_lip : ∃ K : ℝ, 0 ≤ K ∧ ∀ s s', |κ s-κ s'| ≤ K*‖s-s'‖
  χ_mem : ∀ m r, χ m r ∈ Icc (0:ℝ) 1
  χ_one : ∀ m r, L m ≤ r → χ m r = 1
  χ_zero : ∀ m, ∃ ρ > 0, ∀ r, r ≤ ρ → χ m r = 0
  χ_log : ∀ m r r', 0 ≤ r' → r' ≤ r → r'*|χ m r-χ m r'| ≤ 1/((m:ℝ)+1)*(r-r')
  χ_smooth : ∀ m, ContDiffOn ℝ ∞ₛ (χ m) (Ioi 0)
  L_pos : ∀ m, 0 < L m
  L_lim : Tendsto L atTop (𝓝 0)
  Λ_nonneg : ∀ m, 0 ≤ Λ m
  Λ_lim : Tendsto (fun m => Λ m*L m) atTop (𝓝 0)

theorem exists_orthCut {κ : PL.𝔼 n → ℝ} (h1 : ContDiff ℝ ∞ₛ κ) (h2 : ∀ s, κ s ∈ Icc (0:ℝ) 1)
    (h3 : HasCompactSupport κ) {Λ : ℕ → ℝ} (hΛ : ∀ m, 0 ≤ Λ m) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ χ L, OrthCut κ χ L Λ ∧ ∀ m, L m ≤ r₀ := by
  let L : ℕ → ℝ := fun m => min r₀ (1/(((m:ℝ)+1)*(1+Λ m)))
  have hp (m : ℕ) : 0 < ((m:ℝ)+1)*(1+Λ m) := by have := hΛ m; positivity
  have hL (m) : 0 < L m := lt_min hr₀ (one_div_pos.mpr (hp m))
  have hc (m : ℕ) := exists_log_cutoff (1/((m:ℝ)+1)) (L m) (by positivity) (hL m)
  choose ρ₀ χ c1 c2 c3 c4 c5 c6 c7 using hc
  obtain ⟨K,hK⟩ := h1.lipschitzWith_of_hasCompactSupport h3 (by simp)
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hm (m : ℕ) : 0 < (m:ℝ)+1 := by positivity
  refine ⟨χ,L,⟨h2,⟨K,K.2,fun s s' => ?_⟩,c3,c4,fun m => ⟨ρ₀ m,c1 m,c5 m⟩,c6,c7,hL,?_,hΛ,?_⟩,
    fun m => min_le_left _ _⟩
  · have := hK.dist_le_mul s s'
    rwa [Real.dist_eq,dist_eq_norm] at this
  · refine squeeze_zero (fun m => (hL m).le) (fun m => (min_le_right _ _).trans ?_) h0
    refine one_div_le_one_div_of_le (hm m) ?_
    have := hΛ m; have := hm m; nlinarith
  · refine squeeze_zero (fun m => mul_nonneg (hΛ m) (hL m).le) (fun m => ?_) h0
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (hΛ m)).trans ?_
    rw [mul_one_div,div_le_div_iff₀ (hp m) (hm m)]
    have := hΛ m; have := hm m; nlinarith

/-- Weight of the new maps. -/
def orthWeight (X : Polyhedron n) (τ : X.K.faces) (κ : PL.𝔼 n → ℝ) (χ : ℕ → ℝ → ℝ) (m : ℕ)
    (σ : X.K.faces) (y : PL.𝔼 n) : ℝ := κ (X.foot τ σ y)*(1-χ m ‖X.perp τ σ y‖)

namespace SkeletonState
variable (st : SkeletonState X N)

open Classical in
/-- The orthogonalizing perturbation. -/
def orthMap (τ : X.K.faces) (κ : PL.𝔼 n → ℝ) (χ : ℕ → ℝ → ℝ) (T : ℕ → PL.𝔼 n → X.Fam N) (m : ℕ)
    (σ : X.K.faces) (y : PL.𝔼 n) : PL.𝔼 N :=
  if τ.val ⊆ σ.val then orthWeight X τ κ χ m σ y • st.rest τ (T m) σ y else 0

variable {st}
variable {κ : PL.𝔼 n → ℝ} {χ : ℕ → ℝ → ℝ} {L Λ : ℕ → ℝ} {T : ℕ → PL.𝔼 n → X.Fam N}

theorem orthMap_apply (h : τ.val ⊆ σ.val) (m : ℕ) (y : PL.𝔼 n) :
    st.orthMap τ κ χ T m σ y = orthWeight X τ κ χ m σ y • st.rest τ (T m) σ y := if_pos h

theorem weight_mem (O : OrthCut κ χ L Λ) (m : ℕ) (σ : X.K.faces) (y : PL.𝔼 n) :
    orthWeight X τ κ χ m σ y ∈ Icc (0:ℝ) 1 := by
  have h1 := O.κ_mem (X.foot τ σ y)
  have h2 := O.χ_mem m ‖X.perp τ σ y‖
  exact ⟨mul_nonneg h1.1 (by linarith [h2.2]),mul_le_one₀ h1.2 (by linarith [h2.2]) (by linarith [h2.1])⟩

/-- Two-point comparison of the perturbation with the turning. -/
theorem orth_pair (R : st.AxisReady τ) (hτ : τ.val ∉ st.S) (O : OrthCut κ χ L Λ)
    {ν : ℝ} (hν : 0 ≤ ν) (hν1 : ν ≤ 1) (hTc : ∀ m s, T m s ∈ X.coherent N τ)
    (hTn : ∀ m s σ, ‖T m s σ‖ ≤ 2*ν) (hΛ : ∀ m s s', ‖T m s-T m s'‖ ≤ Λ m*‖s-s'‖)
    {s₀ : PL.𝔼 n} (hs₀ : s₀ ∈ st.extDom τ) (hp : s₀ ∈ X.axPlane τ)
    (hT : ∀ ε > 0, ∃ δ > 0, ∀ᶠ m in atTop, ∀ s, dist s s₀ < δ →
        ∀ σ : X.K.faces, ‖T m s σ-ν • (st.axQ τ s₀).comp (st.trD τ s₀ σ)‖ ≤ ε)
    {K : ℝ} (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) (h1 : τ.val ⊆ σ.val) (h2 : τ.val ⊆ θ.val) :
    ∃ δ > 0, ∀ᶠ m in atTop, ∀ y z d, dist y (X.chart σ (X.axPt τ s₀)) < δ →
      dist z (X.chart θ (X.axPt τ s₀)) < δ → 0 ≤ d → d < δ → st.Link τ K d σ θ y z →
      ∃ t, (t = orthWeight X τ κ χ m σ y ∨ t = orthWeight X τ κ χ m θ z) ∧
        ‖st.orthMap τ κ χ T m σ y-st.orthMap τ κ χ T m θ z-
          t • (st.turn τ σ (X.axPt τ s₀) ν (X.perp τ σ y)-
            st.turn τ θ (X.axPt τ s₀) ν (X.perp τ θ z))‖ ≤ ε*d := by
  obtain ⟨b1,-,b3⟩ := R s₀ hs₀ hp
  have hchart : X.chart τ (X.axPt τ s₀) = s₀ := chart_axPt hp
  -- the statement when the second point is closer to `τ`
  have key (σ θ : X.K.faces) (h1 : τ.val ⊆ σ.val) (h2 : τ.val ⊆ θ.val) :
      ∃ δ > 0, ∀ᶠ m in atTop, ∀ y z d, dist y (X.chart σ (X.axPt τ s₀)) < δ →
      dist z (X.chart θ (X.axPt τ s₀)) < δ → 0 ≤ d → d < δ → st.Link τ K d σ θ y z →
      ‖X.perp τ θ z‖ ≤ ‖X.perp τ σ y‖ →
        ‖st.orthMap τ κ χ T m σ y-st.orthMap τ κ χ T m θ z-
          orthWeight X τ κ χ m σ y • (st.turn τ σ (X.axPt τ s₀) ν (X.perp τ σ y)-
            st.turn τ θ (X.axPt τ s₀) ν (X.perp τ θ z))‖ ≤ ε*d := by
    have hθ := st.coface_not_mem hτ h2
    obtain ⟨δ₁,hδ₁,k1⟩ := rest_pair R hτ h1 h2 hs₀ hp hTc O.Λ_nonneg hΛ O.Λ_lim hT hK (half_pos hε)
    obtain ⟨δ₂,hδ₂,k2⟩ := Metric.isOpen_iff.mp (st.extDom_open θ hθ) _ (b3 θ h2)
    have h3 : X.foot τ θ (X.chart θ (X.axPt τ s₀)) = s₀ := by rw [foot_axis h2 b1,hchart]
    obtain ⟨δ₃,hδ₃,k3⟩ := Metric.isOpen_iff.mp ((st.extDom_open τ hτ).preimage
      (foot_continuous (X := X) (τ := τ) (σ := θ))) (X.chart θ (X.axPt τ s₀))
        (by rw [mem_preimage,h3]; exact hs₀)
    obtain ⟨Kκ,hKκ,hκL⟩ := O.κ_lip
    let C := K*(Kκ+1)
    have hC : 0 ≤ C := by positivity
    have hlim : Tendsto (fun m : ℕ => 3*C*L m+3*(1/((m:ℝ)+1))*C) atTop (𝓝 0) := by
      have := (O.L_lim.const_mul (3*C)).add
        (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 3).mul_const C)
      simpa using this
    refine ⟨min δ₁ (min δ₂ δ₃),lt_min hδ₁ (lt_min hδ₂ hδ₃),?_⟩
    filter_upwards [k1,hlim.eventually (gt_mem_nhds (half_pos hε))] with m m1 m2 y z d hy hz hd0 hd hl hr
    have hz' := hz.trans_le (min_le_right _ _)
    have hzD := k2 (hz'.trans_le (min_le_left _ _))
    have hzF := k3 (hz'.trans_le (min_le_right _ _))
    have hKC : K*d ≤ C*d := mul_le_mul_of_nonneg_right (by simp only [C]; nlinarith) hd0
    have hb := blend_pair (F := PL.𝔼 N) (R := st.rest τ (T m) σ y) (R' := st.rest τ (T m) θ z)
      (Θ := st.turn τ σ (X.axPt τ s₀) ν (X.perp τ σ y)) (Θ' := st.turn τ θ (X.axPt τ s₀) ν (X.perp τ θ z))
      (κ := κ (X.foot τ σ y)) (κ' := κ (X.foot τ θ z)) (x := χ m ‖X.perp τ σ y‖)
      (x' := χ m ‖X.perp τ θ z‖) (r := ‖X.perp τ σ y‖) (r' := ‖X.perp τ θ z‖) (d := d) (C := C)
      (C₁ := 3) (L := L m) (δ := 1/((m:ℝ)+1)) (ε := ε/2) (O.κ_mem _) (O.κ_mem _) (O.χ_mem _ _)
      (O.χ_mem _ _) (norm_nonneg _) (O.L_pos m).le hr hd0 hC (by norm_num) (by positivity) (half_pos hε).le
      ?_ (hl.radius.trans hKC) (O.χ_log m _ _ (norm_nonneg _) hr) (fun h => O.χ_one m _ h.le)
      (fun h => O.χ_one m _ h.le)
      (fun h => m1 y z d (hy.trans_le (min_le_left _ _)) (hz.trans_le (min_le_left _ _)) hd0
        (hd.trans_le (min_le_left _ _)) hl h) (fun _ => ?_)
    · rw [orthMap_apply h1,orthMap_apply h2]
      refine hb.trans (mul_le_mul_of_nonneg_right ?_ hd0)
      linarith
    · refine (hκL _ _).trans ?_
      calc Kκ*‖X.foot τ σ y-X.foot τ θ z‖ ≤ Kκ*(K*d) := mul_le_mul_of_nonneg_left hl.foot hKκ
        _ ≤ C*d := by
          have : 0 ≤ K*d := by positivity
          simp only [C]; nlinarith
    · refine (rest_le R hτ h2 (hTn m) hzD hzF).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      linarith
  obtain ⟨δ₁,hδ₁,k1⟩ := key σ θ h1 h2
  obtain ⟨δ₂,hδ₂,k2⟩ := key θ σ h2 h1
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  filter_upwards [k1,k2] with m m1 m2 y z d hy hz hd0 hd hl
  rcases le_total ‖X.perp τ θ z‖ ‖X.perp τ σ y‖ with h | h
  · exact ⟨_,Or.inl rfl,m1 y z d (hy.trans_le (min_le_left _ _)) (hz.trans_le (min_le_left _ _)) hd0
      (hd.trans_le (min_le_left _ _)) hl h⟩
  · refine ⟨_,Or.inr rfl,?_⟩
    have := m2 z y d (hz.trans_le (min_le_right _ _)) (hy.trans_le (min_le_right _ _)) hd0
      (hd.trans_le (min_le_right _ _)) hl.symm h
    rw [← norm_neg] at this
    convert this using 2
    rw [smul_sub,smul_sub]; abel

section Smooth
variable {k : WithTop ℕ∞} {D₁ : Set (PL.𝔼 n)} (hD : IsOpen D₁)
  (hA : ContDiffOn ℝ ∞ₛ (st.extMap τ) D₁) (hκ : ContDiff ℝ ∞ₛ κ) (hκD : tsupport κ ⊆ D₁)
  (hTs : ∀ m, ContDiff ℝ ∞ₛ (T m))

theorem weight_smooth (O : OrthCut κ χ L Λ) (hκ : ContDiff ℝ ∞ₛ κ) (m : ℕ) (σ : X.K.faces) :
    ContDiff ℝ ∞ₛ (orthWeight X τ κ χ m σ) := by
  obtain ⟨ρ,hρ,h0⟩ := O.χ_zero m
  have h1 : ContDiff ℝ ∞ₛ (fun y : PL.𝔼 n => χ m ‖y‖) := contDiff_radial hρ h0 (O.χ_smooth m)
  have h2 : ContDiff ℝ ∞ₛ (fun y => χ m ‖X.perp τ σ y‖) := h1.comp perp_contDiff
  have h3 : ContDiff ℝ ∞ₛ (fun y => κ (X.foot τ σ y)) := hκ.comp foot_contDiff
  exact h3.mul (contDiff_const.sub h2)

include hD hA hκ hκD hTs in
theorem orth_smooth (O : OrthCut κ χ L Λ) (hk : k ≤ ∞ₛ) (m : ℕ) (σ : X.K.faces) {y : PL.𝔼 n}
    (hy : ContDiffAt ℝ k (st.extMap σ) y) : ContDiffAt ℝ k (st.orthMap τ κ χ T m σ) y := by
  by_cases h : τ.val ⊆ σ.val
  swap
  · have : st.orthMap τ κ χ T m σ = fun _ => 0 := by ext1 z; exact if_neg h
    rw [this]; exact contDiffAt_const
  by_cases hs : X.foot τ σ y ∈ tsupport κ
  · have h1 : ContDiffAt ℝ k (fun y => st.extMap τ (X.foot τ σ y)) y :=
      ((hA.contDiffAt (hD.mem_nhds (hκD hs))).of_le hk).comp y foot_contDiff.contDiffAt
    have h2 : ContDiffAt ℝ k (fun y => T m (X.foot τ σ y) σ) y :=
      ((contDiff_pi.mp (hTs m) σ).of_le hk).contDiffAt.comp y foot_contDiff.contDiffAt
    have h3 : ContDiffAt ℝ k (fun y => T m (X.foot τ σ y) σ (X.perp τ σ y)) y :=
      h2.clm_apply perp_contDiff.contDiffAt
    have h4 : ContDiffAt ℝ k (st.rest τ (T m) σ) y := (h1.add h3).sub hy
    have h5 : st.orthMap τ κ χ T m σ = fun y => orthWeight X τ κ χ m σ y • st.rest τ (T m) σ y := by
      ext1 z; exact orthMap_apply h m z
    rw [h5]
    exact ((weight_smooth O hκ m σ).of_le hk).contDiffAt.smul h4
  · have : st.orthMap τ κ χ T m σ =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [((isClosed_tsupport κ).preimage
        (foot_continuous (X := X) (τ := τ) (σ := σ))).isOpen_compl.mem_nhds hs] with z hz
      rw [orthMap_apply h]
      unfold orthWeight
      rw [image_eq_zero_of_notMem_tsupport hz,zero_mul,zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq this

end Smooth
end SkeletonState
end PL
