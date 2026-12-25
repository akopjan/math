module

public import AxisFan
public import Perturbation

@[expose] public section

/-! Perturbations supported in shrinking tubes around an unprocessed face `τ`:
all hypotheses of the replacement theorem reduce to statements at points of
`τ`. -/

noncomputable section
open Set Filter Metric Topology Geometry
open scoped BigOperators RealInnerProductSpace
namespace PL

variable {n N : ℕ} {X : Polyhedron n} {τ σ θ : X.K.faces}

namespace SkeletonState
variable {st : SkeletonState X N}

/-- First-order expansion of the difference of two old exterior maps. -/
theorem old_secant (hσ : σ.val ∉ st.S) (hθ : θ.val ∉ st.S) {x : PL.𝔼 X.m} (hx : x ∈ simplex σ.val)
    (hx' : x ∈ simplex θ.val) (hd : X.chart σ x ∈ st.extDom σ) (hd' : X.chart θ x ∈ st.extDom θ)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ y ∈ simplex σ.val, ∀ z ∈ simplex θ.val, ‖y-x‖ < δ → ‖z-x‖ < δ →
      ‖st.extMap σ (X.chart σ y)-st.extMap θ (X.chart θ z)-
        (st.dext σ x (y-x)-st.dext θ x (z-x))‖ ≤ ε*‖y-z‖ := by
  obtain ⟨C,hC,hpair⟩ := X.exists_pair_point σ θ ⟨x,hx,hx'⟩
  let M := ‖X.lin σ‖+‖X.lin θ‖+1
  have hM : 0 < M := by positivity
  let ε' := ε/(M*C)
  have hε' : 0 < ε' := by positivity
  have hstr (ω : X.K.faces) (hω : ω.val ∉ st.S) (hdω : X.chart ω x ∈ st.extDom ω) :
      ∃ δ > 0, ∀ a b : PL.𝔼 X.m, ‖a-x‖ < δ → ‖b-x‖ < δ → X.chart ω a ∈ st.extDom ω ∧
        ‖st.extMap ω (X.chart ω a)-st.extMap ω (X.chart ω b)-st.dext ω x (a-b)‖ ≤
          ε'*‖X.lin ω (a-b)‖ := by
    have h1 : HasStrictFDerivAt (st.extMap ω) (fderiv ℝ (st.extMap ω) (X.chart ω x)) (X.chart ω x) :=
      ((show ContDiffOn ℝ 2 (st.extMap ω) (st.extDom ω) from st.extMap_smooth ω hω).contDiffAt
        ((st.extDom_open ω hω).mem_nhds hdω)).hasStrictFDerivAt (extMap_diff hω hdω).hasFDerivAt (by norm_num)
    have h2 := (h1.isLittleO.def hε')
    have h3 : Tendsto (fun p : PL.𝔼 X.m × PL.𝔼 X.m => (X.chart ω p.1,X.chart ω p.2)) (𝓝 (x,x))
        (𝓝 (X.chart ω x,X.chart ω x)) :=
      (((X.chart_continuous ω).comp continuous_fst).prodMk
        ((X.chart_continuous ω).comp continuous_snd)).tendsto (x,x)
    have h4 : ∀ᶠ p : PL.𝔼 X.m × PL.𝔼 X.m in 𝓝 (x,x), X.chart ω p.1 ∈ st.extDom ω :=
      ((X.chart_continuous ω).comp continuous_fst).continuousAt.preimage_mem_nhds
        ((st.extDom_open ω hω).mem_nhds hdω)
    obtain ⟨δ,hδ,h5⟩ := Metric.mem_nhds_iff.mp ((h3.eventually h2).and h4)
    refine ⟨δ,hδ,fun a b ha hb => ?_⟩
    have h6 : (a,b) ∈ ball (x,x) δ := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_eq_norm,dist_eq_norm]; exact ⟨ha,hb⟩
    obtain ⟨h7,h8⟩ := h5 h6
    refine ⟨h8,?_⟩
    rw [X.lin_sub]
    have h9 : st.dext ω x (a-b) = fderiv ℝ (st.extMap ω) (X.chart ω x) (X.chart ω a-X.chart ω b) := by
      rw [← X.lin_sub]; rfl
    rw [h9]; exact h7
  obtain ⟨δ₁,hδ₁,h1⟩ := hstr σ hσ hd
  obtain ⟨δ₂,hδ₂,h2⟩ := hstr θ hθ hd'
  let δ := min δ₁ δ₂/(1+2*C)
  have hmin := lt_min hδ₁ hδ₂
  have hδ : 0 < δ := by positivity
  have hδe : δ*(1+2*C) = min δ₁ δ₂ := by simp only [δ]; field_simp
  refine ⟨δ,hδ,fun y hy z hz hyx hzx => ?_⟩
  obtain ⟨p,hp,hp',hpp⟩ := hpair y hy z hz
  have hyz : ‖y-z‖ < 2*δ := by
    have : y-z = (y-x)-(z-x) := by abel
    rw [this]; linarith [norm_sub_le (y-x) (z-x)]
  have hpx : ‖p-x‖ < min δ₁ δ₂ := by
    have e1 : p-x = (y-x)-(y-p) := by abel
    have e2 := norm_sub_le (y-x) (y-p)
    rw [← e1] at e2
    have e3 : C*‖y-z‖ < C*(2*δ) := mul_lt_mul_of_pos_left hyz hC
    have e4 := norm_nonneg (p-z)
    rw [← hδe]; linarith
  have hsm : δ ≤ min δ₁ δ₂ := by rw [← hδe]; nlinarith
  obtain ⟨-,a1⟩ := h1 y p (hyx.trans_le (hsm.trans (min_le_left _ _))) (hpx.trans_le (min_le_left _ _))
  obtain ⟨a2,-⟩ := h1 p p (hpx.trans_le (min_le_left _ _)) (hpx.trans_le (min_le_left _ _))
  obtain ⟨a3,a4⟩ := h2 p z (hpx.trans_le (min_le_right _ _)) (hzx.trans_le (hsm.trans (min_le_right _ _)))
  have a5 := st.extMap_compat σ θ hσ hθ p hp hp' a2 a3
  have a6 : st.dext σ x (p-x) = st.dext θ x (p-x) := st.deriv_common hσ hθ hx hx' hp hp' hd hd'
  have e : st.extMap σ (X.chart σ y)-st.extMap θ (X.chart θ z)-(st.dext σ x (y-x)-st.dext θ x (z-x)) =
      (st.extMap σ (X.chart σ y)-st.extMap σ (X.chart σ p)-st.dext σ x (y-p))+
        (st.extMap θ (X.chart θ p)-st.extMap θ (X.chart θ z)-st.dext θ x (p-z)) := by
    have e1 : st.dext σ x (y-x) = st.dext σ x (y-p)+st.dext θ x (p-x) := by
      rw [← a6,← map_add]; congr 1; abel
    have e2 : st.dext θ x (z-x) = st.dext θ x (p-x)-st.dext θ x (p-z) := by
      rw [← map_sub]; congr 1; abel
    rw [e1,e2,a5]; abel
  rw [e]
  have b1 : ‖X.lin σ (y-p)‖ ≤ M*‖y-p‖ := ((X.lin σ).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (by simp only [M]; linarith [norm_nonneg (X.lin θ)]) (norm_nonneg _))
  have b2 : ‖X.lin θ (p-z)‖ ≤ M*‖p-z‖ := ((X.lin θ).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (by simp only [M]; linarith [norm_nonneg (X.lin σ)]) (norm_nonneg _))
  calc _ ≤ ε'*‖X.lin σ (y-p)‖+ε'*‖X.lin θ (p-z)‖ := (norm_add_le _ _).trans (add_le_add a1 a4)
    _ ≤ ε'*(M*‖y-p‖)+ε'*(M*‖p-z‖) := add_le_add (mul_le_mul_of_nonneg_left b1 hε'.le)
        (mul_le_mul_of_nonneg_left b2 hε'.le)
    _ = ε'*M*(‖y-p‖+‖p-z‖) := by ring
    _ ≤ ε'*M*(C*‖y-z‖) := mul_le_mul_of_nonneg_left hpp (by positivity)
    _ = ε*‖y-z‖ := by simp only [ε']; field_simp

/-- Tube around `τ` in the domain of `σ`; empty when `σ` is not a coface. -/
def tubes (τ : X.K.faces) (C : Set (PL.𝔼 n)) (r : ℝ) (σ : X.K.faces) : Set (PL.𝔼 n) :=
  {y | τ.val ⊆ σ.val ∧ y ∈ X.tubeSet τ σ C r}

/-- Data of a perturbation in shrinking tubes. `S σ s₀` contains the limits of
the derivatives at the point of `τ` with coordinate `s₀`. -/
structure TubePert (st : SkeletonState X N) (τ : X.K.faces) (C : Set (PL.𝔼 n)) (r₀ : ℝ)
    (axis : Option (Finset (PL.𝔼 X.m))) (U : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N)
    (S : X.K.faces → PL.𝔼 n → Set (PL.𝔼 n →L[ℝ] PL.𝔼 N)) (η' : ℝ) : Prop where
  zero : ∀ σ : X.K.faces, ¬τ.val ⊆ σ.val → ∀ m y, U m σ y = 0
  supp : ∃ L : ℕ → ℝ, Tendsto L atTop (𝓝 0) ∧ (∀ m, L m ≤ r₀) ∧ ∀ σ : X.K.faces, τ.val ⊆ σ.val →
    ∀ m y, U m σ y ≠ 0 → ‖X.perp τ σ y‖ ≤ L m ∧ X.foot τ σ y ∈ C
  small : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ σ : X.K.faces, τ.val ⊆ σ.val →
    ∀ m y, ‖U m σ y‖ ≤ ε m
  compat : ∀ m, ∀ σ θ : X.K.faces, τ.val ⊆ σ.val → τ.val ⊆ θ.val → ∀ x, x ∈ simplex σ.val →
    x ∈ simplex θ.val → X.chart σ x ∈ X.tubeSet τ σ C r₀ → U m σ (X.chart σ x) = U m θ (X.chart θ x)
  smooth : ∀ σ : X.K.faces, τ.val ⊆ σ.val → ∀ m,
    ContDiffOn ℝ 2 (U m σ) (regularExterior X axis σ (st.extDom σ))
  loc : ∀ σ : X.K.faces, τ.val ⊆ σ.val → ∃ c : ℝ, c < 1 ∧ ∀ s₀ ∈ C, s₀ ∈ X.axPlane τ → ∃ δ > 0,
    ∀ᶠ m in atTop, ∀ y z, dist y (X.chart σ (X.axPt τ s₀)) < δ →
      dist z (X.chart σ (X.axPt τ s₀)) < δ →
        dist (st.newMap U m σ y) (st.newMap U m σ z) ≤ c*dist y z
  lim : ∀ σ : X.K.faces, τ.val ⊆ σ.val → ∀ s₀ ∈ C, s₀ ∈ X.axPlane τ →
    DerivLim (fun m => U m σ) (immExterior X axis σ (st.extDom σ))
      (X.chart σ (X.axPt τ s₀)) (S σ s₀)
  inj : ∀ σ : X.K.faces, τ.val ⊆ σ.val → ∀ s₀ ∈ C, s₀ ∈ X.axPlane τ → ∀ D ∈ S σ s₀,
    Function.Injective (fderiv ℝ (st.extMap σ) (X.chart σ (X.axPt τ s₀))+D)
  contact : ∀ σ : X.K.faces, τ.val ⊆ σ.val → ∀ x ∈ simplex τ.val, X.chart τ x ∈ st.extAdm τ →
    X.chart τ x ∈ C → ∀ D ∈ S σ (X.chart τ x), ∀ i : Fin st.numMarks,
      (st.marks i).p ∈ simplex τ.val →
      contactDefect X τ (st.extMap τ) (st.marks i) (X.chart τ x) = 0 →
        D (X.lin σ ((st.marks i).p-x)) = 0
  pair : ∀ σ θ : X.K.faces, τ.val ⊆ σ.val → τ.val ⊆ θ.val → ∀ x ∈ simplex τ.val,
    X.chart τ x ∈ st.extAdm τ → X.chart τ x ∈ C → ∃ c > 0, ∀ ε > 0, ∃ δ > 0, ∀ᶠ m in atTop,
      ∀ y ∈ simplex σ.val, ∀ z ∈ simplex θ.val, ‖y-x‖ < δ → ‖z-x‖ < δ →
        ∃ D, ‖U m σ (X.chart σ y)-U m θ (X.chart θ z)-D‖ ≤ ε*‖y-z‖ ∧
          c*‖y-z‖ ≤ ‖st.dext σ x (y-x)-st.dext θ x (z-x)+D‖ ∧
          st.PairBound σ θ x η' (y-x) (z-x) (st.dext σ x (y-x)-st.dext θ x (z-x)+D)

variable {C : Set (PL.𝔼 n)} {r₀ : ℝ} {axis : Option (Finset (PL.𝔼 X.m))}
  {U : ℕ → X.K.faces → PL.𝔼 n → PL.𝔼 N}
  {S : X.K.faces → PL.𝔼 n → Set (PL.𝔼 n →L[ℝ] PL.𝔼 N)} {η' : ℝ}

/-- The perturbation vanishes near points outside the axis set. -/
theorem TubePert.far (T : st.TubePert τ C r₀ axis U S η') (hC : IsCompact C) (σ : X.K.faces)
    {y₀ : PL.𝔼 n} (h : ¬(τ.val ⊆ σ.val ∧ X.perp τ σ y₀ = 0 ∧ X.foot τ σ y₀ ∈ C)) :
    ∃ δ > 0, ∀ᶠ m in atTop, ∀ y, dist y y₀ < δ → U m σ y = 0 := by
  by_cases h1 : τ.val ⊆ σ.val
  swap
  · exact ⟨1,one_pos,Eventually.of_forall fun m y _ => T.zero σ h1 m y⟩
  obtain ⟨L,hL,-,hs⟩ := T.supp
  by_cases h2 : X.perp τ σ y₀ = 0
  · have h3 : X.foot τ σ y₀ ∉ C := fun h3 => h ⟨h1,h2,h3⟩
    obtain ⟨δ,hδ,h4⟩ := Metric.mem_nhds_iff.mp
      ((foot_continuous (X := X) (τ := τ) (σ := σ)).continuousAt.preimage_mem_nhds
        (hC.isClosed.isOpen_compl.mem_nhds h3))
    refine ⟨δ,hδ,Eventually.of_forall fun m y hy => ?_⟩
    by_contra hn
    exact h4 hy (hs σ h1 m y hn).2
  · have h3 : 0 < ‖X.perp τ σ y₀‖ := norm_pos_iff.mpr h2
    obtain ⟨δ,hδ,h4⟩ := Metric.mem_nhds_iff.mp
      ((perp_continuous (X := X) (τ := τ) (σ := σ)).norm.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (half_lt_self h3)))
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hL.eventually (gt_mem_nhds (half_pos h3))] with m hm y hy
    by_contra hn
    have h5 : ‖X.perp τ σ y₀‖/2 < ‖X.perp τ σ y‖ := h4 hy
    linarith [(hs σ h1 m y hn).1]

theorem axis_point_eq (h : τ.val ⊆ σ.val) {y₀ : PL.𝔼 n} (h0 : X.perp τ σ y₀ = 0) :
    X.chart σ (X.axPt τ (X.foot τ σ y₀)) = y₀ := by
  have := tube_point (X := X) h y₀
  rwa [h0,add_zero] at this

section Build
variable (R : st.AxisReady τ) (hτ : τ.val ∉ st.S)
  (hbdry : ∀ ω, ω ⊂ τ.val → ω ∈ X.K.faces → ω ∈ st.S) (hC : IsCompact C)
  (hCD : ∀ s ∈ C, s ∈ X.axPlane τ → s ∈ st.extDom τ)
  (hr : ∀ σ : X.K.faces, τ.val ⊆ σ.val → X.tubeSet τ σ C r₀ ⊆ st.extDom σ ∧
    ∀ x ∈ simplex σ.val, X.chart σ x ∈ X.tubeSet τ σ C r₀ →
      ∀ θ : X.K.faces, x ∈ simplex θ.val → τ.val ⊆ θ.val)

include hτ hC hr in
theorem TubePert.pert (T : st.TubePert τ C r₀ axis U S η') : st.Pert U (tubes τ C r₀) := by
  classical
  obtain ⟨L,hL,hLr,hs⟩ := T.supp
  have hmem (σ : X.K.faces) (m : ℕ) (y : PL.𝔼 n) (h : U m σ y ≠ 0) : y ∈ tubes τ C r₀ σ := by
    have h1 : τ.val ⊆ σ.val := by by_contra h1; exact h (T.zero σ h1 m y)
    exact ⟨h1,(hs σ h1 m y h).1.trans (hLr m),(hs σ h1 m y h).2⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro σ _
    by_cases h1 : τ.val ⊆ σ.val
    · have : tubes τ C r₀ σ = X.tubeSet τ σ C r₀ := by ext y; exact ⟨fun h => h.2,fun h => ⟨h1,h⟩⟩
      rw [this]; exact tubeSet_compact h1 hC r₀
    · have : tubes τ C r₀ σ = ∅ := by ext y; exact ⟨fun h => h1 h.1,fun h => h.elim⟩
      rw [this]; exact isCompact_empty
  · intro σ _ y hy
    exact (hr σ hy.1).1 hy.2
  · intro σ _ x hx hy ω hω hxω
    exact hτ (st.S_down _ hω _ ((hr σ hy.1).2 x hx hy.2 ⟨ω,st.S_sub _ hω⟩ hxω) τ.property)
  · intro σ _ m y hy
    by_contra h; exact hy (hmem σ m y h)
  · obtain ⟨ε,hε,h⟩ := T.small
    refine ⟨fun m => |ε m|,by simpa using hε.abs,fun σ _ m y => ?_⟩
    by_cases h1 : τ.val ⊆ σ.val
    · exact (h σ h1 m y).trans (le_abs_self _)
    · rw [T.zero σ h1,norm_zero]; exact abs_nonneg _
  · intro m σ θ _ _ x hx hx'
    by_cases h1 : U m σ (X.chart σ x) = 0
    · by_cases h2 : U m θ (X.chart θ x) = 0
      · rw [h1,h2]
      · have h3 := hmem θ m _ h2
        have h4 := (hr θ h3.1).2 x hx' h3.2 σ hx
        exact (T.compat m θ σ h3.1 h4 x hx' hx h3.2).symm
    · have h3 := hmem σ m _ h1
      have h4 := (hr σ h3.1).2 x hx h3.2 θ hx'
      exact T.compat m σ θ h3.1 h4 x hx hx' h3.2
  · intro σ hσ
    obtain ⟨c₁,b1,b2,b3⟩ := st.extMap_strict_short σ hσ
    by_cases h1 : τ.val ⊆ σ.val
    swap
    · exact ⟨0,one_pos,fun y₀ hy₀ => (h1 hy₀.1).elim⟩
    obtain ⟨c,hc,hl⟩ := T.loc σ h1
    refine ⟨max c₁ c,max_lt b2 hc,fun y₀ hy₀ => ?_⟩
    by_cases h2 : X.perp τ σ y₀ = 0
    · obtain ⟨δ,hδ,h3⟩ := hl _ hy₀.2.2 (foot_mem_plane h1 y₀)
      rw [axis_point_eq h1 h2] at h3
      exact ⟨δ,hδ,h3.mono fun m hm y z hy hz => (hm y z hy hz).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩
    · obtain ⟨δ,hδ,h3⟩ := T.far hC σ (y₀ := y₀) fun h => h2 h.2.1
      obtain ⟨δ',hδ',h4⟩ := Metric.isOpen_iff.mp (st.extDom_open σ hσ) y₀ ((hr σ h1).1 hy₀.2)
      refine ⟨min δ δ',lt_min hδ hδ',h3.mono fun m hm y z hy hz => ?_⟩
      simp only [newMap]
      rw [hm y (hy.trans_le (min_le_left _ _)),hm z (hz.trans_le (min_le_left _ _)),add_zero,add_zero]
      exact (b3 y (h4 (hy.trans_le (min_le_right _ _))) z (h4 (hz.trans_le (min_le_right _ _)))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)

open Classical in
/-- Limit sets at all points. -/
def tubeLim (τ : X.K.faces) (S : X.K.faces → PL.𝔼 n → Set (PL.𝔼 n →L[ℝ] PL.𝔼 N)) (σ : X.K.faces)
    (y₀ : PL.𝔼 n) : Set (PL.𝔼 n →L[ℝ] PL.𝔼 N) :=
  if X.perp τ σ y₀ = 0 then S σ (X.foot τ σ y₀) else {0}

include hτ hC hr hCD in
theorem TubePert.pertLim (T : st.TubePert τ C r₀ axis U S η') :
    st.PertLim U (tubes τ C r₀) axis (tubeLim τ S) := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · rintro σ hσ y₀ ⟨h1,h2⟩
    by_cases h3 : X.perp τ σ y₀ = 0
    · have h4 := T.lim σ h1 _ h2.2 (foot_mem_plane h1 y₀)
      rw [axis_point_eq h1 h3] at h4
      simp only [tubeLim,if_pos h3]; exact h4
    · simp only [tubeLim,if_neg h3]
      obtain ⟨δ,hδ,h4⟩ := T.far hC σ (y₀ := y₀) fun h => h3 h.2.1
      intro k hk y _ hy
      refine ⟨id,strictMono_id,0,rfl,?_⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [hy.eventually (ball_mem_nhds y₀ hδ),hk.eventually h4] with j hj hj'
      symm
      have h5 : U (k j) σ =ᶠ[𝓝 (y j)] fun _ => (0:PL.𝔼 N) := by
        filter_upwards [isOpen_ball.mem_nhds hj] with z hz
        exact hj' z hz
      exact h5.fderiv_eq.trans (fderiv_const_apply _)
  · rintro σ hσ y₀ ⟨h1,h2⟩ D hD
    by_cases h3 : X.perp τ σ y₀ = 0
    · simp only [tubeLim,if_pos h3] at hD
      have := T.inj σ h1 _ h2.2 (foot_mem_plane h1 y₀) D hD
      rwa [axis_point_eq h1 h3] at this
    · simp only [tubeLim,if_neg h3] at hD
      rw [show D = 0 from hD,add_zero]
      exact st.extMap_imm σ hσ y₀ ((hr σ h1).1 h2)
  · rintro σ hσ x hx hxa ⟨h1,h2⟩ D hD i hi hc
    by_cases h3 : X.perp τ σ (X.chart σ x) = 0
    · have hxτ := mem_of_perp_zero h1 hx h3
      simp only [tubeLim,if_pos h3] at hD
      have h2' := h2.2
      rw [foot_axis h1 hxτ] at hD h2'
      have h4 := st.contact_transfer hσ hτ hx hxτ hxa τ hxτ h1 (Finset.Subset.refl _) i hi hc
      exact T.contact σ h1 x hxτ ((st.adm_face_trace σ τ hσ h1 x hxτ).mp hxa) h2' D hD i h4.1 h4.2
    · simp only [tubeLim,if_neg h3] at hD
      rw [show D = 0 from hD]; rfl
  · intro σ hσ m
    by_cases h1 : τ.val ⊆ σ.val
    · exact T.smooth σ h1 m
    · exact contDiffOn_const (c := (0:PL.𝔼 N)) |>.congr fun y _ => T.zero σ h1 m y

include hτ hC hbdry in
theorem TubePert.secant (T : st.TubePert τ C r₀ axis U S η') {η : ℝ} (h1 : st.η₀ ≤ η) (h2 : η' ≤ η) :
    st.SecantModel (st.newMap U) η := by
  intro σ θ hσ hθ x hx hx' ha
  have ha' := st.adm_transfer hσ hθ hx hx' ha
  have hd := st.extAdm_sub σ hσ ha
  have hd' := st.extAdm_sub θ hθ ha'
  have hcof (ω : X.K.faces) (hxτ : x ∈ simplex τ.val) (hxω : x ∈ simplex ω.val) : τ.val ⊆ ω.val :=
    st.coface_of_mem hbdry hxτ (st.extAdm_disjoint_S σ hσ x hx ha) hxω
  by_cases hx0 : x ∈ simplex τ.val ∧ X.chart τ x ∈ C
  · have s1 := hcof σ hx0.1 hx
    have s2 := hcof θ hx0.1 hx'
    obtain ⟨c,hc,hp⟩ := T.pair σ θ s1 s2 x hx0.1 ((st.adm_face_trace σ τ hσ s1 x hx0.1).mp ha) hx0.2
    refine ⟨c,hc,fun ε hε => ?_⟩
    obtain ⟨δ,hδ,hev⟩ := hp (ε/2) (by positivity)
    obtain ⟨δ',hδ',hold⟩ := old_secant hσ hθ hx hx' hd hd' (half_pos hε)
    refine ⟨min δ δ',lt_min hδ hδ',hev.mono fun m hm y hy z hz hyx hzx => ?_⟩
    obtain ⟨D,b1,b2,b3⟩ := hm y hy z hz (hyx.trans_le (min_le_left _ _)) (hzx.trans_le (min_le_left _ _))
    have b4 := hold y hy z hz (hyx.trans_le (min_le_right _ _)) (hzx.trans_le (min_le_right _ _))
    refine ⟨_,?_,b2,b3.mono h2⟩
    have e : st.newMap U m σ (X.chart σ y)-st.newMap U m θ (X.chart θ z)-
        (st.dext σ x (y-x)-st.dext θ x (z-x)+D) =
        (st.extMap σ (X.chart σ y)-st.extMap θ (X.chart θ z)-(st.dext σ x (y-x)-st.dext θ x (z-x)))+
          (U m σ (X.chart σ y)-U m θ (X.chart θ z)-D) := by simp only [newMap]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith
  · have hz (ω : X.K.faces) (hxω : x ∈ simplex ω.val) : ∃ δ > 0, ∀ᶠ m in atTop, ∀ y, ‖y-x‖ < δ →
        U m ω (X.chart ω y) = 0 := by
      obtain ⟨δ,hδ,h3⟩ := T.far hC ω (y₀ := X.chart ω x) (by
        rintro ⟨h3,h4,h5⟩
        have h6 := mem_of_perp_zero h3 hxω h4
        rw [foot_axis h3 h6] at h5
        exact hx0 ⟨h6,h5⟩)
      obtain ⟨δ',hδ',h4⟩ := Metric.continuous_iff.mp (X.chart_continuous ω) x δ hδ
      exact ⟨δ',hδ',h3.mono fun m hm y hy => hm _ (h4 y (by rw [dist_eq_norm]; exact hy))⟩
    obtain ⟨c,hc,hlow⟩ := st.incident_secant_lower x
    obtain ⟨δ₁,hδ₁,k1⟩ := hz σ hx
    obtain ⟨δ₂,hδ₂,k2⟩ := hz θ hx'
    refine ⟨c,hc,fun ε hε => ?_⟩
    obtain ⟨δ',hδ',hold⟩ := old_secant hσ hθ hx hx' hd hd' hε
    refine ⟨min δ' (min δ₁ δ₂),lt_min hδ' (lt_min hδ₁ hδ₂),?_⟩
    filter_upwards [k1,k2] with m m1 m2 y hy z hz hyx hzx
    have hyx' := hyx.trans_le (min_le_right _ _)
    have hzx' := hzx.trans_le (min_le_right _ _)
    have hl := hlow σ θ hσ hθ hx hx' ha ha' hd hd' _ (sub_mem_sector hx hy) _ (sub_mem_sector hx' hz)
    rw [sub_sub_sub_cancel_right] at hl
    refine ⟨st.dext σ x (y-x)-st.dext θ x (z-x),?_,hl,
      (st.pair_bound hσ hθ hx hx' ha (sub_mem_sector hx hy) (sub_mem_sector hx' hz)).mono h1⟩
    simp only [newMap]
    rw [m1 y (hyx'.trans_le (min_le_left _ _)),m2 z (hzx'.trans_le (min_le_right _ _)),add_zero,add_zero]
    exact hold y hy z hz (hyx.trans_le (min_le_left _ _)) (hzx.trans_le (min_le_left _ _))

include hτ hC hr hCD hbdry in
/-- Late tube perturbations give a new state. -/
theorem TubePert.replace (T : st.TubePert τ C r₀ axis U S η') (hn : 0 < n) (hle : n ≤ N)
    {η₁ η : ℝ} (h1 : st.η₀ ≤ η₁) (h2 : η' ≤ η₁) (h3 : η₁ ≤ 1/4) (h4 : η₁ < η) (tol : ℝ)
    (htol : 0 < tol) :
    ∀ᶠ m in atTop, ∃ st' : SkeletonState X N axis, st.MultiReplaced st' (st.newMap U m) η tol := by
  refine Pert.replace (T.pert hτ hC hr) (T.pertLim hτ hC hCD hr) hn hle (st.η₀_pos.le.trans h1)
    (T.secant hτ hbdry hC h1 h2) h3 (h1.trans h3) h4 (h1.trans_lt h4) tol htol fun σ hσ m => ?_
  exact ((show ContDiffOn ℝ 2 (st.extMap σ) (st.extDom σ) from st.extMap_smooth σ hσ).mono
    (regularExterior_sub axis σ _)).add ((T.pertLim hτ hC hCD hr).smooth σ hσ m)

end Build
end SkeletonState
end PL
