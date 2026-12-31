module

public import BiLipschitzExtension.Product.Transport

@[expose] public section
noncomputable section
open Classical
open Set
namespace BiLipschitzExtension

variable {m k : ℕ}

open Classical in
def transport (H : ProdE m k → ProdE m k) : ProdE m k → ProdE m k :=
  tapered.piecewise (compactify ∘ H ∘ uncompactify) id

theorem transport_inside (H : ProdE m k → ProdE m k) {x : ProdE m k} (hx : x ∈ tapered) :
    transport H x = compactify (H (uncompactify x)) := piecewise_eq_of_mem _ _ _ hx

theorem transport_outside (H : ProdE m k → ProdE m k) {x : ProdE m k} (hx : x ∉ tapered) :
    transport H x = x := piecewise_eq_of_notMem _ _ _ hx

theorem transport_fixed (H : ProdE m k → ProdE m k) {x : ProdE m k}
    (hx : x ∈ tapered) (h : H (uncompactify x) = uncompactify x) : transport H x = x := by
  rw [transport_inside H hx,h,compactify_uncompactify hx]

theorem transport_displacement (H : ProdE m k → ProdE m k)
    (hH : MapsTo H (upper m k) (upper m k)) {e : ℝ} (he : e ≤ 1/2)
    (hD : ∀ x ∈ upper m k, sd x x (H x) ≤ e) {x : ProdE m k} (hx : x ∈ tapered) :
    dist (transport H x) x ≤ ((4*(k:ℝ)+6)*e)*ballDepth x.1 := by
  let X := uncompactify x
  have hX : X ∈ upper m k := uncompactify_mem hx
  have he' := (le_max_left _ _).trans (hD X hX)
  have hh : dist X.1 (H X).1 ≤ height X.1/2 :=
    by linarith [(div_le_iff₀ (show 0 < height X.1 from hX.1)).mp (he'.trans he)]
  have h := (compactify_near hX (hH hX) hh).2
  rw [show compactify X = x from compactify_uncompactify hx,← transport_inside H hx] at h
  rw [dist_comm] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (hD X hX) (mul_nonneg (by positivity) (depth_pos hx.1).le)).trans_eq (by ring))

theorem transport_near_inside (H : ProdE m k → ProdE m k)
    (hH : MapsTo H (upper m k) (upper m k)) {e b K γ : ℝ}
    (hD : ∀ x ∈ upper m k, sd x x (H x) ≤ e)
    (hclose : ∀ x ∈ upper m k, ∀ y ∈ upper m k, sd x x y < b →
      sd x x y ≤ K * sd x (H x) (H y) ∧ sd x (H x) (H y) ≤ K * sd x x y)
    (hK : 1 ≤ K) (hγ : 0 < γ) (hγ' : γ ≤ 1/2)
    (he : e ≤ 1/2) (he' : (4*(k:ℝ)+6)*e ≤ 1/2)
    (hb : (2*(k:ℝ)+4)*γ ≤ b) (hs : 2*K*((2*(k:ℝ)+4)*γ) ≤ 1/2)
    {x y : ProdE m k} (hx : x ∈ tapered) (hy : y ∈ tapered)
    (hxy : dist x y < γ * ballDepth x.1) :
    Pair (4*(4*(k:ℝ)+6)*(2*(k:ℝ)+4)*K) (transport H) x y := by
  let D := 2*(k:ℝ)+4
  let B := 4*(k:ℝ)+6
  let d := ballDepth x.1
  let d' := ballDepth (transport H x).1
  let X := uncompactify x
  let Y := uncompactify y
  let p := H X
  let q := H Y
  let s := sd X X Y
  let t := sd p p q
  have hD₀ : 0 < D := by dsimp [D]; positivity
  have hB₀ : 0 < B := by dsimp [B]; positivity
  have hd : 0 < d := depth_pos hx.1
  have hX : X ∈ upper m k := uncompactify_mem hx
  have hY : Y ∈ upper m k := uncompactify_mem hy
  have hp : p ∈ upper m k := hH hX
  have hq : q ∈ upper m k := hH hY
  have hx' : compactify X = x := compactify_uncompactify hx
  have hy' : compactify Y = y := compactify_uncompactify hy
  have hp' : compactify p = transport H x := (transport_inside H hx).symm
  have hq' : compactify q = transport H y := (transport_inside H hy).symm
  have hs₁ : s < D*γ := by
    have h := uncompactify_near hx hy
      (hxy.le.trans (by nlinarith [mul_le_mul_of_nonneg_right hγ' hd.le]))
    exact h.trans_lt (by
      apply (div_lt_iff₀ hd).2
      calc
        D*dist x y < D*(γ*d) := mul_lt_mul_of_pos_left hxy hD₀
        _ = D*γ*d := by ring)
  have hs₂ : s ≤ 1/2 := by
    have h : 0 ≤ D*γ := by positivity
    have h' := mul_le_mul_of_nonneg_right hK h
    change 2*K*(D*γ) ≤ 1/2 at hs
    nlinarith
  obtain ⟨h₁,h₂⟩ := hclose X hX Y hY (hs₁.trans_le hb)
  obtain ⟨h₃,h₄⟩ := height_rebase_of_sd hX ((hD X hX).trans he)
  obtain ⟨ht₁,ht₂⟩ := sd_rebase (y:=p) (z:=q) hX hp h₃ h₄
  have hKs : s ≤ 2*K*t := by
    calc
      s ≤ K*sd X p q := h₁
      _ ≤ K*(2*t) := mul_le_mul_of_nonneg_left ht₂ (by linarith)
      _ = 2*K*t := by ring
  have hKt : t ≤ 2*K*s := by
    calc
      t ≤ 2*sd X p q := ht₁
      _ ≤ 2*(K*s) := by gcongr
      _ = 2*K*s := by ring
  have ht : t ≤ 1/2 := hKt.trans ((mul_le_mul_of_nonneg_left hs₁.le (by positivity : 0 ≤ 2*K)).trans hs)
  have hhalf {a a' : ProdE m k} (ha : a ∈ upper m k) (h : sd a a a' ≤ 1/2) :
      dist a.1 a'.1 ≤ height a.1/2 := by
    have hh := (div_le_iff₀ (show 0 < height a.1 from ha.1)).mp ((le_max_left _ _).trans h)
    linarith
  have hst := compactify_near hX hY (hhalf hX hs₂)
  have htt := compactify_near hp hq (hhalf hp ht)
  rw [hx',hy'] at hst
  rw [hp',hq'] at htt
  have hdd : |d'-d| ≤ d/2 := (depth_lip _ _).trans
    ((le_max_left _ _).trans ((transport_displacement H hH he hD hx).trans (by
      have h := mul_le_mul_of_nonneg_right he' hd.le
      linarith)))
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp hdd
  unfold Pair
  constructor
  · calc
      dist x y ≤ B*d*s := hst.2
      _ ≤ B*d*(2*K*t) := mul_le_mul_of_nonneg_left hKs (by positivity)
      _ ≤ (4*B*K)*(d'*t) := by
        have h : d ≤ 2*d' := by linarith
        have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ B*(2*K*t) by positivity [sd_nonneg p p q])
        nlinarith only [hh]
      _ ≤ (4*B*K)*(D*dist (transport H x) (transport H y)) :=
        mul_le_mul_of_nonneg_left htt.1 (by positivity)
      _ = _ := by change _ = 4*B*D*K*_; ring
  · calc
      dist (transport H x) (transport H y) ≤ B*d'*t := htt.2
      _ ≤ B*d'*(2*K*s) := mul_le_mul_of_nonneg_left hKt (mul_nonneg hB₀.le (by linarith : 0 ≤ d'))
      _ ≤ (4*B*K)*(d*s) := by
        have h : d' ≤ 2*d := by linarith
        have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ B*(2*K*s) by positivity [sd_nonneg X X Y])
        nlinarith only [hh]
      _ ≤ (4*B*K)*(D*dist x y) := mul_le_mul_of_nonneg_left hst.1 (by positivity)
      _ = _ := by change _ = 4*B*D*K*_; ring

/-- A uniformly controlled lift on the half-space gives a global map after
compactification. At each end of the taper the two definitions agree locally
at the depth-dependent scale. -/
theorem transport_bl (H : ProdE m k → ProdE m k)
    (hH : MapsTo H (upper m k) (upper m k)) {e b K γ ρ : ℝ}
    (hD : ∀ x ∈ upper m k, sd x x (H x) ≤ e)
    (hclose : ∀ x ∈ upper m k, ∀ y ∈ upper m k, sd x x y < b →
      sd x x y ≤ K * sd x (H x) (H y) ∧ sd x (H x) (H y) ≤ K * sd x x y)
    (hEnd : EqOn H id (tubeEnds m k ρ))
    (hK : 1 ≤ K) (hγ : 0 < γ) (hγ' : γ ≤ 1/2) (hγρ : 3*γ ≤ ρ)
    (he : e ≤ 1/2) (he' : (4*(k:ℝ)+6)*e ≤ γ/4)
    (hb : (2*(k:ℝ)+4)*γ ≤ b) (hs : 2*K*((2*(k:ℝ)+4)*γ) ≤ 1/2) :
    BL (max 2 (4*(4*(k:ℝ)+6)*(2*(k:ℝ)+4)*K)) univ (transport H) := by
  let d : ProdE m k → ℝ := fun x => if x ∈ tapered then ballDepth x.1 else 0
  apply bl_of_relative_displacement d _ e γ _ hγ he'
  · intro x
    by_cases hx : x ∈ tapered
    · simpa only [d,if_pos hx] using (depth_pos hx.1).le
    · simp [d,hx]
  · intro x
    by_cases hx : x ∈ tapered
    · simpa only [d,if_pos hx] using transport_displacement H hH he hD hx
    · simp [d,hx,transport_outside H hx]
  · intro x y hxy
    by_cases hx : x ∈ tapered
    · rw [show d x = ballDepth x.1 by simp [d,hx]] at hxy
      by_cases hy : y ∈ tapered
      · exact transport_near_inside H hH hD hclose hK hγ hγ' he (by linarith) hb hs hx hy hxy
      · have h := transport_fixed H hx (hEnd (uncompactify_near_end hγ hγ' hγρ hx hy hxy))
        unfold Pair
        rw [h,transport_outside H hy]
        have h' : 1 ≤ 4*(4*(k:ℝ)+6)*(2*(k:ℝ)+4)*K := by
          have hk : 0 ≤ (k:ℝ) := by positivity
          nlinarith [mul_nonneg hk (sub_nonneg.mpr hK), mul_nonneg (sq_nonneg (k:ℝ)) (sub_nonneg.mpr hK)]
        exact ⟨le_mul_of_one_le_left dist_nonneg h',le_mul_of_one_le_left dist_nonneg h'⟩
    · rw [show d x = 0 by simp [d,hx],mul_zero] at hxy
      exact (hxy.not_ge dist_nonneg).elim

end BiLipschitzExtension
end
