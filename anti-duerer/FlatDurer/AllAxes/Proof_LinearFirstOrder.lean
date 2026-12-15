module

public import FlatDurer.AllAxes.Proof_LinearFrames

public section

/-!
# Robust analysis: first-order fields of a general surface (generalizes `Analysis/FirstOrder.lean`)
-/

namespace FlatDurer
namespace AllAxes
namespace Lin

open Analysis Complex

variable {S : Surf} {t : ℝ} {par : ℕ → ℕ}

/-- Velocity of the point `p` of face `f`. -/
@[expose] noncomputable def GFrames.V (F : GFrames S t par) (f : ℕ × ℕ × ℕ) (p : ℂ) : ℂ :=
  (F.X f p - p) / t

/-- Infinitesimal rotation of the frame of `f`. -/
@[expose] noncomputable def GFrames.ω (F : GFrames S t par) (f : ℕ × ℕ × ℕ) : ℝ := (F.ρ f).im / t

/-- First-order field of face `f`: `½ (G·p) G + τ/t + ω I p`. -/
@[expose] noncomputable def GFrames.U (F : GFrames S t par) (f : ℕ × ℕ × ℕ) (p : ℂ) : ℂ :=
  ((1 / 2 * cdot (S.G f) p : ℝ) : ℂ) * S.G f + F.τ f / t + ((F.ω f : ℝ) : ℂ) * I * p

/-- Rigid edge field of the directed edge `z → w`. -/
@[expose] noncomputable def GFrames.B (F : GFrames S t par) (z w : ℕ) (p : ℂ) : ℂ :=
  (F.U (leftFace z w) (S.P z) - F.U (leftFace w z) (S.P z)) +
    ((F.ω (leftFace z w) - F.ω (leftFace w z) +
      1 / 2 * cdet (S.G (leftFace w z)) (S.G (leftFace z w)) : ℝ) : ℂ) * I * (p - S.P z)

/-- The field `U_f` is affine. -/
theorem GFrames.U_sub (F : GFrames S t par) (f : ℕ × ℕ × ℕ) (p q : ℂ) :
    F.U f p - F.U f q = ((1 / 2 * cdot (S.G f) (p - q) : ℝ) : ℂ) * S.G f +
      ((F.ω f : ℝ) : ℂ) * I * (p - q) := by
  simp only [GFrames.U, cdot_sub_right]; push_cast; ring

/-- Gradients of the two faces of an interior edge agree along it. -/
theorem cdot_G_edge {z w : ℕ} (hzw : tIntEdgeB z w = true) :
    cdot (S.G (leftFace z w)) (S.P w - S.P z) = cdot (S.G (leftFace w z)) (S.P w - S.P z) := by
  have E := edgeFacts_of_int hzw
  obtain ⟨a1, a2⟩ := tmem_of_hasDEdge E.dL
  obtain ⟨b2, b1⟩ := tmem_of_hasDEdge E.dR
  rw [S.hgrad _ E.memL _ _ a1 a2, S.hgrad _ E.memR _ _ b1 b2]

variable (F : GFrames S t par)

/-- (E): `|V_f − U_f| ≤ 2²⁰ t` on the unit disk. -/
theorem GFrames.V_sub_U (ht0 : 0 < t) (ht : t ≤ (1 / 2) ^ 65536) {f : ℕ × ℕ × ℕ}
    (hf : f ∈ templateFaces) {p : ℂ} (hp1 : ‖p‖ ≤ 2) : ‖F.V f p - F.U f p‖ ≤ 2 ^ 27 * t := by
  set ρ := F.ρ f
  set G := S.G f
  set k := flatK t G
  set γ := cdot G p
  have ht' : 0 ≤ t := ht0.le
  have htne : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have e : F.V f p - F.U f p =
      (((ρ.re - 1 : ℝ) : ℂ) * p + (ρ * (k : ℂ) - ((t / 2 : ℝ) : ℂ)) * (γ : ℂ) * G) / t := by
    simp only [GFrames.V, GFrames.U, GFrames.X, GFrames.ω, flat]
    rw [eq_div_iff htne]
    apply Complex.ext <;> simp [ρ, G, k, γ] <;> field_simp <;> ring
  rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, div_le_iff₀ ht0]
  have hρ := F.hρ f hf
  have hρ1 := F.hρ1 f hf
  have nρ : ‖ρ‖ = 1 := norm_eq_one_of_normSq hρ
  have hG := S.hG _ hf
  -- 1 - Re ρ = |ρ - 1|² / 2
  have hre : |ρ.re - 1| ≤ ‖ρ - 1‖ ^ 2 / 2 := by
    have : ‖ρ - 1‖ ^ 2 = 2 - 2 * ρ.re := by
      rw [Complex.sq_norm, normSq_apply]; rw [normSq_apply] at hρ; simp; nlinarith
    rw [this]
    have : ρ.re ≤ 1 := by
      have := Complex.re_le_norm ρ; linarith
    rw [abs_of_nonpos (by linarith)]; linarith
  have hk0 := flatK_nonneg ht' G
  have hk1 := flatK_le ht' G
  have hk2 := abs_flatK_sub_le ht' G
  have hn : normSq G ≤ 36 := by
    rw [← Complex.sq_norm]; nlinarith [norm_nonneg G]
  have hγ : |γ| ≤ 12 := by
    have := abs_cdot_le G p
    calc |γ| ≤ ‖G‖ * ‖p‖ := this
      _ ≤ 6 * 2 := by gcongr
      _ = 12 := by ring
  have hρk : ‖ρ * (k : ℂ) - ((t / 2 : ℝ) : ℂ)‖ ≤ 2 ^ 13 * t ^ 2 := by
    have e2 : ρ * (k : ℂ) - ((t / 2 : ℝ) : ℂ) = (ρ - 1) * (k : ℂ) + ((k - t / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [e2]
    calc _ ≤ ‖(ρ - 1) * (k : ℂ)‖ + ‖((k - t / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = ‖ρ - 1‖ * k + |k - t / 2| := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hk0]
      _ ≤ 2 ^ 13 * t * (t / 2) + t ^ 2 * 36 / 8 := by
          gcongr
          · exact hk2.trans (by gcongr)
      _ ≤ 2 ^ 13 * t ^ 2 := by nlinarith
  calc ‖((ρ.re - 1 : ℝ) : ℂ) * p + (ρ * (k : ℂ) - ((t / 2 : ℝ) : ℂ)) * (γ : ℂ) * G‖
      ≤ ‖((ρ.re - 1 : ℝ) : ℂ) * p‖ + ‖(ρ * (k : ℂ) - ((t / 2 : ℝ) : ℂ)) * (γ : ℂ) * G‖ :=
        norm_add_le _ _
    _ = |ρ.re - 1| * ‖p‖ + ‖ρ * (k : ℂ) - ((t / 2 : ℝ) : ℂ)‖ * |γ| * ‖G‖ := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
    _ ≤ ((2 ^ 13 * t) ^ 2 / 2) * 2 + 2 ^ 13 * t ^ 2 * 12 * 6 := by
        gcongr
        · exact hre.trans (by gcongr)
    _ ≤ 2 ^ 27 * t * t := by nlinarith

/-- `B(z,w)` agrees with `U_L − U_R` on the line of the edge. -/
theorem GFrames.B_line {z w : ℕ} (hzw : tIntEdgeB z w = true) (l : ℝ) :
    F.B z w (S.P z + (l : ℂ) * (S.P w - S.P z)) =
      F.U (leftFace z w) (S.P z + (l : ℂ) * (S.P w - S.P z)) -
        F.U (leftFace w z) (S.P z + (l : ℂ) * (S.P w - S.P z)) := by
  have h1 := F.U_sub (leftFace z w) (S.P z + (l : ℂ) * (S.P w - S.P z)) (S.P z)
  have h2 := F.U_sub (leftFace w z) (S.P z + (l : ℂ) * (S.P w - S.P z)) (S.P z)
  have hg := half_gamma _ _ _ (cdot_G_edge (S := S) hzw)
  have e : S.P z + (l : ℂ) * (S.P w - S.P z) - S.P z = (l : ℂ) * (S.P w - S.P z) := by ring
  rw [e, cdot_smul_right] at h1 h2
  simp only [GFrames.B, e]
  have : ((1 / 2 * (l * cdot (S.G (leftFace z w)) (S.P w - S.P z)) : ℝ) : ℂ) * S.G (leftFace z w) -
      ((1 / 2 * (l * cdot (S.G (leftFace w z)) (S.P w - S.P z)) : ℝ) : ℂ) * S.G (leftFace w z) =
      (l : ℂ) * (((1 / 2 * cdet (S.G (leftFace w z)) (S.G (leftFace z w)) : ℝ) : ℂ) * I *
        (S.P w - S.P z)) := by
    rw [← hg]; push_cast; ring
  push_cast at h1 h2 this ⊢
  linear_combination -h1 + h2 - this

theorem GFrames.B_antisymm {z w : ℕ} (hzw : tIntEdgeB z w = true) (p : ℂ) :
    F.B w z p = - F.B z w p := by
  have hl := F.B_line hzw 1
  simp only [Complex.ofReal_one, one_mul, add_sub_cancel] at hl
  have hc : cdet (S.G (leftFace z w)) (S.G (leftFace w z)) =
      - cdet (S.G (leftFace w z)) (S.G (leftFace z w)) := cdet_swap _ _
  simp only [GFrames.B] at hl ⊢
  rw [hc]
  push_cast at hl ⊢
  linear_combination hl

/-- The vertex identity. -/
theorem GFrames.vertex_identity {z : ℕ} (hz : tInterior z) (p : ℂ) :
    ((nbrs z).map (fun w => F.B z w p)).sum =
      ((S.kap z : ℝ) : ℂ) * I * (p - S.P z) := by
  obtain ⟨hz1, hz2⟩ := hz
  have hnd := nbrs_nodup z
  have sLR : ∀ {M : Type} [AddCommMonoid M] (Φ : ℕ × ℕ × ℕ → M),
      ∑ w ∈ (nbrs z).toFinset, Φ (leftFace z w) = ∑ w ∈ (nbrs z).toFinset, Φ (leftFace w z) := by
    intro M _ Φ
    rw [List.sum_toFinset _ hnd, List.sum_toFinset _ hnd]
    exact sum_left_eq_sum_right Φ hz1 hz2
  have hk : ∑ w ∈ (nbrs z).toFinset, 1 / 2 * cdet (S.G (leftFace w z)) (S.G (leftFace z w)) =
      S.kap z := by
    rw [← Finset.mul_sum, List.sum_toFinset _ hnd]; rfl
  rw [← List.sum_toFinset _ hnd]
  simp only [GFrames.B]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Complex.ofReal_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sLR (fun f => F.U f (S.P z)), sLR (fun f => F.ω f), hk]
  push_cast; ring

/-- Hinge edge fields are small. -/
theorem GFrames.hinge_B (ht0 : 0 < t) (ht : t ≤ (1 / 2) ^ 65536) {z w : ℕ}
    (hzw : tIntEdgeB z w = true) (hnp : ¬ IsParentEdge par z w) {p : ℂ} (hp1 : ‖p‖ ≤ 2) :
    ‖F.B z w p‖ ≤ 2 ^ 152 * t := by
  have E := edgeFacts_of_int hzw
  have hzw' : tEdgeB z w = true := by
    simp only [tIntEdgeB, Bool.and_eq_true] at hzw; exact hzw.1
  obtain ⟨hz71, hw71, -⟩ := tEdgeB_lt hzw'
  obtain ⟨hXz, hXw⟩ := F.hinge z w hzw hnp
  have hV : ∀ q, F.X (leftFace z w) q = F.X (leftFace w z) q →
      F.V (leftFace z w) q = F.V (leftFace w z) q := by
    intro q h; simp only [GFrames.V, h]
  have hUU : ∀ q, ‖q‖ ≤ 2 → F.X (leftFace z w) q = F.X (leftFace w z) q →
      ‖F.U (leftFace z w) q - F.U (leftFace w z) q‖ ≤ 2 ^ 28 * t := by
    intro q hq h
    have a1 := F.V_sub_U ht0 ht E.memL hq
    have a2 := F.V_sub_U ht0 ht E.memR hq
    rw [hV q h] at a1
    calc _ = ‖(F.V (leftFace w z) q - F.U (leftFace w z) q) -
          (F.V (leftFace w z) q - F.U (leftFace z w) q)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
      _ ≤ 2 ^ 27 * t + 2 ^ 27 * t := add_le_add a2 a1
      _ = 2 ^ 28 * t := by ring
  set c : ℝ := F.ω (leftFace z w) - F.ω (leftFace w z) +
    1 / 2 * cdet (S.G (leftFace w z)) (S.G (leftFace z w))
  have hB : ∀ q, F.B z w q = (F.U (leftFace z w) (S.P z) - F.U (leftFace w z) (S.P z)) +
      (c : ℂ) * I * (q - S.P z) := fun q => rfl
  have h1 := hUU (S.P z) (S.hP z hz71) hXz
  have h2 := hUU (S.P w) (S.hP w hw71) hXw
  have hl := F.B_line hzw 1
  simp only [Complex.ofReal_one, one_mul, add_sub_cancel] at hl
  rw [← hl, hB] at h2
  -- |c| |d| ≤ 2²² t
  have hcd : |c| * ‖S.P w - S.P z‖ ≤ 2 ^ 29 * t := by
    have : (c : ℂ) * I * (S.P w - S.P z) = (F.U (leftFace z w) (S.P z) - F.U (leftFace w z) (S.P z) +
        (c : ℂ) * I * (S.P w - S.P z)) - (F.U (leftFace z w) (S.P z) - F.U (leftFace w z) (S.P z)) := by
      ring
    have e : ‖(c : ℂ) * I * (S.P w - S.P z)‖ = |c| * ‖S.P w - S.P z‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [← e, this]
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ 2 ^ 28 * t + 2 ^ 28 * t := add_le_add h2 h1
      _ = 2 ^ 29 * t := by ring
  have hd : (1 / 2 : ℝ) ^ 120 ≤ ‖S.P w - S.P z‖ := by
    have h := S.hedge w z (by rw [tIntEdgeB_comm]; exact hzw : tIntEdgeB w z = true)
    rw [Complex.norm_def]
    calc (1 / 2 : ℝ) ^ 120 = Real.sqrt (((1 / 2 : ℝ) ^ 120) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by rw [← pow_mul]; exact h)
  have hc : |c| ≤ 2 ^ 149 * t := by
    have h3 : |c| * (1 / 2 : ℝ) ^ 120 ≤ 2 ^ 29 * t :=
      le_trans (mul_le_mul_of_nonneg_left hd (abs_nonneg c)) hcd
    have h4 : (2 : ℝ) ^ 149 = 2 ^ 29 * 2 ^ 120 := by norm_num
    have h5 : (1 / 2 : ℝ) ^ 120 * 2 ^ 120 = 1 := by norm_num
    nlinarith [abs_nonneg c]
  have hpz : ‖p - S.P z‖ ≤ 4 := by
    calc _ ≤ ‖p‖ + ‖S.P z‖ := norm_sub_le _ _
      _ ≤ 2 + 2 := add_le_add hp1 (S.hP z hz71)
      _ = 4 := by ring
  rw [hB]
  calc _ ≤ ‖F.U (leftFace z w) (S.P z) - F.U (leftFace w z) (S.P z)‖ + ‖(c : ℂ) * I * (p - S.P z)‖ :=
        norm_add_le _ _
    _ = ‖F.U (leftFace z w) (S.P z) - F.U (leftFace w z) (S.P z)‖ + |c| * ‖p - S.P z‖ := by
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 2 ^ 28 * t + 2 ^ 149 * t * 4 := by gcongr
    _ ≤ 2 ^ 152 * t := by nlinarith

/-- (T): the subtree identity. -/
theorem GFrames.subtree (ht0 : 0 < t) (ht : t ≤ (1 / 2) ^ 65536) (hpar : IsRimForest par)
    {x : ℕ} (hx : tInterior x) {p : ℂ} (hp1 : ‖p‖ ≤ 2) :
    ‖F.B x (par x) p - I *
      ∑ z ∈ Sx par x, ((S.kap z : ℝ) : ℂ) * (p - S.P z)‖ ≤ 2 ^ 165 * t := by
  set T := Sx par x with hT
  have memS : ∀ z, z ∈ T ↔ z < 71 ∧ 3 ≤ z ∧ ancB par x z = true := by
    intro z; simp [T, Sx]
  let g : ℕ → ℕ → ℂ := fun z w => if tEdgeB z w = true then F.B z w p else 0
  -- vertex identities
  have hvert : ∀ z ∈ T, ∑ w ∈ Finset.range 71, g z w =
      ((S.kap z : ℝ) : ℂ) * I * (p - S.P z) := by
    intro z hz
    obtain ⟨hz71, hz3, -⟩ := (memS z).mp hz
    have e : (nbrs z).toFinset = (Finset.range 71).filter (fun w => tEdgeB z w = true) := by
      ext w; simp [nbrs]
    rw [← F.vertex_identity ⟨hz3, hz71⟩ p, ← List.sum_toFinset _ (nbrs_nodup z), e,
      Finset.sum_filter]
  -- inner pairs cancel
  have hinner : ∑ z ∈ T, ∑ w ∈ T, g z w = 0 := by
    have hanti : ∀ z ∈ T, ∀ w ∈ T, g w z = - g z w := by
      intro z hz w _
      obtain ⟨-, hz3, -⟩ := (memS z).mp hz
      simp only [g, tEdgeB_comm w z]
      split_ifs with h
      · exact F.B_antisymm (tIntEdgeB_of_interior hz3 h) p
      · simp
    have h2 : ∑ z ∈ T, ∑ w ∈ T, g z w = - ∑ z ∈ T, ∑ w ∈ T, g z w := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro w hw
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro z hz
      exact hanti w hw z hz
    have : (2 : ℂ) * ∑ z ∈ T, ∑ w ∈ T, g z w = 0 := by linear_combination h2
    simpa using this
  have hSsub : T ⊆ Finset.range 71 := by
    intro z hz; exact Finset.mem_range.mpr ((memS z).mp hz).1
  have htot : ∑ z ∈ T, ∑ w ∈ Finset.range 71, g z w =
      ∑ q ∈ T ×ˢ (Finset.range 71 \ T), g q.1 q.2 := by
    rw [Finset.sum_product]
    have : ∀ z ∈ T, ∑ w ∈ Finset.range 71, g z w =
        ∑ w ∈ Finset.range 71 \ T, g z w + ∑ w ∈ T, g z w := by
      intro z _; rw [Finset.sum_sdiff hSsub]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, hinner, add_zero]
  -- the cut edge
  have hpar1 := hpar.1
  have hxS : x ∈ T := (memS x).mpr ⟨hx.2, hx.1, ancB_self par x⟩
  have hpx : par x ∉ T := by
    intro h; have := ((memS _).mp h).2.2
    rw [ancB_par_false hpar hx] at this; exact absurd this (by simp)
  have hq0 : (x, par x) ∈ T ×ˢ (Finset.range 71 \ T) := by
    simp only [Finset.mem_product, Finset.mem_sdiff, Finset.mem_range]
    exact ⟨hxS, (hpar1 x hx).2, hpx⟩
  have hgx : g x (par x) = F.B x (par x) p := by simp [g, (hpar1 x hx).1]
  rw [← Finset.add_sum_erase _ _ hq0, hgx] at htot
  -- the other boundary pairs are hinges
  have hother : ∀ q ∈ (T ×ˢ (Finset.range 71 \ T)).erase (x, par x), ‖g q.1 q.2‖ ≤ 2 ^ 152 * t := by
    rintro ⟨z, w⟩ hq
    simp only [Finset.mem_erase, Finset.mem_product, Finset.mem_sdiff, Finset.mem_range, ne_eq,
      Prod.mk.injEq] at hq
    obtain ⟨hne, hz, hw71, hwS⟩ := hq
    obtain ⟨hz71, hz3, hanc⟩ := (memS z).mp hz
    simp only [g]
    split_ifs with he
    · apply F.hinge_B ht0 ht (tIntEdgeB_of_interior hz3 he) _ hp1
      rintro (⟨hzi, hzw⟩ | ⟨hwi, hwz⟩)
      · by_cases hzx : z = x
        · subst hzx; exact hne ⟨rfl, hzw.symm⟩
        · have h1 := ancB_parent par hzi hzx hanc
          rw [hzw] at h1
          by_cases hw3 : 3 ≤ w
          · exact hwS ((memS w).mpr ⟨hw71, hw3, h1⟩)
          · have := ancB_rim par (by omega) h1; have := hx.1; omega
      · rw [← hwz] at hanc
        exact hwS ((memS w).mpr ⟨hw71, hwi.1, ancB_child par hpar hx hwi hanc⟩)
    · simp; positivity
  have hcard : ((T ×ˢ (Finset.range 71 \ T)).erase (x, par x)).card ≤ 2 ^ 13 := by
    calc _ ≤ (T ×ˢ (Finset.range 71 \ T)).card := Finset.card_erase_le
      _ = T.card * (Finset.range 71 \ T).card := Finset.card_product _ _
      _ ≤ 71 * 71 := by
          gcongr
          · exact (Finset.card_le_card hSsub).trans (by simp)
          · exact (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
      _ ≤ 2 ^ 13 := by norm_num
  have hmain : I * ∑ z ∈ T, ((S.kap z : ℝ) : ℂ) * (p - S.P z) =
      ∑ z ∈ T, ∑ w ∈ Finset.range 71, g z w := by
    rw [Finset.sum_congr rfl hvert, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro z _; push_cast; ring
  rw [hmain, htot]
  calc _ = ‖∑ q ∈ (T ×ˢ (Finset.range 71 \ T)).erase (x, par x), g q.1 q.2‖ := by
        rw [norm_sub_rev]; ring_nf
    _ ≤ ∑ q ∈ (T ×ˢ (Finset.range 71 \ T)).erase (x, par x), ‖g q.1 q.2‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ (T ×ˢ (Finset.range 71 \ T)).erase (x, par x), (2 ^ 152 * t : ℝ) :=
        Finset.sum_le_sum hother
    _ = ((T ×ˢ (Finset.range 71 \ T)).erase (x, par x)).card * (2 ^ 152 * t) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ 13 * (2 ^ 152 * t) := by
        gcongr
        exact_mod_cast hcard
    _ = 2 ^ 165 * t := by ring

end Lin
end AllAxes
end FlatDurer
