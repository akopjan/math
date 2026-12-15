module

public import FlatDurer.Analysis.Frames

public section

/-!
# Analysis: first-order fields

Velocities `V_f`, affine fields `U_f`, edge fields `B(z,w)`, the vertex identity and the subtree
identity.
-/

namespace FlatDurer
namespace Analysis

open Complex

variable {hp : HParams} {t : ℝ} {par : ℕ → ℕ}

/-- Velocity of the point `p` of face `f`. -/
@[expose] noncomputable def Frames.V (F : Frames hp t par) (f : ℕ × ℕ × ℕ) (p : ℂ) : ℂ :=
  (F.X f p - p) / t

/-- Infinitesimal rotation of the frame of `f`. -/
@[expose] noncomputable def Frames.ω (F : Frames hp t par) (f : ℕ × ℕ × ℕ) : ℝ := (F.ρ f).im / t

/-- First-order field of face `f`: `½ (G·p) G + τ/t + ω I p`. -/
@[expose] noncomputable def Frames.U (F : Frames hp t par) (f : ℕ × ℕ × ℕ) (p : ℂ) : ℂ :=
  ((1 / 2 * cdot (hp.G f) p : ℝ) : ℂ) * hp.G f + F.τ f / t + ((F.ω f : ℝ) : ℂ) * I * p

/-- Rigid edge field of the directed edge `z → w`. -/
@[expose] noncomputable def Frames.B (F : Frames hp t par) (z w : ℕ) (p : ℂ) : ℂ :=
  (F.U (leftFace z w) (Pc z) - F.U (leftFace w z) (Pc z)) +
    ((F.ω (leftFace z w) - F.ω (leftFace w z) +
      1 / 2 * cdet (hp.G (leftFace w z)) (hp.G (leftFace z w)) : ℝ) : ℂ) * I * (p - Pc z)

/-- The subtree of `x`. -/
@[expose] def Sx (par : ℕ → ℕ) (x : ℕ) : Finset ℕ :=
  (Finset.range 71).filter (fun z => 3 ≤ z ∧ ancB par x z = true)

/-- If two gradients agree along `d`, `½(G_L·d)G_L − ½(G_R·d)G_R = ½ cdet(G_R,G_L) I d`. -/
theorem half_gamma (gL gR d : ℂ) (h : cdot gL d = cdot gR d) :
    ((1 / 2 * cdot gL d : ℝ) : ℂ) * gL - ((1 / 2 * cdot gR d : ℝ) : ℂ) * gR =
      ((1 / 2 * cdet gR gL : ℝ) : ℂ) * I * d := by
  simp only [cdot, cdet] at h ⊢
  apply Complex.ext <;> simp
  · linear_combination (1 / 2 * (gL.re + gR.re)) * h
  · linear_combination (1 / 2 * (gL.im + gR.im)) * h

/-- The field `U_f` is affine. -/
theorem Frames.U_sub (F : Frames hp t par) (f : ℕ × ℕ × ℕ) (p q : ℂ) :
    F.U f p - F.U f q = ((1 / 2 * cdot (hp.G f) (p - q) : ℝ) : ℂ) * hp.G f +
      ((F.ω f : ℝ) : ℂ) * I * (p - q) := by
  simp only [Frames.U, cdot_sub_right]; push_cast; ring

/-- Gradients of the two faces of an interior edge agree along it. -/
theorem cdot_G_edge {z w : ℕ} (hzw : tIntEdgeB z w = true) :
    cdot (hp.G (leftFace z w)) (Pc w - Pc z) = cdot (hp.G (leftFace w z)) (Pc w - Pc z) := by
  have E := edgeFacts_of_int hzw
  obtain ⟨a1, a2⟩ := tmem_of_hasDEdge E.dL
  obtain ⟨b2, b1⟩ := tmem_of_hasDEdge E.dR
  rw [hp.cdot_G E.memL a1 a2, hp.cdot_G E.memR b1 b2]

variable (F : Frames hp t par)

/-- (E): `|V_f − U_f| ≤ 2²⁰ t` on the unit disk. -/
theorem Frames.V_sub_U (ht0 : 0 < t) (ht : t ≤ (1 / 2) ^ 65536) {f : ℕ × ℕ × ℕ}
    (hf : f ∈ templateFaces) {p : ℂ} (hp1 : ‖p‖ ≤ 1) : ‖F.V f p - F.U f p‖ ≤ 2 ^ 20 * t := by
  set ρ := F.ρ f
  set G := hp.G f
  set k := flatK t G
  set γ := cdot G p
  have ht' : 0 ≤ t := ht0.le
  have htne : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have e : F.V f p - F.U f p =
      (((ρ.re - 1 : ℝ) : ℂ) * p + (ρ * (k : ℂ) - ((t / 2 : ℝ) : ℂ)) * (γ : ℂ) * G) / t := by
    simp only [Frames.V, Frames.U, Frames.X, Frames.ω, flat]
    rw [eq_div_iff htne]
    apply Complex.ext <;> simp [ρ, G, k, γ] <;> field_simp <;> ring
  rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, div_le_iff₀ ht0]
  have hρ := F.hρ f hf
  have hρ1 := F.hρ1 f hf
  have nρ : ‖ρ‖ = 1 := norm_eq_one_of_normSq hρ
  have hG := hp.norm_G_le hf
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
  have hn : normSq G ≤ 4 := by
    rw [← Complex.sq_norm]; nlinarith [norm_nonneg G]
  have hγ : |γ| ≤ 2 := by
    have := abs_cdot_le G p
    calc |γ| ≤ ‖G‖ * ‖p‖ := this
      _ ≤ 2 * 1 := by gcongr
      _ = 2 := by ring
  have hρk : ‖ρ * (k : ℂ) - ((t / 2 : ℝ) : ℂ)‖ ≤ 2 ^ 10 * t ^ 2 := by
    have e2 : ρ * (k : ℂ) - ((t / 2 : ℝ) : ℂ) = (ρ - 1) * (k : ℂ) + ((k - t / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [e2]
    calc _ ≤ ‖(ρ - 1) * (k : ℂ)‖ + ‖((k - t / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = ‖ρ - 1‖ * k + |k - t / 2| := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hk0]
      _ ≤ 2 ^ 10 * t * (t / 2) + t ^ 2 * 4 / 8 := by
          gcongr
          · exact hk2.trans (by gcongr)
      _ ≤ 2 ^ 10 * t ^ 2 := by nlinarith
  calc ‖((ρ.re - 1 : ℝ) : ℂ) * p + (ρ * (k : ℂ) - ((t / 2 : ℝ) : ℂ)) * (γ : ℂ) * G‖
      ≤ ‖((ρ.re - 1 : ℝ) : ℂ) * p‖ + ‖(ρ * (k : ℂ) - ((t / 2 : ℝ) : ℂ)) * (γ : ℂ) * G‖ :=
        norm_add_le _ _
    _ = |ρ.re - 1| * ‖p‖ + ‖ρ * (k : ℂ) - ((t / 2 : ℝ) : ℂ)‖ * |γ| * ‖G‖ := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
    _ ≤ ((2 ^ 10 * t) ^ 2 / 2) * 1 + 2 ^ 10 * t ^ 2 * 2 * 2 := by
        gcongr
        · exact hre.trans (by gcongr)
    _ ≤ 2 ^ 20 * t * t := by nlinarith

/-- `B(z,w)` agrees with `U_L − U_R` on the line of the edge. -/
theorem Frames.B_line {z w : ℕ} (hzw : tIntEdgeB z w = true) (l : ℝ) :
    F.B z w (Pc z + (l : ℂ) * (Pc w - Pc z)) =
      F.U (leftFace z w) (Pc z + (l : ℂ) * (Pc w - Pc z)) -
        F.U (leftFace w z) (Pc z + (l : ℂ) * (Pc w - Pc z)) := by
  have h1 := F.U_sub (leftFace z w) (Pc z + (l : ℂ) * (Pc w - Pc z)) (Pc z)
  have h2 := F.U_sub (leftFace w z) (Pc z + (l : ℂ) * (Pc w - Pc z)) (Pc z)
  have hg := half_gamma _ _ _ (cdot_G_edge (hp := hp) hzw)
  have e : Pc z + (l : ℂ) * (Pc w - Pc z) - Pc z = (l : ℂ) * (Pc w - Pc z) := by ring
  rw [e, cdot_smul_right] at h1 h2
  simp only [Frames.B, e]
  have : ((1 / 2 * (l * cdot (hp.G (leftFace z w)) (Pc w - Pc z)) : ℝ) : ℂ) * hp.G (leftFace z w) -
      ((1 / 2 * (l * cdot (hp.G (leftFace w z)) (Pc w - Pc z)) : ℝ) : ℂ) * hp.G (leftFace w z) =
      (l : ℂ) * (((1 / 2 * cdet (hp.G (leftFace w z)) (hp.G (leftFace z w)) : ℝ) : ℂ) * I *
        (Pc w - Pc z)) := by
    rw [← hg]; push_cast; ring
  push_cast at h1 h2 this ⊢
  linear_combination -h1 + h2 - this

theorem Frames.B_antisymm {z w : ℕ} (hzw : tIntEdgeB z w = true) (p : ℂ) :
    F.B w z p = - F.B z w p := by
  have hl := F.B_line hzw 1
  simp only [Complex.ofReal_one, one_mul, add_sub_cancel] at hl
  have hc : cdet (hp.G (leftFace z w)) (hp.G (leftFace w z)) =
      - cdet (hp.G (leftFace w z)) (hp.G (leftFace z w)) := cdet_swap _ _
  simp only [Frames.B] at hl ⊢
  rw [hc]
  push_cast at hl ⊢
  linear_combination hl

/-- The vertex identity. -/
theorem Frames.vertex_identity {z : ℕ} (hz : tInterior z) (p : ℂ) :
    ((nbrs z).map (fun w => F.B z w p)).sum =
      ((cH ^ 2 * (kappa z : ℝ) : ℝ) : ℂ) * I * (p - Pc z) := by
  obtain ⟨hz1, hz2⟩ := hz
  have hnd := nbrs_nodup z
  have sLR : ∀ {M : Type} [AddCommMonoid M] (Φ : ℕ × ℕ × ℕ → M),
      ∑ w ∈ (nbrs z).toFinset, Φ (leftFace z w) = ∑ w ∈ (nbrs z).toFinset, Φ (leftFace w z) := by
    intro M _ Φ
    rw [List.sum_toFinset _ hnd, List.sum_toFinset _ hnd]
    exact sum_left_eq_sum_right Φ hz1 hz2
  have hk := hp.kappa_sum hz1 hz2
  rw [← List.sum_toFinset _ hnd] at hk ⊢
  simp only [Frames.B]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Complex.ofReal_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sLR (fun f => F.U f (Pc z)), sLR (fun f => F.ω f), ← Finset.mul_sum, hk]
  push_cast; ring

/-- Hinge edge fields are small. -/
theorem Frames.hinge_B (ht0 : 0 < t) (ht : t ≤ (1 / 2) ^ 65536) {z w : ℕ}
    (hzw : tIntEdgeB z w = true) (hnp : ¬ IsParentEdge par z w) {p : ℂ} (hp1 : ‖p‖ ≤ 1) :
    ‖F.B z w p‖ ≤ 2 ^ 140 * t := by
  have E := edgeFacts_of_int hzw
  have hzw' : tEdgeB z w = true := by
    simp only [tIntEdgeB, Bool.and_eq_true] at hzw; exact hzw.1
  obtain ⟨hz71, hw71, -⟩ := tEdgeB_lt hzw'
  obtain ⟨hXz, hXw⟩ := F.hinge z w hzw hnp
  have hV : ∀ q, F.X (leftFace z w) q = F.X (leftFace w z) q →
      F.V (leftFace z w) q = F.V (leftFace w z) q := by
    intro q h; simp only [Frames.V, h]
  have hUU : ∀ q, ‖q‖ ≤ 1 → F.X (leftFace z w) q = F.X (leftFace w z) q →
      ‖F.U (leftFace z w) q - F.U (leftFace w z) q‖ ≤ 2 ^ 21 * t := by
    intro q hq h
    have a1 := F.V_sub_U ht0 ht E.memL hq
    have a2 := F.V_sub_U ht0 ht E.memR hq
    rw [hV q h] at a1
    calc _ = ‖(F.V (leftFace w z) q - F.U (leftFace w z) q) -
          (F.V (leftFace w z) q - F.U (leftFace z w) q)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
      _ ≤ 2 ^ 20 * t + 2 ^ 20 * t := add_le_add a2 a1
      _ = 2 ^ 21 * t := by ring
  set c : ℝ := F.ω (leftFace z w) - F.ω (leftFace w z) +
    1 / 2 * cdet (hp.G (leftFace w z)) (hp.G (leftFace z w))
  have hB : ∀ q, F.B z w q = (F.U (leftFace z w) (Pc z) - F.U (leftFace w z) (Pc z)) +
      (c : ℂ) * I * (q - Pc z) := fun q => rfl
  have h1 := hUU (Pc z) (norm_Pc_le hz71) hXz
  have h2 := hUU (Pc w) (norm_Pc_le hw71) hXw
  have hl := F.B_line hzw 1
  simp only [Complex.ofReal_one, one_mul, add_sub_cancel] at hl
  rw [← hl, hB] at h2
  -- |c| |d| ≤ 2²² t
  have hcd : |c| * ‖Pc w - Pc z‖ ≤ 2 ^ 22 * t := by
    have : (c : ℂ) * I * (Pc w - Pc z) = (F.U (leftFace z w) (Pc z) - F.U (leftFace w z) (Pc z) +
        (c : ℂ) * I * (Pc w - Pc z)) - (F.U (leftFace z w) (Pc z) - F.U (leftFace w z) (Pc z)) := by
      ring
    have e : ‖(c : ℂ) * I * (Pc w - Pc z)‖ = |c| * ‖Pc w - Pc z‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [← e, this]
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ 2 ^ 21 * t + 2 ^ 21 * t := add_le_add h2 h1
      _ = 2 ^ 22 * t := by ring
  have hd : (1 / 2 : ℝ) ^ 116 ≤ ‖Pc w - Pc z‖ := by
    have h := normSq_edge_ge (by rw [tIntEdgeB_comm]; exact hzw : tIntEdgeB w z = true)
    rw [Complex.norm_def]
    calc (1 / 2 : ℝ) ^ 116 = Real.sqrt (((1 / 2 : ℝ) ^ 116) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by rw [← pow_mul]; exact h)
  have hc : |c| ≤ 2 ^ 138 * t := by
    have h3 : |c| * (1 / 2 : ℝ) ^ 116 ≤ 2 ^ 22 * t :=
      le_trans (mul_le_mul_of_nonneg_left hd (abs_nonneg c)) hcd
    have h4 : (2 : ℝ) ^ 138 = 2 ^ 22 * 2 ^ 116 := by norm_num
    have h5 : (1 / 2 : ℝ) ^ 116 * 2 ^ 116 = 1 := by norm_num
    nlinarith [abs_nonneg c]
  have hpz : ‖p - Pc z‖ ≤ 2 := by
    calc _ ≤ ‖p‖ + ‖Pc z‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add hp1 (norm_Pc_le hz71)
      _ = 2 := by ring
  rw [hB]
  calc _ ≤ ‖F.U (leftFace z w) (Pc z) - F.U (leftFace w z) (Pc z)‖ + ‖(c : ℂ) * I * (p - Pc z)‖ :=
        norm_add_le _ _
    _ = ‖F.U (leftFace z w) (Pc z) - F.U (leftFace w z) (Pc z)‖ + |c| * ‖p - Pc z‖ := by
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 2 ^ 21 * t + 2 ^ 138 * t * 2 := by gcongr
    _ ≤ 2 ^ 140 * t := by nlinarith

/-- A vertex is not an ancestor of its parent. -/
theorem ancB_par_false (hpar : IsRimForest par) {x : ℕ} (hx : tInterior x) :
    ancB par x (par x) = false := by
  obtain ⟨hpar1, ht, hht⟩ := hpar
  have key : ∀ n y, y < 71 → ht ((pstep par)^[n] y) ≤ ht y := by
    intro n
    induction n with
    | zero => intro y _; simp
    | succ n ih =>
      intro y hy
      rw [Function.iterate_succ_apply]
      unfold pstep
      split_ifs with h
      · exact ih y hy
      · have hi : tInterior y := ⟨by omega, hy⟩
        exact (ih _ (hpar1 y hi).2).trans (hht y hi).le
  rw [Bool.eq_false_iff]
  intro h
  simp only [ancB, List.any_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨n, -, hn⟩ := h
  have := key n (par x) (hpar1 x hx).2
  rw [hn] at this
  have := hht x hx
  omega

/-- (S): the subtree identity. -/
theorem Frames.subtree (ht0 : 0 < t) (ht : t ≤ (1 / 2) ^ 65536) (hpar : IsRimForest par)
    {x : ℕ} (hx : tInterior x) {p : ℂ} (hp1 : ‖p‖ ≤ 1) :
    ‖F.B x (par x) p - ((cH ^ 2 : ℝ) : ℂ) * I *
      ∑ z ∈ Sx par x, ((kappa z : ℝ) : ℂ) * (p - Pc z)‖ ≤ 2 ^ 153 * t := by
  set S := Sx par x with hS
  have memS : ∀ z, z ∈ S ↔ z < 71 ∧ 3 ≤ z ∧ ancB par x z = true := by
    intro z; simp [S, Sx]
  let g : ℕ → ℕ → ℂ := fun z w => if tEdgeB z w = true then F.B z w p else 0
  -- vertex identities
  have hvert : ∀ z ∈ S, ∑ w ∈ Finset.range 71, g z w =
      ((cH ^ 2 * (kappa z : ℝ) : ℝ) : ℂ) * I * (p - Pc z) := by
    intro z hz
    obtain ⟨hz71, hz3, -⟩ := (memS z).mp hz
    have e : (nbrs z).toFinset = (Finset.range 71).filter (fun w => tEdgeB z w = true) := by
      ext w; simp [nbrs]
    rw [← F.vertex_identity ⟨hz3, hz71⟩ p, ← List.sum_toFinset _ (nbrs_nodup z), e,
      Finset.sum_filter]
  -- inner pairs cancel
  have hinner : ∑ z ∈ S, ∑ w ∈ S, g z w = 0 := by
    have hanti : ∀ z ∈ S, ∀ w ∈ S, g w z = - g z w := by
      intro z hz w _
      obtain ⟨-, hz3, -⟩ := (memS z).mp hz
      simp only [g, tEdgeB_comm w z]
      split_ifs with h
      · exact F.B_antisymm (tIntEdgeB_of_interior hz3 h) p
      · simp
    have h2 : ∑ z ∈ S, ∑ w ∈ S, g z w = - ∑ z ∈ S, ∑ w ∈ S, g z w := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro w hw
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro z hz
      exact hanti w hw z hz
    have : (2 : ℂ) * ∑ z ∈ S, ∑ w ∈ S, g z w = 0 := by linear_combination h2
    simpa using this
  have hSsub : S ⊆ Finset.range 71 := by
    intro z hz; exact Finset.mem_range.mpr ((memS z).mp hz).1
  have htot : ∑ z ∈ S, ∑ w ∈ Finset.range 71, g z w =
      ∑ q ∈ S ×ˢ (Finset.range 71 \ S), g q.1 q.2 := by
    rw [Finset.sum_product]
    have : ∀ z ∈ S, ∑ w ∈ Finset.range 71, g z w =
        ∑ w ∈ Finset.range 71 \ S, g z w + ∑ w ∈ S, g z w := by
      intro z _; rw [Finset.sum_sdiff hSsub]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, hinner, add_zero]
  -- the cut edge
  have hpar1 := hpar.1
  have hxS : x ∈ S := (memS x).mpr ⟨hx.2, hx.1, ancB_self par x⟩
  have hpx : par x ∉ S := by
    intro h; have := ((memS _).mp h).2.2
    rw [ancB_par_false hpar hx] at this; exact absurd this (by simp)
  have hq0 : (x, par x) ∈ S ×ˢ (Finset.range 71 \ S) := by
    simp only [Finset.mem_product, Finset.mem_sdiff, Finset.mem_range]
    exact ⟨hxS, (hpar1 x hx).2, hpx⟩
  have hgx : g x (par x) = F.B x (par x) p := by simp [g, (hpar1 x hx).1]
  rw [← Finset.add_sum_erase _ _ hq0, hgx] at htot
  -- the other boundary pairs are hinges
  have hother : ∀ q ∈ (S ×ˢ (Finset.range 71 \ S)).erase (x, par x), ‖g q.1 q.2‖ ≤ 2 ^ 140 * t := by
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
  have hcard : ((S ×ˢ (Finset.range 71 \ S)).erase (x, par x)).card ≤ 2 ^ 13 := by
    calc _ ≤ (S ×ˢ (Finset.range 71 \ S)).card := Finset.card_erase_le
      _ = S.card * (Finset.range 71 \ S).card := Finset.card_product _ _
      _ ≤ 71 * 71 := by
          gcongr
          · exact (Finset.card_le_card hSsub).trans (by simp)
          · exact (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
      _ ≤ 2 ^ 13 := by norm_num
  have hmain : ((cH ^ 2 : ℝ) : ℂ) * I * ∑ z ∈ S, ((kappa z : ℝ) : ℂ) * (p - Pc z) =
      ∑ z ∈ S, ∑ w ∈ Finset.range 71, g z w := by
    rw [Finset.sum_congr rfl hvert, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro z _; push_cast; ring
  rw [hmain, htot]
  calc _ = ‖∑ q ∈ (S ×ˢ (Finset.range 71 \ S)).erase (x, par x), g q.1 q.2‖ := by
        rw [norm_sub_rev]; ring_nf
    _ ≤ ∑ q ∈ (S ×ˢ (Finset.range 71 \ S)).erase (x, par x), ‖g q.1 q.2‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ (S ×ˢ (Finset.range 71 \ S)).erase (x, par x), (2 ^ 140 * t : ℝ) :=
        Finset.sum_le_sum hother
    _ = ((S ×ˢ (Finset.range 71 \ S)).erase (x, par x)).card * (2 ^ 140 * t) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ 13 * (2 ^ 140 * t) := by
        gcongr
        exact_mod_cast hcard
    _ = 2 ^ 153 * t := by ring

end Analysis
end FlatDurer
