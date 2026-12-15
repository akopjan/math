module

public import FlatDurer.AllAxes.Proof_LinearFirstOrder

public section

/-!
# Robust analysis: the edge witness for a general surface (generalizes `Analysis/Witness.lean`)
-/

namespace FlatDurer
namespace AllAxes
namespace Lin

open Analysis Complex

variable {S : Surf} {t : ℝ} {par : ℕ → ℕ}

theorem norm_flat_le6 {t : ℝ} (ht : 0 ≤ t) {G : ℂ} (hG : ‖G‖ ≤ 6) (δ : ℂ) :
    ‖flat t G δ‖ ≤ (1 + 18 * t) * ‖δ‖ := by
  have h := norm_flat_sub_le ht G δ
  have h2 : t / 2 * ‖G‖ ^ 2 * ‖δ‖ ≤ 18 * t * ‖δ‖ := by
    have : ‖G‖ ^ 2 ≤ 36 := by nlinarith [norm_nonneg G]
    calc t / 2 * ‖G‖ ^ 2 * ‖δ‖ ≤ t / 2 * 36 * ‖δ‖ := by gcongr
      _ = 18 * t * ‖δ‖ := by ring
  calc ‖flat t G δ‖ = ‖(flat t G δ - δ) + δ‖ := by ring_nf
    _ ≤ ‖flat t G δ - δ‖ + ‖δ‖ := norm_add_le _ _
    _ ≤ 18 * t * ‖δ‖ + ‖δ‖ := by linarith
    _ = (1 + 18 * t) * ‖δ‖ := by ring

theorem Surf.norm_P_sub_le (S : Surf) {i j : ℕ} (hi : i < 71) (hj : j < 71) :
    ‖S.P i - S.P j‖ ≤ 4 := by
  calc _ ≤ ‖S.P i‖ + ‖S.P j‖ := norm_sub_le _ _
    _ ≤ 2 + 2 := add_le_add (S.hP i hi) (S.hP j hj)
    _ = 4 := by ring

/-- Curvatures of a surface are bounded. -/
theorem Surf.abs_kap_le (S : Surf) {z : ℕ} (hz : 3 ≤ z) : |S.kap z| ≤ 2 ^ 11 := by
  unfold Surf.kap
  have hnd := nbrs_nodup z
  rw [← List.sum_toFinset _ hnd, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hb : ∀ w ∈ (nbrs z).toFinset,
      |cdet (S.G (leftFace w z)) (S.G (leftFace z w))| ≤ 36 := by
    intro w hw
    have hw' := mem_nbrs.mp (List.mem_toFinset.mp hw)
    have E := edgeFacts_of_int (tIntEdgeB_of_interior hz hw')
    calc _ ≤ ‖S.G (leftFace w z)‖ * ‖S.G (leftFace z w)‖ := abs_cdet_le _ _
      _ ≤ 6 * 6 := mul_le_mul (S.hG _ E.memR) (S.hG _ E.memL) (norm_nonneg _) (by norm_num)
      _ = 36 := by ring
  have hc : (nbrs z).toFinset.card ≤ 71 := by
    rw [List.card_toFinset]
    exact (List.dedup_sublist _).length_le.trans (by simp [nbrs]; exact List.length_filter_le _ _)
  calc 1 / 2 * |∑ w ∈ (nbrs z).toFinset, cdet (S.G (leftFace w z)) (S.G (leftFace z w))|
      ≤ 1 / 2 * ∑ w ∈ (nbrs z).toFinset, (36 : ℝ) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hb)
    _ = 1 / 2 * ((nbrs z).toFinset.card * 36) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 / 2 * (71 * 36) := by gcongr; exact_mod_cast hc
    _ ≤ 2 ^ 11 := by norm_num

section
variable (F : GFrames S t par)

theorem GFrames.X_sub (f : ℕ × ℕ × ℕ) (u v : ℂ) :
    F.X f v - F.X f u = F.ρ f * flat t (S.G f) (v - u) := by
  simp only [GFrames.X]; rw [← flat_sub]; ring

theorem GFrames.X_affine (f : ℕ × ℕ × ℕ) (u v : ℂ) (l : ℝ) :
    F.X f (u + (l : ℂ) * (v - u)) = F.X f u + (l : ℂ) * (F.X f v - F.X f u) := by
  rw [F.X_sub]; simp only [GFrames.X, flat_add, flat_smul]; ring

theorem GFrames.cdet_X {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) (u v w : ℂ) :
    cdet (F.X f v - F.X f u) (F.X f w - F.X f u) =
      (1 + flatK t (S.G f) * normSq (S.G f)) * cdet (v - u) (w - u) := by
  rw [F.X_sub, F.X_sub, cdet_mul_mul, F.hρ f hf, one_mul, cdet_flat]

theorem GFrames.rot_close (ht0 : 0 < t) (ht : t ≤ (1 / 2) ^ 65536) {f : ℕ × ℕ × ℕ}
    (hf : f ∈ templateFaces) (δ : ℂ) : ‖F.ρ f * flat t (S.G f) δ - δ‖ ≤ 2 ^ 14 * t * ‖δ‖ := by
  have h1 := F.hρ1 f hf
  have h2 := norm_flat_le6 ht0.le (S.hG _ hf) δ
  have h3 := norm_flat_sub_le ht0.le (S.G f) δ
  have hG := S.hG _ hf
  have h4 : t / 2 * ‖S.G f‖ ^ 2 * ‖δ‖ ≤ 18 * t * ‖δ‖ := by
    have : ‖S.G f‖ ^ 2 ≤ 36 := by nlinarith [norm_nonneg (S.G f)]
    calc _ ≤ t / 2 * 36 * ‖δ‖ := by gcongr
      _ = 18 * t * ‖δ‖ := by ring
  have ht1 : t ≤ (1 / 2) ^ 20 := ht.trans (half_pow_le (by norm_num))
  have hd := norm_nonneg δ
  have key : (2 : ℝ) ^ 13 + 2 ^ 13 * 18 * t + 18 ≤ 2 ^ 14 := by
    have : (2 : ℝ) ^ 13 * 18 * t ≤ 2 ^ 13 * 18 * (1 / 2) ^ 20 := by gcongr
    have : (2 : ℝ) ^ 13 * 18 * (1 / 2) ^ 20 ≤ 1 := by norm_num
    nlinarith
  calc _ = ‖(F.ρ f - 1) * flat t (S.G f) δ + (flat t (S.G f) δ - δ)‖ := by ring_nf
    _ ≤ ‖F.ρ f - 1‖ * ‖flat t (S.G f) δ‖ + ‖flat t (S.G f) δ - δ‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ 2 ^ 13 * t * ((1 + 18 * t) * ‖δ‖) + 18 * t * ‖δ‖ := by gcongr; linarith
    _ = t * ‖δ‖ * (2 ^ 13 + 2 ^ 13 * 18 * t + 18) := by ring
    _ ≤ t * ‖δ‖ * 2 ^ 14 := mul_le_mul_of_nonneg_left key (by positivity)
    _ = 2 ^ 14 * t * ‖δ‖ := by ring

theorem GFrames.rot_le (ht0 : 0 < t) (ht : t ≤ (1 / 2) ^ 65536) {f : ℕ × ℕ × ℕ}
    (hf : f ∈ templateFaces) (δ : ℂ) : ‖F.ρ f * flat t (S.G f) δ‖ ≤ 2 * ‖δ‖ := by
  have h := F.rot_close ht0 ht hf δ
  have ht1 : t ≤ (1 / 2) ^ 15 := ht.trans (half_pow_le (by norm_num))
  have : 2 ^ 14 * t ≤ 1 := by
    calc (2 : ℝ) ^ 14 * t ≤ 2 ^ 14 * (1 / 2) ^ 15 := by gcongr
      _ ≤ 1 := by norm_num
  calc _ = ‖(F.ρ f * flat t (S.G f) δ - δ) + δ‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ ≤ 2 ^ 14 * t * ‖δ‖ + ‖δ‖ := by linarith
    _ ≤ 2 * ‖δ‖ := by nlinarith [norm_nonneg δ]

end

/-- The tile of face `f` in the frame of `face0`. -/
@[expose] def GFrames.InTile (F : GFrames S t par) (f : ℕ × ℕ × ℕ) (y : ℂ) : Prop :=
  InsideTri (F.X f (S.P f.1)) (F.X f (S.P f.2.1)) (F.X f (S.P f.2.2)) y

set_option maxHeartbeats 2000000 in
/-- Edge witness for a general surface. -/
theorem GFrames.edge_overlap (F : GFrames S t par) (ht0 : 0 < t) (ht : t ≤ (1 / 2) ^ 65536)
    (hpar : IsRimForest par) {x : ℕ} (hx : tInterior x) (hq : S.edgeQ par x ≤ - μL) :
    ∃ y, F.InTile (leftFace x (par x)) y ∧ F.InTile (leftFace (par x) x) y := by
  set y := par x with hy
  obtain ⟨hedge, hy71⟩ := hpar.1 x hx
  have hxy : tIntEdgeB x y = true := tIntEdgeB_of_interior hx.1 hedge
  have E := edgeFacts_of_int hxy
  set L := leftFace x y
  set R := leftFace y x
  have ht' : 0 ≤ t := ht0.le
  -- margins
  unfold Surf.edgeQ at hq
  set m := μL with hmdef
  have hmge : (1 / 2 : ℝ) ^ 34400 ≤ m := le_of_eq rfl
  have hm1 : m ≤ 1 := by rw [hmdef, μL]; exact pow_le_one₀ (by norm_num) (by norm_num)
  clear_value m
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hmge
  set l : ℝ := m / 2 ^ 24 with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 1 / 2 := by rw [hl, div_le_iff₀ (by positivity)]; linarith
  clear_value l
  set d := S.P y - S.P x
  set p := S.P x + (l : ℂ) * d with hpdef
  have hx71 := hx.2
  have hd2 : ‖d‖ ≤ 4 := S.norm_P_sub_le hy71 hx71
  have hp1 : ‖p‖ ≤ 2 := by
    have e : p = ((1 - l : ℝ) : ℂ) * S.P x + (l : ℂ) * S.P y := by
      simp only [p, d]; push_cast; ring
    rw [e]
    calc _ ≤ ‖((1 - l : ℝ) : ℂ) * S.P x‖ + ‖(l : ℂ) * S.P y‖ := norm_add_le _ _
      _ = (1 - l) * ‖S.P x‖ + l * ‖S.P y‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_pos hl0]
      _ ≤ (1 - l) * 2 + l * 2 := by
          gcongr
          · linarith
          · exact S.hP x hx71
          · exact S.hP y hy71
      _ = 2 := by ring
  -- the subtree sum
  set T := Sx par x
  set W : ℂ := ∑ z ∈ T, ((S.kap z : ℝ) : ℂ) * (p - S.P z)
  set Bm : ℂ := I * W
  have hS71 : ∀ z ∈ T, 3 ≤ z ∧ z < 71 := by
    intro z hz; simp only [T, Sx, Finset.mem_filter, Finset.mem_range] at hz; exact ⟨hz.2.1, hz.1⟩
  have hcardS : (T.card : ℝ) ≤ 71 := by
    have : T.card ≤ 71 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    exact_mod_cast this
  have hW : ‖W‖ ≤ 2 ^ 20 := by
    calc ‖W‖ ≤ ∑ z ∈ T, ‖((S.kap z : ℝ) : ℂ) * (p - S.P z)‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ T, (2 ^ 13 : ℝ) := by
          apply Finset.sum_le_sum; intro z hz
          obtain ⟨h3, h71⟩ := hS71 z hz
          have k := S.abs_kap_le h3
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have : ‖p - S.P z‖ ≤ 4 := by
            calc _ ≤ ‖p‖ + ‖S.P z‖ := norm_sub_le _ _
              _ ≤ 2 + 2 := add_le_add hp1 (S.hP z h71)
              _ = 4 := by ring
          calc |S.kap z| * ‖p - S.P z‖ ≤ 2 ^ 11 * 4 := by gcongr
            _ ≤ 2 ^ 13 := by norm_num
      _ = T.card * 2 ^ 13 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 71 * 2 ^ 13 := by gcongr
      _ ≤ 2 ^ 20 := by norm_num
  have hBm : ‖Bm‖ ≤ 2 ^ 20 := by
    simp only [Bm, norm_mul, Complex.norm_I, one_mul]; exact hW
  -- cdot d W
  have hdW : cdot d W ≤ -(3 / 4) * m := by
    have e : cdot d W = ∑ z ∈ T, S.kap z * cdot d (S.P x - S.P z) +
        l * normSq d * ∑ z ∈ T, S.kap z := by
      simp only [W, cdot_sum, cdot_smul_right, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro z _
      rw [show p - S.P z = (S.P x - S.P z) + (l : ℂ) * d by simp only [p]; ring, cdot_add_right,
        cdot_smul_right, cdot_self]
      ring
    rw [e]
    have hsum : |∑ z ∈ T, S.kap z| ≤ 2 ^ 18 := by
      calc _ ≤ ∑ z ∈ T, |S.kap z| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ z ∈ T, (2 ^ 11 : ℝ) := by
            apply Finset.sum_le_sum; intro z hz
            exact S.abs_kap_le (hS71 z hz).1
        _ = T.card * 2 ^ 11 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 71 * 2 ^ 11 := by gcongr
        _ ≤ 2 ^ 18 := by norm_num
    have hnd : normSq d ≤ 16 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg d]
    have hnd0 := normSq_nonneg d
    have : l * normSq d * ∑ z ∈ T, S.kap z ≤ m / 4 := by
      calc _ ≤ l * normSq d * |∑ z ∈ T, S.kap z| := by
            gcongr; exact le_abs_self _
        _ ≤ l * 16 * 2 ^ 18 := by gcongr
        _ = m / 4 := by rw [hl]; ring
    have hq' : ∑ z ∈ T, S.kap z * cdot d (S.P x - S.P z) ≤ -m := hq
    linarith
  -- the two copies of the cut point
  set a := F.X L (S.P x)
  set b := F.X L (S.P y)
  set c := F.X L (S.P (succIn y L))
  set a' := F.X R (S.P x)
  set b' := F.X R (S.P y)
  set c' := F.X R (S.P (succIn x R))
  have hmL : F.X L p = a + (l : ℂ) * (b - a) := F.X_affine L (S.P x) (S.P y) l
  have hmR : F.X R p = a' + (l : ℂ) * (b' - a') := F.X_affine R (S.P x) (S.P y) l
  set Δ := (a' + (l : ℂ) * (b' - a')) - (a + (l : ℂ) * (b - a))
  have htne : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have hΔ : ‖Δ + (t : ℂ) * Bm‖ ≤ 2 ^ 166 * t ^ 2 := by
    have hline := F.B_line hxy l
    have hsub := F.subtree ht0 ht hpar hx hp1
    have v1 := F.V_sub_U ht0 ht E.memL hp1
    have v2 := F.V_sub_U ht0 ht E.memR hp1
    have e : Δ + (t : ℂ) * Bm = (t : ℂ) * ((F.V R p - F.U R p) - (F.V L p - F.U L p) -
        (F.B x y p - Bm)) := by
      simp only [Δ, GFrames.V]
      rw [← hmL, ← hmR, hline]
      field_simp
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    calc t * ‖(F.V R p - F.U R p) - (F.V L p - F.U L p) - (F.B x y p - Bm)‖
        ≤ t * (2 ^ 27 * t + 2 ^ 27 * t + 2 ^ 165 * t) := by
          gcongr
          exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add v2 v1))
            hsub)
      _ ≤ 2 ^ 166 * t ^ 2 := by nlinarith
  have ht12 : t ≤ (1 / 2) ^ 400 := ht.trans (half_pow_le (by norm_num))
  have hΔn : ‖Δ‖ ≤ 2 ^ 21 * t := by
    have : ‖(t : ℂ) * Bm‖ ≤ t * 2 ^ 20 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; gcongr
    have h2 : 2 ^ 166 * t ^ 2 ≤ t * 2 ^ 20 := by
      have : 2 ^ 166 * t ≤ 2 ^ 20 := by
        calc (2 : ℝ) ^ 166 * t ≤ 2 ^ 166 * (1 / 2) ^ 400 := by gcongr
          _ ≤ 2 ^ 20 := by
            rw [show 400 = 166 + 234 by norm_num, two_pow_mul_half_pow]
            exact (pow_le_one₀ (by norm_num) (by norm_num)).trans (by norm_num)
      nlinarith
    calc ‖Δ‖ = ‖(Δ + (t : ℂ) * Bm) - (t : ℂ) * Bm‖ := by ring_nf
      _ ≤ ‖Δ + (t : ℂ) * Bm‖ + ‖(t : ℂ) * Bm‖ := norm_sub_le _ _
      _ ≤ t * 2 ^ 20 + t * 2 ^ 20 := add_le_add (hΔ.trans h2) this
      _ = 2 ^ 21 * t := by ring
  -- the main determinant
  have hmain : ∀ dX : ℂ, ‖dX - d‖ ≤ 2 ^ 16 * t → 0 < cdet dX Δ := by
    intro dX hdX
    have e1 : cdet d (-((t : ℂ) * Bm)) = - t * cdot d W := by
      have : -((t : ℂ) * Bm) = ((-t : ℝ) : ℂ) * (I * W) := by
        simp only [Bm]; push_cast; ring
      rw [this, cdet_smul_right, cdet_I_right]
    have e2 : cdet dX Δ = cdet d (-((t : ℂ) * Bm)) + cdet d (Δ + (t : ℂ) * Bm) +
        cdet (dX - d) Δ := by
      rw [← cdet_add_right]; simp only [cdet]; simp; ring
    have b1 := abs_cdet_le d (Δ + (t : ℂ) * Bm)
    have b2 := abs_cdet_le (dX - d) Δ
    have b3 : |cdet d (Δ + (t : ℂ) * Bm)| ≤ 2 ^ 168 * t ^ 2 := by
      calc _ ≤ ‖d‖ * ‖Δ + (t : ℂ) * Bm‖ := b1
        _ ≤ 4 * (2 ^ 166 * t ^ 2) := by gcongr
        _ = 2 ^ 168 * t ^ 2 := by ring
    have b4 : |cdet (dX - d) Δ| ≤ 2 ^ 37 * t ^ 2 := by
      calc _ ≤ ‖dX - d‖ * ‖Δ‖ := b2
        _ ≤ 2 ^ 16 * t * (2 ^ 21 * t) := by gcongr
        _ = 2 ^ 37 * t ^ 2 := by ring
    have hmain1 : t * ((3 / 4) * m) ≤ cdet d (-((t : ℂ) * Bm)) := by
      rw [e1]; nlinarith
    have hsmall : (2 ^ 168 + 2 ^ 37) * t < (3 / 4) * m := by
      have h1 : (2 ^ 168 + 2 ^ 37 : ℝ) * t ≤ 2 ^ 169 * t := by nlinarith
      have h2 : (2 : ℝ) ^ 169 * t ≤ (1 / 2) ^ 34402 := by
        calc (2 : ℝ) ^ 169 * t ≤ 2 ^ 169 * (1 / 2) ^ 65536 := by gcongr
          _ = (1 / 2) ^ 65367 := by
              rw [show 65536 = 169 + 65367 by norm_num, two_pow_mul_half_pow]
          _ ≤ (1 / 2) ^ 34402 := half_pow_le (by norm_num)
      have h3 : (1 / 2 : ℝ) ^ 34402 < (3 / 4) * (1 / 2) ^ 34400 := by
        have e : (1 / 2 : ℝ) ^ 34402 = (1 / 2) ^ 34400 * (1 / 4) := by
          rw [show (34402 : ℕ) = 34400 + 2 from rfl, pow_add]; norm_num
        rw [e]
        have hB : (0 : ℝ) < (1 / 2) ^ 34400 := by positivity
        calc (1 / 2 : ℝ) ^ 34400 * (1 / 4) < (1 / 2) ^ 34400 * (3 / 4) :=
              mul_lt_mul_of_pos_left (by norm_num) hB
          _ = (3 / 4) * (1 / 2) ^ 34400 := by ring
      have h4 : (3 / 4 : ℝ) * (1 / 2) ^ 34400 ≤ (3 / 4) * m := by gcongr
      exact lt_of_lt_of_le (lt_of_le_of_lt (h1.trans h2) h3) h4
    rw [e2]
    have n1 := neg_abs_le (cdet d (Δ + (t : ℂ) * Bm))
    have n2 := neg_abs_le (cdet (dX - d) Δ)
    have n3 := mul_lt_mul_of_pos_left hsmall ht0
    have n4 : t * ((2 ^ 168 + 2 ^ 37) * t) = 2 ^ 168 * t ^ 2 + 2 ^ 37 * t ^ 2 := by ring
    linarith
  -- edge vectors of the two copies
  have hdL : ‖(b - a) - d‖ ≤ 2 ^ 16 * t := by
    rw [show b - a = F.ρ L * flat t (S.G L) d from F.X_sub L (S.P x) (S.P y)]
    calc _ ≤ 2 ^ 14 * t * ‖d‖ := F.rot_close ht0 ht E.memL d
      _ ≤ 2 ^ 14 * t * 4 := by gcongr
      _ = 2 ^ 16 * t := by ring
  have hdR : ‖(b' - a') - d‖ ≤ 2 ^ 16 * t := by
    rw [show b' - a' = F.ρ R * flat t (S.G R) d from F.X_sub R (S.P x) (S.P y)]
    calc _ ≤ 2 ^ 14 * t * ‖d‖ := F.rot_close ht0 ht E.memR d
      _ ≤ 2 ^ 14 * t * 4 := by gcongr
      _ = 2 ^ 16 * t := by ring
  have k1 := hmain (b - a) hdL
  have k4 := hmain (b' - a') hdR
  -- the tile determinants
  set DL := cdet (b - a) (c - a)
  set DR := cdet (a' - b') (c' - b')
  have hfac : ∀ f, 1 ≤ 1 + flatK t (S.G f) * normSq (S.G f) := by
    intro f; have := flatK_nonneg ht' (S.G f); have := normSq_nonneg (S.G f); nlinarith
  have hDL : (1 / 2 : ℝ) ^ 290 ≤ DL := by
    have h := S.hface _ E.memL
    rw [cdet_face_eq E.memL E.dL S.P] at h
    simp only [DL, a, b, c]
    rw [F.cdet_X E.memL]
    have := hfac L
    have : (0 : ℝ) < (1 / 2) ^ 290 := by positivity
    nlinarith
  have hDR : (1 / 2 : ℝ) ^ 290 ≤ DR := by
    have h := S.hface _ E.memR
    rw [cdet_face_eq E.memR E.dR S.P] at h
    simp only [DR, a', b', c']
    rw [F.cdet_X E.memR]
    have := hfac R
    have : (0 : ℝ) < (1 / 2) ^ 290 := by positivity
    nlinarith
  have hedge8 : ∀ f ∈ templateFaces, ∀ i j, tmem i f → tmem j f →
      ‖F.X f (S.P i) - F.X f (S.P j)‖ ≤ 8 := by
    intro f hf i j hi hj
    rw [F.X_sub f (S.P j) (S.P i)]
    calc _ ≤ 2 * ‖S.P i - S.P j‖ := F.rot_le ht0 ht hf _
      _ ≤ 2 * 4 := by gcongr; exact S.norm_P_sub_le (corner_lt hf hi) (corner_lt hf hj)
      _ = 8 := by ring
  obtain ⟨txL, tyL⟩ := tmem_of_hasDEdge E.dL
  obtain ⟨tyR, txR⟩ := tmem_of_hasDEdge E.dR
  have ncb : ‖c - b‖ ≤ 8 := hedge8 L E.memL _ _ (tmem_succIn y L) tyL
  have nac : ‖a - c‖ ≤ 8 := hedge8 L E.memL _ _ txL (tmem_succIn y L)
  have nca : ‖c' - a'‖ ≤ 8 := hedge8 R E.memR _ _ (tmem_succIn x R) txR
  have nbc : ‖b' - c'‖ ≤ 8 := hedge8 R E.memR _ _ tyR (tmem_succIn x R)
  have hΔn' : ‖(a + (l : ℂ) * (b - a)) - (a' + (l : ℂ) * (b' - a'))‖ ≤ 2 ^ 21 * t := by
    rw [norm_sub_rev]; exact hΔn
  -- smallness
  have h4t : 8 * (2 ^ 21 * t) < (1 / 2) ^ 290 := by
    have hA : (0 : ℝ) < (1 / 2) ^ 290 := by positivity
    calc 8 * (2 ^ 21 * t) = 2 ^ 24 * t := by ring
      _ ≤ 2 ^ 24 * (1 / 2) ^ 400 := by gcongr
      _ = (1 / 2) ^ 376 := by rw [show 400 = 24 + 376 by norm_num, two_pow_mul_half_pow]
      _ < (1 / 2) ^ 290 := pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by norm_num)
  have hl2 : 8 * (2 ^ 21 * t) < 2 * l * (1 / 2) ^ 290 := by
    have hlb : (1 / 2 : ℝ) ^ 34424 ≤ l := by
      rw [hl, show (34424 : ℕ) = 34400 + 24 by norm_num, pow_add]
      rw [le_div_iff₀ (by positivity)]
      calc (1 / 2 : ℝ) ^ 34400 * (1 / 2) ^ 24 * 2 ^ 24 = (1 / 2) ^ 34400 := by
            rw [mul_assoc, ← mul_pow]; norm_num
        _ ≤ m := hmge
    have e : (1 / 2 : ℝ) ^ 34714 = (1 / 2) ^ 34424 * (1 / 2) ^ 290 := by rw [← pow_add]
    have h5 : (1 / 2 : ℝ) ^ 34714 ≤ l * (1 / 2) ^ 290 := by
      rw [e]; gcongr
    have h6 : 8 * (2 ^ 21 * t) ≤ (1 / 2) ^ 34714 := by
      calc 8 * (2 ^ 21 * t) = 2 ^ 24 * t := by ring
        _ ≤ 2 ^ 24 * (1 / 2) ^ 65536 := by gcongr
        _ = (1 / 2) ^ 65512 := by
            rw [show 65536 = 24 + 65512 by norm_num, two_pow_mul_half_pow]
        _ ≤ (1 / 2) ^ 34714 := half_pow_le (by norm_num)
    have hpos : (0 : ℝ) < l * (1 / 2) ^ 290 := by positivity
    calc 8 * (2 ^ 21 * t) ≤ l * (1 / 2) ^ 290 := h6.trans h5
      _ < 2 * l * (1 / 2) ^ 290 := by linarith
  have e2 := lerp_e2 a b c l
  have e3 := lerp_e3 a b c l
  have e4 := lerp_e4 a b a' b' l
  have e5 := lerp_e5 a' b' c' l
  have e6 := lerp_e6 a' b' c' l
  have hΔ0 := norm_nonneg Δ
  obtain ⟨hI1, hI2⟩ := nearHinge_inside (a := a) (b := b) (c := c) (a' := a') (b' := b')
    (c' := c') l k1
    (by
      rw [e2]
      calc ‖c - b‖ * ‖Δ‖ ≤ 8 * (2 ^ 21 * t) := mul_le_mul ncb hΔn hΔ0 (by norm_num)
        _ < (1 / 2) ^ 290 := h4t
        _ ≤ DL := hDL
        _ ≤ 2 * ((1 - l) * DL) := aux_half DL l (le_trans (by positivity) hDL) hl1)
    (by
      rw [e3]
      calc ‖a - c‖ * ‖Δ‖ ≤ 8 * (2 ^ 21 * t) := mul_le_mul nac hΔn hΔ0 (by norm_num)
        _ < 2 * l * (1 / 2) ^ 290 := hl2
        _ ≤ 2 * (l * DL) := by
            rw [mul_assoc]; gcongr)
    (by rw [e4]; exact k4)
    (by
      rw [e5]
      calc _ ≤ 8 * (2 ^ 21 * t) := mul_le_mul nca hΔn' (norm_nonneg _) (by norm_num)
        _ < 2 * l * (1 / 2) ^ 290 := hl2
        _ ≤ 2 * (l * DR) := by
            rw [mul_assoc]; gcongr)
    (by
      rw [e6]
      calc _ ≤ 8 * (2 ^ 21 * t) := mul_le_mul nbc hΔn' (norm_nonneg _) (by norm_num)
        _ < (1 / 2) ^ 290 := h4t
        _ ≤ DR := hDR
        _ ≤ 2 * ((1 - l) * DR) := aux_half DR l (le_trans (by positivity) hDR) hl1)
  refine ⟨((a + (l : ℂ) * (b - a)) + (a' + (l : ℂ) * (b' - a'))) / 2, ?_, ?_⟩
  · unfold GFrames.InTile
    rw [insideTri_face_iff E.memL E.dL (fun i => F.X L (S.P i))]
    exact hI1
  · unfold GFrames.InTile
    rw [insideTri_face_iff E.memR E.dR (fun i => F.X R (S.P i))]
    exact hI2

end Lin
end AllAxes
end FlatDurer
