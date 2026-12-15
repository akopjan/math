module

public import FlatDurer.Analysis.FirstOrder
public import FlatDurer.Analysis.Margins
public import FlatDurer.Analysis.KappaBounds

public section

/-!
# Analysis: the two witnesses force overlaps
-/

namespace FlatDurer
namespace Analysis

open Complex


variable {hp : HParams} {t : ℝ} {par : ℕ → ℕ}


/-! ## Helpers -/

theorem lerp_e2 (a b c : ℂ) (l : ℝ) :
    cdet (c - b) ((a + (l : ℂ) * (b - a)) - b) = (1 - l) * cdet (b - a) (c - a) := by
  simp only [cdet, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im]; ring
theorem lerp_e3 (a b c : ℂ) (l : ℝ) :
    cdet (a - c) ((a + (l : ℂ) * (b - a)) - c) = l * cdet (b - a) (c - a) := by
  simp only [cdet, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im]; ring
theorem lerp_e4 (a b a' b' : ℂ) (l : ℝ) :
    cdet (a' - b') ((a + (l : ℂ) * (b - a)) - (a' + (l : ℂ) * (b' - a'))) =
      cdet (b' - a') ((a' + (l : ℂ) * (b' - a')) - (a + (l : ℂ) * (b - a))) := by
  simp only [cdet, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im]; ring
theorem lerp_e5 (a' b' c' : ℂ) (l : ℝ) :
    cdet (c' - a') ((a' + (l : ℂ) * (b' - a')) - a') = l * cdet (a' - b') (c' - b') := by
  simp only [cdet, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im]; ring
theorem lerp_e6 (a' b' c' : ℂ) (l : ℝ) :
    cdet (b' - c') ((a' + (l : ℂ) * (b' - a')) - c') = (1 - l) * cdet (a' - b') (c' - b') := by
  simp only [cdet, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im]; ring

theorem aux_half (D l : ℝ) (hD : 0 ≤ D) (hl : l ≤ 1 / 2) : D ≤ 2 * ((1 - l) * D) := by
  nlinarith

theorem corner_lt {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) {i : ℕ} (hi : tmem i f) : i < 71 := by
  have h := face_facts f hf
  rcases hi with rfl | rfl | rfl <;> omega

theorem two_pow_mul_half_pow (a b : ℕ) : (2 : ℝ) ^ a * (1 / 2) ^ (a + b) = (1 / 2) ^ b := by
  rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num

theorem half_pow_le {a b : ℕ} (h : a ≤ b) : (1 / 2 : ℝ) ^ b ≤ (1 / 2) ^ a :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem cH_sq : cH ^ 2 = (1 / 2 : ℝ) ^ 32 := by unfold cH; rw [← pow_mul]

theorem cdot_sum {ι : Type*} (s : Finset ι) (a : ℂ) (f : ι → ℂ) :
    cdot a (∑ i ∈ s, f i) = ∑ i ∈ s, cdot a (f i) := by
  simp only [cdot_eq_re, Finset.mul_sum, Complex.re_sum]

theorem norm_Pc_sub_le {i j : ℕ} (hi : i < 71) (hj : j < 71) : ‖Pc i - Pc j‖ ≤ 2 := by
  calc _ ≤ ‖Pc i‖ + ‖Pc j‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (norm_Pc_le hi) (norm_Pc_le hj)
    _ = 2 := by ring

theorem norm_flat_le {t : ℝ} (ht : 0 ≤ t) {G : ℂ} (hG : ‖G‖ ≤ 2) (δ : ℂ) :
    ‖flat t G δ‖ ≤ (1 + 2 * t) * ‖δ‖ := by
  have h := norm_flat_sub_le ht G δ
  have h2 : t / 2 * ‖G‖ ^ 2 * ‖δ‖ ≤ 2 * t * ‖δ‖ := by
    have : ‖G‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg G]
    calc t / 2 * ‖G‖ ^ 2 * ‖δ‖ ≤ t / 2 * 4 * ‖δ‖ := by gcongr
      _ = 2 * t * ‖δ‖ := by ring
  calc ‖flat t G δ‖ = ‖(flat t G δ - δ) + δ‖ := by ring_nf
    _ ≤ ‖flat t G δ - δ‖ + ‖δ‖ := norm_add_le _ _
    _ ≤ 2 * t * ‖δ‖ + ‖δ‖ := by linarith
    _ = (1 + 2 * t) * ‖δ‖ := by ring

theorem edgeScore_real (par : ℕ → ℕ) (x : ℕ) : ((edgeScore par x : ℚ) : ℝ) =
    ∑ z ∈ Sx par x, (kappa z : ℝ) * cdot (Pc (par x) - Pc x) (Pc x - Pc z) := by
  unfold edgeScore
  rw [Rat.cast_list_sum, List.map_map]
  have hnd : ((List.range 71).filter fun z => decide (3 ≤ z) && ancB par x z).Nodup :=
    List.nodup_range.filter _
  rw [← List.sum_toFinset _ hnd]
  have e : ((List.range 71).filter fun z => decide (3 ≤ z) && ancB par x z).toFinset = Sx par x := by
    ext z; simp [Sx]
  rw [e]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Function.comp, Rat.cast_mul, dot2, sub2, cdot, Pc, sub_re, sub_im]
  push_cast; ring

section
variable (F : Frames hp t par)

theorem Frames.X_sub (f : ℕ × ℕ × ℕ) (u v : ℂ) :
    F.X f v - F.X f u = F.ρ f * flat t (hp.G f) (v - u) := by
  simp only [Frames.X]; rw [← flat_sub]; ring

theorem Frames.X_affine (f : ℕ × ℕ × ℕ) (u v : ℂ) (l : ℝ) :
    F.X f (u + (l : ℂ) * (v - u)) = F.X f u + (l : ℂ) * (F.X f v - F.X f u) := by
  rw [F.X_sub]; simp only [Frames.X, flat_add, flat_smul]; ring

theorem Frames.cdet_X {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) (u v w : ℂ) :
    cdet (F.X f v - F.X f u) (F.X f w - F.X f u) =
      (1 + flatK t (hp.G f) * normSq (hp.G f)) * cdet (v - u) (w - u) := by
  rw [F.X_sub, F.X_sub, cdet_mul_mul, F.hρ f hf, one_mul, cdet_flat]

theorem Frames.rot_close (ht0 : 0 < t) (ht : t ≤ (1 / 2) ^ 65536) {f : ℕ × ℕ × ℕ}
    (hf : f ∈ templateFaces) (δ : ℂ) : ‖F.ρ f * flat t (hp.G f) δ - δ‖ ≤ 2 ^ 11 * t * ‖δ‖ := by
  have h1 := F.hρ1 f hf
  have h2 := norm_flat_le ht0.le (hp.norm_G_le hf) δ
  have h3 := norm_flat_sub_le ht0.le (hp.G f) δ
  have hG := hp.norm_G_le hf
  have h4 : t / 2 * ‖hp.G f‖ ^ 2 * ‖δ‖ ≤ 2 * t * ‖δ‖ := by
    have : ‖hp.G f‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (hp.G f)]
    calc _ ≤ t / 2 * 4 * ‖δ‖ := by gcongr
      _ = 2 * t * ‖δ‖ := by ring
  have ht1 : t ≤ 1 / 4 := ht.trans ((half_pow_le (show 2 ≤ 65536 by norm_num)).trans (by norm_num))
  have hd := norm_nonneg δ
  have key : (2 : ℝ) ^ 10 + 2 ^ 11 * t + 2 ≤ 2 ^ 11 := by nlinarith
  calc _ = ‖(F.ρ f - 1) * flat t (hp.G f) δ + (flat t (hp.G f) δ - δ)‖ := by ring_nf
    _ ≤ ‖F.ρ f - 1‖ * ‖flat t (hp.G f) δ‖ + ‖flat t (hp.G f) δ - δ‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ 2 ^ 10 * t * ((1 + 2 * t) * ‖δ‖) + 2 * t * ‖δ‖ := by gcongr; linarith
    _ = t * ‖δ‖ * (2 ^ 10 + 2 ^ 11 * t + 2) := by ring
    _ ≤ t * ‖δ‖ * 2 ^ 11 := mul_le_mul_of_nonneg_left key (by positivity)
    _ = 2 ^ 11 * t * ‖δ‖ := by ring

theorem Frames.rot_le (ht0 : 0 < t) (ht : t ≤ (1 / 2) ^ 65536) {f : ℕ × ℕ × ℕ}
    (hf : f ∈ templateFaces) (δ : ℂ) : ‖F.ρ f * flat t (hp.G f) δ‖ ≤ 2 * ‖δ‖ := by
  have h := F.rot_close ht0 ht hf δ
  have ht1 : t ≤ (1 / 2) ^ 12 := ht.trans (half_pow_le (by norm_num))
  have : 2 ^ 11 * t ≤ 1 := by
    calc (2 : ℝ) ^ 11 * t ≤ 2 ^ 11 * (1 / 2) ^ 12 := by gcongr
      _ ≤ 1 := by norm_num
  calc _ = ‖(F.ρ f * flat t (hp.G f) δ - δ) + δ‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ ≤ 2 ^ 11 * t * ‖δ‖ + ‖δ‖ := by linarith
    _ ≤ 2 * ‖δ‖ := by nlinarith [norm_nonneg δ]

end

/-- The tile of face `f` in the frame of `face0`. -/
@[expose] def Frames.InTile (F : Frames hp t par) (f : ℕ × ℕ × ℕ) (y : ℂ) : Prop :=
  InsideTri (F.X f (Pc f.1)) (F.X f (Pc f.2.1)) (F.X f (Pc f.2.2)) y

set_option maxHeartbeats 2000000 in
/-- Edge witness. -/
theorem Frames.edge_overlap (F : Frames hp t par) (ht0 : 0 < t) (ht : t ≤ (1 / 2) ^ 65536)
    (hpar : IsRimForest par) {x : ℕ} (hx : tInterior x) (hq : edgeScore par x < 0) :
    ∃ y, F.InTile (leftFace x (par x)) y ∧ F.InTile (leftFace (par x) x) y := by
  set y := par x with hy
  obtain ⟨hedge, hy71⟩ := hpar.1 x hx
  have hxy : tIntEdgeB x y = true := tIntEdgeB_of_interior hx.1 hedge
  have E := edgeFacts_of_int hxy
  set L := leftFace x y
  set R := leftFace y x
  have ht' : 0 ≤ t := ht0.le
  -- margins
  set m := mEdge
  have hm0 : 0 < m := mEdge_pos
  have hmge : (1 / 2 : ℝ) ^ 34236 ≤ m := mEdge_ge
  have hm1 : m ≤ 1 := by
    have h1 : (1 : ℝ) ≤ kappaDen := Nat.one_le_cast.mpr kappaDen_pos
    have h2 : (1 : ℝ) ≤ 2 ^ 336 := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ kappaDen * 2 ^ 336 := one_le_mul_of_one_le_of_one_le h1 h2
    simp only [m, mEdge]
    rw [div_le_one (lt_of_lt_of_le one_pos h3)]
    exact h3
  have hq : ((edgeScore par x : ℚ) : ℝ) ≤ -m := edgeScore_margin hq
  rw [edgeScore_real] at hq
  set l : ℝ := m / 2 ^ 15 with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 1 / 2 := by rw [hl, div_le_iff₀ (by positivity)]; linarith
  clear_value l m
  set d := Pc y - Pc x
  set p := Pc x + (l : ℂ) * d with hpdef
  have hx71 := hx.2
  have hd2 : ‖d‖ ≤ 2 := norm_Pc_sub_le hy71 hx71
  have hp1 : ‖p‖ ≤ 1 := by
    have e : p = ((1 - l : ℝ) : ℂ) * Pc x + (l : ℂ) * Pc y := by
      simp only [p, d]; push_cast; ring
    rw [e]
    calc _ ≤ ‖((1 - l : ℝ) : ℂ) * Pc x‖ + ‖(l : ℂ) * Pc y‖ := norm_add_le _ _
      _ = (1 - l) * ‖Pc x‖ + l * ‖Pc y‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_pos hl0]
      _ ≤ (1 - l) * 1 + l * 1 := by
          gcongr
          · linarith
          · exact norm_Pc_le hx71
          · exact norm_Pc_le hy71
      _ = 1 := by ring
  -- the subtree sum
  set S := Sx par x
  set W : ℂ := ∑ z ∈ S, ((kappa z : ℝ) : ℂ) * (p - Pc z)
  set Bm : ℂ := ((cH ^ 2 : ℝ) : ℂ) * I * W
  have hS71 : ∀ z ∈ S, 3 ≤ z ∧ z < 71 := by
    intro z hz; simp only [S, Sx, Finset.mem_filter, Finset.mem_range] at hz; exact ⟨hz.2.1, hz.1⟩
  have hcardS : (S.card : ℝ) ≤ 71 := by
    have : S.card ≤ 71 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    exact_mod_cast this
  have hW : ‖W‖ ≤ 2 ^ 12 := by
    calc ‖W‖ ≤ ∑ z ∈ S, ‖((kappa z : ℝ) : ℂ) * (p - Pc z)‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ S, (32 : ℝ) := by
          apply Finset.sum_le_sum; intro z hz
          obtain ⟨h3, h71⟩ := hS71 z hz
          obtain ⟨k0, k1⟩ := kappa_bounds h3 h71
          have k0' : (0 : ℝ) ≤ kappa z := by exact_mod_cast k0
          have k1' : (kappa z : ℝ) ≤ 16 := by exact_mod_cast k1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg k0']
          have : ‖p - Pc z‖ ≤ 2 := by
            calc _ ≤ ‖p‖ + ‖Pc z‖ := norm_sub_le _ _
              _ ≤ 1 + 1 := add_le_add hp1 (norm_Pc_le h71)
              _ = 2 := by ring
          nlinarith [norm_nonneg (p - Pc z)]
      _ = S.card * 32 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 71 * 32 := by gcongr
      _ ≤ 2 ^ 12 := by norm_num
  have hBm : ‖Bm‖ ≤ (1 / 2) ^ 20 := by
    simp only [Bm, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, cH_sq]
    rw [abs_of_pos (by positivity)]
    calc (1 / 2 : ℝ) ^ 32 * ‖W‖ ≤ (1 / 2) ^ 32 * 2 ^ 12 := by gcongr
      _ = (1 / 2) ^ 20 := by norm_num
  -- cdot d W
  have hdW : cdot d W ≤ -(3 / 4) * m := by
    have e : cdot d W = ∑ z ∈ S, (kappa z : ℝ) * cdot d (Pc x - Pc z) +
        l * normSq d * ∑ z ∈ S, (kappa z : ℝ) := by
      simp only [W, cdot_sum, cdot_smul_right, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro z _
      rw [show p - Pc z = (Pc x - Pc z) + (l : ℂ) * d by simp only [p]; ring, cdot_add_right,
        cdot_smul_right, cdot_self]
      ring
    rw [e]
    have hsum : ∑ z ∈ S, (kappa z : ℝ) ≤ 2 ^ 11 := by
      calc _ ≤ ∑ z ∈ S, (16 : ℝ) := by
            apply Finset.sum_le_sum; intro z hz
            obtain ⟨h3, h71⟩ := hS71 z hz
            exact_mod_cast (kappa_bounds h3 h71).2
        _ = S.card * 16 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 71 * 16 := by gcongr
        _ ≤ 2 ^ 11 := by norm_num
    have hsum0 : 0 ≤ ∑ z ∈ S, (kappa z : ℝ) := by
      apply Finset.sum_nonneg; intro z hz
      obtain ⟨h3, h71⟩ := hS71 z hz
      exact_mod_cast (kappa_bounds h3 h71).1
    have hnd : normSq d ≤ 4 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg d]
    have : l * normSq d * ∑ z ∈ S, (kappa z : ℝ) ≤ m / 4 := by
      calc _ ≤ l * 4 * 2 ^ 11 := by gcongr
        _ = m / 4 := by rw [hl]; ring
    linarith
  -- the two copies of the cut point
  set a := F.X L (Pc x)
  set b := F.X L (Pc y)
  set c := F.X L (Pc (succIn y L))
  set a' := F.X R (Pc x)
  set b' := F.X R (Pc y)
  set c' := F.X R (Pc (succIn x R))
  have hmL : F.X L p = a + (l : ℂ) * (b - a) := F.X_affine L (Pc x) (Pc y) l
  have hmR : F.X R p = a' + (l : ℂ) * (b' - a') := F.X_affine R (Pc x) (Pc y) l
  set Δ := (a' + (l : ℂ) * (b' - a')) - (a + (l : ℂ) * (b - a))
  have htne : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have hΔ : ‖Δ + (t : ℂ) * Bm‖ ≤ 2 ^ 154 * t ^ 2 := by
    have hline := F.B_line hxy l
    have hsub := F.subtree ht0 ht hpar hx hp1
    have v1 := F.V_sub_U ht0 ht E.memL hp1
    have v2 := F.V_sub_U ht0 ht E.memR hp1
    have e : Δ + (t : ℂ) * Bm = (t : ℂ) * ((F.V R p - F.U R p) - (F.V L p - F.U L p) -
        (F.B x y p - Bm)) := by
      simp only [Δ, Frames.V]
      rw [← hmL, ← hmR, hline]
      field_simp
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    calc t * ‖(F.V R p - F.U R p) - (F.V L p - F.U L p) - (F.B x y p - Bm)‖
        ≤ t * (2 ^ 20 * t + 2 ^ 20 * t + 2 ^ 153 * t) := by
          gcongr
          exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add v2 v1))
            hsub)
      _ ≤ 2 ^ 154 * t ^ 2 := by nlinarith
  have ht12 : t ≤ (1 / 2) ^ 300 := ht.trans (half_pow_le (by norm_num))
  have hΔn : ‖Δ‖ ≤ t := by
    have : ‖(t : ℂ) * Bm‖ ≤ t * (1 / 2) ^ 20 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; gcongr
    have h2 : 2 ^ 154 * t ^ 2 ≤ t * (1 / 2) ^ 20 := by
      have : 2 ^ 154 * t ≤ (1 / 2) ^ 20 := by
        calc (2 : ℝ) ^ 154 * t ≤ 2 ^ 154 * (1 / 2) ^ 300 := by gcongr
          _ ≤ (1 / 2) ^ 20 := by rw [show 300 = 154 + 146 by norm_num, two_pow_mul_half_pow];
                                 exact half_pow_le (by norm_num)
      nlinarith
    calc ‖Δ‖ = ‖(Δ + (t : ℂ) * Bm) - (t : ℂ) * Bm‖ := by ring_nf
      _ ≤ ‖Δ + (t : ℂ) * Bm‖ + ‖(t : ℂ) * Bm‖ := norm_sub_le _ _
      _ ≤ t * (1 / 2) ^ 20 + t * (1 / 2) ^ 20 := add_le_add (hΔ.trans h2) this
      _ ≤ t := by nlinarith
  -- the main determinant
  have hmain : ∀ dX : ℂ, ‖dX - d‖ ≤ 2 ^ 12 * t → 0 < cdet dX Δ := by
    intro dX hdX
    have e1 : cdet d (-((t : ℂ) * Bm)) = - (t * cH ^ 2) * cdot d W := by
      have : -((t : ℂ) * Bm) = ((-(t * cH ^ 2) : ℝ) : ℂ) * (I * W) := by
        simp only [Bm]; push_cast; ring
      rw [this, cdet_smul_right, cdet_I_right]
    have e2 : cdet dX Δ = cdet d (-((t : ℂ) * Bm)) + cdet d (Δ + (t : ℂ) * Bm) +
        cdet (dX - d) Δ := by
      rw [← cdet_add_right]; simp only [cdet]; simp; ring
    have b1 := abs_cdet_le d (Δ + (t : ℂ) * Bm)
    have b2 := abs_cdet_le (dX - d) Δ
    have b3 : |cdet d (Δ + (t : ℂ) * Bm)| ≤ 2 ^ 155 * t ^ 2 := by
      calc _ ≤ ‖d‖ * ‖Δ + (t : ℂ) * Bm‖ := b1
        _ ≤ 2 * (2 ^ 154 * t ^ 2) := by gcongr
        _ = 2 ^ 155 * t ^ 2 := by ring
    have b4 : |cdet (dX - d) Δ| ≤ 2 ^ 12 * t ^ 2 := by
      calc _ ≤ ‖dX - d‖ * ‖Δ‖ := b2
        _ ≤ 2 ^ 12 * t * t := by gcongr
        _ = 2 ^ 12 * t ^ 2 := by ring
    have hmain1 : (t * cH ^ 2) * ((3 / 4) * m) ≤ cdet d (-((t : ℂ) * Bm)) := by
      rw [e1]
      have : 0 ≤ t * cH ^ 2 := by unfold cH; positivity
      nlinarith
    -- t c² (3/4) m > (2¹⁵⁵ + 2¹²) t²
    have hsmall : (2 ^ 155 + 2 ^ 12) * t < cH ^ 2 * ((3 / 4) * m) := by
      rw [cH_sq]
      have h1 : (2 ^ 155 + 2 ^ 12 : ℝ) * t ≤ 2 ^ 156 * t := by nlinarith
      have h2 : (2 : ℝ) ^ 156 * t ≤ (1 / 2) ^ 34300 := by
        calc (2 : ℝ) ^ 156 * t ≤ 2 ^ 156 * (1 / 2) ^ 65536 := by gcongr
          _ = (1 / 2) ^ 65380 := by
              rw [show 65536 = 156 + 65380 by norm_num, two_pow_mul_half_pow]
          _ ≤ (1 / 2) ^ 34300 := half_pow_le (by norm_num)
      have h3 : (1 / 2 : ℝ) ^ 34300 < (1 / 2) ^ 32 * ((3 / 4) * (1 / 2) ^ 34236) := by
        have e : (1 / 2 : ℝ) ^ 34300 = (1 / 2) ^ 32 * (1 / 2) ^ 34236 * (1 / 2) ^ 32 := by
          rw [← pow_add, ← pow_add]
        rw [e]
        have hA : (0 : ℝ) < (1 / 2) ^ 32 := by positivity
        have hB : (0 : ℝ) < (1 / 2) ^ 34236 := by positivity
        have h5 : (1 / 2 : ℝ) ^ 32 < 3 / 4 := by norm_num
        have h6 := mul_lt_mul_of_pos_left h5 (mul_pos hA hB)
        calc (1 / 2 : ℝ) ^ 32 * (1 / 2) ^ 34236 * (1 / 2) ^ 32
            < (1 / 2) ^ 32 * (1 / 2) ^ 34236 * (3 / 4) := h6
          _ = (1 / 2) ^ 32 * ((3 / 4) * (1 / 2) ^ 34236) := by ring
      have h4 : (1 / 2 : ℝ) ^ 32 * ((3 / 4) * (1 / 2) ^ 34236) ≤ (1 / 2) ^ 32 * ((3 / 4) * m) := by
        gcongr
      exact lt_of_lt_of_le (lt_of_le_of_lt (h1.trans h2) h3) h4
    rw [e2]
    have n1 := neg_abs_le (cdet d (Δ + (t : ℂ) * Bm))
    have n2 := neg_abs_le (cdet (dX - d) Δ)
    have n3 := mul_lt_mul_of_pos_left hsmall ht0
    have n4 : t * ((2 ^ 155 + 2 ^ 12) * t) = 2 ^ 155 * t ^ 2 + 2 ^ 12 * t ^ 2 := by ring
    have n5 : t * (cH ^ 2 * ((3 / 4) * m)) = t * cH ^ 2 * ((3 / 4) * m) := by ring
    linarith
  -- edge vectors of the two copies
  have hdL : ‖(b - a) - d‖ ≤ 2 ^ 12 * t := by
    rw [show b - a = F.ρ L * flat t (hp.G L) d from F.X_sub L (Pc x) (Pc y)]
    calc _ ≤ 2 ^ 11 * t * ‖d‖ := F.rot_close ht0 ht E.memL d
      _ ≤ 2 ^ 11 * t * 2 := by gcongr
      _ = 2 ^ 12 * t := by ring
  have hdR : ‖(b' - a') - d‖ ≤ 2 ^ 12 * t := by
    rw [show b' - a' = F.ρ R * flat t (hp.G R) d from F.X_sub R (Pc x) (Pc y)]
    calc _ ≤ 2 ^ 11 * t * ‖d‖ := F.rot_close ht0 ht E.memR d
      _ ≤ 2 ^ 11 * t * 2 := by gcongr
      _ = 2 ^ 12 * t := by ring
  have k1 := hmain (b - a) hdL
  have k4 := hmain (b' - a') hdR
  -- the tile determinants
  have hc71 : succIn y L < 71 := corner_lt E.memL (tmem_succIn y L)
  have hc'71 : succIn x R < 71 := corner_lt E.memR (tmem_succIn x R)
  set DL := cdet (b - a) (c - a)
  set DR := cdet (a' - b') (c' - b')
  have hfac : ∀ f, 1 ≤ 1 + flatK t (hp.G f) * normSq (hp.G f) := by
    intro f; have := flatK_nonneg ht' (hp.G f); have := normSq_nonneg (hp.G f); nlinarith
  have hDL : (1 / 2 : ℝ) ^ 282 ≤ DL := by
    have h := face_cdet_ge E.memL
    rw [cdet_face_eq E.memL E.dL Pc] at h
    simp only [DL, a, b, c]
    rw [F.cdet_X E.memL]
    have := hfac L
    have : (0 : ℝ) < (1 / 2) ^ 282 := by positivity
    nlinarith
  have hDR : (1 / 2 : ℝ) ^ 282 ≤ DR := by
    have h := face_cdet_ge E.memR
    rw [cdet_face_eq E.memR E.dR Pc] at h
    simp only [DR, a', b', c']
    rw [F.cdet_X E.memR]
    have := hfac R
    have : (0 : ℝ) < (1 / 2) ^ 282 := by positivity
    nlinarith
  have hedge4 : ∀ f ∈ templateFaces, ∀ i j, tmem i f → tmem j f →
      ‖F.X f (Pc i) - F.X f (Pc j)‖ ≤ 4 := by
    intro f hf i j hi hj
    rw [F.X_sub f (Pc j) (Pc i)]
    calc _ ≤ 2 * ‖Pc i - Pc j‖ := F.rot_le ht0 ht hf _
      _ ≤ 2 * 2 := by gcongr; exact norm_Pc_sub_le (corner_lt hf hi) (corner_lt hf hj)
      _ = 4 := by ring
  obtain ⟨txL, tyL⟩ := tmem_of_hasDEdge E.dL
  obtain ⟨tyR, txR⟩ := tmem_of_hasDEdge E.dR
  have ncb : ‖c - b‖ ≤ 4 := hedge4 L E.memL _ _ (tmem_succIn y L) tyL
  have nac : ‖a - c‖ ≤ 4 := hedge4 L E.memL _ _ txL (tmem_succIn y L)
  have nca : ‖c' - a'‖ ≤ 4 := hedge4 R E.memR _ _ (tmem_succIn x R) txR
  have nbc : ‖b' - c'‖ ≤ 4 := hedge4 R E.memR _ _ tyR (tmem_succIn x R)
  have hΔn' : ‖(a + (l : ℂ) * (b - a)) - (a' + (l : ℂ) * (b' - a'))‖ ≤ t := by
    rw [norm_sub_rev]; exact hΔn
  -- smallness
  have h4t : 4 * t < (1 / 2) ^ 282 := by
    have hA : (0 : ℝ) < (1 / 2) ^ 282 := by positivity
    have h18 : (4 : ℝ) * (1 / 2) ^ 18 < 1 := by norm_num
    calc 4 * t ≤ 4 * (1 / 2) ^ 300 := by gcongr
      _ = (1 / 2) ^ 282 * (4 * (1 / 2) ^ 18) := by
          rw [show (300 : ℕ) = 282 + 18 from rfl, pow_add]; ring
      _ < (1 / 2) ^ 282 * 1 := mul_lt_mul_of_pos_left h18 hA
      _ = (1 / 2) ^ 282 := mul_one _
  have hl2 : 4 * t < 2 * l * (1 / 2) ^ 282 := by
    have hlb : (1 / 2 : ℝ) ^ 34251 ≤ l := by
      rw [hl, show (34251 : ℕ) = 34236 + 15 by norm_num, pow_add]
      rw [le_div_iff₀ (by positivity)]
      calc (1 / 2 : ℝ) ^ 34236 * (1 / 2) ^ 15 * 2 ^ 15 = (1 / 2) ^ 34236 := by
            rw [mul_assoc, ← mul_pow]; norm_num
        _ ≤ m := hmge
    have e : (1 / 2 : ℝ) ^ 34533 = (1 / 2) ^ 34251 * (1 / 2) ^ 282 := by rw [← pow_add]
    have h5 : (1 / 2 : ℝ) ^ 34533 ≤ l * (1 / 2) ^ 282 := by
      rw [e]; gcongr
    have h6 : 4 * t ≤ (1 / 2) ^ 34533 := by
      calc 4 * t ≤ 4 * (1 / 2) ^ 65536 := by gcongr
        _ = (1 / 2) ^ 65534 := by
            rw [show 65536 = 2 + 65534 by norm_num, ← two_pow_mul_half_pow 2 65534]; norm_num
        _ ≤ (1 / 2) ^ 34533 := half_pow_le (by norm_num)
    have hpos : (0 : ℝ) < l * (1 / 2) ^ 282 := by positivity
    calc 4 * t ≤ l * (1 / 2) ^ 282 := h6.trans h5
      _ < 2 * l * (1 / 2) ^ 282 := by linarith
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
      calc ‖c - b‖ * ‖Δ‖ ≤ 4 * t := mul_le_mul ncb hΔn hΔ0 (by norm_num)
        _ < (1 / 2) ^ 282 := h4t
        _ ≤ DL := hDL
        _ ≤ 2 * ((1 - l) * DL) := aux_half DL l (le_trans (by positivity) hDL) hl1)
    (by
      rw [e3]
      calc ‖a - c‖ * ‖Δ‖ ≤ 4 * t := mul_le_mul nac hΔn hΔ0 (by norm_num)
        _ < 2 * l * (1 / 2) ^ 282 := hl2
        _ ≤ 2 * (l * DL) := by
            rw [mul_assoc]; gcongr)
    (by rw [e4]; exact k4)
    (by
      rw [e5]
      calc _ ≤ 4 * t := mul_le_mul nca hΔn' (norm_nonneg _) (by norm_num)
        _ < 2 * l * (1 / 2) ^ 282 := hl2
        _ ≤ 2 * (l * DR) := by
            rw [mul_assoc]; gcongr)
    (by
      rw [e6]
      calc _ ≤ 4 * t := mul_le_mul nbc hΔn' (norm_nonneg _) (by norm_num)
        _ < (1 / 2) ^ 282 := h4t
        _ ≤ DR := hDR
        _ ≤ 2 * ((1 - l) * DR) := aux_half DR l (le_trans (by positivity) hDR) hl1)
  refine ⟨((a + (l : ℂ) * (b - a)) + (a' + (l : ℂ) * (b' - a'))) / 2, ?_, ?_⟩
  · unfold Frames.InTile
    rw [insideTri_face_iff E.memL E.dL (fun i => F.X L (Pc i))]
    exact hI1
  · unfold Frames.InTile
    rw [insideTri_face_iff E.memR E.dR (fun i => F.X R (Pc i))]
    exact hI2

end Analysis
end FlatDurer
