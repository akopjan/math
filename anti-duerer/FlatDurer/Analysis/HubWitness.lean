module

public import FlatDurer.Analysis.Witness

public section

/-!
# Analysis: the hub witness forces an overlap
-/

namespace FlatDurer
namespace Analysis

open Complex

/-- A rational vector as a complex number. -/
@[expose] noncomputable def qc (a : ℚ × ℚ) : ℂ := ⟨((a.1 : ℚ) : ℝ), ((a.2 : ℚ) : ℝ)⟩

theorem qc_add2 (a b : ℚ × ℚ) : qc (add2 a b) = qc a + qc b := by
  apply Complex.ext <;> simp [qc, add2]

theorem qc_zero : qc (0, 0) = 0 := by apply Complex.ext <;> simp [qc]

theorem qc_smul2 (c : ℚ) (a : ℚ × ℚ) : qc (smul2 c a) = (((c : ℚ) : ℝ) : ℂ) * qc a := by
  apply Complex.ext <;> simp [qc, smul2]

theorem qc_J2 (a : ℚ × ℚ) : qc (J2 a) = I * qc a := by
  apply Complex.ext <;> simp [qc, J2]

theorem qc_sub_tP (i j : ℕ) : qc (sub2 (tP i) (tP j)) = Pc i - Pc j := by
  apply Complex.ext <;> simp [qc, sub2, Pc]

theorem qc_foldr (l : List (ℚ × ℚ)) : qc (l.foldr add2 (0, 0)) = (l.map qc).sum := by
  induction l with
  | nil => simp [qc_zero]
  | cons x l ih => simp [qc_add2, ih]

theorem qc_foldr_filter (l : List ℕ) (p : ℕ → Bool) (g : ℕ → ℚ × ℚ) :
    qc (((l.filter p).map g).foldr add2 (0, 0)) =
      (l.map fun v => if p v = true then qc (g v) else 0).sum := by
  rw [qc_foldr, List.map_map]
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.filter_cons]
    split_ifs with h
    · rw [List.map_cons, List.sum_cons, ih]; simp [h]
    · rw [ih]; simp [h]

theorem cdet_qc (a b : ℚ × ℚ) : ((det2 a b : ℚ) : ℝ) = cdet (qc a) (qc b) := by
  simp [det2, cdet, qc]

/-- Complex subtree moment `I Σ_{z∈S_v} κ_z (P_z − P_r)`. -/
@[expose] noncomputable def momC (par : ℕ → ℕ) (v : ℕ) : ℂ :=
  I * ∑ z ∈ Sx par v, ((kappa z : ℝ) : ℂ) * (Pc z - Pc 3)

theorem qc_subtreeMoment (par : ℕ → ℕ) (v : ℕ) : qc (subtreeMoment par v) = momC par v := by
  unfold subtreeMoment momC
  rw [qc_J2, qc_foldr, List.map_map]
  congr 1
  have hnd : ((List.range 71).filter fun z => decide (3 ≤ z) && ancB par v z).Nodup :=
    List.nodup_range.filter _
  rw [← List.sum_toFinset _ hnd]
  have e : ((List.range 71).filter fun z => decide (3 ≤ z) && ancB par v z).toFinset = Sx par v := by
    ext z; simp [Sx]
  rw [e]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Function.comp, qc_smul2, qc_sub_tP, hub]

/-- Contribution of a spoke. -/
@[expose] noncomputable def spokeC (par : ℕ → ℕ) (v : ℕ) : ℂ :=
  if par v = 3 ∧ 3 ≤ v then momC par v else 0

theorem qc_hubD_arc {par : ℕ → ℕ} (h : par hub ∈ hubArc) :
    qc (hubD par) = -(spokeC par 0 + spokeC par 15 + spokeC par 48 + spokeC par 49 +
      spokeC par 47 + spokeC par 16 + spokeC par 50 + spokeC par 52 + spokeC par 51 +
      spokeC par 2) := by
  unfold hubD
  simp only [h, ↓reduceIte]
  rw [qc_smul2, qc_foldr_filter]
  simp [hubSpokes, hubArc, hub, spokeC, qc_subtreeMoment]
  ring

theorem qc_hubD_notArc {par : ℕ → ℕ} (h : par hub ∉ hubArc) :
    qc (hubD par) = spokeC par 4 + spokeC par 5 + spokeC par 1 + spokeC par 11 +
      spokeC par 17 + spokeC par 14 := by
  unfold hubD
  simp only [h, ↓reduceIte]
  rw [qc_foldr_filter]
  simp [hubArc, hub, spokeC, qc_subtreeMoment]
  ring


variable {hp : HParams} {t : ℝ} {par : ℕ → ℕ}

theorem Frames.B_at (F : Frames hp t par) (z w : ℕ) :
    F.B z w (Pc z) = F.U (leftFace z w) (Pc z) - F.U (leftFace w z) (Pc z) := by
  simp [Frames.B]

theorem Frames.norm_U_le (F : Frames hp t par) (ht0 : 0 < t) {f : ℕ × ℕ × ℕ}
    (hf : f ∈ templateFaces) {p : ℂ} (hp1 : ‖p‖ ≤ 1) : ‖F.U f p‖ ≤ 2 ^ 12 := by
  have hG := hp.norm_G_le hf
  have h1 : ‖((1 / 2 * cdot (hp.G f) p : ℝ) : ℂ) * hp.G f‖ ≤ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have := abs_cdot_le (hp.G f) p
    have h2 : |cdot (hp.G f) p| ≤ 2 := by
      calc _ ≤ ‖hp.G f‖ * ‖p‖ := this
        _ ≤ 2 * 1 := by gcongr
        _ = 2 := by ring
    calc |(1 / 2 : ℝ)| * |cdot (hp.G f) p| * ‖hp.G f‖ ≤ 1 / 2 * 2 * 2 := by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; gcongr
      _ = 2 := by norm_num
  have h2 : ‖F.τ f / t‖ ≤ 2 ^ 11 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, div_le_iff₀ ht0]
    exact F.hτ f hf
  have h3 : ‖((F.ω f : ℝ) : ℂ) * I * p‖ ≤ 2 ^ 10 := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hω : |F.ω f| ≤ 2 ^ 10 := by
      simp only [Frames.ω]
      rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
      have := Complex.abs_im_le_norm (F.ρ f - 1)
      simp only [sub_im, one_im, sub_zero] at this
      exact this.trans (F.hρ1 f hf)
    calc |F.ω f| * ‖p‖ ≤ 2 ^ 10 * 1 := by gcongr
      _ = 2 ^ 10 := by ring
  simp only [Frames.U]
  calc _ ≤ ‖((1 / 2 * cdot (hp.G f) p : ℝ) : ℂ) * hp.G f + F.τ f / t‖ +
        ‖((F.ω f : ℝ) : ℂ) * I * p‖ := norm_add_le _ _
    _ ≤ (‖((1 / 2 * cdot (hp.G f) p : ℝ) : ℂ) * hp.G f‖ + ‖F.τ f / t‖) +
        ‖((F.ω f : ℝ) : ℂ) * I * p‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (2 + 2 ^ 11) + 2 ^ 10 := by gcongr
    _ ≤ 2 ^ 12 := by norm_num

theorem Frames.spoke_bound (F : Frames hp t par) (ht0 : 0 < t) (ht : t ≤ (1 / 2) ^ 65536)
    (hpar : IsRimForest par) {w : ℕ} (hw : tEdgeB 3 w = true) (hne : par 3 ≠ w) :
    ‖F.B 3 w (Pc 3) - ((cH ^ 2 : ℝ) : ℂ) * spokeC par w‖ ≤ 2 ^ 153 * t := by
  have hw71 := (tEdgeB_lt hw).2.1
  have hP3 : ‖Pc 3‖ ≤ 1 := norm_Pc_le (by norm_num)
  unfold spokeC
  split_ifs with hc
  · obtain ⟨hpw, hw3⟩ := hc
    have hwi : tInterior w := ⟨hw3, hw71⟩
    have hs := F.subtree ht0 ht hpar hwi hP3
    rw [hpw] at hs
    have ha := F.B_antisymm (tIntEdgeB_of_interior hw3 (by rw [tEdgeB_comm]; exact hw)) (Pc 3)
    rw [ha]
    have hsum : ∑ z ∈ Sx par w, ((kappa z : ℝ) : ℂ) * (Pc z - Pc 3) =
        -∑ z ∈ Sx par w, ((kappa z : ℝ) : ℂ) * (Pc 3 - Pc z) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro z _; ring
    have e : -F.B w 3 (Pc 3) - ((cH ^ 2 : ℝ) : ℂ) * momC par w =
        -(F.B w 3 (Pc 3) - ((cH ^ 2 : ℝ) : ℂ) * I *
          ∑ z ∈ Sx par w, ((kappa z : ℝ) : ℂ) * (Pc 3 - Pc z)) := by
      simp only [momC]; rw [hsum]; ring
    rw [e, norm_neg]
    exact hs
  · have hnp : ¬ IsParentEdge par 3 w := by
      rintro (⟨-, h⟩ | ⟨hwi, h⟩)
      · exact hne h
      · exact hc ⟨h, hwi.1⟩
    have hb := F.hinge_B ht0 ht (tIntEdgeB_of_interior le_rfl hw) hnp hP3
    rw [mul_zero, sub_zero]
    calc _ ≤ 2 ^ 140 * t := hb
      _ ≤ 2 ^ 153 * t := by gcongr <;> norm_num

theorem norm_list_sum_le' (l : List ℕ) (E : ℕ → ℂ) (C : ℝ) (h : ∀ w ∈ l, ‖E w‖ ≤ C) :
    ‖(l.map E).sum‖ ≤ l.length * C := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h x (by simp)
    have h2 := ih (fun w hw => h w (by simp [hw]))
    calc _ ≤ ‖E x‖ + ‖(l.map E).sum‖ := norm_add_le _ _
      _ ≤ C + l.length * C := add_le_add h1 h2
      _ = ((l.length + 1 : ℕ) : ℝ) * C := by push_cast; ring

theorem Frames.hub_approx (F : Frames hp t par) (ht0 : 0 < t) (ht : t ≤ (1 / 2) ^ 65536)
    (hpar : IsRimForest par) :
    ‖(F.U (3, 14, 15) (Pc 3) - F.U (0, 4, 3) (Pc 3)) - ((cH ^ 2 : ℝ) : ℂ) * qc (hubD par)‖ ≤
      2 ^ 157 * t := by
  have f1 : leftFace 4 3 = leftFace 3 0 := hub_fan 0 (by norm_num)
  have f2 : leftFace 5 3 = leftFace 3 4 := hub_fan 1 (by norm_num)
  have f3 : leftFace 1 3 = leftFace 3 5 := hub_fan 2 (by norm_num)
  have f4 : leftFace 11 3 = leftFace 3 1 := hub_fan 3 (by norm_num)
  have f5 : leftFace 17 3 = leftFace 3 11 := hub_fan 4 (by norm_num)
  have f6 : leftFace 14 3 = leftFace 3 17 := hub_fan 5 (by norm_num)
  have htel : F.B 3 4 (Pc 3) + F.B 3 5 (Pc 3) + F.B 3 1 (Pc 3) + F.B 3 11 (Pc 3) +
      F.B 3 17 (Pc 3) + F.B 3 14 (Pc 3) = F.U (3, 14, 15) (Pc 3) - F.U (0, 4, 3) (Pc 3) := by
    simp only [Frames.B_at]
    rw [f1, f2, f3, f4, f5, f6, hub_faces.1, hub_faces.2]
    ring
  have hperm : (nbrs 3).Perm hubSpokes := List.isPerm_iff.mp hub_nbrs
  have hsum : ((hubSpokes.map fun w => F.B 3 w (Pc 3))).sum = 0 := by
    rw [← (hperm.map _).sum_eq, F.vertex_identity ⟨le_rfl, by norm_num⟩ (Pc 3)]
    simp
  simp only [hubSpokes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsum
  have hsp : ∀ w ∈ hubSpokes, tEdgeB 3 w = true := fun w hw =>
    mem_nbrs.mp (hperm.mem_iff.mpr hw)
  set E : ℕ → ℂ := fun w => F.B 3 w (Pc 3) - ((cH ^ 2 : ℝ) : ℂ) * spokeC par w with hE
  by_cases h : par hub ∈ hubArc
  · rw [qc_hubD_arc h]
    set rest : List ℕ := [0, 15, 48, 49, 47, 16, 50, 52, 51, 2] with hrest
    have hb : ∀ w ∈ rest, ‖E w‖ ≤ 2 ^ 153 * t := by
      intro w hw
      have hw' : w ∈ hubSpokes := by
        simp only [hrest, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hna : w ∉ hubArc := by
        simp only [hrest, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact F.spoke_bound ht0 ht hpar (hsp w hw') (fun h0 => hna (h0 ▸ h))
    have e : (F.U (3, 14, 15) (Pc 3) - F.U (0, 4, 3) (Pc 3)) - ((cH ^ 2 : ℝ) : ℂ) *
        -(spokeC par 0 + spokeC par 15 + spokeC par 48 + spokeC par 49 +
        spokeC par 47 + spokeC par 16 + spokeC par 50 + spokeC par 52 + spokeC par 51 +
        spokeC par 2) = -(rest.map E).sum := by
      simp only [hrest, hE, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      linear_combination -htel + hsum
    rw [e, norm_neg]
    calc _ ≤ rest.length * (2 ^ 153 * t) := norm_list_sum_le' rest E _ hb
      _ ≤ 2 ^ 157 * t := by simp only [hrest, List.length_cons, List.length_nil]; norm_num; nlinarith
  · rw [qc_hubD_notArc h]
    set arc : List ℕ := [4, 5, 1, 11, 17, 14] with harc
    have hb : ∀ w ∈ arc, ‖E w‖ ≤ 2 ^ 153 * t := by
      intro w hw
      have hw' : w ∈ hubSpokes := by
        simp only [harc, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have ha : w ∈ hubArc := hw
      exact F.spoke_bound ht0 ht hpar (hsp w hw') (fun h0 => h (h0 ▸ ha))
    have e : (F.U (3, 14, 15) (Pc 3) - F.U (0, 4, 3) (Pc 3)) - ((cH ^ 2 : ℝ) : ℂ) *
        (spokeC par 4 + spokeC par 5 + spokeC par 1 + spokeC par 11 +
        spokeC par 17 + spokeC par 14) = (arc.map E).sum := by
      simp only [harc, hE, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      linear_combination -htel
    rw [e]
    calc _ ≤ arc.length * (2 ^ 153 * t) := norm_list_sum_le' arc E _ hb
      _ ≤ 2 ^ 157 * t := by simp only [harc, List.length_cons, List.length_nil]; norm_num; nlinarith

/-! ## Geometry helpers -/

theorem bary (A B C q : ℂ) (la lb lc : ℝ) (h : la + lb + lc = 1)
    (hq : q = (la : ℂ) * A + (lb : ℂ) * B + (lc : ℂ) * C) :
    cdet (B - A) (q - A) = lc * cdet (B - A) (C - A) ∧
      cdet (C - B) (q - B) = la * cdet (B - A) (C - A) ∧
      cdet (A - C) (q - C) = lb * cdet (B - A) (C - A) := by
  have hla : la = 1 - lb - lc := by linarith
  subst hq hla
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [cdet, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im]; ring

theorem cdet_decomp (u v w : ℂ) :
    ((cdet u v : ℝ) : ℂ) * w = ((cdet w v : ℝ) : ℂ) * u + ((cdet u w : ℝ) : ℂ) * v := by
  apply Complex.ext <;>
  · simp only [cdet, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]; ring

theorem det_pert {u v w : ℂ} {M : ℝ} (hu : ‖u‖ ≤ 4) (h : 4 * ‖w - v‖ < M) (hM : M ≤ cdet u v) :
    0 < cdet u w := by
  have e : cdet u w = cdet u v + cdet u (w - v) := by rw [← cdet_add_right]; ring_nf
  have b := abs_cdet_le u (w - v)
  have b2 : ‖u‖ * ‖w - v‖ ≤ 4 * ‖w - v‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  have := neg_abs_le (cdet u (w - v))
  linarith

theorem hub_K_ge : (1 / 2 : ℚ) ^ 60 ≤ det2 (sub2 (tP hub) (tP 14)) (sub2 (tP 4) (tP hub)) := by
  decide +kernel

theorem hub_faces_mem : ((0 : ℕ), (4 : ℕ), (3 : ℕ)) ∈ templateFaces ∧
    ((3 : ℕ), (14 : ℕ), (15 : ℕ)) ∈ templateFaces := by
  decide +kernel

theorem tpow {t : ℝ} (ht : t ≤ (1 / 2) ^ 65536) {a b : ℕ} (hab : a + b ≤ 65536) :
    (2 : ℝ) ^ a * t ≤ (1 / 2) ^ b := by
  have e := two_pow_mul_half_pow a (65536 - a)
  rw [show a + (65536 - a) = 65536 by omega] at e
  calc (2 : ℝ) ^ a * t ≤ 2 ^ a * (1 / 2) ^ 65536 := by gcongr
    _ = (1 / 2) ^ (65536 - a) := e
    _ ≤ (1 / 2) ^ b := half_pow_le (by omega)

theorem hub_final_num {t : ℝ} (ht0 : 0 < t) (ht : t ≤ (1 / 2) ^ 65536) :
    2 ^ 161 * t ^ 2 < t * ((1 / 2) ^ 34272 * (1 / 2) ^ 282) := by
  have h1 : (2 : ℝ) ^ 161 * t ≤ (1 / 2) ^ 34555 := tpow ht (by norm_num)
  have h2 : (1 / 2 : ℝ) ^ 34555 < (1 / 2) ^ 34272 * (1 / 2) ^ 282 := by
    rw [← pow_add, show (34555 : ℕ) = 34272 + 282 + 1 by norm_num, pow_succ]
    exact mul_lt_of_lt_one_right (by positivity) (by norm_num)
  have h3 := mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 h2) ht0
  calc (2 : ℝ) ^ 161 * t ^ 2 = t * (2 ^ 161 * t) := by ring
    _ < _ := h3

set_option maxHeartbeats 4000000 in
/-- Hub witness. -/
theorem Frames.hub_overlap (F : Frames hp t par) (ht0 : 0 < t) (ht : t ≤ (1 / 2) ^ 65536)
    (hpar : IsRimForest par) (hw : hubWitness par) :
    ∃ y, F.InTile (0, 4, 3) y ∧ F.InTile (3, 14, 15) y := by
  have ht' : 0 ≤ t := ht0.le
  obtain ⟨hF, hF'⟩ := hub_faces_mem
  have happ := F.hub_approx ht0 ht hpar
  obtain ⟨hm1, hm2⟩ := hub_margin hw
  rw [cdet_qc, qc_sub_tP] at hm1
  rw [cdet_qc, qc_sub_tP] at hm2
  simp only [hub] at hm1 hm2
  have hK : (1 / 2 : ℝ) ^ 60 ≤ cdet (Pc 3 - Pc 14) (Pc 4 - Pc 3) := by
    have h' := (Rat.cast_le (K := ℝ)).mpr hub_K_ge
    rw [cdet_qc, qc_sub_tP, qc_sub_tP] at h'
    push_cast at h'
    simpa only [hub] using h'
  generalize qc (hubD par) = D at happ hm1 hm2
  have hmge := mEdge_ge
  have hm0 := mEdge_pos
  have hm1' : mEdge ≤ 1 := by
    have h1 : (1 : ℝ) ≤ kappaDen := Nat.one_le_cast.mpr kappaDen_pos
    have h2 : (1 : ℝ) ≤ 2 ^ 336 := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ kappaDen * 2 ^ 336 := one_le_mul_of_one_le_of_one_le h1 h2
    simp only [mEdge]
    rw [div_le_one (lt_of_lt_of_le one_pos h3)]
    exact h3
  generalize mEdge = m at hm1 hm2 hmge hm0 hm1'
  have hc : cH ^ 2 = (1 / 2 : ℝ) ^ 32 := cH_sq
  -- small numeric facts
  have n157 : (2 : ℝ) ^ 157 * t ≤ 1 := by simpa using tpow ht (a := 157) (b := 0) (by norm_num)
  have n77 : (2 : ℝ) ^ 77 * t ≤ 1 / 2 := by simpa using tpow ht (a := 77) (b := 1) (by norm_num)
  have nfin := hub_final_num ht0 ht
  -- norms of template vectors
  have nP : ∀ i j : ℕ, i < 71 → j < 71 → ‖Pc i - Pc j‖ ≤ 2 := fun i j hi hj => norm_Pc_sub_le hi hj
  have n0 := nP 0 3 (by norm_num) (by norm_num)
  have n4 := nP 4 3 (by norm_num) (by norm_num)
  have n14 := nP 14 3 (by norm_num) (by norm_num)
  have n15 := nP 15 3 (by norm_num) (by norm_num)
  have ne1 := nP 3 14 (by norm_num) (by norm_num)
  have n015 := nP 0 15 (by norm_num) (by norm_num)
  have hP3 : ‖Pc 3‖ ≤ 1 := norm_Pc_le (by norm_num)
  -- the displacement field
  obtain ⟨Dc, hDc⟩ : ∃ Dc : ℂ, Dc = ((cH ^ 2 : ℝ) : ℂ) * D := ⟨_, rfl⟩
  rw [← hDc] at happ
  have hDcn : ‖Dc‖ ≤ 2 ^ 14 := by
    have hU1 := F.norm_U_le ht0 hF hP3
    have hU2 := F.norm_U_le ht0 hF' hP3
    calc ‖Dc‖ = ‖(F.U (3, 14, 15) (Pc 3) - F.U (0, 4, 3) (Pc 3)) -
          ((F.U (3, 14, 15) (Pc 3) - F.U (0, 4, 3) (Pc 3)) - Dc)‖ := by ring_nf
      _ ≤ ‖F.U (3, 14, 15) (Pc 3) - F.U (0, 4, 3) (Pc 3)‖ +
          ‖(F.U (3, 14, 15) (Pc 3) - F.U (0, 4, 3) (Pc 3)) - Dc‖ := norm_sub_le _ _
      _ ≤ (2 ^ 12 + 2 ^ 12) + 2 ^ 157 * t := add_le_add ((norm_sub_le _ _).trans
          (add_le_add hU2 hU1)) happ
      _ ≤ 2 ^ 14 := by linarith
  -- cone decomposition
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (1 / 2) ^ 32 * m * (1 / 2) ^ 4 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεge : (1 / 2 : ℝ) ^ 34272 ≤ ε := by
    rw [hε, show (34272 : ℕ) = 32 + 34236 + 4 by norm_num, pow_add, pow_add]
    gcongr
  have hε1 : ε ≤ 1 := by
    rw [hε]
    calc (1 / 2 : ℝ) ^ 32 * m * (1 / 2) ^ 4 ≤ (1 / 2) ^ 32 * 1 * (1 / 2) ^ 4 := by gcongr
      _ ≤ 1 := by norm_num
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = cdet (Pc 3 - Pc 14) (Pc 4 - Pc 3) := ⟨_, rfl⟩
  rw [← hKdef] at hK
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hK4 : K ≤ 4 := by
    rw [hKdef]
    calc _ ≤ |cdet (Pc 3 - Pc 14) (Pc 4 - Pc 3)| := le_abs_self _
      _ ≤ ‖Pc 3 - Pc 14‖ * ‖Pc 4 - Pc 3‖ := abs_cdet_le _ _
      _ ≤ 2 * 2 := by gcongr
      _ = 4 := by norm_num
  obtain ⟨W, hW⟩ : ∃ W : ℂ, W = Dc - (ε : ℂ) * (Pc 0 - Pc 15) := ⟨_, rfl⟩
  have hWn : ‖W‖ ≤ 2 ^ 15 := by
    rw [hW]
    calc _ ≤ ‖Dc‖ + ‖(ε : ℂ) * (Pc 0 - Pc 15)‖ := norm_sub_le _ _
      _ = ‖Dc‖ + ε * ‖Pc 0 - Pc 15‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
      _ ≤ 2 ^ 14 + 1 * 2 := by gcongr
      _ ≤ 2 ^ 15 := by norm_num
  have hWa : cdet W (Pc 4 - Pc 3) =
      cH ^ 2 * cdet D (Pc 4 - Pc 3) - ε * cdet (Pc 0 - Pc 15) (Pc 4 - Pc 3) := by
    rw [hW, hDc, cdet_sub_left, cdet_smul_left, cdet_smul_left]
  have hWb : cdet (Pc 3 - Pc 14) W =
      cH ^ 2 * cdet (Pc 3 - Pc 14) D - ε * cdet (Pc 3 - Pc 14) (Pc 0 - Pc 15) := by
    rw [hW, hDc, cdet_sub_right, cdet_smul_right, cdet_smul_right]
  have b1 : |cdet (Pc 0 - Pc 15) (Pc 4 - Pc 3)| ≤ 4 := by
    calc _ ≤ ‖Pc 0 - Pc 15‖ * ‖Pc 4 - Pc 3‖ := abs_cdet_le _ _
      _ ≤ 2 * 2 := by gcongr
      _ = 4 := by norm_num
  have b2 : |cdet (Pc 3 - Pc 14) (Pc 0 - Pc 15)| ≤ 4 := by
    calc _ ≤ ‖Pc 3 - Pc 14‖ * ‖Pc 0 - Pc 15‖ := abs_cdet_le _ _
      _ ≤ 2 * 2 := by gcongr
      _ = 4 := by norm_num
  have b3 : |cdet W (Pc 4 - Pc 3)| ≤ 2 ^ 16 := by
    calc _ ≤ ‖W‖ * ‖Pc 4 - Pc 3‖ := abs_cdet_le _ _
      _ ≤ 2 ^ 15 * 2 := by gcongr
      _ = 2 ^ 16 := by norm_num
  have b4 : |cdet (Pc 3 - Pc 14) W| ≤ 2 ^ 16 := by
    calc _ ≤ ‖Pc 3 - Pc 14‖ * ‖W‖ := abs_cdet_le _ _
      _ ≤ 2 * 2 ^ 15 := by gcongr
      _ = 2 ^ 16 := by norm_num
  have hK76 : (2 : ℝ) ^ 16 ≤ 2 ^ 76 * K := by
    calc (2 : ℝ) ^ 16 = 2 ^ 76 * (1 / 2) ^ 60 := by norm_num
      _ ≤ 2 ^ 76 * K := by gcongr
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = cdet W (Pc 4 - Pc 3) / K := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = cdet (Pc 3 - Pc 14) W / K := ⟨_, rfl⟩
  have hαge : ε ≤ α := by
    rw [hα, le_div_iff₀ hK0, hWa, hc]
    have := neg_abs_le (cdet (Pc 0 - Pc 15) (Pc 4 - Pc 3))
    have h4 : ε * K ≤ ε * 4 := mul_le_mul_of_nonneg_left hK4 hε0.le
    have h5 : (1 / 2 : ℝ) ^ 32 * m ≤ (1 / 2) ^ 32 * cdet D (Pc 4 - Pc 3) := by gcongr
    have h6 : ε * cdet (Pc 0 - Pc 15) (Pc 4 - Pc 3) ≤ ε * 4 :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans b1) hε0.le
    rw [hε] at h4 h6 ⊢
    linarith
  have hβge : ε ≤ β := by
    rw [hβ, le_div_iff₀ hK0, hWb, hc]
    have h4 : ε * K ≤ ε * 4 := mul_le_mul_of_nonneg_left hK4 hε0.le
    have h5 : (1 / 2 : ℝ) ^ 32 * m ≤ (1 / 2) ^ 32 * cdet (Pc 3 - Pc 14) D := by gcongr
    have h6 : ε * cdet (Pc 3 - Pc 14) (Pc 0 - Pc 15) ≤ ε * 4 :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans b2) hε0.le
    rw [hε] at h4 h6 ⊢
    linarith
  have hαle : α ≤ 2 ^ 76 := by
    rw [hα, div_le_iff₀ hK0]
    linarith [le_abs_self (cdet W (Pc 4 - Pc 3))]
  have hβle : β ≤ 2 ^ 76 := by
    rw [hβ, div_le_iff₀ hK0]
    linarith [le_abs_self (cdet (Pc 3 - Pc 14) W)]
  have hdec : W = (β : ℂ) * (Pc 4 - Pc 3) + (α : ℂ) * (Pc 3 - Pc 14) := by
    have h := cdet_decomp (Pc 3 - Pc 14) (Pc 4 - Pc 3) W
    rw [← hKdef] at h
    have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK0.ne'
    apply mul_left_cancel₀ hKc
    rw [h, hα, hβ]
    push_cast
    field_simp
    ring
  -- the two offsets
  obtain ⟨c1, hc1⟩ : ∃ c : ℂ, c = (ε : ℂ) * (Pc 0 - Pc 3) + (β : ℂ) * (Pc 4 - Pc 3) := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : ℂ, c = (ε : ℂ) * (Pc 15 - Pc 3) + (α : ℂ) * (Pc 14 - Pc 3) :=
    ⟨_, rfl⟩
  have hc12 : c1 - c2 = Dc := by
    rw [hc1, hc2]
    linear_combination hW - hdec
  have hc1n : ‖c1‖ ≤ 2 ^ 78 := by
    rw [hc1]
    calc _ ≤ ‖(ε : ℂ) * (Pc 0 - Pc 3)‖ + ‖(β : ℂ) * (Pc 4 - Pc 3)‖ := norm_add_le _ _
      _ = ε * ‖Pc 0 - Pc 3‖ + β * ‖Pc 4 - Pc 3‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos hε0, abs_of_pos (lt_of_lt_of_le hε0 hβge)]
      _ ≤ 1 * 2 + 2 ^ 76 * 2 := by gcongr
      _ ≤ 2 ^ 78 := by norm_num
  have hc2n : ‖c2‖ ≤ 2 ^ 78 := by
    rw [hc2]
    calc _ ≤ ‖(ε : ℂ) * (Pc 15 - Pc 3)‖ + ‖(α : ℂ) * (Pc 14 - Pc 3)‖ := norm_add_le _ _
      _ = ε * ‖Pc 15 - Pc 3‖ + α * ‖Pc 14 - Pc 3‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos hε0, abs_of_pos (lt_of_lt_of_le hε0 hαge)]
      _ ≤ 1 * 2 + 2 ^ 76 * 2 := by gcongr
      _ ≤ 2 ^ 78 := by norm_num
  have htε : t * ε + t * β ≤ 1 / 2 := by
    have : t * ε + t * β ≤ t * (1 + 2 ^ 76) := by
      rw [← mul_add]; gcongr
    nlinarith
  have htα : t * ε + t * α ≤ 1 / 2 := by
    have : t * ε + t * α ≤ t * (1 + 2 ^ 76) := by
      rw [← mul_add]; gcongr
    nlinarith
  -- the point
  obtain ⟨q, hq⟩ : ∃ q : ℂ, q = Pc 3 + (t : ℂ) * c1 := ⟨_, rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q : ℂ, q = Pc 3 + (t : ℂ) * c2 := ⟨_, rfl⟩
  have hfac : ∀ f, 1 ≤ 1 + flatK t (hp.G f) * normSq (hp.G f) := by
    intro f; have := flatK_nonneg ht' (hp.G f); have := normSq_nonneg (hp.G f); nlinarith
  refine ⟨F.X (0, 4, 3) q, ?_, ?_⟩
  · -- tile F: exact
    have hDF := face_cdet_ge hF
    simp only at hDF
    obtain ⟨e1, e2, e3⟩ := bary (Pc 0) (Pc 4) (Pc 3) q (t * ε) (t * β) (1 - t * ε - t * β)
      (by ring) (by rw [hq, hc1]; push_cast; ring)
    have hf := hfac (0, 4, 3)
    have hDF0 : 0 < cdet (Pc 4 - Pc 0) (Pc 3 - Pc 0) := lt_of_lt_of_le (by positivity) hDF
    have hβ0 : 0 < β := lt_of_lt_of_le hε0 hβge
    show InsideTri (F.X (0, 4, 3) (Pc 0)) (F.X (0, 4, 3) (Pc 4)) (F.X (0, 4, 3) (Pc 3))
      (F.X (0, 4, 3) q)
    left
    refine ⟨?_, ?_, ?_⟩
    · rw [F.cdet_X hF, e1]
      have : 0 < 1 - t * ε - t * β := by linarith
      positivity
    · rw [F.cdet_X hF, e2]; positivity
    · rw [F.cdet_X hF, e3]; positivity
  · -- tile F': perturbation
    have hDF := face_cdet_ge hF'
    simp only at hDF
    obtain ⟨e1, e2, e3⟩ := bary (Pc 3) (Pc 14) (Pc 15) q' (1 - t * ε - t * α) (t * α) (t * ε)
      (by ring) (by rw [hq', hc2]; push_cast; ring)
    have hf := hfac (3, 14, 15)
    have hα0 : 0 < α := lt_of_lt_of_le hε0 hαge
    -- distance between the two candidate points
    have hY : ‖F.X (0, 4, 3) q - F.X (3, 14, 15) q'‖ ≤ 2 ^ 159 * t ^ 2 := by
      have htne : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      have hX : ∀ f p, F.X f p = p + (t : ℂ) * F.V f p := by
        intro f p; simp only [Frames.V]; field_simp; ring
      have r1 := F.rot_close ht0 ht hF ((t : ℂ) * c1)
      have r2 := F.rot_close ht0 ht hF' ((t : ℂ) * c2)
      have v1 := F.V_sub_U ht0 ht hF hP3
      have v2 := F.V_sub_U ht0 ht hF' hP3
      have s1 := F.X_sub (0, 4, 3) (Pc 3) q
      have s2 := F.X_sub (3, 14, 15) (Pc 3) q'
      rw [show q - Pc 3 = (t : ℂ) * c1 by rw [hq]; ring] at s1
      rw [show q' - Pc 3 = (t : ℂ) * c2 by rw [hq']; ring] at s2
      have h1 := hX (0, 4, 3) (Pc 3)
      have h2 := hX (3, 14, 15) (Pc 3)
      set A1 := F.ρ (0, 4, 3) * flat t (hp.G (0, 4, 3)) ((t : ℂ) * c1)
      set A2 := F.ρ (3, 14, 15) * flat t (hp.G (3, 14, 15)) ((t : ℂ) * c2)
      set V1 := F.V (0, 4, 3) (Pc 3)
      set V2 := F.V (3, 14, 15) (Pc 3)
      set U1 := F.U (0, 4, 3) (Pc 3)
      set U2 := F.U (3, 14, 15) (Pc 3)
      have e : F.X (0, 4, 3) q - F.X (3, 14, 15) q' =
          (A1 - (t : ℂ) * c1) - (A2 - (t : ℂ) * c2) -
            (t : ℂ) * ((V2 - U2) - (V1 - U1) + ((U2 - U1) - Dc)) := by
        have := hc12
        linear_combination s1 - s2 + h1 - h2 + (t : ℂ) * hc12
      rw [e]
      have ntc1 : ‖(t : ℂ) * c1‖ ≤ t * 2 ^ 78 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; gcongr
      have ntc2 : ‖(t : ℂ) * c2‖ ≤ t * 2 ^ 78 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; gcongr
      have k1 : ‖A1 - (t : ℂ) * c1‖ ≤ 2 ^ 89 * t ^ 2 := by
        calc _ ≤ 2 ^ 11 * t * ‖(t : ℂ) * c1‖ := r1
          _ ≤ 2 ^ 11 * t * (t * 2 ^ 78) := by gcongr
          _ = 2 ^ 89 * t ^ 2 := by ring
      have k2 : ‖A2 - (t : ℂ) * c2‖ ≤ 2 ^ 89 * t ^ 2 := by
        calc _ ≤ 2 ^ 11 * t * ‖(t : ℂ) * c2‖ := r2
          _ ≤ 2 ^ 11 * t * (t * 2 ^ 78) := by gcongr
          _ = 2 ^ 89 * t ^ 2 := by ring
      have k3 : ‖(t : ℂ) * ((V2 - U2) - (V1 - U1) + ((U2 - U1) - Dc))‖ ≤
          t * (2 ^ 20 * t + 2 ^ 20 * t + 2 ^ 157 * t) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
        gcongr
        exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add v2 v1)) happ)
      calc _ ≤ ‖(A1 - (t : ℂ) * c1) - (A2 - (t : ℂ) * c2)‖ +
            ‖(t : ℂ) * ((V2 - U2) - (V1 - U1) + ((U2 - U1) - Dc))‖ := norm_sub_le _ _
        _ ≤ (‖A1 - (t : ℂ) * c1‖ + ‖A2 - (t : ℂ) * c2‖) +
            ‖(t : ℂ) * ((V2 - U2) - (V1 - U1) + ((U2 - U1) - Dc))‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ (2 ^ 89 * t ^ 2 + 2 ^ 89 * t ^ 2) + t * (2 ^ 20 * t + 2 ^ 20 * t + 2 ^ 157 * t) := by
            gcongr
        _ ≤ 2 ^ 159 * t ^ 2 := by nlinarith
    have hedge : ∀ i j, tmem i (3, 14, 15) → tmem j (3, 14, 15) →
        ‖F.X (3, 14, 15) (Pc i) - F.X (3, 14, 15) (Pc j)‖ ≤ 4 := by
      intro i j hi hj
      rw [F.X_sub (3, 14, 15) (Pc j) (Pc i)]
      calc _ ≤ 2 * ‖Pc i - Pc j‖ := F.rot_le ht0 ht hF' _
        _ ≤ 2 * 2 := by gcongr; exact norm_Pc_sub_le (corner_lt hF' hi) (corner_lt hF' hj)
        _ = 4 := by ring
    have m3 : tmem 3 (3, 14, 15) := Or.inl rfl
    have m14 : tmem 14 (3, 14, 15) := Or.inr (Or.inl rfl)
    have m15 : tmem 15 (3, 14, 15) := Or.inr (Or.inr rfl)
    set L := t * ((1 / 2 : ℝ) ^ 34272 * (1 / 2) ^ 282) with hL
    have h4Y : 4 * ‖F.X (0, 4, 3) q - F.X (3, 14, 15) q'‖ < L := by
      calc _ ≤ 4 * (2 ^ 159 * t ^ 2) := by gcongr
        _ = 2 ^ 161 * t ^ 2 := by ring
        _ < L := nfin
    have hD0 : 0 ≤ cdet (Pc 14 - Pc 3) (Pc 15 - Pc 3) := le_trans (by positivity) hDF
    have hLε : L ≤ t * ε * cdet (Pc 14 - Pc 3) (Pc 15 - Pc 3) := by
      rw [hL, mul_assoc]; gcongr
    have hLα : L ≤ t * α * cdet (Pc 14 - Pc 3) (Pc 15 - Pc 3) := by
      rw [hL, mul_assoc]; gcongr; exact hεge.trans hαge
    have hLm : L ≤ (1 - t * ε - t * α) * cdet (Pc 14 - Pc 3) (Pc 15 - Pc 3) := by
      have ht1 : t ≤ 1 / 2 := by nlinarith
      have hs : (1 / 2 : ℝ) ^ 34272 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have : L ≤ 1 / 2 * (1 / 2) ^ 282 := by
        rw [hL]
        calc t * ((1 / 2 : ℝ) ^ 34272 * (1 / 2) ^ 282) ≤ 1 / 2 * (1 * (1 / 2) ^ 282) := by
              gcongr
          _ = 1 / 2 * (1 / 2) ^ 282 := by rw [one_mul]
      calc L ≤ 1 / 2 * (1 / 2) ^ 282 := this
        _ ≤ (1 - t * ε - t * α) * cdet (Pc 14 - Pc 3) (Pc 15 - Pc 3) := by
            gcongr <;> linarith
    have hfm : ∀ x : ℝ, 0 ≤ x → x ≤ (1 + flatK t (hp.G (3, 14, 15)) *
        normSq (hp.G (3, 14, 15))) * x := fun x hx => by nlinarith
    show InsideTri (F.X (3, 14, 15) (Pc 3)) (F.X (3, 14, 15) (Pc 14)) (F.X (3, 14, 15) (Pc 15))
      (F.X (0, 4, 3) q)
    left
    refine ⟨?_, ?_, ?_⟩
    · apply det_pert (hedge 14 3 m14 m3) (v := F.X (3, 14, 15) q' - F.X (3, 14, 15) (Pc 3))
        (M := L)
      · rw [show F.X (0, 4, 3) q - F.X (3, 14, 15) (Pc 3) -
            (F.X (3, 14, 15) q' - F.X (3, 14, 15) (Pc 3)) =
            F.X (0, 4, 3) q - F.X (3, 14, 15) q' by ring]
        exact h4Y
      · rw [F.cdet_X hF', e1]
        exact hLε.trans (by rw [mul_comm (t * ε)]; exact hfm _ (by positivity))
    · apply det_pert (hedge 15 14 m15 m14) (v := F.X (3, 14, 15) q' - F.X (3, 14, 15) (Pc 14))
        (M := L)
      · rw [show F.X (0, 4, 3) q - F.X (3, 14, 15) (Pc 14) -
            (F.X (3, 14, 15) q' - F.X (3, 14, 15) (Pc 14)) =
            F.X (0, 4, 3) q - F.X (3, 14, 15) q' by ring]
        exact h4Y
      · rw [F.cdet_X hF', e2]
        exact hLm.trans (hfm _ (by nlinarith))
    · apply det_pert (hedge 3 15 m3 m15) (v := F.X (3, 14, 15) q' - F.X (3, 14, 15) (Pc 15))
        (M := L)
      · rw [show F.X (0, 4, 3) q - F.X (3, 14, 15) (Pc 15) -
            (F.X (3, 14, 15) q' - F.X (3, 14, 15) (Pc 15)) =
            F.X (0, 4, 3) q - F.X (3, 14, 15) q' by ring]
        exact h4Y
      · rw [F.cdet_X hF', e3]
        exact hLα.trans (by rw [mul_comm (t * α)]; exact hfm _ (by positivity))

end Analysis
end FlatDurer
