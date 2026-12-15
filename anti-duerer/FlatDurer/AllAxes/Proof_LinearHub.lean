module

public import FlatDurer.AllAxes.Proof_LinearEdge

public section

/-!
# Robust analysis: the hub witness for a general surface (generalizes `Analysis/HubWitness.lean`)

`S.HubQ par μL` says that `D' = sg · I · Σ_{z ∈ hubSel} kap z (P_z − P_3)` (`sg = hubSign par`)
lies in the open cone `{v : cdet(e₁, v) ≥ μL, cdet(v, e₂) ≥ μL}`, `e₁ = P₃ − P₁₄`, `e₂ = P₄ − P₃`.
As in the fixed-axis case `U_{F'}(P₃) − U_F(P₃) ≈ D'` (telescoping over the crossed spokes); the
point `Y = X_F(P₃ + t c₁)` with `D' = c₁ − c₂`, `c₁ ∈ int K_F`, `c₂ ∈ int K_{F'}` is in both tiles.
-/

namespace FlatDurer
namespace AllAxes
namespace Lin

open Analysis Complex

variable {S : Surf} {t : ℝ} {par : ℕ → ℕ}

/-- Curvature-weighted sum over the subtree of `v`. -/
@[expose] noncomputable def Surf.msum (S : Surf) (par : ℕ → ℕ) (v : ℕ) : ℂ :=
  ∑ z ∈ Sx par v, ((S.kap z : ℝ) : ℂ) * (S.P z - S.P 3)

/-- Moment of the subtree of `v` about the hub. -/
@[expose] noncomputable def Surf.gmom (S : Surf) (par : ℕ → ℕ) (v : ℕ) : ℂ := I * S.msum par v

/-- Contribution of a spoke. -/
@[expose] noncomputable def Surf.gspoke (S : Surf) (par : ℕ → ℕ) (v : ℕ) : ℂ :=
  if par v = 3 ∧ 3 ≤ v then S.gmom par v else 0

/-- The hub displacement of the surface. -/
@[expose] noncomputable def Surf.gD (S : Surf) (par : ℕ → ℕ) : ℂ :=
  (((hubSign par : ℚ) : ℝ) : ℂ) * I *
    ((hubSel par).map fun z => ((S.kap z : ℝ) : ℂ) * (S.P z - S.P 3)).sum

theorem list_sum_flatMap {M : Type*} [AddCommMonoid M] (l : List ℕ) (g : ℕ → List ℕ)
    (f : ℕ → M) : (((l.flatMap g).map f).sum) = (l.map fun v => ((g v).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, ih]

theorem sub_list_eq (S : Surf) (par : ℕ → ℕ) (v : ℕ) :
    (((List.range 71).filter fun z => decide (3 ≤ z) && ancB par v z).map
      fun z => ((S.kap z : ℝ) : ℂ) * (S.P z - S.P 3)).sum = S.msum par v := by
  have hnd : ((List.range 71).filter fun z => decide (3 ≤ z) && ancB par v z).Nodup :=
    List.nodup_range.filter _
  rw [← List.sum_toFinset _ hnd]
  have e : ((List.range 71).filter fun z => decide (3 ≤ z) && ancB par v z).toFinset =
      Sx par v := by
    ext z; simp [Sx]
  rw [e]; rfl

theorem list_sum_filter_ite {M : Type*} [AddCommMonoid M] (l : List ℕ) (p : ℕ → Bool)
    (f : ℕ → M) : ((l.filter p).map f).sum = (l.map fun v => if p v = true then f v else 0).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.filter_cons]
    split_ifs with h
    · rw [List.map_cons, List.sum_cons, ih]; simp [h]
    · rw [ih]; simp [h]

theorem I_ite {c : Prop} [Decidable c] (x : ℂ) :
    (if c then I * x else 0) = I * (if c then x else 0) := by
  split_ifs <;> simp

theorem Surf.gD_arc (S : Surf) {par : ℕ → ℕ} (h : par hub ∈ hubArc) :
    S.gD par = -(S.gspoke par 0 + S.gspoke par 15 + S.gspoke par 48 + S.gspoke par 49 +
      S.gspoke par 47 + S.gspoke par 16 + S.gspoke par 50 + S.gspoke par 52 + S.gspoke par 51 +
      S.gspoke par 2) := by
  unfold Surf.gD hubSel hubSign
  rw [list_sum_flatMap]
  simp only [sub_list_eq]
  unfold hubSelChildren
  simp only [h, ↓reduceIte]
  rw [list_sum_filter_ite]
  simp [hubSpokes, hubArc, hub, Surf.gspoke, Surf.gmom]
  simp only [I_ite]
  ring

theorem Surf.gD_notArc (S : Surf) {par : ℕ → ℕ} (h : par hub ∉ hubArc) :
    S.gD par = S.gspoke par 4 + S.gspoke par 5 + S.gspoke par 1 + S.gspoke par 11 +
      S.gspoke par 17 + S.gspoke par 14 := by
  unfold Surf.gD hubSel hubSign
  rw [list_sum_flatMap]
  simp only [sub_list_eq]
  unfold hubSelChildren
  simp only [h, ↓reduceIte]
  rw [list_sum_filter_ite]
  simp [hubArc, hub, Surf.gspoke, Surf.gmom]
  simp only [I_ite]
  ring

theorem cdot_list_sum (a : ℂ) (l : List ℕ) (f : ℕ → ℂ) :
    cdot a ((l.map f).sum) = (l.map fun z => cdot a (f z)).sum := by
  induction l with
  | nil => simp [cdot]
  | cons x l ih => simp [List.map_cons, List.sum_cons, cdot_add_right, ih]

/-- The hub test in terms of `gD`. -/
theorem Surf.hubQ_cdet (S : Surf) {par : ℕ → ℕ} {μ : ℝ} (h : S.HubQ par μ) :
    μ ≤ cdet (S.P 3 - S.P 14) (S.gD par) ∧ μ ≤ cdet (S.gD par) (S.P 4 - S.P 3) := by
  obtain ⟨h1, h2⟩ := h
  set sg : ℝ := ((hubSign par : ℚ) : ℝ)
  set X := ((hubSel par).map fun z => ((S.kap z : ℝ) : ℂ) * (S.P z - S.P 3)).sum
  have eD : S.gD par = ((sg : ℝ) : ℂ) * (I * X) := by simp only [Surf.gD, sg, X]; ring
  have hX : ∀ e : ℂ, cdot e X =
      ((hubSel par).map fun z => S.kap z * cdot e (S.P z - S.P 3)).sum := by
    intro e
    simp only [X, cdot_list_sum, cdot_smul_right]
  constructor
  · rw [eD, cdet_smul_right, cdet_I_right, hX]
    convert h1 using 1
    rw [← List.sum_map_mul_left]
    congr 1; apply List.map_congr_left; intro z _; ring
  · rw [eD, cdet_swap, cdet_smul_right, cdet_I_right, hX]
    convert h2 using 1
    rw [← neg_mul, ← List.sum_map_mul_left]
    congr 1; apply List.map_congr_left; intro z _; ring

theorem GFrames.B_at (F : GFrames S t par) (z w : ℕ) :
    F.B z w (S.P z) = F.U (leftFace z w) (S.P z) - F.U (leftFace w z) (S.P z) := by
  simp [GFrames.B]

theorem GFrames.norm_U_le (F : GFrames S t par) (ht0 : 0 < t) {f : ℕ × ℕ × ℕ}
    (hf : f ∈ templateFaces) {p : ℂ} (hp1 : ‖p‖ ≤ 2) : ‖F.U f p‖ ≤ 2 ^ 16 := by
  have hG := S.hG _ hf
  have h1 : ‖((1 / 2 * cdot (S.G f) p : ℝ) : ℂ) * S.G f‖ ≤ 36 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have := abs_cdot_le (S.G f) p
    have h2 : |cdot (S.G f) p| ≤ 12 := by
      calc _ ≤ ‖S.G f‖ * ‖p‖ := this
        _ ≤ 6 * 2 := by gcongr
        _ = 12 := by ring
    calc |(1 / 2 : ℝ)| * |cdot (S.G f) p| * ‖S.G f‖ ≤ 1 / 2 * 12 * 6 := by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; gcongr
      _ = 36 := by norm_num
  have h2 : ‖F.τ f / t‖ ≤ 2 ^ 15 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, div_le_iff₀ ht0]
    exact F.hτ f hf
  have h3 : ‖((F.ω f : ℝ) : ℂ) * I * p‖ ≤ 2 ^ 14 := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hω : |F.ω f| ≤ 2 ^ 13 := by
      simp only [GFrames.ω]
      rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
      have := Complex.abs_im_le_norm (F.ρ f - 1)
      simp only [sub_im, one_im, sub_zero] at this
      exact this.trans (F.hρ1 f hf)
    calc |F.ω f| * ‖p‖ ≤ 2 ^ 13 * 2 := by gcongr
      _ = 2 ^ 14 := by ring
  simp only [GFrames.U]
  calc _ ≤ ‖((1 / 2 * cdot (S.G f) p : ℝ) : ℂ) * S.G f + F.τ f / t‖ +
        ‖((F.ω f : ℝ) : ℂ) * I * p‖ := norm_add_le _ _
    _ ≤ (‖((1 / 2 * cdot (S.G f) p : ℝ) : ℂ) * S.G f‖ + ‖F.τ f / t‖) +
        ‖((F.ω f : ℝ) : ℂ) * I * p‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (36 + 2 ^ 15) + 2 ^ 14 := by gcongr
    _ ≤ 2 ^ 16 := by norm_num

theorem GFrames.spoke_bound (F : GFrames S t par) (ht0 : 0 < t) (ht : t ≤ (1 / 2) ^ 65536)
    (hpar : IsRimForest par) {w : ℕ} (hw : tEdgeB 3 w = true) (hne : par 3 ≠ w) :
    ‖F.B 3 w (S.P 3) - S.gspoke par w‖ ≤ 2 ^ 165 * t := by
  have hw71 := (tEdgeB_lt hw).2.1
  have hP3 : ‖S.P 3‖ ≤ 2 := S.hP 3 (by norm_num)
  unfold Surf.gspoke
  split_ifs with hc
  · obtain ⟨hpw, hw3⟩ := hc
    have hwi : tInterior w := ⟨hw3, hw71⟩
    have hs := F.subtree ht0 ht hpar hwi hP3
    rw [hpw] at hs
    have ha := F.B_antisymm (tIntEdgeB_of_interior hw3 (by rw [tEdgeB_comm]; exact hw)) (S.P 3)
    rw [ha]
    have hsum : S.msum par w =
        -∑ z ∈ Sx par w, ((S.kap z : ℝ) : ℂ) * (S.P 3 - S.P z) := by
      unfold Surf.msum
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro z _; ring
    have e : -F.B w 3 (S.P 3) - S.gmom par w =
        -(F.B w 3 (S.P 3) - I *
          ∑ z ∈ Sx par w, ((S.kap z : ℝ) : ℂ) * (S.P 3 - S.P z)) := by
      simp only [Surf.gmom]; rw [hsum]; ring
    rw [e, norm_neg]
    exact hs
  · have hnp : ¬ IsParentEdge par 3 w := by
      rintro (⟨-, h⟩ | ⟨hwi, h⟩)
      · exact hne h
      · exact hc ⟨h, hwi.1⟩
    have hb := F.hinge_B ht0 ht (tIntEdgeB_of_interior le_rfl hw) hnp hP3
    rw [sub_zero]
    calc _ ≤ 2 ^ 152 * t := hb
      _ ≤ 2 ^ 165 * t := by gcongr <;> norm_num

theorem GFrames.hub_approx (F : GFrames S t par) (ht0 : 0 < t) (ht : t ≤ (1 / 2) ^ 65536)
    (hpar : IsRimForest par) :
    ‖(F.U (3, 14, 15) (S.P 3) - F.U (0, 4, 3) (S.P 3)) - S.gD par‖ ≤ 2 ^ 169 * t := by
  have f1 : leftFace 4 3 = leftFace 3 0 := hub_fan 0 (by norm_num)
  have f2 : leftFace 5 3 = leftFace 3 4 := hub_fan 1 (by norm_num)
  have f3 : leftFace 1 3 = leftFace 3 5 := hub_fan 2 (by norm_num)
  have f4 : leftFace 11 3 = leftFace 3 1 := hub_fan 3 (by norm_num)
  have f5 : leftFace 17 3 = leftFace 3 11 := hub_fan 4 (by norm_num)
  have f6 : leftFace 14 3 = leftFace 3 17 := hub_fan 5 (by norm_num)
  have htel : F.B 3 4 (S.P 3) + F.B 3 5 (S.P 3) + F.B 3 1 (S.P 3) + F.B 3 11 (S.P 3) +
      F.B 3 17 (S.P 3) + F.B 3 14 (S.P 3) = F.U (3, 14, 15) (S.P 3) - F.U (0, 4, 3) (S.P 3) := by
    simp only [GFrames.B_at]
    rw [f1, f2, f3, f4, f5, f6, hub_faces.1, hub_faces.2]
    ring
  have hperm : (nbrs 3).Perm hubSpokes := List.isPerm_iff.mp hub_nbrs
  have hsum : ((hubSpokes.map fun w => F.B 3 w (S.P 3))).sum = 0 := by
    rw [← (hperm.map _).sum_eq, F.vertex_identity ⟨le_rfl, by norm_num⟩ (S.P 3)]
    simp
  simp only [hubSpokes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsum
  have hsp : ∀ w ∈ hubSpokes, tEdgeB 3 w = true := fun w hw =>
    mem_nbrs.mp (hperm.mem_iff.mpr hw)
  set E : ℕ → ℂ := fun w => F.B 3 w (S.P 3) - S.gspoke par w with hE
  by_cases h : par hub ∈ hubArc
  · rw [S.gD_arc h]
    set rest : List ℕ := [0, 15, 48, 49, 47, 16, 50, 52, 51, 2] with hrest
    have hb : ∀ w ∈ rest, ‖E w‖ ≤ 2 ^ 165 * t := by
      intro w hw
      have hw' : w ∈ hubSpokes := by
        simp only [hrest, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hna : w ∉ hubArc := by
        simp only [hrest, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact F.spoke_bound ht0 ht hpar (hsp w hw') (fun h0 => hna (h0 ▸ h))
    have e : (F.U (3, 14, 15) (S.P 3) - F.U (0, 4, 3) (S.P 3)) -
        -(S.gspoke par 0 + S.gspoke par 15 + S.gspoke par 48 + S.gspoke par 49 +
        S.gspoke par 47 + S.gspoke par 16 + S.gspoke par 50 + S.gspoke par 52 +
        S.gspoke par 51 + S.gspoke par 2) = -(rest.map E).sum := by
      simp only [hrest, hE, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      linear_combination -htel + hsum
    rw [e, norm_neg]
    calc _ ≤ rest.length * (2 ^ 165 * t) := norm_list_sum_le' rest E _ hb
      _ ≤ 2 ^ 169 * t := by
          simp only [hrest, List.length_cons, List.length_nil]; norm_num; nlinarith
  · rw [S.gD_notArc h]
    set arc : List ℕ := [4, 5, 1, 11, 17, 14] with harc
    have hb : ∀ w ∈ arc, ‖E w‖ ≤ 2 ^ 165 * t := by
      intro w hw
      have hw' : w ∈ hubSpokes := by
        simp only [harc, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have ha : w ∈ hubArc := hw
      exact F.spoke_bound ht0 ht hpar (hsp w hw') (fun h0 => h (h0 ▸ ha))
    have e : (F.U (3, 14, 15) (S.P 3) - F.U (0, 4, 3) (S.P 3)) -
        (S.gspoke par 4 + S.gspoke par 5 + S.gspoke par 1 + S.gspoke par 11 +
        S.gspoke par 17 + S.gspoke par 14) = (arc.map E).sum := by
      simp only [harc, hE, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      linear_combination -htel
    rw [e]
    calc _ ≤ arc.length * (2 ^ 165 * t) := norm_list_sum_le' arc E _ hb
      _ ≤ 2 ^ 169 * t := by
          simp only [harc, List.length_cons, List.length_nil]; norm_num; nlinarith


theorem det_pert8 {u v w : ℂ} {M : ℝ} (hu : ‖u‖ ≤ 8) (h : 8 * ‖w - v‖ < M) (hM : M ≤ cdet u v) :
    0 < cdet u w := by
  have e : cdet u w = cdet u v + cdet u (w - v) := by rw [← cdet_add_right]; ring_nf
  have b := abs_cdet_le u (w - v)
  have b2 : ‖u‖ * ‖w - v‖ ≤ 8 * ‖w - v‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  have := neg_abs_le (cdet u (w - v))
  linarith

theorem hub_final_num6 {t : ℝ} (ht0 : 0 < t) (ht : t ≤ (1 / 2) ^ 65536) :
    2 ^ 174 * t ^ 2 < t * ((1 / 2) ^ 34406 * (1 / 2) ^ 290) := by
  have h1 : (2 : ℝ) ^ 174 * t ≤ (1 / 2) ^ 34697 := tpow ht (by norm_num)
  have h2 : (1 / 2 : ℝ) ^ 34697 < (1 / 2) ^ 34406 * (1 / 2) ^ 290 := by
    rw [← pow_add, show (34697 : ℕ) = 34406 + 290 + 1 by norm_num, pow_succ]
    exact mul_lt_of_lt_one_right (by positivity) (by norm_num)
  have h3 := mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 h2) ht0
  calc (2 : ℝ) ^ 174 * t ^ 2 = t * (2 ^ 174 * t) := by ring
    _ < _ := h3

set_option maxHeartbeats 4000000 in
/-- Hub witness. -/
theorem GFrames.hub_overlap (F : GFrames S t par) (ht0 : 0 < t) (ht : t ≤ (1 / 2) ^ 65536)
    (hpar : IsRimForest par) (hw : S.HubQ par μL) :
    ∃ y, F.InTile (0, 4, 3) y ∧ F.InTile (3, 14, 15) y := by
  have ht' : 0 ≤ t := ht0.le
  obtain ⟨hF, hF'⟩ := hub_faces_mem
  have happ := F.hub_approx ht0 ht hpar
  obtain ⟨hm1, hm2⟩ := S.hubQ_cdet hw
  have hK : (1 / 2 : ℝ) ^ 60 ≤ cdet (S.P 3 - S.P 14) (S.P 4 - S.P 3) := S.hhub.1
  generalize S.gD par = D at happ hm1 hm2
  have hmge : (1 / 2 : ℝ) ^ 34400 ≤ μL := le_of_eq rfl
  have hm1' : μL ≤ 1 := by rw [μL]; exact pow_le_one₀ (by norm_num) (by norm_num)
  generalize μL = m at hm1 hm2 hmge hm1'
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hmge
  -- small numeric facts
  have n157 : (2 : ℝ) ^ 169 * t ≤ 1 := by simpa using tpow ht (a := 169) (b := 0) (by norm_num)
  have n77 : (2 : ℝ) ^ 77 * t ≤ 1 / 2 := by simpa using tpow ht (a := 77) (b := 1) (by norm_num)
  have nfin := hub_final_num6 ht0 ht
  -- norms of template vectors
  have nP : ∀ i j : ℕ, i < 71 → j < 71 → ‖S.P i - S.P j‖ ≤ 4 := fun i j hi hj => S.norm_P_sub_le hi hj
  have n0 := nP 0 3 (by norm_num) (by norm_num)
  have n4 := nP 4 3 (by norm_num) (by norm_num)
  have n14 := nP 14 3 (by norm_num) (by norm_num)
  have n15 := nP 15 3 (by norm_num) (by norm_num)
  have ne1 := nP 3 14 (by norm_num) (by norm_num)
  have n015 := nP 0 15 (by norm_num) (by norm_num)
  have hP3 : ‖S.P 3‖ ≤ 2 := S.hP 3 (by norm_num)
  -- the displacement field
  obtain ⟨Dc, hDc⟩ : ∃ Dc : ℂ, Dc = D := ⟨_, rfl⟩
  rw [← hDc] at happ
  have hDcn : ‖Dc‖ ≤ 2 ^ 18 := by
    have hU1 := F.norm_U_le ht0 hF hP3
    have hU2 := F.norm_U_le ht0 hF' hP3
    calc ‖Dc‖ = ‖(F.U (3, 14, 15) (S.P 3) - F.U (0, 4, 3) (S.P 3)) -
          ((F.U (3, 14, 15) (S.P 3) - F.U (0, 4, 3) (S.P 3)) - Dc)‖ := by ring_nf
      _ ≤ ‖F.U (3, 14, 15) (S.P 3) - F.U (0, 4, 3) (S.P 3)‖ +
          ‖(F.U (3, 14, 15) (S.P 3) - F.U (0, 4, 3) (S.P 3)) - Dc‖ := norm_sub_le _ _
      _ ≤ (2 ^ 16 + 2 ^ 16) + 2 ^ 169 * t := add_le_add ((norm_sub_le _ _).trans
          (add_le_add hU2 hU1)) happ
      _ ≤ 2 ^ 18 := by linarith
  -- cone decomposition
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = m * (1 / 2) ^ 6 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεge : (1 / 2 : ℝ) ^ 34406 ≤ ε := by
    rw [hε, show (34406 : ℕ) = 34400 + 6 by norm_num, pow_add]
    gcongr
  have hε1 : ε ≤ 1 := by
    rw [hε]
    calc m * (1 / 2 : ℝ) ^ 6 ≤ 1 * (1 / 2) ^ 6 := by gcongr
      _ ≤ 1 := by norm_num
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = cdet (S.P 3 - S.P 14) (S.P 4 - S.P 3) := ⟨_, rfl⟩
  rw [← hKdef] at hK
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hK4 : K ≤ 16 := by
    rw [hKdef]
    calc _ ≤ |cdet (S.P 3 - S.P 14) (S.P 4 - S.P 3)| := le_abs_self _
      _ ≤ ‖S.P 3 - S.P 14‖ * ‖S.P 4 - S.P 3‖ := abs_cdet_le _ _
      _ ≤ 4 * 4 := by gcongr
      _ = 16 := by norm_num
  obtain ⟨W, hW⟩ : ∃ W : ℂ, W = Dc - (ε : ℂ) * (S.P 0 - S.P 15) := ⟨_, rfl⟩
  have hWn : ‖W‖ ≤ 2 ^ 19 := by
    rw [hW]
    calc _ ≤ ‖Dc‖ + ‖(ε : ℂ) * (S.P 0 - S.P 15)‖ := norm_sub_le _ _
      _ = ‖Dc‖ + ε * ‖S.P 0 - S.P 15‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
      _ ≤ 2 ^ 18 + 1 * 4 := by gcongr
      _ ≤ 2 ^ 19 := by norm_num
  have hWa : cdet W (S.P 4 - S.P 3) =
      cdet D (S.P 4 - S.P 3) - ε * cdet (S.P 0 - S.P 15) (S.P 4 - S.P 3) := by
    rw [hW, hDc, cdet_sub_left, cdet_smul_left]
  have hWb : cdet (S.P 3 - S.P 14) W =
      cdet (S.P 3 - S.P 14) D - ε * cdet (S.P 3 - S.P 14) (S.P 0 - S.P 15) := by
    rw [hW, hDc, cdet_sub_right, cdet_smul_right]
  have b1 : |cdet (S.P 0 - S.P 15) (S.P 4 - S.P 3)| ≤ 16 := by
    calc _ ≤ ‖S.P 0 - S.P 15‖ * ‖S.P 4 - S.P 3‖ := abs_cdet_le _ _
      _ ≤ 4 * 4 := by gcongr
      _ = 16 := by norm_num
  have b2 : |cdet (S.P 3 - S.P 14) (S.P 0 - S.P 15)| ≤ 16 := by
    calc _ ≤ ‖S.P 3 - S.P 14‖ * ‖S.P 0 - S.P 15‖ := abs_cdet_le _ _
      _ ≤ 4 * 4 := by gcongr
      _ = 16 := by norm_num
  have b3 : |cdet W (S.P 4 - S.P 3)| ≤ 2 ^ 21 := by
    calc _ ≤ ‖W‖ * ‖S.P 4 - S.P 3‖ := abs_cdet_le _ _
      _ ≤ 2 ^ 19 * 4 := by gcongr
      _ = 2 ^ 21 := by norm_num
  have b4 : |cdet (S.P 3 - S.P 14) W| ≤ 2 ^ 21 := by
    calc _ ≤ ‖S.P 3 - S.P 14‖ * ‖W‖ := abs_cdet_le _ _
      _ ≤ 4 * 2 ^ 19 := by gcongr
      _ = 2 ^ 21 := by norm_num
  have hK76 : (2 : ℝ) ^ 21 ≤ 2 ^ 81 * K := by
    calc (2 : ℝ) ^ 21 = 2 ^ 81 * (1 / 2) ^ 60 := by norm_num
      _ ≤ 2 ^ 81 * K := by gcongr
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = cdet W (S.P 4 - S.P 3) / K := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = cdet (S.P 3 - S.P 14) W / K := ⟨_, rfl⟩
  have hαge : ε ≤ α := by
    rw [hα, le_div_iff₀ hK0, hWa]
    have h4 : ε * K ≤ ε * 16 := mul_le_mul_of_nonneg_left hK4 hε0.le
    have h6 : ε * cdet (S.P 0 - S.P 15) (S.P 4 - S.P 3) ≤ ε * 16 :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans b1) hε0.le
    have h7 : ε * 32 ≤ m := by rw [hε]; nlinarith
    linarith
  have hβge : ε ≤ β := by
    rw [hβ, le_div_iff₀ hK0, hWb]
    have h4 : ε * K ≤ ε * 16 := mul_le_mul_of_nonneg_left hK4 hε0.le
    have h6 : ε * cdet (S.P 3 - S.P 14) (S.P 0 - S.P 15) ≤ ε * 16 :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans b2) hε0.le
    have h7 : ε * 32 ≤ m := by rw [hε]; nlinarith
    linarith
  have hαle : α ≤ 2 ^ 81 := by
    rw [hα, div_le_iff₀ hK0]
    linarith [le_abs_self (cdet W (S.P 4 - S.P 3))]
  have hβle : β ≤ 2 ^ 81 := by
    rw [hβ, div_le_iff₀ hK0]
    linarith [le_abs_self (cdet (S.P 3 - S.P 14) W)]
  have hdec : W = (β : ℂ) * (S.P 4 - S.P 3) + (α : ℂ) * (S.P 3 - S.P 14) := by
    have h := cdet_decomp (S.P 3 - S.P 14) (S.P 4 - S.P 3) W
    rw [← hKdef] at h
    have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK0.ne'
    apply mul_left_cancel₀ hKc
    rw [h, hα, hβ]
    push_cast
    field_simp
    ring
  -- the two offsets
  obtain ⟨c1, hc1⟩ : ∃ c : ℂ, c = (ε : ℂ) * (S.P 0 - S.P 3) + (β : ℂ) * (S.P 4 - S.P 3) := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : ℂ, c = (ε : ℂ) * (S.P 15 - S.P 3) + (α : ℂ) * (S.P 14 - S.P 3) :=
    ⟨_, rfl⟩
  have hc12 : c1 - c2 = Dc := by
    rw [hc1, hc2]
    linear_combination hW - hdec
  have hc1n : ‖c1‖ ≤ 2 ^ 84 := by
    rw [hc1]
    calc _ ≤ ‖(ε : ℂ) * (S.P 0 - S.P 3)‖ + ‖(β : ℂ) * (S.P 4 - S.P 3)‖ := norm_add_le _ _
      _ = ε * ‖S.P 0 - S.P 3‖ + β * ‖S.P 4 - S.P 3‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos hε0, abs_of_pos (lt_of_lt_of_le hε0 hβge)]
      _ ≤ 1 * 4 + 2 ^ 81 * 4 := by gcongr
      _ ≤ 2 ^ 84 := by norm_num
  have hc2n : ‖c2‖ ≤ 2 ^ 84 := by
    rw [hc2]
    calc _ ≤ ‖(ε : ℂ) * (S.P 15 - S.P 3)‖ + ‖(α : ℂ) * (S.P 14 - S.P 3)‖ := norm_add_le _ _
      _ = ε * ‖S.P 15 - S.P 3‖ + α * ‖S.P 14 - S.P 3‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos hε0, abs_of_pos (lt_of_lt_of_le hε0 hαge)]
      _ ≤ 1 * 4 + 2 ^ 81 * 4 := by gcongr
      _ ≤ 2 ^ 84 := by norm_num
  have htε : t * ε + t * β ≤ 1 / 2 := by
    have : t * ε + t * β ≤ t * (1 + 2 ^ 81) := by
      rw [← mul_add]; gcongr
    nlinarith
  have htα : t * ε + t * α ≤ 1 / 2 := by
    have : t * ε + t * α ≤ t * (1 + 2 ^ 81) := by
      rw [← mul_add]; gcongr
    nlinarith
  -- the point
  obtain ⟨q, hq⟩ : ∃ q : ℂ, q = S.P 3 + (t : ℂ) * c1 := ⟨_, rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q : ℂ, q = S.P 3 + (t : ℂ) * c2 := ⟨_, rfl⟩
  have hfac : ∀ f, 1 ≤ 1 + flatK t (S.G f) * normSq (S.G f) := by
    intro f; have := flatK_nonneg ht' (S.G f); have := normSq_nonneg (S.G f); nlinarith
  refine ⟨F.X (0, 4, 3) q, ?_, ?_⟩
  · -- tile F: exact
    have hDF := S.hface _ hF
    simp only at hDF
    obtain ⟨e1, e2, e3⟩ := bary (S.P 0) (S.P 4) (S.P 3) q (t * ε) (t * β) (1 - t * ε - t * β)
      (by ring) (by rw [hq, hc1]; push_cast; ring)
    have hf := hfac (0, 4, 3)
    have hDF0 : 0 < cdet (S.P 4 - S.P 0) (S.P 3 - S.P 0) := lt_of_lt_of_le (by positivity) hDF
    have hβ0 : 0 < β := lt_of_lt_of_le hε0 hβge
    show InsideTri (F.X (0, 4, 3) (S.P 0)) (F.X (0, 4, 3) (S.P 4)) (F.X (0, 4, 3) (S.P 3))
      (F.X (0, 4, 3) q)
    left
    refine ⟨?_, ?_, ?_⟩
    · rw [F.cdet_X hF, e1]
      have : 0 < 1 - t * ε - t * β := by linarith
      positivity
    · rw [F.cdet_X hF, e2]; positivity
    · rw [F.cdet_X hF, e3]; positivity
  · -- tile F': perturbation
    have hDF := S.hface _ hF'
    simp only at hDF
    obtain ⟨e1, e2, e3⟩ := bary (S.P 3) (S.P 14) (S.P 15) q' (1 - t * ε - t * α) (t * α) (t * ε)
      (by ring) (by rw [hq', hc2]; push_cast; ring)
    have hf := hfac (3, 14, 15)
    have hα0 : 0 < α := lt_of_lt_of_le hε0 hαge
    -- distance between the two candidate points
    have hY : ‖F.X (0, 4, 3) q - F.X (3, 14, 15) q'‖ ≤ 2 ^ 171 * t ^ 2 := by
      have htne : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      have hX : ∀ f p, F.X f p = p + (t : ℂ) * F.V f p := by
        intro f p; simp only [GFrames.V]; field_simp; ring
      have r1 := F.rot_close ht0 ht hF ((t : ℂ) * c1)
      have r2 := F.rot_close ht0 ht hF' ((t : ℂ) * c2)
      have v1 := F.V_sub_U ht0 ht hF hP3
      have v2 := F.V_sub_U ht0 ht hF' hP3
      have s1 := F.X_sub (0, 4, 3) (S.P 3) q
      have s2 := F.X_sub (3, 14, 15) (S.P 3) q'
      rw [show q - S.P 3 = (t : ℂ) * c1 by rw [hq]; ring] at s1
      rw [show q' - S.P 3 = (t : ℂ) * c2 by rw [hq']; ring] at s2
      have h1 := hX (0, 4, 3) (S.P 3)
      have h2 := hX (3, 14, 15) (S.P 3)
      set A1 := F.ρ (0, 4, 3) * flat t (S.G (0, 4, 3)) ((t : ℂ) * c1)
      set A2 := F.ρ (3, 14, 15) * flat t (S.G (3, 14, 15)) ((t : ℂ) * c2)
      set V1 := F.V (0, 4, 3) (S.P 3)
      set V2 := F.V (3, 14, 15) (S.P 3)
      set U1 := F.U (0, 4, 3) (S.P 3)
      set U2 := F.U (3, 14, 15) (S.P 3)
      have e : F.X (0, 4, 3) q - F.X (3, 14, 15) q' =
          (A1 - (t : ℂ) * c1) - (A2 - (t : ℂ) * c2) -
            (t : ℂ) * ((V2 - U2) - (V1 - U1) + ((U2 - U1) - Dc)) := by
        have := hc12
        linear_combination s1 - s2 + h1 - h2 + (t : ℂ) * hc12
      rw [e]
      have ntc1 : ‖(t : ℂ) * c1‖ ≤ t * 2 ^ 84 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; gcongr
      have ntc2 : ‖(t : ℂ) * c2‖ ≤ t * 2 ^ 84 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; gcongr
      have k1 : ‖A1 - (t : ℂ) * c1‖ ≤ 2 ^ 98 * t ^ 2 := by
        calc _ ≤ 2 ^ 14 * t * ‖(t : ℂ) * c1‖ := r1
          _ ≤ 2 ^ 14 * t * (t * 2 ^ 84) := by gcongr
          _ = 2 ^ 98 * t ^ 2 := by ring
      have k2 : ‖A2 - (t : ℂ) * c2‖ ≤ 2 ^ 98 * t ^ 2 := by
        calc _ ≤ 2 ^ 14 * t * ‖(t : ℂ) * c2‖ := r2
          _ ≤ 2 ^ 14 * t * (t * 2 ^ 84) := by gcongr
          _ = 2 ^ 98 * t ^ 2 := by ring
      have k3 : ‖(t : ℂ) * ((V2 - U2) - (V1 - U1) + ((U2 - U1) - Dc))‖ ≤
          t * (2 ^ 27 * t + 2 ^ 27 * t + 2 ^ 169 * t) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
        gcongr
        exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add v2 v1)) happ)
      calc _ ≤ ‖(A1 - (t : ℂ) * c1) - (A2 - (t : ℂ) * c2)‖ +
            ‖(t : ℂ) * ((V2 - U2) - (V1 - U1) + ((U2 - U1) - Dc))‖ := norm_sub_le _ _
        _ ≤ (‖A1 - (t : ℂ) * c1‖ + ‖A2 - (t : ℂ) * c2‖) +
            ‖(t : ℂ) * ((V2 - U2) - (V1 - U1) + ((U2 - U1) - Dc))‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ (2 ^ 98 * t ^ 2 + 2 ^ 98 * t ^ 2) + t * (2 ^ 27 * t + 2 ^ 27 * t + 2 ^ 169 * t) := by
            gcongr
        _ ≤ 2 ^ 171 * t ^ 2 := by nlinarith
    have hedge : ∀ i j, tmem i (3, 14, 15) → tmem j (3, 14, 15) →
        ‖F.X (3, 14, 15) (S.P i) - F.X (3, 14, 15) (S.P j)‖ ≤ 8 := by
      intro i j hi hj
      rw [F.X_sub (3, 14, 15) (S.P j) (S.P i)]
      calc _ ≤ 2 * ‖S.P i - S.P j‖ := F.rot_le ht0 ht hF' _
        _ ≤ 2 * 4 := by gcongr; exact S.norm_P_sub_le (corner_lt hF' hi) (corner_lt hF' hj)
        _ = 8 := by ring
    have m3 : tmem 3 (3, 14, 15) := Or.inl rfl
    have m14 : tmem 14 (3, 14, 15) := Or.inr (Or.inl rfl)
    have m15 : tmem 15 (3, 14, 15) := Or.inr (Or.inr rfl)
    set L := t * ((1 / 2 : ℝ) ^ 34406 * (1 / 2) ^ 290) with hL
    have h4Y : 8 * ‖F.X (0, 4, 3) q - F.X (3, 14, 15) q'‖ < L := by
      calc _ ≤ 8 * (2 ^ 171 * t ^ 2) := by gcongr
        _ = 2 ^ 174 * t ^ 2 := by ring
        _ < L := nfin
    have hD0 : 0 ≤ cdet (S.P 14 - S.P 3) (S.P 15 - S.P 3) := le_trans (by positivity) hDF
    have hLε : L ≤ t * ε * cdet (S.P 14 - S.P 3) (S.P 15 - S.P 3) := by
      rw [hL, mul_assoc]; gcongr
    have hLα : L ≤ t * α * cdet (S.P 14 - S.P 3) (S.P 15 - S.P 3) := by
      rw [hL, mul_assoc]; gcongr; exact hεge.trans hαge
    have hLm : L ≤ (1 - t * ε - t * α) * cdet (S.P 14 - S.P 3) (S.P 15 - S.P 3) := by
      have ht1 : t ≤ 1 / 2 := by nlinarith
      have hs : (1 / 2 : ℝ) ^ 34406 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have : L ≤ 1 / 2 * (1 / 2) ^ 290 := by
        rw [hL]
        calc t * ((1 / 2 : ℝ) ^ 34406 * (1 / 2) ^ 290) ≤ 1 / 2 * (1 * (1 / 2) ^ 290) := by
              gcongr
          _ = 1 / 2 * (1 / 2) ^ 290 := by rw [one_mul]
      calc L ≤ 1 / 2 * (1 / 2) ^ 290 := this
        _ ≤ (1 - t * ε - t * α) * cdet (S.P 14 - S.P 3) (S.P 15 - S.P 3) := by
            gcongr <;> linarith
    have hfm : ∀ x : ℝ, 0 ≤ x → x ≤ (1 + flatK t (S.G (3, 14, 15)) *
        normSq (S.G (3, 14, 15))) * x := fun x hx => by nlinarith
    show InsideTri (F.X (3, 14, 15) (S.P 3)) (F.X (3, 14, 15) (S.P 14)) (F.X (3, 14, 15) (S.P 15))
      (F.X (0, 4, 3) q)
    left
    refine ⟨?_, ?_, ?_⟩
    · apply det_pert8 (hedge 14 3 m14 m3) (v := F.X (3, 14, 15) q' - F.X (3, 14, 15) (S.P 3))
        (M := L)
      · rw [show F.X (0, 4, 3) q - F.X (3, 14, 15) (S.P 3) -
            (F.X (3, 14, 15) q' - F.X (3, 14, 15) (S.P 3)) =
            F.X (0, 4, 3) q - F.X (3, 14, 15) q' by ring]
        exact h4Y
      · rw [F.cdet_X hF', e1]
        exact hLε.trans (by rw [mul_comm (t * ε)]; exact hfm _ (by positivity))
    · apply det_pert8 (hedge 15 14 m15 m14) (v := F.X (3, 14, 15) q' - F.X (3, 14, 15) (S.P 14))
        (M := L)
      · rw [show F.X (0, 4, 3) q - F.X (3, 14, 15) (S.P 14) -
            (F.X (3, 14, 15) q' - F.X (3, 14, 15) (S.P 14)) =
            F.X (0, 4, 3) q - F.X (3, 14, 15) q' by ring]
        exact h4Y
      · rw [F.cdet_X hF', e2]
        exact hLm.trans (hfm _ (by nlinarith))
    · apply det_pert8 (hedge 3 15 m3 m15) (v := F.X (3, 14, 15) q' - F.X (3, 14, 15) (S.P 15))
        (M := L)
      · rw [show F.X (0, 4, 3) q - F.X (3, 14, 15) (S.P 15) -
            (F.X (3, 14, 15) q' - F.X (3, 14, 15) (S.P 15)) =
            F.X (0, 4, 3) q - F.X (3, 14, 15) q' by ring]
        exact h4Y
      · rw [F.cdet_X hF', e3]
        exact hLα.trans (by rw [mul_comm (t * α)]; exact hfm _ (by positivity))


end Lin
end AllAxes
end FlatDurer
