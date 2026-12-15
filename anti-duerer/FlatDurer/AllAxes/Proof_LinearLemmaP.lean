module

public import FlatDurer.AllAxes.Proof_LinearSurf
public import FlatDurer.Analysis.KappaBounds
public import FlatDurer.AllAxes.LemmaP.Witness

public section

/-!
# Robust analysis: Lemma P (the footprint of a linear cell is a good surface, witnesses transfer)

Gradients on the footprint `P' = A'P + h w`: `G'_f = A'⁻ᵀ g_f / (1 + b·g_f)`, `b = A'⁻¹ w`
(projective image of the template gradients).  With a fixed face `F₀` at `z`,
`Σ_w cdet(G'_R, G'_L) = Σ_w cdet(G'_R − G'_{F₀}, G'_L − G'_{F₀})` (fan permutations), and each term
equals `det(A')⁻¹ · D_w / (w_{F₀} w_R w_L)` with `D_w = det(g_R − g_{F₀}, g_L − g_{F₀}) ≥ 0`
(convex gradient polygons, a kernel check) and `w_f = 1 + b·g_f ∈ [1 − 5|b|, 1 + 5|b|]`.  So
`kap z = det(A')⁻¹ κ_z θ_z`, `|θ_z − 1| ≤ 2⁻⁶⁵⁰⁰⁰`.  Moreover
`cdot(P'_y − P'_x, P'_x − P'_z) = (y−x)ᵀ A'ᵀA' (x−z) + O(|w|)` is within `2⁻⁷⁶ |y−x||x−z|` of the
template value, and `|·| ≤ ‖·‖₁`.  Hence `det(A')·edgeQ ≤ edgeScoreR δR ≤ −2⁻⁴¹⁰/kappaDen`
(integrality), and likewise for the hub.
-/

namespace FlatDurer
namespace AllAxes
namespace Lin

open Analysis Complex

set_option exponentiation.threshold 600

/-- The footprint surface of a linear cell. -/
@[expose] noncomputable def LinCell.surfS (C : LinCell) : Surf where
  P := C.P
  H := fun i => ((tZ i : ℚ) : ℝ)
  G := C.G
  hG := fun _ hf => C.norm_G_le hf
  hgrad := fun _ hf _ _ hi hj => C.cdot_G hf hi hj
  hP := fun i _ => C.norm_P_le i
  hinj := fun _ hi _ hj h => C.P_inj hi hj h
  hedge := fun _ _ h => C.edge_ge h
  hface := fun _ hf => C.face_ge hf
  hhub := ⟨C.hub_ge 3 14 4 3 hub_dets_ge.1, C.hub_ge 0 3 4 3 hub_dets_ge.2.1,
    C.hub_ge 3 14 0 3 hub_dets_ge.2.2.1, C.hub_ge 3 15 4 3 hub_dets_ge.2.2.2.1,
    C.hub_ge 3 14 3 15 hub_dets_ge.2.2.2.2⟩

theorem LinCell.surfS_kap (C : LinCell) (z : ℕ) : C.surfS.kap z = C.kap z := rfl

/-- Transfer of the robust edge witness. -/
theorem LinCell.edge_main (C : LinCell) (par : ℕ → ℕ) (x : ℕ) (hx : tInterior x)
    (h : edgeScoreR δR par x < 0) : C.surfS.edgeQ par x ≤ -μL := by
  have hmemL : ∀ z ∈ (List.range 71).filter (fun z => decide (3 ≤ z) && ancB par x z),
      3 ≤ z ∧ z < 71 := by
    intro z hz
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hz
    exact ⟨hz.2.1, hz.1⟩
  have he : sub2 (tP (par x)) (tP x) ≠ 0 := by
    intro he0
    have : edgeScoreR δR par x = 0 := by
      unfold edgeScoreR; rw [he0]; simp [dot2, l1]
    linarith
  have hQ : C.surfS.edgeQ par x =
      (((List.range 71).filter (fun z => decide (3 ≤ z) && ancB par x z)).map fun z =>
        C.kap z * (1 * cdot (C.P (par x) - C.P x) (C.P x - C.P z))).sum := by
    unfold Surf.edgeQ
    have hnd : ((List.range 71).filter (fun z => decide (3 ≤ z) && ancB par x z)).Nodup :=
      List.nodup_range.filter _
    rw [← List.sum_toFinset _ hnd]
    have e : ((List.range 71).filter (fun z => decide (3 ≤ z) && ancB par x z)).toFinset =
        Sx par x := by
      ext z; simp [Sx]
    rw [e]
    apply Finset.sum_congr rfl
    intro z _
    rw [one_mul]
    rfl
  have hR : ((edgeScoreR δR par x : ℚ) : ℝ) =
      (((List.range 71).filter (fun z => decide (3 ≤ z) && ancB par x z)).map fun z =>
        ((kappa z : ℚ) : ℝ) * (1 * ((dot2 (sub2 (tP (par x)) (tP x)) (sub2 (tP x) (tP z)) : ℚ) : ℝ) +
          (1 / 2) ^ 74 * ((l1 (sub2 (tP (par x)) (tP x)) * l1 (sub2 (tP x) (tP z)) : ℚ) : ℝ))).sum := by
    unfold edgeScoreR
    rw [Rat.cast_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro z _
    simp only [Function.comp_apply, δR_eq]
    push_cast
    ring
  have hle : C.surfS.edgeQ par x ≤ C.c11 * C.c22 * ((edgeScoreR δR par x : ℚ) : ℝ) := by
    rw [hQ, hR, ← List.sum_map_mul_left]
    apply list_sum_le
    intro z hz
    obtain ⟨h1, h2⟩ := hmemL z hz
    exact (C.term hx.2 h2 he h1 h2 (s := 1) (by simp)).1
  have hI : IntM ((kappaDen : ℚ) * 2 ^ 410) (edgeScoreR δR par x) := by
    unfold edgeScoreR
    apply IntM.list_sum
    intro z hz
    obtain ⟨h1, h2⟩ := hmemL z hz
    have := intM_robust_term (s := 1) (t := 1) (Or.inl rfl) (Or.inl rfl) (par x) x x z
    simp only [one_mul] at this
    exact (intM_kappa h1 h2).mul this rfl
  have hK : (0 : ℚ) < (kappaDen : ℚ) * 2 ^ 410 := by
    have : (0 : ℚ) < kappaDen := Nat.cast_pos.mpr kappaDen_pos
    exact mul_pos this (by norm_num)
  have hm := le_of_intM_neg hK hI h
  have hm' : ((edgeScoreR δR par x : ℚ) : ℝ) ≤ -((1 / ((kappaDen : ℚ) * 2 ^ 410) : ℚ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hm
    rwa [Rat.cast_neg] at this
  have hρ := C.rho_bounds
  have hμ := muL_le
  have hpos : (0 : ℝ) ≤ ((1 / ((kappaDen : ℚ) * 2 ^ 410) : ℚ) : ℝ) :=
    Rat.cast_nonneg.mpr (div_nonneg zero_le_one hK.le)
  generalize μL = μ at hμ ⊢
  generalize ((1 / ((kappaDen : ℚ) * 2 ^ 410) : ℚ) : ℝ) = m at hm' hμ hpos
  generalize ((edgeScoreR δR par x : ℚ) : ℝ) = E at hle hm'
  nlinarith

/-- Transfer of one robust hub inequality. -/
theorem LinCell.hub_part (C : LinCell) (par : ℕ → ℕ) {s : ℚ} (hs : s = 1 ∨ s = -1) (i j : ℕ)
    (hi : i < 71) (hj : j < 71) (hij : i ≠ j)
    (hpos : 0 < ((hubSel par).map fun z => kappa z *
      (s * dot2 (sub2 (tP i) (tP j)) (sub2 (tP z) (tP hub)) -
        δR * l1 (sub2 (tP i) (tP j)) * l1 (sub2 (tP z) (tP hub)))).sum) :
    μL ≤ ((hubSel par).map fun z => C.kap z * ((s : ℝ) * cdot (C.P i - C.P j) (C.P z - C.P 3))).sum := by
  have hmem : ∀ z ∈ hubSel par, 3 ≤ z ∧ z < 71 := by
    intro z hz
    unfold hubSel at hz
    rw [List.mem_flatMap] at hz
    obtain ⟨v, -, hz⟩ := hz
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hz
    exact ⟨hz.2.1, hz.1⟩
  have he := tP_sub_ne hi hj hij
  have hs' : |(s : ℝ)| = 1 := by rcases hs with rfl | rfl <;> simp
  have hI : IntM ((kappaDen : ℚ) * 2 ^ 410) (((hubSel par).map fun z => kappa z *
      (s * dot2 (sub2 (tP i) (tP j)) (sub2 (tP z) (tP hub)) -
        δR * l1 (sub2 (tP i) (tP j)) * l1 (sub2 (tP z) (tP hub)))).sum) := by
    apply IntM.list_sum
    intro z hz
    obtain ⟨h1, h2⟩ := hmem z hz
    have := intM_robust_term hs (t := -1) (Or.inr rfl) i j z hub
    have e : s * dot2 (sub2 (tP i) (tP j)) (sub2 (tP z) (tP hub)) -
        δR * l1 (sub2 (tP i) (tP j)) * l1 (sub2 (tP z) (tP hub)) =
        s * dot2 (sub2 (tP i) (tP j)) (sub2 (tP z) (tP hub)) +
          -1 * (δR * l1 (sub2 (tP i) (tP j)) * l1 (sub2 (tP z) (tP hub))) := by ring
    rw [e]
    exact (intM_kappa h1 h2).mul this rfl
  have hK : (0 : ℚ) < (kappaDen : ℚ) * 2 ^ 410 := by
    have : (0 : ℚ) < kappaDen := Nat.cast_pos.mpr kappaDen_pos
    exact mul_pos this (by norm_num)
  have hm := le_of_intM_pos hK hI hpos
  have hm' := (Rat.cast_le (K := ℝ)).mpr hm
  have hR : ((((hubSel par).map fun z => kappa z *
      (s * dot2 (sub2 (tP i) (tP j)) (sub2 (tP z) (tP hub)) -
        δR * l1 (sub2 (tP i) (tP j)) * l1 (sub2 (tP z) (tP hub)))).sum : ℚ) : ℝ) =
      ((hubSel par).map fun z => ((kappa z : ℚ) : ℝ) *
        ((s : ℝ) * ((dot2 (sub2 (tP i) (tP j)) (sub2 (tP z) (tP 3)) : ℚ) : ℝ) -
          (1 / 2) ^ 74 * ((l1 (sub2 (tP i) (tP j)) * l1 (sub2 (tP z) (tP 3)) : ℚ) : ℝ))).sum := by
    rw [Rat.cast_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro z _
    simp only [Function.comp_apply, δR_eq, hub]
    push_cast
    ring
  have hge : C.c11 * C.c22 * ((((hubSel par).map fun z => kappa z *
      (s * dot2 (sub2 (tP i) (tP j)) (sub2 (tP z) (tP hub)) -
        δR * l1 (sub2 (tP i) (tP j)) * l1 (sub2 (tP z) (tP hub)))).sum : ℚ) : ℝ) ≤
      ((hubSel par).map fun z => C.kap z * ((s : ℝ) * cdot (C.P i - C.P j) (C.P z - C.P 3))).sum := by
    rw [hR, ← List.sum_map_mul_left]
    apply list_sum_le
    intro z hz
    obtain ⟨h1, h2⟩ := hmem z hz
    exact (C.term h2 (by norm_num) he h1 h2 hs').2
  have hρ := C.rho_bounds
  have hμ := muL_le
  have hpos' : (0 : ℝ) ≤ ((1 / ((kappaDen : ℚ) * 2 ^ 410) : ℚ) : ℝ) :=
    Rat.cast_nonneg.mpr (div_nonneg zero_le_one hK.le)
  generalize μL = μ at hμ ⊢
  generalize ((1 / ((kappaDen : ℚ) * 2 ^ 410) : ℚ) : ℝ) = m at hm' hμ hpos'
  generalize ((((hubSel par).map fun z => kappa z *
      (s * dot2 (sub2 (tP i) (tP j)) (sub2 (tP z) (tP hub)) -
        δR * l1 (sub2 (tP i) (tP j)) * l1 (sub2 (tP z) (tP hub)))).sum : ℚ) : ℝ) = E at hge hm'
  nlinarith

theorem hubSign_cases (par : ℕ → ℕ) : hubSign par = 1 ∨ hubSign par = -1 := by
  unfold hubSign; split_ifs <;> simp

/-- Transfer of the robust hub witness. -/
theorem LinCell.hub_main (C : LinCell) (par : ℕ → ℕ) (h : hubWitnessR δR par) :
    C.surfS.HubQ par μL := by
  obtain ⟨h1, h2⟩ := h
  have hs := hubSign_cases par
  have hs' : -hubSign par = 1 ∨ -hubSign par = -1 := by
    rcases hs with e | e <;> rw [e] <;> norm_num
  constructor
  · exact C.hub_part par hs hub 14 (by decide) (by decide) (by decide) h1
  · have := C.hub_part par hs' 4 hub (by decide) (by decide) (by decide) h2
    simp only [Rat.cast_neg] at this
    exact this

/-- The footprint of a linear cell is a good surface (with heights `tZ`), and the robust witnesses
give first-order witnesses with margin `μL`. -/
theorem LinCell.surf (C : LinCell) :
    ∃ S : Surf, S.P = C.P ∧ S.H = (fun i => ((tZ i : ℚ) : ℝ)) ∧
      (∀ par x, tInterior x → edgeScoreR δR par x < 0 → S.edgeQ par x ≤ - μL) ∧
      (∀ par, hubWitnessR δR par → S.HubQ par μL) :=
  ⟨C.surfS, rfl, rfl, fun par x hx h => C.edge_main par x hx h, fun par h => C.hub_main par h⟩

end Lin
end AllAxes
end FlatDurer
