module

public import FlatDurer.AllAxes.Proof_ax_isFace_cells_Cell

public section

/-!
# `ax_isFace_cells`, part 5: the coarse margin lemma for a cell

`cell_margin`: for the cell `((i, j), k)` with normal `n = cellA1 × cellA2` and centre point
`c = cenPt i j`: `⟪n, c⟫ ≥ h²/1500`, every centre point, lattice point, the south pole and the four
apexes `w` satisfy `⟪n, w - c⟫ ≤ 0`, with `⟪n, w - c⟫ ≤ -axM0` unless `w` is a corner of the cell.
-/

namespace FlatDurer
namespace AllAxes
namespace AxC

theorem pow_alphaD (θ N1 N2 D α Dm : ℝ) (e : α = -(N1 + θ * N2) / D) (hD0 : 0 < D) (hD : D ≤ Dm)
    (θ0 : 0 ≤ θ) (hN2 : 0 ≤ N2) (m : ℝ) (hm : m ≤ N1) (hm0 : 0 ≤ m) : α ≤ -(m / Dm) := by
  have hDm : 0 < Dm := lt_of_lt_of_le hD0 hD
  rw [e, neg_div, neg_le_neg_iff, le_div_iff₀ hD0]
  have : 0 ≤ θ * N2 := mul_nonneg θ0 hN2
  have : m / Dm * D ≤ m / Dm * Dm := mul_le_mul_of_nonneg_left hD (by positivity)
  rw [div_mul_cancel₀ _ hDm.ne'] at this
  linarith

theorem num_M0 :
    axM0 ≤ hh ^ 2 / 9 * (hh ^ 2 / 1500) / 6 ∧ axM0 ≤ 1 * (hh ^ 2 / 1500) / 6 ∧
      axM0 ≤ 1 / 10 * (1 / 2) * (hh ^ 2 / 1500) / 6 := by
  have p := hh_pos
  have q := hh_le
  have p4 : 0 ≤ hh ^ 4 := by positivity
  have p2 : 0 ≤ hh ^ 2 := by positivity
  have e5 : hh ^ 5 = hh ^ 4 * hh := by ring
  have e4 : hh ^ 4 = hh ^ 2 * hh ^ 2 := by ring
  have h2 : hh ^ 2 ≤ 1 / 1024 := by nlinarith
  have i1 : hh ^ 4 * hh ≤ hh ^ 4 * (1 / 1024) := mul_le_mul_of_nonneg_left q p4
  have i2 : hh ^ 2 * hh ^ 2 ≤ hh ^ 2 * (1 / 1024) := mul_le_mul_of_nonneg_left h2 p2
  unfold axM0
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

theorem cenPt_eq (i j : ℤ) :
    cenPt i j = (1 - hh ^ 3) • sig (hh * ((i : ℝ) + 1 / 2)) (hh * ((j : ℝ) + 1 / 2)) := by
  rw [cenPt, dd_eq]

theorem marg_cen_core (b K α t d : ℝ) (hb0 : 0 < b) (hK0 : 0 ≤ K) (key : b * t = α * K)
    (hα : α ≤ -(d * b)) : t ≤ -(d * K) := by
  have h1 : b * t ≤ b * (-(d * K)) := by
    rw [key]; nlinarith [mul_le_mul_of_nonneg_right hα hK0]
  exact le_of_mul_le_mul_left h1 hb0

/-- The `σ`-formula of the coarse plane function of a cell. -/
@[expose] def SigForm (g : E3) (b θ : ℝ) (P1 P2 Q1 Q2 R1 R2 : ℤ) : Prop :=
  ∀ u w : ℝ, inner ℝ g (sig u w) - b =
    -(((u - hh * P1) * (u - hh * Q1) + (w - hh * P2) * (w - hh * Q2)) +
      θ * ((u - hh * P1) * (u - hh * R1) + (w - hh * P2) * (w - hh * R2))) / (1 + u ^ 2 + w ^ 2)

theorem cen_alpha (g : E3) (b θ : ℝ) (P1 P2 Q1 Q2 R1 R2 i' j' : ℤ) (θ0 : 0 ≤ θ)
    (gsig : SigForm g b θ P1 P2 Q1 Q2 R1 R2)
    (hCA : 0 ≤ (2 * i' + 1 - 2 * P1) * (2 * i' + 1 - 2 * Q1) + (2 * j' + 1 - 2 * P2) * (2 * j' + 1 - 2 * Q2))
    (hCB : 0 ≤ (2 * i' + 1 - 2 * P1) * (2 * i' + 1 - 2 * R1) + (2 * j' + 1 - 2 * P2) * (2 * j' + 1 - 2 * R2)) :
    inner ℝ g (cenPt i' j') - b ≤ -(hh ^ 3 * b) := by
  have hCAr : (0 : ℝ) ≤ ((2 * i' + 1 - 2 * P1) * (2 * i' + 1 - 2 * Q1) +
      (2 * j' + 1 - 2 * P2) * (2 * j' + 1 - 2 * Q2) : ℤ) := by exact_mod_cast hCA
  have hCBr : (0 : ℝ) ≤ ((2 * i' + 1 - 2 * P1) * (2 * i' + 1 - 2 * R1) +
      (2 * j' + 1 - 2 * P2) * (2 * j' + 1 - 2 * R2) : ℤ) := by exact_mod_cast hCB
  have hsig := gsig (hh * ((i' : ℝ) + 1 / 2)) (hh * ((j' : ℝ) + 1 / 2))
  have eN1 : (hh * ((i' : ℝ) + 1 / 2) - hh * P1) * (hh * ((i' : ℝ) + 1 / 2) - hh * Q1) +
      (hh * ((j' : ℝ) + 1 / 2) - hh * P2) * (hh * ((j' : ℝ) + 1 / 2) - hh * Q2) =
      hh ^ 2 / 4 * (((2 * i' + 1 - 2 * P1) * (2 * i' + 1 - 2 * Q1) +
        (2 * j' + 1 - 2 * P2) * (2 * j' + 1 - 2 * Q2) : ℤ) : ℝ) := by push_cast; ring
  have eN2 : (hh * ((i' : ℝ) + 1 / 2) - hh * P1) * (hh * ((i' : ℝ) + 1 / 2) - hh * R1) +
      (hh * ((j' : ℝ) + 1 / 2) - hh * P2) * (hh * ((j' : ℝ) + 1 / 2) - hh * R2) =
      hh ^ 2 / 4 * (((2 * i' + 1 - 2 * P1) * (2 * i' + 1 - 2 * R1) +
        (2 * j' + 1 - 2 * P2) * (2 * j' + 1 - 2 * R2) : ℤ) : ℝ) := by push_cast; ring
  rw [eN1, eN2] at hsig
  have hα0 : inner ℝ g (sig (hh * ((i' : ℝ) + 1 / 2)) (hh * ((j' : ℝ) + 1 / 2))) - b ≤ 0 := by
    have := pow_alphaD θ _ _ _ _ _ hsig (by positivity) le_rfl θ0
      (mul_nonneg (by positivity) hCBr) 0 (mul_nonneg (by positivity) hCAr) le_rfl
    simpa using this
  rw [cenPt_eq, aff_smul]
  have d3 : hh ^ 3 ≤ 1 / 1024 := (num_d hh hh_pos hh_le).2.2
  have : (0 : ℝ) ≤ 1 - hh ^ 3 := by linarith
  nlinarith [mul_nonpos_of_nonneg_of_nonpos this hα0]

theorem lat_alpha (g : E3) (b θ : ℝ) (P1 P2 Q1 Q2 R1 R2 a b' : ℤ) (θ0 : 0 ≤ θ)
    (gsig : SigForm g b θ P1 P2 Q1 Q2 R1 R2)
    (ha1 : -NN ≤ a) (ha2 : a ≤ NN) (hb1 : -NN ≤ b') (hb2 : b' ≤ NN)
    (hIA : 0 ≤ (a - P1) * (a - Q1) + (b' - P2) * (b' - Q2))
    (hIB : 0 ≤ (a - P1) * (a - R1) + (b' - P2) * (b' - R2)) :
    inner ℝ g (latPt a b') - b ≤ 0 ∧
      (1 ≤ (a - P1) * (a - Q1) + (b' - P2) * (b' - Q2) → inner ℝ g (latPt a b') - b ≤ -(hh ^ 2 / 9)) := by
  have hIAr : (0 : ℝ) ≤ ((a - P1) * (a - Q1) + (b' - P2) * (b' - Q2) : ℤ) := by exact_mod_cast hIA
  have hIBr : (0 : ℝ) ≤ ((a - P1) * (a - R1) + (b' - P2) * (b' - R2) : ℤ) := by exact_mod_cast hIB
  have hsig := gsig (hh * a) (hh * b')
  have eN1 : (hh * (a : ℝ) - hh * P1) * (hh * a - hh * Q1) + (hh * (b' : ℝ) - hh * P2) * (hh * b' - hh * Q2) =
      hh ^ 2 * (((a - P1) * (a - Q1) + (b' - P2) * (b' - Q2) : ℤ) : ℝ) := by push_cast; ring
  have eN2 : (hh * (a : ℝ) - hh * P1) * (hh * a - hh * R1) + (hh * (b' : ℝ) - hh * P2) * (hh * b' - hh * R2) =
      hh ^ 2 * (((a - P1) * (a - R1) + (b' - P2) * (b' - R2) : ℤ) : ℝ) := by push_cast; ring
  rw [eN1, eN2] at hsig
  have hD9 : 1 + (hh * (a : ℝ)) ^ 2 + (hh * (b' : ℝ)) ^ 2 ≤ 9 := by
    have := sq_le_four_of_abs (abs_hh_mul ha1 ha2)
    have := sq_le_four_of_abs (abs_hh_mul hb1 hb2)
    linarith
  have hN2 : 0 ≤ hh ^ 2 * (((a - P1) * (a - R1) + (b' - P2) * (b' - R2) : ℤ) : ℝ) :=
    mul_nonneg (by positivity) hIBr
  rw [show latPt a b' = sig (hh * a) (hh * b') from rfl]
  refine ⟨?_, fun h1 => ?_⟩
  · have hα := pow_alphaD θ _ _ _ _ 9 hsig (by positivity) hD9 θ0 hN2 0
      (mul_nonneg (by positivity) hIAr) le_rfl
    simpa using hα
  · have hIA1r : (1 : ℝ) ≤ ((a - P1) * (a - Q1) + (b' - P2) * (b' - Q2) : ℤ) := by exact_mod_cast h1
    have h2 : hh ^ 2 * 1 ≤ hh ^ 2 * (((a - P1) * (a - Q1) + (b' - P2) * (b' - Q2) : ℤ) : ℝ) :=
      mul_le_mul_of_nonneg_left hIA1r (by positivity)
    exact pow_alphaD θ _ _ _ _ 9 hsig (by positivity) hD9 θ0 hN2 (hh ^ 2) (by linarith)
      (by positivity)

theorem sq_diff_le (P Q : ℤ) (h : P - Q = 0 ∨ P - Q = 1 ∨ P - Q = -1) :
    ((hh * P : ℝ) - hh * Q) ^ 2 ≤ hh ^ 2 := by
  have e : ((hh * P : ℝ) - hh * Q) ^ 2 = hh ^ 2 * (((P - Q) * (P - Q) : ℤ) : ℝ) := by push_cast; ring
  rw [e]
  have : (P - Q) * (P - Q) ≤ 1 := by rcases h with h | h | h <;> rw [h] <;> norm_num
  have h' : (((P - Q) * (P - Q) : ℤ) : ℝ) ≤ 1 := by exact_mod_cast this
  have := mul_le_mul_of_nonneg_left h' (sq_nonneg hh)
  linarith

/-- The coarse margin lemma. -/
theorem cell_margin (i j : ℤ) (k : ℕ) (hi : -NN ≤ i) (hi' : i < NN) (hj : -NN ≤ j) (hj' : j < NN)
    (hk : k < 4) :
    hh ^ 2 / 1500 ≤ inner ℝ (crossE (cellA1 ((i, j), k)) (cellA2 ((i, j), k))) (cenPt i j) ∧
    (∀ i' j' : ℤ, -NN ≤ i' → i' < NN → -NN ≤ j' → j' < NN →
      inner ℝ (crossE (cellA1 ((i, j), k)) (cellA2 ((i, j), k))) (cenPt i' j' - cenPt i j) ≤ 0 ∧
      ((i', j') ≠ (i, j) →
        inner ℝ (crossE (cellA1 ((i, j), k)) (cellA2 ((i, j), k))) (cenPt i' j' - cenPt i j) ≤
          -axM0)) ∧
    (∀ a b : ℤ, -NN ≤ a → a ≤ NN → -NN ≤ b → b ≤ NN →
      inner ℝ (crossE (cellA1 ((i, j), k)) (cellA2 ((i, j), k))) (latPt a b - cenPt i j) ≤ 0 ∧
      ((a, b) ≠ sqCorner i j k → (a, b) ≠ sqCorner i j (k + 1) →
        inner ℝ (crossE (cellA1 ((i, j), k)) (cellA2 ((i, j), k))) (latPt a b - cenPt i j) ≤
          -axM0)) ∧
    inner ℝ (crossE (cellA1 ((i, j), k)) (cellA2 ((i, j), k))) (southPole - cenPt i j) ≤ -axM0 ∧
    inner ℝ (crossE (cellA1 ((i, j), k)) (cellA2 ((i, j), k))) (apexE - cenPt i j) ≤ -axM0 ∧
    inner ℝ (crossE (cellA1 ((i, j), k)) (cellA2 ((i, j), k))) (apexN - cenPt i j) ≤ -axM0 ∧
    inner ℝ (crossE (cellA1 ((i, j), k)) (cellA2 ((i, j), k))) (apexW - cenPt i j) ≤ -axM0 ∧
    inner ℝ (crossE (cellA1 ((i, j), k)) (cellA2 ((i, j), k))) (apexS - cenPt i j) ≤ -axM0 := by
  obtain ⟨s1, s2, hs1, hs2, e1, e2, e3, e4, e5, e6⟩ := sqc i j k hk
  obtain ⟨cb1, cb2, cb3, cb4⟩ := sqCorner_bounds i j k hi hi' hj hj'
  obtain ⟨cq1, cq2, cq3, cq4⟩ := sqCorner_bounds i j (k + 1) hi hi' hj hj'
  obtain ⟨cr1, cr2, cr3, cr4⟩ := sqCorner_bounds i j (k + 2) hi hi' hj hj'
  obtain ⟨P1, hP1⟩ : ∃ P1, P1 = (sqCorner i j k).1 := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ P2, P2 = (sqCorner i j k).2 := ⟨_, rfl⟩
  obtain ⟨Q1, hQ1⟩ : ∃ Q1, Q1 = (sqCorner i j (k + 1)).1 := ⟨_, rfl⟩
  obtain ⟨Q2, hQ2⟩ : ∃ Q2, Q2 = (sqCorner i j (k + 1)).2 := ⟨_, rfl⟩
  obtain ⟨R1, hR1⟩ : ∃ R1, R1 = (sqCorner i j (k + 2)).1 := ⟨_, rfl⟩
  obtain ⟨R2, hR2⟩ : ∃ R2, R2 = (sqCorner i j (k + 2)).2 := ⟨_, rfl⟩
  rw [← hP1] at e1 cb1 cb2
  rw [← hP2] at e2 cb3 cb4
  rw [← hQ1] at e3 cq1 cq2
  rw [← hQ2] at e4 cq3 cq4
  rw [← hR1] at e5 cr1 cr2
  rw [← hR2] at e6 cr3 cr4
  have hA1 : cellA1 ((i, j), k) = latPt P1 P2 - cenPt i j := by rw [hP1, hP2]; rfl
  have hA2 : cellA2 ((i, j), k) = latPt Q1 Q2 - cenPt i j := by rw [hQ1, hQ2]; rfl
  have hPeq : sqCorner i j k = (P1, P2) := by rw [hP1, hP2]
  have hQeq : sqCorner i j (k + 1) = (Q1, Q2) := by rw [hQ1, hQ2]
  rw [hA1, hA2, hPeq, hQeq]
  have r1 : (2 : ℝ) * P1 = 2 * i + 1 + s1 := by exact_mod_cast e1
  have r2 : (2 : ℝ) * P2 = 2 * j + 1 + s2 := by exact_mod_cast e2
  have r3 : (2 : ℝ) * Q1 = 2 * i + 1 - s2 := by exact_mod_cast e3
  have r4 : (2 : ℝ) * Q2 = 2 * j + 1 + s1 := by exact_mod_cast e4
  have r5 : (2 : ℝ) * R1 = 2 * i + 1 - s1 := by exact_mod_cast e5
  have r6 : (2 : ℝ) * R2 = 2 * j + 1 - s2 := by exact_mod_cast e6
  have hs1r : (s1 : ℝ) ^ 2 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
  have hs2r : (s2 : ℝ) ^ 2 = 1 := by rcases hs2 with rfl | rfl <;> norm_num
  obtain ⟨g, b, θ, θ0, hb0, hb1, gc, gp, gp', gsig', gpole, hK⟩ :=
    cellGeom hh (hh * ((i : ℝ) + 1 / 2)) (hh * ((j : ℝ) + 1 / 2)) s1 s2 (hh * P1) (hh * P2)
      (hh * Q1) (hh * Q2) (hh * R1) (hh * R2) hh_pos hh_le hs1r hs2r (abs_hh_half hi hi')
      (abs_hh_half hj hj') (by linear_combination (hh / 2) * r1)
      (by linear_combination (hh / 2) * r2) (by linear_combination (hh / 2) * r3)
      (by linear_combination (hh / 2) * r4) (by linear_combination (hh / 2) * r5)
      (by linear_combination (hh / 2) * r6)
  have gsig : SigForm g b θ P1 P2 Q1 Q2 R1 R2 := gsig'
  clear gsig'
  have hlat : ∀ a b : ℤ, latPt a b = sig (hh * a) (hh * b) := fun _ _ => rfl
  rw [hlat P1 P2, hlat Q1 Q2, cenPt_eq i j]
  obtain ⟨c, hc⟩ : ∃ c : E3, c = (1 - hh ^ 3) • sig (hh * ((i : ℝ) + 1 / 2)) (hh * ((j : ℝ) + 1 / 2)) :=
    ⟨_, rfl⟩
  rw [← hc] at gc hK ⊢
  obtain ⟨n, hn⟩ : ∃ n : E3, n = crossE (sig (hh * P1) (hh * P2) - c) (sig (hh * Q1) (hh * Q2) - c) :=
    ⟨_, rfl⟩
  rw [← hn] at hK ⊢
  -- proportionality
  have hprop : ∀ y : E3, b * inner ℝ n (y - c) = (inner ℝ g y - b) * inner ℝ n c := by
    intro y
    have := prop_normal g (sig (hh * P1) (hh * P2) - c) (sig (hh * Q1) (hh * Q2) - c) (y - c) c
      (by rw [inner_sub_right, gp, gc, sub_self]) (by rw [inner_sub_right, gp', gc, sub_self])
    rw [← hn, inner_sub_right g y c, gc] at this
    linarith
  have hP0 : (0 : ℝ) ≤ hh ^ 2 / 1500 := by positivity
  obtain ⟨M1, M2, M3⟩ := num_M0
  have hh2 : 0 < hh := hh_pos
  have d3 : hh ^ 3 ≤ 1 / 1024 := (num_d hh hh_pos hh_le).2.2
  refine ⟨hK, ?_, ?_, ?_, ?_⟩
  · -- centre points
    intro i' j' hi1 hi2 hj1 hj2
    by_cases hij : (i', j') = (i, j)
    · rw [Prod.mk.injEq] at hij
      obtain ⟨rfl, rfl⟩ := hij
      rw [cenPt_eq, ← hc, sub_self, inner_zero_right]
      exact ⟨le_rfl, fun h => absurd rfl h⟩
    · obtain ⟨hCA, hCB⟩ := cenInt i j P1 P2 Q1 Q2 R1 R2 s1 s2 i' j' hs1 hs2 e1 e2 e3 e4 e5 e6
      have hαc := cen_alpha g b θ P1 P2 Q1 Q2 R1 R2 i' j' θ0 gsig hCA (hCB hij)
      have ht := marg_cen_core b (inner ℝ n c) _ _ (hh ^ 3) hb0 (le_trans hP0 hK)
        (hprop (cenPt i' j')) hαc
      have h3 : hh ^ 3 * (hh ^ 2 / 1500) ≤ hh ^ 3 * inner ℝ n c :=
        mul_le_mul_of_nonneg_left hK (by positivity)
      have h4 : axM0 = hh ^ 3 * (hh ^ 2 / 1500) := by unfold axM0; ring
      have ht' : inner ℝ n (cenPt i' j' - c) ≤ -axM0 := by linarith
      exact ⟨le_trans ht' (by linarith [axM0_pos]), fun _ => ht'⟩
  · -- lattice points
    intro a b' ha1 ha2 hb1' hb2'
    obtain ⟨hIA, hIB, hoff⟩ := latInt i j P1 P2 Q1 Q2 R1 R2 s1 s2 a b' hs1 hs2 e1 e2 e3 e4 e5 e6
    obtain ⟨hα0, hα1⟩ := lat_alpha g b θ P1 P2 Q1 Q2 R1 R2 a b' θ0 gsig ha1 ha2 hb1' hb2' hIA hIB
    have key := hprop (latPt a b')
    refine ⟨marg_le0 b (inner ℝ n c) _ _ hb0 (le_trans hP0 hK) key hα0, fun hne1 hne2 => ?_⟩
    have := marg_lemma b (inner ℝ n c) _ _ (hh ^ 2 / 9) _ hb0 hb1 hP0 hK key
      (hα1 (hoff hne1 hne2)) (by positivity)
    linarith
  · -- south pole
    have key := hprop southPole
    have := marg_lemma b (inner ℝ n c) _ _ 1 _ hb0 hb1 hP0 hK key (by rw [gpole]; linarith)
      (by norm_num)
    linarith
  · -- apexes
    have bx1 := abs_hh_mul cb1 cb2
    have by1 := abs_hh_mul cb3 cb4
    have bx2 := abs_hh_mul cq1 cq2
    have by2 := abs_hh_mul cq3 cq4
    have bx3 := abs_hh_mul cr1 cr2
    have by3 := abs_hh_mul cr3 cr4
    have hd1 := sq_diff_le P1 Q1 (by rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> omega)
    have hd2 := sq_diff_le P2 Q2 (by rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> omega)
    have hd3 := sq_diff_le P1 R1 (by rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> omega)
    have hd4 := sq_diff_le P2 R2 (by rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> omega)
    have hh1 : hh ^ 2 ≤ 1 := by linarith [(num_d hh hh_pos hh_le).2.1]
    obtain ⟨D1, D2, D3, D4⟩ := apex_pow _ _ _ _ hh bx1 by1 bx2 by2 hd1 hd2 hh1
    obtain ⟨Q1', Q2', Q3', Q4'⟩ := apex_pow _ _ _ _ hh bx1 by1 bx3 by3 hd3 hd4 hh1
    have apex : ∀ u w : ℝ, 1 + u ^ 2 + w ^ 2 = 10 →
        1 / 2 ≤ (u - hh * P1) * (u - hh * Q1) + (w - hh * P2) * (w - hh * Q2) →
        1 / 2 ≤ (u - hh * P1) * (u - hh * R1) + (w - hh * P2) * (w - hh * R2) →
        inner ℝ n (sig u w - c) ≤ -axM0 := by
      intro u w hD hA hB
      have hsig := gsig u w
      rw [hD] at hsig
      clear gsig
      have hα := pow_alphaD θ _ _ _ _ 10 hsig (by norm_num) le_rfl θ0 (by linarith) (1 / 2)
        hA (by norm_num)
      have key := hprop (sig u w)
      have := marg_lemma b (inner ℝ n c) _ _ (1 / 10 * (1 / 2)) _ hb0 hb1 hP0 hK key
        (by linarith) (by norm_num)
      linarith
    refine ⟨apex 3 0 (by norm_num) D1 Q1', apex 0 3 (by norm_num) D3 Q3',
      apex (-3) 0 (by norm_num) D2 Q2', apex 0 (-3) (by norm_num) D4 Q4'⟩

end AxC
end AllAxes
end FlatDurer
