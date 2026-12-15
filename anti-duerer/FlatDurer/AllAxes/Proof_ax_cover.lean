module

public import FlatDurer.AllAxes.Proof_ax_cover_Cell

public section

/-!
# AllAxes, covering (§4.5): `ax_cover_proof`

Every point `w = (ξ, 0)` of the octagon `Ω₁` is a convex combination of the projections of the
corners of a cell face or an apex face.

* `ξ₁ > 2` (and the three symmetric cases): fan of the apex over the side points;
* `ξ ∈ [-2, 2]²`: in the lattice square `Q` containing `ξ` the projected centre point is
  `λ m_Q` with `1 - 9δ ≤ λ ≤ 1`, so it lies in the middle half of `Q`; the four triangles from it
  cover `Q` (`square_fan`); in the projected coarse triangle the template faces cover
  (`cone_cover`, with the orientation estimate `cell_abstract`).
-/

namespace FlatDurer
namespace AllAxes
namespace AxCover

open Set

/-! ## Constants -/

theorem hh_pos : 0 < hh := by unfold hh; positivity

theorem hh_small : hh ≤ 1 / 1000 := by unfold hh; norm_num

theorem NN_pos : (0 : ℤ) < NN := by unfold NN; norm_num

theorem dd_eq : dd = hh ^ 3 := by unfold dd; rfl

theorem dd_pos : 0 < dd := by rw [dd_eq]; exact pow_pos hh_pos 3

theorem dd_small : dd ≤ 1 / 1000 := by
  rw [dd_eq]
  have := hh_pos; have := hh_small
  have h2 : hh ^ 2 ≤ 1 := by nlinarith
  nlinarith

theorem dd_hh : 18 * dd ≤ hh / 4 := by
  rw [dd_eq]
  have hp := hh_pos; have hs := hh_small
  have h2 : hh ^ 2 ≤ 1 / 1000000 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h2 hp.le]

/-- The lattice interval containing a point of `[-2, 2]`. -/
theorem clamp (q : ℝ) (h1 : -2 ≤ q) (h2 : q ≤ 2) :
    ∃ j : ℤ, -NN ≤ j ∧ j < NN ∧ hh * j ≤ q ∧ q ≤ hh * (j + 1) := by
  have hp := hh_pos
  have hN := hh_NN
  have hN0 := NN_pos
  obtain ⟨f, hf⟩ : ∃ f, f = ⌊q / hh⌋ := ⟨_, rfl⟩
  refine ⟨min f (NN - 1), ?_, by omega, ?_, ?_⟩
  · apply le_min
    · rw [hf, Int.le_floor, le_div_iff₀ hp]; push_cast; linarith
    · omega
  · have h3 : ((min f (NN - 1) : ℤ) : ℝ) ≤ f := by exact_mod_cast min_le_left _ _
    have h4 : (f : ℝ) ≤ q / hh := by rw [hf]; exact Int.floor_le _
    rw [le_div_iff₀ hp] at h4
    nlinarith [mul_le_mul_of_nonneg_left h3 hp.le]
  · rcases le_total f (NN - 1) with h | h
    · rw [min_eq_left h]
      have h5 := Int.lt_floor_add_one (q / hh)
      rw [← hf, div_lt_iff₀ hp] at h5
      linarith
    · rw [min_eq_right h]; push_cast; linarith

/-- A point of a side segment of length `4 s` is a combination of two consecutive scaled side
points. -/
theorem fan1d (s q : ℝ) (hs : 0 ≤ s) (hq1 : q ≤ 2 * s) (hq2 : -(2 * s) ≤ q) :
    ∃ j : ℤ, -NN ≤ j ∧ j < NN ∧ ∃ l0 l1 : ℝ, 0 ≤ l0 ∧ 0 ≤ l1 ∧ l0 + l1 = s ∧
      l0 * (hh * j) + l1 * (hh * (j + 1)) = q := by
  have hp := hh_pos
  rcases hs.lt_or_eq with hs' | hs'
  · obtain ⟨j, hj1, hj2, hj3, hj4⟩ := clamp (q / s)
      (by rw [le_div_iff₀ hs']; linarith) (by rw [div_le_iff₀ hs']; linarith)
    have hsn := hs'.ne'
    have hpn := hp.ne'
    refine ⟨j, hj1, hj2, s - s * (q / s - hh * j) / hh, s * (q / s - hh * j) / hh, ?_, ?_,
      by ring, ?_⟩
    · have : s * (q / s - hh * j) / hh ≤ s := by
        rw [div_le_iff₀ hp]
        nlinarith [mul_le_mul_of_nonneg_left (show q / s - hh * j ≤ hh by linarith) hs]
      linarith
    · exact div_nonneg (mul_nonneg hs (by linarith)) hp.le
    · field_simp
      ring
  · subst hs'
    have hq : q = 0 := by linarith
    exact ⟨0, by have := NN_pos; omega, NN_pos, 0, 0, le_rfl, le_rfl, by ring, by simp [hq]⟩

/-! ## Template rows -/

theorem row_check : templateTable.all (fun r => decide (0 ≤ r.1) && decide (0 ≤ r.2.1) &&
    decide (r.1 + r.2.1 ≤ 2 ^ 168) && decide (0 ≤ r.2.2) && decide (r.2.2 ≤ 2 ^ 296)) = true := by
  decide +kernel

theorem row_bounds (t : ℕ) : 0 ≤ (templateRow t).1 ∧ 0 ≤ (templateRow t).2.1 ∧
    (templateRow t).1 + (templateRow t).2.1 ≤ 2 ^ 168 ∧ 0 ≤ (templateRow t).2.2 ∧
    (templateRow t).2.2 ≤ 2 ^ 296 := by
  unfold templateRow
  rw [List.getD_eq_getElem?_getD]
  cases h : templateTable[t]? with
  | none => simp
  | some r =>
    have hr := List.all_eq_true.1 row_check r (List.mem_of_getElem? h)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    simp only [Option.getD_some]
    exact ⟨hr.1.1.1.1, hr.1.1.1.2, hr.1.1.2, hr.1.2, hr.2⟩

theorem row_corners :
    templateRow 0 = (0, 0, 0) ∧ templateRow 1 = (2 ^ 168, 0, 0) ∧ templateRow 2 = (0, 2 ^ 168, 0) := by
  decide +kernel

theorem tVec0 (t : ℕ) : tVec t 0 = ((templateRow t).1 : ℝ) / 2 ^ 168 := by simp [tVec, tP]
theorem tVec1 (t : ℕ) : tVec t 1 = ((templateRow t).2.1 : ℝ) / 2 ^ 168 := by simp [tVec, tP]
theorem tVec2 (t : ℕ) : tVec t 2 = ((templateRow t).2.2 : ℝ) / 2 ^ 296 := by simp [tVec, tZ]

theorem tX_nonneg (t : ℕ) : 0 ≤ tVec t 0 := by
  rw [tVec0]; exact div_nonneg (Int.cast_nonneg (row_bounds t).1) (by positivity)

theorem tY_nonneg (t : ℕ) : 0 ≤ tVec t 1 := by
  rw [tVec1]; exact div_nonneg (Int.cast_nonneg (row_bounds t).2.1) (by positivity)

theorem tXY_le (t : ℕ) : tVec t 0 + tVec t 1 ≤ 1 := by
  rw [tVec0, tVec1, ← add_div, div_le_one (by positivity)]
  have := (Int.cast_le (R := ℝ)).2 (row_bounds t).2.2.1
  push_cast at this
  have h2 : ((2 : ℝ) ^ 168) = 374144419156711147060143317175368453031918731001856 := by norm_num
  rw [h2]; exact this

theorem tZ_nonneg (t : ℕ) : 0 ≤ tVec t 2 := by
  rw [tVec2]; exact div_nonneg (Int.cast_nonneg (row_bounds t).2.2.2.1) (by positivity)

theorem tZ_le (t : ℕ) : tVec t 2 ≤ 1 := by
  rw [tVec2, div_le_one (by positivity)]
  have := (Int.cast_le (R := ℝ)).2 (row_bounds t).2.2.2.2
  push_cast at this
  exact this

theorem tDelta (a b d : ℕ) (h : 0 < orient2 (templateRow a) (templateRow b) (templateRow d)) :
    (1 / 2) ^ 336 ≤ (tVec b 0 - tVec a 0) * (tVec d 1 - tVec a 1) -
      (tVec b 1 - tVec a 1) * (tVec d 0 - tVec a 0) := by
  have e : (tVec b 0 - tVec a 0) * (tVec d 1 - tVec a 1) -
      (tVec b 1 - tVec a 1) * (tVec d 0 - tVec a 0) =
      ((orient2 (templateRow a) (templateRow b) (templateRow d) : ℤ) : ℝ) / 2 ^ 336 := by
    rw [tVec0, tVec0, tVec0, tVec1, tVec1, tVec1]
    unfold orient2
    push_cast
    field_simp
    try ring
  rw [e, one_div_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (1 : ℤ) ≤ orient2 (templateRow a) (templateRow b) (templateRow d) := h
  have := (Int.cast_le (R := ℝ)).2 this
  rw [Int.cast_one] at this
  exact this

/-! ## Lattice points, centre points -/

theorem coord_range (i : ℤ) (hi : -NN ≤ i) (hi' : i ≤ NN) : -2 ≤ hh * i ∧ hh * i ≤ 2 := by
  have hp := hh_pos
  have hN := hh_NN
  have h1 : ((-NN : ℤ) : ℝ) ≤ i := by exact_mod_cast hi
  have h2 : (i : ℝ) ≤ NN := by exact_mod_cast hi'
  push_cast at h1
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 hp.le]
  · nlinarith [mul_le_mul_of_nonneg_left h2 hp.le]

theorem sqCorner_range (i j : ℤ) (k : ℕ) : i ≤ (sqCorner i j k).1 ∧ (sqCorner i j k).1 ≤ i + 1 ∧
    j ≤ (sqCorner i j k).2 ∧ (sqCorner i j k).2 ≤ j + 1 := by
  unfold sqCorner
  split <;> (dsimp only; omega)

theorem proj_lat0 (I J : ℤ) : proj (latPt I J) 0 = hh * I := by
  unfold latPt; rw [proj_sig]; simp

theorem proj_lat1 (I J : ℤ) : proj (latPt I J) 1 = hh * J := by
  unfold latPt; rw [proj_sig]; simp

theorem lat_facts (I J : ℤ) (hI : -NN ≤ I) (hI' : I ≤ NN) (hJ : -NN ≤ J) (hJ' : J ≤ NN) :
    ‖latPt I J‖ ≤ 1 ∧ 1 / 9 ≤ 1 + latPt I J 2 := by
  obtain ⟨a1, a2⟩ := coord_range I hI hI'
  obtain ⟨b1, b2⟩ := coord_range J hJ hJ'
  unfold latPt
  refine ⟨(norm_sig _ _).le, ?_⟩
  rw [sig_two, le_div_iff₀ (one_add_sq_pos _ _)]
  nlinarith

theorem cen_generic (a b : ℝ) (ha : |a| ≤ 2) (hb : |b| ≤ 2) :
    ‖(1 - dd) • sig a b‖ ≤ 1 ∧ 1 / 9 ≤ 1 + ((1 - dd) • sig a b) 2 ∧
      ∃ lam : ℝ, 1 - 9 * dd ≤ lam ∧ lam ≤ 1 ∧ proj ((1 - dd) • sig a b) 0 = lam * a ∧
        proj ((1 - dd) • sig a b) 1 = lam * b := by
  have hd0 := dd_pos
  have hd1 := dd_small
  have ha2 : a ^ 2 ≤ 4 := by
    have := sq_abs a; nlinarith [abs_nonneg a]
  have hb2 : b ^ 2 ≤ 4 := by
    have := sq_abs b; nlinarith [abs_nonneg b]
  have hρ : 0 < 1 + a ^ 2 + b ^ 2 := one_add_sq_pos a b
  have hden : 1 ≤ 2 - dd * (1 - (a ^ 2 + b ^ 2)) := by nlinarith [sq_nonneg a, sq_nonneg b]
  have e2 : 1 + ((1 - dd) • sig a b) 2 = (2 - dd * (1 - (a ^ 2 + b ^ 2))) / (1 + a ^ 2 + b ^ 2) := by
    simp only [PiLp.smul_apply, smul_eq_mul, sig]
    simp
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_smul, norm_sig, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  · rw [e2, le_div_iff₀ hρ]; nlinarith
  · refine ⟨2 * (1 - dd) / (2 - dd * (1 - (a ^ 2 + b ^ 2))), ?_, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg a, sq_nonneg b, mul_pos hd0 hd0]
    · rw [div_le_one (by linarith)]
      nlinarith [sq_nonneg a, sq_nonneg b]
    · rw [proj0, e2]
      simp only [PiLp.smul_apply, smul_eq_mul, sig]
      simp
      field_simp
    · rw [proj1, e2]
      simp only [PiLp.smul_apply, smul_eq_mul, sig]
      simp
      field_simp

theorem center_u (i : ℤ) (lam : ℝ) (h1 : 1 - 9 * dd ≤ lam) (h2 : lam ≤ 1)
    (hm : |hh * (i + 1 / 2)| ≤ 2) :
    ∃ u : ℝ, 1 / 4 ≤ u ∧ u ≤ 3 / 4 ∧ lam * (hh * (i + 1 / 2)) = hh * i + u * hh := by
  have hp := hh_pos
  have hdh := dd_hh
  have key : lam * (hh * (i + 1 / 2)) - hh * i = hh / 2 - (1 - lam) * (hh * (i + 1 / 2)) := by
    ring
  have hb : |(1 - lam) * (hh * (i + 1 / 2))| ≤ 18 * dd := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    nlinarith [abs_nonneg (hh * (i + 1 / 2))]
  have hb' := abs_le.1 hb
  refine ⟨(lam * (hh * (i + 1 / 2)) - hh * i) / hh, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hp]; linarith
  · rw [div_le_iff₀ hp]; linarith
  · rw [div_mul_cancel₀ _ hp.ne']; ring

theorem half_range (i : ℤ) (hi : -NN ≤ i) (hi' : i < NN) : |hh * (i + 1 / 2)| ≤ 2 := by
  obtain ⟨a1, a2⟩ := coord_range i hi hi'.le
  obtain ⟨b1, b2⟩ := coord_range (i + 1) (by omega) (by omega)
  push_cast at b1 b2
  rw [abs_le]; constructor <;> nlinarith

theorem cen_facts (i j : ℤ) (hi : -NN ≤ i) (hi' : i < NN) (hj : -NN ≤ j) (hj' : j < NN) :
    ‖cenPt i j‖ ≤ 1 ∧ 1 / 9 ≤ 1 + cenPt i j 2 ∧
      ∃ u v : ℝ, 1 / 4 ≤ u ∧ u ≤ 3 / 4 ∧ 1 / 4 ≤ v ∧ v ≤ 3 / 4 ∧
        proj (cenPt i j) 0 = hh * i + u * hh ∧ proj (cenPt i j) 1 = hh * j + v * hh := by
  obtain ⟨h1, h2, lam, hl1, hl2, hP0, hP1⟩ :=
    cen_generic (hh * (i + 1 / 2)) (hh * (j + 1 / 2)) (half_range i hi hi') (half_range j hj hj')
  obtain ⟨u, hu1, hu2, hu⟩ := center_u i lam hl1 hl2 (half_range i hi hi')
  obtain ⟨v, hv1, hv2, hv⟩ := center_u j lam hl1 hl2 (half_range j hj hj')
  refine ⟨h1, h2, u, v, hu1, hu2, hv1, hv2, ?_, ?_⟩
  · rw [← hu]; exact hP0
  · rw [← hv]; exact hP1

/-! ## A cell -/

theorem bary_of_coords {a b c w : E3} (hw2 : w 2 = 0) {α β γ : ℝ}
    (h0 : w 0 = α * proj a 0 + β * proj b 0 + γ * proj c 0)
    (h1 : w 1 = α * proj a 1 + β * proj b 1 + γ * proj c 1) :
    w = α • proj a + β • proj b + γ • proj c := by
  apply E3_ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; exact h0
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; exact h1
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, proj2', hw2]; ring

theorem cell_case (i j : ℤ) (k : ℕ) (hi : -NN ≤ i) (hi' : i < NN) (hj : -NN ≤ j) (hj' : j < NN)
    (hk : k < 4) (u v : ℝ) (hu1 : 1 / 4 ≤ u) (hu2 : u ≤ 3 / 4) (hv1 : 1 / 4 ≤ v) (hv2 : v ≤ 3 / 4)
    (hP0 : proj (cenPt i j) 0 = hh * i + u * hh) (hP1 : proj (cenPt i j) 1 = hh * j + v * hh)
    (w : E3) (hw2 : w 2 = 0)
    (htri : Tri2 (hh * i + u * hh) (hh * j + v * hh) (hh * (sqCorner i j k).1)
      (hh * (sqCorner i j k).2) (hh * (sqCorner i j (k + 1)).1) (hh * (sqCorner i j (k + 1)).2)
      (w 0) (w 1)) :
    ∃ F ∈ cellFacesAll ∪ apexFaces, ∃ μ : E3 → ℝ, (∀ p ∈ F, 0 ≤ μ p) ∧ ∑ p ∈ F, μ p = 1 ∧
      ∑ p ∈ F, μ p • proj p = w := by
  classical
  have hp := hh_pos
  have hx : (((i, j), k) : CellIdx) ∈ cellIdx := by
    unfold cellIdx squareIdx
    exact Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_Ico.2 ⟨hi, hi'⟩,
      Finset.mem_Ico.2 ⟨hj, hj'⟩⟩, Finset.mem_range.2 hk⟩
  -- the coarse triangle
  set c := cenPt i j with hcdef
  set p := latPt (sqCorner i j k).1 (sqCorner i j k).2 with hpdef
  set p' := latPt (sqCorner i j (k + 1)).1 (sqCorner i j (k + 1)).2 with hp'def
  obtain ⟨hcn, hc9, -⟩ := cen_facts i j hi hi' hj hj'
  obtain ⟨r1, r2, r3, r4⟩ := sqCorner_range i j k
  obtain ⟨s1, s2, s3, s4⟩ := sqCorner_range i j (k + 1)
  obtain ⟨hpn, hp9⟩ := lat_facts (sqCorner i j k).1 (sqCorner i j k).2 (by omega) (by omega)
    (by omega) (by omega)
  obtain ⟨hp'n, hp'9⟩ := lat_facts (sqCorner i j (k + 1)).1 (sqCorner i j (k + 1)).2 (by omega)
    (by omega) (by omega) (by omega)
  have hc0 : 0 < 1 + c 2 := by linarith
  have hp0 : 0 < 1 + p 2 := by linarith
  have hp'0 : 0 < 1 + p' 2 := by linarith
  -- the coarse orientation
  have hD : hh ^ 2 / 4 ≤ or2 (hh * i + u * hh) (hh * j + v * hh) (hh * (sqCorner i j k).1)
      (hh * (sqCorner i j k).2) (hh * (sqCorner i j (k + 1)).1)
      (hh * (sqCorner i j (k + 1)).2) := by
    have hh2 := sq_nonneg hh
    interval_cases k <;> simp only [sqCorner, or2] <;> push_cast
    · nlinarith [mul_le_mul_of_nonneg_left hv1 hh2]
    · nlinarith [mul_le_mul_of_nonneg_left hu2 hh2]
    · nlinarith [mul_le_mul_of_nonneg_left hv2 hh2]
    · nlinarith [mul_le_mul_of_nonneg_left hu1 hh2]
  have hK : (1 / 2) ^ 200 ≤ det3 (c - southPole) (p - c) (p' - c) := by
    rw [det3_pole c p p' hc0.ne' hp0.ne' hp'0.ne', hP0, hP1, hpdef, hp'def, proj_lat0, proj_lat1,
      proj_lat0, proj_lat1]
    have hm := mul_le_mul (mul_le_mul (mul_le_mul hc9 hp9 (by norm_num) (by linarith)) hp'9
      (by norm_num) (mul_nonneg (by linarith) (by linarith))) hD (by positivity)
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    refine le_trans ?_ hm
    unfold hh
    norm_num
  -- the placed template
  obtain ⟨hA, hB⟩ := cell_abstract (c := c) (p := p) (p' := p') (X := fun t => tVec t 0)
    (Y := fun t => tVec t 1) (Z := fun t => tVec t 2) tX_nonneg tY_nonneg tXY_le tZ_nonneg tZ_le
    hcn hpn hp'n hc9 hp9 hp'9 hK tDelta
  set q := qpt c p p' (fun t => tVec t 0) (fun t => tVec t 1) (fun t => tVec t 2) with hqdef
  have hq : cellPoint ((i, j), k) = q := funext fun t => rfl
  obtain ⟨e0, e1, e2⟩ := row_corners
  have X0 : tVec 0 0 = 0 := by rw [tVec0, e0]; norm_num
  have Y0 : tVec 0 1 = 0 := by rw [tVec1, e0]; norm_num
  have Z0 : tVec 0 2 = 0 := by rw [tVec2, e0]; norm_num
  have X1 : tVec 1 0 = 1 := by rw [tVec0, e1]; norm_num
  have Y1 : tVec 1 1 = 0 := by rw [tVec1, e1]; norm_num
  have Z1 : tVec 1 2 = 0 := by rw [tVec2, e1]; norm_num
  have X2 : tVec 2 0 = 0 := by rw [tVec0, e2]; norm_num
  have Y2 : tVec 2 1 = 1 := by rw [tVec1, e2]; norm_num
  have Z2 : tVec 2 2 = 0 := by rw [tVec2, e2]; norm_num
  have q0 : q 0 = c := by
    simp only [hqdef, qpt, X0, Y0, Z0]; simp
  have q1 : q 1 = p := by
    simp only [hqdef, qpt, X1, Y1, Z1]; simp
  have q2 : q 2 = p' := by
    simp only [hqdef, qpt, X2, Y2, Z2]; simp
  have hcone : Cone3 (q 0 - southPole) (q 1 - southPole) (q 2 - southPole) (w - southPole) := by
    rw [q0, q1, q2]
    obtain ⟨α, β, γ, hα, hβ, hγ, hs, h0, h1⟩ := htri
    refine cone_of_tri hc0 hp0 hp'0 hw2 hα hβ hγ hs ?_ ?_
    · rw [hP0, hpdef, hp'def, proj_lat0, proj_lat0]; exact h0
    · rw [hP1, hpdef, hp'def, proj_lat1, proj_lat1]; exact h1
  obtain ⟨f, hf, hcf⟩ := cone_cover (v := fun t => q t - southPole) hB (w - southPole) hcone
  simp only [ConeF] at hcf
  obtain ⟨α, β, γ, hα, hβ, hγ, hs, hw⟩ := tri_of_cone (hA _) (hA _) (hA _) hw2 hcf
  refine ⟨genCellFaceSet (cellPoint ((i, j), k)) f, ?_, ?_⟩
  · refine Finset.mem_union_left _ ?_
    unfold cellFacesAll
    refine Finset.mem_biUnion.2 ⟨_, hx, ?_⟩
    unfold genCellFaces
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨f, hf, rfl⟩)
  · rw [hq]
    unfold genCellFaceSet
    exact mu_of_bary _ _ _ w hα hβ hγ hs hw

/-! ## The main theorem -/

theorem proj_apexE0 : proj apexE 0 = 3 := by unfold apexE; rw [proj_sig]; simp
theorem proj_apexE1 : proj apexE 1 = 0 := by unfold apexE; rw [proj_sig]; simp
theorem proj_apexN0 : proj apexN 0 = 0 := by unfold apexN; rw [proj_sig]; simp
theorem proj_apexN1 : proj apexN 1 = 3 := by unfold apexN; rw [proj_sig]; simp
theorem proj_apexW0 : proj apexW 0 = -3 := by unfold apexW; rw [proj_sig]; simp
theorem proj_apexW1 : proj apexW 1 = 0 := by unfold apexW; rw [proj_sig]; simp
theorem proj_apexS0 : proj apexS 0 = 0 := by unfold apexS; rw [proj_sig]; simp
theorem proj_apexS1 : proj apexS 1 = -3 := by unfold apexS; rw [proj_sig]; simp

theorem ax_cover_main : ∀ w : E3, w 2 = 0 → (∀ i : Fin 8, inner ℝ (polarNrm i) w ≤ 6) →
    ∃ F ∈ cellFacesAll ∪ apexFaces, ∃ μ : E3 → ℝ, (∀ p ∈ F, 0 ≤ μ p) ∧ ∑ p ∈ F, μ p = 1 ∧
      ∑ p ∈ F, μ p • proj p = w := by
  classical
  intro w hw2 hpol
  have o0 := hpol 0; have o1 := hpol 1; have o2 := hpol 2; have o3 := hpol 3
  have o4 := hpol 4; have o5 := hpol 5; have o6 := hpol 6; have o7 := hpol 7
  simp only [polarNrm, inner_lineNrm, hw2] at o0 o1 o2 o3 o4 o5 o6 o7
  have hN := hh_NN
  have hp := hh_pos
  by_cases hE : 2 < w 0
  · obtain ⟨j, hj1, hj2, l0, l1, hl0, hl1, hls, hly⟩ :=
      fan1d (3 - w 0) (w 1) (by linarith) (by linarith) (by linarith)
    have hmem : ({apexE, latPt NN j, latPt NN (j + 1)} : Finset E3) ∈ apexFaces := by
      unfold apexFaces
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨j, Finset.mem_Ico.2 ⟨hj1, hj2⟩, rfl⟩)))
    refine ⟨_, Finset.mem_union_right _ hmem, mu_of_bary _ _ _ w (α := w 0 - 2) (β := l0)
      (γ := l1) (by linarith) hl0 hl1 (by linarith) (bary_of_coords hw2 ?_ ?_)⟩
    · rw [proj_apexE0, proj_lat0, proj_lat0, hN]; linarith
    · rw [proj_apexE1, proj_lat1, proj_lat1]; push_cast; linarith
  by_cases hW : w 0 < -2
  · obtain ⟨j, hj1, hj2, l0, l1, hl0, hl1, hls, hly⟩ :=
      fan1d (3 + w 0) (w 1) (by linarith) (by linarith) (by linarith)
    have hmem : ({apexW, latPt (-NN) j, latPt (-NN) (j + 1)} : Finset E3) ∈ apexFaces := by
      unfold apexFaces
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨j, Finset.mem_Ico.2 ⟨hj1, hj2⟩, rfl⟩))
    refine ⟨_, Finset.mem_union_right _ hmem, mu_of_bary _ _ _ w (α := -w 0 - 2) (β := l0)
      (γ := l1) (by linarith) hl0 hl1 (by linarith) (bary_of_coords hw2 ?_ ?_)⟩
    · rw [proj_apexW0, proj_lat0, proj_lat0]; push_cast; simp only [mul_neg, hN]; linarith
    · rw [proj_apexW1, proj_lat1, proj_lat1]; push_cast; linarith
  by_cases hNo : 2 < w 1
  · obtain ⟨j, hj1, hj2, l0, l1, hl0, hl1, hls, hly⟩ :=
      fan1d (3 - w 1) (w 0) (by linarith) (by linarith) (by linarith)
    have hmem : ({apexN, latPt j NN, latPt (j + 1) NN} : Finset E3) ∈ apexFaces := by
      unfold apexFaces
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨j, Finset.mem_Ico.2 ⟨hj1, hj2⟩, rfl⟩)))
    refine ⟨_, Finset.mem_union_right _ hmem, mu_of_bary _ _ _ w (α := w 1 - 2) (β := l0)
      (γ := l1) (by linarith) hl0 hl1 (by linarith) (bary_of_coords hw2 ?_ ?_)⟩
    · rw [proj_apexN0, proj_lat0, proj_lat0]; push_cast; linarith
    · rw [proj_apexN1, proj_lat1, proj_lat1, hN]; linarith
  by_cases hS : w 1 < -2
  · obtain ⟨j, hj1, hj2, l0, l1, hl0, hl1, hls, hly⟩ :=
      fan1d (3 + w 1) (w 0) (by linarith) (by linarith) (by linarith)
    have hmem : ({apexS, latPt j (-NN), latPt (j + 1) (-NN)} : Finset E3) ∈ apexFaces := by
      unfold apexFaces
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_Ico.2 ⟨hj1, hj2⟩, rfl⟩)
    refine ⟨_, Finset.mem_union_right _ hmem, mu_of_bary _ _ _ w (α := -w 1 - 2) (β := l0)
      (γ := l1) (by linarith) hl0 hl1 (by linarith) (bary_of_coords hw2 ?_ ?_)⟩
    · rw [proj_apexS0, proj_lat0, proj_lat0]; push_cast; linarith
    · rw [proj_apexS1, proj_lat1, proj_lat1]; push_cast; simp only [mul_neg, hN]; linarith
  -- the square `[-2, 2]²`
  push Not at hE hW hNo hS
  obtain ⟨i, hi1, hi2, hi3, hi4⟩ := clamp (w 0) (by linarith) hE
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := clamp (w 1) (by linarith) hNo
  obtain ⟨-, -, u, v, hu1, hu2, hv1, hv2, hP0, hP1⟩ := cen_facts i j hi1 hi2 hj1 hj2
  have key := square_fan (x0 := hh * i) (y0 := hh * j) (h := hh) (u := u) (v := v) (X := w 0)
    (Y := w 1) hp (by linarith) (by linarith) (by linarith) (by linarith) hi3 (by linarith) hj3
    (by linarith)
  have ei : hh * ((i + 1 : ℤ) : ℝ) = hh * i + hh := by push_cast; ring
  have ej : hh * ((j + 1 : ℤ) : ℝ) = hh * j + hh := by push_cast; ring
  rcases key with H | H | H | H
  · refine cell_case i j 0 hi1 hi2 hj1 hj2 (by norm_num) u v hu1 hu2 hv1 hv2 hP0 hP1 w hw2 ?_
    show Tri2 _ _ (hh * i) (hh * j) (hh * ((i + 1 : ℤ) : ℝ)) (hh * j) _ _
    rw [ei]; exact H
  · refine cell_case i j 1 hi1 hi2 hj1 hj2 (by norm_num) u v hu1 hu2 hv1 hv2 hP0 hP1 w hw2 ?_
    show Tri2 _ _ (hh * ((i + 1 : ℤ) : ℝ)) (hh * j) (hh * ((i + 1 : ℤ) : ℝ))
      (hh * ((j + 1 : ℤ) : ℝ)) _ _
    rw [ei, ej]; exact H
  · refine cell_case i j 2 hi1 hi2 hj1 hj2 (by norm_num) u v hu1 hu2 hv1 hv2 hP0 hP1 w hw2 ?_
    show Tri2 _ _ (hh * ((i + 1 : ℤ) : ℝ)) (hh * ((j + 1 : ℤ) : ℝ)) (hh * i)
      (hh * ((j + 1 : ℤ) : ℝ)) _ _
    rw [ei, ej]; exact H
  · refine cell_case i j 3 hi1 hi2 hj1 hj2 (by norm_num) u v hu1 hu2 hv1 hv2 hP0 hP1 w hw2 ?_
    show Tri2 _ _ (hh * i) (hh * ((j + 1 : ℤ) : ℝ)) (hh * i) (hh * j) _ _
    rw [ej]; exact H

end AxCover

/-- §4.5: covering of the octagon by the projected cell and apex faces. -/
theorem ax_cover_proof : ∀ w : E3, w 2 = 0 → (∀ i : Fin 8, inner ℝ (polarNrm i) w ≤ 6) →
    ∃ F ∈ cellFacesAll ∪ apexFaces, ∃ μ : E3 → ℝ, (∀ p ∈ F, 0 ≤ μ p) ∧ ∑ p ∈ F, μ p = 1 ∧
      ∑ p ∈ F, μ p • proj p = w :=
  AxCover.ax_cover_main

end AllAxes
end FlatDurer
