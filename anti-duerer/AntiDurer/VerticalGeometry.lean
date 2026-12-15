module

public import FlatDurer.AllAxes.Proof_ax_protected_final
public import FlatDurer.AllAxes.Proof_ax_isFace_cells
public import FlatDurer.AllAxes.GeoAux

public section

/-!
# A concrete protected block at the north pole

The block is the ten-cell region at lattice coordinates `(0, 0)` in Barish's
all-axes polytope.  Its cells remain obstructions under every positive vertical
squeeze.  Its faces admit supporting normals with positive third coordinate.
-/

namespace AntiDurer

open Classical FlatDurer FlatDurer.AllAxes

theorem vertical_gain_bound : gg * 1024 ≤ dd := by
  have hpow : (1024 : ℝ) ≤ 2 ^ 400 := by
    calc
      (1024 : ℝ) = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ 400 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  unfold dd
  exact (mul_le_mul_of_nonneg_left hpow gg_pos.le).trans gg_small

/-- The ten explicitly indexed cells around the north pole. -/
@[expose] def verticalCells : Fin 10 → CellIdx := prot_regionCells 0 0

theorem verticalCells_indices (k : Fin 10) :
    ((verticalCells k).1.1 = 0 ∨ (verticalCells k).1.1 = -1) ∧
      ((verticalCells k).1.2 = 0 ∨ (verticalCells k).1.2 = -1) ∧
      (verticalCells k).2 < 4 := by
  fin_cases k <;> norm_num [verticalCells, prot_regionCells]

theorem verticalCells_mem (k : Fin 10) : verticalCells k ∈ cellIdx := by
  fin_cases k <;> norm_num [verticalCells, prot_regionCells, mem_cellIdx, NN]

theorem northPole_eq : e₃ = sig 0 0 := by
  ext i
  fin_cases i <;> simp [e₃, sig]

theorem half_index_abs (a : ℤ) (ha : a = 0 ∨ a = -1) :
    |hh * ((a : ℝ) + 1 / 2)| = hh / 2 := by
  rcases ha with rfl | rfl <;> norm_num [abs_mul, abs_of_pos hh_pos] <;> ring

theorem verticalCells_good (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (k : Fin 10) :
    GoodCellMap ((squeezeLin e₃ s).comp (cellL (verticalCells k))) εA τA := by
  obtain ⟨ha, hb, _⟩ := verticalCells_indices k
  have hA := half_index_abs (verticalCells k).1.1 ha
  have hB := half_index_abs (verticalCells k).1.2 hb
  apply prot_cell_good (verticalCells k).1.1 (verticalCells k).1.2 (verticalCells k).2
    (by simp [e₃]) northPole_eq _ _ _ _ hs0 hs1
  · rw [hA]
    linarith [AxC.hh_le]
  · rw [hB]
    linarith [AxC.hh_le]
  · simpa only [zero_sub, abs_neg, hA] using (by linarith [hh_pos] : hh / 2 ≤ 2 * hh)
  · simpa only [zero_sub, abs_neg, hB] using (by linarith [hh_pos] : hh / 2 ≤ 2 * hh)


theorem sig_near_north {x y : ℝ} (hx : |x| ≤ hh) (hy : |y| ≤ hh) :
    ‖sig x y - e₃‖ ≤ 4 * hh := by
  have hx2 : x ^ 2 ≤ hh ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg x) hx 2
    simpa only [sq_abs] using this
  have hy2 : y ^ 2 ≤ hh ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg y) hy 2
    simpa only [sq_abs] using this
  have hd : 0 < 1 + x ^ 2 + y ^ 2 := by positivity
  have hq : 4 * (x ^ 2 + y ^ 2) / (1 + x ^ 2 + y ^ 2) ≤ 8 * hh ^ 2 := by
    rw [div_le_iff₀ hd]
    nlinarith [mul_nonneg (sq_nonneg hh) (sq_nonneg x),
      mul_nonneg (sq_nonneg hh) (sq_nonneg y)]
  have hs := chord_sq x y 0 0
  rw [← northPole_eq] at hs
  norm_num only [sub_zero, zero_pow, add_zero, mul_one] at hs
  have hp := hh_pos
  nlinarith [norm_nonneg (sig x y - e₃)]

theorem small_index_abs (a : ℤ) (ha : -1 ≤ a ∧ a ≤ 1) : |hh * (a : ℝ)| ≤ hh := by
  obtain ⟨hal, har⟩ := ha
  interval_cases a <;> simp [abs_of_pos hh_pos, hh_pos.le]

theorem centre_near_north (a b : ℤ) (ha : a = 0 ∨ a = -1) (hb : b = 0 ∨ b = -1) :
    ‖cenPt a b - e₃‖ ≤ 1 / 16 := by
  have hp := hh_pos
  have hX : |hh * ((a : ℝ) + 1 / 2)| ≤ hh := by rw [half_index_abs a ha]; linarith
  have hY : |hh * ((b : ℝ) + 1 / 2)| ≤ hh := by rw [half_index_abs b hb]; linarith
  have hn := sig_near_north hX hY
  have he : cenPt a b - e₃ =
      (sig (hh * ((a : ℝ) + 1 / 2)) (hh * ((b : ℝ) + 1 / 2)) - e₃) -
        dd • sig (hh * ((a : ℝ) + 1 / 2)) (hh * ((b : ℝ) + 1 / 2)) := by
    unfold cenPt
    module
  have hdd := (prot_small_facts prot_hh_small).2.1
  calc
    ‖cenPt a b - e₃‖ ≤
      ‖sig (hh * ((a : ℝ) + 1 / 2)) (hh * ((b : ℝ) + 1 / 2)) - e₃‖ +
        ‖dd • sig (hh * ((a : ℝ) + 1 / 2)) (hh * ((b : ℝ) + 1 / 2))‖ := by
          rw [he]
          exact norm_sub_le _ _
    _ = ‖sig (hh * ((a : ℝ) + 1 / 2)) (hh * ((b : ℝ) + 1 / 2)) - e₃‖ + dd := by
      rw [norm_smul, norm_sig, Real.norm_of_nonneg dd_pos.le, mul_one]
    _ ≤ 1 / 16 := by linarith [AxC.hh_le]

theorem lattice_near_north (a b : ℤ) (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) :
    ‖latPt a b - e₃‖ ≤ 1 / 16 := by
  have h := sig_near_north (small_index_abs a ha) (small_index_abs b hb)
  change ‖sig (hh * (a : ℝ)) (hh * (b : ℝ)) - e₃‖ ≤ 1 / 16
  linarith [AxC.hh_le]

theorem small_square_corners (a b : ℤ) (ha : a = 0 ∨ a = -1) (hb : b = 0 ∨ b = -1)
    (m : ℕ) :
    (-1 ≤ (sqCorner a b m).1 ∧ (sqCorner a b m).1 ≤ 1) ∧
      (-1 ≤ (sqCorner a b m).2 ∧ (sqCorner a b m).2 ≤ 1) := by
  have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hm with hm | hm | hm | hm <;> simp [sqCorner, hm]

theorem verticalCells_near_north (k : Fin 10) {t : ℕ} (ht : t < 71) :
    ‖cellPoint (verticalCells k) t - e₃‖ ≤ 1 / 8 := by
  let x := verticalCells k
  obtain ⟨ha, hb, _⟩ := verticalCells_indices k
  have h0 : ‖cenPt x.1.1 x.1.2 - e₃‖ ≤ 1 / 16 := centre_near_north _ _ ha hb
  have h1 : ‖cP1 x - e₃‖ ≤ 1 / 16 := by
    obtain ⟨hA, hB⟩ := small_square_corners x.1.1 x.1.2 ha hb x.2
    exact lattice_near_north _ _ hA hB
  have h2 : ‖cP2 x - e₃‖ ≤ 1 / 16 := by
    obtain ⟨hA, hB⟩ := small_square_corners x.1.1 x.1.2 ha hb (x.2 + 1)
    exact lattice_near_north _ _ hA hB
  obtain ⟨a0, a1, a2, a3, a4, _, _⟩ := tvec_bounds ht
  have a5 : 0 ≤ 1 - tVec t 0 - tVec t 1 := by linarith
  have ag : 0 ≤ tVec t 2 * gg := mul_nonneg a2 gg_pos.le
  have hn := AxC.norm_n x
  have he : cellPoint x t - e₃ =
      (1 - tVec t 0 - tVec t 1) • (cenPt x.1.1 x.1.2 - e₃) +
        tVec t 0 • (cP1 x - e₃) + tVec t 1 • (cP2 x - e₃) +
          (tVec t 2 * gg) • crossE (cellA1 x) (cellA2 x) := by
    rw [cellPoint_eq]
    simp only [cellA1, cellA2, cP1, cP2]
    module
  have hbnd : ‖cellPoint x t - e₃‖ ≤ 1 / 16 + 8 * gg := by
    rw [he]
    calc
      _ ≤
        ‖(1 - tVec t 0 - tVec t 1) • (cenPt x.1.1 x.1.2 - e₃) +
          tVec t 0 • (cP1 x - e₃) + tVec t 1 • (cP2 x - e₃)‖ +
            ‖(tVec t 2 * gg) • crossE (cellA1 x) (cellA2 x)‖ := norm_add_le _ _
      _ ≤ (‖(1 - tVec t 0 - tVec t 1) • (cenPt x.1.1 x.1.2 - e₃) +
          tVec t 0 • (cP1 x - e₃)‖ + ‖tVec t 1 • (cP2 x - e₃)‖) +
            ‖(tVec t 2 * gg) • crossE (cellA1 x) (cellA2 x)‖ :=
              add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((‖(1 - tVec t 0 - tVec t 1) • (cenPt x.1.1 x.1.2 - e₃)‖ +
          ‖tVec t 0 • (cP1 x - e₃)‖) + ‖tVec t 1 • (cP2 x - e₃)‖) +
            ‖(tVec t 2 * gg) • crossE (cellA1 x) (cellA2 x)‖ :=
              add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ = ((1 - tVec t 0 - tVec t 1) * ‖cenPt x.1.1 x.1.2 - e₃‖ +
          tVec t 0 * ‖cP1 x - e₃‖) + tVec t 1 * ‖cP2 x - e₃‖ +
            (tVec t 2 * gg) * ‖crossE (cellA1 x) (cellA2 x)‖ := by
              simp only [norm_smul, Real.norm_of_nonneg a5, Real.norm_of_nonneg a0,
                Real.norm_of_nonneg a1, Real.norm_of_nonneg ag]
      _ ≤ ((1 - tVec t 0 - tVec t 1) * (1 / 16) + tVec t 0 * (1 / 16)) +
          tVec t 1 * (1 / 16) + (2 * gg) * 4 := by
            have hg0 := gg_pos.le
            gcongr
      _ = 1 / 16 + 8 * gg := by ring
  have hg := vertical_gain_bound
  have hdd := (prot_small_facts prot_hh_small).2.1
  change ‖cellPoint x t - e₃‖ ≤ 1 / 8
  linarith [AxC.hh_le]

/-- A supporting plane above the four lower apexes points upwards at a point near the pole. -/
theorem normal_z_pos_of_near_north {p n : E3} {c : ℝ}
    (hp : ‖p - e₃‖ ≤ 1 / 8) (hon : inner ℝ n p = c)
    (hE : inner ℝ n apexE < c) (hN : inner ℝ n apexN < c)
    (hW : inner ℝ n apexW < c) (hS : inner ℝ n apexS < c) : 0 < n 2 := by
  have coord (i : Fin 3) : |p i - e₃ i| ≤ 1 / 8 := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using (PiLp.norm_apply_le (p - e₃) i).trans hp
  have h0 : |p 0| ≤ 1 / 8 := by simpa [e₃] using coord 0
  have h1 : |p 1| ≤ 1 / 8 := by simpa [e₃] using coord 1
  have h2 : |p 2 - 1| ≤ 1 / 8 := by simpa [e₃] using coord 2
  obtain ⟨h0l, h0r⟩ := abs_le.1 h0
  obtain ⟨h1l, h1r⟩ := abs_le.1 h1
  obtain ⟨h2l, h2r⟩ := abs_le.1 h2
  have wE : 0 < (1 / 4 : ℝ) + (5 / 6) * p 0 := by linarith
  have wW : 0 < (1 / 4 : ℝ) - (5 / 6) * p 0 := by linarith
  have wN : 0 < (1 / 4 : ℝ) + (5 / 6) * p 1 := by linarith
  have wS : 0 < (1 / 4 : ℝ) - (5 / 6) * p 1 := by linarith
  have aE := mul_lt_mul_of_pos_left hE wE
  have aN := mul_lt_mul_of_pos_left hN wN
  have aW := mul_lt_mul_of_pos_left hW wW
  have aS := mul_lt_mul_of_pos_left hS wS
  have he :
      ((1 / 4 : ℝ) + (5 / 6) * p 0) * inner ℝ n apexE +
      ((1 / 4 : ℝ) + (5 / 6) * p 1) * inner ℝ n apexN +
      ((1 / 4 : ℝ) - (5 / 6) * p 0) * inner ℝ n apexW +
      ((1 / 4 : ℝ) - (5 / 6) * p 1) * inner ℝ n apexS =
        n 0 * p 0 + n 1 * p 1 - (4 / 5) * n 2 := by
    norm_num [apexE, apexN, apexW, apexS, sig, inner_coords]
    ring
  have hq : n 0 * p 0 + n 1 * p 1 - (4 / 5) * n 2 < c := by
    nlinarith only [aE, aN, aW, aS, he]
  rw [prot_inner_eq_coords] at hon
  by_contra hz
  have hz' : n 2 ≤ 0 := le_of_not_gt hz
  have hpz : 0 ≤ p 2 + 4 / 5 := by linarith
  have hc := mul_nonpos_of_nonpos_of_nonneg hz' hpz
  nlinarith

theorem vertical_face_near_north (k : Fin 10) {T : Finset E3}
    (hT : T ∈ genCellFaces (cellPoint (verticalCells k))) :
    ∀ p ∈ T, ‖p - e₃‖ ≤ 1 / 8 := by
  obtain ⟨f, hf, rfl⟩ := prot_mem_genCellFaces.1 hT
  intro p hp
  obtain ⟨t, htf, rfl⟩ := prot_exists_row_of_mem hp
  exact verticalCells_near_north k (prot_tmem_lt hf htf)

theorem vertical_face_no_apex (k : Fin 10) {T : Finset E3}
    (hT : T ∈ genCellFaces (cellPoint (verticalCells k))) :
    apexE ∉ T ∧ apexN ∉ T ∧ apexW ∉ T ∧ apexS ∉ T := by
  have hcoord : ∀ p ∈ T, (7 / 8 : ℝ) ≤ p 2 := by
    intro p hp
    have h := (PiLp.norm_apply_le (p - e₃) 2).trans (vertical_face_near_north k hT p hp)
    have h' : |p 2 - 1| ≤ 1 / 8 := by simpa [e₃, Real.norm_eq_abs] using h
    linarith [(abs_le.1 h').1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hp
    have := hcoord apexE hp
    norm_num [apexE, sig] at this
  · intro hp
    have := hcoord apexN hp
    norm_num [apexN, sig] at this
  · intro hp
    have := hcoord apexW hp
    norm_num [apexW, sig] at this
  · intro hp
    have := hcoord apexS hp
    norm_num [apexS, sig] at this

/-- Every face of the explicit block has a strict supporting normal pointing upward. -/
theorem vertical_face_support (k : Fin 10) {T : Finset E3}
    (hT : T ∈ genCellFaces (cellPoint (verticalCells k))) :
    T ⊆ axSolid ∧ T.card = 3 ∧ ∃ (n : E3) (c : ℝ), 0 < n 2 ∧
      (∀ p ∈ T, inner ℝ n p = c) ∧
      (∀ p ∈ axSolid, p ∉ T → inner ℝ n p < c) := by
  have hface : IsFace axSolid T := by
    obtain ⟨f, hf, rfl⟩ := prot_mem_genCellFaces.1 hT
    exact ax_isFace_cells_proof (verticalCells k) (verticalCells_mem k) f hf
  obtain ⟨hsub, hcard, n, c, hon, hlt⟩ := hface
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (by rw [hcard]; norm_num : 0 < T.card)
  obtain ⟨hE, hN, hW, hS⟩ := vertical_face_no_apex k hT
  have memE : apexE ∈ axSolid := mem_axSolid.2 (Or.inl (Or.inr (Or.inl rfl)))
  have memN : apexN ∈ axSolid := mem_axSolid.2 (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
  have memW : apexW ∈ axSolid := mem_axSolid.2 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have memS : apexS ∈ axSolid := mem_axSolid.2 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  refine ⟨hsub, hcard, n, c, ?_, hon, hlt⟩
  exact normal_z_pos_of_near_north (vertical_face_near_north k hT p hp) (hon p hp)
    (hlt apexE memE hE) (hlt apexN memN hN) (hlt apexW memW hW) (hlt apexS memS hS)

/-- All template triangles in the concrete ten-cell block. -/
@[expose] noncomputable def verticalFaces : Finset (Finset E3) :=
  Finset.univ.biUnion (fun k : Fin 10 => genCellFaces (cellPoint (verticalCells k)))

theorem mem_verticalFaces {T : Finset E3} :
    T ∈ verticalFaces ↔ ∃ k : Fin 10, T ∈ genCellFaces (cellPoint (verticalCells k)) := by
  simp [verticalFaces]

theorem verticalFaces_subset : verticalFaces ⊆ axFaces := by
  intro T hT
  obtain ⟨k, hk⟩ := mem_verticalFaces.mp hT
  exact cellFaces_sub (verticalCells k) (verticalCells_mem k) hk

/-- The selected block comes with total normal and offset functions for the
finite replication lemma. -/
theorem exists_vertical_functionals :
    ∃ (normal : Finset E3 → E3) (offset : Finset E3 → ℝ),
      (∀ T ∈ verticalFaces, T ⊆ axSolid) ∧
      (∀ T ∈ verticalFaces, T.card = 3) ∧
      (∀ T ∈ verticalFaces, 0 < normal T 2) ∧
      (∀ T ∈ verticalFaces, ∀ p ∈ T, inner ℝ (normal T) p = offset T) ∧
      (∀ T ∈ verticalFaces, ∀ p ∈ axSolid, p ∉ T → inner ℝ (normal T) p < offset T) := by
  have hsup : ∀ T ∈ verticalFaces, T ⊆ axSolid ∧ T.card = 3 ∧
      ∃ (n : E3) (c : ℝ), 0 < n 2 ∧ (∀ p ∈ T, inner ℝ n p = c) ∧
        (∀ p ∈ axSolid, p ∉ T → inner ℝ n p < c) := by
    intro T hT
    obtain ⟨k, hk⟩ := mem_verticalFaces.mp hT
    exact vertical_face_support k hk
  have hchoice : ∀ T : Finset E3, ∃ (n : E3) (c : ℝ),
      T ∈ verticalFaces → 0 < n 2 ∧ (∀ p ∈ T, inner ℝ n p = c) ∧
        (∀ p ∈ axSolid, p ∉ T → inner ℝ n p < c) := by
    intro T
    by_cases hT : T ∈ verticalFaces
    · obtain ⟨n, c, hp, hon, hlt⟩ := (hsup T hT).2.2
      exact ⟨n, c, fun _ => ⟨hp, hon, hlt⟩⟩
    · exact ⟨0, 0, fun h => False.elim (hT h)⟩
  choose n c hn using hchoice
  exact ⟨n, c, fun T hT => (hsup T hT).1,
    fun T hT => (hsup T hT).2.1, fun T hT => (hn T hT).1,
    fun T hT => (hn T hT).2.1, fun T hT => (hn T hT).2.2⟩


/-- The 19 coarse interfaces of the concrete block. -/
@[expose] noncomputable def verticalEdges : Finset (Finset E3) := (regionEdges 0 0).toFinset

theorem verticalEdges_card : verticalEdges.card ≤ 19 := by
  calc
    verticalEdges.card ≤ (regionEdges 0 0).length := List.toFinset_card_le _
    _ = 19 := rfl

theorem verticalCells_disjoint (k l : Fin 10) (hkl : k ≠ l) :
    Disjoint (genCellFaces (cellPoint (verticalCells k)))
      (genCellFaces (cellPoint (verticalCells l))) := by
  apply prot_cellFaces_disjoint privFacts (verticalCells_mem k) (verticalCells_mem l)
  exact fun h => hkl (prot_regionCells_inj 0 0 h)

theorem verticalCells_outside :
    ∃ T ∈ axFaces, ∀ k, T ∉ genCellFaces (cellPoint (verticalCells k)) := by
  refine ⟨polarFace 0, ?_, fun k hk => prot_pole_not_cell privFacts (verticalCells_mem k) _ hk ?_⟩
  · unfold axFaces
    exact Finset.mem_union_right _ (polarFaces_mem.2 ⟨0, rfl⟩)
  · simp [polarFace]

theorem verticalEdges_cross (k : Fin 10) (A : Finset E3)
    (hA : A ∈ genCellFaces (cellPoint (verticalCells k))) (B : Finset E3) (hB : B ∈ axFaces)
    (hBk : B ∉ genCellFaces (cellPoint (verticalCells k)))
    (p q : E3) (hpq : p ≠ q) (hpA : p ∈ A) (hqA : q ∈ A) (hpB : p ∈ B) (hqB : q ∈ B) :
    ({p, q} : Finset E3) ∈ verticalEdges := by
  obtain ⟨r, hr, rfl⟩ := prot_cross_corners privFacts (verticalCells_mem k) hA hB hBk hpA hpB
  obtain ⟨r', hr', rfl⟩ := prot_cross_corners privFacts (verticalCells_mem k) hA hB hBk hqA hqB
  exact prot_region_edges_mem 0 0 k hr hr' (fun h => hpq (by rw [h]))

theorem verticalEdges_two (e : Finset E3) (he : e ∈ verticalEdges) :
    (axFaces.filter fun T => e ⊆ T).card ≤ 2 := by
  let i : ℤ := 0
  let j : ℤ := 0
  let hP := privFacts
  have mem : ∀ a b : ℤ, (a = i ∨ a = i - 1) → (b = j ∨ b = j - 1) →
      ∀ k : ℕ, k < 4 → ((a, b), k) ∈ cellIdx := by
    intro a b ha hb k hk
    rw [mem_cellIdx]
    have hNN : (1 : ℤ) < NN := by unfold NN; norm_num
    dsimp [i, j] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> dsimp only <;> omega
  have Ci : |hh * (i : ℝ)| ≤ 3 / 2 := by norm_num [i]
  have Cj : |hh * (j : ℝ)| ≤ 3 / 2 := by norm_num [j]
  have Di : |hh * ((i + 1 : ℤ) : ℝ)| ≤ 3 / 2 := by
    simp only [i, zero_add, Int.cast_one, mul_one, abs_of_pos hh_pos]
    linarith [AxC.hh_le]
  have Dj : |hh * ((j + 1 : ℤ) : ℝ)| ≤ 3 / 2 := by
    simp only [j, zero_add, Int.cast_one, mul_one, abs_of_pos hh_pos]
    linarith [AxC.hh_le]
  have c00 := prot_coarse_cen hP (mem i j (Or.inl rfl) (Or.inl rfl) 0 (by norm_num))
  have c10 := prot_coarse_cen hP (mem (i - 1) j (Or.inr rfl) (Or.inl rfl) 0 (by norm_num))
  have c11 := prot_coarse_cen hP (mem (i - 1) (j - 1) (Or.inr rfl) (Or.inr rfl) 0 (by norm_num))
  have c01 := prot_coarse_cen hP (mem i (j - 1) (Or.inl rfl) (Or.inr rfl) 0 (by norm_num))
  have hcl := prot_coarse_lat hP
  have ne_cl : ∀ a b c d, cenPt a b ≠ latPt c d :=
    fun a b c d h => prot_latPt_ne_cenPt c d a b h.symm
  have ne_ll : ∀ a b c d : ℤ, (a ≠ c ∨ b ≠ d) → latPt a b ≠ latPt c d := by
    intro a b c d h e
    have := prot_latPt_inj e
    rcases h with h | h
    · exact h this.1
    · exact h this.2
  change e ∈ (regionEdges i j).toFinset at he
  rw [List.mem_toFinset] at he
  simp only [regionEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  -- 1: c00 – v
  · exact prot_filter_card_le_two (ne_cl _ _ _ _) c00 (hcl _ _) (prot_not_apex_cen _ _) _ _
      (prot_cells_cen_lat (m₁ := 0) (m₂ := 3) (by intro k hk h; interval_cases k <;> simp [sqCorner] at h ⊢ <;> omega))
  · exact prot_filter_card_le_two (ne_cl _ _ _ _) c10 (hcl _ _) (prot_not_apex_cen _ _) _ _
      (prot_cells_cen_lat (m₁ := 1) (m₂ := 0) (by intro k hk h; interval_cases k <;> simp [sqCorner] at h ⊢ <;> omega))
  · exact prot_filter_card_le_two (ne_cl _ _ _ _) c11 (hcl _ _) (prot_not_apex_cen _ _) _ _
      (prot_cells_cen_lat (m₁ := 2) (m₂ := 1) (by intro k hk h; interval_cases k <;> simp [sqCorner] at h ⊢ <;> omega))
  · exact prot_filter_card_le_two (ne_cl _ _ _ _) c01 (hcl _ _) (prot_not_apex_cen _ _) _ _
      (prot_cells_cen_lat (m₁ := 3) (m₂ := 2) (by intro k hk h; interval_cases k <;> simp [sqCorner] at h ⊢ <;> omega))
  -- 5–8: v – lattice neighbours
  · exact prot_filter_card_le_two (ne_ll _ _ _ _ (Or.inl (by omega))) (hcl _ _) (hcl _ _) (prot_not_apex_lat Ci Cj)
      ((i, j), 0) ((i, j - 1), 2)
      (prot_cells_lat_lat (by intro a b k hk h; interval_cases k <;> simp [sqCorner] at h ⊢ <;> omega)
        (by simp only [ne_eq, Prod.mk.injEq]; omega))
  · exact prot_filter_card_le_two (ne_ll _ _ _ _ (Or.inr (by omega))) (hcl _ _) (hcl _ _) (prot_not_apex_lat Ci Cj)
      ((i - 1, j), 1) ((i, j), 3)
      (prot_cells_lat_lat (by intro a b k hk h; interval_cases k <;> simp [sqCorner] at h ⊢ <;> omega)
        (by simp only [ne_eq, Prod.mk.injEq]; omega))
  · exact prot_filter_card_le_two (ne_ll _ _ _ _ (Or.inl (by omega))) (hcl _ _) (hcl _ _) (prot_not_apex_lat Ci Cj)
      ((i - 1, j), 0) ((i - 1, j - 1), 2)
      (prot_cells_lat_lat (by intro a b k hk h; interval_cases k <;> simp [sqCorner] at h ⊢ <;> omega)
        (by simp only [ne_eq, Prod.mk.injEq]; omega))
  · exact prot_filter_card_le_two (ne_ll _ _ _ _ (Or.inr (by omega))) (hcl _ _) (hcl _ _) (prot_not_apex_lat Ci Cj)
      ((i - 1, j - 1), 1) ((i, j - 1), 3)
      (prot_cells_lat_lat (by intro a b k hk h; interval_cases k <;> simp [sqCorner] at h ⊢ <;> omega)
        (by simp only [ne_eq, Prod.mk.injEq]; omega))
  -- 9–11: c00 – corners
  · exact prot_filter_card_le_two (ne_cl _ _ _ _) c00 (hcl _ _) (prot_not_apex_cen _ _) _ _
      (prot_cells_cen_lat (m₁ := 1) (m₂ := 0) (by intro k hk h; interval_cases k <;> simp [sqCorner] at h ⊢ <;> omega))
  · exact prot_filter_card_le_two (ne_cl _ _ _ _) c00 (hcl _ _) (prot_not_apex_cen _ _) _ _
      (prot_cells_cen_lat (m₁ := 2) (m₂ := 1) (by intro k hk h; interval_cases k <;> simp [sqCorner] at h ⊢ <;> omega))
  · exact prot_filter_card_le_two (ne_cl _ _ _ _) c00 (hcl _ _) (prot_not_apex_cen _ _) _ _
      (prot_cells_cen_lat (m₁ := 3) (m₂ := 2) (by intro k hk h; interval_cases k <;> simp [sqCorner] at h ⊢ <;> omega))
  -- 12–13: rim lattice edges
  · exact prot_filter_card_le_two (ne_ll _ _ _ _ (Or.inr (by omega))) (hcl _ _) (hcl _ _)
      (prot_not_apex_lat Di Cj) ((i, j), 1) ((i + 1, j), 3)
      (prot_cells_lat_lat (by intro a b k hk h; interval_cases k <;> simp [sqCorner] at h ⊢ <;> omega)
        (by simp only [ne_eq, Prod.mk.injEq]; omega))
  · exact prot_filter_card_le_two (ne_ll _ _ _ _ (Or.inl (by omega))) (hcl _ _) (hcl _ _)
      (prot_not_apex_lat Di Dj) ((i, j), 2) ((i, j + 1), 0)
      (prot_cells_lat_lat (by intro a b k hk h; interval_cases k <;> simp [sqCorner] at h ⊢ <;> omega)
        (by simp only [ne_eq, Prod.mk.injEq]; omega))
  -- 14–19: centres – rim corners
  · exact prot_filter_card_le_two (ne_cl _ _ _ _) c10 (hcl _ _) (prot_not_apex_cen _ _) _ _
      (prot_cells_cen_lat (m₁ := 2) (m₂ := 1) (by intro k hk h; interval_cases k <;> simp [sqCorner] at h ⊢ <;> omega))
  · exact prot_filter_card_le_two (ne_cl _ _ _ _) c10 (hcl _ _) (prot_not_apex_cen _ _) _ _
      (prot_cells_cen_lat (m₁ := 0) (m₂ := 3) (by intro k hk h; interval_cases k <;> simp [sqCorner] at h ⊢ <;> omega))
  · exact prot_filter_card_le_two (ne_cl _ _ _ _) c11 (hcl _ _) (prot_not_apex_cen _ _) _ _
      (prot_cells_cen_lat (m₁ := 3) (m₂ := 2) (by intro k hk h; interval_cases k <;> simp [sqCorner] at h ⊢ <;> omega))
  · exact prot_filter_card_le_two (ne_cl _ _ _ _) c11 (hcl _ _) (prot_not_apex_cen _ _) _ _
      (prot_cells_cen_lat (m₁ := 1) (m₂ := 0) (by intro k hk h; interval_cases k <;> simp [sqCorner] at h ⊢ <;> omega))
  · exact prot_filter_card_le_two (ne_cl _ _ _ _) c01 (hcl _ _) (prot_not_apex_cen _ _) _ _
      (prot_cells_cen_lat (m₁ := 0) (m₂ := 3) (by intro k hk h; interval_cases k <;> simp [sqCorner] at h ⊢ <;> omega))
  · exact prot_filter_card_le_two (ne_cl _ _ _ _) c01 (hcl _ _) (prot_not_apex_cen _ _) _ _
      (prot_cells_cen_lat (m₁ := 2) (m₂ := 1) (by intro k hk h; interval_cases k <;> simp [sqCorner] at h ⊢ <;> omega))

end AntiDurer
