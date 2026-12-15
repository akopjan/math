module

public import AntiDurer.Patch64
public import AntiDurer.VerticalGeometry

public section

set_option maxRecDepth 8192

/-! # Geometric control of the sixty-four-cell patch -/

namespace AntiDurer

open Classical FlatDurer FlatDurer.AllAxes

theorem patch_half_index_abs (a : ℤ) (ha : -2 ≤ a ∧ a ≤ 1) :
    |hh * ((a : ℝ) + 1 / 2)| ≤ 2 * hh := by
  have hal : (-2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.1
  have har : (a : ℝ) ≤ (1 : ℝ) := by exact_mod_cast ha.2
  have habs : |(a : ℝ) + 1 / 2| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos hh_pos]
  nlinarith [hh_pos]

theorem patchCells_good (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (k : PatchIndex) :
    GoodCellMap ((squeezeLin e₃ s).comp (cellL (patchCell k))) εA τA := by
  obtain ⟨ha, hb, _⟩ := patchCell_indices k
  have hA := patch_half_index_abs (patchCell k).1.1 ha
  have hB := patch_half_index_abs (patchCell k).1.2 hb
  apply prot_cell_good (patchCell k).1.1 (patchCell k).1.2 (patchCell k).2
    (by simp [e₃]) northPole_eq _ _ _ _ hs0 hs1
  · linarith [AxC.hh_le]
  · linarith [AxC.hh_le]
  · simpa only [zero_sub, abs_neg] using hA
  · simpa only [zero_sub, abs_neg] using hB

theorem patch_sig_near_north {x y : ℝ} (hx : |x| ≤ 2 * hh) (hy : |y| ≤ 2 * hh) :
    ‖sig x y - e₃‖ ≤ 8 * hh := by
  have hx2 : x ^ 2 ≤ (2 * hh) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg x) hx 2
    simpa only [sq_abs] using this
  have hy2 : y ^ 2 ≤ (2 * hh) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg y) hy 2
    simpa only [sq_abs] using this
  have hd : 0 < 1 + x ^ 2 + y ^ 2 := by positivity
  have hq : 4 * (x ^ 2 + y ^ 2) / (1 + x ^ 2 + y ^ 2) ≤ 32 * hh ^ 2 := by
    rw [div_le_iff₀ hd]
    nlinarith [mul_nonneg (sq_nonneg hh) (sq_nonneg x),
      mul_nonneg (sq_nonneg hh) (sq_nonneg y)]
  have hs := chord_sq x y 0 0
  rw [← northPole_eq] at hs
  norm_num only [sub_zero, zero_pow, add_zero, mul_one] at hs
  have hp := hh_pos
  nlinarith [norm_nonneg (sig x y - e₃)]

theorem patch_index_abs (a : ℤ) (ha : -2 ≤ a ∧ a ≤ 2) :
    |hh * (a : ℝ)| ≤ 2 * hh := by
  have hal : (-2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.1
  have har : (a : ℝ) ≤ (2 : ℝ) := by exact_mod_cast ha.2
  have habs : |(a : ℝ)| ≤ 2 := abs_le.mpr ⟨hal, har⟩
  rw [abs_mul, abs_of_pos hh_pos]
  nlinarith [hh_pos]

theorem patch_centre_near_north (a b : ℤ)
    (ha : -2 ≤ a ∧ a ≤ 1) (hb : -2 ≤ b ∧ b ≤ 1) :
    ‖cenPt a b - e₃‖ ≤ 1 / 16 := by
  have hn := patch_sig_near_north (patch_half_index_abs a ha) (patch_half_index_abs b hb)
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

theorem patch_lattice_near_north (a b : ℤ)
    (ha : -2 ≤ a ∧ a ≤ 2) (hb : -2 ≤ b ∧ b ≤ 2) :
    ‖latPt a b - e₃‖ ≤ 1 / 16 := by
  have h := patch_sig_near_north (patch_index_abs a ha) (patch_index_abs b hb)
  change ‖sig (hh * (a : ℝ)) (hh * (b : ℝ)) - e₃‖ ≤ 1 / 16
  linarith [AxC.hh_le]

theorem patch_square_corners (a b : ℤ)
    (ha : -2 ≤ a ∧ a ≤ 1) (hb : -2 ≤ b ∧ b ≤ 1) (m : ℕ) :
    (-2 ≤ (sqCorner a b m).1 ∧ (sqCorner a b m).1 ≤ 2) ∧
      (-2 ≤ (sqCorner a b m).2 ∧ (sqCorner a b m).2 ≤ 2) := by
  have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hm with hm | hm | hm | hm <;> simp [sqCorner, hm] <;> omega

theorem patchCells_near_north (k : PatchIndex) {t : ℕ} (ht : t < 71) :
    ‖cellPoint (patchCell k) t - e₃‖ ≤ 1 / 8 := by
  let x := patchCell k
  obtain ⟨ha, hb, _⟩ := patchCell_indices k
  have h0 : ‖cenPt x.1.1 x.1.2 - e₃‖ ≤ 1 / 16 := patch_centre_near_north _ _ ha hb
  have h1 : ‖cP1 x - e₃‖ ≤ 1 / 16 := by
    obtain ⟨hA, hB⟩ := patch_square_corners x.1.1 x.1.2 ha hb x.2
    exact patch_lattice_near_north _ _ hA hB
  have h2 : ‖cP2 x - e₃‖ ≤ 1 / 16 := by
    obtain ⟨hA, hB⟩ := patch_square_corners x.1.1 x.1.2 ha hb (x.2 + 1)
    exact patch_lattice_near_north _ _ hA hB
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

/-- Every selected face lies near the north pole. -/
theorem patch_face_near_north (k : PatchIndex) {T : Finset E3}
    (hT : T ∈ genCellFaces (cellPoint (patchCell k))) :
    ∀ p ∈ T, ‖p - e₃‖ ≤ 1 / 8 := by
  obtain ⟨f, hf, rfl⟩ := prot_mem_genCellFaces.1 hT
  intro p hp
  obtain ⟨t, htf, rfl⟩ := prot_exists_row_of_mem hp
  exact patchCells_near_north k (prot_tmem_lt hf htf)

theorem patch_face_no_apex (k : PatchIndex) {T : Finset E3}
    (hT : T ∈ genCellFaces (cellPoint (patchCell k))) :
    apexE ∉ T ∧ apexN ∉ T ∧ apexW ∉ T ∧ apexS ∉ T := by
  have hcoord : ∀ p ∈ T, (7 / 8 : ℝ) ≤ p 2 := by
    intro p hp
    have h := (PiLp.norm_apply_le (p - e₃) 2).trans (patch_face_near_north k hT p hp)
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

/-- Every face of the explicit sixty-four-cell block has a strict supporting normal pointing upward. -/
theorem patch_face_support (k : PatchIndex) {T : Finset E3}
    (hT : T ∈ genCellFaces (cellPoint (patchCell k))) :
    T ⊆ axSolid ∧ T.card = 3 ∧ ∃ (n : E3) (c : ℝ), 0 < n 2 ∧
      (∀ p ∈ T, inner ℝ n p = c) ∧
      (∀ p ∈ axSolid, p ∉ T → inner ℝ n p < c) := by
  have hface : IsFace axSolid T := by
    obtain ⟨f, hf, rfl⟩ := prot_mem_genCellFaces.1 hT
    exact ax_isFace_cells_proof (patchCell k) (patchCell_mem k) f hf
  obtain ⟨hsub, hcard, n, c, hon, hlt⟩ := hface
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (by rw [hcard]; norm_num : 0 < T.card)
  obtain ⟨hE, hN, hW, hS⟩ := patch_face_no_apex k hT
  have memE : apexE ∈ axSolid := mem_axSolid.2 (Or.inl (Or.inr (Or.inl rfl)))
  have memN : apexN ∈ axSolid := mem_axSolid.2 (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
  have memW : apexW ∈ axSolid := mem_axSolid.2 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have memS : apexS ∈ axSolid := mem_axSolid.2 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  refine ⟨hsub, hcard, n, c, ?_, hon, hlt⟩
  exact normal_z_pos_of_near_north (patch_face_near_north k hT p hp) (hon p hp)
    (hlt apexE memE hE) (hlt apexN memN hN) (hlt apexW memW hW) (hlt apexS memS hS)

/-- All template triangles in the concrete sixty-four-cell block. -/
@[expose] noncomputable def patchFaces : Finset (Finset E3) :=
  Finset.univ.biUnion (fun k : PatchIndex => genCellFaces (cellPoint (patchCell k)))

theorem mem_patchFaces {T : Finset E3} :
    T ∈ patchFaces ↔ ∃ k : PatchIndex, T ∈ genCellFaces (cellPoint (patchCell k)) := by
  simp [patchFaces]

theorem patchFaces_subset : patchFaces ⊆ axFaces := by
  intro T hT
  obtain ⟨k, hk⟩ := mem_patchFaces.mp hT
  exact cellFaces_sub (patchCell k) (patchCell_mem k) hk

/-- The selected block comes with total normal and offset functions for the
finite replication lemma. -/
theorem exists_patch_functionals :
    ∃ (normal : Finset E3 → E3) (offset : Finset E3 → ℝ),
      (∀ T ∈ patchFaces, T ⊆ axSolid) ∧
      (∀ T ∈ patchFaces, T.card = 3) ∧
      (∀ T ∈ patchFaces, 0 < normal T 2) ∧
      (∀ T ∈ patchFaces, ∀ p ∈ T, inner ℝ (normal T) p = offset T) ∧
      (∀ T ∈ patchFaces, ∀ p ∈ axSolid, p ∉ T → inner ℝ (normal T) p < offset T) := by
  have hsup : ∀ T ∈ patchFaces, T ⊆ axSolid ∧ T.card = 3 ∧
      ∃ (n : E3) (c : ℝ), 0 < n 2 ∧ (∀ p ∈ T, inner ℝ n p = c) ∧
        (∀ p ∈ axSolid, p ∉ T → inner ℝ n p < c) := by
    intro T hT
    obtain ⟨k, hk⟩ := mem_patchFaces.mp hT
    exact patch_face_support k hk
  have hchoice : ∀ T : Finset E3, ∃ (n : E3) (c : ℝ),
      T ∈ patchFaces → 0 < n 2 ∧ (∀ p ∈ T, inner ℝ n p = c) ∧
        (∀ p ∈ axSolid, p ∉ T → inner ℝ n p < c) := by
    intro T
    by_cases hT : T ∈ patchFaces
    · obtain ⟨n, c, hp, hon, hlt⟩ := (hsup T hT).2.2
      exact ⟨n, c, fun _ => ⟨hp, hon, hlt⟩⟩
    · exact ⟨0, 0, fun h => False.elim (hT h)⟩
  choose n c hn using hchoice
  exact ⟨n, c, fun T hT => (hsup T hT).1,
    fun T hT => (hsup T hT).2.1, fun T hT => (hn T hT).1,
    fun T hT => (hn T hT).2.1, fun T hT => (hn T hT).2.2⟩



theorem patchCells_disjoint (k l : PatchIndex) (hkl : k ≠ l) :
    Disjoint (genCellFaces (cellPoint (patchCell k)))
      (genCellFaces (cellPoint (patchCell l))) := by
  apply prot_cellFaces_disjoint privFacts (patchCell_mem k) (patchCell_mem l)
  exact fun h => hkl (patchCell_injective h)

theorem patch_face_subset_patchRows (k : PatchIndex) {T : Finset E3}
    (hT : T ∈ genCellFaces (cellPoint (patchCell k))) : T ⊆ patchRows := by
  obtain ⟨f, hf, rfl⟩ := prot_mem_genCellFaces.mp hT
  intro p hp
  obtain ⟨r, hr, rfl⟩ := prot_exists_row_of_mem hp
  exact cellPoint_mem_patchRows k (prot_tmem_lt hf hr)

theorem patchFaces_subset_patchRows : ∀ T ∈ patchFaces, T ⊆ patchRows := by
  intro T hT
  obtain ⟨k, hk⟩ := mem_patchFaces.mp hT
  exact patch_face_subset_patchRows k hk

theorem patchRows_subset_axSolid : patchRows ⊆ axSolid := by
  intro p hp
  obtain ⟨k, r, hr, rfl⟩ := mem_patchRows.mp hp
  exact cellPoint_mem (patchCell_mem k) hr

end AntiDurer
