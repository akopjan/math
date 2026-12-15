module

public import FlatDurer.AllAxes.ProtectedFaces

public section

/-!
# AllAxes: the protected region of an axis (`ax_protected`)

`ax_protected_of_facts`: the statement `ax_protected`, proved from the point-indexing
facts `PrivFacts` (to be supplied by `PointInj.lean`).

For a unit `u`, take `u' = ±u` in the closed upper hemisphere and its stereographic coordinate `ξ`
(`axis_cover`); `i = ⌊ξ₁/h⌋`, `j = ⌊ξ₂/h⌋`.  The region consists of the four cells of the square
`(i,j)` and the two cells at the lattice point `(i,j)` in each of the three other squares at that
point; it has 19 coarse edges.
-/

namespace FlatDurer
namespace AllAxes

/-- The ten cells of the protected region at the lattice point `(i, j)`. -/
@[expose] def prot_regionCells (i j : ℤ) : Fin 10 → CellIdx :=
  ![((i, j), 0), ((i, j), 1), ((i, j), 2), ((i, j), 3), ((i - 1, j), 0), ((i - 1, j), 1),
    ((i - 1, j - 1), 1), ((i - 1, j - 1), 2), ((i, j - 1), 2), ((i, j - 1), 3)]

open Classical in
/-- The nineteen coarse edges of the region. -/
@[expose] noncomputable def regionEdges (i j : ℤ) : List (Finset E3) :=
  [{cenPt i j, latPt i j}, {cenPt (i - 1) j, latPt i j}, {cenPt (i - 1) (j - 1), latPt i j},
   {cenPt i (j - 1), latPt i j}, {latPt i j, latPt (i + 1) j}, {latPt i j, latPt i (j + 1)},
   {latPt i j, latPt (i - 1) j}, {latPt i j, latPt i (j - 1)}, {cenPt i j, latPt (i + 1) j},
   {cenPt i j, latPt (i + 1) (j + 1)}, {cenPt i j, latPt i (j + 1)},
   {latPt (i + 1) j, latPt (i + 1) (j + 1)}, {latPt (i + 1) (j + 1), latPt i (j + 1)},
   {cenPt (i - 1) j, latPt i (j + 1)}, {cenPt (i - 1) j, latPt (i - 1) j},
   {cenPt (i - 1) (j - 1), latPt (i - 1) j}, {cenPt (i - 1) (j - 1), latPt i (j - 1)},
   {cenPt i (j - 1), latPt i (j - 1)}, {cenPt i (j - 1), latPt (i + 1) j}]

theorem prot_mem_cellIdx {x : CellIdx} :
    x ∈ cellIdx ↔ (-NN ≤ x.1.1 ∧ x.1.1 < NN) ∧ (-NN ≤ x.1.2 ∧ x.1.2 < NN) ∧ x.2 < 4 := by
  unfold cellIdx squareIdx
  rw [Finset.mem_product, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico, Finset.mem_range]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-! ## Cells through a coarse edge -/

theorem prot_cells_cen_lat {a b c₁ c₂ : ℤ} {m₁ m₂ : ℕ}
    (hm : ∀ k, k < 4 → (sqCorner a b k = (c₁, c₂) ∨ sqCorner a b (k + 1) = (c₁, c₂)) → k = m₁ ∨ k = m₂) :
    ∀ z ∈ cellIdx, ∀ r r', r < 3 → r' < 3 → cellPoint z r = cenPt a b → cellPoint z r' = latPt c₁ c₂ →
      z = ((a, b), m₁) ∨ z = ((a, b), m₂) := by
  intro z hz r r' hr hr' h1 h2
  have hz4 := (prot_mem_cellIdx.1 hz).2.2
  interval_cases r
  · rw [prot_cellPoint_zero] at h1
    obtain ⟨e1, e2⟩ := prot_cenPt_inj h1
    obtain ⟨⟨a', b'⟩, k⟩ := z
    simp only at e1 e2 hz4 ⊢
    subst e1 e2
    interval_cases r'
    · rw [prot_cellPoint_zero] at h2; exact absurd h2.symm (prot_latPt_ne_cenPt _ _ _ _)
    · rw [prot_cellPoint_one] at h2
      have := prot_latPt_inj h2
      rcases hm k hz4 (Or.inl (Prod.ext this.1 this.2)) with h | h <;> simp [h]
    · rw [prot_cellPoint_two] at h2
      have := prot_latPt_inj h2
      rcases hm k hz4 (Or.inr (Prod.ext this.1 this.2)) with h | h <;> simp [h]
  · rw [prot_cellPoint_one] at h1; exact absurd h1 (prot_latPt_ne_cenPt _ _ _ _)
  · rw [prot_cellPoint_two] at h1; exact absurd h1 (prot_latPt_ne_cenPt _ _ _ _)

theorem prot_cells_lat_lat {c₁ c₂ d₁ d₂ : ℤ} {y₁ y₂ : CellIdx}
    (hm : ∀ a b : ℤ, ∀ k, k < 4 →
      ((sqCorner a b k = (c₁, c₂) ∧ sqCorner a b (k + 1) = (d₁, d₂)) ∨
        (sqCorner a b k = (d₁, d₂) ∧ sqCorner a b (k + 1) = (c₁, c₂))) →
      ((a, b), k) = y₁ ∨ ((a, b), k) = y₂)
    (hne : (c₁, c₂) ≠ (d₁, d₂)) :
    ∀ z ∈ cellIdx, ∀ r r', r < 3 → r' < 3 → cellPoint z r = latPt c₁ c₂ →
      cellPoint z r' = latPt d₁ d₂ → z = y₁ ∨ z = y₂ := by
  intro z hz r r' hr hr' h1 h2
  have hz4 := (prot_mem_cellIdx.1 hz).2.2
  obtain ⟨⟨a, b⟩, k⟩ := z
  simp only at hz4
  have lp : ∀ (p : ℤ × ℤ) (e₁ e₂ : ℤ), latPt p.1 p.2 = latPt e₁ e₂ → p = (e₁, e₂) := fun p e₁ e₂ h =>
    Prod.ext (prot_latPt_inj h).1 (prot_latPt_inj h).2
  interval_cases r
  · rw [prot_cellPoint_zero] at h1; exact absurd h1.symm (prot_latPt_ne_cenPt _ _ _ _)
  · rw [prot_cellPoint_one] at h1
    have e1 := lp _ _ _ h1
    interval_cases r'
    · rw [prot_cellPoint_zero] at h2; exact absurd h2.symm (prot_latPt_ne_cenPt _ _ _ _)
    · rw [prot_cellPoint_one] at h2; exact absurd (e1.symm.trans (lp _ _ _ h2)) hne
    · rw [prot_cellPoint_two] at h2
      exact hm a b k hz4 (Or.inl ⟨e1, lp _ _ _ h2⟩)
  · rw [prot_cellPoint_two] at h1
    have e1 := lp _ _ _ h1
    interval_cases r'
    · rw [prot_cellPoint_zero] at h2; exact absurd h2.symm (prot_latPt_ne_cenPt _ _ _ _)
    · rw [prot_cellPoint_one] at h2
      exact hm a b k hz4 (Or.inr ⟨lp _ _ _ h2, e1⟩)
    · rw [prot_cellPoint_two] at h2; exact absurd (e1.symm.trans (lp _ _ _ h2)) hne

/-! ## Points of the region are not on apex or polar faces -/

theorem prot_hh_NN' : hh * ((-NN : ℤ) : ℝ) = -2 := by push_cast; rw [mul_neg, hh_NN]

theorem prot_not_apex_lat {i j : ℤ} (hi : |hh * i| ≤ 3 / 2) (hj : |hh * j| ≤ 3 / 2) :
    ∀ T ∈ apexFaces ∪ polarFaces, latPt i j ∉ T := by
  intro T hT hp
  have ha := prot_latPt_ne_apexes (i := i) (j := j) (by linarith) (by linarith)
  rcases prot_mem_apex_polar hT hp with h | h | h | h | h | ⟨i', j', hb, h⟩
  · exact prot_latPt_ne_pole i j h
  · exact ha.1 h
  · exact ha.2.1 h
  · exact ha.2.2.1 h
  · exact ha.2.2.2 h
  · obtain ⟨e1, e2⟩ := prot_latPt_inj h
    subst e1 e2
    rcases hb with rfl | rfl | rfl | rfl
    · rw [hh_NN] at hi; norm_num at hi
    · rw [prot_hh_NN'] at hi; norm_num at hi
    · rw [hh_NN] at hj; norm_num at hj
    · rw [prot_hh_NN'] at hj; norm_num at hj

theorem prot_not_apex_cen (a b : ℤ) : ∀ T ∈ apexFaces ∪ polarFaces, cenPt a b ∉ T := by
  intro T hT hp
  rcases prot_mem_apex_polar hT hp with h | h | h | h | h | ⟨i', j', _, h⟩
  · exact prot_cenPt_ne_pole a b h
  · exact prot_cenPt_ne_apex a b _ (norm_sig _ _) h
  · exact prot_cenPt_ne_apex a b _ (norm_sig _ _) h
  · exact prot_cenPt_ne_apex a b _ (norm_sig _ _) h
  · exact prot_cenPt_ne_apex a b _ (norm_sig _ _) h
  · exact prot_latPt_ne_cenPt _ _ _ _ h.symm

/-- Faces of different cells are different. -/
theorem prot_cellFaces_disjoint (hP : PrivFacts) {x y : CellIdx} (hx : x ∈ cellIdx) (hy : y ∈ cellIdx)
    (hxy : x ≠ y) : Disjoint (genCellFaces (cellPoint x)) (genCellFaces (cellPoint y)) := by
  rw [Finset.disjoint_left]
  intro T hTx hTy
  obtain ⟨f, hf, rfl⟩ := prot_mem_genCellFaces.1 hTx
  obtain ⟨g, hg, hfg⟩ := prot_mem_genCellFaces.1 hTy
  have hint := prot_templateFaces_interior f hf
  have hrows := templateFaces_rows f hf
  obtain ⟨t, ht3, htf⟩ : ∃ t, 3 ≤ t ∧ tmem t f := by
    rcases hint with h | h | h
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr (Or.inl rfl)⟩
    · exact ⟨_, h, Or.inr (Or.inr rfl)⟩
  have hmem : cellPoint x t ∈ genCellFaceSet (cellPoint y) g := by
    rw [← hfg]; rcases htf with rfl | rfl | rfl <;> simp [genCellFaceSet]
  obtain ⟨t', ht'g, he⟩ := prot_exists_row_of_mem hmem
  exact hxy (hP.inj x hx y hy t t' ht3 (prot_tmem_lt hf htf) (prot_tmem_lt hg ht'g) he).1

theorem prot_pole_not_cell (hP : PrivFacts) {x : CellIdx} (hx : x ∈ cellIdx) :
    ∀ T ∈ genCellFaces (cellPoint x), southPole ∉ T := by
  intro T hT hs
  obtain ⟨f, hf, rfl⟩ := prot_mem_genCellFaces.1 hT
  obtain ⟨t, htf, he⟩ := prot_exists_row_of_mem hs
  have ht := prot_tmem_lt hf htf
  by_cases h3 : 3 ≤ t
  · exact hP.pole x hx t h3 ht he.symm
  · interval_cases t
    · rw [prot_cellPoint_zero] at he; exact prot_cenPt_ne_pole _ _ he.symm
    · rw [prot_cellPoint_one] at he; exact prot_latPt_ne_pole _ _ he.symm
    · rw [prot_cellPoint_two] at he; exact prot_latPt_ne_pole _ _ he.symm

theorem prot_regionCells_inj (i j : ℤ) : Function.Injective (prot_regionCells i j) := by
  intro k l h
  fin_cases k <;> fin_cases l <;> simp [prot_regionCells] at h ⊢ <;> omega

theorem prot_region_edges_mem (i j : ℤ) (k : Fin 10) {r r' : ℕ} (hr : r < 3) (hr' : r' < 3) (hne : r ≠ r') :
    ({cellPoint (prot_regionCells i j k) r, cellPoint (prot_regionCells i j k) r'} : Finset E3) ∈
      (regionEdges i j).toFinset := by
  classical
  rw [List.mem_toFinset]
  fin_cases k <;> interval_cases r <;> interval_cases r' <;>
    simp [prot_regionCells, regionEdges, prot_cellPoint_zero, prot_cellPoint_one, prot_cellPoint_two, sqCorner,
      Finset.pair_comm] at hne ⊢

/-! ## Index bounds -/

theorem prot_idx_bounds {a : ℤ} (h : |hh * a| ≤ 3 / 2) : -NN ≤ a ∧ a < NN := by
  have hp := prot_hh_pos
  have h' := abs_le.1 h
  constructor
  · have : hh * ((-NN : ℤ) : ℝ) < hh * a := by rw [prot_hh_NN']; linarith
    have := lt_of_mul_lt_mul_left this hp.le
    exact_mod_cast this.le
  · have : hh * (a : ℝ) < hh * NN := by rw [hh_NN]; linarith
    have := lt_of_mul_lt_mul_left this hp.le
    exact_mod_cast this

theorem prot_floor_bounds {ξ : ℝ} : hh * (⌊ξ / hh⌋ : ℝ) ≤ ξ ∧ ξ < hh * (⌊ξ / hh⌋ : ℝ) + hh := by
  have hp := prot_hh_pos
  have h1 := Int.floor_le (ξ / hh)
  have h2 := Int.lt_floor_add_one (ξ / hh)
  constructor
  · have := mul_le_mul_of_nonneg_left h1 hp.le
    rwa [mul_div_cancel₀ _ hp.ne'] at this
  · have := mul_lt_mul_of_pos_left h2 hp
    rw [mul_div_cancel₀ _ hp.ne', mul_add, mul_one] at this
    exact this

theorem prot_near_bounds {ξ : ℝ} (hξ : |ξ| ≤ 1) {a : ℤ} (ha : a = ⌊ξ / hh⌋ ∨ a = ⌊ξ / hh⌋ - 1) :
    |ξ - hh * (a + 1 / 2)| ≤ 2 * hh ∧ |hh * (a + 1 / 2)| ≤ 2 ∧ |hh * a| ≤ 3 / 2 ∧
      |hh * (a + 1 : ℤ)| ≤ 3 / 2 := by
  obtain ⟨f1, f2⟩ := prot_floor_bounds (ξ := ξ)
  have hp := prot_hh_pos
  have hs : hh ≤ 1 / 2 ^ 20 := prot_hh_small.hle
  have hξ' := abs_le.1 hξ
  rcases ha with rfl | rfl
  · refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
      abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    push_cast; exact abs_le.2 ⟨by linarith, by linarith⟩
  · push_cast
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
      abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem prot_squeezeLin_neg (u : E3) (s : ℝ) : squeezeLin (-u) s = squeezeLin u s := by
  ext x; simp [squeeze_neg]

theorem prot_hm_tac_helper : True := trivial

open Classical in
/-- **The protected region** (statement `ax_protected`, from `PrivFacts`). -/
theorem ax_protected_of_facts (hP : PrivFacts) {u : E3} (hu : ‖u‖ = 1) :
    ∃ X : Fin 10 → CellIdx, (∀ k, X k ∈ cellIdx) ∧
      (∀ k l, k ≠ l → Disjoint (genCellFaces (cellPoint (X k))) (genCellFaces (cellPoint (X l)))) ∧
      (∃ T ∈ axFaces, ∀ k, T ∉ genCellFaces (cellPoint (X k))) ∧
      (∀ s : ℝ, 0 < s → s ≤ 1 → ∀ k, GoodCellMap ((squeezeLin u s).comp (cellL (X k))) εA τA) ∧
      ∃ E : Finset (Finset E3), E.card < 2 * 10 ∧
        (∀ k, ∀ A ∈ genCellFaces (cellPoint (X k)), ∀ B ∈ axFaces,
          B ∉ genCellFaces (cellPoint (X k)) → ∀ p q, p ≠ q → p ∈ A → q ∈ A → p ∈ B → q ∈ B →
          ({p, q} : Finset E3) ∈ E) ∧
        (∀ e ∈ E, (axFaces.filter fun T => e ⊆ T).card ≤ 2) := by
  obtain ⟨u', hu'u, _, hdisk, hsig⟩ := axis_cover hu
  have hu' : ‖u'‖ = 1 := by rcases hu'u with rfl | rfl; exact hu; rw [norm_neg]; exact hu
  have hsq : squeezeLin u' = squeezeLin u := by
    funext s; rcases hu'u with rfl | rfl; rfl; exact prot_squeezeLin_neg u s
  generalize hξ₁d : proj u' 0 = ξ₁ at hdisk hsig
  generalize hξ₂d : proj u' 1 = ξ₂ at hdisk hsig
  have hξ₁ : |ξ₁| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg ξ₂]
  have hξ₂ : |ξ₂| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg ξ₁]
  obtain ⟨i, hi⟩ : ∃ i, i = ⌊ξ₁ / hh⌋ := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = ⌊ξ₂ / hh⌋ := ⟨_, rfl⟩
  obtain ⟨Ai, Bi, Ci, Di⟩ := prot_near_bounds hξ₁ (a := i) (Or.inl hi)
  obtain ⟨Ai', Bi', Ci', Di'⟩ := prot_near_bounds hξ₁ (a := i - 1) (Or.inr (by rw [hi]))
  obtain ⟨Aj, Bj, Cj, Dj⟩ := prot_near_bounds hξ₂ (a := j) (Or.inl hj)
  obtain ⟨Aj', Bj', Cj', Dj'⟩ := prot_near_bounds hξ₂ (a := j - 1) (Or.inr (by rw [hj]))

  have mem : ∀ a b, (a = i ∨ a = i - 1) → (b = j ∨ b = j - 1) → ∀ k, k < 4 → ((a, b), k) ∈ cellIdx := by
    intro a b ha hb k hk
    rw [prot_mem_cellIdx]
    refine ⟨?_, ?_, hk⟩
    · rcases ha with rfl | rfl
      · exact prot_idx_bounds Ci
      · exact prot_idx_bounds Ci'
    · rcases hb with rfl | rfl
      · exact prot_idx_bounds Cj
      · exact prot_idx_bounds Cj'
  have hreg : ∀ k, ∃ a b m, prot_regionCells i j k = ((a, b), m) ∧ (a = i ∨ a = i - 1) ∧
      (b = j ∨ b = j - 1) ∧ m < 4 := by
    intro k
    fin_cases k <;> exact ⟨_, _, _, rfl, by simp, by simp, by norm_num⟩
  have hX : ∀ k, prot_regionCells i j k ∈ cellIdx := by
    intro k
    obtain ⟨a, b, m, hk, ha, hb, hm⟩ := hreg k
    rw [hk]; exact mem a b ha hb m hm
  have c00 := prot_coarse_cen hP (mem i j (Or.inl rfl) (Or.inl rfl) 0 (by norm_num))
  have c10 := prot_coarse_cen hP (mem (i - 1) j (Or.inr rfl) (Or.inl rfl) 0 (by norm_num))
  have c11 := prot_coarse_cen hP (mem (i - 1) (j - 1) (Or.inr rfl) (Or.inr rfl) 0 (by norm_num))
  have c01 := prot_coarse_cen hP (mem i (j - 1) (Or.inl rfl) (Or.inr rfl) 0 (by norm_num))
  have hcl := prot_coarse_lat hP
  have ne_cl : ∀ a b c d, cenPt a b ≠ latPt c d := fun a b c d h => prot_latPt_ne_cenPt c d a b h.symm
  have ne_ll : ∀ a b c d : ℤ, (a ≠ c ∨ b ≠ d) → latPt a b ≠ latPt c d := by
    intro a b c d h e; have := prot_latPt_inj e; rcases h with h | h; exact h this.1; exact h this.2
  refine ⟨prot_regionCells i j, hX, ?_, ?_, ?_, (regionEdges i j).toFinset, ?_, ?_, ?_⟩
  · intro k l hkl
    exact prot_cellFaces_disjoint hP (hX k) (hX l) (fun h => hkl (prot_regionCells_inj i j h))
  · refine ⟨polarFace 0, ?_, fun k hk => prot_pole_not_cell hP (hX k) _ hk ?_⟩
    · unfold axFaces; exact Finset.mem_union_right _ (polarFaces_mem.2 ⟨0, rfl⟩)
    · simp [polarFace]
  · intro s hs0 hs1 k
    rw [← hsq]
    obtain ⟨a, b, m, hk, ha, hb, _⟩ := hreg k
    rw [hk]
    have hA : |hh * (a + 1 / 2)| ≤ 2 ∧ |ξ₁ - hh * (a + 1 / 2)| ≤ 2 * hh := by
      rcases ha with rfl | rfl
      · exact ⟨Bi, Ai⟩
      · exact ⟨by push_cast at Bi' ⊢; exact Bi', by push_cast at Ai' ⊢; exact Ai'⟩
    have hB : |hh * (b + 1 / 2)| ≤ 2 ∧ |ξ₂ - hh * (b + 1 / 2)| ≤ 2 * hh := by
      rcases hb with rfl | rfl
      · exact ⟨Bj, Aj⟩
      · exact ⟨by push_cast at Bj' ⊢; exact Bj', by push_cast at Aj' ⊢; exact Aj'⟩
    exact prot_cell_good a b m hu' hsig.symm hA.1 hB.1 hA.2 hB.2 hs0 hs1
  · calc (regionEdges i j).toFinset.card ≤ (regionEdges i j).length := List.toFinset_card_le _
      _ < 2 * 10 := by simp [regionEdges]
  · intro k A hA B hB hBk p q hpq hpA hqA hpB hqB
    obtain ⟨r, hr, rfl⟩ := prot_cross_corners hP (hX k) hA hB hBk hpA hpB
    obtain ⟨r', hr', rfl⟩ := prot_cross_corners hP (hX k) hA hB hBk hqA hqB
    exact prot_region_edges_mem i j k hr hr' (fun h => hpq (by rw [h]))
  · intro e he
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

end AllAxes
end FlatDurer
