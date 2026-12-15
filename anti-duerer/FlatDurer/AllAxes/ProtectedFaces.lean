module

public import FlatDurer.AllAxes.ProtectedComb

public section

/-!
# AllAxes: faces through coarse edges (for `ax_protected`)

`PrivFacts` collects the point-indexing facts expected from `PointInj.lean`: a private template
point (row `≥ 3`) of a cell is different from every other point of the polyhedron.  From them:
a face of the polyhedron containing two coarse points of a cell is a face of a cell having both as
corners, and its template triple is the unique one containing the two corner rows.
-/

namespace FlatDurer
namespace AllAxes

/-- Point-indexing facts (to be supplied by `PointInj.lean`). -/
structure PrivFacts : Prop where
  inj : ∀ x ∈ cellIdx, ∀ y ∈ cellIdx, ∀ t t', 3 ≤ t → t < 71 → t' < 71 →
    cellPoint x t = cellPoint y t' → x = y ∧ t = t'
  lat : ∀ x ∈ cellIdx, ∀ t, 3 ≤ t → t < 71 → ∀ i j, cellPoint x t ≠ latPt i j
  pole : ∀ x ∈ cellIdx, ∀ t, 3 ≤ t → t < 71 → cellPoint x t ≠ southPole
  apex : ∀ x ∈ cellIdx, ∀ t, 3 ≤ t → t < 71 →
    cellPoint x t ≠ apexE ∧ cellPoint x t ≠ apexN ∧ cellPoint x t ≠ apexW ∧ cellPoint x t ≠ apexS

/-! ## Template facts -/

theorem prot_templateFaces_interior_bool :
    templateFaces.all (fun f => decide (3 ≤ f.1) || decide (3 ≤ f.2.1) || decide (3 ≤ f.2.2)) = true := by
  decide +kernel

theorem prot_templateFaces_interior (f : ℕ × ℕ × ℕ) (hf : f ∈ templateFaces) :
    3 ≤ f.1 ∨ 3 ≤ f.2.1 ∨ 3 ≤ f.2.2 := by
  have := List.all_eq_true.1 prot_templateFaces_interior_bool f hf
  simpa [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using this

theorem prot_templateFaces_corner_pair_bool :
    (List.range 3).all (fun r => (List.range 3).all (fun r' => (r == r') ||
      templateFaces.all (fun f => templateFaces.all (fun g =>
        !(tmemB r f && tmemB r' f && tmemB r g && tmemB r' g) || f == g)))) = true := by
  decide +kernel

theorem prot_templateFaces_corner_pair {r r' : ℕ} (hr : r < 3) (hr' : r' < 3) (hne : r ≠ r')
    {f g : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) (hg : g ∈ templateFaces)
    (h1 : tmem r f) (h2 : tmem r' f) (h3 : tmem r g) (h4 : tmem r' g) : f = g := by
  have := List.all_eq_true.1 prot_templateFaces_corner_pair_bool r (List.mem_range.2 hr)
  have := List.all_eq_true.1 this r' (List.mem_range.2 hr')
  simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or] at this
  have := List.all_eq_true.1 (List.all_eq_true.1 this f hf) g hg
  by_contra hfg
  rw [← tmemB_iff] at h1 h2 h3 h4
  simp [h1, h2, h3, h4, hfg] at this

/-! ## Points of cell faces -/

theorem prot_mem_genCellFaceSet {q : ℕ → E3} {f : ℕ × ℕ × ℕ} {p : E3} :
    p ∈ genCellFaceSet q f ↔ p = q f.1 ∨ p = q f.2.1 ∨ p = q f.2.2 := by
  classical
  simp [genCellFaceSet]

theorem prot_exists_row_of_mem {q : ℕ → E3} {f : ℕ × ℕ × ℕ} {p : E3} (h : p ∈ genCellFaceSet q f) :
    ∃ t, tmem t f ∧ p = q t := by
  rcases prot_mem_genCellFaceSet.1 h with h | h | h
  · exact ⟨f.1, Or.inl rfl, h⟩
  · exact ⟨f.2.1, Or.inr (Or.inl rfl), h⟩
  · exact ⟨f.2.2, Or.inr (Or.inr rfl), h⟩

theorem prot_tmem_lt {t : ℕ} {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) (ht : tmem t f) : t < 71 := by
  have := templateFaces_rows f hf
  rcases ht with rfl | rfl | rfl <;> omega

theorem prot_mem_cellFacesAll {T : Finset E3} :
    T ∈ cellFacesAll ↔ ∃ x ∈ cellIdx, ∃ f ∈ templateFaces, T = genCellFaceSet (cellPoint x) f := by
  classical
  unfold cellFacesAll
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨x, hx, hT⟩
    simp only [genCellFaces, List.mem_toFinset, List.mem_map] at hT
    obtain ⟨f, hf, rfl⟩ := hT
    exact ⟨x, hx, f, hf, rfl⟩
  · rintro ⟨x, hx, f, hf, rfl⟩
    refine ⟨x, hx, ?_⟩
    simp only [genCellFaces, List.mem_toFinset, List.mem_map]
    exact ⟨f, hf, rfl⟩

theorem prot_mem_genCellFaces {q : ℕ → E3} {T : Finset E3} :
    T ∈ genCellFaces q ↔ ∃ f ∈ templateFaces, T = genCellFaceSet q f := by
  classical
  simp only [genCellFaces, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, rfl⟩

/-- The points of the apex and polar faces. -/
theorem prot_mem_apex_polar {T : Finset E3} (hT : T ∈ apexFaces ∪ polarFaces) {p : E3} (hp : p ∈ T) :
    p = southPole ∨ p = apexE ∨ p = apexN ∨ p = apexW ∨ p = apexS ∨
      ∃ i j, (i = NN ∨ i = -NN ∨ j = NN ∨ j = -NN) ∧ p = latPt i j := by
  classical
  rcases Finset.mem_union.1 hT with hT | hT
  · unfold apexFaces at hT
    simp only [Finset.mem_union, Finset.mem_image] at hT
    rcases hT with ((⟨j, _, rfl⟩ | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩ <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp <;>
      rcases hp with rfl | rfl | rfl <;>
      first
        | (right; left; rfl)
        | (right; right; left; rfl)
        | (right; right; right; left; rfl)
        | (right; right; right; right; left; rfl)
        | (right; right; right; right; right; exact ⟨_, _, by simp, rfl⟩)
  · obtain ⟨i, rfl⟩ := polarFaces_mem.1 hT
    fin_cases i <;> simp only [polarFace, Finset.mem_insert, Finset.mem_singleton] at hp <;>
      rcases hp with rfl | rfl | rfl <;>
      first
        | (left; rfl)
        | (right; left; rfl)
        | (right; right; left; rfl)
        | (right; right; right; left; rfl)
        | (right; right; right; right; left; rfl)
        | (right; right; right; right; right; exact ⟨_, _, by simp, rfl⟩)

/-! ## prot_Coarse points -/

/-- `p` is not a private template point of any cell. -/
@[expose] def prot_Coarse (p : E3) : Prop := ∀ x ∈ cellIdx, ∀ t, 3 ≤ t → t < 71 → cellPoint x t ≠ p

theorem prot_coarse_lat (hP : PrivFacts) (i j : ℤ) : prot_Coarse (latPt i j) :=
  fun x hx t ht3 ht => hP.lat x hx t ht3 ht i j

theorem prot_coarse_cen (hP : PrivFacts) {a b : ℤ} (hab : ((a, b), 0) ∈ cellIdx) : prot_Coarse (cenPt a b) := by
  intro x hx t ht3 ht h
  rw [← prot_cellPoint_zero ((a, b), 0)] at h
  have := (hP.inj x hx _ hab t 0 ht3 ht (by norm_num) h).2
  omega

theorem prot_sqCorner_succ_ne (a b : ℤ) (k : ℕ) : sqCorner a b k ≠ sqCorner a b (k + 1) := by
  have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  have hk1 : (k + 1) % 4 = (k % 4 + 1) % 4 := by omega
  rcases hk with hk | hk | hk | hk <;> rw [hk] at hk1 <;> norm_num at hk1 <;>
    simp only [sqCorner, hk, hk1, ne_eq, Prod.mk.injEq] <;> omega

/-- The three corners of a cell are distinct. -/
theorem prot_corner_rows_eq {z : CellIdx} {r s : ℕ} (hr : r < 3) (hs : s < 3)
    (h : cellPoint z r = cellPoint z s) : r = s := by
  have h01 : cellPoint z 0 ≠ cellPoint z 1 := by
    rw [prot_cellPoint_zero, prot_cellPoint_one]; exact (prot_latPt_ne_cenPt _ _ _ _).symm
  have h02 : cellPoint z 0 ≠ cellPoint z 2 := by
    rw [prot_cellPoint_zero, prot_cellPoint_two]; exact (prot_latPt_ne_cenPt _ _ _ _).symm
  have h12 : cellPoint z 1 ≠ cellPoint z 2 := by
    rw [prot_cellPoint_one, prot_cellPoint_two]
    intro e
    have := prot_latPt_inj e
    exact prot_sqCorner_succ_ne z.1.1 z.1.2 z.2 (Prod.ext this.1 this.2)
  interval_cases r <;> interval_cases s <;>
    first
      | rfl
      | exact absurd h h01
      | exact absurd h h02
      | exact absurd h h12
      | exact absurd h.symm h01
      | exact absurd h.symm h02
      | exact absurd h.symm h12

/-- A face containing a coarse point at a corner row, rows determined. -/
theorem prot_row_of_coarse {z : CellIdx} (hz : z ∈ cellIdx) {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces)
    {p : E3} (hp : p ∈ genCellFaceSet (cellPoint z) f) (hc : prot_Coarse p) :
    ∃ r, r < 3 ∧ tmem r f ∧ cellPoint z r = p := by
  obtain ⟨t, htf, rfl⟩ := prot_exists_row_of_mem hp
  refine ⟨t, ?_, htf, rfl⟩
  by_contra h
  exact hc z hz t (by omega) (prot_tmem_lt hf htf) rfl

/-- **At most two faces through a coarse edge.** -/
theorem prot_filter_card_le_two {P Q : E3} (hPQ : P ≠ Q) (hcP : prot_Coarse P) (hcQ : prot_Coarse Q)
    (hnot : ∀ T ∈ apexFaces ∪ polarFaces, P ∉ T) (y₁ y₂ : CellIdx)
    (hcells : ∀ z ∈ cellIdx, ∀ r r', r < 3 → r' < 3 → cellPoint z r = P → cellPoint z r' = Q →
      z = y₁ ∨ z = y₂) :
    (axFaces.filter fun T => ({P, Q} : Finset E3) ⊆ T).card ≤ 2 := by
  classical
  -- every face through `P, Q` is a cell face with a determined cell and triple
  have key : ∀ T ∈ axFaces.filter (fun T => ({P, Q} : Finset E3) ⊆ T),
      ∃ z, (z = y₁ ∨ z = y₂) ∧ z ∈ cellIdx ∧ ∃ f ∈ templateFaces, ∃ r r', r < 3 ∧ r' < 3 ∧
        tmem r f ∧ tmem r' f ∧ cellPoint z r = P ∧ cellPoint z r' = Q ∧
        T = genCellFaceSet (cellPoint z) f := by
    intro T hT
    rw [Finset.mem_filter] at hT
    obtain ⟨hTF, hsub⟩ := hT
    have hPT : P ∈ T := hsub (by simp)
    have hQT : Q ∈ T := hsub (by simp)
    have hTc : T ∈ cellFacesAll := by
      unfold axFaces at hTF
      rcases Finset.mem_union.1 hTF with h | h
      · rcases Finset.mem_union.1 h with h | h
        · exact h
        · exact absurd hPT (hnot T (Finset.mem_union_left _ h))
      · exact absurd hPT (hnot T (Finset.mem_union_right _ h))
    obtain ⟨z, hz, f, hf, rfl⟩ := prot_mem_cellFacesAll.1 hTc
    obtain ⟨r, hr, hrf, hrP⟩ := prot_row_of_coarse hz hf hPT hcP
    obtain ⟨r', hr', hr'f, hr'Q⟩ := prot_row_of_coarse hz hf hQT hcQ
    exact ⟨z, hcells z hz r r' hr hr' hrP hr'Q, hz, f, hf, r, r', hr, hr', hrf, hr'f, hrP, hr'Q, rfl⟩
  have same : ∀ T₁ ∈ axFaces.filter (fun T => ({P, Q} : Finset E3) ⊆ T),
      ∀ T₂ ∈ axFaces.filter (fun T => ({P, Q} : Finset E3) ⊆ T),
      ∀ z, (∃ f ∈ templateFaces, ∃ r r', r < 3 ∧ r' < 3 ∧ tmem r f ∧ tmem r' f ∧ cellPoint z r = P ∧
        cellPoint z r' = Q ∧ T₁ = genCellFaceSet (cellPoint z) f) →
      (∃ f ∈ templateFaces, ∃ r r', r < 3 ∧ r' < 3 ∧ tmem r f ∧ tmem r' f ∧ cellPoint z r = P ∧
        cellPoint z r' = Q ∧ T₂ = genCellFaceSet (cellPoint z) f) → T₁ = T₂ := by
    rintro T₁ _ T₂ _ z ⟨f, hf, r, r', hr, hr', h1, h2, h3, h4, rfl⟩ ⟨g, hg, s, s', hs, hs', g1, g2, g3, g4, rfl⟩
    have e1 : r = s := prot_corner_rows_eq hr hs (h3.trans g3.symm)
    have e2 : r' = s' := prot_corner_rows_eq hr' hs' (h4.trans g4.symm)
    subst e1 e2
    have hne : r ≠ r' := fun h => hPQ (by rw [← h3, ← h4, h])
    rw [prot_templateFaces_corner_pair hr hr' hne hf hg h1 h2 g1 g2]
  by_contra hlt
  push Not at hlt
  obtain ⟨T₁, h₁, T₂, h₂, T₃, h₃, n12, n13, n23⟩ := Finset.two_lt_card.1 hlt
  obtain ⟨z₁, hz₁, _, d₁⟩ := key T₁ h₁
  obtain ⟨z₂, hz₂, _, d₂⟩ := key T₂ h₂
  obtain ⟨z₃, hz₃, _, d₃⟩ := key T₃ h₃
  rcases hz₁ with rfl | rfl <;> rcases hz₂ with h2 | h2 <;> rcases hz₃ with h3 | h3 <;>
    subst h2 h3 <;>
    first
      | exact n12 (same T₁ h₁ T₂ h₂ _ d₁ d₂)
      | exact n13 (same T₁ h₁ T₃ h₃ _ d₁ d₃)
      | exact n23 (same T₂ h₂ T₃ h₃ _ d₂ d₃)

/-- **Hinges across a cell boundary use two corners.** -/
theorem prot_cross_corners (hP : PrivFacts) {y : CellIdx} (hy : y ∈ cellIdx) {A B : Finset E3}
    (hA : A ∈ genCellFaces (cellPoint y)) (hB : B ∈ axFaces) (hBy : B ∉ genCellFaces (cellPoint y))
    {p : E3} (hpA : p ∈ A) (hpB : p ∈ B) : ∃ r, r < 3 ∧ cellPoint y r = p := by
  obtain ⟨f, hf, rfl⟩ := prot_mem_genCellFaces.1 hA
  obtain ⟨t, htf, rfl⟩ := prot_exists_row_of_mem hpA
  have ht := prot_tmem_lt hf htf
  refine ⟨t, ?_, rfl⟩
  by_contra h3
  push Not at h3
  unfold axFaces at hB
  rcases Finset.mem_union.1 hB with hB' | hB'
  · rcases Finset.mem_union.1 hB' with hB'' | hB''
    · obtain ⟨z, hz, g, hg, rfl⟩ := prot_mem_cellFacesAll.1 hB''
      obtain ⟨t', ht'g, he⟩ := prot_exists_row_of_mem hpB
      have := (hP.inj y hy z hz t t' h3 ht (prot_tmem_lt hg ht'g) he).1
      subst this
      exact hBy (prot_mem_genCellFaces.2 ⟨g, hg, rfl⟩)
    · rcases prot_mem_apex_polar (Finset.mem_union_left _ hB'') hpB with h | h | h | h | h | ⟨i, j, _, h⟩
      · exact hP.pole y hy t h3 ht h
      · exact (hP.apex y hy t h3 ht).1 h
      · exact (hP.apex y hy t h3 ht).2.1 h
      · exact (hP.apex y hy t h3 ht).2.2.1 h
      · exact (hP.apex y hy t h3 ht).2.2.2 h
      · exact hP.lat y hy t h3 ht i j h
  · rcases prot_mem_apex_polar (Finset.mem_union_right _ hB') hpB with h | h | h | h | h | ⟨i, j, _, h⟩
    · exact hP.pole y hy t h3 ht h
    · exact (hP.apex y hy t h3 ht).1 h
    · exact (hP.apex y hy t h3 ht).2.1 h
    · exact (hP.apex y hy t h3 ht).2.2.1 h
    · exact (hP.apex y hy t h3 ht).2.2.2 h
    · exact hP.lat y hy t h3 ht i j h

end AllAxes
end FlatDurer
