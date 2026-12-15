module

public import FlatDurer.AllAxes.PointInj
public import FlatDurer.AllAxes.Proof_polarFace_injective

public section

/-!
# AllAxes: the number of faces of the polyhedron for every axis

`axFaces` consists of `137` faces in each of the `4 · (2 NN)²` cells, `2 NN` apex faces over each
of the four sides, and `8` polar faces, all different:

* the `137` template triples are different as sets of rows, and the rows of a cell are different
  points (`cellPoint_injOn`), so each cell has `137` faces;
* every template face has an interior row, and an interior row determines its cell (`int_eq`), so
  faces of different cells are different;
* apex faces contain an apex, polar faces contain the south pole, cell faces contain neither.

Hence `axFaces.card = 548 · 2¹⁸⁴ + 2⁹⁴ + 8`.
-/

namespace FlatDurer
namespace AllAxes

open Classical
open PtInj

namespace FaceCount

/-! ## Finite facts about the template triples -/

/-- Boolean membership of a row in a triple. -/
def memB (u : ℕ) (f : ℕ × ℕ × ℕ) : Bool := u == f.1 || u == f.2.1 || u == f.2.2

theorem templateFaces_nodup : templateFaces.Nodup := by decide +kernel

theorem templateFaces_length : templateFaces.length = 137 := by decide +kernel

/-- A template triple whose rows all occur in another template triple equals it. -/
theorem templateFaces_sub_bool :
    templateFaces.all (fun f => templateFaces.all (fun g =>
      !(memB f.1 g && memB f.2.1 g && memB f.2.2 g) || f == g)) = true := by
  decide +kernel

/-- Every template triple has an interior row. -/
theorem templateFaces_interior_bool :
    templateFaces.all (fun f => decide (3 ≤ f.1) || decide (3 ≤ f.2.1) || decide (3 ≤ f.2.2)) =
      true := by
  decide +kernel

theorem memB_of {u : ℕ} {f : ℕ × ℕ × ℕ} (h : u = f.1 ∨ u = f.2.1 ∨ u = f.2.2) : memB u f = true := by
  unfold memB
  rcases h with rfl | rfl | rfl <;> simp

theorem template_eq_of_sub {f g : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) (hg : g ∈ templateFaces)
    (h1 : f.1 = g.1 ∨ f.1 = g.2.1 ∨ f.1 = g.2.2) (h2 : f.2.1 = g.1 ∨ f.2.1 = g.2.1 ∨ f.2.1 = g.2.2)
    (h3 : f.2.2 = g.1 ∨ f.2.2 = g.2.1 ∨ f.2.2 = g.2.2) : f = g := by
  have := List.all_eq_true.1 (List.all_eq_true.1 templateFaces_sub_bool f hf) g hg
  rw [memB_of h1, memB_of h2, memB_of h3] at this
  simpa using this

theorem template_interior {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) :
    ∃ t, (t = f.1 ∨ t = f.2.1 ∨ t = f.2.2) ∧ 3 ≤ t ∧ t < 71 := by
  have h := List.all_eq_true.1 templateFaces_interior_bool f hf
  obtain ⟨r1, r2, r3⟩ := templateFaces_rows f hf
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exact ⟨_, Or.inl rfl, h, r1⟩
  · exact ⟨_, Or.inr (Or.inl rfl), h, r2⟩
  · exact ⟨_, Or.inr (Or.inr rfl), h, r3⟩

/-! ## The faces of one cell -/

theorem mem_genCellFaceSet {q : ℕ → E3} {f : ℕ × ℕ × ℕ} {p : E3} :
    p ∈ genCellFaceSet q f ↔ p = q f.1 ∨ p = q f.2.1 ∨ p = q f.2.2 := by
  simp only [genCellFaceSet, Finset.mem_insert, Finset.mem_singleton]

theorem mem_genCellFaces {q : ℕ → E3} {T : Finset E3} :
    T ∈ genCellFaces q ↔ ∃ f ∈ templateFaces, genCellFaceSet q f = T := by
  simp only [genCellFaces, List.mem_toFinset, List.mem_map]

/-- A row of a cell lying in a face of the same cell is one of the face's rows. -/
theorem row_of_mem {x : CellIdx} (hx : x ∈ cellIdx) {g : ℕ × ℕ × ℕ} (hg : g ∈ templateFaces)
    {u : ℕ} (hu : u < 71) (h : cellPoint x u ∈ genCellFaceSet (cellPoint x) g) :
    u = g.1 ∨ u = g.2.1 ∨ u = g.2.2 := by
  obtain ⟨r1, r2, r3⟩ := templateFaces_rows g hg
  rcases mem_genCellFaceSet.1 h with e | e | e
  · exact Or.inl (cellPoint_injOn hx hu r1 e)
  · exact Or.inr (Or.inl (cellPoint_injOn hx hu r2 e))
  · exact Or.inr (Or.inr (cellPoint_injOn hx hu r3 e))

theorem genCellFaceSet_inj {x : CellIdx} (hx : x ∈ cellIdx) {f g : ℕ × ℕ × ℕ}
    (hf : f ∈ templateFaces) (hg : g ∈ templateFaces)
    (h : genCellFaceSet (cellPoint x) f = genCellFaceSet (cellPoint x) g) : f = g := by
  obtain ⟨r1, r2, r3⟩ := templateFaces_rows f hf
  have m : ∀ u, (u = f.1 ∨ u = f.2.1 ∨ u = f.2.2) → u < 71 →
      cellPoint x u ∈ genCellFaceSet (cellPoint x) g := by
    intro u hu _
    rw [← h, mem_genCellFaceSet]
    rcases hu with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  exact template_eq_of_sub hf hg
    (row_of_mem hx hg r1 (m _ (Or.inl rfl) r1))
    (row_of_mem hx hg r2 (m _ (Or.inr (Or.inl rfl)) r2))
    (row_of_mem hx hg r3 (m _ (Or.inr (Or.inr rfl)) r3))

theorem genCellFaces_card {x : CellIdx} (hx : x ∈ cellIdx) :
    (genCellFaces (cellPoint x)).card = 137 := by
  unfold genCellFaces
  rw [List.toFinset_card_of_nodup, List.length_map, templateFaces_length]
  exact templateFaces_nodup.map_on fun f hf g hg h => genCellFaceSet_inj hx hf hg h

/-- Faces of different cells are different. -/
theorem genCellFaces_disjoint {x y : CellIdx} (hx : x ∈ cellIdx) (hy : y ∈ cellIdx) (hxy : x ≠ y) :
    Disjoint (genCellFaces (cellPoint x)) (genCellFaces (cellPoint y)) := by
  rw [Finset.disjoint_left]
  intro T hTx hTy
  obtain ⟨f, hf, rfl⟩ := mem_genCellFaces.1 hTx
  obtain ⟨g, hg, hfg⟩ := mem_genCellFaces.1 hTy
  obtain ⟨t, ht, h3, h71⟩ := template_interior hf
  have hmem : cellPoint x t ∈ genCellFaceSet (cellPoint y) g := by
    rw [hfg, mem_genCellFaceSet]
    rcases ht with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  obtain ⟨r1, r2, r3⟩ := templateFaces_rows g hg
  rcases mem_genCellFaceSet.1 hmem with e | e | e
  · exact hxy (int_eq hx hy h3 h71 r1 e).1
  · exact hxy (int_eq hx hy h3 h71 r2 e).1
  · exact hxy (int_eq hx hy h3 h71 r3 e).1

/-! ## Index counts -/

theorem card_Ico_NN : (Finset.Ico (-NN) NN).card = 2 ^ 92 := by
  rw [Int.card_Ico]
  unfold NN
  norm_num

theorem card_squareIdx : squareIdx.card = 2 ^ 184 := by
  unfold squareIdx
  rw [Finset.card_product, card_Ico_NN]
  norm_num

theorem card_cellIdx : cellIdx.card = 4 * 2 ^ 184 := by
  unfold cellIdx
  rw [Finset.card_product, card_squareIdx, Finset.card_range]
  ring

theorem cellFacesAll_card : cellFacesAll.card = 548 * 2 ^ 184 := by
  unfold cellFacesAll
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun x hx => genCellFaces_card hx, Finset.sum_const, card_cellIdx,
      smul_eq_mul]
    ring
  · intro x hx y hy hxy
    exact genCellFaces_disjoint hx hy hxy

/-! ## Apex faces -/

theorem NN_ge : (0 : ℤ) ≤ NN := NN_pos.le

/-- Lattice points on the boundary of the index square are not special. -/
theorem special_ne_lat {p : E3} (hp : IsSpecial p) {i j : ℤ} (hi : -NN ≤ i) (hi' : i ≤ NN)
    (hj : -NN ≤ j) (hj' : j ≤ NN) : latPt i j ≠ p :=
  fun h => special_ne_latPt hp hi hi' hj hj' h.symm

/-- Injectivity of one apex fan: a face `{a, latPt (ψ j), latPt (ψ (j + 1))}` determines `j`. -/
theorem fan_inj {a : E3} (ha : IsSpecial a) (ψ : ℤ → ℤ × ℤ)
    (hψ : ∀ j ∈ Finset.Ico (-NN) NN, ∀ e ∈ ({0, 1} : Finset ℤ),
      -NN ≤ (ψ (j + e)).1 ∧ (ψ (j + e)).1 ≤ NN ∧ -NN ≤ (ψ (j + e)).2 ∧ (ψ (j + e)).2 ≤ NN)
    (hψi : ∀ j j', ψ j = ψ j' → j = j') :
    Set.InjOn (fun j => ({a, latPt (ψ j).1 (ψ j).2, latPt (ψ (j + 1)).1 (ψ (j + 1)).2} : Finset E3))
      (Finset.Ico (-NN) NN : Set ℤ) := by
  intro j hj j' hj' h
  simp only at h
  have hj0 := hψ j hj 0 (by simp)
  have hj1 := hψ j hj 1 (by simp)
  have hj'0 := hψ j' hj' 0 (by simp)
  have hj'1 := hψ j' hj' 1 (by simp)
  simp only [add_zero] at hj0 hj'0
  have m : ∀ e : ℤ, (e = 0 ∨ e = 1) → j + e = j' ∨ j + e = j' + 1 := by
    intro e he
    have hr : -NN ≤ (ψ (j + e)).1 ∧ (ψ (j + e)).1 ≤ NN ∧ -NN ≤ (ψ (j + e)).2 ∧
        (ψ (j + e)).2 ≤ NN := by
      rcases he with rfl | rfl
      · simpa using hj0
      · exact hj1
    have hmem : latPt (ψ (j + e)).1 (ψ (j + e)).2 ∈
        ({a, latPt (ψ j').1 (ψ j').2, latPt (ψ (j' + 1)).1 (ψ (j' + 1)).2} : Finset E3) := by
      rw [← h]
      rcases he with rfl | rfl
      · simp
      · simp
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with e1 | e1 | e1
    · exact absurd e1 (special_ne_lat ha hr.1 hr.2.1 hr.2.2.1 hr.2.2.2)
    · obtain ⟨u, v⟩ := latPt_inj e1
      exact Or.inl (hψi _ _ (Prod.ext u v))
    · obtain ⟨u, v⟩ := latPt_inj e1
      exact Or.inr (hψi _ _ (Prod.ext u v))
  have a0 := m 0 (Or.inl rfl)
  have a1 := m 1 (Or.inr rfl)
  omega

theorem fan_card {a : E3} (ha : IsSpecial a) (ψ : ℤ → ℤ × ℤ)
    (hψ : ∀ j ∈ Finset.Ico (-NN) NN, ∀ e ∈ ({0, 1} : Finset ℤ),
      -NN ≤ (ψ (j + e)).1 ∧ (ψ (j + e)).1 ≤ NN ∧ -NN ≤ (ψ (j + e)).2 ∧ (ψ (j + e)).2 ≤ NN)
    (hψi : ∀ j j', ψ j = ψ j' → j = j') :
    ((Finset.Ico (-NN) NN).image
      (fun j => ({a, latPt (ψ j).1 (ψ j).2, latPt (ψ (j + 1)).1 (ψ (j + 1)).2} : Finset E3))).card =
      2 ^ 92 := by
  rw [Finset.card_image_of_injOn (fan_inj ha ψ hψ hψi), card_Ico_NN]

/-- A face of the fan of the special point `a` contains no special point other than `a`. -/
theorem fan_not_mem {a b : E3} (hb : IsSpecial b) (hab : b ≠ a) (ψ : ℤ → ℤ × ℤ)
    (hψ : ∀ j ∈ Finset.Ico (-NN) NN, ∀ e ∈ ({0, 1} : Finset ℤ),
      -NN ≤ (ψ (j + e)).1 ∧ (ψ (j + e)).1 ≤ NN ∧ -NN ≤ (ψ (j + e)).2 ∧ (ψ (j + e)).2 ≤ NN)
    {T : Finset E3}
    (hT : T ∈ (Finset.Ico (-NN) NN).image
      (fun j => ({a, latPt (ψ j).1 (ψ j).2, latPt (ψ (j + 1)).1 (ψ (j + 1)).2} : Finset E3))) :
    b ∉ T := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hT
  have hj0 := hψ j hj 0 (by simp)
  have hj1 := hψ j hj 1 (by simp)
  simp only [add_zero] at hj0
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  rintro (e | e | e)
  · exact hab e
  · exact special_ne_lat hb hj0.1 hj0.2.1 hj0.2.2.1 hj0.2.2.2 e.symm
  · exact special_ne_lat hb hj1.1 hj1.2.1 hj1.2.2.1 hj1.2.2.2 e.symm

theorem fan_mem {a : E3} (ψ : ℤ → ℤ × ℤ) {T : Finset E3}
    (hT : T ∈ (Finset.Ico (-NN) NN).image
      (fun j => ({a, latPt (ψ j).1 (ψ j).2, latPt (ψ (j + 1)).1 (ψ (j + 1)).2} : Finset E3))) :
    a ∈ T := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hT
  exact Finset.mem_insert_self _ _

/-- The four index maps of the apex fans. -/
def ψE (j : ℤ) : ℤ × ℤ := (NN, j)
def ψN (i : ℤ) : ℤ × ℤ := (i, NN)
def ψW (j : ℤ) : ℤ × ℤ := (-NN, j)
def ψS (i : ℤ) : ℤ × ℤ := (i, -NN)

theorem range_e {j e : ℤ} (hj : j ∈ Finset.Ico (-NN) NN) (he : e ∈ ({0, 1} : Finset ℤ)) :
    -NN ≤ j + e ∧ j + e ≤ NN := by
  rw [Finset.mem_Ico] at hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl <;> omega

theorem hψE : ∀ j ∈ Finset.Ico (-NN) NN, ∀ e ∈ ({0, 1} : Finset ℤ),
    -NN ≤ (ψE (j + e)).1 ∧ (ψE (j + e)).1 ≤ NN ∧ -NN ≤ (ψE (j + e)).2 ∧ (ψE (j + e)).2 ≤ NN := by
  intro j hj e he
  have := range_e hj he; have := NN_ge
  simp only [ψE]; omega

theorem hψN : ∀ j ∈ Finset.Ico (-NN) NN, ∀ e ∈ ({0, 1} : Finset ℤ),
    -NN ≤ (ψN (j + e)).1 ∧ (ψN (j + e)).1 ≤ NN ∧ -NN ≤ (ψN (j + e)).2 ∧ (ψN (j + e)).2 ≤ NN := by
  intro j hj e he
  have := range_e hj he; have := NN_ge
  simp only [ψN]; omega

theorem hψW : ∀ j ∈ Finset.Ico (-NN) NN, ∀ e ∈ ({0, 1} : Finset ℤ),
    -NN ≤ (ψW (j + e)).1 ∧ (ψW (j + e)).1 ≤ NN ∧ -NN ≤ (ψW (j + e)).2 ∧ (ψW (j + e)).2 ≤ NN := by
  intro j hj e he
  have := range_e hj he; have := NN_ge
  simp only [ψW]; omega

theorem hψS : ∀ j ∈ Finset.Ico (-NN) NN, ∀ e ∈ ({0, 1} : Finset ℤ),
    -NN ≤ (ψS (j + e)).1 ∧ (ψS (j + e)).1 ≤ NN ∧ -NN ≤ (ψS (j + e)).2 ∧ (ψS (j + e)).2 ≤ NN := by
  intro j hj e he
  have := range_e hj he; have := NN_ge
  simp only [ψS]; omega

theorem iψE : ∀ j j', ψE j = ψE j' → j = j' := fun _ _ h => (Prod.ext_iff.1 h).2
theorem iψN : ∀ j j', ψN j = ψN j' → j = j' := fun _ _ h => (Prod.ext_iff.1 h).1
theorem iψW : ∀ j j', ψW j = ψW j' → j = j' := fun _ _ h => (Prod.ext_iff.1 h).2
theorem iψS : ∀ j j', ψS j = ψS j' → j = j' := fun _ _ h => (Prod.ext_iff.1 h).1

/-- The fan of a special point over an index map. -/
noncomputable def fan (a : E3) (ψ : ℤ → ℤ × ℤ) : Finset (Finset E3) :=
  (Finset.Ico (-NN) NN).image
    (fun j => ({a, latPt (ψ j).1 (ψ j).2, latPt (ψ (j + 1)).1 (ψ (j + 1)).2} : Finset E3))

theorem apexFaces_eq : apexFaces = fan apexE ψE ∪ fan apexN ψN ∪ fan apexW ψW ∪ fan apexS ψS := by
  rfl

theorem sE : IsSpecial apexE := Or.inr (Or.inl rfl)
theorem sN : IsSpecial apexN := Or.inr (Or.inr (Or.inl rfl))
theorem sW : IsSpecial apexW := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
theorem sS : IsSpecial apexS := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
theorem sP : IsSpecial southPole := Or.inl rfl

theorem fan_disj {a b : E3} (ha : IsSpecial a) (hab : a ≠ b) (ψ φ : ℤ → ℤ × ℤ)
    (hφ : ∀ j ∈ Finset.Ico (-NN) NN, ∀ e ∈ ({0, 1} : Finset ℤ),
      -NN ≤ (φ (j + e)).1 ∧ (φ (j + e)).1 ≤ NN ∧ -NN ≤ (φ (j + e)).2 ∧ (φ (j + e)).2 ≤ NN) :
    Disjoint (fan a ψ) (fan b φ) := by
  rw [Finset.disjoint_left]
  intro T h1 h2
  exact fan_not_mem ha hab φ hφ h2 (fan_mem ψ h1)

theorem apexFaces_card : apexFaces.card = 2 ^ 94 := by
  obtain ⟨-, -, -, -, eEN, eEW, eES, eNW, eNS, eWS⟩ := specials_ne
  have d1 : Disjoint (fan apexE ψE) (fan apexN ψN) := fan_disj sE eEN ψE ψN hψN
  have d2 : Disjoint (fan apexE ψE ∪ fan apexN ψN) (fan apexW ψW) :=
    Finset.disjoint_union_left.2 ⟨fan_disj sE eEW ψE ψW hψW, fan_disj sN eNW ψN ψW hψW⟩
  have d3 : Disjoint (fan apexE ψE ∪ fan apexN ψN ∪ fan apexW ψW) (fan apexS ψS) :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨fan_disj sE eES ψE ψS hψS, fan_disj sN eNS ψN ψS hψS⟩, fan_disj sW eWS ψW ψS hψS⟩
  have cE : (fan apexE ψE).card = 2 ^ 92 := fan_card sE ψE hψE iψE
  have cN : (fan apexN ψN).card = 2 ^ 92 := fan_card sN ψN hψN iψN
  have cW : (fan apexW ψW).card = 2 ^ 92 := fan_card sW ψW hψW iψW
  have cS : (fan apexS ψS).card = 2 ^ 92 := fan_card sS ψS hψS iψS
  rw [apexFaces_eq, Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
    Finset.card_union_of_disjoint d1, cE, cN, cW, cS]
  norm_num

/-! ## Polar faces and the whole count -/

theorem polarFaces_card : polarFaces.card = 8 := by
  unfold polarFaces
  rw [Finset.card_image_of_injective _ polarFace_injective_proof, Finset.card_univ, Fintype.card_fin]

theorem southPole_mem_polar {T : Finset E3} (hT : T ∈ polarFaces) : southPole ∈ T := by
  unfold polarFaces at hT
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hT
  fin_cases i <;> simp [polarFace]

theorem southPole_not_mem_apex {T : Finset E3} (hT : T ∈ apexFaces) : southPole ∉ T := by
  obtain ⟨hPE, hPN, hPW, hPS, -⟩ := specials_ne
  rw [apexFaces_eq] at hT
  simp only [Finset.mem_union] at hT
  rcases hT with ((h | h) | h) | h
  · exact fan_not_mem sP hPE ψE hψE h
  · exact fan_not_mem sP hPN ψN hψN h
  · exact fan_not_mem sP hPW ψW hψW h
  · exact fan_not_mem sP hPS ψS hψS h

theorem special_mem_apex {T : Finset E3} (hT : T ∈ apexFaces) : ∃ p ∈ T, IsSpecial p := by
  rw [apexFaces_eq] at hT
  simp only [Finset.mem_union] at hT
  rcases hT with ((h | h) | h) | h
  · exact ⟨_, fan_mem ψE h, sE⟩
  · exact ⟨_, fan_mem ψN h, sN⟩
  · exact ⟨_, fan_mem ψW h, sW⟩
  · exact ⟨_, fan_mem ψS h, sS⟩

theorem no_special_cell {T : Finset E3} (hT : T ∈ cellFacesAll) : ∀ p ∈ T, ¬ IsSpecial p := by
  unfold cellFacesAll at hT
  obtain ⟨x, hx, hTx⟩ := Finset.mem_biUnion.1 hT
  obtain ⟨f, hf, rfl⟩ := mem_genCellFaces.1 hTx
  obtain ⟨r1, r2, r3⟩ := templateFaces_rows f hf
  intro p hp hs
  rcases mem_genCellFaceSet.1 hp with rfl | rfl | rfl
  · exact cellPoint_ne_special hx r1 hs rfl
  · exact cellPoint_ne_special hx r2 hs rfl
  · exact cellPoint_ne_special hx r3 hs rfl

theorem axFaces_card : axFaces.card = 548 * 2 ^ 184 + 2 ^ 94 + 8 := by
  rw [axFaces_split, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    cellFacesAll_card, apexFaces_card, polarFaces_card]
  · rw [Finset.disjoint_left]
    intro T hc ha
    obtain ⟨p, hp, hs⟩ := special_mem_apex ha
    exact no_special_cell hc p hp hs
  · rw [Finset.disjoint_left]
    intro T hT hP
    have hsp := southPole_mem_polar hP
    rcases Finset.mem_union.1 hT with hc | ha
    · exact no_special_cell hc _ hsp sP
    · exact southPole_not_mem_apex ha hsp

end FaceCount

theorem axFaces_card_eq : axFaces.card = 548 * 2 ^ 184 + 2 ^ 94 + 8 := FaceCount.axFaces_card

end AllAxes
end FlatDurer
