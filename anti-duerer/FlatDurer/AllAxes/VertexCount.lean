module

public import FlatDurer.AllAxes.PointInj

public section

/-!
# AllAxes: the number of vertices of the explicit polyhedron

The vertex set `axSolid` is the disjoint union of the five special points (south pole and four
apexes), the `(2N + 1)²` lattice points, the `(2N)²` centre points and the `68` interior rows of each
of the `4 (2N)²` cells, `N = 2⁹¹`.  Hence `axSolid.card = 274 · 2¹⁸⁴ + 2⁹³ + 6`.
-/

namespace FlatDurer
namespace AllAxes
namespace VCount

open Classical
open PtInj

/-- The five special points. -/
noncomputable def specialSet : Finset E3 := {southPole, apexE, apexN, apexW, apexS}

/-- The lattice points with indices in `[-N, N]²`. -/
noncomputable def latSet : Finset E3 :=
  (Finset.Icc (-NN) NN ×ˢ Finset.Icc (-NN) NN).image fun q => latPt q.1 q.2

/-- The centre points of the lattice squares. -/
noncomputable def cenSet : Finset E3 := squareIdx.image fun q => cenPt q.1 q.2

/-- The interior rows of all cells. -/
noncomputable def intSet : Finset E3 :=
  (cellIdx ×ˢ Finset.Ico 3 71).image fun y => cellPoint y.1 y.2

theorem NN_pos : (0 : ℤ) < NN := by unfold NN; norm_num

/-- Every lattice point in range is a corner of a lattice square. -/
theorem exists_corner {i j : ℤ} (hi : -NN ≤ i) (hi' : i ≤ NN) (hj : -NN ≤ j) (hj' : j ≤ NN) :
    ∃ a b : ℤ, ∃ k : ℕ, (a, b) ∈ squareIdx ∧ k < 4 ∧ sqCorner a b k = (i, j) := by
  have hN := NN_pos
  rcases lt_or_eq_of_le hi' with hi2 | hi2 <;> rcases lt_or_eq_of_le hj' with hj2 | hj2
  · refine ⟨i, j, 0, ?_, by norm_num, by simp [sqCorner]⟩
    rw [mem_squareIdx]; exact ⟨⟨hi, hi2⟩, hj, hj2⟩
  · refine ⟨i, j - 1, 3, ?_, by norm_num, by simp [sqCorner]⟩
    rw [mem_squareIdx]; dsimp only; omega
  · refine ⟨i - 1, j, 1, ?_, by norm_num, by simp [sqCorner]⟩
    rw [mem_squareIdx]; dsimp only; omega
  · refine ⟨i - 1, j - 1, 2, ?_, by norm_num, by simp [sqCorner]⟩
    rw [mem_squareIdx]; dsimp only; omega

theorem mem_latSet {p : E3} :
    p ∈ latSet ↔ ∃ i j : ℤ, (-NN ≤ i ∧ i ≤ NN) ∧ (-NN ≤ j ∧ j ≤ NN) ∧ latPt i j = p := by
  unfold latSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨i, j⟩, hq, rfl⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hq
    exact ⟨i, j, hq.1, hq.2, rfl⟩
  · rintro ⟨i, j, hi, hj, rfl⟩
    refine ⟨(i, j), ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨hi, hj⟩

theorem mem_cenSet {p : E3} : p ∈ cenSet ↔ ∃ q ∈ squareIdx, cenPt q.1 q.2 = p := by
  unfold cenSet; rw [Finset.mem_image]

theorem mem_intSet {p : E3} :
    p ∈ intSet ↔ ∃ x ∈ cellIdx, ∃ t, (3 ≤ t ∧ t < 71) ∧ cellPoint x t = p := by
  unfold intSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨x, t⟩, hq, rfl⟩
    rw [Finset.mem_product, Finset.mem_Ico] at hq
    exact ⟨x, hq.1, t, hq.2, rfl⟩
  · rintro ⟨x, hx, t, ht, rfl⟩
    refine ⟨(x, t), ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_Ico]
    exact ⟨hx, ht⟩

theorem mem_specialSet {p : E3} : p ∈ specialSet ↔ IsSpecial p := by
  unfold specialSet; exact isSpecial_iff_mem

/-- The decomposition of the vertex set. -/
theorem axSolid_eq : axSolid = specialSet ∪ (latSet ∪ (cenSet ∪ intSet)) := by
  ext p
  rw [mem_axSolid, Finset.mem_union, Finset.mem_union, Finset.mem_union, mem_specialSet,
    mem_latSet, mem_cenSet, mem_intSet]
  constructor
  · rintro (h | ⟨x, hx, t, ht, rfl⟩)
    · exact Or.inl h
    · right
      have hx' := mem_cellIdx.1 hx
      have hsq : (x.1.1, x.1.2) ∈ squareIdx := hx'.1
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t by omega) with h0 | h1 | h2 | h3
      · subst h0
        exact Or.inr (Or.inl ⟨x.1, hx'.1, (cellPoint_zero x).symm⟩)
      · subst h1
        obtain ⟨a1, a2, a3, a4⟩ := sqCorner_range hsq x.2
        exact Or.inl ⟨_, _, ⟨a1, a2⟩, ⟨a3, a4⟩, (cellPoint_one x).symm⟩
      · subst h2
        obtain ⟨a1, a2, a3, a4⟩ := sqCorner_range hsq (x.2 + 1)
        exact Or.inl ⟨_, _, ⟨a1, a2⟩, ⟨a3, a4⟩, (cellPoint_two x).symm⟩
      · exact Or.inr (Or.inr ⟨x, hx, t, ⟨h3, ht⟩, rfl⟩)
  · rintro (h | ⟨i, j, hi, hj, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨x, hx, t, ht, rfl⟩)
    · exact Or.inl h
    · right
      obtain ⟨a, b, k, hab, hk, hc⟩ := exists_corner hi.1 hi.2 hj.1 hj.2
      have hx : ((a, b), k) ∈ cellIdx := mem_cellIdx.2 ⟨hab, hk⟩
      refine ⟨((a, b), k), hx, 1, by norm_num, ?_⟩
      rw [cellPoint_one]
      dsimp only
      rw [hc]
    · right
      refine ⟨(q, 0), mem_cellIdx.2 ⟨hq, by norm_num⟩, 0, by norm_num, ?_⟩
      rw [cellPoint_zero]
    · exact Or.inr ⟨x, hx, t, ht.2, rfl⟩

/-! ## Cardinalities of the four parts -/

theorem specialSet_card : specialSet.card = 5 := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := specials_ne
  unfold specialSet
  rw [Finset.card_insert_of_notMem (by simp [d1, d2, d3, d4]),
    Finset.card_insert_of_notMem (by simp [d5, d6, d7]),
    Finset.card_insert_of_notMem (by simp [d8, d9]),
    Finset.card_insert_of_notMem (by simp [d10]), Finset.card_singleton]

theorem Icc_card : (Finset.Icc (-NN) NN).card = 2 ^ 92 + 1 := by
  rw [Int.card_Icc]; unfold NN; norm_num

theorem Ico_card : (Finset.Ico (-NN) NN).card = 2 ^ 92 := by
  rw [Int.card_Ico]; unfold NN; norm_num

theorem squareIdx_card : squareIdx.card = 2 ^ 184 := by
  unfold squareIdx
  rw [Finset.card_product, Ico_card]; norm_num

theorem cellIdx_card : cellIdx.card = 4 * 2 ^ 184 := by
  unfold cellIdx
  rw [Finset.card_product, squareIdx_card, Finset.card_range]; ring

theorem latSet_card : latSet.card = (2 ^ 92 + 1) ^ 2 := by
  unfold latSet
  rw [Finset.card_image_of_injOn, Finset.card_product, Icc_card]
  · ring
  · rintro ⟨i, j⟩ - ⟨i', j'⟩ - h
    obtain ⟨h1, h2⟩ := latPt_inj h
    exact Prod.ext h1 h2

theorem cenSet_card : cenSet.card = 2 ^ 184 := by
  unfold cenSet
  rw [Finset.card_image_of_injOn, squareIdx_card]
  rintro ⟨i, j⟩ - ⟨i', j'⟩ - h
  obtain ⟨h1, h2⟩ := cenPt_inj h
  exact Prod.ext h1 h2

theorem intSet_card : intSet.card = 4 * 2 ^ 184 * 68 := by
  unfold intSet
  rw [Finset.card_image_of_injOn, Finset.card_product, cellIdx_card, Nat.card_Ico]
  rintro ⟨x, t⟩ hxt ⟨y, t'⟩ hyt h
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Ico] at hxt hyt
  obtain ⟨h1, h2⟩ := int_eq hxt.1 hyt.1 hxt.2.1 hxt.2.2 hyt.2.2 h
  exact Prod.ext h1 h2

/-! ## Disjointness -/

theorem disj_special_rest : Disjoint specialSet (latSet ∪ (cenSet ∪ intSet)) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  rw [mem_specialSet] at hp
  rw [Finset.mem_union, Finset.mem_union, mem_latSet, mem_cenSet, mem_intSet] at hq
  rcases hq with ⟨i, j, hi, hj, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨x, hx, t, ht, rfl⟩
  · exact special_ne_latPt hp hi.1 hi.2 hj.1 hj.2 rfl
  · exact special_ne_cenPt hp q.1 q.2 rfl
  · exact int_ne_special hx ht.1 ht.2 hp rfl

theorem disj_lat_rest : Disjoint latSet (cenSet ∪ intSet) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  rw [mem_latSet] at hp
  obtain ⟨i, j, -, -, rfl⟩ := hp
  rw [Finset.mem_union, mem_cenSet, mem_intSet] at hq
  rcases hq with ⟨q, -, hq⟩ | ⟨x, hx, t, ht, hq⟩
  · exact cenPt_ne_latPt q.1 q.2 i j hq
  · exact int_ne_latPt hx ht.1 ht.2 i j hq

theorem disj_cen_int : Disjoint cenSet intSet := by
  rw [Finset.disjoint_left]
  intro p hp hq
  rw [mem_cenSet] at hp
  obtain ⟨q, hq', rfl⟩ := hp
  rw [mem_intSet] at hq
  obtain ⟨x, hx, t, ht, h⟩ := hq
  exact int_ne_cenPt hx ht.1 ht.2 hq' h

end VCount

open VCount in
/-- The explicit polyhedron for every axis has `274 · 2¹⁸⁴ + 2⁹³ + 6` vertices. -/
theorem axSolid_card : axSolid.card = 274 * 2 ^ 184 + 2 ^ 93 + 6 := by
  rw [axSolid_eq, Finset.card_union_of_disjoint disj_special_rest,
    Finset.card_union_of_disjoint disj_lat_rest, Finset.card_union_of_disjoint disj_cen_int,
    specialSet_card, latSet_card, cenSet_card, intSet_card]
  norm_num

end AllAxes
end FlatDurer
