module

public import AntiDurer.Compact
public import FlatDurer.AllAxes.Rational

public section

/-! # Rational witnesses for anti-Dürer

The strict inequalities used in the placement hold on an open neighbourhood
of zero. A positive rational placement parameter can therefore be chosen.
Every coordinate of the finite base and every placement formula is rational.
-/

namespace AntiDurerEmbedding

open FlatDurer FlatDurer.AllAxes Set Filter Topology

/-- A real number represented by a rational number. This exposed version keeps
the rational-coordinate API usable across public module boundaries. -/
@[expose] def IsRat (x : ℝ) : Prop := ∃ q : ℚ, x = (q : ℝ)

@[expose] def RVec (p : E3) : Prop := ∀ i : Fin 3, IsRat (p i)

theorem isRat_rat (q : ℚ) : IsRat (q : ℝ) := ⟨q, rfl⟩
theorem isRat_nat (n : ℕ) : IsRat (n : ℝ) := ⟨n, by push_cast; rfl⟩
theorem isRat_zero : IsRat 0 := ⟨0, by simp⟩
theorem isRat_one : IsRat 1 := ⟨1, by simp⟩
theorem isRat_two : IsRat 2 := ⟨2, by norm_num⟩

theorem IsRat.add {x y : ℝ} (hx : IsRat x) (hy : IsRat y) : IsRat (x + y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, by push_cast; rfl⟩

theorem IsRat.sub {x y : ℝ} (hx : IsRat x) (hy : IsRat y) : IsRat (x - y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a - b, by push_cast; rfl⟩

theorem IsRat.mul {x y : ℝ} (hx : IsRat x) (hy : IsRat y) : IsRat (x * y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a * b, by push_cast; rfl⟩

theorem IsRat.div {x y : ℝ} (hx : IsRat x) (hy : IsRat y) : IsRat (x / y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a / b, by push_cast; rfl⟩

theorem IsRat.neg {x : ℝ} (hx : IsRat x) : IsRat (-x) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨-a, by push_cast; rfl⟩

theorem IsRat.pow {x : ℝ} (hx : IsRat x) (n : ℕ) : IsRat (x ^ n) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨a ^ n, by push_cast; rfl⟩

theorem rvec_mk {a b c : ℝ} (ha : IsRat a) (hb : IsRat b) (hc : IsRat c) :
    RVec (!₂[a, b, c] : E3) := by
  intro i
  fin_cases i
  · simpa using ha
  · simpa using hb
  · simpa using hc

theorem RVec.add {p q : E3} (hp : RVec p) (hq : RVec q) : RVec (p + q) := fun i => by
  rw [PiLp.add_apply]
  exact (hp i).add (hq i)

theorem RVec.smul {r : ℝ} {p : E3} (hr : IsRat r) (hp : RVec p) : RVec (r • p) := fun i => by
  rw [PiLp.smul_apply, smul_eq_mul]
  exact hr.mul (hp i)

theorem rational_rotCos {a : ℝ} (ha : IsRat a) : IsRat (rotCos a) :=
  (isRat_one.sub (ha.pow 2)).div (isRat_one.add (ha.pow 2))

theorem rational_rotSin {a : ℝ} (ha : IsRat a) : IsRat (rotSin a) :=
  (isRat_two.mul ha).div (isRat_one.add (ha.pow 2))

theorem rational_rotate {a : ℝ} {x : E3} (ha : IsRat a) (hx : RVec x) :
    RVec (rotate a x) := by
  apply rvec_mk
  · exact ((rational_rotCos ha).mul (hx 0)).add ((rational_rotSin ha).mul (hx 2))
  · exact hx 1
  · exact ((rational_rotSin ha).neg.mul (hx 0)).add ((rational_rotCos ha).mul (hx 2))

theorem rational_squeeze {t : ℝ} {x : E3} (ht : IsRat t) (hx : RVec x) :
    RVec (squeeze t x) :=
  rvec_mk (hx 0) (hx 1) (ht.mul (hx 2))

theorem rational_placed {a t : ℝ} {x : E3}
    (ha : IsRat a) (ht : IsRat t) (hx : RVec x) : RVec (placed a t x) := by
  have hn : RVec north := rvec_mk isRat_zero isRat_zero isRat_one
  exact (rational_rotate ha hn).add
    (RVec.smul ht (rational_rotate ha (rational_squeeze ht hx)))

/-- The common placement parameter may be chosen rational. -/
theorem replicate_supporting_faces_rational
    (m : ℕ) (hm : 0 < m) (V : Finset E3) (F : Finset (Finset E3))
    (normal : Finset E3 → E3) (offset : Finset E3 → ℝ)
    (hV : (interior (convexHull ℝ (V : Set E3))).Nonempty)
    (hsub : ∀ f ∈ F, f ⊆ V)
    (hcard : ∀ f ∈ F, f.card = 3)
    (heq : ∀ f ∈ F, ∀ x ∈ f, inner ℝ (normal f) x = offset f)
    (hlt : ∀ f ∈ F, ∀ x ∈ V, x ∉ f → inner ℝ (normal f) x < offset f)
    (hup : ∀ f ∈ F, 0 < normal f 2) :
    ∃ t : ℚ, 0 < (t : ℝ) ∧ (t : ℝ) ≤ 1 ∧
      (∀ i j : Fin m, i ≠ j →
        Disjoint (V.image (placed (i.val : ℝ) t)) (V.image (placed (j.val : ℝ) t))) ∧
      (interior (convexHull ℝ (copies m V t : Set E3))).Nonempty ∧
      ∀ i : Fin m, ∀ f ∈ F,
        IsFace (copies m V t) (f.image (placed (i.val : ℝ) t)) := by
  have hcross := eventually_cross_support m V F normal offset hup
  have hsep := eventually_copies_disjoint m V
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hcross.and hsep)
  obtain ⟨t, ht, htδ⟩ := exists_rat_btwn (show (0 : ℝ) < min δ 1 from
    lt_min hδ zero_lt_one)
  have hmem : (t : ℝ) ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact htδ.trans_le (min_le_left _ _)
  obtain ⟨hc, hs⟩ := hball hmem
  exact ⟨t, ht, (htδ.trans_le (min_le_right _ _)).le, hs,
    copies_has_interior ⟨0, hm⟩ V ht hV,
    faces_of_cross_support m V F normal offset hsub hcard heq hlt ht hc⟩

end AntiDurerEmbedding

namespace AntiDurer

open Classical FlatDurer FlatDurer.AllAxes AntiDurerEmbedding

theorem finiteBlock_rational : ∀ p ∈ finiteBlock, AntiDurerEmbedding.RVec p :=
  fun p hp => axSolid_rational p (finiteBlock_subset_axSolid hp)

theorem copies_rational (m : ℕ) (V : Finset E3) {t : ℝ}
    (ht : AntiDurerEmbedding.IsRat t) (hV : ∀ p ∈ V, AntiDurerEmbedding.RVec p) :
    ∀ p ∈ copies m V t, AntiDurerEmbedding.RVec p := by
  intro p hp
  obtain ⟨i, _, hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
  exact rational_placed (AntiDurerEmbedding.isRat_nat i.val) ht (hV x hx)

/-- Rational coordinates and the same linear bound on the number of vertices. -/
theorem antiDurer_rational (n : ℕ) :
    ∃ S : Finset E3, IsPolyhedron S ∧ n < K S ∧
      S.card ≤ 715 * (n + 1) ∧ (∀ p ∈ S, ∀ j, ∃ q : ℚ, p j = (q : ℝ)) := by
  obtain ⟨normal, offset, hsub0, hcard0, hup, hon, hlt⟩ := exists_vertical_functionals
  obtain ⟨t, ht, ht1, hsep, _, hfaces⟩ :=
    replicate_supporting_faces_rational (n + 1) (by omega) axSolid verticalFaces normal offset
      axSolid_has_interior hsub0 hcard0 hon hlt hup
  let S : Finset E3 := copies (n + 1) finiteBlock t
  have hS : IsPolyhedron S :=
    copies_has_interior (0 : Fin (n + 1)) finiteBlock ht finiteBlock_has_interior
  have hsub : ∀ i : Fin (n + 1) × Fin 10, replicatedCell t i ⊆ facets S :=
    replicatedCell_subset_facets ht ht1 S hS (finiteBlock_copies_faces hfaces)
  have hdisj : ∀ i j : Fin (n + 1) × Fin 10, i ≠ j →
      Disjoint (replicatedCell t i) (replicatedCell t j) :=
    replicatedCell_disjoint ht hsep
  have hbudget : (replicatedEdges (n + 1) t).card + n <
      2 * Nat.card (Fin (n + 1) × Fin 10) := by
    have hb := replicatedEdges_card (n + 1) t
    simp only [Nat.card_prod, Nat.card_fin]
    omega
  have hno : ¬ HasAtMostSheets S n :=
    no_at_most_sheets_of_cells S (replicatedCell t) hsub hdisj
      (replicatedCell_no_net ht ht1) (replicatedEdges (n + 1) t)
      (replicatedEdges_cross ht S hsub) (replicatedEdges_two S (n + 1) t) n hbudget
  exact ⟨S, hS, not_hasAtMostSheets_iff_lt_K.mp hno,
    finiteBlock_copies_card (n + 1) t,
    copies_rational (n + 1) finiteBlock (AntiDurerEmbedding.isRat_rat t) finiteBlock_rational⟩

end AntiDurer
