module

public import FlatDurer.Reduction.Develop

public section

/-!
# The corner simplex has a net

`red_exists_polytope_with_net`: the corner simplex `O = (0,0,0)`, `X = (1,0,0)`, `Y = (0,1,0)`,
`Z = (0,0,1)` is a triangulated polytope, its faces are exactly the four triangles, and it has a
net: the three right triangles at `O` are laid out as three quadrants of the unit diamond, and the
equilateral face `XYZ` is attached outward along `XY`.
-/

namespace FlatDurer
namespace Reduction

/-! ## Points -/

/-- A point of three-space by coordinates. -/
@[expose] noncomputable def P3 (x y z : ℝ) : E3 := !₂[x, y, z]

/-- A point of the plane by coordinates. -/
@[expose] noncomputable def P2 (x y : ℝ) : E2 := !₂[x, y]

@[simp] theorem P3_0 (x y z : ℝ) : P3 x y z 0 = x := by simp [P3]
@[simp] theorem P3_1 (x y z : ℝ) : P3 x y z 1 = y := by simp [P3]
@[simp] theorem P3_2 (x y z : ℝ) : P3 x y z 2 = z := by simp [P3]
@[simp] theorem P2_0 (x y : ℝ) : P2 x y 0 = x := by simp [P2]
@[simp] theorem P2_1 (x y : ℝ) : P2 x y 1 = y := by simp [P2]

theorem eq_P3 (p : E3) : p = P3 (p 0) (p 1) (p 2) := by
  ext i; fin_cases i <;> simp

theorem P3_ext {p q : E3} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  rw [eq_P3 p, eq_P3 q, h0, h1, h2]

theorem P3_ne {x y z x' y' z' : ℝ} (h : x ≠ x' ∨ y ≠ y' ∨ z ≠ z') : P3 x y z ≠ P3 x' y' z' := by
  intro e
  have h0 := congrArg (fun v : E3 => v 0) e
  have h1 := congrArg (fun v : E3 => v 1) e
  have h2 := congrArg (fun v : E3 => v 2) e
  simp only [P3_0, P3_1, P3_2] at h0 h1 h2
  tauto

theorem inner_P3 (n p : E3) : inner ℝ n p = n 0 * p 0 + n 1 * p 1 + n 2 * p 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  ring

theorem dist_sq_E3 (x y : E3) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_three, Real.dist_eq, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, sq_abs]

@[expose] noncomputable def O3 : E3 := P3 0 0 0
@[expose] noncomputable def X3 : E3 := P3 1 0 0
@[expose] noncomputable def Y3 : E3 := P3 0 1 0
@[expose] noncomputable def Z3 : E3 := P3 0 0 1

theorem O3_ne_X3 : O3 ≠ X3 := P3_ne (by norm_num)
theorem O3_ne_Y3 : O3 ≠ Y3 := P3_ne (by norm_num)
theorem O3_ne_Z3 : O3 ≠ Z3 := P3_ne (by norm_num)
theorem X3_ne_Y3 : X3 ≠ Y3 := P3_ne (by norm_num)
theorem X3_ne_Z3 : X3 ≠ Z3 := P3_ne (by norm_num)
theorem Y3_ne_Z3 : Y3 ≠ Z3 := P3_ne (by norm_num)

open Classical in
/-- The corner simplex. -/
@[expose] noncomputable def cornerSimplex : Finset E3 := {O3, X3, Y3, Z3}

open Classical in
@[expose] noncomputable def F1 : Finset E3 := {O3, X3, Y3}
open Classical in
@[expose] noncomputable def F2 : Finset E3 := {O3, Y3, Z3}
open Classical in
@[expose] noncomputable def F3 : Finset E3 := {O3, Z3, X3}
open Classical in
@[expose] noncomputable def F4 : Finset E3 := {X3, Y3, Z3}

theorem mem_cornerSimplex {p : E3} : p ∈ cornerSimplex ↔ p = O3 ∨ p = X3 ∨ p = Y3 ∨ p = Z3 := by
  simp [cornerSimplex]

theorem mem_F1 {p : E3} : p ∈ F1 ↔ p = O3 ∨ p = X3 ∨ p = Y3 := by simp [F1]
theorem mem_F2 {p : E3} : p ∈ F2 ↔ p = O3 ∨ p = Y3 ∨ p = Z3 := by simp [F2]
theorem mem_F3 {p : E3} : p ∈ F3 ↔ p = O3 ∨ p = Z3 ∨ p = X3 := by simp [F3]
theorem mem_F4 {p : E3} : p ∈ F4 ↔ p = X3 ∨ p = Y3 ∨ p = Z3 := by simp [F4]

/-! ## The convex hull -/

/-- The solid corner simplex. -/
@[expose] def KS : Set E3 :=
  {p | 0 ≤ p 0} ∩ {p | 0 ≤ p 1} ∩ {p | 0 ≤ p 2} ∩ {p | p 0 + p 1 + p 2 ≤ 1}

theorem mem_KS {p : E3} : p ∈ KS ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ p 0 + p 1 + p 2 ≤ 1 := by
  simp only [KS, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]

theorem convex_KS : Convex ℝ KS := by
  intro x hx y hy a b ha hb hab
  rw [mem_KS] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
    add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1),
    add_nonneg (mul_nonneg ha hx.2.2.1) (mul_nonneg hb hy.2.2.1), ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hx.2.2.2 ha, mul_le_mul_of_nonneg_left hy.2.2.2 hb]

theorem isClosed_KS : IsClosed KS := by
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_ <;>
  exact isClosed_le (by fun_prop) (by fun_prop)

/-- A convex combination of three points lies in the convex hull of the three. -/
theorem mem_hull3 (A B C : E3) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 1) (s : Set E3) (hA : A ∈ s) (hB : B ∈ s) (hC : C ∈ s) :
    a • A + b • B + c • C ∈ convexHull ℝ s := by
  have := (convex_convexHull ℝ s).sum_mem (t := Finset.univ) (w := ![a, b, c]) (z := ![A, B, C])
    (by intro i _; fin_cases i <;> simpa) (by simp [Fin.sum_univ_three, h])
    (by intro i _; fin_cases i <;> exact subset_convexHull ℝ s (by simpa))
  simpa [Fin.sum_univ_three, add_assoc] using this

theorem hull_eq : convexHull ℝ (cornerSimplex : Set E3) = KS := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ convex_KS
    intro p hp
    rw [Finset.mem_coe, mem_cornerSimplex] at hp
    rw [mem_KS]
    rcases hp with rfl | rfl | rfl | rfl <;> simp [O3, X3, Y3, Z3]
  · intro p hp
    rw [mem_KS] at hp
    have hS : ∀ q, q = O3 ∨ q = X3 ∨ q = Y3 ∨ q = Z3 → q ∈ (cornerSimplex : Set E3) :=
      fun q hq => by rw [Finset.mem_coe, mem_cornerSimplex]; exact hq
    have hO : O3 ∈ convexHull ℝ (cornerSimplex : Set E3) :=
      subset_convexHull ℝ _ (hS _ (Or.inl rfl))
    by_cases hs : p 0 + p 1 + p 2 = 0
    · have : p = O3 := P3_ext (by simp [O3]; linarith) (by simp [O3]; linarith)
        (by simp [O3]; linarith)
      rw [this]; exact hO
    · set t := p 0 + p 1 + p 2 with ht_def
      have ht : 0 < t := lt_of_le_of_ne (by linarith) (Ne.symm hs)
      have hq := mem_hull3 X3 Y3 Z3 (div_nonneg hp.1 ht.le) (div_nonneg hp.2.1 ht.le)
        (div_nonneg hp.2.2.1 ht.le) (by rw [← add_div, ← add_div, ← ht_def, div_self ht.ne'])
        (cornerSimplex : Set E3) (hS _ (Or.inr (Or.inl rfl))) (hS _ (Or.inr (Or.inr (Or.inl rfl))))
        (hS _ (Or.inr (Or.inr (Or.inr rfl))))
      have hseg := (convex_convexHull ℝ (cornerSimplex : Set E3)) hO hq (by linarith : 0 ≤ 1 - t)
        ht.le (by ring)
      convert hseg using 1
      apply P3_ext <;> simp [O3, X3, Y3, Z3] <;> field_simp

/-! ## The simplex is a triangulated polytope -/

theorem two_zero {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : a * u + b * v = 0) : u = 0 ∧ v = 0 := by
  have h1 : a * u = 0 := by nlinarith [mul_nonneg ha.le hu, mul_nonneg hb.le hv]
  have h2 : b * v = 0 := by nlinarith [mul_nonneg ha.le hu, mul_nonneg hb.le hv]
  exact ⟨(mul_eq_zero.mp h1).resolve_left ha.ne', (mul_eq_zero.mp h2).resolve_left hb.ne'⟩

theorem extreme_simplex :
    ∀ p ∈ cornerSimplex, p ∈ (convexHull ℝ (cornerSimplex : Set E3)).extremePoints ℝ := by
  intro p hp
  have hpK : p ∈ KS := hull_eq ▸ subset_convexHull ℝ _ hp
  rw [hull_eq, mem_extremePoints]
  refine ⟨hpK, ?_⟩
  intro x hx y hy hseg
  obtain ⟨a, b, ha, hb, hab, hxy⟩ := hseg
  rw [mem_KS] at hx hy
  have hc : ∀ i, a * x i + b * y i = p i := fun i => by
    have := congrArg (fun v : E3 => v i) hxy
    simpa using this
  have zc : ∀ i, p i = 0 → 0 ≤ x i → 0 ≤ y i → x i = p i ∧ y i = p i := by
    intro i hpi hxi hyi
    have := two_zero ha hb hxi hyi (by rw [hc i, hpi])
    rw [hpi]; exact this
  have oc : ∀ i, p i = 1 → x i ≤ 1 → y i ≤ 1 → x i = p i ∧ y i = p i := by
    intro i hpi hxi hyi
    have h1 := hc i
    rw [hpi] at h1
    have := two_zero ha hb (by linarith : 0 ≤ 1 - x i) (by linarith : 0 ≤ 1 - y i)
      (by linear_combination hab - h1)
    rw [hpi]; constructor <;> linarith [this.1, this.2]
  rw [mem_cornerSimplex] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · obtain ⟨a0, b0⟩ := zc 0 (by simp [O3]) hx.1 hy.1
    obtain ⟨a1, b1⟩ := zc 1 (by simp [O3]) hx.2.1 hy.2.1
    obtain ⟨a2, b2⟩ := zc 2 (by simp [O3]) hx.2.2.1 hy.2.2.1
    exact ⟨P3_ext a0 a1 a2, P3_ext b0 b1 b2⟩
  · obtain ⟨a0, b0⟩ := oc 0 (by simp [X3]) (by linarith) (by linarith)
    obtain ⟨a1, b1⟩ := zc 1 (by simp [X3]) hx.2.1 hy.2.1
    obtain ⟨a2, b2⟩ := zc 2 (by simp [X3]) hx.2.2.1 hy.2.2.1
    exact ⟨P3_ext a0 a1 a2, P3_ext b0 b1 b2⟩
  · obtain ⟨a0, b0⟩ := zc 0 (by simp [Y3]) hx.1 hy.1
    obtain ⟨a1, b1⟩ := oc 1 (by simp [Y3]) (by linarith) (by linarith)
    obtain ⟨a2, b2⟩ := zc 2 (by simp [Y3]) hx.2.2.1 hy.2.2.1
    exact ⟨P3_ext a0 a1 a2, P3_ext b0 b1 b2⟩
  · obtain ⟨a0, b0⟩ := zc 0 (by simp [Z3]) hx.1 hy.1
    obtain ⟨a1, b1⟩ := zc 1 (by simp [Z3]) hx.2.1 hy.2.1
    obtain ⟨a2, b2⟩ := oc 2 (by simp [Z3]) (by linarith) (by linarith)
    exact ⟨P3_ext a0 a1 a2, P3_ext b0 b1 b2⟩

/-- The open solid simplex. -/
@[expose] def US : Set E3 :=
  {p | 0 < p 0} ∩ {p | 0 < p 1} ∩ {p | 0 < p 2} ∩ {p | p 0 + p 1 + p 2 < 1}

theorem mem_US {p : E3} : p ∈ US ↔ 0 < p 0 ∧ 0 < p 1 ∧ 0 < p 2 ∧ p 0 + p 1 + p 2 < 1 := by
  simp only [US, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]

theorem isOpen_US : IsOpen US := by
  refine IsOpen.inter (IsOpen.inter (IsOpen.inter ?_ ?_) ?_) ?_ <;>
  exact isOpen_lt (by fun_prop) (by fun_prop)

theorem US_sub : US ⊆ KS := by
  intro p hp
  rw [mem_US] at hp
  rw [mem_KS]
  exact ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩

theorem interior_simplex : (interior (convexHull ℝ (cornerSimplex : Set E3))).Nonempty := by
  rw [hull_eq]
  refine ⟨P3 (1 / 8) (1 / 8) (1 / 8), interior_maximal US_sub isOpen_US ?_⟩
  rw [mem_US]
  norm_num

theorem isFace_tri {A B C D : E3}
    (hS : ∀ p, p ∈ cornerSimplex ↔ p = A ∨ p = B ∨ p = C ∨ p = D) (hAB : A ≠ B) (hAC : A ≠ C)
    (hBC : B ≠ C) (hAD : A ≠ D) (hBD : B ≠ D) (hCD : C ≠ D) (T : Finset E3)
    (hT : ∀ p, p ∈ T ↔ p = A ∨ p = B ∨ p = C) (n : E3) (c : ℝ) (hA : inner ℝ n A = c)
    (hB : inner ℝ n B = c) (hC : inner ℝ n C = c) (hD : inner ℝ n D < c) :
    IsFace cornerSimplex T := by
  classical
  refine ⟨?_, ?_, n, c, ?_, ?_⟩
  · intro p hp
    rw [hS]
    rw [hT] at hp
    tauto
  · have : T = {A, B, C} := by ext p; rw [hT]; simp
    rw [this, Finset.card_insert_of_notMem, Finset.card_pair hBC]
    simp [hAB, hAC]
  · intro p hp
    rw [hT] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  · intro p hp hpT
    rw [hS] at hp
    rw [hT] at hpT
    rcases hp with rfl | rfl | rfl | rfl
    · exact absurd (Or.inl rfl) hpT
    · exact absurd (Or.inr (Or.inl rfl)) hpT
    · exact absurd (Or.inr (Or.inr rfl)) hpT
    · exact hD

theorem isFace_F1 : IsFace cornerSimplex F1 :=
  isFace_tri (fun p => mem_cornerSimplex) O3_ne_X3 O3_ne_Y3 X3_ne_Y3 O3_ne_Z3 X3_ne_Z3 Y3_ne_Z3
    F1 (fun p => mem_F1) (P3 0 0 (-1)) 0 (by rw [inner_P3]; simp [O3])
    (by rw [inner_P3]; simp [X3]) (by rw [inner_P3]; simp [Y3]) (by rw [inner_P3]; simp [Z3])

theorem isFace_F2 : IsFace cornerSimplex F2 :=
  isFace_tri (fun p => by rw [mem_cornerSimplex]; tauto) O3_ne_Y3 O3_ne_Z3 Y3_ne_Z3 O3_ne_X3
    X3_ne_Y3.symm X3_ne_Z3.symm F2 (fun p => mem_F2) (P3 (-1) 0 0) 0
    (by rw [inner_P3]; simp [O3]) (by rw [inner_P3]; simp [Y3]) (by rw [inner_P3]; simp [Z3])
    (by rw [inner_P3]; simp [X3])

theorem isFace_F3 : IsFace cornerSimplex F3 :=
  isFace_tri (fun p => by rw [mem_cornerSimplex]; tauto) O3_ne_Z3 O3_ne_X3 X3_ne_Z3.symm O3_ne_Y3
    Y3_ne_Z3.symm X3_ne_Y3 F3 (fun p => mem_F3) (P3 0 (-1) 0) 0
    (by rw [inner_P3]; simp [O3]) (by rw [inner_P3]; simp [Z3]) (by rw [inner_P3]; simp [X3])
    (by rw [inner_P3]; simp [Y3])

theorem isFace_F4 : IsFace cornerSimplex F4 :=
  isFace_tri (fun p => by rw [mem_cornerSimplex]; tauto) X3_ne_Y3 X3_ne_Z3 Y3_ne_Z3
    O3_ne_X3.symm O3_ne_Y3.symm O3_ne_Z3.symm F4 (fun p => mem_F4) (P3 1 1 1) 1
    (by rw [inner_P3]; simp [X3]) (by rw [inner_P3]; simp [Y3]) (by rw [inner_P3]; simp [Z3])
    (by rw [inner_P3]; simp [O3])

theorem frontier_simplex : ∀ x ∈ frontier (convexHull ℝ (cornerSimplex : Set E3)),
    ∃ T, IsFace cornerSimplex T ∧ x ∈ convexHull ℝ (T : Set E3) := by
  intro x hx
  rw [hull_eq] at hx
  have hxK : x ∈ KS := by
    have := hx.1
    rwa [isClosed_KS.closure_eq] at this
  have hxU : x ∉ US := fun h => hx.2 (interior_maximal US_sub isOpen_US h)
  rw [mem_KS] at hxK
  rw [mem_US] at hxU
  have : x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0 ∨ x 0 + x 1 + x 2 = 1 := by
    by_contra h
    push Not at h
    exact hxU ⟨lt_of_le_of_ne hxK.1 (Ne.symm h.1), lt_of_le_of_ne hxK.2.1 (Ne.symm h.2.1),
      lt_of_le_of_ne hxK.2.2.1 (Ne.symm h.2.2.1), lt_of_le_of_ne hxK.2.2.2 h.2.2.2⟩
  rcases this with h | h | h | h
  · refine ⟨F2, isFace_F2, ?_⟩
    have := mem_hull3 O3 Y3 Z3 (a := 1 - x 1 - x 2) (b := x 1) (c := x 2) (by linarith) hxK.2.1
      hxK.2.2.1 (by ring) (F2 : Set E3) (by simp [mem_F2]) (by simp [mem_F2]) (by simp [mem_F2])
    convert this using 1
    apply P3_ext <;> simp [O3, Y3, Z3, h]
  · refine ⟨F3, isFace_F3, ?_⟩
    have := mem_hull3 O3 Z3 X3 (a := 1 - x 0 - x 2) (b := x 2) (c := x 0) (by linarith) hxK.2.2.1
      hxK.1 (by ring) (F3 : Set E3) (by simp [mem_F3]) (by simp [mem_F3]) (by simp [mem_F3])
    convert this using 1
    apply P3_ext <;> simp [O3, X3, Z3, h]
  · refine ⟨F1, isFace_F1, ?_⟩
    have := mem_hull3 O3 X3 Y3 (a := 1 - x 0 - x 1) (b := x 0) (c := x 1) (by linarith) hxK.1
      hxK.2.1 (by ring) (F1 : Set E3) (by simp [mem_F1]) (by simp [mem_F1]) (by simp [mem_F1])
    convert this using 1
    apply P3_ext <;> simp [O3, X3, Y3, h]
  · refine ⟨F4, isFace_F4, ?_⟩
    have := mem_hull3 X3 Y3 Z3 (a := x 0) (b := x 1) (c := x 2) hxK.1 hxK.2.1 hxK.2.2.1 h
      (F4 : Set E3) (by simp [mem_F4]) (by simp [mem_F4]) (by simp [mem_F4])
    convert this using 1
    apply P3_ext <;> simp [X3, Y3, Z3]

theorem simplex_isTriangulatedPolytope : IsTriangulatedPolytope cornerSimplex :=
  ⟨extreme_simplex, interior_simplex, frontier_simplex⟩

/-- Proves `w ∈ {a, b, c} ↔ w = a' ∨ w = b' ∨ w = c'` for a permutation, syntactically. -/
macro "perm_tac" : tactic =>
  `(tactic| (simp only [Finset.mem_insert, Finset.mem_singleton]; (try (constructor <;> rintro (h | h | h) <;> simp only [h, eq_self_iff_true, true_or, or_true])); done))

theorem eq_F1_of {T : Finset E3} (h : ∀ w, w ∈ T ↔ w = O3 ∨ w = X3 ∨ w = Y3) : T = F1 := by
  ext w; rw [h, mem_F1]
theorem eq_F2_of {T : Finset E3} (h : ∀ w, w ∈ T ↔ w = O3 ∨ w = Y3 ∨ w = Z3) : T = F2 := by
  ext w; rw [h, mem_F2]
theorem eq_F3_of {T : Finset E3} (h : ∀ w, w ∈ T ↔ w = O3 ∨ w = Z3 ∨ w = X3) : T = F3 := by
  ext w; rw [h, mem_F3]
theorem eq_F4_of {T : Finset E3} (h : ∀ w, w ∈ T ↔ w = X3 ∨ w = Y3 ∨ w = Z3) : T = F4 := by
  ext w; rw [h, mem_F4]

open Classical in
/-- The faces of the corner simplex are the four triangles. -/
theorem faces_simplex : faces cornerSimplex = {F1, F2, F3, F4} := by
  ext T
  simp only [faces, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hTS, hF⟩
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hF.2.1
    have hx := mem_cornerSimplex.mp (hTS (show x ∈ ({x, y, z} : Finset E3) by simp))
    have hy := mem_cornerSimplex.mp (hTS (show y ∈ ({x, y, z} : Finset E3) by simp))
    have hz := mem_cornerSimplex.mp (hTS (show z ∈ ({x, y, z} : Finset E3) by simp))
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl | rfl
    all_goals first
      | (simp only [ne_eq, not_true_eq_false] at hxy; done)
      | (simp only [ne_eq, not_true_eq_false] at hxz; done)
      | (simp only [ne_eq, not_true_eq_false] at hyz; done)
      | skip
    all_goals clear hxy hxz hyz hTS hF
    all_goals first
      | (refine Or.inl (eq_F1_of fun w => ?_); perm_tac)
      | (refine Or.inr (Or.inl (eq_F2_of fun w => ?_)); perm_tac)
      | (refine Or.inr (Or.inr (Or.inl (eq_F3_of fun w => ?_))); perm_tac)
      | (refine Or.inr (Or.inr (Or.inr (eq_F4_of fun w => ?_))); perm_tac)
  · intro hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl
    · exact ⟨isFace_F1.1, isFace_F1⟩
    · exact ⟨isFace_F2.1, isFace_F2⟩
    · exact ⟨isFace_F3.1, isFace_F3⟩
    · exact ⟨isFace_F4.1, isFace_F4⟩

/-! ## The net -/

/-- The apex height of the equilateral face in the net: `2 c² - 2 c = 1`. -/
@[expose] noncomputable def cN : ℝ := (1 + Real.sqrt 3) / 2

theorem cN_eq : 2 * cN ^ 2 - 2 * cN = 1 := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  unfold cN
  linear_combination (1 / 2) * h3

theorem cN_ge : 1 ≤ 2 * cN := by
  unfold cN
  have := Real.sqrt_nonneg 3
  linarith

/-- Layout of `OXY` (`z = 0`). -/
@[expose] noncomputable def ψ1 (p : E3) : E2 := P2 (p 0) (p 1)
/-- Layout of `OYZ` (`x = 0`). -/
@[expose] noncomputable def ψ2 (p : E3) : E2 := P2 (-p 2) (p 1)
/-- Layout of `OZX` (`y = 0`). -/
@[expose] noncomputable def ψ3 (p : E3) : E2 := P2 (-p 2) (-p 0)
/-- Layout of `XYZ` (`x + y + z = 1`). -/
@[expose] noncomputable def ψ4 (p : E3) : E2 := P2 (p 0 + cN * p 2) (p 1 + cN * p 2)

open Classical in
/-- The net of the corner simplex. -/
@[expose] noncomputable def netMap (T : Finset E3) : E3 → E2 :=
  if T = F1 then ψ1 else if T = F2 then ψ2 else if T = F3 then ψ3 else ψ4

theorem finset_ne {A B : Finset E3} {p : E3} (h : p ∈ A) (h' : p ∉ B) : A ≠ B := by
  rintro rfl; exact h' h

theorem Z3_notMem_F1 : Z3 ∉ F1 := by
  rw [mem_F1]; push Not; exact ⟨O3_ne_Z3.symm, X3_ne_Z3.symm, Y3_ne_Z3.symm⟩
theorem X3_notMem_F2 : X3 ∉ F2 := by
  rw [mem_F2]; push Not; exact ⟨O3_ne_X3.symm, X3_ne_Y3, X3_ne_Z3⟩
theorem Y3_notMem_F3 : Y3 ∉ F3 := by
  rw [mem_F3]; push Not; exact ⟨O3_ne_Y3.symm, Y3_ne_Z3, X3_ne_Y3.symm⟩

theorem F2_ne_F1 : F2 ≠ F1 := finset_ne (mem_F2.mpr (Or.inr (Or.inr rfl))) Z3_notMem_F1
theorem F3_ne_F1 : F3 ≠ F1 := finset_ne (mem_F3.mpr (Or.inr (Or.inl rfl))) Z3_notMem_F1
theorem F3_ne_F2 : F3 ≠ F2 := finset_ne (mem_F3.mpr (Or.inr (Or.inr rfl))) X3_notMem_F2
theorem F4_ne_F1 : F4 ≠ F1 := finset_ne (mem_F4.mpr (Or.inr (Or.inr rfl))) Z3_notMem_F1
theorem F4_ne_F2 : F4 ≠ F2 := finset_ne (mem_F4.mpr (Or.inl rfl)) X3_notMem_F2
theorem F4_ne_F3 : F4 ≠ F3 := finset_ne (mem_F4.mpr (Or.inr (Or.inl rfl))) Y3_notMem_F3

theorem netMap_F1 : netMap F1 = ψ1 := by simp [netMap]
theorem netMap_F2 : netMap F2 = ψ2 := by simp [netMap, F2_ne_F1]
theorem netMap_F3 : netMap F3 = ψ3 := by simp [netMap, F3_ne_F1, F3_ne_F2]
theorem netMap_F4 : netMap F4 = ψ4 := by simp [netMap, F4_ne_F1, F4_ne_F2, F4_ne_F3]

theorem iso1 {p q : E3} (hp : p 2 = 0) (hq : q 2 = 0) : dist (ψ1 p) (ψ1 q) = dist p q := by
  apply dist_eq_of_sq dist_nonneg dist_nonneg
  rw [dist_sq_E2, dist_sq_E3]
  simp only [ψ1, P2_0, P2_1, hp, hq]
  ring

theorem iso2 {p q : E3} (hp : p 0 = 0) (hq : q 0 = 0) : dist (ψ2 p) (ψ2 q) = dist p q := by
  apply dist_eq_of_sq dist_nonneg dist_nonneg
  rw [dist_sq_E2, dist_sq_E3]
  simp only [ψ2, P2_0, P2_1, hp, hq]
  ring

theorem iso3 {p q : E3} (hp : p 1 = 0) (hq : q 1 = 0) : dist (ψ3 p) (ψ3 q) = dist p q := by
  apply dist_eq_of_sq dist_nonneg dist_nonneg
  rw [dist_sq_E2, dist_sq_E3]
  simp only [ψ3, P2_0, P2_1, hp, hq]
  ring

theorem iso4 {p q : E3} (hp : p 0 + p 1 + p 2 = 1) (hq : q 0 + q 1 + q 2 = 1) :
    dist (ψ4 p) (ψ4 q) = dist p q := by
  apply dist_eq_of_sq dist_nonneg dist_nonneg
  rw [dist_sq_E2, dist_sq_E3]
  simp only [ψ4, P2_0, P2_1]
  linear_combination (p 2 - q 2) ^ 2 * cN_eq + 2 * cN * (p 2 - q 2) * (hp - hq)

theorem on_F1 : ∀ p ∈ F1, p 2 = 0 := by
  intro p hp; rw [mem_F1] at hp; rcases hp with rfl | rfl | rfl <;> simp [O3, X3, Y3]
theorem on_F2 : ∀ p ∈ F2, p 0 = 0 := by
  intro p hp; rw [mem_F2] at hp; rcases hp with rfl | rfl | rfl <;> simp [O3, Y3, Z3]
theorem on_F3 : ∀ p ∈ F3, p 1 = 0 := by
  intro p hp; rw [mem_F3] at hp; rcases hp with rfl | rfl | rfl <;> simp [O3, Z3, X3]
theorem on_F4 : ∀ p ∈ F4, p 0 + p 1 + p 2 = 1 := by
  intro p hp; rw [mem_F4] at hp; rcases hp with rfl | rfl | rfl <;> simp [X3, Y3, Z3]

theorem net_dev : IsDevelopment (faces cornerSimplex) netMap := by
  rw [faces_simplex]
  intro T hT p hp q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · rw [netMap_F1]; exact iso1 (on_F1 p hp) (on_F1 q hq)
  · rw [netMap_F2]; exact iso2 (on_F2 p hp) (on_F2 q hq)
  · rw [netMap_F3]; exact iso3 (on_F3 p hp) (on_F3 q hq)
  · rw [netMap_F4]; exact iso4 (on_F4 p hp) (on_F4 q hq)

theorem hingedSymm {φ : Finset E3 → E3 → E2} {A B : Finset E3} (h : Hinged φ A B) :
    Hinged φ B A := by
  obtain ⟨p, q, hpq, h1, h2, h3, h4, e1, e2⟩ := h
  exact ⟨p, q, hpq, h3, h4, h1, h2, e1.symm, e2.symm⟩

theorem hinged12 : Hinged netMap F1 F2 :=
  ⟨O3, Y3, O3_ne_Y3, mem_F1.mpr (Or.inl rfl), mem_F1.mpr (Or.inr (Or.inr rfl)),
    mem_F2.mpr (Or.inl rfl), mem_F2.mpr (Or.inr (Or.inl rfl)),
    by rw [netMap_F1, netMap_F2]; simp [ψ1, ψ2, O3], by rw [netMap_F1, netMap_F2]; simp [ψ1, ψ2, Y3]⟩

theorem hinged23 : Hinged netMap F2 F3 :=
  ⟨O3, Z3, O3_ne_Z3, mem_F2.mpr (Or.inl rfl), mem_F2.mpr (Or.inr (Or.inr rfl)),
    mem_F3.mpr (Or.inl rfl), mem_F3.mpr (Or.inr (Or.inl rfl)),
    by rw [netMap_F2, netMap_F3]; simp [ψ2, ψ3, O3], by rw [netMap_F2, netMap_F3]; simp [ψ2, ψ3, Z3]⟩

theorem hinged14 : Hinged netMap F1 F4 :=
  ⟨X3, Y3, X3_ne_Y3, mem_F1.mpr (Or.inr (Or.inl rfl)), mem_F1.mpr (Or.inr (Or.inr rfl)),
    mem_F4.mpr (Or.inl rfl), mem_F4.mpr (Or.inr (Or.inl rfl)),
    by rw [netMap_F1, netMap_F4]; simp [ψ1, ψ4, X3], by rw [netMap_F1, netMap_F4]; simp [ψ1, ψ4, Y3]⟩

open Classical in
theorem net_conn : IsConnected (faces cornerSimplex) netMap := by
  rw [faces_simplex]
  have m1 : F1 ∈ ({F1, F2, F3, F4} : Finset (Finset E3)) := by simp
  have m2 : F2 ∈ ({F1, F2, F3, F4} : Finset (Finset E3)) := by simp
  have m3 : F3 ∈ ({F1, F2, F3, F4} : Finset (Finset E3)) := by simp
  have m4 : F4 ∈ ({F1, F2, F3, F4} : Finset (Finset E3)) := by simp
  have hall : ∀ T ∈ ({F1, F2, F3, F4} : Finset (Finset E3)),
      Relation.ReflTransGen (fun A B => A ∈ ({F1, F2, F3, F4} : Finset (Finset E3)) ∧
        B ∈ ({F1, F2, F3, F4} : Finset (Finset E3)) ∧ Hinged netMap A B) F1 T := by
    intro T hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl
    · exact .refl
    · exact .single ⟨m1, m2, hinged12⟩
    · exact (Relation.ReflTransGen.single ⟨m1, m2, hinged12⟩).tail ⟨m2, m3, hinged23⟩
    · exact .single ⟨m1, m4, hinged14⟩
  intro T hT T' hT'
  exact (rtg_symm (fun A B h => ⟨h.2.1, h.1, hingedSymm h.2.2⟩) (hall T hT)).trans (hall T' hT')

theorem convex_le (a b c : ℝ) : Convex ℝ {p : E2 | a * p 0 + b * p 1 ≤ c} := by
  intro x hx y hy u v hu hv huv
  simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
  have hc : u * c + v * c = c := by rw [← add_mul, huv, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx hu, mul_le_mul_of_nonneg_left hy hv]

theorem convex_ge (a b c : ℝ) : Convex ℝ {p : E2 | c ≤ a * p 0 + b * p 1} := by
  intro x hx y hy u v hu hv huv
  simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
  have hc : u * c + v * c = c := by rw [← add_mul, huv, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx hu, mul_le_mul_of_nonneg_left hy hv]

theorem tile_le {T : Finset E3} {ψ : E3 → E2} (hψ : netMap T = ψ) (a b c : ℝ)
    (h : ∀ p ∈ T, a * ψ p 0 + b * ψ p 1 ≤ c) : tile netMap T ⊆ {p | a * p 0 + b * p 1 ≤ c} := by
  rw [tile, hψ]
  exact convexHull_min (by rintro _ ⟨p, hp, rfl⟩; exact h p hp) (convex_le a b c)

theorem tile_ge {T : Finset E3} {ψ : E3 → E2} (hψ : netMap T = ψ) (a b c : ℝ)
    (h : ∀ p ∈ T, c ≤ a * ψ p 0 + b * ψ p 1) : tile netMap T ⊆ {p | c ≤ a * p 0 + b * p 1} := by
  rw [tile, hψ]
  exact convexHull_min (by rintro _ ⟨p, hp, rfl⟩; exact h p hp) (convex_ge a b c)

/-- Sets on the two sides of a line have disjoint interiors. -/
theorem interiors_disjoint {A B : Set E2} (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0)
    (hA : A ⊆ {p | a * p 0 + b * p 1 ≤ c}) (hB : B ⊆ {p | c ≤ a * p 0 + b * p 1}) :
    ¬ (interior A ∩ interior B).Nonempty := by
  rintro ⟨z, hz⟩
  rw [← interior_inter, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz
  obtain ⟨ε, hε, hball⟩ := hz
  have hline : ∀ p ∈ A ∩ B, a * p 0 + b * p 1 = c := fun p hp =>
    le_antisymm (hA hp.1) (hB hp.2)
  have hz0 := hline z (hball (Metric.mem_ball_self hε))
  rcases hab with ha | hb
  · have hd : dist (P2 (z 0 + ε / 2) (z 1)) z = ε / 2 := by
      apply dist_eq_of_sq dist_nonneg (by positivity)
      rw [dist_sq_E2]; simp only [P2_0, P2_1]; ring
    have h1 := hline _ (hball (by rw [Metric.mem_ball, hd]; linarith))
    simp only [P2_0, P2_1] at h1
    have h2 : a * (ε / 2) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h | h
    · exact ha h
    · linarith
  · have hd : dist (P2 (z 0) (z 1 + ε / 2)) z = ε / 2 := by
      apply dist_eq_of_sq dist_nonneg (by positivity)
      rw [dist_sq_E2]; simp only [P2_0, P2_1]; ring
    have h1 := hline _ (hball (by rw [Metric.mem_ball, hd]; linarith))
    simp only [P2_0, P2_1] at h1
    have h2 : b * (ε / 2) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h | h
    · exact hb h
    · linarith

theorem sep {T T' : Finset E3} (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0)
    (h1 : tile netMap T ⊆ {p | a * p 0 + b * p 1 ≤ c})
    (h2 : tile netMap T' ⊆ {p | c ≤ a * p 0 + b * p 1}) :
    ¬ (interior (tile netMap T) ∩ interior (tile netMap T')).Nonempty ∧
      ¬ (interior (tile netMap T') ∩ interior (tile netMap T)).Nonempty :=
  ⟨interiors_disjoint a b c hab h1 h2, by
    rw [Set.inter_comm]; exact interiors_disjoint a b c hab h1 h2⟩

theorem net_noOverlap : ¬ Overlaps (faces cornerSimplex) netMap := by
  have v1 : ∀ p ∈ F1, ψ1 p = P2 0 0 ∨ ψ1 p = P2 1 0 ∨ ψ1 p = P2 0 1 := by
    intro p hp; rw [mem_F1] at hp; rcases hp with rfl | rfl | rfl <;> simp [ψ1, O3, X3, Y3]
  have v2 : ∀ p ∈ F2, ψ2 p = P2 0 0 ∨ ψ2 p = P2 0 1 ∨ ψ2 p = P2 (-1) 0 := by
    intro p hp; rw [mem_F2] at hp; rcases hp with rfl | rfl | rfl <;> simp [ψ2, O3, Y3, Z3]
  have v3 : ∀ p ∈ F3, ψ3 p = P2 0 0 ∨ ψ3 p = P2 (-1) 0 ∨ ψ3 p = P2 0 (-1) := by
    intro p hp; rw [mem_F3] at hp; rcases hp with rfl | rfl | rfl <;> simp [ψ3, O3, Z3, X3]
  have v4 : ∀ p ∈ F4, ψ4 p = P2 1 0 ∨ ψ4 p = P2 0 1 ∨ ψ4 p = P2 cN cN := by
    intro p hp; rw [mem_F4] at hp; rcases hp with rfl | rfl | rfl <;> simp [ψ4, X3, Y3, Z3]
  have s12 := sep (T := F2) (T' := F1) 1 0 0 (Or.inl one_ne_zero)
    (tile_le netMap_F2 _ _ _ fun p hp => by
      rcases v2 p hp with h | h | h <;> rw [h] <;> simp)
    (tile_ge netMap_F1 _ _ _ fun p hp => by
      rcases v1 p hp with h | h | h <;> rw [h] <;> simp)
  have s13 := sep (T := F3) (T' := F1) 1 1 0 (Or.inl one_ne_zero)
    (tile_le netMap_F3 _ _ _ fun p hp => by
      rcases v3 p hp with h | h | h <;> rw [h] <;> simp)
    (tile_ge netMap_F1 _ _ _ fun p hp => by
      rcases v1 p hp with h | h | h <;> rw [h] <;> simp)
  have s23 := sep (T := F3) (T' := F2) 0 1 0 (Or.inr one_ne_zero)
    (tile_le netMap_F3 _ _ _ fun p hp => by
      rcases v3 p hp with h | h | h <;> rw [h] <;> simp)
    (tile_ge netMap_F2 _ _ _ fun p hp => by
      rcases v2 p hp with h | h | h <;> rw [h] <;> simp)
  have hE := tile_ge netMap_F4 1 1 1 fun p hp => by
      rcases v4 p hp with h | h | h <;> rw [h] <;> simp; linarith [cN_ge]
  have s14 := sep (T := F1) (T' := F4) 1 1 1 (Or.inl one_ne_zero)
    (tile_le netMap_F1 _ _ _ fun p hp => by
      rcases v1 p hp with h | h | h <;> rw [h] <;> simp) hE
  have s24 := sep (T := F2) (T' := F4) 1 1 1 (Or.inl one_ne_zero)
    (tile_le netMap_F2 _ _ _ fun p hp => by
      rcases v2 p hp with h | h | h <;> rw [h] <;> simp) hE
  have s34 := sep (T := F3) (T' := F4) 1 1 1 (Or.inl one_ne_zero)
    (tile_le netMap_F3 _ _ _ fun p hp => by
      rcases v3 p hp with h | h | h <;> rw [h] <;> simp) hE
  rintro ⟨T, hT, T', hT', hne, hI⟩
  rw [faces_simplex] at hT hT'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hT hT'
  rcases hT with rfl | rfl | rfl | rfl <;> rcases hT' with rfl | rfl | rfl | rfl
  · exact hne rfl
  · exact s12.2 hI
  · exact s13.2 hI
  · exact s14.1 hI
  · exact s12.1 hI
  · exact hne rfl
  · exact s23.2 hI
  · exact s24.1 hI
  · exact s13.1 hI
  · exact s23.1 hI
  · exact hne rfl
  · exact s34.1 hI
  · exact s14.2 hI
  · exact s24.2 hI
  · exact s34.2 hI
  · exact hne rfl

/-- **Sanity check** (restatement of `exists_polytope_with_net` of `Challenge.lean`): the corner
simplex is a triangulated polytope with a net. -/
theorem red_exists_polytope_with_net :
    ∃ S : Finset E3, IsTriangulatedPolytope S ∧ ∃ φ, IsNet (faces S) φ :=
  ⟨cornerSimplex, simplex_isTriangulatedPolytope, netMap, net_dev, net_conn, net_noOverlap⟩

end Reduction
end FlatDurer
