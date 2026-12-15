module

public import FlatDurer.Geometry.Faces

public section

/-!
# Geometry: the solid between the lower and the upper cells

Lifting the template covering to the four cells, every point strictly inside all listed face
planes and over the open unit square lies in the hull, hence in its interior.
-/

namespace FlatDurer

open Classical

theorem cellIndex_lt' : ∀ k < 4, ∀ t < 71, cellIndex k t < 276 := by decide +kernel

theorem cellIndex_lt {k t : ℕ} (hk : k < 4) (ht : t < 71) : cellIndex k t < 276 :=
  cellIndex_lt' k hk t ht

theorem solidRow_cell {k t : ℕ} (hk : k < 4) (ht : t < 71) :
    solidRow (cellIndex k t) = cellRow k (templateRow t) := by
  have h := List.all_eq_true.1 cellRow_check k (List.mem_range.2 hk)
  have h2 := List.all_eq_true.1 h t (List.mem_range.2 ht)
  simpa using h2

theorem templateFace_lt {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) :
    f.1 < 71 ∧ f.2.1 < 71 ∧ f.2.2 < 71 := by
  have h := List.all_eq_true.1 templateFaces_lt f hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Horizontal position (first coordinate) of the template point `(X, Y)` placed in cell `k`. -/
@[expose] noncomputable def hor0 (k : ℕ) (X Y : ℝ) : ℝ :=
  match k with
  | 0 => X / 2 ^ 168
  | 1 => (2 ^ 168 - Y) / 2 ^ 168
  | 2 => (2 ^ 168 - X) / 2 ^ 168
  | _ => Y / 2 ^ 168

/-- Horizontal position (second coordinate) of the template point `(X, Y)` placed in cell `k`. -/
@[expose] noncomputable def hor1 (k : ℕ) (X Y : ℝ) : ℝ :=
  match k with
  | 0 => Y / 2 ^ 168
  | 1 => (2 ^ 168 - X) / 2 ^ 168
  | 2 => Y / 2 ^ 168
  | _ => (2 ^ 168 - X) / 2 ^ 168

theorem n168 : ((0x1000000000000000000000000000000000000000000 : ℤ) : ℝ) = 2 ^ 168 := by norm_num

theorem row_hor {k t : ℕ} (hk : k < 4) (ht : t < 71) :
    ((solidRow (cellIndex k t)).1 : ℝ) / 2 ^ 168 = hor0 k (PX t) (PY t) ∧
    ((solidRow (cellIndex k t)).2.1 : ℝ) / 2 ^ 168 = hor1 k (PX t) (PY t) := by
  rw [solidRow_cell hk ht]
  interval_cases k <;> simp [cellRow, hor0, hor1, PX, PY] <;> norm_num

theorem hor_affine (k : ℕ) (hk : k < 4) {α β γ a1 a2 b1 b2 c1 c2 : ℝ} (h : α + β + γ = 1) :
    hor0 k (α * a1 + β * b1 + γ * c1) (α * a2 + β * b2 + γ * c2) =
      α * hor0 k a1 a2 + β * hor0 k b1 b2 + γ * hor0 k c1 c2 ∧
    hor1 k (α * a1 + β * b1 + γ * c1) (α * a2 + β * b2 + γ * c2) =
      α * hor1 k a1 a2 + β * hor1 k b1 b2 + γ * hor1 k c1 c2 := by
  have hγ : γ = 1 - α - β := by linarith
  subst hγ
  interval_cases k <;> simp only [hor0, hor1] <;> constructor <;> field_simp <;> ring

theorem mem_faceSet_cellEntry {s : ℝ} (k : ℕ) (f : ℕ × ℕ × ℕ) :
    solidPoint s (cellIndex k f.1) ∈ faceSet s (cellEntry k f) ∧
    solidPoint s (cellIndex k f.2.1) ∈ faceSet s (cellEntry k f) ∧
    solidPoint s (cellIndex k f.2.2) ∈ faceSet s (cellEntry k f) := by
  rw [faceSet_cellEntry]
  simp [cellFaceSet]

theorem cellEntry_mem {k : ℕ} (hk : k < 4) {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) :
    cellEntry k f ∈ solidFaces :=
  (mem_solidFaces_iff _).2 ⟨k, hk, f, hf, rfl⟩

/-- The point of cell `k`'s face `f` over the template point `(X, Y)`. -/
theorem lift {s : ℝ} (hs : s ≠ 0) {k : ℕ} (hk : k < 4) {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces)
    {X Y : ℝ} (h : InTri f X Y) :
    ∃ Q ∈ convexHull ℝ (squeezed solid e₃ s : Set E3),
      inner ℝ (NF s (cellEntry k f)) Q = cF (cellEntry k f) ∧ Q 0 = hor0 k X Y ∧
        Q 1 = hor1 k X Y := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hs1, hX, hY⟩ := h
  obtain ⟨t1, t2, t3⟩ := templateFace_lt hf
  obtain ⟨m1, m2, m3⟩ := mem_faceSet_cellEntry (s := s) k f
  have he := listed_eq hs (cellEntry k f)
  refine ⟨α • solidPoint s (cellIndex k f.1) + β • solidPoint s (cellIndex k f.2.1) +
    γ • solidPoint s (cellIndex k f.2.2), ?_, ?_, ?_, ?_⟩
  · apply combo3_mem (convex_convexHull ℝ _) _ _ _ hα hβ hγ hs1 <;>
      exact subset_convexHull ℝ _ (Finset.mem_coe.2 (solidPoint_mem (cellIndex_lt hk ‹_›)))
  · rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      he _ m1, he _ m2, he _ m3]
    linear_combination (cF (cellEntry k f)) * hs1
  · have := (hor_affine k hk (a1 := PX f.1) (a2 := PY f.1) (b1 := PX f.2.1) (b2 := PY f.2.1)
      (c1 := PX f.2.2) (c2 := PY f.2.2) hs1).1
    rw [hX, hY, this, ← (row_hor hk t1).1, ← (row_hor hk t2).1, ← (row_hor hk t3).1]
    simp [solidPoint_eq_sqp]
  · have := (hor_affine k hk (a1 := PX f.1) (a2 := PY f.1) (b1 := PX f.2.1) (b2 := PY f.2.1)
      (c1 := PX f.2.2) (c2 := PY f.2.2) hs1).2
    rw [hX, hY, this, ← (row_hor hk t1).2, ← (row_hor hk t2).2, ← (row_hor hk t3).2]
    simp [solidPoint_eq_sqp]

theorem cell_nz_lower {k : ℕ} (hk : k < 2) {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) :
    nZ (cellEntry k f) < 0 := by
  obtain ⟨h0, h1, -, -⟩ := cell_nz
  interval_cases k
  · simpa using List.all_eq_true.1 h0 f hf
  · simpa using List.all_eq_true.1 h1 f hf

theorem cell_nz_upper {k : ℕ} (hk2 : 2 ≤ k) (hk : k < 4) {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) :
    0 < nZ (cellEntry k f) := by
  obtain ⟨-, -, h2, h3⟩ := cell_nz
  interval_cases k
  · simpa using List.all_eq_true.1 h2 f hf
  · simpa using List.all_eq_true.1 h3 f hf

/-- A point of an upper face over every point of the closed unit square. -/
theorem upper_point {s : ℝ} (hs : s ≠ 0) {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) :
    ∃ Q ∈ convexHull ℝ (squeezed solid e₃ s : Set E3), ∃ F ∈ solidFaces, 0 < nZ F ∧
      inner ℝ (NF s F) Q = cF F ∧ Q 0 = x ∧ Q 1 = y := by
  rcases le_total y x with h | h
  · obtain ⟨f, hf, hin⟩ := cov_template (2 ^ 168 * (1 - x)) (2 ^ 168 * y) (by nlinarith)
      (by positivity) (by nlinarith)
    obtain ⟨Q, hQ, h1, h2, h3⟩ := lift hs (k := 2) (by norm_num) hf hin
    refine ⟨Q, hQ, _, cellEntry_mem (by norm_num) hf, cell_nz_upper le_rfl (by norm_num) hf, h1,
      ?_, ?_⟩
    · rw [h2]; simp only [hor0]; field_simp; ring
    · rw [h3]; simp only [hor1]; field_simp
  · obtain ⟨f, hf, hin⟩ := cov_template (2 ^ 168 * (1 - y)) (2 ^ 168 * x) (by nlinarith)
      (by positivity) (by nlinarith)
    obtain ⟨Q, hQ, h1, h2, h3⟩ := lift hs (k := 3) (by norm_num) hf hin
    refine ⟨Q, hQ, _, cellEntry_mem (by norm_num) hf, cell_nz_upper (by norm_num) (by norm_num) hf,
      h1, ?_, ?_⟩
    · rw [h2]; simp only [hor0]; field_simp
    · rw [h3]; simp only [hor1]; field_simp; ring

/-- A point of a lower face over every point of the closed unit square. -/
theorem lower_point {s : ℝ} (hs : s ≠ 0) {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) :
    ∃ Q ∈ convexHull ℝ (squeezed solid e₃ s : Set E3), ∃ F ∈ solidFaces, nZ F < 0 ∧
      inner ℝ (NF s F) Q = cF F ∧ Q 0 = x ∧ Q 1 = y := by
  rcases le_total (x + y) 1 with h | h
  · obtain ⟨f, hf, hin⟩ := cov_template (2 ^ 168 * x) (2 ^ 168 * y) (by positivity)
      (by positivity) (by nlinarith)
    obtain ⟨Q, hQ, h1, h2, h3⟩ := lift hs (k := 0) (by norm_num) hf hin
    refine ⟨Q, hQ, _, cellEntry_mem (by norm_num) hf, cell_nz_lower (by norm_num) hf, h1,
      ?_, ?_⟩
    · rw [h2]; simp only [hor0]; field_simp
    · rw [h3]; simp only [hor1]; field_simp
  · obtain ⟨f, hf, hin⟩ := cov_template (2 ^ 168 * (1 - y)) (2 ^ 168 * (1 - x)) (by nlinarith)
      (by nlinarith) (by nlinarith)
    obtain ⟨Q, hQ, h1, h2, h3⟩ := lift hs (k := 1) (by norm_num) hf hin
    refine ⟨Q, hQ, _, cellEntry_mem (by norm_num) hf, cell_nz_lower (by norm_num) hf, h1,
      ?_, ?_⟩
    · rw [h2]; simp only [hor0]; field_simp; ring
    · rw [h3]; simp only [hor1]; field_simp; ring

theorem inner_NF_eq {s : ℝ} (F : ℕ × ℕ × ℕ) (y : E3) :
    inner ℝ (NF s F) y = (nX F : ℝ) * 2 ^ 168 * y 0 + (nY F : ℝ) * 2 ^ 168 * y 1 +
      (nZ F : ℝ) * 2 ^ 312 / s * y 2 := by
  rw [inner_eq3]
  simp [NF, realN]

/-- Every point strictly inside all face planes, over the open square, is in the hull. -/
theorem fill {s : ℝ} (hs : 0 < s) {y : E3} (h0 : 0 < y 0) (h0' : y 0 < 1) (h1 : 0 < y 1)
    (h1' : y 1 < 1) (hF : ∀ F ∈ solidFaces, inner ℝ (NF s F) y < cF F) :
    y ∈ convexHull ℝ (squeezed solid e₃ s : Set E3) := by
  obtain ⟨Qu, hQu, Fu, hFu, hzu, heu, hu0, hu1⟩ :=
    upper_point hs.ne' h0.le h0'.le h1.le h1'.le
  obtain ⟨Ql, hQl, Fl, hFl, hzl, hel, hl0, hl1⟩ :=
    lower_point hs.ne' h0.le h0'.le h1.le h1'.le
  have hu := hF Fu hFu
  have hl := hF Fl hFl
  rw [← heu, inner_NF_eq, inner_NF_eq, hu0, hu1] at hu
  rw [← hel, inner_NF_eq, inner_NF_eq, hl0, hl1] at hl
  have hzu' : (0 : ℝ) < (nZ Fu : ℝ) * 2 ^ 312 / s := by
    have : (0 : ℝ) < nZ Fu := by exact_mod_cast hzu
    positivity
  have hzl' : (nZ Fl : ℝ) * 2 ^ 312 / s < 0 := by
    have : (nZ Fl : ℝ) < 0 := by exact_mod_cast hzl
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos this (by positivity)) hs
  have hyu : y 2 < Qu 2 := by
    by_contra hc; push Not at hc; nlinarith
  have hyl : Ql 2 < y 2 := by
    by_contra hc; push Not at hc; nlinarith
  have hD : 0 < Qu 2 - Ql 2 := by linarith
  have hmem := convex_convexHull ℝ (squeezed solid e₃ s : Set E3) hQl hQu
    (a := (Qu 2 - y 2) / (Qu 2 - Ql 2)) (b := (y 2 - Ql 2) / (Qu 2 - Ql 2))
    (div_nonneg (by linarith) hD.le) (div_nonneg (by linarith) hD.le)
    (by field_simp; ring)
  convert hmem using 1
  apply ext3
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu0, hl0]
    field_simp; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu1, hl1]
    field_simp; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp; ring

theorem eventually_inner_lt {n x : E3} {c : ℝ} (h : inner ℝ n x < c) :
    ∀ᶠ y in nhds x, inner ℝ n y < c :=
  (isOpen_lt (continuous_const.inner continuous_id) continuous_const).mem_nhds h

theorem eventually_lt_inner {n x : E3} {c : ℝ} (h : c < inner ℝ n x) :
    ∀ᶠ y in nhds x, c < inner ℝ n y :=
  (isOpen_lt continuous_const (continuous_const.inner continuous_id)).mem_nhds h

theorem inner_mk3 (a b c : ℝ) (y : E3) : inner ℝ (mk3 a b c) y = a * y 0 + b * y 1 + c * y 2 := by
  rw [inner_eq3]; simp

/-- Strictly inside every face plane and over the open square: interior point. -/
theorem mem_interior_of_strict {s : ℝ} (hs : 0 < s) {x : E3} (h0 : 0 < x 0) (h0' : x 0 < 1)
    (h1 : 0 < x 1) (h1' : x 1 < 1) (hF : ∀ F ∈ solidFaces, inner ℝ (NF s F) x < cF F) :
    x ∈ interior (convexHull ℝ (squeezed solid e₃ s : Set E3)) := by
  rw [mem_interior_iff_mem_nhds]
  have e0 : ∀ y : E3, y 0 = inner ℝ (mk3 1 0 0) y := fun y => by rw [inner_mk3]; ring
  have e1 : ∀ y : E3, y 1 = inner ℝ (mk3 0 1 0) y := fun y => by rw [inner_mk3]; ring
  have hall : ∀ᶠ y in nhds x, ∀ F ∈ {F | F ∈ solidFaces}, inner ℝ (NF s F) y < cF F :=
    (Filter.eventually_all_finite (List.finite_toSet solidFaces)).2
      (fun F hF' => eventually_inner_lt (hF F hF'))
  rw [e0] at h0 h0'
  rw [e1] at h1 h1'
  filter_upwards [eventually_lt_inner h0, eventually_inner_lt h0', eventually_lt_inner h1,
    eventually_inner_lt h1', hall] with y a0 a0' a1 a1' aF
  rw [← e0] at a0 a0'
  rw [← e1] at a1 a1'
  exact fill hs a0 a0' a1 a1' aF

end FlatDurer
