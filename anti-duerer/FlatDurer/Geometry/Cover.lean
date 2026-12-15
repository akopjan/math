module

public import FlatDurer.Geometry.Checks

public section

/-!
# Geometry: the template faces cover the template triangle

By induction along the stacking order (`template_stacked`): the planar triangles of the faces of
the template cover the triangle `0 ≤ X, 0 ≤ Y, X + Y ≤ 2¹⁶⁸` (table units).
-/

namespace FlatDurer

/-- Plane coordinates of template row `t`, in table units. -/
@[expose] noncomputable def PX (t : ℕ) : ℝ := ((templateRow t).1 : ℝ)
@[expose] noncomputable def PY (t : ℕ) : ℝ := ((templateRow t).2.1 : ℝ)

/-- `(X, Y)` lies in the planar triangle with corners `(a₁, a₂)`, `(b₁, b₂)`, `(c₁, c₂)`. -/
@[expose] def InTri3 (a1 a2 b1 b2 c1 c2 X Y : ℝ) : Prop :=
  ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
    X = α * a1 + β * b1 + γ * c1 ∧ Y = α * a2 + β * b2 + γ * c2

/-- `(X, Y)` lies in the planar triangle of the template triple `f`. -/
@[expose] def InTri (f : ℕ × ℕ × ℕ) (X Y : ℝ) : Prop :=
  InTri3 (PX f.1) (PY f.1) (PX f.2.1) (PY f.2.1) (PX f.2.2) (PY f.2.2) X Y

/-- The faces `fs` cover the template triangle. -/
@[expose] def Cov (fs : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → X + Y ≤ 2 ^ 168 → ∃ f ∈ fs, InTri f X Y

theorem InTri3.rot {a1 a2 b1 b2 c1 c2 X Y : ℝ} (h : InTri3 a1 a2 b1 b2 c1 c2 X Y) :
    InTri3 b1 b2 c1 c2 a1 a2 X Y := by
  obtain ⟨α, β, γ, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨β, γ, α, h2, h3, h1, by linarith, by rw [h5]; ring, by rw [h6]; ring⟩

theorem InTri_of_sameTriangle {f g : ℕ × ℕ × ℕ} (h : sameTriangle f g = true) {X Y : ℝ}
    (hf : InTri f X Y) : InTri g X Y := by
  simp only [sameTriangle, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl
  · exact hf
  · exact hf.rot.rot
  · exact hf.rot

/-- Splitting a triangle at an interior point `t` with unnormalized barycentric coordinates
`l, m, n` (all positive). -/
theorem split_tri {a1 a2 b1 b2 c1 c2 t1 t2 X Y l m n : ℝ} (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (ht1 : (l + m + n) * t1 = l * a1 + m * b1 + n * c1)
    (ht2 : (l + m + n) * t2 = l * a2 + m * b2 + n * c2)
    (h : InTri3 a1 a2 b1 b2 c1 c2 X Y) :
    InTri3 a1 a2 b1 b2 t1 t2 X Y ∨ InTri3 b1 b2 c1 c2 t1 t2 X Y ∨ InTri3 c1 c2 a1 a2 t1 t2 X Y := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hs, hX, hY⟩ := h
  by_cases hA : α / l ≤ β / m ∧ α / l ≤ γ / n
  · -- triangle b c t
    right; left
    obtain ⟨k, hk⟩ : ∃ k, k = α / l := ⟨_, rfl⟩
    have hkl : k * l = α := by rw [hk]; field_simp
    have hk0 : 0 ≤ k := by rw [hk]; positivity
    have e1 : k * m ≤ β := by
      have := hA.1; rw [← hk, le_div_iff₀ hm] at this; exact this
    have e2 : k * n ≤ γ := by
      have := hA.2; rw [← hk, le_div_iff₀ hn] at this; exact this
    refine ⟨β - k * m, γ - k * n, k * (l + m + n), by linarith, by linarith, by positivity,
      by linear_combination hs + hkl, ?_, ?_⟩
    · linear_combination hX - k * ht1 - a1 * hkl
    · linear_combination hY - k * ht2 - a2 * hkl
  by_cases hB : β / m ≤ γ / n
  · -- triangle c a t
    right; right
    have hB' : β / m ≤ α / l := by
      by_contra hc
      push Not at hc
      apply hA
      constructor
      · exact hc.le
      · linarith
    obtain ⟨k, hk⟩ : ∃ k, k = β / m := ⟨_, rfl⟩
    have hkm : k * m = β := by rw [hk]; field_simp
    have hk0 : 0 ≤ k := by rw [hk]; positivity
    have e1 : k * l ≤ α := by
      have := hB'; rw [← hk, le_div_iff₀ hl] at this; exact this
    have e2 : k * n ≤ γ := by
      have := hB; rw [← hk, le_div_iff₀ hn] at this; exact this
    refine ⟨γ - k * n, α - k * l, k * (l + m + n), by linarith, by linarith, by positivity,
      by linear_combination hs + hkm, ?_, ?_⟩
    · linear_combination hX - k * ht1 - b1 * hkm
    · linear_combination hY - k * ht2 - b2 * hkm
  · -- triangle a b t
    left
    push Not at hB
    have hC' : γ / n ≤ α / l := by
      by_contra hc
      push Not at hc
      apply hA
      constructor
      · linarith
      · exact hc.le
    obtain ⟨k, hk⟩ : ∃ k, k = γ / n := ⟨_, rfl⟩
    have hkn : k * n = γ := by rw [hk]; field_simp
    have hk0 : 0 ≤ k := by rw [hk]; positivity
    have e1 : k * l ≤ α := by
      have := hC'; rw [← hk, le_div_iff₀ hl] at this; exact this
    have e2 : k * m ≤ β := by
      have := hB.le; rw [← hk, le_div_iff₀ hm] at this; exact this
    refine ⟨α - k * l, β - k * m, k * (l + m + n), by linarith, by linarith, by positivity,
      by linear_combination hs + hkn, ?_, ?_⟩
    · linear_combination hX - k * ht1 - c1 * hkn
    · linear_combination hY - k * ht2 - c2 * hkn

theorem cov_step {fs : List (ℕ × ℕ × ℕ)} {t : ℕ} {g : ℕ × ℕ × ℕ}
    (h1 : 0 < orient2 (templateRow g.1) (templateRow g.2.1) (templateRow t))
    (h2 : 0 < orient2 (templateRow g.2.1) (templateRow g.2.2) (templateRow t))
    (h3 : 0 < orient2 (templateRow g.2.2) (templateRow g.1) (templateRow t))
    (hc : Cov fs) : Cov (stackStep fs t g) := by
  intro X Y hX hY hXY
  obtain ⟨f, hf, hin⟩ := hc X Y hX hY hXY
  by_cases hs : sameTriangle f g = true
  · have hg := InTri_of_sameTriangle hs hin
    have key := split_tri (l := (orient2 (templateRow g.2.1) (templateRow g.2.2) (templateRow t) : ℝ))
      (m := (orient2 (templateRow g.2.2) (templateRow g.1) (templateRow t) : ℝ))
      (n := (orient2 (templateRow g.1) (templateRow g.2.1) (templateRow t) : ℝ))
      (t1 := PX t) (t2 := PY t) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h1)
      (by simp only [orient2, PX]; push_cast; ring)
      (by simp only [orient2, PY]; push_cast; ring) hg
    simp only [stackStep, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false]
    rcases key with k | k | k
    · exact ⟨_, Or.inr (Or.inl rfl), k⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), k⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), k⟩
  · refine ⟨f, ?_, hin⟩
    simp only [stackStep, List.mem_append, List.mem_filter]
    left
    exact ⟨hf, by simpa using hs⟩

theorem cov_stackFrom : ∀ (gs fs : List (ℕ × ℕ × ℕ)) (t : ℕ), stackValid fs t gs = true →
    Cov fs → Cov (stackFrom fs t gs)
  | [], fs, t, _, hc => by simpa [stackFrom] using hc
  | g :: gs, fs, t, hv, hc => by
    simp only [stackValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, hrest⟩ := hv
    exact cov_stackFrom gs _ _ hrest (cov_step h1 h2 h3 hc)

theorem PX_PY_corners : PX 0 = 0 ∧ PY 0 = 0 ∧ PX 1 = 2 ^ 168 ∧ PY 1 = 0 ∧ PX 2 = 0 ∧
    PY 2 = 2 ^ 168 := by
  obtain ⟨h0, h1, h2⟩ := template_corners
  simp [PX, PY, h0, h1, h2]; norm_num

theorem cov_base : Cov [(0, 1, 2)] := by
  intro X Y hX hY hXY
  obtain ⟨a1, a2, b1, b2, c1, c2⟩ := PX_PY_corners
  refine ⟨(0, 1, 2), List.mem_singleton.2 rfl, ?_⟩
  refine ⟨1 - X / 2 ^ 168 - Y / 2 ^ 168, X / 2 ^ 168, Y / 2 ^ 168, ?_, by positivity,
    by positivity, by ring, ?_, ?_⟩
  · have : X / 2 ^ 168 + Y / 2 ^ 168 ≤ 1 := by
      rw [← add_div, div_le_one (by positivity)]; exact hXY
    linarith
  · simp only [a1, b1, c1]; field_simp; ring
  · simp only [a2, b2, c2]; field_simp; ring

theorem cov_template : Cov templateFaces := by
  obtain ⟨hv, -, -, hall⟩ := template_stacked
  have hc := cov_stackFrom _ _ _ hv cov_base
  intro X Y hX hY hXY
  obtain ⟨f, hf, hin⟩ := hc X Y hX hY hXY
  rw [List.all_eq_true] at hall
  obtain ⟨g, hg, hs⟩ := List.any_eq_true.1 (hall f hf)
  exact ⟨g, hg, InTri_of_sameTriangle hs hin⟩

end FlatDurer
