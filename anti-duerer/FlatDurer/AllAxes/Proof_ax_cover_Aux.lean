module

public import FlatDurer.AllAxes.ConstructionDefs

public section

/-!
# AllAxes, covering (§4.5): generic lemmas

* determinants of three vectors of `E3`: coordinates, Cramer's rule, Hadamard's bound;
* cones `Cone3 a b c` (nonnegative combinations), splitting a cone at an interior ray;
* the stacked-triangulation covering in cone form: if every template triple with positive planar
  orientation has positive determinant in the placement `v`, then the cones of the template faces
  cover the cone of the corner triple (induction along `templateBirth`, cf. `Geometry/Cover.lean`);
* the fan of a rectangle from an interior point.
-/

namespace FlatDurer
namespace AllAxes
namespace AxCover

open Set

theorem det3_eq (a b c : E3) : det3 a b c =
    (a 1 * b 2 - a 2 * b 1) * c 0 + (a 2 * b 0 - a 0 * b 2) * c 1 + (a 0 * b 1 - a 1 * b 0) * c 2 := by
  simp [det3, crossE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  ring

theorem norm_sq_coords (v : E3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp [Fin.sum_univ_three]

theorem abs_coord_le_norm (v : E3) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  have h := norm_sq_coords v
  have hn := norm_nonneg v
  have hi : v i ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [h]; fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  rw [← sq_abs] at hi
  nlinarith [abs_nonneg (v i)]

theorem norm_crossE_le (a b : E3) : ‖crossE a b‖ ≤ ‖a‖ * ‖b‖ := by
  have h1 : ‖crossE a b‖ ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    rw [mul_pow, norm_sq_coords, norm_sq_coords, norm_sq_coords]
    simp only [crossE]
    simp
    nlinarith [sq_nonneg (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)]
  have := norm_nonneg (crossE a b)
  have := mul_nonneg (norm_nonneg a) (norm_nonneg b)
  nlinarith

theorem abs_det3_le (a b c : E3) : |det3 a b c| ≤ ‖a‖ * ‖b‖ * ‖c‖ := by
  unfold det3
  calc |inner ℝ (crossE a b) c| ≤ ‖crossE a b‖ * ‖c‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖a‖ * ‖b‖ * ‖c‖ := mul_le_mul_of_nonneg_right (norm_crossE_le a b) (norm_nonneg c)

theorem cramer (a b c t : E3) :
    det3 a b c • t = det3 b c t • a + det3 c a t • b + det3 a b t • c := by
  ext i
  fin_cases i <;> simp [det3_eq] <;> ring

/-! ## Cones -/

/-- `W` is a nonnegative combination of `a b c`. -/
@[expose] def Cone3 (a b c W : E3) : Prop :=
  ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ W = α • a + β • b + γ • c

theorem Cone3.rot {a b c W : E3} (h : Cone3 a b c W) : Cone3 b c a W := by
  obtain ⟨α, β, γ, h1, h2, h3, h⟩ := h
  exact ⟨β, γ, α, h2, h3, h1, by rw [h]; abel⟩

/-- Splitting a cone at the ray of `t`, where `D t = l a + m b + n c` with `D, l, m, n > 0`. -/
theorem cone_split {a b c t W : E3} {D l m n : ℝ} (hD : 0 < D) (hl : 0 < l) (hm : 0 < m)
    (hn : 0 < n) (ht : D • t = l • a + m • b + n • c) (h : Cone3 a b c W) :
    Cone3 a b t W ∨ Cone3 b c t W ∨ Cone3 c a t W := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hW⟩ := h
  by_cases hA : α / l ≤ β / m ∧ α / l ≤ γ / n
  · right; left
    obtain ⟨k, hk⟩ : ∃ k, k = α / l := ⟨_, rfl⟩
    have hkl : α = k * l := by rw [hk]; field_simp
    have hk0 : 0 ≤ k := by rw [hk]; positivity
    have e1 : k * m ≤ β := by
      have := hA.1; rw [← hk, le_div_iff₀ hm] at this; exact this
    have e2 : k * n ≤ γ := by
      have := hA.2; rw [← hk, le_div_iff₀ hn] at this; exact this
    refine ⟨β - k * m, γ - k * n, k * D, by linarith, by linarith, by positivity, ?_⟩
    rw [hW, mul_smul, ht, hkl]
    module
  by_cases hB : β / m ≤ γ / n
  · right; right
    have hB' : β / m ≤ α / l := by
      by_contra hc
      push Not at hc
      exact hA ⟨hc.le, by linarith⟩
    obtain ⟨k, hk⟩ : ∃ k, k = β / m := ⟨_, rfl⟩
    have hkm : β = k * m := by rw [hk]; field_simp
    have hk0 : 0 ≤ k := by rw [hk]; positivity
    have e1 : k * l ≤ α := by
      have := hB'; rw [← hk, le_div_iff₀ hl] at this; exact this
    have e2 : k * n ≤ γ := by
      have := hB; rw [← hk, le_div_iff₀ hn] at this; exact this
    refine ⟨γ - k * n, α - k * l, k * D, by linarith, by linarith, by positivity, ?_⟩
    rw [hW, mul_smul, ht, hkm]
    module
  · left
    push Not at hB
    have hC' : γ / n ≤ α / l := by
      by_contra hc
      push Not at hc
      exact hA ⟨by linarith, hc.le⟩
    obtain ⟨k, hk⟩ : ∃ k, k = γ / n := ⟨_, rfl⟩
    have hkn : γ = k * n := by rw [hk]; field_simp
    have hk0 : 0 ≤ k := by rw [hk]; positivity
    have e1 : k * l ≤ α := by
      have := hC'; rw [← hk, le_div_iff₀ hl] at this; exact this
    have e2 : k * m ≤ β := by
      have := hB.le; rw [← hk, le_div_iff₀ hm] at this; exact this
    refine ⟨α - k * l, β - k * m, k * D, by linarith, by linarith, by positivity, ?_⟩
    rw [hW, mul_smul, ht, hkn]
    module

/-! ## Stacked covering in cone form -/

theorem orient2_rot (a b c : ℤ × ℤ × ℤ) : orient2 b c a = orient2 a b c := by
  unfold orient2; ring

/-- The cone of the template triple `f` in the placement `v`. -/
@[expose] def ConeF (v : ℕ → E3) (f : ℕ × ℕ × ℕ) (W : E3) : Prop :=
  Cone3 (v f.1) (v f.2.1) (v f.2.2) W

/-- Positive planar orientation of the template triple `f`. -/
@[expose] def PosF (f : ℕ × ℕ × ℕ) : Prop :=
  0 < orient2 (templateRow f.1) (templateRow f.2.1) (templateRow f.2.2)

theorem same_cases {f g : ℕ × ℕ × ℕ} (h : sameTriangle f g = true) :
    f = g ∨ f = (g.2.1, g.2.2, g.1) ∨ f = (g.2.2, g.1, g.2.1) := by
  simp only [sameTriangle, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem coneF_of_same {v : ℕ → E3} {f g : ℕ × ℕ × ℕ} (h : sameTriangle f g = true) {W : E3}
    (hf : ConeF v f W) : ConeF v g W := by
  rcases same_cases h with rfl | rfl | rfl
  · exact hf
  · exact hf.rot.rot
  · exact hf.rot

theorem posF_of_same {f g : ℕ × ℕ × ℕ} (h : sameTriangle f g = true) (hf : PosF f) : PosF g := by
  unfold PosF at *
  rcases same_cases h with rfl | rfl | rfl
  · exact hf
  · simp only at hf; rw [orient2_rot] at hf; exact hf
  · simp only at hf; rw [← orient2_rot] at hf; exact hf

/-- Invariant of the stacking induction. -/
@[expose] def CovInv (v : ℕ → E3) (fs : List (ℕ × ℕ × ℕ)) : Prop :=
  (∀ f ∈ fs, PosF f) ∧ ∀ W, Cone3 (v 0) (v 1) (v 2) W → ∃ f ∈ fs, ConeF v f W

theorem covInv_step {v : ℕ → E3}
    (hpos : ∀ a b c, 0 < orient2 (templateRow a) (templateRow b) (templateRow c) →
      0 < det3 (v a) (v b) (v c))
    {fs : List (ℕ × ℕ × ℕ)} {t : ℕ} {g : ℕ × ℕ × ℕ}
    (hg : fs.any (fun f => sameTriangle f g) = true)
    (h1 : 0 < orient2 (templateRow g.1) (templateRow g.2.1) (templateRow t))
    (h2 : 0 < orient2 (templateRow g.2.1) (templateRow g.2.2) (templateRow t))
    (h3 : 0 < orient2 (templateRow g.2.2) (templateRow g.1) (templateRow t))
    (hI : CovInv v fs) : CovInv v (stackStep fs t g) := by
  obtain ⟨hP, hC⟩ := hI
  obtain ⟨f₀, hf₀, hs₀⟩ := List.any_eq_true.1 hg
  have hPg : PosF g := posF_of_same hs₀ (hP f₀ hf₀)
  have hD := hpos _ _ _ hPg
  have hl := hpos _ _ _ h2
  have hm := hpos _ _ _ h3
  have hn := hpos _ _ _ h1
  refine ⟨?_, ?_⟩
  · intro f hf
    simp only [stackStep, List.mem_append, List.mem_filter, List.mem_cons, List.mem_nil_iff,
      or_false] at hf
    rcases hf with ⟨hf, -⟩ | rfl | rfl | rfl
    · exact hP f hf
    · exact h1
    · exact h2
    · exact h3
  · intro W hW
    obtain ⟨f, hf, hin⟩ := hC W hW
    by_cases hs : sameTriangle f g = true
    · have hg' := coneF_of_same hs hin
      have key := cone_split hD hl hm hn (cramer _ _ _ _) hg'
      simp only [stackStep, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false]
      rcases key with k | k | k
      · exact ⟨_, Or.inr (Or.inl rfl), k⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), k⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), k⟩
    · refine ⟨f, ?_, hin⟩
      simp only [stackStep, List.mem_append, List.mem_filter]
      left
      exact ⟨hf, by simpa using hs⟩

theorem covInv_stackFrom {v : ℕ → E3}
    (hpos : ∀ a b c, 0 < orient2 (templateRow a) (templateRow b) (templateRow c) →
      0 < det3 (v a) (v b) (v c)) :
    ∀ (gs fs : List (ℕ × ℕ × ℕ)) (t : ℕ), stackValid fs t gs = true →
      CovInv v fs → CovInv v (stackFrom fs t gs)
  | [], fs, t, _, hc => by simpa [stackFrom] using hc
  | g :: gs, fs, t, hv, hc => by
    simp only [stackValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, hrest⟩ := hv
    exact covInv_stackFrom hpos gs _ _ hrest (covInv_step hpos h0 h1 h2 h3 hc)

theorem orient_corners :
    0 < orient2 (templateRow 0) (templateRow 1) (templateRow 2) := by
  decide +kernel

/-- The template faces' cones cover the cone of the corner triple. -/
theorem cone_cover {v : ℕ → E3}
    (hpos : ∀ a b c, 0 < orient2 (templateRow a) (templateRow b) (templateRow c) →
      0 < det3 (v a) (v b) (v c))
    (W : E3) (hW : Cone3 (v 0) (v 1) (v 2) W) : ∃ f ∈ templateFaces, ConeF v f W := by
  obtain ⟨hv, -, -, hall⟩ := template_stacked
  have hbase : CovInv v [(0, 1, 2)] := by
    refine ⟨?_, ?_⟩
    · intro f hf
      rw [List.mem_singleton] at hf
      subst hf
      exact orient_corners
    · intro W hW
      exact ⟨(0, 1, 2), List.mem_singleton.2 rfl, hW⟩
  have hc := covInv_stackFrom hpos _ _ _ hv hbase
  obtain ⟨f, hf, hin⟩ := hc.2 W hW
  rw [List.all_eq_true] at hall
  obtain ⟨g, hg, hs⟩ := List.any_eq_true.1 (hall f hf)
  exact ⟨g, hg, coneF_of_same hs hin⟩

/-! ## The fan of a square from an interior point -/

/-- `(X, Y)` is a convex combination of `(px, py)`, `(ax, ay)`, `(bx, by')`. -/
@[expose] def Tri2 (px py ax ay bx by' X Y : ℝ) : Prop :=
  ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
    X = α * px + β * ax + γ * bx ∧ Y = α * py + β * ay + γ * by'

/-- Twice the signed area. -/
@[expose] def or2 (px py ax ay bx by' : ℝ) : ℝ := (ax - px) * (by' - py) - (ay - py) * (bx - px)

theorem tri_of_signs {px py ax ay bx by' X Y : ℝ}
    (hD : 0 < or2 px py ax ay bx by') (he : 0 ≤ or2 ax ay bx by' X Y)
    (hA : 0 ≤ or2 px py ax ay X Y) (hB : or2 px py bx by' X Y ≤ 0) :
    Tri2 px py ax ay bx by' X Y := by
  set D := or2 px py ax ay bx by' with hDdef
  refine ⟨or2 ax ay bx by' X Y / D, -or2 px py bx by' X Y / D, or2 px py ax ay X Y / D,
    by positivity, div_nonneg (by linarith) hD.le, by positivity, ?_, ?_, ?_⟩
  · field_simp
    simp only [hDdef, or2]; ring
  · field_simp
    simp only [hDdef, or2]; ring
  · field_simp
    simp only [hDdef, or2]; ring

/-- The four triangles from an interior point `P = (x₀ + u h, y₀ + v h)` to the edges of the
square `[x₀, x₀ + h] × [y₀, y₀ + h]` cover it. -/
theorem square_fan {x0 y0 h u v X Y : ℝ} (hh : 0 < h) (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v)
    (hv1 : v < 1) (hX : x0 ≤ X) (hX1 : X ≤ x0 + h) (hY : y0 ≤ Y) (hY1 : Y ≤ y0 + h) :
    Tri2 (x0 + u * h) (y0 + v * h) x0 y0 (x0 + h) y0 X Y ∨
    Tri2 (x0 + u * h) (y0 + v * h) (x0 + h) y0 (x0 + h) (y0 + h) X Y ∨
    Tri2 (x0 + u * h) (y0 + v * h) (x0 + h) (y0 + h) x0 (y0 + h) X Y ∨
    Tri2 (x0 + u * h) (y0 + v * h) x0 (y0 + h) x0 y0 X Y := by
  set px := x0 + u * h
  set py := y0 + v * h
  set s0 := or2 px py x0 y0 X Y with hs0
  set s1 := or2 px py (x0 + h) y0 X Y with hs1
  set s2 := or2 px py (x0 + h) (y0 + h) X Y with hs2
  set s3 := or2 px py x0 (y0 + h) X Y with hs3
  have hsum : (1 - u) * (1 - v) * s0 + u * (1 - v) * s1 + u * v * s2 + (1 - u) * v * s3 = 0 := by
    simp only [hs0, hs1, hs2, hs3, or2, px, py]; ring
  have b0 : 0 < (1 - u) * (1 - v) := mul_pos (by linarith) (by linarith)
  have b1 : 0 < u * (1 - v) := mul_pos hu (by linarith)
  have b2 : 0 < u * v := mul_pos hu hv
  have b3 : 0 < (1 - u) * v := mul_pos (by linarith) hv
  have D0 : 0 < or2 px py x0 y0 (x0 + h) y0 := by
    simp only [or2, px, py]; nlinarith [mul_pos hv hh, mul_pos hh hh]
  have D1 : 0 < or2 px py (x0 + h) y0 (x0 + h) (y0 + h) := by
    simp only [or2, px, py]; nlinarith [mul_pos hh hh]
  have D2 : 0 < or2 px py (x0 + h) (y0 + h) x0 (y0 + h) := by
    simp only [or2, px, py]; nlinarith [mul_pos hh hh]
  have D3 : 0 < or2 px py x0 (y0 + h) x0 y0 := by
    simp only [or2, px, py]; nlinarith [mul_pos hh hh]
  have e0 : 0 ≤ or2 x0 y0 (x0 + h) y0 X Y := by
    simp only [or2]; nlinarith
  have e1 : 0 ≤ or2 (x0 + h) y0 (x0 + h) (y0 + h) X Y := by
    simp only [or2]; nlinarith
  have e2 : 0 ≤ or2 (x0 + h) (y0 + h) x0 (y0 + h) X Y := by
    simp only [or2]; nlinarith
  have e3 : 0 ≤ or2 x0 (y0 + h) x0 y0 X Y := by
    simp only [or2]; nlinarith
  have key : (0 ≤ s0 ∧ s1 ≤ 0) ∨ (0 ≤ s1 ∧ s2 ≤ 0) ∨ (0 ≤ s2 ∧ s3 ≤ 0) ∨ (0 ≤ s3 ∧ s0 ≤ 0) := by
    by_contra hc
    simp only [not_or, not_and, not_le] at hc
    obtain ⟨c0, c1, c2, c3⟩ := hc
    rcases le_or_gt 0 s0 with H | H
    · have p1 := c0 H
      have p2 := c1 p1.le
      have p3 := c2 p2.le
      have p0 := c3 p3.le
      nlinarith [mul_pos b0 p0, mul_pos b1 p1, mul_pos b2 p2, mul_pos b3 p3]
    · have q3 : s3 < 0 := by
        by_contra hq; push Not at hq; linarith [c3 hq]
      have q2 : s2 < 0 := by
        by_contra hq; push Not at hq; linarith [c2 hq]
      have q1 : s1 < 0 := by
        by_contra hq; push Not at hq; linarith [c1 hq]
      nlinarith [mul_pos b0 (neg_pos.2 H), mul_pos b1 (neg_pos.2 q1), mul_pos b2 (neg_pos.2 q2),
        mul_pos b3 (neg_pos.2 q3)]
  rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
  · exact Or.inl (tri_of_signs D0 e0 k1 k2)
  · exact Or.inr (Or.inl (tri_of_signs D1 e1 k1 k2))
  · exact Or.inr (Or.inr (Or.inl (tri_of_signs D2 e2 k1 k2)))
  · exact Or.inr (Or.inr (Or.inr (tri_of_signs D3 e3 k1 k2)))

end AxCover
end AllAxes
end FlatDurer
