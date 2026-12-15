module

public import FlatDurer.Defs
public import Mathlib.Tactic

public section

/-!
# Replication of finitely many upper supporting faces

This file proves a geometric embedding lemma.  It does not assume an unfolding
obstruction and does not claim the Anti-Duerer conjecture.  Given finitely many
specified supporting triangles with upward-pointing normals, it embeds
arbitrarily many uniformly shrunken, vertically squeezed and rotated copies
in the boundary of one convex hull, preserving those triangles as strict faces.

The explicit rotations have rational coefficients when their parameter is rational.
-/

namespace AntiDurerEmbedding

open FlatDurer Set Filter Topology

@[expose] noncomputable def north : E3 := !₂[0, 0, 1]

@[expose] noncomputable def rotCos (a : ℝ) : ℝ := (1 - a ^ 2) / (1 + a ^ 2)
@[expose] noncomputable def rotSin (a : ℝ) : ℝ := 2 * a / (1 + a ^ 2)

/-- A rotation about the second coordinate axis, in rational parametrization. -/
@[expose] noncomputable def rotate (a : ℝ) (x : E3) : E3 :=
  !₂[rotCos a * x 0 + rotSin a * x 2,
    x 1,
    -rotSin a * x 0 + rotCos a * x 2]

@[expose] noncomputable def pole (a : ℝ) : E3 := rotate a north

/-- Vertical squeeze.  Its parameter is positive in applications. -/
@[expose] noncomputable def squeeze (t : ℝ) (x : E3) : E3 := !₂[x 0, x 1, t * x 2]

/-- The inverse-transpose squeeze, multiplied by `t` to remain defined at zero. -/
@[expose] noncomputable def dualSqueeze (t : ℝ) (n : E3) : E3 := !₂[t * n 0, t * n 1, n 2]

/-- Scale and rotate a squeezed copy near its pole on the unit sphere. -/
@[expose] noncomputable def placed (a t : ℝ) (x : E3) : E3 :=
  pole a + t • rotate a (squeeze t x)

@[expose] noncomputable def placedNormal (a t : ℝ) (n : E3) : E3 :=
  rotate a (dualSqueeze t n)

@[expose] noncomputable def placedOffset (a t : ℝ) (n : E3) (c : ℝ) : ℝ :=
  inner ℝ (placedNormal a t n) (pole a) + t ^ 2 * c

theorem inner_three (x y : E3) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] <;> ring

theorem rotCos_sq_add_rotSin_sq (a : ℝ) : rotCos a ^ 2 + rotSin a ^ 2 = 1 := by
  have h : (1 + a ^ 2 : ℝ) ≠ 0 := ne_of_gt (by positivity)
  dsimp [rotCos, rotSin]
  field_simp
  <;> ring

theorem rotate_inner (a : ℝ) (x y : E3) :
    inner ℝ (rotate a x) (rotate a y) = inner ℝ x y := by
  calc
    _ = (rotCos a ^ 2 + rotSin a ^ 2) * (x 0 * y 0 + x 2 * y 2) + x 1 * y 1 := by
      rw [inner_three]
      simp [rotate]
      <;> ring
    _ = inner ℝ x y := by rw [rotCos_sq_add_rotSin_sq, inner_three]; ring

theorem rotate_sub (a : ℝ) (x y : E3) : rotate a (x - y) = rotate a x - rotate a y := by
  ext i
  fin_cases i <;> simp [rotate] <;> ring

theorem rotate_norm (a : ℝ) (x : E3) : ‖rotate a x‖ = ‖x‖ := by
  have h : ‖rotate a x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, rotate_inner]
  nlinarith [norm_nonneg (rotate a x), norm_nonneg x]

theorem rotate_dist (a : ℝ) (x y : E3) :
    dist (rotate a x) (rotate a y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← rotate_sub, rotate_norm]

theorem rotate_injective (a : ℝ) : Function.Injective (rotate a) := by
  intro x y h
  apply dist_eq_zero.mp
  rw [← rotate_dist a, h, dist_self]

/-- The same rotation, bundled as a linear map. -/
@[expose] noncomputable def rotateLinear (a : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun := rotate a
  map_add' x y := by
    ext i
    fin_cases i <;> simp [rotate] <;> ring
  map_smul' r x := by
    ext i
    fin_cases i <;> simp [rotate] <;> ring

@[simp] theorem rotateLinear_apply (a : ℝ) (x : E3) : rotateLinear a x = rotate a x := rfl

@[expose] noncomputable def squeezeLinear (t : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun := squeeze t
  map_add' x y := by
    ext i
    fin_cases i <;> simp [squeeze] <;> ring
  map_smul' r x := by
    ext i
    fin_cases i <;> simp [squeeze] <;> ring

@[simp] theorem squeezeLinear_apply (t : ℝ) (x : E3) : squeezeLinear t x = squeeze t x := rfl

theorem squeeze_injective {t : ℝ} (ht : 0 < t) : Function.Injective (squeeze t) := by
  intro x y h
  ext i
  fin_cases i
  · simpa [squeeze] using congrArg (fun z : E3 => z 0) h
  · simpa [squeeze] using congrArg (fun z : E3 => z 1) h
  · have h2 : t * x 2 = t * y 2 := by
      simpa [squeeze] using congrArg (fun z : E3 => z 2) h
    exact mul_left_cancel₀ (ne_of_gt ht) h2

theorem placed_injective (a : ℝ) {t : ℝ} (ht : 0 < t) : Function.Injective (placed a t) := by
  intro x y h
  apply squeeze_injective ht
  apply rotate_injective a
  apply smul_right_injective (M := E3) (ne_of_gt ht)
  exact add_left_cancel h

theorem dualSqueeze_inner (t : ℝ) (n x : E3) :
    inner ℝ (dualSqueeze t n) (squeeze t x) = t * inner ℝ n x := by
  simp [inner_three, dualSqueeze, squeeze]
  <;> ring

/-- Within a copy, every supporting-plane difference is multiplied by `t²`. -/
theorem placed_inner (a t : ℝ) (n x : E3) :
    inner ℝ (placedNormal a t n) (placed a t x) =
      inner ℝ (placedNormal a t n) (pole a) + t ^ 2 * inner ℝ n x := by
  unfold placed placedNormal
  rw [inner_add_right, real_inner_smul_right, rotate_inner, dualSqueeze_inner]
  ring

theorem pole_inner_self (a : ℝ) : inner ℝ (pole a) (pole a) = 1 := by
  rw [pole, rotate_inner, inner_three]
  norm_num [north]

theorem one_sub_pole_inner (a b : ℝ) :
    1 - inner ℝ (pole a) (pole b) =
      2 * (a - b) ^ 2 / ((1 + a ^ 2) * (1 + b ^ 2)) := by
  have ha : (1 + a ^ 2 : ℝ) ≠ 0 := ne_of_gt (by positivity)
  have hb : (1 + b ^ 2 : ℝ) ≠ 0 := ne_of_gt (by positivity)
  simp [inner_three, pole, rotate, north, rotCos, rotSin]
  field_simp
  <;> ring

theorem pole_inner_lt_one {a b : ℝ} (hab : a ≠ b) : inner ℝ (pole a) (pole b) < 1 := by
  have hs : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
  have : 0 < 1 - inner ℝ (pole a) (pole b) := by
    rw [one_sub_pole_inner]
    positivity
  linarith

theorem placed_zero (a : ℝ) (x : E3) : placed a 0 x = pole a := by simp [placed]

theorem placedNormal_zero (a : ℝ) (n : E3) :
    placedNormal a 0 n = n 2 • pole a := by
  ext i
  fin_cases i <;> simp [placedNormal, dualSqueeze, pole, rotate, north] <;> ring

@[expose] noncomputable def supportGap (a b t : ℝ) (n : E3) (c : ℝ) (x : E3) : ℝ :=
  inner ℝ (placedNormal a t n) (placed b t x) - placedOffset a t n c

theorem supportGap_zero (a b : ℝ) (n : E3) (c : ℝ) (x : E3) :
    supportGap a b 0 n c x = n 2 * (inner ℝ (pole a) (pole b) - 1) := by
  simp only [supportGap, placedOffset, placed_zero, placedNormal_zero,
    real_inner_smul_left, pole_inner_self]
  ring

theorem supportGap_continuous (a b : ℝ) (n : E3) (c : ℝ) (x : E3) :
    Continuous (fun t : ℝ => supportGap a b t n c x) := by
  simp [supportGap, placedOffset, inner_three, placedNormal, placed,
    pole, rotate, north, dualSqueeze, squeeze]
  <;> fun_prop

/-- Distinct copies lie strictly below each other's specified supporting planes
for every sufficiently small positive parameter. -/
theorem eventually_cross_support
    (m : ℕ) (V : Finset E3) (F : Finset (Finset E3))
    (normal : Finset E3 → E3) (offset : Finset E3 → ℝ)
    (hup : ∀ f ∈ F, 0 < normal f 2) :
    ∀ᶠ t : ℝ in 𝓝 0,
      ∀ i j : Fin m, i ≠ j → ∀ f ∈ F, ∀ x ∈ V,
        inner ℝ (placedNormal (i.val : ℝ) t (normal f)) (placed (j.val : ℝ) t x) <
          placedOffset (i.val : ℝ) t (normal f) (offset f) := by
  simp only [Filter.eventually_all, Filter.eventually_all_finset]
  intro i j hij f hf x hx
  have hab : (i.val : ℝ) ≠ (j.val : ℝ) := by
    intro h
    apply hij
    apply Fin.ext
    exact Nat.cast_inj.mp h
  have hneg : supportGap (i.val : ℝ) (j.val : ℝ) 0 (normal f) (offset f) x < 0 := by
    rw [supportGap_zero]
    exact mul_neg_of_pos_of_neg (hup f hf) (sub_neg.mpr (pole_inner_lt_one hab))
  have he := (supportGap_continuous (i.val : ℝ) (j.val : ℝ)
    (normal f) (offset f) x).continuousAt.eventually_lt continuousAt_const hneg
  filter_upwards [he] with t ht
  exact sub_neg.mp ht

open Classical in
/-- The vertex set used for the combined convex hull. -/
@[expose] noncomputable def copies (m : ℕ) (V : Finset E3) (t : ℝ) : Finset E3 :=
  Finset.univ.biUnion (fun i : Fin m => V.image (placed (i.val : ℝ) t))

/-- Arbitrarily many shrunken copies retain every specified upward supporting
triangle as a strict supporting triangle of one finite convex hull. -/
theorem replicate_supporting_faces
    (m : ℕ) (V : Finset E3) (F : Finset (Finset E3))
    (normal : Finset E3 → E3) (offset : Finset E3 → ℝ)
    (hsub : ∀ f ∈ F, f ⊆ V)
    (hcard : ∀ f ∈ F, f.card = 3)
    (heq : ∀ f ∈ F, ∀ x ∈ f, inner ℝ (normal f) x = offset f)
    (hlt : ∀ f ∈ F, ∀ x ∈ V, x ∉ f → inner ℝ (normal f) x < offset f)
    (hup : ∀ f ∈ F, 0 < normal f 2) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ∀ i : Fin m, ∀ f ∈ F,
        IsFace (copies m V t) (f.image (placed (i.val : ℝ) t)) := by
  classical
  have hcross := eventually_cross_support m V F normal offset hup
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hone : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hcross' := hcross.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  obtain ⟨t, ht, ht1, hc⟩ := (hpos.and (hone.and hcross')).exists
  refine ⟨t, ht, ht1.le, ?_⟩
  intro i f hf
  refine ⟨?_, ?_, placedNormal (i.val : ℝ) t (normal f),
    placedOffset (i.val : ℝ) t (normal f) (offset f), ?_, ?_⟩
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_image.mpr ⟨x, hsub f hf hx, rfl⟩⟩
  · rw [Finset.card_image_of_injective _ (placed_injective (i.val : ℝ) ht), hcard f hf]
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    rw [placed_inner, heq f hf x hx]
    rfl
  · intro p hp hpf
    obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hpj
    by_cases hij : i = j
    · subst j
      have hxf : x ∉ f := by
        intro h
        exact hpf (Finset.mem_image.mpr ⟨x, h, rfl⟩)
      rw [placed_inner]
      dsimp only [placedOffset]
      linarith [mul_lt_mul_of_pos_left (hlt f hf x hx hxf) (sq_pos_of_pos ht)]
    · exact hc i j hij f hf x hx

end AntiDurerEmbedding
