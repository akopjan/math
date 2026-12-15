module

public import FlatDurer.AllAxes.FaceList

public section

/-!
# AllAxes: the pencil lemma ("H = V" for polytopes seen from the south pole)

Let `s = (0,0,-1)` be a point of `S`, and project every other point of space centrally from `s` to the
plane `z = 0` (`proj`).  Suppose the strict faces of a family `𝓕₀ ∪ 𝓕s` satisfy

* the faces in `𝓕s` contain `s`, the faces in `𝓕₀` do not, and all other points have `z > -1`;
* every point in all `𝓕s` half-spaces is `s` or has `z > -1` (the polar faces form a cone);
* every point `w` of the plane `z = 0` lying in all `𝓕s` half-spaces is a convex combination of the
  projections of the corners of some face of `𝓕₀` (the projected faces cover the polar polygon).

Then the convex hull of `S` is the intersection of all the face half-spaces.  This is the vertical
"graph lemma" conjugated by the projective map that sends `s` to the vertical point at infinity:
the lines through `s` play the role of vertical lines.
-/

namespace FlatDurer
namespace AllAxes

open Set

/-- The south pole. -/
@[expose] noncomputable def southPole : E3 := !₂[0, 0, -1]

/-- Central projection from the south pole to the plane `z = 0` (stereographic coordinate). -/
@[expose] noncomputable def proj (y : E3) : E3 := !₂[y 0 / (1 + y 2), y 1 / (1 + y 2), 0]

theorem proj_two (y : E3) : proj y 2 = 0 := by simp [proj]

theorem eq_pole_add_proj (p : E3) (hp : 1 + p 2 ≠ 0) :
    p = southPole + (1 + p 2) • (proj p - southPole) := by
  ext i
  fin_cases i <;> simp [proj, southPole] <;> field_simp

/-- The pencil lemma. -/
theorem pencil_HV {S : Finset E3} {𝓕₀ 𝓕s : Finset (Finset E3)} {nrm : Finset E3 → E3}
    {off : Finset E3 → ℝ}
    (hSF : StrictFaces S (𝓕₀ ∪ 𝓕s) nrm off)
    (hs : southPole ∈ S)
    (hsF : ∀ F ∈ 𝓕s, southPole ∈ F)
    (hsF₀ : ∀ F ∈ 𝓕₀, southPole ∉ F)
    (hz : ∀ p ∈ S, p ≠ southPole → -1 < p 2)
    (hcone : ∀ y : E3, (∀ F ∈ 𝓕s, inner ℝ (nrm F) y ≤ off F) → y = southPole ∨ -1 < y 2)
    (hcov : ∀ w : E3, w 2 = 0 → (∀ F ∈ 𝓕s, inner ℝ (nrm F) w ≤ off F) →
      ∃ F ∈ 𝓕₀, ∃ μ : E3 → ℝ, (∀ p ∈ F, 0 ≤ μ p) ∧ ∑ p ∈ F, μ p = 1 ∧
        ∑ p ∈ F, μ p • proj p = w) :
    ∀ y : E3, (∀ F ∈ 𝓕₀ ∪ 𝓕s, inner ℝ (nrm F) y ≤ off F) → y ∈ convexHull ℝ (S : Set E3) := by
  classical
  intro y hy
  rcases hcone y (fun F hF => hy F (Finset.mem_union_right _ hF)) with hys | hyz
  · rw [hys]; exact subset_convexHull ℝ _ hs
  set s := southPole with hs_def
  set t : ℝ := 1 + y 2 with ht_def
  have ht : 0 < t := by rw [ht_def]; linarith
  set w : E3 := proj y with hw_def
  have hyw : y = s + t • (w - s) := eq_pole_add_proj y (by linarith)
  -- `w` lies in the polar half-spaces
  have hwF : ∀ F ∈ 𝓕s, inner ℝ (nrm F) w ≤ off F := by
    intro F hF
    have hFU : F ∈ 𝓕₀ ∪ 𝓕s := Finset.mem_union_right _ hF
    have hsoff : inner ℝ (nrm F) s = off F := hSF.on F hFU s (hsF F hF)
    have h1 := hy F hFU
    rw [hyw, inner_add_right, real_inner_smul_right, inner_sub_right, hsoff] at h1
    have : t * (inner ℝ (nrm F) w - off F) ≤ 0 := by linarith
    have := (mul_nonpos_iff.1 this)
    rcases this with ⟨h, _⟩ | ⟨h, _⟩
    · linarith
    · linarith
  obtain ⟨F, hF, μ, hμ0, hμ1, hμw⟩ := hcov w (by rw [hw_def]; exact proj_two y) hwF
  have hFU : F ∈ 𝓕₀ ∪ 𝓕s := Finset.mem_union_left _ hF
  have hFS : F ⊆ S := hSF.sub F hFU
  have htp : ∀ p ∈ F, 0 < 1 + p 2 := fun p hp => by
    have := hz p (hFS hp) (fun h => hsF₀ F hF (h ▸ hp)); linarith
  -- inverse central projection
  set Z : ℝ := ∑ p ∈ F, μ p / (1 + p 2) with hZ
  have hZpos : 0 < Z := by
    have hnn : ∀ p ∈ F, 0 ≤ μ p / (1 + p 2) := fun p hp => div_nonneg (hμ0 p hp) (htp p hp).le
    rcases lt_or_eq_of_le (Finset.sum_nonneg hnn) with h | h
    · exact h
    · exfalso
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h.symm
      have : ∀ p ∈ F, μ p = 0 := fun p hp => by
        have := hzero p hp
        rcases div_eq_zero_iff.1 this with h' | h'
        · exact h'
        · exact absurd h' (htp p hp).ne'
      rw [Finset.sum_eq_zero this] at hμ1
      exact zero_ne_one hμ1
  set ν : E3 → ℝ := fun p => μ p / (1 + p 2) / Z with hν
  set g : E3 := ∑ p ∈ F, ν p • p with hg
  have hν0 : ∀ p ∈ F, 0 ≤ ν p := fun p hp =>
    div_nonneg (div_nonneg (hμ0 p hp) (htp p hp).le) hZpos.le
  have hν1 : ∑ p ∈ F, ν p = 1 := by
    simp only [hν]
    rw [← Finset.sum_div, ← hZ, div_self hZpos.ne']
  have hgF : g ∈ convexHull ℝ (F : Set E3) := Finset.mem_convexHull'.2 ⟨ν, hν0, hν1, rfl⟩
  have hgS : g ∈ convexHull ℝ (S : Set E3) := convexHull_mono hFS hgF
  -- `g = s + (1/Z) (w - s)`
  have hgw : g = s + Z⁻¹ • (w - s) := by
    have e1 : g - s = ∑ p ∈ F, ν p • (p - s) := by
      rw [hg]
      have : s = ∑ p ∈ F, ν p • s := by rw [← Finset.sum_smul, hν1, one_smul]
      conv_lhs => rw [this]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [smul_sub]
    have e2 : ∀ p ∈ F, ν p • (p - s) = (Z⁻¹ * μ p) • (proj p - s) := by
      intro p hp
      have hp' := eq_pole_add_proj p (htp p hp).ne'
      have : p - s = (1 + p 2) • (proj p - s) := by
        rw [hs_def]; nth_rewrite 1 [hp']; abel
      rw [this, smul_smul]
      congr 1
      simp only [hν]
      field_simp [(htp p hp).ne', hZpos.ne']
    have e3 : ∑ p ∈ F, (Z⁻¹ * μ p) • (proj p - s) = Z⁻¹ • (w - s) := by
      rw [← hμw]
      have : s = ∑ p ∈ F, μ p • s := by rw [← Finset.sum_smul, hμ1, one_smul]
      conv_rhs => rw [this]
      rw [← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_smul, smul_sub]
    have : g - s = Z⁻¹ • (w - s) := by
      rw [e1, Finset.sum_congr rfl e2, e3]
    rw [← this]; abel
  -- the plane of `F` is crossed once along the ray
  have hoff_g : inner ℝ (nrm F) g = off F := by
    rw [hg, inner_sum]
    rw [Finset.sum_congr rfl (fun p hp => by rw [real_inner_smul_right, hSF.on F hFU p hp])]
    rw [← Finset.sum_mul, hν1, one_mul]
  have hsS : s ∈ S := hs
  have hs_lt : inner ℝ (nrm F) s < off F := hSF.lt F hFU s hsS (hsF₀ F hF)
  set a : ℝ := inner ℝ (nrm F) s
  set d : ℝ := inner ℝ (nrm F) w - a
  have hgline : a + Z⁻¹ * d = off F := by
    rw [← hoff_g, hgw, inner_add_right, real_inner_smul_right, inner_sub_right]
  have hyline : a + t * d ≤ off F := by
    have := hy F hFU
    rwa [hyw, inner_add_right, real_inner_smul_right, inner_sub_right] at this
  have hd : 0 < d := by
    have : 0 < Z⁻¹ * d := by linarith
    exact pos_of_mul_pos_right this (inv_pos.2 hZpos).le
  have htle : t ≤ Z⁻¹ := by
    by_contra h
    push Not at h
    have : Z⁻¹ * d < t * d := mul_lt_mul_of_pos_right h hd
    linarith
  -- `y` lies on the segment from `s` to `g`
  have hseg : y ∈ segment ℝ s g := by
    refine ⟨1 - t * Z, t * Z, ?_, by positivity, by ring, ?_⟩
    · have : t * Z ≤ 1 := by
        have := mul_le_mul_of_nonneg_right htle hZpos.le
        rwa [inv_mul_cancel₀ hZpos.ne'] at this
      linarith
    · rw [hgw, hyw, smul_add, smul_smul, ← add_assoc, ← add_smul]
      have : t * Z * Z⁻¹ = t := by field_simp
      rw [this]
      simp
  exact (convex_convexHull ℝ (S : Set E3)).segment_subset (subset_convexHull ℝ _ hsS) hgS hseg

end AllAxes
end FlatDurer
