module

public import BiLipschitzExtension.Charts.WindowGeometry
public import BiLipschitzExtension.Charts.WindowProfiles

@[expose] public section
noncomputable section
open Set
namespace BiLipschitzExtension

variable {m : ℕ}

def normalCoords (q : Fin (m+1)) : E (m+1) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (𝕜:=ℝ) (Fin.last m)).prod (EuclideanSpace.proj (𝕜:=ℝ) q)

def normalizedWindow (q : Fin (m+1)) (z a : ℤ) (x : E (m+1)) : ℝ × ℝ :=
  (dyadicScale z)⁻¹ • normalCoords q x + (0,-(a:ℝ))

theorem normalizedWindow_eq (q : Fin (m+1)) (z a : ℤ) (x : E (m+1)) :
    normalizedWindow q z a x =
      (height x/dyadicScale z, (x q-(a:ℝ)*dyadicScale z)/dyadicScale z) := by
  ext
  · change (dyadicScale z)⁻¹ * height x + 0 = _
    rw [add_zero,inv_mul_eq_div]
  · change (dyadicScale z)⁻¹ * x q + -(a:ℝ) = _
    field_simp [(dyadicScale_pos z).ne']
    ring

theorem normalizedWindow_mem (q : Fin (m+1)) (z a : ℤ) (x : E (m+1)) (l h d : ℝ) :
    normalizedWindow q z a x ∈ Icc l h ×ˢ Icc (-d) d ↔ x ∈ windowCell l h d q z a := by
  rw [normalizedWindow_eq]
  have hp := dyadicScale_pos z
  change (l ≤ height x / _ ∧ height x / _ ≤ h) ∧ (_ ≤ (_ : ℝ) / _ ∧ (_ : ℝ) / _ ≤ d) ↔ _
  rw [le_div_iff₀ hp,div_le_iff₀ hp,le_div_iff₀ hp,div_le_iff₀ hp]
  change _ ↔ (_ ∧ _) ∧ |x q - (a:ℝ)*dyadicScale z| ≤ d*dyadicScale z
  rw [abs_le,neg_mul]

def normalRatio (q : Fin (m+1)) (l l' h' h d : ℝ) : E (m+1) → ℝ :=
  localizedField (fun i : ℤ × ℤ => windowCell l h d q i.1 i.2)
    (fun i x => normalProfile l l' h' h d (normalizedWindow q i.1 i.2 x))

theorem normalRatio_scaled (q : Fin (m+1)) {l l' h' h d : ℝ} (hl : 0 < l)
    (hl' : l < l') (hh' : h' < h) (hh : h < 2*l) (hh₀ : 0 < h)
    (hd : 0 < d) (hd' : d < 1/2) : scaled (normalRatio q l l' h' h d) := by
  unfold normalRatio
  apply scaled_localizedField (windowCell_pairwise hl hh hd' q)
  · intro j x hx
    exact normalProfile_zero hl' hh' hd (fun he => hx ((normalizedWindow_mem q _ _ x l h d).mp he))
  · exact fun x hx => (eventually_windowCell_subset (d:=d) hl hh₀ q hx).mono
      (fun _ hy j hj => hy j.1 j.2 hj)
  · intro j i x _
    exact ((normalProfile_smooth hl hl' hh' i).comp
      (((normalCoords q).contDiff.const_smul (dyadicScale j.1)⁻¹).add contDiff_const)).contDiffAt
  · intro i
    let g := normalProfile l l' h' h d
    obtain ⟨B,hB,hB'⟩ := derivative_bound_compact
      ((isCompact_Icc (a:=l) (b:=h)).prod (isCompact_Icc (a:=(-d)) (b:=d)))
      (normalProfile_smooth hl hl' hh' i)
    refine ⟨(h*‖normalCoords q‖)^i * B,fun j x hx hpos => ?_⟩
    exact affine_scale_weighted_deriv (normalCoords q) (dyadicScale_pos j.1) (0,-(j.2:ℝ)) g i
      (normalProfile_smooth hl hl' hh' i) x (le_of_lt hpos) hx.1.2 hB
      (hB' _ ((normalizedWindow_mem q _ _ x l h d).mpr hx))

theorem normalRatio_bound (q : Fin (m+1)) {l l' h' h d : ℝ} (hl : 0 < l)
    (hh : h < 2*l) (hd : 0 < d) (hd' : d < 1/2) (x : E (m+1)) :
    |normalRatio q l l' h' h d x| ≤ d/l := by
  classical
  by_cases hx : ∃ j : ℤ × ℤ, x ∈ windowCell l h d q j.1 j.2
  · obtain ⟨j,hj⟩ := hx
    rw [normalRatio,localizedField_inside (windowCell_pairwise hl hh hd' q) _ hj]
    exact normalProfile_bound hl ((normalizedWindow_mem q _ _ x l h d).mpr hj)
  · rw [normalRatio,localizedField_outside _ (fun j hj => hx ⟨j,hj⟩),abs_zero]
    positivity

theorem normalRatio_core (q : Fin (m+1)) {l l' h' h d : ℝ} (hl : 0 < l)
    (hl' : l < l') (hh' : h' < h) (hh : h < 2*l) (hd : 0 < d) (hd' : d < 1/2)
    {j a : ℤ} {x : E (m+1)}
    (hx : x ∈ windowCell l' h' (d/2) q j a) :
    normalRatio q l l' h' h d x = (x q-(a:ℝ)*dyadicScale j) / height x := by
  have hp := dyadicScale_pos j
  have hx' : x ∈ windowCell l h d q j a :=
    ⟨⟨(mul_le_mul_of_nonneg_right hl'.le hp.le).trans hx.1.1,
      hx.1.2.trans (mul_le_mul_of_nonneg_right hh'.le hp.le)⟩,
      hx.2.trans (mul_le_mul_of_nonneg_right (by linarith) hp.le)⟩
  rw [normalRatio,localizedField_inside (windowCell_pairwise hl hh hd' q) _ (i:=(j,a)) hx',
    normalProfile_eq_div hl' hh' hd ((normalizedWindow_mem q j a x l' h' (d/2)).mpr hx),
    normalizedWindow_eq,div_div_div_cancel_right₀ hp.ne']

end BiLipschitzExtension
end
