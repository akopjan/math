module

public import BiLipschitzExtension.Charts.WindowGeometry
public import BiLipschitzExtension.Charts.WindowBounds
public import BiLipschitzExtension.Charts.WindowProfiles

@[expose] public section

noncomputable section

open Set Filter Topology

namespace BiLipschitzExtension

/-- The common plateau, repeated at dyadic scales in the open half-space. -/
def heightCutoff (m : ℕ) (l l' h' h : ℝ) : E (m+1) → ℝ :=
  localizedField (heightCell m l h)
    (fun j u => intervalPlateau l l' h' h (height u / dyadicScale j))

variable {m : ℕ} {l l' h' h : ℝ}

private theorem heightCutoff_piece_eq_zero (hl : l < l') (hh : h' < h) (j : ℤ) :
    EqOn (fun u : E (m+1) => intervalPlateau l l' h' h (height u / dyadicScale j))
      (fun _ => 0) (heightCell m l h j)ᶜ := by
  intro u hu
  have hs := dyadicScale_pos j
  apply intervalPlateau_zero hl hh
  by_contra! hnot
  exact hu ⟨((lt_div_iff₀ hs).mp hnot.1).le, ((div_lt_iff₀ hs).mp hnot.2).le⟩

theorem heightCutoff_eventuallyEq (hl : 0 < l) (hl' : l < l') (hh' : h' < h)
    (hh : h < 2*l) {j : ℤ} {u : E (m+1)} (hu : u ∈ heightCell m l h j) :
    heightCutoff m l l' h' h =ᶠ[𝓝 u]
      fun v => intervalPlateau l l' h' h (height v / dyadicScale j) := by
  have hp : u ∈ half m := heightCell_subset_half hl j hu
  have hpos : 0 < h :=
    (mul_pos_iff_of_pos_right (dyadicScale_pos j)).mp ((show 0 < height u from hp).trans_le hu.2)
  exact localizedField_eventuallyEq (heightCell_pairwise m hl hh) _ hu
    (heightCutoff_piece_eq_zero hl' hh') (eventually_heightCell_subset hl hpos hp)

theorem heightCutoff_bounds (m : ℕ) (l l' h' h : ℝ) (u : E (m+1)) :
    heightCutoff m l l' h' h u ∈ Icc (0 : ℝ) 1 := by
  classical
  unfold heightCutoff localizedField
  split
  · exact intervalPlateau_bounds _ _ _ _ _
  · exact ⟨le_rfl, zero_le_one⟩

theorem heightCutoff_eq_one_on_cell (hl : 0 < l) (hl' : l < l') (hh' : h' < h)
    (hh : h < 2*l) {j : ℤ} {u : E (m+1)} (hu : u ∈ heightCell m l' h' j) :
    heightCutoff m l l' h' h u = 1 := by
  have hs := dyadicScale_pos j
  have houter : u ∈ heightCell m l h j :=
    ⟨(mul_le_mul_of_nonneg_right hl'.le hs.le).trans hu.1,
      hu.2.trans (mul_le_mul_of_nonneg_right hh'.le hs.le)⟩
  exact (heightCutoff_eventuallyEq hl hl' hh' hh houter).eq_of_nhds.trans
    (intervalPlateau_one hl' hh'
      ⟨(le_div_iff₀ hs).mpr hu.1, (div_le_iff₀ hs).mpr hu.2⟩)

theorem heightCutoff_eq_one_on_strip (hl : 0 < l) (hl' : l < l') (hh' : h' < h)
    (hh : h < 2*l) {u : E (m+1)} (hu : u ∈ strip m l' h') :
    heightCutoff m l l' h' h u = 1 := by
  obtain ⟨j, hlow, hhigh⟩ := hu
  exact heightCutoff_eq_one_on_cell hl hl' hh' hh (j := j) ⟨hlow.le, hhigh.le⟩

theorem heightCutoff_scaled (hl : 0 < l) (hl' : l < l') (hm : l' ≤ h')
    (hh' : h' < h) (hh : h < 2*l) : scaled (heightCutoff m l l' h' h) := by
  let L := EuclideanSpace.proj (𝕜 := ℝ) (Fin.last m)
  have hpos : 0 < h := hl.trans (hl'.trans (hm.trans_lt hh'))
  have hE (j : ℤ) :
      (fun u : E (m+1) => intervalPlateau l l' h' h (height u / dyadicScale j)) =
        fun u => intervalPlateau l l' h' h ((dyadicScale j)⁻¹ • L u + (0 : ℝ)) := by
    funext u
    simp [L, height, div_eq_inv_mul, smul_eq_mul]
  unfold heightCutoff
  apply scaled_localizedField (heightCell_pairwise m hl hh)
      _ (heightCutoff_piece_eq_zero hl' hh')
      (fun x hx => eventually_heightCell_subset hl hpos hx)
  · intro j k x _
    rw [hE j]
    exact ((intervalPlateau_smooth l l' h' h k).comp
      (((dyadicScale j)⁻¹ • L).contDiff.add contDiff_const)).contDiffAt
  · intro k
    obtain ⟨B, hB, hB'⟩ := derivative_bound_compact (isCompact_Icc (a := l) (b := h))
      (intervalPlateau_smooth l l' h' h k)
    refine ⟨(h * ‖L‖)^k * B, fun j x hx hhx => ?_⟩
    rw [hE j]
    have hs := dyadicScale_pos j
    have hx' : height x / dyadicScale j ∈ Icc l h :=
      ⟨(le_div_iff₀ hs).mpr hx.1, (div_le_iff₀ hs).mpr hx.2⟩
    have hb : ‖iteratedFDeriv ℝ k (intervalPlateau l l' h' h)
        ((dyadicScale j)⁻¹ • L x + 0)‖ ≤ B := by
      simpa [L, height, div_eq_inv_mul, smul_eq_mul] using (hB' _ hx')
    exact affine_scale_weighted_deriv L hs 0 _ k (intervalPlateau_smooth l l' h' h k) x
      (show 0 ≤ height x from le_of_lt hhx) hx.2 hB hb

end BiLipschitzExtension

end

