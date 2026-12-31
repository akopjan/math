module

public import BiLipschitzExtension.Charts.WindowBounds
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section
noncomputable section
open Set Filter Topology
namespace BiLipschitzExtension

def intervalPlateau (l l' h' h t : ℝ) : ℝ :=
  Real.smoothTransition ((t-l)/(l'-l)) * Real.smoothTransition ((h-t)/(h-h'))

theorem intervalPlateau_smooth (l l' h' h : ℝ) : Velocity.Smooth (intervalPlateau l l' h' h) := by
  intro j
  unfold intervalPlateau
  fun_prop

theorem intervalPlateau_bounds (l l' h' h t : ℝ) :
    intervalPlateau l l' h' h t ∈ Icc (0:ℝ) 1 := by
  unfold intervalPlateau
  refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),?_⟩
  exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

theorem intervalPlateau_zero {l l' h' h t : ℝ} (hl : l < l') (hh : h' < h)
    (ht : t ≤ l ∨ h ≤ t) : intervalPlateau l l' h' h t = 0 := by
  rcases ht with ht | ht
  · simp [intervalPlateau,div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr hl.le)]
  · simp [intervalPlateau,div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr hh.le)]

theorem intervalPlateau_one {l l' h' h t : ℝ} (hl : l < l') (hh : h' < h)
    (ht : t ∈ Icc l' h') : intervalPlateau l l' h' h t = 1 := by
  unfold intervalPlateau
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hl)).mpr (by linarith [ht.1])),
    Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hh)).mpr (by linarith [ht.2])),one_mul]

def normalProfile (l l' h' h d : ℝ) (v : ℝ × ℝ) : ℝ :=
  intervalPlateau l l' h' h v.1 * intervalPlateau (-d) (-(d/2)) (d/2) d v.2 * (v.2/v.1)

theorem normalProfile_smooth {l l' h' h d : ℝ} (hl : 0 < l) (hl' : l < l')
    (hh : h' < h) : Velocity.Smooth (normalProfile l l' h' h d) := by
  intro j
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x.1 = 0
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    have hs : ∀ᶠ y : ℝ × ℝ in 𝓝 x, y.1 < l :=
      (isOpen_lt continuous_fst continuous_const).eventually_mem (by change x.1 < l; rwa [hx])
    filter_upwards [hs] with y hy
    simp [normalProfile,intervalPlateau_zero hl' hh (Or.inl hy.le)]
  · exact ((((intervalPlateau_smooth l l' h' h j).comp contDiff_fst).contDiffAt).mul
      (((intervalPlateau_smooth (-d) (-(d/2)) (d/2) d j).comp contDiff_snd).contDiffAt)).mul
        (contDiffAt_snd.div contDiffAt_fst hx)

theorem normalProfile_zero {l l' h' h d : ℝ} {v : ℝ × ℝ} (hl : l < l') (hh : h' < h)
    (hd : 0 < d) (hv : v ∉ (Icc l h ×ˢ Icc (-d) d)) :
    normalProfile l l' h' h d v = 0 := by
  by_cases ht : v.1 ∈ Icc l h
  · have hv' : v.2 ≤ -d ∨ d ≤ v.2 := by
      by_contra! hb
      exact hv ⟨ht,⟨hb.1.le,hb.2.le⟩⟩
    rw [normalProfile,intervalPlateau_zero (by linarith) (by linarith) hv',mul_zero,zero_mul]
  · have ht' : v.1 ≤ l ∨ h ≤ v.1 := by
      by_contra! hb
      exact ht ⟨hb.1.le,hb.2.le⟩
    rw [normalProfile,intervalPlateau_zero hl hh ht',zero_mul,zero_mul]

theorem normalProfile_eq_div {l l' h' h d : ℝ} {v : ℝ × ℝ} (hl : l < l') (hh : h' < h)
    (hd : 0 < d) (hv : v ∈ (Icc l' h' ×ˢ Icc (-(d/2)) (d/2))) :
    normalProfile l l' h' h d v = v.2/v.1 := by
  rw [normalProfile,intervalPlateau_one hl hh hv.1,
    intervalPlateau_one (by linarith) (by linarith) hv.2,one_mul,one_mul]

theorem normalProfile_bound {l l' h' h d : ℝ} {v : ℝ × ℝ} (hl : 0 < l)
    (hv : v ∈ (Icc l h ×ˢ Icc (-d) d)) :
    |normalProfile l l' h' h d v| ≤ d/l := by
  have ht : 0 < v.1 := hl.trans_le hv.1.1
  obtain ⟨h₁,h₂⟩ := intervalPlateau_bounds l l' h' h v.1
  obtain ⟨h₃,h₄⟩ := intervalPlateau_bounds (-d) (-(d/2)) (d/2) d v.2
  unfold normalProfile
  rw [abs_mul,abs_mul,abs_of_nonneg h₁,abs_of_nonneg h₃,abs_div,abs_of_pos ht]
  calc
    _ ≤ 1 * 1 * (|v.2|/v.1) := by gcongr
    _ = |v.2|/v.1 := by ring
    _ ≤ d/l := (div_le_div_of_nonneg_left (abs_nonneg _) hl hv.1.1).trans
      (div_le_div_of_nonneg_right (abs_le.mpr hv.2) hl.le)

end BiLipschitzExtension
end
