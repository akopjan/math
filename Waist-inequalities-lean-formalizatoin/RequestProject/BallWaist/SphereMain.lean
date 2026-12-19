module

public import RequestProject.BallWaist.SphereJac
public import RequestProject.BallWaist.SphereLip

/-!
# Theorem 1.1, spherical case (main part)
-/

@[expose] public section

noncomputable section

namespace BallWaist

namespace SphMap

open MeasureTheory Metric Set Filter Topology Waist Rad
open scoped RealInnerProductSpace ENNReal

variable {n k : ℕ} {R : ℝ}

theorem isClosed_capClosed (c : Sph n) (R : ℝ) : IsClosed (capClosed c R) := by
  have hc : Continuous fun x : Sph n => geoDist x c := by
    simp only [geoDist_eq_arccos]; fun_prop
  exact isClosed_le hc continuous_const

/-- The transfer data for the spherical cap of radius `R` around `e₀`. -/
def transferData (hk : 0 < k) (hkn : k ≤ n) (hR : 0 < R) (hRπ : R ≤ Real.pi) :
    TransferData n k (Sph n) where
  μ := sphereMeasure n
  d := geoDist
  S := univ
  C := capClosed (basePoint n) R
  H := Hmap k R
  L := kap k R
  a := aR k R
  d_symm := geoDist_comm
  S_meas := MeasurableSet.univ
  μ_compl := by simp
  C_compact := (isClosed_capClosed _ _).isCompact
  C_sub := subset_univ _
  d_cont := continuous_geoDist.continuousOn
  fin := ⟨1, one_pos, measure_ne_top _ _⟩
  H_mem := fun _ hx => Hmap_mem hR hRπ hx
  H_cont := fun _ hθ => continuousOn_Hmap hk hR hRπ hθ
  a_pos := aR_pos k hR hRπ
  L_cont := continuousOn_kap hk hR hRπ
  L_pos := fun _ ht => kap_pos hR hRπ ht
  lip := Hmap_lip hk hR hRπ
  jac := Hmap_jac hk hkn hR hRπ

end SphMap

open MeasureTheory Metric Set Filter Topology Waist
open scoped RealInnerProductSpace ENNReal

/-- Rotations preserve the (outer) measure of every subset of the sphere. -/
theorem sphereMeasure_preimage_rot' {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] E n) (N : Set (Sph n)) :
    sphereMeasure n (rotSph Q ⁻¹' N) = sphereMeasure n N := by
  have hle : ∀ (Q : E n ≃ₗᵢ[ℝ] E n) (N : Set (Sph n)),
      sphereMeasure n (rotSph Q ⁻¹' N) ≤ sphereMeasure n N := by
    intro Q N
    calc sphereMeasure n (rotSph Q ⁻¹' N)
        ≤ sphereMeasure n (rotSph Q ⁻¹' toMeasurable (sphereMeasure n) N) :=
          measure_mono (preimage_mono (subset_toMeasurable _ _))
      _ = sphereMeasure n (toMeasurable (sphereMeasure n) N) :=
          sphereMeasure_preimage_rot Q (measurableSet_toMeasurable _ _)
      _ = sphereMeasure n N := measure_toMeasurable N
  refine le_antisymm (hle Q N) ?_
  have hid : rotSph Q.symm ⁻¹' (rotSph Q ⁻¹' N) = N := by
    ext x; simp [rotSph]
  calc sphereMeasure n N = sphereMeasure n (rotSph Q.symm ⁻¹' (rotSph Q ⁻¹' N)) := by rw [hid]
    _ ≤ _ := hle Q.symm _

theorem nbhd_preimage_rot {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] E n) (A : Set (Sph n)) (t : ℝ) :
    nbhd geoDist (rotSph Q ⁻¹' A) t = rotSph Q ⁻¹' nbhd geoDist A t := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact ⟨rotSph Q y, hy, by rwa [geoDist_rotSph]⟩
  · rintro ⟨y, hy, hxy⟩
    refine ⟨rotSph Q.symm y, ?_, ?_⟩
    · show rotSph Q (rotSph Q.symm y) ∈ A
      convert hy using 1; ext1; simp [rotSph]
    · have : rotSph Q (rotSph Q.symm y) = y := by ext1; simp [rotSph]
      rw [← geoDist_rotSph Q, this]; exact hxy

theorem lowerMink_preimage_rot {n k : ℕ} (Q : E n ≃ₗᵢ[ℝ] E n) (A : Set (Sph n)) :
    lowerMink (sphereMeasure n) geoDist n k (rotSph Q ⁻¹' A) =
      lowerMink (sphereMeasure n) geoDist n k A := by
  unfold lowerMink minkRatio
  simp_rw [nbhd_preimage_rot, sphereMeasure_preimage_rot']

/-- **Theorem 1.1, spherical case, `0 < k < n`, `0 < R < π`.** -/
theorem waist_spherical_ball_main {n k : ℕ} (hk : 0 < k) (hkn : k < n) (c : Sph n) {R : ℝ}
    (hR : 0 < R) (hRπ : R < Real.pi) (f : Sph n → EuclideanSpace ℝ (Fin (n - k)))
    (hf : ContinuousOn f (capClosed c R)) :
    ∃ y, sphereMeasure k (capOpen (pole k) R) ≤
      lowerMink (sphereMeasure n) geoDist n k (capClosed c R ∩ f ⁻¹' {y}) := by
  obtain ⟨Q, hQ⟩ := exists_rot (basePoint n) c
  have hcap : rotSph Q ⁻¹' capClosed c R = capClosed (basePoint n) R := by
    ext x
    simp only [mem_preimage, capClosed, mem_setOf_eq]
    rw [← hQ, geoDist_rotSph]
  have hg : ContinuousOn (f ∘ rotSph Q) (capClosed (basePoint n) R) := by
    rw [← hcap]
    exact hf.comp (continuous_rotSph Q).continuousOn (fun x hx => hx)
  obtain ⟨y, hy⟩ := (SphMap.transferData hk hkn.le hR hRπ.le).waist hk hkn (f ∘ rotSph Q) hg
  refine ⟨y, ?_⟩
  have hset : capClosed (basePoint n) R ∩ (f ∘ rotSph Q) ⁻¹' {y} =
      rotSph Q ⁻¹' (capClosed c R ∩ f ⁻¹' {y}) := by
    rw [preimage_inter, hcap]; rfl
  rw [← lowerMink_preimage_rot Q, ← hset, sphereMeasure_capOpen_eq_aR hk hR hRπ.le]
  exact hy


end BallWaist
