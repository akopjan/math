module

public import AntiDurer.Compatibility
public import AntiDurer.CompactGeometry

public section

/-! # A facet outside all replicated protected cells

The rotations used in the construction fix the second coordinate.  Every
protected point has second coordinate at most `1/8` before placement, while
the lower point `apexN` has second coordinate `3/5`.  A maximal supporting
face above it therefore supplies a facet outside all protected cells.
-/

namespace AntiDurer

open Classical FlatDurer FlatDurer.AllAxes AntiDurerEmbedding

theorem placed_coord_one (a t : ℝ) (p : E3) :
    placed a t p 1 = t * p 1 := by
  simp [placed, pole, rotate, north, AntiDurerEmbedding.squeeze]

theorem vertical_point_coord_one_le (k : Fin 10) {r : ℕ} (hr : r < 71) :
    cellPoint (verticalCells k) r 1 ≤ (1 / 8 : ℝ) := by
  have h := (PiLp.norm_apply_le (cellPoint (verticalCells k) r - e₃) 1).trans
    (verticalCells_near_north k hr)
  have habs : |cellPoint (verticalCells k) r 1| ≤ (1 / 8 : ℝ) := by
    simpa [e₃, Real.norm_eq_abs] using h
  exact (abs_le.mp habs).2

theorem finiteBlock_coord_one_le {p : E3} (hp : p ∈ finiteBlock) :
    p 1 ≤ (3 / 5 : ℝ) := by
  rcases Finset.mem_union.mp hp with hp | hp
  · have h : p = southPole ∨ p = apexE ∨ p = apexN ∨ p = apexW ∨ p = apexS := by
      simpa [lowerPoints] using hp
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [southPole, apexE, apexN, apexW, apexS, sig]
  · obtain ⟨k, _, hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    exact (vertical_point_coord_one_le k (Finset.mem_range.mp hr)).trans (by norm_num)

theorem replicatedCell_coord_one_le {m : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (i : Fin m × Fin 10) {T : Finset E3} (hT : T ∈ replicatedCell t i)
    {p : E3} (hp : p ∈ T) : p 1 ≤ t * (1 / 8 : ℝ) := by
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hT
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  rw [placed_coord_one]
  have h := (PiLp.norm_apply_le (q - e₃) 1).trans (vertical_face_near_north i.2 hF q hq)
  have habs : |q 1| ≤ (1 / 8 : ℝ) := by simpa [e₃, Real.norm_eq_abs] using h
  exact mul_le_mul_of_nonneg_left (abs_le.mp habs).2 ht

/-- One retained upper coordinate maximizer supplies a genuine facet outside
every protected cell.  The other lower points may be omitted. -/
theorem copies_subset_exterior_facet {m : ℕ} (i₀ : Fin m) {t : ℝ} (ht : 0 < t)
    (S : Finset E3) (hSsub : S ⊆ copies m finiteBlock t)
    (hN : placed (i₀.val : ℝ) t apexN ∈ S)
    (hlow : ∃ q ∈ S, q 1 ≤ t * (1 / 8 : ℝ)) :
    ∃ T ∈ facets S,
      ∀ i : Fin m × Fin 10, T ∉ replicatedCell t i := by
  let p₀ := placed (i₀.val : ℝ) t apexN
  have hp₀ : p₀ ∈ S := hN
  obtain ⟨q₀, hq₀, hq₀coord⟩ := hlow
  have hp₀coord : p₀ 1 = t * (3 / 5 : ℝ) := by
    rw [placed_coord_one]
    norm_num [apexN, sig]
  have hmax : ∀ p ∈ S, p 1 ≤ t * (3 / 5 : ℝ) := by
    intro p hp
    obtain ⟨i, _, hp⟩ := Finset.mem_biUnion.mp (hSsub hp)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    rw [placed_coord_one]
    exact mul_le_mul_of_nonneg_left (finiteBlock_coord_one_le hq) ht.le
  let F := S.filter fun p => p 1 = t * (3 / 5 : ℝ)
  have hpF : p₀ ∈ F := Finset.mem_filter.mpr ⟨hp₀, hp₀coord⟩
  have hF : Supported S F := by
    refine ⟨⟨p₀, hpF⟩, Finset.filter_subset _ _, !₂[0, 1, 0], t * (3 / 5 : ℝ), ?_, ?_⟩
    · intro p hp
      simpa [inner_three] using (Finset.mem_filter.mp hp).2
    · intro p hp hpF
      have hne : p 1 ≠ t * (3 / 5 : ℝ) :=
        fun heq => hpF (Finset.mem_filter.mpr ⟨hp, heq⟩)
      simpa [inner_three] using lt_of_le_of_ne (hmax p hp) hne
  have hproper : F ≠ S := by
    intro heq
    have hqF : q₀ ∈ F := heq.symm ▸ hq₀
    have hq := (Finset.mem_filter.mp hqF).2
    nlinarith
  obtain ⟨T, hT, hFT⟩ := exists_facet_superset hF hproper
  refine ⟨T, mem_facets.mpr hT, ?_⟩
  intro i hi
  have hbound := replicatedCell_coord_one_le ht.le i hi (hFT hpF)
  rw [hp₀coord] at hbound
  nlinarith

end AntiDurer
