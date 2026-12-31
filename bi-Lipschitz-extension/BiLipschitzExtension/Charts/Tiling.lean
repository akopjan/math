module

public import BiLipschitzExtension.Contracts

@[expose] public section

noncomputable section

open Set

namespace BiLipschitzExtension

/-- The common side length on the dyadic slab with index j. -/
def dyadicScale (j : ℤ) : ℝ := (2 : ℝ)^j

theorem dyadicScale_pos (j : ℤ) : 0 < dyadicScale j :=
  zpow_pos (by norm_num) j

theorem dyadicScale_succ (j : ℤ) : dyadicScale (j + 1) = 2 * dyadicScale j := by
  simp only [dyadicScale, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]

/-- The closed cube at height scale j with horizontal index l. -/
def dyadicTile {m : ℕ} (j : ℤ) (l : Fin m → ℤ) : Set (E (m+1)) :=
  {u | dyadicScale j ≤ height u ∧ height u ≤ 2 * dyadicScale j ∧
    (∀ i : Fin m, dyadicScale j * l i ≤ u i.castSucc ∧
      u i.castSucc ≤ dyadicScale j * (l i + (1 : ℝ)))}

/-- Assign points on seams by taking half-open intervals. -/
def dyadicTileHalfOpen {m : ℕ} (j : ℤ) (l : Fin m → ℤ) : Set (E (m+1)) :=
  {u | dyadicScale j ≤ height u ∧ height u < 2 * dyadicScale j ∧
    (∀ i : Fin m, dyadicScale j * l i ≤ u i.castSucc ∧
      u i.castSucc < dyadicScale j * (l i + (1 : ℝ)))}

/-- A point of the upper half-space belongs to a half-open dyadic tile. -/
theorem exists_mem_dyadicTileHalfOpen {m : ℕ} {u : E (m+1)} (hu : 0 < height u) :
    ∃ (j : ℤ) (l : Fin m → ℤ), u ∈ dyadicTileHalfOpen j l := by
  obtain ⟨j, hj⟩ := exists_mem_Ico_zpow hu (show (1 : ℝ) < 2 by norm_num)
  let l (i : Fin m) : ℤ := ⌊u i.castSucc / dyadicScale j⌋
  have hlow : dyadicScale j ≤ height u := hj.1
  have hup : height u < dyadicScale (j + 1) := hj.2
  rw [dyadicScale_succ] at hup
  refine ⟨j, l, hlow, hup, ?_⟩
  intro i
  have hp := dyadicScale_pos j
  have h1 := Int.floor_le (u i.castSucc / dyadicScale j)
  have h2 := Int.lt_floor_add_one (u i.castSucc / dyadicScale j)
  exact ⟨by simpa only [l, mul_comm] using (le_div_iff₀ hp).mp h1,
    by simpa only [l, mul_comm] using (div_lt_iff₀ hp).mp h2⟩

theorem dyadicTileHalfOpen_subset_dyadicTile {m : ℕ} (j : ℤ) (l : Fin m → ℤ) :
    dyadicTileHalfOpen j l ⊆ dyadicTile j l := by
  intro u hu
  exact ⟨hu.1, hu.2.1.le, fun i => ⟨(hu.2.2 i).1, (hu.2.2 i).2.le⟩⟩

theorem exists_mem_dyadicTile {m : ℕ} {u : E (m+1)} (hu : 0 < height u) :
    ∃ (j : ℤ) (l : Fin m → ℤ), u ∈ dyadicTile j l := by
  obtain ⟨j, l, hj⟩ := exists_mem_dyadicTileHalfOpen hu
  exact ⟨j, l, dyadicTileHalfOpen_subset_dyadicTile j l hj⟩

/-- A collar in height about one dyadic level. -/
def horizontalCollar (m : ℕ) (h : ℝ) (j : ℤ) : Set (E (m+1)) :=
  {u | |height u - dyadicScale j| < h * dyadicScale j}

/-- A collar about a horizontal-coordinate grid hyperplane, restricted to the
middle of its height slab. -/
def verticalCollar {m : ℕ} (h r : ℝ) (q : Fin m) (j a : ℤ) : Set (E (m+1)) :=
  {u | (1+h/2) * dyadicScale j < height u ∧
    height u < (2-h/2) * dyadicScale j ∧
    |u q.castSucc - a * dyadicScale j| < r * dyadicScale j}

/-- Horizontal collars and the middle portions of vertical collars cover
every sufficiently small cube-neighborhood of the dyadic tile faces. -/
theorem halo_subset_regular_of_strips {m : ℕ} {S : Set (E (m+1))}
    (h : ℝ) (hh : 0 < h) (hh' : h < 1/8) (r : Fin m → ℝ) (hr : ∀ q, 0 < r q)
    (horiz : ∀ j : ℤ, horizontalCollar m h j ⊆ S)
    (vert : ∀ (q : Fin m) (j a : ℤ), verticalCollar h (r q) q j a ⊆ S) :
    ∃ c : ℝ, 0 < c ∧ c < 1/8 ∧ halo m c ⊆ S := by
  let T := insert (h/4) ((Finset.univ : Finset (Fin m)).image r)
  have hT : T.Nonempty := ⟨h/4, by simp [T]⟩
  let c := T.inf' hT id
  have hc : 0 < c := (Finset.lt_inf'_iff hT).2 (by
    intro d hd
    rcases Finset.mem_insert.mp hd with hde | hdi
    · rw [hde]
      exact div_pos hh (by norm_num)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hdi
      exact hr i)
  have hch : c ≤ h/4 := Finset.inf'_le id (by simp [T] : h/4 ∈ T)
  have hcr (q : Fin m) : c ≤ r q :=
    Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩))
  refine ⟨c, hc, by linarith, ?_⟩
  intro u hu
  obtain ⟨j, l, v, hv, hvu⟩ := hu
  let a := dyadicScale j
  have ha : 0 < a := dyadicScale_pos j
  have hl : a ≤ height v := hv.1
  have hu' : height v ≤ 2 * a := hv.2.1
  have hclose : |height u - height v| < c * a := hvu (Fin.last m)
  have hcha : c * a ≤ h/4 * a := mul_le_mul_of_nonneg_right hch ha.le
  have hpos : 0 < h*a := mul_pos hh ha
  have hδ := abs_lt.mp hclose
  by_cases hleft : height u ≤ (1+h/2) * a
  · apply horiz j
    change |height u - a| < h * a
    apply abs_lt.mpr
    constructor <;> nlinarith only [hl, hδ.1, hcha, hpos, hleft]
  by_cases hright : (2-h/2) * a ≤ height u
  · apply horiz (j+1)
    change |height u - dyadicScale (j+1)| < h * dyadicScale (j+1)
    rw [dyadicScale_succ]
    change |height u - 2*a| < h*(2*a)
    apply abs_lt.mpr
    constructor <;> nlinarith only [hu', hδ.2, hcha, hpos, hright]
  have hleft' := lt_of_not_ge hleft
  have hright' := lt_of_not_ge hright
  have hvf : height v = a ∨ height v = 2*a ∨
      ∃ i : Fin m, v i.castSucc = a * l i ∨ v i.castSucc = a * (l i + (1:ℝ)) := hv.2.2.2
  rcases hvf with he | he | ⟨i, hi | hi⟩
  · nlinarith only [he, hδ.2, hcha, hleft', hpos]
  · nlinarith only [he, hδ.1, hcha, hright', hpos]
  · apply vert i j (l i)
    refine ⟨hleft', hright', ?_⟩
    have hd : |u i.castSucc - v i.castSucc| < c * a := hvu i.castSucc
    rw [hi, mul_comm a] at hd
    exact hd.trans_le (mul_le_mul_of_nonneg_right (hcr i) ha.le)
  · apply vert i j (l i + 1)
    refine ⟨hleft', hright', ?_⟩
    have hd : |u i.castSucc - v i.castSucc| < c * a := hvu i.castSucc
    rw [hi, mul_comm a] at hd
    simpa only [Int.cast_add, Int.cast_one] using
      hd.trans_le (mul_le_mul_of_nonneg_right (hcr i) ha.le)

/-- A closed-tile intersection for distinct indices lies on both faces. -/
theorem mem_tileFaces_of_overlap {m : ℕ} {j k : ℤ} {l b : Fin m → ℤ} {u : E (m+1)}
    (hu : u ∈ dyadicTile j l) (hv : u ∈ dyadicTile k b) (hne : j ≠ k ∨ l ≠ b) :
    u ∈ tileFace (dyadicScale j) l ∧ u ∈ tileFace (dyadicScale k) b := by
  classical
  have hOn {j k : ℤ} {l b : Fin m → ℤ} (hu : u ∈ dyadicTile j l) (hv : u ∈ dyadicTile k b)
      (hne : j ≠ k ∨ l ≠ b) : u ∈ tileFace (dyadicScale j) l := by
    have hj₁ : dyadicScale j ≤ height u := hu.1
    have hj₂ : height u ≤ 2 * dyadicScale j := hu.2.1
    have hk₁ : dyadicScale k ≤ height u := hv.1
    have hk₂ : height u ≤ 2 * dyadicScale k := hv.2.1
    refine ⟨hj₁, hj₂, hu.2.2, ?_⟩
    by_cases hjk : j = k
    · subst k
      have hlb : l ≠ b := hne.resolve_left (by simp)
      obtain ⟨q, hq⟩ : ∃ q, l q ≠ b q := by
        by_contra! h
        exact hlb (funext h)
      have hp := (dyadicScale_pos j).le
      rcases lt_or_gt_of_ne hq with hlt | hlt
      · have hle : ((l q : ℤ) : ℝ) + 1 ≤ (b q : ℝ) := by
          exact_mod_cast (Int.add_one_le_iff.mpr hlt)
        right; right
        exact ⟨q, Or.inr ((hu.2.2 q).2.antisymm
          ((mul_le_mul_of_nonneg_left hle hp).trans (hv.2.2 q).1))⟩
      · have hle : ((b q : ℤ) : ℝ) + 1 ≤ (l q : ℝ) := by
          exact_mod_cast (Int.add_one_le_iff.mpr hlt)
        right; right
        exact ⟨q, Or.inl (((hv.2.2 q).2.trans (mul_le_mul_of_nonneg_left hle hp)).antisymm (hu.2.2 q).1)⟩
    · rcases lt_or_gt_of_ne hjk with hlt | hlt
      · have hle : dyadicScale (j+1) ≤ dyadicScale k :=
          zpow_le_zpow_right₀ (by norm_num) (Int.add_one_le_iff.mpr hlt)
        rw [dyadicScale_succ] at hle
        exact Or.inr (Or.inl (hj₂.antisymm (hle.trans hk₁)))
      · have hle : dyadicScale (k+1) ≤ dyadicScale j :=
          zpow_le_zpow_right₀ (by norm_num) (Int.add_one_le_iff.mpr hlt)
        rw [dyadicScale_succ] at hle
        exact Or.inl ((hk₂.trans hle).antisymm hj₁)

  exact ⟨hOn hu hv hne, hOn hv hu (hne.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm))⟩

theorem eq_of_mem_dyadicTileHalfOpen {m : ℕ} {j k : ℤ} {l b : Fin m → ℤ} {u : E (m+1)}
    (hu : u ∈ dyadicTileHalfOpen j l) (hv : u ∈ dyadicTileHalfOpen k b) : j = k ∧ l = b := by
  have hj₁ : dyadicScale j ≤ height u := hu.1
  have hj₂ : height u < 2 * dyadicScale j := hu.2.1
  have hk₁ : dyadicScale k ≤ height u := hv.1
  have hk₂ : height u < 2 * dyadicScale k := hv.2.1
  have hjk : j = k := by
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hlt
    · have hle : dyadicScale (j+1) ≤ dyadicScale k :=
        zpow_le_zpow_right₀ (by norm_num) (Int.add_one_le_iff.mpr hlt)
      rw [dyadicScale_succ] at hle
      exact (not_lt_of_ge (hle.trans hk₁)) hj₂
    · have hle : dyadicScale (k+1) ≤ dyadicScale j :=
        zpow_le_zpow_right₀ (by norm_num) (Int.add_one_le_iff.mpr hlt)
      rw [dyadicScale_succ] at hle
      exact (not_lt_of_ge (hle.trans hj₁)) hk₂
  subst k
  refine ⟨rfl, funext fun i => ?_⟩
  have hp := dyadicScale_pos j
  have hf (g : Fin m → ℤ) (hg : u ∈ dyadicTileHalfOpen j g) :
      ⌊u i.castSucc / dyadicScale j⌋ = g i := by
    apply Int.floor_eq_iff.mpr
    exact ⟨(le_div_iff₀ hp).mpr (by simpa only [mul_comm] using (hg.2.2 i).1),
      (div_lt_iff₀ hp).mpr (by simpa only [mul_comm] using (hg.2.2 i).2)⟩
  exact (hf l hu).symm.trans (hf b hv)

/-- The lower corner coordinates of the tile. -/
def dyadicTileLower {m : ℕ} (j : ℤ) (l : Fin m → ℤ) (i : Fin (m+1)) : ℝ :=
  Fin.lastCases (dyadicScale j) (fun q => dyadicScale j * l q) i

theorem mem_dyadicTile_iff {m : ℕ} {j : ℤ} {l : Fin m → ℤ} {u : E (m+1)} :
    u ∈ dyadicTile j l ↔ ∀ i, dyadicTileLower j l i ≤ u i ∧
      u i ≤ dyadicTileLower j l i + dyadicScale j := by
  constructor
  · intro hu i
    rcases i.eq_castSucc_or_eq_last with ⟨q, rfl⟩ | rfl
    · have h := hu.2.2 q
      simp only [dyadicTileLower, Fin.lastCases_castSucc]
      constructor <;> linarith only [h.1, h.2]
    · simp only [dyadicTileLower, Fin.lastCases_last]
      change dyadicScale j ≤ height u ∧ height u ≤ dyadicScale j + dyadicScale j
      exact ⟨hu.1, by linarith only [hu.2.1]⟩
  · intro h
    have hlast := h (Fin.last m)
    simp only [dyadicTileLower, Fin.lastCases_last] at hlast
    change dyadicScale j ≤ height u ∧ height u ≤ dyadicScale j + dyadicScale j at hlast
    refine ⟨hlast.1, by linarith only [hlast.2], fun q => ?_⟩
    have hq := h q.castSucc
    simp only [dyadicTileLower, Fin.lastCases_castSucc] at hq
    constructor <;> linarith only [hq.1, hq.2]

theorem mem_tileFace_of_endpoint {m : ℕ} {j : ℤ} {l : Fin m → ℤ} {u : E (m+1)}
    (hu : u ∈ dyadicTile j l) {i : Fin (m+1)}
    (hi : u i = dyadicTileLower j l i ∨ u i = dyadicTileLower j l i + dyadicScale j) :
    u ∈ tileFace (dyadicScale j) l := by
  refine ⟨hu.1, hu.2.1, hu.2.2, ?_⟩
  rcases i.eq_castSucc_or_eq_last with ⟨q, rfl⟩ | rfl
  · right; right
    refine ⟨q, ?_⟩
    simp only [dyadicTileLower, Fin.lastCases_castSucc] at hi
    rcases hi with hi | hi
    · exact Or.inl hi
    · exact Or.inr (by linarith only [hi])
  · simp only [dyadicTileLower, Fin.lastCases_last] at hi
    change height u = dyadicScale j ∨ height u = dyadicScale j + dyadicScale j at hi
    rcases hi with hi | hi
    · exact Or.inl hi
    · exact Or.inr (Or.inl (by linarith only [hi]))

/-- Coordinatewise affine normalization of a tile to the closed unit cube. -/
def normalizeDyadicTile {m : ℕ} (j : ℤ) (l : Fin m → ℤ) (u : E (m+1)) : E (m+1) :=
  WithLp.toLp 2 (fun i => 2 * (u i - dyadicTileLower j l i) / dyadicScale j - 1)

theorem normalizeDyadicTile_apply {m : ℕ} (j : ℤ) (l : Fin m → ℤ) (u : E (m+1)) (i : Fin (m+1)) :
    normalizeDyadicTile j l u i = 2 * (u i - dyadicTileLower j l i) / dyadicScale j - 1 := rfl

theorem mem_dyadicTile_iff_normalized {m : ℕ} {j : ℤ} {l : Fin m → ℤ} {u : E (m+1)} :
    u ∈ dyadicTile j l ↔ ∀ i, |normalizeDyadicTile j l u i| ≤ 1 := by
  rw [mem_dyadicTile_iff]
  apply forall_congr'
  intro i
  rw [normalizeDyadicTile_apply, abs_le]
  have hp := dyadicScale_pos j
  constructor
  · rintro ⟨hl, hr⟩
    constructor
    · linarith only [div_nonneg (by linarith only [hl] :
        0 ≤ 2 * (u i - dyadicTileLower j l i)) hp.le]
    · linarith only [(div_le_iff₀ hp).2 (by linarith only [hr] :
        2 * (u i - dyadicTileLower j l i) ≤ 2 * dyadicScale j)]
  · rintro ⟨hl, hr⟩
    have hl' : 0 ≤ 2 * (u i - dyadicTileLower j l i) / dyadicScale j := by linarith only [hl]
    have hr' : 2 * (u i - dyadicTileLower j l i) / dyadicScale j ≤ 2 := by linarith only [hr]
    have hl'' := (le_div_iff₀ hp).mp hl'
    have hr'' := (div_le_iff₀ hp).mp hr'
    exact ⟨by linarith only [hl''], by linarith only [hr'']⟩

/-- The inverse coordinatewise affine map. -/
def denormalizeDyadicTile {m : ℕ} (j : ℤ) (l : Fin m → ℤ) (u : E (m+1)) : E (m+1) :=
  WithLp.toLp 2 (fun i => dyadicTileLower j l i + dyadicScale j * (u i + 1)/2)

theorem denormalizeDyadicTile_apply {m : ℕ} (j : ℤ) (l : Fin m → ℤ) (u : E (m+1))
    (i : Fin (m+1)) :
    denormalizeDyadicTile j l u i = dyadicTileLower j l i + dyadicScale j * (u i + 1)/2 := rfl

theorem normalize_denormalize_dyadicTile {m : ℕ} (j : ℤ) (l : Fin m → ℤ) (u : E (m+1)) :
    normalizeDyadicTile j l (denormalizeDyadicTile j l u) = u := by
  ext i
  change normalizeDyadicTile j l (denormalizeDyadicTile j l u) i = u i
  rw [normalizeDyadicTile_apply, denormalizeDyadicTile_apply]
  field_simp [(dyadicScale_pos j).ne']
  ring

theorem denormalize_normalize_dyadicTile {m : ℕ} (j : ℤ) (l : Fin m → ℤ) (u : E (m+1)) :
    denormalizeDyadicTile j l (normalizeDyadicTile j l u) = u := by
  ext i
  change denormalizeDyadicTile j l (normalizeDyadicTile j l u) i = u i
  rw [denormalizeDyadicTile_apply, normalizeDyadicTile_apply]
  field_simp [(dyadicScale_pos j).ne']
  ring

/-- A collar in the normalized coordinates lies in the corresponding open
tube about the tile faces. The point on the face is obtained by clipping
coordinates and pushing one selected coordinate to an endpoint. -/
theorem mem_tube_tileFace_of_normalized_collar {m : ℕ} (j : ℤ) (l : Fin m → ℤ)
    {u : E (m+1)} {β : ℝ} (hβ : 0 < β)
    (hout : ∀ i, |normalizeDyadicTile j l u i| < 1 + 2*β)
    (hin : ∃ i, 1 - 2*β < |normalizeDyadicTile j l u i|) :
    u ∈ tube (β * dyadicScale j) (tileFace (dyadicScale j) l) := by
  classical
  let w := normalizeDyadicTile j l u
  obtain ⟨i, hi⟩ := hin
  let z : E (m+1) := WithLp.toLp 2 (fun k =>
    if k = i then (if 0 ≤ w k then 1 else -1) else max (-1) (min 1 (w k)))
  let v := denormalizeDyadicTile j l z
  have hzi : z i = (if 0 ≤ w i then 1 else -1) := by simp [z]
  have hzk (k : Fin (m+1)) (hk : k ≠ i) : z k = max (-1) (min 1 (w k)) := by simp [z, hk]
  have hz (k : Fin (m+1)) : |z k| ≤ 1 := by
    by_cases hk : k = i
    · subst k
      rw [hzi]
      split_ifs <;> norm_num
    · rw [hzk k hk, abs_le]
      exact ⟨le_max_left _ _, max_le_iff.mpr ⟨by norm_num, min_le_left _ _⟩⟩
  have hv : v ∈ tileFace (dyadicScale j) l := by
    apply mem_tileFace_of_endpoint (i := i)
    · apply mem_dyadicTile_iff_normalized.mpr
      intro k
      simpa only [v, normalize_denormalize_dyadicTile] using hz k
    · change denormalizeDyadicTile j l z i = _ ∨ denormalizeDyadicTile j l z i = _
      rw [denormalizeDyadicTile_apply, hzi]
      split_ifs
      · right; ring
      · left; ring
  have hd (k : Fin (m+1)) : |w k - z k| < 2*β := by
    have hou := abs_lt.mp (hout k)
    change -(1+2*β) < w k ∧ w k < 1+2*β at hou
    apply abs_lt.mpr
    by_cases hki : k = i
    · subst k
      change 1 - 2*β < |w i| at hi
      rw [hzi]
      by_cases hs : 0 ≤ w i
      · rw [abs_of_nonneg hs] at hi
        rw [ite_eq_left hs]
        constructor <;> linarith only [hi, hou.2]
      · rw [abs_of_neg (lt_of_not_ge hs)] at hi
        rw [ite_eq_right hs]
        constructor <;> linarith only [hi, hou.1]
    · rw [hzk k hki]
      rcases le_or_gt (w k) 1 with hhi | hhi
      · rw [min_eq_right hhi]
        rcases le_or_gt (-1 : ℝ) (w k) with hlo | hlo
        · rw [max_eq_right hlo]
          constructor <;> linarith only [hβ]
        · rw [max_eq_left hlo.le]
          constructor <;> linarith only [hlo, hou.1, hβ]
      · rw [min_eq_left hhi.le, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
        constructor <;> linarith only [hhi, hou.2, hβ]
  refine ⟨v, hv, fun k => ?_⟩
  change |u k - v k| < β * dyadicScale j
  have hA := dyadicScale_pos j
  have hrel : u k - v k = (w k - z k) * (dyadicScale j / 2) := by
    simp only [v, w, normalizeDyadicTile_apply, denormalizeDyadicTile_apply]
    field_simp [hA.ne']
    ring
  rw [hrel, abs_mul, abs_of_pos (div_pos hA (by norm_num))]
  calc
    _ < (2*β) * (dyadicScale j / 2) := mul_lt_mul_of_pos_right (hd k) (div_pos hA (by norm_num))
    _ = _ := by ring

/-- Normalization multiplies distances by two divided by the tile scale. -/
theorem dist_normalizeDyadicTile {m : ℕ} (j : ℤ) (l : Fin m → ℤ)
    (u v : E (m+1)) :
    dist (normalizeDyadicTile j l u) (normalizeDyadicTile j l v) =
      (2 / dyadicScale j) * dist u v := by
  rw [dist_eq_norm, dist_eq_norm]
  have he : normalizeDyadicTile j l u - normalizeDyadicTile j l v =
      (2 / dyadicScale j) • (u - v) := by
    ext i
    change normalizeDyadicTile j l u i - normalizeDyadicTile j l v i =
      (2 / dyadicScale j) * (u i - v i)
    simp only [normalizeDyadicTile_apply]
    ring
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) (dyadicScale_pos j))]

/-- A point inside a tile that is near a point outside the tile lies in
the tube of that tile's faces. -/
theorem mem_tube_tileFace_of_near_outside {m : ℕ} (j : ℤ) (l : Fin m → ℤ)
    {u v : E (m+1)} {β : ℝ} (hβ : 0 < β) (hu : u ∈ dyadicTile j l)
    (hv : v ∉ dyadicTile j l) (hnear : dist v u < β * dyadicScale j) :
    u ∈ tube (β * dyadicScale j) (tileFace (dyadicScale j) l) := by
  have hA := dyadicScale_pos j
  have hnorm : dist (normalizeDyadicTile j l v) (normalizeDyadicTile j l u) < 2*β := by
    rw [dist_normalizeDyadicTile]
    calc
      _ < (2 / dyadicScale j) * (β * dyadicScale j) :=
        mul_lt_mul_of_pos_left hnear (div_pos (by norm_num) hA)
      _ = _ := by field_simp [hA.ne']
  rw [mem_dyadicTile_iff_normalized] at hu hv
  push Not at hv
  obtain ⟨i, hi⟩ := hv
  have hcoord : |normalizeDyadicTile j l v i - normalizeDyadicTile j l u i| < 2*β := by
    apply lt_of_le_of_lt _ hnorm
    rw [dist_eq_norm]
    exact PiLp.norm_apply_le (normalizeDyadicTile j l v - normalizeDyadicTile j l u) i
  apply mem_tube_tileFace_of_normalized_collar j l hβ (fun k => (hu k).trans_lt (by linarith))
  refine ⟨i, ?_⟩
  have ht : |normalizeDyadicTile j l v i| ≤
      |normalizeDyadicTile j l v i - normalizeDyadicTile j l u i| +
      |normalizeDyadicTile j l u i| := by
    simpa only [sub_add_cancel] using
      abs_add_le (normalizeDyadicTile j l v i - normalizeDyadicTile j l u i)
        (normalizeDyadicTile j l u i)
  linarith only [hi, ht, hcoord]

/-- The pole lies in the bottom face of the unit dyadic tile at the origin. -/
theorem pole_mem_dyadicTileFace (m : ℕ) :
    pole m ∈ tileFace (dyadicScale 0) (fun _ => (0:ℤ)) := by
  have hh : height (pole m) = 1 := by simp [pole, height]
  have hq (q : Fin m) : pole m q.castSucc = 0 := by simp [pole, Fin.castSucc_ne_last]
  refine ⟨?_, ?_, ?_, Or.inl ?_⟩
  · simp [hh, dyadicScale]
  · norm_num [hh, dyadicScale]
  · intro q
    norm_num [hq q, dyadicScale]
  · simp [hh, dyadicScale]

theorem ball_pole_subset_halo (m : ℕ) (c : ℝ) : Metric.ball (pole m) c ⊆ halo m c := by
  intro u hu
  refine ⟨0, fun _ => 0, pole m, pole_mem_dyadicTileFace m, ?_⟩
  intro i
  change |u i - pole m i| < c * (2 : ℝ)^ (0 : ℤ)
  rw [zpow_zero, mul_one]
  apply lt_of_le_of_lt _ (Metric.mem_ball.mp hu)
  rw [dist_eq_norm]
  exact PiLp.norm_apply_le (u - pole m) i

end BiLipschitzExtension

end
