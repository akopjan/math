module

public import BiLipschitzExtension.Product.FilledLift.Normalize

@[expose] public section
noncomputable section
open Set
namespace BiLipschitzExtension
namespace Filled

open Filling (rad)
variable {m k : ℕ}

/-- Write a tile face as an endpoint of one normalized coordinate. -/
theorem rad_of_tileFace {j : ℤ} {l : Fin m → ℤ} {u : E (m+1)}
    (hu : u ∈ tileFace (dyadicScale j) l) : rad (normalizeDyadicTile j l u) = 1 := by
  have ha := dyadicScale_pos j
  have ht : u ∈ dyadicTile j l := ⟨hu.1,hu.2.1,hu.2.2.1⟩
  have hn := mem_dyadicTile_iff_normalized.mp ht
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      (fun i => by simpa only [Real.norm_eq_abs] using hn i)
  · have hendpoint : ∃ i, u i = dyadicTileLower j l i ∨ u i = dyadicTileLower j l i + dyadicScale j := by
      rcases hu.2.2.2 with h | h | ⟨q,h|h⟩
      · refine ⟨Fin.last m,Or.inl ?_⟩
        change height u = dyadicTileLower j l (Fin.last m)
        rwa [dyadicTileLower,Fin.lastCases_last]
      · refine ⟨Fin.last m,Or.inr ?_⟩
        simp only [dyadicTileLower,Fin.lastCases_last]
        change height u = _
        linarith
      · exact ⟨q.castSucc,Or.inl (by simpa only [dyadicTileLower,Fin.lastCases_castSucc] using h)⟩
      · refine ⟨q.castSucc,Or.inr ?_⟩
        simp only [dyadicTileLower,Fin.lastCases_castSucc]
        linarith
    obtain ⟨i,hi₁ | hi₂⟩ := hendpoint
    · have h := Filling.abs_coord_le_rad (normalizeDyadicTile j l u) i
      simpa [normalizeDyadicTile_apply,hi₁] using h
    · have h := Filling.abs_coord_le_rad (normalizeDyadicTile j l u) i
      have he : normalizeDyadicTile j l u i = 1 := by
        rw [normalizeDyadicTile_apply,hi₂]
        field_simp
        ring
      simpa [he] using h

theorem near_tileFrontier {j : ℤ} {l : Fin m → ℤ} {u v : E (m+1)} {σ : ℝ}
    (hv : v ∉ dyadicTile j l ∨ v ∈ tileFace (dyadicScale j) l)
    (hclose : dist u v < σ/2 * dyadicScale j) :
    1-σ < rad (normalizeDyadicTile j l u) := by
  have ha := dyadicScale_pos j
  have hrad : 1 ≤ rad (normalizeDyadicTile j l v) := by
    rcases hv with hv | hv
    · rw [mem_dyadicTile_iff_normalized] at hv
      push Not at hv
      obtain ⟨i,hi⟩ := hv
      exact hi.le.trans (Filling.abs_coord_le_rad _ _)
    · rw [rad_of_tileFace hv]
  have hdist : dist (normalizeDyadicTile j l u) (normalizeDyadicTile j l v) < σ := by
    rw [dist_normalizeDyadicTile]
    calc
      _ < (2/dyadicScale j)*(σ/2*dyadicScale j) :=
        mul_lt_mul_of_pos_left hclose (div_pos (by norm_num) ha)
      _ = σ := by field_simp
  have hd := Filling.rad_sub_le (normalizeDyadicTile j l u) (normalizeDyadicTile j l v)
  linarith [(abs_le.mp hd).1]

theorem near_twoTiles {i j : ℤ} {a b : Fin m → ℤ} {u v : E (m+1)} {σ : ℝ}
    (hu : u ∈ dyadicTile i a) (hv : v ∈ dyadicTile j b) (hij : i ≠ j ∨ a ≠ b)
    (h₁ : dist u v < σ/2 * dyadicScale i) (h₂ : dist u v < σ/2 * dyadicScale j) :
    1-σ < rad (normalizeDyadicTile i a u) ∧ 1-σ < rad (normalizeDyadicTile j b v) := by
  have hij' := hij.imp Ne.symm Ne.symm
  constructor
  · apply near_tileFrontier _ h₁
    by_cases hvi : v ∈ dyadicTile i a
    · exact Or.inr (mem_tileFaces_of_overlap hvi hv hij).1
    · exact Or.inl hvi
  · rw [dist_comm] at h₂
    apply near_tileFrontier _ h₂
    by_cases huj : u ∈ dyadicTile j b
    · exact Or.inr (mem_tileFaces_of_overlap huj hu hij').1
    · exact Or.inl huj

theorem pole_on_tileFrontier {j : ℤ} {l : Fin m → ℤ} :
    pole m ∉ dyadicTile j l ∨ pole m ∈ tileFace (dyadicScale j) l := by
  by_cases hu : pole m ∈ dyadicTile j l
  · right
    have hp : height (pole m) = 1 := by simp [height,pole]
    have hlow : dyadicScale j ≤ 1 := hp ▸ hu.1
    have hhigh : 1 ≤ 2*dyadicScale j := hp ▸ hu.2.1
    have hj₁ : j ≤ 0 := by
      by_contra! h
      have hs : (2:ℝ)^ (1:ℤ) ≤ (2:ℝ)^j :=
        zpow_le_zpow_right₀ (by norm_num) (show 1 ≤ j by omega)
      norm_num at hs
      exact (by linarith [show (2:ℝ)^j ≤ 1 from hlow] : False)
    have hj₂ : -1 ≤ j := by
      by_contra! h
      have hs : (2:ℝ)^j ≤ (2:ℝ)^(-2:ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (show j ≤ -2 by omega)
      norm_num at hs
      exact (by linarith [show 1 ≤ 2*((2:ℝ)^j) from hhigh] : False)
    refine ⟨hu.1, hu.2.1, hu.2.2, ?_⟩
    interval_cases j
    · right; left
      norm_num [hp, dyadicScale]
    · left
      norm_num [hp, dyadicScale]
  · exact Or.inl hu

theorem tile_rad_le_one {j : ℤ} {l : Fin m → ℤ} {u : E (m+1)}
    (hu : u ∈ dyadicTile j l) : rad (normalizeDyadicTile j l u) ≤ 1 := by
  have hh := mem_dyadicTile_iff_normalized.mp hu
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    (fun i => by simpa only [Real.norm_eq_abs] using hh i)

/-- For a close pair in the half-space, both tiles have size comparable to the
first height, even when the two tilings meet along a partial face. -/
theorem transverse_near {i j : ℤ} {a b : Fin m → ℤ} {x y : ProdE m k} {ζ : ℝ}
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1/4) (hx : x.1 ∈ dyadicTile i a) (hy : y.1 ∈ dyadicTile j b)
    (hnear : sd x x y < ζ) :
      dist x.1 y.1 < (4*ζ)*dyadicScale i ∧ dist x.1 y.1 < (4*ζ)*dyadicScale j := by
  have ht : 0 < height x.1 := (dyadicScale_pos i).trans_le hx.1
  have hnear' : dist x.1 y.1 < ζ*height x.1 :=
    (div_lt_iff₀ ht).mp ((le_max_left _ _).trans_lt hnear)
  have hth := (abs_le.mp (height_dist x.1 y.1)).2
  have hby : height x.1 ≤ 4*dyadicScale j := by
    have hh : ζ*height x.1 ≤ height x.1/4 := by
      linarith [mul_le_mul_of_nonneg_right hζ' ht.le]
    linarith [hy.2.1]
  have hzi := mul_le_mul_of_nonneg_left hx.2.1 hζ.le
  have hzn := mul_nonneg hζ.le (dyadicScale_pos i).le
  have hzj := mul_le_mul_of_nonneg_left hby hζ.le
  exact ⟨hnear'.trans_le (by linarith only [hzi,hzn]),
    hnear'.trans_le (by linarith only [hzj])⟩

end Filled
end BiLipschitzExtension
end
