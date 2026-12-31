module

public import BiLipschitzExtension.Charts.Tiling
public import BiLipschitzExtension.Product.Lift
public import Mathlib.Topology.LocallyFinite

@[expose] public section

noncomputable section

open Set Filter Topology

namespace BiLipschitzExtension

/-- The closed height interval at dyadic scale j. -/
def heightCell (m : ℕ) (l h : ℝ) (j : ℤ) : Set (E (m+1)) :=
  {u | l*dyadicScale j ≤ height u ∧ height u ≤ h*dyadicScale j}

/-- The closed height interval with a transverse coordinate window. -/
def windowCell {m : ℕ} (l h d : ℝ) (q : Fin (m+1)) (j a : ℤ) : Set (E (m+1)) :=
  {u | u ∈ heightCell m l h j ∧ |u q - (a:ℝ)*dyadicScale j| ≤ d*dyadicScale j}

private theorem cont_height_geom (m : ℕ) : Continuous (height : E (m+1) → ℝ) :=
  PiLp.continuous_apply 2 _ (Fin.last m)

theorem isClosed_heightCell (m : ℕ) (l h : ℝ) (j : ℤ) : IsClosed (heightCell m l h j) :=
  (isClosed_le continuous_const (cont_height_geom m)).inter
    (isClosed_le (cont_height_geom m) continuous_const)

theorem isClosed_windowCell {m : ℕ} (l h d : ℝ) (q : Fin (m+1)) (j a : ℤ) :
    IsClosed (windowCell l h d q j a) :=
  (isClosed_heightCell m l h j).inter
    (isClosed_le ((PiLp.continuous_apply 2 _ q).sub continuous_const).abs continuous_const)

theorem heightCell_subset_half {m : ℕ} {l h : ℝ} (hl : 0 < l) (j : ℤ) :
    heightCell m l h j ⊆ half m := fun _ hx =>
  (mul_pos hl (dyadicScale_pos j)).trans_le hx.1

theorem windowCell_subset_half {m : ℕ} {l h d : ℝ} (hl : 0 < l)
    (q : Fin (m+1)) (j a : ℤ) : windowCell l h d q j a ⊆ half m :=
  fun _ hx => heightCell_subset_half hl j hx.1

theorem heightCell_pairwise (m : ℕ) {l h : ℝ} (hl : 0 < l) (hh : h < 2*l) :
    Pairwise (fun j k : ℤ => Disjoint (heightCell m l h j) (heightCell m l h k)) := by
  have hlt {j k : ℤ} (hjk : j < k) :
      Disjoint (heightCell m l h j) (heightCell m l h k) := by
    rw [Set.disjoint_left]
    intro x hj hk
    have hscale : dyadicScale (j+1) ≤ dyadicScale k :=
      zpow_le_zpow_right₀ (by norm_num) (Int.add_one_le_iff.mpr hjk)
    rw [dyadicScale_succ] at hscale
    have hh' := mul_lt_mul_of_pos_right hh (dyadicScale_pos j)
    have hb := mul_le_mul_of_nonneg_left hscale hl.le
    have h₁ := hj.2
    have h₂ := hk.1
    nlinarith only [hh', hb, h₁, h₂]
  intro j k hjk
  rcases lt_or_gt_of_ne hjk with hh' | hh'
  · exact hlt hh'
  · exact (hlt hh').symm

/-- Closed cells do not overlap, including their boundary. -/
theorem windowCell_pairwise {m : ℕ} {l h d : ℝ} (hl : 0 < l) (hh : h < 2*l)
    (hd : d < 1/2) (q : Fin (m+1)) :
    Pairwise (fun u v : ℤ × ℤ => Disjoint
      (windowCell l h d q u.1 u.2) (windowCell l h d q v.1 v.2)) := by
  rintro ⟨j,a⟩ ⟨k,b⟩ hjk
  rw [Set.disjoint_left]
  intro x hx hy
  have he : j = k := by
    by_contra hne
    exact Set.disjoint_left.mp (heightCell_pairwise m hl hh hne) hx.1 hy.1
  subst k
  have hab : a ≠ b := fun hh => hjk (by simp [hh])
  have ha := abs_le.mp hx.2
  have hb := abs_le.mp hy.2
  have hp := dyadicScale_pos j
  have hsmall := mul_lt_mul_of_pos_right hd hp
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · have ht : (a:ℝ)+1 ≤ (b:ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hlt)
    have ht' := mul_le_mul_of_nonneg_right ht hp.le
    nlinarith only [ha.2,hb.1,hsmall,ht']
  · have ht : (b:ℝ)+1 ≤ (a:ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hlt)
    have ht' := mul_le_mul_of_nonneg_right ht hp.le
    nlinarith only [ha.1,hb.2,hsmall,ht']

private theorem dyadic_indices_for_height {l h t : ℝ} (hl : 0 < l) (hh : 0 < h) (ht : 0 < t) :
    ∃ J K : ℤ, ∀ (j : ℤ) (u : ℝ), t/2 < u → u < 2*t →
      l*dyadicScale j ≤ u → u ≤ h*dyadicScale j → j ∈ Icc J K := by
  obtain ⟨J, hJ⟩ := exists_mem_Ico_zpow (show 0 < (t/2)/h by positivity)
    (show (1:ℝ) < 2 by norm_num)
  obtain ⟨K, hK⟩ := exists_mem_Ico_zpow (show 0 < (2*t)/l by positivity)
    (show (1:ℝ) < 2 by norm_num)
  refine ⟨J,K,?_⟩
  intro j u htu hut hlj hjh
  have hlo : (t/2)/h < dyadicScale j :=
    (div_lt_iff₀ hh).mpr (by linarith only [htu,hjh])
  have hup : dyadicScale j < (2*t)/l :=
    (lt_div_iff₀ hl).mpr (by linarith only [hut,hlj])
  have hJj : (2:ℝ)^J ≤ (2:ℝ)^j := hJ.1.trans hlo.le
  have hjK : (2:ℝ)^j < (2:ℝ)^(K+1) := hup.trans hK.2
  exact ⟨(zpow_le_zpow_iff_right₀ (by norm_num)).mp hJj,
    Int.lt_add_one_iff.mp ((zpow_lt_zpow_iff_right₀ (by norm_num)).mp hjK)⟩

/-- In the open half-space, each point has an ambient neighborhood meeting
only finitely many height cells. -/
theorem heightCell_finite_near {m : ℕ} {l h : ℝ} (hl : 0 < l) (hh : 0 < h)
    {x : E (m+1)} (hx : x ∈ half m) :
    ∃ s ∈ 𝓝 x, {i : ℤ | (heightCell m l h i ∩ s).Nonempty}.Finite := by
  let t := height x
  have ht : 0 < t := hx
  let s : Set (E (m+1)) := {u | t/2 < height u ∧ height u < 2*t}
  have hso : IsOpen s := (isOpen_lt continuous_const (cont_height_geom m)).inter
    (isOpen_lt (cont_height_geom m) continuous_const)
  have hxs : x ∈ s := ⟨by dsimp [t]; linarith only [ht], by dsimp [t]; linarith only [ht]⟩
  obtain ⟨J,K,hJK⟩ := dyadic_indices_for_height hl hh ht
  refine ⟨s,hso.mem_nhds hxs,(Set.finite_Icc J K).subset ?_⟩
  rintro i ⟨y,hy,hs⟩
  exact hJK i (height y) hs.1 hs.2 hy.1 hy.2

/-- In the open half-space, each point has an ambient neighborhood meeting
only finitely many height-and-coordinate windows. -/
theorem windowCell_finite_near {m : ℕ} {l h d : ℝ} (hl : 0 < l) (hh : 0 < h)
    (q : Fin (m+1)) {x : E (m+1)} (hx : x ∈ half m) :
    ∃ s ∈ 𝓝 x, {i : ℤ × ℤ | (windowCell l h d q i.1 i.2 ∩ s).Nonempty}.Finite := by
  let t := height x
  have ht : 0 < t := hx
  let R := |x q|+1
  have hR : 0 < R := by dsimp [R]; positivity
  let s : Set (E (m+1)) := {u | t/2 < height u ∧ height u < 2*t ∧ |u q| < R}
  have hso : IsOpen s := (isOpen_lt continuous_const (cont_height_geom m)).inter
    ((isOpen_lt (cont_height_geom m) continuous_const).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ q).abs continuous_const))
  have hxs : x ∈ s := ⟨by dsimp [t]; linarith only [ht], by dsimp [t]; linarith only [ht],
    by dsimp [R]; linarith⟩
  obtain ⟨J,K,hJK⟩ := dyadic_indices_for_height hl hh ht
  let A := dyadicScale J
  have hA : 0 < A := dyadicScale_pos J
  let N : ℤ := ⌈d+R/A⌉
  refine ⟨s,hso.mem_nhds hxs,
    ((Set.finite_Icc J K).prod (Set.finite_Icc (-N) N)).subset ?_⟩
  rintro ⟨j,a⟩ ⟨y,hy,hs⟩
  have hj : j ∈ Icc J K := hJK j (height y) hs.1 hs.2.1 hy.1.1 hy.1.2
  refine ⟨hj,?_⟩
  have hp : 0 < dyadicScale j := dyadicScale_pos j
  have hScale : A ≤ dyadicScale j := zpow_le_zpow_right₀ (by norm_num) hj.1
  have hab : |(a:ℝ)| * dyadicScale j ≤ R + d*dyadicScale j := by
    have htri := abs_add_le (y q) ((a:ℝ)*dyadicScale j-y q)
    rw [add_sub_cancel, abs_mul, abs_of_pos hp, abs_sub_comm] at htri
    exact htri.trans (add_le_add hs.2.2.le hy.2)
  have hh' : |(a:ℝ)|-d ≤ R/dyadicScale j :=
    (le_div_iff₀ hp).mpr (by nlinarith only [hab])
  have hRj := div_le_div_of_nonneg_left hR.le hA hScale
  have hCeil : d+R/A ≤ (N:ℝ) := Int.le_ceil _
  have hbound : |(a:ℝ)| ≤ (N:ℝ) := by linarith only [hh',hRj,hCeil]
  obtain ⟨ha,hb⟩ := abs_le.mp hbound
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

private theorem eventually_no_new_closed_cells {ι X : Type} [TopologicalSpace X]
    (f : ι → Set X) (hc : ∀ i, IsClosed (f i)) (x : X)
    (hfin : ∃ s ∈ 𝓝 x, {i : ι | (f i ∩ s).Nonempty}.Finite) :
    ∀ᶠ y in 𝓝 x, ∀ i, y ∈ f i → x ∈ f i := by
  obtain ⟨s,hs,hF⟩ := hfin
  let I : Set ι := {i | (f i ∩ s).Nonempty} \ {i | x ∈ f i}
  have hI : I.Finite := hF.sdiff
  have hAll : ∀ᶠ y in 𝓝 x, ∀ i ∈ I, y ∉ f i :=
    hI.eventually_all.mpr (fun i hi => (hc i).isOpen_compl.mem_nhds hi.2)
  filter_upwards [hs,hAll] with y hy hY i hfi
  by_contra hx'
  exact hY i ⟨⟨y,hfi,hy⟩,hx'⟩ hfi

theorem eventually_heightCell_subset {m : ℕ} {l h : ℝ} (hl : 0 < l) (hh : 0 < h)
    {x : E (m+1)} (hx : x ∈ half m) :
    ∀ᶠ y in 𝓝 x, ∀ j, y ∈ heightCell m l h j → x ∈ heightCell m l h j :=
  eventually_no_new_closed_cells _ (isClosed_heightCell m l h) x (heightCell_finite_near hl hh hx)

theorem eventually_windowCell_subset {m : ℕ} {l h d : ℝ} (hl : 0 < l) (hh : 0 < h)
    (q : Fin (m+1)) {x : E (m+1)} (hx : x ∈ half m) :
    ∀ᶠ y in 𝓝 x, ∀ j a, y ∈ windowCell l h d q j a → x ∈ windowCell l h d q j a := by
  filter_upwards [eventually_no_new_closed_cells (fun i : ℤ × ℤ => windowCell l h d q i.1 i.2)
    (fun i => isClosed_windowCell l h d q i.1 i.2) x (windowCell_finite_near hl hh q hx)] with y hy j a
  exact hy (j,a)

end BiLipschitzExtension

end
