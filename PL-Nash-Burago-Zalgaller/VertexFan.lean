module

public import VertexBlend

@[expose] public section

/-! The deformation at a vertex (§7, `k = 0`), for an abstract finite fan.

`T i` are the tangent cones of the cofaces in the common realization, `ℓ i` the
linear parts of the charts, `h i` the derivatives of the exterior maps at the
vertex. The exterior maps are replaced near the vertex by the exact cone
`λ r (e + τ k)`. Shortness, and one lower bound for pairs of points of all
sectors, are proved for the whole deformed map. -/

noncomputable section
open Set
open scoped RealInnerProductSpace ContDiff
namespace PL

variable {ι E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

structure VertexFan (ι E E' F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] where
  T : ι → Set E
  ℓ : ι → E →L[ℝ] E'
  h : ι → E' →L[ℝ] F
  K : ℝ
  one_le : 1 ≤ K
  c₀ : ℝ
  c₀_nonneg : 0 ≤ c₀
  c₀_lt : c₀ < 1
  cone : ∀ i, ∀ u ∈ T i, ∀ a : ℝ, 0 < a → a • u ∈ T i
  short : ∀ i z, ‖h i z‖ ≤ c₀*‖z‖
  single : ∀ i z, ‖z‖ ≤ K*‖h i z‖
  chart_le : ∀ i u, ‖ℓ i u‖ ≤ K*‖u‖
  cross : ∀ i j, ∀ u ∈ T i, ∀ v ∈ T j, ‖u-v‖ ≤ K*‖h i (ℓ i u)-h j (ℓ j v)‖
  split : ∀ i j, ∀ u ∈ T i, ∀ v ∈ T j, ∃ w, w ∈ T i ∧ w ∈ T j ∧ ‖u-w‖+‖v-w‖ ≤ K*‖u-v‖
  norm_agree : ∀ i j w, w ∈ T i → w ∈ T j → ‖ℓ i w‖ = ‖ℓ j w‖
  map_agree : ∀ i j w, w ∈ T i → w ∈ T j → h i (ℓ i w) = h j (ℓ j w)

namespace VertexFan
variable (V : VertexFan ι E E' F)

theorem K_pos : 0 < V.K := zero_lt_one.trans_le V.one_le

theorem K_le_cube : V.K ≤ V.K^3 := le_self_pow₀ V.one_le (by norm_num)

theorem h_le (i : ι) (z : E') : ‖V.h i z‖ ≤ ‖z‖ :=
  (V.short i z).trans (mul_le_of_le_one_left (norm_nonneg _) V.c₀_lt.le)

theorem h_ne (i : ι) {z : E'} (hz : z ≠ 0) : V.h i z ≠ 0 := by
  intro h
  have := V.single i z
  rw [h,norm_zero,mul_zero] at this
  exact hz (norm_eq_zero.mp (le_antisymm this (norm_nonneg _)))

/-- `e` stays away from the opposite of all the derivative images. -/
def Pole (e : F) (κ : ℝ) : Prop := ∀ i z, κ*‖V.h i z‖ ≤ poleHeight e (V.h i z)

theorem exists_pole [Finite ι] [Nonempty ι] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ E' < Module.finrank ℝ F) :
    ∃ (e : F) (κ : ℝ), ‖e‖ = 1 ∧ 0 < κ ∧ κ ≤ 1 ∧ V.Pole e κ := by
  classical
  let p : ι → Submodule ℝ F := fun i => LinearMap.range (V.h i).toLinearMap
  have hne : (⋃ i, (p i : Set F)) ≠ Set.univ := by
    intro hu
    obtain ⟨i,hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hu
    have h1 := LinearMap.finrank_range_le (V.h i).toLinearMap
    change Module.finrank ℝ (p i) ≤ _ at h1
    rw [hi,finrank_top] at h1
    omega
  obtain ⟨x,hx⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
  have hx' : ∀ i, x ∉ p i := fun i hi => hx (mem_iUnion.mpr ⟨i,hi⟩)
  have hx0 : x ≠ 0 := fun h => hx' (Classical.arbitrary ι) (h ▸ (p _).zero_mem)
  let e := ‖x‖⁻¹ • x
  have he : ‖e‖ = 1 := by
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
  have he' : ∀ i, e ∉ p i := fun i hi => hx' i (by
    have := (p i).smul_mem ‖x‖ hi
    rwa [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0),one_smul] at this)
  have hpos (i) (z : E') (hz : z ≠ 0) : 0 < poleHeight e (V.h i z) := by
    have h0 := V.h_ne i hz
    refine lt_of_le_of_ne (poleHeight_nonneg he _) fun h => ?_
    have h1 : ⟪e,V.h i z⟫ = -‖V.h i z‖ := by unfold poleHeight at h; linarith
    have h2 := norm_sq_perpPart he (V.h i z)
    rw [h1,neg_sq] at h2
    have h3 : perpPart e (V.h i z) = 0 := by
      have : ‖perpPart e (V.h i z)‖^2 = 0 := by linarith
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
    have h4 := axis_add_perp (e := e) (V.h i z)
    rw [h3,add_zero,h1] at h4
    have hn := norm_ne_zero_iff.mpr h0
    apply he' i
    have h5 : e = (-‖V.h i z‖)⁻¹ • V.h i z := by
      conv_rhs => rw [← h4]
      rw [smul_smul,norm_smul,Real.norm_eq_abs,abs_neg,abs_norm,he,mul_one,
        inv_mul_cancel₀ (neg_ne_zero.mpr hn),one_smul]
    rw [h5]
    exact (p i).smul_mem _ ⟨z,rfl⟩
  have hone (i) : ∃ κ : ℝ, 0 < κ ∧ ∀ z, κ*‖V.h i z‖ ≤ poleHeight e (V.h i z) := by
    have hc : Continuous fun z => poleHeight e (V.h i z) := by
      unfold poleHeight
      exact (V.h i).continuous.norm.add (continuous_const.inner (V.h i).continuous)
    by_cases hS : (Metric.sphere (0:E') 1).Nonempty
    · obtain ⟨z₀,hz₀,hmin⟩ := (isCompact_sphere (0:E') 1).exists_isMinOn hS hc.continuousOn
      have hz₀' : ‖z₀‖ = 1 := by simpa using hz₀
      refine ⟨_,hpos i z₀ (by rintro rfl; simp at hz₀'),fun z => ?_⟩
      by_cases hz : z = 0
      · simp [hz,poleHeight]
      have hn := norm_pos_iff.mpr hz
      have h1 : ‖z‖⁻¹ • z ∈ Metric.sphere (0:E') 1 := by
        rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hn.ne']
      have h2 := hmin h1
      have h3 : poleHeight e (V.h i (‖z‖⁻¹ • z)) = ‖z‖⁻¹*poleHeight e (V.h i z) := by
        unfold poleHeight
        rw [map_smul,norm_smul,inner_smul_right,norm_inv,norm_norm]; ring
      simp only [mem_setOf_eq] at h2
      rw [h3,← div_eq_inv_mul,le_div_iff₀ hn] at h2
      exact (mul_le_mul_of_nonneg_left (V.h_le i z) (poleHeight_nonneg he _)).trans h2
    · refine ⟨1,one_pos,fun z => ?_⟩
      have : z = 0 := by
        by_contra hz
        exact hS ⟨‖z‖⁻¹ • z,by
          rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩
      simp [this,poleHeight]
  choose k hk hkl using hone
  obtain ⟨i₀,hi₀⟩ := Finite.exists_min k
  refine ⟨e,min (k i₀) 1,he,lt_min (hk _) one_pos,min_le_right _ _,fun i z => ?_⟩
  exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (hi₀ i)) (norm_nonneg _)).trans
    (hkl i z)

section Pairs
variable {V} {e : F} {κ : ℝ} (hP : V.Pole e κ)
include hP

theorem Pole.pair_single (i : ι) (z z' : E') :
    ConePair e κ (V.K^3) ‖z‖ ‖z'‖ (V.h i z) (V.h i z') where
  pole := hP i z
  pole' := hP i z'
  le := V.h_le i z
  le' := V.h_le i z'
  ge := (V.single i z).trans (mul_le_mul_of_nonneg_right V.K_le_cube (norm_nonneg _))
  ge' := (V.single i z').trans (mul_le_mul_of_nonneg_right V.K_le_cube (norm_nonneg _))
  rad := fun a a' ha ha' => by
    have h1 : a*‖z‖-a'*‖z'‖ = ‖a • z‖-‖a' • z'‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ha,abs_of_pos ha']
    rw [h1,← map_smul,← map_smul,← map_sub]
    exact (abs_norm_sub_norm_le _ _).trans ((V.single i _).trans
      (mul_le_mul_of_nonneg_right V.K_le_cube (norm_nonneg _)))

omit hP in
theorem radius_cross (V : VertexFan ι E E' F) (i j : ι) (u v : E) (hu : u ∈ V.T i)
    (hv : v ∈ V.T j) : ∃ w, w ∈ V.T i ∧ w ∈ V.T j ∧
      ‖V.ℓ i u-V.ℓ i w‖+‖V.ℓ j v-V.ℓ j w‖ ≤ V.K^3*‖V.h i (V.ℓ i u)-V.h j (V.ℓ j v)‖ := by
  obtain ⟨w,hw,hw',h⟩ := V.split i j u hu v hv
  refine ⟨w,hw,hw',?_⟩
  have hK := V.K_pos.le
  have h1 := V.chart_le i (u-w)
  have h2 := V.chart_le j (v-w)
  rw [map_sub] at h1 h2
  have h3 := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
    (V.cross i j u hu v hv) hK)) hK
  calc _ ≤ V.K*‖u-w‖+V.K*‖v-w‖ := add_le_add h1 h2
    _ = V.K*(‖u-w‖+‖v-w‖) := by ring
    _ ≤ _ := h3
    _ = _ := by ring

theorem Pole.pair_cross (i j : ι) (u v : E) (hu : u ∈ V.T i) (hv : v ∈ V.T j) :
    ConePair e κ (V.K^3) ‖V.ℓ i u‖ ‖V.ℓ j v‖ (V.h i (V.ℓ i u)) (V.h j (V.ℓ j v)) where
  pole := hP i _
  pole' := hP j _
  le := V.h_le i _
  le' := V.h_le j _
  ge := (V.single i _).trans (mul_le_mul_of_nonneg_right V.K_le_cube (norm_nonneg _))
  ge' := (V.single j _).trans (mul_le_mul_of_nonneg_right V.K_le_cube (norm_nonneg _))
  rad := fun a a' ha ha' => by
    have h1 : a*‖V.ℓ i u‖-a'*‖V.ℓ j v‖ = ‖V.ℓ i (a • u)‖-‖V.ℓ j (a' • v)‖ := by
      rw [map_smul,map_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_pos ha,abs_of_pos ha']
    obtain ⟨w,hw,hw',h2⟩ := V.radius_cross i j _ _ (V.cone i u hu a ha) (V.cone j v hv a' ha')
    rw [h1,← map_smul,← map_smul,← map_smul,← map_smul]
    refine le_trans ?_ h2
    have h3 := abs_norm_sub_norm_le (V.ℓ i (a • u)) (V.ℓ i w)
    have h4 := abs_norm_sub_norm_le (V.ℓ j (a' • v)) (V.ℓ j w)
    have h5 : ‖V.ℓ i (a • u)‖-‖V.ℓ j (a' • v)‖ =
        (‖V.ℓ i (a • u)‖-‖V.ℓ i w‖)-(‖V.ℓ j (a' • v)‖-‖V.ℓ j w‖) := by
      rw [V.norm_agree i j w hw hw']; ring
    rw [h5]
    exact (abs_sub _ _).trans (add_le_add h3 h4)

end Pairs

/-- The deformed maps `G`, relative to the vertex: equal to the given maps
outside radius `ρ₁` and to the exact cone inside radius `ρ₂`. -/
structure Germ (e : F) (lam τ c cl ρ ρ₁ ρ₂ : ℝ) (f G : ι → E' → F) : Prop where
  pos : 0 < ρ₂
  lt : ρ₂ < ρ₁
  outer : ∀ i z, ρ₁ ≤ ‖z‖ → G i z = f i z
  inner : ∀ i z, ‖z‖ ≤ ρ₂ → G i z = endCone e lam τ ‖z‖ (V.h i z)
  short : ∀ i z z', ‖z‖ ≤ ρ → ‖z'‖ ≤ ρ → ‖G i z-G i z'‖ ≤ c*‖z-z'‖
  single : ∀ i z z', ‖z‖ ≤ ρ → ‖z'‖ ≤ ρ → cl*‖z-z'‖ ≤ ‖G i z-G i z'‖
  cross : ∀ i j, ∀ u ∈ V.T i, ∀ v ∈ V.T j, ‖V.ℓ i u‖ ≤ ρ → ‖V.ℓ j v‖ ≤ ρ →
    cl*‖u-v‖ ≤ ‖G i (V.ℓ i u)-G j (V.ℓ j v)‖
  agree : ∀ i j w, w ∈ V.T i → w ∈ V.T j → ‖V.ℓ i w‖ ≤ ρ → G i (V.ℓ i w) = G j (V.ℓ j w)
  smooth : ∀ i z, z ≠ 0 → ContDiffAt ℝ 2 (f i) z → ContDiffAt ℝ 2 (G i) z

theorem poleHeight_contDiffAt (V : VertexFan ι E E' F) (e : F) (i : ι) {z : E'} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => poleHeight e (V.h i z)) z := by
  unfold poleHeight
  exact ((V.h i).contDiff.contDiffAt.norm ℝ (V.h_ne i hz)).add
    (contDiffAt_const.inner ℝ (V.h i).contDiff.contDiffAt)

theorem poleCoord_contDiffAt (V : VertexFan ι E E' F) {e : F} {κ : ℝ} (hκ : 0 < κ)
    (hP : V.Pole e κ) (i : ι) {z : E'} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => poleCoord e (V.h i z)) z := by
  unfold poleCoord
  exact ((V.poleHeight_contDiffAt e i hz).inv
    (poleHeight_pos hκ (V.h_ne i hz) (hP i z)).ne').smul
    ((perpPart e).contDiff.contDiffAt.comp z (V.h i).contDiff.contDiffAt)

end VertexFan
end PL
