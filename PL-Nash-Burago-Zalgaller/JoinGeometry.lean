module

public import Correction
public import WaveSlope

@[expose] public section

open scoped BigOperators RealInnerProductSpace
open Set

namespace PL

section WeightedContacts

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Unlike the unweighted contact-list identity, this version allows arbitrary
inactive marks in the indexing set. Only positive-weight pairs need to be
isometric. This is essential for taking limits of changing active lists. -/
theorem supported_join_identity (a : ι → ℝ) (b : κ → ℝ)
    (p : ι → E) (q : κ → E) (P : ι → F) (Q : κ → F)
    (ha : ∑ i, a i = 1) (hb : ∑ j, b j = 1)
    (ha₀ : ∀ i, 0 ≤ a i) (hb₀ : ∀ j, 0 ≤ b j)
    (hp : ∀ i j, 0 < a i → 0 < a j → ‖p i-p j‖ = ‖P i-P j‖)
    (hq : ∀ i j, 0 < b i → 0 < b j → ‖q i-q j‖ = ‖Q i-Q j‖) :
    ‖barycenter a p-barycenter b q‖^2 -
      ‖barycenter a P-barycenter b Q‖^2 =
      ∑ i, ∑ j, a i*b j*(‖p i-q j‖^2-‖P i-Q j‖^2) := by
  classical
  have hp' : (∑ i, ∑ j, a i*a j*‖p i-p j‖^2) =
      ∑ i, ∑ j, a i*a j*‖P i-P j‖^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h₁ : 0 < a i
    · by_cases h₂ : 0 < a j
      · rw [hp i j h₁ h₂]
      · have hz : a j = 0 := le_antisymm (le_of_not_gt h₂) (ha₀ j)
        simp [hz]
    · have hz : a i = 0 := le_antisymm (le_of_not_gt h₁) (ha₀ i)
      simp [hz]
  have hq' : (∑ i, ∑ j, b i*b j*‖q i-q j‖^2) =
      ∑ i, ∑ j, b i*b j*‖Q i-Q j‖^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h₁ : 0 < b i
    · by_cases h₂ : 0 < b j
      · rw [hq i j h₁ h₂]
      · have hz : b j = 0 := le_antisymm (le_of_not_gt h₂) (hb₀ j)
        simp [hz]
    · have hz : b i = 0 := le_antisymm (le_of_not_gt h₁) (hb₀ i)
      simp [hz]
  rw [cross_energy a a p p ha ha, cross_energy a a P P ha ha] at hp'
  rw [cross_energy b b q q hb hb, cross_energy b b Q Q hb hb] at hq'
  simp only [real_inner_self_eq_norm_sq] at hp' hq'
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [cross_energy a b p q ha hb, cross_energy a b P Q ha hb,
    norm_sub_sq_real, norm_sub_sq_real]
  linarith

/-- The joint secant dominates each supported cross defect, even when the two
lists contain distinct inactive marks. -/
theorem supported_join_defect (a : ι → ℝ) (b : κ → ℝ)
    (p : ι → E) (q : κ → E) (P : ι → F) (Q : κ → F)
    (ha : ∑ i, a i = 1) (hb : ∑ j, b j = 1)
    (ha₀ : ∀ i, 0 ≤ a i) (hb₀ : ∀ j, 0 ≤ b j)
    (hp : ∀ i j, 0 < a i → 0 < a j → ‖p i-p j‖ = ‖P i-P j‖)
    (hq : ∀ i j, 0 < b i → 0 < b j → ‖q i-q j‖ = ‖Q i-Q j‖)
    (hc : ∀ i j, 0 < a i → 0 < b j → ‖P i-Q j‖ ≤ ‖p i-q j‖)
    (i₀ : ι) (j₀ : κ) :
    a i₀*b j₀*(‖p i₀-q j₀‖^2-‖P i₀-Q j₀‖^2) ≤
      ‖barycenter a p-barycenter b q‖^2 -
      ‖barycenter a P-barycenter b Q‖^2 := by
  classical
  rw [supported_join_identity a b p q P Q ha hb ha₀ hb₀ hp hq]
  have hn : ∀ i j, 0 ≤ a i*b j*(‖p i-q j‖^2-‖P i-Q j‖^2) := by
    intro i j
    by_cases hi : 0 < a i
    · by_cases hj : 0 < b j
      · exact mul_nonneg (mul_nonneg (ha₀ i) (hb₀ j))
          (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hc i j hi hj) 2))
      · simp [le_antisymm (le_of_not_gt hj) (hb₀ j)]
    · simp [le_antisymm (le_of_not_gt hi) (ha₀ i)]
  have hj : a i₀*b j₀*(‖p i₀-q j₀‖^2-‖P i₀-Q j₀‖^2) ≤
      ∑ j, a i₀*b j*(‖p i₀-q j‖^2-‖P i₀-Q j‖^2) :=
    Finset.single_le_sum (fun j _ => hn i₀ j) (Finset.mem_univ j₀)
  exact hj.trans (Finset.single_le_sum
    (fun i _ => Finset.sum_nonneg (fun j _ => hn i j)) (Finset.mem_univ i₀))

end WeightedContacts

section MarkedJoins

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι : Type*} [Fintype ι]

/-- A point of the exterior with its barycentric contact representation.
Index none is the exterior point; some i is the i-th fixed mark.
The metric constraints below apply to the support, not the full list. -/
structure MarkedJoin (p : ι → E) (q : ι → F) (U : E → F) where
  y : E
  weight : Option ι → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1
  admissible : ∀ i, ‖U y-q i‖ ≤ ‖y-p i‖
  contact : ∀ i, 0 < weight (some i) → ‖U y-q i‖ = ‖y-p i‖
  rigid : ∀ i j, 0 < weight (some i) → 0 < weight (some j) →
    ‖p i-p j‖ = ‖q i-q j‖

namespace MarkedJoin

variable {p : ι → E} {q : ι → F} {U : E → F}

def source (J : MarkedJoin p q U) : Option ι → E
  | none => J.y
  | some i => p i

def target (J : MarkedJoin p q U) : Option ι → F
  | none => U J.y
  | some i => q i

def point (J : MarkedJoin p q U) : E := barycenter J.weight J.source

def image (J : MarkedJoin p q U) : F := barycenter J.weight J.target

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
theorem internal_exact (J : MarkedJoin p q U) :
    ∀ i j, 0 < J.weight i → 0 < J.weight j →
      ‖J.source i-J.source j‖ = ‖J.target i-J.target j‖ := by
  intro i j hi hj
  cases i <;> cases j
  · simp [source, target]
  · exact (J.contact _ hj).symm
  · simpa [source, target, norm_sub_rev] using (J.contact _ hi).symm
  · exact J.rigid _ _ hi hj

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
theorem cross_short (J K : MarkedJoin p q U)
    (hmarks : ∀ i j, ‖q i-q j‖ ≤ ‖p i-p j‖)
    (hext : ‖U J.y-U K.y‖ ≤ ‖J.y-K.y‖) :
    ∀ i j, ‖J.target i-K.target j‖ ≤ ‖J.source i-K.source j‖ := by
  intro i j
  cases i <;> cases j
  · exact hext
  · exact J.admissible _
  · simpa [source, target, norm_sub_rev] using K.admissible _
  · exact hmarks _ _

/-- The simultaneous join inequality (26) for actual marked configurations. -/
theorem exterior_defect (J K : MarkedJoin p q U)
    (hmarks : ∀ i j, ‖q i-q j‖ ≤ ‖p i-p j‖)
    (c : ℝ) (_hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hc : ‖U J.y-U K.y‖ ≤ c*‖J.y-K.y‖) :
    J.weight none*K.weight none*(1-c^2)*‖J.y-K.y‖^2 ≤
      ‖J.point-K.point‖^2-‖J.image-K.image‖^2 := by
  have hext : ‖U J.y-U K.y‖ ≤ ‖J.y-K.y‖ :=
    hc.trans (by
      simpa using mul_le_mul_of_nonneg_right hc₁ (norm_nonneg (J.y-K.y)))
  have hd := supported_join_defect J.weight K.weight J.source K.source
    J.target K.target J.total K.total J.nonneg K.nonneg
    J.internal_exact K.internal_exact
    (fun i j _ _ => J.cross_short K hmarks hext i j) none none
  change J.weight none*K.weight none*(‖J.y-K.y‖^2-‖U J.y-U K.y‖^2) ≤
    ‖J.point-K.point‖^2-‖J.image-K.image‖^2 at hd
  have hsq := pow_le_pow_left₀ (norm_nonneg (U J.y-U K.y)) hc 2
  have hb : (1-c^2)*‖J.y-K.y‖^2 ≤
      ‖J.y-K.y‖^2-‖U J.y-U K.y‖^2 := by nlinarith
  calc
    _ = (J.weight none*K.weight none)*((1-c^2)*‖J.y-K.y‖^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hb
      (mul_nonneg (J.nonneg none) (K.nonneg none))).trans hd

theorem short (J K : MarkedJoin p q U)
    (hmarks : ∀ i j, ‖q i-q j‖ ≤ ‖p i-p j‖)
    (hext : ‖U J.y-U K.y‖ ≤ ‖J.y-K.y‖) :
    ‖J.image-K.image‖ ≤ ‖J.point-K.point‖ := by
  have h := J.exterior_defect K hmarks 1 (by norm_num) le_rfl (by simpa using hext)
  simp at h
  nlinarith [norm_nonneg (J.image-K.image), norm_nonneg (J.point-K.point)]

theorem exterior_unique (J K : MarkedJoin p q U)
    (hmarks : ∀ i j, ‖q i-q j‖ ≤ ‖p i-p j‖)
    (c : ℝ) (hc₀ : 0 ≤ c) (hc₁ : c < 1)
    (hc : ‖U J.y-U K.y‖ ≤ c*‖J.y-K.y‖)
    (hJ : 0 < J.weight none) (hK : 0 < K.weight none)
    (hx : J.point = K.point) : J.y = K.y := by
  have h := J.exterior_defect K hmarks c hc₀ hc₁.le hc
  rw [hx, sub_self, norm_zero] at h
  by_contra hne
  have hpos : 0 < ‖J.y-K.y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hcoef : 0 < 1-c^2 := by nlinarith
  have hprod := mul_pos (mul_pos (mul_pos hJ hK) hcoef) (sq_pos_of_pos hpos)
  nlinarith [sq_nonneg ‖J.image-K.image‖]

omit [InnerProductSpace ℝ F] in
/-- The exterior weight is unique when every participating mark lies in a
common hyperplane. No affine independence of the marks is required. -/
theorem weight_unique (J K : MarkedJoin p q U)
    (ℓ : E →ₗ[ℝ] ℝ) (hmarks : ∀ i, ℓ (p i) = 0)
    (hy : J.y = K.y) (hn : ℓ J.y ≠ 0) (hx : J.point = K.point) :
    J.weight none = K.weight none := by
  classical
  have he (L : MarkedJoin p q U) : ℓ L.point = L.weight none*ℓ L.y := by
    simp only [point, barycenter, map_sum, map_smul, smul_eq_mul]
    rw [Fintype.sum_option]
    simp [source, hmarks]
  have h := congrArg ℓ hx
  rw [he J, he K, ← hy] at h
  exact mul_right_cancel₀ hn h

/-- If the exterior weight has vanished, the image is forced by every
short extension on the supporting marks. This is the boundary identification
in §5; no assumptions on the former exterior point are used. -/
theorem image_at_boundary (J : MarkedJoin p q U) (hzero : J.weight none = 0)
    (v : F) (hv : ∀ i, 0 < J.weight (some i) →
      ‖q i-v‖ ≤ ‖p i-J.point‖) : J.image = v := by
  have h := supported_join_defect J.weight (fun _ : Unit => (1:ℝ))
    J.source (fun _ => J.point) J.target (fun _ => v)
    J.total (by simp) J.nonneg (by simp)
    J.internal_exact (by intro i j _ _; simp)
    (by
      intro i j hi hj
      cases i with
      | none => rw [hzero] at hi; exact (lt_irrefl _ hi).elim
      | some i => exact hv i hi)
    none ()
  have h' : 0 ≤ -(‖J.image-v‖^2) := by
    simpa [MarkedJoin.point, MarkedJoin.image, barycenter, hzero] using h
  have hn : ‖J.image-v‖ = 0 := by
    nlinarith [norm_nonneg (J.image-v), sq_nonneg ‖J.image-v‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-- The joined graph on its represented domain is single valued and short.
This constructs the map, rather than postulating an extension. Surjectivity
onto the desired simplex remains a separate geometric problem. -/
noncomputable def joinedMap (_hmarks : ∀ i j, ‖q i-q j‖ ≤ ‖p i-p j‖)
    (_hU : LipschitzWith 1 U) :
    {x : E // ∃ J : MarkedJoin p q U, J.point = x} → F :=
  fun x => (Classical.choose x.property).image

theorem joinedMap_eq (hmarks : ∀ i j, ‖q i-q j‖ ≤ ‖p i-p j‖)
    (hU : LipschitzWith 1 U) (J : MarkedJoin p q U) :
    joinedMap hmarks hU ⟨J.point, ⟨J,rfl⟩⟩ = J.image := by
  let x : {x : E // ∃ J : MarkedJoin p q U, J.point = x} := ⟨J.point, ⟨J,rfl⟩⟩
  let K := Classical.choose x.property
  have hk : K.point = J.point := Classical.choose_spec x.property
  have h := K.short J hmarks (by simpa [dist_eq_norm] using hU.dist_le_mul K.y J.y)
  rw [hk, sub_self, norm_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

theorem joinedMap_lipschitz (hmarks : ∀ i j, ‖q i-q j‖ ≤ ‖p i-p j‖)
    (hU : LipschitzWith 1 U) : LipschitzWith 1 (joinedMap hmarks hU) := by
  apply LipschitzWith.of_dist_le_mul
  intro x z
  let J := Classical.choose x.property
  let K := Classical.choose z.property
  have hj : J.point = x.val := Classical.choose_spec x.property
  have hk : K.point = z.val := Classical.choose_spec z.property
  have h := J.short K hmarks (by simpa [dist_eq_norm] using hU.dist_le_mul J.y K.y)
  rw [hj,hk] at h
  simpa [joinedMap, J, K, Subtype.dist_eq, dist_eq_norm] using h

end MarkedJoin
end MarkedJoins
end PL
