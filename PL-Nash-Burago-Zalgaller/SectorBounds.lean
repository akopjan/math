module

public import FanProjection

@[expose] public section

open Set
open scoped RealInnerProductSpace
namespace PL
variable {E F W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- A finite family of linear sectors has a common lower bound on all
secants if its homogeneous map is injective across sectors. Apply the
closed graph-of-differences argument directly to linear generators,
without first gluing a global map on the fan. -/
theorem finite_sector_secant_lower {ι : Type*} [Finite ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (p : (i : ι) → κ i → E) (A : ι → E →L[ℝ] F)
    (J : (E × F) →L[ℝ] W) (hJ : Function.Injective J)
    (hinj : ∀ i j, ∀ u ∈ polyhedralCone (p i), ∀ v ∈ polyhedralCone (p j),
      A i u = A j v → u = v) :
    ∃ c : ℝ, 0 < c ∧ ∀ i j, ∀ u ∈ polyhedralCone (p i),
      ∀ v ∈ polyhedralCone (p j), c*‖u-v‖ ≤ ‖A i u-A j v‖ := by
  classical
  let J' : ι → E →L[ℝ] W := fun i =>
    J.comp ((ContinuousLinearMap.id ℝ E).prod (A i))
  let q : (i : ι) → κ i → W := fun i k => J' i (p i k)
  have graph (i : ι) : polyhedralCone (q i) =
      (fun u => J (u,A i u)) '' polyhedralCone (p i) := by
    change polyhedralCone (q i) = (J' i) '' polyhedralCone (p i)
    ext z
    constructor
    · rintro ⟨a,ha,rfl⟩
      refine ⟨_,⟨a,ha,rfl⟩,?_⟩
      simp only [q,map_sum,map_smul]
    · rintro ⟨u,⟨a,ha,rfl⟩,rfl⟩
      refine ⟨a,ha,?_⟩
      simp only [q,map_sum,map_smul]
  let S : Set (E × F) := {z | ∃ i j, ∃ u ∈ polyhedralCone (p i),
      ∃ v ∈ polyhedralCone (p j), z = (u-v,A i u-A j v)}
  have hclosed : IsClosed S := by
    have h : IsClosed {z | ∃ a ∈ ⋃ i, polyhedralCone (q i),
        ∃ b ∈ ⋃ j, polyhedralCone (q j), z = a-b} := by
      have he : {z | ∃ a ∈ ⋃ i, polyhedralCone (q i),
          ∃ b ∈ ⋃ j, polyhedralCone (q j), z = a-b} =
          ⋃ i, ⋃ j, {z | ∃ a ∈ polyhedralCone (q i), ∃ b ∈ polyhedralCone (q j), z = a-b} := by
        ext z
        simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
        constructor
        · rintro ⟨a,⟨i,ha⟩,b,⟨j,hb⟩,rfl⟩
          exact ⟨i,j,a,ha,b,hb,rfl⟩
        · rintro ⟨i,j,a,ha,b,hb,rfl⟩
          exact ⟨a,⟨i,ha⟩,b,⟨j,hb⟩,rfl⟩
      rw [he]
      apply isClosed_iUnion_of_finite
      intro i
      apply isClosed_iUnion_of_finite
      intro j
      rw [cone_difference]
      exact isClosed_polyhedralCone_general _
    convert h.preimage J.continuous using 1
    ext z
    constructor
    · rintro ⟨i,j,u,hu,v,hv,rfl⟩
      exact ⟨_,Set.mem_iUnion.mpr ⟨i, (graph i).symm ▸ ⟨u,hu,rfl⟩⟩,
        _,Set.mem_iUnion.mpr ⟨j,(graph j).symm ▸ ⟨v,hv,rfl⟩⟩,
        map_sub J (u,A i u) (v,A j v)⟩
    · rintro ⟨a,ha,b,hb,h⟩
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hb
      rw [graph] at hi hj
      obtain ⟨u,hu,rfl⟩ := hi
      obtain ⟨v,hv,rfl⟩ := hj
      exact ⟨i,j,u,hu,v,hv,hJ (h.trans (map_sub J (u,A i u) (v,A j v)).symm)⟩
  have hcone : ∀ z ∈ S, ∀ t : ℝ, 0 < t → t • z ∈ S := by
    rintro z ⟨i,j,u,⟨a,ha,rfl⟩,v,⟨b,hb,rfl⟩,rfl⟩ t ht
    refine ⟨i,j,t • ∑ k, a k • p i k,⟨fun k => t*a k,fun k => mul_nonneg ht.le (ha k),?_⟩,
      t • ∑ k, b k • p j k,⟨fun k => t*b k,fun k => mul_nonneg ht.le (hb k),?_⟩,?_⟩
    · simp [mul_smul,Finset.smul_sum]
    · simp [mul_smul,Finset.smul_sum]
    · apply Prod.ext <;> simp [smul_sub,map_smul]
  obtain ⟨c,hc,hl⟩ := closed_secant_lower S hclosed hcone (by
    rintro z ⟨i,j,u,hu,v,hv,rfl⟩ h
    exact sub_eq_zero.mpr (hinj i j u hu v hv (sub_eq_zero.mp h)))
  exact ⟨c,hc,fun i j u hu v hv => hl _ ⟨i,j,u,hu,v,hv,rfl⟩⟩

end PL
