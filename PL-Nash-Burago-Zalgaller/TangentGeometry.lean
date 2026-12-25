module

public import SkeletonState

@[expose] public section

open Set Filter Topology Metric
open scoped BigOperators RealInnerProductSpace
namespace PL

/-- A ray in a simplex has a finite conical representation by the vertex
displacements. The converse follows by a sufficiently small rescaling. -/
theorem tangentSector_eq_cone {m : ℕ} (σ : Finset (PL.𝔼 m)) (x : PL.𝔼 m)
    (hx : x ∈ simplex σ) :
    tangentSector σ x = polyhedralCone (fun v : σ => v.val - x) := by
  classical
  ext u
  constructor
  · rintro ⟨ε,hε,h⟩
    let t := ε/2
    have ht : 0 < t := by dsimp [t]; linarith
    have ht' : t < ε := by dsimp [t]; linarith
    obtain ⟨w,hw,hwt,hwp⟩ := Finset.mem_convexHull'.mp (h t ⟨ht,ht'⟩)
    rw [← Finset.sum_attach,Finset.attach_eq_univ] at hwt hwp
    refine ⟨fun v => t⁻¹ * w v.val,fun v => mul_nonneg (inv_nonneg.mpr ht.le) (hw v.val v.property),?_⟩
    have he : ∑ v : σ, w v.val • (v.val-x) = t • u := by
      simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hwt,one_smul,hwp]
      abel
    simp_rw [mul_smul,← Finset.smul_sum,he,smul_smul,inv_mul_cancel₀ ht.ne',one_smul]
  · rintro ⟨a,ha,rfl⟩
    let M := ∑ v : σ, a v
    have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => ha i
    refine ⟨1/(M+1),by positivity,fun t ht => ?_⟩
    have htM : t*M ≤ 1 := by
      have h := (lt_div_iff₀ (by positivity : 0 < M+1)).mp ht.2
      nlinarith [ht.1]
    let p : Option σ → PL.𝔼 m := fun i => i.elim x Subtype.val
    let w : Option σ → ℝ := fun i => i.elim (1-t*M) (fun v => t*a v)
    have hn (i : Option σ) : 0 ≤ w i := by
      cases i with
      | none => exact sub_nonneg.mpr htM
      | some v => exact mul_nonneg ht.1.le (ha v)
    have hsum : ∑ i, w i = 1 := by
      rw [Fintype.sum_option]
      simp only [w,Option.elim_none,Option.elim_some,← Finset.mul_sum]
      change 1-t*M+t*M = 1
      ring
    have hp (i : Option σ) : p i ∈ simplex σ := by
      cases i with
      | none => exact hx
      | some v => exact subset_convexHull ℝ _ v.property
    have hC : ∑ i, w i • p i ∈ simplex σ := by
      unfold simplex
      rw [← Finset.affineCombination_eq_linear_combination _ _ _ hsum]
      exact convexHull_min (show Set.range p ⊆ convexHull ℝ (σ : Set (PL.𝔼 m)) from
        by rintro _ ⟨i,rfl⟩; exact hp i) (convex_convexHull ℝ _)
        (affineCombination_mem_convexHull (fun i _ => hn i) hsum)
    convert hC using 1
    simp only [Fintype.sum_option,w,p,Option.elim_none,Option.elim_some,
      smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,smul_add,smul_smul,
      ← Finset.smul_sum,sub_smul,one_smul,M]
    simp only [Finset.smul_sum,smul_smul]
    abel

/-- The affine axis deletion is open. The ordinary state's regular
exterior is just its original open domain. -/
theorem regularExterior_isOpen {n : ℕ} (X : Polyhedron n)
    (axis : Option (Finset (PL.𝔼 X.m))) (σ : X.K.faces)
    (O : Set (PL.𝔼 n)) (hO : IsOpen O) :
    IsOpen (regularExterior X axis σ O) := by
  classical
  cases axis with
  | none => exact hO
  | some τ =>
    simp only [regularExterior]
    split_ifs
    · exact hO.sdiff ((AffineSubspace.isClosed_direction_iff _).mp (Submodule.isClosed_of_finiteDimensional _))
    · exact hO

theorem immExterior_sub {n : ℕ} (X : Polyhedron n)
    (axis : Option (Finset (PL.𝔼 X.m))) (σ : X.K.faces) (O : Set (PL.𝔼 n)) :
    immExterior X axis σ O ⊆ regularExterior X axis σ O := by
  classical
  cases axis with
  | none => exact fun _ h => h
  | some τ =>
    intro y hy
    unfold immExterior at hy
    by_cases h : τ ⊂ σ.val
    · simp only [if_pos h] at hy; exact hy.1
    · simp only [if_neg h] at hy
      unfold regularExterior
      simp only [if_neg h]; exact hy

theorem mem_immExterior {n : ℕ} {X : Polyhedron n}
    {axis : Option (Finset (PL.𝔼 X.m))} {σ : X.K.faces} {O : Set (PL.𝔼 n)} {y : PL.𝔼 n}
    (hy : y ∈ regularExterior X axis σ O) (hs : y ∈ X.chart σ '' simplex σ.val) :
    y ∈ immExterior X axis σ O := by
  classical
  cases axis with
  | none => exact hy
  | some τ =>
    unfold immExterior
    by_cases h : τ ⊂ σ.val
    · simp only [if_pos h]; exact ⟨hy,hs⟩
    · simp only [if_neg h]
      unfold regularExterior at hy
      simp only [if_neg h] at hy; exact hy

theorem immExterior_off {n : ℕ} {X : Polyhedron n} {τ : Finset (PL.𝔼 X.m)} {σ : X.K.faces}
    (h : ¬τ ⊂ σ.val) (O : Set (PL.𝔼 n)) : immExterior X (some τ) σ O = O := by
  classical
  unfold immExterior
  simp only [if_neg h]

end PL
