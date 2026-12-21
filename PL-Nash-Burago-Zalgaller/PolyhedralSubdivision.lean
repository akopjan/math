module

public import Preparation
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

@[expose] public section

open Set Topology Metric Geometry

namespace PL

section CommonCover

/-- A locally injective continuous map on a compact space admits a finite
open cover on each member of which it is injective. -/
theorem common_open_cover_of_locallyInjective {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : IsLocallyInjective f) :
    ∃ (k : ℕ) (U : Fin k → Set X),
      (∀ i, IsOpen (U i)) ∧ (univ : Set X) ⊆ ⋃ i, U i ∧ ∀ i, (U i).InjOn f := by
  choose U hUopen hxU hUinj using hf
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUopen (fun x _ ↦ mem_iUnion.mpr ⟨x, hxU x⟩)
  let e := s.equivFin
  refine ⟨s.card, fun i ↦ U (e.symm i).1, fun i ↦ hUopen _, ?_, fun i ↦ hUinj _⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs hx)
  exact mem_iUnion.mpr ⟨e ⟨y, hy⟩, by simpa using hxy⟩

end CommonCover

section AffineExtension

/-- Every linear isometry from a subspace `S` of `𝔼 n` into `𝔼 N` (`n ≤ N`)
extends to a linear isometry `𝔼 n →ₗᵢ[ℝ] 𝔼 N`. -/
theorem linearIsometry_extend {n N : ℕ} (hle : n ≤ N)
    (S : Submodule ℝ (𝔼 n)) (L : S →ₗᵢ[ℝ] 𝔼 N) :
    ∃ L' : 𝔼 n →ₗᵢ[ℝ] 𝔼 N, ∀ x : S, L' x.1 = L x := by
  classical
  have hrankS : Module.finrank ℝ S = Module.finrank ℝ (LinearMap.range L.toLinearMap) :=
    (L.toLinearMap.finrank_range_of_inj L.injective).symm
  have hrankn : Module.finrank ℝ S + Module.finrank ℝ Sᗮ = n := by
    simpa [finrank_euclideanSpace_fin] using S.finrank_add_finrank_orthogonal
  have hrankN : Module.finrank ℝ (LinearMap.range L.toLinearMap) +
      Module.finrank ℝ (LinearMap.range L.toLinearMap)ᗮ = N := by
    simpa [finrank_euclideanSpace_fin] using
      (LinearMap.range L.toLinearMap).finrank_add_finrank_orthogonal
  have hle_perp : Module.finrank ℝ Sᗮ ≤ Module.finrank ℝ (LinearMap.range L.toLinearMap)ᗮ := by
    omega
  let b1 := stdOrthonormalBasis ℝ Sᗮ
  let b2 := stdOrthonormalBasis ℝ (LinearMap.range L.toLinearMap)ᗮ
  let inclMap : EuclideanSpace ℝ (Fin (Module.finrank ℝ Sᗮ)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ (LinearMap.range L.toLinearMap)ᗮ)) :=
    { toFun := fun v ↦ WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ (LinearMap.range L.toLinearMap)ᗮ) ↦
        if h : i.1 < Module.finrank ℝ Sᗮ then v ⟨i.1, h⟩ else 0)
      map_add' := fun u v ↦ by ext i; simp; split_ifs <;> simp
      map_smul' := fun c u ↦ by ext i; simp }
  let incl : EuclideanSpace ℝ (Fin (Module.finrank ℝ Sᗮ)) →ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ (LinearMap.range L.toLinearMap)ᗮ)) :=
    { toLinearMap := inclMap
      norm_map' := fun v ↦ by
        simp only [inclMap, LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.norm_eq,
          Real.norm_eq_abs, sq_abs]
        congr 1
        have hite : ∀ i : Fin (Module.finrank ℝ (LinearMap.range L.toLinearMap)ᗮ),
            (if h : i.1 < Module.finrank ℝ Sᗮ then v ⟨i.1, h⟩ else 0) ^ 2 =
            if h : i.1 < Module.finrank ℝ Sᗮ then v ⟨i.1, h⟩ ^ 2 else 0 := by
          intro i; split_ifs <;> simp
        simp_rw [hite]
        rw [← Finset.sum_subset (Finset.filter (fun i : Fin (Module.finrank ℝ (LinearMap.range L.toLinearMap)ᗮ) ↦ i.1 < Module.finrank ℝ Sᗮ) Finset.univ).subset_univ]
        · rw [Finset.sum_bij (fun i _ ↦ Fin.castLE hle_perp i)]
          · intro i _; simp [Fin.isLt]
          · intro i j _ _ h; exact Fin.ext (Fin.mk.inj h)
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro i _; simp [Fin.isLt]
        · intro i _ hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp [hi] }
  let Lperp : Sᗮ →ₗᵢ[ℝ] (LinearMap.range L.toLinearMap)ᗮ :=
    b2.repr.symm.toLinearIsometry.comp (incl.comp b1.repr.toLinearIsometry)
  have : S.HasOrthogonalProjection := inferInstance
  have : Sᗮ.HasOrthogonalProjection := inferInstance
  let pS := S.orthogonalProjectionOnto
  let pSperp := Sᗮ.orthogonalProjectionOnto
  let Lmap : 𝔼 n →ₗ[ℝ] 𝔼 N :=
    (L.toLinearMap.comp pS.toLinearMap) +
      ((LinearMap.range L.toLinearMap)ᗮ.subtype.comp
        (Lperp.toLinearMap.comp pSperp.toLinearMap))
  refine ⟨⟨Lmap, fun x ↦ ?_⟩, fun x ↦ ?_⟩
  · have hinner : inner ℝ (L (pS x))
        ((Lperp (pSperp x) : (LinearMap.range L.toLinearMap)ᗮ) : 𝔼 N) = 0 := by
      have h1 : L (pS x) ∈ LinearMap.range L.toLinearMap := ⟨_, rfl⟩
      have h2 := (Lperp (pSperp x)).2
      exact (Submodule.mem_orthogonal _ _).mp h2 _ h1
    have hsqx : ‖x‖ ^ 2 = ‖pS x‖ ^ 2 + ‖pSperp x‖ ^ 2 :=
      Submodule.norm_sq_eq_add_norm_sq_projection x S
    have hsq : ‖Lmap x‖ ^ 2 = ‖x‖ ^ 2 := by
      change ‖L (pS x) + (Lperp (pSperp x) : 𝔼 N)‖ ^ 2 = ‖x‖ ^ 2
      have hn : ‖(Lperp (pSperp x) : 𝔼 N)‖ = ‖pSperp x‖ := Lperp.norm_map _
      rw [norm_add_sq_real, hinner, mul_zero, add_zero, L.norm_map, hn]
      exact hsqx.symm
    nlinarith [norm_nonneg (Lmap x), norm_nonneg x]
  · have hx1 : pS x.1 = x := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x
    have hx2 : pSperp x.1 = 0 :=
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (S.le_orthogonal_orthogonal x.2)
    simp [Lmap, hx1, hx2]

/-- Every affine map on `𝔼 n` that is isometric on a nonempty affine subspace `P`
extends from `P` to an affine isometry `𝔼 n →ᵃ[ℝ] 𝔼 N` when `n ≤ N`. -/
theorem affineIsometry_extend {n N : ℕ} (hle : n ≤ N)
    (P : AffineSubspace ℝ (𝔼 n)) [Nonempty P]
    (A : P →ᵃ[ℝ] 𝔼 N) (hA : Isometry A) :
    ∃ A' : 𝔼 n →ᵃ[ℝ] 𝔼 N, Isometry A' ∧ ∀ x : P, A' x.1 = A x := by
  obtain ⟨p₀⟩ := ‹Nonempty P›
  let L : P.direction →ₗᵢ[ℝ] 𝔼 N :=
    { toLinearMap := A.linear
      norm_map' := fun v ↦ by
        have h := hA.dist_eq p₀ (v +ᵥ p₀)
        rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm] at h
        have h1 : A p₀ - A (v +ᵥ p₀) = -(A.linear v) := by
          rw [A.map_vadd, vadd_eq_add]; abel
        have h2 : (p₀ : 𝔼 n) - (v +ᵥ p₀ : P).1 = -v.1 := by
          change (p₀ : 𝔼 n) - (v.1 + (p₀ : 𝔼 n)) = -v.1; abel
        rw [h1, h2, norm_neg, norm_neg] at h
        exact h }
  obtain ⟨L', hL'⟩ := linearIsometry_extend hle P.direction L
  let A' : 𝔼 n →ᵃ[ℝ] 𝔼 N :=
    { toFun := fun x ↦ A p₀ + L' (x - p₀.1)
      linear := L'.toLinearMap
      map_vadd' := fun x v ↦ by
        simp only [vadd_eq_add, add_sub_assoc, map_add]
        change A p₀ + (L' v + L' (x - p₀.1)) = L' v + (A p₀ + L' (x - p₀.1))
        abel }
  refine ⟨A', Isometry.of_dist_eq fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [dist_eq_norm, dist_eq_norm]
    have hsub : A' x - A' y = L' (x - y) := by
      change (A p₀ + L' (x - p₀.1)) - (A p₀ + L' (y - p₀.1)) = L' (x - y)
      rw [add_sub_add_left_eq_sub, ← map_sub L', sub_sub_sub_cancel_right]
    rw [hsub, L'.norm_map]
  · have hmem : x.1 - p₀.1 ∈ P.direction := AffineSubspace.vsub_mem_direction x.2 p₀.2
    change A p₀ + L' (x.1 - p₀.1) = A x
    rw [hL' (⟨x.1 - p₀.1, hmem⟩ : P.direction)]
    have hA' : A x = A ((⟨x.1 - p₀.1, hmem⟩ : P.direction) +ᵥ p₀) := by
      congr 1; ext; simp
    rw [hA', A.map_vadd, vadd_eq_add, add_comm]
    rfl

/-- In positive codimension `n < N`, any linear map `A : 𝔼 n →ₗ[ℝ] 𝔼 N` has a
unit vector `e : 𝔼 N` orthogonal to its entire range (used for normal-bundle
framing and corrugation waves in §7). -/
theorem exists_unit_orthogonal_of_lt {n N : ℕ} (hcodim : n < N)
    (A : 𝔼 n →ₗ[ℝ] 𝔼 N) :
    ∃ e : 𝔼 N, ‖e‖ = 1 ∧ ∀ x : 𝔼 n, inner ℝ (A x) e = 0 := by
  let R := LinearMap.range A
  have hle : Module.finrank ℝ R ≤ n := by
    have := LinearMap.finrank_range_le A
    simpa [finrank_euclideanSpace_fin] using this
  have hadd : Module.finrank ℝ R + Module.finrank ℝ Rᗮ = N := by
    simpa [finrank_euclideanSpace_fin] using R.finrank_add_finrank_orthogonal
  have hpos : 0 < Module.finrank ℝ Rᗮ := by omega
  have hne : ∃ v ∈ Rᗮ, v ≠ 0 := by
    by_contra h
    push_neg at h
    have hbot : Rᗮ = ⊥ := by
      ext v
      simp only [Submodule.mem_bot]
      exact ⟨fun hv ↦ h v hv, fun hv ↦ hv ▸ Rᗮ.zero_mem⟩
    rw [hbot, finrank_bot] at hpos
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := hne
  refine ⟨‖v‖⁻¹ • v, ?_, fun x ↦ ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  · rw [inner_smul_right]
    have h0 : inner ℝ (A x) v = 0 := (Submodule.mem_orthogonal R v).mp hv_mem (A x) ⟨x, rfl⟩
    rw [h0, mul_zero]

end AffineExtension

end PL
