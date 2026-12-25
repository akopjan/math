module

public import SimultaneousJoin

@[expose] public section

open Set Topology
open scoped BigOperators
namespace PL

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι : Type*} [Fintype ι]

/-- Compactness only needs continuity on the compact exterior, not on the
arbitrary continuation of the formula outside its domain. -/
theorem compact_join_domain_on (p : ι → E) (q : ι → F) (U : E → F)
    (K : Set E) (hK : IsCompact K) (hU : ContinuousOn U K) :
    IsCompact {x : E | ∃ J : MarkedJoin p q U, J.y ∈ K ∧ J.point = x} := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let B : Set (Option ι → ℝ) := Set.pi univ (fun _ => Icc (0:ℝ) 1)
  have hB : IsCompact B := isCompact_univ_pi (fun _ => isCompact_Icc)
  let A : Set (K × (Option ι → ℝ)) := {z | ∑ i, z.2 i = 1}
  let D (i : ι) : Set (K × (Option ι → ℝ)) :=
    {z | ‖U z.1.val-q i‖ ≤ ‖z.1.val-p i‖}
  let C (i : ι) : Set (K × (Option ι → ℝ)) :=
    {z | z.2 (some i)*(‖U z.1.val-q i‖-‖z.1.val-p i‖) = 0}
  let R (i j : ι) : Set (K × (Option ι → ℝ)) :=
    {z | z.2 (some i)*z.2 (some j)*(‖p i-p j‖-‖q i-q j‖) = 0}
  have hU' : Continuous (fun y : K => U y.val) := continuousOn_iff_continuous_domRestrict.mp hU
  have hU'' : Continuous (fun z : K × (Option ι → ℝ) => U z.1.val) := hU'.comp continuous_fst
  have hA : IsClosed A := by
    apply isClosed_eq _ continuous_const
    fun_prop
  have hD : ∀ i, IsClosed (D i) := by
    intro i
    exact isClosed_le ((hU''.sub continuous_const).norm) (by fun_prop)
  have hC : ∀ i, IsClosed (C i) := by
    intro i
    exact isClosed_eq ((continuous_apply (some i) |>.comp continuous_snd).mul
      ((hU''.sub continuous_const).norm.sub (by fun_prop))) continuous_const
  have hR : ∀ i j, IsClosed (R i j) := by
    intro i j
    apply isClosed_eq _ continuous_const
    fun_prop
  let Z : Set (K × (Option ι → ℝ)) :=
    (univ ×ˢ B) ∩ (A ∩ ((⋂ i, D i) ∩ ((⋂ i, C i) ∩ (⋂ i, ⋂ j, R i j))))
  have hZ : IsCompact Z := (isCompact_univ.prod hB).inter_right
    (hA.inter ((isClosed_iInter hD).inter
      ((isClosed_iInter hC).inter (isClosed_iInter fun i => isClosed_iInter (hR i)))))
  let g : K × (Option ι → ℝ) → E × (Option ι → ℝ) := fun z => (z.1.val,z.2)
  have hg : Continuous g := (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd
  have hz (z : K × (Option ι → ℝ)) : z ∈ Z ↔ g z ∈ joinParameters p q U K := by
    simp [Z,g,joinParameters,B,A,D,C,R,and_assoc,Pi.le_def,forall_and]
  have he : {x : E | ∃ J : MarkedJoin p q U, J.y ∈ K ∧ J.point = x} =
      (joinProjection p ∘ g) '' Z := by
    ext x
    constructor
    · rintro ⟨J,hy,hx⟩
      refine ⟨(⟨J.y,hy⟩,J.weight),(hz _).mpr (J.mem_joinParameters K hy),?_⟩
      exact J.projection_eq.trans hx
    · rintro ⟨z,hz',rfl⟩
      let J := joinOfParameters p q U K (g z) ((hz z).mp hz')
      exact ⟨J,z.1.property,J.projection_eq.symm⟩
  rw [he]
  exact hZ.image ((joinProjection_continuous p).comp hg)

/-- Only local existence is needed for coverage: the compact image is
relatively closed and locally open. No local homeomorphism, fiber count,
global inverse, or ambient openness of the face is required. -/
theorem relative_coverage_of_local {T : Type*} [TopologicalSpace T]
    (S D : Set T) (hS : IsPreconnected S) (hD : IsClosed D)
    (hb : (S ∩ D).Nonempty)
    (hloc : ∀ x ∈ S ∩ D, ∃ V : Set T, IsOpen V ∧ x ∈ V ∧ S ∩ V ⊆ D) :
    S ⊆ D := by
  let U : Set T := ⋃₀ {V : Set T | IsOpen V ∧ S ∩ V ⊆ D}
  have hU : IsOpen U := isOpen_sUnion fun V hV => hV.1
  have hsub : S ∩ U ⊆ D := by
    rintro x ⟨hxS,hxU⟩
    obtain ⟨V,hV,hxV⟩ := mem_sUnion.mp hxU
    exact hV.2 ⟨hxS,hxV⟩
  have hcov : S ⊆ U ∪ Dᶜ := by
    intro x hx
    by_cases h : x ∈ D
    · obtain ⟨V,hV,hxV,hVD⟩ := hloc x ⟨hx,h⟩
      exact Or.inl (mem_sUnion.mpr ⟨V,⟨hV,hVD⟩,hxV⟩)
    · exact Or.inr h
  intro x hx
  by_contra h
  obtain ⟨b,hbS,hbD⟩ := hb
  have hbU : b ∈ U := (hcov hbS).resolve_right (by simpa using hbD)
  obtain ⟨z,hzS,hzU,hzD⟩ := hS U Dᶜ hU hD.isOpen_compl hcov
    ⟨b,hbS,hbU⟩ ⟨x,hx,h⟩
  exact hzD (hsub ⟨hzS,hzU⟩)

/-- Relative-face version of the global join construction, allowing exterior
formulas defined or short only on their actual compact admissible sets. -/
theorem lemma3_relative_extension {p : ι → E} {q : ι → F} {U : E → F}
    (hmarks : ∀ i j, ‖q i-q j‖ ≤ ‖p i-p j‖)
    (K : Set E) (hK : IsCompact K) (hU : LipschitzOnWith 1 U K)
    (S : Set E) (hS : IsPreconnected S)
    (hbase : ∃ J : MarkedJoin p q U, J.y ∈ K ∧ J.point ∈ S)
    (hloc : ∀ J : MarkedJoin p q U, J.y ∈ K → J.point ∈ S →
      ∃ V : Set E, IsOpen V ∧ J.point ∈ V ∧
        ∀ x ∈ S ∩ V, ∃ L : MarkedJoin p q U, L.y ∈ K ∧ L.point = x) :
    ∃ P : closure S → F, LipschitzWith 1 P ∧
      (∀ x ∈ closure S, ∃ J : MarkedJoin p q U, J.y ∈ K ∧ J.point = x) ∧
      ∀ (J : MarkedJoin p q U) (hy : J.y ∈ K) (hx : J.point ∈ closure S),
        P ⟨J.point,hx⟩ = J.image := by
  let D : Set E := {x | ∃ J : MarkedJoin p q U, J.y ∈ K ∧ J.point = x}
  have hD : IsClosed D := (compact_join_domain_on p q U K hK hU.continuousOn).isClosed
  obtain ⟨J,hJK,hJS⟩ := hbase
  have hcover : S ⊆ D := relative_coverage_of_local S D hS hD
    ⟨J.point,hJS,⟨J,hJK,rfl⟩⟩ (by
      rintro x ⟨hx, L,hLK,rfl⟩
      exact hloc L hLK hx)
  have hc : closure S ⊆ D := closure_minimal hcover hD
  classical
  let L (x : closure S) : MarkedJoin p q U := (hc x.property).choose
  have hL (x : closure S) := (hc x.property).choose_spec
  have hshort (J₁ J₂ : MarkedJoin p q U) (h₁ : J₁.y ∈ K) (h₂ : J₂.y ∈ K) :
      ‖J₁.image-J₂.image‖ ≤ ‖J₁.point-J₂.point‖ :=
    J₁.short J₂ hmarks (by simpa [dist_eq_norm] using hU.dist_le_mul J₁.y h₁ J₂.y h₂)
  refine ⟨fun x => (L x).image,?_,hc,?_⟩
  · rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    have h := hshort (L x) (L y) (hL x).1 (hL y).1
    have hx : (L x).point = x.val := (hL x).2
    have hy : (L y).point = y.val := (hL y).2
    rw [hx,hy] at h
    simpa [dist_eq_norm,Subtype.dist_eq] using h
  · intro M hMK hM
    have h := hshort (L ⟨M.point,hM⟩) M (hL _).1 hMK
    rw [(hL ⟨M.point,hM⟩).2,sub_self,norm_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

end PL
