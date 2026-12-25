module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Maps.Proper.Basic
public import JoinCompact

@[expose] public section

/-! The retraction onto the admissible exterior used in §7. Coverage and
positive exterior weights are explicit geometric hypotheses from §5. -/

noncomputable section
open Set Topology
open scoped BigOperators

namespace PL

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*} [Fintype ι]

/-- A compact admissible exterior has a continuous exterior-argument map.
This works on a relative face (the represented domain need not be open in E). -/
theorem exterior_retraction (p : ι → E) (q : ι → F) (U : E → F)
    (K D : Set E) (hK : IsCompact K) (hKD : K ⊆ D) (hU : Continuous U)
    (hmarks : ∀ i j, ‖q i - q j‖ ≤ ‖p i - p j‖)
    (c : ℝ) (hc₀ : 0 ≤ c) (hc₁ : c < 1)
    (hshort : ∀ x ∈ K, ∀ y ∈ K, ‖U x - U y‖ ≤ c * ‖x - y‖)
    (hadm : ∀ y ∈ K, ∀ i, ‖U y - q i‖ ≤ ‖y - p i‖)
    (hcover : ∀ x ∈ D, ∃ J : MarkedJoin p q U, J.y ∈ K ∧ J.point = x)
    (hpositive : ∀ J : MarkedJoin p q U, J.y ∈ K → J.point ∈ D → 0 < J.weight none) :
    ∃ r : C(D, K), (∀ y : K, r ⟨y.val, hKD y.property⟩ = y) ∧
      ∀ (x : D) (J : MarkedJoin p q U), J.y ∈ K → J.point = x.val →
        (r x).val = J.y := by
  classical
  let J₀ : D → MarkedJoin p q U := fun x ↦ (hcover x.val x.property).choose
  have hJ₀K (x : D) : (J₀ x).y ∈ K := (hcover x.val x.property).choose_spec.1
  have hJ₀point (x : D) : (J₀ x).point = x.val := (hcover x.val x.property).choose_spec.2
  let r : D → K := fun x ↦ ⟨(J₀ x).y, hJ₀K x⟩
  have huniq (x : D) (J : MarkedJoin p q U) (hy : J.y ∈ K) (hx : J.point = x.val) :
      (r x).val = J.y := by
    exact (J₀ x).exterior_unique J hmarks c hc₀ hc₁
      (hshort _ (hJ₀K x) _ hy)
      (hpositive _ (hJ₀K x) (by rw [hJ₀point x]; exact x.property))
      (hpositive _ hy (by rw [hx]; exact x.property)) ((hJ₀point x).trans hx.symm)
  let G := (fun z : E × (Option ι → ℝ) ↦ (joinProjection p z, z.1)) ''
      joinParameters p q U K
  have hG : IsClosed G := ((joinParameters_compact p q U K hK hU).image
    ((joinProjection_continuous p).prodMk continuous_fst)).isClosed
  let v : D × K → E × E := fun z ↦ (z.1.val, z.2.val)
  have hv : Continuous v := (continuous_subtypeVal.comp continuous_fst).prodMk
    (continuous_subtypeVal.comp continuous_snd)
  have hgraph : r.graph = v ⁻¹' G := by
    ext z
    constructor
    · intro hz
      change r z.1 = z.2 at hz
      refine ⟨((J₀ z.1).y, (J₀ z.1).weight), (J₀ z.1).mem_joinParameters K (hJ₀K z.1), ?_⟩
      exact Prod.ext ((J₀ z.1).projection_eq.trans (hJ₀point z.1)) (congrArg Subtype.val hz)
    · rintro ⟨w, hw, hwz⟩
      let J := joinOfParameters p q U K w hw
      have hJp : J.point = z.1.val := J.projection_eq.symm.trans (congrArg Prod.fst hwz)
      change r z.1 = z.2
      exact Subtype.ext ((huniq z.1 J hw.1 hJp).trans (congrArg Prod.snd hwz))
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hr : Continuous r := continuous_of_isClosed_graph (by rw [hgraph]; exact hG.preimage hv)
  refine ⟨⟨r, hr⟩, ?_, huniq⟩
  intro y
  let J : MarkedJoin p q U :=
    { y := y.val
      weight := fun i ↦ if i = none then 1 else 0
      nonneg := fun i ↦ by split_ifs <;> norm_num
      total := by simp
      admissible := hadm y y.property
      contact := fun i hi ↦ by simp at hi
      rigid := fun i j hi hj ↦ by simp at hi }
  have hJp : J.point = y.val := by simp [J, MarkedJoin.point, barycenter, MarkedJoin.source]
  exact Subtype.ext (huniq ⟨y.val, hKD y.property⟩ J y.property hJp)

/-- The last step in §7: contract the relative face and then retract the
straight segments to its admissible exterior. -/
theorem convex_retract_contractible (K D : Set E) (hKD : K ⊆ D)
    (hD : Convex ℝ D) (hK : K.Nonempty) (r : C(D, K))
    (hr : ∀ y : K, r ⟨y.val, hKD y.property⟩ = y) : ContractibleSpace K := by
  obtain ⟨a, ha⟩ := hK
  let a₀ : K := ⟨a, ha⟩
  refine (contractible_iff_id_nullhomotopic K).2 ⟨a₀, ?_⟩
  let H : unitInterval × K → D := fun p ↦
    ⟨(1 - p.1.val) • p.2.val + p.1.val • a,
      hD (hKD p.2.property) (hKD ha) (sub_nonneg.mpr p.1.property.2)
        p.1.property.1 (by ring)⟩
  have hH : Continuous H := by unfold H; fun_prop
  refine ⟨⟨⟨fun p ↦ r (H p), r.continuous.comp hH⟩, ?_, ?_⟩⟩
  · intro y
    have he : H (0, y) = ⟨y.val, hKD y.property⟩ := by apply Subtype.ext; simp [H]
    simpa [he] using hr y
  · intro y
    have he : H (1, y) = ⟨a, hKD ha⟩ := by apply Subtype.ext; simp [H]
    simpa [he, a₀] using hr a₀

end PL
