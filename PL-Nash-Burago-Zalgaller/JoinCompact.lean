module

public import JoinGeometry

@[expose] public section

open Set
open scoped BigOperators
namespace PL

section CompactJoins

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι : Type*} [Fintype ι]

/-- A closed description of the allowed parameters, including the limiting
case of zero exterior weight. The two equations encode active contacts and
rigidity of the positive-weight marks. -/
def joinParameters (p : ι → E) (q : ι → F) (U : E → F) (K : Set E) :
    Set (E × (Option ι → ℝ)) :=
  {z | z.1 ∈ K ∧ (∀ i, z.2 i ∈ Icc (0:ℝ) 1) ∧
    (∑ i, z.2 i = 1) ∧
    (∀ i, ‖U z.1-q i‖ ≤ ‖z.1-p i‖) ∧
    (∀ i, z.2 (some i)*(‖U z.1-q i‖-‖z.1-p i‖) = 0) ∧
    (∀ i j, z.2 (some i)*z.2 (some j)*(‖p i-p j‖-‖q i-q j‖) = 0)}

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
theorem joinParameters_compact (p : ι → E) (q : ι → F) (U : E → F)
    (K : Set E) (hK : IsCompact K) (hU : Continuous U) :
    IsCompact (joinParameters p q U K) := by
  classical
  let B : Set (Option ι → ℝ) := Set.pi univ (fun _ => Icc (0:ℝ) 1)
  have hB : IsCompact B := isCompact_univ_pi (fun _ => isCompact_Icc)
  let A : Set (E × (Option ι → ℝ)) := {z | ∑ i, z.2 i = 1}
  let D (i : ι) : Set (E × (Option ι → ℝ)) :=
    {z | ‖U z.1-q i‖ ≤ ‖z.1-p i‖}
  let C (i : ι) : Set (E × (Option ι → ℝ)) :=
    {z | z.2 (some i)*(‖U z.1-q i‖-‖z.1-p i‖) = 0}
  let R (i j : ι) : Set (E × (Option ι → ℝ)) :=
    {z | z.2 (some i)*z.2 (some j)*(‖p i-p j‖-‖q i-q j‖) = 0}
  have hA : IsClosed A := by
    apply isClosed_eq _ continuous_const
    fun_prop
  have hD : ∀ i, IsClosed (D i) := by
    intro i
    apply isClosed_le <;> fun_prop
  have hC : ∀ i, IsClosed (C i) := by
    intro i
    apply isClosed_eq _ continuous_const
    fun_prop
  have hR : ∀ i j, IsClosed (R i j) := by
    intro i j
    apply isClosed_eq _ continuous_const
    fun_prop
  have he : joinParameters p q U K =
      (K ×ˢ B) ∩ (A ∩ ((⋂ i, D i) ∩ ((⋂ i, C i) ∩ (⋂ i, ⋂ j, R i j)))) := by
    ext z
    simp [joinParameters, B, A, D, C, R, and_assoc, Pi.le_def, forall_and]
  rw [he]
  exact (hK.prod hB).inter_right
    (hA.inter ((isClosed_iInter hD).inter
      ((isClosed_iInter hC).inter (isClosed_iInter fun i => isClosed_iInter (hR i)))))

/-- Recover an actual marked join from its closed parameter equations. -/
def joinOfParameters (p : ι → E) (q : ι → F) (U : E → F)
    (K : Set E) (z : E × (Option ι → ℝ))
    (hz : z ∈ joinParameters p q U K) : MarkedJoin p q U where
  y := z.1
  weight := z.2
  nonneg i := (hz.2.1 i).1
  total := hz.2.2.1
  admissible := hz.2.2.2.1
  contact i hi := sub_eq_zero.mp ((mul_eq_zero.mp (hz.2.2.2.2.1 i)).resolve_left hi.ne')
  rigid i j hi hj := sub_eq_zero.mp
    ((mul_eq_zero.mp (hz.2.2.2.2.2 i j)).resolve_left (mul_pos hi hj).ne')

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
theorem MarkedJoin.mem_joinParameters {p : ι → E} {q : ι → F} {U : E → F}
    (J : MarkedJoin p q U) (K : Set E) (hy : J.y ∈ K) :
    (J.y,J.weight) ∈ joinParameters p q U K := by
  classical
  refine ⟨hy, ?_, J.total, J.admissible, ?_, ?_⟩
  · intro i
    refine ⟨J.nonneg i, ?_⟩
    rw [← J.total]
    exact Finset.single_le_sum (fun j _ => J.nonneg j) (Finset.mem_univ i)
  · intro i
    by_cases h : 0 < J.weight (some i)
    · rw [J.contact i h, sub_self, mul_zero]
    · have hz := le_antisymm (le_of_not_gt h) (J.nonneg (some i))
      simp [hz]
  · intro i j
    by_cases hi : 0 < J.weight (some i)
    · by_cases hj : 0 < J.weight (some j)
      · rw [J.rigid i j hi hj, sub_self, mul_zero]
      · have hz := le_antisymm (le_of_not_gt hj) (J.nonneg (some j))
        simp [hz]
    · have hz := le_antisymm (le_of_not_gt hi) (J.nonneg (some i))
      simp [hz]

/-- The source projection of the compact parameter set. -/
def joinProjection (p : ι → E) (z : E × (Option ι → ℝ)) : E :=
  z.2 none • z.1 + ∑ i, z.2 (some i) • p i

theorem joinProjection_continuous (p : ι → E) : Continuous (joinProjection p) := by
  unfold joinProjection
  fun_prop

omit [InnerProductSpace ℝ F] in
theorem MarkedJoin.projection_eq {p : ι → E} {q : ι → F} {U : E → F}
    (J : MarkedJoin p q U) : joinProjection p (J.y,J.weight) = J.point := by
  classical
  simp [joinProjection, MarkedJoin.point, barycenter, Fintype.sum_option, MarkedJoin.source]

/-- The set of represented points, allowing zero exterior weights, is compact.
This proves the closed-image step of the covering argument in §5. -/
theorem compact_join_domain (p : ι → E) (q : ι → F) (U : E → F)
    (K : Set E) (hK : IsCompact K) (hU : Continuous U) :
    IsCompact {x : E | ∃ J : MarkedJoin p q U, J.y ∈ K ∧ J.point = x} := by
  have he : {x : E | ∃ J : MarkedJoin p q U, J.y ∈ K ∧ J.point = x} =
      joinProjection p '' joinParameters p q U K := by
    ext x
    constructor
    · rintro ⟨J,hy,hx⟩
      exact ⟨(J.y,J.weight), J.mem_joinParameters K hy, J.projection_eq.trans hx⟩
    · rintro ⟨z,hz,rfl⟩
      let J := joinOfParameters p q U K z hz
      refine ⟨J,hz.1,?_⟩
      exact J.projection_eq.symm
  rw [he]
  exact (joinParameters_compact p q U K hK hU).image (joinProjection_continuous p)

end CompactJoins
end PL
