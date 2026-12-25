module

public import JoinCoverage

@[expose] public section

open Set Metric Topology
open scoped BigOperators
namespace PL

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι]

/-- Compactness of the simultaneous join construction with a varying
exterior formula. Approximation is needed only at the exterior point
of each witness, and no derivative or uniform slope control is needed.
In particular, coverage by strictly short smooth regularizations
passes to a piecewise-isometric limit. -/
theorem markedJoin_limit_of_approximate_coverage
    (p : ι → E) (q : ι → F) (U : E → F)
    (K : Set E) (hK : IsCompact K) (hU : ContinuousOn U K) (x : E)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (V : E → F) (J : MarkedJoin p q V),
      J.y ∈ K ∧ J.point = x ∧ ‖V J.y - U J.y‖ < ε) :
    ∃ J : MarkedJoin p q U, J.y ∈ K ∧ J.point = x := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hU
  let B : Set (Option ι → ℝ) := Set.pi univ (fun _ => Icc (0:ℝ) 1)
  have hB : IsCompact B := isCompact_univ_pi (fun _ => isCompact_Icc)
  let g : (K × (Option ι → ℝ) × F) → E × (Option ι → ℝ) := fun z => (z.1.val,z.2.1)
  have hg : Continuous g := (continuous_subtypeVal.comp continuous_fst).prodMk
    (continuous_fst.comp continuous_snd)
  let A : Set (K × (Option ι → ℝ) × F) := {z | ∑ i, z.2.1 i = 1}
  let D (i : ι) : Set (K × (Option ι → ℝ) × F) := {z | ‖z.2.2-q i‖ ≤ ‖z.1.val-p i‖}
  let C (i : ι) : Set (K × (Option ι → ℝ) × F) :=
    {z | z.2.1 (some i)*(‖z.2.2-q i‖-‖z.1.val-p i‖) = 0}
  let R (i j : ι) : Set (K × (Option ι → ℝ) × F) :=
    {z | z.2.1 (some i)*z.2.1 (some j)*(‖p i-p j‖-‖q i-q j‖) = 0}
  let X : Set (K × (Option ι → ℝ) × F) := {z | joinProjection p (g z) = x}
  have hA : IsClosed A := by apply isClosed_eq _ continuous_const; fun_prop
  have hY : Continuous (fun z : (K × (Option ι → ℝ) × F) => z.2.2) := continuous_snd.comp continuous_snd
  have hy : Continuous (fun z : (K × (Option ι → ℝ) × F) => z.1.val) := continuous_subtypeVal.comp continuous_fst
  have hD (i : ι) : IsClosed (D i) := isClosed_le (hY.sub continuous_const).norm (hy.sub continuous_const).norm
  have hC (i : ι) : IsClosed (C i) := isClosed_eq
    (((continuous_apply (some i)).comp (continuous_fst.comp continuous_snd)).mul
      ((hY.sub continuous_const).norm.sub (hy.sub continuous_const).norm)) continuous_const
  have hR (i j : ι) : IsClosed (R i j) := by apply isClosed_eq _ continuous_const; fun_prop
  have hX : IsClosed X := isClosed_eq ((joinProjection_continuous p).comp hg) continuous_const
  let Z : Set (K × (Option ι → ℝ) × F) := (univ ×ˢ (B ×ˢ closedBall (0:F) (M+1))) ∩
    (A ∩ ((⋂ i, D i) ∩ ((⋂ i, C i) ∩ ((⋂ i, ⋂ j, R i j) ∩ X))))
  have hZ : IsCompact Z := (isCompact_univ.prod (hB.prod (isCompact_closedBall _ _))).inter_right
    (hA.inter ((isClosed_iInter hD).inter ((isClosed_iInter hC).inter
      ((isClosed_iInter fun i => isClosed_iInter (hR i)).inter hX))))
  have hz (z : (K × (Option ι → ℝ) × F)) : z ∈ Z ↔ z.2.2 ∈ closedBall (0:F) (M+1) ∧
      g z ∈ joinParameters p q (fun _ => z.2.2) K ∧ joinProjection p (g z) = x := by
    rcases z with ⟨y,w,Y⟩
    simp [Z,g,joinParameters,B,A,D,C,R,X,Set.mem_prod,and_assoc,Pi.le_def,forall_and]
    tauto
  let e : (K × (Option ι → ℝ) × F) → ℝ := fun z => ‖z.2.2-U z.1.val‖
  have he : Continuous e := ((continuous_snd.comp continuous_snd).sub
    ((continuousOn_iff_continuous_domRestrict.mp hU).comp continuous_fst)).norm
  have hwitness (ε : ℝ) (hε : 0 < ε) : ∃ z ∈ Z, e z < ε := by
    obtain ⟨V,J,hy,hx,herr⟩ := happrox (min ε 1) (lt_min hε zero_lt_one)
    let z : (K × (Option ι → ℝ) × F) := (⟨J.y,hy⟩,J.weight,V J.y)
    have hbd : ‖V J.y‖ ≤ M+1 := calc
      _ = ‖(V J.y-U J.y)+U J.y‖ := by rw [sub_add_cancel]
      _ ≤ ‖V J.y-U J.y‖ + ‖U J.y‖ := norm_add_le _ _
      _ ≤ M+1 := by linarith [herr.trans_le (min_le_right ε 1),hM J.y hy]
    have hj : g z ∈ joinParameters p q (fun _ => z.2.2) K := by
      simpa [g,z,joinParameters] using (J.mem_joinParameters K hy)
    exact ⟨z,(hz z).mpr ⟨by simpa [z,mem_closedBall,dist_zero_right] using hbd,
      hj, J.projection_eq.trans hx⟩,herr.trans_le (min_le_left ε 1)⟩
  obtain ⟨z,hzZ,hmin⟩ := hZ.exists_isMinOn (by
    obtain ⟨w,hw,_⟩ := hwitness 1 zero_lt_one
    exact ⟨w,hw⟩) he.continuousOn
  have he0 : e z = 0 := by
    by_contra hne
    have hpos : 0 < e z := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    obtain ⟨w,hw,helt⟩ := hwitness (e z) hpos
    exact (not_lt_of_ge (hmin hw)) helt
  have hval : z.2.2 = U z.1.val := sub_eq_zero.mp (norm_eq_zero.mp he0)
  obtain ⟨_,hj,hx⟩ := (hz z).mp hzZ
  have hj' : g z ∈ joinParameters p q U K := by
    simpa [g,joinParameters,hval] using hj
  let J := joinOfParameters p q U K (g z) hj'
  exact ⟨J,z.1.property,J.projection_eq.symm.trans hx⟩

end PL
