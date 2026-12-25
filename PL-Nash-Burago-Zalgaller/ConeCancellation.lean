module

public import MathlibImports
public import SkeletonState

@[expose] public section

open Set Metric Topology
open scoped BigOperators
namespace PL
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a fixed finite generating list, nonnegative coefficients can
be reduced coordinatewise while keeping their weighted sum. The new
total mass is bounded by the norm of that sum. Crucially the change
is a nonnegative zero-sum combination, not a signed relation. -/
theorem cone_nonnegative_cancellation {ι : Type*} [Fintype ι]
    (p : ι → E) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ι → ℝ, (∀ i, 0 ≤ a i) →
      ∃ b : ι → ℝ, (∀ i, 0 ≤ b i ∧ b i ≤ a i) ∧
        (∑ i, b i • p i) = ∑ i, a i • p i ∧
        ∑ i, b i ≤ C * ‖∑ i, a i • p i‖ := by
  classical
  let V (w : ι → ℝ) : E := ∑ i, w i • p i
  let M (w : ι → ℝ) : ℝ := ∑ i, w i
  have hV : Continuous V := continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  have hM : Continuous M := continuous_finsetSum _ fun i _ => continuous_apply i
  let Q (S : Finset ι) : Set (ι → ℝ) :=
    {w ∈ Icc 0 1 | M w = 1 ∧ ∀ i ∉ S, w i = 0}
  have hQ (S : Finset ι) : IsCompact (Q S) := by
    have hclosed : IsClosed {w : ι → ℝ | M w = 1 ∧ ∀ i ∉ S, w i = 0} := by
      have h : {w : ι → ℝ | M w = 1 ∧ ∀ i ∉ S, w i = 0} =
        {w | M w = 1} ∩ ⋂ i, ⋂ (_ : i ∉ S), {w | w i = 0} := by
          ext w
          simp
      rw [h]
      exact (isClosed_eq hM continuous_const).inter
        (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const)
    exact isCompact_Icc.inter_right hclosed
  let Good := {S : Finset ι | ∀ w ∈ Q S, V w ≠ 0}
  let P : Set (ι → ℝ) := ⋃ S ∈ Good, Q S
  have hP : IsCompact P := (Set.toFinite Good).isCompact_biUnion fun S _ => hQ S
  have hPnonzero (w : ι → ℝ) (hw : w ∈ P) : V w ≠ 0 := by
    obtain ⟨S,hS,hwS⟩ := mem_iUnion₂.mp hw
    exact hS w hwS
  have hgap : ∃ δ > (0 : ℝ), ∀ w ∈ P, δ ≤ ‖V w‖ := by
    by_cases hne : P.Nonempty
    · obtain ⟨w,hw,hmin⟩ := hP.exists_isMinOn hne hV.norm.continuousOn
      exact ⟨‖V w‖,norm_pos_iff.mpr (hPnonzero w hw),fun v hv => hmin hv⟩
    · refine ⟨1,zero_lt_one,?_⟩
      intro w hw
      exact (hne ⟨w,hw⟩).elim
  obtain ⟨δ,hδ,hδP⟩ := hgap
  refine ⟨δ⁻¹,inv_pos.mpr hδ,?_⟩
  intro a ha
  let K : Set (ι → ℝ) := {w ∈ Icc 0 a | V w = V a}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_eq hV continuous_const)
  have haK : a ∈ K := ⟨⟨ha,le_rfl⟩,rfl⟩
  obtain ⟨b,hb,hmin⟩ := hK.exists_isMinOn ⟨a,haK⟩ hM.continuousOn
  have hbnn (i) : 0 ≤ b i := hb.1.1 i
  have hble (i) : b i ≤ a i := hb.1.2 i
  have hsum : V b = V a := hb.2
  let S := Finset.univ.filter fun i => 0 < b i
  have hgood : S ∈ Good := by
    intro w hw hzero
    have hwb (i) : 0 ≤ w i ∧ w i ≤ 1 := ⟨hw.1.1 i,hw.1.2 i⟩
    have hwMass : M w = 1 := hw.2.1
    have hS : S.Nonempty := by
      by_contra! hn
      have he (i) : w i = 0 := hw.2.2 i (fun hi => by rw [hn] at hi; simp at hi)
      simpa [M,he] using hwMass
    obtain ⟨i₀,hi₀,hsmall⟩ := Finset.exists_min_image S b hS
    let t := b i₀
    have ht : 0 < t := (Finset.mem_filter.mp hi₀).2
    let d (i : ι) := b i-t*w i
    have hdnn (i) : 0 ≤ d i := by
      by_cases hi : i ∈ S
      · have h₁ := hsmall i hi
        dsimp [d,t]
        nlinarith [hwb i]
      · rw [show d i = b i by simp [d,hw.2.2 i hi]]
        exact hbnn i
    have hdle (i) : d i ≤ a i := (sub_le_self _ (mul_nonneg ht.le (hwb i).1)).trans (hble i)
    have hdV : V d = V b := by
      dsimp [V,d]
      simp only [sub_smul,Finset.sum_sub_distrib,mul_smul,← Finset.smul_sum]
      change V b - t • V w = V b
      rw [hzero,smul_zero,sub_zero]
    have hdK : d ∈ K := ⟨⟨hdnn,hdle⟩,hdV.trans hsum⟩
    have hMd : M d = M b-t := by
      dsimp [M,d]
      rw [Finset.sum_sub_distrib,← Finset.mul_sum]
      change M b-t*M w = M b-t
      rw [hwMass,mul_one]
    have hmin' : M b ≤ M d := hmin hdK
    linarith
  refine ⟨b,fun i => ⟨hbnn i,hble i⟩,hsum,?_⟩
  have hMb : 0 ≤ M b := Finset.sum_nonneg (fun i _ => hbnn i)
  by_cases hzero : M b = 0
  · change M b ≤ δ⁻¹ * ‖V a‖
    rw [hzero]; positivity
  have hpos : 0 < M b := lt_of_le_of_ne hMb (Ne.symm hzero)
  let w (i : ι) := (M b)⁻¹ * b i
  have hwQ : w ∈ Q S := by
    refine ⟨⟨fun i => mul_nonneg (inv_nonneg.mpr hMb) (hbnn i),fun i => ?_⟩,?_,?_⟩
    · have hi : b i ≤ M b := Finset.single_le_sum (fun j _ => hbnn j) (Finset.mem_univ i)
      change (M b)⁻¹ * b i ≤ 1
      calc
        _ ≤ (M b)⁻¹ * M b := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hMb)
        _ = 1 := inv_mul_cancel₀ hzero
    · change ∑ i, (M b)⁻¹ * b i = 1
      rw [← Finset.mul_sum,show ∑ i, b i = M b from rfl,inv_mul_cancel₀ hzero]
    · intro i hi
      have hbi : b i = 0 := le_antisymm (by
        by_contra! hlt
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩)) (hbnn i)
      simp [w,hbi]
  have hwP : w ∈ P := mem_iUnion₂.mpr ⟨S,hgood,hwQ⟩
  have he : V w = (M b)⁻¹ • V b := by
    dsimp [V,w]
    simp only [mul_smul,Finset.smul_sum]
  have h := hδP w hwP
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hMb),hsum] at h
  change M b ≤ δ⁻¹ * ‖V a‖
  have h' : δ * M b ≤ ‖V a‖ := by
    rw [inv_mul_eq_div] at h
    exact (le_div_iff₀ hpos).mp h
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ hδ).mpr (by simpa [mul_comm] using h')

end
end PL

namespace PL
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A pair of vectors in two fixed finitely generated cones can have
its common part removed. Both remainders are bounded by the size of
the difference. The removed part lies in the intersection of the cones. -/
theorem cone_pair_bounded_representatives {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → E) (q : κ → E) :
    ∃ C > (0 : ℝ), ∀ u ∈ polyhedralCone p, ∀ v ∈ polyhedralCone q,
      ∃ u' ∈ polyhedralCone p, ∃ v' ∈ polyhedralCone q,
        ∃ w ∈ polyhedralCone p ∩ polyhedralCone q,
          u = u'+w ∧ v = v'+w ∧ ‖u'‖+‖v'‖ ≤ C*‖u-v‖ := by
  classical
  let r : ι ⊕ κ → E := Sum.elim p (fun j => -q j)
  obtain ⟨C,hC,hcancel⟩ := cone_nonnegative_cancellation r
  let R := 1+(∑ i, ‖p i‖)+(∑ j, ‖q j‖)
  have hR : 0 < R := by dsimp [R]; positivity
  have hp (i : ι) : ‖p i‖ ≤ R := by
    have h : ‖p i‖ ≤ ∑ j, ‖p j‖ :=
      Finset.single_le_sum (f := fun j => ‖p j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    dsimp [R]
    linarith [Finset.sum_nonneg (s := Finset.univ) (f := fun j => ‖q j‖) (fun _ _ => norm_nonneg _)]
  have hq (j : κ) : ‖q j‖ ≤ R := by
    have h : ‖q j‖ ≤ ∑ k, ‖q k‖ :=
      Finset.single_le_sum (f := fun k => ‖q k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    dsimp [R]
    linarith [Finset.sum_nonneg (s := Finset.univ) (f := fun i => ‖p i‖) (fun _ _ => norm_nonneg _)]
  refine ⟨R*C,mul_pos hR hC,?_⟩
  intro u hu v hv
  obtain ⟨a,ha,hau⟩ := hu
  obtain ⟨b,hb,hbv⟩ := hv
  let w₀ : ι ⊕ κ → ℝ := Sum.elim a b
  have hw₀ (i : ι ⊕ κ) : 0 ≤ w₀ i := by cases i with | inl i => exact ha i | inr j => exact hb j
  obtain ⟨d,hd,he,hdb⟩ := hcancel w₀ hw₀
  let u' := ∑ i, d (Sum.inl i) • p i
  let v' := ∑ j, d (Sum.inr j) • q j
  have hsum (z : ι ⊕ κ → ℝ) :
      ∑ i, z i • r i = (∑ i, z (Sum.inl i) • p i) - (∑ j, z (Sum.inr j) • q j) := by
    rw [Fintype.sum_sum_type]
    simp only [r,Sum.elim_inl,Sum.elim_inr,smul_neg,Finset.sum_neg_distrib,sub_eq_add_neg]
  rw [hsum,hsum] at he
  change u'-v' = (∑ i, a i • p i)-(∑ j, b j • q j) at he
  rw [hau,hbv] at he
  have hsub : ∑ i, w₀ i • r i = u-v := by rw [hsum]; exact congrArg₂ (·-·) hau hbv
  rw [hsub] at hdb
  let w := u-u'
  have hw' : w = v-v' := by
    dsimp [w]
    calc
      u-u' = (u-v)-(u'-v')+(v-v') := by abel
      _ = v-v' := by rw [he,sub_self,zero_add]
  have hwP : w ∈ polyhedralCone p := by
    refine ⟨fun i => a i-d (Sum.inl i),fun i => sub_nonneg.mpr (hd _).2,?_⟩
    simp only [sub_smul,Finset.sum_sub_distrib,hau]
    rfl
  have hwQ : w ∈ polyhedralCone q := by
    refine ⟨fun j => b j-d (Sum.inr j),fun j => sub_nonneg.mpr (hd _).2,?_⟩
    simp only [sub_smul,Finset.sum_sub_distrib,hbv]
    exact hw'.symm
  have hu' : ‖u'‖ ≤ R * ∑ i, d (Sum.inl i) := by
    calc
      _ ≤ ∑ i, ‖d (Sum.inl i) • p i‖ := norm_sum_le _ _
      _ ≤ ∑ i, R * d (Sum.inl i) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hd _).1,mul_comm R]
        exact mul_le_mul_of_nonneg_left (hp i) (hd _).1
      _ = _ := by rw [Finset.mul_sum]
  have hv' : ‖v'‖ ≤ R * ∑ j, d (Sum.inr j) := by
    calc
      _ ≤ ∑ j, ‖d (Sum.inr j) • q j‖ := norm_sum_le _ _
      _ ≤ ∑ j, R * d (Sum.inr j) := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hd _).1,mul_comm R]
        exact mul_le_mul_of_nonneg_left (hq j) (hd _).1
      _ = _ := by rw [Finset.mul_sum]
  refine ⟨u',⟨fun i => d (Sum.inl i),fun i => (hd _).1,rfl⟩,
    v',⟨fun j => d (Sum.inr j),fun j => (hd _).1,rfl⟩,w,⟨hwP,hwQ⟩,?_,?_,?_⟩
  · dsimp [w]; abel
  · rw [hw']; abel
  · rw [Fintype.sum_sum_type] at hdb
    calc
      _ ≤ R * ∑ i, d (Sum.inl i) + R * ∑ j, d (Sum.inr j) := add_le_add hu' hv'
      _ = R * ((∑ i, d (Sum.inl i))+(∑ j, d (Sum.inr j))) := by ring
      _ ≤ R * (C * ‖u-v‖) := mul_le_mul_of_nonneg_left hdb hR.le
      _ = _ := by ring

/-- Changing sector slopes by a small operator norm changes all secants
by a small multiple of the source secant, even when the two original
vectors are very large. Both pairs of slopes must agree on the shared cone. -/
theorem cone_pair_secant_stability {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → E) (q : κ → E) :
    ∃ C > (0 : ℝ), ∀ (A B A' B' : E →L[ℝ] F) (ε : ℝ), 0 ≤ ε →
      ‖A'-A‖ ≤ ε → ‖B'-B‖ ≤ ε →
      Set.EqOn A B (polyhedralCone p ∩ polyhedralCone q) →
      Set.EqOn A' B' (polyhedralCone p ∩ polyhedralCone q) →
      ∀ u ∈ polyhedralCone p, ∀ v ∈ polyhedralCone q,
        ‖(A' u-B' v)-(A u-B v)‖ ≤ C*ε*‖u-v‖ := by
  obtain ⟨C,hC,hrep⟩ := cone_pair_bounded_representatives p q
  refine ⟨C,hC,?_⟩
  intro A B A' B' ε hε hA hB he he' u hu v hv
  obtain ⟨u',hu',v',hv',w,hw,heu,hev,hb⟩ := hrep u hu v hv
  have hEq : (A' u-B' v)-(A u-B v) = (A'-A) u'-(B'-B) v' := by
    rw [heu,hev,map_add,map_add,map_add,map_add,he hw,he' hw]
    change (A' u'+B' w-(B' v'+B' w))-(A u'+B w-(B v'+B w)) =
      (A' u'-A u')-(B' v'-B v')
    abel
  rw [hEq]
  calc
    _ ≤ ‖(A'-A) u'‖+‖(B'-B) v'‖ := norm_sub_le _ _
    _ ≤ ε*‖u'‖+ε*‖v'‖ :=
      add_le_add ((A'-A).le_opNorm u' |>.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
        ((B'-B).le_opNorm v' |>.trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _)))
    _ = ε*(‖u'‖+‖v'‖) := by ring
    _ ≤ ε*(C*‖u-v‖) := mul_le_mul_of_nonneg_left hb hε
    _ = _ := by ring

end
end PL

namespace PL
noncomputable section

/-- Uniform lower secant bound for a compact continuous family of two
compatible sectors, using only pointwise lower bounds. The proof uses
bounded representatives, so that no compactness of the individual
(unbounded) transverse arguments is assumed. -/
theorem compact_pair_secant_lower {E F T : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace T] [CompactSpace T]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → E) (q : κ → E) (A B : T → E →L[ℝ] F)
    (hA : Continuous A) (hB : Continuous B)
    (hag : ∀ t, Set.EqOn (A t) (B t) (polyhedralCone p ∩ polyhedralCone q))
    (hpoint : ∀ t, ∃ c > (0 : ℝ), ∀ u ∈ polyhedralCone p, ∀ v ∈ polyhedralCone q,
      c*‖u-v‖ ≤ ‖A t u-B t v‖) :
    ∃ c > (0 : ℝ), ∀ t, ∀ u ∈ polyhedralCone p, ∀ v ∈ polyhedralCone q,
      c*‖u-v‖ ≤ ‖A t u-B t v‖ := by
  classical
  obtain ⟨K,hK,hstab⟩ := cone_pair_secant_stability (F := F) p q
  choose c hc hcl using hpoint
  let ε (t : T) := c t/(2*K)
  have hε (t : T) : 0 < ε t := div_pos (hc t) (by positivity)
  let U (t : T) : Set T := {s | ‖A s-A t‖ < ε t ∧ ‖B s-B t‖ < ε t}
  have hopen (t : T) : IsOpen (U t) :=
    (isOpen_lt (hA.sub continuous_const).norm continuous_const).inter
      (isOpen_lt (hB.sub continuous_const).norm continuous_const)
  have htU (t : T) : t ∈ U t := by simp [U,hε]
  have hlow (t : T) (s : T) (hs : s ∈ U t) :
      ∀ u ∈ polyhedralCone p, ∀ v ∈ polyhedralCone q,
      (c t/2)*‖u-v‖ ≤ ‖A s u-B s v‖ := by
    intro u hu v hv
    have h := hstab (A t) (B t) (A s) (B s) (ε t) (hε t).le
      hs.1.le hs.2.le (hag t) (hag s) u hu v hv
    have he : K*ε t = c t/2 := by dsimp [ε]; field_simp
    rw [he] at h
    have htri := norm_sub_le (A s u-B s v) ((A s u-B s v)-(A t u-B t v))
    rw [sub_sub_cancel] at htri
    linarith [hcl t u hu v hv]
  obtain ⟨S,_,hcov⟩ := isCompact_univ.elim_nhds_subcover U
    (fun t _ => (hopen t).mem_nhds (htU t))
  by_cases hS : S.Nonempty
  · obtain ⟨t,ht,hmin⟩ := Finset.exists_min_image S c hS
    refine ⟨c t/2,div_pos (hc t) (by norm_num),?_⟩
    intro s u hu v hv
    obtain ⟨r,hr,hs⟩ := mem_iUnion₂.mp (hcov (mem_univ s))
    exact (mul_le_mul_of_nonneg_right (by linarith [hmin r hr]) (norm_nonneg (u-v))).trans
      (hlow r s hs u hu v hv)
  · refine ⟨1,zero_lt_one,?_⟩
    intro s u hu v hv
    obtain ⟨r,hr,hs⟩ := mem_iUnion₂.mp (hcov (mem_univ s))
    exact (hS ⟨r,hr⟩).elim

end
end PL
