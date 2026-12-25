module

public import StableJoinCoverage
public import OldFaceCoverage
public import ActiveGeometry

@[expose] public section

noncomputable section
open Set Metric Topology MeasureTheory Geometry
open scoped BigOperators Classical
namespace PL

/-- Any sufficiently close globally short exterior approximation on a
compact relative reserve covers the whole unprocessed face by joins.
No derivative or contact matrix of the approximation occurs. The
reserve is allowed to have smaller affine dimension than the ambient
chart. -/
theorem SkeletonState.coverage_of_short_exterior_approx
    {n N : ℕ} {X : Polyhedron n} {axis : Option (Finset (PL.𝔼 X.m))}
    (st : SkeletonState X N axis) (σ : X.K.faces) (hσ : σ.val ∉ st.S)
    (K : Set (PL.𝔼 n)) (hK : IsCompact K)
    (O : Set (PL.𝔼 n)) (hO : IsOpen O)
    (hKO : K ⊆ (X.chart σ '' simplex σ.val) ∩ st.extDom σ)
    (hAdm : st.extAdm σ ⊆ O)
    (hreturn : O ∩ (affineSpan ℝ (X.chart σ '' simplex σ.val) : Set (PL.𝔼 n)) ⊆ K) :
    ∃ δ > 0, ∀ U : PL.𝔼 n → PL.𝔼 N, LipschitzWith 1 U →
      (∀ y ∈ K, ‖U y-st.extMap σ y‖ < δ) →
      ∀ x ∈ X.chart σ '' simplex σ.val,
      ∃ J : MarkedJoin (fun i : st.faceMarks σ => X.chart σ (st.marks i.val).p)
        (fun i : st.faceMarks σ => (st.marks i.val).q) U,
        J.y ∈ K ∧ J.point = x := by
  classical
  let ι := st.faceMarks σ
  let p : ι → PL.𝔼 n := fun i => X.chart σ (st.marks i.val).p
  let q : ι → PL.𝔼 N := fun i => (st.marks i.val).q
  let F := st.extMap σ
  let S₀ := {x ∈ simplex σ.val | ∀ ω ∈ st.S, x ∉ simplex ω}
  let S := X.chart σ '' S₀
  let L := affineSpan ℝ (X.chart σ '' simplex σ.val)
  have hL (i : ι) : p i ∈ L := subset_affineSpan ℝ _ (mem_image_of_mem _ (st.faceMarks_mem σ i))
  have hSL : S ⊆ L := by
    rintro y ⟨x,hx,rfl⟩
    exact subset_affineSpan ℝ _ (mem_image_of_mem _ hx.1)
  have hSK : st.extAdm σ ⊆ K := fun y hy => hreturn ⟨hAdm hy,
    subset_affineSpan ℝ _ (by
      have h := hy
      rw [st.extAdm_eq σ hσ] at h
      exact h.2.1)⟩
  have hF : ContinuousOn F K := by
    obtain ⟨c,hc,_,hs⟩ := st.extMap_strict_short σ hσ
    exact (show LipschitzOnWith (⟨c,hc⟩ : NNReal) F K from
      LipschitzOnWith.of_dist_le_mul (fun a ha b hb => hs a (hKO ha).2 b (hKO hb).2)).continuousOn
  let ok : Finset ι → Prop := fun I =>
    (∀ i ∈ I, ∀ j ∈ I, ‖p i-p j‖ = ‖q i-q j‖) ∧
    (∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → (∑ i,w i)=1 →
      (∀ i, i ∉ I → w i=0) → (∑ i,w i • p i) ∉ S)
  have hreg : ∀ y ∈ K, (∀ i, ‖F y-q i‖ ≤ ‖y-p i‖) →
      JoinRegular p q O ok (y,F y) := by
    intro y hy hd
    have ha : y ∈ st.extAdm σ := by
      rw [st.extAdm_eq σ hσ]
      refine ⟨(hKO hy).2,(hKO hy).1,?_⟩
      intro i hi
      have hh := hd ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
      change ‖F y-(st.marks i).q‖ ≤ ‖y-X.chart σ (st.marks i).p‖ at hh
      dsimp [contactDefect]
      rw [dist_eq_norm,dist_eq_norm]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hh 2]
    let I : Finset ι := Finset.univ.filter (fun i => ‖F y-q i‖ = ‖y-p i‖)
    have hi (i : ι) : i ∈ I ↔ ‖F y-q i‖ = ‖y-p i‖ := by simp [I]
    have hc (i : ι) (h : i ∈ I) : contactDefect X σ F (st.marks i.val) y = 0 := by
      have hh := (hi i).mp h
      change ‖F y-(st.marks i.val).q‖ = ‖y-X.chart σ (st.marks i.val).p‖ at hh
      simp [contactDefect,dist_eq_norm,hh]
    let I' := Finset.univ.filter (fun i : Fin st.numMarks =>
      (st.marks i).p ∈ simplex σ.val ∧ contactDefect X σ F (st.marks i) y = 0)
    have hI' (i : ι) (h : i ∈ I) : i.val ∈ I' := by
      simp [I',st.faceMarks_mem σ i,hc i h]
    have hok : ok I := by
      by_cases hne : I.Nonempty
      · obtain ⟨i,hi⟩ := hne
        obtain ⟨ω,hω,hωσ,hpos,hpair⟩ := st.active_in_processed_face σ hσ y ha ⟨i.val,hI' i hi⟩
        refine ⟨fun i hi j hj => ?_,?_⟩
        · simpa [p,q,dist_eq_norm] using (hpair i.val (hI' i hi) j.val (hI' j hj)).symm
        · intro w hw hs hz hmem
          let z := ∑ i, w i • (st.marks i.val).p
          have hzσ : z ∈ simplex σ.val := (convex_convexHull ℝ _).sum_mem
            (fun i _ => hw i) hs (fun i _ => st.faceMarks_mem σ i)
          obtain ⟨v,hv⟩ := X.K.nonempty_of_mem_faces (st.S_sub ω hω)
          let P' : ι → PL.𝔼 X.m := fun i => if i ∈ I then (st.marks i.val).p else v
          have hpω (i : ι) : P' i ∈ simplex ω := by
            by_cases hi : i ∈ I
            · simpa [P',hi] using hpos i.val (hI' i hi)
            · simpa [P',hi,simplex] using (subset_convexHull ℝ _ (show v ∈ (ω : Set (PL.𝔼 X.m)) from hv))
          have hsum : ∑ i, w i • P' i = z := by
            apply Finset.sum_congr rfl
            intro i _
            by_cases hi : i ∈ I <;> simp [P',hi,hz i]
          have hzω : z ∈ simplex ω := hsum ▸
            (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) hs (fun i _ => hpω i)
          have he := Finset.map_affineCombination (s := Finset.univ)
            (fun i : ι => (st.marks i.val).p) w hs (X.chart σ)
          rw [Finset.affineCombination_eq_linear_combination _ _ _ hs,
            Finset.affineCombination_eq_linear_combination _ _ _ hs] at he
          have hchart : X.chart σ z = ∑ i,w i • p i := he
          obtain ⟨x,hx,hxval⟩ := hmem
          have hsame := X.faithful σ hx.1 hzσ (hxval.trans hchart.symm)
          exact hx.2 ω hω (hsame.symm ▸ hzω)
      · refine ⟨fun i hi => (hne ⟨i,hi⟩).elim,?_⟩
        intro w hw hs hz
        have hsum : ∑ i,w i = 0 := Finset.sum_eq_zero (fun i _ => hz i (fun hi => hne ⟨i,hi⟩))
        linarith
    obtain ⟨ell,hell⟩ := st.active_mass_functional σ hσ y ha
    let l := ell.toContinuousLinearMap
    refine ⟨hAdm ha,I,hok,fun i hn => lt_of_le_of_ne (hd i) (fun h => hn ((hi i).mpr h)),?_⟩
    refine ⟨l,l y+1,?_,by linarith⟩
    intro i hi
    have h := hell i.val (st.faceMarks_mem σ i) (hc i hi)
    change l (p i-y) = 1 at h
    rw [map_sub] at h
    linarith
  obtain ⟨δ,hδ,hδreg⟩ := uniform_admissible_regular p q K hK F hF O hO ok hreg
  obtain ⟨β,hβ,hbase⟩ := st.barycenter_perturbation_gap σ hσ
  let b := X.chart σ (faceBarycenter σ.val)
  obtain ⟨hb,hba⟩ := st.barycenter_admissible σ hσ
  have hbS : b ∈ S := mem_image_of_mem _ ⟨hb,st.extAdm_disjoint_S σ hσ _ hb hba⟩
  have hbK : b ∈ K := hSK hba
  refine ⟨min δ (β/2),lt_min hδ (half_pos hβ),?_⟩
  intro U hU hUF
  have hregU (y : PL.𝔼 n) (hy : y ∈ K)
      (ha : ∀ i, ‖U y-q i‖ ≤ ‖y-p i‖) : JoinRegular p q O ok (y,U y) :=
    hδreg y hy (U y) ((hUF y hy).trans_le (min_le_left _ _)) ha
  have hbaseU (B : PL.𝔼 N) (hB : ‖B-U b‖ < β/2) (i : ι) :
      ‖B-q i‖ ≤ ‖b-p i‖ := by
    have hh : ‖B-F b‖ < β := calc
      _ = ‖(B-U b)+(U b-F b)‖ := by congr 1; abel
      _ ≤ ‖B-U b‖+‖U b-F b‖ := norm_add_le _ _
      _ < β := by linarith [(hUF b hbK).trans_le (min_le_right _ _)]
    exact (hbase B hh i).le
  have hS : IsPreconnected S := ((st.convex_unprocessed_in_face σ).affine_image (X.chart σ)).isPreconnected
  have hret (V : PL.𝔼 n → PL.𝔼 N) (J : MarkedJoin p q V)
      (hy : J.y ∈ O) (hx : J.point ∈ S) (hρ : 0 < J.weight none) : J.y ∈ K :=
    hreturn ⟨hy,J.exterior_mem_affineSubspace L (hSL hx) hL hρ⟩
  have hcov := join_coverage_without_contact_inverse (Measure.addHaar : Measure (PL.𝔼 n))
    p q U hU K hK S hS O hO hret ok (st.face_marks_short σ)
    (fun I h => h.1) (fun I h => h.2) hregU b hbK hbS (β/2) (half_pos hβ) hbaseU
  rintro x ⟨z,hz,rfl⟩
  apply hcov
  have hpre : S₀ ⊆ (X.chart σ) ⁻¹' closure S := fun y hy => subset_closure (mem_image_of_mem _ hy)
  exact closure_minimal hpre (isClosed_closure.preimage (X.chart σ).continuous_of_finiteDimensional)
    (st.dense_unprocessed_in_face σ hσ hz)

end PL
