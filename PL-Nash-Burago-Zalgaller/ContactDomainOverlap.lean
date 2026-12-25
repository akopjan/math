module

public import StableActiveLists

@[expose] public section

noncomputable section
open Set Metric Topology Filter
open scoped Classical
namespace PL
set_option maxHeartbeats 1000000

/-- Finitely many compact contact loci can be thickened by one positive
radius without creating new simultaneous contact lists. All the
thickened loci containing a point have a common old witness. This gives
a uniform bound on overlap of the constraint domains in Lemma 1. -/
theorem compact_contact_loci_thickening
    {E : Type*} [MetricSpace E] {ι : Type*} [Fintype ι]
    (K : Set E) (hK : IsCompact K) (C : ι → Set E)
    (hC : ∀ i, IsCompact (C i)) :
    ∃ r > 0, ∀ y ∈ cthickening r K, ∃ z ∈ K,
      ∀ i, y ∈ cthickening r (C i) → z ∈ C i := by
  classical
  let d (i : ι) (x : E) := if (C i).Nonempty then infDist x (C i) else 1
  have hd (i : ι) : Continuous (d i) := by
    by_cases hi : (C i).Nonempty
    · simpa [d,hi] using continuous_infDist_pt (C i)
    · simpa [d,hi] using (continuous_const : Continuous (fun _ : E => (1:ℝ)))
  let G : Set (E × ℝ) := {w | ∃ z ∈ K, ∀ i, z ∉ C i → w.2 < d i w.1}
  have hG : IsOpen G := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    obtain ⟨z,hz,hgap⟩ := hw
    have h : ∀ᶠ u : E × ℝ in 𝓝 w, ∀ i, z ∉ C i → u.2 < d i u.1 := by
      rw [Filter.eventually_all]
      intro i
      by_cases hi : z ∈ C i
      · exact Eventually.of_forall fun _ hn => (hn hi).elim
      · exact (continuous_snd.continuousAt.eventually_lt
          ((hd i).comp continuous_fst).continuousAt (hgap i hi)).mono fun _ h _ => h
    exact h.mono fun _ h => ⟨z,hz,h⟩
  have hp : K ×ˢ ({0} : Set ℝ) ⊆ G := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    have ht' : t = 0 := ht
    subst t
    refine ⟨x,hx,fun i hi => ?_⟩
    by_cases hne : (C i).Nonempty
    · simpa [d,hne] using ((hC i).isClosed.notMem_iff_infDist_pos hne).mp hi
    · simp [d,hne]
  obtain ⟨s,hs,hsG⟩ := (hK.prod isCompact_singleton).exists_cthickening_subset_open hG hp
  let r := min (s/2) (1/2)
  have hr : 0 < r := lt_min (half_pos hs) (by norm_num)
  have hrs : r ≤ s := (min_le_left _ _).trans (by linarith)
  refine ⟨r,hr,?_⟩
  intro y hy
  rw [hK.cthickening_eq_biUnion_closedBall hr.le] at hy
  obtain ⟨x,hx,hyx⟩ := mem_iUnion₂.mp hy
  have hdist : dist (y,r) (x,(0:ℝ)) ≤ s := by
    rw [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hr]
    exact max_le (le_trans (mem_closedBall.mp hyx) hrs) hrs
  have hg : (y,r) ∈ G := hsG (mem_cthickening_of_dist_le _ _ _ _ (show (x,(0:ℝ)) ∈ K ×ˢ ({0} : Set ℝ) from ⟨hx,by simp⟩) hdist)
  obtain ⟨z,hz,hgap⟩ := hg
  refine ⟨z,hz,fun i hyi => ?_⟩
  by_contra hi
  have hh := hgap i hi
  rw [(hC i).cthickening_eq_biUnion_closedBall hr.le] at hyi
  obtain ⟨w,hw,hyw⟩ := mem_iUnion₂.mp hyi
  have hne : (C i).Nonempty := ⟨w,hw⟩
  have hdle : d i y ≤ r := by
    simpa [d,hne] using (infDist_le_dist_of_mem hw).trans (mem_closedBall.mp hyw)
  exact (not_lt_of_ge hdle) hh

/-- Choose closed constraint domains by thickening the exact contact
loci of the individual marks, then intersecting over each list. At most
2^m lists overlap, with m the old simultaneous-contact bound. -/
theorem SkeletonState.closed_contact_domains_bound {n N : ℕ} {X : Polyhedron n}
    {axis : Option (Finset (PL.𝔼 X.m))} (st : SkeletonState X N axis)
    (σ : X.K.faces) (hσ : σ.val ∉ st.S) :
    ∃ (r : ℝ), 0 < r ∧ ∃ (C : Fin st.numMarks → Set (PL.𝔼 n)),
      (∀ i, IsClosed (C i)) ∧
      (∀ y ∈ st.extAdm σ, ∀ i, (st.marks i).p ∈ simplex σ.val →
        contactDefect X σ (st.extMap σ) (st.marks i) y = 0 → closedBall y r ⊆ C i) ∧
      (∀ y ∈ cthickening r (st.extAdm σ),
        (Finset.univ.filter fun i => y ∈ C i).card ≤ st.maxActiveMarks) := by
  classical
  let K := st.extAdm σ
  let F := st.extMap σ
  let L (i : Fin st.numMarks) := {y ∈ K | (st.marks i).p ∈ simplex σ.val ∧
     contactDefect X σ F (st.marks i) y = 0}
  have hK := st.extAdm_compact σ hσ
  have hdom := st.extAdm_sub σ hσ
  obtain ⟨c,hc,hc1,hshort⟩ := st.extMap_strict_short σ hσ
  have hF : ContinuousOn F K := (show LipschitzOnWith (⟨c,hc⟩ : NNReal) F K from
    LipschitzOnWith.of_dist_le_mul (fun x hx y hy => hshort x (hdom hx) y (hdom hy))).continuousOn
  have hL (i) : IsCompact (L i) := by
    by_cases hi : (st.marks i).p ∈ simplex σ.val
    · have hdef : ContinuousOn (contactDefect X σ F (st.marks i)) K := by
        unfold contactDefect
        simp only [dist_eq_norm]
        exact continuousOn_const.mul (((hF.sub continuousOn_const).norm.pow 2).sub ((continuousOn_id.sub continuousOn_const).norm.pow 2))
      have hclosed : IsClosed {x ∈ K | contactDefect X σ F (st.marks i) x = 0} := hK.isClosed.isClosed_eq hdef continuousOn_const
      simpa [L,hi] using (hK.of_isClosed_subset hclosed (fun x hx => hx.1))
    · have he : L i = ∅ := by simp [L,hi]
      rw [he]; exact isCompact_empty
  obtain ⟨r,hr,hov⟩ := compact_contact_loci_thickening K hK L hL
  let C (i : Fin st.numMarks) := cthickening r (L i)
  refine ⟨r,hr,C,fun i => isClosed_cthickening,?_,?_⟩
  · intro y hy i hi hd
    exact closedBall_subset_cthickening (show y ∈ L i from ⟨hy,hi,hd⟩) _
  · intro y hy
    obtain ⟨z,hz,h⟩ := hov y hy
    refine (Finset.card_le_card ?_).trans (st.activeMarks_card_le σ hσ z hz)
    intro i hi
    have hh := h i (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.2⟩

/-- Domains indexed by lists, rather than by chosen bases, retain the
same upper bound 2^m even when contacts are affinely dependent. -/
theorem contact_list_overlap_bound {ι : Type*} [Fintype ι]
    (S : Finset ι) (m : ℕ) (hm : S.card ≤ m) :
    (Finset.univ.filter (fun I : Finset ι => I ⊆ S)).card ≤ 2^m := by
  classical
  have he : (Finset.univ.filter (fun I : Finset ι => I ⊆ S)) = S.powerset := by
    ext I
    simp
  rw [he,Finset.card_powerset]
  exact pow_le_pow_right₀ (by norm_num) hm

end PL
