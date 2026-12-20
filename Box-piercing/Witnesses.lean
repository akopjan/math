module

public import Auxiliary

@[expose] public section
namespace BoxPiercing

/-- A triple is tested at i only if i has no outgoing arc within it.
When exactly two members share a class, prefer the outsider if it is a sink.
This additional rule is what makes the private masks work. -/
def Distinguished {I L K : Type*} [DecidableEq L] {R : ℕ}
    (v : I → SlotType L R) (cls : I → K) (i j k : I) : Prop :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
  ¬ Arc (v i) (v j) ∧ ¬ Arc (v i) (v k) ∧
  (cls i = cls j → cls i ≠ cls k → Arc (v k) (v i) ∨ Arc (v k) (v j)) ∧
  (cls i = cls k → cls i ≠ cls j → Arc (v j) (v i) ∨ Arc (v j) (v k))

theorem distinguished_orient {I L K : Type*} [DecidableEq L] {R : ℕ}
    (v : I → SlotType L R) (cls : I → K) (i j k : I)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Distinguished v cls i j k ∨ Distinguished v cls j i k ∨
      Distinguished v cls k i j := by
  classical
  have hs := triple_sink (v i) (v j) (v k)
  have hji : j ≠ i := Ne.symm hij
  have hki : k ≠ i := Ne.symm hik
  have hkj : k ≠ j := Ne.symm hjk
  by_cases eij : cls i = cls j <;> by_cases eik : cls i = cls k <;>
    by_cases ejk : cls j = cls k <;>
    simp_all [Distinguished] <;> tauto

/-- The private-block condition needs only the two labels of a same-class pair. -/
theorem distinguished_private {I L K : Type*} [DecidableEq L] [DecidableEq K] {R : ℕ}
    (v : I → SlotType L R) (cl : L → K) {i j k : I}
    (ht : Distinguished v (fun i => cl (v i).a) i j k)
    (hij : cl (v i).a = cl (v j).a)
    (hik : cl (v i).a ≠ cl (v k).a) :
    cl (v i).a ∈ ((v k).A.image cl) := by
  classical
  rcases ht.2.2.2.2.2.1 hij hik with h | h
  · exact Finset.mem_image_of_mem _ h.1
  · rw [hij]
    exact Finset.mem_image_of_mem _ h.1

/-- In a class where every chosen witness pair leaves the class, common
predecessors supply arbitrarily many pairs with disjoint endpoints. -/
theorem witness_matching {I L K : Type*} [DecidableEq I] [DecidableEq L]
    {R n : ℕ}
    (v : I → SlotType L R) (cl : L → K) (a : K)
    (S : Finset I) (Klabels : Finset L)
    (hlarge : R*(R^2+R+1) < Klabels.card)
    (hclass : ∀ l ∈ Klabels, cl l = a)
    (hrep : ∀ u : SlotType L R, cl u.a = a → ∃ i ∈ S, v i = u)
    (j k : I → I)
    (hchoose : ∀ i ∈ S, Distinguished v (fun i => cl (v i).a) i (j i) (k i))
    (hout : ∀ i ∈ S, cl (v (j i)).a ≠ a ∧ cl (v (k i)).a ≠ a)
    (hn : 2*n ≤ R) :
    ∃ M : Finset (I × I), M.card = n ∧
      (∀ b ∈ M, b.1 ≠ b.2 ∧ ∃ i ∈ S, j i = b.1 ∧ k i = b.2) ∧
      (∀ b ∈ M, ∀ c ∈ M, b ≠ c →
        Disjoint ({b.1,b.2} : Finset I) {c.1,c.2}) := by
  classical
  apply greedy_pairs n (fun b c => ∃ i ∈ S, j i = b ∧ k i = c)
  intro F hF
  obtain ⟨u,hu,harc⟩ := common_predecessor Klabels hlarge F (by omega : F.card ≤ R) v
  obtain ⟨i,hi,he⟩ := hrep u (hclass _ hu)
  have ht := hchoose i hi
  refine ⟨j i,k i,ht.2.2.1,?_,?_,i,hi,rfl,rfl⟩
  · intro hf
    exact ht.2.2.2.1 (he ▸ harc _ hf)
  · intro hf
    exact ht.2.2.2.2.1 (he ▸ harc _ hf)

/-- Combine the two cases into a single certificate for any choice of one
tested triple per type. All of the hypotheses on the masks are local
private-block sizes and global coverage of matchings. -/
theorem large_prediction_region
    {I L K U : Type*} [Nonempty I] [DecidableEq I] [DecidableEq L] [DecidableEq K] [DecidableEq U]
    {R n B m : ℕ}
    (v : I → SlotType L R) (cl : L → K) (classes : Finset K)
    (S : Finset I) (labels : K → Finset L)
    (hlarge : ∀ a ∈ classes, R*(R^2+R+1) < (labels a).card)
    (hclass : ∀ a l, l ∈ labels a → cl l = a)
    (hrep : ∀ a ∈ classes, ∀ u : SlotType L R, cl u.a = a → ∃ i ∈ S, v i = u)
    (j k : I → I)
    (hchoose : ∀ i ∈ S, Distinguished v (fun i => cl (v i).a) i (j i) (k i))
    (hn : 2*n ≤ R)
    (C : I → Finset U) (block global : K → Finset U)
    (hblocks : ∀ a b, a ≠ b → Disjoint (block a) (block b))
    (havoid : ∀ i b, cl (v i).a ≠ b → b ∉ (v i).A.image cl →
      Disjoint (C i) (block b))
    (hpriv : ∀ i ∈ S, cl (v i).a = cl (v (j i)).a ∨ cl (v i).a = cl (v (k i)).a →
      m ≤ (((block (cl (v i).a)) ∩ (C (j i) ∩ C (k i))) \ C i).card)
    (hsize : B*(2*R+1) ≤ m*classes.card)
    (hglobalAvoid : ∀ i, Disjoint (C i) (global (cl (v i).a)))
    (hglobal : ∀ a ∈ classes, ∀ M : Finset (I × I), M.card = n →
      (∀ b ∈ M, b.1 ≠ b.2 ∧ cl (v b.1).a ≠ a ∧ cl (v b.2).a ≠ a) →
      (∀ b ∈ M, ∀ c ∈ M, b ≠ c → Disjoint ({b.1,b.2} : Finset I) {c.1,c.2}) →
      B ≤ (global a ∩ M.biUnion (fun b => C b.1 ∩ C b.2)).card) :
    ∃ S' ⊆ S, ∃ W : Finset U,
      B ≤ W.card ∧ (∀ i ∈ S', Disjoint W (C i)) ∧
      (∀ u ∈ W, ∃ i ∈ S', u ∈ C (j i) ∩ C (k i)) := by
  classical
  by_cases hall : ∀ a ∈ classes, ∃ i ∈ S, cl (v i).a = a ∧
      (cl (v (j i)).a = a ∨ cl (v (k i)).a = a)
  · have hh : ∀ a : K, ∃ i : I, a ∈ classes →
      i ∈ S ∧ cl (v i).a = a ∧ (cl (v (j i)).a = a ∨ cl (v (k i)).a = a) := by
      intro a
      by_cases ha : a ∈ classes
      · obtain ⟨i,hi,he⟩ := hall a ha
        exact ⟨i,fun _ => ⟨hi,he⟩⟩
      · exact ⟨Classical.choice inferInstance, fun h => (ha h).elim⟩
    choose f hf using hh
    -- Restrict the private argument to the selected classes.
    obtain ⟨A,hA,W,hw,hdis,hcover⟩ := private_case classes
      (fun a => (v (f a)).A.image cl) R m
      (fun a => C (f a)) (fun a => C (j (f a)) ∩ C (k (f a))) block
      (fun a => Finset.card_image_le.trans (v (f a)).A_card)
      hblocks (by
        intro a ha b hb hab hnot
        have h := (hf a ha).2.1
        exact havoid _ _ (h.trans_ne hab) hnot)
      (by
        intro a ha
        obtain ⟨hi,he,h⟩ := hf a ha
        simpa only [he] using hpriv (f a) hi (h.elim (fun e => Or.inl (he.trans e.symm)) (fun e => Or.inr (he.trans e.symm))))
    refine ⟨A.image f,?_,W,?_,?_,?_⟩
    · intro i hi
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
      exact (hf a (hA ha)).1
    · have H := hsize.trans hw
      exact Nat.le_of_mul_le_mul_right H (by omega)
    · intro i hi
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
      exact hdis _ ha
    · intro u hu
      obtain ⟨a,ha,he⟩ := hcover u hu
      exact ⟨f a,Finset.mem_image_of_mem _ ha,he⟩
  · push_neg at hall
    obtain ⟨a,ha,hout⟩ := hall
    let S₀ := S.filter (fun i => cl (v i).a = a)
    have hs (i : I) (hi : i ∈ S₀) : cl (v (j i)).a ≠ a ∧ cl (v (k i)).a ≠ a := by
      have h := Finset.mem_filter.mp hi
      exact hout i h.1 h.2
    obtain ⟨M,hM,hgood,hdis⟩ := witness_matching v cl a S₀ (labels a) (hlarge a ha)
      (hclass a) (fun u hu => by
        obtain ⟨i,hi,he⟩ := hrep a ha u hu
        exact ⟨i,Finset.mem_filter.mpr ⟨hi,by rwa [he]⟩,he⟩)
      j k (fun i hi => hchoose i (Finset.mem_filter.mp hi).1) hs hn
    let W := global a ∩ M.biUnion (fun b => C b.1 ∩ C b.2)
    refine ⟨S₀,Finset.filter_subset _ _,W,hglobal a ha M hM ?_ hdis,?_,?_⟩
    · intro b hb
      obtain ⟨hne,i,hi,hj,hk⟩ := hgood b hb
      rw [← hj, ← hk]
      exact ⟨by simpa only [hj,hk] using hne,hs i hi⟩
    · intro i hi
      have H := hglobalAvoid i
      rw [(Finset.mem_filter.mp hi).2] at H
      exact (Disjoint.mono_right Finset.inter_subset_left H).symm
    · intro u hu
      obtain ⟨b,hb,he⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hu).2
      obtain ⟨_,i,hi,hj,hk⟩ := hgood b hb
      exact ⟨i,hi,by rwa [hj,hk]⟩

end BoxPiercing
