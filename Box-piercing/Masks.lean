module

public import MaskRows
public import SampledFamily

@[expose] public section
namespace BoxPiercing

/-- Auxiliary positions consist of a common dummy coordinate, disjoint
private blocks, and a shared block. -/
abbrev MaskPosition (K : Type*) (np gp ng gg : ℕ) :=
  Unit ⊕ ((K × (Fin np × Fin gp)) ⊕ (Fin ng × Fin gg))

attribute [local instance] Classical.propDecidable

/-- Assemble the masks from rows supplied by the finite sampling lemmas.
The global and private row requirements are exactly those of MaskRows. -/
theorem masks_from_rows {I L K : Type*}
    [Fintype I] [DecidableEq I] [DecidableEq L] [Fintype K] [DecidableEq K]
    {R q : ℕ} (v : I → SlotType L R) (cl : L → K) (z0 : Fin q)
    (np gp ng gg m B r E : ℕ)
    (priv : Fin np × Fin gp → I → Bool)
    (glob : Fin ng × Fin gg → GlobalRow I K q)
    (hpriv : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
      m ≤ (Finset.univ.filter (fun z => priv z i = false ∧ priv z j = true ∧ priv z k = true)).card)
    (hupper : ∀ i, (Finset.univ.filter (fun z => GlobalOcc z0 (fun i => cl (v i).a) (glob z) i)).card ≤ E)
    (hglobal : ∀ a (M : Finset (I × I)), M.card = r →
      (∀ b ∈ M, b.1 ≠ b.2 ∧ cl (v b.1).a ≠ a ∧ cl (v b.2).a ≠ a) →
      (∀ b ∈ M, ∀ c ∈ M, b ≠ c → Disjoint ({b.1,b.2} : Finset I) {c.1,c.2}) →
      B ≤ (Finset.univ.filter (fun z => GlobalHit z0 (fun i => cl (v i).a) a M (glob z))).card) :
    let U := MaskPosition K np gp ng gg
    ∃ (C : I → Finset U) (block global : K → Finset U) (u0 : U),
      (∀ i, u0 ∈ C i) ∧
      (∀ i, (C i).card ≤ 1+(R+1)*(np*gp)+E) ∧
      (∀ a b, a ≠ b → Disjoint (block a) (block b)) ∧
      (∀ i b, cl (v i).a ≠ b → b ∉ (v i).A.image cl → Disjoint (C i) (block b)) ∧
      (∀ i j k, Distinguished v (fun i => cl (v i).a) i j k →
        cl (v i).a = cl (v j).a ∨ cl (v i).a = cl (v k).a →
        m ≤ (((block (cl (v i).a)) ∩ (C j ∩ C k)) \ C i).card) ∧
      (∀ i, Disjoint (C i) (global (cl (v i).a))) ∧
      (∀ a (M : Finset (I × I)), M.card = r →
        (∀ b ∈ M, b.1 ≠ b.2 ∧ cl (v b.1).a ≠ a ∧ cl (v b.2).a ≠ a) →
        (∀ b ∈ M, ∀ c ∈ M, b ≠ c → Disjoint ({b.1,b.2} : Finset I) {c.1,c.2}) →
        B ≤ (global a ∩ M.biUnion (fun b => C b.1 ∩ C b.2)).card) := by
  classical
  dsimp only
  let U := MaskPosition K np gp ng gg
  let u0 : U := Sum.inl ()
  let ppos (a : K) (z : Fin np × Fin gp) : U := Sum.inr (Sum.inl (a,z))
  let gpos (z : Fin ng × Fin gg) : U := Sum.inr (Sum.inr z)
  let cls (i : I) := cl (v i).a
  let J (i : I) := (v i).A.image cl
  let allow (i : I) : U → Prop
    | .inl _ => True
    | .inr (.inl (a,z)) => if a = cls i then priv z i = true else a ∈ J i
    | .inr (.inr z) => GlobalOcc z0 cls (glob z) i
  let C (i : I) := Finset.univ.filter (allow i)
  let block (a : K) := Finset.univ.image (ppos a)
  let global (a : K) := (Finset.univ.filter (fun z => (glob z).1 a = false)).image gpos
  have hp (i a z) : ppos a z ∈ C i ↔ (if a = cls i then priv z i = true else a ∈ J i) := by
    simp [C,allow,ppos]
  have hg (i z) : gpos z ∈ C i ↔ GlobalOcc z0 cls (glob z) i := by
    simp [C,allow,gpos]
  have hb (a z) : ppos a z ∈ block a := Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩
  have hpinj (a : K) : Function.Injective (ppos a) := by
    intro x y h
    exact congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj h))
  have hginj : Function.Injective gpos := by
    intro x y h
    exact Sum.inr.inj (Sum.inr.inj h)
  refine ⟨C,block,global,u0,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [C,allow,u0]
  · intro i
    let privs := (insert (cls i) (J i)).biUnion block
    let globs := (Finset.univ.filter (fun z => GlobalOcc z0 cls (glob z) i)).image gpos
    have hsub : C i ⊆ ({u0} ∪ privs) ∪ globs := by
      intro u hx
      rcases u with u | u
      · cases u
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [u0]))
      · rcases u with az | z
        · obtain ⟨a,z⟩ := az
          apply Finset.mem_union_left
          apply Finset.mem_union_right
          refine Finset.mem_biUnion.mpr ⟨a,?_,hb a z⟩
          have h := (hp i a z).mp hx
          by_cases he : a = cls i
          · simp [he]
          · exact Finset.mem_insert_of_mem (by simpa [he] using h)
        · apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hg i z).mp hx⟩,rfl⟩
    have hc : (insert (cls i) (J i)).card ≤ R+1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        (Finset.card_image_le.trans (v i).A_card) _)
    have hpc : privs.card ≤ (R+1)*(np*gp) :=
      (Finset.card_biUnion_le_card_mul _ _ _ (fun a _ => by
        simp [block,Finset.card_image_of_injective _ (hpinj a),Fintype.card_prod])).trans
        (Nat.mul_le_mul_right _ hc)
    have hgc : globs.card ≤ E := Finset.card_image_le.trans (hupper i)
    have H := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _) le_rfl))
    simp only [Finset.card_singleton] at H
    omega
  · intro a b hne
    rw [Finset.disjoint_left]
    intro u ha hb'
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp hb'
    exact hne (congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj hw))).symm
  · intro i b hne hnot
    rw [Finset.disjoint_left]
    intro u hu hw
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hw
    have hn : b ≠ cls i := Ne.symm hne
    exact hnot (by simpa only [if_neg hn,J] using (hp i b z).mp hu)
  · intro i j k ht he
    let a := cls i
    let good := Finset.univ.filter (fun z => priv z i = false ∧ priv z j = true ∧ priv z k = true)
    have H : m ≤ good.card := hpriv i j k ht.1 ht.2.1 ht.2.2.1
    have hsub : good.image (ppos a) ⊆ (((block a) ∩ (C j ∩ C k)) \ C i) := by
      intro u hu
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hi,hj,hk⟩ := (Finset.mem_filter.mp hz).2
      have hj' : ppos a z ∈ C j := by
        apply (hp j a z).mpr
        by_cases h : a = cls j
        · simpa [h] using hj
        · have h' : a = cls k := he.resolve_left h
          simp only [if_neg h]
          have ht' : Distinguished v cls i k j := by
            exact ⟨ht.2.1,ht.1,Ne.symm ht.2.2.1,ht.2.2.2.2.1,ht.2.2.2.1,
              ht.2.2.2.2.2.2,ht.2.2.2.2.2.1⟩
          exact distinguished_private v cl ht' h' h
      have hk' : ppos a z ∈ C k := by
        apply (hp k a z).mpr
        by_cases h : a = cls k
        · simpa [h] using hk
        · have h' : a = cls j := he.resolve_right h
          simp only [if_neg h]
          exact distinguished_private v cl ht h' h
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hb a z,Finset.mem_inter.mpr ⟨hj',hk'⟩⟩,
        fun h => by have h' := (hp i a z).mp h; simp [a,hi] at h'⟩
    exact H.trans (by
      rw [← Finset.card_image_of_injective good (hpinj a)]
      exact Finset.card_le_card hsub)
  · intro i
    rw [Finset.disjoint_left]
    intro u hu hv
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
    have h := (hg i z).mp hu
    have h' := (Finset.mem_filter.mp hz).2
    change (glob z).1 (cl (v i).a) = true ∧ _ at h
    rw [h'] at h
    exact Bool.noConfusion h.1
  · intro a M hM hpairs hdis
    let good := Finset.univ.filter (fun z => GlobalHit z0 cls a M (glob z))
    have H : B ≤ good.card := hglobal a M hM hpairs hdis
    have hsub : good.image gpos ⊆ global a ∩ M.biUnion (fun b => C b.1 ∩ C b.2) := by
      intro u hu
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨ha,b,hb',h₁,h₂⟩ := (Finset.mem_filter.mp hz).2
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩,
        Finset.mem_biUnion.mpr ⟨b,hb',Finset.mem_inter.mpr ⟨(hg b.1 z).mpr h₁,(hg b.2 z).mpr h₂⟩⟩⟩
    exact H.trans (by rw [← Finset.card_image_of_injective good hginj]; exact Finset.card_le_card hsub)

/-- The type set is finite, without including proof fields in its count. -/
noncomputable instance slotTypeFintype {L : Type*} [Fintype L] [DecidableEq L] (R : ℕ) :
    Fintype (SlotType L R) := by
  classical
  letI : Finite (SlotType L R) := Finite.of_injective
    (fun v => (v.a,v.A,v.B)) (by
      intro a b h
      cases a
      cases b
      simp_all)
  exact Fintype.ofFinite _

/-- A uniform class of labels is the first factor of the label space. -/
theorem class_labels_card (K : Type*) [DecidableEq K] (l : ℕ) (a : K) :
    ((Finset.univ : Finset (Fin l)).image (fun i => (a,i))).card = l := by
  have h : Function.Injective (fun i : Fin l => (a,i)) := fun _ _ e => congrArg Prod.snd e
  simp [Finset.card_image_of_injective _ h]

/-- The masks sampled above supply the full prediction-region condition
for the type set with t copies of each type. -/
theorem region_from_masks {K U : Type*} [Fintype K] [DecidableEq K] [DecidableEq U]
    (l R t n m B : ℕ) (ht : 0 < t)
    (hl : R*(R^2+R+1) < l)
    (hn : 2*n ≤ R)
    (hsize : B*(2*R+1) ≤ m*Fintype.card K)
    (C : SlotType (K × Fin l) R × Fin t → Finset U)
    (block global : K → Finset U)
    (hblocks : ∀ a b, a ≠ b → Disjoint (block a) (block b))
    (havoid : ∀ i b, i.1.a.1 ≠ b → b ∉ i.1.A.image Prod.fst → Disjoint (C i) (block b))
    (hpriv : ∀ i j k, Distinguished Prod.fst (fun i => i.1.a.1) i j k →
      i.1.a.1 = j.1.a.1 ∨ i.1.a.1 = k.1.a.1 →
      m ≤ (((block i.1.a.1) ∩ (C j ∩ C k)) \ C i).card)
    (hglobalAvoid : ∀ i, Disjoint (C i) (global i.1.a.1))
    (hglobal : ∀ a (M : Finset ((SlotType (K × Fin l) R × Fin t) × (SlotType (K × Fin l) R × Fin t))),
      M.card = n →
      (∀ b ∈ M, b.1 ≠ b.2 ∧ b.1.1.a.1 ≠ a ∧ b.2.1.a.1 ≠ a) →
      (∀ b ∈ M, ∀ c ∈ M, b ≠ c → Disjoint ({b.1,b.2} : Finset _) {c.1,c.2}) →
      B ≤ (global a ∩ M.biUnion (fun b => C b.1 ∩ C b.2)).card) :
    ∀ (f : SlotType (K × Fin l) R → Fin t)
      (j k : SlotType (K × Fin l) R → SlotType (K × Fin l) R × Fin t),
      (∀ a, Distinguished Prod.fst (fun i => i.1.a.1) (a,f a) (j a) (k a)) →
      ∃ S : Finset (SlotType (K × Fin l) R), ∃ W : Finset U, B ≤ W.card ∧
        (∀ a ∈ S, Disjoint W (C (a,f a))) ∧
        (∀ u ∈ W, ∃ a ∈ S, u ∈ C (j a) ∩ C (k a)) := by
  classical
  intro f j k hjk
  let I := SlotType (K × Fin l) R × Fin t
  let S : Finset I := Finset.univ.image (fun a => (a,f a))
  by_cases hnK : Nonempty K
  · letI : Nonempty K := hnK
    letI : Nonempty I := ⟨(⟨(Classical.choice hnK,⟨0,by omega⟩),∅,∅,by simp,by simp,by simp,by simp⟩,
      ⟨0,ht⟩)⟩
    obtain ⟨S',hS',W,hW,hdis,hcov⟩ := large_prediction_region (R := R) (n := n) (B := B) (m := m)
      (v := (Prod.fst : I → SlotType (K × Fin l) R)) Prod.fst Finset.univ S
      (fun a => Finset.univ.image (fun i : Fin l => (a,i)))
      (fun a _ => by rwa [class_labels_card])
      (fun a z hz => by obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz; rfl)
      (fun a _ u _ => ⟨(u,f u),Finset.mem_image_of_mem _ (Finset.mem_univ _),rfl⟩)
      (fun i => j i.1) (fun i => k i.1)
      (fun i hi => by obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi; exact hjk a) hn
      C block global hblocks havoid (fun i hi => hpriv _ _ _ (by
        obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi; exact hjk a))
      (by simpa using hsize) hglobalAvoid (fun a _ => hglobal a)
    refine ⟨S'.image Prod.fst,W,hW,?_,?_⟩
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp (hS' hi)
      exact hdis _ hi
    · intro u hu
      obtain ⟨i,hi,hui⟩ := hcov u hu
      exact ⟨i.1,Finset.mem_image_of_mem _ hi,hui⟩
  · have hK : Fintype.card K = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hnK)
    have hB : B = 0 := by
      rw [hK,Nat.mul_zero] at hsize
      exact (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hsize)).resolve_right (by omega)
    exact ⟨∅,∅,by simp [hB],by simp,by simp⟩

end BoxPiercing
