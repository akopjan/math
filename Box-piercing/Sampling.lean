module

public import Counting

@[expose] public section
namespace BoxPiercing

/-- For independent uniform draws, the number of groups in which one
specified event never happens is the product of the failure counts. -/
theorem group_failure_card {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (s : Finset Ω) (g : ℕ) :
    (Finset.univ.filter (fun x : Fin g → Ω => ∀ i, x i ∉ s)).card =
      (Fintype.card Ω - s.card)^g := by
  classical
  have h : (Finset.univ.filter (fun x : Fin g → Ω => ∀ i, x i ∉ s)) =
      Fintype.piFinset (fun _ : Fin g => Finset.univ \ s) := by
    ext x
    simp [Fintype.mem_piFinset]
  rw [h,Fintype.card_piFinset]
  simp [Finset.card_sdiff_of_subset (Finset.subset_univ _)]

/-- The number of sample groups containing at least one occurrence is
bounded by a union over the possible positions of that occurrence. -/
theorem group_occurrence_card {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (s : Finset Ω) (g : ℕ) :
    (Finset.univ.filter (fun x : Fin g → Ω => ∃ i, x i ∈ s)).card ≤
      g * (s.card * (Fintype.card Ω)^(g-1)) := by
  classical
  let event (i : Fin g) := Fintype.piFinset (fun j => if j = i then s else Finset.univ)
  have hsub : Finset.univ.filter (fun x : Fin g → Ω => ∃ i, x i ∈ s) ⊆
      Finset.univ.biUnion event := by
    intro x hx
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Fintype.mem_piFinset.mpr ?_⟩
    intro j
    by_cases h : j = i
    · subst j
      simpa using hi
    · simp [h]
  have he (i : Fin g) : (event i).card = s.card * (Fintype.card Ω)^(g-1) := by
    rw [Fintype.card_piFinset]
    simp only [event, apply_ite, Finset.card_univ]
    rw [Finset.prod_ite]
    have h₁ : (Finset.univ.filter (fun j : Fin g => j = i)) = {i} := by ext j; simp
    have h₂ : (Finset.univ.filter (fun j : Fin g => j ≠ i)) = Finset.univ \ {i} := by ext j; simp
    rw [h₁,h₂,Finset.prod_const,Finset.prod_const,Finset.card_singleton,pow_one,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    simp
  exact (Finset.card_le_card hsub).trans (by
    simpa using Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin g)) event
      (s.card * (Fintype.card Ω)^(g-1)) (fun i _ => (he i).le))

/-- One random array meets simultaneously arbitrary lower occurrence
requirements and upper occurrence requirements. A group is bad for a
lower requirement if it contains no success, or for an upper requirement
if it contains any occurrence. This uses only finite counting. -/
theorem grouped_sampling {Ω J K : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype J] [Fintype K] (low : J → Finset Ω) (high : K → Finset Ω)
    (g n D b : ℕ)
    (hlow : ∀ j, (Fintype.card Ω - (low j).card)^g ≤ b)
    (hhigh : ∀ k, g * ((high k).card * (Fintype.card Ω)^(g-1)) ≤ b)
    (hnum : (Fintype.card J + Fintype.card K) * n.choose D *
      (b^D * ((Fintype.card Ω)^g)^(n-D)) < ((Fintype.card Ω)^g)^n) :
    ∃ f : Fin n → Fin g → Ω,
      (∀ j, (Finset.univ.filter (fun i => ∀ l, f i l ∉ low j)).card < D) ∧
      (∀ k, (Finset.univ.filter (fun i => ∃ l, f i l ∈ high k)).card < D) := by
  classical
  let bad : J ⊕ K → Finset (Fin g → Ω) := fun e => match e with
    | .inl j => Finset.univ.filter (fun x => ∀ i, x i ∉ low j)
    | .inr k => Finset.univ.filter (fun x => ∃ i, x i ∈ high k)
  have hb (e : J ⊕ K) (v : Fin n) : (bad e).card ≤ b := by
    cases e with
    | inl j => exact (group_failure_card (low j) g).le.trans (hlow j)
    | inr k => exact (group_occurrence_card (high k) g).trans (hhigh k)
  obtain ⟨f,hf⟩ := simultaneous_depth (fun e (_ : Fin n) => bad e) b D hb
    (by simpa only [Fintype.card_sum,Fintype.card_fin,Fintype.card_fun] using hnum)
  exact ⟨f,fun j => by simpa [bad] using hf (Sum.inl j),
    fun k => by simpa [bad] using hf (Sum.inr k)⟩

/-- Number of samples in which at least D occurrences of a bad event
appear. No probability-measure infrastructure is needed. -/
theorem depth_bad_card {V Ω : Type*} [Fintype V] [Fintype Ω] [DecidableEq V] [DecidableEq Ω]
    (bad : Finset Ω) (D : ℕ) :
    (Finset.univ.filter (fun f : V → Ω =>
      D ≤ (Finset.univ.filter (fun v => f v ∈ bad)).card)).card ≤
        (Fintype.card V).choose D *
          (bad.card^D * Fintype.card Ω^(Fintype.card V-D)) := by
  classical
  let K := (Finset.univ : Finset V).powersetCard D
  let event (s : Finset V) := Fintype.piFinset (fun v =>
    if v ∈ s then bad else Finset.univ)
  have hcard : ∀ s ∈ K, (event s).card =
      bad.card^D * Fintype.card Ω^(Fintype.card V-D) := by
    intro s hs
    have hT := (Finset.mem_powersetCard.mp hs).2
    rw [Fintype.card_piFinset]
    simp only [apply_ite,Finset.card_univ]
    rw [Finset.prod_ite]
    simp only [Finset.prod_const]
    have h₁ : (Finset.univ.filter (fun v => v ∈ s)) = s := by ext v; simp
    have h₂ : (Finset.univ.filter (fun v => v ∉ s)) = Finset.univ \ s := by ext v; simp
    rw [h₁,h₂,Finset.card_sdiff_of_subset (Finset.subset_univ _),hT,Finset.card_univ]
  have hsub : (Finset.univ.filter (fun f : V → Ω =>
      D ≤ (Finset.univ.filter (fun v => f v ∈ bad)).card)) ⊆ K.biUnion event := by
    intro f hf
    obtain ⟨s,hs,hsc⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hf).2
    refine Finset.mem_biUnion.mpr ⟨s,Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _,hsc⟩, Fintype.mem_piFinset.mpr ?_⟩
    intro v
    by_cases hv : v ∈ s
    · simpa [hv] using (Finset.mem_filter.mp (hs hv)).2
    · simp [hv]
  exact (Finset.card_le_card hsub).trans (by
    simpa [K,Finset.card_powersetCard] using
      Finset.card_biUnion_le_card_mul K event
        (bad.card^D * Fintype.card Ω^(Fintype.card V-D)) (fun s hs => (hcard s hs).le))

/-- Simultaneously many successes for lower events and few for upper
events. Grouping is used only on the lower side; upper counts are made
over individual positions, so a small density is retained. -/
theorem mixed_sampling {Ω J K : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype J] [Fintype K]
    (low : J → Finset Ω) (high : K → Finset Ω)
    (g n D E : ℕ)
    (bLow bHigh : ℕ)
    (hlow : ∀ j, (Fintype.card Ω - (low j).card)^g ≤ bLow)
    (hhigh : ∀ k, (high k).card ≤ bHigh)
    (hnum : Fintype.card J * (n.choose D *
        (bLow^D * ((Fintype.card Ω)^g)^(n-D))) +
      Fintype.card K * ((n*g).choose E *
        (bHigh^E * (Fintype.card Ω)^(n*g-E))) < (Fintype.card Ω)^(n*g)) :
    ∃ f : Fin n × Fin g → Ω,
      (∀ j, (Finset.univ.filter (fun i : Fin n => ∀ l : Fin g, f (i,l) ∉ low j)).card < D) ∧
      (∀ k, (Finset.univ.filter (fun i => f i ∈ high k)).card < E) := by
  classical
  let Row := Fin n × Fin g → Ω
  let e : (Fin n → Fin g → Ω) ≃ Row :=
    ⟨fun f i => f i.1 i.2,fun f i j => f (i,j),by intro f; rfl,by intro f; rfl⟩
  let badLow (j : J) : Finset Row :=
    (Finset.univ.filter (fun f : Fin n → Fin g → Ω =>
      D ≤ (Finset.univ.filter (fun i => ∀ l, f i l ∉ low j)).card)).image e
  let badHigh (k : K) : Finset Row :=
    Finset.univ.filter (fun f : Row =>
      E ≤ (Finset.univ.filter (fun i => f i ∈ high k)).card)
  have hL (j : J) : (badLow j).card ≤ n.choose D *
        (bLow^D * ((Fintype.card Ω)^g)^(n-D)) := by
    let event : Finset (Fin g → Ω) := Finset.univ.filter (fun x => ∀ i, x i ∉ low j)
    have h := depth_bad_card (V := Fin n) event D
    have he : event.card ≤ bLow := (group_failure_card (low j) g).le.trans (hlow j)
    apply Finset.card_image_le.trans
    apply (show _ ≤ n.choose D * (event.card^D * ((Fintype.card Ω)^g)^(n-D)) from ?_).trans
    · gcongr
    · simpa [event,Fintype.card_fun] using h
  have hH (k : K) : (badHigh k).card ≤ (n*g).choose E *
        (bHigh^E * (Fintype.card Ω)^(n*g-E)) := by
    have h := depth_bad_card (V := Fin n × Fin g) (high k) E
    apply (show _ ≤ (n*g).choose E * ((high k).card^E * (Fintype.card Ω)^(n*g-E)) from ?_).trans
    · gcongr
      exact hhigh k
    · simpa [badHigh,Fintype.card_prod] using h
  let bad := Finset.univ.biUnion badLow ∪ Finset.univ.biUnion badHigh
  have hb : bad.card < (Finset.univ : Finset Row).card := by
    calc
      _ ≤ (Finset.univ.biUnion badLow).card + (Finset.univ.biUnion badHigh).card :=
        Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add
        (by simpa using Finset.card_biUnion_le_card_mul (Finset.univ : Finset J) badLow _ (fun j _ => hL j))
        (by simpa using Finset.card_biUnion_le_card_mul (Finset.univ : Finset K) badHigh _ (fun k _ => hH k))
      _ < _ := by simpa [Row,Fintype.card_fun,Fintype.card_prod] using hnum
  obtain ⟨f,_,hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hb
  refine ⟨f,?_,?_⟩
  · intro j
    by_contra! h
    apply hf
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,
      Finset.mem_image.mpr ⟨e.symm f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,e.apply_symm_apply f⟩⟩)
  · intro k
    by_contra! h
    apply hf
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)

end BoxPiercing
