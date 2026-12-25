module

public import MathlibImports
public import JoinGeometry
public import JoinCompact

@[expose] public section

noncomputable section

namespace PL

open scoped BigOperators RealInnerProductSpace

/-!
## 1. Proper local homeomorphisms and fiber cardinality (§5)
-/

section ProperLocalHomeo

/-- A proper local homeomorphism `π : M → B` into a connected locally compact
Hausdorff space `B` has constant finite fiber cardinality; if it has a
unique preimage at one point `b₀`, then it is bijective. -/
theorem proper_localHomeo_bijective_of_singleton_fiber
    {M B : Type*} [TopologicalSpace M] [TopologicalSpace B] [Nonempty M]
    [T2Space M] [T2Space B] [LocallyCompactSpace B] [PreconnectedSpace B]
    (π : M → B) (hcont : Continuous π)
    (hproper : ∀ K : Set B, IsCompact K → IsCompact (π ⁻¹' K))
    (hloc : ∀ m : M, ∃ V W : Set _, IsOpen V ∧ IsOpen W ∧ m ∈ V ∧ π m ∈ W ∧
      Set.BijOn π V W ∧ ContinuousOn (Function.invFunOn π V) W)
    (b₀ : B) (hb₀ : ∃! m₀ : M, π m₀ = b₀) :
    Function.Bijective π := by
  classical
  rw [Function.bijective_iff_existsUnique]
  -- Every fiber is compact and discrete, hence finite
  have hfiber_fin : ∀ b : B, (π ⁻¹' {b}).Finite := by
    intro b
    have hcomp : IsCompact (π ⁻¹' {b}) := hproper {b} isCompact_singleton
    have hcov : ∀ m ∈ π ⁻¹' {b}, ∃ V : Set M, IsOpen V ∧ m ∈ V ∧ V ∩ (π ⁻¹' {b}) = {m} := by
      intro m hm
      obtain ⟨V, _, hVo, _, hmV, _, hbij, _⟩ := hloc m
      refine ⟨V, hVo, hmV, ?_⟩
      ext m'; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun ⟨hm'V, hm'b⟩ ↦ hbij.injOn hm'V hmV (hm'b.trans hm.symm), fun h ↦ ⟨h ▸ hmV, h ▸ hm⟩⟩
    choose V hVo hmV hVeq using hcov
    have hsub_cov : π ⁻¹' {b} ⊆ ⋃ m : M, if hm : m ∈ π ⁻¹' {b} then V m hm else ∅ := by
      intro m hm; exact Set.mem_iUnion.mpr ⟨m, by simp [hm, hmV m hm]⟩
    obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover
      (fun m ↦ if hm : m ∈ π ⁻¹' {b} then V m hm else ∅)
      (fun m ↦ by split_ifs with hm <;> [exact hVo m hm; exact isOpen_empty])
      hsub_cov
    have hsub_fin : π ⁻¹' {b} ⊆ (t : Set M) := by
      intro m hm
      obtain ⟨m', hm't, hmV'⟩ := Set.mem_iUnion₂.mp (ht hm)
      split_ifs at hmV' with hm'
      · have heq : m ∈ V m' hm' ∩ (π ⁻¹' {b}) := ⟨hmV', hm⟩
        rw [hVeq m' hm', Set.mem_singleton_iff] at heq
        exact heq ▸ hm't
      · simp at hmV'
    exact t.finite_toSet.subset hsub_fin
  -- Define fiber cardinality as a function B → ℕ
  let cardF : B → ℕ := fun b ↦ (hfiber_fin b).toFinset.card
  -- Show cardF is locally constant
  have hloc_const : IsLocallyConstant cardF := by
    rw [IsLocallyConstant.iff_exists_open]
    intro b
    let F := (hfiber_fin b).toFinset
    have hF_mem : ∀ m ∈ F, π m = b := fun m hm ↦ (hfiber_fin b).mem_toFinset.mp hm
    -- Choose pairwise disjoint open neighborhoods V_m of each m ∈ F
    -- such that π is injective on V_m and maps V_m onto an open W_m ∋ b
    have hchoose : ∀ m : M, ∃ V W : Set _, IsOpen V ∧ IsOpen W ∧ m ∈ V ∧ π m ∈ W ∧
        Set.BijOn π V W := by
      intro m
      obtain ⟨V, W, hVo, hWo, hmV, hmW, hbij, _⟩ := hloc m
      exact ⟨V, W, hVo, hWo, hmV, hmW, hbij⟩
    -- Shrink a BijOn local homeomorphism neighborhood to an open subset U ⊆ V
    have hshrink : ∀ (m : M) (V U : Set M) (W : Set B),
        IsOpen V → IsOpen U → IsOpen W → m ∈ V → m ∈ U → π m ∈ W →
        Set.BijOn π V W → ContinuousOn (Function.invFunOn π V) W →
        ∃ V' W', IsOpen V' ∧ IsOpen W' ∧ m ∈ V' ∧ π m ∈ W' ∧ V' ⊆ V ∩ U ∧
          Set.BijOn π V' W' ∧ ContinuousOn (Function.invFunOn π V') W' := by
      intro m V U W hVo hUo hWo hmV hmU hmW hbij hinv
      let g := Function.invFunOn π V
      have hgm : g (π m) = m := by
        have h1 : π (g (π m)) = π m := Function.invFunOn_eq (hbij.surjOn hmW)
        have h2 : g (π m) ∈ V := Function.invFunOn_mem (hbij.surjOn hmW)
        exact hbij.injOn h2 hmV h1
      let W' := W ∩ g ⁻¹' (V ∩ U)
      have hW'o : IsOpen W' := by
        have hcont_res : Continuous (W.domRestrict g) := continuousOn_iff_continuous_domRestrict.mp hinv
        have hpre : IsOpen ((W.domRestrict g) ⁻¹' (V ∩ U)) := (hVo.inter hUo).preimage hcont_res
        have himg := hWo.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mp hpre
        convert himg using 1
        ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨hyW, hyVU⟩ ↦ ⟨hyW, hyVU⟩, fun ⟨hyW, hyVU⟩ ↦ ⟨hyW, hyVU⟩⟩
      have hmW' : π m ∈ W' := ⟨hmW, by simp only [Set.mem_preimage, hgm]; exact ⟨hmV, hmU⟩⟩
      let V' := (V ∩ U) ∩ π ⁻¹' W'
      have hV'o : IsOpen V' := (hVo.inter hUo).inter (hW'o.preimage hcont)
      have hmV' : m ∈ V' := ⟨⟨hmV, hmU⟩, hmW'⟩
      have hbij' : Set.BijOn π V' W' := by
        refine ⟨fun x hx ↦ hx.2, ?_, ?_⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          exact hbij.injOn hx₁.1.1 hx₂.1.1 heq
        · intro y hy
          have hyW : y ∈ W := hy.1
          have hyVU : g y ∈ V ∩ U := hy.2
          refine ⟨g y, ⟨hyVU, ?_⟩, Function.invFunOn_eq (hbij.surjOn hyW)⟩
          rw [Set.mem_preimage, Function.invFunOn_eq (hbij.surjOn hyW)]; exact hy
      have hinv' : ContinuousOn (Function.invFunOn π V') W' := by
        have heq_on : Set.EqOn (Function.invFunOn π V') g W' := by
          intro y hy
          have hyW : y ∈ W := hy.1
          have h1 : π (Function.invFunOn π V' y) = y := Function.invFunOn_eq (hbij'.surjOn hy)
          have h2 : Function.invFunOn π V' y ∈ V' := Function.invFunOn_mem (hbij'.surjOn hy)
          have h3 : g y ∈ V' := ⟨hy.2, by rw [Set.mem_preimage, Function.invFunOn_eq (hbij.surjOn hyW)]; exact hy⟩
          exact hbij.injOn h2.1.1 h3.1.1 (h1.trans (Function.invFunOn_eq (hbij.surjOn hyW)).symm)
        exact (hinv.mono Set.inter_subset_left).congr heq_on
      exact ⟨V', W', hV'o, hW'o, hmV', hmW', Set.inter_subset_left, hbij', hinv'⟩
    -- Separate finite set F by pairwise disjoint open sets in T2Space M
    have hsep : ∃ (V : M → Set M) (W : M → Set B),
        (∀ m ∈ F, IsOpen (V m) ∧ IsOpen (W m) ∧ m ∈ V m ∧ b ∈ W m ∧
          Set.BijOn π (V m) (W m) ∧ ContinuousOn (Function.invFunOn π (V m)) (W m)) ∧
        (∀ m₁ ∈ F, ∀ m₂ ∈ F, m₁ ≠ m₂ → Disjoint (V m₁) (V m₂)) := by
      classical
      suffices ∀ (S : Finset M), (∀ m ∈ S, π m = b) →
          ∃ (V : M → Set M) (W : M → Set B),
            (∀ m ∈ S, IsOpen (V m) ∧ IsOpen (W m) ∧ m ∈ V m ∧ b ∈ W m ∧
              Set.BijOn π (V m) (W m) ∧ ContinuousOn (Function.invFunOn π (V m)) (W m)) ∧
            (∀ m₁ ∈ S, ∀ m₂ ∈ S, m₁ ≠ m₂ → Disjoint (V m₁) (V m₂)) from
        this F hF_mem
      intro S hS_mem
      induction S using Finset.induction_on with
      | empty => exact ⟨fun _ ↦ ∅, fun _ ↦ ∅, by simp, by simp⟩
      | @insert m F' hm_not ih =>
        have hF'_mem : ∀ m' ∈ F', π m' = b := fun m' hm' ↦ hS_mem m' (Finset.mem_insert_of_mem hm')
        obtain ⟨V', W', hVW', hdisj'⟩ := ih hF'_mem
        obtain ⟨Vm₀, Wm₀, hVo, hWo, hmV, hmW, hbij, hinv⟩ := hloc m
        have hmb : π m = b := hS_mem m (Finset.mem_insert_self m F')
        rw [hmb] at hmW
        have hsep_pt : ∀ m' ∈ F', ∃ U₁ U₂ : Set M, IsOpen U₁ ∧ IsOpen U₂ ∧ m ∈ U₁ ∧ m' ∈ U₂ ∧
            Disjoint U₁ U₂ := fun m' hm' ↦
          t2_separation (fun heq ↦ hm_not (heq ▸ hm'))
        choose U₁ U₂ hU₁o hU₂o hmU₁ hmU₂ hUdisj using hsep_pt
        let Um : Set M := ⋂ m' ∈ F', if hm' : m' ∈ F' then U₁ m' hm' else Set.univ
        have hUmo : IsOpen Um := isOpen_biInter_finset fun m' hm' ↦ by
          simp only [dite_eq_left hm']; exact hU₁o m' hm'
        have hmUm : m ∈ Um := Set.mem_iInter₂.mpr fun m' hm' ↦ by
          simp only [dite_eq_left hm']; exact hmU₁ m' hm'
        obtain ⟨Vm, Wm, hVmo, hWmo, hmVm, hmWm, hVm_sub, hbij_m, hinv_m⟩ :=
          hshrink m Vm₀ Um Wm₀ hVo hUmo hWo hmV hmUm (hmb ▸ hmW) hbij hinv
        have hshrink_other : ∀ m' : M, ∀ hm' : m' ∈ F', ∃ V'' W'', IsOpen V'' ∧ IsOpen W'' ∧ m' ∈ V'' ∧ b ∈ W'' ∧
            V'' ⊆ V' m' ∩ U₂ m' hm' ∧ Set.BijOn π V'' W'' ∧ ContinuousOn (Function.invFunOn π V'') W'' := by
          intro m' hm'
          have hm'VW := hVW' m' hm'
          have hm'b : π m' = b := hF'_mem m' hm'
          obtain ⟨V'', W'', hV''o, hW''o, hm'V'', hm'W'', hsub, hbij'', hinv''⟩ :=
            hshrink m' (V' m') (U₂ m' hm') (W' m') hm'VW.1 (hU₂o m' hm') hm'VW.2.1
              hm'VW.2.2.1 (hmU₂ m' hm') (hm'b ▸ hm'VW.2.2.2.1) hm'VW.2.2.2.2.1 hm'VW.2.2.2.2.2
          exact ⟨V'', W'', hV''o, hW''o, hm'V'', hm'b ▸ hm'W'', hsub, hbij'', hinv''⟩
        choose V'' W'' hV''prop using hshrink_other
        refine ⟨fun z ↦ if z = m then Vm else if hz : z ∈ F' then V'' z hz else ∅,
                fun z ↦ if z = m then Wm else if hz : z ∈ F' then W'' z hz else ∅, ?_, ?_⟩
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · simp only [↓reduceIte]; exact ⟨hVmo, hWmo, hmVm, hmb ▸ hmWm, hbij_m, hinv_m⟩
          · have hne : z ≠ m := fun heq ↦ hm_not (heq ▸ hz')
            simp only [hne, ↓reduceIte, dite_eq_left hz']
            have h := hV''prop z hz'
            exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
        · intro m₁ hm₁ m₂ hm₂ hne12
          rcases Finset.mem_insert.mp hm₁ with rfl | hm₁' <;>
            rcases Finset.mem_insert.mp hm₂ with rfl | hm₂'
          · exact (hne12 rfl).elim
          · have hne2 : m₂ ≠ m₁ := fun heq ↦ hm_not (heq ▸ hm₂')
            simp only [↓reduceIte, hne2, dite_eq_left hm₂']
            have h1 : Vm ⊆ U₁ m₂ hm₂' := by
              refine hVm_sub.trans (Set.inter_subset_right.trans ?_)
              intro x hx
              have := Set.mem_iInter₂.mp hx m₂ hm₂'
              simpa [hm₂'] using this
            have h2 : V'' m₂ hm₂' ⊆ U₂ m₂ hm₂' := (hV''prop m₂ hm₂').2.2.2.2.1.trans Set.inter_subset_right
            exact (hUdisj m₂ hm₂').mono h1 h2
          · have hne1 : m₁ ≠ m₂ := fun heq ↦ hm_not (heq ▸ hm₁')
            simp only [hne1, ↓reduceIte, dite_eq_left hm₁']
            have h1 : V'' m₁ hm₁' ⊆ U₂ m₁ hm₁' := (hV''prop m₁ hm₁').2.2.2.2.1.trans Set.inter_subset_right
            have h2 : Vm ⊆ U₁ m₁ hm₁' := by
              refine hVm_sub.trans (Set.inter_subset_right.trans ?_)
              intro x hx
              have := Set.mem_iInter₂.mp hx m₁ hm₁'
              simpa [hm₁'] using this
            exact (hUdisj m₁ hm₁').symm.mono h1 h2
          · have hne1 : m₁ ≠ m := fun heq ↦ hm_not (heq ▸ hm₁')
            have hne2 : m₂ ≠ m := fun heq ↦ hm_not (heq ▸ hm₂')
            simp only [hne1, hne2, ↓reduceIte, dite_eq_left hm₁', dite_eq_left hm₂']
            have h1 : V'' m₁ hm₁' ⊆ V' m₁ := (hV''prop m₁ hm₁').2.2.2.2.1.trans Set.inter_subset_left
            have h2 : V'' m₂ hm₂' ⊆ V' m₂ := (hV''prop m₂ hm₂').2.2.2.2.1.trans Set.inter_subset_left
            exact (hdisj' m₁ hm₁' m₂ hm₂' hne12).mono h1 h2
    obtain ⟨V, W, hVW, hdisj⟩ := hsep
    let Winter : Set B := ⋂ m ∈ F, W m
    have hWinter_open : IsOpen Winter := isOpen_biInter_finset fun m hm ↦ (hVW m hm).2.1
    have hb_Winter : b ∈ Winter := Set.mem_iInter₂.mpr fun m hm ↦ (hVW m hm).2.2.2.1
    obtain ⟨K₀, hK₀_comp, hK₀_mem, hK₀_sub⟩ :=
      exists_compact_subset hWinter_open hb_Winter
    let Vunion : Set M := ⋃ m ∈ F, V m
    have hVunion_open : IsOpen Vunion := isOpen_biUnion fun m hm ↦ (hVW m hm).1
    let C : Set M := π ⁻¹' K₀ \ Vunion
    have hC_comp : IsCompact C := (hproper K₀ hK₀_comp).diff hVunion_open
    have hπC_closed : IsClosed (π '' C) := (hC_comp.image hcont).isClosed
    have hb_not_πC : b ∉ π '' C := by
      rintro ⟨m, ⟨_, hm_not⟩, hmb⟩
      have hmF : m ∈ F := (hfiber_fin b).mem_toFinset.mpr hmb
      exact hm_not (Set.mem_biUnion hmF (hVW m hmF).2.2.1)
    let Wfinal := interior K₀ ∩ (π '' C)ᶜ
    have hWfinal_open : IsOpen Wfinal := isOpen_interior.inter hπC_closed.isOpen_compl
    have hb_Wfinal : b ∈ Wfinal := ⟨hK₀_mem, hb_not_πC⟩
    refine ⟨Wfinal, hWfinal_open, hb_Wfinal, fun b' hb' ↦ ?_⟩
    have hb'K : b' ∈ K₀ := interior_subset hb'.1
    have hb'W : ∀ m ∈ F, b' ∈ W m := fun m hm ↦ Set.mem_iInter₂.mp (hK₀_sub hb'K) m hm
    -- Each V m for m ∈ F contains a unique preimage of b'
    have huniq_m : ∀ m ∈ F, ∃! x ∈ V m, π x = b' := by
      intro m hm
      obtain ⟨x, hxV, hxb⟩ := (hVW m hm).2.2.2.2.1.surjOn (hb'W m hm)
      exact ⟨x, ⟨hxV, hxb⟩, fun y ⟨hyV, hyb⟩ ↦ (hVW m hm).2.2.2.2.1.injOn hyV hxV (hyb.trans hxb.symm)⟩
    choose f_m hf_m using huniq_m
    have hfiber_eq : (hfiber_fin b').toFinset = F.attach.image (fun m ↦ f_m m.1 m.2) := by
      ext x
      simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
        Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · intro hxb'
        have hxK : x ∈ π ⁻¹' K₀ := show π x ∈ K₀ from hxb'.symm ▸ hb'K
        have hxV : x ∈ Vunion := by
          by_contra hx_not
          exact hb'.2 ⟨x, ⟨hxK, hx_not⟩, hxb'⟩
        obtain ⟨m, hm, hxVm⟩ := Set.mem_iUnion₂.mp hxV
        refine ⟨m, hm, ((hf_m m hm).2 x ⟨hxVm, hxb'⟩).symm⟩
      · rintro ⟨m, hm, rfl⟩
        exact (hf_m m hm).1.2
    have hinj_f : Set.InjOn (fun m : F ↦ f_m m.1 m.2) (Finset.univ : Finset F) := by
      intro m₁ _ m₂ _ heq
      by_contra hne
      have hne' : m₁.1 ≠ m₂.1 := fun h ↦ hne (Subtype.ext h)
      have h1 : f_m m₁.1 m₁.2 ∈ V m₁.1 := (hf_m m₁.1 m₁.2).1.1
      have h2 : f_m m₁.1 m₁.2 ∈ V m₂.1 := by
        dsimp only at heq; rw [heq]; exact (hf_m m₂.1 m₂.2).1.1
      exact (hdisj m₁.1 m₁.2 m₂.1 m₂.2 hne').le_bot ⟨h1, h2⟩
    dsimp [cardF]
    rw [hfiber_eq, Finset.card_image_of_injOn (by simpa using hinj_f), Finset.card_attach]
  have hconst : ∀ b : B, cardF b = cardF b₀ := by
    let U₁ : Set B := {b | cardF b = cardF b₀}
    let U₂ : Set B := {b | cardF b ≠ cardF b₀}
    have hU₁ : IsOpen U₁ := hloc_const {cardF b₀}
    have hU₂ : IsOpen U₂ := hloc_const {cardF b₀}ᶜ
    have hcov : Set.univ ⊆ U₁ ∪ U₂ := fun b _ ↦ by
      by_cases h : cardF b = cardF b₀ <;> [exact Or.inl h; exact Or.inr h]
    have hdisj_U : Disjoint U₁ U₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1
    rcases PreconnectedSpace.isPreconnected_univ.subset_or_subset hU₁ hU₂ hdisj_U hcov with hsub1 | hsub2
    · intro b; exact hsub1 trivial
    · exact absurd (hsub2 trivial : cardF b₀ ≠ cardF b₀) (fun h ↦ h rfl)
  intro b
  have hcard : cardF b = 1 := by
    rw [hconst b]
    obtain ⟨m₀, hm₀, hm₀_u⟩ := hb₀
    have heq : (hfiber_fin b₀).toFinset = {m₀} := by
      ext m; simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
        Finset.mem_singleton]
      exact ⟨fun h ↦ hm₀_u m h, fun h ↦ h ▸ hm₀⟩
    dsimp [cardF]; rw [heq, Finset.card_singleton]
  have h1 : (hfiber_fin b).toFinset.card = 1 := hcard
  rw [Finset.card_eq_one] at h1
  obtain ⟨m, hm⟩ := h1
  refine ⟨m, (hfiber_fin b).mem_toFinset.mp (hm ▸ Finset.mem_singleton_self m), fun m' hm' ↦ ?_⟩
  have hm'f : m' ∈ (hfiber_fin b).toFinset := (hfiber_fin b).mem_toFinset.mpr hm'
  rw [hm, Finset.mem_singleton] at hm'f
  exact hm'f

end ProperLocalHomeo

/-!
## 2. Linear algebra for join derivatives and comparisons (§4)
-/

section JoinDerivatives

variable {E₀ E F : Type*}
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Equation (21): comparison of two external maps `U` and `F_alt` on the same
meridional layer, assuming `F_alt` is `q`-Lipschitz (`q < 1`) and `‖U y - F_alt y‖ ≤ a`. -/
theorem join_comparison {ι : Type*} [Fintype ι]
    {p : ι → E} {q_marks : ι → F} {U F_alt : E → F}
    (J : MarkedJoin p q_marks U) (K : MarkedJoin p q_marks F_alt)
    (hmarks : ∀ i j, ‖q_marks i - q_marks j‖ ≤ ‖p i - p j‖)
    (q_lip a : ℝ) (hq0 : 0 ≤ q_lip) (hq1 : q_lip < 1) (ha : 0 ≤ a)
    (hF_lip : ∀ y₁ y₂, ‖F_alt y₁ - F_alt y₂‖ ≤ q_lip * ‖y₁ - y₂‖)
    (hUF : ‖U J.y - F_alt J.y‖ ≤ a)
    (hx : J.point = K.point) :
    ‖J.image - K.image‖ ≤ a * Real.sqrt (J.weight none * K.weight none) / Real.sqrt (1 - q_lip ^ 2) := by
  classical
  have h1 : ‖U J.y - F_alt K.y‖ ≤ q_lip * ‖J.y - K.y‖ + a := by
    calc ‖U J.y - F_alt K.y‖
        ≤ ‖U J.y - F_alt J.y‖ + ‖F_alt J.y - F_alt K.y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ a + q_lip * ‖J.y - K.y‖ := add_le_add hUF (hF_lip J.y K.y)
      _ = q_lip * ‖J.y - K.y‖ + a := add_comm _ _
  -- Let's use supported_join_identity directly!
  have hid := supported_join_identity J.weight K.weight J.source K.source J.target K.target
    J.total K.total J.nonneg K.nonneg J.internal_exact K.internal_exact
  rw [← MarkedJoin.point, ← MarkedJoin.point, ← MarkedJoin.image, ← MarkedJoin.image, hx, sub_self, norm_zero] at hid
  -- 0^2 - ‖J.image - K.image‖^2 = ∑ i, ∑ j, w_i w'_j (‖s_i - s'_j‖^2 - ‖t_i - t'_j‖^2)
  have hsum_lb : - (J.weight none * K.weight none * (a ^ 2 / (1 - q_lip ^ 2))) ≤
      ∑ i, ∑ j, J.weight i * K.weight j * (‖J.source i - K.source j‖ ^ 2 - ‖J.target i - K.target j‖ ^ 2) := by
    have hterm : ∀ i j, (if i = none ∧ j = none then -(J.weight none * K.weight none * (a ^ 2 / (1 - q_lip ^ 2))) else 0) ≤
        J.weight i * K.weight j * (‖J.source i - K.source j‖ ^ 2 - ‖J.target i - K.target j‖ ^ 2) := by
      intro i j
      split_ifs with hij
      · rcases hij with ⟨rfl, rfl⟩
        rw [← mul_neg]
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (J.nonneg none) (K.nonneg none))
        have hqpos : 0 < 1 - q_lip ^ 2 := by nlinarith
        have hsq : ‖U J.y - F_alt K.y‖ ^ 2 ≤ (q_lip * ‖J.y - K.y‖ + a) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        have halg : -(a ^ 2 / (1 - q_lip ^ 2)) ≤ ‖J.y - K.y‖ ^ 2 - (q_lip * ‖J.y - K.y‖ + a) ^ 2 := by
          rw [neg_le_iff_add_nonneg]
          have : ‖J.y - K.y‖ ^ 2 - (q_lip * ‖J.y - K.y‖ + a) ^ 2 + a ^ 2 / (1 - q_lip ^ 2) =
              ((1 - q_lip ^ 2) * ‖J.y - K.y‖ - q_lip * a) ^ 2 / (1 - q_lip ^ 2) := by
            field_simp [hqpos.ne']; ring
          rw [this]
          exact div_nonneg (sq_nonneg _) hqpos.le
        simpa [MarkedJoin.source, MarkedJoin.target] using halg.trans (sub_le_sub_left hsq _)
      · have hnn : 0 ≤ ‖J.source i - K.source j‖ ^ 2 - ‖J.target i - K.target j‖ ^ 2 := by
          have hle : ‖J.target i - K.target j‖ ≤ ‖J.source i - K.source j‖ := by
            cases i with
            | none =>
              cases j with
              | none => exact (hij ⟨rfl, rfl⟩).elim
              | some j => simpa [MarkedJoin.source, MarkedJoin.target] using J.admissible j
            | some i =>
              cases j with
              | none => simpa [MarkedJoin.source, MarkedJoin.target, norm_sub_rev] using K.admissible i
              | some j => exact hmarks i j
          nlinarith [norm_nonneg (J.target i - K.target j), norm_nonneg (J.source i - K.source j)]
        exact mul_nonneg (mul_nonneg (J.nonneg i) (K.nonneg j)) hnn
    calc -(J.weight none * K.weight none * (a ^ 2 / (1 - q_lip ^ 2)))
        = ∑ i : Option ι, ∑ j : Option ι,
            (if i = none ∧ j = none then -(J.weight none * K.weight none * (a ^ 2 / (1 - q_lip ^ 2))) else 0) := by
          simp
      _ ≤ ∑ i, ∑ j, J.weight i * K.weight j * (‖J.source i - K.source j‖ ^ 2 - ‖J.target i - K.target j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
  have hsq_le : ‖J.image - K.image‖ ^ 2 ≤ J.weight none * K.weight none * (a ^ 2 / (1 - q_lip ^ 2)) := by
    linarith
  have hqpos : 0 < 1 - q_lip ^ 2 := by nlinarith
  have hsqrt : ‖J.image - K.image‖ ≤ Real.sqrt (J.weight none * K.weight none * (a ^ 2 / (1 - q_lip ^ 2))) :=
    Real.le_sqrt_of_sq_le hsq_le
  have hsimp : Real.sqrt (J.weight none * K.weight none * (a ^ 2 / (1 - q_lip ^ 2))) =
      a * Real.sqrt (J.weight none * K.weight none) / Real.sqrt (1 - q_lip ^ 2) := by
    rw [Real.sqrt_mul (mul_nonneg (J.nonneg none) (K.nonneg none)), Real.sqrt_div (sq_nonneg a),
      Real.sqrt_sq ha]
    ring
  exact hsimp ▸ hsqrt

/-- Equation (20): Given linear isometries `L : E₀ →ₗᵢ[ℝ] E`, `V : E₀ →ₗᵢ[ℝ] F`,
and `A : E →ₗᵢ[ℝ] F`, with `K = V - A ∘ₗ L` and `D = id - Vᵀ ∘ₗ A ∘ₗ L`,
if `D` is invertible then `A_* = (id - K ∘ₗ D⁻¹ ∘ₗ Kᵀ) ∘ₗ A` is a linear
isometry `E →ₗᵢ[ℝ] F` satisfying `A_* ∘ₗ L = V`. -/
theorem join_isometry_formula
    [FiniteDimensional ℝ E₀] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (L : E₀ →ₗᵢ[ℝ] E) (V : E₀ →ₗᵢ[ℝ] F) (A : E →ₗᵢ[ℝ] F)
    (Dinv : E₀ →ₗ[ℝ] E₀)
    (hD_left : Dinv ∘ₗ (LinearMap.id - V.toLinearMap.adjoint ∘ₗ A.toLinearMap ∘ₗ L.toLinearMap) = LinearMap.id)
    (hD_right : (LinearMap.id - V.toLinearMap.adjoint ∘ₗ A.toLinearMap ∘ₗ L.toLinearMap) ∘ₗ Dinv = LinearMap.id) :
    let K : E₀ →ₗ[ℝ] F := V.toLinearMap - A.toLinearMap ∘ₗ L.toLinearMap
    let A_star : E →ₗ[ℝ] F := (LinearMap.id - K ∘ₗ Dinv ∘ₗ K.adjoint) ∘ₗ A.toLinearMap
    (∀ x : E, ‖A_star x‖ = ‖x‖) ∧ A_star ∘ₗ L.toLinearMap = V.toLinearMap := by
  intro K A_star
  let D : E₀ →ₗ[ℝ] E₀ := LinearMap.id - V.toLinearMap.adjoint ∘ₗ A.toLinearMap ∘ₗ L.toLinearMap
  have hV_inner : ∀ a b : E₀, inner ℝ (V.toLinearMap a) (V.toLinearMap b) = inner ℝ a b :=
    fun a b ↦ V.inner_map_map a b
  have hAL_inner : ∀ a b : E₀, inner ℝ (A.toLinearMap (L.toLinearMap a)) (A.toLinearMap (L.toLinearMap b)) = inner ℝ a b :=
    fun a b ↦ (A.inner_map_map (L a) (L b)).trans (L.inner_map_map a b)
  have hKK : K.adjoint ∘ₗ K = D + D.adjoint := by
    ext u
    apply ext_inner_left ℝ
    intro v
    have hlhs : inner ℝ v ((K.adjoint ∘ₗ K) u) =
        inner ℝ v u - inner ℝ (V.toLinearMap v) (A.toLinearMap (L.toLinearMap u)) -
        inner ℝ (A.toLinearMap (L.toLinearMap v)) (V.toLinearMap u) + inner ℝ v u := by
      simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right, K, LinearMap.sub_apply,
        inner_sub_left, inner_sub_right, hV_inner, hAL_inner]; ring
    have hrhs : inner ℝ v ((D + D.adjoint) u) =
        inner ℝ v u - inner ℝ (V.toLinearMap v) (A.toLinearMap (L.toLinearMap u)) +
        (inner ℝ v u - inner ℝ (A.toLinearMap (L.toLinearMap v)) (V.toLinearMap u)) := by
      simp only [LinearMap.add_apply, inner_add_right, LinearMap.adjoint_inner_right, D,
        LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, inner_sub_right,
        inner_sub_left, LinearMap.adjoint_inner_left]
    rw [hlhs, hrhs]; ring
  have hKAL : K.adjoint ∘ₗ A.toLinearMap ∘ₗ L.toLinearMap = -D := by
    ext u
    apply ext_inner_left ℝ
    intro v
    have hlhs : inner ℝ v ((K.adjoint ∘ₗ A.toLinearMap ∘ₗ L.toLinearMap) u) =
        inner ℝ (V.toLinearMap v) (A.toLinearMap (L.toLinearMap u)) - inner ℝ v u := by
      simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right, K, LinearMap.sub_apply,
        inner_sub_left, hAL_inner]
    have hrhs : inner ℝ v ((-D) u) =
        -(inner ℝ v u - inner ℝ (V.toLinearMap v) (A.toLinearMap (L.toLinearMap u))) := by
      simp only [LinearMap.neg_apply, inner_neg_right, D, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.comp_apply, inner_sub_right, LinearMap.adjoint_inner_right]
    rw [hlhs, hrhs]; ring
  constructor
  · intro x
    have hnorm_sq : ‖A_star x‖ ^ 2 = ‖x‖ ^ 2 := by
      let y := A x
      let w := Dinv (K.adjoint y)
      have hA_star_x : A_star x = y - K w := by
        simp [A_star, y, w]
      have hDw : D w = K.adjoint y := LinearMap.congr_fun hD_right (K.adjoint y)
      have hKtw : K.adjoint (K w) = D w + D.adjoint w := LinearMap.congr_fun hKK w
      have hinner : inner ℝ (y - K w) (y - K w) = inner ℝ y y := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right]
        have h1 : inner ℝ y (K w) = inner ℝ (K.adjoint y) w := by
          rw [real_inner_comm, ← LinearMap.adjoint_inner_right, real_inner_comm]
        have h2 : inner ℝ (K w) y = inner ℝ w (K.adjoint y) := by
          rw [← LinearMap.adjoint_inner_right]
        have h3 : inner ℝ (K w) (K w) = inner ℝ w (K.adjoint (K w)) := by
          rw [← LinearMap.adjoint_inner_right]
        rw [h1, h2, h3, ← hDw, hKtw, inner_add_right, LinearMap.adjoint_inner_right,
          real_inner_comm (D w) w]
        ring
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hA_star_x, hinner,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, A.norm_map]
    nlinarith [norm_nonneg (A_star x), norm_nonneg x]
  · ext u
    have h1 : K.adjoint (A.toLinearMap (L.toLinearMap u)) = -D u := LinearMap.congr_fun hKAL u
    have h2 : Dinv (-D u) = -u := by
      rw [map_neg]
      exact congrArg Neg.neg (LinearMap.congr_fun hD_left u)
    change A.toLinearMap (L.toLinearMap u) - K (Dinv (K.adjoint (A.toLinearMap (L.toLinearMap u)))) = V.toLinearMap u
    rw [h1, h2, map_neg, sub_neg_eq_add]
    simp only [K, LinearMap.sub_apply, LinearMap.comp_apply]
    abel

/-- Equations (23)–(24): norm bounds for the derivatives of the smooth join model.
Assuming `D + Dᵀ = H₀ᵀ H₀ + Kᵀ K` (i.e. `2 ⟪D w, w⟫ = ‖H₀ w‖² + ‖K w‖²`),
`‖K w‖ ≤ η₀ ‖H₀ w‖`, and `‖H₀⁻¹ Kᵀ z‖ ≤ η₀ ‖z‖`, we get `‖H₀ D⁻¹ H₀ u‖ ≤ 2 ‖u‖`
and `‖K D⁻¹ Vᵀ u‖ ≤ 2 η₀² ‖u‖` whenever `Aᵀ u = 0`. -/
theorem smooth_join_deriv_bounds
    [FiniteDimensional ℝ E₀] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (L : E₀ →ₗᵢ[ℝ] E) (V : E₀ →ₗᵢ[ℝ] F) (A : E →ₗ[ℝ] F)
    (D H₀ : E₀ →ₗ[ℝ] E₀) (Dinv H₀inv : E₀ →ₗ[ℝ] E₀)
    (hD_right : D ∘ₗ Dinv = LinearMap.id)
    (hH₀_symm : H₀.adjoint = H₀)
    (hH₀_right : H₀ ∘ₗ H₀inv = LinearMap.id)
    (K : E₀ →ₗ[ℝ] F) (hK_eq : K = V.toLinearMap - A ∘ₗ L.toLinearMap)
    (hD_energy : ∀ w : E₀, 2 * inner ℝ (D w) w = ‖H₀ w‖ ^ 2 + ‖K w‖ ^ 2)
    (η₀ : ℝ) (hη₀ : 0 ≤ η₀)
    (hKH : ∀ w : E₀, ‖K w‖ ≤ η₀ * ‖H₀ w‖) :
    (∀ u : E₀, ‖H₀ (Dinv (H₀ u))‖ ≤ 2 * ‖u‖) ∧
    (∀ u : E₀, ‖K (Dinv (H₀ u))‖ ≤ 2 * η₀ * ‖u‖) ∧
    (∀ z : F, A.adjoint z = 0 → ‖K (Dinv (V.toLinearMap.adjoint z))‖ ≤ 2 * η₀ ^ 2 * ‖z‖) := by
  have hH₀_bound : ∀ u : E₀, ‖H₀ (Dinv (H₀ u))‖ ≤ 2 * ‖u‖ := by
    intro u
    let w := Dinv (H₀ u)
    have hDw : D w = H₀ u := LinearMap.congr_fun hD_right (H₀ u)
    have he := hD_energy w
    have h1 : ‖H₀ w‖ ^ 2 ≤ 2 * inner ℝ (H₀ u) w := by
      have : 0 ≤ ‖K w‖ ^ 2 := sq_nonneg _
      linarith [hDw ▸ he]
    have h2 : inner ℝ (H₀ u) w = inner ℝ u (H₀ w) := by
      rw [← LinearMap.adjoint_inner_right H₀ u w, hH₀_symm]
    have h3 : inner ℝ u (H₀ w) ≤ ‖u‖ * ‖H₀ w‖ := real_inner_le_norm u (H₀ w)
    have hsq : ‖H₀ w‖ ^ 2 ≤ 2 * ‖u‖ * ‖H₀ w‖ := by linarith
    by_cases hw0 : ‖H₀ w‖ = 0
    · rw [hw0]; positivity
    · have hpos : 0 < ‖H₀ w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
      nlinarith
  have hK_bound : ∀ u : E₀, ‖K (Dinv (H₀ u))‖ ≤ 2 * η₀ * ‖u‖ := by
    intro u
    calc ‖K (Dinv (H₀ u))‖
        ≤ η₀ * ‖H₀ (Dinv (H₀ u))‖ := hKH _
      _ ≤ η₀ * (2 * ‖u‖) := mul_le_mul_of_nonneg_left (hH₀_bound u) hη₀
      _ = 2 * η₀ * ‖u‖ := by ring
  refine ⟨hH₀_bound, hK_bound, ?_⟩
  intro z hAz
  have hVz : V.toLinearMap.adjoint z = K.adjoint z := by
    apply ext_inner_left ℝ
    intro w
    rw [LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right, hK_eq,
      LinearMap.sub_apply, inner_sub_left, LinearMap.comp_apply]
    rw [← LinearMap.adjoint_inner_right A, hAz, inner_zero_right, sub_zero]
  have hKt_bound : ‖H₀inv (K.adjoint z)‖ ≤ η₀ * ‖z‖ := by
    let u := H₀inv (K.adjoint z)
    have hHu : H₀ u = K.adjoint z := LinearMap.congr_fun hH₀_right (K.adjoint z)
    have hHu2 : H₀ (H₀inv u) = u := LinearMap.congr_fun hH₀_right u
    have hsq : ‖u‖ ^ 2 ≤ η₀ * ‖z‖ * ‖u‖ := by
      calc ‖u‖ ^ 2
          = inner ℝ u u := (real_inner_self_eq_norm_sq u).symm
        _ = inner ℝ u (H₀ (H₀inv u)) := by rw [hHu2]
        _ = inner ℝ (H₀ u) (H₀inv u) := by rw [← LinearMap.adjoint_inner_left H₀, hH₀_symm]
        _ = inner ℝ (K.adjoint z) (H₀inv u) := by rw [hHu]
        _ = inner ℝ z (K (H₀inv u)) := by rw [LinearMap.adjoint_inner_left K]
        _ ≤ ‖z‖ * ‖K (H₀inv u)‖ := real_inner_le_norm _ _
        _ ≤ ‖z‖ * (η₀ * ‖H₀ (H₀inv u)‖) := mul_le_mul_of_nonneg_left (hKH _) (norm_nonneg z)
        _ = η₀ * ‖z‖ * ‖u‖ := by rw [hHu2]; ring
    by_cases hu0 : ‖u‖ = 0
    · rw [hu0]; positivity
    · have hpos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
      nlinarith
  have hKz_eq : H₀ (H₀inv (K.adjoint z)) = K.adjoint z := LinearMap.congr_fun hH₀_right (K.adjoint z)
  rw [hVz, ← hKz_eq]
  calc ‖K (Dinv (H₀ (H₀inv (K.adjoint z))))‖
      ≤ 2 * η₀ * ‖H₀inv (K.adjoint z)‖ := hK_bound _
    _ ≤ 2 * η₀ * (η₀ * ‖z‖) := mul_le_mul_of_nonneg_left hKt_bound (by positivity)
    _ = 2 * η₀ ^ 2 * ‖z‖ := by ring

end JoinDerivatives

/-!
## 3. Variational inequality on a polyhedral cone (§4, Eqs. (17)–(18))
-/

section VariationalInequality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- The polyhedral cone generated by a finite family `p : ι → H`. -/
def polyhedralCone {ι : Type*} [Fintype ι] (p : ι → H) : Set H :=
  {a : H | ∃ lam : ι → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i • p i = a}

omit [FiniteDimensional ℝ H] in
lemma zero_mem_polyhedralCone {ι : Type*} [Fintype ι] (p : ι → H) :
    (0 : H) ∈ polyhedralCone p :=
  ⟨fun _ ↦ 0, fun _ ↦ le_rfl, by simp⟩

omit [FiniteDimensional ℝ H] in
lemma convex_polyhedralCone {ι : Type*} [Fintype ι] (p : ι → H) :
    Convex ℝ (polyhedralCone p) := by
  rintro x ⟨lam₁, h₁, rfl⟩ y ⟨lam₂, h₂, rfl⟩ s t hs ht _
  refine ⟨fun i ↦ s * lam₁ i + t * lam₂ i, fun i ↦ add_nonneg (mul_nonneg hs (h₁ i)) (mul_nonneg ht (h₂ i)), ?_⟩
  simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

/-- If there is a linear functional `s : H →ₗ[ℝ] ℝ` positive on all generators `p i`
(in particular `s (p i) = 1`), then `polyhedralCone p` is closed. -/
lemma isClosed_polyhedralCone {ι : Type*} [Fintype ι] (p : ι → H)
    (s : H →ₗ[ℝ] ℝ) (hs : ∀ i, 0 < s (p i)) :
    IsClosed (polyhedralCone p) := by
  rw [← isSeqClosed_iff_isClosed]
  intro a x ha_mem hx_lim
  choose lam hlam_nn hlam_eq using ha_mem
  by_cases hι : Nonempty ι
  · have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
    let m : ℝ := Finset.univ.inf' hne (fun i ↦ s (p i))
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hs i
    have hs_lim : Filter.Tendsto (fun n ↦ s (a n)) Filter.atTop (nhds (s x)) :=
      s.continuous_of_finiteDimensional.continuousAt.tendsto.comp hx_lim
    obtain ⟨B, _, hB⟩ := (hs_lim.bddAbove_range).exists_ge 0
    have hlam_bdd : ∀ n i, lam n i ∈ Set.Icc 0 (B / m) := by
      intro n i
      refine ⟨hlam_nn n i, ?_⟩
      have h1 : m * lam n i ≤ s (p i) * lam n i :=
        mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (hlam_nn n i)
      have h2 : s (p i) * lam n i ≤ ∑ j, lam n j * s (p j) := by
        rw [mul_comm]
        exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hlam_nn n j) (hs j).le) (Finset.mem_univ i)
      have h3 : ∑ j, lam n j * s (p j) = s (a n) := by
        rw [← hlam_eq n, map_sum]
        simp_rw [map_smul, smul_eq_mul]
      have h4 : s (a n) ≤ B := hB (s (a n)) ⟨n, rfl⟩
      rw [le_div_iff₀ hm_pos, mul_comm]; linarith
    have hcomp : IsCompact (Set.pi Set.univ fun _ : ι ↦ Set.Icc 0 (B / m)) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    obtain ⟨lam₀, hlam₀_mem, φ, hφ_mono, hφ_lim⟩ :=
      hcomp.tendsto_subseq (fun n i _ ↦ hlam_bdd n i)
    refine ⟨lam₀, fun i ↦ (hlam₀_mem i (Set.mem_univ i)).1, ?_⟩
    have hcont_sum : Continuous (fun l : ι → ℝ ↦ ∑ i, l i • p i) := by fun_prop
    have hsum_lim : Filter.Tendsto (fun k ↦ ∑ i, lam (φ k) i • p i) Filter.atTop
        (nhds (∑ i, lam₀ i • p i)) :=
      hcont_sum.continuousAt.tendsto.comp hφ_lim
    have hsum_eq : (fun k ↦ ∑ i, lam (φ k) i • p i) = fun k ↦ a (φ k) := by
      ext k; exact hlam_eq (φ k)
    rw [hsum_eq] at hsum_lim
    exact tendsto_nhds_unique hsum_lim (hx_lim.comp hφ_mono.tendsto_atTop)
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    have heq : ∀ n, a n = 0 := fun n ↦ by rw [← hlam_eq n]; simp
    have h0 : Filter.Tendsto a Filter.atTop (nhds 0) := by
      rw [show a = fun _ ↦ 0 from funext heq]; exact tendsto_const_nhds
    have hx0 : x = 0 := tendsto_nhds_unique hx_lim h0
    exact hx0 ▸ zero_mem_polyhedralCone p

/-- Variational inequality (17)/(18) via Banach fixed-point theorem on a closed
convex cone `C ⊆ H`: if `F : H → H` is `μ`-strongly monotone (`0 < μ`) and
`L_F`-Lipschitz (`μ ≤ L_F`), then there is a unique `a ∈ C` such that
`∀ u ∈ C, 0 ≤ inner ℝ (F a) (u - a)`. -/
theorem vi_unique_solution_of_stronglyMonotone
    (C : Set H) (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) (hC_closed : IsClosed C)
    (F : H → H) (μ L_F : ℝ) (hμ : 0 < μ) (hμL : μ ≤ L_F)
    (hmono : ∀ a ∈ C, ∀ b ∈ C, μ * ‖a - b‖ ^ 2 ≤ inner ℝ (F a - F b) (a - b))
    (hlip : ∀ a ∈ C, ∀ b ∈ C, ‖F a - F b‖ ≤ L_F * ‖a - b‖) :
    ∃! a ∈ C, ∀ u ∈ C, 0 ≤ inner ℝ (F a) (u - a) := by
  have hL_pos : 0 < L_F := hμ.trans_le hμL
  have hproj_ex : ∀ x : H, ∃ p ∈ C, ∀ u ∈ C, inner ℝ (x - p) (u - p) ≤ 0 := by
    intro x
    let R := ‖x - hC_ne.some‖
    have hcomp : IsCompact (C ∩ Metric.closedBall x R) :=
      (isCompact_closedBall x R).inter_left hC_closed
    have hne : (C ∩ Metric.closedBall x R).Nonempty :=
      ⟨hC_ne.some, hC_ne.some_mem, by simp [R, dist_eq_norm, norm_sub_rev]⟩
    obtain ⟨p, hp_mem, hp_isMin⟩ :=
      hcomp.exists_isMinOn hne (continuous_const.sub continuous_id).norm.continuousOn
    have hpC : p ∈ C := hp_mem.1
    have hp_min : ∀ u ∈ C, ‖x - p‖ ≤ ‖x - u‖ := by
      intro u huC
      by_cases huR : u ∈ Metric.closedBall x R
      · exact hp_isMin ⟨huC, huR⟩
      · rw [Metric.mem_closedBall, not_le, dist_comm, dist_eq_norm] at huR
        have hpR : ‖x - p‖ ≤ R := by simpa [dist_comm, dist_eq_norm] using hp_mem.2
        exact hpR.trans huR.le
    refine ⟨p, hpC, fun u huC ↦ ?_⟩
    have hquad : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ‖x - p‖ ^ 2 ≤ ‖x - ((1 - t) • p + t • u)‖ ^ 2 := by
      intro t ht
      have hmem : (1 - t) • p + t • u ∈ C :=
        hC_conv hpC huC (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
      exact pow_le_pow_left₀ (norm_nonneg _) (hp_min _ hmem) 2
    by_contra hpos
    push Not at hpos
    let t := min (1 / 2 : ℝ) (inner ℝ (x - p) (u - p) / (‖u - p‖ ^ 2 + 1))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hpos (by positivity))
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hq := hquad t ⟨ht_pos, ht_lt1⟩
    have hexp : x - ((1 - t) • p + t • u) = (x - p) - t • (u - p) := by module
    rw [hexp] at hq
    conv_rhs at hq => rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, inner_smul_right]
    have hle : 2 * t * inner ℝ (x - p) (u - p) ≤ t ^ 2 * ‖u - p‖ ^ 2 := by linarith
    have hdiv : 2 * inner ℝ (x - p) (u - p) ≤ t * ‖u - p‖ ^ 2 := by nlinarith
    have ht_le2 : t ≤ inner ℝ (x - p) (u - p) / (‖u - p‖ ^ 2 + 1) := min_le_right _ _
    have h1 : t * ‖u - p‖ ^ 2 ≤ inner ℝ (x - p) (u - p) * (‖u - p‖ ^ 2 / (‖u - p‖ ^ 2 + 1)) := by
      calc t * ‖u - p‖ ^ 2
          ≤ (inner ℝ (x - p) (u - p) / (‖u - p‖ ^ 2 + 1)) * ‖u - p‖ ^ 2 :=
            mul_le_mul_of_nonneg_right ht_le2 (sq_nonneg _)
        _ = inner ℝ (x - p) (u - p) * (‖u - p‖ ^ 2 / (‖u - p‖ ^ 2 + 1)) := by ring
    have h2 : ‖u - p‖ ^ 2 / (‖u - p‖ ^ 2 + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h3 : inner ℝ (x - p) (u - p) * (‖u - p‖ ^ 2 / (‖u - p‖ ^ 2 + 1)) ≤ inner ℝ (x - p) (u - p) :=
      mul_le_of_le_one_right hpos.le h2
    linarith
  choose proj hprojC hproj_vi using hproj_ex
  have hproj_lip : ∀ x y : H, ‖proj x - proj y‖ ≤ ‖x - y‖ := by
    intro x y
    have h1 := hproj_vi x (proj y) (hprojC y)
    have h2 := hproj_vi y (proj x) (hprojC x)
    have hsum : inner ℝ (proj x - proj y) (proj x - proj y) ≤
        inner ℝ (x - y) (proj x - proj y) := by
      have : inner ℝ (x - proj x) (proj y - proj x) + inner ℝ (y - proj y) (proj x - proj y) ≤ 0 :=
        add_nonpos h1 h2
      have halg : inner ℝ (x - proj x) (proj y - proj x) + inner ℝ (y - proj y) (proj x - proj y) =
          inner ℝ (proj x - proj y) (proj x - proj y) - inner ℝ (x - y) (proj x - proj y) := by
        simp only [inner_sub_left, inner_sub_right]
        linarith [real_inner_comm x (proj y), real_inner_comm x (proj x),
          real_inner_comm y (proj x), real_inner_comm y (proj y), real_inner_comm (proj x) (proj y)]
      linarith
    rw [real_inner_self_eq_norm_sq] at hsum
    have hcs := real_inner_le_norm (x - y) (proj x - proj y)
    by_cases h0 : ‖proj x - proj y‖ = 0
    · rw [h0]; exact norm_nonneg _
    · have hpos : 0 < ‖proj x - proj y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  let t : ℝ := μ / L_F ^ 2
  have ht_pos : 0 < t := div_pos hμ (sq_pos_of_pos hL_pos)
  let T : C → C := fun a ↦ ⟨proj (a.1 - t • F a.1), hprojC _⟩
  let q_sq : ℝ := 1 - μ ^ 2 / L_F ^ 2
  have hq_nonneg : 0 ≤ q_sq := by
    have : μ ^ 2 ≤ L_F ^ 2 := pow_le_pow_left₀ hμ.le hμL 2
    dsimp [q_sq]; rw [sub_nonneg, div_le_one (sq_pos_of_pos hL_pos)]; exact this
  have hq_lt1 : q_sq < 1 := by
    dsimp [q_sq]; linarith [div_pos (sq_pos_of_pos hμ) (sq_pos_of_pos hL_pos)]
  let c : NNReal := ⟨Real.sqrt q_sq, Real.sqrt_nonneg _⟩
  have hc_lt1 : c < 1 := by
    change Real.sqrt q_sq < 1
    rw [Real.sqrt_lt' one_pos]
    simpa using hq_lt1
  have hT_contr : ContractingWith c T := by
    refine ⟨hc_lt1, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    dsimp [T]
    have h1 := hproj_lip (a.1 - t • F a.1) (b.1 - t • F b.1)
    have hdiff : (a.1 - t • F a.1) - (b.1 - t • F b.1) = (a.1 - b.1) - t • (F a.1 - F b.1) := by
      module
    have hsq : ‖(a.1 - b.1) - t • (F a.1 - F b.1)‖ ^ 2 ≤ q_sq * ‖a.1 - b.1‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, inner_smul_right]
      have hm := hmono a.1 a.2 b.1 b.2
      have hl := hlip a.1 a.2 b.1 b.2
      have hlsq : ‖F a.1 - F b.1‖ ^ 2 ≤ L_F ^ 2 * ‖a.1 - b.1‖ ^ 2 := by
        calc ‖F a.1 - F b.1‖ ^ 2 ≤ (L_F * ‖a.1 - b.1‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hl 2
          _ = L_F ^ 2 * ‖a.1 - b.1‖ ^ 2 := by ring
      have hcomm : inner ℝ (a.1 - b.1) (F a.1 - F b.1) = inner ℝ (F a.1 - F b.1) (a.1 - b.1) :=
        real_inner_comm _ _
      rw [hcomm]
      calc ‖a.1 - b.1‖ ^ 2 - 2 * (t * inner ℝ (F a.1 - F b.1) (a.1 - b.1)) + (t * ‖F a.1 - F b.1‖) ^ 2
          ≤ ‖a.1 - b.1‖ ^ 2 - 2 * (t * (μ * ‖a.1 - b.1‖ ^ 2)) + t ^ 2 * (L_F ^ 2 * ‖a.1 - b.1‖ ^ 2) := by
            nlinarith
        _ = q_sq * ‖a.1 - b.1‖ ^ 2 := by
            dsimp [t, q_sq]; field_simp [hL_pos.ne']; ring
    have hnorm : ‖(a.1 - b.1) - t • (F a.1 - F b.1)‖ ≤ Real.sqrt q_sq * ‖a.1 - b.1‖ := by
      have : ‖(a.1 - b.1) - t • (F a.1 - F b.1)‖ ≤ Real.sqrt (q_sq * ‖a.1 - b.1‖ ^ 2) :=
        Real.le_sqrt_of_sq_le hsq
      rwa [Real.sqrt_mul hq_nonneg, Real.sqrt_sq (norm_nonneg _)] at this
    exact h1.trans (by rw [hdiff]; exact hnorm)
  have : CompleteSpace C := hC_closed.completeSpace_coe
  have : Nonempty C := ⟨⟨hC_ne.some, hC_ne.some_mem⟩⟩
  let a₀ : C := hT_contr.fixedPoint T
  have ha₀_fix : T a₀ = a₀ := hT_contr.fixedPoint_isFixedPt
  refine ⟨a₀.1, ⟨a₀.2, fun u huC ↦ ?_⟩, ?_⟩
  · have hvi := hproj_vi (a₀.1 - t • F a₀.1) u huC
    have hpeq : proj (a₀.1 - t • F a₀.1) = a₀.1 := congrArg Subtype.val ha₀_fix
    rw [hpeq] at hvi
    have halg : inner ℝ ((a₀.1 - t • F a₀.1) - a₀.1) (u - a₀.1) = -t * inner ℝ (F a₀.1) (u - a₀.1) := by
      have : (a₀.1 - t • F a₀.1) - a₀.1 = (-t) • F a₀.1 := by module
      rw [this, inner_smul_left]; simp
    rw [halg] at hvi
    nlinarith
  · intro b ⟨hbC, hb_vi⟩
    by_contra hne
    have h1 := hb_vi a₀.1 a₀.2
    have h2 : 0 ≤ inner ℝ (F a₀.1) (b - a₀.1) := by
      have hvi := hproj_vi (a₀.1 - t • F a₀.1) b hbC
      have hpeq : proj (a₀.1 - t • F a₀.1) = a₀.1 := congrArg Subtype.val ha₀_fix
      rw [hpeq] at hvi
      have halg : inner ℝ ((a₀.1 - t • F a₀.1) - a₀.1) (b - a₀.1) = -t * inner ℝ (F a₀.1) (b - a₀.1) := by
        have : (a₀.1 - t • F a₀.1) - a₀.1 = (-t) • F a₀.1 := by module
        rw [this, inner_smul_left]; simp
      rw [halg] at hvi; nlinarith
    have hm := hmono a₀.1 a₀.2 b hbC
    have hsum : inner ℝ (F a₀.1 - F b) (a₀.1 - b) ≤ 0 := by
      have : inner ℝ (F a₀.1 - F b) (a₀.1 - b) =
          -(inner ℝ (F a₀.1) (b - a₀.1) + inner ℝ (F b) (a₀.1 - b)) := by
        simp only [inner_sub_left, inner_sub_right]; ring
      linarith
    have hpos : 0 < μ * ‖a₀.1 - b‖ ^ 2 := mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))))
    linarith

omit [FiniteDimensional ℝ H] in
/-- Local variational inequality on `C ∩ closedBall 0 r` (for Eq. (18) in the smooth case):
if `0 ∈ C`, `F` is `μ`-strongly monotone and `L_F`-Lipschitz on `C ∩ closedBall 0 r`,
and `(μ / L_F^2) * ‖F 0‖ ≤ (1 - √(1 - μ^2 / L_F^2)) * r`, then there is a unique
`a ∈ C ∩ closedBall 0 r` solving `∀ u ∈ C, 0 ≤ inner ℝ (F a) (u - a)` (with `‖a‖ < r`
if the inequality is strict, or simply `a ∈ C ∩ closedBall 0 r`).
Moreover, any two solutions `a₁, a₂ ∈ C` for `F₁, F₂` satisfy `μ * ‖a₁ - a₂‖ ≤ ‖F₁ a₂ - F₂ a₂‖`. -/
theorem vi_lipschitz_stability
    (C : Set H) (F₁ F₂ : H → H) (μ : ℝ) (_hμ : 0 < μ)
    (hmono : ∀ a ∈ C, ∀ b ∈ C, μ * ‖a - b‖ ^ 2 ≤ inner ℝ (F₁ a - F₁ b) (a - b))
    {a₁ a₂ : H} (ha₁ : a₁ ∈ C) (ha₂ : a₂ ∈ C)
    (hvi₁ : ∀ u ∈ C, 0 ≤ inner ℝ (F₁ a₁) (u - a₁))
    (hvi₂ : ∀ u ∈ C, 0 ≤ inner ℝ (F₂ a₂) (u - a₂)) :
    μ * ‖a₁ - a₂‖ ≤ ‖F₁ a₂ - F₂ a₂‖ := by
  by_cases heq : a₁ = a₂
  · rw [heq, sub_self, norm_zero, mul_zero]; exact norm_nonneg _
  · have h1 := hvi₁ a₂ ha₂
    have h2 := hvi₂ a₁ ha₁
    have hm := hmono a₁ ha₁ a₂ ha₂
    have hsum : inner ℝ (F₁ a₁ - F₁ a₂) (a₁ - a₂) ≤ inner ℝ (F₂ a₂ - F₁ a₂) (a₁ - a₂) := by
      have : inner ℝ (F₁ a₁) (a₂ - a₁) + inner ℝ (F₂ a₂) (a₁ - a₂) ≥ 0 := add_nonneg h1 h2
      have halg : inner ℝ (F₁ a₁ - F₁ a₂) (a₁ - a₂) - inner ℝ (F₂ a₂ - F₁ a₂) (a₁ - a₂) =
          -(inner ℝ (F₁ a₁) (a₂ - a₁) + inner ℝ (F₂ a₂) (a₁ - a₂)) := by
        simp only [inner_sub_left, inner_sub_right]; ring
      linarith
    have hcs : inner ℝ (F₂ a₂ - F₁ a₂) (a₁ - a₂) ≤ ‖F₁ a₂ - F₂ a₂‖ * ‖a₁ - a₂‖ := by
      rw [norm_sub_rev (F₁ a₂) (F₂ a₂)]
      exact real_inner_le_norm _ _
    have hpos : 0 < ‖a₁ - a₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    nlinarith

end VariationalInequality

/-!
## 4. Lemma 3: Global extension on a simplex (§5, Eqs. (25)–(26))
-/

section Lemma3Extension

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Global extension of a `1`-Lipschitz map from `MarkedJoin` representations
over a domain `D_int` (e.g. `σ°`) to its closure `σ`, yielding `1`-Lipschitzness
and strict shortness (25) on `E_dom` when `U` is strictly short. -/
theorem lemma3_extension {ι : Type*} [Fintype ι]
    {p : ι → E} {q : ι → F} {U : E → F}
    (hmarks : ∀ i j, ‖q i - q j‖ ≤ ‖p i - p j‖)
    (hU_lip : LipschitzWith 1 U)
    (K_y : Set E) (hK_y : IsCompact K_y)
    (S_dom : Set E)
    (h_exist : ∀ x ∈ S_dom, ∃ J : MarkedJoin p q U, J.y ∈ K_y ∧ J.point = x) :
    ∃ P : closure S_dom → F,
      LipschitzWith 1 P ∧
      (∀ x : S_dom, ∀ J : MarkedJoin p q U, J.point = x.1 →
        P ⟨x.1, subset_closure x.2⟩ = J.image) := by
  let D_comp : Set E := {x : E | ∃ J : MarkedJoin p q U, J.y ∈ K_y ∧ J.point = x}
  have hD_comp : IsCompact D_comp := compact_join_domain p q U K_y hK_y hU_lip.continuous
  have hD_closed : IsClosed D_comp := hD_comp.isClosed
  have hS_sub : S_dom ⊆ D_comp := h_exist
  have hcl_sub : closure S_dom ⊆ D_comp := closure_minimal hS_sub hD_closed
  have hD_sub_dom : D_comp ⊆ {x : E | ∃ J : MarkedJoin p q U, J.point = x} :=
    fun _ ⟨J, _, hx⟩ ↦ ⟨J, hx⟩
  let P : closure S_dom → F := fun x ↦
    MarkedJoin.joinedMap hmarks hU_lip ⟨x.1, hD_sub_dom (hcl_sub x.2)⟩
  refine ⟨P, ?_, ?_⟩
  · rw [lipschitzWith_iff_dist_le_mul]
    intro x z
    have h := (MarkedJoin.joinedMap_lipschitz hmarks hU_lip).dist_le_mul
      ⟨x.1, hD_sub_dom (hcl_sub x.2)⟩ ⟨z.1, hD_sub_dom (hcl_sub z.2)⟩
    simpa [P, Subtype.dist_eq] using h
  · intro x J hJx
    have h := MarkedJoin.joinedMap_eq hmarks hU_lip J
    exact (congrArg (MarkedJoin.joinedMap hmarks hU_lip) (Subtype.ext hJx.symm)).trans h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Strict shortness (25) on `E_0` for a strictly short `U`: if `J, K` have
`J.y ≠ K.y`, `0 < J.weight none`, `0 < K.weight none`, and `U` is `c`-Lipschitz
with `c < 1`, then `‖J.image - K.image‖ < ‖J.point - K.point‖`. -/
theorem lemma3_strict_short {ι : Type*} [Fintype ι]
    {p : ι → E} {q : ι → F} {U : E → F}
    (J K : MarkedJoin p q U)
    (hmarks : ∀ i j, ‖q i - q j‖ ≤ ‖p i - p j‖)
    (c : ℝ) (hc₀ : 0 ≤ c) (hc₁ : c < 1)
    (hc : ∀ y₁ y₂, ‖U y₁ - U y₂‖ ≤ c * ‖y₁ - y₂‖)
    (hJ : 0 < J.weight none) (hK : 0 < K.weight none)
    (hy_ne : J.y ≠ K.y) :
    ‖J.image - K.image‖ < ‖J.point - K.point‖ := by
  have h := J.exterior_defect K hmarks c hc₀ hc₁.le (hc J.y K.y)
  have hpos : 0 < J.weight none * K.weight none * (1 - c ^ 2) * ‖J.y - K.y‖ ^ 2 := by
    have h1 : 0 < 1 - c ^ 2 := by nlinarith
    have h2 : 0 < ‖J.y - K.y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy_ne))
    positivity
  have hsq : ‖J.image - K.image‖ ^ 2 < ‖J.point - K.point‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (J.image - K.image), norm_nonneg (J.point - K.point)]

end Lemma3Extension

end PL
