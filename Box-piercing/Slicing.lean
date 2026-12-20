module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

@[expose] public section
namespace BoxPiercing

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- Pairwise disjoint boxes have a separating coordinate. -/
def Separated (lo hi : V → Fin d → ℝ) (a b : V) : Prop :=
  ∃ i, hi a i < lo b i ∨ hi b i < lo a i

def PackingBound (lo hi : V → Fin d → ℝ) (s : Finset V) (k : ℕ) : Prop :=
  ∀ t ⊆ s, (↑t : Set V).Pairwise (Separated lo hi) → t.card < k

def Pierces (lo hi : V → Fin d → ℝ) (s : Finset V)
    (P : Finset (Fin d → ℝ)) : Prop :=
  ∀ a ∈ s, ∃ x ∈ P, lo a ≤ x ∧ x ≤ hi a

theorem separated_symm (lo hi : V → Fin d → ℝ) {a b : V}
    (h : Separated lo hi a b) : Separated lo hi b a := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,hi.symm⟩

theorem packingBound_mono {lo hi : V → Fin d → ℝ} {s t : Finset V}
    {k : ℕ} (h : PackingBound lo hi s k) (ht : t ⊆ s) : PackingBound lo hi t k :=
  fun u hu hp => h u (hu.trans ht) hp

/-- A pairwise intersecting finite family of nonempty boxes has a common point. -/
theorem pierce_one (lo hi : V → Fin d → ℝ) (s : Finset V)
    (hbox : ∀ a, lo a ≤ hi a) (hpack : PackingBound lo hi s 2) :
    ∃ x : Fin d → ℝ, ∀ a ∈ s, lo a ≤ x ∧ x ≤ hi a := by
  classical
  by_cases hs : s.Nonempty
  · let x : Fin d → ℝ := fun i => (s.image (fun a => lo a i)).max' (hs.image _)
    have hle : ∀ a ∈ s, ∀ b ∈ s, ∀ i, lo a i ≤ hi b i := by
      intro a ha b hb i
      by_contra! h
      have hab : a ≠ b := by
        intro e
        subst b
        exact (not_lt_of_ge (hbox a i)) h
      have hp : (↑({a,b} : Finset V) : Set V).Pairwise (Separated lo hi) := by
        intro u hu v hv huv
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · contradiction
        · exact ⟨i, Or.inr h⟩
        · exact ⟨i, Or.inl h⟩
        · contradiction
      have hn := hpack {a,b} (by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption) hp
      simp [hab] at hn
    refine ⟨x, ?_⟩
    intro a ha
    exact ⟨fun i => Finset.le_max' (s.image (fun b => lo b i)) (lo a i) (Finset.mem_image_of_mem (fun b => lo b i) ha),
      fun i => Finset.max'_le _ _ _ (by
        intro y hy
        obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
        exact hle b hb a ha i)⟩
  · exact ⟨0, by simp [Finset.not_nonempty_iff_eq_empty.mp hs]⟩

/-- Balanced cut of a family whose packing size is strictly less than 2r.
The alternative says that its packing size is already strictly less than r. -/
theorem balanced_cut (lo hi : V → Fin (d+1) → ℝ) (s : Finset V) (r : ℕ)
    (hr : 0 < r) (hbox : ∀ a, lo a ≤ hi a)
    (hpack : PackingBound lo hi s (2*r)) :
    PackingBound lo hi s r ∨
      ∃ x : ℝ, PackingBound lo hi (s.filter (fun a => hi a 0 < x)) r ∧
        PackingBound lo hi (s.filter (fun a => x < lo a 0)) r := by
  classical
  let K := (s.powersetCard r).filter (fun t : Finset V => (↑t : Set V).Pairwise (Separated lo hi))
  by_cases hK : K.Nonempty
  · have htn (t : Finset V) (ht : t ∈ K) : t.Nonempty := by
      have hc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
      exact Finset.card_pos.mp (by omega)
    let level (t : Finset V) : ℝ :=
      if h : t.Nonempty then (t.image (fun a => hi a 0)).max' (h.image _) else 0
    let E := K.image level
    let x := E.min' (hK.image _)
    have hx : x ∈ E := Finset.min'_mem _ _
    obtain ⟨A,hA,hAx⟩ := Finset.mem_image.mp hx
    have hAcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
    have hAsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).1
    have hApair := (Finset.mem_filter.mp hA).2
    have hlevel (t : Finset V) (ht : t ∈ K) (a : V) (ha : a ∈ t) :
        hi a 0 ≤ level t := by
      unfold level
      rw [dif_pos (htn t ht)]
      exact Finset.le_max' (t.image (fun b => hi b 0)) (hi a 0) (Finset.mem_image_of_mem (fun b => hi b 0) ha)
    right
    refine ⟨x, ?_, ?_⟩
    · intro t ht hpair
      by_contra! hb
      obtain ⟨B,hBt,hBc⟩ := Finset.exists_subset_card_eq hb
      have hBK : B ∈ K := Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hBt.trans (ht.trans (Finset.filter_subset _ _)),hBc⟩,
          fun a ha b hb hne => hpair (hBt ha) (hBt hb) hne⟩
      have hBlevel : level B < x := by
        unfold level
        rw [dif_pos (htn B hBK)]
        have hm := Finset.max'_mem (B.image (fun a => hi a 0)) ((htn B hBK).image _)
        obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hm
        rw [← he]
        exact (Finset.mem_filter.mp (ht (hBt ha))).2
      exact (not_lt_of_ge (Finset.min'_le E _ (Finset.mem_image_of_mem _ hBK))) hBlevel
    · intro t ht hpair
      have hcross : ∀ a ∈ A, ∀ b ∈ t, hi a 0 < lo b 0 := by
        intro a ha b hb
        have H := hlevel A hA a ha
        rw [hAx] at H
        exact H.trans_lt (Finset.mem_filter.mp (ht hb)).2
      have hdis : Disjoint A t := by
        rw [Finset.disjoint_left]
        intro a ha hb
        exact (not_lt_of_ge (hbox a 0)) (hcross a ha a hb)
      have hp : (↑(A ∪ t) : Set V).Pairwise (Separated lo hi) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_union] at ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact hApair ha hb hab
        · exact ⟨0,Or.inl (hcross a ha b hb)⟩
        · exact ⟨0,Or.inr (hcross b hb a ha)⟩
        · exact hpair ha hb hab
      have hh := hpack (A ∪ t) (Finset.union_subset hAsub (ht.trans (Finset.filter_subset _ _))) hp
      rw [Finset.card_union_of_disjoint hdis, hAcard] at hh
      omega
  · left
    intro t ht hpair
    by_contra! hb
    obtain ⟨B,hBt,hBc⟩ := Finset.exists_subset_card_eq hb
    exact hK ⟨B, Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hBt.trans ht,hBc⟩,
        fun a ha b hb hne => hpair (hBt ha) (hBt hb) hne⟩⟩

/-- Polynomial upper bound for indexed nonempty boxes when every packing
has size less than 2^(r+1). -/
theorem upper_bound_indexed (r d : ℕ) (lo hi : V → Fin d → ℝ)
    (s : Finset V) (hbox : ∀ a, lo a ≤ hi a)
    (hp : PackingBound lo hi s (2^(r+1))) :
    ∃ P : Finset (Fin d → ℝ), Pierces lo hi s P ∧
      P.card ≤ 2^r * (d+1)^r := by
  classical
  induction r generalizing d s with
  | zero =>
    obtain ⟨x,hx⟩ := pierce_one lo hi s hbox (by simpa using hp)
    exact ⟨{x}, fun a ha => ⟨x,Finset.mem_singleton_self _,hx a ha⟩, by simp⟩
  | succ r ihr =>
    induction d generalizing s with
    | zero =>
      refine ⟨{0}, fun a ha => ⟨0,Finset.mem_singleton_self _,?_,?_⟩, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
      · simp only [Finset.card_singleton, Nat.zero_add, one_pow, Nat.mul_one]
        exact Nat.one_le_pow _ _ (by decide)
    | succ d ihd =>
      have hrec : 2^(r+1) * (d+1)^(r+1) + 2*(2^r*(d+2)^r) ≤
          2^(r+1)*(d+2)^(r+1) := by
        have H : (d+1)^r ≤ (d+2)^r := Nat.pow_le_pow_left (by omega) _
        calc
          _ ≤ 2^(r+1)*((d+1)*(d+2)^r) + 2*(2^r*(d+2)^r) := by
            rw [pow_succ' (d+1)]
            gcongr
          _ = _ := by rw [pow_succ' (d+2), pow_succ' 2]; ring
      rcases balanced_cut lo hi s (2^(r+1)) (Nat.pow_pos (by decide))
        hbox (by simpa [pow_succ' 2] using hp) with hsmall | ⟨x,hL,hR⟩
      · obtain ⟨P,hP,hC⟩ := ihr _ _ _ s hbox hsmall
        change P.card ≤ 2^r*(d+2)^r at hC
        refine ⟨P,hP,hC.trans ?_⟩
        change 2^r*(d+2)^r ≤ 2^(r+1)*(d+2)^(r+1)
        calc
          _ ≤ 2*(2^r*(d+2)^r) := by omega
          _ ≤ _ := by omega
      · let L := s.filter (fun a => hi a 0 < x)
        let R := s.filter (fun a => x < lo a 0)
        let M := s.filter (fun a => lo a 0 ≤ x ∧ x ≤ hi a 0)
        obtain ⟨PL,hPL,hcL⟩ := ihr _ lo hi L hbox hL
        obtain ⟨PR,hPR,hcR⟩ := ihr _ lo hi R hbox hR
        let lo' : V → Fin d → ℝ := fun a i => lo a i.succ
        let hi' : V → Fin d → ℝ := fun a i => hi a i.succ
        have hmid : PackingBound lo' hi' M (2^(r+1+1)) := by
          intro t ht hpair
          apply hp t (ht.trans (Finset.filter_subset _ _))
          intro a ha b hb hab
          obtain ⟨i,h⟩ := hpair ha hb hab
          exact ⟨i.succ,h⟩
        obtain ⟨PM,hPM,hcM⟩ := ihd lo' hi' M (fun a i => hbox a i.succ) hmid
        let lift : Finset (Fin (d+1) → ℝ) := PM.image (fun y => @Fin.cons d (fun _ => ℝ) x y)
        refine ⟨PL ∪ PR ∪ lift, ?_, ?_⟩
        · intro a ha
          by_cases hl : hi a 0 < x
          · obtain ⟨y,hy,h⟩ := hPL a (Finset.mem_filter.mpr ⟨ha,hl⟩)
            exact ⟨y,Finset.mem_union_left _ (Finset.mem_union_left _ hy),h⟩
          by_cases hr : x < lo a 0
          · obtain ⟨y,hy,h⟩ := hPR a (Finset.mem_filter.mpr ⟨ha,hr⟩)
            exact ⟨y,Finset.mem_union_left _ (Finset.mem_union_right _ hy),h⟩
          have hm : a ∈ M := Finset.mem_filter.mpr ⟨ha,le_of_not_gt hr,le_of_not_gt hl⟩
          obtain ⟨y,hy,hylo,hyhi⟩ := hPM a hm
          refine ⟨@Fin.cons d (fun _ => ℝ) x y,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy),?_,?_⟩
          · intro i
            refine Fin.cases ?_ (fun j => ?_) i
            · simpa using le_of_not_gt hr
            · simpa using hylo j
          · intro i
            refine Fin.cases ?_ (fun j => ?_) i
            · simpa using le_of_not_gt hl
            · simpa using hyhi j
        · have H : (PL ∪ PR ∪ lift).card ≤ PL.card + PR.card + PM.card :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le)
          change PL.card ≤ 2^r*(d+2)^r at hcL
          change PR.card ≤ 2^r*(d+2)^r at hcR
          change _ ≤ 2^(r+1)*(d+2)^(r+1)
          exact H.trans (by omega)

/-- Upper bound for the finite set families used in Challenge.lean. -/
theorem upper_bound_boxes (k d : ℕ) (hk : 1 ≤ k)
    (F : Set (Set (Fin d → ℝ))) (hf : F.Finite)
    (hbox : ∀ B ∈ F, ∃ a b : Fin d → ℝ, a ≤ b ∧ B = Set.Icc a b)
    (hpack : ∀ G : Set (Set (Fin d → ℝ)), G ⊆ F → G.Pairwise Disjoint → G.ncard ≤ k) :
    ∃ P : Finset (Fin d → ℝ), (∀ B ∈ F, ∃ x ∈ P, x ∈ B) ∧
      P.card ≤ 2^(Nat.log2 k) * (d+1)^(Nat.log2 k) := by
  classical
  have H (B : Set (Fin d → ℝ)) : ∃ a b : Fin d → ℝ, a ≤ b ∧
      (B ∈ F → B = Set.Icc a b) := by
    by_cases h : B ∈ F
    · obtain ⟨a,b,hab,he⟩ := hbox B h
      exact ⟨a,b,hab,fun _ => he⟩
    · exact ⟨0,0,le_rfl,fun hb => (h hb).elim⟩
  choose lo hi hle he using H
  let s := hf.toFinset
  have hp : PackingBound lo hi s (2^(Nat.log2 k+1)) := by
    intro t ht hpair
    have hsub : (↑t : Set (Set (Fin d → ℝ))) ⊆ F := by
      intro B hB
      exact hf.mem_toFinset.mp (ht hB)
    have hdis : (↑t : Set (Set (Fin d → ℝ))).Pairwise Disjoint := by
      intro A hA B hB hAB
      obtain ⟨i,hi'⟩ := hpair hA hB hAB
      rw [he A (hsub hA), he B (hsub hB), Set.disjoint_left]
      intro x hx hy
      rcases hi' with h | h
      · exact (not_lt_of_ge ((hy.1 i).trans (hx.2 i))) h
      · exact (not_lt_of_ge ((hx.1 i).trans (hy.2 i))) h
    have ht' := hpack (↑t) hsub hdis
    rw [Set.ncard_coe_finset] at ht'
    exact ht'.trans_lt ((Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _))
  obtain ⟨P,hP,hc⟩ := upper_bound_indexed (Nat.log2 k) d lo hi s hle hp
  refine ⟨P,?_,hc⟩
  intro B hB
  obtain ⟨x,hx,hlo,hhi⟩ := hP B (hf.mem_toFinset.mpr hB)
  exact ⟨x,hx,by rw [he B hB]; exact ⟨hlo,hhi⟩⟩

/-- For fixed k and positive ε, the upper bound in Challenge.lean
holds in all sufficiently large dimensions. -/
theorem piercing_boxes_upper (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    let r : ℝ := Nat.log2 k
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
      let X := Fin d → ℝ
      let admissible (F : Set (Set X)) :=
        F.Finite ∧
        (∀ B ∈ F, ∃ a b : X, a ≤ b ∧ B = Set.Icc a b) ∧
        (∀ G : Set (Set X), G ⊆ F → G.Pairwise Disjoint → G.ncard ≤ k)
      let pierces (P : Finset X) (F : Set (Set X)) :=
        ∀ B ∈ F, ∃ x ∈ P, x ∈ B
      ∀ F, admissible F → ∃ P, pierces P F ∧ (P.card : ℝ) ≤ (d : ℝ) ^ (r + ε) := by
  classical
  let r := Nat.log2 k
  obtain ⟨D,hD⟩ := exists_nat_ge (((4:ℝ)^r) ^ (ε⁻¹))
  refine ⟨max 1 D, ?_⟩
  intro d hd
  dsimp only
  intro F hF
  have hd1 : 1 ≤ d := (le_max_left _ _).trans hd
  have hdD : D ≤ d := (le_max_right _ _).trans hd
  obtain ⟨P,hP,hc⟩ := upper_bound_boxes k d hk F hF.1 hF.2.1 hF.2.2
  refine ⟨P,hP,?_⟩
  have hx : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hεpow : (4:ℝ)^r ≤ (d:ℝ)^ε := by
    have H : ((4:ℝ)^r) ^ (ε⁻¹) ≤ (d:ℝ) := hD.trans (by exact_mod_cast hdD)
    have H' := Real.rpow_le_rpow (by positivity) H hε.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hε.ne', Real.rpow_one] at H'
    exact H'
  calc
    (P.card : ℝ) ≤ (2:ℝ)^r * ((d:ℝ)+1)^r := by exact_mod_cast hc
    _ ≤ (2:ℝ)^r * (2*(d:ℝ))^r := by
      gcongr
      have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd1
      linarith
    _ = (4:ℝ)^r * (d:ℝ)^r := by rw [mul_pow, ← mul_assoc, ← mul_pow]; norm_num
    _ ≤ (d:ℝ)^ε * (d:ℝ)^r := by gcongr
    _ = (d:ℝ)^((r:ℝ)+ε) := by rw [mul_comm, ← Real.rpow_natCast (d:ℝ) r, ← Real.rpow_add hx]

/-- The lower estimate when the requested exponent is nonpositive.
A single box suffices, in every positive dimension. -/
theorem piercing_boxes_lower_nonpos (k d : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (ε : ℝ) (hε : (Nat.log2 k : ℝ) ≤ ε) :
    let X := Fin d → ℝ
    ∃ F : Set (Set X),
      (F.Finite ∧
        (∀ B ∈ F, ∃ a b : X, a ≤ b ∧ B = Set.Icc a b) ∧
        (∀ G : Set (Set X), G ⊆ F → G.Pairwise Disjoint → G.ncard ≤ k)) ∧
      (∀ P : Finset X, (∀ B ∈ F, ∃ x ∈ P, x ∈ B) →
        (d : ℝ) ^ ((Nat.log2 k : ℝ) - ε) ≤ (P.card : ℝ)) := by
  classical
  dsimp only
  let B : Set (Fin d → ℝ) := Set.Icc 0 0
  refine ⟨{B}, ⟨Set.finite_singleton _, ?_, ?_⟩, ?_⟩
  · intro A hA
    have h : A = B := hA
    exact ⟨0,0,le_rfl,h⟩
  · intro G hG _
    have h := Set.ncard_le_ncard hG (Set.finite_singleton B)
    exact (by simpa using h : G.ncard ≤ 1).trans hk
  · intro P hP
    obtain ⟨x,hx,_⟩ := hP B (Set.mem_singleton _)
    have hcard : 1 ≤ P.card := Finset.card_pos.mpr ⟨x,hx⟩
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    calc
      _ ≤ (d : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hd' (sub_nonpos.mpr hε)
      _ = 1 := Real.rpow_zero _
      _ ≤ _ := by exact_mod_cast hcard

end BoxPiercing
