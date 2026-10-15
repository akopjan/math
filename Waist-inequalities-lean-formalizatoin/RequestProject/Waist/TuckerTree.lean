module

public import Mathlib

/-!
# A Tucker-type lemma for the cube with block-wise boundary symmetries

Let `C` be a finite set of coordinates, partitioned into blocks `blk : C → β`.  For every block
`b` we are given a signed permutation `act b` of `ℤ^C` (an involution) which negates the
coordinates of the block `b` and permutes/negates the others.  Consider the grid cube
`{-M, …, M}^C` and a labelling `l` of its points by signed coordinates `(c, ±)`, which is
compatible with the symmetries on the boundary: if some coordinate of `x` in the block `b` equals
`±M`, then `l (act b x) = lact b (l x)`.

**Theorem** (`exists_complementary`): some two grid points at `ℓ^∞`-distance `≤ 1` carry
complementary labels `(c, +)` and `(c, -)`.

The proof is a Freund–Todd style path-following argument, phrased as a parity count: we build a
fixed-point free involution on the finite set of "half-edges" (a cell of a Kuhn triangulation of
an orthant, together with an exit), while counting exits cell by cell shows that the number of
half-edges is odd unless a complementary pair exists.
-/

@[expose] public section

namespace Waist.Tucker

open Finset

/-! ### Adjacent transpositions in lists -/

/-- Swap the entries at positions `i` and `i + 1`. -/
def swapAdj {α : Type*} : List α → ℕ → List α
  | a :: b :: l, 0 => b :: a :: l
  | a :: l, i + 1 => a :: swapAdj l i
  | l, _ => l

theorem swapAdj_perm {α : Type*} : ∀ (l : List α) (i : ℕ), (swapAdj l i).Perm l
  | [], _ => by simp [swapAdj]
  | [a], 0 => by simp [swapAdj]
  | a :: b :: l, 0 => List.Perm.swap _ _ _
  | a :: l, i + 1 => by simp only [swapAdj]; exact (swapAdj_perm l i).cons a

theorem length_swapAdj {α : Type*} (l : List α) (i : ℕ) : (swapAdj l i).length = l.length :=
  (swapAdj_perm l i).length_eq

theorem mem_take_swapAdj {α : Type*} [DecidableEq α] :
    ∀ (l : List α) (i j : ℕ), j ≠ i + 1 → ∀ x, x ∈ (swapAdj l i).take j ↔ x ∈ l.take j
  | [], _, _, _, _ => by simp [swapAdj]
  | [a], 0, _, _, _ => by simp [swapAdj]
  | a :: b :: l, 0, j, hj, x => by
    simp only [swapAdj]
    rcases j with _ | _ | j
    · simp
    · omega
    · simp only [List.take_succ_cons, List.mem_cons]; tauto
  | a :: l, i + 1, j, hj, x => by
    simp only [swapAdj]
    rcases j with _ | j
    · simp
    · simp only [List.take_succ_cons, List.mem_cons]
      rw [mem_take_swapAdj l i j (by omega) x]

theorem swapAdj_ne {α : Type*} :
    ∀ (l : List α) (i : ℕ), l.Nodup → i + 1 < l.length → swapAdj l i ≠ l
  | [], _, _, h => by simp at h
  | [a], 0, _, h => by simp at h
  | a :: b :: l, 0, hnd, _ => by
    simp only [swapAdj, ne_eq, List.cons.injEq, not_and]
    intro h; simp [h] at hnd
  | a :: l, i + 1, hnd, h => by
    simp only [swapAdj, ne_eq, List.cons.injEq, true_and]
    exact swapAdj_ne l i (List.nodup_cons.1 hnd).2 (by simpa using h)

theorem swapAdj_swapAdj {α : Type*} : ∀ (l : List α) (i : ℕ), swapAdj (swapAdj l i) i = l
  | [], _ => by simp [swapAdj]
  | [a], 0 => by simp [swapAdj]
  | a :: b :: l, 0 => by simp [swapAdj]
  | a :: l, i + 1 => by simp [swapAdj, swapAdj_swapAdj l i]

/-! ### Signed permutations of coordinates -/

/-- Block-wise signed permutation data. -/
structure Flips (C β : Type*) where
  blk : C → β
  p : β → C → C
  ε : β → C → ℤ
  p_p : ∀ b c, p b (p b c) = c
  ε_pm : ∀ b c, ε b c = 1 ∨ ε b c = -1
  ε_p : ∀ b c, ε b (p b c) = ε b c
  p_self : ∀ c, p (blk c) c = c
  ε_self : ∀ c, ε (blk c) c = -1

variable {C β : Type*} (Φ : Flips C β)

namespace Flips

/-- The action on points (and on sign vectors). -/
def act (b : β) (x : C → ℤ) : C → ℤ := fun d => Φ.ε b d * x (Φ.p b d)

/-- The action on labels: `(c, true)` stands for `+e_c`, `(c, false)` for `-e_c`. -/
def lact (b : β) (a : C × Bool) : C × Bool :=
  (Φ.p b a.1, if Φ.ε b a.1 = 1 then a.2 else !a.2)

theorem ε_mul_self (b : β) (c : C) : Φ.ε b c * Φ.ε b c = 1 := by
  rcases Φ.ε_pm b c with h | h <;> simp [h]

@[simp] theorem act_act (b : β) (x : C → ℤ) : Φ.act b (Φ.act b x) = x := by
  funext d
  simp only [act, Φ.p_p, Φ.ε_p, ← mul_assoc, Φ.ε_mul_self, one_mul]

@[simp] theorem lact_lact (b : β) (a : C × Bool) : Φ.lact b (Φ.lact b a) = a := by
  obtain ⟨c, t⟩ := a
  simp only [lact, Φ.p_p, Φ.ε_p]
  rcases Φ.ε_pm b c with h | h <;> simp [h]

theorem p_injective (b : β) : Function.Injective (Φ.p b) :=
  fun x y h => by rw [← Φ.p_p b x, h, Φ.p_p]

end Flips

/-! ### Sign vectors, Kuhn simplices -/

variable [DecidableEq C]

/-- The labels `(c, sign (s c))` for `c` in the support of the sign vector `s`. -/
def Sset [Fintype C] (s : C → ℤ) : Finset (C × Bool) :=
  univ.filter fun a => s a.1 = if a.2 then 1 else -1

omit [DecidableEq C] in
theorem mem_Sset [Fintype C] {s : C → ℤ} {a : C × Bool} : a ∈ Sset s ↔ s a.1 = if a.2 then 1 else -1 := by
  simp [Sset]

/-- The `t`-th vertex of the Kuhn simplex with base `b`, direction `s` and ordering `π`. -/
def vert (s b : C → ℤ) (π : List C) (t : ℕ) : C → ℤ :=
  fun c => b c + if c ∈ π.take t then s c else 0

/-- Validity of a Kuhn simplex of the orthant `A_s` of the grid cube `{-M,…,M}^C`. -/
def Valid (M : ℤ) (s b : C → ℤ) (π : List C) : Prop :=
  (∀ c, s c = -1 ∨ s c = 0 ∨ s c = 1) ∧ π.Nodup ∧ (∀ c, c ∈ π ↔ s c ≠ 0) ∧
    (∀ c, s c = 0 → b c = 0) ∧ (∀ c, s c ≠ 0 → 0 ≤ s c * b c ∧ s c * b c ≤ M - 1)

theorem vert_zero (s b : C → ℤ) (π : List C) : vert s b π 0 = b := by
  funext c; simp [vert]

theorem vert_act (bl : β) (s b : C → ℤ) (π : List C) (t : ℕ) :
    Φ.act bl (vert s b π t) = vert (Φ.act bl s) (Φ.act bl b) (π.map (Φ.p bl)) t := by
  funext d
  have hmem : d ∈ (π.map (Φ.p bl)).take t ↔ Φ.p bl d ∈ π.take t := by
    rw [← List.map_take, List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩; rwa [Φ.p_p]
    · intro h; exact ⟨_, h, Φ.p_p _ _⟩
  simp only [Flips.act, vert, hmem]
  split_ifs <;> ring

theorem vert_swapAdj (s b : C → ℤ) (π : List C) (i j : ℕ) (hj : j ≠ i + 1) :
    vert s b (swapAdj π i) j = vert s b π j := by
  funext c; simp only [vert, mem_take_swapAdj π i j hj c]

theorem vert_shift (s b : C → ℤ) (c : C) (r : List C) (hc : c ∉ r) (j : ℕ) (hj : j ≤ r.length) :
    vert s (Function.update b c (b c + s c)) (r ++ [c]) j = vert s b (c :: r) (j + 1) := by
  funext d
  simp only [vert, List.take_append_of_le_length hj, List.take_succ_cons, List.mem_cons]
  by_cases hd : d = c
  · subst hd
    have : d ∉ r.take j := fun h => hc (List.mem_of_mem_take h)
    simp [this]
  · simp [hd]

theorem vert_shift_last (s b : C → ℤ) (c : C) (r : List C) :
    vert s (Function.update b c (b c + s c)) (r ++ [c]) (r.length + 1) =
      Function.update (vert s b (c :: r) (r.length + 1)) c
        (vert s b (c :: r) (r.length + 1) c + s c) := by
  funext d
  by_cases hd : d = c
  · subst hd; simp [vert, List.take_of_length_le]
  · simp [vert, hd, List.take_of_length_le]

theorem vert_append (s b : C → ℤ) (π : List C) (c : C) (e : ℤ) (hc : c ∉ π) (j : ℕ)
    (hj : j ≤ π.length) :
    vert (Function.update s c e) b (π ++ [c]) j = vert s b π j := by
  funext d
  simp only [vert, List.take_append_of_le_length hj]
  by_cases hd : d = c
  · subst hd
    have : d ∉ π.take j := fun h => hc (List.mem_of_mem_take h)
    simp [this]
  · simp [hd]

theorem abs_vert_le {M : ℤ} (hM : 0 ≤ M) {s b : C → ℤ} {π : List C} (hv : Valid M s b π)
    (t : ℕ) (c : C) :
    |vert s b π t c| ≤ M := by
  obtain ⟨hs, -, hmem, hb0, hb⟩ := hv
  simp only [vert]
  rcases hs c with h | h | h
  · have := hb c (by omega); rw [h] at this ⊢
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · have hc : c ∉ π.take t := fun hh => (hmem c).1 (List.mem_of_mem_take hh) h
    simp [hc, hb0 c h, hM]
  · have := hb c (by omega); rw [h] at this ⊢
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem abs_vert_sub_le (s b : C → ℤ) (π : List C) (hs : ∀ c, s c = -1 ∨ s c = 0 ∨ s c = 1)
    (t t' : ℕ) (c : C) : |vert s b π t c - vert s b π t' c| ≤ 1 := by
  simp only [vert]
  rcases hs c with h | h | h <;> rw [h] <;> split_ifs <;> simp

omit [DecidableEq C] in
theorem mem_Sset_lact [Fintype C] (bl : β) (s : C → ℤ) (a : C × Bool) :
    Φ.lact bl a ∈ Sset (Φ.act bl s) ↔ a ∈ Sset s := by
  obtain ⟨c, t⟩ := a
  simp only [mem_Sset, Flips.lact, Flips.act, Φ.p_p, Φ.ε_p]
  rcases Φ.ε_pm bl c with h | h <;> rw [h] <;> cases t <;> simp
  omega

theorem Sset_act [Fintype C] (bl : β) (s : C → ℤ) : (Sset s).image (Φ.lact bl) = Sset (Φ.act bl s) := by
  ext a
  simp only [mem_image]
  constructor
  · rintro ⟨a', ha', rfl⟩; exact (mem_Sset_lact Φ bl s a').2 ha'
  · intro ha
    refine ⟨Φ.lact bl a, ?_, Φ.lact_lact _ _⟩
    rw [← mem_Sset_lact Φ bl s, Φ.lact_lact]
    have : Φ.act bl s = Φ.act bl s := rfl
    exact ha

theorem card_Sset [Fintype C] {M : ℤ} {s b : C → ℤ} {π : List C} (hv : Valid M s b π) :
    (Sset s).card = π.length := by
  obtain ⟨hs, hnd, hmem, -, -⟩ := hv
  have : Sset s = π.toFinset.image (fun c => (c, decide (s c = 1))) := by
    ext ⟨c, t⟩
    simp only [mem_Sset, mem_image, List.mem_toFinset, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨c, (hmem c).2 (by cases t <;> simp at h <;> omega), rfl, ?_⟩
      cases t <;> simp at h ⊢ <;> omega
    · rintro ⟨c', hc', rfl, rfl⟩
      have := (hmem c').1 hc'
      rcases hs c' with h | h | h <;> simp [h] at this ⊢
  rw [this, card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1),
    List.toFinset_card_of_nodup hnd]

end Waist.Tucker

namespace Waist.Tucker
open Finset

/-! ### Counting exits of a cell -/

open Classical in
theorem even_exits {α : Type*} [DecidableEq α] (f : ℕ → α) (n : ℕ) (S : Finset α)
    (hS : S.card = n) (Z : α → Prop) (hZ : ∀ a, Z a → a ∉ S)
    (hZ' : S ⊆ (range (n + 1)).image f → ∀ a ∈ (range (n + 1)).image f, a ∉ S → Z a) :
    Even (((range (n + 1)).filter fun t => ((range (n + 1)).erase t).image f = S).card +
      if ∃ a, Z a ∧ (range (n + 1)).image f = insert a S then 1 else 0) := by
  classical
  set R := range (n + 1) with hR
  set T := R.filter fun t => (R.erase t).image f = S with hT
  have hRc : R.card = n + 1 := card_range _
  have himg_erase : ∀ t ∈ R, R.image f = insert (f t) ((R.erase t).image f) := by
    intro t ht
    rw [← image_insert, insert_erase ht]
  by_cases hTe : ∃ t, t ∈ T
  · obtain ⟨t, ht⟩ := hTe
    obtain ⟨htR, htS⟩ := mem_filter.1 ht
    have himg := himg_erase t htR
    rw [htS] at himg
    have hSsub : S ⊆ R.image f := by rw [himg]; exact subset_insert _ _
    by_cases hft : f t ∈ S
    · -- the labels of the cell are exactly `S`; one label is repeated
      rw [insert_eq_of_mem hft] at himg
      have hlt : (R.image f).card < R.card := by rw [himg, hS, hRc]; omega
      obtain ⟨t1, ht1, t2, ht2, h12, hf12⟩ :=
        exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun x hx => mem_coe.2 (mem_image_of_mem f hx))
      have hmem : ∀ u ∈ R, u ∈ T ↔ u = t1 ∨ u = t2 := by
        intro u hu
        constructor
        · intro hu'
          by_contra hne
          push_neg at hne
          have hinj : Set.InjOn f (R.erase u) := by
            rw [← card_image_iff, (mem_filter.1 hu').2, hS, card_erase_of_mem hu, hRc]; rfl
          exact h12 (hinj (mem_erase.2 ⟨hne.1.symm, ht1⟩) (mem_erase.2 ⟨hne.2.symm, ht2⟩) hf12)
        · rintro (rfl | rfl)
          · refine mem_filter.2 ⟨hu, ?_⟩
            rw [← himg, himg_erase u hu, hf12, insert_eq_of_mem]
            exact mem_image_of_mem f (mem_erase.2 ⟨h12.symm, ht2⟩)
          · refine mem_filter.2 ⟨hu, ?_⟩
            rw [← himg, himg_erase u hu, ← hf12, insert_eq_of_mem]
            exact mem_image_of_mem f (mem_erase.2 ⟨h12, ht1⟩)
      have hTeq : T = {t1, t2} := by
        ext u
        constructor
        · intro hu
          rcases (hmem u (mem_filter.1 hu).1).1 hu with rfl | rfl <;> simp
        · intro hu
          rcases mem_insert.1 hu with rfl | hu
          · exact (hmem _ ht1).2 (Or.inl rfl)
          · rw [mem_singleton.1 hu]; exact (hmem _ ht2).2 (Or.inr rfl)
      have hnoup : ¬ ∃ a, Z a ∧ R.image f = insert a S := by
        rintro ⟨a, hZa, ha⟩
        have := congrArg card ha
        rw [himg, card_insert_of_notMem (hZ a hZa)] at this
        omega
      rw [hTeq, card_pair h12, if_neg hnoup]
      exact even_two
    · -- all labels distinct, exactly one outside `S`
      have hcard : (R.image f).card = R.card := by
        rw [himg, card_insert_of_notMem hft, hS, hRc]
      have hinj : Set.InjOn f R := card_image_iff.1 hcard
      have hTeq : T = {t} := by
        ext u
        simp only [mem_singleton]
        constructor
        · intro hu
          by_contra hne
          have : f t ∈ (R.erase u).image f := mem_image_of_mem f (mem_erase.2 ⟨Ne.symm hne, htR⟩)
          rw [(mem_filter.1 hu).2] at this
          exact hft this
        · rintro rfl; exact ht
      have hup : ∃ a, Z a ∧ R.image f = insert a S :=
        ⟨f t, hZ' hSsub (f t) (mem_image_of_mem f htR) hft, himg⟩
      rw [hTeq, card_singleton, if_pos hup]
      exact even_two
  · push_neg at hTe
    have hT0 : T = ∅ := eq_empty_of_forall_notMem hTe
    have hnoup : ¬ ∃ a, Z a ∧ R.image f = insert a S := by
      rintro ⟨a, hZa, ha⟩
      have haS := hZ a hZa
      have hcard : (R.image f).card = R.card := by
        rw [ha, card_insert_of_notMem haS, hS, hRc]
      have hinj : Set.InjOn f R := card_image_iff.1 hcard
      have ha' : a ∈ R.image f := by rw [ha]; exact mem_insert_self _ _
      obtain ⟨t0, ht0, rfl⟩ := mem_image.1 ha'
      apply hTe t0
      refine mem_filter.2 ⟨ht0, ?_⟩
      ext x
      constructor
      · intro hx
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
        have hxi : f u ∈ insert (f t0) S := by rw [← ha]; exact mem_image_of_mem f (mem_of_mem_erase hu)
        rcases mem_insert.1 hxi with h | h
        · exact absurd (hinj (mem_of_mem_erase hu) ht0 h) (ne_of_mem_erase hu)
        · exact h
      · intro hx
        have : x ∈ R.image f := by rw [ha]; exact mem_insert_of_mem hx
        obtain ⟨u, hu, rfl⟩ := mem_image.1 this
        refine mem_image_of_mem f (mem_erase.2 ⟨?_, hu⟩)
        rintro rfl; exact haS hx
    rw [hT0, card_empty, if_neg hnoup]
    exact ⟨0, rfl⟩

end Waist.Tucker

namespace Waist.Tucker
open Finset

/-- A parity lemma: a fixed-point free involution of a finite set forces even cardinality. -/
theorem even_card_of_involution {α : Type*} [DecidableEq α] (ι : α → α) :
    ∀ (H : Finset α), (∀ x ∈ H, ι x ∈ H) → (∀ x ∈ H, ι (ι x) = x) → (∀ x ∈ H, ι x ≠ x) →
      Even H.card := by
  intro H
  induction H using Finset.strongInduction with
  | H H ih =>
    intro hmap hinv hne
    rcases H.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨0, rfl⟩
    · set H' := (H.erase x).erase (ι x)
      have hιx : ι x ∈ H.erase x := mem_erase.2 ⟨hne x hx, hmap x hx⟩
      have hcard : H.card = H'.card + 2 := by
        rw [card_erase_of_mem hιx, card_erase_of_mem hx]
        have : 2 ≤ H.card := by
          have := card_le_card (insert_subset hx (singleton_subset_iff.2 (hmap x hx)))
          rw [card_pair (hne x hx).symm] at this; exact this
        omega
      have hsub : H' ⊂ H := by
        refine ssubset_of_subset_of_ne ((erase_subset _ _).trans (erase_subset _ _)) ?_
        intro h; have := congrArg card h; omega
      have hmem : ∀ y, y ∈ H' ↔ y ∈ H ∧ y ≠ x ∧ y ≠ ι x := by
        intro y; simp only [H', mem_erase]; tauto
      obtain ⟨m, hm⟩ := ih H' hsub
        (fun y hy => by
          rw [hmem] at hy ⊢
          refine ⟨hmap y hy.1, fun h => hy.2.2 ?_, fun h => hy.2.1 ?_⟩
          · rw [← h, hinv y hy.1]
          · rw [← hinv y hy.1, h, hinv x hx])
        (fun y hy => hinv y ((hmem y).1 hy).1) (fun y hy => hne y ((hmem y).1 hy).1)
      exact ⟨m + 1, by omega⟩

variable {C β : Type*} [Fintype C] [DecidableEq C] (Φ : Flips C β)

/-- A half-edge: a Kuhn cell `(s, b, π)` together with an exit (`some t`: the facet opposite to
the vertex `t`; `none`: the cell itself, as a facet of a cell of one dimension more). -/
structure HE (C : Type*) where
  s : C → ℤ
  b : C → ℤ
  π : List C
  e : Option ℕ

/-- The sign `±1` encoded by a boolean. -/
def sg (t : Bool) : ℤ := if t then 1 else -1

variable (M : ℤ) (l : (C → ℤ) → C × Bool)

/-- The labels of the vertices with indices in `T`. -/
def labs (s b : C → ℤ) (π : List C) (T : Finset ℕ) : Finset (C × Bool) :=
  T.image fun j => l (vert s b π j)

def FacetExit (s b : C → ℤ) (π : List C) (t : ℕ) : Prop :=
  1 ≤ π.length ∧ t ≤ π.length ∧ labs l s b π ((range (π.length + 1)).erase t) = Sset s

def UpExit (s b : C → ℤ) (π : List C) : Prop :=
  ∃ a : C × Bool, s a.1 = 0 ∧ labs l s b π (range (π.length + 1)) = insert a (Sset s)

def IsHE (x : HE C) : Prop :=
  Valid M x.s x.b x.π ∧
    match x.e with
    | some t => FacetExit l x.s x.b x.π t
    | none => UpExit l x.s x.b x.π

open Classical in
/-- The involution on half-edges. -/
noncomputable def step (x : HE C) : HE C :=
  match x with
  | ⟨s, b, π, some t⟩ =>
    if 0 < t ∧ t < π.length then ⟨s, b, swapAdj π (t - 1), some t⟩
    else if t = 0 then
      match π with
      | [] => ⟨s, b, [], some t⟩
      | c :: r =>
        if s c * b c + 1 ≤ M - 1 then
          ⟨s, Function.update b c (b c + s c), r ++ [c], some (r.length + 1)⟩
        else ⟨Φ.act (Φ.blk c) s, Φ.act (Φ.blk c) b, (c :: r).map (Φ.p (Φ.blk c)), some 0⟩
    else
      match π.getLast? with
      | none => ⟨s, b, π, some t⟩
      | some c =>
        if 1 ≤ s c * b c then
          ⟨s, Function.update b c (b c - s c), c :: π.dropLast, some 0⟩
        else ⟨Function.update s c 0, b, π.dropLast, none⟩
  | ⟨s, b, π, none⟩ =>
    if h : UpExit l s b π then
      ⟨Function.update s h.choose.1 (sg h.choose.2), b, π ++ [h.choose.1], some (π.length + 1)⟩
    else ⟨s, b, π, none⟩

variable {Φ M l}

theorem step_swap {s b : C → ℤ} {π : List C} {t : ℕ} (h1 : 0 < t) (h2 : t < π.length) :
    step Φ M l ⟨s, b, π, some t⟩ = ⟨s, b, swapAdj π (t - 1), some t⟩ := by
  simp [step, h1, h2]

theorem step_shift {s b : C → ℤ} {c : C} {r : List C} (h : s c * b c + 1 ≤ M - 1) :
    step Φ M l ⟨s, b, c :: r, some 0⟩ =
      ⟨s, Function.update b c (b c + s c), r ++ [c], some (r.length + 1)⟩ := by
  simp [step, h]

theorem step_outer {s b : C → ℤ} {c : C} {r : List C} (h : ¬ s c * b c + 1 ≤ M - 1) :
    step Φ M l ⟨s, b, c :: r, some 0⟩ =
      ⟨Φ.act (Φ.blk c) s, Φ.act (Φ.blk c) b, (c :: r).map (Φ.p (Φ.blk c)), some 0⟩ := by
  simp [step, h]

theorem step_unshift {s b : C → ℤ} {c : C} {r : List C} (h : 1 ≤ s c * b c) :
    step Φ M l ⟨s, b, r ++ [c], some (r.length + 1)⟩ =
      ⟨s, Function.update b c (b c - s c), c :: r, some 0⟩ := by
  simp [step, h]

theorem step_inner {s b : C → ℤ} {c : C} {r : List C} (h : ¬ 1 ≤ s c * b c) :
    step Φ M l ⟨s, b, r ++ [c], some (r.length + 1)⟩ = ⟨Function.update s c 0, b, r, none⟩ := by
  simp [step, h]

theorem step_up {s b : C → ℤ} {π : List C} (h : UpExit l s b π) :
    step Φ M l ⟨s, b, π, none⟩ =
      ⟨Function.update s h.choose.1 (sg h.choose.2), b, π ++ [h.choose.1], some (π.length + 1)⟩ := by
  simp [step, h]


omit [Fintype C] [DecidableEq C] in
theorem sq_of_mem {M : ℤ} {s b : C → ℤ} {π : List C} (hv : Valid M s b π) {c : C} (hc : c ∈ π) :
    s c * s c = 1 := by
  have := (hv.2.2.1 c).1 hc
  rcases hv.1 c with h | h | h <;> simp_all

theorem swap_isHE {s b : C → ℤ} {π : List C} {t : ℕ} (hx : IsHE M l ⟨s, b, π, some t⟩)
    (h1 : 0 < t) : IsHE M l ⟨s, b, swapAdj π (t - 1), some t⟩ := by
  obtain ⟨⟨hs, hnd, hmem, hb0, hb⟩, hlen, htle, hlab⟩ := hx
  have hp := swapAdj_perm π (t - 1)
  refine ⟨⟨hs, hp.nodup_iff.2 hnd, fun c => by rw [hp.mem_iff]; exact hmem c, hb0, hb⟩, ?_⟩
  simp only [FacetExit, length_swapAdj] at hlab ⊢
  refine ⟨hlen, htle, ?_⟩
  rw [← hlab]
  refine image_congr fun j hj => ?_
  rw [vert_swapAdj s b π (t - 1) j (by have := ne_of_mem_erase (mem_coe.1 hj); omega)]

theorem range_erase_zero (n : ℕ) : (range (n + 1)).erase 0 = (range n).image (· + 1) := by
  ext j
  simp only [mem_erase, mem_range, mem_image]
  constructor
  · rintro ⟨h0, hj⟩; exact ⟨j - 1, by omega, by omega⟩
  · rintro ⟨i, hi, rfl⟩; omega

omit [Fintype C] in
theorem labs_shift (s b : C → ℤ) (c : C) (r : List C) (hc : c ∉ r) :
    labs l s (Function.update b c (b c + s c)) (r ++ [c]) (range (r.length + 1)) =
      labs l s b (c :: r) ((range (r.length + 2)).erase 0) := by
  rw [labs, labs, range_erase_zero, image_image]
  refine image_congr fun j hj => ?_
  simp only [Function.comp]
  rw [vert_shift s b c r hc j (by have := mem_range.1 (mem_coe.1 hj); omega)]

omit [Fintype C] in
theorem valid_shift {s b : C → ℤ} {c : C} {r : List C} (hv : Valid M s b (c :: r))
    (h : s c * b c + 1 ≤ M - 1) : Valid M s (Function.update b c (b c + s c)) (r ++ [c]) := by
  obtain ⟨hs, hnd, hmem, hb0, hb⟩ := hv
  have hsq := sq_of_mem ⟨hs, hnd, hmem, hb0, hb⟩ (List.mem_cons_self)
  have hcs : s c ≠ 0 := (hmem c).1 List.mem_cons_self
  refine ⟨hs, ?_, fun d => ?_, fun d hd => ?_, fun d hd => ?_⟩
  · rw [List.nodup_append]; simp only [List.nodup_cons] at hnd
    refine ⟨hnd.2, List.nodup_singleton c, ?_⟩
    simp only [List.mem_singleton]; intro a ha b hb hab; rw [hb] at hab; rw [hab] at ha; exact hnd.1 ha
  · rw [← hmem d]; simp; tauto
  · have : d ≠ c := by rintro rfl; exact hcs hd
    simp [this, hb0 d hd]
  · by_cases hdc : d = c
    · subst hdc; have := hb d hd; simp only [Function.update_self]; constructor <;> nlinarith
    · simp only [Function.update_of_ne hdc]; exact hb d hd

omit [Fintype C] in
theorem valid_unshift {s b : C → ℤ} {c : C} {r : List C} (hv : Valid M s b (r ++ [c]))
    (h : 1 ≤ s c * b c) : Valid M s (Function.update b c (b c - s c)) (c :: r) := by
  obtain ⟨hs, hnd, hmem, hb0, hb⟩ := hv
  have hsq := sq_of_mem ⟨hs, hnd, hmem, hb0, hb⟩ (by simp : c ∈ r ++ [c])
  have hcs : s c ≠ 0 := (hmem c).1 (by simp)
  refine ⟨hs, ?_, fun d => ?_, fun d hd => ?_, fun d hd => ?_⟩
  · rw [List.nodup_append] at hnd
    rw [List.nodup_cons]
    exact ⟨fun hc => hnd.2.2 c hc c (List.mem_singleton_self c) rfl, hnd.1⟩
  · rw [← hmem d]; simp; tauto
  · have : d ≠ c := by rintro rfl; exact hcs hd
    simp [this, hb0 d hd]
  · by_cases hdc : d = c
    · subst hdc; have := hb d hd; simp only [Function.update_self]; constructor <;> nlinarith
    · simp only [Function.update_of_ne hdc]; exact hb d hd

theorem range_erase_last (n : ℕ) : (range (n + 1)).erase n = range n := by
  ext j; simp only [mem_erase, mem_range]; omega

omit [Fintype C] in
theorem update_sub_add (b : C → ℤ) (c : C) (x : ℤ) :
    Function.update (Function.update b c (b c - x)) c
      (Function.update b c (b c - x) c + x) = b := by
  simp

omit [Fintype C] in
theorem update_add_sub (b : C → ℤ) (c : C) (x : ℤ) :
    Function.update (Function.update b c (b c + x)) c
      (Function.update b c (b c + x) c - x) = b := by
  simp

theorem shift_isHE {s b : C → ℤ} {c : C} {r : List C} (hx : IsHE M l ⟨s, b, c :: r, some 0⟩)
    (h : s c * b c + 1 ≤ M - 1) :
    IsHE M l ⟨s, Function.update b c (b c + s c), r ++ [c], some (r.length + 1)⟩ := by
  obtain ⟨hv, -, -, hlab⟩ := hx
  have hcr : c ∉ r := (List.nodup_cons.1 hv.2.1).1
  refine ⟨valid_shift hv h, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp only [List.length_append, List.length_singleton]
    rw [range_erase_last, labs_shift s b c r hcr]
    simpa using hlab

theorem unshift_isHE {s b : C → ℤ} {c : C} {r : List C}
    (hx : IsHE M l ⟨s, b, r ++ [c], some (r.length + 1)⟩) (h : 1 ≤ s c * b c) :
    IsHE M l ⟨s, Function.update b c (b c - s c), c :: r, some 0⟩ := by
  obtain ⟨hv, -, -, hlab⟩ := hx
  have hcr : c ∉ r := by
    have := hv.2.1; rw [List.nodup_append] at this
    exact fun hc => this.2.2 c hc c (List.mem_singleton_self c) rfl
  refine ⟨valid_unshift hv h, ?_, ?_, ?_⟩
  · simp
  · simp
  · have := labs_shift (l := l) s (Function.update b c (b c - s c)) c r hcr
    rw [update_sub_add] at this
    simp only [List.length_cons]
    rw [← this]
    simp only [List.length_append, List.length_singleton, range_erase_last] at hlab
    exact hlab

theorem step_step_shift {s b : C → ℤ} {c : C} {r : List C} (hv : Valid M s b (c :: r))
    (h : s c * b c + 1 ≤ M - 1) :
    step Φ M l (step Φ M l ⟨s, b, c :: r, some 0⟩) = ⟨s, b, c :: r, some 0⟩ := by
  have hsq := sq_of_mem hv List.mem_cons_self
  have hb := (hv.2.2.2.2 c ((hv.2.2.1 c).1 List.mem_cons_self)).1
  rw [step_shift h, step_unshift (by simp; nlinarith), update_add_sub]

theorem step_step_unshift {s b : C → ℤ} {c : C} {r : List C} (hv : Valid M s b (r ++ [c]))
    (h : 1 ≤ s c * b c) :
    step Φ M l (step Φ M l ⟨s, b, r ++ [c], some (r.length + 1)⟩) =
      ⟨s, b, r ++ [c], some (r.length + 1)⟩ := by
  have hsq := sq_of_mem hv (by simp : c ∈ r ++ [c])
  have hb := (hv.2.2.2.2 c ((hv.2.2.1 c).1 (by simp))).2
  rw [step_unshift h, step_shift (by simp; nlinarith), update_sub_add]

omit [Fintype C] [DecidableEq C] in
theorem mem_map_p_iff (bl : β) (π : List C) (d : C) : d ∈ π.map (Φ.p bl) ↔ Φ.p bl d ∈ π := by
  rw [List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩; rwa [Φ.p_p]
  · intro h; exact ⟨_, h, Φ.p_p _ _⟩

omit [Fintype C] [DecidableEq C] in
theorem valid_act {s b : C → ℤ} {π : List C} (hv : Valid M s b π) (bl : β) :
    Valid M (Φ.act bl s) (Φ.act bl b) (π.map (Φ.p bl)) := by
  obtain ⟨hs, hnd, hmem, hb0, hb⟩ := hv
  have hε := Φ.ε_mul_self bl
  refine ⟨fun d => ?_, hnd.map (Φ.p_injective bl), fun d => ?_, fun d hd => ?_, fun d hd => ?_⟩
  · simp only [Flips.act]
    rcases Φ.ε_pm bl d with h | h <;> rcases hs (Φ.p bl d) with h' | h' | h' <;> simp [h, h']
  · rw [mem_map_p_iff, hmem]; simp only [Flips.act, ne_eq, mul_eq_zero, not_or]
    rcases Φ.ε_pm bl d with h | h <;> simp [h]
  · simp only [Flips.act, mul_eq_zero] at hd ⊢
    rcases hd with h | h
    · left; exact h
    · right; exact hb0 _ h
  · have hd' : s (Φ.p bl d) ≠ 0 := fun h => hd (by simp [Flips.act, h])
    have hx : Φ.act bl s d * Φ.act bl b d = s (Φ.p bl d) * b (Φ.p bl d) := by
      simp only [Flips.act]
      have := hε d
      linear_combination (s (Φ.p bl d) * b (Φ.p bl d)) * this
    rw [hx]; exact hb _ hd'

theorem outer_isHE (hM : 0 ≤ M)
    (hl : ∀ x : C → ℤ, (∀ c, |x c| ≤ M) → ∀ c, |x c| = M →
      l (Φ.act (Φ.blk c) x) = Φ.lact (Φ.blk c) (l x))
    {s b : C → ℤ} {c : C} {r : List C} (hx : IsHE M l ⟨s, b, c :: r, some 0⟩)
    (h : ¬ s c * b c + 1 ≤ M - 1) :
    IsHE M l ⟨Φ.act (Φ.blk c) s, Φ.act (Φ.blk c) b, (c :: r).map (Φ.p (Φ.blk c)), some 0⟩ := by
  obtain ⟨hv, hlen, -, hlab⟩ := hx
  dsimp only at hv hlen hlab
  set bl := Φ.blk c
  refine ⟨valid_act hv bl, by simp, by simp, ?_⟩
  have hcs : s c ≠ 0 := (hv.2.2.1 c).1 List.mem_cons_self
  have hsq := sq_of_mem hv List.mem_cons_self
  have hbc := (hv.2.2.2.2 c hcs).2
  have hM' : s c * b c = M - 1 := by omega
  simp only [List.length_map]
  rw [← Sset_act Φ bl s, ← hlab, labs, labs, image_image]
  refine image_congr fun j hj => ?_
  have hj1 : 1 ≤ j := by have := ne_of_mem_erase (mem_coe.1 hj); omega
  simp only [Function.comp]
  rw [← vert_act]
  apply hl _ (abs_vert_le hM hv j) c
  have hcj : c ∈ (c :: r).take j := by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp
  simp only [vert, hcj, if_true]
  rcases hv.1 c with h1 | h1 | h1
  · rw [h1] at hM' ⊢; rw [abs_eq hM]; omega
  · exact absurd h1 hcs
  · rw [h1] at hM' ⊢; rw [abs_eq hM]; omega

theorem step_step_outer {s b : C → ℤ} {c : C} {r : List C}
    (h : ¬ s c * b c + 1 ≤ M - 1) :
    step Φ M l (step Φ M l ⟨s, b, c :: r, some 0⟩) = ⟨s, b, c :: r, some 0⟩ := by
  rw [step_outer h]
  simp only [List.map_cons, Φ.p_self]
  have h' : ¬ Φ.act (Φ.blk c) s c * Φ.act (Φ.blk c) b c + 1 ≤ M - 1 := by
    have := Φ.ε_mul_self (Φ.blk c) c
    simp only [Flips.act, Φ.p_self, Φ.ε_self] at this ⊢
    linarith
  rw [step_outer h']
  simp only [List.map_cons, Φ.p_self, Flips.act_act, List.map_map]
  congr 2
  conv_rhs => rw [← List.map_id r]
  exact List.map_congr_left fun a _ => Φ.p_p _ _

omit [Fintype C] [DecidableEq C] in
theorem step_outer_ne {s b : C → ℤ} {c : C} {r : List C} (hv : Valid M s b (c :: r)) :
    (⟨Φ.act (Φ.blk c) s, Φ.act (Φ.blk c) b, (c :: r).map (Φ.p (Φ.blk c)), some 0⟩ : HE C) ≠
      ⟨s, b, c :: r, some 0⟩ := by
  intro heq
  have h1 := congrArg (fun x : HE C => x.s c) heq
  have hcs : s c ≠ 0 := (hv.2.2.1 c).1 List.mem_cons_self
  simp only [Flips.act, Φ.p_self, Φ.ε_self] at h1
  omega

theorem sg_ne_zero (t : Bool) : sg t ≠ 0 := by cases t <;> simp [sg]

theorem Sset_update {s : C → ℤ} {c : C} (hc : s c = 0) (t : Bool) :
    Sset (Function.update s c (sg t)) = insert (c, t) (Sset s) := by
  ext ⟨d, u⟩
  simp only [mem_Sset, mem_insert, Prod.mk.injEq]
  by_cases hd : d = c
  · subst hd
    simp only [Function.update_self, hc, true_and]
    cases t <;> cases u <;> simp [sg]
  · simp [hd]

omit [DecidableEq C] in
theorem notMem_Sset {s : C → ℤ} {a : C × Bool} (ha : s a.1 = 0) : a ∉ Sset s := by
  rw [mem_Sset, ha]; split_ifs <;> simp

theorem eq_of_insert_eq {α : Type*} [DecidableEq α] {S : Finset α} {a a' : α} (ha : a ∉ S)
    (h : insert a S = insert a' S) : a = a' := by
  have : a ∈ insert a' S := h ▸ mem_insert_self a S
  rcases mem_insert.1 this with h' | h'
  · exact h'
  · exact absurd h' ha

theorem sg_decide {x : ℤ} (hx : x = -1 ∨ x = 1) : sg (decide (x = 1)) = x := by
  rcases hx with rfl | rfl <;> simp [sg]

theorem inner_isHE {s b : C → ℤ} {c : C} {r : List C}
    (hx : IsHE M l ⟨s, b, r ++ [c], some (r.length + 1)⟩) (h : ¬ 1 ≤ s c * b c) :
    IsHE M l ⟨Function.update s c 0, b, r, none⟩ ∧
      step Φ M l ⟨Function.update s c 0, b, r, none⟩ = ⟨s, b, r ++ [c], some (r.length + 1)⟩ := by
  obtain ⟨hv, -, -, hlab⟩ := hx
  dsimp only at hv hlab
  obtain ⟨hs, hnd, hmem, hb0, hb⟩ := hv
  have hcmem : c ∈ r ++ [c] := by simp
  have hcs : s c ≠ 0 := (hmem c).1 hcmem
  have hcr : c ∉ r := by
    rw [List.nodup_append] at hnd
    exact fun hc => hnd.2.2 c hc c (List.mem_singleton_self c) rfl
  have hbc : b c = 0 := by
    have := (hb c hcs).1
    rcases hs c with h1 | h1 | h1 <;> rw [h1] at this h <;> [omega; exact absurd h1 hcs; omega]
  have hs1 : s c = -1 ∨ s c = 1 := by rcases hs c with h1 | h1 | h1 <;> tauto
  set s0 := Function.update s c 0 with hs0
  have hs0c : s0 c = 0 := by simp [s0]
  have hss : s = Function.update s0 c (sg (decide (s c = 1))) := by
    rw [sg_decide hs1]; simp [s0]
  have hlabs : labs l s0 b r (range (r.length + 1)) = insert (c, decide (s c = 1)) (Sset s0) := by
    rw [← Sset_update hs0c, ← hss, ← hlab]
    simp only [List.length_append, List.length_singleton, range_erase_last, labs]
    refine image_congr fun j hj => ?_
    have hj' : j ≤ r.length := by have := mem_range.1 (mem_coe.1 hj); omega
    rw [hss, vert_append s0 b r c _ hcr j hj']
  have hvalid : Valid M s0 b r := by
    refine ⟨fun d => ?_, hnd.sublist (List.sublist_append_left _ _), fun d => ?_,
      fun d hd => ?_, fun d hd => ?_⟩
    · by_cases hd : d = c
      · subst hd; simp [s0]
      · simp only [s0, Function.update_of_ne hd]; exact hs d
    · by_cases hd : d = c
      · subst hd; simp [s0, hcr]
      · simp only [s0, Function.update_of_ne hd, ← hmem d]; simp [hd]
    · by_cases hdc : d = c
      · subst hdc; exact hbc
      · simp only [s0, Function.update_of_ne hdc] at hd; exact hb0 d hd
    · have hdc : d ≠ c := by rintro rfl; exact hd hs0c
      simp only [s0, Function.update_of_ne hdc] at hd ⊢; exact hb d hd
  have hup : UpExit l s0 b r := ⟨(c, decide (s c = 1)), hs0c, hlabs⟩
  refine ⟨⟨hvalid, hup⟩, ?_⟩
  rw [step_up hup]
  have hspec := hup.choose_spec
  have heq : hup.choose = (c, decide (s c = 1)) :=
    eq_of_insert_eq (notMem_Sset hspec.1) (hspec.2.symm.trans hlabs)
  rw [heq]
  simp only
  rw [← hss]

theorem up_isHE (hM : 1 ≤ M) {s b : C → ℤ} {r : List C} (hy : IsHE M l ⟨s, b, r, none⟩) :
    IsHE M l (step Φ M l ⟨s, b, r, none⟩) ∧
      step Φ M l (step Φ M l ⟨s, b, r, none⟩) = ⟨s, b, r, none⟩ := by
  obtain ⟨hv, hup⟩ := hy
  dsimp only at hv hup
  rw [step_up hup]
  obtain ⟨hsa, hlabs⟩ := hup.choose_spec
  set a := hup.choose
  obtain ⟨hs, hnd, hmem, hb0, hb⟩ := hv
  have har : a.1 ∉ r := fun h => (hmem a.1).1 h hsa
  have hba : b a.1 = 0 := hb0 _ hsa
  set s' := Function.update s a.1 (sg a.2)
  have hvalid : Valid M s' b (r ++ [a.1]) := by
    refine ⟨fun d => ?_, ?_, fun d => ?_, fun d hd => ?_, fun d hd => ?_⟩
    · by_cases hd : d = a.1
      · subst hd; simp only [s', Function.update_self]; cases a.2 <;> simp [sg]
      · simp only [s', Function.update_of_ne hd]; exact hs d
    · rw [List.nodup_append]
      refine ⟨hnd, List.nodup_singleton _, ?_⟩
      simp only [List.mem_singleton]
      intro x hx y hy hxy; rw [hy] at hxy; rw [hxy] at hx; exact har hx
    · by_cases hd : d = a.1
      · subst hd; simp [s', sg_ne_zero]
      · simp only [s', Function.update_of_ne hd, ← hmem d]; simp [hd]
    · have hd' : d ≠ a.1 := by rintro rfl; simp [s', sg_ne_zero] at hd
      simp only [s', Function.update_of_ne hd'] at hd; exact hb0 d hd
    · by_cases hdc : d = a.1
      · subst hdc; simp only [s', Function.update_self, hba, mul_zero]; omega
      · simp only [s', Function.update_of_ne hdc] at hd ⊢; exact hb d hd
  refine ⟨⟨hvalid, by simp, by simp, ?_⟩, ?_⟩
  · simp only [List.length_append, List.length_singleton, range_erase_last]
    rw [Sset_update hsa, ← hlabs, labs, labs]
    refine image_congr fun j hj => ?_
    have hj' : j ≤ r.length := by have := mem_range.1 (mem_coe.1 hj); omega
    rw [vert_append s b r a.1 _ har j hj']
  · rw [step_inner (by simp [s', hba])]
    simp [s', hsa]

theorem step_spec (hM : 1 ≤ M)
    (hl : ∀ x : C → ℤ, (∀ c, |x c| ≤ M) → ∀ c, |x c| = M →
      l (Φ.act (Φ.blk c) x) = Φ.lact (Φ.blk c) (l x))
    (x : HE C) (hx : IsHE M l x) :
    IsHE M l (step Φ M l x) ∧ step Φ M l (step Φ M l x) = x ∧ step Φ M l x ≠ x := by
  obtain ⟨s, b, π, e⟩ := x
  cases e with
  | none =>
    obtain ⟨h1, h2⟩ := up_isHE (Φ := Φ) hM hx
    refine ⟨h1, h2, ?_⟩
    rw [step_up hx.2]
    intro h; cases congrArg HE.e h
  | some t =>
    have hfe := hx.2
    obtain ⟨hlen, htle, -⟩ := hfe
    dsimp only at hlen htle
    by_cases hint : 0 < t ∧ t < π.length
    · rw [step_swap hint.1 hint.2]
      refine ⟨swap_isHE hx hint.1, ?_, ?_⟩
      · rw [step_swap hint.1 (by rw [length_swapAdj]; exact hint.2), swapAdj_swapAdj]
      · intro h
        exact swapAdj_ne π (t - 1) hx.1.2.1 (by omega) (congrArg HE.π h)
    · by_cases ht0 : t = 0
      · subst ht0
        obtain ⟨c, r, rfl⟩ : ∃ c r, π = c :: r := by
          cases π with
          | nil => simp at hlen
          | cons c r => exact ⟨c, r, rfl⟩
        by_cases hc : s c * b c + 1 ≤ M - 1
        · rw [step_shift hc]
          refine ⟨shift_isHE hx hc, ?_, ?_⟩
          · rw [← step_shift hc]; exact step_step_shift hx.1 hc
          · intro h; cases congrArg HE.e h
        · rw [step_outer hc]
          refine ⟨outer_isHE (by omega) hl hx hc, ?_, step_outer_ne hx.1⟩
          rw [← step_outer hc]; exact step_step_outer hc
      · have htn : t = π.length := by omega
        obtain ⟨r, c, rfl⟩ : ∃ r c, π = r ++ [c] := by
          rcases List.eq_nil_or_concat π with h | ⟨r, c, h⟩
          · subst h; simp at hlen
          · exact ⟨r, c, by simpa using h⟩
        simp only [List.length_append, List.length_singleton] at htn
        subst htn
        by_cases hc : 1 ≤ s c * b c
        · rw [step_unshift hc]
          refine ⟨unshift_isHE hx hc, ?_, ?_⟩
          · rw [← step_unshift hc]; exact step_step_unshift hx.1 hc
          · intro h; cases congrArg HE.e h
        · obtain ⟨h1, h2⟩ := inner_isHE (Φ := Φ) hx hc
          rw [step_inner hc]
          refine ⟨h1, h2, ?_⟩
          intro h; cases congrArg HE.e h

theorem finite_isHE (hM : 0 ≤ M) : {x : HE C | IsHE M l x}.Finite := by
  let A : Set (C → ℤ) := Set.pi Set.univ fun _ => Set.Icc (-1) 1
  let B : Set (C → ℤ) := Set.pi Set.univ fun _ => Set.Icc (-M) M
  let P : Set (List C) := {π | π.length ≤ Fintype.card C}
  let E : Set (Option ℕ) := insert none (some '' Set.Iic (Fintype.card C))
  have hA : A.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
  have hB : B.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
  have hP : P.Finite := List.finite_length_le C _
  have hE : E.Finite := (Set.finite_Iic _ |>.image _).insert none
  refine ((hA.prod (hB.prod (hP.prod hE))).image
    fun q => (⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩ : HE C)).subset ?_
  rintro ⟨s, b, π, e⟩ ⟨⟨hs, hnd, hmem, hb0, hb⟩, hex⟩
  dsimp only at hs hnd hmem hb0 hb hex
  have hlen : π.length ≤ Fintype.card C := hnd.length_le_card
  refine ⟨(s, b, π, e), ⟨fun c _ => ?_, fun c _ => ?_, hlen, ?_⟩, rfl⟩
  · rcases hs c with h | h | h <;> simp [h]
  · by_cases h : s c = 0
    · simp [hb0 c h, hM]
    · have := hb c h
      rcases hs c with h' | h' | h' <;> rw [h'] at this <;> simp only [Set.mem_Icc] <;>
        [omega; exact absurd h' h; omega]
  · cases e with
    | none => exact Set.mem_insert _ _
    | some t =>
      exact Set.mem_insert_of_mem _ ⟨t, Set.mem_Iic.2 (hex.2.1.trans hlen), rfl⟩

open Classical in
/-- The number of exits of the cell `(s, b, π)`. -/
noncomputable def deg (s b : C → ℤ) (π : List C) : ℕ :=
  ((range (π.length + 1)).filter fun t => FacetExit l s b π t).card +
    if UpExit l s b π then 1 else 0

omit [DecidableEq C] in
theorem Sset_zero : Sset (0 : C → ℤ) = ∅ := by
  ext ⟨c, t⟩; cases t <;> simp [mem_Sset]

theorem deg_origin : deg (l := l) (0 : C → ℤ) 0 [] = 1 := by
  have hup : UpExit l (0 : C → ℤ) 0 [] := ⟨l (vert 0 0 [] 0), rfl, by simp [labs, Sset_zero]⟩
  simp [deg, hup, FacetExit]

theorem even_deg (s b : C → ℤ) (π : List C) (hv : Valid M s b π) (hn : 1 ≤ π.length)
    (hnc : ∀ i ≤ π.length, ∀ j ≤ π.length, ∀ c,
      ¬ (l (vert s b π i) = (c, true) ∧ l (vert s b π j) = (c, false))) :
    Even (deg (l := l) s b π) := by
  classical
  have key := even_exits (fun j => l (vert s b π j)) π.length (Sset s) (card_Sset hv)
    (fun a => s a.1 = 0) (fun a ha => notMem_Sset ha) (by
      intro hsub a ha haS
      by_contra hne
      have hpm : s a.1 = -1 ∨ s a.1 = 1 := by rcases hv.1 a.1 with h | h | h <;> tauto
      set a' : C × Bool := (a.1, decide (s a.1 = 1))
      have ha'S : a' ∈ Sset s := by
        rw [mem_Sset]; rcases hpm with h | h <;> simp [a', h]
      have hne' : a.2 = !a'.2 := by
        obtain ⟨c, u⟩ := a
        cases u <;> cases hu : decide (s c = 1) <;> simp_all [a', mem_Sset]
      obtain ⟨i, hi, hia⟩ := mem_image.1 ha
      obtain ⟨j, hj, hja⟩ := mem_image.1 (hsub ha'S)
      have hi' : i ≤ π.length := by have := mem_range.1 hi; omega
      have hj' : j ≤ π.length := by have := mem_range.1 hj; omega
      obtain ⟨c, u⟩ := a
      simp only [a'] at hne' hja
      cases u
      · exact hnc j hj' i hi' c ⟨by rw [hja]; simp at hne'; simp [hne'], hia⟩
      · exact hnc i hi' j hj' c ⟨hia, by rw [hja]; simp at hne'; simp [hne']⟩)
  have hf : ((range (π.length + 1)).filter fun t => FacetExit l s b π t) =
      ((range (π.length + 1)).filter fun t =>
        ((range (π.length + 1)).erase t).image (fun j => l (vert s b π j)) = Sset s) := by
    refine filter_congr fun t ht => ?_
    have := mem_range.1 ht
    simp only [FacetExit, labs]
    exact ⟨fun h => h.2.2, fun h => ⟨hn, by omega, h⟩⟩
  unfold deg
  rw [hf]
  convert key
  rfl

omit [Fintype C] [DecidableEq C] in
theorem valid_origin : Valid M (0 : C → ℤ) 0 [] := by
  refine ⟨fun c => by simp, List.nodup_nil, fun c => by simp, fun c _ => rfl, fun c h => ?_⟩
  simp at h

omit [Fintype C] [DecidableEq C] in
theorem eq_origin_of_length {s b : C → ℤ} {π : List C} (hv : Valid M s b π) (h : π.length = 0) :
    s = 0 ∧ b = 0 ∧ π = [] := by
  have hπ : π = [] := List.length_eq_zero_iff.1 h
  have hs : s = 0 := by
    funext c; by_contra hc; have := (hv.2.2.1 c).2 hc; simp [hπ] at this
  exact ⟨hs, funext fun c => hv.2.2.2.1 c (by simp [hs]), hπ⟩

open Classical in
theorem card_fiber (H : Finset (HE C)) (hH : ∀ x, x ∈ H ↔ IsHE M l x) {s b : C → ℤ} {π : List C}
    (hv : Valid M s b π) :
    (H.filter fun x => (x.s, x.b, x.π) = (s, b, π)).card = deg (l := l) s b π := by
  have heq : (H.filter fun x => (x.s, x.b, x.π) = (s, b, π)) =
      ((range (π.length + 1)).filter fun t => FacetExit l s b π t).image
        (fun t => (⟨s, b, π, some t⟩ : HE C)) ∪
      (if UpExit l s b π then {(⟨s, b, π, none⟩ : HE C)} else ∅) := by
    ext ⟨s', b', π', e⟩
    simp only [mem_filter, hH, Prod.mk.injEq, mem_union, mem_image, mem_range]
    constructor
    · rintro ⟨hx, rfl, rfl, rfl⟩
      cases e with
      | none =>
        right; rw [if_pos hx.2]; exact mem_singleton_self _
      | some t =>
        left
        have hfe : FacetExit l s' b' π' t := hx.2
        exact ⟨t, ⟨by have := hfe.2.1; omega, hfe⟩, rfl⟩
    · rintro (⟨t, ht, h⟩ | h)
      · cases h
        exact ⟨⟨hv, ht.2⟩, rfl, rfl, rfl⟩
      · split_ifs at h with hu
        · cases mem_singleton.1 h; exact ⟨⟨hv, hu⟩, rfl, rfl, rfl⟩
        · simp at h
  rw [heq, card_union_of_disjoint, card_image_of_injective]
  · unfold deg; congr 1; split_ifs <;> simp
  · intro t t' h; cases h; rfl
  · rw [disjoint_left]
    rintro x hx hx'
    obtain ⟨t, -, rfl⟩ := mem_image.1 hx
    split_ifs at hx' <;> simp at hx'

/-- **Tucker-type lemma.**  Under the boundary compatibility hypothesis, some Kuhn simplex
carries two complementary labels. -/
theorem exists_complementary (hM : 1 ≤ M)
    (hl : ∀ x : C → ℤ, (∀ c, |x c| ≤ M) → ∀ c, |x c| = M →
      l (Φ.act (Φ.blk c) x) = Φ.lact (Φ.blk c) (l x)) :
    ∃ s b π, Valid M s b π ∧ ∃ i ≤ π.length, ∃ j ≤ π.length, ∃ c,
      l (vert s b π i) = (c, true) ∧ l (vert s b π j) = (c, false) := by
  classical
  by_contra hcon
  have hnc : ∀ s b π, Valid M s b π → ∀ i ≤ π.length, ∀ j ≤ π.length, ∀ c,
      ¬ (l (vert s b π i) = (c, true) ∧ l (vert s b π j) = (c, false)) := by
    intro s b π hv i hi j hj c h
    exact hcon ⟨s, b, π, hv, i, hi, j, hj, c, h⟩
  set H := (finite_isHE (l := l) (M := M) (by omega)).toFinset with hHdef
  have hH : ∀ x, x ∈ H ↔ IsHE M l x := fun x => by simp [H]
  have heven : Even H.card := by
    refine even_card_of_involution (step Φ M l) H (fun x hx => ?_) (fun x hx => ?_)
      (fun x hx => ?_)
    · exact (hH _).2 (step_spec hM hl x ((hH x).1 hx)).1
    · exact (step_spec hM hl x ((hH x).1 hx)).2.1
    · exact (step_spec hM hl x ((hH x).1 hx)).2.2
  let cell : HE C → (C → ℤ) × (C → ℤ) × List C := fun x => (x.s, x.b, x.π)
  have hsum := card_eq_sum_card_image cell H
  have hfib : ∀ R ∈ H.image cell,
      (H.filter fun x => cell x = R).card = deg (l := l) R.1 R.2.1 R.2.2 := by
    intro R hR
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hR
    exact card_fiber H hH ((hH x).1 hx).1
  rw [sum_congr rfl hfib] at hsum
  have horig : ((0 : C → ℤ), (0 : C → ℤ), ([] : List C)) ∈ H.image cell := by
    refine mem_image.2 ⟨⟨0, 0, [], none⟩, (hH _).2 ⟨valid_origin, ?_⟩, rfl⟩
    exact ⟨l (vert 0 0 [] 0), rfl, by simp [labs, Sset_zero]⟩
  rw [← add_sum_erase _ _ horig, deg_origin] at hsum
  have hrest : Even (∑ R ∈ (H.image cell).erase (0, 0, []), deg (l := l) R.1 R.2.1 R.2.2) := by
    refine even_sum _ fun R hR => ?_
    obtain ⟨hne, hR⟩ := mem_erase.1 hR
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hR
    have hv := ((hH x).1 hx).1
    have hn : 1 ≤ x.π.length := by
      by_contra h0
      obtain ⟨h1, h2, h3⟩ := eq_origin_of_length hv (by omega)
      exact hne (by simp [cell, h1, h2, h3])
    exact even_deg _ _ _ hv hn (hnc _ _ _ hv)
  rw [hsum] at heven
  exact (Nat.not_even_iff_odd.2 (Even.one_add hrest)) heven

/-- **Tucker-type lemma**, grid-point form: two points of the grid cube `{-M,…,M}^C` at
`ℓ^∞`-distance at most `1` carry complementary labels. -/
theorem exists_complementary_pair (hM : 1 ≤ M)
    (hl : ∀ x : C → ℤ, (∀ c, |x c| ≤ M) → ∀ c, |x c| = M →
      l (Φ.act (Φ.blk c) x) = Φ.lact (Φ.blk c) (l x)) :
    ∃ x y : C → ℤ, (∀ c, |x c| ≤ M) ∧ (∀ c, |y c| ≤ M) ∧ (∀ c, |x c - y c| ≤ 1) ∧
      ∃ c, l x = (c, true) ∧ l y = (c, false) := by
  obtain ⟨s, b, π, hv, i, -, j, -, c, hi, hj⟩ := exists_complementary hM hl
  exact ⟨_, _, abs_vert_le (by omega) hv i, abs_vert_le (by omega) hv j,
    abs_vert_sub_le s b π hv.1 i j, c, hi, hj⟩

end Waist.Tucker
