module

public import FlatDurer.Blueprint

public section

/-!
# Forest: the abstract stacking step

We prove, along the stacking order of the template, that for every edge predicate `T` under which
the faces are connected there is a rim-rooted forest whose non-parent interior edges are hinges.

Connectivity is used in *cut form* (`CutConn`): every proper nonempty set of faces is left
through a `T`-edge.  One stacking step inserts a vertex `t` into a face `g = (a, b, c)` of `F'`,
giving `F`.  The induction step (`step`) distinguishes how many spokes `t a`, `t b`, `t c` are
hinges; a new face whose two spokes are both cut hangs on its outer edge only, and that edge is
then forced to be a parent edge in the smaller disk (`cross`, `pendant`), after which the forest is
modified locally (`modify`).
-/

namespace FlatDurer
namespace Forest

/-- `u v` is an edge of a face of `F`. -/
@[expose] def FEdge (F : List (ℕ × ℕ × ℕ)) (u v : ℕ) : Prop :=
  ∃ x ∈ F, u ≠ v ∧ tmem u x ∧ tmem v x

/-- A hinge in either orientation. -/
@[expose] def Hg (T : ℕ → ℕ → Prop) (u v : ℕ) : Prop := T u v ∨ T v u

/-- Two faces share an edge `u v` with `T u v`. -/
@[expose] def Adj (T : ℕ → ℕ → Prop) (x y : ℕ × ℕ × ℕ) : Prop :=
  ∃ u v, u ≠ v ∧ tmem u x ∧ tmem v x ∧ tmem u y ∧ tmem v y ∧ T u v

/-- Cut form of face connectivity. -/
@[expose] def CutConn (F : List (ℕ × ℕ × ℕ)) (T : ℕ → ℕ → Prop) : Prop :=
  ∀ Φ : ℕ × ℕ × ℕ → Prop, (∃ x ∈ F, Φ x) → (∃ y ∈ F, ¬ Φ y) →
    ∃ x ∈ F, ∃ y ∈ F, Φ x ∧ ¬ Φ y ∧ Adj T x y

/-- Parent edge, for the interior vertices `3 ≤ v < n`. -/
@[expose] def PE (n : ℕ) (par : ℕ → ℕ) (u v : ℕ) : Prop :=
  (3 ≤ u ∧ u < n ∧ par u = v) ∨ (3 ≤ v ∧ v < n ∧ par v = u)

/-- `par`, `ht` form a rim forest of `F` (interior vertices `3 ≤ v < n`) whose non-parent
interior edges are `T`-hinges. -/
@[expose] def Good (F : List (ℕ × ℕ × ℕ)) (n : ℕ) (T : ℕ → ℕ → Prop) (par ht : ℕ → ℕ) : Prop :=
  (∀ v, 3 ≤ v → v < n → FEdge F v (par v) ∧ ht (par v) < ht v) ∧
  (∀ u v, FEdge F u v → ¬ (u < 3 ∧ v < 3) → ¬ PE n par u v → Hg T u v)

/-- The forest statement for the disk `F` with interior vertices `3 ≤ v < n`. -/
@[expose] def Pgood (F : List (ℕ × ℕ × ℕ)) (n : ℕ) : Prop :=
  ∀ T, CutConn F T → ∃ par ht, Good F n T par ht

/-- The face `x` has the corners `a b c`. -/
@[expose] def GT (a b c : ℕ) (x : ℕ × ℕ × ℕ) : Prop := tmem a x ∧ tmem b x ∧ tmem c x

/-- `u v` is the unordered pair `a b`. -/
@[expose] def P2 (u v a b : ℕ) : Prop := (u = a ∧ v = b) ∨ (u = b ∧ v = a)

theorem GT_rot (a b c : ℕ) (x : ℕ × ℕ × ℕ) : GT b c a x ↔ GT a b c x := by
  unfold GT; tauto

theorem Hg_symm {T : ℕ → ℕ → Prop} {u v : ℕ} (h : Hg T u v) : Hg T v u := by
  unfold Hg at *; tauto

theorem Adj_symm {T : ℕ → ℕ → Prop} {x y : ℕ × ℕ × ℕ} (h : Adj T x y) : Adj T y x := by
  obtain ⟨u, v, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨u, v, h1, h4, h5, h2, h3, h6⟩

theorem tmem_triple {u p q r : ℕ} : tmem u (p, q, r) ↔ u = p ∨ u = q ∨ u = r := Iff.rfl

/-- Hypotheses on one stacking step: `F` arises from `F'` by inserting `t` into the face with
corners `a b c`. -/
structure StepHyp (F' F : List (ℕ × ℕ × ℕ)) (t a b c : ℕ) : Prop where
  mem : ∀ x, x ∈ F ↔ (x ∈ F' ∧ ¬ GT a b c x) ∨ x = (a, b, t) ∨ x = (b, c, t) ∨ x = (c, a, t)
  g_mem : ∃ g ∈ F', GT a b c g
  g_sub : ∀ g ∈ F', GT a b c g → ∀ u, tmem u g → u = a ∨ u = b ∨ u = c
  g_uniq : ∀ x ∈ F', ∀ y ∈ F', GT a b c x → GT a b c y → x = y
  fresh : ∀ x ∈ F', ¬ tmem t x
  hab : a ≠ b
  hbc : b ≠ c
  hca : c ≠ a
  hta : t ≠ a
  htb : t ≠ b
  htc : t ≠ c
  t3 : 3 ≤ t
  uniqAB : ∀ x ∈ F', ∀ y ∈ F', ¬ GT a b c x → ¬ GT a b c y →
    tmem a x → tmem b x → tmem a y → tmem b y → x = y
  uniqBC : ∀ x ∈ F', ∀ y ∈ F', ¬ GT a b c x → ¬ GT a b c y →
    tmem b x → tmem c x → tmem b y → tmem c y → x = y
  uniqCA : ∀ x ∈ F', ∀ y ∈ F', ¬ GT a b c x → ¬ GT a b c y →
    tmem c x → tmem a x → tmem c y → tmem a y → x = y
  rimAB : a < 3 → b < 3 → ∀ x ∈ F', ¬ GT a b c x → tmem a x → tmem b x → False
  rimBC : b < 3 → c < 3 → ∀ x ∈ F', ¬ GT a b c x → tmem b x → tmem c x → False
  rimCA : c < 3 → a < 3 → ∀ x ∈ F', ¬ GT a b c x → tmem c x → tmem a x → False

namespace StepHyp

variable {F' F : List (ℕ × ℕ × ℕ)} {t a b c : ℕ}

theorem rot (h : StepHyp F' F t a b c) : StepHyp F' F t b c a where
  mem x := by rw [h.mem x, GT_rot a b c x]; tauto
  g_mem := by obtain ⟨g, hg, hgt⟩ := h.g_mem; exact ⟨g, hg, (GT_rot a b c g).2 hgt⟩
  g_sub g hg hgt u hu := by
    rcases h.g_sub g hg ((GT_rot a b c g).1 hgt) u hu with h1 | h1 | h1 <;> simp [h1]
  g_uniq x hx y hy h1 h2 := h.g_uniq x hx y hy ((GT_rot a b c x).1 h1) ((GT_rot a b c y).1 h2)
  fresh := h.fresh
  hab := h.hbc
  hbc := h.hca
  hca := h.hab
  hta := h.htb
  htb := h.htc
  htc := h.hta
  t3 := h.t3
  uniqAB x hx y hy h1 h2 := by
    rw [GT_rot] at h1 h2; exact h.uniqBC x hx y hy h1 h2
  uniqBC x hx y hy h1 h2 := by
    rw [GT_rot] at h1 h2; exact h.uniqCA x hx y hy h1 h2
  uniqCA x hx y hy h1 h2 := by
    rw [GT_rot] at h1 h2; exact h.uniqAB x hx y hy h1 h2
  rimAB h1 h2 x hx h3 := by rw [GT_rot] at h3; exact h.rimBC h1 h2 x hx h3
  rimBC h1 h2 x hx h3 := by rw [GT_rot] at h3; exact h.rimCA h1 h2 x hx h3
  rimCA h1 h2 x hx h3 := by rw [GT_rot] at h3; exact h.rimAB h1 h2 x hx h3

theorem new_mem (h : StepHyp F' F t a b c) :
    (a, b, t) ∈ F ∧ (b, c, t) ∈ F ∧ (c, a, t) ∈ F :=
  ⟨(h.mem _).2 (Or.inr (Or.inl rfl)), (h.mem _).2 (Or.inr (Or.inr (Or.inl rfl))),
    (h.mem _).2 (Or.inr (Or.inr (Or.inr rfl)))⟩

theorem old_mem (h : StepHyp F' F t a b c) {x : ℕ × ℕ × ℕ} (hx : x ∈ F') (hg : ¬ GT a b c x) :
    x ∈ F := (h.mem x).2 (Or.inl ⟨hx, hg⟩)

theorem edge_old (h : StepHyp F' F t a b c) {u v : ℕ} (he : FEdge F' u v) : FEdge F u v := by
  obtain ⟨x, hx, huv, hu, hv⟩ := he
  by_cases hg : GT a b c x
  · have hu' := h.g_sub x hx hg u hu
    have hv' := h.g_sub x hx hg v hv
    obtain ⟨h1, h2, h3⟩ := h.new_mem
    have hab := h.hab; have hbc := h.hbc; have hca := h.hca
    rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact ⟨_, h1, huv, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨_, h3, huv, Or.inr (Or.inl rfl), Or.inl rfl⟩
    · exact ⟨_, h1, huv, Or.inr (Or.inl rfl), Or.inl rfl⟩
    · exact absurd rfl huv
    · exact ⟨_, h2, huv, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨_, h3, huv, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨_, h2, huv, Or.inr (Or.inl rfl), Or.inl rfl⟩
    · exact absurd rfl huv
  · exact ⟨x, h.old_mem hx hg, huv, hu, hv⟩

theorem edge_fresh (h : StepHyp F' F t a b c) {u v : ℕ} (he : FEdge F' u v) : u ≠ t ∧ v ≠ t := by
  obtain ⟨x, hx, -, hu, hv⟩ := he
  constructor
  · rintro rfl; exact h.fresh x hx hu
  · rintro rfl; exact h.fresh x hx hv

theorem edge_spoke (h : StepHyp F' F t a b c) {x : ℕ} (hx : x = a ∨ x = b ∨ x = c) :
    FEdge F t x ∧ FEdge F x t := by
  obtain ⟨h1, h2, h3⟩ := h.new_mem
  have hta := h.hta; have htb := h.htb; have htc := h.htc
  rcases hx with rfl | rfl | rfl
  · exact ⟨⟨_, h1, hta, Or.inr (Or.inr rfl), Or.inl rfl⟩,
      ⟨_, h1, Ne.symm hta, Or.inl rfl, Or.inr (Or.inr rfl)⟩⟩
  · exact ⟨⟨_, h2, htb, Or.inr (Or.inr rfl), Or.inl rfl⟩,
      ⟨_, h2, Ne.symm htb, Or.inl rfl, Or.inr (Or.inr rfl)⟩⟩
  · exact ⟨⟨_, h3, htc, Or.inr (Or.inr rfl), Or.inl rfl⟩,
      ⟨_, h3, Ne.symm htc, Or.inl rfl, Or.inr (Or.inr rfl)⟩⟩

theorem g_edge (h : StepHyp F' F t a b c) {u v : ℕ} (huv : u ≠ v)
    (hu : u = a ∨ u = b ∨ u = c) (hv : v = a ∨ v = b ∨ v = c) : FEdge F' u v := by
  obtain ⟨g, hg, h1, h2, h3⟩ := h.g_mem
  refine ⟨g, hg, huv, ?_, ?_⟩
  · rcases hu with rfl | rfl | rfl <;> assumption
  · rcases hv with rfl | rfl | rfl <;> assumption

theorem edge_cases (h : StepHyp F' F t a b c) {u v : ℕ} (he : FEdge F u v) :
    FEdge F' u v ∨ (u = t ∧ (v = a ∨ v = b ∨ v = c)) ∨ (v = t ∧ (u = a ∨ u = b ∨ u = c)) := by
  obtain ⟨x, hx, huv, hu, hv⟩ := he
  rcases (h.mem x).1 hx with ⟨hx', -⟩ | rfl | rfl | rfl
  · exact Or.inl ⟨x, hx', huv, hu, hv⟩
  all_goals
    simp only [tmem_triple] at hu hv
    by_cases hut : u = t
    · right; left; refine ⟨hut, ?_⟩; omega
    by_cases hvt : v = t
    · right; right; refine ⟨hvt, ?_⟩; omega
    left; exact h.g_edge huv (by omega) (by omega)

end StepHyp

/-! ## Local modification of a forest -/

theorem modify {F' F : List (ℕ × ℕ × ℕ)} {t a b c : ℕ} (h : StepHyp F' F t a b c)
    {T T' : ℕ → ℕ → Prop} (hTT : ∀ u v, T' u v → T u v)
    {par' ht' : ℕ → ℕ} (hg : Good F' t T' par' ht') (p : ℕ) (hp : p = a ∨ p = b ∨ p = c)
    (Q : List ℕ)
    (hQ : ∀ q ∈ Q, (q = a ∨ q = b ∨ q = c) ∧ 3 ≤ q ∧ q < t ∧ ht' p < ht' q ∧ Hg T q (par' q))
    (hsp : ∀ x, (x = a ∨ x = b ∨ x = c) → x = p ∨ x ∈ Q ∨ Hg T t x) :
    ∃ par ht, Good F (t + 1) T par ht := by
  have hpt : p ≠ t := by
    have := h.hta; have := h.htb; have := h.htc; omega
  refine ⟨fun v => if v = t then p else if v ∈ Q then t else par' v,
    fun v => if v = t then 2 * ht' p + 1 else 2 * ht' v, ?_, ?_⟩
  · intro v hv3 hvt
    by_cases hv : v = t
    · simp only [hv, ↓reduceIte, hpt]
      exact ⟨(h.edge_spoke hp).1, by omega⟩
    by_cases hq : v ∈ Q
    · obtain ⟨hqa, -, -, hlt, -⟩ := hQ v hq
      simp only [hv, hq, ↓reduceIte]
      exact ⟨(h.edge_spoke hqa).2, by omega⟩
    · simp only [ite_eq_right hv, ite_eq_right hq]
      have hvt' : v < t := by omega
      obtain ⟨he, hlt⟩ := hg.1 v hv3 hvt'
      have := (h.edge_fresh he).2
      simp only [ite_eq_right this]
      exact ⟨h.edge_old he, by omega⟩
  · intro u v he hrim hpe
    rcases h.edge_cases he with he' | ⟨rfl, hv⟩ | ⟨rfl, hu⟩
    · obtain ⟨hut, hvt⟩ := h.edge_fresh he'
      by_cases hpe' : PE t par' u v
      · rcases hpe' with ⟨hu3, hut', hpu⟩ | ⟨hv3, hvt', hpv⟩
        · by_cases huQ : u ∈ Q
          · have := (hQ u huQ).2.2.2.2; rw [hpu] at this; exact this
          · exact absurd (Or.inl ⟨hu3, by omega, by simp only [ite_eq_right hut, ite_eq_right huQ, hpu]⟩) hpe
        · by_cases hvQ : v ∈ Q
          · have := (hQ v hvQ).2.2.2.2; rw [hpv] at this; exact Hg_symm this
          · exact absurd (Or.inr ⟨hv3, by omega, by simp only [ite_eq_right hvt, ite_eq_right hvQ, hpv]⟩) hpe
      · rcases hg.2 u v he' hrim hpe' with h1 | h1
        · exact Or.inl (hTT _ _ h1)
        · exact Or.inr (hTT _ _ h1)
    · rcases hsp v hv with rfl | hvQ | hH
      · exact absurd (Or.inl ⟨h.t3, by omega, by simp⟩) hpe
      · have hvt : v ≠ u := by have := h.hta; have := h.htb; have := h.htc; omega
        obtain ⟨-, hv3, hvlt, -, -⟩ := hQ v hvQ
        exact absurd (Or.inr ⟨hv3, by omega, by simp only [ite_eq_right hvt, ite_eq_left hvQ]⟩) hpe
      · exact hH
    · rcases hsp u hu with rfl | huQ | hH
      · exact absurd (Or.inr ⟨h.t3, by omega, by simp⟩) hpe
      · have hut : u ≠ v := by have := h.hta; have := h.htb; have := h.htc; omega
        obtain ⟨-, hu3, hult, -, -⟩ := hQ u huQ
        exact absurd (Or.inl ⟨hu3, by omega, by simp only [ite_eq_right hut, ite_eq_left huQ]⟩) hpe
      · exact Hg_symm hH

end Forest
end FlatDurer
