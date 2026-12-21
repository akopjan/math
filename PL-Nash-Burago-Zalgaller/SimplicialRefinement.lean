module

public import PolyhedralSubdivision

@[expose] public section

open Set Finset Geometry

namespace PL

section HyperplaneCut

/-- Linear order on `Option α` with `none < some a`. -/
def optLe {α : Type*} [LinearOrder α] : Option α → Option α → Prop
  | none, _ => true
  | some _, none => false
  | some a, some b => a ≤ b

lemma optLe_refl {α : Type*} [LinearOrder α] (x : Option α) : optLe x x := by
  cases x <;> simp [optLe]

lemma optLe_trans {α : Type*} [LinearOrder α] {x y z : Option α}
    (h1 : optLe x y) (h2 : optLe y z) : optLe x z := by
  cases x <;> cases y <;> cases z <;> simp [optLe] at h1 h2 ⊢
  exact le_trans h1 h2

lemma optLe_antisymm {α : Type*} [LinearOrder α] {x y : Option α}
    (h1 : optLe x y) (h2 : optLe y x) : x = y := by
  cases x <;> cases y <;> simp [optLe] at h1 h2 ⊢
  exact le_antisymm h1 h2

lemma optLe_total {α : Type*} [LinearOrder α] (x y : Option α) :
    optLe x y ∨ optLe y x := by
  cases x <;> cases y <;> simp [optLe]
  exact le_total _ _

/-- Product partial order on `α × Option β`. -/
def prodOptLe {α β : Type*} [LinearOrder α] [LinearOrder β]
    (p q : α × Option β) : Prop :=
  p.1 ≤ q.1 ∧ optLe p.2 q.2

def prodOptLt {α β : Type*} [LinearOrder α] [LinearOrder β]
    (p q : α × Option β) : Prop :=
  prodOptLe p q ∧ p ≠ q

/-- Northwest corner decomposition of two nonnegative measures with equal total mass
into a strictly increasing chain in `α × Option β` with positive weights. -/
theorem northwest_corner_exists {α β : Type*} [LinearOrder α] [LinearOrder β]
    [DecidableEq α] [DecidableEq β]
    (l₁ : List α) (hl₁ : l₁.Pairwise (· < ·))
    (l₂ : List (Option β)) (hl₂ : l₂.Pairwise (fun x y ↦ optLe x y ∧ x ≠ y))
    (a : α → ℝ) (b : Option β → ℝ)
    (ha : ∀ x ∈ l₁, 0 < a x) (hb : ∀ y ∈ l₂, 0 < b y)
    (heq : (l₁.map a).sum = (l₂.map b).sum) :
    ∃ (C : List (α × Option β)) (w : α × Option β → ℝ),
      C.Pairwise prodOptLt ∧
      (∀ p ∈ C, p.1 ∈ l₁ ∧ p.2 ∈ l₂ ∧ 0 < w p) ∧
      (∀ x ∈ l₁, ((C.filter (fun p ↦ p.1 == x)).map w).sum = a x) ∧
      (∀ y ∈ l₂, ((C.filter (fun p ↦ p.2 == y)).map w).sum = b y) := by
  suffices h : ∀ (n : ℕ) (l₁ : List α) (l₂ : List (Option β)),
      l₁.length + l₂.length ≤ n →
      l₁.Pairwise (· < ·) →
      l₂.Pairwise (fun x y ↦ optLe x y ∧ x ≠ y) →
      ∀ (a : α → ℝ) (b : Option β → ℝ),
      (∀ x ∈ l₁, 0 < a x) → (∀ y ∈ l₂, 0 < b y) →
      (l₁.map a).sum = (l₂.map b).sum →
      ∃ (C : List (α × Option β)) (w : α × Option β → ℝ),
        C.Pairwise prodOptLt ∧
        (∀ p ∈ C, p.1 ∈ l₁ ∧ p.2 ∈ l₂ ∧ 0 < w p) ∧
        (∀ x ∈ l₁, ((C.filter (fun p ↦ p.1 == x)).map w).sum = a x) ∧
        (∀ y ∈ l₂, ((C.filter (fun p ↦ p.2 == y)).map w).sum = b y) by
    exact h (l₁.length + l₂.length) l₁ l₂ le_rfl hl₁ hl₂ a b ha hb heq
  intro n
  induction n with
  | zero =>
    intro l₁ l₂ hn _ _ a b _ _ _
    have h1 : l₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : l₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h1 h2
    exact ⟨[], fun _ ↦ 0, by simp, by simp, by simp, by simp⟩
  | succ n ih =>
    intro l₁ l₂ hn hl₁ hl₂ a b ha hb heq
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => exact ⟨[], fun _ ↦ 0, by simp, by simp, by simp, by simp⟩
      | cons y ys =>
        simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons] at heq
        have hy : 0 < b y := hb y (by simp)
        have hys : 0 ≤ (ys.map b).sum :=
          List.sum_nonneg (fun r hr ↦ by
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
            exact (hb z (by simp [hz])).le)
        linarith
    | cons x xs =>
      cases l₂ with
      | nil =>
        simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at heq
        have hx : 0 < a x := ha x (by simp)
        have hxs : 0 ≤ (xs.map a).sum :=
          List.sum_nonneg (fun r hr ↦ by
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
            exact (ha z (by simp [hz])).le)
        linarith
      | cons y ys =>
        have hl₁' : xs.Pairwise (· < ·) := (List.pairwise_cons.mp hl₁).2
        have hx_lt : ∀ z ∈ xs, x < z := (List.pairwise_cons.mp hl₁).1
        have hl₂' : ys.Pairwise (fun u v ↦ optLe u v ∧ u ≠ v) := (List.pairwise_cons.mp hl₂).2
        have hy_lt : ∀ z ∈ ys, optLe y z ∧ y ≠ z := (List.pairwise_cons.mp hl₂).1
        have hax : 0 < a x := ha x (by simp)
        have hby : 0 < b y := hb y (by simp)
        rcases lt_trichotomy (a x) (b y) with hlt | heq_xy | hgt
        · -- Case a x < b y
          let b' : Option β → ℝ := fun z ↦ if z = y then b y - a x else b z
          have hb' : ∀ z ∈ y :: ys, 0 < b' z := by
            intro z hz
            simp only [List.mem_cons] at hz
            rcases hz with rfl | hzs
            · simp [b', hlt]
            · have hne : z ≠ y := (hy_lt z hzs).2.symm
              simp [b', hne, hb z (by simp [hzs])]
          have hsum' : (xs.map a).sum = ((y :: ys).map b').sum := by
            simp only [List.map_cons, List.sum_cons] at heq ⊢
            have hys_eq : ys.map b' = ys.map b := by
              apply List.map_congr_left
              intro z hz
              have hne : z ≠ y := (hy_lt z hz).2.symm
              simp [b', hne]
            rw [hys_eq]
            simp only [b', ↓reduceIte]
            linarith
          obtain ⟨C', w', hC'sort, hC'mem, hC'a, hC'b⟩ :=
            ih xs (y :: ys) (by simp at hn ⊢; omega) hl₁' hl₂ a b'
              (fun z hz ↦ ha z (by simp [hz])) hb' hsum'
          let w : α × Option β → ℝ := fun p ↦ if p = (x, y) then a x else w' p
          refine ⟨(x, y) :: C', w, ?_, ?_, ?_, ?_⟩
          · rw [List.pairwise_cons]
            refine ⟨fun p hp ↦ ?_, hC'sort⟩
            obtain ⟨hp1, hp2, _⟩ := hC'mem p hp
            have h1 : x < p.1 := hx_lt p.1 hp1
            have h2 : optLe y p.2 := by
              simp only [List.mem_cons] at hp2
              rcases hp2 with hpy | hpys
              · rw [hpy]; exact optLe_refl y
              · exact (hy_lt p.2 hpys).1
            exact ⟨⟨h1.le, h2⟩, fun heq_p ↦ by subst heq_p; exact h1.ne rfl⟩
          · intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hpC
            · exact ⟨by simp, by simp, by simp [w, hax]⟩
            · obtain ⟨hp1, hp2, hpw⟩ := hC'mem p hpC
              have hne : p ≠ (x, y) := fun heq_p ↦ by
                rw [heq_p] at hp1
                exact (hx_lt x hp1).ne rfl
              exact ⟨by simp [hp1], hp2, by simp [w, hne, hpw]⟩
          · intro z hz
            simp only [List.mem_cons] at hz
            rcases hz with rfl | hzs
            · have hfil : C'.filter (fun p ↦ p.1 == z) = [] := by
                rw [List.filter_eq_nil_iff]
                intro p hp
                have hp1 := (hC'mem p hp).1
                simp [(hx_lt p.1 hp1).ne']
              simp [hfil, w]
            · have hne : x ≠ z := (hx_lt z hzs).ne
              have hfil : ((x, y) :: C').filter (fun p ↦ p.1 == z) =
                  C'.filter (fun p ↦ p.1 == z) := by
                simp [hne]
              rw [hfil]
              have hw_eq : (C'.filter (fun p ↦ p.1 == z)).map w =
                  (C'.filter (fun p ↦ p.1 == z)).map w' := by
                apply List.map_congr_left
                intro p hp
                have hp1 := (hC'mem p (List.mem_filter.mp hp).1).1
                have hne_p : p ≠ (x, y) := fun heq_p ↦ by
                  rw [heq_p] at hp1; exact (hx_lt x hp1).ne rfl
                simp [w, hne_p]
              rw [hw_eq, hC'a z hzs]
          · intro z hz
            have hw_eq : (C'.filter (fun p ↦ p.2 == z)).map w =
                (C'.filter (fun p ↦ p.2 == z)).map w' := by
              apply List.map_congr_left
              intro p hp
              have hp1 := (hC'mem p (List.mem_filter.mp hp).1).1
              have hne_p : p ≠ (x, y) := fun heq_p ↦ by
                rw [heq_p] at hp1; exact (hx_lt x hp1).ne rfl
              simp [w, hne_p]
            simp only [List.mem_cons] at hz
            rcases hz with rfl | hzs
            · simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons,
                List.sum_cons, hw_eq, hC'b z (by simp), w, b']
              linarith
            · have hne : y ≠ z := (hy_lt z hzs).2
              simp only [List.filter_cons, beq_iff_eq, hne, ↓reduceIte, hw_eq,
                hC'b z (by simp [hzs]), b', hne.symm]
        · -- Case a x = b y
          obtain ⟨C', w', hC'sort, hC'mem, hC'a, hC'b⟩ :=
            ih xs ys (by simp at hn ⊢; omega) hl₁' hl₂' a b
              (fun z hz ↦ ha z (by simp [hz])) (fun z hz ↦ hb z (by simp [hz]))
              (by simp only [List.map_cons, List.sum_cons] at heq; linarith)
          let w : α × Option β → ℝ := fun p ↦ if p = (x, y) then a x else w' p
          refine ⟨(x, y) :: C', w, ?_, ?_, ?_, ?_⟩
          · rw [List.pairwise_cons]
            refine ⟨fun p hp ↦ ?_, hC'sort⟩
            obtain ⟨hp1, hp2, _⟩ := hC'mem p hp
            have h1 : x < p.1 := hx_lt p.1 hp1
            have h2 : optLe y p.2 := (hy_lt p.2 hp2).1
            exact ⟨⟨h1.le, h2⟩, fun heq_p ↦ by subst heq_p; exact h1.ne rfl⟩
          · intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hpC
            · exact ⟨by simp, by simp, by simp [w, hax]⟩
            · obtain ⟨hp1, hp2, hpw⟩ := hC'mem p hpC
              have hne : p ≠ (x, y) := fun heq_p ↦ by
                rw [heq_p] at hp1; exact (hx_lt x hp1).ne rfl
              exact ⟨by simp [hp1], by simp [hp2], by simp [w, hne, hpw]⟩
          · intro z hz
            have hw_eq : (C'.filter (fun p ↦ p.1 == z)).map w =
                (C'.filter (fun p ↦ p.1 == z)).map w' := by
              apply List.map_congr_left
              intro p hp
              have hp1 := (hC'mem p (List.mem_filter.mp hp).1).1
              have hne_p : p ≠ (x, y) := fun heq_p ↦ by
                rw [heq_p] at hp1; exact (hx_lt x hp1).ne rfl
              simp [w, hne_p]
            simp only [List.mem_cons] at hz
            rcases hz with rfl | hzs
            · have hfil : C'.filter (fun p ↦ p.1 == z) = [] := by
                rw [List.filter_eq_nil_iff]
                intro p hp
                simp [(hx_lt p.1 (hC'mem p hp).1).ne']
              simp [hfil, w]
            · have hne : x ≠ z := (hx_lt z hzs).ne
              simp [hne, hw_eq, hC'a z hzs]
          · intro z hz
            have hw_eq : (C'.filter (fun p ↦ p.2 == z)).map w =
                (C'.filter (fun p ↦ p.2 == z)).map w' := by
              apply List.map_congr_left
              intro p hp
              have hp2 := (hC'mem p (List.mem_filter.mp hp).1).2.1
              have hne_p : p ≠ (x, y) := fun heq_p ↦ by
                rw [heq_p] at hp2; exact (hy_lt y hp2).2 rfl
              simp [w, hne_p]
            simp only [List.mem_cons] at hz
            rcases hz with rfl | hzs
            · have hfil : C'.filter (fun p ↦ p.2 == z) = [] := by
                rw [List.filter_eq_nil_iff]
                intro p hp
                simp [(hy_lt p.2 (hC'mem p hp).2.1).2.symm]
              simp [hfil, w, heq_xy]
            · have hne : y ≠ z := (hy_lt z hzs).2
              simp [hne, hw_eq, hC'b z hzs]

        · -- Case b y < a x
          let a' : α → ℝ := fun z ↦ if z = x then a x - b y else a z
          have ha' : ∀ z ∈ x :: xs, 0 < a' z := by
            intro z hz
            simp only [List.mem_cons] at hz
            rcases hz with rfl | hzs
            · simp [a', hgt]
            · have hne : z ≠ x := (hx_lt z hzs).ne'
              simp [a', hne, ha z (by simp [hzs])]
          have hsum' : ((x :: xs).map a').sum = (ys.map b).sum := by
            simp only [List.map_cons, List.sum_cons] at heq ⊢
            have hxs_eq : xs.map a' = xs.map a := by
              apply List.map_congr_left
              intro z hz
              have hne : z ≠ x := (hx_lt z hz).ne'
              simp [a', hne]
            rw [hxs_eq]
            simp only [a', ↓reduceIte]
            linarith
          obtain ⟨C', w', hC'sort, hC'mem, hC'a, hC'b⟩ :=
            ih (x :: xs) ys (by simp at hn ⊢; omega) hl₁ hl₂' a' b
              ha' (fun z hz ↦ hb z (by simp [hz])) hsum'
          let w : α × Option β → ℝ := fun p ↦ if p = (x, y) then b y else w' p
          refine ⟨(x, y) :: C', w, ?_, ?_, ?_, ?_⟩
          · rw [List.pairwise_cons]
            refine ⟨fun p hp ↦ ?_, hC'sort⟩
            obtain ⟨hp1, hp2, _⟩ := hC'mem p hp
            have h1 : x ≤ p.1 := by
              simp only [List.mem_cons] at hp1
              rcases hp1 with hpx | hpxs
              · rw [hpx]
              · exact (hx_lt p.1 hpxs).le
            have h2 : optLe y p.2 ∧ y ≠ p.2 := hy_lt p.2 hp2
            exact ⟨⟨h1, h2.1⟩, fun heq_p ↦ by subst heq_p; exact h2.2 rfl⟩
          · intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hpC
            · exact ⟨by simp, by simp, by simp [w, hby]⟩
            · obtain ⟨hp1, hp2, hpw⟩ := hC'mem p hpC
              have hne : p ≠ (x, y) := fun heq_p ↦ by
                rw [heq_p] at hp2; exact (hy_lt y hp2).2 rfl
              exact ⟨hp1, by simp [hp2], by simp [w, hne, hpw]⟩
          · intro z hz
            have hw_eq : (C'.filter (fun p ↦ p.1 == z)).map w =
                (C'.filter (fun p ↦ p.1 == z)).map w' := by
              apply List.map_congr_left
              intro p hp
              have hp2 := (hC'mem p (List.mem_filter.mp hp).1).2.1
              have hne_p : p ≠ (x, y) := fun heq_p ↦ by
                rw [heq_p] at hp2; exact (hy_lt y hp2).2 rfl
              simp [w, hne_p]
            simp only [List.mem_cons] at hz
            rcases hz with rfl | hzs
            · simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons,
                List.sum_cons, hw_eq, hC'a z (by simp), w, a']
              linarith
            · have hne : x ≠ z := (hx_lt z hzs).ne
              simp only [List.filter_cons, beq_iff_eq, hne, ↓reduceIte, hw_eq,
                hC'a z (by simp [hzs]), a', hne.symm]
          · intro z hz
            have hw_eq : (C'.filter (fun p ↦ p.2 == z)).map w =
                (C'.filter (fun p ↦ p.2 == z)).map w' := by
              apply List.map_congr_left
              intro p hp
              have hp2 := (hC'mem p (List.mem_filter.mp hp).1).2.1
              have hne_p : p ≠ (x, y) := fun heq_p ↦ by
                rw [heq_p] at hp2; exact (hy_lt y hp2).2 rfl
              simp [w, hne_p]
            simp only [List.mem_cons] at hz
            rcases hz with rfl | hzs
            · have hfil : C'.filter (fun p ↦ p.2 == z) = [] := by
                rw [List.filter_eq_nil_iff]
                intro p hp
                simp [(hy_lt p.2 (hC'mem p hp).2.1).2.symm]
              simp [hfil, w]
            · have hne : y ≠ z := (hy_lt z hzs).2
              simp [hne, hw_eq, hC'b z hzs]

/-- Uniqueness of the northwest corner decomposition. -/
theorem northwest_corner_unique {α β : Type*} [LinearOrder α] [LinearOrder β]
    [DecidableEq α] [DecidableEq β]
    (C₁ C₂ : List (α × Option β)) (w₁ w₂ : α × Option β → ℝ)
    (hC₁ : C₁.Pairwise prodOptLt) (hC₂ : C₂.Pairwise prodOptLt)
    (hw₁ : ∀ p ∈ C₁, 0 < w₁ p) (hw₂ : ∀ p ∈ C₂, 0 < w₂ p)
    (ha : ∀ x : α, ((C₁.filter (fun p ↦ p.1 == x)).map w₁).sum =
                   ((C₂.filter (fun p ↦ p.1 == x)).map w₂).sum)
    (hb : ∀ y : Option β, ((C₁.filter (fun p ↦ p.2 == y)).map w₁).sum =
                          ((C₂.filter (fun p ↦ p.2 == y)).map w₂).sum) :
    C₁ = C₂ ∧ ∀ p ∈ C₁, w₁ p = w₂ p := by
  suffices h : ∀ (n : ℕ) (C₁ C₂ : List (α × Option β)),
      C₁.length + C₂.length ≤ n →
      C₁.Pairwise prodOptLt → C₂.Pairwise prodOptLt →
      (∀ p ∈ C₁, 0 < w₁ p) → (∀ p ∈ C₂, 0 < w₂ p) →
      (∀ x : α, ((C₁.filter (fun p ↦ p.1 == x)).map w₁).sum =
                ((C₂.filter (fun p ↦ p.1 == x)).map w₂).sum) →
      (∀ y : Option β, ((C₁.filter (fun p ↦ p.2 == y)).map w₁).sum =
                       ((C₂.filter (fun p ↦ p.2 == y)).map w₂).sum) →
      C₁ = C₂ ∧ ∀ p ∈ C₁, w₁ p = w₂ p by
    exact h (C₁.length + C₂.length) C₁ C₂ le_rfl hC₁ hC₂ hw₁ hw₂ ha hb
  intro n
  induction n with
  | zero =>
    intro C₁ C₂ hn _ _ _ _ _ _
    have h1 : C₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : C₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h1 h2; exact ⟨rfl, by simp⟩
  | succ n ih =>
    intro C₁ C₂ hn hC₁ hC₂ hw₁ hw₂ ha hb
    cases C₁ with
    | nil =>
      cases C₂ with
      | nil => exact ⟨rfl, by simp⟩
      | cons p₂ C₂' =>
        have hsum := ha p₂.1
        simp only [List.filter_nil, List.map_nil, List.sum_nil, List.filter_cons,
          beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons] at hsum
        have hpos := hw₂ p₂ (by simp)
        have hnonneg : 0 ≤ ((C₂'.filter (fun p ↦ p.1 == p₂.1)).map w₂).sum :=
          List.sum_nonneg (fun r hr ↦ by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
            exact (hw₂ q (by simp [(List.mem_filter.mp hq).1])).le)
        linarith
    | cons p₁ C₁' =>
      cases C₂ with
      | nil =>
        have hsum := ha p₁.1
        simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons,
          List.sum_cons, List.filter_nil, List.map_nil, List.sum_nil] at hsum
        have hpos := hw₁ p₁ (by simp)
        have hnonneg : 0 ≤ ((C₁'.filter (fun p ↦ p.1 == p₁.1)).map w₁).sum :=
          List.sum_nonneg (fun r hr ↦ by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
            exact (hw₁ q (by simp [(List.mem_filter.mp hq).1])).le)
        linarith
      | cons p₂ C₂' =>
        have h1_tail := (List.pairwise_cons.mp hC₁).2
        have h1_head := (List.pairwise_cons.mp hC₁).1
        have h2_tail := (List.pairwise_cons.mp hC₂).2
        have h2_head := (List.pairwise_cons.mp hC₂).1
        -- First show p₁.1 = p₂.1
        have hp1_le : p₁.1 ≤ p₂.1 := by
          by_contra hgt
          push_neg at hgt
          have hsum := ha p₂.1
          have hfil : ((p₁ :: C₁').filter (fun p ↦ p.1 == p₂.1)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro q hq
            simp only [List.mem_cons] at hq
            rcases hq with rfl | hq'
            · simp [hgt.ne']
            · have := (h1_head q hq').1.1
              simp [(hgt.trans_le this).ne']
          rw [hfil] at hsum
          simp only [List.map_nil, List.sum_nil, List.filter_cons, beq_self_eq_true,
            ↓reduceIte, List.map_cons, List.sum_cons] at hsum
          have hpos := hw₂ p₂ (by simp)
          have hnonneg : 0 ≤ ((C₂'.filter (fun p ↦ p.1 == p₂.1)).map w₂).sum :=
            List.sum_nonneg (fun r hr ↦ by
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
              exact (hw₂ q (by simp [(List.mem_filter.mp hq).1])).le)
          linarith
        have hp2_le : p₂.1 ≤ p₁.1 := by
          by_contra hgt
          push_neg at hgt
          have hsum := ha p₁.1
          have hfil : ((p₂ :: C₂').filter (fun p ↦ p.1 == p₁.1)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro q hq
            simp only [List.mem_cons] at hq
            rcases hq with rfl | hq'
            · simp [hgt.ne']
            · have := (h2_head q hq').1.1
              simp [(hgt.trans_le this).ne']
          rw [hfil] at hsum
          simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons,
            List.sum_cons, List.map_nil, List.sum_nil] at hsum
          have hpos := hw₁ p₁ (by simp)
          have hnonneg : 0 ≤ ((C₁'.filter (fun p ↦ p.1 == p₁.1)).map w₁).sum :=
            List.sum_nonneg (fun r hr ↦ by
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
              exact (hw₁ q (by simp [(List.mem_filter.mp hq).1])).le)
          linarith
        have hfsteq : p₁.1 = p₂.1 := le_antisymm hp1_le hp2_le
        -- Next show p₁.2 = p₂.2
        have hp1_le2 : optLe p₁.2 p₂.2 := by
          by_contra hnot
          have hlt : optLe p₂.2 p₁.2 ∧ p₂.2 ≠ p₁.2 :=
            ⟨(optLe_total p₁.2 p₂.2).resolve_left hnot, fun h ↦ hnot (h ▸ optLe_refl _)⟩
          have hsum := hb p₂.2
          have hfil : ((p₁ :: C₁').filter (fun p ↦ p.2 == p₂.2)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro q hq
            simp only [List.mem_cons] at hq
            rcases hq with rfl | hq'
            · simp [hlt.2.symm]
            · have hq2 := (h1_head q hq').1.2
              have hne : q.2 ≠ p₂.2 := fun h ↦ by
                rw [h] at hq2
                exact hlt.2 (optLe_antisymm hlt.1 hq2)
              simp [hne]
          rw [hfil] at hsum
          simp only [List.map_nil, List.sum_nil, List.filter_cons, beq_self_eq_true,
            ↓reduceIte, List.map_cons, List.sum_cons] at hsum
          have hpos := hw₂ p₂ (by simp)
          have hnonneg : 0 ≤ ((C₂'.filter (fun p ↦ p.2 == p₂.2)).map w₂).sum :=
            List.sum_nonneg (fun r hr ↦ by
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
              exact (hw₂ q (by simp [(List.mem_filter.mp hq).1])).le)
          linarith
        have hp2_le2 : optLe p₂.2 p₁.2 := by
          by_contra hnot
          have hlt : optLe p₁.2 p₂.2 ∧ p₁.2 ≠ p₂.2 :=
            ⟨(optLe_total p₂.2 p₁.2).resolve_left hnot, fun h ↦ hnot (h ▸ optLe_refl _)⟩
          have hsum := hb p₁.2
          have hfil : ((p₂ :: C₂').filter (fun p ↦ p.2 == p₁.2)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro q hq
            simp only [List.mem_cons] at hq
            rcases hq with rfl | hq'
            · simp [hlt.2.symm]
            · have hq2 := (h2_head q hq').1.2
              have hne : q.2 ≠ p₁.2 := fun h ↦ by
                rw [h] at hq2
                exact hlt.2 (optLe_antisymm hlt.1 hq2)
              simp [hne]
          rw [hfil] at hsum
          simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons,
            List.sum_cons, List.map_nil, List.sum_nil] at hsum
          have hpos := hw₁ p₁ (by simp)
          have hnonneg : 0 ≤ ((C₁'.filter (fun p ↦ p.2 == p₁.2)).map w₁).sum :=
            List.sum_nonneg (fun r hr ↦ by
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
              exact (hw₁ q (by simp [(List.mem_filter.mp hq).1])).le)
          linarith
        have hsndeq : p₁.2 = p₂.2 := optLe_antisymm hp1_le2 hp2_le2
        have hpeq : p₁ = p₂ := Prod.ext hfsteq hsndeq
        subst hpeq
        -- Either C' has no element with .1 = p₁.1, or no element with .2 = p₁.2
        have htrich (C' : List (α × Option β)) (hC' : C'.Pairwise prodOptLt)
            (hhead : ∀ q ∈ C', prodOptLt p₁ q) :
            (C'.filter (fun p ↦ p.1 == p₁.1) = []) ∨
            (C'.filter (fun p ↦ p.2 == p₁.2) = []) := by
          cases C' with
          | nil => left; simp
          | cons q qs =>
            have hq := hhead q (by simp)
            have hq_tail := (List.pairwise_cons.mp hC').1
            by_cases h1 : q.1 = p₁.1
            · right
              have hq2 : q.2 ≠ p₁.2 := fun h ↦ hq.2 (Prod.ext h1 h).symm
              rw [List.filter_eq_nil_iff]
              intro r hr
              simp only [List.mem_cons] at hr
              rcases hr with rfl | hrs
              · simp [hq2]
              · have hrq := (hq_tail r hrs).1.2
                have hne : r.2 ≠ p₁.2 := fun h ↦ by
                  rw [h] at hrq
                  exact hq2 (optLe_antisymm hrq hq.1.2)
                simp [hne]
            · left
              have hq1 : p₁.1 < q.1 := lt_of_le_of_ne hq.1.1 (Ne.symm h1)
              rw [List.filter_eq_nil_iff]
              intro r hr
              simp only [List.mem_cons] at hr
              rcases hr with rfl | hrs
              · simp [h1]
              · have hrq := (hq_tail r hrs).1.1
                simp [(hq1.trans_le hrq).ne']
        -- From htrich on C₁' and C₂', deduce w₁ p₁ = w₂ p₁
        have hw_eq : w₁ p₁ = w₂ p₁ := by
          have ha1 := ha p₁.1
          have hb1 := hb p₁.2
          simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons,
            List.sum_cons] at ha1 hb1
          have hnonneg₁ : 0 ≤ ((C₁'.filter (fun p ↦ p.1 == p₁.1)).map w₁).sum :=
            List.sum_nonneg (fun r hr ↦ by
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
              exact (hw₁ q (by simp [(List.mem_filter.mp hq).1])).le)
          have hnonneg₂ : 0 ≤ ((C₂'.filter (fun p ↦ p.1 == p₁.1)).map w₂).sum :=
            List.sum_nonneg (fun r hr ↦ by
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
              exact (hw₂ q (by simp [(List.mem_filter.mp hq).1])).le)
          have hnonneg₁' : 0 ≤ ((C₁'.filter (fun p ↦ p.2 == p₁.2)).map w₁).sum :=
            List.sum_nonneg (fun r hr ↦ by
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
              exact (hw₁ q (by simp [(List.mem_filter.mp hq).1])).le)
          have hnonneg₂' : 0 ≤ ((C₂'.filter (fun p ↦ p.2 == p₁.2)).map w₂).sum :=
            List.sum_nonneg (fun r hr ↦ by
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
              exact (hw₂ q (by simp [(List.mem_filter.mp hq).1])).le)
          rcases htrich C₁' h1_tail h1_head with h1a | h1b <;>
          rcases htrich C₂' h2_tail h2_head with h2a | h2b
          · rw [h1a, h2a] at ha1; simp at ha1; exact ha1
          · rw [h1a] at ha1; rw [h2b] at hb1; simp at ha1 hb1; linarith
          · rw [h1b] at hb1; rw [h2a] at ha1; simp at ha1 hb1; linarith
          · rw [h1b, h2b] at hb1; simp at hb1; exact hb1
        -- Now apply IH to C₁' and C₂'
        have ha' : ∀ x : α, ((C₁'.filter (fun p ↦ p.1 == x)).map w₁).sum =
                            ((C₂'.filter (fun p ↦ p.1 == x)).map w₂).sum := by
          intro x
          have hax := ha x
          by_cases hx : p₁.1 = x
          · subst hx
            simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons,
              List.sum_cons] at hax
            linarith
          · simp only [List.filter_cons, beq_iff_eq, hx, ↓reduceIte] at hax
            exact hax
        have hb' : ∀ y : Option β, ((C₁'.filter (fun p ↦ p.2 == y)).map w₁).sum =
                                   ((C₂'.filter (fun p ↦ p.2 == y)).map w₂).sum := by
          intro y
          have hby := hb y
          by_cases hy : p₁.2 = y
          · subst hy
            simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons,
              List.sum_cons] at hby
            linarith
          · simp only [List.filter_cons, beq_iff_eq, hy, ↓reduceIte] at hby
            exact hby
        obtain ⟨hCeq, hweq⟩ := ih C₁' C₂' (by simp at hn ⊢; omega) h1_tail h2_tail
          (fun p hp ↦ hw₁ p (by simp [hp])) (fun p hp ↦ hw₂ p (by simp [hp])) ha' hb'
        refine ⟨by rw [hCeq], fun p hp ↦ ?_⟩
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact hw_eq
        · exact hweq p hp'

/-- The intersection point of segment `[u, w]` with `{x | h x = 0}` when `h u < 0 < h w`. -/
noncomputable def cutMid {m : ℕ} (h : 𝔼 m →ᵃ[ℝ] ℝ) (u w : 𝔼 m) : 𝔼 m :=
  (h w / (h w - h u)) • u + (-h u / (h w - h u)) • w

lemma cutMid_mem_segment {m : ℕ} (h : 𝔼 m →ᵃ[ℝ] ℝ) {u w : 𝔼 m}
    (hu : h u < 0) (hw : 0 < h w) :
    h (cutMid h u w) = 0 ∧
    0 < h w / (h w - h u) ∧ 0 < -h u / (h w - h u) ∧
    h w / (h w - h u) + -h u / (h w - h u) = 1 := by
  have hden : 0 < h w - h u := sub_pos.mpr (hu.trans hw)
  have h1 : 0 < h w / (h w - h u) := div_pos hw hden
  have h2 : 0 < -h u / (h w - h u) := div_pos (neg_pos.mpr hu) hden
  have hsum : h w / (h w - h u) + -h u / (h w - h u) = 1 := by
    field_simp [hden.ne']; ring
  refine ⟨?_, h1, h2, hsum⟩
  have hcomb : cutMid h u w =
      AffineMap.lineMap u w (-h u / (h w - h u)) := by
    simp only [cutMid, AffineMap.lineMap_apply_module]
    have hc : 1 - -h u / (h w - h u) = h w / (h w - h u) := by
      field_simp [hden.ne']; ring
    rw [hc]
  rw [hcomb, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
  field_simp [hden.ne']; ring

/-- Vertex of a negative-side simplex associated to `(u, y) : 𝔼 m × Option (𝔼 m)`. -/
noncomputable def cutVertex {m : ℕ} (h : 𝔼 m →ᵃ[ℝ] ℝ) (p : 𝔼 m × Option (𝔼 m)) : 𝔼 m :=
  match p.2 with
  | none => p.1
  | some w => cutMid h p.1 w

lemma cutVertex_mem_convexHull {m : ℕ} (h : 𝔼 m →ᵃ[ℝ] ℝ) {σ : Finset (𝔼 m)}
    {p : 𝔼 m × Option (𝔼 m)} (hp1 : p.1 ∈ σ) (hp2 : ∀ w, p.2 = some w → w ∈ σ)
    (hu : h p.1 < 0) (hw : ∀ w, p.2 = some w → 0 < h w) :
    cutVertex h p ∈ convexHull ℝ (σ : Set (𝔼 m)) := by
  rcases p with ⟨u, y⟩
  cases y with
  | none => exact subset_convexHull ℝ _ hp1
  | some w =>
    obtain ⟨_, h1, h2, hsum⟩ := cutMid_mem_segment h hu (hw w rfl)
    have hmem : cutMid h u w ∈ segment ℝ u w :=
      ⟨h w / (h w - h u), -h u / (h w - h u), h1.le, h2.le, hsum, rfl⟩
    exact (convex_convexHull ℝ (σ : Set (𝔼 m))).segment_subset
      (subset_convexHull ℝ _ hp1) (subset_convexHull ℝ _ (hp2 w rfl)) hmem

/-- Any `prodOptLt`-chain in `σ₋ × Option σ₊` together with `τ₀ ⊆ σ₀`
is affinely independent when `σ` is affinely independent. -/
theorem chain_affineIndependent {m : ℕ} (ord : LinearOrder (𝔼 m))
    (h : 𝔼 m →ᵃ[ℝ] ℝ) (σ : Finset (𝔼 m))
    (hσ : AffineIndependent ℝ ((↑) : σ → 𝔼 m))
    (τ₀ : Finset (𝔼 m)) (hτ₀ : τ₀ ⊆ σ) (hτ₀_zero : ∀ v ∈ τ₀, h v = 0)
    (C : List (𝔼 m × Option (𝔼 m))) (hC : C.Pairwise prodOptLt)
    (hC_mem : ∀ p ∈ C, p.1 ∈ σ ∧ h p.1 < 0 ∧ (∀ w, p.2 = some w → w ∈ σ ∧ 0 < h w)) :
    AffineIndependent ℝ (Sum.elim (fun v : τ₀ ↦ v.1)
      (fun i : Fin C.length ↦ cutVertex h C[i])) := by
  classical
  let f : (τ₀ ⊕ Fin C.length) → 𝔼 m :=
    Sum.elim (fun v : τ₀ ↦ v.1) (fun i : Fin C.length ↦ cutVertex h C[i])
  rw [affineIndependent_iff]
  intro s g hgsum hgvec
  let α : 𝔼 m → 𝔼 m → ℝ := fun u w ↦ h w / (h w - h u)
  let β : 𝔼 m → 𝔼 m → ℝ := fun u w ↦ -h u / (h w - h u)
  let coeff : (τ₀ ⊕ Fin C.length) → (σ → ℝ) := fun x v ↦
    match x with
    | Sum.inl v₀ => if v.1 = v₀.1 then 1 else 0
    | Sum.inr k =>
      match C[k].2 with
      | none => if v.1 = C[k].1 then 1 else 0
      | some w => (if v.1 = C[k].1 then α C[k].1 w else 0) +
                  (if v.1 = w then β C[k].1 w else 0)
  have hsum_ind (a : 𝔼 m) (ha : a ∈ σ) (c : ℝ) :
      (∑ v : σ, if v.1 = a then c else 0) = c := by
    have h1 : (fun v : σ ↦ if v.1 = a then c else 0) =
        (fun v : σ ↦ if v = ⟨a, ha⟩ then c else 0) := by
      ext v; simp [Subtype.ext_iff]
    rw [h1, Finset.sum_ite_eq']
    simp
  have hsum_ind_smul (a : 𝔼 m) (ha : a ∈ σ) (c : ℝ) :
      (∑ v : σ, (if v.1 = a then c else 0) • v.1) = c • a := by
    have h1 : (fun v : σ ↦ (if v.1 = a then c else 0) • v.1) =
        (fun v : σ ↦ if v = ⟨a, ha⟩ then c • a else 0) := by
      ext v; split_ifs with h1 h2 <;> simp_all [Subtype.ext_iff]
    rw [h1, Finset.sum_ite_eq']
    simp
  have hcoeff_sum : ∀ x, ∑ v : σ, coeff x v = 1 := by
    intro x
    cases x with
    | inl v₀ => exact hsum_ind v₀.1 (hτ₀ v₀.2) 1
    | inr k =>
      have hk := hC_mem C[k] (List.getElem_mem k.2)
      simp only [coeff]
      cases h2 : C[k].2 with
      | none => exact hsum_ind C[k].1 hk.1 1
      | some w =>
        have hw := hk.2.2 w h2
        obtain ⟨_, _, _, hsum⟩ := cutMid_mem_segment h hk.2.1 hw.2
        rw [Finset.sum_add_distrib, hsum_ind C[k].1 hk.1 _, hsum_ind w hw.1 _]
        simpa [α, β] using hsum
  have hcoeff_pt : ∀ x, ∑ v : σ, coeff x v • v.1 = f x := by
    intro x
    cases x with
    | inl v₀ =>
      simpa [coeff, f] using hsum_ind_smul v₀.1 (hτ₀ v₀.2) 1
    | inr k =>
      have hk := hC_mem C[k] (List.getElem_mem k.2)
      simp only [coeff, f, Sum.elim_inr, cutVertex]
      cases h2 : C[k].2 with
      | none => simpa using hsum_ind_smul C[k].1 hk.1 1
      | some w =>
        have hw := hk.2.2 w h2
        simp only [add_smul, Finset.sum_add_distrib]
        rw [hsum_ind_smul C[k].1 hk.1 _, hsum_ind_smul w hw.1 _]
        rfl
  -- Define induced weights `G : σ → ℝ`
  let G : σ → ℝ := fun v ↦ ∑ x ∈ s, g x * coeff x v
  have hGsum : ∑ v : σ, G v = 0 := by
    simp only [G]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hcoeff_sum, mul_one]
    exact hgsum
  have hGvec : ∑ v : σ, G v • v.1 = 0 := by
    calc ∑ v : σ, G v • v.1
        = ∑ v : σ, ∑ x ∈ s, (g x * coeff x v) • v.1 :=
          Finset.sum_congr rfl fun v _ ↦ by simp only [G, Finset.sum_smul]
      _ = ∑ x ∈ s, ∑ v : σ, g x • (coeff x v • v.1) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun v _ ↦ mul_smul _ _ _
      _ = ∑ x ∈ s, g x • f x :=
          Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.smul_sum, hcoeff_pt]
      _ = 0 := by simpa [f] using hgvec
  have hGzero : ∀ v : σ, G v = 0 := fun v ↦
    (affineIndependent_iff.mp hσ) Finset.univ G hGsum hGvec v (Finset.mem_univ v)
  -- Now prove g (Sum.inr k) = 0 for all k by downward induction on k
  have hginr : ∀ m' (k : Fin C.length), C.length - k.1 ≤ m' → Sum.inr k ∈ s → g (Sum.inr k) = 0 := by
    intro m'
    induction m' with
    | zero => intro k hk; omega
    | succ m' ih =>
      intro k hk hks
      have hk_mem := hC_mem C[k] (List.getElem_mem k.2)
      -- Helper: for any j > k, Sum.inr j ∈ s → g (Sum.inr j) = 0
      have hj_zero : ∀ j : Fin C.length, k.1 < j.1 → Sum.inr j ∈ s → g (Sum.inr j) = 0 :=
        fun j hkj hjs ↦ ih j (by omega) hjs
      -- Also for v ∈ τ₀, coeff (Sum.inl v) u = 0 whenever h u ≠ 0
      have hinl_zero : ∀ (v : τ₀) (u : σ), h u.1 ≠ 0 → coeff (Sum.inl v) u = 0 := by
        intro v u hu
        simp only [coeff]
        split_ifs with heq
        · exact absurd (heq ▸ hτ₀_zero v.1 v.2) hu
        · rfl
      cases h2 : C[k.1].2 with
      | none =>
        -- Look at u = ⟨C[k.1].1, hk_mem.1⟩
        let u : σ := ⟨C[k.1].1, hk_mem.1⟩
        have hGu := hGzero u
        have hsum_u : G u = g (Sum.inr k) := by
          dsimp [G]
          rw [← Finset.add_sum_erase s _ hks]
          have h1 : coeff (Sum.inr k) u = 1 := by simp [coeff, h2, u]
          have h2' : ∑ x ∈ s.erase (Sum.inr k), g x * coeff x u = 0 := by
            apply Finset.sum_eq_zero
            intro x hx
            have hne : x ≠ Sum.inr k := (Finset.mem_erase.mp hx).1
            cases x with
            | inl v => rw [hinl_zero v u hk_mem.2.1.ne, mul_zero]
            | inr j =>
              rcases lt_trichotomy j.1 k.1 with hlt | heq | hgt
              · have hp := List.pairwise_iff_getElem.mp hC j.1 k.1 j.2 k.2 hlt
                have hj2 : C[j.1].2 = none := by
                  cases hj_opt : C[j.1].2 with
                  | none => rfl
                  | some _ =>
                    have := hp.1.2
                    rw [hj_opt, h2] at this
                    simp [optLe] at this
                have hjne : C[j.1].1 ≠ C[k.1].1 := fun h_eq ↦ by
                  apply hp.2
                  exact Prod.ext h_eq (by rw [hj2, h2])
                simp [coeff, hj2, u, hjne.symm]
              · exact absurd (congrArg Sum.inr (Fin.ext heq)) hne
              · rw [hj_zero j hgt (Finset.mem_erase.mp hx).2, zero_mul]
          rw [h1, mul_one, h2', add_zero]
        linarith
      | some w =>
        -- Either no j < k has C[j.1].2 = some w, or no j < k has C[j.1].1 = C[k.1].1
        by_cases hex : ∃ j : Fin C.length, j.1 < k.1 ∧ C[j.1].2 = some w
        · -- Then no j < k has C[j.1].1 = C[k.1].1! Look at u = ⟨C[k.1].1, hk_mem.1⟩
          let u : σ := ⟨C[k.1].1, hk_mem.1⟩
          have hGu := hGzero u
          have hw_info := hk_mem.2.2 w (by simpa using h2)
          have huw : u.1 ≠ w := fun h_eq ↦ by
            have hklt : h C[k.1].1 < 0 := hk_mem.2.1
            have hwgt : 0 < h w := hw_info.2
            have heq' : C[k.1].1 = w := h_eq
            rw [heq'] at hklt
            linarith
          have hsum_u : G u = g (Sum.inr k) * α C[k.1].1 w := by
            dsimp [G]
            rw [← Finset.add_sum_erase s _ hks]
            have h1 : coeff (Sum.inr k) u = α C[k.1].1 w := by
              simp [coeff, h2, u, huw]
            have h2' : ∑ x ∈ s.erase (Sum.inr k), g x * coeff x u = 0 := by
              apply Finset.sum_eq_zero
              intro x hx
              have hne : x ≠ Sum.inr k := (Finset.mem_erase.mp hx).1
              cases x with
              | inl v => rw [hinl_zero v u hk_mem.2.1.ne, mul_zero]
              | inr j =>
                rcases lt_trichotomy j.1 k.1 with hlt | heq | hgt
                · obtain ⟨j₀, hj₀lt, hj₀w⟩ := hex
                  have hj_mem := hC_mem C[j] (List.getElem_mem j.2)
                  have hj_ne_u : C[j.1].1 ≠ C[k.1].1 := by
                    intro hju
                    rcases lt_trichotomy j.1 j₀.1 with h1' | h1' | h1'
                    · have hp := List.pairwise_iff_getElem.mp hC j.1 j₀.1 j.2 j₀.2 h1'
                      have hp0 := List.pairwise_iff_getElem.mp hC j₀.1 k.1 j₀.2 k.2 hj₀lt
                      have hne0 : C[j₀.1].1 ≠ C[k.1].1 := fun heq0 ↦
                        hp0.2 (Prod.ext heq0 (by rw [hj₀w, h2]))
                      exact hne0 (@le_antisymm _ ord.toPartialOrder _ _ hp0.1.1 (by rw [← hju]; exact hp.1.1))
                    · have hj0_eq : C[j.1] = C[j₀.1] := by simp [h1']
                      have hp0 := List.pairwise_iff_getElem.mp hC j₀.1 k.1 j₀.2 k.2 hj₀lt
                      exact hp0.2 (Prod.ext (by rw [← hju, ← hj0_eq]) (by rw [hj₀w, h2]))
                    · have hp := List.pairwise_iff_getElem.mp hC j₀.1 j.1 j₀.2 j.2 h1'
                      have hp0 := List.pairwise_iff_getElem.mp hC j.1 k.1 j.2 k.2 hlt
                      have hopt1 := hp.1.2
                      have hopt2 := hp0.1.2
                      rw [hj₀w] at hopt1
                      rw [h2] at hopt2
                      have hjw : C[j.1].2 = some w := by
                        cases hjj : C[j.1].2 with
                        | none => rw [hjj] at hopt1; simp [optLe] at hopt1
                        | some w' =>
                          rw [hjj] at hopt1 hopt2
                          simp [optLe] at hopt1 hopt2
                          have hw' : w' = w := @le_antisymm _ ord.toPartialOrder _ _ hopt2 hopt1
                          rw [hw']
                      exact hp0.2 (Prod.ext hju (by rw [hjw, h2]))
                  have hj_ne_w : ∀ w', C[j.1].2 = some w' → u.1 ≠ w' := by
                    intro w' hw' heq_uw
                    have hwgt := (hj_mem.2.2 w' (by simpa using hw')).2
                    have hklt : h C[k.1].1 < 0 := hk_mem.2.1
                    have heq' : C[k.1].1 = w' := heq_uw
                    rw [heq'] at hklt
                    linarith
                  cases hjj : C[j.1].2 with
                  | none => simp [coeff, hjj, u, hj_ne_u.symm]
                  | some w' => simp [coeff, hjj, u, hj_ne_u.symm, hj_ne_w w' hjj]
                · exact absurd (congrArg Sum.inr (Fin.ext heq)) hne
                · rw [hj_zero j hgt (Finset.mem_erase.mp hx).2, zero_mul]
            rw [h1, h2', add_zero]
          obtain ⟨_, hα_pos, _, _⟩ := cutMid_mem_segment h hk_mem.2.1 hw_info.2
          have hmul : g (Sum.inr k) * α C[k.1].1 w = 0 := by linarith
          exact (mul_eq_zero.mp hmul).resolve_right hα_pos.ne'
        · -- No j < k has C[j.1].2 = some w! Look at w_sub = ⟨w, hw_info.1⟩
          push_neg at hex
          have hw_info := hk_mem.2.2 w (by simpa using h2)
          let w_sub : σ := ⟨w, hw_info.1⟩
          have hGw := hGzero w_sub
          have huw : w_sub.1 ≠ C[k.1].1 := fun h_eq ↦ by
            have hklt : h C[k.1].1 < 0 := hk_mem.2.1
            have hwgt : 0 < h w := hw_info.2
            have : w_sub.1 = w := rfl
            rw [← this, h_eq] at hwgt
            linarith
          have hsum_w : G w_sub = g (Sum.inr k) * β C[k.1].1 w := by
            dsimp [G]
            rw [← Finset.add_sum_erase s _ hks]
            have h1 : coeff (Sum.inr k) w_sub = β C[k.1].1 w := by
              simp [coeff, h2, w_sub, huw]
            have h2' : ∑ x ∈ s.erase (Sum.inr k), g x * coeff x w_sub = 0 := by
              apply Finset.sum_eq_zero
              intro x hx
              have hne : x ≠ Sum.inr k := (Finset.mem_erase.mp hx).1
              cases x with
              | inl v => rw [hinl_zero v w_sub hw_info.2.ne', mul_zero]
              | inr j =>
                rcases lt_trichotomy j.1 k.1 with hlt | heq | hgt
                · have hj_mem := hC_mem C[j] (List.getElem_mem j.2)
                  have hj_ne_u : w_sub.1 ≠ C[j.1].1 := fun h_eq ↦ by
                    have hjlt : h C[j.1].1 < 0 := hj_mem.2.1
                    have hwgt : 0 < h w := hw_info.2
                    have : w_sub.1 = w := rfl
                    rw [← this, h_eq] at hwgt
                    linarith
                  cases hjj : C[j.1].2 with
                  | none => simp [coeff, hjj, w_sub, hj_ne_u]
                  | some w' =>
                    have hne_w : w_sub.1 ≠ w' := fun h_eq ↦ hex j hlt (by rw [hjj, ← h_eq])
                    simp [coeff, hjj, w_sub, hj_ne_u, hne_w]
                · exact absurd (congrArg Sum.inr (Fin.ext heq)) hne
                · rw [hj_zero j hgt (Finset.mem_erase.mp hx).2, zero_mul]
            rw [h1, h2', add_zero]
          obtain ⟨_, _, hβ_pos, _⟩ := cutMid_mem_segment h hk_mem.2.1 hw_info.2
          have hmul : g (Sum.inr k) * β C[k.1].1 w = 0 := by linarith
          exact (mul_eq_zero.mp hmul).resolve_right hβ_pos.ne'
  -- Finally, all g (Sum.inr k) = 0, so G v = g (Sum.inl v) for v ∈ τ₀
  intro i hi
  cases i with
  | inr k => exact hginr C.length k (by omega) hi
  | inl v =>
    let v_sub : σ := ⟨v.1, hτ₀ v.2⟩
    have hGv := hGzero v_sub
    have hsum_v : G v_sub = g (Sum.inl v) := by
      dsimp [G]
      rw [← Finset.add_sum_erase s _ hi]
      have h1 : coeff (Sum.inl v) v_sub = 1 := by simp [coeff, v_sub]
      have h2' : ∑ x ∈ s.erase (Sum.inl v), g x * coeff x v_sub = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hne : x ≠ Sum.inl v := (Finset.mem_erase.mp hx).1
        cases x with
        | inl v' =>
          have hvne : v_sub.1 ≠ v'.1 := fun heq ↦ hne (congrArg Sum.inl (Subtype.ext heq.symm))
          simp [coeff, hvne]
        | inr k =>
          rw [hginr C.length k (by omega) (Finset.mem_erase.mp hx).2, zero_mul]
      rw [h1, mul_one, h2', add_zero]
    linarith

lemma cutMid_neg {m : ℕ} (h : 𝔼 m →ᵃ[ℝ] ℝ) (u w : 𝔼 m) :
    cutMid (-h) w u = cutMid h u w := by
  change (-h u / (-h u - -h w)) • w + (-(-h w) / (-h u - -h w)) • u =
    (h w / (h w - h u)) • u + (-h u / (h w - h u)) • w
  have h1 : -h u / (-h u - -h w) = -h u / (h w - h u) := by ring
  have h2 : -(-h w) / (-h u - -h w) = h w / (h w - h u) := by ring
  rw [h1, h2, add_comm]

lemma cutVertex_neg_some {m : ℕ} (h : 𝔼 m →ᵃ[ℝ] ℝ) (u w : 𝔼 m) :
    cutVertex (-h) (w, some u) = cutVertex h (u, some w) :=
  cutMid_neg h u w

/-- A face of the negative-side cut of `σ` by `h`. -/
def isNegCutFace {m : ℕ} (ord : LinearOrder (𝔼 m)) (h : 𝔼 m →ᵃ[ℝ] ℝ)
    (σ s : Finset (𝔼 m)) : Prop :=
  ∃ (τ₀ : Finset (𝔼 m)) (C : List (𝔼 m × Option (𝔼 m))),
    τ₀ ⊆ σ ∧ (∀ v ∈ τ₀, h v = 0) ∧
    C.Pairwise prodOptLt ∧
    (∀ p ∈ C, p.1 ∈ σ ∧ h p.1 < 0 ∧ (∀ w, p.2 = some w → w ∈ σ ∧ 0 < h w)) ∧
    s = τ₀ ∪ (C.map (cutVertex h)).toFinset

lemma isNegCutFace_affineIndependent {m : ℕ} (ord : LinearOrder (𝔼 m))
    (h : 𝔼 m →ᵃ[ℝ] ℝ) {σ s : Finset (𝔼 m)}
    (hσ : AffineIndependent ℝ ((↑) : σ → 𝔼 m))
    (hs : isNegCutFace ord h σ s) :
    AffineIndependent ℝ ((↑) : s → 𝔼 m) := by
  classical
  obtain ⟨τ₀, C, hτ₀, hτ₀z, hC, hCmem, rfl⟩ := hs
  have hind := chain_affineIndependent ord h σ hσ τ₀ hτ₀ hτ₀z C hC hCmem
  let f : (τ₀ ⊕ Fin C.length) → 𝔼 m :=
    Sum.elim (fun v : τ₀ ↦ v.1) (fun i : Fin C.length ↦ cutVertex h C[i])
  have hsurj : ∀ x : (τ₀ ∪ (C.map (cutVertex h)).toFinset : Finset (𝔼 m)),
      ∃ y : τ₀ ⊕ Fin C.length, f y = x.1 := by
    intro ⟨x, hx⟩
    rcases Finset.mem_union.mp hx with hx0 | hxC
    · exact ⟨Sum.inl ⟨x, hx0⟩, rfl⟩
    · obtain ⟨p, hpC, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hxC)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpC
      exact ⟨Sum.inr ⟨i, hi⟩, rfl⟩
  choose g hg using hsurj
  have hginj : Function.Injective g := fun a b hab ↦ Subtype.ext (by rw [← hg a, ← hg b, hab])
  have hcomp : ((↑) : (τ₀ ∪ (C.map (cutVertex h)).toFinset : Finset (𝔼 m)) → 𝔼 m) = f ∘ g :=
    funext fun x ↦ (hg x).symm
  rw [hcomp]
  exact hind.comp_embedding ⟨g, hginj⟩

lemma isNegCutFace_down_closed {m : ℕ} (ord : LinearOrder (𝔼 m))
    (h : 𝔼 m →ᵃ[ℝ] ℝ) {σ s t : Finset (𝔼 m)}
    (hs : isNegCutFace ord h σ s) (hts : t ⊆ s) :
    isNegCutFace ord h σ t := by
  classical
  obtain ⟨τ₀, C, hτ₀, hτ₀z, hC, hCmem, rfl⟩ := hs
  refine ⟨τ₀ ∩ t, C.filter (fun p ↦ cutVertex h p ∈ t),
    Finset.inter_subset_left.trans hτ₀, fun v hv ↦ hτ₀z v (Finset.mem_inter.mp hv).1,
    hC.filter _, fun p hp ↦ hCmem p (List.mem_filter.mp hp).1, ?_⟩
  ext x
  simp only [Finset.mem_union, Finset.mem_inter, List.mem_toFinset, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · intro hx
    rcases Finset.mem_union.mp (hts hx) with hx0 | hxC
    · left; exact ⟨hx0, hx⟩
    · right
      obtain ⟨p, hpC, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hxC)
      exact ⟨p, ⟨hpC, hx⟩, rfl⟩
  · intro hx
    rcases hx with ⟨_, hx⟩ | ⟨p, ⟨_, hx⟩, rfl⟩ <;> exact hx

lemma isNegCutFace_convexHull_subset {m : ℕ} (ord : LinearOrder (𝔼 m))
    (h : 𝔼 m →ᵃ[ℝ] ℝ) {σ s : Finset (𝔼 m)}
    (hs : isNegCutFace ord h σ s) :
    convexHull ℝ (s : Set (𝔼 m)) ⊆ convexHull ℝ (σ : Set (𝔼 m)) := by
  obtain ⟨τ₀, C, hτ₀, _, _, hCmem, rfl⟩ := hs
  apply convexHull_min _ (convex_convexHull ℝ (σ : Set (𝔼 m)))
  intro x hx
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, List.mem_toFinset,
    List.mem_map] at hx
  rcases hx with hx0 | ⟨p, hpC, rfl⟩
  · exact subset_convexHull ℝ _ (hτ₀ hx0)
  · have hm := hCmem p hpC
    exact cutVertex_mem_convexHull h hm.1 (fun w hw ↦ (hm.2.2 w hw).1)
      hm.2.1 (fun w hw ↦ (hm.2.2 w hw).2)

lemma isNegCutFace_sign {m : ℕ} (ord : LinearOrder (𝔼 m))
    (h : 𝔼 m →ᵃ[ℝ] ℝ) {σ s : Finset (𝔼 m)}
    (hs : isNegCutFace ord h σ s) :
    ∀ x ∈ convexHull ℝ (s : Set (𝔼 m)), h x ≤ 0 := by
  obtain ⟨τ₀, C, _, hτ₀z, _, hCmem, rfl⟩ := hs
  intro x hx
  have hsub : convexHull ℝ ((τ₀ ∪ (C.map (cutVertex h)).toFinset : Finset (𝔼 m)) : Set (𝔼 m)) ⊆
      {y : 𝔼 m | h y ≤ 0} := by
    apply convexHull_min
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_union, List.mem_toFinset, List.mem_map] at hy
      rcases hy with hy0 | ⟨p, hpC, rfl⟩
      · exact (hτ₀z y hy0).le
      · have hm := hCmem p hpC
        cases hp2 : p.2 with
        | none => simp only [cutVertex, hp2]; exact hm.2.1.le
        | some w =>
          simp only [cutVertex, hp2]
          exact (cutMid_mem_segment h hm.2.1 (hm.2.2 w hp2).2).1.le
    · -- `{y | h y ≤ 0}` is convex since `h` is affine
      intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      change h (a • y₁ + b • y₂) ≤ 0
      have hcomb : h (a • y₁ + b • y₂) = a * h y₁ + b * h y₂ := by
        have := AffineMap.apply_lineMap h y₁ y₂ b
        -- Actually `h` is affine: `h (a • y₁ + b • y₂)` when `a + b = 1`
        have ha' : a = 1 - b := by linarith
        subst ha'
        have heq : (1 - b) • y₁ + b • y₂ = AffineMap.lineMap y₁ y₂ b := by
          simp [AffineMap.lineMap_apply_module]
        rw [heq, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
        ring
      change h y₁ ≤ 0 at hy₁
      change h y₂ ≤ 0 at hy₂
      rw [hcomb]
      nlinarith
  exact hsub hx

lemma affine_combo_sum_eq {m : ℕ} (h : 𝔼 m →ᵃ[ℝ] ℝ) (σ : Finset (𝔼 m))
    (c : 𝔼 m → ℝ) (hsum : ∑ v ∈ σ, c v = 1) :
    h (∑ v ∈ σ, c v • v) = ∑ v ∈ σ, c v * h v := by
  have hlin : ∀ x : 𝔼 m, h x = h.linear x + h 0 := fun x ↦ by
    have := h.map_vadd (0 : 𝔼 m) x
    simpa [vadd_eq_add] using this
  rw [hlin (∑ v ∈ σ, c v • v), map_sum]
  simp only [map_smul, smul_eq_mul]
  calc (∑ v ∈ σ, c v * h.linear v) + h 0
      = (∑ v ∈ σ, c v * h.linear v) + (∑ v ∈ σ, c v) * h 0 := by rw [hsum, one_mul]
    _ = ∑ v ∈ σ, c v * (h.linear v + h 0) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ ↦ by ring
    _ = ∑ v ∈ σ, c v * h v := Finset.sum_congr rfl fun v _ ↦ by rw [← hlin v]

private lemma list_sum_partition {α β M : Type} [BEq α] [LawfulBEq α] [AddCommMonoid M]
    (L : List β) (g : β → α) (f : β → M) (keys : List α) (hnd : keys.Nodup)
    (hmem : ∀ p ∈ L, g p ∈ keys) :
    (L.map f).sum = (keys.map fun k ↦ ((L.filter (fun p ↦ g p == k)).map f).sum).sum := by
  classical
  have hkeys : (keys.map fun k ↦ ((L.filter (fun p ↦ g p == k)).map f).sum).sum =
      ∑ k ∈ keys.toFinset, ((L.filter (fun p ↦ g p == k)).map f).sum :=
    (List.sum_toFinset _ hnd).symm
  rw [hkeys]; clear hkeys
  induction L with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun q hq ↦ hmem q (by simp [hq]))]
    have hp_mem : g p ∈ keys.toFinset := List.mem_toFinset.mpr (hmem p (by simp))
    have h2 : ∑ k ∈ keys.toFinset.erase (g p),
        ((List.filter (fun q ↦ g q == k) (p :: ps)).map f).sum =
        ∑ k ∈ keys.toFinset.erase (g p),
          ((List.filter (fun q ↦ g q == k) ps).map f).sum := by
      apply Finset.sum_congr rfl; intro k hk
      have hne : g p ≠ k := (Finset.mem_erase.mp hk).1.symm
      simp [List.filter_cons, hne]
    conv_rhs =>
      rw [← Finset.add_sum_erase keys.toFinset _ hp_mem, h2]
      simp [List.filter_cons]
    rw [← Finset.add_sum_erase keys.toFinset _ hp_mem]
    ac_rfl

/-- Every point `x ∈ convexHull ℝ σ` with `h x ≤ 0` lies in `convexHull ℝ s` for
some nonempty `isNegCutFace ord h σ s`. -/
lemma negCut_cover {m : ℕ} (ord : LinearOrder (𝔼 m)) (h : 𝔼 m →ᵃ[ℝ] ℝ)
    (σ : Finset (𝔼 m)) (x : 𝔼 m) (hx : x ∈ convexHull ℝ (σ : Set (𝔼 m)))
    (hle : h x ≤ 0) :
    ∃ s : Finset (𝔼 m), s.Nonempty ∧ isNegCutFace ord h σ s ∧
      x ∈ convexHull ℝ (s : Set (𝔼 m)) := by
  classical
  rw [Finset.convexHull_eq] at hx
  obtain ⟨c, hc0, hcsum, hcx⟩ := hx
  rw [Finset.centerMass_eq_of_sum_1 _ _ hcsum] at hcx
  simp only [id_eq] at hcx
  have hhx : h x = ∑ v ∈ σ, c v * h v := by
    rw [← hcx, affine_combo_sum_eq h σ c hcsum]
  let τ₀ := σ.filter (fun v ↦ h v = 0 ∧ 0 < c v)
  let σ_neg := σ.filter (fun v ↦ h v < 0 ∧ 0 < c v)
  let σ_pos := σ.filter (fun v ↦ 0 < h v ∧ 0 < c v)
  let A : ℝ := ∑ u ∈ σ_neg, c u * (-h u)
  let B : ℝ := ∑ w ∈ σ_pos, c w * h w
  have hAB : B ≤ A := by
    have hsplit : ∑ v ∈ σ, c v * h v =
        (∑ v ∈ τ₀, c v * h v) + (∑ u ∈ σ_neg, c u * h u) + (∑ w ∈ σ_pos, c w * h w) := by
      have hsub : σ.filter (fun v ↦ 0 < c v) = τ₀ ∪ σ_neg ∪ σ_pos := by
        ext v; simp only [Finset.mem_filter, Finset.mem_union, τ₀, σ_neg, σ_pos]
        constructor
        · rintro ⟨hv, hcv⟩
          rcases lt_trichotomy (h v) 0 with hlt | heq | hgt
          · left; right; exact ⟨hv, hlt, hcv⟩
          · left; left; exact ⟨hv, heq, hcv⟩
          · right; exact ⟨hv, hgt, hcv⟩
        · rintro ((⟨hv, _, hcv⟩ | ⟨hv, _, hcv⟩) | ⟨hv, _, hcv⟩) <;> exact ⟨hv, hcv⟩
      have hd1 : Disjoint τ₀ σ_neg := Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ by linarith
      have hd2 : Disjoint (τ₀ ∪ σ_neg) σ_pos := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ by linarith,
         Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ by linarith⟩
      have hzero : ∑ v ∈ σ, c v * h v = ∑ v ∈ σ.filter (fun v ↦ 0 < c v), c v * h v := by
        rw [← Finset.sum_filter_add_sum_filter_not σ (fun v ↦ 0 < c v)]
        have h0 : ∑ v ∈ σ.filter (fun v ↦ ¬0 < c v), c v * h v = 0 := by
          apply Finset.sum_eq_zero
          intro v hv
          have hv1 := (Finset.mem_filter.mp hv).1
          have hv2 := (Finset.mem_filter.mp hv).2
          have hcv : c v = 0 := le_antisymm (not_lt.mp hv2) (hc0 v hv1)
          simp [hcv]
        rw [h0, add_zero]
      rw [hzero, hsub, Finset.sum_union hd2, Finset.sum_union hd1]
    have hτz : ∑ v ∈ τ₀, c v * h v = 0 := by
      apply Finset.sum_eq_zero; intro v hv
      simp [(Finset.mem_filter.mp hv).2.1]
    have hAneg : A = -(∑ u ∈ σ_neg, c u * h u) := by
      simp [A, mul_neg, Finset.sum_neg_distrib]
    linarith [hhx]
  -- Now run northwest_corner_exists using ord.le explicitly
  have hsort_pairwise (S : Finset (𝔼 m)) :
      (S.sort ord.le).Pairwise ord.lt := by
    have hs : (S.sort ord.le).Pairwise ord.le := Finset.pairwise_sort S ord.le
    have hn : (S.sort ord.le).Nodup := S.sort_nodup ord.le
    rw [List.pairwise_iff_getElem] at hs ⊢
    intro i j hi hj hij
    have hle_ij := hs i j hi hj hij
    have hne_ij : (S.sort ord.le)[i] ≠ (S.sort ord.le)[j] :=
      fun heq ↦ hij.ne ((List.Nodup.getElem_inj_iff hn).mp heq)
    exact (ord.lt_iff_le_not_ge _ _).mpr ⟨hle_ij, fun hge ↦ hne_ij (ord.le_antisymm _ _ hle_ij hge)⟩
  let l₁ : List (𝔼 m) := σ_neg.sort ord.le
  let l₂_pos : List (Option (𝔼 m)) := (σ_pos.sort ord.le).map some
  let l₂ : List (Option (𝔼 m)) := if B < A then none :: l₂_pos else l₂_pos
  have hl₁ : l₁.Pairwise ord.lt := hsort_pairwise σ_neg
  have hl₂_pos : l₂_pos.Pairwise (fun x y ↦ @optLe _ ord x y ∧ x ≠ y) := by
    rw [List.pairwise_map]
    exact (hsort_pairwise σ_pos).imp (fun {a b} hab ↦
      ⟨((ord.lt_iff_le_not_ge _ _).mp hab).1,
       by intro heq; rw [Option.some.inj heq] at hab; exact ((ord.lt_iff_le_not_ge _ _).mp hab).2 (ord.le_refl _)⟩)
  have hl₂ : l₂.Pairwise (fun x y ↦ @optLe _ ord x y ∧ x ≠ y) := by
    dsimp [l₂]; split_ifs
    · rw [List.pairwise_cons]
      refine ⟨fun y hy ↦ ?_, hl₂_pos⟩
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hy
      exact ⟨by simp [optLe], by simp⟩
    · exact hl₂_pos
  let a : 𝔼 m → ℝ := fun u ↦ c u * (-h u)
  let b : Option (𝔼 m) → ℝ := fun y ↦
    match y with
    | none => A - B
    | some w => c w * h w
  have ha : ∀ u ∈ l₁, 0 < a u := by
    intro u hu
    have hu' := (Finset.mem_filter.mp ((Finset.mem_sort ord.le).mp hu)).2
    exact mul_pos hu'.2 (neg_pos.mpr hu'.1)
  have hb : ∀ y ∈ l₂, 0 < b y := by
    intro y hy
    dsimp [l₂] at hy
    split_ifs at hy with hlt
    · simp only [List.mem_cons] at hy
      rcases hy with rfl | hy'
      · simp [b, hlt]
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy'
        have hw' := (Finset.mem_filter.mp ((Finset.mem_sort ord.le).mp hw)).2
        exact mul_pos hw'.2 hw'.1
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
      have hw' := (Finset.mem_filter.mp ((Finset.mem_sort ord.le).mp hw)).2
      exact mul_pos hw'.2 hw'.1
  have hsum_sort {M : Type} [AddCommMonoid M] (S : Finset (𝔼 m)) (f : 𝔼 m → M) :
      ((S.sort ord.le).map f).sum = ∑ x ∈ S, f x := by
    have hnd : (S.sort ord.le).Nodup := S.sort_nodup ord.le
    rw [← List.sum_toFinset _ hnd]
    congr 1; ext x; simp [Finset.mem_sort]
  have heq_sum : (l₁.map a).sum = (l₂.map b).sum := by
    have h1 : (l₁.map a).sum = A := hsum_sort σ_neg a
    have h2 : (l₂_pos.map b).sum = B := by
      rw [List.map_map]
      exact hsum_sort σ_pos (fun w ↦ c w * h w)
    rw [h1]
    dsimp [l₂]; split_ifs with hlt
    · simp only [List.map_cons, List.sum_cons, b, h2]; ring
    · have : A = B := le_antisymm (not_lt.mp hlt) hAB
      rw [h2, this]
  obtain ⟨C, w, hCsort, hCmem, hCa, hCb⟩ :=
    @northwest_corner_exists (𝔼 m) (𝔼 m) ord ord _ _ l₁ hl₁ l₂ hl₂ a b ha hb heq_sum
  -- Build the simplex `s = τ₀ ∪ (C.map (cutVertex h)).toFinset`
  let s : Finset (𝔼 m) := τ₀ ∪ (C.map (cutVertex h)).toFinset
  have hCinfo : ∀ p ∈ C, p.1 ∈ σ ∧ h p.1 < 0 ∧ (∀ w', p.2 = some w' → w' ∈ σ ∧ 0 < h w') := by
    intro p hp
    obtain ⟨hp1, hp2, _⟩ := hCmem p hp
    have hp1' := Finset.mem_filter.mp ((Finset.mem_sort ord.le).mp hp1)
    refine ⟨hp1'.1, hp1'.2.1, fun w' hw' ↦ ?_⟩
    rw [hw'] at hp2
    have hw_mem : some w' ∈ l₂_pos := by
      dsimp [l₂] at hp2; split_ifs at hp2
      · exact (List.mem_cons.mp hp2).resolve_left (by simp)
      · exact hp2
    obtain ⟨w'', hw'', heqw⟩ := List.mem_map.mp hw_mem
    have : w'' = w' := Option.some.inj heqw
    subst this
    have hw''_f := Finset.mem_filter.mp ((Finset.mem_sort ord.le).mp hw'')
    exact ⟨hw''_f.1, hw''_f.2.1⟩
  have his : isNegCutFace ord h σ s :=
    ⟨τ₀, C, Finset.filter_subset _ _, fun v hv ↦ (Finset.mem_filter.mp hv).2.1,
     hCsort, hCinfo, rfl⟩
  -- Express `x` as a convex combination of `s`
  let w_pt : 𝔼 m × Option (𝔼 m) → ℝ := fun p ↦
    match p.2 with
    | none => w p / (-h p.1)
    | some w' => w p * (1 / (-h p.1) + 1 / h w')
  have hs_ne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hτe : τ₀ = ∅ := Finset.subset_empty.mp (hemp ▸ Finset.subset_union_left)
    have hCe : C = [] := by
      by_contra hne
      cases C with
      | nil => exact hne rfl
      | cons p ps =>
        have : cutVertex h p ∈ s := Finset.mem_union_right _ (List.mem_toFinset.mpr (by simp))
        rw [hemp] at this; simp at this
    have hσ_nege : σ_neg = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      have hu1 : u ∈ l₁ := (Finset.mem_sort ord.le).mpr hu
      have := hCa u hu1
      rw [hCe] at this; simp at this
      linarith [ha u hu1]
    have hσ_pose : σ_pos = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w' hw'
      have hw1 : some w' ∈ l₂ := by
        dsimp [l₂]; split_ifs
        · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w', (Finset.mem_sort ord.le).mpr hw', rfl⟩)
        · exact List.mem_map.mpr ⟨w', (Finset.mem_sort ord.le).mpr hw', rfl⟩
      have := hCb (some w') hw1
      rw [hCe] at this; simp at this
      linarith [hb (some w') hw1]
    have hsum0 : ∑ v ∈ σ, c v = 0 := by
      have hzero : ∑ v ∈ σ, c v = ∑ v ∈ σ.filter (fun v ↦ 0 < c v), c v := by
        rw [← Finset.sum_filter_add_sum_filter_not σ (fun v ↦ 0 < c v)]
        have h0 : ∑ v ∈ σ.filter (fun v ↦ ¬0 < c v), c v = 0 := by
          apply Finset.sum_eq_zero; intro v hv
          exact le_antisymm (not_lt.mp (Finset.mem_filter.mp hv).2) (hc0 v (Finset.mem_filter.mp hv).1)
        rw [h0, add_zero]
      rw [hzero]
      apply Finset.sum_eq_zero; intro v hv
      have hv' := Finset.mem_filter.mp hv
      rcases lt_trichotomy (h v) 0 with hlt | heq | hgt
      · have hmem : v ∈ σ_neg := Finset.mem_filter.mpr ⟨hv'.1, hlt, hv'.2⟩
        rw [hσ_nege] at hmem; simp at hmem
      · have hmem : v ∈ τ₀ := Finset.mem_filter.mpr ⟨hv'.1, heq, hv'.2⟩
        rw [hτe] at hmem; simp at hmem
      · have hmem : v ∈ σ_pos := Finset.mem_filter.mpr ⟨hv'.1, hgt, hv'.2⟩
        rw [hσ_pose] at hmem; simp at hmem
    linarith
  -- Now show x ∈ convexHull ℝ (s : Set (𝔼 m)) using Finset.convexHull_eq or centerMass
  have hx_mem : x ∈ convexHull ℝ (s : Set (𝔼 m)) := by
    -- We have x = ∑ v ∈ τ₀, c v • v + ∑ p ∈ C, w_pt p • cutVertex h p
    -- Since each term is a nonnegative scalar multiple of a point in `s`, and sum of weights = 1:
    let coeff_s : 𝔼 m → ℝ := fun z ↦
      (if z ∈ τ₀ then c z else 0) +
      ((C.filter (fun p ↦ cutVertex h p == z)).map w_pt).sum
    have hw_pt_pos : ∀ p ∈ C, 0 < w_pt p := by
      intro p hp
      have hm := hCinfo p hp
      have hwp := (hCmem p hp).2.2
      cases hp2 : p.2 with
      | none =>
        simp only [w_pt, hp2]
        exact div_pos hwp (neg_pos.mpr hm.2.1)
      | some w' =>
        simp only [w_pt, hp2]
        exact mul_pos hwp (add_pos (div_pos one_pos (neg_pos.mpr hm.2.1))
          (div_pos one_pos (hm.2.2 w' hp2).2))
    have hcoeff_nonneg : ∀ z ∈ s, 0 ≤ coeff_s z := by
      intro z _
      apply add_nonneg
      · split_ifs with hz
        · exact (Finset.mem_filter.mp hz).2.2.le
        · exact le_rfl
      · exact List.sum_nonneg (fun r hr ↦ by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
          exact (hw_pt_pos p (List.mem_filter.mp hp).1).le)
    have hsum_C_split (f : 𝔼 m × Option (𝔼 m) → ℝ) :
        (C.map f).sum = ∑ z ∈ s, ((C.filter (fun p ↦ cutVertex h p == z)).map f).sum := by
      have h1 : ∀ p ∈ C, cutVertex h p ∈ s := fun p hp ↦
        Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
      suffices ∀ (L : List (𝔼 m × Option (𝔼 m))), (∀ p ∈ L, cutVertex h p ∈ s) →
          (L.map f).sum = ∑ z ∈ s, ((L.filter (fun p ↦ cutVertex h p == z)).map f).sum from
        this C h1
      intro L hL
      induction L with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih (fun q hq ↦ hL q (by simp [hq]))]
        have hp_mem : cutVertex h p ∈ s := hL p (by simp)
        rw [← Finset.add_sum_erase s _ hp_mem]
        have h2 : ∑ z ∈ s.erase (cutVertex h p),
            ((List.filter (fun q ↦ cutVertex h q == z) (p :: ps)).map f).sum =
            ∑ z ∈ s.erase (cutVertex h p),
              ((List.filter (fun q ↦ cutVertex h q == z) ps).map f).sum := by
          apply Finset.sum_congr rfl
          intro z hz
          have hne : cutVertex h p ≠ z := (Finset.mem_erase.mp hz).1.symm
          simp [List.filter_cons, hne]
        conv_rhs => rw [← Finset.add_sum_erase s _ hp_mem, h2]
        rw [List.filter_cons, beq_self_eq_true]
        simp only [↓reduceIte, List.map_cons, List.sum_cons]
        ring
    -- Helper: splitting `C` sum by `p.1 ∈ l₁`
    have hC_fst_split {M : Type} [AddCommMonoid M] (f : 𝔼 m × Option (𝔼 m) → M) :
        (C.map f).sum = (l₁.map fun u ↦ ((C.filter (fun p ↦ p.1 == u)).map f).sum).sum :=
      list_sum_partition C Prod.fst f l₁ (σ_neg.sort_nodup ord.le)
        (fun p hp ↦ (hCmem p hp).1)
    have hsum_τ₀ : ∑ z ∈ s, (if z ∈ τ₀ then c z else 0) = ∑ v ∈ τ₀, c v := by
      rw [← Finset.sum_filter]
      congr 1; ext z; simp [s]
    have hsum_τ₀_smul : ∑ z ∈ s, (if z ∈ τ₀ then c z else 0) • z = ∑ v ∈ τ₀, c v • v := by
      simp only [ite_smul, zero_smul]
      rw [← Finset.sum_filter]
      congr 1; ext z; simp [s]
    have hC_w_sum : (C.map w_pt).sum = (∑ u ∈ σ_neg, c u) + (∑ w' ∈ σ_pos, c w') := by
      have hw_split : ∀ p ∈ C, w_pt p = w p / (-h p.1) +
          (match p.2 with | none => 0 | some w' => w p / h w') := fun p _ ↦ by
        cases hp2 : p.2 with
        | none => simp [w_pt, hp2]
        | some w' => simp [w_pt, hp2]; ring
      have hmap_eq : (C.map w_pt).sum =
          (C.map (fun p ↦ w p / (-h p.1))).sum +
          (C.map (fun p ↦ match p.2 with | none => (0 : ℝ) | some w' => w p / h w')).sum := by
        clear * - hw_split
        induction C with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [hw_split p (by simp), ih (fun q hq ↦ hw_split q (by simp [hq]))]
          ring
      rw [hmap_eq]
      congr 1
      · rw [hC_fst_split (M := ℝ)]
        have h1 : (l₁.map fun u ↦ ((C.filter (fun p ↦ p.1 == u)).map (fun p ↦ w p / (-h p.1))).sum).sum =
            (l₁.map c).sum := by
          congr 1; apply List.map_congr_left; intro u hu
          have hmap_u : ((C.filter (fun p ↦ p.1 == u)).map (fun p ↦ w p / (-h p.1))).sum =
              ((C.filter (fun p ↦ p.1 == u)).map w).sum / (-h u) := by
            have hL : ∀ p ∈ C.filter (fun p ↦ p.1 == u), w p / (-h p.1) = w p * (-h u)⁻¹ := by
              intro p hp; have := (List.mem_filter.mp hp).2; simp at this; rw [this, div_eq_mul_inv]
            rw [List.map_congr_left hL, List.sum_map_mul_right, div_eq_mul_inv]
          rw [hmap_u, hCa u hu]
          have hu' := (Finset.mem_filter.mp ((Finset.mem_sort ord.le).mp hu)).2.1
          dsimp [a]; field_simp [hu'.ne]
        rw [h1, hsum_sort]
      · have hl₂_nd : l₂.Nodup := by
          dsimp [l₂]; split_ifs
          · rw [List.nodup_cons]
            refine ⟨?_, ?_⟩
            · intro hmem
              obtain ⟨w, _, heq⟩ := List.mem_map.mp hmem
              cases heq
            · exact (σ_pos.sort_nodup ord.le).map (fun _ _ h ↦ Option.some.inj h)
          · exact (σ_pos.sort_nodup ord.le).map (fun _ _ h ↦ Option.some.inj h)
        have hC_snd_split {M : Type} [AddCommMonoid M] (f : 𝔼 m × Option (𝔼 m) → M) :
            (C.map f).sum = (l₂.map fun y ↦ ((C.filter (fun p ↦ p.2 == y)).map f).sum).sum :=
          list_sum_partition C Prod.snd f l₂ hl₂_nd (fun p hp ↦ (hCmem p hp).2.1)
        rw [hC_snd_split (M := ℝ)]
        have h2 : (l₂.map fun y ↦ ((C.filter (fun p ↦ p.2 == y)).map
              (fun p ↦ match p.2 with | none => (0 : ℝ) | some w' => w p / h w')).sum).sum =
            (l₂.map fun y ↦ match y with | none => (0 : ℝ) | some w' => c w').sum := by
          congr 1; apply List.map_congr_left; intro y hy
          cases y with
          | none =>
            have h0 : ∀ p ∈ C.filter (fun p ↦ p.2 == none),
                (match p.2 with | none => (0 : ℝ) | some w' => w p / h w') = 0 := by
              intro p hp; have := (List.mem_filter.mp hp).2; simp at this; simp [this]
            rw [List.map_congr_left h0]; simp
          | some w' =>
            have hmap_w : ((C.filter (fun p ↦ p.2 == some w')).map
                  (fun p ↦ match p.2 with | none => (0 : ℝ) | some w'' => w p / h w'')).sum =
                ((C.filter (fun p ↦ p.2 == some w')).map w).sum / h w' := by
              have hL : ∀ p ∈ C.filter (fun p ↦ p.2 == some w'),
                  (match p.2 with | none => (0 : ℝ) | some w'' => w p / h w'') = w p * (h w')⁻¹ := by
                intro p hp; have := (List.mem_filter.mp hp).2; simp at this; simp only [this, div_eq_mul_inv]
              rw [List.map_congr_left hL, List.sum_map_mul_right, div_eq_mul_inv]
            rw [hmap_w, hCb (some w') hy]
            have hw_mem : w' ∈ σ_pos := by
              dsimp [l₂] at hy
              split_ifs at hy with hlt
              · simp only [List.mem_cons] at hy
                rcases hy with hno | hy'
                · cases hno
                · obtain ⟨w₀, hw₀, heq⟩ := List.mem_map.mp hy'
                  rw [← Option.some.inj heq]
                  exact (Finset.mem_sort ord.le).mp hw₀
              · obtain ⟨w₀, hw₀, heq⟩ := List.mem_map.mp hy
                rw [← Option.some.inj heq]
                exact (Finset.mem_sort ord.le).mp hw₀
            have hw' := (Finset.mem_filter.mp hw_mem).2.1
            dsimp [b]; field_simp [hw'.ne']
        rw [h2]
        have h2' : (l₂.map fun y ↦ match y with | none => (0 : ℝ) | some w' => c w').sum =
            ((σ_pos.sort ord.le).map c).sum := by
          dsimp [l₂]; split_ifs <;> simp [l₂_pos, List.map_map, Function.comp_def]
        rw [h2', hsum_sort]
    have hc_split (M : Type) [AddCommMonoid M] (g : 𝔼 m → M) :
        ∑ v ∈ σ, (if 0 < c v then g v else 0) =
        (∑ v ∈ τ₀, g v) + (∑ u ∈ σ_neg, g u) + (∑ w' ∈ σ_pos, g w') := by
      have hsub : σ.filter (fun v ↦ 0 < c v) = (τ₀ ∪ σ_neg) ∪ σ_pos := by
        ext v; simp only [Finset.mem_filter, Finset.mem_union, τ₀, σ_neg, σ_pos]
        constructor
        · rintro ⟨hv, hcv⟩
          rcases lt_trichotomy (h v) 0 with hlt | heq | hgt
          · left; right; exact ⟨hv, hlt, hcv⟩
          · left; left; exact ⟨hv, heq, hcv⟩
          · right; exact ⟨hv, hgt, hcv⟩
        · rintro ((⟨hv, _, hcv⟩ | ⟨hv, _, hcv⟩) | ⟨hv, _, hcv⟩) <;> exact ⟨hv, hcv⟩
      have hd1 : Disjoint τ₀ σ_neg := Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ by linarith
      have hd2 : Disjoint (τ₀ ∪ σ_neg) σ_pos := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ by linarith,
         Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ by linarith⟩
      have hsum_eq : ∑ v ∈ σ, (if 0 < c v then g v else 0) = ∑ v ∈ σ.filter (fun v ↦ 0 < c v), g v := by
        rw [← Finset.sum_filter_add_sum_filter_not σ (fun v ↦ 0 < c v)]
        have h0 : ∑ v ∈ σ.filter (fun v ↦ ¬0 < c v), (if 0 < c v then g v else 0) = 0 := by
          apply Finset.sum_eq_zero; intro v hv; simp [(Finset.mem_filter.mp hv).2]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun v hv ↦ if_pos (Finset.mem_filter.mp hv).2
      rw [hsum_eq, hsub, Finset.sum_union hd2, Finset.sum_union hd1]
    have hcoeff_sum : ∑ z ∈ s, coeff_s z = 1 := by
      have hsplit : ∑ z ∈ s, coeff_s z =
          (∑ z ∈ s, (if z ∈ τ₀ then c z else 0)) +
          (∑ z ∈ s, ((C.filter (fun p ↦ cutVertex h p == z)).map w_pt).sum) :=
        Finset.sum_add_distrib
      rw [hsplit, hsum_τ₀, ← hsum_C_split, hC_w_sum]
      have hc_id := hc_split ℝ c
      have hzero : ∑ v ∈ σ, c v = ∑ v ∈ σ, (if 0 < c v then c v else 0) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        split_ifs with hlt
        · rfl
        · exact le_antisymm (not_lt.mp hlt) (hc0 v hv)
      rw [← hcsum, hzero, hc_id]; ring
    have hcoeff_smul : ∑ z ∈ s, coeff_s z • z = x := by
      have hsplit : ∑ z ∈ s, coeff_s z • z =
          (∑ z ∈ s, (if z ∈ τ₀ then c z else 0) • z) +
          (∑ z ∈ s, ((C.filter (fun p ↦ cutVertex h p == z)).map w_pt).sum • z) := by
        simp only [coeff_s, add_smul, Finset.sum_add_distrib]
      rw [hsplit, hsum_τ₀_smul]
      have hsum_C_smul : ∑ z ∈ s, ((C.filter (fun p ↦ cutVertex h p == z)).map w_pt).sum • z =
          (C.map (fun p ↦ w_pt p • cutVertex h p)).sum := by
        have h1 : ∀ p ∈ C, cutVertex h p ∈ s := fun p hp ↦
          Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
        suffices ∀ (L : List (𝔼 m × Option (𝔼 m))), (∀ p ∈ L, cutVertex h p ∈ s) →
            (L.map (fun p ↦ w_pt p • cutVertex h p)).sum =
            ∑ z ∈ s, ((L.filter (fun p ↦ cutVertex h p == z)).map w_pt).sum • z from
          (this C h1).symm
        intro L hL
        induction L with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih (fun q hq ↦ hL q (by simp [hq]))]
          have hp_mem : cutVertex h p ∈ s := hL p (by simp)
          have h2 : ∑ z ∈ s.erase (cutVertex h p),
              ((List.filter (fun q ↦ cutVertex h q == z) (p :: ps)).map w_pt).sum • z =
              ∑ z ∈ s.erase (cutVertex h p),
                ((List.filter (fun q ↦ cutVertex h q == z) ps).map w_pt).sum • z := by
            apply Finset.sum_congr rfl; intro z hz
            have hne : cutVertex h p ≠ z := (Finset.mem_erase.mp hz).1.symm
            simp [List.filter_cons, hne]
          conv_rhs => rw [← Finset.add_sum_erase s _ hp_mem, h2]
          simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
            add_smul, h2]
          rw [← Finset.add_sum_erase s _ hp_mem]
          ac_rfl
      rw [hsum_C_smul]
      have hw_pt_smul : ∀ p ∈ C, w_pt p • cutVertex h p = (w p / (-h p.1)) • p.1 +
          (match p.2 with | none => (0 : 𝔼 m) | some w' => (w p / h w') • w') := by
        intro p hp
        have hm := hCinfo p hp
        cases hp2 : p.2 with
        | none => simp [w_pt, cutVertex, hp2]
        | some w' =>
          have hlt : h p.1 < 0 := hm.2.1
          have hgt : 0 < h w' := (hm.2.2 w' hp2).2
          have hdiff : h w' - h p.1 ≠ 0 := by linarith
          have hne1 : -h p.1 ≠ 0 := by linarith
          have hne2 : h w' ≠ 0 := by linarith
          have hne1' : h p.1 ≠ 0 := hlt.ne
          have h1 : w_pt p * (h w' / (h w' - h p.1)) = w p / (-h p.1) := by
            dsimp [w_pt]; rw [hp2]; field_simp [hdiff, hne1, hne1', hne2]; ring
          have h2 : w_pt p * (-h p.1 / (h w' - h p.1)) = w p / h w' := by
            dsimp [w_pt]; rw [hp2]; field_simp [hdiff, hne1, hne1', hne2]; ring
          simp only [cutVertex, hp2, cutMid, smul_add, smul_smul, h1, h2]
      have hmap_smul : (C.map (fun p ↦ w_pt p • cutVertex h p)).sum =
          (C.map (fun p ↦ (w p / (-h p.1)) • p.1)).sum +
          (C.map (fun p ↦ match p.2 with | none => (0 : 𝔼 m) | some w' => (w p / h w') • w')).sum := by
        clear * - hw_pt_smul
        induction C with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [hw_pt_smul p (by simp), ih (fun q hq ↦ hw_pt_smul q (by simp [hq]))]
          abel
      rw [hmap_smul]
      have hfst_smul : (C.map (fun p ↦ (w p / (-h p.1)) • p.1)).sum = ∑ u ∈ σ_neg, c u • u := by
        rw [hC_fst_split (M := 𝔼 m)]
        have h1 : (l₁.map fun u ↦ ((C.filter (fun p ↦ p.1 == u)).map (fun p ↦ (w p / (-h p.1)) • p.1)).sum).sum =
            (l₁.map fun u ↦ c u • u).sum := by
          congr 1; apply List.map_congr_left; intro u hu
          have hL : ∀ p ∈ C.filter (fun p ↦ p.1 == u),
              (w p / (-h p.1)) • p.1 = w p • ((-h u)⁻¹ • u) := by
            intro p hp; have := (List.mem_filter.mp hp).2; simp at this
            rw [this, div_eq_mul_inv, smul_smul, mul_comm]
          rw [List.map_congr_left hL]
          have hsum_smul : ∀ (L : List (𝔼 m × Option (𝔼 m))) (z : 𝔼 m),
              (L.map (fun p ↦ w p • z)).sum = (L.map w).sum • z := by
            intro L z; induction L with
            | nil => simp
            | cons p ps ih => simp [List.map_cons, List.sum_cons, ih, add_smul]
          rw [hsum_smul, hCa u hu]
          have hu' := (Finset.mem_filter.mp ((Finset.mem_sort ord.le).mp hu)).2.1
          dsimp [a]; rw [smul_smul]; congr 1; field_simp [hu'.ne]
        rw [h1, hsum_sort]
      have hsnd_smul : (C.map (fun p ↦ match p.2 with | none => (0 : 𝔼 m) | some w' => (w p / h w') • w')).sum =
          ∑ w' ∈ σ_pos, c w' • w' := by
        have hl₂_nd' : l₂.Nodup := by
          dsimp [l₂]; split_ifs
          · rw [List.nodup_cons]
            refine ⟨?_, (σ_pos.sort_nodup ord.le).map (fun _ _ h ↦ Option.some.inj h)⟩
            intro hmem; obtain ⟨w, _, heq⟩ := List.mem_map.mp hmem; cases heq
          · exact (σ_pos.sort_nodup ord.le).map (fun _ _ h ↦ Option.some.inj h)
        have hC_snd_split' : ∀ (f : 𝔼 m × Option (𝔼 m) → 𝔼 m),
            (C.map f).sum = (l₂.map fun y ↦ ((C.filter (fun p ↦ p.2 == y)).map f).sum).sum :=
          fun f ↦ list_sum_partition C Prod.snd f l₂ hl₂_nd' (fun p hp ↦ (hCmem p hp).2.1)
        rw [hC_snd_split']
        have h2 : (l₂.map fun y ↦ ((C.filter (fun p ↦ p.2 == y)).map
              (fun p ↦ match p.2 with | none => (0 : 𝔼 m) | some w' => (w p / h w') • w')).sum).sum =
            (l₂.map fun y ↦ match y with | none => (0 : 𝔼 m) | some w' => c w' • w').sum := by
          congr 1; apply List.map_congr_left; intro y hy
          cases y with
          | none =>
            have h0 : ∀ p ∈ C.filter (fun p ↦ p.2 == none),
                (match p.2 with | none => (0 : 𝔼 m) | some w' => (w p / h w') • w') = 0 := by
              intro p hp; have := (List.mem_filter.mp hp).2; simp at this; simp [this]
            rw [List.map_congr_left h0]; simp
          | some w' =>
            have hL : ∀ p ∈ C.filter (fun p ↦ p.2 == some w'),
                (match p.2 with | none => (0 : 𝔼 m) | some w'' => (w p / h w'') • w'') =
                w p • ((h w')⁻¹ • w') := by
              intro p hp; have := (List.mem_filter.mp hp).2; simp at this
              simp only [this, div_eq_mul_inv, smul_smul, mul_comm]
            rw [List.map_congr_left hL]
            have hsum_smul : ∀ (L : List (𝔼 m × Option (𝔼 m))) (z : 𝔼 m),
                (L.map (fun p ↦ w p • z)).sum = (L.map w).sum • z := by
              intro L z; induction L with
              | nil => simp
              | cons p ps ih => simp [List.map_cons, List.sum_cons, ih, add_smul]
            rw [hsum_smul, hCb (some w') hy]
            have hw_mem : w' ∈ σ_pos := by
              dsimp [l₂] at hy
              split_ifs at hy with hlt
              · simp only [List.mem_cons] at hy
                rcases hy with hno | hy'
                · cases hno
                · obtain ⟨w₀, hw₀, heq⟩ := List.mem_map.mp hy'
                  rw [← Option.some.inj heq]
                  exact (Finset.mem_sort ord.le).mp hw₀
              · obtain ⟨w₀, hw₀, heq⟩ := List.mem_map.mp hy
                rw [← Option.some.inj heq]
                exact (Finset.mem_sort ord.le).mp hw₀
            have hw' := (Finset.mem_filter.mp hw_mem).2.1
            dsimp [b]; rw [smul_smul]; congr 1; field_simp [hw'.ne']
        rw [h2]
        have h2' : (l₂.map fun y ↦ match y with | none => (0 : 𝔼 m) | some w' => c w' • w').sum =
            ((σ_pos.sort ord.le).map fun w' ↦ c w' • w').sum := by
          dsimp [l₂]; split_ifs <;> simp [l₂_pos, List.map_map, Function.comp_def]
        rw [h2', hsum_sort]
      rw [hfst_smul, hsnd_smul]
      have hc_id := hc_split (𝔼 m) (fun v ↦ c v • v)
      have hzero : ∑ v ∈ σ, c v • v = ∑ v ∈ σ, (if 0 < c v then c v • v else 0) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        split_ifs with hlt
        · rfl
        · have : c v = 0 := le_antisymm (not_lt.mp hlt) (hc0 v hv)
          simp [this]
      rw [← add_assoc, ← hc_id, ← hzero, hcx]
    rw [Finset.convexHull_eq]
    refine ⟨coeff_s, hcoeff_nonneg, hcoeff_sum, ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hcoeff_sum]
    simpa using hcoeff_smul
  exact ⟨s, hs_ne, his, hx_mem⟩

lemma cutMid_neg_symm {m : ℕ} (h : 𝔼 m →ᵃ[ℝ] ℝ) (u w : 𝔼 m) :
    cutMid (-h) w u = cutMid h u w := by
  simp only [cutMid]
  change (-h u / (-h u - -h w)) • w + (- -h w / (-h u - -h w)) • u =
    (h w / (h w - h u)) • u + (-h u / (h w - h u)) • w
  have hd1 : -h u - -h w = h w - h u := by ring
  rw [hd1, neg_neg, add_comm]

lemma cutMid_ne_mem {m : ℕ} (h : 𝔼 m →ᵃ[ℝ] ℝ) {σ : Finset (𝔼 m)}
    (hind : AffineIndependent ℝ ((↑) : σ → 𝔼 m))
    {u w v : 𝔼 m} (hu : u ∈ σ) (hw : w ∈ σ) (hv : v ∈ σ)
    (hhu : h u < 0) (hhw : 0 < h w) :
    cutMid h u w ≠ v := by
  intro heq
  have h0 := (cutMid_mem_segment h hhu hhw).1
  have hvu : v ≠ u := fun h' ↦ by rw [heq, h'] at h0; linarith
  have hvw : v ≠ w := fun h' ↦ by rw [heq, h'] at h0; linarith
  let g : σ → ℝ := fun z ↦
    (if z.1 = u then h w / (h w - h u) else 0) +
    (if z.1 = w then -h u / (h w - h u) else 0) +
    (if z.1 = v then -1 else 0)
  have hgsum : ∑ z : σ, g z = 0 := by
    simp only [g, Finset.sum_add_distrib]
    have su : ∑ z : σ, (if z.1 = u then h w / (h w - h u) else 0) = h w / (h w - h u) := by
      rw [Finset.sum_eq_single ⟨u, hu⟩ (fun z _ hz ↦ if_neg (fun h' ↦ hz (Subtype.ext h'))) (by simp)]; simp
    have sw : ∑ z : σ, (if z.1 = w then -h u / (h w - h u) else 0) = -h u / (h w - h u) := by
      rw [Finset.sum_eq_single ⟨w, hw⟩ (fun z _ hz ↦ if_neg (fun h' ↦ hz (Subtype.ext h'))) (by simp)]; simp
    have sv : ∑ z : σ, (if z.1 = v then (-1 : ℝ) else 0) = -1 := by
      rw [Finset.sum_eq_single ⟨v, hv⟩ (fun z _ hz ↦ if_neg (fun h' ↦ hz (Subtype.ext h'))) (by simp)]; simp
    rw [su, sw, sv]
    linarith [(cutMid_mem_segment h hhu hhw).2.2.2]
  have hgvsum : ∑ z : σ, g z • (z : 𝔼 m) = 0 := by
    have h1 : ∀ z : σ, g z • (z : 𝔼 m) = (if z.1 = u then (h w / (h w - h u)) • u else 0) +
        (if z.1 = w then (-h u / (h w - h u)) • w else 0) +
        (if z.1 = v then (-1 : ℝ) • v else 0) := by
      intro z; simp only [g, add_smul, ite_smul, zero_smul]
      congr 1; congr 1
      · split_ifs with h1 <;> simp [h1]
      · split_ifs with h1 <;> simp [h1]
      · split_ifs with h1 <;> simp [h1]
    simp_rw [h1, Finset.sum_add_distrib]
    have su : ∑ z : σ, (if z.1 = u then (h w / (h w - h u)) • u else 0) = (h w / (h w - h u)) • u := by
      rw [Finset.sum_eq_single ⟨u, hu⟩ (fun z _ hz ↦ if_neg (fun h' ↦ hz (Subtype.ext h'))) (by simp)]; simp
    have sw : ∑ z : σ, (if z.1 = w then (-h u / (h w - h u)) • w else 0) = (-h u / (h w - h u)) • w := by
      rw [Finset.sum_eq_single ⟨w, hw⟩ (fun z _ hz ↦ if_neg (fun h' ↦ hz (Subtype.ext h'))) (by simp)]; simp
    have sv : ∑ z : σ, (if z.1 = v then (-1 : ℝ) • v else 0) = (-1 : ℝ) • v := by
      rw [Finset.sum_eq_single ⟨v, hv⟩ (fun z _ hz ↦ if_neg (fun h' ↦ hz (Subtype.ext h'))) (by simp)]; simp
    rw [su, sw, sv]
    have hcm : (h w / (h w - h u)) • u + (-h u / (h w - h u)) • w = cutMid h u w := rfl
    rw [hcm, heq, neg_one_smul, add_neg_cancel]
  have hzero := hind.eq_zero_of_sum_eq_zero hgsum hgvsum ⟨v, hv⟩ (Finset.mem_univ _)
  simp [g, hvu, hvw] at hzero

lemma cutMid_inj {m : ℕ} (h : 𝔼 m →ᵃ[ℝ] ℝ) {σ : Finset (𝔼 m)}
    (hind : AffineIndependent ℝ ((↑) : σ → 𝔼 m))
    {u₁ w₁ u₂ w₂ : 𝔼 m} (hu₁ : u₁ ∈ σ) (hw₁ : w₁ ∈ σ) (hu₂ : u₂ ∈ σ) (hw₂ : w₂ ∈ σ)
    (hhu₁ : h u₁ < 0) (hhw₁ : 0 < h w₁) (hhu₂ : h u₂ < 0) (hhw₂ : 0 < h w₂)
    (heq : cutMid h u₁ w₁ = cutMid h u₂ w₂) :
    u₁ = u₂ ∧ w₁ = w₂ := by
  have huw₁ : u₁ ≠ w₁ := fun e ↦ by rw [e] at hhu₁; linarith
  let c₁ : σ → ℝ := fun z ↦
    (if z.1 = u₁ then h w₁ / (h w₁ - h u₁) else 0) +
    (if z.1 = w₁ then -h u₁ / (h w₁ - h u₁) else 0)
  let c₂ : σ → ℝ := fun z ↦
    (if z.1 = u₂ then h w₂ / (h w₂ - h u₂) else 0) +
    (if z.1 = w₂ then -h u₂ / (h w₂ - h u₂) else 0)
  have hsum1 : ∑ z : σ, c₁ z = 1 := by
    simp only [c₁, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single ⟨u₁, hu₁⟩ (fun z _ hz ↦ if_neg (fun e ↦ hz (Subtype.ext e))) (by simp)]
    rw [Finset.sum_eq_single ⟨w₁, hw₁⟩ (fun z _ hz ↦ if_neg (fun e ↦ hz (Subtype.ext e))) (by simp)]
    simp [(cutMid_mem_segment h hhu₁ hhw₁).2.2.2]
  have hsum2 : ∑ z : σ, c₂ z = 1 := by
    simp only [c₂, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single ⟨u₂, hu₂⟩ (fun z _ hz ↦ if_neg (fun e ↦ hz (Subtype.ext e))) (by simp)]
    rw [Finset.sum_eq_single ⟨w₂, hw₂⟩ (fun z _ hz ↦ if_neg (fun e ↦ hz (Subtype.ext e))) (by simp)]
    simp [(cutMid_mem_segment h hhu₂ hhw₂).2.2.2]
  have hv1 : ∑ z : σ, c₁ z • (z : 𝔼 m) = cutMid h u₁ w₁ := by
    have h1 : ∀ z : σ, c₁ z • (z : 𝔼 m) = (if z.1 = u₁ then (h w₁ / (h w₁ - h u₁)) • u₁ else 0) +
        (if z.1 = w₁ then (-h u₁ / (h w₁ - h u₁)) • w₁ else 0) := by
      intro z; simp only [c₁, add_smul, ite_smul, zero_smul]
      congr 1 <;> split_ifs with h1 <;> simp [h1]
    simp_rw [h1, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single ⟨u₁, hu₁⟩ (fun z _ hz ↦ if_neg (fun e ↦ hz (Subtype.ext e))) (by simp)]
    rw [Finset.sum_eq_single ⟨w₁, hw₁⟩ (fun z _ hz ↦ if_neg (fun e ↦ hz (Subtype.ext e))) (by simp)]
    simp [cutMid]
  have hv2 : ∑ z : σ, c₂ z • (z : 𝔼 m) = cutMid h u₂ w₂ := by
    have h1 : ∀ z : σ, c₂ z • (z : 𝔼 m) = (if z.1 = u₂ then (h w₂ / (h w₂ - h u₂)) • u₂ else 0) +
        (if z.1 = w₂ then (-h u₂ / (h w₂ - h u₂)) • w₂ else 0) := by
      intro z; simp only [c₂, add_smul, ite_smul, zero_smul]
      congr 1 <;> split_ifs with h1 <;> simp [h1]
    simp_rw [h1, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single ⟨u₂, hu₂⟩ (fun z _ hz ↦ if_neg (fun e ↦ hz (Subtype.ext e))) (by simp)]
    rw [Finset.sum_eq_single ⟨w₂, hw₂⟩ (fun z _ hz ↦ if_neg (fun e ↦ hz (Subtype.ext e))) (by simp)]
    simp [cutMid]
  have hdiff_sum : ∑ z : σ, (c₁ z - c₂ z) = 0 := by
    simp only [Finset.sum_sub_distrib, hsum1, hsum2, sub_self]
  have hdiff_vsum : ∑ z : σ, (c₁ z - c₂ z) • (z : 𝔼 m) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hv1, hv2, heq, sub_self]
  have hc_eq : ∀ z : σ, c₁ z = c₂ z := fun z ↦
    sub_eq_zero.mp (hind.eq_zero_of_sum_eq_zero hdiff_sum hdiff_vsum z (Finset.mem_univ z))
  have hu_eq : u₁ = u₂ := by
    by_contra hne
    have hcu := hc_eq ⟨u₁, hu₁⟩
    have hne_w : u₁ ≠ w₂ := fun e ↦ by rw [e] at hhu₁; linarith
    simp only [c₁, c₂, hne, hne_w, huw₁, ↓reduceIte, add_zero, zero_add] at hcu
    linarith [(cutMid_mem_segment h hhu₁ hhw₁).2.1]
  have hw_eq : w₁ = w₂ := by
    by_contra hne
    have hcw := hc_eq ⟨w₁, hw₁⟩
    have hne_u₁ : w₁ ≠ u₁ := huw₁.symm
    have hne_u₂ : w₁ ≠ u₂ := fun e ↦ by rw [e] at hhw₁; linarith
    simp only [c₁, c₂, hne_u₁, hne_u₂, hne, ↓reduceIte, add_zero, zero_add] at hcw
    linarith [(cutMid_mem_segment h hhu₁ hhw₁).2.2.1]
  exact ⟨hu_eq, hw_eq⟩

/-- A single affine hyperplane refines any finite simplicial complex into a
finer finite simplicial complex on which the affine function has constant sign
on each simplex. -/
private lemma cutVertex_inj_on_negCut {m : ℕ} (h : 𝔼 m →ᵃ[ℝ] ℝ) {σ : Finset (𝔼 m)}
    (hσ : AffineIndependent ℝ ((↑) : σ → 𝔼 m))
    {p₁ p₂ : 𝔼 m × Option (𝔼 m)}
    (hp₁ : p₁.1 ∈ σ ∧ h p₁.1 < 0 ∧ (∀ w, p₁.2 = some w → w ∈ σ ∧ 0 < h w))
    (hp₂ : p₂.1 ∈ σ ∧ h p₂.1 < 0 ∧ (∀ w, p₂.2 = some w → w ∈ σ ∧ 0 < h w))
    (heq : cutVertex h p₁ = cutVertex h p₂) :
    p₁ = p₂ := by
  cases h1 : p₁.2 with
  | none =>
    cases h2 : p₂.2 with
    | none =>
      simp only [cutVertex, h1, h2] at heq
      exact Prod.ext heq (h1.trans h2.symm)
    | some w₂ =>
      have hw₂ := hp₂.2.2 w₂ h2
      simp only [cutVertex, h1, h2] at heq
      have h0 := (cutMid_mem_segment h hp₂.2.1 hw₂.2).1
      rw [← heq] at h0
      linarith [hp₁.2.1]
  | some w₁ =>
    have hw₁ := hp₁.2.2 w₁ h1
    cases h2 : p₂.2 with
    | none =>
      simp only [cutVertex, h1, h2] at heq
      have h0 := (cutMid_mem_segment h hp₁.2.1 hw₁.2).1
      rw [heq] at h0
      linarith [hp₂.2.1]
    | some w₂ =>
      have hw₂ := hp₂.2.2 w₂ h2
      simp only [cutVertex, h1, h2] at heq
      obtain ⟨hu, hw⟩ := cutMid_inj h hσ hp₁.1 hw₁.1 hp₂.1 hw₂.1 hp₁.2.1 hw₁.2 hp₂.2.1 hw₂.2 heq
      exact Prod.ext hu (by rw [h1, h2, hw])

private lemma cutVertex_not_mem_zero {m : ℕ} (h : 𝔼 m →ᵃ[ℝ] ℝ) {σ : Finset (𝔼 m)}
    (hσ : AffineIndependent ℝ ((↑) : σ → 𝔼 m))
    {p : 𝔼 m × Option (𝔼 m)}
    (hp : p.1 ∈ σ ∧ h p.1 < 0 ∧ (∀ w, p.2 = some w → w ∈ σ ∧ 0 < h w))
    {v : 𝔼 m} (hv : v ∈ σ) (hv0 : h v = 0) :
    cutVertex h p ≠ v := by
  cases hp2 : p.2 with
  | none =>
    simp only [cutVertex, hp2]
    intro heq; rw [heq, hv0] at hp; linarith [hp.2.1]
  | some w =>
    have hw := hp.2.2 w hp2
    simp only [cutVertex, hp2]
    exact cutMid_ne_mem h hσ hp.1 hw.1 hv hp.2.1 hw.2

private lemma negCutFace_canonical {m : ℕ} (ord : LinearOrder (𝔼 m))
    (h : 𝔼 m →ᵃ[ℝ] ℝ) {σ s : Finset (𝔼 m)}
    (hσ : AffineIndependent ℝ ((↑) : σ → 𝔼 m))
    (hs : isNegCutFace ord h σ s)
    {x : 𝔼 m} (hx_s : x ∈ convexHull ℝ (s : Set (𝔼 m)))
    (c : 𝔼 m → ℝ) (hc0 : ∀ v ∈ σ, 0 ≤ c v) (hcsum : ∑ v ∈ σ, c v = 1)
    (hcx : ∑ v ∈ σ, c v • v = x) :
    let σ' := σ.filter (fun v ↦ 0 < c v)
    let τ₀' := {v ∈ σ' | h v = 0}
    let σ_neg' := {v ∈ σ' | h v < 0}
    let σ_pos' := {v ∈ σ' | 0 < h v}
    let A := ∑ u ∈ σ_neg', c u * (-h u)
    let B := ∑ w ∈ σ_pos', c w * h w
    let l₁ := σ_neg'.sort ord.le
    let l₂_pos := (σ_pos'.sort ord.le).map some
    let l₂ := if B < A then none :: l₂_pos else l₂_pos
    let a : 𝔼 m → ℝ := fun u ↦ c u * (-h u)
    let b : Option (𝔼 m) → ℝ := fun y ↦ match y with | none => A - B | some w => c w * h w
    ∃ (C' : List (𝔼 m × Option (𝔼 m))) (w' : 𝔼 m × Option (𝔼 m) → ℝ),
      @List.Pairwise (𝔼 m × Option (𝔼 m)) (@prodOptLt _ _ ord ord) C' ∧
      (∀ p ∈ C', p.1 ∈ l₁ ∧ p.2 ∈ l₂ ∧ 0 < w' p) ∧
      (∀ u ∈ l₁, ((C'.filter (fun p ↦ p.1 == u)).map w').sum = a u) ∧
      (∀ y ∈ l₂, ((C'.filter (fun p ↦ p.2 == y)).map w').sum = b y) ∧
      (C'.map (cutVertex h)).toFinset ∪ τ₀' ⊆ s ∧
      x ∈ convexHull ℝ (((C'.map (cutVertex h)).toFinset ∪ τ₀' : Finset (𝔼 m)) : Set (𝔼 m)) := by
  classical
  letI := ord
  obtain ⟨τ₀, C, hτ₀_sub, hτ₀_zero, hC_pw, hC_mem, hs_eq⟩ := hs
  rw [Finset.convexHull_eq] at hx_s
  obtain ⟨w_s, hw0, hwsum, hwx⟩ := hx_s
  rw [Finset.centerMass_eq_of_sum_1 _ _ hwsum] at hwx
  simp only [id_eq] at hwx
  let C' := C.filter (fun p ↦ 0 < w_s (cutVertex h p))
  have hC'_sub : ∀ p ∈ C', p ∈ C := fun p hp ↦ (List.mem_filter.mp hp).1
  have hC'_pw : C'.Pairwise prodOptLt := hC_pw.filter _
  have hC'_inj : ∀ p₁ ∈ C, ∀ p₂ ∈ C, cutVertex h p₁ = cutVertex h p₂ → p₁ = p₂ :=
    fun p₁ hp₁ p₂ hp₂ heq ↦ cutVertex_inj_on_negCut h hσ (hC_mem p₁ hp₁) (hC_mem p₂ hp₂) heq
  have hC'_nd : C'.Nodup :=
    List.nodup_iff_pairwise_ne.mpr (hC'_pw.imp (fun {p q} hlt ↦ hlt.2))
  let w' : 𝔼 m × Option (𝔼 m) → ℝ := fun p ↦
    match p.2 with
    | none => w_s p.1 * (-h p.1)
    | some w => w_s (cutMid h p.1 w) / (1 / (-h p.1) + 1 / h w)
  have hw'_pos : ∀ p ∈ C', 0 < w' p := by
    intro p hp
    have hm := hC_mem p (hC'_sub p hp)
    have hwp : 0 < w_s (cutVertex h p) := of_decide_eq_true (List.mem_filter.mp hp).2
    cases hp2 : p.2 with
    | none =>
      simp only [w', hp2]
      simp only [cutVertex, hp2] at hwp
      exact mul_pos hwp (neg_pos.mpr hm.2.1)
    | some w =>
      simp only [w', hp2]
      simp only [cutVertex, hp2] at hwp
      exact div_pos hwp (add_pos (div_pos one_pos (neg_pos.mpr hm.2.1))
        (div_pos one_pos (hm.2.2 w hp2).2))
  -- Induced weights on σ
  let d : 𝔼 m → ℝ := fun v ↦
    (if v ∈ τ₀ then w_s v else 0) +
    ((C'.filter (fun p ↦ p.1 == v)).map (fun p ↦ w' p / (-h v))).sum +
    ((C'.filter (fun p ↦ p.2 == some v)).map (fun p ↦ w' p / h v)).sum
  have hd_eq_c : ∀ v ∈ σ, d v = c v := by
    have hC_disj : ∀ p ∈ C, ∀ v ∈ τ₀, cutVertex h p ≠ v :=
      fun p hp v hv ↦ cutVertex_not_mem_zero h hσ (hC_mem p hp) (hτ₀_sub hv) (hτ₀_zero v hv)
    have hτ₀_disj : Disjoint τ₀ (C.map (cutVertex h)).toFinset := by
      rw [Finset.disjoint_left]
      intro v hv hmem
      obtain ⟨p, hp, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
      exact hC_disj p hp v hv heq
    have hsum_s : ∀ {M : Type} [AddCommMonoid M] (g : 𝔼 m → M),
        ∑ z ∈ s, g z = (∑ v ∈ τ₀, g v) + (C.map (fun p ↦ g (cutVertex h p))).sum := by
      intro M _ g
      rw [hs_eq, Finset.sum_union hτ₀_disj]
      congr 1
      have hnd_img : (C.map (cutVertex h)).Nodup := by
        rw [List.nodup_map_iff_inj_on (List.nodup_iff_pairwise_ne.mpr (hC_pw.imp fun h ↦ h.2))]
        exact hC'_inj
      exact (List.sum_toFinset _ hnd_img).trans (by rw [List.map_map]; rfl)
    have hC_filter_w :
        (C.map (fun p ↦ w_s (cutVertex h p))).sum =
        (C'.map (fun p ↦ w_s (cutVertex h p))).sum := by
      have hC_sub_s : ∀ p ∈ C, cutVertex h p ∈ s := fun p hp ↦ by
        rw [hs_eq]; exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
      suffices ∀ L : List (𝔼 m × Option (𝔼 m)), (∀ p ∈ L, cutVertex h p ∈ s) →
          (L.map (fun p ↦ w_s (cutVertex h p))).sum =
          ((L.filter (fun p ↦ 0 < w_s (cutVertex h p))).map (fun p ↦ w_s (cutVertex h p))).sum from
        this C hC_sub_s
      intro L hL
      induction L with
      | nil => simp
      | cons p ps ih =>
        rw [List.filter_cons]
        by_cases hpos : 0 < w_s (cutVertex h p)
        · simp [hpos, List.map_cons, List.sum_cons, ih (fun q hq ↦ hL q (by simp [hq]))]
        · have hz : w_s (cutVertex h p) = 0 :=
            le_antisymm (not_lt.mp hpos) (hw0 _ (hL p (by simp)))
          simp [hpos, hz, List.map_cons, List.sum_cons, ih (fun q hq ↦ hL q (by simp [hq]))]
    have hsum_C_to_σ : (C'.map (fun p ↦ w_s (cutVertex h p))).sum =
        (∑ v ∈ σ, ((C'.filter (fun p ↦ p.1 == v)).map (fun p ↦ w' p / (-h v))).sum) +
        (∑ v ∈ σ, ((C'.filter (fun p ↦ p.2 == some v)).map (fun p ↦ w' p / h v)).sum) := by
      have hsplit_pt : ∀ p ∈ C', w_s (cutVertex h p) =
          w' p / (-h p.1) + (match p.2 with | none => 0 | some w => w' p / h w) := by
        intro p hp
        have hm := hC_mem p (hC'_sub p hp)
        cases hp2 : p.2 with
        | none =>
          have hw'p : w' p = w_s p.1 * (-h p.1) := by simp [w', hp2]
          have hcvp : cutVertex h p = p.1 := by simp [cutVertex, hp2]
          simp only [hp2]
          rw [hw'p, hcvp, add_zero]
          have hne : -h p.1 ≠ 0 := by linarith [hm.2.1]
          exact (mul_div_cancel_right₀ (w_s p.1) hne).symm
        | some w =>
          have hne1 : -h p.1 ≠ 0 := by linarith [hm.2.1]
          have hne2 : h w ≠ 0 := by linarith [(hm.2.2 w hp2).2]
          have hdiff : h w - h p.1 ≠ 0 := by linarith [hm.2.1, (hm.2.2 w hp2).2]
          have hsum_inv : 1 / (-h p.1) + 1 / h w = (h w - h p.1) / ((-h p.1) * h w) := by
            rw [div_add_div _ _ hne1 hne2]; ring
          have hw'p : w' p = w_s (cutMid h p.1 w) * ((-h p.1) * h w) / (h w - h p.1) := by
            simp only [w', hp2]; rw [hsum_inv, div_div_eq_mul_div]
          have hcvp : cutVertex h p = cutMid h p.1 w := by simp [cutVertex, hp2]
          simp only [hp2]
          rw [hw'p, hcvp]
          have h_alg (s x y : ℝ) (hx : -x ≠ 0) (hy : y ≠ 0) (hd : y - x ≠ 0) :
              s = (s * ((-x) * y) / (y - x)) / (-x) + (s * ((-x) * y) / (y - x)) / y := by
            have hx' : x ≠ 0 := neg_ne_zero.mp hx
            field_simp [hx, hx', hy, hd]; ring
          exact h_alg (w_s (cutMid h p.1 w)) (h p.1) (h w) hne1 hne2 hdiff
      have hmap_add : (C'.map (fun p ↦ w_s (cutVertex h p))).sum =
          (C'.map (fun p ↦ w' p / (-h p.1))).sum +
          (C'.map (fun p ↦ match p.2 with | none => (0 : ℝ) | some w => w' p / h w)).sum := by
        suffices ∀ L : List (𝔼 m × Option (𝔼 m)),
            (∀ p ∈ L, w_s (cutVertex h p) = w' p / (-h p.1) + (match p.2 with | none => 0 | some w => w' p / h w)) →
            (L.map (fun p ↦ w_s (cutVertex h p))).sum =
            (L.map (fun p ↦ w' p / (-h p.1))).sum +
            (L.map (fun p ↦ match p.2 with | none => (0 : ℝ) | some w => w' p / h w)).sum from
          this C' hsplit_pt
        intro L hL
        induction L with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [hL p (by simp), ih (fun q hq ↦ hL q (by simp [hq]))]; ring
      rw [hmap_add]
      congr 1
      · have h1 : (C'.map (fun p ↦ w' p / (-h p.1))).sum =
            ((σ.sort ord.le).map fun v ↦ ((C'.filter (fun p ↦ p.1 == v)).map (fun p ↦ w' p / (-h p.1))).sum).sum :=
          list_sum_partition C' Prod.fst (fun p ↦ w' p / (-h p.1)) (σ.sort ord.le)
            (σ.sort_nodup ord.le) (fun p hp ↦ (Finset.mem_sort ord.le).mpr (hC_mem p (hC'_sub p hp)).1)
        rw [h1, ← List.sum_toFinset _ (σ.sort_nodup ord.le)]
        have htofin : (σ.sort ord.le).toFinset = σ := by ext v; simp
        rw [htofin]
        refine Finset.sum_congr rfl fun v _ ↦ congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
        have := (List.mem_filter.mp hp).2; simp at this; rw [this]
      · have h2 : (C'.map (fun p ↦ match p.2 with | none => (0 : ℝ) | some w => w' p / h w)).sum =
            ((none :: (σ.sort ord.le).map some).map fun y ↦
              ((C'.filter (fun p ↦ p.2 == y)).map (fun p ↦ match p.2 with | none => (0 : ℝ) | some w => w' p / h w)).sum).sum := by
          refine list_sum_partition C' Prod.snd _ (none :: (σ.sort ord.le).map some) ?_ ?_
          · rw [List.nodup_cons]; refine ⟨?_, (σ.sort_nodup ord.le).map (fun _ _ h ↦ Option.some.inj h)⟩
            intro hm; obtain ⟨_, _, heq⟩ := List.mem_map.mp hm; cases heq
          · intro p hp
            cases hp2 : p.2 with
            | none => simp
            | some w =>
              exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, (Finset.mem_sort ord.le).mpr ((hC_mem p (hC'_sub p hp)).2.2 w hp2).1, rfl⟩)
        rw [h2, List.map_cons, List.sum_cons]
        have hnone0 : ((C'.filter (fun p ↦ p.2 == none)).map
            (fun p ↦ match p.2 with | none => (0 : ℝ) | some w => w' p / h w)).sum = 0 := by
          have : ∀ p ∈ C'.filter (fun p ↦ p.2 == none),
              (match p.2 with | none => (0 : ℝ) | some w => w' p / h w) = 0 := by
            intro p hp; have := (List.mem_filter.mp hp).2; simp at this; simp [this]
          rw [List.map_congr_left this]; simp
        rw [hnone0, zero_add, List.map_map, Function.comp_def]
        rw [← List.sum_toFinset _ (σ.sort_nodup ord.le)]
        have htofin : (σ.sort ord.le).toFinset = σ := by ext v; simp
        rw [htofin]
        refine Finset.sum_congr rfl fun v _ ↦ congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
        have := (List.mem_filter.mp hp).2; simp at this; simp [this]
    have hdsum : ∑ v ∈ σ, d v = 1 := by
      simp only [d, Finset.sum_add_distrib]
      have hτ_sum : ∑ v ∈ σ, (if v ∈ τ₀ then w_s v else 0) = ∑ v ∈ τ₀, w_s v := by
        rw [← Finset.sum_filter]; congr 1; ext v; simp; exact fun hv ↦ hτ₀_sub hv
      rw [add_assoc, hτ_sum, ← hsum_C_to_σ, ← hC_filter_w, ← hsum_s (M := ℝ) w_s, hwsum]
    have hdvsum : ∑ v ∈ σ, d v • v = x := by
      simp only [d, add_smul, Finset.sum_add_distrib]
      have hτ_smul : ∑ v ∈ σ, (if v ∈ τ₀ then w_s v else 0) • v = ∑ v ∈ τ₀, w_s v • v := by
        simp only [ite_smul, zero_smul]; rw [← Finset.sum_filter]; congr 1; ext v; simp; exact fun hv ↦ hτ₀_sub hv
      have hC_smul : (C'.map (fun p ↦ w_s (cutVertex h p) • cutVertex h p)).sum =
          (∑ v ∈ σ, ((C'.filter (fun p ↦ p.1 == v)).map (fun p ↦ w' p / (-h v))).sum • v) +
          (∑ v ∈ σ, ((C'.filter (fun p ↦ p.2 == some v)).map (fun p ↦ w' p / h v)).sum • v) := by
        have hsplit_smul : ∀ p ∈ C', w_s (cutVertex h p) • cutVertex h p =
            (w' p / (-h p.1)) • p.1 + (match p.2 with | none => (0 : 𝔼 m) | some w => (w' p / h w) • w) := by
          intro p hp
          have hm := hC_mem p (hC'_sub p hp)
          cases hp2 : p.2 with
          | none =>
            have hw'p : w' p = w_s p.1 * (-h p.1) := by simp [w', hp2]
            have hcvp : cutVertex h p = p.1 := by simp [cutVertex, hp2]
            simp only [hp2]
            rw [hw'p, hcvp, add_zero]
            have hne : -h p.1 ≠ 0 := by linarith [hm.2.1]
            congr 1; exact (mul_div_cancel_right₀ (w_s p.1) hne).symm
          | some w =>
            have hne1 : -h p.1 ≠ 0 := by linarith [hm.2.1]
            have hne2 : h w ≠ 0 := by linarith [(hm.2.2 w hp2).2]
            have hdiff : h w - h p.1 ≠ 0 := by linarith [hm.2.1, (hm.2.2 w hp2).2]
            have hsum_inv : 1 / (-h p.1) + 1 / h w = (h w - h p.1) / ((-h p.1) * h w) := by
              rw [div_add_div _ _ hne1 hne2]; ring
            have hw'p : w' p = w_s (cutMid h p.1 w) * ((-h p.1) * h w) / (h w - h p.1) := by
              simp only [w', hp2]; rw [hsum_inv, div_div_eq_mul_div]
            have ha1 : w_s (cutMid h p.1 w) * (h w / (h w - h p.1)) = w' p / (-h p.1) := by
              rw [hw'p]
              have h_a1 (s x y : ℝ) (hx : -x ≠ 0) (hd : y - x ≠ 0) :
                  s * (y / (y - x)) = (s * ((-x) * y) / (y - x)) / (-x) := by
                have hx' : x ≠ 0 := neg_ne_zero.mp hx
                field_simp [hx, hx', hd]
              exact h_a1 _ _ _ hne1 hdiff
            have ha2 : w_s (cutMid h p.1 w) * (-h p.1 / (h w - h p.1)) = w' p / h w := by
              rw [hw'p]
              have h_a2 (s x y : ℝ) (hy : y ≠ 0) (hd : y - x ≠ 0) :
                  s * (-x / (y - x)) = (s * ((-x) * y) / (y - x)) / y := by
                field_simp [hy, hd]
              exact h_a2 _ _ _ hne2 hdiff
            have hcvp : cutVertex h p = cutMid h p.1 w := by simp [cutVertex, hp2]
            simp only [hp2]; rw [hcvp]
            change w_s (cutMid h p.1 w) • ((h w / (h w - h p.1)) • p.1 + (-h p.1 / (h w - h p.1)) • w) =
              (w' p / -h p.1) • p.1 + (w' p / h w) • w
            rw [smul_add, smul_smul, smul_smul, ha1, ha2]
        have hmap_add : (C'.map (fun p ↦ w_s (cutVertex h p) • cutVertex h p)).sum =
            (C'.map (fun p ↦ (w' p / (-h p.1)) • p.1)).sum +
            (C'.map (fun p ↦ match p.2 with | none => (0 : 𝔼 m) | some w => (w' p / h w) • w)).sum := by
          suffices ∀ L : List (𝔼 m × Option (𝔼 m)),
              (∀ p ∈ L, w_s (cutVertex h p) • cutVertex h p =
                (w' p / (-h p.1)) • p.1 + (match p.2 with | none => (0 : 𝔼 m) | some w => (w' p / h w) • w)) →
              (L.map (fun p ↦ w_s (cutVertex h p) • cutVertex h p)).sum =
              (L.map (fun p ↦ (w' p / (-h p.1)) • p.1)).sum +
              (L.map (fun p ↦ match p.2 with | none => (0 : 𝔼 m) | some w => (w' p / h w) • w)).sum from
            this C' hsplit_smul
          intro L hL
          induction L with
          | nil => simp
          | cons p ps ih =>
            simp only [List.map_cons, List.sum_cons]
            rw [hL p (by simp), ih (fun q hq ↦ hL q (by simp [hq]))]; abel
        rw [hmap_add]
        congr 1
        · have h1 : (C'.map (fun p ↦ (w' p / (-h p.1)) • p.1)).sum =
              ((σ.sort ord.le).map fun v ↦ ((C'.filter (fun p ↦ p.1 == v)).map (fun p ↦ (w' p / (-h p.1)) • p.1)).sum).sum :=
            list_sum_partition C' Prod.fst _ (σ.sort ord.le)
              (σ.sort_nodup ord.le) (fun p hp ↦ (Finset.mem_sort ord.le).mpr (hC_mem p (hC'_sub p hp)).1)
          rw [h1, ← List.sum_toFinset _ (σ.sort_nodup ord.le)]
          have htofin : (σ.sort ord.le).toFinset = σ := by ext v; simp
          rw [htofin]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hL : ∀ p ∈ C'.filter (fun p ↦ p.1 == v), (w' p / (-h p.1)) • p.1 = (w' p / (-h v)) • v := by
            intro p hp; have := (List.mem_filter.mp hp).2; simp at this; rw [this]
          rw [List.map_congr_left hL]
          clear * -
          induction (C'.filter (fun p ↦ p.1 == v)) with
          | nil => simp
          | cons p ps ih => simp [List.map_cons, List.sum_cons, ih, add_smul]
        · have h2 : (C'.map (fun p ↦ match p.2 with | none => (0 : 𝔼 m) | some w => (w' p / h w) • w)).sum =
              ((none :: (σ.sort ord.le).map some).map fun y ↦
                ((C'.filter (fun p ↦ p.2 == y)).map (fun p ↦ match p.2 with | none => (0 : 𝔼 m) | some w => (w' p / h w) • w)).sum).sum := by
            refine list_sum_partition C' Prod.snd _ (none :: (σ.sort ord.le).map some) ?_ ?_
            · rw [List.nodup_cons]; refine ⟨?_, (σ.sort_nodup ord.le).map (fun _ _ h ↦ Option.some.inj h)⟩
              intro hm; obtain ⟨_, _, heq⟩ := List.mem_map.mp hm; cases heq
            · intro p hp
              cases hp2 : p.2 with
              | none => simp
              | some w =>
                exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, (Finset.mem_sort ord.le).mpr ((hC_mem p (hC'_sub p hp)).2.2 w hp2).1, rfl⟩)
          rw [h2, List.map_cons, List.sum_cons]
          have hnone0 : ((C'.filter (fun p ↦ p.2 == none)).map
              (fun p ↦ match p.2 with | none => (0 : 𝔼 m) | some w => (w' p / h w) • w)).sum = 0 := by
            have : ∀ p ∈ C'.filter (fun p ↦ p.2 == none),
                (match p.2 with | none => (0 : 𝔼 m) | some w => (w' p / h w) • w) = 0 := by
              intro p hp; have := (List.mem_filter.mp hp).2; simp at this; simp [this]
            rw [List.map_congr_left this]; simp
          rw [hnone0, zero_add, List.map_map, Function.comp_def]
          rw [← List.sum_toFinset _ (σ.sort_nodup ord.le)]
          have htofin : (σ.sort ord.le).toFinset = σ := by ext v; simp
          rw [htofin]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hL : ∀ p ∈ C'.filter (fun p ↦ p.2 == some v),
              (match p.2 with | none => (0 : 𝔼 m) | some w => (w' p / h w) • w) = (w' p / h v) • v := by
            intro p hp; have := (List.mem_filter.mp hp).2; simp at this; simp [this]
          rw [List.map_congr_left hL]
          clear * -
          induction (C'.filter (fun p ↦ p.2 == some v)) with
          | nil => simp
          | cons p ps ih => simp [List.map_cons, List.sum_cons, ih, add_smul]
      have hC_smul_eq : (C'.map (fun p ↦ w_s (cutVertex h p) • cutVertex h p)).sum =
          (C.map (fun p ↦ w_s (cutVertex h p) • cutVertex h p)).sum := by
        have hC_sub_s : ∀ p ∈ C, cutVertex h p ∈ s := fun p hp ↦ by
          rw [hs_eq]; exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
        suffices ∀ L : List (𝔼 m × Option (𝔼 m)), (∀ p ∈ L, cutVertex h p ∈ s) →
            ((L.filter (fun p ↦ 0 < w_s (cutVertex h p))).map (fun p ↦ w_s (cutVertex h p) • cutVertex h p)).sum =
            (L.map (fun p ↦ w_s (cutVertex h p) • cutVertex h p)).sum from
          this C hC_sub_s
        intro L hL
        induction L with
        | nil => simp
        | cons p ps ih =>
          rw [List.filter_cons]
          by_cases hpos : 0 < w_s (cutVertex h p)
          · simp [hpos, List.map_cons, List.sum_cons, ih (fun q hq ↦ hL q (by simp [hq]))]
          · have hz : w_s (cutVertex h p) = 0 :=
              le_antisymm (not_lt.mp hpos) (hw0 _ (hL p (by simp)))
            simp [hpos, hz, List.map_cons, List.sum_cons, ih (fun q hq ↦ hL q (by simp [hq]))]
      rw [add_assoc, hτ_smul, ← hC_smul, hC_smul_eq, ← hsum_s (M := 𝔼 m) (fun z ↦ w_s z • z), hwx]
    have hdiff_sum : ∑ v : σ, (d v - c v) = 0 := by
      have : ∀ f : 𝔼 m → ℝ, ∑ v : σ, f v = ∑ v ∈ σ, f v := fun f ↦ Finset.sum_coe_sort σ f
      simp_rw [Finset.sum_sub_distrib, this, hdsum, hcsum, sub_self]
    have hdiff_vsum : ∑ v : σ, (d v - c v) • (v : 𝔼 m) = 0 := by
      have h1 : ∑ v : σ, d v • (v : 𝔼 m) = ∑ v ∈ σ, d v • v := Finset.sum_coe_sort σ (fun v ↦ d v • v)
      have h2 : ∑ v : σ, c v • (v : 𝔼 m) = ∑ v ∈ σ, c v • v := Finset.sum_coe_sort σ (fun v ↦ c v • v)
      simp_rw [sub_smul, Finset.sum_sub_distrib, h1, h2, hdvsum, hcx, sub_self]
    intro v hv
    exact sub_eq_zero.mp (hσ.eq_zero_of_sum_eq_zero hdiff_sum hdiff_vsum ⟨v, hv⟩ (Finset.mem_univ _))
  -- Now prove the 6 conclusions
  intro σ' τ₀' σ_neg' σ_pos' A B l₁ l₂_pos l₂ a b
  have hp1_mem : ∀ p ∈ C', p.1 ∈ l₁ := by
    intro p hp
    have hm := hC_mem p (hC'_sub p hp)
    have hwp := hw'_pos p hp
    rw [Finset.mem_sort]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm.1, ?_⟩, hm.2.1⟩
    rw [← hd_eq_c p.1 hm.1]
    have hterm : w' p / (-h p.1) ≤ ((C'.filter (fun q ↦ q.1 == p.1)).map (fun q ↦ w' q / (-h p.1))).sum := by
      have hmem_f : p ∈ C'.filter (fun q ↦ q.1 == p.1) := List.mem_filter.mpr ⟨hp, by simp⟩
      have hnn : ∀ r ∈ (C'.filter (fun q ↦ q.1 == p.1)).map (fun q ↦ w' q / (-h p.1)), 0 ≤ r := by
        intro r hr; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
        exact div_nonneg (hw'_pos q (List.mem_filter.mp hq).1).le (neg_pos.mpr hm.2.1).le
      exact List.single_le_sum hnn _ (List.mem_map.mpr ⟨p, hmem_f, rfl⟩)
    have hpos1 : 0 < w' p / (-h p.1) := div_pos hwp (neg_pos.mpr hm.2.1)
    have h0_1 : 0 ≤ if p.1 ∈ τ₀ then w_s p.1 else 0 := by
      split_ifs with ht
      · exact hw0 p.1 (by rw [hs_eq]; exact Finset.mem_union_left _ ht)
      · exact le_rfl
    have h0_3 : 0 ≤ ((C'.filter (fun q ↦ q.2 == some p.1)).map (fun q ↦ w' q / h p.1)).sum := by
      apply List.sum_nonneg; intro r hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      have hq2 : q.2 = some p.1 := by simpa using (List.mem_filter.mp hq).2
      have hlt := (hC_mem q (hC'_sub q (List.mem_filter.mp hq).1)).2.2 p.1 hq2
      exact div_nonneg (hw'_pos q (List.mem_filter.mp hq).1).le hlt.2.le
    dsimp [d]; linarith
  have hp2_some_mem : ∀ p ∈ C', ∀ w, p.2 = some w → w ∈ σ_pos' := by
    intro p hp w hp2
    have hm := hC_mem p (hC'_sub p hp)
    have hw := hm.2.2 w hp2
    have hwp := hw'_pos p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hw.1, ?_⟩, hw.2⟩
    rw [← hd_eq_c w hw.1]
    have hterm : w' p / h w ≤ ((C'.filter (fun q ↦ q.2 == some w)).map (fun q ↦ w' q / h w)).sum := by
      have hmem_f : p ∈ C'.filter (fun q ↦ q.2 == some w) := List.mem_filter.mpr ⟨hp, by simp [hp2]⟩
      have hnn : ∀ r ∈ (C'.filter (fun q ↦ q.2 == some w)).map (fun q ↦ w' q / h w), 0 ≤ r := by
        intro r hr; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
        exact div_nonneg (hw'_pos q (List.mem_filter.mp hq).1).le hw.2.le
      exact List.single_le_sum hnn _ (List.mem_map.mpr ⟨p, hmem_f, rfl⟩)
    have hpos3 : 0 < w' p / h w := div_pos hwp hw.2
    have h0_1 : 0 ≤ if w ∈ τ₀ then w_s w else 0 := by
      split_ifs with ht
      · exact hw0 w (by rw [hs_eq]; exact Finset.mem_union_left _ ht)
      · exact le_rfl
    have h0_2 : 0 ≤ ((C'.filter (fun q ↦ q.1 == w)).map (fun q ↦ w' q / (-h w))).sum := by
      apply List.sum_nonneg; intro r hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      have hq1 : q.1 = w := by simpa using (List.mem_filter.mp hq).2
      have hlt := (hC_mem q (hC'_sub q (List.mem_filter.mp hq).1)).2.1
      rw [hq1] at hlt
      exact div_nonneg (hw'_pos q (List.mem_filter.mp hq).1).le (neg_pos.mpr hlt).le
    dsimp [d]; linarith
  have hsum_fst : ∀ u ∈ l₁, ((C'.filter (fun q ↦ q.1 == u)).map w').sum = a u := by
    intro u hu
    have hu_mem := (Finset.mem_filter.mp ((Finset.mem_sort ord.le).mp hu)).1
    have hu_neg := (Finset.mem_filter.mp ((Finset.mem_sort ord.le).mp hu)).2
    have hu_σ := (Finset.mem_filter.mp hu_mem).1
    dsimp [a]; rw [← hd_eq_c u hu_σ]
    have hτu : u ∉ τ₀ := fun ht ↦ by linarith [hτ₀_zero u ht]
    have hposu : C'.filter (fun q ↦ q.2 == some u) = [] := by
      rw [List.filter_eq_nil_iff]; intro q hq
      simp only [beq_iff_eq]; intro hq2
      linarith [(hC_mem q (hC'_sub q hq)).2.2 u hq2]
    have hdiv : ((C'.filter (fun q ↦ q.1 == u)).map (fun q ↦ w' q / (-h u))).sum =
        ((C'.filter (fun q ↦ q.1 == u)).map w').sum / (-h u) := by
      have hL : ∀ q ∈ C'.filter (fun q ↦ q.1 == u), w' q / (-h u) = w' q * (-h u)⁻¹ := fun _ _ ↦ div_eq_mul_inv _ _
      rw [List.map_congr_left hL, List.sum_map_mul_right, div_eq_mul_inv]
    dsimp [d, a]; simp only [hτu, ↓reduceIte, hposu, List.map_nil, List.sum_nil, zero_add, add_zero, hdiv]
    exact (div_mul_cancel₀ _ (neg_pos.mpr hu_neg).ne').symm
  have hsum_some : ∀ w ∈ σ_pos', ((C'.filter (fun q ↦ q.2 == some w)).map w').sum = b (some w) := by
    intro w hw
    have hw_mem := (Finset.mem_filter.mp hw).1
    have hw_pos := (Finset.mem_filter.mp hw).2
    have hw_σ := (Finset.mem_filter.mp hw_mem).1
    dsimp [b]; rw [← hd_eq_c w hw_σ]
    have hτw : w ∉ τ₀ := fun ht ↦ by linarith [hτ₀_zero w ht]
    have hnegw : C'.filter (fun q ↦ q.1 == w) = [] := by
      rw [List.filter_eq_nil_iff]; intro q hq
      simp only [beq_iff_eq]; intro hq1
      have := (hC_mem q (hC'_sub q hq)).2.1
      rw [hq1] at this; linarith
    have hdiv : ((C'.filter (fun q ↦ q.2 == some w)).map (fun q ↦ w' q / h w)).sum =
        ((C'.filter (fun q ↦ q.2 == some w)).map w').sum / h w := by
      have hL : ∀ q ∈ C'.filter (fun q ↦ q.2 == some w), w' q / h w = w' q * (h w)⁻¹ := fun _ _ ↦ div_eq_mul_inv _ _
      rw [List.map_congr_left hL, List.sum_map_mul_right, div_eq_mul_inv]
    dsimp [d, b]; simp only [hτw, ↓reduceIte, hnegw, List.map_nil, List.sum_nil, zero_add, add_zero, hdiv]
    exact (div_mul_cancel₀ _ hw_pos.ne').symm
  have hA_eq : A = (C'.map w').sum := by
    have h1 := list_sum_partition C' Prod.fst w' l₁ (σ_neg'.sort_nodup ord.le) hp1_mem
    rw [h1]
    have h2 : (l₁.map fun u ↦ ((C'.filter (fun q ↦ q.1 == u)).map w').sum).sum = (l₁.map a).sum := by
      congr 1; exact List.map_congr_left hsum_fst
    rw [h2, ← List.sum_toFinset _ (σ_neg'.sort_nodup ord.le)]
    have : (σ_neg'.sort ord.le).toFinset = σ_neg' := by ext z; simp
    rw [this]
  have hB_eq : B + ((C'.filter (fun q ↦ q.2 == none)).map w').sum = (C'.map w').sum := by
    have hl₂_all_nd : (none :: l₂_pos).Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, (σ_pos'.sort_nodup ord.le).map (fun _ _ h ↦ Option.some.inj h)⟩
      intro hm; obtain ⟨_, _, heq⟩ := List.mem_map.mp hm; cases heq
    have h1 : (C'.map w').sum =
        ((none :: l₂_pos).map fun y ↦ ((C'.filter (fun q ↦ q.2 == y)).map w').sum).sum := by
      refine list_sum_partition C' Prod.snd w' (none :: l₂_pos) hl₂_all_nd ?_
      intro q hq
      cases hq2 : q.2 with
      | none => simp
      | some w =>
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, (Finset.mem_sort ord.le).mpr (hp2_some_mem q hq w hq2), rfl⟩)
    rw [h1, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    have h2 : ((σ_pos'.sort ord.le).map fun w ↦ ((C'.filter (fun q ↦ q.2 == some w)).map w').sum).sum = B := by
      have h3 : ((σ_pos'.sort ord.le).map fun w ↦ ((C'.filter (fun q ↦ q.2 == some w)).map w').sum).sum =
          ((σ_pos'.sort ord.le).map fun w ↦ b (some w)).sum := by
        congr 1; apply List.map_congr_left; intro w hw
        exact hsum_some w ((Finset.mem_sort ord.le).mp hw)
      rw [h3, ← List.sum_toFinset _ (σ_pos'.sort_nodup ord.le)]
      have : (σ_pos'.sort ord.le).toFinset = σ_pos' := by ext z; simp
      rw [this]
    rw [h2, add_comm]
  have hnone_sum : ((C'.filter (fun q ↦ q.2 == none)).map w').sum = A - B := by linarith
  refine ⟨C', w', hC'_pw, ?_, hsum_fst, ?_, ?_, ?_⟩
  · intro p hp
    refine ⟨hp1_mem p hp, ?_, hw'_pos p hp⟩
    cases hp2 : p.2 with
    | none =>
      have hlt : B < A := by
        have hmem_f : p ∈ C'.filter (fun q ↦ q.2 == none) := List.mem_filter.mpr ⟨hp, by simp [hp2]⟩
        have hnn : ∀ r ∈ (C'.filter (fun q ↦ q.2 == none)).map w', 0 ≤ r := by
          intro r hr; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
          exact (hw'_pos q (List.mem_filter.mp hq).1).le
        have hle := List.single_le_sum hnn (w' p) (List.mem_map.mpr ⟨p, hmem_f, rfl⟩)
        linarith [hw'_pos p hp]
      dsimp [l₂]; rw [if_pos hlt]; simp [hp2]
    | some w =>
      have hw := hp2_some_mem p hp w hp2
      have hmem_pos : some w ∈ l₂_pos := List.mem_map.mpr ⟨w, (Finset.mem_sort ord.le).mpr hw, rfl⟩
      dsimp [l₂]; split_ifs
      · exact List.mem_cons_of_mem _ hmem_pos
      · exact hmem_pos
  · intro y hy
    cases y with
    | none => exact hnone_sum
    | some w =>
      have hw : w ∈ σ_pos' := by
        dsimp [l₂] at hy
        split_ifs at hy
        · simp only [List.mem_cons] at hy
          rcases hy with hno | hy'
          · cases hno
          · obtain ⟨w₀, hw₀, heq⟩ := List.mem_map.mp hy'
            rw [← Option.some.inj heq]; exact (Finset.mem_sort ord.le).mp hw₀
        · obtain ⟨w₀, hw₀, heq⟩ := List.mem_map.mp hy
          rw [← Option.some.inj heq]; exact (Finset.mem_sort ord.le).mp hw₀
      exact hsum_some w hw
  · intro z hz
    rcases Finset.mem_union.mp hz with hzC | hzτ
    · rw [hs_eq]; apply Finset.mem_union_right
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hzC)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hC'_sub p hp, rfl⟩)
    · have hz_mem := (Finset.mem_filter.mp hzτ).1
      have hz_zero := (Finset.mem_filter.mp hzτ).2
      have hz_σ := (Finset.mem_filter.mp hz_mem).1
      have hz_c := (Finset.mem_filter.mp hz_mem).2
      rw [← hd_eq_c z hz_σ] at hz_c
      have hnegz : C'.filter (fun q ↦ q.1 == z) = [] := by
        rw [List.filter_eq_nil_iff]; intro q hq; simp only [beq_iff_eq]; intro hq1
        have := (hC_mem q (hC'_sub q hq)).2.1; rw [hq1] at this; linarith
      have hposz : C'.filter (fun q ↦ q.2 == some z) = [] := by
        rw [List.filter_eq_nil_iff]; intro q hq; simp only [beq_iff_eq]; intro hq2
        linarith [(hC_mem q (hC'_sub q hq)).2.2 z hq2]
      dsimp [d] at hz_c
      simp only [hnegz, hposz, List.map_nil, List.sum_nil, add_zero] at hz_c
      by_cases hzt : z ∈ τ₀
      · rw [hs_eq]; exact Finset.mem_union_left _ hzt
      · simp [hzt] at hz_c
  · let K₀ := (C'.map (cutVertex h)).toFinset ∪ τ₀'
    have hK₀_sub : K₀ ⊆ s := by
      intro z hz
      rcases Finset.mem_union.mp hz with hzC | hzτ
      · rw [hs_eq]; apply Finset.mem_union_right
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hzC)
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hC'_sub p hp, rfl⟩)
      · have hz_mem := (Finset.mem_filter.mp hzτ).1
        have hz_zero := (Finset.mem_filter.mp hzτ).2
        have hz_σ := (Finset.mem_filter.mp hz_mem).1
        have hz_c := (Finset.mem_filter.mp hz_mem).2
        rw [← hd_eq_c z hz_σ] at hz_c
        have hnegz : C'.filter (fun q ↦ q.1 == z) = [] := by
          rw [List.filter_eq_nil_iff]; intro q hq; simp only [beq_iff_eq]; intro hq1
          have := (hC_mem q (hC'_sub q hq)).2.1; rw [hq1] at this; linarith
        have hposz : C'.filter (fun q ↦ q.2 == some z) = [] := by
          rw [List.filter_eq_nil_iff]; intro q hq; simp only [beq_iff_eq]; intro hq2
          linarith [(hC_mem q (hC'_sub q hq)).2.2 z hq2]
        dsimp [d] at hz_c
        simp only [hnegz, hposz, List.map_nil, List.sum_nil, add_zero] at hz_c
        by_cases hzt : z ∈ τ₀
        · rw [hs_eq]; exact Finset.mem_union_left _ hzt
        · simp [hzt] at hz_c
    have hK₀_pos : ∀ z ∈ s, 0 < w_s z → z ∈ K₀ := by
      intro z hzs hzw
      rw [hs_eq] at hzs
      rcases Finset.mem_union.mp hzs with hzτ | hzC
      · apply Finset.mem_union_right
        have hzs_σ := hτ₀_sub hzτ
        have hzz := hτ₀_zero z hzτ
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hzs_σ, ?_⟩, hzz⟩
        rw [← hd_eq_c z hzs_σ]
        have h0_2 : 0 ≤ ((C'.filter (fun q ↦ q.1 == z)).map (fun q ↦ w' q / (-h z))).sum := by
          apply List.sum_nonneg; intro r hr
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
          have hq1 : q.1 = z := by simpa using (List.mem_filter.mp hq).2
          have hlt := (hC_mem q (hC'_sub q (List.mem_filter.mp hq).1)).2.1
          rw [hq1] at hlt; exact div_nonneg (hw'_pos q (List.mem_filter.mp hq).1).le (neg_pos.mpr hlt).le
        have h0_3 : 0 ≤ ((C'.filter (fun q ↦ q.2 == some z)).map (fun q ↦ w' q / h z)).sum := by
          apply List.sum_nonneg; intro r hr
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
          have hq2 : q.2 = some z := by simpa using (List.mem_filter.mp hq).2
          exact div_nonneg (hw'_pos q (List.mem_filter.mp hq).1).le ((hC_mem q (hC'_sub q (List.mem_filter.mp hq).1)).2.2 z hq2).2.le
        dsimp [d]; rw [if_pos hzτ]; linarith
      · apply Finset.mem_union_left
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hzC)
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true hzw⟩, rfl⟩)
    have hsum1 : ∑ z ∈ K₀, w_s z = 1 := by
      rw [← hwsum, ← Finset.sum_sdiff hK₀_sub]
      have h0 : ∑ z ∈ s \ K₀, w_s z = 0 := by
        apply Finset.sum_eq_zero; intro z hz
        obtain ⟨hzs, hnz⟩ := Finset.mem_sdiff.mp hz
        by_contra hne
        have hlt : 0 < w_s z := lt_of_le_of_ne (hw0 z hzs) (Ne.symm hne)
        exact hnz (hK₀_pos z hzs hlt)
      rw [h0, zero_add]
    have hsum2 : ∑ z ∈ K₀, w_s z • z = x := by
      rw [← hwx, ← Finset.sum_sdiff hK₀_sub]
      have h0 : ∑ z ∈ s \ K₀, w_s z • z = 0 := by
        apply Finset.sum_eq_zero; intro z hz
        obtain ⟨hzs, hnz⟩ := Finset.mem_sdiff.mp hz
        have : w_s z = 0 := by
          by_contra hne
          exact hnz (hK₀_pos z hzs (lt_of_le_of_ne (hw0 z hzs) (Ne.symm hne)))
        simp [this]
      rw [h0, zero_add]
    rw [Finset.convexHull_eq]
    refine ⟨w_s, fun z hz ↦ hw0 z (hK₀_sub hz), hsum1, ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsum1]
    simpa using hsum2

private lemma negCutFace_canonical_same {m : ℕ} (ord : LinearOrder (𝔼 m))
    (h : 𝔼 m →ᵃ[ℝ] ℝ) {σ₁ σ₂ s₁ s₂ : Finset (𝔼 m)}
    (hσ₁ : AffineIndependent ℝ ((↑) : σ₁ → 𝔼 m))
    (hσ₂ : AffineIndependent ℝ ((↑) : σ₂ → 𝔼 m))
    (hs₁ : isNegCutFace ord h σ₁ s₁) (hs₂ : isNegCutFace ord h σ₂ s₂)
    {x : 𝔼 m} (hx₁ : x ∈ convexHull ℝ (s₁ : Set (𝔼 m)))
    (hx₂ : x ∈ convexHull ℝ (s₂ : Set (𝔼 m)))
    (hx₁₂ : x ∈ convexHull ℝ ((σ₁ ∩ σ₂ : Finset (𝔼 m)) : Set (𝔼 m))) :
    x ∈ convexHull ℝ ((s₁ ∩ s₂ : Finset (𝔼 m)) : Set (𝔼 m)) := by
  classical
  letI := ord
  rw [Finset.convexHull_eq] at hx₁₂
  obtain ⟨c₀, hc₀0, hc₀sum, hc₀x⟩ := hx₁₂
  rw [Finset.centerMass_eq_of_sum_1 _ _ hc₀sum] at hc₀x
  simp only [id_eq] at hc₀x
  let c : 𝔼 m → ℝ := fun v ↦ if v ∈ σ₁ ∩ σ₂ then c₀ v else 0
  have hc1 : ∀ v ∈ σ₁, 0 ≤ c v := fun v hv ↦ by
    dsimp [c]; split_ifs with h12
    · exact hc₀0 v h12
    · exact le_rfl
  have hc2 : ∀ v ∈ σ₂, 0 ≤ c v := fun v hv ↦ by
    dsimp [c]; split_ifs with h12
    · exact hc₀0 v h12
    · exact le_rfl
  have hsum1 : ∑ v ∈ σ₁, c v = 1 := by
    dsimp [c]; rw [← Finset.sum_filter]
    have : σ₁.filter (fun v ↦ v ∈ σ₁ ∩ σ₂) = σ₁ ∩ σ₂ := by ext v; simp
    rw [this, hc₀sum]
  have hsum2 : ∑ v ∈ σ₂, c v = 1 := by
    dsimp [c]; rw [← Finset.sum_filter]
    have : σ₂.filter (fun v ↦ v ∈ σ₁ ∩ σ₂) = σ₁ ∩ σ₂ := by ext v; simp
    rw [this, hc₀sum]
  have hx_eq1 : ∑ v ∈ σ₁, c v • v = x := by
    dsimp [c]; simp only [ite_smul, zero_smul]; rw [← Finset.sum_filter]
    have : σ₁.filter (fun v ↦ v ∈ σ₁ ∩ σ₂) = σ₁ ∩ σ₂ := by ext v; simp
    rw [this, hc₀x]
  have hx_eq2 : ∑ v ∈ σ₂, c v • v = x := by
    dsimp [c]; simp only [ite_smul, zero_smul]; rw [← Finset.sum_filter]
    have : σ₂.filter (fun v ↦ v ∈ σ₁ ∩ σ₂) = σ₁ ∩ σ₂ := by ext v; simp
    rw [this, hc₀x]
  have hfilt : σ₁.filter (fun v ↦ 0 < c v) = σ₂.filter (fun v ↦ 0 < c v) := by
    ext v; simp only [Finset.mem_filter, c]
    split_ifs with h12
    · constructor
      · rintro ⟨_, hpos⟩; exact ⟨(Finset.mem_inter.mp h12).2, hpos⟩
      · rintro ⟨_, hpos⟩; exact ⟨(Finset.mem_inter.mp h12).1, hpos⟩
    · simp
  obtain ⟨C₁, w₁, hpw₁, hmem₁, hfst₁, hsnd₁, hsub₁, hxK₁⟩ :=
    negCutFace_canonical ord h hσ₁ hs₁ hx₁ c hc1 hsum1 hx_eq1
  obtain ⟨C₂, w₂, hpw₂, hmem₂, hfst₂, hsnd₂, hsub₂, _⟩ :=
    negCutFace_canonical ord h hσ₂ hs₂ hx₂ c hc2 hsum2 hx_eq2
  rw [← hfilt] at hmem₂ hfst₂ hsnd₂ hsub₂
  let σ' := σ₁.filter (fun v ↦ 0 < c v)
  let τ₀' := {v ∈ σ' | h v = 0}
  let σ_neg' := {v ∈ σ' | h v < 0}
  let σ_pos' := {v ∈ σ' | 0 < h v}
  let A := ∑ u ∈ σ_neg', c u * (-h u)
  let B := ∑ w ∈ σ_pos', c w * h w
  let l₁ := σ_neg'.sort ord.le
  let l₂_pos := (σ_pos'.sort ord.le).map some
  let l₂ := if B < A then none :: l₂_pos else l₂_pos
  have hfst_all : ∀ u : 𝔼 m, ((C₁.filter (fun p ↦ p.1 == u)).map w₁).sum =
      ((C₂.filter (fun p ↦ p.1 == u)).map w₂).sum := by
    intro u
    by_cases hu : u ∈ l₁
    · rw [hfst₁ u hu, hfst₂ u hu]
    · have h1 : C₁.filter (fun p ↦ p.1 == u) = [] := by
        rw [List.filter_eq_nil_iff]; intro p hp; simp only [beq_iff_eq]; intro hpu
        exact hu (hpu ▸ (hmem₁ p hp).1)
      have h2 : C₂.filter (fun p ↦ p.1 == u) = [] := by
        rw [List.filter_eq_nil_iff]; intro p hp; simp only [beq_iff_eq]; intro hpu
        exact hu (hpu ▸ (hmem₂ p hp).1)
      rw [h1, h2]; simp
  have hsnd_all : ∀ y : Option (𝔼 m), ((C₁.filter (fun p ↦ p.2 == y)).map w₁).sum =
      ((C₂.filter (fun p ↦ p.2 == y)).map w₂).sum := by
    intro y
    by_cases hy : y ∈ l₂
    · rw [hsnd₁ y hy, hsnd₂ y hy]
    · have h1 : C₁.filter (fun p ↦ p.2 == y) = [] := by
        rw [List.filter_eq_nil_iff]; intro p hp; simp only [beq_iff_eq]; intro hpy
        exact hy (hpy ▸ (hmem₁ p hp).2.1)
      have h2 : C₂.filter (fun p ↦ p.2 == y) = [] := by
        rw [List.filter_eq_nil_iff]; intro p hp; simp only [beq_iff_eq]; intro hpy
        exact hy (hpy ▸ (hmem₂ p hp).2.1)
      rw [h1, h2]; simp
  have huniq := northwest_corner_unique C₁ C₂ w₁ w₂ hpw₁ hpw₂
    (fun p hp ↦ (hmem₁ p hp).2.2) (fun p hp ↦ (hmem₂ p hp).2.2) hfst_all hsnd_all
  have hC_eq : C₁ = C₂ := huniq.1
  have hK₀_sub : (C₁.map (cutVertex h)).toFinset ∪ τ₀' ⊆ s₁ ∩ s₂ := by
    refine Finset.subset_inter hsub₁ ?_
    rw [hC_eq]; exact hsub₂
  exact convexHull_mono (Finset.coe_subset.mpr hK₀_sub) hxK₁

private lemma negCutFace_canonical_opp {m : ℕ} (ord : LinearOrder (𝔼 m))
    (h : 𝔼 m →ᵃ[ℝ] ℝ) {σ₁ σ₂ s₁ s₂ : Finset (𝔼 m)}
    (hσ₁ : AffineIndependent ℝ ((↑) : σ₁ → 𝔼 m))
    (hσ₂ : AffineIndependent ℝ ((↑) : σ₂ → 𝔼 m))
    (hs₁ : isNegCutFace ord h σ₁ s₁) (hs₂ : isNegCutFace ord (-h) σ₂ s₂)
    {x : 𝔼 m} (hx₁ : x ∈ convexHull ℝ (s₁ : Set (𝔼 m)))
    (hx₂ : x ∈ convexHull ℝ (s₂ : Set (𝔼 m)))
    (hx₁₂ : x ∈ convexHull ℝ ((σ₁ ∩ σ₂ : Finset (𝔼 m)) : Set (𝔼 m))) :
    x ∈ convexHull ℝ ((s₁ ∩ s₂ : Finset (𝔼 m)) : Set (𝔼 m)) := by
  classical
  letI := ord
  have hle1 : h x ≤ 0 := isNegCutFace_sign ord h hs₁ x hx₁
  have hle2 : (-h) x ≤ 0 := isNegCutFace_sign ord (-h) hs₂ x hx₂
  have hx0 : h x = 0 := le_antisymm hle1 (neg_nonpos.mp (by simpa using hle2))
  rw [Finset.convexHull_eq] at hx₁₂
  obtain ⟨c₀, hc₀0, hc₀sum, hc₀x⟩ := hx₁₂
  rw [Finset.centerMass_eq_of_sum_1 _ _ hc₀sum] at hc₀x
  simp only [id_eq] at hc₀x
  let c : 𝔼 m → ℝ := fun v ↦ if v ∈ σ₁ ∩ σ₂ then c₀ v else 0
  have hc1 : ∀ v ∈ σ₁, 0 ≤ c v := fun v hv ↦ by
    dsimp [c]; split_ifs with h12 <;> [exact hc₀0 v h12; exact le_rfl]
  have hc2 : ∀ v ∈ σ₂, 0 ≤ c v := fun v hv ↦ by
    dsimp [c]; split_ifs with h12 <;> [exact hc₀0 v h12; exact le_rfl]
  have hsum1 : ∑ v ∈ σ₁, c v = 1 := by
    dsimp [c]; rw [← Finset.sum_filter]
    have : σ₁.filter (fun v ↦ v ∈ σ₁ ∩ σ₂) = σ₁ ∩ σ₂ := by ext v; simp
    rw [this, hc₀sum]
  have hsum2 : ∑ v ∈ σ₂, c v = 1 := by
    dsimp [c]; rw [← Finset.sum_filter]
    have : σ₂.filter (fun v ↦ v ∈ σ₁ ∩ σ₂) = σ₁ ∩ σ₂ := by ext v; simp
    rw [this, hc₀sum]
  have hx_eq1 : ∑ v ∈ σ₁, c v • v = x := by
    dsimp [c]; simp only [ite_smul, zero_smul]; rw [← Finset.sum_filter]
    have : σ₁.filter (fun v ↦ v ∈ σ₁ ∩ σ₂) = σ₁ ∩ σ₂ := by ext v; simp
    rw [this, hc₀x]
  have hx_eq2 : ∑ v ∈ σ₂, c v • v = x := by
    dsimp [c]; simp only [ite_smul, zero_smul]; rw [← Finset.sum_filter]
    have : σ₂.filter (fun v ↦ v ∈ σ₁ ∩ σ₂) = σ₁ ∩ σ₂ := by ext v; simp
    rw [this, hc₀x]
  have hfilt : σ₁.filter (fun v ↦ 0 < c v) = σ₂.filter (fun v ↦ 0 < c v) := by
    ext v; simp only [Finset.mem_filter, c]
    split_ifs with h12
    · constructor
      · rintro ⟨_, hpos⟩; exact ⟨(Finset.mem_inter.mp h12).2, hpos⟩
      · rintro ⟨_, hpos⟩; exact ⟨(Finset.mem_inter.mp h12).1, hpos⟩
    · simp
  obtain ⟨C₁, w₁, hpw₁, hmem₁, hfst₁, hsnd₁, hsub₁, hxK₁⟩ :=
    negCutFace_canonical ord h hσ₁ hs₁ hx₁ c hc1 hsum1 hx_eq1
  obtain ⟨C₂, w₂, hpw₂, hmem₂, hfst₂, hsnd₂, hsub₂, _⟩ :=
    negCutFace_canonical ord (-h) hσ₂ hs₂ hx₂ c hc2 hsum2 hx_eq2
  rw [← hfilt] at hmem₂ hfst₂ hsnd₂ hsub₂
  let σ' := σ₁.filter (fun v ↦ 0 < c v)
  let τ₀' := {v ∈ σ' | h v = 0}
  let σ_neg' := {v ∈ σ' | h v < 0}
  let σ_pos' := {v ∈ σ' | 0 < h v}
  have hτ₀_eq : {v ∈ σ' | (-h) v = 0} = τ₀' := by ext v; simp [τ₀']
  have hneg_eq : {v ∈ σ' | (-h) v < 0} = σ_pos' := by ext v; simp [σ_pos']
  have hpos_eq : {v ∈ σ' | 0 < (-h) v} = σ_neg' := by ext v; simp [σ_neg']
  let A := ∑ u ∈ σ_neg', c u * (-h u)
  let B := ∑ w ∈ σ_pos', c w * h w
  have hAB : A = B := by
    have hhx : h x = ∑ v ∈ σ₁, c v * h v := by rw [← hx_eq1]; exact affine_combo_sum_eq h σ₁ c hsum1
    have hsplit : ∑ v ∈ σ₁, c v * h v = (∑ v ∈ τ₀', c v * h v) + (∑ u ∈ σ_neg', c u * h u) + (∑ w ∈ σ_pos', c w * h w) := by
      have h0 : ∑ v ∈ σ₁, c v * h v = ∑ v ∈ σ', c v * h v := by
        rw [← Finset.sum_filter_add_sum_filter_not σ₁ (fun v ↦ 0 < c v)]
        have : ∑ v ∈ σ₁.filter (fun v ↦ ¬0 < c v), c v * h v = 0 := by
          apply Finset.sum_eq_zero; intro v hv
          have := (Finset.mem_filter.mp hv)
          have hcv : c v = 0 := le_antisymm (not_lt.mp this.2) (hc1 v this.1)
          simp [hcv]
        rw [this, add_zero]
      rw [h0]
      have hunion : σ' = (τ₀' ∪ σ_neg') ∪ σ_pos' := by
        ext v; simp only [Finset.mem_union, Finset.mem_filter, τ₀', σ_neg', σ_pos']
        constructor
        · intro hv; rcases lt_trichotomy (h v) 0 with hlt | heq | hgt
          · left; right; exact ⟨hv, hlt⟩
          · left; left; exact ⟨hv, heq⟩
          · right; exact ⟨hv, hgt⟩
        · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
      have hd1 : Disjoint τ₀' σ_neg' := Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ by linarith
      have hd2 : Disjoint (τ₀' ∪ σ_neg') σ_pos' := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ by linarith,
         Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ by linarith⟩
      rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]
    have hτz : ∑ v ∈ τ₀', c v * h v = 0 := Finset.sum_eq_zero fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
    have hAneg : A = -(∑ u ∈ σ_neg', c u * h u) := by simp [A, mul_neg, Finset.sum_neg_distrib]
    linarith [hx0, hhx, hsplit, hτz, hAneg]
  let l₁ := σ_neg'.sort ord.le
  let l₂ := (σ_pos'.sort ord.le).map some
  have hl₂_cond : ¬ (B < A) := by rw [hAB]; exact lt_irrefl _
  have hnot_opp : ¬ (∑ u ∈ σ_neg', c u * (-h) u < ∑ w ∈ σ_pos', c w * (-(-h) w)) := by
    have h1 : ∑ w ∈ σ_pos', c w * (-(-h) w) = B := by simp [B]
    have h2 : ∑ u ∈ σ_neg', c u * (-h) u = A := by simp [A]
    rw [h1, h2, hAB]; exact lt_irrefl _
  -- Swap C₂: (w, some u) ↦ (u, some w)
  have hC₂_some : ∀ p ∈ C₂, ∃ u, p.2 = some u := by
    intro p hp
    have hp2 := (hmem₂ p hp).2.1
    rw [hneg_eq, hpos_eq] at hp2
    simp only [hnot_opp, ↓reduceIte] at hp2
    obtain ⟨u, _, hu⟩ := List.mem_map.mp hp2
    exact ⟨u, hu.symm⟩
  let swap : 𝔼 m × Option (𝔼 m) → 𝔼 m × Option (𝔼 m) := fun p ↦
    match p.2 with
    | none => p
    | some u => (u, some p.1)
  let C₂' := C₂.map swap
  let w₂' : 𝔼 m × Option (𝔼 m) → ℝ := fun p ↦
    match p.2 with
    | none => w₂ p
    | some w => w₂ (w, some p.1)
  have hpw₂' : C₂'.Pairwise prodOptLt := by
    rw [List.pairwise_iff_getElem] at hpw₂ ⊢
    intro i j hi hj hij
    simp only [C₂', List.length_map] at hi hj
    simp only [C₂', List.getElem_map]
    have hpq := hpw₂ i j hi hj hij
    obtain ⟨u₁, hu₁⟩ := hC₂_some C₂[i] (List.getElem_mem hi)
    obtain ⟨u₂, hu₂⟩ := hC₂_some C₂[j] (List.getElem_mem hj)
    simp only [swap, hu₁, hu₂, prodOptLt, prodOptLe, optLe] at hpq ⊢
    refine ⟨⟨hpq.1.2, hpq.1.1⟩, fun heq ↦ hpq.2 ?_⟩
    have h1 : u₁ = u₂ := (Prod.ext_iff.mp heq).1
    have h2 : C₂[i].1 = C₂[j].1 := Option.some.inj (Prod.ext_iff.mp heq).2
    exact Prod.ext h2 (by rw [hu₁, hu₂, h1])
  have hmem₂' : ∀ p' ∈ C₂', p'.1 ∈ l₁ ∧ p'.2 ∈ l₂ ∧ 0 < w₂' p' := by
    intro p' hp'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
    obtain ⟨u, hu⟩ := hC₂_some p hp
    have hm := hmem₂ p hp
    rw [hneg_eq, hpos_eq] at hm
    simp only [hnot_opp, ↓reduceIte] at hm
    obtain ⟨u', hu'_sort, hu'_eq⟩ := List.mem_map.mp hm.2.1
    have hu'_eq' : u' = u := Option.some.inj (hu'_eq.trans hu)
    subst hu'_eq'
    refine ⟨?_, ?_, ?_⟩
    · dsimp [l₁, swap]; rw [hu]; exact hu'_sort
    · exact List.mem_map.mpr ⟨p.1, hm.1, by simp [swap, hu]⟩
    · dsimp [w₂', swap]; rw [hu]; convert hm.2.2 using 2; exact Prod.ext rfl hu.symm
  have hswap_filter_fst : ∀ u, (C₂'.filter (fun p' ↦ p'.1 == u)).map w₂' =
      (C₂.filter (fun p ↦ p.2 == some u)).map w₂ := by
    intro u
    clear * - hC₂_some
    induction C₂ with
    | nil => simp [C₂']
    | cons p ps ih =>
      obtain ⟨u₀, hu₀⟩ := hC₂_some p (by simp)
      have ih' := ih (fun q hq ↦ hC₂_some q (by simp [hq]))
      simp only [C₂', List.map_cons, List.filter_cons]
      have hcond : (swap p).1 == u ↔ p.2 == some u := by simp [swap, hu₀]
      by_cases hpu : p.2 == some u
      · have h1 : (swap p).1 == u := hcond.mpr hpu
        simp only [h1, hpu, ↓reduceIte, List.map_cons, ih']
        congr 1; dsimp [swap, w₂']; rw [hu₀]; exact congrArg w₂ (Prod.ext rfl hu₀.symm)
      · have h1 : ¬((swap p).1 == u) := fun hc ↦ hpu (hcond.mp hc)
        simp only [h1, hpu, Bool.false_eq_true, ↓reduceIte, ih']
  have hswap_filter_snd : ∀ w, (C₂'.filter (fun p' ↦ p'.2 == some w)).map w₂' =
      (C₂.filter (fun p ↦ p.1 == w)).map w₂ := by
    intro w
    clear * - hC₂_some
    induction C₂ with
    | nil => simp [C₂']
    | cons p ps ih =>
      obtain ⟨u₀, hu₀⟩ := hC₂_some p (by simp)
      have ih' := ih (fun q hq ↦ hC₂_some q (by simp [hq]))
      simp only [C₂', List.map_cons, List.filter_cons]
      have hcond : (swap p).2 == some w ↔ p.1 == w := by simp [swap, hu₀]
      by_cases hpw : p.1 == w
      · have h1 : (swap p).2 == some w := hcond.mpr hpw
        simp only [h1, hpw, ↓reduceIte, List.map_cons, ih']
        congr 1; dsimp [swap, w₂']; rw [hu₀]; exact congrArg w₂ (Prod.ext rfl hu₀.symm)
      · have h1 : ¬((swap p).2 == some w) := fun hc ↦ hpw (hcond.mp hc)
        simp only [h1, hpw, Bool.false_eq_true, ↓reduceIte, ih']
  let a : 𝔼 m → ℝ := fun u ↦ c u * (-h u)
  let b : Option (𝔼 m) → ℝ := fun y ↦ match y with | none => A - B | some w => c w * h w
  have hfst₂' : ∀ u ∈ l₁, ((C₂'.filter (fun p' ↦ p'.1 == u)).map w₂').sum = a u := by
    intro u hu
    rw [hswap_filter_fst u]
    have hu_opp : some u ∈ (if ∑ w ∈ {v ∈ σ' | 0 < (-h) v}, c w * (-h) w <
        ∑ w ∈ {v ∈ σ' | (-h) v < 0}, c w * -(-h) w
        then none :: ({v ∈ σ' | 0 < (-h) v}.sort ord.le).map some
        else ({v ∈ σ' | 0 < (-h) v}.sort ord.le).map some) := by
      rw [hneg_eq, hpos_eq]
      simp only [hnot_opp, ↓reduceIte]
      exact List.mem_map.mpr ⟨u, hu, rfl⟩
    simpa [a] using hsnd₂ (some u) hu_opp
  have hsnd₂' : ∀ y ∈ l₂, ((C₂'.filter (fun p' ↦ p'.2 == y)).map w₂').sum = b y := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
    rw [hswap_filter_snd w]
    have hw_opp : w ∈ σ_pos'.sort ord.le := hw
    rw [← hneg_eq] at hw_opp
    simpa [b] using hfst₂ w hw_opp
  have hfst_all : ∀ u : 𝔼 m, ((C₁.filter (fun p ↦ p.1 == u)).map w₁).sum =
      ((C₂'.filter (fun p ↦ p.1 == u)).map w₂').sum := by
    intro u
    by_cases hu : u ∈ l₁
    · rw [hfst₁ u hu, hfst₂' u hu]
    · have h1 : C₁.filter (fun p ↦ p.1 == u) = [] := by
        rw [List.filter_eq_nil_iff]; intro p hp; simp only [beq_iff_eq]; intro hpu
        exact hu (hpu ▸ (hmem₁ p hp).1)
      have h2 : C₂'.filter (fun p ↦ p.1 == u) = [] := by
        rw [List.filter_eq_nil_iff]; intro p hp; simp only [beq_iff_eq]; intro hpu
        exact hu (hpu ▸ (hmem₂' p hp).1)
      rw [h1, h2]; simp
  have hmem₁' : ∀ p ∈ C₁, p.1 ∈ l₁ ∧ p.2 ∈ l₂ ∧ 0 < w₁ p := fun p hp ↦ by
    have hm := hmem₁ p hp
    refine ⟨hm.1, ?_, hm.2.2⟩
    have h2 := hm.2.1
    rw [if_neg hl₂_cond] at h2
    exact h2
  have hsnd₁' : ∀ y ∈ l₂, ((C₁.filter (fun p ↦ p.2 == y)).map w₁).sum = b y := fun y hy ↦ by
    have hy' : y ∈ (if B < A then none :: l₂ else l₂) := by simpa [hl₂_cond] using hy
    exact hsnd₁ y hy'
  have hsnd_all : ∀ y : Option (𝔼 m), ((C₁.filter (fun p ↦ p.2 == y)).map w₁).sum =
      ((C₂'.filter (fun p ↦ p.2 == y)).map w₂').sum := by
    intro y
    by_cases hy : y ∈ l₂
    · rw [hsnd₁' y hy, hsnd₂' y hy]
    · have h1 : C₁.filter (fun p ↦ p.2 == y) = [] := by
        rw [List.filter_eq_nil_iff]; intro p hp; simp only [beq_iff_eq]; intro hpy
        exact hy (hpy ▸ (hmem₁' p hp).2.1)
      have h2 : C₂'.filter (fun p ↦ p.2 == y) = [] := by
        rw [List.filter_eq_nil_iff]; intro p hp; simp only [beq_iff_eq]; intro hpy
        exact hy (hpy ▸ (hmem₂' p hp).2.1)
      rw [h1, h2]; simp
  have huniq := northwest_corner_unique C₁ C₂' w₁ w₂' hpw₁ hpw₂'
    (fun p hp ↦ (hmem₁' p hp).2.2) (fun p hp ↦ (hmem₂' p hp).2.2) hfst_all hsnd_all
  have hC_eq : C₁ = C₂' := huniq.1
  have hC_img_eq : (C₂'.map (cutVertex h)).toFinset = (C₂.map (cutVertex (-h))).toFinset := by
    ext z; simp only [List.mem_toFinset, List.mem_map, C₂']
    constructor
    · rintro ⟨p', ⟨p, hp, rfl⟩, rfl⟩
      obtain ⟨u, hu⟩ := hC₂_some p hp
      refine ⟨p, hp, ?_⟩
      simp only [swap, hu, cutVertex, cutMid_neg_symm]
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨u, hu⟩ := hC₂_some p hp
      refine ⟨swap p, ⟨p, hp, rfl⟩, ?_⟩
      simp only [swap, hu, cutVertex, cutMid_neg_symm]
  have hK₀_sub : (C₁.map (cutVertex h)).toFinset ∪ τ₀' ⊆ s₁ ∩ s₂ := by
    refine Finset.subset_inter hsub₁ ?_
    rw [hC_eq, hC_img_eq, ← hτ₀_eq]
    exact hsub₂
  exact convexHull_mono (Finset.coe_subset.mpr hK₀_sub) hxK₁

theorem single_hyperplane_refinement {m : ℕ}
    (K : SimplicialComplex ℝ (𝔼 m)) (hK : K.faces.Finite)
    (h : 𝔼 m →ᵃ[ℝ] ℝ) :
    ∃ T : SimplicialComplex ℝ (𝔼 m),
      T.faces.Finite ∧ T.space = K.space ∧
      (∀ τ ∈ T.faces, ∃ σ ∈ K.faces,
        convexHull ℝ (τ : Set (𝔼 m)) ⊆ convexHull ℝ (σ : Set (𝔼 m))) ∧
      (∀ τ ∈ T.faces,
        (∀ x ∈ convexHull ℝ (τ : Set (𝔼 m)), h x ≤ 0) ∨
        (∀ x ∈ convexHull ℝ (τ : Set (𝔼 m)), 0 ≤ h x)) := by
  classical
  let ord : LinearOrder (𝔼 m) := IsWellOrder.linearOrder WellOrderingRel
  let T_faces : Set (Finset (𝔼 m)) :=
    {s | s.Nonempty ∧ ∃ σ ∈ K.faces, isNegCutFace ord h σ s ∨ isNegCutFace ord (-h) σ s}
  let T : SimplicialComplex ℝ (𝔼 m) :=
    { faces := T_faces
      indep := by
        rintro s ⟨_, σ, hσ, hs | hs⟩
        · exact isNegCutFace_affineIndependent ord h (K.indep hσ) hs
        · exact isNegCutFace_affineIndependent ord (-h) (K.indep hσ) hs
      isRelLowerSet_faces := by
        rintro s ⟨hsne, σ, hσ, hs | hs⟩
        · refine ⟨hsne, ?_⟩
          rintro t hts htne
          refine ⟨htne, σ, hσ, Or.inl ?_⟩
          exact isNegCutFace_down_closed ord h hs hts
        · refine ⟨hsne, ?_⟩
          rintro t hts htne
          refine ⟨htne, σ, hσ, Or.inr ?_⟩
          exact isNegCutFace_down_closed ord (-h) hs hts
      inter_subset_convexHull := by
        rintro s₁ s₂ ⟨_, σ₁, hσ₁, hs₁ | hs₁⟩ ⟨_, σ₂, hσ₂, hs₂ | hs₂⟩ x ⟨hx₁, hx₂⟩
        · have hxσ₁ : x ∈ convexHull ℝ (σ₁ : Set (𝔼 m)) := isNegCutFace_convexHull_subset ord h hs₁ hx₁
          have hxσ₂ : x ∈ convexHull ℝ (σ₂ : Set (𝔼 m)) := isNegCutFace_convexHull_subset ord h hs₂ hx₂
          have hx₁₂ : x ∈ convexHull ℝ ((σ₁ ∩ σ₂ : Finset (𝔼 m)) : Set (𝔼 m)) := by
            rw [Finset.coe_inter]; exact K.inter_subset_convexHull hσ₁ hσ₂ ⟨hxσ₁, hxσ₂⟩
          rw [← Finset.coe_inter]
          exact negCutFace_canonical_same ord h (K.indep hσ₁) (K.indep hσ₂) hs₁ hs₂ hx₁ hx₂ hx₁₂
        · have hxσ₁ : x ∈ convexHull ℝ (σ₁ : Set (𝔼 m)) := isNegCutFace_convexHull_subset ord h hs₁ hx₁
          have hxσ₂ : x ∈ convexHull ℝ (σ₂ : Set (𝔼 m)) := isNegCutFace_convexHull_subset ord (-h) hs₂ hx₂
          have hx₁₂ : x ∈ convexHull ℝ ((σ₁ ∩ σ₂ : Finset (𝔼 m)) : Set (𝔼 m)) := by
            rw [Finset.coe_inter]; exact K.inter_subset_convexHull hσ₁ hσ₂ ⟨hxσ₁, hxσ₂⟩
          rw [← Finset.coe_inter]
          exact negCutFace_canonical_opp ord h (K.indep hσ₁) (K.indep hσ₂) hs₁ hs₂ hx₁ hx₂ hx₁₂
        · have hxσ₁ : x ∈ convexHull ℝ (σ₁ : Set (𝔼 m)) := isNegCutFace_convexHull_subset ord (-h) hs₁ hx₁
          have hxσ₂ : x ∈ convexHull ℝ (σ₂ : Set (𝔼 m)) := isNegCutFace_convexHull_subset ord h hs₂ hx₂
          have hx₂₁ : x ∈ convexHull ℝ ((σ₂ ∩ σ₁ : Finset (𝔼 m)) : Set (𝔼 m)) := by
            rw [Finset.coe_inter]; exact K.inter_subset_convexHull hσ₂ hσ₁ ⟨hxσ₂, hxσ₁⟩
          rw [← Finset.coe_inter, Finset.inter_comm]
          exact negCutFace_canonical_opp ord h (K.indep hσ₂) (K.indep hσ₁) hs₂ hs₁ hx₂ hx₁ hx₂₁
        · have hxσ₁ : x ∈ convexHull ℝ (σ₁ : Set (𝔼 m)) := isNegCutFace_convexHull_subset ord (-h) hs₁ hx₁
          have hxσ₂ : x ∈ convexHull ℝ (σ₂ : Set (𝔼 m)) := isNegCutFace_convexHull_subset ord (-h) hs₂ hx₂
          have hx₁₂ : x ∈ convexHull ℝ ((σ₁ ∩ σ₂ : Finset (𝔼 m)) : Set (𝔼 m)) := by
            rw [Finset.coe_inter]; exact K.inter_subset_convexHull hσ₁ hσ₂ ⟨hxσ₁, hxσ₂⟩
          rw [← Finset.coe_inter]
          exact negCutFace_canonical_same ord (-h) (K.indep hσ₁) (K.indep hσ₂) hs₁ hs₂ hx₁ hx₂ hx₁₂ }
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · -- T.faces.Finite
    let cutVerts (g : 𝔼 m →ᵃ[ℝ] ℝ) (σ : Finset (𝔼 m)) : Finset (𝔼 m) :=
      σ ∪ (σ ×ˢ σ).image (fun p ↦ cutMid g p.1 p.2)
    have hsub_union : T_faces ⊆ ⋃ σ ∈ K.faces, (cutVerts h σ ∪ cutVerts (-h) σ).powerset := by
      rintro s ⟨_, σ, hσ, hs | hs⟩
      · refine Set.mem_biUnion hσ (Finset.mem_coe.mpr (Finset.mem_powerset.mpr ?_))
        obtain ⟨τ₀, C, hτ₀, _, _, hC, rfl⟩ := hs
        intro z hz
        rcases Finset.mem_union.mp hz with hzτ | hzC
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hτ₀ hzτ))
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hzC)
          have hm := hC p hp
          cases hp2 : p.2 with
          | none =>
            simp only [cutVertex, hp2]
            exact Finset.mem_union_left _ (Finset.mem_union_left _ hm.1)
          | some w =>
            have hw := hm.2.2 w hp2
            simp only [cutVertex, hp2]
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(p.1, w), Finset.mem_product.mpr ⟨hm.1, hw.1⟩, rfl⟩))
      · refine Set.mem_biUnion hσ (Finset.mem_coe.mpr (Finset.mem_powerset.mpr ?_))
        obtain ⟨τ₀, C, hτ₀, _, _, hC, rfl⟩ := hs
        intro z hz
        rcases Finset.mem_union.mp hz with hzτ | hzC
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (hτ₀ hzτ))
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hzC)
          have hm := hC p hp
          cases hp2 : p.2 with
          | none =>
            simp only [cutVertex, hp2]
            exact Finset.mem_union_right _ (Finset.mem_union_left _ hm.1)
          | some w =>
            have hw := hm.2.2 w hp2
            simp only [cutVertex, hp2]
            exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(p.1, w), Finset.mem_product.mpr ⟨hm.1, hw.1⟩, rfl⟩))
    exact (hK.biUnion fun σ _ ↦ Finset.finite_toSet _).subset hsub_union
  · -- T.space = K.space
    ext x
    simp only [SimplicialComplex.space, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨s, ⟨_, σ, hσ, hs | hs⟩, hx⟩
      · exact ⟨σ, hσ, isNegCutFace_convexHull_subset ord h hs hx⟩
      · exact ⟨σ, hσ, isNegCutFace_convexHull_subset ord (-h) hs hx⟩
    · rintro ⟨σ, hσ, hx⟩
      rcases le_total (h x) 0 with hle | hge
      · obtain ⟨s, hs_ne, his, hxs⟩ := negCut_cover ord h σ x hx hle
        exact ⟨s, ⟨hs_ne, σ, hσ, Or.inl his⟩, hxs⟩
      · obtain ⟨s, hs_ne, his, hxs⟩ := negCut_cover ord (-h) σ x hx (by simpa using neg_nonpos.mpr hge)
        exact ⟨s, ⟨hs_ne, σ, hσ, Or.inr his⟩, hxs⟩
  · rintro τ ⟨_, σ, hσ, hs | hs⟩
    · exact ⟨σ, hσ, isNegCutFace_convexHull_subset ord h hs⟩
    · exact ⟨σ, hσ, isNegCutFace_convexHull_subset ord (-h) hs⟩
  · rintro τ ⟨_, σ, hσ, hs | hs⟩
    · left; exact isNegCutFace_sign ord h hs
    · right; intro x hx; have := isNegCutFace_sign ord (-h) hs x hx; simpa using this

/-- Any finite collection of affine hyperplanes refines a finite simplicial
complex into a finer finite simplicial complex on which every hyperplane has
constant sign on each simplex. -/
theorem finite_hyperplane_refinement {m : ℕ}
    (K : SimplicialComplex ℝ (𝔼 m)) (hK : K.faces.Finite)
    (H : Finset (𝔼 m →ᵃ[ℝ] ℝ)) :
    ∃ T : SimplicialComplex ℝ (𝔼 m),
      T.faces.Finite ∧ T.space = K.space ∧
      (∀ τ ∈ T.faces, ∃ σ ∈ K.faces,
        convexHull ℝ (τ : Set (𝔼 m)) ⊆ convexHull ℝ (σ : Set (𝔼 m))) ∧
      (∀ τ ∈ T.faces, ∀ h ∈ H,
        (∀ x ∈ convexHull ℝ (τ : Set (𝔼 m)), h x ≤ 0) ∨
        (∀ x ∈ convexHull ℝ (τ : Set (𝔼 m)), 0 ≤ h x)) := by
  classical
  induction H using Finset.induction_on with
  | empty =>
    exact ⟨K, hK, rfl, fun τ hτ ↦ ⟨τ, hτ, Subset.rfl⟩, fun _ _ _ hh ↦ by simp at hh⟩
  | @insert h₀ H' hnot ih =>
    obtain ⟨T', hT'fin, hT'sp, hT'sub, hT'sign⟩ := ih
    obtain ⟨T, hTfin, hTsp, hTsub, hTsign⟩ := single_hyperplane_refinement T' hT'fin h₀
    refine ⟨T, hTfin, hTsp.trans hT'sp, ?_, ?_⟩
    · intro τ hτ
      obtain ⟨η, hη, hτη⟩ := hTsub τ hτ
      obtain ⟨σ, hσ, hησ⟩ := hT'sub η hη
      exact ⟨σ, hσ, hτη.trans hησ⟩
    · intro τ hτ h hh
      rcases Finset.mem_insert.mp hh with rfl | hh'
      · exact hTsign τ hτ
      · obtain ⟨η, hη, hτη⟩ := hTsub τ hτ
        rcases hT'sign η hη h hh' with hle | hge
        · left; exact fun x hx ↦ hle x (hτη hx)
        · right; exact fun x hx ↦ hge x (hτη hx)

/-- If a continuous map `f : C(X, 𝔼 N)` agrees with an affine isometry on each
cell of a finite hyperplane arrangement on each face of `X.K`, then `f` is
`PiecewiseAffine Isometry`. -/
theorem piecewiseAffine_isometry_of_hyperplanes {n : ℕ} {N : ℕ}
    (X : Polyhedron n) (f : C(X, 𝔼 N))
    (H : Finset (𝔼 X.m →ᵃ[ℝ] ℝ))
    (hlocal : ∀ σ : X.K.faces, ∀ s : H → Bool,
      let C := {x ∈ simplex σ.val | ∀ h : H, if s h then h.1 x ≤ 0 else 0 ≤ h.1 x}
      C.Nonempty → ∃ A : 𝔼 n →ᵃ[ℝ] 𝔼 N, Isometry A ∧
        ∀ x : X, x.val ∈ C → f x = A (X.chart σ x.val)) :
    X.PiecewiseAffine Isometry f := by
  obtain ⟨T, hTfin, hTsp, hTsub, hTsign⟩ := finite_hyperplane_refinement X.K X.finite H
  refine ⟨T, hTfin, hTsp, fun τ hτ ↦ ?_⟩
  obtain ⟨σ, hσ, hsub⟩ := hTsub τ hτ
  let σ' : X.K.faces := ⟨σ, hσ⟩
  have hτ_ne : (convexHull ℝ (τ : Set (𝔼 X.m))).Nonempty :=
    convexHull_nonempty_iff.mpr (T.nonempty_of_mem_faces hτ)
  classical
  let s : H → Bool := fun h ↦ decide (∀ x ∈ convexHull ℝ (τ : Set (𝔼 X.m)), h.1 x ≤ 0)
  have hCsub : convexHull ℝ (τ : Set (𝔼 X.m)) ⊆
      {x ∈ simplex σ'.val | ∀ h : H, if s h then h.1 x ≤ 0 else 0 ≤ h.1 x} := by
    intro x hx
    refine ⟨hsub hx, fun h ↦ ?_⟩
    dsimp [s]
    split_ifs with hle
    · exact (of_decide_eq_true hle) x hx
    · rcases hTsign τ hτ h.1 h.2 with h1 | h2
      · exact absurd (decide_eq_true h1) hle
      · exact h2 x hx
  obtain ⟨A, hAisom, hAeq⟩ := hlocal σ' s (hτ_ne.mono hCsub)
  exact ⟨σ', hsub, A, hAisom, fun x hx ↦ hAeq x (hCsub hx)⟩

end HyperplaneCut

end PL
