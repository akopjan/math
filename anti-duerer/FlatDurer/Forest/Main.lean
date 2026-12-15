module

public import FlatDurer.Forest.Step

public section

/-!
# Forest: `rimForest_of_connected`

The abstract step `Forest.step` is applied along the stacking order `templateBirth`.  The
hypotheses of each step are Boolean tests on the concrete intermediate face lists, checked once in
the kernel (`checkAll_template`).  Finally the statement is transferred from the face list produced
by the stacking to `templateFaces` (the same triangles, up to rotation of the triples).
-/

namespace FlatDurer
namespace Forest

/-! ## Boolean tests -/

@[expose] def gtB (a b c : ℕ) (x : ℕ × ℕ × ℕ) : Bool := tmemB a x && tmemB b x && tmemB c x

@[expose] def inABC (a b c u : ℕ) : Bool := u == a || u == b || u == c

@[expose] def oldPair (F' : List (ℕ × ℕ × ℕ)) (a b c u v : ℕ) : List (ℕ × ℕ × ℕ) :=
  F'.filter fun x => !gtB a b c x && tmemB u x && tmemB v x

@[expose] def pairOK (F' : List (ℕ × ℕ × ℕ)) (a b c u v : ℕ) : Bool :=
  decide ((oldPair F' a b c u v).length ≤ 1 ∧ (u < 3 → v < 3 → (oldPair F' a b c u v).length = 0))

@[expose] def stepCheck (F' : List (ℕ × ℕ × ℕ)) (t a b c : ℕ) : Bool :=
  decide ((F'.all fun f => sameTriangle f (a, b, c) == gtB a b c f) = true ∧
    (F'.filter (gtB a b c)).length = 1 ∧
    (F'.all fun f => !gtB a b c f ||
      (inABC a b c f.1 && inABC a b c f.2.1 && inABC a b c f.2.2)) = true ∧
    (F'.all fun f => !tmemB t f) = true ∧
    a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ 3 ≤ t ∧
    pairOK F' a b c a b = true ∧ pairOK F' a b c b c = true ∧ pairOK F' a b c c a = true)

@[expose] def checkAll : List (ℕ × ℕ × ℕ) → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, _, [] => true
  | fs, t, g :: gs => stepCheck fs t g.1 g.2.1 g.2.2 && checkAll (stackStep fs t g) (t + 1) gs

/-- All 68 stacking steps pass the tests. -/
theorem checkAll_template : checkAll [(0, 1, 2)] 3 templateBirth = true := by decide +kernel

/-- The faces produced by the stacking. -/
@[expose] def stackFinal : List (ℕ × ℕ × ℕ) := stackFrom [(0, 1, 2)] 3 templateBirth

theorem templateBirth_length : templateBirth.length = 68 := by decide +kernel

/-- Each template face is the same triangle as exactly one face of `stackFinal`. -/
theorem match_check :
    (templateFaces.all fun y => (stackFinal.filter fun x => sameTriangle x y).length == 1) = true := by
  decide +kernel

theorem templateFaces_check :
    (templateFaces.all fun f => decide (f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1 ∧
      f.1 < 71 ∧ f.2.1 < 71 ∧ f.2.2 < 71)) = true := by
  decide +kernel

/-! ## From the tests to `StepHyp` -/

theorem eq_of_mem_of_length_le_one {α : Type} {m : List α} {x y : α} (hm : m.length ≤ 1)
    (hx : x ∈ m) (hy : y ∈ m) : x = y := by
  match m, hm, hx, hy with
  | [z], _, hx, hy =>
    simp only [List.mem_singleton] at hx hy
    rw [hx, hy]
  | [], _, hx, _ => simp at hx
  | _ :: _ :: _, hm, _, _ => simp at hm

theorem gtB_iff (a b c : ℕ) (x : ℕ × ℕ × ℕ) : gtB a b c x = true ↔ GT a b c x := by
  simp only [gtB, GT, Bool.and_eq_true, tmemB_iff, and_assoc]

theorem oldB_iff (a b c u v : ℕ) (x : ℕ × ℕ × ℕ) :
    (!gtB a b c x && tmemB u x && tmemB v x) = true ↔ ¬ GT a b c x ∧ tmem u x ∧ tmem v x := by
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', tmemB_iff, tmemB_iff, ← gtB_iff]
  simp only [Bool.not_eq_true, and_assoc]

theorem pairOK_spec {F' : List (ℕ × ℕ × ℕ)} {a b c u v : ℕ} (h : pairOK F' a b c u v = true) :
    (∀ x ∈ F', ∀ y ∈ F', ¬ GT a b c x → ¬ GT a b c y →
      tmem u x → tmem v x → tmem u y → tmem v y → x = y) ∧
    (u < 3 → v < 3 → ∀ x ∈ F', ¬ GT a b c x → tmem u x → tmem v x → False) := by
  obtain ⟨hlen, hrim⟩ := of_decide_eq_true h
  have hmem : ∀ x ∈ F', ¬ GT a b c x → tmem u x → tmem v x → x ∈ oldPair F' a b c u v := by
    intro x hx h1 h2 h3
    exact List.mem_filter.2 ⟨hx, (oldB_iff a b c u v x).2 ⟨h1, h2, h3⟩⟩
  refine ⟨fun x hx y hy h1 h2 h3 h4 h5 h6 =>
    eq_of_mem_of_length_le_one hlen (hmem x hx h1 h3 h4) (hmem y hy h2 h5 h6), ?_⟩
  intro hu hv x hx h1 h2 h3
  have h0 := hrim hu hv
  rw [List.length_eq_zero_iff] at h0
  have := hmem x hx h1 h2 h3
  rw [h0] at this
  simp at this

theorem mem_stackStep (F' : List (ℕ × ℕ × ℕ)) (t a b c : ℕ) (x : ℕ × ℕ × ℕ) :
    x ∈ stackStep F' t (a, b, c) ↔ (x ∈ F' ∧ sameTriangle x (a, b, c) = false) ∨
      x = (a, b, t) ∨ x = (b, c, t) ∨ x = (c, a, t) := by
  simp only [stackStep, List.mem_append, List.mem_filter, List.mem_cons, List.not_mem_nil,
    or_false, Bool.not_eq_true']

theorem stepHyp_of_check {F' : List (ℕ × ℕ × ℕ)} {t a b c : ℕ}
    (h : stepCheck F' t a b c = true) : StepHyp F' (stackStep F' t (a, b, c)) t a b c := by
  obtain ⟨h1, h2, h3, h4, hab, hbc, hca, hta, htb, htc, ht3, hAB, hBC, hCA⟩ :=
    of_decide_eq_true h
  rw [List.all_eq_true] at h1 h3 h4
  have hs : ∀ x ∈ F', (sameTriangle x (a, b, c) = false ↔ ¬ GT a b c x) := by
    intro x hx
    have := h1 x hx
    rw [beq_iff_eq] at this
    rw [this, ← gtB_iff, Bool.not_eq_true]
  have hg : (∃ x ∈ F', GT a b c x) ∧ ∀ x ∈ F', ∀ y ∈ F', GT a b c x → GT a b c y → x = y := by
    have hmem : ∀ x ∈ F', GT a b c x → x ∈ F'.filter (gtB a b c) := fun x hx h' =>
      List.mem_filter.2 ⟨hx, (gtB_iff a b c x).2 h'⟩
    refine ⟨?_, fun x hx y hy hgx hgy =>
      eq_of_mem_of_length_le_one (le_of_eq h2) (hmem x hx hgx) (hmem y hy hgy)⟩
    obtain ⟨z, hz⟩ : ∃ z, z ∈ F'.filter (gtB a b c) := by
      match hl : F'.filter (gtB a b c) with
      | [] => rw [hl] at h2; simp at h2
      | z :: _ => exact ⟨z, List.mem_cons_self⟩
    rw [List.mem_filter] at hz
    exact ⟨z, hz.1, (gtB_iff a b c z).1 hz.2⟩
  obtain ⟨uAB, rAB⟩ := pairOK_spec hAB
  obtain ⟨uBC, rBC⟩ := pairOK_spec hBC
  obtain ⟨uCA, rCA⟩ := pairOK_spec hCA
  refine
    { mem := ?_, g_mem := hg.1, g_sub := ?_, g_uniq := hg.2, fresh := ?_,
      hab := hab, hbc := hbc, hca := hca, hta := hta, htb := htb, htc := htc, t3 := ht3,
      uniqAB := uAB, uniqBC := uBC, uniqCA := uCA, rimAB := rAB, rimBC := rBC, rimCA := rCA }
  · intro x
    rw [mem_stackStep]
    constructor
    · rintro (⟨hx, hx'⟩ | hx)
      · exact Or.inl ⟨hx, (hs x hx).1 hx'⟩
      · exact Or.inr hx
    · rintro (⟨hx, hx'⟩ | hx)
      · exact Or.inl ⟨hx, (hs x hx).2 hx'⟩
      · exact Or.inr hx
  · intro x hx hgx u hu
    have := h3 x hx
    rw [(gtB_iff a b c x).2 hgx] at this
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, inABC, Bool.or_eq_true,
      beq_iff_eq] at this
    obtain ⟨p, q, r⟩ := x
    simp only [tmem] at hu
    simp only at this
    omega
  · intro x hx hxt
    have := h4 x hx
    rw [(tmemB_iff t x).2 hxt] at this
    simp at this

/-! ## The induction along the stacking order -/

theorem pgood_base : Pgood [(0, 1, 2)] 3 := by
  intro T _
  refine ⟨id, fun _ => 0, fun v h1 h2 => absurd h2 (by omega), fun u v he hrim _ => ?_⟩
  exfalso
  obtain ⟨x, hx, -, hu, hv⟩ := he
  simp only [List.mem_singleton] at hx
  subst hx
  simp only [tmem] at hu hv
  omega

theorem pgood_stack : ∀ (gs fs : List (ℕ × ℕ × ℕ)) (t : ℕ), checkAll fs t gs = true →
    Pgood fs t → Pgood (stackFrom fs t gs) (t + gs.length)
  | [], fs, t, _, h => by simpa [stackFrom] using h
  | g :: gs, fs, t, hc, h => by
    simp only [checkAll, Bool.and_eq_true] at hc
    have hs : StepHyp fs (stackStep fs t g) t g.1 g.2.1 g.2.2 := stepHyp_of_check hc.1
    have := pgood_stack gs _ _ hc.2 (step hs h)
    rw [show t + (g :: gs).length = t + 1 + gs.length by simp only [List.length_cons]; omega]
    exact this

/-! ## Transfer to `templateFaces` -/

theorem sameTriangle_tmem {x y : ℕ × ℕ × ℕ} (h : sameTriangle x y = true) (u : ℕ) :
    tmem u x ↔ tmem u y := by
  obtain ⟨p, q, r⟩ := y
  simp only [sameTriangle, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl <;> simp only [tmem] <;> omega

theorem stack_match {x : ℕ × ℕ × ℕ} (hx : x ∈ stackFinal) :
    ∃ y ∈ templateFaces, sameTriangle x y = true := by
  have := template_stacked.2.2.2
  rw [List.all_eq_true] at this
  exact List.any_eq_true.1 (this x hx)

theorem template_match {y : ℕ × ℕ × ℕ} (hy : y ∈ templateFaces) :
    (∃ x ∈ stackFinal, sameTriangle x y = true) ∧
    ∀ x ∈ stackFinal, ∀ x' ∈ stackFinal, sameTriangle x y = true → sameTriangle x' y = true →
      x = x' := by
  have h := List.all_eq_true.1 match_check y hy
  rw [beq_iff_eq] at h
  have hmem : ∀ x ∈ stackFinal, sameTriangle x y = true →
      x ∈ stackFinal.filter fun x => sameTriangle x y := fun x hx h' => List.mem_filter.2 ⟨hx, h'⟩
  refine ⟨?_, fun x hx x' hx' h1 h2 =>
    eq_of_mem_of_length_le_one (le_of_eq h) (hmem x hx h1) (hmem x' hx' h2)⟩
  obtain ⟨z, hz⟩ : ∃ z, z ∈ stackFinal.filter fun x => sameTriangle x y := by
    match hl : stackFinal.filter fun x => sameTriangle x y with
    | [] => rw [hl] at h; simp at h
    | z :: _ => exact ⟨z, List.mem_cons_self⟩
  rw [List.mem_filter] at hz
  exact ⟨z, hz.1, hz.2⟩

theorem rtg_cross {α : Type} {R : α → α → Prop} {P : α → Prop} {a b : α}
    (h : Relation.ReflTransGen R a b) (ha : P a) (hb : ¬ P b) :
    ∃ c d, R c d ∧ P c ∧ ¬ P d := by
  induction h with
  | refl => exact absurd ha hb
  | @tail b' c' _ hcd ih =>
    by_cases hb' : P b'
    · exact ⟨b', c', hcd, hb', hb⟩
    · exact ih hb'

theorem cutConn_final (T : ℕ → ℕ → Prop) (hT : FacesConnectedBy T) : CutConn stackFinal T := by
  intro Φ ⟨x0, hx0, hΦ0⟩ ⟨x1, hx1, hΦ1⟩
  obtain ⟨y0, hy0, hs0⟩ := stack_match hx0
  obtain ⟨y1, hy1, hs1⟩ := stack_match hx1
  obtain ⟨c, d, ⟨hc, hd, u, v, huv, huc, hvc, hud, hvd, hTuv⟩, ⟨x, hx, hsx, hΦx⟩, hnd⟩ :=
    rtg_cross (P := fun y => ∃ x ∈ stackFinal, sameTriangle x y = true ∧ Φ x)
      (hT y0 hy0 y1 hy1) ⟨x0, hx0, hs0, hΦ0⟩
      (by
        rintro ⟨x, hx, hs, hΦ⟩
        rw [(template_match hy1).2 x hx x1 hx1 hs hs1] at hΦ
        exact hΦ1 hΦ)
  obtain ⟨x', hx', hsx'⟩ := (template_match hd).1
  refine ⟨x, hx, x', hx', hΦx, fun h => hnd ⟨x', hx', hsx', h⟩, u, v, huv,
    (sameTriangle_tmem hsx u).2 huc, (sameTriangle_tmem hsx v).2 hvc,
    (sameTriangle_tmem hsx' u).2 hud, (sameTriangle_tmem hsx' v).2 hvd, hTuv⟩

theorem fedge_template {u v : ℕ} (h : FEdge stackFinal u v) :
    ∃ f ∈ templateFaces, u ≠ v ∧ tmem u f ∧ tmem v f := by
  obtain ⟨x, hx, huv, hu, hv⟩ := h
  obtain ⟨y, hy, hs⟩ := stack_match hx
  exact ⟨y, hy, huv, (sameTriangle_tmem hs u).1 hu, (sameTriangle_tmem hs v).1 hv⟩

theorem tEdgeB_of_fedge {u v : ℕ} (h : FEdge stackFinal u v) : tEdgeB u v = true := by
  obtain ⟨f, hf, huv, hu, hv⟩ := fedge_template h
  unfold tEdgeB
  rw [List.any_eq_true]
  refine ⟨f, hf, ?_⟩
  obtain ⟨p, q, r⟩ := f
  simp only [tmem] at hu hv
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  omega

theorem lt71_of_fedge {u v : ℕ} (h : FEdge stackFinal u v) : v < 71 := by
  obtain ⟨f, hf, -, -, hv⟩ := fedge_template h
  have := List.all_eq_true.1 templateFaces_check f hf
  simp only [decide_eq_true_eq] at this
  obtain ⟨p, q, r⟩ := f
  simp only [tmem] at hv
  simp only at this
  omega

theorem fedge_of_tEdgeB {u v : ℕ} (h : tEdgeB u v = true) : FEdge stackFinal u v := by
  unfold tEdgeB at h
  obtain ⟨f, hf, hfuv⟩ := List.any_eq_true.1 h
  have hd := List.all_eq_true.1 templateFaces_check f hf
  simp only [decide_eq_true_eq] at hd
  obtain ⟨x, hx, hs⟩ := (template_match hf).1
  have key : u ≠ v ∧ tmem u f ∧ tmem v f := by
    obtain ⟨p, q, r⟩ := f
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hfuv
    simp only at hd
    simp only [tmem]
    omega
  exact ⟨x, hx, key.1, (sameTriangle_tmem hs u).2 key.2.1, (sameTriangle_tmem hs v).2 key.2.2⟩

end Forest

open Forest in
/-- `Forest`: cuts of a hinge-connected template are a rim-rooted forest whose non-parent interior
edges are all hinges. -/
theorem forest_rimForest_of_connected (T : ℕ → ℕ → Prop) (hT : FacesConnectedBy T) :
    ∃ par : ℕ → ℕ, IsRimForest par ∧
      ∀ u v, tIntEdgeB u v = true → ¬ IsParentEdge par u v → T u v ∨ T v u := by
  have hP : Pgood stackFinal 71 := by
    have := pgood_stack templateBirth [(0, 1, 2)] 3 checkAll_template pgood_base
    rw [templateBirth_length] at this
    exact this
  obtain ⟨par, ht, hfor, hcov⟩ := hP T (cutConn_final T hT)
  refine ⟨par, ⟨fun v hv => ?_, ht, fun v hv => (hfor v hv.1 hv.2).2⟩, fun u v he hpe => ?_⟩
  · have he := (hfor v hv.1 hv.2).1
    exact ⟨tEdgeB_of_fedge he, lt71_of_fedge he⟩
  · unfold tIntEdgeB at he
    rw [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      decide_eq_false_iff_not] at he
    refine hcov u v (fedge_of_tEdgeB he.1) (by omega) (fun hpe' => hpe ?_)
    rcases hpe' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨⟨h1, h2⟩, h3⟩
    · exact Or.inr ⟨⟨h1, h2⟩, h3⟩

end FlatDurer
