module

public import FlatDurer.Blueprint

public section

/-!
# Connected developments exist

A finite family of triangles whose adjacency graph (two triangles are adjacent when they share
two distinct points) is connected has a connected development: lay the triangles out one at a time,
each new triangle sharing an edge with one already placed (`exists_connected_development_of_adj`).
The key planar fact is `exists_third`: any planar isometric copy of a segment `ab` extends to a
planar isometric copy of a triangle `abc`.
-/

namespace FlatDurer
namespace Reduction

/-- Two finite point sets share two distinct points. -/
@[expose] def ShareEdge (A B : Finset E3) : Prop := ∃ p q, p ≠ q ∧ p ∈ A ∧ q ∈ A ∧ p ∈ B ∧ q ∈ B

theorem ShareEdge.symm {A B : Finset E3} (h : ShareEdge A B) : ShareEdge B A := by
  obtain ⟨p, q, hpq, h1, h2, h3, h4⟩ := h
  exact ⟨p, q, hpq, h3, h4, h1, h2⟩

theorem rtg_symm {α : Type*} {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) {a b : α}
    (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hR _ _ hbc) ih

/-- A chain that starts in `G` and ends outside `G` has a step leaving `G`. -/
theorem exists_exit {α : Type*} {R : α → α → Prop} {G : Finset α} {x y : α}
    (h : Relation.ReflTransGen R x y) (hx : x ∈ G) (hy : y ∉ G) :
    ∃ a b, a ∈ G ∧ b ∉ G ∧ R a b := by
  induction h with
  | refl => exact absurd hx hy
  | @tail b c _ hbc ih =>
    by_cases hb : b ∈ G
    · exact ⟨b, c, hb, hy, hbc⟩
    · exact ih hb

theorem dist_sq_E2 (x y : E2) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem dist_eq_of_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]

/-- Any planar isometric copy `a' b'` of the segment `a b` extends to a planar isometric copy of the
triangle `a b c`. -/
theorem exists_third (a b c : E3) (a' b' : E2) (h : dist a' b' = dist a b) :
    ∃ c' : E2, dist a' c' = dist a c ∧ dist b' c' = dist b c := by
  by_cases hab : a = b
  · subst hab
    have hb : b' = a' := by rw [dist_self] at h; exact (dist_eq_zero.mp h).symm
    subst hb
    refine ⟨b' + (dist a c) • (EuclideanSpace.single 0 1 : E2), ?_, ?_⟩ <;>
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, PiLp.norm_single,
        norm_one, mul_one, Real.norm_of_nonneg dist_nonneg]
  · set d := dist a b with hd_def
    have hd : 0 < d := dist_pos.mpr hab
    set u0 := b' 0 - a' 0
    set u1 := b' 1 - a' 1
    have hd2 : u0 ^ 2 + u1 ^ 2 = d ^ 2 := by
      rw [← h, dist_sq_E2]; ring
    set N := ‖c - a‖
    have hba : ‖b - a‖ = d := by rw [hd_def, dist_comm, dist_eq_norm]
    set x := inner ℝ (c - a) (b - a) / d with hx_def
    have hxd : x * d = inner ℝ (c - a) (b - a) := by rw [hx_def]; field_simp
    have hx : x ^ 2 ≤ N ^ 2 := by
      have h1 := abs_real_inner_le_norm (c - a) (b - a)
      rw [hba, ← hxd, abs_mul, abs_of_pos hd] at h1
      have h2 : |x| ≤ N := le_of_mul_le_mul_right h1 hd
      have := sq_abs x
      nlinarith [abs_nonneg x]
    set y := Real.sqrt (N ^ 2 - x ^ 2)
    have hy : y ^ 2 = N ^ 2 - x ^ 2 := Real.sq_sqrt (by linarith)
    refine ⟨!₂[a' 0 + x * (u0 / d) - y * (u1 / d), a' 1 + x * (u1 / d) + y * (u0 / d)], ?_, ?_⟩
    · apply dist_eq_of_sq dist_nonneg dist_nonneg
      rw [dist_sq_E2, dist_eq_norm a c, norm_sub_rev]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have key : (a' 0 - (a' 0 + x * (u0 / d) - y * (u1 / d))) ^ 2 +
          (a' 1 - (a' 1 + x * (u1 / d) + y * (u0 / d))) ^ 2 =
          (x ^ 2 + y ^ 2) * ((u0 ^ 2 + u1 ^ 2) / d ^ 2) := by ring
      rw [key, hd2, div_self (by positivity), hy]; ring
    · apply dist_eq_of_sq dist_nonneg dist_nonneg
      rw [dist_sq_E2, dist_eq_norm b c, norm_sub_rev]
      have hcb : c - b = (c - a) - (b - a) := by abel
      rw [hcb, norm_sub_sq_real, hba, ← hxd]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have e0 : b' 0 = a' 0 + u0 := by ring
      have e1 : b' 1 = a' 1 + u1 := by ring
      rw [e0, e1]
      have key : (a' 0 + u0 - (a' 0 + x * (u0 / d) - y * (u1 / d))) ^ 2 +
          (a' 1 + u1 - (a' 1 + x * (u1 / d) + y * (u0 / d))) ^ 2 =
          ((d - x) ^ 2 + y ^ 2) * ((u0 ^ 2 + u1 ^ 2) / d ^ 2) := by
        field_simp
        ring
      rw [key, hd2, div_self (by positivity), hy]; ring

/-- A triangle (a set of at most three points) with two of its points already laid out isometrically
can be laid out isometrically as a whole, keeping those two points. -/
theorem extend_tri (T : Finset E3) (a b c : E3) (hT : ∀ x, x ∈ T ↔ x = a ∨ x = b ∨ x = c)
    {p q : E3} (hpq : p ≠ q) (hp : p ∈ T) (hq : q ∈ T) (p' q' : E2) (h : dist p' q' = dist p q) :
    ∃ ψ : E3 → E2, ψ p = p' ∧ ψ q = q' ∧ ∀ x ∈ T, ∀ y ∈ T, dist (ψ x) (ψ y) = dist x y := by
  have hr : ∃ r, ∀ x ∈ T, x = p ∨ x = q ∨ x = r := by
    rw [hT] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hpq
      | exact ⟨a, fun x hx => by rw [hT] at hx; tauto⟩
      | exact ⟨b, fun x hx => by rw [hT] at hx; tauto⟩
      | exact ⟨c, fun x hx => by rw [hT] at hx; tauto⟩
  obtain ⟨r, hr⟩ := hr
  obtain ⟨r', h1, h2⟩ := exists_third p q r p' q' h
  classical
  let ψ : E3 → E2 := fun x => if x = p then p' else if x = q then q' else r'
  have hψ : ∀ z, z = p ∨ z = q ∨ z = r →
      (ψ z = p' ∧ z = p) ∨ (ψ z = q' ∧ z = q) ∨ (ψ z = r' ∧ z = r) := by
    intro z hz
    by_cases hzp : z = p
    · exact Or.inl ⟨by simp [ψ, hzp], hzp⟩
    · by_cases hzq : z = q
      · exact Or.inr (Or.inl ⟨by simp [ψ, hzq, hpq.symm], hzq⟩)
      · refine Or.inr (Or.inr ⟨by simp [ψ, hzp, hzq], ?_⟩)
        tauto
  refine ⟨ψ, by simp [ψ], by simp [ψ, hpq.symm], ?_⟩
  intro x hx y hy
  rcases hψ x (hr x hx) with ⟨ex, hx'⟩ | ⟨ex, hx'⟩ | ⟨ex, hx'⟩ <;>
  rcases hψ y (hr y hy) with ⟨ey, hy'⟩ | ⟨ey, hy'⟩ | ⟨ey, hy'⟩ <;>
  rw [ex, ey, hx', hy'] <;>
  first
    | simp only [dist_self]
    | assumption
    | (rwa [dist_comm, dist_comm r])
    | (rwa [dist_comm, dist_comm q])

/-- A development of a family of triangles in one piece exists as soon as the adjacency graph of the
family (sharing two distinct points) is connected. -/
theorem exists_connected_development_of_adj (F : Finset (Finset E3))
    (htri : ∀ T ∈ F, ∃ a b c, a ≠ b ∧ ∀ x, x ∈ T ↔ x = a ∨ x = b ∨ x = c)
    (hconn : ∀ T ∈ F, ∀ T' ∈ F,
      Relation.ReflTransGen (fun A B => A ∈ F ∧ B ∈ F ∧ ShareEdge A B) T T') :
    ∃ φ, IsDevelopment F φ ∧ IsConnected F φ := by
  classical
  have key : ∀ n, n ≤ F.card → ∃ G ⊆ F, G.card = n ∧
      ∃ φ, IsDevelopment G φ ∧ IsConnected G φ := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨∅, Finset.empty_subset _, Finset.card_empty, fun _ _ => 0, ?_, ?_⟩
      · intro T hT; simp at hT
      · intro T hT; simp at hT
    | succ n ih =>
      intro hn
      obtain ⟨G, hGF, hGc, φ, hdev, hcon⟩ := ih (by omega)
      have hex : ∃ T ∈ F, T ∉ G := by
        by_contra hcon'
        push Not at hcon'
        have := Finset.card_le_card hcon'
        omega
      by_cases hG : G = ∅
      · subst hG
        obtain ⟨T, hTF, -⟩ := hex
        obtain ⟨a, b, c, hab, hT⟩ := htri T hTF
        obtain ⟨ψ, -, -, hψ⟩ := extend_tri T a b c hT hab ((hT a).2 (Or.inl rfl))
          ((hT b).2 (Or.inr (Or.inl rfl))) 0 ((dist a b) • (EuclideanSpace.single 0 1 : E2))
          (by rw [dist_comm, dist_zero_right, norm_smul, PiLp.norm_single, norm_one, mul_one,
            Real.norm_of_nonneg dist_nonneg])
        refine ⟨{T}, by simpa using hTF, by simp at hGc ⊢; omega, fun _ => ψ, ?_, ?_⟩
        · intro T' hT'
          rw [Finset.mem_singleton] at hT'
          subst hT'
          exact hψ
        · intro X hX Y hY
          rw [Finset.mem_singleton] at hX hY
          subst hX hY
          exact .refl
      · obtain ⟨A0, hA0⟩ := Finset.nonempty_iff_ne_empty.mpr hG
        obtain ⟨T1, hT1F, hT1G⟩ := hex
        obtain ⟨A, B, hA, hB, -, hBF, hAB⟩ :=
          exists_exit (hconn A0 (hGF hA0) T1 hT1F) hA0 hT1G
        obtain ⟨p, q, hpq, hpA, hqA, hpB, hqB⟩ := hAB
        obtain ⟨a, b, c, -, hTB⟩ := htri B hBF
        obtain ⟨ψ, hψp, hψq, hψ⟩ := extend_tri B a b c hTB hpq hpB hqB (φ A p) (φ A q)
          (hdev A hA p hpA q hqA)
        have hAB' : A ≠ B := fun e => hB (e ▸ hA)
        let φ' := Function.update φ B ψ
        have hφ'B : φ' B = ψ := Function.update_self B ψ φ
        have hφ'G : ∀ X ∈ G, φ' X = φ X := fun X hX =>
          Function.update_of_ne (by rintro rfl; exact hB hX) ψ φ
        refine ⟨insert B G, Finset.insert_subset hBF hGF, by
          rw [Finset.card_insert_of_notMem hB, hGc], φ', ?_, ?_⟩
        · intro X hX
          rcases Finset.mem_insert.mp hX with rfl | hX
          · rw [hφ'B]; exact hψ
          · rw [hφ'G X hX]; exact hdev X hX
        · let R' := fun X Y => X ∈ insert B G ∧ Y ∈ insert B G ∧ Hinged φ' X Y
          have lift : ∀ X ∈ G, ∀ Y ∈ G, Relation.ReflTransGen R' X Y := by
            intro X hX Y hY
            refine Relation.ReflTransGen.mono ?_ X Y (hcon X hX Y hY)
            rintro U V ⟨hU, hV, h⟩
            refine ⟨Finset.mem_insert_of_mem hU, Finset.mem_insert_of_mem hV, ?_⟩
            unfold Hinged
            rw [hφ'G U hU, hφ'G V hV]
            exact h
          have hBA : R' B A := ⟨Finset.mem_insert_self B G, Finset.mem_insert_of_mem hA,
            p, q, hpq, hpB, hqB, hpA, hqA, by rw [hφ'B, hψp, hφ'G A hA],
            by rw [hφ'B, hψq, hφ'G A hA]⟩
          have hAB : R' A B := ⟨Finset.mem_insert_of_mem hA, Finset.mem_insert_self B G,
            p, q, hpq, hpA, hqA, hpB, hqB, by rw [hφ'B, hψp, hφ'G A hA],
            by rw [hφ'B, hψq, hφ'G A hA]⟩
          intro X hX Y hY
          rcases Finset.mem_insert.mp hX with hXB | hXG <;>
          rcases Finset.mem_insert.mp hY with hYB | hYG
          · rw [hXB, hYB]
          · rw [hXB]; exact Relation.ReflTransGen.head hBA (lift A hA Y hYG)
          · rw [hYB]; exact Relation.ReflTransGen.tail (lift X hXG A hA) hAB
          · exact lift X hXG Y hYG
  obtain ⟨G, hGF, hGc, φ, hdev, hcon⟩ := key F.card le_rfl
  have : G = F := Finset.eq_of_subset_of_card_le hGF (by omega)
  subst this
  exact ⟨φ, hdev, hcon⟩

/-! ## Families of triangles given by row triples -/

/-- Do the triples `f` and `g` share an edge of `f` (two distinct corners)? -/
@[expose] def adjB (f g : ℕ × ℕ × ℕ) : Bool :=
  [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)].any fun e =>
    e.1 != e.2 && tmemB e.1 g && tmemB e.2 g

theorem adjB_spec {f g : ℕ × ℕ × ℕ} (h : adjB f g = true) :
    ∃ u v, u ≠ v ∧ tmem u f ∧ tmem v f ∧ tmem u g ∧ tmem v g := by
  simp only [adjB, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
    bne_iff_ne, tmemB_iff] at h
  rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
  · exact ⟨_, _, h1, by simp [tmem], by simp [tmem], h2, h3⟩
  · exact ⟨_, _, h1, by simp [tmem], by simp [tmem], h2, h3⟩
  · exact ⟨_, _, h1, by simp [tmem], by simp [tmem], h2, h3⟩

/-- Every entry of the second list shares an edge with an entry before it (the first list holds the
entries already seen, most recent first). -/
@[expose] def growOK {α : Type} (adj : α → α → Bool) : List α → List α → Bool
  | _, [] => true
  | seen, x :: xs => seen.any (fun y => adj y x) && growOK adj (x :: seen) xs

theorem growOK_all {α : Type} (adj : α → α → Bool) (M P : α → Prop)
    (hstep : ∀ y z, M y → M z → P y → adj y z = true → P z) :
    ∀ (L seen : List α), (∀ y ∈ seen, M y ∧ P y) → (∀ z ∈ L, M z) →
      growOK adj seen L = true → ∀ z ∈ L, P z := by
  intro L
  induction L with
  | nil => intro _ _ _ _ z hz; simp at hz
  | cons x xs ih =>
    intro seen hseen hL hg
    simp only [growOK, Bool.and_eq_true, List.any_eq_true] at hg
    obtain ⟨⟨y, hy, hyx⟩, hg⟩ := hg
    have hx : P x := hstep y x (hseen y hy).1 (hL x (by simp)) (hseen y hy).2 hyx
    have hrest := ih (x :: seen) (by
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨hL w (by simp), hx⟩
      · exact hseen w hw) (fun z hz => hL z (by simp [hz])) hg
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx
    · exact hrest z hz

/-- The triple has corners below `N`, the first two different. -/
@[expose] def goodTri (N : ℕ) (f : ℕ × ℕ × ℕ) : Bool :=
  decide (f.1 < N) && decide (f.2.1 < N) && decide (f.2.2 < N) && f.1 != f.2.1

theorem goodTri_spec {N : ℕ} {f : ℕ × ℕ × ℕ} (h : goodTri N f = true) :
    f.1 < N ∧ f.2.1 < N ∧ f.2.2 < N ∧ f.1 ≠ f.2.1 := by
  simp only [goodTri, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem tmem_lt {N : ℕ} {f : ℕ × ℕ × ℕ} (h : goodTri N f = true) {u : ℕ} (hu : tmem u f) :
    u < N := by
  obtain ⟨h1, h2, h3, -⟩ := goodTri_spec h
  rcases hu with rfl | rfl | rfl <;> assumption

open Classical in
/-- The triangles of a family given by row triples have two distinct corners. -/
theorem tri_of_triples (pt : ℕ → E3) (N : ℕ)
    (hinj : ∀ i j, i < N → j < N → pt i = pt j → i = j)
    (fs : ℕ × ℕ × ℕ → Finset E3)
    (hfs : ∀ f x, x ∈ fs f ↔ x = pt f.1 ∨ x = pt f.2.1 ∨ x = pt f.2.2)
    (L : List (ℕ × ℕ × ℕ)) (hL : L.all (goodTri N) = true) :
    ∀ T ∈ (L.map fs).toFinset, ∃ a b c, a ≠ b ∧ ∀ x, x ∈ T ↔ x = a ∨ x = b ∨ x = c := by
  intro T hT
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hT)
  obtain ⟨h1, h2, -, h4⟩ := goodTri_spec (List.all_eq_true.mp hL f hf)
  exact ⟨_, _, _, fun e => h4 (hinj _ _ h1 h2 e), hfs f⟩

open Classical in
/-- The adjacency graph of a family of triangles given by row triples is connected, as soon as the
rows give distinct points and the triples can be ordered so that each shares an edge with an
earlier one. -/
theorem conn_of_triples (pt : ℕ → E3) (N : ℕ)
    (hinj : ∀ i j, i < N → j < N → pt i = pt j → i = j)
    (fs : ℕ × ℕ × ℕ → Finset E3)
    (hfs : ∀ f x, x ∈ fs f ↔ x = pt f.1 ∨ x = pt f.2.1 ∨ x = pt f.2.2)
    (L O : List (ℕ × ℕ × ℕ)) (hL : L.all (goodTri N) = true)
    (hLO : L.all (fun f => O.contains f) = true) (hOL : O.all (fun f => L.contains f) = true)
    (hO : O ≠ []) (hgrow : growOK adjB (O.take 1) (O.drop 1) = true) :
    ∀ T ∈ (L.map fs).toFinset, ∀ T' ∈ (L.map fs).toFinset,
      Relation.ReflTransGen (fun A B => A ∈ (L.map fs).toFinset ∧ B ∈ (L.map fs).toFinset ∧
        ShareEdge A B) T T' := by
  obtain ⟨o, os, rfl⟩ := List.exists_cons_of_ne_nil hO
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero] at hgrow
  have hgood : ∀ f ∈ L, goodTri N f = true := fun f hf => List.all_eq_true.mp hL f hf
  have hmemF : ∀ f ∈ L, fs f ∈ (L.map fs).toFinset := fun f hf =>
    List.mem_toFinset.mpr (List.mem_map_of_mem hf)
  have hpt : ∀ f u, tmem u f → pt u ∈ fs f := by
    intro f u hu
    rw [hfs]
    rcases hu with rfl | rfl | rfl <;> simp
  let R := fun A B => A ∈ (L.map fs).toFinset ∧ B ∈ (L.map fs).toFinset ∧ ShareEdge A B
  have hR : ∀ A B, R A B → R B A := fun A B h => ⟨h.2.1, h.1, h.2.2.symm⟩
  have hoL : o ∈ L := List.contains_iff_mem.mp (List.all_eq_true.mp hOL o (by simp))
  have hall : ∀ z ∈ o :: os, Relation.ReflTransGen R (fs o) (fs z) := by
    have := growOK_all adjB (fun z => z ∈ L) (fun z => Relation.ReflTransGen R (fs o) (fs z))
      (by
        intro y z hy hz hPy hyz
        refine Relation.ReflTransGen.tail hPy ⟨hmemF y hy, hmemF z hz, ?_⟩
        obtain ⟨u, v, huv, huy, hvy, huz, hvz⟩ := adjB_spec hyz
        refine ⟨pt u, pt v, fun e => huv (hinj _ _ (tmem_lt (hgood y hy) huy)
          (tmem_lt (hgood y hy) hvy) e), hpt y u huy, hpt y v hvy, hpt z u huz, hpt z v hvz⟩)
      os [o] (by simpa using ⟨hoL, Relation.ReflTransGen.refl⟩)
      (fun z hz => List.contains_iff_mem.mp (List.all_eq_true.mp hOL z (by simp [hz]))) hgrow
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact .refl
    · exact this z hz
  intro T hT T' hT'
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hT)
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hT')
  have h1 := hall f (List.contains_iff_mem.mp (List.all_eq_true.mp hLO f hf))
  have h2 := hall g (List.contains_iff_mem.mp (List.all_eq_true.mp hLO g hg))
  exact (rtg_symm hR h1).trans h2

open Classical in
/-- A family of triangles given by row triples has a connected development under the hypotheses of
`conn_of_triples`. -/
theorem exists_dev_of_triples (pt : ℕ → E3) (N : ℕ)
    (hinj : ∀ i j, i < N → j < N → pt i = pt j → i = j)
    (fs : ℕ × ℕ × ℕ → Finset E3)
    (hfs : ∀ f x, x ∈ fs f ↔ x = pt f.1 ∨ x = pt f.2.1 ∨ x = pt f.2.2)
    (L O : List (ℕ × ℕ × ℕ)) (hL : L.all (goodTri N) = true)
    (hLO : L.all (fun f => O.contains f) = true) (hOL : O.all (fun f => L.contains f) = true)
    (hO : O ≠ []) (hgrow : growOK adjB (O.take 1) (O.drop 1) = true) :
    ∃ φ, IsDevelopment (L.map fs).toFinset φ ∧ IsConnected (L.map fs).toFinset φ :=
  exists_connected_development_of_adj _ (tri_of_triples pt N hinj fs hfs L hL)
    (conn_of_triples pt N hinj fs hfs L O hL hLO hOL hO hgrow)

end Reduction
end FlatDurer
