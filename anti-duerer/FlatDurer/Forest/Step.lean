module

public import FlatDurer.Forest.Basic

public section

/-!
# Forest: the induction step along the stacking order
-/

namespace FlatDurer
namespace Forest

/-- A step from an old face `w` into the new face `(p, q, t)` crosses the outer edge `p q`. -/
theorem oldNew {Old Φ' : ℕ × ℕ × ℕ → Prop} {T T' : ℕ → ℕ → Prop}
    {g0 w : ℕ × ℕ × ℕ} {p q t : ℕ} {r : Prop}
    (hwt : ¬ tmem t w) (hw : Old w)
    (huniq : ∀ x y, Old x → Old y → tmem p x → tmem q x → tmem p y → tmem q y → x = y)
    (hT' : ¬ r → ∀ u v, P2 u v p q → T u v → T' u v) (hg0 : tmem p g0 ∧ tmem q g0)
    (hadj : Adj T (p, q, t) w) :
    (((r ∧ ∃ y, Old y ∧ tmem p y ∧ tmem q y ∧ Φ' y) ∨ (¬ r ∧ Φ' g0)) ↔ Φ' w) ∨
    ((((r ∧ ∃ y, Old y ∧ tmem p y ∧ tmem q y ∧ Φ' y) ∨ (¬ r ∧ Φ' g0)) ↔ Φ' g0) ∧
      Adj T' g0 w) := by
  obtain ⟨u, v, huv, hu, hv, huw, hvw, hTuv⟩ := hadj
  have hut : u ≠ t := by rintro rfl; exact hwt huw
  have hvt : v ≠ t := by rintro rfl; exact hwt hvw
  simp only [tmem_triple] at hu hv
  have hP : P2 u v p q := by unfold P2; omega
  have hpw : tmem p w ∧ tmem q w := by
    rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨huw, hvw⟩
    · exact ⟨hvw, huw⟩
  by_cases hr : r
  · left
    constructor
    · rintro (⟨-, y, hy, hpy, hqy, hΦy⟩ | ⟨hnr, -⟩)
      · rwa [huniq y w hy hw hpy hqy hpw.1 hpw.2] at hΦy
      · exact absurd hr hnr
    · intro hΦw; exact Or.inl ⟨hr, w, hw, hpw.1, hpw.2, hΦw⟩
  · right
    refine ⟨by simp [hr], u, v, huv, ?_, ?_, huw, hvw, hT' hr u v hP hTuv⟩
    · rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hg0.1
      · exact hg0.2
    · rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hg0.2
      · exact hg0.1

/-- Connectivity of the smaller disk, after forcing the outer edges of the "remapped" pendant
faces to be cut. -/
theorem cross {F' F : List (ℕ × ℕ × ℕ)} {t a b c : ℕ} (h : StepHyp F' F t a b c)
    {T : ℕ → ℕ → Prop} (hT : CutConn F T) (rA rB rC : Prop)
    (hrA : rA → ¬ Hg T t a ∧ ¬ Hg T t b) (hrB : rB → ¬ Hg T t b ∧ ¬ Hg T t c)
    (hrC : rC → ¬ Hg T t c ∧ ¬ Hg T t a) (hn : ¬ (rA ∧ rB ∧ rC)) :
    CutConn F' (fun u v => T u v ∧ ¬ (rA ∧ P2 u v a b) ∧ ¬ (rB ∧ P2 u v b c) ∧
      ¬ (rC ∧ P2 u v c a)) := by
  obtain ⟨T', hT'⟩ : ∃ T' : ℕ → ℕ → Prop, T' = (fun u v => T u v ∧ ¬ (rA ∧ P2 u v a b) ∧
      ¬ (rB ∧ P2 u v b c) ∧ ¬ (rC ∧ P2 u v c a)) := ⟨_, rfl⟩
  rw [← hT']
  have hT'u : ∀ u v, T' u v ↔ (T u v ∧ ¬ (rA ∧ P2 u v a b) ∧ ¬ (rB ∧ P2 u v b c) ∧
      ¬ (rC ∧ P2 u v c a)) := by intro u v; rw [hT']
  intro Φ' hne hpr
  have hab := h.hab; have hbc := h.hbc; have hca := h.hca
  have hta := h.hta; have htb := h.htb; have htc := h.htc
  obtain ⟨g0, hg0, hgt0⟩ := h.g_mem
  obtain ⟨hn1, hn2, hn3⟩ := h.new_mem
  obtain ⟨Old, hOld⟩ : ∃ O : ℕ × ℕ × ℕ → Prop, ∀ y, O y ↔ (y ∈ F' ∧ ¬ GT a b c y) :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Prop → ℕ → ℕ → Prop, ∀ r p q,
      V r p q ↔ ((r ∧ ∃ y, Old y ∧ tmem p y ∧ tmem q y ∧ Φ' y) ∨ (¬ r ∧ Φ' g0)) :=
    ⟨_, fun _ _ _ => Iff.rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ × ℕ × ℕ → Prop, ∀ x, Φ x = (if x = (a, b, t) then V rA a b
      else if x = (b, c, t) then V rB b c else if x = (c, a, t) then V rC c a else Φ' x) :=
    ⟨_, fun _ => rfl⟩
  have e1 : (b, c, t) ≠ (a, b, t) := by intro e; simp only [Prod.mk.injEq] at e; omega
  have e2 : (c, a, t) ≠ (a, b, t) := by intro e; simp only [Prod.mk.injEq] at e; omega
  have e3 : (c, a, t) ≠ (b, c, t) := by intro e; simp only [Prod.mk.injEq] at e; omega
  have hΦA : Φ (a, b, t) ↔ V rA a b := by rw [hΦ, ite_eq_left rfl]
  have hΦB : Φ (b, c, t) ↔ V rB b c := by rw [hΦ, ite_eq_right e1, ite_eq_left rfl]
  have hΦC : Φ (c, a, t) ↔ V rC c a := by rw [hΦ, ite_eq_right e2, ite_eq_right e3, ite_eq_left rfl]
  have hΦold : ∀ x ∈ F', Φ x ↔ Φ' x := by
    intro x hx
    have hxt := h.fresh x hx
    have n1 : x ≠ (a, b, t) := by rintro rfl; exact hxt (Or.inr (Or.inr rfl))
    have n2 : x ≠ (b, c, t) := by rintro rfl; exact hxt (Or.inr (Or.inr rfl))
    have n3 : x ≠ (c, a, t) := by rintro rfl; exact hxt (Or.inr (Or.inr rfl))
    rw [hΦ, ite_eq_right n1, ite_eq_right n2, ite_eq_right n3]
  have hVn : ∀ (r : Prop) p q, ¬ r → (V r p q ↔ Φ' g0) := by
    intro r p q hr; rw [hV]
    exact ⟨fun h => h.elim (fun h => absurd h.1 hr) (fun h => h.2), fun h => Or.inr ⟨hr, h⟩⟩
  have hnA : (Hg T t a ∨ Hg T t b) → (Φ (a, b, t) ↔ Φ' g0) := by
    intro hh; rw [hΦA]; apply hVn; intro hr
    rcases hh with h1 | h1
    exacts [(hrA hr).1 h1, (hrA hr).2 h1]
  have hnB : (Hg T t b ∨ Hg T t c) → (Φ (b, c, t) ↔ Φ' g0) := by
    intro hh; rw [hΦB]; apply hVn; intro hr
    rcases hh with h1 | h1
    exacts [(hrB hr).1 h1, (hrB hr).2 h1]
  have hnC : (Hg T t c ∨ Hg T t a) → (Φ (c, a, t) ↔ Φ' g0) := by
    intro hh; rw [hΦC]; apply hVn; intro hr
    rcases hh with h1 | h1
    exacts [(hrC hr).1 h1, (hrC hr).2 h1]
  -- every face of `F'` has a representative in `F`
  have hrep : ∀ x ∈ F', ∃ z ∈ F, (Φ z ↔ Φ' x) := by
    intro x hx
    by_cases hgx : GT a b c x
    · have := h.g_uniq x hx g0 hg0 hgx hgt0
      subst this
      by_cases hA : rA
      · by_cases hB : rB
        · have hC : ¬ rC := fun hC => hn ⟨hA, hB, hC⟩
          exact ⟨_, hn3, by rw [hΦC]; exact hVn _ _ _ hC⟩
        · exact ⟨_, hn2, by rw [hΦB]; exact hVn _ _ _ hB⟩
      · exact ⟨_, hn1, by rw [hΦA]; exact hVn _ _ _ hA⟩
    · exact ⟨x, h.old_mem hx hgx, hΦold x hx⟩
  have hne' : ∃ x ∈ F, Φ x := by
    obtain ⟨x, hx, hΦx⟩ := hne
    obtain ⟨z, hz, hzx⟩ := hrep x hx
    exact ⟨z, hz, hzx.2 hΦx⟩
  have hpr' : ∃ y ∈ F, ¬ Φ y := by
    obtain ⟨x, hx, hΦx⟩ := hpr
    obtain ⟨z, hz, hzx⟩ := hrep x hx
    exact ⟨z, hz, fun h' => hΦx (hzx.1 h')⟩
  obtain ⟨x, hx, y, hy, hΦx, hΦy, hadj⟩ := hT Φ hne' hpr'
  -- old faces
  have huAB : ∀ x y, Old x → Old y → tmem a x → tmem b x → tmem a y → tmem b y → x = y :=
    fun x y hx hy => h.uniqAB x ((hOld x).1 hx).1 y ((hOld y).1 hy).1 ((hOld x).1 hx).2 ((hOld y).1 hy).2
  have huBC : ∀ x y, Old x → Old y → tmem b x → tmem c x → tmem b y → tmem c y → x = y :=
    fun x y hx hy => h.uniqBC x ((hOld x).1 hx).1 y ((hOld y).1 hy).1 ((hOld x).1 hx).2 ((hOld y).1 hy).2
  have huCA : ∀ x y, Old x → Old y → tmem c x → tmem a x → tmem c y → tmem a y → x = y :=
    fun x y hx hy => h.uniqCA x ((hOld x).1 hx).1 y ((hOld y).1 hy).1 ((hOld x).1 hx).2 ((hOld y).1 hy).2
  have hTA : ¬ rA → ∀ u v, P2 u v a b → T u v → T' u v := by
    intro hr u v hP hTuv
    refine (hT'u u v).2 ⟨hTuv, fun h' => hr h'.1, fun h' => ?_, fun h' => ?_⟩
    · have := h'.2; unfold P2 at this hP; omega
    · have := h'.2; unfold P2 at this hP; omega
  have hTB : ¬ rB → ∀ u v, P2 u v b c → T u v → T' u v := by
    intro hr u v hP hTuv
    refine (hT'u u v).2 ⟨hTuv, fun h' => ?_, fun h' => hr h'.1, fun h' => ?_⟩
    · have := h'.2; unfold P2 at this hP; omega
    · have := h'.2; unfold P2 at this hP; omega
  have hTC : ¬ rC → ∀ u v, P2 u v c a → T u v → T' u v := by
    intro hr u v hP hTuv
    refine (hT'u u v).2 ⟨hTuv, fun h' => ?_, fun h' => ?_, fun h' => hr h'.1⟩
    · have := h'.2; unfold P2 at this hP; omega
    · have := h'.2; unfold P2 at this hP; omega
  have hgA : tmem a g0 ∧ tmem b g0 := ⟨hgt0.1, hgt0.2.1⟩
  have hgB : tmem b g0 ∧ tmem c g0 := ⟨hgt0.2.1, hgt0.2.2⟩
  have hgC : tmem c g0 ∧ tmem a g0 := ⟨hgt0.2.2, hgt0.1⟩
  -- an old face and a new face
  have hON : ∀ w, Old w → ∀ z ∈ F, z = (a, b, t) ∨ z = (b, c, t) ∨ z = (c, a, t) →
      Adj T z w → (Φ z ↔ Φ' w) ∨ ((Φ z ↔ Φ' g0) ∧ Adj T' g0 w) := by
    intro w hw z _ hz hzw
    have hwt := h.fresh w ((hOld w).1 hw).1
    rcases hz with rfl | rfl | rfl
    · rw [hΦA, hV]; exact oldNew hwt hw huAB hTA hgA hzw
    · rw [hΦB, hV]; exact oldNew hwt hw huBC hTB hgB hzw
    · rw [hΦC, hV]; exact oldNew hwt hw huCA hTC hgC hzw
  rcases (h.mem x).1 hx with hxo | hxn <;> rcases (h.mem y).1 hy with hyo | hyn
  · -- old / old
    refine ⟨x, hxo.1, y, hyo.1, (hΦold x hxo.1).1 hΦx, fun h' => hΦy ((hΦold y hyo.1).2 h'), ?_⟩
    obtain ⟨u, v, huv, hux, hvx, huy, hvy, hTuv⟩ := hadj
    have hxy : x ≠ y := by rintro rfl; exact hΦy hΦx
    refine ⟨u, v, huv, hux, hvx, huy, hvy, (hT'u u v).2 ⟨hTuv, ?_, ?_, ?_⟩⟩
    · rintro ⟨-, hP⟩
      rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy (huAB x y ((hOld x).2 hxo) ((hOld y).2 hyo) hux hvx huy hvy)
      · exact hxy (huAB x y ((hOld x).2 hxo) ((hOld y).2 hyo) hvx hux hvy huy)
    · rintro ⟨-, hP⟩
      rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy (huBC x y ((hOld x).2 hxo) ((hOld y).2 hyo) hux hvx huy hvy)
      · exact hxy (huBC x y ((hOld x).2 hxo) ((hOld y).2 hyo) hvx hux hvy huy)
    · rintro ⟨-, hP⟩
      rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy (huCA x y ((hOld x).2 hxo) ((hOld y).2 hyo) hux hvx huy hvy)
      · exact hxy (huCA x y ((hOld x).2 hxo) ((hOld y).2 hyo) hvx hux hvy huy)
  · -- old / new
    rcases hON x ((hOld x).2 hxo) y hy hyn (Adj_symm hadj) with h1 | ⟨h1, h2⟩
    · exact absurd (h1.2 ((hΦold x hxo.1).1 hΦx)) hΦy
    · exact ⟨x, hxo.1, g0, hg0, (hΦold x hxo.1).1 hΦx, fun h' => hΦy (h1.2 h'), Adj_symm h2⟩
  · -- new / old
    rcases hON y ((hOld y).2 hyo) x hx hxn hadj with h1 | ⟨h1, h2⟩
    · exact absurd ((hΦold y hyo.1).2 (h1.1 hΦx)) hΦy
    · exact ⟨g0, hg0, y, hyo.1, h1.1 hΦx, fun h' => hΦy ((hΦold y hyo.1).2 h'), h2⟩
  · -- new / new
    exfalso
    obtain ⟨u, v, huv, hux, hvx, huy, hvy, hTuv⟩ := hadj
    have key : ∀ s, (u = s ∧ v = t) ∨ (u = t ∧ v = s) → Hg T t s := by
      rintro s (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inr hTuv
      · exact Or.inl hTuv
    rcases hxn with rfl | rfl | rfl <;> rcases hyn with rfl | rfl | rfl <;>
      simp only [tmem_triple] at hux hvx huy hvy
    · exact hΦy hΦx
    · have := key b (by omega)
      exact hΦy ((hnB (Or.inl this)).2 ((hnA (Or.inr this)).1 hΦx))
    · have := key a (by omega)
      exact hΦy ((hnC (Or.inr this)).2 ((hnA (Or.inl this)).1 hΦx))
    · have := key b (by omega)
      exact hΦy ((hnA (Or.inr this)).2 ((hnB (Or.inl this)).1 hΦx))
    · exact hΦy hΦx
    · have := key c (by omega)
      exact hΦy ((hnC (Or.inl this)).2 ((hnB (Or.inr this)).1 hΦx))
    · have := key a (by omega)
      exact hΦy ((hnA (Or.inl this)).2 ((hnC (Or.inr this)).1 hΦx))
    · have := key c (by omega)
      exact hΦy ((hnB (Or.inr this)).2 ((hnC (Or.inl this)).1 hΦx))
    · exact hΦy hΦx

/-- A new face whose two spokes are cut hangs on its outer edge, which is therefore a hinge and
not a rim edge. -/
theorem pendant {F' F : List (ℕ × ℕ × ℕ)} {t a b c : ℕ} (h : StepHyp F' F t a b c)
    {T : ℕ → ℕ → Prop} (hT : CutConn F T) (hA : ¬ Hg T t a) (hB : ¬ Hg T t b) :
    Hg T a b ∧ ¬ (a < 3 ∧ b < 3) := by
  have hab := h.hab; have hbc := h.hbc; have hca := h.hca
  have hta := h.hta; have htb := h.htb; have htc := h.htc
  obtain ⟨hn1, hn2, hn3⟩ := h.new_mem
  have e1 : (b, c, t) ≠ (a, b, t) := by intro e; simp only [Prod.mk.injEq] at e; omega
  obtain ⟨x, hx, y, hy, hΦx, hΦy, u, v, huv, hux, hvx, huy, hvy, hTuv⟩ :=
    hT (fun z => z = (a, b, t)) ⟨_, hn1, rfl⟩ ⟨_, hn2, e1⟩
  subst hΦx
  simp only [tmem_triple] at hux hvx
  rcases (h.mem y).1 hy with ⟨hy', hyg⟩ | rfl | rfl | rfl
  · have hyt := h.fresh y hy'
    have hut : u ≠ t := by rintro rfl; exact hyt huy
    have hvt : v ≠ t := by rintro rfl; exact hyt hvy
    have hP : (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by omega
    have hay : tmem a y ∧ tmem b y := by
      rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨huy, hvy⟩
      · exact ⟨hvy, huy⟩
    refine ⟨?_, fun hr => h.rimAB hr.1 hr.2 y hy' hyg hay.1 hay.2⟩
    rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hTuv
    · exact Or.inr hTuv
  · exact absurd rfl hΦy
  · simp only [tmem_triple] at huy hvy
    have : (u = b ∧ v = t) ∨ (u = t ∧ v = b) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (Or.inr hTuv) hB
    · exact absurd (Or.inl hTuv) hB
  · simp only [tmem_triple] at huy hvy
    have : (u = a ∧ v = t) ∨ (u = t ∧ v = a) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (Or.inr hTuv) hA
    · exact absurd (Or.inl hTuv) hA

/-! ## The cases of the induction step -/

/-- At most one spoke is cut: attach `t` to `p`. -/
theorem case_easy {F' F : List (ℕ × ℕ × ℕ)} {t a b c : ℕ} (h : StepHyp F' F t a b c)
    (ih : Pgood F' t) {T : ℕ → ℕ → Prop} (hT : CutConn F T) (p : ℕ)
    (hp : p = a ∨ p = b ∨ p = c) (hsp : ∀ x, (x = a ∨ x = b ∨ x = c) → x = p ∨ Hg T t x) :
    ∃ par ht, Good F (t + 1) T par ht := by
  have hc := cross h hT False False False (fun h => h.elim) (fun h => h.elim) (fun h => h.elim)
    (fun h => h.1)
  obtain ⟨par', ht', hg⟩ := ih _ hc
  refine modify h (fun u v h => h.1) hg p hp [] (by simp) ?_
  intro x hx
  rcases hsp x hx with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inr h1)

/-- Exactly the spokes `t a`, `t b` are cut. -/
theorem case_two {F' F : List (ℕ × ℕ × ℕ)} {t a b c : ℕ} (h : StepHyp F' F t a b c)
    (ih : Pgood F' t) {T : ℕ → ℕ → Prop} (hT : CutConn F T) (hA : ¬ Hg T t a)
    (hB : ¬ Hg T t b) (hC : Hg T t c) :
    ∃ par ht, Good F (t + 1) T par ht := by
  have hab := h.hab; have hbc := h.hbc; have hca := h.hca
  obtain ⟨hhab, hrim⟩ := pendant h hT hA hB
  have hc := cross h hT True False False (fun _ => ⟨hA, hB⟩) (fun h => h.elim) (fun h => h.elim)
    (fun h => h.2.1)
  obtain ⟨par', ht', hg⟩ := ih _ hc
  have hedge : FEdge F' a b := h.g_edge hab (Or.inl rfl) (Or.inr (Or.inl rfl))
  have hpe : PE t par' a b := by
    by_contra hne
    rcases hg.2 a b hedge hrim hne with h1 | h1
    · exact h1.2.1 ⟨trivial, Or.inl ⟨rfl, rfl⟩⟩
    · exact h1.2.1 ⟨trivial, Or.inr ⟨rfl, rfl⟩⟩
  rcases hpe with ⟨ha3, hat, hpa⟩ | ⟨hb3, hbt, hpb⟩
  · have hlt := (hg.1 a ha3 hat).2
    rw [hpa] at hlt
    refine modify h (fun u v h => h.1) hg b (Or.inr (Or.inl rfl)) [a] ?_ ?_
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      exact ⟨Or.inl rfl, ha3, hat, hlt, by rw [hpa]; exact hhab⟩
    · intro x hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inr (Or.inl (List.mem_singleton.2 rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hC)
  · have hlt := (hg.1 b hb3 hbt).2
    rw [hpb] at hlt
    refine modify h (fun u v h => h.1) hg a (Or.inl rfl) [b] ?_ ?_
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      exact ⟨Or.inr (Or.inl rfl), hb3, hbt, hlt, by rw [hpb]; exact Hg_symm hhab⟩
    · intro x hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (List.mem_singleton.2 rfl))
      · exact Or.inr (Or.inr hC)

/-- All three spokes are cut. -/
theorem case_three {F' F : List (ℕ × ℕ × ℕ)} {t a b c : ℕ} (h : StepHyp F' F t a b c)
    (ih : Pgood F' t) {T : ℕ → ℕ → Prop} (hT : CutConn F T) (hA : ¬ Hg T t a)
    (hB : ¬ Hg T t b) (hC : ¬ Hg T t c) :
    ∃ par ht, Good F (t + 1) T par ht := by
  have hab := h.hab; have hbc := h.hbc; have hca := h.hca
  obtain ⟨hhab, hrimab⟩ := pendant h hT hA hB
  obtain ⟨hhca, hrimca⟩ := pendant h.rot.rot hT hC hA
  have hc := cross h hT True False True (fun _ => ⟨hA, hB⟩) (fun h => h.elim) (fun _ => ⟨hC, hA⟩)
    (fun h => h.2.1)
  obtain ⟨par', ht', hg⟩ := ih _ hc
  have hedgeab : FEdge F' a b := h.g_edge hab (Or.inl rfl) (Or.inr (Or.inl rfl))
  have hedgeca : FEdge F' c a := h.g_edge hca (Or.inr (Or.inr rfl)) (Or.inl rfl)
  have hpeab : PE t par' a b := by
    by_contra hne
    rcases hg.2 a b hedgeab hrimab hne with h1 | h1
    · exact h1.2.1 ⟨trivial, Or.inl ⟨rfl, rfl⟩⟩
    · exact h1.2.1 ⟨trivial, Or.inr ⟨rfl, rfl⟩⟩
  have hpeca : PE t par' c a := by
    by_contra hne
    rcases hg.2 c a hedgeca hrimca hne with h1 | h1
    · exact h1.2.2.2 ⟨trivial, Or.inl ⟨rfl, rfl⟩⟩
    · exact h1.2.2.2 ⟨trivial, Or.inr ⟨rfl, rfl⟩⟩
  have hTT : ∀ u v, (T u v ∧ ¬ (True ∧ P2 u v a b) ∧ ¬ (False ∧ P2 u v b c) ∧
      ¬ (True ∧ P2 u v c a)) → T u v := fun u v h => h.1
  rcases hpeab with ⟨ha3, hat, hpa⟩ | ⟨hb3, hbt, hpb⟩ <;>
    rcases hpeca with ⟨hc3, hct, hpc⟩ | ⟨ha3', hat', hpa'⟩
  · -- c → a → b : attach t to b, and a, c to t
    have hlta := (hg.1 a ha3 hat).2
    have hltc := (hg.1 c hc3 hct).2
    rw [hpa] at hlta; rw [hpc] at hltc
    refine modify h hTT hg b (Or.inr (Or.inl rfl)) [a, c] ?_ ?_
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨Or.inl rfl, ha3, hat, hlta, by rw [hpa]; exact hhab⟩
      · exact ⟨Or.inr (Or.inr rfl), hc3, hct, by omega, by rw [hpc]; exact hhca⟩
    · intro x hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by simp))
  · exact absurd (hpa.symm.trans hpa') hbc
  · -- b → a, c → a : attach t to a, and b, c to t
    have hltb := (hg.1 b hb3 hbt).2
    have hltc := (hg.1 c hc3 hct).2
    rw [hpb] at hltb; rw [hpc] at hltc
    refine modify h hTT hg a (Or.inl rfl) [b, c] ?_ ?_
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨Or.inr (Or.inl rfl), hb3, hbt, hltb, by rw [hpb]; exact Hg_symm hhab⟩
      · exact ⟨Or.inr (Or.inr rfl), hc3, hct, hltc, by rw [hpc]; exact hhca⟩
    · intro x hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inl (by simp))
  · -- b → a → c : attach t to c, and a, b to t
    have hltb := (hg.1 b hb3 hbt).2
    have hlta := (hg.1 a ha3' hat').2
    rw [hpb] at hltb; rw [hpa'] at hlta
    refine modify h hTT hg c (Or.inr (Or.inr rfl)) [a, b] ?_ ?_
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨Or.inl rfl, ha3', hat', hlta, by rw [hpa']; exact Hg_symm hhca⟩
      · exact ⟨Or.inr (Or.inl rfl), hb3, hbt, by omega, by rw [hpb]; exact Hg_symm hhab⟩
    · intro x hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inl rfl

/-- The induction step along the stacking order. -/
theorem step {F' F : List (ℕ × ℕ × ℕ)} {t a b c : ℕ} (h : StepHyp F' F t a b c)
    (ih : Pgood F' t) : Pgood F (t + 1) := by
  intro T hT
  by_cases hA : Hg T t a <;> by_cases hB : Hg T t b <;> by_cases hC : Hg T t c
  · exact case_easy h ih hT a (Or.inl rfl) (by rintro x (rfl | rfl | rfl) <;> tauto)
  · exact case_easy h ih hT c (Or.inr (Or.inr rfl)) (by rintro x (rfl | rfl | rfl) <;> tauto)
  · exact case_easy h ih hT b (Or.inr (Or.inl rfl)) (by rintro x (rfl | rfl | rfl) <;> tauto)
  · exact case_two h.rot ih hT hB hC hA
  · exact case_easy h ih hT a (Or.inl rfl) (by rintro x (rfl | rfl | rfl) <;> tauto)
  · exact case_two h.rot.rot ih hT hC hA hB
  · exact case_two h ih hT hA hB hC
  · exact case_three h ih hT hA hB hC

end Forest
end FlatDurer
