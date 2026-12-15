module

public import Init

public section

/-!
# A verified checker for LRAT refutations without RAT steps

Literal `l` stands for the variable `l / 2`; it is positive when `l` is even, and `l ^^^ 1` is the
complementary literal.  A clause is a list of literals, stored packed in base `2 ^ 15` (least
significant digit first; every literal is nonzero).  A partial assignment is a bit set `a : ℕ` of the
literals assumed true.

`checkR G i ps` replays the clauses `i, i + 1, …` of the database `G` (packed clauses) by reverse
unit propagation along the hints, one packed hint list per clause in `ps`.  Soundness
(`checkR_sound`): if every clause before `i` is true under a valuation `ν`, so is every replayed
clause.  The functions evaluated in the kernel are written with recursors (no compiled code is
needed; they are only ever reduced by `decide +kernel`).

The database `G : ℕ → ℕ` is arbitrary (in practice a lookup in a balanced tree, `CTree`), and
soundness does not depend on how it is stored.
-/

namespace FlatDurer.Cert

/-! ## Packed data -/

/-- Balanced binary tree with natural numbers at the leaves. -/
inductive CTree where
  | leaf (v : Nat)
  | split (p : Nat) (l r : CTree)

/-- Leaf found by descending: left when `i < p`. -/
@[expose] noncomputable def CTree.get (t : CTree) (i : Nat) : Nat :=
  CTree.rec (motive := fun _ => Nat) (fun v => v) (fun p _ _ gl gr => cond (Nat.blt i p) gl gr) t

/-- Digits in base `2 ^ 15`, least significant first (at most `f` of them, stopping at `0`). -/
@[expose] noncomputable def unpack (f n : Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih n => cond (Nat.beq n 0) [] (Nat.land n 32767 :: ih (Nat.shiftRight n 15))) f n

theorem unpack_zero (n : Nat) : unpack 0 n = [] := rfl

theorem unpack_succ (f n : Nat) : unpack (f + 1) n =
    cond (Nat.beq n 0) [] (Nat.land n 32767 :: unpack f (Nat.shiftRight n 15)) := rfl

/-- The clause `i` of the packed database `G`. -/
@[expose] noncomputable def clauseOf (G : Nat → Nat) (i : Nat) : List Nat := unpack 128 (G i)

/-! ## Literals, bit sets -/

/-- Literal `l` is true under the valuation `ν` of variables. -/
@[expose] def LitTrue (ν : Nat → Bool) (l : Nat) : Prop := ν (l / 2) = decide (l % 2 = 0)

/-- Some literal of `c` is true under `ν`. -/
@[expose] def ClauseTrue (ν : Nat → Bool) (c : List Nat) : Prop := ∃ l ∈ c, LitTrue ν l

@[expose] def isSet (a l : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight a l) 1) 1

@[expose] def setBit (a l : Nat) : Nat := Nat.lor a (Nat.shiftLeft 1 l)

theorem xor_one_div (l : Nat) : Nat.xor l 1 / 2 = l / 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← Nat.testBit_succ, ← Nat.testBit_succ]
  show (l ^^^ 1).testBit (i + 1) = _
  rw [Nat.testBit_xor]
  have : (1 : Nat).testBit (i + 1) = false := by
    rw [Nat.testBit_succ]; simp
  rw [this, Bool.xor_false]

theorem xor_one_mod (l : Nat) : Nat.xor l 1 % 2 = 1 - l % 2 := by
  have h := Nat.testBit_xor l 1 0
  rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at h
  show (l ^^^ 1) % 2 = _
  rcases Nat.mod_two_eq_zero_or_one l with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (l ^^^ 1) with h2 | h2 <;> simp_all

theorem litTrue_xor (ν : Nat → Bool) (l : Nat) : LitTrue ν (Nat.xor l 1) ↔ ¬ LitTrue ν l := by
  unfold LitTrue
  rw [xor_one_div, xor_one_mod]
  rcases Nat.mod_two_eq_zero_or_one l with h | h <;> rw [h] <;> cases ν (l / 2) <;> simp

theorem isSet_iff (a l : Nat) : isSet a l = true ↔ a.testBit l = true := by
  unfold isSet
  rw [Nat.testBit, Nat.beq_eq]
  show (a >>> l) &&& 1 = 1 ↔ (1 &&& a >>> l != 0) = true
  rw [Nat.and_comm, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (a >>> l) with h | h <;> rw [h] <;> decide

theorem isSet_setBit (a l m : Nat) : isSet (setBit a l) m = true ↔ isSet a m = true ∨ m = l := by
  rw [isSet_iff, isSet_iff]
  unfold setBit
  show (a ||| 1 <<< l).testBit m = true ↔ _
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  exact or_congr_right ⟨Eq.symm, Eq.symm⟩

/-- Every literal in the bit set `a` is true under `ν`. -/
@[expose] def Cons (ν : Nat → Bool) (a : Nat) : Prop := ∀ l, isSet a l = true → LitTrue ν l

theorem cons_setBit {ν : Nat → Bool} {a l : Nat} (h : Cons ν a) (hl : LitTrue ν l) :
    Cons ν (setBit a l) := by
  intro m hm
  rcases (isSet_setBit a l m).1 hm with h1 | h1
  · exact h m h1
  · subst h1; exact hl

theorem cons_zero (ν : Nat → Bool) : Cons ν 0 := by
  intro l hl
  rw [isSet_iff, Nat.zero_testBit] at hl; cases hl

/-! ## Unit propagation -/

/-- Scan a clause under `a`: `0` if every literal is false, `l + 2` if `l` is its only literal
not false (and `l` is not true), `1` otherwise.  `u` is the state so far. -/
@[expose] def scan (a : Nat) : List Nat → Nat → Nat
  | [], u => u
  | l :: c, u =>
    cond (isSet a (Nat.xor l 1)) (scan a c u)
      (cond (Nat.beq u 0 && !isSet a l) (scan a c (Nat.add l 2)) 1)

theorem scan_sound {ν : Nat → Bool} {a : Nat} (ha : Cons ν a) :
    ∀ (c : List Nat) (u : Nat), (ClauseTrue ν c ∨ (2 ≤ u ∧ LitTrue ν (u - 2))) →
      scan a c u ≠ 0 ∧ (2 ≤ scan a c u → LitTrue ν (scan a c u - 2)) := by
  intro c
  induction c with
  | nil =>
    intro u h
    rcases h with ⟨l, hl, _⟩ | ⟨h1, h2⟩
    · cases hl
    · simp only [scan]; exact ⟨by omega, fun _ => h2⟩
  | cons l c ih =>
    intro u h
    simp only [scan]
    cases hn : isSet a (Nat.xor l 1)
    · simp only [Bool.cond_false]
      cases hu : (Nat.beq u 0 && !isSet a l)
      · simp only [Bool.cond_false]; exact ⟨by omega, fun h => absurd h (by omega)⟩
      · simp only [Bool.cond_true]
        apply ih
        rcases h with ⟨m, hm, hmt⟩ | ⟨h1, _⟩
        · rcases List.mem_cons.1 hm with rfl | hm'
          · exact Or.inr ⟨by show 2 ≤ m + 2; omega, by simpa using hmt⟩
          · exact Or.inl ⟨m, hm', hmt⟩
        · have : u = 0 := by
            simp only [Bool.and_eq_true, Nat.beq_eq] at hu; exact hu.1
          omega
    · simp only [Bool.cond_true]
      apply ih
      have hnl : ¬ LitTrue ν l := (litTrue_xor ν l).1 (ha _ hn)
      rcases h with ⟨m, hm, hmt⟩ | h
      · rcases List.mem_cons.1 hm with rfl | hm'
        · exact absurd hmt hnl
        · exact Or.inl ⟨m, hm', hmt⟩
      · exact Or.inr h

/-- `scan` on a packed clause (the form evaluated in the kernel). -/
@[expose] noncomputable def scanR (a f n u : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ u => u)
    (fun _ ih n u => cond (Nat.beq n 0) u
       (cond (isSet a (Nat.xor (Nat.land n 32767) 1)) (ih (Nat.shiftRight n 15) u)
         (cond (and (Nat.beq u 0) (not (isSet a (Nat.land n 32767))))
           (ih (Nat.shiftRight n 15) (Nat.add (Nat.land n 32767) 2)) 1))) f n u

theorem scanR_eq (a : Nat) : ∀ f n u, scanR a f n u = scan a (unpack f n) u := by
  intro f
  induction f with
  | zero => intro n u; rfl
  | succ f ih =>
    intro n u
    rw [unpack_succ]
    show cond (Nat.beq n 0) u _ = _
    cases Nat.beq n 0
    · change cond (isSet a (Nat.xor (Nat.land n 32767) 1)) (scanR a f (Nat.shiftRight n 15) u)
        (cond (and (Nat.beq u 0) (not (isSet a (Nat.land n 32767))))
          (scanR a f (Nat.shiftRight n 15) (Nat.add (Nat.land n 32767) 2)) 1) = _
      simp only [Bool.cond_false, scan]
      rw [ih, ih]
    · rfl

/-- Assume every literal of the packed clause false. -/
@[expose] noncomputable def initR (a f n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun a _ => a)
    (fun _ ih a n => cond (Nat.beq n 0) a (ih (setBit a (Nat.xor (Nat.land n 32767) 1))
      (Nat.shiftRight n 15))) f a n

theorem cons_initR {ν : Nat → Bool} : ∀ (f n a : Nat), Cons ν a →
    (∀ l ∈ unpack f n, ¬ LitTrue ν l) → Cons ν (initR a f n) := by
  intro f
  induction f with
  | zero => intro n a ha _; exact ha
  | succ f ih =>
    intro n a ha hc
    rw [unpack_succ] at hc
    show Cons ν (cond (Nat.beq n 0) a _)
    cases h : Nat.beq n 0
    · rw [h] at hc
      simp only [Bool.cond_false] at hc ⊢
      exact ih _ _ (cons_setBit ha ((litTrue_xor ν _).2 (hc _ (List.mem_cons_self ..))))
        (fun m hm => hc m (List.mem_cons_of_mem _ hm))
    · exact ha

/-- Propagate along the packed hints `hs` (digits in base `2 ^ 16`, each one more than a clause
number); `true` when a conflict is reached.  Every hint must be a clause before `i`. -/
@[expose] noncomputable def rupR (G : Nat → Nat) (i a f hs : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false)
    (fun _ ih a hs => cond (Nat.beq hs 0) false
      (cond (Nat.blt (Nat.sub (Nat.land hs 65535) 1) i)
        (cond (Nat.beq (scanR a 128 (G (Nat.sub (Nat.land hs 65535) 1)) 0) 0) true
          (cond (Nat.beq (scanR a 128 (G (Nat.sub (Nat.land hs 65535) 1)) 0) 1) false
            (ih (setBit a (Nat.sub (scanR a 128 (G (Nat.sub (Nat.land hs 65535) 1)) 0) 2))
              (Nat.shiftRight hs 16))))
        false)) f a hs

theorem rupR_sound {ν : Nat → Bool} (G : Nat → Nat) (i : Nat)
    (hprev : ∀ j, j < i → ClauseTrue ν (clauseOf G j)) :
    ∀ f a hs, Cons ν a → rupR G i a f hs = true → False := by
  intro f
  induction f with
  | zero => intro a hs _ h; cases h
  | succ f ih =>
    intro a hs ha h
    change cond (Nat.beq hs 0) false (cond (Nat.blt (Nat.sub (Nat.land hs 65535) 1) i)
      (cond (Nat.beq (scanR a 128 (G (Nat.sub (Nat.land hs 65535) 1)) 0) 0) true
          (cond (Nat.beq (scanR a 128 (G (Nat.sub (Nat.land hs 65535) 1)) 0) 1) false
            (rupR G i (setBit a (Nat.sub (scanR a 128 (G (Nat.sub (Nat.land hs 65535) 1)) 0) 2))
              f (Nat.shiftRight hs 16)))) false) = true at h
    generalize Nat.sub (Nat.land hs 65535) 1 = j at h
    cases h0 : Nat.beq hs 0
    · rw [h0] at h
      simp only [Bool.cond_false] at h
      cases hj : Nat.blt j i
      · rw [hj] at h; cases h
      · rw [hj] at h
        simp only [Bool.cond_true] at h
        have hji : j < i := by simpa [Nat.blt_eq] using hj
        have hs0 := scan_sound ha (clauseOf G j) 0 (Or.inl (hprev j hji))
        unfold clauseOf at hs0
        rw [← scanR_eq] at hs0
        revert h hs0
        generalize scanR a 128 (G j) 0 = s
        intro h hs0
        cases hs1 : Nat.beq s 0
        · rw [hs1] at h
          simp only [Bool.cond_false] at h
          cases hs2 : Nat.beq s 1
          · rw [hs2] at h
            simp only [Bool.cond_false] at h
            have e0 : s ≠ 0 := hs0.1
            have e1 : s ≠ 1 := fun e => by rw [e] at hs2; cases hs2
            exact ih _ _ (cons_setBit ha (hs0.2 (by omega))) h
          · rw [hs2] at h; cases h
        · exact hs0.1 (Nat.eq_of_beq_eq_true hs1)
    · rw [h0] at h; cases h

/-- RUP check of clause `i` with the packed hint list `p`. -/
@[expose] noncomputable def rupCheck (G : Nat → Nat) (i p : Nat) : Bool :=
  rupR G i (initR 0 128 (G i)) 512 p

theorem rupCheck_sound {ν : Nat → Bool} (G : Nat → Nat) (i p : Nat)
    (h : rupCheck G i p = true) (hprev : ∀ j, j < i → ClauseTrue ν (clauseOf G j)) :
    ClauseTrue ν (clauseOf G i) := by
  refine Classical.byContradiction fun hn => ?_
  have hall : ∀ l ∈ unpack 128 (G i), ¬ LitTrue ν l := fun l hl ht => hn ⟨l, hl, ht⟩
  exact rupR_sound G i hprev 512 _ p (cons_initR 128 (G i) 0 (cons_zero ν) hall) h

/-- Replay clauses `i, i + 1, …` with the packed hint lists `ps`. -/
@[expose] noncomputable def checkR (G : Nat → Nat) (i : Nat) (ps : List Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun p _ ih i => and (rupCheck G i p) (ih (Nat.add i 1))) ps i

theorem checkR_sound {ν : Nat → Bool} (G : Nat → Nat) :
    ∀ (ps : List Nat) (i : Nat), checkR G i ps = true →
      (∀ j, j < i → ClauseTrue ν (clauseOf G j)) →
      ∀ j, j < i + ps.length → ClauseTrue ν (clauseOf G j) := by
  intro ps
  induction ps with
  | nil => intro i _ h j hj; exact h j (by simpa using hj)
  | cons p ps ih =>
    intro i hc hprev
    change (rupCheck G i p && checkR G (Nat.add i 1) ps) = true at hc
    simp only [Bool.and_eq_true] at hc
    have hi := rupCheck_sound G i p hc.1 hprev
    have hprev' : ∀ j, j < i + 1 → ClauseTrue ν (clauseOf G j) := by
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact hprev j hj
      · exact hi
    intro j hj
    exact ih (i + 1) hc.2 hprev' j (by simp at hj; omega)

/-- Chaining: a replay from `i` to `k` and an earlier part up to `i`. -/
theorem upTo_trans {ν : Nat → Bool} {C : Nat → List Nat} {i k : Nat}
    (h1 : ∀ j, j < i → ClauseTrue ν (C j))
    (h2 : (∀ j, j < i → ClauseTrue ν (C j)) → ∀ j, j < k → ClauseTrue ν (C j)) :
    ∀ j, j < k → ClauseTrue ν (C j) := h2 h1

end FlatDurer.Cert
